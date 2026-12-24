import OMAReductions.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Branching certificates for the central word (distance, word, colour) = (3, 1, false)
on 9 groups of fixed cells.

The lane-parallel unit propagation checker on `Nat` bitmasks (`step`, `advance`, `splitLanes`,
`reject3`) and its soundness proof are adapted from the merged `Green14.W_3_15` certificates by
Michael Siebert, from 218 cells and 15 blue terms to 238 cells and 16 blue terms.
-/

namespace OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H2_R1_H1_R1_H4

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
    ClosedState 0 238 (0x80062004800000000000000000000000000, 0x900b8000000000000000000000000000) ∧
    ClosedState 0 238 (0x4062004800000000000000000000000000, 0x800900b8000000000000000000000000000) ∧
    ClosedState 0 238 (0x62804800000000000000000000000000, 0x840900b8000000000000000000000000000) ∧
    ClosedState 0 238 (0x62004000000000000000000000000000, 0x900b8800000000000000000000000000) ∧
    ClosedState 0 238 (0x460004000000000000000000000000000, 0x920ba000000000000000000000000000) ∧
    ClosedState 0 238 (0x2060004280000000000000000000000000, 0x4920ba008000000000000000000000000) ∧
    ClosedState 0 238 (0x2068004080000000000000000000000000, 0x4920ba208000000000000000000000000) ∧
    ClosedState 0 238 (0xa060004080000000000000000000000000, 0x49a0ba208000000000000000000000000) ∧
    ClosedState 0 238 (0x2060004080200000000000000000000000, 0x849a0ba208000000000000000000000000) :=
  ⟨(br 105
(k 9 36 0x45893096a824f4b72725b44889b18a3c44f427aa09b24549696527226e8094e18a1851434f54516e30c789530ee4c90d22a4949f94d564455210a1334234cb0f12bc1829e9212b45a89c8992e429c4b44a96e4bc4bc5c8953649e89eab216e3a85b95e2b4564cb0812d46684f8f126e405214d41e44389f28e1c45093d2364342c93515e2644a8789862dc5a89f97228a778ac8f1204594cd21627a9094a18629422c594ef25e1fc369261821f8ad0a72d422c9b04994e2b49f0c114b13ea785ca5e13e9e89b852a92908908c35b4a11490c3069304a1302514628b612628490860a7a1ac4396e27e53cb78a28ba1ac5a88711a2dccb0a708229453c2786f2da564b713630c628990d22d49509f09f2b44c9652da514ac8cb09e19728e6084f2dc8586b10e30c770b92bc32c4f4254a12dc2bcc50d65b42dc870935649084c85093e5a85094f30d010b50a716a284978a58731a4c1135184579394b4204a29590c25b4b189d0ca584288608d214c388cb0ee4fca787b11a1d427c4a92f14e5684a95e07a2bc56861056528a08d612f24c52cef2e403e5390e14a2c60e64f94e2e43b9866c85285389792a2bc2549f1120f2a58c33143084a93a1cc36853916075284c10c12342784d8930da30c6b04f8a7294870c12642c6608ee0f25686084992a2745084face51c3784f0ba29e57843a4a1acb7149484f14a418a4dc4a51b29226e9ca7a57ca19690a757429d212c627a58cb295516e524b797527250429d352368a89b92b087504a69352c650cd91374044048a99a1395bcbf8cd116a384552132221c468852ca46c4c89496a30c629752022869b8cd09e58c1784328e1494844c8c31fd3f0c327e5bc42891116c997f2da1c4be9872d258cb38cba1a504baaa6524e99553560fe2c6b7a6e0ea4989e88729c5dd5f2ba08b54d4715d60c64d730c55ec30e9c93f50c50c9fa2a1434a4454b9484314cd56511)
(br 141
(br 87
(k 8 28 0x324c19921b2889ab0995bc868771e222a3a89b16f4a4570c91822a494ab62222b69a8f61291e5010ef0392a41b1061164ac4c94e19a5289d029c8b324a08cd3144d4969412024a4a691513a16c6288325454cb29410c122a3c45d1321823987b26a2a47f16a2e44a480a4224e252458a90b660c9293525658c4d494ab613c9082f0ef26c22d670279366689d2dc2b69087a82f0ae122484ef1169e84a93d09165c9aace12aa28c282f58c44490a7e12a9384596a2e41414d47891128a404d918a6695605750414e54a923d459d650399926c8a7b1e18aa692d27a0de4a893a6a2952f)
(k 9 29 0x4a92f16f1020f52d620cc10732041cca913a3c49915b4442048b29c0d2608f522216c3b82e916214358d91d49a82649b2525a8948a49e226c8087896a4443794a1421423d4a29012220e66c94722a53c9f83c8fe16cc113a1ac5288503989b4bc8a9472a653ca93241b2444c92b44a4888c91165c8304a716a4f52112f2026683152f27e3d4888cd0de48429c8a94b27a444c08cd324454629de07e6c8888cd2b42a46c97243852ca708b2e46091a1b251c8a93d15a1d48889d16a3c44a9011322026691e0ce478a111a26ccd1e24a4448a713a13c26a6cae6594a28ce274468d509e224a9053573364b906f2b410ab993d25a5ac668a52226285706709e0382fb8e1724bc6a84099211880949222868338979b223c9528e32e4586286289e354b58a50be4449086f11e28a49d471dc11649c732c6584888ad2ba4844a89d16a4fc3b94717b23c808c563c1b2404730b95bc404cd15a2545a8c511e00ea3afe16a1811cc9a9452da2b44396b2c62546295b364889213bcab13d09e96a2a4a586713d1bd4f30629e504314808f25b42e84a4950f25951520c22c8714e12910cef07f1ac3049b13d08f2549d0ef11653c2f95359c22cad9414842e2274429012222b53d2ce1491121e4648852ca4b54f2a453d4b13d18c908ef0d629cad815ade2782188891526a324b892b24a65c46b1e3bc359212b654ccd0690a58fe28221a9e29e318608a9594ad80c54f4368a11ea1d4909021bc2f12ab78378d617c314ef054a964f41a4b524226c8316c63cb789d2acb7014d2047f3645092f29ca784094a2e45684a96e2ac4d84bc7919c2443f8b921c2048890a1822ac439670ce4bc7707915a59c539e20fe3041784f2ce4bc5b8b60509061025397f2ce14e9786d0812acd931424460894a5e63cb291140425e60a1a1421cc2552f1ea5943390d2743c46a935172274b292d0792028896a1ea27497877484c3))
(br 147
(br 51
(k 9 30 0x14a0215212963d4609925ac97899624b28d505ccab2c22bc3b8db1324e9b90d525650ca58b71167a92d504274c30811b65acdc9ab14a26496965314ac9450534c9304a28a5272484478ab524274b519a9e86b0f12a4354b90e2a7a2cea18578950ee30c788b71021825a8a913a2cea7ae629edf82b8c30fe10d8307f196458908579b65645654358c5cc4e88f0fe32c5a83995e15e5cd6314322cb594e0a7524cb96327a1fc479ab0b61dc9f94f13a3d46583f96ea585c8cb2c62dcc196b1ad290274c910a53c3248912231477881504524c30c32843245492917430c790579823d8274c159413a2ad412349a8649aa2822de909352d62d53d0b725236c95061a42354b91651721d46299a1ea3585bd2911e13a61858cb718a57861a6a2140ab524db3545c9e28a81cc990951925787f18a4d43688f1961ac182538f625e12f4f4952ac4bc58cab1de528979521022a4628830fe305130ab2e423c5eca72c620c3f9130b661811e2bc40b2e5599a0fe3b9b218a13f2accb14253c4d96514a354608948d52261ac2685b1962744c84f1422ac15d4f22c2acd58408af916264b523c354950a925e052398570ea20c55854aba1ec2a95e1022541bc418861ac3f96e196618578cb0572ac5392f0f2254609b21564bc218ee8099a3144e9132be514cf92b25a4d49e8ce92a1dca696b0ab32c608b516e6fc09c26d5919a11e658d953ca584787730c1bc5487e1523f8a70ab12129c658f618a242608a525a1ac4188519a364949a711e2dc5f0a49921ea608b524216a4792d1b23341dcc34bc09ca788f0ab17c7a92d22d0b)
(br 57
(k 9 31 0x174c929d45192144388610ea5849a92d0539426a8810c12741dc8b0c132d290a4959304c30af4e4274ab17214b324a092909d30c7a8b948465c509493c413a788a48cb15e36c6a9822e4264892d413e3f89a94e548548c917212290b1a053a526492f0f627c4889485389d5147a95530432d2112930c5caf213a2524b4c1196192484af089564c68909295bc12290a722a45c8f16ac15e2a49ea521b615936cb59434a43c852d29174c12722e489aca2522e46b036caf2866496b2965142e87912a5842a455a52204b287b1aa27c6186d89d0f630c5249f08d204284d53042244e8f511e1d4354a127a2445596a0c9524b9054a42358ac86d96a15e504c117278a2a0c115e4f5292de132194408890ea144429250e2ac93912214ea084f8795849a8f116b2746ac8f1292b45489797210227c3a94115a3591312f13a558b79961822bc898630da156548771861fcc936429c2c2908a5a5e156899921e43f8b508b1026a86a92a13a354908ab2825644093e2961b2524b18c12c2538b530c2c66c8468c332c6b40416a538ad11a2640de6492f2ac4049b14927c404649861527a85c84e99232c534793643652d0812562b4b794f0d526cc089d1291424f894a5a514264d92261b24a89e8c93d429ccb3050b)
(br 63
(k 9 25 0x32461a425944c8d518a352ac864a7a2de1593618c13eb98b9a42354ac8a509558c548c48d523c0f9161aa32440ad61523589e90144c30c459131824189484d49f2748a90128e23c64a9613e20c1864fa966c84d99a08b58ca19b606b12a6289486093e1826a8609e2538538c52d4468c30d923c11280a2608d304af0af36c1424056326c13e608a11e29086195a116668f60db07b354c10b61323546d98a42c9088d1013342bc8f0db324418be1826ac2d96e18a2bc1321824e9162142044c9522948994b0a616c1a4a10a91ea35857a02296514832dc292a08f51412bc6c87914a514c90651162750b0991923bc614a5102478648ae1822bc7b0d91224ac278590da314908c112a1b20ca4094e6188590118a36ccd05f2fa22c648a50ea284a78792266a8861e46a8993044289d0d92541e4a90812848984195e0691ea948d515e5a84c8960af27c4044a91618a5490b29429294a4213e4683152936c36c578458f2484c90a51aa4f46c8c9102484468b60811e26288b1b618a949010ee3d4469211ac2541e4c92b4304788c1a5231e4087892127460c5b16b29627cb197324263da71634045fc5255f2d64adab2162be358b59635bcb70c927a44c4e8551de2b452854a161e25a8458d62341f8570b53546c87b23c0f1404af2165bc6d99a14e264629131aa1221b2788993024040f8ef1aa594a50812743052116a2b415a78921214274c930d93)
(k 9 28 0xc907713a19a314ab28653c298590c527cb5814c7732c2ac431de0c9274908f116cc18649150c94a49f9b62b8a5052a522ac4e87720227c7b05ccab0a616c479634a42187794a0de5b85493209f2fa4bc5c86d15623d291324043788d13a10c7b02f1de648454c90179124bd2919a294659b6b783d8c90de1e4478cd1e22e42ac6484a93216c52ade1920d8a93066c82587b29c10c504c912a1dc4f9061922022e4cd14224460ae650c2385f11e404c797f1de5747a8c90ea67c4094b4a42dd151aa1aa5486282bd413242d4d511a1b6156648ea52c3248510220266860a5a22a7a83a8c51022525a88f1aa3d45693519a28a4a46a8c53245cb062b8cb8a91421ec46856936354611290ae3245c8c520227c9d0b513e094a924796e2b4cb894a5a4f47a8d60af13a23c52b2e5146a8431012a46499616e152152279155241a45f0c5284354a29361720f14054916a4789e8db11a52d29062a5252d2d0a93d436c949012962e48985f0db2847a93a0a5354648c132c4a44e9dea385948f1212845684e9722a423cc90d53044688091518a4f42dd5f16a2e4305651632849f05c952142354c116a2144a9de27a96823479242304294951b64a4f112114b4a4f508f18a3126495e538354a78d20d653c4489523c484b513d050a526093e51457c648ee20242850895274504f50a13345fd2d42c8b))))
(br 87
(br 183
(k 8 26 0x27c7916513eac9450aa3c84f94a3d45aa525541e5250d958caf82524f9552be1d4ae92d192244a0a7a628574968f2ad89d0ef44c594495592a42d44ea4214f2b294a021292a63c9254341b2788c113227a56cac860aa60ae284608990b624c4335609e284730c150424d6b15360c26d634a44e860a422ba4fc5ba024a89099a0548c94fc4fd630994b5290731920d8968865742b93913d48458d771291ec282949261894055f11a6d8a71410d9173404c92ca5345948094a48424c9f1592822953d0a49393249692113d56c548a09e267c568c114a5745a89336c2b26287b1366aca09391922da869770c91cc614db24a60ca28f54a52f0cb25214f4a4b9ab21414855b13f4e45b9672be334a293d24a1ec46a2a13d18259d291322747a98f1410932a4c916a27a5b8a29722ce4f47aa22093364365112ca26c8699a1452552d0cd129324db0a4a224e4789294552b)
(k 9 22 0xdb19a5b8a29b213a28a809922ac4d8bc8f65643349c90d2aab288a96a2e44f828ac491536c64959172948c50b929c31466a4a2ca27232e948fea98a987f2ba8984f8a51293245b98348453c94a5a1e29297d11226c9a99a2d44287321a1569491513a2261569498a25218a8893e0ea4a4609b61920db1cc648f1272948b993a44c27cc50652d42556d12233427a4f8c919a304d908d05d1824fa2a3f8b28732e425e36cac9254a4bd91303e9722a4d9125135364cd13a25280822d29314314668da19a9e84bd291b22266284292a26a6684bccd36c9ea9a1015cc8997b10a4f4488ad1b2454b58a9324931962ba18209d1cc1cccd13d24265992574488ee1925480ac26a669290bc488430da2e4ab3643640d2219964a84e8cb2025282ac2795311a6591325e2d46084e8d932483041992444488a53142542a521115334628b514a3f82a4c908f32c5b0b918a0d91f4cd24c26a80864a520c90bcae8ad1821e45087d12a244a283991a2145281b32c5a89299a6dab69f92b))
(k 9 28 0x284608a14a49088110a4e4968890c12646a92513a4d49f08136c594cd16d294294d909f5044684d95a23c4449a92909e5b44e89b12d24a2449a85293a789410f1454568419822b23d52130c0ca609a924a2144949b98a3347a8ad11e364a90a90c127c5689919a36493080952244ad95311a2944494b27a4445085299a27452cd906924cc904486a9424f49b94e24c2d84989d1dc1fc3735e0a127a1dcef09e4dcbb85b1263c4670ef67c3248525a42c5dd291ea1ea524969b70c919a4b45cc2054925a608529e25547f0f10dc338b91dea7890a020fe6c82745732c3d463c649471ea5b96528235438854922264af85494216e4b4f112d32c2d50115f19c1b625480952a78a49723646691e03fa525b843042114cf8c51261e223c2dc455942b87b1aa5dca99011b242d870c10568814a4d58a513742ca68f229c89865a420b64384e4cb1ac2f2c3aee25a03e498d51222d49e8c104f29c4284846b32c2d501142093172948d91224f4468a12023041ac5d10e29896829926284439c73568589a9060c107ca09351cc61c7b0498ba1b83d85a9423647f67c08a94136481314608a126a2141fca716a2dcef27c1b2404788339720dd5f0c930443831465b3e4f88d06b264778be2524d4968928a28a98ab5652904d9029b8d50a909c2acdb09f0ca5298a28e5c84324213e4982544553d13a24a898913143c8db29648424cb91ea74c5f0b90b551c8f1370a92ac4488532e0fe508a513a24c468f5172648558b92b45cca914c4c8b98652e4454890d92b4888792ea44c314b52424049e8f509e8fe4d8a989e1722f852cd923c28254992272315471ac28e24c8996d21a554a49561b29e92126e1ac3f8892022d424c3f98a668ac8898fe06e1787326e13c314195010e6244908cd22a2741fc8111a2b49b0be252234569262e4c104048a8d253c6a95214a4049f0862348889514233428e8096a3044a4ad09e65a7e4592f))))),
(br 136
(k 9 35 0x4a4608ab94112229c61a420db4a4b689114e55c368ef129254ba9410ef4b4669512aa5784a4cf22c4b46d98a282518ba9a62d55914a1ecd28a73025f4b68911923044a9710c236cab94129a524a89552ba21466a0227eaf81922e4a30a534c60a5253c34d830912b2ba8649b62b22be5194e1724b89699e3342a6948d34842e46290155d3713725259d470b3a765a42d52d4d427e4a86694a4d4b0a6227e21c2ea51935544459552a64b4ae99112e36c908b7a6e13e6989faee0cd4fc6b14f1fc18a5d53f1a6b289cabe29ebd8a713f55c9898328e9589b89d9412aa5653f05798a2ac5aaae1326789fa62060a629f8ee26a33d472c2485130cd05a8b925d572be8585a8629b64d4cc9412922149c89904a8c54a49c8855b426a5a8d264428ca50994b44e4f112b146304b190b11a2ac659792443045aaea2ee54ca093b13214a518c13245d451a622164d45a8c52f266855ca094e27e9495319a42c28c66992292324cf4844acb696528e524628cd2724d45dc85a522344849f08912b27d4f2625ca6631e2663344dccf0ab404adaca254b597109554c4044496f58426e51a9a234ae8c30cd0ef315411652ea9f850426d3714a66aee2a219e448c544c52451aaa0cd295310a30c6538998a499ac885bd132ba2caa79471de55461ace09131452a5a2ae19a44d471562dc265311a6244519670b94cd350518992ce2ac649411675dc5398a1ac314950be1bc3247f0f2644989834ac192524cf26e54c619414851b)
(br 100
(br 87
(k 8 24 0x13527210111b2a5412762e452877334a987929a1413352b091202ba8ab845a2a5845c83d94a24d574eca6844aaa0eea98ae9520fe1f9731154ac1d480a3622a36a4249459cb79250fa594bb8a52a62dec18a94a410438891146314a98932b65cc948a7ade3129fab22422b63b9832b215cb786d29a54c4696528a2025053518a49513099a4245422a9d921132a09592922824d50115d4a4b991324a6d8ad8771254ccb69593224d4a296522653cb992b018a429484a490a665bc95ae2042538999291b41363b98a24231438a360da0db15428d735bc628a5136282524cd1212a49a8b9a5253c4eccfa661522942a54546d0107704f2a44846d2441948d8452424a4c14bc2829493524a5149f8cd2ae1e48991b113314ef)
(k 9 32 0x32c3b94912109e554a2890a2a4949a975296354468a72a4504b71229d8378b744c5c8ab0ab12133c5b8a724cbd822a679372a4558c528eab89492129655c53a92090a769f91313f404cd0932ae958348bf8932a452a162764a49f8cd2264dc4c89b28a609164bc19a5053b24236c5592f25616e5844d90129e1e47789a97d3021f4a996511a354a925636c9789955c4944690122a2dca78d513224c2a875112a4855855916488468669362443c8751121543f085a4252852c8b31412627495aae15c3788d10623ca488913436c9b8ab0a933c9f9961152a442ca0a42242498c51124bc6d8ab256538a085289924a2442a99a224a288d18a1e44e89294f256a58d50cd24ab286594e36c7f09d2e42a41526696e3bc97852563276908cb3053305b87788f52c6588d2c64fc8b2264bca487312213a6089096504987f28e42c9b18a4aca78b75041a5591aa2344952f19629e4844396f09e1cc808c507e59cc792f1de4fd4b226548890cf2e4618b625e5844ccb9a0214f4cc2ce998ee5fc4398f13357cb194708711519b30c4ac8a9290e22648094b13a6284e9823b8628c311a2f8891729f84494f5bc2342a47723d3b0fe29c9b8ba833a92204a089d1821829084a52f11e22cbaae6252959131412569b8dd87522a3546287f0e25944385593a2425284cc6a9410c6b684d2a42c25491e234234a0a72272448b94fc4cc47b02499460cd504a392f2e25349a8ab29629c618b91123051b))
(br 120
(k 9 35 0x1130db06915724a4dc449331654b4a929a2f22e9212dc3893f2624ccb18712ce2243e89b2a45795526e4ac9792d12b29cc11255a49c8aea9215e55a822444acb901a4b7264750b734c264c302bca927ea08a730a4dc9c996052d154c4c0939186554b6891504b88755f427e5799a2662428a88aad25cc4c501101334558a099619a678a09864084bd2d2422543a9155645a84b45653b34a60c539490fe6791b28a2a425e59c4394933d6524a52ca38b796712a4e4a295f0fe494a58aca025b867a6e44c404ab0972e42dca32562f22e49d93929224c4889712a4bc5492b2429985c9a632a2925156533419ea68b911651c9c92b2921845491324a404b529455c578ab30253c5a853a6e2e42bd1b03bac64eccd0a551453d2f125204ac82bd1b1862e49b94f1964ed310af4ac52cab89515e34c619692562e430c5b8d32d229c558b9196438c49b615e8da2a9a87151b057a921fc699632de16c4f94529624c1dd6525a604b083351b4ccb894a4ec8a8b89612d2928929724e428e52a560a34b4e898f27226c439472c652c459370e61fc5c9491a6544a6915564c5)
(br 128
(k 9 30 0x4bc5594a4b4a315e25a9d85296733cae85492e23622c9d961335652aa5444e8910c54e4698899964c44e4c30975c4998659024544b42665baae25ca793f14b29e8d8cf13133444d370be952274aa89711233440a5e18a6985b88132c4e496986a08b5019e6595e2651316e4cc4b4899b652c61852cc328c53c8103aa269789c9a69a8978524b54542151b0d232cd506aa3644c578b716a2a49698211328c5b8af06a95716e2653b25e9a90b26e34c66ab216e4bc859330c252c4e8972a630a2145389b2a61c43f93915e5a92d0b732c27c9114b30c244a4afa4dcb88a9484574294af13330a6084aa7e2caa585793a2ac584266b6a7e2724bd3b07f5bc4bcaf069304ae84fa9615453d810a55dc4fd5914b0e64098a2ce29c518af216b1828cc51d44e53509925c16d14e2353b0b20aa3c93528c3495914a2acd5051c9787b15e2da763046a96a08b2a46a96b2a6204a387f2164dc538458812d45b99e05193e54c3b84ca5aa598616a2246294b0ee4b4b28af126242609a608b52cac89715e4cc6d90b32d29)
(br 96
(k 9 31 0x42c24ca48c48a491a8a8abaf2194b4849a8a3149584f8b72a2484485152aab984084b9332b654890a929d82dca90b75e56509311514e449464b424c2451b25a03596e3489112e4e93112d1374ad4512b13653896b2a5545e4b192a0954b50b12d44c9909f32c4c459c664db26257c5493f25a4bc538cd4cca692b2425a4629a12bd41049a56604b294d26e54cb18a59632ce2549b92f2669d838849a622252d12d46c3c88a8d222a898624a4869106264bc88b24c899722a2858b5354224518d52ca29c4c84985324c62828c9335427c3b0ce13c618b72662664595305b3bc53a7612a4ed0b0b58814ec4c8c30692dcad8a7216b38c7a56a58a59312e6534b69412d261ca787f256a383589d90b28e56c998b613e4992b1364fd371330ce24c4b8a48fe09d2643f88d18624d3f1de3b82a89309d8a924c9996909e19c379aa132628a48e612a172629a61025aa5e13f5949789526ecf89f8518ee42c6196529e1fc5399f06f4dd6309707794f28ed499552c29c5b9a66042089514b28d2d12f07917328c52cd50de25428d2f24cc38a589e59cb1b0613f27ccb09d89328cb495d25a58ca993f0de4bc5a8a70d21fc24cc52bc28c9796f1492d42244b89d16c0ee51aca1fc3142ca3489f52c6aa5a4c425c9896d24c6584495e2768a9b605ca2a276ca83f96a58c659021bc205371372dc4bcdb48529)
(k 9 29 0x390b75041fc13b52c52cc52da604810ac92b1321f54b1c4c891611653cb7b06254558204354778cf28e5b53b12a294659165656714b25c2dc38946296308a095e13f33c5394b1465042d5152e614a578349de42c95a421462d44494f3566643c89d0822bc5287d4bd290a5a9e5853514133433d29136264369754fca788714e42c8992b1023bcaf93728e5eca08a32960c3a969496e46cab8d519a98852922023435957292565731a63351510e28c9791b1516153518a4cc146498cf2ce54c9b90b26655c9791335444ca5113266a692514727e13326249827d4b16a2645484f19e274b6a7658d4f33e0c54ed670a32bcc88a7a5e9489486a84ec69126388810934c421ccf2ae3354f12249489ae22a642d2114e2720a313e9d83496a53c7794713916a998a913a948908d342c4848508d2bc10a52a5e44c8d8ac9351aaab89122453c265511522bd65051d2952c26294a5e1269c91b266262ab8c095759c2626a90a0d222c9995e2166682949fa52455214acb9)))))),
(br 136
(k 9 36 0x27e15a699991265c4478a74b45c46cb022e42dc618c91729c8970b92bca194926a2044fc34d0512a4f42e4a525a2b46d87f1563245b8c314727e4b427c9533e1ccc10ac9a6184a79051b63245bb0e0529722dd650f63044f9469482b6b793916f27d292be53ca89752c622cc895316a1394a53f57416f3269d8810e62ac5b8c330e2545287f4a45185c9a69097b0a9a6eab9150c111a2ee618485290932861151527ea495f13636c4a52130214a9d85754f4e424d550c554c969415bc276b7aa20c94a53d09fa522ea5c9b215f4ec432bc4a424c3a95e60c5a92e14620a57af62420869494e18257c648ad2a22d4a08d94dc304810c51052e5570949652a23644b89527a578b51363042e4518d6172538bbaf662cc089f16e60c8b15627e2e5310c12ae19221c5aa7e204538c312e3f84f4af05c8c51921929e891075304af5bca08ab8a336455d7b0fe095315530aba0a53443a9e14e458811864dca3ada09d86294a28cb91865044d8af13e2ca4c8914145a9510b925290894a7a10ea984e4c54dc29c568b9364d34ac1533652d17251c9087f1468984b44f8992265a915252678bb95b142214ae88f1361e4a98810ab4ac4b8af10e4fca78ad16a4d413f304224af2644a8a10f2534438d326a5744b8ad4a48a9310a30894f4578b522a4d4568b79154a44385194222a574458795d4255532dc2524fc9a87b28cb91290fa2445c91a14e314a50c10a73147f16f14a898539352526484a855932256649372620ea0fa4a89eaca322408ad3049a8a5137214102629a626244cb913f454d90aa93516e2acb394e908b289097227a6496d26253c628b733d1b)
(br 130
(k 8 34 0xaf564a894b172504ae92f14613e5094910e1dcad8a512634c9f8ab04f93a618b74a4b19571222149896528e0af57c304578930ee26d312f22245689a98615e5b8c52ca098a7e2bcb912a2b4274c31455bc3f8971021dc2bca29472ba4fc4094b304484b72b69485c945102354618c5564a884a4c15042349399a17215aaca261494a4b89212ca6985246b5352e4ac8d318651cb29411aa1fc4a8c54e51505bcaf5dc619271266246a8692a64bcbc9572ca58ca2885122334ad947324274989154f43149905799213a948931865944c94130225c698cd2629281fd2122a494cf)
(br 137
(k 8 34 0x152057495533243254118a21c5648b1520ae218811271ac59d5b2761561ec9311b4bc314a30912944e4973646a89f16e30c5a88d98206f1822dc5298a9689292f116a38608d524a8a86c92f18a6046096f2a6534ab93b15e46c93972049a7e5044397725e51cac9b2159264c113e11a5586c9522dc6194d1aa988ab93514a5645a8d513e534a38c31fc26a2e4af13546cbb92f0fe28c4088d1523544b89f25a454988a51865345b8b51824e8192578c1274ab97125a24cbc9390fe5f4c48a11525646194148414a46cb9141324908b51064b46289f1862dccf)
(br 157
(k 0 0 0x0)
(br 146
(k 7 25 0x12911a4cc1b2a08a0a9627a52c59d4512e9485395a34c2bcb725a284364578a11223c8a30a4aca64945161122c488131e6c8972665c48a8a318a668668d9294151334d94d498854a428d86c94112233c66ab257c25694a8e30c5a92f)
(k 9 27 0x24216b525772625142dc378950ae5ac4993f53c52d47302242698a59b29497b2be55c152564698c1146254a0a526ac252468812c6214488cf1264e58109d4c413ea78a111e2e4d093d0549412049eade2b4b28cd0b2a52499b219e9f8498b93541c55f08155c152949411493046c8b551c12a9486c90226c4888519a284a38ad12623c6789d16a3a82de66ca094b27d294853305b91a2b45785ba521ecc485d1863543653f19e2d4a08752429a83c830d415244a8ad18a23c5589d1721aa0d25aca389d52c284c31562546d814e30d493052115a0d22856511a9481466090226c5096515a2a43388f27e51c5c9b218a42824236c3b94529e1f49f15a2a4258a32fa284558954a4478a713a314af0a115e3643e9653044b89b1122344593f28e354a48db4a4364509022443049d11e2ac428ea242365350813345aa4e2660d2284284c515e2ee908750fe274152628a513625cb89512626a856ca94b52919a2d49e84e85708d1d453c6908a354cd846b064c4a985b8a315e15e9e94d06b5449b89eaaeb585b87d32a544a297d22a0d29482e9aa0ee4a82353d2bc4a52d0de4dd4108d3344a52f1151ec2646a89b0861320d95325e1fc4eb1e0538d2a4902484c112913110a1bcb58cd2e4cf1331274a5351292824bc50855577484a586b10e2ee428a699e0b7214cd15131428442952648732ac4289113d10aa6848a8210e508438ab2a421cad0c51e42ac9508b294324af19a087604294cd24e9a8458cd1562a49b91e2824a426a4c8a9252578539561a44089526c4bc5494910a2925153512a2ac8d16b14a4d4a309913d26a648a70d619ca694914a22ccf0a527a698204a314e2a267975266334524a8a5e2bcb90519728a8948af4b42a64c89a9721bc558cf25a9884c93d18a5545194d12a28aa093125a454c13651b)))))),
(br 103
(br 155
(br 122
(k 9 35 0x4c4488511a64a41b2989761291722826c9311355653f135574444bb11144c445491a64bc9f026c5a8929729f8912262149f0f62746594114e2b4988d329255ca58cd2045b8ac8bb2724f44fc2ec8b2964ccb189d058916154b398710a1e5890b525256c9e8610b2544a08750be96a4485c93a27c2753f04a8e6b78209261e44fc9125c2745c9a6116274ad87f27a4d4428950ea504658da12a5696114e4ecab9670725acb78952b657c309630d21e4699512d49e96d26a16a5286995a5044e9892041752c48b2dc2744887927e2b477026d2334e504a8ab25245a9892d24e49a99a88a421b21625d4aa91327a4d43c92528a4b4489391b2524a99a114e2149898127c990b5099a7e52c3f9890ac92e6d43493d0514e42c4b94845b90f444a494511a2446a9352824c49688989a92d1965249ca1e6c84cc44a2258c5c95d2a659c4895111a12e4cd1f21e2821fcc3a2627a4c4d511321e24c5b98512e2749a94d2725252d111189484b52ec0f687a5e1132ec2e4c493a4c49a8d948cd104e5230669412c425c994fc2c53113f3442d4cb12952c5b85aa9244c2753504e8972c43b9490b1224498910913342da5887926a2245a95a9084a49729d1105a9326992f25a294929b61a22b4c9)
(br 102
(k 9 33 0x1334cd5916a254429892d6112b795b1055045449985298d162ac9772d6504ad9924049784a8a092e9d8a09a6908991492827893d12f08b414a89472029c9450f1534524a890d28e5049da6212132486a6a53c2824fd0d20a2424692f1629183c464a464ec5c93916252c998ad20a4f4698972921dcb0aca1524f4126868a7a92a08549de1023b84f4c92944c8a79e2534588b920a27e58d35082aae4d491a421dec78828b129ab6853ca28995245883aa6a98a3642c2729f935262214908db21e89842c90a764fc879051054e5250b116311b4bc9893f2d611a9a854ab254c9d8b52269093913f14a53464a024f42a49504a8930ee9a8652ca7889e84289321c5c8a916e242324809391533c4488ee21e56898a76598909a60a8abe565212ca5349e8d32d24eca293926277a3e01ccad24ca90c9116414494919050ae55c978792923f936192a9882a6616c414b109325c414b90ad28226c3888f12e5d8a09651922945893905d27ea98878fe4ec43d3114542c595130a5a92978de93947c4143c53510259c978b148c5744d45908754c809ab14b42c54d772de2a687976598598c912a594a084f0b611a5c8a095a2644c4a90a52c4ef36448c4d8ad21e1512c45242c4b92049e88516a90848d3f12626ca5aca29615c4895b1021264847b0aba9e9f8ad1212c44ba360f22424fd772540f62ec5714a9883f9215044c85689b2625043f94f1792549d9432429a84d4b317685822d6d27a2d42b4951a4132ab96f2ce4fc22c408b330a624b111b2d43f8bb1921922caa4a665a4ac8a509b4d49c85d4b126a9882ccb14845249897530a4e43488f11b4d44b8b116a59cb909b17259c5b8c516a6987889516a32a1a0c912e2ca919872b4ba88b1652c46990f18a2d4898b336d11)
(br 137
(k 9 24 0x91898aea598b689d1b4908a50bab26548969652a64054f1112d45444e8d92643641cd11262af8808b131432d3f344828810b5684c58990da1dc2649f08d2a432ca50d10f62744785714a588889362223268f92f2765c896a1a2dc971210730ad1360d25a8fe24c658b312d3445c8c90971666c96d09ca2225ca586d13a15c4d8b31725b44697719290a7e4bd6f1650a08a0a6a2d8438b11fc4fca5364648c50c9892548b70a925c2ca3249d2de514a89311654050d10107b444588b70d125c5496a26252c2c4d10d94d4950b129626aaf8c911a2a4a0a421524055d46c2a43b95d23e4d45c8a29661665a8d909c859a428896526a54c989810889592cc9c8990d2344a188d0e654cd91592a696890a963f85496e59d631532fa59ccd90529a504a29b33566d85289693515247c4493912e46c659313644f89896e3142a4b90988cb13e595352743126885ca626a85ca9a2a209e9c99225a47cb543c0fe5dc46ac65045292d15124216661d2d19247c5492f54c5051b04a8a53646495925a0d558cb298f30610296a022742a54113e236888889011922e5214d425aa595d09d1dc97027a3eb3827c27d5f4456f02a2329669a88115246c4e85713e15298a1e2022469c89aaa224c4b87f13d4bc27d0f0d92c240449aea0aa51ca8a6252c1dc6ca36236c78988a8a5e52ca693954c4d49888fa724e88da82262354a691b2de4e4baa5a4441a4a998f26246c8f92d172325213444b442d312421628088d88907f34464a22097444b9434bb)
(br 92
(k 9 32 0x69a4252c2221a6435211aa5a4b295d25e9d89f1b22cc5490b21e948889765349c89da6a4fc99886a462d25254513b242928448b11265b49493925e4851f055d352965dcb5923132294ae88b27e51d450b14445854d0a8a5ec1886b02296b196d2423c492a362ca46cc088fa6a274858b0a5225c978b124624688925242828a395d25e2b612697a6a222528a913b3542ea889622229f8ae9354a4a984bd3549421488a461a242c878a51aa4fc94a3e1533449a8d3af2274b09491362669493929e4bc8592324a828979292225250d09a95a5246e4829a25f4b093b162435214c422cbc8bb2ae344a693131a51c9a95b1210d14cc56a3e31455cd92ca29685894aa22524c426d0b4fc1a28f96a3c49c8d308b52cb19573bc9c856aaa5d4828c510a2445a862b125442d416a69a422ec828c515c674415210cc1165a8f65948582d494a425b4a696716255482965136224a789918a1767789127c12134cad10a5244594f1644844b8da1762b43989913625c56d0534422c778589a24c4d908f93e788a888b0f14fcb34442f2524488892164e5052c22b44c8c930a314699511e252d4525e2a6216a59331629285d89b15124a4e49f93528a5244a53125e272909a625eab8408bb242428429e213b22ca913f09091110a4d935126699571324b83492122268848d5725e302698b153d0d05bca59025446a95b25e9495712212e2b4b0a624fca28f12721668885492f2244fd3305295a8f85996225e4d427d1f28a3245b8991e22a4d11311e255ca88d14344ec9796727e55c9c9a610e10c5a8d30d22146493921a2c52543d59)
(br 82
(k 9 26 0xbb4bd2d1de36d452d23248889d92123eac939246ab8b2ac66ec17d4052122cba89d33a5149792525a9d85244ba525bcab96d42c5da9620248d3f092a1a3f9331111291253c50d27e484224b510d2ec4c8d92726981363145990d4ec8f84dab22ec4bd853c49c8c91291b2589331294b42c51127e4950f10f222404ad13b15f29a21e34a221110d2514649014ed5913b55c9c887a5e4949187f26642c5d93f4f40c564ca2a761352ba58c568b51b23152943c8085492d2422cc4395b52c4855727261c3f8bb27e4cc4d525246b081cd29216404d69831225d49e9631b24e4b09110d352c99a9e1b282857d4913d4bd1b11f1350b33548292958c4fd7709d4444f8bb9262646d85d9e216622c91a760bb2cc428790a946c9d91113e2742d8db21c2cc535351626c8354a90ca4fc4f85d9b24a85885d90f2547308b1761628d9222ea57c57cd91e21ac5b8968e624c6d93b23c2fa8594d13f5246a9532c6514778a58bb5d45650d10d4b4435230a4a9a8d83651b4bc42c589962526d894a0aa785490d25c2c4a70bb10f4a49094f24646c88ac20654a46c97513a4bc9288696246c9192120a4ec5b5110bb4043bc4cd1b1522a66c8b31b6c18588ef26636c4d4a92a64848293b21eab8978d928e524909351e26985993221a274a726c24a9f92d3064bc4c9232362ec494659232364bd35222484828db2b531)
(k 9 32 0x43c56887ab21a4919532662c68298329a4e51f068a364cca690555c1522cd0548428256a0258443d3b25a1e448c991450871592cd3512a6c8878d532c1dc9722215a6981943a90512a598bb10e4e89094e08f15a5ad3f1aa46c2e93928e4ec9198325e222b0953175484a6854a0a36cb1139236162564a9166234a89350564a92c49914e0bb15d2c57536494896a4a21a1629fa161b227e9691143c21a9692922260c5391b1a63c83989f252252879112b451cbb91b4bc2523b8aaa224949a8a91266d89aa4227e17688a0a0d546cc190d27e4a44a5591324e46d9052424444b8d314ea488089092d13227c9496311621a25aaa90f01a529434aa93d28e4a96510d314574b79013544449934c314405572a4b111142c6885493a4d42a44c8d11e2598b2a4a1162c4d904f8a91228792124a25c6c95a48d3b1492ca5646c8c527e3549c8db27a42c8096714e41496a8a4d84e82725da665441763496213a859014c42c52910f22434478a8a176568c51325b8544ab86c94124627c6985051b2927793f5d4a58ad2a660c6d95926a2929493b4c4628cb08696526cac9352529689a8364568db4c44c93326ca49850854fc5b99327231478a222228296f53c584689511b2648b5))))))
(br 163
(br 119
(k 8 27 0x47c2a4414bb0911724ccb14545288713930cb7819c23c770de294d91262dd13113514a09532c221c5394358cb797b29e2e4ab93329264816323c409766c8931aa22c628b5186524828c91fc226989a20bb47c6ca521654ccaba1a2525653b25a0b922c544ab9764543d94125a5bd11024a3b9351321e45c93f11611c8f13a2944193b364539051a24a444d1125aa588f8889860b129c23e94a0a52c359721729f84a8ee16f4449b28223e414911154942b4cd15d21c969a61454948f8d11722d4698c32263649694b14e978414b91114ec6896f13b3649794110d33412647cb94544ed3108344d23)
(br 109
(k 7 30 0x8783f8f116e668972820cd4544eca915a21c4994929a4d452a621624c52f0c922aa294f1531e29684c4cb25a0a922a4d90d19221d3b29e94826c86a761e298a46136948f14ec478a718a1ecbb95315a5ec428932ae524a096516a224a794525e21c489a613126cd10a2a2a80891a0a0c59625bd3b2022146586718a1fc5a8c944c13a948b72ae294488ad262514a49391a6324f5)
(br 104
(k 9 26 0x7a93126ca79452024142c52303b9352664da1a19c498911233246583f95a3c42e4b50499721ec56a3e29654d1304e46ca1e2444a89e132338ad11e618a7833a2613a61a361362c453c6188510646c648fe2d49185487f24c30cb393d2024146589324647c9d8b52b44711b08b2a4b709c97226a136bd82b2821ac218a929643449a5e2c28888b11121a968cb16e0b125e162899b2524c312d4044bd0504727644c3b88f21e18ca98b10b922c658c347c196878b5202788898b546c9717232ca2a1e11c245631122d4b294d06aa629c93d2861628894126653c4bd0d0871054c421c6d1e2918434771b25749a88889e196a996513918762cd0a3e2ce4b84ea5e0feb795f12617132ca89532822e54b44c50444ca0a6a8d8869114b429e5c89d09d59ca5888a6222c9992d11346c6704da6a12d53d1b27211e46d1109b43421c9d0ad136b386730c58c4d91f22246cb712d1112ce4e84e95144ca49310ca0d25a8b73d4bb)
(br 134
(k 9 37 0x5282c50f1321ec4b9692ae57ca4a625bca91925ec9f9232ca54cb894129eac95122226643c9d18a13f26c266b0952524ac95b2e2b39011233c42ae52a5e24625a97901514176ac8b725e3143c9511265a44494919251480aea46c4bc4489b2a22c49d84d9674544fd292461629994f2362ce4bcbb04b962565112e4252458a708d90e4bcb92021944a96a24a4d4979311294b4a48850ce29c274b90b92ec5251b11b4448098604e962315392d2574b788110a2e44c45d9632de5495125e594a08baa221962dc428932ca4d4978fe1314452316a2a24bd011110ee4051b44c25ea088796230c5a8bb26a0bb2945894f16a788ab8b1082674a78c316a2a4a493213524cb90b12661dc9a8f12029d846c9914a4283c45b92324a5289b0fa214368c31452a45c878962b2826c932e65a4809232265649c9a10932dc5250f0b74ec4185297611e58852ae208a4c8b932453c8989b09b48c5d5310c51ec4ecc30991365c89cae62d4324589315842d465444cd)
(k 9 30 0xc292d2725042b4cd286226339150ea0e2788d513a23653866932077334b70ad226295010f12d47a852c449532aa594ab92d2ce334658912c287887887a6221e9d8b099a2524c45a8894bc43d1f2ca35496a9212943c998cd1929c82944089d43c6488f08b4cc4a91f1966c89885c9b28982748b1aa2944795b23e44c298892c45254105885d27260c5ba6229287899296132668a494a2962629da4a2b2ae8a4a5e262a2858a261b2a089fa5a4b8988668872ca574a98c943c9686ca8a1628994f1fc4a49894f3c44b49892f2ba324be96125280a262dca58c516a254ab96914a5746a9811625dcb691f28a4bc2829f88b14a808b925253c7892d46c1724b8a51025245b86c8931168785baf61152e440a962d43f9411961222765c9e22266493325a19a8d89d91b2b629c5693f1e24c4b38b51961724ed2525a14e8f89522619a3fac615b515290b50cb44d0117153d3510f16513a899590d2354a0887a524cc978528ce4b48d8b12eca9023d4133444d012b2354b38f12522525c894a764b46591f48c0a7a364949c8772e62245b9151533254904ba9232cb9943296989452ca2924952f2261c43649a945131236949392ca2e2b988915a9f86ca8211b334b115948ca92c2545050b713a4ec948cb0b530c5294f2623d511)))))
(br 119
(br 137
(k 9 32 0x588a92ec528b312620c5c89b2dc6c854d532823b92d23c4f8b90ce2ee4d9970de18c6d8c31661ec3704889b1dc24c6713c919430444968ee294bb13e2e4bf82b0c630c5987b09ea585c88608f0dc5b06c96557c8f8e60bb6dc5711129654c6c84f21c3f82d51b1b20d2648b91413145895f1b60fe444428b914a36c598910e64d8831865cc3552d07315c66a7e4ec0870dc3444f1922949aa365140f9390fe0b116a3345cb0e324a08732b65cd3f0ce4ed2f2de05896a222b2a7e5aca98a99764942ed3113125a979410bb07b2e539014c9d1a227c9d96f2b2204b90ee504991312421dccd0731352e4d90b12ca364a09521112044e8b905e5cc3ba960db2c4b29050b916a594ad8991b2888868a94b4222969312ec4449892f25a3c88885f53f2e43d92f47c2e4588a925e4951b0d9505770499724444452d24a126988989522a6588db0f61b254cbb14b28654cb588d22a51482ade2ca8d85aa42c385d96e4b89296f177484af94f2a66044fc9aa9612e4298f09fa9a1eca995528a6f4d5959282364979354ec3446c8d521a32488aca26a8a85d96e48c1729f9752a215c978b11452b65acaf92324a4d49d8630be0ecc392f274d398b13e1ec618b31aa54c5ba3e58d67)
(br 141
(k 8 30 0x22c524598b90812c2539b22b45b8c52fa9489714e2dc629252be48cba9521292a4d50b960c36498b22224525810b91664d894932296488ab8979b22dd5114529eb182645ba6a68868a822d429416ea797250511053c4d94a1b25485d9a29888915a3145a92a04c8a5102ab8871aa4cd3124a5444489715a2d45b85d9a29e84e89293d2c2504a8a8a648234d148407726c6c8bb07724453c2549115c26cb705d25c444870b72e453c699aa29e91854a1a989622ae26216223c771414549284714d21c9184a88915726d3513230e5489196d28a569b2152908438d91522645897228221c5489915a26c2b8484875dc2399713d53cc90ad2420b65149323e19c4a89a9322ec3b8a52da4c426cb12dc23e588b925ccd)
(k 9 33 0x5c53d33a544adac23452114b27e4d45b8c94a4584ad9294b4be9410b74c53b4446a953062847cd32ae9d96522a27d11069a3e5884fd3b136584b794916e94869a864d4a9890a962769897209f4a4aa9511222625f42ba589a52725449a8954a4a98b347c4d94b25a324d90d91572c4568c516a4853313309754ca9098a6610e23e4baa6484cd12913e5dc438a527e5044453125aa78c48d51662b45b95127e2a4a0929262a281dc4b9114d44e88915253ca18b71a216e25cb394b2de53ca1962324a69212521114c494aee294969760812c47f13149407d29650cb793f4444d557055d3b4456309919c4a4872a65045852d1114c4d313b2ce23cb51a22525d94529e334929864bc4e45892125a09548412e9f89f29e5895110e6044293534d2915b58c14a29cd35941722ce6995925ca094927258ca78855bc2525bcd34942e4c513f264598b725a149484b512912e29c5b981097484ba9312c654a761fc4c4bb04eca8a425889922a4d4cd28a276514c905893b2922a4274c90a94c5210b1494b2826d3b10a484499b730a1dc4eca517661d2928a252a792d4cc2c4428589730ee9792d19a264c34342e45398732e4445b810e888cd2e61fc4a89f27aa78a524250c1729f94314a4992d0949514353b1155143b8a70d957c2951f22c98a4604d9572e4978c51122944e93d0ee495330a092f484cd1332c4b29452e60ad19a90894ae26142057327a28a242524b9294a88b113d19a98a3e16e48425c909732ae5bcbb96b29a57ca993f10ea49432964bc9a8b11361dc2a4912c25449e9410fe2b4d10ab9652e46692953c172b288fa66918ac93127a544a096b2a61dcbd8d127e5bc9c8870fe58ca594322a494a78cd30c1a6ac93113a1fc4d9612de52ca194f44505)))
(br 135
(br 104
(k 8 30 0x4bc265592d65243788d5146488115a264264549e22ec4e8acaaa4cc564d91369a869159444b0943085434bb94b12f46cb90ee4f411b244b322213a568bb842ab24bcb905ca6a5484d84da22564b109d9726a8cb4c41614c454a7632c5a8d54b41769693113e594868650f25144284e95a524214b90b9244444690bb1d42c42c4970ea9789a89792e468274871625242395912a214990b9354598598a5a5e3385d89746c276979e26185c8bb2dc2cc12a2751f2c252c989332ec348968971224e4469b252425d2f0892b24084e4d528a1fc4889f30226cb78852d62044b9492b24c84e48d162354b097213a2c51117d2c25a8b71927a84d4968b71b246d8725e1432764bc42b0e988db92e1ea254b093123657cba85853f2360ec6d8b30ee4343da6a13ab29872dacb8a8854d3d565770598b5176439aa16a2ba54d392c61b22d49f939564ad96f10a32c4bd6529650cb08d521ab382ed3932513)
(br 134
(k 9 33 0x4bc4a95e2ccb19610af29c4c487131204998b727254cc084fc978db16e54c96a524e44bd5708a9662dcab9364b5312fe5849996f30a594644c51aa53455d2f1311a6528949862d4565132865541dd514ecb112f01dd2f0f258c99a625288119426c3289d18a5dc4a94925e4489999a2769a94511329a4bcac9870be1594a42945b52922a9d94513b5340474fc99a52a4840a6a27e2cc9326c4ecd51392b6455570b12a244c6694510a55c892e45cc0eead95926a4cc2a5154c4a28c30b13342ae4b44988514a2e531186288988a925c4a49996526a57caa9450a65245cb522ca3088a89f2ce2cc6d8948ee5b4a28875444a46d9651624e83896a352448ac951204564652644a44bcac962594c09330af044ab6589434ec9a8948b15841c5451255248d8454cd2c244c4e9026484d5a914314926a978b72aa2649fae66045cd7132e5e4a895b1594e4274b10b14cc4d49795b61415eb29792fa44961135494b684d56346c0992a44a8cd09a5dc61961306294bc9515653106da7660ca993f2a250cc08a72da4cca28aca62614b38b710e6ecb1961534f1)
(br 109
(k 8 25 0x54c774ec3d8b11a6296b9a522b42bc871222e64bcc287b4a48a852a765dcf111a2649c94d2a23142bca8992a4826c5a93516e17cb39e252c99864a72192a4a7a18930e94a221112bc9e9772ae5e4a4a5a052a52ad9a72ee55c3a88d29a4f48a8911922c4b391158422a57aaa0b195e1ecf11024b49c96149432e9d83e85483b9e271c2b89d15a1ec9995e4b8949262cc25d2d14b32ca482529fb2e524af92f266d38ac94d5dc0b74a4af4445dc87088aee27491054a6a4443c4a693aab894a8a98813d55c498972ee1f49995b24a579491574ecb6a5e3145989ca2a2b45b88a90225e548ac9352e24ecbe9332c2454438ad1522dd31131444cd1531312745486710e2dd13)
(br 154
(k 9 33 0x13d1b211a8f9912662b2c089eace524af2f24e44c5710f642c538611024a44a4c309d9e2449131ea15e4a440a8a05d9e219ca5244604cb0579e21eca29131124e825ccd2d415e948f14444c4949112b46a82e49d90265c4a8af27223e38864922149324cd2aa172898898cd0ee26c5d9870f642c978cb4c44c4a592f1613255713f2c622ca58952fa1dc968af2264e4b28408b954c8d89d0874a4564a712f25242d313644549888912f2e44e8aba96136b18ac94e4ec6589d96a789520979b21b2989611aa274658b529c58c619e225461d2909f8954c4a695f3064e49695524a47c4e825d593c462c238a72a257d2f65c08e1723c4c59453068f86ca8658ca9853a5ec389721c54c978f56dc196538d952c0c34a48a8f1132355971ea54c4d88716a9e865cc315e15ed389b1723d5110d909d3c45f1290af2767883d9524f48895f26626ca58a71963b8ac8810b91ea172a889d3645c499143604b194b0ad0f4274950870e2a2829d292ca4bc6c9520912bcb09af1964a4538b527a27a619253c42e494a2a1ea88ace1ea4ec498b3a3e8993e14a11a2eca58a5116152a295909542c2b8cb14e2a64549b3c4889891ea0a55644997244c649652dc2760b92f2c3997252ac8a2a962964ec4fa62329252aa584568f51362766693f08f97f25a24c6a8f55646696117664ca291b29230eb192531660ca58b721c1e29d93f0be60ca891f296a9854cc58a9a36444b995f61c324b70fe2747708889529c30cf14f41724e46a90e2748d93113f4eca599727a57d130a99b24e4a49830ce57cb994b32e42c9ea5e0b93243d4d92c24fc4545c8c319a7888a8a74a43d54b0d911a32c3a8ad0ee3246a8979028991159c4fc5c9531315146493931625e3c54910b5544bd3d0b95843c49d11f1ea8889e88aa62a5854d154ec3d4d525a07747c58c6aa7a5451b55cb3)
(br 89
(k 9 24 0x19aa893d5145c8f514d4e44d84f5295cc5dd3b10b1863349db2e52c2f64387f4bc4f5131552b6bf961043a3e8a833a5a10e4451b05c90e0b956d29236454470a8a5e9285ec46894a3e438948ad13e56c469771ea5cd871572c4a289d0ac95a5147897371c6a95f0f165d310a2a5e152ac88d9b22449c94d1ea2364bccd2260fe5884f95b4444a56719258c9d8ee25227a9d86f09ea76334c913d44cb289e9ea24ad389e84e27a4a428a6490e334b98669e22169d8f51728f84393d15144cb28f511c21c7a93b61c4ec44d674e41594a5672e64ec515254bc25259c8727a4ec3c51f45426c6491b11f27a9496e12f3d49d9610f15148aaae10e14a948c316a2bc4886f2ae96aa629c54cb08309770a92045d94b27a2d4b3a52102ab832aca2ca3a95116124446939048986888a58a999a584c916125e4b4f507a992322668a715e0a932461b7a32c4f96512f544b092d2621249ca8a0a5a52454969392a4b70c28a890e5145d89911a2a46513b27eb08912ea23692816ab89022ec5794d1223252f08733427cbd85d26c4bcf52ae25e3645296122a9c86688db769888596e47cb91670b98eea59312a655c488b92ea3349c93d11146c4451f2c2102295253c549)
(k 9 28 0x19f65c4d8ad23ebd93328652caf9732a612e7a87a96a32c62852a8a58c8985698610e5ac9296127a4bc34c771364cca294329654c899732be2b825d1f19c25db7029af644c4582e1292c41154c49e88925e948f51225789e82046930e13c2986b4c49294911221d610f554c6a8ac8b13c4454b09293144c54522609121cc31291e25aaee08e16c3991f0d621c1185884725ec388f87623e448898a626cb91391152525244499327235469943122585592962547893d1361593c4a591f2e64e47a8d517234c489611366184a5594cc2e47aa5e2223b815a9495ea28a28f549489ace12e098ada45456961564b29852e654c0f14bc5692e5855b4a42655501a49dab28a92f11f3c4648892c432e9895552c47d45058d292b6a295559c17298a4a17266864859c651720a2a5e21ca59150ee4091b5c4454438f11962dc295814ec29c9795e1363081e5595852912224a2bc5b99a12e4bc1e49d91b15e57ca199127e14e979455ccaa8cd35298a9213b4a42c5313062dd2d13144c44c6a861c39a7e9d894aa62dc53a72548a4858a6245557))))))
(br 143
(br 104
(k 8 34 0x14d2ae23c2395310e5dcb496b0ba48c59455d331aaac9312a4a68812a24e48888295a2644849d2165c8828ee324658b104b93a4e4c58d52a6514649333d40ba27e439722549792d27a544a99010ea2448d8d52d42a45ca761591724b8771524e42b95f13212e588ba9966bcc187b1b23242746c9660fab1a2626644c4a8991024ec7a96e11b2e4f108d92e2e4b189f15a2ccc30989352e42387725e3549e8f12a61544449d0f55444b92d0a790e12f13accace54cbb93d44c524a98d51392744c5051723244586aa5a4888985dcb912344c9e90e57c44db729e10b24654c4fa26b382cc9a8ee444f508597244c7ab5eb1825c59a2652498a3612e27c61c872ce6188282f8972e5331052b215a25c6594d1662753125a4e44c51108753c3b88291130c2c5010c342c444f555c25c568a92dcbb)
(br 144
(k 9 27 0x4b8bb42c42ccd5649c894a22244808a918b44c1025c85d8cd226244ab8af56c9c8770b927d7d1132c64e8948a6111524f113b19a97889a364b42224144fc675533348923609a8ee8d9772ce27e5ca261532249d08927e58d3b0a893b2aa415535b4af19a4449a8892f62ec8d9570b15a49297f1725e4aa9e20890a55b53b4a446c9aa5e4b45644e9152522e489a72cb8948409a66444288f1761626693527227c5649130c2b65c8c58d23342992f1e246d330a91e22b2808b51625343c86691212a162528529525452913544c0af4a4653242c49d1110af4a4c361454c5c4c9113444e493b13b4a4334f14f404fd532a24bc9d9624d44fc9a89f2a44784fca511a7882a53f16e5449e87946c9cb2e3b8a9a9a2a6828b94c426a0972a45ba0a234499722ec4e92d0b930c30d2913b17252822854a2a2cc968511865444487514a5782a52926a24458a020b94d499a3609311242c9d9522cc204b1202668968a923617658a264f44ec5b4ab9512aaac91327a1d49a8514442ae8d992568b39872b62528895f2624ec968810ce4e49a89f8871765c8b714e05a9021ec3495b1864943393911a294b913b4a413a9fa264b4ae98b25c97866c378a716e2ecaf87b3161a4b92724bca988d14aab8ac9511764f4aa95736a5e4af89134e0d2cc87712a54c9c93511a4bd33014e408a52aa5c93f1864e49ea224d49788d0ee54c4a89f34cf5)
(br 154
(br 89
(k 8 20 0x3292913b2bcaa8b93265fd3f01da1644c829972fe5d8c2ad63548d85c8d50caad8295292b43552f0f1544a4a162749c8d510b2e453d311861728892f2020535cd1b0a515e30c888671261e28d878932274458ee2224c48095aab86a8af0953653d0bb11155c6a95325258cf50bb0a511a788ad1ea5444fcc91454142ed1313a2263d53914f2763d4bd87a972888a495154c6a82a53f4a403ea88a99e24a4b8846aae30c8893f58c2ec578d525280ace2b212f5cd1b1314f48293b0c359c7a94e036174b7)
(k 9 28 0x2645ca7e22c4798b1ea2768599915a1d4529d71e2ac9733262e29e94536e414c592e60c3322ed59326a78acaa657c41488ac61e24052f17334c1321e25c8d51022247a8a51869f844c6727a3d4568891324fc618cb58c9c8569b210e2e4910f613a3c46c8911dc44c8a9051b227e5c8d527a3d4528c312262c3d95325c3c5830ac9010fa3547916a414d307d20230c5ca5eb382bc5c8d52723c49dace2ceac93d1ea998bd84fd051e25643c57b3264bc2e29f90e3d5671594c4358c0a262f6cbb4e21644c6c825d874c444832d1340432c4f8811aa54c47ac620a44c3588f1023544983995a3b8458973349788088b0911294056710119459d2525a5d89889892e5251b15908759c5a88597246c6589792e788978acace2b5330899050a4a0a998ad0d6172438cd59c8d93169c364a789d2c64e48085250522c3b8c90b390e4146489d2bc4047908591b20a4c45697614c070b915e6688292613a65aae15e0bb4051327259c788b392e46c9d9331315646696e548619111e25ec6588b2ae1a62b4b91922ae57857ac625e4393d16e46ca702952f0a21f49c989252a289f13912e1d41d8a935a22c0e6808a711644cd93125784b8b3a02a9806cacea299717625c732a68098607314e30cd90ea19c3d8491524884589fa022b85d8529a60ee5689327e4cc810a723c20455d310e2658808195012bc8996e0910bb4c4449b28d89c9ea0ce4044fc4894a8889496a15e56485939342444cd0810514445b93a0bb2447a9130f24b49f9332362744c849aae32cd502dc248a92364c55703e714cc97634c2793327e0ee2a4970d32648a91127a12e4f89d131197234418931124f454c44a9e12666814a80b4a24c439591329789f2220ea4e95e14a0a491a8a9522443593d19a42c498d31aa1ec99a7627a5381f9112d423498945216224cb3c495))
(br 89
(k 9 26 0xa78a293146cb19832d6163216334b5af64b480aee4ec8736e14d46c88aae26210e5d91e35453c9d8cd0af4448d9e22364bc5d91527242c9d9572e422a404af2c656c9dace1311e2bb96524a2a4a48cd20a29aa2898867c372ae6c97632420a6c9312bc3644f94f29a204588f159c9d92f0a51e2324a6931131204588d511e2ee3c4b28b546c5c90e0af2a44c4a890e184788811624bce7a52226564a492f2ce4a49da0211615746caf10259cac8aea982224397b326a79132da514829292e62b4468b12a607a1b2a28cd25221c588ee30c2727a8888a99e26690116205d2445711109954c948954c41e26691511a54c58a760ee54d630572e4294488074a53644986688da62548b511120213cbf96322a54d3b1452021dd670813d4294789994a4134548932e48722c55d5b02b866214b28ae4f45151320a3347709f20c2948b04caca648a907909d1146f0992e42944c86f0ec4447512920a14c8d03ba2227ab290155c498a29860ae22c3b9050dc59c7888b1ea194ab97716509f3645488d5ec8993b0f12761e22b8c929a55c89b2e2da15d594f110c4444c9312522348a894a0a56cb902b30cb190e2624a4664152bb97b5c4a493133a044ad88a95d1523c49553c4154510523489a361223c4335512620b95651522656d532bd3f05689299a2555327a5b85788a90b20aa28f11724c4a7)
(k 9 31 0x9905292a0fa5891330e3b90508e244448829721e2114c48ad20caf1a31531e23ba6615e1a6419b223c1e28890120a2b4b5881226294530b11723185798632c3589316a1964588881723987d2522d2524bb9932622157b2c68886c996cc93b0892445296d28a2225142c4a52ea44c489934042e8488d91321325c8ad11a44ca2a2a0571322c45c8d908eb38cb1225152309954c14a444734142d42e87a8d62143d47115e14a6288a8f514c2c4cb0714f48b1291b26190e1155eca69291861622e4618ae0832e4564aea5264c2e53359c3328888897213a8aad63546a4f10f54f415d732a615954c6c82b43922a5c87a92234c594a68a5089972be8ca2626a86aa021ea4ec8886517234d29039a765cc989e2cb8578950991dc6a8930792b4364c309515e588809110d6448a999616a89835972bb92e22a29e2dc4795310e614928c50ee0f664a0a5946a899a764b49c92921610e172859052725d842d291aa788b191b25a55c98a0230a55c970cd01623b94a224b3aee4580f229a9e12ccc83919259c3e8893c46c94927246c325012620d22b44489604b14a1447314c22c2889910a2756d13e3b838894a023783b91b20a4c43888915a2d83286e244af0a52364149c852a6210a6286f2b22ce568b519a2046a89111c22cb90bda0a2242453b19a0568a89f17246c85b0e2728982948b1ac5dc5dd05102244858b511661c6a8c919c22c630988ee9982bc13d652ee3c43b87321c930d912646c8094925a3548593955c44c3c9961e22622a6669570ac92a16c379392fa5944f96b2bc771052245146690e0e62246b13b244318949261628985299619a5a8ac95a2525c8458cd5cc974fca90948f1614a7)))))
(br 151
(br 83
(k 8 24 0x29211a548d91028d8c311b2e4ac8d51620f146ca5a024e5312ca1669d92d0999022543b89d19224c6c93d2622a48d88d95e94846c5ccaf2ce34d4927250478a8a12e9289d8d327c46c4846ca6a5949693924a4f4a196f13e59ca2a462626d83225494920221c338b34ec5a8909a30a2989324ca9772da4a5671665ecaf08934c2bcf10515672ae9d88515e5ec599232e4292194a09652ae214d31891b62e45495e4b44f8b31655ec2bc7728a3c5590b315726d31078ade404c315726256d1b4342968d921162828f5)
(br 75
(br 134
(k 9 27 0xd318c4f85ccaf2fa354a082f10224c8986b08911c4d8478d32c53f13336c525af2ae34413ca997602a5572c53b2625cc4c51b15b564a291313f30c688ab91b2ec7713b29255c5791b226344b51212264945bd3b17f27c9a9532e4236b98d32361e242ae64ccc292125a4042b24d96236c8f1531044f89986991e448788ca13523cb50851725d86d8dd972224470aca7e27ea48bb2e615296b522bc2524c48d93b0bb2bd733761e24a58504fa4a21cd30af36c19521152bf82d53b34454d57098a26484514f124a1e28d8ab97627e94894a6617668835452962224689523bb0e09b524ab8af1391724a46a8b518627426ca90a92523b83b94a2524c865089404564a68653c53b0aaab2504a48992ca6685c5295cc4a4db26a514664b99411768984fd132ae204d159c0aca728989d1a655c68ae6282908234af2422c4ac8d11722aed488dafa27d3115942c2c4788bb5944c5290af1a261830d312ca555251752f25bcb89594b426c16f2c480ab24a4af1aa04e5c8d11022744b44d865172528b512627c1025349511e614b28cd5642e9252c44c8548ca3544f86b13a1e26144c94a3445a82a4af24c59cb69729f83455736c2e425529272274408d510a3c4494cd0f627c528930ca6982d53f0ca1dc92840a522bcc34ed97)
(k 8 24 0x2a45287b1362925c8a4a66948a5a6a858859a62ec8093915e24ca984e85784b4732a45cc950b94c4618568b93642b85c93a9f89a91e0d94d45490209f4045c9621b24057744cab84c4a92024f43a9510a95251b0a91361528d9e22724b42ec5c9552862a45688d0ea594809672923d5351672864ec4c9592de4fc54a8232e6a8ac8bb2c4365052964ccab9a20f14044e82e498a162b2928d30b113e494f128616aa9a7614a14a80a92202428535592bc4985353146c5654105aab6524808931762bc8d8ad36a655290989528289d9a22369a85296d2b2494618d12362764da5a3d5211672bc589212ae808771263d423d2d13252454d312fa152408579e2274a59291a64cc5a8589a2494db))
(br 67
(k 9 31 0x5da922528084ed212ba1e26989b0c34b4334bb26253ca2a1a54c808290d6204c189b2f634caca1a42c6193d15b4c47a8b928a524545531aaab8aa8d364c32e909451ea68c858fe21682882959292514a193d1925946c94f1ea9a820c1dd4f2a22046c9310d624d5727a27c4789b32e2e44e478921131404c992d27a50c4f8d92ec7aa4615b29248ca989b435251211a62169f95352c09ca1a9f8b326a2445a89d2ba2e47a85c93f364408d559c9895344c08e9893d2b653cae89fa1a2da48cd096527a5442f85293113148c6a9661b44a8a4a8a1493357d0be8b328224cae8cbb3634ca58b96dcbd93d2a236482a9eab8ab94f32461858866a9e1665f4569214c455cc330629ea28aba7a3649490215d65c9eaa60b9174668a92422d44490d30a5f4649654d4404aea268d8514248b14a43a9553063c455d652ce5643653515e50c4352d2724ec43523129414152988b2a724b46493b1024351314f10d29a514648a4a524b51b28644c52d3511b364b3855d3f2bc44d3b4043649d92d2ae404a9aa22024a49f089a0a928578405574c4968c30a54ec8289d17227694a420a543443481296214c197912a2444c9571264d4a891b1b26989289d3d452c698bb0d3434929572424ed0b61c24c414a98f127a4e4bb2ae1ea90844d672ee55c7894f1eab29490909769684ea964ecd1)
(br 59
(k 9 27 0xa7ada29ea090128a5549e9310a55cc6889119a5446c8295651862c4a888695e2626c97d1655742cd290a534296a36266648a0a0a12d1314fc5da1a908f51311212e63350d14f4b47a9452a2a48669b60af4ecad9592623d4899734942944ec9f93661c7a8d11661a2898c30f68584d93b405892ba5cc618d924a4f53f2a2226829531e2578579b6252858d10a2a265983446c88144c344b3129434999252ec4944ec92a66a484289f9052bd2313b14913b30a57a1a2cc56862d3b42c828d14841669f9eab38ae8868a6a624f4364d146cac889a5a3c4649292761929290b1314846d8898624b995d2d25e4949351866646d95e64c27eaeaca868d529eb38899512424a46a98b29ec38908931eca98f565c3f88d9452824e46888d8d50d91021cc9c895152d093d2a29885ecb330a354528ad1322249c8a92ca405351921b22a4689792ca4052311b4cc96882a9e2faac8db27629a5f419aaca422a46a9351926345345d8a7ab624c2bca932e5549a96d27e4844ea462829686259319a20ce189335626cbd98b2a64fd650cd4cc595451a216212156ca2955080a42c294f2b2264af2ca314598d14ed0d0cd0d14845788da6a3549c8909e24b4a793b2b261829490a1a858f555c1496dcb895d3965944c5352a223c176619a22629f95346c999250bb42c485292763d54b)
(k 8 26 0x2b61720db53caf04c95e6685b0760fe598d3434a49050b105f14f2cc4c5972bd1b13519a5645c9b21369d81cd4f0db2429d8d11aa9683f8bb42c2465d8d611b0af334b31a22544292d0e613c2bcdb29e59c434d3172414858f625a2662e52120c7a82945c9714344c8b9890aae2ec8d847324a88ab9850f61fc2249f3c4488329863642364cc9ca1aa293b2bd59252365672e6204488c31aa21a3f8b329646c434b3a8a8082cc2f97b33668d1b1a66bc359771861ec6da6217626267d1b36630c2f1671572ed0b0b9a8a828a29672464c446d351e29e85c5291312a220c99aae3c40ed0118618c46cbb1014b44349f29642d4f09302f94f55c8690b20a5996510627c969333447a88f19c15e36c8926a2de4fd730912e4618b313f3d4ae94f1b234513)))))
(br 83
(k 0 0 0x0)
(br 159
(br 75
(br 203
(k 9 34 0x45915132554554969625f45c8d50454809912c224214985272574b1564469732aa264565651aa4d4928909255050d1012b46882949695556c9a9512e634a9c915202888ad9b21528d94327a13205b5592ea86a76204418db2c409ca2aac9622955308aa766a8930a94d42b258a2222246d6115b10e618d108aab22a46895a222bc84c8d131a5c4868b122227c6a9792e446c8697914a2e49aa4a22a2e4d913511b2e46d95b1aa1fc569251b2a88bc8994f5310868349115846a9654ec5c89d9865dc435153325e4b9825a8094b1b6254b38c32a22e46aa7653456ada5546894324a4f4b50b922a4946c9392627a8544a9ada5fc4c83bab62d44490126a2b4434652222da6753116d2a24448688921c59d5d057a22484db15952c2a42c50d5844345fd155041bd54d152969291b1153d4a193d4a482848458458559434a0a765948092d0aca422a46195d2d25044c8d52ca4a4f12aa50c4285653b13b4a45651512a888d909d9722aa90a6a1b26584a4b922a30caa8b112a5a93d065a52484ad0b10b54ec554869722644a8ad1523649e9653342c427c459a613e5c8cd09b4342768a92925a5480bc8b15c484f14c408b4a49f27652c669ea8581cc68a429dada36c499791025a47a97319630cb28ad0f22249a9112a225acc857896aa626c468ad404444b91210ca8d85c89c896b32194392025d468a624941725899a057b2a564b11ea2144686f1265d48293519630c68925102335410448650d654cb6a1a27c808d11623d45a9252644d4435411322de294b10aca5acc8b7a4a2048d9051725481d52d2824c4d90ad09926a5a85c99a2142e51111146c16cc30b93d43b8cb15e364910589852025bcb38a9a6a5cc2c5254ec2a56512132c428f50a93648d90545513)
(br 179
(k 8 27 0x2b24d49e9711e20949e2a497d2ba4ccab878aaa294a69351a25853b2b60f55dc2bc525292ae9d89d2a2534b294115a2525884a57d30ea19012aa4f42e53909f2769a84d9a2888525331e2b68909862766a8186ac9112b6574aa9412e6354b292526a2b2454a49411525bcae9734a42d4d114124ab0a76868ac9214144a44a5251864049e8d129a354529055144a43994a4a48a9050ea6744289515926ca489d0cd105210b91944ec9f1b2105484890b922a9a8cb1012522946196d2aa5948a8912925a8b6a7a276334ad12915919a2b4bb95548480935129594174d91965485c85ca5230d450658b9186949ea8583284f9225b48a9052825ccb28cb1714041a4a09a22646c8ac95221a4a945056a2a1b2a28b90914853511536d13)
(br 195
(k 9 26 0x2da53488962554a49432b619482886a260d94a4f50a53342c4ad28a21a0f14ec9b121344a99311b2226548ad12119a4949a9651aa42cf513b27cb905296a44ccb1291b62524954521a27c7895e2261528a88a9795cc9c89f13b1e2332d9a422e6b599313b4946a9291254cc56c186b0885ab6279132d64d45848b10b2544f854b9a1aca5852913262b98d10a9129564ad54c2b28684ea6a5242b69aa8a13a9088b2e24942c4812ae21a999291e22966ab4e3b85a89b28a4a49883b95a22c1789896230d1b1bb05651526c54d3525a22a94925296106888390b51942c4db2b69d9051112928d8548f11a24d4529011724e49690d2225ccad8432962d44188b67c286408d512a264d3196242618589111721025a8448ca16a568659524143d4589b28991e252624968d52a63c46d8a91512cab68ca2522e46d89f1aa3645491255443525111334444ad4ec0d3434889592429da62222688a48d12b64c4968d524a7a856cd3116354b287aa2a24c9696d15232caa8a50ad4c44d4a5a4a4381589aa2a6186194b2da8d86c8af0fa3d4a29432a25243a8b911a5644ecc89432de908a525a3543548da6a534618d11124d85bc5689b4ec4eca515536c498cb14b2d42769094d334d39454042a69888da8a82858836cb14ec454c323649426d350b9a62484404689210ae2b29d92d4d48daa6196204e28a924a24c4d4db14a46c8d20a25a45492aca047ab29d865ae269d6d44d7f)
(k 9 33 0xa985852d2fa2a52126a5040fab6344444ad1362e4b68b52aa354b2a765249e97b0d109b1535fd1b0732fe8689eb8e32c584b94c41dc9898627a4c55912d262a286889d3d446ca2a0a3364ec8691b2724d4a493d17f63d151852f25249e8c30af05d6b057a625fd7313550c4c4a889ea262b29685481c8cd1e2544b29411214c445898a2a276869625242229d9725648f1962760951cc8f1160bca89651aa5a90510d1711e22e45290521a4c48f1b2928478a8a429488989530c1314448f46c4348db6625a33e4b4b08a929216d211964ec9289d931434b882e5592623d49d8a571c8da661554c46695e26623c2e53b514202908579524cc948d51ea5644ec9f10224c1accb1a230c2951313113b4348091b19a236224688952fa414531153d44957109922a8984d9022526a896913564b113d1254cd451dc2528a96916a294b284a4ad172998b10888a5525211aa4044a490a1a252b99432aa252354ba8f52865a4aa9415b4454999612aa2528095154c222999412d630cb2a5a2ca276b8a4a266a28404cd1212524453146c434aa9451862e54d06ca66515052b225a25a88880a422e44ed5116546c4852512d365135fd770a291156c5045842d5592e222c8aa222dab2823cbf9b61dcd191b4cc4cd4524a11e50d295dc22656577236594c7aa64d5a703c4b1088962669451ea11e61890a261724c8d90772744ec275214a46584a889a424f4b51012b44ec488990fa21ca49451722942b4b519a55ca95dc9a89f0a956d0b))))
(br 67
(br 195
(br 141
(k 6 19 0x1625c9b2524b292329a292828b51755144c5131130b34c511149434314770691222d48f1290d94c4a491116c908a496d1534c464898a222a6809212b66684d4b517213c3b8ad0ad4c42d98626a484d3)
(br 105
(k 6 21 0x4b2c44d8cd29a15e9a8912ae2a6909a71ea52427cd90b544456ca510b31427c9084e93622c3e88698a5149a8db15c4985a91e22a9282046a8b114a2d4328891ea56c859114ec4888f2723644c8af1265c905)
(br 71
(k 0 0 0x0)
(br 169
(k 7 18 0x3fa5a2261fc85a422769c8c79654344b444cb0a423283d47f29636c61a527a93b13b4d4c88d1202514aa94d2fa4e4565931b633496a9e24244c868cead60b12bc364992b6ac84e9ea12252857a5a1e26a89d94b4a42763449690122c3f8cd19482a620c9454989451c54a422d9320a6652505648b42d57)
(k 9 31 0x32624a1ea44c5b286919312b65ac858b314f0566182383d5152924e4b692d2c2a786b24a65d4b01da967880568aa16668a782054f0a54146887724219a2cd0d17b44496a4626aaa92529212d42c58a861231b28a89b272494a492d10a4f97729632c0c51720f8532a22cc2b93632c4a46c95524a2464e8d1216324659620ec454cd16724a9083244c9664b46589d1a24344f8ca29e5a8588ee1e2484a49692ce354948b5404196869290ca10a858931b25fca5149252434aaa229d82a515172334808d104d8b90b9445151a22c43656d25a85859b321014355728632d3110b0a493e8a88d1324c46484d99a2542cd452ae2749a8d11b64b4908d53d427c7a862a161e25144e8cb4c41c424c992e46a922458a684a54f1fd4b2d65eccb8932cc668599ea2e42586309d2b448c598a60bcb38b38ee16615ca292d2464848682985e1dcbf9250569d85a8ad11a1b44c8c91621c94910d216584568f53262747896b28648d5713b16c6d8670d620c2c45a85324265cc310c122598429430d2264cd12632c2449d01f2d4298598ee04da7650c668912c2b38772965485c89295528a50c859ea14c498d12621d87f18656c2391313c2740b63c464a2a16686901086876544bb96513e15c66ca91b621a618cb70c2cd7f09a9494a49292d64d3b1152ceb581d8b3186ad8b2b4e26a82943064a6abd890a9a11564c96901346484869652f25aca48b5a62276ad9430d9a72bd8be99369cb0a222420ba59458a2a324498db0654d4484a8aae244aa8c994f18a5fc179a3192076658560ee3123652909e244aab6609313e8a8912e4455451654b4485251851214551122c3462d82cc3e8c512a2b84f19b584b38244571dcd181599616c8b1290ae6cc239ab2d650da708b08ec98c491315a4847a8d925250d7b05b08c69c2cc5712c2a43b85888d2544882305e314568b913a2184a50d1664189348caf)))))
(br 187
(k 9 35 0x2a42152167459d254a567292224569850a9a2a9095714934c488bea165a45251105358468b3a36443434893166a794d2aa9d8a582c488a762cc568af1b63446cb3a4853110b086a1627669b3a968869532ca534948cb11e30cb5af25449e8578db24233426d3114a52c5a8ad1665650107a8d11b24945c85ca2ace8af19c2ccb28c32d634505094a162a492878857a523d461a2a276908a5202b8815285a522169083b03e34ca082e8930af4446d9590ce2b5151a21114549d054a1636c7aa5a2164084e9aa1169e8498b34048288f25429421a32a88a522a4434a515d29a584aa9252e4488cd0b11962946a961115435311b64b459c9088694a534aa94b1b6204488579e24546a95311e808948d35944a5510c342d3b1a21264444a50d19a36c6488aa4a4b4455211a6344a890b20a458e607a9663344e91518a2e469d632862d48b0d20ec478732d608c61b661154a46a94d2ca5e4b69752b24147894f2aa50cb090108b4c4968d127aa29130294af4a49e8c32aa334498c91aa0d94c5410d243416698a224945d4949255144454d2422a64351309ea9e19250488a0a3348990d5951b)
(br 71
(k 0 0 0x0)
(br 179
(k 9 28 0x33421a578a685693e3489b1a2116598950d136453d7114f1b2b189489f4f4286a79512da594af4343599d15a204488d916616d010f116665888a42918d310d30c4855b10d2825a4aa8f114109b10d2ca578cd272918d51a49a9752fa2922757112236426c548b314a8582bd852ea34c5698d202295210574af4a4598811b63446aab6094a1a274a596221a8088112235478894a162b46c8d12553b0a59234a44884f9723446a95b2427a8b08cd0d116642cb91aa34c4a8c32b6828908551222b44e55d20a36c6c8a93264d45949d44c3645c8a52423c49494919a34c504698f12e22446ca763d49ea4a0b342c549352b6244668cb1862bcb08ad27a32468901226a282c49b1720732a46d8cd2863d48981cca92e44a5b306932c258832bc4ecb308b5146a8579a611626c5c8ad1669085483497232c699050f125248c5993d1ea50caf2fa35434d4516344c22c658630d6338918579622a4a48911ea2e44086b03590513a5c8a92c24f4b89163993e1135141325693e6b4c49611aa26c6993d4d41727a84f9291cc648d9086664259612425685143b2745890d1253142e48b0fa578630f51ac15d27c7320c6a85c9a61b6668648548d31a42a4b128a13c898ad26c15e4e9961382822222facea52434a4a9e4847a9552865793d1021664d880a26334a292a1162e49a8910d916c9e85ca421166687a8e62e2628458992aa55c9e8d52c42cc672d62b4898cb42d15)
(k 8 23 0xaf0af484b09650b10cba2aa195515153c53cd90ae95e3641fca6a222b2b6882aaa20acb93959453ca89972c23449c84e9b222a7a921504504888f529a4e44ab1a272504565151ea4857905495e51422d0d24215e828ee91821a4ab2253c22d7f2aa354b496b34658531292534aaa4619ab09432d653c889491632ca584b897915a5d5411234e423490a6a24252886a6254c6a9454044444a9a610d282909352ca354a28c356c9e82e5311532c480965192444a494f1312743494d088a9e2fe584528772f26450d32e6acbd9a30cd28a5493548c3356d0b32da9e9050cd1232a52146c2029d94515a36c7a8d907890d2b24453b4846193d4b448436422d212cc628831961ccad96b17230c1cc3ba2234d0b)))))
(br 59
(br 187
(k 8 30 0x34c6c8cd10d2a42a52903d19c2d8458e6204b58c9196314568c30a922a4c4af2aa588ad0c52747a94b19a354a984f902294648c3094a22484a89151025ac64a1a1925c5251152022a43d1a22cc478930bea2a2941a4c9222252598d125a2fab291609492d22c8896252455cb32e22c26488119630c56a169d90513b2623349e925514334908b11454344a4a52223449e8a29ea13d2c5310be9292ced1864a4a568668a921a8584e9454142b20b164d294541a4c90b13c44a42549d1b23c466893444c38d104a8662a52d53d330588af126989111862cca886aa965549e94d1e21b2928a58951254f529092a528289991134455d2146c594364b30a919d13)
(k 9 31 0x1974846a9052e64f4a49392464b44286926a2749b0f1254a288a98a364688628c91012421946c89d102414a28f126a18a5149a9921e299866a36524334ad2e64d9520b13341626688b2b6234a926a415310cd3d4242529332162b48a8f532c28a8d94f26a4e47a92d06c9ea91827286aa64453b0858fe51496a7a5981115653b3464149e9732d65f4b48d51b22643596246c7a93534c4d46893d0e64e4ac90525a4841fd0b30c454276baa82294968c929a52448d112722829a8c328a3d44344a8d92025e47a94d1926688d88aa1a504aa9c72f230c7a864848a22ad9234841e2909232cc14125a4eca6a464d50d1663d466886a4216d4353118621aa984f28a68ca4ab22429e856523414334444b12761626490527a564275212be262325534ccaf054992254a282548292119a3547895219a568909a21922b8138348d51e22748b20a4442d9a72c46c93612122cf50a919c1225888520a4f827c3350d29a1f4929732f25449e9652ae244809051b256c859626988593b2cc8984554913a224a09731969197d0f1364548411161b29a888ac232420c2d8a90e6624b99624e44a4504aa9332ca574649490f1565152c29d85cc6c8c94a50553c16291869a528095b04aab6908b3088a02242444f1079324254990954d42e891ae607148c48c992f6544ad834a424e42e9732c4505334344cc94a8a16228a868d927a295250c92422b4468d9202444a68b320a6684a9492a25844287511a244ae9450b3444f517d0c906489962480852089404552ba8697110d1924182a5652f26cccd97d29a1748295b2a227c348a5514192a29668995e1622528689120a514668d924a3546889b30d67))
(br 71
(k 0 0 0x0)
(br 51
(k 9 32 0x122598c918a334434a9172414056918cb13a3244093d20a1324a41d4c9069294488810952d4118c559c688b91cc2645702ca09d1946da76b386da4612a869312bc408e63d43185b0a63448d105354076578a921a4143192103d2cc2cccb17144c628b688912222cb91135142f65991320211c6290d1120ec951a24f8948f525a22498a1609f1652164948a8d90892e53b59c988cd1ac44d610a92249893d1ea1b64c4cd12169c5a9231cc2bd4f0af3145c85b0c61b4408d10a52cc6a90b0d6178548c908b0cd4ec154a50f21f42d95b0862b6b187a8cd59465da714111c505131aa5980769d91359c4082f36c1e49097229e2986301992a0af07895e48442869234a92222524c85794a4f47aace13b59c288232464e898972204688d5216244178e632e12a4146d93d1aa42d673146f19705995e12922a244808411b64585c9ea42ca780b08b2cc17a7610c3184c89633411ace14c16c47226c392325a494a09292221746291244cb289d1b61e45982944a966454d91023d4294c91aa15e4884596a3444ec669311ea85899172418444414399212822446c8992bc788d10529964581cc9f0aa364409bf1a24341797218a41ace998266578c9202399211b2244584cd09f2e4688f50cb16c3182252120a334414a522c4cd572160aaace4593d30e5148285328211c8092d24a434b3226bb8668c929a4ccbd82f14f19a599770b64f4279050d68d8cb8918e621a444b29cf1aa56c8aa764cc9304fa7644cc30405232b2344448c918a20c6584599a4f4998f5186a792121636c7f)
(k 9 28 0x1554ec689624c48d8f510a51464822258936224cd0ad53c19a4d92a35412a5693227662822d230f24544c8cd2e42ce699772865cc8d94f28a3446489543430c2224d9232363647a9623241d8c52745a846c13a4d8661364c8a2ace3548b13b10c6d84586f2762792d2b630c5247a87aa9e30c7f13b20c2f630d1542cb307f246868991b22e49d93d2724c4a1856523276cd9052364d9c32b65ac32636c9b2664453530e5ec6184688d91613a2b47317211548c4e84e8694445c819a364d83349b1b22c50504e8f120a6d85e11613219a1abf85f4789b6434ad87f26254c8d939186e389d8aaa4654ca19492362789084aa464ec254cd05e17f324a48b91324d9391b64f4b304353129a46c33159264969051722621662024aa7636ce19932f62e47a94344464b2e266276909732d63d42cc6d943272484434a7ab2136b688a9ea41480a4656c6194559c64c998455312364e4a690565ca19c709e276b382f25a0de0deb39051b64cd210ecaf))))))
(br 91
(k 9 36 0x4788d0ee21c429351122648a8b91268687890221a458b78ce4f46686da460de24cada223263f88aa62324544264a688914a788c93165acb986dade5144c4b927256c9e8648b90db3c4c593d2724549aa222042bc2c4789b64f4b79450ce1fc7a8b510222d2d55c0ae5bcb0866a820ec9e93925a4c49a8969a65789892326a2d4319291167888f28a204a9a021a640549016d0d246458db1965485890158c101192aba1a03b4344e92d22c2bcb12ba3d472d312221a49e9290c658cbb10d42cbd815234ca0a1636d2922a2e46492d52c2a294a0a054a6a48cbb1b652c9d8b944c2f65d43f94b2728990b3443342c4af0ce2ec85898aee234a295314a34c3c51515d1292229895126a5348586f15219a0fc9c9e2222448bc8aa25240854aea86859d292964f4a692d2223354911532419a918548b14544e93515a5c88a864a6a828969a2998669661490cd4c4a695522a5050d0cd51428266aa64b46b44c57509548ca914964494854a96166828d1042a22294a594d1a2898669a64f51b)
(br 67
(k 9 41 0x5942b446a7630c504954d49e8d5162205150a895eb3983504ad89314a44c668b931e5d4b295d30e5141384695119a204ac878966167275414d4565310764f5230c609aace9193e1b2828504692d611c488a92da6cc9e90532665c9c93b30e6d855d012724ec15eab9625346a9931b296859d0d16716282a522ae27c1d8db50c132504c8971162314c495d1b64053954c12d54d875ec1232a2868d91721b4619651764d5572d244c9e93905793b55c89857a6a9694322a4a4bda2215761c1a96113a27c349671e251421aab85520a36425282b662c6889390aba1a9686d8cb2522cc9da620c1a1a0bcb198f20aab8db50c4c5972bca997b22c4b45d86730e18c4f96728a41445aee2ee4c4ab9a216750d0b2921294ec4ec1b24450b1721722ed2961c19c7313b274ad8834d442c4aaae216bb827d354e442cd120a4b4154969592ee42c8893d44c2525d496976a18db52c116ab9112d2222969451922228282bc59a46a0898aba0cd18665c82a6a8a8d527a4e44b5131351b694814c6189b55d431a254ca48fe17710d5d4a094d4c46c95314921a9694b192296948a09494144351306aaa69ea36151272404a695b2ee154ba8cd26a1bcc994b11242c2e4db89d0aa4f43794b21698941122264434969e236d3b236364d3)
(k 9 38 0x2c48aa1a3249a8ad1312ca1eca183b27a4e436899095454a288b2662c48089c9351112025743c93b26a514a889d1512e464c2f9e213a9884ca6616c2546696691a1a578a099630c2464d8d92024f44289108b254bb0919b6828444b120a15a6d9a222aa483489118a5a44498510a264408d91a221a5a9011aa514568f51862eca4a5a116a583550d30a2446199b25a514c893d2922e2be8811924cc2746682e414b5a36292292334828c90cd7b0628b90d31291294340e620c2748c7a92a5144553d2bc20ccd186b388891522c2ed310b8895296204a28cd19220ca0ace22c61a0a13355cd125a20abd824c8b14a8d85d90d18c2829189e9765bc969292f62828d8d120a5980b9455671ea3453314b4c4618698d92d25349c9751862447a9354ec61ccd11b4b549096a1a5644f4aca2a25a8d88699a4157719c19c6183396614a30ccca5234c3350d2622c468a162462ccb794b0d261c4193b272345132a61332ec5143c891222339131134543d4b115a1b24d89999a30c36c4d4aea2a634a693d0db16213e6c8a92922ba869531229984f95d44c25254a8a2225997b2bc4cc236ba9671524546495943442c86a52152a594127a0ce2ecd1094a96c382ca86a36968889294ec1a28da2616121a989b6bb82761625793d292354a28811322b482a5242c6c94b1eab389119a4c49691b34c3f8a69111625798f1aa24c628b32ca364568bb1a22a52314a6147a8c32ba1e45052d0c94d49c888b2212d36ccb9651866445995d0db4d4b48a926262d3b09d9628a815e36cbc94d48cc596b2f686ab20b112a2b4b597331a1928a8c3a7603ccba465ec7a8811b23446a8c328a4e5670a95245253d11b22a6689687f52c828448d10cd4c47894b27a0f2ae8d927225aa48b0ab22a4b389da2a22a9a86da0a99899899a1a8589993b2b23d4498911862646c8ad20a42cd355c77)))))))))))
(br 119
(br 97
(br 93
(br 137
(k 8 23 0x122565212621dcb089b16e478552c44e93525a12a5088511a1ca151685112422144a8ee284478b713e53c9a95e242668b50b520a5441fcb10ee4b49102bd112844e85213d23ca78b20af1ca3b92d0ce27c5a89d62c62a721942c44e8e52042aca088d21a274c11415144d41a51120a2342045913a6888a9052224d44c4a3a3e5c8938771210a15dc8792723c23cb71ca27a338a511723e2dc33847a221ac178412ae2ac2d88890a3145c8a129e4e81dc5711113c9b1572422ac4790209b1dc1dcab344c9)
(k 9 29 0x2b2909494a4b485926a25253cb92aa8a8c529a514b793d27293853d29434a8829294a2a414ad8a5127484a8893a7a988b28e20af454a49221294bcb094f3244352510521a5442bd2917259c5b9623449691115713d0fe27c8aaa62ee11e5b89113e2ac3f9b730e8889d34e29cbe82faaba229c8a99a60ca5c8aca522724f56f105334344ac8c9252204c29395144a56709ea0a4c52703e8ee9784f5112721942728891e2e4698c924e51494a8e4b51f096a22a792f11e4948f95728e18c3594b14226c284889a65d42052713a2421dd632c4704929274d4222ac94f25e49c529220922854914913d484a790d2a631494a8214127aa490d13a24e9481a5592c42c459072902b482dd5914b4449386521a2049089d136244b192a608cd04b53d08d484979271a458d1f11f4e42545088fa722b44f8721215bc5913a6884e89492a3442dd3915e4945285d19aa2849c94a9627229293a4203323d591110d24f8209422c4a797219a484b78732c260ca195b28226ca28a2a6a292a58ada1a2b69789aa9e2c6bd88f8a713619c4e94125e50cbd94b4944f46292f29658c9a94f24a52527050a42136978b14a42c4ad93d444c945c13a649251572c4a7864a4e1625c8649821428a8608609928b85c94a0a152c4a81394629e5886095e2142c4c94a42949ca5a12a1625652908f12a175312922623584da6a102518409471bc3986893e2bc2e496aae27a5384a53d2965d4a49431624d51713d0b954d1f4450f))
(br 98
(k 9 35 0x9ea224a45b8750f619ca592d2c209d58ca589522e5148994f14f09fa222643a94629c4f53b4a42e54943c2e45325e4944452b1291e444557082a524390f25a47c2e9254ec8b92f099564564790d62b25185cac65143a847c959723e8408792942c24f4871ec4ec8309d27c4a9a614658c77051a3e44c8b92525e1a44185b9251065093b2ae2944a8812c41462c44e94309d44ca78652c213a54c58a1e4ad111fc20a6149694747c5295922e53c5087721a354a29611622224f52b25e49491034843d2d2964eca495921a34c8a8ab2ae23e2b9322c428d2b2ce13d34d170922e51112b2dc9292f2d410e5644f8950fe1dc969462444ea4e10a49c3f8589a6244e501c4a1444b786713e1743d87f14e1f4518b18a113e1fc969432265cc959272ac2c55106d5841a5490b12d444c8505b89ca2258a1a16e3a88894a1941449d1221e4a295e21a44cb391722a514b19571024bc444d32b249493a8213b0874f4af28a2044c84e9271621e50f09e93a3f8275112ba4284e9ca13a8692f151494415491492942747292213a89849c9156449c0e64e8a709d1f4509452bc4347f16621a5c8990c22147292f2b215e3885096221ea5a720589424acac9132224f4af0af244a5a82648cd)
(br 88
(k 9 25 0xa347c49c4e8ac8be97220441888ac24385191f23c2ba7e142bd844447d3928ca89a72824f4a794358c444908aca3eab882b1627e29c47d275bc47c4456354c53c4e51f142948939574bc8b83b91710e13f47d110872820dc2184f07a244a19114c413cc908d58414cb088a8595f4a18a714a2dc45d3d12554c22ea9a2204d49c8f8b714e9891e1114fc989270ab44c539432822482e6aca2e47c9f915262948888b753c4fc9391f14e54d2b08d12a1c456c991064f41dc8b8572562443d88347c64aae27222e21c89a2257c92888a424c4d098f2fa2aeb588aaee59c5b9631392529382c94a4e95e2ca444948455175bd0d1470a7a564c42d93f0ee4349e895a424944792725e5195728645d4b027a9395e495292862e4608a3b3a4fc4a51f1812522e4aca6219227a98b1e4f46093f564a69132c6454a58a1092434a894f28651c4eaca182594ad0b726cab8349a212928e23ca9891182182615592aa8a8a395a47c4c48f9395746894d0acaa658494a7a13d53cb195912954ca188f254455171152c2ba9650a32945aa228782d894857a1e4bc9f9474e42dc23e57ade1825396704790e9f89128eae8b285b52c4349c8a516e3095710f49c10e23d112961acab947136304b510f20a6684e8a719a2445a902129394b94ec28c1dd7312922a27e95887a625d4488a516a88894aca0b92de5393916a8f85caae30655c5f0a72bc102439110ee8689489f88ba525049295d25e4e55915e3348694f2ae3f851c8712543c4091723e2bcab8a5274d3)
(br 78
(k 9 32 0x1111170a695e9392b25e34c5196326a4ec8793112d08ba5a4c8591534c4908b19924ec95864a728889698224aa2a7a2225c844c979271a24ec929354f5651392842bc5b9351721845184e4d125a54c408c143c398a7262294b18d313909127a9f92b14e272988610871cc29d6f13921e2b6b78b94ec29c519a6226a3a2221e2ae908879a293851444d112bd1747c43c6886893d4e4a88d335421c4453d11f4eca294f15744c4c54b0b92dc44539121276594b093949c24e5c94219c92a0a4340d28f97312120a509710fe2bc4089915723e1329893d13154cb096f13d50c4fc53d992ae284554af0b76252b09527a8b8b093d27e90881050a9e13298955242b4a2220a2e49098213558c6091324e415651aa8a88688a93f53cb0a6a50c34d2b1354f44ad0513556c544b49611b4428a896766486852ada2ad1113b5944a92f11145c27a88a3e13d654a78ad1661c4bd8ab20493859d0f2de1cca192b27e15c9d89594f52c52d0506949c5592f2844c4a793d1562542990628e22ea78fe21e4ec69a5a1722c293a422de4bca38594b70a329c4fa1e23e3f84aa2e0de9f88a88112a939820b9414a596514a2043f92522a21496a8a16720a0e645c9ea6a27a98895242888a528a49caf12510f0a643945102284419172b62ac4f4939452bc2bc7f18228a49d0513b2ca358a7a1a4bc2bc8293b30a4352132529)
(k 9 25 0x22621e4455d12d2642d48511164c4448719a16a355391112ae64889a421a6948a6ade1822ca329871a65bccb8a31aa27c4792941428c5593911e2bcbe8c92e62945696f16f48428d292562d4a4a4e2724f4a28d325e51c9584f982334898d510234517043a5228428e142b590f4a4249322923a9052ae4855911754c49d3d0a4a528888b92147c89894a566088991e18286894a8a142292564ab97922e2cd413540a3524c11aa2cc438b70a4a228f8851425a481047caf28469a7215328e28ca59432c21229aa22354bb96d29e494958b722649c5096a2426682ac354a31662845248d07f4143c895a5221e889822dc43850a4298a2a2e449c87832529444b1864a2e4556f08249c508771bd4ac27688a1e0baa290d2bca392f0a152c47caf95b12248447d35262584595272562849797255c1492bc911024c421451a421023b90d25a72832449d292bca8848a1e51c868ab25655c39545262184978d5296204518fe2c22c610a222c28ca22e4152b2e44347725e1724a5210a393b2e45287725a1fc9795726c4146a9222542e44a51f28a5684d83c95a494a69052625049c96505e1f42446514a4b45785c8a52643b8d50ea2555904a4992953d34c1414f45546aa92292b297d0de5ac988948a11412423b92b18f50cb58b34542928aa8e1425183ca5a4ec4a51f49c192073255274a4b09571461744895e0990a0a926a95f22e8a95b2a250c49d4b0f2254a28c929a4b49d8af58c2bd1121a28e11f4a5592d65f4ab96d12944422a95a6263c17894a422b2978a111158c20a88a76276869a608a932205291aa29a2b44d8d2252434c91292ca8885792a2850f304a7)))))
(br 105
(br 102
(k 8 26 0x690828af04d484439772ca5343095115923e4c9260af4144c9125c8db0ea4f51f24d332a645425caf0ea2d45288728e22ab795127a5644bd0d13b4944350f10f4dc45517098ae22248ba3622ab296209920a1328a882a425444389091254cb29722d49e87f0ea36c52a921212ae5890513260846cb11422b45788f176214499492721332c48a91b4854108d9762365888da3e16250858a1e1625189993b23e43cad11b48424c4c89096251cb29512c25bca294110e8284c9820b145cb53444bc9591b24a47c528af20a524c5)
(br 92
(br 106
(k 7 25 0x5894e55ca8a5616cbc96330221d3111e6144c56108214c448c526e09890e54cb9a2aa788a96743c9d89889b4348b8ac9490872b26442f9432ee59ca390f2e64bd4f25613326ca488d1322146284392651ca58a74ec6042b643a9e8d844a3e29e4ed0522e1514c5454a41369488294e204c1)
(br 88
(k 8 25 0x2e8a714a868ad10544450a5221a9995710d2bc2bcd91a209b2e61b452a1a2d2535052c22669b8bb4844852b099ab643515053a0a4544b97947c21c53ac611523eac9215541334148aa7251c9b90d2b222a368a712b15e2e85288e1f4414d14c422a284972224ac97825d1114a2b53b0621748796313b2620ae2b50f25e414a726e2a8bb85126e26c4387d46c4e49b95506d45448a2e0a626e47c9d881116454892566282845649d9021641a4ad0a11ac2bc911264b94706121a4542494d0d628c4c93926253822a3492e1ac5191f2ce11c9b8be22a18aac90e1021ac9b9172ca2bd2b1310ba45c3d9591f421d631053456d09304e48b22a6293113a2bc4886d1022942487b10d21e518530a526c871295bcab8949512ce4bca596f46c828d12662ed4f)
(k 9 27 0x2ee8f94e4ec9b8e521e50c6289ba2e4345d8d9266594991ca3145399b28e4cc9d87b23e304568bb8f29484ca6a14e1a44d93309325c5556f17640ab20815dd450d112126c428bb13a14c95a6211f1b214c5d9894d48a96528a5dc8d040ab23155309da3e264ab8c52722ec8a93128627226d47090aae63c53868aa651d3310e049a765398713611aab9471295dc439332a695888aca12b26413294a7612e998872ca54d6d0d1515050c112617c22247ca3ab24ac3c89d1b2214568372622ca4d88a204a308aa2222a9891b142a5825c4c95d2f213646a364cc9098f2fa21c6295b2ca52cac96d12128a948aca724ec02eafa49a76514629872ee59c43a0a434a3a5e1794840ba5398910e2345641ed7724c126ac8a71362152f2a610e214891211845849d05d2ec5243d9a123e5a44c8d69489491710ea386050d4cc518b89175944ecaf94d2865bcab93f17652c9994705694e1892b2a62344a52f10e0fc42a0a2b226e8891b27e57c565492ea4cc21d6d25e28c5091f2566c85091114e10e6c840976234a396525e9a820421ca723e5944e88918a24d2951413a4b89493329c29979376564478a310e4dcad94717636410547d2b4445ed6113311c1a50f0a7435312944dc5651f21a484468445614c4a2ac614a25e294264a31a2499672a625245c9a9590e652c4593f28e2364c9391a24ec6c90f09954c4bc4ec991a48706f20421c8d09892657860a0a2ed4f)))
(k 9 42 0x62822e3648d8952828b94928a28c3288513a284c514a272a198706c90e9f9334a428d2d1b64d49595e14a3e93728ea788b90223c4b84088924a274a891529c26aa288f24a43c4eac613525a17c498752a24e446941142494878b12ec910b122e184aa885292494ab92d26a58c359471024dc978911424d85795a4145a911132484688c10d915d0c25888725625c428730fa244a59210909623149495d18223c314a729625d110a74d4484588b54cc4a4908992b45bcac9352ca54496933182688908af41429c9089128a21c9b9572d2264ac8852725449e8ad12636468a5e18a9289c8d947c4a458894a9623c4d85383c85d27c578b113651c4f55d4442d45891f21e4bc929652661bc6c9291842c50510a2b44b94a9d824a8d9622948f9112ea4d44294909b1ac9c84dcb1564489450e61945388f0a552c2c65293928a9e8589530fa4e4969451260ce3991511e4a85791143452414aac92f2924d9021620fa5789f26a2549d0a525e90824c3386f13a25c9c95928e5d9113442bc3451f27651453a0a28c46c2c488aaa454a486511f414a288d304454879b61292364d91521e6a89090e088a2a22a8d95326e0c25889d29647c4b9053049c88526a494438a526531)))
(br 109
(br 102
(k 7 29 0x579124843a98f16628cb988f2a24f44c94d26a5948693914a2d44293727628426cc928e090a1a53c959232bc4bd3930e594a6886992262a396708f45c22d3729649c28e989652b24ec93a1e0af434a30571466089d8a11921a4810970974ecb32c42244cc8a94b15955ca394d25645c8789da6e21a6084b90228cb11332a4b28852dc0ba235332562cc9393730a5149288527243cbe96529a4149a8a50ea2845a8c95242c4879a21422ccc5)
(k 9 30 0x399151124ec598652562b45787d20a5496f49c9e93312e2444d9212221024dc4ed0d24e5946a9170b10972421f4c08a92253b0ee1fc8b95e0ca2546a93b1021ac9092d2929381a4af43c2556d11721ea284aa6252d2913d0975544a8a9276898579292762cd5b1572764b4a4a8e08baca4444a889a4252c891aa4dc409471d425a948b314255c4a5110ea234908595294cc2ae5949b2225894b0b222e4148986716656c4685b2a44a4a313e2649d0909130b54f49990d0d52641dd410b315e4a962414a294924424e9890f2564cc2c89515a224514286c0a524ac8693d2a244c435311170ae435572bc262578ea15e11294b1e1051594a4a093d2bd21044832ab2ab8731023544c9220fe55d7302c63fa824c93d09b2345aa86514b697727a57cab93f2c626458cab2bc8695308916c2248116615e3a92b1aa1365545189f2825e49085b0d609b1463f8612b61acaf8ee5dc59a62a489d1772ae88a2a1222824f9111466298222e25c4c8a320a2cca2913122214508af2625280a12ca4e8b14a5272b2504a482a48b252504ac94951c869110b619cad854a1e28aa88949112761d44890f3044a45492614aa58a285494220438951162244609572824843050d4cc24cb311112759443859527274a289cb1223421d531874ac48d771272c42755716f20a538889262a29294112914e8689393d25243455a42135274949791261564a4b12c656ca7a2e09aa4e55c479514f44393b28262cbe90d2a6514c396744caf04ad172a49d94f12643cab93321a14e48887a265448898a6480a126d292ae28c4844ed2922a4c4ac85a85a2769b8a307658c40890a26588ab12929aa284544cd2926c5193a13b29e579370c23a8c5304429390b12a4a58a710e294b703b92d10f324a28ad0f2264a48a39424d9591264c42f8691511f42d48710a52c48858a66414444c11132a449ca309b2dcd1))
(br 93
(br 102
(br 100
(k 8 35 0x26e5888f2a21628d8851721cc3388923c6524a189352c20842094329e55ca281d4b14343f8478e6162a88588ae12428855c8687d4846708b09e3884848921445cb92ce0ae9382c52116449c45c932a219c3f8512ccaf0892c649ca787f082a482b8de15326619c9394b25e51c9b86123ca48ee0fe2dc398890ee408c109320a194a29351725242c51f0de48806a9a9530a78de978a2a4a29293857a428d857ab251c3b8a4a0a4e4504b195728a46c939050af4e490a2626650490890a4a868a28b5947524a993925e2c51726c2e445d1f097a0a2c52113649c5848296d10a89889aea2728789aa3611321e9caca22e46cb696f26623c909655042090d03911b5048b92f14149c1fc912ee484365491274cc46d1f494a106724228aac81fc9145c4d4a128e24a4848d92f4dc484491212bc588a9a1a1c4a5)
(k 9 36 0x5714a0d12245c97711649453d1524e58c1421c9614c42e4911211849e91a0a42485910f14108d2822149374cb59bd4c4a796f2c65b4c388f22a2921421f44289530e14a2bc518851dc47a62a68478a52040ae2054d5dc2356746c4bd27098a368f9251154e426a2049344c28a529412722e456a2e26aa89b226a236528a2a7215ea08569a229ab18d22ee48468849a5eac8a6941292454a59612665b44e51f24e43c5048a87110a1a450a3658c9290d2b2545651210d12425449ca5e2348a89a8d144cbb96528222a4792524e8281d84d452a365448f96712e51c9395922e584d908d1944088ba2a5bc248591354e4909050ae4347510f07746c89aa63041266893913116d262a493925c4788504922a43c9292105a1949a89311e4d8c51132d4544ad01da365790d14a5b8ac85695114d2bcba91e17224d0508b1b45d4174b915c22c828b92044dd0d0a6a424bd7305514a494448b928414aa98b922e4bca89735c42256510d15e4dc3a9250aa20aa89612a65d4b2a822724c4a885ca2643cd112124a2e51b040a4a24a8d89723e114ac88da2e2623a8a0aca4dc4948da1e13324e22c23ac64c49c8a9ab28a845d152e4529b222a10247d59304b1))
(br 137
(br 108
(k 8 23 0xa08970179314448aaae61ca5896a722ae8f88f9392a65f4af94f29650ca28a145c9296724e222a388da5e1424d8478fa2625c96311a2bcab11e2042c64697253c978572a6116b399312746c3389716643ca589b4d46244448d29e52ca98330ce1945c888a3605f444228a329eb897d24e494a284d492b0a49c5c8331364c43148114619d5925e24e5981993508a0e43288d28e49c9794524ab294a0c149c4956304b91e49ca58928ae5041dc8108f1f55929e09391e57aca2a6b889ca221532ac23d611361f5310ab4bc528b291514a204889723421022e93936e23c3e845d272bc7f13114a454889252ce8d96229650458ca193d28e9398f11a56c5155314559c4946f29e5c48f90f0a0a8a43c1bd274d445d5702ad2750423c55a8e4f4ad8a2a3e28eb788baa69c8a387d2b653ca187315e55c9e9775444e45054514a49c2952526a978a589ca3e8884f55746cc9)
(k 9 30 0xb10a1a424c4af131234141224af5f428aaf9022fa97862a5a162b78a9896912a8898a8e22a414a1034a628f84d89e9532ac4e97d21a16e8d99911a112588a0ad251c4f53144428e93972608414b94e42e49c9264d414549cb189b29eb28932be61ca99352c22dc24e5a4a126a24c1951f04f2e54718556c282a993d2c2514db91f29656ca794330ea88b29275dc51d2f16546c09113624cb794b51c9ea722725790d2ee54c979252b68b82ca978979852ac4da7260cbb95f086a5e62d4707747c4e5531394f4b78a095e272b094b11f21a51d170af50c4bc5d46f22e47c608812b65454516e46d5711b2b663cc093911b47c0d2aba7a22e22e9cade142a58b78a12ce62c5c97d29656447d3549d211750afa3627a8ba6a11a4282ac856142145d1212c456caa88223655c9caca27a8289c91b3142a69a8b128650455139242584a789b28e54d6d0485174d4b9444c908d0892622a49088898226aa896f25a55820aa251c88ab243ca597d2de49c5655f28a4f4d4931092584369021022ac570d0ab24d89a92f1364f49392d2628d84d8895e446ca292d2425bcb289f222102a8ad21625940ad352224b4729454e44e44f8911524e89782dd8b4e428a9c92213a9a84e94207726c6714541410a3ea222b647c6914b0b746cac9272a247cb7a42648a0846a2e2b24e4b289c8ea2d51111711c4f50508dabe27c671571262b8abaa24d455c3b99223e27d67096956938e610513e9896722e49c1bc58a72272324852e4d109e91b484a990f2ba5648688114259c928b924e2a4a794b0fe27c4b94525e2dc969310c951ca5))
(br 92
(k 8 29 0x8d90524252c68959102a4890949304aa8c52a665c23d7314546c4848d21e5449c915047a0a245311292b51f0163524892f28291747c879832a29a898862a5226c8d93926a1a290a2223e394b2898a0a58860829cab444305491522444e88891f0e61bc8d18a26c2d86755c26c629420894146288d26226cb593928a2b49a95e21425e5944da6e55c8d8af2ee51c8691522e4e447c62a224a4468b12a2284879260e22048894a2222c45288b10a027ca34a4c522e4988d236454244c153c4440fa266a793128e58c9396252444a2a3942e8a6a8a2526286510a2523952f12f4d41a2588c510a49c4493522a8f85894526a5cc4d8ad28e53c3786726647c9392f29423e88946129204348b10a32948a91108e25e53847a968d9b22b20d147d2f1174844e493ac62bc52d0d29e09d394b105892f484a2a0a28aa88a5a1e444c9)
(br 147
(k 9 28 0xb98b113d45cb18b526a2e89d1521ac45ca125e25e5045897526a8d88d92a1626c8a3242137325050b0a4258cb2860860a52589472364144289d26a8a8509374b42544788950caa8772ae5348f86ca7a1b28b894a6611e9c82ea4a2ce1c8a797b272495312c422a1dcab23e908a1a1e23e034956a193326290a0a0e60be1dc828a92ce22c504305152c64cc1fc6528a53c9c9122525987d10a12e4681d5591cc5d27c3045ac4a88b174479422b44e81ca8ba42674ab9452aa284a09492c65cca79250e5364b2858a660b14f49294928a2851b14947c2c50f324485352bc08128e6c95d2ea5b5411462544693127222e2369289d2625d53d30a2d42b2141204ab0ab2bc379b2274a28851122851508f1312c50f0c934434464a6a1565149790f25a12a514c11a216a9a8a5a6e4e44e93e22a908515412423453305893743c5591547c13a8a8c923e8292215609e9054a49f2362749b94525a1f4c109f364a494b0d61bc3048128e3245192f31445c32458a5214b1acab8653164b4a3894892a7ab088da5e1424a8b09462bc4d4911ad25eac896a1e10258851a3e236988a7a666c857a421624bc9e88128a2344f931414a5)
(k 9 34 0x9e8711749a90d15920430409f16e324c14a4c49570c92948aa7a2a4b09511735048685acc12b209993e468712d25c4ab92d2722ae3048688d16e888692544284995a12a528529222745089495232427a504878b3a2a46c5283ba6621a449434a4b10951429aa9e0649392a2b896515325260a7a2a51f2bc204b0a9608145c8793512a2929488521a0d22149689f26651c2f90f21a2a4911ac4a41824f43688515a274b709e4d4498a11523648885baee57a5227a96867282a792505b96f26619cc3a5229ca09630b1324ab92d24a4d51b04a84f45d53c548a122229c488932bc9c9252da55c8a9352c68b821e09e8b9612924544486512e29d290e64944895e23c4090d5644f46b28e4dc9b12928c324236949b297828ca594226e25c23c4552943cab815d4f46c2bc9b876588948b14bc11e579561571534f4399350fa5793725a19c548a728a4a432a3e0af43c4a53319709553c598b125229d1b13d47c44439aa629ea284a91b2ac9294a0b1102998e521a4dcaa89d322514398a12924b4ba826e58a1e8891f10f2c25153d2961b251446853902524910b11b227ca325e16e1624da36122559829885b91b25e0ba588970ca2a447888a5a25e188498b11524689d0e625e558472725ec4f91f344535211290124912a6a48591262dc469b531a2c4bc94513a1a4b491109b4545793d2c24a5311493245293918a49505)))))
(br 91
(br 102
(k 9 29 0x2620c9152a490524a4ec689232b254424d3921a9985851526e46d2111b6246097717512155c2e4af182112a8882aee20ab190f12112a28a9aa361328a8498a908d2e53147c455530a49828a90d15a5549e94d2621d44ca6644ca893524a182919172564e4a393710a28a688869925cc4853b504454504a692e2ae9d84e5055bc24d1322e1261254ed331825bd0d11f28c15a8fac627653c1d96329a4ac4cd052de44c8b8491721f890a961724dc3c95b2de49486947060a1a2e53330e58c438d211555c22d3329a414c393d2b658c959170922048f8ee54c2829990d0ee4548b8930f2478535312420ea455410933249196546c2c24f5312665cc278432a645c8d8d10d2494b293b1928783693124a43c4187514d21e998770534ec4c490a1a366262b8a8211e4148b92b21e2e4c913111e2e48baa622a266868b91a44cc8aaca0afa62324a894129e9983ca2a8d8648831369e82e48b47c414aa9532a246c4489b146294548590ea20c9e90d0f4141225210ea54c54d3111e3255b0a919243490982579620aba724ac8f8830ae5887724a4f4289490a34dc308a4a361d424865102214a295314a254c5)
(br 82
(k 4 6 0xb90c24e95928a44c53caf)
(br 104
(k 7 21 0xb191b0b926a898871654cc5950f1632ae4b5771334ec235310b915ca98898d28f9411067287d29622c9584ba66594ab8a10ee23c348a9276504418952c454cb50a596a3a89985aa1e5143388518228c9b088a7644c8f9451823953d)
(br 100
(k 9 29 0x9d90522d3322619f48d0d4a48b9250b14844953313c55c8b23e27a429261dc2151b10e58c4148b96310a1629991b07913a9e8750b11dc9b04eade58c508c510e56c8f85612621445957236418ab04188d1264eca783f4e44951b44caf05796244c929352b21ac1588988522c5988143c13a42939282a28a08854cc629632ae51c408a74eca893526e4ac9e845a9e4942c45ca2e21c8f94508543c8d9ca2761292560ea27962194338ab08f0588be20a368692264983a936194338592242e4899322263b84990e2b409e8890509321ca090a1565095e1772a65785796244c2c4c50c61ac5989915a3c8a70f408b21e4e97227a43d1309d514a08c21162c48f93d11e284a082348288723e3142c445a525049e8468ca1b42c51b24c4ec5891e11e2344395b23e1948d8c50fa3a82b85620a4289995a2842c4ac9062acaf0af27656c3294f156b183a94e5155d111046aba579133042264986bc8995e5892b2ae58c9b858a9e2cc559450c21aca38a708543ca904a488a764aca49720fc268772361e4514998ad214508c11062a54b)
(k 9 44 0x26621a9c846c5789f24c2184491b2724cd4f23e1aca316629c558412c215ca98aa22c2492b0ce236438518ca1bc0579125191f0d655c2d9623688d8ba0b124c692e427c750830fa4a8889321065085bd4f1125c4b193352c1572e6a784124a58c918a123e4b49e9492ee19c2f87712a20c8d95e194a59531323c88505c94b0a64b4a986913922ca393d12a8893a18440851c8fa7228446d2d24a898b789926e574a49572964cc96885111285411291110fa1dc4a875296524329461848b93d2362148f8a79324949693714f2842e49d2da58c40a1e2822e4958952ae524339130b79632969ca2229c444a11322cc444850c22053b028d292c49692523e46c4287d102524a086139446c579952b25845594926e4ecb515d1311314444dca326c969332de1124b8a39524a426ca12ca13ea4887a3e0b113109716f13d2943c2424ba6612e82894aba4d8a94ec46c504a4a1a0ee2b8418ea4b44a54d0bc8a4a2a94aba0589494cd1509e55c9591725a5348891604f4a53b10d25c2b694a42266b184b853d59242132868a14553103aa2a898455312768f84a8892925489e9412925644a92d2c64449d98a22a3149495657862a9623e3148d9330a598a13682a5245425c8f96612e5594f0a7881444a304d93e47c52c694c422a1ac82a9658c1a533276b295304ed051121b4a793a484a695d2922ac8d2265c98210514b2e4ac9825849684da820893154910a18a252415150b244c3c95d23e0f44b885152104b89612a24c44e95e24c438ad26a4e545)))))
(br 104
(k 0 0 0x0)
(br 87
(br 100
(br 139
(k 8 25 0x2720b11894d49d2b2314a188f49c156b792b26a1944287312629d41236182a4858a2243c28228293a364e54f2a6292a2a7a11a5146253d3a248cdf93516f2ae5156333656c959772a65251f11f11f44cb916f0711e49c8852da4d4a19272922de4684f4874445089ea8224e50c49c24c4f53c8f92b2da5a4c295b21e46c529252c40fe938b128256d214a411eb785897253ca190d0e6514cd1325992222c4689314a9e963171574a19811524e49a85743721c15c459530742464e4b3922c485148d9224aca692517749c49d490662881754511a1d4c114f2842ac8d89d24a5644788b2c6588929415d448c938a0a8a2744955344c2844945093d11aa08b133423459d350ea154898b1444d9)
(br 147
(k 8 24 0x4d59708da6ac187929a4a4b78c113a29c504b116f48c4a433494a8210c21ca294e2c44a4b08a250c4fd5913a9e852541252604a298d4f489a362364a5a707f21c4d5b10b11f421ca908d9523944296f292929436fc9d8b78b928a2745497d29a4d53915d292514c49552c655c9589114927a9a9252765645153947c4a43f8a6a72c785753d1912c294aee1621624f429e3da525d44d18a1624580cd2974c0c83d8ce0cea289d2d60a74a49b0a11cc92a1e0f64d49d9434cc5f49e8b91bf5bca0a421572744849c9552c4ac9352d249428694aee44c322a68ad177564ab9332f24945753d47c2ad4518107b5141055925644cb499d2aa534d0891a6664492aca1ca4f42453929a5149aac223e252b08692d244cab95524a6045c8912b2534c513d0ab5649a96562505)
(k 9 29 0x6046c84f2924855915947c434cd0b144453d5b5752925648d3d15250448d0d24a2528282953d46c414b915120a3654524206921c588589b2434278c528250c92921246ac89e9050e62428d99a1454f48db06bb88892329e54d1314309346c90b1e08b47d5f0251121fc1fc8d9132aca78b32821cc4dac60d21ec6714529e27623e9e88f9592ca23e449552823365693d2c29f98310f50c364a0a9e23e3f89db2e226ad84f54f19a364c191f2428d83fac64395f69cb793313919b2228291b2b258cad90d1512e4469452821b2514ad91b44c11a94933484514cd08d23644c6681395f4f51f14525258c218851725982149c83d95d56c50b0a2a41eca295a2b2398879294f4364b30d9334a0839a76052b0842a9e11b314ad9291b24f46687b2a653d970348b347d6314520c8718327a53c449620a88910992cd5b0b622c3151f21c5888d90653c56d6f0a087e9988eb38a2889a4204e2b21261fc599492b29e8ae4d4b18898ee105525451528f89a88fa221cca29052c2434a09532869c8a287e1054853329e08693a99a760a2a36eb9112ca67c9093b4ac484628b30ea5944d87329e274498d922246c869432b65049daee09d4858f55c47cbb911242234588aca1a034a42b79812ca564a49451524149c99326a55c6c856caa93d2ceaf96528a55cb7a662ca4f5251654ac24241433ade5649e9112a25152903388316622da72ee58d1f0b127a1cd0f10f21d3b0c146ca7)))
(br 102
(k 8 31 0x4d5590821d4b488f27263ca483995929e4ecbba625442e88f84baa6494a114623e4583d8a15bc47d6b07b24e9181454124a4e49d95912e49898a9a0a793146c9927250c9d92723e23687839ab25348713511b2e2988692b2528988870492856101443891a45c93514534aca421b23290521a22a1b24ccb19452929a96b2761b2a688aab2336c38469122c2b29892ee48c235172ce49c438449892ca8f89aaa254c5097208924639891a1a2e4c10573144848a93b1231232e4cb9770da594b58a5414454772be10eac8a6a1e12e8684c49754c48ca688724a294a793d2a6b388a90f2262a24b91f2a61fc4188696b4c43b8a527a49cacaae2a649cb28892f28d84b862a1a46c5449996518abe890ad659c91a8224649cac9570892e43b8b2a5626ca194f2a64351707724e0da08ab88ae2b28791f2762a68b8b29172e44e4a0a4653417475069294d910d2f248446d31304b1)
(br 98
(k 9 34 0x574b88912c620a8a8b2a2e43c86844a3e2d628c4a93d26656c95917096284be8650e64b4a9882a9ea08a0959544288828ea15259ca79912f6604b89692ba24cb09392a21dc9f2825ac9d893a3e54c9582e90e4949fa0a2ba9e8a7022c9321a5a45c94353c2395114661c9f88d8ee4ac4550f23e1269d93309ea1e5384f51714e50c284538874148a91f10f12c8d89528207f22c48d652de6049f91f2d65f4508ae24651a4e5882541249f2564cc9f9624b48f9512761125749c9a92824950521e28c29d0d05721c3047d0f20e65086510a3a8454159454c08e550c8d9622728f85895d2e44289d0530ca11cae89d2a52713f24ca995b2a22843b92b2ad2902e45d2b29489352424e4cc9f91f2c449d1b21e414574a129449c0ba58a8245c4387514a89825459ca12564cc9291f2829491521e1445c8c12a258c9d8912266c8bb92d0fe4ac5c91f29229e44c4889d2c24ac53d772821d48d90d2a62265587310a9f95f02ad3944cc99150b92b2114589772928f92b55c4a45895343c2722ac890ca53c9e9772864b4abac610d172ab98108743cb1a760650ae504b092d2864aca787f21c9f06c8b13361ecac9530b12aca69430b157cb09492825dc5c92b06ca5a9d98f55c4f8832c628cc3ade2262e42549696b2aa47c918912be156ab9630b12e48692b4e42c51529223e4389ea1e12a09258a3613e42a2e05727c558ee0ca21a5894e16721c64d5714e52a220871b21e45c8891c4ba913146624b095112250545)
(br 82
(k 0 0 0x0)
(br 89
(k 6 26 0xa313e2549f1ca594178a311746c899b256c8283394e14646c829212262442e8f658444c8d1052e42194512924e3f982434478871264d44e8b5)
(br 70
(k 8 25 0x5749cab22e4487927612a4ec8d9b205428d05242558730fa244364948484349124f9574545f4a917422e2429495f21a28c5d10c244b58ab20acb85192156c1150fe9394f4a58f08a8fe988918b5893a5255a3e1524554909091f1b22a4a4a4e23e22d052b64c44b027a4611548c505130f2ca9310fa25c4893b29254c8d8ea0f24c4a484a515256a793b4441042e9530964d9434a43647d0d90b45188305d0fa222c09121561d8390c2965262948d91244888d8f2236106559521314a50d2c411f4d5130cb9b28a94d21a5142c52909a9572c626ca29b2c1853d154c411321c8b9291626cab652442921067414b90519452925946c849d1548c5c91f3049e91b0b3a52829352ae9989d14e1392268a93524c10d2f28a8455772ae988e50ca12a3a8a9a7a25c449050972ae19c8b9272ca8f8549112764f56b0c78c2b022668297915225d6526222ea9a522e4c124a0a330493a9221c4e8a72724d499)
(br 154
(k 3 3 0x14e4fa22236898a1)
(br 96
(br 88
(k 8 29 0x414aca4650ca79691056053d2fa12aa08a1a421f5270a74eca883ba6624695841a7e56c50d3102ba46258538a902ba4e1a45d2a24fd0f02b93f5651f0a1a4e1b298a2a28c2822e87527a57422caaa46544ad89e83914122a56ca88ba2424b8a91b28992b0432c62588aa3e094a4e9191341427aac9230ee58caf9432b63648f92b45cab10f0949568a88a94e1d812e4aa521dcc397b09543c8a887a9e45c899632ae8888a91122e43cbe9572c60ee89aa606449b15d4f11228c4888311122a06c9595b23e4cc538832544b8c8a62262b19211520548fa8a8762ca2a4ab09722a898254a912c5aa362622769183b91753c8889d96a44d0d)
(k 9 29 0x2242a4919772ce25c5c847c899232c2ac912594a893d2ac1422e44a93e45c4b89992319509553c455232d25142e9692821d5052c25598125a12a9e94929a93893a1e56c49d1b21a2de1fc4549e93e13c8d92b2a656ca287912a8b8549274ec8907f0542ac8a8a11520e64a95b09f2424f47f0ae1564542b25594523656c3b9332624ec2d8a10f64b97121a1cc518a912a2e8720951d45586914422a939172da4349595323656c4f5452622a44b03493b27c9082249e93b116ac9234148d93147d2913122628c11243d2930e54c969212f6244989632262865c90d27d1100e2ac93d0d2948b928a4f84b36453853d53091a9e4ec988064454a32244bab2095114a494e0ea156bc8a30a3454564791745cc45454a9e4f4c089eaf64ec9593f2d254ca8a0a07f20a448a316d2915358c2ac46d3d21a44c728952fa564a988aa5241449c8aa66a089e894a622528291547c2a6a783290527614653a5210f29d3113d25cb18414891571fd1f09494f1cc9d88912e1ec4f54907328c558ea2a64ec98a26888ab82ba3629c4b92727631e1e45093b0da0ae504951154c428ce54a44c48d9751ca59451af20bb8ee45c7324659cb793b14629c93ac60888e6a996b2fa59c9d9271166244b8a30f648d1303f912444aa8899ca26cab36499))
(k 7 22 0x24d650874a40fa1c46d0a626c178551ecb10ca0a11b4ab15924c51891a262a515043a22a88aa82884d88d92628cb14545489cae2222a8858956228aaaea05892714e21c6d1422563e8a32268a93b2462a4b8a622222e888a9a07b0ba2448f8a311e22cb1394a2949)))))))))
(br 102
(k 8 23 0x11708d926284988a947c3d85c8c91421ecb089b27a9094108d9374c42496511510e5c91f15a1029e890a8227a15a8f9920a14550d029a3e57c8b8931415d44188f95a4796208f8fe9094a11724c8508b24a23c7f0ae19d172ae4c49182ba7e28c10e8d843946ad82ba3e10245ca98ad9468a85288f04aa364dd272a651427e3f8a5192254811242ae3f93544c26e13d1b08761cbd93b2de44cab9770fe1ec9308f08129449826c8f27e2b4b123626e98843a7219d0f0a88f225e49d4110f4dc9a92e093494568a994a2a4518951175644b9130a94e48f87522a4c46506d262524338512ca174a28850ca5c9b211b1264e42b87f2a61024c4b2a1e0ae46c9b8b60ca2788d9161428f8a31726c89711a2369090d08d45426e9f92714a828de14a116534879021d45898a05b2c4c1)
(k 9 26 0x9b2362828b8ac9020fe3e89b83e92e8884c8de13eb28454915240ae36454b2e9d8a7ab6222074a7111057264444a70fa56cb294d0d94a4548d54b436496a8a136274a104ca821e49894d20a23490911276255272b659c2689921e28c2d93b08e25cb114545c3383649127454a2604c49722e9e92d2449d8a92924dc415272ca514a68d52528f98224c4388686148136448840a6a093355150d547c4692120a2d4728888d9304518938d927c24c939312642d4226499b259c8294b24e394608a311a2654f0ab1aa4d8468539320e2828850f24844d93a0533648d81b4d922c26ca312648488821cd953c4e91f14e5897205386546c8993b20a434888850a60ca938b50a727422c539272de2d44e83d28a28c29a1e24e4a4b12e443c519362228f92127a1fca50a529e48ca689346c299852e627c12293ac254c4f49395629a10293a8a6c86c93a0ab36539141394594b504c9226089c9620fe2822643c88b0b65cc4e96149c60a521261226c9610712e26a86c8fa29c9c8a0a262c46095210e4bca588504391628d4f2ae29c9d89da3e49c4a4444b12a649c8fa1e23e2acc115928a49c9d9395843545b09325e252529b20ca0ca9393e21e10e9391b16255c2d86f14cb931426e444508fe1364b92d23e4142888d0de2a43a95a0b0a8a528650fa56c588ad11707f12f10e8d8489622822c53d16356458c48a1e47d271874e4d92220a53653b2a233a49ca78364915149e8572a245843819c5590e08759d610ab2b413d3d08b5dcab8408fa45cd914a8984982b9222d85881fc879832de2c5272260ae479772ce4dc8893b3649b17222612222c3f90f364a890d20a4841fcb127610f49c9087d29c43c429722365088791323649d1f08f1361423f89316ce503f90f1164844151f0b14a527304c9)))))))))
(br 135
(br 91
(br 136
(k 9 29 0xa519a3144dd6513146c7a86089730c1066194e095146618a51122e4578254f12fa584518b912626c9f26e1867a8598b931e668578a51ea334bb09934c47cc90b319a8da6a13527c2cc9519a14e13a9a9472de574bd8bb18a618c623e23e454328a711234c64a6a27418a59a3626a4f9592523b8b104f9820f226e6099a3d49c878a6a26c5c84b8d61826483fa361366286690a22466c9b96d12e3146093a19a5a84a95e2ecb78d354c3342553d4cc28c4f4519592aa4c4c34b41825c862936172649650f54e4304f113e25c2a86914a4c4ae88916a2ec578cb1a64589a89a84b8668c30d22ed3d54c2c630d3d46c4d47d16321c2ec6588913e28c45a9e8f96d13d4b44dd3915d4ec47c54d3d1365250b04ed532da66a6616328e1ac9d88947c9a9391942b65d89aa164f4ae8c30bb5c4358b12f64e5310cd1a628c448969422d4648b15844d45893109a8d6224b7a165c9a2094ade9e8f12d2574344608cd46caa8a7a6eb79712aa584c895f2b2252a595d2d25ccada92093192a795e2b22249b95f1265cc4594b292555391a655c15f344ba9293325d89f1323c4b98d34d4328aa97226a25254caf9751122bcaba7a5b464894a724dc6993a0bb32432cc32725384a54726e56d630a493d4a49b8c114927a4e4cd13d2bcba8a72ae628a784094930c58d3515e57c2e55b2ae5d49e96d2aa3d466a2a14d0a123c5798615e248a504f46c328d305da9eb6858ae629c30c9d14f58430d5712958c2ed5b26e96a2e0ada5254c4e95e0852254f2aa55c2bc2b529142988b0a5a1324084ed292da4c4aa95725a4e4479350ea4d8871a21334549687f2aa56c5098a25a4a53717526aa58314cd45cdb)
(br 120
(k 8 32 0x28451d270db4f45d9131522268d95127621a98898a1621a32d331335c44f51f0939624c48688d2e252499a2a11721a5888ba4e928859a20fe528990c61d4358a33349d8a1152216b186693661c2248b15e19a2cc458a115227ccb266194a888597214a5d91b035a162ccc30cb1869285250b09e6d43b8b199a8b8578cb1462549d0cd08747c4e9330ca2e49d9260b530c4c89e90e28ca28a912a565150a11965388a9b69a88a8b50b61623044e8ad28e162a79252da28cc313b22c3b861a8a24c8f836d492bc22e6189b3142bc2bcdb2762cc9a92a14952c8f88914236c29cb1294274518c14c41865a8892b225c4d87723e24ca293114a28c6d8af21c102618c12ec36ca901a4db53cac96333e63cb786dab647cbb93328e4dc4094b0af49c588b332d29)
(br 148
(br 88
(k 8 27 0x1fc47cc104e8412764b445859ab217652a9e24c294cb0ee2c2c88a88c126e53c9b1128685c93127c0bb17286a9e52c4b8b513e26c8f8ad2364f55d027440a5a434b08b330cb295d1421868a96b296494ad9370ee24d1713b1151b44fa722ec8a8cb17265cb595b12e8b89c93623c4347715322cbb9251914c460d3323647caf04f22e4cc1189f14a2bc988d3172b1845c9b23e58c9894e13b32c8b8c910e494a58b514e2cca904e58327a13a3044f2c6534a5a9e29453a4e14a4e43e94b12e2a4e298324a66434caf0af2a68a89d99614a9384d98a6d88d94721a4944181869ea5a51c47a9e56c5c9372964cc1065c82798649d3b06193b4b4c896526c25a564c3664564a7060a4e56cc884314634ca58a923e29449cc90fe3b869a6218a304930d32bce5)
(k 9 36 0x304af1155148b8ba5848692529a4d4b295125a1d43f88916a47c5795d10a4e4292858751122d4ae8af21a27ca315a15e28c3a9a60da28c5a8e50d21acae8ad49c5d8cb5640264b313e3ca92604ae8b90d625c9c9512e22b4a991528e2922bc658852725149297145cbe851a6a2ec86ab26185194a1a61a48b93912e2d44e87715a26c939651662ec2e45189930c6288d21c14e5c86915a5944488d322294659521845144293b059a762d8932622b4448608a78960ca454a28729664d4394c92c29d8a711214d3045391706b25c9a8d21124288715a2761464f9865c8a989d14e27c3487f15a224b2885176548771960ca0c25c94aa588b8a313e1465c88915a2945789b15250830429c14e4ca1624ca68a32ba25c3a8ad13a72860a2e2149b09b2ec698cb042cc114e728cb15a574428a30c12ccc30c122449ca1072879304518992bc0feaca6a126988a54f41261765788d26213a4545388d2626191f0c323e598729464345498213ea59910c113e1dc9890d2849a86910e294950d694527a14436865069314be87929a0e4518a912a174c10fe1d44f84ec368af0af54c518a913a6244a8392fa1dcc129a1d4c8851224a886bc9984d95e2cc2d89d304992622142ca1ac568d2658a11a621cdb))
(k 9 29 0x47c21660a4e4cc548af13726a3497d2a215c45c64810285a4e9a9452262ae1374d44f93b524c190b1376651f07526644d7d13d2c42c4449490ca4cc2050b19a45d6f3444f447c588f51522ec2ed130ca5f4618cd2ba25c4386547c4b56915260c4d9134d42a4c93442651718a1a299aa6152285250b1a6a23e176688a71821a29b8c52661165796d524589131514b51b060a4e47c2cd531524cc3a93515e594509510ae8a85d860a2a30c538c51525345792d2262b258a1a24e334519710b2394334d31491e44c8a926642c8988f8508a910e5d4a884d966344728af08109b344728a128d4922664840a9a14522a45c6da924dcc10c14345891a1451a64cc8d893851a4a46c49d351ca4341e460ab226a548cd325492264b4589155844e8688cd2b215234c8918a4545250d13a2c4a69131825c849c8f86528a4ec29ea28bb4d4d115e2744d54d13322a17258a1a1252c4690b95241a24b48a9628b8509b617624e5895222e226928f528a30cb286d0a14d4434a313d5241fc44893976688618b09165988b892a1a6689a933544c94e427434ce511543449455d153364b4ae97d15e1d41dc635392e65853b2a2296172a69ca58859a1611a335491352a425a1529d854afa5894526e5744389c8ea5249a9b616923655ca8885a920cd4dc185452a21525d8a111e2a269a3e4345c8ab9324f53525a25a9d93934419a3444f8b32f62e42a9626948588524a5547a8ad0d15740ea668d334e24c53999069454578a94d41d4cc915524434e503ba2a44c438ad1524ccdb10d5340ea9b9824f433a8693b1555347a8609ca25a688ad1335ec859390ca2e49bac2aca620db0cd24a49c968851ea28469a8e30c5393d16647c1a65895b1b632c549ca4d5312162244c8c5292594a5))))
(br 87
(br 109
(k 8 31 0x13a8897d4c45091325a61c3f9392ae59c5492729229a789250894bc4548892526619ca496a54ca284bc989e24c83b94a09d3c48694514a9a816293a665449e9730de25cc19451e24fc49c750a7b064cc4b96d22a0fea490d2626095b276065a7a938b10974ec92915262cb812e60a4e264338572ce63c1b88513e4bc9f9532b61629d96a24e528939332b6c3a521e24a49303c54f25e49c9c8852da4544e8a522207b53cb14a5170f124e0f69497713e0ea608889264bcb3115047a5e4cc25d312ce49c8b9622663050d112668870aea4e514a88a893a45c6693b1454bc899250772ae4ec93a2a0fe4a50d1292a249824d150e6122a8a9215d10a5d4aba9e2c48a93b4444bc2c54f19a49c2c55d2765dca48934ccc908710d2c62744f9772aa57c929352924bca995b2a2454998470ae55c4393b2d4d3)
(br 105
(k 8 37 0x1591fcc18930da58cb087b24a117254a88890ee8691f2664bc2b8c3a6229d290932ee9d80969765892a1944e91f2861869486f11a2244d87708e1943392a61cab91f4e4a495b11e4cd4f0952447a93b08b92a9f9312a2584498c536427427a59c5298310e8b82529ea2e234b39b20e69a9510d94cc8fa9e15c32c670955249d8f512221a24c3394914a9893e039a5246c4e9b24c88517722e21d11086962669451172e42c44a865cb10b924c3b86c87f21c8f8a72924d45083ba62398a310a244e5)
(br 101
(k 8 29 0x528ca36427a29529192214488f20a74a4528c33941454f43d8a5324428b523c1e49889715a2d47311113e4e82b6528c305727d290e61b47289d2844541861cca2927584729892ca284a68c14f575024e2ea525c44a5612b65453d24a50c99864a6a2449c89d15944416645c7930d670a110a224729450793244885993a208294652a4be8106528920ea6083b364288249421828a8650fe2245388511e94845c9e8ea1a4528a118a618444c15f43989104f9b2224c88b31ca5f43a93a2a4ba92a0795650d0a109d22e12e45c27d270394fd2928a28a60a7a28a7297d21a2a48d029561364869312ae27ca6a2624e1270952749f09515cac8bb0ee1fca2a6a13e9d88b11f4fc2550d2b650cab84115244c539e21e2234cd04a53b27e59ca68ee4442ba60c5487b4a44895513a3345d95f1ea494ab94321a8b88694e2864f52710d3c4b1)
(br 97
(k 9 29 0x53cd9444365490974541768894f2764e51f0ea3142729a93a236989590511b294927111304a286491512e4c4a8a1a3c421c17cbb11147c3f8471350be65c9f88303627a21c7311735e3f839a3e1224e85da5e44c5307898a1f45d89523e3288b9113d41fd4503fa2e28c4198226a56494a1a18321c609272b49f09a91110a5648692a4a4608f11924eca715324e1392444a91325e21c3883a8a510e648971326c91f2621272544b88d13d10e10c9293f2a654421d4f12a4c8b515a2141e464a2a9485283246526a538515142544898a12a5088886498a25c6ca361321d45293925e25c31e9ca262149d1394344f45285d0871fc5689d15344c6693b0cd314f12cc29e4a92924a4c44a44b49492a4c44125e3d49d95714e49c8f9620b12953d2e2604378670fa2341c8530ca2b4b09274a4248588e21a42c4991295444c4c10b1314489350a505754c25c9d09895112e438c113f19258a526c84a4c1122594a88c52ba434a98a312ea4821d352ae5245397d24e244988c10c15151f129214e5)
(br 136
(k 8 27 0x16327659caa94312a9a811a9f83393e60ca9859a6a11c2ba9e1729d88923c6f2ec4489d1326c44993b0ce1a45a9590773042398b0ae25c53a7a11b1593c4b308e1a44b89327626a9c87317219c2b8993351f04aa9e5b453d6345c5886085b4bb18a3044f9632a25a45b459cb34e459d3f17261c3c91518328c59d350a50b3305591152c54f14e1829da5204a8ad14a124328588e655c4ea9e6c8c110a5c4519632864fc4c8a712e969330c3a6a4fcac96712e56c4c93913f3048a93313e50c44917162274f50950b92cc27cc113a2c531)
(k 9 31 0x910c94d42e52f1424f5294e44e8650ea5d4428912860e29a95725e494668f532496810e47992a496507a92714f4a49791b2866489c92f2a49a88d9266c8648b12b61746692f2e424cf10c2a5e24a669592c22441423ba7a10e5489d16252a2e0ba0c521c9789345c2e450a6a0cc4e81d9622149f06c8b92a51309a94a4d52908226c549bd11e24c568cd2fa68c329b23d44485112246c8989d28a2524d4a28c53c42943c49f5644292a54410e14a4a49514e9aa6219229222e254b693e24c99a522c47a8b9117454a893119a44cc1049a72494a78668974cc8b89513e3c451499aca544968968954a44a48992f56429494a6219a4c494a6a86809527c54cbb0f6434519451e21268aa521f4539823145a8cd12219a9a81466289f066494488949b22544e88d2b229c234bb0f60f2365353c43653109d4f43150d11e0f62c8b52942ec788c1284314898952b24d48691525a4ec9c92f122284988cd0f6304a9117139334b909714922e5389317223c8688d13e54c5a82e55910e4f44690d11e8a88513a4e4529350c13c4990912ce45c3386f13249c54c710911512e4869492364685c9424ec244a288da7a538a8aee0539451949391b2ec5090d4bc176a988d21a3a828ab98ca46cc105097610e8f93b14e09b1c4608ad4bd290438fe46c304a712943429c4891b2a6434491723d8078450f645c29c8d24c244228ad93d1712a2a291324e9798a0bb5dc97897a7629cab81ed2949c2ed7506559c14a3288a1528d88da26334d9324b3))))))
(br 79
(br 109
(k 7 22 0x17b49c929313c4b295325e2349a8992922b49484a89b0fe2245089313a354c10cb1f449c730f12944386081aca914a4542b8a149c588d52e2534a889122662812298982315110609110ce214488992ce4d89d24a4543f97726269824e899312c4a488914632c548c10b3244d1)
(br 105
(k 7 18 0xa509f96226e6091f4ec364609224441b25292f1329a85a9ca02ba763045a94f0de4d89d0ce6896712918a454929311764b43049a94e27a8891f27e5dcc30c3252a29112ed674d42797525e5247293f0f228c564b50d92645686899622a608d53d40d9564238830d95844c89b14e2b43044f4a553c2ecd10a727a508a78d1514c326e2c517)
(br 101
(k 8 28 0x6882243589502047f49cb390d27245c4b8931e4a28afa264ed351313549114e12a1acb2889294294c509d14a25c5da220bb18a6ca520d11b24e44088b2ec539650ce1f49496327e4449d90d1ca1e4691132521e4a91111026081dd3f216262898aca2e4a49d8d12c4568598608a709d0ce16c4b8751943ea5212a378889b21b21953510a0b34f4c511714c09d4a47285b3044286f26a568608ba1b225c6091128449c9e90d28a4e4a891f12a45cd10b78fe2746c8a712e46846a261a26a819cd90950d62986c94e44c328ad294c31372ecd922a1fc4288d1224c4a49512721b2598c312e2b44e93f26a1227288b91524abe89b9520bb344369150b145c728972921024888d13a1a28886c9862b44c4689524e5610ca2626a94512d1a22a4c115144cf5)
(br 97
(k 9 31 0x9d1821bc4a8ad12e1fcb089b27a2ec47c8d03590229c32a6851f13f1a4868bb22e5f4c111f54449c6551f1c423e6087e9482e51f35413d2052904094f23e9493f1caaca5a05b1765c92222a1bd390d53d44286093916a21ca11390b9354728b52ca2e89691f13a1271451762ccaf8a14e45c9590ea524a9a3e12e59d5135e9a8670b9142254ae94b25e264be96f42c8b9a20bb4a453c4a4c147c968489424e42ecd510a1d4b2840a7a3d54d09d2923d45394a0bb23e2745186f4a4c508f0ce5dc8a84f0a525c4385718a2645645247f24e47c4282e91f25c2b84b90e0ce1fc5292f09e1740d9660675649914c5645653d30415c59ace05d5611828b93114cbb03c959294584608c525a3952909e2eca70a50a50a129c7310a2ec4b84689d1662ec4f2da4544c8c13d414e409350ae5eca985b02d8a749c339392e4528bb26c25e0b3174358390fe4089711f1d42be9793a2c29e8969762544ca6a664b685d942142b29a26c8508670a10670ea0dc1d4348aa5aa1616a2786a9820ea294568b616a428102a496a10a488fe27e6289a94621614c3292e14a5384292726a0c4539171a22b42d93a28a564609132ec244468c51762965c84c50b176594a89a21d452c14d2f29445c99364f108712a5240fea5a524e4e997b2b26accf84d48595d4a4b09af1b214a45c78a7a4e4c08912b2b395514b50ca98a7ada29e564a99492866ad8711529ebb8f51354ec1fc9714f2864f405cbb92e98853d3d5bc2e41548703e90e10eb393a8f8bb8ba93d45c989765645989929a1945a8a118a294b09912aa14aba9ab33e8b86b2e258ca890b2d628c988a9a7e29ec393b2864d52d14b2525245d89aa623d49691f29d11)
(k 9 33 0x49c488b10ea2347891113644c3f88884aa6e394a9917111364244b11311544c527226514869651aa0ca94852527132234499361722c4939632ce52c4b8a30722748991f14e789820f22526a94a07f3644e9111460d949c9109e35428cb1132514608488439465c81953944c2523f8932222944c93662893847c9116a24e4e9af1393d53509d44416a1ea3a92d25e4e43e84893a445352a6434a28fe16149cb1058a628988593622621c2e95910245c4c4b12e447ccc8469224bc1fd132daa884e9612924b48b9371b21629384e8fe65c7889b21ab284dcb38a8aa649ccca3e6a828d351b20d51b23c8a347c4e4b111f4442c4b906aa7a2c49d06c3d4a5829a7a5549c97125a45ca890d25e54c24e4e53510624e7890d1fc29698afa22e3794507f13a89857d1f35419c4d50b2e5830d914947c4890b5bcd11661fc4b85b1264f4b594b22a1d4c129e28c8f8d512a21c4f4a114a5d421d51145434488628b93c4495131491aa2969495d27a21c52a622a213147cb29e29a8548d54b44348f92d2c4354f50c52628884d887302524bb94f0ee4f4348788810a6214628952ea52c9793945c5396d18249c4685c95125a9489a8b92a42445885491a9889aa220aca4e4bc530ba5d4588491752e45984594f16221c4d8893c4a536444c44cf513711f2be54ca194b26661c4d8365314bc4a8aa0951aa2a8ca22696a6a5941b22e4869390e42796226a52496a4e25a26a3288992257cb691626e3d49989b1374b45d4a48652de4b52712d2a24089a97259446a1617211e4dd3110257c9c94313122ca593544423e3d489a72214888f11354c4444b91622049d111172244c113d2925d4868b911a274888d528a3c517344bb)))))
(br 71
(br 109
(k 7 30 0x9d8775c4c08851221d45093d22245c5688b1ca649372a22244e8971aa53c9693119644c788d109ba2251c4a8a91ca434b88d524a5343348a8ad1364944a92f0cd3446a8b327a395310979254e4c90d554413aa38732ba53ca69592a64bcad92d2a23942b8b312e89897a2e22624a978a33c4b106509b8b0a8e548693061ec4094a4548b87f1ca4444b8b1262948d3)
(br 105
(k 7 21 0x1b22b44bcd114e5c87293a284344a30a34f49b89f8539b25284c4c32de4cc9691b2a64dc30cad44430ccd19627e5a84c57b11a5d9492623444e84ea5265cbb8a330c6693f1964dc5a8930ce2b4950ee22c6a8a497b18619c31939116266528a712a1dd0d)
(br 101
(k 8 27 0x9a95f13a8994914e2245085d2a245c9e85f324244b31aa1523e844ca91e44a9310bb22e324d10d53c4344b52224a44444f4888a72626c8731291ac9989711228456cb5294254534f121a2a46899a2722cc234358793948a92911a1449c871222214c91949f8971aa04a8e66c92913a25ca5095284324f506b14213c2f14744c4d4cd21a0fe688888cd3c42548b96a6189692709b82a4d90dc6485f112344af896a4eac8c3959159585390d156d17096a8e1dc5391524a4fd710d14cc15244d473425749b92714e534345114c44948a88a966be8489131665342b8a724e2ec8b9aa14ea882b82f4a42a4449e20cd152494999652a23b93710614a648f125229c8b8c3434b1)
(br 97
(br 139
(k 9 26 0x9a90b34454c2c51b22a888b913d14a9eab251c6154910a52c9f896a4e5f4564b7a724545652505091b22a4943f32e1ac8594714e49c40b8e4d4204928d11422c4a79ea50c1ea408b32e4d913d0ae962284d95842945d89709e4943c8650d92c46489914e2e4254ad136585290bb0951ea588b92d449c9491127415a3345895517626a4db564e4524d12c2102928408cd1722644e8b11a42ec68942788328d11e23563351512a868a4850c9292d0a55242c4990b12e55914d5f44bd710811644b54f05d4d4b289aa226c8408364b34d4979e20a4a5a6c98725e4fc929630d6948a59870f229d3905c93d2045896a0670672ccd90b32e41b87f0b913c6a89b1422b4668da1428686c9110d612e3d4792742cc444b1135274858859e26886884f4b1346214be93529207a5285653d29c4fc972866c89496a284868cd2557313d0534a42786513a26c428b904f3d45a8a70265250d94f43695f26a2144dab22b4364b916a252b290d0994b57312d344e5)
(k 9 28 0x2646c943254bb8b9136324af814c952e626a1b45d44e9512c6b9a8e0da339773561ccaeaf62a6d38948f10d647c858d907a9111425853515a4f47894e2ee51d5d14f72c4a5b710d54c6310d65c2c47886d15a2e48893d094a1a4e91f1b242d3f0bb49c0fc54d770d65bcd590b27611111d1f0fe28c47c568c60d91e257ca897329654cb692f192bb86b0fe9f84fd731922969a8bb086a5a214a48c91aa2745c896a62bd93b1314445146a8b929e2ec219a747c47c1fc5d9494b42ec4719a2f64394b2c6a9a8e23e25c9893546c28c8589f9622ec23b2e139274bd87f12f364670b997618c5c86535609d2e44f07e4ec8f84e9462c52734436429425cb109747c5a8ad1921cd531474c43585293a29256494a7e15351c5713f61c28c6c9ab3062142149d0d65243990e0633646706c94f4fd0b13d2525384a4a4963146a385710e6dc8f9ab10b0fe9f851b0e25253b4e12e1327ab2e0b158d2712d0b79222b225a7a88724a234a71721229a88da6215cd909142c0ce27458885364c90974a454d831493442b4655ece50a71a22c44a49499929a65d734bcc39390ce57c669152762be9a9631a244c8d93f2a653cd911b14e96869c2be3f94f4f42989b2162debb82456f4bc4bd4b12f25c9d9b214d25225497a923545390b21436458935345270851b225c394a70431bc1393f29e69ca991b16a8f820cb11e21fc18cd90fc5dc8d94923e1bc5392d29e54cc3a220859323c41f8d511a2e4688ad056922434b11360bc4288f94e2d44f21cb3))
(k 9 27 0x1a222e7aa5a4c45c89d2ba46c56498aa210b47c8b0cd2448a962066a2e588b92ba47cbd88b2864cc565312a25c496a221b4535490f510b2553508d92526a26d172da514899311a2788af95d12254c7891329222c5c95217294896a1a29c49c3d53d13a1a25889314629c6689e85883ba927a89d14e21cac92f1b23351711b2a44d48da26648408f51754d4ae898aa25348a92f10a13a6489308b2e4325130914343255322e25a948989e26a83387f4bc9114626e5487111a20ca506711a788b924e66846976274a88a7a2a22243849a1625c6884f44dd31564498668971e49389513d45c4fca903444f122ac8934b4364e50499374c4b91172a69290d13b24a49d1506c9722ed5112722e25cc29371364944aa72172494f111711724e3f8a9116529620b12e41ec934a421c42c911364f49c97d05149c9a29a9ea26a8f96f2b65c4344b793924a47c8b8f50b12a44b8f109aac89ea22254899152522944993211f3348a96a24e5444183692e2724e8a912a13a4c89c96a45c47c93a523c424ca53542c45a94e25e2a69b8548cd47c5888fabe1324fd251ca222689451254548680fc874e44e42ea669391326ca2e2724bc9e95b26e4347287294a538bb92f26a534a29150b161c86a2624a4d4b287728a28c7a8851162ec8f90b22a5d42c4d149c26c264d91729482042e9520963948a8631792a48d84087e14e5186caee47cad92207f244a511f21cb28528990a74bc439811ec2445492f27e47ccd0548cd2044509b922a88a990b2e4204454cd2a246824ccd22a29d1108134446c8b88b14e2a4ac9272ed49324b3)))))
(br 83
(br 97
(k 9 30 0x32425e4ca8a0c28d8489724a44bc8504e444378a111a2549c84c5450994a44691113c1722044a89499612a6c9822345092e252438529e2099166889290ca3d51b2625449c9730ce49c9d92f29656424e9e94b4a419cb92866c8d528a172b08658a128a444f116132535025c3c49118a2149c8751e46484f10e598a35743c44b864ac22c26086593a47c3648712a03f902b084c9e250c968854f41112cc649b2ae8bb1a61cc2ccd5146c781ea6c93d1e246c49d8508d8bad3843ac2a49972ba2742f09126c588069174812ca32c429731eaa487a8c12ca5b4948a5ac65d49681027a88d5252f0c92529282949710e1746484b43fac248899182ac9b207b4a45c95713246c609620a3a7a46cd90d9304a28d51224a85cd3d25a5949d1492c68888886cac2214a2860992355430b95542524aa72079102329e20c91222e5491e226a8897b1453d49c96526d17052460a521d4a18c514a18c9b0692c44c9390813c44a56519265c2c8b39962cc4a8a14342ae50c989a6252608bb1e24ec8f8a32a25946495a08f92e2542c982544134ad292594398d310e1746293511a294151324868ad32c91047d29134868c92c44e8269722524289904a814ab08fe554a8ab24bcb89023d4a4832881304308b08f546c286409252e419446cf54c42b29695f09246c4389511a2641ec4c8954a45c96209e46c9b364e5)
(k 9 34 0x24e252608951521dcae8a51ca234449351ea26a1ea0ba9eac2328519024e4b2893a2a7a91f126598195274dc22a9387b2ca1f4c1142a48b112f236454508b126ea8859a221822482e8ae1669489d05d1cc2cca513b1ca4e48a9291262c43489da221668b97b0e6274b9081224c905894a868599e21224445ca6204389b9925992d49c0ee78a625442cc47c652e4544f51623042e50d354568304459652a24449a9922a4428a326c24c3488d2b24ec588979510f6444608529ca2c452492a3625e4886911a22424e5886b45c2b87315a6485da6226c7889d033652ab252c4d52f162598590da25e548589ca15c568890d22344d97212725e599110ae26cc536424e5149c9221422d45687d1823d8204a53942d4444244e515a2144b8b513a4d4a6a7a4c494a16117222528a15943942e91a3c44d44a4ac992548364a52542c26c9621ea294d503714a4ed0d32c3946c858863ca39721726c8cb2921d4469ca9d8d51422445d9390ee0458a32e4e54c42e4990629b24a86aa8a2ce6081222c4a4ab23049c86d1aa134429571425ca2e172304f50b1444d3))
(br 109
(k 7 29 0x2cc4ec988ba6086f11a5249c865096962518a115a2143a9361825482a6589822b4889390ea234690a31663e85891524a214b687b1324c4499e2252344a487d2225b4428b313224cb51571cc9a89993f2721828a82a96a1364c51115926a1e48896619ccd0930933354510e1591a216c50893122334b11324d51304aa521e4a68b528a4e43a88926a2344289313221c9d0f129428c489aa22a44c8888a99a294cb)
(br 101
(k 7 25 0x2044440f2468c124c5a8a108d274b30772b44586b13544c564e50c14a40ad1e5170d63344e9391764c45a945294a52622043b87d26e22c2785722a1fc488b513a2cc204c128a0ea468bb1123c495093252868948a52a43c4d508b93b2de5984e9aa2ecd1)
(br 73
(k 7 31 0x1dcb11151ea4b49882345889d172bb92d4442045ca5e2ea4c54d2cc162106989664394514d44c3d49927609ea22bb9391161ac438891b2a4858952172668f11765449c845ccd444458a92cc449650811763292d0b919c3a91b15a1a43d85713227535139176868584b327665c9a90d2622b4449454a4334a50a90b32e4b50b31524ec4e8a1132304358771623c49e8f514a224d511328c72873)
(br 97
(k 9 29 0x5889b1822354710a5448a8d514a2645c91112912a9a85913110d10d5649a8869e2142a8936182329020cd2722642f8a545c3c50d0bb2e4b282faa265c2056114c12a4b49f8b14a4a893b2624450b23e182284669751221e4444609022648a86d2c22748d8d528a4d4988f14f4252528255592c25f4889492722143a88d26a0b43e96d1321943981cc952ea164178670ca528cd1e22724e8329728b9653640b1364508b945cf50299e20f2949326c91f10e5144a87f29a11c488cd236434204a116a0814a4254d921a1fcc10239025c8608de26a2e4b291b1825144a8b50993c45d13b2623d43a91a1823c4d5094ab20d95648111a4b49d8f52368884f48a9024948f92f2a22f6989652520f28d8b91293c49c8992ba434b110b1621021b25890b10a3f97b10b2348891b26cb313b25a21628c564b39271462645c9311666648f9629483052926a234488590a61943e8b31461344c90b13a3f852820ca50de51c33a7a1c41312953d4a4468c104688e4d87d0279365c898ae60e6328ac8472cc4a44eaca1612c4598ba6c88690a098ab2408b93d426c2e4a516a1b28fa927285443a9611e2ac9390f1594a486f28a2ca102234d90d21cd350b90ea2149e8691823c48d84e9025d84c4e52ca2543294928a2443653510a12a508b28d23045d86f4b412a588b90b94d4a48a30472ec4c4a98a34e4275654444d45d93b2c250c264274792761cd3d0d22e4d50b1434d1)
(k 8 29 0x4fccd0ca46c868a315a25422c3d4cd21a28cb90871843547f0cd3c419a5885d1463a8334b92349486f0d1274275352926aa4e68896a2e2844d88b9ea102a286ca261b2ba8a8a621627891112946c2cd350688f13548d1134342e48d99a0b94e4348892523c46f2922362528b89c99a43445cb91025282e4d1274bb0b90e27286695211f10a4f43a9451226885cab65bc888d50c24a485817c9d2222e4f50872c4990b11b24c46894911725e2749384ca6e5944451b111234139450b13c41750d1721ea18cd52cc1525892722620c2ccd91e226ca487e0c6b5858a8e27624e6c8f128a44c5093117252472a9a0d92cc6f018cb14c45c8f12220ea4c9272925189d9274a4c10e615a4445c8a119a204a987d36644c4d8458270e23542586f05f204869a213a9a8532922b82722c4789a226c50911055334bb2923d4528e51525a87b))))))))))
(br 139
(br 91
(br 147
(br 87
(k 9 29 0x4f8cb1242a4655ec1d9930a916cb18c91453942a48f22a1366d8f12361825c8cd0b130c1124184c84692a2c425c1d86729e6d8a1304428608729063a84499a21c2c48f1292e42a4c90db2742c4c30ee21858809e2c43a8db04612c428a9142c188353cb58cb0de219c70ee0864e92b0436ac19c3b83646c5580e2423042428a992186324459c710e44d010f11dc254728c307621cb1860916484e38770c15ad290cd2ac224589650ea1a4af82d0ee294328809564542985b11e3345f129242294548a12ba0ee559b61924e8a28f115658c94858ade275ab1fc13e949252564b42c9492261e442887142254a289d2023c4a081b13d2945582e6daa9e3f84a98609ea52589ca136648589291dc254618ab13622d1b3144e4a7a9e94b0263caf96116d5ac568cd18130463cab0ab55c2eaa0a36294324208ca9e8a0ac6282899250cb4b43054515f4d44a4609892be58cab941156214528ad242225590649290b146d414541928d8872422944fa9214f4a44382e9622948995218246cc513d13d305650524290aa648c10c95748d89715a242948c508f594504cd1862841f48a96211b2245494a2525045892a152594468a50a52544b8c319c4a49f404bb)
(br 63
(k 8 26 0x12e254c1132a48b530c1a25588f28a1391734049e8d1524b592b0f167ca78ee0d25d8b108b42ccd0688775251b17f0be4389d0f1192141404cd13a24a528e516348485085149182484809862a4648db0c14f458a522022144e8b126a315131e4a79471ca2144b88f26a294568b527205b0ee619621ac6288b1562243c48716544c304bb1b62a42ec409450993c4d14b4294808b12523144091b1e223c6486890e508408d12ca27c328a712e2d4045a82538b50fa2e8a099a2844a8bb3045488aa4246c21d2913a2942c2a08991920aa9496236cf5)
(br 79
(k 7 25 0x4a4909732725ac5386b25652c7884b4c548c3045f10664c5988f1522744b88516132c2525485489d4044784b4cb2c4958f129412e60890976618458c32e4584a28a911e2e42c5293d44044d88516a2a44c9650fa23c858339e22e4d1)
(br 183
(k 8 20 0x11a4e43449918a132be9150c1404182a4860a5a2a4908db19625c7a88f17624261a5229a4a4b112908f30d1b08906f2ec4e9391a20f2728a91ea1ea588cb3241a24c8a513a2c45a85895246c16633a5257c234bb0809a257c4f0d139416c949b6b28893048590118a324394359765145889504a8cea784b90a0c916220c359632365154729e19cc304094506f2545989926c5b15208da8e59c4c8c506758c95a9266816ccd2422c44786692e18c334b31b629e4187d14e2f86893d13a1f444961256604b99571b617c59883156af8cb0ab242608ce274278850d636c2d85599a32c6888f13d2ec1bd0b25253c254b13d541)
(br 31
(k 8 27 0x3d42ec29a9e1f446c9b1e22e45297f3562546d88312e58ca78a49ea2b4898a49365d86319620c2548b0f21765a8b91e22c66685d92e5cc8f37e11e0c923cbb25a2d4528a103256323c9b0f52c460897036976618db05891641822d4f59d830bb31408b23c37b062b4318db19626c4f09717c42c17d8b10b0ec0f91b14a25c5c8ce1a21a226ca491e2d4b290b14220c6284f0ad0a49162b48f0cd2a4c914f3043449714a045a92668b514a116b28b12ae285010b114f4a4b904b99a7882c4a591e19a2a46f08f2ea5d8f118a36c5b09717c36c669012163c453c8b196142294b51492ec5489719d470c91624b43c8852722843391b172282609011e23146d8a513630c2f94e2361162828da022e4df99f0763149e90b25219c6b)
(k 9 30 0x1162ca528a11ea4844e8f11131ea4546683311a558b90b960c1b8db1661724182189e32cdf8325012748d15a294509762645484f12a378509823c45c85c88099a0690c1335491ea03b1bc918b93249689d51c136335410fa534528c917266cc51492360ecbb22c256086b197b25a2e489a8e70dbf0c11e26d84e96632c51c8309b17d4f00f976484468f13160532ecab3062e5ab141176344278cb106358ab885292294a693d1724d4948459922cc418c513619ae18a11a232cc5a16176538808669362e4c18d112a1727295f166086608b51b61721144388d1e22cc4d8a50b646c808b520c06cab0528b922633443a9e2464589d1b613a46cb304dae6306118b311b16daf1563782ac77116d587a8d614214c4e8ab2ec404a08b929c1160cd51c3b09d234379c30c61924d81b08093a18c5c9835ec018a92961163251b086a78db05f2ac3586494e278ce096a361eac185f1062e45da9e5888598625c20248ca299214120266b563c4508a49860b13356525a116658a29a22b260c6592e1424e47a92d1622ca5654b29a19627aa494b1e24b468a8e12d524b28f11964050b12d147524859212724b8b18b92ca2c52963c28e658a116a594788c7986186948d1236335730bb20232c3c8f11ca2d452833461a02b289d11b284b9850962242524f50a4a8e2785c94eaf826c3248b0c932cb28f151c0d88d16a344618a28952963d4969152722c6949590c944c46ccd15f2c4bb02196522c7292d16a274618cb13c27a274948b12ed0b53c8f))))))
(br 105
(br 102
(k 7 23 0x1630be24c1dc7f2162589715717c60953256494908c30ca28aa6a3e0be9e8908752225785784b9865d8282a291a8084c96a03488917c868b924c4f45792e32c459621214449e941236454858619024045895a15e2c64589922236c868cb2941123f8651024f48d8b90ee4384e51f2a646c408b515a1029e90d22a23e4ad010aa962a684c98223e42c5690d2954f)
(br 97
(k 8 25 0xb18508a51324e49522a252a08af25a5d42e96d2ca2565052d2bd63614774e44ea9e2b49594b28e9487d1a229c5c8972c427d250d10a7a524e4ab9252824b468a962bd450a70949623f8d628e1451024a9470fa434a087559c4a4b52da454ba9552ca525010b91a22743592d15e47c434a29470fe07c4ca029a8a491f444216b392b25a52c8d9251832969484e972172a291121c292a98b91e24a4a5a4202c96252ca48c116a1d43c92d1325947286512d514168a54a4b08d126a48488a7a079079264c115a23e4d4a0a024e4204d112e092588a50a514e264588ad3c43c4851721111e24c8b907e17c6b0af21c47c16a96a5257c9a95528210290847d292822643493552429e5895e28a68885254272494b116a2e4af89f43559)
(k 9 37 0x10e2a653c5783909a57caa90d24a4dca6ace5d42554b2ca455451261b43b83c8952aa4944389322a2349909527421cb93c41025cac22523082b4954041764aa8202252911aa792d10a5744b96d2c6564af14e4545694736c5a81dc10c954a4a097509545454d1f0772ec4a4a510251c8594b1265082554f2b22d49a8469429e85148d88d1764949691f2a6578a50c22047d08d304908d11532724dd1104e42ec418510531062e8cb0f20aa448349320fe4681fc9513a1e42c94a2b249a522e4af0c62b21fc968ad07f17c3189e2723e88b53c8592124a14f12a294958830955741f8634e49e91124229c3586d1163444ba3e0bea588128e09c84688323627452a522828a95d1293c45ca9e1064987d2bc4b94b0a0a2a2d4aa95f2ae484929632564b41fd390c215e3e87894a18c538970d652c5f10251d81020c771b627205d1fc1a45b0aa4544ea521d49516b1b4658b909524c318808fa3444088b53c90ada05d95e4952927a294c395720258c5390b0d625c0f88128e5fc3f90e12e9b96211226a1e2167254a680fec09414e47889915a5144953d291261412c50d02d694a725042f87515a524a288553c808935b4294b69611942c49d0a98772c4a08ad0b12249e8652c6ac95e4dc2154b0b11f4688c12224849f)))
(br 141
(k 9 32 0x15e3443b94726a5244d58f2ae12d2c4609412024a89aace26c282315814a4c788522a0ca5051104f264ab9690693253d0c14b4958f1152182c884b53d5243047d0455292ed6704d88b4a56d02823fa5223c5a8c92ae5b54b2025d4a3812ac0a525246291510a55c33896a22252b68c94f4106b7ace0ad1429499f3221243e94b0af0631a4ab87f2c42c4591925d42e9761494a4a39412ea7882cc2f8951fc30480b22284339671369598613213d2c432a524ac5747898a0dc4f52310a174438a92946893753c40426d29484292a7abe088a6ea78a7a565544c84c96229eb18a914f27a8a82c45d901292a789712b2bc2656d10122a54848d4f27a4acc114911e30cca8a92ae454454af6bc1322bc59a462ad9f5040b9aaa2ac568b34054117d4542bd3d0428a7a2a26435916435113244ac5d84b2c648c6188f57c0ce324505010d254c264b10c630c5282246721c3ba9e2ac3583491e11e4056d12e14924caf17c147445492e22bca69e229292858c8f48456c525154d4cd07286693722cad8b318630441a9e2a44b9231e2494478af26a3449097225a14a2ac568a933e6544c88931e5cc4058117b4f44b95715b1dc57857a6a26a8a856cbb494a999a5b45c880a4215e9489d14e37849861a924d4335571230c530c594cd2564949a95e152528b9052a92192668b9126534cf9412044d48093d3443452d5140fe2d44799f0ce22c509a10da2143798f15212a5788908a8af08f324b10b12a4a28892ec53c690af485290a9524324b92be304668274c322a2ecb29570af534ae9550a70ee2cc60a56186a489e9121bc255370b133452c9497227a224a491e2964555f0cd1122ecb19572c257494a461869a8578bb28e26c2c48f11229cad96f0b1304af86b3251113d14d1694f4bb2fa5c49a8b9152264a292d16d2be53d49344f5)
(br 93
(br 122
(k 7 23 0x68a6a48cb79532ca2d4ab11a194a58688b51569b8a0a2a11e5248a88b15e5645a855912908a088f9a2a28ad13d222484c114b1422349d0909a254844d412962a4909652b22b45a8cd13a9292d14a050aea9b91f1214948a84f9125844849d152304484d11414b42096215b504b393d0b261cb794d26e4d48883254f0caa588914b15e5486b0c91b4d0854cc315252cbda422ac235450c352529)
(br 137
(k 8 32 0x52c4d4a596d35e60c279932164344ba6e51c78925043a964854116519c579a332666cdf88889526acf94d16226c2794b282b1878a9e58447c9d13711f2ac7896559c869530f160cd78a794b63c1b4a99af12e478b193e9c8a593561c5043c4c1893196274b09874e480a8a14b18654c5297f56c26c578a53149c91f30e9683254114513d3d05793a3c49094d31642ca994b28e5142b6a7a5a1122c4558c117d484ad94515a54d1f11f2429e8528ab1e22caa094525a3289c8ab23e548a693d63c2ac9686534425ad798f12d202a7a1a23e4081523f95321662d2d23e404a3afe0774f4c594b57d570a091e19630d2d1825f4ab888a6a24aa296515740491858c8f4e44e464a3e139324438c50da56c908a512a28426a8f9112964b48115a5946189f0a08ee27cb109b304304529524e81949ca8a6884b4c1192314809394345fc4955f052a468090b29e14a8f8a93c57b)
(br 102
(k 7 19 0xce3245693d2e228a8091124224a54cb10c95bc5589a91161c57c8f9022466093715f08123d4b21a918f12165acbc9472f65a4a495d1454e4149224f115a9a9530c94dc2c464a96a786488696255ca59370673c44aada23e23c9b94f28a234568b12424e4d108d1494d4a69412221025a87896226c2b4ab07712a2245889b15a164d10ad9e25149a8348b12944a86d1565789b8b123e60853c8faa64dcb78ab32563)
(k 9 31 0x2c63c42c2614c90514a9ace24cc911e254888274ae95723ebd90d2c65882a8ba1261bc4d86518a51480ade2b54f052ace564f1059d2907d2c4aea9e2ac4b98257813a0772c4469964d4528ad2925154f1234045094122a55c628648ca5845589488d14253488941304af1029e89e8d652c689210b390226a4a4950d11754b4abad203291aa788129a594889570d26084d8a72be5bc6085d142444c905a5412963c52d14a54cb39712ca57ca397529a454ae9552ae5884f4a08c535a594a499f32259ca29014a4af98722a55c6894b192b6823c550ca9494122a5798d0c619c3f89b18a5144f8f130e63caa96529257cab8a7a6a3453915b0d1514ab9392ea8f864a4a48423e494a28871623682b0774046283f88110428a8f9572bcaf86152910247c9a97553c59ca592152447d391362c252c6508115a67cbf95f136252a79e229e2424796114a3140b38eea795726a5794b2de5845289d0ba204a10c619c358a70811944304a9854a45389b30411e504a11366889f0c9242202484cba3e13eba888a96102788484a5a526084b54b2ba55c809210810822bc268b556c8f96228a4b4649a211f13a28453a5223c4f9492425142c4f10ca3453964d6302043aa5247c9692a2d49c93521a3c45689694a11f1024a95f10e23e3b9620f12c48f036a22204868f10ce304d11112146485bc9528a4d49e86718a21c428ad19257823c62a5a1292c4a28f114a5789f14b4849296526a222688852be3257b02049514e3f8c91362bd57564c3))))
(br 87
(k 9 29 0x218595233142a5411ea32c9a8c30f5274a9945062a229e855a5a0c92b244c4c8b929a2c496a466084ad112824b54904a98a7883347aa2a90833450493434b08c32924d49e8c1a8a27a48d5b14119a7889ea428082029aab6186a78a798a4e4a989b33e4ad67064a220d2908ad14214a808669e24b4312788c928a4b4c512132c5142a4cb27422c608cd15a53c80860a8a1567892d196198b1145182618888b108b4d4b91ca8f84549caa6594be85b1524d4ad92309e27c42986061a72a791e52429e5893248c508a90395648a8890c93d5292263c447c15a8aaa666811e61a024b545044a5247c8098208647c27c4584f1122498a55c21c3f8cd192152305450690f130c8f0a53146503b08f10c6288d2e41732c29c962324508851e24e8888990cd3249089ab2e28280866aca2e4468949825589190105b1e22744336c4dac60cd2525488684e4a953cb129a0c50419625752953c328a7a9248c499252be4ac6589d28a4f81962a44e88f2c53917255ca994913256c8a82a53929226cc928a4b56d09d182454498650c15144ca7a4842a4f514f58c5584a46d11f1e49098611e2744a43683b0d21f423c8308f32cb10ca11260810caf95730d011492ae4b50d0413c410660a8a13a11e588690ba1d43283fab60ec4f8ad58c186a78a11965044e86f0f2304a28b69e2628a295626c3c49311f1e22ac6589b18a6692a1ea1061a4a696704f5644b8850ca1f45689b0953147aa522528f8589322845482a449a526086193d484305451452ac5c8cb39453c29e9193605b4ac478fe1569092d14f13225d29196196ad86592929e1126092d10c2c49d36d6f)
(k 9 24 0x4e9864541493d4e1861a6a5b4430f552d57072986528a593724a4d49c86730e12c8088709eaea8f99a3353d3d49c8be6bcad84b08e59c9a93710e4a45c91f64c10e5646592d1063046d84f186abaf61821863350125a0c347c66a7252c7a8aba824a54503d54b26e4a4558fe32c1184b2f621c5c86f2fec787a82c44088530ce514a1e4548b91b62ea669451121428586b1964781fcc327c0ac9b09e9392fa2e455a3e42cc392526a5049b89f44c08f12c4399a0cd4544ea9e1ac11e9ea2629c282a7a160f514f394c90d2948a28f136c08a926a79ea51caf8cd2426581622789d2922549e92b282a787899a6285c92b30629c3f93d27c25623ccd1524a45c89f19652862c2353928a4b43350147c5286f26e32c6d84f31e23c97136458b78a788706e61c6599a6bc12d2728f9863349588b2c604f22d0d0b33c557019461a964a4438fe17cd791f2fe7a84e8de06e12c2f88723c3449f08f2fe1bc2f91f2de4346196d63c0f522c1f81e1ac4984b13e6bc118370be47c618ce26c5b))))))
(br 87
(br 109
(br 105
(k 5 24 0x992744a89b3224bc271269496a2521b8c4ac225cb10a6524a09010ee15c7894512229c90915)
(br 102
(k 8 25 0x48d8f2be1dcab9971261929f92b2f64bc1dd3d03252115a2a44a83f9422269783a94a4789918213f455210f64bc5a89922a11e295592822427a8454690ea156389410f62255f0b69e84d84bcb6a022a4b191e2d47a85b554235572ce0aaa78508865882b455a42156549972ae59ca792f086304650970f52c4b9a5612f4f4a49570328a94fcaba4249ade2262ba24646a72242ac95b2e232ea1852a92254a7846a822b4959e215b2aea0895142524a795d12e444928f125e2949c93543412e5056f2ba3c4a695927e5ec9e9892c656c4c9252464d5450658a0a2a594789565f4a294f15a0bcc188914119527)
(k 9 29 0x11321a244a48a925227e809450be1564b86f0948e6254488890de0fa93a9e11e0d9675bca1805649c2de94af6574b09625243788711a4d54f28608f5bd2328a48457014258a52504468870de244a4854a6a10e4494553c3b96730e454252589872ce514f524a484a192356c1629494e04ea6a808f52ca564594a514f48c3a92725a4344051555c4aca18991214f4c18a0a8a24ca492f29a56c9680fab78790aa56c3b8a90da5883c54515a5244b84596a2a4909120923f8348ca28259d150931d4508950e50d21d44b91506c1a43b941256534549560bad085884f29a06c13225d6f0fe6653f2fa29a9692f28215aa19490695144a9a10950fe1dd1549c1dcb3b0e94816349ca18f1505152344a4b19431261d409e94a7e55c909154042de969454342021945494525a504ab21a3c51305894325a9493d2ae58c4889915625c9092b04ca5225c8aa028898229215d49cab072a4e1629e93524a4ad2906d55c46850422a7a4945293528655455cad11a2c49d14324ab186253d282494b1a8a129504c393530258c488872aa2143b86911e274469772b2624a49572424455b21a13f554a195b13f2de9092513f5c429d8f11e1229c97325628aa482a8e228a2aca48710ea24c928513d42a4a48a0a8a6084856f21a58848d6f444504524f54a5150ad0468b15bc3bae689827a5752916f4e4959752c4aa89d16f514c486926a234bb92f04f282554c496f2d62829ca4e55c2c511292a7ade2ac2d9590be22cc996733210c498a92c65042154f2d20cb1cc9a847b262153f046a425058b286242be839a1a52455c2754f4bc11355d2f5144849faba26a4f52b13545451529404c9)))
(br 105
(k 9 40 0xb13143b86f0f24fc44a521629686513a5f48f8912925d4a28564b38971422c49687503f8b115320c5da9e0ecb18a7314a506624cf107721c59c58975234aa80ee5887115a315292ae63c2888910e274259761bca489103b0f219ca48912943294553cd0a7a093066624b193f2e663c1495d10e09cb10d9295291122143c84993a524a289153c32a9a0934a5150499e29a8a7a824049504bcbb0aca728f9653c48a94127a5842c4574574969150d24a8393c427850889095294468852ed2904a4a510a554b193f282788979425d4b29612a64544bc735f44982561dc49a525344d96b2b20cc8a94112278a8a12a328628b14042b8ad04f27443852a6a1e49f0a080a6589612865d9414a4aa88528a5254f0a14044897d0de15c3289d0ea4d4568da09498a24480a9e234be8a126a09f314a50b11b50d01265896111a6044497d28a2145686c94a9489d0caa7935142244e50142588e6454278ad10a1244aa5212aa983f9361944e84b10e2449a91b29224cb509f1624c9110ad0d910e444428bb1dc4a4c51112745a897887284564a791f404564789620ee2c4628a126a2145a8ad31e50ca797d10e275630772b22c50d0a10f2528ac814209c4c8790ea27c532944b8870ee14a1d4438990ee3883926a684be8b50b1404a0a522145691b12209eab2a98ba202328ac8ad17d2454513f2028689d25414f4a4a99610da63c628a70ee1c44c9410ba589351227298605296f254730ce1ecbe86f2925041e49f2c22749a9451224043682c54f1dc538570ca4348899603bac2a997314e14e788ad1224042849d1ca46c9ea4209b0bb23e0ba589423b9451011424a81fcf11365c49286d27a5040e6889625bca4893264484a53341b21592e61ecce97d2c2595392ba1bc42a52729630a121c9a89123e3c4a487924251466915222234b9)
(br 101
(br 147
(k 8 19 0x2ac4f52930e554bb96115d5cc27a64a862825884aab20d227425858992b58478570908ae174599212d64e4574a4a2ab211e8098f0ae398bd9061541cc4787e2b4b98c31222cc559922262a49d0b10b313e0ac5748c2a44f94a13e3642b94d282254488c10952c42cc4e8c30ae6484f9560d84a4952524a8731d4a49450754042c4a501711e17cab08f30c3d83d8ce25c2c4891293941624198a21ade2b20e64396f28230c22ca08ba0d250864a421b21425292a2425489e845a52608348a507a2a4aa95f0b25bc7a96b1672543b86d2ae5894e15223c244a190e1d4b58a51411743128094115a25c508a9274609490c948466895069116164c38530da254b109d27c4f4a09010c8a9e564a096229cb08504b16bcbb9490a90952de58901292324405450693056715d3122b5214a4bb)
(br 183
(k 9 27 0x6c84a80bb53d3d48c0f2254c15644f4a12da15a7a93e948a711e2a48092119a09f48d131416844a58f1291ec1062b23984a91e1ed4f0832745584a97623d5911a5ac4889d24a17c448710f22b2549ea0895644688f0f21ec4e8ae29e2746d12d282d08ad89e92ac78a788933414d0d14e5882548d1422448087b24a4e4b689ca26594669595f44846c90125261815c4e8bb2ba1f8574a44493e2ba67c7509f48c5692a15a3294905730d4f14e25c30c8f0f62ac2c4618ab0e68989fabe2262843da421864a44891a16a2424fc9195d2c4f50d90d92c4b086511a56cae95929213a6188f0972ac7a8da0652accd1614351101e4428349112549f0e610c2c8a11764045995b2423d454a5244c868a719a3785585885e1bc0bcc50691d44e8338f62721624a94928a2748083dae65944303712a5d8908bb0ea4b81c9864340b12724e959292a78f524244c275451291424a817a1a4f8909ca18653894847a023645096652847ca49612469e847a72274399290a29223c90122250486827e949130a61c45383f2a4918572ae224a694127a47cb109e976404588a7252524a08b3484c9)
(k 9 34 0xae91306094f364175292822b44d5012b6a2827c888891222a460a9e514950ae93e5885098918212c4295b0de5045493528a294ba89715a44d2d1130d959cac96533e4949e98f2beb0896848a8a7a88099a15a908b0a1a139226a289d26a52444c4e464989514ad889a82284871ea26a56ca494322a284c30893345149513921a5893d09d4b44f4c11350bd9b28f8c92ac3242745895690aae1624d4928f525a1928995f2422baa18cd12e4784b41ea4b4b29575edaf24a27a67db70a6a5a56ca194133e5751104baf6898cd29259c90855d2157cbb22a2424a4b58a12ce334b2864a92534be91122a4951f01429497937e5d4a69af162434b295b32e57cab941062455444ac94514a6fc568972ca55d2d0aea528faf659c494cd2ed93064976c3aa605e10a0ee1cc4e88509ea78c112e1627a89e9ca2a4a0a521922ac3ca6a0ac992295932a65ac6288d51410ca12fa0512c4be92a2a65657514557c3d521145162928a28b124a668c95ecd59a333625c5689d11a244b28c1222534ae95517b22a2bac994554c515012924845155730e2b2ad8478b13344a4c892126a5644b96512255d6b1530a5192bd92928abe8668a92ac1cc909390866acaa8ab33661cc324628a222565292926448092104393a898948ea0069195b15d2c42a47319a1122229e95615a3e11e19a4942f1015154304f11e12918a404528891b20b559013334495450de01764c4913a2ba364f515f03c4b8274b10ce5f4908cd15928a274649562942b56c6e5bb1932d6e19130760d8ac8cd4353f)))
(br 97
(br 114
(k 8 24 0x479b21ecb28a727a4a4256a983d92b4a41d8a70ee12a8694a11e4e8872c42949285113a27c9086510e1f5611291b24fc33869234a2823cd9504628ad0588ab3025c4bc8a50721c4d92645644b09513a44cb0afa0b20b123ca08ea2824844192b1a42a823c831b43b86511a0752c4a70ab14e2e84785d0ce5285289d2144a49928a16211e338a51c4274c53246449092a27ca09530b2584558690f6ac8830fa1c45a88d1924348f98f15a6082088712e27cb293d02c86925647cc929e5143893a564364990ba2d456a6a07d16229c4a8b513e9395d11a2dead89a92e29429ea0afa1240a66c8ea1fc27c9d09d4846290d10a47c91)
(br 89
(k 9 25 0x127274a2afa1b2404a52b21e29f91119224e9490d075242528b52024789513a3c4948a10cd1dc5bc4287729c6084ea2226a2549702ea8a3c4508710ee53c668f512e21a3a89d2343644a8712022743b93211e27ee190ee194f16a28460921336444a995b13d55c4690d13a47cb78c193d4e41d4c91113151310c434294d925a1e49090125227476ca9a7211a6686483fa522e6b787722a4fc524aa85d6aced9a349c0fe4d49d192ab80fe3c913294938ad12e2644691511340418aacae6334f116c12770c3a88d19267cd583b60c1d53f25627e9490d11e04344c6aca69410ea4349488d0662d92f29e1e2e192b5bc47c23c15c5b0f63044f9b21d45090d18a2e83244294a15c3d8b515a1e4508c505666810d132b64349494f0f210a6698711e2de97b16098a484c82644e4432448f127144208cd3644683248f4542b655c9129c0f26c85d19a788a10f127a608a098a16f23c8f878a6a8082944c89715a55c8a9e2324508951824bc5251f27a26a808b50ea2d89a852a723c49d0899e247d1112d4344bca79530ee3d453d3f0c916c4a97d0c921c50853a6a16f24e3c94a05f56511064adec1a52c98948d910e504ab96d2c2554a7843ace1b255ca72b6252514850872224851512712123d0115b1593642685d13e3045a8ad29e788528f110e2345a8c1142134cd0651e262826460871444488a12023143a99f25427eaca1a0a11e2252b08f54846c89927563058c5d49c42893a2a1b29a89d12e0a713a7aa222224a444535254808f10978a718a3c45d5bc214365271e25289ea420c9404908f1222314428973351b)
(br 74
(k 9 27 0x2644882e6b1a3e5b45394329e5bcc19429c90d0284bb2945387f2361e44c89d0ca684a2a7a45462827e60d35284b38509326842852f15a214a28514a43649a92b1221fc6291527a3d43290d28a1a4288908334a5491352525346298514a0eabc949066105590a291f3642b24c853d29284868ad2aa9a8a295955c3656f12246c0c4488ab14e0f21569a9322b45648f2522fa50850a4246ca51850a511e4342b89d14e1e4389420cc2486c91a4a54d404264284468559329a9492b24a4364cd15a244ad8c55040e612e12d2930a174a0ab2234a698f21a6081c90111b16d14e244ab93f25625c7a92d12946c4a50d0eab789cb7a09233e94ab22722894a21aa08c10bb27e4e414d010a52528f9152364f4a0a42274b11011625a85bc329350576e54f15654c2de5895705d364668ab0ca44d3d2562527a8ad09488d932244331291243291310e3f82986915a4e8439762ecc49591b21943f83b99a61cbd99325a60c2496709f5bc62aa61761dcb184ba3e4acb7a520a123ea992d25625c9f9572aa1fc1fc5f226564d489a8ca15709d6f14c1446c89d11a2457d12113a4a49a96327e27a554b39132824d495b2e3d4a195625a54c9594126a8db3e17b55ca193f14d2865a4ac9152aa5249c9631764b5532020ee6288f8ab69c18a2446c9012ac95afa0b14fc5091f0b16bcb787a8a14841fcad0acada9e8b1ace1622649e9562b22eca18ad60c1152b4a4364b78ca27a3646289927e25c569152563349a9011ea8db0a25230a8d94e272252484a10be29ec191f2aa61c17d1318530e44c488d9176a989c9291b25d49089aa26bd82fab22b42447aafa1425f5430a10313647a8ad0ca1c45299a11f16a27ec29425546c9490fe50c2f82f8ca5f4ac8248d92864043299a29c56ac64789584b4b126a2648092b2aaa791b43511)
(br 79
(k 6 14 0x56490890a3e20c808acade1429e8aca5e2de275130b1a6a1f4bb0b53144e462915202176948aca3e58c4e5670c122a9092b4441f42c69aa3e1b2ac8f21421767892121a4a44e90115a5281cc830ad16c628bb2c621c7f)
(br 59
(br 100
(k 8 22 0xae9390189ea2191e1cc4299f54c3346509c96247d152ae2f68990118a22a364809252725ec978cd0e644d45043a521574bc9095b23e4543faa6314bb09eaae53813d5ec9c9425d9292b2134a290122611e5887f18a3044d497929226404992ac4fc88a1a29e16d4fc435cc47d2b0c5a3e1b24849caa6514568479211623f82c52528a69cb98752f659cab87d242218c52c2404484a7890ace565290b6a5219aa294113f584a7ab627e4d40dd294344a4a758c12140423c3fa7ab088a87f17629eb1a521768983fa5629c44c2446751527)
(k 9 30 0x8f4849692529e5f4b286524e07229c8a9b25142c53d0d91624845d90d21ca68478990ce21c9e8ea1e22589129220c628855640e52912919a43423cf100e8468a24183719a10c3d99f0f11224784894e6c8588e219a3a829cf12645d83c98a214a50992b42724941288d94e4a44292d0bb2fa5e41ca424342ae0e49587b2a6c2841b3e1648d90d14e5886685d9292c44b89110a49c868a710c3c46c8ea1e26294a0cc2b94217648429229ca295d5644b8593644688508d2846293d15a4a54105d91f21a58c2ec46a7229c3c55729221a4889e9391e4a50a55d44a4c5139454aa81b252ace17c2497d06613c388c510ea28258369b2434a489494a5548d93213d1493c4a29611214a48694aa686c8ae962a08539274ad010a50a107a9424fca79325044881c91a25e3a807243b12219b220214e529e22b689827a3385d29ca093f2269087889a0ba4847f0f128248444d010dc29e47ca145410107450871364571271ea53cc49630a1484a29590fe4a48089110e5d83c4a09421b229422aca0ba2b82baf21342853d0824549087521a66850878a4210e809590b21e43f8a51f45644c95a555350a72362ac8691319a484368790fa1543888d29a4a4234a115a244c113d11507f2c448939484218991154d4b290d0a51532c529058a7e4d4a78ad0f2162949670ca4f48989147c4a50115b27a17c668791324fc199012ce8d8509292023388a9291854d4b39412264f42448d9060fa5d9b21322c46cca120236430ad983330e478ae2522724898a23656c8f93921a5381fd1f4ac4d4564be8cd057484aa9774fcb390d03f8acac65553f47c6286c93546c4d5010a7a6a5d8a714f4ac54d130aca7ec3b2e16230aad8972ea44c2653519a2529095d0c54e4b395501b55c4a56328219a339b92022ba4b49097629ecf92b5ed11))
(k 6 10 0x50a022e63e92922a2c421cc50850284b153d6f20c2ec948c511e28495ac229c2ea4c85391a3144b91510a33465))))))
(br 93
(br 100
(k 9 27 0xb914e08a86a2a21c7a9451575645504eaae898a298a126c397b2de2028f83b9155dc226918ae2dead8a0a4a202275272a618150446a520434e54a48aa72404ad82aaae10e9394d15223cb105c57b4e48098729a5644d9832aa4345ec9c95955c67d412a64942255b24e2a4a1a5e28a9e94908694519a4e52329218508a9ca3e17b47d2f0258ce9a814d0d22a80814d5725e1f88a81fa6a938274a29610e6ab92726a9e89c92f5bc282ab94f07d51423c86a7249c5153d2cc27a589cac4808f24442a7a5844e9016248a92514a55444d3529250c978a993d2464bca197b24e164aa93514a1b45996f3345ca420ca252388b1094a7a5048f95f286214a291e0ce2c44f08f5f44944a4b154c23ebd95510a284a098328663cada5e24a4552107707721cab0b32424945084398a454888929625c89a9450ab65c51423c8753ca912925eb78588b7a464d4a29493d429e5c92f43425e55c7712f23ea98b324e40430480a8a0cab782697224a8699a28258c589752b24f4538a51722842c4c110a3d4e55742c448c49d4113d4a4a992526a24e439162a413654a5e29e4f51105d2222c4f50870a4a7a979250a9a82668a7a224d44bc53a5209b4a567127404b32428d847891166284728a91262f64588d30e09ea522ea36122c48478a908b1c4938489121f45288d05162422447a021128890e0775dc1c48d282b181753d5bc2a4a081984f4d41f52f17154c2f6498a50ae228505451644f46d0771632c247a4e5bc4e423ca13942a42b9668984785095623443867126564a28468e20fa809112de2cccd08d0e50e65081448f1dc13822ca12ac1a4a90a921c488a51261ea22c7d2c4d9)
(br 108
(k 9 29 0x91a8229e88824c952ce284329272364f43ba6a1723355905083908a5646286915a22c3292a2a45c84693d12643a5224e09314c3b9572a656c328ad31e46a5e0a62549e9232ae4bc96a2608d3348f0888c11422b466a9e44c7a95724e3a84f469226113284244a91721e22443890e27a1427a92a4683aab212a2e51111b16324e5148089322250423c690da5bc7a91a1141c47518a49432923172669560920ba888b911e5984480e92a22c335111115bc24839aa6226b089a8ba1125585c4772ba4041c92525a1d49a8490b225c3e895284728a916d27c194b309f25e4f47a9452b219434a520cd12a284a796f55c248a7b0612a4f8a795265c27d6d04513e0ed611160d20d24a8771523285088b10e1784a95a152599e20ba0a64f82ea5e2ac2092252854d3d1114b4a692a5945497112d394cf8a697531e595632ba55d4f22a29ea08788a7ab29789c93d2ac4f4f512650c1752524611e49444ca1246b08b784453d1110fa3d4b38a911a1d472af658ca1802e4aada15c728870e29c8c1a2a24c91a9e126978a7a829485d4499672462ce28250a7aa788f1524bc92a36246246a791324a21c1f8332860ee1c8a795911e298a549c2844799a1ea2344e49292324e8a8e52e4b108d10e0ce0e8a28ba444a7)
(k 9 29 0x29e22449961101129159404b285d4e4b082aa1a25e226ae952152a4889a46494a525a4f411327ca98aa595110888d2c484bca525a4f51b0458f12cea7a82047c9f25e55c8d887116788a08eea79611564f475058a3644c1749191b0d2a78892c4af9571221944a49f2c29e915091a528f82c489a82b1896a9250c16b59c458932b294a8a2264b48d94911347cab0a789f4a44b4b14bc5398214f4e4444608a111a948b12e42e44f4729565dc8092f29246c949154845049191b0224ab484b4a2224c549610ca5145c9ea0ab0691629482c5294548983b9294844a496a8a2b2a483504fa86c39821621829494915525c429895944789d0174c14a4b91291568093906921c568a549c9a83a88889ea8a135254ae88b12e2b4f121a1148d94a23c4d88a91b1e25bc9291f2b64bc9e9621624448d8da08924cc104aa42162789272de46c3698918224c8d1a9222404c292315d088aba4045889e8aa50c4594225c0e28f9e29c8c10ca46c7a95611b4449a8f111a58cac94521a19422d4f0ea3d44d887126111234c152414324c888c515626c5686522cb792f2b65c82351127229e789530b24f4234a124e404a08752cccd)))
(k 9 38 0x14a12a2224891b06615c8a89d10a4f422827cf114414a7889d2526c848a4e20297848a8214a6698a14a9a8ad0a790e6298a458f6404b087708b20c95843ace254f127a1b28889f2944d89710d2442689e94e2144789d066122978ad26a15c790cd1223a8b08ac9e2274489352a44346c9421269087889f2d403615c8f98112625d2921a3c4668a928a60853c9319a4d4528ad0861269c8609520a4294490b22843a89113a29c8d02351f27246c27cd924cb784d14e4bc46d292c6274174c524e5c88a8514d929e5b495a524949e88aa360f48f80f2ac93d2361bcc114e1b44692e23c868711294041eca910a3c44f5110229b28986c91b2b64943a96529e4fcb686cb0e498ad0752d452935272274439322ee1450cc4f45723c5152327240410935056a8a4681e48f6242b23290e2ee2356706093f54c0cc2bab248c9386084990a46a522ee2e246aae05d24a48d3d19a5a4b098920258c57d2716328a53d77093a7a9493546c1749391b252908ac9154342226c92120289836449c874f43648d99a2b23a8ad94529c24c9b091a368089e98a10a94894ace19a90856c499b268cc695510a1d488901302484ab93d44c44c66a1aa08908629275dc899532e46442a609924452ade479b253cab8c506c89ea72a2ae24d43349aa362823d5291292841322345d30454c898f529e21c668851428f8938b898a5c894a1a48444c869210a1335014bcc9))))))
(br 75
(br 122
(br 109
(k 4 7 0x152294688ab0b125e4dccd28e1626a8a7)
(k 9 38 0x1112d2564bb98b1b21422364789511222c1a575113104cf87704163c3183658b1728f96b2c43644b1591b44454911f2224384dd6f11147c930d11823646f06c8c59a2274ab4d447c5053d3540fe6c8ac84b23c8f89313a2d450921222948728a10b2244909492221dca513716b2866c8899755bc888a513d3545dd1f0da2524449ba924f8304454995043c855a222a427a889a226a5f45d9452de8f8a0827e49a826096b2fa017d914b48f8ab3055924a0ca9a88f99a19a4784a93a1625c8bb3642de90a362826a852c8112a5045892713a3549591b222265291292d4b30aca7e326b7ab24788d13e284ae92122a12d23d4713f56caa96713d4bca19450b13345a86cafa28251c9d0a0a5a184a194711aa484faca2ac364b929a3542b22e43a9ca274d085a9432b61e40d97f51c2c4a11325245642045652f11cd98610e25f4a089d2d22843993f10e67cb29a113f51c4fc5296128e2597f3642949f2ce948b28b114b504558b92865f48a921304296a088d1aa4844f965344524ac8588b312a1dca48a74a4a089f2ba59d1110b28213c5087b306274b38ab14e13a9792122252466a6a13a27ab792109d50c9283357b10ebf96718229411ea58fe67cad97616509d5a56f2ce3541fd8f4ac4fc56d291724d4a38d9156354b38aca8a62cc192f2568f8968a2a7a15928a4d52f28e5fc9f859504be8790564d94b56116a4542ad212561b22c4be8e50f24fca396516a2951f14209ea5e6c91f16a1e45293a2b25c8558a09594bc5297d2c225e9a8cd16a2ec5c915242a48b78811565f45c85ca6a2ed110b1222344a08b525e1f8689aaab82561254b10e5fcd09454a43a97d26a5d44fd212ce3344849f9422222c58f0b119a688588cd26427a58a5e14ea48909828d98613a176688b525213e548548de13e5586891e17409f30d6126e49c388b50de2b45d891242528949aa1768884453f304cb))
(br 137
(br 93
(k 8 19 0x12211e2024fa2222259ca39372722354109b24e59c4993728e0d923c608e55bc158410ee67c3696217b5fd352ae25a1393c423d412c44689e9b20d9395651270e5365354bc27a3652f077334908409962548889f1165289692522201aab896a4e25ac3860a9625ae389a9ca1ca2cd9f0c5a6e9c95762c9695914a68ccd9872a64d48881f26e51ca58ee1423c48f16f1824945fd571594bc729391547f1912de4bc1792e5574e4aa95b24a2de968609e216227cb395b25ebd94509527a2ae4589f1ca2e4a51591214457509f4d51f)
(k 9 32 0xc111a3c94126a254cd1425646c86688d2444e8a91252e4234a09115844f49909527c4d4b510e11f3643f98313f25e21a2d92649c3656f0a0a7ea585047d21a17c4693a27c589a20b121c6695a0789622e49294536490885a7a14a8f8c11a229a554c29452ca2e42cac99731654e4c195b2a6514249851726c94312f020593086968855bc4f8b528654cad90b4f4be8172abb524844795347c4bd671454955912d24a2048593d5040344c29b2a294b2722d52d242ab90d24a0d942c8f13e2429eb42102364d093a23e2726c8f10b1505470be6c8b52ee23c4f97f29a66c4fc5bd1f5ccbd95d0b5484aa8418950ee2cc47a7a16a3657d11f27ac182f92d54c4b55b09d59c4f4a107f2a652c5899a1b2a094315351d111452723c4a091121a2acb097f11e27d0106885ca22254b09392f6294d927a4344f8b50ada3e3649d24227a5098311f2b2859014d41b24b4b38a10ea3b9611ca2ac11e4c96629a608b916f15620c1425349097b1dcf10d92e4b11a111e20c908f120240815651d571fc4793d2f642cbb96717f50c27a4b52f2aa51c9097d29ab794b11c4b4b51411474e49d0771424fa4e6189c82944b4b11421dc478d21e4c31522e42cc248a91726883053d2025588b1121cc9b080aea14b5d44fd654d4c59a10ae26a2ad471472ea37852a7a10b4fc813061015d4d086d5bc4fc4046d67c2946c9391024d51f09f94a404405210da13ca092755c2ac2825dcb2a7e30caa8da23e5085593e156528b50ae2ded0a226585a850897a5a609672fe2142a45599a60c1fc930de13a2c4404cd2cc2d42c4cd5949b85891e19aa38548c132cdb))
(br 147
(br 109
(k 5 10 0xb110eb7885454968771a213f0c12848a88526c9d0f129c6589793f294514cd)
(br 101
(k 7 23 0xa50a55ccd58c35ec952ac178a905616c4592933e2d4568bb182a396b07e1861528589e2f64389f84f50cab83d93f1662b4609bf33e21c2b86b17617d4b2ce09d176b382f2861762b2a18d610262ca510115c13d2ad6730ca593e2ea17b5bd3f0f251427810cab2ea2f8571164846088917642ccd)
(k 9 29 0xac97d24a5349c9351e246c478564b12e46a92d07526c244b509b1f44684890a1a2908950d12160b1344d911646c870b60814d458949081284cd0558fe27cdf90b1dc46c5c85c89509ea5e429412722744f88f0ee6a8ba94a14919cb093d364354b125a0a72945ca4a14a25e5cafa10a4584d84094a508a4a4225e202ba91b3344f413e354695242c4d90754b4509825d9a2284949012c2494349a328671c908d90e610128620dbb5ec50c3282b8bb4f49090b25a4d49f0bb21c2864f87e27aa38cd2ea60cbe9875ec0982b32642cbb9cf37e0fc2d96713c3443456f2f61cdaf0ee2b22543053d19a2e66c921115524528a12869f8b793f2ee2ecb388746c5bd2b10b52c2965f45aa8e2ec4a8a10a14042e46ca924845ed3917d5dc4f4a59251426ac90a7e16127e478d52362ecbf87e4ac2f65394b176484a6a8613f24a2f69e9930e6479a307e5348d8472424ad6f10e59d8f1470d959cb7b3e55c2e69f89e878a92a38b7a5621c1dd9f12155c1dc5b0b15fc2954308f0ee668abafa19a42890a4a13d322929871736a439957256296c18be93e5fc23cbf93f17d50c4c89f0ee4f468ab213e5fc9fb2612a2ec4b4929623a8870790862c4cd3647f0ab172534a596724229ca291b1aa132329290858b514e2e5492367886c88130429d6d0858ee14eab8ea2164d89d09b2ec574b11675545cc5cc609671dcb78609b22e6c18a493646c4e97b404404728a498f24a40a8614926a8088525a6883a9290ba204528bb2ea1b2a4894b06554a6894a02504d0943125514554a097310a8583a9aa2ae2951b11b4d53d4bcc3)))
(br 109
(k 6 19 0x27e26cc11665cd0119627aab98113734c2ad2b21a22427e23c659650ee22c468992ad1524a4d4405470aba0208d40565196a299a27453929)
(br 162
(k 9 32 0x4bca5334be87d15a1c43349b8ad256808912d624c8d94b25ebb8b0a722242aca90bd86f0fe22447896788368be34442cb31820d6102258792e41012949e92b2c21e4548b327e25666865a966c87b0b33045d0bb5042e42e45f27c0b947c9496113e52c4e94d1126c93f0204d913f2ac3c94a52c448b332c6891b2824382b51f27e398b388b03391b3445991f11f2a447cb7a7242c6092522a224cd15722a958278cb254b08598b952c4e89a93e4f4568a705d975364388791e22e49f91b152528788439729491a1a22a4948cb1394049694111617c788c13541aa2e46888f10a1a2439764d83881029795924c5298531621c4d86d13f584b90f122424cc127a12a3049113e34465901282334d3022cd327226a6887294e354b927a4b46c9010b93042f8a915623c4f9322521029a8408408d91724e90e1a2354910913c4245750ac902608ac94117429623623e4e8774bc9fa6a3049291a053aae46c94a5e23ca59251825649f84397227c194b31351722e9320a19b229c9c9011a62ec489255653d0b7a7a27e5ca8e27a3c44894a09f23e1b29787f2948a93d11e26c268570f1354608264c110a1e26989e92f3644789497246ca715710b47c9f92d1362149d1a205f2b23c49faae4a4ad88f13e2b2b788d23652cb30d9252928f20409566883b9364f4a393f22a42c3649d034a02234a70f24a4364b30cb1b24348a93d2d2344a394127e404c11491741a24f48126aac820442c5f13f5f4d90921c44d94a4a856d3f10a554a596f28e4349589aa3e4944fd3d2164545350123634c6089f8bb5042ec9b334c3)
(br 172
(k 9 30 0x1ca2f88b1e25849f87913f28e50c97856a4a5849c98b2c45243d8850ba50c9283d95a4bc7294a1624390d34c2ec408ab1bc1bc9b11e2a44f8699a20d9204428b50ca26a55c5d0aa29c5d88b136598558bb05da2a395211366089788b1293943446f2de1ca5384d0be2ac6088f13e4c817cb50b7a965849794115650c4fd53304214b09e226c4457d1a22e42c50113f14927e51cb2a5a5f44a84fd4b614ae8a5a2a5041952f2023441729fa6a4e45bd3d13f25ea19b21015bc609351724344bd8529c1b23f853af654c488852ad2f216614528b52024548884912f4d47892117213d4b4ba9412424d4889155245cd7f1495f4a1aae25a4f49a93930623c5c9292b63451f11f21650442c6c9012224d53d286b3868852d2916aa4858a5a2e4428978753641fc2383a94e0387292d0ce14c5c91e4443051f2ec2c45845c92921a27c599bd3562ec43985272214b29490cea58a52ea2e6908cb23e2d5250409b215ca389905e1643684f0b91ca4449e94e3048a90110e35225e4fcd49ca59cb11292225248a8874341025286c9432c49512d24a4bc53afe0a62051f0b10ea5f4b39a22fe47c328b92c2344bb0d4a7e3b89e8650ae4043b8c10ea3449f34cc31564aab65ac609432ee9f89f855830d3f1a2489661dc2b04318c2d87b0e622c56c609261665a84bc932e42ad7b15227e5286186ca6a2954b13f1a227e52ade2b43588904dd355d4409a1316224a485711f5bc4fc9ba966585997526e2acbf88b23e4f49f8d11e2224b10b1186454a39360a39752a645943282bd94b2de1fc5dcc1136242618ab8ce126378a48a58ce5052f1751165297611f4fc7890d13f4d48588514a494a58b51824c839845a220d6498a588b62c4445f1962aa15a7892526a194770752225d84fcb110a4d478902162438950b12944550d18610a1dc9b34ccd)
(k 6 18 0x5893f4849094a809711a29e8978c34e44d89c88f965294d31215f45250d1555045c8a90d9264292409662028a880835a426586194d1665245d92112b50434d3711517523d4b0c346d11)))))))
(br 102
(k 0 0 0x0)
(br 109
(k 5 12 0x2a4f51153543b84ea5e648ad1e20f11022852912b57c7a9212d4484cb49c6988f)
(br 79
(br 105
(k 8 35 0x1e20ba29a509211aa4448a9011821a22853d13a524948990808ba4bcb50a11dcc30618fe112299b27886d2922448a93d0faa294110a4043b83325a1d49081fc813044d4d1135284bb13a13a5a86f03b24c2f92a08b13a2144884a912789411aa1dc1e22eca5204199612022d45093d1323048898a07f1765044685f514268691062d4808770ae4844c85da223445090e27a4ac4ac20c9e8753043293911f4045153511a584304d50d95b42149d19758c13c3f92b2c6438a10d913a284b09733c45281fc87444c30774843648916a5384086092d14f2844a5110814844a85da6a1fc5298624c4493605aab24941b221432ab29e92b11a1e2515351aa1b22143887d1293c48591f242254a50d9182a78b187f26c294a10d90fe3b9861bc448931a23c81351012051f13c3b8851425f41e5112da242564d097d10a4a8a530c498891b256814c81092658b1)
(br 93
(br 147
(k 9 26 0x30c5892f2de26c96b422e467d4b0b153c7a8a5a921b2b28898cb5f45642549688b162408f513a9489491a1026a89e97f29e3944e92116244c3152f2ea5286f04794b0aa294979b20b127a52cd925e94868a8a5d419d012420de6086510135414a6ca7225e142339721724e5130b91624e966306358409425846c8f527a9495524a57c4f56f1294544a5650d90940a83d4870e46a87292d1422244d88b13a2e47a9651aa0e4b10813049085548134452427a4397d32c355751624846c8a11828084097b18234452d3d1295ac2c5250814049088d0cc27a32c969551a2408a52421aa808b597d2847a92a141205130811611626c86092d1b2948f50a15942c460ad61b23d4b68b12e47148d0b93542845894a28261c29d29404186a48a51ea908565411b22346a8b93445d5dc2749489b2262529099d12a2aca284a98a28a6086a9153d45c82ce80abe688a093910227adb8a528a10eac901342314505633641623369ea524e4aa9754b523)
(br 189
(k 8 32 0x43821c91225452ba194b68439a2172b09550662541727288b13a32c608a12225bc9694153c4053d0b926c1b225a4388f1366ac812722b23444e8ea2523b84090a2346a84f4d929424aacaca25a9a8969352aa8885c93926a5098604f2e4172408f12824d48890e1e24a838a7a1724d816172918ac8b930657c6196728653d630a594330d2108fa9e4a4b111f14f23edb96324a50c9792314a4d4be8d528a12f47cf1054a6a48c97a020cb2a55d12d1524046591107c3c55911f2225c84b52f4e44d46589ea22cf888850a7a618ae9432a652c9789d186b28809391414849a8b0a2218a5c8ce14f35e64d3d23e23ea297d2ce2724b52f24a28a91ade899b25bc3a88514267caa96728625a9295d0da57c9189d14a234b18c314f354575351125142c4a912205d1c4508912e4354c12263442468aa422464f494a2212d4a4889552264844853547cf5)
(k 9 22 0xf11b20ca2246897214a454370888e62749e9752441aa5c9215b4968b94a44591527a4047894112a284a48dbaea24496911182a78344ac8a52aa9789d2421b29a92d2c24f419c4388f27a2943ba9e12261c52b3e1024283394212d53d1130c2e4ba8d925a304589661011354459f09d4842b9252ea2425955f16542c608e525a8986c8a7a925849c8aa4849483b9025b4cf9110e2618852ca14f30d2d14222c49496a2619c7f047d2954c9c87733e4d414a1d8474d4528a110d252888f11124a88f172a78a2a4a24a5fc688bfa5247c6b12523eaf813d454dc3444d51f484484a7894a6e7a88f8f525a588cf8cf9423643b9410ceb3e9295f23e34414b21c909729b8b108aa424a4f50b128a96aee14f2be4dd1f2da494a098333e42c47c6744c23e9692526e4e43d5590d11e22e5450c14844b5650551aa2044d8c136e8986cb3e454b30ac94f14278862a225842e4d91113444d8b8862972949410d92527a89c94545490a46b186194511225a329370b913630cc2a5e30a8f86189792d26ccb8cb54c11230c429972822849558c25ea09a223e364ba9412b22146583aa5a28449a9e48c30cac89b0ea3046884924a2853d05855920247cc34841366194112953c9693d163284b587524688853cd92c44f49c8b908f15954cb19212c2554af94b0c4a7a30457d9f13d205372d22e51116514f2c2245112c6234608b13c41e23451f3543c452a1626e2849794510a32d0144c4dc948a90158b392915c9295f2c4469b22e468848d3d25290868a8a23e898a49290c14dd113d56f)))
(br 92
(k 5 15 0x734d4d914a4a45a93f0d93144d49d16622d270b325e564f51624444991f)
(br 147
(br 53
(k 7 22 0x6514a52a5658c299b21026a848afa484484b501614e2521fca52744bc968968fe9a84d46c9e24848a89d2822653f1ca6183992f25244c6a9211e2564628b52d65586f24622c284ad0572c4202a593926a4544684f2161e4908b114e2b4348f52a40e66c8d513a16c3385f0de5ac918a916a2c4d1)
(k 9 34 0x922943a9390f22b229c9911e2745a8a11ab4a49a86c9a23541613048128a4a4204f52961944e9392264849288520221c364f10fa2849a8644d91353d4609a218248c8d0a11ea1f4d50c109b354b5095162528fe07526a0564d46718a18c468b108d1dc9111e4a464d130d121c2f89b07f1227884e9aa1ea5a8a59422b82d468a921026082e8a710e159156398ee314a78751a242c6acb312f0dc959b21025088d0a73541a44943a8953645083390a3146a86c8c12c6788b50d93941bb423424e85a878a923940ee538b32566ca6a13f42c9791317326aa594f4b429c11c5147894e0ac4d8371e44a9212263945a8c52945f4106538e62b44f1670908ce29c97967216bd92b0a758cc9ade0a28665cc9091325e53c118a12cca585360c2d4808e513a1011dcc10d24d40a69489d2c218c4187928629c95859a6a2344c93d0e66c8be89529417d05d304531e22b44e8b50a796619a9650cb797f14e2ac4db961061dc6c8b0ac60eeb98872423445685cc334f4564ab226c986c8aca9658c90a4a3f986216244809025fc4689d2ea4bc3187b1061a4328d52260ee254f11362244c8fe1865084f1ea2024381e4a50ca3987895a0fe9080f24e8fe2d4478830be1a42449b1422b42789510e2243990b344244b11ca2d8a911614f3644f4ab22a1ca9487909e40489821dab09eaf68597524622c8993a102504a695922a25444a421ca508ad025467226484b487920480965252608b79aa1a23645b09d1222946a96214529ca932c304102608f11422d49f81dc731ca4385086e1b2599862b43047906c9662d4729a22243649d09b2c43644383b13a284788b1314658439160cb4f4908f51124051307f162278618d90d91cc5687916226c7a8b62a42f))
(k 8 31 0x4e87908d3c46c8c114a4a44bcf129ea593d0ea2344449513d1224e88fa261064c878a421667a85b4992b47285683d4b3274d109d0813648f824a220cc89982618688d918237e5f447d1327a524c3132a28689620f130d250b52842d461889132454948f51621866096b3543266189b16f1ccab1169f87b1fc5497b13f2264447a82a5132c4609830ae6584345249491f3044389b069314858e51aa224514d10f510e5d4c19370d61ccd90b322252888a46182898a10e51323146c8a11aa304ab1622a43d8feb18a7)))))
(br 147
(br 93
(k 8 17 0x43823c8732421d3d1aa0fea59670648b90c14849114124252cf50faaf823cd52544d95a364ac9632ce55c1792d2fe11e2546508226c3b98607f48494943296254438c367c5d42046a850992a089e9b24a430ce52720c955c9d172155324559652fa2745087f05d4a4c118b172908aaa5a9786452f0508911129797d196364ac88b404405390de83a64897a422e4a50c90fe3d43049508f2ac2446f0c94845c84088f0c6254908732c61fcc30c924a4843244d89d10a23446cc34f44855907f254558821364845c8c30ea2a46b08125e4844a8cb2956f)
(k 9 34 0x2c457cd90cc9b23c8f112a2149689d03653d2965d43c9010ab2741f84f2aa5255f31e0fa5497f08091e5a8b132c5682ac910a0949242404910f63f8a12aa2d4b2850458921324cb0672244a82f9321924e8d51e24a4c105292f1822c4788851aa2ac27abe4a44192b0ab1fcc508f18a2b45485588f1527a9291aa1ac4a8b116a3484044e94a2d460935282062adec88a53122d47893511a214809223551b04899205d3d4ab2523543596b0d250c5489506c9411aa4055f2c4568e618a0fe608de18a4bc3488309e2745a89915a394871211923645892f2e44d81dc234b99b220c494e513ca19ab2962944f43491e2e4b092b13609e7883f0a08c5192b0b22264468951411945293529a4a4a291b0655f44f54b065124a189e94b4acd924211b57cb998f2522449081f1663b827ab0929364959431aa9c86443b9b27889a8a51aa4e46908d11e1a42926255f2ae2cc771362b5650608ee2cc2cc4d1d47f02f284194a59962361b23952f13658c438792422546a8ad1422e42848f2141e44bc4f0fe1a4508952741e23f85252f52cb397b03e50cb197f10e5bc4292511e394658a105149931e15c8d94b0da9e8f11722ce8097f12557c1fd4917d29629447ac208a1252b1426c80d2a49431aa2e4c79392c64c88f10e10e2c4649671723045283b89e6c8609e2484658a10bc27a808c91723c4909292ca102b08ad1964ac9d1ccc3))
(br 122
(k 7 26 0x6086086c89e408fe4c8b114219c4795530c428949720fe48861a2212930c9d1632a430d211162d46aa3647cac9410c10771666488b07525430ca11522e40463585092a26c5ca5221cbf8af87712a8889ea3e2220ba60ab259c22455c871bc30c4dd1f484bb06a91659cb996b2164a49697f28e304ad9232ae1bccb)
(k 9 31 0xb90102378f22164a521282ac86d0ee2549e9a624a8d887027902ac8752de1b44e8851222349c895132184d30a53c4a08a12022a52f12f0f21ecb191b30428a979361022cc7f0e522a17c6289b2c44785c91b3542e4c90979aa2148881fc9b10a3648f842c9512f324254979aa12a32897afe258979720bc4bc6f03c46b2521648689d136394458251121bc124951723254505e3991112f484a50b910a0abb0a3b89b354cb880a7a5844bcad12f63ca091136e4389c9592c23c4608ad2965946c91113c1121e2248c907f22cb789b0914945c94a13ca091a1aa478a10ea5d83f86f25e27458cf12de3940748b1391e225442891116265570be23c11b4a4789394bcb92422c44d9560c917d26a4a50124a504958ad2de9797f1a7135174929150d3a36a596f21a3f83647f1e41766c9ca4e45bcafb021821e43f96f5944e8a090a3c430478a5a14a2140fec885252d4bc9e85d204869650813944d4928ee6989482756f2be55c55d3934d1f04847f12a5ed8525a4a49c894ae630abf88f9622becb8589360ee3388dac211b11b0bb584b289d21aa5869d4b514585391fc5091f5bc27234d572ba56c9487b2de5256758c2de6147f1491dc0ee90a3e23e3c85690e5fc46cb115759c1dd6104f0fe4f419d350473542b49493518547cd30775841fc4a44909e4f4928774ac2946985e17d30480867272194788be0ee648b3880a964a4429252c258cad89aabe4b51b51473111097982408c526a1825c82494a222ba86c8a5394205250911d40c12448114a23e4399212a52442878afa4f427a9793926a0854bd2906547cd905e2521f847d292fe88842a1a4942c4b089b15a484e504891f132af8852224b49296528e4a44a50b2f64347734c161204d30d33942f8b319d590c914b25e6c88522213a3953d11b1ca5683991b19c5097323cc30d908b17c4385d99223ca08a11524446092116213ccb)))))))))
(br 143
(br 91
(br 114
(k 8 28 0x2ecb112e214b795d34cab8948b94a4b892d0ce9893728e5f51b28a1f44a45a92121c25d35046a9a6886194f27a574b688d0fe514438a3176a8868a9212e214990949624846886717622c4c97d49c55c8daca05ca366994226a6582c52731454851c5c9272426a49694927648d291294c44c47d26e2aea88d1266608618204c324e1ad1b16212730d2111b344b686904d48746c7d0a94ec999513245789885c92e214ae97d2a25bc5d84e992262579270bb4dc30d1b1272c65e4c897115d4f430457a8a4dca394926254430cbb0c29868d86190e1f4204cb4a42e4ab94d26a5141729898632c4c9491422a4a51271514ec9494925646c3453717626a535314850502de309625ec339451a625d2910a2522525897214e939312ba34425d511422a42a4c115e7a939)
(br 104
(br 105
(k 8 25 0x9324c7d2ce2e2459651650b92c53b0b91a437888ade162272448b526a255590829624087713e20a47861a9e1fc4c4588b554c3a84089cade8084b5532ec2ae214b942c20a4c4c326a4451b05ca0a54c4f8bb0d24042e48d08290a4c93926ea2842c9897225412e2f96312a222409314dc2c407d0b2722241ba76272444ba8952ca4acb7a0230c25c2d49a95a2548f13153c4c488a36202224bb9690fe4ec9c9652b2a284484c91a184a391115a4d49884b8fe2ec514c30ea42c58851d4546d0533411a5195910b2ca224992721324e4b90d22ee58c458651725652112126a23c46c9925a4c4a29512b24e44592e2725a89b93e1212345d12a7a81464c87f11e4ec209450aa0dc2f89720227c508814d4f1)
(br 171
(k 9 28 0x46c448b12a42b88115a2644384495645866866a26292859650ab2d47f2a61661b8430891564dc9c9650be444568b31625c8899394c42ccf11310552c45a8950be21c4dd0b1422d84c8ab06e10c9687d1522845a8671e299822298905334549232724d4788b52ca5648594f10e4984a8ab152324b2887216564a89393d414549c8b1661bc4995332c4e4484889722d44e54526a12d2d4871353c43045ca622c446c889590934d426449a0a1fc44553099a22808458811722ccb10b32ee264b383491654cab334444bb93125a514a39350fe1132249387f46c304b33d49704ba36514b39011624e4508b930c2ac9e89ea4e2229c88890228454846a8a53c9682348590e102a9a6a07d2acc90cd22698844d532c4484872423049197b44cb896715232442890a6a554a487d25a292938651354044453129e202a28d22f6b782420c51126a154608452a248c9394525a4c49c97b15259cab137142254b79271524b50b1627a85098627a2d23492d2661f4ce87a9924041f4a926249c0ecc30cd16a2a49894f222324a9a922b51b0773c4bb)
(k 9 22 0xb913244c1fc93a0a4e428d1113125c4e50113127a4988295205728c618b924220a2a8690fa2b43a9924b424d330f50cd2de49ca32e20aa4b9531524b49c8952c41268d8668871564cca32d4788828a6a9226e3d521131444514c911148c61888a72242b788da5a4cc789761022de5c8f1216072548a31e22e46683f9ea5985b16251c4850549c27c6b0b930c59d1b16f1e2404588b919a1564baa632c49824c9f0ab54d3360c4582251b2ee4e46498913e5944d5011625bc9190b11b44462d5310531a28a4492713142c589720970fe28442a364e4859862029d84456919254c5a8a925a514858ab2a22e4b79212727aa5612129227d3314912e4eca389f44420299a722669a882a620ee27c9d85f24c9684490111a898828669351928992d2ec19a5d8b942c44c988b90cd16a888d20b511ab18f1132438514bb137444908972a27a8889054ac2de4049c899216b19112566182e53529251c4089aa9a2d43d4449490933345ca2217b4c4a490129e3354525a26a4c8668931762e43fa0a12a2b44c89730d1b13917c9b8cd27653c4f88f58c26a9890128a2a5750c9564619990752646089aa5a10e789212de0d642cb909aa923251b1452425650549c65)))
(br 144
(br 105
(k 8 25 0x2b57112a5285327a22258858a56172988a11824048a8230fe1dc2f85687894916a4acbda0255c529532bc2e494a0a12b2e4478892724dc7d0b88cf8d24587d36e4042f87f1421b43b8c60b12743f8672b226219cf111e1f46093727c4e49b9292fa23c578a13d42527aa3617212a449052361166085f15e404cd094b222d43049f222174589590774e413e948f22e4c30a500fb262e4372b25ec2e4f526e0d6ab8458b90458de338c88ee046abac608e20c6592e19a11224cb925a3d49b877202478b19530b95243b8a526e3d48d89d1f42c47a93e19a2947f0a50972e4448bb98258c8a8948a53d4294454f516a50844976404294bb93b3c45f0b5322252a48b912e27c7a95930c81)
(br 102
(k 8 22 0x2be1129a8a519223c5c8571861528593d29a2a632501222196588859e2545111724149293726a4c4ac84b8a330455d6f11b67c46c2fa6623661860a761469387f0b91e24dc9a9152a655c998ad11e1fd6316312b46c808b52665445195607f2a4589964084b849a362c43f93b27219c858cb0479625249d9010ce42c4b8f1172939661110ab4d5631315348a9052a232425cb1049912254c12722bcbb19d13d3049b93b216115565530588b23f82cafa2544f4309561622b43292b2924e455a02162162a994a20a4dca911b1725349b9790ea5449ea6a2362ac5884713b6746086088954c2b47f10526e2ac858ba648329113c48b)
(k 9 28 0x2b20bb236889ea4ac8597127649ca694911a414949464b4cf84306e16c4b9570fe2b41628d8852022943a96a5649c88d892062a889591b3042725092b14646cba8c12742844f8a51623c89488f33e454428a508e15c9c87924e24e518ad1dc4f49d8949530fe45549202292305272621769a8608a55644ec4b53d0da4c4b1204272938b110a174b330c4a4a909e9292b252498841a7612a9384a93e6089391e4549c88506092a3c88da0a4d454ca50529570725d8b11294e43a84a8ae4d4519151122aca115a1421629c88f15a1e49d1525788da663c4151454a49552ba4c4b892b2e620aa69821129493514a2c4569721272e45482e4ab2bc4d5292de1528d85c855a4e4081568a87f25657aa617224e898a336e1fc578a927428cb30aaa266088984949a91544c998a722c26a899025d85ca160938bb0c4810ba2b45c9bd2722bc2051b30cc9080b0a564cb92d12911e68c4a880af613b4a48b2b22765895e15ea98a9a7a13e4cc9b993166204498a744419c4ea160b386926e23436b0a2aa7883195a15a45a4e2525ecb894d4f4ad95332e2cc8702eccf95958d5334e59cb59930ce25c4b5572724dc53527171163444f10891f49da261623c4829333761f457a620b119249d3d30ccb)))
(br 154
(k 8 25 0x5a8d35644b89d25a44c958a52f65449988b0578c327c1a64e5012662ac4990b25458c5389346c27c9709549c9919913e44cbb09481f4c19a6809332547a92726e44c8d87f15650849d3122227c9489d226674ad8ab2b230cb912711b334b30d313a23c5591b1ea1a65c8bb10e44c938a1224404578a72664a46984fa0a55c5a88719a4f44a99655ccd49c1a4892e25245a9152722349486514e2164e90125432c49a2204587534d0b13a404a50ab893334b30889a64544392714251866a6624e22c57a361311124a91123612a458a70a1454519762e4f1059aa219a4e4f50a32049d9290cd58c1d51314256485859a4e15e80869127274618bb3240a5302938bb043976b8a265a4948a712a284959571ea46ca4931266564325051463344c4b90953c4a9)
(k 9 30 0x49d1524a4f4a68609862d44492d14aa486194911b3342392319656451a621462a47a8a498230d2909498222aa490120a32c9503f9490c10dc4e84ea5229e51a3627aab93719648c9da222022624a49d92d53c234890cd14c9e87712a172528ce1121625249e8f52cc2ac899312e62e47a92927628d1125c4c4809292bc15e64a66202304bb027a60966938af0829526593e34c4f42c52915a29c4e8a10c115e8a8f525a1624a4568a9266988a50829334c428d292e49d84a5055bc414415292542c4c50a38c146cc314d23608a205052e49d96727a2d44a85d0ea2645287f11220a588692a63d48b34c1265793329a2146191527c2e4a492942c22a262524af0c259d4f05c846d493048b033972204438995b4858b12d266866992262aa882a5214953d6f1673225d4b788719a2bcf506692a21c999a92ba294334c92924a53d14926259caa96927a3d44293e0c103112c449161727a9a600ed69454ae8cd2544b92912919ab78c917234cc30a986955d19a324af5bd3b4440cd2cea78f536621ca38b7a768888da522226192d08b4c5510588a98b13349693d2ca59c54830cbba22514c9149414324618674a51b276598455311311825c89514a20a589672ca4ec9689d96f4f52706182051b3346995713e60cc88ab444444528811522653113a13a262265112c44c454a5a29aa28a79474a45340955dcaf2de8d8b12ae54499915054a2a66ace0af59c66a7613b515274052b12513d14aa493b26232c9393317634c4486915e264949e20668f5306888c3276222b789509d284275910b932453ca6a522cc93a565147882745592709d2c52b0d625c2559135a58c9884e92930c5d8cb12b3344a55d4045bca2a461572de889372523c53d33e51c28e6692d26e2745d8b926227ca92b244d39)))))
(br 87
(br 89
(br 100
(k 8 26 0x20210a4389495224c234573020fe6683baf64bc4bc809764844fd0524256414d3b28a948912be494aa93d256534a4a4e0ae122284429255dc3d9211764bc6712509fa524045d8e549ca88a7a920dc4992b5bc9c859c938672caa2a2a11a09914a82ade0845d8772f62529389184ca5260849142256808f529c10e49c245392ca24c8093d514cb92144c2844696525609eae84990a2ec7aa220c315d4fc2b95f414414cd24a56c9593b1cf59c9088298a454979130fe5bd530a49394555714f0ad926ab8adace54c46833976256538564915144ed2f0bb3d49382a8c544cb9097833ace6bc958574a44891518220a2ce9ea92292538a799a2ce524bbac62a6898524931b21fc5d8b1aa62e45dd293021674f4f509344c524a72be88859d4949c4fc95a0205706d351134851b)
(k 9 38 0x7889f11b2351125a48c9796f28a4142f93b2ce19c3b927256126948f21262c9530f12ec14865111124c113a222244c50828c524c7b0454c11e49094511e4bc8299a0a692e26282860a2227c5d9262222887b13a314304a70cd3d43156724e5c85d8f12624841e25c9213342493905c98a9490111a438919112844046095217d4a4389511224ac4149ea220a24e83909d3c48a8ad2026c88084e9b211a7888f1592e48d8a916a55c2e44455727a2545688d9e2668a74d40492ca28c9793d29e394968770ba48c498bb27c828650fa9483298a55c5382926a5f42c93910e15a6c91b19a284478ea15a0cb29c8d25a4040ae13e608de21c3284a46f2020debe9b2202258ea060a4e4c50520213c669392ae13a8888710a2345111111b4d4910d918a4043b9390f621443ab20753648f08894e0de6088d16a2223f88d8ea4b446d6f2b23149c8ba1222354530c404538752be5142588725e53c2e84155126240454d112524bc49d1b2de6c88095a1051b28d96f28a49cc112948c20a9f9711224c4a788f2924047a93522211e8a93910a2224047515aac88d952222304b511b24c29cf10f52565c93229e3d49797329246c9588f1592369492529a4d45693d20a4c4272ac91b13a4d49484f97623653494a5e414d924212232c5396511a215111530fe1dc3a94226444c8d90506e122ae9532de4a446ca10e221446d2111b404c316a0670ee444479b21d46287f2ca4e4a2847a0249c54c4056524a4c4939353c4284c3334a5))
(br 105
(k 7 20 0x9aa9a94aee4bc4e86f18a11c13a362248d89d2524bd352b254c4895d1766c84a4a53c42364ca2a14e4984ca7e2424e44c92914e274978a52c4236618d913a2246593525c0c528c3c8cb444565350a34042564d50125453c1dd112c49784e8c348449858c99a42242b39762d49f04aa6a4ac568cd1264c49084e9320ee5888f4145c832c71122162528b1a424c4e5)
(br 101
(k 9 28 0x57c328f122222229c4e92726230c13d58d112b29a9451351671cc7889eaae30ca288f44c30cae9594a44ec27494a6a828414a118230d4909d0c3284a9a9e156111294d919495094a42569770f11c32d6b393d21c9996f0275672524fc8758c21c4732230c4cc971565b44fd31444a28b5a022ce15665ca99234fd1321c6298b2fa174b795314a4cca68c31762aca29310fe36480a9212e2b89a91314226a7895f27622aa48c129a9381fc939012623644894d0ba2ac4a46287f0ce244c126a9f85728a295591150c29e2888888489e21b4a985f2da2489d24611c2e9132c422493a0a10128441529101274224b108929454ca894925215cac8ab2ba30c59cb117657c3f9334442249a92d14a56a424f8949921052ac2acd91e240426a8994f28a524a9931131404a50509314144a88d1765bcb292d2ee56c9c9452a65249fa521054a4ad082a9e2349f92115a2ac459533242b41c85d0961bc404a52a636419cc911c0fa3284914223c4894e2c4a90c913e1b24e8a724e09d2de2ecad87f1164a4c90e6908288a14e4365451132a4484911054c454c4a4c9304e5)
(br 98
(k 7 29 0x6c850a2a1944e4509392de88a9e4ed2b28a5642944708892ac086caa22721d49112949c1cc7904aa224a493a02618891e23045c86712920a5487b12608a648a29ca09527e5bc93a565443c8c92b21ec51891156588ac9050664584a8a522224ca7)
(br 97
(k 9 26 0x4548082650108758cbc90522a2b43898919a3d545056ace9482656314e2ec9da2236e4785693a1574442e89116733e4bcaf9971ea454bc87d13a4a43b15a4b51b06153d15a5cca289155c9693b2f2524ac94f252222b3aa61272724a4d91112a6a78752361f4968733220fa4ea7e111264a99012b2aa8988988fa5f45a5292765144444d5576142892d0a2a5e3348a93b2224d50113511155c9909da2216725d295bc3658704b9625bc2e94522a2ee454d94fc15c948ae9452ae3985d2be55498b5620a21c4a5012225bd490989b21c44e901197444a49870fe518a684eb0a9385bc4309d444af880837a224a45bd3f1cc2addb10129c5158710128c93a729589ea7e49c8a8a713b404ab93110158c669491463d47310a2222922c4be8752845d0a72442f23985329233480ab222216d4a4a12de5549584d49d4547a8c28a683ba224bcb1101274208949ea2ce489569c84a48d915284239533422268895911a1fc7915a08d4a43a86f37a1742c91b03a8e63c98211520229c469050ba25a9a8a50751e4a10fe334534c1645210588690511291f48744496858ab21e4a483f9322229a9271822ae5649aa025a83991509a5bca88265112745a8910489b24aca115a1fc51482a4e22a2526c982222898948ab13a908222908871dc4a52728a5bc4e976256274c988d1425c4b282652714a514a4a5210e5d8aca5e53488a024f8c902c4950e2828512a25249089f2a62444293916a26a2566489714e2149d03ba0a594979492624a42ed3514e478ad129105544569320711228295d26a25c938a312a494908b7a721cc1dca516a4c47d04a99b2de55ca689f12e48498891414a99824b4e5)
(k 8 27 0xc92b2414448156bd84898914a2845c94f0922b567364404c90f50d9294988f546ca283ea2a53cac9050ad404950a51bc21cb913a14264aae9a84790159414a324ac9052524c4459523352710120abb8528cd25c254931622221429c94929a414108332b24045c85599207d324870469922284a92e1592a61929e93929a124489160cc5c882a4e4a47a8872624b4b108b24c5652f1392a52111b13d12e4b44886511a414989565bc938b925219c2ac829526089e849c894144851120244c428a513a0ba588285352544a47d27c414a295310549c6c8ad12a25c528a9027a264cca28972e4a49310e64a454cc11261454149f3942364c4788f52462e49488f2b24f4ae9153643250509e1d4888c10c9484a7))))))
(br 102
(k 0 0 0x0)
(br 83
(br 97
(k 9 29 0x959112b24049389483b8cf8265450ca63d8525a454d30d34a455a02274659110a2939142ab88515613a9396f252252829151624452b1312ea4045890525230688894b7658c4456746c3059120a23688893a162c434a5663c4397925269c354204c131e5e44288f34c4ad732b258c4d539196ae86092726a1824e9112c64f92a2220e693b5225237a252959312de1fc4b89f364a89390b1a368889d962132ac92d1aa3253d135146544254c11352526c9591922e4f51012222e460877216594978833262c45249e8808d9272958871629388a9ea20a2c49e9772522de9783fad659cad9352ba8d8a49752b2b196606c92ab192725a4e4979670a1404a2827d4d244ac85ad0108a42cb48612724c4949112e61244094a21c364f513a2e4649762364c40959a65bc6092a58c5292f236a29472a2808cb1722ec6495a25e25246c6448d19627c4b87d3621d449d0508d5bc9594224446ca52624e42765087f2ae2ae6089488f34c4ba2211a23caf9552a21d4528d32fa2048d9ea0a158cb692f26296894ab22224a4ad0bb14625256894a56305011292c66f4488cb08134c5588f272588489152361f4d399213e1f4d391b2921274ed6f29a4e4b904b8c9304ac84b99627cb34845ccb38f51051b23e93d28e5f4b292d0b3b362363ea5224e858ad056ca395d2ca8d93b20a4bca4a52c285188da5a588588bb324182828cd962128949055442c64ed2926a4c47a87d172908828bea8a276a896310224e9692514d3d490ade4e4e5)
(k 9 29 0x10509a8a92928d91520a6a937094ac629a1327a8b39721329790546c5656517712cc12764e49189f0d929428c46cf50f522a6c8a93243d45451b5bc4ecb50a53142ac4ac8298a256648ac8874f44d4a48b95944c4650d927c4ed390c93d42e4b512b1aa4dc2e5491e24a4c10c509f1626c8d52944ec9b94926a4f49c8b5485270554891a485882a9246ca89394849e92f151514c912a08749d8512720a4f49f139216204a10893c4354a902349794a6a49e88b1e2544508a31050ce4fa6a2cc224b91926c9110d9077152b99cd0162e4d485c96627c88905082485310d91924c49c9113d44bc4695a0b94148a93d1663249194725a4a4979451734c4b28d53042a4414a531424e408c91a954450846a423d49893915a72976055a6a27a598b1252534a384494a26a4a820252a423542749f18a27a588c918285843a0a9389086492227a44496893a02528939aa5d859a6217627a55d212b414a9393b28a595330ad2a42442952106521ce532c35420a5d911294508e51622165a87d1114ac514c513213e60895811649a5682852a621bc1165dc4d52914a4549c9a726e1bcb39334ed212c60932048a86f5644ac729621260408169597b27256c209634845891a14a2768287305d62cc4840a360ba28d7722a444b196508b1a42248d19422cb78da26a2424d48296733623c4294728a408e51211ca1ccb3a760459124984a1e437858959294b1882ade1ca368aa8d2234ad13b2646a9721b24e47709f1110b9574aa9572be6245d85da6a9088888b0ea4c49c93528cac92f09313e8589092a242728d922a13e4c8d53d4d3))
(br 105
(k 7 26 0x12e1fc949391aa5185722220c4795330c4489d0d21cc0be4b84a8a992e6183309e224bb13f202628cb0972c45685089d25a24c999211761946a8b11e25285186a882a8a528ce2d42229d868a629b859c9f90530c588b514aa7815a2a659c3e8912725a84e92e9b9351212ed1112a2ce6c8688a5222618d53d413b28c569862ec2ec4b949196314b7a2219cb38b126a2d515)
(br 93
(br 147
(k 7 16 0x4846093925231454861a023549989ea0a909351b23549e88d089414b29390628c10e5290651a226a6a8b140599098a16484f50c529424282a7a36454a6227a5248d0c12b28993908b404404a51621014d4d51014b45656b05f1aa2cc9c9771622049d2444c4ac858a524cc548a4a024146aada2264148088b2aa2749e8c116248515)
(k 9 34 0x9b8b18a2888935242554b49512722c4d14dca99b70672a2cb96b32642cb90a64bc3b9152da04f12e54daf2164d40d2b18932e22e5051523649c92d13a6895d2d640488922166b69150828b18b91521a4a28872443b8d52d62544e9a219c948ca105345a916329497a626140d15dd314f428a5443458525a674b68245315d4345112aa14557c24511225370a52d24c4a28d54f48581535753127a0489a29a9853122949ea421a28892d2da9b97522a5359718a4e44846892328a294f139e898728488a51aaafae60d117298a9e0a4972ac92f2724f49a9553665fca795369c26e1a2ac9152aa5450529e2c48086a85c8d14d4588a49451153650512129494889a16b18dbb564f444c5349495351454dcf27a4859302e55917c9759c19c11158cd14dc4856726a26646860b0e5149c8859b24a44b8a51aa21cf51671350ce8993926652414a3384f5495b47aa8a226226a7b9e0afa26cca62101294829136bc8a85189090e23c8882ca9269c52997156488688870b3a5e4949490b222a48b3a4212119c789294d4b91150888d14c5771722ea9a96b2e61eaaf8439ca2c63d4b687a9cab38a786aa6a52b0e2263d55302f8d11aa404aa93922a2cd6719614c3b9c730a10ecb96b2da4f430459d7544c1aaa99330be21c859392924449a8a5252989871ea4baf62ee4448a94f30e6182e48892925a295590914f42e54527220a0ce1ca8996d08e66cc7b164f5672d61a2d392313d1cc25cf530e57c1a23c5132222a2908c9aaa1ea2026aa8a2b2b68908d1524524a54dc19d2a2ac8a527a20a2da88a26242329290e53d53729a42ca9ac61494a54f11313d5647a96b30d6f))
(br 101
(k 7 25 0x1114c57732e2b225c508e51562a44597718230c4dcc513569d1330e1662c5670b11564d4891591e23645496d1624a44195a116a782b4974ec9989f8b792e19ca50ae1e2364ab02d632ba5f4a294f2421b246889244195291592c42d8588a11b28a8438b1404364c520a142728244b3162274a50e522c4843f8ab2a4244588558d12a45294f20231478a26252274788d11ca44c589051525682388d3042528590527620a898a530d27)
(br 153
(k 0 0 0x0)
(br 69
(k 0 0 0x0)
(br 97
(k 9 24 0x479460fe146ae9392566c92109d28a688a11822e428c5ca2a354b783b862aee3983f81ea76279530653044ead61d43b8ab0fa4acb995312b76c2751502e1823987f15913c5bcbe9591425151308893a3046888114a2843b8b69b25dc85805c7d1cc48b2607d156564d928c61d2d1293549716710b2521b25757728a9f91509e2e4969871aa62c60c60d8722aa78270c511c0dd5f2a65bd632020ad1b24e885837a0a2544e89fa8a20a6a8813042624e8b6182276514a4ade25c6a8873449c8949551aa60ca496514a174ac9754043644a4c1272252305011a23545646ca0a1b2438aa13f2c64a94529e21d2d05c9351cc3f8c18858729488587f2042b45b0c1284454d50d9294790a51212021e5291aa25c8a9391632642b4329725a8af94f1724051303f8398d2609a105615ac98b187e5f49a82b9723149c89da022142acd912e44c1aa4049d0732e4b18b6278908952ca2942e505135344899250ea314524d92725f4e50b79b256421660a524e428a594aa87f4d50112948415cd509d8774044797727e2ac9e94d20a42c3f9a22b23548a87d0a5364629720d11b24a45c8f22ac1acc10fe2566a92d18a2386284d49d4045c90e077364928b925a1d49728d27)
(k 8 27 0x13a1624d49d90507a21c4287f3446c8a518a1770b95143a9212024c44a87f11e518792de214a98ab1aa1726883b8b92743445c96a0ea1dcc11e209e9223f89d28a14c9c8d90fa0fa26a3c48292248cd113d3145686a94a1625ca6e1451452645c9821f4568bd85b1b24043f953156132518530562c4d10d12d4438ac9aa4ba7e09a9a22c42c4c108d444344899215f43fa7e2945148711e2ac949531aa7a8809311562545696f2b21a25a833a42414be9290d13c421c5a9aa0fe5885a86a8fe508a290518a58c68a0a3c4b59012762749589509e5ec4c93d0d128c911055f46b51510b4a4589b2068a0a4086c8721745b0751aa20a6c89d1621749492e272378909ea0810519674dc455a928aac8f52444e8a11e21bcb29291aa608519490ce2643292b1053146889d09d4d4468d52e41e2164c50d9122808b12622843c8a49052e4908e529527)))))))))))
(br 147
(br 91
(br 130
(k 8 29 0xfe27ca597b2c685a8223caf96928e5bc5656128a48c8d9a21425c93b15e1728a857ca0a56344c10689574c4ac9452ca4ec6598524a4d5330b7a164cc4d96114e4545791b5744ad3918a1822bc629b62620db53c9e95e1769a8b918a28458a521293943948119a28c578c13365a4548450a12c4ac8d12566480c13353355cb492513318227cbb89b5544dd593325ac9a94d1572e429ab797934e5045696b24a4d4ac84f9764c4af29613e32c196a6957172284c096b2c461afa5cc9d8a094b17d55498a1631e19ab785d95e454ab14d2765bc9b93915e57d610cb4a521)
(br 133
(k 9 26 0xe503f9ca1ca4591e157182394b58fe28c4b86727659829628cb313616c5d88b5fca28ab25430c22ce51663045186729c1f444ccb18226a66887172548948b1262304809571496144f59f27668ca096b08f19a9aa6e12a2822ae9b8fe61ccea6a57432c9694d1763053114119626c5db16bf84792d30a224a48a12ac4dc5aa7a26a23c9d949404535210548fe3344c9130ce26cf1172688688898fa2e4438a118632c2e4975ec192459130394b3192304669211123f8478b62ed7f2f6378658c92261d86189b132274548a49ea136948a50b63c47707f23c668a5276274b317231421ccb1120cd1623258f1ca3045c9a20a38febf88368c2d8970765ec4d86f17619c3b8be59c19abd8bb0a632c3c8b10d626c4b8a32fe17c478344215211bc25ce516a5ec14c7f1960fe2f89e04d89a2e44283a9eaa48cb1a23341465087f1722c4ac8cb2d69084b91e59ade1464842c4b09a21867884e9ca14620c7a96a226294a906b14644c9712914b52428c552264845888d3042a43587f1623443383b18212e298689ea3482b99f0ea2946185b16a4d8224971ea344b909d8d24b49a80ecbf9822b29699f28a275a50c152c51860860ace9e9130a48b9344a099f3d43947a8da1ea429bf0f525c5291604692a6884da422741ea6896225ca584d8d1142234c1146142484584d130cbb1491622e44291314a274789011466293e26e4d4504f535e2745285889930c504c5156324a28548c90fe2e44f86092a5943c8b10ce12a7a8a55bc2ae9b90e4f44c4cd4ac28c514a48a12c24a4c10f52744793509d1dc8988716a067284c30a93c428cb90958ee2e4cd10121416aa498a13e2b2404a91e2254668b132c1925484f92a5d85d8a08b5a6e26a2a4a69e23b8b094261c284c117527a988988cca7a428284bb1526587891e26a7a8baade2e4d113d2925145297d2de274588b92c22922a4588c91963d5293954f)
(br 138
(k 8 35 0x1595ecc361c4499110e11a5ca922b52115249498860a9e2b2be8bb28a554b58f52ae5941e294823529624be9452625644e99657c918cd2024f404a966a49812ca4ec5798213a589451214a44846694524a4c4bd89f22629cae89d15a2c4a9022469484f1059c8d14e5749897517654a02a08608f5172334990993145bc26c668a4946598a093a63c524a0a021ea2e4bf8cb11eae8bb15e53c918304628771122ec478af525291412425745589d16254992182264948c91ea2e5471291625943a8890be2ac0fe579e22043795f13205854922422521162a097d1661d45052331e4ec25c4d9e227426d65185296504b2a52608b79292be629b627628a8089d2fa27cb0931242958578cd1961f4b089b26223c505210c92e446c3f986254284a28b927c2e52916109d0a958426cc9404988cd172a784ec9d16a46c3b8a32ce2bc4488b152254f10a919a2641a52936d35)
(k 9 34 0x1734a4af1735244f557157554958a09291294043589593a12b0cd344548c150452861a523956f06486f0fe7288f14a2bc5a889202334324b496111e5045492d2ee5ac7295d344bb0f10af4a53546c4d55901949514a2756f4ec554525294cc52c7a9992ba32c9c9452da554ab93316f4ec55d591b62dea0b3e0a515d46d6f2661fc658ac9352626fca69452aa53c7295e36d230af4855531a60c428a12de4aca48812764dca7965282149256808af1961fcbe94f2724ec9a9593345049913b26e524728db2ba4aca79652942425793a52ca293d1463d45c94d57c102a793d25a3c4a59852624e42a45d85d89d0f525a46cd15044048f0559a22bc648ca09d60c4f0d62e5353562ae2c255d3d1e25f5210c91393449894b2422e4aab1e15f242a09622422c54d03f92d2c4db44c11e9a8b510a22c274a509b1ea1a44295f28a4c45d94b33e48c4593546c548db10e2e4a7036e9aa825d8b12723c427854a0215225613a3954f28a2c45d8a4abe1cad185152d3044ac7f5045297d29a296525291e21a29aa3611b4f4968a5a525649c9310d14049d8809962369191e36d4709aa822bc908f117229cab8ac9134dc3454525a1a2a78a09212622b4a78f525a10a4c88914ebc8809625bca58b0a7653419626a68a025f4608b91e2534ab95930a2c47aa8e4a44a45aa923946d92b5fc4dc0af14a30c50a0260cbea26264789632964dd350b509e92d15259ca5a269b9451e223cd1276282a689da52186b7933129524538e51b610148456529304958b927c4d4909372ce394959492fe5bc52489992292539312764cd250c30609ca4ac8984a4e5324c19331414054f2fe236af8a095e15e395252762be918619e236cac9390de27cc5))))
(br 87
(br 130
(k 9 31 0x14516650ca793d0ea585151864cc9189d059c28aa194f2c291981304509b6504304b32ba29d290c93149289e8669529a8bb0b3141030d592cc8f18a488a907f0ee61a7e0bc548aeafa684219650e662cbc98314e604a2a724cc5d84e8a22f2534b289a961166a094209a94248d4f25e4e49993b28a564a18a18e29481664fa52609b20db30531057176274538c51924c4b91620ab0c9132294288915144e9b25945493326a2ec364b90324bb44c4c88f2842e4b10b295959c3e8a52725149f87f26a5746c89d14328a5d8ac9721622886d8e26044f4b3342614c8a5227a4cc6d9611224fc58a6229ca09ca0b936430cc52ae53c5894d266304a29414ac15d4545f55927e4bca68454bb27258491b1e4ec568bb852912324979bd0a74e4a08156448ad1961bcc135e4fc4393b14e3243dab22c22c265895285290cb23c304b98b11922acc316133543166266162658ab0bb08a95665b0a1b64d84d99a196478c5ae62cc504c32c2aa84e8b0956988234b988f0fa55c4386691625e648a91665d9352726044e8b12764fc929722662e52b4840c130cb30d22244595d09a8b7ac25992f28a604a088930658c53a52166958b91622ed1b)
(br 138
(k 9 33 0x99404c897519a2544f8910c95045093137e5847891b0991929484a44a9823a88f0cb1292c64ecc336455843112ac89d1424043048d078ab2c886c95944c264b918a4f46683f9929f81fd6f2c465c8b1bb32e514ab9432261ec199d32be19a2c4af92904eb786f10e264a90a096646ca19611724a4a7015c991225848095f5f4c1324b191319a32c438b531257cb08b912227c651e246c6289d2ccb58324609669186912912a4689f9562c56704f4f11b23a86191a2ac66c3f932312219ab27613eb38a7129324324b90324a72cca308d1122b26c8ab2542266491614e5484a87f335350418a7a024f830eb198110a23c43a52284808a28c94d45055d0c3584515231593c4668b9101274629660ea4586495250c58b0627a2ad331350873244a9252aa50c5c9311414a432480ab23042ad3d0821823a8cd0c930c58976196112558a72762ecaf8b52d2564608cd16b2aa3d44789b143282ac8c10ab2465d9622e4a4827ea19862c619b27c9d8b12c212d590975ac585233122b4618772ba659351722cd2905c8752cc2ac8b1492b29489e8e61764482ecab1dc4e9929084ed4912a584a183e8305413c432d290da588589311d459c9489114125278a46352a288705584f276164368952ce18278831224489312ba29c3f91a2521d4484f12b42c40fa225293049e8ad2d43c49493a282182584c287f0ba214ae83110e29ca089d0f21b4388a91629486091a48c304ad5943c498a6a079564549662de4d427ac48c095726a57c9e8872ac459252caa093b09b26aa28f515d5242264f4a188b504ad0f515a595293242ca59ca1a5225caa9692be1c4488f10c489f3044ba822cc25cb513d48c538ad26a2749907f162154b28972762242ccc912a6d49a8ad334db0c109914f2544f8c130c6d8b12664852b)
(k 9 29 0x1291964f93f13a14aa1955075304ab8529525d9432aa274568852de196948750aa30cc91593352128a505012ca2aa6c94f02a450a52304ba852992514aaa025946c9411725344bd355244c8a493112926a1fc56a42334278b110122c46c671362425a92308d27c788a90aca02608cb2664fc9505d14a6289a92f13a55cac9551520fe14a3a9922d45d8cd0c93040aea78aaa62050a5214e3d4c92624d52f05e63c4047f12f294324c5356a48a794d2ba31e624a68b55244e86098a0fe988c2a6a504304f14f4155404c929a4d4988a91e22e57502350115ccd14107510e1bd2f0ae5dc29a648a4a524695d12a274bb46cb30a096727e59a4a39417629e56535162264278b098626a4a8b39395bc2856936412f394d92c25a45c8a94fc26a9ea621764589f09fb224d4989612363045089d1395944689f1725994d1551611235bc52935192a6a422de534909e20619662542ad6527a6c8f110a22c4f8b10f1485410294bb1922ac32cb30ab65d350ab2821969a91b4fc4c88da5e14a2cc6596f3645149516a2724c4b58952ba5f48d94133448cc105146c92a2cc5092127a23d350a15947891b162324b79868084e8b928a494b489514a2a43c4b3302304809412ba62a2609e99221cb30c91864e45594928655caf94f4045a89e982294448c517213f4f54d1412c42193b26627d2b141182156ac8b515a2942c8b319a0735344b89d4e4564990b15940fcc928a4d4db)))
(br 130
(k 7 21 0x9e92b2521844a89489d2ec459752362c409529a619b2a089d9820c34ad3111b11b4a4448b92b250c9c931394454608c926e2c2948ab0a1534aa93348430c72861937484a18285215bcbf89ca560ee54aae0a139427261a82b28364c32522b44088b1522427290a2726a8494d931427c3649d09094a72931121304588a932c484b29411aa14a628ad13627cdb)
(br 133
(k 9 26 0x6727c948d51469a83544792a27cbb04f986cf8b517213e628c90bb30452c9996311e3d4548ab1aa28c508c11921825d8fe0bb2a55d0bb57c3248b13152c4a8188f211c4b80c4bfae6ab8649464ec5cc60aca28443a922be929371012be3d585048992142618f510e9e87a9352826149b92930e5648092d10a30e3b8a91744a4b504784f1862a47aa9221c4b97b2d6658af8618a912e3c86a9462ac2a4870a31dc32d5d33eb085d89e9823d49d8b513a4f81aa4045a8974f419c7a8f2282ba8851960bad594b0a12ec5d43d4c127c3057f524c389d0a522d672cc588a483253d284ac8ad0811e23b84794a2c44a8a909d27c2ea619821425c8b50c10c14f4b307925230e5a8c91293042b8948a5274438a912e658504f12524284c4a108b2c2a48a09e24ec9488514a2e57f4842042422423983b32c4594b19b242504672761bc3b894889182979922524f8599520c31dc991372929688508119250890861a52588909721923d5550c909098613d48445956488619325fc5089b10e4dc588b910a4b44fa4a7284f86089730c166608d52d2324278a914622c4dcb90b33149987357d2b)
(k 9 31 0x4d46185bc619ca9e89795d4a4db8a391625ec28949e21351291e26593b0b12d41669a9763045546587732442a4216f30ca19451124dcaa8b525a2146c89918a2c495048a42304a91aa594a39414040bb0cb274548c912e28c5a8c11731bcaba42215011aa314998f51b2594a294d085394a0ace4d49c95526e574a29414049d8991622d4518d51822a4428c517259459cd929a3d4a38e557c3949ea4a1921025282956f2961dc3947f0c34bc29a5952f26e514d7963296342968c4afe5f41429793d1ea584b1a5223c4bd4112f2f29a966186a3a362364585056f4941ac30c90a5e22c205411355349d852ab2202b793d28eaf84d4a686ca8228c4286946c5495f0e5264ac8f51aa3c4354c116a4a86193e63c4eccb5244a41760a52ec4e95532d211214bc4aa02236548f51361665c8d5182315230254162af966a08b51725342a49ea6a8d89f26663c9da5636c2446c94b11226c3d8a94d4bf8ad1355749f17225cb388b16a314608c915f09f4d4558751863244d47f2ec3d4a309f67cb789d8c910e65c37832ac207927c772ce2e452cf501bd5916a5d48d98f26a2e88728a9e84c8c907f21c489465989a8549322acb386c93e2d4628549964a8b112915648c4a4811866bc4a45c8c116a2a459ade0d2186659921761ea94b1e1e232430c9d16a48cb08b92fa2ed5f0aba7a504a58b0a629a84f8c308b1413c49499658a421923046a8cb0649663043e9761a439832972176448b10b11961666485d90e908a28cb1b21a439ade1aa4d8c78c1196254c28b916a5945d92328e7a8be0a5966484c316a2e46289d9aa166558b128e9586582c4649961ec3244e9ea214558771fc354970ce28c378990c907f2ae1bca492b2449d8ad13228c7a87aa52b789d864a424a49a931146cf82d47f1461544e8670ee264b307a9922155f0871524acc536d15)))))
(br 91
(br 79
(k 8 24 0x1a64449c85f09e25ca28429461623e8db2464844ed630b132c82899152404688c115104d8528ce2b2a7a629987f1464f4928c513122269853d3152c42c4f12e5d8196a589928aa88db1361469e8c112d31480a2611113b3c45986b13658c3f93920a404a51ca31491933152484688c1176b78888348458694a49592508b2c54b05f31442c629211621626881e0721189b060a62898608689463156309d94921a2ca889822c4971425c8908b19a25244b9872464e4b78a52621622a25da22264548b90db4a4f5)
(br 167
(k 9 36 0x2e44a8a10a618c1bc9b0ce90e26d571ca958a908648c3b84290b12655cb333e36ca989591614b0d12a22c5334449e96326a3f859a5232c96852c7f07f20a999294c45248d93519622c968a09231fd450d34ec2721628699a4f45092d2764c4948c79a654c5753513b394548a997221a6d8cb2941fc9e93514b42cb79412724b4325291ca58c6d9533d42ae8d84f51b25a5649a868a224cc4d90163c8687aaa60b221a918c7a364e4cd2de5d811b4049a9052762cd2b18a6684997226c314998de2967a8bb03f9761ea8d92917217c959772de19699b9633846ccd8bb2b24ecc18a8a962ca9193543446d5d27a51cb195321636d130d112a4e4968cb2c64cc8084c4d1444a292321a1e4828b308694115224c698fe2cccd2264ec4389b1b62e48f04cc8b19401cbb2522364681dd8f2c40ca86b061769a899aa6088aa64cc919292ec391512cc256868595332de52c9a96312b48d1109610d4c4aba164b43449aa264a451d1b12b08699a889132364b45096f10a3d4948631ca2525994a1314cd531fc22c2c49992325207644ca32c646c5283b98a32c7f2a61f87a8aca1a698919112266db0e23611a28d2929a55c998b11e2222688aba7244c9e9411495149a8868fe48c434bb16526a9685d901162504948a920a4d53110d08b4ac899453961fc549231821dc728b332422ccb0b9226a98a49a61460e5192858b11963449e92d52d3b10d10121a4c8c910a1e4468690a65a44a9390ce0a6459570990ed114ac14c7f1764f428e5951b1522c4ac9390fee595b10d57417caba1610b63d3110b54c22d232c621a28cb313132c9d88d9a61a2899353344c469888898a665196f2966d846d111354c44e8cb0c94a442cd3152504b18db2464b4899533d44f)
(br 71
(k 9 28 0x14714e0972c4528cb24a5144d89d4cc9695b12634c325291334f42426694525280888a4626682845854c698d1126a593313c4d85b42c29624ccd28a4b4949232163167a8fe1534444e9252523945490d25a42c2a2b19ea34ca29760b1aa225ca39652464b4bb21a72c6d90b44c22c9496646c19a32976334b29252222742c4f526c2188d2be56c4383904583ea58a700734c34ca50d32e4236668cb13a34c5b09b1ea2f807d1121a2c4a99054ec2e469a1605db3e54d8b0f552c67cab16616c46d5b3266cc6d88d93661c658888335334848090b0f54a49685da6236c65aee2363246590121c3453b1210b93d4688cd2026989e2b21ea9898b13246c3d52d152224929290b12e45289d0cd404434ada762968592e17640451d0d19636c85a260d146cb28e520a434969252424049489721664c9982f8bb23644cccb3e29c659871a656c528fec78394908b12e40b146cd13d48285d99232c5487a9b6172a28698db17246ca5044a36534ad9652822a43c94b0fe34c9192533468d6311b2cd6f)
(k 9 32 0xa8a424d49196728e5d8c50a3090aae2a6a882cc548f111a624589a221a60869242a592310d3147f28ebf8a89011624b93d16318f1630851261dc5f57c8085d8de2b4598c515f4ac43895a962be89a22262558950ce34c504829264052115236c598a996315144d7f29a262c584990e4d4628afa5656cb783fa46ab9251632a65249a8af8c14ac5d8aca025dc2ed135941111fc9c90d152988b18afa269092324a0fe8283f98a5bccb05052b434b38771162a45994b10e32c9a9312265dd0b33432c435330d14c455d0125a42ca49255140af9462f89d594468b31621a4c385b0ce4a4a595712e54c5088b21621c899721724844e8a7252434988872962c46990b2269d89d9211724d89a92b0aca02669051322c4948404628b31a66689b1128889ca623941624044c8b33344e8e51dc4c4a10772a434d3b0458de5c8519b612e6594a0a6935282444b28c93523e949088a26534a08ad26a2245493129222ccd256af8899675141bc6293116225c4597214e5bcb3ac626c9688746c1512ed2124a46cb38e52a64ac534919252622a4345471ca588db0a329cb2844c549652465daae4ec17cd32b613d246889652b651c9d92b1a63945492d24ab782ed211ca2a46d931256594929235fc5bd290a722c0d34ac7f42c17642c659251722a458ade4a46988b1b644c9708733e54cb185725a4945491b2ba5949a91352cf5))))
(br 134
(k 9 27 0x5b4669554844491b25a2e4929431525245254513953d332265646183b8a93c4599311212362e49c949044c8917b53c3b2e654cbf87510e244ac95d2628994f1865dc9292125a3045251b2663b8ab8a519a59866890992479760a93c4b488da9219230c8993b2b2b9834ca0aae30d391392e46098a1e22b2334b11522cc6d8c125c2c40cac299253ab609c98659cab93f56cb28470ae21c498d31725bc598282244ba93356c8d95d186494b29772425d949324a293b0ae99253cdb024a64a4248c8da665391a1e2324a29594d44c8588c31122a40895bc9592d16a9d8a91825397b12b2b2224338934fc5c86198a0fe43839461962162438a113e36c339a61a6988988469725d8b88575674cca099733e4c430e589a6a7a5203b976bb8a28ac99a3042b94111b1652aa5d9452424ecc90d22644e4b126aab86491e5fc3146688e14a4b85994e09726a594439452ecaf9492aa68c9d8b313e1fcc384b8b35bcc308d089af65249a94510e0dc30d1b2523b96510a5549983246f18a2443f89b11e2344a9550360fc1988d9862644289308ec793b04e27d4f0b10c32be648c519a4c49493529e9585283b9862e6a2889ade28ac28c513e14a0fa6496530a176629350d21d44c8ca11c418a71212824d523266176948a283ba9a8d8b527e4ad6705299a242326899452ee5244984999a23c65d8703f13cc90cd2524b93925a25a4a41dcc928a99866966272988a736d01)
(k 9 28 0xb11573c49897526a29c618a910e59c948619291e25d8b51292cc4a49d13b1564ccab8cd30430c4ad3118a6cca78cd12114e549231920951a6989652ce5449989916a32461a6a27a4a45a857266162909232ca5445c8c91267a8618919321d47a8b916a53c5d89d26a1326c88508d334628a992b2ce1b29e8910c34d45a9212523144c94a12651480977099152294aa8a120230cd919a1ea9a9410c88c10fe5c494a7a5dccba9e484c92cd1b1ca2624f9251511870a09312a2304176a89caa29a313a56d7b18765c558b936429e6486490e1d4558c125a254c503b98659c3d8c52825889fa7a0649b210c968750fe5344989d11a294b30c91b25d93d2a6b78f10c51868089a8b327c1dc282b39314049a878a7a1565a8b311e2743f8c936c4fd1b0274a29ca9c852a5a1925495d0c92c44a9310e61924c4588ab2b69f91b0628a12cc6c8a92e42c46498213d2acdb0db192a086685a9594f43288512a21ca29311722946c8c5176788304a68acae263c599b619a5489cafa3245149d30625ab78d90c946c438b518a30c5da02aba262da47986729792d25045489f182898a72ee46c08f364e52c45c93329e2469893b19a314a4921058a42699290d3053a423346293d246b7a561a69285c8b397711365c929733649594f0a7a36a48a8ad228a60860a824c428ab393b4a4275212cd05))))))))),
(br 103
(br 107
(br 108
(k 8 27 0x15e2e4418c34fca394b29e3dca49571762868d88da261764948120e42c4fd150ab13d14a2e4c184f84f8ba32d3719a2ba2452513746caf1251723348995910624c4f8c90f24084d426ab0a7e29e8d97230226a579921563684d4c94f44e89513733458c8da4a236c885788aa7eb8941196458a484aa8232450d114bc04691644cab2e4a99250cd5649c89525e1b48394127a1dc15615c9103395632c9ba822c688855891574282a28ca2e4574978419964094a5d8428bb226254658cd0e6274978a72824fc8d8c952c27c46cbb2b24442ecab0b21e4368710e629c5c9868b8ab8ce4954129659caf94727e6444948f14e1c4225111261cca79610468711229a97211b2ecc092a1729c95108d9724e851d3527c4fc970cd45464a060a1a7e4f953192274a4973027a6e9294117630c858a4a3641d29)
(br 100
(k 8 23 0x2241443489f834a425149c9122421eca291524a24d491210f65c89492f2f612f4fd6f1c42e43e88927a9a8485432a64bcf70652949f14e0932c64f92255c45c2ae5442151530232c53a6e908aba7e2dc419161154d45453f40c2061cc3e91626cb28ad25e1c440d1712244d1b2dc5c94526a4e43f8f715e1ec4f8a4aa22068d90711742c27c8ba2a4bc26a40a5225277877a122362b44782a8b7a2e5784291624c978b714e0ca55c458612942924589308613e4197212629e979de1434d48a88aa72818578a9aae52cb896929a1dc8596325e84a4213e26c248a71032bc3b8a511e488818911de205132745248894d28e5144fca3a6a4e4a8892aa644c8382ac578b715a909472de16489845a969b8f7036a422e6558ad16e26d1b2ca42c9784bcab22e2b4810f7424cd)
(k 9 40 0x23604e95e32ca58b73024445385688b2ec468b5a4a44d370ee2921767b95d2ca52c368790ad2dcab8712de4fc538c31112bd2f15742c8da121765284bc8da4227c9511326e2424bd4310630c3988f45c1125da6a2722bd03097832d372164bc8888529e908a716e8492527e4d44f90312a3145290226a2064d492976988899093542948b8c514e514558b726a234484ef24a2bc9899a14a057a6e888a714a2ca3092509313a4889f9024592f08914a0d4228672be15c8593126ab09292eccb98527e4bc2689ca0e154628ab8ba1c43d883893334214650f210a488bb94e53c5b8ad13914a18f1a449891524b893516e4e8a48b614a1566692f4442a63c88a8851a44191711b58c538b7122578c34841a412e4e9311295cc889260ba48448890890a6e4fd1112128644c2423896d4fc9314317f455350932b460cb19ee578a393541c9f13f09d050c9d4d4b79132d62b4be859455312ce334208988c656c58d171121125d83da3615b45cab8692be59ca4a4226a9296506aa2a1612746293e2ecb29252222249095b0c69c85d9212050309b94948450ca7a625bc25ccd1861492ed172e622e48427d032229c9531312de8989caca4242e65d96512155d2f0ad13127490a7e0459264ea5222a50c524bba425ccf73bcb9)))
(br 132
(br 119
(k 9 35 0x1632ae214ae9712be14926cb2aae9999735257c2b5632d2574c08545532ca52477494b086895f554438abaf62aea684ccb8aae624af8a8aca9c8a995126e21d3d16f5cc2ae999832b221cc4ab614d4cd4f0aba422aea0ad65141022b292aca5849e96b4a42a2998a095f2d690953252a58565635dc484a58af8931a42b87b44453ca68b7a224a5311491665ac56c9ea2253441899aa6594949734fc15355cb289f1332242044da92928469224c4cb93d2c2344a097710e53c88a8e30c13d24498a4a2625d94f0524bb1922b49ea4a409392b629e55cd0aca24a4289289125c4a4b29a6139595410a9a9255ca78f71a62b5511a20a91725d8931929085c93128227ca39291a23249e98b19316e5d8aea9653c9ba220c92a2a99a129a504ad94f2624e424cb93352f13f068a665d97710e2664b8b2a7a58ca59612621764889c99a1514cd251390a9494989412a653d811331563349889312e3980854ccb7172614b198f156574ad96f2eca993f0e65dc2b94b22216eb3ae6222698c744c20c2e6345712aa32423d631669985496e61c4a59f15a25e2e4cd08b2ae2d8ab1b34fc8985484993e0e64e93f2ae4b8b18488e6bb854c49a8e16639827a6e26618c2997b2fe64cb996b32e54c339870dc54459497a8e2ad1318716351d7712f67c12c528ab2ee58c228cd2dc2269996b25cbb054aa64384798612e1132a4691d229c44c571062341a4ad19a21c294408e61ec2b4b91863262dc5d85d9524dc989a263890812d474a49e89e8ad5144a4c3262172598488ee14a668c734d1f)
(br 104
(br 84
(k 9 33 0x12f1472628f9575c41096f046a46a2834a8a9196313625c45aa62a647c4399228a5d46f149674ca851497947116349b95b4c295910a2664489f2aabc8dc84a05f47c525452b263cca9752dad08579492de3dd5d04496326654c4697660c6595712e22d4918e1a4c0989262176308b316e8f85917932456a6e2f2266a28bb2965545255f0bb4dc4dca3aba266b18998e62cc51d2315a11625d5346c47c6e4aa898aa6bc89f30ada8a4a7e09f3262f85d88f8ba458ad25e51c234b74f46042b53d63427a58cab8af12e8f93f1455f41989e96e27aaa89e94913e99aca292089514ac9474cc1989b11f2cc48c488ad192398a298e4fcaa89fb6a63431d3d59c4f49b845a7e5d44fd4b2de53c3f8f713d55c4f4cb25e4cd0b1590913249e86f30263c8d94714727a428b39960be9183b85d9125b8a389f4c42b4a39261125c4dc88531e604c296d04a6349f836acad4a260892442a68f8b718e3dcac92309f25e0721955311a9b9761b45643069b97624498aaa6d44dc4fb1a137574c90c911a4bcad0894fd21)
(k 9 36 0xaba460bb54c9fa3e0751551a4af25e51cb189f15623d3d0af0dc279470e21ac2b88b1265ac3d99f27e11c2ecab13f2bd1f1360b1a6e57c9fa92584b898925e5dd1b0ce13e44c2ecaf21c21cc3027cbb47d670b895e64c4d94b262ab83d86726244c2ad7128e27cab88111e1766c86191b3543992e23e568a98ab2de1fc4d95727e4cc988ad42c6ac39a464882925589f0672b44cd1333a60420cd913d59c5248b15348c2b5732ecb294f27e55c8d1ee26225cab9231575bcc7064cbe9671a4af11e26c4595d10644ca596328e2ac468a496708109321427c6547c2284dae60723e85111f09b15a35491116468cb15e5d8579ee13710e234364f73120e4910e22bc6a8512cc2ec1ccaf31cb282926a97644a8a1362bcb71712aa15e4fd3d44408d92606e26cd929654d494dcb296714719c2b86c90e20c4dc99a4626eab84d9234fc24cf706712228a5d91b2bc5b827d3312630c9f88325c85810a27c4384488712e2043389ea48390aa5d8d92ce574b095524626e9fa2214548c4dca38810ba56cb09632eca591b1794cc5ba2623e0f69b8bb31c31c308812b412447c610795e4ab8639162dc4b8f705d2bc9fa625c83a89b12e24c31aac9114fc2e8390c215a4195d1161231d4910915344dd4917713e44863454d3f2eeb79812a29986588529a524ab863afe0e4c0a622aa2dcbb90b13e5344793f2920e46588b166224489ee1931e56305c95e9794b1372de63c5685ba9623eac8a9a3642c24c27d592165fca686725e1dcb38b74cc26c4bcad1141a59d24615e7b830b0232c27c42a225d8244bb0911268f88923428a4204f53713c27c658a28ca1242888b214638126ae9228d8ab89334a5dc731336043e96507d12626c2e8ad26e6341e8912e4af14d27a888558c231e4bcc09652e632c308b721653cad94711e4fc9e9ee204a58bc87d0af11e42c998732ee59c1f8770ae3dcce9222dc659112ecc9))
(br 99
(k 9 21 0x1114dcb995b1ee44c8584fa7e46c8f8469362225bd47013e3ca229191f16f4841448112926c8308313f47d4905d2ec53c10657a7e46c898aea8e5144fd3911f524671291294dc9c90b2a656c309256142bc47c6509f14c7d0ad2460872cc898a516e15a9186712946caf28e524524591372365d81ed3709d2ec8d9652ba27c4c545159262a7898a9213e2cd3f15d16654ca293f15a59c92a7a8f9520af166908832f20e29c89ba4a4f44dd2913915e4956509caaeb994717144c5151b14713f0f62ec810814dcaa94d13f51429d3d12122c2eca50a7a8ac8a3e15e4e44f8310a251c899450514a49e91b0bb47c2bc712baa885dca507b27c4e4ad08a27e3689b0a51441849c86d2744dc4e86948420c4783f8f6b7a226489f94527256ca093113f44c6842a69893a604a8a3e2624fc4f939282a488f8ad16615a579574dc1028f9415745048f98a28a4c4409851365849c8612e4e9019cbb13e53c9e91129427ca71361c426c9d16604f274a090608120cd896f30a2ec2989b22646c4a53712948ca695529227e2caa39552a6274a4a4a2aa4dd112e429c598bb324d9)
(br 144
(br 84
(k 8 25 0x565232a6524a5ade494b191b0ad192b687b24a2444494914a579712ee2dc858a713715e2b4614cb56424a4c4cb57c4c45690b2ee555574cc2966591b56c67454d374a425c6688b292266578b71561964f8b30cea084284f98a63431e4f86715a578b30d24a53f0b331226e112aa96f23652d5311a26e63541133262b88ab92218d54d3f091aae3385c5331224f8c2a92498aa8a796d32a5ac48848ab217cd69894dc15aa7a522ae928bca6215754d711314fc3155d15719ca08c2a9226e324a992311e4f9ee0ce8aa95e24c890d2184598a093a48ca98c2956196948a0ab69b90b2ec0692ec49a9248ca999729e1dc4c4ad1922ae6298d252978ad96715a55ca795f2a62da5f4baac66341bb54c4e9775f45590b55429e988aa9254cd711632aa8d89b9922e22eca7963292ae815e4f8694dc8588d32e2cca998d29eac84f8692169f8a58bb4a51f)
(k 9 28 0x9d0b789b96f1ccb32ba3dc4b85994946c5bc8f2ae17455893244348c31962dc15654c8917f4dc25c2b0ee5c448c9d236604528731665782a64494a26e7b89b0ae21c4b86711e4c412e4487f2ce1ac2385710e32e338f71364f87b9371223b8b32ec246294af02749f4dc8f92f10e10432852936184bb14e2dc368c3166428a484e9664689b99a0672443585d10e55c49885136234698cd16e0cb0a620c3a92f12619c9d1362824bc4687506a25c3288f8ce3dc4d94a4c45985d11e214bb2042744798f34a444618f72ba55c579292de32c308850b323e26c1e95d2521ec458851962bc9f12e14a408b71e40766586910a14a669812220ac91223e979712da4a4b49412c219c813024c4bb0914fc55cf70e21e4578970831961a4c988711e52c4988115658c6993e5684089f86695a8f97f14a1a6889491ee2bc4e82b51f1554447b8af2ec20563079091044976888ba0ba6285515a0424e89485a25246847c65294538b89ee1764093e29e2aa4090a15e2a68f911093614b0888a5219a409665c81ec9782cd2f2c663c92aa21a4a9a361dc85891a522464f88fa9a10a64c2a28f99a0ceb7a7e05989b214478a52a69b94d16e5d8c09571164fcf70ad13e176458a715e5d4b695d2b22cc2b4851611765299613aaa90b0da1a581342314a89db3926dc5684e93e204ba96d0a7b02444abade694a58569513345285c49d1513352509d29648847d85122294bb0c54a4165594ccc9))
(br 89
(k 9 26 0x1a746ca59712e656cb29592ee1769289b93e10e8584892559c4bd310b8a5e4c43b93d1b2584f705ca6eb189897153c3dca590630aaa89e87709158c9b9673022b658cd92aa44458d4f1772e498a3e29e29c7b9374e414e5c8574b92d6444538a52bc0f40ac63d6f274399221d2428236a49d224c810912b45745288b12628a4891b08a4dc538c79655bcc9098972668919ee25e10a4f89783f93ea598d11f24a46cac923554214278a58621642299211158ca88af057922649552e25dc5385c89e2827baba282669b209d48c648a48b9116584498ce334478ab1aa1d29b931282246538919ee4a53912f08a3dc9b8a70723544688510227446d411654944953d11f4c4245492a53f0af02953d29a5851b30e325712bd1f2c24a44093113e9f88f99615ea4823d3f33e61c92a1623e6994112514a5044089f0e64a4a494f1969994b14f11c4945da26226b7aee27a495670bb2ce918b88d90a7b0e2949c95b27a244a490e2b48f973262978578615514cc558578fe2da54447a7e09d544d90b1a524c561181266a5894a8204f2966587b1562449f91f15e458aca929b89c937302102544544d9152266b88b9a829492f09195e989493dd5308314f4e4b7)
(k 9 27 0x3323240e25593a15e748792da2225689310213a488559b215a7b8a70d922247ca789311224424cf714e5c82b4628892bc5c9361552bc2048897259ca3931122324539160ad2bc20cd914e6186c8f7192478648c5022c6123c9489d14e13922c3298a2bc1dc5330a0e256ae2126408488811125585383a15522c9b9130c555d4115759c18a3888115a5f4449370ad46c8f99a2a6504a395f21658c8988f0ad4a53103293127a5781f156274b288f1aa2943088117112642c3489d27a2b4629923349b09126222cb28812144e4988a394f122594b3848a3eb998513612524cad0812144497227aa097b2ecbb9572ce52ca79792b63dca296527e2aa236a3979296594c295b2ce3dca79774ccac8a3a5e13a684c289b2f225e5d8c55c44bd9109b1734bd3116527c4c44cd2f42c4942ca92ae2505530d5155224b1844b425e4b289d0c23349b93d30232c5b85308127a4dc3084e93d604bb13d51c51d3147c2dd39524a9))))))
(br 137
(br 116
(k 9 27 0x4bc8d9612824c49294f0d909f12f3244a9330de5046c95931e54cc395e0d94e4a094f192564b08b2a466acc7857a664c4b312f2364cc9897334c36454aee9f84f92e246c08989962dc25e5798f0ea20c648b32962ec9b81625da5e584a88912b22669c899a9e20d0b25e23c4489b2362c4a09551061dc999772a29f9b21334bcb70c3a5e0fe9f93720422a5793e08d9629b89b95257c2ecd9296204b88672724cc454c932c27c588489525845c8ad25c29e438bb25e0c41f84d0b610e5886715a5cc3b8b734d350731bf1452b213ea88b11725d94f058aa219d331334fd3509f34ca583b85495a224a784fb1a13ecd9832d652c9715146caf4c49f24a67cb497728a3648d88513a25c548c92e653ccd98d3225c4c094b54d1f17128a19c15265a821e4648ad0a524c5c8589221529885d93e0b1245510a94fcb084a8b734cc096510a1a64ea8e24a4548d86719226248c2b55926a574c294f0515442aca918a3251f1714e44c42a4bb4dc1a45c8c90e22a4ae90a2e24940aea98774c44d90211a0e6568b916e2a43489b27230898ac214f2bd411471614fcc0859ca95049b94f0ea544d931c504928b08b4a8e5049793704b93f1663b89fa9e31cb9a722822c46987d0c71cd631126c84bcb12b22b4a19412ca31c54d710c914a63ca79592869f9352c25784aa9a12529a5c43a9235bcad9471024d4a08a5aca4985792532c2d218eae99329e9a93747d170698910c931c4e8a913f49454cb113f48cc08698bb4c42ec9895d4bc5153347c9c9412c21023f84e899aa2244cb8b7af648c3991f2c24c44391724cef)
(br 136
(br 108
(k 8 20 0x1662c49146c998b09a626a5785298119c2cc832de12aae8970752726386392f51c51c638b10fa5444d88f122214bb0c72a24cc498614911629a8973340ee59c3d94f4d4579392c22ac428c73242c65bc9c97725e528a591208f4fcb116134c30c558850ce32c598c71122449d0b13245aca7937192564a195e8b8584329474d4244810915642057317618e2989b1125c84d4b98ee2ce44943089172a38a3b0a1725cc55a2e11710e599651865b4a08cd28e25c648a5162a78c5a7a25eb788b8b31726046195f2aa25c5d9472a2335610bba6a272a398e818408b10ce1e4448710f651c4383d9362e4428b314124cd1)
(k 9 28 0x10309b9432624f5632964ccbb12f5442ed1b09b1ec27226e5449ca824487708f27c068ca8721eccc9812629a897ada09f45cd30d526e23c9a8f20d5272698ab11e4dd3f03e8fe1c43d8792fa2b45b89710e254b78c314a778a681ec9f14d27a8b83d8d33bd390f2754aa9c107d4d49d0bb236296354baa2e2aa4e851c9d3bc9b89d5f4bb9472be50448d4d1de25cba9592c21623691b4fc564504be9174e4d30bea720c22c8ac8721766a96131246d710bb0b13548d9615740552ac5297646c9b867186236579990e24c44ea6a23623c6a89d1e491103136244cd06a8d30e2544428a51312ac668bb15e1224c5370d34cc148794e42ed590b15842b51b2cc17625cb10bb4c49e91f15615a4e9232662b2598589aa32c629370792dc25ccd20463809f4dc5295b4e49f8d3266c2845d2f26ecc899ab25842662de8b98b4e4329615744e40cab7a7e214669832b6918b713f2048d89fa3e13e2ec48d3931c1a65f4bbab651cb096f2ea57ca796320631c8b88116e52ca19de19a2e29fa6225e2ee998d32b60927793901994f56cafa0613a13eb3a8e13a2949b8591665d8b704d96666845ccd20445cc74d4b90750b926a4fc891794c427c850bb25c2697116918412a5d93f31c1e426b1a56c2256509f1762e4b10691622e54713f28e4d4ad01d4692544989b032714db98d2e251c4b8b72da15e46c790b2124c487b0792c53d012a34b32ac85893d1aa4dc9993f0d2564b09125d456581504d113703e8b90d1534aa9174fc9a88ba725781dc4d5372bc3086324477859d3328e5a4b79612c654442a0626e17299966206a588f0a527e244c397708751d1b05f4392742728b9561124f96d1362e4599611a226a3449795f2ca4ccb7a6e1668d84f83ba0652c8d9371363441dc819962cc7785d2da1364889e5d8a593f26640c4fd511395bcb084dd3546ccd09caca4dc598b72361d4c488511726c478392da29446d7731cc9))
(br 108
(k 9 25 0x2e2548c703d902498d30f20c92049b0a925c45c890a92bc4689508308d2eca50811d42cc9f85295e18c4d8731a61b44b8b3a662ce81844853d3517232a3e26a15e54a6e22e17c9b9534f45144dd671dc42c8b90222abe8585351d42cc51d17117645250859521ec618752549108f95326e5d89b0334fc4cd9b31a53c45c2445f4f45148313513f4f420cc748c2541d167266a38999375f4244753444fc15eb09432964cc4bd1b1126349109fa6a4cd552a610345c44897236928bc854a2a4bc9e953236a7846d554dc4dc9793322e25c8509510663819a1fc8f12e34c5496222433a8e1471d4cb4d46692f0e620c4893d24a54cb089b1622ac9b88f1532cc4b89b98e16158c97a2e2364943390a1262ac929932364ccaf16116614a819a65da820bb10a1364088d0954d41ecb110668823c389624d5030255352c451d0328a53c498ab32c1764d57124659c4198628e2bc429374fc2bc58aaa1862bc5d98e18e594c894f25e48c9989312e2244d4b13342aa4e9472b2334488bb494156488b13244d45d8c909a8ea214618478852042e89b9562bc4982047b2c4910bb1224a8bf9061222ec2887d2b219c4294515e24c8706710a2bc499a213a47cc72cd510a0ace62d332b258ca194b27e614c785054551c8a8979729a93d0b35bc4fc9a8bb2c6a996105c89796632d670e651cd798348c17659a6e28e25cbe8b93061ec998bb0e634d25135152614c19912ba4dc295231611231c5711a6544c714709d28e504b495d2aa978a993d54451cd32c615254c559473024d454cb12c628e9f9831a6c382e54f4542c561167494454c740c274b184ea822c630820cc7144105ab10324412a488a08ce5d8b882e56f0571dc9118331c58d411765785bcb316f2bc5c86120631cb29474fc2949a9a615e11e818b9166106388a0a7e27a5d85853534cb145d39)
(br 104
(k 8 24 0x23e9a8a989111f5744a84a962514b798115a5784d8649732ba5788d21447c790fe13e1125d94b09f17624c3d94b4d4cb048a8a818bf9711764b85b8891922c83225796d3243caca0692ed3312627a5b8d50d21bcb589fa8e32ca995213332cb114740c1a4750af20c4cc5e4a39965a49797329e4fd1b1371371a4ad1732a22cc91039a0616e498cb2d22c8a38ad13758c7794b29e584a997b27e15e9a9032feaca820f215e4d87d11a40c3489f9526382f29a952624408912462ca64864a3e0f28d8488cb2821928f85b0fe9b8a392e1644cc6914131c2a5692c28a8b908aad20c72b465933296204a39031263c85d8b22064885d966122454ab08304a8c758c9989b25e4fc9b8812ea244695f41e48d0792dc1aab496217620c3390310e25c639472465cc4f88d2e447c5d82f89116e338852de28e819531594dca18cb1a92bc9793f2a531)
(k 9 36 0x27c055732665844d972334b786994747cc72ea29442afa23edf8be89227e929720832c47905315c2c93309710431d7327a12e3ba0623e5988192a23e24a5689313617ca90a395a204dc85912a6a43b93d0d21e4b992212e15a26a8a9724ccb795e2fa206c6ab22ee4fca9abe15e24c4a9592dc40cb98b72de9789f95302e5352da568c712a4cd1f4dc2745c85f0ea3342069e8f22a4489330ca26c5b8c72b2214499de9889895f24a154338872465843491f0f24cca291b2ce5744b9172b26582053111e25c5589b15e3144888d1262144a8c7544a796511209714a4e8bb0952bc3e8b73024cc778d52de2cc4d9372e627e0a24bc4b95d0ad16718a489932c65cd710515848ba064dc5b83f99a11aac83097624a63881b120911528b93322a22e4b84890e4dc5b89b98e57831d472663bc9b8b70b72e68aa6215e2668193727e31c8a8d213a4cc578970b23343193716e3bcb12e461ca388f16e4dc7714732c09d10e57a9e2dca58bb09151c9b82cc4888f12f24d6f28e4d4a5a2e067274554488ee2e4b084e90e45cad92540c13a488a926e23c39881a2a9f84994716e5842dcbb3bc24c9984997223ccd0712a21064d88f31cc905c54726245c6692518f5bcad97227cb98b71471dca893312a698624910930af2a42a50313a494c9082172308591734c41b4cb12a4282c4b8a5e564919253025bcb08cd0589727793718e4fc2c4b09852962ec1ec930c26649fa2e22e162978c71de4fccc98126e5482c97134c13c770b10b25c51516121465aca50539)))))
(br 102
(br 108
(k 9 23 0xc881144547b3249b91f25ea48892f22929c85105388d342224914d4605690c913f174328e224a2c83e9622bca08b59771334d48589a9154dc288711332168f8a2aba28a1ee5154115e1c52f2461354949190b282a88b196225e9c89789ba660e257857a3e46c1dd770a7a8a7b89b93350450458d6125e6452554c58c58d1f4440fe9c8a4845a461168f9250712c69b83289e29e9c84293648848a662bc116918a2a3e2928a92514f444494772662bcc911f2164cc83151141494f74fcb312502cd391c49aae22146185c976294538478b994a4e54f24a6144996616611a4997225c11b2cc499730d6529860ae538b88ca41c5d8a29564885d9121725785289c95e30ca489a92f28a4dcc896625e4d54f28ea0848881064a9e478af14f2e4838bb2da5dc539622724d4c288128e11e649772b229c14a3b92226eb6865445170558e246ca492514f14e308504bb2aa1f4810a49764e4b90b226a53d1108120e418929921253249c952222234c890747c14420c71544c713f1710f64d4912d20ee3888fa8a23ecb94325e0772ac53aa2176448b112511b4bc5b42acbb18e5151726651d411912e245523046d41294588a914c1dd1109fa46b084d4a88b11db4bc8f849a66488891061612de5891723651491a8e0a5514a988922a5648883e952648c753d03)
(br 100
(k 9 30 0x1530652a6549222062ccb90f28a87d10a1d445565112295490a21c453d792d206913754c538af16e21452a922b4388892d2634bca2e1a15252f0454b323e41c449223bc288712ca31c5b8af15aa884895125e9185c448a6645c428693926844485ca4626ac49792ca246a893713547d59030a922e4568410b22a4228690a2204094308b1aa2b892f4948584d51524a5ccb78832465f44d4ab172594978b32c454415e91a72514b298b32a6045887720e50c8194f2ee42c4d55958430251c8b9431814dd1520e4bcbc961172b683491f133634892da5844894d2964fc4794330ea9839342184685b50a9aaa50c9a9394542289995308f1a5490a49b54dc7b0690895dc670ad0ab61454c2cada156a498954445c5853540c40ca48551722a4525a10752bd2f0999594549a9a16042bca88ad2c48d811b224af0c727e46c5795aab8910af2e42448daa62a447d1513904495e24c77a662a4245152a2c78499576044dc8d84d95e5888d88aaa6244588a940c544a9a92a789988b07723e9fa162665bc1ec524694545c857912634455810ad114d0856aa21125880cca5162116548c29568f8a791f11f4fd0b0692162a45988f9621563d9222a681ac69084980492116226e529662e2a19670b34fc4844515713c2c46d2de15e5596515a51c4bc4bd4f27e8189091545c13328e59c81a921f54f122634568b12e446c918b32a24dcb284f53453c15aa79662c82425b9474cc1fc4596f2924cc4986914a9f90318c4849fa721332ccb09b30ab5cc8196f1dc2dab287b2ee638b094d2a209ba9e909514cd8109faba5842c858847a7ea69152f25c4369512921162c2478d227263831c9b59481ac626e16258d3f08f2ecb082b95e0ee99858a362c68183d98e24c4dd2f4d511)
(br 162
(k 6 23 0x47c2b95f29a98969143584998b998927e26ca199154c9788fb4248c4495910a22aa49070b742cae9170d25c4b291b)
(br 136
(k 8 22 0x272185565212b2594a3b0a8b9412da4c4b083a95152422c6112f13f2c4791591c44e5794dc2c56f117176484628713025dc9f8ad07958d1b0618bb5249c9694d4244458124b34e4ab0539862cc52563176214528af18a11eb48ad05d91e46d7940c0bb0f24889b15c8d8c510658ca38450b11ec979652822dc558a48d21565bd692046382454f20626a5688192358431c4988b14e25c489394c425e594419262ac539661561a42285910e1225389715e31c568ca11531c22e8a9223144192f26c4bc9c8bb0c522a1a4458b72062bc538855dcbc83904095a1649793507a5342a9392c45dcc7484b9)
(k 9 28 0x928548298650419752e28195a147455611365c9391031dc25e8188faa64dcb3054a060bb40cb925e47c429de20657a6226eae840a9a11522a8f85e152299554c440db50c21ecad971266494d0892a5e0d49691763e9434c447d812660c4b10ea9a8a791527e19c419730ad40ccd9772ca1a4b898e41c5945889145c2e463a1622415a26c7b8af2c44289318e1d4116389612621b41624bd832cc778a707212648a72455230818baa9e8a97125e494209a930a41cb088922e314b28695248d86395514e11b1dc0ea245632de2ac818ad07734cb10ceab8998ad2bc0811d4549622b51f057a7249834c61aae1124592320619c638af0ad24c538d21522dcb59233326245298126e534b088a922b688f90315e2ac830892722ac22eb191e10c5797615e14f244329520712a4ad2c25a45a4814c41a4314915244288397911a4e4c68c51622665789fa6216d24c9b16115e26e9889b4548585da3e0811845e55718e5849c8af22a3bc5882bd31069554b093340cad09b11f2c45786922415a5789a9331694c50313325e15a578b15548581c90a15320c4898b47c1a54906915a24458a72a797207b2b46290315e09a2a42448190219c46826ae22722c82b8af2ec11246af21123484495a056a7e349630ce1ec9c83495e106818569520e40a4912168a97230c3aab29082b444a0633a236819553522acb10a94e42b45595e0ee2665893615e5bc9308115224d6d04495eac8a7a625cca49612ca2154111f20622551)))))
(br 152
(br 116
(k 8 22 0x9ca922bc5d8b32a26a465a6627c0ee53d5716632c27cad153604639494dc528568c31362e4418ef30252529157292a3851c9f9432a24d46389f32e4d9374942bca4ae62e6292a597b28a2a248cb7aae1864b9a915a53c9e9394bc13aa492526e1a46992315a85853d3f0a995131cad12615e338638ea2b255c5696b1a6488af454309512fe2046587512224c4a8c314a2fe4b85cc63ac64585696334d350a51521629aa7a1a62a663a8e1572a45c4a69692c4a289a972544a584109115e2a4de94b2b44e9332ec2dc2c421c9194acb8c318e2e4ef0c728e2dca89635251f)
(br 104
(br 136
(k 7 31 0x2bc5985515626c419332064d4b5a2a1141286527e25c638792e2174be8092bc8d215e3c8873024fc950458fa268cc9020f2c681e4c704a6041e8bb27e5682bc9522ab484d8ad18431d3d04a8f226e5685b90a0f2269695642e46a8692c42c4248612d225c3a88518e2b459)
(k 9 25 0x1531ee0c78f25795516658d370af1624d4aa8612a453d0308531c2ed4b034972c08438ac8b13dc458b711e2341aa7b8b111a4d8910af1625c8b24dc5b84697226e3493d2a20f754d330791524f8aa9aa30c930429ee2a46198e15e21454953122a78548af40c77a4613e2a45884cd791065c87951c564a894b1622a53f0b98c35e448c819472e44f93d0ea544a589112e4fd2f15512f40d6904a9231e45488d0b25a4a399617215e4885c8c215e27a5d84d22c2a54715a05c976c681c90329651d795f42e42446109a4b82bc8b2c40ca57b5228e5b82f97d30c2b49f8791666a44684f9161f4558b727a25422caf28e638568791aa2dc55981162a88a38578492b42b4338f22cc4083c91a2dc2bcb11d51f031d210c752c4586747c5c57314b4dcb794f2864bc918830fe2dc7b9331368589b88583dd0b0debe9751262dcac8a911a534244b92ec4dc1086904b5649f27e059a6e3c8b90d254c9faaa0a92444f88d30e554349590f25e4638670731521245d86909a578b70488c25c8aab4e4fd1f05e4b92ec489692ea4fc4fae21792e5470a8aaa6a426971151514ba9592822a29a85ca8e16e3ab92a4855837a6e27c4389b95e69c9f85793327e50c5f45f44f95e24cd48a9a6a51d3709140c5f4672a40d25792e0494dcb30a932c0a927c4dc912c25784aaf226c4788128e3c85496e12a5883a89b2b42fa8f8bb11e354bd96f36663c4093516e3bc7b94b28e5056908b136638348b213e0bb4dc1a4a907d47c8b08b4d41266a92226a22cc71060be5788fad606747c9b8b113e2457d0458fa2444287916220c9a8922a631c48a0628e5b89a95a5c82443a97d47c2b4bb17252ca094330c0f7524a59761e4588ad42d15))
(br 92
(br 86
(k 7 18 0x10ab898e4cc4f8791222062480e8690921e4468912a42dd290792042f6498ab13f19cac89129e908b147c31d570c71632ea8189f2724cc3c8f724255d230c710e47c5b89f92127c3c88d09d4d410891252578638a98c72748188f87213a4cd3f0872063184d481aa691897989342234bc90b3dc274819590943dc8113f2669484fc8193528e4e84907a2ac9f11f2c5250a918e8a840c1d1022dd11)
(k 9 25 0x4188184392228e998f715e1229b90b2464589cad60be26e4792318e4f97f08b11e1f88f9530b3524588810a94549a8ef1152d69f9291494dc2a4c71ee2e269858a4642d7d0a3883272be89726e3dd2f03d8831aa2a4ac97722c97aae0ba2042bc17daf53c9b8ab0874547b1615fc4884a57d1749793e12e1e92510a09d55c40caf2ec2145914f2c66a85484693a18e48c9797f12e29c7b93e2ec928ce2862442a68fafa22a9994b1ee55c22d2327e29e6992f1562ec92a8e0ab40c4fc99926156538c316616627caf09f15c2ccd309f31c2465991f11f51c6397613e27430c911492cc491529995f27e55cb18d314d2ec7b8570d242ca98af13f3545985d98e13f19c850930b319c398f645ae614a12331c9793a2ac31cb30c727c27cf714714e204699254a45d906328a48638831de4dc978f729655c588af12f4e420cb321605e90a9e5b848d3712e4fc4dc48d7d28a2a5390c213e7b8a7a5229240c48d7351c29e99850c5253353c6385f09765c7b888a6e2bc9f0971de4fc439971ee31c2a5374e45ba2a11527e4e494857a6e4fac211614f5850329229eab92f16e9083dc578c32d623c3d9570c22dc588d318e54c9aae640c978971814dd2502752340c4f8af139246889212924a4998919ee2dc9292f20c4cc818c316226e57929133444778ab8f74bcbb173176858a61ee0779768888a95e2b22c5214dc445971355842cd7325e2663dc5d890a5e2445896118e928909812e69181a4498270965acb894d2aa4bd2126a51c25e9089e53c9f8349de2c42291111531d5709b8d24849f92f12253d0b15711627c639062dc9b))
(k 9 34 0xef0b313e29e818ad4e49a84946954ca79592464bc1282188a23454d290722820e449062578484aa92307e454439452822424556b2bca184daae23c4d5732ec54c9094328221c8595717c9e865d2122c294ef0ad29e204478ab2ae29c4586122a81825d6f14e2348a85f116184408871564e44fd2919c47c0672ccad14a2acaf17755ca090b31c47c590c751c0d3a8a31e9fa52454af27a40c5393e23e24aab8af24424c5d8ab11618ecb85dae618c9e8ef16651cb708a95a42c3e8484ad27ca393d32ca905b9522420d2398ad18e20caf0921d4a88f20926185d9aa09d484a590b22247ca388f12512140c8894722a1110de348a50bb54ca3a3eb484e9534d44d53706994a42c8a91123e21c3e9020ee29c5b8b490e22c4b88126e1967b8bb1642cc2bc4d85796b4dc5d8d329650c5388f15a29a48c66c9b55c5e4b327e29a97a421f4888889de1de618a38af27e53c8a92522229c55a069c88a94b2665441f51f1352bd2912522a28e4bc9f9152c28191111150c12a444775bc2a6a69251f45792213f1662051135411e1160a86915e4885d82491e11e2583d0b24a49509127c0e87116e14c4e81dc8b24a5cc8196f13a4a4208970a62dc5784593d15e2dd39176528a390329e13e5799611e2449b2a4b1013ed28af27e9293526e5b4a2a5253c27d1f09b2965149093f20647c4394f18451ca0a2a342aa8a78b21369c88ab5226e23cbe92f2b62ac7b9472a61845d90b23e514929222166a82498654549))))
(br 97
(br 177
(k 9 33 0x9ca060d54e448cbc94927a19c9a91f2748da2256463818e8891509d1a51716727255cac9252b69184e856c9d2468185f24a59caca6a22e69891a8a13ea184fa1626a8d82c240d3945cbb13f073484b6925236174c89232ca574a694529227ea7a3e5c82de4ea42454b289caba1b44f89521647c5d8d32a250c8d93d28a4948502444d9514842868ba72354b0a225949e90b18ea08819961762824e4b11dc50c4e442972838254b10ee5a4a189f20e1942cd1b28a31cac95e18e2bc1a53d13611a4d45a5212da2ac565792b42f29a9722c455c5792213d524468ad51447c9aa36236a190702ad1526a8b91b121684c68b127e594a893d504d113f05698e8f91127248ca186723631455831d112925049d1212ec36877107254658af4a42945889e9de524a58949a611e8b94127250c2952509f22e858c511746c46cb309548c5c90707126a2b4a898e32ce90fe31cbfa7e55448d352a229eb592528260ca4863a162bc2389f8ee2c432cd12b614f31ca294914a2c4a0951122a9891abe454c38ad94f22a254ac94955c698bb2961a620c2945889d2bc544b3a0614a2c4bb077494244ac8599a22c53d47c13e1443a92514a2c44e84e84a8f90b0fa5842e5152de504494671a64449494b18ebb89fa8624a4444a8c7286504918bb2524d51b09b176294488b1286838245391232c4bb9992e252c309652b6534a78a7a22454a08a09395244a8d111f5144951b2861032ac8d85908f2744684188234453c610a52b22bc2c9761c440c1226897653c638a505327cb911b1762bcac88d4542447487b2c40ea23c41a9e2ec6386d292244ac9254e53545cd9)
(k 9 29 0x9c845d39364a48a4a860d945d350d152c272a49de1a22925ca2a25e294b3a7a0a748d3f09107d0a5524d91722b51f12f42c5446895b14a41ca19611490a52453509148cb48ad0e28d831c6c9391765249eae2948aa929272a08489232b650c9e94929642c368853025848a8ef16646c4a8bb2aa5444a4488692b446d410c7184e90d10a4a2e222275152822169490713f46c4442bd2948d7f27a2528f9210d91d23549481895a2742089f97529a4bc4994922e34cab91b206274b90c71843564a44b97552cae93f2ae46ca88af44436440cb9236344639661112b481a420af3442881994a14a889072de0ea9183d89b0e2348c51452467488d9a623e568d508591f59cb9103484915c440c598d120e47c3b8e909a9b247c47d212f25a4658af252345712c4484a185ca6a624b491b1215848a89527a2bc4849f93527a234d128a09534428aa20a26e46885d1aa1a49116126a7482449d1de344a98b90ad46c2b4e92c44fc979891aa3144e93d26a0f2a8891135364750d950555045d355e4485152de2fa5bd1130e5441728a9212de9f8888d950c2bc6ca0e13545ce91aa22e639294e54f24a0d95c4aa8bb0da5243c85906cae241c5698d3422ac8596f2c250c9c89fa460d92722ecc693d294b39450664951709a45459d1124424642cd9222554568850715d48a8bb33252455c9f92234c2ceb88972062eccc9492ae4d448a3e1229297226a3a54109aa524fc454c71a61545295d2ce41c6911a56d3911f1c4c686d0ba14431c488725049283c8851260e4489110a2494a19411344a8754842ed510748e226aa09510ab4442786d0d931c364b30f240c9095e1726a85c96127e0bb55cc68512fa3545c93f0b21e4428c716627e4f9552968f85ca0e28aa189b03993513e214d91512ec6a88f13613e638b30b22065c95548c5685d89fa4688941056a7e4d448a426888b84894a2425c92331559))
(br 92
(br 167
(br 136
(k 9 29 0x27c4d91217427e4fa520e41e4b303d3142dc27c7945422c598390ba63ca197b2ee574979670499928b8872c615c8505510a2cc1f42288516e3c8ce13e1a2b397d2b40f28aa0611618a3d8930722dc9709f2ca4e421d7f2ae21464839124174458b309f10e22cc512e2b4429222ba4d4398970554844d9621162864796525e116a397b2de1169996708b25c568af12e45c1f4471ec1ec6707b52414c4b8761e44384391e0bc25cad06569c4d49094915e5cc4b9261031ec8902f1124893e0fe19c24c972de1bc27c8728e2069990604393e40cb2a2a0ca418391222c8192909168d88b847a0621c4e4972ca4dd5704788a8a648c8b10a19422c8308aa6a4e5032e22b427d674fc1ecb29472dc25cb29472524bc585032461229f9de2865947793609f2724fd171492440ce3d99b10a2c4b192159c27ca516e5993a2045ccb794712e0f69c9152ca46c4d5830c4a6e918aba7e19259839aee1028198e27250c9b91f25e1669991b12e2ae454bba7e26c5548110351c4d49c98e2c694834841aca5dc978af1392cc4882452f5f44dae225222a8b96d13940c40d3509120620c8f83d12e2048918e2da0e8a51364f8a582ea7e4ccb69372364bc2a865344d9)
(br 144
(k 9 25 0x5ecb084e90a4fc9785d18a6496d17726c548931125e4338d20e4ac9711332964fc9b9431924d44cd2f2b29c89fa362f26888116331d5702148d31c830c92cc4e4549491ee2b46395325c1164992f14a12632849961252314408893244b93e05f24c6284f93a4882945b88324c338ad34c588ac8548d363c26e648a913337e45c9194327c6fc911062f8df827d774cd710ad16620c1d1632f634ca697725250c27c5996f1ee25c4184b8a91eca1a662eaa48c727eb388b856883234b7083041324b88a911a2445b9161772a4458568a61a4234831173255709713e1a4b115713e97822c69049891214c915a0654544493e112978391626895e1590a92baa99832d255cb5ae24bc4bd550ceae29a8b71934a4a48838b72ae46c9496b15a16e41ac608f13e2dc9792915e1ec9d1026484a5ad0f6524cd98e2ce4a4638b116e4cc4bcc92cc2bcc58c725e29494935292252b19a68f88b84ea7215ca588b8ce5d45785692e61c62c4ba3e35aab9491572a6998d3ace17562c62d3316612469a5e15b4d5611710c94e49195b2ce524c70af13a5acbb95d2ea5b4b396150c5242fa365bd03)
(k 9 32 0x52d3556c47d633625754936a65c6298d2f217d4bc710f72c447d0713951c6a94327e5bc28e6ca6e5943dd550b15a452d0b0bca5e42c688bca6aab8d320654c5296b1ee5ccb48b71925e4b296f2b63a427d073364fc4d5632fe4e5492863029ba8a1494bd1b0449652ae3244b8d313a1c94d4ab8d533625c911d24fc8d8c528e4e485a92998bc82ceb89224e4b797d32641cd899b3225fcd9286634b28c528eac82c5471de31c1b29a8b11aa3bc6129a26aa28711021634e5430b61a4688af20e214a596f11b15e24d3731a4fc7b9652b242d611350715d14cc9f8c093729655ca289d2ea3a535091584dca926a45243914726e348a4b621494d591135564c686caaa15e56840c489574d4549372921523094516e6b434a721492b24d4568792bc638811ee6483065797d062164259672de5cc7b95f20e55cb59471922dc349c53626b49ba72588ac9810688e91b2a4a661844b87131a2b45895547c32440d395e4122a48a4a8e8d9694543a455474a6a55cb18b110a6b4689710d92ba55ca928a2b46489d48c24c998b193312e51c48c48c8131c9f0b21025689fba20be584411471b22a4510812cc2bc5990b08147c9794712623ea48a4a36b8831c7b90714ab898513a5242bd1f1024bc858a490a454c91711713641266c9153024086128e34c5986c86712610c2e97b28a4cc549772bc584c94d419d2051f22a24c428f70732ba578408b2102c2859a924bc47d071230fe56cb894b3129a821c9f0f74fd0b20c18eb19690f650c979451ee46c9a88512e47c568c915e12f2363d8e95c42ccd364448c42c8a9b22ccb984ba3e41c8d8f71a63545b94715a588126b2a46584ef1614e529)))
(br 162
(br 104
(k 8 25 0x1650a49072ed33564a695315f24d1f0de50c2bc3ca2e2c6b587ba3604f9795fd1f23654c3887b22a9a82ce2c6a4a668f91b5c4194c1a46246a38a3849a929f8638bb1714d49194720646d610498ce5ac408792e64fc7b91b4bc0ca24626c5588522e4bc4391a26a8a9b225c2483888128e21c2488f1761c8c49aa184549b51122bc9116e0850fa2344fa461844fd1525e4180c89113302510a8f96f22e4fc9a82448545408a46da127e4d4a98ab10e0043d8350d21447d302578c70720ca3099201e99218419c810bb2c62a46c88328645c2ecab194348d510a4fc218d2a2aa496128eb48ad)
(k 9 28 0x322cb89f92f5cc8f84cc8fa924bcbc88328e5a491a0e2928b8b68d32ba5a4a989718e5d9a90f22dc810bb26c7b99727e3bc50c31c2051f41c9f883a462924d93e51c09f116838a49ee3bc4199728e56c5b902c0a5208390b524a918e26a57c7b89d12655cb292f2365a4a188102a4229352044e9571ee5e4d9524aaae2020e4087d525712a49199726ac88c892f45c4a4b31de40da109109aa0e8b89aa2a4a53902ec5592220c4ea0e0979028389d2a665c9ca5225c9f89b0bb0bb5c44198e136778a4a0630824c8f91b22e23e639a9206b883914a12647c61091564455552b62dc24cb19025a4cc9372b427c9b89189f0c72462ec528a495283854af227448c9b5c45a441083ae2a395517108fac6554ad96f2ae52ca393f31c8301cc8b2ed1b27210a17491027e94a3eb996d2866449c94926e42caa89b09146db109a929205151812523088f95a7481d28f90b1ee55c5249122e4dd81206594569790524934a57109b2749c992292246524aa8ef17424681a721928f8391aa4483881b2a48af4dcad947137594418b1a8608b4e55718924625ca58d31ee60cad99529a6e449981574aa8ad45c2eeac97f0d9524569712be41ca3a6a26a2bce912326a7786c9472f21c45699b2aa52c6a96f2be3bcb396540c4d42c651c42916574818af48ca48d54fc48c4fc9b95b4d45b8ad42c2148194727e2ca9199226e48c5256546d61))
(br 144
(br 105
(k 6 14 0x20c599551de40c2aabba3e55c8b894a163dc2047787795a0a52ecaa9162bc8918a2ae9c84d8811572b4458b30b2a9891)
(k 9 34 0x8f8388224ab30225c538ba0543784b16e48c5bc9184f2868b82495a4942487f2be4fc5311a47c8b96f15a104918b70ce2cca90793441c82249f0d247c628b3324af031ea995e9997b1de45c41d1f27e0f4930348712bc1e89189a2244088f94a458324688ab11a1922682ac8916e2cc8314e2a45695e0e44b88121447c94a961120f6314c912e2055702e88927c1c8b315a88809e4f8449520fe599772bc4589715a4441e8812444cc2a468a3e8189cab623e31e48d332525b44899726e2b64a4998c5a3e66450c535331a42b8c6aea28610ab188f4dd7708b2ea494b196b2be4e4b795732e59c4389722240c2eaa4897206554aba3e48c14c479632ce47cb59932ae9bb3615e6648f88f286584ad8390af5d4b7aa62de55c45cc696f54c47c6710cbb14320e1643185b0725545689f1de4fc54820e5d91a25c850429764094b13f48c2ae46b0213e1e88b93f26a50c779232ae52c4b8a495263c7f0b095e4cca4a0644454d1f13909b20e20e549763243d8a706727c2149708f15e59c4d87b6142a447caf2b46945423e4f841cab96d22a4585d22e27c278ad26a5d42d96f0fe5d89f9222dc47c970aa8582cc5d85996b2ee949534dc7794d1062a69f88aa4609aad89fa1655c92894a6a22a31a9b9251064a51f0af14a6289ca060ce4dc9f9770e4c704297f524214c912626ecd85495a046a728a885976176bb97155c55c63463d292faa981bc8d5dc8582154920420466c930e59d1550d12bcbb95721656c9294d22ec083888f0ce4f8c51432aa534ad84993354c9291708548c4dc5b27e1129c824c5595e55c6388317645d8f0853361024f89121656c8b9256045d0bb2942924f8c907a1644786714a2b4124e48ab99b4dcc792522e5d8a4b0253455d390bfa921282489a4fc2aaa492e13e4a4c714928648d151a4f7))
(k 9 35 0x2921529c8a49925e4a69292ba09295e244c49555841c91f0713a45290b2f29a827e56c7148c8f863a4a1532863891f072634a593f45caa94d12927e4e53509f40c1c49aac2525712ca29a2ae52c9c93308222e4cd3f25247c4e5254d44282253926a5c4aa9290a626ca909f0745851504a51f5c55d0839171744d95527e4dcc89715244d4468722525846914a6c88f844a6a1229c85e53545cb6894a162729b89caaa1474a434957206224628d94941c5612ca0ca3154904f92226c139550b231c5490315a2dc8f8790a61a494a2a28858cd92ecbf8932de5543ca6e3bc268d31ee19ca193f10b5c49990310747c4d48918151c13528666caa85710654d2523e234d9072724b29371a61343c93f2e2a48ad31a3146482a410b41ca3b023a4538970f2998d31064dcb68c9524b496523e23e6388915a23e9a86c89b4fc51c3653f48c3645d8f715a24ca393520e48d611de948585296442c222e83a4a5c48191f11a1349f858c5d28e27c268ca324c68d50726445692215d3654d0b09494fca394b28641c2c26ca6a20e8f8c89615f456a2a1d229247d29126354b720426eb18792f65844d96935250c5793f0fe25cad9331262f25257120e52caa8830199b252d1716e324569a213f4542489b9b22bcb889133226e50d172ba1ecab903081a7e998d1091a7ea68998524d127ca39232aa2c6948ad22a5cd1f08fa923458915523e6a88b8c733226c9b9334e511))))
(br 146
(k 0 0 0x0)
(br 87
(br 162
(k 9 31 0x1221f45c4650a1a922924f8770f6266429231711c4c89030920914e49b83910a1942453d05d0faa49525a4bc965324468389032242440ba329b21cc639691125e4a513509f13548c398c714a624c920641cb29155845b89183648918e8faa20a496125e4dd174e4a891f12e10624c3d8530e6648bb1964545496910a2dc9d10309e8649264cc5282b90a584818692a223469a922742492232c3889516e5a51b1712b45246c8ad0c90a793e2b4a19670f654891a0e4cc9791b1a615212320e46d4f5b4ae88511a274bc8f733a50d150c920c9c8e222529033a6a4a44cd1b16e4dd4101895a2144a9691b2574c089d11f294549391354dc47d2f04e8e2839490a9a2a5749f95709a1bcac93920e364558598652724dca914a2242a51f13a1664f8692442b49aa8211b2449c89f584e908910a22a2884984989511419c9f19615c5588711b22e5b81bca90a28f8a4ad25d89e8515c42a4711151e42ed5104920c919612b224423e4cc1e565106448bb0e653cb996f2865aca993f26a25e4cc912465cd930aa4d4638c98e612464d673924fc388792de12281aa205a2453d11b2a45458104f91250c9f95323e4d454a2e2de11212646cc0917033912168cb0861dc4188719424c45524248710aa48c4d96110abc846c9124645cbc8cb16e22c4d9652c2095710f708925e8f88513650c4fd1711f4f4b69615a4122214418ab136a4826648a923696508a5e4b4a2a11f11f2255118e1cc65865a2e2dc525651521ed5932416e5649aa822b22a42d12a2443c95a2f25942ac3e95227c3988309a21c638bc8ca5044a899a2a1222924d87712a2ec8b84f996122be842ab21c537149584569231a412627ca889b114418115412a24496113d2665049bab22442887b364d1)
(br 141
(k 8 23 0xd492127e4f44b88511a62411aa486f2860a552493206584aa86ca825f491891a423144e8b18a54446992222ab48224a98ea0ea9096927e2a4819624a427e4f4a193324654cc094116e144454a9344468a9a52244be951112294ad05292212259834a82748245173524995127a24454471344b78cb22a0872148a96622e3e85998a07322cb11112b424d0313a22a638909152a42cce907d18e9489095122a314588348c72745247d1d22924848b899aa648c5887d2445259d206c085984891655c498908d240c2ccc71625f44f4e9294c9)
(br 99
(k 7 22 0x1c43e8ba4d97d2b4258b32a45b8790ce1522cd1f11f34cb088faa222c5284f9b20e619cd1121272818598d11b29184da220918d21c4b289f0f66890604192a26c6c9a25243882490a3144689d2064e47515922a27427c550d21f45295d08340c27c3386f08a1b45287110e1f4730349365481c46913e41c8191f0fa21cd110315726c7b05322cc9)
(br 148
(k 8 25 0x11219262a825291f25e5643d8891a64f83893624d2109093e3287d0b112e32c9d09d2141362c4b991f2ce4f9412865ac3ba7e2344d4ac87d2da234a08a51926c83e93f12132c6716d1215649a95a15a4845292f0a247cae8850194a53244284113622c7318a5044696608b4ccb196b0825a45b8c90974fc3d93d26e24233848d712cc5c49189fa429a8565154e44cc2ce90aba2e29a99127a4e5811375046748925e0ce41c5b88925e4851f2a448421413e329522424487b0fa5c4225511151524e992364348d35242b2b387716e6544188b2fa4f4ae9512222c4455390b127c2c5351356a4448589a6524950a9a3e4fce9)
(k 9 26 0x1068a822a458f71a232458d492fe2c53310748d2127a34c1a2ac9b25a4b09430324b1454699912925845287d4e49f890a822ca2445dd35162544c6955064aa2918544d1624345590c94e4a085488916213615c9f07531427c951512b4324568cb0f60a0b523498d2de32c7307f544d108b2fe1ec910911525b43251516f14ac698109a5e45642a4c919610c598733444b84898a1d41d4ad1941946496e9088881cc549922b4152648892926885fd332444cc7b48419239a720648e62a5212725989217711a3288a8ae4e4a09b29b80c95b4731ee4f4488d1246a9a5e23e2c29b9d222a15c9f97b1262c45bd552724bd9f1161c4b38d32ae0a68f88925e4d49e96513f282b78a994a07b27caa86f26a588f709639858cd144448c689060a54dc4dc9f23e4d4d90ce19316e5bc49a6e5c49a94320647c978f72ae6484dd15272be8498751b24f44b97d2aa5749c87b1165ec9f9228b8a488188ba6a13e9b8954444dcd917722a34c7b957584b4881aa21924448913541c4cc8198510a524a99074bc5445e51529a26c4295312a4d523139122598649232a42de454b195745ce9042afa2a2244d92064f4548e947c15ad49491360d48826488524634c7716e0ee2a88d0ea54441820c77294286b791f22a4e4a49511521d49f07b136488a88a912221446875136c88569392aabc85489f1c4324a993915234c294850c91cc4d89722426c4f8d30e20e24196216232c4992a2a6294b34849d)))))
(k 8 27 0x9f4a4a3846a92b88ca45c128948c227a149832ae0e4b49913524e4a912e584698b093a5e42448928214f1495c44f59108f14cbf8cb3422251f2f250c61c20ac213f5849988b976292289892f251d3714f26ea08649172829789b9412c29c82ed350d24e49b88f90a1746498e1391414d51706618c499031524bce69331365cca78c21634dcb890b1264bc4bcd319620cb99532668381cc4492222eb095d1610fa224852720a42a4612f2918a985d9355049789ea064fcbe88f93d20e45c7b9795c4245a928e31d1b031c5d9353422ad1f24658ca085d88246c81052102a3939192949b217648cb715a19246c4e8c722e20cb08ad2ae34c818e226e4f4a189aa0e53cb39811062b4c893919227c5b83c89128e2b4bc88913a104648713028f9231294fc5dc27d235842ecb48892c2504a48b73bce9))))))))))
(br 97
(br 119
(br 138
(br 116
(k 8 19 0x9106724e544988339725d935122544ba976234308aa4fc3c85445128c228558c72644c4539a615a34c5d84291f4c4be97112a5447f12715647c4c92926257824561314be922176b6848a6a1143085b8fa1fc4a4a30b22721a4950921e469850932564988ea27248cb295f0922dc5c84794e15e8b8579170c2a982558f15c1544884921c115290a316c40c539a615e368b32c423e9885ba7a2a64f42553115d2355909f28a4f4aeac211f4fd232ca24e8b9430b928a2c52b09528424e5785b4a4c1)
(br 104
(k 7 20 0xa88ea27c419610f2a996d24e584958c10694848895a282a289112b28aa4866c3e8ea52c4892728a508b70af2c45a41dc3f9272648994515a5581fc498914acb90b90fe518ab848a2e0fa4789b14627c568af0be1dc6928a334a8ad228a33819c479421c85912b1224c4b905740c8985ca4e2dcbb12322228cd504c9271d40ce3f95a28c5d8610d615a5c85da2648cc7)
(br 136
(k 9 27 0x1612922629c9650aaaae304b899931259455c9915716ea48b49ae5742bcab8a716e5ccb2a7229e2ec5b86b58c14e31cab963092a482b98f07e27c53a72149594989772dcaeade0c740cbb90e2722c62debb850b5655ccda929fa565442da959491229e85245ad572965a52b484a095902f9514f45c84fcc7554565792fe15e5b84fcc753c4e49d12b58453d6d0a73acada463260eb5bc0075ac9d2ee5b4a498e1dc4c4a718335c53d5d17721c5745dd6148c285534ac5d95b4a44ac4f455d531ccb594b36e176c384cb2e262638398a98c755c8316e2922e59116314917535095b22c1828c6995b4c49fb4e2eeb282ed5934e56861c5cac65645d94b27c4fc4192b14256c4e8c716e91a3e262256c78c11225fc9c875aae4fca79592c61426b86b87a2aaa88bb306504ada862ae5f4b295528250c909390fe2ac5792b19c4895d2fa64c5888f12b55caa99518f50c9095b055976a084f857932504d358c554a095b6042aab29715b46a8ba875942a98b49390932e4b295334e35ca08d553c50cc11415649e8a7895ac6918958b72462bcad95347d17)
(k 9 28 0x1654ac15e5952b4e48b858cba94f0feab89c92b09d19a5b4ae88f2849895e4a52128a2629f8589570ad5a52715f44c14b4ad212b62ec6ba42334b192b49c4849309d2728b95313955cc4894ad2272aa91327a515730b154423c4fcb140c50ca59313a24291f09485118e272b5a5645d4912b2dd3f4d4c713948caa8452c60c4939170508a74d44787916e2ac498a335c13a508eb1562065191f18c2626b9a6142258b307a25254c5093e05d52b524a101cca14d4228d2104bb15a00d0c2a4846895abe2524d44ac430c2195494c4248ad1642ec69aba0a4926256ab8b71425d4adabe2be9f8bd9635ac3ad350eb48c1422b8c53429384992340c4fd1f4842ec50c2495a28c9391f0594c45b84b2c4b91210a14a49ca8212718e908539a628cbe8515642845ac5ca4248c5897115e0921765090312b4fc8985ca469c8a4a822726685d113544ac92226240c8991f2ca4fc8b9272522064f9231422b416e9893512b4a41884530a2ae41891199554544ad2c42ac950ba122ac9412642422422ecaf4a49891322e55c15949cab96550d79129544c084c47947c4c45909094253cb29591214c4b915327e4ad030a10f250cad951226164ab92717245cb091f2b2a28cca7a1624842ca8209554c4c4c71aa114339ad30a2dc8b84aa562ac5c84fa5227491891264c1))))
(br 143
(br 104
(k 8 27 0x13f0cca8a7a4d49793b246569312922fa262499ca2764686b0992442b45447f292245450ad11a1bcb598222e121262698790be4997219a31c6109f926264b786b06e31c2392728c2bcb714226211a5c96215a11e45c639092765dcaf95e0e44288d2461bc4984990e194488b71423a86444c8fe2845886129649c819920af2ba3f8ad0861cc93909172304438550c2182468a112a212518579220ec8b95615e15ea98751422e4a887716e23c5193e26a26aac91304294227ab49592ca69c5192f1dc214b708f142514c913d16e4bca592b2ce8485ad6f49c564a49092625c8ab92b2124f4c79272626397615631c4387d12a2143c8b71424449594919228cd5)
(br 149
(k 8 27 0x58c5b87155c4397252c9f93b2ba1d4628274c68692e49d8ad0abac64fcc9077276628a59034bd212ca2c46a8a595d4a431ccd0b14f417d28cab8b7372988309636843893b1aa594284818bb3242ea4a42e93b192594a49a12e56927aa28908634a14c49d89a8ea292238c50ee4f45892213b3245c8ab8de16f27657d2920666d23131354c10cd45c262a69453624ecc296f1aa574a589d9924f4b2a4e13155c28cc12965949f89fa523349d9272641dc55c5c4871fc58cb114d49c58d8522e1765b8931452444a54915728434d3b18a748bf8872ee45c524b70f655c6a95316f55497829cc94f458d811634d42c6b78509769889898126431c8b95352c574a994b4a5110b293f142ab96329669c378cd053abe58cab98e31e3f8ab9265ac4f92f16e126518648a49423045c89116f29c499452ec27ec294b18e4384989d13e2e4b18a310e146a589489d2ec668d309d31c5116f49d09)
(br 86
(k 8 26 0x127093957206238a2aa6d391727652c55c5da2227610aa2aa213e90828c9f126978b11424fc4a4ab93b13a24c1762087f264528bb1466a4594444446122e252979210692b2a585445913a488378c11e44f4949095e427a3f91724e4bc9d8e213b564b91111261fc5293e16f2b284a4a2a233a55559514264a1048ab21bc2945125e0948b9690c224c509d23984453d19252c389711ca2845c92725e4eca2827602a7e514498b71270daac9114a44f55519a27692aca2c65149493f19a49c27d594d40fe638a705385398eb7a7e21c4f55f16e1424295b15f2a62845b8748934fc53a8a1628189faaa4949793522e33523)
(br 158
(k 8 24 0x5d8dab1a122dc4e9233425a41bd291ca1e4a89822142ec69c91a62244aa9512c41dcaa90924e45c5b8608b725263959146262539322a627c8195d2a224463ae2162644b1971342174328731562644f8c72b25288489d3142ba558c70f214e4788512629445cb78c72e24e8bc9622125d85da528885bd9324e4bcab9172c6244848a55141068884ec994c44287912631458c7535413a888e528a176528d53024a4b8a9218223cc49692f2684c085b95915e305510a71852c657cc116e2ccae8871762145298e5c429431c5d8b723cb38870b7a76539170bb24c598c508f22e10e29cc71fd1109d96329631d49182a28444c7354424ae9454a4214488849ca304710b788f2ee4a45da125146a96b49c15c4787f24e589920af14a478572964fc538529ca4a4628b10e540c2c56524609f23ca315734c4c42948bae2684309511cc1d44188d14e60848883176684949311822dc468850a3264728ca31ce9)
(k 9 29 0x10918e6fc608b315628c3998f2be48c9498713e5dc5d89aa4e24c514b71272c42c52113f4442dd3b09124e6285da5e16f2bd1711115909113a4bc20aa2395a92be574a99571290822943a88312a57448a96192088bb1656744244a4410a29294d0bb2e42e54512528a2c8848e522e388c2a6a0c1494a292916e2cac283faa2314e91944249f8889514ec3a5351ca4a5492620c112228488a6217623d091174d49082ed3131c58d2727e69c23c932762c42b2a2aca1924fc5194b2ca9483f8a516e2844f89348c2064d458a6231c6492f15649c58d3f2ca4ec94a4a12f444989232762c490aaa18925e948899634fc4fd272762c64ed250c91622a65d9632b245d352aa24428c5bcb725e4f8949032e209eaca461922c65d8914441fc5d92f122565095cc2529a93f27624c4c8cd1ca399490c91ca52c5196f0e531c27cbb050aae34c8196f2da52caa93f1ca244b489934e3995912508d2b29099a29a276909822f2285271271a71fc5096317684840d534bc29c29d3b17649c58a52c288884c94e182649aa10627c9d8d32523245d8cd31477)))))
(br 148
(br 145
(k 8 22 0x9eaee9d96e5645caba50c50cb7a722decb8610fe27e428479821cc2bd7b0a10e62156713b0af192608a30c22149589f29cad89d92b24a638af8b096553c9e98114f544a98a7ab6256c389a8fe27e5297b2749884ac9d2be1c4bc94313b4f4988851d256c2746b0c11fc18e508e52621ac3f8852e449a8a15e142648c51435843252109e9824e5a90c9634302578fe139286579621627293149c53c5c8991422de278790872de9593f12b28c274c110627c28a5b95d21427c770fe2c2276a189f0ee64c929353024c49e9452b2544a70c109d15c3b9ab1ca53c3f8931cc4ac929432a6545390e529e4c43f95949c2fa5388716e2ac418772e22bc3a8a12a2494988e531ceb)
(br 136
(k 8 27 0x4acb29a714953d2b352b789dad2276162a78c113a34d210a766c4ad6b31a2eebf8ad18342413b5252b32a6340fe95aba5944ed0917d5c53f2b229ea8828d3f35c296bbaa62965d93504ad854ecbd9870a1424b294b0e2256ce9a92a25e4aca722725743053b1325653d14b2de524bc9592e260ca998d27a5b45d9094c41ae69ab60a74849d93d2a60ae35cc38674fcbd8872b24e4a795150c2e4a985955b2724f4a99492569f89f1922c4ae8699821ae5d89c8ce2124c54b15d2a25b4a4b0e051a5627c568c921c588bb5ec262a596e53c3044f85b93a2b65d93d0bb4e4419d60a72a6c394f1fd2f04aade31c4d88513e54cb294f13a60458850d3b18e9c95130e1aec987f2965ed67)
(k 9 32 0x10a23c4a85694f0eb24a958c52a2514a11271dcad275611395f4c69352a20a67593f0ee26ca58758c738a4e49fa9e08556c9f94b0e659c6089f1363585bc9d4ac26a9c9a6564a0855aba2fa3a96d0338872b25c8d30fa27ca095d2863acde95115e2ce544a10ee106254c129626ca704695d3042387d262504429394953b07312f28c429452a23245cc9d1212dc294af24c14b18e6488d10a5f43485b9261923ac698a325e538b683998e6b95912b2da26cbd89f1ca24c29d4b1462564295d08d34c1ccc52e52152414f524b796d06b89327435cd30da2145bd2b09d29e574c918a5b41a4af4ec52424d4f2d20f46996b61c4ac7114f2b65bd3915b1a6b389da4e24e9a853a82908a5982514a895360456442951302b284ad210e628c6985b0d2514a58930d32e4a895b27e594a9890a5e3f8564c12643249c89da567485249795b2d2574b68d72d659d2124e4d49c864aa24f4a09531271ae608525211a63049e9512ce56ca9b022de74860aca564a29312ec17601f504a294b4aca10508e652c4296b1a4388792ce4e4ac87f05392623cac95b296296bd9512ce6485093214215ea1a4e0d2a7e54cbf98d33659c3087130a5a5910715bc9c9272966c430a50ac20ee60892aa218222849aba5c4544e52b2b285cd2b1a61fc298650f25645282849fae64993d093264c50ae8bb0fe314979692da50d2b30a286908b7296684b385b2b6674a28a1a4e16eb88991824c4b91211534e4be9870af49c38228ca12e61fcb596727aa595924a544adb020ad18e378392723942429395d08f31cc911a1363b8950e51924284e8a52bc5942392b5ac544b72b213e14a24e6495e4f4a098a24aa58504b724c2b2539a630a14e498c92963044e8959ca4ca768489d8471a61dc2dc1f53911e578939462ecbd86994f0a32725789311ec089d8bb1d69781a53934e92834aca4c4b1)))
(br 158
(k 9 28 0x123222584af23c4d88d15a2942bc5507f1b42d8578f21d245c2c925103544a094f0f255c5bd3922216c911a60752bca3161272246264af15726a4bc5bd672121325b8aba562464d56144416c5792326a34c818b14ec4249cad222e494b0a921ca4293a1ca4c491a721a4b395b14a40c4a95f664759850f25c4b096926a5249292731c4e4d528a2765240c72b42953f26a23c9793a2151108898e4d8a49ca276938711661dc59c5895114a27c6382b91729255c9d92b3065745283d10a888710ee2ccaf0418b30ee26c4f9850f22649d85925e1ccaea22608274b1048c9d23c4383d26a5744f95e2142947f0e226c558d70ee354638d6292424488d715a48c4d8b30e23043b9591d23a9920b14444f8b314a1dc2651727615e5b9692b2524a09250b325e848a3111584a284d49f88724a544af12325e57495925272424eb1171cc3899211124a4ec6487516648c9d22e27c3b9222126b8d51d249891856523132b79792ae4eca494b28209d11eb793f4c43324c8ac9233052726a57c26452999282928424ae9512622dcc12464445294926a4e56125e16f44517117354a282bc4e93b424c09710b25142bd1726a24c2454912b16e59c9ca224bc6a95109d2229182452718e729920eb48c9f9032922bc2bc559824c497860a12494e90eb0ee24c2d92b13234c648e51462bcb129c25640c8b92f24e48c19c9594b4449d282354444d316e13a558889092a62cc5b89524e4c8849461a624c8b9273a45898a0c92bc69872953264d10495592de93889aa64bc5b94b26a4ac54d1710a0d2425690b7a12888b194a4e46288893a0b72229c96225634549048a723442454916254460889a225144e484a5e64844468992638648c1162294a28ad3a4bb)
(k 9 30 0x15724a5dc2ae98864a4a8196309caaeb79410a152c55d431314ec4e5111230f25a5210aba065dd2f0b090eb385bcaf15a5b94f088a7224426c9185925e9892514b13b40caa92f2fa2b4bca424e85592125e3349887729c45c8b94917231ca28c12a23a498ab65ecbc96b2be564d3aae4e429c5c9172ee344b98a0ada334b394515b1575ec8895f13e34ca093544c2a688a622ae93a5e1094bd251252bc56c15f11ea8a2628a939d22746154912f3444949f34e098a26a8a720a74bd112c68186644bcab8c71dc4e4ad2821722751756c564939a22b6b089b484284a281fd2113620cac8775f4a096118e2f68995309d18e54d1127227c92a962621429394b28245d6f12f2824d44bd493765bc5bd6124e2bcb992550c3244455b17254c9296f28631ca28c11a22f2a09172b258493aca5d8d52562e61dc58d2b2c21d640c32488a7e9182c6698cd15e9c8b145c55c3baf22c2ac8959390a15443c8a5122a48a889116292897858aca74895a8233293854c4e9321a43886d0ea584748cd1762bc6485792709d54c5c94213abc87914a2442e44ea7644c4e4a899915e1c4b08770934acac9412ba1d43c8a5156328954244ac4c897aa2534a08b11d25e493917172c18424818d315e35d110da48c4e5712ba256274c92b244c3886489919a1f5251d21d25894d04194293858a820a64442ac775456f04e992494a092f1629085c89393a6a82444fcc9274529231722c4749172a649d4f05c8a716e2ad3b0a716e759231463345d94b09da422c229a4e22232832a5e1763b897afa25ea984e51135448ce90d32ae574a59031d2564848a127649d13049a768b8194848771d69791719a40c74a922424e54156cc5)))))
(br 131
(br 104
(k 8 23 0x5553514526a27cc71a64d54945429aa2a36292a182dc43a8a31d2b31ca98d31825f4b791b2e25e4cd13b5dc5450b0a2a2ab084ad455b415aa2a5e15b0494d4b591b2f2164a6a8a324bb09591b172515152f2184a6ac61452d29a93b2562ed41049979176634b193b47d590a32d62dc37885aba2b29a85da569389d85745198e13ea2a4e122a48b92365c40eaac9762de6943885f17657c46d8f23e27c85a5645c46c54ca094518e2143b88724eb582e9762e42e49f4545157d095a924982bd4524e23d2f13b544d913f25642cbe8b722e24c3c8c911b58c9d92f13b47c5c9620a88992de56c47a862dc5c9172fe31cb19272564d545276918ac8649592c257ca8a7e22ab188aada22a9392315b2ec455491632a2a08b6a5e1635252b1492825449189308f98e5845c9495644fd3516350c978698b1182a78cd42d21)
(br 99
(br 108
(k 9 28 0x139027c184d71649e82c8621362094f10b254ad9392e20ae8d94a0a2aca8220c184a72fa184188a327249ca508a1b44e4492d60c24d86908f29caa88313e2bcbe9592a2b084ca4604794a4e49291f524228590da0c44189f14e2bc4e9920c9184bb09933423cae89508d5c471026d6106727c4511e29c1c469161174cc9850855241c4310611041f45114a274b909f94a454a88a29ae2be8f9171455f447d4f31e23e4fc959923349c8cc8b5a5659cad94d14e2beab8e92ea46ca88cd24a91846d4f1b404e4ad8712956c4a8a89ae4e491853c8aa52339610cd49448d170c9256aba760be0be2652322e53c1f89b11e0d669caf13e192c78c1896246ab8abafa2462ece916115eb5857a8211e11e9c88313e3784e48f11a254a78d723648c958a4a3e0d64d82347327c26cbb2940bab597d2461765289293e5cac628212b165850f22bca299d12a191154649651851645786d30225c3cade0b2bc82955d5845f4b592b2461d4e949ca114505d2565185093e2b24796d0822743481749f13a5384a8ea0a2ade19c9291712e6842d97d09f48ca10a1104388790592743a8992da1a4ac90611f28219c3c86b284228771465544c85646b2549584a8de12a2184a91e29caf03793e2742e9721424948a8752ba5b43c959324c1)
(br 160
(k 7 22 0xbb46c938af2a653c9f93b22e4d4a127a176569590a130455ca994f26a45c8d93b454388595292d25250b05b9761828591522e4d4ac93d14a1c49504789716e609320a7242b593516e29411a6096926a2150b29e308d502cab5942948a7a9227cb48a51324ec9d)
(br 116
(k 7 23 0x648bb5841768f89aa4627a9393f2560ce13eb1a522725744a9274ec6046929cb88612ee0e4b791b0c949ca992b45427c5d9d613e4689a93d2641763e8ea14e8b94f28429cad1272365ac2e9550569929f84f4752ba8a8b928a58c9192b304123514939390de2bca793f2762e4a118228871)
(br 100
(k 8 29 0x3e8af0a65343c8752463349c8948850b204794f4a43690a4d453c69272a48a78ee05a5691514947c611490c42bc990822b91f2a22b4454ab16e28c28d0b24649c2749b13e0be47cbb0d253442c5da7a10a3985d8288a54a48f05d906334528ad14627c3986b4d42ec9593f0d235c2b94f24649c770610771f4369151d42742ec7d07d1a4ae88519a2953913206687d4fc8b93d56cd498132a1321aa4196f2ba5583eb0e62c4a5770ee539421064e49f8af1463aca787b0f25b45c8a514eb883a88f1c41c55908313a114b890b0ea1e43898213a4a42b2a79554544e5532de1769184e4bb5343589c923252538b18bb5244d4acaa2029d85524aea522ed1b14942c58ca996b24a574ba9572da5542150b14e49c8a89b2465352b08f10a0d222a4a4ad1423a8538f22163e8a496f2a2454358792ae4e4a793a10658c4f95e142275534fd21)
(k 9 34 0xa514e5093f08a54ca793b08d27456850858ca14ac2851f4a48a85d2ae45c66853a7e53c5f45098f35c47d25524b485ca9a49c569230948bb285352aa9081b92524e8a74849192726a13a9d8a129a514b915e1ac3a8420752842e89510a0a127490a52276c7834b32024284210a70e457cbb1212b648c9daae5343b845467256a48a4ba213b0d294ac610a698a995e1354ecae9b10ee5a4a28af1e4575651296e5390332b1a5245c9193524e54ca794d28a4ec56d390b91215e44a87519a4aca70692424e49d1392b45e58d161594a107913a2bc3b87b12a1ac3a84e8c2109156241352ed210790ba2eca112a1ac3a87715ed0847cab81d5212ba59cb09172a65d4ab9272ca9592329e4eca69150bb1534a53919a0b2a29a12843c8a225229a9096d24a5a4aa95329e4545153f0a15944850b14f23e45ca684d0ca23485a9229a358af5c44a4242b090b0f2509450b25b4aa96908a1b44a95d2e21acb28e211f29ca4ab24f42bc8f83489fa2a4f4b892b13d54cae9450e61e4b69590950b747c5585b9425ad0b08348c66caf0ee2fa13a959212b6564a74a44545904ea525c98201ca761dc4696b2361745b92328a2bc538b687715e53c8d9611e4bc982494a49551765349e935272a88564c112b1d499)))))
(br 79
(k 9 29 0x1175144e93924a4bca88504295212ec27213a5da42176508c115a4ecc90c10fa3a8508f21c40d62ed212b26288b94524415a64871216314a30c92644842754929e54c9d97218247c4ad1512228a918b92a6314a888f3a42ec28447c27a9193924a295292bc4886483e292c389c93a2465c98f4ac19295a2a23ca89b2b18c394315c564a715925c49864809930438a16192b897329251815aa7a165cc93096295290ac9821511929497122a518a147c52464a7a1b22b294aa6146c7830529129454a8abe2e236464a5e22aa0848a721828b86089d8c128c5089127a545250a309725658d1f2e6285211321cd1f29a69ccd8a52e2524b09412422449e9151260ad3249d0c11944551709d514324909562863658f049a524852f06b1567495e29d3f12911f4849e9491321d45ece919613a484af14e5042e4a14d428214e1d48f89e8ce25cc110a10e5c89d95e9f87497627a5f455a561924e89494d13553c42d3f25e505210af1212ec4892b141595391990c912217252ac25e4b4825ca12c2948be895286514c10ba1630a66094129e4f4a1ab248cd91413552712b0bb4841d51712e4bc938e90911e445d791150a12ed8712b594244af27a4fc4c8355151325949494e143484454bb24e4ec9f9452ca2649e93a31e27a74a8213a38829ca29812a624d293042929794128a6049e9391323a55113f2a629c4c96724258c4e951494eb)
(k 9 36 0xd904daae48c8f23e4ac9a92f13953c9d85bcbb2dc03c479d22c647d3f17535c24c478bb25c2d86caf62c654ceb12315c538579410c9284a48991233a49d89d96235cab0b134c1b2a48b18d716ea09212464d51b2569788727a0ecb28610e235c498c12b21249d95b22a42ca795f1d634c9f895a3e1822b8a491e26c5b8ad12b5048d8ab0da4d5451aa1354548585285d857a6a5884913a5042da521628f855a2e11f11f54c9f895aae1764989aa763024e94f09745cb128ab482ec3882a9d21d453849a1655d2b0b6274c112932c5c47910a0af23e53c759173a44e86752930425694b0a2826b8c0a7a534a102ecaf1d65091752422a1d49c98d18a54cb78c13a4858391622749e92328248814a45d1f0e253c5186f1cc4b94114542c42cd707328a4fc538bb0ca8a8a2a7221c182a293f29e4a49313f15c58c8f15363cbe823eb195717695a462829388b9272525f49193a11f0af0ed2b24e50cad93f2be53cbe89314929c4792346cd90412824e447c911d24d4628d524e4a5590d31394a49191b28a1d65d93d2aa35ca095954458c1292ec5194234c4e8ab4e4bb91f0a0a529589c8e20d2568a8ada0bb574b6a4e142608adaaa12938232c590691c42c56d10a674c88415a40a29c86914a5a4d70ce8289ae9483d1731d4ab8ab9764ac568c123e162304593826441061d46b90b29a5094a182b68c0ad2c48948c11e42845d9223520de488b1b022b67585d14a29c4988589353c45ca0a2a2aca9895afa4e549153252aca424a8b9))))
(br 107
(br 114
(k 9 39 0x4841732e52f554a68c73025ac4d9632be2b43ba5653c4ed272ba564bc897a6a5c50b2724fca287506984989d4eca4971052194b91562ec3b92721232d290429725b4bc98124e56c4695928a4d49c9710ea1944d90929c2356509d10a1943696510b2420c69486d184468751961dc81ac209308a0d2184a531a0e42e8752f215aad8850ee32d212062762769493f49c24d3914f514175091e4242608a21261214ec5ec9342c2e8650a25c4b2945206304584948772065945194526a49d2b1294243a8e20ea9e8468695044a51b13f2565248d88527229c9910944c2265c94f0e29883043f932a8824d0b24e1dca893b2064d4529312445644d449a425144c93945c49c53d1b12b244bc96908d94f294bc95b27a17697864d1b2ac2953b16127a2ed2912627c244a314ea0855ab214f13a5296527a4bc958870a54d44997d35211e31cab09127c2ad7907f2c25d88dad22c2b8a2e2762645d8692ca2742c9a92e24bc4f84aaf29c8ac8bb12a5843786109d24509020ab22545d85127646c9793944c44c7107114a129236b88851465254f1225648481788a1222889c929614292488820855848b9094acb905e54129c4bd292266089f89d544d9)
(br 99
(br 108
(k 9 27 0x4ec4443253b31e5243f96d2b29f84ec9f9832aa4f4c787f2824454f454a295117b44c0b94953f12b4d43789db1e61c3d949165454d99a711160d390b7a4a4455d2922849a98732e60c9e96f06517c8a80fd3f4ad3b0a71fc5d9512a644d6b03f49495a7627ccb8bb0fe1bcb79bb30669c3d9452a263cc995359c5844ec6499514a929351765455f16b4240fe8aa062b64aca68a52f62521fd4f11e29ea98a5a4a4d4c78bb3068d86084ed2529c849411151825050330654429c95a3627246cab13928a454a79095bc46cbb0b9212504a29112e64545da2626a2955955c4d457d2b42c58c4445083d94e9a8511351c44446509294aa089aa362369584f956256584bb1821923055945c2d69f89f8952ae534379b1136848494322afa7a8497929a15d4a58114634e2e9821f4d093922e2942845c81b4a110a649850ba514a697d22e295611852c245d35058d7926446c29d3f2845bd0913a0de60a8209530a4549494133227c3a85191a1b4c15640c9304a094e27e584a50a62ec5c83785d284a783fa362d61780bc6494e2e4398bb1561f871104106a09252524ecaa94f2721c4d089b1325642846d14527)
(k 9 33 0x1132e21342d9030ee124349612ca46c9d93f04f51b2842488d12aa49690a25643f9311392e4a0864aa25fc4f88b9822720a1256909652d24e45c89095b32a4e87f0ad564c91495142ea958de4f427690a6a14945d6113f5442ae5c834a429889da2646c4d42753b28a4f48d96549c49c90a828a8710a51e42846093204b88991e9e85f2365449f85113e508b924284849cb7a124c428535131256a0850afe2122e47f13544c4d49f03796b285652a20a757c4848f2b2264bf95113e504b2a7627650517115157324a09512624ed4942c0c1454324a6a565e427d213062568b94e2ec454b290946c425512c644c284b7aa659d1113d05692b136649350d656452a7e06c29cc194114a544a591528a9c95302f92b0de1b539182256b293d1329d8b28ee14223d0b11569c235110538a091e5dca485f2a6509111cc2385081e44b9429391127c4447f09a91e5da521274d42e42e42ea9d95f1065c498890a2ead88bade27c3247f2d64e82083e9423aa2a0b913e26c5193a2422843e8ad3244a8ae25222aa4a360324a145529594a082b411b454a3274c9544388791151922da3a96b2b21fcc10a11824c53d09da4252856a222654f))
(br 129
(k 9 29 0x8f14f0f250a2227c388ad1a627a60865088a7a2428aab2176b493908da222a290aa60a14ac609aa51406d1265091b24e4d5210fe4fcb58c514a27c9d04894e09e46cc507726c3884389d24244c9296724e55c8b89b1265095f0be09d4549f1451223f8368fa13a5688d90a294a98c13244446493910a27462aca22211b13a514a74f49909884e4b5a7e57c4e946234428971a68a895a364942768aa4259c455171313045d898a4e55cb911705853545c4d5250e24e4c191e26c4942553527414a9c9715f4a52824d4bb9552da5a4c09712c2104308712ce5cc4d9450a13055309394e554518e60650823196f2ca304b894b2ae5c85c94515f4e4508951394d4b789d2829d89e8a327613a5c89b2ae1ccb986128aa4850935172a78a09394ac23c27cb92821bcac8a71923051509d14e604b195913ea889d8b5a568884a8a08a29774ac9aa7e1614d51709aa7e4ac772ce1329381dc8f14e21c4d8de12b5ac3698f2b65449e95322245d4f46cd9)
(br 79
(k 9 24 0x30565242244988274b94ecc09630909824f44295d22e564528b70d6315270368710fa254528852a21dca988f1564ec8b8a1484cb0cb4d4888324529352b24a413a4e1dcae8792124449d9512a60fe4545384f0b65445091131e5dca98ab0ee23c9d849a5e9f89b3641424ba9209d1fc6c86f26a2941bcbb93b4943651122e0851fc39a4e07f2a62acd90fc2849389e09d1821bc888ab25c9d9672be45da716e1b2b190b4ac0f449479484c1972424934a43b83b9321262b44e84f10e6489113b22224551094a7e3f89fa6a2a253d7b06544c324cb10a1265240b22565c88d24c3a9590ba2dc53d354ec6582441f4b91821e53b4442925949aa56445430b960c1269faf626a89a2a22a12b49419295a765b4ac94512b424af94f22a9f89f8fe22ac18a8a6a6c83653f1494244bd1112b2de504a798a27e3f9153064ed3d0af92b26a6c9730fe594609310c1484364cb49c2e46c81d53b2fa5644e8908398ee22a2ac47a221b2938d62143647f4fca789093560ca8ac6518444304568d914a57d290fe27417498a4a44d3f2162b2275170c1222a988890b2262dc5693122a4a53509115a4548b93914a54c6294948425295865424d3)
(k 9 27 0x979420bb25e53c9ca6a0ab19c218308fe2eca510e17619cbd926156ac9113643c8710a13044e4b7060a22568d51a6156294568b71224c8488559426284884bcbb285210d525e52c6995b0fe5144e88f0c12229794327e32c47a7a454b48a09492125bc5bd2f3651b145544ac8888c51aa2753b1114c425e609811636454927e52c529590b621cb19b24ec5bca1a721828a8958fe1424797f1969481a6ae9574ac8a959262292c797f2a258c4794b42c42c9493f57c365131095bc5296915a1c45b9151aa4c460a821e4bc8cb2764e49788f2b24a52706ca2254cbc88f2a22b49e9310d91293051525e42c4ad2713f236314389312954f09d91508aa522362a2849632ec488971821e4a114942c3587f1dc5388a83a93912e1a460a529586089310a4ec349112b4284a502aa5227e558710be564209530f21bcc509491b3049d94934c4d84ac25c6f27e509091362b49a93a908093444be9354a4568b713f4f4ab88514e2c6608d311b53443a5625ebc89dab62569395112744c4d50b26411e0bb5252f0c11fc5b86cad28d86c93a2b43c93b0bb48425e6ca7e0a546c6097d276938568a534c444514c15642ec6989d1aa2dc568710f24853914126a2845b860a22354568ab2643049b45c9506ca4e648b9)))))
(br 139
(br 99
(br 108
(k 9 25 0x414e4419230ab4ac23cc905bd7f4ac578578824fc2ac2bc534942bd132b61535151f0cba722b615d7f246272d3a9e26a8d82ec89a6a1494d54f2364945391e2e25249191b4f4a108d19452423cc9066b486545d14e1ec4a93d05a0e44e89e91a1a43a89c99a24a4e44b87b0fe1044d54f0672ecad93d024a4e7291b2942ecb08ca2922ec510b7afe52c8d9b306653cb28af4ad4102a95723652ca7a92144368a48ba0aaca82d0bb1a43a96d0b33343e8b910a5f4d10b195e0fe19ca093528a729232925793224e2889717226ab08b314e24e5291f2724945d8cd192ac82bcc194f2b29c84a8a12565fc4786b306b8860d3949c2653521656cb48959350a144c8595b2e458cd123e0a14e525236388ad91f09d92335218c4bab217c3d8671665853d24a2745091b256608a485c92b1561a438a6a5643289508f2cc5385ca723943a87d0952142b27292b2464c9d2256aba762e4d497d3265e4d798f2ca5fc4793f29654ca689f93d47c5341cca514d27c9589aa72a7895ada2c63354113d46c4ec9c96356452c4d53912e505131130954ac9e88f2ed11)
(k 9 28 0x344649a12bab19811490fea792312b4ec568aea6a5e5110532ae89911324c915a4e8bb2be2269a95d09d3acb084ea461d43ad1b1114ac1e4a71494ec585694f43245dab61765e4a789b11f14a46d3d276a283c88f8411329e89e9234ecc10538418a71762551f19a2b452979444389a12b6514b087514b4d55924e062928ba9111a658ca793f15e1c49d8ac9821111a49d24aa0814c0fe688a74d44fd5914f4eca497947c93847a825844da421822764d4b889710a2544c9492821f43329eab22e4b289b2fa494a73a4142539491d26a4a7959113445390b909f07d4e45149aa9246c3a52b172508a49aa3340e4950611421427494512a568525211441929085393f29e9c8325215c42857d15b28a4f4959d649c9d0b69922aa184649721442e93d12a5147f12112113a648509d2242c696e29247cba9572e22bc4aab21594843097916e3244e94b302284ae9451594f49598224246c939692c256461d392ec3049902754f14f4e4b91aa2b4132a7a6a13a9e84ea76172b686112a0fe6089d8d6242ca829c9d17221455cb4b2a1722b42493b2a6bb83fada574c914f0ae654359530c24eca10ad14e1429a99a0eb5fcbb09faaa4e4554a78992144a94913933435ab2888ac91b13918290a8212a1fc9f94126a1ac5d853d2b46c265272e2176908592c25f49184ca2226a0fe889452765683f98215a264b93451517924249c8994527a1ca2c611e4e93f5253b12127e4ec509252f2194a292b27a8f85c98d2f24f5590d10a129216d210da1fc3895964427a689352640a12dcd12c24f43492b24a2929a8a70c227452a822aebd88f95927e5f56511f1923449e88fa7e5143f92b3050b))
(br 83
(k 9 27 0x1929797f15e64a5642c1dc4886d2ec4d9555142cd1111510492a921111944ad4522a42ca19551362b49e9255044456903b9b22441dcd32ca5045689b0f29c82852b2fa24c328192542ea26c369415143c8a0a225844b9231a64e4610959665c823ea4a8a48c48d391728184ad413947489a856ab62ae959832c22c29e8579d259472857872aae52c5993f2b62b64950313925e4789593e6c90b13d1694ac568c91d28fa7611f40c8d99927a2727296115e5888f888a7a48c6c9792e25844452b0fe2ec24d1b24a334c11612de2768591f1761dc4ecab236908394af10324a60860a421825d9650c15046289f935048a4a48c65103104244e50851dcd90ad1ca2ecb905d922364ab89da7a246579492961765ca2215a494aa957242254a494b2fa6143b8ad9564ed1f0e534c304b08c91ca26ca486ca6aa2ab2088a6a57c9ca7a264be8889152fa9189f95f0914951b091274444bb149132958919aa514246888e92e44e4c514913f555213ac40c4e4b32d21e4ac8c508a394c296526a2544c827e9e89d2442744f5452fe6098509fa7a6a43c97f5849a89f96756c6685656f4942449c935048992214468a526a9e91e14a4e4610a2a72274a109ca4abe866a366c85d8ad2b68a8609155544e49a8c92c44e46289f1391948a8c915a304b9062ab62b6b08e52729081924fa424fcaa93d1aa5150b04ec9118231aa0857ace2853d16e4946c8b0afa2062144689514a264c09411b22dc9297d5644d8b90c931438e9e94318a9c872a167485293516f514588b72ca3046a97d2362e48a90b4ad27)
(br 87
(br 108
(k 9 31 0x15967c9797929a2ec608d123e1947358c9f93b24e12a728510ae4e42543e932ac94f19a3244f4a10c926a9589594a2b248a8a09cb226d4c69973065b4bc94d54c8f99926a3444914f34e55c6693b132304e091327e244ac9535042644893513448d851594944e426a6892f2722443453d514b9850850ca1122a2a564945c53f282a488f92f2567482de508711921149a8e50fe24c730c1145284368792342089d922314588589a2b085653925e47c499414445cc8993b149324a1852a7214a33893b0a24c888525391d2444b9a5e28a5cc36b3212f5bc8fafa1ca4bc9c9592765f58b12704e4a0a9e4fc4891349d731dc53d3509aae23945652734431a2f29ca264448a94d286142689490e52729e89ea765956105151f4ec9e93954c5cc2ec3692f142504772c250c58c9ca922729a89cb1a9291e2822544ad1116649ca28a124a166b08bc8e525655c48a6a2946483888d11150ca08388a232c9f0b7922a489594947c9d05d85e5644c86725e25447841ac659c25c4fa5627a2085f0fe1632542557311e304508cb0f61fd1f0a12c25dca09650c9246b79ab1455b4ac93d2926cc9f8284bb5ec20c2c48f13e25c528cb25e928aba263b83889904a90619d11182324a48bb122328a29131824ac284c92fa5a4ac8a512e2744c8910f650c6588f1852564aa4e2822444a8b10414e42c565196728a49612fa122634a19651674f41a49956412a9e88217658d111414ac5043f96124e248b19111c4668504913040eaa0942222589a25584d44ad410552ca5e51131a69cbdac615c498a0a5e2dea79230a14f49f88a82aa5648d4512b49c524a089394a24ce90a13251b)
(k 9 27 0x1112721422ec7f15627c6299208d4e49d157654274445391e4325770c911127549055992b687308f153274aba9e0f232448a362ba9d8b0a4e5a4325590c91626085d8b1504274c08a52b2284609412642c42c47294a1744f8b72b224ce90992d2524ac93f06949cd10bb272a2a7a48413b305592d22946283c9622844fc992562769284ca6a142be85588f52427a242b48d225654d490b11e4d11571823288889913e2925093a13f444908b10a53144989f93a10a598e50b103d2ecd13245a4a79591323169a8650b3274958aca7a268cf89d09a2a6bc9655145149f9650e648c389350d1284608b127a8183053d276524488951422c42c5353a51f04895a24646c58d3507f4445a43c8488d25684cafa292b081d49924e559a20f25085096924e2b4bb1413040f28889926a5255918a0c158423c3f8f22ec6694918a0f250a421224845d9621620d265ca1956142a985593e6045983f8b126418a5092256432a7211f1765f4d10bb4d4919591424e5450bca2247c4983492a2c2588452d2264604b305127c939452744f448c9d2922a690832aae2dca189cafa2ae958568b110a2445b8670ca3b848ab227a4e4a485da3e4fc4e91e27a5249594329e27d3524e07f23c4f8a118a24cb316329e40c4793f24e2aa91a360230aea489392b29e2644393f285453240da46c4a85d2444f873159304508c53a515))
(br 91
(k 8 22 0x34c3ad2123e0b32e49d176172a282ecd31944e49927a292484c91213358b2be2c4648bb0ee26c47c26d0b23c42cd12565943289927a514e50651212e462ab216319a234d12428d84a9aa11b284b698b1ca3343f8652b234cb496527a2c446c9928a5846aa8228a1942c89d2362e464982296304454d309d3ac6a860a7a13ab084e8c21322846b11523c6495b19a1424e4ac8a52ec2ec6987712a5884e8b91766285896319a56ca69412424bc9a89e9d6324628b19768da221d63949c85b0ee4f4628d30c147ce9)
(br 79
(br 108
(k 8 24 0x2c20a63fa7e0a697a9e3443996727a1dc1fcab2ee23c5649e9762963454914f27e8f89e8a2a3e23eac9415bc172a791111e564b0ada176928be8689491fca996f16f494399832da0bb4d49296d30652d610ee47d6304d452a8a25c918c91492ac58d392225d8338ae12e3f833ada1e44e94f4ac5bc5fd1f28642c3393d25661d3b0344992ac288244ab12a608b1a9e27a5d8c50ab2845bc1749aac2285410b32824e8398a093a5284e45d22a2949a9252e45049a8c94ac2843943c92b2446084b14f48ce949c5cc9784d4a4972326a08398ce0a65084eb0625ed384ea3e32c2749d87910a4d48f1413054f0a12729e84f4478a60bc444b90f20924e94a0acafe32c9794b2d26345328227a9c9750f22c6608c94942c24797614a0e6a28571962ec7709a9422fa60865a463248893b12255a060971f44189d0ce3143b871182344d3)
(k 9 28 0x6094b4bc7293b27e908652da4aca28d32b213a27e524ac93b1353ac32d271429085092e514958d11a68a864a7a2fe23ca98a52ce50c9392325e634ac96f1824943949e89d1452b2648c147cbb09093a2ac5d98a1a64c96504e82745347cac88f2429f8d31432ec958b08b91769a89e9592ba5a490963172818eb09d1764d4909232764fc9e8850b92fa648274991925984c92e3443ac479422b415c5d84e972608a193f2ac4acd50b913b48455875a56b789f89d1352ed1f0d134d154441a48a9251662b42ec60a42354d085693a264a289098a161444509594d452a82055ab25a4b18b92864ec9598249c9788529a2943594926a494508c50b93ac699413a424c8f8cb1421ac6289910a3444e84ea824d4528c91592eca28488b19a22643c8e9242a48d342c2742424e945276819272ca6447592307a5644d87729e57c2896f4545688511e50c648a524eb18a793b242564529914fc13a648591725e4569631965949083d5c413a5c8c5584265410b793a388b19422b2698751d239539))
(k 9 22 0xb0850a7a24c6091b1364846a92517218249ca291b27a2647493b5542cc9098a1324e84f51124240c509650ea3146c84e873172498a52c4b928a29eb795924a4bc93888a063ac4448aaca3a427a2ad0330a49461d270935841fca98ee6c85c96f2b21d4488b114a3a43b8c519a3c88a93d6641dc979a627e19f444a28ab0961d49d1363a4294d3255390b325e49c5552142c4542e48a8b15c4d10a518a2ac5c8b10e25a44e8c112f1651263643ba9e2769ea221575245ca1625e53c54cd915649c9a94309342d4113d1a63a45c92718a53c2e5152869c8608454eb2cc52afe34e6343f8a79624bc938ab3452b0b9242244265591b2276959931a625e8194509112a2ac88965242242599935244ad7f0d922a24c8889da5634c508b12426889a92b172748cb47c23c5589b13a2c49086ca065a424cc108f222688445492e43446089b172ac8819112420ce3b8b14e4bb058465a6a478b7a5e2b25c92b0e924cbe89eaa60933a4a7a362826084acb085c9a21c4d92faa289d0b912f17223c9f94a5f424d650b12ec9a8552b29c89d853d3b136174c69793425c9591223449c8cb48429a55c5d88f2fa9093547ce5))))))
(br 143
(br 99
(br 106
(k 7 27 0x13f256166a992b276989852ba594bc9713422dca895915945458c48d2b4a42e82dc9512927511304a487d10a13e132959420da3044396d1661dc3488f08542c3f865042ada3a8369321423e9272b2424c9048c9d2cc214c922227c7112b14227c4e9091e43044ad3122a5144545593e14264911146688958c92ea29c4193d0c9524bb)
(br 62
(k 9 32 0x748d92a627eaa9a1302454a6864a6a1429094b0a51570825249d11a2545087119a28c2749f8a8992174a59832be294c79590c249c9d94d3648a8a8aaaa78142a49921a43c8b188d12a749690c95641e8cb8ea16411b4a43c9421fc8a9590d21642394f484264e52aa3b93105bada34c2e8e91325948d8a10b728c8a97213e19220ca122a29c3f89711a4c4684c49b91812be20d29043184484c912140cb29722542ec6491b1a419a5ba92292484a302911a3d89085ba922982065ca42294238310b91a4518530ea524b28cd12ab482dc178a1106234b90f6454b28750a60e24845399224234817a92b88324a12ac04e93e1cc46a626840b2462bca487f106334b28949923c83245ba422082e52122a1d45d05094f484919352d21644b9310fe3b8528b68e26c8988bb0a3364e90c09b226a648e910e1fc4e8712d24ca560e91461e44b85c8c223c4288d13256455877082334d09514c4c28ca07f16e248ea164438b328a0641883a87a2628586d264389211231a4b88790ab18435885165234ac8a30692ec2ecb905316522a5b89a95648c5188f10a2ec9f0af097264859ca1322a25d9452e248c3c9421271fc9193b21664848d45364d1)
(br 172
(k 9 29 0x2b55114653452d3f24a4c4a292712e40cae9352925c49083aaa64fc7f30252c348b894525215ab194b0ad2cc8d07542c484b70692ac2b4a305b92a4c85baba40c1fc973043a20f29895a5249a8c599942c4d49708d1946c945146688254af21621c254ab2965745b8a3206358938ad0b720c364304ad16649c909490ad3445542b53f2bc518e60fe4849708d57509056afe28cae9352924c4c19710ca1ac9083289f95a4c44b89905e20ca992129e07f54cae8710d22990330428c8f01e95a25416e4a8f20d61fc28c4f234174750a323cd127c3643642aa3aa624ecae856a426094516e4d4a4a2a0368514543592928a424438a311a59cc084107a5684fcad29611e8a9032ba1745b84f4b727c5589711528cc10991c4e91670ad262514c29032ba23c419821111825685d27c6c88891a484a70209b20d20fe5685d222688569d25749090a1a20a7a624c92324e2dc348fe534b390329225c3895d24a1ac9a9451b22145148491a15a9099a0cd28a2c89f08220c3649510a424249291d25d86c94a21216e344991562a64f93b2924d4264712ba334818578ab0e24282085d4840b727e23c9f2b46b07f2cc2b4a3051932484a70688fe4381455128a574a49713644a4a517664856890a6a40c51885382144389913023044a498935206b88993325742b4650ad10e514c892320654caea2a25cb28569d20ad4fc9da225240fe3598b0aa15c1e4a720617432965292454438971462645293e13e6c804f27cab87b14635885192268992aa594d10552ecb9)
(br 183
(br 40
(k 8 25 0x4ad45216604c297914a5ac28a146b29114ad4931e57c524689514840fe2754548c29e6492a3b94230545302256b68a5242146888648a558c304b717357c514ad0a552c42d7907714266cd6967302142be8beb3a59453d6d12b514a8a929482849f8b75251515128a6688489f44c4249f9452f254491aaa1925544fd6324260525085a525acafa4e28a1d2a495f16e5e4aa8bb5345fc274a4a5614953cc91d2149174ae94d0ea44cd91093941950b034a522e4a28a51d2444ad1493443a4a88ee11e1d24a951095394528c912b20c208858ee312568d69d88488f0f620c428d315e4a48887f19a54c264b915348c1e44c86625616e48cca999176114b922663cb98752742ec4a93b0ea728b8a7e142908cca06246a88569d22061c4848532f21acb98ad2162143b8752d6254908a129531)
(br 18
(br 91
(k 6 23 0x9897f4a468a5656cb5894a9e6b452d210d1534cf99919163cc28a2ace5745752724a1a2a884789f12e1ec3b8834ec284609d214b4c45d93b4442a2848a89d2294509312222d64449d9234acaea7a17226515)
(k 9 27 0x14e3645c97f2e20e4be8a11ca4ac29ca5109324324688fe1921e43f8b342c14a598a71424e86c92b29629c98891a122eca492113b2965c8e90d934433447942256304988d12643221e4990862842762195d2924792132448c192b18bb10cd78918eebe8309310ee2e4b28989a24845d90a13d514478728654ec4f44ca562564689ea462eabe0ae0f64c8b910a0ba46849d3d27448c4695a27a478af8ee5fc898ab20c4c42647f2da3649d85c8a114e52c519493251109904c95a3d8851421742ac832461394f0830a103a478304c91ec1ecad0c92565283f9561571fc0865691e4ac3d8e5264264508c908f1ac2569094a2421989385d28c98abe27a4fcb69451574c465132324c293b0be20c3495d14a1d4989030ba3448f0ee1ecb38949469189e8472264ec5989d15a0e23942a8bb1422185e166192164990991a25143587710a5c4ad05f2942b42f0992841cce51062b84a4c114a2ec264a110914a3449095a13248d310ad444264528a11562ec44c853243f69c54488883342146528651a24b82648d14e444508ab13a1ca4b82997632e174832760a514cc900cd2330e9f8b89114c49094913f09ea99832966ec1389895124252d5f24e19229c4e9912469d91e2e64fc4fd2316b6ec749515942b45249e992394688bb24e518c693d24a484af9650478e65742192713a728ab03f5ac4289e94b2425247285d55449cc907f2ec1748369d8f08f07e0a6d78a114e0369422140a4af14d2308f6ec23da70152225184191313228a4299213b5fc270a129e15e298b91855fc2e4a32422e88885d1460ec2145324220d2b0bf8fe176889231233643a9a22223240fca10e54c48192129410a4457f2924845089d0ea25c4192306c90b5fc532ac9f))
(br 7
(k 9 31 0x53ca127c20c5086130e3341f8790fe23c23ca348cdd8ab13d55c48d6b13d2124c8478c6146264988f617d174858ab13a284518ad0e40a326415cd9176eb92111e5285285d1a246820c7f04927c2e8a311a172478a10ad256538479768893e574528cd206184ad94b0f24fc3a9b333649c959572d61dc5383f8630ea49c9f92b2d629c2b10928a3d83f87e14285841a7628c5d9922d62929586c94a14a468c993d20c74cbe91e2745ac52976242aa8a295a0ca14a2e93e172294be8d115a518a8aca0a351429c5d89d19a2766caa23443450912b1244f54d48c1423a8710a71424c8608f2142568a508e2a21748f02e91e294a313b3449085d8a327c4ec41a4664abe1572622844196b07b4449492327e4ec8586107b29c5d88d75c4784e0568948ea6093108d212274e519a2e25c8514ad3a41d4a11451745da465a4a4850a420e91d57d15627c2569085c95a2ec518711ca5286c921292688748a51824c817c8d14a14a5541f8e616c2b4af0731dc2b45d95664c2b8a313e8884e8a7932644c092b2962ac818bb172294a484c88f4442752105b1dc2eca307534428c4e8570b65085193e64b4e10627e3f84ed532ba15a9f94b2062ec4446494b58c2b4cd1724789f8e93062e4cc8bb22a29c8993b5ac5ac419a12fa45468a4e1494ec4ecd148448c2648313f0ea3a4819212be56ca895a3953113d2621b21d5491762b4a504e9b22843c93111a3a44c8b91a21d256823cc929c4c46497651b1e0fe4c4a591107f3444f5670a52ce3a8a122a2624e8a8a1629a9089e94f1a2a4848caf14a324158b916652c698a14ac1d43da760c11dc4694607514c2393b1722842545f0f24f869863cc12a248c9093116627ca484c95a3240ccb924a3f8bb20cb7)
(k 8 23 0x256428648508e51314ac5728c595570c92bc5989d0ea55c572162cc5794d2c64a82949589d1a22b92e0b2bae1ec918aec988d03a992478830e61a25d858d91191129525872fa206455bd0b1b0e9d8958e62a2db89ea461815448192522a4859710349c485570b99ca5248192714aa294d0a4a563953157c25628c648ae8894f068b2a20c48c5d053284988b909d29428c7515f0a65d8a4a2a07314d0b0e92124c51304e9462e450883292146268bb4444eca70952ac9f02f07e53cb18c911e2ec270698be28a4f49d8b995eaf87284e11acd99321627e19295ad61caab8aa8d113f4f49891e192c791108f2562c85084711e418478a32ec1466c90b1760ac2f0a303d992538e511e08d3642f0992e4324a105b29423d0b15627a5d87e11e444178889a242c9f69c166508508721742491133a194a796919a0ae274c908d304275150bb2942741d52b222514418e52644acb90bb3a4b7))))
(br 40
(k 9 26 0x4ac9d999312284172a6b22424a883fada15d4a54515d5e42e4e914d3645e46513f0ca9282852b1724243293f12b4449290b5242544e8a50b953c1b47515a5448192107f39474a6215e1b2508e50f61841fcb7099254358a31212624a44a94a2b4771212622741b49929218c5c8d94542224c8a30d6254bc90910b284648aa8952428a88595a16ea29a209d324bc90908719227c4194219a4c8e906488f4a4529792e248c4fd5119a554d90959924fc8497911a26474927246a68651652a24a52504ea923651513f1b227c25483444524859a20d20a54ec6b27e56b0aa8a8a4296327e2d67485d1a227e908b72aa4ac0c21cd2912a304748ad5b42140da94b023a5b72260615244e95127e848a4a2229e604a2a2a0734a4c0a4627e9289f8ea2925154d14515a2dc3a8a53342cea2a4e25642c4a52108f61c6055109d34c39854c9d4547481f8bfa4e53c58c8f3642dccd08f22a48466a7e9d90366c4ac2eac295b10a508b915a1429485c9d22566c894aa228a9389192166cbb)
(br 152
(k 0 0 0x0)
(br 194
(k 9 23 0x18227c184c9274b687319a2943b8790832648886689d2561325284e9093049392111a12720ca131e27ca71211063043054f22649c4fa2a13274850825494906265630af8274acc10539321e84793e27e0ba50ae227469c8589d07927ca51095544ec6089f54419a4783690621c4f86914a274c9041394d909f0952224d48a8cd1ac649a22ba5a49a97129a06331eb18e9192394ad89721227d490ca21c31eb189f16e194208e5226468ab91324e6884aaaa1429084d55f27aa883356327a9189d2ec222142688d24841545d8d11ca27a1a4c12341066c8990d92ecbc99a142132669921e42cc4c8508bb0ee6c94a1b28aa922943d84510e2924c8651ca52c8a9212a23043fada0cd4ac3f86527a332688c11928585283348d0cd264348a53643b9214ec2ec3243f93249468a262224f44f8a31820b4929212762345d86d0f2294ad1111111494ac3ba762b4909711825e47494e24652c4fcc112e182a889097644c9d12113216e5fcc785d256494aa982344a6890a6a9384c86511e4848587908364c5b8e51a229428cc91512b41294f4939323f85b8a895a2429599a14aae83586c9424384197616b3049d42425)
(k 8 23 0x9a9b2194ab903163494749551824448494d1a74ec908418c92124449097114a3953f11115f394a7163061325490c914e1926ca2a0a13242762798f16e15c2545090e25d4f1091d42393a13a3266c8b72161ac5393e09d484889092e660c4855f24e4d44a5451874ec1cc69a1627d2b08d8c913e5a44e8cd4d4468a50822e4849112924a4bb1090b18bb24e21295ad623c5c4b70c92364fcabb322124a83493e40ca1047a4e192948e5256212c08e91815c42e95116b2524b915206608728a12e22548189d342388cc92948c192b191327e4ec949272d21e4748694d4292ab96327e49c818aba6a2647296929463c424c916e48c9d92b4453d07292b254424509761ca608c910a0ea255150bb18245521095942668b912b19227c349321662ac5da8a444d1))))))))
(br 91
(k 9 31 0x4f9290ba11e6489d324b694f2763348a92729a4c43b87912e55c56a561841dc95a36252a28a510922a52c135452ae46c99059082ae82649f1761849e9592622946696712e34cab90928a46c47a921929a85295107914a252608c5254e90a7a924c413a28d4922a4f49389491b4243c84a93213e8881751b2ed2b1b95144244b91e09274827c8f2562748da6a11e648ad28452cad88309746cab94d11b4f4a88ad0af12e2b8c11294c4aa89491e3a4b11090790ca42452899182518a112e2b4b909092e1820932746292e4c40fe60a4e12d2b07a2560ee948ea1153045b0861325688519a19a6484ca925984a90b18a2cc4e8599423242185b0fe2ecac9513540959465c88f24c0381f08f2bcb1967028c5d07221c46972264568950651249a8a28ae1d49e88f1fc32461056a8a6685bd2b25c2bcb381ad2b2e43a8579820ed5716f2ba59c1fd2149c2141d56f16f49c9e8cd42c06134c2a92712e5c962262212a298f13e59c5892b0a1324bb0a2a561dc8a9a714f4f43a8978ba176af84bd2b0ee34ea4a422562ed3512b2b44d4cb24e8d86092b1090f22562c8771421426494659c3a95724e6a9a20f2264304e914a13a6492110a2c43a4324324c115a5754514a2c4959210979924e8988d14ed6f08f49c27c2884e9324ec528c91d24ac4c52142452c664a29a61626889f2ba32493827d6f48414a989d214e27456927424194c113112e4241e8c114b4849a9465c82c6698af12e2ec595276149a9491921a6988a5a8a42434cb90938b9304428971762765893529234c98b622464ec604c12e227cc895125e08d304c892b2e2a294915d1825c90914913a3a5315bc27449d311f449c608b12f25245ca420ee146909510b12ec6085b12f1fc579272124c49a85294895884a922129e8cb2525944f4979621624c96d12930453d271634d44254546ce5)
(br 87
(br 147
(k 7 17 0x26240c68a8a39459cab27e2062fa55ac62d2958b79451313445152b1cc3a49aa7615613b5bcc92f253d212ca1594c4b38d95ac5f4b493a15614e9f89d24256498a1227e27ea687d2fa5e48191529e5149aa3627a1caae9a12fa5b4b48ad0a22ba182728ad4fc9084fcbf982ac8c89811ca46d451594c529)
(br 83
(k 7 20 0x142958a31960f4478992065544a4c11622523a89110632427447a420af9494ac3a97d2064a96b26a3351b09d2b24fc1587b12113a4d51b1044ac818ca091514aa89d10348c9a8cb06523c0ca47a7e212614b385099a4d51b12b57c4ad3b2cc1542089912227e4789d17640ce5)
(br 59
(k 9 25 0x11b18a4b88d976979351cacb8a311b17654ca296f40c28d3f3361569d9232e628ab18d32be1fc5146085648f12f2ac51535644328ad09e9352c6479ca28a2a29aa461cab282ea4253c4d4c585d9565153124a2462a68d8e54fc30a5f49511b5bc3299b2626fc66d4524659466a56ab8569a24849293d2923344295555c23cc91ca1a2698ab14611b28a4aa562cc2c5032762b8176b794f25c9f05155512a324344bb1ca5f492aae4ec4f8b3206d386c8439a20fe9583a44711a5693f1a614a2b84b068aa65149a84b2b223cb5abe39853c9713e1cc428bb4a41ec4f4559574bc898192c58b88e69795515658ccd8a9a56a283d8ae25e918a994525e27c898d34d45155f1454ec5744bd451624845d95129253c6996324694834553156b593f10927a22254495b0a2f29089eade1a2a48b594966c928a28aea5e9482ba7e37a1a2b1a6a8d82a64a8c9246ab891565670468a50c107a4a8a89222d6d39652461a26484291b484bb1460d1262544978e92ec9f8a30e22942691e2ea3988d8ae0bb0e223c3a92a2442884a93226a2ecd10f2324b107d17669c9188f15a2145183d4a44bc9f15709f8e61925d91e5ac3d8a30ae4ece50ab956068a6a5d4bb54cb393f20627d591660e917628c95276564424912aa3242525193e2ccc507291e254889492a612a958b191b2cc4bc958a292a398d31560f655c5192525232559159159345350399462ac9f36577)
(br 67
(k 9 25 0x40d850fa3444f93b0488b32e240ccda364ec2456309d2b49183695d13a648959760bb58c6692115a9a86c8c939458c2ed2f3444face1031d253c5d8fe365590a98fa1422e99b04e95d1562146686d20639468ad6b38b5ab22363f8b58951ca345a72c628c47a7e12b27c6286c92a23ca283b145244648ad0c29154fc3247d0da4e8479760574ac1da360c527c2ecd15642ba5889d12e2b4514bb3942c42c4c90c93445d836a36514ac8e940c4f49088d1ca4ac4c89128a3449795f2362b481966bb8389290b346c934a4558c53362b43f8930760ab5fd3b0711b2214cd8a2a2a335631292cc0562fe9487f14c2d8ae69c2ac7b0d11ca1629191e156898918429631623944ba52a7855ace12a1ca2b4a89492422cc4ba523356b059a8aaf86489f22a4e8484c92b28192f09d25e5db0e1324d41541b53f0422ec6c8750934ac508913441bc4993546c10a28ace10a4e86c83a9a23e83a4952ac4ac6887d09524c14c688934fc5589e04ea6a48911058aa64849589d10a5d84a8a213a2ec6f0910f42547d1261d84e89311e0a2274bb14f1f4ae890b0a72819a5dcae9672faa98970ad2ecd156557)
(k 9 23 0xe514d4ac57d1b2f20ea1cc84879092688911424949a8cb0ea568bc83ea8a8d84b04f3946144891ea98689150951cd2116b5542a69a884a563949293f246b383d87f11e09e4883b10a12cac9560429a2a98c50ca2a25dd3f2562945252114248c9293522a0d154c74a8a334c912b1ca4946c8731924fcc99350794549d0c392a26461cd112f12b1a2b387b04eace72ade386b588f0b11763451b12b12f16222668a365641ccab37e106138e50952744789284ea562b848b361ca0553944f4952b21bd912ca11a328418e61b265aa6ab81753b13b5949487324246c9596705892a2ac628755ac368834fc5ac61ca98a9ade9793f6cc54c9791b18a24c379661265244bd5118223c4e9212628186898712b073252b391506524ce39b713ab79130732ac8193f27c32c27c4789f88644d932fe27aab8218753444a5db15360c1a29fb5609f53c689a63761ca478cb30655d9b16f1291bd6b09f13a484b5a0646c24a4782b9ca27c9096b0d945424d1b06f2c4629220ca5d8a789f1ca344908bf96b4c45990314f0fac18b5b662a627cc1b362d69d88327e958598499221f423c5d2ae4a41756f10616213a329ca07d2448187507d394950849a2274908952ec274608e530e264908a11a24d48193e97b2e1761d23e853c48929254959b20fa27894a420913446d236156128a2a062565984f8bb6544ac688760c1364e50250a14449d1951761c4488752c40f2258911761d4c55dc97)))))
(br 79
(br 147
(k 7 16 0x2ecb90973445689e94a0aaac872afa1caa28ab18a0b926aac894b4230a4d4d1364424d50c913d24423c4ca624e89f92b29a4ec4792113105d4fc4fd030fe5141d4d15641fd9313123d5f2ca4fcb394f2964ac2e8d5276c78ac92e608be9250c90de4e874a762644b85513d256848749291323a8c89b214d484364c912e2e44c85d3044ec3656f344a313b1823446a8a113140ccb)
(k 9 29 0x13d3449097626a34db713262c8992329e4ec4ac3456f2443046892a2b44cac61b26994f0754fc9d84c98a176544d5206182559463446ab26284598ab1724a43c90b2564eca78730b912b0ca22a4448190b32e5a46ca7e4e82747322a628d115f28a5d94654c87103103364ae90b0ea156628478751cc146b19761e4a989e26a27a8190b28a3148893b156e7812b3146989d1b22ecac97328d7721660ca9b4e12116f40c2784729e314db9a33065ccc989d5dc9d9531a69785d8c3b0a1a24fd2b142444e78ad0c51cca9afe09110e5648a8528871a6628ad0d622a4e842a1660ca315c28cb18fe1454bc4254927a05c2395926a0acc9872a7e27469ace1a240ccb05d89a4a4354550f22758724240c4a4d91ca10925213a90b0ec28155872063e898ab242ca987310b4fc5090e304db96f1a612c52a9624c1a253c9e8858754ac930c534c4e8508c14a452ca789d242528a5a224d4ac99b068d2b5bd7f14b306818ab18d13a2e4559252525c4db9ab30e5bcc7868afe2da274ba9292ba5a4b29873566ccc7903146958b7b3625685820cbe9726142ecab0932745c4d50a14a42748194a26452d110a28d1132b795334d2f055a5e9ab2e1111933648aa9e344a98a29592ec34d7f5dc45428c5c86914a498c52ee2844acbf9b22ac2fea593a9d8bb85fcd914c628bf9a661c858858ab2564d4498912223446a92528c2ee294a31d41d45c8c544c24db7094946326564948d1172cb83a8c60a33146885617264d0b151256252c2945364252bf8519b264c628949a626a7289a9d89e8a52564ea7e1763141a6354911a2284609112769794f2b24fd6717f206484988691d2344194a314242cbb9551aa2accb25c1a61a752c34c50a8a4d44998527697a561854ac514d326a9e80a14c49aa569793d40c1948191e25e0623044291e2acad09587e0c123d3b21648c4447f2ce4f4908a14fc4ac5dd032124ec7713d32ca7))
(k 9 25 0x648b7a7a21249c9ea365cc4a4555350bb614951291092fa2e4949212cc4111118524627a8d9661d25d825448a6ab9b360910e659afe30a1320fe649664c40e8bb5244f4122ac9921d4325092764c446d5513d49c5f49e9291929a8564911324d49d9275fc49d73129485a90ab13a3045895a0622964b84b9822549489d0762e47d0ac2cade4a46694b1852424251b08d92a3349d89e398508c12ec5344e8c10fa698329462b412a398ab16719a49d1b16f5147709f9271cca58cd0cd25c5bcbb1a60e65184aa422b4631270bb2523e888ade4843d94b093b0a52c6493528a8d83d89a0d86086507d60c0caa48762b4471571a628a1cd1b15a1ec1663e8fe26293b361292cc909b334263c0ed7d13f2ac4241d8cd46ca282e8ab8e649d351922b46d111111305650951769189893b146284428cd12e324488b924d2b095935177544b2a8a0c9195591596145644124e5a45884f5593044ac8da421d24d4ad09f859972958ad12623c4a856a8a182208569d2242304774c503065192074949210992c430a399912ca55c5d90331e6083289e9824c48f05d2fa2943b84a12f0ec328820ca4246493a2125151b0c12e41629494917d514989211852de4849d0731264c43f8872ce20c128909310ec0e8651322424e8d905d304589725952b0a584b2ae40c9388f2365889911b30411d09039926276b794a4d4ad13d1822b4cb0989214ac478410ea36448447132614a89650ee3a4658fa7282646985993d252444349453044245d246958b9176324d5)))))
(br 147
(br 99
(br 108
(k 9 31 0x3944f4b394f12b42c1fc4129e0ea579392643488f254174c8a7629eec828af227c394e92c21463955d09f1b41f46f15f27e5bc5915d0b2254378752c24683e86f14d294bc9610991b49d0e92f25853508313292a820510fa2143794f1845299a1e42bc5983a9ca388668e5614184c916f272274468a5212454be94d24a4d458d590622ecb909e92b246494a795b2fe2ec3244f13ecd85d884a825f43c89d22653c5752524645464823d3d4a4a2ade0de1468491b10923c590531674f58504315d495391892821448a92924612a4f9452b63245f4a0b362829c89c89f24653d5d4fc27acd9852de8181d86043b4a4bc9414d4534a795d1d24e44ed852c22ec6489b1f4a11411232b22c69f8aaace419032560830e60a2bf8a329e2744b8de26420d2312b0fd6b04a906554348510b22e43d1832b627eb18a72165f4555232062585544e90314caf94b2764f43c88d14e59c1f92b02994f1bc8f27c2b2c29c12fe1b4a09450a25843a8ba0da574b39030f64acab94f0ea4ec4d9b10594943c915296534a2959324234514899321249d95529a28a148590e21e4538751d22e423561256504e530413f264a093511e46ce5037a824d55507f584428b90b22ec518a114127c2ed6904b0af394598bb1428481fca789f15e4f5414acd1)
(k 9 29 0x56ab62b64fc8f29e27c4fcb394f166b79426c4c28508f23ac6aa7a11b284772b24c43f83244a8d530a4d53d26448c7101925094d2aa254aca122b44d89f2d648d3d2964c42348493a256275411ca608284ac9551929e8a09ca5142853926a1454f5230e29d8585852fa52c9f87d32a294b49592da29e6495d21227ca087f48409ea79310fe1ecb296d2ba27c7284395a5c8274484e54a4578751321fc36895256504ab90a14529a5d48d9592962fe9a8aba624255b0b788f30a46ca112a394ab9352b24c53d13e5d829e90890b225e4c92d25845d890b1a242989131315549e890a822824c4991212763252b4545a42645692b2aa1762bc64c7f236af9612468a84ca761ac5c95913f5943c9093444249085289909da422aea09a22422ed6f1dc2ec358a514e1fc4b89d1bc2b4c101d53b3445b1212e42766887f2ca2648528a0c91823953b28a2ec4c9414a42ec49509252484538c127c4ec2b44f864a7e9e92529a55ca591513f514db889a8213d4fc9916f2be4f44c9572fa1e48a945192958b90c94d4256af8a091e4d49189f484a109f9094ad3142c1d44d4bb31e4948495929a0975bc47a7a2729f83c91b4a44948aa761764545553b1464f8aba9e0a1324af0a74c44c41dc304af4549494d1762e49195b1fc3889495912a305413a406f2ec9cab62b66887f2562be6498f2fe5943c89ea3613ca789f1822bd03))
(br 129
(k 7 22 0x56c4954115a2b69a89293a14e5893129e26a2ec6c8755042bc588955a45049946c9d8b0a4614e4e84a8af4c45a5452be9e86c9722366284acd917658caf8c5048c8f5bce91724c4a793e1b26483c9a217689857829c6caca9f88f25e57c988aca7a69c2bd4512527ca79134e4908d5)
(br 83
(k 8 26 0x14542c1942dd2b13b42c6593e256928859314d42ae85b0624a9c85bc8d8eebc85d8a08d93056509093e94890ab60aaac2514c68b71424eca093e04e93e848c924a55caf87729a2bcb5935262958989aa2828d864a5227e74827e488bb1964f8d528a4a457a722c53d09791b10905e6c922604948b113f5044f53118d1d2508595555fc424650412523224253d18a2c498a720ee18264a421223041825053d3645b92127c84956122aa95f29a52c4a8c92fa42ca28b7a366143e8eb1aa2e4244c507f2c442d310af45452d214ac272209965984f89d23628c6687f17616c578aba6a13e6585c90a594ad057c9117223674ac25649c92f0a52ce6a4568b728a2ed4116142c1841bd4126a2829f8b0a722c24fa7611b5045145153d3a49c92916156c2dc8f6040995bcbf95f27e2451b11e5888589484fac29da4213d4a4a09824c43246085915a6584888f13232c9c979176594a28b12bce5)
(k 9 25 0x48423c42d21214a093122a1dc55c729a23a46084f52f11e46cb10cd314304749312124a49097611b28a3b92913a9a88d89f12113e948849a23545c87596612a6285e41469ca52908c1176256849451723249d2842421629c8672744293d0ca5646a945236324848772ba3447481fcc93946699659c648b12b26146095d0ee2ec26272a46494628a14f4be8c08c189c95953cb087b14f5042b53b302908c0a7a12a4c82753f42498a5206493e2553d4ac4a54514146c2c49ea6a0ad4846295911e514608992cc314e91092ca57c9193f26a514ac967276236a09a2069484344792764f48d94517f4d4b483496214227c68a7e24426a6893218a4ec4e93528a10c588bb2264f4aa9921a2958608b11224ec5089a97674a2a13d13d59d6f2560d14254d16253c2865551b2ce274ae959504212b791e2cebc83452351449539139162534a296d5f45049289116227a19d1b4d40a12cc504d15bc46895a362c4a2aca11e2ac8d92b1a25b4a694513f04fa829595928a4e43448f1629e89e88f0e25749c92508a2344eb1a1414d579022a72c28588a11a2b28b1895a362344acab2f23bac213546c4a94516623ca189aab226a6492b45446c9a94513d13e959d20b34fc27c58d4326a60c219422c45d939282948a79612ca1c45892f13a0c1192acaf20ca9c860a46302a68b7a761562750909d504504750a528a48d7d1614d44f4a08b14a4e5364af))))
(br 151
(br 91
(k 9 34 0xb929e1dc24c5c9111d6214578774ac504c296d29e5245286990942c284870c11dc29253cb99092ce9597116d3245f4b9272256a0a424952902ec7591110e28c9da5653c524a7941315292ca1d6498d314eae84449d10e314858ca0a12547591e0b94a4859aa182ab86494f31a5c55109f1d64453508f15e5444ac9d26a588958a0a928d89089ca525255b04c84fa8a30a3250916255c5ed1b0a116221c648e93ad2b11e9e8a4a9e1944d84332a264919252265145293121256c5953d2724e88315a4d427275a2227ac788898a16524a214eb29e13a2a93552c6487704ea226089589093d256514972269d8a70b1334859732cc524484a5a161092ecc929e514b295b0f22640aa478bb2c464cb912b194d112923625246c588bb11b30446d210c95247481d9a22523292611e4f49495e13a4c4484c92142c4909720b4972274a096527a948772ba55c329451215453b0a5869a524986890a554ab8484b92de51460a5648c3b8bb42ce5)
(k 9 25 0x368a11772ce334c18970e646c32448a12324d116746c398650d13348885092e0ee588c115a28a494a096b2ee3ac84931286524c79d25d8344ab2125f4a29250e62cc9888f15a3f84b9260eea784f8729624e8a28ad29c236444aab0a0eea7873315511490431530472864bb0e5ec2ed4513b57c4245753f28a2ed671650d6bb8e513b5252b0bb2ca56890ae62562222c4951661fca28e51dc5cd3111153c27c3f8c1262274498b14942924aa36242212598e52224c49294e948688e5292484a284c49083e9a21cc772ecc6868b060fe0c9344bb12611c3998d13ab78688ce0d12ec8d8ca242538ad2e649495aae16261c888d10c3a225d8b7a562a6918c50a993b2da5a433b0e5148996f2ac398274a9a2262c9d8bb28ab38444bb5dc28a9c84ea2212e8493518aab85984f9562752508f103444a71450bb4245dc9d19724c294a294e2ba648b126a28a68a361a113a514a12d22126093114146cb893929e27e575111415245d8b11ca94a7a1115742988711b4f4514772f61cc2ce64a1294884a465b48888f29a5549c84b8a74ec48d531095244ad1b5bc25ccd09344c08a4a9762269a94f09f12e6982589155c27a2ec2496744c479772da1f49d85f55153cb98479d22ac3985453d176849412522129594914e7282ec951462c44889919a24c2ec8707d1264b88f344d9))
(br 108
(k 9 36 0x2c6654c296d2be634ab8bab582ea4a2d6d98c92ba52d2b29a282304832b654413228a18885296648974a41728581b0ba544188960648a299a2fa5664ca5af610b4ac3e94d2a2724c99251252144b95d1bc294214a11823448493e5540c2575094f42cc524c919a8a84953b0e29c85144c992a78bd89f29a2547294921253caa97119a4e468afa04156d8f015d3b2725549e8b329a55c2deb18fe2de212df9772526ac6b13b29c8aa56544c79534440e2949154d4264a0951135324bb895182344889711ca42d130cd1ca0a129627437aca4f52b0afa568a8bda6a8d86091556429c53c59545332344ba9252aa5852b21210a3284288d14a3045084ad0927a30820c57859ad6959934a428cb594eae8cc8655442e44c95113e5c429ca13a42ba3449a9852e239593216ab828c2deb1a5655d110ac8e2b08959422765385752b4a44f55105394274a72172284958888fe1666085994e132648b79a242d150a70954551b0468419425653914e344aa93528a24a848aaa16272a88544a714621432959324444a533523)
(br 133
(k 8 23 0x90ada484b08b097252d291325042e9091a2544bea92192668a8a462928a8a49295641a25f48a8ad1822ce4c9234aca89550ad93d2c250951212648a8941214324cd085564ab88aaeab28b59492b22646096527a5058f1454d448d130d11592e484a6214a2ce252648e638695894b461291cd6306f55410a539ca18d3245293e31a29cb39b522a22a958ba242c78729552ce9a8648ad8509924c4a4a426d4634a51b54d44ac608429922643b89b4a475149095992334a12a255c688a8a2a59ca695506f424a0959594214a595726a16c5083052b594328411364e84c53544d3b)
(br 138
(k 9 28 0x1bd4f0b92744ad950fa172b08b8ab24f42ca2a869182a7a525549e9410c95242753913229e748198af1044847d13b5646883e972b78192b689928c4acc116f2b45bcb91842426499a12a524a0a8a13b53d351491452be5ac5156f19a5b43ea564d4ac95327a358a48a49571970b94ec60a222769094119763c9d09d12c74860ab23449aa620de2bd1b12916b0b92a24a4cba46a7941095a46574a596b27a5846897f2e68882887d1a24e4a095955434e9198f2e654ca5ade256a495f12b0af324cd1572be988fe04ca769587727a5c4b094111e3543a83695a5444a89d8b92b24f44a9821749a82749948c0c69d875106174c79412c25c44793524627ca113913266895a8a2922cc4c58f3a455c8889d2922569d9922928d94e2921492be5182645395a10a6487e2742081cd3119421d4f0c9344aaa762721ad5315720c63c4ec3a9922149c96513957c4ed552e22bea495723c3fab6142324a293d2ba2e29a9590b94c457874aca504608649a246d13)
(k 9 29 0x5793b28255c47b2e5ac5cd7d21250992214a4a526ccaa93129616152cae88f2365546489da12889570988c910659475a5246d6b282564a693529c15d304c8a525c4a09350a21c4b193110946d250ad23655c4f89d93aa88a785d0c255cae96d053a525752b1a24d4988fe0a7524a795b2369088895528a5cc13a485491492e4d98539823a44940cd2b3242746d030a56515d71061a61214eca752c485590a74252909d14b1e4b99cf2c65b4748d359c3fade12b1251bd6f15e4845287f13e4e4ad88f26a544292948a11923a42d9412da56490945094a568495103f56ca694e5d46b0b092b1824f43b89d96b14a509b30ad5944c8e915b256648b58fe2968d8b895b1321fc989452c6262928e927aa485252b2ca2366489613b29d352b29495757c4951311326a534ac95f63c52c8d864a52a98256106539675bc8994f15e5083d0e61fcac8b98a75442b2948ee2cad28d114f0a515910a53a7a8884eb1e2ca57ca2853a723944a9db3267144796d26a564a88e94ec2e45095131e5355d2ae918cd)))))))))))
(br 100
(br 107
(br 119
(k 9 38 0x770fe9eaae2952515e304509592765149a89ea922249084988496e3044e5430b74942795312b27607a8495d2bc50d4b0932a64fc758ab1cc22ca70579374247f0b70a13052f14311293a5209daa65949e977224c09672124fcaf0c620ca193714e9483022e45b8a713727caf4a4278671065cca8a72286908a98e616e308958fe56ca3853982244bd95710a4bd110a98eb24e9ea2e212b184249092514a49caf09e51c8b8871021163987925e24e2bc458a50de4bc8b8b910e24c2bc9f2c64fc9d081264274910ce08b95e4f8fe04993e2643ca722049782b0c25b893a9625e2bc5b87f15627c9f8871322444986329cc509333429c9387f15308514cab31c04f54c9597110657850a5e18f4a4c119a22c488852ae27618c958bb8732ae6b4cda8624c53c499734bc10a22d3b2ee1dc9385709e1ccaf48449d6b09f252a384ed2131cf71212a231c5685d4a986b31229c3f9712ca564a69390ee2844188b3264443995f2fe19c9faa2174b5927172578c140c1c130a92857a4e4e8a127644415a848b24d513)
(br 99
(k 9 28 0x172518a52362643782765c9461049d13a5795123651c388690ee264831420af4ec419821252744313609ca8e4ec4193a438a984a4b91ec2b8c24444ec528410c22044c91114212c348d50ae1bca98c10a63a827c419ee55cb991114a10c4d96b24e4547f0a992b3dc7315710e56c3f8570ea2a2a38c12b246d0307f09f0754ecf724a26c6322613e2748d93929244c525152229e84dcaf2e652c9f92722a18cb594720620430426c7b28c8891b2261a4428a510e6c888826e51d0313e4f47b05f22c4d97f31e9d84fae6354398572364fca709d10e2945bc8124213a2789f9ee13a4f89b1792ca5683544ca7e2084e8832bc5447b8e2077295110a31062bd150f7042ade4e83f09e0d213aa988b2bc524d513e1065bcb187313f28c15d131534ec339b25089d94e5585595327a22ccb9830fe1535243c86b13d2743e88f2bc38813e6c9424853908f56cac85094a2e4284c111512b27cbb96322654c52a221562b45c87f51c2acd508b27a5bcaf91b3064ec6a8508d513e4192526e4aca394e8b83b89d1160f713e5587509f27452a920ab0cea494b22e49ca8935135275211150f64784f8852ae10a9d95a28a4dc5c8af9210b61a455916848b78508e618cd909910a13e568771fc1fc8484f1b25249b0319421ac28473304284a710944d0b)
(br 129
(k 9 32 0x17709db366b4ac8813166fd372aea891717246c9392b48419609b0f69b9692a25795709d28c5395907b2e49f84851718c57c875dc4985244ed771161fcb887326a304d6a9e348570e61245246d2da314c08590e23061eca10a11121e4389112e44384849d15adf89d94e16d544c1088a2ebca6e12b5253f15f0c1274629025649f0578cb2764fa8a292b582ba368a845492a92b2819a126314be93514a4dca313aa4a5653453d1b0eb2b4609512b25148992722ea3813e4dca288b93a63c9db7e8a96b2a22945395b13551c2be909352ce4aca892522649cad98b2d6585ad4e44ac22e628650e61fca895f4948891b26a21ca29b2073172244b494b2e2514aca2a494525212ce55ca79792b649c8d818a2451127652cb793929a5744ea6e2969095929e514b08a10c556c484c109f2e5171112723656502146093e9b93f26a2b4ab91b5444dc2929b9114eca594d27255c8994526a46c938f61652e56b1152423046c9271dd8901224f9392d28a96b2ca55ca28752c2554a686f132958cb23649c4d95113a6a83649298a5445c92128a21cad9351822b553)
(br 79
(br 139
(k 7 23 0xbd9126ac3e8832ac365371361ccaf1020e6908a9b0e1071b244caf18ab182bcd91722b53f0b615e4fc3986b19623c8b2961565bc6ad3f22663493857a7a5e49d0ab15a4454713524caa93d256444318ab2c628418c8508f2451527e4949392f2a61cc899d61154449292708f26e908eb28a6089089d05593750cc18932966c93b29c4846c92f27632d0b)
(br 137
(k 5 13 0x2453d2a2494c522a2a24585926e4d53f21630475881)
(br 144
(k 9 25 0x2783d82744f11e35887102244a304f20ca182e69789e2b8578a32245294909226c4387d1961e4a982b23587d272294891360bcc08492bd291220c808919666d852c660c9a9512b22dcb69814a4a30f42a60f651a523f806d0b61dca187f14a4495f28c60a5241cc089118c1724e8ad116304488e61531071534dc731534ec585391510e61e42d8c11d697a522449310a029946b182ee64cb1946b7a9e0575dceb050b7e66c930fe225371262e44799f14261ca597b2b23acb9abe59c28c5bd4f14226cbf8492ce5f4aa9374fc4ac731061854dcb19972e653cbd824d5f4ac7594b2b2a18af849a528382046b2ad1508312928caa894ac6534a182ba5e2ad2713724e4ec9794e0732a624ca1a96858524a30a4a6e10a4e52f1370acbb8398f626ec08b996341c3ac4597313c8a95e056284ad14e1832e6979632ac524538459d69f84ad4329a0aa979822aa50d270a11568581061dcaf1ec5c84195622cc986b2e610660841949115115274af0b90f46088f1492ac122a48ee122a885c90215642842a6e518a195a055274628af106a9850cc129c22a5c8c114e2b4934ecf7)
(k 9 33 0x9393712652c7b84dd4928cbc851a2226e319392e23ad632ce4f44199f2e6284ac9871262527b85653b41c28d7b14550ca592745458d53151494978a706d36424c2969293b0d96bca795928a534a31251cc13cbbb321468489e93b09e7589291624a41cb9a6a2923f8f714e5b458c06353cb69463049c8a70a33dd3b0e657caa93d454212444448d94bc4955d10a4d4458f70fe4e4b691550c5eca5959292444a18564a98811945096d13613c7b8d92965248aa522ad3707bac61b2848af16d2844a5150e64bc1567b95527a5bca3ae629c4954349d3f0d90d904987354caf8b88a15bca3963424a58499462dc364810812e64eceb4a43dca70c541c28d4910a22442458549274292628a710a2e49116509d0911aa5c89b2ca174428a118114255a9229c56989081055274329390f2225290af5c4102c096e19360569057a525a4a58eb2e2554714541814a4a11025cc3489d04c8b29424f5092ba26c349b2244aa9452760e28a90729a224c111513b0fe949371aa15e9f8332e618c22a5c824cb918a2ba4e4ca9129487303ca526a9090da264a310a15e4e4910979432765791512235439a7a14a2e4ad09494a6c84fcb1ade364b896529a4d4bd967036424458572ac1721e43b9a310a519672aa534b993d17b4bcb70731d62ac4296326ea98575291563149b85330254c5ba8e252608bb94e8882846ca1250c9aa4e958938910a11561e43049310a13aa489b0cf9ee4587b922156304634ac9294b2b25450b))))
(k 9 31 0x24cab8b0849a224244551b2ce55c9389d0660fe3184098a3545386f2dca18871b23dc28d3f0f75cc1fd630e609124c948ad13a52c8d8f754c54cbb91134e28c50c6f0a99ee3d8871aa0cc2b88124e29c5b9562564ec66c949d632c479432b63367b8672ce52d5f09d02f4ed7717729cd78731eccf894b1e21c0af4dcf70af3acb194b1363055327e0a32dd272362861570f623caf35e1845695b2ce4fca189154c498a713a334518b72ac13a4fd5307d2125b447a5e24428c3d8a12e42e45688b0b90fa284319811161a4a99ee4989faae1fc15aa999615a4d8cd097a526084bc499465b85dd3b0de1cc8385f0fe55c7b92707b2ac9f88745408928d2f1561fc4885b93a5390215e15e2dc369ad3121dcad9672de1bc318832a61cc4d8f61fc9f84dc95916454949272861ac5395b2fe5bcab19b27e1cc930b74bcc5484b58a794309310e3dcc199f0a68be6a92716e1d6292b28fe12649d4f2865195314f1bd4712712f08349c5c87f0a75fc4296f2c61dc29ccb14a53c47860936334284b704acab3dd5304e9ee4987b8cd18d211b2859131770a997752c5591115e11e292a1a7e11e286a997725614c659b2136b19472160bba868a8532c63147589b29e2bc659534845b9160eb2749f8b93543acbbade10232c5c8ad1364d48a94f256554a68c528e5149e8b715e44c9c94349c3ad2f0b78730862144892113a26caf1d61568a87f0c620c2bccb09795649844c65a729394b0af3040d28a95a16b2ad6312735444cb715351c13a93a163b81a4bb8c10732bc8b2de1724e84598a51c9786592554c50d2146d17)))))
(br 117
(br 99
(k 9 28 0x410818a3a223f9451515bcad147043a2e5783f9565082bca107f2b4389130a1215370568fe4083aab60a10a1354568ab45cb30ad09b059264908fe204570691171561bc2a8871fc611230b31fc5787b0ae2b48990713e5b8458ca86116e4ec4795a3584d8731066245986314727c478b720e284b90af26e5649c9211215d4a907549c54c9b84183da4244446d4718c4f8e28834ec5bd5109492158d4b32616f4ec5b84fa8e55d83085276958a7a4e2a63a5171295cc49c94a76595471295bcc78a52ea28e9295529a252a88285291fc4f57109fa76848b08ae27a8893515e484aba4640c22c40c6b11127c1ac5f14726c21c8f14520c524368830ea3f84591127a204514ad2a22c84ec83246c8a2a2a645ca595728e49c9f89eac653cb99031293bc5bab62222a48191724e8993a24a484a49152962ca9391125657c49ca10870fe8b89b0a39275fc9f0ab41c27c508832561dc4da4609d1bc5483993e4789e89b082524839371de23c3287508614cab8ab10e1dc49c9193a5b84f8b720e1564188707d2c2528b31362b84192322e2cc5589f24e4e43f9aa5d84f83d89f20c9e89da0e4dc1ed2b06946c2b84552935446c41c6252158da30ab2922368bb2612b20c5313b5dc3985c84f9422ac2ad612a21c4528bb0b630445c4393d26a4dc2185331e46c8f0472b44fca38ee0f684aa60ef54c4844a55330620d3b1154d4a7841a562be2989da0e52c2ad1b1212dc45414d2b106355176042ac1cd17306ab883843a5646c5baca0a11532744788b2be53c3f8a64ac358b730627c1ec34a7615caf03b8e61ac9588b2ae23c578bb28e46c848b72c6b983053b07d0c22764eac22a2b98b92e215e2a46091b27e5453d06120415e9c8d214a2b485057a6e63cb985713e20c5c93f484072349732765dc848559aa27cc18b72565082bd371762724792b13a5649aaae91814cab0ce1dc1f88f26a57c108af1764ac5b8572ccf7)
(br 91
(br 119
(k 9 35 0x26a2764e8894a49c8ad136534319352c20ad5852b2ce09d4bd5b058a5250877029a765795513b45d2112f5444bcbb13955c525452ca2b22c46aa7a162a589ca8e0b986a96560d2922e23c5589093a2525d95109d4bc599262ba2cca889f27253c63296888ae84a5932b215cc49770ee19c57a425145d86329655cb29474dc2e6588af2ca55c9e8810c252c4c8a128e4bc5d98a13a2ec9593d28a4e42de9d895abe0cc4bd4713b5ac4bd4b0a3926d98598a627a5bca5b46276b99bf0865dc9ba5225631a121212c4a293718a3549593d21255c5796558c5245992b2424e4bb9672ae52c13a9dac6276b995922e4dc66a4a2ca1ad2e694a8e212bc84eaae2a2b38b92da2c4af81829da52242af94729aa784e8b129e4ed5516d1626655b14d27224aa3a564f42c4b293d10a56ca69572929b9451aa99833a5c86510e104998cd24c4c8ab0ee19c5449d25e5142e65889d5c42ac4d0930da1e44e85899ab08224ae87d2c4af09d204204a90551366084090a12915e305c30856a45892f29a5080893049c9612bd29093205591332c2564a69671564e4aa89d89d5444ecc51353dc5c52b14f14f2bc66b3a4bd2104a4232de3083d2721812be309172ce5dc4f8c122ce91290ae1826a86515a2641f53910a5c4978ab01ea8e5c8a893a88a462ce5545698511e2e4548852b653c9c8a893925e9995915715e4454d0e94d48b8b2a4a25e629610c548c4453d13935513)
(br 139
(k 7 23 0x2ae4e5111ca284609272364dc5485c8b12361dc408ab0412751528a2b65d8a786688f4e48d8ab28e56ca29ee0ea22a668c128a5992507b91124d2f14744c22ce911527232c508771324944e98a1d2156b6a7a242ac858d152f24945d8a2a7a24a9785318a10ccd97316651d490f722a13a9e94d2e22cc4084f8b35245484e942304d5)
(br 136
(k 5 16 0x29e4ac4787736659caa93d0774cc28cb330648c5591328e1469a8cd)
(br 137
(k 1 0 0x127)
(br 123
(k 8 25 0x8d9330a30a390731e4f87f2fe53c9309322c4a53329a959591661022528da6a2725252f126b793b0ae5acb38b12665345150915e67cab8a3a5e22caf88f2aa184aca461294d5510a10cb2049796920e5649c9510a12c4e50e52464d5270508a94a4ac9511666083d8bb8499622ee9996353c2c4e52f60935249f1335fc4cd670ae146af899aaa266ad89987b41c266bba361429385089f2cc4ed6b0959ca11e5489f0e51523e8499662928d9094bc564a69352a22844d56148d21)
(k 9 30 0x51902102588bb2aa4e4a290927a10ab292528e59c57828d2905ca921dc47a4251c9f1494d428a498ad2a439424c2cebb94f5246684fa761ca21a424f4a284d92542446d354cc32e2665489b30ec79650ab13a424770a32429593d28e4d4928a60c124ca293524a52442966212ab8a887293d24ab290948c4e46684082a48b4a4bc9591aa22a1bd496040232a4948b92ead0909246534748b127256ca1094a12624c111b2725146694b31a5e4cb96f21251cad8bb584285510a9494172518a94a4b598d2ea4d49c9552b659d2f336624228bb0cd454050aa29dabe3143f94b3424e4aa9752c456c8b0a931e1522795e1163362c58124a56ca894b292998978a92f659cba98f08a1fc579151164cc5d95b1dc1425888b2ee214998c52cc18aa48bb30256c5248515c48c99824c8b2ce2a43196b2c648c569621dcbd8b332d211510af242bb899152584274a31651fc608a105da469785086d2c4599ca9b82c2919394d45d88518a1628a8a324a19613332c6096713a2ac5c96148ca6899aaa624bb92527614232c5187710aad844a5e908a38b9a429589caae1022856549c1549092f0fa4ac2042e4930ee13e9993a25e2187910a242608bb95e2529384ea363345245893b15e5945592f2366044384f972314508cd28c266a491526a1422982f9264e43555916d1391f4af1331421f57319a28ca90cb25e524b196b1264acb293d28e4ec57d1b39507))))))
(br 87
(br 123
(k 9 33 0x2de54c9b82765c8b88a162cb198134e2949ea2e4d44bcab26613d58c508ad2564bcaf95727650c9aa4617229e52448d81256c894322aa9815d2f14a604589432664ad7d03f19448c224b12924bca7a6e9c847a0e0a94549d0a922e54d1b07122e5248d9350f25a5450a19451552aca48b32a60f6479372ca9c89d15346c83ac20912ba4ecab8b93124d4a1a7253c728a997745c839372caac89b95d2de4ecab95f29e5248d8e51765148392f15d2cd5105595f2865251b26e4ec4f95115f4cc5845884e94250c5c4b09433bca28b8ab2162728285855452309f236838a8a5e9480925082849f1de24d5d09f2e4c289d2e22a44dcab4a44894d42427a424b9899a56949432ce53c4256120e5a4ab9512365548b94d129514c10791850831b42ac9d11b1e4348b34cc5592f16620c9186f14245c1f87f13e4a41fc5d1f41964e87f0862ccc7917182174b986b0e40da9490e142478c89260fe1e58d1225488916f15c2684489d9494bcd49673020ac2496114220e554ab04a0e4c486926e2522b460aa631427d5d2365dc190ad11e524488ea2ba4ecc781729c9126444e85f27613aa48a49774a42a5435f4554a18912764e4ac94f2ba248a992307b20c218a9166b384895d0d2528298ab2ba094c09a51520ab224548424586049d5343bc3b89111e2b44e8a51d40a294891042b6814cab1530ab5752917223c4e9424287288b056589510ab13e24cb08ad18f2e48b87b0ae22c9a8a991e4dc2a51b13b58c24d7312f27654ca4a6632e31ee797f2c608c3d8574e424cb312f23623c9597348c2843e89118a2b434b020b924c604b79ca58c8da0e26e6589e25e2ac2ad532ce58423c931de2464f897a2e25659897a6a26e60891ae641c27d431965d85249c8cb54c9a96b34660cb19670ee2769188316228c9589d0a32464f89b91715c256244378ca2461185750c50c4f97226e45cb345521)
(br 119
(k 8 22 0x2ee274284b0926389452e23044189bb0e9489297653c21d5f16212916209c418473222cc9c9830d269d3b4844ad1110919c21c9f1372de4445dace0574a5330ab28669cbb86716257d570a9aae89824d2909e4e42a29c96505887b15c9d8a904f57cbb81ec4e8a612c218331361b84289321ca9a529b88187f09e8881ecc4a6e3389f081ade0531ac1984b11626c55a6e1fc771036fc5bd673061261a49a93d24a5942bec093b2e663d3913e2ca4789bb0e3144e9452fe99a4606d2c4a78652d25647489c98a26ea489d28a27d17)
(k 9 25 0x2922b9225d96908a22c244b10e23042ac8d8774442725d9375645249a88f10a1b4e91451524e82c5373941214dc8193d2f2a985dd3709d4f523090a069a881ad22d6218ae92626a54ce91061d2094b328a1d2ac8a9903077484d08b326e6046597103ba229199128ac481a491a4232ca903f28a1c450a720e232c7488313540cb14542e432d112422ec9f09f0a11d29b89d2450303ea42a4858ada53c47889a8a4249d8ad27a46c26e5da2e1171665d9030ce5dcbe86517246d11054d2103787b485372fa5350327244c8d90910e4f48b8b91626284e94529e44c5150327a5748488533a4ec95917394524a90a90a91ca544bb1824449189e962ab8a292118a3b871122514ab8e92722728993d121424ab10948c275110bb1671dc9f23613e598394548a79531728194559c479572363d8339262c5330484b32a64ccb8a925a46093d0e2544448b1185394a28c78c7a425450917727c21d111514e48da52978a981f4b90b913b0a14cc8922a1ac60a525dc248b10b945c5449d1332ec20d431464f93711e5ac8d822a908c527a2faa493f09f4ac508b88c1494a1aa627e4188a8b14ec524aa98b1624e49d94f27a9784192111518a9ca2e5480b113d8f26a674b98cb0565ac8ba4225e4ccb099d1965ccb19764acab98110e0f4ae8a92f24ec4e53d3950704f95117624c608b125623c514a492b3945c91b13f4a42ecb31392a45455720e978c50899394bc9293f10e5248891b1074a44acb3162314a122a22d65)))
(br 119
(br 93
(k 9 28 0x9289294529650cad93d4bc9c90909d444b0aae37a26554ad94324a5cc5984f557085494932c24243f97f54c4cc4fade222af85b52f4a42222b888aae5143ba5603b9612a24ac238899d2498b151c478a3aa657c2594306ec38a391359c44c9292912f1dc59aee2e627cf71571294bd3708193e93850cf70fe584b793724e13e81a42256102a289e8bea229a856d2f5e45896f26e4949385893d4e46289b9420ee19d47037aae27c888ba1ee55d591822b64dd2145c2224a47b8b34bc58d3709322e929351172ee9094306f49c24d0312f3a422e49c8895720662ca29374bc675ac07722e8989eada5152f306584545252fe226bb8a9ade59c45d630b19d29b94325225e848a1a42286938abae616d4bca292926e4d4908a13061fc9397307f50c3dc931d2b58a88771265149a89f2ce44442927082818a28b1a725845890913e15d1dd112521fc7b93722e4d44e52751cab09f12501f93e8b84f8dea48b106089f49565165292c7903103242888a4903222174939210de4a4338931dc63)
(k 9 27 0x2422f29782a52f4a422e58a7612124c9498a1eeb288ba4e44c1bc4f94540c48c424b29732ee50c6085ac7748c27e9b854b0e52448d47274286484a149d290d240c4e45092104f4a449890952304b12ae1d22751313d1474e5170a914226e4ec8b22e55c22caba4e5241ed2109344c1fd0331422e58448d5124223cb12442ba594a293d4a4ad90906124c5488490255c525170e244c4890a292979493069d9772f25fc9f9352a651ccb9450c9851ca148c2b8b34dc5897713e5fc2cd2f4a4514ad1234f44851712159c48d552b62426049493f28e45cad8b327a9388b89e88f48c84ae6123162549832a2554ad94913a3056514955cf72ac204488524c52742752909d26c3c84e90a1032ad71015c61584a50ce15624c818fe33421252494ae254815c9d3040aa294ab1292743492b24e45c3394223c4e4a893e1025692126692825e9e8912d258c9f89aa8e0f427903272574909560608de2cc4d92221c908ab91e2e49484d93a1e4b109d21414351cb192948c9d8b312613cbb95f29e4fc3b88f2ae26c8b25619d11))
(br 123
(k 9 29 0x4f85087525653cb098308a2f249897a5218c4849f049a568a842aee3154924e2c44e4509291534ac999275cc26e5893f1464cc978498ce49cbb86315527c27c5090aaf88a832a5e49c9c93f2b2b284bc930936050914922a14927d210c220409114a9e98131e3f84f9672245688aa0e509372ae19309f48ca12a64385247f11c4fc418ad1166bc8398f22a4984dd3f1174bcb30b310a2a4838a61556c43f96504fa424554912127655d590836046089085323655cb29495846909092f524a288931e45c918ad08ba92594a8b02246298949514fc1fc9fae655d7f12f13e5ccb295728a4f494a120ae35ea497f5bc4dc93822c892aa0a6b9893146614204ad20e15c18c7b484284999ca17354cb0a3624227a5093b48c0fa90aa206522c1ece54a4194a484291241c56a5e24224250a12048a924a49792306e21c5c87d2e6448b127c24c2b8b125e5991e13e51c5995b26e42452483aa648c2a5571aa13e8b856d3b123594a482309313c839574fc48c908e522eb58b394720e3d8318a322a594499a312154ca295527a51c9b92703f48c478a51660568b8cd0409465ac8a8e655c23c6689eb7829499a425bc9b95327a5149a890a2e48cb28b324e55d2f1dcab03954911755ca191e28654c9e8a9a7263c52493146544a28c114a2c4524a124697821549152af8979532c652c6a94724e2c49195f4a484821c979ca4256508f1651429796618f23d73050a522aa54c9314348454c48921524a58b314945c4ad350b29520acc7a5e256485270baaca8493e5d84ed2123619c485172524986f2a2354b28a12c650d4f1762947298303e8a987f2aa56ca191b484a913a29493854a2e2242b88b9764782248f1760aa40962212bb845c9315a284a19275ac4389b93527a4e49d867106524938bb22e2955f0bda6e4cc3388328649d7f0e528c1522c45682114a2844383354cb308d9522b46095151ccb)
(k 8 29 0x2c623c4946708f4f4a793f0bb4bc3545596226aac833ae63a44953b24227e524304a908711554cc0a421492424ea2e09327d63484692b64dc5596f2a224ccd96b1516245b52f52458c770a3926b9847aae26e6a9652ec1264f85091e55c4dd3b25e594b113915b4844852f39421c4995146d07090827cab5dcc0a924d4c59632b25cc27d3b2de55ca994f1214fcb28a49ca4ac6051b4cc28417650894a76838e92ae28d2717f067455030ab952484c51171ca1762c448c9a9250ce284429391392a472a2e1ca2856d0bb1546a92905528c355031471fc45c74a4e15240c72ab24244a423cb1294444999532b43a4909825149f26e6584e4478a50fa5886b24a4fc3a49093f2be4e92b0fe458524bb12f244b3))))))
(br 119
(br 99
(k 9 27 0x819562cc458830a2a529184399a1061090f69494b54ca283da4e2dc9084ed65142444578b2ac629e9085791154d23057a1289849d290f60f684ab61234a44a53b5448188883e88e51c908310af48c528889723041ec6916e17255c3d8830d245a3e04747c5852713544490830a7253c81b124e826d292266a81662de1f43ba5249c4091f07e26cc189d1ec3488327e55d3b0a295127215c408835bc9f8b78c60af4f52709b2e466a460f64448499b51c49c559471bc4e48fa06354a7088a5214a928a70fe22c5b9632060ae29c29d471162c65b85d1a21563f8d547c275210e635821c578733065dc45a1213a91949182274af0fa62454881142344a49631232ac2b63047b48420d090de21231845ae60f647c508d12924e4abaa69d82bd5331622c4294926a2d69192115c48d4708313b48cb707b28ea785b8918ae23e439720872cc3d92b14a5dc4086f16e424cd1aa7b85b8428b715c3f88f2b24dc598a70662264d8898d22425295f19a2e4bb)
(br 93
(br 139
(k 6 21 0x4e4418b3126578b90b347c59d5313656c409475146091116222254cb09452b215d1311f226978a9a4a2926a4959253340faa28f728e56c5892f29610a244b93444bc1a55948458c55d4322651d27)
(br 91
(k 7 26 0x2fa3e8a11562a49e87495e52cad9395141f52509b444b794926e584959292420a88fa484b0857a6612c94abe59c24d3711352c17d471331064dc274810813049b4245145851312560c9592158c1f4a4947564594258c62c612f4a49292124cac8895ac4bca29375dc224cd17d2de4dcb1)
(k 9 28 0xc1aa2204688b92da5d4609112924ac539372525dc47ccd24e4940e6508a712549c5ed1f2225dc9ba121421068f9572927b8338be4dcaa83f2b664c9596f2861cd0933611c92828a978b919c40925067424c399b2c2898a39ee23e2ae4cc9a96116f4251308e4dc7b91e07f424a2ad65645789b9292262a4a389b24a2044888493716144ca48d114915e8f91123c26c7b8ee27266aa61091225ac9c9355142b9252da5844dd112b24ad8904889ca8a28e929330d250c9a8af44c959612525b4e924c13927416f5449323c5c8550b91367283f2ee22c5784944cb38f71825849593725258c939620a1266444a489318a37858aa247cbb8e51ee4a4c58949512ee49ca5a12908428c60928ee1829e8d114226cc0a125cc5c8e90e94d4b08b39254e4424978b110928529113212528285430a62e4498bba3e5ccb18d12723a52b0e90a3aca849590c547c59a4e1392c24dd472de54caf9331134949589c91f2e4608a540c2e48f92b17312697a421a22449094713649494a9221221250c95825126508b11822745c86d11223c11e9792229d11050884a4247d370ee40c8892508f94354d2b07e44c3dd7f24e5793e13751c40c9113d58458892aee212a88c113d47c4bd451474d4ac855c3ba5e5ecb095b2c611c5393d26e4ace91a225e212a1a52524424488b92864ac9b94d25260ca48a726a888af03703b93d55cb1987212182a39352b6899432922e494814ca19114253711f15e7b8bf99328655d2b54c3dca1a42222484949492a624c7495909264cbf89128618c548a729414215d09172294ac8892a255ca48471494848f88f9ee292318a7084883284538ee26e88893a0624c749455acab)))
(br 91
(k 9 27 0x58ac61750a65c9372c623c4c89d2220f684a76316ab84ac24ccd4cc595092f658ca495731245c88a9e28ebb8918ae23e13a99a2613a2460f5650a7334ab93610a1023e93e14e2c4a905b21c22e4e9822ac2720f5332224948f899a12304a291327657ca7a6626648c9f2224ac8f8cd22626c5bd3b33a20c558c166c26661c609451d2afaf6246b586288f13616c4597b13a0d113926e4ac9f086334278a924ab788fa422642092644d89051054942948e92c2314aa8cd1234e4a493d2ae17114525129304525110af92527a3153344d6511113218a4f89d136b18998b903a93314c2189b4ec4cd7b16f61c4ed57152304604a795133448c48c9b58c3046d08f20c4f51304f2525448f8271524f4b193a5881e939226182484b145c54408914c7b13ab791129e33433457136bb95e11126cd525e10624c2c4ce88f30e5445084845348cb18d99061265595e142b895b25e12316f544af2725dc6a94b25e18440a8a28a31823c7b13a52ca48631aa43890a2e2cc42427d2125e264588811420b124c3c86f10a594215232ee5143590914252c9d0af2ac215631665c851cb122e23ea499a0832bc9e909304f7)
(br 163
(k 0 0 0x0)
(br 87
(br 139
(k 7 26 0x1614ec9f6354329e2acf70ce66cb588f2ae2de09e2a52119a26ca78c513a5893724a514484509592ee27c6286726e58460b12135244a19215244f424d213442c44e53d29c4845c8b13265ec9596324a4dc4f54560c52468847962bc86889f2ee2c4484cd47c1914e4a7895a8a7b91f08f2c46096126ea9858d5d13a3145c9212be4dca19872f653c5bcbb9492424e55744447c8994329e4dca48a12c26043993909f49ce9)
(br 145
(k 9 31 0x26e49c3f8cd29e27249843ae224eac98313d29ca289c85552727a3d866a4a2724997f29e998a2a3e28abb82ca959512aa9c9a930a5b49a8a2af21375455923e2729e8c10bca72b885889114e2b4599727b850c9d9352a22ce89a7213ea28b898a5349294f0f714eacac20f71166a42852b23e53c3053f514515511374ccb083dd452ba4fc999372da29cb91332c4584a899d1ca514a18830fa2e4928a52b2674a789328aae87736e5945dd6b0ce2ba5394315163cbf8a2a5659d6f1522865bc539454e421d3f2669d864ca197f59c559b735a63cd899d3226349c9350e226a5fd61060a7a53cb09332feae8a78b0aba5083fa7e0b315659c7f07b1c4e99772763dcac90e14227d4549d2909d96f5640b107b3053b2ee2943f9710d215caa89d9267b98f50c6fd4d27e5442c50309c9eeb187ba5626a4fcc0894a7624c5ad032c6a78628b11ee50dad09f252274499ad14e23c53cd6a6e4fca893b4cc2a25349f8a72de9d8b5a9ec484dd33335210b784f4dc438a70c9b525e4a695533261cb895d0ce59c558a740c5c844aca14e8f97b08fa6e69c3393d2ceb193913944d11)
(br 157
(k 9 36 0x13711f2a67b83494e5443dc04e7bb3a4cc4855737e1eec793f03d29c544b0a8a12b3dd530908d22c48724c1a57716540c6085883049ba5284858a4226e8893f143242d3823cf749c2febba3e11f58c889212d64fc9388f90626e49967286438a8a06558a995115665c7293738a6a4a694527a6dc338a72aa5243dc9e890a86554a48770afa525453766c9a9571654cc2ba484272c22cd270a72ae12929d3318a9287bb122de3dcaba561836ac09d332a273cc98af9ee26e544b782b1565142d96754c2956b1168f8a995f2d659c928b321c4cd0315f2068886092109e47ca88cd15749c1e866a6e2865587baa6444818b92c45a49089d0d253474829a924f4c09552a24d44a5252ba1eed1845b061dc9b8ab0d6031484a79832aa5343988726a4ac938b940ca28849215cc1ee94aa60a740c9a98310e2cd111271ee8f8538f71725143b86b55d771ec08b24e2d234a422aca8a86514a98b31494a460939122284568d129e574a694917254ca88ab50c50c891262cc2393728ab789c95d15a26c599592a23444894f2aa534a289364c3dcb11274f449d250ee19c18a93afe242b181754856f31a63cc59636ec239a730619cc997f2aa54c5c94d28a4d4958e927221d0312124a998b18b794331254c5993d3269b92b44426664c4cd270563d89991621c9b8931722acb184cc535fc59a3e4f819d1f0674cd13)
(k 8 32 0x44c9383693a57ca793304e93e50c198430ae1d43f89b24e2cd37099a6e49d290890fe26c4189d60c2ca9393d26647cbbace1334248893f23e2d6c494519a44ca797f0f6498a284f4a6b261cc57d2110e2ccb992b424a197726a334a79273dc25244cab19a156a18932c44dc9398f10e58cbb93f11610c3983156b40c77088a5644d570a29434dc5998710e5eca897f3765bcb187719c47855c948b95bcae8abb262a44cd332525bd3d2d2394b89452fe0574f5570575572ee8fa7e1dc27c4187b0b6594872ce5845acbb96713aaa8b093f1cca68c293d4e4244c54245153509c93d266594b497f4a4a282b4ac5456309f53ca18ab96f0e650c959352ce5dc4f9634444dc13c3baae304b388749451503109292668334bd9811522cc419630f640d1f18a61ca193518721c4fa26a98a7))))
(k 7 19 0x242424938fe8f873272049a46669210ca7b8a70935844841bd1f226608608930cd47c5483aa1219ab0945244244499590a74ed3d08f99a5e54916529221c3a85899a818e9043aa64bd37334bb89c9ee354a289f1162ac2c53b09129c8993d54447d11043a4e29425e7b92652429cc113e26c24cb1172948488b1049a76215211825442443f8934245082852726eb088fa062c2898589367284f50909b8de2453b22621cc5))))))
(br 101
(br 132
(k 8 28 0x9382bc13494a4e9085b9764f9571275dc27d890d23544a5652b609d16e93a7a1426c89313b42c2dcb309d9212f62464f890a661ca598859829386f1462bca702dcaf2ec498a9344b89530b3176304a28ab21648cbb89996e55c8d9271571526883faa610e5687283da4254c43890aae0608ca4f8b72ec929271532465dcad2bc2764cc3395e344528470ae23c345271565acab8930ab0fe2ccb72169e8409211262b49994e0ad0a13953d2ce6c4928c12225c4908d28f84cc43a521dcb595f2ce28c4e8a715e55ca59712864ed2913a3145196114211e6095115a2ec4eca70aa26e5c4a50be29ea18858ae2a65447f0a747c14a9d9372ac2ac4595e0aa93aa98bb21c34a422ba336908ab49c2754d0a7933484b892729a52c9e96e21614668a8a4e4f7)
(br 137
(k 8 21 0x1762dc8890b1465c45293313547c4dc2ae5d81c9622dc22cc50fa9c91f1d2204858c145c1b45593513a2a4379152665943d91f36430448c4dcb08bb45c609332bce513522e36424e609caac85d9173442ec2ac5149b9772da51ca585db662ac9f1822751f05d94b27c8a8b33a48d85153523c928b79b24e5510af2b2614d09811825c4a7a3e50cb5973266748772c23648893913924e214409572de494a28d945d031531572c4888b32063448d8e918a454a89652661ec73)
(br 87
(br 147
(k 8 25 0x1175845b9332c245c9e8ad14e28c3296510a10672b022944585491e5742ac710a1514599374e41351fccd8a51765bcbb93914e918ab2765a4a296d2ca50d292b212911e47cb09171d2728b12d22cc5684f8b128a368a93044cc9295940c26e9d9732d623c554771552b42b8b995641ca789d96e13757ca693b2865acac89db36625230a915f22cc797b1662dc57cac93b16247c9f4a45bcaf84fa76b085bcb12fa6251748450c8b9232be5644dd331ee5342c48f137584d1)
(k 9 33 0x9b89d2c255cb79732dc43833014cb71526dcab8874dc58d3503f93e4585729a4f42dce51b24444a51f48cb58839492722f647d212de15c45aa62464789b9a20b748d1b04ea0e46cb59462de5984fa061532aa4e4909351374f4572ae20c4f51f45c3647311b50c2725851726a46c9b88da664a4f70ab16e13a3455329e19445d3723623c418a316629454a3e50c284bb16e05596e8fa66a48999531fc5383e9b209b93d2e250ca79a22755148c26e0ab2851f16e50c3ca922085b9175a4364b2ac211b2864dc99a925445b9ee08191547d511c422a48ca12c21ec9a9652662dd390650d26084dc9f13a2dcb99610ee4e4539572d62cca191b3a40ce4f8b714e5ac8a94326694a8a4944d42521429c8c110a998589491a254a0e484728b309a8d115a48c529071ca2ccc3a3e23e4e90e2fa4a4b71295844586085b9a22754514505b8cab18d157c16633ade04492126a4f8a91620a64e8a98a32ac1981b8751422a4d12ce8f8430c52cc58c9491f2dca1a6e23e48c889211a22ccb388b0de1a46096f53c1ca8388b13aab85b87726655c8f0b700d927d252aca293711ec9ade2cca1a2e0f622c8b88729c41c688890ee544609111ca5cc909431462cc4788b10e514b19371cc1a414f1ec9b9571ccd198307b58c10eba88b25261d4316e9089ab2641c2ac528a711e21cab9a32862dcaa93d306514c9a2e2ce4a45588b0b145cb98b710c53c94a6622a545770909931caa984311e156c484590e2dc484451211b414d771212c464d171a28f84394623e345653dd3b))
(k 8 34 0x59274b13dc9c83488214ca58851122de4dca314e908ad15622eb08711422cc728d927a24294894a8a1428d8949763368187ba0e3020fe28c6c8bb4d4188450b2216728294d913a354948591460e65d86d28445d690e509f2945596b11e2cc4a4455232ec27d1703fa0e1e4b794315a224598ab09d3dcb110713b47c7b9461232743b93b11223c5d91715a2ac4196e0b345c7313b42d210772520b24f9792a41169a8a31c441c4a49d93e51c9e9171ee364b28d51ca4084e8a722e51c5084fac21fc39a069385681b4a32c4d109c858a6a13e8ba4e54ca28409ca0bb49c8f9425c45b9d218a45c2b95728e42c398ab236184274a711f2ed4909f15a45d112a224217618a448ad2761ccb58f728e45cbb8e52165943d8ab3223a46c8908d92ca3a4c088b2046a85290a938c292535254840a8a2dc689712a2ac8c1))))
(br 99
(br 133
(k 9 29 0x995649f8250762b44e9472aa4ac929272e45285c8d203e26c29c5683092b14e5548b92526a5c85cab21a5611669d84ec8114a38830aae127584d909d8d94a4ab9591662dc5396513e26c18c9d2461143684e9023e8598ad2468f822caba5627a4fcb28534a42cd1f11f18ca388fa6e45429c338b72ae9d89f8aeaa628ab18a2a2e51c9295726c58c5594511693893893a7624e9a91513645c41cbfa5647ca995728eb98a489f86f4ec939462c623e9e93f48c47c9485ca4e585792845851309591f24645d452ae1948395515a4942c694ab226cae91515251c9e8771b2b884a5370a65c4bc9732aa56ca49630fe59cb78f72be55ca393d24647c92aa22a244c3d9550fa514564992d245c9392b2e24545c4a933423c4e927038936274949b247c349820ea44c8f8b911f48c3f927344524564a4a7e28454c564528750ee5187d0b91ec47c6908f55c29d250ad45c172c889f33a938c10a71465584793f26c524ba8412cd3b0a52922529f8b90fe14caaa5654414e9d95516323e9f847d5f27e4592b334565234844eca397923e27a2c628c9ba566c427d8104f952938bc96d48c22c7d28447d710aba3e5acd897f33a48c811271aa1f4528b92aeb482951f5645cc9eab627aaa8a283f9231664fd2b2aa63cbf95f2ea24eac953584a88a88959b21ec5389f05b8bb0732cca12b23e9692c6256a28958a326e23d3b0411631dd2709d942568509725cc4ecb195318249c319512fe4fcb59371462b51f0a111e5143f96b4f40b2508712942644fd2726d29066a6e364399812de4ec93a261591af17b55c9e8b361451a6e4eca39632d228e9385849e91f20447b322a25855d13b64449cae982182548edae2928958348fe47c33913102688ae8b92e21ccba86913a284b08c695d36a27457d290fead88faa626cb692b2ae23e0569faa215c9195548509)
(br 79
(br 108
(k 7 23 0x2125088f9161ec3494b28e152438a62ec428a70538fa2a49f9362742bcb88550d25649d8a913a5444389b144174a50a54440fda71471ee4fc8f92327a45cd38ce1764785292728c57c2953b41c1344c8690f22a4a38810af26c4e8a52064445188f53c2042bc478da29c4d89d29640c8a92505d514c1)
(k 9 30 0x2742d90718220443a521cc688710fa214939031422525584e88894a9e89095e01fc7b2f64fc4788b54d0929628c28d2714e45c28c53a7614e14a458e91462152305c93a2ad0347c23e4e894ade4ec4a52722e252a388484ea5249c9c93b59452503182212538730a71a42da29d1f10e9e9060af07e49d2922e4ec348295634f42046892148c9c87310a28c81ab2106093a3e5783d9725d49d0e23445084e96e23e608274af2ac2e4a70e62684e8b183daa62744e4af27628d09065051a3e568711423442983d2e429d031291cc6b12312720c0a65c8af0d23049d09d2a6558a70ab40c3986b15c40c4192326c15e204938a347c5284093a10947c6910a40c14c5390326e26ca110958429d390af14aa48579a22928ba8a11115a578c1142574a589193640c10720c5595e63c5188b0d6304a594727629d1f1031cd5103393640c10712914d5325649c5b81985d35e26d231fc2844e8d62a65593b2bc1fc5789d092164389591022a8a294928c53c9f8490a24ec2651109935e2c8af08b102348908d6292a2927032a6a29d7b0e2344509728a82792710a2e4819151824e474a2611f40c9e8d10e65448489b17f44c5188f09b0ac15cb70a32ac15f14d090fe21c39885226a9857ca315f2dc4da462125457513d2068b8a89291b424e5ca0e1424544e95124a485490b6a26889760a615c0d69d90605784c8f62986311f20cc79a711ea993f2ee2dc4ad470a10ab47d3b05716e9188f9462422a49d4241ec4188b1461cc9c835854a3e4ec3e92120e57ab22721cca72960ae5d460d5f2ec2a54911f10910747cb0a522b29084ad294ec344690ca1762685d93a5c84187f214214388908a2284a50a128a8b84e88b0fe2b42b8a489d246564248732aa1c4948ad272284b9454f7))
(br 106
(k 6 20 0x2ac7d5bc9d0731292a4c112926429d1b4244a52710a1369e83f89b28408f4eca7927274548854e421d17151344818438a14444e5490938a716e53c9b1828a81364ea7a2128fa262222228489ca4e524bb)
(br 169
(br 139
(k 8 22 0x508ae26ca509b256116378870534dc909250531495151f12b2925589ea361365144514f27483883a7617520c8f2bc24a509b2264b49b528e9586515241c3a8a29912b45247d07323c2ac452b229a5c48107526c0ea8aa4208b454693353b4ecf71a246c95923222644ae8e92724dcac9250fe1cc47d7904313a6bc2757b0713451514951c1fca388726cb90d930647cb695529a0da172b8985444b48c1ac25fc365251a23a5130b907f2945489093a22a4d91b12557cbb)
(k 9 28 0x198d9197294849152061dc6887d1721d51f1062a26c8cd1ec21c9b12915e4f50707b56cbb8c59510d65d4a495908f09947c7f19a44c0f64e8592061a4669591525743f90613644cd909b3054703495b30e5fc6093f2ae44c8393a2bc294d92060f64da760f65bc4d8e605691517240c8d87d2962a44ea3e236ad8f64fc31883b1e26cbb82bc8310e4dcbf93f13635841b061cc4b0128592b45c8a2a9e574508a52ee4a42744d90919a294ae96f08715a3fa8e304358731b241c571470a2514398a511f04e9291444287d48cb927a0f6ac8438ea0c660857442a3e284af1391ac2753b0873648b0a909f90622cc19b215cb787f1723046f02048710a5bcad29215e5294509936406123c4c94915a214578d121ca90871fc20c6b07b2765149d0578d25085449911e22850890a76318438a12e41422745288f48c228478a513a1f47b23645853c9592327e43a8e08710928a5796f0e61fca393f17218d2316f5dc2b54f15c36455c8a90e3345c9370c65ac8391b1bc11e9d947142609ee1b259c5797734e57c066578830fe22caf9ee3024f4b996f11e26c5c9972b65948894f1ec9d9930438a10b622d231452121b29d8f610ec783d8422f62ba3e5fc1fcada361bcb305326e484a487b23633414208a3e8fe0fe5283e8ae09ec58548849451f4af47c1fc4d15723e2ee1ecaf0de4fc6b1361521364187d2222148193a41c3dc948b1a3e9d89093b28a8a86687313a40c750250852a5130a1058c84b0a508a51821a4a287110a26c253640e69e9632a2454909292725dc159230a123e2b46887f5148185792923e9d91328e28a9f9075bc3643dd0927644c378530c147c26caf10e5c4b085693f22c8392112129468ab25584389193a3dc318b91363345287f0a62842283e82e9423a4379561a747ca388f5bc1bc5711f57cbb))
(br 178
(br 61
(k 7 17 0x9e859a3e539030ada4e6c854a2a2a2438d14ec598a710ab791b0d21f44e91f11621cab05654753c3592514e4d8604a72522223f9722be2bc68a0e136102454a315a212598832dc409611a24e4a491510928d3b2964dc6690728e46c398b33dc3dc5f11e53d5f23e212a88a3a2240c1364c8813344288895a2de938d1084a9e444c114f15227ab889933226ec294d1ca2142b5510c1574445031a25785391103094e8f840a2a394388d12e523)
(k 9 24 0x9c85083fa461d4609272768a8a49392742a44e8af2923453d0ab13a3785c88a93a4f48b05793f2de365232367b8458424a12ac7b8c12260b24ea3e09fa12558919361bca487311e2bc8194e14e24e6690310a26c8988493a2e423e4196f1369197606f21c608cd0548d948d3f15e12cd398320629cb9abe2261fc1b21f4539612e29f86c89b14e3f95615a4584d94653c2b48f0ab0694249d0b357c5d83e8de0812e22748495654855859a1257c8886f11623cc10ab132344af0a72225c82bc9d2122c29c88aa2246c939250f74f4424bb2dc4504e8f72723345d9932dca59131061272ac5c8f714e9f87f0e604e8c62ad1329230453a3e19a44c1f5731023045c94f0a317218c4d8810fa5b8518f747c3f972424889552ae544a692510e52c9e93928e27a8993f20c306b794f2262bcd914e16e5dad613220c6c8af10e22c5d8a72cc24e2128f98d0d64f58324a74c2e5731b21452dc9d0b72ec538b327e1cd5f05c92751c51d3940c424a289299a2eec798b14544c2989294628aa695f047d45424c092529a3a4c5a5656c6bcafa722269e844cab1723045d8a73161468fa8e14627e4395f49c49c2ad0946c8383f8a895e15e8f9131365b87b8730731f49385593a2123483f9723644085b96616e5d8a75bc564948d12c25448d88f84da5256c9e8ac95e3448713f49c6c90753c29ea392523e146554a791310e1324e8a3abe20c3fa7e2269e84d91f13c5dcf713941c6348c57))
(br 187
(k 9 32 0x13d2be5385595e56ca7a4658c48d6f0d614e4d8478de0d68984ea0622a4f5232124848d94d296564a28cd3dc1f57316e494429492222c24f448d2724a5242989b3642cc7713b1092744f09e8a748daf057a762462bca894e5c45c85313628d0713b14ead8478af1ac2742f8d921c8188481cd2333e14e5189b13a9d94b145524429032b658c2788716e9b85bcb1a7622a7b9110b34dcab85311540c8d9af1bc29c35956166a78f611758c6c97310e40c23c318d914a26c9595b31e919760871ec2741a49b48c92893a5258c1eca71ee1ac2e44387b132524c18ad16e4586f12b0de5589a8ab44c5bc4d8b928c5d97f51c5cc11628c4446329ccb95920e919af2fe14c2ac730f62dc14e5187b2965245babe53c15e444a320e524ab9bb0fa52c8bade56c28c45ca71ac53c49caf21256ca894922251d83117222204b30a714f2744f0578a553c9f94724625653ca49571a2584ac917514515510b333424257a127b85b85b93a1a4ab9110ee1d43e8a722e2cc6f11544c51cb78ab24a544938af40c49c42443949256a285099a0c64d88507b95e3d84d87b30445c4f091a7e55cb987724e29cc196f0f65590312716b2ac6f03f1661bd1320e1664ac9187b53c0be558c10f61bd473645149e8870de444538a5206534a494b09e63cbf94715645c8989b2ec57)
(k 9 26 0x47cf724249447caf24e0a728d150f714e2142a8690fa2945c88f57c2bc4d8e614eb9a761822bc2bc58c8f0a32dc5388122230434a7615c9d127172424668a50d669c1f8a708f14e9c8f751c1522bd3b25628c4d52720e46cd90a70529b28f96323615c7b96616e5cd6b0a390e3f88aa061b220e5789395715c8191127622a5b822caf0fca88b39ee15e9b89e8ab96f2e653c939372bc8891e27626e1fcaf21c2de9d8f72ae29e3f8e507e40d4703f0df9825794e0c2454264b915223c6888aa6a2ae424a52068fa4615e2128f93710613c5b8a39ee2cc838a32ac47c9e8af182174a788f1161ee1ee5bcad850a3e344428ad2ac0949b0ab365230b79563986f11f40c4ec21ca11b2418274ab15a26c4793b0509564194e09b2ac578b911113a439130af3042746f45448c2d643a3e1bc479760b904e90e4588314e4f4398c115e2b44fca548c37abe1061369188a97253c0ae57a3e13613a57ac61368188aa4e36422ccd0a12c2564908cd2225d850a268b83f89e93a3dc6084e9361751f13a1bcb08611a2304a88849ee55c9b90724a0ba2427b9111a25449aac62a29c829c5d1b23043589d20e3dcaf08f966b98a884ea424f54f0f727a4546c8a728a2bc4d8adaa23345c911109304689469d829ca503ba761a4888d94242784396e4e44d89b99a07d20c7b95e1663f9560c1152485270fa55cb188516f242ad9070ab3dc4d8428fe21ca78e615757cb5a0603f85b95e33537484aa91f1362a26c88aa4e41c92890a6a24e3353929e4f4748b902951f4ed11109345231ed89)))))))
(br 93
(br 147
(k 9 36 0x488af20e27c891661dc4d95b27a41cab88b09f0a90cd574ab2843288b91e2aa4e8a69916046053709a9425c827ce5152348c8a4a33a33489aca2be48cac94712345c479033a25741b5ad02256d610b70de5549299125e27a8b9032c221c4108a3553914545426a8f9072b65845856508250c6a92f2da9484bc728752ae13e8ba72594858b28d21ca1c844a6a10722e40c9aa72b09152da3357912f01bcaf45ca110e564228811aa11e8589496e11528445c9123e594aa96d0ca5e49f0d9139394605592dad884a4a1122b086a8b74ac12b27d3940c510e50fe23c9a8d52162ae9787296e2c28b8489173644091f2063082e481272b482ac1d51724a40c6a90b5648f9071ee2dc9791319a2745492b30414e2bc2a9422943b850ae621c2e8690af214ac9550721942bca19470a329cb4a5610a6c91f1ee14213e2dc2dc579ca9e95b2465658118924422c8f8d93045852912f2cd09057557152295391223dc3188113e2521196d22a13a958b31463548191f18258820e4f89ea16729592d21ca8f89295f2728188196630656481887066244b595e18216272a5e13e284a192f4a4e909f11b2c25b8f711e6882841569b95e9183fade1bca58274b12dc2acc50af96e14d2dd770d24d45c89195699858a522aa56d170349772bca69433dc045a2aa187ba6e4ac5dd3327213ac495e4a4ad94b1141ee45cab95b2be53499aee15e8394b16e17c3f90a2b68189986925252c2dc8747c16e5fc5652926a4cc2bd3748ccf94b03f95e1a48a90711e4a46094b57c518554839252e6af94b47c60d0322e4f85ccd49092daae9353124e4b591710e2dcaf82465595e1dc5188510e23c5b96d554b499d29604e2e6ad90355c286aa9ee4a52f0ab9615549592942d21)
(br 132
(k 9 29 0x4840ee304418932e22dcaf0ce1844788712254409baa257b1e5a4a594d48448481090942142595513952f16551c15e4f8a5a42c0815127d372862e455869484b595b2aa5349e8a1aba242a985909d22c4794744426c4f43b88f28434883126578390c2978d528a42cad850aca1cc51455057a5e3a88713751c32850cd49712264ad8f244408b93444442a419caf1ca56d2f29c244d90579231a42283f14623c2a655ade56c34e5792b146204598e531e0fd330ab1bcb194b2ce1ca10a0ee4888f13a5784190e1a24952309b9a24994b4bc318d50af05bc854f45c911344122a89532aa52c54d674844f56d1234ac484d48b907d4ac458531421a4c509eaee5384e8b90fa484194d10ee29ce527c4f4a588324254cb191342c3449e92b25e2f691868a265cc62d532d64948d841106a384a4b69912aa95843a4212c24c4788b13a2993d2262665783912b3446696e8f82a4af13d13d2845753908b29658cb0ae65544bd214ac6849097147c47ca1aa225ea68409612e2104418c115e5cd451470811423053d2aa2bcac88f2be56c918ae857a42354859472969b850a72544a6b022e647c2bca1106604b292b04fa8a184b913751c5493d16e42cd100ad2f18a4f8979261264384fa1629cb882b86095e479670ce1734bd212ccf7)
(br 137
(k 8 21 0xb91821353a43a460979514b6aa2554928a918a26ca193d13d4e40d54f51f2d24bc918b1a728897509b9a22e53309f139151394818395512a6a29250e91b29a8da4d45b4b32e213aaf8b911e50d1110326a8d819d514cc59c9ead214254a5e12626ea99352c622c8aa461421454bd5113650d5702ad510ca9788fa7a2e460d350e60ceb89153444e4bc96d0328915bd3d10a1b2b48c11a247c81a2e5782455314a6a49a971365171a22e44089aabe5dc2a62e49288140ce92ca3548588fa8e4cd591472ce6744398f2be52cb696324a55c6c857ab22048595b1a2b08a281f51f0822144d94509aaa22145448927a979a25844dd170d15649286a88b93e9c897952334b7)
(br 102
(k 8 25 0x3b8a72ac5189b11610a2b836a4612147d572be4e42565785891226c4289145c1bc590418de214918a31222c4b308b08b2ac4bc9b09b58c259230a115c228b11fc166578770922c44d88b14619c8711f18c214458c1162498c29731120ae4589b0de24c8f21613547c95a8e58452423ea992f45c23cb30b3584b49592162c4a88c13dc22e2422b9625b8a491f25e514a99650d210e5c885206364488a116640899840ab22dc28d6327226c6c96514242c7b8a514e2bd07)
(k 9 37 0x21434894855107214819171ca408a515e07b851a3e55d3711f41c4a52314342c128a491f25242c5184290872a9653457d3328e154891215a427c4912964423e3296120eb888f8a99ee22c6a90b29a116919471074549112920e245350e53a411e7b85793e1213dc629252b65749128e40cb2a72018a520f4810922948b89ca2a288338154891746a8a51046144d4919032ae2ac578f70af2142a969224a39792ca6884bc4f8b30aa1745b87d22e1a223c5b90322e4dc129672aa4f4a19a245c3693e2a2ac85d2242152b15158454d23092294af08f8f71b5290693642bc4111b3a45189d01a41e8572e646c7b85d0fa294af1125840ca92364948e92163045114e51c9c82a87f0f72144491b1563a48f8729350ce25e6889996e2946c8e908f0e51a227d5107754d1f08518223c5486d13a1748192b48c5945990326615697a7223e34827c575844f4175390552144e88f0fa47c44961089364608b71a28b95e23e3dd0b08b12f21627c891521b44e8a316e23ca728452445d39184364429611753449c92921c40853897815617485224958558654f42246926a1a2479735244e897877166564e911715c9182cc8aa7a22cb19032e64d499a7211e2a4d918257827aa49392bd6128e2c222ea4891aa21a28d8498832465c45588b0ba3046a8a347c2bca4a6a42c319ee2049108108fa5228e2852b22e4549f08223c3dc8932e1ee19c4388f26a10cbc84096646c428ab3441224bc4e89f524c08688ce174b89232bc248a48a309259c528a1184454455174e4122958d511619ccb88911e5383451f272ac89587f2b23449a95b20651c4f87ba46b089592f3a4b951421448c4f4428650fa2745388711e1846a8811825845ba2e4cc748d95149292908541c41d0b0a4a2e2dc3096906f544608e92522044390b4bc27d8f10751c5143094a4d911)))))
(k 9 30 0x2f2554b084e821458a42544458fa4f41af25625e8da92689712c22747292322ea2890858847a421ac5688322c978a14a4274256688a15145893e0a648ca903ea52534a2a4e57857845caf514589512422cd3912309d93a284a493d15a264499512360f6a784196223c8b82a9a25788116615e4a4a894922c274589460852bc2e8458fa2cc4e8e522e4e4308d52162054560427690824c9f11e22c545451453942a4509560a34856112f45c485272bc6aada0d113527c3d8832762725449e94912953c4f53b194248c50822a24c845b12578919565944a4a916645c2a4e521635440ab216153c4a55d2661529c897a9628c4f89dab251c2b55114f534aa850a8a28a68854a7a25228cb34242521fcaa96123655c9187d2764592f0a48a4a5e3548596509a5194b149454d1093121216102345651aa2524ed2f12158ca329649c5849083909a55ca595518a84a562422784591e2425689094e59c3294720e42cb295529a174d12460ca94971132584ac8af08fa7659caa87d2464bc998329262b52109252c9f01895e4bc208514e44ac6284f95e5883084594f2e21bc2f88715e0cc21ca32d649c9192f2129096328a4e82bcac9274842c84d0c618422cb113221440a2e2424bc57956102508c084a54f4842769091b11e51d6129a11693894a8a1165789094204f4bd390a109d4849f065242ac8a29a20f2589ca10b2144c8949024545947d18a2c4214932ccb903f8da1d4588930f22242246522e46c13c8f30426454917166424cd)))))))
(br 106
(br 132
(br 99
(k 9 26 0x4b8f70a748c3dc6f2d62742688111f524a7a6213b4fcb38a329246c6b94f54428e9892316c4388f93e3144c44ac8129e48c4d86f272314439660954ec4f94950407151c598a31562ecaa9a147c5b8cb24e4dc9d87b84f99655d4105ba3647d4912b4e49184a8898ce97d226da93a5cc4b89daa613a3184e8726042568fa920c41f8abaf22da2dca0981136948b9996989525845e469605472c65b4bc9614a453c9b10b44c53c95a6e46c5e55713b1644a57116d11f274bca6249c0d2948ea2a64eca78830b6216b880fd2b1dcac86f24e3987b92714f48cbc86f16e634629650e6aa85e4b0a524c49f09baba5949393f5342264a4775046b98205f47c1dc94a566848991b26e48c9394d27632c9c8952a22c2628f2072256309510ea0fe2623a9562cc5e4a29822764182351f0a4a3e4ac47d45254b29272ec4c44d0a90ea20c9d8f724e659a2129155275312c25744a48d10e35c62965147504a48919372ec9c9510e21e511)
(br 159
(k 6 30 0x9ca222ad851363ac489632aa584a795b2e65aca3827c51d9d2aa889823dcb194513a6b86b8ee5f4408a3a921bc51c489565ad2b0a71a4444be95b2a2988852ae28e8d91326642c9193b24e47c688a9)
(br 147
(k 5 19 0x1525b94f4acb0899172244348c5182604ac8b323e55c6594d2521472ed31)
(br 105
(k 6 17 0xb90b712216c98a3e58c3993e0538e63acc118a7b8690f721c3c8711572164c4af9471465244293912e4c89b1722528f94e6343a8c52c253c388872725049996b2cc53c859169581668f9762e553)
(k 9 38 0x9710e68825cd1262584a08688da29c2686093127c3045486d0f6504811291543a84a4b921452c9b0a303d3041c86125442c8b4ac3444b85192a5047d0850fa4e84f8930d117f51cc996f216988a3a5e56cac96b10613e91854a66182948689632664a47f0919a24cc8f11f04f8a947c2a9611829584a9365b8a4b0228e1a226ca8929272504ae965152304b75cc64c99851a8e60cad94325c2925551f28616eb88a48b91225849889789f48d2b165031a56ae9522e2a69392821521528fa527b895961024d492964bcc084d27c13ea49ee50c9991b3065b44d91325668a6e27cc39a731e20c4999b12b51c5592f12b64cb989747c478a7095a8e4bd3711f25e999612b250c4cc43a825ac919390b930a9495b2a28884453725229c63d2b22c27c689592d61dca688725220cb988f96e1a27b94127223e8992309f4dd672ec4c82226089108542caa957254b1842d2f16e53cb294b2ae51d5f10b1bc24c991112e44449f35c1370fe1cc998772ecc09650892a49c94127c47c9d1322564b87b0d989727c9989929e21c5592626cb990b1164a414938a688a5a5660cae9690d1514a19472b65d9591161529193327212647d29132504f72264448d957276a988f823e4f8490b6584458b94444d8910913dc4995727612a3086914e53c2444bd1113e6b8790e21ee22222cd72ae554c114126454a56544c506b816d24c4d96e4c52f34251c21d1116558c4587328654c24c24ca394625c5d86913a6b86b94e20c4c837ae6948b4a9255c24c9d8a728654c4a9572ce1c44c86912222cb99112be53c3ba462529b87ba661ae3dcc5051a5e8da562aceb013e8f88712e17cb295b2161cca197646cab94f34447cf732c17221c468771061d51f18a4eca894125222c3887918246c4a8a904c5492768f94e1729b94f1364e413b222948570f2204a48a74acb09672265acb187f18a554a89d6264b3)))))
(br 104
(k 9 35 0x51a3ebda8a10c2e91b29a41c25d472a64fc8585da2e5049e9130ea2924a8a113222a22624c77a821a44d952165525710a30b92ec77ac20b744d590b922a47c89a7615315f2765b92f11a0a43b91710a2544c8a9514a394f10e1d49e94127e49c5892327c20e27d450ee40cda98d0c21d49e9270d248824cbb1de4ecc1024c9f22648cab88b1361a1292664189465b92f2f25c88d2d21d44a93d2b22463485c84dc4691f16e5d9412b24ccbc8b925e1fc1c8612463bcf72a40212e4f74ec5083484cca98ef3dc7d0da2a44a85ba261d45096225622a5c8692762847798211f2ec979232b29389927e9883053d2364ccb488f29225ca792b2aa45428c2e48a95712a26cbb4c49f85da2e2849da2205248b9762a5450e242cb912240c58881a822842c5110691728989927626cab09b11544c50851d132468f9650bb40c2647d2c21428884ca76176a48790959362569394742c5248d9591522ecf731c1312a644cac92f27a1dc3688f10a49c43a3e2928b976176548750f242c9d8a11320f22a4998b926c498b116e59844c951312c43c8832922a4cb1150a39ee22a4c8a325e564778391622dd3119646d51)
(br 136
(br 92
(k 9 30 0x1d62568f89d8959393ad171222ac22e9592f2c250c949591165d84ac5da924a49892f2f258c47959272a388fa7e1d68193700aa9493726266450946234558eb4fcb1885122204538412ae1ac8d84ed3f05755f342126b8a526649f1222ac428972ea46cab9030a32ba5f4b697b2ea124489a111a46c9c95710a08927d0316e664a30b646cab98f10e1cc558a70de1ac46a2a14640d6352427c9c8914c41154fcab86b23658d49112304812aa9589f8fe2364bc9b9032aa8b8489292361033065189fa7246c2928a9392aaa78a112e4bc37a561c4ab9171026288197622ead9ae15d29694834d294e4b18810fe54c9189114245c08b4ac9892f246454a70a759c2f8a107a1243c87f20609f9ae948a724651a8e05d48928c2b96514e9591322e54c9d92f27c0a71152f2ea28c97129262589550af93e4bc1c52931408b4a4eb2ae4c4959712ac28c94891a2a5984489da5625c4389f1568f80c9630519161ac8f828d39224538dd9260aa0c8fa19928c8109c912b78454988891f5751420a39d648d150a34a42786715947c409551e424c8d0d70d7224850eb25c5244914755cb71150a708a27c9596512e1e4b693118a28529304ef)
(k 9 33 0x1424c4538bb0e24d84a83bd2f44c254c127e2ac9b8bb0551828b87314e58881024a62a4831c9b1deac85b8608564bc96926c43a264acaab2a2848908aa2e2845582ac9b18a56420ca70e253c3c8bb31c498d209d31ccb0c29990ea7793d2ba40c574b4a2e1514a41fc5d9122aca988309f2da4c4c10bb2748196216e598c0a722d2b882dd292725e4459951462ac4f9691394c4950892344287116d05ba561dca988320645c5522a2cc209552725c44689d12a3c8a8941204a483bc146a48aa1044a89d1494c4b705927c3bc8311640c2dcb30d24e4a116d32c2ac4f5174fc1fc13a248c14a44f85b8c1164c098d05b942594a896110e3084ad295c44a5631295a41a4810e25549c87917663831d2322650ca79412b62aca887911a24c5fca195316652cb896317694ab24cceb094898916949550f2214339de2524b87f11e0b11267788d0e62144e87f27c419430b12521fc47a462568d8ab2a640ceb2264cc9b8d31764fc0595958532a674468952e25d4ae96d10a274b088112e5542dd4945c2ac5993327e4bc9b89713a4c494869176524a709c9de45cc52b23e84ac2265da72525170c14ec8d9331394dc3c94f26256491007918a4e4a128c4992f27e9593d26e50c8993b0e61fc4b9de54c8b95717611714e4892a40c1794bd5104bc592a24ac8912a204b19994f4b69413024c415d27c5b97112a105953021a5290538b7176949572a644c8aab26086284f94e638519960cb14e28c489421c44792f13e0c4248bb2d25643688913f3145b8972acd704a9760912b22c45093327c2ecb70d227a6387d44d1f))
(br 101
(k 5 15 0x2c54914221ca192323635cb391324e40c8b8b3112204eb)
(br 96
(k 9 29 0x98863a2645c91a762dc5d89d9d620ecc92703dca922a988bb3421c41cd691312dd5702d5944ecd709889892a6b8ab0d224c598b716d13d4c4eb145594c2855136574a114512a16e548bb1264f45d5150bb44c226a284d27a1691213131c8a9230a11334ec5b9372467791b2ba1328b8bb126c085088a85486b9de508b7176988b32ca46c4dd172d21b4499852babc851c5540c2a477a3e06d664664d7065574c289524422a31c7796913116eab90721645c63d1f206548d729a2457111510247c3293b36a184a796929a5542cd532e21027797222a45c509812ca5348191335a42c9e9232e21a4408655411271a5695843c8988bb02a53124e6153b1de2dc5da2a594839030eb1ae4990b246ac855d2335a4bc8f9852ce5c4ae9032d246c6b87954413c1634ecb09432b629c9b86f2d62dcd72625c93b2da48cb18519ee2da3b86926620c398229364c52b4543690b07ba164a88a9a646c13d1f2a62ac2ba5c9712cc3bd270469ee2ac8d9632a649c9f8771261a4399522ba4540f4a90da58c9391b21624e28c8d87735c42d7109b0da9887523e638958d713e5d863c2853f14713d1465cd3b57431d5302a45ba76ae98f27e95a4634c498bb1ae614b88558b728e8d8b33ad29)
(br 160
(k 6 22 0x266142938599454ac51cc71060ceb182d0e6548951a62ed1b1491424c88aa7629298a5240c409132b245c6b891)
(br 168
(k 4 9 0xb32464bc259d65b95723e2ec81891)
(br 76
(k 6 20 0xc093108d12e30a35ca31391ae488610e21ee408ef23e2cd3125e42c2cd2910644c8191b22e1c48389134cb90a49313ac5988d0fa1d44f89c92e164409422624e8c7075a62554a2913122524a9)
(br 148
(k 8 26 0x3dd3b12b27229c5d98e5148d88a8274932c252c3c9de56c3f8594c44c5232b650cb89331622629b9520a148ca313b2cc1629d98a08731c7109198e1d4ab09f4fc2844fc599062c51b054a569785b85493e8389589f12a144538610ee214a48a12242c42daa4a625d9d610731cae9b13421d4449611764c477a4e1768f85b8ef34c6b85188d84296e50847ca125c12645a7e26c4688306b9de5586b9396042349f095a929884ac7787f08d10a4c4939ee0f43296e224629520758a2a561e4a91125b95327e35c4105488b3dc628791124fc510a712f4ac4191f2cc4c4a48a2a3e5d8a488534c166958b71152c26055d1370b62cc9f1b147c1f49c8ef5c42dc4b94220c4c4bb2c43dc8392b2462a48f8b31c4b9)
(k 9 29 0xab95509596e91a725e45091f2a62449f8778538f730a574a99692c221c3bd1720e23e5191b2166989883e8589462469891f12e12c2c5690468ceb09173bcb705188112e1e43f96e09aa28c52a64fc4893e04c49327d2b2ec0b25da0618a29c4994512e3dc8d88120642cd704ad1f27c77898a265a4b091b2165148b966163028c591ae9582ca7ecc8b72ae6047794f4c4b38d0b0a45c5850307d5d4bc813eaf8f7272684b0999156514838b34ac939172061e5692ca575152e42dd3d12b0c79de5151f25e4ec4d9a913a3ac919392d242c59a5616e9e85892b22a3ad714c4615650ce9131660c442a6205b962989d6aa87bace5744e53f0a122a8b899a06314a906903125645cb112e624256499030d255cbc86285b8bb20620cb112e34c2ec9108d685610c56455d06913403a30845214b28a90454548909b84eca39ae958b322e2dcb2a2a0a14544d2c214e28e574d49851365848b96545481b42142bc86b98a1aeb881aeb6a5640847ab61de99895a162ca9784aca91221fc519a127e8f851cef2c240c8b9a62c244907236a484cc5d5491762cc9391f112104b39852ba40cc0a2a41c2ecaea46ac8c7))))))))))
(br 91
(br 104
(br 92
(k 9 35 0x7f52447c9588f88f8979124cd2b10e10c5ec41a0e256638b30510c272a920ce8b87290942c899a618eb084995a49c25611a338e52ee8f8bbb1a0fe4acc72ae4cc89885a4e4dc91a6214947d5903c88934d211312de51c7283e89616f47cad11220c8b9072c244cb296203f890a5e31cb5a562d68388f22e699630f620c0f4b115a49c9b95e09a21620c7f27c5248a95714939456897a6223e9990726e44cb095924e1129092313e1ad3b131115089093112339150f62c4564ad47c55cb19155944bd330a59624188f98e6992311f27c2cd4f11f4dd110af29e4c424d33454224a931a534ac88111e2644d85d27c2592f2f22562569995959413d7109f55446827c9322c4ac24ca351c146444ae8632262929993b27c46ac628e4bc6109f12f4cc9708a93e58849849a3e594590a3926ab95b03d93e09a9581624f9468889b10a16c5945952c424ad0932ae5ecb295d28a5244393729e584ac842a4252cb191728e728c73bc2762b472a3e1641986711a2c4a390b14720c4cd072e221636622a85a9227ca59332ba304595090bd99547d4501ca92468a39573222349995d296c685250b5c428e8a9570ce3043f9122ae58a5609328a4ec8f8b14ad6b0e528a224ae9651064ed5f11f29625c3095d2ca20c449072d24254d157081312614bd8ef2ce574288b115a554afa2ab0824ca4849a628f85303d28cad84ad31212a682eaaa23e568d09ca12b47c58955052174b326626c5a48328e41d2f0af08517311e499632b61628f93b132988ef30a59c44842aba0f44f8a922a918a291f13e51c97a2e2568d85ece549c2628f927564212a482d87256cab84f8b59632253b11519c2c898aaa2b24ed8d08353c728ad020c2ea925745694d126d08c229e47c53446a762bcb1484f7)
(br 102
(k 9 28 0x305351de45c8f5549091114611e8494910a1064684193208d22eaaae22921d52b13323e24d3715526e4ac5909b91e3dc4b0f726e33847c8f1066584995211e266958ca16211e3043dc9b292215610b212e9b8234ef1825187b91110619c9908f2a54713515b1524bca492b10a2044bc9909330451c60a2a25e69a822a24bd1f0698832e219c8a8c12824bc42af2265110449a69081828f9a684a360f222447c1e52b16620c3b89b11e4688522a2bc24ca0851c8115e7b88d0830ec2055511e1fc9b93211e5482a54732d4508d26620cab12302ba4632cf70f61844c4849172924687716607f2351f0b342c45420c7f44c51842ca912e14c8888b15e2044289b1463598e047932204b083a8c72c6584228835a4f70f71fc2643dd312c45a47b0c732c34d1113724c4289896142424d210932ee47d591312a42a28faca0af31c90911196194ac8d3266215410c71163dc69a1656818d1b03291b2264688325c3b88d9365f42a2305372041dc59509136b082249b23c5781d88f23e454909632c425c408898812c44909311e42569088a122629791b2ca4549a9412b4126184aa99d234428ad08a4acb89692c214457849262a281548b92b24228cbb8812c61dc890521124da92109234c70469021f4484ad26a5148a9570da504268af2acbb)
(br 87
(k 9 33 0x15a4cc918ca5943a8ad2aa4c4b78ef05a2844c509099a1290976242a792b1494442a444a4e24e44d3d076112588224b114249ca093b2d2564a48ad5840b149cb2a6e242779492c211228a5daa22ba8894f0774bc8f02284a8a1424485410451744854905d16744ca912f08a44c3310915c779761ec659561491332462da84a5e26eb789baaa5d8b131a2ce5cd2b091976ab96314149c3c94f1461ed1b16f26416722495983246604b8976544a4899276838588a297627c4c9632b24442ed132624ecb28255095bcb09a629e44ca2a2e1260ea658bb25e08c5944cd2f194898a30e534c49c3a85746c2a47b1650a92ecad03c8a90ba3049093124e5942687515a264652222923d93d2122c49f04a8a146c4c94f2c627cb28a927649c918b11de4c4dc96b4ac113254424a12b208a549764ecb187b11649c4c85719655a3e09934cc70a484f9129b8a312658c8391710617725428899262304650d323c27d2b11b28a5d8a291b2562b49889b2de48c5189949c24c2ec49a6644c918a0a421ec524659332ee48c95a365485d850a4628c498d315a304a4ac21822825148f93d12644c9d949262548571321ec3a9562925449091f0ea15c9984ccb5926989772462c62ad131372c4ef03a932306419770f628c9198e8a853ca892126a5245d97746c9d9312122de46d2304a88a194524492ca1ec4383e942564394990992625690951408a4489927c46c918330a65cc48d0931c53c8d931256112a094913e10a1064a8ad5142141aca908614c2798e28a9989958c12345493a8a20c909611422c4848c728cf7)
(k 9 34 0x1020928f8612044b8a2a2646c5092a1ca26826b6a22c3f81f88a21695830a42142429110495942a2408852250922a1e4a095905da1211f4256536a184988f711b26e8a9520c71848d8c721608437a125044987b13e664b281d9463dc4083922a5c4a11a62cc458790ca23cac8a2149514c490722e53c5247284cd091765485547c3c95b2163dca684dd49254525592c20f2889550894849a854a8228a5243c93528220444aa20c4a8a20485923222584a684aae24ac4fa12564aa84d4c48d08498e0834240852128254884a620f4aa8e51261524ac409551ca25c8f9372548a8d34ec17613e176308498ab2ae1ec4f96d10229e3f9422cc091163dc574b096d2aa084ac85511a4b84448f8972ac3911234cb2a124547503943ab429887929e56c9d890a3e2a4b48f72ba564aa84d28a4d42a541079454b2a4e046aca848b218e4c4888ef2642ec548499025888588502c98b0ca5d83c95f2d21b4a087b106124c71272acad29204b25c8922a1131064acc70ce1e43187b1165244b8b30fe1564985990a4eca905988fa1248c4187931ca10c7226518559de17669848c3d94710a23c4988324242c9392f424f70f71424bc4bc424549763dcad0a92248a8955f43dc8893726442c1ecc714625c698bb282235610449022a4b121c3042464acbb2924850922212b4248990a0da8b825a761023c8a49ca176515271621663bc999132b24b81f481182458990ce21212327c77b064d45994f28a5948591316249c3c8992769b820c4dcbb162409460a4a8e5cc999712aa2b4588994bc899150f253d1b0454585214ec5990909f48cf70ee46c8892722611a27c919762268598e2ac9b))))
(br 96
(br 119
(k 9 27 0x4d8eb0e50c60f74cc9b3260b62982d8be2ac16c494aa94d2c62253320c16c41a2e13625226d5d48c266a397f22e4ac918431563956f0eb2cc2cc918750ce2244e89e166548b09450f74accd12e9d8a30749764544f8a318e89889845a766b8224469d6136a2823c9b1442e8791320550969584e9361d46053124a0ec4cc8f09b63cada522522ca998bb22a55d3716620c2ec949ae0d71d646946019912759631132343d92b1065589884da1244c1d96f1564dc3b8ae25c06d26c3c88f3dc2b98e5083288d0908ce2646b93a45cab91308d4544084c881314449722a211526ea78972e21ac9881d42f276958e54a42ad570ac8eaaa898a9a3a4565451330752d68aa823029e899a122c6929130449722ac4187527a062368cd08925c25ca112a18e288b10ae628a881ea46534a7858c72a764cd2128a266848cd1462628a9ee04848f21219d330751ac4f9293664c43b84b2565ac21894906af894ae6256b08af915514234ab2ee5d8a08e928a44d172bc9093127a544848770ea234a30ae66c478538b93342589d27604316208c668a34cc8b047a663a47292b22e51c4e9312762984ad3326e51c728f615e2e51316531c4ad2308b1464bc909372b65444b9472962962f84b176948899562cc1ec94894a42156848a113d23c4c8949622aa8988118e15c9794720d1f0eb1ae26e4f4578aea522c41729892914e2eca089b4544c55b2b20aea529593d18a56ca79152825654b2a20c54dca892913a2345889b1d6574a68bb2969094615e242b18862569d825d3b11e2ec6b863a8e4188a93112e52c218530c22ed1f0a309493a758ab11e4dcb98971ae2e4ad93b2ae978418eb27a8b89d84f1325eca381d54725627c5589d3ac638b914f4549793148c25e5d89711f31cbe8b144c2e427ceb2cd11)
(br 114
(k 8 37 0xd707b92b0f74854f29a27caa93d28a51c5593720e45ca08a59169d9232362428f84b92909e5449e9472b21d4458b126e4cc91a6211f3dc4c89da960e4b90fe58c3090722e48c9b8ab1662e88f12a1b49e87511a46c4d9512ae2c4a088b2661f8918752b2194989332824dc4791717222c3f95e01251f515292ca55c908811ae5d85793b0a295e989410c22cc5390b0b924c8d95227a28a8f84a88329e548991025842c8790af2e42bd5714e18c598d749c46c4d8b92a2484a10948570ea204ac8a121648ca092a748b984d88f29e51d292d2544c79571425847494b1ae504978478a14842849b8d71529d85d92141c2522e9722565387ba4e25259851d290932a4aa93d2ae5349392146ceb09b05e49b9512e623d2929a26d2320e284748a3132578932821768b91b0eb484a793b12935c2de28ceb126538ee0a13dc5782789948c458b31462528582f8c21664b857a4e1ee53c479361dcc7)
(br 139
(k 8 23 0xeb0d7484514ac8ab24c4ecb916255c504bb17351c4dd1324e2ae27cb289d0c24ec9b06ba768a81025cc892421043f926164548791726682aca39575cc599691065145891516534c919131572ec770b91768f8b188d88d9ee1246287508b2ac588cd05231c4ca824dc24d1f22648caf04d9691ae6a4bc9ad12a604554f409091a3b899504504a91360b45c8790ea508a0ae24eca595728e56c5d9710c75751506bab29e9691215344dc5cb7e14d2e5ad06ba9eb289e9d61372c65c94b1d62ec9e9694ac604b105ca9a2ac8a9231765649b99a27a978909592362b29b8b31a631d4144424c5c8b10ee34c898495412ae0b48d92326e2c4959d62165048a94727a6b8588f71e44ec5b13d2bc1dd6510b10455545302b08a38af1593024945047513e759150d32e4e9)
(br 149
(br 117
(k 8 29 0x31c51ca12a42348c5896931cc297f1664dd3b1164cc8da5226eaf87b9814f4a587bb1e15f13d4eca59474a52f2aa1092841b83d2d226c2643dd3b26651c499374a44585998ea094d19a0b4a7684a6209f13634cc7969166554a69ee52c999772ce46cafae612a46c4f9ae13148d5712927a74822d4704089d3dc5987b23622c3ba1215d5bca598e35c2d2a59474bc4bd5719a5052509f2825150705b5294ec3f89d1622e44ecc52622eca695526641c6694b4844840f7574a7a460f727cb94a41d9070654941ec45a361ee6395e1262ec5b52116229cb39632aa534a089d1292c69e95713d31c669334445149e8b09d24c527)
(k 9 36 0x4bd3b3dc5d8a29631ee47c33a8a59cb896124a554ab90948caf8b10834bc4bce908a63c9089da9a242a08a2a6e2125195e28a26c51431c5495e7b91b2ae48ca584d9161eeb1a9e1763dc4f82d8c714f1635143a8b111257831d4f425290c71e42c84d8c73a44448115427a5848a8f71622ac5d95e9387b81d85dadea284556f24e638b10a09763dca913a205310328459563dc5894f0f666c8d95e2745190b4cc31c330991454ec6316628a12f205090bb2ac4595f29e1024e84da76498d309d1452962429d93328e8f818a9a21292890b362ea268408ba921171274c7a3e49d310b7902485610b322ac283087f2962882048f98e494988b330a63c4e971242224a5a5221647c3f9d20c72463f84c98a29c4488125e88828e6390b24618ec597747c4d93b20e61453d3724e458598a59ee22c4e9521092627b8a90f64dc4c86387b1fc4592f2bc06c0d64f8c73dc278631462cc5389b18a1643089713a2643d94208d1025d44c8ba9061664844f87f212c79ee28a8383d2223143d93709d22c932e42a4a082c4a94c46986b18a29c3b8a31362244c898916444424bb0bb2822a493961484839373342421a68a89b132948890d3222849650bb5149b88892122a1243294f5ec24cb90c9a9e45897a3613b28c8d8d320e42c3fac62525948aa9649c2548a95f2ca2342987b13658c3b869916ab88d8bb2ca5ccab92705a26c298791122e4a109305bc6528c891361dc19495142264248bb2bcd7))
(k 9 27 0x47c47d2524646c2845ca1255c47d550ee0e920c5495e24a50475137246a88418c52e64dc2686313a22c3589b0ee1525088a95e15e9390b1a62cd29016d4f51ca286511526c252584f726e5349e9131d22543c9421dc3a4a29152bc27a5ad6328e3f82e54527ab88628b227a27c750c515e13e509d62122129e9155544f447d3b544454284b295e234549451473dd4109f42d5d0419130af48d6714b4dc8d93d0ea50475a224c413e20caf24629e9d94647c558b30ce56c8596b2464bc9896111f26224a47d854ec4ed733dc2d6106979411165cc519232bcb0ae213b20c7710714f3dcb09372761043b8890b219cb994209f2e49317312912f4eca790727c2852726e7584185349f3dc9b89722a4d8988a79ee4ec8d94b25e4dc99aae09b31c44827d3725e2c44b93b2fea795b44420c4f93b34c25e4199a173284504194a8a6e46c9495e1092bc97a221025855719d2164bc2050933449c7b844a3e2c8988eb2124a4a59525d84f88da22040a761dca091246c254a14a413c9d0fe11b4a4a712924c13e1fcac9272ce4dcada52a58cd2622521469b8a124e1fc83a2a15f49c58d373461dc4ed7320e2769797b12946c6688f12657894884a225d8508b9926858a08d316f4ec929272624dd5735d21)))))
(br 116
(br 105
(k 7 27 0x53d4f2163f93d12a5044f9261dcca9592da22a3e84e95e8b8a51174bc24d092a24c44784bc9f494515130a8a0e12b2e50b4a44243b96629e5bccb04e9314ec8393917244c849572824944ed2931c3941ca5c8b110b4c4970e52ec3686593e4ec1020b22e4e50ba1e52926a12c3685f0ea1f44487a4543b87295e5646044c9151622249505ca62848a492b0b94249a8771842e51713544c13e6253131c2b42bce55451f)
(k 9 29 0x89045c919d64bd2b226554419025448f85d84cc811164a43c95d12e4e484894aa2454eb24620c2751317277848c454933ac3a92710625ca8ac21764f847ca51442e423e778c25185843288313e448491725789c88aa5659884898a46134b09512722ac204b32744184e95a18a8495b0d60611d64e8f29d84e90927a56c48ceb49c27262862a8e56c359732625245693d55c5941b4518b30f23b87b2b643848c98a76548918fe1415249197609b0ea18c5193a15c26c8a88349cb69451412ec24e9e9234241d63188329e45c3c93b27ca109397653c4e9312464dc1de8aace2769a8939352764955b22e31513027c9d0f6154810a205b1f49911a13a4a88308d2b420e418a328444cc50810a127cb593d1060cc569312ed1f0830918b2ac6174308359023f91307e28d1f27613e628274a1584bb97208a2265449b94f2e61e48d0ba2647588b1171ac2b93b1365dc3d941146314af31c3bc8b85c92620c4084092e1dc9389da3e58852872827a1dc5897148ca515144c4993e13e3288f2ec5584b90e3144d449ca50be4f48a9521522954f1352665784a5272c2504988631264e815ea8a6a4cc9d9272d2564459093024c4b8852aba2bac28c509494a4c4b11312125482ec5387f0c2284e516321c558934f432a3e09ba264a535052976224b094f1265c458a464546289d3ac3ac7289d2ba59808d15e52a7a8f88f8ca1dcb088712651cb98eb166a485bd2509d13149c899351529188313d42448c53d131068f8759411064e48495d314226508eb4543144e95e6384e833897116b0875a6e11eaa8a791f11e438ab1232822c28a98e22642c439552cc49c830eb394274af45ccb))
(br 132
(br 92
(k 9 28 0x98a560459269082bea49165349d885a8a8f88507f16b3dcb3166959652f2524449570c25349989889a97825ebba56889a610b08fa16909a6b187ba722224a475842d612364454f51c938af13a4dc4a424ca3895a16459ae10b22c6b947272594978990a247c8898a1ae28c9d91f1312bc9f0612a44c46b94712b25e584a39133144453928a1021022a44291f26651a5209323e4bca3985082a494d28a4a4568851524cc31521274584f73bc1a6b893b0d7276554a6a4251c9193912f252988408a616f4bd3309358442c4ed2f1ae2a49c89f29c4849d26e49c594ef1367288583bcc54ac949212ba216408531662a44d8a511a508a49210a49ee2562745189b51c938e524246c9b94d2843d8a7a76142408959495142843795515a23d0b02bcf74eca78ef27249c9b87918a1e8899235c44ac2cc418a32a44b894aba26228e9591310630817ae6292208a3a4e26290898a9a15a7b92526e4ec4ac25d313360f4284a4a164ec9ba8a3151f04f8832644088d0cd12e4ed1f444c7)
(br 80
(k 9 31 0x834bc21c1d4af0ba14a24c578249125d87f2ac2889913325c4ad1b06127444c7b8ef15c8585d85729653c9e96107614cb18f712e44c368930ea264a488327c15a9192b06613ca08ef2720812742c95104f394568ef2cc42d3d093a3e2d83e8c62567583e9233dc294c52563b86f2da2b4bb83322663cbf94927a14c938378c63dc44cef23e2268597616647c3194727a2b42e89914a4b88f03691a0848f96f2be15c858d62260c67592327c47c1567b8bb4ac4f94d14151c3dc93a4644c504b2ac22cac290612b49c9c9410d65cc7588fa262b47284f0ae5784a4578970de49c9b8184f712e4e4ef4ac5055f10b154b688585791a51c2bd8f10b1559716d6141f56106153c272578790b21844a93a3149e8330ae0fa42c4f28c42c47c7f0a31849c85b06294642c599ee18a524728951022a4898ad12e4e8599d6216358728c61021d48321cc70899631024844198e42c538930b0a6e484998f72ec27a9ba921ec3dcb317f47c4a48591b13a2ac3d91214a10627cc72b42bcb99390c727c9e8ad2a429c5d8930a631cb288fa162acb996128216542c438af14e15e1f4b3a660b342c998a723e20a4e29e2ae8fa4614a56815d3d46ce532c15d14f1454ed393dc5753709f2ec252a29de252558a789f3141767792e13e15612a4e6392f1264d84a493083139254a6895a421494bc469735444ad6527a59c4442187f1dc24d0b0a612f42ca39ca2ce93846ac65d872a3613c12a2c6728851065d88f16346c368a70f21ec6315e17613a4dc2ed2b1562a2bd83ac4f51cef0fe09d4ac469372545784a94729e8d808152d29484571473943953d09491b2745594758c4852728c594a3a2627cd7)
(br 101
(k 7 25 0x9b8a50aa9524e8d31262cc89899a36a08f723e10247d490a52aa5e4ba96d2ae342a4a621e44e485ae20c72a4729d621c2a46399a0af2a4ad18a584a8911044a6edf9492624f9612362664dd410549592969ba5228230829b122ac4ec8333613e13e62aa255c6384dc638a515e254498d327c5d9891568f9710ab0832a4f702bca9274638bb24629c8591b14a2acb08859ee14a949512b41521124e93e2b46291b1023c8e548442cd7)
(br 114
(k 6 16 0xc70c71dc268af10a13a6b81dcc71062bc698821269986b94e27a638ef6043a89315e5e4a499147cb88792c24c4908bb)
(k 9 27 0xb193d047cc713e274a3524314592724949388131c8311f64431d3122623e9188f8639465045792f10a52d2926628a5244b86b11e25456933106544428c542c538930c52a27588f8a7126314a485cc8b35c9788212a18a4197728226c1dd0b08d5243149f0d629c9992f1aeb384acb398e0b798e95a3e5444ecc513e214499ee29215c9989285731456895a822669489c851a2251c56a5e2344449f11f4c415c978cd2825bc418af0ad444899ae778858529ee10b294a5a3e23ca888519a698498889de4a48583bc3bc6122c8f825e5d96f3bc15cb795e888a096314647cc287b216165290778ae2ae979492360ec7b90b0f63ac950574954ac511111de35c30925045544948a094a1ae4c93a6288d88f23e6686b82b89d2ba1ed111ee3ac2755128a29c478ad27c176889572164cc939652763dc5189713e1544e9492ba2948f9021112c235c498af28e21d2908a126408cd34c892e203e87b15a254b299131d1f0c73bc4e8a708598e2b4a08bb1de4bc4f8a71dc4486395e0c24989292927248c9992f0bb3bc31d5d14e24d71040a165048d93729223e4e88b09893a2ec2eca31161fc7701f4a32ae4f4c70fc998639ee29c4484f4c72bc3187b9263ad2b10a54875823e54a5604093a548ee0ee9c8ef1063148898e3343ac6695a27c18e5494118a584f710a1111d4539a65984e9292163bc274f713e23e5d8a726624c978850bb0b79612ac3bca0a522568d8cd0af28224c9197612915622cbb4442ad631110cd2bc4996f25649cd70ab42c2ec918931463dc9f3141768f8eb0da22c4b8932044787791a1854a4499551165f4b08f71ae1dcd30ef33a234a095509799a58cbb12e444228eb2c242c7b88716126e6b852a521265595a28215e519292ae18c9193b23e25c8894d14a2049d0859ae428a922521)))))
(br 136
(br 92
(k 9 28 0x69889045c41957594469ae52c0fe959a62763349a959296c489aab64597706999a589130d31ae5dcaba42272918a3a621a65988d8af0ae9b94f11a2944c9312b61ac5386f11e20cb38d322c9b94b12e214588b34a40fe90895966554ab93515e9788a93a1462bcc5014428ca392656d153ac55cc51472743ad292760c6b18b322648c9788992e226589de090a764ac9795908d4c4898b19666989598a2bca7a3e09498a51c989232261e458ac624c8b85895e1462761de4c4aa85b0890f2228812b22dea397b28c58d171426b8a7a461244e8b3454978a70a3226a5822c5785114e264d722e234588b312652c4e89e1024ec2bceb25e28e4988d0fe5ec8b973226ae8a5a3e13a4b93e2922729a8554959231fc988ef07f4dc598459464ed151235c41e80ca4ca7252c8a9490814ec292a38ae0f68d840a4227220d2931405728e95a9e3349a89d14634c898d6a620fe9b898a462624d5732768f98e1632564e48994734d33)
(k 9 23 0x5922a4e45389303225c5d826d3b124a4a2e454578ef2ae56c5194f0f624ceb1290e44e8639371de48c5193322a29c9a89b126988528ae8ef2ed13089976448368bb1d644c5984ea723e89da5e15e3ac518a51e4164a088908112f2364486d16d5ecb29464c420c490951fc28c8508f1569c8485632944e444a2e1023c82ed6d2621468a88f0a657852877a721e51313e6b8409212763bc0af4ec9e95b28e2893329625c5292f176949b10b24c4cc8eb0c71e40da5d8a30ef2043c88535d9512b1d607d2745595b2b22cc8f91325e4f49b8a11de295170810ef4a4d70a32540674ac59946274c50c5136151334a093913aa78ef26a10a9e86695e1634acaa95127a2bcc8a3e4a42ee48c574ec1fcaa88a93a758579414c41063f89d15a21c9489b1155648d31c22a9889d0fa3ac6b8a72663149f26458c23ceb14711746cd312e28c3ad2f0cb27415e15e9093534d2909d2669b8979294c444c8f9762265bc9d95d1664d49597d2524bc98a7226c45cb797313620cb48812c246c9599a13a3ac8d8b313623c9b8952647782b95726652c8d89707645c408cd314b1))
(br 92
(br 144
(k 9 31 0x578628c3aaa5ccb393129e9993729656d5f0b64d427299a525dc4ad233bc8d862a0e45c9385092b166204f715920c4ac584f713a45c9b927146156418a91422342b62bcc53ad3b05bcf72364dcc547c126998972362bc3f95a1022850b0ef23e428e508d1712b61fcac9492ae23448d293dc2147b09b07f20c61c1e88a27ca48b345415e948ba2ee2ee4284308a20c4f87b2042ee3dd2314620c6105d048c9f16d3b31424e419390a35dc4f84198a5089d8509668586b48d1292e266cac9062568593b0830f45683157128c9ba3e638166959393ac7b82a95e16c4289d1522b472a5e19b4ac1d89733e4ecbb85ac9da567b84989e12683967094a9e57c3f8cc8aaaee53d1f22c4ec46d4f39467c759572ee5749d8a5112040a5649a363dc2f6c297d2ce5dcb6a522dacc8ad4bc41c9da720e55f457d611154e48da2e11b33645c9495947c2752f2cc2762d98e18e454af34c14653834d2933625233261c699464090b24c20d272c613e4bcc5083126ab88a869a163f85189327455c85877aee4bc8523602168445d592525785189d08134c7787f11252857881284d7)
(br 148
(k 8 26 0x428a5a3e574b088f9ca4098511f20e4dc9783dc8f9a659a924e41ca2be95a9646cae9472b2b893515227c4ec2ca14c4da5651c34d3b15f1ac4189f2042164d4a395947c9396d2c214c4d9154c427c2144195f23e2163fa5656c1854710b39429a9208fa5648c9b95f22a49c56852ad25853120e14c209652749c8d684fa625ac858268ae0fe419075c42e28f98a638a787f10b394479471314bc5993715227c93049a5e1a69d9612624549988fa8e4e4839370759167b8aea6a49c4f962698532c263c9b98511f5244d88915a4acb88eb20e3dcb391b2664bcae939082314af051c7b86b13a13c20d2b1d64687905727c298632ee13a4d87b94614662826d2b42cc709c9063094214513e4e5230c52844ad3109639431d1f15a4bcef04fa2a28cb9885a9658c4544f9672de3953709351c204ef2e24e4274a113b41c9789d8a14944d450a4e46cd7)
(k 9 26 0x2e9de2561542684927c599ee1843149911a1262c8c59991ee58c448af19a49ceb14a13e5093515a5889d14734c548e50ad94529e7b8a509b314c711713e235490c535c11a6391314a1ec598a9266274850a392b1de26a8a962524338499ae21451ca10a131c7287b93e1461f44e8a50a318c5945b0a131c59893315612b22922ae42c5dd5f28e1749d88a91f11534cbf96f2c62ee599ee0c291a562929c869840a964e48995726a97845ac215734c4792f2b44bceb08549c9b8379ae152578a79470b1a2a9592727c508c1a56759792b64dc5086314928cbb89716652cb18235492745893325e4ec7b92312347cef0518ae2566247f2160fe4f891846b5a48c3187905e5349390b0a94d4510c28f82c90a4ecad8959424e8929154e42bc23432a9e4ec3d96120c4ec47c4ea6a56827d1f0f658447d0b276256939370c615e898d609d5dc929230c256c858a611a3dc899773bcc712f11631c31d7325666452d451de3dc5492704d27c1847ba464dc6b8532c27287786710621648c9291326e49c9a98e26a4e8e526d31)))
(br 137
(k 2 2 0x24e3bd61)
(br 76
(k 5 14 0x10e3f94a3bca887515a27c728af09323e394d34a43bccd13126c6b8a1)
(br 88
(k 9 33 0x8122c5995b21645c8f8f72c621c259691062b43ac8f047a4e3acb48932a25b4bb48424c2727791f1262cca8a4228c5d83bc26e449169087923e51ca88b09314d422d4123c22d2b08945c484b7902668bc8272528b22b44f84f9d6908932742249c8af13e28c7b9332c620c3ad6931432c7591f0952bcc096d46c22e9d8b0a62224b688107b889584ab93d27275840a82334d308b1de124d34ad2127a2da919152c641c4e5372bc2249317346c13e499021a643895aca1de4bcb30eb1343bc34caf6043ad3513b12672825453a767b897a6204915d204d32361a6a58b31de51c43a3e08b0fe758af1f4276758f714a2b49d0af1dc2764b84195e5092711e04909396353c1d88a9275bc9e97127ca095e20447c5790734c2c84e4a51d434c8709f2b449cb326224c17b294918b21f44f9d622a49c52a8e65841c4852727a65890ace1d6a389ba623dcb291f1ca4bc958ef2ec2bc9b4a412720e42c8a91719a6593714624c8f85297621c2242096907624caf2ae9a89aa821291d6659665bc8d84dc4a47b89c9d62c83b97647c14caf32c196479062f21d64e88f17624d070cd46c32c894844e4ef256394a9)
(br 105
(k 0 0 0x0)
(br 156
(k 8 23 0x2345db1222a3ad4113e18e529590a0a522c64ecf714e24643891a2a1523085296624c2a47b84a8a920e9489315a15ceb1591314549f2568ba9e2469d8613dc9b8a0a4e2b63acbb0f727c2aa46a6256452451883454c7083a524d8939ad2b24c4b98afa9e24c8a8611ee41d33484274248a0a526288a9290e56248b9ae082668524524c70c74c4498a70fa1ee438cd1425496127a51ca28d718a3c81266588513b2ac778bb11e0a24f929484dc83110e04a49f32c5da4228c4789d284a28c52c244831ceb15e5648aaca1333144289316645c9193119a97951)
(k 9 25 0x9b8759761ca8f88315a266579070af23e41c8a93e302b2898a1622a29e8d8ad28aa084c4e52da2465784f9d6504538988c257444a4e1662e2216988bb13e5286110e49c2ee5288711e27c5153148c1ac5d87728c2ccad10631e46c7b9232bcc70918c711f27c9389d2bc409470c706648c469273ac2bcad1663bc3ad2b0f642ca125e11f2cc3c82954911527ccb1462bcb883c8ea08d2164bc4fa924184e8eb4ac5687587598e5d8c4a4e0989764189f1025cc3a89315e27415ca304e8ef2c645c9da925049594f0f627c9b8b229cd70cb146236274bb0d72048902b865ada6b89704953c4f8a798e274c084b88320415e2c6639371262254922a9d84f96149c2098a13713e6385043a91f53cb68918ae1e4449330f625c4acc50c512331c9f2bc3dc578810c252c4b8b32164386584b98a5292f0a510e26c3e89733214a4190b1462245387525e61c4e8f749c4986391b13a0b43144989d112a496b2c26344bd7107b58ca887d1ee41c9388d19656ceb0ef0c51969b8f725646c2752f24642c8f9352ec2ec4bcc084a86616415c9795d22413b1542eb5258c939352e257c3687f0f23e85456d26a4ec3c8612c61fc9385a518a50a320c28c1fc952bc20d0b13e6ba5213e13e15e27c89294a082095a14a282209d60af2464cc7593758c4dc9f252ac88f8f75c42bc528834c409f3dcaf1661664e8a514663866c5799620c99aaa1024e845082234cb0fe2841c8f722a224aa89992905e2343288f07222c4a8ab0fe104af2361847d09d8f72cc918a34ac3ac20c99a4e24e638aa8eb48c8b91b2ec2b42051510646c8f8ab18e6686384ea7655c308a10cd4545195b14e4cc8f88f912bb92f07b94a2ec41811e5290627c638b32e2554cb14224c458ad42c166454c725228c47cbb0c742c578831264bc872a521))))))))))))
(br 85
(br 117
(br 99
(k 9 25 0x444918275114a4294f7061314838b58770ce3b89b9ae45c55c832367b83b9ca0eea38a093614c07ea98a49611a448c5304262872a0e1471dd110672741fcad2844fc5ad0923649c83a7a21214e48ca127c4842649098a142108450ae27e4687b0a118aab89f19a2b41b4810c54f4204852064444e8e21ae20c468e513e2642b90313a444af0b30a70772744a46920c338378a7394212779272b420c4e89b20e20e3993e28e3f83983388313a368312420da568e509d49ca11632a65643d8452aa1d41a481132628315470ef265030a118a579821212ae46c1846928435caf1552745dc939473bc62a2a145147544b1a4625c8b9a72ae28e132418951ca4e45083f09ca8e5694e0ea48d090ce1252749f20e44c44d1b0a11470754dc9493a41c458672368a8394b186713e4ec9ca52bf8a389293d13646c830fe4e4c503893a13a508992b24d46095e74810292aae19cae9452a24e49494926a1428a8aba461de48c339494244f8f724245c839272ec0de1fc5d13d0c1242628628ca2ec830c528225c5787a27c3dc579030f62147789f26c2125d8f75cc55c7791b4541bc26c5784291a1943b9062645286913e4e8ad8bb41ca9)
(br 102
(k 6 21 0x15b27e1dc9c8692f21761168aa2e1d4a387f09f972539311664cc45cb12a209c9492cc3786915a5c9ee2224c9030992065c4ae95325e276909112a26087b9312a42ec548a9a2e1d45896527654507)
(br 98
(k 9 26 0x25228451ca315e21224a9e961286505092527789514745c830771de11254aaa091a52779171ee438918c11292bcb10891422643bc948952121dc439063dc4956713a1de548960994948a93922e53894aa6152585491392e429c670c12cc19d0304f28e4e52322e504948b0881081304a09294ecad95722624cef1252bc8d93310313945ca488113a9788b8ce54c29c9d95b2ba2bca49411412e2304de8b94944a8a912f42451d132364cc51d294fc12a77a6e13a45cb33a41122953b26648c5552f12621cad8b90af46ca187ba4e4a41266090914226c7502e9122c43d89b1fc182978ce22e4e45cac21de45c424f7152b88a74841122642bcb124e134751524b82bc748ea8387b8578ee28ca19332524541dc3a44845d0893044252922a9b9de44c25e90a4607726e454ef252a382069296122a77921246238528ae15e3382a54921c4bcab94945c3a4970af0ce24cab9652e222e608810d2284b99721de45ca709093914e509692b221c4b89525240d270931428397627209708a448614844a86d0ee1d44e8224af2ca22ca397327a55c928a0a2646d09089172348458af106594524a145c2425c890a5e40884941264d7)
(br 138
(k 6 15 0x1ee2b423d3720e24c2bd1733e236b786d0ee26e779570bb2524dccf96f2a24ec83917236a383dcb95ac4a89d)
(br 96
(k 9 25 0x14ea3a8228214123655ca725e4fc0e24995e8b88da469e9450bb1caa8933091a7e4bd11133484849310e54a451c206a38ada421428d8a0a2e5392f49c1caa085397345c5d9332a21292ed211373a5070810da2de8888193f09892351caa86d1ca504a2a7611493893a2e2cca70a756c9085cc1ec4f8712a610c418d20d2539111669da52252478bb95e04f912888e92762de53894aee2a44a527147504206a393144c444948be2764789dace28e9b888aae2bc55c88a2e0d2245212c41cc9493f2c256c74941262514849212264bc3b89d24a4dc938a91fc17451c928ea45c4d92f26e2a4909631221124f8ad28426e9e87f2de50c2b8a72ce49ca394d28a1529883b892856a824c5472862444787f2ce898b90891133a4888b928444455d3156c4bcb285724a8489e95b45c56d211374a44948b95e5d9de15315d4ed211764dca394d27a514c085552127e1d4b593d0a124c33947147176b98915042a5312a213d211234dc4c9470fe2a4ae93d1214cc938a128246c5449d8ad60424c8da0e1328b84ed214bce5117117494aa88da0e564948812c22e445caf2a65442a5235945cc9995327e15254cb4a6229cae951236ab89d89f9572a4c08bb0bb2bd0904792124e4a4a3a762bcbf92f2f656c4ed7326e5ac5ac7712954c49c5895127633a909732ca4bd230af0ee5184c4832824f49f9372e654d573bc4fc4fd3b18f1427796712349c2c692a421125189da0e2769789d92154c1ec1ec4cd2f11a1748320e54c518bb2bc18c9792327a8b93e2524844bd172ccf7)
(k 8 35 0x12923c9d8d20cc468570e611e508a50e21ec338a30449752ec1763949d8670e22855b23654d2111120e3289b4bc1ca20e909252e4851211b4394485091dc4a4909692da59cac95529a54ca1925262194ab90732e49c9a8ea0ae3949095a28e458484a122249c5292a2262548392524e2049116d4fc27e2ecbb96b106234b925e4948d9070da1d44a89314a1dcaf06307b4449f1111424c4990a125e56da92e25345090715e4a44d96115a554ac96727e5ccb18508812e64ec84aa6122369410ee49c4587b48449c950ef2641065793e12f21457a364d4f70848a9a26508518ad224949072724d42b88d08aa88285490de55c9a92715e4e85c8ef2425dca70b914758cc389d23649c4f93f2765cc4589915e8b8888849124d53d))))))
(br 119
(br 99
(k 9 24 0x4caae7b8e90d615c1592913a242538630428f6056d38a91d2284b983f60c69d1f1662ae8186b8ad23e27441afe2623151303e84ac8d284424989d25184088a0fa2b83e8d22fec293b05313124a89889a122049597355c4247491f262ac844c51a124a4a91831523d88f93940c27458c89a1228cc11630a3424f751c21c2ed090f626cc88470e62bcd112b11117649415cd728a454598831eec986b8b78e69d9a714240c514a882b206bf96728e4fc3451307b0a921cc79131764ecd380feac8a52b4548b797640c3e87e8f827e8f84ca4a1288490204a749372824d498812a2a163494a09371ca4ec9c8a526235c9aab2099564c79351f43a48f9762624acf71312122bc8a89b2766885d9472624ec689731363dc8a937256294a955d531131461f49d9270a92bca383aa5612c274e509b2b42b45190e294508d148c628830f64c45195229c2769493a1363a85494a04a8884544189b4447b95124e4c84ea8a04a8986286293203c0ea4c93a25c2943d0830d2284a90832044e4b79ee849491060f4229851ee5744b84b0e284887062a122748a8f72a42a49ca422565787630a264284a0a1226c408a328a5684c9ca212274264c50753dc4243dd6f2b4728a73043142bcc11361ac538a51ee395591531730774ac8fa12444bb04d93a5b4348a10ea075455132822769483d1822766283aab2106a28ad0ad03b93a285250fe2cc89a123941a4bb14e7488984b93a142518850a32ec28d3114e26e8a95935c1fc1fd272621acb197b2120be5d85693628c9d9233456b)
(br 89
(k 6 17 0x7f122848a111e7b8a922e4ec2449704d49c49d130f726cc1073099244244b91362b45288740c9c84e92614e72885)
(br 157
(k 8 32 0x3b91712e1eca188f1635fc2b9552ae0a18962820ae60a4ab28b91620e4898d7a465244a92109716f49c4595332e4dc41a5227255c95a222de52893843ac669caa8548975ac45a3e6283d8b192b2c4d10830711d49305bcb927e9496535caf0528832ae4445647508340c5652712611f15949c8898a8488492a4d4988b192b3446b9492bca284f9274a53d060a3e4895b123060ade2b2515230fa2046749912a3a454860916294a988732e4252912655c45cd12b67288528e15235c9d09b28a5644c95129a244ab8959574844956309623c20d4115954caa9824d45295e22e4b9491534249c89d11618342460d2110e25cb98b915932625c8f89513a2986f28e2045889ca46272b58993149786310a24cf70e529c3dcad)
(br 107
(k 9 31 0x424468af0af54c4bc8522e1311225c8285091749e8770da114bb2a208d285410771364f4a893111625c9b8af27e55cac8711263a8454519724bc729592a2504b186d1061dc2e52722e4082853918a54449c772624f48aa2618a1ec429570e22bc95049a1245444c810ea568142a49761c456a4a29422c498959650a3ac68a95908f15a51cb794d2b61dcb495312b5749e95945c4e5132a22a25d4ae9694bc4dd292ec1025ca7e0ad2c62bca12524fcac88b12e3a84594e888538b1a224c42486d15a214489571ee2bc990951762045683915e2449d10911751c0fa59cc8a725654958cbb9452828a88aa7e22ead9510a31513152f12e11158d131114f44bc950a989f17618a5189f92a8494529245445a5212b58cbb9452b2425570628855049a93d22a254aba4e222538508a4a527b8a49ca08b9424e44a97648850849972244ad1172265284093a12f444949324481121dc478ad2825d8498a33dc9b9110ada12a89671062a2a1862a7e4e44452915749c9889b4bc578348ad0af2e5151294ad21)
(br 66
(k 0 0 0x0)
(br 93
(k 9 24 0x2e97227c228410a51243491324e0e63a88b0da2544e85c91324e27ca90613a43a4810348a517258c5d13e1fc899422b226e0d20c44711f1cc9081ba5e15c1cca712e8495705712e898848245472de5151f0894bcab87349c24e4bc4bd732268485311e28c4bd571dc504908b92221dd033044f4222418a12428483788b13a4dc4b89f1424884887329c44c6d0915d45ca6213742426eac89ba226094507e40c24224e8a9824ac889030c12e4a2850cc510684814d7747d6b1252628988891e069174a512124c9a95e2420b08b92de5352149c8995e4bca993528e5948f889a221729c8958fa152528932928b8a386650926211e48a3e4acb5851a4e24e97828d094842bc9ba2e28e4251311f15e16311257aa622a958292b19571125bc959214dcb392215e818848af206938a39091474c5130911532a284884afa97849caf45c5d0899091172bc908a3174b388928a142938e6224589652564bc398812b62c68bafa49c2b8970fa23e154b79650ae0d2888be11e57817c8f0d28a88b89764c46819916242b397223e54c9795d1310daa28732ae4ac8b857a8215e818579314544bc5791f16b4c5211030891168f88d2e4a88899210af5644f531069204369411091cc8aa226089796328a2124893522a49c899412a223cc89652b4d1)
(k 9 30 0x418989ee0da3a8b5a42314c112a2248b8b5a8612c2a4c52fe106a093f2565352115515d5ad650694c41155ad4128a4dd3d13147c45c9949c4e86293f0f712e4fcb59675149ba520ba22a98a262565293508b89726e4ac8a9213051129212b4848b951312594518752a6445391260834ac49c146448970f65dc5287d116958b59422a41cca198312c2a5553143057109727c2d6608933dc4ea12020d0913e9298a4a447d4526245c9a9d20a09292a41529892948cc11d244c1d84f92b4449c8389292563e891a2e4d4499621232d69388fa56264b294d27a54c88841891a564dc3e83aa3e12e4fa622c62255109f56454545292424499a218a28a424898a19392aa54c4d92b2e244ca288aa22919311424f8991113441a53512622224e628931ee58849d4328a1453dd531322c4499352924fd290a322e8f868ad60890fe4f91a5c84a52112113f4a4a995d206284a293948c9a9510b944c498a5212274e505d08a9ee112908e921222aa0822d152a63dc7f06d22a3dd6b16212e455113049a8a513a24c91)))))))
(br 107
(br 108
(br 99
(k 8 21 0x4289903894644ca9a7e27ec2949051876508508a713a2222853f17c444a988213e09d27d37236a8844c519832161da8211a08528c3b26e22c3a8870e25cca98831840e65087113c27c528939250ca55c3d9324084f85322620c2f84f1961ec8581e2b237aa64f49f92b0ca17c4688b2d646c3d8a712a63c2187310644d1703f22629c8d8690a615c429152e620c8b86319c2d657527155226859392e2544a4ac64f43b850b560ac5d9a30f764c3995115344caba4a2ae51c204734ac51d111130c642d371464544ec9582f14744cb98672a69f84e5612226148a94d2922c29289f1371cc4dd3d2561caa9a2eb78b98f732e0e62744a8332ce4e49293b27e4dd5316f45c3dda30f758c49415d1744c3dc4311b2225ad8316f20c14c4189d1acaf)
(br 114
(k 7 24 0x14a09c91a14a428a3284bb12b26e848690b88651164d4348c25c8a4a7e56452449d092442e49f0855cca114625c579a90da1a4329351126749e8912aa5a41428d94315e245494bc19630a5213d25625ea484f0be1049f89f0de214a10ca26c449290ba564348912541044889706123c368509714bc4f8a30f74fc812a213e4e899)
(k 9 35 0x27e12b1760742694708a1043087510221447891334ac9354fc298673065dc9493b2c628c29c5f0f655c7b8b1a8e23cb92164589f8bb5fc46ca98935bc252578da0fc0672ec348450ea8b8cd21255c4b8f70ae5d4578831263783389f9161125794a26c2ec02e942a991326a11a9388f2b21acaf0af4444389310a06d1742487b1bc23c46d6f08a1b4890a11842f93f0571c51710228c7705d5531dc1c4af1220e65c9434bca884ac2bd352fe42c478ce15e0af1dd3524e4dc285390821452de50a565a44bd292125645d1092c65188d90b5448882092215e1228b8d2102328579170c629c4390b0c22048910a4a84fca32a645c348a109111a284234731065788b05d0de564f70971464093e14945c889351ee60c519431265444d93227449c12a2c634a222229c8cd212959a11292745c84a94a2649294909f1324bc3787515e2945d89d14619c4982952b254a11116442a64f91319a46c7b8bb2042bc4189f2ea2046693f22a22a44c3786722c4c84453d46c2ed251115642552713a8b8b289f3125dc8591324a49c455592ba2848488b915524574abaa64a42f841a365fd810af13e25c4e8451024fc1bc8d89395e1a49f89f1328b846d171492bc4bc6714c1552552b2e25187b88ba7ea9845c675754104a8934fc1f83b853495174af1721ec4c8ae8e222e444ac87317640833afe2d24a40da8baba9788225ea88958972c21944d84a9121ec4385322620c928cd0e612a3697f05e17c4dc9592522c6131422650c4189329256c9d9472228b86f09f4dca988b93746c308b789f2a6408972ae3dccb)))
(br 132
(k 9 28 0xee9b90b1ee274a888923644c9292709f4bcc51494c418e888e2256112574711165649895e0da4682997631e0f6888a32165f434a4204a912274c51574849312b2142bc449ca1125689099623c4ac929270da1c4988932163dc4792f33416f1dcc710a32c8112123628ca988d85cc771ca28d2116f4f44d87295a1b41d85d94d49d2f10b22c4f4b595e12f242b79812ea5ec518205a126e60488aba584c388b2c62d693a5607d46c9396f30e58c4bcad51c255570204255492ed21116106579ee2c64853f13228e3dc4acaf3341744193e13e6582bd2b08b0af1f4b7aa618cad8830731161849c8af0ae274ad93749c49d132360c23153f0bb12c18ab7a2229c06f14d6f236a3850490a7e5198e50815e729474a4429210284bb19a26446957204f70890af3dc9f08b1768885248126e49cab8a11162347bab60e515a54c9b9760e52ec851493dc6688b13e8584f89322262840ad65c8224b912b15a4a85c90255c9f86d13e2bc91)
(br 136
(k 8 27 0xbb24250c9a8712724ec988524bb2ae544908ad12a12a53863a522eca393d26e50d6d2a22b4539392764c52f0e2b784a51b28c45826434ac61cca1866aa626eac84ca262344293115a4bc35a7e0a30aa6293e0c520497097976498518c515a2ec4fa2a13e4ecac88b12e12a9f9122722269a97f2764bcab83114e2049f8711464a4448a513e25c8f0a311731ccb0ae4bc3692126a4fc8993b11245c485152ca064a884a8ea27c3144598e242454851325088b996069314cd0a110644c989692b232c528e21ac4995e1172ec5784691624c5382a65788724256c178932b2458cd0bb5bc978d24fc4c89f2442bc5bc4842e9464f95714733422d17092214488c196f2ae51c6287309325cb59214540ba579170c61cc154c508619c4289119a55c498d618a8d89f94e11611e26a4092f45c988572ecb9)
(k 9 37 0x1262841413941a5292721420fa224932e414240893294bb48423d3b0484930ca4099909e45452a7e0451027287b93b54c839572f251c5d8930f61ccb291b24e7297109244c388d24c45292e0f7049b4256cbcafa12423c9b95b564528a10894fc634810ea5442e5154843690a020ce53dc8a82e86d0ca1d4899470fa564bb0e21bd8f1264ac24ca322c0a11163949d93f2e52145c17454c4a42a8728ac93754c3d90a1161169d92f1f5212e24c41a4a12e4b583da2e1b44a4a50e5594a09510ea4f4af13123411e9495115e4a85245256d4bc83894a4e2c68b8a31dc15e2e42bc672b21c5210aca424585ca7e1723d8a39461165943092f0f64b98a15e65811244c971250550448ba25cf726a9096522645c8a83d262579721dc4287514e2546593e0de28218c459652725d88583dd214ec458a125646c1c96528e276949452264c49e8772a2504e50bb45c4f8cb12a56828d2913b139252be9352367b89c98a20454ca514e24e5d97911545cc709798f1bc8b9391464d49d83495e24c4493f18a32c9d13909581ed214548b2625ac9789ca8e1ac23ca713142c7b9721242ec7718e544cd0bb097902126c69471424e40a4a5e4dca18a75bc5195727e5149a9471748991723622c509ca2bc0a65793e1028a9722743a95127a4887b84510a224858e509f4c499))))
(br 101
(br 143
(k 9 25 0xa11623443991b0338ad3445c4e918218e888aba2e0c70ea214588a1112439b2899492661b24188991e3dc13e5689306095a2aa2846910a908a92ba5242b42768593e28c499a21a22f85155d08754c42b2e0d127c7b8751423e85492722428c8f0bf8ca12a2a4939a228cad96b0e646cab86395a24c7b86725c21c938b18418a115a27c8d897152a994931d3d42431c4f94e051c7512e2a4d118a20cc70ad3dc4288f16229ccd0cd24283840c6391119c4f4a92a62cc908890ea3dc2850915320c8394a1521942b82f2ee07354cd10761a235e28d3b0de60c2b9ab2ee25c49cb1a664f8514895ec22503021c9f344819291524c5230d12460fe3a98e15221c41054c4455d2f62a4b78973449393e294152b185887a2b2419cb2f609f345554d421d230da46c9998312e555352922c63a4988b12a47b99b396d483ab1a1632a644a420d9344c714c34427d310d14cc948835c41a2a98a9ace0ec81ad604f9b2688c511a1fc9d89d19c3443a8cd24e8389a93b45c15d58caa8d14d4b79b334229a352aa9715642c65485084a0ec998d112c2529dace2c6a48364688b1112a99332ce2aa9ba222a6515030b12525448a94510a40c9990748c28498913082444848c1292344818ce2768b8a54f4af)
(br 102
(k 8 24 0x22a4c4889092a224c8593318a2c4428a514258c54831c2bc68aaa48c8b93121242d272a2524234568c516242454a6ec78578976bc364628b126621c4788312658d9f04195e22e858c5162bf858ae20d931c614a922e7b8508379ee1b22a4af12e1d44448f03b95e2e6548e20fe5687b9629c88b8c70519312722a56312e304479172f655c8d898a0617c99927162b78b7931162304479171d44c47b91723640c438688fe49c998b167d470770fe31c5094e1332b49c9452761d4a38a3a9254507)
(k 9 26 0x811424c49f11213e6895b2362c47b87b816623c675bc40d270960fc23c9191b24e729b21b228c43889142418638be0c74e4448834844853115a18e8889d1d2528bf8fe1155bc31c9d1262e66293d11209f1f50322223c9391b1b20c745ca51822c499a2609529449c14c4dd1315a344295310be2344e5275bc49d5531c3943f84b222554589271f45bc4f0ee20c3dc871cc2544b8a313a2b44f49493e2fe438c711e9d8972722cc2598710e5fcb88bf8fe2a6a493313755cf709b9491525fc519572663789f5dca18c2a2627a6885f23618e2c648c9f0ba19c48c750c72cc4488f272102728859a25ec52a4e848729090ea4c4438848fe2120fe208a528e5089395a22e2cc94935262484438e523c4251112113e48cc11d22c4a70bd93e8388388d9a22aa266485272f6226639ab1275bc5bc89b061fc8194327c7b8898d145c24a2c6ab97b0a4a76b39273dc838939a25fc4ec52585212344839554841754323640c50ca9a2e41831d532622aa9d9334443dc8d94a2de5544ec9e9312529389d9655fc2aa6395128655d6709f24e8184f93d2aa425332a62428389e97f26240ca9b7e0fe41c848891625fd8311145d230838b1554304564d9063b1e282b788720c849212529381b2aa8eac18639ee24e8bad62622a68bae2048d6f365271271cca088d365235bc8194332e8b8a2a2a54418e938a0a4294931117444525091573a426e88962206258df92922e42498893b2e4188baa60735bc4d5274ec0de4fb062aa4c49e9091b2594df89da6a99832e549311b258450a764f4b594526e18e849173dc55ca9899a765248b95941d391291294241394dca1a2e04345cd5ab22943a89d0ee21c84a4658cc7a4e2463f9352924a4d90c1484c1893860a427b891a621451a29386f13e54c9b8a5142272b09712d224e84868a6a60c3656529a3a498a261423dd510d9212484949413065dc899534cc30507394af)))
(br 93
(br 99
(k 9 25 0x6692725242419a37811a1241c3383715240c0fd110be25c4a8508831022e81bd0913c5184a4a521240c7d5bc0a65086727c27c8708b9424c4929352d25648192744c4dc8992320e0695fc848ad22263c4b88b1fc518770338773265ad090671f444c88ab245c1fd0312126ea48a320eb788734427c4dd6f15312514646d474241523e9094c4439073a40fe31450afe1a20bc8592924a13c5189f0e64dca885f109141294a98c38e52128588d2843345298ab786292a2a427c870a089f14e509752361941423f91a20c4b88b10e25517364cd0d22a4a39652a644c4f86520e4f4b495928a21c1944a8a113e4f4b48a934440d270a921444ca32a21a2334538c50cd2844d5491354ac548959590673454506892a46ca89252923145290e1a29389f364344ad14714a10e42d454a4262408771421a4e90a3b3e2a6898b5af649c7b88715a1ccb786703f05f1d2c79450a6484989272b64dc3388da8e2d6c4ac610e51c2294614715d44ca32a64dcb7a160a9a5629c92a920ac9e85098a4f8a4873043226a99252b649da715d146315234251f)
(br 123
(k 7 28 0x2245495106f21290a6e504b595b1092e4a6890a62544c10551222349887d24e50824654a122e56528e2943048488714a51ca090209613e2ea92122ab8398af24c48c48cc52ee4f4948609512725055312142ca3ab20490ce848a9254424339161274e43054145c2e4949571265448495951408323455ca6912578612a2112368ac8ea5945385c9422b4409ca152224b110a22e66935)
(br 131
(k 8 29 0x3344993e584b795b2ca2bc9b91728a4bca392330246cd10a3a2a1592e44f92f2f2908a30ea2b44aada49411a668ee2666093d0b594726a524304a92e52910a0af3445c94223e588a194d25256c5fd570aa9574cc439ca2ae858852ca47c9594527a93825290893a56204728a710e18d6b10a4cc4cd3512642c8b947292a0844aa212f1ca274c58934849a92b2922c44898128e514565174e42524d4b91ca748909592162044b91f27a51c9a8e522e5244894514e2e4a5)
(br 139
(k 9 26 0xd95fc4bcd109ca26b78a0a4e2823944598210c318c28ad2561bca492f126a188aa4227221c218631165ec8da220d121c4bc609724848aa06089182a48e511619c4792f2a62996d22a194b90fa2c449c8a9a22dea0881a421b23b891a2214222260a262149f0819a224c6c98b22221c3b96f63c1b212e5149aa26ac897a9226e9089095933439a3e1b21165c94a0c111a48c4887727a3144a8a12364ac979393644e8ad0a1484a0845a221f41dc47c8b33424624e818951166c92108d47c858ad294a70a906f0e61d46912654cb089111231e2e9232b244c50424ab1a4e2b234449d1324650c32a8a2340ba2944f9652a624c209590cea0ac2029174b8a9224e11eac82ea264bccd8a52565c48f949244d903b8732849391320624c918750ca104b4959334334688a14444e891965112588508b783a93522a49c4d541095294a127a2de514b096313e4549102e91a23ccd1352c444c9ea226ca7213d444105412e2142b091f22a5246698a28614266a4215208f1f41748903159417511145124489a2242628a10892345888b1ca5c8534669722b2286a0a4e23e898939371a29e8a0a564bc0e54dc939532864548f9712aaac8912564bc668a10daa2982214af)
(br 143
(k 9 35 0x28c84860a424c4a393736668c418932b213e244a892118a1f50322626668862ac60278be518670a620c499132b607cab91b14a2384f95d20693851d0314624c4194914a1cc909330be56c7f090a4e4c4a887d26e5243996525eb58488a70ce54418a4f937424ab8a50fe67c89a462dea98898d124213e98862d1328cab84313a22c8d889a4e18b54ca391b17544d090b95ac5289325c1b22e46288527c4b88b13a59cab84314a1a28995b0e620cb58529091a29195323624c5690e1630a3364152b1a126accd85cb6668c368c127cb7957236484ad84311620c29d730a39828189324654c8989723c4c4a89112122069099a1571dc6088702b12740c4991b06917d6b01e142114e906890e138348a99522988d0660c51b2224224c107305c1742b0fa157484aa93522c4c4e913a3b82e84603993d2aabd8ee0ec2792704668cb388b4dc4381586614546d031372d61ccabafe0e6b2aee26a1bc49887087234a69512ca4dc6703ba8a19a1a2a2aae2421588da262d6818a29094cc3392769c262b596227c364115352424dc4ccb99092ee68953206206438bb98a1a266a5e03041a4d114cd982710ebb9a725e44d5322217c218830ce49c49868a0647844cb9121224488979623a40ceb59821372424cd531d22e4d196710e44c8186713eac8ac8461164992e010c9519cd11351514c4669452124a45d0848ee95822668ab2b38344d9172424498832564a45891121c3448f033aee4bc4496740d230b9214af0d18ac9a2484959451621f4a358c5393e2a4339a707622c478330860518be48c9f18c399771635cc49d672de3169b8a519a20c4991308754c4b8a4a5e55d0b)
(k 9 31 0x11b14aa09b24cc91891a724548585ca6211610e72a121b2425290c12ae18281a422065686c9592424e48499a2862360ba84a564c446d4d2b22ba919290d1077304e50951432568a8774844f4a196324a454948b3a46484198ce1571dd1305f10e244909152ba2fe238670ee4f8d397f4cc63c8494324a454ac9732424a4728a61a204aace219251742f83309714c0cc67197394b98770ec1dc468b11824c48db5e1a20ee6091b22c5cc919832262e46257f13e4e4589332529a8999290ee478988a0ad62666893940c34419c9ba1255cbb96711b2129389ea8a10926a514a49a2a884e46713926a9189aaa25b45154912749463c344a9a6a8989a957444d9089a6a44448d4514540c8f06ca1249c9c899922494628a1111234b90d92c45a48487518a1945288d2723649599a0492662755111e1a29389999a4ad2110925620c9996728a394589494a5512f619c369793221cc4f90326a65c4a89d14a48c9292b24e5a4549111622e494973272988534a113a114a08b124a4a4989d211227c8188d0a923c398831130de2129184188940c478ee2421090ea508ee15c479a20d20a948c8d13e23c6709f2fa1126283f8be2c45c86f11e2285c91b19a5148481ba264b82c5371123940ba4492e19c419262ba24281a2260a5e214af))))))
(br 143
(br 86
(k 7 21 0x1092164c92114e2422ae19c2795919a25d0910944c8d9031a455c858ebad628c3dade5acb197b0a655c5189724e8493b034ae2634aca2a21233842cd3a1204a508a3334424a70a112b19a3387f1155641296526a7b8e621619c1e8cd10a2844189d1ee438b58aca4e12c4590723625c598a304a2163049d8a30a33dc1fd6b0a348c5386726a398851d29486092145c0ee888b311a14c3597520e15cb889524229ca5)
(br 79
(k 8 18 0x84ac60cc6881311649c58c630e63d83044c95e2765bd8516f3448594710e2125494615e819631d47322a13a9d89710edd8851ee4c44a903106a98a10d90a334454903182314a98a15cc554204424629322a4819461fd1312b0a3194b986c95e4441942165746b4ac731295ec1f489a8e10928ca3b0610a4190306506b4ac81aa60ad6358d492aa54454d3712b4449292926a0814253128a51c4c51307d5cc5307d45c53afe1a249c3a8f713a48507)
(k 9 22 0x84842d092a47495113221453844c77292544438fa0ca88888881942528ae982246988444771b214285887334292848f612a2ca89923344444d10fa455130aaa229d89b9555645292715542442525115284216aa8aaaa62cd490534a444466d092a29e8898aa9b2b888490b0f62bc428711231a44e8a52224a450a622129088488d1024c41d9172266088a9d23a88485d0d210e399491470e921c9d8671461ed9726224e6149d95e10e28d8f0e9058cd921ccda2669c2aeb593f34228d091a760cb393b0d963c8b86c8a98a94254716328e40cb3894aca4ed2716313144ca3ae29e803c43ac61fc1a4548734244e8af1944847d09d93229c518a391a0ee8497f2aa4c49087d10a30a54923334830a90953450704e48c484690a921c538571cc1d82328e1d224246a062462283314546c59860c570fa18aa384eac607e7b833076298a496941c276889090fa0fa42451907246508409d258c4e83990e11a578c10871ee1a49380f0fe3346c952418ab85328a8b90b0a55746694513a21c3ea9248451440a525c4285310dfa52548a29a22da2a4ae945594608e9043a162169185ad492e648ca29291a7575650b1aba4844e8992aec48309212924a46690b0fe3144e9522ca42d470919494ed6f42440c8592926a524e18830736cc3f89db062064394766c274418a30d948caf16f1d219a88a2e338848a9a2240c424d914212c4445bd092364543646890b334236848fad38818670fa57881ad20fa4254714945c2856314914a334872e21b2444a99474a428e68a4e18d22a50929484424939473041cce91d52b)))
(br 87
(k 9 31 0x1423788393e45c4c83d11724e1cc9189619c4841548a942214082418a14a4424a30508de7487493e1d22a4142948e919c214469133221ec3fa7228c419111c42855114a0ce4c93a2623998d2e228c4192310a234909292721c45743e9428a85cc9949c2856313b59444498a7a44c14650a1210928468907544248b89313040e49589b11628c4386b106484cd14a252ac8ea09b2421c40d245c9093f2766082929221c194179071c49f2a41c8a311654488827c44484a565c49c8a922e41c5248b0e23483b82e9064a94212a1bc339d21232263493a08349ccf90719f106c18961091169594a129212509390ce334ac87d14a3a98a25272830527127344a08a30f62de01e9c85046f4dc284a30f63a89185e24e1d8a907f2263391b0754ac0be918960d61462b87f27c06c3f85092a274549062c60ae518c1a4622d770cb94620cb18871520e21a4528a9236358a0a260ce20ccd98f2e61ac4389f15744c198d12823fa7e0a655c2a51b2760fc9b8e525660c3d96754c4ac2197322a21c4589532e4f41d8208ab8675bd3902b3944f87b2362de2984a9370a627414d9723621cd78d60a64dc89aa60fe0ce4191326e3144591b13e10e2985e1cad583048d13230e509ab12a91a2e6c86c86b1162541c46f1461743a8c514a08d1170cd2112527a4dc8d88d364549420a12a4ac9550722344e89514a0e26c8850ba3485650926412a4187a0a910a1c52b27626c4c90723663c4ec8330a0a68b896095a1226cb99634a4b38d3a4249454cb187b2ce9191714641c9f052a427282847322a1364c9091151bc1e8a908315225825aaa0de2124eca91462649f304f7)
(br 159
(br 79
(k 7 22 0x42c751b21b2938a64d4a3892a7621428e29a220a64449493d52424649c5300c14d3113b24e51c3311103f26c6314e0a6356918a72921589390969c135284438e64444e8a722a3642986319c5fc29ae620c18228284925314748b9a2a2163f89d10a8981f48528c42d07)
(br 47
(k 8 23 0x153222aa85292328d5d0625ec594c51271d4565412a62dad2891a2224a4d4365412a61d4cd12725c5249e9250d64d48887f12e4a4748ba4c54709a95d51d5106ca8e728a093d2aa544ac93731211a24aa387d5942826c9522a64f4e926a2769393120e48451d2911314635a720a351c51d234ac1a4a985285648c5fd131130fc8386c9461411a46c9061a24ac5984194245ca98530fa41c4b87f086668509070831dc735bc142a384d9b25248884da76136338730735bc48d2b0d90e21fc1066cade0f49891108d1d4cd0a322654c6b454364a29271274ac9086c92b4242647309918c749071093047294e08498b48d2b2424c4a493b2fe6cc36428d2b13b1cc48d571823a90715518c365a317f3265989daa627a1464f498a8e8986c8a513a1fcae87309a1dc5746724241c518c13950b)
(br 55
(k 8 29 0x49ca10ee0fa31513242142748d118210e3dca129254c9b95724a0c48d83f27a142538508aa48c6ca122b4236a09090d949c7b92129420c369092aa3945693d1323143ea261088d89a1212925288715a20c7490a142109314364992942847d0a521421cd124241c4aca915a3050b0a51d21528488707d49c2a4f72729884385714e8884e8850ee184344748712562b494a8a4c420d090ae3048388a08892920c22d532264848d84c93a29c35a122140ec4190e0d944d7505093252844c8310e4ac529273144ed4910b226989071a40ae0ce8595304a614ac8e91a22a50924e25c1ee418811a44247f10b1ee4387b8a71f48a85091544c268549111d2428428f7114730d90c50a5364338851662b9211020572641d4d110e2cc9892155436468ac62a410a4c867083314690a910a3588b832a4654c358b31fc2146c94e0ae22e349ee0ce13242454aaa85826509222214ad0ad114cd)
(k 9 33 0x44c9893724e11c2186334e2ae69cd99ab24e1dca39872de444b9a4610659844c4388d336554909892deb1824aad96b55c2b08710cdf8630332cc11a91b4e45c14744ca299b2d60cd575cc671112262ea43b26092a26158852224e4909292624dcd3927072966b592b1a7226b19930e6bf98f1131175cc19d231312464ac9396b51c5712b16612355d1342c4c43951328e10cc993710ea982b82b31e51cb9a9213648cab88522219c26aa3a2624e528a71133648ba36142839134e5252825dca49070d63a43e9592165b4a28731234ac334d11822b4670d946c42d2109a8d944cb6848d13242ac9492228a8598b2a464d4399212a2454ad9730d944c858c120e2b442c7d4ec4ac83a522922d63fa6210e7b85bc1a58b3dc4b9110c52e6142314f716626c218b98ae18a222398d60ae3f85194742c2366ca2614226c439110da568ce848628d91160ce4d82b4991523f88510b4c43143149944c314254a4a226243092126254d39026456a12338693dc3dc858fa1e82d6a09b22a45048987112a1f43b90726e6291b2620a1315210d944451c7f16114218a908ad0d944498b12065364549110821c498921292469531391b23dcac94723648c8888d2a64c52929421483a4e04ca46132939b22b4264d12ea4a44ad492364847483998241c7b93139424a46cd91160469596b0d61ee3186ca5212e298428e61ee0c239a820feb989baa6132569071232564ec9b83fb2e3dcc594920e54d151662587289d91b21651c3485999a338ad0fe1ac5dc631d23044d92729c3f))))
(br 131
(k 4 9 0x27c9f48cb98a30ee48449c7f19a216688e9)
(br 79
(k 8 31 0x11349c15c344949491b2858a6226d38bfa8e0ac48c7b14e3dc42d27272484a09832ee54498949142444a99872f669c8189da2e2c63188306351c1791367c26ec98a61310e69d8532ba1fc909672f620c1635645493b42c949212ee60cbd82b10651c81a4e24e8983994e0a68bafe34e18cbf937019cd905e1fc50b3e919ee07b364bf8e915245c178570d644c29a8a07b51c6c9932ce45daf26c44c21d0328c4ac12727654d7f1cca489daee275633062763189d90644c0f6a99a10fe44c1a26c9131422044587e2eec78c7a9229d370a113736523089a763380fe6287e29c9187b0ce25c89a222a658c4b92716348c9588b226a38419132a651da7039a162743e8a928d09)
(k 9 26 0xea4dc40d5712760c728d103ea4e85945042c9c8c52caac90313a2852730a545131031065481f52730a8d85049c88d0c640c72a6e56cab8ce10954cb284c9b2304438a508d98a5083113a23444c8516529c9a93125242c40d391eea38a9839a16594688691d229cac885073444ad12708714a4acd929244426c672421552562a4a994955d0b0675ac55ca71ee1b22b4688f72566689ba368b8428752161a4818774ec19ca10a9564889132944e5312ca14a9397116b2420a15050b394a99551112924e4b28450f624ea08710a08f7292529021b2348a91a2246748c10a74c5470a52b41d4748991a20fc608a514e14e39949222314102399b22d215a9d9ee2a40f6e18918e6339370690f63262785f0509ca2b47b9110d23987d1132a5a504ac94a824c9712c24c4908d11822a456840a221ac388770fa1e89393725d090d92262767b9232621eec4829aa606b1a47b10a4545389d14728c830a50428a08ce2829c8319ee528832ea25c4e9b22226887d2423a460a2e0a120c4c91726e2141d50b15a08315a509ee1322b4a70628ce204a512e66848d632b62729b8ad1130fa7298325242445d0b10b59c4198f0ae54c58c919131656acbf856846a38b19130ce69c3f039a562269b94124271c92aae16b4dc9c95325648d3103648b9ca1b251d5d242b592b098a262ba48509256ab88492310c0ee848fa07344c8503b9cab1890a0621266829cd91ed271fd6f)))))))))))
(br 82
(br 99
(br 108
(br 136
(k 8 24 0x8f92b4ec5d8a38b24f45daba2763588f1361726b86314e1ae424d308fabaac93e2f2256a3a6a28e9c8b312b27260c328b326a29d3709f26e8195711f03588128c4da569f8a38598614acbc9752b213b534850e628e9e93720655c424bb13b4e42cccd48c0654e44686717691a262965744254750417235c5d9352d2c29c7256504cda3629e06b1cc8d123334b69410c635cac90308b44c35c58d2b272564d31130d247c750c89165843c86313212a3d88d2ba214398579960f65c88f54c5e4579630d75bd771392a647cb309511f44c9597627623c4ed3d12327e4f4a088f53c5d8af27d17)
(br 80
(k 8 26 0x11310e2cc3987720e4ac3f96b0c62c208751d130ee41c8d96b2be4ac1fc7315c8491f252252918918b3394c491f0d65148492910258ccb0f21dc4288fa561fc728b901d5174ac729090fe226a096622e3e8598c60b922d4754c4786287f10a24632ca70cb2bc9383ca064f85c8cb0d62725387720644c8d0318ce1724f93613e58447d0920e29c3b89b24a3346b84fa4e10c2b91b0fe22e8188fae628259837a2628e2f841c9f2264241bc8487f13eb784fa3e919762522469c8e525652422c918cb0ea3140892504e4f8d713d44c44c39a8240c21cb30b329e4d49e85994e116958599412d641c47b2e55c9390345d3b014c6f2960ce9f82585622c3f86310e5986b2c651c4b89f1491ae1669b9131094949192914947c47d4b24e5d81cd4955c25649c6689726e47cbb0de54c9f8990d6838298732261ac4f98a0bb27c5990922647ccb05d8fe27c27d852ae0e627c9193563c9b14923d0b)
(br 160
(k 9 25 0x12b4ec9719a49c102699072124a48d97f27e5396313623c42c9f1092563943a95319a53c858e629e898a313b13f1092544e8852a6b79171bc17d5f20695863037a2e1f895ac61fcb888ba7223cb308192a664ae9490d72047288f13e438518518b30c60bc9a8518de5250b24a13e8b88589f21c898c88fe46c116af8379661fc21d032262097609945c939132bc19c4dca490727a4d4949271ee58ca993b0960fe958a78b21762cd5f0874fc44caf1042ec3d85227ca92f21174949c93512551c4947513f49c94909045a2e8d85489293719623d1728a4249a92954c2e6a3a1622e22c5cca713622ea793f20695835cd33942521cc9aa160fc9c83f91345c0fa319530ee4f4a392b136b183799640c42ca32ec6102ec591092049f12921c5784f9520412a45d93613e5cc628c613e21c8f0bb1dc5cc959532cc45c518af11621c478439661dc6f07d1466443588712728a35c9f26a2a4478a4a4a2922ec9b12b2be4fc4389b19165c6459d26a23cad949226494b30b313745d7942c51)
(k 9 26 0x24a4d49e93923649c898c2a1222edc86915f5c4a789c93548c19c8711729246c4595f29e4ec3d93f1961dc539ca0532ec9193b0f653d290d30a31ec5381897644c9186911a4e45f0e526a5c48d8870ee1943a88d23c28e9a8a4a3e5b43a8a49ae46ca693d32244c5da4e54c9d88f27e1834a44a5272e4538ae9a62cc54c3da562a66694f11746c8985386513f4ac5d98b2be24ec699924a44c6691b2ae9194d15d22e19a4fd594d56116128e4f46b9672ba135585492d226a8f8ac93b644216b0a56246728a3a4e46c4fd5309f24613e48d532ee17d2951426eac8cd16349c8993b1352964a45390311349c8d9ae25272b6226434c5d84f94654c194cb16f1ec53ca487329a5148d8cd226b885d8e56c41fc9f91f11e4f4b19532cc524c28a22650904f949514a388f92353c4ad170ea292848cd29a44c590b31ee33a2769284235c8192710b58c6994f2a61ae42d35145644514585373941f54d0b0a8e2ec4f88d4f449d8d09b96f45c53d1f2c62aea38a5a4a56c5153d08ba7a40c8596f2965153b0a7a8e8da9213e334ad8f728e41c8d9952ba48d7116f15341cbf8bb15d59cad883abe4dcb08b7a8e2c2b188588f93ea5827d3b49448c4acb918a52c7ba9e0f6395270c50bb54cd711f21c2ccd3043aa68da5207b2ae9594f10b51c19c5d89b2d29297111e28e438a393739448c52451a5653ca98d327c704a7ab25342cd3d13284b02408af))))
(br 92
(k 9 23 0x5d898a16264394a712158455cf71472844dd172921ca8490714f08fa1653d311ee21442d6113545c2de98b1a22e818ab855d0b484a29534ec26285a9214942c3ea8e1ee1421f4549452f2858bb11f48d0912112b0a72b49194920e8f898a062427794f1ec6113e44423a3ec8a1619ca784ac6927cbc8a7ab629c2a4f72e211f0d20ac90a62918bb10b0c2394a48712141ae9d9231760f729210aae624288909ca514b8ac22468889b91129a524928d728a4ad170bb2568188f93b216444b488da920d34c54f24a6144d8a488223e4ecd096724a5e4358410a626cd48e2246b08549eea384ad1f2223dc29a124e8274f728e524438c585849d3dd533422224ac908712064f87b4e416634cb18a12a628d3b23641c3f815d2b15a2429c89590e2627287f23e256a981cc30a3e3da461ee35853a922b60f63482f0fe14c2c84290e514b8846d2b14641c318429ca8f8349ae4e8574dba466149a84ea7635d110a128e54c4d8531de5d8838539160e63f89d1361425d88388fa4618cbf8bb15c0d62d94614c1763995314614d491630bb54c9d92313a23d1108393a3d93e0822429d8ad12147c9590911f256a2841d492ec18cd709f14e10a5d8d728426c23ea28a114e26cca93b0a65fcaf96d0fe13e4ec3d31a35d2b15a5849aa6285a522b248c4f8a911f20e4e5710c25344e4959230620f43787f0e61c4408d713f5c44e5294440b2508a3a2257454a120b654c8f89b4942850b0949424e45187b0e22d2604812225356109f0a335c919710ce2de2986b8f63bc3f85c58722e0c4939251424dd1f0b6a524249d8d7272888bbab69088f891a8e8184a46721254c4391112914c858a32ecc5)
(br 84
(k 8 19 0x2769586290b2545d8850a65e43497112b1fc4e8b9a2e0fa2766288f13628c9f0bb2624ad0316d272564b897917653d230c50479ee9d82f29245c3f93f1de47c85ab60b213128a8f9491d69586b2822161463d9231850d2674929074e4409314ec5243dccb2ec54d41274629492460d2908a2ae23ac7b83e8fe2ec28c5109d32a478298bb1ee4d89e9731362bc95835a7e49cca8f70fe4ed3127d29163132292cd95318a6849c84fa8246d4714124e07342c3d8a79461ee1fa5612b4c52303da3eb88958672263ac3dca318a272a0a8e0ce136958d210e47ca99232ec4ec9f86913b504bc923262564b8a4216619c359132bc25c5d9961962ec44c958d61fc0e23d87f3143149b1410fe3dc6287d1364ec578592624846527d09)
(k 9 29 0x2762c645ccc93f1355a4569792265fc8d89d8a72a62b5470c514721c8996311e2bcbc8ad5dd1108156c2cc2c8c50e28584ac9ea164d4a79472f298829aa3931444c490b26a5152303b8a7444388b315e23c9d0c511746cd70d728e41c8999115348cc492724a4d4ad9314e43029582c9312b41cd9927227ac28af3dc22229cb69352929d94510951c93842c4387f15e25d0928a1eea395a2b25144296d26a49d231534e45a5411ae9489c8a73943141d456c630c545c3dc8b8751bd392922768f8524959ae49c525312768588f94126e52475885a5656c4ed231232bc19685aa612e292859ae0c51364d4a093ea7a5209e9292425394f2ae26c568bb48c4f43152354c29e9e85daa64e490a922925b4909751395e541090a2e8f894840949314578ad06b29c4793e24632c818770e218cb19130a62cca98ad1363ca220f723e0fe579034843dd9912155ca493d28e1842c63c8510ce48c9c89f1d60a41c9133142422c8859662b41494722640c9ea8212328e4f5792524e53121c14722c3f8810ea144c51664c4949352de47c991450870b0a465748b31448ceb08b2bc2b59912360c14ccb0c518c1cc3149f12e2bc3158329a5154109187d27645a3e34e2a6bf96b23632cbb0468de2bc6588f13647d730928873151311f2cc0ce27d2b1ca2644794129d1f2924dca392727e21c4b87f3460acc1895a461aca993d13623ec98a0a2627eb58990e227e62c4c87f19a5989293d08b57ca99852424fc4f95a0ad6148995d0de51c538970fa5bc3aaae1852b48f15f15327c5382f2922ae8f88f32d0b424a1))))
(br 101
(br 116
(k 8 22 0x11f10234ca093e55ca587323627647c4dcad94329c9891312648c8d9ca1cab889a9411424a8a714257cbb2d244c3891b0f65c4a08af30a8182ed3d112a98818e552427c1124fa3e46c598932a415e9e92e26225cb094110210cad93323648c858930ea4e4a393753c47ca49232524e4b098a28209f3149a93722634c812e228e758698a247c72849d3d2bc2bca11531665fc3a88112656c8591f1cc8da2e22e2cc5091b262204ad87525224c9190b0a727c20d1f28e47840c9f29e48c9d94b14e4ccab82752726e44c9893325224e9aa7246c13e8fac61a647ca78930ee17c3788f25246c2a8a351cb1)
(br 108
(k 8 27 0x22c6997628a8f8a3a764a48d8cd22642424e8ba9e4093915f0bb27c5f11305392327222c4fa8a0c4668732ec849291bc5045104b82b93e4cc929230be1cc859761e49d89ca4e4a4849420ee29c4591b0e6194379130be13ebf94f0a722e584948650e646ca08cd2261457108214e9c9662361768f9132128882ed1716646c209520b24e48f08b93927c14d7f0821dc8d8732e2334898bb2065882a4b111729e9c91f1667b827ca990b28e18a2ed492b2104449570ca8f9390c25048896158c16225d171172ec93a0e18a0de2ba4e53713e8b88ba6a26e8891b06f53c9488f35c0a102da8a4093e1bca982a68b8de6b9491261cc35d2924610e899092ec4e88395253c4791f1ee7284f8a91495042841cd5313a27c27248cbb4dc4dc8f14546c4dd5945c4e4a087b0a127c5496615926a9b9292762cc9987921258caea2212a1dc8d92909d27c3c9ae16624e8b846a264d4a994923e48c9489d394af)
(k 9 29 0x810c511f4ec5696123650c57493a5255c47d0b2b65aca08189ee13e499234844793911122e137124418970c21ecb18932766b88493e5145688f96613745d390b34a42cd3121649c838f704289d95a20c8b12642c0d25793e1ae0d24f8932ec126458e615e3dcbca2e08b95e4599a1ee1c86b94f18445c8fa0611645d1b0a71163ac4985d93e3185d84e54f292628612364c4848a7af229c950f72cd2108493b28e44c919330eaa99311171769b93d28a27c409ca12a22e7291e5084a5410a0a4e4e93e20c379292ae5ac27d232b642c3b8972e254c26e4fa2e1cc5e4948732766a4c292529254c3186f12656d390c21762bcf72369082ecaf0485271dc4b94121651c9d26e184499090e69884f8e521210927c4491b2ae394988f747c8111e12323e3d9410861bc5d89321645cb30bb09393e3aca98792761bd2923620c14f23e4fa425c43991b10645caf0c215e7b8e541ca9056a2e49c4a96312654c4792114627422e4e9110518f22756927c27cbb12150424e4cca197126224e9195e29c75a5210629c28c4e8bb1a615ea091127d890ad25234c758cd22654ca393d11327a888732b64c5391032a62ec484458bb28223d172cc4eca393922e42c5c4ad8951a62625d8690f229c20caf484f7040a7627c9b8ada4e1d68196309f47c5d87722628c24649d2922222e3988f12340caf11f3348909093147c3b9170a98c51124dc94a720f65791b23e58c859ee11245d472a447c1215049f1ee5bc5791b49c378a71263348b88b95f3aca393b41cb1)))
(br 105
(br 92
(k 9 33 0xa2a2e35cb18ad01d2224c4ad88d1625d85d8661170be214a70b658d3b26628aa39030f614735c1c4a78238a70e24083f92621c1fcd724a8b8330d70bc29c5f0d910e1c42d88511a3785691f1ec63074a2e24253a162224d8a30d9242224568bb1ae2424bca71468385686917645c4c94510a364f708f9ee54c298a329e2722ec888530d254cb8a4228a485070f62760f629e6c91f1d2444971762b2af83d90e11f25d8705f14ca2a2e12642c46856aa63648887b11121c7f08fa2e81845c3f90724c55ca1939292084bb88722e1a5210561242989590a29c2f8308f628c1ec3392e0fe9f86295b40cd722c11640cd710657ca984b88b42cb189b27251c4991e0d71215245893f0a7a428395910a858adaf25bca38e91071b256447a720e2165132361d24089c91b4cc2f29a9470f658c898d92ba5251f08f9d245c9ca8a1714bc4bd1b23e21458a522922250911f4c4e509908d10a4e52b1ee58c7288729e14c4d87b2cc1ec21c5d8970f68885e458a421114eca7a56444ad9812c26349f96b2b257ce897126a0f4588ad484a9a5215a9981ea8e252728909764985d83d8bb1ee22cb18d240888a260594444e8711ca44c409331ee4284445da8e4bd1712b2428181f93b1712ba4d49094b29a5247298732e5ccb3839890926274a70d65dc89a5e51c44490a2e1fc26a8b91625e5184991e0de22c8902f9261644b8f68f85388d049a521aebe9452662b45d94715d29ca5a5e1fc25c490971ae1fc5f0a70cc0de97ace0ac1bc530890a64788b0a796251888815c934ec8709328e8186b8f63188b91f2ccef)
(br 98
(k 8 26 0x13aa5a2e4f8a313623e5385f0ce1de439711761b29c84948f8792ae4244d8a34ec399330ceb18a9ab222e3bcab9330cea78424889de58c9f881166364b89394a4444ab8fe25209f47c97858a2e1324e895a1240c9ca764b81cc84926758a999a1b24e51306c93e13a22e599d22c43989492a5783651f1027b90703d8872b64cc859572c47b8bb1032444d83d9021deb0857a0e29c245170ba2c2338a312915e2446513a9084a91f0af424a78bb2268d88d840a2244c858a9a5e2364a93903c93a9295909508127d291de484d7)
(k 9 40 0x4f49588f98b27a7b88fae257d2b12f54c4b9570f74fca389310e26ca793b09f25624cab94928e2744193b12e29c9136421659ac208f4252509546c3091308da566b84889341c1ae21c4f9b247c899590979ae24cac89b27e53d290d24ec4e8a30f21ec479ca04f9475151f40c44d3904d52911e54c8da3e8884253b0721843788725e24ca29de16616688a621ee38842825685a8a42440d130a4a8a4c4539132ea4f4998412ae0a63788323641c2549347cbb0f24ec9f8713a43644885d90e24c27c691ae41caf0bb093216749111ae0de578710f623c9d89f2b447ca990322253c858930874a49c8eb2762bc8d8a720e5888f84f803a958bb2043585d122166178b08a624c43840a9e1ec2cc410911948389593d10a4ba8a28a6b91324a6c8a99d22223882513b0e91ee47c539021a4389131d4514af14546c5148daf21b2254611361b240c349792723ac498a71ee25c5796209e93e53d3b12641c438ef12e1b2578652264d4bc86b0fa2565150b23e1843889b2223ac6b9471ee4e84449da7a51c858599223dc929452b51705896635c8b8f70778ea2b457a1242c818589261a5210810af444a494521246ccd0b092b20e3a43092512b4442051f1ee045ac23948189115e564a589328e4e4a9885364d7153334504b0a265d847c4f89324a40cab88722e41c299491ae5d96148454c570cd2c422e25e6b8932ec5785b0e24a4908e520e3a42b87b1628d8a08852742b48f2240913649486ca821c4b312e3a445c4091109ca5e949250c2084348e929c14e598871de8487493912e35c7ba6212ea386ca1624c99)))
(br 93
(br 108
(br 107
(k 7 18 0x41c445292ae49457d2b07f1262869486f19c4a4458a62143952f045d6f174504978ce10e2388b0be8d8458a12e43fa6e44a2e25488850d0b27a9583f2360fe9a845d5f21ca985f25e4a4a39020ae2543e8891064a422c9306f1dcaf03f89babe5049a97f45c2f95711721c9392b40c394a3)
(k 9 29 0x26a28448874ab2524810509ca84889162444504b09392521cc4f8e50b4874abe16694a8a5ad1f11f5640c224e979ca50d0908fa8a9b91109aa4e2cc978938ba4e488a465384e5271944a49e89210347ccd22629211f27c888a72ae1bcb08b113548c7312f46c21c652bc40c888b12925c811c5993e5043b8246b7a5e51ca09432d65391b2c257c9395712f24ea6857a6e246b18b112728c66a5604f95e2e85790e13727ce9162504b08cd08ea985782bd3d12b206978770a60eea9851162444a389b27c45893a362e44d47287f29254c2486721c51ccd08b44c318a315c1662b89e90e4983a495911282244c19610c64f93924a564b595728620c6685724e28c8986512629c9712b149514b98b926a2c444a160892c6564cb96f25ea09912e227ca493706714929c8d9631161428f8870a2524673065e4a395f2d22142588724649c729432b225e9e93e2824f4348652d2564af1670af5b4208579432b65bd9d08e6a49199123e4f5970a494e30a8a27a15e1749e9255bc4398d0ca614a39591131795049ea6e9c81749c94724a959591125c82bc8b1662925c846ac6163505271411a4ac844923204a990b04294127aa288110e1d43b8890d24fac211628a5796324a24e2bc499232c68d95312e1d42bd13102488b109b95e2b25ca2215e0de398898ae42c498871411942cc530922364295312e204cd45c49413eb19472ae20cad88ba1610e9184a5632ee534b589328e52cab9334acb7850cac94145c9494e050ac64f84590e12cba8e547c4aca095e0af45d1b51415f5150b3065dcad96f14e47c4394327a494b593915e282978b3a4646c94a4e15e0ba438970a627c408a32443949192f2c421c4090b33507))
(k 9 32 0x60c4a94d2e295942564898cd28245c5990326a3941265c84920622c5791b11b33446c691ca908e917425e54c30877174b894724642c839171ee21c1087b9722428d8692a4a289d1611d611f14218c4993e26656c398632d64a4499520cd2845490323e27d2f1272062bc9995915c4688b8d225e8d90b246909132529593d0ea234b88c0a825cc315610722423291b1212741f4b90a921c3085245c8a09de23e9b91b12121c3498a23e938668c25847b8e514e4489b94916639454a1648d090ef3a4a28ce1520671949786694242c3e88d0d29093d0ea15e4491b13a2ae74874a26514a488209095220674890a5e1d27589394221c8992319a629092040ce778ac9414243285090221c5990328a0e4ad09e91f3a44254927246c538f70492bcc08a129a45c9a92128a5042e922292425310508779724ac8f877aae13e3b86115925c438ac89b89f4243b91b10e25c1886122e2e88b8ef29c5248499a628564c5204488ad44413a26e4f929314a284ad11266184b90b925c8388d0ae46c9392321621c22213e4853710e48c8598a41c424e91494a44b88d23651498a3e2427b88128c1de4491710e40c5993108946c3089110251485046d4715c22c7783bd2145cb915e12a3943ba5e2363a845d1b4f45e54505691628c468ca28e4e8394ef11694849818d2f2526044691b24e584839472e4f707f0850ee3dd531294bc871170b90c4509292042922225c88d2728b8a310321c4bc910a13dc50443a522265149315e1944e91205698d14290898af23142e9724f43289d22e5143b94112a0a19ee1fc3b9532624f49b945284a592726a27472a522450b35c116908af2364c4b1))
(br 98
(k 9 33 0x4e8511424f9132361fc9797213e8893d0888a12e52913609f22242c208510f2284ab972498690ee25425e908953ac4848da0607b4a47b9250ee46c8995e1d64e5171392426680ae5193f12e5653722e54c7586511b2bc7b90b13a20491139089272509610d24a44ea8227212622c85a5645c991390c2a72959592ba4f4a084f90209f4dc8b90315e206aca4a08b4ac578ca1024452f1171dc132205172542c226d4930a53c9b840c9f4acb893a09ca225744e93e20529095117505270910ce1bc4095313213e3d89322e8388ba2613e858518af10e8d9b26b8819622cc11b2bd5d2c64cc4b9130c61644d8a314e254ad9272464a4a38813a415d3dca093927e5792920655ca48971261a43a448474a561cc40a5e49c838b90b251c4d8a32a48f85786b86b86ba56948b914614297a4213e15e4ba22162b186b99a2524e83dcb90b94a4ac88119a22c209250ea4f4a08792cc2bc6b89d24a29c408b12444c81ec94937484349172a6184408911464bc5c8b12a4252578578e624c1d6a99522c42cd3709122e4b8b910228c539d251cef0731d24f44589325e4dc888b914207124a2929091f1d236410e779422cc8d95e1842751124e9587794e15e1212a4a59710c244c399d64889b09128c4dd3916148c3ad6321651d09)
(k 9 40 0x13b07b44c3592f0d924c3895e20c438a7146164318ef1024c4ad9472164841461849326258c9c91b0a590b584a29271614e422422c728430c42088708f1840c29794310e51a5213e4b8412b6498d084212e1c88590a909134ec13e07d27c45a521fca30a3084428410a251c0f60e4ad8672a69090b0fe3893123644d731215c413e224a31d61bc3d87f21625c81097a527787789f0ae1fca489da1613e1c43093910a58cb984b9ee46c8993a204448d212513e4bc8d9132044ac72946144d9159102365570778d925c22c4f9ee0e45e4e505344c9388590a2042b91b09f09f24caf88b1fca112745c3dc23c9f91645ca3845a72082a497313e22445c8d9b2242758858831fc3bc850e54c44849d07b10ca7053a2e4950309f13905ccbb92f1021c55d26a50c9f4a43d94655c8d84844fd3b26e9492f2ae46c9704d517365030a7215112e4d71224cc3dd0912a3a424ca913619a59884a3e0913bca390b20e25c7492913e5893d))))))
(br 105
(br 119
(k 8 25 0x74845c5848128e5f53b04a4d8632de09127d3116f1f44442cc4b93a758519112422249c88193628e759570eb3dc26c5712e1f47b09cb0a2225745386127e4cc9c96522a25ceb4a44a4871261262764098a226688a99152626684f8d1132334518a72ae45c4a4492bc2cc5387b93929e07b4841e8710a74a4818e91329d894aa62ae889261eec381bd3b5dc27653ace44c9592f1322341a9851465846888924c258e91291ec4e51307b09da6618cb292647ca995a2d247ce511f40c1c4af25c0934ed111ee58ca78cd226a383ad4712e1ecb28af20647c90a2a0892ca4fc7b8af2c6959210a3a569d851d114bc51ccd0af44c7290e0823941c4728d10a65c52b13658429c3f95a14e8f8b307ba422a69793523e3a4970f7256224a595d2c61244d8b310e5bc29899222488af29a8b8888932ecb9)
(k 9 28 0x9315c55c6684f12b27a4c4729133444a8439769789793e5788105793a3348d8ee42c0890e5131484ab8cd2b420a3e264818b31b23a4a189b10e5c8c11964e47589f29cb0827d5314f24c9f3ac4ed8b09d10c62a764d48892b0834bc929ab2e4358444b09d63f89e92f6643b8134930cb3ac8713b42c42cd913b47c5d89d84f8b33aca08cb1761f43b9255bc2421fc978c51b250cb09392e4a70eb27a8d8909110711325c49796f21640c3d87f1a25c8a990e2223a862a3616546d410912045d99a58c1765c8d92c21614453d15742c4454113513255c6596525e43a2623624a9e8c524247c32c9d0cb2369a8e90d911a314748bb2e4af45c19a2e51713e44c9f88b91329655c9f89f93e58cbe9534d4505252a24cc20653cb94e404b9729aa2e2c25bd2b24a4ccbe9514ec97849a62a3810e9d8774acb893914e4c45690b116204a39351ca1ca4c44397258c758c11962cd2908a92122c4a8cb25e2444d91f11f334bb8d91172bc33447d173444e415aa7a422ec6c9ca0439ca51c97a9e4ac9293d1765dc659411d24a50b0cd1023b83a4908af3ac7290b25e4a4a70af0cd42d6341c0688fe458570de45cc5821cb955c4e8970da5443b8bb1821574accd08b2ae7585d92a1d64f897aca494932c617215a0d24fa524944e9530c145c4c55528e4e428c8b18a14624c8709325c4ac8b8892be5bc9c9530fa21c771313349a821d152421263355313e68a762422aa0b93453124a2eca689535e498b326a1dc4f8484368774c4b789524a4d4448b3244335512c61724e87b22e8f84ed212de1026691f32c654234b9364f7))
(br 101
(k 9 33 0x11710e2549888f10347c2bc24e57a4647c4d40551723e5f4ca87911f4c49d11323c44cb194b2663643d88b93a888939175b422e3e8de23e4993e2a613e3441e95e2f8286578a927c53c13e9a93d49c9d2c23044989607d14689a8e03d1b222681810e4a8a652c459330e24e87910624c1dc14c8b07a3e84e8fe0fa548d108723c6093e34822e6c90e2246886f2665b413e68888a2e26a93847a0622e44445d030de9c95e1032bca394622e608ea0348939354f42c87d27427c7508256c9ba2e7586f11a55c8aa263ac179332a24842989d1d22a42588190e1214dc49c9d1d24f890ae613e448939a211145c4112358c44449c9d47c13e4ea625d890834a4e4dc5d8c52165b42a87923e1fc1a5111524c43b8d12a22a2448d920458c21c1d426a9197b2de23ca196b106a7a4e1bc9895e3ac5989328e94824e8b91e22e3d84b1061dc9982ba061b4378a31526684545da2e8d88993b0ee2a426a899764a48d93111349c3f84b26640cb18e61172520fab089491b4f4eb0ee1171d4cd0939d6304ab91b3025b45493119a9088d8961128f89c95e538989130a713a4dceb0de0e6668d11214a49c95a062a46909412365ac29e948a7893a424e9512822669d86f0ea5789490210e688731213342bca71291064eceb28e2424a41d96f26654c5495142c21c46d2124c10e27d2121647c8d94727a5dc9da2e14e0813ac9f3045048b9b28384793124e1643345d942204538a30892544e86696649449c83849a364948b9b219a5688b9354e42ccc10893ac51c8391f1762b49296d2ce42d2904e95e58c3e9372d62044d4cd1761d6a393111b344859522761174e454a6a684b697d2d60f42582d17620453d0b15a2769889304491e106578a72621fc569d61161fc55484f7)
(br 93
(k 9 30 0x488b31b24a4b092b1ee4f88908885f2ce5442b93326250c9f3ac418368f72ae23c9b11f234c10e91b24b887026d031b242cc12464e4758aba424dc9892910e1213051f1429388b8fa0ae09f2a449d2912224e26cd91120ae7584991e608a990e2a67489b88f11246c9a91127245c438608e528246c4e53526240c37a263ac1d690a521f52f13a5781824f9212364a51f10e26ca3021d3122e2244bc93ad225c4f8591b2444a891e46cd108d9b22bc439512521f44993525e10e6893928e45d0708f10244c8b8b09533ac40c8889f2743ad290e947c27caf08f15e689391267784c4778eb20e48c8591f1a44885046944c948e92725681264791e1543086964ca18e54c4be9031b259c4d9251424a4579131224e47489722e41c1f8eb0922742624095a5c8899391ee2de584a985ca7277890a061de8f88d88f2bc3bc6311f48c4384ba1611e23e4d4f715a9886087741c1a41cc484a39612e449c8920e08b22e41cb948c8f2a242cd108d9724e4a30579750e618c7596310e8b95110230451a220af25e688452e626cb09470b2204839511161b43190b2462cc8192b364cd)
(k 9 38 0x24c1d2091444729410f28ba7a1caa88a926625c8a935099a5e9082b90e57845cc14fc48c555372564449a94e20698857a7225694853a4e22e398b19022742364b8af09648c3d9722b42e45095f2063049893f266544978933340ae578cd12e51823ccd2ca2848191f27a2b488847923304244990ad20c2e481117103276759d211e5484f53723e7284ac7b01d5392aa3947b23ca0843a2e4441ec23ce52565a4548833444ac931d2276344b909304b9221d44ec6d0ee54c7b152254172258e23044198a578919310af3344094e12715d28649ca8a463029c87d2e25789702b95e5386f12b21c9a8b905724c978814a42e423c5087295e1bc40a4629c75860a5224c6887728c2449d3bc24c3d88725e2744188f0c12a472a0e24e04ccb94ac4851524e0974843a83d2061b47b07b0eca88c12821722b9632263a4c526217224cd107b4d44a42b936182bf89890609b304b306d2a43052f0912044789d1d629cef1550c6534a186b132344488a92065449e83b22621c8fa4624c989350de3ac4788112e7792f1821cc2b8772765190727c1361d62b8a92c2554a987512320c1d9152bcab84486f136504ab91e1528d83da3e18c0aa1a49d85923c30937256498ad05744496326e4ec3b91524e4fc1da4624c56a5223c9f08f2c649c4f9a211e4382b8fa11e458449221d64087313a2e49c89c85c9374c49794124a45c608591222b424ceb0a12043991b0de66825668881172778172578eb3bccd0eb4e49489f0de4b8758b928c1827594e0759469187b132544538c112346cbe873102629ee42ca38d9))))))))))),
(br 134
(k 8 26 0xd9121222274a4883ac6294ab87b10a22c4442424d55514aa797229e479060c32c4b518a2222e4b728a162554cd0b54c429c12e588cd08b58c5388896e419313c445c2547514e5981b48896707a1e4a993710e3494f1e25886514e2cd5904b9625148911e5a49494910a3649f04496212d2e4a294a55ca0888a421727888991e09a4f8cd12a1862b26689d1dc172a79610ca2263b90729222cab8b32a65144488511e6c97607910e3345b9e22cc294bb2aa4a46a91316a338c09550b14dcb98852a2514b288d2624d4968d50b12d4478b32923649488b94e30d01)
(br 139
(k 9 27 0xc50ad0a66c87927c338892423a4b1949069314ab80b641ac62b4b70e929c4bd3d4ec4ecbfa9e25c3a48516a08f90720cf14a4204364a79e21b24898126e174b087124a4f44290f2ec48409a2ae3494e5bd6312125c428d907126e4549292d13a214bb11f1b2598538bb26a5c44dd811222c44a48943c47ca793727e55cb28d513214c9d8852925cc5650f5544a48795506b1c54508f9662dc4b88522a2ec979e212129c9488528a569721dc8089484a9aa1d23c44b93d1322eca504b2522149687525e2944e9212b4264b5096aae2745392f2c42546cafe2e42c4296354748b913a9a83b9e21a44d53f0f14b4428a796312219c809b20bb2547f55c19c9f1573422ae9098f22a5fda70b08bb14c214a764c242c99454f415aa793f27a9484a57325a5b4c994514560cbd93b27a9790225a106788d51723648a8852521068f93d08351492841a5e83986059a6e514d92c626e5d8b516127c5b83644886c8e69a9734043a48508095928a9b9552e252d1f1592ba4fd2f09da6e9e92514126a58cb58b514a5a4aa89f1762dc9d13b16e5745d981312254cc97928247c488629d29085ac993540d22cc5852d484a28599b25ca26202282a68618bb3c45a8a50d24948a8294788c316a29d4d15a4d4aca4230222447d010c51664bca08ad0a6aaa5648927a90878af21e4b11370b712230cf12642ec458b32e43268093d514cd)
(br 144
(k 8 25 0x204f11862b44589513e2d4a98ee23c5289d0a54c48992f0a52e41a4b18479ee53c2b58d15318a2cd0904f89154cb49355c45f49d0730a50ad5642c84f20ca686d09a2744b8b31225c8b886908758cf104fa9e1e240a5e9d8b88c29711a42d4bb1666342b477212948898569721ee5294104d4a43b85c98614a8486193b55c5d89a9294bc4c4619e21335644aa0e9689f816261ac2ab8b0b0209f8ee588a713e254989353c4be92921244c2d54925a8082c9532765fc839625244498d22630d5929a0cd2045644594e25c1c4bb1665c82e53514a4785c93a15353c9f89d12a4ec4f87715930c5687515944c9eae226a09f2c5591445658513517d614e9052ab2338a6a120772c501041c9530c564b916627c33852a1213e628f108f0c32b444a021e2c6a528f80a4b109127430d2909f186788ab9162769787899a22a296294ad19a25c4e84092212e458bb2e42764f51f2824cc3a95542511)
(br 89
(k 9 24 0xad3645c89d12a29641a5215a52887a661f45d97f2aa334252989ea24426e9493d122504588f1262968ac9451ea61c9d87b16e9289b887a4aab84a50f4042945c8cd13d4dc7a85f10f1dcb384054555c1ec4f29e8f823eac89ba82534d92b647847aaa29cb39934444449f0ad2c4a793d0a519a2989e843a224c4f113108f4453311f2e2ab87a8c3ae259cabad613e1d4898d915a8a88984897297820c3a89f364e907a8f11624dc9f4a453414d611321dc9e897a625147a9511612ba6c82152f3a43351543c1134dcad27a226614b294d0a65145392d0fa4796b2c255c94a029f847c9e84ca2254446941424a78c0a52276b083093a4544a85b90f222455310a53141b2ac9295146a85d9313c407e8793710e21e2b24290236421cbb0654c4274f712953c8f9720775cd5512508f4b44e941087444a7899a2a254a28d51e20bb365293d447d015242e49f8f72924543d4564cd1724cc9688714a789130ea43c568c293d115584ae8bb13143c7a97d14a14e1dcd50f53c42e4cd4444c42b5371ea2f24b5850812264ecadac21534b49d10f2261d88988989da1e264b9ab2226c28f534ed489891362c1cc9b94f226288a084aa2629e989155f4338528f53c444c9886712a264438f15c415a89a8a0ca274b936415a4c8f14a444c13756433a265545c89f364ab93d2e6524929293a427e13f1ccad44c538b727a5cc878532ae4a43e96140535)
(k 8 27 0x16a89820cd92ecab94914e43c55c748b114e1d45153120e5244c88b47c43ca505da6243d5313a1626a82ecb5967292294c305d9866c83ba0243c1dc9ba629483b8e92dc4c4f10bb28244c97852a5225c4c4ad1221e4538993d412d23e5751329e45487a6e3645385894a2b24c4b50294b14dc8a8672824b4448d913a404ad13154c948589e21b2a288891f21e25cc30f125226e889ea12d4dcb11d221c9d88912e2992f2d629ca495328a4a41328883f2de2d4c30c33c46c829c7498662874853a9623eae8872de2146c8f712e3c4a50b51e2294f509e9862047884711616c2994f112364809130ee0a69b91e9f93e10244c3994122a43c5a8a5334848b9))))),
(br 108
(br 89
(k 9 25 0x15a9aa4a4dc5fca509989aa6e2ba9f92f5fca592d1222a4458bfa4a9886894145c14a989670ea4d54f098a4626e9299a2e414a144c4981132bf826c7f1222a442933564928acb364243da26434a2a9a5044389b11e5744b53f13525a5342f88b4c44d54b15926a504a69652a699856a5e262a294f13e5244d44f98b04e5bca98ad28a8b889a1208b4c52921a2e5710910a5922184a99374d4a490d24a22c4292909f22e4a4929ea2523e89a99a634548b914a2e8a4917052c913029a8585352b27a848a92424c29652bab890d0f54a45484f9722948112d2620ce1444fd231522269b89f94b5642b52514b4bcab841a5a13a4fd774d45c87a9a253ca290929214f4d50d5542c4295292922529a8949354942955312533452517081296334aa96f25e214568952122649888baa62e4f543c14926529246214849370fa252504a508f2c448c529225543029a96f29627e8b95344c48ca910943c45c3d52315a43ca299a434c9)
(k 9 28 0x11345c274952a650ca5a6a4dc25c434ab4a4458999564091e214c930655c749551355043249111345c3d8ad2a44381ecad1ae4f894a1e21a97855a461522b42b4a54b42045294122e928548ab0a94353121215212a5599a0b789d20c479371524f8ab0fa24420c4c41ed294d45497320e4a89aa9e1692c29a941246106988c924a898398559526584b4c592544c2eab09251355044e8992de254f50ad54c9792912953d170c914f5550d04092e6696204e9174d412a659520a94a49927e4bc969312ac3e887212a484d458c4b5554345689aa1e26a55487985282408318aa5ac27ca510f15a22c9f891334a78569ea21a8989a887a5243425d311435744347d10d5bc5492a0731524a82793e919625249b16f09693f3d45695148cae84ea8252c9788515253c8b88f226434a490934425a5885fd2521a214b29452928b8a28b69ea2746b8ad0de2143286ba1a9489fad60b127c5689b2124c4a52462b221a5242e93f11e5c52915a5483d4b1344b9))
(br 84
(br 101
(k 9 28 0x488a52ac584c944c11e48902192148b0aba90864a9e14a74847a520fc6894903b9624f4a49151a235455a622662f824ab89224c44e8952525984889996344c748fa052a522ac314244a5484b39924946893125a5246aa121622cc648898c92aca48d11211028485887a2266aaaa12121244c298e64a43d87d2ce5241f8428c508f2929b8a51093549108f17c2c24249499214c988d512a2244e8ce25856c8f00a9622cc3584111241ca48d111a488294c91aa1a5091640d6648590961f4448b10be4a44e89e22a4848b8478afa9e54cb3925077295132c655cbb0649664942c4648be24a3386f0d2122494ab0b1262248fe1612cc4e9092528782ac912122949492e0c944c4895a0974cc4d47312144c2984f029a5250cb50a5252318484c90c94a5491294c4468ad01953b4a4898295134844ed3111e19cd597b0862ce0cc39839a5223c13c6f26e252a48278a60de1f4430535ec4a52d135252929314cc454632ac0742f90f2262b4348fe2523250914f2865d9ae1922ecb7)
(k 9 31 0x42444cd52823149a858a4226256884a52162454948d503daaa5cc9488b2d4558a082cd2f5242991724644c369072be5d848909242c584950913662d0f0d12924a5650b555c48cc504c50f4249099b28244ca5054d312ed4f0b333411aab9312b4242ab9922ae19a55ac605286614c899922d44a97108f192294ad92f2442f84890e15322c730978f61cc4592e314878cd05c5732ce398ab21e53cc393512a0f4218d52ae58c8993616a1366695a9d8ee1329092521e1fc2957322a4b44ccc529612c14c9708f53c488d3a622344389f0d618cb189da26192398cd1362b42822ac3799521a1c4908a5262948632ae4bcbb1294247735c4a49897204aa4235c5c84da52424628b715a968968989626889099227a242b090d13332455d4f16e4bc4a5070979624d8b090d5544cd0f15a2c227a908c921219c5690710e4c45bac612126ca093d2ca334628b71aa2b4849291925547b0d70c526c899a32a655487a8622626c5c9a22e23245c8d145d3b1132124c4c59072be58c5c93729653c468d5192574b286a9a25d84ec6ba523349e9712aa2dc488489a2314568bb2ca324ab9095cc24a0b94946522a594b08210a219ccc86ba8222a20a5222a4a45a9aa176504610b93444a5211221ec5b90913231464a92348a088488d484ca9172262e42e8b513d2926a8a516e1aa8792308a8aca1e41c9e98504211a2c96109b4ec4c8d55244f9090a21c43d999242504338a54a435c565292625048b8409294845049f2aa1492ec5991313e274a09a23152d13b2b46143e891121294aa91721e2dc899731762cc919153244242b2614c918a908be94a2c65a8b721e264424d115a2865d8d50ac9aa5c8629413a55712927a4b4d090f22a4944253b1722b48b827d413a40e2848e90b219c3589f15a4ed8121a19226e898b9344424d759485))
(br 102
(k 6 21 0x7d2cc329732125bcb0937504b293b0994345690f22a28291855aa26488a88524a1714d492a2e25c4d4bb16e1a42d9d21173a4b91152542cd31)
(br 93
(k 8 28 0x1590d2112565212c44c4b9048a62274b389526a45c349aa5252d2c612a468b09315045244c445d4935492840a422d45690a25a11e898ee51421e6aa122a652c87971524aeab2274a79632462b4a28b30715cca093512a1dc98a522524bc2051707e25c898b513a27c9e8a7a8a48c598a2a9a1dc9a8534d12928494115ab2812a89a5a4c49e8b30ee52ca28a2a2e21ab990f29e574b1935294172a49d225e242a48a5324254688d5112324968a504d52121257ca0a9e0e92cc615351a25644489a866166648b702614d5309525c10d4344c50d2525226aa2889a1a43c2c51732c48c908a50a51a45254f2c64942cce91961dc9e9350c95045889555c4bc50d2112a4d4a09ae31626a48c4a4b114a6490f226524a8850ca49514a4b9212162968a090949452ca794329298894a6e1234d448d3112d44c2c51509d2928b9a20d245c234891174a4918b3254f5)
(br 90
(k 8 35 0x4f9022ac458434834ec879312d648ca78911292ccaa8d116e1029a89a8ea0f52525acb394330a4dc9188b2e64f87b2ae32c8388929e494564d121a4d4b11552c63d444a261022525894a2e43b86b1061549898f3165f43d8cb2765ad0f0fa21e488b70991743a8690995c44e8ab2c62624dcad9252e652487ade13e5289729e354aa8891a284829e5887916e32c8122e22c4a8589122cc4f8852ae52494896972196528849a290827c812424242c87b16632c4a8751a25684545284a481484b92ae214ae9492ca3547a96b0ee1ec4a89126a32cd7)
(k 9 36 0xb925235c848748908ad0ce224b98e944cab89128a0ac848d72ca10632486972172458b61162e5930710ce264b294a254294c50b91252c4b309b20e315150b9262a4822d2d1665b8ab045d3b3a498864a421324a4ad09f424266309132dc27c5ba961620e690a5a1164846b8632624b4878ad2e4690b925243ca29131ae2244c92321252444cc90c917243c4d96e2546885c93e156628919662783988795511a29444963252355091ae2420c252890a1248c8989129623cc91a2212988898d74543244b4732b41e44eca7a5214a64898932244749572c47701169a88327e948d10ea43caa96213f4a5152ca2626a820cb1252a084c4b32443482454142427ca512915a2651715513e43d4904d4b154c4c9492ac264b71120592c4b93d4077244485551135e4449624341062b52127c2c52910d5cc45c9a9ea354564a5027d312c4b9a1e2766287a93121a4c96529235c48414a908a792122cd72ca1022689122e43c5684c83885b292264530ca59416c349025f450ca50a52b44896b27c45cf52e44848b9d24b8c2a764dc919452ca5593f2f22649292d29a564949492620833243e9490b326444a1221c7a89b0c93143695d0ab45ca88b7099242324b19721664a894a1a1666884f93f1a24b4a893112a21c4d9591662345c95a21a6a86494115a1dc4a4b316e434ae94a2424890a0c491331a5fcb88711220c926e4d53b25a1fc42929204598952ac988434730fa2cc4a989106aa852a1e1922ccb10c923c245151132b41f4b70ad21ca485b8813d413b4849493515a0ac4893d26e214a29152acd7094887204528d54241667a9093442b497274cb)))))),
(br 139
(k 9 28 0xb10794dc27ccb25c2e4c31322cc2865ca2a2a4d917635d592965f53512a1529e8364b93a45a89a9370c62dc5389b1864f4cd0a4a6a97830c9fac2335011255bc1614d5011ae50c294bb12e3d46185652f2ea604b899a5345ca8a0d922c588e90f51548094d27e58d53032ca48ad1763455924a58c619651ae4fc9a89513b4dcd927a5145aa5a09ba7629c5a8a91721a4b6a9235c5b92528a26a4bc5d9921c4528b127430cd501162544c9b2ac8970d62ec44850cb38a1ab25ec4f9911aa7a85d912588a7052cae9ea654bb986978a916e2d44bc13a60cac88925e7a962234a48a52e43d5451b32e622c3d96316a254588bb25e3b8448b51722ec5b8b31b26689d89b2d65ec9f9953161ea5c94516a16c3b97719a2dd374d4ad86910a78822cd713a324d588527e4b41e4b08532e4388f11d22c44fc4b9b21e22c4c308098636496a5e27e4b53712d16226c748610e22545693d2ca25e52897ada1dc808f1176274b313f32d29)
(br 104
(k 8 26 0x4442158b1067a999192a495d1aa2b278827a762b460d510c32445b82a97613ab6901030688a96215372e261c274bb2ba286b789bac210e78897b2e19c4dc4e89b1963c4398ee1866a8b74c43546196126e9e8648469725488893111a1cca19552a23246a8b926a1e23556726e998a584f86a96513e2625d9852745695927a978b7152324a888d424a988883656f2224c4619621ea5c88896a2dc45830d59262444bb1375944885d84dcd92664fca8ab258c978b74d410e5c8b5135245810b513a428589521224bc4a8992a216e5a8b13552d0298f64244dc1f85309f09921cf50f51dc5c8b12cc21c9b9762960eebbae626a2ec4f50929662cb9aae2ae6585d89d30c27d630bb2dd1f09a8b14ec60c2444a8549629a96f1355f4af84eae219c5ba621492aa544aba965c8d515726225458986594595670f532515)
(br 154
(k 9 32 0xc78a71064a4318b58cb25a2c44589b4fc5654505a94e3c5630a76bc25d4b12d2c69d85d8d90ce63ca585d9e22f8a2a3e54c10653a662a63b82745694e5849e83f0ce21c3f85f0a72446c87717626c7314e50cc324a4b48a9810ee224998b11361ec5d94b18b1b250d5907f54c65830cf118c564830b94a42e5451594042e4c909728a0f629cf52b4444b559c4f45a8439722987a84d8f626227e8a92f2ea4b54328a32d370a50a53d49496327619c1f87b0e227c2524dcd72d44d84493a1e45384a51130c3c4cb0812b44a4ac9310f52ecb18949865e4488b52c44c85894323e1ae9b858a763d4968544aa962a9949058ab27884d98614a30d0112919cd92542c26046513b1ae408528d725e808b093a3544ecf11620c69882e2979b20a69489126247ca59672e4244b887f28a35c568cb12d2ec35d6717232432d3d2964bc21c4a8b127455c658a712a5c44d8b125e3c8528b91634c53f1cca908f8bb0f6364568a92545c8b1169444928c91866686684d18636454cb12a23544e89b2962e45649ea6e5842e52d2661b28a85c91f296948a58c34048888a89ea6e4a454827c5649490e298cd36499809a2990e8f84b55719c3345889f08e1f84d8cd1dc2e4a704f19a22cb74ec2946ca5e0998e69d9451e26584c8a71491dc788a91b247c3657327632c32c4457b0cb2fee194d3065cca28bb61c4ecb711f05d13e6c911196584585832929ba622b2067364ac9e23343f9612965243652f28a1b25c85ca6630e2964e8a749454cc91512ec4bcd50734b4444b73d4b3)
(br 89
(br 164
(k 8 21 0x5c89d2a2584a29764949f933041a8aac94d14e54c4e8b90d9604a50d93243251507a902888f10978e95cc9e8d912a16a619532c226c5143d9a314e69ca987717643a5210e2125144d8e91b22344a4a94bc6589519222d3b10928a14a94864b0a2765397d1e22e51f1b32e669ca28cb09d3d49991f0f529d310a995914d4bd09266454b29292a20fc649890812a29d88893a3c42042049b2e426c4a8f1122454d913b22a5dd612629b84a4a90675642191105c93a404ae89e13a788bda622547a89b0fe324b7)
(k 9 28 0x4cd374dc7a94505665c3b84399a27c9989d33e18b14c7f162c983f9d2454489a719b59c5394b1aa4f44e95128a4c4265a51cc588e9073244539992fa3d4a28e62c4748b918626c1303e5744b49d9520ac0e64e8c310c648a299a10e6c8668a9266c3a5e3160734bcb098f1923a4ac98b10925a9e9371b247c78b265448aaae2124c47a8ad11a0cc1f8430a6122274ab8a71922348a8750664ec588e91dc3186f10668c6189f32c131274949371dc2645308e47c13a3b83b9321740e6978532964db26316bf86313e30c1522643a89b13e298ad8588ee4a4bf89b4bc55c94a6e52c8717b276326ab8de2fe26e202acb26c78aa89b9b267c9893b4cc4cc9b91f13e2e4c9098a6e6584bd592621626686318632c7886193a2ae3784c9925389e1334dcd19160d53d45953d32e4ec568acac22fe8f8255a719aa58998ee0e9122584a28cd1e24b59711647d5b0d92ca3d4aa92d12a244a28f119a22cb091f34e30c5857f2764cd7705494e6480f2848e662c888b509d3d4438d91862967891519ab3897aae3384b48719a4f4d38c585c94d1aa47c872e2254c0aae11f4f56d12d3d44b4152ab95d1222e4588cd1d23c4be94b0f6438c913e9d89693b24aa289b93d34e3247893f28a2ec4714b4549984ec9f98724a4cd592b65cc5894b27a69ca2a5205342452c1cd1f13d23e23ea291524a26eb0895136298bb21c0872944691f0622544d8f113a324ba84389a3998712252c8a9334ec10921d5907f204378c928a3d83649f9152fa439333344b4f564c1252129b9451094f48a8e91e24a48759c06e9d8e9212334be87e137302132969511220fd090f627a4ed010f53c4544e91374cc4cd151090f23649d9871d21fc458b12960fcb389b4a47754c2045889b08e32447cb91d2152788f504f334b7))
(k 8 27 0x22c4894e296978c925a47c4a8b126621c9d11211c13aa192910a3d49691f0560fc8312f11521c4287f2c2c98530c932cae8619b209d32c7704243b1b2b385aab24cca293109d5ec238770d632c2993b25c59c9b2a628622c5aa6e32e18a9e96313d4cca293b2c22529891f26e54cf1173022d292948a92558c564999ae244a184cc949364dc8f92f324244b506bac627ccb0f62524cc7492f2e44945c840a5221c80b561634f4948c60f22024589d2c24547891f6640734a4af96b5cc979372866ed310a29014a4319431224c52d0b9848aa652a122c24dc29cb09013329488487347c26d5322a2525c8a2a862b2294a58e925e18d314fc262b0899a6e4bc808f11922769496227a50c2c531354a915733424a564e91ae55c2e9ab09526296887286324bb))))),
(br 171
(br 122
(k 8 24 0x13723e5897310e5143654f24654ca193326e78859af25742148b03648f9532c51726e48c998969662d46a86c8d222559052a2e9288b9352665149b9923122553d0788510b235ca78692c22749e94a3246a8b526e4cd4906ca2e8a8274b12e4162564388911929a9251ae354a094326ea8859a2211626a4dcab14141c3f8570b127a5b88f90e2d28a84a8ce214534b51072e4488b312326c5044693a5243165884a93a4f4a99992ea45517083a825449b9494b4d1)
(k 9 24 0x5988f9070e915c22c872ee9a86912e13d47c91953514565110d52222c5150a49724456d06590e1629292f0ee2b288a1a13547ca19071622b4888551353449e93358c4044352319c26aac97928250cae86921a4a82e4b0a6a202a493d1e250497a2e1332a25c54f10e2b49296308129a2b50726a2b28f92f4840b153c21c56a4213c749252e49d05955124a25d590489621f4d915a214348a48b08bc8a49173644b98d3c42c889162ac96929435452ada4f4294204b1484524b0a02202a08752229684bcf115a1e2408952a22144bd1123e48c928871721721724452d0922864b5510b91e22c82c4952742746704a8d247d014841432ac4b91f25e8b8b92ba5244286713621cd9554a491f2a25b4919430ae1228388510e25a4e91129612aa783492325a4d86dc9b1562752f0ce1722540cd112b4d10811214d4e90748d94d48a92527a21c3384f0da5446a89d1e22e54530c2e4788b32864dc4dcb1aa62ac4450d10d242107364711564943651723e2664293d06922a4948fa6e22e53d411212dc5048ba0223e2e49b9d208550c9a84da6ea991612e2ac3a5212025bc2ad1715a5843650d10d2cc50d1112f11f27a504f12de5849192522211690ab23246708508bab24dc9790d3644bce915147c174911352467893d2a62e447d015143129e888a664dca992f22e3656d1350b326e3c42ad17364a99012ba16c2e4b193325e16ca0a1a5b49e89190a1a42a65444b93d2aa4dc5c8c94d45990147c24686a221351566c8e92ba5c45a88d15a25d25154cd10d24222a19a2e497a422dc4d8ad0ee21a6ca221214d4174ab12a5bc294b921a514b293725e4b4a909e90d12a5c4a6875485530aca6a435011013544348d0909522e4a288d03a85d15a908c328a334a5494d7))
(br 189
(br 139
(k 7 17 0xa0ad27a92d0d21e2a98c91ae2964d4809b24348a8a0a7a0814b4a79352c647c45a4226a514b916314f2964f4f50c668cb384b2429489a92133412d23d4b2025d44b4d92c66189e830e898ce4b54513a2eaae9212965ad2f09ea521eaa09012de51537)
(br 131
(k 6 15 0x1d2948f10e94d51525a47d212e44a8b18ee2421494352f2be53cc314932421aa2aca32c21a949b212d48c4b5212aa4dc869152c66889099a1a24a49b94b22a7a82a52111a4f4d7)
(br 143
(k 8 23 0x1b8cfaee2e22acbb8545235acb99552a626e6585313a3c4370aa2045c8832464b4b996323c4dc8b1991d2334888c92aa3d4671870b95d4bf95525220c4dcf139e54c19d9f2cc254294669d25ba6a6bc4dd6d01b92f13519c8894a4dc2785ba621125ca920b352414c658ba91e29e69c9b90e1d233a6a4f827d0114a3345c88713a2a6aa88b12f20c9716305886e2dc4d497135294d38db90133484949077325532ce57c2786716316e9485ca5e90861d770848b18862cd8721c27c532a613e3986f07722c558bb91e08744c7aace1622559f0b1b0e6dc8988e04f664a593515144c670652dc26a2c4870b313c5588b2e4d1)
(k 9 32 0xb393328a89896aca3a484847aba14d73cd796d2c22a49e9a72ca23dc317768c555351724245596d2c235c9ea5a2a4a295d64c59d832822265356f0c65ac564434a28c91352a488a265b44cc9b9a2222ae9091114c45ad3d0b7a5a3c4998e92125b49893d5352f17508734444c98941434748cd54c4448b088854a5a8996f27c9085dc6dcbba6627d2f2ea4d44393d2d60c96a56728a584435731ea4c4749535245cca29094a45045444e88b0ee515352665247a9112525ad1512d14a2e4669092225fc9488b13e25a399451ae60c3196b0d10ee4dd2f1375bc2b2a4a42226b397352c21c9e89b9674bc4dd49242af8b39492824f488825e10e2597f61c434a6ade424a0a264a432d1117222c668868cd22a29a6e13e2a43788311a25e4e84aafe22c4f12f3662a6e39675acb9898897a263344c55357c59c57d1312a21c670a493132e978cd06e2e4c79131375bcaf97f2cea599f1ea599630848a94a44f97f0cb61ccb8d70b34dc0d944c1b97333e35c5c88f1169a85b9375243346c8ce26a9484a92e8a82cd2913e44cf515316e13332d1313a524459092822c23546706723c23d9f2de534d10a68d72ce2e4a89754ccce92928216ea59ab31e1164797748430c52d291b34856b1670cd4dc89a1a2260ce9a89f21213aa4833a4232ecf83b86e2ceb9a5e166177544ae90e25c789611165a461d150971a29994112f4a4b196f0d12dc555371332da4bc0e494aba58ca0a1a21a6b84a8b114a25c30c2e49727425467095344b188b13e37659a4288a9e0868b959c5053727a2be989094bc9995331e10ee389ba224846ad9f1ea58d23))))
(br 153
(k 9 28 0x42414a35c928eedb95919a2e46dd132fe0ee44cbf9735549e868abe50c4f8354d71734a49190d12d44c514a0892a92544689b221a66ace27a1b2295451dc7a9551363345ca6a42432d112de4c40ce252b38eea484d86e2ce4a48988e14c3d5430baa5e226b3a1a13a22c528d5262584ac96f31a554ae96715519c7a8851965248492e2524249197129a0dc9897754c0ce8888492932c2989b19a2e42e52f48434e425b731e22cc19530664797f0851b74844d92f19259c2aa5252142458865a262da42511109334b70205292544892127a54466845a2224284898aa62e4d753c30e60c5d4a48a69898527a59c254f50b12e4a58848a530e59c7496e5146685b82a89d19261ccb44c444a48345494c47494519a61d4312e226226b28cb152324a492d25286859864911344a88b91d244c9694516f11654cbb94512a8690912e4789890d19a4f4d74dc25440a5253c468ad2e65545550d28a52c658d91aa544b294d35cc789f0d74d42749085688f1e23646aa5a22cb91922b26893d0692c42469a9293d4484e90d933507)
(br 183
(k 8 29 0x4348892d30a5c45289697259c7a96328a166a9909165222364648a50c95150d316575371521a24e86721220cb19712a6898b393133474898a4226e6b84dd292b2424b1953242a48b18b6a424dc68a9625a928504d10ac92928296a1a30cb98672e21515242e6aca5a1514b51316e33484ace089a1a524318c32964a477286bb85045054559cdb89d25c166a4866ace90850c80ace2ce909ae26e28252c90b6e48cc18b74452f090aee4dd5f0c7a861dca09831ae344b28e914d564292485674bc50ca919a32c7a878891a1aa28648a49b23352514925e4955f0770a950d4f0d125e2a54b12331e5753741c2a63552d11a30c6881b2a9ac62cc61a522965c894a025848684ea4a32451480a261612da224908c32d2504548d14b46a8c9252404869622826685892d30610a4b4a51723346b89d0d944d2f12f28aae836545296484ba91353c2e48994119a5746b9014dd17)
(br 165
(k 9 30 0xbea424c46a96128a2a46b92520e2c2131444648d728641c9eaee5144851512f2ca504b0a4a2dd490a2a6a4944952f3644844953559c35c4bc6b88352419c9aace292a88b713e4444b987041a6aa18c30b1a92909094a435ca788395250c58c9f31e20e6c99730e59cb2abe2527a894884a429684b8f53265944f86bace574d184bb0623cdb87f20e2dc1fd4f4dc20e16652a92252848cd25e4c49b89718661cb9a3e0914b45984127a5041f8671065c4ae9451aa4c48f95f2c28982a4408b10d265c4399f2624242b89f2e24844191e514b19870370fe61cbb9452ca4d47a88b2dc44cd72bea98a084dc6aa6227454965172324a09672a68a9131114b49091f1371865241dd772425045ba5e23e485073440549414849a9373566b93d25e5d4204f11661226184e9a2a49870f147c64822d2109e5c8b111f44c26a5894923e4a4839371ae30e5292f1522cc58c9f0418aa44d9f09e25c294839166c8b1252614bc8b74d46a9b72ca1293c57d35226aa48d731a324525152da554615612a65144a53d0ae9629297523e4dc494a0a267a88389a91e10658d831664a44f8971024849784786930c33856a8a2a4484458f528a35c429490b14bc9484f1aa5c847a262265ba5a1e261c4dc458f13648092133517)
(k 9 41 0x1ea53c53d412c2605170d93246890119a6c9713123241998309e5e4548d1202ae955292485351492dc748504809491aa274aa96109e485171726b88720e5dc2d9730d221420ea28b71925ac2c4618a517221c53d0d11735d430be91759d352ba06953d21121214515731d2948a0aca1b2485512120548b719d672a25ac4787728a41c2ce9aa5248427a4620e485251434f42ce7a9211233446b84f292434bb92532c4844f9832ea524dba2213e988a08b3a865dca48a916e286a293d2124c46b9354b42868b89b152324689552d25cc5c89d1d25444f8b71ea0ee918852124442dc871ae4949093125a13cbba261130eaa4a2b4a799f07e22a53cd9252a09010f55244b456827a2690a2e63c9e9352621ea918a494f5ac5ac87043a4665aa62a60b9484be95119a3d46587741c9291328aaf88985b90e1450e94d56719cd782a47a9164241c82308e21c2d85f0de19c3714f27c59c7713125ab689113d41c5155f13510721c2553d262514a489e04259f22c5c8cd1222acb3aa621c8987318641c33aee0af93e1dc4590e26ab390761c524226a9a8a30c6693545d1f))))))⟩

theorem closed0 : ClosedState 0 238 (0x80062004800000000000000000000000000, 0x900b8000000000000000000000000000) := closedAll.1
theorem closed1 : ClosedState 0 238 (0x4062004800000000000000000000000000, 0x800900b8000000000000000000000000000) := closedAll.2.1
theorem closed2 : ClosedState 0 238 (0x62804800000000000000000000000000, 0x840900b8000000000000000000000000000) := closedAll.2.2.1
theorem closed3 : ClosedState 0 238 (0x62004000000000000000000000000000, 0x900b8800000000000000000000000000) := closedAll.2.2.2.1
theorem closed4 : ClosedState 0 238 (0x460004000000000000000000000000000, 0x920ba000000000000000000000000000) := closedAll.2.2.2.2.1
theorem closed5 : ClosedState 0 238 (0x2060004280000000000000000000000000, 0x4920ba008000000000000000000000000) := closedAll.2.2.2.2.2.1
theorem closed6 : ClosedState 0 238 (0x2068004080000000000000000000000000, 0x4920ba208000000000000000000000000) := closedAll.2.2.2.2.2.2.1
theorem closed7 : ClosedState 0 238 (0xa060004080000000000000000000000000, 0x49a0ba208000000000000000000000000) := closedAll.2.2.2.2.2.2.2.1
theorem closed8 : ClosedState 0 238 (0x2060004080200000000000000000000000, 0x849a0ba208000000000000000000000000) := closedAll.2.2.2.2.2.2.2.2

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

theorem result : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H2_R1_H1_R1.H4 := by
  intro c hr hb p hm hl hrt hp hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  subst hm
  have centre : ∀ q ∈ ([(113, false), (124, false), (110, true), (127, false), (111, false), (126, true), (112, false), (125, true)] : List (ℕ × Bool)), c q.1 = q.2 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro q (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    exacts [hl, hrt, (hp 0 (by decide)).1, (hp 0 (by decide)).2, (hp 1 (by decide)).1, (hp 1 (by decide)).2, (hp 2 (by decide)).1, (hp 2 (by decide)).2]
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine use ([(113, false), (124, false), (110, true), (127, false), (111, false), (126, true), (112, false), (125, true)] ++ [(115, false), (121, true), (107, true), (139, true)]) closed0 (by decide +kernel) (by decide +kernel) hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · exact centre q hm
    · exact hq q hm
  · refine use ([(113, false), (124, false), (110, true), (127, false), (111, false), (126, true), (112, false), (125, true)] ++ [(115, false), (121, true), (107, true), (139, false), (134, true)]) closed1 (by decide +kernel) (by decide +kernel) hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · exact centre q hm
    · exact hq q hm
  · refine use ([(113, false), (124, false), (110, true), (127, false), (111, false), (126, true), (112, false), (125, true)] ++ [(115, false), (121, true), (107, true), (139, false), (134, false), (119, true)]) closed2 (by decide +kernel) (by decide +kernel) hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · exact centre q hm
    · exact hq q hm
  · refine use ([(113, false), (124, false), (110, true), (127, false), (111, false), (126, true), (112, false), (125, true)] ++ [(115, false), (121, true), (107, false)]) closed3 (by decide +kernel) (by decide +kernel) hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · exact centre q hm
    · exact hq q hm
  · refine use ([(113, false), (124, false), (110, true), (127, false), (111, false), (126, true), (112, false), (125, true)] ++ [(115, false), (121, false), (109, false), (130, true)]) closed4 (by decide +kernel) (by decide +kernel) hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · exact centre q hm
    · exact hq q hm
  · refine use ([(113, false), (124, false), (110, true), (127, false), (111, false), (126, true), (112, false), (125, true)] ++ [(115, false), (121, false), (109, false), (130, false), (133, true), (103, true), (99, false), (105, true)]) closed5 (by decide +kernel) (by decide +kernel) hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · exact centre q hm
    · exact hq q hm
  · refine use ([(113, false), (124, false), (110, true), (127, false), (111, false), (126, true), (112, false), (125, true)] ++ [(115, false), (121, false), (109, false), (130, false), (133, true), (103, true), (99, false), (105, false), (123, true)]) closed6 (by decide +kernel) (by decide +kernel) hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · exact centre q hm
    · exact hq q hm
  · refine use ([(113, false), (124, false), (110, true), (127, false), (111, false), (126, true), (112, false), (125, true)] ++ [(115, false), (121, false), (109, false), (130, false), (133, true), (103, true), (99, false), (105, false), (123, false), (135, true)]) closed7 (by decide +kernel) (by decide +kernel) hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · exact centre q hm
    · exact hq q hm
  · refine use ([(113, false), (124, false), (110, true), (127, false), (111, false), (126, true), (112, false), (125, true)] ++ [(115, false), (121, false), (109, false), (130, false), (133, true), (103, true), (99, false), (105, false), (123, false), (135, false), (93, true)]) closed8 (by decide +kernel) (by decide +kernel) hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · exact centre q hm
    · exact hq q hm

end OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H2_R1_H1_R1_H4

theorem OMA.solution : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H2_R1_H1_R1.H4 :=
  OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H2_R1_H1_R1_H4.result
