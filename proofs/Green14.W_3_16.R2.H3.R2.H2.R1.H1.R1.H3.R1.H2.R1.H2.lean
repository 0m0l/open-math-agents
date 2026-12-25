import OMAReductions.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Branching certificates for 2 groups of fixed cells with cells 110 red, 112, 125, 127 blue and 126 opposite to 111.

The lane-parallel unit propagation checker on `Nat` bitmasks (`step`, `advance`, `splitLanes`,
`reject3`) and its soundness proof are adapted from the merged `Green14.W_3_15` certificates by
Michael Siebert, from 218 cells and 15 blue terms to 238 cells and 16 blue terms.
-/

namespace OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H2_R1_H2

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
    ClosedState 0 238 (0x50004040000000000000000000000000, 0x100a1118100000000000000000000000000) ∧
    ClosedState 0 238 (0x10000000000020050004000000100000000000000000000, 0x101050100a1118140010000000000000000000000) :=
  ⟨(br 144
(br 98
(br 92
(br 46
(k 7 18 0x49a260f6599811362566990b09f31c19e859061262164f87119e6b86b8cf10b0933bc9b96e31c9187796646c35c339a626d5509791f33c9b92b23634d0308507119eaa9ce10239c378d71a629c388850af21234c9d9232e21c5172ec41c6b4aa97113645d031de102958519122568d86d12b34c534e701893e5d9590e2b696340c6784110b45c379071de1027384f952424518610a91c44489b17634d05)
(br 34
(k 7 22 0x9712621c479a6a38b50f626c559232162a45b88b0e2615131a61ec2ac5b11e41c22c770ab29c2a28995e2265188599e53c819ae19e6385a8b123648cef1031ae26c3791716a25c339ce1de0fa6b94f18e48c818cf16a39c590a391f2a221c308b70ce739090ab44c4bd0b146146779231362d441cd30ef1ce53c418a72461b49e8b722642c8189b2c52b15d0b539c859071a616a4792313653c818c70b23bcbb)
(br 65
(k 5 13 0x5b87111640a062063e8499ae15d205130932ec40cc70679626990906129c40c6996a1ae54885)
(br 88
(k 7 21 0x1a629c8d9de1cc9986120626c9190b02a2acca8e712327640c7382595e26c4fa5613b3bcb30a6a2648c8b8250920d45996e02382a1344b8710c226c0e90239c5799e09f0ce1245b92f0fe0941e9de5548590309339c42ccf0de1c4ce9121b442c8b8519a619e23d3310b2ac4acb309f2565b8778c239c2d)
(k 8 31 0x1565b95e4fa9a1241e84d0b610a3389716a13e448410d7185130ee29a8d88d9ce236828caa4612e8588d90b2761bc590a31ce63810ea68ab39c4f97613e2ad030958772ac778c71c429e4f9661ae2ac8583d09a2d42c89f33c22e6b9a609a548a68550b42ec6d04cc8b855aae2a61ec4b87344cd71522166396b0c73bc3086796a19e3389b0ef2cc8d819cef29e26c4787121646c308c72665da9a40c73835d172062cc5489b1b92c20d722c298ef22619c9f92355445d851231f41554d1132dc9f0aa9ce958818d722e5645358541c2562ed4d1ce40cb5058d0316e4f92b0e219c4d8bb0da6756d0bb46d9502c6899072aca89ae51c6386b93e5a45b8b330e46cb09315744c49b91f0e22dcb58b311f1524bc838770de4dc4b89b1665accf1ce4fc91855a361ce9986b9034ac4ccef41435c4989b2563bc2c94734c81)))))
(br 88
(br 79
(k 8 28 0x459272ba4cca19b633c3b90525e5bc23c27a6da0e1bc3e93351c919272765fcb79432c67384494f2625bc408590ba1f55125681881a1620689855a2e10333ca30ab47c22ca50db3bc498b18b09de5984a4e72265b8af1472161f415d172261cc9f92f34c0fa4a50711e1168b90b14634c2ac8195e1294cc9e95d2de4ec9891922642c8191f22e2999609248c6d899a520c439c9991215624caa9161a63e80faa78620b41d55d15d6041bd9d09a2baa38a7ade4ccaa9172042e8da0ab45c838a385d0fe24c8b8b7156739392561b6aa826cd316e898b323e2764bcef20a11667822d3d15d1024a44393b1a651c9c90565c45d550af1bc498999ce2ac20455ac6658578819ce34c36c9b0e723c23cef30a55445c2d1525aa6e2521f45283d8b70ba3685588f23e4ac778559a632c1d90b1264585b8d31cc1c81c8292a4a7)
(br 149
(k 8 28 0x8d8c0a3e4bc1c5272b651c6d9132162c6838590e720649cad90b23e224518b310e3a8d31022367782667395f27e4bc5b95128e53d1b14648c6982b8491027791305b88f94639d6312e2ad070b742d551472764e4578732a24bc20aa79954dc4dcb521647c39cb09374cc4156f0af23e618a50b2c288390308fa36738579a61ce7783a89242c4156f14a53877a52ce96b156294a58972be1fc978d32761a691854d1f604ad9270c3236778b5946186b78b30838ce4eca996b14648c578591a620ccb0979ce2a2779232b649c9d9b60c323e94a9e29e4c49791f40c21c48c6d9962bc9d92723e11b1f4e712340c48cab1260c25293129c20ea88ef44c32c6da1623e4bc9390715e3bc2c8408490722bc9707f0a4548a50c21ce11b29ccb22650c698ef12e24c5482c94a2369890b22c155b42da34c40887112838899b615e5393124e24c9d865a3e15648c49947112205030812264dc999de42d3d)
(br 85
(k 6 19 0xdb17346c69838ada4f4bc9271d5070f628c89819c712bc9183ba7620a41841a161ce36c930339a633c4193646433d0306720e29ccb)
(br 156
(k 6 15 0x2243890522625236c3ba0e1a6a98ab8ab9a6414498db4dc2bc6d91333c44c8ba7611241d1f16e658a72c230c9887528647c9d89325e48c7304d90530c9893719624c1d52325e1268f9ce1de44c83)
(br 148
(k 4 10 0xe292710758cca93b20a5b485839d6d47cce937)
(br 163
(k 8 25 0xc4226d28cb29e48cde8592a65c4584831a658db911215e47c2044f4ac96f26e1167391e32c9789ba3e8188ba3623e60c9e91758c36c578b744c204206578ae69840d190cf4dd0511b42c5bc9b9deae84792f33e5dc4498b3a2684c49712665649d91313b58477aa23725c4b090b4c4204b08da94323e4bc1d4cca3645cb48394645850712712f46c4b06712f1d5714651946c8993110e3bc8b90509b5bc6995723e08f5847d092204611192625489f8188815848d88f9962c225b5208b464999170de2d4d285d1061442498922441c4c47722647c978e20ea372408d31125ed3d13d23220dc50b2a688387508f44c8f9531b620e7390b1a120e8d8478af236a6aaa11716a478db0938ce458b0aae30c2e9330618ce5bc8114e102698738831a641c529a92322dc5389b18440c276b79052660ce4591e34c408fa16e34c738871644dc83ac662d85)
(k 7 17 0x15511b47d0b1264dc8388f81744c48346c97aaa4dc20cdb24e73839c6191f2b22dc498a32b6aa95e5788325e16c8b8a510236c858932766989788d9131860ea538d315eaa96f08328c3f95b3bc54d031551ceb8846ce72326584d8ef14e4dc8983b99e4bc598a316e1231d4db08124c39ccb23c1861dc4daaa23e7787794649c579370cf44c4dcd30ef4ec5549311f32c29d030af5c467)))))))
(br 84
(br 107
(br 158
(k 6 17 0x6dac20a48b34224c1a83d0921445188b8da10231c939c120629ca09a90da15614ac606d7157928e0ca29e11c6129423c458a728221ca3893464848af)
(br 220
(k 6 19 0x8127ccb0e24591f25e1dc204e722e116318671460e244c8b92618427c19c931448483e95e27644c8599e18e4384dc655732668991918f41c4cd2b10736cab15308122c4e517282102a38252522bca5)
(k 8 26 0x15514a2822e8931964dd5d14a1964790314e4ac4dc05561174949160e233c9d88725642c819630baab838a4e0cb1142e98e0a544c779460ca9165a48110e28cab96118e2ac1e8890da1682048b18e2acb8b7a2262aab091711f4a442c45ccb2261745398e40c6553719c6546392b0e224c5588f02d6749488b88a578ac84f8ba33c41cdb25e4ac7795b14e47d3f02885d554b984523e33cc6822b8a8484cd812c24ac9892f2764a49f8a5694352338a32ae22c478392824dc1099533a1c4194350da42457b5a099ac65598707d31c4592b1134dc53897a120bab0b0a1022c22828b845c5d44d811616b4ac8989812944ac97a0e22e948839172268486045d2522ac5288f2b25793f12b6746742052965447c715b42824486788fa1644c8384fa2e1b63e814ab20ce2490208f0811261088a088a306708106533c5591628c4106a11257836c5d1460d4328a220e44c288c722e4c5470492554d)))
(br 10
(k 7 26 0x41c8b820c810c21f4e708387d105392161267785d03d9ce58c56d3b14740c378ab08324c9c9b646ccb15e2fc5393320642cca93929a116838291de11620c5386f2726d8490db1744dd8d14623c288528c28288299e08b5349588fada4642496114a4249f8af06a0440293926e6341084d0516549f07d0f40ce1747d1464e44988312a0f4248512f21ce30827c8133d55)
(br 38
(k 6 18 0x16305d1330523e8ba0a21093e1c42048315e56c8f893072715550ca1b427d3907a1c51c43e8870921841098d07240c9589f04917467)
(br 170
(k 8 23 0x5d2c2504bc8a0825a564dcac84fac25c41f44f9310a26388faa6c085849f654638db204a98af10e33c0885127e24d4d05329a4248b88b2ac1b42e8e21ce5e48287120c39c828cf1841a11f5812825842882d2125e408971081184418930e2ea8389414e428c1b4248ba1e82e82e93e5844390b0814cc4dccf1411b4a991b11f20e958a0b42654419120e439c8b90323654c41865a1619e3b83695e0e28f95b0db51c1284f87a21c9c89338ace84f8cb18e184498cf1564e42891b32a424ce88907a4fc1c8832d460495)
(br 65
(k 7 18 0x8b22c811961ce21caf11e25c518b314e31c1bd472263bc48c949130e74f49f95b20a3bc21ca736c39c89a7227c4f48984594129e44c711b64a5b91121b6a3a9a1b6778dcae24e427a4093e1b42d02106f2063890912a1024492929432d0b)
(k 8 26 0x27a44c4ec9e90727e4bc9388736c8588b8a71962bc53ce740c53c4f51720e3bc738bf15e1744494a2524fcad94726229439d6b2124f447d3314653c32ca724e48c25cef09744c3bcaf10742c2d50316623e294bf4ac161204a096938aa696a638ba4cc3f8a3058410a9a40916252578108dac083eb2a2c2ae8a091711622441420640849534778ba6543695d15e3390902218e2882880a0d42c24487a29a7153d05748126e0f505674b883905d2949f93e0459024f89b9120e4534a7282206b693d04f1c41f57108f25427d090e62ac39c9ba5654c2822292b6744f44f84b07a61c5296d5849fb1a0e707114e22cdb0ee47c32d1715e08a1c4ef19120a1c96119c6049f0650671c4a50714fd39))))))
(br 64
(br 90
(br 170
(k 7 19 0x19e9896642c8b881a2612e2088d9de226b486125e0ef14c739172361ce4bae61ce559370e70c20c2d4a5611b47c47ccf20634c21c1d1b613e779371dc266d484fa9e5dca39972c650c9b92f41c41c41c3e8d327c5588da6e29a7789bab2b085d8e7224bb13e12e3f8d325e40c54c8d9062621d4ab1310a42082e8d60ce1859d0db2243bc08d032cc4dd410832565045d9960ab23c3108f56c2d0cf12b2ac155611760e42c95310a4fc95)
(k 8 28 0x1769d8e720e2dc41c975746d8d30de5bc948cf4cc715410ee2144393f11ec8959063a3e44c9f8d30c70c74ec479691a64bc9f9991074a4a082220e3b93e13b2ac5992f28220846d913bc15699b5220e3bc819130ee6a4951332524bca19512b24fc3a8ef2d21042914d1ce41cb9a8e29a23c698b32b646c5589519619ca995924e4fc9d883126b083b8a38ea2ace2829236104c2a6e1963bc8da5629a41c7791b3aa34c818311b639c8914d19e27c29a67a0639c779132565453108317303164461c81ac24f8b090e0a64bc970971041747f05226e13e4dd8116427c2284f8ea40c1d50b196ce841ab612e2765849f09f47c419030bb24c658b72ac2fe4f91e0ea44846c858d30f632c81ac644cbf88dbb24dc989610ee4a8838bb10b44da904f8972a221d0733a49c4991325e4ec8f9030ef4c4a090b0972245a4594ad6d))
(br 82
(br 58
(k 6 15 0xc706438931266184bb07107e23cd718608f35c839b60e2b4837ac20e2a08ef03b0c319c8b8890623b819d170671ae458c30e273959)
(br 149
(k 6 18 0x9eac25a56b28230c6a4312764a42284b24e054a991618698855a8608b0c41098d5856d041d3d585b91b91c4544b0a662a22c92f)
(br 182
(k 7 16 0xb9b2258409da3e6baba42cb7931252c089d91727a544948390320341548b27c45c9518150420e4bdd56a419c16e459031612365fc948c70ee3396f1942064f8aa2de1129b92927e4bca983398e0ec6b5310891c4d702a9163994b0ca1853d1a108432c73a821aec68771560542dc4505504435c7145c224b08150aa4c4778e750c31034cbb2543387111e25cc3)
(k 8 31 0x2ba1169d92326634c5593d0e61fca886757425cab94b2661fc39ade2a64186055d2ec9f8ae862c8810b4a4a4cc883ac2033aee5bcb5983094a0eb1b2a6249791b3324fcd29816a429eda93714f5bc8d9992c26253116100c53d12e42c938b7a664c4979ae3224f8a89765848d8625952c24bcd30699aed2aba2558d055d0324e9897f1761048399510e45c6990b25e2249491b0b21cec4b8a3124dc1aed2ac24c4a8981332a388588f99648c6d9032362ec309470bb41c699c5143164d4a0a08203b8e74f55d29eca90b1de414c0a8223e1c4c8905286b495915b0dcae65fc7795b4eca584f55d266a78c8a462269392f19550ccc8c08893329b846c8b25e3bc38845a0a1de3989f3325bc6386218e4dca888b322b481129bbb2ac88d90758585))))
(br 85
(k 7 17 0x42c3b8e71262dc9191f09f41c9381517619681a62a0a2648c49885a3e32c33cc307539c97849a5623eb588fa0629a554478c341c8510715f08542cd719e2266d867a764bc27a5550747c11446c7539c176a898713e44c9d9272564bc22a0620d3301b1031765cc0ca499ae58c4d85db0a46c851074dc41d231961762289f45c16905)
(k 8 28 0x998839764bc8291724e1dca193122616e499372761fc8189399639c4d91f0e745c779761dc2ec8f262176b08830e629a086b09270525bd330c715406e3f92761c2153f0fa0cb07c9e88293d0e740cca8150fe1d4478188ba1b4bb0aa1342d8832d212c8b06b93d0ce1cc3b83e5a4779271b64bc98a6e4f8418479764bc829070b724c9d87f206a9845c22d0732c2ecc70bb3bc4bcdb045a0ea88d725c12f2dc9b46c45c9b92722622e4cd070bb35c2ecef0fa40c3a92a11245cd311333c32c39c23cef136428738fe56c8187130c42c23c9387f1a62c27793e0ea9b88baa62064588fa560c26d80cf1861dc931363aaaa25c918b746c40c8318e1b64ccbb05a414b3))))
(br 192
(k 8 26 0x1172522aa838aaa3e2b2c28aa9ce2e812c9f09493e13e44c8f95e288412b20e2a522884ba365b8288ee0ca2eca094613e2528390322631cdb53418e4a45d33c11751c44cb717499869a52226678999b69b82dd4d1764a44a86f0ae4dc1e90965409f31c19c491a60b54d0ae12634c6510314634c849b64dc1e8cf0c41bc519092fc64441cc72da2549b96a1de1635348d8c726e5b8499ce33c731950b72c2c2aba23c27cab91f13740c27cd32664ac9485790346c34cef04f8c740ce709f42c0ee4f83b2b21cc1dc8f2a62125197609b95e6789617e4384b8e721634c9492b17626cb50a313e33c6388b11e11313e4b92626cdb1d418e288bf077a9a518cf0de23c611072c28bb7e819572a628caf96f3065ac778d6a0e20ec68db266266caa6e42c4649ba3626e8489b9472964eca190b23e948c885dadaa09a515d23ec2845a5622e9c84dd85564a5)
(br 206
(k 8 28 0xe453c932326d90b23e41c698d70f62fc1884905198e4f9170e23a8778db41421c518e61b620cca8cb1ae12427cbb0e6d6861c9f1a64dc6da5223e39c8d93b15531c9489b33c2060625191b1363a8b50f621c4b8e70c247835c8383e9de2069b8cf27c28cb509f12c8d88595148c65846c819392ec4393b07b33cac95324623c389ce13628c6790b29e31c8488f2824a44f9b6b684f84f98e15ca98732361841287d0c736c67b1a04394627d056142ec3792a13e0851cc47cc71a628c2b88709f3bc7511e5780cb2bc51414109272162ec3083e893216184a311631ca988f0a325c5a86d10a254b7)
(br 71
(k 7 33 0x27c5b81bc650aa22634c6d92320646da90636344981d05512c22e31c1f84b0b71848b0e61e849294116379362d4310390fa0886b8930da25ca683d2aa4e4458bb0de388cf0f621c17613e5285740c8d9530c61bc8f82b18e2fc8b07e50425831926116848338ee13e428622262ec6d0a51cc5745f94112634ca30a611f27c7d19e19e5a89709b1765787b10e3a85d)
(br 24
(br 82
(k 8 23 0x19d170e228cc39616545cc63a1251cad9c526e1243787322650c93af25842b8378ca1d4d6830b2a24e51937322ae8399290ea424b086f2564dcd6a660ee13e3789b11b1cc9992b2c220cd6b0a0de6153902a2ca98e4dcada7a194d69d5236415410948d707e5843b92322640c7384d8af13e1dccb26e07e638399de3788f8c222e2a91b146b682dcef15e31c0e6aea0e27a95937272236738858bb15e4ccd7063a2e8186e05b47c44c698db0c613c2f86b93e49833ab62bc31c6f1ce1468181bcc715e34d850772dc1948318746c28d331030fc4cc6996107e0ec9f8af1ce28e6387704a1548d88d9062a6819960ee184530530c64cc659031cc8b)
(k 8 22 0x18ccf0852dc2dc771065a87322e0cf31c4d95e1468285181554d24c530b73bc9391720e42c2d8675cc5a8338d747c6995727640c248af1f45046104999e3786786717e4581d41694746c3694f2461265786f14d32c6b857a064ec6d92720a2fc3b88b19e73865885057a125185326618e458578cb0da16c7789b21634c3b8de12c2fc85a52116828379030da574828af25e3bc9991721234cbb0bf19612c3189307a1944185314622c5710336c146b69552ba4dc1bc45c8394f24e638a21769986d21220a1088b2dc9f))
(k 8 24 0x146c38d72c24a4819191b626c0ce5a86f1ae2bce284910424c730525e406f2bcc70761cc28c8f89b2ec510cf1c4a0833caf18e0eca08d70b21dc8587b12e208bb09596a6d8ea15e4f81ed9513e1646b85121632c6d9412b20e4848421b62c26546595e2b85d8e71c4308b093714136cda8d71ce5b82dd5903e98e4f892aa8104af1766844189707328cd484d8a36448f87104f95e2b9416b43282bc9505b87d46c1cccf24e5046b8cb28c15c9709205146c650cf15e63836c338a235c5d85ba6633c9b04122c22c8d84b96e2e80f8e71412bc4593e18e19e4d8d70b727d170970af27c5b90723e3bc4a8de12b654a095721624ce29a522e3bcae91f3326245854f4a42bc248731b61447104d8cb2dc4a8c2a6824c678ea1245b83aa5236c28c210ca1853d)))))))))
(br 130
(br 143
(br 121
(k 8 24 0xb10ee276c89a91965e42c45ad2935216e569311295e44f86ba6e32c2b47312923c2a42684f9622b4ab0ad0fa14c244772f223c7522c15d22d730ad2eca690b19e5c8545852f25741c8b10fa64439d3b09f9352b5a924e4c45454d1551d53308b1ae308ab9162bc979350fa39c1169b91b26a5b8cb4cc32c8f19d49c6b93b1855b42446c533534534aa8938a6b785453354c4fc57ae61849491208b276116a89591125349fada23614d3315d0b74ccb68ae8fa4c4cc98513b46ca6822d6d5449f8ca0bb15e4595327e4dc2dd1b09a912678459aeab85d8a984fae65993f236176738ad1ae48b2e17226ad08cb25226e4697e131156664b6a9a5ecb996736a46c5b53f30a684ad94325e51cca96f2d24ec94a5623623c2b4cf17615a5897311b4ac0e6588a52ac324850731745f52913e32cc3)
(br 119
(k 6 18 0xa72ec9b89baaa545331632ec56a66276849572aa51cc394b26e28c9f97220c6389d8c72661cc20963232619990ae9764d5290b91314252b)
(br 115
(k 8 27 0x2fc30c715ad2b24e45c8c96225cab0fe236478850b12dc638244ab12e564379172e45444785592b46ca7058ac64c46388d05fac645c539312ac2445316e23c339092b20624192623629d7f05c9622fc3388f0de1862fca32b2204bf8c716e1725393b11c14e8d8ba256204478a729458c84a8e16220c1f45bac64485385b86719449943424a996d24e4d4b4959262528b11091623b8cf10e25cce8832da8d90714e19c3f9464ac2c4489561129491718e085424b693529a1244b8518ba5648b86716d4a4448b12e4224bf0559226197611e1c54f12b35c1765c8c72664f82c499a5628c4991721251c538589122565b8c70ba53c4f95212922c54cbb16d46c6194f0892668484c49b9160ca998690894244f89986726e52cb78650d2424a930e26e3f8999352dc5752908c8fe55845a9e0fa61ac616245c4288b12e30c528893165bc5f9371c42ecc70b735ccb)
(br 129
(k 8 24 0x29cb595b10e4aca594311257c52d0b1264bca38b1a6e53ca991b058a8e2ac3a8bb17e24c9789f2bc4ccc90aaa6e4bca796328e8b8649510ea6384f93309f2c68b90213e5c827c8b14a4d4a584499642c5d8bb91729c4d485a4e4c451d2b0a55e4d705f8bb22c62c9f1662b4998a30ad544cc8af0d389f322459671462145695624e22c3994d2662142985d28e53c578a311e538a8a5e0ba2b4ac94311e51c2186745c544c70ad14649c5389f0d22bc639860af25eaa8c346ccf)
(k 8 24 0x2244bca197619e4d507106b196d2be4bc6589791b42446d530a74ecb78648978bf424c70ad26a6a4b1a5217e3e8b19572868384c54d49c4c4ae96f25254cac95712249ca193b52c424439771125ecb79571264ed170cb252a784ed1b51c24e8494f2aa53420e4c4a1972294a892e166204bb0c931c54c9114d45c122544ab18e53c4f87325232c5b909574d710912918e559511461f4539672864c418e5194710e1fc2188b0fa2948b8c961c22c64ad6106a78934fd0b1512aa53c2a66789f58d33067ac61f44b8a70cf53cb688da162c694848a7e216939312de2668b94b14a11e6393b30c2aa28c989ae2bca68bb2d630ca593f2364cd2b)))))
(br 133
(k 8 29 0x14f40cb68cb29a2dc849270de564ae883a4654428e6988b4d434d4b18620e558cf0ab25653c4b8b328651caf96f16e40d3317e50429c699732be51c2064090935c6189716e2fcb68ab4c425681a5e29636c1ae81a9e1bcb58a71e6574a08cb0a69ae48c51903196584a988b1624c4ab1864cc930b92a62ac98a7628e424619412ae4bcc71331472a633d4f2868d8bc9532824d4be9432964ec2ec4598d2f2424a89352ba52cd718e49d290ac8d355c2686b10653c4a4db0d250c4d92719e2fc49a7e14355d17)
(br 103
(k 8 30 0x28c55caaac62ec9a8ab31e23d1b2da36d0713359c15e9993745c53c8494752c5f89a94722ead86da861562bcc301a64794341d3346423d4127e13741c6d9de143236ab9262f22bd271664bc9883bd3310658493898a8630c4d8b311e798799ae06d29c51c49d3114758c54cd72be458c32961534653308b1cc54d1728214e5789894f34c51ca7aa21729789a9272ac22d5508131c51d1b40c34cb183595e30c9f94b16635c2bd2725e0ee798b1a8624d29044a662a6818bb1332e45790914e31c49c9995626694881a2e2864d8ce96326651c339091768d8519372b223694a0e20e20e5893124e45c7989316346c6392930ce7)
(br 93
(k 8 28 0x117095a1245ca088ba66244af256a392b4ec4ed5b16628c4cc932e44252f08b172cc8114b934c4c493af27787797e2668188b98654c6585c8a994a6b84acef2066d856c8b2124c46985ca562c46d8e61ce40cab058a864ec97aa220649d231512de2ae32c57a66798205031de63855d4331a52c42947272116938f32c65449988d26a57491a522c24aca18bf2ee1ceb68c316623c848d31e656c8b92918e8d82de204b1ab2534a1a6639ccc8671b65844595124656c658c72364bc9596d13528e4cd290a191656d270db35d07)
(br 148
(k 8 20 0x116b183bd3748c8d87798723621429ce70e714a619332129587391b1a665825677ada5843cd2327258c999471ce46d3b0db1023ccd7015e9d9122e4468c717e778ae9ce2ac598c30999ce58a4e1230af4acb3891951296519de4bc558d313313349c35d7d15e79873a3632d8d0588a91ae2e4ae8b324e1dcbc869a5e214739de32c8da9e2ba5e43cd374d45f9961f43a88115a2a42c68d9ce2da584bc9621625588f16d50c5b4ef18e4d439c659b608f5b4a193926a618b18ad21436d270cb35d07)
(br 153
(k 8 28 0x29e6587327e244bc8772d64bc9a94d2562e4bb92741c77815e57caba62958ad8b39961964592b08f26c9f97724e28d370b725649cab25e2c632d6f0ab50c9d9e645c39c2c53740c15e22caf92f2327794f12e5dcb39312561dc938ab16e544b312720e156738ef30c2cd090c592b286798c319627c8b8b1a0e2cc529a625632c8c95d2a24c49d92312645c978d312b3cc9a883a4e2cd5310739c488a515611c569192ce45cbf86b2b626ca7ac610720c9599650c698b327e25c4790925e4ed1b0ef0ef2bcdb05b91b4dc8b8db09a1d4276448a539c7789b8c22cc48822ce72c43bcc90ef20e6187391b1b6324ab1092a2152738ef194224d31071924ac41cd32e4a7)
(k 7 22 0x5ec8f36c40cc70c215ea88638ce2a4ab856996342959311224bc8493f16e047a6e6d92f46c5f85c91b39c2bd070919b6778578db17269834d232de1dcbc90708b13b29c5b92f12648ca7a3620eab84988f26e46d5b02b54f4dca693911e50c9893b2ba6587395616d574f314f0699de9da562d62dd2713945c4649b9530959cea79432de0d32bd3113e45c408ae9963cc9395b1568184996613f41c9d9231922b4798ef30cb1)))))))
(br 154
(br 129
(br 143
(k 8 22 0x1072aa5f4b189333632c1ccaf0af5cd5330e2cc4f833d5924e2a6cd9630c32b441ccb0cb2bc2b4c91272ae2a4f32ac2ba558ce15a23c244ab15e2fa338bb0cf49c838c92fc4cc2048b1926b84985f9e64f9630ce2bc5488d15a678b306a1923f90b0612d44ccbb0cf16acc81ca9e2662d46b922286564449625c82ac4483195a30ccf0a88b558c5197e28e898ab88923c55ccb2e641d1b0b52e64f45f8518cb30a4f4799121e627c598af156499573069b8568a91992d4bc87107d2245e4b915d19c64849a7a6385698506798e32d553220a333cbf14a18eb49592e65bc32c5c95618b4c48f0c749c196b19472d231cc309f1222e4bb19117d554c917325e22cd38cf316a784f8c919e6b8a38754dca7)
(br 131
(k 7 23 0x2864cca98b926e2045896b18657423c23c584bb15aaa84d95e19e69840afe17933cb90bcac25bd430cf1cc33c57aa62a2648a18bb31d4f05d8b9162a78cf26630e638ab2fa7042e49eb1656c51cc96a48d99e2c44a98713632c638af2d62345293d2a22b62d44589b53c2ec5a93e2ac23caaa661621222ecc289b15e2fd5530c4ccc90db08f30c7d44c2eca391b0bb4cd9b06dafe9385486795e27c528d318e1f4d7)
(br 137
(k 6 22 0x14d0bb49c9d89115524e57d5f2b54116a28c4f8af18e236d28b9262a38aa8a61029e84c5872362cc938af30c53ca0a962de5585788f4cccf19626633ca09ae12227c5989b14a2acd315b1865f937)
(k 8 31 0x4ecd71692825ac9d97f2e65545788f51ca995f29613b39d8b1614cc61834e63c5cac65ecb596f266a188b2a2172c58c315554c698bf95e282a58afa7628ec485ca16a78538d714f2166797e2fe9186b84799e11eb4867969204918db0d739c5bcbf28210e224ab99911a28c478b931d270a718e33cab0b918331c51c6da5e4ec7989393b25e678ab14712f33d431962aa12234d2f1e65f8bc867a9ec0829d4314d2aa28e9da9e2d423c8b39c2045c951152306a795527652cd74c43cc2ae679ce31d1b0dd9ce14739d4f0872d46653d24e2b4598cb0544c72ae50c5a92f36c648b916210e7382445c9ae28e988c719258cac9434ec10ea3a3627639d8b16634c658ab29c359ae564c995738250cbd99b29646caa9791162d4c592316639cca835c6394e1ae9da7a28ea08d30a215a978ab1e6498a3aa613b35c5989d98e2c6b782d0fe1622d48719634c289531e657d5b1232fd37))))
(br 131
(k 8 25 0x52c53d332be54c2ec4f8db1166b899a8e4fc8d8a384b8ab14a254d317628e63d1b13322c4f52314d10e46cef0b723c53d5717e1766b8c70d74a4af1292ae33c2ecd72964fc6d90b49c27c648c727a2164cc9b9471a6564a598527a50d572461168991b1a41f48f08227c5295e2ac308711b616c6386911b2045550b0811625697912a156204cf12250cc304798631c979792be27c5b8ab0af33c8d9471b62aa8594329c15531c09e459ae5f49fa162fa9986795e57c8da3e08953c5344f93710e56ca38631562bcb127a13327c2c448956898aca7226e4e4a718e18e5d8918bb4a41569988b18e266949ae27e4cd1f2366585880b115661916aa89f1925bca385595e2e46b951296272658a7a525f5333322a66d861a861b6338579330fe28c9ca4646ce7)
(br 133
(br 141
(k 6 23 0x19e6796e2a636ac614ed989718e15cb58a887988355429c2c4b54c458cb3af22c6368ab8972d620c63916be8aab2228655cc889718e614b58f36043165698532ebba3e5849194b11f5cca393b1a64cca08db)
(k 8 24 0x29e4ec266b9aba62cb09693324eca98a7282ab8cb09729632d4717731cd70488b935c5387325248c35d3b34c2e632d4f4c41524f9561ae33d6f0998c316e1ae499412a63cca7a8e8989e9311e634cbb95929e19e9da7e19613135c539531629d8ab25255d8103e9ae32c9f97e2662ae22c5a87d13630cb78ee5e45f93f26229c6d8cf49c3cd2f06396a16a24e5588b1762a63698b0c732cb593b2b42c6a9b2e2c654c33cc731649c5193f1dc29d3d18b0a731ca9ad218e5f829cb70e214e1a8a3112154b92de2ae1226b8fa13f17641a9e16a196538d7276574a88ad29e94831ca716625c5d9792de54ca78978ae244204489562ba3e8b91273242e89793e16349cb709762d730b10bf32ccd8b712e2ec6394f2e651c6498613d4fc949731532ae4f4a38b927e9396f0b558c55c4c4c31b416a9f9635544a4a99272e62e49e86d6dc22cbb13d17e5bc5c92924e5cd8b0a309f49c7d3cd1f))
(br 148
(k 2 1 0x51d63)
(br 137
(k 8 25 0x51c4a91b0b53cc2d53727e23cb995e1843e88b0d211e938c32a211e51c9316b0fc6d84996a1d4a09230b130c4a8adaa25787312211e4085113315f2dd1b1513cc679de19e5f8528af31c22c60c5d8914cc7996715657c6792726e6b8a381dc9533c348a3b2e19e798779722c44c53f13f56c34d871732964987791b13e23634aee15b51ca79b61732de4f5330fa1ecb497b30e57c699ae1b6a98619561629b86798731d3b13328e4dc254bb32c4ec2fa5596f2364889da6e66422d5304f922b582ec51d1b2de59ca98a51662b49b8ab24e5a89f0fa27a6b9e62dc33c4993f0c22c4998ab0892dc9e8498cf35d830911e64cc558b71ae3b84dc5c9e622c2b84891e2346489f16e0fe5597e0b53cc2fd3f13e4cc22d271566182ccb50bb30c5f8b727a27c5588b31c35c9987d17e5ac5a8c31620e45d99653d1f)
(br 105
(k 2 2 0x4bc6d8f3)
(br 163
(k 5 21 0xf313659c519cebc8af07a55c659812ee254a097f2b623ca18b1a9a5546d961)
(br 152
(k 7 19 0x1510aa88fac661c47ae659c24428cb11763b8ae99633ca19ce2a247c978af3bcad858d5116a56c9b06ccadb2e3b96119e618498cf244619872462d4d48a519619c6447109166c58d7f0ab14e5d8a939cbf1730c317e126b98b93068f9e60a936cad)
(k 8 33 0x6793b02ec4cca3106122498bc84f2ac22428d5f29ce71662bc5bcb73062b4224b988755c1f4578ad16e24c5398631c1222545787d14619e49aaa21cc185a9e6224ef0cf1873cd5b02ecbf04f17e449ce59cc18af16e55c63aa64ed630af99b3826d4c788b1662b49d95714e30d6350c5745549118629c5599618139d4d0738cb18e28c4196a1ce4a8b71861c457aaa60c9dac65fcad8ad10233259c618913ccab8c93926d414ab18266abac659c5a9e631cbb8cf196089091295632ce16a294a739c58d7312aa8b0a091544ae8c715629d9147c33d41136266b08b79b62a29f83cd510cf0cf3bc14624ce72d633cc193b2ae2bc59a3e12a6583b8cf36c5b86911f61c2d55b0c09b6568ae8b53cd6315750537)))))))))
(br 170
(br 58
(br 100
(br 68
(k 8 26 0x504a191b12f1594dccf25644c44d3d1032ae85828c654c729c1d885a2e20d1f11b20e4bc56a66042926458a70a728c5696d29a42c0106d90711f39ca708b2bcbb11b20629e8390b57422c31ca30312b42d17e3395e4cc5d93d1e6ca8ce85784594e188390ad18d4108b54c0ce6391a11a1482d19d25c17629c6726c0c43389b15c29c56d1b2b218e8982928c2e8220a765561031ca31762b48b14441c0cf2bc9344c79889a1647c31cbb0ad0b42b88d1361746f0458e62ba288690ba14e6d84f0c61343b85907218e2a86d11a18e5185685a14e1643b0ae2980e4a72442b4538459e635c0c4db0a61bc8f035c8b2b48104114e2447d0154a30ce23c4884186229c08b2a09414c1888f0a40525791f56c6848b8f367404a2997622e97814818b2a1746f0911f4b1)
(br 44
(k 7 20 0x8b97645a2e479630e64249e8ad37254454d130ad5c42b59111f1b639cc721629a36a48cb98998a6644c690b7649786946c5c4e0a0612e4088d87b1e622c9593716614c5f8a70db2b446c8987715e234ac9460af23d3d0af31c858daa06d4823cb117e1745bc14d1b17e4fc4918e1848495111729a25c8db221f440aae0ad33c85)
(k 8 29 0x3f9ce63cbb93d18e1cec38ab2e214e678a6ae616c3b9132ae162a38ad2b235c8190b1952b2408692122c61165791f0532cc9789eb422b423c978a71dc09253cb12b61848f92f2a26848d16f5b49c86b83b4ac2c54311f5644cca195115e1fce096d2b221d0313d5041b62aca71a41c841cb110242c3f9031442bc4d9031f4291220a72c64dc4d84924447cab07d166a988fa7a1ce288c596f0fa20d570a331c578690492b426c67902206858604ce95728e42cb891ab08639611dc4105f92247c6b833956156584b30a21dc418af15a0731046187f0d625c458af0f62ec3b8511223480c48f87714606c438ef11630c4b818966d48110a2154308831ce2ec8108d1f40fa3098e23ca892615e2b65d8930fa544858cf23e0e424c7394f08f95628c1109344c19d8113648820a120a313631c412c22bc510eec889990306239c8f9c13220e4248bb0c224485)))
(br 88
(k 8 28 0x11e20c336979470fa4f49594f2de1768ba3e2366188f94e11b3bc799b626e3988f8cf25e5585dab23165c47792f2b24dd0711358491825c8fa364bc8b93d31e41cac87791f51c44cac87d58436c7304958c5586f08933c36d372bc4ac9b9830fa56c4389122622c40947166ab877a3e5cc91a3650c61839ac22ec5589ba2e1e6ac8b622e41c5589b10751c4b86f11b5cc3d92309b36c488b354c4cc20e4ac97897ad62bda12e257c4d8a70315349b93f46c4ac98aa22624ac3389b36cbb85591b19e584ae8f3266a188d9371e62ec3e92b2a61074ccae8f32624ace295358d230cf2663cd17040ac69e85d96115336c9593753c5bd4739c1f446c83891a6e5794725e20ea9943107564d304fd592de51cb590713e8f96124636d0b)
(br 64
(br 90
(k 7 31 0x5187990747c9b8ef11e6a4b993f2823bca3b3a584919032621ac4f9ce31c3b92b0bb36c6983bca312e418c09a12ac14c6984789e50495b722443e88f8c742c23c838db2163cc448e710640d570ac99e27c2f8c71ce19e558858fa53c48862103246149a12b23cc850db23e5645cda125659847d5136a1ded09592b423c5691329e25c3e89f18631c104b31a636c54440da14c49588f87d2565ccac8db2c27788fa160ba31c478ad20c93)
(k 8 26 0x2ad0320e16cc88930b30ef0ce0e68d9760ce8f838aa624430c970bb20e1fc1791e4a82087d17415619c9539c2ec39c46cbb2064a9230fe12a8585d909216b0830c9512e12a6b9260c4a31031a619c8b86f2549f21620c8f9532361c46b8470fa134188209661642e8ee2ae12681a6e13e448c711320627cb093727e46c4cc8f92f26e54c3787f13e838ae98e3bc1e65da820ab24c2883127e6786d8c720e2268b8cf42c186818bb0ab47c190671262aea09234242ac1249f18e24c378a31dc0524cd1f564ad0a31265848d8c30ab1fc818590ab41c52c54cb33024dc839610b247c8485d08e1bcca8291166785198e10324c9b12e12e3b831c6e5572b4d086789e2128f8dc8b22ec9f11f19e564a199112645c2c87112e4785d9ce18485))
(br 72
(k 8 21 0x58d4d4c4a79370fe1b6558a313e56c69828cb695b1568d90326e838b30839765f93d0bf35c46c2ec8b82d13635c98959186999de1de2ed130ab95640d0b012697a3651c4f94f39c598a6a0622e89855a1628e838ef2b28f8618890d707739cbb16a26c598d32161666d90754c1364989890312a30c24c97a3e2cc9986f09353c8990705a2864da3623e4bc4b8a710a35c8b91320e26c3d9562f2224c593f1a6ac94711b20654cdb0a316615ca79311ae4fcc79131a636cac88daae9b99e0d341c4d8b324629c4f98b27a4dc53d1b16d39c778a387d27a574a892327e9885d9ae10717c4d87717e30d1310315646c899371663bc3e8e736c8f)
(k 8 27 0x20644c504839130de1dccf2d407218ce720e51ca70e28d85d0a748c29c8d11b42c2fc9b04a85f9462351b0de1dcab89714e5d84988d0ce1ec24c8b24657826e578e669867ab216a12a1090e26e20e8d9471e628e4692315c1ccd70a30e72bc8193d2161334ac9b94e5642bc7393635cdb051a362260e624c1d8db28e41d5333c5386d8cf4dcb095a23634c8f8850db10e5645695e248698af27c41c28c11cdb29c8b88396a1b63e90b08347c10446cdb36a2fc849230db44c5186da16498518db35c2ec8f9ce174c702350310344c31d5924619eab85fae613e698849ce2bc564d094d2ee56cb68f31164245d91320e6d8d70c48f)))))
(br 90
(br 46
(br 188
(k 7 16 0x54d4f2c69795b28e5648488fa2613679853d1f20e8585c92f1b6136a99592062ae85881abe14733d131e69985c8854dc46d411228d95317256c3d8b310e1b68591309118c32d7106d9226788d8a98e62cc3b88f04a458479e6424a9)
(br 52
(k 1 0 0x141)
(br 38
(k 6 21 0xa98b91ce29e8f8a7030972b199126240c24ca9262a594327e53ca099908f922a897128e2e4799133228d846d0742c1dccf1515845f5370c331c84959)
(k 8 23 0x2e433d1f18626e778db13616e2c57307332c848a9a0e19e168a9841c732444dd4730e7383cd5110b2c4679071ce1d842c731512e4678589ce2a6839095bc54d6115108b1365843b89330c918d31963cc8491e0b918c5445c94739cab80c4b11722c8b309133c25c778b710e2cc679b6162214770b119e8585348592251c8494f1515b4c88b747c54a360e713e5c98e1489f0f314c678838fe2b20e88311f1de9890b13745c6cc3d0c391e45c858499661f4438999e62c2418c0922308d090a236e48a88b112b26e31d8156c146479532362c9910e719e5c839c499621ce3f97d25629a23c7989732cad867972184c8941342088738820b942c6842cd3146cb49412b253c209074bc81054cb122e4bc1650711b39c358fa6846d85110e27c4993718e1046795e09b4c503))))
(br 166
(k 8 28 0x2b60b6a1654c24533272588bb28627c81a0e2fca092f0839332c4498f314e2c6738bf20642d2b09710246cab99e11b2c47991e10725e256738cf2723328594702a962409412b2448721e61610b2658e7126589032823089798e35239c678912b2558499720e72268d88f2d220eb79092b24e4558c7372e4873a622367785189311644cdc8621ccb48a91064cc9c8910af60498842c0c5992248daa6588410d20d25c8950b92141464fc578950e64cc8910a0d25c9911de4e4b487211eda849a0625e638379561624fca991b1851f)
(br 190
(br 26
(k 7 23 0xee1628982922e42498867a82bc92f0524c4a3898b2e6851b1131622dc79917184164b9216104b08851362b25692b20e1732c46586926e2c6428410932b4798b925641c5ba3e1b920e2444cd0b16251d7908226e988b911e424a9030952638af89510a18c798cf17242c674288b71e618c9897e5845690721231d51)
(br 38
(k 7 26 0x1a4858e70aa18479903052084a98310224ac209910b244ca8844c7321654c6789bab239c8b80e57922655828882488acac2126638588ae17e1bc4996120e2b45491e0ce8488586788b879aa68f84b1ccac9092c21dc39c8598e34c58cdb09305136c738b111c11c8982399e3d8798b12562b8678b125e564798612a631c590b123c890ad0893cc544e70cf4242449f1565c828858a3e2bc818cb15a2e531)
(k 8 33 0x4599e189063cc4b89f25610c2b9020932e58104a0a43587f16229c5d81964c4c89022a8b2424544390a25640280d33a5e436c36c6315f39c0aa4199e1ce438a3a2e23c28e678b210e2dcbb0a312a2c41bcaf13732c154e709545cf306956428ca388f8d2848254cf0343cc998831764acb082aa0e33c19cdb09334c45c572b242433cb90b942c4dcc7604890950951dc5c84aa566148b9090d226c5f9072725e5b91790c233c45c7986305133c2086f0538e6348399260d26d84b88b926638898c20d25c88f22407224c89684988812145e4a901c8cf0c236c5880a0349103cc9312e084548579b615925c590591766388f9020e61288f22433cb914e1b648842c69254204ef10a40cad)))
(k 8 27 0x1cc398b26d8ab0c21bc1ac3923e23c5448116e48c1355910745c4dd031a90a423d610820725c81eb422a211e588aa162548af026867952bc8d210284858953172504a89232f242d130cb0839ce588b9102424898338359468f85895e11f46cb082dd1f54ca0923172958c7054cf347c818c72a236ca092317242c8312b20e44cab87f03d5845c8c71221021bc8f20626cbb0bb1063cc4ad0b20634c918679b61ec692242a62691f11b2c4478b904248c378b7052584208550c231c35))))
(br 42
(br 103
(k 8 22 0x23455c8d8ce2ae4f8830c215e22645c892a2226a088b27e424a18ef0c26484492620e1845592a1a65c844d8112a2047790735c46d2f1573cc2cc4f4851722b50b1162ac5c8952865ac2251725e858af11e24c9b8ef1134cc4c51b0b1a662e44fd0b3cc11685a9e23683825cb12721846386910a254c347c1ae2162968b93e5c84592a2ae6484597e1845191b25e226a084994131c4cd070812c2504838c92ac12a9e8de1a6618ad40c46c5c8c90af3cc23cc328215e1c4950c9424e7)
(br 133
(k 7 18 0x8b95634c3886997215625e558f355cb913634c2249535c24d5311f2fc47d1b0af992638ab8ab41c6189784f89334c2d8a315a26c55c4996125e5b9622ae6d81124fa0e45c20d1b0e627e56899a5650c2b5310b11c4224c70448c7204970a32fc224d732c2c64ccb92a62fc27cc723617e518ab196156698db18625503)
(br 143
(br 131
(k 4 11 0x12b2dc5599627ca18c911e236638d708140c2b4c3)
(k 8 25 0x5995314646c8b9624e49893f2a21bc4fcc31060519128da6610445d3d0952b4f317e0890892bc618b315a55c55a2e46ccb0ab1313cc77a5613e27a799132ae3bca3aba31ca782e51735c20c518c711e25456a0616e32d090b71de14d45ca3b3222e9b85795633297879ab253c46d092062fc40c4498e54c46cc19ce30c45c8d99606911256d4d35c162ca8419126843b8bf1862b43886d12a272c0ada0b595e8b8831632269991b1662ac73844a126d4664ae86391620c44d0963477826a06172378c32a222654cb6962be88d81f48926e5ccf316631c224d729e172818832a230c438ba0b1172738891e65bca78d72064bd2b24c1333cc9328e0ab2c46594613346cb795325e2cd2b12a20ca78890f32fc224c708925655c979ae2662245fa063088982354b40c35d570ad3bc31cc30c911230a58ab6162278589561e635ca39961ae4cc568c9186848799ce4ac7f))
(k 8 24 0x35c8bae655d132822d68d95926e63ca98ab11b39c204cb08130c30cd30e736c918ca88bac6798be931186205031132d60fa215172a634c558e718632c6d8caa060fc564f30a797245d1b0a21b4150779722ac8b861117204519131665e4424890f332c3ccd31b646834c6b9721ce799030891e6578db196144388b31862e92f05b84985c95ea38b344c288871961963bc64a3623624cdb1813ccbc865aa657441c99a6e2ac0ab46c4c4a99e69996d2ba1fce715b2ae63c738b31962ac2dd3714f28e5c50732aa88ab8b09333bc659531954dc53ce74f44cc9f95b0ce21c3b89711e50c6d8af1de34d590ab94746c698e74bc54c15344cb91969e8ab0cb4dcb192f2361a615e79a660cb27d0707d4e44cca19071124dcc9133196738ad45c28e8b9232724cc3992b0e746c27e9587115b51c64a0e1ce3bcad95128e574bc85d1b43bcad30cb1))))
(br 88
(k 0 0 0x0)
(br 22
(k 0 0 0x0)
(br 74
(br 71
(k 7 17 0x33c5b8711561464983f8912cc368350b31245f851ccf15656433c244b30972dc4f8d32048488d0e402a67af21062361c9520cf2a40e4ab1a4578ad46c8f90329e1a451d7930ca09132a647cacb2a18654d3d0e2236a686722e1a6848799962bc4597615928e33c9b93d20e4896115a234a7)
(br 70
(k 8 26 0xa6799090a320435873a3e0a4859070d24492b08d912798b30cf2ac2dc812e25a44c5a91844259111b1022c8a9b720bf2362ec5394f184848d482a0642ecab0cb42c2fa3087206720531081112249910b20d58d0611443521a92ac9882a4085914e2253d06f1091ce3cc358112b2449310a26845588b66426655867aa61ce8483991246c4248106a1263e88593d4c465444a9e565610e70ab1ce308b099e29c7785907227c29cbb332bc85591f25e2bc5f90315f1567381165051b1565d99e2569b89f54439c46c2b9092ec459171de4dc47cbf0961f41a84907d19e558591362cc71)
(br 168
(k 6 16 0x102505912f2256679221ca3635cb891305105146c851232ac988a08a090a409b9087102196bc9231122dc598a70e630afa26646d470be82a53c848890da1f56109116b2ac149611161bc069b906a20471)
(br 166
(k 7 24 0x65ae633c448d3136409570b340c20c2114106146c5988b3cc144af0b71f45f8a7081124604a09ce042966408e6073a3628279912144858970c20ce164a193d10235c9c8bb33c248d21e645c4586f17e03b10a8d84b1ae15c2495e1f4308e20691666792209b33c4f4b71de39c3488392e094578a730c4cca38cf2a441c6793e1ce2a4678bb0e22de5848386791f13e4e5132620a447d090b742c53a7a564ab)
(k 8 18 0x1528d85e4a92ac619d10a9124d08730b22ec8f837a7a14e2dc5787f17627cc88f348cac85b8564b190a489d92122bcce93d0526442c87212647d1304a24cb1a361cc33ce70f621c4f80d0920d720633c2ad0b2621fc448c20d2108a70e65484488d93133c398ef08939cac92313e488348659a615c548850bc8428cb1cc910821dc8388913715c2ad8710c1ec4284bd1f1de378890932ec9185d96e3cc245472628d8448851962365b89f1862acaf0e57d0c3b3a2243d8691161bc10851126126144251526e47108594122e654678be96e16483855903226764849990cf584699234f40671534fd3d25e565951a64248d90b714150c09692b225c4f82a262d099913d34c1e8712c25d87d15a22481)))))
(br 83
(k 7 25 0x13d1048b9072ac3e855af21a42c84d1124882ad032be51c918ef20e53c2caa24244582ec8d1862aca38468ef0d29588317d11a20c2487b164072618ab1de33c5988b07630a360415f42106111230d4d0a08e71b6186679471068d93f1ae564459091742446d84899e39c4981c9563bc6b88b212478b715e5846388b9331034bc33d4729a544958b727e22c45d0913325e51c9e93142c0d27390b46c4f52311b22e22e5d9de1066397219636cad)
(br 188
(k 8 24 0x1de4996b1a4314f41a50b28e1dca88b325e564093234af0fa11a2ecab2161c8b712e28c4d83681c8b910c8b84f89214410c4d06f19c1ce5ca7e1562348ba362fa564a784909a42c4991b30c2ac690fa488478349722ec5b8be89f30c41c7d15e4247f04d9ce13d2bc9793723e35c3e92653c5b87f0940621c88328626c4889f22433c0ae798872062ad1f2821a46190920e3bc5c95a0b709316e33c77b2a1c90711251c4d8448a2234a78c216614614630818936244b917330c46d410911e69b8488e629e6385d93e14657824c4886b0fe584858971365c91a15e348010cf1768382ec731445d)
(br 103
(k 8 31 0xb755c40c534d71b631cab1723cc9310619c6d88f13e244288c90b259a7a0b308f2ac6190913e9e87226e40ca301d61455ca7ac25f432448a0e15655c47d7b14740cc889f17d2cd513021922a25c94f39c17217249a7a144af0b922e51c9789f2664c49c9596844244246722647c819331161bc8b8612b2144770798e225c3b87318e0a4234ab0421642894113e5343084a17239c4893613628c5783914f2e4ac9a11474245d17d1760e4108710a22164f81cc85ac635d5d03123c2dca31221263089ba1244824c890db23c5c8812b42ac2ac58d332368f86baae5044bca09612864c444a060ba27c5695e1364584c4ad2c226ca188b15e6194f2124f44d)
(br 93
(k 8 24 0x6b8622562045789211e408da24c8d0120145449105300a1c82c92f5f41727384791a45cab8b311724c6584da9e3081fca315e26c4f84911a1921853d0d40e84f4b90940314ccb920e19c8d9091162682344ace72e44b8b305f24c418469362dc4113d015544511170ef2348486119223c0e94d5041172ac7992f2365c8c712e17c2c8392fa2dc6589f122348544a392326222d7d1021849e8298610f322c8d0ab244ac82928253c234db212144710db122164988f30ce2e45780902a2dc379090d25684bc8f90718e1844899218c4b8499460d2568490c92e424c7b0c727c8491220e39c39ca30ce36c28c6f0612dc2e4af11627c204a088b1262444b89f15e1a48b85917246877a122e8479531e62dc579171ce31cc3)
(k 8 28 0x112798db20641d7d0ee4f4145992c25784994625c3089b0921643f8b31566488489320e36c558478da5844d9021c447c4c4f32b235c5994f11709e881266499ae48ca7a260af35c5995940c0fa5b8899e61e6739de206638779365c8c30ab1ce2265989f1de45c2ac30a362064ac6711241c91025c999265c9630ce4fc58c9120646c4d89f18e18e4686394641c1ae4891718e4244499636c61a160d202542cc90d719630c989090e21a4818a31de2e48f9260d40a8911025685c84584fd170e623e459260a410c7f07f50424d1b2042046f0120b345c5c87222e578578ad13e4484089120e1c4638af0579261dc3090712226c859122ac510b91128485849f18e2bc7390730c25c4f81fcb326c5788b2122e82bc2e8290c21262b4c922459b8a4f44d)))))))))))
(br 90
(br 194
(br 156
(k 5 11 0x2de19ca7889a6e1a46d84ecdb31c4dcd31524ac838ab)
(br 166
(k 8 25 0x4cc8592f0424096f2e2564a39570524ec29c592322bc63824cef2ce41c3b8e72e41ce5c85110725639c778b706547c109190e4ac9092c2428644811de4a82507397607615c81a3e2fc6586f0a329c6384ba161263d82d1020312ec204671e60b4419611991226c4d49611a4cf0a31ceb383bc85877a5644cd498936a8d9612dc3bc959b612f204a79190b239c309031220b44391e4488c9031ce47d27089907102b08408ae4bc8f9732fa5646a5192e21642ac912c454811e2acb18fa3bcb991f122156d483e93b1226988f9125884495e4242c59916109463991166c08899191562c24085919e42db9)
(br 174
(k 8 27 0x5d9121172245ccbb12256451d03067a8e6451f2162c617689a461120d242c6d8b32e68d90324e9788989ba065c844c8f88f224428e720458d071431ce1124cd1f2c2117244b592f2469b95706749c615f409a44a762f2544244538b21a42a96104a31d3b0de1fc5b8bf15e1765389d8ee342999950bb2441024ecac8af0c46385a26ed488da2e2c69389b90e58429c8f224244a90519de41c5496924e28e8f9065282f244c915f4528c72160ca408550fa0945f4a92c22b49f047d1b4bcb59472c245c919890ad107545371955b4938be951564dc8c0b8abf8be89b91b5e42ec2451f15e899172161f412869152798558af2c61cc5bd1909119639c3386594745c144f315e9b81684d1062bc1d0815841287d2c408f6a4798412042c5a132246426826c611e62a4559722a23285c8d20f351c548512864bc52859162bc8428252b445)
(k 8 29 0x13b224b08910a22ac8b96b2be5643e8b90c44ec858ba49c0c53738a624ea9c914716146c2bd1725e4249593346c658c33063ccb599928e1129b92b3526448ba3e17283847c9122e93832c488ab10634c6d8b920645d6318457c8f917286898225511726456d08925e859b95f4147564890820444094f1476d49d83d1c9164b78bea3e42c3087d0a3a6e488d20891e625e3cd1b08942c2ae5ca0e6a441caf20644cb69615f42a21692253c1a45d15921626813347d6322653d5126e3093b33c019626af28f869072ac8db1ce48c779072dabe9092364ac9d844b6a53ca90ef08d96d266764898ab3824ecacaa28f92309141c348a924e6a48c9796841075856d2b2052ce8898812248c87321645c5f4ab04d90b564a889a754c09b92c441c244a18b1236464a79472761f44aaa2b882c69790b5f48196b21244c529b930249c5487d29e1a48b858a7656569))))
(br 202
(br 184
(k 7 19 0x94834a565488490a45c8585c9222f2544a7a82286d08858ea56432c3ea321193bc839611e61de95839d2919657c8ca8640c8b85f5512c26796f2665896908caa241d192be2cc8b881a86644ab9a12769989d8d20c25496d2fa276b090b2824a55d)
(br 190
(k 8 24 0x544bb33a2a2979690a1a9a4bcef2b21335445459717e2064cd5914d644b48a9aba8f8aea4615d58ca6a4e1722064893e226a08ac94d162675a908132220cd49690c21064485fab23bd3f09f2660cf14a24c54b22a18a189f39c918b39a64bca58db2f25a4ae9414a40bb6a53309f24ea191319e40cbcac216323641ca9867252bc85cac25a4ae848aa22c5370bb47c778e722439cb914e2a441d3315630c252b39a624c102b696220e2ad9d08136ca08910b691f39c2a62da8f9ce3bd0731634c164db0b12443bca98db26eb58ccabe1b6ce90914d4bc62d4146c504c59692662e4a1a16112938998932de8988f96640d2b08908b9122fc95913674558953521a90e5411022565c8b196d6d4b48224d499928218a9a5742144481c89ac884ac5b48947ca595d15226c5f9374a411b2fc819272668f8451375cc9496913626e779135e454440d33584f3)
(br 182
(br 52
(k 7 22 0x29a6791326e216a095d25658458c14c41c41c3d1e6a194f21659ccc9413529593b26e2164f85c8b25e5292e649ce893f2c6704d88610e76a4a59695348c9b5342054ae8ac94a1024f8912f28f831c8f87317e39c3f883294578c319e1124b85713e2ac75)
(br 206
(k 8 22 0xc20f45c9024ac9d93723648c8c81c8fa2c4799c15441f5410590d41f5611724ec8993f2fe2c2798b12b2a89732326a4205370955045388a13e282c88a20bb12a2e5510fa624bb98316e45c918b0902575b50b12a42e448af22e62446394142c448b087d041ccf544638e72044ec9f83928224c9195123c28c8389b9e634c918a0a0623241c818c71366d91216233ca71612ba1bc518931512c2ac92f2465042893e08f5840889b2823082ed511ec23e089232a6564479222c220e0b14dd1b10244c8faa245c919896d463d7914142c75)
(k 8 28 0x4a4b123e2261a14ec52d512b22fca7a3e11f46d370bb16236d2911f45c47d0b13f25e24673a0e17627644c8f9622a279858a164f84489793b2c4a0a3208b47c9ba061883a8bb33c3cc9503a90b09f1e68f85114a1e62b81e97620429cb910b1ec2041d119163164350c49105b8739831f4ab23e2dcb111f4641ac5587b15c544b094317e308c8922294b78a5aa657c91889a7617315c77a5e40c224bb12950459c94a6e2ce858499721960cb2c4e708daa27789da2640c8105924e2e4b30c4b4a5612a33ca9)))
(k 8 24 0x61d6312f276448ab10754cd494b6d446d4115e5653326e19e3224893e2a45c89b899a3232c738b7a262669d9620ef2262869dac623673aa25cc8392f58c4f8af29e31c5f8cf24e20e619371192cc58c9d99622ed491311b40d1f1612a21a44cc6750322633c5f8691d4f314f11b4acb79091612e653c6391715133d1313324454461d3316350c37a0e15150c5916e2264789791315150ca7ace12b2e6505336a4ac85fc67897976a8973464256545b51de598232a891b58c818f31221511e6c896957434861352664c0959044b22e48b147d4d0a893b266b1831d3b2665bc3d9571a62c4d494130644d7368429a449510c8a3e534a0ac627cb48b10ae3cc958899565645c99942c29e26650d633422dc5297f41c9794b2465047993b26e94979))))
(br 218
(br 190
(k 8 28 0xef44cb894d24649c2bd071674ac59865a862668b845cef3cc11258c892465441a9b931e4ac539964250730249c8b85916650c498b91e69488393324e4bc8b8ef2565d8899172362e48399e12298895836c811862e4638cb2663bd431221649b86b094a8651c9b89b92212630eb6a568d88d91e14341d2310717633c999531334ac2c8912de2c44588f6044dc59cbb424156488b117e2545c9471029888b9793cc939ce1674fc1ad07252604679272624bd0b02457119e6a4559374c49196d2be5a4839130695848b94d2164ad03022648af2172b690710257c94aa21a4c88b9a6649c549a90b189797e41c9390b152bc9291376a440aba33a5e42886942410241c738954a444d3328e2a54d1a912f5e4b105f877a568d9130a242c544b912a25618473909204bca624e51f)
(br 166
(k 8 23 0x10741cbb24e4245396f28644c7793b18b42c67903129322664b49033728f93107512240c5ca322567389d9730b747c739075443bc32c8ba3241c5457316d206af8838479ce49cae94b4a4204589291725445494b3826c4dc8a89076451f0811630ae588af0bb2245b4ccaa24e479adec785b8a982ad7346c4f8a89022dc548612525bd8f4cc2ec498a716e2bc658ef11331c31c8910739c42485883ade2de98a361ce4ac3b9391e649ca589315e9481d5312c29996909988111b2244d8cb252185432d242c851271de598dc9526d82365bc208ea6e4739332ce23c638b75c4b48951524a45c8897142521d56d1ce5cc1ceb6a86464ae86113f0ea8f9712d24cc6903e891256b893907d316c49a92ce122988a912a2a242973143224224c715f22e4cc858933162244290208520e425615a42246917220e94889aba47d47)
(br 184
(k 7 22 0x1529992317625e7793b179232588ab21613b24453d5f30e2068588313e2dc918ab1529881d4ce85d46c910ba57c9190722e5d90b3522169883a99d33c4c5810912ba4c4ab12a2a56d14f5a441d3908c8ea1044296d58416d39c698cf10a3cc84ac232c9d9910b26052906114e4ec268a90ea33c3e967256174859692c24a46913931c4a4989c528e674b9)
(br 174
(br 82
(k 8 28 0x6b08f85d8620848112629c2a24083142c1790c4b3883224b490b23e4ed470c497917232644559530a630230858ccb42c39cbb244244691941d41905d97911e51cbf9121c81511b21446c2504786b2ce448aa35a2453902112629ce29a91a905a0625d9792ce1ac1c9120944293907420e44a52252224a90553cc0eabc962069244989812c26b41288526e1b946c8b86711e28c1d8f306213c3196911b2a4109611842a8c72724a4350999762c69d8f32365fc979192622a41d53926e51c411793026443cd531b942c448c71870a6738bca064a459)
(br 10
(k 7 28 0x9d85692240c738af0d24e49491f27cb094f22e22c63929082164309432324dc838ef11f2bc5f8458d320e2bc8f12e29c6849105916273848a7224e2049c9812864dc2bd2914b26e488e7276a386789121629c5f8db15e34c8c8ef07746c63937252498589610738fa118d310a0fa3d8390c217940c8f14e11e778ad0822c24983d92213b2059107d2fc39c1496141c165196b45e4691d42b4a9)
(k 8 24 0x1020f35448b99e2c4bc92f1174cc548a89472662c4e70e720e6585895e2a25990b15147c5e485a5249d0330c44cc751cd48bf0a5ac64ec5fb3619cbf8ef1034cc24c6848930e28e589ce19e6985dca388118e61d3b0e7225510cf27631c5f92f1dead89993b22eb9865d3719e24c6391b20e57845c838ef24e31d4713b13b39ccf04f0b218477a662b439cbb29c44d0b0db4a42c433d0b26e40c33c8391e3bc20cbf9263b25692947c2242364485398ea187d1a62bcb386da4630c4f8ab1074a4859b90b247c690b99222c4819172662066786795a19e858bf2521a4f31d422444c752a647c989372d2122b68a916d4a539)))
(k 8 30 0x73ac6838b735e23c5789f18e2ecbf93715a49c79ac24ec53c8b8592763cd394a4ce96f2060a94a44e47509345cce8b733c2be8d9272c64ec8c9131de40c5694b2a6674b78622522942e96f1762864a48b9a92044a869122464c313913945d1f09491284833d5b4c4136465a338250c9197f25e2e4448ad35245da10911e656d7917917224c1d495a628582e9a11561de1ad61c4bca363ce09692a6684d88a9a1225ebb8ea2765688599e27653c61d2f2ee48894afe35a798489725e551)))))
(br 184
(k 6 18 0x1332de4ecb695b3524fcc88488a99628c90921608f2ec5686928e8d89898e2fa5c88d872584685070b14a45b52b)
(br 149
(k 5 26 0x1610cb47c34a9a2a4dc8852b69f8b31974bcb79812d252c9b9b14a44891933a51c9991324e4c44a509)
(br 121
(k 7 22 0x2ad2727662cb795b29648c978671a62bc2c51b19944cc889d91b58433d370ef4cc2c440ad245c16446d610adae63bc8daf223e5788597e2b55d11b2f2266665432fa34da104fc8d8e72d25dcada9a0acd098b25e5e4ae93728e8f89b2c24ed29)
(k 8 24 0x2fa2f29b9173725cc56847d4717659ca193749c97844c46d7951c918ad5840c5093326044cc39c2bd031b634d471de2acb0917564162cea7624ec88d493f28641ce09790826044286915a6445cad21471664ed611095e52905848944c21251c8191358434c7d2ce4bd071662448fa9a15351c998dc9a62bc49ca18a3a6e5bc51caf6744cd1b0b158419c453220912c54d1135a4224a93322f2569811724ed191030b15f48f91927e46c85909392176ae83113b674428b90ae962ac8ad4c45f433634c77aba12751d132d224e8392907abc8ad3b24ece09193225fda12fe9895929a2fcb089491f41cea913232724bc8988818d32464ec98976464b1056c812ed2f0bb254286ae92f21221c67929143276a69124dc68427d292b2584690b125248ca90b11ce44c8390b0ce4bc34cab2de4dcc392217f1d4b095a05f5432ed9b2bace85884ba529f8948bb33a184ad889122574569596a56d)))))))
(br 82
(br 194
(br 88
(k 8 24 0xaf0671c41c49c8e28b86f14e4785d0711845749108f0742dc4f8a734c0714e5371cc6e4ad013e2caba489160712bd71073922ac89eac6073ad29b902045abe3cd3714e20c3782507a1142a85d102a889bac201d5842e861352b6844c79a6e2dab092f0e70e618c41a061a65386f216448bc9a13125a49593928e5ac979592b642c8c9d50ba1c599015e6191e29c699630ad585472da42c5e52f2865440fc56ab22c2b88870e71cc56c895f429e40c598db10e2bc41cd34dc9d9712564e4ad9992165bd81)
(br 192
(k 6 20 0x13b0a72ae9b94b35a50cd089516d39c5653710335d5d2c21de4dcca98e31a8484ccca96157484a9e36a685190c72c6859ad224635691e62f25596f2b65c495939)
(br 188
(k 8 25 0x9b91f2be28c698db09986249983312ae853869a2e24cca9830c61128d88b1864888191b0944ccf301e65992230c424ad5f4c6aa221c1265f48910e1a4611476e429d711510dca8e9ba7a10357c798db0d615d4bc912d65c4a191720e44c439765a424ca914758408b90abe91217626e8f8c329e50cca8d2113332a39773129e9612d227aa88873725c4c708b89ea061cc658d3224b78f31b644c4194f20e5a4b093337221d0b09127a0b1ab2488e613357cc494330646c8496b5ec022acaa20943089eb721226590b2d2584ab)
(br 158
(k 8 24 0x30c8498e9d89129e3cc99857c8598e26e2488b93711e4248101fd0b31c798d32c64cc81891137465b9062ae8545a120e20c478812be3cc112d0b164e448ada15118e3899114e4e46496d26e6242151915255857853b0e53cb394718757ce89c10b24648484246b97728e6a440a2e30e9d85923258c424a3a16c59371a16e469055b2a2da16e8b98e2322294f38a6e44898331242442b320312861942c94e23c388a926626edc8811032ed231390a92bc29d8713971454461332db9631b6154d58af31241cbf92b3522fe9189d8a761c61d6b0bb66448cb76541149d8555b466469042aa2848c8a6614ea3ade042c711b66388b15e34c8196f28e35ce088f6e49b89314e10b6e45788f15664841232b484646110a23c488638b2126388b79526c571)
(br 220
(k 1 0 0x1a1)
(br 84
(k 2 1 0x2fd5d)
(br 198
(k 6 18 0x9d8a88b792f2244911b204d499157483b425a4b894f2566d4cc829cc58db1e6ae8932664248396b2d2664d4a6e5849c9ad)
(k 8 27 0x6483190b6847386853b47c8c99135262497aba3cc43849c8fb4223eac8311de6a4cca2e18e47d4f1474cc342ae91e4ac8926e2ac4bc799472061fcb794f08542c439230894ec47d6d13b17d4bca793328621c6448c8d72acbb097aba424b698ea88be8613aa1a5712d217d11b39c8935a10b35c938e720e1ac429022168496b1476246187f044a465acaf98928e28e42cb588f5f4612e25649bac2032a7648c8911b14f4ed3313b2464cc3bc5fa36308f310e2ac0bf224308c354434922266b888c91f564958544894dcb4843863a76b0831c8929e8592605da3e4dcd71ce21c79a72065544544779125c48c9d51512148b831c89212081a5ed0865a7649cbf99515f6245fd590896a431d9147c24507151312564648e4a2e8caba2a24ed370890c62329d90b20e5c5612d226e9c81c90e2aca7))))))))
(br 210
(br 88
(k 8 29 0xb09530ef0ce459430de2c8db07212465871126ae80c4ef30c97824db94fc4ecb693139c39d0313d6644ecd30ef6042ecbf9471136e4699372368385850726e266899032362cc8f8591614642de1253d0e21cd795ac4ec4cd530cb4f49193f0e62327390725e49c4f52926e22c2256d3025789893b1265b423e36c8f17624c1c49b1027787399634c4384096e308cc9312f2584838a3abe4bc4c50b1474a41749329c11b3bc8caba4c5711130459de4dc81a8e1e6ad8a3a3e41c27d0b07146447cb5ada14e4392f1614a57d08993f3526646993b6e4408712c2465691372a623c9d95d1e642cc08be9de1c498919564684c38d3054d270714f48f0e6bc9293325c45756d0ba0915b48987385915a9e8ea60440838a760590b46993f13641c2e9a911a704cc8810e24655914346d17)
(br 158
(br 188
(k 7 21 0x216488d70b9a16a99470ab2ec9487996d13344c83912226428a3a621c4665271962b45b95f20e2cc448a70cb42c639ae3bc244bb15f3cc31c711862151f0bb23e54c2254715a8484cd133725780c51f39c156af94707354c4496f18e2bd03)
(k 8 26 0x42b422d6949b908b252b08b0b623322d6b096d041324164584c92324c46119c102859a1262188408e20d2488389292bc2bc8907787396b11f41c81b562bc8b11f24c5f96f0d099122cca96f2328b8711226c4bb0b08894a4559372a644c8b8cb1ce714d08584cb42cdca1216142c8496b1964dc7384123241c6b91f2066c4578916240ef2eccd96126e20e9481a8fe4596f0e73124dc6d9272523bc899b90cb42d093620cb424bf0409767149b8692526851709b91247cdc9261764a4af08b192286448c495a25249822c0c4810c25bc61b565d882232104449292a42ec2ed091c420ea99372455d0af8910d66586b9123bc479030c31765593715e69835c931763bcaf93128645ce28afb421568f834c9323c4ecaeade4dd3310b17f3522fd872125aca38cb42c6992b22447d073124cc0c5b915f2ac41d2318740c062559221129b86553739c34c9493718e8b86b96d4646e5311615a4a7))
(br 152
(k 6 16 0x2449f88fb722bc23e30b42584b684886223650c311266e442c4f976458b794e6649f8af1d4184b097960411f245331c45750906151c128a9)
(br 188
(k 8 25 0x15c44a3e26e8389797617326e1896f4cc23e55a1631c8d88d97f42411e938d321231c8d93326eea86b43118415929c5d8891249991b3aa5cd8d0cb1ae5b5290ae9228c98913723e0de819432161cc638a3a3646460c711224288fb2a23e0729990b15a2ec7788b0d708f87e34ca18d7216af88732a3cc890895b4424b98d74a57d13711235699a261534dca3b722be50c5687510e252574311e6b08ae8bb2ee5b5710612264a41e9712da244ac88313e224a9065916b4981)
(k 7 32 0x47c858af21231cbfb227242c86920e6c4acaba0811d52f23246c42c5759b2125fc79912664c48488615c4dc9812d223e948acb5231a50d6115d2c2be8a58ab94b4a52b0c6ab26e429c85ac2214899712129f845d592524ac849614dc31244913192084abe35c899831e621c892060e57d1195c4585690e22a444d0b23e244d091751c42c2a50724e1268991f089ac2b78d6a2e2fab8894a860ea8c959191724574b795368533)))))
(br 158
(br 66
(k 7 27 0xd703a94e44cc70e61b69582116e08e518859362563b8448af10e4a44f83523250cbc89332c2dc831033cc618b303390235c818824587f18629c29c592321cc5846908145c504538860d2bc883a5215c57c490894244a4af06a5d8408c21375444486714e4fc910890b32448f2e2049112638af1ae47c9b88f91e64822e5d902062638399225c4478e216640c798bb16e1dc6d8a7042424309292c21032cc9f882204738c71162bcab)
(br 52
(k 8 30 0x584831045849529e3787e40c8588f30e47c049172664fc7987a5743a8530810fe0c2638830a618c07a6b88ba3e4cc3196e254ae85b22c8904b9763888f88b2ac104c315d2c249822c8b8aa074358bb0de578ae92b28222c418b717e5b44f8af2065488592211242c819a10826344a517282332a79a90af17610463aba2aca706da1641c84819cc745c798638e62669b824c4104120c5f88f2ac2251f3240d64ecbb342362ae93f23e50d1915d1ae4dc590c720e14e4788b95640c548998e24a5710bf26e2ec1a9530ae23c36c9f98e2dcb088b8aa4cc6185b81898e458638b217e388489521761c5090a99612661ac892bd79)
(br 184
(k 5 12 0x9120e45c8f2c22e6948450b3184b11612525384105931c55871)
(br 85
(k 5 18 0x2048597905a0c5b93222c23a8390aa2343f9192ba1ae208838bf1ce2a4638af1c423d6d07529c104c9)
(br 24
(k 8 26 0x26645c5e4a893e14e6394102c8478aa47c168490de4489b92254d870d4a6e958c38c20db1d41d4550b26a4bc8cb0ee26c4190b10b2fc31c611666b88d16b24629c35c3f2763cd610b10e66188b9de0a088f5fc9f11320e47c859ae15ec88610e658d5d04491e1125390b0892c41d4490e66488b91f1863bc27c478ea35c39861122644638b303a4084998e5846d9ae47c7390920e114bc83508b164858570639128b8f30aea1641d29122234918b11921ccbb12b1c415e6b8b31792c46583b0ef58c799431373244087107342c29e1bc778e713e40881ace1021d4578735b4468452f20d4588591921ae488712465d82f22c95e27c598b088ba522d857a6e1ae6587119240c488920f34a4a98d72a241c8590347db3)
(k 7 22 0x9f092588c90b115cc89b514e4ecd888fb122a41fc8115131c2f2588c92765d89b94f2ae4999915f186b0884a5222e0ea2552942c624b093321691840853af2a08a991908147c645170732ecb385d98e6a42a5410bb48c1649b94e58431d0b0b14a55d))))))
(br 182
(k 8 23 0x2a85bc592162ec753622fc499172e2664a19911225048c97915106a13b4a4859992f22f22c5511d42fa2cab210242d610720492441d0478b215cb88d72820e4498531542c42c8c2282644a899211f4a447c5311e5e428647ca74bc648a8ab20ea50caf92725648c308c727681881a2e544c39161bc3096711e1245f96f25e584f30f3226644cc9792a240c5f96135c4ad411131de296838aea3e0ea8b88f892074bb15d16146c8192b2e618e6ba164486211f0c44512a17618e1d51f1564ac244c32e214c228e22a410742c8f95d10b5041b6638ea0ea959120f347c9110b2ac2fa5049130c42c252504a991304231d5d224ac8592325e4cc885ac25d85391717657c799590421bc9d95e5a4464cc8abac2504c90832a469)
(k 8 26 0x25242d07176252998afa8617e698f31332266b8579de40c73853a5e45c266bc92b216185411292362524ad0b20645cb792f322d48b08e749c2a640c6ba662f2949134dc20646c54a665acc088920e3bcb095f10e45c2ad13464464b090725e604ab9733b26a44653714323617329e498bb28649cb3b6a22e8388cb524ec46513049a9e246b7957286b08a910227625e8c9621125bd294cc2a283a16ae8ae9511625e5690a8a6664426645d7d2e650cbfaa653c9388b9de44c5450327e2ba798a8a161566dd3b3120bfac69991b2ae3ccd08b160420569113156cd858d534ac2c5a91914a42a65fb1a8f842cb18bb4ccc747ca986b1de50c3f8951ae464489120d255879aa2bc84dc448355e4558c7382428c9042266b095d3022a4d08bc91f276704a79190e242cb11021d559)))))
(br 88
(k 0 0 0x0)
(br 194
(br 66
(br 83
(k 8 30 0x7388d15633cbc9370911663284d18623c268ab0ca024249a108249cca821256224912d2072a69395f42346916e584638af11611426e41c4f48333c5b82c9ce28e4ac739de1562bc8586723622c7797631cb90bb256848bc8590f624c5b961085a3623c558452f23492a065af2489692a211a1a5072161268488b067aa28d9610421224ad3b0b931c24487174156488b323e156618b71060c439cbe92726e3bd2b02185d0e4939ae2fab482ccdb1ce35d3d0ef1148486180116e0c4339092ec2ed611121a42e4c70b90d733c5591611b0e4449091161144992a30833c48afa2acad)
(br 188
(k 8 20 0x12226e17629e684450f3206a387f16e5ca7a1e64489ea3e236424a390326e4652f05da8e0625b89e9a122e49846c650c25189b1662ac6d8cb126be9222124488b88d1562dc5798d18e1c4228a20891441149321256aba0393424f4af1561444f89515a2448f969212348beac211f0cf26618eb190745c458266559228c89998607246afa0f311a9988a4255904891241c849691762e4b0b5a15117241c392264249386127a2fa46c5129e14f2e46912a5a4b08896542e45595930232c8192f23e144ae91b42c564564b1a6e30cb78c709146c858690c25ac459692125845d)
(br 158
(k 8 29 0xd21510afa2e22e8494f11424d0362c51d99020d132ec1497325661c8495153439d232e428869cb91840d25db6a0f32e5370c91fc3cc49a3e19945ca793719639cb59872c615645c918cb41c22c5692b47c45c5ca124082ad0929e4a88b9221725ac8906794f2e44f85c91762c5685c912858cc81c4a6b16558af2e224cda98633c3496b62c3d85c8b214423471151244408d095a1bc658db13e30c5b85c9662aea18498c21ac58c7f23e1262049b8c915a244ae87f2acaf923216225331691690b49728b92b2bc6e4a5b0e15b664930b5b2ac88a3ac618418ea698628647d511394cc2d2679510c2464af90909347c449334ec11acaa4615e35284b120cf08ba06498a18d763c278b714329e739ab2e4958912a2176308c35c56f)
(br 208
(k 7 22 0x8f91242cc68bb1841851b3221ac3f8af21647c48a0e25e84959574d688d2e21472b22fa55a662b68d8b1a461834cc8b0fa2fa61899a16a8844a7211a9d84ccc946448c978f32d649ca3a560b91223ccc396f25651c639435445d)
(br 70
(k 6 20 0x1921060622cc818db324324f313e99885a5632aa7aa2664248510d20ab184910c95ac3bce721655c4889713e4bc3f89323e2ac208713221bc2ecb91963cd5120412517)
(br 68
(k 7 17 0x1371722c26488b99615e7392b2462be6d88b99e5ac31d0b05b9134ccb592b25e42c8fa3626e799095f4b72ec932b64644256724e26c2e45d8f335c55ccf1c91133249594f22e1246658d1ae8f85b833cef44cc71960cf2bd0308195e4f8579b60a32e4910a342d4d)
(k 8 30 0x4d093041d2f2be48d330a25642c867a6ebe8c329e76551020a66e08aea3e6a40b95f5510fa5ac61a322a20ad15642cd89232be1ac3799119636d3304247c61afa38825e51c9111e35cac8713126546385d116425512f66343252311457957042174268392d609aac8f310e45cea97249ca793b16e5d8174919470de624ca8f323e5643e8c329e1c422aa20ba488fe0bb2a25cad21a42b4a887f216644ab9070ab0db24c5b89f1ce17642cc919e30cc8afa31a1c9a91224084bd2b2865644f877a4617267ae202b455a66206afafa1f4d6885a126255118653c1853b2d65c434959584114499c13225841288b25416e5d96719e3025990b23e0cf1842e68d8839723bc5b86795e20e3f89b0394ac4fa662e685884ade15b3bc8b01853328e35c379024a91909119661aa26644ed6115131c1285ca4ea6939)))))))
(k 8 29 0x14d0c597610211a558e270453855a9a464ca991312372bc840a162dad09230ab5c53d16b244212a69b51a60f4388d7176b08890094b0b1a4cce29a915a6e469312114b88309222049b92346cce89bab254426660d9d226042675612963ccea96d2d25c49c89c8af2f65b4af95b2c652c598bb216754ab9b52e25a5171795acb78c30ce8724e4ab16153447840b420d2489b95f428e0b757cf35cc8922e53c3ea362ac598a9634c88d714723c8399930ea6995286684da92326e5c4b49392b25e581))
(br 71
(k 7 23 0xa70810408ee214ef20e27a5445f913196918698d25d8e7091176798b6ae210a41cdc93d0d238832d7113e3785d90711457855c8f97627cb706f16e29cd708d93f33c5b95217645c3a86d1094ccbc86bafa29c6194f15e2fc8c9260f32046a4bb232604ac97914e1d4b891a2ecb71561cc6587f14624c3b85bac22cc6a57d0cb16e3094f17e1028385b8de27a0cb204bb0e653c7115e4644a4a914e5654d)
(br 158
(k 8 27 0x2d61ce498a218434a52644a883d052154e88590ea054449990558cf2a43a8f313e2ec618b3584730cb0af19647cbc8c31765c42a48d1a41844502a5443d8a315c234558451c43cc2bc8919621c2288d13e30c2a4e70a91c4270690e206f1a4912a21c854c912c229c41d291762066b8f307c2245e48d02a545a10cb15e33c698659ce2cc618f317627c3a8c582a6641cc890ec112659071862ec33cab1e627c599b9042114b70ab122224585533721c4c495148c2ac778e719e2dc2dcd71120ab35c7792317e544388b30ea27c931173cd3705da2e26e538658f31ce918b0a9a2dc9485515e224848921ce0b340ccf23e2da8b8dca6e24e94867a0e1a430c218b328247c3392914d45cbb1a90ef584d09510bb6e41a51f31284889204153244a58e733c1ccbb246226498a8a8253c2ad170ab19c6a50915342c4252918b29c2565b91222c39c6795e081585370ab5c4244308b71261c4b09295e485)
(br 182
(k 8 26 0x949021d44990b23e2465e44a5410738b8946a893b1ae5644a5171e62a28191310342c46d1f1d4504af1412dc2e68f9072b2b4844d512b22bc248e223e1c8811ce5c5512b265cb99c12526a444844a0e2529b88b2261128b82ad0b1c4b4afa0fe282559090c2564679a90e253c5b88a10950c9f8408e71162dc38a5653c539370fa2066b8b79e6102d48bea16564b8ac2ce8a59612a6054799690e21246189493e2042c294956216ac8448ab0e28f89488a0b247caf1a418446d290931ce958831225644495211223623620ea18d4a2e3cc694a42a50920644c8c87123e2442dd0b2b25454d)
(k 8 27 0x858cf17624c578f31662a2c89434cc2248394e24e818a98a747c4acc31535048b841c8107217635c558a316629c938c319e3cc498af1ce948a921629e2048598f1a61bc5994318633c938f31264ec20503085a0e55ac25654d14d2122c22b2be902778408cb29e1cc7996b15e1ae9d98f2ae2665490b246674b89a123e5051318b4cd4d25e4fc22eb1a862cc9d94f22640c41cd3039976558a798642c3bcb099e19e266b194f6a458d7f12b19e53d41091ac64bcd48b32e65bcb393f3025dcda8612522a59d2e225679a3606d2ee49dc908954435d610ce4ac41d294dc33c584890e21411842c89f1765a494b525c5790c320633c35ca891b29a1fc35d371e65cc44a3e2b277846d1f2a64ecb89412468581ca0e53c91089179159224a6832c7790aa8afa0d2679712d22fa388a6ac219e54a32186186176b094635c2246714e1265f8590c2266598498f61c46e49104fb728c8692b22bc75))))))))))))
(br 88
(br 154
(br 108
(br 119
(k 8 25 0x2dc8107624c57849a3660d132b228644c8b13348c0ec06a3ca1a5383dd3349c9e82049b11b4cd2b053ac221a29855c4b8a7434aca662c29882ba4e2d69e96617646ca19592de4bcad93b2462cc9892b27a1fd1f048a265684d98515a48c8f93d2725655311f1234cc53a5215e2c291a6e2361dc8f94d10e5dc9d95924e26c949370751364a44cd2701da663784cc352be4a48b2b28693127a4782cc9783d8ae4fcb78af12654d1333255c2e686a4e4c44cd2313329c958ad26ea784786f14e19c53c2de998ea8693d19921ac285da862f28f83a9294e4ac85da62248999655740de5d9132624ec5789b07f53d0f03aa2621e2b458ccf46c99)
(br 115
(k 8 23 0x2c20ea959290a329c56a1e4ac3a95312222c3f92f0e24d8298e6564a2891a061869e85548308e3dc919590fe4bcad90314622c8f902179146b19852b2584a2829d1b4c44d92927a5582348194e19e2aca992926d370a7206ae88d90f49c0a730c5da1ea785d94f2be4fc678af2563889b0fe24c4393f2866189f0f21364885789317456d7926e106378392ae29c5b82e94686822d1b1364bc9993121e4f49b89ba064788d8418a72562451f2724a505)
(br 123
(k 7 22 0x10d52d332be5343a9052760de8786591e50c44d3712b49c43ca723e21c44d2316e9595f08242c5685328648c4393723e4a4989b30ee8d853a5e0a64f89189313e42c29c6110b21e1848f89f246998a9922256979790e21d4b313325642c2449c92b2b24c48fa1a44cab08d82049b1662a44683944c4892f2ae56494a664c44599e29e1d4958ab0e223c4f9a90452b48287714e47c99)
(k 8 28 0x4cd0b1462b43395344c53c9914530ca1893a3651ccf13e19e439571614f44586788b26630d1f09b29c4788d8cb11b264a38c92a64145d93b22627e545331362dea7814e55d1f27a26cadac644c9994f11e398a3953236618988a751458c8d88b12621c3995719627d6108329e32d0b01e4c313254c5d97525e4fc8f43c27c26689ac253c9794323640a0613121e6793311e4f442cb74a42ac2aca9a3e91853d0b1464a49385711e40c5392312613e22cab2be2cc265134dc186515034ac2362164c99e13226cc314e19e8981ec9b53c5484d9462162e89312221623e3a8b72464f92b11e86826c5da66192458a311e21e618a725c26caf))))
(br 38
(br 130
(br 97
(k 7 16 0x58c6592b10b4c4898a88e741c39d4f0e720e9488f96e4789320641c4189913625c26ccb1221cd0f094a1e44c5d885a56265450cb2524c430a462661ce8f8cf20e938264af12225c4d8932862529d8ab34c43c5ccd995b48cef)
(br 162
(k 7 26 0x1472bc46c94973206252206859514c4ae88b26656c48cef12f0e62047789111625d1334ca193911e157584f707d2520fa8d93126622c859392866786993924642cad9431264ac9895620659853a7629c5997928646d0f2ba164a988da8e262418872be21e5785ba262ac4788793e40c459331792668393904b48ccb09126241ce710710b4c4b386f11e574bb)
(k 8 25 0x1ee47c95969272604979310de50c9484da1e48c858b30c39ee43c8d85e51f32223e20d1b574cb15714e0b322c5b87b574cf09790f4c44bcf734c5ad07053087b0e9585723e2e447869ab623e67854d1f40c83869883a1691867a5e23e73a9e0e72562bc5ba3e4c48188f1534dc8386794e19e599392469382e44b9a610220cb589712226ccf0cb4ecad90b09111653d1f0cf18449a2615d2f219695a3e41c8997613112943c8991b34cae92723e4dc479321a62e6878bca2649c4a4b90b347c6795725e2ba244bb26e39cef0b989117633d6322626c6986153b41c778c097223e5554f0316a461c55a7219685846c67a268788fa4623e5d5272564a533)))
(br 90
(br 85
(k 7 20 0x1ce10e6590722613e0ee1883912e24c4595e0ce9383a89e1968f81f49f1226784887b19e22c8f8a219641839d5520e4a49391323c47c6725250c999072ae7390b19e40c4988712e1ce478492a444c8f9074e423c4193210626c47ca71ce23c838292c23087b8cf05e16cb190b1a64ac308db12639cbb)
(br 129
(k 5 13 0xa39369890726642c699132460ba398cb14723e4dc858cf43c41cbb08f23e4f92b)
(br 173
(k 8 20 0x16126e6592f11e36c678ef24e11e8986597611e7b8930b72162ecab87b99633c6192920e34d1b11b19621c6796128e4e45d93715224c46c8f12948c6d93b39c63c30d3b08953c43895a620d3aa21cd7d58c5f43bd232beb0927127564645c51911d4ea8674ec8f8af0e71de22c790675fc548930871762b8a993b32c4ac990e623cafaea2c667898913236555470ef24e6c4b0835b229c84ca5220e4ac7b8ef3124bc8d8990b0892624ac91311e2657f1b147c949556550d)
(br 195
(br 29
(k 8 21 0x46ce71de3dd0d05d26cb288d91e50c28e8da3e56443d2311b4ec47c538d328e54c9d8869ee26d0b02999e898538b713e584a192327623c4da6e21e42c698791b644c4885d2762649312921a14c438ef26e47caf07729e2dc578c1a1e5a4479961ee43c69887a622568d89919e47cb48ae0cf4349488f2761de27ca19234dd0708d88f2523186f13219c3a8cf0b211f53c8d8cf0ea4edb106f21e164678671ce47c3a91224647c9988313146c8990b126cb8e08c0b2a544bc93130a5a56313b2168387a0e726c698bb13e24cb491f1522442dc991de32c244a711b06747c9c8ef1ce2ec4794733c11)
(k 8 19 0x672644d84da6e244244e70e750c30d1f0d326e46c8390b2f218ca18e723e448a91310f2658bc8739860a64d937126236698bb13b32d0f13e2bca78c32461dc938a715d4a4a38cf0c347d3115c176988831311dc3c87d32a614938892725a4d89514bc43ca989b2a250c32d0b2c224c9989ba4624677ab210f2366188713624e5b85ba4629c5785d8b60ee65865a6e4789596123e604579371962e6c798503d91211f19c9119627c2c9290894e4a18918f22a43089926286ac613226c548912362ecb288f23e12223ccb21624d13))
(k 7 18 0x1d4488ef19e8d88fa1634c224f712b23e53cd497941c32d3912b49c3bd130e70af3dc9c92722625c6186da1633c0ec378571de2a4339430e632c4b90647c4910b23e44c34c8327c33c8d91e12223c4987513639c659765393721a53ca192b24656499877a264e436db12d21ce55ca79855448384487913221ca78f72b25a49b87d14e2bc83a3e23e8582b87334d2f)))))
(br 58
(br 129
(k 8 20 0x5fc4f5070c358ca78c90c358444d4716613e6d92f05588130c8f86194e23e8d89f49c244658db286a9823e55af24c45994711f23cb796108128e16648a262e651c98a362624f54b19267851d2f24e21c9190b16647d3712320e51c5d93308f4f49396939c918af1064786f14e5e46d8bb21633c584a98e61ce9789928647c2653743c49c8f93113130c4bd1b4ac41c51d0f19e48cd31270cf44c858811ce06744c9589941c11ebc9232628f847a9e0fa6c4859591025a4c091f1660ec698cb4dda9)
(br 173
(k 8 22 0xd3216538539ee4bc6d8488cb30c22ce717623e32c738bb2564cc979562042446582794e4383bd3b1ec33c710a70ef47c7b8e72b429c3dccb0fa2ec6f05391f22c8305d10723632ca710e276c187b9a61ec19d2b26c47c9911b1ee1072ace70f21cc3bcb312336ca195908932c8f0ab11e15641c3188947c2646192229c5986da162166788110b4dc5bc4d92b26e2cc859072ae3bd1b06f32c4ecd311b1161168381d8ce204558cb21647c5988f4a4770479862466592f09b33cab81f4f727e13cab086986738658ef08326ca709b2ec60c510f710d3bd5907b9962ac4c94f4ac58cd30ab1ee6d95e2661861566d87325e41cb484d99e136288319a65791f0cf2441a63e89b09241c26cef15a20c44881122276478ee50d13)
(br 151
(k 6 14 0x10d47c7394e14e8390f22623e85829cdb1145d853899aae3788f9321ce1dca88ef1f42ac3793622619e4c94f1ee6c433ca7176342999070e763ca891f2bc3428994f21a6c4d3)
(br 195
(br 85
(k 6 14 0x1329391632c478870cb2444b88395e48c33c32d071ee20c3788b44c36cb30f71b65d86792723644c4389727e61847cc314e5bca99432664f4839ce19e41cd3)
(k 8 22 0x11e46cc30a62b43e8990ee1762566d95e12e29c23caf20c9b82989da362bc2b8ad16c0db3bd0d0ee0ec8d8f60991de1e89f0c30f62445387723c6d93722c1b626447a1a4a49b8810af22c9191f2622528d9ee1ee3bcb313f15e4ec6d8910a733c5987b26c46c4ecf720e698388869861ee33cd30492ec4089b11f2cc6da161860f6478d312242c408b323e1c4244bb43c58cac88729e4dc3d8ef17641c22d57045a3e8586da1e23e434b30e70e226c4389926e204c195316633cf70db48c36c4795e0be2bcd309c2bc4d8512860ec568b3236204488679ee0ce2d87792e0f68388fa1615e23c138912866d8578de15e14c488ee898538878ee1ec838488ce13e5d94f1062364d8870e723c23cc30a710e4f4a195929e4dc6d89f1a64586d95e44c2044c51b22623ca99593dccb))
(k 8 25 0x8f94e598c311653c8388fa7e52c2b42ba4e2765788d89b186649331a613b46c858c348c5d89f1064e41cc8f88713e48c8594f4ac4cc9f90b1a653c7b9232b24e421d2723e0ee22c439221225d85d8ef1161962b8d303e4f8678e686832c9f15a4084386793648c8faa62c64ac619430a739c8f8ef20e2ca9ca5215e18626c5715a20c4885b0671dc0f83b1023068fa2610221a6d8739224a4938ad27233c598679760de3b91e2ae33cca8af2665e41dc4b86f13226c6d82b4e729ca59370db2cc1ce9586723e5788716f2ec39d4307130d1b2b24f40fa579272768982451f26e54c47c8321a4a4899331664ad0b0af1ee918738871362bc47c8f24627ccb0f725248c5791b34c2d67b8af1693525649399e2ae6d8b59ce34c5553941cab)))))
(br 34
(br 83
(k 8 28 0x4119c6783513919647cab07e1741b4930570de5b81da8e5e42dcb915e0622ac2bd692649880844c8ce0c5511610730c45c8990a41c85591e3e83690e0de0de4d88b10f12c5983ea5639c198f708e24c43c872c60ce399392a40cc4c93d0d61bc478b228a4b84c8c210304146c7d0a9264008558e64341a84586214c434188ba03121e3e9230b621c598ab03a4c40093d23c23c6120c36c308339366481f88690f4e415c092064bc2982c96121e4bc8191b20c6488791f05922c818c933c26cb705321c4c86d92323643c819c11324c48f1331a64c441d2b2c628e58c9995b36c36d0b02743c979030570764c8c913320656c2994f08b58c4797f1613249c98533da91e407319e2081888b2ac3dc3903721c938188ae2646d01a0da41d692722368784597223cad)
(br 105
(k 7 19 0x1cc872f22e48d92622c4b91319e41c132a289720e0e6ad8b31962043bc9b2263b84990f236614988771969d88d89b14c21d2f0cf2ac2045909b40c10e43c9784f2e419c9b0de24c298ab1864cc258399061324b837996578bb)
(br 171
(k 7 19 0x4a49319639c578b71312a48f84e48b33c2dc858cb15e2ec870af26439cc30e718625d070a8a9e4c5c910727250c9585692e19e5992310e24c33d1f196558678f70c341c8d96b1324e4949312baa2886885aa2978b18cf1762cc6589340c26641c818389565d8678ef21a53c979921165689926223ea387b9315748f0b31811816a4b089721a704d0a8a57c678ae932057a524988693240c40ccf1961265db0e11b1022dc5988f61cad0994bd0f)
(br 149
(k 7 25 0x9d89321e4cc8325217c20c6739c5c87395a1332ad5f15244c59839d7340c60cb708b2666584ec98a3e44cb790321e21c4b94569c39c30d0f26c40c9925e0af48c7b93934e4ccb29431ce3165d9730bb47c979de10d276d3903186a789784cc9b2bc4c8ef23615e658bb1661ce558b709925cdb0cb10e2dd0b)
(br 193
(k 8 20 0x3991e779926d89e08f13c9b20615212627a1e10613ccb05b89e2d82989616e5d826c2795e2e46d0b708f26c548c211e2bc8390b21e40ccf0af1964c45589327a30cb18db1de40c9b91616453c858bb0c233c648c31561b4498ce21e236418611764f481907156206126879862a426ccf0b2438118b30af272458c321643c9714711b23cb18b904642c1d84b1ee0145586da72164990990299de36c818cb22c3988d90312627867a660da338310812dc478592b41c43c90727610e4b8b90c92ac368591020e25d8479962b439)
(k 7 22 0x2362cc4e4a796b172af86b0b6204858cb0da2b469c930932725586187348c8f46cafa8e818879de32c67873216d4833c5713223d331a958c3523397210632c8114710243c1cc409861087b8a610311e4082b9321c48786712e5686d9031ce2c6af8212669785fc8312e3dc739561de4cc22d0d1322ad3910d0fa46c8392f38a2ac8186793b47c24d3729e6489e1642044d8930320c415ea78731261c8290a22acbb))))))
(br 76
(k 0 0 0x0)
(br 26
(br 62
(br 170
(k 8 20 0x2624348708b46c6d88d93624446c930ec839591721168981dc9113eaf847d1307a53c8f07b9365a4a88d30ee0a46d87120e2629590f28e9d8869594cc19eb989325621c7395f2b24ec2e50b15127283ab620e46c4c49c94f20e678b913339c39c89a3e266918338cb12636cb4a162564c4a395d1a636ce090b1724ec4d93343db30f709b34c6d98f1ce9784f91f1a64bc578c313339c679072b215e4cc7b89327647d132ac5391b2be3bce494f3dc3dd130a74c4618c38ab42c4cc5851b33c53cc0a8e156918c090f1ee4cc38a3e1c14cc1dca790747ce48e75e426689ab62663dca3855a162e68f83ba7211ea790f57456c34d2b3325c88795d4bdd5)
(br 162
(k 7 18 0x4345cd312f2578cb2765a5130ab42c94833d630e28d82908f1dc122daa0e2f23324881db12704ac96943c4c448a560cf5e455d0d1ce5c8878a58b1a369890d29e4cc33d0b077252558b90bca3649caca0e2c62445315d48c4c52b6a49c89f3dca78c32064cc8388319e39caf8bfa4613e5c88f0daa26a3848d6346c062184818da5a429c8195207a3c83c93e30639c8f2162e50f10d4e561)
(br 230
(k 7 18 0x36244c8f29650cac8b907a878c90c8aba3bc9899514c8d9c134241c47c83aa229e1568991b26e2bad48a88765ccd0885a6241d9b151091575470b90e2704cc9a94ac2ba559294e439c39d0f20e3dc9c8b916615e69891959262ab93b1071593dc698b912639db32160d320e57815aae42c498e72ac42c46d472465749995140d61)
(k 8 21 0x14e33c878910cf27c7386326c389929d8419ee5744584bd2b28e5a43b8ce2561e89793e1ee4884ad1b306434ac9232d244d6321e12210eb08aea6215e9b9591591dcb48c1a0ec38838e726e818da95d0a6324cf0ec40d5f041ac651c8789f17232cb4a524e419e549510ce0325c93b07a0724f88330222c2884350f28e324910912ba32c3196105221c5785109127c5487157c14e8795112622c8f88da8e4ad37179172b49392522b840d1f1de39c658679b621a4d864a464a43251b0c932a83844cc923e6a48d847cc941c2fe4fa521862989d922cd88d88192f36c6589127626d0f0ef4e48f08f27248c9595110336c574cb236256578bc95d4cc2767b90726632c499a624633cc90c930c46c6593912249c458c32061366791f15d39c4ac710339ce3dc5358cab))))
(br 72
(k 8 23 0x1dc4347b08199e34c7b8678ee42c498ef196574ef24e2ecb18b319e42c81907266514ac9394ec0a62b9ce13e1ce41956458658b321c57c22ccf2762c84910309334c7389991e5c85451b11e57c338330cb27c46ccf0458ba6d83386d12c2761b45991621c3b8ae2b25c8658b924c36c5e4cb0ce33c4188f2aca70cf131206479b101e91e1ed7903ba360d88d89611f46d8111f1961750d0868da47c2588b2ac2ac338830ee164869b111e2b84390d24cc3)
(br 54
(k 8 31 0x10b4dca894710647cc892b17f4c51b20e56420d2717943c9c92302ac9b21e56923126618338870724f841830d0b0a709894e5448728e33c7791f46cad22625e878bb0f727c109395744dc27649a36b589189354c26c8d8559264e4aca6653c23e17c7786f07e21c109312b48b098876a282484b07e20c3b8b20922620b2b394321e5e42ad1f2b43d8934a41ec584932725440f88b26227d0d0c21861564583909e0bc13c878af0424e40f90d0cf1849b0924dc71133196548538389165c816c8b1790221643921a2e42986f0921c457)
(br 79
(k 5 14 0x4388b20633c5744b24607c498390bac3829c9991e1f86784794e1369493310d4ed450cf4bc32c51)
(k 8 30 0x5d0459063249b0391361989b0b632c8181487214c6d82987e1844ec8b19e4784d91b06e30caa82905e2e826cc312c7908f08f21c6788b19c26c4585b2ec0ad29c8f1a626c5d83391614c1f04591e318868a20ba06b29c21c6723c2cd0d03f184288bb11618c5692623e10e33c4991ebc84594f0ad18641c4386117626c8f0cf20c5786d88f13653845abe37818629c8f2360a416611e3b90e06c1ecdb0a713667ac22c2644aa92f56453d0d07b15d10320c0d90d0521ec874c44c4391e45d84d8c6184c089210f1e4298c925614e21c3b2a42ecb90c315c176618cf15236c7b9391963244d9561160763d85d18660426c3c99e07622d290c657c19c378cb1363dcab11b2b44acb90ab15c2cad60ab23c598579362a4276298e70b320c5b87709b33c32493959206125571e4136418388ab23c498a922c24c579a60af2ad2b0c30b62c88691b1924aca702d91e5689c8492ba21a47a5260533)))))
(br 97
(k 6 16 0x2aca3a0e2acaa92923ca189583e92924c4d9ce1168988d96e42c1f45b9b634c44c53d0f3bc26c5699e05943c5d8530b658c4592b0da3245595e1ce26c97)
(br 153
(k 8 23 0x9dac227c478b307e25ce48236b0a7627656aa20642bc23c4f8ad18c6484739225c1f822206bc834c811bc58539081902be8658811ce1363e8c917623cab0bb047956658db0533bcbc8e223e46c2061893944c4ec739031bc55c1921e678a889d8cf1262995b25e40c2b4ab0e239cb91590fa2a24f8648624e55f14311e32c358af0e22ac5683d8c0902272478250725e4318de0a44905993b2061ad612a62761d8b08fa07e43c932720cf5848f1e418c39867902116558592563089590721e5e529)
(k 8 22 0x23c2e4ef1ce34c59a763e84d96e136bc86987311e2bc6590e19626c4b059a9e9485906f037936578890520f4498ce1361b4ad07d57c25e6484d95a678649560361ec1b458493929076044108290b219640aba0f6398b911e0e615c5752f1e4226af96e3e93e0e2204bb10b23e39c8792e13b15636d1324e276839030cb47c5c84995d3bc41ce70ab29e2cc9c8d32626788f8ad16632c478ab28e4e52908f1362cc658ef15e33c25cbb0972042b4ab0b21f51b10324644ca384b89393e408b90c60ce6785ca161b641d2911f1873bc6787d46c42c5996e09361c6789f1e42dc26ccf1ce16e77ab61ce33c658d354c9cad6458458bb1a641c678e7206102574ab0f21641f4c909343c61)))))))))
(br 192
(br 129
(k 7 23 0xb995f27654cbf85844991e2be8da8e08ac58a39a621e34d7744c5988393150c2e58510e55c9b8a71514ac2628d95f11e5943f89f2de2ec6798717930c5a93329e739692b22c634c658b333631e9988f48c1021cc998bb4ad0b0a7054ae615a5597d11e6789f1bb32c2ad9116332454d070c343c898a9a9e0cf5e4a798551c57c999576a41dc558512b22ec53c2f11241ca18ad2e429caea6e26246c5c9694ad1f)
(br 63
(br 143
(k 6 15 0x32ce72b4ab8971ee22435843ce72ec4ac619792ba54d310772cc1665ba9e16e3bd131052ac53c5da162261de9595e13332d07)
(br 137
(k 6 14 0x20e69a9634cad1267b88f32c24c910b612634cef0c5996558659761de6d8c31870db51c3b8671ee266498ef0c5a66958611865a50f0f728e2645692b18636c77832cf74dd310d328e21a3d94f2a64dccf)
(k 8 29 0x4dc53d3328a13314f55ca297f42c7384ba965a44c84ca0a19639cb1a6e28c0fcaf2ca9588f2de57ca38bb186216678ef13110b32c9496e25c56830a62192a28659662664986db2e14e7385a90225261858cdb112184658da6841967bb061ce4389997619620432c49132554a998b12e21d0b07d2c661c6193308621c53ade0af34cb94ac216698cb4dc5844394b2d224cbc8c31ce23c53c578cb26e86939179514aa8b1a862ed6528e2ae4ac5989f1b619c4786da6239ca59432c67789b99e8784c85e54f4a442c95a1a39cc18a32aa52ca1a0e564092204cb1072dc869392a212943d2b2861a649883a6e15e398b911e0672a2699de12932cb312930c2d4999561de2ae949b610732cbb10d1312a294894a8a738698e73dd23)))
(br 85
(k 8 24 0x2163b90d16a29ca589ba2620c5d88f13634c9c93312923626657889af247c33cb51225645548692934d0710750c2163b96620e44d2b10748c4cc5391f29658cab94326244c4095f14627c9b8db11a23ccb08fa3626c698b322621c4794b1922bca193926648c5d8cb2562d84ec488d344c2c6324cf13221d1b0d329c36cad1132ec5985ac6715a2652b0af234b48811520f42583f0ce2447d11e4e45392915a57c859962d64ec56a3e5642ec57a467b86788391b2965bca18bb2262cc64a76514ac9231364ac2bc870cf29cb18a29a64c44b9860f72d44589715e2566d9130da2646992608f1ee868b92f252c659312ba29c4ac58d5d14e5bc8389b17605f22cad0838aa6183395e1ee47a362be2c68fa66256a281f507564e7)
(br 195
(br 41
(k 8 21 0x1a632c5d8cf1665fc2b9ee30c5b87b87b84c9a632d2b26615c5c83399e30c77086a5283894abe20e918839232bc3dc9196f28633cbc93339c2cc48ce723c34c438cf2f2554598c328652c2bcdb1ce4acef011d4f3dca189714630c5793711e36c7792614333c5d899136256998539ee4dc5990b18634c584bb9b61ee65895a0e8d8af9771ee4dc6787ba762666d8c310708a58c4093734c1bc67a162be4ec8399619e8da261162b2a188f2764e455d072665bc9192b05394612b204bb122124479232667389493b21653c930ef2cc4344490732c3bd370cb2bc46c988ae0b322c4dccb3dc3bc858bb44d1f)
(br 19
(k 8 28 0x21a9192b2621dcb4979166574a68d31332562b45c88f186aba8a58ca998512b58429d4f131434b79790a6a567b88f1662665da1e1053dd55095a1aa883dc9495e8388799e266a5877a8e1322ca49a6e50c34c34c931b633c86907246858b086996324cda89ba62644bca3611e2e46789316b4c42bd232163dc9b891236205131311071161dc5a9021eea384f8f74dc6186f10d29c2dc8588118619d1b0f721c4cc8f0f72bccb1291862d4aa96512958c48c8da1a1dea89470b74cc43450d3133c11e6da9e23657ccb11b14f4a4959551928384ad1b414e710d0af2c64e58356430c6792b12e19c5692309327c4aca718542c42d0712b2bc9b86796653c46cf712b26442c4dd1b32d1f)
(br 162
(k 7 19 0x306534829434cc48c82aa21de9886598615f44cf70d3256b2887aae2266d84384ad0f14a699431b63dd0b1835e414e7b8ef2465442890b26e1de3b9074342567b8cb21e51c42c894ec4dc9d8bb11e2244089133c43c50d2339c3244cd0f08996ea392b1324c45857313128e738a1a161ce50ccf2768d853c55c2ed054ac618b34c446c7717f33c39d4b26636c24d0b13150c4482ed0f41c5e5472724ed29)
(br 71
(k 6 15 0x48c8911641c1ce45a6647c39ccf0e73dc4354b0891b62d8b30891b64988994f32c43d3116146c16608c6f14e36c4c87b126224ad)
(br 43
(k 6 15 0xdb16113b434e71074dc7b86d99e2ec43cd317f46c39c34cf728e47c67a620c347d590b70992bc6789120e8987b91f2cd3329646c879371ee2dc678d31125648987384516c20c9311f2cc81)
(k 8 25 0x418a52ec4c89f10d34cb786994e51c678a314325652c519de10d3dc7790736c4a50b0448c31244183e41430c2d8fa15e8981f4448e720c9305d89720c25d0b3165bc499331861543e84088e17c578f713229d1f039c7b83e54c898a310e5a48f9026583a8959530cb584812cc19622424c45204488a713247c1a8552b44cc61965276264859131b63dc538d3126102598738be1026584cd6143419c4caf2092224cf20e8d853ccb0d329c7783796617c49a6e16124c4c4b0a6e27c224af29e043912114af4344ed070a347c43c7b9131de41ccf08310722c4997910e53c5d85914a1242dc249127387393b26211c2a8992b421c489373122768d96929e0bc838ad32c584b30b487d32c778d32a633c21c618b60fa9891329e29e598930c20891d48305b20e2dc498cb11444c19cef1ce5a49490b20e33cb52043b))))))
(br 162
(br 148
(k 6 25 0x59cd343c53ce719636c3e97913222ca895310f2ed3111b2467b8578cb2ba30c459670ee39ca88bb23682832c95a9e8585999e03ea622050f27c449330e713346d0727611b41c4095711252c9d92b51ca1939)
(k 8 24 0x25621c4acf72fa57c3dd052ba2e6bc834d611692a662c8693b10e958698de5745d979047a666d87bb32266ba89943c57c2568799698842c478cb43cc30b9a2634c1729988f2c21b4a79692fa57c4495e21ca58a512b11e9d9312ae7786d8f71614ac77a6e2ba264998baa1a42c414cb0af41c9c88394f5452308693712e53c618a913257939112244cf10f26221cbc95f19e4144355139c26ea386588385d96e30c6d8892a6578cf5e4b995f2862cc5ad0d2623bc1362dd3319e25c26cb393130c2c95705b8cf5844154cb38db1de55c4784912e21c5c859262578b08c321a4c4e70998a321a34c549311f44b8ee2261648d1051dc4c4631f44393b12625c4788d13350cba84387a266598591de538998cb1ee5949116720a3dcab9732640ce4094a10e44a1e266266878b5a62958435332f226e739512ae28eae849a8630c28d2b2162567b8893251b))
(k 8 25 0xcb3dc57454457cc312b4a46789b17636c4ac8b15523ce71554cd1b11f2ae4dc95a1621a4f855cf734c4acaf099a1a644c194b1a64a47b8db13e4e4619de26612b46c8588f47d0504fa6291a6e4c46597b2de266ab8b320a2aeb594b2d24e44cd511322d44dd0b1373dc42d850f734c4ccdb11f4ac5fc77a469d8bf95527250ca595d2f22e4b093356447c4cd1b10e52cb788da163dc778b59b6264bb8d318f48c619432f28389d86497f33c6589323e2fe7b8af8ef4acb48839774e513))))))
(br 24
(br 92
(k 8 22 0x33c1ecab05d24c3381c9460bb39caf0e75642bc73a9e19e5b88f91614e22c3087b11e1025d89313628c545330ccaf257a0622c49ad64cc3086f2ae39c9d8999762342049b07d53c50ccf07d29cef09f1ce2b2998510b22dc8295a0051922a84589b33c28ce71514bc32533082514468ad05526611c3e9432b2144868a61bc5391205d29c4901745589b1464ac6d1de0de4f89997619e23c8b13b4344986a488858a8a2640c9d8cf1de2665d90d12b48c41497a1e0aa448452b214f2561a90717933c3b922698a88d30ba4c8205a911e49c9d96534a744bc8af23e4342c94512b64529)
(br 176
(br 129
(k 6 16 0x2362f248c5d91e1f4a789f0b632c46c9f21e3d85d9564fc398d4b1634cbb82144c44cad073a9a34d2b0cb2562ad6306b42c5e48990f25658c2ad274dc2c68d8cf12b4cd43)
(br 85
(k 6 13 0x7b95558c2da6e9d84fa5648c33d2713b1065d869a7e26613e48c959ee20e2d44f9a62ec0e95e17634c859860ea28c4685f10707d26caf15a2669c89f32c23c3e9260a746c5d92b24e0aa8395913e4f4e7)
(br 195
(k 8 22 0x3bc8390f36c6195e27ca28811264f4ac895a6e49c4dc8f20a10d2050b0c59268d87787791e2ec8d9372169186d80bcaf10d1d47b1024ac9b8d30ef415130579a62ba5ccdb15a41409cbb16b3bc2bcc302742c8d88159c44c204d31eea1818c86b060faaf9570924f421a5393d50c2044710d14446d3708b2ba29c619134144f49191e1674aca193d534cb0448751521f44695e27c7793d26e2044790b2362b4a199e25612b4cca38ea256948b19ee57c2b836d0f53c828a7a0e252478a7a464f4ac89e92b49ce7)
(br 173
(k 6 18 0x27663cb999b2464e4569052ae39c39d4311324c6590b0cb1ce42cb9a7a6bc58d372560c7a468391b0af4ac4985b22634c51cef0cf1ce3bd631ee42c1de94afa4e50d)
(k 8 27 0x13e898838b585db368d90513734d3b1135dcac867929186b188daf20fa31647a4e22649849849a7650cbca1610727c8d9962be16a4e4b992b1864184091e1125da1a1134cc67a1e32c9b81a9ee5fd1b0ae266469230b9a364dd2b03542c415632ca03dc7d4ec5494d19e1d927018c3693628ca68a919e1d88296322cb2a3632c210831cc248679020440d441054b521961965b8af29e1dc3dc959ce57c67886a4e1369b867a263e88991a0d40883c8a906b2345709211b4cc6791323c6a47395f48c45041da926e57c1cc49a0a5947d15711c43d4324e4acc284909448c4788127c3325e47d0d650c47912082174a18a3abe4eca510f05791e146204288612aea390b24e839630699169581cc40a56498ef1071de29c478f714c4149f049d070d49583e88a3c81a88211624ca509315e4488792b07d1261a9470825d4938ef0572244f8812ca102228da1e89987ba465ccaf8cf4e545)))))
(br 168
(br 200
(k 7 18 0x29e959ee1968f88f0f727c47cc308a2525b885a4627e1ee899a611e648839b610d4a444d1f33d4d3365bc5395721a63c8589316e59c44cab10725656d1f46c4cc9192b31e11e6487b9232569d89da5246cef08da767385fd1333681847d9b30e5fc4d87b99640c4f93d14e1968398f1ce2b5790892465e45693312354d59)
(br 148
(k 0 0 0x0)
(br 32
(k 7 26 0x2360b5266c286993721a2b65b8e71b6aa88f8e731e15d2f137246a795308124c8184eca7a6e59cbaa7a4cd1b15a30a8694d28e4e43bd2b2ca5d434dad37a264b58a3b9a764435b516329c2b68daba26e9e8b19374bc4354f11f40c3b224a28ab)
(k 8 24 0x2ba29e86841d732c640ca390b126332778f725e53c619631dc9996716e29c6583b93f23651c9b8b742c7b90710d53d1f13363c11f32e8d89b58ce75e49182cab230a9d88388dae639c868b990713e9ba8a2aa9585e49b8e71de54cab92b2ea8fa7a684408398458458e74144ac8995b4cc4cc6f1552645388f96a0aa2b93b46ca795911323ec2861d3748c0fa6151f2ce4cc91907256565531374f4b53dd1b29e1ac379b520e34c4687d1de33ca9845a7a26c8189f15a4081ce9587a2445d87904a868aa92326646c9790314e53c2e647c278aa39c56af21169e95921a3248f077a26a289991f08d8631648faf24f4cc9591795144143d21a21a9d88f9021e4a50858cf4f4aa8d337a4bc7790519541cd6865af26d432c9788120641c9585711e5951b081a3619e9791f1964ad13095a1aba8da9992aa565231d489))))
(br 200
(k 8 23 0x838ab024eaf956bc90b2e6bf8bfa0a0fa23d2310343c1de938408e72ea3dc7795b1961f51f246a98ac847ade43ca5893aa64141b64795344c1eeaca862a68585916f48cbb14f24e122558ad5f421e8f8e607529c878c3164c289b00d664228b52f2ac9751324cc8987d434435a908fa165e42a89915a414ab94b21e44caeaaa23e22633c5b19236c16f575133bc7383aa0e43c2ded69852aa1f55915b23e5cc8997d30a8689191f20e4344507d2a6a6a7233242d4d26642c1d9771025ac4d87d27e5ccaba1e47ca19bd20a4349d9394a447c678c31b634ca18e71de434b297527a2048590f20653c41083b622a652d6537a23eae94314326c5e55b21a2a652c5489b5d4665553522b51b0ad95529e39d3924650c7791f21e434648812ca46c8193d2ea42d2b)
(br 32
(k 4 6 0x11321a21aa28753325944cd53)
(br 156
(k 5 13 0x6148929e47cac85358743c228c920e47945352434948ab)
(br 216
(br 149
(k 0 0 0x0)
(br 157
(k 4 10 0x5953d21e53c648ab28a534ba89394b216e6985)
(br 188
(k 8 22 0x46c9985bd13324ba94329629c595450a727c9e89e95639c3e8cb15a11323655844a3e57c5694b21640c47c8592f1eea1897a9e19e56c558db14b4bc69867a0630a65d0b048a36a28e626e13e89a7a23677ac62baac83b81dd6314e324a7a3e0ea30c5a8a50aa1742c89914e5788909b1f52711f19256452cc309b39c9e92919e36c41d0328a32c8f16323656c4f9451364f95b2a646c3b8c316e325131de112868514ab24e838a994b28a9485582b9225d8aca8613d44ca28938ee4788688f206a78a18859330ab49c47a3e568a788f16a30c2d49121a2ac3e8720ab27cd35fc29e9e8c3a6611e9490b0aa1ce7b839ac632c5951b030ca329e3e8931323dc698b29b62d6c283e8d309e3241a93628630c6d937226308590572444490b10726e818a7996a2830d6f2164dc8691b47d0f)
(k 6 27 0x2b240cbb9132868fa06448b51865dcbd987089594b58ad08956c4f411163534575d92a644ca191b664d69a102eccb26639c778f747ca590505943c8d913342ca8d490f6d46a4c9089514246e68ab5d4c297d))))
(br 149
(k 0 0 0x0)
(br 85
(k 6 18 0x7b8ad28660c53a3e2bc6981f4773dc44c9b58cac9031674f4a58a9a4e12250d4515528a28a85a0e0fa2b2839451361dc2493d2a579)
(k 8 24 0x15a4790f20e42ca291210358c5548391f1d4b396508f57c554ba98350cac93d1271831d49e886ab21965483eabea9832e898af8ad47c4da3624eb78a934e5655d14705b84695e52d1b10323c9ea2639c49d590c258ccf073a365545d861a1e41c1d50d1cc1366790751447c1cccf42c77a263b85330a41d9915223422c890c25749e8578da42c5697d28a4c81cecba3652ca28d3054a268790b35223ec2856d4541c568ef415790399123c81dc44c87a8a28a868a9a3e152b19590a64f446cad5e44518711e234778ad2ba40c8585504bc8f5cc47c42d9943423d030cba1a0cf5cc6590344cba8a3a4e206a5a3632e26d430cb24e8384495a2a619e478ad565790911122358508f4f41142a8a914c1b5450b51e44903a9124085d42e6818d31365f45cd552ce43d1b15561440d4b1de25e868a192741c5bd5915abc9a92764f5d9))))))))))
(br 178
(br 90
(k 8 33 0x7d1911a12c22c287a26999632ce5bc9f9892ee724deaaa8d8571022c2d89572960ab2365849f89b2ce89aa22f247c7f03bdbb5453b05e51f14c618a729632c9d8e705e26c8f10f4e4b495912723ea78778cba364385591313634c7312723653c4393b1b61fc398e723e4e421d0f4ac23ea79272c6948a891b2522c2c395948c47c2ac9d89b46c54d0f246564b4929256a1857877a3e644b49612862c29d88711b58c958cb16339c9494f2465655b12324e43cdd96927251ca993314726650d8f18f4ac8d8679331762449c88f1b627c409bb28654513093ac29d8554af2ae0fa9d9431ce51c9988d95b29650c73af247da541c5e493923089a1e46ca1ac231695861d1329654cc59632d253d5518751cac8d8a3e56d3711f19e4ccb19473123168d846d4729e564a194b0e639c54d0f2661640b2d890728e684d48ab2c22a452afabc92326e4ad03)
(br 82
(br 67
(k 6 18 0x879ce47c6590311e36244822a560f28683baa2a7887aba2ba128c89532443628390f08f1163bc958a761c868ea28ebc8598a79ce938bc95d07a8d8578ab9763889d8ef1ce24c61)
(k 8 25 0x9481754323e3dc61a523c8869521021c861ad2d89792ba2523081749318620e6592211e818458c385323e56c5693917630c77840a4e515292062285744909423c8f8e20f211e3881220632294aa220e5e48f85b06143c3f8f716155c53cac99623e818e71d44343a877a3e48c3993728a1848189344c43c3a9872ae2dc6591f2522c2a88d4b4e39c81a366845145e48f865a0e3dc778610a755c36caf19c3bd3304494e2463886113e2cc3b84a1b6548a793339c32c46ce7272a18998c8a9e818658d325239cb18732b653c23c48a8a11e8188b0e750c40c8130d5f09c90f23ca29032c654c40c899614dc2cd2b16124eb3887a861ce30ca9a3e18743d2918933630d1b0919271069998915129c3a95315161c14d1f2563229482a4a8a66d08a292b2c256c489862c64dc648113125ace49596146c54f4353b))
(br 34
(br 176
(k 8 24 0x11b03a9ce1667788d99e29ec38bf9ee28ab58aba8e649290cb26653c1f4db3423bca2a561514ac9491b2f641cb795700a0741ce959831962dc9381d15e9983a8a21ce1483a832124bb15126656841d334e494ade0c2998cf2f67049d93d2fa6a4a39432364fc9c9453421bcd295743c34ea793f2ae43c8d8ab14f33c9cb3212713c249a108b6649f8ad04f43ca392934abc83081847513cab826c750e2cc8938da19e3e88daa24a425c4a49b16624c790aba469c8ad17344c21c818e728624c19257a763bc9494f4acc303ca1e1924ad1b19e1b69389ba064f44ac750530fa4784390f11b3249b88f2f2838ab0478ea0ea4d9450ee21c648a90da2dc4189203a4a499a723bc08e3a8791845c89c91b2b4a7)
(br 156
(k 5 14 0x306b98db2d652c9196939224e4edb11ee3bc2490f1c4685a9)
(br 200
(k 7 20 0x7b8ef25636cab8e720641d9b2fe4ec66c4f5790bb3dc7794b27653c5c8cf1ce9392311320e53c46c89a3e0af44d675442369d94f34a6645485d0f24ac3ea5210723ea89a519286894aae5e49996f3125743ca9e52ca191315308f49d691291cc61d0d11333c4a4d2a7623e8191b43c2bac590d3122523cb5220e2ae60d5334e22c5c87d1de6a41e50d0db0b92ecab1992b42e4d308f2f22e4868a929d59)
(br 92
(k 5 10 0x11b21a56447d0324644c684d32d653c48c3e8cf2d6124bc96924ec2929)
(br 148
(k 5 14 0x6648f92321a21e0a5a91072b45e569152545b11994ac50d1b1075149d841)
(br 32
(k 6 19 0x959a128a4fc7b90321e49c8d9d914e4cc8fa5689aa2714e48a8b3251c919372d653cc492719243c309a96145495d)
(k 8 25 0x1325651f26e5144f56b1c42dec1a2634c5394f0fa2d2419d92665f4c491b0b19ee4f45d94b27e53cac88796941c43d4511b3bc46c8191f4dc0e2d880cb32868038318728988d9a6bc838a4628a41ca19d929653c999c10a21849191b1791d4c49591021e4c912723e574999672862b49e94510244d471a14ac41cab91f3624dd510c5ad24dc3e89922646ca29332a24ad3b17d14e5445a53d0922c861d511761ee256899a128655c376a88873621250712b48cb59991c42ed7916949c2be898cf3121323bd1f2b65bcb492709240d630435792564ec53b620e2b7a1e1b153d3713b071544c90c920e07a9595607d6c5a901ea2640c5395713748ca7833a4e24ed48be8a26240c8c18c326648c0c9892ae724a79a92f229c5916943c6c48f092568a88bf94f14e60cd493747cbc90f56585)))))))
(br 129
(k 7 22 0x2fe838db23e9390f27e39ca791f4f44887d48c18b564afa7a54cd093b5bc584ad16f2f2b488f8e620e6494328e2c249d2b16146c564bc91b58c41d510af17966ca79c12a65bca894b2865a5130afa7a53c57d2b2e644cb48596a4564a78d7aa257537)
(br 85
(k 7 15 0x1ee36c41d571961b65384ed1f39c46d630539cebc86d8e757439c658738ee6188996334c29c8fa464a46113754491853a3e26629d0713332c1ce3387d29634cc31220e71857913b50c1dc998a223e89a1a20eac87391325248c958db1ee26c658a8a662b22495d09934caf)
(br 195
(k 7 17 0x15541d3b4349e8d8af25a49c860d23584a584e52754c4ecd30a7a1a43d2b0b0a4e5a4a8a6e2c25448f96f2e633c999232d24e4839ce21a5fc3bc26d4f43c9b828d914ac1dcb307ba768f89d9a64e52916b2ae43c939230b22a2c49a52725a46c5791b14f5630a3a3e5549b9611a655c8393b2de8d8a98a8a1a48c2052b2720c32bcbc8615845ad3711f46d13)
(k 8 21 0x2995b15a53cb087311e21a53caf27a24e47c618ee2ae43cdb14732ca888f9230fe52cab89dad65749993d39c1de879a928e4e45695572447c939ee21e21e8fa8624e2663f8f727656c779394ac5e41fca597953c33d0f4dc4cca582ecafa4623e6196b6ccb490f11f1fcbc847a4e1761f8998ee1ce6d93707f29e2ec9ca5215e32cd31372664e4949514ad070bb28643483933256554598cb1ee58433c4ec39d632aa4acb089da0ed98d99ee2764d8a634c545c946c1fc14d1f13b3dcad827ccb34c5853908daa65a46cd370ce2a2868d310647c9c836c3d0b21dc8f2bd13)))))))
(br 90
(k 7 30 0x1732f2c58390a211435aba6f4d78b0b524bc918c7a0e3bce0899a5642c1059117912448c95947216cc8bcb122c65e57504d84d8ea25d6111627c4981109f204184213920c2d8832c7d1441c8478922c2c88b0b122be9c93721686822d7526e55c95a3e0c2948149325f44dc9c8b22ea1049107511b276434e484b24e42cb08a595623667855926ba84509b14e5f44885118429c29c5d2a41847d26e0b2322664338911d43e89b5e531)
(br 216
(k 8 29 0x10d1ee58c408ef1962354510d4ac3a895aa62b561161574184678f717939d371454a42a49317916454caeb220ada063e85913224c56a26152578ba8bca7a8f873887a52152658d31262c25783796140c33c65a16102c883e8aa2f22ca9e11340c5e51f1034ac2a5a915e32c08a0a0b2be865830a06a5820e878f729e4a4ad93d14f4acb1ac248ce68aeb6a6b48699b29661cba9911322b48fa760755d43e9072fe44c5693b129515890ccac2132c895b23e2ad39022d5d27a44c7b8931961f453867a8a03557d4f132bc8514ab2ea69cca94f132c492b27641491)
(br 148
(k 5 24 0x3a96f04216cbc8af19624c4686d092b097d1727041854507a164958bb15a64420eb0a727245e599)
(br 84
(k 8 20 0x2ac6d01f8ab1f44532c2661856107623c7d0ce4e4c891f2fa2286d16153c9889f33c0ce32c518821b41f461206bc8cb37a24c9d9890da28e9897d1149c9b60bc99633c5b94f1b4988290de2481c84104212432da1052828236bc9030d40d4f71961bc2492211f2563e96128e4cc678a31614dc81846d6141c1f53905748c29ca7a1a13332c4939c2c21ceca88a41c44d332fa47c869553125d481022af2184990a206733c9d86d0826440fc9108a38a4c9bd0a24e45d)
(br 152
(br 42
(k 5 11 0x8f2ac3e8590cf43c53c1915d27c5786d12e092cc8ad)
(br 34
(k 2 2 0x7149e95d)
(br 46
(k 6 13 0x2c230abe184491224ac4d85d5874ec56d8910d10d30c990295e42c92267936276478478ee2e4578ba93e0c2368590a21361d86a256be893)
(k 8 28 0x22c578cc8cb2446249e814af236a39d9109172439d0d1841a85b3161ec0890316f5848daea2bc57ccb17911f20653c9e922cc8778db2641992451316146c5783ea3e678538b23a8ae81a16113233c752f2082ba93d0b21e86795d514244288022062ba5793b05642c8f8bb08f39c658578659231de4343994e2cca78810b220d630898e740c7795719647c5791b30c0d451124be893069abe12b57d1b0489ee39c27d1f17658429d3d12e24c1e8530c222cab075434398b916e204288991b4256256cb8fa5cc4083aac232c5e4991912f2a78c8b926b423c2c89928a0e41e8110a224c5caea0ce5bc4783d26e1445c9451241857d41429c42c5555d1d49d85105585111e4dce086a624cc93b17212423c3d1ee4f4409221055bc9908f04f5e4ae8369225842888101a10c0d43d064ad))))
(k 8 25 0x9e891033a8e5bd2720e2b579027c7bababcaee24c5c93b035575271ee41cb58b921a72415a81aea29eaa933091654a59770f727e324ab8e70a7a3eaa90713f43d390f748c2cc8f8c329e5f52b12746d911022aa56dc126e11f5e45f461179434da8869de704d493d08faf23dc7387d0ee3bc3991b20a488810824ad6310d5140ea33937322554af8aa8ba0ec5bd1310b27ca284090d53c2b44503ea4e0ef57c5588999e0fa5798627c1917941428a44c7d4e443432d791b422c3e895a7228842ca70fa43c8d2ba21e514aa9072fa23c56a6620639c9d93329e5752310521e434bc90327a42c9b91b24c0ce2048f2560f42883b916114368831722de468af9372f223c8295528e48c878fa2be1ce959232ea5e44f5032fa115330cf16e1ed130ef20a498256ca989226684c38b71262767b8959ce48c7d2ea2354518561)))))))))))
(br 130
(br 140
(br 180
(k 6 18 0x12b1a6bc8d3166ce8b6a3e4ed2911f176a8883a961a67783dd451662b42a88d2e42ec8f0b89514a52f2ba0768b867a2628e2ed27047a8a8194d)
(br 206
(br 72
(k 6 20 0x39d73514ba8b89862b4515990ea1f4246988c35b45d4a2937332624898b318646c9310347c9d89987d644e8855d31704c69950e76c4c295d)
(k 8 29 0x778f240c309131ee9891b34a6a446c6180f2a3a8ab59635845ad712861132c257c8f92f37a30af209dad6a2ade0f215f4c4c49295148f96f2f211638afa16f5859516f2d6684b38f726e58c459a30678eacd9790e224c44b1a17951c9493212b24641c8991b2e626e819952da5e4c4a8a4ecab91f31aa791712b2c6224468752866e4d09531455e4af93b2ce704ab8ad32a6f4c68bb4cc40c67848c613dc6293b23e45ca9aea2ea07110339c898f74c56d32a45c4c93329e46ce097d7244c59112326628a9495f27654c9791f31a5c5b130a0751924fcf72860f74a4d897313e54c69ac228e352a2a4640c8b899a262ec9791f322ae83e8792f25bcd8857a6611a658590a392630c6790716d27ca197d362256a2a522269d91f13340c5d8c915a64431099b6226e4ecc69752be4bc5b8b3226988ef2523dc4cc4faba324a9))
(br 38
(k 8 26 0x2ba13e2a67b93b5445f5310f72ec29d031071c43e899122206619170b19862ec2ec731334c44f91711b4ac8197524e4ece713b614898ef08311b2767392322e41c569131863bc5d8a89221866491e2626789496323645c77913276252ae98534c54c4bd6314e32c8d92b12b4a49d92324e44c8b893a0e33cab11b09b29e27c988738ea9989127e20e6992f1535d495863498a525d438ac21f4c287ba4620e5d8b198620e678479de45c33c65a2626281ae20fad4ac655ce09a127e5849893724e244a987b9294ac9d92319945c5451312b40c4a4ef11e33c40c7b9071de33ce49b92d6184d08d323645c1ad5136a575471171313420b23696151c2bcab12e136398ccb52bc84c4a89225da8a1ce0c2a287128e0c2c6855032724d49953220c4d89613324a44484f8fa45c4a55d23e614b9)
(br 92
(k 7 27 0x489a16645994336a714679a932a5d4be94f1326c4b793b22628c5d8b32b611448b32644a18c3b6253c2ece72761471f4a78bb1228f83e932a69290c41a116662494a8a6c44c8bb19e47d6d2fa5d4152660a31762446791309334c6651f2ae40c3132226420aba171245310cc97130a189313140531eed88c88fa44cad85d91a51c29d6153400825252104e49c1312684890e203dd4d34c9327607133d0325247c51cb184895673899176308ad)
(br 162
(k 8 21 0x2f24c5332864ed634cd23584d091b24e45c6193b226958c90e740c27cbb1de24e6781f4e719ea38738cf28e244958ef4dc2363dc678ef28e5447d4a439c4cd2b0b248c898a3166256698c92063bc678cb05a51c5d86111407d5fdd51ce32c9d9292a2234188659312061967b83112934c8b8ef342a384f8d31864ec899031de51c9497d4ac6e4bb15c4ec8d8cb19e13e224388ab15e2342c8b340c5fc3dd1b39c4ccc317647869869aae1a64cc91a0e50c9391715140c9b93b0f72361cc4f92b28665829c95a363522b8cf1b14a42dd7f08d2eca189f39c244419430ce40c8389f07d1bc208cf1922ecab0d33bc6d)
(br 141
(k 8 24 0x5f4a31564fcb896115e324959431662ec998b1a0e48c5ed3b29e15639ca693b25648c619961762ad2713725650c558bb24632c5994f23e8191313b34c4dc9796119149c7b8e733c28c618a72ee2666588f1612ba264558b31861f56d27e4ac51cd324e4ecb58cf4a4310c515628c529c11a618a40c7389329c369a112b192584448bb246294369532762b438b6226419e978bc9372ba1267ba8e44c819231a628e9f8c919b2ec5353b5444fc4ece724e4acc30f712966d33049a7e32c58ca6a6e48c978aea523dc698b5a0e30eb78a511a08b5352708d064898c366433c739070752ac5d96f26659c164f71a62cc911712a5b9)
(k 8 25 0x8f1326649d883840d3f2562644686d2ac4993b25e23e23e9593b39c24cd31513bc13e959ee2dc44d471131de53c81a4625e54c2faa98c919e34d7931a3bc8195f28e734d69750ae53c9da662761ee698ab18650c738cb0b688a83899af22cc0dabe92f2f254ca596d27e51c9d9272c2b18a193b2966a4bca3e1de95a5213b5ac9795f28e61c5f53368431099ae20bb23c614c47ba522ec618cb0e72668f9712ea66426639a0e5345b4a6a560734ad6113349c1ee3bcae8cb4a4baa4623e818678e72444bd8512b45c8989892729e1768f8c5a461869d9170a399e8188f9ce20645ccb0cb3dc8f1231864cc39d5d06411734d3f1230cf4c45352722e24c95a0641c5453b1314a42624993b39c4c49492b2ea999561ce33c7b8b32464cc9d8cb14a2444483d0da1c4a96e4296658ab126574988439ee1cc32d6322e2a29189109313111e4ed471222b43996340c39cb70b72cc1ceb0a563242cc999de33d37)))))))
(br 148
(br 182
(k 8 25 0x15e27e48c4fd6b2ba2d6a389fa8615ea28cb3cc978a720e2ac3cce70ad93f2768f8ab25639cb894525eb18ab32ca18a516e4bc3b90728e5c4b094513629c778cf3dc25ea896628633c4f8b71de23c178871ce5d84393b2d656c5587387d16b3cc52b22574c09710b66a43cd2b2c25145998611f2766194528e03389728629d4741c6793f53c61c5b1473cc978c78418c341d6b14f0c339c8f92f4ac544a3aba28a59a360c31972565cc67ad68f8e725e50ca28f74c431e958629de3dca286b2861e62d89da624bcb18b3196574d307b8bb1126ecc68e7382ab9311364bcb88d328a1710a351cc685523e704449910ea2b51b41d791370b5a8a9586ca7e1ee4984accb4ec41c6b2f250c3dcb318627e8f841d5126e568958f74c42627b9071e69788394f26e584a29711376049889f33c30c9895d2ed0b0af2d2574568312ae48c3dd3113736447cbb23656c4c4e725e51441d3b0a751d27)
(br 190
(k 8 30 0x1fcc6821644da8ab2d255c50d5b1996a41a8593821545286110710750d61083a6656cabb3a1dea592f13f51c2c28394b2d29c8ad840ac2c088f88f8fe56c4e59911e61c5592f16670477aa223eae8bcae22c250c538550b2294ad9810c22649797114347c2253929651c585694ac1ce2c63f847a0eb08f329622449c532b64bc0e6959435c445852d2b28e8d895ad221eae88daa220e8591f382264998591e43dc584f32665e4b186d0af33c778e723e216c09c12a22653701347925624c859c116656c20820902d48b911250c0157906a352369712a2a2858ca89ee4dcb089f29c439612a223c7994329617128a498a74cc5589f14665841a5e08a5783c98a2a25c4ad30e126618cf1de1e630ce71520612041a94a2e630c408ad1ee15a738da10f10222ccb1ce3142a8520f239c3b90b14e185272f210f2dc6987725e1045c8a710f3dc2c8a92865449919947d31)
(br 162
(k 8 30 0x659ce30c6985bac62363d8d92ae2f2438698aba1ea98931561964f93911b2ec24c2ad1b3dc9f92f043b02594ae94f48c29e7ba9610743c5399e2e6598ada762f260464d672a6664b58d32ae14c458cf27e4bc619e60ee2ec918b32ce29e55d311ce52c9f92f276778bca8620e4c5270cb2ce2043dd331864fc2492717941ca18b927655c678d942c18f1661649986143c6a50b12e1b44d0f70d324607343ca9a16ce8af17629e798919de30ca38619ce1ee8d885a0ec09651650f239db10e72ae5c8a7812dc114a87b2a21eb4a560cb0b75e5070b616e8588f25e49c5d86d19e3dc4089314a5742ca918bb3bcca98922453d51)
(k 8 25 0x2561263e92b2dd4f23e14f63d4311f2867995d594e28a79535ac5282d9de0d96442bd3320e2ec658f748c8585794f23e4fc8592331a62452a4e52c2464fc7988f166604bca9e42cb1ac229e6a52f0aba1629c558a32c62165989f8f748ca190717947c578e715716529e28c4797714e2bd0f32c53d2b0e7705370cea5623ea19c531e34cc68a51966048592f296585690f31de55c699d11764bc3bd6124ea38578d311e28ca586990f3bc598bb2c6166998b09862d69387790f574a18ab1ce46c85832d2314a3cc5d84f15a63ca3a3e17634c73b0e4bd3b18131a4dc6c54f4e429e47c3cc77a764dcb8acaa8931))))
(br 152
(br 137
(k 6 17 0x23ecb8ee132b985c8f32bcd48205334ac5ac731665845690b0af32c5585699e14d4cc4ca0615e2763b9031962acb09a61de48c23d392f632c8590f1a64acc3)
(br 145
(k 7 19 0x16732ca8a9e2e4a98ab1162ec9b8ef1861e6938579ee2a29d83dc7790b24e538bb26e3cc65ada2a230d1f0d31e6544a395325e29e779371ee2ad550b71963bc2e51f0ef2bca993724eb588f8c31e640c3dd7117649c6984793b3bd33)
(k 8 37 0x5c8698a71ce2ec7b8859031ce5c83a93e1a6af93b43c295531163bc15439c49a666cc5799d14a51cabb021deb596d54ce49a50915d432c6f1535cc5cd9917d26429ed9b1626653879a0614e3bc738bb146c38818e75bca8a3e0d342c7bb52197133216a797240c3a8cb352bc8544aa8a747cad07b9962cc7989727252c4589927e40c698af1ce4d88588594e13b2a622d4f3dd6110b14f14e43c5b89d9a61bcb91022eca9a5e0ad2e6332b590b15e15a5390347c4d96129e9b84cc5454f3cc5d8a71de32ca19451365848f07989fad64ec5d97b12b32c2ecaf13e33c818a70de42c4ca3e23e9789b2c255823c958bb14e42d1f08b2ac378671a655c818af2864e4b08b728a216878ef30c29e15e99a0655cb688b14e3bc6185395629a644539332966f49f94f1475ec4f9751528f8f708f4e527)))
(br 143
(k 0 0 0x0)
(br 162
(br 137
(k 8 26 0x41c8792309f22e998c311e6588312227d0317646c9c86122e30c4d93f26e10316e3d88143c478558a336423c3912267828c5799649c8b13224c29e2bc4dd172726595b29428c5d88312230c498991162e4ab93b22e8585792e19c4193322e578419722ca4b8ab1221564f88b0b213eab857a722cca184b0b732c19eb49022869189ca7607d1369989912227c4096129e15e61a1e10225ca534c41c698579462ec5590b0b212c5288116616132c5189b09b33cb70cf23c498d4a0616e4585793224455c9d92e468878af12e2726790b12207d4bc265272461141c84d14a2444b9b222c5845852755c558bb08f236618a7a564ec659e62e64ad3311e578bb12255c3c93f33a624b695b2d220422d612864e4698b31862d29d85da5e2665e4b6aa229e28e57a4633cef)
(br 131
(k 8 23 0x10e42c8125628c558a894e29e4cc9caaa65843ccb3dc32c6b1763bc47857a5e33c7394304fd2b5ac0e2b8a66266919431614ed1b11b14614e4cccb1222bc5d92f29e15e388cf36459c3593329448c8d8f726458c4fd2b2661ac47891865a7623c95aaa5bc858ef19e2ecb490f08f4e4c3029cbd9ce15e698f710e266679430ce8d8ab29642cab89f5e40764bd692164cc51d7114327c11abc94a2243793f15548c9b9890ab3621c53913926e704b497910b27c5c5231022ec52b020ee39c9145c3bc30caf13933d27)
(br 184
(k 7 20 0x1330359ce45caa8cb46cb78e61645296f13e3cc45c53d1b1c49f9ee15543cd311b40c3dd2314f1964cc619030cb45d0b16b22e2ec618aaa4650cb38c913e1eeb69561ee34e8d90f20628cb31de9583dc878450e26988b899a467796519e25645ce708ba8e42d6d2065c88f12b4e453d79)
(br 156
(k 6 19 0x33a95a6645cb594f3a2534bea565a427695ac22faa186f3dca38cf12b3bc24848cef17639c6194f23c4dd2f0919651d743cb4a561ee978a319e51c378a568451d27)
(br 208
(k 6 22 0x29d0b07d705173dc798a32062bc1fd5b0710575850f0b91e64c8698f314622c4f9561ce4bcd906c94e3bd230b5a1e3bc8b98614e93845a369595d2a262499979)
(br 119
(k 5 18 0xaf48c478b3296246a1891a763cc3b8e0a2e33c45cbb24e55c738c32f222e9992f)
(k 8 31 0x1b203ea9e7b94d2fe4fcab873aca48c4f83688dabe2be85a6e2ec39ca795f19648c6995eb09030af14e678991232ae5397d16659ca6a1657ca395316b4fc584af065a56818f311b39c5d88193233d0f1232165355d049a1656c9198610b7045c9b145c0f33dc0f31f491ad657c3dd4f46c5d8d312b42d6113230cae95503e9ee8b8b08da256818cf5b42cc9195521629eafb122ae2bcaf91e21e9782bc51cf71ce3cc3cc738af22c24c9946c39d0307d27c46c73a2e1ee59af215533a584b2ad21ac5988f2063cc738892ba15e8d83998662491a761694ec918c91233cc32c7995f1325759913b554618ab17623cad8cf15d46c9797950c07996ea793f1568d8cf2762bc8189906739c4889f30ea88bc90f1661fc4f96f2be4fc81917073ae66792310f2166747392353c5e54317630c6992f4cc3cc7b8798d94ac5e4e714740c8b94317643d27)))))))
(k 7 23 0x3cc2565baaa53c4c96141c5795b25e2664ad0f09211332d174dc538b31b149c5d8c311734c19626c6790714e398b33dc0bb45c7339c7788b883a56a185447714a28c9184387789b266898a52bc44cb714e50c598998af24c6c8f726e53c44ccf19639c54c33d1326e9791e2261bc678c924e4dc34c9312327633c5d8a71ee32493a0e50c24ce71133ccab))))))
(br 98
(br 134
(br 148
(br 178
(k 7 19 0x13b1b630c598cf2663bc518d308b22e33229ea8a7e30c4ad4b2f2172ae8be8a7926999e60db10e959b12f24cd072b62bc1e8871269d9b11b11e41bd772561fcd59171326646453f2968789b93b29e3cc1fd510a62ac43d7113b39cc889d9062668b8664f34fc4ad430af09336c24cd328632c558e71234fc5457127c1ec34d1752d630db27630d27)
(br 202
(k 7 30 0x53d4b133216aeac241c8b879a5e76454da50798af53c73b621cea184fd0f20e658b0b727446c5c114f6244fd9116349c6c5c923e1ceb68beb024dc5dd33216b0927052104dc8ab25e0eac091f20e39c1e8593b24dcc389f3922e48c9c13225fcde92b4eccc979)
(k 8 31 0xaf0da1de4bc858e7574549430ba25641c85a7e19651873a966e44fc9305a1de272738b319658c698cf13f4bcbc89194341c85afa05d20ea8b5a1515b4196699475759d14f27e29e9894b14e4ac2e9ad43c262738cb20e764da9192165cc5c9c92ae26ae267453c449cd6049f8292f26c452853c7533a24cbe98903c94f4c5a910f52c2c94705fc98a1e3c8f30ea1657111226252c1d4674dcb6843c791e69784fa162da2e2a7a2e2a49c89790f0af4cc858d319652db15742da9c8ba70455cb6b226b5c50ab84f1315b4e720e2cca190b49c2a27383b8c88755b49188311e4dc449e62cc7796f16352c879272168f8c08a199b126a897124e6453b2c2352604574a526652c8782b6a3981584ae9b119650c9790b20e28e879370a94fd7d1917141e85905aafa4f8aeaf22640f59d045d6320e4c4795c48f8c89814eda5)))
(br 162
(br 46
(k 8 20 0x1264186719653c4ece71331442763c94e27614e73932196af84199e30239d170409521135948390b37236c95912042528a70e7264b893e14f1362bc36ac6204d4820c994ac54493302294c30af1966a4ac89f2f24645284b8f2124c088916455c9997327e57c9d893ac25c4c09512624dc4ec5cc978b99eeb88b32164dd2b1892b26e5191dc05e8b9790822e44088912b2aeb0865b420795846797929c4bcb09ce3625c4bc9862561964fd7534a98844844a2ec08d88292e2184210791643724c84d4650f50cb08b8a761ee958e7052132cc89992b7446d53f1734bc39c878b0a760a4cc9131664bc1c5176e45ac91b422566188b91327e5cc4bd715e45445e59919626c3ba6e2c25e58102128e4ac7b92f2b660485895a669886e5512e21243c8cb16473422d37564f3026ae214ed08310b2224266b98389ce52cb895b6c4b080e255c95b7228eb994b3023629b8b3614adb9a56539)
(br 10
(k 5 19 0x27639c5490f13e29c5b99903225c2493112626622c085511e630c989172045293915e0941a851)
(br 156
(k 4 9 0xe24ddb90626a4c092b08236244931)
(k 8 25 0xa91a945c189190595e487971038a663028b97929e22e3b97129445ce70b4ae8164a530c378dc8a9af20fcaf9572ba4ec149a922e6641c8191520c45e44909407a38881184538990211ce5c4cc9811965645b87315e2687905c8c220c3996116e56457a8e3cc778812c219e3bc838562cc8788791e34ccb8e2102d482048b32c288738b229c51c698db35217c4098125c13b29d610cf5ac388a395e1cea795d1320a448d5917145c7916127c29c5495d19657cac844a2e26e898a8a364fc879571175e44dd4717f14655c8b92b49c1ce548c20c26545493308743c8991724e2bc9b9594ec6d1b12f222e4484111629c3097129421e959732365e4548aba4e2369f95f095a8eb0834d174dc165591dd6508b0b229c4d87f3520c4c08ab14623c4f83d0da1a826e45947276574ac8a721e1bc61826ebc8da8b88b90f08236ca39791deb889914ab284ac710d49892f23209493))))
(br 178
(k 0 0 0x0)
(br 202
(k 1 0 0x11f)
(br 152
(br 186
(k 7 22 0x50ce748ca89890ce34c6851b16e4649f8cf1ee49c978798cb564135d52166b40bad086795b604998790f330234c4f8cf2bab890b27e13e29c998990da1c4f702da46778d095d7541752f1525653b0c087989246c752660ec1e4a910e0ea389ad2bc5c4e69592161b4409261512b24cc7b848c9390f2b6c38ad9965ad470c19ce2ac698b31e69798113428e4bcac8b5134174990b431a6044d1965bc4cbaa2b62d45592f132174930cb42d7d)
(br 157
(k 6 16 0x4d9132462a2958af852296e6897a9e7b8ef2b642c6793721e5c4979135741e4a889325e4fc5494b464169a52662bab0959)
(br 192
(k 5 15 0x1fca98ea8d96134a4ccb889f2722bc369131264dc7790f)
(k 8 26 0x22c7b94739c3dc8793222c13c7939d8312f1dc13d591196ac2867394f2b2538918879965483cd591743123c88b28e0f29989f2165e4ac8ef24c4bc93a721860ce53861ae6196998721963dc7b0cb34c48c54d7327251c51d791962f29f8338ea564af153196a887b94f3422e24bc7b96f3422a58d3524cccc90b4ac5f40eacd94f54c5756f0f74bcaf90b0ce24e2a2b793951c54449ce71441b42d15319639c544990522e86596f09954419147123545990af1ce249796e414f0c226849a720a23a9a1575d52c212354449d472e624e2fa9f95f1b94aca595d754368452c2b685b4452566a4cc85c57321e4dcad94f2da14e5c4498511ce2ac79a5e2e6c8999073ae25b52302a5e419c6112b754548c4902c68ae92f24653c288612863a9590f72362a51955c19cda9b911b544b89596b45b44cd476941e4cc9391b9216ae9ad2a25843cd7d0795c44cda504a2a4a195912618c29c8587521ca5))))
(br 210
(k 0 0 0x0)
(br 64
(k 0 0 0x0)
(br 186
(k 2 1 0xa892b)
(br 156
(k 8 29 0x544d0aae4dca797f2a233c2bcc336a44c8392b0cb39c08ab695d4ec9f94b47c6e452da151c47d0f1172da6255f08b8e253ca595f16eb881329d9a13022763aa5644c6857f19e574a3b1a0b406192b47c712baa899138a6c4c08f72d657c879715f445ca891f25657cbe87717151d331171865445a947312604c89592ba5f453d3354c266a98c35842ac2bcc31662be3b91f0a19b60b422a7638aac92b2269389583f8ba5b45b5172be52cad8a995f29647c8bb4251dd50d303b96d5c48394f11e28ca3867932388890d315e1e6739d907b9cebeb621ee8f8d8b122bad4847d9d5652f1712e6164c396d31208abe95f2b22263cc6d8a74bc30c65a3e6a4c88448ea15745c9d973071684be8a9abe2e2a39516e41641171c44515c459a93224cc1644b04549c164732a22241141d1b11d41a8aeb6a1247915d0a9685d51332e20a85746991229c5989301a114164790c42248fb021e6604a5959584a5)
(k 6 17 0x9d95925e4fcdc94f0d348c8da0e83ac64ccac8daaba6a4c499912b3dc58cacb422a54703ca8ee296124e45cea90f))))))))))
(br 140
(br 135
(br 92
(k 4 7 0x9940c7b83e89934c2cd6912e0ee5186d)
(br 155
(k 7 20 0x9487923e55c9898927627632cbe9791844c4f717d2064ecdb15d72414f1d498a9acc8ae91e2bace851d4d27629e189b11ee4bc9991763433218b0a19e45ca993b25655c36d612521cca913b5a4535c103ea9a21cab93b5142dc23cdb1965a53d)
(br 206
(k 6 34 0x1f56916624d292ba6d4d29170c25e44c88914a6b43a9712764fcab94331a614e89c128e58cd099101daba58cc28730a50f4c6943584ba8f716947c8992f)
(br 180
(k 3 2 0x2ea7e5857d)
(br 48
(k 6 12 0x13653a9a3e87923c4d9a5072a6a3614e168a6afa21c1f426d4510e0b44d07d1b4528c321d1b39c2b8f72260e66995708f40c4c51f1456849905291e34d3d)
(br 12
(k 7 24 0x1a54ec9797d0aa4a4574a2b52479570229262b86225c3f88719931a6144a57d2c65e4ba89a03caba9498d25e2d4d29ad2ea4eca6a6216412e2b8da11e8b83ca7a131135c10a96e45286d802a9a07c9e8a510e51c7505297d4a4ae9330da34c4a51b15d4c426b221471d42d)
(k 8 26 0x658999ce50cab85725e2bc1ccd320627a8f850d4d28e8d8b8a5615d534be86d31a6944a4beb6240cc297528655d611710db4f4b09432564bcc297562c53499a262ea6353b1796843108f0f29380f99922e61461979276574c49611126546e4a68fa2fa0a9d53822954539231a029534a28511361ac6795d1061ce4c83c88a18887147133256b894507a21c2b8f71f42d5d514a23623c418a305a1cc528b52ba21c890794f446c6d2a40d48f251c4386d5f43e917276a29b530a0b4c884514f5c4e298d0ea03c9961ce4cd4f2ce51ca5a5255c8191328649c9791f322ae83caea2685c52f28a084a18e2ae2be9c13926f4c89a13125843a82d31a5d4a393b08719630cba8750ee479791345293d29a6e531)))))))
(br 149
(k 7 25 0x7b99623e818be98655c2b95127e5a44fa9a57c53d232762369388da8e2368f98739c3dc9790312f46da12e216b1ee2bc9786d23e29ce72ac47c7b96a0ee4ec8191b28e6988f95f3525c4bb87513e44c93a6645c11b5f4e72465c4b4a5215146c264228552525342a45d14a23647c795f45d56109488313e1b57d515310739230fa47d030d33dc4587b14644c8b8b71661b4b9)
(br 92
(k 6 19 0xa38cf1ee13673912738fa4f4309592a657c9391f22e1ec518ab0732b26785540c40c4d057a0639c558b71ee28c771632cc2246d)
(br 79
(k 8 25 0x398b21e8011120ec5a99b03d58c658e717f23cc68da8aa0a2b09292fa1632ea6d5b916a134751950e61f49493333658cba8da252b88288552ac32c8b847d031b64787314649c5797116e4a4206479ce0fa1cc225b151436cf71660ea14639c7d58c3dc899a608910645c750fa5d4a297d1b440c9193b08f29c1c92f22e3dcab91f15e1b6678b31a65f4659561881d42bb724a4a51030992ac47b9202a534ae93d2525f44382d33a0d40a44d07b1445296306d1cc1b640c7b91323e2e932548558558ea15c8b86d2c629c6c4392fa06258c368ba14d1f4b50831645283222609a838f71294bc9e92723e32c5286d2e20e569)
(k 8 23 0x6d86d83999648ce72ae2cc518af13b15e8187ba4e1ac3061bd1f10e24ca586724e2bcc30f71ec2dd13056d1b49c9d9632d252cab9232661591e43e8c2a9a1b5452522fa2d626ebc93329e8d95914f14541ca58ae29a898678e760c514f708711ec28c2aaea88a188180f9ce11ea8847a6eda98514d514ab91f38a6a42c95922e44d5d1b517d5648994d2c64ed7103091e9e819c9d8a799e50c65a064bc48cf723e1b6898bea6609a1c8419272522fa8f8f72262b8a2a7a98a4e4ec7b833a266145152322e5a44390723e674a192f0ea6341d53d2c6544d18a8ad6d0a8e20e45c948cf10725e53c89a361ccd3)))))
(br 148
(br 135
(br 105
(k 6 14 0x51c9b89593d4ec498a29de4c4528b63b92614eb085911226c5985290e3c824c8b94e658aba0e11213e3784f96a29c498438c6126988a32bc24c9d8b31de2bcb90870af45c1fca7106112498499863686586192617481)
(br 149
(k 7 19 0x16cb189314645c5390b27a1b6c391f02b9ce618398891861fc2c8830c32623e8a313e1d4cb0cb2cc2245f59d2ca4f48b89210e578249de2fa56c4d91728a1f4838ef2045c8439bb31e2cca589925e2ae39d3146c16e1744f9ce36cab92f17241c4c43e9de4f54d)
(k 8 26 0x4c45a91f13126e41d4f24e2fea28ef13745c21661a7a03c8b525e1fcf32a630c9993639c5190b2d4408ae8fa2945c4c307945c3a8379124e49989893d22e9b8a313e6740a42087d22e6742c979112a2996123266738c341c1466584ba0e8d8618498872dcef08db2a61d1f11b11f26e2e47784114a2a44b86f27a4996624e6789e25e2d45851b4ec27c738c320e3bcaf09ea462ce73839d0727a26cc30cf2cc39d4f26e42c26c1e473092294478af0b26594e0f307723c4c92f0cf5c4a28a5574c899d01e47d4c54d09926ebe84dcdb2d4574890b09b626e79aca29e738a713742c36c5986da3647cb08af14e77891a0e1268b83bd4f10e20e4c94530c1866d94b21657452d1725e372989454f557)))
(br 133
(k 6 16 0x3b855a3e458399462cc33cc322e1d4838a788332c8d85155734cab99e26e9f85ba4e4bc22c9f26613e698a914626c558cb3cc34cabae20d34ac9711f09f27a6792f12e5c4a29071864ad3b)
(br 131
(k 7 20 0x32abe8a39372c6578a30958c32d657a4624a6e578e70e62ac5485590212c3f9961b1674ca9692a25843a99113415e959232dc28a9993e1a628c9f8672ae0fc2689f3bc256b6851d6d46c5f433a8a0b212c3794739c9789f1dc1d49c89193e50d4f09199622c9f87312e61cca9430ce4f473a760a329c4c92315e25c4784b0af27c48cb71568f88d8d32726788d89f9ce6d89c8db28646d27)
(k 8 29 0x5cd1f2dc1869585b8b547c57847cf357447c8f06b0f42e97915f4cc4ad43025a56538b1a467386192e1861e6958b218647c3d8990ba294538ea0b72bca3073a566d82625b9e6a785b9662d61161ec53c530935145192b26626497899a6252c574e73cc538db14f25c22cb328677810e49a5625ea78b313650c618b534c5845b51f51c34c3388b0ee50c55c9312b52c9992712339c479632361024d8ab16e2cc22c4995e204a692f0b9514ef14526c5b8c330e2ae7386b17346c9993f12b52c53c3bd7323c3bc618e747c46cb30af58c322578e749c24c19ce750cf316d28e28e4ad3d1566444f94323e49cb18b357d170f31a65b5370798b9a628f851a76584539470f339c45d4315e26cb893926e34c9e88333c4ac27a5789eade356a591b28e60448d1f2be8b895a6236c46cb194e15e5c4d311f1cc9b9331461fccb))))
(br 152
(br 38
(br 190
(k 8 30 0x14f0e7236246a79e615e208b90b94ac558a3a3e23e678772c25ccbb9632ce1451b04653c9396f286104258391a62664d85795123e53d2b11b40c44d4710348d5314f1065e4b78f75c42bc26641aa647c89abe1833cd5914719c49c29c20cdb16653cc78538db166b98cf15e34c8196f46ca383ca2623e378418da2052f08fa0621c3d8cf0ee29cb092b24e0e4289810812a49f11f08333c4d89311b32c6988f92e1367b87142c4cc4ca720d31324d88723e33c578a904dd2f13c938ee172c18618720f24bd2b0cb15e39d5f06f0f236817853d1b264a38b911e32ca712b1270eea392f1c41cc124811050f)
(br 34
(k 4 8 0x4fc879b926e21ea780e46993744d391233ccac8b9)
(k 8 22 0x7b87b95e5d43dc750f339c7784d99e2e42e442c4b9472a2a987ba268f81d5031e63b82ba858ea0b4ea9b53725e49c8aba2651c5c94549c1270ea59cb88ab1a632c59a06206ae9371de3dd2358407747c858f75549997920630e342b59e60419b62047b90b5547981da460ef6847d0978fa4d8512863a854ccc83e8eaaa8c4b8a604bc95d0aab123382d6339811022a5550b45543d2b640d4f0a718953c619531523123398119e4ccbc90b5151b1a10c3059a5e53c7ba364cc8585cae2aa8baa4e52c3dc85a461722aca2a069584c92f0724e4819791371023a8d308d8ba4d84d84db123bc408c3514554b58732062e4b08c32660e8265551e621c9995d48c23c5c94513628eb095f10230c9185e1365145cae2216b5947554b88b323e13c369750e2124169a112e20424cb8b0e4ccae8822ba5141cd711ee24ea391f53c174a28b510e7144c91b4ad0f)))
(br 162
(k 8 22 0x918e730214f054dc90b29a878658dc87d2168184794a5549c9361ee1968789990339c5c8ab1de49d2b053a0633c779552722986e4e70c09ce4d8534e711630c3e94f27e9582aaa99232ae2e9b912e19c8582a0c2574a19570fa36893a0615339ca78cb15250c3e8410f51b10f16e30cab92f24e25ccb8cf1de4ac9ea2603c95126654c3e90b19e2a4958999ce2ea3640c3e8c24bc0a97d1021e42883906a1c4169550958a6a661e5a929e40c32d711743794743c1753903eb52938b78a91b47705110f25e40ca394d2165c49c8a510f1c48988d94d2265c4ef1531e4bc8ba1531741a64ca4644c858871561f43d07214a1a8152c0aba4aca387d1b49303cd2321e1dc4f8c49524cc46d811741e4a504f9164cc9ea26372be8b8af20faae8266aeb724ac8987d1b4af)
(br 192
(br 137
(k 5 14 0x479962e4cb89716b2a657847a8e15e778a98da26443c930cb5f481861a3e0f640d37)
(k 8 32 0x40c13e33d0314d43c5348f0f354d1f14f32e2b639c2d84912e50c498cb04914c2b6879521ce33c698db196168548a22bc4ad030a93cc5ac9b95620658c4392b11650c408a31d41a825c499022aa9a0a652873895a663bc3bd4f14a2bc23caa8ea3dc5556f286a98998a929e5bc498ef21e9da3626e1ce878db19e19e9d8af14a236b586d0af2ac3f9032a64d8a68d28c2102be94f18f5545a9792ba2bcb59752ae26626657db32d643d3b11b40d6104dadeaaa3650ca98050da0f4a926e29e5cb8a1520a95f10b7546f53b0554813328db4a11b5556106790f29e5ac610fe2bd8d11f04422c4789913e0f47987f17c58c9996b1d42a5b51995e48180775cc53a364dca78b92c23086f16e27d5d14d2de694578050de0f44193b3422284087529a5842dd5513627c694455b4498fa0a5040aea3a83d19e4ec2ad5526e8d94f1de27d511374e442d710859723dc9c9791874dc9996f13658547))
(br 186
(k 0 0 0x0)
(br 220
(br 170
(k 7 19 0x9e9472ae5ec9d887a5647c9b9531565445311e3dc6595d55cb995f07a48d6f16b4ec47c8b2a614e9b85112f26c2bd4f0978ba2d4879268d83c82e87543d332a64ec978b0a6e6a44bd2b38a2dea786d8ab11e2043091f5345b82e8f324c2ac6b0598ba1d48346c3f97166c1364ac85a1e33c7b885a5e47ca88fa25e9c8174b926615eb7897a361ee5584d9961329b83bd5747d13)
(br 210
(k 7 20 0x574cb42d4d16155c2490324660c5cd1f12323e62489a7a27a47c932de1e699889af22ae4ec8991f4dc0f29191f2f227a89a8e2261e63cae22ae4f45847f1364bd0f0772ae3cc91b9227c16f43cb093714d42c27a79aa618630e81a8e21e5a8ea18614c3d2fa5c599)
(k 8 22 0x57a568d89f2262469b8ef24e30e7b824e91a06a38c6a9e19e8589196f4ec39da92e229a4ec5354f26e57c8d96143c53c44d03079a6e9d8a7a162366588d99739c48da903ca46b886994f27640cc1a1eae85f52b15111ea78b92de2164f891a1e256e4895a766a4a393747c5342d423c9b8f22648fa269c8e740c659372da3cc9594d1a633c778f72ae0b9574be96f2563bc738f747c999791035c423c9b92b1e49c827d5d2c625ea6855a6634c5749e94d2e2ab8bea563325c97926e8986d85c90311f4dc43a9a27a958a6a16172918ab8b929a44c9590b5c50f05cd8d2f239c1dd0f2d65f54d2a612e498aea3e5b44d866d5d4cc53497ade1ee959bd46dc5)))
(k 8 23 0x10f3324ac7b8cca3e46c26c5394f2162499118972442d71554264932665e4229ad189332024b32c48ea246b88451995f41252b1472642d4935b44dc938771ee4cca7a7221640cad8f716a206b69ad092114bc91b5841d4a5019cf720643c9b97926647c858ea264288452fa24d5d0670a224d3d0b88664995f42a9335541e93b08a294bc8750aba1eae8aaac2157574aaa722bc6850319946c46d6d15728e53c8791b6246653d5bc2a623c62537174998ab072114bc822aba5841757117d1848183e84542c43c3e91302242c5b42918d1842642d0994acbc9a92e20e4aeb6a0d41e85135a294a9))))))
(br 141
(k 0 0 0x0)
(br 158
(br 178
(br 34
(k 8 28 0x36216e899790e623c369891e654c8b9a12b22c245d7101886123c2dc991a624c368959522ac5656326e9182ad69116206b192b2a66851f0918698db0c341c45ce72ac47c7326638891ac211e878d321e52c93963042d896b0da56c839d538a7649983914e0c4249693121053701e8e6124594e41bc4784929433c4dc958b324e30c478e20745841ccc316e4cc49c1d43c564290ac93923cd08752568b8591e4246d490323e34cc393b26e54cae93314d13b58475042564c49172045640e247ae25848390f1612049596916947cb594f2f24dd47)
(br 92
(k 5 12 0x1e634c3096126648c7393b2565c48f8699792bab48a7)
(br 71
(k 6 19 0x564bc83ab62684b898b28a362918612c20af6c5370ab16609b19c9ba1e0e29c89f152264448b706733d2722e4dc9394329e2aea995915947c4dd692263a8a91020ea51c918525142f91624c5849b8890923c81d)
(k 8 22 0x23e48c7307322647c0c84dd1f5a447c791134e4a38b0a1e35221eb09912725e46451328e5c4571d42cad252a260e4308db16e39ca38ef03aa721649d89caa623e3094741c5844e55343c548510b42aca99391321644e489153654b884e4754cd2b09c8790c6d8969342184b8979082a283082253921e4ad370926445ba2e0e615e39c4386794622439c9721e51c528191d4498e23521842c83c8610b20c4a98ea24c8101a1371b6061585232c64ec0c9471023a95d23e5642ad6927226e0c42483d2d26445928a0a8b08448591cc1d08392322636c81956184a38819060c445cf30b207148c730388e687853854a6e24849d372f244c9c881979584cc9470ab45c2ac9b8820e6878ea08ba7258ca98d32c2d89a13224ac99853224266ac8659996c4188d887321e41cc3a728f839c9314e3c88189ba2e51c9191321e0c42095d2046d))))
(br 155
(k 7 27 0x514a8885b323ccaa8812ba47c959472465ac534a8a6612322d6115d2d62bd272ba57ca992f14a45c49c8b34a2265a4d32c65142a652a46272368d29792723a85b4a2a72958b5ac2d880b5852f21028b9a50da1d4ab91f2aa998b08b0a1645cccb2a20e4cdc112f23e54c95aa2dc8a88bc885ac2ca81da661444991728a0a883883a466249c8b0a1e5e46791f1ce2f28b82c97253959)
(br 24
(k 8 25 0x7529a8791e19e5592b12b08143d952725556122653c4c91723e4bc25e8983aa4647d5311311f41c555235440cb1123aa4620443d4d08110495855a3e2469d92f01cc9929e44aa645d6f10b24e43c8990325e53c5398522e4e4309c5082528a9823c7548ca696d0578a36643c8510dac88931324bd71057836a1eb085b5031e62648792748cab89196319e55c7325e2c29c91708144c8f94f6a46642903b1641b69786f12651cb68493325bc23c5294749d7917932a2aaa88a713248cb89720891025285285a2e44c8978e754545)
(br 162
(k 6 20 0x1022a236852b52554b891711e014069391266544486715251c168512f21844c92f0e249c8bb721e86586a2acac8b9)
(br 64
(k 6 18 0x1510cea88a530e898e72ba58444d3b041d6140c698ef12644d23095ac29385850742c48ca8aa6226978a89231a64bc99a9e2460ce3f8a923e44ca78b93124bd0f6e48b959)
(k 8 25 0x266a99870e701d8f340c1e50f23c698af0a224d23047a1e132899c51264ac85a5e1ce41c9c9572a643c35095aa6ca8ca88790311647a3e0ea2a49c93b1b4276b7a4e06d41c24681a3e3cc44cdb1230ea93895b0a2c233891a1624c738a92ac2d654c3992324e584878919511235856f2162a2d881d8b250cac8ea0925a4a185932a184acb8a0a89c99117129451d7907a264d089f0ea0ea559890896543695945c113206a88192d218453923132dc9720c265461434d6926434c95916206918af0a2154b90321b451c751b12a45a4490f216f041a4625687ae2615c53aa55cc49a56641962a633258cab2665acab94f2da5a5c50db0b4ea8e26a539171744534a9b822da614bc9230a9272b88b92be575911230af23ca510721643d611a110f24e575616540734bc9996157d516e445))))))
(k 8 21 0xd31e636c8988ba0e4fcab95515333c2bd231ee25653d5b12354455c8ba5e136938e71330a913e50c8911336c36da91861c46788b9ce18639c878ac92710e27c9da4628d071070c353c770b7a265a45195b1173cccb05d01c85d6c48905d1b63bd8106a1ce5288b89a0924d97107141d4523c0a39a6544ad8f72ae5f4e6b0261c838c0a9e4495d24e48c411230518739868391eb08b0a8a1fca795b43c68dab11e21e9785b1333dc6795d1663cc5186792b0af4cc478a99268984acaf11e564538c32be4fc438e732c4ac998a31323cc6790711e574771cc45c49c8f27626e3cc77a261513cc8b03b30c9590747c4ac5988b12e4bc32cf713733c4c8378ee49c4f8438f747c32ce710622e7987991f24c10e65ac236cab)))))))
(br 90
(br 140
(br 186
(k 8 24 0x83a562ecd28c328641c938af2c68d91f11e32c8790311f2ae262a793f21a32ca19ee2364bc8192727e50caf95d10e679792d245c5dd5303a95619e40d1b18f3bc6992f08912f544db11f4ac2ad5b0cb23e7b8bc97175427c9791e1b50d446c552c64ac4c84107a2ac3992605d2de54449a361cc174610292a4448352dc98a9a1ee0870b63aa761e56114b0939633bc8190721e47d3b062694e29952a650cdc95f22e5e497a6614e1331d41699e34c4ccdb2a203a98636c49a1a53c699a52a64cc9f9793bc47c478d32667b80b47b8cb2c22a47789a43836c4d196244b095653559)
(br 134
(k 8 30 0x36c32ad495928658cbf9474a443d5b286b899115947c548915747653b31213b0b585033aba61579382684d6841cd68832a647c753225e49f92b28624cd083530a5655107b8a39de41c949c51d56d15955c5289793730a3bca38a92ae48c4ec269a126e565510a51849582e22c69d9a11d4068b886ab682d12657cc884d286da86b495b6a55c4993326427633b1a7159d04fb52ea80c21344f92b2369d95f2a6614a19bd2ba2dcce893332ca8b6895a1e53c6793b13b49c8391b1e4919472ae295610cf18d4ec7d04784ed6323e3dc579a15442b2ae92b13e684bc84d392ca8ea0f4b08350610f7564e489f1263e83a9590b46b43094a1b1185d50a3882cc8a908a0a83bc751712369d8cb0673dca183a85a2a443c911260f21aa620ae84d6d4949332bc658659222629d84490e2a44983d2c21143e9952aedc85c47919647cca87d1220c5a5)
(br 182
(k 8 31 0xcf4ec6652b1514dca38a6ac21372e24ecb088734a51c8b9230ec4f8fa11f5447314d5e4b48dcaba332c29310a9a7634a9f94f3aa51d9d049976262cc84c58722e53d472d21765c498aa228e9b87baba3320a8164bc8bb4c59d23c3dc2a87d20e27c3dc9890734c6d8cf1762a44c95629ae28744d89a522e5e54d0c45445446134adc9990d4548a883a0f29b8110526841c84113225e3325442651f34a5e51b24e28e31a8da6220eb18544914dc23c9f174b48a8aba11e0831e4b49170220a42088f2959d05d11e2ecad91f1cc0c5611120731962c86591f20641c3b0ce5c4d096111b23e184478521a14c4618cf0732ecb88a8ac2209171d41844c47b91f17648c498a904a2648b8820741c9562760622b85448936233c8f03211e2e8208c20c28185d8e62565589323e11e4f9690f22ab6a1371966d9570ab2ce7b85d9471866951f1715e40eadca6228e4785d99e2e28ba5220667559)
(br 166
(k 8 24 0x1472ce6942dc4bd475bc23d610352ac4bca88fa5e44983e9ee19623d290cb08f4ecb390322434c679030593ddc511333cbb49cb1a0643c2acdb13e5e4a88ef16e24c978979472b2b98f725266446ccb0f71de1eea1a56188b192b21e3dc949470571e43989db6a1864784799625e51ca887d13ebc84ec3140c265312d2578dc929316634ac9692b66455711b1de2ecca92925e27c9d87784ecab0764a46f0ae2c62e8622365b877a561315e5d528e564b4a3e07910333d271565445792f1de58c7b8db1a66646583ea5615e39b0a2562c24993b147544c2869ab240c8f8959566a453d292ae2ae32ca191f206cc849d0f252565c516728e28e40daf13e264d498b12247c948ab69537)
(k 7 20 0x4f8daa8e7b8a8a2630c5d8911672c659c47a523dd7329e44cce947286878a399e13e9382eccb47c8b84c51f15e778438a726e81854c9ba1e11e7b86c53734c23d510cb122559471373bd59097a624dcc49131236e4184450624a493aae1de2b2ca87d022664c49b938a58585)))))
(br 134
(br 148
(br 192
(k 7 27 0x879734eca7ac20ea9b9995741e844b9a7243f80535a2c21fd8d13b54439c6995116452cab18d644545c135250c5745446d8fa50cbea6226e52c6d4897144dd7910f286d2844a7208387d0894e4574bb0623a89cb5a34c8b8a91265f5b507d2045746103a5bcab83d06a1156d036db51d571)
(k 8 26 0x2a23a97d39c678d33aa08f39c6193f21649c69af269452841d510fa5c49f9ad14a578cb23eda87555d6a4ab8225b1654c88544c4b6a694b8a7607517d0f339c4d14a3528f9ad3126548597917975429ccb6d46c5a517d644ab92709c9d56d4d295b4ec59076442c890fa5755134a5e5b53aa0f4559c528e55c9992f352655b93822fa49c1e58d1120f43e81b621e998f252c43c7ba562683ca4e2dc448a51021f418c0a8c22a41f5070a78f21146597720e49c528815f4136b88772b659c27eb19ce23cbb887b0e2dc53ccf06141c07a659521e641cab0f721e938620f25749db7209aa1b2ab084ec658574a789a28c5d9ce33c6997924e171574308a9332878a51232d6ea9a56d46d50b2e655cb08454c439db91d49786124e6246655f32a55cbc9a934a161634d499934a112a89172164bd731514dc062a8b5a0743523c86a1511d5710352a2be80a87a0f2228b8b8a2a29c91f1a56456d))
(br 202
(k 0 0 0x0)
(br 24
(k 0 0 0x0)
(br 34
(k 6 18 0x4d03a1641491f0c32621345d91e1045f46110b22e659791615445f55927606a42c9591f21e45c798292b2544a509b14414c810ea05420581)
(br 10
(k 7 16 0x5d42c9571962bc9d93914e5b4128350a21f4d69612b23025c4a896b11f644a386d8f718629e264e70e723c5d88792b32c16ccf4c42bc5388328614e7384d99623d7518128e5456113325e33d7909196d6253713b42c33232c4956475)
(br 152
(br 73
(k 6 23 0xa25cc3caea2ac8994f25e3bcc086716e156b989a264578a504a0a2dc8288ab6942ac830cb23c2453b03a0f44087d)
(br 171
(k 5 14 0x8326651ce28732a633c93893ab248c32ce71a644c3e9b9)
(br 190
(k 6 18 0x4e4958a393343c8990b1de34c19ca713e1fc878269366589713e3bc9792711e53c3d92237210e2695e1ce5585799e1271e44191b0e730c8993234a40825)
(k 8 26 0x246aeb1e1751d53b1a60f7246dc9ce0ea6584125611e32c30eba9ce032578a78fa54ca58a52725cd71029b72d28ba824a4e39c519531324e4308a392f2b248c519532165cc579395c45482506a2e23e9d534a4d8af8dca5649c9194b26e2e2b99d53225e4ba95908f0741d49b1991f4b083d5b424646c859371754ecea9530c23a83ab3a3729c9512c2695890911532462a2b094725e2ea938245757543bccf226122b68b99613dc753721f4859a56841d4958cb0ee2dcc49131ee2ea8793734ac0a46a8a8e4e4b893f25e49c9586d5512966d8ab0af44c5d9331a633c39cf721611e5d49f8af26644c859962a448d590a38ea29c9583a97634c1d4af0cb4cc32d793aa33d0f0bc8ea46c87a6e2166757309da4643c578912f26449b8a96041e44889b6958d07515d0ee52cc898910f27e46cc894b6349b9ce296bc9a914753c4bc91aea13f2723a95e1ee43c9b8af60443ccf2e615eac933216695c5))))
(k 8 25 0x53d2b27658c25e679510774ed1306db4293897a3e23eac8998bb45c2a2958bea3e1e4a51a151c11f544c0adad68979332562aa5651f24e6c4b883a9b15b46059d08b8eac6867b5a09799e269715f4a3b8a19e4acce98d24e60c999476a44ad6104cca57645923e4895b28e28c67953152094249270a52a244c9391f0de18c3b9c50e7094ea9b912616c890294b88b25649164408887ac22a24c8358a213454c4ad711913cc4bd3728e2ac4c852b521042aa999612a239c584a8a8e1ce8f826b3a2a2ac87f2257d0fac2841d2b3523bc8b867a3e49c87)))))))
(br 148
(br 210
(k 8 21 0x50c8d9071369f94b266322c08adac22ec20e8fa8620e4dd23594302b29b125edc8d6a8e20e5b4a58592f247cccafa2fa988b685d99127e51d072f24bd8d13745c54c8b8a3adab484fc23d6141c8797d2965a5710b6b024cc9f94b3520c444a165ecc7a66664a39690622aeb68c0a8621e449952d64fc9396525e6c41f41ce8d90b21e1dd1f13f286b0b222b647d1708fada1b698a6ea68cc81dd312166585925e0754c5791126c44f8f329651cd798b2b62c69b96522e5c55d)
(br 176
(k 7 21 0x59c2bd2713124659439c4c4cb53cc38932964dc41cb1aae2ec41ca995712669a9a53c39c8706a2ec3596f2ae24ca993326e4e4ada563162ec6992b4ed0f1272ac1dca3ada2667994315e57c539792b6da93f2566e4b98892a653db543cb286b24e33c838bb1634cc4c53b073a5633d430a792b2da5349da6241dd50e723c3dc83a8e3cd1b)
(br 182
(k 8 25 0x8b88fa7e4ec438bb2fab292f28e4e49395d2d248c9b90b2a26d446c276838e75949c92716545c61d4716550c11e545071fcae8beb2a22e9b92f03d3028591217d595791172f24e4aeae211e1068d9432f22165d8b2a9a5a4ae93928e3cc6792f095a367b92714d28e50c9b96925e8b82461fc9daca574ca987544d49372d251c9c83cd651376d5173aa4bd1f1644dd311650a930229c60432d9114e5fd510ee4bcd4a3e4c44c49b26e2a216e4c81d06a0441499930223e5484194a0b2919373525a52b28e0fa9c87392f1e65e49b96927251c9188f09b943164a397925e5a50713949c39c32d071ee8f8ea27e50c50d9132a4bca390b26e5a5170545457d2e6a689f8ee6bc3e9a913632cbc8a890b4c45356711f49c5455d13f54c15142d1f1cea788d9953229d88d95d57c8b96924651c9c847d172ae4c5810c8923594645672a6744b594f32a7041496912307d4ec1cd0b11e46d511565e4a392f41db9)
(br 190
(k 8 28 0x1514c41a8cf30ec786b24e2ba5c4ad95124e53ce71a947cb99b127241cb483130223eb2844a860142363c9bd15e49c8f95d3620c4b29993025a41109f09a148499024dc4c4a50896546a48f9955e423e25c2d8e713e4088f91223c5c47994725e29e95a3615b6547b9272d266cb292f29443d3709f272d88b284a14456c8392b26261cb89392d24bd43081184595791646045944499529a174b893964443d37049a1e7b92311e3cca184ac9b1563cc9c92726e73843cf32563dc5592347c99)
(k 8 24 0x9f8d899727e29cb8af2644a9a1e6541ceb191b2e25a4a893928e83841d6528e4e5331e6236918b193142c49d4313945c32ca696509f26210b1b69b97143c47af221e8d8a59762967394710f3cc4dc93a464e48b94353c169286b28ab644c09510ee41c43d1b2966a4ae887a6e29a9793928e09e29d312468f841d651ce3ccb48db24651c9ca7609f873a3634c79aca1128b8b1a1e6f455c87b022b63dd510db2ac165711632e653533262c893724630285887a760a49ca5621e61c9f95328e988aea96704a89b1062604859172be4e4b48892e6da82c6a696f1a63ccaba564cca89690d642c6593911e5e45e50704fd2b26242c79a9a604b497159c93b221b120e4e4b49516d53732a25e42cc49b1052224839392a25a4ca92b4ed8d)))))
(br 152
(br 186
(k 8 25 0x1865844da1e1222944c8a78ea4ecb08a917121c3b92f1dc612f242c3505206a208510bb20418c53c2b1d407514d3b58448c739632c25443a9430bc082d087ace83b92f12622c5497d1331e4698551324d8beb8a14f244b197d1745e4adb1215748c53c3b97f4ec9389d99e7148f84db4214f174aeae617342c8f891ae233d7d10b376a88a789323e1e447a5e093244478870cb26ca906d93b20c3b87511e4c84389dac6b086588f07526cbb1351b04ca46c0833c4bd4723e46c8f40c28eb096b4ac26c244738cf06a308b59231d41d50302ed6f46c548931dc11e3a902246b09562165f54d)
(br 170
(k 8 18 0x559ee36ca39570db2bc5388f99634c3dd370f743c43c1dd1f65c26c678899964784d9de19d4ecaf87310e2acb8959136266a68a89b612e678a75842dc97891a1ea78a987b95629c8f94f21e958e707791e29c244f70831266d95321626c1dc85891953256be94d15665823c438478ee22c28922584e705db66858e7156122978ef0cb24c9b8a7a9a29e5b8995f42ed6b47c12611e2dccb1de1227389a55c1e94d2a425ea682e9064082e85c45d18c9795f14623c2b8cf10e2ac408fa2a253c9f8af1632462686da56246dc8511361b648ccb16b4dc47d4d05388f12e3184b8aa1964dade42c75075156d0ac2104c498724624cb5843b2e1b6a787b8d31ce4d8a905d5c45ed3719b53424d0b4ed1b)
(br 218
(k 8 20 0x14b44c9f8f757c978e71972c25d93f46c39d2716111ea383ba162f246d3707554b30e2bc244e72a2b684d98327691b1a296d488591b53c60457db92f248ca38aeaa68f89ba720ef1633dc85a36176b089f27251d7108114b46c85a562c61ce9f8ef4bc53ccb15e47c2455109948d1b0cb44c9b82ba8e20651d6116127c9c8658d19ce47c8190b4ac40c8f94f1ce21c815f41d41d51315332c32d0b0cf40c4ac85a3e0994ac5d93939cab09193b46ca78bb0b742cc08cf20647c5bd4717d24647c9790b2042652b2724dd0f19b23e5bc3e88f8e623c6986da0651c46d612760cb1dc1dc97a364ac4da1e1b657d0b0e711357c859392ac46c579532562ec658d31b63dc858911561cc4c88124d4d)
(k 7 21 0x10323632c1762943c8990fa8d88f2063b92326e23e4f94714d2064bd0f0530824cca68a927e33c9b90f17d6044fac21034bca386751b28e604a593343ca69361de48c9996749c42cb09532b648ca184f8b0a1e46c244bb1b654d4d1332466a4c69812fa43d9d10f30c30d4714708f5f4c690b312c381f4b09896053744c17443c352b24781d2e20441e85121614c398ab2441647516d286e48489522facc9810fa58579))))
(k 7 15 0x2d6978e729e4cc498cb22e4cca399d45c4cd132b613f3cd1f0a996323ec091348c11289aa2246b0a6e10f4dc8992323e95883b2249c33c1de99a262eca18e72a216f1dd1f25e226918244bb19e2dc9b8a62464eca688724e134978bb23e839e61ec5d90711629c9196126e0de678879ce1ce33c5b0e732c8923c32c6788f14e24c105171e64bc33d1f11739cab)))))
(br 82
(br 148
(br 178
(br 184
(k 7 19 0x32a29cd3164568839b62cc9f94308394327e2c91b22e3a83c98605933ad889b059114f710d1046a55d07f13f21c610cb4f441c32c1ad9f24610e5995105d26c618459b63c887aba2a417c611cc36c8f10d22e798438b33bc16579)
(br 58
(k 7 13 0x26e21c4d84196628cef0ef2b6618378a720e30d4303395e1128b9a607b10e27d0704fa0e8b8ada1e50c479961362cc698a71967b87b86c9de41c2d8bb15e34c7f3bc839b12724f49f85b1ee48c41c77a760fe5782da8643cdb)
(k 8 24 0x1391175e58132c548f325650c5e477a3e52c23c9ca7a1e63b89311b16c41c4118136c2724f4cc91b2c624c54b628784dcbcb024ac8f93b29636c9f92721e4f5c109ba0e49cd89391e643d611072da1ac4793710f36c58cc303b9636c53d0c33bca1847865a0e43cb18c327e6c83bd8147c8106c9de34c45ccb2461529d94310f47c48ca190f1264ec9591f1430e6d891230250cd88a70a64ec958bac888793b13d0d64cd1710758c47d2b0f350c1145d2da21eb09371172cc938879b61b143d1b1e42dcb5883a464cc46cdb1864dcae9870fea88b38b0a3627620e459332ba408b090f17429c8d9662da0c295a2e13647820459514bc9ee019cef2bca194b0de15e8f85b2244d8a71662041023bccc8872240c8f72ec5bc25c5794e50cdb0d314e26c519431761e69d88a27661829cd31763cc8b8c31240a43c8c226630c5391732c10f1e6449332562c94b27e50c549990c2704b0ab61124ec4786124d0d)))
(br 202
(br 58
(k 7 16 0x62cd8a2e1667798111b15c53caba6623e4184dcaf49c236b69b222e6045bdb12d227ca99612a2c787ba7615e3cc6708b1361165d8a318645d0713d2c64ec2b82ca0e2d2bc8878d61961d88334c544b486ca2e6049990721aa18478772761968385308f30c5bcef21e2bcdb)
(k 8 27 0x2164f46d87f28a5742992f24e4dc42d330ef22c1651f12b15c514878ef2fe0d51916d45c5e4a187e1ec1547711b16c578411a615c499162a2cc8c094545c22c0d1510045488c94505a4f4ae9171e46441d0cb2fe23c6f03d27a45c490cb15e41c59d172f223c4acf712647c7794e4481486d8b230824a1a2c210f5f51b089514b493d161574a18659a616632cc0a2e1667b8458a8a0e45cad10f36c1650d2040f45744bd9d27a5146c82a9195f4e088b1e4b688696312b46cb69c125e4f4810351968b8a7a3e0555841a926644bcb52095a1ab09692a25140d53d0af1964ed1909f0757118d1a65a442d1b16141c32c7996b25e52ca991f24e878b890f3728b8c69ee4ec1176059d27a112839692a2465451a923219c6c88915e0d62ccbb11e26e22e9e9e642c8faba468a196110f4f477825d172863bc810cb41c2cc8f2325e4c3))
(br 64
(k 7 18 0x1960cb30c20e6590f4cd6f05b4ec30c4788919c32d4309747c41c8f822a1a1044b8b71de5a48591606122c3b80d2da23411665a8a0742ab6a34a548d4a2e0cb26621e989871861ee3ba8a4343a98d08b4dc30cef020eb3943514cb45c45d1f0595758106107a7142a88712ece8c31365744536a0443a98d3b2074104aeac26c445d912da6c8ad)
(br 134
(k 5 16 0x6a43bcef19648c9b9161bc9790724e5b43384fc7715e32ca71e45c51723e2dac08c3)
(br 162
(k 8 23 0xa593b2a236c9882254f0448b2539331662a449829c614c45e43d3521b6988ef0ecd88a916622c7986f0523c8c315f45d1b24e0af19698898ace8788b8ef50c41d0b0176778832163dc8789760453c7916459820d81364619390a941c3093b1362485c4bc93115c6c83b28636c7990b4f4224224f320e47811e2c83d0f20ef2bc6591713343c1e45b1514ec548aece829c612da044e28353322bc1e8a9276dc8548ba24d190af14e23ca193313628c858611b222e43c4690732c32d191b12325e4a89312e23cc9e8d92561845485d11a5b8839760ce6d88b8a730c21e839431662346c92b0524c42e8a708a0886d8f32164bc878a72ba4ccb8a7624c73)
(k 7 24 0x17f5b51919652cbe91f0399ee3bcb189322c4ccf30f3232ad88ca861ee9b84d8b36343bd690f31244bc9b91f42c19d0f07921e618a1a0e29621e2b8878922c29d83ba3e1cca196920e468ae9192da22c6191e26e51ca1a2e21e06233865a0e1e4498878490f25a51f08b2346c9174f45b49e90f06d91e5391f0b22664ecccaba4484587798636c29c3395e3dc5753308f45d27))))))
(br 140
(br 57
(br 10
(k 6 19 0x43c8f1962c8d31ee39c378210ea489d503d0e44eca892b2623dd4512622e4683088b0fccc895ad22a40e845)
(br 220
(k 7 24 0x26c8f93714e2c6658ad13e23e488d32262dc54c99a0e1762ba919ee16e3dc6316328a4c56b0910e723658459aeab885c4999225847bb0a2de4c4898f720e2a6a292357c184931a11765c438a2e0614c48b8b71062348f991342d4844b3228a45ca91532622064c53b22e6152b13122e262a289da3e3dd0f)
(k 8 22 0x1ee228db0a94cc30800cf74ac4f8c90998c25d84d9691593dc539990941e4ad0239ce18c4983f02248832c7922415a23c4489132a7b8ea033a561c45d85199227c11c9111a0e21288939c911063245d8ad1120343783f32a234228710ea27cf754422c8b93344c4dc6d8cb053ab28791f40c0b247cac9432de3dc9785a1734ed332da0fcb088d05150f1e44522e0b25648693734a45c489612663aa0e1864cc23c4517624c2dc8389f126318659ee0c21f82510e14e4489d91a25627d170e40b4158578cb18c4983f14f21c43cbb16d47c54c3c9ee23e8b86588a11e28c7513311645c5385d8964487a1312467b857a5e4ecd3)))
(br 134
(k 8 25 0x514a38db20e5ac978c32b248c95895b2a4cc4dc6253157c2f2a28293325b4b08af1260d5b913345c2b2624a791732a164c8971674699b52629d95b14347c21c9d95f332685510d88f245c4d9612245441d0998b24ecd69892e25645497d094d89712f20e4228716741d86328a4ac879776753324e5b40e230ac2196438a89860a75651704cc8bb3a3891e0f2cc8a91331046749192725e5855d0ab93325e3bc8795d674a29220f2685d503ac2830c71151244a7844a2e2da9897123e5f45d13723e3a815)
(br 29
(k 8 27 0x40cab94b10e4bc9b9610914ec549990f25a45d48d89111e738f750cbc864ace5cc4ed6d2261059d332b889f11b58421d851954dc39d45544236a8a562c245dd50659533dd310b69925751f2b608b0aa4fc8f20655d3d03aaa21ce438631222dc838bab723bcd284891e5a44cd3708f5648b95b27a56832c48cef20639c3a92f1b60ce2b45b8cb29ca1883986ce85394f15230c5791f6e56313312f53c9883a8c230cc197614e0f2c18412d64ecda9a52c21c44ed3313b30c4ec5f5511845148db422623a82a53b08f2cea89793125f4a9931047a7641c5ad3760cde843b3228aae898a7a47c10e989372c24ec5495d6945b4b78eadc91703aa62564a796922e4f4aeae205547)
(br 71
(k 8 25 0x11b0b64bc838f71664dc9123e0a42cc244c31ee568308912264bcc90c9224468738e20a95650f1592faa3805a999130ce5bc378c31643888d6144cc4cc592f2122a88a89920c6a789991a3dd4510e2b28b84b8a31b646c438ab8de4cc3f88315a22c451470a94cc378baa763dc4fc9e9475c4ca8b7b0a54c4cc3188924c5149e891aa224c8f98616e4389f9472762eac88b8b320e2d091f1ee8bb720ba922196a88ea4f4a28390b60a41664dca290f2363242d9470cece8f716e2c8af030abeb789313d45c4c4a903a23451c5508a0a8308f70ea22c449991312449791723e155d504f4910de1d4338b21fc22caf05249c0e999067174b484191a1430a46113d1865651708a24ca7)
(k 7 24 0xb6a764ac5d8c919d5c5511ee27e9194b2b625e998aeb4a5a4192ba90f2b6b09470870c6a985384a33a5486d90f28e4ed590ac8acabaa8b0a2be29c22ca3a6259cad8150e22be998acb2a2ce9d89d9661bd4513b30c266aca2e2be5453d)))))
(br 158
(br 133
(k 5 13 0x43a8a0ea658f327d331b922c256dca2e26248c3b94e2be8f821cb71e6a984098626e4983992e13e29cdb)
(br 71
(k 8 21 0x23e359030f616c9d89313e122998839b639c5985bc5ba4627639d3331247c93969262ba847d751de3780ce87a061cc7989996e6588789da260a330c438f315216d2358430c30cef1333cc2d879a9e36c818cb0f347c30cb08a943caf0618ce1ec658839b647ca7022ae23ccd496907111257857b42065a2e57a7222ebc891ac20b2148918db4fc48d310af0ce9788b8c3122204378611364fc658b313336d131030c3122878f306f1228b82ca6616e30c6da0e1b69786aa28998b88af226635230314bc65873a3e226b09391e6a888b82c9395146c8a9075184514911b624e47d0722c196818a39b623e799271de58445d0f11770537)
(br 57
(k 7 22 0x1372e23424dc4dd6908e10eb8ace6451729e2bc81a2e579031b69984d8b643c5694f18620c2dca70f324c18a46246146738cb26625657c9989713e5a51750c20e20c5ba4645c6c4b0a6e22e6589b95a0a8518f32062b46588d3642468b90f0de53c998db44c1e699af20e70e74ad454c422e698b71762b4a98db2cc2468382a94b2a22cc838fe29c81a3e0af0c426cd3146184568db16647c5b87126229d2f)
(k 8 18 0x91aca0c43ba1e51c48d5f10eb08a1891ac26452b0b2083ab2b29b954d4513e0f429862d4539c2c9872a69d81889f1865a495a0628a97853d454c4372a2aa213e4bc618db1963bcb31612665449892f1de898dc8310fe40d1f1452a249c22e4f9475e42a28188b9e64e477a3e58440d67057a2e51c9793b38229ca78db43c3cc8b8a8a0659a6e21e41c7783792724630c226919e62c2ac859a3e26e818b084132c64517204bc9313640e7584cc88792f54c89881a3e53c1142c9b2624b4937204579392f229c49))))
(br 152
(br 186
(k 8 23 0x15b2fe53d3b25e634ad82d9e65ac3cd510932665da361ce236538ad40cbc89d8a747c4ec9188d83a94e2d897aa223c3dd7d0f347caf88193b1e65982f2f251c150a78a792220cafa3643c40c7715a5e48f95d28e6c89d91f30c43c36440d3b2a24cd1b27e0b6a385690e57c3bc770f74bc4ec4fd1b47c4bd455bc206979872be3cc409472764cd2b0ef2be23e7392b2b62767b97927e51c8b0610de4bc087abe65a365388b2061ee9d865a3e5bc61a1621e24643c9db3aac8246a78931ee1dc6c891a668784cd3b1332b6a78b729651459c5b9455449f89d9333dc48d0b46cac9795841d4738458a93cd27)
(k 8 19 0x2eca391f09b23c5c4c190324e48c48a662da266b0ae61275b43089128e1cca7073ada0ea538792b442c8990f34625ebc8f34dc40c9990f56447c8990f2160f28d87988f2f2b0861b1a1d4d9085a7e50c8791f246266ad9272fa5643dcbe847d0b565370e72be276479b21ee9789ba9623617f4cdb92162266c873a0634c4892f1de1ce4d92754c14c6e4ad11f1dc3386c93649c7794b30d5d1b92e25e46744d9de4dc4ccf707393b28ece8ee2f2b689115b1714cc29ae62c2c09270f742c1dc4d94e4bd0d12f1267b8f742ca715e14e5b8b8ad60f729cdb1de2366c8c616ebc8e720602c8f65388f0590ee3796107926c13e658520b2408ab9711c44bd7921c18c18d731b24dc658e720699855cdb1ce3bd2715115f1528d88d8e74cc48d4724e24681849a162368794325e79855c79a8e18c818d92ba54c9192f44c40c779571b246c7389324642c50cf330d45))
(br 64
(k 5 15 0x4cc8311e16497822a5618c438d4a9e2764d8149661576a4771a145c164911b115238889)
(br 156
(k 8 24 0x4cc36c739131b2595270e747c59823d1f1b61d4af95332c4ecd304483d0aa5c43f8e76142096128a4ccf308691695822c8f25647d2309d8b34cc8f92710e1143a95f43c44c959610ea48c9790721e9b841c895145989b0af0f75cc8f2d22344b83515a1543a889aa62ca6cb62065b3a7b9d10aa5ccb69a915a21a4cdb11a147c47d0709734c23d471c444c6588697125e57cf72461962ed1f5741dc226d0aba47c4108928a674b99a929e50c1a969092154958b308226c468756040715c4a5a1a244c08892862349394f2b2364b489d95911354c20abac8826641c6999639cc69992da5a4dab62364209474dd1708390d34c8f8e709b91f4cca183ca565842348f2466589593b36c2094e083b629995127e48c458b308f2462c95d10744c5b8a792b1664fc6ca1e1b139d2708b0e24fd1f11f15423c7503fa560e2939b50e62769183d0aa0c5610591e4c3)
(br 34
(k 7 25 0x21584a1897126664585711b92cc698cb2b2594149170798831e49593714649cca90b186684f71de39c698af12e20c4380122e5444adc159441d9916d382184ca92f332e28308b20c35459d0978c249d79059084ac839cc9124711172164cc4d93725e70449b5205418981)
(k 8 27 0x22e658b254cac94725e0b27395127e2ca8983ba4ebc90f246104b992b0c657c1174cc069596a4978bcaca1740d49315148d710ac9961a932d47236196898971de0b24ccdb2162c2a88d31612cc0889b07224c790291710a64ac591260e4af0654b88c2544350221cc4796534261c1c8c32b20a42c98122e9d8b089b07e594189c516623c659593820842e9810821644904a2ca13745c3cd2324e2ca99b622dce09a10821b62489190b2664ad8106f22ebc854d512f2ab81ee799271742493b0bb02d1e62a4a78ba2dc1883f0de10ac244830c26cbb27e2bcd88b31714cc6989593315e41c9f92729e4dcf75944bd9906f2661a8584af12458449baa123256309990f2ce857842042548b88b222e4bd5912b0533cc7791305d1bc1aaa238815))))))))
(br 162
(br 70
(br 140
(k 8 22 0x6849e84592703148c0c52919933c9fb5221eab887a620e74a52b1692f27b91e4fc4390722e58c458f72562fa9b92920646c2e43151c184bb020d331ee4f4e092b714989892521b4388bb0c2dc9510790a736c36d2b13121e658539ee0ce778b312e2563b83cac62ec59014af23124a43c93f6a4184591994acab90328eea823d5113332d3b2c21b646c0fd470ee19e8989d96655c39cbb15753c54cf72b22769187396e0c63dc9308d8c24ac7b9232b22e43b830b3a7782e87311e1dc7b8b90c224c310e745cc9)
(br 158
(k 8 26 0x5c50f1ce2dc5d8978b234c362b3a2e0d49c8ab1264ecbd8878e63724e4e09471269485385906a5ec5ca5617229c9c97950c50c57a267540628b91332c58469a460e645c6588bace4a4d91b91b634cab93b0de0c46c8cf1de14e6589ca6e2ba9489490f2661646c9515e45c4659292ae5849d95159c22c2b93f49c6b0a316e14c8b879a0632cb30a71b945c4c86f0c21b62c82c8720ce89853aae2e232d3f2a24788584e4993128988b25253c939612a248d31)
(br 100
(k 4 7 0x1e633c8f21e4dc739231c453927)
(br 148
(k 7 26 0xb22cd0f4c4478b214cb3898aba1dd9d0beb522e8988de0fa498798e71ee258205311561f4548311662082c90616634d0b0611e626295a3621eb4873aa2095a36695810cb42d710f322ea186a50f2ae544c49230cb46d630519230d332ca5a6233ca891751c4acd4a0e0b228c4797621e2365792722e2ac85883ac614746ce71072ec4c4f30592b625873a8624d790d324646c54531216262498c0a5650c9d9722fa60539)
(br 131
(k 3 5 0x21e61c38b0a44c51d17)
(k 8 24 0x22e4bc226d4a56124338d911e48c7b89588b35256434d1724651cad869b4233cb08879ce38829c478a30929b8b21660e23988991e2569786f53c4dc89a4e0cf55c818d92e22bc97841136798cb05939d1b18151c42da910b49c9c84d95709b96e33c7724e1e6264f70721069996144c27eb587f2de52c5f53329e6a49390321648cb0a561b639c678cb1a62b66a455c992d648c858e711b5f4999e625ea39a10e726cb08164f722658497a562ba4bd396741e69992b0c22cc2b6999ee42c2bd0315b39c26c9599662451c4cd715843dc2f15d5e44cc6f0739ee104b59230e715e1798904f1a6a3a9e21610b32c7b89946c8188f29c0f70bc772062a4338e733d0f4c416632d0b2c255c9c869a4656ca88d927640c8988d99e49c43c3122ea18498ab0a21249392309b23ca19612ec14e2a51b10614e4dcaf05a25c6783c9a61e6b08a316626634c9b0a7124d494727223647847a2e1ce408249724ecef))))))
(br 62
(br 134
(br 178
(k 6 17 0xd89832e630eb68d30b25451b1729d94f10f3423649d97f156938b8b5224e8b88ba6e26eac8b093f13f49c2c8b90b9544ac86cb8234c6650f48c29c51c83ac2724ad8b93826c4c09371a64cc53d511ee43d2b)
(br 192
(k 5 14 0x105332c2879391794dc2c92b12b3644e53112b26e4c50b2b22c25642c8b926239d230f35440f4c9)
(br 202
(k 7 26 0x2dc958e2b89b22e273821052164e49a110757c878150822e441da90d91ce3cd2f12f13b21e6a4979a129656c20a3654c43d2b07957c31085a56dc895a4e1b20c45c88f45c5846cb125649b839cac8c96c51915b66466579)
(br 226
(k 7 27 0xf31dc9192f19641c9f93724e45c8d8a70794ac2bdd11730c4d08db199575472327044e5b10f30988f25e4798b3943694a9ae27240c9a12324e5331b156c4c4665793dc51cbcab22725c56d12b07932cab8c927e68467a162e24cc9193724e1362e2a3a627044bd2b14b4e449d59312204d9)
(k 8 24 0x8b09e16c33829072136b6842c7308323c6c45795908f544878672ae39c9cb0a1063786204265989032579992760a41c87110224c798e700a464584210b2324989c9312d282c9b20e620c238590ce4c8b68fe19e32ecb8cf11eb09c105e29cd4b7246c614ef1611346e51713b62458559132312148649b254429c5923216b6e5311e420c95947082204389312320145c421171564c4847392062a8999079862624bc8cb1ceb686c8b22a218c8395b21633ccc8cb0766988992b1a69c9460795c4798993921c4878188422e4bc85c43ba6621e678a71ce56db11856847b85c8f72ae74420871392084e09a134c2c82663cb7264851d711ee6859909dac29c818a324c4685511a1565cd)))))
(br 140
(k 7 20 0x5b8d31b630c1b64989d9de55d0f1561cc4ed2305b33264843d3b13b3bccf0771b693864a2e41c2624793b32a2cc699592662e49b8998e62ac33cc90db48c48d6314745c95a0612606d2b248c3f9262583f90657c9488722e2ac338cf1b6164649ee9987932a574c296128e684ac88b0a30b74cc539060a34a46716b33c276a391e2562c8135475a42a4679920cf46c479ee2066647b8cf2e412c479592ace7)
(br 152
(k 8 20 0x44c7909a724129292166a430cd90d95e4a8895b02147266b89522d69c90f29e0599331b256cb89e64dc65a361893cd2727217349c698cb1ee196ae87ba464cc97a2628e302799032e2106678b942c61cc0a561e6236a59de196236958f706e1dc978a92de4dc9394f27251ce70a90f2104d292303b252738d315c5b94719e28d7112f67448c0849b0bc8583b94f1cc5c497a722042362bca96045c87398125e67485a5687b8a1375ac6655d1864cc538ef139171172e2a1e46c46cd911b6a443cc0a9e40c5e453a5e10f2c65c4a7a36b08878d910b6e52b13711636ca389b8f24a4818a911e2ac5c96f39c5b43659949d4d)
(k 8 27 0x2461334ac2ad071a621e738838b2246b6aca226ae94f087b3ae289d99e26e33c256b2b3a8b829c8f3bc5b52f12b5342368785931e839b134657cc3843ca3b52a794b1eec08598ba21eca895a9a21eae8e0ad2236b8856ca3887ace61cb68592d283893296bc88397921eb18107675c14ad5110f4e416d53c6188f296779e62564ec6c87f11e4bc598cb19e3cc77a8627253c48d2b1475a4af94b19d43c32c6f27e8ba5210730ca68f302e9e68986999e0f3604d0a2e11e77844d3314e574a79172560e2d0a5e1ee55b0a0c31e69c8678e230a779431662c2ab8d91b639c9f9172362045c9c12f2939030db19d3dd0b))))
(br 54
(br 134
(k 8 24 0x13615e0965d84b99e1ce648ef08713c698391c426c8109716c136a38db2642e41e4af2dc2624584caa2ab82dc991562ec6d8d32fe0d44592617927e8b849916658388738cb2ac878ef06236c678c9106204610409363789d965091aa24cc8990b20e32c678ef1322a24e46789726c710721366983530c33c778cb099186738619a624c1a9460571e48c9b12a206224c770c228c399390920840887f07a22c6488306a538a88af2b2419390b60d430c931960f28b8761060886f0320e4324678c20e24081506215c248b914e2645d0679164c4184931ce45d81)
(k 8 23 0x1c4a92160e40c887332544618738c20e2106398ba0e22b829b024a53109b266379170230e71c4168052f243c338110e622c990a908e08c338cb0fe2ac648310ee22ca70711241dc2485708e13624c6588b1de45c8990726e4641893d32a4e4b086a324790710e701132c39c472069893b19245c810af16e33c558531de0b72649b0de4ac5d84ba663245648314e0d44597205b9162a48322e21c20ca70a759c29c970811165c819ca72643ccbc90f2c24c443c472321cc9c8cb1de1fc5d8c906a3b87789321e1ce21c458ce40c09a4098614ebc822c671e63bc5197334c42ccf0791021fc4f0e72ec9b1ac2ec45c8d90f30c998619de3dc30cdb07212669877aae1e6678409311a65c8339521bc20ca30518de81833d0322c25c43c5c9ce33c990db0f21244c8b929c4cc3dc9b18622c248352721ac538ab32d43))
(br 100
(k 7 21 0x20c23c23caf25c4d8a330a45a721ac1e9511c41a8590316a445d791723368c822c28c8f16655c711b23081056116c53849c2c9334346194322e21a33c8b96d1b25f4859a9186389a109b1b2c28312a23c8585391b254903)
(br 46
(br 93
(k 6 22 0x2a230c8b85914612e41c999631a64ac418cf22c3087f0831cc55d650772e4bc9590ef29ea888109723c1bc210b211e658564a392e578544ccae643ca58cb0f426d230833650d095a36518e23522e529)
(br 76
(k 8 17 0x1861ce3985708240c5c8af0670b6a79e629e6d8618a620c41d0f2064792908334c0e2478b90c344c9308319e5186d92b09e08e69883087ae29d89d98611b5e45b50722e43ca89ce40c9b07390730c8982bd1336c5cd2b08328c81826a160e669851972c284d8698ee0ce4583d0f21fc6c81d86721e1ceab8d336224c479065b851d1b30a13f48d0d14f3dcb3841a864dc93917085a1a5c4948859a64e41fd170f295834d2b40c4c43f8971862a43c88f20e1ee868cf43ca70838cf2be4187f11e0ae23c5451b2263dc67867aae0fe69841a0611e5ca8e3429d89d88f6c46a40f4e71ee36c1e40518b5a49d85943d19)
(br 83
(k 6 14 0xdb43c8f05b5fcb181ba8e15e9582307726c19c930c211e938298fe0b21a8ac91600299e398c31260fc8d85791e15c0fc590c612483)
(br 64
(k 7 21 0xcf30cb58419610eeb18b0a8e2bea78b094f0ee1845c94d34a5f4b49990e2798d296d2fa664c09a1266614b4b522a432c3bc8b09b39c338cf1a91dc5bcc30cf40c3cd0f1e6d483d03e19c7b8ef2ae694d09512c2624af94d05e33c3b96d18531095a526c517)
(k 8 24 0x24db91662d6869190422a40f8d905e03621a1cc0f89304623c2b95909e4183f01b9330ae25cb79656a4d88d32a2564b49e627623c679191866a485b0a0bc1dc8c8ce2684909711e11e4d88ca8e11e8782105e1486f1570830ee4b8632322cc5904193630c1e8370831cc46c350ce2a42c81e8671360bc2c86f23d4f0730798e66984d8618631263995e13c5484b0af15c518418c20ee28c549231ce658b302f0f330c83851cc34e48f07994f23c5184b96632c591130e61668d99e21a184b90b919e0fc6f08313612caf8cf14623d190738cb09e9995715e1bc798d309b33c85a1e3884983890f28e4784e48f166b88410a95e4e083c9652da704bc8a92324d9c13724e4afb0a6941899906a49c30965052104b489bada6a4bc8a93cc248b93024a517)))))
(br 178
(k 8 29 0x34286a4e14739c939a11de958b9b32102c48a9089a4e9c97d13d5a45855f12740c5a5370715645e49989eaa6624b493907329c4ed370592041e453ab28784dd0d24e28e9593f2b257cb48a90f31ac9d89b1562a44583789e704ab9a10ef4ac5d8e20de698991723622c8c38c2342a383796e4fd3d1b11372869cb3a10f5a48145c5c408b23d71176266b08e20ded083931234c538291321042645913701c53d20e8b90f1de47a721ee40cb308f16655837972332266b09022e21764599931234c9f95913286a461662764cd7124e4dcbc887a5628e2c8389a62e2cc9a112b2051b0816045842ac498970ee2e4478b313230c538b720ece9893026641c5710f2205510d48810d6264479231664edb128624c2083cae21325c8a93023bd29)
(br 190
(br 44
(k 6 17 0x25c5a43c91e0ee538e2264898bb3020345bc2886f0e6564af15c3cc1909918444cb90e711e2d8b321614e6c853a0623643c8190b2262ec7986304a41c4192b32c4c481)
(k 8 29 0x46cb724630c6596f0d64e4818e74ac2dc810e750c678ef42c658471664e4d48c32ae1c43dcd320639c678ef0d6216a1ac62e49b92711e1b64ac678cb1ee4dc7793951c10623d3113324c1c8c31021de2598129e3646595744c0a70963c9270ae0841842b8cb2060a4108390bc1bc810a29881113905e204398e20f234c6595f19e604c18af0e66183b89b3bc1c43088226689824c79057264204cb2a61c52b0712e50f033a52838418e721e10e9584c87784c88391e73b5254caf9590cb11643899a0628e678f220628823d471c451c81b421ce1c421071544545574644ac42c9492b04c90653c24c9b1668d86598343cc483911b2666984c90f30d3127212b4c5133cc464a392f166624148413a20de51ccc9232b6624a1b42704ac9510c22e4858816141c413c4c47130629c1c8d30a2a78cb1573dc399515e42045588313923c48c611660a45c9c12f2064bb))
(br 184
(br 194
(k 5 14 0x498378714ac932f28689e97201a558999520711bc4f2b222eab89791e1a64c8a7059256264b7)
(br 176
(k 3 5 0x2d695886a1653ccc957)
(br 158
(k 7 19 0x22e2cc41b8a3cc698bb1265cc548cb12b1962bc5d94b43c32d132f239c4f3cdc50ee4cc26d2b15244c598d919e34c4accb0de3888b90f4ec32d0b0af27648c698e714e32c34c65a0e55811e918b314e51dc52662ce988cf14721e97865a161568984797610423c5940c13b1ce33cb98e2068af0320c4b9)
(k 8 25 0x3dc24d332ae3896f0715e41c8b706c90b276868b2684ac9791c4f713229c478cf2ce1dc8d94729e2f24ac539812469981135214e2ca1a25e5e50712f2522bc819812e41c4412721a912b51c3bc698e74a49307944c4cd390e754c29d2f19e0ce0ee4c92b2667b80ce398f233d0b0998d31de32c558b915e22c931cec3843ccb1ce4cc81a861c712326467364136458790de2966193314430d81079272624288a71640f2338590ae32c378c33164ccc089195eb7a625a5c501c48590f0a9a3662c899a12fe23cb792f0de11ea38f22fe26c9587308354c558b948d3136245c83b8aea827221e0ee948f22e430837a5e3322889c86148cc085903dc9924c999a121648c7998119e3651b4c48b9072d2565c57342464a4558b319644c8b8989b242cb487989b0e267907714a9))))
(br 156
(k 6 19 0x15324e39cd48989a943c9b96914e5ac11eaea8e53c1c4b49372e629d2f169564958684cc8cb4f5b115941cc48b48b24a409581)
(br 152
(k 6 22 0x5e4549a121e34c658f712e1cc958458ef12e0c25b8f728e2a58115e33e3c84a57958c2564ca46102bb833a5e302a9824eb5923574c0b3214415248da925e66471047af20e4278d325632c578970de1cccc80a2ba26459)
(k 8 24 0x5799b61c57b06226b1841b0a6249193f021d610812b2278af11e25d9543412c498cf0ce0e437a321951c449d6155c27a8b92f2464359908cb62698a7019c418c7b5eac835ac60ae59a7a434565611e46541c8f310f25c5909ead24c897843d6b362584ac8d921a388515e457c2ec818794655103ca1e1045c92f1763cc0516921e464b999d3326a48593f29e2cc868738ef2322cc3b8db16e53c5387908121d6125e48d2b04cd950846787712e23cd4b02232232ce97f14f664d4836c46567126076c58b96c420c813a22cc85aba302958e0aa20c2bc8bc952948264979192665cca79372560716843c8d62b240b522f24bd670a21a15e4a793733c2d25e461014798bca5216547)))))))))))
(br 58
(br 186
(br 140
(br 134
(k 7 20 0x151176cba3629eb8aa22a2988a882a58cada763dc56ca18b31a647c67a5e0bb565270c345c5c4c900767790f19e46c564db6c43bd713225853b27e264311514ac1ee989171922e258c8b8c9674e70544bb39c4ad1f15129c938d322e918a8a364bc939074ecb08f7062324ae9232a647c4edb128645c57a662be624aebaa1bb4edb9)
(br 141
(k 7 22 0x97ae256c8fa9e362bc94f20ea893f16b4bc5ad6f28661c47d7924e58db51b1256d49890a1b62cc89d887b1e33c5697f31a05a6495b1a629a959232de5c4b6b221434eda114f2f250d6110f1ce5b49faba2d61bcf707313b1de3785da462e22e891ac22467b8a78c327ecc94d4c462c989871864acb397916f53c59849ccf50c50cf70e76642a2988af21e659b61230ec24698ac20a2d89430ee54c5456b23e4bd33)
(k 8 23 0x17908196663cabac2545592d24f44bdb510f47ccc85991748c2ec918e22463bc738af151584871331514ec8799927a4bc8b891166648939512b220645c4195f1de55d7121e52d5d0c905d5644c89d9b6a69712c643ce0a7a0e6d08cf2961929d95727e3dc9983586d98f2f22e2ac8acb424783b966266bf89da8611e8f873ac61696909d91e11edc9172ae4fcb49c12d6a68a59430479ce918d32763dcb4b22099ab2cd8d32465dc378990ae5bc39d6d0a25fd5102cc8f12e39d335843247b92334216687a4ea98189514ac1ce4ec8f95a2e25846597f27c4ec819762768794d4c403b9ce25ad65843392f2625745396f143564918db13234c36c658d32564c4a5857a467b827aa692f39d990d345c032568771962cc6983793e39c062538cb36c4f56908b18447d631234ad031030af3dc61891324ab)))
(br 152
(k 8 23 0x29e12226c3b8ad05e2b48f0ee2bc678f75750f0c314ca68938cb42c43c7394e2464588793221e978d91232ac02943ce89c524e4092f29a9596b0b092b10e624b893b196a38d92a257428e39c5d93655c3bd5109b2c6a7873a5617643c938ef50d231333dc15e9d90f3cc28e149511eeac90b15933c3dca1987276364778f31761769190b4bd0d13d2c233ca898129a364b58f30e62ac43c43cef36c858cb5e440c40c7392f21621e61ade8f830d5f2860cf57447cc329e409792e228640c3b99b2e26d95b0cb20647d0b15f059534a713328642c0edc738a5e49389a11a14ecd93b1de53c4189b5ac43cb58671ee0de859a13643dc77899a1e21ec395f18649cb594f312918a18f729e2469993f23e342a88b998f53432c6d8be0af6855517124656867a1611e33c578ef1ee6c92b5bc23e6244d0770a8b2eb592315a26cbc94e27e308d929e534408514bd1b)
(k 8 29 0x16d27618b50cab10766c2490f123664b489590f2f25949dac22d650d2706f19c06b48c2391f1e639cab1de5dc878ae156648838879073163cc4c8ab15e919332f253449d2f17947c8f1712a61e4d89a11530c4d384923e664938a9af28b811e575232eeb09d138a6544c94d3125e49792b2d658c48d1f22e11e1a68b8e71de32c959075c56f0c31561642895321e534b59332c65a4858b32f250c939b621e2469d9172d247d4716d60ce748c65877584c898b2ae16162cab8ef1669d89da3e24430d99103624a696906742c21ecdaa62a64fc3f96324e27c25d6f16616477a563165bd6b0b0a1e2a28f845a0642d4325e45c814f42769e84cd3b5842e29eaa62e2584879515dcb78d92f227a8f96d55419263c2e8db2e251c9d87154c23e10748c99ade63c64a7a4bc8f10220ea89272565a4b0a9e6048d959)))
(br 140
(k 0 0 0x0)
(br 141
(br 100
(k 0 0 0x0)
(br 163
(k 0 0 0x0)
(br 188
(k 6 20 0x9498f2e65dc6c8cf13341c8f95559414f4a5652e612ccab8a06653f4a5652ba654b79b16d4d296322652c4a52726e4bcd0951)
(br 161
(k 5 12 0x19e6ca9a49ce72661c4aaaca1ce659872ba47c819a1)
(br 109
(k 8 25 0x2a63cc4195f53c256aba661e453d5124619c6190b15a07d53ca5aca1514cc9796b1de5dc9f93720e73873b0e49c4ac94ada1ced88545332264bc4dcc78712daa794d2de224c39074ec86848c1e4a8a7643c53cb8a5e2aeb78779ce15614ccb17142d5511253486aba07719644d311de4ac5798729e30c83883112288604b790b0ee125551555344c4ab13344c9787d11241cb5987362d2816641d2925658c6789da4e252ae8949a64fca88712264dcaaacaca903)
(k 8 25 0x19b47c2cc39a5e56c3bd4f26643c9b8538ef1362cc618ab48c2bcf70a729e4fc6793716647c6198715644c9790f1eeb78174cf42c43ccb0dd94b12e28c3b8e717623cef23e4ad29033a621334c4a9a764bc9f937226d286188b19c28c7d24626c5cc910ef55ccc899a561ee9790f684c48b1a524fc9b8779130be1dc958830e726c8788920e6947b8971a6b589b94b25634cab9772da41c8993f2a249c9793b5bc1f4b29612ba5b54f3624087794f21639c8f9832ce34c7b91311241c9394b26e6949f93b206a690d023e9490f0c3204678e75ac8198933a574a895f26e5c4aaacaca89490745c3169491f0e248c9b89188f26e47c389134cd8f))))))
(br 202
(k 8 25 0x27618f5854d22e58cc09690838de52c9587b8971de408659662645187b12b0fe11c378ef16b12ca990f63c2bc839860de19621e9d8f72da2bd6b34c4ecf34a421e8699d57440d7108129a5c555023d0f2e207d4ccf720e49d0d2e65349e93f2d23b8a309b30c4796b1630ce578a78fe0fa9987390610665833a4e87a52574aaaca14481852d0d19640c9ea866d8b8a5e1534f455a1625236c9daa21652ae6d94d0fa6845c51723e0ab20653d3d1ee43c8b91f2f2b58a6a4e2a29b9812d28988789e8d3554ab855487a7a22ea99071ee40883a4e08143d6115304d55443d2712cb8847c314bc21e3bd3d1e63dc6990b25e9b849d0f36cb499d1b2604a8ab232229a1853d47c6d8f721662555226754c69c92ba664a893716f4ac27a9590f2864dcc69a52a219c3e95d29e565613620db4acb68ef2b253d7103ca9a1f4a18e71ee53c8f9912ba4dcd895349cc08d92d240cc9)
(br 178
(br 134
(k 8 22 0x1dc1dd3b07747c32c73a46082e483baba0ef0c2918971860af3bd331eebf89b891a66a98af48c5591f1ce32ce099121e29ea59612d6c78b593b5b43cd990a5ad621c73829dc148c9baa20af13e2ad233922c6c787998f2fe5ad5126e5e45ad994fc4ec4c8a71862768786f0599e634c619330613bd236cc0b6778e72ba52cb398f13b0f321e3b94b53c4196d15b41c1eeb196d20ea99790f71963bc8385b15e5bc7397f4dcdb17324629caf9371a645cab9333926645cc9195f3222253b50c29c5d8539ce41c296879b663c43d332863bca303fac632c478af1a65dc598ef296116798b58a22c69f8b593f19634c33ada256a184b9762ba438998a72ba3bc5db1e2c6bc89994b30c4b15d2864dcbc9332d62cc558f70670fa27c9b94336d27)
(br 148
(k 8 21 0x29e2f21e6698af27e8b93d53cb685da0e14629ccb5ac43ce70d31bc4ac8390e5c4266739562b69d83798630c69a9e6ecb688b99650c4f4a193b0bb54499a0e2664fc8bb4a3dc22ea793b3cc19683a6e21e5186996607f2b64f51f136224358c0b16544b8ac61462767b95618641c658ef0b228c559b291863caf1ce1dc4093b07f3ccbc8bb15622e50c30d07156b59371ee47d270c326653c48d6327e3bc938f715634c1962cc2cc9b10728c4c9c126663c6456348cc0a1e2d209730d0f5ac28637af224626e998c329a34cbc96b585b308799630cbc8b324e50c266918c32ba7387389da1e778879a62d6798960fa23c658a787f15e60432d8b24e19c9c859a766744ed331874dc5849390727a53c5d8b3196ada1e50cdb)
(br 158
(k 8 22 0x678971ce0492464ed610a653c8b95d0c247c4890215ebc93911f2da0b7a463bc6d907564a5b621e6c886110314749d611992da49d790290acac26186f28647c584671321842bd7943c43d3f23c39c8796d08f49c5396329e21ecc8992baad88f9875a415749c91ac21eca98d32762a66851f44c2bc41c8f17620e15e7991625c538b30408c92de8396133c204e712336c23cc394327e24eb097919c36281ac622615eac93b2d25e4d32ac5bc8397b1de4cc8986f0ce5844893f23cbb8d30a791eb688395658d232d21b63bc48d070ee2cc879674e5710e711341c554ef21e5c4598a72661568b8839135a45c45916d24e8fa562ba4e49996124e41c49d791031e634c4c94715936d0f25644d37)
(k 8 18 0x47c9d91e104ad9532e223eaa8aca86246b188b8ce8cea3e5ac6dab29b883891a2e9583568393748d610990658db19e3894d2ac0b581092266b08ae91754c34cc30710ee1f4cc8530f26a4488ad06f45c8f91e0ecaa2168b22561869195d23e245b50a3a6645cda91f1375ac8944c34c559b111306f2de51d172b236c77096544b8841d232feb088f91328c28c7313733d6d0ef4cc9591328e4fc5988b584256b0aae50c584d914e39c4c95d23e45d27))))
(br 134
(k 7 20 0x1134bc99865ab25844bd2b06f264584db16b644a88a883e8eec898919e1e4379731a122483a3e23e2652f29e12f1f53307d58465cc49a16042d6c896150c30d591b69d83e8890738fa06237867aba21ca982255d32422581089565a11960ba264591a11c517)
(br 149
(k 6 14 0x13321645d232ac2acc91235b41f45d0c953c48d3713d1566d836d132863bc8792323e45c2928e0238ce14889b3654ca199923e6448b902276b885590f1863bc6c8af1ce4bc4c91f2a629d31)
(br 168
(k 6 13 0x5bc9b93341c4dd310db2666792f2de988979374e44ccf70d325e91891a0e05277865865ade4dc9997928e47a2607d19b4cca38568ef27a4bd3126e898e762c665430cb27653d71)
(br 64
(k 6 18 0x4c47b88b0ce5b4a18a99de48c69a261ee3bcaca6e34a838b58b98fa30c4490747c584e72d227aa7843c7d4bc8b8d9)
(k 8 23 0x919791076e5533a2704ad9a11715641fd6113b21ec39311233dc69898aae2b245d6304ba3e858859712c22bc47d3109639c6d88fa7655847d5d21e55c7b8ef0db1de42cb598641c5754711f50ca79171535e451c47cab4cc69a2616f3323dc69883a7e0be8f93b2c653ca9a2650cac8d922ea696913119e45c8394314e2a6879231de3dc4c51f16953453c989ce36485a5e08fa1e15a4ed130a732c77a620acad642c9fa62c48aea4653c449070cf1b232c7790f29e61d611ce5a4bc9174dc32c48ce70d333c7995b1762cca196b1b23dc3cd1f29e43c77834c7b89720e1f467933192132c09612ac5351f0ba8989192f1ce0bc658d930243c48d1f16d0fa438a9a9a23e6491e2d648c9791f0cb1ceb795929e988ac923087a62b5873992246ae889a5e9b88984c95e15e878cb27650c5395936d39))))))))))
(br 46
(k 8 29 0x185b921e2e2c082e50f1fc4ad372860ae03fa62a6885ae218c6793b12622497a668982792b0f71e639d4f47c32e4acb996b2be684612a24bc9d95956c57c5d83d25619c616045789713e4e4cc819092224368710f25a42e55107d4bcac840ad6c3851c5c54f31e32cb595743c7394326e5448f8c0a1622489a4615146ca988d9332d60ce4087f1843cc7911b29e4788993e4e4448a3951236564738cf27656ca790b4dc8b13341c47cc309f26647d1708f2c218979)
(br 190
(k 7 20 0x25e1ee4cd232be8591324c91a66216b78712565ac2de998e733c2666c9de05346c73947116578998cb15a48ca390b47c978184498d9534a38ad2468788f8f70db22cc78b8ae63326792f07b2464bcd91de2bc73a9e21eaca621164489198641cca979)
(br 139
(k 6 23 0x559ee2ac225376047d0920b45687908f1569592319e4f4c49596449baa64bd390da184388b93820ab17230959332b8899af20a45ccc892b1964eca587114f574ab98d0922248f9376540b4acb423224091b)
(br 97
(k 5 18 0x8faa623c9d9472b227ab795b1135c447dc50811b45695111f2ac3e90b24646c44d81)
(br 188
(k 4 9 0x235130da1c4a69590ad54c4cd0f10b5844bd37)
(br 135
(k 7 27 0x2e4bd96115e27c4b8490f26446c83f93728ea78db4c463d7506222436a989994e4b48a989b8c3a36224a99132d2a68b92765749e91a172d08b79535640b911e44c8da6256cc7a9a262a39532ba564b4889342148859b925654c9e96134233c1512b654030a9a8d86d0e257ca39134c4ca9532b2b889895b2760fab891b1b25ad231992724ecba9853a2624b49593826849e9954bc5842d)
(k 8 24 0x19e8f86e4c0a3639cc78db332236b788f93724cbd85105c9264586713632c5d56f0b8b72a784d9b28d91a0b59268d9991c42054713e2b53114f65434c46c08e9897b4cca89de33c4cd0b09ba7a2b4448392de5b46796947c4ccf72a6266a7a265641768d92b0b8a6689a5e0cb1374f51311e1e64dd1b1ce47cac88948c54c99a7214d0ae468d319e3bc559990ae91f13648ccc9613cc958ef1ce988a7824d5d2562bea79513cc2c8cb1b626e91846b128d855d6b51c2acc911f07791f4ad4d2721e6a8877a8e226b88959ce4bc9195919299844d312c25a46c98127cca8fa1164ac1392ad3324650ca996f44c8f8918fa46d07))))))))))))))
(br 152
(br 108
(br 98
(br 40
(br 81
(k 6 22 0x778ee3bd1b05d42c868d72aa1c41e9030992a4598bb0a92ac1f4c70aa0770f326461a364348989f93618e8590a18e3a8a087521230c3e8ca2bc2266b8ef21a27c2645d18642c398550ca1d4bf0ab4f4214cb)
(br 46
(k 6 26 0x10f0933bc2f92f0143f92b2e2799092162524f8f710b35c0ecbf28a0f489903264388cb0b718639c3a8790e28685b8c31962fc2d0ca2ec598af)
(br 73
(k 6 18 0x1e65f4368278f2214b70de4d8b319627c578bb0772ac1a8bf0454f43284c8b30992ac848790fa2bc5f8e218e3a8c3)
(br 58
(k 3 6 0x2ac2595709e5041c86f)
(k 8 37 0xab2146586111b21e50c899472060b43f84506d2a44f8429864d81ccb71ac2a8574451863c8428ca08da1e4c8fa0d70f285826cb743c3bd1319b46c214650fa7986183e93650c3990313e5f83d03b84d46ca390f21a4a4128ab8370e626c8515731c992160d4b709e0f42a8652861b4548a68fa28e4f855a062364384f99618609c8d83507a1543297e41823632c6b84921a1fc22936308c30f610a0d4798a92ac2ac9f10f4f431c6b0b72fc1e82d0aa1941507d0bf96e27c990ca08528246cc693630c3e92b0f251cb697521a0b4548271845f83d6b42064c8530d61ec6583507a134328a90da23e16e8787f10e2066b90b0ab3cc424328ee15477afa1f41ec7904d96e39cc327a13e5f89623eac8390bf1562a4da95128a554ba8cb10a27c21e308c720618ea786b0a92fc264791debe8c30fa918558f31c42124d91b2ec0b73ccb59590e61bc3f8bf20627c9b0f231c5d8cb1de20c168452cc27caf)))))
(br 48
(br 82
(k 8 25 0x11325615289aa6504958d62169794f1134ec438479de30c538e720622642c6194f47c3dc3711350c1ee8990348c1944793b51c4bc1b8a70a947ca792331c57c2dcf31de42c9193b2868d8ba87ba8e8480dd0b2461368992f1a347c84833a765d89b94f10e212b08b6a361323593314e236618bb0fe878878d093b29246cbaae621cbb96b26e57c46d612461cea08bc92751c43c89ae212f2baba94923e46c9f98d372d483f88993221c8d9712462ecafafa1ce2ac618849761764388f65c5d48fa9e1563dc3f9534ac6c4919270c343c8fa7a1432266b8b714e30c738ef5156f)
(br 46
(k 6 23 0x7394726e23c5f92325e12c5b84c9de1de8990b1ee2166b8548850264b746c6726e16ea786f2c250cf30a916e39c5390e32c2dc5397610e368618d71c42dc7d0b72cc3a87b)
(br 62
(k 2 1 0x5b875)
(br 60
(k 5 19 0xec899031860d42a83d1e61cc8686511e32cd6875166254258a38b72fc21c39)
(k 8 27 0x2ac35c8b0e6bd8f72ac4796e10663833a8e28ea18a184b16c99085156b7833b5a15610f216a69031e635cd085194722640d7d01d6b49907330c470990832ac1ccb796e1065192b35a918538a317d2ac6f12b29e5d82ac4d0ee29ca685a09a30c7106a08a1e8338aa11e28c6504c96111e40c398e712326c95956246a19470ab30c3294f1d429c1d84108b1363a8da16f2ac19cb72cc2ac4d8d70e20d43d88d88a3bc5183d0ca04527a3bc1e9321b43292b15339c8d8390f6435c516632cd69520e71e64c82f86b8de44cab28a23c2ac3929a0de6586b8ab28c778479760d742c870e746c30c30c99156918b32543dc9183a8952164ad1325e51c538b71462cc264ef29a46c2de3a8f62ec42d0f0991de0b41a83d0de1543288f1ac31c55a060ea43819c4b30c2ac438ef21e2eca68a70ce51c3d8b70e42a455891a3647c358b739cbf)))))
(br 62
(k 8 31 0x479553bc9393712e20c379731364e4959ad2164a479873264088a716e1e454843c738e22a4859292aa23c639b511b16e28c8f90b1ee09346cc32654d0451521244a8cb09939c6188f2c2194948790241148708584115230c9388f534b08650541e6a68b71861d4390548f72524c8e706330c2a4f32aa1d41caba152132859612124f8b8a8a0b746c06220cb71cc5485b8f214e2a48f0e21522b8651741862086185d39c598150c63cc6388710627c85)
(br 84
(k 8 29 0x7142ace70ee51c8788f031294ab11b39c8692321643c778b317e282638ca116048388f607a9487392a0ab26655cd729e3bc8d88d9ce43c0dcaf09332c4d8d292a504f30532ac878b31de1ac3f8970b31ec5c56d08b044a08c71940c42907a634a682a08b294a082f0ee25c3f82914108a2087b29a1681908b21c5387b92b35a5341264fc9d87f10e49c8f90f11e6b8ba4f431d0307a3bc5383887790335c859461567389b0ab3cc5293209c94a3289514e24812aaa156106246559322cc6589b28229c4d0819261bc168a705221c6d06d0ce2fc598a314a5342480109a0444788714e1c89f)
(br 46
(k 7 30 0x126398a70521461ccad98612c44cef1ee1167981e9ae1bc3f81907f1245283f8ae2083b84b14a3c84591e06e186b78a313c23c9f07990d1dc6b8430ae23c7b85b0d61144584f14527c818bf14e4193209e0632dc818a72645d8af24e27c518970f61fc1104500424c650af116598870a509a24ca687706b94d28c61882194658011762cc578491d428c458c3214194228530e40ca458421b42fc71)
(br 24
(k 8 38 0x2fca18a325e4c820cc729e818c321e3bc294e709a106538b31762bc50c518ab26c50cf30bf09429d6f1960c64594d2fa46c398e728e31c618470a617c9907515646c818e7186178431060540e83d04a1ac658bb1662bc538350ab134670558bf2164dca094f0994a4879ae21e5391b0c732c294539de0ce5994d1860f2798bb15e0e214a3c8ef21e35c264c708b2fc578bb39c0ea574539320842364ac8994a53c919331960842bafe1c48681d02a53412b5a14e32c618b30d65549c88317e2bc258bb1565b45194102abe9260d7264114672263dc778cb16622caa8499e62fc0e8352dc29c5291e14e35c818e72660ec7987227c1863cc859032f22940a86f03a0949902dc991e4539060b43889f1962cc558391762bc490178ce5bc248751942a86d)
(br 8
(k 6 30 0x4504c926534259564dc639b521a388210a620dc505529e2cc419552c2be89b11e1240483505a134539ad0f20543683890915e29c390ca08b12a2fe538f22cc229412945b89f)
(br 22
(k 5 24 0x450ab0de39c358f309eaa94d2642644904232c3989b176504478c311621c4f8392b23a86d)
(br 82
(k 7 19 0x1a128a05232d6d0b6ad651499272342b094f26611444c57c4c8cb27650c61a1e0ca264f323e2ec9caba0942a8aea7a1430ce014498991e48b714992a657c8d8ab0763cca389529e5844508788a53cba9512362aca2ade0545d93904abe941)
(k 8 30 0x136798f720639c1dcb70d65592b29e4f41d54d01d1e43ccef0d750c39c4597e665c528e1349580d29e2fc3d8252725049e9513022282dcf330c35c9526424c619660ce578bb0850bf40c0ecef2163cc3b93d1361bca38c32fa2dca30af1543286d04c88595d2aca6b8a30c8788f11b2bcd689c89996b206558f315e32c5985f8af30c2a88b1d42fc6b8ef1ee1c84c84a98620c5984d0aa5b4b087b0cabe86186195e35cae8f21ae11f1e632c479163a90f1863bc9e90a063916558579865d84784995e18e42a9e045254ac886ad643c9e86f17e53c8187b10d2648f9ce0f70299512ea50d132162fcd70855f48d9232ac77a1238817c1d4952ac3582a08a71426c851462cc6584c9862acd68618724e41e8bb0da5387384a9e60c325473956186518990f24389f))))))))))
(br 154
(br 97
(k 8 29 0x23e46d030e251c2450f2262ac858819961567984197e46cad8bb10e23659a060ee478cb1e653ca389712344c738af1031768785f88f23643c730af1242c8ea09f5d4578f322642c5b9552ba2cca98f221e3cd7d0a317e29c252c21e69482ac4587340c798af07992b0ab1d51b39c3cd3f28e216a78208a397e65821d1b14e39c9e88f0c22165f9031765650f13e04b33c379531ce48c2ac8594325623e8d8ba9ce44c4fd0f0e4185452449506d0ea20cc70b707339c4a50b2062444f88f28624cac891aa6216a2857a261ce2bcab019d0f0e6818bb13e6394a05184a9763a95939c1c8af14e2cc22c5d16e32c85833c5792a898c713227d0d)
(br 83
(k 7 21 0x2449d83997640c39d2b15a1ceafa3627c598cb0919225588f0739222550d11b1224ca5e39c5694323e20caf9231964eca795d2b24fc4f9ee0ad1de4fc6588d46d2909192b3dd2708d89f1321147915251c5d95508f9471063dc31234c70ab02e9226f459a3651c8699e35d032761cc4b87f15e57c128871ae2cc208a192b1ae4ec8d94a0824a8a9122236778579ce095114cf08196b2aa574a79363bc578d7256174489232641ce8d8a52ed0f)
(br 69
(k 8 28 0x5cca593f26e684aa9592ea51c5597942c19e2fd6b1032651f11e504918cb18e176738919de2d63cc4d8a09ce3bc8597e2dc4c9771794fc3cd7f23e31c1bb4e1e631cad2c226e9182ccf35ec1de3991f2ec3bd0d1750ab2ecc19290a9ad6798a8a0661c8589b2c2de879a762d647c85aaa32c56c798ad3dc1ce2ec5bad656cbb98720628ca5929306264658f71de95a3612935c3d96112e2dc5794518e2069f855aae3dca095f29648c40c94a6e23c739431de32d5d0ef0f315c2b63dc732462fd5f27e1e61d89bad651c2650d0a523c3dc9f9471262943898e0e61ae584ad8aeaaa2b4f714146c4fd630d75ac958bb2ac35c5dc9f96115a294f721a1cc5da160ab35c2ec529e62dc658ef15d31d1f15d2ea31d3b0d740d13)
(br 76
(br 74
(k 6 17 0x1e62826b839a1e48c2ac1c4af3dc46d03081952a78c08da19e3c8a519e2481127a2a41e9552f26942297d1751e49186d11e5689f1792565045f94f19e27cef)
(br 91
(k 6 15 0x3b8a320c279576a44d8be8a51e41de5284214426c6d11e27c23e289791ae33c9481509a0b42095a04f1461891b2342d62291b4ac0c2798ab106ba955)
(k 8 27 0x47c6b87b12e26c2b50b0ad24c2ad2912943c8d83894643442d4f0ba3bc3c8778ab10e53caf02b4ab40c51a4615a9580f6638ad1366b8a315e33c2e885a9e15a9d92b25246c46cef24611b5450d19928e53c9194d2166050f1d435cc715e4bc9190f5fc4894f0bfb32244bc95a524a695711350c2bd3b1930948f90d2565f42fa56a367b85585329e50c7793b24646c8189121e4ac3588313615635cad2942ac1d4958e648c3c86795e4a42b51b0ad23c35ca5106798c0844cab15d2b43883131c9f94f25648c798ef1132bc8daaa12215a0bf47ca09561ee8d94f2561ee578d28f757c4ad230d725677833c9b15e8782fc638ad29e208710da2441c50d24c750ef3cd7508f883216188f32561bc2e923252084c090d1462bc9f11302b51321e31c715749191b2fa514128150c255cc092b2820142acbf0ba0a2468528ad0f44894d2ea554a9)))
(k 8 36 0x294b71e44b8c72062ec578499660841d495072604bc94153c6bc6797635ca990329e4dca38bf0bb55c9e8d0aaa5142fc44c8d92a4693f0755741631d5ad236bc855c5d92a79877a4617e3682549185d1065d9ce08d2aa5598e36257527014c8d0424a84109a49c52afaa084d8a52dc42c7923e43c610951c426c510678b30d59ee49c4b85f9ae4f49792319e3cc2cc4a93d184ab28a1342e88d10b20639ca513e123254bb50487922095122a790314f1cc3a96111e1c46391315617e8d95a046a825f97914a44c1e8490bf32c168c716e0d4578310ba12a8781115a574268510e25481e49502acb35040f4a91844b8c715e32c1895d02128c5b84d0ba136368750050b25748d15a0ad2a4468a2216389a51142a50d)))))
(br 186
(br 82
(br 79
(k 4 9 0x478910f226c7996115221ca292b)
(br 48
(k 8 22 0x878ef46c9f97d2d64bcbc87395642c50d5f12b35c48c979e647c53a1e29e8d87f256514898d710910f00cef14f123514f315622648c9308721e9f8859452460ca638e757c19d1f00198e2166b8f325697b4603723621c2e94f2565983b96e40c738c72a45154706ba2630c7990928e46c8191f23c44c738a78f33bc848f723642c43c8da5e18e2ecab0b318e5485491b3368f92b4ec2d68d88da7e2ba9191f0ab4ec4c85d94e40c618e71131766385da1215f46cb5a1e1ae478d625621e8193f2d62dd0f25e57c358951224acb08ab10b3dd232261569983a8a729e1fca38bb42431cef0cb23c07948cc730c43ce70488bb39c598738b721c479131ee4ac6593f21640d1b13b47d6f)
(k 8 31 0x20c1e4992de5643d84c8836ac19c930935145d8af0ca499230675f41e42d03a0f2cd84d86a22646d610522fea181e4775bc30d4106393212c491ab166a28822fe30c390e610b35c818e70b60a4ab04c8f24a93d08328c0d48d041a36234208a319635c5d8b30ea1acac8ba0c70c6bf8411e67049e82e93218e358970fe1cc26c8d12a0f2a28a31560882e91e05591614c778798b746c2dc1111e39c6508f2641c84931a32c818c712a54813222c69c7528e3cca2afe42cbd81d0ba09331c35076564790f617f1e4328961324a87315628c210c71542361769787316648c4248d91630c418aea16188d888d3cc1468d86b2de108425710ee3a94512e254590cb28e4bc5d844cab1766b8569ce264618858a7186878178b33bc910d70ad39c7793d11b43c87)))
(br 74
(br 72
(k 6 11 0x559ee6587928ce72ac658ea1566b8ef11b3cc2c85590d27c51c1bc7525e0de2ac2cad629cac837a1e67821c6151455ca38ab28256579)
(br 16
(k 7 24 0x7111b24c29e16f24c999761662ac8b07130c5ac9190f06e2ec4997e176a38c21241465f94129e27c568af0524c8298da1e475039514ac8da8960de8698b6b4e4945302584d0947246154328390960d4368a70b2034a08821460723c87b11620c264872c25144fafa0b319c5584b0d620c3689715e29c4f9452fa2b43d8619320a93d)
(br 8
(k 6 26 0xc25f8bf5052329e2464c87915e51c8d2c2132a288f0bf1942ad7119e07448c350f624c568538821641c8a3a12434ac89f)
(br 172
(k 3 3 0x19e40c9788f)
(br 166
(k 7 20 0x15628a8590f0498931843c8e6264539ce53c184f72166cc59903186206658388410aa29e1c94114e1644c8a909267836a498c2798184498551cc238cb28d1b037a3e29e32cb38ef1ee164148af0f243c548a7059104458831860924ca36be947)
(br 184
(k 7 25 0x6f1563dc7380513e2bc2993f30c30ccb0ef2ec4ad4f13e2b45784b3323a85582a0aa24ca388f00a1b4cc86522c61c0914e0c20683fafa43ca285994106128ca386f0ab3cc5789f15a33e8786594e1c844cd7099946126558a715e23c569ce166008cb06130c19c1513e848234978a3246514611645f4a90611e44c81d)
(k 8 24 0xf20a443446c958d70b24cc8d19e39c9183389247c2bc1d8f746c1254f1d40dcbf6b416630dad23c685c51335bc14d450ab1330e57d08d00d0d42c8c30aa1048b1c4048a702a13b10d1bca3882014a189302a48c2ad6f27a29c4794501a23436932092a0856952206096739231ee43c7787f15221c5388791e33c2c8678879762d633c7395653c7b86b87b99e21c618a32cc24ccb039156478ea08d23d4703dd2311b39c8d16630c8796111e19e2cc538d70ce20c0e4ab24d7d09f8618bf46ce29a128e5bc751522340e4a708d5146f00e8c32ac4782495214e399321ce46c4c8f717e2d6558a4a5e186b7877a46106be94543461)))))))
(br 86
(k 7 23 0x126368c78de5589dad62369790f0af48c1bc4598e38849a820e224838a8e156ac8919470ca5641c8f21463988d8cf09b246bf83912e62c264930ab5841a8a328e208a3913126478638b21561468d941144752fa2a453891)
(br 134
(k 6 22 0xab2465786b9564ac8593227ca787ba6621c39cbb0ab32c3dcb3073a466186b99e13630c378831962cc308bb43c2c84f8f23a891ab21545497d)
(br 99
(k 8 30 0x504a78e72829194711f4243b88f19e0624994f2b23a85f8de29e5b82ec291ae20c498aaa462a8678b225c22ca789b282514af12327c504a92341d4a78a90e42aca704230c0290c4bf29e26c4789f09b11e2489300a4c84c8770ca2682fc26c559591264684b0c4288b714e0441093d2fa2a4308da19622c538c31e410b35c818ea51c0a87b0ab20c40ce715546c6b4cf09a5f4618210a21e45b8591760e4369450aa20830caf0aa1850f022cab13e13ea789b06f1945491a0ea168b71715141c85314e084209410c230c35)
(k 8 30 0x33c79a3644c30d470a32ec6b8498e719e42c548771748185916e2161ee35c678ef1c544d41054a16a78971410a40831848b2ec248558e228e33aa09231ee39c8196f4cc28c5912319e3dc2c94e4685d9130e41412cc9310e0e42e88321248c619670de11a22ce71960cf1cea083086b3dc6597925e21c7391f2d6489032fc39d330f330c42cd7071424ab12b0ee08b0ae44c912fc398b31ae518388921224b85f8ef0cf0713dc6b8971e639cab0e653c269321de33c0de8d9321741464c88b24c2fd0f0a21ccaf0c35641969193e12223624caf94f2fc658c315e47c4f9090ba43c5995923c13497a8e164751131660ea3cc1690b2067046783508b2343b8cb46c538b72fa514790319361365587300a044658830ee2366786506a6644984913e2bc3c8aa1032265041c4679412ae23c24cab0ee27c858ea2261d5470a9044be8658631548d0da11e3c95904210561))))))
(br 162
(br 137
(br 145
(k 5 13 0x1413bc3bc8b1564acaa9ee5f8af152244a88778ae93d2824dcb72a2798a3a162ec618cb)
(br 151
(k 5 16 0x17e4c8850fa27a798a50ba17e8d9472561ae8584796e2f657cbb0732f61f4c70954340bf35c994e451d03)
(br 133
(k 6 14 0x1663dd712c6574244f728e256554992fc5d87995f32c2445f9861c527e22a1a1ee1566587f29426461ade26e33c7314714135cc7)
(br 169
(k 7 23 0x992725544a89f92632ca385f9224694116e22c67d4b2b624ebd8cb35c35cb794727a2446592768c674a195728e52d791472ec2647d0d713d67ce98bb16650cf317f4ac0d76e53f0429324ac489ee6d4675c10f31741904296e2695113618e51cbf96f13632c9e87d5ac0795744296e294ef2060f32dc35caf072174548b31411714fcb59270735bc9e95f0950f41145d744d98bb1221221699e24e40cc3)
(k 8 22 0x2d64f44789b15e31c932645495d1de06ba8e2fc931de6789109327a17e7787d1164dca30912cc244bb0910f735c939573a64ac5d8a52ac2aa5b97d2da5744889527a2826784894aaf85289105a4cc5f8ab32c1412dd7316b2144885792a11a3284cb5263cd08bb1414ac598a0ac22b6ae93d16316650ca893d57c529e60bb0a92dd470b7264b795713628e7b8a394a11e5785f98e2cc504cb0cf1f43dcab07d282af8a09570ca1f45cccf35252c5052b16b57c529a127a50cf30f75757114730c174a397b0e64dd03)))))
(br 133
(k 8 23 0x2eca592f17e684b389915640c6386f35c9194d25e554bb98b4ac6394b0d717e54d5d0de1669197914f4ccf71461ae31c65a8e1ae48c2656b0ee1f4a096126651c518f357c2564bcf718e5e481a7e28e4cc518cb4dc2fcc309b0952cc5489113e2ec35d9b24628c3e85b8a526e28c4d89917679855a561ee998959474fc6190318e9385b94138a25c22c5f9522640de799631564a89f0ab2441bcc318e24e5d95533c1aee28a30bf4ac918a90b22ec4f85105a2450d14116e0ba2dc468ab33c9f96328632c4187b97e19e618a19761663dc5296d1320fa4da4e31d1b)
(k 8 36 0x31cc18c3356ab94b30e296d49bb34250cbf9533365dcaa9510a69cec18bc95318661cbf9512aab381cce74ac56d3f15b57c10e39cc79a10de59c528b70bb3bc578995e52f09b0bb53c6798e12260d2312f1de5acab84c8ba68c4ad4f27e9485e4aa9de2e226ccf5ed1b0e714a40d3715127c9c89b94f51c46c95a4e0bb3bc3bd672565bc9f89726e4e44f94729649d3305d0992e246ca897929e27c548911760b4e743449cb59474f451ccb0b189995e2cc2fca092232c11a2652b1661e4b715f0a51964892b19c16648a9e15e2444d8de0395f5550b316e2ca3649c4ad3928e27cf709935c14f0b333c8b1364bc9595f1794dcd086791a59cd595b3064cc4cce701849325457a8219e4885793328c2bcab0e72642f6958f709953c14f67cc18f7116b8936352209550422562c832a6e1524784794a14a5996e1730dea79762be23ca78cf30d1b2864f4f3)))
(br 134
(k 0 0 0x0)
(br 170
(br 84
(k 7 24 0x8228c991ae32c598010220f44188b15cb08490712ac438a701223c46832d0b1ee3bc6793728e3cc5ad0f1845f49101bc9924651c658c224c3d82a0a32fc4593315e1c446c991963e8b5a2626653c598930fa0da208a711619c568af09223e7387117d0fa42c4693244c73)
(br 99
(k 8 21 0x9b83a91f42c978ef2fa0932463a8ad504b5ab629c1d55129e2cc618498612ec3dd1f0f742d1b08590a6585d8468bf46c5991f15632c8592f1ee052a082110a104388aa0e746c15626c8d0f28488508229c619410c21a8859ae09f03eac6468550752b52328e56427c9329a0991d4a7a361322344d88f13e5f4a38352b229c2d0990fa2cc5108f30d030ad1321844d8568a25040de6b8469ee51c51d6f246b9838a7a1560d42a9260ada824bc398ea4e4659231ee0d48497d0fa51c7797e20661a262120aa3e88993232c5d8a716628e2dcac88514e5683aada30d0f)
(br 58
(br 36
(k 7 20 0x156378ab1e61ae8f84ca2620c5d95e164288558c232ca387391e11e51c8593f0f21443789730c16440d6b12e26c5d94f28e0e4478310f21c430c7d0de5f830d232cc234850e716b2ac478a99e61442c95a13714747c598bb0c41c88512a0849596127c1c559)
(k 8 22 0x42c658ef1ae2ecb093e2bc42c5041bc910955851328e5644589f29e2bccf0bb2268485d9ce2de4dc59a1e1224288185f93744c8582d1e64c881847aa661885a5619e30c8f9130993bcd190926642c958771e621c0731049910e30c17c978e20ae2c8511ee578cb026d2339c61891073246518cb2ec22c778591e617e678f710e1e42d0a323c126678f705a23cb346c2c6899231375ac33c73a0619e39c7b88d186b7891a660de8488592365c1ee3cd132d64d8818e72463dd1b123096288439371964891b25e5f8cf11a3cc4284d92a35c1aeb8ad612a3b8e71841863399b11b2fd2b09b8e23dc8193f1ce2156111b13f15344c65ab65449d96126640c9190b04792a46c918bf2ba664f70992141c426c6123493103564ab04995633c4b8af21e1bc0c82109b15c55c8d99911b42cd091f38a4dc2652f1c40c47908d9ce3cd23054c41264878a32363994714105e478590a2564ad))
(br 22
(k 4 11 0xab1362fca78c21b4c8999282084ac871)
(br 40
(k 7 22 0x32227c5597d19666420c12c3792302a26c4f9562fa4d841a3643c8f9572564c859196564b71862cc2ac619470de264ac8352443e85b8cb25e2364d96f26e2fa6b87d2b240c16e8f9862125c50f0ab2cd4d2142dcaf09f2fc28248c6b94725e53c879592364295a0a31765f44f91a2aca09090441564248502a5345f8af1861bc3e83e9322cc49)
(br 24
(k 5 20 0x17e23ca30a322c3787b8e61dc1c8b315e27c2b8ab0da7549c84908266410871)
(br 56
(k 8 22 0x7382c8fa424518ab2e64f49583cccf05599e43c579763dc24a364da1240ca787723e1f44193711e7388492b21e4dc299ae136308564ab32c8d06f08410a535331161f4910ab30c0f46193214d424a790f0e72ec398ef0a333ca388f19626c5ac210fa5645985591615e6197e116256029234d099900f5f4439092bc598cb0f330c10924d1b05230c9c9762fa684b88610842ccbe8c35642bd47054c9b95e738924a84a08546c658bf2b21ec458ab0e656855)
(br 26
(k 5 28 0x30b1a539331ee154458292124e4a096d2926e4c09910962122087913627c1e59928e2bcac8c316e5854d)
(br 86
(k 4 12 0x214ab19e1347b879244459092b21cc24855)
(br 70
(k 7 29 0x39ca31232ac8795727a4ac379331e6176298f729e4a8b708308d9165b8911f42ac490da08f4245b88b164ae8a705f0b21367788b00a236b081d84a18c488831261565190a3089f0611e420c249326645ac7988511e51c3790f04a1545b8971462ec3cc8b0f21dc2c89f32cac8af)
(k 8 28 0x2dc798f721635c44cef20625c8511618c498b31462bc5d8bf1990f42dc150b72ac2a86d01d8d71de44c858052dc9183cc5da361761265590f11b17e3dc678760543cd811061fc15c8b5f4094672541864c94717e1de2559b0ce2485582214f2fa3dc458bf0ce1564192a1ec5b8421a96d428c5584330222c33afa3983d05fafa2a81865992a3c86189a308a3887164ac8428214c317e1ec4b9531462644f81b43909a55835936be81118d07451c590f20f49103b82592a8d8f721663cb7857a6e0962486f0b3244254590aa2e2309472b23e848846c0e407249a3652c87829302be9a131e19c458539ee2fa8f8c24f48480128e664950925640889b16e47961)))))))))))
(br 182
(k 6 17 0x2269d8932fa5648594328e5bc9790f24e0e71d43085d26431c5751310b2265bc548f747c978af5e442d292560f230e308569325851b1290614ec859031222768997909b54c52d4706731cc3)
(br 174
(k 8 25 0x8599639cb88d71de3cc9982b53740c2452718621247819c4891e2769b8ef2464bd1308d1240c49917d104226488e70ee5583287311a23c5592710a4d830c791a135a4c98e093276306a5a1619cab9491de948244898ef1e635cdcaa65fc9394329215915f5f4310829b8228652ac2105712e20c4390911e2344cc9115e10a1dc990534ec2149d9368783992958425244c8b2a443c42cf722650c4ec8b2be2963b8c3a5e2e652d1f04c9ee39c778cb23e4cc61aa6276a482650f29652473a1230840c558622f23094315210f4a5a92b2584109910ab2453d)
(k 8 29 0x1730438cbabe3b9835bc1287387650c39c878359e635c30c5d8b09e62deb98019061883cd491242e2bc922329b100c56f524a19c5332148094538c227cb784506130c3387915e4a88f90b25e0e4b08250922148789556421e524b892248c848848f25842289f092254128852b45bc3c91321243c5e4612969e9092be25c346be9160f4148558620e4248b71e62b441830a9230c6513e0615f45392a4ecc68be90a174ac8be8999e646c598a7276634578f21d45f4590842a651d7d16142c4592b22640c579522921ce6184a5614cc488ab061afac69910ea4ec4105250f5f45683d11b124ce913212644c09792ae12a3087525642c99)))))))))
(br 92
(br 98
(br 30
(br 50
(k 4 10 0x5b4738f326653c5a88713e5d4a285d)
(br 130
(k 7 24 0x3e86987d2be5c50905d2122ac9b8b312eb58391521c44ad23554d89ad34a5e41a64c8bb14734ca488324e47c4b8ab1ce4c8bb1663cc7b89f4ac265230879a631c558f312b3dc818e719e27d735b4b095905ac99077184818a919e132c38a72f24a4b086f0aa27d6d2aa4585ad2b2f26c4ac9a526e49c949234cc6e4288713921f46383e99e2cc459b135aa7919)
(k 8 29 0x3b8848e2698f71ce29ca89322e9610fa0a4248b695527c8c93d0d75d413b1dc24c510fe2e82d0fa2a4109192ea4f4cf03b8c71762cc9314627c5496a0e4a4819c3e85188f1741dca7063926c7851a8e1bc31d230a320c28c9f16a3dc9915e2cc5d92b34cb996129e47c918f715e4f41481d0a61bc4f8391522cc5d9e61063cc549ce05a9292324342287d1ae3b9321e6279452161ac318af1522cc9e88305d27ccf0518cf24c5d8b315e29c378a923215cba9452aa0545a89f22c312b21342a85185390d28a1ac9e92b22642c464a351c63863a461e67386f0722ec598a91840b8a7ac681c47b8624ec9393d5b49b9810920fa288550c21e691959714ba9452aa584ab05d0ab1f46d)))
(br 90
(k 8 33 0x3b8a323e13e579de4644d91320629c418bb21617639cf718e10f2cc81840a2612e859532b20fa19c9791b226aa858c8db1ab088b0d351c43d712326783e9560cf0bc28c4b04fb722d92b05d2ec6386f09f19c558d312339c3103a0b42c65588a2564589592e21a24d510022a23d902424149191365c45502cc5d33c4182d1ce548350971324287790b10e0ce678c712e29c578e705a2cc3d84daea27c39c7d1522ac0a90d2ba004228110aa2ec4d0770fa028958429363bc578e714e10626c5597d27c4b87b08a2ec169591522480b319c7b90b206188631a62ec3788709f2ac47ce710a25c810958622887b39213e2650909229c2649b23210802e93e4090b2da6792b17639c698429561bc2114e26c4b88739210a3d82914666484951152067204288fa1246504195626c204c7166194778a70a71f41f4a91462ec61)
(br 16
(br 172
(k 0 0 0x0)
(br 132
(k 6 23 0x12b47c9d8832149d8a707228c3112e126578438932cc24c5506131c5f42d0631741844299e0bab081d0490c22993d0cf1941f4510498d7264269050722bc3e895a4651c574bea9e584d682d0ba194711760722649f)
(br 36
(k 5 15 0xb718e3bc853922cc1c82d0aa1145787d13e1945d897)
(k 8 25 0x9318e20c5983e95614e578638aa10a328bb05a1744d932604878b31de2bc2a85b1ae1942e82d1065b8d884c9de4f4818d71362ec598c728c310264311365b5b11ae1bc328ab17629ce70428f31161ae559550c4a38b714e26ccf06527c4b87b10e1330e22dc428621761ac12646d5d04d10a2e647c93206d883cc9311440c9b0c42dc1949f1ec2ac7122c2e84f8a69263e85590e0ca1561ec8b08b2dc9707d064214228470de1ec418e710e27c0693d04526c0c4c70520b40e87d12e4c9020bb873906578cf1ee34c6b8b30c46389b09e1ec438bb0ce1c4510378d721447c9911f16c2050f09b53c5d90304d8ab214e71de1c40ce4c8b731c16e4285d0a6194388ab176b782797d20a0d4168e715618c2288b0ca5385105d1f4524265031662ec698ef28c61017629b022860ab13e4140107626d812be458cd96e07b25c42ade116378670fa4083908529c10a5b8ba10a9185385b9460c8c08a21c5c9))))
(br 83
(k 8 23 0x661ccd31dc638879de072598418852061346384926c3bc8194612616e779031669583986f39c0e6959562164f8518ca10a23cd709320ccf10f2dc3790505b8ee8585b9ee2067384295620634d4709318c2762e9460c66b84998e1264fb1a09333caf0ab1b44582d02650f33c8592b0d321c3bcd70852cc918ab0cf0e41563b9ce087214651161563684d88796628ca38d721622cb711f1ae40c858ab0ef2cc20c264671de35c8284533c6388b634610a32a42acbb)
(br 34
(br 48
(k 7 23 0x2ac3b42cbe8ef21e34c4792326434d4f18e1de42c919462cca18959521ee8c83b92326c19eae8f3156818858ab1e63dc91a7a13628c22d3b152464ab8ab98e1365984095610f0993cc7721648cb72f2d285ac8488f29e2a4999132aec68d319e1325591913640ca4a0a09b2045488710331c379ce19439c6d)
(br 40
(k 7 21 0x4082764d90251cac87120c438af0830e2498154248fa4649e8871362049585e08c8fa41831c311de5188727a5f44089b694424559ae1022684185185e5848c92b13635dd5018b1a2bc51a0a2646392f2c2564a39132a221c8121216c2687b0aa2cc5789b19c2dc650da136204a9)
(br 107
(k 7 25 0x105204ab0b62068f88e3b88315d25c0c53d2a24c9612322a2298518d31527985b24c1247b0a88e2438698970b6a78558de1263cc8191933c40c559ce1025b8550cf1945783886791f0ae1bc2f926194148298b65245785c4711020a4a49592a24244d0931540c4b72324586d)
(br 190
(k 7 25 0xb988147c311ce40c979192f2584ac949063b32b8848d7109442dd50810640c489a121bc1c9510921094ac4095209315e4654d11f19ca196f2964249f9611ce5b4ac903292828050e71943cc5192b24642c818b30cf2a46388194934c2a46f09315424c6515e8786d)
(k 8 23 0x12b63483199302a395100a1241f434c2dc8328e0ce519325745984c91e1321c46790322c4d8378932bc310cf0832aca90204b8aba26c438712164acacb8a43415604746c930de1896129e4144388115226cb890b5349e838a5b84d102188f713633c249512641c42cc810af2ac9e89b0ee19e4c8052a2459e607124c4785509a16c378b31465245b98119e4bc859472464147b93239c28cc71061232648f0f314615c739050921342a88f2dc598518de2565786226c2649714f0934cca943c0e228c5998109a4ac2d89b0f60e48195225c651711b410224c3eb1a16e5187b08e1941c8870de2cc0c95115125c578a90698af1465858d10e5644b9511c48486d0930812dc3cca31ce5843d86510e33c4b8a88e21bc578b32061b454ada0145d)))))
(br 132
(k 8 32 0x26c2dc8524cd311e53c3121a07424d75093134248174771264d88b2ba09347ca4afa4c8aa8aa31c4b8af1660b333c390cf0ef2dc3f8871062bc5989711631c7b9ad2ba3e84783dc61264ab0020ba328b885d1b428c2d089afa0c62e88d90b18e3b83915e2cc558828fa099174830ca0b4b08e22925d84d87d27c1c4a914f12327c2164993228c2da4c91335c1463eac22ec1ae55c9188713e1ae8f87b2649d85b95e20c598f7176958ab0990b41a81fc991662ec4f89a13230869936126328be8da2893d)
(br 2
(k 8 30 0x4994f18e3dc6996115623c7142dc27cd31de518531446386212453c8f26642c898b3146498c71a623d5519e0a54d1815143d8870ce1b121e3e849a9e33c238572141245d081aaaa883e810a9996e21ca31844b88b0518b712e2ac8f8ee18c73834c6135c0c49f18e0831cc518f301a65c6984198e25c4394f12322c7788f60c22627e798f70f353cb70ef34c438289ae22c4ba560d3184d2a7a03a3d9320e60a628c4c95d1de1ce498290ce23c7d09f0c4be83912e4f4458220f60085586a0c216821447c1dc8b2ad7d09e31c4987d07243c3983e95e2ec1f45592b116184b30930542645d08b0b44f897134184a917d0ba23c4b88b10a0c46d)
(br 84
(k 6 17 0x4d0de4995510e2aca695d07210f0c42e9811f420c151330b44583899e2694d2ba48c8991b21e29a7b8a69de20673889b5a4142261ec4b99e26c8d86725635c5d18e19481)
(br 64
(br 166
(k 8 26 0xa78d8a7a4bc3f88993d23c8596f2ac6054f08b27c14c498ee11e24c1d0671bc33c7b9362a9590a20c22e8184498712b29987215627c291c525c44c8285d21ecc824c311de35c214309a649c8f88b1564c84acab14724c4388f1323bc6991310f0c2da8c712e3e84289b0b9b625d86712e0c8498b9a36a8834d0f0531ee8d92f22652c04c95623d8127a53c6b86234c3f8bb12e584aca6626c236c0a7632231ec090f61c13627c698d72b224c0c8bb0aa0e5335241841d8ab0e219c4990aaa865)
(k 8 28 0x1230c212616e9989f10342c4cd2310e23e378818a257c97afa29e33881b420a21061fc6b88f13e25c268d317442817ade11b5449308557433c5113e16e2d90b34240c6b84d9a623c5d0e25745588b0ef1162dc2d96f0a235c4f89a31c3103a1161aeb785a05d1dc34c5122621c1782d15614cae87119c9928609730234db9073226a8861061624328fa0b78a793623c61322584379c9166aa89f12e19c499992861f40ee12b53d8114f19c185a1554638999765243116b6c40931749916625c4dada195052525641755454f07242c2a9612ba1bc4595920ad693d))
(br 167
(k 8 26 0x1362e87b20a4ac1bd0f09e18c991ce0ba4f84289f35c9181f50331c216959572461ec5cca49571168d96e2ec4ac4387b2bc15524c9590b35a5747d1ee34c4788b2fa0b4b30cf1322dc7381cc5d3cc1842d1ae1326383e9662ec1f4af2862481747d266184392b21a633cab90b23e39c798ef1660fa4f8c70512bc168391765641443e8af18e1545b8cf1ce0721dc3389b0227983524c45a9a18e2fa678f72ae47c778e721627c958639ae1572644296f0f623c4d96e2ec1f4b30512bc1c83e98d11b0af1446b87705119c9d86f13e42c4d8bb0c445926565c509f1942146d12e1a60cf1f4af18e2566b82d9ce1a64b86f2161ec5d9710c222c71)
(br 54
(k 3 6 0xb70fa25c4da6622c85)
(br 153
(k 8 28 0x40c3b9321895721a47cae91b0520040931dc510d3264ba91b5545556105f57126482a3214733647d7d17650c94923544ac8c0b924f42641bc6b8f72ae188e71e62ecb88b31742a80d286574b081dc498b70c4a397121644c148111f4a88016049e83553405b146288971f4124698f709a1fc5547baa225c48c1920a4c824966298a88be8c18f325639c5593d1ae44c37a9a5d45cd0b20a2ec310f6565b1024aaa25c2d0544715f48b026e498cf1b123c089490f627c28a9ac695912e414b88721192dc899050e251c2acd321648c2ad3b0f633c33d0308311e1348593b2461bc3d8ab1cc23cb30cf16e50c9b06bb363dc918b729a458bb0ab39c610308fa0e465)
(br 50
(k 4 14 0x1844f97528a4bc7b94727a4a49590b02a5f416871)
(br 56
(k 6 23 0x458fe16c55c971162cc5784c9562ec3d8518930c621c578b30f62ad792ba5640c46f2e22d6308ee1241a8550fa05d1dc6384c9462bc5985510a22c248a65849e839)
(k 8 33 0x622882895619c478499060a42486345127cac9471f423628ac242c0e9555344b89b27a4ac0a97d05a054d7914d132464a49391b21647c8c8490a689b19c8d93f0cf5443f97d0c646435cd309a1ec4b83b90a0a2778c7116b59b11270939e640c31276124c08d30a6a6e5ad1b1de3768f86d5514641341447d5758d1368d94721640c6988f15628c939230960bc298d718e44c8f88f8899364dc6bae62360bab8a320baa18699de2ba4585f45b936292698ab0f655c4d18455431c2e8c21682ac7990b2dc184d71de0fa1dcd312e958778d70ef34c4b893af231c4f88b0513dc9f91941407d0fe2e8cf12e31d6b05a3bc2788b044184bca7a4c80106a05100511dce49b90e7464b89812b222d5d0ce20ca38fa04400b1a15630b8a58485a9a5544b89b2564f4ba81520a0b455)))))))))))))))
(br 130
(br 148
(br 40
(k 7 26 0x1a642c532f24fc2650910607f18ec0aae4644597d2c227c329262ec24cb31362da1f4af06ba1e4fc638ef4ec26ccf16b5c4568a911a1a628a7993724e48c859ad15a47c9d98d2c2a781ee578612161fc5da8a64456881276635330498ad11a87a6a136424e7)
(br 70
(k 5 23 0x4c90a39c679b517624c5791915242d45212704dc9ad37a7242a9b1322624b098d)
(k 8 40 0x578ba2fc9924c418b58ef28c638c08ae1ac3d3621ec3cc211812ac998799ce214598b70e75c44f88b0ab0babe8a917d1166784984790a4ed4f10f0a75b549031d815142e971134424b68ca1095b58d1092ec2a839c9904c8d3604998e70f63b97d1365c45c48519e132a483907721e22ca7087842216b887f2da1f4c69091a60e44f10f31c174bb10f1093bc858e728c5b4a905b4930e44388b194610f310a26c559712122ec3287d02cd3324c7b93731a5b45589f1162ae8f8bb0c4185271452a4a187b8d710654c5d89f26e2a4c691f42d790264a734c2fcf30fa1ec4f98d11f42c4b8b317633c590e7584168ad14514552419e2b4a592b3cca993310f3dc3f8ab1760f75152314542d8110f06435ca4b62302848ab8cf24e3dc859d534a6c4afac221e4fd3b13339c4ccc6952408308539a62ac678bb1ce28a8581915a2a535)))
(br 145
(k 4 8 0x10927634cf71de2445cd330f72ec4ccf3)
(br 48
(k 8 19 0xb98bf29e8f8ba94e156678bb14f15444c9b1a62664ac932662ed1f0992fc9391910f5b41de99ae258424c9b0bc9322065cd6b26618953cbe8552e2584d742c4cc4d99e1a647c9592717e22c8c8ef1762ac40ce729d8d08c85aca347c931631a6858bf17639c438cf16b2ac47c338ef23239c34d6b29c29c8991f17e34c4589b5e5a10b6a3e4aca393b17942c2acbb10224e4d9ee23e1748790b18d2fc898c70f729c9f952024d0f11eb9a5e44c518bb2661131563dc85ae66788591310a31cbd86529e156d08bf1ee8f853d0b49c44db51335246353b13339d09)
(k 8 34 0x13b1542c8e70ce6441c85d0b5a1e17d2051f2262b4312b26246e4715540084536219eb092f0a7ab24249992b13626428a4e17d55419099124b8815e898498ab10627d3317e5844d99e14d44d2f1330943dc9910322649d0b10b21ea78188850fa29ea68a915a16642c5b95715658c4189f15a848518af15a2a44189f1322881117e094b6a3e33226a8f9160de4794726a5ac2e8e704a31c598469260f44186228ce485348d664c08848922fc0885915a25cb089b10e27c45976bc8ba8ad1a64bc4d9712261de958e724442c0e424c19c84a3e42c7baf227c4185693250c9d8bc9a615a9588b1221884c891084a709d9225c51903884fa12265471c94ecd88baab210a1c4ac97105a604ba91315228a4688b1324d579099245a1))))
(br 90
(br 18
(k 7 24 0xef34c1dc418870fe5246112b46da515e27cf70b24d43bd1f12339c47d0304bcd35cc8f90318e8593229c3e8bb08193229c1dc318a734c1031dc1e82f2645383e89914c20d4f2320b40831dc99114610451640c4af1160a24f8bb12e6784c95a0c254865)
(br 38
(k 7 24 0x4ec6386999e276778e714e126598970ef24cd31ce40c8791f1164d48589714e2cd2b07a21e2c86385a11324c4d88723248c2bc591b54a48f867a0625c538e7216a384c93527c2ccbb15a1945482ed1b21631a67831a8186747d7d21a46415a67a2643c33c5d8650ee22c289193bc2fa678778ba3dc879a6069aea174819712b24ccce98d24e6d447d4f33c55867a161de4d8ac9ee09b2ec819ce1032169a8ab2b57924418445)
(br 8
(k 8 28 0x67ae60fc2b87f0e6174308a647c6e51914e26c518898cf2641025d9561de958538f613b33c3fa160f723ea895a08133ca914f21e464858a32563e8308cf0f628cbf077a26264538b308a1848584195631d8d11f15a27c538a30810814acbb21e26ce702887d18e20c3daa229c568ab19e5783dc992561fca48ef08124c16d0b14e0b25f90f34c1662e84540c14c1848597105a5f867ae631c6987b02f40c2ece709926c2fa7b8e74a40c22c88b1141f4ab1522b579)
(br 188
(k 7 20 0x214858a6a6631c8f9432e251c8d8d2a1239c13640c4285926617e42c9790334c518a70fa3bc1144396687824e6793740cab8f71ce7b8cf36a40c3293510a3bc73926063244a70d328c14cb31351f5631630a25583b9491de4bca792710e19e8190b09347c518650fa29c73a8e308184488ba5d81748d8ef17e4888313e548ad)
(br 72
(k 6 19 0x4ecab91b21a6e44291f2daa89ee1262ec4d97e574a48a721e1362ace705d40c33cef0bf14e2ec5994d09342c33cab14d3dd550bb14f33d35)
(br 170
(k 6 20 0x1a642c8f8b318e3dc53a061546985322646cae82f06a29c3e93310f5cc4296115223ca78ab33c3dc818c71ce3bc8790b06a1742048794d26651c518d31de39c9190b06a498bf13629cbb)
(k 8 29 0x4988fa1623e288a30fe29c2b43f8f728623c4d8a715e362959232ac42cc7055d332049a84fa162a49192b2cc10a0ba42ccf11e34a958a32041ed3517e21e46c919332862fc518a7136534e715a5d821e5f95136a0842d88515e4fc979322921329d87f25e55ca88b33dc328ab14e2ecd304c854493534f70f742c4d8a309b31c0d50314e12b29a4c8a723e2ac4514d3bc46c4ac8139c10b34c8191f10b33c831de2cc2fc9b1ce1362ccbb07723c39ca71740772764dcaf97d25e4c92b2463bc2c9a631c8991f0bf11e4cc22a062ec46c65c771ee4a48c96639c39ca30cf29d0f0b69ee6d4d09492fad29324bcba8811de4ac9392321a47c818c722628c738bb14ea3846c4521644c8c8bf2926d415628c812da2fd292a20b4b88a7136328679521a628c8695d256144598ab1f41a6684992c2544538ab17614e738a94d461)))))))
(br 154
(br 18
(k 6 21 0x4a421184992a21fc5399908b47c9321634c5989b2be28c4b86d0611fc2343929205d184a709a265551760622653d01a8b2bc8a9)
(br 103
(k 8 28 0x3089b5743b8d31de174859792861f4108bf264a7927053d5111327c1090b24e088aa2a44880a208aba1a86f015e4c9990e2bc88a2a4568812aa244da83e86a2682bc638ef2064ca7a03eb0613c40a3e26ca394f29650c9d8aa8798c28d86b8f6136488ef1a645841891236234a38ad1ae2cc6993d1de53827c1a8fa084858610e22442ec93a9e2b49e8721e642c89a1a1e63bc2ed1f2fe434548ad2ba35c938e728e9481dc450925845f89b15a234538bb12e1fc0c8710720aa3093d152664aa8350bf2450f)
(k 8 30 0x4097615e11a2acd70fa31c8b0c21ae538539a60939ae8596e29e06a4ecbb3bc08d1749494e3cc5185395a072548210a21c43e848ca740c408538fe4f4e71320612f24c8ad03e8ab10640c738b70bac08a904a55d29a31c419492fa5e49927e26c458c22b44694e216a8851051164264711022281ccae9450bac08392aa0af1545139227c0c99909942c698fa29e469b57141a8711020c70c23e84215d1f551057932568a910b2442b4bb09f0212653d1550ab22642c4b8bf18e40c6989f1f45d81f4d0830a522a9021c4084991520ab18e34c7d0d440c8595a15a23469af206135c9122c0fa4c8174991844f8a9122538434f307d46c5590339c93)))
(br 162
(br 34
(br 44
(k 4 8 0x39c5b94916618e409ee28c818a7)
(br 168
(k 4 9 0x1e63bcd09031ee14e85979116b699d)
(br 188
(k 8 20 0x5b85b8a699e2d6948af25e79a3601895e63cb1ae652d132fa22651d0304c9ee25c548a191326c4a54f1ce28c818269290c21bc9e90328e21ca743c1322ea160f30632649b1461dc458bf1526c4c080100a0851a53cc54883184525b10990442fd812a60e51b3321943e88d236798af04b35c638a38ce29c5f8b9a7a52451d2f0f317e9488d9a63bc4a44d95328e50c5394f1ae73897a062262dc638bf27e858679c525e664c082e9322522644d9b95344cc9487718434c79a1616642a1e1883384cdb34a44c86110e09a3888314493)
(k 8 20 0x684a48b8afa2fa818a4903574684a49031561e885a364fc6115e14e468525a122c535c90fa15e2d65f89718e26650ccf11a2cc2bca90a92ac4ac8b1ae19e778b6a161ee2ccb58d30c742c42cd710b2ac7794e0af29c266c084d8ba5b4cea3673a521b15f4248a9166584c499d21a42ccc90307aa785fa664294e5b4ce94f39c6784296625628853a8e2ae699a639c8792725e1bc2fcab0f731c598ef05fa36678621566b8a788b1024ccf30ab1e628c5388b2e258ce49891f424ca90991ee29e79a16147102879192d621c9992943c9796b18e51c778d719e5b4c48b316340c458c2206388b5a16d0840c498b8a262055d26651cb588193342c2164cc93226c39572329e824c55923096c094f10e7243890311a2a43dd9908d90343ccf15d44c2490d2bdc5))))
(br 87
(k 5 18 0x25653c4d8679662aa179613021ee6057102f08403c7d1514dca68bc8e214e9e86214e2c8bb14d27a24887)
(br 18
(k 7 24 0x291a164458711323b8471de31c6b8a70da2cc3284902cc5d24c16e4c8ef21640c9b18e2ec2062e88c92657c5d94e308308a70864fc338292a2124698e71712647d0ab96e2c82e869a5210824c24cb70c4858bb0fe51814e7b8c2008971550ba5c48d09322c28c712140c44cc458119260657100240c3684d07a1c4a90389035c4248b700255c4c929232544c48114f40e2998e714613424c91a0655c0a85d2a208451)
(br 66
(br 62
(k 6 17 0x2e2309b5116134898d31565748196112933c69859aae8d92728e2ac132a79e640c4cc4ca265857910329a6850b1731c4245492aa18e10951)
(k 8 25 0x17d5241667990f4a4a691324651c6653d0b719e739030ab2ec1c873a661ee25e5587628c0d61c81c83f87b0ce0cc5d8c20ec5d0b70041846501209a0e48118e22c5d97d10631c8c94f1844590312235cda83921a44c2106a119184a482f0a65846f0a69322cc184d712b43c1bcef09931c4589491b204245510ab14643c63a261562cd570cf40c3107381c9569988b1c44cc9491a0de22c0c92f2529e926097264b189b1a657c4593f0ee1fc5d8871462ac638cf42c0cf26c1c88d24ca786f1462dc5992700f2ac4f5192461a6948ef0cf39c35c34c63926858bb5bc2364cca1a1e2367b8bb19b5348191910319ea390d09948c534ab1032864a4678bb16e2ac7b90d19b46ce71792320b29491a2fa46c8188b0ba108b89234f419e3dcb3156264919471a640c7388b24c48c498b742ca7))
(k 8 38 0x9310f28c4d94f12e27cb58b311b55c338d311651c91b0242c8c96d312674b8a52664248a689997123215cb697533a42c310e4175b505cd330fa674bc971232948b6684a4894893216be8739335440844589a0ba5486d02140c2fa2695729a1847127a0738e615cc48970e4dc98102269987d2a4313323dc8587f372b88bb2a25241488110b1648187104a4f32463bc8c9130933dc2b89b0c424c151c50a4a48810e21fc5d95122c2491a0ab11b0cf24e8790b136468624641e82110e5383dc22d733cc3383899e054109a129209a738498ba1ce40c8794e1f491)))))
(br 170
(br 26
(k 6 18 0x1060a60c2a8afa9590a0c4b085114d2fc174af13e22c4d8958ab16e26cbe90914455072684c48530de29c8d0738c233c4d9222a4214ad0a71342342d)
(br 83
(k 7 18 0x5749993718e3bc8f848ca6ab65751b0b732e51cac98f27ac390940c6146c8592312323e999590fa21cae90943c26c2111b58447d4f15a21634c7393f23631e99873a9e4252b0a6a1e35c9d8ab176084638cf0ab19c3e8ef216564570d0a460c28794d33642424d0b2b2be88b)
(br 66
(k 8 30 0x7988318e2cc6b8ad1ee28c244489992a235ca391f6348992b2643f8bb0930cf12e16c438590fe4c9021332650b134008488421e620c638d715a3dc150e216f4cc42c44ccf2647b83184d8198622661095d03253c1545b8f717647d512044189d9660e2b08c70de498518fa3082fa4ada12ba53c245914cc33c7d3926643904ad7d47c898f71760e43e8ce19e20647d132164589183dc95a4652473afa23e8591b27684833c2650b236a78be893424b0833c9926c1480106f084185a114f126174810991f447c899162b58908591b24699ae20cf26c998d71661a6498973120643f8918bea2642c8d92b3421c8912341f55918d1235742496f109624a79711220624c9594f468427a604599c90fa498d091b5bc56a66624c894f116574cc9092b2e28d28b092b236724e09b914f23e46c5595b6041c9493223dd8d3325654d)
(br 86
(k 1 0 0x6d)
(br 56
(k 4 9 0x10909a4f46f0a622c3e91b04a678be9ce1242cc61)
(br 168
(k 7 21 0x9187d2348180948d4244d8a30de288468d72da9d83d08d4bc1f41904f8fa0a91b09d9032465d4be92f0de42c5162428d490a3684268390b20ce22640c6791f1de39c9795f5f41854f2920228d8398ba5bc2dc1c9232c231c33c5d29e3e8be8de116c4839d2331a6d48d94919e42c1753b27a30626a1240824c91a2639c5d92b2d661c3091f0ba13f23473a0608d46d4f055a4684899913212a382794f4bc1f4d097d2122dc8f8a342c31)
(k 8 29 0xae8c8a7647cb9a2651ce296d2ea0e442c46957664102abb1234c2dd2b1ce46c919714240a2c89592e257533113084a498110f0cf1ce84afa1095f42482129a0a4578a31642e81e63b8b30661bc2c8832765184993611f42c979562262cc4792f23e6793d16157412b42493246a79c5184030aba19e2e9472be3cc4f8e72041858f0b6094aca660b3185630558c21c8408de665a1061030a6620c9317e53c534cf1ee2bc4b89f37a124cc95d38a0a34ccb89890ce53c7b8cf1747d08b12b4246d)))))))
(k 0 0 0x0)))))))
(br 84
(br 38
(br 158
(k 7 27 0x32c52c638f7276584b890342c8f8af19e32c204db06f5649d9033125850f1596f440c6d93b15aab8948ca1ee47c8b0a74ac1031ee4ca6a624b087f2e2184378392ae19467a2619e35cc887babaa0865a722288790b4cc68519055916aa98d0516d4ba909)
(br 154
(k 8 28 0x61049aba00a18e5684f2641c854d2923e49d4f10b15a3f8189a929c29c5591f40c11b21647da915a145792ae29c42d4f0821e4cf0392364087b981206a08a792327647cab84d9662dc33d6125230854d2928295832d5d0da1e44087d0724ac7ba262284513225c458871664ac3ba1657c7393b39208a8f82d04533c7b89f0a24a4250bcaba39c288cf252136568a739227ca392b2c21f4b502d5642645b8cf19639c4f8d71e6144958f707272436871102ba806333c2e9263dc2d57511e35c868cb1e627c26cab0dabc87d072264409452442bc264b50f42ea5a93b15e32c4f8f31ae43c7b91f2d653ce49596f458457b6a16a6f555)
(br 190
(br 98
(br 115
(k 7 21 0x26456c23d1936c538af19621e184f70af1c4868ad97926649c7b90f3cc13279a5215340ccf1191e62bc5390e256464ab11947c23d832bed48b514e21c4c85d0ab1ee798cf2f22968f8aa8ce14e878aab7a0c2c484c85d0f20296f2528d86788d90f2043901b9e61366b90324647c26d0f03717cc486d0ca1325384d9031035c48f86d1962ac2f10d24647c7118912c13ca08dda563bc6b8a731eaa886a724dc41)
(k 8 21 0x478f333c55923424799271161268d835c9342c1c923049b8a25cb308126655ae61b62ad2b0f35042366794e0f20e2798d730227caf0db15648ca08a70c246c578da0db08a4998124e1dc309231022ac5798e1567b83888d8c224c478878de48c638b521222c8f8a708127e4244593e6581f1e625e8d91f0a21c493096184af9532465049389f1564ac6b8f726422c4c92b1b67784087910f16654c9791f19435c9326e46c4ccab1962bc51d2b18e2d44ac91838a3e46c878771064bc991711261c88c8db24649c8f8cb2c242c3191b25622cac89f29d03))
(k 8 29 0xab2d4554cf302434ba91924e48c778d70d61fc79867a060a26584ac6596a33d0b03096a11ec688715a1965b8c729c2065a85a132bc83084a1b4388391022bc2282ac4389914e2047388a1e60e74a4a9ae61fc6d9811965b8ef24e0a20a28d9532bc42d470af28e81854c8196627c9c94706a2ac8582e9392bccf0658ab6a4678af1228c833c40d47114918ef06539c40cd70db42c1a8812aa4e44f8cb31d451552ea2643f89714e0cf554d09752564a45d15e2dc9c83298e39c6b8ef1e61b4388391021151f03c91b15642c2dccb2f2674c08859224e5b52825cc2ad7504a2bc36839102114f7))
(br 148
(k 8 41 0x6589908784989b39c24d0b5c479382062c09471e60fad880109319ec49910259cebc82bc934ac46c858220ce368a290b2463dcab0310cb24c5d09319630839d4f19651d9d0791944388a1061e642d451ae2dca386550420c308c518e2ac9d8cb16e1dc328a207d13220c3b8b7196a284a0ba20c5588f2f224cce86d0991845b8770ca0a81b6a29572825c405156644ce92b0ca2dc3b8af2768c83ea3e0671e4b513e6f4dab8a5844083d15a0b48698d)
(br 90
(k 6 21 0x51c4f8db21658c5984109324451c9ba1e104a38cb314289390e654c4884888f0ce15c18447a1e1244cb1a18a95aaa2e8652f231cce84190f5745590d)
(k 8 26 0x2f22e635c196bc90342c638af0a092f216216b9af24643b82533c08a31d79102a3851d195e4a79232564e49388a08ab78872ba0e44f89129caa975065a1633c4c87d072204869130a224491b12e29b505aa282a613295aaa4bc739b524e132918999133cc8c85392f1333cca78770814ac938a3a3225639c77a82a281849914529e678baa1221c9585108242c6708193b5d4c494119455491a6e1ee3429598919e19685a36044d715bc799531534ad552725e4c69197144e435cbc9613025054543423c409a1226196279710e6102868458021163293e2e8ab04d8d725e8996f0cf43c8c88c9ce28242c40a4e0835051b574c504c86255333c7b8ef1221145d1ce27c658ad16e31c558ccaba6746849c95d24651c568cb13e2dc638ab604bc93747c091a1a4bc658671743e840d5547c8c8db1560440e2ccaba6297933a43c53831122ac818a33c8b1c4338a70a2246308630ae1f44889f16e55435))))))
(br 192
(br 98
(br 74
(k 6 20 0x14e2fc67a363bc5ad1f2e263436d4d0ab0ee289551ae30e3dc8da1e21e378378a7a3629c6d933232819090a52825d4a28cf4341151304c91323e55444d3928e4a479a9a20c1e8871f436893)
(br 64
(k 7 20 0xf3099a3629a7b9961ee4aca2a8221e6788791b19e3b887a062361ee89a76236a983dd2b51c2668786d4dc2b69d9de2de43ce7133414264458599e627c528ab0c73dc778aa9ce4ac27ccb05991b33c6512b2bab68aa9ae8f877a9a43c8195734242ca3845ad68f88793b5843d94108f28226d131635b4087a9a8f89b714aa97d5744adbd1892958d067b521636347b8ba86929)
(br 48
(k 7 23 0x5f39caa90b27633c4793251c3e855cf316c54d0513b2165553718e1e6779090b19752c2634a095d10e8c90935c35c798c728e40ca69550ba1e6478a71661f51f0778d7266228f728e42408a8d8f62064ec8fa3221cb094506a0b43b8650de418739031b642ca38da14a8684d8d70da36c818cf0fa8788187b1de43c16cbf1ee33c3ea2611f2ac8d8f7116294cb)
(br 20
(k 7 27 0x44c73837a3e132b588b23636c7d2fa2946341e97d14a136aa9452565d48da0608a6585595e0fa0f344ca78de4649589f0995ac4597d14a35c1a8e623e2cc9d82e87d22c12c5386f1cc2982645b26c4da1e4cc298431662fc799092724ac778f723e0fa458d714a23e4bafe15635c6d8c71e63bca311923647c5590d39c578d49962083f8650c632c228ab0b4368368a213226c87)
(br 36
(k 6 22 0x4b89b01f08a58c4114e31c778db0c754c4648f9ee4c847d6330e6782e80546c7d0188fa5a83d06a136168a50a51940c4cb0ab2bc00851026c511bc6d)
(br 59
(k 7 21 0x1f44d9326b882434478ba31c578379660d419e4c85a1464b84c84116a4cc6387f12e29c258010de738cb0b58fa55833c5d0de32c6390d2723d8be8a220c3683690e0399062bc4394d28e3dc5a8a21323e93e1ae2360e6288870de15c518a721a0044f8ba2cc658c71de1b42ac678a62d44a4558ef42493)
(br 26
(k 5 15 0xa32949988f1963cc3d82d28e5342e84b19e21c848a7)
(br 54
(k 6 15 0x9b17f31c328de1ac5111f39c11442c6da12558554849451442d0848e62e91b02f0a320ca985d21613e398778f6298228ab0ce39c3792e126538558fa23c07487)
(br 32
(k 8 25 0xfa1cc6b83e8848ce46c1ed2b25219e46c3e91640ccf14e2cc4b8cb1ee2bca7a1e07333c578b31961ec798a324c5d21a31c3ccab0992d44a41d04a0f616d1748f9030f62ac639320fa6d9d527210f5b5052ba38a5296131a0151cc3dafa2283385a1160283e8e70b654c3d91b11640c264739b619e54c930731e644c5585b2066b8af1961782064ca261321f52923e2269c91b21a0fa55836c7d4ac1163eaa60ca6bafe1320b4264829161466d8c71565546790f31a4343d03e86f28e6792b07d36c114ab2fa0b4528d708f87b1163e8ab1ee39cbe8d714a17c9707d1fc3581956b40c2accb09924c5789607f26c51)
(k 7 28 0x1f4a08a711652caa90b31a5d5052fa0b45994d1361441f41f4e720c35893028ca5194730c40084185140c6788189d93204428e4c91b37ab59d511f1ce4e481ada132828971160ce264518cf26e3cc6b95600440ca50a35f43f87b10e2a65749331a228219962bc5a84791f09f22c0e83d16635c26c511962bc1f4658af1164641696112e1fc6f0ae1ec438519265f41bca50020ca1f45f93719639c8f91b29a9483980a4345d))))))))))
(br 148
(k 8 26 0x36c9d95f1464ac991de08b3cc4d8db51cb7ada52d0512a19699899ac253c6d4b08848db2f232cb593b5b4b504083d43d4d01f54d32c498d72d653cbc93b2c26d50b0a52da868b0a360faa084caba23e04c95aaea364145a8ae93e35ca390d05a87d5741a8d692a16aa68a511a2ae4c84ca36878d58e28ad43c53d53146414868f61ce53cd19bd36a5f52b4d408346c1664ccf31b6246958cb43c46d0b10f35c32c1e8af0da2344da324987d102a284c9710b31b642c8d8b89dea294d04388a9a836c829321744a8350ca1e84a96a20a2358d06d2b4a707793256d0f46c8491f2c6414168878ba296a786528e50c9b82cc4d94f5153306535c32ea28cfa9e4248c9472864698d11b2049d8ab0b32d44f81e9052c2504b894521e858879052b4cf)
(k 8 20 0x950f34d4229c50ca16f39d631ae13346d4506542c44d091331e68182551b43c39ca094e0354d4a394b2ae1f4a98652da6d453ca992a8f8a2b4a23e504b50a2aea8c8a283e8991e61ea0a26613546ce7206424a292321a11b47d0f0d73bc5cc95a8e11f5ccb887f31c29ca393614e35ca28ef1e64348d97e21e132798d72561aea093314e18e194db0b322c5050942c5d4a2895a8e5b46d9130a546c51d0f46446c2fc950ca41443cc711b26c43cb521a28a35d19147424cf15508d25431d0f2122948289b1412a6554539334ac868e289587a5c51909594a3cc4c8451061f453a362363cc879131b643447d2b27642d353dda10828b521eb18829614248588f94a34a868daabaa69612da4ecb89531562d4a089114e266519bd16b20aa58cf5bc102828b537a33d5705a90558d03020932234c70b508d31cd295511e42423c9551d8d)))
(br 206
(br 170
(k 6 26 0x99aa63dc9b98927e53cd49712ba4248d1475846850f1a131c1689b83cd8d4149582d094e2833d1308d42d4507a086368350ab1ce47d7d0a22045a91b)
(br 148
(k 8 29 0x7b93325650ca384aafad296b28229ca79bd19e0544c90b105414a08a788a2ac6392604524ccb0455e41ccaf2ba2648f93b13e2764cc849913125f45742364eda52867b96d5c4b594f282514a50514615f42290d2ba27c2571432c4ac21ea286242c1283513e254051f40cb5149513e0623dc7d1244241c8a728246c32c858935142957121a28a3287a1095b5ad0ae97d2949d85a15d0cad28e735a42c4a97d6d44083dd5d12a4dc2490d2da42c40ac20411146d17d2122cc3f87d12a35c739bd2d629c6791921646847ca521229c9990b23204a8694129e1f58d0bc97d53c8c86b0621ccbd89f06a0b43f90b20a234c68a2132204ad)
(br 198
(k 5 18 0x22642c478a718e0228795326e47c6136a5b4c49592320b894a30825272564538cf08a2b5050b54347b87d)
(k 8 29 0x4156f21631c9d98927e5f4a7863a824dca9828ac243cd28c246c8695d07719606239c81a662442f21cc9317e1dc33ce711b32c8692b012ad08a740d7d2ba5843e828e4a8656848792f2345755f08d91324c85ae612a684771472de7382169faf25ec6590d22657cb0b12d482cc652442dc5cc9f88a1449391910e156818c70d423448a0a20a232415790f4610452bc5e5b5272a28216b888129e5048192b2eabe96a0652765f4d282d11a53cd48c28f85746b42d6125e5ac3dd3b13b5c4a78489265f44ad470f3724c5842cd731c2125c48c92f236d08910d7574be9c927e53d6f1196d57538a11b3dc4c95f26e4248990b694878baa0a34a869890e718e4bca38b717e3bc9395725643d45147171694b992725643c828baa82b686590f16c42c5f8c740c5d45745f92b21242cbeb428f8c24e4a5))))
(br 72
(k 7 22 0x7b94a116559470eaaf2858598f61b65a90235c318ef1e636c4f88d04419e308b61744c93b1d529c1506516a20c4c88111a1b40e87124c998678651269e83083139c282528b52ba22c21630a3e51caa89f26a1fc24ca71022349993d32c1562d44c8ba94a25c151164cc9f8f7232234d288121a4f58d1a1156828ad)
(br 24
(br 98
(br 60
(br 73
(k 8 24 0x848cf0ec33c8f2fe31c7986a0ba0681108201433c650af0dea995d07220c40c5792917f3cc35267a3620c2b86789629aa98b895758454cb0b1a11e9c8c6a6e11323642c6b8e7534a996131c5fc8f90927254d6d1140ca338f310626ca98d718e0ba9990219e31c1148f0d62fe4d889a7208a068539060cf115530453cc959320cf17419ca71163bc6b90b0de424418811323b84caaa06b93733c958571660ee3384c9ce07c1a8ef0ca266578ba20c43cb52ba0e812c5d19e5546387a04646524612d7107a4bc959092da204948b3216145c503a0d4ba9612aa5153d0af20626c598e721636c2cc8b0733cca5)
(k 7 26 0x7336c39c6d93623629cb696b30e8182e84b2261ac29857236434388cf18c1b635c849321dc0e98e11e29c6796a1f4db1de0fc258d716a42c7986309e17c2b8770a2074830830f41a8478ca1ce31ca50a747c14a4d83d2520e42e9470de47c3286b0ee1cc6797e0f333cb306f11e65823cd723e11e47ccf10611e40cb31de19e5f859a560d43e8a722c294af))
(br 73
(k 8 32 0x10223e204738ab2fa09c1f8470ae459050ef0e2528c721243c0b6204710dc0284586b8de1020d92b03a0ba298350458ca5585287a1781c45d12c0a887844d090d743c7128e4141e838933146798204d74ac2045b1141944f0458ca4f8529060ba194b51a92c255419e35d9b23e42c5a815106175090654f42946f36a1469589b20619e206bfa9e0ca3b83887a23614a9491f22c1bc35d0904608aa089b09e0542e8c6464670d708d95639ca390f1de16c5285f11e4dc7100a1560a84098e08ea79190d718e294339361bc128278ee19e5a8378770742aa3888f0f431c832641bc390e648c8c90b0b647c778a32364c8b319627cd682521a2ac2b84720a14c378c706e2bc8497d1060d4228651441cca7)
(br 48
(k 7 24 0x878d723644c918ef1b6132116678ef21e2fc294678ab1ae4789b1b679816c991029584c8bf1361dc8308f0b32046b8632d628c4d86b94a2fc33c7d11b31c418419562d4b692b08329d03204478bf07a6345a87d29a414aa86f0ba08f22ccf09b51c638d720617e919711b61ee4f48f87711e51c998cf07a1bc2884b0ca8c847a1e106539ce0711564788b1ae1ae959190ee29ccb)
(br 40
(k 5 21 0x26c9f2648f883204228cb16a08a5591b18e2fc5990915e0941683500a5c41e8a3)
(br 62
(k 8 28 0x558638f72e24f87715e29c5f8ef0479962bc5f9e61024a41e8672a620c8c91f2362ac2297139c51c49d8d14d43c9c9450db5c41e8818962367b8638ee08a518cca0a1568f8aa9de3cc5548f85d2fc9943c8d9292ae2cc778a311e32c1783593e5bc46d7928e2bc504f72261568f86d94e14e458a092721e40855a0613e39c8d8ab2d42ac6da12b682ace721e21ea68a30f32cc39cbf1de11e6587715e6d4a289f2aaae82484f8e71b62bc6586588a478721032c62bc3b8cb08339c26e4c95716632c8da1e236798a3362694b0855d8d2362bc5d534b6848c9f5c402855a0a3321eb5a1362aa5349907218c4087728a55c46ce70339412d67996621646c8b0539326d889a720f41150515e0e628a3283922636c5783d27c5ac228812accf)
(k 8 21 0xab2044f8848599ee36ca52062d42045a99e13b2049b04f8b5204528250ce7384f48f13e26ccb07787120c3463285f204aa8b635ca385f1460f49c8ba4ac10233c8f8ca1cc1e93e13e0bc2f85288114617425a3e0b44d87319c2045299609433c1949f1de3dc6b0ee2fc8b1090e40cb3dc1c46723c279090a528c28d0308f082398408ee0941c45d08114632c2e93e15633c4d84d881a3e3291917e1dc128529960e2518738ba14a4f95522c194b514f0e46f14e3b89b27248c979271564ac8f8bf0ef28c23d0f1060ee7b85198e14a3cc479ae0d62fc2fcab13628c5a8ab9b62ae418c740c24eb992b1ae4f42ad0d24643c8c81486f26c1747716f2fc5a89f05d0741c42539c4ec478a313e1e8a726448caf))))))
(br 170
(k 6 20 0x1053cc8d92b166166408ba16e16842c0504131c8d2ba35da118442c5106596a4fcbe83524c8493d21626c288710fa22c0a88d14e30b1a0fa1c8ad)
(br 28
(k 8 28 0x11a13b23cf32121dccf08d3dc2b811ae296d2fa828c228a5381845f94f1ee13c452b229c2491a3e87736a6850f25615e129751024f4498a50932ea07d1de0fa738932354510218e5286d8a71de2dc3dcba98e2ac8f08d045294bf19415e3e9752b25349a9791562fc9593d0f321e4cca50f45e4156468cf17e4acbea0a5d49e8811262944b029c8d14a1e48481e5451ee564c893d4cc6535c9c8ad0cf14a29c9d91f2123dc658ab15e2fc5693527c2958d)
(br 154
(k 7 24 0x792d5a91a3294b793b1144586b05a504679bd2b229ca69754f4248510a51744f4578ae95a38818e5688a44c8691b092014538b5052175791a916a0a9290228f32061043b89b28ee293b2824ac4f9912b25347d00d6d414abe9790e21744f90d0921443e929094126309571ae32c579b520636c0281104a15c5589f27a29431c8d2de4ec2886a0c28285a93d0fa1329489317927a658948796445e4af15a5643d)
(br 86
(k 0 0 0x0)
(br 156
(k 1 0 0xa7)
(br 30
(k 7 29 0xde47c778e720a126638f315e264658bf09320c3dc8f9052da3c84993e52851049a522e8498c71e628c4f8bf2e247c8182949332c5aa161c48682e86118e264a796d0a2a287d03e9a55146b99e0528998ab4ec41929184578bf0e26648689f19ed087d6b42d54d1915640459ae328f3052528308e208a3e8515e4264102528b31046785d05227c2883508a1f4868716341742d4b68fa3581f43283513ea293d0878fa2bc6589313e174168b3414a7)
(br 18
(k 7 24 0x5f8828f31c42486b19e1f419e3e8638c2294028529aea284c93e0fa4182e94e144414035a36d09293626d429805184828af0ee25242c7d2f2a28490a220a1a8f72342649496a1a1266744d29c536a36c638831ae44c46c615c4685a90935e54514542c7b93b23e40c8d16a1c465)
(br 148
(k 8 27 0x16d16a132738d711b17118732cb6ae25285ab1ad280e93253cf705d4645b50d02e8ca538d2a3e1f414a498450938bab68a31320745c47d414356b8a166b4a08bca7a06d8d71e628c5b8cb17e5289914e27da515e1240a9ad0faae86387d5341262e8651063cc6b8d60f24144d9471ae4f45799e11b1162ac4f8610ca3e82e87d15636cb789f03a6d473867a0ab891905d0d41947707942c114cb29a16646ca551414a3290528a16831c9323e35c7990b15e2ac4f8a305a22c678b335a20ca690514457435c10f2dc6518e2fc918ef19612673891a0a21e57865b6a1ae52a8a644d69bd31a15e9e93b5c42ba32c5990b13253c358a719eb894127a7b8aeac25348d0cf03a434a093d2da2ac6b88d2fa29481)
(br 210
(k 8 27 0xbe90f38a5b44593d185a11020bac6832a3e31a959092f21f4798d713e2341dc32c9323e57c8188588992651c451025b4d685d6348f92b20a6d4575714ec4f5a90d088dae27b98d15d42c82959266b788997123620d7913b3cc3dc1d17d256414b88d713d0d724c8daf256441b461ee4f94a2664f44c8c715e53545031c8d9b55c4610ba534c693b0b72d45149913e5382e22ba266b89ee29c31c9b03a174de93d1845ab4220c409a913e05ab8a30af2ba816a228c21740e8710fa093184650934144150912b20a2644f88d4ec6344685d13e8f882aea2bc818d6032a8a4dc4d9264cc259051de2e66b90b1e60ce9d8e715e40c2d51f2ea27ccf)
(k 8 30 0x5bd716841157d0b720a5d4ae91a55c4c8cf1361dc73835684114d48e20a40147d10207428829da12662de739030a232a8a34239cf71790fa535ad1a120a12c408f70bada843c22b425a8998d712b1e60bc939132ba35cf721a2eab690f07380a82839d3351431d032940a5a2646ca55d4829bd19e29c22a7607714e0cb234930cb42c1e4350921c40831945396d36a6846d84b13e0d57140c1945103a2ae16881132295450c73dc23c7b9a12c2a081964689f0d646545156124288f72bcac94d4f42ea27a0c20c28593f236b894f0679ce32d79332a2839cb99035144fa664ec8d1332942947915e0741843509214a3881ae42445aea1044184903a2bc2294a1e43e8a73dc4f439d0503a27c2d052ae24c8b896a204110276ae8b527ad085d19e5f57529a1f4538452b24151f030aea1752d41d081414174f310635c6d5790221240ba2ac8687b5d42986f10622c4089919e388a70b71143e89f11a3dd8d)))))))))))
(br 87
(k 5 21 0x730fa4dc868c716e2ac1481106f0e4478d710627c0084906a2b4bc8a512a26a574da9552120a46d)
(br 198
(k 7 25 0x42c2055543c958d70ce20826541434f319e282b69792c25c5871741f50917d414638ab0726295d2ea5340883d06a2944a842c5291f12713c2896d2ae2aeb084c99e29c9521e1164253708f0e414e50495434638810411743147d0208ba828c212a94852c5748592b12640c991135044a8959415b41cc5d16d1f4cc8bea121027b9390b69025c44a9092062098a4dcb094d252228ad)
(br 62
(k 6 18 0x7990f12a2045a81136a4ac9c86f1561144c84bc9929d0f36c6792b0a299eb88ba42c228c49392acb09791050e41e887822082ae9ad3144189f)
(br 46
(k 6 24 0x4108b24c4d93b43422c2d8e625c8586b8aa99e408378c20ce1844991e236538b30f66286d15532c4a4b729a5d44a53511b2525a822cc5126bc84093e1944d435)
(br 32
(k 7 35 0x195a13322ac8d9892264a93b20647c7b90d2c25744a47b93309b0fc5b8950a62ba4c80c273ae2be93b1962e23149323e20ca50398ca1c9090956f419479b5a147252b886a06512a4a4499ad314ae93b21247db511f0a53dd750185b5514ba88335a47c538cf072168308c54144acb5077204248255450f45753904a9662889ca6e09940d5526a26a5694d)
(k 8 39 0x1160ca22842c818b6971232d890f0a20e4a39231ee504de91f5f4950994246110f6644f85b8611b4c88b8b424343cca2aba0375143d0056b5c50520c21a9b51870caa68bcaea04519e6845b89926e4a9cd23e6d4148351ee424869752ba6b436b520ca02f5c4195450ce3089f1166a4a6a0a0c2168629020721566282d0ab414cc95d2264248d9c907a535550394d404788a3090f5f44591b2527248499921a064148492ba24c4f83d2ea6d49a96a4e43623693b19e0b42495735a0f4828350ca4cc958a7382724d4991312424cc9bd38a5c49c97512a5b4aa95a044cf75d48597d2da40c9191f21a43c2daa291f2762fa4c98a4240a4811845d41aaba2123cca291b0ce14c8f95d0221c8b520a01a98a424829751260a4612765b4cc90b23eda84aa5207393b0b6ba8c24348191f1790b8b8a4244189f0526290b574b68bc9710c6414cc97538a46c08a8a266498478922e2948ca4e4a5)))))))))))
(br 76
(br 98
(br 115
(br 85
(k 7 26 0x7306b0fe959372863224184194a2dc730a656c359372e617c4787f11f22ca19e610a1cc9b0b51169389b88fa56294f712723e17c4783baba26cb5895a864dc618cf19c4ad5717e0673dc56c3095111e4ed1b19e4a493a1a2aa2369593f1366d830ae235c9e85383f93f4ac124bf2862d65e5510834cc604a526e4ec8f8d71868c84192b40c0c44093e21a3cd39)
(br 91
(k 7 19 0x419b61061dca98833dc435272364ccdb14f3bc43d234ac36c8f03398647c8b0f729c46caa84314e414179392461fcbf06da4646c5390521e1ee21e8d88b29e2fca9a564d93708d90f30c931232fe19c9f08b1de2369594f0f72fc93895a3e41422c878fe798878ef24e47c4f92b2523cd3d11907943c4ad5b2960ec1ac4307326c309872a24fc4289323e22cd7)
(k 8 27 0x4ac5f416ca70ce3bc8b14a1ec5392f2525f8aaa4610e40a361bc25e9591b36c4ac15cf70e654c9b86f10e2fc459274649e88f09392b17e50c3c92f2ae868f723e4dc3193351c16a8d92e2de0c252d0d5c40731165551b1de6188d9b649849826d5546cc7061a56828434ae9b64f49991f4e40f21cc9b0fe53c938b5306204ab84f2664f423c1851b21a1272d49ea526184d98e27a4ba1e1de0bf55445a3651ccf08d8adac651ca709b2d426c5298e16a5f85283994e9593710f28e33897a0a818a190314e1cc679291de47c5f9ae19e2d43d8970ce4148f90d1162045f93e17e2768d92327a43ca092910a33cf3)))
(br 129
(br 85
(k 6 21 0xbf24e1dc44ccf26658c6709e14a5384124e12731c4316a4cc61a3e17e9b848c9398e4cc9b93617e458a993b4fc33c539b623e2fc618cf46c4bd710c704909a4fa3209e798258932e24ec978538ee958d3)
(k 8 24 0x10f31c16d1b0c221433c7308798eb892718619ca886791619e31ca3157186a38ab8cf06daae6391e23e48c6392708c29467863a365149b8670cf30c6dac612646caa87734c1066388f0ce28cc187526c31c5448f1164dc699131ec2fc9192710234c51c8f11636cab9e618e43c5191f12644c798cf2764cca696b35c23c33c9387b1b6638732d630c0e631c31106414be94f2a21ec4796f4bc6f55510b19e30d1f0678ea30c698189b68d86383c88551cb587323e24e859ae18e18e8788c8d7184464cf23627a85a760bf1261f45198e1241d4850111fc31c8f0e647c9b89507530c69a4609319e1ec9d84da3228cc726629eb585d29a34c28e8ca8a49c33d1b1860ea1146193748c4dd051372aa6d882538878d730e20c8288b27e4eca39271023cc5a92f0932fd2b04192318e12c408620843d8f31b61343f88b13718e5a85f94617e2881cca730c9f))
(br 143
(k 8 27 0x5fa4e28c3f99b276559166b94714d4e44f98b2fa2a65286ba6e16e1566b8934a420cb50a315d0ea5acab07155c24d3910a20c4f87d16e2d4c70a30e620c13ccf13e16caba1e2166193311e2b64ec519de1863bc6b93709331c9994e116a791910f0a35cc43d0b23253c528ab1068d88790b23695841833a561dc5f8d730e27c4f55f2767b8574ab0ab2dca395526643c858a31264a52311b1462ac3188711e49c9984d10a1cc4088b082a5242ca983ba362da47891a665b89591b3bc55ca988717e42cd70a311e55c28d1b33c4a48593e0232ae3b893a0a13c6b9334dcf3)
(br 157
(k 8 29 0x1468794f11b5549e86d94e27c9c8d7043c538a336c7729e22d2b11b5aca38ef1874cc27a5585d1de4dd131e60a743c8591314a6984293d10e23c6d8a525629c7798625e36c99855c771a62d43e949186878879e62c68d8c0a9e3029583baa22d6828229094f5290479a630c6d89f2268c8778f348c1291de4f4a990512a3c90934c5a92b27a4a4a39050a622c338826d8830b523c3bd130cf1441dc5384b20a15c9e87d31c46c6988718615c2888f25644c9b1ae10f2361cc949491e40c55126e084438972946e48d8971c418e23c9ea265584f4ef2fe918878db28c1466d9231de4ad390ef3cc1a63c81e4d329d0b04ac2e8cf0c4a88854a40c51b1e644c8c831c315d428885956535810cf0c33bc8992b20a42c6b93d1363cc8124c21e699052464e428c4d94a14e858538d33dcaa87b8cf0f723cb50a72264f853a5623644caa9561b651cc312918e44c2d51b10f4f4ef0933cc5b)
(br 73
(br 185
(k 8 27 0x1ae6d8c70964342795620c5b4a32b64aca086ba8e42d1312f2264d83891e2d42fcd312f29ca79330c746c61844c4d8772ae53c9491928e28c539b6678cf34c4a94f18e2166b97720a25233c6b8c731ea68638cf0848688f0b52fc2889722619e5194710230c1e41349b2264149e8d711e6d8cc8e22160d311e318830571dc310425285a8979b625e95a72878e093d0be33c6391b17e54c558a31865b85f85b26e55c699391b61bca792f0a32ac2dccf0a335c8290b0811e44586b86329416c8f3cc15d23)
(k 8 30 0x10f2ae4bc698213cc829432a29492b12942433ca70f328ca983b87336c28a948a214e2d48f18e21e3bc8104788117e434c794343cc312b2ac5ac5597f07719e6d855d293cc4a509079aae20d412a617e4a4a30cf1b621e798534cc3ccaa963252a8a362962aa95a7a14a21e8d8e227e1dea985589735c5293721e3cd13063a522dc3bd51226062a38ab03135c4a5050772aa2fc8794942443c6d9472266788787310a4ac828d71562aea09e62a64ad3960419e2dc6ba1e1fc558c71860cf134b688328250c958c317e2945a87346c6988788a424a990526c1dc89a3216e9190b))
(br 133
(k 0 0 0x0)
(br 145
(k 1 0 0xb7)
(br 119
(k 7 20 0x771b69495f28e6ac5389716a23c30a1e4bc36c978b718711e22c1e8db0a64bc699e62fd1b0f3212938c702b68d8c23b94704241446d2928c43cc30574f3146948c32be5044a52f0bf46c5c44d2fa16c1dd4f36a5d4a1a1a08514e50cdca1e9e913)
(k 8 29 0x12b1e60f319c36c9593346c4f89711b33c26e35c671e651c53a1e31c3ccbf1dc1e61b68796e31ca98bf1f426e27c9596b0f629c639831cc99ade252828a591b24e43c9b8bf42446d190b718e1f51312b1b63dc5291334c29c33cf330c3cd430db04dc612fc6d9270db3dc3cca799e1066394346c6989f27214f14e8d84251c2dc8da362dc5a99e29abb8f712b57ca385b8a74bc3f88703e96e408970db27c4784a4678ce27c4794720c29cc71750ce5284da861a610851cdb19e5186997e19e6181374a4b71dc6194317e34cf343c252d297529a554478c7042504a39372a63ccd70f31ee5bc4f8d728e06da12d284197e0fc2696b0cf514af94f14e58c2d93343c1e52918650c109414341a694a0a04549)))))))))
(br 123
(br 130
(k 7 20 0x4cc5f88124e4fca6a3e5048787996f2dc2fc9395353c3cd4b11f29c2bd3b28607f0e607d290ab2bc4884928a9b94d2568c88c94a5045b848a4e11e30894902286539b609b36d2317524656ca191f1ae0ab504baa56292569370c22465f94d42448c5f8a72f243cc70b71535b45394d26621e2b53b093214468db24e858948478492fcd3)
(br 186
(k 8 22 0x812d42c9231e61b44690b12b2acb523e0bf2d5130bf42c458f314917e69855a8a14a6b8c20ab294a70b527c31639c5a82d0ba1ccb784aa36294610b2434b71572f248c8f9c50931748589a1a10e222cda8b721626c169232a229c6b8c21b44698e0ee0ee47c269ab29a53c9596a27ce088d4ec47c4d84694d18e294679235458d04092a25cd69791222943988f0926ac9387713b1643695a03892a294398cf044af016a762de8f94315e204a285112639c5b86d11a534eaa7a2360a736c5698e23c6b813d1b2bc23649a661369585684da3631d13141091a3653c4f8cf26cbf11b47c2bc16c933cc0e68d8910bf44c4ec4192f24e678af0e74ac574d709336c52ca89e612617e89b161b699897841a768695633218e8991b14333c9392b24615a6d8bf42c75)
(br 154
(k 8 28 0x3788346c878579e60ab9b6d38f31562dc9311b50c4dd5b26e33c2bc6f2ae0de5689121e084538b516e8d94728649cbf02fcf32bd2316321e0dec3a7629a9e8798b711656c93a9e13b69cd313b4ac43c938c715a15a959ae087b0e6243a8db1e65dd493022bcda93b29a4f5c11574fc5750b0a294d03c14d5107b4f43cc6b93d1569d85753d504d58a0a562446986144c5741565f86f1de53414cd71262788715d27c1dd2f17d2dc2fcb515d55c4893b14e4f48792325653d1f)
(br 143
(k 3 4 0x4191329e1bd63)
(br 162
(k 8 26 0x2944acb707d12a0ba9489b1414ac8687311e1157314f4f4b70456849c87999e2ae5289110b1e66b843cbf2166992621a23255cab27235c4794e36c36c48c858850db2ac5cca524ca38b72720ab3628c97127218cb38cf29a1f42dd4730242c4da26639b51571e64ac6d8ab25e48c55cb70c744c99aa211b20c46cb69b521a6852b26633c26cc72864dc938464b751c36d230bf29c9e891272136879ce026cbf14f24cb718e2fa5589146caf90d25e0954905ba5242c6787727a2fca493e2361793cd510fe4dca78a70d6091a5204295a364d84d8de0952345397b2564cc49a7a1362fc479161366384994a29e21eb99b626626e899ae05936c6388f2f248c4f8d706244c9ea3212a2522083d0fa1c46793713e5449c95609488a22c8cb8a5f41f48f04212b2266646b862604379366d424939246232a88711532529e8a712b36c094151343125c44d434af)
(k 8 32 0x16d36c3a8ab1a6136858bfa46246c084da261b69584dafa5e48c863826c4a55d184a698d09b1562444f9291d436c5916d4ac33c8f12914d2ba478ab216424d30c08852fa2aca48c26344daf21364ac919ce15d6849b92b0825696a10931d3d04995a214d710b0752b4a7053aba1cebe96d31a524a688f15a16a9496ed281049b28ea88c6856a522885f446d490e63cc6b92b2122049d9b55f49b90d2be5b41486d0b2104b797914d524289092864ec778d74a42d425694a78558db28e27c418f319e7388d0ea4f4538ad2543e8308948c08971e62ae5745696a2ac9314e1567394d093425a51095246e55129e504bf09b13b5749197915d5f426d5111b23c8490b30234c899191340ea1888982b51b16f36c9b0db2ac4f8592d436c35cab4f44dc6d8e221e1e42c8ad1442fcf304293644c3a93d11e1cc7992a1f4af))))))
(br 103
(br 90
(k 8 26 0x41a1e898c305323c558ba8c744d5b1565bc999b622cc69512922bc43ca398d2b6204cb97d34c40d5702dd7332e4e51315e34c5598d2de54447a5e2e684857a4e10643c479330ce5449da3e232a788991f42c23e5b50b14624c9992734a51c6d9194a414d23d5546c4244251f39c1849491f216174268911ce50c3a9194dc4dc619031062a28590f0a228647c9b8212aa14448859134164418910f242c288db04a464879370926958d11f11b36c498ab102be84987f26e47c81a262169495a2322328988b2de1228d94324e28cef10b076236898899de50c47830d1b39c1844d51b40cbf)
(br 154
(br 34
(k 7 21 0x1810835cc40cbf18642c4fd3b0d70ab40d272921b626ca793b2bc31d470d721686856aae34c948939de1412ba6da364dd510732bca38b72d6184949571a6292938ada8253c40d0b0af434574c31516f424ca310b0bf4a5a511f4f4f304f18631c3c84d2ae186578d30bc98e9e827663862538ab9bb1062b56b0312fc5e4b7040a521c45d15717e5ec610614350f)
(k 8 27 0x5ac47cc316e29c6055d147504af94f06b83e98e8189b14e316b783a9262dd7311f4dc31c250ab20653c4d8a71b631caf09152c1d543081a3e798d305f85fae62e69ba3e134a18d328252cb7a160c34fc9b91f14e53c63a762aaa4831ca98ad03ab9aae1ae07d5050329a52c6d9571e65f4a4a4e22640d4515112a2fca09a524e2dc5394f28a5f4ab94943477946574d1987342504be84d0a62bc1d4f32f2054249631021cc6388f0c726c694ab9560db1d4605030e226c5786db423cc488972b4868a48b99e631c1dc3103cca31d44b97e1342516e8d834246ca727a5745f8911024dc2fca30c31745bca18a30ee2fc9f21a3a8a693d28e52ca196f12625c3f94902a1cc818d30a718446c9121abc83096e5150f057a1e47c15a3997b13e22d8121a4f4a79511de42d29))
(br 86
(k 7 27 0x2363394331c9316c798b19b651c472a60e61e49b12f54436ca989b276858970c713b36c47c8105723c0c9472a6c78248ab25449c479531fc2bd7911f2262fd3702692e1ec4087f12a11c711d40681d06d8ea30c5907a12e1049c9c50fe54cc693d23e12e6382107a134250332bcaea3a9810f210489843c4bd1b2a62548c8ead098d03a0f5a50a224494845)
(br 140
(k 5 18 0x50c8993b09492a8d88f17e22c6392f13d0ea6d92723e544558899ae186488ef14740c2549f)
(br 162
(k 7 18 0x15b17e28e2bd03234be94d0ba2fd130af39c53817e79b4e2dc579551228d836c638771ae2ac8184297144da71034f42989a22611c8d90314e9385791327c3ccaa8d728e4f5510545135ccc09492ae15e7994727a4a57b15115e29d4f147051d992ce49c38861715792ea4bc169514342fd0b)
(br 34
(k 0 0 0x0)
(br 148
(k 0 0 0x0)
(br 210
(k 6 21 0xea1331d46d8b7061276c6a364bc9e95546cc89130fa1642482d13e634408b735a5355d0898ea54c778a726e13663d1b16e6842e8d9b1a2fd0908525ea3881a1609e956174ab90b1d4a4861236938a38c75e4be90d)
(k 8 23 0x8b1d4ab0c730c35caf14e2dc779091ce18e8594f1e617436ca38a986ba264a88198e53c848e71de13e5f81d4ab23c3cd3709ba3e31d0b103063a0618e859473423a94f07527d8d0c729e538a896e1362264a8f326e31c2ac832161f44245d14e226be8a9a9e42aaa00c4a798e22c3887317329e36caf1d41697d5544781365255531e3a92a5e4408539220ee1224dcbd84f09644c9b11e254a19560ee2549304a68416aaa5fc798872160ea2b8492c663c244ab2f25f4bf05d2b65ba3615e24c17e31c8f97927220c998ea40ca705398e4cc85b421269e97d0bf10b31cc317551c1d4db07527c46c810612dc2dc6186b12a2de47d1b15e1dc3e90a8784a94718e2fca18ef29239cab8a709509b30c5fa1e42ca78b72fa8688783092a35ca385d0a726c4785591b2fcbe83aa1a2dd27)))))))))
(br 133
(br 109
(k 5 13 0x4990f2eab993f2b45188da4ea38d714a24c9490f2262865698e1fc31cb5087a060e66b95f604868b7)
(br 129
(k 7 21 0x5a8ab23e1344194f1364f4568568d310626c458ab10a1345aa364aca39270e62ee29c554a0a3648c29d4f12751462d3d09321c3990f28e6188daa620427cd704b05f9462ad231021e45a8a50ee1535549b11f17e56858cad49c29d710bf1845bd4706717e25e47c9b93517e5e4378a329d0f09b14ea180c50f23e1bc3b9371043e94d20a514a71562d4218918f60f6258712824983a82d4752fcbc94524e50d1b0ad35cc7)
(k 8 24 0x949351291553cc5549b96f2a243d352ea46d1f10513c1dcc32825b84f8ea13f0b74a51f12926c2d93312925c1685baa6126528b793e1563a8c32365684982796715c4fcab1555dc5ba3e35ca38971291241dc67082a523f849a6e52cf307e434bf0d723648c958c32a24cc55a8a15612b5551f2140ee47cab2861cc4f8ad31c2dc25e47ca893728e4994f13e13c4888d10625c939335cc244ad29c35c25e6396f09e54c40873116498ab2261ae14e6387312e1f4b790947c9593f14646d3b01f41dce096e1cc9e8c35cc2fd5314a1bc5592327e498a313e1fcd3035ae64acb5)))
(br 83
(br 48
(k 8 26 0x558339364f50f0ee0b1a8aa3a3211c8f94d02c92723e414411d4c727e18e3989191f2329b88792a8192b2524341b69f92b30e5444ed6313d50c2549aa1a7789d8db25684831d032fc20c53d551294acb890f1368d84ad0f11f46cb713d25228c4d8bf08512330c8697546c2153b14529428c7f11b36c36d0511b2ac43c55a067385188d88f10a4a48290923e49cc317543428c5b9b60e6818819564dd330514baa328191f2664ac559ae23618616e8294326e235290828a54a4bf2464f4478d715640cd3)
(br 32
(k 7 23 0x53447cab07529a1144d9030e6414e715d2669b861b4a13631cef10335c43cd30ab36c17524e8191931c849331a536c568b717e4ac40d1f1ae254a68d31cea380d681a3e1225588fa1e1cc36d2b1a635c47d274d42fc63a8a15611f1ae1d49aa0636c47d271034642c93931c5b90911f232778d31ce5353d4bc4288323230c1dcbf0ea4143994707348ca886d883246738c724e187414a68e7232544ef15a35c8498f1632ac2369aa3e4dd29)
(br 74
(k 0 0 0x0)
(br 82
(k 6 16 0x1dc568ab1d48d8e70964143b8478db15e20c592521b66b8179de0e66982c85b2442445d0472141dc3c8c71562bc3bcbf1b61484287911431)
(br 158
(k 7 20 0x18e1cc31d1f0c45794727e39c6b85911e3a8850455142063a8619a608a5f8189de1867386384a18e4283a95a08419940cc728aaa96f23e24c579ab33656cc582f0ee188592664ac778e75d45ba1e0ab1d4a682518e0a4428ef46436d09)
(k 8 24 0x25e2fe08a414c30fa49c9b27e4143b91f1561cc9b8532564cc8c8ea18e5f88f8c30312ac5f9452564ec9793354430c9b8870de2151b0c7091a8e534ada0a5544792f27e4d48d9b6818b7015661a663b92305789b10a0843f89725e4fc95afe4348f90f51c2444f8220eee08164489471360b486975544228398fa518ad9231454ac9d8db1561d48f89f17e9481d4312322dca284520a43c5591f1474a48d39c147544ab95d2e25049d96b0e647c95873a1e818ab35c07709a124a686184d0452fd450c49d9752aa09410882b1a879510e62ac4dd0334c10530d2b24e4bc6d9232a25d41d51b0932fc128a490a20a4788798e10f4d42fd231a60948492f16e4642290511e2466392b51c0db46c3121234c979351862fd5505b8624cc464c347cef))))))
(br 73
(br 99
(k 7 27 0x5f89b2762363bc9d9861ce3b8878e250c898aba062ae5588755c7792328e4fca593b3064343887d046464b996d286504a789b0ef30cb890f0f64184ec5793655c978e72a628c5588f36c39d390830ab1dc9e8a329e5149a98328223c3d8ef10a26cd7)
(br 143
(k 7 27 0x4cc3994f0568970ad2bc419ae294554a309e24415e22cab2fc9988f44c9189e9de4643cd0f0ab2fc6b97b15a5e43990f2764d4428955acae94d29e4f4a991921252d2914f2a69583a8b59c12564cc3a9753cca792914a5fc9da3612220c4a50f30c1ae9b93d29a54c398af28e204478ab98643d03046cc31d48796a09516e2b4c314a4bca392310f23c30d2926e4645f45a97508a214528a32665345f9392ac798558c34144ad3d0f335ce7)
(br 158
(k 5 22 0x22aba9a8db28635c958614a4ba9550ea2b4a688122606123c9491326ab798b25e2dc5f89995654c2ad09)
(br 148
(k 8 30 0x2dc4b89a90517b23cb18a30b746c5294b0b74ad0f1ae26a8689aa762ae4ac57a4654c254c30d31ae30ca98e614a8c9572b65bcc393343c434b72e2534a895328646443d470c329a9588b1ae4bc15e258772a628cd313717e4ec418b748c1350ecbf46c3cc698a523c4d4953bc4dc56d2b11e4bc6b83d21a1143a8b69de4088d8f321e2043b86136c4d42dd1b2ac43c414c312a23ca19371ae36c1051457f2bcae811b07d7f2bc4511b2fc5595310f1d4869ce20a5686990f15a2ac868852e2504ae94d2362550902e9b539c578d300f48f34c6193512b36c4d54f15e25651a1e20ca184b12e21e21e4a88b212434bf0ea2b4b5)
(k 7 17 0x34c5795508a20453489aa216ea288d9ce29a558a89b61868188ca6e27654cad0bfa367983ba1e0d71cc39cc310f096478739561cea98a38774347513b21e1de9b8e71465cc55a466b90f0962444193b2a61d48185b98626c1864088f23239c4d841ba2414518d73bc2d50d0d736c1d4799560e730ca508f1c461)))))
(k 7 19 0xe24787313e0ec378971462049b840d8d27251c9f89f05b30c1d98e186b68b70b716a2b41d86717e7390f0ef4a430c5592f2b61bc5b8bf44c40cd713717e13e39cab09a316578ad1534f42da3b87324e27c3c8af0234d42788b27a53caea5217eba9e61532a27985a9ce4fc77879a52186878d729e4252b)))))))
(br 60
(br 98
(br 82
(br 172
(k 0 0 0x0)
(br 48
(k 7 19 0x1bc538ce2fc7320a51c188650f654c25839a8614e1d89b8fe2568684398e14e22ca18bf35c1ce35c5b86522cf306383150c339021471e6818d725e4ec39d490b60ce8785f8ba14e31c7716e10244c878c707650c8c91b32c9b)
(br 83
(k 6 24 0x19c6391b25e8789da3e4e4194e71de0c742c9590d19636cd71064984993d20a4dc869a61265f8620d70c43b020996114338832920441091915c35c6593d22c175270921065b87b0fe25c4a887)
(k 8 27 0x1ae47c878711a617c5f9090ce14924cef09d9261bc949860312fc6992726622cb308b3dc1ae1c4932bc6d8ef1ce40c6b919116498188221261081895e1d41d8bf0d626cae98e1065b87b0fe2544b82fc950715bc30d050fe266799291161d44d81daa234cab90f26e53cb68638ca4f4a290b1c44246f17d41435c8b0bf1d41c4f30951163985c5091162b8258f60e2514c324c27a4243b8cd98642c6b9262764b9272be1ec3f82492a33b720ef4247b8db19639c798d728a438638ef1e61ac2d8db1a646c8185f24e18e458bf1863dc3bc9b9ce1ec4a87f12e21d430378d726c4b8650f61dcdc86bade14925c2b87720c598c70b79861544583908a0f6778b318eb58a490e09713619422887276b788353c414b70c319c810351164cc328750be0a44d8490933cc26c8116e2fc41))))
(br 130
(k 0 0 0x0)
(br 90
(br 58
(k 6 20 0x5f86219e2cccf10433cdb17e20c1d85d0a621e4792603122c6d84796661823c23cc724c2b8f754c23c104a71ce939590bf136288959960db1664d8f60c726c870439b62cc610c706533c81)
(k 8 31 0xe717e42c19c4187d1265b93657c9d849c9b30c2b86196606d8ce4985b8ba5386f0671ec2763d8511861746103f2524785384990667818e3083b11e4d8af12b24c8705b9064586781d8a20963d8852540ae8d87395e434090a70638621446193b15e4d8cf0de136438076258a70c4aa93719e0ce144c724c2084206724c5b8a391e144088410ca21c0e8850621744590239c9590b26e50c9991310a0821ab24c3e8630be51c5132c175492461fc8193b1ee1bc598d317e08a46cc326c938338c733c33c24cb70e615c378d324e1dc659571865782e83b9ce33c6392729c31c228c20b3136288d32921cc328a7106438738ef18e19c26c8726e478096498a219c1444918620cba87329223c95032c931664a867062074166498b71148188503717433c871a631c19e3398623c8143c33d39))
(br 83
(k 7 20 0x1267390b214af8d70c62523e8872760ba266be89b1ce25e8189da16206a399e1de23c4387d28a18c3687730c4343d2b208210a4789704226c3b86d18e12a2b8638f64dc0d8f70c61f46714905d21e6792619e3786128e4649582e87730c40ccb10f3bc7b82787539c1d40ec9320c23e679ae1ec1d4872154d06136c11edc90d0f624c45)
(br 87
(k 7 32 0x1cc510ce4986f09530c3d86b0fe1163a81104995753c3580d0fe0c54d0e6288d70931b4ae86727a49c2582907a33ca484d0f622c2e8ae0d62544905121c26cc703a8b70fa34c4390a4248f12e0b70f324c93829051126618d727a2563a8498de1266787392e4287b0e4166498290731864a84291626c254cf09231c4103cd332da1d4b5b721241c4c321232c15cb727a23c45)
(k 8 28 0x1861de0308c32dc9b43c810ae12a378618ce18639839a0634c3bc5b9b61490a61c4a3a1e4fc338d31de49c3b8572063f81665b8cf4ccac8672761dcf70b74241fc678ea2126b8c70c30852dc3b92e0c326ce706b05b8c72142149707a12e958f32cc3b8450c21c81dc638378c726c3f85990619ca482104125d4d1f40e61944996e30c9391f25e4642986192e1bc7790920634c6b84d9ce2e8a78c30ae1cca485d097136408d71ce4387788d9e60ea4d861206254a38831b639c2cc7d0295646b8710411148b0c30a4a661ac9b1ee4283919e34c2b86f0f6062499e60f424c4a8ea10a84879a7212a41879a8e35c32cdb0db19e004849391142dc9709b39c184110e247861881a3e5241c88b19e4241f8970ee39cbf))))))
(br 148
(br 90
(br 164
(k 5 11 0x9f266256a693711b2cc698c311b4d4a38a6a1e2568f8ad)
(br 154
(k 6 18 0x46d0f2e6ae95d42c6d91b5fd99029862d4818ab6084d086112a6249588792b584a390d37a0950a26586124e196418cf03123e49858d2b24633c9391f2a2434e70458b2254af11f0931449f28e065b7226c512b57d)
(k 8 22 0x5f85123e42c1ab42d0f0511092c26d846cdb2662957d2da14a5c48caba7b8bf92b47ccb1ab30c47ccf07b94a18d24cdb4ec1162fccb1862bc36c3292649c2951f11e3a842cdb0b39b633c5f9ee30ca192327c4acbf08332c5793b12b36c36c7516d6e430e95943232a6865aba7b92726e2568f8859861b66388599e2160859267b96d11657c9f919246b9859aae424938af0b347c6193ed289d827cf72122faa18cb1712fc32d3f69408517452b4a33d1917d4dc918d5a1e27657887a3669814f36ca98c72464d82b92ada8bf11e22c43cc323e04a88f2e25f50f2a221c8695d6d4cb19e27c5f44f9027382e2849ee1a69991910a2aea688686da1e34c9596d17d4244eca991921a918cf6d426d271b529c43cc323ea38ad)))
(br 132
(k 6 27 0x6c417e7b863a762bc17d4acf726e6587f0f747da529424c41a36362878d713eae9913125c44795723e204428cb28e43c6384d1ae43475093544108ad1ce1041d56d0fa2542894d)
(br 82
(br 48
(k 7 25 0x2cd3335c55cdca1646cc595f10e52ccb24e48c29d190a736d4513321443d49063a92778638ea1ae42c8b0c74ec15ca489524646c7788547c1b62166b8ef1a649ca70ca1dcb183b2864cd050ef51c14e878c712b3bc3bd4707650cc307f1ae2dcf30c71ee43469887042d4532ca723e5f8624a717e4ac4ecf31573dc29cb717d47d35)
(br 63
(k 4 6 0x1ee1bc524a73721053cc91a3e1268690b)
(br 64
(k 5 10 0x12730c998d328a31c4ccf70c322c2b5430b315ace949)
(br 154
(k 6 22 0x31196b98d328e538adb421455f4c32ae236b093d04e47c2c2ad8ea332a886b02b8f30d61d46391f6a45332262414e8791f21a49cd881152411634c57afa30c59842c311ee2cc570d6624590c30f44a8ad)
(k 8 25 0x825786d90f46c4f88310e5385791614e8691f1e61ae85819c19d1b29c36d6b10f464868779163cc35d1f06b86214e24d5d2a25ac358f31168596617d08231c4692723247c2cb9a26cc6a0a0a28d75744189b12a044829b10ca1cca71165b8ad0cb2b64dca89472ae2bca494309f12a69857b0e49c34cef2fc2fc34ca724e31c8f8829de20a358f330c54425643cf71069795311630c9331206dafad4a321b693869a461a64f8879ae12343cef08b3cc0c4b89234144382cc618f33123dc2cae6858b887aa28d8ac2644c6a9e0c717e1644f87320a25c2d93b10e2361d80c4bf42c6d94e1ae3594312b22c164c309b04430cf30a416d24c9b927232644c49512c2e698d27a5f467443c578620ae869195741491f0d724e2dc0c4c71ee5150b0313620a50517150c28a42ccb23e35c778f32fc4dc7991f0ce43cb58c320a7340696321635b6a2161e635c638ef17e30d5d3125c46751920a43475)))))
(br 97
(k 6 17 0x10b2b44b9a50ce1f4498bf10b184bea8a214ce84d0ca6b4d289705a5b81e94e1668c88c95e34ada9050a712a20831)
(br 83
(k 6 22 0x16e1944b8730420b4228af1de21c6981644289b0420b4b710e0952661799e16e5f8498ca879a50af0af2346707a19e42cd710627c638738ea17118ea2a0a08a6d8ad)
(k 8 26 0xb707f2bc29e229263523e9a52a207d544cc9a533a15ea281125c1659110527c9e882ac207d1ae32caf20a1fc308679052ccde9ad36a154ce93d13eb8832c248f753c8d8d30b21fc515330d413e2cd4f2fcc684f8bf1d41d4d699d2fa499b52c21dc7389f0a296627ccb3225c49e82890a4ecc6a9e19640819e23c611de49ca38831e622c1089f5f4288452326d473a6625c236998c4a9e4d48c86719647caf0498298850ce1ed1b0b30b343ccf1492dc2dd192daa284597e10ada91f21a0ae8587531a20846cf7232d292a11646c5998e2a211f20aa79330352157d0ea524e297127a5b42095a0ea15a458d31061fc9989311e6948d8b312e2dc2085990a28a2281ae468b71046591f1b6044af04221e2144990208a30815e299e612c8f8672162dc4f8fa15a56c408aa0932151921a1955d))))))
(br 168
(br 123
(k 8 19 0x56d1b16751d5514a2aa958aaa9e30e42ca6a8a2562368594e564574525554bc276aaa1222654cb98ad1e64ecac94f47c54c54cb548c574598a71ce1145b8a52a65644894f4f41845390b09f2660ea8494937261ca78a7a8e2e6858cf12323e32c8990b10218ed0a76aa82ccf310e44ca523446c295451b94acd695943419647c738f313eae8aea2651c9598916115e9d853a1a256a79572929a9834cca699921a0f43a96d32263427c9527a134ae94f35a56456a3228a36ca188faa64fc9a9552762fa918a1ada246b0884b122464d8999e6246979991a642d05)
(br 103
(k 8 26 0x15a5b95514e50c998b32a6534b189a9de8d8d70b551c554899571de3cd3711307d26c7383e8ee61d2f2349f8d726e63c5b9532b251cc49ad08a5347397d2140e43aa9e0ea2e6898ef42440c9b94f2be5cc4d51316e27c6ba162668282cca992625c39c8194e27c4290510510a3b87398e21654c9b8f312e568ab87988d94e20ca3957554ac93520a35d4f47c47c44cad1ce23e85a7a1e635c4d94d04212c1e85918619ca388311b29c29d0b20a3088da1a0a7186244999371de4792f23e31c3e9531752d48683aa364f51911308d8ca13e899224bc8584521a4f5450b315e2145b88328e4e45689f11b2d49e94530e11b2bc8f9372ea16ea285fa068989aa1a46495)
(br 133
(k 8 22 0x11f31c47cb73321d447c8d2ba16e46c9193b2be20cc487508d27d551863625685b96a26e51c9988d9e653c31c8d8ad31a5b4a795547c46c8fabe2aa60c51d5f48c32c6391f2068288fa7a13e9d829cc735db90c706ba3e54cad226184498639b608b47c8d8452465b835c81aea2c6c1824d1f13e53c4193f1a6585051e64cc2fd1311b5145b94a0b347c5f85fa3630c9e8810e6488ad8db1a65a86224660c798d727646d0d05fa064cc6193516a17e9fa5623e24629e5f883256818d321236c5ba5e6194f1165bcb08831e64aca990d2362ccda9330fa24c698971052dc2b46b90336c35ca99225144d)
(k 8 29 0x1131051ae9d873a4640c3bca6a563cc206a68478ad414468b517e29e6b89e8d72dc738919350934148188f32c44c99abe1de958898e746c46c898c74ec294a78651022149989f1ce35c658c316e2b42bd5320a79a3e2fa86839cad28a6344f9392aa2fc6389b063a3ea388da122cc30cef11b4bc53cb58c72be5745a93525e2dcaa8ef2126d8d328e554ae93b2d62bc998831a639c618bf10e0844a873882194398ad40c8491b2be3bd230828ce47cc688b2ea5349f88726a424998e716e30c418d311e2d49e8732365546114726e58c43891166574b5881a3e4ccaa8b72124bcd70598bf2fe5bca79551a64fcc192f46c8188ca8e4f52b133434a7))))
(br 158
(br 38
(k 6 18 0x4795311f30c95a6a554812322ea8484112e1b131ca71d448856814e4d8972b42448f0523a8638ca2267b8ae90ab78930aa2dc22945)
(br 74
(k 7 22 0x33c479e69192f0a253dc51025854524e1868585997e4648f861aaa1331863086188a39c205450922bc8c88b2dc1356c5b927c31240a122b42048489329434a5296d23e33c5688f2b2534848ca05291f185b919e49c8c90908253975)
(br 71
(k 5 8 0x4f85b94e19e27cba9662bc8f8ea4245385b1225688489f16e29c309262b4750aa22c308b72a611519)
(k 8 32 0x4299e31c73863945116464ba8cb0fe1968f95e09b09f1bc1ee4f91625c298ea56861026c45893234ae9091ae3dc778b30725148c81888a184c729c1024684526a1fc1049308d31cba8a72dc30e694a70c71236e47993b232ae9131b947c15d6b15a044248d0a6a1c4999592ea0e614f1050331c578bf27235c5b51f24e3bc7395f0b24ac698ad0c7214a72a620c49c8b07344c998f30c447c695333124d442d4f2ea408638d0a1634ce29b531243c3f8e7424a501968190229d0b08194a4ec8494323244cc70511fc73885a3e14e4b89d9260c71d4cf0a554ca69860dca8a8598917e3dcac97119e534ba9550ababa554c4a6a29c069220c72b454c818819575147386198e2c2848a297e342ba818887a764ac7795723e34c8491910e2447395f29ca50a52dca688519410b0554d4a392323225c1c83a9866396d2e2232a995a5142289316e535d5))))
(br 58
(br 198
(br 134
(k 5 18 0x625385f22620c4d88f102294428e70c22fc2a67b99613e33c2909b0a524ca48825a853933254254f3)
(br 130
(k 6 19 0x578624ac2989b23414846966044738188a72141664688214d1664785125614c4d8415d429d6d16d08442cc30311b15b44d8f726652832ca719e308528cf2aa39c4282908a1844b94d12640891)
(br 186
(k 7 21 0x9795a4ac9393e4641fd1f10b18e4d84117e13657840a3611e3bc6b8db19639c3988729c4b833cc711e21ca6881292084930464cf2fe25c93a364881888da1621c488410e61fcb894a09633c9505788f0c46590b0312cc5f89508214c4891a0621b63bc2896a2b2468870b51cc5289511b244208816740c439ca711e1e63f85223e524a390b0ae2047985f1b61644387391a16a678830db23c23c32d1b25461)
(br 74
(k 5 14 0x8591321e1224789b2c2598aa95e03b2cc658af1221451b2320b3184bf15a114d88e7)
(k 8 29 0xae85c53346c5f88123e51c8592726e08233cdc820aa614e3090b1ee33c6d9475c4d88671261142ba8d8820a5a509236a398cd90234a54ca784129651cb0ade4dc31d392d44cc0a746d5d11e2144097f3727b8ae99e062a39196842668da9225e4248f8bf6b420589018a163cd5911a03b33c958bf24647ca386388599e3bcb092b0b544c658458b536c33d530931b626c7b8cb21648cada3619e848620db2d44683b17ec486d82d4b333c8115716a30856867902184c30db0b533c4690e26611a458672b230c409e6aa8638958b526c18e5a8bf27c664831554cc2aa568ae2122482d4ad2042cc39c9b1022b441a3628833c5a89729227cc485710223c6b829a3e1de61959256aa9711ce5b48c9a514a0cb2d4798820825f9b12442cc2086719611626c4786d93e39cb509f08442cc309b31c5555908513630c638c2166288959020cb2d4910b52fd4d)))))
(br 218
(br 90
(k 7 21 0x778a1a9ad590933a12f5fd5d38254c919ee44c23265a3e27c2867b91f17e9386daea1b647c1d86f2725d44f93b2cc24ea38e709654c598bf196818879750853bc7388f13e4dc93895a3e99844c8d926aa836ccb23e49d0b09328e39c938268fe19c6398627e44c979531164cc8694710f27c419271de23c4dc2cd1b2060c247a3215e7b8a7a3e23e8588197e39ccf)
(k 8 25 0xcea765fa8e46c419532263bc47c5d54f2cc6194a2aa5d4f30f742414e7b9b62763dc6b95311e186aa90d286414a6a6626a21c4994d20a4cc639ce13b1916e4af88720a624a542c2cccf0a7026ccf29c8591f11e6388192a2fc7988d9ce4682355d25c254254931440a7136574c71664688b19e4346189527c1ee2aa9988b06230cb319e39c639021b626a574a50670e64987b8a243436c8f0950624342e99e5785748faea236618858a71ee51cbf34a2044d5372a62ba86846cb353418618a0a03529d5508f86adc8952442365390926647c298b31ce2942b8468e620c5548f04130c554590a24642352b1024348509f0a62e26186b0ca684c490523226c4d))
(k 8 20 0x23c46c5a94e21e6391f11f3cc46c6398614346c210c714e2fc4d87f07b51ca505294e398aa8ae9263cc8506c4738b529d7f2b42cc9511b08d2568f92223640c848b528e5844d8ad232a98568c713e49c8d8b51365848105aa4e10226d131e625499884aa624440c8f08b0ad54d1f08f2fc16b5bcb315e36c4d8f312e22c2fd1f15a2b61365698609752d091571556953346c11f4ed0f13e2b4a3895464cf11b08b1265aa36ae90f14e16a2366daaa11b2d59d19147c6645a90a2aa29c8d1912444a8554b52ce49cbb95f28e2c28995314a99853b122aaac89386baa639c67ada14e8291904992710e33c308955b439881424f7)))
(br 90
(k 8 20 0x10e236498732a611927c39c9121e20ca98af0e614ccf0fe2e84118e5748682e9373bc6d8c310e0a55d50b1ce33c7b8ce0a5684450c718633c8692b2660c62e90603a3dc6790214e478528b22fa10b19e2296d14e6d4ba8baa1ec692a18d1024a85d14a0b4438574f72ea5349b03f05a4792b12c0ce20ccf18e1265b89b05d0b55518436c6d98e1267b9572761ee5788b23e268950b22b4488b890d27c2bc4f89133c4ada506139c228a218e46c3988f21e6c429d5d10b26c52a6a04d89146c899492ba10419e29d0f23244c29d1f0b211421c831847bb1a11e1690d08da1e5290b042d0f294678452722b44f98e4d5c9)
(br 218
(k 6 21 0x7b8d094e414d586523e40c6193b06231c53a327b98e1965b87f20612c2c8f30c722c3ccc30f34cca50b733c4ac6853306236c818798ca33c11e17463aaa20c851332867b9450f74d4b309a3089721627c57891)
(k 8 26 0x2148287791f2ba36ca711b3dc59b4251448c8b29429ce710513b295330f73cc29c5999e0aa2dd5502994e2cc8f10608b0a25d48d9452dc2cccf0811666d87b9364a8678f711653c8f8a68a55d4aa84d8aa14a3297e19e21e23caa88320a5398610f1ce40cad91f29c6188328e1353507f0b70fe2cca18312944ec9b1093dc254cf13b1ae49c67852a3e21e21c4a8cb2c236c5b9230cf46da103130c40d2b1065384d42c6112e186488af13e10210e33c15c2445111e2048ca0a154979472e25257d012175415090fe56816e4a8d71ee4341e846cd08f70e2528210a221c4087d29a554678b731c2944b1a107d3cc6b93325618ea98799ee1193dd4512b48c3cd352cc40c33cb314f3cc7b8a72fc13b31c21cbf294b587d29a14e6d8c5a9e4cc6846b8d09e65b88d9861350b0b3053204831844b89113e2bc93))))))))
(br 72
(br 158
(k 8 27 0x3dd23046a4622c67a061d49d8ad1865d4559571966d4a0830d472464bc9d88f1ee33c6857528289820646a8a9580ce52a06504c591327e3dd2703bca5156234998f76e49793b2b233cb8975062226a0a32081ade22ca547c6c48797914ea682ad4d27647c409410879132bab794114e0a83aa1640cd09b915a695d516f0ab30c2ad3313448c89ad64ec299131e64fca59572be49c979411b61b6308d31ae3dcab0c314e378859232263994f0db18687819e6195640840d1322d350ab1794d49c9512e2664b585390b5140b25291626aa78a28a20f721e5ac7988b0a242d4d754428a2a660f75d5412544ac6b92f1333dca787ba3e3bc30d0f1135142ad415544645286790226c42cb31032325589730e0d740d511b63bca28aa8bf2de61ca294727e25c778a399e898d31ee28a47cb894d4cc97899a562aaa08818f748d53)
(br 168
(br 130
(k 7 20 0x292d89cd0ac8a739c7b89313650c9197635c0ad4ccf736c5f853ccf26614e8fa062a67987382fd1f09a4589b1a64ec514a7246246b78559b63bc2fd4f5ac20650c9194e2b52f0f72661de8f9532d615340ccf1b63e8bf2ec8f16b1fc4f8a7099956144e727623277a3e19c6994308748c40c2aa8f99e144698ef1f42b49329e246a28739b66182ad1f1ae54c9d89b1ee4cd0b0b313f30c47cef26e2ed13)
(br 154
(k 8 23 0x6b8b340c33c8f14e3388717630c5384d12e35cab08194a5685f96a53d1f28a1032de5d4a78b512e8fa561ae698db09b39c29c53d2326e868ef09d94f4ac39ca723e5e4f70cf0798735748188f28a51c8697e36c4ecba9ae1b64a8b50d734c27c30ccf2ec35c4d10319eb5881a5e2c67785593b3dd130f31ae6f46796329634c6d93b0ea1f4d697528a4dc5a8ef1eea484586796a2be67ac611a5d92319623ca716623e5584ed972ae57c9f9861342ec5f9551261445a95a16a8984d8bb23edd85f9a60ad14e5d8cb1866d847ca718634c268db42c3bc8fb9a2be2c68f9672fe1f4ab93f15d55447d0b22634c6dae60fa33c9784d02a2b44d83508339c2fcef3cc2d497855a3e1f4798c34ac16a3783b3dd1b)
(br 186
(k 8 25 0xf716b57c9da66574618a724686853ade624ac92f11323c5bd4d0ab33c4cc85a3e3621568fafa17628c558a739c29c0ea7b9563bc2e891a1a5f456a3221a44cb58671a62b4918db2160c2be87792632c435470539562fc77a562262e8e72d40f742c9796b27655c739a12ad55048d8b2323a91a1264ccbe8919ce4bc8590d196a286b945232564a38ef1a123c3b8ac9ce48c2fc51cd713e23c8c8478959567b92f1de30273afa624a508f93b1e626c569ce4fc978aeaaa53c8982fd5542c698db0af8ee7b85f8459e6062c685da664fc39d5523466caa8f33bc3dcc694517328a7995f1ce254978a7095302aa93f33c2faaf979266bf89783dd4d47ca7a568d84595535a5f47b9872665cc959772f251d49)
(br 162
(k 7 13 0x12f27e53c26c53867a667b8499231ce21cef46c6185393f1861f48d8ef4ac4cc498a3ad64bc77a262be5cc3dc5d1233bca7a1a14729c998f730e1f44ad4f081a8e61855a4619e77a3214e6789f0de48c53cf310e434650c329260c9590d34210e5394a19e898539560de48c468679261ec2e8e7144bf)
(k 8 28 0x11e2364d8bf1961363dc739870ab5ac9794709b4ec4388d99e1664682d56f1b61f4619471dc46cbf0ab25e42d6b1160b4659a31b65cc6188fa7617e919bb1ee05a99a3651c40c6d9732164eca3a2620636c6b8f72be2368594712f44c47d232047555447c16697947312aa93319710aa69ad2b232e919734dc3bc3b8751024ec5594a09db6657cb588331e0babe8351363cc33c8546c42d6f13e236529ad28e56447d2353c33c738918e725e2fd5d2b453c19c698ee276858ab09f26c650658e73dd0d0e72be11f5acb79875545550b0aaa3e3bd3328e276d09230f71ce8685a91b26654c5f54d20651c918a521a4294f35a958898b79de2667b90d4642049d8ef1ce23c2ac998c327611e3e885b1e06f5f5371b626ea3855a560c318473a4628e44d990ab02a2040d0352d5550616c451d7909b1022fc85aa6434ac91935a29495)))))
(br 58
(br 198
(br 210
(k 7 20 0x39d1f10b3dca38bf534c492327e68452d592925c454c44d4d312684ac8a992b34e51c85a3e156918b794eaa8c394a464346a6a0a30e2ac99b622b25c57902ad0347c204cf0ab42c1f5195745546d9330bf312898a38f31b639d031133dc5cd2323241537)
(br 186
(br 164
(k 5 13 0x4ecb51dc738a514e29e8f85297e5c4aa8998c319e4995b46ca3959)
(br 234
(k 7 18 0x14105aa367b94f20a42c216a09961debc88da4e1ce1ce8dab646d552962aac388b1865ac3dd5b17953c918d714149d730a6a365b4919cd29e8f8338c223636c6790527e4eca085f9ee4788983bc7b99e44c618db0ab3cd1b1415fc39d271714ac3dd231791e648cd0a3e3163090555ca390d)
(k 8 21 0x2324ac5f886a2647c3dc8f9562b27988c9ce1332ad0514108b4148110d23ecc886886ade9382accb23e85873956188a59b64fc61d2f1e62cc6192713b2825ac779a13566789797e5b439d790aa9ee49c5f8a7b1e8585ad4d1e642c9f94f38a5b4528bf3128f8d08f767423ea6ab61ce2669da468d89f853c9f99e2cc91967196296528db1e68d8a7ab651c46d4d18613b554b390523249cc496b23e48cc5824a9a558b5a1ab98126434bf46c9593f25e4ecc594d14d25e5ac9d88f24639c93a9e564a38505331e644c618d717e62ca695928e49c770bf0ab3dc65859a46236898d746482877a3e25e196738db27649c2352316b44ca39332561843dd0d5bd57)))
(k 8 23 0x2a6598399464dc2ec9f11f09319e10b1de6791f5acc48f746c95830c9311632cc48d744c39c8f9230ef44c7baa614f17e59a6e1ee2668993eaa8cf4dce731e51cacaaa1744786711632c6b8ef1ee27c3dc8d9665386188999e39c9586721614133c9d8b5a9a42c8f98946c39c678a70cf3bc4388590251c62d1307d23c1051913e11333d376d432c8991b3dcb50778d713623673830d1b2664eca704099e35cb30c348c43873a5627c82aaa715a10770e718659c7b91f26e1a133c8f8ee21c5392b29a8d8bf31ea482e646c53204da882a4e3422a61fc9f96f13e35c89aaa42d2b155236cc889847a3ec580ced0857554a497e2aaac84bd5538a49cae8cb48c40c998f7464ab01de99a36aa8d723249c5551320a14e1ce8d8f72ec3dc9509da36524818711462ac4d90b24e254cf36c0b3186828731b620491ada2568d9a12924cca78952941eeb88bf17139d0d)))
(br 208
(k 8 22 0x3dc3dd410f74cc429492ae246739270a347c6190303f9ae3bc3dce70e657c28c95a3e45844c8b2064788fa0a08f3dca715323e23c3299e1ee878868899ee4ac61886a661ee8f8ab163414504a70d740d6f11f20621aa388fa2630c1dccf19c2fc2d54b28622cbc99e50450c58d412ce738cb0a09ce998b9a463cc50424d633463cc5053b1734cc4d96713b286b891f3dc2e691ab6246d4aea0dea988529225e50426c28cbf39c5ac5996729c6582fccf3bc39d23077a666d87382cc9b33c5f8498e21661d8a71b67b87b92321d55133043aa628c6d94b55461a5617e33c458b516620652821ce72ac2fccb1b60bf33cf30e726c26c3b8db21e23e5d9860c347d2b0cf14a0d4388c395525e2acada826d4f74d51b)
(br 218
(br 143
(k 8 19 0x4b85554f29c5193711927c35cab0b520a5290f1ce5fcaa93f2163dc2cc771e62ac52a3641440aea29ea3861a6a1862ec30d6f0bb2ac9f85296a29e3e879a8e14e5191e1375b458c57c7d554a597916a2965293942c558b314a29cd894f27252c6c5a518b5345aaba29e0baa6aea1351ee40d9723c29eae91b16a5349c95514d5d49308b2eaa38af8f31ce53c6b94727252c5aa5e5f85351b055aeab58871e64d439cb6b021564089aade2964f8a528e4e52b)
(k 8 22 0x11b1ee36c998b315f43c2ad2b1334341bc5faa61666b829cf74642d5470a7a162acc31532165d8859e621a17527e53c52a1a9992f14e42c32843caa92660c9f8a7a1632c5186793621e618998a72c65b51946c464d705aa2630c810d71ee2ec8f19716a9b85d8d72ac3bc87a569db161dcb38cb1e623c4392b2262045589f8da14f4152712727ca38db1554cc9b8599ae0b8b6e858db28e3389fa1e8184bd0d0fa54c22c7ba364dc24c4350f09346c6196a0bb5bc618f31563dc4652729e6781dca993b46c8ca660b55bd030a9ade49c409372aad287b85d8c324e2044f8ab33ca790d28e9a830cbf414e7))
(k 8 24 0x16f0f32828d97117535c46c999b623658c5397156cac826cab40c2de2cc538cb11f3bc47ca094b2268caea1ce6d847c79aea528d72b240c0f346d7523cbb11f22612e67aa602fce71362cc3b8cb2b68d88f0cf36cac8d75d4a992a0598a30b329c24cc31e63bc6594f1b68d96327e62cacaea8788ca8e17319e63c6d88f90f32ca3aea35c8195342c39c2ed2f2168686b8e717e254539b919e624a3a6e06a4288593f09b2169b88f8798ae818db1de2c626c778a719636ca193713e1763b9ce47cbf0ee57c8d8bb16654c4b92f0b98f346c4d89f2964fc9b9ce1c46d85d9de1ce17e8f8712066785a0cf46c0fe8f93f6645394b23c1dc898ad9ce2944f8cb0a747c2ec8f0f34fc2ecab12447c5f9ae216868baa8e04da365d87f1de36c36d0b1ae26e898af99e2b6a49471494352708fa16a784fc4989fa3e8d8659030f347d3708f51ca790d43d35))))
(br 48
(br 198
(k 8 23 0x1368d89b087254bb0955d454cd707a13433d0b0fe236174a70e732c2148d0678a2598428ce07b30c7d11323629c1d90b20a4985388291e35c89841097a369590b2ba528a9847a0ad287389306ba568586f1b640c8988f0854649189b19e558528ab28e35d37030ca50a529ca789b0d40e8811663bc1e84d0fa1442ea1a23611e7388d94f3bc338d310223e6788d93636a5d51906344c0ba67a161b654c61913163236408cb1cea6852956156126be89b144b511f2a62d4072678a72d6294950394640e84a8fa19e2e85385d41447d470f34342d4558504952940e87d20a1750b0b3234bf)
(br 208
(k 8 23 0x6790ab183520a5d89510e42c26cd708532c3e89396a0ba5391f0a30e435ca509319e254438db16a294f707722c0e4528c31490ee55c8f99e5983b86594e3cc43cd71a614e478a08b50a67b846aaa0ba23ccf0d288f14e528ca17682ae62763bc294499ee35caa8e723e186478429e632ea290505d33c4688719c2e60cb46cf71ae14e47d0b0b544c531730b33dc5ccd719426c6f10e1fc2342050516a0e4cf2ac52c8d88291b2967b83fa4e23e45885abe1a6a385d9ce26a3e854d7d236216aa94520a9984390543c43c39d1f30c0c68d9053bd2b08d9811761dc55a6a14146ca38618863bc5394a14a7b82eaaa0ee678738f70ce828499050ee69842ca517633c8f8e725410321ca52d430c8286522cbf)
(k 8 23 0x1bc0e7144868538ba524bf10f53c5ecae8f729e8f817e2e88f29c1511f2cc29c4d0a71dd3510a4648690b0c644c8c8d71863bc598f30a736c7b8cb17436cab05d11915653c851260f42cc7d0e42147b88daf655c869490db53c214b30a71766592a10d30c2889305a3ba8a10b1ee126679475146d89510321c40cd70a30b43dce70a36d48f9a521a6b4650518db22642c678b30428a2498cb5149a91a19630c9b90311b42c32c7797617ea987b92735c2ac7ba262a640c859e617e2ad6b103266da853d335c44cc93b4a1ad312ba90b57c23c9ba8e1ae2fc7395f292574be8a4a6649c36c3b94729e5f45f95f24e7ba1a2da5d48c94f1ee8f824edca1639c8f88fa9e1ce7ba6a5282e8a493533c8990b02e90a39c3b93524c6d85f8b323433c9508d8ba538cb26c30c47824c7711e2eca50a226c694deae221e46d4d08d94e2ecba95326a1ec4785d1865355f0a7232678738c325411e3289b2acb5)))
(br 8
(k 7 23 0x8694505d9865284d0e430c8f8bf136858529ee5d426a3e82d2325381a92626a36af2084459550ca2d4828a093710b0a6528e718c4595f0a525e44cf30a547c6582689b0d48c9a529abc8bc8fa176aa8af96a1031ce5f4d095f23e2697529a4ecaa99725641452b6a14a5f8a31740a65291a06d0bf14a34c999861348c89b1161945aaf255881)
(br 82
(k 6 16 0x51c871e68f9451031647792f17634c4cd1b2be44c47c8991b42c42cf701651b29c8993328eba85388d91f525350a2a661de35cbb14e634b89471ee21d41)
(br 70
(k 3 3 0x2ecab214598bf)
(br 130
(k 4 8 0x479751634dcda8493025c42144088b2ac3bd55)
(br 214
(k 5 20 0xcf21e2cc5d93f2d68d95d18653c5250d4d46994b10d6940d5031350fa254cea1604f86a9aa2651c8c933)
(br 166
(k 5 12 0x698cf1ce21c498db1192ac9a83787d1dc5f84aaea2eaa4867)
(br 198
(k 7 33 0xb317419e25d5546c1a87f2465fc939750ce1ec658e753c8982ea5612e618398a71243b8499365a89191f0ee4f867aba05d14c81024c4093733cac92f24614c108e702aaa9710fe25c6b8a71165682765a9591b648c1a85390e0555524e19eba95d0ee2b48f04f96a33c144c329240c4587114e55829cab0ba18c8993b19e29e47c47ce71de619892b22563e87226829c518b315a39d1b17647ca39592da5749b8ab4640cb5d57d434d2895)
(k 8 32 0x61aea15aaf8f30ad574cc8510cf28c06f30c590da5f8710921f432c499192fe5642ec8f833cad1ce1f44b8a718634e1c89b0f68d80e6ae96aa9a6a16a2ec2ea1a0e72d48f84921a23cac9c50fa25c538ae87226ca4a6e0a27989a05386a32c4d6d442839d751942362eae2050d7519e268bb1061bc6187d1e65c46b8bf1445f48587f0e65382d21a44c0e82f0a227c678bf0e43887d13622cb88b50d4de881b6a4cc8c8652ac0daba92a67426a47d490627145f8952265f4ae97133a46499b4a5b446c97817642c8753c4997311b33c53c6513653867a2605dafa1ca320c6a984f82e98646430c832ae1ec4386f12a288538bb19e65ca482d2161263b94606504299e2e8ef1468d849a1a2b6ab82e9b60ee8982ea1e13e1691912a4d4b305d10e0ba8c89b05a3cc9999607220639c2321cae626c8582d292be9562fd45))))))))))))
(br 98
(br 90
(br 79
(k 6 18 0xcf30e948a78ae63c4ad2f0fe50cba90343c738ef2fe19e31c958ef1ee22c4dd0347c47c19d0b49c5f4739032fe9184a485b0286873aa20b71eeb989532e1fc9b97d1562e681887a3e49d13)
(br 85
(k 7 19 0xe719636c2f86f11b25c3f81849795b2868d8832ec91865a2634c3dd0b206143106b998e25e2567390b17347c9b8d32064984999e1ee4fc9193758419c5d8962ec2f9ce1bc3e8b31ee124858cb24e1fc5848721a48c8183391620c750ac9ee194739030bb1dc8f)
(br 75
(k 6 24 0xb71ee39c3e8db26e23e77a3650d991164fc338113025442984a98744c8682589543c4ad2704aa1e6789591f19e31c938931cea384988716633ca38b74bc36c6790f18e49c2f88f19630c3b8ea2520647f)
(k 8 28 0x18719c419372a24cc3f91308340ccf054d2b534818ef19e0fccb8930418921140e8ee0778325b97610442826e3b92b6c4c08f728e4dcb6a9a2a6d0929714c49492b20a846c298c2d4811f184bb28e4dc8793325249cd49912b2a6981292a783dc7788f2da33c8d90324e8798910ab08249ce3028686daea0c09965b88199e5842d8e71262146d4510cf18d256a694310a248605b52364fc49b52504ac94906169453cb0aea16e36c738870aa57c658932523b8604b7554054415f40b721ec688f1de34c20903534738cf10f0878831964fc9b9831cec696d2468d9592e6584492ea10ad4929664226534948cf1de47d7d236292aaaa24a82d15b23e44c859030bb3bc5d08f8ce23c818cb28230c9492322642c5d92b1d433c8b))))
(br 82
(br 172
(k 0 0 0x0)
(br 24
(k 6 14 0xb705b1849493b26cbb11319c9b819cbb2cc5581d9061146387114123c0fc5b9a911f0834ec8189f19ca18d307528616c6981f08a6a4cb0869ce40c8d92711f6c40bc818ef0ea39c3705354c158d30848b)
(k 8 22 0x1952f5046f22640c2d90f1de47c4197611430c5247990308e738f720a44c8f8fe27c2544386f21e3cc4189f0e2398970cd8c2044ae83f2864f44d94115140c184149961048b0a982381f8ca338c22a6ea8a8a7a0fe19d270308ce3b82ab2250d4f04dade22cba95127a645330ab0ca4140133226623e1ec47ade19c4b85d8971494cc2ec6118e6586193d2669d8254575c9524cc85da8a1c451d6d0825849593d39c133254b094527a5742089b0de01e35ade1c441830a8623c6649e92ecd8920e71ae47d9b0921ce4d82591f32c2086e4c3266958658458c2338414e75049e8dc91f40c072a48ee2a20ca26c610ee1c4208de0e746d430ae9b538aa99d508a5043b927054008dcb321d84594104b42cae8998184672a650c819161246188f46c46c2d8e713640c1f019d6f184770de17547c3b88f88f184d498d2c2505050f327640c828b7a3e878ae9454a581)))
(br 91
(k 7 17 0x1ad0f32c8f95710d39c30c930bb0340ec972b219c339593cc5649b24e27e22c4fa1611e8f85da3609f13646cc343c46c8591f19e5649990f1262391644c9996f2b224c868cf2d639cab08b13e3bc972144296655c5588f08527a898972a2564a4842a1a2467389b1bc16843d632a246c108830ce2283dc93a9a3e905)
(br 73
(k 6 15 0x21435cab06b9569987708b33c5449708590f66422cabaa231c3b9332cc21e6193608f2ec8528e504214ef30c4586b88b2ac4cc4590f20644ccf0eec082981a4142287d)
(br 66
(k 8 21 0x22632c29a42ccb2ae2268f95623e91865855a26868458ba21661861a9e23e4ac2e8d346d3327e54ca392f29e254298632761842e89b1ae818899de1864cd0f01eea088d98654cab2de13691959206be861a9e47c46d330de43c9e9ce06139c618d709b22c638be8bb46c8f8ef06143c87061a3e4348d99e11626c9191319643c778e729e0ee2ac9f0679366189f8e734246ca190f07e22cc48c21862f86b065d992ac3395939254440db10ab1840525591321e48c5313d13ca791e3a87b8564ab3cc378a096b13616cac92a40c658c706f43c69845a563bc4b8bb10f1de10e49c85893b3255c7792328244c4b9861de998f70678f74ccd327cb3)
(k 7 21 0x16c47c732ac1ed6b2b21443899e2ec9391311e1564b8ef21e27cac8512061762d8a619c2ec550732563dc478d7114034145510fa1146184f8e626c6b8558c21ae679594cc05114c9f1ee35c6d88312e5643a86753c34c3384905247c3a8fe19625c4ecef1a649c678f306740c46cc317659853c2accb1846f))))))
(br 90
(br 148
(br 154
(k 7 17 0x9355cb727e6587baa227eb095f28e1ee9d85b15d47c42cc724e19942ccf14b29e738658c319e1eeab9730cb39c61d2b12b34d1b17317d186958ad19653ca8a9230e42c23ce71964ace2a1a1a647c9395f2922ac2ec9f23633d6b)
(k 8 23 0x26e7b87513e33ca186515d55c32d6d15767c93826e699661068f9430d327cb324ccf1564dc918a527647cf70fa1ee5b8a19861ee63824c329666d87b8cf0f727cb68c323c2ec3dc184b743ccb5cc14647d0f11e2ece71492c221eb6a8e2c646c9b9b64cc6996116e1fc33d5b12a12e658a314a879270b313f4ed0b10f23c36d4704f9ee34c4a8b711e36ca39272b65d85f49515627ccb92f24e46ce710b0f72ec738c328e8f8ee09f2a64bc9f96f0cb13ebe9ee55c2be87a921b6b68c30db21648ca99470933dc8496e30e8f8114952da1f4e74ac4ec5754f342624c89990f634c574a534a276b697d2860a5574cb085a9e8f89187390d3dc4fd0f4ac5fda90a50959ce34c1264a87b1a61f4b685d32c52a1e49c6794358423e0952dd0f34651c3588532c3289f18634c67a9ada8ad))
(br 48
(br 198
(k 8 24 0x22639c2dd1f0de4a87b0b720c12a3b9de4dc4ac8708a2563f88f9030fe36d0b18e17665a3e8796e12a8993721631c19cef0f607a6581e8d6214188879332162284cd2b12c0e85b8ef23e42cae9030f631c8314d0449309b92733c5d83d18e3bc0e8455840ee418ba2e631c0e85d08a2ac418174931dc7796617630c51ccf0bb2cc21c8317d2ac2291e0e723642c4788d99e2363e84787a302778dab8a4a81d0cf17422a9e0cf28c778518ee31c0883b95632cba87f0a32ec1f42f1060ee2c94f0ef4ac858ea10e23ca5)
(k 8 26 0x8f1461dc868ef1372cc9989db0e7b824cf726e2d88525e48c618cb25629a4d49b9a615d3dd1f1b60ee7387b90e2925548993726a51816d7551c26a67a1609546d4f1131de28e7ba1a166194a51b92c2534be94f0db32c73b6aa887396340c4cc584cf1768789a92315628c818e703dd1321e498aa94639c3a85d9de3b81085b946088329571ce40c9aa8619e2b62acb3226d48678e751c24ccb0518b3584658521611067b92f24e51c778fa17643ca38831ee8f851a160b35f46592f0650ee8990b23e0f4e28452540e70857d2aa19e24c43cd31ce42d3517d23e39c4790f1942ec2d0fa21e2e80bcab1d45f49aa8e0ba4288782990f33c6d8cb16651ae621e2ec2cc65295a1))
(br 58
(br 198
(br 149
(k 5 10 0xe72a636cba8519de22cab10a1b6598499761645689f14a7b90d)
(br 160
(k 5 15 0xcf1ee1ee3e897116126604b333c3dccb554518a516127c31d2309f99673848d613bc33d4f0e72169390d)
(k 8 26 0x27c61903055d0327d4f1ce36c3581494a1ee33c2310632c25c33c771f41ddc515710646da51552ac5183429d89f5548786da9a434b59472da10a2792734a5642ad2358413c28d9742c1dc1f4db19639c206aa8c71ee0db1f4ad8c71dc105c51ce32c5508f30c216ba94a0ee1f4630479ee32c7383e99e2ecab5cc1ac15691a1232c27d131b640c8d84787f1ee23815a1619647c6395922c28c632b4664cf1b65454d38a51c639533021f42eaaba9223c53d8315a04446da121a48cdc959067aae4ccbd89f11e6bc7799921a39c9f93729e5aca99892b21f56111f19644c9b8ef2c207d424cf3325456d0ad5740a256847cf75cc9b8771de53c8582091f029ac21dc7d07d42c47d4f13c6e4818e71963dc33d4f0a6a3632c3f94f36c5cd7f31e2669194718e276b08a888db32d0aaeaa92610637219c2c88f53cb68cb0ee27636c858f7176106678ab13329e6589e053372c18ab0a5b5)))
(br 210
(k 7 17 0x8790926e584c4855b0629aad92719e2b22eac09991b15848485d90f24650d6d11b36c46c849ee09eaa808a878624988509228c4fac6033a1e1888e2e6dc9492aaae89793b3bc2b62ba919812da564b794725ecc8ef15347d5711f0ee3fb4224e47d0b0b9a46564ae94d4cc0ee249730ce2be55495a124ddc9)
(br 218
(k 7 17 0xcf2cc3f93e618329760ee6d88189e23e23ca508f2ac29a8194628e27c8f8b60b353c8511f39c47d2b1471b60564390b1561de4b8f707d31c53cae91f2669b88f9ce498a792b4341b61ee998fa2cc13cbb19e42c1f45993f40c13da155449c8791f2462949589310b3dc40cdb186434639061ee44c558e723e31ccb)
(k 8 26 0xc1897a1e504b99a90f719e19c7b96625c998c321a28ca382f1b64992324e2763dd1f0639664784188f23e778359ce23e3dccb0778f712646c651ce32c47c2916c1ee3b8cf1b639c6589230243c875d421e2c2cc8ee14c2494726608f44c5990f04125cf718148c1066787710e23c4f8cb08f39cad55431c56813d3b11342cf70ca276ab8baa5630c23e8d9ce19eb58baa8e5649182797528c46cae90b26e584a3a9a16123c599de05daea8d8a7aaa42c95a5e05592b3dc4faaa434918a32b22267788d9cece813cad216a98bf89b92b5540eeaa9de5356d0ab8ef46ca38cb0f731c6250d2a6564a693724639cdb54415ab181892611e8d8e726622d03123095956a88d09ce36c8792712733c53d0b03240c7f))))
(k 7 22 0xfe7b93f13e4dc9785932e3bc9a95f14d26e4348d92b4ec42d73216b999b28e4249791b3220c4ab94921a664ce96d2fa6789a9ce0f44ecaf94d2564fc518db29246c24d2f2463bc42d1f02f39d7512b17f19e31c4a863ac2898b09462fa778779ce63c12cbf99631e479375542ba7b8359ce19e47c22889a6a2a64ac4f9cebe8ba9461ce9d87304536cad0bf83e47d4f))))
(br 82
(br 123
(k 8 27 0xb7084a3e21c85ade43c3895f32c4f87b2463cc4197603b1092dccb1cc47c27c3b2cc1cc32c3b2b447c8995711e504c700ecbb47c3700b2848e61856f1145746986b22c47c7f0db23e4f48794123621e46c918f31161d4558e64ace718b0cb23e1048d9131660ecc5ade0aa1648b2141ae45a7611a0c420884865976214a2a7a0e21065d8b60cb2ec4b08b1fc694ba87211a116428d62564dc3788f19673822c1ba7a0e2429051d41042aeba8e74f54117513d1bc49047c8b4f422c4b0d61fc1cb561ce4f5270b30cb114770b31410ee23c6992a4145b88d02ba3e3286f184670851ce99811a9d9532be4349e95712e8492926a1142ec8b1092be31c8509b51469465966226be859a661fc46c8792339c1969d95321a5f4d389eabe414429295054313329e0de8590f07243559)
(br 93
(k 8 23 0xa38a1a467391f1754cc46c8f8762be51c9d8f31dc4248510909f39cb0a0a43434aa49571ae47d2904d986a28a188d9ce9a84192918e2cc47cef1ae34c6f01d986818e71de30c6392920a5f4aea122124186f16642c698f320635c6712f23648c4cd8321a214a2887089a6a5155b14342c50d3b252a08638d71de43c848c69ce2068f88fa6603a428a2b8a091a76b09452be2149491f6d54f0ef0ad39c4f83094521450c739364584250f13b5848f95328a2de47c87a06216575292ae2ea40c5d53b11648c8491f44d3d11f21e21ea19291a519c9a9052ae23e7991328e5041bd030b734c2524cca0a1640c8990535c46c898c708319c5992922ccb0d710348c27c8288b47c798e71de0ea8788529243559)
(k 7 18 0x27640c5bd0f0db49c978ab12e16f214b718e2ae5990a569164cc4791b12e20a7383f9562ae638ef1968f86b88b00432c34c45895a066b8b7252a0827c7f0d646c4585d54131d430429ae16c6d8cb26a15a558622b212e1fc3391f18e8583b0cb50c32c3123634c778e730c19614647c9e98e0fc6b276214cb15a2aca090d20a51c9b92f24e23c1d8ea55ca48ef1ce34d09)))
(br 86
(br 210
(k 8 37 0x61aea62c8f8c70c4af9536c44d48186788a50c97b322baac8b0baa004b69890c347c5d93d1b635c30d030c343c979532ae26acc873a8e14c33c450fe2c2ea8849ee564750c342da110b0341e84d475064212d08921bc42581135254ce8c0a92292e48849892b26044248b55442485049a1248d8d0ba9091ae6b4a194725642cc595331a215a14ccbe839d6d27e524938db17548ce49572b24d5050a308fb426187f01a14c3786d1a122cc495939252465)
(br 50
(k 8 22 0xd71ce33d090a317619e619530c4216b683253c11630cac90f16e35da120614c3f83d0da114bea661094a46f10a13f44c47c44d09414d7186bd8bfaba15d27c9ba062bac8885a52266238214d72769788fa9e20a9186ba560628d848cd399129e21cbf8d72565f57539c42c91913236674d695d11654cf754413e146aeb42664a095309a644c495933a53c228852fae282aec092329243d09282564268f729e4cc3a91b18657412325647c849895d551064ea856d29715c90a0a262765d92303743c6650b1095448f96f0a61bc3f9894f442495)
(br 130
(k 8 23 0x25219e14649cd71ce19e87a1210933c738a1a5255c9592721e27cce9554cc6c45bd090451b63b95310f35c2592715140c188c709b1bc226848aa8e66789a02b86d09a19639ca4a661bc93a5219647c9585a1494246712b21ccc826b1abe8a8aea126aa82693e7b809a49a12144ac8670da5d849a12c9a6655c959c537a5b4639592aaa995f29e10e93822b1a12618849b420fe5181896e27c8b09f909134168bb1160e44786d0ce31c73831129115410d72263cc24e8f93e43c2ece71b6113424cf04926e54ca8873a129989195330e33cb09272b2544f708593e36cd88c6916a786e56d0ab5d4189c533a5641908b4d41ce3cd6d2d6674424ab1b64cd290c70e724c6799d1ee53c9988a3a839c53d091ce47c6592611eb78658e720623aa219ca1899a925540e5590cf1441ec498a3176458acb8a1614a52b0410870e46f1096657d2ae22662d410cf1d485)
(br 132
(k 8 25 0x18912327644cc48836348d823cbb07f32c6b831ca39ee43c97a265048d84f8f722667aea0f739d4322626c4389f0fe4bc958b61b439cab10648c598951961330e45324c48c6598611f27cb989b17621c7b88b1262829d8c31751b4a18cf42c27a369b93025249b8951556348db923a83d189214372859c12be08f5f44996b23639c919c11464287ba762549e81519e0b40c744ca18b0a563a89da3648c0ea3dc67b5a6850b0e75bc2ad892aaba83d54494845)
(br 154
(k 7 18 0x216899ce8d86ba161bc47840d0b27c938c708f2ec114738fe13e2266849e88a42c3d9272567b9160f442c1915125442c4919e2de23e33d030a31dc4588988f2563394312632c33d290872dc5446791f1967387388598e46c8787316e5d81fc9b11e1ccac88593e24847d5908a27ea19e66187383aa4627a8994712b42ca489e9961fc0c49308a4fd41)
(br 34
(k 0 0 0x0)
(br 148
(k 0 0 0x0)
(br 6
(k 0 0 0x0)
(k 8 26 0x11e189ce24e8593d14142cc32ce21cab8919ce35c0c53b27e4bca38c0a666250303144ce48530de12339c6b8259ee236298c71235bc13c6f0d7a660c8c1a9e246c492f28e18eac95754418642d411136840c51b1476045cc530decc806233b62878ea5f41e82ac216a094f236678bb12a176998f70c76048f8ea2486188f81919e66424d3b25e5044ccf711662430c7ba160c47503a10a54414427c7517f5448b0ee1bc1bc4919e13f1d4008311ee44d6f11f20642c638cf30c4d07a2660ec2d0125132820f754523062ae9894f40e21bc358510be104505a10a6624750ee33c0c8390bb30c0e83d19c26e3a95f0fe092a08310753dc54c8b27a08b24c6189f2be8f94725e1769581d85a0cf46c898e726e3dc3b92b19c31c8f8f72a630d2307b8cf1d4339891866848f89342c150379573a21dc678ea4ec97a1e0311d49b9c92de12421d1b07233c5046f1c942c8788fa9e2826183d032e283a92a56555)))))))))
(br 38
(k 0 0 0x0)
(br 70
(br 93
(k 8 27 0x42a122ad7d0b64ac5450b6e40a829136215090952ae598c20934247706350928ea49816b413616ea792b2a65843b9b52554d2b21090a4544555741552de4a91b0295845bd5d1265643ba66d088482d29a574c689b1c442c2ad091042120a551342828634856944cc6505351410aaa9160855544ab8a0851666254512a47c498ab13658484a522060aa4a4554b331e1c41850b06158c2143134a6c432887a8a99867073aaa6843b91f10a84845a0a664acb5209f146194a1aa222c4d9a92c21846f1551560aa92b154610520c20a867a06714950ee2aa828410ca1c54108f9233120aa39cc48c20aaccaaa49c8785eca388f37a3dca789f18e39c338290e2aaa120aa3785905a16f2a2684c49913324bc6392316f1bc0ec8b13343cac867554150856949486513309b22d454f442ca991325646c5188312a41535)
(br 89
(k 8 23 0x46c43c5bc254798a31855102a5655502269494814ca787f1541c92b2829a8a78818fea289b1291dc1bc33c612860b2949590e24288592910a26ce29a11563dc8488a0fa2aa19e3e8aaa9e0546108a26c3b959252c684ed5526a2142288b08b4a44186124c0a2459332b250c4cc931132667b8858955041044282892a84849aea9e8949ee714dc99d2c2624ba89728222d4510f6848599936a54442c67a0646c9d91f2123287b91f065a8a0c47790f092664c6887a925852915142505)
(k 8 24 0x24c5541f4611ce292828cf26c3cc390ce07d24c6387719e04d92633c3b98911eaa8fa2aaa21c43dc670cb35c0546b07d2061dc65a8220a0a4258711268483088a5588484d87d34a42c8f9050725b8ca07994633c931de3dc858770de23c4d94f2540935542dd33544d489ea120ae4d8c70cb35c254a30964b8106a289b43c9a8878aa3526b89511f20a5591b21294814cf70a333c5910f14627a5584b11631c6b92b1fc155072498fa0b7195450b22143f84992a0931f44788528c25c5187f0de22ccb09b33c9f)))
(br 158
(k 7 21 0x1552822ae4ccba9b1584185a52d65444cd5308a4d443c998e724e21cba81968594621e5d8e758439d531632ccc315316e30d4f2c2ea93b13e2146996f1b650c9f8e71534cc665a511f42c214d0a1e4bc959274242ec6d8b7554659ee332a99753425b50947c4cda51334fc44d6b26a216619030c333c54ce71134bc186eaa4e2824d523151114ab10f4a443d45)
(br 132
(k 7 19 0xc32a214624656c48ce72ec544cb26e4bc93851a3e1968582ccdb35cb31de20c258612a61cc3890b1ae26c658659b67b8ea0ea47c7391b24612e32c959ee6740eab09c518634ccb89b1ce4ac8d83f1b648d552ac24c659b523e49ca496e21494845)
(br 97
(k 7 16 0x24e6792e85a1e40c738831de0868f851851a3e3b84f8e61a610ca88e73021ce678fe13e2483fa9e08533c4989f26c33c818e710e3ccab0a7a361ce4d91309b3cc46d031513bc33cab10f1de6997612716eb191323625cb3)
(br 34
(k 5 18 0x16e5443dc3390a3dc6590309259859ada1ee5b9993125842987d2a216e2ca8a2fa8f98d)
(k 8 27 0x19e5d4878cb12e4ac6b8f713e07340c40d4f0b63bc4b8f71960be26c9f061206498ea1751d5a50610dc0de146998c23dcd289f12e5b94503909310358c99aaa599c528a0b67b82aa3e1e66580d10669432db50b71bc042ba8ca1332dd510e636c738c20724b83793ebe85b8184a496639c5189f21613665afa5b41ea521461b6418a333c6b8cb246136738aa96e34c7b889933684c496d21a5140a20aa9988daeac692928a3dc2d80d0e7342328d35f428c8186ba162cca6aa20ea4cc266c6a36d68ad95721e434ba8cb1ce40caa91f31ae282a8a6aea2ddb514d0ea166aab4a3085b92e3624f97615727627ec694918d5d4610f739c1bccb206434cc88f8850f732c7383096e684a281266b8831552cc398939763088185223e635b11235bc054490d750cacafa1ce3dd294ccab07b81ee4b8ea28cb321e39d550cb4a4184b735a3e85d95b1133dc9390b0b712933c5d92753d35)))))))))))))))))
(br 160
(br 64
(br 134
(br 149
(k 8 25 0x35c2144dc4f9ae58442d3f5945a86449f3cc27d810c557c6185b835c85a6e9f9430415fca591711717c45c4593e216c889fac2424b18a332c32428cf322435c449760bb214db13f14545d3b0f346c6996a6849a9451121b427cb704493e628438c218a2dd6f06286d2aa22ccb16e2243f13216e2f85b8c526e604aa88910e4d4a91920cb314c89352aa24c649ae1266d85a8c51b612a5b89f1ae324448a51fc27cb318154c07cbb3dc1ee1666b8911322a434cb7276b28c32a627e79a9e1ae17d3dca395528a0b524d2921627d7326a2aa42a5e0f328a594528d74fca78628ab106324528c31764591716e1763144484b1b651c4193e1ae978648bb1dc4b85492f46c25e558f313e13e46ca89811165dc9d97632c2d47995128a2953f05295627c9b88726a6045a8892863cc8d9552a41dc4da9e3245b9ee1ee5455311b57ce7)
(br 141
(k 8 25 0xe70f33bc4ccb71921e6448739961de69869a6a28c0a54cca888f3bc798c91462ac5b92f0f31262dd5b12f53c4bd470e748c5dc58d5112e9a86d8f32cc4ec6489b3062dc3bd2f44c45ccb2ec24c698629e655c9d8cb1ce9b84b92f0b74dd0b24c598ab1ce4dc1c89b302112798950b513358422865136254c08c242c268798755442663aa921a41d45d8b521455d4704cb4244cc8a6a51428c5b99217626a73aca0675949a9520b56c4308a912e544b29491566299e16a25e314b29172a222c1dd330c254cb30612ec1a45d912156c882ad3344c20c5d94732c33c5d8379964d813d3739c2aab297d1522d458d9532219689a6a16a5941dcab1765f497a921352d4a296528e2944a8c931a53c3bca91ceb086788328a594a88ab13625e628db1532c6658629de2640ee77891136528739929d88992f2dcf7)
(br 154
(k 5 17 0x2163dc5d9965bca38a199e564c095f0cb3cc2c2a394326e77854a5e53cb489baae524594e7)
(br 145
(k 7 22 0x14f16e2149b13e5fcab8ab1365d93e2a41fd3f1862d45b95539c2947132c478b30c54dc3cd2f16f25e22ca885313e2cc9f93711e5188ba2616a2cc519de2c63cc598bb196424aba6613e2ecdb16134c1923147994526e4fc998ef26c39cb713b34cab91322432d0b)
(br 139
(k 8 18 0x1121a662822ccb35c488c928e1ae67833d4f2ca5d89b90a25e226abaaa15716a948aba5e7386782e95742cb2a7613b4bc42d655143cc53ce71ae44c6596d0e25149d83cd2f42ca98c928ea58598bb14f4ecc08d32ae2ae778a7a8a352b29131967b85bd2f2524fca58c514aa48c686ba96c88224d48f71e6244649436546342deaa95f2cec08aa865b2aae8ea2c60c5604ae99d4ecbb929644176c69b11522e84d99d292be8d48ca13642c5489114334c7b9931964ed650b755c2455550d490e263c751862a4528aa87bac6b292928e2243dca398a1a6524314cb08b2cc58c7328e6b84a83b93e5b87b992b9832c9b1e664cbf9810cb6a46495551533)
(br 164
(k 0 0 0x0)
(br 115
(k 3 4 0x208c510a5a52f)
(br 155
(k 6 20 0x42c2ac598c516e33cb72c62cc5a8c532e1dc4d95708927c6489144c55d554cc58d3b1131a6978948d753c3dcef0252beaae2c699875276564b496d2ba554a2871654f3)
(k 8 25 0x2261294ed571293dca28b72c232cd74ec6baae2646486b92636c618bb14613225462a522aa324b70f71922ec3f8a32242ad450899ee42c518b517630d470c51a62d444cb71665152f0cb26c36d431575bd331a91296546289113e424112979a6324a39510e230caa9452a6a780b19ae5595513e7b88596e22662854992998c329e9f8d490b1462dc648bb1860932d4db13f65c24c9b1a660442d290b755c32a94966252a799e28a1262542449b0d71c41843b0d71662d4772ce9989f1655844ed430ce13e9490a25e4cc56c1962cd293dc4bcd729e2dd950cf554a89453cc55c4d8f31121f4548cf12f2ca544ab89724c4cd9705552f24cb69612ce57ca1953296ca864a7e2665845495519230c4ccbb2da9d94f16926621c428c34a4ef)))))))))
(br 137
(br 130
(k 8 24 0x12b27e858bb2c628c9f9ae62ca29031a69789791e56c4491b10311b594cf1814d409b33c48aca55c308c549c35c5cccf5443528597324e57c45c7111e4bc449031a655c65a661126746293e19e24ca29de25e1ae8589d98e54cc08cb0cb1b69b897a0646c46c8199e1225a4308a516693ada23645c18ae091714a5b44d8aa98e2094f1966c8dc8c50678529ae449b22acce93306b912b29810f324e53d5708918ad4815a678822689b88d1e6428b2852112778db1a611a514b688b2a24d4b48612366586b8448cb364998ef14634c67852976052568ee0c5104c72dc35c8595f037a36214cf2a63cc698cb17555c4995b2764d4a88428d327624caf9571b632d331dec8850d2727e32ca6852a6e27c778c72762ac598939572ca85877ab61f561)
(br 132
(br 170
(k 7 23 0x4996e1d50b1373dc469532464a84a9121ae5185b9761615ccef0bb4ec8d8534ef36c1665cc931126789198e22e6182c2678ef156468f70ea32c598c308248c6391b364b285b8c70ba16e4294f11248c4f9322a26488b85588526e45d330bb254638a1a3648cbe95a2a446c3bc7b9472ce63c8b9374cc2c677a561269187b8722c24286d8bb32cb5)
(k 8 28 0x31a50c77ac22c24989913e33c9d94f2ae1a69191724e4bc51cc714746c19446aa2ba94d02557335cab8ab98e19e5984a91e32c3dcab9174cc2c26ca4e0c958463baa14a9ba7a6041769e8b09ee33cce9692bad489e92b13e2b4a899d19233cc090a14a224328c90f76a4a68cf1ae14449afa0f716124c6790b196ba9a929a2141c96a1f43162ae1a633d8b5d53d09e8e2658ae9b2214a99a9236604be8b571431c7787d29e16630cd924634c65ada1672762c25d9ee324d78991121526791b286256c58b08f751c5853d055952264429ae1965f45aa2e2562d56d1170c93dcc71431b242c6d8a915633c6484c9ae46cb688949d65))
(br 154
(k 8 28 0x4cc9793f35c2b4ef0453dc3e8911860e21c83e9e61363088d1120c2324551552caa884cd3d25406f33c3dcab24651c4988b26e4fc14648c953bc4cc8d18eb08910a63242ec33cd712e1bc859371923dc890b09123cc4b89b11624c4688d28ccd88f26e6643195f0de2cc5581d5542886d0ba0541044509a5b84493219e619b22ee51c9993f26e5a43dd5125e42cb513f08d96e1ee67aee27c6195318e48c858f3644698256b09ee5a4a89992965f4c59432a653ca389f26e46c9189198e30ccb12b12b28e57c9b8d346c365236042644f828eaaa3652ccf16149cc892b2660ce27c528992ee5446395335c458cb1a60ee51c6ba7e18633d4f0ab4dd03)
(br 155
(k 7 26 0xab9272665445759b0d76a44bc918d920633c24d3322e2ca44aaa2d24f8638b728c42cb29332d256899ac206ca4e40c99955594a91272064cca888d12a63456b6231a704665652945956d34c798cf12a2ccde9ab33261ca998d2da48caa867a2e69ca7869a9a4ec63895aa22a2978b2ac2126ab862a4e40d95)
(k 8 23 0x61db119eb08585650a93bcd91a616e2ccf70ab1d44ac95127314a3833842a8631e8b8f718aab855cf724c5ccb08a9256aa82665946f0c222c6195d1a655495ac245d0304ccf7584cb0ab97f2f663d330b33bcb4a761ae21481845976534b18d91ee62d27186b089915745c498cb1a6555991273165548ba4653c45d2f2a214715633d030d92646448521652c365231031dc48d610c55cc19c6c8972c22ed570ef2fe42cb494f19e63ca595d2c29d8cb12f0e2584930ef3dc40c7b92312f19d1718614f0c649d231964598e14b2fe9596b38a214a196d29a584638cf29e5549d9032ae57553)))))
(br 119
(br 154
(k 6 25 0x5856339c5995526e2862ccd912a8d9c928e163524a19ee5a4a88aa8f7112c092f3222361f52b13715b50c979472a2525771a6236a28c31ae564a793d)
(br 132
(k 8 26 0x25c39c948fe4ecce96d2c236452445d2b16623c5a96114d414b297622e4586b8c93dc45d4f15f28c9f854839c9e83aa92b0839524b19991364f442aca4a4529761f42ecd709510a59899afa53c634999c510a55c94aa61668283b87ba76958528a31ce714678d729e524468b33652709314945cd316d093414b497d4bc2cc4f4b1aa6aa82ec9493d1322a48289329e56c7b9554ecc7069a2e414979294dc166b79171431532dc61cd599d11a50d4913b57c6d8e74cc365771491a6ab895a7e166a785b8ab9b639c6495319ea886cada1ce365272b62ea97856869aaa2dc4d8a914a25e59a6e2561ce5d9a94a51b)
(k 8 24 0x16512b50c3594d28a3141ac831a61665144488f29a2346292b2665d8a789b1f42922a4c528a2344b86b14618a34d2b15a23cf346c619374a49e849c8f1262dc8b4a4678f727614527c359a641416c912461368d89910e1291144394311e27ca526e1e6a490a209334a44d88d1222daba9371ae554d49450d3414524291271262144b88b28a46d3b2cc46c46cbb20a5684a4b32aa4ecd482927a5489b84c9a6b18aa89b32455c2152725651473949276292999552ea54cb19861372cca194f15235c958f311658cc58d315a5f45d4ccaa65148d8e28b8b5)))
(br 149
(br 129
(k 5 14 0xb324e2b44c93d1274cc658a327e2ac618739762d49192f)
(br 139
(k 7 18 0x1346c85d91223438a8a6443dd492a616e3654f2be4dc53c5da362b5650c339c6c8cb2de57c57c999ae1ae58d4d0772d46454925e16546c9992f12ac684cce71ae5bca595329a58cc52d208222439d1b5b52904f1561aeaf97d2ca1553dc6b8fe2ca4f8caa522669b84f98646d0916f16f13e39cab153524cc9292d24bc27c949335949d8b2a6e5553d)
(k 8 25 0x2529d8359765f45b85f12924c5987f0ab5242ccd913f32c5d4d726e4142dc94a9e252a9a12212978c526a514f71cea3966799510ea1e66c899316314648ad0bea529785b8b1a527386b09b16e1ac315370b725c648ad29e9f94314628e4fccb05ba7e50d270b325e5d81962f97649c39c9394f25e5babe10e618aa8f71e6515351a64251b1b308d49c348873525d4a88db266604b18bb21228a658d318624e28a4dd651055b4628cb15f554a8849a522122129ba666b8658e229e4dc93a6a1b21ae698f34bc35d911054ec2dc235452c2254265091052865284989f9b235cab0a534c50cb51924ec27cbb13727e6286c86ca8a9a88296124e4ed7309526a2d49d9550a9424528bb0bb50c6b8c532c554a197f2b64d4a697d3525cd2f3dc0ce30c698a92da4256527650ca993512651c9492f4f50b)))
(br 158
(br 154
(k 5 12 0xbb5546497f1e630cb38b70819ae2cd2719e34c7b977)
(br 139
(k 8 23 0x13323ca98c726e316b7a765b4a592905d9ae23c4512949c49cf729e14acc80625289115a2a4268c71b214a4593724ecaab235639c575870bb184575471ee322ac86cb322ba798798b75342a5553141e6458d712761cac8d9194296e08a6a9e322939591593225290a1a14ec9195929e294478d92da49c4ccf72521ee34cc526e4a86b8ab9ce4bcd88c72ba6843dca525212a9386bb52186cc96d29642d092925a40d752cb4a5223cb79a12b21ae6793b18b2122b4c8a66252739031293dc34ccc90348c10e63a8e2fe9b899aaab286b89d88b19e5585992719c266819860ab49d990bb2867382ecd74244250b1ee1ae698b9a9e1272ec1365d8cf40c2250b1ee52cc70bb1e63dca1a460d74cc639962ce1b14eca48975fcab8f318e3dc8194b2da5cca194f54d75)
(k 8 31 0x2fe5cc63503336206b189b584ac88486baaec5894b8a31c0ce93a962b2a386ba9e24d0b1b239c4a47b9472da5d4af8cf1a640cc88c5266a186b8949eeca87bade1aead816620c6289925262c999ae858e72b636cb794f2069d89d90b26659c3394f2de3dc6c8b325240d2f06b903664b698d2b64bca89631ce4cd370bf9ee2169b9960f749c8f10b54c24e8586b1b24eca18d313e3dc40c4dcf728651d6532a39c49c8f192918858e71a62dcbb94718a3dc998818e758d551375242c24a50b11a1146992f2a23dcb79531ce654f3)))
(br 129
(k 4 10 0x1351ae938cb23685856a8e2aa918d30a939c998b5)
(br 132
(k 6 28 0x33d3b1ce23c42ccb12e2a4468b70398ea268550c25442b48555446d6310b27c33d4715f19c6c8c690535c24cca88ba164a846d0b34c46d2f09999691859a4e0b3554f71612da5f45b4954a439c6b8a932442ca5)
(k 8 26 0xb681c4449e6828aa98e28e6d9a915a28c515330f315a978314f32ae50ca29532665649d99e49c24e5b422465a522b24cd171165689718a236a39453525f4a2b3a2ac9793b12e32c4a95516a1c48b9e68587986d32a594548ca95a5547385298a2d499ac20fa738f327655c338d92c219e458c70d92cc3f9294146593f24eb185b91748c45c799511961b632cab9512764cd290c74bc49d2328e58caa8799ce4f8678ad2445b4b19a61633cca7945112236a38951322944895913e12293882ac22d4919ee324584554569b135a6a4a19652fa5dcc59811a642d1b1b749d3514d2ba5b4d498114624c659570ad19650c59969382166939a91b628c584f34a4b19950a54fca888ba8a252978594a89430e6858f32ae24c978e24d4739332aa6b816e51c33cad0f7244245a9414be8b546c5bd2725234c4a4d731a5a549))))))))
(br 72
(br 134
(br 123
(br 141
(k 8 25 0x328da0e4bf0e72ec318418bb1dc778b295513257c704a74ec2565290a15628a53a5e25e998648a50725484289baae2be14f24cf322e4cd65042a9e44ca2aaa32cb314f14a1569daa617e2ac659471b60ab5e42ad515149993b1366b45497d0d42ac3789b1552fc548b32541e6b18bb1565dc2ec9b1662b6a2a6a1494d4a796d08f26a1948c956294b50126bc89a55c294892560e40e9a12d41e86d0fa06d554c7919322264750756045e4479961963a87311e25c4d8a710621c4c9b907a0741a8ab1b65558d2f2b683a8528e2644c09770754ecaa9791b6b283b8ef4cc05faf21a8631844493b5144cc9589b2762245a8bb1664a8255634d595)
(k 8 34 0x17315f32ccb85f8558ea294b18a917621cb7926b28690bf1dc58c952a629c5947f07f21417e0ba5985f14e21c3f8690eeb28a912a2eca98d636ca789fa760bf2ac6daaa1b65a8bf93e09910e4ba6a3522fc32cbb51d2b10b14b27e5bccb1e653c594db276ca83a9a14bc2e6276979762fc9a8a92240daaa89516a4fc65865a665143425d9122aa2b95f19326632c9f93b5944ca2e16b4cc27d452a6266bf8a733a6549a8b517653c978bf112bc81562d53344c9794517e4d4caaae16302fcab1b64bd731044b85b0d621c2a4c931a10a448ca96a33e9a844a8e15625e5d8e29597939c55d4907388727e5f43e9711321d4428b54aca495722e52c978bc98d4cd19))
(k 8 27 0x388cb4fc5988b14e36cd59871a614a8c9234cc34cb51135446191b0a90c35e4e70538538a330c24d232362361fcb30a29268ca6653cef05a94e448b98294b9877186698f34cca393523246c45c1bd1b39c4787993b29239c9f1b654465d3b14558c6b91317322c4a8652ca26cb38b28a2236b79434cca7849a3225e218e70b2aae5bca7aa223222d47099a2e9c83b8e72b259ca194729e9a9de06f39c2088b0fe14f21cdb16620c10d2f26644c478d348cbb0a30e708b48c659651922945597630c4b8ef29219c3bd3f12f44c9b91922e35c699952fc0f65f8b309993f08250c4ba2e6588b8ce14a5189597652c14e699160934fd511371ad2fc9da360bf34d4f0bf0cb4dc5aa8e226ab89d97314610a598774bc2569994711614f294bb17e1a6658bf9334dc4b852aa613732ccf8a914e1fc4d92b17e264a788b0bb24d9517352c5fc97aae6b89786ba5646d350cb0cb105230bb36d0b))
(br 141
(br 133
(k 5 15 0x828599e64997e55c428ad08533c5b50328620a938d322e2d49d8cb)
(br 130
(k 8 24 0x17e15a24c2fca71362a440cab0772ec29cd908ca063082b53728e4d4c8aae2caa48524ad4cc4d48b11330ccf0d94ac1cc458a714a2764acbb13226e294d90399463e8db0bb12433c9595619e2ac9d99123c2249d8d92a49983652b30ce70b31ce5986d09e20c4b92714e2145d9562944c887059a6e678db0a71524d45fabe2aa4789ba660b333d2f2ee1635cc1d88924e4bc3794714a23c4c9432ae4654f2767b84cccf34c1b231a528ad2aa5f9272761269793f26623c378cf1a651d17)
(br 154
(k 8 26 0xcb26c568b31461a4558cb18115f554bf20634d3711e4fc2fc44c6c89333d470db4cc2fc7b8cb2ec1125f8d34ac33c7b9035242cc4dcdb1ee30c699571964ac43aee1b22cc10e4fc648671ccab99e2ec0ecf70ae1243649511e778778499ee2ac4a8c31e634c9792e0d94dc7ba8a1762545f85999e1d44792327e51c4c8ab19615f15626cf71329b8d320630ca706c9de1ee6592b2065282fc730a28e62d4518ad4dc618bc94a1b6558b1aee1952be21c5d9752a6b19433025fcbb9474ac2b85f8d623ce71791ee684be94b2a655c5d94728a574959752269382a66795b24e8990312a52591)
(k 7 18 0x286998f706b19b2869d96d54493899af22a6b1849d434ac33c4cd5716d4ec959492cc53c294bf11e4ec9f89997651c9389918634c818478bb0fa7383393b1ce1dc478c30d229a4a99e2fa2ec4d51448c598c92fa6649585a9261b665899a2611e7386db165458d039c959b62acf711e54d7528a26c5d8d33162cc47a6630c544a7a461ce9f84999e2c6978a28a549c0ef0b55128a4cd3b03e9233dc998cf1ce49cc0867a76c68a895b40d95))))
(br 85
(br 164
(k 6 21 0x415052cd8f10a5643289e99256cd097912f12632c9fb168b89eaca50c2ece70b6aea7988ba6e36c5a88ba06554be935)
(br 140
(k 7 20 0x2564cc599962eab99ee1ee55c4cc610da6d97932caea8a1268285649b9ee9e8c317e27a8187b9ce17e5d8ab8b52562de62cb68ad5e52f0544cf44d3b061a7a33d2713717d15f35c7394517140c22d5d4cc3dc73a4e56c958b520a8b8938ab9ee91836c4586f27a254308c90d45d41d0cf4dc0d4b50fa09320a7b91319e1a633d0308f39c751035f58d)
(br 115
(k 3 2 0xaaaca9c933)
(br 137
(k 8 21 0x25e8ba668293d2ca2166988b62c919270b3139554f70cf17e3dc9ea6e19e4a89e9391ee27aa99912145a89787ba6e34cc089fa6649d3507125648c939a925e5d8328a536420a1c9395142725986c97e28c939330932ec6185d9b616a414cf123266c88d313f32c4bc3dd914d432c9792718d4dc55c9393735c4aa7a15524cab8cf0cf62ca2b5220a2b49e8598a545c2ecd712a4286792740c41099a7a1b25f94b2ce4fc5a89b9ee1034f5270f732c61852a2e26aa9af232210a2685d8e216ae09270f7674b689f0d256c214cf19142c309792063657d)
(k 7 25 0x4dc27a35d631c4ce9d9352859450b99264d49d98d4144f4d92969586f11e17eaf838a7e55c27e95a6627c2fc1c4f712f35ca1a4e24e4f4c58a711e5f4bb96728657cabb220f34dd791b60939ee9e8429753cc3e98b2aa50c22c4f92f2766b97d26e2daa28cb13313e1fc8199926e0b34f52f2fa48c4989b1ee514d30f72aab193f45c2cc13d2146ca163dc8192728a5f51726a20a5f8db33c0ea594ac92738a194528b52da414a28cf45d39)))))
(br 155
(k 8 27 0xd72944f8ca1ec5189328e324aa842d270827985953d4cc415491de2c6738899b634c44c415031a69789e87d266664538ef1ce544c094922e5f52b1131b23dd3910313d195231176543dc40d331ce36c6989517e17e44882b1a4ac414ad0ad17ea387ba7a8c86c89ca2e42c2ccf70db23ccb06b8990ce22c9795a22e4b90314e27c7791928a48c7b8a51a627626638957232266818829b22caa496639c1b65699611919e8990522e1ce8187b94a5f8e61175549f8310ce34c8192728e524bc8f711e29cca96a0f735c4b96f28a1249f8db19655c698b514e1ee858ef1ce524938cf4d45542cd272664bcab93f2a234c649230d90ca2149d88920a2646d85f93e27652a261922b5171352d43648b82cd2b24e829511034bc3dd2310b2b45a8d35b419e938d31ce24d792921ae2fc24c54533324a493b10a19e5a8898e72b4a3a321262ca8194d1034cc248650b349c33cad10a3829d9490cf55c3dd194f457)
(br 154
(k 5 16 0x2169194f27e899472ca55c818a719e6a4bc92f08f14a3dd4514549c73949)
(br 71
(k 7 25 0x6b95b1b639c5f94316a2669d8671a619539d2327a0eeba8f71968c85bd271a64ec82a9e232979652aa3cc22c4ecf71ce1165149fa0617629d651534145bd4f1335549787b9e650d1713327a3dc5485f15a32c5a9552ca4bc1129996541513165266644739512865bc538778cb2de54499a469c89392f065aea4fc5a8a545c819652aa5f5491032b6554a99052661de4595127e50cd9)
(k 8 23 0xcb25619e7b94f15236cab8e71e645c4cd2702ecef22e8c9271e61f48908942c5f895b420ba675650bf3641deb995719636c8b8e748c5b4919174e55317e2ccaf8c31b23cc39c5295d2c62668288ca8a8b8b7aae0e7464c591348c55d5513342c2268c99e15124642c6ca8aa788992b2469f87b91759422c82a921135454309f1334649e94f2869d89188d0ee2ce8b8aa90512b635531462869995127e33d3916a3984ac99816664a661165d9570ce1765bd2717e8c832a16226b192351448c82b2a34c48d5516a524a1a061ee42c5193f1a633ca3933206544938858a91052cd132465e52f)))))))
(br 32
(br 108
(br 137
(br 50
(k 5 21 0xab2ce3797d31622c9daca14a6391b3b2152828510ea1f44a8b299d29e4cc82975332a2885186184848c5)
(br 176
(k 7 21 0x14a638548b71552fc5682a4f742c528959962362be449de1ee798184952cd35034a4e51c2e8892764acd7127166554378850ab48c9daa6081a6aaa9431ae184b699d4dc254c31ae4a8bf19e49c7794718e46c2a88916e114be85d2ca0ea64a122ce14a44a8a1f435c2ac549650ba154528de1f4428ad07d2241bc33d3308a2b87b92326e25c5d8cb28e2769991630c778c74e442d05)
(br 68
(k 7 21 0x56854cd71cc5b51b1962a65d8c52364c90b0ee0841e86d0fa1a4cc96e2a43145d12726648c9cb22137664d08bb20633d05105322e88554629324142d1370cf46c2e9ad16e634be8d72ca5b43e8bb2ea6485d4c88c91cd3d09ea6e4e4a51ae4dc3194a48c649910a233c3687d16d1742b4850aa42c8495523619e4e4528ea1ae9a98e14a35d45)
(k 8 23 0x2aa31c308c30fa46c5b97d28a3a91b18e6f4d69512d263422945214b28ca9bd2a231c9b9654d42882d0ba645c120a1235542c6c895611631c8515554c594aaaba18e21497bb21865750b091b225f42d84d33a4cd7510925425535042aca9b8678f725e4fc578952a2664ba97d32aa283aa361ee31c8d9451e6b682145f8c726a5585b29e26cb693723640c61a0a4c8308d72da2eac890329415a3a9920b7704b682dcf312631c4c90328e828c906929431c6112a2b49a95209915a214c705794a644ab06395319e1ccaab82548550a525416834a6a2ca644c688a06d15accbb21ae6484a9664dd3d))))
(br 119
(k 6 21 0x48c6443ccbb13628ca489914a4cc91a524dca28c726a5544a4c52c26448b9450b75552b18e4d4a18849ce12a5d8690bb322798cf15216e50cad13529450c848a52925984d8893251b)
(br 149
(k 8 31 0x1e666505314a785b9ee25456909072236a185d0f351cb38b3105212a48a514618a5d85f9862522fccb0cc99d28a4c8ad12a294a6969292938c92724f44dcd70a914e2fc2fc5d87d29a2542a5911126b8498f63221c85d1ee32c27a549911e6534ec8498f726462d1b085524448ad1765b87b8f32cc39cc319226624ecf8cea8a2246191b1ee52a2e2da25eb18ad1462ec538b329e3dc1c8c905a515550a325e1e6a48cb4d43dc9387f28a2cc658bb1ae30c4a47392a2b4828a55844e42650927a9189a95f2ce4bc9f92715a324798cb40c2dc4c8a52061455845592f35c35d170848d2568a31552cc4244c9032fc4ec675292a4264818288653dd910a913f1462b4c08f714a9b9123241ae398939569a85f92930d0b)
(k 8 30 0x9b9272dab789717e57c578b71865fc678f71e60ea8d8598584b716631c658a715e2fd1b30258c52a0a2361d52f29e2c28485689389b26a798a519629c8913d1ee67482a861e614526a8d93633c2944914e1e68588299623697844ada40c9e8a28caa3879b221ce4187997621250cd7059ca194740c4ecd7196206998e09e65344cd5326e9e8750d74148d94545c4cc45cf34e467445d6527a26e4a8c313733c3cd231373dcae94d11765445ce7322132a784ca0a46ca2a522ca1d49a92910663446cf31ae26e528f724e5d54902aa124d693d2ceb19274d5372165245299133a2cca196d276654ba86528a1f48493922e35cc9))))
(br 100
(br 82
(k 8 24 0x46c4353314e31c579de52428a8b95f04a5b4e70738c2a38185190e49b85daca2ac32a48cbb2ca0b4448e73bc9793f14625c5785724e2ac24a665a475051a666b835cab11331d3d06b871062524c88754cca792331a2243bcc72ca51d7508ba8a9c83bc44a661fc93a6a16322e234449ae2be2ac8b08b0fe538bb17e4fc8d8c342c51c9193b2a62cc329652662ac9b98d40c46445cb292618c2253b13b39c57818c4482d184559693322bc3f8e2126128999190f60642a87222ec685490625c4685d8459ae31c738bf0fe1ac0c8971061bc539691d42244ac99926ba89b91311731c739194f4464490b31765945d1a12ca9c8a78af21a236ab8e74d4f7)
(br 162
(k 6 20 0xb0a065cc73854a7608ab796d33a1ce4ec55a56308391ee42ca793721a5a4cc9552720b086135239c3f9231942e90324e5b4539524d565)
(br 134
(k 7 26 0x3a84595e2fc45cb705d3dc6d83a94613428c2d0c69611341363a8b7604cc83105a28c918a64d55509b1bc1465d8c257cc76345f86928e1ceae8f71d4e083d2c2134ce9ad2fa1845b84a4489da1618102dc970c08aa4d8a61165186b97e029b0222c550da1baaa5b437999224ce8690ca17630b921352bc418db1863e8b315611b0d24ac459522fc3f8e71861165b83a87f0420542e9462669195526a52431caf09b1465d8975941a845)
(k 8 32 0x3a84698e39c3696d075585752060e4ce9490c71a427a2bc8998e39c81b325b4e49690c268499839256585750d23888189a077a1242c7b9c133a5257546c9b82de9e917276704b694933a5f4b0aea7248191b0c2448252722461330752bd130b345d3734242c2bd7313d13744d350538af1d53b039a2e73889844a2e4fcc0856a721171d50931ca48c0a061de1a4b993b20639ca492b286684424611ee8daaa13d0d61b40c4a32060e434881892468610aa1a86849e8ea194a49560890925258d2566848d86126a2acca8fa156554a915715e228118b48e24e42488d8cf1e627a6b88d94e2fc418c70fe26646c958d71161ac5f93924e29c128f326c3cca31ce2c60af665134d431c42d3740ca929255442cbf8d714633c9e9691d442c679130fa4cc5d8b7a7a44aca0ef0b33dc8d0b363446d6118639cb393d1ae2ad19))))
(br 84
(br 121
(k 8 25 0x26e3142fd4f28a0e259a3632c7049ba2e574a58aaa662566b8a795f0fe52c9f9176446356114f55c4ad3511b1a94156310b4ec39c5b87f15e45d27085a6a8188ba862069188280b6a7a36634a59232865759127e5d44ad4526651c9b9630e25845a9a92aa7789f88d2ae56ca394319653c4dc773223dcb48a32a626ece93b16d49cb08cf4e433c5a9453422344489506a2ca8295712f26e0b44bcab31433c650f726a658b28ee2ca30867a162a69da26117314126628499ee1ce4c93b4ac2dc7ba3618a97832c696541a412c5d28e0b4af0991364ec9987d10632c49995184654350b718a5f41696a554236be92a4d428c5b91218a6049787792f684449350b514455d0b2722769998d33c2bc314ef0ce28c5f8b748c163664c516e5b439c8b8cf25e3dc5f8ef16ee298d039654a7877ac225ca382e9120945841686a575290b70c51749a8612cd0d)
(br 107
(br 137
(k 8 25 0x5582ad3324c2ac5f83595e15e499473dc2343f87d15a594cf13d1960fe529392321962ccf71944e468461514328af07a19c169952aa3487d06a4bc518cf0a22642e8529662545fa1a06912a4ec57a663dc468cf0fa1c806b6a4568bf0ba329911321f56532a5549a89a0310b4288390ba1f4268ad26a4488592f31c464779272be42c9788919645c5789c90d27a42c6d8691321944b89d93722ca50690fe678bf0fa0650fa17c93ae64644588c95e4f45f89505a294ab31433d03)
(k 8 26 0x5957d4ad0d27a53cba88d0a79961c43ea322643dd430634ae9ee2650d4eca387f14e2dc6788928a0559261cc57a6651c9f83799613652c9f98a27e5382b91212663a2e15e2cc538ef19e93811665a2e3bc979ce28c24c998c52565949d8939ce4dc33d4536c25c7b858c9ba5284812694a7a574c0a8618e3dcaf94b4ec24c634b497129e94a5e5d44ccb1a560a54ec2dc832a64dd27099a1a32cab9272ea5854542c09342d2b166aa85791711949d031271ee31d35))
(br 51
(k 8 25 0x918499064a4ce92711336c3dd190ee2b6578cb11939c4a53711b20a0d5551293142ca8d92319e868898cb2464653d09c92339c8d93d19e16e7789ca268b89d855a7a44c9b8db42c1ce9b8cf23281860ca1a3649c9e88d98a44c678a710d28c44cef12745c3dc94a4611b33d0311b13d36c5fa1611b06d4649b0f732c2251314e28c5b8cf21645c778b295548c4648286b40c1327b8c51b62bc8c8cf1461f4418e263a8e27e8c9433dc2b52911218a298558da0da9384c93b1f432d091552dc3587388d93b126554f736c32ca70e72bc36c629de19691857ace16e5185b87b9b65988d8658a53dc5786b1122fc4a4b716628c91a1a1de36d3d08696e4f49b94524e28c598db15e8981f45fa7e4f49393b2aa50c5988b25e45c51a1640d2b)
(k 8 28 0x711361ce6d88b8bf32c9184d86297f1266592f0be29c4c8b70658e65f86da860af36c6b0469b6919ee11a314554b71267787b8b70cb24d130ef28c2bcb309f9962fcb995f2768587381ce51a36a184a4828c750cdb09344c33d0b16e0cb36c42c6792946c958bf22e358b089aa7a1a82bccf2ccad0388951261942166d8cf414ad0fa465030e711b12649cb70ee1ce9d8af1192fc4a53d13d40c5588d98e126659130ef43449d0b1ce4c8cb0fa1a4aa83306a0c29a89b15e064598250e2144a684509a29422465b1a22649c52909232196b39472869e84c84531c328a1a0a22646c42c59832ac68688d98e55446d052d215e9393d59416e958b19962161784d12b11432d7129a32a9e91b1de51c2fd431664e5293dc83))))
(br 89
(k 0 0 0x0)
(br 50
(k 0 0 0x0)
(br 76
(br 99
(k 8 22 0x979b62327b8a399e2ac4dd291133bc6188da164ec8b850d472ea5548593508e91851d0b27644c7792725221a91891a7215546ce70ef04729cc31231ce558ea1b622639c498b748c6192711333c5187794e28662c6d91320a8d95520c085aaa3aa7a4640f43e92351c51d1317e8182bc62a8e0f4aa91705f9de0c548cf709342c26a23a063a9190a55141ee1d4ab20c19d051c442c0e29e92927e2fc8491b48c77885a0a2068b88d95e39c33d132b41ee89a526a4a2855a264d4939971165bc3fa1609309345ca526a424419121133dd1929e226464bf09d96542c5f91926c44caf15a52446485a060854bca30c53bcd7)
(br 85
(br 109
(k 7 19 0x25225e4bc579ee57d2b292869050b895e4f462a325543147ba3623219c498af44ca183e86b0ee26c8d9292326782dd2b29c0fe5b8a71ae4f4799132864188c91b2264ed232060ce0fe20c3e9572124dc9e8af2ce29c9c9ee40ce701cccf44cad)
(br 59
(k 7 29 0x5f24e44c1783f11a1f49e8a72dc3147f14a1bc8c96f0ea5247b84a4958fe28c938a72165f8b527625c6189ea064bc3ccaf10b2065248c9371133dccf095a363cc4aca526e4f4939030754cc538f71467385f8e71364f48292714e40c79833d0d2dc6190613f44c24d0b22e216428979ee05744caf135216c087b9170f7594cf0cf12f3dd1913308542d3b0f71e6a485b93b15e69824d1739cd7)
(k 8 29 0x2dc20ccf42c44cd48d4a1233c8b91b1ce40c9a88db220bf04c3e91b26a5445788543440d4305310a4ac41a7a1ae3093d0d249c4587b0de48c67853236d489590650c2bc9b1436445f8959ce40c3f02dce717e2bc2fa5645c818cf46439c5798610d6349a8d727a4a54925420c288fe0d724c6785f1864349d88d15e40c2126b85b0c239c6189c97e40c9a92a19e9e845a3233a3e8831363886b09c85ba56428c31ce40c5f94e14e1fca483988b24c7386b2b404987e13cad86f314568bf2ce57cb79491a61269486b35c418a70fe2c62bc1cc4b95f2b61bc6990d2666b93b16a20c629ee2663dc388c539c0fa424f749c1ce958f746c19c5f88d16c34d2308b14613c2f9812ca57c8687f26a49c7b8b517e8590310b30c63)))
(br 57
(br 91
(k 8 19 0x3bc3151b09993546cf30ef1ae8b88b88dac69485188d48c618679a6336418314ef16c1dca72143b8499ae4ac9a879a0a2565a83d11a1fcb792f186858458933dc2665792f246464948429ee43419cc507a27a44c6b86bb36ab8610af23419c5aa926d87990d1ee35c5388339c6da264a444ca318629c35c931ce0968d8d31ee48c2d833c7742c2c6949051ee2ae858e7085434f316520c555351f42523e8a722e4cc44cd71ee1a45794926a2562d87996a0ee8693d18c0f4ad)
(k 8 23 0x25c4b9de1dc36ca32561fc419232325a87d18609333d170ef4a48589b031e6998a48c619de4649b94e1864ad0305a98618a5549c90920a1ac2d8450ee4ecb589b2064dca71e67388992f10b4a427894a2e212a48e71a61dc8c90d146214d70750ba2b4464c524634c9e9292262166b89b22ca288695328a35c3b8db1a61234ac7993d29a45c978d328a94877a3222e828538389ae8187992929e40c6987d15554c3b88d0ce8d89b853a36464cf01eccf1464fc359ae28a819532364ac798d30ba48cab8ef44caf06b9b61d46792920a2267986da462563cc9e9052464656f0ef45c73867a3650c3388321634cf7))
(br 43
(br 155
(k 7 24 0x16a12cd313610c978f72762948b86997e1a6678e724e3b9030f61a62063b95e15e538b794615e3387385b9e640c7b8a719e2e639ca30f31ec9509f85b9e64a8529ee40c8c86b1a66b844c7f2b434c970d322653c4d8a30de4ec738750b735c939490b71de9985f07796e4b8ad2061ae578499ee33c8b)
(k 8 30 0xd716e7ba1628cb68ef19e45c24cb52762b45388995e1e69c87b8e21264ccbba6a0f343485a460c510a2945b15a5d46b95514e33c9998f39c4a4998a72164d4898cf30c6549f9572ba48c8b8712662bc55d352ea55456aa612b45cc7a9249c4ec2bcf325615e91a7a14630c739490e25d4aa8cf424a685188594a69815e7ba1a21a6b93b0f7294938aba2e226678434f339c5389d9a6534389555141ae3dd2b41434c778b719e39c5a87112b30d192060e7314518772662925f86b0e762c3ccd32062664248c9de0b639d2912b29c12640dbb26aaa849d2b1ee4a44acef53426a4a4f333c14c5fa162b51b))
(br 158
(k 2 2 0x212ca90b)
(br 134
(k 8 24 0x2bc3e85d0fe554169452ca1144a82149b12e33c918ea0eea88a50c21e6255290cf28c2bc8b0973141de5788314a1dc458a318a5f8c787d0d61ae1fc418f72145296e08a13645943232144418971c416eab837a7685839c5a95d2aa5242d02d33c9a8af30c4987790b1164fca791714f1064649189fa2616cb791b12e1b69788d8d72267796e22e6181467991316a498c321619cbf0b552424c2fcf32bc2fc46cb727225c6d8af14620ca28711ae554e70f30ce4d43f899a2620c1dd0b1ae39c9792912f17e518711361e65791933c3b)
(k 8 24 0x45c594890c21d4ca8949ce36c8bac699856ade076c7877ab631ea38aa88e1cea8a561b60ed430498bf0b739c338c34a453a322fa38a3622e232778fe212464cf0db13319e45c7386706750d1b4dc16c24c94a361fca19e620a6b89488d8f31ac2d8611461b6a18d728a0d62283b96a2864587f0b4186a3a0610a0f355484a366450b0d307d2de6d90b2863cc5a9ee1ce2fc24c3a9293bc858cf2864ecc88f33141dc2492b17e1d4418c30af3cc0ecd32063dd13)))))))
(br 103
(k 8 32 0x2bc931ce18c268532061dc859090ec22caf1d41bc7110d2ec429450752542bc7b03b1a450c8d09b25e2ec9e9352dc44c5a90621293886a520ea538d71372b45ac4145a9e640c2fd1312735c418ad27a085594829452924f484a5246434d1715c5442b82ba264a4a286da1a2549a8720d650c0281f1ae0f4258830ce214168c516a43415ca7184113136be8a32761ee3a9454344694d2ca4149a8e710d4a4799274e428a5d8d70bb23446cad1ee4dc6288d92934c46c5a9393cc20c3ba161554dc538ad09b42d6b0f32168281c50d10d4dcdb20612e16e2bc931375943086d9362a65a8a2a2e12e3b8978c621a1a48d93b25481a2608695e5942da362d45452f14e0e43b90529239c8190b4d42a68b9294f42d4a28d70bb415191cc1468991b0b724c8b85d87523420d0d0a31f429c67252464a285b98a6384a88d20631c5f84b95a1fc538469361ecbe86396e36c49)
(br 91
(k 8 27 0x1133145394926a49c9191720a2344a95533a29a24e1d94d1de49c45d094ac19d4729e1cc2fc391e66288314e234aaa3627212a94ace0c612a949ae2121cd3d08316a28caf9354340eca50550a72546588521a0844b86594a2d4358631245689583597635ca3929084a3651446d2922e07a8c8090de62859c733dc1cc210731a41849507329c1ccad0cb0952bc4911b18a2e88d8ef1ee5285a85798a20cb386b22e44c568cb1a611c6b8f31de2942f14d0929eac61293141362ce5da3222e898ef106b187d15a434af98e0459e615e8298a1e6469190f34a4529090c519618a7388d9e623289857aaa18aa38ce256594a3a7a19644c3985d11a294d70f32265685a90512a1e6628a545c3cc490a534c11c8b94e0ad4a4c74dc116498cb1464d453c948cb1cc1cd3d28e10a15cf717e1b63dd2f13d48c1f52706d45c1cc29d371dc19caaa360621e6a8a1a16a234490ad31d0b)
(br 109
(k 7 23 0x53a0635c738af1de4ec3590513d12918ea2a3244c29c338a315e8d8a18d715e4e482916529550d72864683d86b0ec0c620caf93b2944ecb51e625d0d01fc8b0b634c5194a62831c8d42443431c8d144314568bb1bc5bc4d90b1162d4568e609596a849352063cc8c91320a174468aa8f72bc528399ae2322768d98e42c3dc6388495e948464c72365389592907342cad24c2d46b8e72164a4258c70ce29c7d)
(br 82
(k 8 29 0xa318a428b526a594a49370fe2bc5195f2522ca9d85b0bf42c9192b1510c2524d70b29490b48b4342fc9b0429492761d8af26e51c6b9a62b45386b8ef1245141d8bf32c32d0304643b46cbf8ad28e49c5190326e4cc248f719635c9c93d14e738658434bf1064e4698ad14e1a43b0de22c0ecaf22640c39cef10d35c950949ae21a7b89b2061468588314e1965a8539a611b4dcef08515e254710519ae3bcad0cb17e2d46315c2529b94b1370212ea8ba3222e44d2f0a64d493849a4628e7388994606f44cef13746c3bd5f0bb13735d0305d9ae4a4778a32b43188c9231ce4ec5680f5192465d881a6e28c2ed5f15f32c434978f720629c9393528e15a9ba361952367ba52b189d84a4bb0fe44d2f09214c2ec850d649c9191b14627a568cb0a34d4a390342c0ef2ec569752ca1ac91a2615e658bf0fe25e4d8c694657c939032362be9a9191c4c7)
(k 7 18 0x1064d8bf1d4628672520ea5794f20a0e61464a84a95e232349052ec568958ad15c2ed030ef35c6312a3e8c6289464141d85ab2a0cb2d47b89b08b2bc750690670a632cb515a048a8afe08e0de3a8620e628cbb1374f43b8613cc21a5d8519e62e8578d72342d45f8af31c93)))))))))))
(br 48
(br 108
(br 148
(k 6 27 0x5b88511e2fc638c319e6c43e8e729a2ecb48d70a6a3642c9524e3cc4252312b524a3905149574be8c6a7a2fa4f48d165264e2945)
(br 176
(k 8 28 0x48c48c0f72ad351554242ad630e61565d95f1464cc2dc79a7e85a5630c48ca718e26e81884a862125d53d061a127388599e23ca485d9de57cf34fcab95650c3e89328e42ca985ba4663ca787b97e2ae3990315f3bc658648a516e638bba761271274d4ab4ac57c9ea6e14a4cc9d96529e14a2acf70ab49c9b92311231d0904795618caf8af992235451861560fa93824c8f324a994518e4dc9d99e26e1f4798cb19e30c9d8c717682a2627616e9594d17558cab8cf3625b44d5271963cc4d51315256c37a89a8e226bc8294ef24640cb315553c44c469952b651caa92319e4ad8d18d2ca9b87d2162163cc368771862fc4188921250c3e8e72ea8287792b1e66289b90b079a269a8c50a5325451132ea26c658751665bcb69452924cc918ef14a4eca789aa562146287d3dd1b)
(br 164
(k 7 30 0x5b8a1a6a2cc5f8cf1564bc9d94727e30c3bce729e534b6a3632c45d0512b35c4a88491e2f263895826d2b1322cd1b3dc415032be6b4599c936259ca18c53aa734bb93b2dac093f26667446d093822de9788d96d1ee29c5993f266bc882aca5746b8c92d26353708b2ae3dc798c716e51c6497926e5dca79094f42568d9352f2534ae93d2a61f44689549c4d57d)
(br 188
(k 8 22 0x3cd0b0f346caa88da6a0f74145f8a2a6ab1893ad207546d5709a9474dc628f729e2ccad8d71e62ed2f29627a999432ea156254549374bc5193514549cd729624e8d8a795f11e2fc31c991568186391626e998799861334f43f8c332c49c51c4693746c1f442895514594baa9645c46d3333c5549b93d266514b89ee89828ae280a20a5148d8b31e620c3687d0f45c5bd0a5594ba87512a324651733163729b95b29e554bb8a74fc31c8d9672b6226a196f22e2369b96d29e2362ed273bc5157d)
(k 8 23 0x490e6154b714e28c9a8bb05f8e7152aa869254022028550fae88a505a3a22644a8a91ce62814e82a36554b298110a2544c8548a54dcbe89ba46ce80844acb72ca828cf10e1b44a88f11a3282956d2ba48c8982dd9d2a45d94d0055d4a78b6aaa654be98112a3154514720645c6b98e0cf2da8d8870bab3a3294d28a48c799de25611e8b95520659445c44c8b9474bc9398e53445c54d1342449d374f48d95f2763bcb394f25649dbd2ea45ca695d35a6c4d098d2ca5145396d0ca674c9)))))
(br 100
(br 84
(k 8 34 0x37a8d92727a1fc3992315642c958b30ab20c358398ee0dc2664f49324e4d849916b291717d4646532a1ce1fc4585b30255c5fa6a21c4d41ce3cc3b90923c7b93d1b43501514e45ce49cd28a704b68ef23226abc93d5d41090e76749396d3824ac9e838a1622c26c2936229c65594439812326541aa761744cc6753b23428a9d9950ee11b1ed790e218ca691916e1342e88711a3e88584ac8d91702ac655d5193dc5189b0f73bc9309321c5f87b9ce2342d94a08a18e528bf13539c0d4f317921c3f8cf2ca21a21c4d11a07469071216c684cc194a717e8c94d2ea50cb2835a262f28598d25681955)
(br 103
(k 6 23 0x11b1b63292635c4cd030d21dc4ece70bb3cc7b83dd331d42cd2f0aa08a595950695544dc89889946434738772ca9a835046a0644c998b31ee2dcb2a4e42c22517093424428ab)
(br 62
(k 5 14 0xa72349d8e70aa654525350ee1b46183521a2acb2885)
(br 170
(k 5 16 0x11281a263bc7393711e55c539492ca1de2253d0ef42456d0d1ee5141a8ab)
(br 132
(k 6 19 0xb089392f24c739471862151b2564dc9184d93344c5585d8e718e6d85f88695631cf70bf2564bc9b92718629c8d91712323645cc72cc6549eb8a0e724c55848d653dc9791714ed4817e7b9262150b2946b96d)
(br 89
(k 7 19 0x2761450654ed190fe498f32061549a881a2e42c1b67b8bf1ae0f61dc438671ae29c55cb29231b67b88b8db42c4792626628a7b87f0ea524ae90a176c6a324dc149c12864bc6b96d32a4ac859132ca4ed511571262ae24d1310b4ec2d8db26a5248ca7a17e42d032940e84d)
(k 8 26 0x18e8690b1ee4bc9391322e2caba824cbb1ee39d1932a1ce3cca311711442cd709a08929a1c4ba90b22e1d46508a5f822a6a08ca8a3cc8b8d72926349991a818235031a43b85248195732a39c9d9271ee45c8c8652ec5506a30c5587b92f0de1d43f9171ce21c9586d9de2fc388a32261de4ec8b92f24e44c464f70ae524c69651495e445c4ad1b24644c7ba1a2363bc458932261123b83b90e49cdb2ec5248f0a708921a45c739de14e4d8a326e3dd3309311e5587b87788f44ca491911939cc698b2ce4d53d0bf1432ec558a313630d0b0a726e0d6638bf40c23231d732ba1266d92b28e1fc5f9491de39c819ae528939232664ac3b86525e2ac4790b0ab36c798350a53dc4cc44cb29ee4bcd71864288588d2ca5144cc3b9de3dc5384506a2acb7)))))))
(br 84
(br 121
(k 7 25 0x11708959446d0525e1c4678414778991b651c5593325e20d1b22eab8959ee20a5f927067a0a89832a861134d4b512b1334dccb18a2365547b8c529e50c779ce1669d88da4617e1c88f1321746b94f1161fca392339c9592926642c658678479964982fd575943145a91218a9d84996612a4d42e9231124cc658521562cc7117d1950d05fa6e4cd03)
(br 107
(k 7 23 0x4dc9994528e8c84d19e42c868859454a414a598b718e1c5652121132cc2acb7254aa8948a719e2fcaa8950b64fc998b745c42c691172266284aa6a12f1deb993b4ac15618a999ee20c4488b2be53c598b70b71568b88b94e28a43484a5225207e2245b97f4cd0b12951c4a42ac49a2e6385b8fe658499651965181c53b13b31c5191349c4645b8a321a424464ef196738598c723251d03)
(br 56
(k 6 17 0x8c935114e720c4483f0ee29451c3b84acab32c8984ca161f4438ce19639c4d1de17432c5b03f85f09651c9a9053dc2e8ef11e499030658e720d330bf33c19d55)
(br 65
(k 8 24 0x1131564990918a22636d0b21a2fc2564348d9ee414cb10d252638858cb48c9389f8db4ec50c9592324e2c26294f27a51c2550920a73853a061b61b62dc47996254f72524f49988b1262dc2ce315631b6d18a737a28ce708d8a2a28a786e236358b19de1de2faba90529eab87b93d156634b392b2522d4359331462dc478b31de29d2719544c3bc314e74ec28e63a068c8598cb11e1f4a388724e31c3dcbf14e16c9d90323404a5b81acb71443b90321a39c6284d16a0b489)
(k 7 21 0x8c93746c4150b26a4bcba885a2649c32d1713222677850cf72367386d9133142fc0fe46ccb2dc50c930e74bc24cab0bf3140e6739de1ac29d3b0cb2cce7136739968594a57c4c9131661ee39caa8892dc26c2dce736c1127ba2e1ac21a7b94e1ee1ce659163bc3dd3b0b728c28673a4e338ab1fc3e8352ca434358870ab3142ac9b09a1562d8b314621652846a7618a778770a52b1130c736ccf0cf132294738ab16a2fc8993306742d03)))))
(br 89
(k 0 0 0x0)
(br 70
(k 7 29 0x14e1fc398c70ef24c7992723245c85ae62aaa48f70c616e4d85b94e55c178670fe36c28e3398e20c12627652b8a654c6867aaa2dc478a72ec06531c959554f4798cf06780a8ca0606ba7a5286d10636c958f32865543e9961962fc2ec4f0a52dc3f8a70da16e29c95aaa0daa48798db0e65249ba06828318a197629c57d35103514e283992a1b4aa8cf1063cc2882d1a428c992244a47503492a55885)
(br 76
(br 107
(k 7 19 0x14e119314ab1b61cc424f72562f24ec4a88944c29c4492618a38a124cc9597926e5548690519e24c9a929524314a30f721631c2697e10a4a49d9493cc256539de1b67384a53d2124ac0fe49a6e23c34c94a921468c8459de2662ae628e62327396e1122fd03)
(br 121
(k 7 24 0x179434aa93524cb50ea2143688b05d30c62849a762923b90327a236828628e21263dc698b510a22cab0ef49c24ca388b0e21749e94520653c93905049a1a414a339c33c434ef11e6d85a85aa52918868499568b83592b13709fa1635a363bc7b835a260bf42d3d1ce20a4792312924e53c7b92b08e44cb38450e6514aaa2e314b7)
(br 149
(k 7 22 0x7308b45c2c62fce71293bc9a95546c4cca3a4e1169e80493bd4946c8b87542436d230629de292618bf0ae2529d9672aa2acd30c51c42fc9f9472661ce918714343bd1318a0fc5b90528e05aa4a324f48491725212f1de514c52e25b51b0e248c26ca4a86106b388492914a59c8692316ab29130c50b536d3b10d24cf706996e3dd0b0c30a739d03)
(k 8 23 0x14621a5f8c508911b3dc5b89b9ce40c9e9270c30ce7785fa460ef4d4b509b16e24c479330b733c698bf14640c61a26a3882a5214f46cb526a30c918c516e8988f08939c21a29c8933aa19272125b41ce868895543bd0527619e818bc98b4f421a31d2f28640d710aa9de2ac5550d28e4bc82903524165434435790eab19491de4144791b28a949060831ce254ab26636c44c1d4773147785f92653c2ac9b0bf2160f462852956618e22920b714548c51906294e70e74ec9e9331a628e77862aea28e2589da2645c2861265a90612c9b9331a623c51c53ce72dc51cbf14a10624d5714344cf70699473147506db8a67832a8d8c32261ac6d8c70559ce6294927634c31cef58c5291719eb885154740d19))))
(br 82
(k 8 23 0x85a364bc44d7522e3bc7b86597e15c4dcc50cb52473903067286314358950e21ce3985a8f621c3b88b07396e1e84294616c19c930359265f9030c527e65a5607a1dc5cc6d95f08e9d9272268d8731134d4a488ca8e08e5452b0af8ef0f52911b41431a86252d49530855141a41bd1b0ef31c328bf19621c36d031ce18e3886986397e2d8d62161de3986519640c94894a4e2367392f126998a4895aa64a58d0c70031de17e43a3622e918d30ef36c2fd0b0cb44c3dd4531445c4986f2463142d92b11739c21c9b0e72fc6987793b44c36d0b05f98a7b836c874d413346c73acaa48ab96524651c9d9494a50d2ec1ee9d93316e4d49390b25209e5d86589228c3f87710a11e73895a0604239d0d145116498818771265f84350b24e464a88859ee06b4ed1317e28c27a93a062267793531cd7)
(k 8 25 0x658db0ef26cb50761cc39c5a96e1763b9452ca1b61686d05b85d144be96505a2fca48cb28c639050851448496e1942d87f144db2ec2d8d31ae44c799464f43982d28a136868638f32fc28c952ae4ec378cf17d2d4c50518d61cc2d5430db1f41dccf07b8cf144429452ca8682897e5243bc434950ee0f46584b15c2dc8308535c368c720a498128b710a464659290ae3481ce4645d0a2194b705a2ec399161362ec8f00fa5b87616e2b88708333c691761242d4678e631c6b88f0ca414a7))))))))
(br 164
(k 0 0 0x0)
(br 56
(br 100
(br 123
(k 8 26 0x932148b91e5a4b792f29e4ac9b845a6a49c8d8490aa11e86845a3211e2149708542424c6f0855142295e594558578b2a56434126378b344c48d5709346c675190930672cc558970361bd17063a264ac3f8ae9564bc4ed272da4e48d90d23245c4cd7904a5149a88a0ab08f2bcab9514f4425651ae46c1bd19214a50499763cca285d8ee738ce8fa37a1262cc4f48f26a2bc6391b5948b87d06a0fa358228420b42e82fc8b8831ce9e94a07d17e5ccd099d2da4ec450ee22c8c90d2ea4248b92e21c2cd8d0528db4f4498372ca1bc2987d21631c8c873a3643445b2a554a9)
(br 103
(k 8 24 0x44c3a8a318e4f42289a91a0c724cef2ae26a938f307742c2a29a89d9de50d1b063a2645c9393b21618e9e9121274f4448ca1de3cce706f40c5559d085a4e40c398ef2de1ac2cd1b11e062aa90959445c9390925e4ec738f32166542486523653c55499a7a40c850ad11a5bc1b93d0bb23d19040ca326e45c368af00225c4d8bb0923cc8d2165a45596510a4e477a8a11322e22e3a95e194858a32325150d13d11308f46c7990b0ee40c650fe22c1a88725e6348c9172aa54846d652764bcd098d0ea5448590922e5542a90d10a4647d)
(k 8 24 0x3a9090ab2148d8478e74d48c8aaa1a25679865089166a28458ad5943e89a83b9de514a913b1370e625cef0de1fc3a8a307722e558e72944348b98628a4dc55a0621249c2cd1718631c54c9792713b46c46d2b16522445d390895142268d92b2e69a9de1432941ad1739c224514a88893bc6d87397e1666387791627a61a320c6738870fe53c47ab64cc294ef12e1169a84933a424a2844aca5a4598449b686846ce728c45c9392f266818ab2ec22e8692b24646c938890934d445cbf1461ae31d0317630c40cdb10a4f50b)))
(br 84
(br 98
(k 8 23 0x3f91732c4487d2aa51c2e86f0ef24c4592f24e21c51846ca531c31c8d88d9de6d88686da263bc269172641ee57855a565f88b91b12b32c2ad3d1de7389c99e2561564ad1710942c4c8958a62262ac4ba5e256b48bf12b1dc25e558890b62fca389928c2942ad133dc4cc448950fe65c3e94b17e2268b8991ee678870cb2d2ab8559ce21a31c3488719e1dc7391715e4dcef11349cd7020d751376c4ac9690a2ce91328e7049c9a92f25343bc958e700346c28d6f0a2328638419ce3bc9305d554678994140d211e659261f44c8650e629615e77a2615e978450f62de0134d71a56505a8695615e5988b97e0ab5acf70f742c565050b349c44ccf067a662e64591711e534d197d24651ccc86b146114558bf0fa554aea3602699e498b31461144a8bf15e1945110536cf3)
(br 130
(k 5 12 0x858891ce23c578a2926216568c71666341295a3591711e2cc77aca4d4bc91909619ccf)
(k 8 29 0x27a498f72e24ac1e89a28e4aca52764e435c7f11e1f43d94510622c81895a3627a4fc9b95f11640c86a6a48c6d9963bc35c20ca52bc4cc86a8e08348c6b9272366386593d15e39ca288723640cbf5941269a849a7a56824c114998ef4ac8584918e0f45684d4f43e88f11935c86b2a0b3aca31c479470da08456a7a5149aaea1260cb4cc9384ac68958584848c723245c450a50942488b4f49c8310a20f4a28d71271f42945d05fa6a4644d0f714a4c8ad2ea3580857528a59481810a164d4458ad2244f44d455a4e55c3b8e72764cc45856a3645c34889a723bcba86ba126348688923267846d1325649c739231393dc778650f745c675a1112434c69e610b4f445cf711e27aa390d07a1b42e9791161f4128f30269ee9a87999e4e46b8650d427a5746789aaa8858858579172267ba56194114cf28e23c0f48933a0946b9391e643495)))
(br 89
(k 0 0 0x0)
(br 76
(br 87
(k 8 24 0x35c6d92f12a1bccf44c5f8d314539c4d4ef17949cba89caaa63433d3d09c88a8b80f5132563bc7391727a49cce91227a91846d1312618c938c70ba3bc9188f1d435c35ccf40c2551908b9ae0ea738ef2fa1746d923424044779131e682835c2ea561563a88f2de2fc4249aa4e1e69787794545c4344b18e14f3cc5b45f87309a4d8ab04a8d91907999d28a478b2ace9183a8559aeba86b8f336c5448b9190ea829ee1134e49585b0e628c618d32062544491915a19ca5)
(k 8 23 0x8b98e36c2d92324c8d92b1ce20cc50e718e61815a49a1618e46c2e98a1342b8731060ba6188925c2fcf31350e60944d49533c39c50ccf1b446c399a60d71cc638e726c2fc1ccd722c33c35c7318619e63a060338c33bca293b24c8c8959ae20c24cf324e14a6d877a660b431c730f342c46d0309339ca30d31b6224434c32324f48191e07f24c398d33dc40c9a881835c7528a638cf42c31d511a636c9c8e71ee21619e5688346c2fc818ad48c2fc2942d46412640cbf4ac0b436ccf4cc2942269a91933d7d0348771d50d09e9556643483d3aa212ce9452324349504b22e39c529869790b0b622c4ac3f2663cc6985f0de4f46187f11e12e6787ba3627263895a4e1ee46ca18cf2de56c6388b2aa35c9990524e4f49b9ce19e3cc6986f18e14c22cd745c44c858e72fc24d23314ab))
(br 87
(k 7 22 0x2551709509514ca51173bc1746d0533cc3144f4bb19649c870cb18e3cc248f71bc2949b8c70e623c438ad0923cc778d312e28c7707519e2b4236498953cc8b04b8951bc5288b36c254638418d723259c478c711c3a91ab298b1ce2fc9e9751964dc4d8a31ae5548288f1262346785698e1de32c6398a19e3688b0d71ce434aa93725509)
(k 8 26 0x17e2667385f9ee4349e9192662668692313b18c22e1b9ee2864346f08534c46ccb09344c4350b2062a24e45fa8a5297614a478434519761244a93706f2fc569090e66b86d01fc3d93921a21c1497628c0dc6724c739672a61ec9188d9961fc93873146629190310e70fe8495a5286d1066388492e0ef0a31ac6b95a1942547328a434418d311e314cf08514a28c6b86d0e60ee148490fe2124b88f0a521c294c705b1ec7b9b60732b4628970ad39c8b08b1760b4a286510e2fc8b90d11e25c248c53cc1ae4344288b98e3bc8588f0ae528cf11639c6d93610b32c9d85d820cbb31c932063cc3689706f36c8d))))))
(br 84
(br 140
(k 7 22 0xba87b91610639c22c8916e1ac20c7f58c1bd470f718e2dc5f8af2ae4c826e534db0ba32ce706a2345188b0d64f839d2b28e8b81ce6d98aa289d88344c3dc4f9573bc256628af10d2dc22c9f0c545c1068d917514898579de2cc9307ba263bccf0cf40d131ce3dcba8991662dc5588310e33cca93d06a22c228328d20cb45c7b93d134818ef11a6b89488b2660d44a57d2ba4f42698d1ae2ccad)
(br 176
(k 8 27 0x11c358f72ae31c738b51e69a8d710e094678d26b4be94d28a4e44cc22d3d0694d4134b50348d68d889aaa27a6b8b35944ac85a5226a4acb2a1a17426a4591a17ec68434b52f216546c6387f246435350ad4a4ba85d11a35c9e9452164484d49588315a99837a52276938f309e8d29181e912054778e7022d2b2c694a1a1160f8898920d28d8939351ce3bcbeaea1944d54506526a5a8a2b3a4a89493f24621a49d3328a53caa89fa6e1ee958e72361ce5a86515e62825636c8d8ef4a435d3d2e2574ba99d654aa8252fa59419c7b89a18e35cc50db2ca2dc498da0f73142685716a31c1491b2ba3bc9c9471ce228448c533c1b4348af21a32c6b8ef29a39c8993e0e62e89491a163166574449ee3bc679370ba5349e88d1ce32a1219e42c44d3d16a48d03)
(br 188
(k 8 27 0x53d8d24c954a4b8a162ca42c6525e07aa286c99e39c594ad146129266b29453cc45cef1292bc4f52708685d29a1e886936194b899515e2fc5694346c45d75133554314949272d428a949661554343643cccf1ee32c9ea6e53cba89f1ae9a846d371de6d88588ba7a195030aa8f713e36c3cd0b31a9b8c52961e69985691b11a9388bace0c54dd2f02519446c9992f50c4dd2916620d05077a0a13e314434ef0f4254b30c742c818b199626a12a1b43d31e40ccf1b60690f4d717e03d62c9b89f4f445c4352f13e11b6053509a2365a89e98aaa84dd1b24e31c7781e9ae36c24e9ab8a20a978cb10d09f5146ba66bf846d3513e49c858d711a22c5dd0d18a45c9993715750c3293d51c3145a9272ea2ac4a92f11a08a51d3d6340de829335c513)
(k 7 19 0xde3586509c8cab38371550d695820cbf50c1741ac6522c1ac595432725d4aa9031de44cb50f726e2ca958359de33d0909313723649ca2b9216a4dc4589b33c2e88d39a365350b543413319e675c94dcc889b9674a48692a09216e32cba87f19e42c818c71949f0951532dc518ca645392863dc848bf206434ba95515a4d4d709492a9e801f27cc7322554828ba36c8d85733a33c2da1e96a4f43986531489))))
(br 89
(k 0 0 0x0)
(br 108
(k 8 32 0x990355545e49392f2661247389b2dc3186d1ee2fc419320cb45c9f4145d8c30892b430c56a8620a21640c4493213e568c32766385b879a6e35c4f94317eb688990b044a6e50c5d8af46cc5031d652ba21446a4ec88651912aa49ca18cb18639c4f91b4242645184ca6a65c7991729e4ec4d4af15a4dc9389f28a7781e644a664bc938c32da9c844d272664bc619034f415344c44c93a6a22e628755e4ab01327993527a19c5d862a1242cb70318e66b8779164489991b45c8185b9960ef224bf09b3dc7381d4629de1141124c8ee18c3695e18a3484dc890ea5689b9092062ec9a93e0da6185b8ca2ad2b04498e18a9e89f13911a9b99d2362b41d5350a319467545156918a790b14650c5588d15a4f529)
(br 156
(k 8 24 0x2462a25cc578cb2ce4ec61aaa4d4779454cc3a8bf2a631d130a28aaa6e5ccb390d28699a2e49c4149b8652da254869270994d4a29ee20a44d61028a50ca696f4cc932aa5b4938c721244aca1265588b8bb15a30c799510c70b3ac245c9799d4dc8689baa2114604c891758c5153b44c438ab33c28a2d48917635c568f712a234a784ca0a64486a521330ad15d16a2b4b2a261e6678db5541e68bb3a266a39270b54a4a2839a6a0e6265050ad12a5d8652242d44ca1a2ac69)
(br 12
(k 7 21 0x3146391b10626a20c4f87f20635d131292fc3150d31a254014498f310616e858490ce0944a47f21a2fcc6a564f44a48d16a1ee49c6390525e4d4a59330d734c30cef10b36c518e706746c434b511b2bc4f50310d2ca5c4ab85aa162344290527a315131562dc2495517e8696d29e4142a2415991fc434b526626e9388db9222ea1882a264d42acaf0574f446d033cd79)
(br 68
(br 132
(k 8 23 0xf70d724c6396e5357310e6b92b2524f49194d22eb2865a1613428c5b1161a43b85b92324e4f4a68cf11a6d86b85b9964a83d0b51d432c9b86796a1741696520a738236629262369484699e634858f72aa16e6d81cc459260b4d70c531c99031d131294f45a95b0b6674868872864dc738bf265570e71b64ad3b13d127176628c71961963bc2185519e35c3f8ca16e9b8f71ce0d34dc3a9472ea314951162764693e0d74a45d89496a24c2ec8b10627c46c950ea31c31c3998a22631ccf13739c4a53d0b713221c27c930ef4a49392319e36c32cc70d739c5351b15caf)
(br 168
(br 141
(k 7 24 0x20639c9d9450bf3ccb294f10a678898e72e64eca78853dc85873b225b49499d1de0aa1d41ac41a0a5d4ce885464146265290c620c3389b10a644bc9132322542995531433d430550b422cbb07d1944d41f51915a6385b4db26e44ca994312a214a78ef1755e49d99d2d419eaa85d15555c8c99d2763142d47528a5950d)
(k 8 25 0x3bd2b03aa1a32d2317e09467855123254464659752863cc5d923276554f71234d45547b8e719e5a8268990b4146918cb31c48d3d11a11a8188c95a2862ea9193b0fa5549a8f316a5152f0594b54a49d83595a2343dd552064cc55d2f2462569e8a312f2ec2769594754c4ad7502b92aa286ba8626e6782d10d31d0b14512a2ca8690311a4f465097a524dc81a0a2665cd0526a4f49d9630af55c818d34dc51c699231e6518999960e6be94312354c7781cc6595e7b83997e0ae4d50d04fa3254c958db2664ec9797d28a14cc504d0b40fa514c52ca434c70c521a5d8b290509a40c9e88d1163287b93515a5343a86518a654ba96525e2bc678c72d513))
(br 36
(k 7 27 0x20a4dc9589f2152928644ce493d2161aeaa8aa91a40c9910b2b46587b97e09f264cf1051544a4c70aa91a5d882a6a13e31c750ca15e1f43d86707a05a568752d439c4ca1a1320caa524658122642ce48d622622e3596a2521b83abaa0994a4d71c94f4554852861ae3282dd8126a86814d450ea5d4aa8b5674950b508c9325784293e19c3a8c710632c27cad0ca2ec6f)
(br 24
(br 70
(k 5 11 0x7d28a8c8e619485923664c093d18e11324ebc8671769a929)
(k 8 24 0x2bc4286702ca5187a3e8e60b44f8bb0af1d446c57a2e15e2b88596a1374646b87d252c68378be96a1d50d11b1462ec7791320642c8698e1764588295a2862d53509bac222e948db4f41de4291b16a18a8c9751291ee829d90b5434e6882ada4d49e8ad2642d41461d8db07d33c3790b1ee26c9394f46c2d4c72460c51ee9b91b14622d1954c258771b627c858cf05a5dcca8a316a414ae9274a445d3d28a1464a462a1a0d71e6628bf1ce4f4ab9031a63dc5d8830d21ec458af1cc1f44289495e2d48695514631a6788293e2aa1285a98e12b46c3e90505a6281697e19e414ad10540c2ca42a7a4c84a49b0af18e4f90d0cf28c5685691618e22c731d431431c9f195990f316546c3bc2dc9b13e26446d631194dc3dcc73148185ba1622e8683a8552326545b9451165f8b6833c752fa8696a042aca4c90d28a91816aea5542d53505e53524c4c8c72b581))
(k 7 20 0x9b18e628d717e0b43a89f11b2320b4af0b5132ca8628af2ec2d44ad0d28c4ac7790d14640c85913594ba8c3aaa2b45542b94d2544685a886a669a85b8628e60e65a885a6a45c254638b6298a18951474d4254d729a26a8588ca6e0bab699d12b09344d55024d352550d12927c8b)))))
(br 132
(k 4 12 0x1534acaf10648c938cf13e4ec558b51ce32a4a93d)
(k 8 32 0x59d3504a134ba9552c65342e8b518a2528298d10b16a0944927a1de4f48d13d181113124951ce59442c851652d42685b8af22624e998ef4142ae2491b4a41554f4828928b87b8ad15109a1b45687d414948cf27a1553bc45d3d2860fa618269064285696a18831d172aa1cc4dd1b25e634ba9130b790a9e9453925445a98abc93f4bcf7314b383ba6e2349e9332461cea79430c549c8b9130ab55c1e84b0639263dca390511639cd70b734c18aa79861ee7786b8ab1fc50c3155727c39c8d8d32fc10a62a761de3144189f18e5f45f94628e11436cd733c4cd0310512a0fa20a6b91b3dc3393d09f33caf082a525684a8145604db236948bf246094898d32865d4f72062b451485125191450114d4148c30ba1a43b98d13e2149481163dc3992b0ae5b90a124639b10c4518b52760b2a6e0f4419232ba5159905a1a44f8b508a654009c13624ac9d8950526285cdb14650d))))))))))))))
(br 168
(br 40
(br 140
(br 92
(k 6 19 0x3dca79232660949d8e709a174579951320f4948174e707a1ce8190705d33c33cb31462566983e9ae1a646c818a308aa38bb0ca6284c8c51b4534710932342a8ad)
(br 76
(k 8 30 0xaf0ee31ca394f2862fc2365793648cae9ee1b6838ef14544c214449a64f49d903035cef2dc5f47791b2265e40a95d2bc514bf0ee0f48198d1711749e92630c266b18c317e604b693b47c1af126428a69ce47c958c313344c9d98128ac28bf2da6e40a9296d4d6827cf703dd815140854d2da36cc68c328627d2b0951fc168108e610ab885918e35c1ee47c9e90a164358bf61423ec283d2259505792630a8f8bf2ba23e6188f98e51824db92fa1fc4690d5d414640ce71de44c6d84998e2526b81ccb73dc20cc34141ce5152b09e41c4ac9f04f31c47c932264ec8184189323e17358c9d9034ac619072ac24c8f9031ee6b85586bb0a30cd698d2ea4149eaae1863d86b8f734c09e6392925e53c5b8f728e1ec69863aae39c3c97e628654450bf1741f49f0da2345784f92a6789106b8269ee40d0511247c1cd7515633c6382d2ba4f4ad)
(br 100
(k 7 16 0x15e1d44292320619426cbb23e15d47ca35145d877ace2dc7383e859214a1844a3e3dc2bc3a9ae9985d8a78b71de39c678bf4dc3993e0f71943a818a0a0741fc732065982267b83799e214930cf26c24d1f05727c53d6d27a574ad1330ab9ee4ecd7050d331d4cf1762bc8f8452ac2445d986112614c7)
(br 60
(k 6 13 0x678e709b2b42bc9595e1065b936574568e603b2ccc307d15a4f8268569224a42a89310a314570b74342bc3148d8ae184868b325407b89a56a0a2442d1450db314c7)
(k 8 27 0x15c575f47397519e21c329851ae12a5d86117d26c0caba8ea174214116498cf10e2ba0a0be92a2b8bb29a4149f08b1ae21c4f97e0b41648d12910aae84cc45a0a5343298528a3990d07303aa66214ab29e09793e1dc6594f0cb36cf727640c8d88717e11b22ccf20a266ae9662240dc308cb1364345983d916116559761762fc5991f19e15633c73b2a5743289994f5d4ad08d8a341439c9b0ba146a28cb06525446c750ce2465f86d9661663f89f14512a48c5995627651c658bf1661ce4985d28a8698648845041d5d28a30c449221124d9850ae20a3090d1560724a85343091b0de51c8384d0ae22491214514af16e28a2c9291f426e6585b2561d49d91b2062bc698f713339c51ccf10e2ae5f8578399ce46c8692616e6d89992a62853c6d8cb0ee54c2992923647c308d727648c4198a2ec5688b31c20a4595d30a15c4d94511a4342980d18e21471)))))
(br 148
(br 134
(k 8 24 0x165083a6636c52cf31ce0ea5a9121124583a97e0cabe86d191075224790b52cc31c7d17210a308b095611409abe88f842822c5953ccc9c12dc16e209565b46b84f97e0f56509589a1dc8390b2e239c9d9992da5a8b92642ec5c933224498250891d43087d1461464caca0bb16b2dc3687510262ada11f314bf06a112328b6ab62cc2a88b1742d4c88892544eca78a396329e5f4b53a216a53c793621344cc3107966409192a4496153ce08a31562dec88cb17d4cc6b9770c2e683c8895ac1e5b50536f45c965055aca4ca6a02ca1233c558f721618ab194f214d91531261644087d2da2e4208610db12647c4f8f72245f45b8bf1724c895b3a0b2b883d1ae172082429563224a84c923114104d90ba5858d)
(br 176
(k 8 26 0x1734acaf842c8b4ad4f2be5dc7988d8424e4a39630c2be92304f93f2f65cc518ab4cca69674dc1aea797b31e59ca694b2e65ac9f94361c42c7d11a30c2bcb50b2840b1659ca193b19653c4189b10a184448d73dc4a8ef29a46c46a1257415f4246b84511b5f49b8ab1721f45a9234ac7998a14f17e5bcb393b0f28586da6e574af92315e2d477a6a15f46c919ce28626e56a0a176021314b7109594a78450de1846782dc9d98a534a193e2fc254ab11618a5c8c30c51e42542552b0fa26c6794708b1e45589f07d2e41f58d0db15627cc898d2ba33d3911b16548c55ace5a891a6a29e58c3c93b42c1d48d08d41507)
(br 200
(k 8 24 0x236b28b90fe4e4a692330e35c3cc424b794d27e24646d432e659c4254b1b27b95f13335c212b29de2169da5623642d5b0b58b542d350afa36738999093148282fa8d8c52767996724657cc3829e5b9e6234578c3a76828c70b513e7b8d7a960829e6a7a6a4e417e2cd0518a2acd709fa1652ca988518a1d4b293b30e48c82b2a0c3414ef0d99867385187ba5632c858bb11a35c4a83bd2b5f4629394251f1630958a347c1fd63594af8b2a664ec4ad35085ad62ca998e71b66b8a79653145f455822a7e50c6d93b11a2550911f58d7d36e5bca98b1ab659c16a0d42aa56b694f2fe2fa50cb3a660f43a8be9ae23e9a8d92ca4ed950b715e2e4b1875176234be93529e31499a4609916ad88bf6344d53909b1ce2bc638d3196132458bf19e314618d91462ec9c88d41507)
(br 154
(k 0 0 0x0)
(br 90
(k 8 28 0x46db54ac9b93b19e23633c9c937276b28791021029b9673466f49d8c72e226cb59721d44a879112634e881eb321436d41d48929ac08b291f1962dd9513729e31c4f91f48d0b0f31725784dc892366d88f826eb9a1630cca826ec592691aca056658af1b64e497b8223e4dcc516513e2545689b2b653c578db18a4ac46c3139c1732645d8ad10e30240972184cc87519526e1d48905912b655c10db13e1dc9b03f8b265465afa28eb3823e4093e2dc4c8ab27e2469588f9ee1dc276449b62bc698c361c4a82c8f28384491b11f29e2ca91845a361125f87941c48c9d91b39c798be98b25e66c91a161725984a987156534978f3216b3b7203112f6e4a193928e8f8d318a36c2365f93721232a69a562369193b18139ccc82645904251c9c8ad25e56c558870ea6644d8950c2224da83a8339325789d8a38b948c578ab18646ce741c29)
(br 74
(k 6 16 0x17d2367049d8e723e6342248da3e2642464ca0e4ac9783aa9eca9371075156d04ca8aec81e5b911f2254d08da0e55cb38991ce5c4c69372469989b94d42422c9d87718639c598ca2da4e4ab)
(k 8 37 0x53cbe8448b227e29e32cbf98b15620d8f1ae2b4a98568ab46c53d1f10718f24684a861123a93908391b21d3b17d3cd650b8a464acbeb2a30ee08cf8618959128d82d2d620e2298717b246caa8a11b53cb31092fe4e46b8932ba2cc5598d0ea2b46d8f327647d3702149927e4dc3aaca4ec2b44ca3e60447d0942c5f48286515a1452864c8b905693e24c4ca9e1729187713628c638fa19c6b87f17633cbe86f10259c9b91f14f2b4738590cf414455945146116b3641a8790ad1724aca694f22453c75042c992b43e94d17253d950991126e45c4654242a848c7d10917346c990de20e147425b91090aa0f5811071bca69d12244bdc105da0e6b88d90936c4243aa6e3828283ebb239cc51b93025fc8d8b71364dc4c8b915aae84ec6d89315a58dc11661543287510b0b24094f29a4e4a39450c2364c35b427c8d)))))))
(br 141
(br 132
(k 0 0 0x0)
(br 174
(k 7 27 0x1ee0912648289113cb3ac62c6b99cd47c2fd0b04f166b08559b61051968fa062aa8398313726647c102559ee244838559961222ed030bb51d1306397e39c858831b63dc5d9330bf2b4b39b530663c65c81a26979650639072b6265551e621c5b96713b2443d8e719266d910dda3e63cb2818ae66049d9de9a8850ca28e56cc69712164bcd318a50ca796d)
(br 97
(k 4 9 0x13b0b24c8af1661e46492b10524545)
(br 182
(k 5 14 0x18f434ce89dad6b29712fa4bca68beaf22bc48cab25625545)
(br 166
(k 6 19 0x998b0818a560b22b699895ad66d58b2ce3025857315f16b51d07296c096e8f8cb28e34c818e71de56c83af22e69d8b1a16091614d9099a564c86c92b4dd350ab1e656c95895644a18c5)
(br 170
(k 8 30 0x2bc2451f206365350c722c3d8cb048a3e7b88f97655d132e25948584c8ef4bc15e9a8cea8e5948593f1e63bc9791f1ce55c9ba6621a9194310713533c5a867a3e2166592f15731c434ef16621c9b9712869d84cd351bb2d4afa563dc7314659c128c711216a7388f97e164164b088910e2bc5f8252f20ec950f72345e4999e60ab47cd911f19e9b8e8aee08312a33c3e91337660c599564584a8f74341ce998cb2e622cc49993065dd5b0979ce13db30ab19e1574bcef2641325585aa6e5ac9d90d1166d867a160fa4dd030e89b54154515f41c51523286b189b92325e15eab8b91764accc99d372a78c5)
(br 206
(k 2 1 0x62891)
(br 190
(k 7 26 0x568910913dc58c9147c47d8b1362f2d598f2ae594b50bb16ec896111f2c65982cd1f21634c6d8b718e33c3894731e3650d0420bf2444597311360c6387b1a655d6b11f32c5e50711f1ee95841d7951447cc89922c2c0a6a0bb15632c47cf321636d63336256d39813225846789b32e23ebb93f0f70f72dc9595744ca384d46b41c9ba6653c62943)
(br 198
(k 0 0 0x0)
(br 157
(k 5 15 0x9fabe23e7389b073a66b9a6a52c8288699628aa38bf9732c6838c526e5c4a194f)
(br 167
(k 4 10 0x434dc9722456511a5e4b899530a2549592f)
(br 145
(k 4 4 0x20e4dcc2943073a1a4dd35)
(br 194
(k 7 25 0x4d0f31346dac626c578489560622ac8995a5a82c84a15a2a858d1f5fc828b1b022541deb19731e664447d051ce9987392f15f1cf39c81a3e36c8594b1e64187b99215f226999b21132ad6513704557d4514541c58c47d332965147b9374ad3508698f30232c8396112a2d5632ae4acb295f51cb8943)
(k 8 29 0xad9634d5331451954d48f8bbae621448932434c890758c66cbb29623e4dc7996a63c2e69a99255d7909a9e69f9431914ac2d486b7a1b527e3dcde9914d4a599516a47c859635acb88c505694b6d4a192b37a2d462a8e19916ab996326eb281b64c8b515e32c699031ce1ee99a6a52ca38ef27e56c3ccb19051de4dc869531762f2a38d696a2b49fa2626a839892e226ab292b57c28a3dc515795ccca90510d39ca190b2ee47ca39b510328a3bc658532b65dc328bf15a1665a9072566d55f2e2ba859c9b8cc96a5dcd594520a34c4d98f2069a8b19ce55cad94b4bc13341c498b32ae6547ba6a51c44c779071ce4344288711a4fd5f14542c9b8c528652d61))))))))))))))
(br 143
(br 154
(br 28
(k 6 19 0xf31547d1566594f17209a5992219c3c8710532b412873a0a29e4383e99e2162246582bc9310b27c559e619e8392b1ce16617255a1a5a85586704a154ae96518e64828c578aa2442c8752340625c8c22666c895)
(k 8 22 0x19e2e440d5310e51c40cc721a5649d8b50933bc31d0b20e15691881a9e2267b8e71070c727c5599619615a648f71b2598458f328e2b45a8679324349194f196206638bc9de16a54ce70f33dc55507081932324d714f1ee1ac4087997631c4a88599e0de818c59de35c2accb0d71f43cc3cc659ee42c818d722c64a2611615a224993659905d9462d427cb327a2b46442b5790ce21c7385696a2468395604d434590a322439c778f31ae1fc5989f0e719c5197215615a5ca060bf2ac7790319e1645692a0f32d4c28c913e2ec568951724084f42accb19e39c77aba3dc448950da9b81767986127a5c89553c146a9a0a19e4c9222e665c5f8ef08710d5acf315e15e6b84ca061634347b8b51322bc5b8cb4cc156c29372b431d051532b28382c6b5a0642d3d0798cf42c27c45a0632a9e85db0a1728388198e2bc7b905196a7aae0f30874ed0d09958c568b3146654579531de42c645031634f52b))
(br 130
(k 0 0 0x0)
(br 156
(k 7 22 0x19935c991963bc448639920ea568e72da089264568e736ab288486a3327982d1c111239c5d8f32d457c5594729a53ca593b2da36a3a93341c2d4429221325f433cc8aae1f43c85b91a4f4848593a20441696d16a2282d442a6e664838aa2664252b1090991135f45987519630c5a8bb2ac9513b2b2146254af96a2ac51c990e21142763a9896d50d064aca2242d537089434224d910d4249e88d0b725465)
(k 8 35 0x2d18622c558398ca1724084495a5e44682ad7913e65491841244cc85e4752122e456b122642464ec498792646348115e2cc3a8bb1141c5b5033956268409b232222457d57214212314468c79634cd4d15a13222c4992326e27c189791121540e88d1220f59505a134bab0a29a64854c61862a66c286f2f25aca79092de1023a81509a0b45cab22be2ac778f7644388afa2642ce88110f218440c8990b15a1649915339c2454b6541048b091186c28a6b322242657909995662844d334dc5e43888b0424dc650b72d6468408408e713e22445a464dc7502052b26e2f2b6b720f72056b0b2054c89892ae194c2959424a792a0d74dc4dd0b2d65bc839091234ed554f42e9ad2fa31c5a965))))
(br 145
(br 154
(k 7 22 0x44cf722cc29031ce42c83836c5f95729e3cc6590322c5c8bb25639c3dcef0bb1563dd0707318e2ac5d96aaa8b290b071364c394f2065145c90518e4c8ab94f4cc20c2ed0716e54c558931a64dcaf8ef13228c9f8489b24cd0d08b08b4dc272899ee18e5a93321a32cb3594b59392b657cc793f1e65cc8295729e2c6658ef1724cc42d0d10d4ac55d2f0af21683885a063e899899a1a3dc838b93221f432c9ba164f567)
(k 8 31 0x12a7388d0bb36d452ae2e45589915a20e36ca31662c665862a96196898caa6e13297886a7e20e828638c342c4346192f17e69839cb392f1662542b93f4f44c8c71a6578738d324c594828c91263e87395529e16e5597d2c22e4af93f1074dc5989128e55c868d34cc2fc5b96b0ce52c1b68691328c578ad0a318683849aba1b24588393215a738c73bc4cc4cd4f25e55c658af133364ae9e61072d64594317261cb98b6961192a28c516605e66c5c8ab25624d8f2ce4cc2ac6c99517259d0b133604b287d2ae39cf72121373bc798c29ee1b2469610a3276584658d34ccb68559760a990a3bc739b2664ab8bb2da638a9ad61ee8482aaae9b216e2bcf727644cb59091865845da0a05da26aaa7a1ee4aa7217627a20e5d9864cc1ccaf0812acab8b325e1072ce9e92f2c239d4f08b2e42ac5f88713d364568af2642e50b0fa51c63a0622641cb5))
(br 98
(k 6 22 0x6d8979320d926445196534b986f29653c1269d8caa5e1bc6d9092be9989e9866b42e9652fa51d130c2a8e0a326565434578611654cc5cd714ac4f55f13354c8189525e042a5e4ac15554265892fa535452b24143e8b5)
(br 137
(br 99
(k 4 12 0x2ed0333a35c6d93b2ae2b45c94d2122da858b5)
(br 149
(k 7 24 0xafa662e699955296a396f2a630cef13d2aa838b529e1b29c89ca7e2a62d4bf1351f4ce86bace2cc35d0d0a3a669b82be9ea661f4bf8b528e5949d8d92ce5bc9a89a93b41c6194f13d4fd0b13d4bc11a2bc5c8d94f4aa96b30a174d69712fa5946490d16a4cca3a1208521a5156b2aa29e2bd350b7aaa6c85cc8b4ec2fa4353551ca58798994dc5f4b28c91475550913b29e4fcab9730ca2e4848592d4f7)
(br 132
(k 5 15 0x2ee51cb89752fa4bc57a661614cc469811765bcbaa9a0994cc578b52f26449c956414a98a69725946c8c9)
(k 8 27 0x6d89e99e0bf16e4c8c915a2cca79b26744149b8b30de818489762761fc15683ac226a5853f16159c234af0409ee3245698357c2cd4f0933bc2dc3ea5e26aafb061ecc38852c6554b890b1353644fcafa761ee6985d0f7534b2a8a29641ca68db4e457ca78ef103204cd93f2162c2499771034bc1cc39145244699435f4176b08ad51c27aa693b2ce53c778892ca5f4979612be51c650af0e62ccbb8ab1a653c6795533a4f5371552d65941c57d1554dca19471de585570911562dc7b9370894e44ec9b9652cc254792ae3646184d4cf2650d10b0af36cb293b20655ca68991964bc698ef1862b4c29910934e5054cc2aa9a89d851d832062ec5187793b1ec35c9125e1922ed074d451d0d097a768589a9a655d3305525e41c3f8892d65745f8f32ae5954d13d3dc4bc6510d0ca9b9720770f724c9c89a93b3bcb389aa0e4bd331652dcab8bf2be0f32e4af0af32c26a999572e6a685daa64dcb5))))
(k 8 32 0x2e56516516e264d3306434f71ae234f30932e4434db53c5ad7314652c216a797628a434d94d426eb290a28a7397119d54c10d30aaa885afa6545c81c4f72aca98aa9b252c5f9734d4b88e758c1eea7a7657c58d4d0a7acab689a94f0f74ed391392d64cd3f0ab2d697835d3313b4d4738db192534568b5272838b68b995f4cd3d05f54f1a65bcb394726e1f4a69ae5cc5d95f26632c4196d27e8185590d27254ca78e730c42caf84dd0b1564a8bb30a6b4b897d28e2d4b28d9424578ef))))))))
(br 48
(br 140
(br 130
(k 8 23 0x9323e44c3e88f97e122678650b732c3dcc70a2937206a395b26650ca72761ae29ca293b26632c479790fe2341228fb1a1f46795612247c752e22762244294a4ed33091a8a5385711e2ac2ac390a2b1e0c875047a76a68450a294e43816452a66bc8c72ec0ea5d8a52e22dcb08c730c33c524db0db3bc8384da9e12689853a062266b855a760f71764bca731c20c538ab16e40c338bf28661855933186214638b71f4c90f71a63bc7385b9b62d6574b197d13236aa394a31a468c6a661ce3a8c32e21f529028c558c36e4911120c42fc992861ce978679361f44686198e18e4285f86799235c699ee23e9d8cb1c458c4dc4c9ae4bc55881a2634c538c28a74ec2652316b2ec618558a74cc58c752e21b43e98a0538ce26cd19a130a19447d872d662d4711e20644c114c535c35c8b08350c2347d0b724c2dd3308f1d431a6d8d320644ca29630ca1cc6587d2e21641689a30c79)
(br 186
(br 149
(k 6 21 0x5d9532cd4d21a498db153674a59812e250cf712f52424d23062a36a78a9b2a40c6185d8a318632cbe88d94e434818d747c4fd5f1452a65ac3a97f1b95347791f1ae57c979ce0bb39c539132069d933)
(br 158
(k 6 17 0x4edb912f27647cab13b57ca794e264a492f2f23144ec899aeb789da6618b2de978ca94a57d7f3421eea288991f1762e2999770dc932db94554c2654d171634268b9)
(k 8 28 0x4bc9d9332c22cc3259b186254751564fc6b8c721a5f41a91f12f03b28632ca68b30ce24d3b1ae4fc4bcf70169760e44685d32a4fc86a3e0cd8763a8e709335ca199530a9997d244a288916e2462666495f29253cbf8b6a5e3162cca1a7627663839d2f17f4ec89089a5e2669d9ae17e4c86b86ba768f94a1e45c81ae2de28c658ab1cecd8ea2768692204ecbb266488d320619e898489ee3a89d9ae31d713420c933c6b8e70f619c558cb11e31c8d1530e4be8b711211b13344d9d2ee604dc97f2a614331c3bcb34ec53c9d9ae25eaf84ecbb29e8f94a1ee5fc54d332f253ca6a8a2e43c8ca13312f1ee2263b8bf1ce35cc911e528831722545504886591e3a83aa3e11e9193f03a2768683d32a174a48792c25f46b8489321342a8c71122e58d09104ed33244178871962fc5b8c71ee5357114f224898a793b17111248a5e276534ca8c72c2c689513b2644cc4c9062769f8792d44bc2651f2464ccc5)))
(br 162
(br 100
(k 7 22 0x246a38f71de2cc9b9672be39c66ccf17d1943dca517650d332da2662ad2b07ba6616ea39572da37826d471472ed4f133176bc89d9471f411e5d8c730c5f461a9a13f2668d8cf1de4ac3b867ace35c9e8919ee52439d5f1721f4a7)
(k 8 25 0x10e4ed0318f29e314bf8a390e58cca9790f72be2dc51cc52766553719c9e8658a74cc1262fcf711b534a9829ce730c9d861a4618a898a30a735c1cea392340c58ca9a6613b294ef4ac36c4d88f14650c3e8931292fca3932132738b720e4344786197e5e44386d1121943e94e33c39c9d8cb10a468ef1ae41840c61a5616c998cf2ac33c4dc9597e3884acf720633c7787b9ae59853ca3833abe4ec8987f2945f8999b623c4d8ef1465e4428cf29a5d8ca8b78b59de4fc4f56d10e53c4795f2942ed791230f72ec5995f5f42363bcaf88f2ed4716308530c5d0a72643dc5397e17e28c378919562cc1565398614e9d92a1662ec4c8bf534194cf24428e2ec851ae684ca82506a3bc458bf18e2cc4487d2522dc6788988a314b9))
(br 98
(br 92
(k 5 12 0x26c4297119e89895a0648c3b883a363dc40c5597139c1e9321b43e8bb)
(br 93
(k 3 4 0xde7390e4ec9e949)
(br 158
(k 3 3 0x16e614448a5)
(br 51
(k 6 16 0x58d3732a4ec6988323e33c5acf708741c6d55d17d4fc41d5715744c2ad710294aba36b193b19e34c5190722697855c9da5e47cd7)
(k 8 26 0x2ba50c0734bc63ac6b88aeb020eaa784ad632763dd230a7a864ed1b081ac65f8b1842afa4349927e31c258b739c678d309fb6a8198116a53d8d0ae932bb85354341c5756f0fa1460ba5b93b224028c28c72ba5f4ca8ab05f98e0a190a1ac8321a13244947196294f71572562fc8b14634c1e50758c256b194f17e106bea06302bb84214f51c20e9da1a29eb78b51666043e853afa654558b717e28e1ce8d8c796e2fc5988b1461ce618b7996246638a49a64ec39c4acf71a655d4d07941c1e50358c265770bc264618cf17e294ca95d09790a2fd6327632d1309794746c658a388b434c097717e194898892a610e1bc8195d13230c6148b2262fca50a731c07644c65903112da9851064a8b517d2cc44ca32761322264193f0994dcca88998517e95a9a1f4590a30f440cb19572262dc1d4cb13739c4bd070529968f858d7d4ac4cd4f2761f4d7)))))
(br 58
(k 8 27 0x9e97633a7b883136079574a725e4ec2ac8387b10e0a4a38830ee2fc4785910730c2866593b11e3728f8290b25a4bc9a126e1a6cd91354caf93b1532fc2456f09124c4fd1b1374ac324a716d10a978958f2ca81689bb2a50d81295b5058cb51e5610916341de3dc414346747798d20e23c73a520572148f8c33725e54d16d11f2d439886a6639c9e8a725235c478592643e88d05b4618bb47cc5859286da88f2e25849502365a8994ec4ed2f1ee40cc093311f4dcae8711ceda88d1ae324cf)
(br 194
(k 8 30 0x4cc8694e2cc558550ca2ec4693725e4f4d691f19235c19c6749b94e28e8f8819ae5287385aa66448998b511a295954ecbe85391f5e457c7f0851574bcf70912924a852852912c0847c9eb2aae88fa561710be8934ccc39a118625ea38b52e25cc4bd436741335f59d296324caa46528b891f3bc296c0a765346543e85d0c460d030aa134a4816a7a06b92f295951ce2fcb78d320624c0e83109a0943e84c88a50c5c94927a194a394d5744a8528ab0264c751c9982565b932324ab11630ca1afa23e2a655a1a23e9d81097d5842664ec3b25e4dcef09babe5fc7792f2765c855cb92fa30c649612baa6857d3326e5e4618d094a9e85388d15f4cc8688b1862545a8ca42ac60ae9269b8aea464bc5fc658ef27a9993b18689817448ca561cd0953187534c18ab05991f30c448b929a35d3b2ba4f4caada28e1745b5710aa194468c91ae5f4cf)
(br 134
(k 4 9 0x1fcd695f19e47c949a116d2ec4198d)
(br 50
(k 4 9 0xa38cb37252894a56042448cf17219ea6883)
(br 74
(k 7 22 0x47cbcafa214e72ee34c12253494b72154c09ee176245071de2c68184896a2664ad130391329d853d2b2264ec712c21e4534bc87d2ee44cb88ae2e29e84ac224b99573dc949716e4388cf0a52ecb08390f2b685d91e076a3949)
(br 42
(k 5 17 0xb495a3e648b50f223e9d92f0794a467883654c694d27a55c5c87d)
(br 66
(k 7 29 0x1657d0ae06a488c7106324699072065dc47cd72266349d8ef2ba4f4488b5116164338c32943c88317653caf9232762245392b1320832649192b2760e46482a51c9482949111e19c244d70bb57c388f718e2243c9232520f2a3883192ae98d0f723ea68208ba235b50beb2a57c9498d29a2ad6114d36a5c87d)
(k 8 34 0x8f21c3525e372449a11370a7a864dc872964fc99857d4f31c8d9531de5859d18c29e91a7a246bb8b19ae19689848c915b59504cc9129650c9eac6122b69132ac1deb6a760891de5dc0a8932da4ec95b2a0d52929402832c6b894976324818e702a5287a055a3e1ce7b97111f40c9e88d27633d951261c40288328e4c81d047c591ee24c948b88e21ae47d3b2941ae5744688f2641510633c5d93d114c694d11f08a5c841ca514f17d2e25ac7b9072ceae9611062240d4c92be0742288f8ce5bc47d4325614a5c52965489895ada2e49d98d07ac080f747d6d30223c65b2a1885384bd6d33cc09292661fc8381e56d2267b850cdb32c528ba5240ba2cc4ad1f5b4250da1322687d))))))))))))
(br 148
(br 92
(k 8 24 0x8399d246229491121f56d0858f71de41c8f87f0b74ac33cbb21225641cab2144ac3d0ef5842656d17114e3ea562e299840a3e0b20a96110607a4590908a1266782d11226c65084879a16328891326baca18f5944ed0d065524215090854dcc69610852241685d29a738102ce94d2fa2dc799630722648507a35d9508692b102514b68d71234349997d2d62dc851ee1f4a291f2da79aca534b0995086ae28382d112da8ce86a15434c19e8394f1365d88db2a102868c70b21565987b8591669185f4c69332c2da99526e7984ad6d10e2ec408a719e31c42a165a834c991ce29d35)
(br 68
(br 70
(k 5 18 0x5141bd452662c93b26e1f48495d13624c4c8e704ace94d26a6d446d61)
(br 130
(k 5 14 0x2956d23e5b9c136a10a6585fac2424524832661f435ca728623e29c378bf126424bb08fa462ecef)
(k 8 28 0x2fcb383596a95835a6e17ea187d11e16a2945b8f747c25626e57c4794b2dca52921fc7399632a4a85cd2b6d4514d68d34d416a2fd2b11e17e4aac227e3dccd87d11e3bcc696327647c7391b48c2d44d51b28aa385f48110a674c696d08f8b224ca52ba5942ea1a33c3d47c798e703a17c9796a6d45358d03d0b4ae94f1de2fc3788b10a5145387b841d9547c278db12643424cbf2ba1fc164d328e1bc52d2f26607332d8d1e63bca50b696a1088f0a51024d9761352c26d47996a16a838838e70955b499099674254ef13616a2650d0ca9ee41c2a8cb2d64cc458a30fe214778e728a2fd430810b45385d20c10b29c3793311624c4794a2cac689b04221a519ae0ba20e5a90b00a084518da965264a293507ba1aa38d731c0a66d56118e35cec9a109a744d69b939a7044286551f19541c9d94326e574868c7674a382129a5b509)))
(br 64
(k 8 29 0x5d92b10758c95624f73626f49996b1b63bc839cd2d216553d7d3426344295d434a68b0b6a256859090594bb41c8592f1de3cd6d09188f41c978c71de39c67937212212498f313220e8fb2a135132868a6a0e4249798d2daa38d0873b726c4c49951de6d5450b741458c3d93f25e4dc4c88b0ea21c42cf321a2cc2147f0598559965f56128a2dcf71431ee4d88691e196638a29490fea394a1072c20f4a51ce42c03d594a50ab22c618ef1ce212b6a56176418b69263b2da87d0a50954ac9999b0faa28a49322feae8514a52927985db1a51d9d0cb23e4cc7b8839760f732c8b09924c1cc7d095424d710729247c3e94d2ba2369a90512626c559b52c24248d)
(k 8 28 0x21a5a879926529452fc9d91f25e126a48599b6166779070f722c29ce70f733c2945396e29229c7d084b2a4d49507b23c4ac5a82ba7611b5256311e434829452146388293521a4bca299d51c2945391a19d17d5251b16a1d429d0714548c84905216b880875251b26a4eca787d0fe958a4966414848cf2162d46388f21a14ea38b219631c7050d2922fc5b8cf1de39c8385ba0a6d4479090fa2924694535c5942e89a9651ce3bc9799d46c85909095654a28410e7164829062da17e2c80765f9468681d09a33aa28399360ea558186164f32fc4d8d320e31e778871b65288f0850571647391b02ca16798111261344796e10d212e09ae32a2762c92a08317e2c94f03a29d050a31861ae5394516e65442ca510a638a2a8e14e9a841d6516e4ac82857d6303597e798ef12a2ca838b6a5652d1f12b514414d71074dd491070f74ac4ed0b0e73cc4d88f1494344edcd12b1e6da895a8e23eca96a4c8bb))))
(br 134
(br 164
(k 7 27 0xb5b5a51cb09894d4d19a139a5d4b899d31a5f4428c52ba53cb28ba9452e6998cb2862668496d2a61ce3dc3dc5999e29ca3829aaa1664a89ba6a26a2ccab14731ca28a38f718133c5d8cb41d3b019d072eaaa8f71ae1cecd8b3abe2cc59caa9e6236a796d2a61e6be83cd351de194932d21e62cd3707b9551ad3cc83ac65f89d99620e35c598c30e75547797d17ea58a38555074ed4347c4ecaa89bb1257ca18d32fa4cd3f)
(br 60
(k 6 18 0x7513223c6787d1021349d83a96a1dc0c51f1960a44d45912a2142c24aca991330a5297110617e2c98a0ea5987b88f10639c3e88913231c71)
(br 154
(br 90
(k 7 20 0xc31631e62769184caaa25447c95a266248916304d22441081132e682ec3d8c72244a8ab12360c6992b5cc2663ddc12444ec91907256b083dd2b11e48c7989111f28c53d0726e73847db10cf1de41c598a74cc738189866244889546d833623ccba8d30f629c5d94731e734a78e70776b40624489129422989072bc8aa8cf1a631c24ce7276114448912e436c698f30b94ecab8bb25639c4d8a716125415)
(k 8 24 0xa79812f253c6d8591362248b08f9de39cc324439c5e4448cf47ca70351f439c12239d6b146458871ae53c53a560ea1c86183bc751ae3897d06a29c5cd7911233d330c70942a8450e729e55c338d31ae44cc193b19e24c9592a15612a23ca50f622c254b308b4ac4d8911332248109305403b90242d5529e26cbc8890b621c368e72d629d8108a2441c9720fa36c3685907a0840a8250de2242a8c3156156584448c32044d03aad606714a388a330c70557075764a78a70538a530c591125e44a8b92645e4528892c21b61283906a1742284d0da39c5582ae3a93238881024c559575553300a6b47382529e5e43886d08a29c4c97216b204538391f431))
(k 7 20 0x5cc5c41f55f4cc1f54f2de2fc4ec932f20fac394311b4fcb485c89fae69595705f8a72769593f29e5e4e715f0b9685550a7a3629e958c52fe58cda8e4a8e9b8a785ccaaad69db1242986738991464dca38a7a3644c858b31561b6af8bf1261766587391b5ac9f8f30c53bc196538f34cd23))))
(br 132
(k 8 28 0x3dc4c8ef54c5388f2362fc638d31b616641c1dc52cef46d2f032a365c846cbb33c4ecb29ce10754c599ae5c4176be8a9aca59ca78ef0fa2fa979732c661d3311f0e74ed4718530e60cb89472e64ac6b57550c28e43a7e2362e235c698f7256a3aaa17d06546c638a72ae6ed1f29e2fc7b8c32c226c5593f19e34c6d8d70f23150508da8e9b8448bb2f25342249b85585d91229c9b94a2ea3c8ca90a15662824cf713230c5f8d71ce29c204ab1cc205b511e8f83a8a51b6654af94d1ce638a69532be50c9792b4ccb08114c52e4aaa7a38214a4dc31d532242097915623e114b904094a2556142c2d618e8f87ba6620c378db1ceca85db6a1d425639d950ea5e49993758c23e9daaa25620cda98f12639c9ba5e534268e214a14a9d9832be3bc97897aea624a684bc851465cc8f87b92f0bf47cb994a1aeaaa261727385d89a64923)
(br 182
(k 8 21 0x1d11c44488129a4accd91614a4c8931e624423c9d92a062a78a70cb42c47c1548cabb2a13b654246b5b72216276dca3e5e45bd4f11323ea59690c711f44d4d1234bc584a70a512327632db941d752920e229e229490aa4bcb78892162444a94d614204b91131616e4838c911f19548dd112a534bc92b1729b88993d0cb41cbe8c50ee1136d52b30a604bc89193b25661ca6a6e6742fa48db933a9794913b2545ca8a27a204a48b315605fb065c44795318e44c0c52f4f44dd1b294648cf172818b5)
(br 154
(br 137
(br 188
(k 7 29 0xbf2164ccbb84d0fe22c3393d14a1566b92230c5d8ef2ce1768385a8621332444691b2245b8999031ae4dc85b0608913cc70448bb244a78b73dc116488ab1861342fc9909326c6384f44db72598e210324c2d51f1661f4518ab16e5c830cbf20e33c7b88909353c1568f91e2dc41c67946112268999366485f8db19e26424cb31862d45c8ee1031de498d71563d847cc90e4264d3)
(k 8 19 0xb5594b387d1ae234b587b15529a35c4cc5d8d74ec2ecc90ef1ee534b720644840c4ec99614186c29462dc5915308931c9ba3e19e3dc5d97d236698cf4cc618ef1ae41c705a129e4bcb59892ba998991a66c48390334653c6b88d12a30d850896e491103126a789b17e2643b8d325647c3241c9220cf15647c8106a5d81549320644aaa3023689d88a164b90379762ac618998d72944cc61a3e0d75f4b306194a734a296b2ba4144a97506a488dc9723885585b849a8eaa9031664dc9f8c71370b54ecf70f72769189da1610333c5d9a626624cd72ceb085588916e2e4da8c90911de4cc6b90b20e21647cb71a63dd5504d8c92e4489662681ae48a3e41c81845a6e5bcc289ba9e20e6184dd732c25b88f93b31c2aa3bc9b90717e31c1c91f0e22a8c92e53d))
(br 141
(k 8 26 0x5a96b39cb98ef21636c698c316655c639031365841562d4638ef176aa9033466c50728a1de5f9670c956c5548f94b2cea38a49e62fa959790cd9671eebc9494dc1cc409611362ac6387397233c7998f0ef16a19e4c8b918e1227988f8a72ccb085dd3726c4dcdb12f51c14e31c458b947cb08711925d9835e4b28ab82eca31562cc4acb71ee3cd1f2c29988f85d8b31b626cb0a663cca2a760f32be604c59ad1794bd1f179312a488fafe31c4d8db11f3bcb09455ac5cd0b14718e52c5d96b30626cb08db1ce55c95a061ce1024a8830fa2dc678b32163cc555332f231c6d89b2c261ac623e216558bc9ee60c6d87ba7623ce685cac21eee490708f98355447d7940c4dcb311f62c47d6711f31e2f2b9ab60c71228f99b30663d2f1de5955d)
(k 8 30 0x930be554d71562d453cf72fe1025ad2f14e10330aa7a8e1ac594bf2e630d2b27e5dc9d8c742cda8cf1ce2162169793f1551a62445b8c92ea4ed4f1e65dc6ba7a1ee828ef0aa8f74ec5296f16e2fc3f8479762e4a290b2fe51cb38d70ee8397929229e08111e2e46797631c2ed071de6bc7b93f4eca38244d72aa18e5393d25e2a65d8c31568188589da0e918a78a994940c554c31ee4dc77aae09953cf304ca9e2dc519334ac206594ab14e35c42c6188d19220c458bb31c42cb70c72cc2ecb50bb53c2ac5b8991ae5c8c2863b0e5dcab88120a59ca98b748c0e65fa6e18e4f4a31de1de9d89d9ce1e67b852a6621654d2b58d1f)))
(br 90
(k 0 0 0x0)
(br 62
(k 4 7 0x2dc468ab10211ab08ef0b759459549)
(br 164
(k 4 9 0x95b0e53cae92b4ec9989baca554a38b9)
(br 206
(k 0 0 0x0)
(br 178
(k 1 0 0xef)
(br 194
(k 8 24 0x7f64ca797f2de9d92f1ae24cab8ef3825e44489d89da9e31457d3344c41ccaa3e0c93422046991a216192685131022be5d85da465285d9ce0e2558b90771af47c4c899972514858a72f24dc685571ce14a6288a1884cca79ee3bc6b9c1031224bc8b92de4dc73ae624647cec8891866d43248d6243dc5b8db0f7324c78e7534256a294b24620c5d8999925547385523e2244889a9e822454d131062453d0a52141e54d10b4ac6185d089a7a4094732c1322e6528499866242685297614a4889189590a5c889a9a14e2ecdb4f4a38c940c8d981)
(br 95
(k 7 15 0x1470cf4bc9f8e71962ec42d2320e23e0a540c598528e71e63bc5b8c953d231ae13748c5b8a795d1728f85299655d1316b5344dd0313739d232ae246132b7a3e2e44bd7908f9b5264c3961256a9839d45172b88a9a9a2de5149ba9eb1a7a0e68f8a71469e8910622648588994505229c739612ac5557923633ca398629a48d81)
(br 162
(k 7 26 0x226047a8683a7651c628b329e3cc31ccb48c48c6b90742c53d571ce9f8ce839612ee5fcab95f13d4ec498f319259c598d719e51ca190b40c29ea1a36266c094d2fa1964f46054728659c83899a262aa4893b2d25346ba6e226226a7840d2341ca689ea665a4be96721655c44d1b4bc18e3dca391b44c5c89130263c6593f1ce1054bc658c51662e46b8912669baf22765bcbf873a5e4dcb98daad2081ade9193b07393297aea4cd2b)
(k 8 22 0x7531c5c8739762aa04f29d6f41c998b18539555bc958833144ec42a8626e4cc930e72dc798999de0ce7b8b9a169194d2f21552c6838639562dc978f71ce5dc778f30f335c126b1a1632aa68528aaa0e314b78934ed1f09a0449615746d57b2d24ac69d7117150cbc8bcabeaa96f2a62e45289994f15f55c55d1f14d31c8189b95d54c31c9f8ef23e91b2a18e4cc4fc699231b62dcab94d2664ca5e15626a262160ee998b7a0e4bcab8e72063424c89d94e132bc8bca3e0f32665294f1265bc6489914e554890771ae9584ca9a2e43368f97716f2c23cc6495533642d232ec998c32ee5c43f9692563bc47c8f0cb48caf8b08ce53c5bd0717240c19c8194d31c1d4a7a5e89b7213575)))))))))))))))
(br 56
(br 140
(br 123
(k 8 21 0x2ea48c5cc9b8baa66534a38dca8a578ae84c95ec28b99451344995315d5cc998b32bc32845b061ec48c9108f50c36d3f1a682828a9991a34c4a8bb29a2b4ca87514a42863ca795e11443a560db35c99a5e52a663a8598622ec3d93d28651c4394f19e134428d0a8a29e9b899a0a48d5704c95e5acce99512232a4294f12a3e8245331162544c8ae97e21c2fc99a36192a1897a561bca78b19768f85689b11e50c4897717e3245c86d916564a78bb2467382948688f2fe5c4a398528a234558b30f29988b256534cb)
(br 103
(k 7 23 0xab91a1571ae5788f2864bc59a0a114638ab1861f43c86493705f86211c3999511a5589729e1ae40cb31b91f4c292215e30c990990518628295a2e466c324ab17e2bc4c90726e4f461a8a08a4a823e3a8c36c4338ad2c25644487315631cb790d01a9d8448a61122aaea114565451726149797617222428c650aa2543a8bf25e2b547)
(br 93
(k 8 30 0x1e9122946192310e324518ab1b613d751235145985906f0f49103b1543686187521410a488a50e4a684506ba8a46848a560e656830c99aea186a2897b0657c2fc5713b1cc6384294f5645594d14c28c4d8c90b21541495717e2cc338ad15e2243102447515e2b41aaea268dc8c32541ce32c598931d4a284d0aa31c4b88508a2bc568649124582446511223421ab895f0854ec3248b4cc4384cca52ac30d4d07a28a228528aa2558514506b9ce48c8388b10734d3323e21ca797515a0b4b9)
(k 8 21 0x1fcd72762265798f1b632c4a8b318658cca90516b46cac873a5e48c69869857a6e28e618b32ae4142cd2f21a0c639c4c972778818499664ac86861a362ac414c70c332c1fd070499864a8a38ad099224648d70990d61263a956738ba9956745c86741fc86ac6618b30e72ac6e44498e32c40c499ae15aba844a0e52863849a6632c738b94ed1f03b91f24c9596126e19235c8f07543447d471725154f0ef0992bc0c315681a0a6549d85592f28e48c9593b19253ce71de8f85d0c92e41d53d0b95144d))))
(br 141
(br 132
(k 0 0 0x0)
(br 174
(k 6 22 0x4dcaa90b0cca3e819610f660cc7813c9f98b2e660d553669d8c18f36440fa678c31e623e5d93315511256cf728e8988984da0642c7ba5e15a2c6b998f2767782cd135953533a214328d318a50ca796d)
(br 149
(k 6 23 0x1ce23e24cc32063cc448af4cc4b90d13628c598cb1723cc8b1325bca390716744c5acf74d46296d26e4fc9794f)
(br 134
(k 7 21 0x31ac7af25f4a3848976172c88651361f48f9e634c858f72ae31c4198d5cc5bd0711328a34d3f13539ca184d46398d06a2cc62af29b96d0d3176a787793b5c44ed4b13309941c73a462b623eaf869a4652c264c730c2f231c658c31025845f49d92a41cc2a6a12259812a3a9074d4898d328c4486c84a2e42a96d10a53d55)
(k 8 31 0x25e15e9b873a660c31721ee999471cead92f34262cbe9772062e48288b1860724a922206b29750448f7196bcb3212f2fa594ba9671633dc915ac6cd9147c13c7b09995b2e65dc3dcc914623c9b96b33c2bcef1721de458459661266587797615a26cad8d92ce6182798e07b122bc8c7072132778c31962ecbf44c3bc2e5332064dcc793b1795ccb595b60c18633c3ccaf8ad4cc3387d17e5cd6355c2bc5acb38c31722ec3bd332ca89a8a9a86787b95e34d4f0aaa6636c818cb2ce2fccc8c71133bc7393f18a6bc329231a627ea7ac21861322d647c3e97512a9d88f9ee5941569d9033242968190b1ee32cc596717e4cd47147515350d91869197131a58c4153729e315070f305fa3e2e4a59330f35cc738ef17655cad9b52762e6b189d90358455cd920e4dd3510a5c4b2a9a0d94dd6d14f20ea199d)))))
(br 143
(br 154
(br 149
(k 4 6 0x1ae3dc618c8a063bc83933)
(br 171
(k 7 16 0x2b2818f721631c30d072de20ab58ac9ae2e41f4ca9672b642caa97d18b4cd910c36e49b8ac963434264528b915a5d42cd9118631c65a9e1730c45ad632aa53cbb9372ea9e830c8b1e6206558c297632cba8618bb332704658910ea2cc5c93d65453d0b103216b585c84c9562bd9117729e224658bb4344d)
(k 8 25 0x53c1764a98663acead855a16206bb90704c9567b84c9de15a40887018aba3cc4b88f1b22048d2764cc658e70ab0bf28c578d911e618778aa9862b4999392540e68988991a20c12ca310e072b193b10231c858cb1ce6b858cc32ec0c46c86192aac8618ad2cc2ac6388f18664830c40b3231c56a9e2784f4990fe24c6654f04522c128890931f41a97226618e858cb2763dc31d4f26e5285f851a0e21c3b81685707d2ac6793d08b2fc7510740c2fd052fa1864b8558b32942fc59a6e20e40c8989d9de1de41d0508b13328c351ce3dc8f06d0ab22c8687f1de39cb28411b26149e8890ee23c2989710e2c62ecc31cc30a0c4a553c0625282fc7528c990d894f0b2434bc88b364be86d0b30d43e9370824a86194f2b441c1c8b32e491)))
(br 130
(k 0 0 0x0)
(br 156
(k 8 26 0x3a9325342e99d05b53b2fa8995f2464ac79861a0e2766782659d09931448b6a156428ac9237045cd3315d4dd6512a13b6e50d065644469132aca38f71de39cbf8c31963245d8b30c92b44894f15e1e6564a3879aba30c478c71ce196848bf8c31962ed0704c9093425fc599372663b92f3dca513315a324448911344cc8d13b33c114d90a515453c950cf0d727633c458c32ac424e71373bc798c70c753c122224a519e86884a5642b0a24625e4a8f318a7442696b2be0b4dc875063b0a3ccb793737252a7a2f616b1d55d31e30c9995f08d424a790d027b724acce98505a2ac838ad24632446a762465bd651774dd55)
(k 8 35 0x6794d20e2fcbd8f72ec9195653c2ac8b0ab25c204590ce1bc2ac750752344792a1962ec818e705a3bc6798a1de578339661666383a9064dc3142297207530c67832ac648858cbf0ab54c6388f26e28c20cb926431c448b33243dc638950950e724c4286718e062a19021cecc842861a2640caeb4232410254c850de12a918990aa31d850c70ca24c64a162466c833242b2a42d59091913655371725685694f11319555cc52166d4f30e70618e64bcbc90b57c3225d8f724642c5f90315e558c90ab27663884855902378dc8c721c0c48f1334dc17e32d092962968383f9862764dc959ce18691883ada2444250b654186a99e611ea78578c30f710739cab11e156639325285ed5d1865dc5c94f10319e42c9107255c575a12564cc31d091235ac1229ba76aa82bc41c912561944098b2a62145d8ab94f2664245787f0de25c619a107221c4985510a3243295a5647508a2e44d4f43e965))))
(br 145
(br 154
(k 6 18 0x31cf71e659c264799de53c598db0c942c5c86ca06132478a79132ec53ce710b32c42d0d1071ee9988585d955266838ef30c5543dd131964dc9590d10b40c7d)
(k 8 28 0x638c32e64ac558d311e4dcb295727632c97a0e0c31729e8ad2564dc9f8b317e26462a9e14511e738cb2ba264af0e724c28d471071ce30c5c99b1927789d93f1762bcdb077a1a7986990742c3cc7d0d30ab41d050325131b62bc5ac6293242c59a7a09d9635753d63c3e96733a594ab8e73dc1b2738b31de3cc3e885a1a186a38db1ee55d332121e63dc478950893145283bcd91133dc479321ee5548d0c51121ee4c8d9196c38e70ab09d98a4c8db1ee70444c8d2ae5b47398e186364b795716659c7992f1ce28c478cb2ec2ad2b15320ab582247b94a2b42bcbb0a34ec618ab1321a64988d1ce8485d8f712626eaa8db1e632c7399d2c24ed3305da0e364b988389994ac2a7a9c82e4978584bb41c9f862a6e1353d28e13d514d90a516651c9b8c531c4dca793325651c838b926431c619772ae4cca3a161f503))
(br 137
(br 149
(k 7 17 0x2661ae2b95e27aaf9a709a9263ccef099972a393713307f3dd0d27e1352cc818cb2be36c99a9e2ac81a6a534be8a518a51ca295f1761569e8651725f8af93f0fe2fcc309cad64d4264d94bc2bc7b8d70db4bc698c310227a7789ea6e1a63bc4c97230a868bf21651d09)
(br 153
(k 8 24 0x4d4559ae4248293d13d34c9c86b86f324618869b61322e4ef25e28a818469471944f48295a0f61765349d89da8e6784d19342c33d3f0911562b4770b35dcb58a38579de618b588f36c0ee679071ae3dc859a61ee51c8290b21430aa393f18a59c9b90540c2769e9034bc3b0ab0f6244cb0b25789509a22c4089118621433cc90d64bc778db13542c42ccb0a31723f84d96614541c3256140c4dc86905196324d918a3e84346cb0a1b69e8bb186585570cf0cf1ec568c5156244528651725145d8a32ae1220ca9f89caae2cc3b83fb2e2b4b09372126b8a79354f44d52f14728a36d0309f9ae6586da0a27e858c30d714761c4b95b1475cc244771ee15a9f865109534ab93d097414979de49830a82aca4bc5c94d28a27a8190d2ae32d43)
(k 6 16 0x3649e8c715a5b4629b21b29c85f95720e8289e9574ec698ae89e98a51c9aa064c8bb10a1763b8d931c31caf3326b4be9030c60deb387d0b918e9a857945176b68ab93b4e54f0ababe364be9374243659d)))
(k 7 23 0x1ee64a16798991a636c294cb53c2ec22cd72bc9c83f93754c2bd3f2be156738c30ab2164d4af8af41c3dd3d29a1569789a8b92fc1969b8bb1a64fc998c340c1162164c8a2986186579a135a1d4bea1a2fd6d10d1394fc5787b9ae40ca693d4ec2e6c290725e6741fd7535a26eca8d928e594618d717e848ef))))))
(br 72
(br 140
(br 130
(k 7 15 0x5654f2061b69196b13f54c46cab1a623e9d91309194e5d82c68d97e34c819131662ed5d0539ce48c8993b17653d2f06495347c599712c644ca294317628a919861ce634ab1575c47796730a54d592fe44c39d1b12f27650caca9e1664ec838e751451436c9951c23e50ce71362cc1ccef0ab27c6994558d33)
(br 162
(k 7 21 0x1591074ecafa6653c29eb1a462669b8a793b266958ac8fa5e43dcbc8c321c9189a44c818bf20e4ec2e49b8cb17e0a8c905a234dc88b186194ab0854ec1e8f7292539571961fc468930821e45d84d1b52ea32a7a0f25e46e47d51c0625c8a397d29c3e8bf11a4c80b25d94a4dc958b3226084778f71ce2ac428ca8f71de6d4a78da1e43e92a2562565d8ab11b4dc5f89953405d3245ca6646c5d94f28e28e6183932a264cf)
(br 92
(k 6 29 0x3e87333cae86f02a264a687b10626c838bf14634c5d8d70ee40c5597d192234328e727a6541ce2ac64b0a1949e87d02a0d4ba89f1344586d)
(br 186
(k 8 19 0x918cb17141c898db0ab4ec2acc911335c20e3aa6627a2ec24cf70ee0f75bd1f292528534ab39c77830c9da3e1ee41cb50bb1ae2b27b8cb20e99823d2f29a574bb8e7186b883993b6dc24c5d8c948c33d1354c5c48995329a32a2cc97859a9e47c55d9b0c339cb5a7617f4bcb592327e30c1c89932ab6a362e25ccb685c53b46d8d16b17154ca78ef2265bcc389db2a4cd2b07511f23648cef27e35c958a19ce2ccbc835d075644ccf74345290d37236c9589da6657db1226054da9812b25344bcacaf248c5a99525411f46ca515939ca997731a4ac6b9130bb1bc194c918633c4c84d21a5357d)
(br 103
(k 6 20 0x226a696a6e46b8ef1ee53cca9812661868f9491ce40c53c3728d98716c4394d2261dd3b2963dcab861a9229a6148f8b34dcb52b2b683aa7a3244697d)
(br 58
(k 7 28 0x4ac8d9ee29a9b8ef27620e5d92f0934cc32c8faba2a67bb6a30c6988f1ae324738209b614aae9992be082a69b906a2765d87d09a6044dc6ba66ca899a061ee89853c2d48c2d413e3bc498a69ee5a8e71330d481b6a35c3dd132144dc3988913223c5f8c313b32d3d08db720d41c933254176818b527653559)
(br 38
(k 5 16 0x27c55a6626c9594926e18664853932be90a4ec5fb0a0d49e82d)
(k 8 30 0x5d82a67b93303915ca49b62fc5d88391e47c3b96a5f42d4c305d39c4c85f8a69ee2ec27d1f044368618ca0bf8ba2245f8bb07a1dc518990cac2a1a234648539710ae574ca89918623d3d06532cb88c32664bc3d8168b516447ab22641ddad226171575b50c316a3bc439371a635c598930821e53b05928c4683d06a0544cdb903296a47cac8990b51656d0d726626e46c2b4ef1ce14e478352da2649d8b26647bb2a35aa48654a98f702c8c65d85d90e4dca485a0841950d0328631960890d1042c6654a718623ca490d36a1c835132be821a4394e30c9d841d0d2d44c90a13729c5992f1de6d4618bf2ae23454c6ba3e44c3f8cb1263dc1a8ca90a564cc8410ca9e85b48f88d2a65644297d2f2c288937210a5f4f7174a504690a6544c82d06a1b4186818d70b639c498a31962d4a52ac2fa9195336a30ca38b7a7622c3e9132b20d4d696d29a0fa5a88907a1e48698137219495))))))))
(br 134
(br 141
(k 7 18 0x58c559b314e56d350a75dc39c798db20e5b4c30bf42c166b9a8a2c69188fa8620e2d6738b34ec2be539474dc3dc9f87ba3e3cc14a599de50d330ab1a6132799720a74d49d8799de41c5f85f93213514e50c9593b58ce705d8752924ed352944ed6d13330c3cc7398514a36d4724642cda96a1732ec858b51322fc6193f2565548f97d246a789d8ab26e3bc3bd3317e5f55d)
(br 145
(k 6 12 0x10729ca31723cc2ccef1471b2738d597e1e6a789908911f1125c8cb2165a8a293354c36428c738874d44d44b16a6195d)
(k 8 28 0xab899a269ab22514b788f27e6c41fd373b21164494712b53c4cd0709339c2ccef0c8a0e3dca709da5639c5910b28e54c559451e65f81ce9590a27cb90a31723783a85f9564c87b8739c13b21eec88b92961965d8aba662148393f4acb513528a2fc9f986574a481745296d4e46e53f1121863b94f2fa4cc6b852ab22fc32cc29592ac9b8b99662d69583aa262767b8618b32ea2d4999e642c1762cd7310b10e2cc999860ee2ecd70592fc9587bac63822d64cc49afe448c088f3824a84cc658e710e3bc5db226c4350b19e6a482d4f326641c6b899196d5830c5f8ea604ac85391251879a9e9a858d332e641c739a72864ec9f95f2964dcaeaa60890fa1b42ea6a264b947c0f32160ea6b8bb0b91eea785f9865dc54ccb47c4cd7f087216aa94b1a636c23e5d8c313653c5f8d329621c6d9492ee778af9ce4dc83a6a5b44d5451475c45adad18556579)))
(br 154
(br 141
(k 8 32 0x5e4a71662645a83785f9160ee5a8cb11e2cc4bac624c0f82d11a2aca38c911e2e4a496b2660ec338b329c4147d1328f8aaa161ce23c39d330bb574b59812ce5244b9e634c2acdb0398ab08252440ac62c6b58c91164ccbf9470bc88965467877554f717920a4d859c6ed371725544aac665c4d8b1a9225eae8ab97e604b59de26614a9b8410fa17eca89b82a26ec28891722544c8ab20aa28bf8c930a4dcad9671765bc5f95d1722e6bca0e0731d4798b31567044c859302734da83514a166a4a560ab39ca288fb825dc47d0b16623c9f88f90524652cafa766188f87d1265cc5d96f1a62cccd93f06739c33cf71de2e47990364433c2fc7792e17e838671b259c5ad4726e1915acf70f311f3dc558cf26630c6d8d30f732c818b9a0ebc84b86f1a641c819331125c88f8b9166254448b509a3dc3dccb1860ab2d5651f513)
(br 137
(k 8 29 0x5cd790c4ab05a3dcbe85d0f727a30c5720a8f9671363bc5688115f2faaa94720e53c958678bf11f3dc1e68f9ae26c5e47707d266c084fd7315a52d652ce23e6585fabe2ce9585e51f3bca7865a0e26681b2230e11f2d45d8d917e294ab0a54142b94729ec286781d9022c83cccf0b21ac4d92b2b62cc2987997628c818999ae192458d30ee4f4b904fa3e2e4b390b1b632c5994716a41c7794f186164678ce19e2946d89f1ee4cc8900da5f8c916abc8f70821dc4aa3e2cc5688115d2248394f1729b8558b91663dc4596b1322fca793720a2254509f13d3dca794520e28a778779729185e4a79ee51c518ef1b21b26189f99e52c838db1ae34c8183e93b30a172a28d94cc8f07d08f2d4998b927e36c33d030b934d2f)
(k 8 34 0x5e435d3711233c47d91045a3e5c92f28e0ab58c5d95717f4fc4dd2f28e26eaa8810cf2e4565910d726447cc342ca586ba6619614a6ba5624669856c9ba062044d86b8bf4f4a392f179264208891724cc959e62a64dc9784d28e33c5cb0a36c4f4f71ce0644b92a6ac90b2568f92f2ce4f4a395526e48d07159322554739852565a88595501568fab2c5a0e104448818de21667855b0a27ea9a7626e5d8ad1164ac7995f2663249d89912e28e8387f47c6988f902224618db19639c7b8d90ea2944a98527a32241d2353c47c2feac90728e4ed0325e30e799530f34dc5a8e70bf3dc6b91e2062e42066b88f1ee39d7726e2d49da920ad08b132799232661325259b05d8b315699b0a1ce564cc9865f4a38a4ac68f93707997d1125dd1f42c4dc6baaa4bc1e642c83ade30d4f41447c23ec8aa6554a48d72fa58c978bf26e2d49e9792562e4a79de10729545)))
(br 164
(k 5 22 0x236c49553025b4bb8d71a632c5693b2a641d371de61cbc95d2064ac34281a7a2e45a947)
(br 129
(k 7 31 0xda82c8c8af2164b792f2da53d1f276529451b633c208529321b3295136145ad2b3422f24a88102caa64dc6d9712d635c4995914e1b23c8cf11f4bc9d9331562e441d4511f17e95b2a26e2fc514d742c0b233c618ab6541e8654855155509916d2054d0a510b0a294a14a47a4635ca68b92664bc678b219489b7209547c2e523126224bc82d2262ec408bf0ca3684d11f0bb224898c4955226bc8ea9e8898fa26e8d965)
(br 156
(k 7 15 0x7b8559a669aba2ec5a8c8a669188fa5e8397d1e66d4b594f0b548c5924cce8a54cc2ac999236446494f1655ac3dc6793355426e67a0a26ea389b93f1a62ec47a5e16a23c2e8a508f2b4329051765ac8944c22655820b222242ecb50ab5f422655a6653d2b11320e4bc678899ee4cd53)
(br 90
(k 0 0 0x0)
(br 166
(k 6 29 0x8996d2c64ec9996f0650c46488136a364429854f41669e96f2f22fc5907226644844d1f17e42cca97d1bc4ad3725e23e5385d0811045e4b90c30ea4c8e70fa5948d95d)
(k 8 24 0x33dc130e2944122653c739b112313e44c528b21132244693730a2cc85955082276caa7a0bf2255d11b10544cc90b35e41649909904a97e9ba3e17e26e5395f1de5bc22d0723e2652b08fa6e26e898aca664ac4988119e554ad09d92b2ca0443f8d926632c798e716624ca38cf1dea287508261891b222261b6919672ae24661889af234c4f53f28e50c47c5fa161329b8859074ac48c8fa66132978e0a361f5531922cc4ab2213295965196214618a72b20a747c658d319e3dd0b1592d69f86589948c20ec892b226564bea6628aec8caa6e20e42d2f0654bc9376e49786f14e2645298528a2153d02d90b2e248d3d2262fc4c965105c1014b4ecb9b22ba8ea2aaaf889a5e15d44d2311358c44d372b2614a29052fa5944d0fa46c7395608542c19445a262fc2ad5519e2ea8f84c92323e33c215131262fcac88b2ea0a822c9991a6489d83a24647c898530b21c83d09a0b4b9)))))))))
(br 148
(br 134
(br 30
(k 6 25 0x26e4ac8f88590753cb51de052618c4b6231241c958ef1f447c7b9961732d4af8cf64453c992ca342b48659ae12b53cb76b5350ca5acce98d2121142e8b9)
(br 154
(k 7 20 0x1862d4658d316e4a88b37a2de19c6993b10728cb18cb16425439d4f24c2545291209f26e56c9192b1a65a9632e45f42c93212633d33042c5953ce0ad62ac294998b913632c558b3126254d704ccbb0f21fcec84d1122c8b95940592d549382584624a52d216ac88893424cc498c496929e28c4c92a3a830c3cc2cc1c99133cb5062d68991de2ac0fcd709532c4486b96e2e47d0ad96326e6053b3b25dc4ccd329e224254598bb07234c9319b2e5b5)
(k 8 21 0x17d2d42d48933a1ce2d4b798a2da6344b82d49f09c778932ca264ce8ea1764d80aabe96a2de6296e16a5989d85d89da562ae8f9631436cc53041aca7b81956518a20e958b711e2247f0a7a3e32cf32942fa25683912ad8c88891ce3bc314b7136136798b290a2ca4c8420c5264528459ee1f4634b51614242dcf32ac0fe6e48951c27e3cc5bd2b314c68959962cc2953306524c8487d35cb292b342134738b7634ae88313e51c7996d0aa1a66285585513215624c999071a60b41c96a266595092dabe95b1ae5bc3e9720851641c8930f22243a9c11330722a9090fa29495)))
(br 131
(k 8 26 0x14630e5ac848c75bc9190b29a53c9796716f4149a9451636d44d4a2b16256246b394916e2ac30c5b92336a8f88d03d2e47d04ad495949a94f25e4dc999092fa534a298b6c43bd1b3726bc829912d261cae94f2c62ed6d07d4ec9192f26e2e4d893331419c59d6307d2ce9589198a4144d4bb5844789189929a28c568b52d6574849331094bca493551c5146547d14748c5fd6f16f424998caaba1954acc58b912b4ec9183395a5249995d29eb293704fd654acdb95f3026d43a8ad23e5f497937276574a7a16ce85b85b99628c5d8db1a64cc4cd0913b39c1f5472926b85cce71652563dd1f11a246ca9bb19121c2d44acb1a3eb4839d6303f59447c950c72941896133a2c66bafa15a11663c750aa2685956312b47c8490a1635944acd7534215450958cf1ae29a468c52ecd926e29e4cc8fa0a36a47d4713352543)
(br 162
(k 5 20 0x99afa28c5955c639772ce2860f54f1a62ac9786f2c666ca3a3633a4c9b51c15a4af885a4639c828c3)
(br 133
(k 8 24 0x67853d3f2c650cb51ae52c4686594a53419432c24d3327e59cb69732be4ec35d1f1862dd654ac6385cc50c558c34ac31d23594c395f26652c751694bc33c256b28b711a33d4f27647c848f34dc64466ca198d1ee534591545948faba1e64ec53d7723623e126998c32ce30eb18b52e69593f18e1269ba6a15f2945953725e31cae96d0fa47cd916505aafa7b91f15633a6797727656c978c7165574e08f32c65348513519e28db938252c3b8410ea2b51f13b3dc4492f1ae29e1e85bac2294ad93712b364a199d25416d4253716153c3e9352863825589fb222345b4bb2c64cd05)
(k 8 31 0x11b25665c9d9572ee5b45b9b327e31c5594911b52cc38294ef10e5244f8cb18657d1f2d213346ce7084a3eb1aca2124a829e7784fd2b4256514f2564cc6191f21227d95195212c682ec84a36738c894358d7d28e1ce47cd702b54f5f4b19e62da172958ef1e6315230e74dc16d5244788728625c598bb2961468d93b18e27c22ccb19e1e6779651ce24684a3e1ce9b93311a828778f726e4ccb0a9a11b524a38d70a553c5d88d13630c569951726d48486bb3a4cc698db0d75855d11f2da54cb58b329253ca68831b627c698b69e623e979872d257c53d7327651c999b50a79431725a4739ee6d4619632a63ccb693b2be51ca6ac228e9b8645953145bc8f93316d4dca38c51a653c79a46574b514f29246d35)))))
(br 134
(br 174
(k 5 16 0x1475d4c88b326652d1f14a3a8f708a1ce57d651722ca3d8b6a6e60c6997d)
(br 198
(k 5 12 0x3dca79ce8f8f315557c6995b11f3bc4ccd714726c5988fa6e23e4cd53)
(br 164
(k 7 24 0x2760b9594b497d2ae5d51f1632964ed350f3276a785cac6b69892b64ccbe89daee1ecab9832a60bb4d58f0c336c1f49f1a635d07061d554ed43073aca5ccab97d31446c46d3b51c4ed4508d96b16a4d46ba76af863d1f2be3dca2a7e2364cd37)
(br 132
(k 0 0 0x0)
(br 170
(k 7 25 0x2ac5553c418890ee23c3a8449460fe49b022ae27630d2b09348cc496b29e0ea224678fe298958bbb821e95b2d5351321b419e19609e8f92b1de5a8dead66d4bb855a4623c4ca6a26ca78b30c40558222dcb49613123e8294d41504ed3513558d331ce51cb593710e2cca7a3616a1c835c7791f1665c89a02a2e849aca36411234c658d72565a43b89b1469a8631322ec438ab1b22cc1e8750724a885)
(br 30
(k 8 26 0x33dad0ee39c518891760b76041d4bb13b044598ab8b9a36679ce21c9b8b326648c8389b8b365c9f091ac2b18392d4604838088b653c3b9770b22c2738d307261856c8f912188b19971461127394f0ee1336cc9336256c658396145fcb488f93b1d4738cf2ee11f4ecbb0b335c585632b218116c49b0a0e4ab09a36404f47c8d99e5a46c8ab0fa19e618c8b0a5dcb18d709a4c9454d42cc4794f0b222808875594ce96d049b021b4558bb1ce5c8044990ea1945d)
(k 8 30 0xb727e2ac678cb26e1642285d0cf29e5d84597213766c1042289534254c934cc598114a513e1124d8310721b42e8a309589b92b4ec082c0ac60e4b536a116b28d70b353c295b102a8a31965a969322594bb08a3a8d909a0b51ceb09d936a644dc8d90de054438ab08a0e4950b70823643a9322e44ec2dd4f0c0aae34c53c69a565a88f9962b68d8c28cf3629996501c96a4ac6b93316e16a2286b0de5946987710e23c518992e42644d1b22ca6a091a3e19e2e43b89b09a7998320e1e6bf8d305958d352da51d590ef29e4dcac8b319e2e499a863225849191b2fe41c24d2b0822dca395b2d40c9451561b4228b94d435a1d58119e46c8f959362624b49a15ac2e48fb6a2641c80ea23ca38d76b4da98516e2e5350c42685d2da3642e5651f447c47c73a5624c41d8307f1ec698035615144d43909a2164285d9b20b2594c50e71de4c857d1b18a2147391f33cc3)))))))
(br 132
(k 8 31 0x256caa3e4bcb482d0898cb2768f92b2c61543298516e4488d1132964ac9994a2269b989046d1f2be7783ea76236b18db1a627c4cc8d93b2c6838979ae2662faa99632ca7b89791b50c2fa778cb1a636cb28d72be4ec8391e2766393f1854f44acc68952a69ba923244ec978998a9a768f852a6e266ca8d313e35c648db1654ac4adb519525e4cc67a262924ecf70fa2c82765d85a8e716e27ca796d31eb293f27a0ca958855249b89b0ab2cc6b8d32266d424d951925c8b290719235c7b89da56b083651b23e4dc649952c255cc498f256aa85951b1de61cbe8c70fe35c7b8c311b4bd4704ecab684dc9ad2ea574aa96d132d796511b31c264b729e8f8b31ee36ca398319e35c3d9571a62350508d31a5b4af9530b258422943342614224b094a85812a58c5590a0a4c68931122e464b0a5d4659611b2a68ca85d94aac923)
(br 154
(br 137
(br 73
(k 7 21 0x2765a85a9ee3649985a8ef60c47cc904f22c33c6491e09e60cbb05b30c3dc9782797347c5ca9a09e30d030b504f2dc3a8ab18609eb08fa2c66587b8cf4dc47c7ba162362dcc18d90f732cf30b792f60c5c9660cf4cc33cef1661de5b8cb18640c978f612f116c199935c3bcb786496e5fc5d8b31861eea793725e40d2b)
(k 8 25 0x7742c3dccb2e60393dcb519222430d1f11f08a5c83e8ea27cf718e35c268c900f26431cc30c31922b82b91a23e518a790b6145c86484c96a4489590b51d6f00448fa7646c30d5b11f3cc698fa6787ba7a1863f8aa94f1965d8a78c33642dc8f8f711f5944cc7713232432d3b19935c978ef08f96a2b4648bb1ae664cf0999963d8648cb19e4ecf30d31969585d89912a3dc5588b19e06e598a7ade6c8798d30cb41c778c930c3b0c70d93bc1b28d93d3dc678378a784f96a278b747c1b227932306b38279ae04f29e8f8fa1963647b09916a16c2ed4f0f6978ae87b15a2cc5d96b0722d46593b1dc32cd316b09f1b27b8d725e3bd2b0d9196618ce0ab31cb088f9861f4c18598b93822ecc88c3147584cf1ae19e1ec6c8cb176998619a64ad03))
(br 141
(k 7 21 0xb084587b96a4ac4d8a503f25426c9958c554d9083256c29491463ccb983b1968f93f12e2cc4789b2c2998d312f0c2a5e8f8952c2524c08c71a64dcd59de11f55499aee30a858aea061de0a53bd6b5141b2738971365844794527e33cc311f6442ecaa90b0828ce2b45595b2fe324cf23e5bd07)
(k 8 26 0x4fa66574aaa1623c9f9911161f44dcb920a4ec4ca161d4264d927e256979952fe23d4f05ba469e85b97620a378a790b31c61899955206838cf29215618632c22d4f13c5750514f264b58b592f2c666cbf90528e1266baae1532b281ab602e56b645572aa4dc558cb09e30caea1614f55caca661ae18685b0a1ad58c8394f26ea4858cb91462dc5690512e08a615590ea294564ab1862c69986191e4dcf30b1aae35c1c94f2ba156d78b33dc2ec5b90712e3dc658c31569585c92b1ee23caa8f326e2cc638bb4ed1f0f313b20e958448b958c41d2312b4dc3ddc108f912ac8aaac2524b50aaa4657c798ab2c64dc828919b233c7b895b321ece708fa6653cef)))
(br 90
(k 0 0 0x0)
(br 164
(k 3 5 0x47cc488fb726b4a3965)
(br 166
(k 6 22 0x12620e63907126619591122dc5c85b56b332898c947c41d852c20b71925857316152c6c9532b299889a6e26e0c48f96b2b21d50b4f49787d302594ae91b)
(br 153
(k 6 26 0x2144bc8191f25e6e4c78b30f653d8b4ecb08e726e57ca99070c29ce6e4798ef12691841d4530aac847cc297762cb999b2b254caf96155c5ad4315725e54c499432e63ccd31072a695a7a6b4be842a361f4b299d)
(br 62
(k 3 4 0x6cb822245994f)
(br 141
(k 2 1 0xab19c6f)
(br 129
(k 7 21 0x10715a35c176918b31ae33c5ca9e1952651f24d232ec6791328a584798b327e21cc308f81dadaa99130994bc5bd5f156584750b0a462cc6b8cf2de9d853cc54dc099315230f347c9b8d73b22e44512323e468498738ce35c8b09fad647d2b15328a53c31d232768588f9530b344d430afb2a4dc48cc311f53c2690b5653d)
(br 76
(k 7 20 0x4dc7395a2245193725e1564dc6d20e2dc6289510a51418644c47c69d0748c4119b4bc9b828c41224438ba8da0aa98e3a89aca82541505a0f47b97517542cc698509a1d45902152b0544398f1ce5741e84d2e425c1e6336b1b2a3829b92b44cb390b11418a5c8ad12a32a42820a167641d48905b9125149798d294224d962423edd8f31a654cab92b31e39c43a8618f12b44dbb11358caf88f9134bc43842a1610aa28b96853d)
(k 8 26 0x2e62c65753b11f61c22c8f953336b58a9ab22be23e9d9532b23dd0b4f430cd30d754c778cf2be8f9072ce5bca787b1a642cc79832ee62447c8d52c1134ec3428fa166653d0de5bcb09832a66b4bea862a642caa95f2769f842d1f4dcb29470971764ec6397d2b23dc73a5e01b2b7986838c90aaa0e4592b31a66ca593f1a69e811634d072be294978b7ac6634cda7a4fc59ad614f4dc978d33cc36450c8399b22cef15f2ba47cf7047c674f45c8f72ca0ec6ca160caa7a28a2e4bb22cb78950a530c1556553d12a2e4c52ae34c7b90b61428a8391f56418a5b8b91de31c448c31a639c9348c18620e66d230d73369d889ac211322d370d75642ec618c91e64b96b1950c344d2b16359c39e918f726ea28919131d53d0b94bc514614c32fa674b095d2463650b30259445)))))))))))))))))
(br 176
(br 48
(br 148
(br 130
(k 7 24 0x4acdb10220c679651e639c084739361d46c8b398e32c3c84ad4f24e5b8a192614e2948f0a48ef2945d852a3241cd705394a5f811e40916214b186ba56464bc86d0ea558538d720e43c2e93511223ca790b1f41f4478d720e1bca19790bb39c658d928c28c528791b232c9d8752b62ac3e9790cf4dc479431ce8483c8ef0d959cc315714e53c638d30b71e4a48751e624ca183aa6e4ac778ab2122048d)
(br 132
(br 107
(k 5 17 0xc68bf3024a8d90fa2e4194e70954346794716e2242a85d0d9234be95d)
(k 8 26 0x12b3dc4484fccb14a52c216529ee5f88d17217e5988f0b320e48c6c88d2664ac539761660fa7b8ae94a5b852a9e2c69389d8ab18655ca693f31c4fc31d651264eca5a36195295370f751c2ec26c519572ca534c31662a45b8598bf11e234b689529a21d1b09520c5c9de1266783dd2b0f7654a788924e31c678529de14f4ecbb0b729e23c618ef24e5744ecbb29a33c1090a04a88a3bc3ab2a57ca78cf28e419b612a12a9e84aa1a2e44f465165694a784a94e4dc3d9ce2548695230c1a4750f61342e86d1461541961dc952046385c45299624cb70bf1942a4e719e195254bb14d17e31c6787523423c7b90d17e2dc3288d19e3bc739b22fa0a53648f2ce5b4a78e729a5e5b51710ea2341090d21424c338a90f255cca9ad33a634a693f10ab289d94b27a6b435e638bf16ed29792ce6d42fc6511a254678e70aa084890fa2e50f))
(br 154
(br 135
(k 8 33 0x890bb1a651c638bb2d65342d96f0fa54c51b0246c4d912a484d11a2e46795d06990d2542246930e16a2cd373aa29e468a719f2946b4b915760cae8a79de1023f8409a96c49e92605cb0ed480a3523c8c38a79aeb282ec9509b29c6b87f27a234798a339c35c53c959ce594a91a507b39caba4e03496a29d0d16631c5ca760d75756906b12b12623cb51763bc41d270a34ec39ca7069a666b8a790b31c1dc498a72fc4cc792d21e86d8a511a594a48e71d416e24ca50a731c2a4f317e2ecd908112b1de4992709a1a4858a70a5364c3)
(k 8 25 0x13341c4ccf727a4dc6187ba5650c3dd3b11a21a548b910748c6a4a79a6246ae93f0af9732869da361ce48c21a739231ae9596910d50c9e937172b187b93314a2dc618d726e234959b229e33c5b88f2d22ac6b8a95f4f72de0f43a9871865749f93b2e64f49b8ef10d48c930cf25629e739653626946b8b92ba364b996927a4dc9393b3cc24c9b82ec9593718656cd2afa534ae90724e1f49eb520fe3a83f87a48c55d7317326e0f53b14326e41d6f1272ba5f84193b4fd0b))
(br 178
(k 8 20 0x13b2366d91b2662cca99432169388dae20a51865d8db1262dcef0afa864cd571521572046c96f1863dcb98bf16f1de8da5624e7384ad431ee49cbf87d11b24e9d8b31523bc9ea4620e42c91a7e0d74ac9e9233cc46c9f8cf1ce35c998c352c41c6b83641f8a70d65cc518ab10a85a6649c5aa6e059952998bf1065e42da7b94f2ce5a87b8a923c31a3c8a91f42d4498a795241ca70b316e6c4408a321424641d4f27614a9f87d36414a5b81494e0f259c9192b2e61acc596a52c9d8b694f46c890b52922fc5d8e749c1fc24c8130c1664cc518d317663c5f94a5e4619de24634a61a7a87819c53d6f1261a4478a908b31c5f8a727e30c3dcef16731e2fc6d94b1ee30d0f0893cc2cc95869a1e2fc658f31e44cd712950d)
(br 134
(br 157
(k 7 24 0x2ba33ca58931e636c7797f1ae4ac8588b1b222452b2a6b4035654ce8951e62ac58cbb294678d904230ccf2562ec7381d1123bc4584d1a62ac858a92042887d35a2c629c6790b0935cc8c8d30558d05a8a558c4790b35a34c168ab18628c5d86d0fab88c693f17412a0b453b2a2942e9ee1942ec6193f15641cae8c70f72d443ca721636423ce70c31a48c8ea25622485)
(k 8 26 0x13f14b2ee224ad97302ac691869fafa41ca9ac639c6c83cd7d2465bc3cc932963bc87952294358c31565aca98a314e41d2b0838cf216574b78c358cc496b0bf19679a7e14ace835d8d0be96355d3360427e738f320eb98959b21732aeb18bea9e0f473aeeca89f839c790210499e6a792a1b424ca9112ca8a550c6a435d8d0f6574878b549c32c838a1aae574779270cf2166c8c6a9e43c9189f8f724e53c6caa615222451093196604451b660d6d0b18cb20e49c115572d44399d0ef29c458bb1021b43e82eca5254618229ce365470cb07714a5a88590f286ce92712739c2948935a042c083d152364651330bb22c5d0b190f6344199d1ce0844a84ad3f2be254ad8830cda0e56c95a8e6c4c0afa50cb88d9214254a58d91ce1f4a19810b307d2d46187b9ce364a19023a8294779b630c678ab1333cc7382d0c3a4e22cb599b30224d7d1ee36549))
(br 202
(br 74
(k 8 25 0xa18bf12b2ce55ca196b31e2fa858d953c59d6f10b21e59c58d572365dc47a7e21679842c9fa1e6b850c5cd2b4fc3a9811b235c7398f1022ec799832b6b48b994354c4cd230d7266938939de29e3cc368891ce2fa39cf715742c9392320e9b848c7991e12641c47b162045d90b1121ee41c939ae2fa6c86d96617e33ca79271de41d4313760d6d0db1ce2acb58f324e4dcb5306b198124623ca18c319e4cc6b90b2ae0cb4ac6190b53c6c8ef52c48c738479260f2858891ee22c6b9790d95ad3d10f1a629c95877a4650cb38d71ee39c4488ca3627a58cb38d741c5b56b16d42cd894b2666053b)
(k 8 20 0x50c65895a1e19e43cdb0cb41c2dc3792339c23c519021ee41c599695b455cb688910719c479431ce9b88788f2da79883a4e11e41c46cab1124653b0ad8fa1e47504991aae93f2161969b8639ae3c88f08b60443cef043c794645d90b33e60c95aee0f2938db835d4f3bd3b0ef36419c548bb41c2ccb79022566349d85f9ae4648912b50c1e89f90f1190521141a9ae0934ecb310b36446c8c94f60c256c592726e41d435b421e8596b17636c478879ae3647997913741c12687986286408a94f4a5))
(k 8 21 0x2fa2764788b0479562dc5d8ef13343cd70f317135d7917e2be2fadd96616623c409862da3dc29d0b1ae6c479979266a1861d0b0b755c30d0f2920f730e879b22464fd6b0d75e442ca94f442c87a9630e1b64cd1921e7b88d85ba668388391ec588c87d5e462d2310f2cc3768792b4dc4dcb6b5a20e5b49f9372be62c95aee232a1862d072869d8634a192b276b189da6e23caba962f21b6166878b8af265887a4629eb388ca762364ecad953156534b688f186186a7a0e20e465436d42c62ae5b50710719c41977694a78d6a76678b688f15d58c5f94f24650cf31330d62f24dc918fa7544794339cb516326e3cc31a838a49ee3bc3dcd71b24dc9e85aa1e14a7989e93b42c35c9991a20e5cb4a39d27)))))))
(br 140
(br 164
(k 8 26 0x2e84294e2cc6b8a329e62851d271265b5a529e4cc792d416844b420f44681094a0cf46c751335c4a282dea294d2dab58295454cc46899b1a16a5194f4ec5c4a690d2daa985290f256266a98b72fa63d75049d6310e9d8cf16a34aa697629a5f4ae8cf11e35c5d96d29e29cba9453dc558534c51ee4ec499473422a65c57d05d2d41697208791b514d697d37a154c6b423dc9f93729e5743a94d2ea648346a38f749ca793b27eaf829c514e746c314f712b3242e4ef19e41d05)
(br 166
(k 7 18 0x21c34d3b43d5b1de4fc18a46ccf1de2a4479376353b18d40c5ba8e10321e62a5606f314f70c519e3dd711791121e836ca710e22c5f8c31362548285a8c506a428ea16e32c3887511a5d8678a70fa30c5b92b1662f2468ab1523dc3a99226e3dc9593b0b911222c478950ea10e548cf1566284a8a39522ac518b71262342a4c9176a283289530ce7)
(k 8 23 0xc351c2dc0fd0f1862cc9587a5286593b21cc50a51fc28e5292615f2dc58cc53dc1c451c1e8a910e5288a14e4cc8307396e5c8538a508a2b6b586298657499a4627618a878931722dc0b48712b3dc3155f0ce14a6bb2a10e46c24cdb1ee2dc21d470e239c619761520de9d95610ebc86848b0a395b1ce1094e5e4ae8ab1868288d1a110a0a7045a660de8d8b1a8e778ab10ed086ba064dc63a76053a8ed0a0a3dcbc8bcaae10d2f640c938bf2de2e44287d684a79232be1fc338919263dce727e6480f49d8a390e414a78ba2ea28854af22ec5588d09d96f17e2dca79232342e842abe4fc7b8ab3246189501432446d0f2ce49c6b95d18653cab96f30e2769f89da6e5e47b8999030c949c7393b21a3dc61a8e254cf)))
(br 154
(br 141
(br 108
(k 7 17 0xb1aaa999232a6256bb94727e30e2cd0f0e74dc4dc4cd5f28e4fc4795522c57c2fd6328e4fc9ba862c621e869792662ec29cef32a5dc6f0538c70d23cc7b9de14e9ba762664aca48af8b361ca393f14550c859031e643c9b89e0b3146998a90f733c2550f1564dc5f8f327e40c63a2627625657c8293720643c6794eab82ece71661e45b8c72c642c818c90f655c39d2b30c4ac9b8f72263bd27)
(k 8 31 0xa760c9b8cf29a54c5b8bf1021f4599551562a44a9873dc998679a61ce958a1ab630e4ac8793b52443ca495b2deab8619b549c4ec5a855ce713b33c34a664ac9395b2de838958c39ce34c39cf315b5cc4ccdb1862c643c9394533c3884d4344ec26e7bb064acada261134cc7b8ab186514ad8b30bf2ae59c4ed071a956c3a8d31334ac3dca2a26226514b968477095ab68189d8c19334342062558344c699571334ac204c30b74dc4ec959853025156b51c39c818aa9b93625d4268c90ea678c18d219ebb8678b1a8e5388398715b4dca190f51451d811861ce50d331631924ccf71a6bc855d730a740d0b0879524ac9f8b911257c798bb07b14e57d470f342ca485bd872ee51c9f9072be3cd330932563e8998b51d41a44490321633d271a630eab829d2b39c2aa838b51263cc2d4ef22660c2d4f721634ca19372069d8698a72ae4cca190b12619e42c538934ecc094530d65))
(br 147
(k 8 25 0x29433cd918e2dc3e86c8c70c729c1a48f05b434738a52a44ccab0a90bf3649d9ee12a2dc2dc7395240863808495204c302114a5d822ca50ae3cc358b71024cc6797911e1b43e8551330d24a91226e41c7792b27a1545d8a31561dc7397217941c87861a1a4dc43ccf12b44cb522c438a31b64dc418bf0fa23c294a72d640c5a90d0b52ac294f710539c4cc8692a5e416e998a715639cab96936423c29c9530c3d0678d92548591326622c31c739524689190b10b40c9b8f322641d3f0bb14e0ce0ce52a762eaab81e4d92ae998549020a53642a8692344ec510d92fc3e85188b11a225030a710d3649e88b1ee1f54908f21a7382a8678fa5c8459866482cc0a48f10f2546b90b5bc128648ce0b6468558bb1a440c711032fc738528b54343247d2f20794cc19cc318e2fcab93f36475)
(k 8 25 0x9b2a4af820ca91ec60cb296616e528678b34ec60c9d9b61dc2cd0318311e61881946183364ab06ba1e1161526d54f2de14e829ee1ce8185397e192838db0a72ac7787ba260932cc7785b926c195f44c859570ea29c2ecdb29240c7985350f514838ab14539d330b2a1e42c868fa14f0e64a86ca1a42cc34ac51458c60d3b0d740caf8a3156524798e74ccab844d6553c5386720a5c89595f2d24dc53d571e6414839032921494cc42ca712b30c8195d43cbc9a609587b24c28ccf15636c6986992b2ec79867a0641ca48e74ccab8a72d41b6958e726e59ca1853a0a57c478b510f53c43d3313d1b277855ce743427a879a628a8389e8d91de36c798ab0d930c4345d50721e5d8434ef206498879a62069b90508f1de12a879ee9d82dc1f55d3dc6196327a11e698db20e42d1348c13636c5586cade1369e93709342c82887a061eeab91348ca39071ae5e53f)))
(br 130
(k 8 22 0x5b996528b90a757d370c91072e5231474ecb18738cf20c41cd713b03d29cbb0d927650cae95f17660d490b920e294919493428782be44a6eaa89194723449c3cc6b9b233c48cc9176898bc9865c5451131862dc878e71265549b8f73bc43c146a18cdb1639c8b2aa59c3e86b992a290328e32c9d8e71b611246cbb08a1ae3bc738db08e1943c90a2ca9b94e17e4fcaa9132a642cab1a12342fcc30ea28a49c838e70a53dc1ae4697e2ac618b58a72da61461ab6594d931a9584d87794a62824e44877276214638813025c42248b5144ec3bc1ad2b14f44d650d21c43e97230c49c958d90ea5595531a3154d)
(br 132
(br 145
(k 0 0 0x0)
(br 164
(k 8 22 0x13b0bb1473646ba4e5c4998a9a5633c7b96d099b662a66d8b710d24e4ad4711b56c4ad7d19e3dd75051ca717e30c3e8851e46b8b718533c1e4f71565c4c50614bb10635cba92b12a3dc21cc526e2fd2723633c890c52e430a679533063dd6b0958ef2865bc3153b6944ecd91ee4dd5f040a4e9e99d2da5fcc28d72ee51c5b9870bb2a651c5f8c321eb989999e9397d3066a4b8895abe12754d8f0419de24e8395f1565b42ad2b27e2764498317563d1b0a3859a765284d0fa2e49f95f08ac6851d1b12b5bcb39832f63dca989d861a8e93893a7a5f449c9da9635c875942e6b286527a2554d)
(k 7 24 0x6f29459a7655c6c8b796e2a45f85d98631410e9d93f17e30c7314e0894ecc71274cc3dcab0772764cc35d4315231c5fa1615308118c9da1e29cb58ab2de1bc9f8bf28e31cc49260f74ac8793b20e5bc538bf31231ccb028d3b50c558bf1ae7384ec999de2fc558e72aa35c5b89319636ca98d323c57c44d5314e314878d90cb4ec739474dc21624c6cb4a4ec658a912a4dcb695331e39c254738cb0e631c9b8931925545c953654b4a9a9e91b)))
(br 170
(k 8 28 0x10f42c6b8b32ae39c7b8d9254468818c348c5bc43ca9a563062ad2320655c24d3b4cc0ab13628cb5a2641c878811ce998c30a2b28102558e71862ec38a663a843c950de4fcab90317e28c398b913b4cc4785b95635cc50918afa5639d33192548595334dc27e85863a1e5382550f0e62e46b91310f14e5d5232d6bb8a68c35e432439c85216224878d710321e4cd3b0ab2e4618a906a314ababa9e9811672cc4a91a21e5c95705cb2a5396927e246ba85cae211ac48648155746a4d090721612836952266c3891a8e2465ad0d1121566285d0950d4435790428b72045d9470ce1c46487930c16a8a0a7364648891f43654f0919b24ec649473428d8b5)
(br 62
(k 6 24 0xd492a084498f73120941a8db0f251c448c908d8ab33c738cb1463dc6188712621465514b885516a144c69852ba6b43a85d)
(br 167
(k 6 22 0x50c7395b28e24d2319ea2829d232be614365952ae9998935a5f4de969524959bd2d261421d9529650c998510c6246739ad2fa1d527133336c685f96a126a9891a7e2ca52d3b0d95e451d5d)
(br 158
(br 145
(k 8 19 0x779072c62cc958bb20628612a5f8ef15220c7998a2ba9f8b2a1610731c858858e60bf6e42690e49c5c93715612a31455a062062ac8593f5ac1268790311e234938859923a8878bb2ce4acb98c957c166879031ce25443cef08f22c699652fe57d3b29c20eb18315831b62763d84694e16e398d92a62e50f0b196662c930a740c49cbb13b34d331662dc458bf27e4a8a30ca29cb284a8b323c6385f9561563886719213b26c428cb2c624c598db08f22c58d3f2162aca5065a168989d90334cc3)
(k 8 27 0x10714d43caf8ef166216899371b23dc738d712b1634dc5b90b1865d45295f4acd097143c43d451e62867786594328a8386492b55c3dc8f1b2524818e74cc1ae9996b1ce30c818d91de5385385998b2ae50d1321631c739374ec2a44cd0b10719c63cbaade29658d6b0294a759435cb70a71167788f1cec38859034fc4ecf70f72fc29a5d50f2ca40d430bb21655d1349c2ae9394d2e25146193f1a658d790528b7a4e52c5396926e40c85a762e449d455742565e50b1a62fc73861d6543c43d8b0a7574b38ae9ae22647877a76102658b5a0e20e7b93751c3bcc39771ee51cb390b17735c739732be2a45f96b26e2664594311e1bc8193f2f257553))
(br 169
(k 3 4 0x1472fa8d93331a9396b)
(br 174
(k 6 23 0xf36544cca546cad9ab0a53dc428051a633da10a544d3b3522968585298927e918d92f25f45a89db1a5d4b8875)
(k 8 28 0x28a294739950ea50d472ce5d4779951563ccad92322634c8592b4ec3147116a618791122a428a3b9492e677a7628a2a5470aa246458a2ace24e89853a7e21e658919e62266b82cd453dc29c93ab619e859431a64acaba660c910e2ac898f31ce3dd4531e2fc879630c746ca19571a64ac858b527ea58a2ad224ebe851c48d0f1333cc30d13133325450ea2245a98d256af81869193f19e25614a9fa8ea2867952624be8bb9071ce2fc678f7216af8af8d92564cc858890ea5f5431ae13348d6313325689891851d6f594c28a39ce14e4497d0ea2a5271272d460d8d61c29c49d651ce30c4a9711e6bc814e33b4a2fcc088d94707e66c6d9872d22ac3cc51d2b2c6458b328611693879a1614e42ca5a465e449d1311b27632a3255f21e5249f92b2469982e8450c52f248ca55c5450a38d95149985d0cf42cd6852aca5c42ec859921e6bc842b0a10a388d330c5a8752fa6356b))))))))))))
(br 83
(k 0 0 0x0)
(br 64
(br 148
(br 132
(br 108
(k 6 19 0xe714621e5294f28e49c9b8d71661667b8a68b33bc3624a9652146788798e0675945996e1ce4684d0fa2fa82821)
(br 130
(k 5 17 0x1ee6ba6e5949f8c724e56d7d19e2ae858ef14750c6d91b1ce4ecae88d)
(br 90
(k 7 22 0x36d4b2a632a8698d2b64ec4ec65883a1a9f8c311e1ee5d82ce9f93336c618d31a54ecada1e176938c710d33cb68225071162ac6194b1262ece70b72b424c868872ce4ed470b30f759c7393b19e9b8918b6a0ea18838cb53423c4ad4319633cb389529a6c4c68ad1262cd1b)
(k 8 22 0x10b1660fe2dcf70652e5650a1b4a16c1d48516e23cbb0a213e4987d15203a8b61a53b1266381e92a23456814a7b93e0ea14a4488f1262764a9762a42ecb906194a5686da361de10a2cc418bb11e434f720e5b89193d26e2b4c713b21a59c3f8778f723630cb393f12eab90718e2b45c8a907b966529372b687b2a0ce2b43dd0d1664dca7852a8623c878510fe25627a8794d13e53c9b8caa0e224ce9232da30c8592a0d21945687f08a5481868693d26e22c2695b31650c448a918e48d9524c2ed1b0fa659a92cc2a8752ee53c9f93724e41c448c72be42c5c84989f89f2fa57ca193732cab28e29a5b88d1332b4d70d32764cccf11b1b643c658c32462dc4290d31a0f71264a90d2464dc8d93320e33c4495d2fa2a45cb2a234e7))))
(br 97
(k 8 23 0x91a7a2d43e8671e618ab189fa1a59c9d8a3079ac659a1e2c65d8a394f33c19ca516314f27687a4e30249c3c93d22c53c959a631c2cc2945998a33c458ad3bc10a28d0d1e623c3c88b0ce2dcb28a527a32c639b215a3bc918f350c34ab694f46c26c1de4f92b3149f93516a3524185d87a176a38a4a1e1272ec8f06296a678348c51f41762483d0ae28c5292727e6a485875254314778b71a52d47901d96f29439cbb0a519c3e8cf364276ca89f96a34c859355a507)
(br 158
(k 5 13 0x1ce4ec4ed0b07a5246598d15a1445989310750c6c965)
(br 153
(br 131
(k 7 21 0xcd93e5c83d08b2865286f0e72dc2e47d0a52ac5bd270cf10a3153b04298a3a81bca532c21632ca51ee33c3e9b20624685d92a17642c7b93b1961b4468b70a519e6948d8f73645587d06414a298b717f32c2287d156234490ab14408d5bcb71e448c698b1ade3dcb38658fa50c559272d433c6c887996294a9)
(k 8 28 0x13f1ae51c5489f1122dc628a31766548682a93e36461c8d17211a6b8a62a4328b198a18a4283dd0d1bc3dc5f4db1765a84ed0d11415aa786f16a12c5193f0b335d6519557414c5487312e214518ad08a2d45d94b2a64ec9f8f72950f0cb0ab58c6b9872963bc4ecbe957196a78d93cc0ef314b712b35c2b85c87a3645d8f328e23d4d14921e58c43cf716a5345699e27e2d43c94d1476042926d8cb1e611a5b94753c77a6e2faa186c9631161de2d4db1561527b8bb28655c79a4e0db434798d348c10f5349f8a6a6ebb814d6511659c14c4597d35c7b8b794a254ea8b18d31ee9a86c91aa789b8b1aa64fcc694b6946bc6f1b55741ee3b84b1466949f96343457d3b0f717636c46a86077314cf08513558c7b93b49d0b0f70cb58ce70b392318a5dcaf85b8f324623d0f53ca38b29ce5751b))
(br 90
(k 8 20 0x16512b1ee3149f1ee13e28d3736cad87b93759c2dcf312b25c34c8f1812ed0f09f4ec14b43cb389f1163cc5595f4aca494f39c55d4f13ea5895a7e5b4a49470b30bb13e7b8ab4ec56d5d0659ce9187394612b3dc9714f1664789f96e8687b91b50c1872ccb38f30fe534b594b28e4fc5d91b1ce5250f33c63820d0f11e93aae58c434891ce31c5d94311e1ce4ec9f0cb16d39ca312b2ac32c7f11b21e48cc505da1e678518cb0b7294559a621e0f4b190d4fc2a487a4e12a3c8a795b2c64ac48c3ca8e4dc9f8c521ad4a0e029e95b2a7b8caa0e8694d26a3cc569b526e4ed69)
(k 8 24 0x83836d0716687883a1635c9d8839ee46c5d9a958c2e5071ee124b48a906d1949f91b1b226e26e87810a7e46ca48733141e89f8f75942cc951571d4c68fa0a358ca694737a4d4c396531a5248db06172698cd8c50ce5ec82859a361a6919de23642c91a8606f1a633c9395d2964fcb189d9665a45489da16a783e9b232c498851462acd2a1a23610b2dc9a8f7276879231e639c6d84aa1a9589d858d3b4142950d1b22167989319613b42c6c8931662765d90d28e1767398313b2462e4939ee20e2ec27d2341442cf30db21ac68ad57428ca193b2c68d846d5d1ae364628ef1e63dcb28ad15d435491632163bd2b04f83bd1b52d6527e5741153511b2a473842a1a01098a8d8e719e4349bb2a0b29265c9432468282ab1a0a95949a87a1e663479039ca9314d90a90f720e50c63aa652882ad214a216d491a0ce39c2948549c2ec294d710e3dc638510fa39c6589313e3a82150b12746cad53c8b))))))
(br 154
(br 108
(k 8 27 0x44c1ce3c9862363795912b19c3f81fcc348c146528519ce46c7b8ef035842678931148285d0da34a3a95508189d98343c9596628c658d727e39c7b8869132ac828958ef21a8d86d65446cb32264ecad90b3164348da4e3dc9b8939ce12a558d7061a6665873a5648db109524e23c678970e709546cc30e748c1884a8861bc3397613435c8688f10e33c4989714619c89025452a66114339230d65d91a1866386b89b82cc7f43c898618c623c6b8b795621c8294a5548684d2dc14730ca793f13362cd7891a86529552ae0549b86d09aae83dca51de4cc9f95913e24ca18ab19e39c6383897608208859a3630c8188f09a554869160b707122c550d61dc4785b94616e828c712e1bcae8151662ac6184532410c29a11320cf31042953b27a40c4d8f715621c2688999e39c0856711435c8911e19ea1846c5189313e23c0a93f2869987a31c134c92aa434a9)
(br 158
(k 7 18 0x9da265cd330cb48c21665a5652422cbb10f39c42d030f70541150f2262ac4f9034cc9b9470a94fcab8d324c35c1e45d88d4cc5510712639d69163226cc8818c71de52442c930aa216658c910f39c0c5071a66186988388996e3c8d72ee5643393f0c349c16e49a4605417691889a56cc9491120de7b84925443c49d332161163d9491ee58cbb9590c32669d85c8aa2664a8d30ee39ccf)
(br 68
(k 8 20 0x8d8a1b621bc24caa90310e524a39072d44cd670d08624cc6b17f09243caa9475946b873a1a16a6d499a5625415a5d8cb1a625c6389b11a1165b87b814d2b2d648d0b29424cb905ba6642d5d0f71764a85d96ac083dd8113b15a4cca2a364dc8689511653c8299e2922b4594b513642cab9030929385a8b7028cb718eda8b5604088c09363dc1083d12e414649b11f4af96e5342d88713628c4f8e70e235c469650b742c818b290733c2885d0da134a9)
(k 8 22 0x1de46c898b31334ac604c30f25ac868899992ae1ee2ed2316551c5ac8788791b2c69995b4ac2cc2ccc71e42d45295d0f24cc27a4e21e6484cc9396a6781253325444c95ad23a8569567b8959ae3243e8ea2dc548c719e15227aca2e42a88d2ba2550b0c08d61ce548b30344ec55842c45a561de4ed1b13348c43cb191b1922ad0312a5a4752ba414176684b48ea42c638d70fa2dc6488d1722a5070939071d4cf09196a50c8190b2be2e5370b28529863a8b543433c24c9d95b2d427ccb11b4cc3c96914a42c6489508195a2a44ccf70d232cae8551351308c19e1634ac8992320e9986714a1865d861a7e332378658e724624cf70bb1961964fc9390344c618c71ce41c648cf22c32e248fa3ab6a15a30c4590d0fa2cc4b8f6156594524f70cb2941d55307524c86885a3628c594cf11b25624c678528b54cc85b4216ab48b711a2e4d3))))
(br 130
(k 6 21 0x1f5231ae43c0fa45a565644792726e5949d959156a28de2465983d3640bb514a546c088c09722365941f5452b26642163654519e1548b224042a295d534649550ea634628ad)
(br 132
(br 145
(k 0 0 0x0)
(br 164
(k 8 24 0x5285b0b2a0e3a88519633c6b8b289512729458d332da55ce709587b2da9389da360ec678d71728793f29a20e36c4b8ab10643c5995b11227c59975022634ef19639c24e1ce50c895940897d41cbb0895643e8635274349f96a0ef19e534a195f0b2976868ab0bb41d2727e3f82958b09f23c6587d12a35d850ef25621c55825d1b4ec638e71ae4985cd270f655cc18e73025a44a893847aca744ac8cf16eba95f33a614ae97d29a2e4f701aca528e39cc58d72964aca6a4e2ca7ba7a042976b292b13433c95a6e0b2a36838529de4dc5952b11b5d45588f10a5344a87d16633c658d71ee434d9)
(k 7 28 0x3babe2545288727e41cb59a5021da7306b2a1e31627d3b0a509a62cbfba23dc49852aca8793718659c7789f2d650c9995f27eca83255336450c6ba8e9594d11e39cc49590d90c710f2b262cbb1ac62cc195f1b2a386388e176479130ef01b4ecb318f1722a54d0b71b685859aae2660ee858d935c2963dc56d0f1ce9d95f1524ccab89da16ba8b293b1b22cccf49c13b43c7ba5651c8594d2de39c549892b2aaa7a6145a91b)))
(br 62
(k 5 21 0x19eb28cb1a635cb196d2ba564c295520e3cc878930a944cd686b8c91743652b1ee63428c89)
(br 170
(k 7 23 0x9daba58c4693f2b22e4c08a92d255cc38959071e650d6330661ca686caee2569d8493025a4ab91365461d0b0c5574679860bb2345c90f1232545482d112a283068790713f44d950ba5f460c7515d55c42d2b061a26a687b9526053309546ca78b5)
(br 90
(k 3 2 0x315435a527)
(br 167
(k 5 17 0x1472562dd7f31242c57c77514a19690a1897594ca8a549c1e8a299214ac68752a62be9d959)
(br 34
(k 8 23 0x13d0ad9862fa998a49995949b94d20618a4cc6c8cf1523250710d3dc798999631e622ca684293b29a3cc7bb1e4fcb68e72ae66422d0326e54d9513329a89a4e3146c84aa663cc559031ae2e45493b2269e85c8850ea2b5650ad22c4f4a5061a7a5ac7792754c4f5471275152b06c8754f4558b18f719651c6bce727e55d3318e2ec459371450fe57c2888730e1d4cc8f71928382ed3d1e689a4606d8559ae998939e621c21c6298640c21e9392b4ec15630d652d6a686656533d3d0629863a8d942c4ccd889532a4ac6487546c3521ee4cd9544c4fc85a0e33c515a10a3a0e62891a060c548c9399930e4dc4398915a42c5294743c14a91aa643421e9e89a46cbe87529aae985)
(br 134
(k 7 17 0xca15222533186214ac855048d332669191b12c46c772d21e667a8a51c085592a6628a486189da6642cb19532be186ac98a51c14a4e12a1e82a9922ea3158d13b2665f491975226324268850cf6542a95331aae85282919225475)
(br 97
(k 7 21 0x29a899b24eca69771b65aca995f33651d430d915a958c909718e2b4338e72ec17652a0e25621e9394d18e41d0b087a1650c43d132b231c4ccbb29a33d8b10f15921e33c8194d49d6710f09da66898c923c12a9386552b04a89749c5da9a54cae93328e87883956628598a50a51e4008ca8620528d63a946146498b71920bb6c4ad1071763bc6494509b314510628f29d8d90312ad230dc8ea24e528d919e31569)
(k 8 27 0xd724610748cbf98a0a94eccf1272cc4ac40c569ae29435c9327652473883b1615224c7999619e598ef0cb0ea1ee35a262562263150736442d695ac2d2939730ef48c8995f50c44c1d50723c2de6b835d3b21e9383ca4624644d0713b22654883a9239c4fd0307955ca1844ca2a564ec3dd272b24fc918ab97712b5fd071ce246778ab99e4587b861d951e63d8d735e2ec8180d1a624a16a2a5622cc68f32065d4e59b712768c7789ba0e58c4986ba2639c60cd78c52c65dc5ed0f2de9d88188196632c85a4610f6c4baa922c6a9854887814a1695a7e13b294a29132d622c7b95327eae8548a194a33cac8c510b41d5707b86242ca693f2ae524ac8a6a5633ca18b734c1ec7988f19636c4f8a51a654c919070b742c40d130a52ac5d89229822d0706f0532dc5d92b43c6a55d15655c898c936533))))))))))))
(br 132
(k 8 25 0xbd88981fcad8e6878bb27e26e778b29721ee5596b4ac5f8c317b33c34c8f28e31c739590c72762cc2ec8f1864ac8990b0ab2165c856d3b2b251c958b910ae88d91591b651c9510b4dc152b294b26e5a4c69632f63644690f112a6a4e9e9230db0ee35c2acf736c3d87515a35c5fa5613b4acc91962469b86d9de234214c309b96511a1d4aa8bf16630c47a1e498e70594ab3dd1305291323c48d0551c20e9193731c2b4468731a62aca795518667811e398c7594ae96d2aa2b4628952ec2be939831566c4998792b29e842849cc515631cd69131ce52a1a9c91b)
(br 97
(k 7 31 0x2943148592343c8388715e3cc93903226a2843c796541e48f4f449ccf12b4d45197918e2ac8d90d0832ec13339cbe9391362cc236899e65642ad3d09b48c858cb12b40c5149ea0e4a9651920b42e9b208b4d49390b17e634b69650bb324ae95919e41c778c727a3a815e9a843cab92a4ac798ea40c6390727a1e4d9192574169452ca175550c51351ce2fc6797d2b251c478c70de0b42e90736464a9a18a3e9050cf2b426919)
(br 153
(br 140
(k 3 4 0x514890ea634294a9)
(br 134
(k 7 23 0x3241d44995e6c8b309755c959231969a835c9592a2ec9398d20e48c6495634c48cf32ca1941563dc7993f4d48d9231de32c3c98d1a65295d17131426c49814d1335c46c11e548ca6784d9ee3cc3bd230534ac60c8399618a3649507925669a8a1120f234c4d90b294db1831761a4659231e61246d8a52564a957062ca84aafa1762ac8397128e48cbeb4a574c298d2ca3144518528a4287d)
(k 8 21 0x15e39c658a51e62b444c651452bc568db44c2bcab0c922cb1a761e653d592be15e41d5318a1ce2ec55a46226a183245d8ab41c14c9b87311e878195271562a50b0cf18b4ec8193f44c44c81aae9e81948934c44c85873a4634c48cf32aa324b91a50755946495553449c738db27253ca28558c942c43c5d1651f4818f314a51d2b23610b2ac2ac839631e653c7b93d286156aab0620ed78af8f74ac42d5710b54c918e7095a26778448a2a4623c678d915a49d0f0a2a1e48c8593f28e19e51cdb2ee3cc65844a0e39c33ca18959ceb18c5864a0e1f4738b34ec1b2959072863a87b8cf55d1b0678ad256228f31ae5d43f8892e535)))
(br 69
(k 8 26 0x4e48997233c9f9471122344d8ad1462ec559e632c699031ae23644cef1355342ec67a4e1262069187b8b942c6794d2365e4c9055a2640d3d09e9ee2368589ea726d86d89aa3635c224bb21623448d131b24ad071ce18a114be84a9ce574ac87508912a1f5352f226a6d87399e0d95145792b19639c6da362ac42a1a15a2ec5c88d1928c86c90b19640c33c6c8c520e82818c18a465590d091a1a7387784dcc91ecb694f27e3061ed0507b41c66c5d8971951b079889a4e414f74e446c272aa92313528e595453dcb19271652e4414c50f332c5548d10d2ec4d50307ba6aa68398899e69e891a0e1ae3dd0b4ac434839131566d8919a61122a42b44d4656b)
(k 7 25 0x18f2a4af19624cc18752ae4e4365050aa214c6847a2615e3e90f0cf42c33cb92361722b4ab95907d4d483a0a51c40d4349c49ca52aa39c51c93276a786b8cf3bc53c1b2a7a6a1269ca460638de112828b953d4d0f71352a44dcdb31a9584d5132ec12a34c9f95931a24c42955276294ae8a3272176918de2ad0d0a7a722ac5c9032b25e48d94d07d41cc50892ea614528bb246192a29a12568c93d))))))))
(br 184
(br 148
(k 0 0 0x0)
(br 132
(k 8 35 0x5741ae286b7a2656c678db5942ad0715d6445cd4d29e126b6947095956be8e70c543c4bc6d96531c674b692b2fa53cc285515a2344ab1a18e7789795d20a4ac569231342de7b99f2fe53c6b8ef31a5f4998996142ca879051966d8c922e958e718e0214c55944c89515a56cc6b0a414498e748c3152f0bea5e6795d28e53553031c991863bc6986995e22e658b33142945792a28ca38cf1ce1f464885434434979ad2de31cae92332239c6594d166214468ad12a414751851ce534be92f22e644b688f21a5da7242c309791b22e48d955)
(br 72
(br 140
(k 8 34 0x2f201358519e43c4aa6636c2ad055f4ba82d16a1d55927a2f2cc82693d2ea414650f71ce4f49984d28e67447b6a6045ac6d9172b244c738b52fa30a0ca9e94f2262d57921e2eca399613d116ac98d36a44c1357d176818ac86103a8bb20632c428971ae34c498a74cd3d13d5b4a3a760cb1b634d6f2a63dcab8e72fa9183280ecdb316324c89855d42eca5126564e698d4f4e88169ae174d694333a999810bf134234853aa5b43e8b534a414bea9230a12a056d2f2c6a48a4aae48c518b7a9e65425ccb5d4b98e71d44298528ec694336a5750d14d27a2d49184d04fc5a9751a6c6a66ac8f70ca5c81b62e58d4ecb186b2665fcb987d2ce6744ed0d2fa35eae85da2657c56d5338a29ea396d0a68c2c284ed85214634a49ee0754bcaea0a2eaa18daaf26545292346c51c2362ac4f9ee2549196b13230c538daa8e6943e8ea614b78a39721349999514a4352b)
(br 134
(br 172
(k 4 12 0x167515492465d44a8b52fa6545294310f1d4ae939)
(br 170
(k 6 23 0x2ac5d8f716a50c438b32de5b45f8ea714a79132b642c051a66b99070d20ea658c917e2e8351ce2ac168b55e451cb69773649192b172654be965)
(br 174
(k 5 11 0x14544d1335c8b88ba869985fd6548cb695b2ea5f45a875)
(br 137
(k 6 21 0x618ab0726a4428998990e2b28bf09a4e4979c106a25e3dc236b99572a65d9175e443d230f717653c3dc7f06142c4b8bf39a0d44c882093174b95147357512a634be875)
(br 90
(k 5 16 0x4d5f51b1474ecd296338a2e4da9c1634c296d2f26549190b)
(br 58
(k 6 29 0xa7286c384d89f52c45d1766d1b32ed887d31a998850d92544cca51566444cc55ae6236ce855ada09b20e56ca3a7635cbb96d0fa55cb994f14a7389917e57c9ca92296d488baf21c48592b246714da995)
(k 8 28 0x1c4c326c5c8931ce1a44587717e04c8ba7b814a1c8511753314e39d7907a12627c7d02f2998b314e2fc61294351792e6858619b20bf294878d94ac5242d12b1b2328a5861302caa8a05393313319473af250c24d3b29210a958ab06aa289a0c3194528b948cd683089d97624c7b8919492cc4ccab17e0c226619a560a4a66498871561dc6492b1171a94cc1080a56c47ba7652cafa36a485118453c51d0f2bebc87d2463288bab626638248c65604324a48ab2761dc288a50144cd0b0a297946c8792b0421a4d89b22e446c46d632be62ca782ed0f27622ea482cc5ca2e54c6c90b50c4cd5f29e30e45db112b6a443d7914f5cd450d348c851230b951d99594be8145653221c4978213421a4be8798db2fa6a49592325e1bc4f8593422e9cd5d45142929992f184be92b2b65d49190b1b24a8b28b991b2969995f28e3dd8d0a294936539)))))))
(br 156
(br 85
(k 7 30 0x32c1943dc6530e22c6ca8a4fcaca7a132568d702228ae695d0fa27a1c83889a1b21a8a292a2923a90745c1f59116a1b158d051b61ee3cd5b2fa08b9ee1b23dd331c4575911321766187d44c3dc8993b2ae1d445d6527e2d4cf0931ee50ce7)
(k 8 27 0xa485244cca56c4838d71b29e8738a525e2c94711724626cb19131aeb280f31b6959b519659c6b8e715241c89923595b11345247d0498d91c426aba2a618f45c45c53872a28c91863ccaf8a32266ca5622636c591056344a8a51171454ccce9af2be53d0713307b9331c58548c515cd132246ae96d0998e24fc678a71ae5cc30aa48999231c454c1c52312635cb1aca0e26cb620b31c5cd08ba924c89529a9e8515172262b4c685909a30a82a5e15d3657d1cc6840652ec548bf09a29d4557430c7d13220845c52913594518ea0d9414519a127a264528aca46255911072b65a8268648f722e2943e8a294e4145a96d0b533d6518d116a489ea5e0f71c4b68ea27a3bc41c82a8a6c899889a8abe8ac91329e5b4cc97d6448f))
(br 90
(k 0 0 0x0)
(br 158
(br 145
(k 8 26 0x2ca428194a70592767b8164439632cc5d9b226c548bf5141a639a161dec886cace08316429c731323cc6d8ad176645032aa0a294e1aca52aa3243f93b29c8193f1361ac20e40ca75bc3f8991922a451aca69ccc95308baca5d8bf23c0ef10e29c7b8676547317e28a478852a6144859913324a82945485f91aa290324c3643dc7307f28a4988f21625445d3b2aa08840c8f1d43dc2944984d0651fc819072aa265451041c4478a732c4cc5bcf713323c9f83897e2d6b186590e1b24f865a264bcab0ef26662c838592ce4ec13266c498538b2699330c65cc478ef087324850b327c50cb397e0b4b9)
(br 149
(k 7 23 0x1264cc132b28b2a7629c469870c32a65295f25e5344ccb90ea8785ca8e22c4cd1310f1962920ca49ace594dc8c916635cc38878c252a8a1d4a69910932ac595992b614e324658a292644c9dade14b24cb90c931e62ca490f1725b55f0611452e5470a59eeb9a2e2be216a2ad622e10a3bc13e3bd952344c96f20e2fc1693f186a28d92060c344d4b07543c1ccdb09951d55)
(br 151
(k 8 21 0x1171a621e819a6538db2b635c77856a0e206d588babe1e65e4d908d2064ed13087a767b813e87903514c38db11744d8f059a663643dd3b2a640d73046a7644c81a1627e27e206aa93b1765d4514d345c56cf72ac1172fcd315a0deb198b1eea78514699750f7184bda1e3bc5f93f20e2b45595f2d653d49042a8a3dc2eca70a72cc1c85929a276aa85cc9d80d08246a161840615541094f2c60ab2a144ba82d2e451424d0f1b251c8997515223c5685694a36c99)
(k 8 22 0x5948393f2c636c2e56b0a957c33d4f0f73bc4ed6f0d3276778a52be594618b792629c64883b4e0ca6b8328cb1e42948f5142ca55b222f29f8a187b8e240c569791bc35c5d8a59ee33c2590b1771bca696b126a98b28b31ee3bc568cf0d34ec548bb29a264618c913b54c22d035543648189d8cb15a30ca696f555590d32aa1568187ba9222caf9721165646b93f5cd171451ee0cf214b91ae28a658a30372a62065285331e22e698931721ee3096609b45c5998b1ae29c4a97314a524bb1b658d0f))))
(k 8 23 0x8ba2ec5a36246cb852b525bc698db1ee51c8595741c6497327e35c598bf0615b414eab86b8f32462acd904fa2e26c1a4672062156506b8f71ced08d313e36c599995542aad089a1ce365950bf29239c779860c21fc9f8b307b8c20c2c5a1e59c85a6695839c35cf74ac379331de2aa91a5e0a497f5952b0f745ca18cf28e23c9797d38a624ca885a46152aaa9e06d9260e4738c35941ee8b89f11e5348d9652be59c9794f107174378a5365b513301aaaa6c94f13e294598bb071134da9650b22e513))))))
(br 140
(k 7 25 0x114329662ac294c7172308ad0322ea549594f45c9763dc4edbd13d5746597333a5e4abaa608534c52b2a5f42a56d0a92548684a8a51e42946194f6646354713d332679a50791528282653d5a429e5d8f7132a684145d93b4bc4a98546c1d52b)
(br 156
(br 145
(k 7 28 0x514286a28a2a8a1ccc596f1562b45488d4f4739ee32c779670ea27aaca2e1f42bcc30a28ef45d3308b8ab2d628c61a7a36cc70e72865d8778bb58c0e62ac618c71968b85f51750cd914522e828b1ab60ab45d3b0619b212a23caf192146468629522b4364bb1332ac4cc9d8db3dd070930fa1e67789b30e5ac568650cd9ee598a304c9364ec6c8b31466395707b98a558578519b28388bace17e698db0d91166584c8d930c45cbb0d941513)
(br 149
(k 8 24 0x26652d33146a2857a1e4bcb698d3226743a8618f34f43cca50a534c1b2399ce21ead8528899330cb17e8b8d31663987518a7b89e96536c5148ba0e1171cc798db186295050992662965bc35ccb0a557c598c91430d65fa2e34c1a68ba0e1326d88b9864fcab0899173157d0b28b29b2415853226343a95b145744cc8a2ada41c7d0d319622e558b30a530a21c7392f36a57c6d95e14a3a86c9861344287d02d099175451928686488b8d92ae5349d907514438ab33a5b4be84d31a1d48696518a2b44a94f1b630cbb)
(k 8 31 0x2cac2ab262c5d9471ae4ec614d929a574dc96315a55cbf97d14b08b23c59d451a6574ab85da7689860c779972fe534ae95745d9b2be30a45c6b94320eb98b9b3a2fac887390f15a65c6b93b2fe57ccd9912c655cce97d54c5bd5b14553c45c43d331565b4839572c652c9d8d31b656c1b2a28d327655d131ae1f4be99d4bc53cc716d2cac686ca1a3764f4750c2a7a0ca2de9e82a5c545c575072ae99899b7a15d4bd5313d684c6897afa6643dc45d3d6444cd9d13b0ca33ca9a1a09713244d331664f42fa6c90a2a44f50f29a1f5670658d345db511331651cc69b51ae58caf99d2e6515650ab1134f56d16b06510d34d3333259461ab604b20e8b8a2a7a5ccac8a32dea1844d5d21e5f8515132d2276678e720e2ec6c9530ae6d41ed1753c27aae94f11345cc731432c2a46c8b78a9ab697a266d434c8ba1e25e7b855a8651505)))
(br 162
(br 130
(k 7 23 0x26616343c7996f14f51c3fa5e3b6b28b5a8618e858a78ce1b22bd171a629465af222c61a264ac4bcf727e1529181164cc7385918e468b3364648b905ca2622cba93f0b9266958c211b24645ca18b3234f70613bc61aaa08986124caa9592ca1fca390b10e25c4589b5e44d)
(br 74
(k 7 26 0xb31864cc4287b8b22ecaa8cf11e11ea390d2568b95521a3dca1873a5e1bc4347709b2fc518a911e33c4f5131660ce658958cf3bc33d0b36415e8b86c9665cc9d86c9de39cbc95721615e39c77a5e22e6184c97e33c5d8a93cc364958e711333c438511326b86e4498e65e4549471b9166478650d22fc4cc4298619e858bb43c3623c96925e0e4208531320f23098a25642cba96d2aa43c799833626e4da94746cbe94d)
(br 66
(k 8 23 0x9e2d2698cf2e6116324679071ce2d25591a1723250b10b5942cc2e4bb0b93dc678de28c6646994a32c1de5990321634c658f345c4187f1cec18a315609333c7388795e1065587f146324858972e45da6622e39c8194715e4fc519730af22c4fd0b0af3bc65a561e64ac06124d7938261445032564185232d229428a1a19e45cd90a52665e51b12f10b594839c90fe51c438192d228c4b9991f4324c3026825c6521e20c5d94715e9e97906925625cbc94715e1f42693b382898e713d14467aca534c5)
(br 62
(k 4 9 0x1726c9332bc24cab1665a43652b0fe1b23c8c9)
(br 82
(k 8 29 0x9183ca663dc338498ef1ce34c658a31731a63bc918cb4cc5587b13323c2cc9b09920c3104a18a6185983228eb485785f967126598591061888b98a1ee4b86290e2bc2cc7f0c514c378990d63c82bd3323c25621e4ad33314a90f31ee34c739561860c445c9941c43ca198e2662667386b0fe30cc903c9960e748d332f65ad4f4f40628b8ef2c651c16b2be9ea2e7b88b9524fc43c869471e640c898d70ef64d330b9a4635c9f94732eae81948788f4f46393f30c27a918f31ae4ad4f12b0f726454a0e25627a999b12ca64c819921731e5576e4ea84f4930bf2642acc719634c314c30723485f5175e445c35c8b8579ce999572561661e44d8c724641cf713d18e51c6b8d312e2bc3153326439c818fe7552f13315e30d1b12b26630cbb)
(br 50
(k 6 14 0x156172958bb11e28c3248b8b94cc4f432d331764ec8b13d22e3bc7386f1ee4cd231ae58cc94cc4b8f32562ec7b8cb12b36416a7a59833ca93148d8c3)
(br 26
(k 6 23 0x4520e2cc2c95910644c8190b21e22e7984699e19ec19470931561a43d9920be1c86f4f4ab96d29a1748d8c3)
(br 18
(k 7 25 0x10b24c738ab3dcb918e33c24cbb0e722e648af0cf18e5485caf21eeb38649731de33cb39332da5946c9661653d0959671b22ecc394f08e5e53d51c2665c8720cf0af24c5d8ab25651c9196d0b29e8a94bc2346f114114c32fa5342e91b)
(k 8 25 0x2e4918a327e3bcb38d6264bc96717e2ccb98c31467987b92b16630d1310758c1262592342c67849861a4634c7b8b92f22bc24c8f2ce2cc3c90611739c7790711e42c679520772643dc6395e32c548e712f33d0f0830a943c8bab20ab2e42c8c318e172478722464ec45d6725e33d470559b228c8590f2ec2a4c50739721726781d07a0b4b28bb1b228c548ab2da30c4c8de0ab4ac44ccf2f2364979592460f7264a390f10e23cb291729e25cc716b30c2ac9b0629865184ac9993248c2d8931b4698cb0a38bc9262286f2b20e46195e2ec59a1a1520930c43581e53323c33c4986b25c6c8e70612ec5191a594348ab1866481ce43c9320e4ac2e5472464c8ef12e34c618a31962cc378bb0723251b)))))))))
(br 130
(k 0 0 0x0)
(br 141
(k 0 0 0x0)
(br 158
(br 145
(k 8 19 0x991722acb587782cc8f5bc34cab1b22fc658e745c1362bd1717e39c8b0c50991522fcb953c314558b927639c65a0e0751923656f30c5992b30e214325653dc6d84ca060f2619670c539c39d4b1074cc6582565f956192778e71966caa62ca1325c8d90a9903314499ce1727b875156b183cc851653243a8a315a254528db0c511e818959565b4b1864a2630cbb0ab19651c2150742c16d5744ec7515e4c84ca9e15624c8794f2e65649da2e39c2acaa8b31268184c8db59c22d0b18613b324518ad2ce58c2e48b1865d845ca932cc7)
(br 204
(k 6 20 0xc729a34c468990ea19447a2e5e4b188ba9e32c5543aa0618e85842c991b26cc6d963192564ab042a9e5c8c52ca22c54cc3)
(k 8 23 0xa78f743d333142cc6d913324e882a4612c66e4d8b6a30c14a998c936a3c88b0a3aea1b4269321325683dc738db1a614cb49031569791a0558bb2d24788991731c56aea32c750a93641b29782653323c5592a22e4280f64ccb6822325d105a0ea184548ad1921e4d78c7176528850c512a69b2a27621424c309591922b4468191529997220618a2ea6c443ccb34e5bc6995f45c5cd6329e1724bcb195f22e324418ad3062be5597344d332d229e63b0a103314a988b98e2662b43c9532144cc950a932d0b08b8a90f69999512f5744bc7507331cac8b90995a44bd4f5541728b97f2ce53c8396f1e639c6d95f1a658c879b52162baa9aca18d5b43cc698af25e43c77a2636c43d631331ee5a46d96321eb78528b18db2f65bc569691e63bc9d8e642cc31135aca390316b4fd2b)))
(k 0 0 0x0))))))))))
(br 72
(br 192
(br 140
(k 7 23 0x4783a956baa6619d7921a11248cf70d34ec2549db1a0a52257d0afa6e5f5471471ab5f50511728e52c659032865bcab95b0ce176214698db32a0b4548bf12a35d3320e40c919470ee28c3093719222c8d88b8db3dc5494a08b9765291b10a21d792244cc4d08d8c22943520aa288d97d2ba2fac685747522640cdc9952362357912a112da96d0c219ccf04cc5d92b0ba2b5c917246c890894dc598c92c6694a998911a41549)
(br 156
(br 108
(k 7 19 0x1334dcc89492f655c3f89717623e8797d11f5bc2ad530458a94dcbd9571566448f96f12e43d170ab48c44c4142948f2cc538cb15617e4c9ee13208289ac61133bc658f324633c9f12a39c468a513232c8389b1e67b8ad08b2ec22cc313747c558e616345cbe94520a14a4588b9ee322898c31171567387b8a543c8f8ca1ee5f4aa8514c31f50d)
(br 164
(k 6 16 0x5da8a95912634be8c31562d4b190d29e5b4a684483dd5323eb1837abe5dc24b425b4878db1d4c494506199f30635c9597d47d355549b905)
(k 8 23 0x7d5545549992321e34c9d869ac651cb502a0f7594679532fa51c9a96b29e828414595645641644c8265132b258cb51922ac82aca6458533a2aa868164b53522143e8ab1921a8498caaa92b17e41ca78db20a2ec7b92339a58c4c865166564b6833d6522612e4dd1f11f6348789187334c5b547176156594aa94f04ca2653d370be2945d9cd3dc13524c6d9532b65ace68a522e2edb5434410b523cd88ea10d1334d4ce8ead09450b29765f45194719e2a49a94f2aa2142fc8f94e2542cad8a8a176868b295a16322648c83a6e47c19ccf0a99a65d85da1a5a8aa97d3dc4cdcd054d856c41d4b523e22e4cd0d1462a419e8b97e2b45149a96529448c5951f32422e8f90e13345c8fad62b61f4b291f4ada1053a2e434678c90d319e434a397647c1d4f763489)))
(br 130
(k 7 32 0x28a5f48788f0aba6a33caf8f714e674d695b0fa5b48b94f2fa8d8b1ade4ad1b1ae236b39832b22367b88b12b5ccbe95b2ee14e4ad5f2da2564cd17099a56b588dabad088f88f97e5f4ac96f06f3dc3e91754c29e9a88f93b46d3706112b514ef0bb11f6854713534d492ca08f83a8c24dcbe88128a2ac468d71329a84110a1f4d920e574c29d93822e4b6917534da90b32244cc6923)
(br 154
(br 164
(k 8 28 0x1ad185a109f186958c21a4ba97d26e19c378cf13e2acb587747c0684348f90720495192236468bf11f1f45685551f28a46c5687d20e2681a8679362b48193730a06ab997717e35c83af206aac8990d90d9256163364ef1333dc679470a3ac69ba3640c30c2fd1b1634cc2fc8b1a13dc81a3e1ee684b5b9226e26e87aee1a540c99ab223643d0705faa6434d71d422c538725752f2554c297d46c0b52b01a1f4a28611722b489099ac60d93bc598bf1864ad1b1565f4365371ae0c26c44593740c17e8da8e28e2ed0716335a868309321126994a0f747c4790d11633c779071a652c9b945172a786586592b17623ea78d0a76878ab1b626e81887a8e20667907099a064dce49471025f48b1a652cb5)
(br 149
(k 0 0 0x0)
(br 26
(k 7 24 0x2e62c652cae86ca8a51c33c559ee26e56a362366186c8e73cc3650b0bb53c29c738f332c32c89a0e1ce51c87a065642ba8d9372de5ac3cc678c343c81889a6642c81aaa54ca39331ce694ca9432ce28651cc9aea3dc39d6b58c3dcae94f5dc29e3a9751eea6842c65a6e5bc9989baa653c2fcb91ee435591331861e64595a31654c43c55ac621e868a78ce5bc2fcf70aaac651d1b11b216569b22fe2baaa867a1e83a3e085a068d9a6bc841)
(br 74
(k 6 21 0xa50f439c9985f91630ca78671d4144ad1ee0743488d85f95635c338cf14a308248b28f80a244a3e4342c8f732c26630c3d365790998d921e055950fa1452311f084435a915964440841)
(k 8 29 0x5d45e414c8b2ac879a90a762c3f8ab20e5bd791ce184b90b96444b8a30ae19d1f0bc916478458b955ca5848c9dade57cb594729629e3996335242cda88f95750cf71a622623e81854d1f41c2acf72162c6918d34cc36481010f58c3a873134738d915323d79082172d4897146614ab819cb513e2c6219128f9070ab3dc528d36640ea2066788f47c4b8d31b60fa558f710341c59ce746cbe830a8a2c62e42268f96a1932fe89aaa39ca588987394aa195924620447cc8a762266b891a9e41cbe9453bc2ba8186c82cc8991b5751f16333ca58ef1b62d446cf71a642d7920e31646c7b8b320e36d0f0821165c8c2a46206a7a6e16507715f3cc5aa3e34c44cdb0878ea3cccb20e0ea7385a89b2be3dc698a7152448898f320e29cd726e09a6c8a9ab242d7911f48c47d3b163294a185590719639c7ba961c947c6caae2665c88da8a1050d)))))
(k 8 31 0x45c45d371462e44cd7f10e1964ccf306a55cca8e72e621ea988ba92254a195f10b56545246045a8a594ad94330a2ac839572e648d3321653cb68872b23dcbb16a2ea8f87508923653c8f8b52ea2b230c738f31b6574648ea614da869b1a44cb29232169d82fe9d8852b6684ce98d2bed68b594a50c9b9772b2575630185a10d923e6194629c34d1b1562cc8789b2e69d96f2b2d08db1d4a2a925f43dd771452baaf847c7b8d915d0d4738db28a5f5490b4a79c537242c4cc3aaf2654919132caaa92b)))))
(br 140
(br 134
(k 1 0 0x159)
(br 158
(k 7 23 0x37a24847c751ae48c1ad1f1325e46195d29255c750ca50c1d50727644cab09d956c489da4e11f2ec658d731a0e4c58ad21e2926491e0eacc835cab13234c898c91b6a6aea0ab13e324ca8c32145388b09a26416b0a0ef48c7b8c307b91732c448a702cb2a56899186998b19332ec2c635cab21e41c7788f19226454cbf16311e1042c87914e61a3e246cc94a1ee264b9)
(k 8 34 0x36a8d9530d89431d45387d10ab194f07549c4a8b50ba286379595346490332a294c2a3e5f4e480ea6554d153294bea3e2245daf221e3dc8f11f11f11b40d3f30a44ccf058c5aaba6c4c38f738a43cc69bd5e5330b597d20a5dc89959534e489331e5cc6595729e6346353327ead8296a6a3e414c295d14a2ed6d24602246b8d329eda97616b2a6225b533cac8db11b24c53864b9215695a9a4cc52a7608fa7e56c5d8cf1eed290f3365fcab94f31a48c12505296b7818f724be91e1271b6a69892a62b4bea36174b18c92254905d90322634d0516a48c2897205bd7f2fa1e44595b0ea2ec7b94f0fa5e4a5949635590c6a762ac64aea714cc95332a6d44d)))
(br 156
(k 8 24 0xb18bb019c79a3e1de3c91320ab78bb12334c4591e11e5345296d2aa27654c7d1327b8898898bb1a641d1723e67816d6f3165f44cc8b12b20a48c538f323e7b93f364294614a78752baa9a7a08b47caf9530ce4fc938b7953266798db1ce3dc919592da26626d550f70d90ea8b9271e639c5297d23e9589585fa3e9a81d49397d4ad4908511f1a64fc7b9051d47396d292665070619771c4aa84129258c9f80d1631d4e29b539a10a4c8c2a5649d3d2ac16ac68a9b4221cb527e55ca595f14629cc687138a3dc6c94913b0ef25613e4d90f0ce365a120e2666d873a6a3dc4d48b95d2fd5535a3a89aab20f70e42eb0a0a23281d495aaa2d4be92a17e254389c514e3dcc69592950d)
(br 164
(br 130
(k 4 4 0x29e4ec5d8ad08d8ea265a1)
(br 134
(br 95
(k 4 9 0xa35645c8d72be54c5d8d32ee27e45d27)
(k 8 26 0x15d07d1ab1d55d1365ecb78f74ecceb4220e2e88bb1611b1d4559832babc864a7e5f4d49772e6194939ad2b2176266938479966b9666c8990d92ac30e8394e2663b85acbb1342ecdb4ec1566ca7e57c45c83943266a9841d335dc2866cab20d32ec7f0879734cc930b31560a76c44d8f3392694659534ec4c9ee0d70ca3dd070fa2a6658b347c2645d85d2e45cc41cc3053ac634cbb0a736c2ad3f1266a42be5397926624ca98559ae0446c8cb1661bc3e84987b9174cd731d469555099ae657c4387f1de47c3b8a72e4390650c90ea838ab0bb5cc41cd32956513b2ee41cd69272b24a854c9d9b93166a4ac91f20eaa97713350cb98a524e5a8c681d5631b122e1076c48ba1e0b365d1f4ec45d7904d1173dc338a303ba2e29c6523e9386c9322e56506a55454cb53a25f44aaea1a6083a1e52c4cb62b2879a665ecab9552fa1b121e21c6189a5e575179684d48acb7a5cd35))
(k 8 24 0xb785ccab2d65bd3313b4acab899ab22ca8794f45c30a958db1de53c65abe2ea35c7ba3e58c5d54d0c314b2568b8408951720d40d12b14f45c990de22cc697311757d5312714f27636d4b21e838478938ce22c49cab0ab2a69d855ac6117594a988b2e449d4d13b4ac69a0621e324afa3e8d93d2ae52c57cb394d54c4f4b312714b46cab95f2d6778b7a8623e4f483af215347d7712712746d0311b0ab47d8b10f0bb46c539bd1a63dc49d772d6958878ab35c21ea9ab2047cf32065a8ab12a6f4a18c346c49d0718b56449d3d2ee11f1ee9d8bb1a6878d723c61c999732fe66c3dc799733365fd531de4ac6994b53c20e43c959851ae5649d9ad05d5943902a264458b2893a3e5646b89a6848193d10f1a6d29729a88d8b51bd47c5bd592aeaa823d1f1023dc1a8ab34246d7d)))
(br 149
(k 0 0 0x0)
(br 130
(k 3 3 0x1ee5bcaa995)
(br 154
(k 8 20 0x2e60e2918e72962b639c1a683883a7e558f75bc47d4f045a3ea1830c713bc56cc385d16421e3a91253c6195b1762ad1f2e661ca583dd1f22c47d331a611e32c1c4ab48d53065a3e23e1348f0a52ac6984782a1f503019e479128f96a02d1645d8a98ea0cb1d4ab0620543e83eb422d47790221e10f296d8a4e0d4bd93f2ae2d4dea1a103594b90b526635caa9431964f4a7846c44d3f15a65c798d721e67a0619e1268d88717e41c7514e0f729e99a16654ac844d3f17754c29c8f2fe2ec2ed071ee16b54c33a1e07219c2acac8f32ee5bc4d1763bc9e97234a868cf8bf1ee156b98cb2068d85d8ef1872de2e4f333656c3dcab21aba85d8a53322fca78b920643c33c79a7e6ba3e2a60e6a788daee30e558751de35c8694b206738bf89f8f719e3bc5f8799ce5fcc3a3e20633d071131ce6b94b0b943c39cd894b435275e45d495)
(br 141
(k 0 0 0x0)
(br 90
(k 0 0 0x0)
(br 190
(k 0 0 0x0)
(br 158
(br 169
(k 7 26 0x47c0a2459332ac594b9186116b186f29e31e3dc9fabe0b947d070559165cd0b30e23e23e2ac853165dc858d912aaa85ca1e36c698879330ea2cc87aaa26c548b92062546ca2e2aab19850ca7345280d3321a6d895d0851b247c5f9030ab32d230f74ecab8528f75cd591231ee15940c778ac9e62ec8794b2ea1e51f11f4ec2ecd323c33c4988f8ea42c878d31b62b499)
(k 8 30 0x13f45ccb2b633cab87b2ea2ec7b8db1874ec6989929644c40c4fc8394b28625cc322619c698db0c33cc33c6f15529c48cf7132266b788f1943395b06548c4691324e40c2cc810e22661a6a19b12b655d6529a2e64cc93aea61448cc5aaa2de49c950652ca34d891270d719e9f91318619c69923132204851231b7316b2985372cc8aa933206264568c331a3cc649271a6a5a2e1ae40c575074ec2095617933c48ca595f1de5bc564799272761dc8f8cf45c2ac2ac598d30ab14d591de428a759428c3393e2aa648aa93214d47c8d0b7a3e49d890f719e52d0708d61462d752e42265642be55a3ec589529620e3dd230ab6242ad3b0b923ed38ae90285823e49ce09b73465ec8b88f8f23dcc2ade2b29997527e2648f29a879b5))
(k 0 0 0x0))))))))))))
(br 148
(br 134
(br 178
(k 7 21 0xbb93b1ce9596329e1de1164dca19ee0a46994f16329e1fc339916a40885d8d716419c1485961ca50753524493636c4b85122e1366989319639c6784996e2cc5584488230c4ec8509f50c294d4b220ba5498a14a16630c559532b650d332768486b8e731a14639d2b0e74d434d4f07a16431473906352b689596e27cb9)
(k 8 24 0x18714a5acb5256dd8d70fa5dd5727664427652a962fa998f705a6d42e55d35a1726b54f03b8930feae85335a4acc894310f5b4750ba30e4ccb19570f76a4a183ccb591f286a4afa14f43c9594330c3a829e87a9229eb79a92fe29e4cd5713326c8592314f276839912be4aca1b5a1ee32c998b71ae3bc6187b9161ee699232164ad4b1522c6daa6a14a5f4ae90b26641ca78698ea50c95852d7d5a4d498a2da29457462b52352209bd15361c1b65aa762a47b833c7986d314778e715d19cd685d2163dcb9256254e0991286695c500422298a0543682c8aa1d4674a51b53dc2258d5745f52b14b734c89430d74d44a9c16545a509))
(br 132
(k 6 23 0x59439d371b219630cb3a3e48c39d5720a3bd6d16951c5a50f17251c658c71862dc5998d1321545687512ab6a3628e20885147574594a6b5265451d3b13b2949994b)
(br 164
(br 90
(k 6 16 0x27654c959332d631e6295b2ce2a64eca596b47c4ed0739a5f429ad68959b647c47d073523cd6d16d6350f0f720e8b95d)
(br 130
(k 7 20 0xae85ba9e52d2b166674be9472a67b93b11f27c2645b90f10f53cd70f731c4acbb14f33c43cd307b9872ee54d0f18e35c6788b4dc5b49b8a315a2cc5d87d19e22cdb10f0f72368f9ce23e19e2ad1b1b22ec9589da6a838558b315d59c6299d2765f533049a1e1665d85dace1326b88791a21e378f3116a2855ca587d43c598db2666743dd4517622cef)
(k 8 23 0xce8794a3bcc50bb41c59a361756d17d21e5c88d35a10f5b45acd71b6234d6963254c88f710a0fa3cc30c8d94f4acaf87b8b35f52b0a5166a98be9e656d1711b2565cd830b9a9e54c7b87d59c46c5d88b22e27c95a0e14a15329477a2e2ac4987d1ee2e43d16b2369d88d82ca56a1a8a21e57d1f0ef46caba568ba8a29eea8a2862a566987787a28a53cd712a50c9d8752c66f4d691f52c46c52d530aa3dc41ca187d2e660d6728e09334cd714f22c43d770a54ecab87537a6b4b1a6623658c5596f28631c678459a647c8ba9a11b4ac3b8db32252cd88892762da61b1a2b44ac515070d72a646c9d88f16652c1a653c6b92b0fa5fd6f15a998c3a3e0fa264999ee878b990722c35ca79a518e2ec558cf28e4ec7996b11630ccd895abe294c194b58c47d434d435c2645ca1eae8699631ee28c6b94d2ee36cce93b2da2acc688b2ba45d37)))
(br 155
(k 7 23 0x22e2e655c16e5a8a310f2e4d312b3322a4a98ad22c5aca50aa6d41d46d86294a3cd5d36c9595328e55c598d91ce48c8f8f328659d635b445d9510f2168288ba661832d6b28b2ade51c738b59e648c5b5073462ce8b8a396f61cbb9336a43cc69ad208f8b3ad6b68ef1ce3cccb9733461555729a48c5b51720a4eccab823dca5935)
(br 200
(k 8 25 0x16a10f29e5aa660a7a0e66435d0f55ca595314f57cbda6a29e47cd908f8cb4ad430f73bc4cc6590b23e52cc513518a176a194b14f4acc68f346cb6a9a26646caf98f2ce214738cf17245ca595b14f50ccb87f2e54f45c9a94d14f43c55cdb2be30c58caf89621e7385ad3365421e7bafe28c11658d4f31e56cb796b2ae50d530d32862ac4b96726a36d1b11b1767788ba469588b90b5b411e878859ae4cca58c52ce50c8da7614b1531ae8bac62c69d99912b46cb588bb0e10f55d350558c32d6959992dad4a3e13543c56d3b23e2a69589aafa2deb396d0a316a654b59531ae4cd4314f57c50c3f8773525bc6b9872fe8b8a7a9a83aca2661671562dc7796b1aeb2a561674cc6c8c52e64acad97d14a2a50716547d050a98bd8f753d3b2ce2765a8ab96b56c53d4b13553462cc99b536655ccaa2e30e2c68b8c532a41c4d8ad50d69)
(br 154
(k 0 0 0x0)
(br 149
(k 7 22 0x17d05993e665172e620e918ef08b39c4cd0517346d4523e57cc6851cc5236146b28be86b8ef24c14f59d5745c619690935cc41ccb17336460c2ad1b39c3cc6b8d921646c8b51461ca19652d410f5acd720e5a47391f1563145d8ad4156d1432b65fcbe9832ce664828a7a3651caf91f31abb8b790b2d2b1883836c6bb0e878a2a0a21e698879de47d3b35ea797f28e7045597313241ca991b28635c3bd330a5224548ad0896548f93b31a7b94b)
(k 8 27 0x828f714a22434cc52662fe858ad32a2766b9652fa5bc2ec3145d8c346cda8b392318e8b9332162666b85c8659125ac618bb43c42cf751428a8794722ed28a2853cd32e654cc1a36a684ed0f147152658c32de45c6c94d58c39c9da861ce4ed690b923608ba9e5c96b50c4d879b2e36c56843d1b41c5953b10f48c2cd331172467b8b6b6a4146185b51b1b628c6194736a41469887aca3dc6b882a665dda910f5a4a59de22e23666c8b8568d7276a1856d1b1ee4cda916a2aeb18aba9a8390f296e0820e5c987116a39832ae54d0513b2d45b41505a2343a8890c5294da8ad5742e59512a694e09651ad50c53d7d08b98aa68a19ee52d1f))))))))
(br 145
(k 7 26 0x13523e3bc3a90739a2b4be99130c9998515645ca788516a4242ed5b59416f725353cc3656305a90b4d4208756842a6664ca88d172424e49a1564c2aba44c5653720a0c9a6a52cb1844b425d4a18ef21aac88520a2b26c84132255d5528e4acda9a933a5b43098d)
(br 137
(k 6 28 0x2a65946293b2b6264b699d2be51c515052061d46755516a424c8a5647cb197516b26aa582b535574ab94d31a2248d933)
(br 98
(k 6 22 0x8791f16a6b8f723e40ca18f345c514ef09516a3a95b10d4cc514d696331a5654f30aa490b2ca5a4959a920e51caa94d)
(br 154
(k 8 25 0x10b58c77844a0618ea4ac619cc28b9ad64142ea79a1a2ca838a49322069586c9732b260ca19ab3326b86b9ee15955c95a9e4ed1f0554ba94f524d490d044aeabea3e21a21aaa90b3923a95f0772ac5c90d3425ccb395f2aa3bc2ac86ac68f95361c41d6515520a564be8cf1de57cb29ee1ed3315721a699b50d9514a595d0a50aa4acab8c347cbe89932a574a2b4225630cae8a93524dc4c9b22bab485c9c910c08cb4b06392186b18f62de23e5c9533525f4ca95d28a188c294f186704e4b320cb47c858858de51ca29690fa33cae8d918633861c9996330a294ab9a947cbaaca172da89585d912196a487b4340f76854934d0f10f1650bb112279851565ecab85aad22ca3b9730f729ee48b4a566ad1f16934c0057529623e86b2230e2ac4c87712a5bcb38b32e672424c8697f2e626cb7858ce73bc4784492e2deb38b328e1122dcf70e732c51d4320e998434959b22b43649330c51cd316b5151b)
(br 178
(k 5 21 0x2c94a2e56908213461a5633ca389915a2d43a8892da6448d91f2665542e559)
(br 164
(br 162
(k 5 14 0x5750512b21e9da3630899aa6d088d2be4dcba9892b234c4a889)
(k 8 25 0x2540bca5424ae877b1a2aae8819430afa2b4abb4a2aa9da6629e15520e6c430da92ae50d4d424a39d114a2b51f2da045d4d4cc57ca6a36744838ad55537046c86a1e52cb99431723245697d0cabab5a06ca76265750d943447cc72be54c428a388fa76aa84aba21668b863444a129b8c915a3a81d5332ea4ec3296329e29a14d22486a6652cae8ad1e6212be96d0c219481a3e5a82dc6cc67a6621e7784aa0ea685d0ca12a428db05a2958513713456c448bb2ea574ab94710933ca79071863dc798aa9850a9b069995728e30a5543ba6e3cd1f09a40d590d91372baaab120e4a2e36c618450ca46c55885166be9a54ac1b2328850fe6c4bf83d0ea50d092945c8ad11a6b4ce8952da5dcae95916a08391b4cc2663a95d33a46c648b909a8f8d94341722545aa1a2aa3a84d1b2574ceb2e1944ccd316d3bc468ad2569d895b0ad08558d31ee1ae5d94f1960d61fca509a36c184ef1662b505))
(k 4 12 0xbfa0a6cb522aa5ca8a47cc887511246c99959)))))))))))))))),
(br 156
(br 153
(k 8 34 0x1452de1a613a1844b2c6364659db1921fd471661a68b9835145bd2b0ab1d452dad2864f4ad95729eb08a7a5e29662861a0a17317345c6ba7a3bc7b91f2b638ce694f2ae1f4d286aa7651d5d0a514714b34e2ac878cb594274b71922e66d9b310f5dc6c99b2d62ca9d93d5845958f18f50c4c8cd91760c2cc911074145cd6329e55dbd0559763dc8f8c51224bc4eb1a0b33657d0959b35f4a792f2b61d44bcc78c55cccd98d27643c4e88797f2ba2cccd9572b663cb7acace882b020b9b0616e6992b2c653ccca8a0c258c5988d16e2bc7194a14a364910ea1ee6a95714f47c60ca294f16e274ab96311ac08deb5a14ace845c9598abe829eb9a8a6352f0bea2e47c778629ee2dc5990f0ea28c6caba8688687798a4bcbb94f2de56c838d72ae1f44354b2ba6b4ea87531a594729052faa68316ae8e319243ca194b11e528992c2434d28b9a7634a3158d13a53591)
(br 145
(br 192
(k 4 10 0x1a6b994728a7b8619c6b695b342634268d9)
(k 8 29 0x17d31c514ab15e584568b304c98a18a699a11962b4839ca274c69050aeb22514698c5364264b7145324b284c84c96f1c6584d30ae9a60f70a334d5d10e36c991c65b45784ca3e6385504f0b989323e684798b7574c68e3152628d218e24c4799623ede8c913a9e8a29760fa644910bb23e56ca389e91f38c21cd918a09627462ace2b6db812d0564447ccb1666182ca639c634c0ab54cc711658cd58365652bc468b29a628c2942e65296f286da88d3942bd0510f584294c30a52cd5d15d20a4886199b2ece697d67413a9e94708f2e6529a716e50cb598e2cc31d3b13d47c579570af4ac515530a52b42cc7711a36a648a593b19258c4e96b2ae14c31cab0f650c3b9ca7b82ad6d59c2bc69a0e0873144791f2da65865986196176629e62de1bc264af2e65f415e69b3a644618579964fc8f89d1e66c84e91f16d314ef0c910731ca289b1f41a63199117659c3cd9b196488364c727e5944889d41517))
(br 143
(k 8 21 0x9da76a796b16e0e4d28c327e322a194b2ae274be99914f01f53b57431d4f5cc5acc314f65c5684cafa4f56d0354ab986d593f2c60ea4c8d5a1a4f47292f0b716d1caa78d712e5a4f32baa68534ab29e14f1caa69e61dc9e8c30fa053186b68d9694569162fa35c4f90d1ee294778a91c62b4598bb11648845831d4f5b4c99a135a2b4e29a527e5bcc5969286de8d55745cd7d1ca23c0e8770d26644e865922694c094d06397d382a598b08b12e2dc5784984117d294c75cc274770c719672ada29e18ab9a1a13d39486ad20752944e95a3bd171430a50a55b4c096752c6495b276b2831db51aa16b31c30c4c9aa23c354f31963bc0fce32ee2a4a18d58639caa78a7863a0687ada29e38d0d0af2444f42645b8a50d530c8786a9e6434778e35b456cb5aae1aa4885a4c7594610e32fa22e6aaba0ee38c1dc930fe32cae94f1b22a4729691f547)
(k 8 27 0xf70c553c3e90518635ca593f2da0ceb284356b56c52c43d655343dc9fa7a41c60c4356f16d1b2b28ab9c56745b4cea9e16535d0532253454c5d8b7a969ea2e29e16ebe85daca5349e9c633a308c510e5fc468ada9e354b58b330e25ca38692648b98d25659c2a89d0a78c90d75bc31d5345c6d8e30d926453c9d1aa1731aaae98a1ca4155b14543d3d0d933abe87182cd5b33253c4f8c92d6634a39671aa2ac8b89d31c7d29a1320e3394a2947152254498a398a62cbe8a3a9a354cbae6634264a396b2b6c18364c743c8b836c798ef1462b45598b1ae364beae643ca393a2cc36c8187d27e28c6b90f32453cce9672ae4eccb8ef1e635c6998b156634c197d28e5dada30e0af38c9922e28a6c8a312e2b6b78d30d91f487a1a13d53c5cd172452f))))
(br 158
(br 153
(br 72
(k 8 19 0x12f15227c2b4e515e1566c8a50ab2ec4e8398ee14a4785c88f25c274c90d53dc23cd30d710f5742ed2f36c1e441d5d38c22e24ccb1661ae648bb18634c24c6b9aa4bc43cdb15553436ce331abc85c8c30aa3647186a9ee0d713a6a8932ac56842aca10a598499760de4a86c8bb1c65281fccb0e327c5989d126728528bb15614a619a610738d0510f17642c7194f25e6db6209d1760fc2f8d91ee0be9f824d3b43c8586f0fe6b86491e63c354d309d2de4bcdb10538c61)
(k 8 28 0x57c6b94f16641c13cab1cc3f897166315170cb2bc1cd0529a16e5c832c6f28c3424ea5e04b9962dc7325e3646a86b9724982b4f726c42caf91616e4c842cd730c4bc8394a21635cbb06294a4141c98f20e43c97a061770c95343251710f2945b8bda5e42cb19ae26c554878d941c61d8f04f14a63d0360c554658c31aa2ac8f92f5ac14ab9955199414af8ab2161555cc13cd74bcdb04996b45c4e8b72e6414c196f29e47c5150321e1ee41d3b10320e5d881a9a4bc2dc3550f36c294b91ec20acc8af1b633236cbba5e718838ab1ae2745c835d175cc8785babe2966186bade21e534db13f3dc818e34ac45c5d88f12e2749f8e329e2c67b90709f43c2ac5baaa0be35c478e313a2dc838d952c4bc9d96542c4bcdb165534d3))
(br 145
(br 49
(k 7 19 0x278629a64c8b315a2bc364a515e7b86c9662748f8ad45c31c28cc506b156698ad2dc4fc69a164bc574594c713e4ec5b8628d345d0710753c3146c8529ca2b44989113a22c56cb696f1a60341c84f15e2dcc738c22e4fca798e648719e625e5bc9d94320e6d86d84593e3cc6486116e58c60d07166364698d595642c519960b331ca284c96e2445786390a64c36d6f2c227464a1e1c636c36cc719210a5146c89145ca9)
(br 114
(k 8 22 0x14a8b8f716631c8394a14a6992f21622ea78459c63cc6d85118aae8a30718b3294514529724c84c8bb16627c518c50b31e4488ea0c73dc4c8e31963cc38d6d1a615a4f8b91652a445c9152c12669d071964bc798ab23e3267b89d58c0b42e4a50db2a50f0cb1c63143dcab1a636c64828d6f2642648b8ea5786c49922e2945183799622e6987b9b21465c8639922453f10718a3dc6494b0c747c38ccb0b34bc2cd4f152b588b88b9162ec5c8911923cd05)
(k 8 27 0xb18c90af34c45cd90c922c1768b8ad2c643c6c94f27431c6f03142c718649e615e5bcdb1ee30cada1e24c2de574ada1e8390b13e1864784c95e1933dc4f95334eb1851ad620ea78aeae631e978cc85c9ee3782e4d32562bc6ca7e0c7314db061ade4e8f314f1a62de639731ee718bd8c72ea20e699631ee3ccbb14347c04f31cf70c334c4e8e31763cc4892b52c1ee698699721ee639a72e647c2dcaf0d34fc314f31922b434d070c711e61a2ecd8638c313f38c22d0716629e5b869ad60c534c79a2e08545c6c95665843c6f06f41c858ab11638ca9)))
(br 143
(br 139
(k 8 25 0x6385d4c72ac35c7f0d73142e8af12e14a4f8558de1224785d9690c752c478ab40c0e5294412e431c9d0bb6641cc15e6b9724c8528c708732c7b9aa169296818659aa275470b698e32c6a9921ee32454ccb1aa31cc18af2dc2966b8a59763b86b8a5976206639862960e535c574b4b0e2645744117263a16126294c58d52d651c5b9832e65b4f3152458753361bc3b86b15a294398b69b2394488c30c72744786b95e2dc3f8970ab12631cb688b3267b8659e61222a4c9af62e632d830c742d3f)
(k 8 25 0x558b924cb69322b44e82944f31cd711e0b954cbb9552be314f710f1bc35d2f0569328587b93e14a578639760e45349107b32431e7ba9e0a515e1ec99166274548911922e4d508f2a61fcbc9632d62bc298612d227c6b90b29631c559961ee264b71472de116338931aa28c558770c23dc4c8ae8d53065aca596e132639c616f53c9f8568499762e4578b31563555d16e0e4f313b09d364578bb14f66c32479a7e15335c35d6f2ca3543194f34ea5861c975a414a578b698e66ce30d52ba28c79a1627e1c6a596e0c724c5c89d27e57c5b8af21e3cc288d551c24c2ccaf09343c3d9960bb244214a5a7e40c2bca79b113cb487b534c3))
(k 8 28 0xb334c35c9914a57cd319251c2cc6f0d322e4d8afac60d33654f4bc1ae51c54a5eb989d8d924c4bc2dcd928c1ae51c4789713e31c9d8b7192535172ec4acaf93a594063a2e5d955156176628e51aa22e2e45993e53434d630bb2bc4ea5e35d030488d312e74c4f86b2f641c34c9b2569786f0916e44e895a065953f13f2c654c599162de2ecb187f1566585196b0de2bc5945d93f2b654d0729a2dcc309f0d33265cc65a2e5fc83a962065bc838af13e2942dcd50b34bca68978b729a22cd3196324a397929e8785acd70c513a52c5b8cb2ca8b9e613a29a2ec488af13a35c878a54bc459b60a38db514db94f20e4fc9911616b4bd172ca32ca58c342c5298e24c288d510e5dc5197b27e184558772be2dc8393b36e64c5496f1a612b2e434c34cb931caf8ab0232b414a594a7b3624ca696e4c8cb12e52c619c609f52cb586f16f2bcc996321e4fcf7))))
(br 86
(k 0 0 0x0)
(br 134
(br 176
(k 7 18 0x1b61e48585d9b21b26488599638c214f70c918443c2a9866d86919642c338f713e2dc8785d2543644689517630c3dc658779b20c45b84d17451d1b2cad0845c618c234ca510f0e351cc75144cc6c9992ae5d55d1aa2aa3a98d)
(br 166
(k 7 28 0x5cd332ecaa8a31662eead8d51962e44d96d1a619c439572ce47c628b296e12671887ad642c0854cca3aca3024e8b194738cc88a7afa1e4b488fa9610aa296d3bc18a6989997659c7994f2da515170db2662663bc698e33145cd0f0d35545747d1329783bd3323e4bc6d887936a182ee9984e96e878a7a163cc43d3b19651ca58991464bc71a5623e2ba7188b2aa594b58c329643c858d322e50cc7)
(k 8 22 0xaa13214cc51161928d8c30c526c26d0f14748c25e2e8f75b44bc7b8a5a665a44ccd9246d089990f2742e617671963126705330ef5b4abaca069a664da2e2d2266b98cba466047b91b2ca52cb790f53c2cc648d95543bc9992f50c365691a67b8ab30e1eea986495e5b4c18cb0b5a9e8593309f5cc9d86caaa2ca91865a1e16e48ca994730c274a7a5e2666da5626613a958b91221843dc2ecb7048a6632c8d99231c91863a161333bc9590b4bc4f84e9b65745508b38c1767b85586c96e6987d1961743089f1c6298638822642ec951332948d)))
(k 7 16 0xb69a14ac4fcd917643c2bc5d90b18e40d170d96d43655d2365e42da8b8e313e5cca389d0d507d51c4ea9e9786ba8630641c146b9947664618bb43c838ab0cb45c36c3ba062e65944f91b1ca32ddb10742c41cd9071b3297af2206488a39174ad33)))))⟩

theorem closed0 : ClosedState 0 238 (0x50004040000000000000000000000000, 0x100a1118100000000000000000000000000) := closedAll.1
theorem closed1 : ClosedState 0 238 (0x10000000000020050004000000100000000000000000000, 0x101050100a1118140010000000000000000000000) := closedAll.2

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

theorem result : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H2_R1.H2 := by
  intro c hr hb b0 b1 b2 b3 b4 hc
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl
  · refine use ([(110, true), (127, false), (112, false), (125, false), (126, true)] ++ [(111, false), (120, false), (116, false), (124, true), (102, true), (104, false), (136, false)]) closed0 (by decide +kernel) (by decide +kernel) hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · have e : c 111 = false := hq (111, false) (by decide)
      rw [e] at b4
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl
      exacts [b0, b1, b2, b3, b4]
    · exact hq q hm
  · refine use ([(110, true), (127, false), (112, false), (125, false), (126, true)] ++ [(111, false), (120, false), (116, false), (124, true), (102, false), (104, false), (136, false), (152, false), (144, false), (88, false), (80, true), (160, false), (184, true), (137, true), (146, false)]) closed1 (by decide +kernel) (by decide +kernel) hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · have e : c 111 = false := hq (111, false) (by decide)
      rw [e] at b4
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl
      exacts [b0, b1, b2, b3, b4]
    · exact hq q hm

end OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H2_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H2_R1.H2 :=
  OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H2_R1_H2.result
