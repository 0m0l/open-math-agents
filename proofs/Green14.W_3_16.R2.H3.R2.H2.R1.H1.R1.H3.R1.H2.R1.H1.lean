import OMAReductions.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Branching certificates for 4 groups of fixed cells with cells 110 red, 112, 125, 127 blue and 126 opposite to 111.

The lane-parallel unit propagation checker on `Nat` bitmasks (`step`, `advance`, `splitLanes`,
`reject3`) and its soundness proof are adapted from the merged `Green14.W_3_15` certificates by
Michael Siebert, from 218 cells and 15 blue terms to 238 cells and 16 blue terms.
-/

namespace OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H2_R1_H1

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
    ClosedState 0 238 (0x50004100000000000000000000000000, 0xa1118040000000000000000000000000) ∧
    ClosedState 0 238 (0x100000050004000100000000000000000000000, 0x100a1119140000000000000000000000000) ∧
    ClosedState 0 238 (0x100000050004002010000000000000000000000, 0x100a1199140100000000000000000000000) ∧
    ClosedState 0 238 (0x100000050004000010000000000000000000000, 0x100a1119142100000000000000000000000) :=
  ⟨(br 132
(br 109
(br 90
(br 103
(k 8 24 0x1561560cb0e63aa622745343b86710a2de9d922494858a7a4e8d8bf10b20c42c9f28e24a24eb18912f25348d87d2de54507059a4e2ac83a5a08110a4b457a4e7b82cd1b27e54c9d9272ca56496a1e24a2b6156a9a4e2cc998af2a29c8aa883a9a5e4b38b30fa594ac95325a4e4858830a7112494358ab0ea2cc4b85ba722bd2713e7188d9592a255cb990b13143c928af10f4e454d2d07d4445fa5e17628e5953f1671129984ea5e28e3e8b389d61c4452713b2728784990f46c5cc9d97529a61442833ace49cac96524421e5791125e32d7909d21e59897ad2898ea19c4991b2d228e939712c622cab8bb2aa28e4f8a88b31161f4ac95543c44c831572fc5583394e2e6838ab897a265b8aa97321e2bca30a332c0b52d051a0e2cca69513dd0d)
(br 123
(k 8 28 0x498771965249f96126628ca998d4c44292710d24e4385b5835a41c8892d616949d650429534ac9399542c26271abe0a15b457a4621654cca92355421c6a94310a32c9992f2aa196988932469d85c450d5f27426887a926d4355752d232aaa883943216b28b2a7632a134214d52ca2545085d1791a48716912b274930599651764e90d1225d4aa9312052d17532a27c9995521627687ab20755548586511211c4397d0891acb39431660ea508439262ca5189d0e326c978b084f9575649693136a5a44ea1a09338c4f89d2bc0ea25c6905a2ec2145d1461c62083910e5f44e8515c52512315e434b288919624c5bd0b10f2155107d29241cbf84eac626c2d97d12d5a45258f1494bca58892a25cc499572ca32c5a53b27e4cc4c4af2e25554d)
(br 113
(k 7 20 0x12d57c968ab28e9383491b4fc4f8a78aaa8e50c5989d49446c7d13954cac85d93b28646c928938de4fc39a462469884e43e96e8985b9362d212a2ad232bc998af91b4aca88ab83988990a92840a3623633849b2a24ab484ea5a2665189da7210a28d2712556444cab3bc2dd0b)
(k 8 21 0x48c4ad1b0af049a3677a6621ac0887a721aaa587787b29a3986f0912fc4ac9d4ccac92f2a224ca693f17e48c8690727c1a4b712321c57c51c9294e4b527069a8e434a883da1ead84ed1b2465949695b28649435451d0d13a1cc12e4ea1e50c24aa3a9213a978a4aa22928d94d41c8885f9232f250cb789514225ca98b30de27c5b92b49c24493a661262a23995b2ca49c5250f28e0e65b9390934b42749f12d534889de5d83390f14d2ec428cb0f629a5b91132a15ead89996924c4388897e10e83a261aa1133548789314255c658a321c4288791b2262545096e13a4087510f17e4f85b8e625a43d5311b50c49d2542c10e5d81a5071de5389996e55c44caf27e32cab))))
(br 78
(br 97
(k 8 25 0x4fc6738c5091e5d88711b2bcb8891aa25144589f9464444d8b311b4c44452b0bb44c23c970578e329a29a969512de52cbb1664c48893e10e3f8b4a7a15e5f811c508bf13e44cb7a4e2cc3988f42c48cbe96b29654c8894923627a5784293d4ac3384b96612a2cc7f13623c858a28af2fc2ec578b35c441ca343c2e29590d2a2254a2893a2624e9d95f2a61668d857a7e48cab94d2b650c929471c614e85a6613d2fc931251462bc4b49594b2924944183a94e28c98a4e14e2bd4508316927d130af24c1c4bf0af14629ca10e32ca194988b2a7a8887193323cef)
(br 93
(br 87
(k 7 27 0x29e4e4a39790924bc2897d2c25642556d29a3bcca84a88a23ca88228c94f48d94926226624c938879aa5a45988f14e262718939ee1ee5949793b266565231472668d887a923a842a1a25613c5388729253cad92f1562fc3d84949410a898e314e3dca4923236434325256141ec2894211e2448d8930ce1cc778a10f62ac5f8cf5145144284788511489)
(br 57
(k 7 26 0x87102439630e265cb3a760b6a486329a4cc27d2715657c25a839272666790b22619c8d816d3b26619c8992b236778478831bc1c64789f04525a838ab0571027784391625a1c4cf16d0ca2446aa9211a2cc8391b226b384089166477041d274b48d92b21e5f8750ada962fcac9131ee42c9992611e1c46aa222460c927c6512a114318570ea1663d8890f724e3784fa561ac438772141d42148f28a254a1)
(k 8 27 0x5387115642c719131422d8ef14622c4186a8de07b16c8f08d2ca354478e30e34f449cef2164348d91307b9aa538ee0ee5f88d8ef24c234a689519428ccf195134bca8a4e4b69692a25349887192b2c69689727a1ee8694f2ce52461440847ab633c268670ea14e1dc31897214a6840a9235495a0e25629cbc96727a5243bb0e2621ee3b94f13e41d27125286434b394929eb889692a1ee85883883216498858d52fc4ed130bf4444ac04a83a5a25a4a9271aa21aa997d27a2fc899112625250f1512ac87)))
(br 80
(k 5 20 0xaf3dc8791b0c95144188b14623c77861102428930b34942a843945102154498e30fe4b88d14e2ac4a907)
(br 95
(k 6 18 0x9f4ad0b2fa48c8d90d2724c4a893d0674944788795e29c24c8d1251544f48996528656c9594724629d4506489342cd5)
(br 74
(k 0 0 0x0)
(br 131
(k 0 0 0x0)
(br 119
(k 5 18 0x5157359c499112364ec9792b33a62c4f92514e20c478550ca50cc9)
(br 67
(k 4 7 0x2bd2733c5388313650c858e3)
(k 8 33 0x10f2b25cca79ee4ac3796529254c4b8935c40af4942a9ee5bcb69952623a9431834f45251109ea1e898136a29253dc9393d4bc24a5788d22244c3b8830de49c40945126ad83aaa213e24c494974ec4bcd68751f43dd4d04f8af48ca69112761f4e308146c1d44ac4ad253dca78572861f4899312224bc3dd270ee46c4ac6342c4e48793129a4ec1d52f16544c8883a92522224c4f9131254c49f8890f726c9d83909e5788987525c18556c899664c5271271ee5948314546c43d0b0af2727189c91e6783889292626d4715b048c9f3dc59c9593b24656c98a4e4bc4d91b13b23c8883d89f2bcb30f7234a19471265182fa98a1e44c498570ee524a190b25e6a84ac938810651dc9892d25e6140ac552cc478a32363543992212233ca716524e55821428e4bcbea665ec9f899a1e2442c95713349c9e91b1331ad1324628c43c8f08524a4bd2b1ee29c4cc7b88f354af21650cc9)))))))))
(br 146
(k 7 23 0x1452dc8289f3dc4593b1922bc979421ee6583aa7a15e7785398644c4cd1b2a624e2dd0b15638c18442c66ca994557c8290705d4348d82bc5d1de4f44489f1ee4bc3f9450944148d05b2ac3bd4313d20a49942508ef10723c448e308f54c9192f156114858b31ee2bcac8710ce3a8308ca21c249760d2678bf)
(br 100
(k 8 26 0x4bca32ae9592725a7b91319e4ac8992f12b3dd3b2aa42c3dca10d23bc47895a4646c4ac852269d8cf1de5e46a8a70ca2a20946a8cf594228428aaa2821a7b9224989c8a124ec085989e90a29c228ef28a2052d073444bb0a29de1de8991b0f21fcab93f1262cc859860912ec214858f714e49ca12a21d4679160309aa9697d2c225e9c8790a32144695323633ca8a0e2260a14e5072ae444a292d27e1b48d93315533cab08d25a5f89b0fa0d636a6a85d25a694389854e50d222534a282527a1cc256514f724e5f44d92f2144e4a288544c23ca691325a3c86a8851f49f87b88f3bc434930499225581b4429228d89e99e114af)
(br 80
(br 87
(k 7 18 0x9988f0c346c969652464fc9786d10e56c23d470fa27a23c97898a467b89391b2263dc9892d27a414e315612f1d496a1a20a3dc42a8a09e90a938899de43c1a99505a1a4ba91b11324e8292f0754c41c646c5da0a4bd450754344d)
(br 89
(k 6 18 0x3d039a7a7b9654ac89aa629c4985710b38c2150d0fa1848d8414918bb43c498e329e44ca691b5142152f10d1a649c9d91127224e7192326244c8d92f29a3a8ab)
(br 101
(k 1 0 0xf7)
(br 85
(k 5 17 0x16e4f43f89f14e0f4408959125549693324e5943a9764149f91b)
(br 72
(k 6 19 0x5192f1de1ec8d11b30c49c7f0f754c2985f0ee05e4b87193e2e686829d4328c186cf93927a16ca691e10d30c1693d28a4158507524c27c26a5a5d887)
(k 8 29 0x518a290210e868571360d4479ee28a8294d08324e1f44d9c65b8719070ee2044789612b21434c829862349786929c5343d0b727c2045392f0fe5347192e27a10e698719861cc951261d45bac24a87f0de0e6468c2104255b52fa054168414950fe234350b21261887baaa16e42c4b87f07314431830a0a5f455047a0a4489890b12641caaa3627a23c8510f0513bcba86f12e1543bd0527a5f41695530c9785b8690c22546183091e4f41ea8a0852250d0399274f449893a5a18c57cc310f1de23c49a765348105d11e48c0fc829864b4448210d218ca289305ab287b8878ef0831fc2996e4ec204a704a13c12cbc85527c174311072241689308523420a468851849782e8d225c1e89a07f05d3bc8d8612163988912e0e6838a711e0b4348be0c341c1ccef09f3dc1cc5f22248c30d1b25e1de41c978d225e478ea5d823d6d0f61766984f1124f48590f27e55c42cf712e1fc5389b0fa21c8b))))))
(br 74
(br 93
(k 8 22 0x276c687ba9a1de14625e558f716e988e3184354a1a7256446d5511351417e9882ad31286778309ee2d28981c9610750e24895e22642896aaa0c249af211b43d4912f06aa5a9d9472b2554b088529243ca29131262928da0e0a75e49696f31a5ccaa9432a68583387f12e3aa4f84443552d17e2ac8da62524828c221e4ed670288ce1a4d091112257849d75292a189693b5141849310a9581ac40a5641cac94d17e27697857a3621e858ef28644c614850ab24c534715441469d8e316e2625545f8a3286b08a704ed433bcab12d5cc4b55312614e2b287a221132ad2f18552449c338939562389993b11153c8f0a742d3d0870ab24e43c8392f5246b4ac48c2bd0f16cad90b1272fc538a2a9e5e45248d92350c2bd4d0ee25e498c09de26650d1112714d4e43489344c50c3bcab21e53ca29554f489)
(k 7 23 0x12b1ee0813dc1f4e312250c7784c50b1de38ca749c5e513149186a8831a5e0f729c9c8970e64ec3b95b13650c898ef15e1fcd33bcaf88d09721c2889f0f741453d792761dc4d85b9a6244b395b226878578ea32c28c6992312255c5393b196838718a30b71ee1d49e8a70e65791216e5588992621625cbf))
(br 93
(br 87
(k 6 16 0x751aa29c5984d1c630a3545d17e3bc354a4a0a2269e83895623c43d550d525e1c4448ab2b244c42a462ca96945)
(k 8 34 0x25a1469e94d0d210e4f4998ef38c21c9f22648c9392b32254c8993321e0d45f95d2b2545652aa1550d0a325c1de428ee0c6b993123614d46c7189f10e11ea993152423c8da0a33c1342d0a324c4143915611e41c2a830a5a0aa5f87705d07229a21d2d29c879aa20a2924f434a1e33c2144d21a5344151b0a324c168391492ac89a8a0ab46c87913246164868970f628c3889f23420eaf8cf27a54c9990515642caa92f2e623c49d1b22643c918ea12721e434918a6a5a46c8990a2929788988f33c16839153236498bf2cc41c9395b36a62ca994528e0ee49c91a1a2ac27c968e2272a787b94325c4b52f2662aa9894927a20e87886a9a33c514559de0ee21a3888329a25d1312d20a48c988cf2b654c469270a625e8996b28638cb30234853dc41d0f0ee4f4434b315621a718cf28c44c7b92610a2cc9793326243c6786a9561aa5187146d3b))
(k 7 26 0x49c9754c854ac4792f26220a3b9664ec34887a5a1054c52323623643ccf1120752cc9327e44c4bc8d92b2465548784792b3dc38d271752aa8688792323644c9f9aa5783391b2b6524aa89b14e4bc968871ee43d47046ce32562723894921e939792aa184a18b327a27ca2883136544478d330c54c9596f12626c4f8d51c685838caf14e778a48e341c2bcbf))))))))
(br 119
(br 97
(br 93
(br 137
(k 7 24 0x1562b419d671392844e86b2da52cc989127a2ca8a25464cad87e27a2995307b4c447c4294614728d771392628880f6a3b2659c4d8ab13e5dc98a762629589c8a314d54d270772662eaa39452ce28a8b8a395e142204ac86519c5c88f95a30a45d3b09529651cb2a22bf84589308128c3398e2762bc5095b2a2534bc8c721e49d0714d22e4f44988109547c9288b15a5b8558ad0ad1fc5c9070ce31c5954513144543)
(br 168
(k 4 12 0x9d94ebb94718e2749c95929659c29cb747ca2907)
(br 130
(k 6 24 0x8b94e9da2e1442a8492b60e43094923c54d2729a4c42b4ab093aa62dc952fa12ab08d30a315695839a8a0951d4650a11561224f48f28a5856511f12a7186498e0c929c4d88b13e0b42289315a1441c8ab0ca514b9)
(k 8 28 0x27a1c60314f46b05b5247513a489311724442452d039614be94d04a1142bd45145284568a68b3a865549998d2c2564a289d857a4e6244b5331331844e96112d5a456c9322253409648855aa68fa7a25a275071551565c4c08a12c24b48882aa96958559274c441c8b94724e3a847c4b2b224c959110fe49c6d58509227539254274136258932d21fc40a7a0cc2081904a444968610922845cacac18832f24c49c8912ba5346987b11624c2449b13d29c2448f1920c2508ca95a5f41361ad3d2e42443589a272a2828939274172d3aca0d63790a0ea12a4e85d0c95946513b25629649ca28ab11e1ec2289e992358650ce2965649d18e2dc838ad4942562390f14e07eaf88516e18ea685ba9619c678ab0ee2b2838a9842a9a5642d91119e4946387749ca3))))
(br 105
(k 5 20 0x4292b0814cc45d05073194c0898ab65749c87514231c5188f20e494a715652ca8913)
(br 99
(k 6 16 0x1652ce9383cab2929871568f85695b0ad2ac4d95144cc1892855ad29e8718a75d423e929420ad47d0509d20a988b9092a7258c648b925a4154508f95a38d55089a3e2b50f)
(br 87
(k 7 21 0x2b624c4eace13aac9750ba5548281ac9d254b28a9aa29d89c835a4eb58478961fc458a29250e632420cad4ac29c4949d24460c255332a622c2d8248962b63f8ea075274a113b2ac24a2545f93a0b793a8f9332b69e8ad11f2844595d44c2724184332635e57d6b11f5bc57d5d25a11e2452515f1cc0ed8710722c22d7317320e2589d92b49c49c899332a61fc3384b2fa2dc5b1131275cd5b04a9065951111113928a55449c3d27e495592ace3)
(k 8 25 0x5584280e64a88a56a4e24c2b533085284338b2a261544fc751472ca1ac539591134cc5c43f8511e449d3b056a4e5c4be8850fc44c932be285250cf0fe5f81c8512265449e9ad29a0b4534452626542a9720b2a6639a8a23e61d1f28e9597129a13ab588f12b142584ab12b5ec47d1308724cbe9671b729244d3f1755444ad8b0a757c49ccf17d2ca5249688f8812a29594714223c3398b0ee2dd4b12b5148384294712747c3b8a392629c9682757115a57c828a127a92a665188b93b28e1344f5110d228e2e4348b71922b429ca127625429c5c8316544885d17d44c852ea10a82844d335442753109d0a325429c5185d1224296b1425d4828b916e8f816ca75544f4999312da3aa1e127274428670ee41ca894712612c679330a593a26c478650e6408409221a42e8c90b88ea4b4888912aa5d44787920a254ad0cf2fc514ae92d11e5449893d04243c428c932a5345689105a554829722dc8b)))))
(br 103
(br 113
(k 7 25 0x4cc8149c3a85aa3e51c47c8b32a5d49e90528a2b25385aa4a1ec2d4ad98e24e274870ad95a468568d226c2b4899720691ac9e90510e1ec4d87f14e1464ed1327c49c56a221650ea5a9332a24149e88711a4ec3d93114e18e5c9112b626d550b514655856a3616a16aa587924e1c43d88f13624a5691b14e2aca293d10e41491)
(k 8 27 0x2960bb2452f0914c43a82d5315d45f85da8a25e6485d9451929283dc4e89b0f728a8b9112364c4bb09b4bc8f88b1560732446b05d0d65a8a70f21f53b056d1b22e2369389ea3e2fcbb20a5c847c45c9e8972a25150512f4946c8a311f49c54c6929e4ec968488b916a4bcaf91f2b65cc4195316e2e8479361461753107329e4ec83a365d87d14e3dc3ca6621c23e1acc909b2dc5a89987327c2d48d95b27a1c44687b1365146394613a1465a8911725582d4419462e5671050ab27a31d252c246c4189b2a2568559b22221566c96527a4149297e27464a761fc418770b22dc5a8ad14645ca8847d3b22e5b53924e13a2048f91b4cc27651ca89452452f11f5349e8a282c93e5c89793913a25c9d9332d246cad92612647c99af227608d1744297228c4ea622b251c409652a21ac9e8b711a5142b5673645d45b87b1464f4b289890a2b51113b2623649b2ed13))
(br 100
(k 8 32 0x1269999d2ce1dcac9250d249c3788723e57c4f92f11f4f44089e9562851311a23e4ccac88f25e31c9b8552aa4944d96e15e5694b2861ee5f87f09f0f709791e488bf0ce4e84d92e1a41ac479562dc2149d8f708f1d45591724e4bcae892aaa1a4a109394224c8b9592aa1c44889295612254426a0a2fcaf05091e1cc8b8af0ca31c5d08992643c938972aa12b214c186512e31c26c8f0731ed3b16e46867442a8a18c45c931135cc25d6515649cb90852aac08428690e224e27414c8f2662049104895632846a5631c414b947cbb0bc92f28a17c4391f0d21c43c87d0ba235132aa2269c8c70bb1945589e8ea1764d8bf26e1134f5275341452444ec9d15e2845f84cc914145c97624ca70a2a664bc8fa3612b554a584e8bb13eb288718e2aa558792ea29cb392f26e46c5f86544408f2144f84297213ea184787b54c2152f0af11445c9312510424c9289e2acbb0f221c2eca70999765b8bf18e2b52d)
(br 91
(br 113
(k 8 27 0xa384f84bb0613ecc8a3a5607a5c82595a16c5584152b2ec28e958871ed1f5e45a8a31121f44d843b662e45094730e254ae95107b8bb47d3d0854c4a69391064fca294f54c07d3653131a27c4497f27e5c49c850a56262a898513325457d1f17956447c57a7a0d22845a8d92b463c398870c220c4489b33a4c5250b523e2c692aca2664c4958ad2e51311f0454ac6c8aa8e6234ba84ad1f28c154b91554c4639654444ac5795727e31c999052d65343d9451360fa55a6e30e25ca580d2aa95a92a0e0d22d4b889515a4ad1b)
(k 8 23 0x2bc1cd1f04aa3e2b4ab1ee23e24a4444f450a2e0e6b28408be0735a51f15546ca8a5612aa68a995e23c9b28a53cb094915e46c828a32ca2242548285391e508a285a0a3514a98e60a212a3489215a92a6607328c5586912a5e42052f11b13454cf711e5a9760a346cb91454cca13020e69888b15e564a889513346c979570bb13e8f898a222a69c82695a4f412b24c5692e2224489b2e40692ed1f2ad130951260f4368671ee12a349250f222c5a8870892845c889a3e2c65388f0bb2bc9ba8e1420e68f96f2a221c284f71132b43d8b926e2ac9e92d31c11a999552621f49f92d0be51c5692f15e1a42293710e10e4dc3988f1021144693610a498aaae222ea688b12b1062b48b9652acd9))
(br 85
(br 113
(k 7 27 0x4b96516a2441a46f0a352454d050974aca69452724c41a493877226c797623ebe83dad61463e89b09715a27c9884b27a4ec828710f6514b908155c2448708729c0a32d51f4dc44c4884b2bc1225192625a4dca4a0e0e24f42298f26e2748289b12628c4385a8472b5250972724f4c38d31461f4328872ca4dcab89d1272bd11)
(br 86
(k 6 19 0x1492ec8b87713e25d3d1395442d4a312546c2eca126e5e42449d1132565d43a89513e444d91360ea4383491e16a5c82453d1362544693710e23c5c8250e25e43a86d14627c50a0a12a2364897d2564444d8b912621ca7)
(k 8 28 0x50c1cc489371166c9552a214627410248a5657c12289a2e24e25c958932542a6518ee0e2aa895a0e5d82ec8f8e21763992546c12a20e5bc4bab24b4c7893244398774ec4949b8954c5131021bc5f92b1060b43f9250aa1144e86d0ea414be89226c438244bb28a4949b93f2ae1d42fd1b04a91308a28c8288909638a564c43695e0ca0e24891e0ea08a4a88115e1dc8884a91e0771c48d20a6987d09d0ea1a4a106c881244228650ee13e23c489532b65442458717e46c3b92a17c4e87d13613a5786f0af55c439371ec23e4148991b2625d8d327a4441555508123c368af0fa5c81a4bb11e284488832c624c4e94e13a1f43d98e23623e04a976a9a4e4fc8392f26e5189b10e29c4887d1061d4348c70b934cb5)))
(br 86
(k 2 2 0xea4acb5)
(br 93
(br 71
(k 6 19 0x530f68b96114d4ec47d8f2fa26c2d4b913a0d22e5474cc3791108620a19ce309b24e9782e9a628e38c979ee27645c889261724bca3)
(br 113
(k 7 21 0x15ca696328621415a8e27461da106625433848b3605744cd3095b0ea486995e0ee4ed3312d28613a3d98f25c414a30710693dc3b8a120a0ee9985784a11a4b833143254214a31710a6514a193b2e450cb193b29a96857023a8e9583a8852aa888519430f6398489132d650c98aceaf89294e27631627457825066214518b549507)
(k 8 18 0x2543d87504a90a4085d095a3e25a978b18b1a668b94f12d23e9388286714616d452e4888a106512a3486c81ad2b2e450ac228a2665c89326c51caf0950ba60caf97d3368b9022661382d8960668886f1ee5dc5f85f92628c730af14716a88857a8a28e4ac930b527a2bc9287510a224328398a61a44aa3e075204a1082a3e5f52f44c25428450c3a92a408bf18144c8885d16a698274510af1d40f48390228a3484091226c5141c4f724e488358952341943986610a508b513d2ca614928a11745147b99529a2345a972296284af8469721a52f0952be21ea292f11a2c2514b94153b)))
(k 6 27 0x2bca589c85751c7b9070ea7187709616c9b92513621c9d87f1310bf9ee2763b8a32269287334c4ad0f0d345c5c9112d4ae85a8e325c57c45d371721ac4e8a32fc2fc718892a24f48f8d913a2e49c94e17e97927))))))))
(br 123
(br 106
(br 113
(k 8 24 0x9892327c11e9d8af07a2893a918a32d24f81852351ca784f92e262544a496a13b2450d14326c3497614648d330a30af20a2fe9193e9582bc2794b1022249f0918ee22ca38831462d4bb0c225c27d130b6214b90388b90ae19c3785f0fa23c3487f47c9191a20e246968bca624e43a837a5616c5793720a58ca494d29c274518af54c12a4f9471592743792d13615e868a721c21c11e4391f2be262579762d52708312227c308892c628ca389198105b1535ec3988f146578612ba9d857a0a21c5247504f274a588d12a4e493025d3b2d444c9b1462bccb0bb1792bc5a897089434b1829cb50b45352711f21c4b55914554454d4908f8c29884d9514e425c8d12b414b7)
(br 101
(k 7 25 0x7522e4ac999a10fe214af2f2184ac89708f42c4085d9365442628591729c23e4b4be8852925787703f45c2e93110e1544090b0c23d88b90b2fc33c3a9261761768f912488b70a9a2e10222e5ba564dcb193b28626c4ed0b22628c28c93254638a185394d24c8b88ba3e1024aca196927e4dcc387f25a45d5310d22e41898ac623e518a6a262fa1bc988b726e33c519132bc4b45795943cb5)
(br 153
(k 6 24 0x13689946274b394f2ae5942bd450b72e49b91f2b213a9c85199250c839552a223c41d2325a25a9589ba9222e53897)
(br 93
(br 137
(k 6 17 0x2762c86b24650c59d730d2604868932f247c4e54d2ba28e26c5197924625428c930392dc28d3b09a50d3113114d5ccb509da46ac89c9230af4c527)
(br 166
(k 5 20 0x262baaaa122b994b14b2e68384351f2c26494f3065a485a762dca389b0de57c5f886a2e20c96945)
(k 8 29 0x1172d25f54916e59cc788ba5a28c579730af24e1069c91f54c7249ca5e1535c4aaaa2342224a89654341d4578a3a5a9885c51f2622fc9311713147d950a4ac65a4579472a624d050428a7a5a55457a2e4bc5188d1264c4b9a8ab195d32649c5794f18b24ca59432d62744d8cf15f41c979692e645c9688317343c12ca48c7aaa9c8c891f30a5846154332449ca1a8e0895649c8b9322624649710c9594b095d2c6234244752a286852cb9b1e714aa90f28e4b53105196143caa92d112a2a7625a2be2fc4183195e54c959634c4c796502ba562bd5515f0b424da711e2562bd3b0a8aaa50c9697930a1442055d2ca8f88f9a12562bcae95931a59444a0a15b4c4c189ca565747516525a8b8a289513b2862149d1735442685f926276578510d22b26489d91a28a5c8b71812d48f87541d230b1a924c43a95110e2145b89894e574939592a657c6788f0ee52c25a98a464bc4ad3b15553d0b)))
(k 8 26 0x2e495a8a2f22753114533c28c47d4d2ca5a85baae5646385a9125542fd510988bf44caf84ea3e22cab92f14e2148b8872562dd3915f4b444c6491a5245f9312a21dc4789314e5349b9570ea274b511a13a6384b4a3292534b919233c8995d42c19e2265b96aa582fd132624b4a492b11725644c39a162154306393944c458a74ec2be4e49385b0ee4152329621445889093274a485ba16102539170d221c9d87525412647ca30cf13c1e88f94e1a4a489395e2149d87525648897)))))
(br 103
(br 137
(k 8 26 0x10a999221ec931662ec6581c89154cb4832d3329e54d5f15365451585133122ba852cb55b42d45d8ca42c2c2a2a2e5742bd5909890a9e8a28aa0af514d910d122274a28c71332e49ea761754c4b58c922e1262ccb495d11a26d0d18e564750598932e621c4694b17e4e8bb1222b4638754e41065a83990d15e5d8b717e42c31c4e95a1762b49b0ad32c1265d8af2442ec9e8359264c4b914514f4ccb34942444094b11a31c5f8b90aa2b43a86516a296a38a29b228ea99952164ed37085159494495471654e4a994d2622a6a586926e2d527)
(br 131
(k 6 22 0x418870e623caf9552ec938a313e55c48886955122514dd92f2a2c58c7041976879331922b42b5374ec514be92d2de2fc5b86326e4cc93a96176a6953)
(br 95
(k 5 19 0xb194b0772e45b8c90f21f44693927e25ca690d0cb2d4a290512651c87917)
(k 8 32 0x3da4a5555915a1d42748d29a54c13a39a2e07257854c9115e499662dc45cc916a2e4a787d4cc27656c438911365e4a89492b4a587d27227c4689d2fa056922c093a5993d0b36142745911a2253316a684af95d2fe92823a765e43eab223c638c9172534a39534dc0931465cc638b924a9ea5a5d824c5a93f1662dcbe97128a534cb2a62ed310b310f27231cb7a7a54c3e93726252d2f027caf16e999530d21ac9884d9b24b4a594749c16627a5185993692828cb327e4ec5d9732c620c999310ce4895324e1742ecb70fa22c23c6395310655c8d11218e2ccb90913242cd1708513d2ec51856ab61364953710e1bc26cc706f2e453cc90fa4c49d0a793a24a4785d94645c3496a043a4a5c4a69651374b4b31161f49886b33e2ec4189b27614620d270ba45cb193e8589992f13e514599512724c43a93709896a87899a4e1726488d0bb4950d))))
(br 100
(br 166
(k 5 13 0x6588d22655432d652be276579762fc828b347c5b8b928a4dc32d2d0429724ed33)
(br 130
(k 6 20 0x5988b9961cca110e1a4bb2d29e850a461c43e87908f28a488b08b71664bc999230fa604810bb1025c4ab91f2d2a18652b215e56839aa211e9b89597e23e4dcc7)
(br 81
(k 7 18 0x13a4b45149cb0a6342ed5127a28a8989ea163066585cd4519425a2be8991f2ec60c9314228e5f8af0851425b8b326632c4f50b594155750918874ac3f89f20e4349b842a3e32c60d0b13d49ca8b2a4292b11e5d4aa8a71664bc8683297e1544e51f15e2565b85ca6642c65ae217222614e9595511e4f44ad2f24e47cbb15a2bd3b)
(k 8 31 0x16632c5089f30255c47846a661768f8a715a2565149987d15a5749795e2aa9b85d8aa49c2ed2311331c65430a1a0aa5f8114611942edb52864cce292b05a0941c93d0b31fc63455372674a2aaa11a2297135a174be84d123544898654e42a65c4a79074ecbe93f28e5845b94516615e0bb1ccb88a713e1950f2aa51c8fa5613b4f4a9a4e15e9990d1451424f43a90d23e49c5995944c51551089926228bf0bb31d651230af23c408ad08a2e46390d17d5158509e9720aa6594326648c168488ba176128134bb0c22041685d0d44dc9f17909a4dc56893165604a114e1665f8c74b44b49b92f25685812b15b41c8505a2352313e49c2994f0ea4f44f431d0715347c4882d11f1d446a7614548d4712b4bc2145512b45c2150b143434bb26e20e42c6701ecaca8a47c3a9170ce14c32891a4e5da262165f93315a4e89593b18e45cab8a10e66045f8b715a5844b8af0c7154ae95524e56485857a664b575))))
(br 79
(br 113
(br 89
(k 5 16 0xea2144789b08560c3e8258ee32a3d848a0a20426c871452352317625c8694d)
(br 145
(k 7 17 0x5ca5a32a4a0aea29765541e87d09d2bc19d5d0b90691ccad0c71d441ca19672de15ca882b2aa5743a90a176508449512542f2428428ea2745d8b92a25a8bf88397f57c8993325626c1588315a62d4b09107b0ce4e8a710a5542983d26e2b44aa7208d4c4b7)
(k 8 29 0x13a4ec4396327e57c998be96a31c4684e8aa9761764385cb1e2763893706b31c2e4638bb29698841c2f2dc29c25cbb2562dd0d0388ad4acaf87318e4cc5c93f50c20c8f4944a8ac8af13d0953b5642895520a2bc6f10e102a18b494325c86842aba2769c8afaca13d0bc2e5432f2d085246f2729589da624b4bb15524cbe83a8872b460caf96e22c62c1753b2d607a5c88b0c61fc498ad3064ad4b0af4dc0ad1ed5f1721ac518bb2e25f45b96512622cc38af28663a3e13b15520a5a45a94325a25c5c8952ec555711265f49987f0bb2dc61c9da9622c63a3e4dc4d9475340d6928bb06b4f42ed312ee1315345a92547c52c98b2a2624398314b4fc2bc93131284c88574a2abe1ec508b929a2bcab96b15f51c3c8ad26624c63a762c651d370ad14d2dd3914b2e22dc9f9452ce1f45094726eb485797d16e18ca58874ad13)))
(br 105
(k 8 21 0x10d07521a0e45d96a1c4598a8949262408408408b31dc911230a142c2d2c6979306654a683925a5aa6e10a40922364ac82124a1bc048250a20e54508f0b55449509529244823cbb2724cc9289125e14b2cd4508f2249ba7a0bb284868932ae4ccaf8a71061e46c94923448caf895a2e2464788ba1a494859132fc2929892d13b4ac2d51708516a5985aa4a10a4485f91a0ba24c328b51514ed0d0b544c176488858ca494b0aca258488b528c1f42e88f04b2d44949591a2fc4a9052dc16a45c9786f5a43888324612c5188116e5749c88911a29cc7)
(br 58
(k 6 23 0x434a141c4a8e610a2f91f0ca0c414c9d15f0a22143d2e24bc6384796a2262cc2749521c47c7707324c23c868868ee5fc9e9222d23497620c12a5d8919262ccaf26e21656933)
(br 93
(br 87
(k 4 9 0x10a44c928912560e22e8a121a28a4a839)
(br 137
(k 6 17 0x814ec8d57c1e8511361744488f9722762d83b9260ee5a852d3b2a25642891729a4f44ed4513b22493aea18e3482b8b2a8a508b094d23e4a88ba721421acb192b10e5344997928649d07)
(k 8 20 0x18c49a2e21c524a391f14ea18a488715c1885f90d60c51d2d0b94bc214a314312659c3996341c5b8d188f8d60a347d8b16705615c87a1a20e4b55515f5842453d26217b28ca394b23c254a72445389d23e31c478930911a4244b51a110f5acb90b7a3e45c9389358c45d4750c1434bd0705e21a2f96712a52c9896360c14c4988f0de52c5a9360d0b0e408932c60cc28c8f90f1bc1c44e92e126c784da8e28653a569d82450d0a2a7645d3d31a47c2b88918e23cbc94204d2041c96613950c594514585654ec2557111a838b0925332af8a2a6228a1741743d2566844284e8aa2552d0178ae17cbf96714e1dc15cbf2964e56f13928abe84c4a1abe5440e6af92f4e43492d11e25457d9947d23414a595f2ba534a896f2c2554a38b78de2d4988950932fc2ce9898316e5f4b59592c2574a894b0c74bd0f13b26293857d3148c33aa190f2e248c494bf59448c2ccb914e2742e4bf4ad0b)))
(k 7 21 0xb905d1542e444d6908149c2265c49597ea596a4f44682d49b146568278731364886391210b31d050a34cc4284d8b73644dc4ec6ca161fc5692a0429425b85121a2349b94d10e2e43289396a598518b71132344095f26e50c4dc7b11621c9d92e08d0ca5f8aa494319072923994d14557c1443991616628cb510b25428c9110e4ec9987b15a2144093a12a4945a95e14331c6c89113a2fca7)))))
(br 92
(k 8 33 0x28c34c670570d64fc21ca325e1fc2ea564284291623cab821d2b29c4ac4b8af1020b42888722414610a4da5652c4b82d1020e49e90b0aa144afa4a25eb181a6438a32145795f05a144baa1e15e0e4ad05186325c9795f24644c5788b2ae29ca6a3e2ca9593f1c64cc9392323e428730fe4c44495725a154c288b18e2bca683905a144b185d15a42cba8a713451c85821c8103585b0e628c9717e2247189b1148581148534d2b09586b11216c9724626c3f88b18e28c6706704a534a286a0e425cad0a249838c8313d09723e0c4248ce14647c49896041aca4b8b612e1e8c0931164c6a5623c1a64094e0429a6a488f2164483e93d43c215570e326c2149e88305a4584998e146578ad41424c0b3524699734ac9724620c5691304a10a8589b06231c8d)
(br 80
(k 8 25 0x10226c3c89702a0b63183d0870d456810e2a91a2ec7190b07a5ac318e62bc3e9ad0730a34945d0a24393924e0942b8af1122a63992f27a12b5148d25a1f41e8c18ba42854c71aaa0aa2ed4515e1f42d0c18aa57c979531252ec6590b31c1344085d98e5a8ca91e0919a6468bc955214d685d85a4b454c5d30a1768f88f08125c1fc15085094578c708f2d51711701508157d3d0fa094c692a12b24a5f4d912e1645692f1761b228c4acbb246a289195e2469991f18e24671a0a1022c8e69e92d11f54c05e9590e28a478af2721531fc5d9c61760a90a0e6514938d930e31c358930942147917f0b34f45196925a1fc670674943082c8ba28a49c858b303e0ec319870be15c4789b18e21c4092520c10220d870b41cd9d18718720c308c71f418e1743e91f4142c8e32a64e4478bb14c584691492d5650850d921e515530b54bc4e54717644c214b31454c4c68c18b34950d)
(k 8 27 0xbb11e4c45182ec8992ea98408f22141284d04099642c9989189734c23cb509744c11e5d92347c2d4930bb22c184a325454caf51c8992b2c624cb88790a212c51893834a7a0bb4ad1f0fa23e9c8a38ce4a84baca12e18c5554711e2a895a8a5641764a88748c18d2506929c47c959511514c4288b2256829c614d1c62ec8925e24ebc93111f5450d08314738c4a91706f2ec45d2b0bb1748592f20a0bb43c8111e4d8b304790e38c0d27187f16a1344d95115127a4088a12aaf8150870b425e43a0a22c25a43843abe5ac8794727e4cc458a3a562cc4983b25e45c970ae03492a4943687f25620a499232d623ce305a1ec4589b22e5795a10a4141288b12e0fe364af88f04a5444b88a3981ed1f08f843aa69e93f2624e444d4725e4cc8b87191e568a72ae48c23d0b0ad24c1e4b311f28c45887a8a1491a4d321a46813c5a9365944581e9762cc828af1264e43088928a28cc7)))))))
(br 113
(br 131
(br 137
(k 7 31 0x2ceaba722ecc995e2b2998a2a965d4c89871395742bd252c663c15eac857a8e24c6399e28a60cbb96b29619ea3ade28e3787f16753c5fc91aa611a59c59c9d17221d7d1332ba5d45a85aada644a597d2c6a88618ad13e58ca987532251ca114b5a44ec91abe2b22e5791252769f89c9591864ccbc95f29659d27051af29b8a39992ba604ab9852ee31c9f9832a663c498c2a765f4b495f2da59d4d13324a4dd1b)
(br 81
(k 7 24 0x8727e364428930fa2bc156929962844a8ad18e2e451cb729a2d44289112e1fc9f2b21ecbb83f97219c5680cb0b49f0ee4886708a58c2887f0e65d85c8bb21c27caf17131c6649c96e14b564bb97d0af2ac3fa668f856a6e1222e424a2bcab47c63aa624a2545b91a176172558ad49c20c28a3624a3064b4539672ba9d83e8ab0fea592710a21c494af28a10232d0d0ad46c52c8da8e1025b88d14531ccf)
(br 165
(k 7 30 0x5d896a1a5f4b584b2da19c439222e43a88d10a76c509af48c69cb530e1723f83fb0611f2445c8cb10e4b93708f28a60c338851022d49b93330e2e5252ae4f93f2a649c56807f1ac6911616c3b891ada5f4bb2a61f41dcb919655893047a466980f8b914223427d0d1874945a93f2a649c498d317427c791372725349685da8e13e919330b534c53c9f94d24e3985692a1128f8b92dc2dc91a3616a49ccf)
(br 172
(k 8 26 0x1aa2724ec938579551266c92a50c9b84aa8a1fc2bd2514533c364ad04a92d09f4eca494524a6193728e4e88f9394fc49d6308f8d52bd3356c4791f0f69c89525a63d3b0ba5446a893a9a27647d491235145ed4709525c3f94f1235ac655431450a72556312523e4f8a692728a9997615719660c459861ec4089993e57c679630ad14e495270914fc33c7f0cf22430c6a9512be1fc4087b14e4e4950539964b89193f24c7908724a36448d4523410242848c8929a1a44294511e0d4950fa26e4696e16e244c79671161fca688111a5249b84f2ba1cc4296312e53ca194734c1d44e94514e1a45b892aaa1f4c709d13e49c2ecab2ae34c4988911a3549f8cf16e31d0d)
(k 7 36 0xb18a4a4e2bc9d9272de5e4ba9692c2594a990d2ba54454d49153684a696b2fa6182bd7b51c254a494d28e47c9f1712e42ecb511a1fc272534952dc23e5d8b758c2769399eb38a191631c434d316b4fc1869da361715acb09912a64e45ad1b2ee51c4e9234cc9b84996721aa2925)))))
(br 143
(br 103
(br 92
(k 5 11 0x2249295e5441549f14d2d42acb8a96444968498af4f44e887)
(br 70
(k 4 12 0x731661ec338b70761446a94d0fa22c2989d)
(k 8 33 0xaa23c4588726e57c1c4c69792a222c3cab2534be92d2ce614b288718e1541e8ea724b897929a5f4b295123622c30aaa1112bc6d0a211e2289c8ba24a518639026742b4650fa52c14c30cc713b2bc30d4b0578ea3c93a19646c348970e630c3287b29614c388379661664785990221cd508709f8d627e4991b13a27c258792bc2746585d0c225ca329622c850692aa5b85791b36e10a1964b95a23c5989f0fa31c28c810812dc4595d33a52d051b320a674c38a322412e52c578b74e43d88107d051a765ec3d90b5645c54b10a23c9f17114b1ac7514b1470f2b892212e09cac9270d6b384c49995111e0e42e9815c493aea2ea1e816e4ba963489295126e54caf96505b5fca697913a5a44e59d1474c428d6344c2444086910a094e2844c9311e2047525a2a6ca95a5a8578a583e84f1124ba2623c56851a4e2cc15e27c2459715a444970f63583d8ee58c4e4b714b55c28c44a0a22cab)))
(br 91
(br 92
(k 5 14 0x934c48885511221c9e89590a1ec4083e98e15e1384295a0aa468ab)
(k 8 27 0x9f2a251c568bb0e6164268611021aa65432a4b90e1cc4f97d1675c52b0fa5949281f44092e0d24a9712d4144558255575343088724c5985345348d95f55c2bd2b0964a84b8fa12a4acab0e64480d25689ea562ac3e95e1e4408612ca14d19c8909516a4f8b360c2ec2ecad23c2ec25c870bb2b4b88338fa1dc2585a93e2cc0e48f52c1121e41c8ad2542be9e97652cae9650c2544989250e61f50515726630c569052ba1844993d10e3d83084293d1a41894d13e1cc8d05915a4f44086d20a18449c8d11246c21c670ad2ecc704f9393662b4b509630c1a4bb0b52bc2a81fd052964e4a392312e42c59a5620a4389e92a2aca104944290e5692b08d2be2be4f8a14f424a34a2617421c5107f2244dcb592328e82882825534525710870e4ce8ab3644e44f94704a1e442844abe54ca884f92b07e2ac950530b43b8b315f2842543ea0a16a27c4a8f60a2b884290e0fa1cc8d0732eca3))
(br 70
(k 7 22 0xe66384aa8e48c9295f2760bca682a8ba1c41dc5c93a12e1dc439220e26393e2142463389124e5086395d2a246c9395329625c8f2ec12e4f88f1561e4b3012e3588b31c9586527c22d0511e46c9994b24e254428911662ecad10b18e244a987d15616c509461ec2b493)
(br 99
(k 7 22 0x4397627241442c9b93b2464f8b30c60f24e89f42c13ccb0ce1b4478bb13a49c2d90e13e4595a17448c4588f2bc2848288b13e89851d7514222c1d92d27e494828c308a46ca98811664b8599260a65187d05689d0ba4f87d14609f2b4a896513a1b4272e455428cb92245d4b5)
(br 79
(br 93
(k 8 19 0x6a9110c313c5192e1cc22213c950ba28c8710a10e1464b9721465a8a109716a28cb58b91ec2e57b15f2d65244cd3b59c336cba9610212e9e87727217450c4725a2ac1dc3a96309630c134870ca11c28c5d16a5ed590a31bc9104a93d44425d3b08e1743796b2ce4b52b1332962964397b15e10e5c82b48c246bb89cace3381ac472262264b97d12b414a18ee4897252c4089d16a1ac1993b2d6b18c3b4227a338a18975240ee489460d252c8709725452d231232bd47)
(k 8 27 0xd62264b96a48c4285598625412e598e61564585d20a0812d48888927a24c4e90b05cabe42c8293b0e29b8858ce0aa5687910a27625cb30772446549528c2e42e4a321c1465a8850ee21c619571662b8998850ab2740ea4b87f166274508850ba618ad3642be5a98720a12c8893d15a21c3395717209c5083d0d25746ca8e1222d6518792ae2d63f85707a19c2447d10530c8588511222c5092332c5d222156bb84a9aa4948286f09548c9f8850ab1dcc189ea760d6a385596a24c55cc1ad22225a4ab85627a44449a5626648c6713d0de1dc9b8671cc21c9b8b5a762743989324651d7b09112b5a48b1232765989b8558ce2cc4b1132664dca30ab2ba28c4b8ad2e4af))
(k 8 33 0x2b23a88712219cb592315949c952ce0ea21c93a261221c5050871cc5647f0ab1dc49c8b09a12a4e865942096a387923612328e49c55539254928870da1642741c49192a21c938aa8d551c911252568d83b93111e24a38a0a012ab24a99605123ca130c51c30cd50e61dc9285249e8ea5343492a21c339371745aca389519649c8d848b0a4dca884d0ce08e25c9188b0a2284bb095a7a4e90a08712e6591b24e19688947147236b5867246c189189194707a1441c47914246ca6821c911422e97d30c48d3707f274354590238ba429110ceab85589692a3e829844c7532c4792b20a4484384899649c9d843a465aca388b2b45180de899232ac4a96a11b51c4ac870d525c449371462ac3392613b2d661891aae23c3391b26e1f45a8a32cc4948986aa0a59c2689d15a4f4b9))))))
(br 149
(k 7 24 0x558a389baa65bd3d2621f4a59512a64444c5492724b55f1652ac1fd0b2dc28c7b11324a4b49e90b30c1fc4dc9e95524a544b7839a0a4e48694357c5794e2de498af93e20a918919470f624c4f9512ca16e89a9e11b2dca39234fc186859132a62d4a58ea5c428d3b)
(br 103
(k 8 28 0xa385bcc0a8e5fc515392ea224aa94f27a26251c5998126e4e4aaa4a21caf153146a596328e61cc29ad2969b8790ce5acc897116a274ba945262a48a3892a3621c4094b2c693a8e6345195b2c61f459955292262a884793a5149c97513121cb393d24e9d889844d3b4c48288b32c1314ec5793751caa94f27e4f4a48a5a4ea684894d24e4ec3c93155c4e492aca31659d5914d27213a98a224b44b4051a4e98b1e1f4899591961dcbeac6554bf96b07911b28c899274dc24a968ce18e5b85b89896a5f4b597f2aa4189293e2aa8885c8b52aa4ed4f14b5c50b04e4af1475945353b09f156a283e9722042d4b70b558c2bc5ca2223424e9895a89955089a8e49d2510529cab851a924f496a6615e2362ac2b2899512a64cc4797f11b534b513b644ba865aceb984eabe2264e5712d2226b185a93e21c469572aa4b50d)
(br 153
(k 6 21 0x25d7f2ce4444d96e20c6196f1222ec4c52305babea784fa0a24e2ecb394b20aa38b5a7e20a2b51b13f54c57c918ea23cb893b)
(br 99
(k 7 28 0x5acb72764c5550ea2baa3882a4a1845d99121a0eeac96748c48d3913158cad8a3aa6126ba843a861312bc44cad172284c19852ea55454d670ad4144155f2c650cc30af28c27d4d29227e9e8aca5a13148d110b793716a27857c9f14644cad8e618630889a7e85851444caca7e54cb3861193116a38bb48c4b9392ea4f54f09897542c9c84ea262e4448b51462341fcbb49c48c9294316a4c4569271462ed1b)
(k 8 28 0x11b51ca494310e5644089b2a658c19d0b296618ab1632b25fcb89550ad42c29698a8e29c4dc8d0672542bc98a2208349c49d2528c698b184aa8e5bcbb11343446d4503590b49ca396f22254cb38b32aa4c449d3f4f427e518b52e255469a5a5b85b84aa3647815e46d4730c4795316a50c9b94b1d4236494868b52a6af9432924b49b88f29658c408a3a162ac4692224a2bc9f0af137186535272e25aca5a722164f455a76127564a896528a1acc880d5595270c69c94528e24cb79510ea8986aa1a21a538b298623cb893b1674b44c54b0af414565430cb16a4f92548c899372dcc596716a2cca895528a24c8290d2724943a9310af15a2cc5389d21c3d88f2864fc4f8929451162444e8b521a50c989672962ed2325a5c49da9e12712752ca28a3a620c692893aa621c4e49e8632ecaa9710ad41451482b1e2ccb71221d42444a95329623c3f9911662e4a48732726189b95629c9d89f2864b497)))))))
(br 131
(br 103
(br 137
(k 7 19 0x1252ad4b24e53cce892a8e2e42b56f15b2348b91b1250b29989297d2c246c9796908e53cb693a4dc1acb287d17e0de558cb16ea28b38ab3525848d8831862ec469270d6a684889d10e5944bc3590a2dc46af221e164358ad11a1f45b9373644bc2e69c9474cc51c358cb0e6bc95d13358c6c84fa4a26e514c707d46c5d8ad24c326a286b0cb59d51)
(k 8 29 0x1270d630e4ea765448f94d2be0c4274852962b2a294713b2d4488c728c3484e972276568af0a30c70834340ed5506f59c3b88f4ec258538f609d28c578650ee13a4197608f28cad1590d928c57aea1222046a8c71ac49d6b1726193709117220c209272de514868af11e051b163649f0d25bc5d10e1ac63a5e06628c618618b9a762d95b0de20c13c7710e5ac3c86b2a64dc93035a961765787f14b4e4a98b70e6172568a718e4dd1708706b30c8b047ca354c9b8d515e3243550f28a0f28b90d32c1221166185506254caf85249132ca692d0fa2bc5a9464bc4354526e45cab14d28e24cc887717b5d46398f18628e868a494b2b651d532de2aa354da9752662dc5c8c932a2d5512d6296af89da4e0a32ed4522e8d8558a591f25a518b910e13e5d92f18649cbf))
(br 105
(k 8 28 0xbb28e4ac4396e22c5185192254423c972b212237892861a461468d88b25653887aa61428b85d926296658919670692ecaca9e09692b30c9514629c2885d2f25942689110a44c3e95e0d221d2f18e0a7254328bb2fc4bc32a534952ca5d956146156538af0e215451c650fa5c831a348c21943b9450621b4bc879172364428bf18e55c4891a11311e5594b09e20c459550fa51c438a70f220445c6192a10e6c86caa614e4288d26e31c658ea11a0553649b92d24a28c558252661a4498390ba24a539392a25b85392a2a2228751fc2ec878ab0de2bc9c9472b610e4795108a1943a8a72b21764882292e1e44ccad81acab2dc950d928c2e45d9652b61bc6c92617643c53959272544228ab32c638bf22424c998a70bb08729e17c4293945c8d87d1062668691313349429d0f15e5b85d88f15ead8538ea1ccb5)
(br 163
(k 0 0 0x0)
(br 85
(k 6 27 0x4ed252b24ec468d50ea0a986f25c639965a95709725425d3311649c5c8225592bc4ad1b14b2dcb994308918e50c4587348d1f2265145382b4a32ec44d2f0a5a3e5f85f93a0a32ecc3)
(br 106
(k 6 23 0x952245785f96a2c6439530fe0bf2d49318e65825533244d59692ec958791264bc5f9430e620c3b92727c254544bf16e49c3c95310e458a8992091254c311a44c5c89d)
(k 8 27 0x4096e21c648a692256c8f8af0b1a962bc1a85d94e1845095f0fe2dd0d11f24c434b515a29a2bc5aa6e15a296508b512a56ca894d28a4ec9c89154c153122399b214e4090d15a6184f98e6585693a05698e50c5788516a2549594548c9b94927e1b24fcc5a4a2e4ba9a72922546ca3e2244684291f27c48d5126e1b296892a4e2d53b13b13b30c5393715e99861858d1f32c594b912a2d54d0c1a7e4ac6493316a2243f88d272a98a296e2663643f93f29a54c5a91f52ca31232a22d428cd94bc2d46c8af25e28c4794311a2dca28950bb2e44e97e14e31cbc87b2de56c4e9252d618ea992313f52c31ca69922fc8b8638bf2de1f4938850f61d44489d15a52cd911a8d8364a12e24bcac82ca5d9962243996f15e1445b84510e1966c86d514468ad1922d4a185da722e43255b0fa2fc285790c327513))))))
(br 133
(br 105
(k 8 30 0x25604294e22e10a979660fe3b89584d604aea6e58445cab0854f418eac88329e2e88915932c5190527c2848d09f2541569b9262563089ba9611e2625242395922220c5988f5844994b25e54c8d97613e9289595929a52c9696f2b64945581744891b29d1730c24a4f89516a898a594f2264f452d372ba15cb086125646cbf06b45c3b9112462ac5d9672365387b0e222c4194b2de44c4988f17e2243e8b524a2cca792f26e234b90a6a622d410f53d170be48c958a32a24c431c3995529a52c9185925643a6e2565586ca260c70e646ca988f1562ec4190f2d436a222ea1753d12b26e52c5f94f10a2cc8993d1144f4898ab2de31d650871569284a8ab14945c898bf25e10eba91a0a745c8d8c730c1f50508520a5346384b4a745c24d2f0aa52cb78ab2e4b7)
(br 101
(br 93
(k 7 23 0x1063546a92a2cc918c90ca4b50f2b228c49898922131254448911924784aa364942c62e25185f0fe6a86716627c9e8931421aa5b85bade8f8cf0952d4355130a199233c4f97e01bd6335244c3888f1262ccb7a3e2fcd513e5845b91727a48c8709591345d530a120a44c5188711f24cc711721e4b49d871122122438a30ea194538c712650cad)
(k 8 28 0x2c66a88f16a13f47c13d5d1124b43a93322220c649250a3604cf0ee14e32416a539512ba6a8691121ec3a8a88519221d4828690fa10a574d5136584cf43c1aa4889534a6051b0cf55c0ea414a11132d4c707f19e23c8293d23613c4a95d21e324a696e10a2845b93e266a78a48c713e4ac8d88712a8b82843aaba604428c9122254828cf0f4244bf10f16721e2b4c713e0f44292b12a2fc648910ad33c8dade1cc9691310e524929371264f4a99221fc214c912a1dc638ab10655ca796f22e05a3a92b1120d52444394f22e4b4958792de5f8b718420a9291129e544429312564b4ba96719e4ccac89111f28c49887a362262b53f13f30c2dc8d8ad45c214638a32264484f92a2de46cc08c72fcd9))
(br 108
(k 7 22 0x751045d8a32043488d0fa4c4339170de071122928850871d43586906f26cad0a32fc2ec5d09f30c24eac8bf2aa5449993f10215a9b88d2625584f91220a4dd4d13717e1e43e889136614ba8c708a534b2a5a2fa2443a8b315a43cb895129a5b4969652624e8348ab0b25b8988a98c72b49b93f11a545130ad14661511)
(br 99
(k 7 19 0x1164383a9314147313a1848991b0a9a6e46cb1949494604a311f4f458c4da5e274ab16e594448b916a5cc2ac8b0448e62e4a72ce1aa4949b0c915a4ec4d047a3e1025398621e598519592ca4bd1113d44d2709d1122d43b85a89d44c2748d15f23c4b49b22e5d88f8ac9372360e6928a306919c47c772225698511244c6a9052ca1f55d)
(br 93
(k 7 16 0x14f4c4872ce2aca9ade2cc438a31565552508f59427a2e8ab27628c4451349c53c44d1127629e98955292af89e9312fc2cc2de92ace9685fa3614924e4b49d9668b82142a63fa921a56726213ab9a1e0b90a358d7d087149274d51564f49d829aa620a186518870826bc9e86749c49d1b07713e28c2793b62c19c4390f0e63d89ea2e8f85a8b2a26324b7)
(br 77
(k 6 19 0x8d9866484b08543c3a8870de5994f1122e45589b97e1374ed130b92262cc928bf13427469cc3172988b70d214d275110c91061d43487710e53c5b8b914e4589f)
(br 90
(k 7 20 0x24e4e83fa6e5993e15a0c83d09f0d627889049cb321ca70b323c49c8311b4945b8938ba2662b52f08f93752cab1272fc47c9d97f44c44c52c4391324e59ade03aa1e1f4b32365cca99631252b4489131122dc85049cbf1f427d1f16644cb18a715a29649c870621124945688111e46c9b951214a3)
(k 8 27 0x790b60914dd3749d1f2fc3993b1020ae59827c912145394616726e51a6616607328c852b404e5f8572ca19c3e93b0672cc538250c218828cb31562fc5389120c2143787d1342925190e5f4da9992d62b44f98b2764f51f1661469289e8ce1272449290f15a4ed311274cc1cd172266181bcbf0f61d4598810a32146494f15a8d82b44dc8510e23c2d9132742e94f1563247f051881117087214732cc5f8670fe17e5587d0ba20c2d91a0391aa49437966244770d221e23eb293d26e2fcc28c913d554baa220b62ac8883d0de1dc3497311a44c8910f10e5c89b84dcbf1868f8a716617e268770e61a44289ba2253c2fcb92ae458b7))))))))
(br 73
(k 0 0 0x0)
(br 85
(k 5 23 0x14b2764e49186128445c509b20d6a190d262494b285f0ca5d9571962cc5c8b52a24dcad8c7)
(br 141
(k 8 32 0xa14bc8893b26e28a2264dd332a653ca192b1b22768f8514cf57c25c5b8a72565d8d51513553b13628428c9d0d523455d5f26630c478a710a5f45b8d9163554b394512a9885c8bb1862e89d85453b204bb8c33065c4aa9451aa5f45089532c56c988a113a4cca98d51374bc468d929e50c9596712a888a493318632caa8d9137414b38950ba354a191145c2ec8f8d922e274bf2461a62eca78d511e2e4568b52ce47c5f867a2226e8b8c324650d4713b23e30c5189d15a1a4ad8af222354508cb1b2638274af2a22fcab8cb0ea47cc943ca6925)
(br 135
(br 105
(k 8 30 0x1450b732c2f87714553c41837a562cc5f8b28ca2bc2565d823cb34f4254b729c9692b25e114b285d2ec1e4b32d658c518c190e2bc5f8fe246308538d61d42dc08126c5f87d2722bc9f25447ac212a2dc5f84692289813e4088f0e65d9121962157d13111e5a8598b717e50d370a895925e5da1a12a4b48992b09f4dc4dcaf2fa1944b50d36426244c9f31c12a5daa614e14727a539592661d48984a9b21c4810a125a5143a8450f622c8f12d28c23caf1455f43649992d1468684394754c514bf18e618a392d222316117214a39864dca79132a69e8b306190a998890fa20a3287b0aa1143b8b515e5c95b)
(br 137
(k 8 22 0x3d8938b72c65c4b32f227a4cd1f18b54c56d3f0a3b1654d3b11f18ea883fa6e26c4f41f4274bb2de56cd7ae6354599ab4bc2b6578b31731ac61a8a13a5145989da5e47d9d1272bd6b2fe57c1ecbb2a617649ca304da66b9899a6e0f62bc7727e272978a2a96272ae899aa230a5751f0af1a56708d176214a989b13a1614cd450af49c234651395b4ae97513930c325654344f46a8810811864ec5b8b3514cb06a9792449e90d18e1765c85796a2764685b4d527416a9da5e27663cb30b32dc4149b13732c1725f4af20aa2a62165274978af21a414d9)
(k 8 33 0xa35244444e8aa9652c29e92d2de27ac89454ec4ec32ca2a7aaf9490d22dcb98d90ea9b9852ca32411a5f51f2cc2e8c32ea4f4b78569372ae5bca4a7620c4d8519765844ed4511f1ad5913126e1a4b388f92e2ecb68911362e49e9571865154b0912fc0ad0ea5549b8b91ecbf87d2d62dc4b84f4cc5d8448b527a658598d62fcb1a2e1762dcba91f1862d46396b2961466a87d25a59c9895717e4dd2715b23e4382ec618c94ed0d086a725249893328a4b48b93d0ee18c56c832ce4dd4706b0a305f23e1dc93a6643421c6f1372dcab96618e25c938a32ae5aca3986a982928fa66514ab88ba6e58c524a327e28a6193124e51c63a0a13d2662664091126221cbe8b72cc828bf2964dd2f)))
(k 5 19 0xd90a112a99a8a4445853d10d26c5988716a13e978af0d91cc1cd232728b8a3a6e31c5f8b9)))))))))))
(br 137
(br 87
(br 123
(br 103
(br 101
(k 7 27 0xa0a7a489752d253c439532a21649a96f17625c4c4ad2ba15a54c73026cad06f245310c62151b22e0caa624aa324941226a91729e1fc9992526e0de4289893625cb39590bb2dc2b95d0e6a28488a092e5a887a1a039a724a8bb2c42c42c9120e64644390d0d62c4569922722b46493328c1ccb3)
(br 93
(k 6 22 0x7b28a2549a81705626c48a6221e1f8b70d669c9285cb262cc4e54f2ca4642552711909d4950713926a9d81757d1634d46494116e08e498c789e24e6054729e24e8c8499664951b)
(k 8 25 0x3d8244bd8ad2a68d8a394f22e4ed3311b10a6a89d98e2d6599260f6c983d8ad1cc8785a53b0b34dd3913716b24c51d1b13725c8787626246c24cb510a21cbd8730b30765690f12e2c55d04ea363b82753513246d5b13513e4e49d94723245c24d251ac2744b8d50e651c1ed3b20c1ed351265bca9a8a46c2e8a291251c1584cc732624f4d50b10f43586a932272568a092a2365a843c4f93d0da3245f15a236598d50a62541ed994dc2742b5312141ec9c9452369284e84e9aa488398954644e49b97b2ba5ac1cd1b16a5956d28c0ac2b43549119221c4e44713e518970b920c1984f3069382389b93b22e24c5683ead6299a709f1062b47b09d95a8d8599463221d4349470ba4883d84b89e5b81ed450ea4643789511b2441748543c9b)))
(br 91
(br 139
(k 6 18 0x918beb587b15a59c508508b9434ad8a288326c8f826cb94cc5142ed0d17217d2707d1762486490d32c47c4998e0c9515751332d44a89e84d9422e4d5)
(br 175
(k 6 15 0x42a1a938e309e1463989727a192658bb0972b4324306174554d403256ce311243cb52842145a8ad49446c6489f16a32cd51512ae4f49198526643c4d4d52d249c49ca325428c3e9720d628c99)
(br 145
(k 6 18 0x4489524e26c9915a20c3184db062a61314acb916a255630c728458c448950d643d79093354458c19920e638c6390e1c68f86a8f610e4d4bb)
(k 8 29 0x1390a793d2144ad270934e48309325c658358cf8d25d84d48932458c5153127a5c85893d12e47c648b95c413953cbf99667c8f97b14656c3d8b8a362725d8b528421c989352b407a2c85cd2b2144a93207d4ac9a83ea7225d0f1064b97324a1060f93d27213eae841866106d38958d629a2388d849a9a2c84d8f612e5cc8b12b1bc5f4a312b61c5e54106a92646cc90c932c4ac4e4831924388d92b464534449761c65684f82146b25c4a86f1464c8c1a1e18b2b4a692b26230a4c90d1920da588552ea504b4836a8a1c64a898a1e2843324e45d86d0f2269aa3657151c674429852da22c5c86aae256406a9ab062c654d1f0a115a928a082f27c2e4c91674644d5790b510a464649411aa26c5c895266a685689749c316b988caf25a49a87b16d504c391f4f56b))))
(br 79
(k 8 27 0xa3851cb926e4ac5307e5d93512a1f495a4666c2ec9309718c2ecaf8d53bc172458932c457c1f9370ec12e13d2b24a43cab87302e4e48fad212e2ec770ef16c5a4076718c98934347103b3544c8ab90a1574ac55d71326544b490f6542ae988a14f417423e388872eca68d61c63c84999322c56a7602e8d52e44a88538c830911234aca312b1411aa4590d10e1c69d89d0b61724b96a10a2742e88709ea7660c439de28c4193326e57cc90bb17217648c8697355c9988345c24c4ecc5a8e55c3f845b065bc3984c85d13a0e63a8b508b214e3039a762d84f11f45cc7071b166742ce38976354274c91724dc62cc717117148d79169285071572cc2742ec648ee1662887d07126a4acca9aa13ab48b10d524ca883b10622c4344e8e65ac518b526e3d857d230f22d4bd8330b62848692b0de20c8f93722e2cd2705317220c3989898e59c9b86f1c62cc9b)
(br 106
(k 8 20 0x852722ec4f57f2ed4165c4dae64dd3112b4d49332228a4e45d959145504b9a761352762769885c93249a360a324c3d86f17e41cb388329e3985153b19217e9c8cb18c2765944e9792ce2e4378952ec4c8a343c1d44e53157427249ad60f65acd393947c26a5bcae8992d25153b0deaf85c93b21e57c658e31469985da4e0ef24c4ecbb20e1261f9570bb4e4126164992fc2e4ca8bb60c938358bf2725184ac590ea378634bb0ea49c37abe0ea24ce348c5045149e96913a9c9231321964d877a6649d17)
(br 90
(k 2 1 0x7b45d27)
(br 74
(k 5 13 0x4d4872ec4986f2c441858a362744290f1462b44893d)
(br 100
(k 7 22 0x5d43d88b112272a29851652ec8f89d09d28a4292726646c1768ba3223e4984343da762749988323624c93a6a1260aa4e8691721743e86315a2282289ca2e1d4bf0a110a5989a9452ca2442ec930a61749b8ad48c5e42464993b2142e4350c6172ce8b10852442e8ad09347cb38a109d1d447c550bb22c26a3da367788f9230b65d4ad91b0ea4d4568a131c4ec9c93323e4ac489271661eca695f08532ca3)
(k 8 28 0x2d21268b92b2c418e22eb28b32564c49909d88b13624c9393d2624ca4622e5d8ea132ca8388992e424c2ec25614164a3059a4a43891a1e05908309917e4c9263bca09172d6958fa2283512b1b4508c0a361ac458779362cc878c70932ed451171462a851424c7d38c8d9270ee25c24c3a97e26c24c832be0762748712343c60ca109e504598a093b31c21cbb4d4494879391422248b9410de26c3a8b32141d47186f11628c9d93524431c598930ea5684399608311245c2e90d1321cc459621f426cbf06a4dc6586590e4f4518911661764988515a1147b))))))))
(br 113
(br 143
(br 86
(k 7 22 0x1549f05a8950e61d5591574949d8cc99e658414cb5444c8ab97224a2ae9e88b15713ca8899276358b28954444951b08b1261e44aa6a1a5196ab84f326266c0899a2240c9385b236348b588284a26e4f8b70b25744e8c5a4a2648d93b1572d49aa6226a4fccf16e66c4989917228eb58c30b64ed3d33a326d484ca2260451c9d96326e98865a0649c22c9883a99616c9d82a8755a4615374e451d1b60c21c2dc952ec0b2348b513225491)
(br 72
(k 8 21 0x9994710509f55ca38852f628e21cbb27632c4aa7a0ab2e5371651b20ea828ea1bca395731224c3689914220a5ca7a147355790cb3a29b94d574564bc8bb24e8689789d26e594bcafa16f4f4b8a46266c089e89ba0aa883887716b33c4392f0ab25e5d97b09922c51d3b15725e5346a9d14f42aca3044afa5949293b12e659270b50773553712a9c849c196d299e5a83789d1630e49c9a1142174a38b935451d2315928e48d3d12312651d2507d41531)
(k 8 24 0x730951763a9650b290d564b51721962c6b394724e2ecd513746c4c5050a30b52ac5fc9c84fa76658af99e116a39630cb2ec32c6713b2e433c3a8bb46c5745d89527a9789e27233c2ed471869284f93f37a4ec9197126e12ab4ab24ec91947147604a7a7202d8e24e8b5132285a925e142255051351a40faae9394c40d6678679565a44a94f2be4150313b654564b493712a4c4bd95f44444425d3527e8d821c4f13e92846c81a8e4ec559722b24c44e89318e2dc51c988f22764286912a26427cb94f44dd5311b49d8317127e4941d45ac850932d44a891a4a5ec93a721568295f15f27230d7f12516a2d85ad3932c57d0d2a605632c22c2cad64bcaf927246a385b86b15624aac85593a04a4a8b90ab4bca9a7a0fe29e918c310a2ac5b8d513d254bb14746d57)))
(br 134
(br 103
(k 7 19 0x9d1f4af93f3165ec498d51061749d858946126274ab09f30642833a3607d2d4cb09d26c65458c9cab25c4a384105a1b42e94508a1a41d56d1aa214710750552d48d8af85a12ea098724a08aa28832fa1a489025c9f504a386aada5143c88504503499)
(k 8 25 0xa309b5cc9184d96a3a89a9563b85187e24c272ae88e57c19c6303792251c588931121629c8ae0ee9d86a90e1621563e84f3421a42ed790f25b84e5b50895e4850b14444d4509b210a0ea589322be4ac2d45b92f284559590b528c20c9b08b2ec4c46d99129a4e44c9222625152308b1864e45d90e9389c89116a2c4439871362ec5586725c0b74ac6d9812b2494b18bb5944f8ae9270d54e48885a8994d4b287924a1c4428cb2b23a98d5a41764f8b99624ec438a29321472c451cc18831835cca998628e918b549c1d44c90a132186958912e227d5f0bb10ea085a9464e95104c8b526c928cb1162829d89d93a06f51d1b0e60ea9384ec20d1b51cc307548cc7))
(br 152
(br 119
(k 7 23 0x24a4889b3561163a8b52c628e6d8ab091a8e938438931722ad2b0a3a461f89390616a4f8b888757455c731112ae5149e93b4e451c4f9461254e49396213219cb892e14155cac9761b64ad1b09c98646c398b916a638ab88892e10e399672ba4e436d4713656c20d1b0852ec2ecab13948cb7)
(br 147
(k 7 25 0x25e574ab23655cad8871162ec2645596e36c589a524a13521c4c8cf24a2ad5f13361d6306f0ea2c46d911634494850b14642ed230b99222e4618b72462643e9351426a81acb507729a4649b0b522c5b523176a3891a8a0d92dc5895b29a4f4ab9192de4fc5184e95616ea3a562c69b84bca9947246b991135a4dca689ea8a21d39)
(k 8 24 0x4d84dc8d932274444ad1861231428292527c58ca3972638db15629a5882dd372d44dd9513b5d458d5f12228e28c1d4244b51034143e8b132c32c850a356c4fd3b1375740ea0fa65a8e21432c5d2ce1fc88a662a257c6d96727616a9987332a4949c95d5ac51c4c8852dc4fc2149f12232d4509746ccf0cf0732de54c3aa6e2f2a38974d44dc9c8ea51c5b8a333c2149d236082b884e8a209e2683a8d226451c3d3422e45087313f4f4ab9aa4ac5d831e55ac66f42e94715d13c2d49b34e46c9d8ad13d4ac1224eda713b27c559ab2741d49e89d16e5d8b694527a575231631765889d88526e51d510bb3641dc3e8d51322b4959471362dcdb02d4678ba54443ac616251d0524a515030ad89d664d69a93124dcbe8adb4a1d4ce8ad16a2e25f4b136a3649d9514e52f)))
(br 80
(br 156
(k 7 22 0xd528e48c518cb1624f45b96b01fcd52dd370a3ada3546596916e28a42aca2a6b884294531c595070ae9532225156528e6941d5272face83bd651aa53d3b06a8a2a6e5b8ab58c3552f0b713e13b5b4b12d436c6a96b0b216a4897303d5148897d10aa68978b28b5675331b512f07549c4384d16e6a8b6a7ac884e95b18121ca38674b496149cad95d19631c9fb06444514c0aca26431d3b29a36535)
(k 8 28 0x8903c8d6ad29797f07948c49ca3ac218ed78b5a9e2e2958aba2213f2a6e091129e57491a6e4cd3d1711f459435595266515791052ca3544a8ca91b26e36c5b97d1aab69455041d49b92f3624cc169451aa4154d1416041d42145188309e1749e85b176141041a8a3eaf26045515a8289e8822da1e8828322da4e8a28f228ab494d0c41411b5050fa21c2c85d1321d4618ad3645a827c699625944e85ab2219149ce69c14ac4485d03d0fa3a889584b51f4a09690e60841c82d132354b28590ba2743115a0ea5d83e8b56f4515b5034af21d5a9049c6913ab09950fa3c83c8821276548d93307d0ea1744a93b26e5858129e2d29f8c0a8e0ea3489390e0ce0ce4a8cb09e2749d8832820b45d8bc8721646a86951415d654b10640ea588f22a8958c31322dc568413640c45894536a0f2b280eac087a6a4438695e41d4d917627488b3a0aa9ea6a2824f491))
(br 179
(br 53
(k 8 32 0xc09b6938c32a632cb593b28e13c51d1b1a61272ed2310727c28e5d8a9b0658d2f1631cc12f6fd830d55942ecc331a5f4264c18952ae918918aba5e5947709128c6c491aa65cca994d4bcb6981127504b48bb2ae156cd8c315748c4fd97153634b096568c66c91af632c4bd3b12f2aea885cd2f51c24e9193b2a677881ad62fa25e3f9352ca544d78ef28225c6194727649d334e427cc70a6858d6f4bcb2a7232c5353b2d657ca395133c21ca29612a625cd88d32364ccc69712d25348193b2d655c9195127e5f4a396f4ac2c6998b99411322b4265034bc2e45d12f57c6195310e4ac41d3b2ae36cac92305ca667784d98e828a695f2e227c9c98531a5bc9d93307d51cbe953153604ab899ab213eb28939de48c274d516531c4d4b910a888b89572d654c4ccaea8225ea8831a3612a918b5aca634a28cda5620e9d8b5888a5e4ec8192b1b6a38998db2ae4fc3f93b0db46c939de186638b595133d19)
(br 35
(k 8 31 0x20cd51861243387116e5f4a38bb19636c95a829c93a3642c5810ee164ae87307a32c13e3e92b0ee32cb528e2ed351391624b82d8ba1b41063f8750ee3c828c9d21c10e4e85a855a6a5891226e12e5a8821a40756053909f5745956d038a72a69790d55c48d89ca8e5d4a89321125bc355590aa51c6592b0992dc2ac63d6325613a4b89f1962ec3482a9129a81f53913e1a95f5142249587d14632c3a90a2c651cb90752e226495a0a0a222424e9c96208a4c88509aa8236c8d8d51d44bd050732e45d93613a256b28992b25b44bd470d23022a84f972306535851415d44e44d9aa272b88854440deb585b18662c4289910e17450527246164bd897a7625ea386a99624e9591b24433c26d4129a4fcab9070914ec4bcab0ab336b189997619e36c3999b5146385d8a0b369389796319e21cbd8730b64ec55a6e0e20faa28834ad19)
(br 62
(k 8 19 0x1746d8b283993e1de31c9b4644bc830851b65b88c85627e5052309792213c5b14d2ba8882c6558a31061cc9d84f27c4da6a2c68d8588752820ac2285b10e58ca68b518e46ccb11b2b64449d8430cf26c4b8871861365189999610a918418974d431c19cb71721643a88718627a8e276534b6899aa232c8db1a09f05e32d3718610c5585b2de40c419112829585345a53528216c36c750832ad2b0ab33c5052f2b226c63c9131a48c3ba4e26616230d2b18e33c4f841aca274710233541d49926626e17893a462243b84caba2dcab10a03799e5582b27648848d651414d46a95d29a4ac4294556c34c1d54113e35434c8311221427c4f1224d89984d96220e918c71aa6583a8cf0a30ce354ab16d5346582da6613a9d92b2d539)
(k 7 20 0x2146a8790e633c5682f12b25c5b87f12b21c20c9587128c30c6a9220870bc990cf11b274af89910a25c30c588cf4ec5b9472d63b8568cf16a2c4a08990d216a489452f21328c9b615a33c9f0870ad25c41c9132c66ca096b31a5fcb18432b64ec3482a8b62464189f1964ac489121221aa1d4588892744d4ad07327cbb04ea6a1dcb9))))
(br 188
(br 53
(k 8 24 0x2c6b98ae8972065bc9f96910e2e697a3225ea696109f4d45fd3d09133c4bd1b0b51622dc6791b49c49c4d52f44425eb598e4f4918ef594b78a2b02544998d33064fc5853508b5cc33dcb20e266b589999624e8d8c709b4bc46d031331734bc91a0a18e33c978d526a2e4ac93d24632d1151c1dc3f88313625c8389d0551d42b86d82a92a4bc870de0e2254c30ef1b2348778c30de1d41691b20e20a6d8ba20a274b90388ea5148d922162658ab90a20e254489aa181112288428d234c2386f13625c558d50da0b42c9072dcbb)
(k 8 26 0x1b4244bb3549391110a14521499159114274b50992c429a6a9720e23553504516a4485049d2de1a4ac8ea1626582c6ae93529a21c919061564bcaf99b12636c7794f16e31cbd96b13616e659110b513a4293e15d58c2b08c93e4449a92e302a08b1a06112ae8de20c8194112e2364989b99e21c2828c91b36c4bd3f0cf24433d651860831365b8b118640d3312f62c4dc999162ba2824d96b27c4d55b1452061469a99612f1368ca46a384e8274db58c7309914726a2dd1b1221062d92310e22c618a089136c24467a8a2324d4ab1b2938505192a24ccc295d6347d))
(br 155
(k 0 0 0x0)
(br 197
(br 62
(k 8 21 0xa39572de5a4afab61234e4afae64fc5844a8d532a515711b620c584b70cb33c33c9aac626a8d848d474444d4919932ae164bf9192be1565b9471b646d270b9a8e55c888ef1734e46793e1075cca98832fe33cb892318e828535393224d4a391b20636c88893a322152f13f13948c398c19472ca3a8970ab49c10e9c8c722c4e5710754141d4db09132c12293848a768d86552716e09551cd54442de60ca3a5e36c31d2327d6d09caae1b69394728212711cb512e25e4f8c30939061069c8829de4cc3bc9f30e46c6d9111a648c2149389746455d3f31e25e438ab2dc2dc889475852b)
(k 8 26 0x25e31c4e5730ee2444b96f1a648d730e227c9c953256504458a316e2ec9996315312e46c8327e106638d351c106978ab08e1dcbf89735e34d5702fa5e2d8588851862649d05b15648c8c90e28e4ec32e678774fca68871764ac58d5713a5fc91abe12f51c958b72fe48cb79aa08330a5b8db13a31c2b9230ee1644388b0bb25c25c9904a9aa3a8bf95a29a9f85599e4cc2b43b82393225c8d8a319e31d6f0db245270ab12627449d2316325448c9f13b4cc064b6897282544018714640fc5b12753420d1b0712645c8499220932dcdb93528228c8d8d336248ccd983266266a395f176222b784ba4e9586990e31cef12f28e4cc9a92716d2d22da9397f4e41b43aa4a24a19e3895a24a4bc871711762445d13528e27ca6ac209724c9d15358c2ecd312748d07))
(k 8 34 0x1065749c92735a2145b4d909b4e45589f264458cb2d636caf9a12765c45899129e13295933594505810b163416c24c9d2d45bd9504ea4e46cb1933256b085144f8b148c2753325e5c4349955645051104f93a6a89c89d13e1d4888b531a4a8a289c93313e264ca85ba8a4acc894f1b6b28d51642b2b285aa4e4ccaf91b2e2444aeb0a09c96a1e56518306da4ea092f0c748c2acd32364e81a5816842f660d414ac6051104ec712569cac216e13f48d392c410734cb12561e85849d3066046044e8ea1a61e9a1392162d8897a561863c92a9a8605352c25c841d6525e3225a98d28e15928e9caba1646d89530a214415450d5264910998ef4d4b289aa565a49189c95b0b661cb495d2da634b889137658cca96541c48cc725e2155109f0aea4e1b691a8e46c565331bd4ac4ad950b91690f448a8a256428ae96364451d851055c459458cb554519)))))))))
(br 119
(br 108
(k 7 20 0x24e8d96220c3d8892ac594928da26a2544489b1425d8671461f45685d28e1564984e4ab9621f4b6891a621ec1649727a26a888390b12542793a0a12ed7508f8a30ea2844c9563984c8671421f44485913543c1a8ad0aa6382729197d2be2ec559621464a8870f61a4448912ba1cc2acbf18ea282a84d4ad1cc1a8ab0fa2c4b7)
(br 143
(k 8 27 0x2143d85c8a10ee0ea4495618c998558f6648ae5743255f0ab2be4596313b2fa1746a8aeabe2149f09716425cad0ab48c3386acb195631c339a732659c9390e2ae13955c5a93b2ac2c8d52a657cada2e43c22d470b91164e4730671051726487712a2842e4ad0931cc5889f2be43cb7048aba27c2c47b2720a24292718e236278489562b4a304387b27449c7518e54ca389f0ab93a49caf83d1ac4289f9334ecae8771392d651c7f0ab25407a13c5b0d64984e87b2b427228c2d93a4f458a1e0fe2c48b30c126929311174f445cbfa761566183f972172a383da6a2ae8d9270ab27a5b869d3527651c3f91754cbb)
(br 99
(k 3 2 0x98a7627927)
(br 93
(k 7 21 0x2e44887f10651c448c325c6b214339871225c4388358a64e83d95a1124a830c9d172238691360be13a2544b91107226a2e8d60ec3485907515c59c8527c1a43a87b1cc0d64a96e25655cb39560a0a66359112724ac8d85596e26c9eab62222743d89994146c928ad98627c1dcab122414a113d26a4986d85d18613a3d84f8e62dcad83ba8e4145c83d9564e531)
(br 80
(k 6 30 0x2c49a96228ca094d0762452710e1a42d93b15a1743d85189e22c1ecdb12e0f42c4b50a31fcae88511246c4c9530e627c5b8ab)
(br 88
(k 7 23 0x9f132bc90524a20c4388da1e2ac9d92b2a645c13e4cd510ae45c1587b62c4cd671532dc4c51125c2624b97213a12a5a4a2a7a62ca991b49c43c939352e20acb793b1924ac8896513a3e887ab629a30c418a30764ec498ac936674b38d309d4ac3d95151c1d4958bf8ac89da46a380caa61dc4d55b29a45cd486da660b22d56d17143c8893a13a9389992e13a51cab9272ba43d3106b2461f49895b21ea296927a0f539)
(k 8 27 0x5e5475bc2625fa4e26242851c6b324355390db25c49cb92760d68b8bfa6a53c9e92b33a59c1a87b2744c9270ee0932be6194612730cbc8ae06b2747f10722c5b89d94722e2ba28d191174f49387f21e57cb38d32e40fa498d30b227c8905b2f228c7303e9264d89c8731862544c87f24e1dc5a8b736c0d6278c593920e6a84924e25c2456709715c49c730fe2247502392b1360dc2b89f51cae8b713b25c879672be1dc274db0e649d314cc2622b88722e558958b2a46a98ab8990ae2dd1b)))))))
(br 109
(br 103
(br 134
(k 8 23 0x2242b87f1ec2c56d0aa2dc4386903e92e28e348892b62acb51251740ea3b9350fe21c0c87d0e626a38897a4a25e938b32764e84e8a3a4e5bc49d372ce53c2f8b31962dd830b524c0791123d9924c4299830d232c9389283508a49cb116e4d83787b0ee0b54e46492e5c44381ec9d58c192449761664984e95613a4d89e0894e44d48d92e574ca96524a2ec2746d504154a2869214399912b653d3324e5441d9530b26f4ba90f1454d44d5952764444cc8795d2ea98833a4a10aa082c5454e4594baada24c99)
(br 141
(k 7 22 0x930b889faf26bcbf92ea884d45f49c07d5456f0c94ec9394d4dc5354f13550440c60497262a2ade1f4b198d2762c43d87f13a24ca7945282126338b76745053316d1122a25e5372820766594f51c4284485b92a53c3a9192820fa4993315631ace8ad41453511082ade4cc4e96609d61525)
(k 8 27 0x598bb24a2243e89559c3185106e0ee4283b85b1fc2783b27e13e9381e47707f11c9f8a61275ac6f097b0e43c9f8ae08e4981592726c49c8709b13a1ec2782b1962b42c96328e2ca9a93d05724e24ca38994c44c44ea72262464b31391392a2279114bd370cb15a62c0ee9a85913929a8893d24e4949d0791622643493f19624493a6224c9705915a5b86b0b58b3136464ad96d59c2beb582658329a54c5d8c910aa2a4e21c2b44d96e0a69f93b03964c54ca28b71264ec5da822a63b96f16713a4cc4f8bb10e25d4f0b712a1d4cb99616e278a785889d4cc7b0710ee0f63e887899a8a6593d0cb4644d4ad0b5164264b31452dd371cc19c4b84f91909f4bc3e89ca4e4a84a8da24c2ce4499213e4e83396a27249c5307524e1149909f13c1ac32d3112f19c17d271314e49112f0ce5d8224bb2dcab)))
(br 93
(br 135
(k 7 16 0xbfa7aab8a2a4e358cd9424e82884ea6a51412ace28a8285f09d10e5984e9574c45b8bf1512a62fc9d95729e26aa3a3628a8c89885fa6a2dc9983b28a21450a1a28e0eeab9232364d4438979670a69389ea3237256d310952fc12a93a661165b85fa1a2ccd5)
(k 8 24 0x28a2ac6b0fe0ce3983f97e1562f88b0b1224648428b213ac584a8e215f31648cb0afe505670154ab224b70b146c1c4559222cc1b44289d28440c5d02ae9890e14c598a112e62c8d93a5689895b54c27442869157244254bf0912ca1645f19269c598b72366a8508910fe46cc38b71624cc4b8ab262868508489312b24e96709a91b1d4448a10d2ca89ab0a03f1645990a27a5442d1534944e49a83da7aa285154d24e4ed0d04a88524ea687627a4c4ae987282464919530b14349289ca6aa38448851261fc9d8588ee28827ca28a22141e86f09f16724e51c572445f86904f8d66489321a2ccd5131236284b703a92a12a3549a83528a0dc911621fc2546717e24c0ac388ee1272450d0892dc254a12ad2f))
(br 88
(k 8 24 0xaba56a987725e2722ae97b0a2f2a784ba3259425503264af94d156434498590fe64cb89632de27c64a8a12618354d0f2763989a9394fc27c43d451574e43508c92e64c81ad210f1354bc1b44aa8a4b855aba2d2819390ab8d6c2891aca0e65ba7a25e4f42750f21a40d5b0bf18f5144dcb4aae40caca4e16121e9a91923618349c9793751428a978b50ea534558a2a4e2dcd791130230a9ba720a2a9a61c9c95712e938a6a6e5c49d83ea5e868a2a7a1114dd314cc2841e49c93f4cc98a4a12e0ba2f233a5e27a878e88ea54c4f5710bf59419cb507d2669f88787a206af88796e2624d49595314262d2704ba721fc8196507d1d44f871264ae91908916a8d8b393117e2852514513232c4e5310a6a4eb284b9394d469d530a2a1e4dcb7b0616aae9710794950d1594ed47)
(k 8 26 0x22255c4bc0c64bae663c6a87320630c63d2714129ac08ad90f4c42be93aae24e564b893b2fa214a6a221572cc7312625c9ca6248c448c912f1392fd730d54ec2cc2a87521449c8726a26a8886aa06099aae514ada4e40cb991127654c9193529e61a7a26255c5092f26646ca789b0ee19c950b324e56cca98121a4c46496749425eab89732a5a4c391113d26c5f8b4a4e9f8276a29391264cc5ccd50b30ea40c851569e9672221f43250d33e27a569312362553702c86a8ea9e89537229e2725fae624e2b44a9426744289ea0659c3e90d24a4d4c093b26ea393a32c2b44884f8f224c139510ee43c1dc7b09d224b509e843afe48c1f42b2338912cc3a8c90c914c1ad5b49c0b4bf0a3937244a29412ce9f82453d17e24cc08852b24ec3e92355c24cb51391ec9d20a0fa324b895b27e104348ad2468891924a17f43d531570f632cbf8772765c49294143449cab09e93a244892a2b28b7))))
(br 105
(br 108
(k 8 27 0x2acac89b2da1a42a93101f2fc879470f21624e5370fa25682945097ade8d848c239564a83b93724643c730730772ac3507722443c979371324885585592a4c53d1692368389c93b0e630c4d8ab0b220c2ac8910e6381c4751865049892f0732ac30c4f08a2724a83bb024d430c9707d12243c9927431c978b112b41c9b861a362acae88328c4d43689b91b1564c96e1672da57cae90d2c228cad89b594979750aa46c9893d1354ac1e8c71126145d88316e30d11)
(br 93
(k 7 22 0x5bd670854c4598a11514d4c59612ca0ee3989aa6627a0de4ea2e17445c4c53d2a243c4296e2a221492897ade594caa1a25645c869862ae8d8448870732549d85312253c4d8b3186ad820c9d20a4d42e87f10a2543488912221c988a116ea3897897a4645c2ad3310a092a383596910a4e8248ba06b1225588519620c870b22b639a0e044a5e2c47510a8889183893a2cc9886920a2144897222e4c4bf)
(k 8 22 0x12a02a4c8ea28c4391110f20c3788c91122e09b11c9724a2069e95b26613a46ca103d106ae83e9562a22664bc8b93a2a291855afa5742463aa6e06a4dd4511719162d3d4e40ba509792b641c73081a5e2ac8d93726656d311171394bd0d14526e2749189caca272c29191454142e87516a4cc1cc5089546c4c50d09da1a46c9b8b92ca4f439a6a879624347513251d252624e9510d213a3c9230399623e8b907d13a32c3d9351141ec8707f174094b706a2721749a87f2be1b45c95d10e5184e84ea4a174a10589465a8b211b1544d53706720a3e89b8b213919d4514520c4449c8e6142b188285d2e44e84ccb128a4942a9234342e4ae91b20a27a3990d266879129787a1a8b722e594829250921cc4a93d28e0f628c8785a8324e88293224a2d45d0d225e1544e86928e25c7501d42e87a254b122430c4f18e4f88786f2621d4108590fa2e4850599330e491)))
(br 129
(br 103
(br 61
(k 7 24 0x4bc91414588ad2ce4c4a894d0ae2624b8991921bca085ca222ac4bd390d528c45c8889ca62272878979924f422225d332de57c9e89302c1f54f10e1dc2cd910de4e84e89312e3986a8aca7a17645caf8ab2665d49793a5a4a893117224c12eae90f54c64a3e2e22ce8794d10e51c9d96f2a62ac5aa3228e8d84e47d28a5e42e86b0933545c8990de46d0714f097156378518b21ac2e93123641d25)
(br 101
(k 6 17 0xab0de514a096311f2629f94f1762b44c55319241c8c86484494692898a222da2e91b071236464a09452624cd47)
(br 93
(k 7 19 0x489aa3242746a90a0ea448512361674cd790891a427421cc92c428eb38de28e5689c8d547c1a446d9d23e2244392a1121bd3d09c8d6888ac9660911122c84e9664984e8a2a72988378930912e43b94d2221aa4a848a722245d)
(k 8 32 0x911314e40be4cd3913924cb197920a444146389922669293d1394c45c93f1310c941d5120a62c3e9310d22d43a8d52222244a9172d2b38c714158c9e9065584c44a88e2244386f2f209559d6b0671f44289912230c2e8ee1312ca2245a9562629c85607222e488931924fd1f14f20ebd8988a62622c8a79661924c55b15f2b41bc83a1e232a38354398a30ce0deadab212f5645d10515347ca893b05d4bc47d311275e459833ac60dea0ad62722e28b9260d52445a88513224cb913944424cad10532449d190d52724fc979ab1124c4438b592645c9d8370ee25e4ba8e41c1744bc9e92e49c8386f4942e420e4290f24e21daf0fe224c71ac51c0be2ccb1a4ebc9511474ec25d310cd93149ca8ade41c505250c947d1b))))
(br 173
(k 5 19 0x1271461fc498bb15ca788709d19c14d1717e22c2cd1b12541c2ec8f9512624f4998ee31cc310618e9d90f)
(br 101
(k 6 18 0x1628ba72514b195117e5042c53d1372448d90747c9e9112662d48c93f2824c48389112ea38af8a3354958ad1172ec878c7)
(k 8 39 0x37893a8e298712ca1f4999672a61768382712609d2ec9385747c49c7713120e8d8c730c4e49d51c2c88515a4cc33ad624c3b88718e62c274bb27e28e95849a0e618b51721cc8d89713235863a224dc30cbf10722c4189b0c345c06f47c9e89f93324a264988a129a54c5da7261861a2224c9587316a58c4195627a4ccaf92b24a46cb38ab1261392824acc324a8389ea2e22e8896f26e9d89984aa3e4c46392b2be1cc4c46387d20a4fcb087f28a4cc4188b1361cc5892b43c9b8b912b27a47cbf54405d8931166a9862553d272114b188722254c5f94d2324949895113228e8d9370e62d45c8b11742ac8904653321e31c2c87d30c21cb11722b42c449d331424448d93a0fa5f92526e224272558c717222c8d95f2a64149b93347cc913d136414928b513d2ac568c92369786196b1324dc4d88b14646c2e87b10e32424d330c347cb3))))
(br 95
(k 3 3 0x1922c45595b)
(br 135
(br 97
(k 6 16 0x4f4673545988514c599672745d84e90e27221c33899174a984ba3228e5ac9897b2a62151b05da6a4e44d51b41c2744298e18e2ed2733cab92b)
(br 145
(k 0 0 0x0)
(br 156
(k 7 18 0x4dd0d2a6144bb27610a9781ca3e4c43a82ec953541965196a17627c5a966264274319532b616c21c8397620c5a8b32440e6b588512a21a8f8d52622cc4c82d922358732249f60cbd95113a1dc60cb318e4fc3195325e5ac51a6a1321d45140d26c0ee4e84e9aa28c3181c86f192244b314507332c5aa6e19225c289361474349d95b4bc435531eccf)
(k 8 28 0x7b0b71920fa1f4971664f44391f3244f8d516a2642e8f609c19c8d8de0b34f49883b2322746a8272445643d0569361363789f16a3555d048a7a544a292f2ba2744cb0607b2624b81907a19cc18d50d625535064a8a1364dc9130609c37a4e1661368690624e1cc3916708c0724489523654c4d89713a16628a1c8e22364881c8d2236b68ad0ea15a2446f1532dc2742b8f62622a69790d10d5142551909d5b42e51f0b941c41c7312f21a9388696eac89e93528a4ccb491b12f49c8684aa322dcd52ec2eca288c9310e61229a8572d659c1dd5925c31848aba2624284893616a3d93d13d27627a3b8b70e66a8b304a95d354648b127c16a9a93b434cb33c5ac6c91607b1aa174568a2aca2a25a92f23e15a5753109393a9e8574d52441ec2b444ad646d0512725416e3d8c92623548508d8911321e85d13a26c938951969a99e4aca3))))
(br 103
(k 8 25 0x4e418e9d8aea361bc4182243d22e3248d9563e8978266ce9475ccb59532d22ba978fa272675af29e4dd350560ada66c591b1cc14746cad8831f4bd8ab2768c84f89c8ac9410b762cab1f456a4e09f4cc6a8c5a3621c8c9961921463548295b574398ab0b95c4a08a2ac62c693af212a26e49d3921409d1569a8fa5e48d8b10562148297115b49c8c8ad30c2e43549d112584a28ad10a4ec829392362ac4a976236928618618f61ac5c96f017d334e482993187544cd899ab6464a682b2de05f0d62dc505332b256d392324152716f494ab0ab13e56cc388509e10c9286b05666c5685b106244772c609a8fa0aca689f2accb0cb53c5bd470b913a5d85ecd995d4cd3b0731594cc64a825a48c8c731ac597b0ab5ac3794d2a61ac60d511b22669d9631835bc54d4f16f1b24ed9b28e2385bc3b933276b996314f5ecb58c708e56ca88d94bd67)
(k 5 22 0x21cb70ea6c84910a20c4a89113227c146999561963f95b04598e6197928e4645d8d517224c28c9d))))))))))
(br 67
(br 108
(br 88
(br 130
(k 5 13 0x21514810aa48c4684aa6e47c9a83e90738c1546d0ea1a6928ab)
(br 74
(k 6 15 0x26a3a93a032408ab1c616349c7307332c3bc1d4d348c33c5f8aa28448d0707b12e32cf70a19a64e43d86991a32cb68ef1ee285170ab18619e7990b1ee3bc71a3e09d5147d)
(br 182
(k 2 2 0x1371d517)
(br 204
(k 4 12 0x988fa1c49e88131a574878bb0da2b488985)
(k 8 26 0x1963a8ab0d32ec25cac8a3156af84b89b43c43caf8ab13533c1c8ef0ef306719372b4514990bb0ab1471d55f04d4731de4dd8b0f738cad1e60fe57d0f1321de88b4219e34c4d8bf2742641d46992f0d33bc4b27e40c93825976272889af10224c2ec31646a723cc3887227e32c5d95a1451142aaae43c57055c6993a2b4558490ab184408711143a8778f643c8305f8d30b24e8611321ec0ae56849142164c08612be264255945143597926e50c274752a214246a0e0f720c56ab22dc658bb0e224c1ac8b13634cd68250b22623a82ad31574115650388389360144e875296ac85a0551c42cad22652526e444a88da0ad604ac87b0e226c498a31561541c8d305a2043697d27a10217e3dc1ec9b1d49f8838bf19e3dc4d87b1c4306369315f44349307528434c1c84915451a4a055a1a3aa6e0aac289928a20820c5a4469650569c93f11657433d030c249c3d8815147d)))))
(br 91
(k 8 29 0x399420ee16d52cf338c5f8398ca216434b310d1c64188586b31c0ca418f30e64e41d9460991ad0f03390a21a878f610a164214f332c2cc5f8f30bf514838ef06731c3187f22c2846046518e28c428cb0831f42c92624a0ce1b4a59530f222c9b90d21e5b4829323cc9b0b693f2a247c219570da1e469859916a587b11a4bc308690b232c4d86725c7321e0ac7989a92e42c5989b1262843161a49fafa0b44b8794941948304b90a2296d0358d24956103ca6ad083c8328aaba871a0e2be4bc4d4694dc4e4228da1c61c83f8971161b44d96d2642342507912e32cb083927a26cca89a88a164168250aa1b4b691712424c4c8590851a4b096d16713622d37085285652b442c838ba85138c4d8932ec5a426d450fe4343696d0fa0f3214a112e22c878bb2040aa5087f20e204418c08ba4bcac91f0921a42282a8fa1e68782a8f21b420ca2a4a1645d91215a31c4b8928d22ec459511a6204ab)
(br 119
(k 6 29 0x14250c22c75092224c70e255832ada1a44d88f99e214a286726211c3585928e204498950f634c47ce321e1f479891)
(br 97
(k 6 22 0x14692a064c4918cb10734c8293521647c3a88310214679863a1e1a68689ca2e18e558195032fc2065f92a38c41cbb)
(br 78
(k 5 17 0xab2b48b89712642c8788f99e3dc494e30aa2143d89520e1f4488f3)
(k 8 36 0x14554ca087991653c889170fa0ec379324ec979050aa1d43f9660f729e5992f24c2142b4ab40c3d88912a1750ab3cca7a2e15a7b92332c2ac8d0ad13245c8fa1603cd1725cad2163dc8688124e43c4d8da57c31c4890511a26c53d030aa2548595f27e4188194623ea3857c8788311626c9789311a8197e1565d8818bb0f61d4494cb0ad26c488670f2414b087d21a5144087b8ad14b21654c9917640c8f92f18e222584a88f70a31222153127a3c86388110c1329a92510a1e44d5451143221447b9390de31c3984528c2e8aa2064dd050ea1e62ec97848a064987d1634342649796543c1e4429365984da7e1760ce6594521a1f44092e1352ec4d82b996114b089910a5148290d0ba4688911f254434bf33c43c2453924a57c2fd6310226c2289714622e43c85112164418550da2ec3a88d12a12a658f728e6981a43c83905a1c4ca89b11a5b4ac8910aa1d44289510657c2c8a32b4658ab38c2ed07))))))
(br 93
(br 123
(br 143
(k 7 21 0x4ec4f8b110f4d4c88ad94b61c3698512a07b4d44989f5444ec15a9e179575430b749c57569135434534ae8b115a2ccb494f30a5944a9232a250d7118b19d2b45893512a53c919311229c85895b16624c6389f0d29293e2b45b99138a2e4b29592ba6643557127252c5983d85604e369af2ae0d2a782aad261d3d)
(k 8 29 0x1791231aa5653109f4e4a690b1dca986f2862b45b8c90aca625893d2d2ab8cf26a10f1462c443d5707731c2f89f1572543544fb269894505b50c0922453113650c308ad2d23484fa0e3253b016a9d8911aa8789f4c4be941272594b49351575fd0d0b753c5e43ba2e21e26a204919472d21ac569972829d90709e19c8b8588de53d2b050d2327a428baa6253c678b124a8c82624949116a3249c92b2b6ab84129e33c2142b1064d458966037aca61d6f0aba4a4e486a9e2869d867afe16a9a86920e48cbc867a6219e4a92613528a6788b09e5844d89316e19e3282c46f38c4c49529e24a8b8c70a3354868c910d4accb09f19e41cbc8b721a26d27))
(br 105
(k 6 20 0x4a93e40d45107274194970de2fc2fc8397243427c6926a25e8885151720e338af817d5f43c599030de4445a8b90820ac369072142545d081a0e19c388692224ec868be93e6d8e31112dc41cab10715f27ccb)
(br 69
(k 7 23 0x55cab2dc408d6444278348be30c8189b0bc9b68387f1071b6a788399621e8684d57938c32c6702a9c62963cccb24e36c5a8851364f89e8b73542dc9309f20ea18bf90721a43c4f91123e5f8938889b68588796613a49cc7)
(br 51
(br 177
(k 7 28 0x3250312f51c4294b26a48cb295f21649c40c8326a49cb286f2963362c8bf27428681962106498b716a2143590d16628c53cf333c9584e8ab10a594498bf36c2dce309899e6589f12b21651c9295717e57c4992325e50d070bf18e09e2cca599e5bc358cb0ab43431ce31c54d49c89f47c20d17)
(k 8 28 0x5f8da4151f0c91391395449899e47c558a3986818a7aca48c55d112964ac20c504bf49c60c61abe28a658a296e27c1fc958ab25e49c41a1616718ea89b70b653c9392f22220c8189f38c27c41a2e09d25e24c9585f17e5e5031968388190722e3546489f1362cc718b71e64282fd2712e2d4618930de2b42794710a38c2f87f13e2cc5b9b61a4444718b389d47c4b96f28e19e278b32562be4f94509d30c4bcc70649968b82f8b724c33cdb0cf41c60c5f84e91f29a254a293104eb36a186b08328c6595d166678c31432ac4bd170928b28392b40d7512f18e544b912a52c504d52621a44289311f3cc4c56105f31c24cb333c31d570d532c31cab24630c50c40cc751c33d450b34349589b09b45c20cb712b11149ce30cf2062145b8e315a2ccab96736d87))
(br 78
(k 8 29 0x5450b33c26267a061bc33c9f2ca0fcab92705f09da6236c408251dc9aa1e07733c5910d22440c2d91110a144c997f24e2051f00e47b112144b784924e52ccf3cc2154310710a3583288530c4c48f8760650e4278b512a1146d85536a0dc918c31474443583f2ae4186d84a91119236c830de2044485f25c20e25ca2abe1b44188d0b640c618db09f0a2429c605740cc71360cf1922041fa0638c8686f0ee2068f91110a27c47cb913613661897a1608f8b6679e65184f90718e8b83b89b24c31c0e48191112f42c3785a94624c4188f8560ec24d4314341ccf11f2ac4b86b12b24e25cdb22e25e0d6879e625e71835936568bf11f102444b68832325e41195928623e43ca182b2be19e41a8e17e4644704b2542544183213940d4511f1123585bca2927126444cf4c43cc9f0f330c4d867a1612b2fcdb049a6a8389393938cd5)
(br 42
(k 8 23 0xc298aae19e9e9270e21645989b14613b2ac0ece32b45e4650ad5742ad030ad43c6a8c908d434196308d50e21249ea8a1365a42ad3d166408308a092e28c4a93d22433c838e309a54c8b90d12e2fc23e718f332c59851a1624e6d8b509f25456852d1f2ac911072f250c8c92f2621454c4cf09f07333cf31072566584d498aa632cb0b720e65f84d50706b38cab10f2dc2dc5f8bd9c613c5989893e42c818cf47c2d44f89b19e2ac71a1aa88104ab0ab2dc12a5b94719616c379c61b46488312b41c1dc4e51f49c27c889b625e8189b11f20e42c53cf30e21942c9612de40c6d89b146244599432b451c6d93925e4343292709f47c205031aa41ccf15b23e8bac66786b21a48c2e8bf1061844d90b22255c7186d0e232c6a8811512245a8c315627cc7)
(k 7 19 0x31c5684986f2962064a8a333c8b92320e16619e4a9b68f85f12a20c9790b206206a98a99b6354868e32ae48c8b92212a5f89790326c41c9f05e52325630e98a1e38c3cd2f0b747c43d4310f2e430d0310724c1ecbf135206638262a9971244a296d12615a818b72ca1ec514731035042d4b2a3241c9c90d33d51)))))))
(br 105
(br 123
(k 7 23 0x3b9661964e8cb4e48695f296072508a3aba4640574e4a348c32d0b10d45c2749f0cb55c1dc731571450f2509665883997216a2e44f09a9422749e88d096564378b925c25c69051c59aca26c5193127227cab9322345089516a32c850ab9724ec9c8cb1422d4c704a99610643c159232721f44ac5fc6b19c3d895a160fe7194212a1788594612e5c83f833a1e42c588c711220c7193206b16a57c4593112a2348512cb7)
(k 8 27 0x9a92b264b90b94942146b0aa2549c8a10f614628e2849592e43c1ecef1075443bc618ee2065f8398972dc2fc5b05a92b51d1108116e2fc3999612e869624149719643c928bf2a2224468ef10a0ae1424e8cb26c4dcb312a1045a8730ca434348c71d42c420658a72284638b72ac41ca888310a45c1fc1ac5c9320c258a8e2cc4a89d0ea20e558bf276858658b91664ec4b9221512961a43596e12f2dd3913a2543b895a460eeab895a16146458b2a0e25c144339072ac26d3b20634241c9d88b1464949889b0be6585b84da5e6385583e9de3a8779227182dd3736c0ae1cc3d8990a125cb109d38c2784e9861c66388b99616a4285891236c9f))
(br 99
(br 123
(k 7 22 0x48c9309e9190b0460e4a98730d6494a0852d4724ca10b515a4585088528c184279721aa33c770a32820b5195251929d81fd312b642ca784f8934955715716e20c5a86b13716a2649346424c24d811064ed1711704b48c2b47f19e5984c89307612c3f8552b22742d8569461a4a68c196e2e45a8d513e1268b832a768f8a582aebf96e1b4c19414c48593b22e464b788ba3e224258750b726c2b8a30b64dccb)
(br 113
(k 7 23 0x8b51c4993526e4bc8593b0e65c9270c208551ca10831724d84da7213220c2c957196224468f21062a8970ef23e284c30a388519e5c86b0aa2849d17f11642c1a93b25e26c3582d946234ab83596e23e4e43388b30c4d4988414442728f99607f1e44c9421652848308b0ce1544e90a5684192f1d4134ab9370fe464a292f09e32c4282a9420d25c93e2722464f89b0c249c8686b12e32c264a108b1f44984f94640c57)
(k 8 24 0x23e6483249d0e64eca7a065d409d09d564ab47c4695a2fe55cd09512d410317248d1f0d64e8818ce618b71031160ea4988213a1f4259630ef2e45b8bf2644e9164ecc195715a0c93bd3d03e1d43f8970de4dc5f84b51c4ec51847cc92ea124499512ac8914715a4189c966206594619360b92745689b2da4bc6a87517e2cc5a8b743c17c98883047ca3286568ef30c12cb30a324c3b84b8931ac25c4996a166126418a326e444b19474bc28c30cef14c5b8b291126ccf0a31064f82989d26a1ac4f84696615a4c8b70ea58c2b49b16a8582b43a8bf1122ac398a313e85856aea16a4986d1164e4cb)))
(br 81
(br 103
(k 8 31 0x20a5e49c929392a643c9e95b0795947b85120e2324bc8393d21e9d9062b4618588b215a0e51f1592223689a8832641062724bc9386524a818ad9de4e85890319c2d56315113e8585a8614fc08e14c5b47c7b846234488102568b66485a83388313e2d90b00e3243f8991224488386f0ce1e43085d21a1642f89928a1b42087d186498818e215a2c49b14b2cc2b42625693a0f64c93d0e21323dc2653d2cc494c90b30c230c912140e69282b45f4f4bc8648c20e44d8569861f44481b56d2c42b49c96a1ee5b42794110a30c4f8ae41ccb04c8791261843d90a2d4b7)
(br 129
(k 4 8 0x10f51d1941ca19311664f48f8b5)
(br 78
(k 6 21 0x852be568992324ac23e9a885111114b91392562a81596226c47c6d0c3514419de18683871a161627b8588912c64fca28b925e2244189b1423dd2511f354102719b913613ca893f23e2ad3b07f43c648b5)
(k 8 31 0x47cba8d521626412645821e959ee25677879072214a109e5049e822c649393dc3f8b696220c284858c90da5444c9371162cc284b1172224af9674ad650ef1ec21a589361e642c772dc5685b08583e90221aa895d0be5894b27a5049186510a2cc2791f12e2446a99623e3bc468ad106244838670fe216589560f347c8693710649cb793d0b50fe858b91aa214978c915a2cd1116f13f57c4490d2624dc278991565fc8c95b23e3545c93d2964bc87a761964f85146d15a2465988312e244278b913e4bc9f90f15c2845520a3542855f3bc2f8f704116c928450ba194429650ae1b44c8065112e44ac5892529612c930934dc10ab29111163bcb78f31fc444ad16524a8382dc8315a2c52f13e15657ccb12f15632c588f747c5bc3dd5f1e610cbf84f13e2149784f9729d849cb90b947c9138c2c4256588931425d44c8673bcaf93b19641c2b89713e2143c89110742cc3))))
(br 90
(br 85
(k 4 13 0x104b716620cc985b29622c4f90716240c4e8db)
(k 8 34 0x4585625ccb2d21dca993b23248c254544414ac4286526e62cf723e2b44893908691725655cb08b12965048c9533dc0c2104f716226e859392dc52d4f15d26c2dd3f11f354f30d521a4180825b94f3cc6a87712257c8c89510656c730b109f92524cf741c9784b93f10657c488d520e5f8204929393cc4d8972c251cb78d512257c8390d49c26a4ed1f43c18b3cc26e7b90b27645c411064c4932b64e43995f25e49c879661ee4f8354f73bc43449cd513e24e9b9b609b15a25cf31de27cb909889f2ae6d93a40c4fc358b90f22743e9512c656c52cbf21627c36c8593920c3bd3b1274342c69389127251c42a6228e3d92f23e1dc2143b8798d24c50f09f0911fcb302992e2745b86b0ce1b6658a5ac647c3c92641c1662b5190d6214448911aa1f49a90d16225412e2cc412ba2c53113a1ec495072be09352c9890610a4f90f24e7b84b8831aa1063d91f25e2fc658b340ccf))
(br 78
(br 123
(k 2 2 0x24c8c931)
(br 95
(k 6 18 0x4b8b90b667a06154938939de51c3b82da1e1cc4f83cc339252c52b04f52b2c49b0f32ac49c47c7f3540dc8191f13e458678ef41c27cab9b611649d0b)
(k 8 35 0x4bc4950323e1e6719392564b83f10a1ac3b96310306752c3592b24c1a83d8fe27e4d82989b43c2e44da4e15420c7512a38c8311c970b21cc9193525e58c9b86f0834fc8685f0fa1ac33c9b14b47c3f92b07e1dc9389321e5888b0ab41c38c4c92328e41c3583f2563244592710a4f888aae2846a917026467a4e8895113d22c3085ca3e1ec1168f95619e19e9393e23e9d84e49e8cf2b43091924e4aca2a1e0fe47c9313b21e51c719392560fc4a89323e4b862d1f55c24e1f4868833cd1709b19e69c4892b12a1ac56a0621e10a93a0e2961de5594220633c40c9726a3cc33c5b24624c8884ba2e12e8f8938604671c65091f07215a3f8878f614c499de1451149910f15141c8f9111c6ab962618428e30a11274448f9864ec49a1609390a5695128a1dc9d93712640c878cf21a1f49887f13625cdb)))
(k 7 23 0xc908f9925985696e16c15a64916224256194cb23422495042926124358b323e4c82dccb57c1665b91f2e42dc508c91ec0d63290d2de43c254a126e15c5ca8e0952848f9621424d84dd3113f494cf0a117247cef2625b91f0c63bca788107628453c671061963d8b10b626cb793714b51c458751227186793112a4d458917102434a29251729d89f))))))))
(br 97
(br 99
(br 92
(k 7 20 0x719362cc458a312e1bc4ec9f08324ca691701f93e19ccf0ad3bc274c917524e47c918551574948b8832ec33c8f94708b13628c3b8bb2b50b10b1252ed0709da8a878778e32162ec28c4d91907246cad41420438d470ad1461c87d0ce23e4f83e99215a2643e9473bc4ec27d1f1a451483a1e102888774d4264d3)
(br 86
(k 7 18 0x33c5189aa222cc8f88b22d1f2643f8670662dc5d86f10626a8889b38c0ea7189f23e508858ee1424648f86943c1425d935065444604518a10aa8f8771651a4ef1250811323a93140c2748390b09d38cc195105561413c9b22e1366786505530a1b42082528c2747187f0ea4f8692145642144ca3e10a8391717649c1fc509de43c8188191f33d05)
(k 8 32 0x4d99e878971de51c2c87511653c3f893a1e5349a97123621e258b2a8e4fc918ef2222eca32ae22c22c750a30fa4c44d90324c33cb30a7a064d4b793f20e4b87f27426ce30339c65b8778289261fc6c89b2b65ac918971c64fc38cb723645c33d070d220e3bc4d85d27e9d9060bb41c358e30fe1a43e8b727c1c51f46535e1265d8790ea1464586b0fe13243cb316e1a44f8e33068f8888878a33648b9030ea6982743ea7228c4d8691022724189f2ac14b47c8392728e38c3589327c59845976858a59572361346c84f12e34c8385b27640c3a86c95642c598cf1dc10a4189b21e1e44f90b20e648338205251572144c47508b0d22e8a7a6a5d838d4f1de4949c8d930e5d4b7135272514c90d92cc2cc51851ada25c429832ae20c458b74f42ec779172061f44586f0d6274a382a9c62cc1f85f50427271a7e20655838d4d27c43c4e9a613e504a593d2da4c4a38d342ca1)))
(br 108
(k 8 25 0xa34ad31274164d329e2368388313124420d7910750c245532fc40d1713132c25ca19561052fcb301f4990d66996e12e5d81fc991361bc4b82ac7f0b74fd173cc49c12a5f97510a264af85d17651d0347c0bf40cb68f32749893543c16e799330d61f49f9350ba26a8f9230de32c3cd0f07540c8390217643c2d96f2ca254b09391a632c43d0309741c5594222e5bd0b1650fa1d4a294713a2148792713286813a9383f966544f32fe43c3d83d9274e48f8818cb51c51c2c49d1064d8930ee2728b84c4b128a194a78790ce1dc488cb25c2742451728e5f828d390b65c487a0e10212a204a32ec3cca28bb23e41ca393521e8d89393f2164cc3d82f94626c4b88326a55826d3130245c4b84f2da1a43b8550ca1f4a28851262ac518b3434cf09709f8fe4c85f07f1dcb893905e1ec499071762742785b1161324d8951222ace3)
(br 105
(k 7 25 0x8689c8bf51c4e53b256588a30ef0ef2c5111572dc3489e90a10251c278ab2f24f4a113b43c4884293e27c3a9de1fc3bc9b0f61425882b08a13e3784f92e0711dcab0ab1940ae7786b274204b721a46c3bd070aba7a2f827d572f22743f8975444950304d93e0ae378b72068781d4ef0ca2ac8d90d13a40d5b09f1de889761421428693b11628c559112464d4989512ba41d0b)
(br 93
(br 119
(k 8 20 0x1264593e9a8852e42450524a1d46489501949127c28c955141dc568ba927154c393122ea984f8ce1025b8830951265888f8770f661c338b724e59c4a8b138c4ec2053126c13b0c4b2aea2549c86911623e12aab89f1dc9882aace41cab16708350c2d82fa762b424c6f13544420c6b0cf0b42864992209511c2451747c15c9b06f23e27c4d92b2e427c8889328e4e5312753120a2449c8952a661c5e45524a0ce2d8ad93a50c2754509d24c8b842ade13a8f8d88be06f2b4a59171025584589527ca1)
(br 103
(k 7 15 0x5192e4a88d9621fc20e2a95612e244a1a9e1623388310724c41c9f1361362068d86720e9381557545c49c8d88da762f2a89392ca8788b92723e19c83a1628e49c8184712a21e2f91712220c10612a81ace8384fa8609f25c8b85f15a8f84189512e4c414d1f24c9d)
(k 8 33 0x8882144887e27c5096f08520c2143f839276194379c64b87113ea893d2464d4458950d626c988a10a2354a38ae15743c5d05628c3d94301a4851571c49716228c3d84b8fe1ac4d92529e464f304aaa22842d8c9086354518ee61c36d1b07f11b3cc4f8db08893d2724a8aa3244189b11f22c6a96e24c38c2549d2061ac5094310612650cb11335bc27cab1461c65ba0e23e1aa1b42985d1361ec429c620c4987f11f1dc8197223624ca895a27a0de7185b0f323622d1f0a136c43c8508f93e4e85b88a1dc2eac795a2728190749c21a9390742c1c6508930be5bc858db0d62c4869312864443f8ad0de3cc6716522240c9c93b25648cad8832be4cc8389c90347d17)))
(br 78
(br 119
(k 7 22 0x13910627c9e8e30a359c2a693a3e5444989faae19e1ec6128a28e9990f06724e42899a0e21e9d87194211633c9d91f2965582ad2745c5940e5351262642286110721424ccf2e44443d82d92a494269512de09aab81592645c838ad9420de3089394627ea28ab91f4cc2850f08b4ecb114b08b49c2b92528a41c51d572a243cbf)
(br 80
(k 3 2 0x338ea58907)
(br 103
(k 7 25 0xa59e626c47d1b13e2443f8ad11f43c47cb315642c3cc2b9462ca1e6598972362c43ccbf15628c878ce04f1622d8750b147c1bc850970dc4889f2162ac2f8ad16628d3b020d3b16d0709720e49885a2e296504c89310ae4941f46717c4895b0a646c9f97b24e2b4a30912ac8b94f03c9262ac8f8812be1bcb592723643cb3038a722b45147d22251c4a9620932ccb909ca4e5f843c5325d03)
(k 8 31 0x21e81b4656c268510b324e2ac40c57d2721e2e4649472fca1a7a17e928371035bc919350991064288893e1ac4fcab16c8191b06e11c2fc9126a324319672461032fcb38471bc938ad0d643c5188ba962064587b03562d88b25c519e646ca590f17c2fd4747c28c5f91742c12743cb115a51c54c8536c2ae4f91b16240c889872b659c8b90b4ec4ec47c4191b103244649472fc2f86f0f619c568a321627c9309293940d0709d8671721ec838d526a8785f12645c9f91123e2ac4886b10628c858ad4cc12547c3a8ad2da20c48893262464a294712a23e5c8db0f24f9270b62c4e3))))
(k 8 25 0x7790b01fd2729643cef0ae184488b709f42d1f1474cc535070595474cc9192621e8d83b92e4ec27e859960772222e4878931fc838ef2fc47c24cbf40c20a4f47d0d647c9893927e49c61216488a88be17e1b84c95615c38888936132114970d521410332c9fa8e1024b9351de42c1850707e28e79893a7210255840a222a24992a07d1849392526a3bc4c93d0f617c3f9111261c4670991561e68d84a9aa1288c843c9520e47d9d24e21e818792165c47985b0710c4929390bc9aac6818a7a44439055a7a27a339512b425cb10b1434cf))))))
(br 57
(br 99
(br 100
(k 6 20 0x2a9462dc4d93f13e43c224791423bc8893d11142c9b885a7613b3bd35246272a888b0bb1663bca786f17e2e49b8cf29a434215193dc1bc679231de25c224ab0cf1e43dc8b97e40c93)
(br 86
(k 8 25 0x1365449e85958cb89371461aca793f12338c599190974c438c428ef0ea4ec6c8b36341fc4c8ab05722c59a3e27e4d49c91927a53c7188b1630ab42d1f32c42d1705718f2c620c5996e4ec9b86f1467b86ca1e52d1f13d55c47c6b26a58ca085b28653c9b87f071aae4592720e2621ee9e87526e53c8f9272844d51122e43c8c8359462ac9f0ef153234378430ce214a7855a0a45c988cb24638c3bcf71361d45190f2165d81bcab40c2ca4289912e4fc5184b8963068f8a08b71942ad4308d1bca885d492a3e988328b1a4a4c503097132b684fd2526e9d892a320da1543c93f444214b507b9b24942651f0fe2e49d90f4d4cf)
(k 8 35 0x2dc3645b8754e44b92327e1bc9d828cb313619c2b8f720a48d0f1121b27785b91613f4e43bd1f2de559070ef16e43cd313f1a63f86788387d2ac930d912671838c699250ca5b8a32761d46793e02ecef20e5c45126245c1924e1fc8f8931960d48893527ab186329a5b85b27601927e264ef1965349e95634c1fd3714f2cc17691a1e0ef3645d8f71d43bd0509ea726a85d90710634c9f09340c5ac9c92705d96e919c65084f8a69c61266790f2222cc4b8cb0cf40c1c64989747c1169c85634cb517e2961c64586b27626c47d0f08d2ec818b19a65c82462ec1d94d2864ecb79170d649c9f09f2ac6a8b52848f8771961764d8a311233c5982649f13666c699724dd0b)))
(br 123
(br 93
(br 103
(k 7 24 0x31e59c9890f20eac91b1aa1ac3489514b24c59d4310f4d464a762cc2cc54ca584a9362ce43d450de24cac8b715a988cea4a2a62546914312a4ec6aae2434cb13524a5455b0cb2365cd4f14b28654ca794526a2cd3d09d0b7a4aa298529a53c9a8951aa9c92714527a56cb88690ee2dc588a5a7624c9aaca2ca49c6a95329a4ec49d4516627c4aa2e16612a9895b2ce49d19)
(br 91
(k 6 17 0x8d154bc9651654f4ca9751690d486942246498a085d4d41b44d55f47c2c4b1a4a13647c0649f12622cf3027a2e858448ca106a68d5)
(k 8 31 0x2044e89515c919252e658cb782709e60cbb86f26a4ac0b10fc64a9a4d55311f4eca188524c214a103b9621944a8851aa32cb3869102af87511f17e8b84586910a2043a9171263388795a24645c9b08b1463d89c9352be77877a0e2cc48d0b14313b19b296254c093a4f43784ea6a2c4a8a762cc4d4c965c4d57d13517e324378b159493abe07e274bc8b305a0cc49cc90de23e588be276c18a18b608d57c2e8950b65089d8ae10a8c84282ba7647d4d065d311792d29a9252ba5142741157c57d7d1455444d92708513ab28b10b6296509e6019594a68711aa1945c82cc852745c51f232124588a217e2842745f0d24ec2d94d20e3a89893d2ca5d4a692721a24ea08a12722a29a8a8b064ad6315913a4342d8b90811a50b14332e2caa290d08fabebe94d28228a958c924e4e49da2e0f32161dc4d8ae66c9d86f1075cca591f24c9f0771662c4198691422b45185f21e42c83)))
(br 106
(k 6 28 0x35abe1949393f17224c959230b75343d8b18c90ca468951222b68f85b1530b67985f93e1dc2565c9c60826590b091236678b289f274a31324ec45957)
(br 105
(k 7 22 0xaf90a5a41a8598ae274594770960be2d83bae62549f1de22c18cbf09d1bc2042592e17e8786919605893127a5e49182d2ca4d5450634345c50b0c238ca10ca114a682153d083262204879b24c96e1312dc9190b0c62fc4689d16625c5897207d1b25891709f43427ca128622c4690b0f621465a7613b55c7786b1365cc3793512a25c5c8d919628491)
(br 108
(k 8 30 0x16645c2c4f32361a8721225187d0fe2c4418852165986f0b11321acb39530ea09cad1961a44688912a0ad1bc9b12510a28c418b10da14c348950fa4089b8b125c1bc27858a4a7984c82d8b128c5d1370d64999e47c918ef03f19e174168690de25cad8a323622456c3792204a946488b11ec28c5109d43c419170cf1d4458379365f8598f328428ce309c9664ac7183b0f632c458610d210a4d84d0da24c4b845af220447c890652342c819ea29532364d4369321946587b12322e2cc5fa560d64ac4483b19626c3d88125cc68215455c419c79926083256518972342c88a0ca5650f0be9250bab191f21e5d4bc9352841f49a86a08d0645c495946494368650832143484515453c8b9230814950b03b166114b68250ce0daac89290a12691842a2e22c4d50b2b4b7)
(br 69
(k 5 18 0x16e264ab8b116612e7989b14216e928750c927c27d230c94ec1a8951c624485885)
(br 171
(k 2 2 0x24a2d8b3)
(br 81
(k 8 32 0x505632842653f27a0e4309535949aa565b43284290f2e4b712e1726485cd412342847b2160e34aca29632ba604c79072de50c3d91b26e18c3795324c9d85b13a24424c2f8532321fc9587911a154858c910a1ec2d93e2b424c569372621544893533c2844c96d15a2449587b21627c172b292b0aa5bc4f98f4f44e93712e16cb30f30654ec77011c6b5948f82f0e2534b98830c625c8d86f16d1844d8890fe33c2d87713a2443d8ad3bc4944e4b7a8a50c3d91f0aa56c4d9352fc1454d4cf0a21742a87d2761dc1951924a204448850fe284cb01c99e174858891de16c3b81b2461ec8f8a11c6264798812540774ec5b925055285450b743c8f8cf196664b1)
(k 8 30 0xc916e988b70c69a83a861604972e62ca2749321a204929450fa2c45143e8750fe2748903e96e5cc991653bc2b49f0971dc1453bc298773326787f2e40d6798550f632c77a3e42c2562b4b70621d43d90b24616c3b8cf2cc5b48309d93a4d8274b91661744c86910626c9104dca289107220c3e88113a27ccf25c951410f346c4889f25619c3a8490a61743d89b2b6236598cb1065f89a8cb2b226c2e49f10612e568350ea254a08772462449d9c612624a5b8ef1c6174468771220d44a9421662e485))))))))
(br 119
(br 93
(br 91
(k 7 19 0x4495b4442d5352849288db924e44989f0a620ab8919083125284ab0338930ca9a8a0a0a4948f9190ab4e4ac94d23428c5588a4f424c6caa209b13520c5cc932820d48cac62049e8592a256ac64c4ab850af25644986d06a4945e50519e38ca693d2ca114329515142248b)
(br 131
(k 5 17 0x9592727222c8b8db106274568a315622e4d47f28628a4e4cf09d1b655c558e349450c679262fc28cd9)
(br 157
(k 6 23 0x2e8851422042daae1ac8b8ee1d432e4cc9f09e4683ba3e114b389b23650c418930f61b62d47191f23626c6f1560de4f49a9332a247cad0770d646c710771562385dd1f2ce50ccf)
(k 8 27 0xeea993911b36ca18b91c62d4338c915aab871a4a4d413e98925284b2898a560f636d3316733c2b6bb8332ca54cc79112e652c19eafa7a4d4258d38f619957d672861bc3f939055aee2844887b0de59c410da8f83889e9350ae164a094526228cb285d10a494488a11dcb393308119c4d9b211b364b99650ae47c2e448895111274ab09536c364bf04e8b90ca4d4a096521e214489e6174204a315a3b84e8860f328c670773244c49b0f322247c9f09a8c922227ca687520a254ab0f336c999420d656c9994323e27c8b49c1569891f3361d44f9351e656c2854f2564cca18cf24d3d0d633c259670d22e43a84326621415c7b12750c3385d1920f63783b9222665a8a113613a2ac932562ca364bf0ab1fc5d4af9ab28251457d2524e10c959630ab2849f11934d17))))
(br 105
(k 2 1 0x6c8b5)
(br 108
(k 6 27 0x5448d9652b24d4b09452dc594929421d428a1d56310a468930f628a9193b22e0a3264cf0a896e5589705e16c458710a32543f84b9222740de1748d86733d27)
(k 8 28 0x4c422246c4fd2b2a254cb71225184e9072fc2dcb194f0f626ca887f27c5444489d2364949e87f13e244850a1324878428f349c2ca2743f87712e519274cc275230974ec3cd1707f55c33c649172ae1dc4189b16e568ab93f2364ec4287f2b626c719331426d88b24e28c7992b0f657c4088d2ea58c8d89311655d1120e1a49d8992ce1ac4b8ad1422e45b9560e32ac719852a6494a18ca7993b3061eca593312227c5687521e49c678530d22543f95711645d1f0448e3126464a310645c284970a3254224750972442544991923e28c9f0cf20e46428ce316c13a4b9074ec33c3cd1b15a1d4448d214d4448f9332320ee7195b22e48d270b722c58c93867a7220c8393b1b655c4589c9e6558428f323636c444932a6544ab8a5a6645c8f8fe24e4cc518ab22e4d89391b2fc1b61c65ba9a4949a95324645c8893b17e2ad2b0bf43cb5))))
(br 103
(br 108
(k 8 23 0xcb2b442c4d9622ea5981069c881a4e26cb112641c9d0831e4a883a99528a9883fa6a20622e4e8a30feb889390306f4e51f12ca295326628c3c84093a15cba95129e4d44989b1031dc839221392c4970b794f58c4e51720e5c44b87b1362dc9a97e17524a859051620ee9a91127a2c6a290d2725d8568b8a0e8d856a6e2c24e4d097d2e25acaf8b717654c9d84ca3e5d42c53121a13212a4d88304e5d42986595a2ed3505da6a26c2996d0d25c4ad90746d0f04d88d976938988ee47c1e4970bb5bc2c46704da4ea283b93a24c25c358b710659c4e9461325143888906a234568592862444a91f19625c5189d4dcf3)
(br 93
(k 7 22 0x3cc4d88110a5149f08354d270f3544444570fe0672967987b28611c418b717ea7827c5187f3cc3b09e2cc504798ee14626c3b99609f47c64c7723259c47ccb43c1568f93328a5045994f0b35dc88a360672628891b2ce234b990f16e6d88f8cb45c4988f8b308632ca88831563268b9434ec1ac4ccb295b33a6ac224594eca8867126232a19632361264d465af249d07)
(br 90
(br 121
(k 6 16 0x13f27625446d4d39216e3f83faa216ead815a862cea084ea720fa6d8b3a961b616cae8cb2825d4ad8670d6494b3a320fea788319d06528225d1110650c1fd2527246527)
(k 8 24 0x57c4a95a24c25c672862dc5195f4fc28c8185613a2550b09fa72a89a103a824c514e49d139545330569468384a8a31e431614d3307513a204a895a4f85444e820a7eac87213a6a84b813a4e14c6650716e2723390626659c9b95f2324c48f94b06e1fc8b89ca7e1dc07c9713949c408691aa488408498ea4eca994f2965442449d0a2ba84dd5127656c4189f16647c4ec9d0cb4642cd031722a220d0d0a32149389d90310aa989993b20e49ca99034e41728f9372be4359943c4dcd28b12d62743b8632961a43d92e28ca98b32b6879032d2122a092713b4948894d46c49c16ca306759c9b85688529e52ccb07f11c49cb32360ee818bf027d3736c930a30ee4189393310350d171432ce8388d9072dc4c4658a320e2dc8195343d63))
(br 78
(k 8 25 0xc92ac831113cc20cad2820a63284f12217c324cc8ad11a264419411223b88693b53c25c7b03d937444558770e25dc419272822449b0971e65c86d8f30392ac7f0888952c44953128642c444799272e49f03ba7636c58a1e0ca1921623385f40c1a93b12a5181ecb10ce46c8594b24e12e8195b15613c328910ee8f8d503d97242840c33a4e27c9d80cea1ab266cdd9930b626cbb91b2a64ed0f1a71dc36c40c9dacea784ed0315c2be8194623e4ed3712726e47d0b2cc1f44889508e05540cb312e2e4c988513e14c4da2e0999629c8ad0b258c878851721192c43289526a58ca341c0cc718ab13e15a838d51e61b42f8db0f2254519260ab13928ca78530ae24a8d8b940cb88f30f352ca88818ee1e68f88fa1e03749c3a8f356c4d8388db24c236819aa1568b89a92541cbf)
(k 8 26 0x1432ce1549d93923e4d432aa2494ad10a1ec3e85691a2442b53d16608f9669e8ab11a938244b35e433a544910e42723249a87b06258c498832ac9b92722230841d0b20658c8909ca4e2cc3e93d2e24c44b8bca7e47c3d9371530f640d0f13e58c47c879e61e68897e24e43c991052724f443d370b64d40c482a3e0f616cb38cb04a4fd3b07b594272cca4e44446d252c4282799071064f4878792da2221e44486724a564b691923eb288d0f60e43085511f2c4b7)))))
(br 95
(k 8 28 0xa19311e69f96f2c626c93a7a5cc3c91b0bb34c3e879aa21a646c4d88b4dc2348887525c1314f4db40c56c8197220612a5d9220fa50c8913d176498b70a593f544b51431a40bb27aab8ee4144b8b50ea18c3487b26a49c5ba1e10f1762455122e25c699960bb1570672749884e9265742b8912ac9a8b52de4dc2c51b0b125cf30b117687832e5daae1f4868792d624c2d87b16a4949a93926e4fc8793e27e5b92716622d1f0bb15616c348cb41c22e4e4958971368188d07b34c4e89316e49cd902dd1f1221fc5a9e623e4e88f93f2b64987b1aa3248789f1992ca23e488832561e6d599d1376042e8c90bb27c879735444b9271b240ca3)
(br 91
(br 105
(k 7 18 0x1452366c89f10f224b090b21a2eca791713757c4fa8a296929350511b28389c8fa5085090b4fc0fe4f95b2d427c4ac992727185893f2b25848687d16a2245d91622e1ac879722be2849703e9421768b83f9c62d44ad0b2a222ccb07f09f38c348831b2674ba9711762d4ada2210757cab)
(br 121
(k 8 27 0x16510b16959ccd92312e9f8ba2d44098315a2144689947c59d4b0a128248ca59191a425c4d89a146ad842aa206547c448ee1c61fc9f08f96a58855aae28a9e8264af8ab0651428f9462e4569570a125c2989ea3226c3494513f27d3706516a4fc2b86d1364ac2794b13e26493085a4e47d4f11f09b4dc8b0af9191b653cba8ad282ab9961961acad8b129649c9893d19226c8c9451168789f90b45c2827195b2da194278cb10555c5a94508f8aa4c50f2ca23ea881b4ab24c2ae8f8652a22d4671513244f51709f22c47c55a165d81441fc20a938a247c552ae5644d9850fa24c4c8af8ceb185e53530647d1b08faa68b89704522e0ee11498a1e3c8a5851ac6a888b9272c449ca7a8a26a5149c93d12b54453d5708e52cb285314b43c338791961564b89b12625646ca34dc2ac8b14129645c9593126e544458bb42cd9)
(k 8 28 0x1710a157d0720a26c4f83551149c57d5b0c64f44c8a309906c8be11b4ac5a8971fd5f20a53449ca89461064949aa0e4e43065a91127c27d712460a327a5146a9591122c55f15a26c2d45889b5342789f2465d9c60fe26e4f85f1321b64190511624c658b32e2ab8bb20c958630f632c229370f25444aca316622c4d8970d916a1144b95a176828a6a7224e4f85daae5c46f1271b232d0b12b13324ea68839464149e89e8b52ba66c918db29655d0b0b525c4597115a9f858c1bc4b93e1715ad3927e46c2848297642c919c62cc4595b47c24cc90af9b61352845a87b24654c4195b2ca2044489b15a47c458c92ec6ca1e07f57c8f90b2ac42d17)))
(k 8 44 0x34c57c9e87f096244bc8cb3064fc4fd0326620c498ad16a8b95324e43c15a878a10f62d4339030be1fc448d30d24446589336c2c4f30509968f883972266648a30d338c0928552841ec5d966699a713950c3386b2629e834c7726e464958a111945ca5aae2d6b388b0db25c2753304e9b65a8b892b42c45ca88854fc55d2713b24a838419451a41768b8285172c44b8b52a222c999272ac2624e95a4445c91f01b6ab8ee2463394b069594a18a891f4ec55d1113d45c2ae49d3d15c0ee8fa1623e5089b2ec12a5d8fe0952746d9625a49899130a674bc90535e544b286f246284be96f2da584a794324a4348c9352824e4a297626cb394b58c3c88f91620c5693727e25c4c9e611f1dc9386f28c36c9303b8f32e253d5f0db19c3e82a94224cb18370ae2e43c86f1064fc4cca317125c9585195a26c8588f9334dc2e48b1a671855cbb3249f)))))))
(br 77
(br 105
(k 8 26 0x5c8bf12321a1fc1f8868964e43392f17e22e4bc9707511725c87a6e2644947b85b2e41ec37a0617e8d96207b1064fc9791129e52c868a112e32c819372c4e312b07716a8b9560972acc70589170643bc3394314543438d3107743c9197622e434b311713c2869d87d0ee5aca38e316a1423d9231667b93718e16a2148313218e5f8589564f845c20cef1de9c94b33e63cb79370fe58c5597f27e46c770a60f68784b0ef2ec8182b97e588a318e2144893a1562748184e942214db)
(br 149
(k 8 32 0x6c90d2dd3f14f4dc4885896a2ccad8932de1fc6a8a393a32cf322e58ca5933093434a89372de5a84909e594a28b31022e452c9d116244468990b8a1a4dc498b313a32cb78751221322787f0b73cc569390bf48cd9015d4f2dc4089d17228c5990a22e16e408b925c17e8688d27a1ac5094f13a6a93b3dc12646cbf1421ee8583f20a4ec358b30fe25cbb0b896e8785f9564bc16a8786919658c4889328e2dc2fd0b36c1311712851b2dc2fc9d0ea17e919050b70ce25d171532ea5a8b905a96e79846cd92642dcc90a13545589991127a6d85d93f4ecef02ec4096e2b48d9ee2d4bf8d50f328c648b908596e9b879a2216a3d9532461ee8b8b3122274b7826e5b9e645c9715643c25cdb2764bd6714502b97622d750b54ec9c88510643c9789922236c244bf1690921e44493d0d6244888991065449c9270fa36c5f8b93bc659371564f903)
(br 39
(br 108
(k 7 31 0x10a339411265643d87727633c2ccf326a0d42a8a30fe25c2629a9650d64942d87f1461c4a18289662644995a13f51d0b1020b7142569c61452dc79a0a40c2dcef0c72ac2b48306d142414bb0b32442ec0d4ad156658518ab2fc2cc594b71e6634418911c62047d05690f1222ac8588133c799031c64e81a45599e2ec95)
(br 93
(k 8 35 0x13124c8d95b2ce4ec4b90f3cc4eca391b2c651c770d61bc8c8711121b44195b27250cf712e13a8689da4a0f74eca894b21e20c8cace2ccb28b2a2e2ba8599e1963554f0cf21e51c4998e21a43cb70ba96722e20ccf1966488594221e25c2f86b16622c3387f14253ca38934cc0ee1544497b18e679630fe1bca386731e45c5b8a12a29789c91b25e888414798952665b9c60fe2843248b12216c244cb0c71ee45c2dac6196a883f9261ee5a93e26208d534b296f0b6274a10b745c4c4cf276262799de22e24d03)
(k 8 30 0x1271b6434508ef1063388b2222e43f84997e32cb52762044689d0db24426e52cb71025dc319230fe42c488bf12e4eca302341a93a1acb927232c408b7236678990b52ac36cb307f17e05d33c5a84b93a888d50970913dd3b0772642dcdb0b52ac49c9d96623227e5b8892a248c9e8cf262659e61262d43dcb922e1725b8ef116204468a31325683cc6d851a766787d1966485984d46485d1022b53b19649ccf0d228a7b89a9122549186596e2ca828a116a3bc5f89943c36c5b9331c64f819c778570fe20c27cbf0b52e4678b31352b45955b0ee15a8d856a767b91108d2ca08113e8285d2ea534a127620c518b538c132508891de2fc5c87725e154828b513b5b50f0831024e87b9962ac27c2b8a342c28c1acef14215cc931c0c72ac9f93b0de4c4a38911469e93313243c658db1922fd03)))
(br 160
(br 93
(k 8 29 0x22e67a86cfa764d45a8a28a10eeba89d10a28c1586d10646c24d4f0a294b24e4d49d0d2244cf14f2625fc4b8bf11c5342b8d617353c4296e7b87f14f28e88879a5e262236509110b731ca89de21a33c11c9d8a2942434f70c73bd6509d14225c6a92711646d33041a5e1dca98912465444e8f70b611c4b9271711bc3f8a79e65649d8d538c28a414a79592dc6793112a2fcd90f70f72545697b16e2d4918bf2a62849989f11631ca791732c4348b9270a13bc45cc70cf32c6a99208e81828cf724e2149992f1174ec56d031b225cb3)
(k 8 32 0x4e4c716a224494918632364bcbc92722e2d483116254b70fe0566586c97e0672721b29288b222254b70fe45c2493b264364cf0bf24432c750a30b70acad0b524e4f81ec568932a21f4719de07c9e85526e45c998cb16e19cab06c97e4e8c9049c6794d28cb713d4443dc9c8752a22745f96a3249d8cb3cc49c2dca78cf13952c5a89f3dc97911276598364b70cf2fc6488b22e2d44f83a98e85820d3928a1ac8b94d086414ef2a649c19cf326e20420ca3067434b70b61fc204b30b322c24c9f0ef4cc0ecb50572666a86a92a13e2d4910ef1226483dd3332c31c9d21414d2843bcf72dc9d87f28645c978bf0e222231cb28ab276364cf0cf2445989d0ef324970b71de33cdb0559b228c378cb19236c9f82ccd92fd03))
(br 61
(k 8 25 0x3b80c64294d2dcf703b9ee214878b733c7b96e48c9b88d07e01ca78ad38c28c910b71bc1bcc90ef2e429a5b96a13a8b89f17e13a16e38c8519c558998850ce284518f713e2fc7f1961622dc3f86ca5e1c67785b8934dc3dd4307e10a10a519390ae4685b90245c3bc9d0830ea6785a97211a2fc9115610a648c216e32c4dccf17e2f26c87990221a388679922e45586c8c910d4ec4441115619ca188515a1ac3e8a116a45c7793a4b84dc778934cc3bca110a6d851d0f1921f49d91b1722ad03)
(br 72
(k 8 35 0x2ea0ae1dc9f3cc3a86d14232ca588ca9e1e68d84f85a142879767b86710f4bc9f9370a149c1195949d9391e632cbb45c45cc9045cbb1424ec339262cc9d0f320c9982ec9f1427787b8930c24dc9392f38c3dcad0ef28c274ab0ef1ee6c8878ef2ca4fc338790c61fc6c8f725c1724b8a31920d44989d08e16713e1963b92f21e3bca98851062a62b9274c425c378b9106a187b86b5944ec6a88e0771467b93a19650c878ef46c4c4d92ec354518830bb24c7789f2fc4ec3b8828853642e8490852e424c5fa365984f8d91f4364ab33c156678ef0fe27c718b91aa4c84cc858972d45f9b624e38d03)
(k 8 21 0x9384e97631c2850512318e568228ad2324f4f7093264f74c4ef18e42c318ad1922fc2b8cf28c2c42ecd50fa154a885d15a9c827a5087d21e1fc678ab17e828c22764b8db13b12e2646d8b709f11c3c8ab17e4a811c509761312dc9718e27c558c9137142568828fa2246a836a724346d99615a3029393912e2ec3496a18e38c5d84ea2e43d030a193b13e2767790f16a435a124e0c26d849a0653416a6da72b284149514219e2ec448bf18e0b49d8a11662dd452ca43c4e90d15a5d4d903589d2ec4f8b315631c508c91b6264b28ad16236511)))))))
(br 92
(br 129
(k 8 26 0x147222414429632564c4ad951050d1f2a24c49e9266392716a3549990f1c60418978ee19c8d9770671fc9d1172fc930b649cb38569510833248796a12c889252f6324718ad13ccc93f2d60932224ea362441064e8b62fc2090525c38cb10451ac2ee2649121e4449e927192598ab011c7b0452c41c48d10a4e8353161fc274b515a12e4f48b94724e50c82a3e27abc84b8d62c6274b305519224cab15928e49c2e86b102414ae93d1662b45592228a8d8a394554424d1115910251c2ea625d864820c8513a4992728e5cc20c991121668784c88325c4454b07d1ac2ec4695a2d4c733c1332aca391b102b3a3249c9585d2ec428ad132286638638fa43c9f86797e22c518d516a164494d325e5e507)
(br 136
(br 192
(k 8 26 0x678ef1c61c63cc3cca307b2ed3505d99e52d610554ec0ef57ca58ab33d1b11b1de49cab97e1de95923046ccf4d43290b11627d371352cc3cd170ef2dc51c5348589f49c9d9172466388d923266574419171de699710ab0faac81341fc858e31a661c348b21745aa6a2b4c686d07a5c5311652741e8f32646486482a434b088111a18e2e9b5165654be8b2aba104e49870d22cab884996a13aac8ad04a428224a335408218881132064249b53425c519)
(k 8 27 0x2ea33208504d133274316446653715f10ab086489218eb98691272ae2ed191565c5650990f4ca86793f0414dc998d31025a84eb32164ae96f1767042e8690e262c869791325c4a3aca16a44aea1769da9a13a2142d4654c42b25a8aa1994c4d5049724588132428921144649d0671162c44c8ab08a2dc38d3309934c5f89f18ecc89b82155d28c448b115a2ac4689d1571144f8c758c31c6989f17e2ad3f0f32663245589f15a51c4b9b5163694a692b232574c69a1262624b0971146a5828cd51542dd754f42cc718d52164cc9f93d1162ac3cd5d17631c5b8d32561fc3487116226535))
(br 143
(br 146
(k 7 19 0x174811261b413e2a91a5d8a58f717e518850a32642fcc91172ac2344296e17685838d571592e24f98e5a4991661bc3d8ab1762fc6489f092204488798c2328938ab1265a44b8e323652c9993f33c28c7b8bf18e51c5689f2661221c96a0f72c4678b51355d44286792227cc68c717e565310588f33dc8587b07f27c1fd351921662fc4f8971c66792f27433c798589ee1ee33c7988b27c2b89713a062639570e34cc89)
(br 152
(k 8 30 0x11a204a89760ce4b96b2361ecad8c59261a42b89927e798408af91a7b86795a1ee3e8ad93a1b448c8507b13a18cb50f722c414b10fe08109f2441288b1ee25cbb0ca0ac3089d0931465a84e9621f42b86d13248c428d53bc3bc6a8cf34e2d4ab12719e28d0b09ba0a3548d99b31a0ee429472ae49c7b9231632d4204235050ce0ac244309aa2c4368852ec266518d520a3e87b95a0b525c9399e718ba842a0a28e3d86d11a60cab8ad1aa27cb704087d11a5444e8cf38c9a8b50da3bc878bf1663dcc7)
(br 184
(k 6 19 0x1652ea51c3393f1162cc910d509e518ad2d231cc188789f0ab3bc678468ce31c2b5834153d1620c21c899aa255c4e865)
(k 8 34 0x19263a0a2242a8b72ba534d288d0bb24427c1de2b4bb24e8293f22e2dc27cc7162ac90b1662fc30e2cc99a0a2b4cf055d5f19e5d9e630e4b824b6a1692ed650a315aca85baea1b53d16a16a8d82893a1e6c095133a19451c6796f24661c9b91b0c39761764ed337145940aa5d8f651cef04b9e63bcac8a3aa21fc9d27e1c63bd270cf31c51c6785726e22c5a8c21e633d0b0359262743d88b1461fc3486a4e323601464956d788d85a89d0ee51c939de22c2085d14626449c57cf32f64eca393f1164f87f20a48c9b90b2440a3156564a88c96bc938ca27c3b87f15a71438c492dc2d44586913e1c65b87f2162443bc7b11b2ac99b060a33cc4b8c911624c3b91b2662dc639660499462343189f3025a44c84893a6bcc184f27e798bcab627e558692ee2dc3f88b18e49cbf4d419c2647798e2cc7991b2a22745a90a09f1a43f8c710d33d0f08530e1226a8b52b6544f7))))
(br 157
(br 103
(k 8 24 0x5d53324a43427531133262434ae8312ce5bd2f0ad0de2c44c8ab16f3cd1b0970d28788d84b926a38b30f31c61a449a6e45c13cb2879917274bb0661ac13cb30ba224514b110d2ac328d51322d425c9f09752c184931ec7704987d1c616c9d0e30bb43c779072ce45c27d331ec274b329621813c50cbb10a4e98e2ca21a4c425c4994721e64c5d90641daf2a63bc494c70711ac4c54d1315449e9172661dcf727e0ad2d416c9d13e43c46cb327a1662a8d509e92e2cc852160974c446cb39ee21ea18b309d45c6a97612e718568bb2ac9109f1310f67790f28e11216c428a192653cbb24a45c4d4a1a0e59c494a69453dc3dd0d1470f69b899a161312ecab0c72cd83)
(k 8 29 0x329ee41c8d95729e10c0ee7782d4771ac458690ef46c9886f2ea41c3898f2ce77abe0773bd4729e2146a8930f350c859870b107713142c9f1de534c78c910a53c6a9ee5d84642ad3109f494419331c6354bb1460932ed4721653c38d0710a278494f74fc1bc498fa1764f42ed3130e4fc8d90b24a5bd2f07b8ee4ac4292f10628c859a61ee9b84c92f2161ac3e8b51aa4fc4f8ab1268b827c5cc772664d4429761ac9195f27e4dc978ab4340868ee7ba8a1948c93126a4dc838464bb26a7784ba0a2d44d4ad13d1122b46909792e2345690a2650f0931764f4bf84fa1624ab789713738c2b44f93220e9785da1e22e698359de6380eea29051aa1ec5a88530656c99a1e45cb3))
(br 171
(k 8 33 0x3cc929072ce4cc358ee16a3bc9f13a2b45a8c9156358111aa45ca788317e17e9192b06b4cc27c27a4f9e62446a86916a2b45906a1e62ac4f95109f43c9188e59c0eea28b13dc4bc5591724e4cc42a1a50c9284fa1624a8384298e5d81569884fa661743f94f25649c6a92324a41cb3976264639c616a0f30f60ee6aa6213d2752f246104448832ec3dc9910a2b4234b109d1769284c4f72ca4949191712e6387b94d42c998244ef2f28285154341c0ca7b8b518e27c7d08b976558988d620e25e418f315a4ac4884f1de7192604b8ee0f6194429767990b24a0f327c9318e35425cb51564cc3f9661260764c8ad12e42c8792b1621ec558f32dc57442c2325b9ee4941ee4fca889d265651124142ccc720e4287b1de2fc4886116213a4b8bb1562d4d3)
(br 90
(k 7 22 0xbb27c1ad3526eb290d2622244288693a6792325613a288358bb2b41355451b2b66049192b11617e7b9e60f32eca30f342c33cab12f0a3ae6678f726e48c959c61632d27b97313a41c86a4a232598678ef17e8b84f89d31c93)
(br 52
(k 5 16 0x7a2d2184851c64ba8e20cc71921846a89f9e610a678bf59425c771760629885693e2349a8ab)
(br 178
(k 8 29 0x244ef2ec5b8c7166122678e303f8ca3542794b07f2cc9989f3dc2ec7b82509a2c42290d18e4b82693212552ca895b0d64348b858a4624a5d90b1c61193dd2b1254fc53ca38e32569a8ef0bb28e1ac8590d24a3dd3307d0caa693a13a1de5d8ab14638c5b95a0ef16e3e9ee0d43d87f1268c93f33a03dd4d46445d632dc9f8d622459c71a4a24434c9d116266bc84ba860970de48c939372dd0d15a21a4087b9661c634d0b14f166494c912533c3cc7b8e31a65449192b1de464bb0b724e1de6489285da4e4189ba1a34c5698e2323bcd5214286c18a58452ded797909a1ec40889122176828a39aa4dcae85684c9431e62cccf11638c6a8719460c21ecb70bb28613d830b72864ccd317931c850f74ac0fe7b90b18e34c1ee9999e57c1fd2726ec58959614d53d)
(k 8 23 0x26a7985ed1b11b4cca59170650d66393a1231f51907a26e60c998cf0ca20ec590a14b10a3e9ee16220e9a9760facc8678674a326a718bb4143bc7ba560bb17e42d351de38c8c91715626a3e90524433c4f89149452c958cf51c4294d2b248cf732a5748d977042a8e31cae84532a9f93511b1329b8a38cf4cc55820cb1a8e5d8bda0a2f69787ba169884b8a397604188aa293f19e53cac8aca4a45cf70bb5d433d3312542c33d350451dc3d85f9228685d4bb16e38c3e895a7e53c978cf0824cc8583e9de2144186b20e264d5)))))))))
(br 62
(br 90
(br 154
(br 143
(k 7 19 0x19e56d3921619e4f8af9e66f44cd5130e328b187199e13cb789360c12e799661394cc7b16f2441267997e266658a3a7e1e633c9394d3a24cc54448af232c9896946c63828cf317e1ec778e316231c194b72667b8798a9ac64fc638c2a72918af8af9461044e93905649c1ec4f82b2722dcf317e16e458ef18e2c50f)
(br 101
(k 6 23 0x2c4b125d31166434cf17e28c699072ca19458451c972b29982043d06426e8789e09e6a8588562ac41c1d4f74ac6385b8cf38c12e6790f4e443d230b1aba858f3)
(k 8 28 0x1625e54d17e36c77ac62ac2f2719e61c64485909f25c2849d2de1661e65b89f3dc3cd510f356c42c7b91b4ac4ac858e315627c938b1594262674a13924fca89852ca5a42c95d51c14d07196ebc942544b2b022ac59a6626646c5cd472c61d4cf0498b99e6de93118e1bc3384987e27cc786387a2e63492712732a58d690e351c248421065945093315659c339270d234c6390716c2c613e699423b8858bf020c9f12a24c3b95f26e46d631b6678970b119ea3869833c4fac64ac8d8812be93b2a26e296938831273168589728e1e4f34442e6678f724e2cc5f8d324410d26e67a8e16c8d8679e636c27c8b2462cc698a398e5a43dd2b4ec2849d95d2d2594b09110e349c8693f25e31c598bf051a6649c8899e9c86392f10b4cc6d93f0ef34c7989b93b3dc93ab211b2f26989d12e2cc638f317e33d0f)))
(br 134
(br 166
(k 8 21 0x2364bcc09e649c42885aae2842dce32761e68b83cd5f47c25c8b8b732c45c9c96334c638988639064ec4292715f47c679ee0f7654cc95d3621574dcf3122bc858895b0233ca08852d22445986792e2ac4e5a51041ee36c49b0233ca08752f299851d312564ecb9aa236d1b1ee53cab9171a658c6382b47c8b9112c250c429631b63f95b24e19c4f8cc95157c49c830b11c633c7b96112e6d4a3858aa2998aca5e1ee46ca58d318e49c999955e434b0a1962849d91f11b5e45b8db2b21e4d5)
(k 8 38 0x4c55d13e6b457c59544ae9a11b60c4755b43484bb321345183dc9322424c9d1421ee488d08d56f43c8b10321c6309b115b6241d45bc9c88252c5055d0cb68424c250f227458a62302c89276d419651d315e40ea51c939772a62ac4095f16e36cbcada184a8ad25844c5590d56941562fcd555c14268467a62224bc8ae8ea19e878989962ba79b2a214196354558a316925c35498942a09272c210f33c71a720b5a8263cb195121e704bc8b124e2058137a51cb0b5a06a906dab1255c0eac796b2be49d950f322e49ca3951266d0885a462725b8988cf36c504850d556438da5634504ad9271aa51cac9611624e4d684bd0b655111592226551f11f2163dc6789c88227c939692f2274b091b2466846d95f1514cd85))
(br 140
(k 7 23 0x798db0a30ee7994b27e274930db27c6a9070b62224187996e2accf09d2cc41c6a97e09f2c4d30931de2744b8b317eab8850998d551d030b72662fd2b09731c55c28c932663bc4cd2f0a34ec25d3112f16e638aba4e27628c3f93324e6784dcf316c49c988c740c2dc3bc49aca959c613e0ee2628199e3cc5b88543c1c61244a89f0722c44c48122e5b9370ee0b43a89d1661e65f85b9a61266389b91b33cf7)
(br 136
(k 7 20 0xa6a1647cb09e634cce92325e4cc13e558890c21e5851852de5e4b099d58c266c2a7230aa38da8ca0ab26656491947272c58798d324645cac867a729b84e90628e3cd6159447c5b93954c504999aa2b65e45fa362c6de86989c99e3bc2e91b1aa58d310db13142d2b)
(br 156
(k 8 26 0x919060e320cb124e47cf30b140ca78b319e106c18418f610669b0a08348c878b319e13a9b8b0b1a7359902b106488a58c0a3edb87788f89796e2ca679c624c5988ba060f24ed0f4cc1454108fb0ab4841b121734cc509992825a4dab222ca0b9b1631ccca9a0ea41b0261c1a699ac26d4879230c5b023bcc2ad23025943a9b5245a50851995949b9232821d55d032827455a6625c5f8b731e2cc48d6f10f54d6556447c4e98e6d59d1172ba274e292328e6742e8b1069b02675a57441de48c719272c6266c7b0228632d3716e2846399d2ba83828c5589796e7190f17e2cc58ccf15b40c1264e90315b4bd4704f99e19cc707510633cd519628e8b84e88b9269bada16e20cb098f38a104b598726657453471a6e13a6a90f0cb1aa918ce88356531)
(k 8 20 0x694af8c78cb6d4e2865a1e13a4b9032ba2ac2c4bc89d2a247cc688527c274588ab1aaac82d86799627449cb110a284274d51235e44ad5b13b42c31d0314b38c3551f65428e274ae9955b4bc98d0ba36cab99909aa0906daa8e16e778a3abe574488b9a5e40c558db0a5a8e6791f0f749c46dc51815041eebf9a531a31c5b99b05610481a6e13a6aa9a16f57c142a590f0e333d812c21964fcdb10a54432d5d14140c40c6a9512ba4186a9a32be574919412f2545730e32a221493aae14d604c6a3e0bc8ea66442b4a2c559075075284819731416344189d16247ca88b7675630ac865a8e3a89f1563562e82ea065cc5fd5707547c20dd5024475082b19471062c5c515d63455d95276d083bc6d90b1d45889716e4ec3dc34a67a8e49c8d8d31812dc8f92b1813bc4ed511035e46aa9a43d33))))))
(br 95
(br 108
(k 7 23 0x4e46549c8355142656519e9c92f0b10e249838b1a28aca98527405ab292232c8587b04546c25643c994144ac3d91725c458a28aa0958ca31c991224480c23285922ea288b12625c8798d0ea4448d10510511a24ca58cf0b232c7787b5141a88b0aa5b82b89d25407a1949919e32c2a89121e42d0d)
(br 88
(k 6 15 0x9a9450c24ac36d5721e28a8d88f91620c27c184f324c192b6a061326993a29634c4e4951565742ca4ea062063a84e91647c1e8611fc65905)
(k 8 36 0x20e4f87f23625c77841a220fe7983124c9265b87b21e2366585949593213a6a99510627caf89c93107b354910ce4fc4b8b713e264b28ab11212aaf8318961fd1f0b29264e9412967981ecf343c1322ba7987b3dc4b92f15649c418b625e3dd0b23215d4d5111653bc544488a293a27c9c8350c215446cd08893544186a8932544e48f8da1265595f33c1327ba0e1562721ee67867a0e4887f21e659461166d833d4b24e23e464ad90b1461ecf715623e2651b12736c8794511a22c6496609f3dc558db196ab84c44e4a32a21dccf12e324b784ca224649588b40c6147b8d51921bc8390b08b27c4184f91a43ca38971de32cc704999e49c34897079a6a5944590347c544cb0ea464ab8c941442c3088311231c3f88b0f625c489392a2434468b71962548d90528a55cd3)))
(br 91
(br 105
(k 7 23 0x31c508919571427185d28a4284532a2043d91b3646590b18d4340ca4c88310246cb09592ba4c497a220d40d53515f1541069c838c554d44090d232444369620ae45867458a722849a86cb0a45c8694d0d232c8889f1160d48d0e323631c9788d09e4c4878ab93e22c9a8cb4144e4ab03d1623081669594f0fe414888830e34dc6391b1b64c89f0c22ac2a93525c139184414cb38c4acab21e20495)
(br 108
(k 7 28 0x2722142795d2162cca9932204bc9915948d8552b25843c88b11a4c46385855d2625085c4519322965c4b292325671895a5e1265986b0f632c8385899e16277849c994e40fe234af881112584450aa284ca9590f2164f710522d451c51311655c4a888938c2c87b19633cca8a10aa4dc4590b4341458d0514b290b1021e48d8d64cb0a2821323cc4093f514195390b20f70f25048293f1024c90632c3d88b1664b84e5654444e50f)
(br 101
(k 5 18 0x892a29a9391aa24c3290d2ca1ecf712a38c3b90b1162ac5889f)
(br 109
(k 0 0 0x0)
(br 171
(k 5 17 0x8290627c8595122e2641ac8d9ee639331622548792b0f62ac7988b)
(br 99
(k 6 14 0xa59c60f45c46111213e8598d2845453906733c1acb30b32166486795614625c3594b1568f85949943c25c8b)
(k 8 28 0x16529a47c1c8550f62544091122565156204869d10220ceb68b126226aca9320d42a88fa0a3540da7b937514214998358779122143d84f0d51fce302520c264f721e47ca10a105523e8291113e194a88720831627782f0b20fc278630ee5943f91f1392244d4f31ee1944b88118442c47c1851138c878a29ee4a89b83dc85102b28ab41ca30650a147c9b87720a42c589111aa2acb301e4a29325444c4850c20e40fcb128c3d8ab0d21dccf0b99a5236958ef07e45c6781f1022cc9a83b0c21ec2642c47ba7e1ec279070793bc38c9521646c88832a3e1114ad2f0f32ca47c979072660e45587b0c26783f83d28e4cc8392f12e47ca128c3dc5888527c11446c6520c93013ce312ab89392160c22c84ab1a16242c2c90f13e43449905224444792a2134348770b147c4c8cf2344e42a9921622045591f2821942789709a4448b)))))))
(br 109
(k 6 24 0x4f9112ccae93f2e655c7794712a2443488d11624c4b8c911240c3244187f1223545992b1e622cab95642c7189da0e1a6508cb)
(br 100
(k 6 22 0x162818c721641c2084f0f22cc878498e222c2e8f31962be79a6a45ca68530d24641424ba8a1ec31c830f319618ca390b09e4593f0de27c6793b1de1946a9ee12e42905)
(br 72
(k 6 22 0x47c8113a19c2b95722e49c274990fe093594d92062141d46593e08527cd309f4140fe364f32064b8679565986c8559a61bc8188512a508519c613e6a822485946838ef)
(br 89
(k 8 29 0x319ee4c89706a1843a8390aa24c3f814643d3533c19e2c43f23eb281f932514565332a648d392624448591f25e6c8888d62e24451b1370632653b13b216444408b155c2164f82d99e8b84188b88133c9309913e4b93a29a274a109d162458364f332c2c5051172165588b812e7b93a2c49f0f74d4264d909956c45d2f0ae1bc3f87ba1646c5588ba0a6984b8a123409aa1e8f99e1fc419112ae2345591712642c458cb354162999310ca2048c95709d49c1dc9323e4dc8d8ab0792644688b14234d0302750f40c209a11962626c88b12e48c9a8f71a60b624c678970de5c4979170d92328189186f34c8d8ab2642848d216638888972b654c9d92f1b21ec9384fa1604b9b2b28b126a2345195f25e7984b8de4144ccab1aa40d2b)
(k 8 35 0x47d030826392727e2168388d11f3bc8d9331c64ac27c9511634c7983dc9f0b24bc2d90f0ee0ad350de6144482ad3519645c378451543dd0d2ca46c4088d13a184d313220c49832d3909c93e3bc27c7b0d326e43cb293b4ac13e839561ee30883132115350ab44427d1f28c2ad270229467989a8611060f62ac8587f1c620c9d3326783d8f32621348d8a123e27c678f707a32c7501156d2749885d22246cc18cb11226446a060fe2ac939030da32c4992a10627c859232563cc2d93b11a22c7789915647cb384f92b4dc8b867a0e1468c8950a31fc5089992614615844a3615c93a0a1e620c378cf0aa0cf4c49c8d312648c3b9592a2634c28cb1024348894657487875364b10a31324b885))))))))
(br 95
(br 143
(k 8 31 0x1e616328c6794b51c8d846cf32169b83daae11b28ccb0d21e63a87996a27233cb309c9e68b851a4e0cf3cc9706f0f61dc4fa1a1fc0b33cc9d07728ca39170ea2d41949703b946234268530ba55c658970fe45c3ab120ae4f94b24c2744d4b326442c27e989aa56c4b825a3627ab88990fe8288693f2f65bc4b91b29655c93a4a1466c88b29655cbb0ca494a794327e49c5d5351735eca89392d656c3f88b21a3644b88b9662729b89188224e22cb51171b424c5719646c23635446d4d21e9a8932e64e4a79230369769e8ab9392549284ea864fc2753716a32cf33dc27a126519e62ec4594b19e49cab06c99e2be5192f12e55cb787726e1fc458b30cf2d503)
(br 108
(k 7 20 0xde40c8b8572ae1dca388b90328e5d893b6a1568589389393a5148d9661649b83da1e24e0ea4c92649cb30fe15c9591709942c4a8b78f620c459ee1565144693d26a43c858ef0cf4dd8914313283845c6534c1434dcab32c1661ec5d90f1a649d9b3028685990307257c1692f22e34c658bb09a1b43d88d12a41497)
(k 8 32 0x3540db3549d4c4bb0bb23655c9186a83b93e6a8a32342e87b0d51b441a622c63cd250cf41c3cc471235941ee55cf350c3548b06a87109d594bb1d44dc92a2e1aa21651a0a1fc9304d48d9731161fc6493a4989a13e4a84f92e0ca1266a8164392744a96a14511a0fca30fe1544b8b51160f72342a93e0b41b47509d21e1743387f24e2d4db2be8683d9a6175216464928952465188d99e55c3d90f1e645c4b8750fe0ea24cb509336c4d5071a6658ab8751aa2746993212619e658bb0c24f46a8992363485d80ae4e93723649aae1ec4f88b15741c4f4a30d2254339272ac0559465bd270ae6787709d45c1d4990bb55c5155105193133c5912e2d4658d326e8184b9030990f70ba13a514bb26e56cc48ca5749320a2d44585d8f60f627d0f15736c36c3d84b26a19c2e8610fe4bcd30f71a626467a361ee8588d95628cb3)))
(br 93
(br 103
(k 8 25 0x3635411f40cab1de22e6c85912a27c2b45f1754ec428cb28e1064087715425c174950d52ac9386aa8e27cb50ad2cc1024b825c5527c1ec771aa2cc27d170ef2ac93a8a22e2064b8b324c26a2f22aa8a4e4928ad0b22ad070a2a620de6a90f07624c4c4651662b4255190ae5944ed2524e4e4f703888349c29655a0e51cb286a91924a4c45185740c428cb0ee10c7b8b31261892f4ec0e94303e08c40c7790b15a54c8307628c1e63b8be0eed18ab0328ee13c9f0978ee1b89890f15c1dd770989771e628c4f8d513c5b1030b2354a1a0e2066d8b7851a0e36ca791f22e4988b86609e5982fa4e276276798b30b250cb292720e7b93a11f1dc9789285951c4c43f95a15c1264ea0e0ae35832d4d0f61c42b8c925c1ac54cf713a2068385f0a2ae6364818855e44d531093354a311f1aa55807c930f61fcb3059a3249456931282354428d949d1b)
(br 119
(k 8 24 0x27c072388c90c91351544f8f6284568799460de4986d94514611a798ca0798721a9832e24f416917232b284d47b2545a93a10a3485d05644a8f64e8830ba2d45188b15a364499020770b64e8931b22245085d10a22c750649021c4971451fc3cc4b8db26212e5a8a346c27c3246515a8281343fab213e3b8a110234c3785b11613e3d8b512a20c1b6ac92e28c569c62b224c2728f89316a254409650d24b9255649c9052da5e4c79812ca20c959272b6464a094512a4ed1726226a28c2f9420fe83857d1f1421ec3490511636c5193e28a494b29351462044a88b364ab)
(br 123
(k 8 30 0x22cf306f06f1027985323209c6586d0ae5187990a25c928ee17424c7528645c11f25c2b9e6598950d233e1aa614d51544e87128c2742d0ba0c91dc8111f2549288daae22c0e23b91a1d495825a2e13447c930932cc348cb2863d837a1609d47cab91b0ca0a66a90b28645c274930ba32c4a86913c21a22e3b99250828a3d93a55c8593b10a32c4b84e942a786a86f2d41dc47c9533a51cb294124a13452c3b1c633ab19511255c4349191255148b83b8951314649eaae0d6a181647712a2b8989250d251ca29412724ac8b94310abe89e93528a33a409252a20ee0f61c43a865254939252741881dd451341dd6504a93524a19447c7122e50cccabe62c2d8a609547d7d13d1a41d4a893d076254c7947256719195d40be3ba1a09d57c2b91f2cc38c9e9122b22142f8d50ea8382746521a2ae9293516a1d41dd3b1313548f88924c1d4a127c46cad)
(k 8 29 0x5a8aca1a38c5e41b6a89072724ac9996543c1d4e315f246b18155073543cc41d8f4ec2629d94d20a25c869471513cd2f07728e2cc8686f05303ba1eac94708e494998e355c9d14212e2463cc4b97b20aaf82a9961c6b18a5aae25cb38a8a8e53cbd94b29a32d5f12a2384ea1e13a9a9390474cc86a3e27a2748fa864f82749f0cb5448399213d27427d75266435171071b647c9311f079a3e4b98715a20c6c8932c6284ab08b9e685887a0608e2cc1983b93127445d2f08220c358a11331b68690704fa2e5585d1c66981ac7185d41c3a8d513a2ac8693114247c9e90b1a63cc8b10716a2ad1b12f01dc9d1668f9231b65940f88f88645c50987116324a39e642c838852a64348d8e31b240d27))))
(br 119
(k 6 19 0x2997925c204ad156174cf05b20c8788b0d51c64f96a1c66986989d0f62b43394226234c4193911a1ec458d53dca293d0e22646c8a3)
(br 89
(br 109
(k 3 6 0x10a8792714215c49957)
(br 129
(k 6 20 0x9781d525274535450ae55c9390510a1453649393b2324c4999572564084e49d14255c9594f10a22cb516f2344e4a312746cab13a194b2899102534988850ea5449e96f0fe1dd1f14543c2e8939924dc2acd3)
(br 85
(k 5 16 0xd6928ea58ca995b27a2b4468b513a42c8f88b23613e938cf)
(k 8 32 0x16b47c47d0b10d0f31dc52c9285aaca2643593e15c9c827cd35141a64fade1b25680ec7f46c27d1f09f28c0ee12c1322792679849a362b45a85504f3644093a1b2939533dc15c4f8d328447c24c3cc9f2362728f83b3dca79332a643c9792e05d34c87a7612b29e62c4f92654c4691f2be4cc5191b21e34ccb06594f13d47c3d8932ca0ce248570ba194ab9ee6484989ba8a8d9332e2a58673648c95f2820ea9c94d0aa7b88307f296b389f0f728c9791f0799462346489f27293849c7b93a4dc4f90528a28d0f0f70f724a4090a26e1264cc8f95d29e8d94d13e19ccb17d26e2146588342c26a6c92710a1ac4c91f146a98072b79652744089f0d6266658852163b846c989ee57cad92f24a464b38830ee49c879390ce69419cad13a5a8658921b21ee1b2939e61d49c89f09c881364418612743b8ae01d932105371261ac9c88321615c999674ec3dc3652727215c8f93b45ccf))))
(br 76
(k 0 0 0x0)
(br 69
(k 2 2 0x27c6c8ab)
(br 100
(k 5 18 0x3899e2043d86f0838ca3593d0472744188fa0a20e4990d142518d512e1d48b8f3)
(br 109
(k 6 26 0xad25c3387b106274559630fe40c40d3911b43c2e88513e594cf1a65a95709d13e93825c878ad26a49c5589d06a354b513e34cab8530d6998a12165148693d)
(k 8 32 0x24a47c248812564c48691b2464f49990b32c4a832c469c650c3b8851264f89b82a8f64b89a95a34a3382b4972361683fa6e0fe7b8268ee2ca3287910a0d2214952d44681c49a9565944294615c28e30819c4f0cb1fc4185a92e12e3b833a3e414818855443684d2042d4349121370ce2047b91b03e16c971e64bc3c85f2c61b4b887112a3a81c88910a24c7b8750b52049f0ab26e9e88397127259444a8a6784fc499351e653c7b9470ab194cf0de1dc8690704943933ca336415a2ace349c33c2acb50b53cc469752f21e6a29630a615c868770b53dc8390b0fe20c9389f45c11220c1a8591e63dc988ad0932044f99e18424c770d614c9393a062cb54dc4491f11a48c6c93910328c9e94521a6589d1068783b89d10725cd309f17405596a10436a723ccb89472360d49885913e20c7b90533c3890721e5149e86590728a4f4878d6254d504f96a354a1))))))))))))))))
(br 97
(br 105
(br 119
(br 93
(k 7 22 0x12b2ce4e49da7a4e4ac9792c6504a4aaa50c8295b2a223229c3284993a0ea828af29e998958a741c41c8f1054c49a823c6b4442742e905494254a10672226d89d84a8a1ab29e8969b6286ab899a0e0e6204a193353c2144a89b1161289684aa3219834a6a276988349074ac2083cca713c564b08ba10a5c895a0a27a8884cd2d2850f0af126444408888ee2ac4ad0714219cb1)
(k 8 28 0x12307706155d1912b43ca582462649da1e2e49894b2664e94329a3cc959352aa13a929050ee9e88797e095a7a2e49d0ca2051704e9170e6578ea22e48cab1752ca8882790a16cb99650ce5248395715e50cb58a2a56878968999728b89192b22e9c89892d12b41d510a193a9282e5450854c5191192625155d1331b64785198e1cc558a2a769199926a24c8b88bae655c579490854b43a89d8a1a2e4e84d8b92d6bc88b95623c43c9695715698853c7349448d5d042972275191171569c89d98e9e8a381d52318e8c8f31564ec4ed55256ad84c4c290a21e9a93b2b28894e0a70ae14e95a1e24c8b92522231c398ab2965089d92515e4c49a92b12524c3b89a9314444d55b1575442a22bc9d1514ac8b87741c26a8895b2a222c839232e44d498a9612652c4c8952721e89e9562a2495050772668c892893574b1))
(br 131
(br 177
(k 8 30 0x53a7220c4890507d4aca18514b14348c83790d25617d250b126414e27a7e14e5089fa6628e25691a1e07d2c4998589025b8a2821d2328e45d4f20a2449597610e3655328aa895d31a214a79492f2594539412b2151514bb2d65d48c925086a462c4a2ab660c5150f27e09d13c5b95d1222143b8492b2998358b10f65544e5511e44cc9195351c306ad92b12a464ae90f28c365052bc2c44e86910627e4b4a7176264a789520a2dd0b14314e216868b72324cc132929622568297212a5145553920a4fc54c91a1a28a2752522e0c28584c9532c2604b994d16e20ca490f28651d5d10b2e42729192522e81886a325f860cd9125414c7)
(br 172
(k 7 21 0x10b0559224789d1333642ad174944a9511471768c892ab613a54cdb2d628e8188588cae24e53f10b22e86828d2d43c42c43d554d44654312d51c1dd412ec998ab12d5c421cd922e10ebc98b1251d43e9430a2976868999454145150f09d21e9a84785393a2ec559334e44e46c90f1762bc51aaa0812ec4a85da722723a90f21a46457d352c523)
(k 8 26 0x17656ca88990952c43288530631c8696524a2864395310d24a9988ba7e25a8790b0954d41764389a9432c52310310321cb9058a36584639411721143a90d2464649290b10a53829c5051b22eaa90f414494488f211b51c439652fa654b090521a4d4bf90b08728e1f48698b1322c4aaa461d4a193f13f5c42750f11b464a99b629a0caa1e154b12469a89985daf28282ec82a46ad848d0510a59ca9aaa09aace8d93f2a65ccad92b2da554b09652465c54712d2464154110e4ccad97d2eed38a320a20a5797f28255ca994332a1cc9f8ab0bb48d1903e9622a26d95f23248d0d13323253c9194321a57d171231c551d2502bc81919544c984b50f5bcb120a5244895d2fc2668d8bf0650de5852308f2ec40816473176588a6aea25ab38a124a24a4e88b91b24aa385d8b113a869b2a28a78519532b6b394d26a1f4a18ada5a40cbb96d2ca4ac8795117e48d39)))
(br 135
(br 149
(k 7 25 0x990ea14c2f91b102524458a309a2e44888d9421172145193a162b794f136061cab90a9e9a7514515671722ce98848d454144f42e97627ab68a8a9e5384e88d95e5f845d8d1a459498a2214e10e50c989612aa5dc8b9531729e9394ec13a5144f4b70ce1743490529c5f899a1a4f8b79612fa57c9c9452ca59c3394f34e5ac91a0613a4ec19c7510a4c43291b11b254829b233610a968670870692e4b70955bc2dc8b93f2fd0b)
(br 95
(k 6 17 0x2462c49d08f364859470ca11e82896a6a246a186ca3613d4143291b28e4d4b912d5245543997727e604ae9032da54c9196544454c919654e42c443a1a13648c8d87b45c4b440d452ba46d19)
(k 8 31 0x9e81ecaf04790e4e8730ca214508812361425b8479235942dd3304727c4ed5709b17cbb13213a5c8578fe41416e91a1631c4f4439b219c58888851451cbb4b503079911146262b5ace23d3312d4e453d570a3ad69f95f13113253d2313d16108a4a8b14ec2faa29652224e4918d919451c9e93b4d43ccc29990f2244508b12ea2744a93b2ca5f49a8c742c1469894926a4ec6393f28e8d8a78ea2ae1769e93b2ca364b9949414a70abace2e4639192a648c2c86b16e1ec8d8d90fa42d1708c90e2c42eca71468688b85389da464c5450d2444cc8a10ea18148c88ac214e1e45187b5144c88b29e58cab9190ea5b53d085284bd93b2d6302a891126ab289e92d262a38545192465957d09e976262a3898a665ad6f0a7131176b797d20a6c82e8b92c413a4ed2d246a989a9232be364c79052a645ca3a3607929c5189e91e36459ca12d61d48d98e0ea4cc214d918e27c8c91743543)))
(br 161
(k 6 26 0xa48d92565aca396f2a60d25585f97214e5886f3cc3cc5b14222e888931174348293b26a4b49895b11e48ca891b)
(k 8 31 0x5389f10e52c4197302c5551742593b10ab38912922744a88107f29eac94e1474944950b0f65f84ac5551b10b2e4a717e204590928be5084950b27c4e5330538f359caa8ab29609b53c8110b4cc4cc5914f2849d8aa92628a95a7a28e4cc2c8a129654c49af20bf4f5230fa31d171174441e61d4bf04f49687b18e8ba06a79732761bc4f92b1674cc3e95123623d1913d0a142d5b0a7a7a57817ea284f48129c63a2e216ac9050a714f17e1f445935146859724444ac828950c22bcbb96d3065bcbc95126a4cc8ca3656c9188f2dc42c9ca6236c2e4988ab2a62bcac9451552568d88526a4ec9c82ba85873272534a496522e5fa222a2918751474644ac9b0a397e928a111922e4e48890b26a4945ad2b09d59c465311420fc40c8f10a28c42cb71022ad3d10b22e4444293524a4ec508d93cc9989898e9f84b50b0aca169f93523254c918972ba4c45d93928a4ec8d9510f34cc638db15e56d0d)))))
(br 108
(br 113
(br 131
(k 8 25 0x174af15e4aa724fc2548b28a46c228650af06548c9f91f4146382852329c28e8fb060724b8a299549c21c82aca28212247c50a5a2c6438755d40a24f90a13b254810870752364a93a42c4149d95b2be25c1e8bb8d220a5384890a51440a4a12e2aa3997128e214938832724c8488bb12d28422865102214244a713e57c4ca1a1761b43e83e88b23e4fc8d8564bb23c4c89392e4a8591232aa494750751231f42d1271764356d12515e204a889505d4b4551252361c49f90b2da50c8f94d2c68283394e5885d8b113f41448c9f24a564b7)
(k 8 27 0x2bc494a5a3e1d4a39390d60831d50d085236478a5a2210b1324398e28a3f886857a365d852c58a4e4d8509162ac4985892e28e8d9250f223c4089b49c8f87f1662ac358852724444b8f32164e8438a394218e8593e11b24a47c4596242c3f89710a27c639394fc4340bb47cb687b434b1216ac84292b2ca5049696d2469e815e25c194996044289f47c348510ce24ca187d2da504162caa7a564a2a0a24e24a5895927a53888827c445570692ed1f1264b41dd1b142236479412da27aa4882a7e1f43a95e20c7988894e5148592a0771632925789d28e4e493a3e1f4338932861e45994125a5149892b23620aa58f314e42c91))
(br 121
(br 143
(k 8 30 0x9f0a2ab90324a4ccbe85520425c690fe1d421c22e969352549111627a5089909f4c4ab1661740c47929e43c43cb127649c23c2ac47a160872ad1124a2b25890309726658d1702052d45c9a9032224944282988515640c3d91112e4e94eb78818af90323c3b94613e1514d45389929a20643c792fa0f29296327e55c4bade5ac3e8b14144ec274972224d4929311461dd530b124e2ec4a8971530d65193b13e29ccf03d95f167146276828de40ca71322623f88b03e0cc3e89a96616c558938a7156588254a720a8781fc5088f116ba89124e28cb388527e4147714f51d1b12515b46c4789a93d2725cc9285b12e204479322e232892ab21a4b7)
(k 8 24 0x11716e2842a89f2d61d44290b27640c379552ce2de4ba9651c5091b09d28a589630b128653847ab622e29cbb27622c2c5032669288b9754444ad3515908542d3112b13e5184951b414494889312b22544d8914fcbb24e17c3f89d2a222c51903047a2e17c9692e266ab892a9e22e4b45189b1162ac9f092a4e958998b72b640c9585ba9e9f86f2d625a889632764d498a7a0a70951424e853c952c482ac2214b2823c9b5bcaa9510b14b425a5f4b391e5d8b0a922626584a9332ea5951712d54c5649696e2ce8da1e0b10a314e4ea6206592ab0a06154b28990ea2142656f1224b453c588a326a8d9490b30baa9e50c9d87b14e4fca39621ac9ea4a262a9893a8a11b494a7895414cf))
(br 129
(br 131
(k 6 22 0x17e1464891f24a48c7529a2844c858a8a194488851bd24a4fca892b28c244a716d5f48fa720b15650f1632048d85193917eaa895aea0812c4bb10f28a45c9512523e564c7)
(k 8 26 0x45c3493b2222b2479630aa33cb694517e51c518275951962cc9194728a98891aaa22e55882a822625d8ad8a722e444c713f46c2cc558ea28e1234f49da1e2ec8891b49c20461c4ea2e5d45187517646caaa922ca514535552929c89390b08155446d3f13a48c4b8a318e284284bb0538a097e54cbf9221e49d93f14231c4789727a8b85f4b198b59539091a7e45ccb09d19e4fcb14942fc9893927a4ec2fd110bf63c498888fa48c2ad5513914e4c50f09f97ec589390f25c27e8da8a28a46ca128e9582625bc59d535543288129e19654c3e96f58c911422c42ac538972ec58c9d0bb45c2ec9897d43c2a6b190f49c4c42142a94924a5655531c54d47085ade958489630aa4ac6386f0fa2142a25257d2745654f0ab53431c750ba51c93a721552fa988bb09631c4094746d1f))
(br 131
(k 8 30 0x125282554a72724cc3490f11620c494af0fa25ca78450911d44b495095414244519050af20cae93924aa28514a7214cb1761462c65f89527c4e4b711e49c07d1163996f24e25c588bb0b71850521a28c24a638a713e5348683d30a1e424a6389f0ee54c3e90d1449c90a3020b49c90d1d41d487095946146589270f24084091b25428c9114527624ca68a323ca11250a720cb891f2864349690f2724c85bccb15e4cc9f851a3e20c32d0f1452fc28d0b16e08117e4893e2ec47927286ac828a4f9462844e5672ea25c3a93a1225143c94315320a31e5d86746c46d0b09122c494851631761e4b5a4e2368b82fc38847244990ea20c878938828e6514af11b14eb089289524e4f8c7125051a4a45d3b2361464a8ac94e0a31cd751272fc2150b21e4e82786b17e2b25387d08b1943a8af176868a29532ea22ca894710d45c564b0953494b789ca3e12a858a9afa1768d83e87512aaa8a991b43c1bd052c4cf)
(k 8 25 0x4f8518ab10e4948f830a8e5f8850ae1cc4a8a110f2dc5747709f24aab9171314cc4945589110d47c4e86708728c445330bb4b455cc08851572ecc193b17e28d1b0bf16f2e6488b129e17e4188f16693847c9a8753164e847d4354c47cbf2fa32c8588fa2219429d1b053a365749c94b1761f44f82e88b10e25cb109719c3a95524e2153113d25a5b44297d2225bc4d93127227c538bf175274b29320414d42a89d9321a49891b4350f10f0bb494479272c24f4b68930fa829655644f5272fe5c4d0947272444b194d2fa504968652b6414a785da4a2168d91f1268b99e09d4c49285990e21ea58bb15646c274a322e1ac8295b29e63945)))))
(br 99
(br 113
(br 130
(k 7 19 0xbca6a0d29e84fa8a184bf8bb29a5244ed592c625c2ec77972276a0877a9624a51456cbb2968d89e99e246988288bb26209f1329886913f2e44b85d0a11d4578bb0aab789eb0a1663e85792613e1e4a587d1662bcae96b17624d5947c2e41328fac646d19)
(k 8 28 0x58c9c9710ea47d5928e444598552362ec2045b9472da5049d93522249cb28a24e88f064d49b509218c1a43906a13a988858ea1362089885a24a4d4c892d46c1d56d10b1540e5511e4ad0af1f41d49a94124e514a104ea625449c96d0ea5149904d95a2ecb687d0ce20ca28ef24e5c8a2a1a24627c578b71722ec1e51f2368c84b4a689f2141686907229644491885a864345d8c0a72b282151f46442d311255d4308928aa21644430aaa12742d351475142924e91f0e615a4f89316e5544b8af09d2ec4193929e09d1942748517288857a1aac82b5271262bc751552ca5d4a29252b220c3a9de4385c8ac8bb1064393f0b92b2859390ea10e8692520e46c5d0296b295f07a1544386f0424c48524a0850e229d0b1143a95a09f42cb923220c49c569de27615a43a461311d49293213a23e4fc779b1246568831765a4308b94d449d6d043a46a28b189aa2249cb696928a5085c91f2165b45d1594e53d))
(br 119
(k 8 39 0x2ec8c8a727a13a1a450c8786110f614b911160450d4d0fa5049c8b2a3221e47d672141957501ac9d1568f9551320de29d4707a12c41867354354938fe272498968a5a76464a08ab0fe24ca7aa21762142ec9ca3e6793d2be22cb197d35e5e4c39572e654cb594b1462ac50949274a894d2824fcbd8732aa1f4a787f12633c5ca8a27a49c750ab27aad8498a7414444879512f2594a385595b2a69e9451464e4a594f1434b53513b2962aca78791722ecaa9350fe24ca98cf10f49ca29052a256c8ca6213d4652515f14521c4c8b6a9614eb384ec8310e47d1911917413253a2214e21c5b8a30a21cc9c9262ac15a9e94b1d423e4c94f2b249cb88ab27e23c6487110e26c45963296184a287d1728285395b2852314313b33d07)
(br 129
(br 143
(k 7 21 0x9389e92715943c56d4f214275630bb1466a87920a1464149394215905d5a4b932a604248792aa9289e9052644b42b56352c51c7d155246594a79053243244f5275342b45086b0ba324a49a93024143e89e93a3a851828c5b18cad95f1ac55ab2494214bb0f6146168610ea174aa84113253c274ad8bb1324385da7a2b53903c95114eb791b15e12c3e8655554b41e49314927469d75079062ac83aa9a2aaa389293d4e531)
(k 8 38 0x13153d450961bca996b29a4448595f08f45c3883a8fe0b24b8569675b42b44e95e9e8c90a724cba85b4751234c48892d236508d50ca1543e8770a790b22e9ea0a27a52d251720f207945c8591123246c928b929ccf15625a23c9c9790ea324aa93109d494a5877156ac8879760b908513253a7a27a5794b3021368c87d17421e33c9d92359c4144d9190aa51c578cf49c29d1b0fa62c2ec479730fa4e57f12654ca595f28c16ca383286f13d19e414ad0b21f43387f12611e5c8c91322bc2d897142a785321c1361d4ab9252b621e8594e1fc678b91564ec498872a652c52d172be3589e8a0a1629c9d891ab655c0f291a2e26288882a9246c27a93a4a0f248c88a9e11115a9e9054644945d096a16438c910519e274b90cf27a4984ec67a1e1f43f87524a24c6482049d29caa95b262ac89d94b12353d512cc06f15a0fa4099e48ca31261746489297225c4e4991421d507))
(br 131
(br 130
(k 6 13 0x28449504504991d44d48daf229e30892a92159495650a72e44d5510bb236574a09250e21f42e493464a98418b933c33d45)
(br 46
(k 4 10 0x29c6111624c3289902533c8c975099494a3)
(k 8 26 0x42c1a42a95a33c0d64987d24e9d93a42c4589709d1264083288b0aa23cad0ee554a30970fa22c4d18318415e1ac5592514e2ec9d15a22caa8d50d220c2505d93a51467a360d23a89190b15a22c3d8b70790a280c97642d5914e60c9293a2045b8192ac9450b64e98324a2dc408c6518274379511921ac67879102518aa0c25c8750d2428b291f06304e9721191722049d1451f2161b447c7915113542cad0ad2ac24c4299e0aa42d252aa518408390b447c4b89a172b68756444ec4f9230ee19c8d892a164c81f49293a514a10679462b21a4a70932ec3584d0c21d45086610a42c348710ee1f4b388b15933c5089319220c2e4bb0c253c2687510429c27cad1632a21accf99321e1ecaa96f11f59cbd94113b4b456d2728a15a9294619e3251b09d2ec2b5170ada3e2652308f93a514a10a31722ec60ca10d21f4499551321d50b29e2782042165c9261dc22cad28c1846b08223e508d50ea1a575)))
(k 8 24 0x13a598a311f29c5d8831725144d9363c90a444c096d0fa5648f89f05608c264a311626a5c8a291f13e28c8c90e1721f847cb91a426cbb50c26c1f49f1ac28c9e8b33025dcb696313627a939172ce28628d3105552c5b5192b41362b48c94514e518b346c8f4d50f2c61ac4d87709d302538671661468d96d28209d4d46a8878e698835a1a49447d5704fa7a8b8538770fe1a45595910e3a8a5ab603292d47c29d3121428d350850f41c96f08fa624ed4b12d5b452d2528209e8f28f92d2de1bcbb96d27652d572362961e5172b426a3595929a4f427c4788d90a5389904726c3f8519564342644e8a71562e44591b2cd2708f28610e4e89b0fe5cc3b8ab22e5da1601894b2ae5f44d9252361742a96b21427c791168594526a23e29c8d8ee2bc499530fa8294f)))))
(br 93
(br 119
(br 135
(k 8 28 0x5d4564a310736c28d190ea59c5884e9454c44b517172262a58179112922bc9c8ad1171ccb08c913a55c4ed9b09528a988b129629e9a8989692be1d4a794b46432498a4e09d52ca9af212d54c79ace08a2b4518115452145891126a4c42b48b50c4b44285d26a444829729e808aa2a5a2ce5788b9421834f53b12d41c4f54f13b26a53c5d50562c5149a90524e958af93b09d0af565174e41144889693a254d6a324c449c8394925610a9e9315858328e4c4bd94f30e63c9a9712be3ccb597f23262c2789f0be4ac3d87f10541c5b9160314644e8855f42149d9729983a8445272d612a2b5595bc5194b09d2c4214b91595c4828acabe2b2c584ea622bc458938952964ed470a715e4d4959775f411ea996e8f8254a716e2fa579452560ea428999672625549c9352862b851a0e0f61bc4d8a716e2049e8852e25241b64e88a3cc519ad2ca13a54cad0951745ca5a41551)
(br 131
(k 8 23 0xc79c60b14ed251271612548294f24a5c42e5491055053317d28249d4309395e2548b96f2ac49d2d0ac8b94157912a9c8853165e4ae94d17329ea28932fa24e968558d655449d432925055b1051272552b13328651afa38c4896d2b64ac5c96f2ba5e4a194d2925a4aa94126a4b451a8e1274ecad9430be2dc4789f256256a39b60c94ed5f2a232a24cbc9650ea524be9412be28a82858a4a10293892a8e28c15a969b60b2a785585fd454cd170e32e519)
(br 139
(k 8 20 0xa5945232938aa91954c5d54112728a798938ca27a1882e8ce122a7947244bca7a4a83285a2a62e84895a284a484aa3e2e52d09e88a25a2e94d12d58cbea662a64f4a18852c22b45d49d1d4274be95528a14eb18750ce9c84e5451632442747515a2856509f2ca4f44d8ad06b2742223595627aaf8a74ac156274678772fa584428b714e2846b28a2b5250ab27a5549c899a3e214af9491924945689d883244a79630954ac1ac591425789d8550ce2aa57943256284286aba3e1454f5330954441144e9ad29a1743aa720af2ac411452e4b10508914cc9d8832a65d4b09250864ac2b96313b2b210ab18911cc564ab1632e505)
(br 161
(k 6 18 0x29d2d2f620caf94f1225749894b28e494aca0a38cb09412ca10236c8513a4c4a48670ca1d4ba92549c29d3317559ca8945)
(br 136
(k 7 19 0x5a4714d4b12da2c52b0a224e9697911e3cc49c2bd3947ca092a26a5c88f9462daa48a0a3212a26a51a62232554a7949262ac85caca29665452d650d2134c290a0b2b324282592a4d447db12725b4ac94f4f44aca495525a4645e5572de594ac93127a23cdb)
(k 8 25 0x1272762bc99ade214a59630ee09149d5311615671a3e0765882509524e2888f8acaa25044189b1165e41a48f2b44984aa5612a5b893ac204349c5397219ca2813aaf91e0ceb38b3af208eb18b38b61625153113153c2442bc9d1720d6429491794b4244411471e64cc950f32f25185c8cf28254cab07528ece89e9334c428cdb0b10912744083992a36ce349c276988db06b51c28cb74ac51c9317d2ca27a8282d92738c0b69994927aa982555724e9684592752c4b52b15316262d3b15327638c4895f2b269cc597d59c49827cae9c64c4be92b276a383996e8fa3213d58c9896d12224ca09610772e49d95325651433aaa0b755c2b93b126262938a72c219ca094512523ca1))))))
(br 103
(br 131
(br 130
(k 5 8 0x51893122ac956214244418ad2bc2549f17226a2e8b1)
(k 8 27 0xaf14324e4e8850d50af10347c3484ea320aa4fa5a1d45192a28aa084ed454d456539011c9d5142085d0af23e488774cc21e11d2d5bc1aa9984ea6a2042d85d28260cb188527228cb7b162b25686a94528e5e4ad95d147594b8a325ac6054105a1043485d29a999355f4255610830aa2bc4fa2e05792a1a4274510e2ac89d92705a20c268650ea9a8399022a24b43593b2b40fc9c96f0cea184ea2e55850d2d091464b915910e4ecc59512c6584a79552862b24eca7a3e8584e8832164cc8b83308222c3b8af1262ac2e86b43427656c478832164b4b283f15e4e840a061144284089a0cc584750d2146c684108717421c6b494154139250da1d4d784a87212c2e84e90207e55c8f14f26a8589695521e2668b90d232595990af60c2bd6d07721c1b40ce4793a21c5c88b04e11e2e88140c514a304d50cb10ab15e2742b47712213c238a7a8e08ec185d03128c4284aa1e24d1b))
(br 143
(k 8 30 0x26ac58d54f49a9493164e47715714c98993146156b589eaa62064883bab60a623882a3607c2a6ac89f272204b9836a7a58c889352d693843a7610e5780952ad5715e3b89d15a24c9d95b23627c5189e12a28c23a66236a59430ad2ce40c5186a8be4342991b13a878274568b115e58cb5a0611c10e818be62c54d7d15714c2bc7713e172a194b236435470204b109c8ee3884f1aa28c4e4531725944988720a8192e04728c1ac8709e55c1944b4d527c28c4f92a13e4b84a8972c42c48b1271468d858a1a16217c4b93a7985650328e2c48293915e0eeb195b2864eca5a2e1aa23c54c9706f0d6558932620be51856a9e22c17caf15912a45c2787327486843a1e2ae8d94b06b50c51c8795312e59c499174ec7b)
(k 8 32 0x11e594ac8b92763544d89f1331dc8f2d61bca589309b20643a321042e8b097d103514af9491aa2bc17c56a5a9893926a2ce216938af2d655ca38411261622e897494aa8988be96f2548c8d52aa06f23d0b44424c5ad2712e55c9294746c12c4954b0b646d171112624187994723625c8ba1aa790f20a28c358464569550ea20ca593651c9c9351274cc428a30d657cab81249d12a2c42449b09b21426c5304d90634a1e28ea8893a4a21e8286709b13a8b84cc4f8b14644f547127274a891e16213a4291143443c8ba3624d43)))
(br 113
(br 83
(k 7 23 0x4789d13e23cdb0be9681a52325412c1a9632b45450505f11e8d836d2d08f46ca124e839311232be1644d4a128e19c478ad1bc36c7f04a9224948d8a11594149883a8ad12a274db2bc0c24a8a120a434b705092a4148d90d29e27d33098a1a21a9691910e5645688f2824e4b9ace1aa5945588f1232551105d3069588390523659cb908f3cc23d3d)
(br 131
(br 109
(k 6 23 0x25a4b4a11849d9510ce5b4ac81aa0a494a0a4651c4ed7f09613eb48508ee13a28250a1a2465644f96e24a4b886ac61621d442a32167286654b096d0d25dd8f2a22dc25aa3a9e4949a97f1455e45696f2c68d927)
(k 8 26 0x4e8af0c20b6bd84b29e2ae9a93925456899ade56cad32a2ce4a94330e57459d512822b28c84aa8a4cc2583b8c2918438afa3e5044b49f272b1823e5792a2e84794209f4ed8314f09156455a1a1352543a84d04a95e2ac9d0af19c2bc330af104534a10ab2041d45d49c59c2bd2d46c13a1c81a877134274752c692823e9d89dad660c9528e2148692514246c970210915649a88524a5c85096e028a8a47847b2a13a3d8a296e12eac97f2c653c31ea18bba6648c8d85f2c605a5ba3e1252dc4102384aa3e3b90e0ee5c8114750c419c2f89a84b8ea2b51f0ba2dc4d0ab23625d6d0a160c28a5652307209c4d48713a11e338b70752842e98308f0cc2844a90614548c2388313c0e44392e5796227610e4eca188b10a2445695148c5ad6323e49421455d2515a4cd590912e505))
(k 8 24 0x2c648a0a1dc55c1722249cb585950514c47d2b10527c3395e1425b855c869692724b4938b72968fa4a122434ab08fa22a788292e26c47c3a8972da2b4a289b2c42dc1d4b120a1a43287b0b120c3887f12725a4889a8c25444d94b46c0971dd1f15a46c389e613e2144f4ad24a354328750fe2ac4890225636c9c8ab0d62444351f2963cc9e93a2e40b11549184113e4f49d80f4af12e0c824aa249c25d1b0554b42bc9d8050f652d3947cd488dada2a2a189128a4a84cc274438970ca0d69993e10e0e64aa5a4ac61c2994309f4cd3b1474c412a48a4e1ec27cb747c12a8f8b72c449c5889d08e2c682a3604f92d2a622c9520a46ca392747c589e61252bc8317226d19)))
(br 87
(br 65
(k 0 0 0x0)
(br 130
(k 5 21 0x26654d032d69e9312765049a847a4a11e9185f1422b4a286716e55c8b843c47d171924794e1cc8d907)
(br 173
(k 6 21 0x950ea5883a8e24948f15a244244d51262140cea78850e24e84294e4794f0ba4e4889310ae24c4892514e354871b624657ca8939316554b3a7a2be9586d8871bd030e64342d8ab)
(br 172
(k 8 26 0x6a85889507b11eaf85f5a321c1dd630775ac83a3e11e9993b04889547c559112f2464b694126254c58a4e11e2544ea2e2aab089c8915144b44f5532f6464aa91124a2c41c96d11f4e4c19452824cc9893b62c0d52444389547c8503907141c3491124a19c3d8591b63245f40c13a8791728a41c6a94e2b447c939390b9a3e9e92d232819aa2a6c1847aa22e636d331034c423e4c48f5f49a88fa4a5ac43c938772ae2dd2315345c0ed6f18b5845cc23c7708e5fcc19932f60ec888b72ae464b096b2a6d18969272de059274d541c10a4e8d529c40c879734ec464ad53c3990d)
(k 8 24 0xd50728a29c879231234f4259112824d423d5316e13927a60c4393b31e584a4945282444478db24681a4e21e49d5f0a8ace23d570538d54f4a094d2de5ac9291b08f47d232724d498965282444a69572d658cb792521a46cdb11f41c02d3b256a7843d4f2c649ca291b0a641c29e29d3d48d1709e93b24aa792b06b14507510e0ec4f57526224d4f23c9d853ad6056958a98a625633887a0e21e13a8382a8ea588589a346c53c6a9b6818b9a1aa383d8a70ab47c3a84a93a24cb7850aca41c2b46daa211e589570ce2dc5f15f13d43c36d3b0e62ac0e4ab87b2c45b93529a24e8f8a79070ec4f51721a11e51cb391754c28e81881afe9584f5034448da6615325a8f9112824d448d452be2dc51d2710745c3548b8b6a46514b085f4f42b8ab2ae0a641c47d1b14227d630a8a0e9d8a79074cc1aa9e95709a428838951b65842d86f2b440ca70e643477)))))
(br 121
(br 143
(br 83
(k 8 28 0x1aa45c2ad6f26aac87251c9c9030f64a8218da25c1684532207727a6a8ba12e2dc8513d1562926a93512e4081fd3d32442ca14b40de4397226abe85ca1a0c6086b190328c5bc21d0d59c4d428c228861944b4ad06d5d4244c9206a887506b06d0de2687b11e08c0f83302a5cc879332be122518952220a65083290a25c9d09d07b28c348a10911dc4f89e91e11c244ab04287509a11c228a31561a4929350c21b53d1fc3104b823846b38b38a368c14d6f04e1468188187667d1b027cab1313548d94315a488b90d22849389710e25505)
(k 8 27 0x2de1c44086d10a22ca991b49c3283329e93e2840f97d11654c8d92a03a9226649c8612364a9652a21c8c910f0725c823c9509f25c9d06b12a3f84a95a10443c245510fe2b4428612ca1569e81f09f0c48d89d28c13a4b89e0b923c25ca315a6bc3f95751c0ca4f91e59ca3963244a98ad33255c524d521a17c50c6d1922e44b81f11611e40c4293a104ad90e2ae4f44f53327251c5094f15a8b84b85307249c439250ee5882042c4956649c88513e4345093d11b55cb711710e2042688515a22c25d4715340c5091b2b65cc2d8ab0de17c519632ae1dc7b))
(br 173
(k 5 17 0x56495514cd9532362c52d206444928a121a55cb18c2a9661c2d887)
(br 75
(k 5 22 0xa72228791e06c409032364a83a89526cb29251171fc82892a1a21c29d5110f28c43c6f0be1dc4f8b7)
(br 59
(k 3 4 0x13d4f4a729611e8b951)
(br 53
(k 6 18 0x45d430ab9111425949d8f623cb395312d27c9aa7a2eaa584286f22c22cb150d0f08f14ea8887a0a15943d0312d206928a192d2a254c819115bc4648b8b143449cb7)
(k 8 37 0xba96730a2b90b13e54ca493511646c8f22e5bc27d332aa1642e8a12ca544378509491495d41224793622ca29311aa2e4569514f426c7f43c21d4b049c5d15a27415c1387109e4a84e93e1ec23d110870dc27c6f296062b3850a2e1fd0f2eea1850a4a55c4f46708128a27c142478672c64c4a2a7a544b709109109f2a64a96126a1369889996e52cb395143c398d50b746c5c8ab11c4ec8881754f262284889350ca09a6a8ab4b4b3856412aa2a7a9688793a8c843c9e93a8584790f2dc2ac5bd2d45c42d2506222e4656311719c42ca3a3653823c2552d2ae12a4d4ab96513a3242694e2e45083108f15445898aa21042de54d2d1744c567236a794b17c32a514be8b710e59c568590c61cc368812ca5543a93b0be1342d898942232a195743cb1043a5a444998a116e52d0d093a065183390f16e5542f9491274f505))))))
(br 161
(k 5 15 0x96a8e48d5116951cac90b23c51d6312d0964f886a7221a9584389f12616cb196f28c93a0e4443787f)
(br 129
(br 131
(k 8 19 0x14e21e1ac6a8ab23656c3551f4b447d271190bea08a124a9395f28e524a291b34e5ec9593b04ea3e2e54f0b226692851a8223e5384a9424b84ec9514e49ca78910a7514214a12aa9c851447ca711f2e4aa8a11aa2ad2d08719c51d2b23629a56d270954cd6f0a36349992a2142ad2515947caa9490931021754d0b15e40ba5945898356cba90e2ce4e4ba8c2514ac8b91aa4e52d12e5344e51f05392a21d170b25754707712328c93a822743090e24c348810932544882894212a4ec338812ca58892a8225c4b43f29a6d851d611d456cb89253061d49d89732228e8f8ab46c53ca28b902d28c43cb111b2ac4b54113b4cc428499aa52451d1f29a1d5510589454b42ad3328259425a1d90e28c53ca29412bec58a7a4a14f15628d8b4ec47c530ab0c45146b12d0a746cdb4648f)
(br 149
(k 5 15 0x9d85c84eade4e92d2ca8789ea8a2deb188fa365386711f51c828b10a23544995f)
(br 175
(k 6 28 0xac9a311f0972753d564a393324617c244572da4eca29050bc88723c21c4b96d2764ea3245c11f62c8f11c27a47aae08123ca106b28e5149987b1fd0f2d610e518938a62a63b9252c619c8d95b)
(br 152
(k 7 21 0x60d8329c750ba5f423c5f55921ebaa8ec194e27a5052325443d7109523ea693b09691121653495232c588fab64e443d452a614e5c85658353c8f93b1222e44286b1465ed0f27248cad8ca0ce3b89195624692893891a3e82859d0f26c47d1b)
(k 8 26 0xaba7a42c6ed2314760cb989b0a325c319770b89b6b686da7623e99847c8f49cb084f51f2725f4b0955172a4847a2213d14f4b45197d0754cc8f27626c5ca3211e48cb8a8a2e22986b20a14f2462b648d1f2fa4393311f1d4a084ea9a08f4f43a9395b43065353d27246492a4e41423c4cd6f2ac4953b1270b95bc6d97d58c53c6712558425a49d672762849195b29a5049c9052c64954529c142254ab27610c4d96128a3b82551f2e21d48294127648d1b09184390248c328752549294e478a7aea18c2d8ab12308f43c6b1260b78d521654c43a5a878fe15b5651f0ee29e29c23c9d2ca4949702292e65c159231262b43d95b0d6589870ab336b188f8a608516225c91a9e29c9b08f10e338ada0a46d17)))))
(br 59
(k 6 23 0x8f2848294d0ce4d453c47891abe5352d126464a4835a760b148c56aae1422556110d11e6a89724e839112a615f09753d2d20a504938478a74645152518b434544532fe14e41886ade24e8587f0de8d88da624f4a5933)
(k 8 26 0x4186aa5a54488a9e5949189e95a28c23cb714b15148d7903b5bc8d85893151c10e47a162225fc8ca660ad4f45889d262ac8588fe12d4c4459512324f89d88f142868508a627a9384f9511ad0f02151b10e2be96a164eca291929c0de50a4a56c27c3384f94e2ce4a86929224c10a48aaa13a4b8b124a2b421aa79672be8d88d89313e5084a8a110e2b4b708da1e24a8c95f60c53cb192313e21cb28a7aaebc817c53a46504bf89312e5a56f085051a1e2b48d85f4b4b78a1126958968868be2d2a796f1235650b179106ad850428c871354ed2329a28e8c830ada2723a9051450c9284b694d1624650d051a46ac865d230fc4649312d28a2442155926aa88afa4a29e8591e49d07)))))))))
(br 87
(br 113
(br 119
(k 8 22 0x49c5588f8b626a4ac8316f4f45055d10a1b66144a9652b25ad230870ea33a5e451cdb2ea59d2715947c1ac5593a23e4f8730db4ac0fa3a92b2c51912b15a24620c872be4fc319331324944ad1f2dc24a9594f10661c23c4893348c4ac919162ac15c4f0774ec2dd6713364c2145688324a47c458ab276438919332ce33812d2327e4ec8c82b2ae5342d94e8283e86b2b435891a72b383b15b5542ce9da6a0d61e8851510ac2ce9186b62c1ad9f0960d65889391615949d7513b13b2c52512560c0d6929234142142b53b13a56ca38b126ab5845b0e24e244ae9192ad07)
(br 158
(k 6 20 0x8f5acab9191712c6ae85908551c4146915925c55d4f048a0a9889db061cc48d1107933212c2c8752766945896928eaa85b873222568ab93b16e9589da4e8f8959234e4b6945)
(br 131
(br 130
(k 7 20 0x26a5e5552c64fca98aaa9a26aa898d2ca524b8853c7510e524a095313f134b193b06f674684ab49446c8309924a4b848a8a2aa4d4a10a29064d4b10750692b4850c6885244399231628c8ae9332820fa9a8830ba1cc428999420ee9f83a92a2b49f)
(k 8 25 0x8f8952464644cc9a9394ecb28558952c6938b1af2b384e449c6b2544993a0950ea2b44894719548c4784b59c5594f56c4648f88fa76b584ec9a9470561ac6596b59c49d1f1e41d48b24a12a11f244d50791392449d0752141d4ad0d50541c4450ad1a44e48ca8209d4e43a9790752b456d1949c354568690872145909c94510a4e82a8ea5e4512b43596f19e4cc4583d32a5345587512a68447d51095104bc8692aa9a83544eac68688686b12210e5549996115a3aa4a2324b43556524a0944b44d2f21cc428baac8a688319e1223aa362361d42b45b2640ea49c9290654cc392313f5bca38ab15912619c938b725c61c32d831562aa4955b0b3a4ea98aa8ce4ccb689293b23e9184ab322ce594b194d26aa286594e9c893947464b1))
(br 172
(k 6 23 0x870ad55c988ea4fc3e97929a5449383925a51c9a9392221564ea3e2dc6d8939392c6554b68a72ae2dc928cf0aa1e4999621624a95b15713aa4851c988d52461e41d4950d54142ca3e2c4929451062dcb68a728219d19)
(k 8 23 0x9592ea99350ee4fcb296913154413c2be42aaeb1a0a12e1dc950971422b498aba17730654c56a0a4ad3b25a51c0de9aa2222293a3e514166aa82155713b1225fc9709612e88a3e25625d270952dc2c467053a0a568938baa3e46465a8e25a25a49cb1a565b4989450ba244a493f14746482ace0fa464ce885282244569311475e4832468d8988a689d4aca28b12f24ccad96512a0ccc289592351c929b626a58c93971282574a995b26651cc298d10a354b29492da9c8a38a38918a3af2494b29332b654cdb14760c478ab49c8f851c7d4e41149192520c47c4e8d627d0d08c9631574d44e85692a494ae98325a4e458d0d1674442463a9622764785696e2224352747cad8db11f2c6464b7a8e51487)))))
(br 119
(br 143
(k 8 20 0xe63244ea76544988915bca397d13e55c1cc545234ac1988cad622c13a3995609325a4cc5689d22eb796314655c4594709d2a29589e07b0b22dc5396255c4ec8f27a4c499a722c64c50f10f1110ea2145189f2749e90515b2924f47f08f4cc5383328e9385392710f604348ab09e93a8b84ea221463e8c0a0a22213a51d0f246414bc84e94214e48c752a6232ad8ad89a2ad3103a92a244930632ae0ac5b88f0e621c23c3984793a24d3b0f656d5915b1fcd5)
(br 85
(k 4 10 0x1171324c44ed194f4888690fa28448907)
(br 88
(k 6 20 0x1470aaab613aa289526a4c48c90548c4190f24e5a5070b653ca996f04f4f48895f2a24c48291921e9d86152722c4ed6b02893b0ee29c8ca4649cdb09caa251c9e9312224652b11112343d5d)
(br 136
(k 5 18 0x9529cb6a7a154d086930256c1e8732f21f4ae9270fe6a89ea6a27aaa81c44c94d24e4e9316344f565)
(k 8 26 0x13d254488648751270439928ba7a27a4c89e85327c48c2b09e931106278f60938f228c5f8e625435a1e6044f46490a0f62de9d87d262498a692522e4f5390a284f4cd350989672fe5bd3b20ea393a08f41c8ba0a22e25848d07083a662668793a5bd51035a4e4f4259512de4143d83d09127a4295d5ac5fc8b09893a21e4e4938912d29e9812ba5bca89492aa56c9291936c36c939171fc43c9e8db2325548288317e48d2b09508ba761469992b2324e84aaaa13a9a8a8a0a23234e59d2313b49c58ca794534e21d172f25444f55b08ca7628c98927256a381e8f622e122829426a84e52327a1aa8c8a3899a1e93835ab629ebe96f2bab584ea4a133274214829aa2c695850a4e2ea24a0e2460ea3d90524e4e8ad122674aa92527e59cbd89ea66564ad9312321aa3a99f4ec21e9e90554424e9e9510ac2849517f62c8389187b12c5191e2322469e9252c22b44e95b05651c9695727258c4652736ca7)))))
(br 109
(k 8 28 0x53a7a23c569552368188da8e4e49a95727628e959112e64142fc6d17e2c4359632ba214568734f44f439a56162cb94912b24653c9d94749c21c5308f17c4ac2a64e9034f42f94729e3f91907f28e8da1e13128a8794913e21c5692b12225c429531aa1cccb1274942a614e8da8e28e9196f1aa4942a885142594438914342629194756c0ce8788891e2e6a392327e276659252ae56d3310d0763b825c8f2dc4ac4c49389f2b21dca094d2ae9993b0ae24e3595512753c4acbf087a6691893a1a5bc1ed5110e414929192b659893)
(br 129
(br 103
(k 8 26 0x4b84e88fa36164a707757c57cb30a761cc5859afe166b388fa1e13ab98a28b32e625c588774940ee414aca3e258438d62725654d49c59a3e24d6b232514cd98b22245c4b94123653c9f9330be5ec2cc9d2766a88d8b322c244ab08c8a29172326a92a2ac3b93113f46c3d84b91629c518870b219c10e29d1f29e27a8b93123246c9114744425a43d1f28a4e42c8510f222ca08a71464140f8572621cc8524a26254cad32c28c32c4588c8ea4a81747924424c9905513a5bcb09625048b925022a721163a9560de274ad0ad46d07)
(br 143
(k 8 26 0x4390f32cb593335421d8b0d55f4b78c922e2b45188b15627258821cd524c2ad2b05ac4a9aa3fa4e25a1923f858a8e2145189fa0a8d83f86496220a8da4a0ab1fc938b109351c428951422b432d0f23647856c7b2ea49493893ad651c2c8ad07b4f44895911e4cc8b89315658c8387324662cd50952b44f47512720e2ad251911ec6b1272c687828e939aa9582ad39256be89693d20e5ad4f1490d55351b0a9a4e6f451d5927a24519274091564a7ade20a1d492a364e4a71232561ec29ccb0cb54c4589709d2ac2c4770ab5d45f4a99ad34e2b4baa3620a4ad2709d51d31)
(br 95
(k 6 17 0x2624ac4ad0f22227aa994d28227a829491922a683895a3225692887a2e14e3548b85d29e32c8788b256488324b124c8d955)
(k 8 25 0x1072c24445150f06f2544e86319228a1c8a288e538d605994e358561315854f04aa66a982297d15441c9c9231922cc379aa14613a13a87a7a2445684ea8e4c4aa9530ee13d2748f1ec2541cc8532c276478ad41432c10e9192715908e32c4b8878f61bca72d65a53d2a241c8c883aa63a813c838f62584150f2b628a658fe22c55848c9d2aa56caf9832ce5446597d2de53c559070a751c82a560a7a7a5ad0f087a8a4fc4f5172de6152316512a8c891a5626688895a0a25625683a4e28a2b24f48f22227a45c8396b2da56c9525649d471270ab19648c9520a54d3104a8e61ec268591311d4a72c412d072462144c8cb1664f4af9050d2999172820a145c9113d2b43f96313d4ac4cd3f2aa1bc98a4a26611c588b7a4a0d6bf90527a53c9f88b0de3549593124c14f41cbaa8e49d1b))))
(k 8 30 0x15b06f272a984f28a1ec4390d0952725587907929c544a30955bcb113e25c0d43a92212a6a88faba1462548511f2b42442fd391aa2b44295351c29c3593125c4887b0ba1acae8670f229cb194910a2c4a299623e4e95722e21c274b308f8489314cc8b9aa2cc9c9a54f45156109da3e28c47cb111645c59a362cea983551f49c3e9561bc418472f21acaa83dad2266ae85cd3355cb097b13915b59c8f9a73325e5270abacea296f28e23e878929355044ecb797b27249d2d0999566589d92709513a264b0a1e5bca09aa1731cc558d545c2ce8784ed0f49cbc9512b651caea3210e08a1d45143d8a725a9a96210e2a95d2de21434a1a3262aa588933360deb784aa9e5142b52710a8da0e15921e47ca791915a49d3314149447d310d62cd0533c2c44a90d105214569472ba46d230339964e47f)))))
(br 78
(br 119
(br 135
(k 8 24 0x4d8f32762544ec7b13128c49c8b0a152c4b507145464a48b290a36d470e62157104e2624a9612a652c26a2d9220b62a84db0e1fc12a9d93e0c6a288b0452e429cbf14b28ca48888ad17e2143593b36c26a88962276514a99494653d088a626944f4b908b15458d4b13d594515970b15cc4894f352644b6939232524ce98b0fa2852b0508a327601e4289b29c2a8db0be1f428c9f2a622e3f853ab21421f94b07f2b429c9d8a29311e4a587d14226896972145284b14cc0c4af8f326648c429590ac9714ec4a92b10a538539422d6ab81fcd559c4ad5312328ea584396b2763d849c910fe28c958b7a965684394b2ae28cb103fa6a5c84a93922d1f)
(br 131
(k 6 19 0x4595a1b65089515629c38d431634644989f2a20e62553311928c4cca19452a258c5185c8a74ecaf8ab48c5f850856a46588c91334ac24c22d2351c25517)
(k 8 28 0x1251e447c9517e21c558b12762ce47c3f86a88f4b4a389b0a719c428b92da53d3d0870a705b276939251252ad2d0b922c4cc9512d2b45f8a324623c27aa28b916528c648ad21424671a7e0a721491a562c41fd6b2e62b5272a6604af87b2a252420533256256428aca9627a8b851a8e1626484c4a348c146439271924585c88b4ec29a39a7e8fa3224649c47d3d17e52d3913315928c5896f272498a59332849a80a74e4a4ac6584b691925a4ac6527a0b42a9951474c40b21b6439466a85184759c22d5711f15c27248d651aa4286a8ce24651d4f12b4ec28c2e53f29e4c5350a72a64c4286154baa3e3cca31422544c45b2da5844185199e2ea5bc7307f13528cb91611aa4582ca8f959644b091926250cb10cf19c26a4aaf225622d4f11f2ce42856cbaadeca836c14587594478a132a1541f4950d61e4589311492146a9c6938588b945d11)))
(br 103
(br 129
(k 8 21 0x1ec4a87923c49ca32da16c8789728a5644444c48c8f628a8789887512285847a2e16421d251250f68f85143a90e2645b14f2b68d94e22228e28e56a3ea58478e22b223c7d0950de2b4a2805a8e444b101194e5584794503929c299112e4a71025acb18ada4e164a090b222194498850b11d45d53123616252c8b89347c4e52505524a568b29225988f8329e623e9c8a2a621d452488a4e21647d2522e16612c28c6f24447cb18a722e55829c6f24e1d488a360ea4997e0914ecb58930ea47c53cad11628e8d9172fe2ac43d27147504b184791723e9c85596b2c62048d94521ec5823cb12fa5ac4096310e29c5ca4a24e23e9c8b114c56c55887a3e46c2c9192fd07)
(br 121
(k 7 23 0xb611b24a2da9e51c4b8598b2232a18b914e26250c4393f28e4cc8d9392968788f11959c1e48d8ac93143c8510b25416c43c8743456ca3053a365f8de354be9512a662c8c93317d12c518939593169d9251874d449c51b0221ea389710f1ec29d390b114686851ab62fc0fc49cb112a2151b47c32a988b2a1a2628f85388546c2a93d1720b49c80ca1c8c21c44a8790391f41e49915a2049e82c9729a821c6546511)
(br 113
(k 6 21 0x2760f241c2b5352c4450991942a8d528ab188511f10a4643f8ea24c15a3992a0b64888dae20febf849d074e441c8b02b447a169393912a5fcb888594e1fc8f9191264388593e0b910a45a8e05b2c497)
(br 133
(k 7 27 0x11f0794b45189517115952cb792724447cbe93e2fe408378c21021724942a8752b45fd312145fd0d08da3e4c493a2216613c30a6a264408710fa5bc8b94f16c3390717e0a62fc4d28626ca582f91607321c5887920c41d330831363f89a8911065944085113219419c4504d1544f0a318427c1648f95a4285252526a8d8519aa14e4c4950a710a22c5589517e3aac612729c4f49396615a4a89387e28c14c5b14b17c2149b1172c65f8b99275bd0f)
(k 8 27 0x1564a82d86f26a23249946276bf8a29350ea2151b106122a3867085172458568832c422ccd96712a2c43396f28e1ec870a389358cbf08b27243a4e13e1d83f12a838ad1165bc588974ec4188389a2f2bd89ca624f4b38518438a341c9f863096254b394e3168883d83d91f4ecb30a726c49d4b17e09895a1365390a27c5f88b26a46413e5f8a747c5c8339272cc41c9a89b2c455c9387625a28a9e91921a47c938539aa12c26cbf11122c4ecb11343544288ca22222518270888b31629d8850968f87f1160ea5f8a2a9618a861454b429d1f1aa28c4a8b320e29642a36878a3859a5a41c9f89307d4445c8ab12e56c8d90d1072c4a791f24a2fd17)))))
(br 121
(br 135
(k 8 22 0x262bfa665388b21646c5652d07e52c21cb91430ea589390b14349a8588b628e42ca110d2e65185193e09651c8c97e2622fca19472d22d2ac85c90a5b41687d25a2c42a93944426a9891910b1acb30254a70aaac8912622e42049d88f296a283a99214e4c4a18fe12a40c2d8539362849705b27c3265396722e5bc3d9390b622ca590312e6a8214a2ab24c4ba8359aa5985152d2fc155111314d53d06b0722453b2222848194e1c4244ad0b60be23c8896608f4ec5509610e51c4c4a70875bc29d4f0aa10a5bc9f1668587b13924e4587d12e10212e4a90b2c442ca38970b65f8214a713125d1b1352e51f)
(br 80
(k 6 25 0x59c518de21c4293914f40c262859392229e84388f5b49988f83e20c1b89892e27a1788f87e2ae2f90d09145c24e9e8ce5385516252c3e93f)
(br 139
(k 6 15 0x418d61e47f10a10a8893e23c2b25992e25a43899ac60be2d8969622664f48592b47c4454f11f21623c4da7e14e8d88587f15b2c68f94b40c5656524a42c9691912a819451aa11e6489713212ea392b11146cbf)
(k 8 27 0x2561c95f04e4949592d2c65597e12e49d112b612c27d0b0f68f85f91e4ec4f48b10a43449ca30888ae8d86715910b584a18cca3210a4c4439c6286b78428be93940c558d526625c9d82059949c40c5cade8f8928b926a4442d0b95b447c5f5032725bc3a8e31aa4ec9105f90310a4949d8ab12e8f9332da2ccbda360de2fc43a1a04b214a68ab1034b4a794119246d4529c13642c3d92b0631ac438bf29c8d9531752368185397259c9c88b21a103262444a9a3e434b791b2f64cca3162a394b06b0959564c4a292521a46c444b128e27c40ca308f89a4b97e12e21c3f10323c445272be2724193b1c64cc42a7e2161326dd0306746c1b8a302e50b564868bf2724449d8a306e53c2f88529619c9f0bf2cc21c9b08da3e3682f8bf23626ca892e68415d3310638c5b))))
(br 113
(k 8 25 0x10e09eb194307e4e414523cb69592c45c92503991e8f8851222ac1324294715a5396315a4291f28208c5087d2da15a5c89128a2ac4b88f28e43a0e10e4f441c974645fd2b097444a584b90708b21c47cb914e4f83783a8ad07329c5ca0e14e9f91123e52c1fa3616246c6d8a12562cc478ad27a2548592329622c9308b12e464a291b2664fcb184286a89115a46c8c8ab1329393312e538b12965c42f8b61b629a8882990e16c2b47312e23e5c94b2e223c9c8b31262ac7f)
(br 129
(br 95
(k 7 23 0x4c42ac49d391391568b84da1e2e53d0de27a9591b13941c41c9cab625d3925646cc792322e21c8385326223c4acb113943c494b947c49447d392621aa87883a8a5057d13d0ea1662445889547c9311f16b256939460ea28c48c670de53810e91a7a6d895a220fa19c565252ea444a09453244f421e9e9aa0ca9593123625647d2509124a8b89591729e4fcc90d544429c354912550b)
(br 131
(k 7 24 0x11f14645caf847a1eac86497215928c48cb2a5a5ac8d92b51c5588f95a2842ac2443394d14246c8f59c2145511e3589929e12c4593f0f62ac8d87114249c9992b2c42a25644594923e60c8f14e5bc7516515a1623aaea08a5f44ec5692b4e44887525421c2e487a3eca8d50aca662469ca4a2ce1d44a82c53b236479791452842c4871921f42f89585f2ac564a725c2364e49f9492ca56c91a5a494939b62b251d41)
(k 8 26 0x1654e4648850ca25445c854e5270fe53c9f89523258c56a7a2b28891b21616f4f4a291b52415a4898547c47d3114723eba8c90ba92a958b907f10a46c40824527254a292305a5183a91b2826d94e0852b24c4a289511f2444648f8ea0f6558889925384c4a726c5890e11e23e49c8c83aab2ba9652da16d2b52d27215ac286da9223e5086b12728c28c8514b5145145bc93b2a1c4ac86b0ac91e515530ce5b4488a310a5853d08f14c25cb907b1622b25f43792e4c44290b23e1acb304b8b907b2c54f27629e5d48c8ea0ea858951462449b0954ac4ac2ce53d230a14ec9889d92a2b2c28598de42c63d752229e8445335f44c4a7a8e2664eca394f4642321d49cad621c5bd2b47c4ec25c852b25c94e8780f62644091f2cd0f2562acd50438a4a3e122122b1a7a51462cbea724fc27a8f8a34cc4f52b29ca58db0c92c525)))
(k 8 28 0x1fd0f10b25656c8696f28a5390f13214c3795b2a65149195f24a1448d97e50d2710b142ab9510ea09b2c418d1129a1d49394324a4b8236284ada5a9390f0e21443a87b15a28d470b14ec51cac91124a4349190b2140fe2cd3d236544568a32b650c869250ce29c8f0478a292e2151b2c61625f83f18743c2d8a7a4e83842c29d3f41c5f90e09ea225644ad231114c50f10b16c8694d08529c4b54712d5443a80aa76494a18a313f14e8393e1250bf46d070ea1ac4d90d15a2cc8893d24c21623c8d9660c623ca685712b2624c847a721ec43c7f11b1d46489b13e24c9708f51cab835a7e24e9195b28649533))))))
(br 103
(br 88
(k 6 17 0x7d16c6588b1b4494670ba16456883a6a4441963e86b23e0b2478f32863bc4d8971544d440c5d18422c3f02d88a4c8878aa8ba1b45687b1e440c8584ca1e26c799250f229c5686215643d05)
(br 86
(k 6 14 0x1074655320a5bc23d112164944f53b2c658447c42d3d27293826d5343c46443ca99351222ad3d5941445584a14b5445453122216c29d350621cc9390524a2151b)
(br 76
(k 6 24 0x24c3690b1561754128e22c12c7d10e42c2c8812aa4ec5946a9391e6164a70911741e5350fe0250f4455444652711f1c44a89890a49427e5394517e9e81293624e77911)
(br 72
(k 8 28 0x4f44fc8d94e50447ca1a5a5b4499aa0fa0a743c6108140c1946f26a564b393d20a24d3103791b42c3184f446d1f3550f0f24e449ac610347cadaca06146c6708fa5a438428a596317e29d1f236a3832c8da1e42d6f10f13128e8195b30e196b384b8ae414a1aa621e27623630a5a83847c812ac2549d9652b24f51909e8ac96347c9c9412926a89b2b650cbc836aa6102839192369384b49e9aa194a089310e5348391912d5948293926a1aa9387151421c9384aa327789a94721692805525d1f40c64cb79391bc8186a8c627c4c46732c4f5450f61c447c7d0ae2fca985543c42c8709c86246d270f321e8c818a0a06f24e8f9252324e41cd0f11f27c3d8790fc25a1e48d99621cb19272862fc7992551c40c9a9432164148d94924a83842cab21e1642e8d510246c5b05b3bc4145e51b07a25c538d524c39)
(k 7 26 0x3c8538a72765653127a4d4889020fe8c8b189ea061c4858f222ccb0614e427e538850ca0e43e9531162e8378a214e42c3893920622ca59332a625c6313d272938a29590820a8538f610a2160e2184970a3a865bc859031bc2045d32c4587b0cb1441bd3910349c2307b09b1843f01c9964fa1e2ce46c2362b88d94e17d1f04e26c46c971032fcf311f3bc47c9a9052724648592741c41c93)))))
(br 88
(k 8 25 0x1568f82e87940ca193d26228a8c88fa4e4d48887f13508f4e4369511265949993128a49426650a0e7788392e43451c6492b46c2b4479030f2858928889de5148193b3cc4fc47c3c898a0650c9c93f28a23e5b82285d36d2505d4d41e4ef29c1b420e818aa1ac1422a9de42c1b4a70ef16c51d431032b47985c49d8aa8f89a94532d0f09308a10f1545587f21a5947992b23e3e81f53516e0e6928f2126568889253bc311311b626a3bc2ad1f1f42293b05d3cc368cb06d40c1c49718414216ca2aaa1f45b84788f9de32d350cca0e19d4720e1643087905a1450f07e24c2b8ad0ef20459d6d2562dc4510f49c12823c1f8ba538a29321723688192e1e88781f4b73cc479652da42ca293b14e13243d0311f50c2dc9311b25c43ccb0ad41d05)
(br 133
(k 8 30 0x2062b80e4910772649396109943c8d83fa8e43440c6112b254bf28612a1fc9292b21a1cc4293b27e65824447d035e44d9612562043c87f10a26219c8290f4c43f8670ee5ec9992346c9393511f0810de8d9e61aa958c249421ec997b28e4cc4acb398b34a56cf32ba40d3d0d52c249c354a14fc1591e660d31326414d510a4f44a92325640cb0aa20e60735451b125574428252b41221e630a3e8682d86f24e48c9292b28623e969721aa2e440d0f0ce4fca190d2641dc5c88192a5f94e0ce5586a853a1e4ac47cad9e61f42188b0aa19c870b91024f49d96121a62cc38851962fc2154710e4f8354870fa584288990992e49d8ad11e1fcb789f26652c3388f8ee4989390d23621cdb0b18bf32c9289f2b20c2438ab2c22e447a0e0539724fc8d9332964344d9e656c46cbf0ce3249589314241cb7)
(br 109
(k 5 13 0x24e93a464793127e14277a8e41488925107434a714720a4445b8a12a625c2b8734f48789f)
(br 83
(br 119
(k 7 23 0x5c89386b414839221652650f0b91ec0c63590f20443d391055841ecad0ad8d64e45150f0f2284968732f6494b09273cc488f30c621c4c9726043687b13d25433887aa21728885cac22b4214812721e44156d10721e4654509990535440942958568850f251c1dc8126c1bc8f)
(k 8 19 0x5656311f14746c928b928a818b713b13b262564cb26a2150f14506343d3d09da0658c56447d0321ea384321c08751d0327a9188f91b2724ecb086710a3244ecb90fc32c3551f236828514632b2af840882a1e49447c11d470ca5c91b20e20e9d895264236818b92fca195951443d0724a32c9388191e1fca6881a0a5dc6a90d0cb1324acb192721a4ed1f07e46c5b95f4cc18c8d88da56236999792a240c4ac9390351cbd89b046049d1b1851f0f223cb29510c5a362064da1e28a49c6711f2dd6706b2e661c46d5f56c2d646d272b612a46c479451229987e07e40cbf07b12e1bc3f8bf2064e4b090d11f2dca289b1dcf3))
(k 8 34 0xb7035a0a9192521a52c4b93b2861fc8d88f10e958ad1261ec4885b2e64e41fc7326657c4ac6f0ee48cb389c8d540c184f307f204264ab0b95640791fc568f314224447044354244b9102102798ab0e41fca59031423244890f23c2b824cbf25c0b91fc392462144c8f32ca25c2b89127c13e4996e43410a3f92711e3245690f21a244b1a3641c9da3e1422b42449f21e6584ac23cf30b92d649c3d9de0ee5b83bd3124ea581fa1e20620687b168f8a1122584b694527632d3d))))))))))))
(br 92
(br 147
(br 123
(br 87
(k 6 16 0x992dd59494831de1364889e9aa4148b85889113a5d85b95a1632465d93e17622e9d91b0fa434a28ef26e648a984ca465f84dc7333c29c7194929a4948f90d19245c6792b4cc4cc958e32cc33cb5)
(br 143
(k 7 35 0x14f4644ca32244d494f2ea644d098733a604bcade7993f29256427a5cca18893cca797b2d6674ac93f6643f82ccd0a32a993729604baa65b94d4cc9690721a46c27a799aa3bc15ab29c61e62149d1430f32cc4e90d2369284f96a56c20a5d93d4ec2dcbf)
(br 95
(k 6 23 0x3b93e32447a1660ca6885a5645ca18a189a41c8c94520a0a25a89709f26c184692360621dc8d1252c42163252d33c28cb7)
(k 8 26 0x40825cb314e0d285a924ad7313e594524d52c28594b166b394316546411a8ba8a54c3cc27d4960442d052b62862152b1625d885a0e16699841cc914e355231de1e623ca785b2a629c4595b0a3166094a795b07213458a3248c8390b2d25b82dc7992f1162444e87d28616e59959464464a72462b45d8b138c63457d252f23551b024a4f56945c0c52308731a524b194d41c4950b2365d84f8cf0bb16c9d1053bc3e8e34ec5d42dd0b29a3553113b21648c9589b14629c3b94d1de2764f86aa622247196a09f19e5b4c694728a324af93714e9d8b32d24649891b2563545aa1a2be3061cd0b28e21cad92f29628a9188322e54c4ed430552c48c94f10b25657c8c9172a653ca29252962b4b70c93bc2c44acb738c2a65d89d90650ccf09596e29cb48b513a38c568b49021464c8b146c14f2142e88b2922449e90b4ac324bb16210a2a84f99e19e5a89d2cd2d))))
(br 121
(br 93
(k 8 25 0x6f13a414989670d24d4ab89b06913a67949059a06459230ee08f3545586f29c29c82853a063386795f25eb1855d330de6649189a8a30ba664a49652464153d2c622c9f09d14e22d0b13144421429244853a7a3389115a0ce4684f8672acd3855b160ba1ac5183915411a4f90e332324479161464e81ad7516a2143788712e23cc389d33c41553056a6a3548c8b543c58a3e11921ea1842a7a8b8a49792fe5b44d96124a444a294b16245c9884e8b1146b9a3612327c5a89d10313a678b315a0ba324a70874bc21d1708f52c43c4122221e5891b53c174e309a85d27c349430ce534a996328e114154208a30c20e4a382451f175051195940aa50c9ea3e5592f22e46c27cb509f444414851191565249a91132446c4e9832c4ef)
(k 8 28 0x9aa7a46ca788f23e01d91f2164e83791627e488672961a4870872cc47c972366788c93d0b342d2f08b51c1024b88214e9988889925e7188d94b17443c718d51322449885d13e4bc9b16e08b2149d91123e0852dd6513a4fc1388f93e30e858a4a5e0852cc3294726626c2d86d0fa264b288735429c2d93f25c0ba5b8a2a6a4f4979122ca818204b332452c8f28c42c51c9e94e82842c9d99e27c538829662dc8896209f4f517069021d4b33cb7a3251cb592b2364c461d350a34bc33d3d0cf4cc4648f08f26c5892321e45c829de2365b91226a859312323544c94504646d24a5186159447d330894149e89b11a2442686928655c8191725e23c598b113e29cab))
(br 119
(k 8 23 0x264af156274ab94910a1fc2b94d27645c8f91b13322e09f4d46b0ca0ce82841088956568bf13d23e4444151717427c5f96a23e5189994526a28c888ab25a56d2f02d49a9462c4329562fc9d85d46c50c852ec55a5625cbc89d25e4f417623c45ab64ed1b21e3242eca711a26c5149793e3544c8b1a8e48c428de08548c8708731c10a4f45bd1b13a4d4a289a96223e829762365685d98e51ccf0678ce41c26ab18b61ac31d3b0c747c4ec9725626e578569561565a8889762320ab605112c433d1b0ad48ce3)
(br 113
(k 8 24 0x23228a232818af2225248f943216a398d0c716528c2786399e1474f4af10e204850a1acaba8229192c414e33c639072464191f4d44c433d0b2b22cca191f494994d52f24625c4957f2b22ca5b98d13120c3f8850d220458c9d8722344d442d254f451cb10a728cad08123e42c46ccf20e2b49183591a4888d8a391b28cd50812d42bc5685696a558578594a31666cc4b8332164f4b70c625a24a5791f2c442d530b72b421c8b0a32442bc9d10b27e9d88d0672ac5aa5625e4d44d89794648ca289d0b1234a385889d102234978910ca1fc6316a214888469aa174444a7048a4637837a3631cbb)
(br 149
(k 0 0 0x0)
(br 91
(k 5 24 0x1531661f43f88b29e41c478390c22248f8670c620c588a713e51c5f8ab12e4cc918a3)
(br 145
(k 4 11 0x9929c8391b0c22cc5a9351161bc5d89f)
(br 87
(k 6 18 0x1069d93e5d84889f2cc45883aae13e4f56b08754c19c4f96246c27c9922e4dccf0c726c378649072ac518bf)
(br 95
(k 6 18 0x19e968692ec3b91f2861cc4b80e4bb12222c4ba061f453899019c32a0642c8b90f33c2c4710ee264595111364e86a96a19e2ecbf8671221cca18de10631c4793e20651947)
(k 8 26 0x40c4b49b13a2cc35882847c87274bb12f15420e85a364fc4585d85d27c3246f216b9a5e5ac649632cc9f86718e0d645843a0e10f28a4e9070da19c358a70fe5888fa8610f27483aa61762cc838b520c58c9906320e5685982cc5d2ec43d1f222998568c925e8d89693d28a2449291915a274a19331628b8514b11924f48b8b32ac23c4c85d95a1921925d93a15ac685690a18e2e84ea1e3546844488b13a2acb509d2ca88a06039a1615a8197645c3391b2b62c42ec8511941c9f94f26e29c31cb34140b198e3982796622d0b08520c635530b34cc4f8ab1765b4a794313327613c9b9192449b04388b11e2c4bb11946c3788fa7626422ca713e26c2ecb5296a38414929622d4b394f0bb6342c51726a2064086f13227c6487314e12511e4c5030de5344693509a16ca591b23e29c9d0bb2ac9b89b25ccf))))))))))
(br 167
(br 123
(br 93
(k 8 32 0x6117126242c28aab90d0c65744bd2d1453cc4b51b079b5e8f88595a5852529a5883d13b19423cb52ca21417b4bd792be524c6849a5a21a5e4af0a742c5454522e594d51251a638c7792b0b147ca488b10a26c0de8694e16c57ab605f9e64b4931a43cc25e5145c50d2c52512d53454d5d2a224aa48e318d4c43546921c21a2c4b8a7634c719432be5250713111f21c4c57d2d65250f12b25a594a691f15a4c4494c6957262594f32be54d190525252aa57cf323e2b44b8af1c629c6993b25a43d3d12d25647cb19430ae21c838b308743cb28b1943166274499454344ac451493cc514214b3464514b112b194859922d54d2d651c488652b660caf8bf1de54c8395917922e50d2d2c2136ae96329625aa48bc8d221a598929e65444b4a894b29245c20d2f464195651aa2ae5cc51d2d1aa595450ad136514598f31aa2c4be95513b494ac88328e988a592d4f424aa4859aae0ee589512ca85820c9b2bccf)
(br 105
(k 8 25 0x35085162225250fa23c2c53724c24d532be0871e64295124aa195129a63c5c4a8b1622cb99372a6674bc92616c9915723424d071812c25bc9b9552561bc4094727e544a6a1611713342c63a4a38ca996107e64cab8ef26e1f4a195d2a25353b0b510a4ccaf93b0aa2662c4ac9574950d0990fa5acaf86f21645c4652b0a2a4ab383511a5e459a92147494a995f256266544aca76988438b89732644b84ca76434ab88ca5654483879a1612e5884c8d2978a391743c1bca381f52b2ea2cd1926622ec188f32a0d4ac95f25e4ecaa85520e43c5a90d4b423259c494594ac878c6a625e424c8f13142c21485a7a38c22487a0e0acaca428892e61550d08318d1125452b13343d2d0968972148788b11e1f42148790b264b31052c4b7)
(k 8 28 0x95a32494968a72ae58cb72b626c9b90f2be45c9e8b1122274a182aa49a0a15a8f9312f22cca69510b34f44e92d28a718d51de2fc6781c95113251cb695715e4ec538828894ac4c4ef0af2c451c5991622e6a8ad0af1bc48898895a5e29a9689111615a414c7097a5a57ca1a8e1aa4c53b0b7494e30b72fc126718651364e8488af0e622c4983d0b22dc638650ce67848861162544c946c24a8392b1665144d91721a464879431aa3247789d98e33c870e325654ca390f22e2fc86881030a366796a11624c5a90f15a4149e8b71368582c51b19e2d43e8710ba2448291f24c4692b10221cb30419321c42a8b50ce1b42649132656c24d572fc274ad09b91f17e49a9213a1065f9360a29266049d23e458494b30f42b55d15d1aa2c4468990da1ccb794e16a26d3b0cf1a410246c8593b23e23c932ba1a44689b1aa324851c62dcf3)))
(br 95
(br 121
(k 8 27 0x10328e10c40c9d2ec324550819192ec779371223389193524a42c9b9470bb24d6f22214e45c5a87126a4dc91aae4ac1c54b043a0624cae94922255c5a93714e52ccf05da8a224329550e2414919252564dc3984e9264441bcb50b68d8338fa13d274679492ae5744494714e4188d8d522287824a1544948f40c9d23e5542e91114e414b102d4d528a444a719e5742a88309e23c368b111a1c43e85b29624c7b19c3885d0ca64c348410de1f44487729645c8d82b0da27a418911aa36e20ccf13542cae9494fc26c4e8732ea42c4789110b29c5a9470d257ca49a62dc06540ca991721a4ac2790b0de47c9d06723e929492221a69a9551aa51c1e9050da5744d87b2640860629a9252ec2ec2e9376041ccb505d18c5cc55c935ec3e8218f623eb784d51f13c348b992322e0e24e94316a15c8597b2de4dc5b8aa21e42ca193722ea5847cbb19c4189b06526a8884ea7e4ac9f)
(k 8 28 0x42d172364642ec970ba1bc3492d0ce13a649050f62dc9b90d2aa51c8190526a2750b0b6216b79570f619c40d2b2ba1849691b0e651c4b8bb34c4bc13a23c4ca0625d2521a5449193710b4aca3822a1e55451d0510f4d4b12220d540c4e86725651c8784e9765a83b93e09340c9b0bb21e5784bc8ba06638445472b64dc8c93106797645d1b10e54445c9f1174f45b84991922245ca59434bc2eca88c625eb389e8b148c33c8788e2963e9de08750c01c49d2923b9170fe1a4368974945a976174918a71328187316e1ec5794725643d1f))
(br 130
(k 8 24 0x24ca599e2645688b0bc99e4184992e2244da062069989f2562dc595452e29191f29a4d498827627a3e9e83d90726260441937266c689ea5e23e4489192210a95895895a5e1ed030891228d8988931224944088d0e4e309f122604ef0832462066491711e41c388c21668790b1e60b3a0e2ae878671e61f4b712f24a1f49893f38c9d8459de24442c5388d21e38c478b71122320b28b91b13142c5147d0835e44f48c94b08650ca291b24a4fc3b9e62168781887d224852642169e9312563cc71a062aa2367196511e6384c84c90a31c9b0b48b743c6387f1365944b89122e598919791064fc4488c9de1ec46d0721e45c2a95e69810319caf13e42c9e87a1dc8f8551e61244789b14e33c4b8b3103234b1)
(br 88
(k 8 31 0x778266a9891a5e8189f11b38c48cef0af24c33d5713153496a8a30243d112ca11a33c3bc9d4d44ed0d09a9c68f88f84d5232b2544bb23643c7790314b465070552ae27a578cf21a4ecad9612b25949591f04a0d4a692d20e4651704453522e6788893a43c4990314e38d0b03e95e4d45688d11615e2a96e0cf40c9585d94520622e2748f15a2a89316e594868a729a444f313342ca291910b46c3cd37106176838799664fc1dc47873166818478b31fccf0ba20416cab8da2244d92d1c6264498274cf09d41c5693e1c6578324a3a3e4348c91b25c0af2ed1f13c264a725610333c2f93b0fe2244c8858611025988709d25c2cd2d13613c9589314e2bc9fa2e1c65b85788392e29c4489327e2b2869312864dcaa88d1c64ac264b707118445cf334d25)
(br 67
(br 179
(k 7 20 0x21623e52ca193f4645990b25e47ccf099355030f326c17679a1e1e691867a1a1668b8b71de136132858c716a2bc4b8610f652c5d89d34c106494bb2164fc4b90f22e47c9198b16e3bd0710b4ac47c47d3b25648c858859a63544bcbb1e6514e3)
(k 8 24 0x23e554929572ba53440d4309d4c49b88188f9c68393521a2aa8885da1620647c79a7e45c3cc6a90743c38cb71de14e698918d30f345c31c718f308522267a0619e3cc4f8b74642dc5d8cf1c6a285b891a8a87822a6203b0b73cc718c921485aaa21e176719aa19e31c0fcaf0f343c33d0b12e45c42cd32cc45c879de2229aa7a07f1874651f13620c968970a88354648f8c928e81840cbb41c2350f0e30b53ccb316e0bb47c8798e216699111593bd7525620e42c8c903055d1f40c2d53b2be5dc2750726e4d42cd0b1362eccf0c948c868445033cc95863a1e18e8b8ef0f3216698718d32dd4b06715e2cc679761bc5a9532f68f84c8428a5a4a678830e341c5a9451aa4ed0311111f3252310756c09288a562064d8b723213a40cf315b4348b820667a4a444ad93728e48c9589922e26c3f8e30e329d0b11f19e4b8639de14e232779071c642c4b8bb34d2f))
(k 8 25 0x40c77877a6638c9e869a2e206a89351031328f8494e327c38cb512d2362cc959112064348c89912e45cd510342c2366a985106264aa94526a42c4792521a2ae46d172062cca588b93e7988192226477a362ec638a199220c38c6f16e27c959230893322d51126a0d529a33c419692e240c428af2ec9da0e0b34b51709110a19e98a162168689889111e4cc8d9231de40c8b9e61315547991734c41d190bb4940c733d0326649440c910c747c049a0645c2494b0de234a889b2cccf2ec4f8551922dc34c5d8c72964cc8c8cf3bc14e3cc5daaa8783389694b13e888bb38c43c579030e333cd51114d40aa3b88528e40c6989b24652c9b89322e4fc5b88793238d0b4f45d))))))
(br 157
(br 113
(br 143
(k 8 25 0x77887156838611624c43dc974945a89295e534b890b13a1aa494678ad46c6049895529aa588287b4f43549e88544427a52c398b52e24f89d08546c8886160c2e21eec1963494378af2362ca7994729ab485d43da661674cd6330631cb489d2369a828c5590b19e51d6918e184a69311e69f8858c383d4c55105504693e24d3d1491844ccf727e4bc2bc8916a274b89510af132414a387b20e2351b13d2cc46c9f93d33c27d0b2440aa2749f09f5d427cab19e2ea798af18e27ec189911a0ca4883290e146122578c7414588488a88aa9e88d8f3176428565752ca54ca194d2d24dc4394718ee2a3205728c9a92f20a3dd2b)
(k 8 24 0x859031624b4498910c716a2b44652f0c742c4d51127a2369b99e25e5589f88335426458a0a12531c9f09794733d3308720a918918ab2ec958494359492ce828928d516213e9192d1765653109f50c4944e95116a5644988525a568359234f49f8a1892aae959ee2367b9232a659d5f13624c5bc6f2fe21ca189f11b4645a93f0a320a2ecac9194bc9593522242cf309715a4ac5594713e26a5144291b2ec53869a0a1cc46c5d04c8b134d230a19a643812e1cc43a568c891a2246cae95e09f52cb510531c2628d9ee7785ac4b5232ec9f9492361dea89372664d43e825cb88fabf82151916a5448295d2b65849b9490dec6868c9f2c25248293314e4dc9a8cf2465754714308e46c6a8f707d41467937296164aeac62b24d4ad15b4bc8592541c40c4dc3188d46c8291118e3cc5d92b12e48cb3))
(br 103
(br 123
(k 7 23 0x3490b21a27c9892d19251c176a194712d59c2d96b12614550d170934bc9b0be1510934c51b3bc578498ee1252eca595f16a2bd631312aa494b28592ce1266389f2c64f47790d16a3253710d0b52be2c4ef15e43d530bb0bb24a5146492d28ea19b710f574a5906098a3609e92a6e4f43586517659cab8b510656cf30ef4cc968832ce61c4890b15a58cb49761bcb095d29652411e4e8931622645691b494af849a5e43c3e9372a64cd07)
(br 88
(k 7 20 0x598f312527cae9470b340c8888111208a4c859a6a1745686d0f310643c889170d660c9a92e1436bc7990b26c46cab14d5b4aa81147121a22c494f313e0c41c93511e1ec22c408a890311f4d49291a2f62749288f1c44949f1541e88f8928e22229a89227a1de5546d22455c1a90304a5544b8ab1023080b64f9250920c4818611544686d17429aa2ada5d8a7)
(br 67
(k 7 22 0x12f1072068c8568839769688796631cbf89b04ea5e8585995e24a9a887a6e12d5650d0ad89250c8ca222329f82ed07166a588392d2ae9288191e5bca59870de54c9e9312ec40d2f22226c40d3f12e4dc59ace0d222c4d49891927a8798712e2bc9789327e8f88c8d516a514978aca1a25eb388fa162ce8890310349443d4b27e798ef)
(k 8 25 0x12d23e45c779190b310b2ea4949b1ac26c8b1174cc2ecb527e46c52cad13224c46cab12523e7988782ed3d23e46c6b266a3843cbb1de3cc5994526a4944895d15647c458ae1765445587321a4944993f2364b8a708793116a35a064dc4e8544f317710f45cab8a692e5d93f1591453cc9d12d32425d2508913a5348f95525a23e8d84eab22b28b8410ba8685991913e4342ed1724a47c2e98e12650cab09d0869365d8d51592d42d86b15617641898a3685843cbb5ac2ea9e9512664b4988ab19224c59cb515942d0310327a2ea4ea229781ac5981750f1541225d93659429c4f4f48c8b526a434928ab26e5788189290d2e2514bb292464208ab0c954507))))
(br 105
(k 8 24 0x12f4348593f26a52cad9032224648d87ba6e10f4f43bc638b38a8a464dd0f4f49786929c850fa23c4f410a9ea2e7b8858a31ee43ca28b319414eaaa6209eb0a42a221de09e87a6a2065548c91b1e623c63a4a16d322554215494f4b288592528e4d44b91b2323cca18ef0fa23c7bad228ac0a0a1e645c1de9ea1e4d420d25125414959124c82327995523651c4e9de13a8783bc993dc29ca304c9de45c9729642c59a662365d82ecef2ac4cc599372b6544278aa8ef11223c265312669e85386f0f6b395907b28c418bb2bc206ca84b8f7262262468aa1ee8687786a28a129ad29a0dab290508b1ee0f4819170e63e83b8ba2cc28c8290321e0d44586129c4dcb787ba5e2ec828b323246c81a4a15543c3e91b26620ab395121a5787792b4d4b1)
(br 99
(k 8 32 0x24a514348b514e4143e93e1ccb291710a56c3788d0810ca2645a86b14e1a43086d0811cc3e829cbb234578770a71123789190a7b85d90528a5c4368b50c225c4295b11a2bc7b28e14326e41c4494681827a5189f264978af27e4343086b0de41c5d90620a1bd1b09b0a327cad09a8f68383b2de594a30be2ba4f8af06323c47d2309f1cc2da839830be5bc91a9625e4193f28e20e8784112526c4946b10345c3784294928a7b8494838c247c9a8390fa828828854f4c91830774dc1951f0f726c8710b13a29c8d89711f2ec27c890c226c9e91608294e4c96612d2160ec4b94b15e5a4359352624649e8830f64f8a1a8e4448b93f25e1328d937166ab82ec4bd1f1ee8393d11a1920a346c97a0e4c49d1431ac3dc8315e5544d885a0617440c9913713ea383587b2d45992627a50c1e8590de3dc9893720e51c5690f246414ef)
(br 129
(k 4 7 0x14e98a862d4a395b26614e91919)
(br 131
(k 7 31 0x14b28a114ab88310d24c438b509f5b4ad86515b4ac8f95d10a2ca224d50855342c51b3dc10e58ca2a1a2d43186510a46c3d90b25ea8892a4611eb0847a920b1515050b14642c5330b39235644348f2d24cca8919162574b091f2924948299219257ca39672c6574b095b29a524b290b165434ac92322e47c8ca865d8a8a6a2642ecab)
(br 139
(k 7 28 0x2bd435149f14348c5688516920a6489eb1e54ca69493dc8891912b1de968a98b4a866a87792324ab38539432b2868a1a1614325e9e9832924348591123225ea9a1e25654c48d5b5bc3dd4b12d4cc24a5bc778d521a7b92d26652d631632ac52c5acf747cbb1661de8d93f)
(br 159
(k 1 0 0xab)
(br 121
(k 8 34 0x13d214308c929c3e88d2221342a85b10f28a4944f93a4142b85190e21e4785a91652c2749296213a25d5706ad3d48cc893512e21cba93308927a58c4093d1664345a871354aa9650d521c448c3a6a27a428538caa885a9162b42149e93a0854648d47c0c51124a0a71252749f2ee2aa494c910e978354649532c68fa0a20a12e2753359c5d54b0324a894e22c468ad0de09447a3e4c44e88fa5e52cc285146c2cc3b95b26c0aa3d89f2c406494e23e4fa7a54d0f2ca2b44e8b529a58ca591b11b4342b653a8a2ea414650a711b48d6d10d49450d0b12324a4d88f92507e46c918772c4f712f26259c8c91b55c4cca290f10a174a19353565544653d1614c4b1882a5e2968d9de5d87789f0434f7171544d18b32ecb1899292236829a70ae21cc39190f727c1764baee5549987b47c3bc5b11e2a2514aba8648c4d9472b620ca593714e4992b)
(k 8 33 0x2140da58956056a0a8f882962514224aa94346c3985dd1f2664b43795714e2389f0c920a2c50f096a1e2e8725354444148515d23247d4715720a162878ae2ba1aa29cd527c2289b20a674b089789611a1bd3115531e48c5796b2a68f84f8ae879631262564c4b18452ca8689595727a52c96a9a2b44e82569ea0aa4827d2d2c460c6a86a895ad21dd0f10f12caf88f12b0b4a569ea5e524ab99d5144c4648ca2565648f84fb0248c434912d25852506f0d50ee49a361574941bcb7a562566488512b354a591b0ee85808eb798f42caf91b23e2bd670a30ee1aa9792315a286478b123e4943548b12321e4d9670aea3e2bc6356c52462d1f15a5948d8b13bcf72ec2ec09f4acad8932be59c77886a3e14e8d9230391943484bd0d224bb0bb524d096524a7b8ad0fa1ee4e87b0bb2acb508f9569b8b3))))))))))
(br 152
(br 123
(br 143
(k 7 23 0x6552f29a4b4d515e0aaaa6d096e8d89912f16e58c579a115a5c459aea5f443879ab20a32dc468b348cc685ba7a3ccbb1162cc4b9332ea5249f9372c62645b8690fe52c9f2322aa534ac8af94b17654caba7a4bc2965da461f44f4990f30852ed790bb1465f87192331a57a0a0af46c554a994d27e5f44c849414b10ab98d0c22cca9a0a43c8d98e274316af8af0c621c24d1b0b3134a996a0b141525)
(br 87
(k 6 22 0x918991572dc5a89ea0a564a688d89a54c48d4715a2aa21e9ea5627c43cbb10f21c51d8d0439aa27d0d0992cc4e846c9333c4f44148516a2ec67a322aa28cae8bb2c427525)
(br 150
(k 6 21 0x17950c878ef26e46c5f8cf13e4cc958e33545687d0d52645d49d0b54645d41aa9ea464348ca8a0d50ba9e8972b227c5691b0fa0b45a94d554928244a896a2b2aa92513ac68174810fa274b1)
(br 146
(k 6 18 0x9193a5f4aa95f26621c4f8b70933cc13aa492326e5850b16126ea38a5a9250c9b9672bed095713e58c9f8ad11a26434a0a1492ae4eab26d45258d)
(k 8 33 0x4fc868c785d933306524354f32fe4acc090b15a498d0ae216aa98498d55551b1ad2dcaf84cd0b51c1268d8b71aa234a697928a67486995132574d690a2fa6844dc9f16e878b9830949214999471454343cc5d8ad16a5dd7926e43caf84a28a42c5395d4bca39952fa57ca69ad2ea3086f10e10a8786d09a2b44f88d0ae92654c81132349b51492aac69590d51e6918a8a3208daea4984f96a4e8baa7a11917e4e9621231764bc9595b296b98b127e42c24d3304f53f136498650fa514588870d25e4d312e0c287a0a2b215a5d9051621052c4d331a4f49f8978bb08548c4fa1e21e9b933087a5e1268d9335d41cca68aaa462ec9991b4ac12669a1a058a3651c9321e4cc43d2327a464d69592742cc9988b13a1443486f21a51c878d31c648c9596a10e0fc2893711e3bca38bf20a54ca68cf16e4f44c90d35416e58cd0a3660c5455f2a6414ac94752557)))))
(br 119
(k 8 30 0x4b9e62b249882a8e8f86aa5a1e69b9c62345387f1362fc678414a32ac4ccba9a631c4e8bda8a2aa4cc2e95119e4ac5789d25a514bb07985193d0f619cac9572ba2bce309a1ccbc95147c4acd325a274679221769a86a92b2d452c29cbb18e69c9f88728a574a889d0d52d44da5e50c5c42bcbc8c716252c95a0a575231332f26c4bd97d2ea2649f92b5241e629a23e7993538ca31364cca98ab1a7244698b10b712e578c70d52d452ccf1510d24b45792b2fc2047984d99e1745897609138d2346c28c5782a92e50ca598128a09796a2bc829c648c5da3223e9a86a8ca0358aa8f89317e194a2935234a489d27c1cc5d86f10231c15e4c9a620a7987992323447d5712d15e23e7989718e5b8519aa2468d87f43c0495d4518bf00a684de85d4d4e293d2e20f49199912b1026a84e96a10ac695509f2f62bc2e99913a2649183d2c511)
(br 121
(br 105
(k 6 22 0x2153d28e4ca1e24492881a0a28ca494b2164fc498494b1a161ccbf09923c4942650f26a2149d10b4ac2445190b09113226e4e97e4352f1561032c44453d25c445330872221dc4088514e2acbb)
(br 93
(k 8 28 0x15f27d4d2b6524a992328e2fc53867a0619e5686d10519429c8513349454d350409aa54c589355444e8af89f28e85881aba8f94529650c40c8c8cf0beaa255caa818a9a56ca395301b25c0eea8abe57440d2310e2751f1034942068f95d5252f14708d12e244770da2be85847d7525e2cc4b8b62b64384151f5242b48b11f27441491a0650c13e468ad1a423e5394524623c8510326d0f0bf097a3e5394b29223e5589319e5dc4ba360aa4d51110f17e23c4d925216266a38abab64450d)
(k 8 22 0x46c9b97e21c4f90b14651c4fcb720a146524ae8734949e851a46464559052dc4b98711e2445995d17e13a17e8594d25e2cc2dd7b0a32c471a3624a6785193e48c25d192ae8f806147cb72324348589b13a23ca39469985b8b311e2744d8970e64346791623e5c49794529615947d5b13a50c2748f89b14e5f89799e2b24d49eaba8786904dd232b24e851966414a992510513a8f93315614e43c999512c621c4288b0e633d0b28e818518bf27a55442846aea66511)))
(br 113
(br 143
(k 8 25 0x116274278731251222344595a4d43f863a5e2d40ce2642798e27442c7b2462444b97727c9984ba3613e5983595619e6a8678ba2c45744154b1aa132a38498e62c4a993306a93e9b85895a25e4147f1562babb84e90e1564b91b2061b44286128c42c269232a25ec8d89309f28c558612dc27c1b49710e1945690306f2144e88b1562449188c96a9589e91a54c552464b48d88b04a1a4438970924d49286516a1aaa886113a2c4368ad10a5d82b45186d0deb58aa88b2062d4928d510e4888293f10e1bcc6903146958958b612625c88a362ea4e84297611626a3e91b176544b10ad09713e28c5897125e24d2b2dc1f425d0526a1142792516a2dc918bb2acaf)
(k 7 21 0x25e0b74f44e98e4cc399810c24b45a8d309695a4bd0b097a4a819510cf24412f33c56aa25c433c6118e274c68971628d855456a5e5ac8598d2b254c5592d2c651c82a7e5146aa4622c4b8a313a5d45a8ab0fe58ca198d26633c9f85ba368c8858aaa224f85b857a4627d2b0ab12d27cbb))
(br 72
(k 7 25 0x40d031662d4a697526a8f88f2862fca59370a742c46881a4a21643c9d08122c4d84f48293319e8789726a47c24cb30969a647d0b24a4c8a391f10a5449b92321e0ba5a88d2ea4bd1921a10f2062fc2fd4b33ca99232ce4cc5da3610f2665993f13650ca395712e2bc4991920a2fc9f06528c33c5a95615647cd5)
(br 105
(k 7 25 0x1034ac9f881a2250c969250e627e8691915546c409370872169590b22228a5896b23628a51c8591b1bc1a95d2ea22c9a8858ca5387b10b23c308968baaa226a888d3a9214ea38c0ae20855250515e5b8438b10621545f88f0c24da1e2b62294925a5d4308550ca21437a1e25c8c9112a646c9b90d09342c9293a29244455482a165343194b12e24d3313514e1cc3086b0fe24c29c83236434c705d2ec558b5)
(k 8 29 0x21ca3887885a061268f87333c45881a5a10f42c8f8d618e4f89aa2228a8c84fa1a14e27c19eac8671060945393a5444d96a19e10228a4e90e1b4429190e656c3590d14e5d82cc539570852ec30a3e2ea8c93f24a8288783f93e51c9f821d0b29c4c8ba27a42d3304da5e40c1acbb1161bcb385692620d1b05da1e6a88588d14723e4945689f12d42c9d05d4448296221627cab0264478439064948895940c3b87312f29c2ecb120a27c9b99e17c8689b16613a9992e21e51ca308756cb39752ae57ca395916a274928b129a4d48287d26e54ccf14720a9984d9763544f8a30da2acaf0830a30c653a46063a064189f2361ec4d8ab02e91b2343087316a5d9230da2bca38a32fc08542cc72665b92b)))))))
(br 162
(br 129
(k 8 29 0xcf15e19e638d326e06209904b1b52f2ca52cad84994b274a3a2e5ac2644e8d32fc2d87b29614e5988b176798698aa26e55a4622e998a399e08b97623c9f9e659cab93710233cb1a4a21e51c4dd5b2ce50cb58bf136154358bb0c2494c74f44cd7d0452668387d0a315b0cf4f428d0f2863244f52510e2fd954b42669294719e12533c639512ca51d070d450c6785da0e544878ca1172469e9aa0bf48c5990f4ac2fc4bcbb28e3cd1b14738c4fc8784f4f345cb29472a216621e5d93728e52d3313728c4dce31371926391b0328cf2862fd6521e2c42045519532439a5a4ac3ccc58c92564cc3ea461c66aa3225645c2bd2318e25645d5b0854dc3e8979c64cc4bc43cb333d05)
(br 87
(br 113
(k 7 27 0x3e907122574244852b25ccad9852c2524ce88284fa464b41f55f2e2114a68cf4cc5453f11925656c2498112e4b4b11124dc0d682af21625444492d06d18cb889103e9192928293257c67a3613e5d88c93a20e2c84dd472c64aca486b4d448cb30a4a0a9784bcbc8b348d3d123166928266bc96f2a64bc5d8c09ee3bce4a0a244ac9712925a4a886d24a4b555)
(k 8 24 0x3dc589765f44188b29a4d48288b8b72141bc779461de43828c1bd2b2149309a9768382a9221174cc9f04da364c80d687a7a5348c84ba6a0b2929050bb0d45b88392623cd308509121e27c4387f3bc8b88f10523627cbb13241cd50224b73dc6481c44516e264a69621ee5f9354343bc6990f25e45c43d1b28e64c248910731ee46486aba21e34c8512b13a41820a77aba458438f7122324979172fc4b8fa2660da2ecef1321de489560d329c278c91de27c8398e11b1767b9350a24942a86f0fa1ec4f9332cc09913e599ee1762cc9a91724a54c2793612641d2f0f74f42ecab10e29ccf))
(br 150
(k 8 27 0xd29e9b726e41cc090a7b96313a5645d872448c9f3dc208b709e919264419632b21a45d90ab280553d26e4ccc91652fc119594bb3bc1de329560f745c3b96224613a2c45e451594979c610a296bc89f17638ca18ab05faf21ac9f95f3062ccaca463249e8b10942326a4428bf192b286a2ca868b299e25e4dc8b8a71322ac498bf18e58c919071de0d4208e346c2f22151b11e2cc3e9a926e4ac5448b9b10fa1844e9592962fd19162a68638e31a623687887a862867795911b52456d231a94ad35091a2e41c3b94909a2649b89316e3bc3dc3dcef29a41d1b1662ac28c5d9c627a8c9aa1625c525)
(br 73
(br 185
(k 8 20 0x10718e17e868839762cc4942cc5bd2b2464e905092a8e6985bd2354c214c7082a46494b705f86f16226c4ea4652c928b3232246478c217621a959371a6564b48b8a4a5252f0d3232999ee25e6788c882a467189e8ab18e26c698f31c62ecef04d97e2569b9351a60cf4dc9a9e64fc1ccef0d89713dc95a5e26e71833ca993a8c8c195b1225d4a58cf2662252546c8d9ee2ac9992b1225345989193d31c679071232ec5e4d304f946588bc9aa5dca88998b120a23c4886b19e2cc638bb27a195190b11595450d13d4943d)
(br 171
(k 7 17 0x9f8b141c8c867a6e2cc928b710538c9e8d32fcb188f12b2ec265250bb2cc23c8713733c2fcb71c608334d3f27a7b84390726e33cc705da0a5445650d4bc4ac7191b2aa4f4979de1553cc5593f23648c8692511931e17e9296f0bb414978ef27e4f4f70f356c50cc720e33d17)
(k 8 28 0x13d1ac3e95526e5e4ad9510f714e0539de6988a10529c651aa27ca88918852ec17e23cf72dd6507b93a1326988111227c538b72c41de4dc589232b6b29772563244193d62cc799d2ee26caa9172dca589f1172ec23cf74cc234ab12326e464c595b2aa51c959514fc3dc9ea5e2ca1ee8b8a711656c9986f26e4bcb30598bf0be93a699592667b9534942dc8b92546c46d3504e9ee56464953162544a389597648c558a713e56c9a8b74344cc1432445baca184c0a0a2745888ca6e2465f91b1234d434c55a1a4bc92a0e12f3249a95b13251c7798e1e6082a66b2a3226e8b8c708741c5590d33c03cd1916695883214a589f2a224627491594928cf2aa4d49783cd3546ce3)))
(br 66
(k 8 29 0x16e45c06f50d6521e1bd232f2554a196709e4653d27e52c9989594325c2ec7993f2468b9373dc22e4ccb393f4f52f0f3176778518fe1232ec891231325349f95925e2349993a0812d29e9510f327eb294b0f74dcaf88f0f30f74ad230990fea38828d216b4f52f0f60054f4a891a12325e7b93a2ec779a62464aca49171de8382dcf3246274348811762ccaca1a27a4dc7790f31c3cc52d4725626c4b83792316557cb70a33bc4ac7f0b72343bcd525e71841c8b8b31a62f271953414ad88d2a22751b08da922ec459811de31c8390d1c66784e93d19e41c8da4a1e64f44dccf18e1aa718959de0e65b8928958a4a7a4c93713a3bc838e313d13a8c8209596044791b09d25c3dc5f11927e3bc8392f544868bb34d57)
(k 8 26 0xb484ac8d0da9e96516946434c311c5604448829c622e9283e8bb184698e6798b74dc64d3f1222364b82f98e51c838ab1072ec26e8c8bb2aa718878d626a1e69b90e1c631c5b8ab1a625c5d8bf1944647b9de1e65657705d9ee2cc538c716e236678bf49448c2ed2558c48c83a2e4f43dc9e9171de26e8d8e324a9789e9374143cc4647b92519e2cd3317146c52d571174fc4cc598bf16ea9869a6e23622e79a5e0cf16e20448a2eb284cd1b4d41de9a9c618e3dc978e32f25c42ac5541c0ef1946b26e2cc9e8999c64d42351b2aa23c44a0a0bf146798b720e2ac698faa489189ba921769a91735477))))))
(br 180
(k 8 26 0x588f71260aa0aa9e93e21c4699e2fcb28b10da52c0e26789286d10645cc49622d49d27e059274850b110a6986993d28c27a6393613a2d4438b127a176419260aba5e2aea19374946a95121e414f742c2ed1902d4cf0d341c64a162dc5f897146594ab056a7a19e20c8509f274588d51655542c68fa6a23e41d3703493e296b1a160f71a4b538c4b49b89311e414b399d2da56ca993f1922b45893d2865548791726a77810a43c9f9354f49b95547c464348f72aa4352f15745c544b50da60430e5d4aa90d2a24d51f5944f52506d0cf4949d1252c4f313d04287d38c678ad13a8c95526a174928829ee1a6ad86d16645c8690f2bc2ec43cd511f07b25c838a72964643299e2fc698929562ca204b10e30ba21641cd32324684f4a3a3e38c4d90708a4dc2a86523228ca592531c26e968fa1e620ca393f25e4dc4089b92527e205192d503)
(br 72
(br 103
(k 8 25 0x9a9531568593f2064bc2ec14e42a0610a858bf26a5743996f0bb2166a8ab02aa064ba7a0a4a3e879033cc40c99a9616a3cd3702b53542c3f88327a26c598af12640c9d0b515e22ca688d1027184b442a5e21c7195326e50c5590b41c1031268f8e31561fca38f32b69e93729641d0509722e778969072862d4998af3dc4489f0e650c5693328e21c329051265d8f32ca1e64295d07311e214ae8870d659482955116818ab11720a578970bb11e25c4285d1032bcc909793a0e4e302a93a5a84cc7995d15640ca39371c69e9029282a8414f71c6175330b511a81855d3d49487871a5a4bc2bc5a90317e5949d05d24a32832a1c96a4fc5790f26641c9e90354519)
(br 121
(k 8 21 0x8c8929332a25d8b31512ac9f9262ec8590f0c29052ecc925e45c9290314e3bc24ce31562b53d21a17e5a8558a59492b62ac5d85520a2662ad8d4645948fa4a43c51d0327e4f41261f50521e2cca30ee1c899899a4a1dc2ec6521e1928193f27a4e89188595121e8f94b13740c7788f9c64cc5a94d35417613d42d570bb43d1f13648c21c8b26627a82887aba4fc43d4b10f1cc47d250bb3bd3504d88b90329c3e8ef13a4cc4b9265244787705a43cd3)
(k 8 27 0x25e494aa9652a642c9188c96a71a3e2d42e9251de16a858ad0da464354998b52324986526a5d85a8d521c3bc174e31073543e8b50da4d48914343428652c8390d2924649a9332ed0f11f15e8b89e8672aa21c538ad20e15a9290b26a4348b86d0ca5586a85d26a20c3787f14e24c27d4d13625c57855cf7414438ab2fc4f41ee1c93d38c9a8652cc3bc5790734c27a919252663bc558bc8d538c19cd32340ab4649f27a42c8791705d16a5243b8af1264f48586d11a2b4bb05d9ee5f93521a26842c8697641c5790521415e15e6a8b511e48c5990b0b5464ab22e2fc87a0610b20a41d230fa5548b8350aa52c9b93f2863bca4897266534559190ca4d48692520664810748c438723bc399ee1de998269c62bc6483dc8d1464b4651a640c9d)))
(br 168
(br 50
(k 6 23 0x4dcf342caf89725e8f92326621e42d07137614698839de56d352da50c368999e60149b8b5594678c71c634ca685d1661f4468410aa615191aa25ab886a92d0fa1e84bc3cd6546485063a320f42c93f17e4bd03)
(k 8 32 0x7b92f0e62c4998b715a1c45d9e60bb3cc8513a2ac5792d21e1ee69a3231c8384392d40c11f1768c96a77847d7d2da31c5511f051d19266b29956348389d0aa4bc26eca87a25e4dc998b5534b995b14d5b447d430b22b4e31572ca232594b511964413a5a8aa232839030f3355230ef16abc8214438ab2e666cb192359c569432de164b895f2fe43c4cd7d25e5e41e96d32a56d9d0af23e9f86a92320e5944193328e6750b0214538e32ec9f8b717e3dc7788930a216969932ba2bcd52e64cc214204cf09a38c698c740c2342508cae64b4858ef20634d230af206624b98ef21615e918ba27440c858b221e5686d4f414b3cc85a6e31ab297127e8682e8551a640c1a88915a234b289d28e42d750ce99e25a4f43cd0f2be1fc579072668f8ef18e2169184bd0b38c4b94b2b616e33d0d09d34d35))
(br 24
(br 192
(k 8 31 0x5d8930b14b4b09912f2614c684d0518b313e1ad2d1a62c5651636545fd5714738c5fc67444a5aaf8c91aa2664dccf892a8e24a6989315eaa85f95626ea985a8d519e55d0d05fa3e2967b867a1a34d431333cc3cc42d2d53411a1148910b5546a8f309aa4858892a9623e678a5a1a4cc698f34d441c5a9de23e07a92aba2aa33c798c92461125a8d526e1743ea061620fa57c14ccf4d46a896b1a25a42896a2e8782c4879572662bcb09852469b94323e8884dd2541422e3cc2ec9d20604a3e8bf20a0456511a18d16a16c45903246154558c9286194368822744d07a34d19)
(br 154
(k 0 0 0x0)
(br 88
(k 5 19 0x14636976928d321e5749f892a5a25a8685391f2348c85d0fa1344995715e0f48894d)
(br 216
(k 8 25 0x1aa33d1f24617619e449e61aa3886d0d52ac31c5795a27d3d08534c4f4ef1651942fc9d11a23e5a8798fa0f313a1f4ad94b47c418c92baa68518d508b99e1bc5589f4f43e94d16519462cb533a5252d13f0cf13a31d3d2fa5b447d3710553464a8616a2ec799331de45ca596d29a10a9b97d1926a4ce9792865252f0d512d52447d4d5d4246b2a0e04a1e65a8d54342143ccd50fa2d4b68d30ca1b46a45697d08a3244693a8c833c5b8c916a45c3cd4b0942bc5184142290a3dc2892608a2bcc92242249f0854b44cd2f07987b9766791713e2242286d4f42929e91a00e4cf42c8ca960bb33d3310a0bb31cc91a62ca47cf305f99e0d649a061e62244527525)
(k 8 32 0x7b8a750c638af13e2b47b9cd47c839a913367491825a83a4aa38ef16513a4bcae9572c66a53732a2acaf858d2545cb68a99475843e93f31a23ec8892a1a15a268448655348791110b0818aa4b55512655c7b9111a65945786786791a20622e3dcf324c28cc91032b628c5693f1a63dc9190b31c8509f15a51c5792322e4b436a4a1aa5742685134a40c8b9950ba3245548d43c10a6493a9e8428c92c258c2885d15a1a40852ec3fa3e45c9f93717e48c778ab9ee3cc2b4c902ed1f2349f08d2ac47ca302ecad214ad8b311628c2a89f1561e8d34f428c69a1e1f505)))))
(k 8 30 0x17638c9b97921e3bc868d31ee4689315e24aa48225554b42285890d1ee1b44092d1444d4409aa5942349d31a09f21a468451aa554968811640f7224d508a45cb28af31a2744d29a0f42ca4493524a2740a8350521142c96a08191251c8591725a534048157141e819c5126a42c3d81511248c9d052114168d51023282ca64a0e4dc879491a638c7994310e114928639024290508129a2c51105d9028c824c8521e0b46485129a5242ec469492862c43689a0f49685526a19441))))))))))
(br 87
(br 147
(br 113
(br 103
(k 8 31 0x3391b10a354ba86f29223e8893351c599452822ea9a97310653cb09671474c44c49aab62369b88fa7a12240d2525e15a20cb293d26654cb71034e412a1d4928ad92d4d4c5a7222c5b9a131e46c9b97941c1735650731a25c2c51b0ce36c459332a68681254ec978954e559183444819a10ad63c4e5353161fc1d45189922c5b85689546c56422d072441bc2d8ce306594bc92510756ca794931651c5b9352624448311b26e2549290d36c9eac625e51c9b11110626a8389a89aa0e3a8acab60d2a4848a6e2b292826507434ba84b4819114e52f27a684c78db16e464ab)
(br 91
(k 8 24 0xa9a1aa3959514a49852ea4f48c88da4a47c4f4950954449b89593730e5cc4d88358c1753904392a5d88d895132568ac92329e1f4419192664fca994128a838369252ac44428e2651b2c42ecd927248c2ed0711b2b42543389b2ae46c9291f12e5cc9b9122ca5593d4d4142439393542aca38ad31e58cb515b09527a464589762245592b11b2565a82851b2ea3dcac93d0514656313512b4348712526446c268392b414295a6e21a2545a8f74e4434d557c106114479623544284b89928a4bc114b12b24cc285631341143912a302448989195e42c442a222229c841a0e10a1749a8d52ec2653d0b08fa284449413654d)
(br 99
(k 3 2 0x214872b44bc75)
(br 88
(k 8 31 0xa285523246c9a90709aa8e25c4488b10628eaf897a760a6b285515f5148f8de28a4e58308b12a5341f85312e224478672ecab92b15f1b92b619d112060ea8c8baa5e272a293708688a918358239768380ea1e55931a4783e8e229c958a320c51c5189922c870af91921cab91b08741c8fa4a31e48c1bc4bd1b146a39572565a83384358727ee28752cab99332ae0fc96a72574bc94d1575a4928919de57c9b93d2624642783aa2216741d0313916741c6f0a32aeb1888892886a6aaf97720641c51a3e2069595611b147464ab92e2b2458350771162a8869372240da33a8a2725a81acbb25443426446c6716a3c8954ac4ac46c6f11626c9b8ab2ae0ce919032223e8a39191121f52f095a3625a9c91928cdb)
(k 8 33 0x1764649586f21a0db3268689511e7b8354bb4bc9a8598ab47c3dc2566d9aa8d897a0e12a23e8c95b1b60fc2e92510a09d21d0726e26c338a325e1e43e8439ee1bc47c838db0ce1745192f2221f43ca061220ea559730ba1bc3e8791361a50d56421c4a93d2be1b65e55b2c2232ae92d27e53c2751126e0ea8686f26212a5088c90d1aaa28285392ba3647793727a4c5350fa10e4284e84512a5e44588f1424ed9b2361e44ca4612a2464391f51c139564af9532ae63c1f8490a6434b095b1de5249591124a4d44e95648c3791b10a2847b91215f1564fd1b232174318250721342884b0de1643398726e504db0a48eac68792ca4b49a9392066a88f20e1569191f12a28cb513d20e1ac2747125658c278a320c2642ea6d8f70a25044a93d24a47c838b51d4ad)))))
(br 109
(br 123
(k 7 20 0x9897f2669c8c91665189b0b31ac4b94729e86814e95a1a1f9412d63a88512a2c4a98648a995a3983f3260deb1851a1a2eca382bafe8c839a9210d4dc9694d2d2504a493d0d63bc999534ec41454c9d947272224a08a728cc9a462fe28c21a648bb0fc9e9aa0a61d42c4a307548c1d8b3059a564c84ac991ac1766a8ee2622623a95a0fe6794746c29e4b50d4bc54c8d85b0860ccaf94f14648cb7)
(k 8 26 0x9d192918b513e2dc1334dc98a06324b189f2ae58839a3205fa7a5250310e4645b89913e6a92b145099ab2779492ba4ecaf9572a62aea7891b1619d3d0a628cb592f2a655ca48b52be2dd5b23225e26277854d834acbb09e93a4d8998bf13d27658a6e87881899a568280aa4e9354cc9892d0de2b64ac4c93b2462453d20a3244394f2325983bc585311aa54c4da1e5fc4b94f282534af9052324ad471194944cc274b316221cbc88926e2fd0d09c8bb48c299572762dc5193713e3245093325656cab103176105262818994cc8c947166434a708684e49d132244b325a2549a8a2a7a1372cc9a94912a15c8c95a25c56d3115b1aca3a1e0e626c5f20a09b4dcb7a224945594f33c16628c4b9532462256f14f434c185324a5fc3b8bf0bf2c448cbb16e1ac958ab2ce3bd1b))
(br 119
(k 7 20 0x4d86c8bb18cd956d3b27a27a2452320e41436450a561b22c4a30fa5585894e2ce1624f4bb3242368b9ee08b9192c4ab1761923993e27a6a826d232d413918cb11224f427c3391b11e5d9372b2354d38b517728d1f08f13a48cb588b09f23e9d92b26e3545a8994cc27c6480d65d94d1922649d4cc1d92b20a47c2588b0b523d470bf882a465590e13646c8890720a47cc7)
(br 153
(k 6 22 0x1031fc4896656c558b70ab09520a1aa8f9768388f9163dccf16b26a414508b35042b45985b13c47d570bb4343dc2da6e1dc2066794e51c3588f09d17628c4c90d04e13c6494722223c538d51622dc5590326c9192b)
(br 135
(k 6 23 0x5d94e2cc73091354b189d98e51ccf1112641cc9f1b21aa2ed1f26248ca786793623e4e4829111324bca49471224d46c94f16648d531032fc4790d2ae4dc5b92b)
(br 99
(k 5 18 0xa34ecb325e48c4f48311e23e4389d90756c33d5309d45c5385b06f46c4ed470a322c354649362dc6c89f)
(br 108
(k 5 14 0x1231624185699e19e41c9125e5fd1b13e4ec4791122e21c558bb)
(br 158
(k 5 19 0x1a7564d50b345c5694723256c4d99e48c4784c97e4d411e5d9173249b89f1622dc2dd2b)
(br 123
(k 8 31 0x41cbb22e4149895f24a524a694f28e47c8688b2a614257c2b90523247cb189190d1cc358691161fc3c87d16a2b44a96e23c9b8cf060d1712a4d4c2a8e1f4ae9672fe1d4c7936418732d622eb999b16b22c838a715314caf84c54548c5251f26e24a28e9197e0732465b8ae08b2be5b90d11229c4285711e2b44889d1aa51853c9b2be1cc28cc926e67a362361d4959320678ea2c69a92b1068d92317e5989195313228c6486796623c20cb724a41d2f0b70bb48c8b8d511657c4c8b526e4bc678b321c48ca286f12e22c4192529a524af90d28e47c9b92f1232dc9f09d236354278770ae2848286310e29c8b883a5627c515230fa23c8f89926e54d3b)
(k 7 22 0x17520a4bcac93531e5144f9392ca59c4587d2b26a96125a46ca29412de4ec2cd1925e1675bc3797906f1acb1896a3e8381bd1f4c42b68d95a17688a0609696959c9291940c979832f24c4889051664184b41c4d547c4e88351c16641d1f30e56ccd88313e25c5385b53c1cc4c95314686859a2e1469b89b))))))))))
(br 167
(br 129
(br 103
(k 8 31 0x9282eeb79972765395115125c598c72b68d9331621965d8c928e4e461ca8a5e24a4bc4387d41c46d5f060ce334e62cb79411b6889b133258cb495127222c5d8cb27e4ccb68912a65153d11b12a4149288726620c36c9128a51cb385993a31c838438db2a625cbb0bb3544144a8fa8c8aa85d0fa41cc195b2ea46c92831c83196495590cb2c42cd050834bc2ccbb13d25d170254970e41ecb316b12e488c39260ee8388d9161227183db0638c9134e4fc999831330cc4496b38662cbe91924a2d4988ad11641ca99af22e41412c3d92e12a398baa362c4cb0b112e648a38931165383d95f31d1f)
(br 109
(k 7 30 0x8780ea9ea1e4649b8c92c621e1eca69634444b49b89223238887a72588a294e25e4c8871aa11943c5a89125a21c6a8892aa48cbf15124ca9aa69191e21ebe9492325944283da22324378930c65349d843c8f1d4b79612fe17c23248c378c943c889aa0f65397610f2322649d98f11248caa8ad10e1fc8f1cc2fd6b05897e1fc2f8a74fc2be37ac1a1e1fcb88ad10a2449f88929a25ca98d510e659050b146c17697a4a26e4449987f136494e3)
(k 8 37 0x45d071170e68b9071764a87520a5ac8897d145584bf9712a6574b183aa726591b24a2f2514ca95d33a62c43d3d29a1f43997124a58c6993956c41d512620ce26e9c98b1062ec9286f0965c4b195126243c1ec9d1164392b04f5172de1fc5387332c929392561f4bf0cb4fc26cbf91b4ecb116604e8750d25aca387f1129e8f634c4390724a46cc7023c7b1329e89e9222d45091b2564149d8950bb21cd50d314746cac93b20e494888b322e21c6a8bb4bc0fe51c3d9961cc48c6f1164ac9789d2368f8414b393920e4ac8da8e4945989d25e18e8f99213226c5f93f22e20c4491b24a2cc8388b0fa4ac4a8b523e3240ba4192b272494b11762b4489262364ac2ec378b312620ca28b52d651c6990513628e8d85890529c4c5734bc4b84ca0e2be4f4cb0d52724acbd95b11632cac93d2a69b93f07520a56c8394531c4dc4152f0d25144b93f2b241d2538c43d33)))
(br 113
(br 141
(k 8 22 0x51ca28a3a1a25c4892b2645d849923504132caa6225e24c3512f4b42ed1112a1261cc979570829255745fd2313c1cd8125a4ac51c3aade25e5d8972c428426c7d095224478731061744bc790bb3dc5446c95a2224c89791f4144b49890d24a504a39110479762c64292b4bc4b1312829189587925a58c2792520a48c5b1050596ac88a6e5b85c464d2b2662554d12d57c9285da761265694712d24a4b8434f75fc8284ecbb444918569311311d459a6e26248ca393728a5044990525a48877a7e1514c4b497f292514a093328e4b43f92b4bcdb10512f2b44d9790792244589913a2beba95a1f43887f16e644a394525e4148692536c414670751161f43996223ec985d0b167c47c9509b9b649425505214cf)
(br 131
(k 7 22 0x5e451c9d93329a514b11aa264494b710d0c7564cf2b46796f2ba544a293927e51cb59630f24cc25ace06a2fe4cd352542fe929ee27648dab0c1a4aa98a295124a5c4a394d2924fc9994112e58ca98cf122828a98a0a7659d690cf24a2729d85da465ad2f1690c62ec4ec9f9636544b865aa62641cc9319e12233c8b0cf55d1f)
(br 155
(k 6 21 0x28a4fcab95910e2d44a8b11b65fca127e564a894126a2a250449a7a164a996b2625b8aaa5656d231ee2cc67891a5e24496939)
(k 8 30 0x2e210e2dcbb25e35e9da3e5a4b694114e23eab89329227624634c5b8a7126979694344ed4713b31c4c89191623e54cf7045a3e9f83391126c24a54cb68ad1224c4a094929a5a4a89394bc9e93b36cb58494c09352de544a29392668693d27e5a55b086a8e54cd397f2ae2223552f18e4944c96b13656c498db27eb1854d392c2272b48a986712f55d11049aa64184bd1160cb59411694ec698b1abe2faa38b49415449189196529a5a433a8a16e9293f4ac4ac9a96527a564639472d230eae9de2222761c9532ae678928488b488f13caba3e3bc4cc699362469f88f93324a9589588faa64b8959332a2514458912a64ecf715d1a63dcb49630854952f1232ae514a088327e3dc7788b1224acd50f736c55c4899e8284bc5d92f21d8316625cbda1a3068f84393e1cc45891aae26c658abb4e34c9e8ad98e57cb58ab9b610e31cab9833bcb1886a6625e9d855c872be5ecb19392662894d27e33d2d))))
(br 109
(br 123
(br 135
(k 7 20 0x1ccaf8e646c7b19651c8296b2762b63189dada2624b42d4ac8ea2c57315310c0b71cd534ac4cc9693626a2a696b0616e2a696a7213b25646c988e65d9570a2abe4e4659732ca174465712ae60c1552b26e2aa9889b8c62569a895a0a26a4c9662624aca493d3264d563)
(br 134
(k 7 18 0x26246cc913c9292d0b224424c8508526c2144da560773249599525c4ac4992d4e446c324771cc1265aad22dc46c26d3333c23c9792b2ec1d4649330864e48c92b122a98498438ea4e4968b99325649283a94212b1d4c90852d4b3)
(k 8 26 0x4ac4942c4599334dc47875464c99611aa27412a5cc48a9a4a8b1554974c4b4898a9217925d2d11913c4b56b12b51454c398b114e13ca2abe0ea429372a2232a384b97931a828890ad1264ad2512b10a3544a86f28e1225a8cb16e1cc449255051b13d2b212546c50a8e262aa94d20a354a29355741669b8428754ccae9630e605554c8d95a28a50889145274ad94103bc7d4652b0912de9e8d526a64823c4c4b304eae6779512561bd1b30a35444925306594a395927a4d4ad9762a62a26144c8b52cc588b9a8a58c4489893a2ea998baa7a56c46d2b1364d46a84324a9789985d84b19e504b692d122b99610bb3549b98316d54ca387799261c9795b13610c9a93d2569d939)))
(br 119
(k 6 19 0x9693a4dca693b2c65acab8399a621c465471aa48c928a7091a6655408d3113b0ec3f9531534ac449412f28d85b97f2329e84f49d2c68888c8648bb46c4393d24c24d05)
(br 130
(k 5 16 0x58c7714e564a09534dc959251425949d9352624f4918bf)
(k 8 26 0x1932322ba24464849a3210a2f85388e21ab19530429660ec7733cb3886a8e0b790a1265149733c448d50972741b58133e48c6984f4dc2cc8f07511e588535471265f8998b114223c3f88909e2cccb12f4accf2661c4448c928a3543d88521a2cc4e8a113258cb387f12623c958771cc2a65cccf4fc33cb708f12d19e59c8c96629c6a8aba562dcc6886a8e5bcbb01cd2d4f45a89b84648f21a5fc9e9374cc2183d8ee0e65f851d5d48c25c9b12355c54d390b74ac51c2fc7734cb119321428a9c8b892e5985452b15d236868852925645653d10e4481a6a99454f4b390d0d8a7a12aa88479712fa988aba7659408d8708e59d230c617c11e4887308e2b44e9661664b811e9ea46604d59692724d431a8e28aa48478851aa2c45b8bf464b58af8b346c16eaf8118b712e27c2b8911dc4e8632762228d81da1a51d330a897e46c2f8b7266959768786785f8cf51d25))))
(br 123
(br 101
(k 8 28 0xa99624f49c88f2622146a9450aa564ae9352721b28b91954c9e899a1e266254352fe5a4b71531d45844f51724a46d3b09da662182b4aa86322e324b71334148393d1aa244879392b25ac3a94713d4ed730b731c9b84d89113154cbd87b07b1dc3193d1062668c96722e6789581cc4baa6355170ee33c199790508e65443a8912b251d3126a4f416d2511b41c45d0f11b4dc192398f616e638431bc354929190cf0cf18c4da364dc2194718eb1825635464a2ea991921c45cb3)
(br 156
(k 6 23 0x12d05ba1a45cc69552765452b1362c5170fa5ccac8ad11e56cc28d55a43bc4b28e1629282ed174bc9b91f20e1dc6389916b33c9e933)
(k 8 29 0x4c8568d514e4b48b8869064d89127a5648391921446c7323e136878509922767786f10e2c420c8796e19e1ec4389919254c498b725c324bf0b72665fca392f09954c4393b4ac354598b73064cc7793b27a278b182b4932b22d6a2ad24d497849b0e0755a55b12e43c6555f10e12f46c831694ec58d830c0a5616e6483dad22566a96f0754644353112b47c4ed2f16558cae84489d0552c4869792de0be8f8afa5e51c12a6a9191623a85bab60b74b477a2e4ed1b086a5a4bc9893523e47aa60b49314ed1b0912f2274b29192e22c4a295d2da5acc1aa658c2f249a5e08f4ed0728e43d73096a1a5c48d96b2b2534b496333657c83886a1e4bcb9afe2245689510a1c4930c616caf90f0f645c2382305e56c3796317e3bc24cb99630b74c49787629c24c9b15b21c4b04da5e0f620d3b20e494b98ee2a69e84984d8e659ca988333c21a554b294527a4d4c92ccbb)))
(br 119
(k 7 26 0x928c90bb43c1c5112662445a89da0e22e2485d92a0f63c887a6e2b42e88707148cae88511720e1ec4993210e3982c51715c458b7020cbb5d45f92527607d2624982ed532be5b827a4645c2ed112c51b02ed1922e4ac9d0b14dc8889b10e48c4585d27c828d5)
(k 8 30 0x12a35448d0526a48c751762dc6484a93e1aaac85dac22463554510611b33cc096f192a98678752462444f9b20e6112508631064641423992a48c4f9626582393a19643858a1a12a498998b14bc54ca290d1332753941c4793d2560ac9b22745d85ba3616686a1e24c1768388307332c4aca71234ec2dc658f621a5bd3f07324c43cb7a2e27c13d470a297627c9c9532624ec9593a1969e9620f62665da5e176414338831510e43a8b31222d43189d14e4ec05d2ecb74f48f34c0731ec4f9624d829c4e9a62b2b384f11647c4991b25e12534c438d519245d0513633cc70730b11ec46d5d2fc0b734c8b85d93a3643988f0732548f88fa0a3249d88b13e3550722233c1cc9790e4f45f89b1664ac97))))))
(br 157
(br 129
(k 8 25 0x11b34c1a63544888b51d37063a1e599390698debf829cc74c413a6393924c5fcad96a4941464bcb136c5585148794e4bc5992532434cbb20e43c9ea5a28e8c8a70b31aa31c58a2e61c4b9491075fc5589eb1644420eb295b21e51c6aa724c445c87ac22ceb78aa94154caf88ca7e12e41d2f2366789692515650428a54c878972a267a3241445d3d2224c4af86745981e4e4888bb1264c49293f32e18d5b11e26c91a6613133a5554711223c6a92511b2664bc21d2511e25d071422624649911b26257ca388712f504ad0db4dc494989372c655867a7a14723258ccf4444fc20e41a8e494b108da5e2b4b312f12a46c6d91128e5d823d252aa9c82aa928894bc589472322ed0538c26e878888d538d2b)
(br 119
(br 93
(k 8 36 0x5127a9590f22e22c2893323241c8d82d86212a369450c6594259620f61c4590b10f62748911151c1385889d0e445cf72922c25149a87b24c0ea444b11261cc24c9527c1543988f1ee1246904b13920e4cc9892b28e46c878832547b8932442c48889528422e9694923e4444508f22e46c5d0f70150ba58a4a08f255050ab23e13a47caa8e315622c9f1674f427ca12624156311b1ee22446d251220a6558a7142414db09d09d514498410d21d4488452a623c8d90a0f612e558558e618c4d88307b284b184890a20a8b8479260e21ec4996227c1544d4a29ee0aa4293a07b244168ba0a62ac18c55a2e36c2896d04a1cc4932446cad)
(br 100
(k 7 22 0xae8770f654c3eaba4ac8b92523e5887909231c2c4a2a362844f448c9e89e7b8ad8972ea4e812d1b27a4ac7308f29c1cc5d10613d13c8d9362ce1b64951b1ee41c8f9174cc26a7b88d93a0e29e91f25656827a47abaa384b4f71554f4b38830f647c8516f2ca22c878959ee20c5389b28e4cd39)
(k 8 26 0x2de8d8588aa9472c62553728a4ac12e9593a6988b09726c2748309924c48843c9d27c36c92a722362e91f13907128e58c14d2b266b59a707e3dc25c87050a56ab84f1192468389111136c8d9c61ee5689193320a47c969371164648d89721e45c4d9410f6244568d323c47c9f262494498db2469c94525a5449f95d07b4142788f0972722d4ab9250b545c498ea12b2c42588f3028c858a0e1628d858906244ab08c9c63983dc9e96328e9191f25a164444d323243c5691b16a638aa8971064aca395921e21c9c91120e47c8b87b20a2644a93d13d2acd504acb53545090f11927c8890722e41438c9913334c38d3d12a2244e87b23e51485)))
(br 113
(br 131
(k 8 28 0x2664d41ac86aaaac9471734d5391394b451c9a89320c11cbb1830914bc9a98112a558c38695a42c55b2c2272a48a6a0a5b4a2855aae29ca08ae82c50d28a9c844a3e3163886792220a3dc8509316c978bb0a32725585591e928378868b10de2845699f4b4b48929ee2542ecab20a4bc27d1f1255742448521c4344d5812ba6a8ab92d2f69b85884793a2846a98111f0710ea9c92a6ec2d87bb1e4149b84a90e13e2ec438e618f2ec358a721432c792ba2b427cb50de24c63a461560e232d2526e18c5d9330930e44382ec7710e4dcc19692d624d2d25c32c6a92f12a2a2589692a628c254418a308558c5388f1622585d0de4fc0bb564c79476dcce88511e354970fa24c638b519e8c80ea9c9622da434c725e2448c91f264146678b12462ed1b)
(br 156
(k 6 29 0x9592558cae9a71225cc678488ee5442455f2d224c5cc7bade4fc4bcc718327e574b496751cb5a3e29c6994125a23e91895ada2c6435310f755c445332ca256a2949)
(br 123
(k 7 25 0x9692f19613115d534498ea8d9472662624ad1f46c6591f256274a085516a254489472d62146f12b28c355492d207555537095a3e8286546aa3647d230d54f41268691b08d9764793d1465049586b2aa2242ed1f10a2452509190e5682ec95a1a2b44b96b25a1625192327c4c48d93212527cc7)
(k 8 32 0x137262a2a6e6d88533a5745199b18ec1829b5a464494a2a8e3541d48c9693022cc6395f3364b46a9635d44fd9f13f254c89052ce2de2d46794525a19e8c8c71629792310e2ac55c9f0cf16f15a4bcac8b34dcad91913e8884fa7a09316212d1b19e27c5198143426aae9472b24f482a6612226a12292848a7a4c45691118710ec1aba27e1624f4cf1962cc97025d672453309fb063981664896926a26458aa259c2450d0ea122999830774fc5684fa2215a8dade15d13cc747c48c83082aa25a4b196724a2744bd3315151c448a13065b4a093512f434888ad11f2c48d85728a4b4ab8a71b65d865498a3e6052b))))
(br 105
(k 6 20 0x2721623990e27a8b9872d648c97b261621629c89113aa889187b10eae8399831362b25993e07a9989ba8e1112cc4f90a09b2c48d8999664644392b36c27c8b84fa565cc438a711e5da1e24c55967)
(br 123
(br 109
(k 8 29 0x1b74ac8d8752ce53443c391cca49630a989711e87a6a21eab86a95311e46d931575bc4883989e2ae998a707324c4dcb3aba2564289ba8213143ca693328297849a4a12b1cc5186b0ee346214caa1e0e68d8878a98a346ca391e10a9786592e146538398b53022144b8cf2a6498679532b699846d3129a56d5d1551374ad25434316959374f44f44acb148c0e658cc08a321e54d3725610f4aca112e27c499332822549892513226d0512310d21e48d2b16224c479760a325a54c2c4cb4ac3b88f2924c49992512648d39)
(br 153
(k 5 16 0x4b4a14348291f07b4f451c67a2e23e9c92532c46ca30d529c9789912618c4f923)
(br 79
(k 6 19 0x25ac63b848a4628a4a83999e24ab486927a4c40ea398851228788914226c1aa4a8b1414bb16a2c647ca390f31624d171064dc0e4b78d526a4949e93126e0bcc7)
(br 76
(k 4 8 0xcf12348c8fa1e2545894645c4b92b)
(br 145
(k 6 22 0x47c28a5cc630ee45c6b24427a6a9060f65087311223e479762b441c950c923e46c8b10723e438570de23e256839260e223cb791720a24c9892b10658846cd51264d8b7a4a1929b8b5)
(k 8 30 0x2724aca083789711e23e9ca2e1174ac93316256c19310a74b43368fa0e1269295f15307b1accd86334611c5394731e62cc180b22e23c41a3615f23623cbb98731e55c9692f22e20d5343c24c8686303e5249c93124a12658847aa620caf9470ae43cad93d0d61dc53ae612f2c49b06312b23629c8f8f626cb588f12e4b4435530ae57cb9ace23620e24c8321e4c4cf2ec574a316a03d28c978690ea51cc992531c33c214a314e47c478772ce18c4ba6e13d1bd654346c85715a5445a8634ac4acb10974149897b11623c4ad3720e254af886a3ea996b28e091434639472d213723ea990e2b43b93d136255630b190a2ec9c8970ee45d0f1690954b57310d22e678868cf20a31c33c832e62d44b88515a245251590de3246794621a33ea98988c924a244a399e4d45191f46ccb))))))
(br 183
(k 4 11 0xad4bcb3112284479234dc9993f2ce19686947)
(br 85
(k 7 29 0x11b2326789f25a4a84cc8f8932ecb12ca13e51899ab6444af88da2e25cb193f1064c49b88720a23c4d9232562662549f8cf13345c48905292494889192564c42789712347c47d5d26e0c91228388f0c61dc9b88322e44491a3658ccb0a331c45c8d8c74bc6c93d)
(br 99
(k 4 7 0x9c95d13733c9793d22e1b2658b3)
(br 145
(k 6 21 0x1aa27cbb266224cb2224f49c88f1661cd072ce494af95726e2248b86f0ae4443987b1668d8bf9b228c23c9d1362649f893)
(br 73
(k 5 20 0xa323e1cc8695710e20c5395b22245c828b127a15c9888f1364ac9b8b3)
(br 149
(k 6 29 0x2a225cb32d60ec2895b2c62c46586310628c21d7730e12e37865b62224cd87d43c8f87b2ce21e5388fa7e12e97865a6e364a3917)
(br 77
(k 6 17 0xcb1464344f89925e574cf4dc3d8a116a2cc4e8a8a361965d88f04dc7322e51c4e92f2a620c9e8971b62eccf2c50f)
(br 139
(k 6 19 0x21a678f22549b92520a5949e8a113e3996309512229cbb0831664e91f03a99e444828a126e4e4649aa2a64386311e2644dd1b)
(k 8 28 0x3544f84f9532c421e4a86a97659ca99452366593d28e5749c9450cb15c3d9252225886593e15332d0d0954bc648ad0b52cc46c4f8c924a4649108312a2c43c8a70ae46c9d01ac7b46c8c95b2722544e82725e3542b8b30b329ca333c28c1ccb118c14641d1b2642ce07323e839312321c495166244cf13e1242b89d1764149e89925e3784a88d847c5999646c509aa3644790d2a68790513a18c4c8b125e4b819646c4589533c47848976594318a310f4cc829191623b82cc8c92f282b987320a61c888b125c575470cf4fc448a70bb59c929b61920cf36d0f24a1ec8386795d08daba58887ab20aa889190cf55c8296732c58c8288b64c33d2f10f3649e81eccf14e41c9704b95d43d5318347c32c2ba879b664cb393d1b213c828972cd37051c544b1086a722549a99e2eccb12e2748f88f11f54c87a0e24a8293d0db23e2644e8974649891109f1aa25c508d90732648f9664bc87))))))))))))))
(br 162
(br 78
(br 129
(k 7 28 0x994c52f2c4b894736c3d85450f10e4e45512b24c598851aa2ac4c45998e524a08e2a4a53451d1714741c2cd190599aa418a8a3617e488558db2ec31c8d94d22e4ac36cd306a254418bb122538a399207b43c9291727a4fc6d91b1666788c8bb1b61591ec5d91941c9286b11e3244d92326e4ad330890cf51cb28732724ace3)
(br 131
(k 7 22 0x55534670f61644897607212c970b124c4bc4f11e1e44e4a30e309f2ec870452642c4558e617613cb58970e6778254b10aa265170b1096244878a71765f8979aa2b621a5d91b33c2ec8d8e33dc4ac3d8a10de13c3c86b13228c8d9171de34c8511723634cc7)
(br 135
(k 7 24 0xaf92325e2c4a89332ec4ac9f1664dc26c2149798346ccf0b12fc4c88910a3d87d2a22729984713919c215470f723c3b83192e1bc4f48708f1928683e96227a25c5d97e07b4ccad88726a2567b87d0fe5444489128e2fc9915b176678b888526c564b19331596dd3736c2560aa4285893633ca889136c8c8ef2362fca30bb0772642b91716210a4a8a3aa229c4382a97e1769a9a624634cc7)
(k 8 24 0x71962214598ab1a65c44ccdb0f724a979323896221a3d8cfa4a21c5189b2d63bc9b82d1a62ac9188697e9585d8a235436c959921de9f89593714e1765993f28e1b65f86f0b11ccad8d90539b624c20d5302c92636c2397659d530bb3bd2b24626c534bf08528c244b30932464dca395f2b6379ee12f28e5d9a61622ec428ef38c15325cc09492666d84b88509e1dc3d82105e57c6a84b24658ca38b13dc9913317655a361aa324698ab1662367798e2b61b62cd1b14738c4193d27e678928c90b134c9984505d9253dca097d46c539371232acb28990a9a5a48cc09932c64cc9b93f2824bc8c9aa13e5989999e31d170868b31322ad2b0bf34c6d83c9172ca56c6495917e51d4d12b38c5a5351aa1de9e8c719e4c539))))
(br 134
(k 8 32 0x2725889692b544e29230959ee4282109743cc095d24613c3989a0456504a09a1c87102a3644199505a21e0731f49c99e41c658c71a62367187191b20c2149314e2366c89588510643c53a4611b2c4b789319638cf704112c4509b25a6482dc7d27234caf9472b248c878bf18e32c6d84290f30225d5110e0e42682513e0d4648b208a348214af92b2ca48ca68c71c64e4698870923643389f1f4559122ec1b64ac698e359425cca9ee4649892f04c88ab78698db25e9195d0e31922fc5590704a504b493125e5d82282a4e41392de2649196260467838976214451392ac6051b36a2b24c4b8b420588fa2ec45262bc89c82ae283e9390d46d05885d8cb3dc4515641c4c8b32b22fc639231a6365170db1c62246c8bb15645c3686924433c5d8151514d4550014792461cd712c26045d8890e2564209b506a094348d91922442aa4a169594538bb1b22c43699526a154a1)
(br 146
(k 7 27 0x559c64ccad89308a2565b89f28e33cda8c734283844a364644dd3d22e05b8a71b615438d231813bc9e94704545c084930714640a962368691ac4793111723623645d2b2aa4648389f17d224489322cc22e2149e96e162558db12227c4c85b14e2cc4394227a3dc5b8db26638c41d4719e20e9c8559221444f86a2fa6482247927a128d9)
(br 135
(br 123
(k 8 22 0x2560b72d629d230ef354a313625c5f8c099e2568b899a324bc2d654c779672c69a851a8e2628c898abe1de2fd2312b45c97a36958a116545c254b111e56c4d5492322a69e85ba62256b388babe2464c54712b4bc3549f12b32c679761534ac9993d2be1aa5189190e1764f84f93651c41cad91e2646792f4e41461cc428ef46d3709c92a0e623c9c90a047922d2af22a64e45509a34a8d84b8fa2e6a884e48909a1458109b26e4c8ad8b1a6e26e4b8ef2325889b842a464bd5d0890734acbb10527a1929b9810cb4c41cd511761343f899354db04c8e626a6789111e5982364f47b264c7)
(k 8 27 0x4aa360b13bc9b96523c23c910779766489913e12a2368291232a4e47d11b28c2b64a8a313e26424a0e16226a54cac91927a2844488736c8295f0b145c36c9f119324254ef0b141c731660de1761f4388c645c998478f61a44acc913e4144890712e65834d1727a1fc4b88b1465453724615b48d310db4bc4e5072324ac5d96213d45c4dd052243488390e2441cc6d932818ae90317e22c5187b0b112a658b31765384a8891b61763d88713e4dc4c90a1b625477848a066a8354aea6613532c5648d9354b53707d56c245030b145c595390d520c2b665a7a4bc41d1911b13925e838d626e51d3113207b32c6484aa062649a88929c4e49aaa623225e162658399b69b89cada1225d93612f0fa4c96667848c428b320e4c9532362246586b10e2dc4f8550fa324c7))
(br 139
(k 8 28 0x13d32d470965c49688529258caa8911693242ad0713e2dc5d86583e90341ccf096a7a5946493926e6a84e5030b2284c18c92c627c2b95326e9785891e26e1629e891132214499071761cc6aa4619626632c1ad2d41c9f92330623c6492f46c06a658ab2a620c4284b25e244aa8891265249e88f1764d86996627216241c8c89940cbf12d0894152b13916305891221c4889917ea993d2662a62b89b15346c12e8d9269588da5e27a9189991e1968c89596633cf7050a063248d90731c1cc4a88928e2644784b1762444f8f719e2cc2b8c71564f4d90a113616246cd309e9764b49c96526e3643d87d2ac10e398b216e3244287d1364dc9191e354ef)
(br 141
(br 74
(k 7 24 0x1962dc6943dc6d2ec7793f28e178450b64dc4aca390740c20c9729a2624c8918bb23c154712c4106818bf1ee1cc7d0bb1a42dc791371312ecd90bb0bb41ccf0b7256428818ab2b64ac979232662ec778bf1ee214910910b73bc119031b63dc4c89312d2c4554cf2f24dc89)
(k 8 25 0x558658449b631c77941232648958bb106094498451124b4978f726e588154791444dc3599e1122c882845091574678b717e23d371565a4a9919136648ae90619633d0712f64c6386d9a626e4ac33d4712e41c63a062ba7787b92325e22c6d89319e20a4886912e718fa2fa1032c464a0a4bc77882a565042c5310912ec7b92d0b14d4398690d40db4dcc920629c5d85d84a31c5b8d31c63bc319072324c48502c55d0b720d051222ec598c71a657c2dcc90c940c1b4db0f71ec2065886a534428ef1560aa9683c8694c4a104acc920e33c36ccb1462625f8499c60cf4b5031de488839031de48c998f2094ae87310a1ee2691935419c12c146338c76043899354421458867164b192319e10a0449134a28e33d031195743dc258a8949092339352244b4244638b72669b88914741c679711ee524399315e4990f70a14acd9))
(br 140
(k 7 16 0x2465d8cf24438c77aba0914cc970ab1331b50706d8992452b0670944ac7306d14436c4f84f96e132838831962ec478ef2146a82649195951c48d071b619e9f93d17e81857c919ee55c9b87f1321de5f93f20628e678b386b1328392a0950ab1f4832de40c414cf20e4dc1a8779072c615d48d370e63385743593f1a632d051de41c4b93e196478368b212a5d9620ab3bc478389624fc5b8a719e1ee5d8cb13740c1287318e354c9)
(k 8 33 0x12f2824b49a8a10e2719812a24a9764fcae87d0954dc5384a9de08a9c819d051512552f1de1f49b8a713d574af9593067189b8e61367b85903bc6d0fa829062ba23d350ab2e29c84d5a756c2ed2d2c41c6399471769882ec509371461ec53873414850bf8b09ee29c4d9631a61ee5193d2a651c9f92f4142c531095162779394ac1561c92210534c5597e13928e4ace30959c67b8bf1224fc990719510a24dc388ab1de5e45ba0a1e43e8a32ca094268b294229c9c899354132428d52cc156718aea6e3969c9532b620e9595f2622ccc18a311e4f49f9961794dc34d0709929c428d520a4cd03040c4294e2cc5f88b1b24fc991063dc77844a0e0d32849f156354c704a8339325b8bb14e4fc2c8912b632c29cbf2724bc4e4b136c2445d89b84787b9de6d9810923546d1361b62a87d2824b49c9352ae2cc5c52b27e2ac998779624bc5b95b18e32cc9))))))))
(br 129
(k 8 26 0x9e82455312e8f85d2b61964bc4298f0ba4e447c991067189e89ca3e9189291f166498928e329c5649189514e2745992b13224d3315a1624bcbb04acb14bc5d8cb24654d1b0aa9c68890f0952ea17e43cbb0bb38c9984e8e32d49290536c23e4e4b127e4644bd632664b4959610db43cb78879a60db43c8f93a25e888852aa0e34149951c25a7224c2e828c3da3e3e8cb0e62b49292d0658ad47d5307b1bc4bc872b65844bd1b11f29ca096f1060a338c6582b2b214eb19390fe119196558992c2b3892a5e21d3f0aa9c64fc65a2216325a24caa8992e62ead393916a1dcad87b14e8f93325e5bc4a9612222ed4706f1c65988fa1e67843d470b34449195317e49429c5998b2b61645a8ad08533c87a3e19e47c6b1472322145a88321e1ec9b0ab2846591b11b38cc7)
(br 123
(br 156
(k 5 19 0x919b6554ef28e2fc6589b43c3551f2e224c678b324a4bcb18aaa5653471953)
(br 141
(k 8 26 0x2462ec48c48cbb2561227197126a23c658b36540c61a4d509325465891aaa22c778c716a2cd530b10e6518ad15308528c9909b17657ca687d6544b87f09a5749189325e2d47189b10a418268d51625082852b28c5685193214687851856aa64bcd92dc2ec3541aab99762646392625cafafe1626544889189d1625d971048976a98690bf264568ee09704a5342c8b11661742c48f12aaa8a98d54ac2a64985112a568132599631dc99a1e2ba43c350b512c5542c50f1cc5344acae96243c488ad2826588796e29a2cc3bc9312a57c22cb724a1266a8a694e5d85693512a132ae9466d85bc54cb31cc4989b25e12f1965689e15a4286da9a26aa08598851264882989b2664b8ad9730de5fc498972eccf)
(k 8 28 0x4cc9789b28e2645995b1b65d50d1aa21ce49b734a2ec9a843ade5242cd572c655454d2d13a0eaa089a9464bc4359527a9586da6e33c29a25cb52822ea9995323e19e2564b9511334dca3895ade31d050e318e55cd28a34bc2d43a86393242855d2b2ec2b442a5a25a4dc25d332551915b1b121a99a4a0e32ae8295b1623541aa2b453aa2284929351051ccad9762f22e68c92516a2c4db11f166bf8959461661766a8a334a56c5a95526ab19410b124a55c8f8b52b65846aa6627496a4609f0ea2151923e3549a95524a284544ad57416e13e2dc288631b64b4ae94710a5d89599612e1644513d2744389919e6a8b893627a544479332b257ca389719e32d6109d2cc51c5998e2b6869491334dd0f)))
(br 119
(k 8 23 0x5b84ea5625639a3e1466d8d90bb0e620a95a661b6278c714d34c16a8ca8e08c9c63551f13620c488b51a6428718db56c9b85393d0ea63cb189316231c5a99d13a6946c92d48c0ea5a88f18e4f4ab8bb26e564be8995749c8588264284e31b6ab89b1462142dc951574e52b11e17e2c52304a93a47cd51551c66384293534c27c4e46a85f98e564c38afb2a918bb1a655d5d08b15b30e54c4e94710a91a6e12347c9696a888888b723e4d436c9726e54c6995d4fc36c28e9c93a13a3984e97621436c439aa4144e44589b13e4cc3988f2645b84e98e2229ba1e38c970e63544989b16e26a878830f60c0aaa2dc498835744e89548c25cab0b156c25d1f0ab1625189193317b4ac4f16f3641d49118e08313c5189116a31c4e87f14e354498732fc2748505b962654a68a11222743d8ab2ed1b09186ca363a8b72662362ecdb1462664189993e27ea395910e4e525)
(br 156
(k 7 27 0x306878599765bc3f88736cb58850db34c4c89999e27ab88c72c64ac558ab84c95543c6786cade58d2f0b316255d8908a354ae99931a5f4429711424cca489d38cad8c725a2fd1f0aaa225bc638d52922223a84d17e34ca896310f4ac978ab2d4444978c715658c6aa7e4344cc33c999b64348f96351c5bca3aa62c6a6925)
(br 99
(k 6 22 0x16b27ca395126e2d492850a0a4349f89b04f2dc6792f2b61262b51b14720c26d0f027c992141e9a60cf38cad93f1052b43587b1963988caa613a6a8ab)
(br 95
(k 6 23 0x27a2b69795b2ae5346a88727a4155110f65c539b61a69f8978de57c1d5530bb2ac36d371375bc2ec9309d36448d47091aa2354a98871564dc6c9471766591f)
(br 113
(br 134
(k 5 24 0x1762ec752ae2645592b5045189d19e2dc588d92b251c3c88724a54c9f87312e4b4a8933)
(br 143
(k 8 19 0x11b16e4c99e2c51b0b12ed2f14d4649f947266222ac85895648c2b28caa609346c5b88d94223c558489765444c9aa1aa27c958569262dca385b90a5189a9192a61aaaa8ad2a24b49189121c274ba87911632c589952a6284aa93530648c488ad2569e92505d8252c4999c912256417412c7519e1bc498b763428c4f1370ea4ccad2921635dc9ab421223565d8ad04a1c8d59575e41dc1745d89326aab89992e6c458d3f0a113d3d0d509f2ec5587d162a882c459a562ac459320992b44f9370ea22c2b4cf1762ae919511cd05)
(k 8 28 0x2ac1b6aa97133e6b4ba88324659d1b2324f4a98bb25616eae86783a8d52145b8b11752ec9e85da6a176699871554fc1628d90604b48cad13e2ae2ed050b11aa2ac4389d13e264ac9792e24f4c3a222224f44da8e0a68ea8d96a2aaa989b94110a524c198f09ad08b72fa6d4bc94d46c5d9511b216f4453d11127ca9aba2362d52b4bc33cba91134a59c4c8b116b55428c67aba2dc4192b29255c1d4bb0e6b18919472c65c4ba8bb2a64ac51b024b446c8893f4cc0ea9ba4a0ad4dc97)))
(k 8 29 0x97833c28d235445753f2921969e95913e0ee978872b62cc999750f61d5512924fc9793d2b221ca70bb27433c4f8a71b64d86d84fa664ba1e17632ab9ade12a4d45888f16619536cb5a1e0bfae66798f0fe2dc47983136978879a62b25555b10e24c24c8793332634d110b527c6c9234dc2465da8e3062669b8b31462744393d28e8f81351b28e21c4791f13a42819e9f95517626636d510cb4f419e28d331324f5470b34bc4392343cd50cf1965586aa0a11b12d544525332322dca6887966414c089b19624c5384f36c428ab28e5bc8fa5614726e4fcb512b1464dc4996f25e56c9fa6a564a094d32a1b66aa1a4942ed53))))))))))))
(br 147
(br 67
(br 99
(k 8 30 0x2688f11f1a42d8430b54dc2ed9b27225ca79472c650c879aa8f8a32764bc47d430e225cbb1562cc2224790b11a4e4a39050ee56855ac615a9b85d86ca224da060679464bc9e8530ba1f44648f40c598771b258c8290d20c25e4444b9aa5f85996e11e4bc5f9592168b815342d0f14651c4199e1fc5f93217625a5988328e50cb1a961312064e499051a166349c89d0ea1a43f94f13650cad17e5fca388909b2d48b8f2166458558b348c2744442341e4b18e65944e94707913a4c892a5a0b6504a325e8588b2465688928a4348c8bb38c40c10a5b89d24a568d516a43c459421462cc4d96715b4949789291f33c3e87921a4f49b86795a48c478b714252c458ab32419e7193b1b2778858d94fc4dc9f)
(br 123
(br 93
(k 8 28 0x82833d074ec5152f2be5fc50d19143354a985b9c663c1b6a181d91e54c9d93926a4f4afa920a3a869d88ca92674a9a2e2b638c771171195254f1192a653c5fc6b4ac3cc2151711936c918e316259823d2542c1050d2b290a4d4859532de23271af214d081162a2aca09c4186f24a33c9a9392d24bd0d14b4c4ce8675bca1939256254418b796e41ca58a5abe10a64895a6a10757c9db0612292854c718732dc4654329625447a9e256bf83789b2924c49e94b13a4ecaf9aa2cc38c5b90719229c9297b27a2cca19194bc36c2750d33c28c4bd432fe4f917067a8617c33d4b14619e5989f12e1ac4d8a72624ecf30e325e91891a169686a9530f314d66d1921a52c5989f105232c383293b57d1f)
(br 139
(k 5 14 0x10b2b65149e90d25607f53c9724650c4f8a71aa4ec4e8ef)
(k 8 27 0x5bca98858b533c14e7987704d96a859232764ac9ca6e1371365a8a73bc4dc5096f28625c4d55316223c9ca0e1e64d4730a335426d450a338c2fe5a92b14229c2c88f0861cc9c8d9053a724ace309696a52c959061c64c8912ca86885a0a05089aa0e569461f44790d3244143cd5311914b42c8127dab31e58c8c92b19226c6d88b11925cf34dc398364f323c9788ca8a1b6868a98a10fe22c8592b2fe20c979460a336d5b0d948ca1814627cdb3269b86c91e4bc3588b2b63b8a48a19b67196625638c86a3e0e31421c64192e1064d8a713f12b42c6792f2be54c4d9462569c8ad828d3f4aca58692f283842ca990251c4d8e31aa4e56304ba568f88f11612e2843f88f25e5242c96321659850a4607f38c8f93f0e629c4794f14248cb09e603c9025091f1aa23d050279c629cb195b2624f44d8b324622cb090b11e464ad0a994b56c41d6312542c53cf304f2b438cb323e6c828d2b324b7)))
(br 113
(br 93
(k 8 34 0x16212a5885b41c568d909a26c448b32a69693d2624acb185b8fe53c92883a1a214a38839222764b86c8ce61c8888b0950fe2b4db0b73cc2c49595328e28c798db1231563b8852742ac9a8db11625c3f8b729e50c4d8a31664e49593d26229c869472226a84648f2721746a93d24a444599312860fec7883a5e53c9595328e8184342e8a336c5b8d52064642a92b0ce22c588971bc28e4a84b156174388d511e19c2224aaee12aa984a9e650c518b313a4ec1949d95a4c44898711640d1f)
(k 8 31 0x3644f1423bc56962204b188b1de17436b0620e5596d3325184d456a0e48c4d93a146a389aa56056a4a5894e21a4184e93226a1354e45689a8ad42c4c92b1de2caa399928c1b4ab11442c348ab14e4d4f3029cb128c41c9d2464d4868f35140ce4e8ea0cf444818692565148688b09d2ac5090725c29c6510714e23c951b61426a87f08c94614e3c88b0aa1d43392311e25c8512510721420ca32461946a97528a2ac1425189b22248d3911f4ac28ca489a9427985088f9464349597524a354a28fe30e2b43293d272434a389b092a5610c428889e65b4a30655d441d4526423e888ab24a2b44ad0d25c1fc8f9074644a96e16333c91))
(br 121
(br 119
(k 6 25 0x2c44f8974ec54cdb14652c4196a678d509558436ca591214b1926797b11e20c359611115bd7914211653867a8e3644c4508d511e4d858a7a48ca292b21e4148b8ab)
(br 103
(k 8 27 0x2a643c3f8d50e62444586b13e0de5d8c391e51c26d6f08c96a53a862dc59cb315365c4f4850ad41458ca30a1a1e23cd90b310a2746aa160d923c2068c8db2921346c9762cc53892a0a55d4f1bb1364144f4d916c60c988b7a8688815a3f83f94629c468991624f4b31b61cc1592ccb52624f45312e1624d92505a94e4e86ca0a20a4a83991e276a28b3a320c634815c479622446d94b16a2da6e09d22c398b10e22b4339030b612ccc8c92f61ac5b8859aa11a2443549513a61c599762641ccd90b52060465d89b9b219c8f08c9aa4eca308b25d1f)
(br 78
(k 6 26 0x6d0770cc2b1bca70b628e8189ea2e52cd522214e4289e93e36cbb1422325a85d8ce0db2acad0a601d94e36ca992f2fe52cbb2462aca30a726c23cb111723e4b8831323649b92b)
(br 109
(k 5 23 0x464b193b24a414bb29c3b94b13e20d3d1362249b92b0aa19c3c8b527e44487897)
(br 149
(k 5 14 0x2dd172ac52c7f10a2344c8730a74dc9e853a8a35420cc90a722c4889f)
(k 8 30 0x6c84794b10628a519192dc8f820d0b1cc5587f0ae1d42ac6b2762542dcc906c96e4b84c8a316e5144a8c915a53c5594e16245822c4d9370ae26e5388342c4b93b24640c8c9612d4142539aa14643c4b8c92452d2ea62c5892f20a4949c9412224ecbd8a30ab4c4a786b106276b09191aa5149e8b693648c4b94b27c2065389da7a19c3f89b2965d445a861564b4468ad1622549f8a716a3246a91945c26d470d508f043d43354a71462d45994b15a2aca99254b4b3845c9a93e2a88b9a10de51c6a9112a64f50b050ca70ee6a91613e2ac879b211e2cc6713d25c4b4a290f23262cbf89727a48c3f86729658c22d61156164b71530b796e50c4795628c54d0f0b71bc64840cab244828b10b725c5ed870328950ba2357516225c8894f2ae4f82f6aca5a4e48c88d12a232b19492ce414d506a94e58c5b8b795a2c42ac9710f27c355876643546706512229c8b47cbb))))))
(br 139
(k 0 0 0x0)
(br 85
(k 4 12 0x17e5fa0e3543e8a121a23c598b716247c858a3)
(br 109
(br 93
(k 7 19 0xa186f0cf2864c49d0ee1fc8584449d09541c8c90d0e243cbf041a1695842d0727c5145f4e49891109d43c9291921a54c3787f09533c388d609d2fd3d14310f28cb306920e568428ad19e4b841c952dc27a1756f2164ac5b8bf1aa27c8685fa0e2cca710317e43d47)
(k 8 30 0x1230ee5095929e494a49072624b43f88b0d62144c4a719e1d4488692ae27d0b12a16309e4dc3a89142c2d89b93622c18d7f10f48c33c58c6727c1dc1dc2da0e214a305b4e44346aa8e13e2164194e20e54c5f8631363f8a9a325a85aa8610728c388671323549b8a128a51d030a70b520e4f9452a62444d9252fe4ac9191920a43c509de0a319e17c4189142c40d0728627c5bcef20a4649194706796a878838ef0d2244269310d61d4458b754cad0274ad2222142086928a22c468891226787f0fa4345099206793e4ec5196a284a295b2862dc9183f94e1dc8c9660d528a1fc449311428790510a4645b8b30a712233c5fa169e87794321a54c518b72fe51c5092b20e2cc97))
(br 145
(k 0 0 0x0)
(br 149
(k 0 0 0x0)
(br 103
(br 119
(k 0 0 0x0)
(br 129
(k 8 23 0x11e2b4c793d23e51c6490f2d4569111253249e82da0a23ebd947216518910acaa65f8850b53542146489113247cb30a713429c6902d9622fc2b50b3641661d8538b6b7841c599622fc2cc8b10a365450a717e2cc6b0ad25c464274ba85908e8396327a62c458258a99028f88c939282414879452de4bd4708f4c42c4838d621e14f23d190519aa8f93911941c45841ac6a185a9071022e88391f32432423cad2cc24a1226a93a594828653425a4308564675144a8491b21a45a8b30ba1c4bf0d516f4c44e4bf444bb)
(k 8 27 0x23e58c106839350de4bd5b11f08305a8b72b62b4a991f0a6b19464d5070d625a5f8418ad29c13e269164dc2b2364ad2ea4346a88b2cc05a9469bb1a354458d913e5bc8694f17e20d1154c4594908b13e5a8670a32dc9893d25e1326a9612c62c42d8950599461226a89529c4e85997e25e5d88343c20ca985313229c2ecb51a50b10d4e4a3822c598a78b32ec54d0f42c828b189e29c8c93625a05e11c9e96f2ba1bc6c91128e22d0f10f47ca096350c6bc97)))
(k 0 0 0x0)))))))))))
(br 72
(br 93
(br 103
(br 141
(k 7 16 0x47c5f9431475bc5aca394540c4c52f1490d0a92429ee16a4945d1251075acd910736c146b793117e41d3514145c524839aa1b2828a354c818d90c612a53c812c61025689a89a146648691251b22e83254d2142fcd50348de5344a8d526a42c9b01f2cd2d)
(br 106
(k 6 20 0x35a5a2745193d2065189521e55ca18f30ab2742a8b513e26a83a3e2b238885ac610758d051162867b810747ca794140d5921e2d44b89f26251c9c9350e65f85fa2e10a16c9b)
(k 8 34 0x27428c3887ba7616681896823d192922343892f66c7788550c5e42588141c40d3326aa28a297e25a40cdb1751062fc598812628790510317e8f823c4a94908f41d4522c22c4e8ea42c3bd630ba25a614cd96528e1ac5650528a50441809d0b2fc388b3043214262d199b12e51c3588552c2d55b25e2b68b9432721662750f14f21e998a4a763bc6d8f705508191a4e8bf20a08f40c8b09a11e348db1ee8caa623ccdab2124c793927a56cb594713645c408f70c61cc208ef2761ac29e7b9e658c9984695b08f40c4a8ef28c4b4d90ef0de428a3a864d4464db064a5a42c6d93528658d070b317e28c779072862e8b18f74142741bc8194628a4285d43d6f0db06d89b27a268950de16a4e88f204204ac8db3325bc50c6f06f3dc9298d0e458c8d0f7414ad)))
(br 109
(k 8 23 0x8190710246c419190c6414798e310a2b42750d1461fc2fcab0ea98967525192b62fc2d840a46594ab93305251b4c50b06f17e51479a0625a8689e99220615aad93d2ac8294e06b2043f89f2cc0de434839c62ccc1881a7a4ccad92b4ec28c7990530a38ca592d0e62b455942206524968631e64ec428811422b45187990d27656ca996641c4186f43c2041bc591421464f87520a3241bcab0a31e698855a862768d8bf3bc21a5e51b0aa27c4b451a0e20c508a399254c598558e228e5f88d9e613528c429de2929985995a4b851838d2f0a31bc77071a924e4b293b2864f495846a320de828a4875232a790d29c17c4d06b0434a7464829072164097916a4288c94925a20a9d9de0d22143cc9732425a1dc5f2ca598988ef16a254429851c6594a78752724bc50d0727a42c4b90d25a50848d07143434829311462463b8839de1a4598f316f5245090b27cf7)
(br 129
(k 5 10 0x1232ac6492d1aa7992e1748285391614e4684089d41cb18bf)
(br 121
(k 8 29 0x26a7b855a0a1cc3f88d2721569e81d92a8f9452621ac2328f8969b22149d93328e4bc3f88d0ba43c54d053bc414519361051ee8c90f50c46ca181acd92de204649de26c428a19ee23487a2e08f23e4d4f721e48d4f15311e3b89d20a4b423e85ab23249d9452924e4a094e0d22394b2462628788b22e1c4216a791f13a1aca6853a2e1c48f10550c524a192326c53ca484ea1645c3890f23423e7b8b62d447cab3541dc1d48f2cc2745a8ab13d119254979051ee1dc2cc8f22e0664283b9464085bc5154943ca583329a4c455a6a0811ac9e89d0ee2844283329e37853ca1a8a9188f93d26663c918ba13d20a57cae88b25e514a588543ca694322e5049184ea9e26ca49aa28a43cd907513a12a558f742c9f11b11f08f20a2768d9922845692f2627b8ab14945c4d88d89526a414999de20a3252512d43c47c6a8f710f4b44b51727c9712d08f2ace3)
(k 8 31 0x22e2c6a19352c64ac4d56b04e1043f86f0392b4ab08f20427c8d09f1cc429de15a8282099222e4144f91f1744ac8f9aa1aa54c4fa1a1731cc478532a68581cc9f0a622ea98660852845589d14e4344b86b16a2044a9061491aa3646f14927c9788f23e42cbf0409b24f4c795928e5346490d12b42caf86a94e0d946d1f0ab464a310d05954521a21ab18a13169d83b2f22968593e2ac42d1b2de56c47c829192824bc8da8620c5f8d941c2de4f88b8bf4ac8d9663422be3bd5911654c11e18d5912a29c45a3246c2e9471ee7182553b43c13b274208e32a67788d25e61c2e90729a57c8288b1592ad3308f2f227c3dcb328656c42d310634bc27ca109f45c10b354719ee4ec6f0a1234a784f97e434ab8ab1b243d23)))))
(br 95
(k 8 35 0x1461669a90d29e494a294322e4148394b27221a9593e20c3287f0e629c979b222c348ab01dca33dc9591713641c59a361466a8c921e36c4141dd0b4f4614418731ee57ca79372e61d48b9052ca41c4d88b1663544c50f28e4f48c93919236ca199e23641c6c88b1060cf56442c0e4f73643b93905b3249791928c42cb306c94d136354f70d9192678ba09f12a67a1e236106679de1232cd1716f3164dc6a88f2624348c94310b1de48d1b16627a6d92b2ac43c4c8d29686784d21a45c8792b0ab3643492355c36c9709f0d21ee3b8731065a824a649650ca1d49e9630ab364878691632642acdb0c946c46c5d1634144b88d96a6788f26e16316a679aa0954f464a464ad03103316684a48c91530fcab88f0ee1fc5394310322c42d372325bc86840ca341c2654b0a62b239881a1e21659867a3625c22cb5085a3609c3b88f19241c3f8690ea57c5a8b315625c2999b2729a89f28e4ad1f)
(br 119
(k 6 27 0x464ab1e646463d6338c3a8ab33c36d391194ac29cf708148c3cc719232b24e44b9aa27258c48cf727cb50e351c4ec7708c8ad1ee6792328a4e4989351aa9985393623238c4a93547c4c4a111a2648b90f20a4f46c8a3)
(br 81
(k 7 31 0x274b292533c7b92325a42c27436c7720423c8503925c36ca70cf46c10a679324bd1b2b65645696528648c4e93728a4ac1c88f13e4f49c89736458c8785144f9b2594ba88324636cf311a2649d93141416c4686790a64846a1a28456c459432720ce7985d10a25e8d89593247c919370ee25d0304099e3cc4b86d932719661bc40c419561b64486d90341c4a8d5)
(br 131
(k 5 19 0xdb58c6f1026790d26a1c69c85698d2ac36c9193e2c66a90f03a9ee9586d92e5a88d132414ac8d9)
(br 89
(br 100
(k 3 4 0x4791b13e23451485)
(br 70
(k 5 12 0xdb2749282751f3cc858ab22e23e678a12064145685d)
(br 103
(k 7 27 0x1745388326222c29d1b0d656ca193d23247c5650526645c13a6c86743c3654504eac620c87a0654c1e66c896a6a4cc8791922e4d81c5250f25143cd3113a45c5153d11b47c8191926443c8588b0e645c5a9032c627c43d3312c236b19c61652047b93d0aa2148295a23e45cab0990b514e2d9b621624a24a8589ea0a6c8c389607a8f9190b536cad8ab22e119594ad206c686d93513d45d39)
(k 8 26 0x1492c638ca293d23246c4b87102ca8c8ea5a90a14f2749936c6c8ad20a23c9c91708f26e8595328a25e8d88da4614e25c772867b86107207513e594a2959495170a755c36440885ab2216364772741dd1906c86a1d53d08b93e13e4b85d25a29c8d9530d61848507b9b271827a1fc9713e5fc9a94f246414979ee55cdb08110a5a9e605b29c6da7613526e7988516a2624792b232514ad84ea6654c8689720a8787b94204790225cbc84f2ca7986ca4681829d3d0813645a8ac9c64ec9994b1b655846443cd925622c558e32a646c3288c9ee7984caca2164289da0a23246c8693921e4ecac92e1e68188596a52d1f))))
(k 8 36 0x858558a742c9d87d2861ac8f91938c418aca0621410646cf31c61d45591e51c9c99e0e32ac7f24623e6a92b0ab4341cd0f07922c23281a2e0e328e53c988ad26a4949c91733c4285b26e20c8690f2564b8799ee1dc26e47cf31aa214979171ee4f96a0ab38c9b1424149e899813719c6129c33c852f2134448428ea4d49c89f2562166a833a4626eb282052d43429c8ca761c63983b93b29648c9689d12a2b43788322c46c799422164d829c9f28e102318538ee26c86886a762b47983490633cf7042a324c49b93940c40c6789f2acb520a43c9e9b62344c8d9)))))))
(br 83
(br 152
(k 7 21 0x26a58a4a3cc3f90f2b4a290f0fe1b4d90db25443c8b1de1ee42c6d97e0e61de3c96a2063a83cce321a3649290f2362fc970db27c25443cd933c2544c9aa0993644a8ef2142d45f9561b643c9d20a2b249448d3521e4e4a28569462d46a89f20a6385688113a1d42754918e43c888ef206414bb)
(k 8 20 0x2fc2466d8b710a4f46b0db1564b8464b54ec2c45b9461e627c4e90f15a2acd90db3243dc27c1a4d521e2746b1de324bb0519b62fc5a8d90e646d030649e646c77851a1667867881a169b82c4b528a7189e9030d60732060d56728e2ecad24653c9b8b50cf38c7798e25a324588b51b246c559110f72fc678e30889c68186dada0d6878358e331c38c5a89f2362ac36d112462fc6791711731c48d0f0c913e5d88e1aa2ac2c4c916a2fc638cf0f338c8d83a8851922d5111110b53cc7b91719e2468d94521e2066487b9762084c8649e63dc4f87b9b633c6908d430958992729694d2467187f31a58c9c9b21b69d86d93e2ac19c750db25c4e86c97e33c8b85a9762226486798e43d0d))
(br 149
(k 8 29 0x519b62165889b8a34144a91922e5b8471534c4a2850a3650c46cb30b113e52c6b0f32b48685a9aa1d429a8690b1324148b91b10d04ca1a858a7a3245c5a8a78a79e68d8519aa21a46c4b11b16a5682d85692e5987990b1024f84b8d51b2bf96e4ecf713f0b753c8b0db27446c6c86f13a1d44f85aa2e4f413a7b8b5292858349aa4144c839946444a997e12d2c46d8852221a4568991fc3ccab11b3bc28cc90a3a8613e53cb709f4ec2750b10b16eb98a3166444999530fe20a648d92ec4147793317e4348b8d917687903)
(br 39
(br 193
(k 7 24 0xe32c4e31ee23c3993727a4cc6c96e35410646c5f9eea693b1022642fcab058a363bc5f8d933c16e5698e1325980625199e2fc5aa161ee9c86790b0f72fc9f0bf45c31d030a318e2145989f24623ca38ad14225c284db0c740cc909196e4b44c9252ca50ca494f1661468c86c95a1a428c4dc598ad364a18d523238c8513713e5a83dccf36c4d42245894653c5aa220cf564a196522253c479351aa48c6d88516a4e8ab11b3bc2dcc920645cf3)
(br 182
(k 7 28 0x1c65a8a329a48c9d8ef10227c5093d15a46c2b47b9232763bc6a88328627c9892a4349c85ba22264879170f72fc3bcc916616e2ac568b11665942d89913e324cf0a341443d030589231b6204678c9116354829e62244a8ab0a351c38ca12722fc349030b743c4fa8a19e42c828d513e6386549e93921e594cf18e2cc558b728a434d9)
(br 204
(k 7 24 0x364ad20a46c8584b4f320a634b190b2c49c90f2061ee5084ba2e28a778589172fc2dca188d2463bc819110b12fc5192a16646cf327a5b8952c6284414b122e40c778db17e4e45688b11e4c82c4db15a1626790d1c64942a8a110a418718b7216534c70a313a6a81548309d2b4338b71b25589b8b31622845f8ad28e4648690f2c64e48b8db1164f86d8c7206444214a106909d564a78b13028584e9aa414c9)
(k 8 28 0x10f36ca31aa5144a91b1b223c8b84e9de22e7b8779c604aa1643c819231b622c4b96245c2fd05132214830bf1de45cb50b731c1324195610f36c2ad1b1324648b89da0a31c8185b92a246778b52b413542c4b99e31c3494d1564648b9051aa5147792323640cc92c4a29471321eeb397327a48c33d190ce132166678de5fc3b871a7e1fc1b25b89923c16651a1e2361f4bd93112aa7833cb111e43c418ad10a53c4693a16225491a8619e3dcdb09b96e5a86c9de35419e5199216e559173cc17ec090322e20ca79431ee3bc558c713e03489d595811124448196a16e4148d90328e50c638e317eb484ea3213a33c8295a1022d531069102264448ab0825144907d11a5985b87b9e63245689913e2685650b1ee27c598a124646498a7a25e11a858ab0fe25c6394729627c8293d206284418e31de2fc4a93936541))))
(br 160
(br 108
(k 6 20 0x6d0ea23c9d9332862343cca107328a25c5f96648c888ab1c631c2acef08d949254bb0951564e93909912a28cad27a29e2fd03)
(k 8 28 0x354332799671662140ee4e93b2927b8e31425d867ac60b333ca31025090511e1f45993714646445911062524b7199224284284b7234224992063320a32741897627cc70cc99e069724bb11a2644f90320a28cad0519192222759920627c569b617615acc9de0cf31cab05db321de4a90308358c4f97e06927c569031e62ac7183a93a2542dc8928e5a8284a318e1d49d8ab13e45c25d030cca1636c9e97e3bc2e9920f31ee4e84082151b2327b877222414bb18e05199e599c613a9185da2e09a5b85b85d9ee38ca109520a3dc692061e63dcdb0c72ac31c9f0ab12a7782489d2fc28c990bf1466489285b8bb0c4888951371241d5432242167b8ef18e38c8196ac0833c5d88329e27c5ba4a1252cca59791462acb294226e71871a862545f89915a1c66388599240ca388593b1c61a49696528640d3d0f344428e858b536c2ca9ea0a09a2d44c8ab18e77ad20ef444c8867a4a48d39))
(br 182
(br 17
(k 8 31 0x22213a2b4ef2164a94326e4e47199e1b2378174ef27e54ca186f0f242d650ca99e594969b64349190321e16533cb302e99e48c6d97e1625084e9920ef23256c858bf2c4868cf2724b43496545c2ec07d33c5b1b22fc8b90321a588db142a289b89d9de828274cf28640c718db1de2545f9460cf3cc338ad12f2ec116678ea1fc7789d9b60ea50850a0a28e2ecbf29217e3483a87f2ccf707520a2b4c788122e4e4918e31b62cc9905d8ef29eb091921a5149b8bf10648c4c8c90f22b46d93e2363bc8191720a2fcab03582ece326e33c6106b2c4458ab25464899112094508d92ca0ba2b5052dc41487864a066384ed3d13a4448c90d26e40c718db0bb2dc28ca10bb2cc648c71de1ee4f84e8c92ac28c99354464142799531062fd2d24656c6a8b32861dc9d8c71de2163a88ca2e36c1767b8b71b68690315a2325590f1494e4b5)
(k 7 21 0x6d8954b4509373dc4f8589453bc2c45b95a32428cb30955241a4bf1561492b21fc9c94313248c568ab2164a9c61c68188198e13e0e63cc5f8ab28645c45ca12c4878892924e4818a6a1a2b4b5055a8a2ec508229622d49d0588695149689913e1745689533c62cba8a313a888248338c9274348790c91543684099e27a2743c92a16a4f89935417e4a89d15a1545b965102514d9))
(br 121
(k 7 20 0x54c5d8d94b48897b1b648c5cd052ce10a3388896a12a2d464a7e2eaa18a38b712d4f49f97345c26e398a31c636ca18d51924bc3f8f216226428d0b1612dc1668c97648c53d17067a32a18919b63544bce33dc858b333cb288c83b4441f8e30ce2849f8b509f99e4b8d51b648c468ab2741c65ba361921764b8a316a2ac25cdb0b527c27cad13345c9185da0a77903)
(k 8 31 0x4e95a1a49a8b713d2ecb18bf1b217631866ccf21a4dcc716335459d4d0c72645aa1618e38cab1654148c85b93f48c31c64a0624640d470b736c58ca38ce0b31b24448693711650c7191928e679031d419e3242389d0a32ec9e8ab0ce2848da164186792e0c748d3914910a40d1710b1662d49b9432464f851d1b2464fc3f90b0b758c56933123236a185f8b753c50c9f0b095a48c5d96615a71853c9736c2cd370e31374cc6d89512e2b45f9234e4f70b12223249990515a162918a116a1c65583f85d97eb189993e0e646c5f92345cef)))))))))
(br 152
(br 72
(br 95
(br 108
(k 8 28 0x11e28c9f9590d251c5d89f25e34c3dd3721a4f88b0a6574368650fe1cc9c8972ae4bc8d8bb1a64fd2510b1ee9586f1952aaa9842ccf47c51d4506f2368183aa460cf42c4e91f19625c8184128a29c870a32e25dcb594525a5544d8531761ec658d310e51c9592325e0ea859260cf0ea23c8787b10eb795d13e4e44b9030a334cca86914e236a295511a1f43689d1364c88d8a492b0de674c588308346d032d612c498a706723657c968932964dccf11b4bc32d35083274ba867a8a27e8685d8ca5580e67b9b70ae19c3b9672ae4bc3a99346c33ca713252cae93912e2eca388713e34cef)
(br 78
(k 8 35 0xb78bb0ca06a06a91a5d89946c518950db21c7710f4ac21c42d2d27c4fcab07b8cf03baae798ef3549b9590f2194298ab27a51c4388d9324989a827d0f12a6a90b0f726e4f4a38871de49a460f351c24cf7216074308490421e61ca1a0f70a6125732be2ac4388f05a2e2969571329288588d46c9b95328e564969570f26949287d0ca1fc9f90f3cc9586b32648c7b8b30baa364984392a21e51c9693f24a4dcc089311648c958f727c2ecab0a352c33c992de4e51f06123e26c9196a09e9573ccbb1361661168f99e19e498799562642ec9f0b31262468fade23e43d2b09f126398a789303a1fc4d88727e56ca393d2f64ac4f9230e66d8b6a720f351c24cf72161cd0d0933bc7506f2b251c1d449947132798d305a5f49189196a8c83383a8bea4a678930a61ac6989928a2d503)
(br 158
(k 7 30 0xaa1fc8285528a23e978573cc459431264ac43d2d2ec28d4b27225a4d9aa1b447c7514725e55c3b87314e4147b89333c4b4db0694644c8b30afa3e36cb594327e4bcab8cb5bc35436d0b1322cc47aa62ae42c3f9392de19c4594b1964fc679563bc29c55a061b611e4f9a628646447843cd528c6d8871de34c24d0314e2cc97)
(br 48
(k 8 31 0x5706b0d44b8693121d407326e8d9464349593f29627e9685b0bb32c4587f046a9a58c9a92320a57c519e656caa9232e24fc9c94b2ee8f94f0a71764b8af9967b879a1e17634848cf71d41ec9192f2d40bb0de7993f11653aae6a851b1a1468187b9de1764a83a88d36c29c6d92516a254d310b1b640c468ef1261cc4790e05d94726e799262d49b12d1e659823e1ccbb27240c779e64349f93721632c3395608d8de51851a6a22cab94f0ee21c41847c9f87b11654ca324c22c2794b0ee4d4f71533bc16a9aa1e2069784987b0ea21cbb0498a72a242c4694546cdb1032cc28c1d4bb26c28d4710b20626cc6a0a2be32c5390327e2a68f8ef25e4dc879474641de2ed1b12e4146d4f728e515250a32accf)
(br 168
(br 28
(k 8 25 0x23629d3511e1e6a682eaa651c9788f87325e4f887a8625e958a6a1a23613e7ba4619d29648cab95519654c28ccf46c9694d02a4984aa3214633c7994658c3f89529e234a69aa0ec2487b8ea52c8688f19d21a4fa1621a46ca68cf2a60aa479b621643867853a3e558aa8cf40c254d31492cc2ac9a9c921650ca98db1a66c4d696d0d30550508285d0e61dc4982a8fa5182367b90f05f15c61d471de518770fe27cd521a272174a72f20aa0a8490f213e2ac750bb0ea5984f8b234c31)
(k 8 24 0x40cbb3dca4832a3643c27d1f0aa469552be084a985149b9463dccf12a19e5a826a4695528a2d49334c7785182a91a24c5a99611f27c8f09590524c24cb536c5552d08292628a8189b13e1468f9550d34d49910b19e25c28d1f21e2a622c32c9b2564e4878992343ccac9672be534ab94f21e47c5645b1ec2166796a15347d2f0f727c10b28c3e87f2aa5bca7a3e8283dc931964dc9ca460f724cef1b66a833879a1629cab07b87b1e64b811c8596a5388725e2348289508f9e646c1949328646446d0d10b4aca997621e30e414879193dc9b0f721a19685a460f64c82d4970cb27c539b61aa26c7b9de19e818818932ac75))
(k 8 24 0x55cab19f0a72ac6d89319e8d83549f236878972a65d87d0350f702703b32ccf0ee11b5249313e48cd529a0aa558969de19e19e4f8ab2543546d2325188d8f743447cb30cb027d1f3cc5397624cbb1aa50c959471961bc3989590f26c5389f2467b87985999e24d5b10d1aa2d44fa160479764f897085abe6a8930dabc85a9de07751c6585aa1656c8c9b61663cc2cd0f0f342c46c9b0d527c4d429c9334a5d4a695928e27c859ee1aa9585a89f49458d0552424c8f9563a829c26cdb1d4518519568183dc9f34c27c99))))))
(br 93
(br 123
(br 106
(k 8 32 0x25627d4329ca498b544a989310636ca394b10e25c4d8e30a329a4bca394313654d3b25642ca0a0a32c4acb514b4342a65f4b1a0a38c6d89326a51ca088316a26c6594f21ada885885aa2534af91f4b46782c64adb710655d054f44357927233aa289d05b26a52c3cd3b0a72769188719642c5c52b1232d429c971b651c6786d83babe23ca388710a15c9f0ac90aa18ad842a569782d55b29632ca792b1b633c859472864bd7d43c28c53c4e99b37e0eeab83f2ee60c8792f2765383baf254c2749511650c9583b82320c12a6da5a1c69189792d42c4bc429361570ea2549693b29c408d22be14e3799612e1540d49d1ec1dc5189b24c1d44589d14657ca98b533d1b)
(br 143
(k 6 21 0x62c7989526a32c959552762923cc8f2ce1672750f29e56c142a5ac61c6ab93915f4b41e61749292b24605c1f8a31264f94926a4e4be90f2343684109726a8d953)
(k 8 26 0x3cc33d0b27623c4bd1912f434538ef25625642c43450a5e256ab885ace58c678565733cc2b28ca9626a9d8959de1a642c5152d57c0b352d0b4949f04ec8f5bc4f50f414414959c654c2cc1666584d9020ecb324c53dc71496c41bd0b1634ec1748f1634d45dc40afe2e60cd2f0932c67795b1630852cc7793b50c50c778ae25e5550f0b30cb28d5f07711624c4bcb31decd85988155c26ca899535a2545698d09a968518771de23c9d33c53a3628a1c6ab88f2764b4be89d2a64648591b10691817c968878a148cb312a51c4b486a5621a538ac9de1454b54314311e3484350f4ec1d4e30ab85991e5456f2fe2aeaf8cf1de256879432925050504fa564982d52d464126978b50611a43a83a8ca0eac683baa2126a28538ad0ee33c4787616629d2d07527628449aaa0ba33c950ad28a23c5f4952aa1d43490226a1dc1ecb50ba6d45083da8a4b44d46cdb)))
(br 119
(k 7 26 0x1c65bd5726a4ac418a12a646c42836d571066784296a1745bc5b14626c4ec33d1b256bb89689f21ec384e8f32fa5148d94e11b4b4978b7a3eb3836ca72ae1756306d92e29d4305d0db1dc5192625e1d41cd1b25628cc39772725584e91951c28c4d92b1424ec6d85395623c9789328a43c2e94341420a1dd1f28e28d25)
(br 105
(k 6 26 0x4792a42d4f0be1949f2ce18c419431664ac9789b14e15c3790d06623429c5d0821ac55d050a192d23c5988516a2042e86f21c1ed1b)
(br 73
(k 4 10 0x4150347ccf1aa46c6d8ab25648c86857)
(br 85
(k 5 20 0x42ca72d625cad94b26654c91853a324ec8d8d914240c8685710636c95943)
(br 103
(k 7 20 0x575772a24d5592be5d4a584bace61d1f1512ba52d191035bc12e818a5a4a4e52f11955c1cca188f24a27caba0a11e6d8a7a8a23e1bccb98709e07c1989b19650c2389720617451a3609547c0ee8fa166a83d84386586925c3cc77354398ad2de2cc4d8ab8d54bc4bd4511616a8c8378731b68d84d88715d0f)
(k 8 37 0x13a878473ccbc9332460c41794d2c608121e9692342c45887a3620c2d9aa50ca290d24a464b79030438db21662cbe94514646c4088d95a5bca49571b20ea81a1e50c8f08f93929e5ec2688528a5bca190d1b216c4190329d2f16a28421cb3082818a1e1a4b191b354a188b28a434929192b25bc8191a4ac28c56885142364a38a70f647ca688716a50c8192e26c03186f28e23d5129c57c810be14e3b94f1062d50b0d621c3d94b2ae4344d99638c2de4e821c329395649785d246274ae8aa718828f3246218b78625ac4157d1422d49a8950750866a84e88743d1f08c92312a1751f2824ed2d2561424b5451b206daa2364b34344585714950c4d81dc61d1f0d22ae9690d2ce284f32c65bc6c92b1c65382ae4784313a3cc5386d9451aa9696b2fa5245d51f43c4d8d91c625c9592f53c6352511f1595bd0b04a9aa58c458a31c621ca291932c464544ba88b2724b4be86512a29c38c8f13a43d1f51c9f)))))))
(br 89
(br 85
(k 5 17 0x33c8d99e4e4674bc9e88f25648c274f310e25c8689f26622c69905)
(br 103
(k 8 27 0xac88714b11f4ec2765f4798a72864ea5e40c21ca310a8788f13704e8b54dd0f04f10a1cc57c87a6e4cca89ee21e575711511b2c5856d372e22151f2064f4296819c625a6da1624aa987b98b1858d55c274730ce3cc0fa9614b1b63aae22962e86b03393a0c8184810f44d44d49325a4ec3991f13c47c5a8aa23e4d58107b8992a64ec58c932e642c52cf34d45d47910b5ac24d713640ea5a8ad11a1744caaa023a6a1e46d9b715a4e8721731633644085d2aa2825a9ee53c9b9711c6928ab83a9021dc850651965c49288528c1743a8b510a1cca70b50ea3cc4d94f0a736c9b8538e66b42788d10a0e55d05396a28c92a068d8b581098d05a21cb592d1b61c62e8a6a3e5a8cb08740c2a88d9e64f4be8ad1468c82051b08111a7b84f8a311a9a89a99624c9c88524aa28524390f74f505)
(k 8 31 0x6b13e3650f29626a9593b2321844b89da0a25628c27c879b215cf312f20aa98798a11353643087543410f52cd912e1e651a360d95f44bc8f882a324f84c94e1e68d9532765ac91945216718338990d61843f88714927c868e327a146508a72324149693b36c0ee3d92d0d927c3291f06509a1dc8f8e31464f4992720e6698810560a11dc6117524a4d48d93d23242c3991f0c2204a727429c23c3084f03d15a19c4e8972842052d3dc43c8509f4ec8f96a09590f15a1f4a090b0ba2849a8633dc5188d0f627cdb2ae4dca286b27612e234a724647c6983a9b22149299609f53c9789910227cb183926e564569412fa10e2e92d26a5144693d36c194ac89f2324b4f31532141d5550614940ba6d8750853cd0b24641454d1f0db0c21644081928a2645a93a28a9c9ee4986982749947d03)))
(br 76
(k 0 0 0x0)
(br 130
(k 0 0 0x0)
(br 134
(k 7 26 0x6553b32c8584d25e438610cb1d4a695712622c4aca108729c29cbc95118c5cc6592d06a4ec9b0630ea4ed8d36c184be98d34c27c85061274f705082d0d25644588132c3d88529e4fc9788f54c5596a48c1c85d11a3cc6c8a3)
(br 105
(k 5 18 0x309ee48cca94512342c508f324a46c2150f13a25c818d927a0e4468a3)
(br 81
(k 5 18 0x40cab42d1f1ee12a9699e5d49590f0ad12e1547b8e346c91833d3529c2ac9313e1b29294510b3544285d)
(br 108
(k 5 11 0x1a8ab0fa25c4785d0ea27c6791b47c859472463dc8785d254a2885)
(br 158
(k 0 0 0x0)
(br 113
(k 7 29 0x23ea693f26e8d92f1556541d47907927455d5104ba3e2786d87925e51c16afa25e27c5d11b2e29685c4a742c06925d1b23e0f88c8971b642d67097232ac89789d0d61848587f096d284fd2f494cf25628e36c46ca72b2494559de48c184af9332364bc1753b24654c4292523e7b96a0e4a283dc58d3b27e4bd1b11b52c8f89b28e56432c4b11b48c4788d99e54c1c89f35446887)
(k 8 33 0x950464ac87533c9785f14214c49a6e21e52c4992e1ac508532862b433c670a74bc33c7f2166d95b0cf22c3d96746c4188711e3544dc1960cb5549328618c970b897f2f264c418853543f94e2b433c4d46c6d547053a36978968f60db29e4ec970324bcb1a1e21c46d0b15528e17c5090b21e5649a8a710e478509167b82b28794b126659532362843f8971533dc97a3e0ea4644993a10b33c9f10b13e9288784b8a70d62b45091f0f627c87947216214268570ca7b88793a22d2b0354f736c4e91b26c2367b89f26e54c8c88f12647d230308cf12e56c4788523e8d90f3bc236464b187924a5646d90b16f1b65388b12f2a63a8ad0ad274cf21e4dc4da060a706594e8189711b36c23656a6e4e4cf13e4ac6a92314b3bc439565a8f3))))))))))))
(br 135
(br 105
(k 8 29 0x4bc6125a5890e0fc658514b1272174658a20772b69b9b648c659ee13a778338d227c2755114e4e44ec5d2665a85889d2cc5150307ba7639815d3b5542749509528a26e81949276584869111420ae539353cc17485123414414869372221449787b8ae94e9d9471de0612c4870cb5bc4e90310a408694f32764bca385714e21cbc89d0de5d81142695d27227c2e9623bc5f89526454499a360ae10a8d86f13a32c5d90d364364179050d61843f89d0b336c8f08293e2fcc7)
(br 149
(k 6 21 0x2cc9717e16c8290d10e588bb274b883da761fcbe86da6a1769797313b5242dc690ad2145f9ee1ee4eccb0cb29c9982765d9022fc19cdb42c28a434f727c10a7b8ef2644bcd905ba5e8d903)
(br 83
(k 7 21 0x2165a9962dc8292f10e2767789907531c4286593e27a2c4f30ad26a184c08bf16e27e4a88b162414cf11b16e51cb592f2463bc3f8c710e25a799b21964b491a7212d17e51891996a28514b116a868aa8a317e414a28d91e632c5aa062060d26592e0c2204204ad2ec3cc9d)
(br 61
(k 8 22 0xf309d25c5a90510e589432364ec4e42687733c3488513227c25a5690531c2c4cb0f31662c446ca12b21472d49d8c70c750c50cb32729686da9e32c50c6592e16a25ab8a3204b31c5b8f32462c52f3dc3cc8d9de1ee5443f94321646c7790513e1a4678f31664f44689918e28cbf08546ccf2665543b94710e1eeb3818eaa88728e1bccf56c3f88f29e19e65897142166798678852741fc468972fc3ccef09d254d91551e6174379590fe32c508a287736c4a90514625d03)
(br 90
(k 7 20 0x9d8c719651c5d89f13a0873dc21c2744536c9989f0ba27888afa16e274cb2162dca394316631c5d89e1620685b8db3bc2c4be84512ac089f04f1742c53926607913c13c8f23631cbe86913e445995c43dd3512f1d42c503)
(k 8 42 0x25c2e85d9b20ee9192f0d61242f96710618c3f8cf286564a3867a7605e4b9031de1ee2d8870b11ccbb0b13643c92a0cf254ad0658b7554a28814dc26e5b8bb10e4785b84b9622284a93e36c8689783b9111544dc950952b47783128c66458851a4636c2c5472fc32c798b78b746c7792310d21c9da6a1e613e6590a10a4bc7b88127a2b4364b120623c6d94526446c6585188508627ca193b2064c8bf31c1769193716231c9da0a25a18e1b63e8aa5987b8cb042d235c46596e27c555111234d44bd3b15a21c818146d78aa6d8991665085b82eccf0e63cd1b15a4f44f846cad364204b311b2a22048f0870ea638818a34142ec5197e1463e82787f264868a490325aa282ec8593b0fe2a891a0a0ea4f89915a364a15b419e5d9990ce0b42293321612c378a32da2fc478a12465142fd0313b3bc2b4750a123417125e134ba9624444f25a1bc4387512a2b4679b62da5989a98e2149d))))))
(br 123
(br 133
(k 8 26 0x6a93d31c9f14611e5886f16f2dc3f8831e619f246c197612d50daf09db1e65848c4ca5a16a1b2c1a4a5742ba27b3252451ccb2fc1325fac625a13e6389d29c2cc658b74cc1b24789693a58ca588119635429cc729abf84ec9a8ad2922346389d8f62741ed4b2e29289529a6789b93b2962eca3a9e05d8b552cbe84d2b25c52527a2c651c9d1e6554ae8952c24dc48d335042e660c5bc638bb4955d1836ac31d3b13b29c5bd494bc5545890512a3544e8d95b420aa398311e56cac8f329a4d49d8cb2fe33ca787f25e525510d54fc5bc6594d0cb4cc5854112d4fc4fc7315148c3553525e2a227459a9229e4bc9f8d54ec6ca5609e16e2c44e9762e2508f32821e6968599b226a52c979370f629c79a761e64c8a78cf1764bc5a95a0a23cc599332862b44193719629c639261263644d4b10932fc2e88b0612046588516a3544c85d98e29c750b717e2642ed2f48d1b)
(br 164
(k 6 29 0x18313a574b896d0f30ee4984b0ce4bc5393718e2cc3546f0f6554184b7067a7625cb88274cf4dc9289da9e1a4ad0f31aa5085d96a0ea214990ad1e6264830a31769589aace8d89f2ee36cac947)
(br 134
(k 7 24 0x29a5a92f2762fc9d33cbbaea25e5ba36114d28990c7196a285a8bb1dc46d412b20ea2566593b4d42344e8aa2969981b69596a33c7986d132be8a383a9966944e9450aa2651909729646c979b20cb51c9aa6e1414ac408b719e3cc4c85d2a2564a3a5a0d33646592d0ba4ec3a95919e4286ca721732b252cb12de264538d90852d4638bf1962dc5c4aca8e6345653909d962998ac93b2ec4dd2d26a2b2a087993b13220d1b4941a41285aa56284d5)
(br 156
(k 0 0 0x0)
(br 140
(k 6 22 0x2045f92e28d450a18ae9685a9c623c5d85da3629abb93f2e22b45d52f12f67458d3316d28ac08ba9955644dc498e341424c4ca821765752314716a638a292d0f32fa5c4439335d4ac92311a2149d)
(k 8 30 0x951622b44b9352864ec539e61d46395914f2769b863a4658c10a56ade2363f8ef0d52d44b4bf02dd672fe8d92525a63c5184997e21c830e3126a38d309da36658919b64fc2de2ccaa8c19461a49695d12e2142e99946cb68930995042b427941116534968f332c364bf15b296354b393f2dc28cc72b251c6d88333c29c4988d96e274598279b215a678429e61424b8db1a651c25d254bc2b45993727c2a28d94b0d54ec7789da9e56416e56d1b166494a78d54bc4ec8d8c729ea188712327c0cb53497a363bc4e84982a4b42b8bf1663cc46cb6a86664b394f106678978d519658d4712325a2d4a711b1773cc9688708533c2486345ba36409a110659ca388da5e1a43cd2513e4f54112f34cbb05bca112f3641244b12e15a968f327e5b88d97e0a6a5e53cc094126a5451b0ea16c598a717e274bb0bb354698a799621ca393b13e36d2b))))))
(br 119
(k 8 27 0xb78a71b22acc38888b126a2ad2328a5e45093f12313a4d4a28a717e36c6aa8e17629cb511129648c5384f9b25f46a9454bc2462d5111aa638108bb2465143aaa233d11444b70e634c6a88b2f61fcc396f1265449d8aa93531c558b525a5144b93f38c15548d39276574a295113e4fc968b54dc28e53c9ba221d44b95125e3549a94530e4fcf3123097176a894541448c4ecbb4cc4ec2c4d34944bc718b7256a4860c54d7126e2c6b3895aee2ce9186c97e2a24cc952dc2c46ca5e0a32dc638bf2642de58a760de3a85b9aa1762922e99e18e33cab06996228c2e87f0f2306ae8bb0cf2fc9f85fa5e132428973cd1b)
(br 149
(k 4 11 0x1fc51a7e13a8188b1a652c3cd1b1762b44f933)
(br 103
(k 8 22 0x26e998b312a2b43cc29ca30751e626a4949d12a568d90ba9e65bc6a96e8d8999062225f8ab19627c4ccbb0d910a21c32c46cd94dc2c47525e12a28c610a322c184a713e2de4945453731c28c4fd1b24a31c4f0b10c72b49d18114f494830c721a2825dca893353cbb0c7146274ba85d0c22b27988327a2ec6aa5a8589295526e4d4978610a32c4214951aa60479a2261c9984b53749458cbb0538e6a795142d671110b713a859b62968289b9811324144189f1b61aa519672de52c6393f46425a5d8cb1325cca48a322236547)
(k 8 34 0x3652f1325685d08594f21a0e64c951216444418732dca790d0c23c85452f2ccba92d38c2b44bc2b94525a20d2340c6a8859230c2544ad95927a1f432c6d0e6414868932ac0ae5d50b083206a396a0c29f891a3209e25e56a3663858c246494a39110be4ca064b424d1b31c6a88292f27c398610ba1c65a885a7e1ac2b4cb10e5385a90b13240c8b12a0ad38cb110b4cc12f18e8591b38c658990c716a4194618e4b80ea81a5e4fca393a09942c40d3f0561cc4b8832fc20c4fcb197e2b44b93336c1cc5f8b316a36c4a93f2364cc4e8b11566984bd0312e2749f89517e36c28e33a8a4946a93321a9c82a25b94d16a214539390ea49482a5e1fca191927627c968cb12a2744b9331a640c5f97609e91b286818a721628cbf22225ea387730225ea492d27632c428e31423649985551124a2ba8d87f1265646d89d2464bc2750314734c4a8d50b12ac828459969b88d95a2224f85f8d3464f3)))))))
(br 99
(br 90
(k 5 16 0x45c869512224643dd0f24621c3089d1122ec658859aa46c818ef)
(br 105
(k 5 18 0xd91de56c7182309f3dc4683521a1f46587111e1ec439471461325989d)
(k 8 27 0x103085a82324a8a5e48c2f8a89764e4a397f04ca062ec8f0bb27c9f90b2b44bcb32b6174b58a59924fca79472724d42ed1712620c5599e09d42c4ca1a24aa289ba322822828d9de2166588d93f2463bc7b8a09462242b44f8f72348190d1262848c9451767187189913a3e8a188596640c658ef43c2cc0bb4f49b93a51cd527227c6489c95619eaa9051c61aa508cb1de2224f4858bb10b5944e9852ea32a969192b433c9185da2e2243e85d146264f75b415a818610d64fc448931b22ec40cab27217664846ce333c2ed1713e32c23c658e320a1d4b394926a27c9f91b15b4bc55a1623246d430992324d49c94f27e48ca38831962ad0d08b9763bcf760c43c96896b021c6888972725144191908518124a67a3645c4f45190f48c575050a33543dc6b1760f2658ab0baa226044985d28e5b4ac8a340c41449481a166483489f0cf10442c9e9921a84286b3bca7)))
(br 119
(k 8 27 0x9346c7725e20cb10e62144f9391f447899ace2846c93d12e698f714e1ac568264b12aa2b4478f710e38c538a136c554cf11b16a43c4b8a71323545593d0e61ac4789115a2151703d89d12e23c2e8588fa6989927e2545689e9b61e667858a6a16a538aa95d13e52c4a8a723625c56a1e354428734441f5050429b646c488a73240d345c6495308d46c4b90f55446c879e613e448b511b2b446ca10a10cf46c649532de49824c8b8f712e5b5551425889791b59c45ca989721e3cd0511b4640aa5885325a43c3891914e33cb38c92744149688b2a264ca38f70de5cc798678b1126a988ba1e0b15bc96a3625ab688d9a644451c13c4992d25e8b9512368c91e16251c5389738cbb)
(br 85
(k 5 16 0x36a36464829551064e44388f25648c4f8cb16a34c818db)
(br 123
(br 93
(k 8 26 0x34c09d2528a58ca692d45c50c8b1251dcb689533c50cf315d2a233c1593e25a87810e87a5aad89a867a4a9c8a291763c09133d252b64d487a9e0b14344b55b21629e8b89f28643c5744496329aa29514bc22e97887ade5049a9614f413a92892a1628c494cb2b63cc8796d524204a70a1a2e46ca489d35482821a5893d20a9792538c1b44f56f21e91805e8b9a750c3999728e24c2f86f31612a1a9252465bc06a40a1e13e10e27c6594f0ba4d4b14345bd6708e2d25a8ad08693e508858b127445c8692321e2b4378cb29d2b)
(k 8 28 0x4b84f0ee4fc859670fa284959961964389f0d329c4792f24645c4088d9c6274a289908d09aa1e12a274aca5a494cf22e4ac5389f08692b10e8791724a4cc9784393a13a1cc6d09522c10ea7a966989791b19eae8ba887a6a1969292b14e858968869964d4ae847a4a46c4349f14e5a81cccb25e23c1eccf15a51834c8da6e19ea192b0d3364518a114e4b887a460a34bc7988f27e27c2a8ad2862549b892a6a48ce32c427c434a59a6a088b92b2366a88688789e23c92887a8a5344ac5aa6a5242454312512d43c21d2b1223089695a1a45bc8799612e5382c5250e221cb09692a2524a68cb26a2b55d06a96a43d4b058a1e67892a8226e4ac398812c238c4e92512e234a6949286514478cf214919b62c224a7194514f4dc1e4932a20e64f865a9622e4b885122354ac94928236d050868a292e9594924a24a9984ac9d45c43d231c62446aa7221624d3d))
(br 90
(k 6 20 0x13c51cb143c399612a648cad90334c5d91b13a1ec5992521615129c8d90b0d2214a594d17625c4399624c718d5)
(br 103
(k 8 35 0xee85a3623cba9491aa514a082b4d94443a92527220c2d82b4d93cc6d89e9c643411d190774bc25a8791b2ea4e49d29e1b24596710f25e2b85690f21c43c970db1c63cc51a66146a3828d0f21646c4890d3241e66590b13a5388ca7e27c0b794543ca7b5e25c8d851a322a9392ca4345384dc4f27a21e46d4528e53c9f9330ee3649a846d4529c3cd65051a1e8c88a12e2746d93f2660fa719192724a8324a360c236b68274971ec539352723a88592f1e69296221e6049c93345c59c2cd0b28616635ea187326643413cb0aaa2442447510a25c4b4cb27225e8da1e4d44bd250952da21686a9e16f4bca291b12aa086594f2e627a2b91160cbb)
(k 8 32 0x8c93e4bc4290d0f628c2043c8a722ea188715d22c514bb272588a2a662464b4979b267413e3aa1a21a519a631e4889705da1a648db03d962509530a29a68d85d8a32742ed0b08294e27c6c95322e46c858d60ae3647d0732650f0b7858a1e4fc4987d236284d340c0b14b48c90d25e50c8b9762343d93705536c4f9030cb25c698931b23544c92523c25c554db0d20ea648911262644f9252b412d2ec4b89a96245d0f0db48c1bd2b0d32642b87990e1e66c851a1612e8d887a064946a8932ce598e3)))))))))))))),
(br 98
(br 114
(br 46
(br 186
(k 7 19 0x1764f9ae1844d86b94e4849186ba1e1768d8a3166186698b5030d130c22cc8d8a32328f9c61022ec6b9ee2061868d9332b22d416a40a3e12e8788da9a7380b4698f3204348739764bc289232661bc578a32e25646d0612dc84949)
(br 84
(k 6 16 0x24c7994e14e8d91f1661bc3e9190e2739250f744c51824d1335c0811f49f2062cc4289b08a46c939c624630909)
(k 8 26 0x53a1e1664648511e0b73dd1b26610a9185394329e2cd250429ce90830829d1b39c8c9332460c51f0439ce5a8a30a224a4f90905ba361864251f2b24bc9193b051a124f94538c10a879ae17635c7ba260971f48483109a1a4478771ae2ec7109d94e6981ce4b9864dc7183190a28c8f92709f35c97a06464ac9232364948987b26c4188713e1141c86f16628c1ee518b71023e84f8e210227d4d09b1241bc5b8739ee52c97873226584388c2514699e616e1c63dc9d8e720634c7d23229c4d93d2bc0e743c534a725244c970c64cc5192f0de48c5987b1e638c7b8b707127c579592c418638c9786f0c339cd892511348471072524c087396a1461894d10219439cbb09734c204a708f8fa38cb707142425cd712f1a439c5851b23227a8799904f424a887991b2aa52c698e31860654d21493)))
(br 166
(k 8 23 0x274a92d62ec30c999c64f93713649c9587b8af0f638c519568988b1462cc4d9371c623d1312651c8f90a18422c47cc32dc46c619624bc30ce701a51301213d8f2b251ca489314228c578c32d42dc61a9e23e39ca71130e328e5a98e15e31cd30670813dc2dc3b0a230c3784593e23e5485b9ce146b592f15e50cac9473cc21c4089b1623dc3dcb309334c5094716b1ee4bca3a262d45489f1449d19c9b96728e24cb593b0e24bc4f94b2262cc5884f942126214a32862bc738538c334c2cca93cd0f)
(br 202
(br 174
(k 6 21 0x81644c082a96238c8c8e72060a45b8e71c634c6197110ec88670e22c45107215e2dc4d0816642ac4912f2a62dc610c32d42cc408e31ae1ec309521e62dc1c821162ac823254ab234909)
(k 8 24 0x11f12f18e4090f11f23673873aa6102116878b51ae28c4e98618e3dc818e709b21c9594f24a9189184fa264bc718de0f35ac29c919ee544819560d240d590a7a3e43c738d72b25b9290930de26c55226408c3286286588b711b0c20641c91313434c44c615143cc479450f42484cc7193e30c8f8e71c44ec97840a52878308b11251c45108556422c9993b1c64a49592f14e124308998a26341e9250f6548389ad0f62045b8c33625642486130234858ada1025a86b469274150508a224a55448ca10b44289b01534d0903892f54448c8129e46c39d21332242a988787d1ee0c49787ba4222d6d11b21e40d330a712e5a84089315e4ecc69792e258438952322c08b087b971485250811ee39c8790324631c4d8b5152308498d24a41ae89ab22da0fac893a13a8488a26623ca787f12e22c39c6704d0d21448717530c5d5030f62dc57853a3e0e4518930aa6342287d10a5c519))
(k 8 26 0x4f9026c4af92f0ee1a57509f1f4544c087d2dc5c4b08e20d255825c3e8692d6408a718e5c4e707d6e462c908e30e221eb092933216ec8881a9e0d2bc9094f422c9296113a53c5b90910e50827d3d13a5483eab213d113232acb4a2d4c088a2b26e4a49b13021849e82dc7d27a144979591ee184251ce2d440aba0b714e30dad102124a898136a206ba8af2b213443cd306125256497aba588979090c30f32a4848ab10f2dc5c45494615689aba27a7b89eb3221e5883eb024845c57913d51cc4838d195642059102f256a48b56342c24089d09f1c4204e71ad13a5b8d69ee15e5896f31a24cac8a9302524151ad12625e698228a928c5d8a393e21e5b8c712338c14b48ce34242dcb110f35c30c1b4a728e27ce711b14e7b871a422d4acada514aa885))))
(br 184
(br 132
(br 48
(k 7 18 0x27e2162866987d176a49212ae176528c30a538c42cc7055a424ccef06393230c34d3b1de414678d543c3dc8790b2dc55cb78a913a2945984e9765cc3d92f18642c5ba4621e10a9588f1360f4338b719e31c5d8d744d4914a5cc9990f0f630c54c7b9ae42c4ed471660ee5b895a9e21643ccf0b731c2ed230d744c2944ecf70bb3bc20cb709a2763390b18628e31ccf38d1f)
(br 40
(k 7 25 0x10b4ac6b9132c25ccab9950b64ecd693a34c5595d07a26c4acb98d718e134ae8311361dc699322bc5d8f709d1ae4ec6384990e1327b821c7d2bc6e44f0931dc518bb1c435c618da1321b448c1cc38a3e54c9d93a09ea38278ce1a6ae84c8622ece30778f71ae2ec4d8af34c5d1a50cf10f3bc3bce318e2967b8452642a84f8fa2ecca96a13e24c0fe1ac3382d25e21c858e2114598d5134274830f623c5189b0af1b423e36b020c4a9)
(br 46
(k 8 31 0x38c67a2638c9313323c35c6324229c1c50b0cf21c9185d9ee126c087b13628c3e86d2a4698b518619e18634d5713e4c8b71572941085a8220a4494264f71de5d45286d0a527c264c30850a4106388a71a65d90d4ec2aea9871a8e4fc38d4b0f61c6b98d70a59ae5bc3e8b511e4ec9fa1629c5b8290e3132678194a944c16a4c82207195255c978e22148789914a25e7b92316ea78c347c35c31a920a90c40c616e678624281893e21c368710930440cf085210aa294368a925c39)
(br 82
(k 7 31 0x126778e31160f44d9732ae1ee19c919561265989d98e23c898621062282987221c909520842d8be93a2dc619b9097055a3e53c479de22cab88996626c5b8aa2ba5147d05cd051946393b0b64958106534c1f54911f0a427499)
(k 8 34 0x429561886a8de55c2ac150ae50c5490a42c3193b0d565482822c6f114478a38fa28c710850ab1ad6b0711ec10a7ba4626c2fa194878b30aa388391ae6e49f0ab0726188f8852dc4cc5d8cf0b99332ae56c8f86510e8990513e154d71732cc618c70c71aa6985da9e48c226b992f18e47d0b0d316630c5d92321635c108ee26c23e41834c8519c1f4c716e0fa4f863a4642ce324c115811230de24c4292f0716549589713604a268650d35d41f5ad0d628cbe9320531a6898c314e2ac4f94b15e4145d8f70638251ee13c452a4518550e31462a4ca8bb12e30c4f97d0e44d8222fa5a81dc0cc359262ec4146951324228c7b92547c33caf1c4228b7b724ec2a8b73022a43e93a1a54146a8428ca2d5490188e21c621c5986b97616c778c70f6604be89d2a41c49916a5245b8550b4274228b71aa2a4168da06227429)))))
(br 144
(br 16
(k 8 22 0x818ce229230ba1062149196e14643847cb73dc3dc9b0a690a558858f7354498819621ae33cd30a30a347c91957206106558d71aa0c428c7d13a13a498e239c5341149d0ba354738b11165788193e0f7274518ab05a14c458a188a354388338fa27c27ce71a60d31c46796f1ce2cc2bc9316e6045189b2c4551050831ce2290b32a0b4aa8d731c1ae89842a1634c818ef18e39c8282d13e5d820c4b89340c698419ee3362064e8d513e24c8b05517451c7d113061604ef18121c2ec6993f25e4ec4992b10627c589052260542e99504a5d51929418e718499a61dc30d0319e39c34c3e9030b113432981061294738c725c28cbb0612766a85d8ba0ba354850f4174b5)
(br 48
(k 7 20 0x51a0a44c548af95616e4588725e48c16e59a9e958339861c6678b5061942698958c31ce9d85a98e1ee8585b92313b28c4e8c316a16e44cc705a9ee699061ce106678c714a8183683f89b11652852852a32438850ab53430c5d0ab42c414d52ec2160e4a1156294284a190b4141346d0c32742ac8509d2dc53c9e933152584428ce33c44ca78d355c4bc95a3239c5bc294c340cd7)
(br 140
(k 2 1 0x8544c7d)
(br 130
(k 7 21 0x146778b721633c718999ee15e188818cf14e42cb98f734c1c4c70712746b8d51750fa39c4b94b2da5284945514a5098109f20619c7b88716e33c538c31c62e83e85226c274388ab10e26c4f88b0526044b8e714a40cb68ca0a124a31c678a506a0f4338e2548bb)
(k 8 29 0x2595651c1294f10b27c226499522bd552ea4f4dc8552ba6a8268ee0aa18824c5d2842843e88b1568182e9863882902e8313544fcc30aa1c4850928ba5b8114711869184295d14e0a43e8ca0818ef154712945a83896d27a5d4af98116e21c678a9216134a68850521940a93a0a92d64ec128d325e47c188c324a1f42945513a31c710711942a44516a0a45b85a09e738388f719e23e338931361dc284e309f2bc738388e740c44ca52c42142ac6dcc98bb13e3784d16239c8fa6629a3e9a5206294275752da1760f55d0bb14a42d250b104e8e25185a0a51f4c308529c1c40c5131ee0898623ea3e42c6789710e35c5888a09d2ea39c678d318e188a729e21c42c85194062428bb0311f4268cf0e22e8269521c85b86b8e316e2bc8f89d8e325e81811174438ab32a0e22283e9a607242c818c32c42a4d524639c6d)))))
(br 84
(br 40
(k 7 24 0x19c6b91f1661ec2786788a998e70332ac6a83b91e4bc2ac1349f3dc42c4e90e11327c1ac7395d18e1cc9325eb5829023c858f709e3499e35c638b307a0d2558774941ec4e8c20d233c8786510e1dc818e718e4d8a309311e1844d8e70ee4944187b10e5083b8f30772ec6a8b31ee28c4787b10e604188671362e851c6a95d29e4bc8792314c13e798ab1bc3087b12538c6b4e71b41a4b5)
(br 48
(k 7 14 0x21d0528e1e62ea8c94704d9e68294a19e898898a714a22621c9b1a435c33c7b40cb320631c5d8871ce054418a748c21c37a160ba99e3484d8ba268348a510f35c9f8971c61ee679130e342cd50539aa48ca10a52d64cc3e899a0a1769192f0b34948590319e2d4ab)
(br 56
(k 8 24 0x178fe25c4d0d23e9c6574418b306931c13e6394a226778bb1ae20a3b90f07710553c6f10f5849e8651051ee958ba85a2ba6a87b92527e85882838d5d2e6414b595628c598bb29e09e678678b343c33d0b10b15715e899aa0bb5743d8879de4acb589299e28d3b0ab19e8183284d0fa5749f14f16b3542d22c40c6b8ab11355ca188f0d6156518b31763bcb094f0ee20692851a523cc43d230af2060fa5586f14a28c59a0a27609ec1a1611f4148790b206958778cf1ed3312b26633c91882a3e2ace7)
(br 69
(k 6 23 0xa31e63490f23e4f86708a12c859230de0d23dcab09f29c478b316a1c63e848c7d2bc508328932740ef2ac4d8a71a4850f30de43c1bcf721647c3e99e188870258d22264986f23248cc88cf2b22740886508a1f44d)
(k 8 35 0x3d8ba2260d61cae6584518e325647c8c97527a52c1bd2524cca87720a2763e9230fe26c4182e93e0ba168be95639c23c4513307d0a4ca97908a48c4e82ea4a5285583294a7b8b6885354214a10c423c6d0879ae42c7b8ef13b19e3dcac8de1ec799231c639c94827d231ce55c9f9590854aca7123252a7819c31d0329c3d8cf15644d2f04ccf72ae8994f1ae2068587b15692823c9d06a1131bc450441bc9290347c206229131568c8898fa0a72ec578e31ce0cc228cf0cf2ac1561891318e42c718bb15e04419c830fe4986786f21638c418ab0fab58798ad99e42c55a4a06f114d505d26c1747b41429c9290e3480a52cc6743c7393f1ee33c088e31561335344cca544c3d88710f53c44cd524a0de176538ab14225ea78a50f61f4928871a436aba0bb19e2cc5d142114b5)))))
(br 172
(k 0 0 0x0)
(br 48
(br 183
(k 8 25 0x19e818ef21a2760bd3b13a1fc8297d0fa354528a390b604d30ce63c4b89d99e19e818c0853a0633cc30a13bc42cb743c28e8790327e2ac528cf1de434638e352492843d2b23253c818c72162ac3d8e347c26c7192523e2ac6193339c49429ce70973bc878779a60a553cf70e740c8585295621e21c8f0539ee38cd52ec186959532ba21a4c90527e5249988293b47c9282d9ee4642264ca5e2768186188742c44c8594706d2ecd50a539c678428f710b264ab10f2dcd7)
(br 161
(k 7 20 0x1ee43c34d2f1574645893d18e379472d628ca58650b6584a793d162858e3087916828879de2ae898ab94710b4bc959131568182ecb30fa4fc2789d98e0965a90320a2c4e711321e2c44c88714a4947b8b50d70f74ac878c322c18ce710f31c718959de5083dd3b16255c959450b116a738c31de1e6a590d20a44c7190b28e2ad23)
(br 205
(k 8 27 0x1774ecab96b13a3bd0f0b344c2561dc429a61a69198f3dc34c8303ea0a71853a3e7b91f0a61ec4187f11e4948986d0e248c518a12923bc4d89d2ec5ac4c83b8a13544589d35c21e538b59ae818ab83793a6783dd0f0a547c8691324a4b8e70870d7166264928a707d4cc5187727428c7b2ba146428d517525c43c250a31fc1f48f9160e6418e72dc2fa4c84e98625c5387b19e20c5d8ab08a5a848c8986a9a68785b90629421e7798610f29d030f733c2dc678ee16e7189790b2a64cca59612064649e837a766b83dd2b39c48c9f83ba1e1567b87b9c647c47c7b9660ba48d5712514247c4196e33c739e623e43c7792f1ce3dcbb0ec55cb083dd1f18638c69519176574a290d0ef44d4d27e4ec2c29d95d34e5f4b592b21a52889a4a40c1ee43ca528a28a9e8b52d647c2ece31191bc778598ef44c4acb74bc67)
(k 8 20 0x34c978b52d651d2b24a30c4bca79253cc4ed6120a21e818c71de20643c79a3e23e9e89294b2ba30cc397316a2644293b25e7188297d25e2ae4bc2986527a7791f16640c6390d2768985b84b8734ac9d89d24a2c28786191f40c28a4589d48c28c8310321e638428ef2ac29aa390f2d6094478ab162174cf10b16143c48d0325e2467195308331cd31ce05d21cb51f40fa31d1f07d18e87879a1a5f419d3f0c744c5d8a79ee35c1f482a660fa8193d07d1765ac5389b1627386d2468c851c3dae61dc44c478899ae4bc508e312e3bc9590b4ec5cd7d0ef1bc10a5d89929e23c4b89f9862cc718cf47c4cc959192e638c9788b2163dcb708f9de43c2dd471f428e9591915d44c6b86bad6232678e320a25c8f8b755cd5))))
(br 151
(k 0 0 0x0)
(br 204
(k 8 25 0xa695327a0b7274a3a3e34c1e61753d48c23d0b10b0a3a0a919250bb47c1f4670a513d2748596b15eb3a061c45084e93223e42c852ba04f93a679631ae2ec4286b15e55ca794d2ba43c73a322465ac9298e1cc959e638ca397315626c5d80e68295d2ce3e90f0ce1c8b9932256388a524a31c4fd0b14721e21e6395d2a68184c87790a508829a62321868790335ca306f13e16e336799461a4228ab0fa354ab8e71b45cd0d10f2ba1aea390b2de38c6782793d1c60e4458ab2bc51c87a560e63283f8af34c3ccbb12b10a4f49f8d318e264329de2b65345ad551475ccae871aa634c3286ba3248c3bd0f55c4fc5f54d24651cad90b47c5ac464d721e4145d92b1a62ac51d3f40d130ab142264b506f071354699472461443549928619c638e710b2d444ccf1430a243c6b90b28e2849d10513a42ca3839b024f81e8b510a4ac4e8d75bc55c534852ec48c508e7294f7)
(k 8 23 0x828d644c414f329a4ccab80f4695bd0528a57429e8fa9614d41513081a6634c5386728a959191f42684cc9d1aa19ca28ca25251cb392521a39c8504e8de14e459252667b84949d0fa5742683e88a28c328d5094214b501dc550ce214538fa16e518ba0d343c798698b33dc5b8699ae3bc7387ba3e226718494d31f41a48b11331c4ed031132fa40c9d0d353c10abea324c84e9951aa17442c8505d0946d040ca6895a9611e8282d14b22c9d1a438ca32ba0993dc5196a1342dc651031b46aaea0414771544154f1a43e8e31662744d90d18e24a818450ca28ca510f02e9a68590d0c318e8982e93e15473828c6b8e32262e96e1132142a9750d6a68ab0993544989d14a414a1))))))))
(br 30
(br 82
(br 88
(k 5 14 0x2cc71a3e16c8198625c1484f0de28cd310627c498e708a1242a85d)
(br 48
(k 7 22 0x2562ec35a76524898e30a61743289912e1e611e3b87f156508618e347c142458ab0a60e63b88f21c1dc4503e90f34c718f31865ac5b06994e8187b9661560fa598e31032ec2e95202e9764b9ce1ee0a121c859a639c22cbb0671ac7198e1ae46c719330778670de459e642c9186310b06535cab0d740c1164ec85a3e40cb31761de25cc30970e44792503f91640c4b84f51f21c22c310f723d8308734ca3)
(k 8 24 0x12620c818391ee494bb0548fe718450d72ac2a4b30671463dc1f90f0338d20ccbb0531f4908b322c19c1a48d93f24e1fc4587d1dcc308b29c1a43f98e1ee43c20cd716631c24c691164c84f92f2361cca99511ee0b49195f2760fc4c9ce16614c5188798e20c3f9471164f429e638d213222cd714e30c8f0ae9de52c9b95728e40c1a4d71e60e67b83e9461ee418bb01984f1a48b069194d3031c6708e27c6911e174a892121214c518aa1884587d12443821e698bb10ec0921062508458c30c627c638a3176564a2815292544878a905215497)))
(br 106
(br 84
(k 7 26 0x5843590d08544c685452aa4bc4f59532241424d750691dc1bc4509a05d05335caf1662126787729e42c174bb0ef38c4ad1f22c4291b27a1fc8792f2162ec9d91f29e174a39ee388458d720c2ac6104d25c24ca301bc7153cae84b2122140481905243842a420de2ac518a71b4574c08a3312564111332122881344991610e5394205d0c42695d05306b1bc188a21241c82914229c9f)
(k 8 29 0x6ba8e24c959612b2434ba93d1c44acb3097966878389e628e4787794e284af20a48420c5106f1943086d13213212f0c4429261fc3688b0cf25ca595924224250859a261de144898a112e57844c993dc3cc9e90b2264ec9f95925e212579566981ee459561ac368b32ec4ecab9271ae1b44589716647c509860af24c5d9591ee1fc368ba0ee1de33c938ab14e3dc1c47d0d25248b106132318b30da35cac8bb1090320044249328e024478a70522645090a174870578e20e2ae91921a414ba8870961b49083e86f14425c932b21949e85d27c57449c498e317334c7b8719de14c29caf16b4ac7d0af5e446d491421271f56107d51c1bd752324341ee194bc8a10de4c97528e664908af4f4a288788b13e4cc8292b28e434ba8bb27a35c550ba5641ae174a48a721e264959612a2464859451661888709b8724ec4598110e9090d214a3))
(br 130
(br 93
(k 3 5 0x3086515621c458a7)
(br 81
(k 7 16 0xb6778d31164c8719560f33bc459275ac0a68788331c3ccd705894e5e45590e0b6484188ca23e48cb08d727c23e3e85d0ce6187992318e27c55a0613e2c4af0a707d31c8187798621652cd30188ba6b83ea4225c329260e254959)
(k 8 32 0x14e20635c778e60b63f82d925144d30c73dc738e300c4735b4c30c72cc30c490c0843d815b4d31ee216bc86ba4a1a6d893d1a4990a733c264ab09921c24caf2b206208a4787d2a41c6638931562bc9f0390a20a26389a03123c6789f154008264478d2154b591927a1bc358af0a61348b08b132109210191325882a4695d41f4970311941de0ce639a65ac7186b0c722c798ab0972a41f4cf0819a65883186f30c610b10926941849910e1a6555092c248473851c99162684349ee1563cc7396d11e5485487d1324f89d98621235cad95729e30c99899322362699a528e10f5b4328d313248d791b15845892124c2c47b89a085a12b69030d622c3e93b15e39ca79550b68fa6796131c1a6d881ca4263454a4a2da4946188f29e34c638972c212e4caea0ab8929c65b4ba95219469092952a38b31ae30c6989756471)))
(br 46
(br 172
(k 4 8 0x1bc712da044538c3051554a88b1)
(br 181
(k 7 23 0xf32469e8e321644c28cef24e4c86916a2ecef1ae19c329210c225c378710d220c8989fa4e2d4c30b512e4f84f8d343c264499ce10a27c6d0d32c4062508852bc3cc4f9521032a41270ee51a561a4ab85b10334c9916619435c6d176132428af9ce3f83585aa062640d25493e43c309270e629c20cb307642c8d8f31862c46984c8a925ccf)
(k 8 24 0x2122ec538319860c25a8618d2508438bb2a4598508b534c214a309f1fc09715e998c320c27c7f2c4214cf06319e21c3f8971761dc5a89f0e20770fe4f88499e21438d552665484fa421426182cccf1e610867aa60721e6548a1176114388c3266738508bb19e44c4b89f0fe28c228af16a2cc32b72044284698a22c4c492612f27a3b8b122603f9ae698e718c25cf71253cc3dd8f06196a4f869a4607729c12cd70ca1cc3f8e31de518498d32cc3cc43cd31de39c7ba364fc779812860ecd311f29c2d92707743c3486713e0ee3f88f96a1944cc798733dc34c830ef186718e70d32cd2b01d8830c4148e31ce33c438671260ee598f70d21244b90a4c8518b508596a0b65185a8760be4287f12e0ce6b93208524c228c312e158518d61324f8e70c32ec2ccaf0851a42ec738f309315e979131ee25c51887312144a90a91b46f)))
(br 34
(br 90
(k 3 3 0x612461a499)
(br 172
(k 4 11 0x8b2a4a78c716629c4b8a32a239c618b1)
(br 146
(k 5 13 0x85a8e44c90973062434524f701248c379c9083302ca961)
(k 8 26 0x718b121e5cc132b6851962919216e454818a5224240c99242518c72120c22a838ade19c288652521b4578739529e81ac27a7a3483797360448d191a113295830b1224610e518dc9e629c4b90b0de29625cab14733c33c439527b830a9214e31c7393315e30c55884a560312649790914e2c49086924c1f4518da116166518c70d2b585196b35c23d4909925c2c4390b6b22378e61625543e8dcaba372c48918d210b63d8110f5ac5494953c18e49815e4992b0ab3dc58b1e48c7d1234f431c1f50f1e60a42494b2066048b09918412622cb13020243b94b27a48430ad6132348d70310d623c1ac6912e21c4f5231ce156308093024844847d2a41dc12c7d0ef0c631c5784f24c3084c89340c1f5811ae1a4d30d31264ac578ab0673bc818499c60fa24615e498e20e4379e61de618d71525184acab0e243c7385196235c3493d1b59509318e1bca392b1ce724129891a66043694915e5450d))))
(br 172
(k 5 17 0x5a548510da2d434c42ca91f44b81114e30c1081ae2ec9713e2a595484a48b110e24ca88a3)
(br 10
(k 8 27 0x4f84b80e52124c711c6aa9093622aa30858a8a1629e8589e6176348490690a2548b50b324ca79250fa3888f14e4845d8a936231c4f4a792516a72410849362348e70b330c2421c857a7a31c9490f1ceb08a1312428cc869aaa4c85ac990d2c08aa84c93e1624592127a2140a2579262ec5aaa222627c878bb2be4a4858f313d032044109093026444189f2a2134298a592f1f4215211622ec509262790d03e92b2641c853186424248a914211e2a9611c61c49093d2d611658adaca947)
(k 8 23 0x1ce2ac42427c28cc348c4b8fa246928558f7116508cf14b2c4a316227c30ca124a38c7392f1ae33c638bb1a52a547029ca35b463858aaa0a128c338722ec28ca90a91bc4bad628e6548197921248c929b12648c8184990d23282960a364490871116185231f44bb2a19473947176a88a58a90721a428d2343431c264f714222c51c690a134c86a920692842859521232a284698c75ac1b46f19e0de4389706d0e44ca7a0971061a56b0a148c6789f0ca1bc55026450a465ac338a712e132418c2554049910aa1f4b5))))))))
(br 170
(br 132
(br 130
(k 7 26 0x7793219c3d8d519e30c5b94725621c5389b13e0e4498398a2296518a11ae0a3264379231ee20c5587f0aa33c6a88f09a5bc3023b9a626c6105b8d30aa48c610e624c8b09f2bc1c6308d31ee1fc6786b9aa27c5583909f4845789325c5bcbb07d2a42a47b8c31de51cb98d725628471)
(k 8 26 0xa59133bcad94526659c9f94f19e1c64186ba4231c6986b8cf2927b9372e663ca5a2629c6396129e1dc4d8579ee55c9b8959a633c44c55caf19e5cc999c608a9094912b47d471471ee24c6188f99e14c5387b9a6226778a38931a65852b11f3553b2361ee15ebe8b30de226af87f18647c61d1b1de35d0f0d517d43c524cf1c62fa8f8b789f1561766a8a926e6b86384c9ae498638cf1f50b05d0330fe2bd1f23653c22667a1e2966b89d9de372908c782963db22624cc9472422ed1f29e4dd535ac44c3dc6b8ef242a3949057b022acb794f2ae654b595f29243d2b07b95644c7188b13230d1f09331c8d89590f10635d0b2dc1567185b8a31761c4548b98a61c63f8d33dc2850b1262642dcc30f74dc1f4548bb31d23))
(br 113
(br 137
(k 8 25 0x1372ce9795b0b647caf2961061f4970d51fc5086793b0a655d3323619e2d44b1321066986792526c13e8f9461322bc8b09293e60cb589b30e57427c8306713c5198e10648c258c713b2c64f9372367b8498ab1362041f44098e09e518a11321ecb70a693e4bc639210b6114c395d2c621cef05b94b4942c55d0de1840c44990a1463588115d12c4d8a11327989794724a31c5785d11626c428f71063547988f90e5d85a93312e20c9d88720616a7ba5617633c438b72361b4c3)
(br 133
(k 5 14 0x2d4458872ee57c5b8678b712f31d6332a4dc2d54f09f4ac47d3f08346c618d3)
(k 8 26 0xc08990f34cc698c72ea25cc4879a9e18e34c6105d0af11f33c832768195916b1333cd4d0519e6264698c72a6564559161bc4845786f1423bc738f729a48c2796a2365d8c309099e1ac9f9771e630c7393716e21caf879a763dc91947162928154b19510920e45789b1764dc368a11569093d27628c4c88b27c26428d6b0de2045a8f731e684a38d31562365d89f27630ca99234ac33d7d1ec4d8a109f2ec5b8c714634c7b83095656c2a45311f52c2043487d5ac3783dc8107d1563099914b2660c27b923312548bb4943dc27d235bc4ec156a6893276564a5879ad60fea7a3eb188f8610312a53f05daa64eca3a060614952f0548408aa8f8bb2de4bc8194b27e9583f8699021465095319e39c4f92f2065649184f8b312e1ec4d8a331c5789996b2460e4929a12b25482e9769088f93213e0c427c991232ac2646f2b213e264b70a913e798578a22ec5889230d05)))
(br 77
(k 8 27 0x2646985d0d621e4388b14666c4b8bb2b22bc5490510f176798a7a164841fcf70d34ac1326392321621c798a91ee2bd3710f13e598284f72c434cab08d9ee1145989f2d6264829333542bc7990b2b25bc87937125524408c71265b83698613e2ac3d92b15e214618539262b25a855ade2b624c9d8f308a8d84988d90e2cc214811e6236ae849ad62aca9162236174a993b29a20c799251624f482882ab64c9ce21e0a93cc8785b4eca488d98e1543f8549ce22c4b89291320c34cb110f2de4c834c378622dc4f87b1060441095120a2c42295e484cf)
(br 59
(br 135
(k 8 20 0x29263d814cc5345db0e32abb8c3a5e0c26a8c0a9e57412b1848123e3553b0b52de2ed6b06151c34c639031ce2dc41a4612b20a40c7d08720448cbb08746c33d0b0da1c428c991aacc8c7146c088b1a62ec4b9232ea04a5093d10e2c4e487125e264930671e634c428d711620c6a8b71762484d29c9993d20a2662e9470d620c27c6d12e40c27d6b0fa28c4bc930429ce40c5190b0b333cb506922c0af48d7d1161f55d2a44ac4ed5d2d651c4589d96a53c998678f31aa8d8959a60a7574b594f2ae4ac778d348d51)
(br 133
(k 6 19 0x3dca79ae2a45d8ab25e33c3dca712f0d740d2109f1a659879a6e2569f82a44316a4fc58a3e1ee53c204cf46c2a45a92648c34c5d9462dc35cc7)
(k 8 33 0x8d8b7534a999516b52c9294527e13f47dbb045574ac882a7615656c28cef2965645aa6607339d6f08d8bb12e5bcac88f16e56ce75cc46c830bb0d546c588af1de7b8b98a111e16a4988b15e5645b99714690873a8e32e46c2ec8dae691847cf34dc3dc39c9b8ef0ef3cd1b2ba1ce5aac20bb2bd4f03e9ce1462bc39cf73cc5a9662362de584b994f28e22c38976618c70a38af1ee798850fe2646389716a30c9088333c256798499472b65744296f3bc5d8831664dcd31231232ec9d8a2ae619ca792b0738b52edb30e72dd510a316639c53881176176548c31324f85d96b24a6b86793328e56c7982a4cf0bb3cc55853a5e56c63a3e18e24c6995126439d6108312f3cd1b14711f3cd2b11b4ec1e67396f2ae4149d8c318e34d2340c32a8185888a312308a90451b448d210a35753d)))
(br 41
(br 149
(k 7 20 0xb527c9329c6a96f1463bc21cd31ae53c64d33091a7a6186196e878b10ef1ee48d2112154c206829232764fc5b8c31eea384cc9794e2d4a392316224c3d89f29e5ac618b742c2bc7b9e61054cc5bd6b0ef57cbb93f21e1325b90327654c8585aa5e1de918559333dc79a260930b529eb5a5e43cb793f2663dd1b)
(k 8 21 0x20682aae51c4fcc327658444d2325e2465398112149428ec092342c4ec2765dcb59ae1aea3ac22649f95d25ecb8b310339c246ad913097a7a9d891b2e2ec5090b12f35c44cc32d687879a361f439cb52921e61ce5d83cd2f1ee20a7388784fa5e8196621e19eb19060cf46c929052463dc2cce74eca393f0b320631d2110f30c56c858f312f43c5a9a628e4bc81890a0a6b8978cf1561bc1c8679a64ec34c7b2460a12ed0b12f24c24cb710330c216a394d09f5aca993b2ba4bcd70c30bb3dc5b8d73cd135cc484c08af10e28e678b118e1034852f0a13dc3ccb30f72a65753b10555c6253f0f346c42cb70c748c52c9193b1862ece71333bc27a9190543d4f))
(br 23
(br 149
(k 8 23 0x2ecab1e68590306f43c4f8284539763cc8108a2164c91b0ef48c174508319322141d93d5ac5b821cd32c41c4589261421623895e18639c798992cc53ca38d32d62c2798699261de4f8599ce21e618992063e89796b1ce19c8d9050f63cc818b30870e23087d15654830c7110b4cc818b71ee2cc9789944c5ac2c4699ee1762a4438ab39c39c9f0972163cc4296e1766189920c4ec48cd31863cc859130c32ac8192f08535c5487b9660b62143e932518778438c343c85873a0634c4c96a1de1a64c8e712329a44c439952d42bc6991629a8d8f31333dc858578f72dc1bc5d85d15e27c228439521b47b88135c6b)
(k 8 19 0xcf1ee2dc5087995e1ee5d8c310f34c2dd2f0f74846385d90f35c47d230d739c3f8879de11b33c3193b1ae654458c340c2967988316e15420c970fe19e6992318628e638ef0d335c34cbd93f43d0505d40d1f1de3dc1850f0a20c28283088a069414a393b2063384c8d315e4ecd513b21636848d035444ec8f90b4bcac82e8d31ee2c45789213316b22cd095d47ca90c733217642c9d8b713e544baa662d6a98308852642656f099174368309868986195d07234c3dd330632843dd0b1aa124574b106153c5488594e1950b46d4853d))
(k 8 20 0x878f7152538269161a67783e9e62dc16c3cc7d2bc1667994610f1f4b503e94e4f843c7788b10e2d4599a628c99039cb34cc710f716a1184bca90a71ae698870871749185493e2667b86996a28c5b9421ae3cc4f87116628cc313325e1cc3884991b30c7b9231232d4bb04144d25e2645094e2dca58b10e73dc47c47d052162c4b08f716e5983dca73bc2dd1b53c2ec998b11561765391321628c458a39a628e246539ee2dc28c991861865a9061ae2d45cd3310f20a699490d340ca9887a5e16a73828d031de918699e625e39d1b0d31ae8585796b1ce5b8999473dc6b)))))))
(br 198
(br 130
(br 172
(k 5 13 0x81484144499c60de4e94f1ce548cc9860e22a84d042348204691e68c8204691743cca7)
(br 158
(k 8 23 0x2e65e4362b7a1e4ac4ad2f04a294ad8bcada1c6858a696727e55cad8a528e43ce49772dac593b17308b5e408a308555b4a394f54c0c430a320a921e19c616845e4ab8d325623e19c6115e4ec54a1214f13e2c45b96b5e42a8a5087af24c892040952684288623622a8c31324249fb2208a08fa1e44cbc90b24e4644cc49142a68c30c7204528251a4b6b322f629a4e85b56b1545ac45152c48ad927206204a5893a8e54cb5ac23dca70a733c598e30c24245b8c30bb294dc8990671de3dc264e333224ca30848c24b8a69a64ec2ec54aa6212b093f0a5081184349a12c22a835c5d942c4843ce719e2849d9d1372624d08b72c2578578991245d)
(br 151
(k 5 16 0x5392b27653c53d0b13626eb585da124fc5b54b24e2ae8191316f46447ca79c629ebe925)
(br 166
(k 8 26 0x2ec698998ce3cca10723dca78a31ce33c588aa0611547106106425669932079b022653b19e1468f8e715e228678879322e9990e7061071114b11244cc4c90f28e53c638e714f27c678af0c45f443cbe8cf1847398617613626434c3788a0546115e2840961bc5d8c26641ac490622685516f27c908998723920e4908e24e834c9904f9471a45084d2741c8350c31742a8b116b204388a20a10f328cab97b18e5bc408c2664184778ba1027b8e715e5b828422c388627241c99912e4849d0b7266408398de2c4232399320aa0c8998ba4980ee30a3e25c6991913231c6b9571273bc578e71ee42ccc92112653844c5d08f86b3cc8591321e26ccf05d4ac1a44086a1844b8c71460f322cab0e320c2047387121c5d83888127c33c578c71665bc27cbb24253814c8f12e1fc418348f622c539212d61ac388872742664f8a7284a9)
(k 8 19 0x30ea390f16f42c9f83393f30e9d8b593b1cc66cd3052a8e4dc9593f2421029d8712f22c4b78aa10b28e2a640d370f34fd251474643788c92530c1c509081a4a3cc8495355c2743dd47494b6909154b78a3a5624a22895aa61342ea4221639c778f329c56d0f033a5642d2758430c20453c610d218e7393b1763624249f0cf1c427cc3147465611624cc1462e9472f24c8a22d623e4ac672422de2de1c5251864241ac6113b1142944f061094134b116eb0869869174584b7885b36bc84c97509b1761cc3b88306a1c46914451c31c695dc23e4856d2faa989208b4ec4f8f724e51c2e89db0e424a9)))))
(br 166
(br 135
(br 186
(k 7 20 0x13a358a319c1845d1ee5cc7393b0672bca48d30872ec19cb10bb1a6409b70b3b92c98c705b86642c6795713e44c5889e986284738a4a76b786c40c52b3320849906a4ec008af0612841741914b5445244904c8ba134508d20d24e81ee408ba2a96a0b52cc39cc705d28c28d5115e0aa28cbb0921c434c798b3274510278991425ecc88bb2a21894f10e25c0c43487113e25c5d1620642ec52cb51a64099329272493)
(br 190
(k 6 14 0x1e65187b9ce4bc5d90b2e6b19ab3026644cb22256a588fa262c42a4598f3071644af0616540bab99a60baa489d)
(br 218
(k 7 19 0x362585830b73dca596725e779191ae59c9789932e0ba5393322616e13e8fa560ee50867936c784651f6443dc3dd3b13b44c978a12041f45196212b4bc4bcf32664ec4ad4b186644b58b139c1dcb38ada7635c8591f2262769594f0e451cd3)
(k 8 26 0x2264aca59616bc2ea36274579a313d55c69d9913361c698d394e38a236b9b062164f5790c70ee4ad6b03bc811745196a2564dc1753d2c260c4393e22658c9591b1a638abb90b59c24d4f0538a313a26cb72761165d858cb096e4ed2b1791c46990b0b721c2d44b93b1ae34c4d99e7b8b394f276704b99a52c2604bd94b2923dd470b718724ca38a927a4ad2f0a310213428c6112e4bc8c96254466410e7985113215e5b93b6b4d38d30a94ac2f27bac216e264958c32a21143894614f6653d2161ce2b69ea6615b44d6f0958898d356cb0840ace28c288288813dc22d4f6b51b07d1021a63084930e58846d5d1a61a6b78bb2162ba4d93d18f69cb392b16a97b2a19922639c8db8a4bc49d670994f49d8a4ae6604a597b2ba54591))))
(br 115
(k 6 22 0x3383497610a79a3254c9b93b1c6579470a95acba890ab21c69e88d98e1762a44f8ab16638ca993b2f27b94b16a28446cc326618e4c8604af2c431c71)
(br 133
(k 6 15 0x4db2e35c898f71a624e71861a42136998bea9e2968d88f8d729e5d893ac22d69e851d1312147c9791b1e62c47b9495cc5f4c393b28e5fc3e8e31ee4bd2b)
(br 164
(k 4 9 0x575732c654c678c330e6945d96f)
(br 137
(k 7 24 0x4bcf318e3ccaf2767b87999e24c62d1f2fa176ba8a59de34c4656b5cc978ef17634ccc97d1425642d48b2ae5d56309f51c24cbe8a98cf15d3cc2d5675cd791191514edb50f72d6958b99ae119276aeb4a1e628e7b9362969e86b8a309f3cc5d8b51a625623ebe9de618ab93d2ba2ae38cb39631a62d5731274644ecae97626c7b92f042aaebc8beb6ac882bc27ce31ae34d5d28e9b87b8e312b5f449ccf19924c38c27a3e1c64acef1474dd33)
(k 8 30 0x1ee4ac938b1146798851321c65744295731628cf30d2274308b52ec4c853a561465b81f44c946b596f24218b38d4b12e1c6a38cf47c0a30c45996b1164f4439e638c174b50852ec38c9d1624dcaf0a5a3e9d8718575730fe484c39630c252c3cc9d11f5ac58d2f26e284538972dc25c810539565d8a599e5bd1b08fae699828c4589f2ae564a39812e61ac9994b142798cf1624845a98613209f3dc16e8da3e979591161bcbc8a71665f4bb89da4249ca996b19e4dca398e2ae2bc31d1b34c1024cc959e6174538b51325bc4994f17677822cbd893a567996b0a252c4c8c32762ecd7))))))
(br 82
(br 172
(k 5 15 0x2a48999926e0de638d30aa0fa4e9491a47390d10e08458921)
(br 76
(k 6 16 0x17443c778ce40ca31ae05425e878d734c19d0d16f42c35c79aa6308189252ea1c49d03124c42cf704907431c23e1893a3e881)
(br 157
(k 8 22 0xec5d94f10222cd689794b18e338c21f41ac490e3136898779621c6102c09090fa1dc9585d3dc48438c6128c19b6855d4f44949313a1c52e6e49210e34f4e09912deba85ac5d8c70e238da121239ca785d2565d4999252a44ac9990910f56c5595d0ef4842ad1b584574c394b2da24c44d0d27a2c2b98c093a0e2d09375441ac3dd1b1094ac4f51f0f769429e859034841547392b2125d490aa208a484549262a626ca88799c67051305d5516cc46d6166c52d870ae9136b46b9254dc3dcb10611a60ac848730e239c5d8a103a0ec498a921c60c958b9b7230c3e8a92060e4149811621c60fa878c251b2a2de0d60ee1284513a2c4898ce3dc518490c713a5447d07d1762e8930812a589)
(k 8 27 0xb78e223c45aa653c338558ee2c450844d731841548990223e348899524cc5b58115146c47c7d07d5242928688b12b1f454879aae31c4fa961e646c4fa6e1e644c939811521e68fa8e1e634c3cc3393735c638ab40c3cc4950d206738a38a926626c9e96136266cae96b14f1f50f12712f52c638f726e4cc3e93f07d5aca781dac24f431ca914951c29d0f42c1f43cc558a721228d2f0d71741f89293318642435c478d318625d8305554c638e71c4c082ac71484508b124c1e62ac4ac8d90b2a66985b1c62ec6b8c2664655511624845b42857d2bac08810bb39c1d89310b2a487))))
(br 46
(br 76
(k 7 17 0x28e25ca98b6a161463f851afa55ca78b688fa8e18652d272d654cb50a32c4424d099136255ccc8934f42d6879a64645d48d9031a62768796d27aa8851d5121418438c7394721640c7796a4246b8429e62ea69869a7a978a492f0ef5b424a1a2e665c5a89721238d25)
(br 186
(k 7 25 0x1254ed6125e644d89792664f44ecc303219ea885106152428e43b12424908a894938a3dc129990324249083113430c710979512d640961212be8b71621274342dd1b2265841849da1e64444d990e342430c71147484be9420d20f7266298e32045a98912130c5b8b12fa34c51a160cf0512d49d8f30de0e4148a72a4a894956427c49)
(br 146
(k 6 14 0x14916342c7b84fa6e2261ae85a8e1865d8869ce13b52cb593323e4fc899533cc52cb9aee2261e685af22ae52d2f084ae6dc9613dc9b9031c62bc7387125e4fc6791f21244d7d)
(k 8 25 0x28c1427983396e4ec2dc3f1dc3895904f10e3e87f12e11429c508309a61543e8f707e408508f70fa136409ce0ee5789d8812d42125088f17634c30c8115e1c451046d61292714a884296e5644d87f30c39c8fb6a102b685d8b5092564a70e22963e8af12e2da1dea89090e25250d18c10a438f32164ecb593311f28c43cc30e25989d95916a54843855d2f3cc29c811474cc21cb50f314e2d55905d90ea9861a761465b9090fa49814e518ef1ce1fc610925643e9620630a2524a89b54ec8c92710e16abe8204552da30cf32b21e630c490714341245b4a92fa3493e34d2f29e1fcb089b0b546c8c9131ee2bc1c8711624f4ac9212122fa6d43106116a3483b89235c49c51d6d1ee4bca990b1ae2da799132a44f4a889ea5e0c28992104246c8512f1ee56454909434cf))))
(br 190
(k 8 29 0x20471ab229c999631368586b15e39cb995d2a25842eaa88a79528c8a5a4a4ac8190f212025214ac88144c16e129423062ba89ad608554cac9460b754c6110d26433c33c9f12630c699031e628c604810e2264524434c194630886b322928488fa96206465511b52b25cd1351c28ea895d23243cb7959216588c88a914f46439c612060921847b96f47c47d4b19543ca3838aea4ac3cc43d1918e232718409ee2c426cd30aa2d434c452262bd5110322638c958d242c12712556d9b25654ca88c2714ae8e2a1e2a6b78932b2a483890b4252f)
(br 186
(k 0 0 0x0)
(br 66
(k 5 14 0xb727a3590f066498b529e3dc35c87ade27a978991521f4ac981)
(br 214
(k 5 14 0x1c4349790321253d216264308b72b26045487d0d72ae46d25)
(k 8 30 0x12b54c9d840aa2424b792f24a1f45513d3dc155810588aab68491321095b48793b30221eb09510612643e937274549591210d426839c4d434564b50a79092ba33c5ac34c933cc55089a56a981e639a762aca4825c7d124188de18e3cc738c21022c42485791612663ac6102d28499ae15e348b502766b8e77155d26632a8192b10f5e44ed611e6624a908115e544a4869146868ca89327a524b785134a21e21e978f3256434cc9812923dc810fa4c89e87b8b59321f443d9509335c79ada8584c92b21e3cc1f49721652454c4ac7d216ca863b4a434b704d27a1ce408870de348b314e2dc618e28fa0346989714608412a325445a96d216154868b12425255908990f2124841a51f0aa4ec7b94f0615e4a8a7a1f4ac93721a4e82bcf329662454885b2a9288a21e5244c91f2561f4c0847c991521324d92b21a2043dd3d162b691924249547)))))))))
(br 168
(k 0 0 0x0)
(br 88
(k 8 35 0x2acab869ab643429b024bc8c9a5184738af126a695914a4841285198114a1024ec928aa5646786f28e34cf70d62945b9572061ec518c325c5389b126144438908fa1027990f04a20c4c83e83d91f16e19c9591623e4b89b0698b64c8e71810a329e698971ce19c5b87994a144770f71230a25bc8d90d10e174528ee2dc73aae0a39ee43c3d92e47c8114710f29d031840ee24c5188b02a5b4258a713621c41a42604af0d3284210578ab232a68972fa094ac8f76643687f)
(br 16
(br 48
(br 115
(k 7 25 0x538c329caf8532ec8284516b1664b85a9321549f9470b533c26443c7b9052064b84b976338408bb2ac26cf309735c12e26c8110a4184d8b50bb214690cf13612e438f621e5b83dc869230ba094bb2943dc678c3156388a68a228a5347d0e313651c818970872ec3585da4a1f4c7)
(br 129
(k 6 16 0x21e4b9ae214bd8a3a3e29ea9913079af65d8294bb0a220ca98ba27e5185d8d34bc50c9290b0fa4ecc709713a678518519864bc6783b93a174348c7176238174cf2d422c3cc9948c33cab)
(br 143
(k 8 22 0x16a878ef0b312f51ce324a5f409d524b73dc25c4195610e38d5d0f735c2942ac7196e3bca390f12b35c464c328c6e42564ec85b725189d29a6243d833916204684852ea1a53d1491aaae97528e166b589d28c5392317d214678c30ba494a694f31229a146b695d1aa0942e90f23244d81102798204851aa0942385d0a71dc0927b8e304a174a50a720c174798c61aa5984ec9e94d214a307bb62388559de1565a83b8872742897609193222d6313a0fc4b8a714a5bc28c91a1e3bc858529ae51cc7)
(br 157
(k 8 20 0xfa19e4e8b50812ac4c8174aead651c5346331235c2aca391921629a8990d204128c48c74f45354924a428ae83496b18e51c678971954854d36a35cc494913421e31d612da575230698bb0cc129130ba1364e8992942943782d0ba2141a4ab24a1f42ac528be2ea2952f08518e6784d684f321e28e7b8baad64cc4cd3d16f42469d1916f53c5bd2305d94a43d5d11c4b85d0d220c5a863a8e30c678852c2128458ef1a620c4b87119e26442887a7a6a80a8a219e30ca38ab1f42744c9751aa6550d0d70bb3cc9788349446c51c871e6236618ab2164bd4d16f2b653c998b785d3dc604999b957442d6d13351d491dc1ae878f70a51dc3dc7983b264288ef08318c30ce30a51f435c2595610e42c798e315618c584ef3543ccb30511ee2d47996f33c35c1f4a310a1ec1ec8331c5b)
(k 8 18 0x718ce1f4f31ee31c288830e333c1c4d50ba35c4b84b9561de618618ab17625c4e9a627a3543552f24627a6994721a494604b5919242a684f595624534c705990e2e90a31c67a1e30c34d4710938ca9825a1621e57d4b12f12533c618b710e2ac2290608342c13a95a1e828214d31862ac2f8830d31861a6928ee6b88294d2ba4bc8d9e62f619c1a54f21a24a4297612b4142ed2f10a14a12c870f33dc1c8cf09416e4b8a51754917514d484214872d435c638c30f63cc3e84296e2567785d95638c2151b10d294a3)))))
(br 132
(k 8 25 0x5128c5750f1aec88a7256494b689928e6240549f94f10a51c9d0852da47cae8f715610a6998955c09743c719a108558d5d4ec22c4f8c710e2dca385d12e694ca8a31322748684eafac0852aea2ba2684e8850ca174b6849132704ba9a131222d451731a60a2228a33020e22e84f1232fa53c858e324a5d51f07115652827932498354e31de34c850932946baba6c42e85d89f49421432a7a07235d7903297316e2a88b5d447d6d08514aa285db0226c28957049264638620429de35c9296d19e26c4f8622641aa429251ae2ecd311606f0c4a38bb1167b88712e31c5f49d04eafa829750992954903592b2c213c2acf714e26c8513a28c828498ba49c2acbb0d521c3d8124312dc13a1c9de0924f83e8a213a2295e01ed7d06255c655b49d90d0aa5d42287d2d438c698d708d8b51a643c5d30c1f92932a4145589318e0b424c550a227c4585a932274a1)
(br 144
(br 66
(k 6 21 0x1131c631c5b93d2c23bc8d9230b719e3bc4b8a308b46cd51ce18658c3915d53c48c7794e23e1aeaca161f45a85d8a31745852510b0bb5354701ca9a24c5b8d52164bcd0a560ba56503)
(br 107
(k 6 20 0x13a3dc698bb09229e11640838a664bca5125684124a707130c2ec4149722613c6f07151c25cd516e0a51c4a32b21432ba54c8194a2dc2051f2de53415440926355b915d156268528ba2bc73887)
(br 93
(k 5 17 0x1132164f89d097294ad8e720613a3189b0b524c8285a90e0f7204ab15e22c518d5)
(br 62
(k 6 15 0x5a8f718e28c578e707216ab68bf94b1ee34c4909f5e439c49d635745345293a21654c4bd4327653cb0a0612e1ced2a8e10327c5a8ab18634c7196349453559)
(k 8 27 0x25c1743389333c438a718e5a87112e1ee7785388a34c4f4604b551c8107228c1285b43927431ca395d2c61744389b15634c0c82518629c5a89a0a516e4585a8ab16e498d50f71745389b05327413e4e946188af02a9020b551c9724630c5388713646c579ce24a29a5a83123613e7b8a39a614719c8b16e13422c711462bc29c1bc712741284b9aa17527d590b18a527c9d86b2b221c518af04aae8960971745b86b09a0943884993a12e7b8a71860c46a84994626c24c534b50622945b8a328649c7b8e72b2418a588996a30c8d9031a628c58ca394a1344d8ce12e51c7387121c57b6e09f0ab25c7787b2d45b84d1362743dc8d88b1563887794a28e2ea4f88b26e49c8289b14a2ac38a061de5182d4528310de419a61752d48d8c313621c419ce2bd9b0970b51a649c818ce3543d8b73aa1c4128af1460450e49d09d4f40f720497134097604816e430da14ac0e422c4194a3547395909a2bc49)))))
(br 75
(k 7 29 0x9f0bb2ac428631260a63283710e29c6182996a125810d628c06514c8c8ab1261ac438a315e30c24b025b89909a0c88b14a022c6514d0ab1261ee4f8b722c2290b0b61dc4f10e10a1b8a71860aa3dc7390b206584b696a408535ad0a434c8294a125810811ec3dc9293308344c2184d1544d8192da34c4290215c148a506e30c538870ee124331461ac0104a0e44e871)
(br 0
(br 12
(k 5 15 0xab0ee5d41b8870d629c810ca2d45184d07227438851)
(br 50
(k 7 30 0x2d48516e2ec6041a6c8a7654c575ad604f7085584a296d0675d4598c094a302498b708b4f413cc708a16a618618d6126978c8975236276c094e0b7214d690e56409e45a0a408278e210a1c8490310941c4498b714a4e8618a206214c5a88718e22ca3)
(k 8 35 0x418d212f13c7b8b706a0b44f8624143d84505daba40c4d8c72c209f494418cf19c898471660ec6a8d309a2dc2291626d8118629c09f3dc5514239c538852d414d19c388664980bb495052bac0a92514b68154b51a638c9589b24a9781886388502848b27cbb1542ec9304f976e48a71865b5ad02ac6389e3cc3d8b31542d5271254142d82a9a626c6a87118629c15aea17631c298a74f48104d0aa1c43d90508a12811c559021496c4a71420943b82a8721ec5b8268ce142e490505a14c2289f1ac1426991904e31c5b96128a4941a8b521c0e41a4389253dc9790539221c3d84514e578a3085016c690c48b16a1ec418392742d651dad2ea4943385314e2d42682d20a1144f89203dc8108a09419c776044986b16e458c314e1c44e8871465295904f8d212451)))
(br 69
(k 8 27 0x40c6390b24619e698ef2bea58a70852927b88182e63c214a5a260568f87b95e10a4ad271051032756d0a490a2e6a590314a27cbaaba13e2948289d1861eea18408d62bc6a8932ec2844091f24e264428b9a2607e578b711324c8189e1e61532dca19470a731c339ee57421e7b9191266986b8d31de494ba8c70af5151301993a13cb68af414214638a109450c51ca58cf34c638931195741a4538452bc0714f1132750304f8d51e62bc358aa1aa428c30ef24c4e976c08338cf0651362745087d04a2bd132062ba534852d444c47c4293a12647cbb2f213a81852aba0e269a7a0e226411c4c90a51862564439c9)
(br 78
(k 8 29 0x21432926214690f7604618a50f71bc52c710855bc19e97a061eea384ac8544c1f49f11f4f42d5751034141863ea4e1866b8378a515e524358990a1932c08930aa114830931065d82064c86f16e2d8388aa4ec5783889e49c428c31362d4a30c433818627c5b82d6c44c89b0d613c3116a19c248325643d9c90a684915e494a284b1f44d82489e19c3d84d0b60921263e90f21a1342d89b1ac19c692464f413c6f07d0d61bc4d8d70922067989396e13c311761c45108528419487)
(br 228
(k 6 22 0x2e85509231c1913e1025a90524a1bc5b8af14620628c6994b16a43c438a704a214338fa20a509a114ac093d2b20e434871)
(br 82
(k 5 21 0x6f13e26c671aa1a43885d0ee5d86b01a0942289306f28c618a71321ec4387d)
(br 172
(k 0 0 0x0)
(br 67
(k 4 7 0x2e96a16c8287d136408a1)
(br 61
(k 0 0 0x0)
(br 36
(k 5 18 0x6b45a82518e2cc3293229c168450ce154828af13e17414d214991f45b8bb)
(br 18
(k 5 25 0x7b906be8ae96a6049293d214518d709333c5b8bb0ba28424caf0b61889f05a4143e8450aa10a38851)
(k 8 29 0x2263384296a10235899a0a31c538b708a1f42685107393e2ac2e8508898a1113142498ce40cb51aa1423893d16e1021425a93d31c2189b0d60ab19e464919a638cc794923e2ecc08b3025e69a1e49c3383716ad893625e7784da260b56c4e71ee1022ac6f0a494b21655c598772263dcd31ae14e509aa13d29cc716e4281b12ec6b86315638c6a8aa20c1ae899262dc8118634c228378b526c8184089e29c358b606b24c898fa014d2527cbb414310c706f1ae3544992f1e627c41b220b418e1ee2690a40c168ce019134918d61f40492527a514b69750ca144389052640fa28a534a49790e24cc5a8cf15659c7b961302494850c4604692ea41410c498a226c2295e0ba10a4ac7d0852ac2b85f0a620c49c9f08616c3384f0e2114638d717640db10f718e2888194e0ab0e2d89861880d16a26c214c092f20635c9e89b1ee2bc288a70ce0d44185305a31c55942264a3)))))))))))))))
(br 172
(k 3 3 0x6b12611e2687d)
(br 166
(k 8 25 0x539ee2ac619c9147232699ad1e620c1c8638d321421cbb1460972dc7d27a3099119e698a716e30c5595d09995d2dcaf0c21565d8c890528c34d9519120ad28c094f2840493d2ea188308ae88b13225c7d27a0ee38c508690c2464958c0a1a51cb793d29e42ad60699322ac214af1762843127a21c518190552661341f48f27a53c0887b12e21c39664214539ad09f14eae84291653c1f50502230c4c8872ea724930310258921848513e51c518290aa1f4b50c89327245a88a10a90851c8587b96e13c34cc311f1f43bcbb0bb10a3492f23211b2ece715712e678c20973dc5d9751545d469a4224c4f9913322bc5d0b328e2dc638f31060b720ca308a09a5584f1ae27c4985515e0ee694299952564140bc478499061ec24c9f0d214d8110e156309191323e8309760041f4878770d34146b9190a6114738f729e21c5d84d0ba4f4618996641745acaf18e13c348bb12451)
(br 149
(k 6 27 0x9d8b594728d4925e6f4624a390b284a992325213b624d693334a6f4558a1184188551767254939a0a457a0a6e41ae14c12e4ca0a6f4559c92964bcdca922d4c4a12292d89a10692a4cc852b2a4848687d)
(br 140
(k 6 30 0x5147c2786f126655b119e124c08af21e27ce4834952ae9913424a42a9ad1aa12f574a520a4ec3e8b5312174a3921)
(br 144
(k 4 13 0x2f22ecd526e27cd2999322414929750ba6044eca5)
(br 82
(k 6 16 0xba94f1a64bcd290d24a0254ec8697507d4bc6c5235749e8439791140943e89738c0a8508ba3083bc6108a1747181112620c4fa12074156548299a60faa383b9ae27c654c71c65d429e3e9062ec23c9303a28431)
(br 174
(k 8 27 0x29697a9e094898d71e65257d34272451891a7a6049d817b2a08f12628c5b8a11ae1894932a724d08124286788a0f72149917d27a4ecca90325e7180aa1893d214228a91dc4382290f14428640c868876c4a7829c0957d212979032a6bc891b4a0a74bdc90b760422d7532a4f448c452762a46105389193244c0495308abe9951762a4508e313e5a821e3093254c4f8bb0724ec978a91420c27189a1c6604a484529e2dc4b8870ab214a993b27a36847c499292466a9b9342694145992a66547d)
(k 8 21 0x24e2657d05317434c4c98635422812a7a27a114beb6209a0084f4f72fa248d88aa1333dc9e8d314e6846a957392428368d50ba25e27650a3e1aa8691b08a4f50910f16f2145094b1761544f9572c6054b503134a144999090da548c082e8ee0742984908a38ce49b125e2d5251432063e84cb320849c642d7d16a4143eb221420851462e8151165f4698451aa372918b5184e49992121f454b1215315e5ac7989f2ea2ed7910a064c8909022624214610da56d95))))))))))))))))
(br 107
(br 78
(br 82
(br 56
(k 8 19 0x4ed33049a6626430cbf0c4928a293b2a62ed4f049a06a38a788faf67984ed0f2da495290c329e28c4cc1b0d67784653325247c4c92d28e2fc34d4f11f49c4712921e44d2f04caf65cc5495f0ee10f30d912c24a44ad3b23e0d644d3340c5988f2a22565f87f05343c949732661e69389da5e2a48fa9e2765da1628a5441069d9862648c94f43430c798819062cc47c7f28e0fc3cd290c328c30c3711929e2a4ef27c2eca586b1462cc3086724a44c2ed2b0ae33e8584ca6e0971bc4ca6627cf7)
(br 134
(k 5 15 0x57c61a264bc9294f4ec694f715120cc88d681d2646953325210a4389984a10aa2919)
(br 8
(k 6 16 0x5943cc7414999130b23dc5d8d23cc7286228c339190d612629e458188f6264518a786611c16845a0630883)
(br 24
(k 8 20 0x9e3b9e65245b0de20c14c5504f0841a44504f264548818c21e6328328428c220c9092513e518968a354428c4788985b08b5649689f1dc0b8898de2c88789aa0a44d3710b1a65ac4f51321e9789b8bb256194f709f0378f321e49d0553c5d81ec10a0a8192d1131162dc9992d21e29e978ee23e3f83bc8f96f4141ec7f12623c5da421865180ca0b40b48d1dc590830e42f8550491ec1ecbb0fe2a422b2210628c3284914e27c3787f1522ec469ee0a60c31bc238d32922ec6914f1845185ba260aac889f634330771a62064186513e1fc958b709928c938a917630cbf10f03330c128bf0ee0b45b8a32664a4e5)
(k 8 27 0x2fd0323ea791313d11c28cf70f70ee7985b87b1e63dd0b0a32069988993b44d7b16e21e8585990f55c948a729229293877042a7a97889a3e1465d88591e10f5ac7b10b4ac11c3586f1de0ccc31e610e818a990f09929234d0b0ae09e5d95f24e2165b881a3e1a677823d0530c5984288f24e21d2f0b310334c4988f0b6798a3a66a7810882ae25149289293344c9689da1e25e1dc42a162267283391923c4ec9292d10a515373dc1a68592d24e43c53d0325612eb58499ee13c338b71462ec728c32fc611030ee1164792914f21ca919520a26abab220d22dc29c7b16620c618871464f88d)))))
(br 130
(br 97
(br 133
(k 7 21 0x29e265272122eaa593d2e253441977252206a49212262fa2e25f8b594d52c9e9292124851f11f2ec6444f98e24eb3824d4f4eca185985993220c2d84f2f62d6429612ce2d65093b07f10e818938ad22c348c707116e47a1e0de2b231c690ad22c5989f17e2655f)
(k 8 22 0x4c93b2926c4248912ea534879791de4994f2e257c37a7a2264f4a1302302284a4a1204d43cd08ef2925f4339090361c4a790a0622ed591574649092507110a9389297317e484ac9e61a14f49393f29e4d50310309643c7986f1065d4a188791924254c459263bc9494933c524c0921142214b713f1ec7996b08b534878b35d46645f96f57c5d85654f52c6653d0a311656c9f8b710a534a595f5244d49ea52119564c70a4a06a981275ad914aca59de14f2b287a760ad40c52cef27c5ac83039a561c43f88790322c4287b06125c2597927a2e6ad95310627a7989da9627c9902889f194348990312fca58ad032ad62ec9d94b15a25c5fabe8989e8bf0bf56c9090f13d52c5d8830b1a1e9d8a79a72b428ca58961328c81f8de27c778b711d1f))
(br 103
(k 7 27 0x42c8595f2a624d1f10e13c9b8bf22cd08830fe5bc9789716b43ca1812d5914b2169a8bf99914c1856f16b4f4a2825a320e68782cc3929c565a108faeaa3a060bea965bca392f15a9293f252a4822d1f2a620c9296f10352c49d0f26e4bd57097059a3e24ca4916378979de3dc4fca5a2617b09e5fc4394325e858f72ec1bc5ad1316e24d0905984a4645686f0d22447b8f309e1dcaf)
(br 93
(k 0 0 0x0)
(br 158
(k 7 21 0x9942cc48a315e3cc9f9452864acb09712b20af234b70bca4e5149f8b72865388494217947c6394511f22c6110b23ea78879a62f64c9ad31e49c948f721e0c457967332bc9592c229c8489f256ab8a5a761e619955cb7a3e59c9f92721e4acc495b08b42c9d846ab258503)
(br 173
(k 6 21 0x25e206a38b3276a490317e43ca29991455acd297114228a848bd98e644908df8a1336938a194e8588191328c2923026996142d291133bc4ac27655d4f34c518b310313cc88a73cc42cf7)
(br 91
(k 6 17 0x29e4fd7510a284498af132494a79453cc534498af2b25849294624a3d895a9614652d4729225269869ade1a64ac878878c22de428a58ac8bf34c1cad62c29298714f49c49ca702c92684869a422850b)
(k 8 34 0x1ee14527c93a160a98d3264c69212a65356f2c25f497a9e57cac895a4e214a3a162bc514a69a115e5849597d2b27b8a314c40c29231d0b2c6634be95f2a65cc5310a534a392527e28c8c92715e4ed6b10347c11a24d0b69428e4c92555c206a78a31eeb88a10d33bc23eb5a2628e27cb895916657c9796129e514a190f0933dc90af218d3025f43095715e214992c25c4a19452523bc7b857d7d2269588994684849824d4b494959470ce25c5086f14649c579192264fcbc84986f1328f8a7aae0934948f88c9327b81a493484f30b318e2de2c8652322b44f83791a424234910ce0d2ac9211425382fc8c8ad2564c8910699264fc6395725210b24cab8730de5f97d2b263c77a9e10f42ca997931e4648f9ee24a51856493145264f304c84ba163cd4f14644c40c4995f2e256437a4a13e4691613e538a4a124845090e1251dc39)))))))
(br 114
(k 7 22 0x4b93b0289264989710a0e4c30691140c324c5110ac884fa4a0de2bc1b09f15e9a8518a90c22157b0e6898999832be1bc9da520c32be899532529392f006295a9a6193515e284ac92f2dc4d411d130e6564a389f16e2149092f1424dc87045a5244cd311346421c43d3b13551c9289aa3e54d030930e653c2146f2ec4ecf7)
(br 146
(k 8 26 0x4990325210e6784f07334c978a3099434c392717623e44ca297111a34c948af1765f89d90323e798a58ab9590de3ccb5b2a4d494ac22862965648189aa92664ce94531a5c50b266a782fd47216284a491f05f91a1942291f1e6ac9ee20615c5790d2764cc5654f31a484c089928a9b8498a5a6a2964ed0b26e484bc9712923dc4282531a5688f88d4244dc4d5030775649f8a289f2bc9792912142427c9f9031764d49b97f13742ca5a3e23e7b88190b2b2a48c09490e22d6b09432e2206a297e57d0b2a610eac881ace302949470bf4fc9b92f11f4244288592f284998f715ea7afa16e5652d)
(br 162
(k 8 34 0x8585b92f43cb982cafa1545794914217142d033420e22fd9505149c5cd0d03515e55c4ad03176285352321229e849c312660933cc99aea46424e799221226794910e19e21679a060ca38840c9104b1449914f2848d1324d47b98716b3ccbc9b119e4bcaf94d0de55ca48af25a26a33d27030afa1a82890e6557514213238896a1a0f31445d90322648887b9225e2644bd271764cc94a9e1088985cd331424687225e2849694e085881a2621c24ca30932fc9e85999e3bc799a15d4535192be54c948439574d42d839194c3046922848b88a58abae643c8192909792685b2a5b4939191142fa8483908d04a5330b25445f58126a25d731de3cc1890b10e498958bb19e3cca7828a162a41888d40c538391941550d0878a20b2898550391b42347724e4344525a46425089a7a12b04243c7b93230c6b0b713c2a54703f4244247114225696887a1a49c4bca30715f41848723253485)
(br 153
(k 0 0 0x0)
(br 132
(k 0 0 0x0)
(br 154
(br 18
(k 6 33 0x1645d4a88931949e94918e4bc69832a562a294827a1e49c0c87f0f62bc4686d0d21249914f7240c4290691545d8a24349081894e1c40a4c31420d4cc8a9)
(br 34
(k 7 23 0x4f4be92742c898692c21131de51c9b92f544939a5332724948c3042bc8a90bdaf2308584c3216544a697d3422bc36a422de2a4af8a326e538cc951042d4f2b4378a21a42a88d14f1645846143c22c126458e61ec9912e33ca78c89063123b86d11a72437aa229c6189e8422a4cc8a494d0c56b0cc8a92dc4b94b2766942b4c329a6f48188d2421655901cd911650d)
(br 42
(k 5 12 0x40c7994b2522ec5354f10333c279164bc27d2111f28c48439)
(k 8 30 0x21605db2a40c8d22c978a310e11a50819071124cc8a9053d511642d14e4841c4392921510e46108b04597e6789f2264845392224244cbe8bf30c18561040c911a628c9d8ef29e4c92f16b4ac5d92902c881922b593b0cf56c54d592de29eb1849a160dc9b95f47c0b21f85229eab824cbc9220a50f0492f25b8226798710f613c5d93b03633c8b0c426443d1f176564164291134ecab84ca062525196168c29e28c0ce4990e4c8258361fc3887b1271bc2164c93e2dc0e24c91a07e14845862c3822c4d0e233c258830f64a48584930c5484c94e06229c390879bd264938a30625f4ce9a530214b42c87842c9ea0634ca593b2863bc7992b13d20639932ba89794e2a21c81cac23022fa17969d75264b0a2630827ca74846508fa9e29c4984fa0630c4c90f3322a4388d205909f40caf82f1523cc1a93b22c1b86f09259c638a20e22792f062584ac8ca0e627d1317628c5386905a0e416428b2a484ad))))
(k 0 0 0x0)))))))))
(br 148
(br 133
(k 8 22 0x13222c2645c461256698a707331c04c8ba4b84c94a7b84d11a087604d318e50863c9a96b264638320933dca913554429e2fd7330c126514f74cc4cc53d4b17650c9a9054946042fcd330621c938770b6ae65843b98f21e7b8ad25e5c499b3a018899174b392f514458d31452341a4bf26a29e34c508a794a8292e494619332c64d4459271761ac4392f17e3b87baa21766a8308529163dcc70928a256a920d62fc7b9510ca142978d527a2a46d034292b1a24c9a9372bea5987135544b8853ada4bc53d3d4ec5b40b724c698f7514b3851473176828c715a1b57342407b2ec8b17e5bc5486aa120c26189e8da07a4c825d4b4951f)
(br 135
(k 8 23 0x2a25d94a39c1b45d94e186a28498bb4cc2b50902946387330ca489995a4986d0ba7284695e15e2eca90c70ca56c7393315e4c828c5854f27a2842e9914ec9986b11a1b4414bb0e62bcd30618c21ccaf95711e1dc4b8550e2234368829761bc579aa29656c30d2b59c2b4a597e176176458a32667b821c991468495112e57ca687b296524548a54ac5d8e51ce4ecae9794bc34c24c2b4a314934c7ba561dc468af2b6354508a91663f8146399261b4a4851a3e1265f84f25e57428d4b24e266548999ce2bcb70bb166514cf)
(k 8 31 0x20a1de27e8289e95214a4147794620c930d5524508414f347c34c4bca92bc47d2711f39c55c4ccaf51434cc711f1fc2a49999e095a3e829451aa53cbb14921a9a84142bc82a92514569613cd250a528a194739b511a4d42c8ad54439c8f99515a2343693724a354998af24e84852895863d2b0fea28a992f2fa3cd2b29e5e4994142a8b315a234868d526e0e62b8a90cf29699926494414a10499a64ccaf94710e27c9b8f32322cc9294649c4643cd0547c17482a9225e63855892a0a578156958a11528486994a5d8a495d2e2194558ad2c24f4a395126634c9591f4ecf711f256294e5)))
(br 158
(br 123
(k 8 29 0xb982ba49a2643da12f24ac938bca5e266a689588fa1e53885b4a13b25e55c8f8ad2f249aea34272889a8a216a7854da146434d2d09d93f21e21c428a12be184459562cc3b8a117e31c3f89339eab9af1a612699a261164f8a725649c978a992f42c4854f1534b44bc3cd3323e61ca7899af629c5da32528af869a9e42cbca0a08b44c3553b14e4b49790b24e53c3951909121653ccca0aac849895953415090a98bb0c26bcb8aba2ba4989daaa58ca893f173564678a729a43c968a2a4e21682885a5e15754c9f92723e5352110b53c2b24bcbaaba47d191532ae24ca692d24e4bc82a1222647c54d0b4ad8f12b12753c8c8848cf1aa2bc958a31766e4c7a264ed47)
(br 103
(k 8 24 0x21624c2a88312e2ac908ef15e15943c7393b23e54c4b50b2ae0ba8182ea8a22d3311f2ecb396f2149f95725a1548785ba5e51c45854d1f42c47d7524e84881a6a2c649ca596f27e55c9689328a50c8c93308b40c7792f53c266116858b713e23c3995213b4cc930d54649788190e2b43d8971060845594e23222cad9e60660ca5698610a51c499350ba164458512640620a390a57a1226443a26204a7849a061569a855a324848588c8af242264af93322c44c6a85d132088189062427982e92e30c1088a2d647c7994f10329c4087992e43c5acab2b652ca190b05130d05)
(br 93
(br 167
(k 5 14 0x1192b28794716b47caa9ce4d47295f29a3552110f49c57c879531bb47d0b28a23e978879de14a5f909)
(k 8 27 0x43c73882942244829356f4a682d0a235443ca31872043559512d2b4c32a60d6458859564846f519085b7a4848ca665749d822dd311f30cc792f2768988988f845a1e4b4b194b24246444cd52ba61845887986534b191920a234ab8ef13539caaa761ce30d9525e30e414a592f32a1aa9aa162163bd6b18e15730c858af2de4bc7390554c654baa66c88174c30c24848596b2ce49c57899a3e25aa38239165743488291a81844c8d28617499846a1651c51d2d29a0ba878af13339d0904709226626629d3b0c654c44c2a91640c6c5050c4a512d2b218621eb086394e58c858a34ec8c89da6621e4654d0c60c322c8c90b41442c8193b232b3861a4221653457896a1e28c81a4e1aa8f9450c32bea984aca72ae60c5794329a2049da8e24e18681ad613302d30ca52ea554548a329a514578513bc2850911f2ac514848d54bd7b))
(br 83
(k 8 27 0xc394224c7395712e87a564649694725e2bc15e3d9e61e6458958b621e35831a660a30d54ac97a1e166999671053bc4595d0999aa8c8969ce5844fa7613b4648293f28e284c713b0c65ac9392f2a44ac508972ba53c578f326603b5bc9588311625d3b34c25e878b323e58cbb94d266848878329a64ac4796134e2b479ab62762a4aa8b714a31c6995b2564d45554748413330c82a764fc9a8618c747c0f6c1a4e4844ec9f1e634ead8ac94739c5bca3ad622c27cad93b584a2a0620a5586992d206174a79430c74842dca912d35443d3312d49c25e42a124150b)
(br 87
(k 6 21 0x2dc1322448193347c4ed191034841eca321256ca38b70b339c69889a5623e4ec6a9e64991f424089210d21bc2985f1060cc5f92d25e464698511e639c4588d2ac27ca1)
(br 133
(k 6 15 0x31d214b430c58d2f2424990312d20693830c24c9931cba86107b2951f14a4d4b1a3e40caf9452ce4ad530a914b24d4f09f206b0869cc34ec4b49d8934cc21e4c91314249cc793b23e2b42a89f11f2ac9112d0862acd5)
(k 8 36 0x27e15320a31c9313e57c9d8673323551f16e4242a49f8472ae2969086f212184de88d27e51c4b85d266498910e62a4568b713e354cca3e89810513281aa621cba8c716e354b194d2be4249d814aa598621c6a8611421cc5bc2ee99862132428a5a12284d097524c52dab1c531d131066651f3362cca304584caa6584cc8530f6574848a12ee27c5b86f11e30c47cef44c9684ca06266a795729a51d7b14b2de3544c94d15266cbc86f2121cc9f94f2f611369c599a14cc4ec638f61869a9571332dccc851ac20a54cc4698f20a1ec4393540c44d5f43c14b4cc9339c4ec6192d56c28d2f10926640ccca4e296a18a689d94d2be55c8494725e54c57d332d6152738ef47c89a562a64fc47d5720a17c5f88f25a4649794325620cbd8ef2ac10a879a620a23e8c85322652cab86f29e79945)))))))
(br 168
(br 48
(br 54
(k 6 15 0x1466a9ee1aa5d8451bcba8bb21a5ac8c9565143dc2514f39c5b847ca31fc638858b2156728485030f743c4ad0b10b26ab3884895a169790d1451ca8c89d94728a4348196b4b4a7)
(br 134
(k 4 11 0x9a9131ee574b68bf2324b43549128a122ba98d)
(br 57
(k 5 16 0x1dcd53dc2c8d31764841a84d32a0e42288131a31caa8e5)
(br 123
(k 6 15 0x4b4859aa27644c6aa5e524af8bb42c2654715f5143d1573724b48f9ad1642126aaa623e2284d2aa2aa256968958994248791928a42842ca517d5d4d095509335447c9d9492ae53cf319e34c250ab13344ce5)
(k 8 21 0x438a7a3e43c5582fd4f16f194878c725a8588fa262120f4a29552265181ca5d4beb4e8c90325643c8990b4cc4ec51c9d935186438bf0a223cbb10b10a5145d8429462acc681288a4641569a9ca0f4ca831c4b4bb19f4848719526a4644cce51ac1e6a7a5e0933bca30a314e1894a0de10342c992aa0f4bf5ec23e4cc8586f16e2acca8815f45d9751ca4d44d08fb4e4243d84f21628a4d4aa94f1e614a72af61166382517e39c24cb70fe2a8554a791f232154409215f4ca9751134d5bd0bb12f216264239023bcde887b4e3cc388853549a8bb1943f90b02a4dc1684bd352de0b4519a62ea2a93332a554a99451ca2321c8519aa0ca1e85d57d26e54c2795528a6541a8551ca2692210e2accf)))))
(br 38
(k 8 27 0x14b10313e30c72a42534204ef16e1768791915643404f2ac4294712e5d85d9ca8985d8c742c21c43d6f2862289906197629c8491908f3944854726642c27c5398e0bb4d4729224344caea22643c8590913e9782ec651ca534ca8192921c4194310aa2aa9988d15e2648c84517d21493175087aea439130514cc969190722642288551411a3f97d0944ccad2beca9350ad14e488ab1e65d42147f17d34c6384297626a26a89ae61262ec77216434a2843cad12e2dc698ab15922c798caa662de858baa8a0940e4670391dc9683f8a23684293228a2a85d8a72163cc5b8ab1a61bc8489925a4cc4b83d10a3281caa9a660b42a86528e8c80727292b2149a871132a685d8ad0c890a2ec4fa5631c8d1ac27642d2b25a2ac42cc32125cca393324212f42ca58c32668f90d2323cc779aa1560aa4ed5528e28e42c9f2322ea328ba8a49e64bc85a8a0d55d4990234932bc6984a13214e42b6613eac84ed33394f7)
(br 28
(br 86
(k 6 13 0x10b2aa3cc21d1320614a21e539460944f88f98e3dc234295954cc0aa5da3204a8489991f19540c4ccbb1ee2ace5)
(br 97
(k 6 20 0x2662153b10e5646b4590da2aca98a71e623e2a6644bb13e53c2955913b24caab2a1a68585f4255145746503690242c8f8c8aaa9a8510be90a488498bb2163bcd50932fc214cf)
(k 8 32 0x42c9110913e4ec64490a6651c97aaa09453d591096b45f50d0d55b425648a9a0250851bc998e7292e48871464b48c844c8514cbe831514c6839c8510e2dcb682516499966aa8f3214278848ee4645f94f0f621c698d0a8a23c39c591551aa42cac91906634c5f87b10e01d14cab01a4882d0da31c5184893e0d4710520f33dc2bcab19e2de53c31296266518590311b4858aa8af2766995902231c450a393b55428cd50852dc3dc9f1095ac5146d15534cac8c72042ed0313b266ae84295d1941bc2ec5590a7289d8ab21643c868d51e652843a6a0f743c9090b2064348c94526a27c17642cd5085554294d31ce28c6393528a1ee40ce520428a3682221628a55479a5e4348191910e4682985d8d31562cc8189f126958a323229e2c945244a7)))
(br 83
(k 6 17 0x39c4c9211b4a681e94a08193721a28c110f4368b21322487b91a1026a81ad551aa42a5e39c618732061865194507a53c6791913e24c4c85924432887)
(k 8 24 0x15e2166a86a8de11a229090bb30c206859320d52344f8ab3dc2c8044712948c838838b2ac68379261470931bcf71ce1dc8183795e15e5f87b94631c9a840c1116e3545d85194a4580889311a39d091542442454f0b25848c98d33c450aa3cc5588713e3dc4c87719e24cac84929a144388912aa0aa2ac598409460a42944509214461877132022369aa057264898cf29a564af0f4135044518aa1fc5d89a956116488578b22dc1fc1c48d29443909040c111445b8da26a6185293214a408489351862644099e5689a8ca0bea2643cc88e26848c90d16e234968992ba6348f9211453dc0518875f45988d24caf8e24bc148b70cf2655535a5648513b05d94f4ec44c4f8c608899a1e2ac438529ee0c63f85d88120643c438b71b435a8990f4244894d0ca214e5)))))
(br 188
(br 38
(br 167
(k 6 18 0x2424149f8d529630d052162146a8b747ca28e7061a3e43ce51214245d5331594b4778859ee4342dcd30909aa514828c715e434778f74bc414f3)
(br 185
(k 8 23 0x2be5489115633c698e51764251319413c2f08595a828638b31a6978848ba0652145092f1e653885a5a1352b42b5051ce654848d54841945650b2ba394f706986aa2633c8f8ca4c88989313e40c858af27e2fa90889a1e2429684846547c2b27296b16e3541d0b58ca2ac73903212484858b70bc479954cc8683554b2423dc7293524e27c6190515655c2a46a8450f633c2e905186424428971ca31c424af13e898e7061976818548f73cc35413cab89110551cf726444c5792134c7710b13229c7b90928a25e8788199e206578909a624e868a2a6639416e499952ea4ccaf9591ca30c4cd6b20a0935bd0b0e51329a90344c5152d0af1763dc9780c93225c968a72862cc4b424d1321e144a4a1630c7982135453)
(k 7 16 0x25c49891414638852b430c9f0915142e8818ab2f656c4995e1766a893a8642cd528a4d4229432062acae8a72a422654d1f11351ce5113434216cb90320a798a39a60ad42cad953286434a392123e28a799131aa394f711328a3dc90842c77214be8d50ad56533)))
(br 48
(br 95
(k 7 28 0x9931c488d525a22cad9e652c398830fe57c9792721a43ca192d28c28c7b0da1bc438e706533c24cab0bd94a57cde8730da354678e721e3dcbb0f353c5b8e5047d251e689892a1640c7394f2a42ac85a1206d28cc309689aa9240d0b21e28cd3)
(k 8 21 0xa58ba66c5b96b14c538a3b4e05d584558499e6126d38cf1dc44c6993207b90365c395a71a657c7741428434c44c69b2e514770de398a392243c24e4dd0321e5d49691f29231c4889917d3dc51c899272fa5d48f937286afa1622624a79a5e2be354a29755ec2ac214991523550d157216524968ef0f744c738a394917658c9f94b2ba8f899af629c8194a12728e4bca187f30e39d9717619c9f8d32f6394ad8a723e9a87b94b25e2e28f89391f264ae93f0a9a6e5acaf88fa6a2dc26e478b8a3e8588491f4bc55d3f44c55c5c51f0f7574a49e60ca24e7994e0498ca85a862e2998999ce2164fc3b8a540c51434c5d9134bc4153543c0a96b4652926542288520a4d4b08a733d73082a3e2cccd8b72be4249793726652c52c9389aa4222c49cf720a26469a162067384856132a574b89452faa18ef0f743c34d0d1e64b54f))
(br 83
(k 7 17 0x4bc82927214488a629e6a8aea42082a1e40ca3a8a32848a6a20a34851a3e24eb084290512753c1e84526a108818f739457c728d51b4214858a949441410a908a63948f86512e4344394a24214a298d521e10a728a3053414928298d22ac8f9422163dc245031e643cad)
(br 97
(k 6 13 0xa59ca8f9430bb42c53d2d07f4fc55cd310b1e628c5651f29624c2148751c42c5d8199569984990320a3384799e122288528850ce4d4a1)
(br 20
(k 6 23 0x1ee33ca79431e639c2e94525a34c8193520a3941e801242212858210d21140379564b88716e28c21214088a5)
(br 55
(k 7 26 0x1ee194968912ae284a48898331dc27cbf15a2cc21692a3e10a51492aba25a4956b1731ee524ab8a117ead890a9e2ba9a88992550c638979a63bc7388f9133cc42c598ad1a6878559ca1ca2841eeb08599211ceb990a34c468468772440ca898f3514a78ad4cc2bc388e716e31c478e51a61a4288a11614942bcf317e2b505)
(k 8 28 0xab8e75846780c699a2628e5ac89a1633c9789286aa167b87ba0a2261eca693524e4bca5aba2980c5252e68689087104487867a3e029926188f70e7176468e52fc24292892ac25cc5f8cf084226468a21562fc339030f62ec2fd6b13e21c9a8e52ba48840c85a4a4b44f90f0a2574ad29e15e28c12cab0932cc3881ec9327c738b70cf165132d631905286b998f18e3bc939252924b48588593e39c2cc2bc4b0ba3b81895226642c651252dc5317312539c42c928a6226ab8d5042b085146aa16a785b9a61b433c2dcab23e31c518a90da0ee928559473dc0882114553c738259aa2fc1ee2a4854844505da4a56844d1f39509)))))))
(br 48
(br 134
(k 6 18 0x429aa7557312b6349f84d0da55c9685532a53cba92517139c296ada6a12f53c9694712f49c678f31ee0ba36a9207742c8791925644d45)
(br 198
(k 8 22 0x5f899840d1f1fc848d31252562a493a1643c4aca71746388497628e47c2e2928c32c229d0b2124fc7789da2643d7b0bf167176928ae881a3e4b4a513b31c42d4b21ea78265251a62ec798e646418654d1321243c484a709314439cb71567282262e8a524e4248ca8e53c24ce51564ec5d56d16f2c2ca899aba1551755307727e13247cbf0d353cae8ab2769282e8a52165d89294eb58bd87989594a5ac738bf24aa38b79712c256c7397620639c6193b2a6a786388594e4c854c5d15312b40c9316e3cc55ca71062ac858619768f8518b714e27e4c8e68284ed7114b53cb69b11252dad08879324249f842d4f5242265daba97aa61149b92727e5aca392f21243c8997317e25c8c88b32a1342a905156264cf)
(br 123
(k 7 21 0x44ca98ab294678a31663cca988513342d6129247c97879a0a32e9389da421614ed0f13b29c2128997527619e0ee5bd3b10aae889a1e29c47d2f1ca12729d055cc4bcab9672c254c72884a8a554798a52764cd2b09295324c858ab2fc4cd19)
(br 189
(k 7 16 0x619351534ec9b887a9250ca288fa063cc99a0661c9b92f1ca4d4a48bf2ea4cc29c45a3e42492a8e26a55ca9ac21352a44585d9262fc9d94920a2644299e1262a46a8a4ade4dca994513b5841948fa962965152f10929230c2988b21c14a4c8a92fd0b)
(k 8 20 0xa109910b2fda715217e24a2e9a61ca51d2b0c32ec1a64ac354bb1ce2ea1220621640c5d103394a18c732ead849aba17e3548b02510b4acbb82f2be2ecae88491347c87a662661de4cc42d2b24e50c878ba4145fac2176958f326e8f94511f4d44ac54a1622cae869a4a10b4ad3305d90b4acae8b9a1249473ac20ee2dc1786f1ca2cc418d50f61ac458ab154154bf1cc5ac428e51ce19c558a91aa4d49d840d470931528582ea3e264999430a93544d0be04a2a41ac5f142134458da1a65294e05d42c2164945d2c21345582e9e639c72842a6620a77b7a16e2a82e97e084ae62e9aa2945317d29625e54c3792517e4d4b08e62165288590a50c42d4728a0e6538849ce0994248790b4cc22c3cc2951f10a498a72e620c5d8623289d8e514747c174999a6276ba85b51f54c458bb25e8c8998650e22664892518629c2a48b132214cf)))))
(br 140
(k 5 14 0x114ca9370aa4344697d13253461a9e3cca393b29631c2ad6f34233c898a79ee1864c9374144cd5d)
(br 186
(k 6 17 0x5d2441c4569ee2647990b21244c3ccd32442b4539ca17634c509860e2186488991a6234771991861ea0a132128664a391a21627d09102484388aa2265485d8c31266390d)
(k 8 25 0xa9a2643c8d5749790b24214214842cf710e13342c43a424bc2accaa260ba53d6b10f226ae8ae921206d088988593b65433d0f10e4b4959212b434c99986428a78ad4244bc9908193214b264f708792627cab9270fe2dc898ab11f51c22ccf21234caf09931c2bc7397615e51c678f31ee2de2990b21253853456cd315cc30c30b9aaab59096850500c4990c08d3226a695e2b44b9a10f3156216db9030ee25c6984cd131732acb592f14e57890b421992bd0512f2768788718629e42c99554850c4579332961dc34c9911e21c47d5924e44c205212fa25ce2971186044388ba4242888a23e4ec5d92d2b24dc9390f2062a627d4b29e176978898bb24e4dcae92d21e2b8898fe25e538a390e1b747ca38af4142acf73944bc4c90b10f6c4848aa8aaa490d)))))))))
(br 105
(br 129
(br 103
(k 8 27 0xb5a5e38d1b30e798c72ee2c4598e32de9a967286684be8979792ea584b69452aa12c9aa0a0f32aa909064f45c48d85391b16b4d49ea5e54c9f8512de2de25cbb8ee31d0b0a7a3650c799052fa4f4b38ad9712ce928ce24229e8d9760935553b05a93520a59c4587d38cad83ba7e2c4a18909e6408415212aaac821c488bf13a9793f156242499a112f2bc4bcc714f5244c93b58c1229a9630bf4bc5149d95b29650cb0ace31d1311b12671453d9518e59ca193d2e29689f9450ba3cd19061b4e23c5a89314e2ec44caf14b4ec4597b25a242a186196b46482841a9e16a4852f292a38b9897897ad65f8af16650c50c7b1762de9d88589a94e9e89e8bf24c2fcc30b522cb08ae9594650f)
(br 85
(k 3 2 0x5aa4271925)
(br 93
(k 5 20 0xb7a564b45f91325e0ba9184391a2cc5aa1e18c3d8471262bc3387716221692897)
(br 113
(k 6 24 0x27e12b10e5fa1626e484508be9552425644d90e4f49127a58c369792e2494508b116a11c2b93b0e6484428b326e858aea2620472a5e18ea387b)
(br 87
(k 5 11 0x394a74ac9790e21e7985655148c29c3b936276639130b118e20c7b0f346c928b5)
(br 75
(k 6 21 0x2654f0ee31c9b97e17c478a50e622c59a164f48c91313a24a618a78b896d25a5ccb396110e8587711630d2b13d3949d947)
(br 146
(k 4 6 0x1551229789b9e630c59961)
(br 90
(k 5 13 0x14f48d2f14e9595328e4ecac94b23617e46d7942c899210858bf43cc7)
(br 99
(k 5 18 0x1052748294f43c618632c6538832ae52c9691923648430d130992165f8618d628e3f95d)
(br 71
(k 5 13 0xf314a18642c0bc872169e88b20a5387725e2cc4d821d0b11626cbf14744d0f11910f53d37)
(k 8 23 0xee3724392121c9b94b23654c4ad3f04e4bc1c89a9065f4ac84ad87195352e25f44ad0506a1543f8c311a4995542c4d85d2ba19c09b932489632aa564918c30fe4b50b0e622c7286723213d30c4bd0b2b622c1e61224ca7a22c9b8978f342c930b190222d7502ba16186a3ace1233cc8d14f15b25610aa3a7a20a3b87f116198d391925eac8299431233cc9784ca562348703292220a4c89b0d212246845099274338e51165fa1e484a712f132508828829322167991948c8990f2e2574338710ba3941a87f12322c3e9590e530c19d2755102a1f41295b26e24472a6a5d41850508792b4144586d26e1c423643cb593a0f45386d1142ea165f8368aa5883388590e13c46885848c5325e18642d2b0570c42649309d19441467061aa22e8bf1628782fd233cc1024288b4649091b29c16242d0f4dc8982fce511644c9091b0e61ec4992f26ca509da5e48cb3)))))))))))
(br 157
(br 119
(br 121
(k 6 20 0x535814149f84f2a22668c9591332ec4cd2110529a4b9530b14dc484d29352be5549f93d2469586190e246a58baa5e574296949330a52c51b0b126667848c97a524cd0d)
(k 8 28 0x719472964cd6b186829712aa0912c469d4744c3988996a0a3a428294b2a2a789593a23243889b620ab55c55d0514f484a5971266ca84899e16a4cc638cf10e214a5ac624244cf708513d4146197f2c65c4538b514a24cc692d4249b8a99134bc12eb6a522665bc5595126a3551b11b26a44d5d0a51132d4b5933133414848a3a9653c588899ee4bca9897a520de21455a360e21ee4bd2124c24c9a99e25646d2d11b29e4ac96aaa5d84bcbb1624a48ca1a11e0d21a510e52a524982d9130a626c4593a1ec5896b155252126528a116a14c4148f0f41267ba663424a4c6891aba14a14a5d49594d24d3d05b44c24ca10f6554b59351621221bc4d88b11e4e824d474cc611811625784396620a3dc23ca52265ac598a1354574ac93d2c621c478a38a60ba564828f748c8d899a325383d849aaa4d4428b515e29cbb0bb1292de9e82152927a5dc4ea0a284414b130d0f))
(br 123
(k 8 20 0x2445d92b28e29c1bd330be2668694f1472a258c4894f24250ccf10d3cc5c4aa9594bd6d2c2564d08bb2ba52caa96f19e24a5552f27a5449312f2ba4cd2914f4b457492a6e366242478a8a5e7145c54b25a25a2995515524ad09470913264f51312f0a765c4992b28c2ce79a6e8582428988b18e3cc6f11e918408a529e1534bcbb1c651c5353715144c4a44d12f29e5c52b25a2a258ca39a52c25d53d0cf5542ec544911754ac6385d91e91a122c226db31622948724c8b216bda9e2f6a18b895d714ad81952d2b2575cb34237610e26c8b48c14e4a57b0ec50ccf29228665c1da5e20a1266a89d043a465a96112f10e28c4094a14e4d86a976524a68544a553caa85d8992c52b1931735753f0a5136126a787710642c67852a6e414aa98e2b6998684990871365289d2aa2c46a93344d0f)
(br 135
(k 8 25 0x2ec9b90b12f2745193305da9e2145a8a315e4dc7711608b28c4d46a8b32c2246c586aa529e851848db75644f57b2360ecf315942c51c27a948bab9856d6f414434ae8f34dc2869e92908756cb590b4bca710517b11929cb095d4f451d29216116db8a330c56cd292f28e9f85d93344c2cc8293f14a22c3b8870aa4d45d9620762265993728e24c5392d2521768c8ac840a6a4d89b885159354aa8bb2d6978aea7e252458459352c4cf0309054a44dccf2e60f4a18ae9661cc21c26c82a5226a9b8b313c2524dc2d4cf2d6978a129c4f4829862ba544848a111e22c918a52d619e61a2613246cb592d2461ec478a129e24c8c8a5252c0830ca72524dca310527a8598e0b125e2945b52934a0e6244b0a0a234414d50529621a4859865385393a2164285388294a5d843a2626a2bd2331a5cc859932f658c618919765c4a69550873549795717119c3548b61c42d092525853d0775dd2b)
(k 7 25 0xb127a22c929372c64345d8c321224ca78a72520af16297a36204d993526642ca384fc9e88da9e1665da164cc265192122365ace3038d2f1aaaa93713a898718a7a162aa9fae21e60d55ed2f24c25e85ac607a56c5394326e53c7193551ccf14a0c744c8285d0ee2ec9e94f1e62ac5393328e72852ce348c44d2b))))
(br 171
(br 123
(br 93
(k 5 16 0x856ccbba1e29a3cd2f29658c5590d0f34645888c90f53c465211234941bca68d544c2d55310f51c4b4cf)
(br 165
(k 6 21 0x1c62cc47a5e2fc27a8488f17e5b9832b257c2522c44ea5691891af250c17e2cc9911e354912ba0ee53d330872867984899e2eeaa886a4a4dc244a3a260fe48c9788f27a4649b8cf24a44cab)
(k 8 25 0x27a3ccc0af24148c92514a5549e9a51233cc4f48315b68422c97b26428a19372a664ca3a5214d4649f92f21e48c84a561090c4c089234a6040c50525e7246788721e4945093a2c4908ca9552124f417545232a884c93d0930e4679221190da3cc424a493327e1dec0a56494850850ac589561090ae31c4994d16e60ca498b2be5546795d0b317c8512b53c9295928eb787784385396e87937316246488bd9262666789babe4a4a992f0b72ba29c588771424bc4089310e4189189364c29e62ca717e798918775bc2324888ca462945b95d2ac5fcc990f2521dea388297e3545c53f25e0d5544b50990d0a1251c915bca78a79e6958c209928638c8c8f319ead94d2b224c25845a2654c424ab29e24629e2152f1456045bd5334a3cd2b15b49473)))
(br 119
(k 8 24 0x979762d667a3648454c979261294bc55a0a2bebf897ac619e24cb19294d42422ed1b1324fc71aaa0bb4bc7b12112284959094a569e92f61cb58a111e54c4e97911656c9f8af19e52c3d96351c096558bb13a2fcac8af11689890a6622654494849a9a51c4ad0927e4d4ac98612644c9796215125250cbb25a4cc89a1a25e5ad37033694a0a284bc9752a24b45896311e59c8c9832b251c2d69597e6185da2656c8da1e0931ac5d85296229aaa895a6a5641268ca4228aa3894ac243c43d3d1452420ba998b0a1e4f4a4a0a2361645895d21a578b582443999e54d1b28625295825d1b21a4652f28e252a58bb2fcf3)
(br 99
(k 6 17 0xa39132362265b94f11b4fca984e87d38ca511e234418990e625cbd8529250e6a5a5e4f4bf871ac629c678c3)
(br 135
(k 8 22 0x1dc4a49e90e25e294b5895a522d67995915950c4152331a4289eb3216724653caea525349a9430225d58113d2fc19e4393d54450d4713d274898b109116a0fe4fc5a9261142c46d166294414a4858aea4584a4b70f622c2e9424b408759c8294e428a1894a364bccf0a708b48c8f15112b5d4d288f0e546c5bd5b16a2cc4593a12b2de54496af658cdc9790f61fc479472c22f6a1a7a28e898c20452c4528a111e2362de9794e11b59c458b32be2129785b96294830b4a50c2c43ba460ee2de24643a524282c54d2deba8a8ab212329c9917e948af12220c9795529a6349f88f1e650d05079aba256b7a7a13725e53d290a72d62d4bb94f0ee28a91a562fc618b30f623ca1b2616e8981dc5b93728644c36ade26a9e85b99e1ec428b31164e8e62b25ac968a10c348ca394916a10e978a791a2cc498cf17e17e184409471161c44994a17e589130a72bcbb)
(k 7 23 0x44c2465fa3638d132362d45ad5d24252c20c57966494bd9534bc4bc970e326e46c9a96b2a64844acb592e9f830d3f4f42265b8bf4144bc9593f53c15d4bd1b4a4998b599e0bf2c4a583ba5225e25ea793310a6793d2a651ca188b0a7414326a7a560a8a3653cbf4fcf3095aa216e2fd8134a5745a9252965bc489334342fc6795316a50ca392b24644c968a51021dc6188b26624cbb0bf25e33d09)))))
(br 185
(br 123
(k 8 34 0x29212b4b54d2a64a425e4289b4144acf30854149994d2965c4a996d31a544ae8cf28e42496a925d4ca9322aa42da112b14d4b47709792d264b504bccf1632dd492aa2ec51cf326e928a692b27a57ca98ba10f29e969aa2562d46aa1a0552dcb110b294909191252524dc7993f2424348c8b72ac4bca7897a4a0c6848bb25a4cc489472422d421e5b8a59e625eb185712216e9584c8ee29ea38979568594225a4cc13a4b54926e9291927a484ae95156451c51c53d4b242978b7a562565b8a397e18e718a58bf54c51ca5a6e12b4855514f12f52c9589b3cc20c478a3a565d814a354a79591e64154316ebd88297630e95853a66132679373068785b8958b54bca78798ee29e478a794b4f463849447a8e5dc4599f1534dc9596f16e14e4b8c72fd0b24c5f513)
(br 135
(br 93
(k 5 8 0x3b8a70af3cc2663b92607733d2d0a730c3cca12260ee2fcb1)
(br 66
(k 8 29 0x4cd0b4f4bba9a16eaf93f0a626642d6b10517c3d8b7a9e464c189b1e6256a185091e216b3829d2951c4a537053a162c695977136126418f311e17cae87b4bc4bc4acb72ba59c4596111e53c2995127a4646f0ad92642ccf1192562568295d25e59c3d93712f2cc5249b11e54467030a0a4f47712f28a574519193224fc8694f31c4bc514cf21653c509333228d8419495644f44ccbda8e968978979472b21ec3e9e64dca78b712941416e245932be604a89674ac5095e15e0f626c308c326513)
(k 8 26 0x1292862324a4f31295244cd1b09353c0f4a896214726caf95b12f46cc1ade44c24d2b0b511e2043d82f0da8589489d2649f9432fc9595f1863cc2fcb725e26cae8b314228c2dd332262de9e899a1a0ce2d44e87d1164345991333c17424caeaf6434678a11464645296220a216bd96709a1dc4e8a11620c328e5f845962a793d2de16a9794e3086793d1e6578264a495b2ce678b70cf4a4bb8c314215f424b5a5612b2ce978b50a74dc6188b36e694a78cf0ee8595908b13250c538e5092244679622b296824cbf14e17e6794911ec085ad2b1674bd0510b1422164998e16e24c2dcb12bc65c4d8bf2de5dc9b8c744c73)))
(k 8 27 0x12289a5e54ca194b29212212267867a9e4dca9a362363ccb70e312f46ce512f48419e8d9132ec44c2ecf31dc19e898b529e5254725eb394f2b24a4b184a54f25e59cf3072a363cc972ee50c545370c630c2dd530f34844593d28e5f8a291319e8288d85b8971e629ca79474bc458c316a50809133c5593d2bc978bd9768996328654c9489329e848798bf14a564a194b126244b78b714f5450d053ce32dc3990920a4645390d28658ca993d186236578cf31c4bc79867976244a9849a6e25ea38798bb17446cb10a797e908b194244c63a1602ecaf51d134cc14542c4b91927e52c8d8bf21a2d52f1e62ec998c34ac42d2d)))
(br 150
(k 8 23 0x99ae25b4aa94d21295a1253c8c96714e65d470f7564af9630aca1654ca7853a8e9f82562c4a8aa67b89127e58c29d5943451d4311938c5789588c88c9eea39de12b1320fca697e65c598852aa2ed6b0f749433cb5a3606aa36aa89d14a2bc5b96308594b51cf74dc2ce56c24cbf5e4aa95113a30c5889b2562dc5791b29e434b1a4628e6388d9ca0b5aa21eea6a5646c9f94334a4dcac82dd5153c2163b8ca0b148c9b1971432154714746404c9aac08b724639461099294295a50620b4294b10e20e4ac97e12b2ce5c4dab0214ac68b11751aa289594cc28e2d59327450c29cb890a3bc30d2b11656ca79334f417ea18c71666dc3b8a6a364fcaf89d2325649993d33c31c5b9590bf48c5654f1862b69e8a7a321325dca791b29250ca693726c1369184e8f612326d6330631c6794d2662668c83d51c1cc58ad627aaf82a285ad63dd2b5bc30c48ca713d0f6528bf19e46c534b11474cc2fd6b2ed0f)
(br 158
(k 0 0 0x0)
(br 164
(br 141
(k 8 21 0x15507733c4e8a514b102779ad0ef5d438d3f16d1de9494d0f325eb38af12f4d4394c704a52b4bd0f0a59de69c9293f16e3cc4bce35ac1ca71a6e4cc21ca993525e31d0b0c71063bc65cf312f43c2d52b28c3ccba9e654c9307730c274b724a31c38ce50aa0993cc16b5a2526a8618da13229c8d0cf1e643c9f92f1ca1aa2c9222be4a4638de26e5289f95f0638c2879372a64bd0b09d2ec1c62ed2f19e19e79867aa60a21858126e0a51846394b42c685551a42ec264e32bcbf)
(k 8 28 0x29e424f74cc4945145fc798bda5ea5a9e424539531751755452b12929ac8897a0a14f33d630949e658cb58972de2ed330948cf25e634a8afa56453d7517d514afa7e12210a2ecf70ee598b393f55417e5bcaf9ee564479672b653cb199714e2a297a8e8594308b0ee24c849361333dc4942fc614bc52d63122868428e535a4d4a3a6e05fa7e9589fa9619cc39552865745d9332123949b9c61066388695e1e64dcef20a5d44e9872da514d299307a2de2797125e2a24298d29a9595f13616f4acf728e5e45159b5bc5a98d29a85a9e5b499818b6e5dc5f8a12da5358115e31d6b16f54477899ace256af899b4a34a9b93f0ad96ec989b17d51c4aca8a5e948619472665d9591670a789b2145788b176244b1a0a28cba8949ee1f4ac83987d1865f9e61054a44cd6f176678b387ba5eae82649b1e64ace395b34a5647290526a294a398b2c64cc6195f50d0f))
(k 8 22 0x4d1622748d93544c9494f16e24a4a4f31471e646c518b743c1329492114f4151911313546cbf0672362ac5f8e5176464948ef38c4cca3aa62a61cc5b8f34ac4a4998948539762d43e93343ca396f13a38c9b8b748c0e68794731c244918cf2aa31c03c4e90f1aa898ab2a61227994f10e146264558913926b4439de42857cf3106244958538b75ac3094d18e22c7711e10b2c4a6a56306498a3aea4dca18ba8a644d0f0f32744d8bb03b90f65c2c4498ab1e6162878b72fa54d6131a28e958a290f24aa78aa96142454d0d17105f4cc4cd2b15648c53c7f1aa26eae8aea1e00243d454a424c164b7274f710909e4ac4e8b10af44ce310f29e29ec889b13a3949597528652c5d92122638ca9a3614e0ee32e52c86a465883b9ee2368488da421622ed13085274184634a52522c42888d0b11b44e8559223549b1331ee424a991b1e69584289914a4a46a93726646ce33bca1))))))))
(br 103
(br 93
(br 97
(k 8 20 0x2796a2441acab11e10644c8504a23e19873ab653c6549489b11e2fa4293d35a2a24a447a6a0729295a1221cc55d7b0a28285ec86a26778798b50e20948288c91e4f83896224e3bc4f51f24a4245890d23623e8c8a395a2268781aa9e11e40c870b108b3cc9b08f98e418488ad11e14c47d13286858478ef2d49d19428a7a24c9112d27c8f85929e16a3b88f89b1842f84d90613627c8f1333bc1844db1a49426d0509b09427c1292527a388390352c45d)
(br 132
(k 8 23 0x5325e34217cb0a7639c44c73a3e544a48ab13a2bc908ee8d80ee97926204a99332425cc43d052cc358979272c2296cb9492a64a57d097a26a389790516643c4e8532c2b589d83ba3e2d42789d09ea2682882a5e514969493bc2769789729658ca9887a6621eb592715641843c5d0854ec9689e92f39c6a92520a10e9393623e266828b525a5843591e1052768792f2361c41cc8516a4944795a2364cd4f0ad2f659c9388713e2a4c196b0ae0ee738ef2522743188325a5f8778b99832964ed133dc214378a7a764b4389131132d61cc1e98f24e54c5594916620c63a3e2e65bc4d927276514428ab15a23e548c714521c598be9ee1366a92d2050b)
(br 90
(k 8 23 0x978ee8f88fa9e43419c439662e63593315a51cb0927087a5e21e0ba408ee31c6ec8fa8e126b08a910a58ca19270ce8995711310f21c22687a965249985996122654c5d24250ca792746c0463084889a1fc5592913a1025691e09d1443482b51325a53c311164844288310209358c8d8ab11b4b41ec9d09d1946140c2528d88f1434ec899212764097d28e59c4395b29e18c8586f156308478930c62cc4f8ab31a4882514706f6344d0932924b43288310a51cad1431a41a49d3dc24c87853306494ac89724259ca189f26640cb08f729e434e711314f0ca4289f2a249ca3842a3e2441520d6b091346ca19270ca13ca391f20444d3312d434ef0811221ee244a38c21946a95904a4a421c9d2068c8a90ba1ec27947292154418592a224c4b8ef1160ba089222b4328630ab9261fc4189710e3489f252094bf)
(br 69
(k 8 26 0x8d854a3e0c24d838966544418ca15c811aa21cc58930c2084a488f0ee20c4b8829562bc20a3293620a3d90a0ab9de1028f8af16642d050ee53d330810b42043895115647c5784907a21c5109b15e488338d52fc53c4fa062c409a24d1b1354a4ac92128e0d68f86aa320d68190d0f353c4388d97e206828408831361a41388511f1bd0b077a0a2bc4b92728e514a18b310626c6a87110a27c8694f2529985f90b49417e2a8672c41ec8587102a4ec2453528a0ee6a81390a1a44d50304a2491a2060aba6a0de92905154ac92d2da0aa4881f86a588250571941cc3b93b2061ec6907126a4683792528e278818f329643c63926126438a788d1264282c54524a5f416851232414879473dc9d)
(br 154
(k 6 24 0x8f8f321a309b9312664c097d2920b44d85d15213648852461296a7841ac25541748109d05d54f40d812f25642750d16144c4f9472c440c4095a14946d2949444c3791b5747790f)
(br 55
(k 7 28 0x12717e4645797710a56c93a3631cab88daa659caf9ee50cac842a3e2ccbe95510629e47c53d21286544275450775ac2a4d525a8588fa8e23647ce70e74148787396b28623e5886711f5fc1992510f46c9084d9e623c2cd0b0b153c1dc59aae4353310f2363dc49479a765ec638b328654c23699a3e35442d2744c10547c5889b25a9984cd7546c4152111b50c5157910a28a868a2aba44cef)
(k 8 27 0x5ec8790d0e627a25d0515e28eaa89dafe8983890a5acad97721a26c49cb31de46c4152112155c5306153c4151f13d0ef4148f94f3cc26c8691b10644cd512d24244d0b1052423bc3091f2ce27a185271274a4a38468510c246c9689d12e148aa95a1288190f0ee2ac3bc9f10646c8f8ad29e738408408ba39c2f92104a0f447c828250e21346115a564b10415292a427c55093094e488315e2ac3dd990f76041541112e1249082d12951c4d89495a0394842bd0529255c8d84fa060d22582fd0329251d7d25a0b21693a28e1c4b107b0841ac5899910649c9091321640c810f725210c24d1b25a0f6578ab91b0940e4113022c240821106484588971362e8438b30b105b1524d85f90e1dc21d570a92263d88511324c26c244472cc5d10528e1e85989b194204ab10b1ee4e8498a916215421c9d15639839c5d05d2150d18525)))))))
(br 99
(br 135
(k 8 23 0x2965648f8431ee4ec6b1734bc5b95b1360f6cc8b994e2768f86f0b521cb09832b25988d88750c4b5671454f429c7320a13610e5988f92f29cb093d15250c9684c9ee4ec4bccb96a11f5aca191b30d0b11925a47c4d906083187414a708313c4381393225e5a859986166258cb9264ec4f52d0b54650303bb32126d798310e27c14b5cc934f42d43ba762a46644ed3d2cc534be95d2a24f45ba320725786185790a2a43993d1322984295a0c309916c6513d4ec51d1f24e6645755b06b50c24d2f40c4ec4ec9926d13)
(br 79
(k 7 24 0x13c20c990a61ec1ed2114e424a7853a7a4a45c51921a11e8293a4eca88370b623ca187b15a4f49491929e434909091c40f65a87d14e2649aa1610b2c64ed1f21a5748c89922c1ec818992324fca193721a24a8590916a0e64791321c5cc419052265fc5fd0b11e19c42d4311f53c42c8b30c58c04f20d7340d27040a164d88f88ca76738a593b10b50cf7)
(k 8 35 0xa5889ab60660f6438b989e25ec58a5a7a5ad1f2864ec2d46b1054642d6b188f22650c3596127692906a38990de57496873212126278b52b650c9f93725246425e4193b44c40c7f2aa0e21ec9715513a5b84c8852bc2745ec9715e93825ca388d20c5a8d62a4414a738c47c819ce132778419ee14b5cc9692132e57cb0853a9e24a939532864ec8490d2523dc8c9661064589d9362c644c4589b2863bc818b50831ac9398646c85840c539064a429285af25ac4954f1ce24a8485390b252828aa8aa93208a264b717142426489b1a25c908408692e22344f10529c1ed6b2b22f6a384d8971ace312723644c968de12e5a829c3f92d42c4389b206144a393502893a3287110620647ca79ce16a4d49930cad)))
(br 87
(br 88
(k 6 18 0xd6aba765d48791b28a5548283e8f61bc9b84f93629c5588b1351321e69293b13622c4d487ab25143cd552de1f45591a087aaa174818591545389d132a88459450f40c619c539c620c3b89b11626491)
(br 40
(k 8 20 0x11626427c81a4a5aca785ba660fa1c9291291ac2e8f71294248ca6a929362f68193f0f322c4f50f1ce1e67b93707b24a8990908b38c40d6f07d1ad0509d2523dcbaa360ba2268292f25a2642687d55412215a0ba3eaaa2a89d25246484889932a8844c4d90951c558b325e574a994f25a0e34bd1b07d464154b7aa224e5749e89921220a5483d4a44a48da6a31613a8d86b2b622c559032f22cc9ba4aa284f90f2361527995107a1bc2a48b0d23dc1349915621246c4d913244d50232ae21e264b30ad04d38c3b83d2a24884e89e4a453cf71162acb5)
(br 24
(br 123
(k 7 18 0x1368d9272be59c9e9591162365989d9251264ccf312753c46d2f25206344c4f97f25e2ccbe9052121c93b2a657ca78b33cc3590f25e49c9b88b2362b55b0b1a26a3822cf32dc20c489561e65642e86b0d22b44f8770de2dca396f2762ad57)
(br 137
(k 7 20 0x9a95d38c4291b2121bc498b705b51c3d89d8418f646c4ca1e21e3b84982390a1fc3b93d24e2ac4181c8de1268187b1ac2649e96621e20c9b0ad13e5ac9d8828fa1649a93a13a54446ce31563543496a1474ec9b92734a4d4a2905132354910b74944942184d0ba24c9f98704a0e40ac4d97b30262c4f2361365b96b276414f3)
(k 8 29 0x2693511a5ad1b28e4844f8b70e72069a8a94bc0d446c7d116bc88da9e10a545332126948692723209146c8f90d212484458c0aa25a8ada1e30e206aa8b0a1e4653d1372365454501155d12128e27981544939aa494164a295531a4bcbc88c909166488ad10f2d4174991524957507b2760e34bd1916e4249a92521a23e87884a6e03a4647184f24e58c879252cc38c7993e2424bc9b1032ad6711b2322d49d1352aa2d4358ad1c622c43d3d0f33549b89b1562749290d232ac8849251561ac5a879a7a46c9a9334a408529c3b8f612c398798b61a45b83cca724c8492507b62c24ce313e11a24c43cd509340c5b9160de24c3ccb32741ed37093966738c09032ad05)))
(br 72
(k 7 29 0xaf9e66a838d1b5542143ba1e2b41ad030a727a9a9191031e62cd050a88d54bc8c8771f40d46a916206354a291b2ea4d45588b2324c86a89ea0a4f82ccf33dc2764f43b89b15a3dcc690a27c27a6aa665d41a90526a8988288d2741f44cd1315a0722696b0ba53c44d1913340c1dc7185d4bc1bd051791aa3588193a2a8819054945645d2ea654ae97d2120bc998f724e27c43b1a53ca887b21e0ba8186f26a0b23b85510622c558d513a2b4b5)
(k 8 24 0x1c89d24a0722aa05491649a0a1287bada2ac44c6f0a91ec1e639c339574cc458ab2760de4291b13c4144e8ab0421c6469034943dc13ce30932cc428ab2368485687b90a1ec4f8ab0e640c4b11b29e1ec8f91907225c46ce30ee20c4f81c95a4148706f042a1241446d250aa18c9e926126414ba9450d21ec818ab0e424c8b13e3583e88d13a22c1ca6a3883495529c534b503903590a16c4191909e1dc46ce304190a4647d13325c3d89b1560924ec2a87713653c4382527a5449f1092aa468e229c5a9aa0928494148d84b8fa26c558352a227c4149d14f4d413e4e8aa0971f44982527a26cd51161ee468e229c5a8220fa3e84727c3590909343c5989b0661bc338831555441ec110720f41485914e2f24284916a2345d05d1262ac4d88b0f64d499)))))
(br 84
(br 175
(k 8 21 0x9391f22c8491313e13b58ce327e0c21163b8ce2b44f9161843f9271de3dc8781dc9f9575c4289e620a5994509a4d49d01350b16a3b86a9c64949112509ea1e2b51f27619c4890a08d494204489332161aaaa8450912d4a2b4226a5689290a8d83cc489096849f8ad13e2d4e701c9225c4ab0409aa1c62e86f36a2dca38ab0fa4945a94d2362b430a5a0998b52cd0f1ee3bc244e72ae27c1dc1e86938c2cc5586f24219c8283111e2dc4590a51c19c1dc7312e11b1220c4ba8f63084d16624a7b89a916798214e32b41663cc5fa3e4b48d97526a4eaf22c612e7192710b4ec43d1b2663bc7b82e8ce2ad29)
(br 153
(k 8 30 0x2b24994316e59cab94f27e424b594d4f412614c8194543c47a2621e739271de0d54f4e31130a74f4a791912127a4646aa76488a292525a4d88793a04ea1e4990d2ea58c2d50329e55c968e724a49c0f65a8d52c6274a292521271a8e23e4588c9132ac23ebca360ba46c8caa615527a279032d654cad11b26e464f310321e49c9b8ad42c44c11a244b34f44f5032ea1269f88f916206a38339e634251c9397311e24c22d0323212289849a1e3089e88b0945344fcab92728a52ca6849a0679856ad619c309131031e65ad0f071a06a388f9664e88995626c49d0b4143cd2905990a494948d51de25c8295311e27c5690b11b4ec5b88daae16e7994710539c11e488672b65588d93b2162ac5989144cf7)
(br 43
(k 8 23 0x5d57112226c4093507310b1ce4d8b307a2d46110f2962445f93b19c6343884a0fa2344882210a8795724e19ca98f72868294525a40c4389b26a4e84d85d1020949d98d27c20a5c42750b12e43c494f73cc1e92d2121c88f8b59e653cae90924a0c25989f5542068789f16b26d3d11f1ee43c81a261ee27e858b52ac6847b94b145216b89431ce4ec9a8b3156948538898a70725e496a4a414ab90916a39cad07993b1ce4b95515a2143b8938fe4b447c8b13f0976344d01845388b6dd792aa5d4d082526a818819094f4e3)
(k 8 26 0x2451b2162ac778539c644c94884a1e3dc27a879160695e4948ab2d44e81c89d28a5c4459550ba928718b51de22c858f727c22c2751b2062d446cf70f74a446d0b12c16a24c25a3619455869062354478b727e3dc4e8329163088d85389f4dc2fd0310352c52d0f0b324a7b8819ce7983092f09323e6a92d1849127609729c8114f1e6204348ce0672448d02202a23658ca70e41e6bcb6a145685090a79e644d470652264148493e0d2134ad10927622c38ae20941571bc3dcb585682832a8a4b49d825274355550f314e4242348b634244bcaba13a0ad274651221c41e94528e52c7b85d10223e40cbc96126a308c6a7605d1852d05d15ab995501449d5c41e95528e2b42549417146c38c49847a261ec152322fc7b8269560c20892222c8182515a5a8898d54f575))))
(br 90
(br 79
(k 8 26 0x7b4cce305d40c2d89906b2b4174650d222c5f8478930ee5343f89927404d24c5d1aa1949985b0ee4b85449115a9088990220609d1ec970e615c9b85f93743c40ca709d16c1346b1322788707192e1cc3f89913a22c8190616b2752712f0d626e49d1307f38cb309d96b2ae8787706b1662fc9d96f40c4b93310213a2d89da4208b40d2730c12ca895623e4649784b88b6345f88724e1943484393a2cc409de15138c819ce23244c9d9ee29e1dc2a9211511742788113f38c4e84e8ca09a5684e9ee13a5f8268d285838c2050b12ec889d25e51ca18690ba4cc7b8e74a41744c88309922c0a89315a54407f1742c9323dcac84c84e1ee458930652b42a8438d2288a89aa48425)
(br 135
(k 8 24 0x63c819512c655cad8ee17c9b9431ec09d1dd130c25fcab96128630c4b29249840d13040a261dc51c9f8764983da3e41830c184a8a2625ca4873a86499371ac12c3b90e34e7b81221ec77093205132b60ee4387f0994dca185f46c94861a1611f30c8b13b0f75348593508590223649a5e2164e8159162161ac3face1261ad59046c6124c8189121c3788193b28661c1344e88519447d3724e3dd1313b0d646c45975051274429271ce57d612cc46442c81a5e538898a191325e56c46d1f0d64c92d15a1168584ca061263495914e085a0630c9b91f2de49ca38872641a48b09946cac867274bf)
(br 86
(k 7 18 0xba8b25d4899322eaa885517510321c9d0871a40484eab21321282063f87310e1dc4193a25cbf0933dc11f24c771ce29c939191062ac318e313c1dd21024c59264349211146552910a2525d4aa94714e2444295924221c9a92720663481)
(br 148
(k 4 7 0x51d2742c7b93b1ce4cc8d8b3)
(br 18
(k 5 13 0x9309930c7b90b2a22c67b9322743dcd502b1a44386311641820c9748410a4194e1062cc7d)
(br 177
(k 8 22 0x206274cba264c81120c3595509a4ec998e723614e02b40c7b96613a848849064887baa214b53cef04ca064582e6818ef1064893328619cc304e94e858408898ee55842ca710b2ac618b314c1063084894e102559590930612443f89e2961ad51053a06a389b86b22c484a592d24a49c45897a3e57ca984b2b2144b302649b949212c693321651c6192709e29c5588b24248935134e3089906b088585349d0991bc539590ba3bc3d92250c26469226191265030610b622c398a721a604275030d2498f70fa18cbf)
(k 8 28 0x498972e64cc438a718614e25cab88992e29cc795925a4949084b89e7182e97e11b38da126617e459223dc484530635cc144772c2aa861af204bc2e9372cec697d0e613c4d1ee4849295921644c538651024d48c92259812271aaa3bc7386910a46c7b8650ee5848c95612e2267189302e2a692e23c9b9350ba21d1b08d9c62fc9788f42c46d7f0e339c2048594e1c61c63591326a59871a662e27b8779563423284bce3464911844b424d4b266694c091924a5649093a49c08fad614c9392e1ece32b65ec4597f2ae50c1a49d23223c868870fe09938c3f9133bc9b92f26611e7b8a751c0ba4082ea7e5c4143185472644287d2324b4ac88b04bd1b25a44ce310e1dcd295926a22c329190512749105d2fc47c979612ce5d49d90b17e4848c91326a6359506111503)))))))
(br 78
(br 130
(br 129
(k 8 21 0x1861f44184fa9661d631872d65f8598bf30c4797712e44d3507998656816c59a6abf879b360f6c6818ae223e072619672b650c418b343c58ccc92128a43d2f15909aa4e55cf327e19c908ad0632440c48d11627ca711f14f0835ec3494e29e7183e93e44ca5a8e0b310623c4b92111a51c3915a2c44f88b2969983b855d4b22c8784718b13c53c971862fc1169291321e30c8724c664c597f28a5ec8c94b2b609f47d7721627a4b83dace27a5e5430479e627ca28b14cc26aa795a2b289889890916a383089f186878a48beae25149e9474bc4b)
(k 7 22 0x6143d4916e19c9b94f3022b4494f70932444d52f28e24a799191331eeab879a42266524a394f1ee4b89b94725e7182b68c9e67785b97544c1bd2713d06f087b0e1395b49ca48398ee0c2b8861a262d649d810b315930d4b023c8b49c8997e30252c619261164ccef0a7a96214438ad16e1ec139c62b254cad8ba9475f452d4d15a4fd1906714720c4f89311e29c938c31de1354849f9990927984594f184bf89e86943c970934bd1f))
(br 66
(k 6 18 0x42d592d626c19c9316e6d4ca8ad029d0313ca386915a2655b0f65ec568c32d626c85a2604aa4afa1668783390e644d692d27a28a1094d)
(br 146
(br 150
(k 0 0 0x0)
(br 88
(k 6 16 0xa5b06564d78b89590aa51c9b94b47c4d49109aa06ab8f721a21d4f21608c8988193e46c9386f26e2dca390d1ee26c3516b26a3cca392f2b240d3b)
(k 8 26 0x1734cc1ed032ae21c10881a922fe44c8f8858674bf2b2819495f42dc8d1221e64995711346ca3aea3dc4d4a5a762b212246b924f8f32765245b89326651c458399ee584a297131a09e21246a961474d48711f24e0395644993540ca3881a923dc84afa1a881852cbf0e41095703921c7b90914b46c7701895a22c3784b04246ce498128e3cc6904f13b0c2ba94b65447c4ec692ae434848912926555f15926a46c4ed5f28a51c4b851d7549c2dc4594511a4243da962b2ab818441a063dc489093729783cd3528a564c6b922a8a5a6e22647ca593b21a46c859030b88a75f5591710932356b06724e5b80c4994d44d42d1811324bcac84217147ca489390e0ee7b89b2125684a0e65f45654b06f16e5f50b14315a5aca5a06206ab8f726e908be84b8f7206276499c92f24bc939450427989092751c0853517116e1bc1c89926a5242c8512b445)))
(br 18
(k 6 29 0x7d1324f4a78930620d4be86509ea88492b269459151724539994d4999710932345f50925a0494d4468555d45f469242212234ba8e2014c68ad)
(br 34
(k 7 21 0xa78b2c89994d4108a272427a9aa2625c3086189b0f64ec4988729e22d213362fab180629ea6ad289086100a4348493332a1544687d13c2c643c2788f2429a88d16e664b68551e64ccb131a1621857115724e1ec4d8930b140c4589aa7a4cca4a8e2367b869)
(br 86
(k 5 13 0x4b93227cb58a70c626c61827cc30e41cd1332a48458855)
(br 123
(k 5 9 0x879268d8499333cc3cc3514d44c5c50b16d424be949)
(br 210
(k 6 28 0x10330cb089b116144a585f87717e5e4b38c244c5923e1323890330227cc89590611449e99909ea06488244a7234651912c5353624ccca86931a5c484805)
(br 154
(k 8 22 0x40d1b08b0bf1c68d8ca52c9e92909391b40c25d2f09f4dca5a160bf47c97a9251c2448724e328972ce4dcb794b1665848da1e26c1c64c8b31064a47785f9e62343d89b24c24c8fa76085a065f87f29257c9b96f2ae25c9d94b2fe51d4f16f4340b252d032360849b95f48440c1664ca362369d88f86f27618c1a90e10eca837ad61323e90b13689827d0328e4a47790f21a46c8989b11f30cb103511347c8d93b052184184990b11f413c9e92911653c8692124c11a2cc652ce22cb089b1628788fad60e21447988f8720ca2988f16e1bc0d493021264a497e0fa18638c4690e538b643c3e8b30ce3cd790f655cc393b13642cac8390de25c5388b2d60f31844894706244c44c8d2fc245211dc2c68194721a42c47c85a1e0e2418f322613c55)
(k 6 17 0x58a36ca8e328e96853c94a36ab9272064f42785891a5f48483ea5e14d24c58a262061864cc931755eca79091734649395f2a64a48592d19453c42d2d21243949))))))))))
(k 7 25 0x49932bca264cc9792924e15a24a79a360cab383b89da2659d0f09b50c46cd509290f26c8509917949458887a5e4a49390624a46c8b242464828ac8a8a9263c245791324f45ba1620a554ab13b4242b4ac94716e24d2d0a692644c388b124e26cbf09b39c7788583928e24d4f)))))))
(br 97
(br 115
(br 93
(br 119
(k 6 20 0x4985928a5548507729c215190e2144214811562c6126849423224d84907709b4248791925a488b109311c27a87a9e10a3684d92b2d426d0d)
(br 143
(k 7 18 0x2e8a525c5084392629cb989a96b4f44f4f305123651841ab2051424718a11ac2841dca348c2942948508e8c8c88498b5aa65549d90a52cac92b0a2085424a1414126958971560c2328969464649107292e2445184094a48cb1084a460b42d48114a2c4828512b42c4439252c63954f)
(k 8 29 0xbf94724e0938fe4d8a14a421d3d06d484998938ba4247983cd4f40c2789091b11b21cac91921a4a4c78f329c0ba5392757c162a29092ea24c5095526651cac8429094f4a58a518e2d50f03284387621e4dace286238f30a649c6390314a1dc5a9460de5bc87a0a1362ba5644352b49c2f87714e08359c43d2b2424652315154c59c4ad0f4ec43c829271ca54d3310f3cc28e878b540c4ac671ac2b48dade49c1f85d3064d9572c25cca68150574aca393b29e13c1b58b07f4249e88d98340c4d49494d1422949d959524998518b14641fc53d230d62149990920c4250511b57c79ab60875e4b992528e4245bd8d2be232a8835a662949493d1624ac2f9591e6414e3)))
(br 90
(k 6 17 0x958a310e8785f0de53caf87f0a33bcac92708724d4b06b1fc4b92923604a4a4a30c24ec43d2b29e8f84b8ab14623c5994f13650cacace15a4a43188d92226ca397e2a226a54caf92b2768d92324e9081ed2343426503)
(br 134
(k 5 17 0x60d472ea494429461dcac94b10e1465d55110f25c5f91b12220ca792b)
(br 167
(k 6 18 0x1031368c92923e4cc2152b29cad88fa9623e4892712b12b47c9389b28e4cc9495b2c42c4b8a4631c929ca1624cca197928e4f43d89b2463bc369034845f8e3)
(br 114
(k 8 20 0xb127e49429d1b12927aad891162539052a65343287714a4a53307321e4992701744b9628791b26649cad9194ac24c4ad330de4a43e9660914ed2317e12924d0524228c4984d16f2364b9192524f44794e26625cb724614e25cb31051265281e848ae2256494d388f1fc5f95b2465882784991b0c64fca30d21b448c5b14e56a3e29a082a564a50f24a1468d92129c938a991b1194ecad94b09e94e958a9b7a1024b8359662b51f08f88a9190a12650c28d1b31c47c40d231334648492918e0a24993529a29547)
(k 8 26 0x4b4918b11e650cca97529627a9a92114a4149289186d1222b455a4e14a8d877877973151464928b10f3584a708794e50d3d13d1fc3381895a9988196b2963bc930a294e948c71061225f8b30910ee2c48c8bf15a24631c4885120a499bd08494654c8d8fe3224b88347c48ce3029c8d92913d59d0f06519c3b87986726c24d5b17e47c48ca506d2b440d2513524413529c6d644a303fac650c538831e640c24a0a1267188e09111f1dc47c82a3214e3085385e21e46c9307e1bc46c8f10f14ca30911e6aa8b08fe2ce3d84793f23640c299292c23cd4b1de2863389197e2ac598831c63992b))))))
(br 119
(br 93
(k 8 20 0x28a29486879852a1e4648f96128c156baa42146ac896a924a4969460d24e9612ae4ec718c6a3214a8f852a42565a51210d256452833b2a0d24e90d1272568796a05d5141dc4984e8a347c4ed0f29422c2d242564a6a7a08547c1ad0f5544ac8f9590ce49c47c9d2429a88f93b28a276528b506721465c7f0a123ca18938220ce22c3f8ab14a1584e89f0bab2e529452aa23ca1aae0b51442b87730e498288b514b4ecc7018ea8a3ecb88f0a65848c92b13619c4989d28d1308514e2749a9590ca01424c6f0c71263984709318e14a4287b05a458c88fe3224789b09d27c0c6428428ee27c478339262e8638770e6174510650ba48a0a0de10f53d3523e2f6828250a51dcb1)
(br 99
(k 5 17 0x91a764ecaea7a2844d89dac623ec09430874b447d6b14628ec589ea968788fa4e5243f957)
(br 81
(k 8 28 0x2662be4d49f94524e1dc49ca293f2be4a46f4fc499772c65145a935306ad894aa62ac2852309d52c2debaaa229a90843d1f2c52b0a616a4d847d2b2469688f92928a29687a8e08495f1094b49f89d4ac205ab0b61ec52d5112b5ac29c9116225a458ab47c90a7a27a4149492350c4f49386528e204a886733a26c3b9491565144f9e62922c50d0b5a1e49c4352d2fc4156115124e24ea592d3566744a5812a619c9f94515f51c29c7709928e49891a7a14e43c9587f25a1dc4994525251d3314b2c5190930ee584918ab0a64645f86507227c3f95121e4f42743fa964fd13)
(k 8 27 0x89899895a9659c23d470ce5247f09589355c26d2701bc4d4cc9f0359165454728671884889926bc88c8339268784997e1264385f84fa3e2767988b0b658c4f96f29224c55d2b29661cb5847c8b14224cc396e26d3312b1fc4fd2911f29a48509414a283289128a4b4429472569189f975434294798a123e898a59492de9a8ab95913e10a529350912844348c8ce0ce918bf1234b4a4a4e13d4d4799232b244c44d3b03113627c4594b2944cd2714b2321951f14214f4f4850a4a564cc9a92312249cc7849a7a26a4f4a591326611c9194d2b28f93b4141fc8f93b2c50f0918a552c9087d09214c3089991e25a5f8872d49d))))
(br 113
(br 143
(br 85
(k 3 3 0x929763549f)
(br 88
(k 5 19 0x1c45288316e2b448ae20fa9981390e48cc384f274a388108722c184a10bf1dc2fd270bf5549a8bb)
(br 99
(k 7 20 0x1eca516b52c2791b2261b45d8810b31162ec2ec9d21413c1cca7959414970bb31e418728bb2d420c20c3fa0a1b48d91312e5b8328510e61a438881106568599130a2aa83894213b29625cdb84d2de55419a0a4c8ab91b0f629eb18bb1424382683312d0710fc5b86d13a216158d604a4c84090e1ca4b8a689e4ec5d93e059564b587d25a2dca793b21646547)
(k 8 22 0x1c4970a52362364644281da9e27c5292e27e1ec2946b12b49c0d69989616c1a4ad26a51c4acf314b46c9d2dc212438aba0a458a58f32562789084ca325a82e8971aa4884ba7614a27455d052ec2965b92710e25c2e95528e2442dcf309e46d0b1592eca595524670cb89ab34e54c22aae5ac9d82ed574cc2ed6f05646c3d98724e89852832a9e2b426a8d820d2b0b63cca892e4e84e91b1b42945d0ee2164f9230348775ac8b12714a2743196b28e15c4f81fc7708e0ac3189f1ca1f41f89d1164b96a11b07e394b515a49cac9230de2944f86b10e1b47988b0e21e85a8389352742dd2911b29460d3f2b248c55d051ccbf))))
(k 7 29 0x12726cb716222ca19550c751d0b0ce4143b92112625c42c831225cc4aca11ca4ec8c849d0955c2fc51c55cb54fc4fd3b44c27e9086386744c948910ee4ac31d2d2921fcab95d0e648c9f05f8c742cae8970ba2c47294e105226639762167989390514219c9e951242394ab8bb25a4ec91a9e2469981220c24c97e3b8ad1365442689393a2bea785f94e2be428b10b72842fd1914924caa8afa5a3425d91318e157395232424ed1b))
(br 129
(br 135
(br 133
(k 7 23 0x2ec298bf12e2649ea4e24eb597753ca584396a28cbf84b9272465844d86d2aa5156716b136b181649d2b22c44884793e25c564bb10258caa89329c52c3598e09e93aac92316a21cb30a71465ecb99631765fc52d6b18e0a753cf326660d5116f2ea4f4798530b5564a588f8a24fd4705396703f53cb196f2c25545a8aa8da2045d89f5ac28a5628e5ac5f8871662d42d5550bf56458a5a14f5fd3b)
(br 143
(k 7 23 0x1c422c1c45889762c265992742e8b355d3511e28c5a8b58f620ab884f87f2ec29c3d8b569c3cd670a21574ac8989a95760c870ab99b21c3d85703f8aeb588f2662d6c5a4612e13e5648752c29eac94949c53ca592727a5445d98e10e5245d86d1132643e85db363cd47)
(k 8 23 0x21c28c5896314f29d7509b44ca797622cb983f14729e28b6e24ed093f14f48c23d4b2d610ec5843a6a4ac51cac85d55134e3945a8a544c21c9594e9d8a29352fc2ec93a9204d94644d470b14d4991664142749d9ca28c0ad2b29c4589197e13a1f87293e0c2a385392e13a638588fe0da2889314a414174529052ec4acc79192964d49193f2e644c9385117551cb38bf0544d49d9e616214a478a31972fe5d9050fe4ac62c21d2b1461aca718e5cc564a39a159c394510a712e294ab9592fc564f315c2b4529792e20f42fc35862244ae8b109b514aa8850fe414994f414eb3882a4e52c29d2d1462d44b91916744c25d7704989926cbd8bb0ca60c3585f2d60a523cb585f27c53a8e23224ea79e64ad33)))
(br 143
(br 90
(k 6 15 0x12122660c498ab90e4ac9f18ea58a32b253c8c84597e0a2439210fa1ec5093a0ee464958bf31a4b82e92b10e308ab)
(k 8 26 0x2ec11e4eab20d69182d8ee2a251835a160a52754705d20a498a889d10e49ca38fe1465185b0fe48c4f88117621cba8b9ac63295510526a294ad12614a4952d09115a9f8238b98b64b4e510508716c9187f1dc2c453d05464a704993a13a2647994e1167287b2262165984c88751c4792e17155c48ca51233954b13546ca98b18274911461223b87288724c56d7d1621ca3f8c59169a88f2ce2aeb88ad8933362c43f9632aa22c43ab22b228d2712b25c0d612651ab653cb18971e6a9851821d2339485a960a312655ca712b1dca59672b20ee799271271ca4580e24ea56174a494b2aa18462ce525c25c79aa6146274588f315a1464c87293e0a213282925194915ac5540fca32328d97e052a1653c4288752c524bb18713ea38b1aa61845c417c9f0ee51c2b89317629c308b348c4f55509954427c9713546cc70bb15a5545291b08a4944295312e09f28c3988542cab))
(k 8 31 0x28a06127a5f8c71e69384d17325ca794b232484998e509195928a394c192b12e3cd27161464b88c70965259930225c3d87d14228c438610ce244ac8bea92514728f34d42b2baa4252c9d13d55c4f5530a2ace4d4439492b62b6b789f1e654ca79762a649879aa24ec53c53c438e516a22cb599b1761fc4b86b49ca5853cc71462942e86b2fe9194926629e9593f51c2563941f9710ce3ccae9592a652cab92d2fc519191195449992117658814a4e8a31762fe8288715617ecd8f3266394ae95727e9392125a684c68a4af2514b89532aa52c9d9234945444ed0b46c4ac4f8999ca59811c9d13e4ac499712aa2d4b393b28e2ed13)))
(br 135
(k 7 20 0x4e95723642c518b712e63c9f88b13e2365ac4e92708542c2d88b1272dc3549747ca589da8644c1165b88f92e29ca296213a53ca106b0e5184459432ba174a59131066644089b142524c08d228e2a246c1ac7311b14e4790d03b236a7ace232bd88f8a211e45842a8611e8982949d2a24f89d93612e2d82991b284bb09d16e25c49d1f13e2044d8870e5244a48a12cc23628d1f073274bf)
(k 8 22 0x4145d92124a5389b11e2c4216c09732925093f49c49d4712744c458aba361425193b01cd0529c85893853946b1882a7e0e625cbf12744c2a63995b55c26a4945294653c398872aa44c1dc8146c27c4c87b12e26820a21c7324a4e9352aa124b709388316653c4793a244408612aa4583998108e20c3b8ad2aa2042e86d17e49c5396212e29a5249f839aaa8d85885b55c29c470d62aaa788b26649c4a4c593e729051164e90b30e46c6a877226174488a88e513a42c8d89e83d49ca30b723c1ac8709d16c558ac92e4fc8515527653c9e8912b223258aba24214a14a4fa321ec588a120a4cc4e84e90e13a478a485129e094e515744ca98479161aa8d94709d1aa4b9768f90d))))))
(br 106
(br 119
(br 113
(k 8 23 0x9796763cc093b2ae49c918abaaa7989f2e2134a38579334f4a782467995e4ad050f318415e4585794e2f29093b2b228c96891a7a4bc4f446d7953c14e4bd5715e2ac9693d4aca912d2922bc591052462bc48d792764f49105ba3628e555232ba7b807a95891544919473425a89e95724e52c5499d3021329986f16a17e308244b889f2aebc8b52849da261ee2664f4ae8a8aaa2845ac9110e2dc4f897a2614d26a4bcf32a652c5585d16e3dc6113313529a8d90513ebc8b1a8e25e3f89596a5184ed1313f4145b91b0724cc2655124e5785a8f32a51f)
(k 8 27 0x2ea24c9092f0e65e4ae94b12e54ca788c96141443caea7a20a4b83d90e20a9090d24e26a8d9e626c9b85188d57c4f48d97d28e57d2b0a327c1f4b70d654caf09583927a51810f28c909264345089e932234565052bc9794e49c8d87993652c2525786f2a429c6148c28cb508b14e21ca98fe24e2f64b4439430f34ec5095743c2a49707b12627a24c5d0c615ca88ae8d628ca98872bc24c91af227a90829c9ea1e3090d2960f314614c918592aa4cca746c5a87f04995e2665a93e26cb303287a15d0c249c3f88713e26c4ba522345289129ca397e1474f43b92b1332dc5f89b1e612659a262464ac798390c22fc5b8a72ac1cc26651a562be87895a8e21c9793b0a31268988f8ce23644cb513e1469394b087a665489705a8bf2c24a4aa95e2dc9d92b2ac28c5793b1362ad5d09153cf7))
(br 113
(br 123
(br 132
(k 7 16 0x15715ea98aba8e09f24ca324e16d2baa9a3e28e2d52309350c51c671711294aca3881136544b70244af2962044da4618c43aaa0ee50cbb1795245352d0ab93e51c958a897656c2994329a4b4b8a760992ea1e89b16e25c108592c6252a38611525c44d)
(k 8 25 0x52a524ec4997b28c57857a461fc1769194d14221d551292dc17e539160fe534a946c20c5f8bb1164fc671332445452b13e51c24c5b92f0911e6579532b22a69097d0a748ca592d1761733ccaf9132b24589f28ebc8544af1762684c93325652c918a11262de9d8bb16e9e8948612764f4aa9632562ec4c9494140bf3ccaa89346ca393f13e2acac92d11b4eca992e2c60bb2bcf325652c5f95f15f2dc969272a65f4a39592aa4f54f08d9334ec5b92317e13e2dc919512524bcab1521a12a255d5d09a2ac146978ab2b248cbeaf227c9e9051527985ba9e52c4f52b1768f88d9232e257c18d2f176252544af9591bca99471630a2484949475e42b8ab95627cb5))
(br 95
(k 8 23 0x9192723444c9391b27a14e20a489091165d84f0e65789189387a53c8d87f0b20949e85789e52c39a3e2ba4242e8a72161cc3d8b60af3cc970bb0e625c6916e4b44f4319291324981dd1f27c528378c21329f8fa2382caf625c958bb07d1541dc6d2c6072424730ba0b252824d091321fc3147c9389794e0849221ca923025743f92b12e4dc938bb0ba23e4f84c94e9481fc994f41dc8b0592524ac2793d0ba1fc418732bc2ad2d28c1dc5787323649c5384f0fa16346c948692924b4578732464acaa9271644b88592722c528bb10927cb5)
(br 133
(k 5 9 0x2564b4bc95112612c4194b27607d10223493a1225d1f)
(k 8 25 0x13d16e4aca39272529797d2964b48c9210c22a4459330af4dc2369388327e244bc9211562525b92d29c44c359550c24cc488a911b2f25393b25a22d230bca5e5a8155574bc92315763c63cbb2c64ed2f46cc092d29622c9994754448c798bb29622c99a0a12949d090bc9054bc9f0f325cbc9192c62ec9594f2bc464b513d52c9388492e4a44259305755115d4f4af1092ec9b8a884a2122657927e0bb2d54b5ac13f4f4559292bca5a0a0b52ec3f15d176204a788314a0665589304a1aca89e62762ec558812962448709116a3d821caf176554a904ad1910e574545092bc2764644c84d27c5096a2ac2ec7b2f23cc549272cc1e62a49aa5e4ec8992746c4a45d885072236ae8a914a14a24c9b95528e54d0924e132424871514cc508971192041224fa7a5186103795715e4189ea562468c84a57125625c408958c2848424a966c1529eaaa236a89472dd1f))))
(br 121
(br 93
(br 83
(k 8 22 0x684d09792d68db2e53c5f85ad572528689b2c22ce2fcaca3225ea183b8b19ee50c3489b25215cb091916653d2313b2324a455c692c64853d0b5aaea38ba95f28651c53d3b17ec084f4f741443d0b2661eea484cc8d90528eab90b1ee938234378b328e53476d212b21891912e22c2793320a11a9e83d1525e44384690f26649c82922578bc93d21e122a788ca6611927a2cd0f08e2ac9786314a135511191b458d290a342ca485ac2e84714aa88f7266524398b9b424a443852a9e8d80ee46485aa25343186504a46848a7a1a49486114625c398a510e084bf01c84d2349e97912e21c1dc912bd1f)
(k 7 26 0xab22c5790d1362cc51949236ae987072134a886110e464b395b28e4bc5f91f1264f4a390f09a5e4a4824aa227a52811042144174851160e24387b9021ec6f11b057a3e1c8a910e4882e8912369385f8c20912fd0b0f713e26c278872762bc8f266a785f9571562a4a59432ba26c3088b10a4142b88114619c87ad626650c97))
(k 8 30 0xc21322bc294958c20844394729625c9089f24c2881ec931c4236414a3926a484b8921b45748d15d15e4884ba162ba25d5715d2cc2bca790a13424c8b24e1165488d894999214c08970425748d8872f2484a896613d2cc8292725221c4187a1a47b95e26c2a48b13d2f23dc458971243684b8e642c5cc548c20ee2bc91102122a382e84095d0f49394915e2640ba0ad0f24e22c8d847214284a917e0d626e8d87b1324ac9328e0ee4acf70da5194e0392525ac2788d14e12452871122184bf0a31b450851a16214938a911655933))
(br 95
(k 8 26 0x2342ac84a46a894929a51ca18930d22a2388532a65d852a161fc0e497042c8d2125d89728e2dc12916122308859321764ad4f085a7a4d857c611322bd2908d1362444ca2621624e558fa25a0fe49827d1f0930c647c4f8ab2a626c93a5a4c83b845aba3e89192d21649c5da362a6a4849c612a29584c90f2562eca71532ba579462a242c4885cc3e9264b4ad9570931fc378672a657c6110b1a424cbb2b214718495830aa2564b89532be27ca50b993244cae88f2a625c348a32b20fcaf8a524247ca48af11627c8309126cb5)
(br 91
(k 7 15 0x2365449e82108319c899462264ac1088f0a92a68f84984991687a6625642c970b09714acab96725a555090a126c4ac4d85703124caf0832524cd470a7256a7847ca327c0c22049e905116b9899a2652c8588fb021244a50911e53c59)
(br 132
(k 7 27 0x25e5fca897110221cc1a5e21460d452ce2a2bf857a8e134aaa5623e5394d33a2fec08bfa2623e478bfac21512a6164549710ba24c52a3e554a296113651c2b946256a18959832865c4ae9612aa2a24d8a704212648c3394325eb98948ca9d894a9e2522ea4acb19532e25553b3425e4b3849a26276428a72be8584293b52448d2d)
(k 8 28 0x5cc0c63ba5e49cbe90d28e4ac6121605729295a52276b0894936134b512f14a8f92d2a250cbba365244d8812fa51c869592be0975250b0baa16534a98a94ed4f07714a292959561165789493e12d25e2c28791f5449491e0a9830ae68d9491365a92b15d4a5a111b21691855c91b0e2b2969cd0d22aeae83bb2e2c643485b42216a78b392d11e14c8788d29227d7912323657891a3e2762f291a4212f216308110a627c349022164d8468a790250c4d09f584a70ac98f61c9496f28a48c9388faba2bc9094710b53ca996314f24caba7a27630eab9271065249090b41423c0ee3296a42c2981104a0a22693b13e28c4d8af2560e513)))))))
(br 95
(br 115
(br 88
(k 6 19 0x2a8990834d4a7891a5651c949272ea26a868bb0fe4b446d1b2a65d93727e4bc939210aa38c3b89f12340d2515a12546ce523e464244928bb414494a5)
(br 56
(k 7 22 0x29a4a4b7a3647cc687f20a51c24c478c714a26c4c891063a36414938870a52ec6110518c4fa4a1e672881a9e2525787192b4f423ca911b5441e87238c2a8610da1fc478990a528c488bc9ca1465785d9361769489495214a558439710ab46c9f9290a338c2b8719ee264418af24c2ac91a4e1c69693d4242ec4684520a4fc6387324e1ac3e8a31561fc8191b1c64a519)
(br 16
(k 7 24 0x10e1225d8f709920c5584d95e2dc0fa1c85d8c215c4189b29a144318ab0948ba578c70c72645b9260725682946f14e9e84c8c27185713648ca589316a0e44f95526a3942a89189f17424c4894e0ba7984994a2129e85aa061224f4948a72ec569461c6184958e50a52528d88711b26c1f4ab15a2ec1849104897640c418af27a1f44c8a33cd8d)
(br 48
(k 7 25 0x3cc52a3e4a49e88d9ee1bc548e30f62ac849270fe20ca320608492620c6524a5d85d9361365a83685592328e1bc438722eca795114e14e24c5d1362d4910a511414e1ecb59522ac928d21c614a4987f11e1451942e905244439321063944c89b2064f479852879a5251c7b93d2d6548ab4ac0fa264a587b01324ca30d24ac7289b14a23cb704394a1064c87d206394c7)
(k 8 26 0x165350e5244918919ee26aa68c715e23e43a364343cd47031a123cc5594d26a718918e340c4d4494351443ccad8549762ac439270f32350505501751b4d4818551c648823647d3529cad0a7114244a309191b0e5090bb194234a506f31c2be8484a08a4c8174129321945d96a0ba2645a85a84a132468a2a88498990a39328487193e4d4424ab23243482849936302959511ca4d441926574be9470ce53c3d86f05a17420c799321462644996e2d452c9f13616a958620fa38ca58a90e61fc1f5250ba2565a90d1a44944c95a2de0fa8d82793227c5594e16a5d81529183123e4ad7126a15113e26c5488728a369766345691920a46a5203138c8c87994e49c3942aa4652c95828d231522ec4788724e8181891f29648c5d9351ca0a2568a925640c111194853d)))))
(br 113
(br 129
(k 8 21 0x1ca2942bcad2c650c9b88311f5eca789bab620aaa92118e1ca1532643948b6449288703949c30854af64dc539562ae2649f2360aac894f4d43086513a24453c23a0a126a28418a317424cc71521521745694f29447ce511b1cc2ac2ad4b49421cbb12b16252caa95d26e0fa728c711f12152c958d629c494bb11f4f49f06386324c3987d2ce44c9b85114e49c908bb2d52f0a528a53c5a9350a72ee4d52b04eaee29c63a0a09d20a9790e07ea9863ab213246c6388b12e4b45312b174939370ad55423e4c92f18e22c9b89113e49ca30a32ad0b)
(br 87
(k 7 23 0x22c93855aba53c12258a4a2464385d9e646c4d4a712e28c5749904b152128e509112e46c798aa0bb2c437913174414ad0f311648c5da8e2265745d91b0e69789a90529e29c3902ca3644c4892515a31ca994726e26446c9709611b3cc4c90528e31c7287f24ab59090d613245872956498798a79764ac568a32a651c89897097264278a71524249d0b11ca2644ea3225625cb5)
(br 143
(br 59
(k 8 25 0x1231052642ec54956212ae8871471769282ca6a1322a5551231f45752f1132d449c4e97124a21caa94712e1644c92318e8583e9ca2261bc8287b16a4241bcbb0ce1cc4b88727c24e4e81547113a4bc4394a25c9484213e2742288b16a2a52105a9760b50f49920a1f4728a209916a9786746c09c9e90b2361fc912fa5a8a528e1a43e8c715225c3888b0ac4e86310631c3d90507e1c43e88b24c1ece510e1462e9231761267b852956246338518e63082651b15227c7b8bb1564a49584ba164f446c9794d15251ca987b95642c918bb2563084caae7989788b23652c9390b1565883f84f92b2120845588314a1eca311a2d6274419522c4df88724e1bcb709103126424c418f3105674728bb0f62dca38ab1845744b03096a1085110e22c9393d1621c519)
(br 31
(k 8 25 0x974249f12654c8990b0ce82e8a2849532161e845a7a2522286f1092d415a1e86f0ce28c5a84206927c0d20d23e93eb588d0de19c5192710e4e8ae9712964c83e83493a90852aa20bb58ca788724e1382c86913225cae86f10e49c1396e12e42d1b0b3a364ac858bb3cc0fa2749310e1a44c87b07b28c5a8c70b719c5d88b18414a8d88991b1526392b29e14a5da5e0a795d1c43d2361164e892a5e25e4c86b0f71f49690b24e5886fcf71761ee459350a921c938930a3294589562ba544558bb0ba1b49697513a0fa308992fa4ac4688b20a16aa68b128e4f519)
(br 91
(k 6 15 0x4e87f15625c2944c9060842743112620a2a42a4f74ac5181fc9707d1064992711a52c3d8a509d1a4ae8b213a4f8d21743d8830a92363e89f15a294188a30de4bc2a55d162464e5)
(k 8 22 0x1269187f06952c4895325612e246498710d24f8259062b4c709919c358a9a56ab82ae639268c82a5470ce9f85449ba46534b195329e18c379ee1570e60b87b2c431ca597725651c4383dac62c452a1624a938488b546c14f24c8d90b31d2f1192ec1ec3e89593220a4587f1ee1cca31250949ee18c9f92619c44ca309ba36ae88d8f61268c851a162ecf305486149437909132244519561ee28c394a518e1cc54819aba146a58bb10b0f6588bd916152558aa8a529e425511831354a51b06b2d464c4e83d0ad46c3e8630562ec398a79e61fc22c9a87f0e653d570f31761cc3f90e1b45912729642c5d85aa362ba8c88b2b24d4184690fe41851cb124e52c8c90916a17467030a361bcb78911462ba3d86d0e618c958a9176146558b14bc5b))))
(br 73
(k 8 26 0x5c54b2b62ac958870e6296ae87b15d3cc778b9ab215651d19286212538a5a5227eb5851a4a53ca48468ab8a3122798b511621d1b11b4b427a1ccae9ee51ca596b14e13218c399472e65a88729e9182649488b15a1c45892122627c7992e85828cf30e61fcab8f709d2dca68ab14954c778859160ae4f85696a48c3cc44ca351c5255525a9b8ab89b8a729e21c5b8b146c2b44acb55bca985a9de14e0ee5a88daba53c4393724a4849183b2a63bc5887a1468285aa322561fca494f24a54c7793a13a3188593e97848c7109952c52d810d64648d95511b1ec7794921621651885a5a4dcc7)
(k 8 25 0xc4858c709d27caa8f31ee2ec4b16e48c55cf32261ec468c7176394234a92421491cc6390e1c45149109d1f42a8849232262ec9f1dc08d2a5572422dc3885b15a28c488992ac24e8589d10b514a794d048c9baf22752542472a5a027c7718e4dc53897122859091eea495909f48c568a90fa44c9092d2d41cc9188315225c4f87109f0f71c45191b1ca5247983d9572640c4a711b31c13a539763b88d8f31ee4bd5d0730f625d1312353c42ca88e526e24a798bb1ee44c4b4798fa0e2418b625e20c4f8f72460441084193a44c4b96a52821c5b88b1762ac4f85d1252944b8a72163b96204e8f716eab95313258c4593f26e21c898c714625c7729e14631d0b4140ba13a5292d0aa22d5729a1bc1a83b96a2344c97d08a414d8853b2a09912f29c378910aa2d47720a28c459235ad19)))))
(br 119
(k 7 26 0x2364e8974bc5390d25260c82943256524a58ab24e43c8497626c63853c538551327995e0a7274a496e3dc2eca48af27e4dc9394b51c4ac798bb54c1262ed1b11b13f4a48289b2564649093713a7993d29650ca30b126a2943e857a1213ac08498af3dc5da260a72ecbc95913d57d2d0af1e64ac5b89f14a53ca38b148c123264a487d2aa564a68912be51cf713e2ae898870a52ecb5)
(br 123
(br 87
(k 6 19 0x8b11ea290527a4dc9589293629c5189929253c07d2ac9592548c4b8a93cc2ad4d0ab5642c54714f12b2ac2362c89128e25c879e609922c8d92b122898c724c2b43e8f308b53ca88990ab43482aa60fe48cb5)
(br 143
(k 7 23 0x5289f2ec3985b1462649289312355c56d3716e2a2212aa9192ac4945755526e899271234ac3cd490f34fc2325da9e0a79e6829135344acaa8bb52c14ea687f12249c6388b17628cad8a6aae52cc184689d524899372a25551b0e512253c5743094f12225cf32462baa592b1762264590554c44c22651a46226a594f24e46cb5)
(br 121
(k 7 20 0x9d11a2444c8ee26c20a4654f26e18c29ca313e4fc2655d2aa2949310b49431e4944f89127e4986d0bb137574a993f524b113a57cac8a50ce1b45b967132176ab95327ea792b05d8ab1263b95d1461a4a75cc1ad24cc795f0da18c5d93a5d45b8ab2aa574418e552c24a2ec3995114b5743594d24ca991b25631e5389b25c28c488728488b253c4d87293a4ac3955713e2ec9316c29ca9)
(br 73
(k 8 27 0x288a89470610e64593f2aa2aea595912e8992112318c5cc2ec8b60c0ae9190d4a455d371130bb2de48439a4643ca690d28c51d190a526c48d2d04c97114eb987f1166545848f122144ac84fa9a29a5c57515115129ab68ad17627c2892116d52c9f94f2b2132b896a14d264a32aa85863c918a3226574a193730622c9925655d1b1472b24fc899230bb4947284584f18c95891aae27c42ca72ba5882eac64fc9b88d14e9488b1462c6319770e62ec4b88da9a29e959512ae574ac9551ca60d4908992e564588732aa234ae94f2362b4a58e524655c4d84b96f25626c3994b274b70958911ca3087317655c4d93f12e1224acaa9572b260c9ba92828b19572924fc22ce52165585a812ebcae64b4ca8b717618c46d4f2c68592123213246d1318e574294e5099414aa8b98bb122154a59371ca15c9596208d93252d131ca2dc399372924a482aae13255825c9593253c5d95d22d53)
(k 8 26 0x14728c7713264c9f9272a24dc5890f21a53c4d977306564a68b7286968690b507224a116968d225a5d84e91a0fab184b48b2dc26ca50a52c4176349562b2494a308b29a8485a830ac612ca588d2e625a5d88b11e2c452ca8a463b845a9e8585b85592316e3098d195274aa84e94a0ee1c9510b72345885b46c2928597920a2c45595d246a98176544a394b21223c4188b1dc5a91948c8793f16e62cbb85ba5650c2ed492a653c4caae17622c4c90909f2d513)))))
(br 87
(k 7 28 0x11b21a43ca69572ea5648f962414519290f613a29c730b125c548e53cc242589032de55c9b9274942c49f89d24256cb183d14648ca784f51c0e455a261625d86f21222c3587f01ccae89b0f61bcbb88a13c1889106a29c828398972067292528e0b25d9e64dc8488b156498b5)
(br 69
(k 0 0 0x0)
(br 132
(k 0 0 0x0)
(br 141
(k 8 27 0xbb14a21c3f90f0fa234b78a9146244a71320f309681a169784c8ba14e5882ecf35ac5246f058a0655cb787f14e2d84e96e1832be534ae9572d679a6e029c9b89e40c5914f14614e978b1206554ae8ee4acf30de2ec9310349412242c398ab10e4bcaf9491291365195d0d22a4f30de1fc53a7e49c3cc132244929532562b4a324c5d94d15f53c176188a529a1cc9d0fe24a244b10a884c90b53ca495509d2c4f329aba810e20cb73cc4b92f0fe1e64687b09d2ec2649313553455891162538274a696e2c4a98912261623d8bb0fe12929a7994f13543c8c94b2a6499ca8f85da5a2aa2ecb5)
(br 90
(k 3 3 0x1322744f8bb)
(br 150
(k 3 4 0x1372c643caa8bb)
(br 114
(k 6 21 0x3ccb10fa2a45b89127e50c2d8799065394b136484939231462ac47d250bb44c40d2b0fe18b25225c9589494f29c2986f12b4f425d471364fca58bb24a798ab1032c493)
(br 73
(k 8 30 0x23e4395721e4654f1570c49197711f1cc1ac9f40c40d3d06e2dc1cc970974a40d20c4a686312248497a964ac8fae61514d48594324a5b4b094513656c3992125252ca6b0228a5d93a0f4a495d1571bc26e52cba92f5744e85dd1f2642b84ca1e13a5b8a5a7a132378bb13725c9594624a2dca58519254dc47c9714f54453d5709d43c9e8aa07d09e8788313e23460c552a6574c71250972643e84c84ea1e5192b10f55d4704511a2942194e092a065cc17d0f31614c5694328c378872264ac4d9570fe2c4a7855c2644954f2b2819213cc5189b2262e62c49590b23ea596f0de5249d15629d3f)
(br 135
(k 7 28 0x13c538870aa184ac85d40c4b83f0d21ec368a90a727c832ba44c3992b0832ec2649116e1fc58816252c9d2166042c48fa065544b95d0f6798992561fc7d08185f2264c8b72561fc4f8bb28c3cc5493611f0a742c3494f10e234f30aa2dc4892b0fe27549)
(k 8 34 0x21624a564399212ba58cab8c706214e2ae29c399532d658c358a324a4e88598e52d1f0a726c27d2706393227a4aca724a13e8592748c1ac53cf34dc5ac47d252c50325221613555d4f2b21b44f85d0ce25c398552c61ac3ea3e51429ca340ca595d18e29605b274358c70874ac58a06978a5a522963d9271dc23e85a8e25614e2c44c86f0aa1ec9394b47d1901cd0329620cf30f63485195606723423e9284692918b47c0f8871561cca29472321ec1084394a25ca70a750c1568f8c22fa42ca29292baa494b3cc47cb124e4acbb04e8ee2ed0d11f20642c40cbb24e89828c56c859532e65149e8692564bc9492116e44caf959296132ab94721a4e8b5a927989b1561bcae8a74fc18c7f))))))))))))))
(br 115
(br 129
(k 4 9 0x14746c928ad28e2d4939192a24f4e3)
(k 8 25 0x418c27b846cf726cb593524a24a24d470933942644d0f71063589f0a50e287b30613c6111f2350925227c3786d0612147784d9bb43424c532ec2ec4289711e26443c5d9261ecab84f26e5a829626c418bb3dc57a460613dc4bc5193b0a61ecb097653493a1210ec68438f74a4278878d617690848cbb434b313b16a176918992b428e212a89292f249c2986f2ed4f12912929e9198d4642867b8359764dc278ef23e27ca38fe23e82894882a1215abc88489e4b44a5251630ce908612b614a2d4ab86f29e5d882a6e56427c8490e31a53ca392111b4a4a88b513b0c224cb898b176849ee0c246c4c9474bc2eca79de13b28e2ec8f9ee564a592f48c4a42d4bb49c0e62128293558caa9230f76344f8bb15520aa7827d2551c5555110949c8323271871b0e544969432b643c7b8b71261fd091055ac2994512f264ab9192424fc25238c9d932918718d625238c9f96b2424d92707f52d3d))
(br 113
(br 91
(k 8 23 0x9195f2de136a38499232127b93f0d60af26c8da2610551c7b1133bc56a9e72a363bc3d89b0e662ca99472d61ca919130f7494a4892ade9789093f12615c58c8324a51c55d2325a4dc8987f1de2b54b07d2de4b49195927a484a390924a938928232466542757513249ca991b1634d40c4a512f29a48c4087f16b414a7927394348b58a3a964bc5292344d1f0ae90653c54c9ea12226425230308fad0882a4aaa8252528fa8c89688fa128581ac7d10928458d5f1254bc42d3711f1ec15c3714a524378a6a5a0fa7b8af0d22164c88fa322969194f09926c9f)
(br 82
(k 8 24 0x8f90925a40cb883d1529e8870a94a44987d06c4849022a53d0fa58c00840a524dc9f0570944a44248111a1f4498220a34a549091a7a4a43e86f09258c498e513d51c438a921425e9d90b13e24c3e8358f628c949630a7212a488754442450c27ca94a437884a7a0312ec969660fa4381892f5442a44b5514642c6568b521285abe13e29c7290b226176458b52744148f8f65d91b2963dc1bc8708725ea4843a0644c13c4f48524c464428bb15c2d41305a926258ab8bb14c178b79462a41e90b1844641ec72a0a49c8d90905744c858531ee28c1265193e0314f4ad08110a0727286f03a27c5690e1083e92d20615c8990b28425ea795723e25c62c932062468c872a0a1761bc8707d51c55c1ed1f0399ca438ad0b607e1fc5186f24d0921614220a848a32166349e9510924642d614c5744c7b86f0d240c9f1c454499)
(br 79
(k 8 27 0xfa5aaa228c4c8691422769ea261ec4e8a3a9e226908339051451c44c89d8f60fa2744c94529eb593d40c4d8bb0aca264583ea5a11f4ec358bb11692840a3210625e3d94e276378a889d94d1255c52f28e464a784d5031ec5d93d14e1c8a797957c2fa829254a424c2aece8b1a0a20caf8a347c298408fe51444caf14d4b4a789da7e1bca1a1223e5745a94711342457d19132212518af91625e4d89ba867b89297107d08b2749331a23eaa84b95a2345088f87b264154829351342646907b081484509131325a813a23a5e4dc4089da8e4f4a8a0629d0b125092aae388438bb4249a93707d2169785495a0cc3796b08c9ee5a89e9292a24dc90aba25a538a593255420a548f62ae2968f87b2d642ca193725e2aaa892d1cd23)
(k 7 19 0x8f87b58d050be1bc194ab9ee49c518a587b5ec19caba4653c24d034145a9510671de26c378a30fa89824c6728a1ecc993d1468489728646493a8e25e28c296979ee18c91a360f644c3795a4a48991912e49d470ef0944295f2a64bc2580de4bc6519c9308355c12e8295a07b2b47306120a4f4379511062349395d23246c9a87348c4944182895aaa90e1b121d0b))))
(br 119
(k 7 22 0x1ee48c27a3089b3dc3695911a1c42887b574a380ca9da265ad091234a444c7d2322523dd4f0b32265a8a399913d0930424d9053dc4ec6f17160c415291232d64e88da9e10e3d9192650f0919051468794e1263f88d83d8a112644d2f24e3dcbe89da0a0f68794714652cbb)
(br 129
(k 8 23 0x3b97620a13a4f813e4ea0a5d94e144228b50fa12528e4f8af0b547caa88d08a1843e8d610b27c8295a09313c8f93223e5984f96b14a53c5e4b314e19c9b92f30227c4784f2c24989b0a52ec35a0a276ae89796a09342cae8bb1450f09b27654c92a261761ac8989b13e22647c2ec431025a91b09354447c7d0e62bc1f4b321c0a48fa8293d28652c4d92d2648d91307d12c10e13a8292d24a46d4f15e26c8c9432265849d85388990507a5d4610651c4548a110221cac8554f4931250e41054f4990c25449388fab646c1c8fe10e4f5210a724a5641c87d1261fc8d13b16a358bb20c42c19ca715e232499772b24bc24c24ca72d6a38409061ac9284c91927c27a42d792aa5748715a2eca3)
(br 91
(k 6 20 0x5990f25a5245785f27e59c296928a547c4795315751c56c8996d26c47c92aaa0a11f422c9b20a59cb093d13a7285192327c6646f09b424568b98ad16642492a16116664534a98ca57d4f)
(k 8 26 0x2121ca1688f96a4944946513b1761c88995e0ca1c43e9261ca151204b527aa685a8d20b51ca4094e08f14e85a0a226049a1e9191f44c509292be4bc835f41154b10f46c43d3b0b5204378634b553422687b221475d50b10b27c43c499456542eaa3b5a10a6553d0652265689d88591f27e52ca495731a5fc8c92515aad893414990359764642385f10a1dc20a4949f26c8d8832341230ca8793723e4988789b21ca988f8c62c689891a4a15cb312d10542c0ca0ca4d8562bab681594e14e92844c499232c628d0f46d3b09d843976baaae10e23c979632cc6044f44d82a1941c4bb1464b46312527644d1f1132761468f96d11355c59d8306311c54c5f0931f4425050bb2cc42c3396a1bc5713b4a411952c569630a75445193d28691851a7609e3788d8d60b329d0b10b4dc46d7f0a351d5f0a308514324c24ca709b2cc24d1315147c42c8d90e87887a322b4992942943788306514e9d97d28e54d4f))))))))))))),
(br 119
(br 143
(k 7 21 0xbb24e4e8e32b62aca582387613a1744a97613a3f843c5588e4587d10f16f49c0d96716e29cae88f17651882a4a565910e365c9f8175272ba4849f879276184a584d46411652c378b738c3f8a32aa0e3274bb2b62325593b25624c8796f2d41469e887a562bcae8ae9c62d45f51948c4ac5a92316e29c5087711928c5acaf31623c9d879956256c08948bea4e4588c8ab574574e369c1221fcbf86121e33c93a264f42b2899462de5d89293a4ad39)
(br 157
(k 7 19 0x9d1a62969ca26246574af1394145845795355451c9990d2ba38ca99064a45dd1915d1a67984cd4738e5dca18932de22682953113434559760b521c21c4887b2540748f1474650f10f25219c9f82bd775bd2b1192be38cbb1a62649c88b2b62ac1dc6f13346459a2652c274409e64a423c8c96b2e25749c96f13551d0f19eab82ba4e5232bcaa90f25648467861156464a7)
(br 171
(k 7 23 0x4655319b2ecb195910523254c79a6629aaa84ad4d4840ee584a996a2bc678f351c1a6b78ba22615e8c96f1a52d4aca4e0ac976275134e44ccbda520b5464b79611a64a446547089aa682959102499351452dea785092b50d774ad3d1b6174488b528a464ae9392be5642d96324e1765794711e14d4f4a28bf44c2fcf343c2d4204a9929634ba9432b227487a9621e9f87194714752d25)
(k 8 23 0x30e9e8919c6898b72f629c8c96308ca6679853a0a13a2ed2b12307a4657712353c9282d82590648cb58bb26a28c8289a9562fa928caab29385f53313d49c9594514e22d0f15114e53c9992729a2728693516b58c79886a1e21e21e93a5231a9588792b14e1d81d98d2ec14c8688f5dc21c3b88f2ee59c5394624e176879231464ac21c811562467189d06f56c9c82ec611c6828c389521e5a82b637a4e29a9997718a8994215e4a438d054945dca78e32ce2d4698a7a46226578a719e50c9aa420f32bc5d8bf1060a31b44c877226314528ce484264491025741463687d12a53d4b050a265a8518c22462d8b79260da20447a1e0da4596e5788b1365d4478db0b556c5d8d308a5442f84f09d18449d6310f52c44c9324a09d19e5344aa265149284535a57d3929e0c29497b51d81))))
(br 135
(br 129
(br 143
(k 5 15 0x2fc8f15e42c870bf25c2ed5706b15c20843a5615a409470a546448d3d0bf33c658a7)
(k 8 28 0x12327642c998a31cc8989e8bf29e5bc7992324e21c2bd8b09352c9d824c950ea2461e8492de4b4bb15a2b22ec4b8f33165f49d88703392218d6f26c2bcb782f2fa62c6295717e5a8438972cc8585d946478358bf2264ec4da561662fccf49cb59350f60bc4985727e2de2d6938a10f62cd2b2725e4a58a795148c9d895aae4641364b93944c42c49d6f1bc26c958a30f655c4b90e15a21c518a894b0734ac4393919c5993b0de68c898d612e21c368a114649c959391365d8939233065dcb586b1662b49593b4cc1ac4b56724e57853c93ade11e89889aae2948c89da5a1ac958dc9232fc59c8992e4e4a2a7a2b22ce4b44ed7538228a9e89e95a4d48f2ae5ac5f4f305aa267286b146a3844c85a4e6793a16b1a69580f626a5634c811322b434c51d4546448ca6a5a27a5795917323c174bf16653860c8f08111923c9a8c508f26c569463cc8284899e5dc4584796a55ccb))
(br 121
(k 7 20 0x14e28466cb711328c2949d8fa14e8689714d2fc29cd353cc18a327e2b4c58a52e649ca393927a42d2d0bf14f535450b723e5d84fd6b28e29e9687297e21ac788dace0e6938b717657824e5093a39451d2d216a188f94f1a64cc51c7b13652c5d8cda162a2af9435f412a9481791e2444ed0d095464cb16123e13465832d5143559)
(br 109
(k 8 31 0x13928a1e48f0e61f4af073254a586109e2ec408a309495e4582269c8d5a7a4a49595e1842bd2d1761cc4089c93a13c7f091a7213c4e8bb08f4b42306720c568a39361292bd3b04795e32cab89a0af0f228d472841fc338a897e52c6293314632c4d90b0fc22c338a110213c4e8611ca1cc9d8a315a2ec4192d16c4a4a38d5a665acb182b97e42c4fca390d44c53d1b1714ac51ccb13d17e1b8578ce06c53c99146498a5a3211e19c6f09d2cc25a5f9471024a4458a329e44c418b3136938252ab94d24c4788c896266232958e54b43947f07297e2d84992b4ec17e44caf3025649696f0f64a8394933145bca11510e22849990b25251c4c84f11923cb58be1ca16c5089323259896a4e09a5149b1464b895820d2b1365095907d2bc208ad09b46423c7f0410af4ac8c8ad10626d1311b216c784d88108115e4644d87b0da4a87314223c5693d32c4344d97e16c2e21fc9d2ccb7)
(br 71
(k 3 4 0x2dcbf28e5a89b)
(br 73
(k 7 28 0x4aca71cc1a65392b46c7288dade2d4bb87f14313d23624457a565f86996f31e6dcd29932baa288b028c572ae20ca710e63cbb88b16a1fc4f16f2742bd3928e43421c812962ec4b49d0fe1f485a5663c1cc8b08b694c99472ba2048693f0d34cc8c869a362b45748316b2ec2553929626c8f9132dc59897)
(k 8 25 0x46c9c89d11b1cc9593d2b214e6599302d8950f49c93d1022748c8872ee9d8abade0d32460fc4e8e62bcac90d1024cd2d28e0d31328d93921a1eca28810ce28c5a89d07e51c610a71464e42b90d102394338911160fcab8b513a2788c8af0e62744d29628e5d91f24e25d1b46ca724e55c2fc3f12920c465730d623e5993928e34c9e96f276236a188c9475144ed0d05b21a46c5f93623e46c5fa26226b084d4910ce16f2549c8750f21eca38912d4238ad32c1ac6587317629cb384ea3e23e8d88b2bccf0414af1765bc9190b2b251c949a652c4f5130d32fc568b323e26cb70538af0322cc9991f1cca58419761a65188b086a56584a191f0be0f4b52720e24e89c81d1e44d92715a25ca1))))))
(br 103
(br 121
(k 8 24 0x1031254945793a55caf8e32961d4728c52aa18a8cab217b296aca262aea288f8a7a9a8d85785fa3e9494301cd1b1c625a5a2b28685ac5acaf46c5188f91e272718968e356446d0d0e328a2be8daae25a53c899ca2e8a78a790d1741751f13a4a53b2ec7282e8f220c395670750ec65c9711f106ab88186a12e1d44511b29c1ca2d8ce27e2eca789115a3b84b8bb5542754508325440c4705b28c3e853c9534c629432041463e90d057a26928c513334caa8579ca28a4645150d2744652917e50d47083206244cb)
(br 113
(k 7 20 0x1dc2b55546c9697d2b241486919216236b188591614d42c898c528a5f49495726a54c72a4e12212e1ec83394ab9351555648c91e2aa298a58e21f45582e95e17e4c848ac611e4384b93a2b446c4b4e549d1f11f2fa49d3908b15e19cb594325a4cd470af0af46ccb)
(k 8 29 0x13f23e37253ccb88db0e5149105f9224b81508f1344194b11f60421c4183f26622c4b93a12e564c197b2661fcb785b22650c3384f11f21cbb08f976b989f93d4b447c47c832ce514b094f31e5cc1189b11e21ac69131669385689129c4f4a79a6858e527255c0ad2713254c9a95a22c4ed710ba1ac658770cb2d449ca71675fc4b8d314f3944cc1753f44c42da10a9a362b49a8b1a4e5357d1254e427a89ab255c2745f53915758cb8a4215a1d45a9274642424145f50b0ee46c96893a6655c8f2ec1ca2ec53c7754cb58cb1661ca5f8a704158c4ccca8359ca5654d163176395251325d446c264bf42c254ab03baa6568cd98a0de828488e51765fd350b54e455c9c8c526a4647d47d03045127081196bb93d25a47cba889a8a23ee294f0b229c4c862865aea26a8f8e528a1ca8991e818252864949490d51c2368f92729e32c4e4732ae51c4645d85f2744190d14e4a4af)))
(br 143
(br 121
(k 8 32 0xbf11b27e0e62d9272ea4f41cd4d2743587b1252ec4fc5d8ba23685846d6b21621c910bf51c9d84e88197eac849c8ca363e8969470fa5641cc9d22c5645f95306c24e4e95f10251caa9252b21ec2781b116244ae90309525c6285d5f42dca988e16e3953911b2be25cac83981d8544bf54d1b1741c49393a69d1b0da3143e92b2ba4f43d87912223c4b9752a257c3910e09554c9288f13a4f45d9592a25b8e511b16e0f23b88daae2b2938372942944788e11b17513039ad62dd050872d69d82e91951c58c9d92b08f2ec9f91324e14a8d89597e24ea79c617627493a725789c9192066580b754caf1765f4408a12b25cc5693b27a51c1fabe25c9c98728c15e5d49518a09f8992b220caf5ac59838916284308910fa0e64e8ad11e25c658962045195615629aaf8cb34e5f49e93924a23cd093b16b1f48298f14a2dca395929c2941cc970972dc9e9730b75742dd27146204929471ca2ed29)
(br 91
(k 6 22 0x25c5d95524e44c9f8af03e95e4188989214d274e513312b2bc4b87b1e42ec5b0af32c25c41a1605aa9a8c99d29e4945293f2aa12c7290b26a8d8b8a721712364e95a7195b0fe254458a3)
(br 133
(k 5 15 0x38c9597e4b8ad2fe24e40c8f12d51c2745a90e17e9182fd2727a51c7f0b532c39881156196948bb)
(br 64
(k 2 1 0x8d8e5)
(br 101
(k 5 18 0x7511e254af0b252c308a10488952bd2b12b28cbf9392524384b1260da41947163146538ad)
(k 8 29 0x15f1c5510e612e958770922d6299232965f8b5122236aa84d51b33a4c8a59872762e9632723162e25f8532ce1ac9d89aa368984b9132ec2bc61c5f92e15eb89630c22ec2e939226bb85a8772ee59c359636cc4ac4ad1b12b58c57cbb2968c807a89aae1acd393924658ca592b17653d470af10509a2ed5707e15e8d90e16a16a1f9392c616c438f61192fc2bd1b26a5649c8bb49c2aa464af2a24942bd0518a4fc968b512e1ecab06b11b09d27a13a38a562a653491893394bf0e524e47848c9595e11e728ee15e2742bce50b61bc23c752b24389585349a97e8d95718f52c4b57f12b414ac92e2562447b1594e411e439761530b22641648f275470911765dc1f92b236096ab88d92e2ccab40c1514acaf29c46c2a65f91b16623c5284e93d2369a96b053d352fcae8a52664f496a4e51d032721c68984d1421dcac95a2a60d64e83b9561cc51d2b1762b429d1b29625ca3))))))
(br 157
(k 0 0 0x0)
(br 147
(br 129
(k 7 24 0xb50e529a9e97d2b20c1a264ac4727a08f1761dc33256b98ac92e26a5f8ad8e64b44f50513349420a47a465786296627228e48c3d91e4ac7294e26a2dea692d27e564be9532ac584458de5344c95d2e64f453d4534e5649192d14e5f87710e23c798bb28e25d0b051a8a5bca7923156408a69451ca3cc8c8b32ae54c8992b18a4fd1b)
(br 133
(k 6 20 0xb38ad2fc2b53f17617e4392916f48cbe843a9e4145adab0db63c5595f11e5fc518969e61292dcaf92b122b98a7)
(k 8 30 0xbe95e25d470de3145d8ad27a20c39881037a564f44b8832de2fcb716652c8c93f29e26c2dd290670e52de19c5144fd5b2665dc4d94b2dea386f0af4ac56a261cc28a578b546c2d424aae46cae89124a4f49c93f29e61c61d970f2484af12b4348c96315a5f85791b15663ca5889a3205319c5f9192dc9708d94f2463388991b5bc8c976719432b215e4ac284918ad1323948c8a386d83a97655c5589917d4ad130f20968c8a3a9e28a2be95a3658caf1731ca9f9c60af95e5ccd98ab242464e316653c9492e50c4d05151b38c3f98f2864fc929592425cca7061d4d2be5d458d1921a4acb993f24a294b693d2721e4569532b2719474b45190514f11e1c64cc8289d12e5cc275471470ac258338f62acaf0bb1c62ac4b89b16629ca7b021ca8d8b39190af5cd2908c95e315590af17646c998812d651c9497f0fe53c3590516626c5b15327a13aa3a5a50cf3)))
(k 7 25 0x4e95b236574af2c650cb58544af28e4845baa62baac8ae95618427225cf31dc32c46c4595b2ba484a796b19629c5584f2bce30cb1c6868558e64a4828949471964352b0e311b36d6f0579b629c828770d622c3990d16e226ad89b2d65646588725634c9492612e46c9496315a36d190cb52c9682446107f13c6985a92e584a292915628e4e94f12629d0b19d2e6314828a725a42cb38f32ee5645c51925649503))))))),
(br 105
(br 137
(br 129
(k 6 16 0x4c97652cc38a3ae62ac5999e25e5f897aae19e1c6a38ee0b551d1920a1471392d49d0cf5742bd6127a87843c7d10e60c4e86d947264558579c625e30a6e27651cc395b0ee1ec558e322c25e4c8af25c4bd25)
(br 101
(k 6 15 0x1333dc2d4bf12b4fc2dd5d09196a4889c95e28e5d89c8a3a6e2444d85143c14a5b8b51cc8284392b21e4cc8c96b2469d857d3715d2664150f21651cbe94b0792dc9f0e30bb2dc8592315e27d2510f46c244ab)
(br 87
(k 8 32 0x5d584ad9672a24f4a68c52aa4145295928a1ed395cc4fd5f326276ae84b9564ac9186daae03e8b55cc828a51ca9c9952f251451d254bc38c9e94212ec091b0918b50644e4bf14a2dc9da6e19e07199e4652f59c5f957256394c08770719514e472a6e4f4730868b5156394bc91b24a9785a99e1394944a92b0fa2d4730956042b0350ee51caf99511a4f436c9197e77838d5d2b248c528e52c24ac1f4bf0de3bc9e9571421324dc438b999e38cb528e13220c970f436c3d92f15625e3789797e2845b9761372a2a689ba6a2fc1cd2325e26e9d82d58155c1cc9d0734f4c984ea8e2ed0f)
(k 8 26 0x711364ac10e6786f4fc3d8ef08725428c8b0cf2ac4dcab9660be26c9f0b316a2ac5d8e65d8fa6d95926e4fc2f8f70bb4ec2e8710b597e43c828630fe398a390e07355c4a91b26a43c9908b1ee1325a98724a3bd2303996a1ec4c92526c27d0b0a3ad619c438b50a64dc4dc7317646c9299e2d627a4cc5fa1e13e2669da8e1769288b21617e7bae60f719c4d956136518ab89f0f72b228c1592b26a4147d0cf43cb31dc494598bf25c3bcaa93f2ae1bc8790524a97829aa8a1e51c57d3f2962ecac9252dc43ca50ef08716a184f727e51c21d5705907a2985a9c616636c5589f1dc27c5994a0f74ec9727a14626d73087abe2644cc7727a2047189f12e5b8cd83dade42c558b72ec43c4a93f18a42c7292b1c64f43dc9f2d62d47313321e102a38e327e13e8587ba7625c628e54dc16a7b93328e13b3dc9b12e4fc6d8ab50c12a4c88590f2d4928ab2864ec4d8ef4bca1))))
(br 87
(br 135
(k 7 18 0x2fc254c50f225640cb50e215d2347d14526414ead99e3986586585d29c388aea1a2441cc4908caba604959032525a85a93226a6787a2762b69793d4e440d470949190f49e95928e2dc3b89b25a4ad330552ec19c2fc244b55741cd4f0de32c5b8ae99e12a248778a72644653309b2ed1b05fa8e36d0323255d512521bc2f8ef27646c6788313628c998818f62ec9d)
(k 8 27 0xa70cf465030f34bc8194e5c49a86f09138d1b0e36044bc8d9671e6515250b1a06b79391450bf38d050a717e6d88da6e12f46c46cdb1c64149a89126414e21d031063944e9391561245187b0ce5a86d8b9a5e4dc9ca1a10317e36c3ea5e236b792d23225e5a9054ac2068ca7a2ba494c9a36314a79192c65457320a4ecc096f0de27c9a8e526e2d5290718cf40c92a8e28e1c627c4e8910f625cab8771bcbb1962562ec9c98125a51c6590519e5b88695b23613714e1dcad87b2c232c8d8ab1caa8a0618a8c8b727a1e6a38bb2524ec96a461e64e45d93728e4145592b4cc1e64a4a992526648c57d3b46ca390507987d604b78bb10e51c3c89e07d55d1912b26419cb512b13b48d3911b4dcef))
(br 77
(br 135
(k 8 23 0x8c94733c5a88725648c0f65a93a2944dc931062ec2950d4b448d1b20a2d69482f696b022ec629e62ee27d5d1474d42d45389913a14e8da5e0ee21a96a7212313e4b47710d16c9e9471de2cc4e8cf26e27a635290775741dc9ba3607b184398cf4642d49b8398b529c7b87113a2049309314e9782e8a508b2549a8b52ed3b0799ee14e14e498408de3089197e0c22544904f1ec4ecbb04f2326ac4887727c48c22c539e6a2886a7214e3991b32c1fc27d0d1de2cc5d82aa8a16a4e859a5e176408c0a3616a3985a932508a88a70a75343d86f15129a48c3793e1028296f14d25a4bcbca8e5c419d3b07326427cb31472d44dc8717627503)
(k 8 25 0x4990310341454d1911b21ca38972a6564bf2ce27c948818c54bca393912e4345d89493b28e9284d1167988d99e26e33c770aa9de3cc6d89f20a51d810778ee51c5587f26e27d330a9a6e564b394727e23281a5a25a4ec81a560f31465549c8bb1caa889f27a414408ab21a16c3b93b30e51c999291c69188d8bb284434cb05655d133434c0899a0a2ecb786f1566585a93e36c2f253d4d2da5c4ac9212aa4949c8bb4b4464cf0bb2849a88695d2e252c7796f1564d45a8acac64e4aa8bb28e30e9585da429d8a587d2b2244ba93f2725149a8c50389269292119e2648ca5e48cf7))
(br 72
(br 101
(k 7 22 0x21a0a724a859332424dc87886a327b94f09346c9e812d0b12d4dc3e87b8de4848c94f04943c45814e4a9e63997e1372165f8f621e0f729d0d1764841cd1b2324f4810512767185c4bf0c64f471a460c29ba16294a69351261cc7b92d0c62cc4088693f4ac205211164f43cd1921c57cb795926a2cc9083d0e60e68595613557438d0b27c0de4093f1c6818a98e310f4dc9196b2964e4bc92527e2fd47)
(br 81
(k 4 7 0xe55749289314e3bc828a5)
(br 129
(k 7 29 0x3e82fc79a3617e8ca7e0872fd2f232494a287f2a20d4468679ca4f4ac8a526a58c5d2724144c94e19e19e9293e17e53d2105d14e5990b1e625c4389f36e11a3984b08d564528930de242a88db4bc9e8771024b44c91919c24c85a460992362d52f4ac4d44c92332a61cae93b29e4ac49881099102598b796a8787195621e4b45451b24a26471921151465370a721e4148592f2464849589751c1748797611643ca789916a2ec4389326e27c7b)
(br 73
(k 7 22 0x2a97e3dc9c96a4e84e4993bc3f89d8ae0ee5d83b90217e4f87315617e02a4c85d0aa234a695528a27c318ab38c3dd372fcf726646d4d2764f43dd2b0b538c3187f0bb1dc558be08e4389713b29443ce514d02e97e4c87b10e25c318ab1ac216308ce05d10d4e4b51320ce3989710e21e728ab29c23242ce321e134998ab27619c40a0a24a154539051453949988b27619cf3)
(k 8 25 0x67887ac61dc2754f33c9e88713e2ac2fc3ba161762fd470bf494216679c621e52a5a10f1dd230b54ac42d3f14f06109a32e3b8e321a9693510b494528a786a29cbf9731567b83d82ec7b26a7b89714e2ac5308d89c8fa39453a5a4cc4584599e0b62e92b3cc97854d1b232778908e34140cf27c730d62161742588d0ae3086f0611fc58c630f60cf29c8310f20a2d887016a26a5a5388585616a4f88710216c8b07725c3dcab0e50b6414b319c17421e36cb512a57438c770673bc97886a722948294e26e19e3b93e0732cc1dc6128e1bc5a8f62722983d90e0cf16cab03394e414398ab3dc254970ef26610e5990b2561ee719761061dcf34ec4b4c089ca0a5741e87328a4945589714e2cc20d0b1054ec99)))))
(br 101
(k 8 30 0xf357d2b2724fca196b43c8c95925a102a392124a053a9e79a6e1eea9851d0f4ec43c5710f1ec0f253a1614b10b4acb72724ecb502ba1e49857cb712b22c4995317c4dc9f852d4f4ac1bd4715f20c2b93d21c5748696f0ae54ca389323252c9ca462568d8a789c9192dce31592168188595d2464dc7990f06123424d8129640c8d857cf31cc1e63c87313c53c952fc1eea78a290f24a8593323638c819762322562fc9088b24a4cca394b03d4dc819190bf5fc790791545d93e27e1bca3)
(k 8 26 0xb582f08705e9d91b0b7104948f30d63cc2084585e234a72360f64383c93e28e4b84697621a32a3996a07d4ac7108d8c212e3c96e25616a7b93702da568787115c4bcae9250b52dc91a720f24094225205743c4092d2853d06f16e0e8508a610d25227c9194212e8d93738c2567ba4214e2dc54cf74645643790b16a4948d97e27229d0505d9de16a0fe46c8c90b25e2e97e1de3153b0c543c27c5f8a725648c570ef1c6828870208ae3146713a1370733dc2b89710e1547293920a5f84394f43c38d3b1424cc710ef28c930f2978fa314b595926a10e29c630dea89251162d4598bb0bf0762cc4b89f25685897a7a17e8293b1252743cd5310238c14f544bf1022744b90b27a07321ce30bf4149d8e226e50853a8e1ed03))))))
(br 101
(br 87
(br 123
(br 90
(k 5 15 0x21e33c4a8871564784f14243c908950f2174a697d5544889aa565645b947)
(br 146
(k 6 18 0x4e499a722a451cf328e4895f1d51307320c2ac2b14e2ae2792d26a1614d43f98d31e5c4528b71b68d851c532b620c46d3b2eca289991b4a436d4f16f2524d4278bb4142ec3d8b71e64e451a3e28e4d4bf)
(br 153
(k 7 20 0x43c9491b0f32948993906f29a8288c92b1642a50d12b5d4a286d83e9e63a89d86da364644f0450f22a49490d092678ac8791521524a9750be968910db23238c958258cf2563986d9e61e87197525a4a48c90d28a44d470b72a638ca39132324a452854a1a302ba89ca8a28a48ac614d4ac58d132ea0969092923e4647989128a23696854a0a5582e93721e574269290f25642a4a50420a2489390731542c9051425157d)
(k 8 25 0x21e53d530c64a45b87715d22c2a50f1368d8379762de9d88ca8e12b2a48314f0e3574f30b74143cc4d4a7434554a314f23e9c88790d2a64dc9d92b61c2a65b8a544c3cc4ed5d13620cb18478fa1e653887af21525b8869763d85746daa614a53cf314f20c2351b14f07c10520c508db1e64696e1b63cc8f38212b36c4a91f6ac22c9b0f31163b8a71951b6258a31cc554be8f32724b49598716f414ac853a325e457d1314f2ec5553728e4389c90f29e51c898f314620c4899e1574d4a69290f6314a295927244cab))))
(br 135
(k 8 22 0x13d2521365b91f2543985e459190562d4ae853936244cf0cf0cf4dca387a0e6c988f27226628e6d8a3a762dcc1815916232a884d8a127e4ec3b88b1cc51c8f1472fcab8a2a7a47d131391b651c23c7328c16e399061162542a4db27c4e52b08f2ae1529494729e4352301045348b2a45393d4a40ec9d9132b65cc9f95932a1cd0d0750aa5542dd2914a124acaba1524893901e94e1e43e8458ee2dc8f3cc23c0e43d8ae306be81c88e19c5149194e26e3781c93e28a4896319e4ad0304a54f5cc8988324646c3cc9693d2b29990325659cbb)
(br 103
(k 7 22 0x4dc8d90308d9222328193910e7188da5a1332de4e49153c22c9c8ae998e31525dc5b89b11629cab92d29e49453d1b1cc40c4cc8d8c50e24d4e30ae1cd2104d9c640c9f0818aea26718c50be1c4999570e64f4a789516e29c4651b47c51c89a0a10351c4d89528a1c69988b15655c5b93b0ee4188da5222626ea3a1a2ec53c9c8928a3a3e828bb11966cb993f12523e8989fa5240cf3)
(k 8 30 0x12308710307d2acaf94d26a254aa97e206a38819232d42d52b0e626a9ea3e4ec484db13714654ca38a938cd49351764f43f89511e8f8c3a061cc3d8b51370e3574929b6246b38392568988989ea069988f8b50f30f332a1bc92a3e1cc5d9b70fe0ae51cdb44c48d331135149d93555c2a6819672424cc958e32be27c9d9572c236ca293753c2fc799454a438c2466d8872e24fca986daae488832524ac999772762ed1b0439c623c3e92929e46c458db0f62d49589ba7213cb702fd2323251d371460ec9e87b2664a49588f1e61b69f8732765382dc54c5448d11e7198708b0e64384f8de29e81881933226495671034dd1f11f29ca2810e7189f1465f4378a729e5449ba3e2fc8188f2de4cd470bf4e5050ae97e3cd0d))))
(br 93
(br 77
(k 8 27 0x14b46ccf53cf726a1dc8b33c4f87996e8786710b21ca9899a8e2a629e85a421222dd230678f722d0d08b2fc1dd6b20a1ee4ec79a4a1ee1ee458460c224a7bb0607717e8591b16e0de99a5610d3dc5b82b0be54c9d8730ae21c4796a24a4cc2b88713e2dc45a2638c23ca3a0626646c958a61232d4679290a1a5648c94a1e25651d631c609129a60cb50da20d1b05096a51d2114714c51c2451b4941dc9588112a27c8c9293061224592504654c67a7628e29e8795a11679845a0a7382d48d9874ac8585a8e621eb58a51421c4ae8398da27c9985a92223c409050f72369291314f3cc931670de23622cf70e6204719452d627c479191e644c8290316e33d6d)
(br 82
(k 8 23 0x4a48d93d2c21cc38a1616e7194508d22c3b90d0ae1221164193b51cae94553d0b0521d41bc6110b13c20d3b21c102438912764348596a106878459e611a5f84188d24c1dc2048b2cc21c498e221e4a9ee10b43d331421330b747d1911b38c959470379029185d4719a54649aa7613b28e56491899b4a8c88f9e6174249354841dcb5037a66828488b305e2d50f1452fc5152504117e43c8ca1a738af83788347c2b94f0c623e798bf28a1ec4992921a44c858a61451c621c929ce51c1bd0f11f44c43d0b17e24c8685727c1dd03)
(br 90
(k 7 28 0x2fa85a360ee2992b2ee55cad8b1ade0441591915351c9988da0613346d0f05fa16918878d61ee8683f83b97e0ee249ce0ee399220fe42c1ccbf29e29e9185704b1ee4cc2b91e4645b90309108d8f71ce43c419212457d0bf1061592d21a14c8c99e4a83dd0f0de48c338b70fe4cc7385711e47c9309d922122a98671164cc3f8959ce19e39c1685d2a4122398872fc54d4f0871ac8f87b91e48c5b8be0953dd610ca9ce3dce310f28c50929)
(k 8 27 0x26a0922fc6789f49440c408b31063cc42d4708b15324a4d51b2865ac9d9211e64ac8c9ce11647847c8b25642c6793e08742c819190a639d4f10b09d8f639c498f319e21c598b395a47cada4a106479532327b847886916879224a40aa9282f92239847c3991612854c8182465f9c62a82a9021163f835a1e0f72053508721e2684093e081154cf1254343dc8f244388a10e60e643c255141cc458524952558c7b8b30ee1ccca95d11e17c23c51c408929ee23c771663a83785510e654bc95129a5741b54f19ebe83a88b43c1ce2e9950be574a6a8a1640d44d24438810e2a9224683b9522dc128a109108d154931841452aa0ea8d9ce4948990d2448190b11b06f1dc418a913e6783994711c0771d48f91b2448f0ae09447cb70ce99821e7384591e2668683ba36488570ce21c4f8b705d3dc4ccad0524a44992a26627d05))))
(br 81
(br 137
(k 7 26 0x57c27d5f15640d25232998a51662b4919370da4f4298928cf1ee8f88d8ee4d49112322c0fa6788f43c3f8870272119eeb69452061c63149999e10e9287707743d5d0cf1224ec0d52510e5ac4693513527c390f72843dcb514d21e21d2b)
(br 80
(k 3 5 0x11b5b4959ee43c27903)
(br 82
(k 7 23 0xf718417a1e26cc39052f21bc8f147122858999c61229287ba3e2162ba8793e09ca4a244f721c3dc9cada07a26e85ad609e5a88dab246c58d3b27a9988d90e66cc68acafe2ba3e94724a24a5450d27223e13d0513b08b47c9c95921a48c9e9215b423647c4f92327a9989b4b4464829335ac5a813c4891e27a45899a3632a8693510d5ac13cb528a4144da1e0610fc4788715a52c9c89f0fa5ac828727384f90b10e9584d8732ee21d03)
(br 129
(k 5 11 0xaea1653887242136998ab2364944951f0cf2b4398b5)
(br 72
(k 8 28 0x1351364ac8c93919e21a879475d48d93727a4ac7190b12b4d44ac9ea3e06726c4785f1cc494399ee24aa58b1a723a820a9a6e429c7389c9ee2c69288f19e1ee8f93d10b38c256b193d24a0885749283a26dc507b86aca80d5635344d40503aa1e158595540351ceae9352963a873a4a3c89a92321ea289a92615f09b39d9d5f424a28e48c6d8e71d4b990d27219e87b3a4f429d191250e4495450b24684940ac7d07a9690d23222c5494526a2e85395a0928cf46c919392a623c4f82046d88f26caf9952d64dd0f0be51c750a390f1d50b07547c2667ba561ee498738cf1471d49591f1ee9a88d95ac0839d3314d38c8588793e21c1168d99e19e23cf711b1ee39d251734d449499867a363dd790615ac5bca5a324e455)
(k 7 18 0x7f4e56d152414949210835fc3391915a1192b12b4fc42c4fcaa8ad2fe7b94e1ee1ce5493920a10e678ad29629d470732565749a84b0c50eca393304615c418539160ea1cc8283b8fa14e1188b296276ae9350aa408b89b68783067b8e70e62a42306db069c88796a47843c8d92910e0acc194b0ce20c5692539c9c88f48c33c338710aa2d43b88713723c569251c620c4f))))))
(br 90
(br 137
(k 7 19 0x15d2fc36ce32961c68d90311e4ec5588784792214ccf03f90f36c1fccf11e40c558e621e958a69221229d96d51ca98ab0ab57c508a693b17e33c558fa19e6295d05609b43cb70b72942dc99a567b84788b12b19c928cf2ba1ee48848abe1cc9c8bf21c12b4fcaf8cf3dc2c8750f723c11e3f89325626c6d97e2ba5b8e342c38c478b70c5554679472fe43d1f)
(br 77
(k 8 26 0x2565f89fa4a8694f2fe4a4f72aa5744ac2454d2528d823c631d45b816e858c24ec5595d20c39c9b90b38c216434379ee5741596f2964ec2448f0ea38d330869ee6d8b194f28e45827e14294a1615c6d9872ba4b4479ee2dca59370ab5547189e26e256738e607f2664ad0b1b64dd2112913729ea38a79061b64895d11613c9f9331565643996b2768c8489331c653c4194748c9c846cdca36b8a9a5fc5c495b2a2362e88daa2276968a512b36c6fd6b2b24d4a39a507f0c65445293548c42c48d1b2c22949a84562c46d37030afa1e4d289984a9b60f87307b34a1f52326a0f229a3090604d12cc088b0e6c58a54a43dc5393711e18c3988b1d436ca107b21a25613c508baae25549c96e23c5c4912362165388d90d1b651c9b8a13dc21aeb9232529d84ad0d28646c59d291cecaab60a39ee2dd0d26e1cc9991b14e4ec47a328784381187339d5312317e29d03)
(br 72
(br 123
(k 7 23 0x10f07e2664091907717c8f81a87d1fd0b06e1343184990b1b63b90d0b61d4238869371fc8c94e17d1dca6a961431fc3a8a72fc11c490378408fe538bf0611d41fd4b05a1243d03ba663d84990633c20c5390e1261242fc6d91f52c46ccf1ce4849b895a7621c8b043a3e5649284f2164fcaf9730554646795610b20cb793728e0642792d1c628e9091f10e0f45593b21a4648f10d1b643caf90b09633c79)
(k 8 24 0x87087a9e12c2996310e4fc4184126653c7727e4d443cbf20614c8f88f90e4dc3ca36206a9a164349591902b1067185f10f17e498a690f0e61fc2fd3f0e31d4318812666d829d0f256464a988b10e38d3b15612d40c29a36c8191f29c5f5371634d51b27217e17e8da1e10f534ac98b26e8c853a8e1ec1dd5308e17e3f88310317746c53d372ae17c9a88323251c8f1032365bcab94726e464871566789187325a54c9b92524238ca393323e2fc2fc1cd332c65fc5448f88f88b2fd530a997e678a8a462ce1cc2f8cf23e55caf93f38c4fc8f88711e9da3653ce7))
(k 7 17 0x16343c3b90b07723c499210b611611643c3096e0de43c930ea1c6479ee0ee38c7322c7b96328629c9091b2a614c918e323e9b852c5ba564384852b10d51c22ca10a628e478b712653ce71a54e423c8fa060610631e46d9261d44393912b40cbf))))
(br 137
(k 8 18 0x24cf71334ec3190515614a5b8488fe11e79887ad62728f93d09514708b1227b91b4943886d2fc22c23c4518a268a38b688b0bf0e43d9e65ac4a90323623e9987b895244584ae93b20a40c8f8c543c7d0251224dc408712361e406723c454942287907a54c9b9613dc8d82518a3e881a0a122878b193d16e1149533c43c43c4a9221e4a990327e22c5156d1252da5f96b09a4d8314f74ac43c14c5f8e316e1dc7d07f1b44989b08b40c2e84589a19e4f4c50a50da1bc9108b4949f)
(br 77
(br 129
(k 4 12 0x25a4f8bf25642c43c8f12b4fc908e323654c55925)
(br 123
(k 8 23 0x1e403e418fa0671845d07909a1bc2f0309e60bc810bf14e29885841a36464b890525a3683688b0fa1561fcf31dc495393cc9692123224c9f885a524149a8879b614e378aa9562e28d8829ce14e9d8c1a722585fa8e0a53cc5f9051051f49d92d21a5bc36d3906f26a878f620a46d6d1471565549d96d2de4e44590d2525c45291b26a95862935183494cf11b26a4ec478cf0be5349586114e43c8c922161236535330e612d5357920a20a9a8bf0db22c0f88da9e28e418868a1a6e4d4398ae34a5843e96d29a4d5290932ac95)
(k 7 19 0x19e1b86712d42c1ec77126252739391370914cc528bf2161dcb392b3cc434458e709343d4713349422c951e44aace2044ec9498a24c4a53d12d5644ad3520a878d09351ce49418c9146c6d94e1711e64a50f1292fc9b8db15654c92879a669187389594f1261ed0f2664948309b9672b24ec9a93d28e33285a1e5b492891048a666791b1ce47823c9b826a328786299e4844cd2520a2669192d27c0f62792b10f39c2992125a21e8d92552c46ce3)))
(br 57
(k 8 24 0x46a1e4fc9c85f0ce1ee0ce458fa074124950f61c41bc9300a4614cc2d86f0fa4787983e8ce5f84585e11a1243883e8724185f48f1265ac8d903133106458bf5e419e1745f83785329d0f4d51f27a26a7b93b19536c8690b1e616c418b30f62085390b2664f46d06107416c491564a85f1264889491f1ce2fc488528878711260746108242d7127a12229848a8a1bc1e4388510c24188fa72216ba93514e55436aba26646c244b88533dc5594527e40c128c50da1fcaa8a719e9284d)
(br 83
(k 5 12 0xc22e86b0de2363e87703d1b4a693d19e03638c1f892a061353dc67902434204e713b43c4a86a0b438c8f)
(br 146
(k 6 14 0x26614f24c5b842d7123c42c5315626e3f8cf3dc81a4247d3514a8d93911b4fc42d7704a0c2829231b62ae818418da22cbf13f16e33c9f)
(br 38
(k 2 2 0x23c8d95d)
(br 37
(k 7 18 0x87a9e574a287b9630fa5289f16340c0fa528ab13e278a7a5a09123c4f85b0ac4987b8488c22f83e8f20de07a1c4248390711842094a1ee5589305233823c7d0e22044998a1292fc819371ce4ec2663dc6f06a4889326a31455a360fa3cc418998de1e44988a12a3f84a8a519e2dc53)
(br 174
(k 6 19 0x858a787d19d1dc40a524643c86f04f24c9ea1e1ee858aba3608c88a0d65b84922c2986f27a1dc389061e60fa4793d0f42cc4983091e48823d0f2fc43d3910d21e1dc9f294aa86d)
(k 8 29 0x8d88d86719e4784f0ee1ec2d94d1e639c3185d5f40896353c2987d0f7434951c62ac4f8810e70409169aad612a368a791a24c1ac216ba91b15943c9ea7616c9b822c35076104b18478ee1e43884782f11446d2b08b08b19cb708113d1bc8309d91679a9e0e753c5305b8f758c51c9993f23e4b4a99212723dc9b8a2a3638c514f30ee6354f0f23e85b94f0f710b1bc4591e14c4dce727a38c37048c6710623e3ccb70d64587b2a642c22c43ce71b642c8d27a06e3b899966116488931c6b58968879ee5d49e85323e48c8c9212fa2528d8791225f811e7986f0f654c9092b23e38c8d95753cbba060496543783b8f2116bf91f08f4f44883eaf24f94a23611e36c0fa1e48b0ae47c8288f07a1bc178910e224ce72160924f83e96e1225f94a0e227c250790352445d14f1fcaa88d98a1b45f)))))))))))))
(br 103
(br 87
(br 113
(k 8 35 0x495ac8b28cae8731561dc4f93712e39cab853a365a99510e12e40c5189f10e20c6716e14e4c8711522342e2ac91b49446d0d15d15d4bc9389292946c2a47123e79814e79947494451252d616a8f92f1b62dc79a7224e2b239d252d66549c8a32424b43c848a324f45b93726c51c51d034d44bc279252764d44388b25a164358488fa2a44bcf32fa2dd550459ce4cc4b44bcdb46c4895513e4dc8191951428a8d97524247c47d252062d6418afa8e4dc2651926a4e8c194f2ae5549089b9272fa21c9a87720625c5b87146c551ca0fa0fa1c41f46b47c8c8a711f4841c84b26e4bc5b89b4141dc3a8550ba1e4379590232d49288d10e0729d91b12e26c998978928ce36c8d8f31465148292289840c799164cc40d272264bc9d95b2362ac2a45588316a1443386b13e2581f44d0e43cc258752761ac5a86f14619c7908311b1f49b0972dcc5)
(br 137
(k 8 25 0x24a21d2513e1fc9b1562ec5189711f3947b0b212e4183d13a1143c827ca312e0f24186d9565a8468722364a8818831b61971ec9b18a21c4a87f6bc26c1187b0950ea3e90324a6a44393212a1565a8c51764151917313625c4187f16a4641ecc512a21e828b3a76265330cda662dc3386b1e62a43cc6da4a21c0f2a38b70db4dc5a8671390f64bcab07a164438fa0712ac8302309507d3cc5308365c63c871141b63cc5aae64c90f17640d8306da4e2dc439474f427407c9b1464642e90512a51424a4da364f491)
(k 8 23 0x1195ac45a1e5bc8d92127e07d2723b9253069b879946236938798a62529e8398832ae49cb99590f346c90a9e027cdb2729b8c528e60cb393d106878d60e63ccb39ce54c4a4738be939302574b589487343c6d8970a749c5b89794f2764cc4ba36798a793509e48843d1b4dc3cd2126c46c16e79a9e49c9093d2323949a86f16a26426d0f2745b4799761470fa2dcf3146828878db40c55813a4188b1562444384a9320fa1bc2e8570e63d86702e9768da0621e20cc508351c5b85f14e12eb594f2be274bd89924a4cd1b2724fc8281dd1b0b61ec9289d0731f5530734f422c8312551cf30f314e9d814e7991b156b58b728e2744c92516a1bc9aa5209d4649d93d0d60fa8d9391565193747c1228d85f51b3cc36ca307a2363cc970912ac24a4da7209146d270f34a44bc4f94709f4dcaba320e62669b9832ae12a4ca1e0a90e63151b1e69081227986f26a4d93b156484abace41420cbb16a54cf7)))
(br 77
(br 115
(k 7 24 0x2521253cc231375b4b78ab2a63bc9f8e324e4d4204912964848b0e623c3a9512a650c50ca33024b4a58a5a6e49c3bc9b94325256d250779e64c872aba286878308a94345682e96f2ec4d460d5d3dd1b0f724ea78236b68a314e7990f15d244568518a71d44ecbb29e8c84944b9e629c879632d62ac5d9350de52d05)
(k 8 27 0x9105b4dcb588da9e50ca38f321e0e31dc4594f10e13c9bab60e52662d98329e42daf18a25426428c7d12a3152f15d4a456c4944bd0b16ca1a42173236c1a1a15250cac8e52420f746c7d5b41ee9289f1562648688da1e17425c87b5e3d84896d0a925519094a1e4bc3cc879433428d8ab1b65391b29cc193927a52c5589717e10b60d372ce26eac82987294e9388d93b3dc2a4991372b259c1f96316e5aca194524e27c9c93f49424a9393f54c16c7b8b729a43c9997626e4cd470b5a1e6d854d251ca4ecbc96728e4fc999c60f6a7809e4e4aca4a5d5830f213a26951332104b689912525c538491528688691b2a6494494f728e38c9b88729e4f44c8ee2364fca7a4226615a5189d0fa8c89d93f2964847b95328e46ca79372552d))
(br 137
(br 129
(k 8 20 0x264394b5244998b5a0a50c8c94b27624a26a514928bcafa48a7e584970911f45445a9330de5847b12f09152c4c82d4912765dc4c9830e69f90e1b62ec2d4872e64cd6f0911635f45a8991534e4b0817eb196a5154d1255649e91914d4cc4e4dc8fa26682a4e0fa2fa4f45693a16a4394509d2650f0b798b0916dc4396a1fcc18b30992541cadc98a4142654511f2b6928928721ca4ed3306f132568a2b02b38b88bc9331f49a98d30e2b2be81dc911465a84e9760fa408ad07b21c9e8a6872a382ec9c9432b24ecce848a8e122c38a32ce28e4b8be987604244e532a302a585f91921cb528a4156d)
(k 8 21 0x3e87b1664645d82b471a4e1e621d1b2964fc878bb27a8f846d1f21e134b09195ac47c8d8338518b63d93f0f23dd73079a363941f45451b19c9f90f12e4f4568bb66416c4e8993324fc3c87f12e3b833871a4e43c46d3b1ee1fc8ca6616a59c5d93f2664cc6346ca688da764fce321652c938b99762cc46cbf12a0951bc5fa1e2ac38ca985b4f51f09f15960cf707d1dc730bf13f2724bc9da4a36c4a86d88f17e5a85da662ac09a1f44c80f48f2d51f0ee2369788709727cad8ab1272fc52d0538c09c2c8e528c4cc5652520a6e44a84d2b42653d2325149107d2d649c0a87f12a2a45d8e52f227416e5187192e1fc47cbb28e49c778bf0858ee48839ac24647b8db2d416a9d90e2b208aae81f5736541c6628ea2b251cbf0bf5acb083ea322767293d0c51ca43872af22b45b20a5156d))
(br 134
(k 2 1 0x9c90b)
(br 72
(br 86
(k 7 21 0xb619c0d4a7296554ae87f12e2ec254551e643c11c09540c8f1564e8b32365745da660b225a8182d166205250a71cc26829ce312d16f29c99a0623e1683f08e2cc7988fa0a11b29d0f3943cca78e321e73882a721ce4b4419ee17629c2fc8f26e3dc398b31e63b899)
(br 115
(k 7 24 0x2548d88b17d23cac9c64d455871a9e4dc46d2728e5a811e718bf2d49aa3e1568c8399034141f44a9e608b23681a4a23615b46d033942328d9ee1053948308c9592764bca90a940c7b92526a5985a9032642348c89291932e3e92d10317424e929631ee2642f03a232208154778872e271a364d47294623687815d0328e3dc799731de4ec4191f20a43c999191561dcbb)
(br 129
(br 59
(k 6 22 0x205670de47cb59350b314f16a478332c6ab8950822d645845a7e2ce7985d93e26633899aee11e4b8599062fa15c3797e266296ab9b617647d470464bf2745488d28a2cc991670992fd0f0909c646ca7)
(br 45
(k 7 23 0x22d1b29cb51024d4a988da8a28a828828ac96a21c4d0bf2725594713e1064b8590b50b538ca290526a4ec4389f15651c598d617e798419321252d44fc9994506f0ba22d715f44f8811e62faa385aa5a36c27d3507d4148f0bf0bf47cbb11f177494a313508f47c53c810de4cc6d93b2b251ce510513a264548539ca9e8be89914e8786d8b88db28e3c9451e619c878971762a45f8caab20babe8b30b31d519)
(br 31
(k 7 22 0x534ac93b4648f8a7a0a1e43595d1320832ae4ed192d423ccb92e1522e2b78ab29c46ce524a32e9a93d49c3e89f1562cc8d91915355cbb86b08312c4b8a79b62b2538a7a761785151943c1ec2095358c1f49290b0a72d4b78ab21e2364ca5e2360ae53c5141c85d20c6708336cae8bb16a0e6a981391e11c20c9703b29c164992fc09720cb524a4d42693308f13a55d1927a2cc1d05a91e514539332ee43c358412c64ed47)
(k 8 25 0x82853847a9e12a338831764d57d2ae23638c29d054bc2747d08f07429e47c929595f46d95726a372978be9762367285387d3cc53c82b3a5f811e5aa5e414a88a71ca1bc5c45d88f22c53cdb26629e56497a4ab98aca5a1c65143986b24a2e97e1c64f8339662044e8a2906414a584710e2ac5dac611e2d423ce306e22c23c7d0bb254358f61c6a38558e30de5bc9995d26a51497a7a09d2fd0f1330a699d53cb58e30d62cc1bc472b227d7d25a5741ecb514e16a2e87d4641742d52728e5144b8a926411625cb50e33943a8a38d611e8596f13e1ca5587288214747c339951f438d1b04b8470d64ecae95725a51c438ab2d48f94e29e5984cc41a9ea290f0a71068c84656b06e21c2089724a29c3aa0a05e54d3509d1432d4bb08b1ca5148c90f2429e88c9452fa36c991341642e8ada4a2643e80e9ca4d4a3))))
(br 143
(k 8 22 0x2ce21c2fd2714e4dd0b09d24e5744c9550de4e4e3071a164dc5d28e2ea2ec5a90b43c49c268b32ae43c9b88714e38c5583b8de8d824e4e97e2362acbb4d42ec2ed1b1663cc9e9353bc10b23cab9471de4d49793721e5a91b0de2ac9987914e4b85a8772a621cb51061743e89926e8593913e1c68c8730e325c2367189a8ee4cc45a4a2663a84949d3cc5388d96643c5b045a9e11e7182cd0b2fc3b94717546422d0f04d1663bcbb05d3cc46cb896327251cae8929e629c8786a14e4682694f27a2ac1aa6a5485c43cd8f3428d92f2a61c64088328e4d4e513d24a51c728ef26a29c4190f232518a58ab9471475ac8b26a2324f45f8ab49c4b8ef099aaa928998f32ec4cc25ce327a518a713d43d05)
(k 8 20 0x2c612e718832d47b9350bb13b0db3cc5987188f1cc37a360db55c5d8e34cc3dd3511b29e858ee05a9c653c7739408342c798e312f2b238c998992d651c9a8ee3bc55a76928a78728e346c6d9b65989714e42d1b1de18c418a79253cc718991dcbe9476044cca3937414073106ab8a70de4cc4c9672fa2769b8ee174a1a1e26e4f48c88c93a5d44c9552a62ae5a85aa422de5d8ab0b30751322688c8ba28a3e84796a2542d4a70a9a9e21c7b97e8d83b8f713b4dc2d4a70ba50c9ea1629e5ac9d9712a65649f91928e718ac87b91b28a4e490a6e51ca7a4a96829c4c9c64945151928c1e63a86d96a20c3e871a165ac9e83ea8a2a646d252721e6a385fa1e25527)))))
(k 7 24 0xb6584a7a4a3143798f05b46c4955710b4d454d450f351c4a885a0a4e45848c8bf43c46cef0a725a494e51373dca1843ca92165988c96a08b42c7997611e2742744785a97628c830a329c394e30419762646f0b535e3585184089916a478390de1ac264a716c20c7196128a2a4c594325c29c3791605b5f49697e0de3949aa3616615a5391f17e87a0620a4648791b1322d4e7))))))
(br 95
(br 150
(br 87
(k 7 23 0x256caa3658c38d272f25c424cf714a2b692871ab24e41eea99514345acada461ee2a281afe206246718ee26e2b6938f72ac40d3f1ca24e4e48c93f2569e838d2710d3dc729252aa56c9096b26ea38394931ee2ac91a3e15748c8f8a516a51c8691b17620c53887126878bc8aca9e2a629d1f24a23e9f88f8a89ee9188793f264264539252aaa3881a7a2a251d21153394f3)
(br 77
(k 6 13 0x1231ee3cc9285da361e68787b9321e653873a0615627445a7a1473cca994d1325ac294a942c2069e89914e494a39b62361ee07546cbb39c6d90323221c8796a08a3dc5a93d01d3944f50309d42c3884acf72ec93)
(br 76
(k 6 19 0x1b65987b11616c9295326e24c7385d42c869712725448c90f20647c478459ee5a9551520ea2f8ab0fa51422895)
(br 73
(k 6 18 0x878fa464a991b2164e88f97639c43d231ca1763948d89d15a48ca992214a3795529a2544582e8a52d4494ab)
(k 8 22 0x21a46c8590f10b10b36c918458b61161d4e715f1ee3e86d94e43c3950310e0751dc6d8e72aa42ca289d0fa718ad24411b04b83a1fc771163a8e70739c6478738ba0ba5c50310621c9108a18cb50871c61ce8688f94f46c5450f1ca2be46cf70e529c514b18a742c09d464e324643c8d83d97604425c7f05b23c36d031ce2364884dc7520616c3e88221cb529438c23647ce50f62066d83e8ea7191928e1c646d371271ce3990f13a5a87391e25639c40d1b24247d4f0db07446cf710307738ca78e728a2cc7293e2f261c49d6b29e51c8c90f1064848f8b303987e47d031ee4a87190e488b75345ac1d4a6895274918a90ee1147295610d21eca92b28e46c918552726d4a68870b1a8a4fca984dd0b0a9a068fab214ab887b97146d2510d1711848d94510e5d8a292a0773dca70831565649083aa4a7288d84f9762ac569630f22a4a689508a122539ce554f3)))))
(br 192
(br 115
(k 8 28 0xbb1352444398d2ed4f14f1f47987f2ba29d0d08a56c4acc526e5542a8459ca26e1292a45acc51764d8e308b26e57cb78c530e23c8690e2ae6547b9555451b0e31ee4c89a8f74843cc7282e9764a51f28e2d63cc4c89b2063950504d8f72ec8f95f08b4a49390528e2643ea4a0e34346295f24247c494f712546c40d050fe51c5394a25238cb793932a494c395f1ee10d38d271565ac3cc8f2b62069b8992aa135132aa894aa228a799711760e695895b5649c23c4caa68d82be45a3623cae8991e640c9b8e52aaa68478ce90338d2128e2568295e12948c9395b28e2649091f1ee23cb5)
(br 129
(k 7 23 0x12b14d46d2720a23c54d6b38ca194b0859c6b388da4627249c43905246b689a94e24e26a8298729e48d5748ca79951525b4528a70e346cc38b524e4944389aa424146294d23e42c38d394dc59c85a1e1c62c68590f2465c48fab62162ba48c9b95729a274ba89747c7290f24a2ecf3)
(br 143
(k 8 22 0x9c8398ca95e4955d44c9498716b1634955724a4dca98ab89313748d5d14b51c55c87055916244a59255e42aea3b0e8989a8af20a2747d16e71871a9e1ee2652b092a0a5743592b2d62eca794d252798a795f2a65f41f44d4958bb2bcba8e50e52446282bd55494f71252dc438799c68d8919470f34a50f15b1e61e648454d5d296b89230f743c53d512da4e49594a0874a45494d31e11b2bd2b0735dc4f82eabe1bc5b93510548c4594e04c9ee55c9c9470fa116b594b2b643c438b744cb508d8b758c9c94714e4aca78a520a5ac878b349c2448d8b516e2b416eb1a4e3cc3cc4994a23649c1e83f33a4b85aa561fc53cbb21e29d0b)
(br 87
(br 119
(k 7 23 0x48c6d87b24a3dc628a52564d4b19470879b64846320a0c6244ad9c621a5a8918a38e312e6da261511ec4c87f28e4146b0af9e65349a91316a51c7b96321e49c3e90623643446d2321c29a8d90d0994a48b11b1e65dc8791326a2baa68db28e27414c9724c14c799511ee534ad90f2565d87995713525238ca69392644d5131574ac5d891a4e55862893a361327b8e32724142ad3711b53c51d2921a2ed53)
(k 8 28 0x26e14f15d655512e258c1329ba3621ead89ba5229c938939766d82650f5dc59c419a112e29e5383530e4e4899e629e4a52b11b3144a44a4db1c6a38938e354c44d210319362eca986f1164dd050a50fa1cc1d8530de4d45a95f0d654c9588b1062ec9390e2c636caa9512522ec8d87b2563ccab11b27236c869270db51d252a25bca792546c488971524d4a68e527222c3793728e18c1dc294bca368792109311b3cd1311b1e6574bb1235dc575270734ac57d951134342ec23d4f1c624279aa611657c4c8e517661c9c8910aaa6e92892a1a5dc3949ca4e24a8292b2acf7))
(k 8 26 0x252ab83e9231325e5130e524cad94d32a4849a8654934ac9485589346c2a4f30b543d5709329c54c2949357451c2a55753c29448c93414f70b511309f3dc9315656c5ac929e6296a38c51132a494848d1b29414a719ca126828548f743d3705396e93829ea98a50c61d49295f0951229190512343c494ab1e67b96b24e5d844d370a7a6e4988d9c63cc9092510f48c6295324e17949c958a724253c9293751c46c87a526d81dc48a264a45287b20a43c5485492e0931ecbb09314e799de1ee29a5d9471e65ac5a8b725629c7187b14b1b4878991568582ac2f6a793a2ecf70d61b4a987b0e636c9b0e324e494a894f2564143387f28e25c878b50e32ec87)))))
(br 206
(br 87
(br 121
(k 8 27 0x15d44c9190d2066549487b829d1b53c9f94706d4352514f206a889f90d4e446c6d814c41494388290a21f4750a711b495750819252da634cc90d1142088f0722ecd294a10f2063e91f17625c9c9250ea0e421c2b8e329c1f48f0dca88a52323dc918592062ec39a8a6b44b8cc8ea06a5380ec451b45145121a14aba9390a512c3d0869321ee8d9032ea294ca92a11e38c5d87315624c53d234141b65487b90f20a434450ea07b88abb8e62ec10314c3b8a50d5391056641447112e21aab8950b25b41c93a2b608a8996125655c9f92920a664a890f3942260a68d90321a2ac4787b1232b23ea4a0fa4a89290e1641b46d93248892913236544729952462aeae89548429440c990a52443989520a48440d2517614f4144bd450712945383907a244a90a739579)
(br 113
(k 8 26 0x931d48d86b0e258c4c951272484ac929176ae8a721a2268f91916317681881aea0b21d49d0ab20629d051ca25648c4a447a3656c5d9472a6434234a753c23636c4f1234e44989728e25e5aca395203423c8d88712e24c5584612e234410de0e24c81b45495646c3b90524451c9793723e114e508f08246c918e704a084438970531c4489760b653a4a1761d472838a0a43413d032362a43e8a71220da264591031ce48c728f72a2479162362721529292308a51c7292b226464712944bc738831262b6479230593bc8d84c8560b23c8e50910d4b5)
(k 8 40 0x46d5724663d5d12a2442f85913a15c24654cab0914dd1b2fa5c4529590c60712ac932524348c9051552b24d846d375e4f712e232bb8ae9371365448fb0e176a38ab87b5ac44d3f10e1292ec7b9ce1eea785eca39132465bc4b9de1ce7b9394ac5a8a709c95d3dcb58e728e25c2c9292642262ed2343c48c778e50ee47c878ce16a9785d88b1564ac8c90527e46c3e8b524a8180fe3aa3654c3195b12f32a16a51c4595d55c60caa9472d69b89115256cc79392e2898a395f25e5d85d93f236928575372ac24687a525dc46ca707112948c48d4739c5c455a4224646c8791346423c879132425c45596b12e5dc538b52364942ec7140cdb)))
(br 115
(k 7 16 0x13721a2ac4c8ef1ee54caf85da524fc4d45287997621c4bc9b0db17616eafaa211694a361c629c8185d8e55445b87148412271a0a0a53dc5a9031f448c6d92526e1f4434f751c14e574911762d43dd4f1253949c92347c0faae94506f2ec818a7132544368ad14f1d519)
(br 129
(k 7 27 0xf3274b19af2f65ac8d9712f250ca28aea5e4fc13d751b65bcaba4a1bc458e52260489562266da4a574494bb07d12f4944b89f21c44c9f916116568b192b15a859c617138c858952ea574ad9320f32448f94e12e2ec9b13713555c4b8a70db39479843932a88918992ba394548a721647d0f01d49938cb5)
(br 77
(k 5 18 0x4945d87d494728950de2dc3892b20a7b90f16a29c398990f3114288db)
(br 143
(k 8 22 0x7748cf72524bca985f5552a69a94726e1c651c9b95b415250f720a27c91a9e1591768991b3cc2ec22c9d0f346d6b0910ae916244f716e1169b9293944949f951272564a394f25e4a48c9052564b8489292465382eca911b14e52a1626403f57c4c8f716e18ce32d429c488244a73cd0f12512907314a9b94f25e27c9c9524aca392310543c494931256544ad3514f22c294ac9391252acc592b28e24cb69510a55ac2a49938c46c3dd1328e4e48796a07f4fc8d8a742c7d0a90ee1e68d9370bb4143f9191552be48c9589f28e4dca893f42c25c990fa2aa878488992164584894e2d487)
(k 8 23 0x12f2ec728569ee23c3889516e29c4b8990fa1325a88d897976394538b52943dc06a3b9227ba4a1229b848a7e5744c8a711b07744cb515d1267288d95211336c9705143538ca88b512a4d49b83b9ee2ad0d11b0a78ee434558b30b64dc4c89712a3d9de1222e23a89909341453a1e16338c0f63b9de46c1d55127e53c24cf708a20a3790f0e329ca50728971dc4e8bb3cc5bc718a39261267b88d966132558244e357464cf30e31473dc4f90f2a47d55c56c548ef1e63943cc3e9260ee4349592307a124a88e50de53ce30e529d290209e629c3888f0de36c719131321f45aa1629e29c458b524a25c87))))))
(br 220
(br 115
(br 62
(k 6 22 0xa389132a61c9b85527e484b191920a15e7b955156718b31033cc3cc6d9211ee528928ab206628398db26c1c42d4794a43091f)
(k 8 31 0x29a24c4ca3614a938b334a3cc478ab2522364d88da4631457c87048aa2aa84aa8a24617694a4a1769c809b24426d4d2aa5aa362aca2ade16a16f24453a9a90845a322569f93705d8b782e8a711a2b55127e1b4910bb21cd293746c9c94f18a49ca291924a9785d85a8992450308d96a49c9795f14a244b59ca1169e8958bb25248cb19552d64dc5392124aa38958f74142d64d8870b52541b4911270f4498a78a515146cbb1190ce27886b0e16aae8ab14711b2d48f15d15622c4989b12b514990c50f746d211ca27a3944192b1365389087928e92853a0a2464fc9792b07a29e399e60f71de868bb12b3cc389632d648c38d214e41749596b12154ca79272724f452822d4534a5bc5d89948c7284c96a495032bc1bc628832be12c5b8a50b52ec9e8b314e53c79937272494949472464151f))
(br 129
(k 8 25 0x29c4bd6b18a53c908b524a46499126274b394f12e25e5a8e528a29c4bd250931762e655aae50c4bc49a6e2d64ac5384bafa9f89c94512f494628e52ce29ca193736c25e2d4911372565793f0ea60c6285a9264951b0b517612e1dd6b0e629d1938c2a28993612f2450f04eaa227aa7a4609d21e47c918972446295d14e4945a8871564ad0b06d9c621e859511ca0fc5d91f20a528529250772bc26d0b0774f4ae89189121c4bd2b09d25cb695718a5342a2a294e2364f4e517679853d6324a20c5290b15a5fc9c96b21e28a9e852a4647c6289b10e4ac4f9050db39527)
(br 143
(k 8 24 0xae8e52bc488488af51d6746cc18792d45b8871567189505da325287f09794d38c8d89526e21c528ab61c3dcb305d95534e59c9faa65dcb588713e51c2d52f246a7803a2bcb509621ce318a4c88d94749428e719b70e31bc5d8b714a2cc439130e3494d2a0a29c2a25347b95329e4fc5b89d1768d88d88d95e92892a262428c9e62322aaae84f14a1b448857a0a0e6928790c21c65a8b31f451c7b9292de2ec3e88b25648d0f0c5871ad6898a71764ac488b529e4bcafa7216e4949e93921e5ac5294749c28e28e9385aa267192520a1221e92f18a2545587f0972945d90f07e48d0b)
(br 87
(br 185
(k 8 25 0x26ea99b64e49193d2de38d1332a394bd8a729e4952f2521b65c50d10611b38cf712f29e5d84e5712469084b92a28e3dc9b1471ec44c5d8e52aa574ca94f27a4a4418a7a4629d0f0aa9b6958958e361c071514aa85514a3944d98725c9480f47d14eae92124a12e7b89289e09e1ec9e95128e435230974ac1ecbb3cc5ac274f34144e48d88d8993dc829291394949589ca7e2369084ca1a1ee5d9562361c6979371ca58c3949ea462ae13c770633dc958574f725ea987b95629e828a71cc156898a52d61ec9590f13746d27)
(k 8 27 0x36c53889aaa2ba2643d98b13646cf71134e444d3d0db4ac4e5470f725c38d3f091aee51cb589743c4e44955d22643c9f98725627eb5889a8e7984a4f309c9e638d2f27ea781567b9165d89c91b1e64845fd1312e43c46d2b0974a45d89ca8e12e929de2468983b2ac948733161ac9e85d14a51c8783955d21e51cb592524c9589716a29c9f94f24e4bc27a60c9395f176b594f2ba6944ad2919543444d4711339449c8da4a6d87b95f24e43c918a528e4188715110d15d2ac9924221a53897a3623648d2917f51c5d9e62562d6aa92328e1cc5751917649c22cc50a54e42ace51232725547b92926e9288cb0e1234945289314e2650504b2362ba91a421b648d4f14524653c928c543444c9187292623cb538d57))
(k 8 30 0xbb02363a9b64895d0aa9c60dc43d6b0ba1bcae9875349f8ef0db294a785d9ee4a42ed192d4599050ca979294aa8e51ee9286d87f29c798488b512e4c85d90e10f28e6d8a39530e348c62a4e4648292b16e096438b31514dc9f8f712e4a48b0bb10e3cc4c9561762745ace50571c69789730e4654d27e20c4e88f24621e1f97107d3dcb514e16a12eb98252642ecab0f72546287ba0a4a446c574f742c2d4488993bc1ee539e60fa9285d84a5733dc1c50f21638c8288794e16a7284e8bb3cc2d49129454c5d90e4984790d0fa29c558990ae1cc9f95325e4dc2d49293a36c9b)))))
(br 87
(br 115
(k 7 16 0x2e29085da0a56cab8ef1ee4ac9b84c8a2ae28d85545a9c64947293d57ca38b1a5228e57c9c9951768684584e5251c44c9560a746c9294725616c94871242554828bb3cc1f4538ae9321542ec8b26e12a9086d91e105264528a724519)
(br 129
(k 6 13 0x2c65dc559512422fa2ad1f12f4ac17479b0e1b68984bd732b661cb597d49c36d190bb9e69186da1e21e2ad37)
(br 137
(k 6 23 0x9f9b6654728912f2494db15620c4da5e1fc5d86da4e48c1b671b1e1c69a8ef1712be20c3d8571763bd4709924c0feaba0a11e5749b89d16a8788d8ab47c08a1d41c8e51224acab1267b89289917614a4b82a499654f3)
(k 8 27 0x48c26427e97af27988b12354c9a85dc8b2ec4bca892b2424f4ad94f2aa6d86da4e0ae29c48cc99b6878488b89c63bcc39191ee5a89187196a20c7b8730993cc5d93a1ee3788d8e321e9b8958f71e61eeae9870ef65448d0d15d36cab09294f2e27b89b1b62ae46d2f09751c9b855aaa3942453f0db0db48d0f12b4e4246979532565ac9e9471de4fc2a50f0e621a4b8a9a72246aa87ba4a48425c9284baae484c9a36798878f714753cbb63d291164e4978971224dc3a95f0de494908ab0979c64dc94a3620c46d5314e4ac828918389567b85dcf726c272878f621a54451d7930e28e8796b10f24a24a7b92353c51c24d230f62993f12e1b64a4a72567989286f2ec0e22ece321e9a826d1b49d730f31ee5dc3cc2a4e324a4dc9f8732ac4a4a70f325c151294f31561569a8f61e6a382ecf30b53dd230bb09938c164b529e4fc9e8570f639453ade1e646d0f24e4e51f))))
(br 115
(k 7 19 0x56a361d48292911f12946ce511e27ea788d8a79523148193f46453c710e314e48cf704da364c89a89b574176458be0bb26a48a4a2d62ac7995d14e1552109115252824ca992315f1cc9487526e4949a83a94a8d8612d40f72a49b27e1d48d93507a1b4928591291e65da1a11b38c6293921a494a283a94a3dcaa88d9e6264559050b54d438d4711f4fc7d)
(br 129
(k 7 17 0xab11f24a46c879ca25c918294a73cc4950b2ba24a246459762164d85296a0ea26c9943d254bcc3999242644d698d2725849f91f0915b4ae9511f41c62886d8ea3cc558970db26c89899274091132ca8a936c29cab2265745a8bb25641535)
(k 8 26 0x22622c2a649892a2657c5b92b3dc4952f0a549c22c5d9272461d446d5d152464a792936c1266da1e25c298830be4a43f8671ee2dc2288b26a2744988d8ba2542447355cb50ab1b65385a9320b515249c5d85b51c8691b105226434afa5e4d4a9853a522645b8b31567784e8db16a25d0b038ca926aab8a5aa242c1d4899250ba42c9a96a19512644c9296a2645485d15642c911f42a62ba3b8a912e2d51303f4bc09f0fce329438c5b16e24c1168d8ab1440fa2d4e326438d270b524a144a7a8e16a04e2882da2624c978ab07e85871a520f7176b898727a5f4a897926e176b585994a42c93a0a226878a747c2443e93d2a24a42a93f22625c152a790b0a525c89854a1e2a24c89ba7226e55a3e132a585f09124c1792a2ca96135a5b47d27429448976798494bb07d2d49b))))))))
(br 77
(br 119
(k 0 0 0x0)
(br 150
(k 0 0 0x0)
(br 206
(k 0 0 0x0)
(br 72
(k 0 0 0x0)
(br 98
(br 115
(k 8 23 0x3a96b2763dca192f16e1f43382d4b5a4e48c4e4755b49489ca4a15e8295510626e1d454a361b68c90f0a92d625c9c94324e48c8186d92321aa78874ac4ac948e511e5b49290516e1027190d27c2524f52323249ca19371c6272828938a946c3089921e798958f323236c464992b2394ab08f2da1f47283f24217c9289091924a4bcb6a0641424d0f13e5985bc5aa364f45787b94311651ca79370be25e4c89f2727988d9ca1e656ca388b28625c728b52728782a51b12e949050991ee1749f8732b25bca18b512e8687b872a066d88d96e2aca7)
(k 8 27 0x9592924a1f4549592da4845cd2716d414a9838cb710f36d2310d2565ac949832424145487d24a54d8110e15e1b695a260e32bc5b0e346416e7ba3612f36dab04f11e4344591b13e4fc22c1dc4d24a6e46e4a32660fac088110e27ce309395e9586113236c7293721e79846ce31ee36c7b0b7a5e52c9991929e25c4f93f12b07729e879b69d8284519ee21c7985a9c627c459432b21f454a1603e9c65b8db16a4984c8b515e558b99660db13e2798314738c9291b0f64ac55a0604095242cdb16a4a43990d0b646c518f72762bca7))
(k 0 0 0x0))))))
(br 98
(br 87
(br 113
(br 28
(k 5 12 0x3e8478f29989a2844986f06f12c51846c831dc1f49f1333941f46d)
(br 171
(k 7 21 0x2ba45a365648985720a2b24381c4a94945648d8aa2d63684f8ea13e2896f12519c494b70b72d427c3b8fa0922d64588d8ba6044383e96e434a515327221c7291e1161162595623e25e928798b70ce23c3993744c5a891a1a6045287d24c07a298790a91745b86d11e2d519)
(k 8 24 0x1232062b24f8a51262dc27d4709f5ac24cf309716c3c8818ce08b44c5a8898d67288f8b1ad6a78a8a3616a5088d97312313eae94f14f4349323627c518e50ce4dd251251ac27ca116a48424d050c591656d0325e20646d1f0509166e44b04b2ac48c8291f12546c558a160c3cc8295328e284558531161d58113c2ac6f08b2b22064bc918e75ac1e6aea3619c4184589e2d67283a8921ce3783e82591e24c4191b01a5a86d04f1e422ca1054916869055b41f53b027c5312e58c3a82908a9994f00cc495524227a4f91b05d15c3a83e8c6458819460765593b08b1bc096518a24bc4cc3e96e0a25a8418b50fa1dc378ce48cb78799471ca19c418a316e1ac1f47796a4984191b21d2b)))
(k 8 31 0x8f022d4f23c919e64bcb79792ba4ec939250822d4b188b46c4ad0f1234a44a447a0a738878be1dc1cca983992b4a51f0731ac3d8458b52ac25653c9f91b39c928752de51c2087721e1bc5a93324e8689594614a20a5b86f27651c4ad230be43c3d96f1461043b9593dc39d3715324615248c5ac5b9232a24a51b14611b584919265643e93920a1528f84fa4e2ea49c918a74acf311b11f2b6544b789f2ba4e56b0ea5645a8a1072558418b511e1ac23c8b256878973bc1063984591e49c9096f15619c4151f15256422cb70ef28c37a7a15311e574ab8174f307218c369b929c23c5b1030ec3785f0d67387b23e28c5a8ab26e8c83990301e5192dc559e64f513))
(k 8 30 0x1c62cc558970a929c3ccf72161c60ce0ce798a92324e428d0f29e5288d83b94a4b8e504f9c6898528979c64fca792742c0e6899260b33dc8582a2b644c4f91912642c4d09f04786713e7b9521dc3f86f12e4ac499561525bc4989715653a3e14f2cc51c558a527e52c9384d2ae054bc93312e13e5987716e434a79c6051a26438b67783ccb300a92677871956166268604a5132204a395725648c8d94f1ca7b8a70ee9d8718a527650c778ab14f11643942051a1e528f715f29c0a343cab94a53c9f8a114e3bc4f8b61342952715612e5b8e536c13e36ca514714a134508772b24cca79c629d030459c636c5084bce312650c5591f1cc2d846ce33dc36d3b14e40cb094f0ee5a85753b43dd513e04a8690506f21c9f8970e25487f2361543a87929443c8286b13e2684095610e92893b721025a85b4a91744c8a11262be5b8a727a394e7))
(br 87
(k 7 22 0x3cd0f0664842d8ab12e19c5b96b2ce1ac958e724e0951265748b2724341554f24221e54887ab20ec959de0e522ca10b748c1fc718de11e8182ae22d272b223d330de3949a96744c97815222c9991e8991b11b19c4b92d24640c739271261bd25)
(k 8 28 0x308968b30b644caa9352ce55d0f24e2362d4e70955f44f81dc7392d24e42c9514c1ad630478ee1fc4f9160ee9785a9ee04d4b48308324c53cad2445b845942276284ef1421ac3f95b28e4f4938e748446d3313e2564a88c85e1de898b7a1e25644d0b0338ee4e87b85a9422d8a18e712a27c9985aa1e9683bc530e712e8d92d06e274728e20e214f204835743bc9d89c94216c309330e2718458832b414cb32942263dc2d8a913a27c968e308322646cb508314c22ce70f72cc5690b29447a4a11e2264593b24e24cb18a314a2845696125e54c2991b1564944f8929c68181644f88353c3b8afa6a19c3f84891613b23cef10349cb58419ce0943bcb50e2284729251662dc6f))))))))⟩

theorem closed0 : ClosedState 0 238 (0x50004100000000000000000000000000, 0xa1118040000000000000000000000000) := closedAll.1
theorem closed1 : ClosedState 0 238 (0x100000050004000100000000000000000000000, 0x100a1119140000000000000000000000000) := closedAll.2.1
theorem closed2 : ClosedState 0 238 (0x100000050004002010000000000000000000000, 0x100a1199140100000000000000000000000) := closedAll.2.2.1
theorem closed3 : ClosedState 0 238 (0x100000050004000010000000000000000000000, 0x100a1119142100000000000000000000000) := closedAll.2.2.2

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

theorem result : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H2_R1.H1 := by
  intro c hr hb b0 b1 b2 b3 b4 hc
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl
  · refine use ([(110, true), (127, false), (112, false), (125, false), (126, true)] ++ [(111, false), (120, false), (116, false), (124, true), (102, false), (104, true)]) closed0 (by decide +kernel) (by decide +kernel) hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · have e : c 111 = false := hq (111, false) (by decide)
      rw [e] at b4
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl
      exacts [b0, b1, b2, b3, b4]
    · exact hq q hm
  · refine use ([(110, true), (127, false), (112, false), (125, false), (126, true)] ++ [(111, false), (120, false), (116, false), (124, true), (102, false), (104, false), (136, false), (152, true), (108, false), (92, true)]) closed1 (by decide +kernel) (by decide +kernel) hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · have e : c 111 = false := hq (111, false) (by decide)
      rw [e] at b4
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl
      exacts [b0, b1, b2, b3, b4]
    · exact hq q hm
  · refine use ([(110, true), (127, false), (112, false), (125, false), (126, true)] ++ [(111, false), (120, false), (116, false), (124, true), (102, false), (104, false), (136, false), (152, true), (108, false), (92, false), (88, true), (97, true), (115, false)]) closed2 (by decide +kernel) (by decide +kernel) hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · have e : c 111 = false := hq (111, false) (by decide)
      rw [e] at b4
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl
      exacts [b0, b1, b2, b3, b4]
    · exact hq q hm
  · refine use ([(110, true), (127, false), (112, false), (125, false), (126, true)] ++ [(111, false), (120, false), (116, false), (124, true), (102, false), (104, false), (136, false), (152, true), (108, false), (92, false), (88, true), (97, false)]) closed3 (by decide +kernel) (by decide +kernel) hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · have e : c 111 = false := hq (111, false) (by decide)
      rw [e] at b4
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl
      exacts [b0, b1, b2, b3, b4]
    · exact hq q hm

end OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H2_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H2_R1.H1 :=
  OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H2_R1_H1.result
