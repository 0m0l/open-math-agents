import OMAReductions.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Branching certificates for 3 groups of fixed cells with cells 0, 110, 237 red and 111, 126, 127 blue.

The lane-parallel unit propagation checker on `Nat` bitmasks (`step`, `advance`, `splitLanes`,
`reject3`) and its soundness proof are adapted from the merged `Green14.W_3_15` certificates by
Michael Siebert, from 218 cells and 15 blue terms to 238 cells and 16 blue terms.
-/

namespace OMA.P_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2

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
    ClosedState 0 238 (0x200000000000000000000000005010005000000000000000000000000001, 0x4c5048000000000000000000000000000) ∧
    ClosedState 0 238 (0x200000000000000000000000200210004040000000000000000000000001, 0xc5049000000000000000000000000000) ∧
    ClosedState 0 238 (0x200000000000000000000000000210004000000000000000000000000001, 0x10c5049040041000000000000000000000) :=
  ⟨(br 146
(br 104
(k 7 16 0x205271a615e9793b28e48c1869392327c28d430b517a204678b30e25b89b0bd44c2f45b9470b744c4e92f166276678cb3dc2265b91f2ac51a8e47c9393b15616e71848a261c41149d0ea2764785ba0e3028d969075554e7)
(br 152
(k 7 27 0xe29392f24644ce094334229c9d8898a157c2a9613241466193a13a4f85d8c71ce174ef02ec753ec274ef1ce11e89956113274a796f33c274bf0a319409d1ec5f84514e155a90ba27c7909f34c46c8987931433c7199619e7b8649911ae0941c4a10320a24584f12e20c5d867879174b70bb31a5d44e97d2d46b4be8d717e03a34d65192194cc9810d2534a296118a2dcbd)
(br 90
(k 7 21 0x1f62844c96115e618cb17e28671893a0e3dc39c8399e1966283f9611a43999e2ec3199914e13c558310a2194b58c5132778679a60aa4d828640840b1e176a6b024b4a2819c205592de2fc359751ee26c5504ab08508f22642689d2dc28c30c991962dc410756441c8bd)
(br 94
(k 6 23 0xc51592461047508f28c3c86508a4896307a1644b8651ae3143b88f14e27c228ba4dc5ada52fa1a95d54729a604315450539361745f8d315e054628e718627c5592d0a21d4ac88f224648b7)
(k 9 31 0x2644784e96651c1464894b0820e4279861742acef09d29c578d316e33c5d8c918a0648534bc9f1021964c8b30c71de518a682e9de5b91b0ef29e898658ef2ac2cc9d0d095f13e4acfb18a2aca296730c2dc324ef52c2ec6188b2ba20cb78cb14e3ec4b8b70993bccf10729624e8992f0f23bc1749f15648cd30bb08db424ec49d432460b2ae95728c49c64a9620e1dd5913b0ee3423aa260baa784c8f273851ccf1a62dc629ee0c318a3a8ef22652c3149f1ee0c38ba2a8c52dc2dc52c751ee44caa8a739c0ea40956c09421325f83145b2c64dc2ea0e314898af07a25cce9450fe27c7194b30c538e70c52ac5b8d2a9a1344e8691322fc0e9790e2448156578b30af39c678679a63bca10318e728c948a72f20741a84d26cb381ce64899284269c10aa514bc95544c264f71ae1a41ee3a9221e4448bf0e2308618409ae1867d9231c607528c8998e15f1d4f70c3134538390af18629c690f21365d829c991742741c84ea8e174ef0408fe658b594507548c559a60ea1666787b9560e65d8791021346109906730c5091215613e578d71361a40685098614212861892142188b58c21341c49d0f20e4c50d70408763880f4992de19c5d09d0942649f0cf2ec1744d2aa18a4496e0ab1767785598e27c274308a70ba1cccf16e19e6585191330c2487790238c6b8690f26482b2229021041297e0c349c45873012084658152fa0b45d8b70ba1141c8310a30c341c7782e8812dc174f72842ac5d8b710417479027cbb41c3d87932413a558b31a4324558c23226b8bf1556109b0fb2cc7b84117e2d62048d9232ac245a111229c49c6115f32c265430721543f8598390ba224538bf23a604ef1ce34c5d8ca2be2041949923a114268790911d44f97d19e51c2e8d30c2224648c50e22dc51)))))
(br 131
(k 9 40 0x50c538c924e2dc229a533a4a4a687785ba3e2ea47d330b54dc2845da3616e918c68ba11f254c91554ac29a5a85d16ece86489533448d5d05a9421752905d1058117a2342aa5a86192a4c80e84d81747baca93b12674a49551de574e894b2ea704698b70aa2752d0ca2ea0a1aca2ec265272bec8a924dca68c8b6a5b464599149474704b6b2a324468baaaa61412a1d5a15642a9792440a23125f8a491d17e4ec958251cc5354b3225a8650755941cc951ee564c288d14d276ba84c94d29218c678c4aca2344a9852ea4d85b9ae099144cd14d31220827e5a8651ee33446b122652909d2442645d15ea881d4939462ec3288d0b589b38a25cc31224a94b1ee4bce88dea3a126ba88119a3245b8e217659c4ecbf13a17e17eb79324bca58711225745ea8a12a03aaea5184532a26cb398612a4c95d0bb514bc889175244469292aa084248bf19a0d43287117a308ba8bd0af274274b514d49c274550a696a2bc2058925e594b717513a3888d08e8ea6345b92908a154468ba16a5085a99a6884a44e95f16a4fc9d93312a234be8590ea6f497b22224c69c132a724b49a93326843097938a514ae95930245c1c5751922f4c529a5a89f11257ca496d0aa6b4938ed06248c0499104a334b28518bf16a3bc5d8d315e2ca6692a28a2bc5d0a696a2242e8425f42d585093a92c68b294d1d4ae861ab223428a5aaea0990ce4a92b09a1545d88212a2d4578f7063146618af9961869586790f15e5246588d34c30cc71450ba30cb72845145a8ca1860c24c98a0f72dc6984d2ea2244d8c513a28c534c32ba49c3287511a334578e20955942a8b72ba0843a98525609559c9d8f712ea2975082314c688d5442fc2dcb534449c9791b3242863bd3b2a23dc66aaa0a13147b83a9322d40e628cb5186408d10ca17463462aca0ca344bf0811326683bc9918446a521362464a8d70ea28aa685511a1a4628312b24a4648b52f561)
(br 101
(k 8 27 0xc918a3b4a4877126534f709b30c4f90f03a94214cfb0920d4a28651ae5441d4898a723e0ab5942ac7515e1fcf722e43c5f84d9c60e21d45d15f286228898a313e174a88c31162ccc526414650827ca12acc08bb0ca2a86b8f72a21a435c8791d17f284c50d7204b48389924c4b7062a923dc9493716e6149683a8e2668978750b72043f8a109a18c2a84acf726c5d91f2360ea878c933c2ac628791da204a88b729a194a29a614d1f643c7b922514d10499324b48d84523e1349d8c928638c5f8f728a284698b755426e5383f92e1c68f8af13e30c2acbf0c531a878514b598a1a6898f723e244329ae25e34c57a5a14e3dc7195926c1464989b286204cd17310f4bcfb2545848b95f26e4bc2dd1f0811435843b5311424ec519ee0f74c4918619028783c90f3444bc319f616e5d83984193230c2646923a1943a8bb33cb5)
(br 141
(k 9 26 0x5e8ab15e5d8cd2ea2fc6185f9c60ba5145e8b52e2124e703d902342509922966883bc538e317e1462eaea344910bb0732ac7104928a292ba98e12f27649cb29765d4cf2562c233c62a1e0c724e39c39d5110f3bcb884699e2c628e939c6515490a21c42ca5f9224ac991ad175644b89811a232452d610e2aa85d4bf2262c29792b62409b2ec348b31a251ca5a5e48c9b92b2dc2924ccbb302594af94b2865449d9272464dcaa92b21e698b297528a0992d4325752ca27ea29ce4dc4cca28993bc698c722e1a68783bd5116e344cd0a11324dc8799e0911024c971524524b8a5e8e85089517a3bc4692f4bc778b314e1943bd4917e31c7196519e34c959515d44acb51da0cabe895ada19a2fcba92f1752d4288c36741e4b70bb19233cb18e31064acb2a8a1ce2ce4bcef29e344958bf1a638d17117066a2e4bcef31434c518be9923ed534c417a176519de4dc16ea58953244887189945c618939313023bc23c8309559c8e8c90c938c2d4caa3e4fc9b98514b156a28519a22e2aa9ce0939da2ec2e8b328c4a9170e751c4087111715e2ecc907a274186649c63444c8ea1762622a98e2aa4745d9a60b539ccf04c9de176738d318e33d0f0ef0b19765bc7311d5d44889895e28c1927791d2dc3bd4b18e0b524c5b8ef1127385b947344585274bd4d)
(k 9 31 0x1ee4f84f9f634c49cc32be1ee89889926474a9851c933bc51caba4626c2fc47cbb0ba0e2aa89911f48c23ec1a8e25a48d7512755c30d671234dc0c64789f2527d87dabe17e7788f9ee0ef4c4aaa262be18e938bb0ea4dc7187129a3ec9b39c1276545794b2ba314d31225d41c52d0b51029488d09b5143bcab28e24e648bf0879a66b89399e2668f8778d712253cba94b17e3dc63a2e39c254468bd1751d431cc5175574698ba9da2d494862a1e2eac88578ba89839cb51a223456468aea33c2497d10211a3445ea8a17a2e8a29927d84e8fb2d650c489452963342e9471751f6918768934ec5152b12b21e3344a99144c2924a8c529a43c4f91d2524b4289912f4514bf0cf2d426c4889519a4093204f9762ccc50b54c43ec9519e324ba93b0d734c3ed2b0fb48c5c51f12b3dc3249487da9a7385e8b513216aa68a2252534810af34452444cef2fc2eca68c556465c9995f2762fc938f734234469a5a0a48c206a989912b2ba81741d4c9126204aeaea284938a62eca68ed14e2644e8651a2488389751a28e94697844c598a118e27c618e324635ca6ac25442c971274988a68a2724ba8250a11754511206a4c8411a22f46684084c56163cbc97511212f43c7ba9a102508b893248c534c79ce29a22e2289938c29a514968d31424083229a39d3713a26e1cea68d330c164208d25a826c1749909a1044489d04a0aaa693109d28545113614285750a1594518cd3223447107326228a598459de2865952919d16638d1d0af48c4bcbb0f726c4c4cd08d131144bf1471473dc5d91d31c3dd0f0458e25149f9273426049891d2c22ec112899de266878411366b8c3314b7))))),
(br 99
(br 128
(k 9 27 0x192a6891a82314838a58b6a823452f15547450490abe10b4bd6114151c262a69c2282554c28912be2d5490e1282b28a68db282a18b18aa98a9b89ba2213726c859471c21c242d3109b286a786d98a29e5fc5fa9216a12c7d95f19221c4494733c4c511574214908c2a828c8184b509221cb08690751c42a8a32ea3a426eae8f219eab850565214504890ba3842ba4299203ba823a9ad08a5f4a19371122448c93a2ba628a914a9389b85a9862826d93118a10653889ad62cc224348af9222749b8988f21949094a26223c978e210a178619d21522cc5d8a73240bc9092612f2945395334e44c7d94d22e11cb284b1ee20c6d94f126558a78a71f629e498429566786da0e25e2ac478a090e658af94b4742ac156428650f2174448931765291712f29c748fb18633c1c4c509123c4f09794a10e478389565fa8a28e28a49c9b8afa32444579865e42149315f2ac978539b62322cc4291133c20e619d211230c215193244654d0555ac57c4bdb150451caf97f50c24c528ab15e6247484929a6046589d146224e11c23c8cf2f25049b92130210e658490a7164418e90cf2ac5d4750b5224348db1925344ea9e2322461ec619c218693848956554a19a207730c528e11a22ac33c8711f24c4d8bf0a3a3e6588f9b685868847cc3244578490f25ac9393108a53c5946d85508a2bcc2a8250c428e211e33c838891965047494d15a1a4388a313a36c649520a950c8f92724615e47ca5147112619373ed2d)
(br 123
(k 9 28 0x9b8598bb0835053534629c2c8d116317e9885dad626225eb1a9e2624782d53751c58c2c69aabe14e5791f11eba85e54d37a694d895f25e2a44496b2464ec4c947282b88a38ea26a568295751b6aa848a0a28e47c838a519623c4d424cb517e47c5588d16129c52907049a62428a09965d89a8e21764bca193b53c4c45909a9064c8428b52b4176989a20b54c42956532a5d4a28a72ee66c4c9b128e504af92f5c423c1e4935542eca3a0aae826cb519e2ce4c94925e16aaf8c54744c423e5385d20e13256a6a34451d4509aa3e53cbb1355345dc68aaa1435348c92326a13120d7513247c34555504226bca3a262554e96041ca3217e8589b172154248988f2114244531b509129c7509153cb5820aba23242c6913751c2d4528692a41d49909b224224811b5262708bf947274514710e950424c47c579c2264d110716a8ea5a1355043a93b14a5c4968912622b429d4f23a4144094d0a71748387110a64839c558af12653c2b4cf23a286648e12169892f28e41517)
(br 133
(k 7 21 0xb34bc4bccb2be1747557c8baca1ec5a92f11221c708ab9861171d41d52f264538568c927429cdb18a9b897897aaaa384245fa6ea1854ca722e264448c510e55ca19470eab18b39232ae49ca197622e67856d4728658c28c6b08712c298b199610e5d8c0a6a11c58cbf26217e5381ac659412b4a68bb10e5585d96615a58c548d114642498aaa0ee52c5f8ab166498424a33251f)
(k 9 28 0x8494928a50c2ecb52824c44c48f10626c6584194e21c6189317e196554a1a2e286968989352aa32c418a3136294439271862ecfb13522291824d4322620c5f95539c2ece9056a2e41c45c83a9e2bca19350c329c438c911d1f65ac478ad26a03d9f69aa0e26a6495f08750c8985d44749c325191415c4cf0cb20e5f88988c97e4248291d26a11e7d8c095e73ab62429b92f0579b628c992b632c4d8d12824d4579062947d91d0992863a8e710238450cc90fb45c6188715f10953cb38295194b44689089e36c5397f0e14d49d84798639c8b9761768983d88ea5a524738e124e4849d8db1862be8c896a962bc23cc507b29ccf0c51764d49687399e498315374bc464a292d0c9274aa88126e2bea1847afe1ec3248922e39c3249326a2a4468a793226e44d2f0bb31429caf3a547137282122a699b030aeaa386288755424c4ea0a6244c482a9229a2e6bf89aa32414cdb22262464d10a732419ea095219233c898b31632ac44cdb1412ec4dcc312629c464679411869894f1a23158109311e344598c31564bc988ba963604e109a94e1467d94f0c9554528538fb2a44285394f464144c319b2aaa18829353842ecc50af14e384528a92d5211212aa2e64dd4326249cba8989475944152f1a23142ece14245747092115e62c3a420ce16045d45795a02615a578b319620c4996514eb1824563286a585d89114615c9781dd6330c471210e924250c53b022f28c8910c349c3892f1a25957f1832a63853109a8e2aa8aa9313023844e9411f6264528792a449cc94b51f))))
(br 103
(br 162
(k 9 25 0x2a44389528e5a8b9121274588b306d2046d86d89d22c2044149d09a1b44a8a917e2e45a8b32448f0bb4d458490a56092584a72c60968e82fc598911b622c2d4b1091116538bb1024144691e2e8548db26a24c23cf71ce4acb18a723a298c915f17625e7d8e70ee1868985d9ee45c3247b8b11b62eca4a3a1b62865da0e1668587d91351c628b091e06a0b3186178212164a86494e5cc708649120f424cdb0a92c45d854956127254714042a42ec8f12c234910b32ea2c4618e719247439d7308b186838b9a861667d82864497642cb89312ca2c4b50933154d0b10ab887404938571ce58c8e8b30ee5481e94e204468739921667b85897613c5d1ec2925985d1b651c8e842c95262384b514e1a62ed0103096aba81248e9012ec9083196ab083c98a1312e44b0fb3244ac41cbb2022cc4ac911921922b8a70c536c85956428166a7a962ec3592f27e57c21cbf11e166938d318651c2fce73cc544558b510253c4889aa9229c3ed2d12b2c42fa83893a5abc825ae2122a085444ea563151908b3cc2451312d23c99)
(br 90
(br 150
(k 9 24 0x9591f202a0a4e2ba49c59a6a2026990b19126251d19147624225790aeb422baa5a220c2348a38492e434c7d90b12747c990a08bb8c24657516d4049d8a1a3a11e459b164c23c124810f2264e1065286385710959010ba624b88809e64ec8e9191014c47088101f0964ec8c9310f253456b86ba8992a403b1124394d14f2cc9d91d19f5c4858f70dc2da1b94f2225348e8a90fb18c0dd3b6ac0e41ba4e4c4c99222f2224b88951c2204738a71462a4c9a421c20aa9397115210c31ac60d8889574808ab25641c4885697e938d89ee3624a9210ba64cbb0479220ea23d3128e176a08a390222451d1f11d28c24423c7940424c549e60ea4c85684c8ad1d4e111d143404bf8e722e4bc28ca191f51c50d710e12627b84648f2169d8af947049404cd8e7505c309397e57ca790b29a2ccec8b6a8666c8f97f0c32be2e27d96b35e52c8f8e751c79b3e1792b47d91938a654a69b5222908b192120283b0e1471d45489114d5c48e8bb1024ac204404a32244c56311f3cc23c991312bcb1)
(k 9 27 0x4d45394f2e2464534248c6ac21ccad1714ac53c465275246357d14d2ea684c496111e5c56d089a8ea08f301d5412f23cca6a6a4844297f13558c7098d47c152a3a1223e8588c89a9414acf71024acb193b3222c44582c4fb12c3986110a23c1d5115d4b885921623e7983ed11635650ad0851d5310ab9632866d4bca9a224535211722c4bb2021322922646354d14d44cb098a2eca18518c61328484c9a6226548709530d257c5889915236c889475d45248393b2865d5270448922cc4a92b262444498bb12f1ee2ea8992b18c5f9494d51d0baa8e5c44292b23a444858bb12b3cc589013aa23247a7e29a2569a89aa2650c838ba8594c48f8f72162ec264ad1355b434d012323c89793124e55c4095f2822e45f54920242cb688eaca488c39410d3286202ba90b14636c73a624bc8391f161202628990911b68c8569471022864c45d8b30812fc8f94617e4442b9221466d8d320e28e5388c9329386195723247d7f0899266c4a196d24e9a807ca705f2ac0be5d922124218770a62c44c90758c20255823d312b42b4993dc30c4084895a36c29cd308f2aca083109222c23c6110b25e4ec45aae2324c845a6a9f8485413cd5d))
(br 144
(k 8 29 0x28ec289594114e6047d9264444085921651c389c118a4a853a02bb8bba766a48c83152b58451cb09432a244c84b4a2c29783ed2d60c4ec9587da5a424c09175fc30a968c090b5045392f5ac15241d2d5e429c64ae2147282204bc96125e4aafa102544629433425f47997927642c258db0ba40488ada23a9888091f2265048c90725e4c55d0a710e51c598713124ec6488b1853cc5f87b16d41c8e91111d584898a3a824c45052f15128673a6a25e29a18656a825fca191d11f4ac31547191214c48a712b58415a8f8c9256534b08a711e50cfb0a79f630a4d51f54413d170fb39d05)
(br 171
(k 8 25 0x29e444c328228c64849a0247c1176cd7315aa68459ce244b2a6211f535952a21ce30d2b13229c384548952567d9071011414c561046aea31549095a02c2845c129072563a895aca848a89711b6584a3851a5e5cc3854d12f5f4af8adb2a20293846a121b6a48538259562a2524fb15228c5450717e424c51431f651d8547453427ea69515d4a0895b0a1cc9d93115d3245046d07529c5d8914644ac4fca38f32964bc95a3e45c4bc649f6232628a0a861494ad1d4140715748b1f61125683994e2c4575a529a1414c56515d26442d111075443cc575316443025fa9209924e1c56b29a21c54a5616620e47cbf30c264a88ad3121c4b08a8a0e4ec47d191516948594124ec285d84694e5745991f16350485a860920e65594116642ca88f71160a94c4b58e711f57c9594960426253a8615a32428d475742a54d0a19f647c9592620e2b44c97e17e618648f716b4ad195d535)
(k 9 34 0x4744442a49522e30c1ed650c692a838389e629c6349927e488b2ac21662e8254839512562fc3b8b90e22649f8a7163574c69221a88e8a623a2285516533e3288c8fb17e4ac2cc7d8a725ec6a0a18d25a1862e65598d1622cd4d1f629e5385d8ba0d45047b9474145353f1324891e23a248a894926a618938ca57ca1861a1653ca5853a7e20e7d86191d38423e6184a286255850bb24ee184ea0a1c429c8896509526a194c30e606ea789306aa889aaba12a8b88b92b262c68f71324889a9052a4228551051d4578492b42965952d2fa414b08b2905282a88c6a9a4fc4bd5d18d1569888889219f20a489312cada8709312862ec699c306e61cae92f27ee488eb4a1e485045a8223a7daea22e28282a1222613230c5e52d41c8092b23e41417c871664bc9888f0af26250c8f97329c192ba8712221d4538809072564589912b30c57854447a8226445956256848af9e614e8e84491939d2703091347c30ea391349c298ad2fe23a8498b2c224e21d5b13539c9d893a5623e9888b049c6126a5d4958ad5044ca8624e5f898a5e26a174b312f28e39ca70c32762bc9592714e4250770c1663092712d29c5f8ab14757c29ce718141c25a8f93b11e61873899474979050510d64449d907262475090a09662be23c9598622c4c88fae615a5584796b2b624cbf0bf28e4bca990729c2fc838a725e73aeacf8828408612ba56d412a6524499012964ec4390725e26442861a3a29c5351112729a644bc88714e4449d907292615090a3828abe584a590b1c244cad8bf1ce4ed4159449d31634a3044d1d147186959312124044c55d14723c49cf325e29ca327e58cc5)))))
(br 95
(br 123
(k 8 20 0x11d2aa6048b92611623cab13529c2b8cb55c55d0106d3cc296ab93526e574991573442a4988ae98d1b4658995041d49a86d12747c8ea0a20a22631a5590529e29e53aae345191412aa8584ec98853a6a226a08932da07ea189aa32ab84989915a1c45484a42c93b3e4b408f2645395657c59849c52a825d8529a23143cc790611324e847855932458748f3132858274e93244d44c905123464938c523a3242e88d2621e6479ce166264528d113a1a23a4bb15c554a092318a57c9390523a264a193b45d450a507526479879a6a14a644b894929e604e908f08b3a4468ca262c6852aaa1792651d0f32542644d8919261cc5d88b1661324795523a82841541131344479192aa47445b3a0991c5070830bb42ccb0470252640e93114e634aa83914a45c5495a4889d88f1e6404b08ad0d246426c992d64744653508f20439d2718a1ce3cca910b22cb5)
(br 128
(k 8 28 0x246554c328245c3695d2d63249f8968a349cab8b512d2564dc5052729e4fc9793b22e2a84b4c3444a490b244a78a724649cb89a52ea2b44e92f0c345c3c8c90aa2d531027986444358a52aa3244a93610730c978a721645c938510d221cca8c951426c93a3a053aae244c3216174aa8489364845194516a2385fd1724c1943a8951a21143485194a20c2984996a14a3b84d98622e53c870d1186a885050b47c47d573cc42ca491119244c919572564ec4b52713b4dca793f08f20ea2a320f214a4643489524c418a724228c5589d222628b384710641c34887192192b5851aae49c5785311629ca904914a2820e28ba8a1943a98912a2be8e85148ea2e28c3a95d32c838530a529c888c524e22c8d0c311e3a4d3)
(k 9 38 0x22e798ab0f315745c51440932116b09090f32d41564ec4d9864248b98d444c50e91172ec548da1513cc9d08caae4dc3a4c34843a445cf32442ca748559321ce9d873246186264f313745d5f09591d31488ace27e2654f0d1212978748c19324ec9192f22e938738f326e2648902bcc3232628e941d312c262455979276594af93f29e414a28e915244c4e90728649c978992125048c8832224b4b889123c2ac1649929c24c2a8a510245c849212b42563cc8e86b16a20c4698a5046888b1322ae498618ee18653861a4e14e979461ce4acb392f14e1228c90711a1ce3890922e53c4790e04aa46439960c357c2ae61832261abe3b8afa4e2d435a6a1e6d398f0b521c4185589b95730caa9275044d49f87995121ca192659c5450704729c2be798a30c35555308cabe0c31c4a790921c4d47984f11e425372622744d50715f49c5386b0b598629cab2862a4ad09a844a32619960373cc49957146978688a70d124cbb47c30c4d84da2e2644e8b314e2444189f92623497895a4e20e4ac8b8a721cd309308b2ec838a70a712447d0911f27430d2128a23249cb287111a22c528c33a4398a8a9e45c5499222e3cc6595f0e953c51817cc309e2da358b308b2ac8493b17f1e64bc3695b27e3b9230ab53c3ccb506b32c4445293521d370c5a6e1162cca892f2a657cb390e3243588329e32d1f04f0a330c4994e19621cbb0298aa94a9b92125e30c4649334c1225686d2623a45185f0d654c4194517653d2708750d0b)))
(br 87
(br 144
(k 8 20 0x2aa47c708e714d314555371416545893b2620e9554a51372aa534918c527639d3516d6242b5710954444d56160430c9a8a795651c8b8931e64ec45d2f1b639ca0ac628251c6989b16630c7d92312b4dc5894f14e5849d92f22e8289691d2e25f4919791e64bc26d551113149d88fa62196828a3a6a20eb09411b639d4b12f1974d430cc508fb2e4dc9192d3ec315011674743ecd30bb5044bc30cc955447d0910153c30c4dd2328e4aca9a0e23e2be6d87b2225b4918d32762e5850c30f624c5396d1a62ac9d94f23a554b08c9162465051412624d4b097f11e4ac599e625a29451c979262c42aa44a6a14a8c89ba0a1f6cd828ae62c6c286152b5045550939d51)
(k 9 33 0x34412a8091238429cc911d2e456995222264a38a0a0a28e24d190a8a0ad888f84dca717232d51424524b109331432c44c6da3e4ec47c8993b4dc53aa20cc3d92f15644c30c572a63248e95b49c36c8fae62029186b1060db4b54717526e32c3595b67c2744b497a8ea58504cb12b49d9b14929a47ca993b0d652c48d4741c26e6db0a30a51d0905892d127404c30ab4bc5386b3ec36c930554c366c30d011c22aa919851262e44192f3145cc4d9273cc384b3082a3226cb99090b141c899273623ecc294129673946262262bc8b12be362a096d18a28e8c90108b554544d122e7b93f08f90158ca58589962da538930a69626288f8f209515a619c20a6b6a6192328269453a321c247cb3096a02314f31b65544b4d894d34c6c46c4b11d234cb694114e4043112f2969a80e70c4528db52c0cb624644c42a9552321844926a1e4f727e14624e3dc154b11c2248d8a3a5542e419312282b09710493442e53112729c88865a321ee6c49b1a616226a4498a14e4989691d2628b8968969620645989314a555010c328e2944d8991e61ac498d313155430c69a3a1f634ca711f36c41ce71e430c30ce111f36c7387393632c224539a61ee47cb10c32028c8448f331431498b1a1a226d550e11861c2628b11ce0e126cf70e147c418db11f3cc3dc809662568cb3e30aea1ce24e8fa125a8a9))
(br 83
(k 9 26 0x26e1a680841a8e09e5d95104c89e6d92b27641436c8f11710536d2713b61c56d5753c598939f62a213cc30c32a27393509d92b2cecd93115624c4c5172861a624c8ea022624accb1014dc232a388ca02444989b620a4d49b943176444989ce2aa55d0966d5748c9d9353ec7493b156938a385e1224e8c908b16236dc30d39cee3862a6e256498959a644447907127404568cb54432c6189356d3f0174cb45c918b52a255ca38992224d44192125a464a18db42c216262478cb23a5cc969052d645d4f0b1a9e464cf99b20a69c9b96b216d78b516622e2f8e72464d4f712728c34451cfb26e3dcb097329e1ee51c4ca56404405170a52a24d46d8bb22248ca38fb32c10c739472a41967b9660ab26e7b8a912648c80a161012ad2714727654cb08a92aa4ac629012162cc5d8db28c3a4d34bc2aa9b88594711c4288c94a24c5988308ca6e0ea214a794712d49c2ad1911c594cb11e6d823a5e5cc5548d0bb3ec2acc18b931425a9394f04730d6b0939b67b88c88c9b63ecba9430ae59436d5525a24c858c354c5b423256a6e4ac648239762ac42848a4e4240d4c54142ae1b551212232488d125a4c828c4c9b649c849751623dc7d9311661cc3248b2a51f)
(br 97
(k 7 23 0x2ae13c49c66d231494ec4dc55d9f51caa896a42478958a212123d172124749a8a69351272a22941c9551274d52d21231421ce113554d1f19b23e9f97f0838fb4b49f84da2e22e27896a5644c60ca387622ecb89693a25a4383469691ead9ce25a2ec6289b84ed2d28a4848f2562746284ecbb26e4ad9b0a24249a8811b6294c598124256d2d2da424628e12d654d1f0bb39c3151723a5fd076c44642f88f24c5990b)
(br 121
(k 7 23 0xee23c23cab84590e24ea2a9a57cab91d53c53c2f14507c12268a5e11e2484048f26a11ea795f2fe2e4b514f45cb308f1b422c730558b323aa795b2a25141992f05ac8f49c278775cc4bd230ab2c64eca29472ae3448b9af0ae13c3b8d657cbb12f04f2ac918a2abe20c2d5372561b4a387326c2b422ca518a15a5a92b11a2e44e85993614b53c9322e26e4d55f0da36c4c8be09b9ee65c3589316a55c418bb2ace71372b620d3f0b1484518d3)
(br 125
(k 7 29 0x2149f849a8e2f8732ae13c336a3a7e3245c8b115a50cc789785249590e57c9698513f41cbb0e93155113273851ce728cbf89fa9e2a24793715232c176558a32564b4c1a3e1ec698a3a2e14627e47ca18e114a5d87b13a54c498c556c808b3)
(br 81
(k 5 17 0x478b112d4048f9351322d48e97f41c3595b08faba6589325e504858b3)
(br 144
(k 6 25 0x17645c2c462a6a2ac648b113658c8095b2fe53c9592d2ecb595319f17669847b6e28e56d170bb39d070cb61ca085da5e24c858b3)
(k 9 29 0x32c1a248d1923a5fc959352ec22c4b4db11e4590553c5557f29658c978850db344cf8898b31924dc9592d28e50c8593126a4ec91976458599a212b166a08479a250ca5926a284e86d92224ca592326e324548a61568b85048722e24c239361224c8362558c245c4c9351751162ac1d94326a314298559b62c453c8592f0be4c8a5a2ea285d8db344cb3dc19623cf71661ee5d91725e57587044cb594329e474bb08b14cb18d1136264279ee57409114d0c24e8db0b32945588b8f25d9372264ac2c50708f3a42449b1a213c4c9eea2a4e14536c4e95b18a26c8ba7e0bb09923caa9ee57423c3dcab22c688770bb24c4bcb328e15c85a3e0e122e23c2ecb1087294504db0b922e404648b3162274ab3dc1664ac4d8d122e13cf749c4049590b1922e4628e62a432c479324fc4921212223c214871d232c2f8458559ee32d070a645ca181c24597645c808cb08a2c4649412b4848559072645489892f0f62e44c4b11564449f92726c5044d899152324931b432c21c11e9d93523e4bcb9897a465d823d3123e4bc918439966d8a93dc48c9908725e39843a7e05da3e23c959ee282cd89d08b10e5888f98a1969784795226e8593f0be2cc689562622ac9d90b28e4fc919052228b90924eab815610cf708b94a51c8f11756c3dcc524610e6d83ba16444cb24e24c1dd1f08708f0c7a2641c3493525610e8f89a892558570be2242b41268f8ee6d82496605e4d84d8932c420c2147729448c9788f08e4d48582f1b647c4a8ad1e423e969233625f4ab824647a32a29652aa4d4988418c611c859221568e9ee5d8474874fc848658e65a84bcc53065e4989192ae2444186b15f10e45c4d9764dc6d82a24388b1523444ca564fc9b8c52ae2f8a8a8644c25a7b91e10ead9ce16a2a648c8f2564749a917212314d3))))))))))),
(br 144
(br 78
(br 123
(br 118
(k 8 26 0x27c478b308ba4e22e989612465f85d8a25342952b0e914246cab16214e6d8ca8528d55144498e13629c4987e4ac4d8532fc4c4b325e16645cd326a4ccc18958a25345f05fa623a8a284b9aa54c479312362253b09f09f2fd3702b86a93e4d4a99610da4dc4185311e5f8e611e31d4712714a29c738db1561fc4488f1424dc5890e262568928d529a2543a8a116631c4f9471474dcaf16313e18e56a3e17e49c9b92b324678649251d20690e24d42f0a65d9430ca2565983294a1764d8b18409763249597e146588678b32e63245d95a1a63a4929374c513)
(br 69
(k 9 28 0x852365289714e3d8f30a6354498951461c4568598bb26c26cbf09b14a7385d91e1665084785687b1ce3cc732c40f6214799370422c4518d5294c90ab0c52ed1f0bf38c0ee6487111e284be89315a2ecdb02a9311b64086911e51ca68d30f6284604c911f2ec5384f94a2cc748f335c17c2864d4bf24e3142b87b14a2ec3554f35c6986b8d246c2fc568e617e2ec8f1e639c6d88d94e1ae508ab0a52c53b0c912a47c2a88d13628c3f8699561766b8a11624384c4bb1465f479873192284599172362ac5899e0bb0a33151b14e34c0d25d8d324639c4192b3a44ac7f0bb23c315470bb2565888d8ea1764f84acc51061d4748d31c629d0715a1ae3145192b1c6644238d30ea1443f88311e2b4d50bb2be36cf338430a3243cd3d21447ca50fe2fc4f88f0ea604b68798db042a7aa087994e3323a93115953c2152d1ad1c41c4bf0f346c3ccc95d41944396b0493243888d10a748214529ae5188d8e9146564c504f875126ca96d5845d462cf32364ec9b9610c79e6a297d09f29c3254f2628283a93d10a568478798b333cac85d96227c9192d1262fc33c08e3aaea47c4796126e48c5fa0e1c25ac8d86316221ca309f31436c0e135d4312e48c9d8a71e64c57528a4dc5991b1a65282155f29e36c4f8cf17e6485fc5f0fe2fc4b49311e27ce91a117e5f4ad5743a4798ad45c50c14a5d88f20e14a93ab24dc8994f31a2be2864f9ae1e61d850d414b458449c8f2b29d827ca310e2f82946da8638cb095723653c8993b146b58679072fc3a428ca51e6958314a545c27cad494b9)
(br 83
(k 8 27 0x15a176798d712a1764388511e3a45cd2505d8d24f8830871e6a285d95611e35cd30d731436c6b936192398b30af1d25f8578c939c20e5d83d8e72fc8126e27cbe83cada514e90e93240f62687923e2bc21049041cbb124e920a348448ca17e20c5906d8c91ed890db5c43a850cbb22e309010859764292b0e935c2ec4f8d30c64cc6d8af0e61841766d8f635c599e60d24794a105324a305fc9f2ec318d32c60db34cf317e24a6b85d9ce10a234e925618a20a299921b60ea6494606226c9e95a5c82156304fafe4785d9e64ac27cd70638d350c5d98f2fa2bcc292d17248ce90979b62044f9052b4e1)
(br 48
(k 9 26 0x23656ccf4d4858ab1ce4bcb889a976176b584ecd751420467a5619e4b45790e1622fc9b1721ce1462f91f29e2ac2152f15e10a798d32560f34d4a28c541c31c8f03b9026a94a2c22865d8ab1c64dc57c82a3e0a52ed2f13758ca689b0a78f6579b610621c9741cb935c7194d25e5c4958f312d33c3d8a68a21065988d1021b623c6b8f328a08e2863190b136234b890a102a689694d0767084091914425c448e25d85986da0e19e799a623e31c578cf0db3cc959560bb13627a5790a1c4b38950c79725185da5e172958ab29a176408708f62365981c4cf3cc1c4d324c294919272be33c2489526a0a528c810a542c33c8d0711345d59d1ce0b2204ab0d220e3cc8f2fc2fc8d86933a2ac2146b97244c5d4f329e1ec9794d28a47cc909317e2cca78ab2fa4bc5155f23e2bc2157535a23431d3d29a10e928951a67486b8e908318e7086d1b60a52fc810e10a417e7485a176a28419564bc1b48f17933c4a9c10e26aa8215e0af46ce10af3a4514b31562c4404a51a633c2bc50d6b14a9784188d9765c81c5451aa384f30bf1c66486a881192898294850a5354748b111e14a798cf49517041d2b27642c528b90ee518970cf24a4287b13647c494db25e1b6808519ce1c27489385f25647c8292f1c226cf30ca95e36c388a535456c6d90b1d25347387b11a26c6a8b318a4048f0c51927184ec55a6a3a4628e11074f4ae90b28625e324b90d54145992531d33)
(k 9 34 0x5d8af25e2b48c8629c2404528348a50c74044a8d3142748529273cc2bcae91332438c478529d227a568d32e442c514749761423a4e72d614a9586d9e60bb11e5046b96336c2ece715e4ac328e92e42bc1e4bb4d41e44b88d2fc5683c8a51d2514569aa0bf23c508d51a42865c8ad0f63145795b25644c5f93533c284579560c547c6b8f30d50ee1d44c4a30a515c3ccd709a44cbf0bb1e69781b4bb17c2fc690529e635c730d733c35c799070fe33c5190e1364282f94217e569021ae1a4798ad1452508f1311ae36d251c22bc33ca30ad2e41ccc90ad5b4958d32c42ec2bcc502595e678d317e13e11a2ec6358536c69d2550c8295328a2cc719192564dc228799c2ac833c6d8e320e4dc7491a2b41095320abe87987624a2ba4fa5a15927cbf0f30214954104b04babe504cf07631c2ec839b62b2be84f8ad4b4708d25c8388494cf1d4d70af13e1c23a9aa15e1411765793e235350bb11a4d86d89998e2b49d8e314535c494cf0e618e4d8d30cf2cc7b03f8c517e6a8d31812cc27d410c51761ec9599e234b585d9b6564968639c24085787997218c7487921c3cc2864dc9592715a4d44da4a258b593e47ca791b1461eca992f15e0bb494468d31366d8929023844384944b0ea414a687b14d35c409350b91cc515310a22fc9d92d33229e578be9c254c8d99e254b10239b61aaa191916241c798cf25625c71863a6ea389d95b2be2568586b23e5cc3d88598e10157cdb26e1e6828e33242e43ccd7166918708bf1c60725c8bb0a08bb204d706a8f631c5f91b1765786795f2362046986917e2e4630551024389b2a68983547992e26c638a31621d725cd724c53)))))
(br 105
(br 106
(k 8 30 0x4190f0e23cca38e312a1dc838899272ec3f89b08e33c638c50a530c4f8a105a10e57830caf17e2eca7941166295590229790c25f87b18a142619590522ac578aa1e647823c8749421c8983d98623c6d86198e50c8289b18a5044f84f97e1c45d8a617e2942fc8ba8625c2fc470bf13e628770a51fc2eccf0ed504294c71132cc47925156a28a794524a03489523cc308f0d27691b25eb388389e91ec589db0212a23c5f99e10e8b84798e16410e76a861864f820c5929430c2c88331415e4788306a3142c8711841862bc6914c14c9599529e45c9e9250f6508309663c8438a10e630c528771662545585099e23c8b0a285f9da505273024dc3f91718e2cc498404692bc5585f8e6544a389d9454f48588998a09713e21c4788328e2ac069da45c8388b09f3145794a7488b88b8e92ec528f321e4dc8385798e27cc889b0bb19e458479862ace1)
(br 116
(k 8 29 0x5fa4e4392d202614398ed13620e7081504a1c4988550ed24c1c25d8f624eba876a2645c4688596624a6b85d95e195114a687b2fa5047d8930e244c4b87f13e2cc81021e9b9da5f8b309f45c4987b27a35c1ae3d9161da4784783d8870b20fc4787135cb908b9164b88b9f60f322cad91741c1da9293d2bc12e21cbf1666d4ba8af1ae41c9e8249721155102b86b1242d8890e61fc53c630792bc468798d228a858250bf0ec23d851c22e4599172ba538a2a8e5284084584f9da5d92a20e4ac7693730e3cc8587f24a4bcab0a29da6385287b15645c4f836c3f13e479010811c42e4530db3ecc5)
(k 9 32 0xb1184528839f651433c8b1da1422548b931172514c989b19e46cc308331c82829861a8e2bc44c6b0761767193118a26c7d8b330e41c358fb2bca185ca360fc6289b102254a293114a2cc2385720c2465c8fb1662468889b07e3b841ccf1da2ac358fb16626c5297f0ee20e5798522e20ecda4e1869b8a398e3d822c7b17214cd712710733ca992327650c8d94f1da11333cc387f29624c9d89b1f650ca78b30cf20c8d8ed2e23d84198e2569b8294d745c2ed2f07b38c4450b17c4acb8892a0e30c9b8d722e2549894520a5f85287109a9131ec3482494a5641c46da8a5ac1ed5b0a53144d51141c186438af286a38458af53c8589da5e45c828ed43c30c3d92f0ee21c5787927c33c6253d26250c7192f2e22ac5990b13e2ece114e08d12f222678a712651cbb14a07924a9393e25e2957126e07b27cc70a79724187d8979da4f50f12704530c5283aaea0f6629251c68389292328e414859ae29a13e27a839711664b5751f67088388714a48c969312ce2629798718631c9ba364787d86b84993512a26c36c8f17e6185098a0d253a0e4c445ced10750c4fa021722c430c9b9172fc2850f25e1863f9230a527c50ca28a18c3294328950c32fc254bb29a14e8289ba4a1ae8591e2ac29cad90713111e929352bc30d0109710723c2e4cf2fe1fc5789ea2e56c49d25262106589370611864d857a0227c24c589ae42c30cab1ec28e839452764c492861cdb50c3f95b0db43c918a19c227c4088590f2fc36c5fa6e0af36c8293626e41cb10b135c29c15ea392b41c9b92d1372fc4dd0f0bf44438893a4a414c30cf1252fd1b14cf3)))
(br 93
(br 112
(k 8 21 0x4ba362b4126679f639c7187d94625e44cdb06ba8653829a6795a39c53a664f425e4294a0ad53433c4392313e39c9392f3ec878a194e9a87d84f94662847d1b0b935c718fb14e39c4f8a518a459ce544a395b21647c3d86854338a51c919ae6b447cdb05a1b6be8574d724c35d4112f1ae2bd330af28a968628a29b6a69d209f13625eca97d29c518650ea294af842a3615b1c653c6125e47cb692d27aa094d1bd4cc4650526a638478fb2e65643a89b25a4f489856a6a35c3589f14e6188f98528a50c7489b21e39c8b8b33cc05245cc086d2b24d4968439415146189f46427aa089f15e0948792f0b30ee9aaf211930c811130c72ae26c7992712e8ca6609b21c8b03691e1e4998b315a64434a0a15e7186b8569861e49993d13e38d2b05051f11e4984908a49c31d6b0c64bc5590f14a1164089f3a4d5)
(br 92
(k 9 35 0x3246291f17e2c44f88f042b2a2345887e33c8b87106a1d2329ad1951d28d82d08513642c388c529418d81047a2633cc09775f43152f13d3cc276214649513a41d8871464bc678f322e2fd270d718a2fc679794c4356c2ab227a1c56d13d11a88849861485234a09b50c62c41689f67418a53c6787113e3cc889ad5756115a0295071e636d8b25642c9d94714648c2151b33238cb0b0a4bcb689ea2227c7519515e1421c48c99930263a5a18a618568650458f622836cad1861168d8ea2368583911a0e2798838b60c750c83a660e27d84488708930c799462c220e3cd2308711ca78891843ec584614bc52846d5f3141e63256125a56428cbf29c092319331f644c61810c531163890b13b3cc1c4a518a28c2fd27445350538ca1d217e23d2329e308890630be23c618930d742c4d82f88399e23c96af6282a788921441ce28e929441c318cf17e8c8358bf1d238845ca53142fc8d01e8c90727488f19e3cc110db1953a48d9420e22363149888316638c9685f0d63cc7b14e4bca08fb4d4294b151429c29d4723638c38d2f256504618fb12f4cc3cc8da3e2c5051630a72ba448e32b66bcc6844ac24ac57d3b1632bc50d2f1432b62bc71ae625e2c6bc8cf30a444c691f5045044493b2b65848891714ac08b19415f49885f44710b23d4501246488e438a52222c44697e19e2c6a197912756c7389395d47c14ea18e71f69982995e4f826a34abe6349d8e715e614cc90b28a1b6be8be90a45c2251908926aa08b113528488a7a20e2bc1464387112ede88f25e22449c9f12f11ea286b96625e3248b90b20e318648e71b649c5990713e798aca7614a32427ce31f635c83ac633e45cc35ec33c4b91126a4bc838c5232574638d714147c7188595a4c4b98e71994cc9e8acac2181714e953c28611cc7216224bd9194b525)
(br 82
(k 9 27 0x26c5f0ee21c538b31063146d8d71a747c23e414c70b327ca393b0c41028f95603147c6daa613e6252307920e578618c51b647c4b93146c30c18c9194e79828aaf8e250c5387532a186798fb22e3b4a9a1e10e49c35a2224a21443c9b08d47c6289f22264880836d0729c6491715e4ec7693123e4ac47c451f62cc62a5e1123b4bf0bf1e647c998c9062114458d7186588838db22643c2be639da30c0c4d72f621c5885f92d1864bc8908d0ee1151f14325e43cfb0c318a4f9461435149984291f08536d2514546c36c8b11b3b4214fb10735c54421692aba4b45796d4bc35d350b34441e4c51620c25fa9e08110e0db0c4578c65385f84217e43d3d13b4442fc1246b88a4d85387b3143246d8c522c18c328890f6a089305146329c62a022a6998629f61f65187104bc7139ca386321e3ec579da7484380f26292b25a07434a9e50424c3910a28c808ee3cc214b326623435c9b1410c42cc8b10f17e2bc9991720c404ed0971c41c49f0db30cd5)
(br 152
(k 7 18 0x618ad1d251c978c513625e11a8f9e638c47c8794725e6d83b4af0af494bf0c317d43d1312517e325170c303195e5692533c2b4978e918a324c713553c04a638f317b30c6288317e36d450cf0cf49450c55d2536c25cb112523c2b54f1d2514919ae15e3149f)
(br 52
(k 9 31 0x1570421848896129a164b386b11a2247d88f20226c41cf325e43a4e25d4f21c45cc70f636c679231560c64f9570a0a0e23c3d85311c19267a269386a88f0ca1648d0794149687da6a08f49c43912af829cdb1e6224739052e643c969352323ec26d5f50c39c9791b29e38c4691726a29c44d434ec0a84382391f29e27c50cdb1ce33c7da4e0f24688906790e8d92d1b40d53a4c68ab13e33c5986492a23c23c791b655c4697b49c26d1b0a628e7988da764d4968ae1aa38d33042a4e3248391b26a46447cf30f62b44d8ac867a566a82fc9ea4e7489a8cf1922546a905604354929954b41d44aada5780e8850e71f648c9b06217e4685309b28e7989295a24e9d8891234142b53523e27c3d90211e2b43d8952842fc6d8d51c468c4d92b2fe50c36d4f42c41c359250448d631847c9511c0e2839420be18c2395a23e82831d351ce23e838cf46c4652b1273ec28511063097192239aa0d520256c198af25a47cc88a70b227c7d8ad2366549290510e36c470e22248f15f19e27c68c8f0c645d0b057c8741c8786b08f49443c9514e0be739366183a46a9361ec3a52530232a22e30c9288e33c508891368586a83923c215190d508e8286aa6a04730c6d8e911229c7d95a186b68d486a9866f43a9251c4d7)
(k 9 24 0x23d0712c30d250c550c11d1317e2ac44c20e478cf49c5383f0632fc0f2239ae43840a5e1868d86191b3241aa9790f1ce194368b126c50cf30391aa2043d8b127c214214298738c326c33cd70da1ec810c33cc30c9f11e11c808be07b30c4291b1c64bca789b28444c838619e62fc9784790e29a6b9121923ec83947276226638d721618e6a8f311e29e6d88913e24e35c7689b20e05447156284629d210a23c678d51120da6484290224e798479621924f92314214c8d11b25a604a192f2221ecad18635c30c810ab55ca190b16d0e49781aa223244685788a9a89b07111e9284d84495e2cc3c8db17e79824e61861a6a4b56d0c231cae98111a4cc2592528c3ec205251ae48c4a8769592c4448c921c5b46191b286444c088d24a3244d98a1161924da0a07926a504969da2bcd504389f23c8d85311219e588c9142314388ab90112326a49ca088924a838ad9e62fa9598608f49c26c9191a4b42993553c2fa918db2163144093517e50c29a83a9e224829ae1171e42163c89b19e618712f22cc404d72822ac469aaa2810ea288149c6b8d5156314c089f26628a768af3a42d))))))
(br 99
(br 112
(k 7 17 0x15e41c2826b8578d725e518c22cc558a3a865cc9191920eba9051ae5386a50725e8b8828559aa2288392f62414e28c851aa8784f8d7102574899432321149888f15643d4d10b20e26c988ab1122e45998615d41c9e8e31664148583310e2ac354c358c226a38539ae4cc4092f21e21c29c9f1562e25b51f133534e90ae8c24d4518cf2164b4618e91565351b)
(br 167
(k 9 32 0xf64189e9b64cc6b835c75354328928f23a44089992f0d545c9b0af1a4404e706797249838cdb24a4d9430fe4d45c83c9aa2842e43d8930633a4c90ad35c898e30db2053310e20c2d8c50258db4cc9f1595045f85c52310ead8ad93318b2bccf0db5ac47d1b14c4044d9132665586b84097e528b30db10708547c8d99223ea39110e2404324a29253a42bcd50a531411c718970ea28443893106494790712025f8b306d90a3a4439172862fcd70831264450f07920214a8b8d50d5284718cf1664948f1842866d93514320a9798322e0be718a391a43c8886da0e1b635c331453a49d85791e0f649c9f0af1b64183d9661d25585c8e92fc25ccf29c13544c5789b2b430aa690a0e326649cad50c36c578a1a2626c8ba222265581a4af41c214c5021c8095a28462a6a20e5788111a2ac4d91b6042e4559d22ea2bd31101172a28569661011846d90f29422e64935414314d73ec282938e9179354b896130208f57c568711c63ec59a9a11f5d56d1255145b49687146c46c7da8624e988298fb11250d351354eced)
(br 145
(k 7 22 0x1451da25a8d8a318a17e9d89ea8228e5696d26621eac8419014c451ca71ce1122624d8bf2824cd2f15b2821929b89f2da464a290f28e20c538ad1474c52713b202438af9f62165c84d8fb2ae5aca59412664ec9789f26e314768939724b4e908b8c314a9e8c52162b43546189f172999311f629cd70fb4444d44d9271b627c9786ba32202318c528a202af8a2a1e2ad07)
(br 79
(k 8 29 0x1d43288f23238c095130a223420c7112724a4481a9025142b50510a1e4749010b90c638c2a90e1ae564a29011c6838084b93141c653a2e10e1c44797e07b29ca50db14a76814c74a9a24e9282987e4dcb095b0ed51c888a3ab21c69790722e4ec1ac292bc35ca29aa26256436c7d95e0814cc8f9ae4645ad1311a3145f87694a4eca30b918a3543c8811d2414a293b22e2949307695e5586491926a43c808ab88f4dc3254b27651c8589a9ae4c4a28ab20a1d403190a41cc0aea5b4479050aaa687501a584a0898a4a56821cad2e4202568fe28a53893a22354c3)
(k 9 31 0x10a35c57c5c8d22cc1a49322e27a9d8568b33542cd130a32fc4045691e35a97843cb92667384781c9866782146918c4ec6a8a099256423cdb24a30c1d56d12f29c6295e1920f26b87f2260c6618e70a223c5188315e118308930a21ec328750d22cc538bf15a5583a4a70692cc5f8ab0ea28c2a8e318a20c8112718624ea093b286514ed05690f30c498bf0ad0691666a8932044cc3549b3a44c52f08539c1e4cf0ed0c3204711011ae504af1012c65585790615a15a57ada1271ecb186d94e0442c8a11ce20e6197218608f30cd718a42c2b4a720a4b4b592f1353b435d711ce1868f8214a50af1869a8284c335462893a0a878558b91ce234498a51da1646186bae29981e4db1aa30c528a71568086a9d21f629c9a8ed0e22046b90610235461a820a50a32fcbf86313641c978cf2044c4790b21b6418e711a92862c88870d70ab15f156618530722045f8559b63ec214a70ca06325a4dcc343c7188d1060b267a0e2028d88d9373b4156a2a5e0ceaea4648513b614215450af4bc2154326a5b45f8a73241013ec5f92d0a310e6192f19e2a8578853b43b4210c92ac2145122e29c128812b444c4b4af3a41ec4d4318aa26cc325a45c858508c250c9793b0af33c30cb91c6648490c314c2e42517e14a538a693d51421465028cc33245f88713615e738210f229c3298114a7688b8ca992604539d21c44787695a9284d8529ae33cac93317214cc522453489844cad04a29d3527a0d74d54310223428ca52b224e97852901514514e90e931547)))))
(br 162
(k 0 0 0x0)
(br 87
(br 97
(k 8 23 0x7522222449a6a4944283a9422a85091e2cc114478f214224e448390ea5648c92a0f315450a0a2da28449c79014114368224a30b450879314284285590554acd514e0891545989714e284ac8f612e1562a8e20d62fc4785908f36c48cb30590e44d5072220fe4d47988f0721b63d8429250924144792b464888b31541543c92a0f217e0d8f32361ccbc8470b23182b52b0790e4d50479aa2241cc7b2844d410c9510a1fc888930ea3543d8e2348ba9270f311e1ec5520a588224591661d43f84513e18c1e42491110a35479897324588504bf23c224ab29415a93828c7f4d4589190bf23e4acf315626a8d892a6e25662a6223e51c4d4a38a73cc8d84789627c9584f98a29a4484a90a13e8288392d21e49c4b451d4d1449b93514e3cc6a95a09323cb111b36ce1)
(k 9 34 0x5352539c0aa89a3e4c44992d2c626c8c93b24e236588739e656c2e41e69696127636c9ea663a4228b093d49428836d33534d7011a6a585010929ae8286bada0471ce266a685196224c306928892461ecd70ee15a8086da0a26cc90b14b45595b27a7d820247c9890a648494c916222a2e09b08c9ce9a9052da24a8f9922624695b10a4f4a71050f61e4519310ee1ce4998a24a53ced1464c44da664ac9d88318a43cad9472022ac498b12da4b4b094d0e73cc479171da1c488ab212b2ace30d71b62c4e106b89980a62aa6a6d95a4447495b324839471ce26e628ab0fb222718ed1e645c9f0db12535c7990122e4b4538b11c21c44f8e911e4f4318ed29439c4f92a127494ac81a4d72b227c5696b0c623c4a9054cc184a50f345c9e86b93d1e4388e31da384d510113e3b4298d71263ccb30d70d719224a79a821e63f88fab61ae829310db29c3cd010309e618c4388d20a29c24d011568b85c8e924a4148d87139c36c878d51662ac518831927683cc392c4294c50ad1aa404e30d71aa1c4b09591664c4978c515a3a45acada4a9597e0f62e4889351464c46282c2419072822cc6b97d0f23d82320a11c0cc2395110e6d8564a314f18a1d9051664bd2b0c524a98847c9746c878a6159494119413540a28ca5a0961ec6d9c22564983d89703b4ac6d87208949c468b31a953c8897b1196041aa2aa6a0aa4982a98a0b91122aaa20d76052d12f29a36c9a90f1ae708711274c4610889064bc8d841a0e2cc49a2e0389111854111322e3d8a32622b49eada27628c20e9a90524a3d83d95a2544285ca223848d8469b65384d5070e10a65688da264f4b395f24a1dc539312762be6b883a1e20ebe8569b615a13470a5e2a27386b88286ba6a494838a72b43b07f18a888629350a2388b69111c28b81d4210f2254928854b4fb11b19b2b48b88d24e6144b5252b21428885695f214234938d21421a4d53b4cf))
(br 147
(br 204
(k 8 26 0xc516108f354839866145886796615a3a4979592d65f86a9da14ab68458a991f28251cc325e3ec505431c61867386b966186504bf15b1b650c7da7a1f63a4979daba89885f93635ca712f12f66c828a0ab250c6296d1d25c84f94d44454cbc9af2fe3ec8c97d25e59c719612b64f4989914941fc478aca3e5fca192f15f2b229cc299e25626cd50e11863547693e18a80a662862d630ce123e186ac90b17238c5353d1433ec4d501059a8220e62b0a2d65645ca4a13d30c738e32fc4d42b69a8a54f4a1ada0bf4d4a39233b44d44794e29a3cc7492525e98b0e4795920247cbc9431f63b49b8e32c25041e4bf0e139c558619620aa64861ad61c22c5130ed0ed27ca513529ab68294c318a9e85f86199e50c989331c23ec9292f2fe3185f94e1aa2fcb30bf14336c718b32e57b)
(k 9 30 0xd71622626487990730c35cd50354c30c4bf18956439c4a98518a4d830c539c22fc598a69ae26d9d09b19530d6d0d521c4bca196d31a5744d4c52e4584978c520a216266cd8ed1c6314c2b3a0c51c50116156433c1fd250ee2cc538b92841e4318e31562f8b6883942438999430ea544a38c52be4f44a92319d1c49b1252da568564553542c461861384674b69d220a262172649611c62cc6793d0c32fc584d70d750cc6a4a2c2b686bb0a0e26292f0552b24c4829431562c4648f31da1086b8be141494a193d1da4d8be9d2282568e106b8aa384d50c5bd061a4a1e497845042384408711f61840c55115d624b685f9d2214be8b116613d494828c9262504b69352fa3ec309d52e4a50bf2b25b435492aba29c9194d44418635cbf1b615c3d87713e234be8b124a314828d50a199213b1aa6189b654414b10c3314928ed1b60db26d5925e3ec5506797e2f85f8e71f61ce9788f13e5f4a502a99e598a70a710135c8f8bf4c45846a8a12b217c33d7d2ac28433c5510a29430cab1b63545390e11321ce30354c335c3548c85686222ccf1ce29c7d8ab25e5fc29ce338457c8f84fb361865f8b30bf25e738a19f61aec28739c65caea5ac7123ca98478f25f4858b697e1ecc309b36c2fd2525e504404ed0be1b65886188f33c2564449b9864943b94711217c4da2609f2c4e709f19e558e30b111130c870d718698841cc326e56d230e72fa584478c33ec19e4388f90530c5f8d52b431444c838fb30c749c20c33844d8e317e11e6b94e0a535c898c51f65983cd5928647c30cbf166286494e71613ec47ce32e587))
(br 135
(k 7 19 0x294629ae534319592d62c435c629f62cc7385699e2fc2fced20e9b89b24626e48d3d25642c9696b28e25a7089a90b3cc4dca392b25a54c5396b29a44c7d96d4ec3543553d26aa589a9721c241c4a88f10a4ac538b92b426c1cd3718a8889b92b4142e49b8d74c4c3)
(br 171
(k 9 28 0x5c827d8b30c3f91b0f30bf565371663ec7192f0e339c62c39cbf23c4dc4c4bf11e2cc7d8e317c15cd5027cad97e6189326642c8d8e34ec5646aa8e08f47c5399e172138398ee33651c8082a9e64aca68e341c11e6190e20e47c39d012562b447d4730a1cc2fce310e23e6a8771663ed130a38cf30c51ce71c62cc9b8e925e3cc6a9c2b38c51415dcb092b2466245753519e3cc39c354a526e5053b15a3a44d4711434c449519131674354a093524a62d8515f28ebe830cc55c45050509e8e711944c550e226a9888398a2a64eca509eaa644d4113362c4d45282a9022cc168cf11e1e4d55d462c41cc332e5e49897b2964ec959371d25c46454d2b648cbeada11e30c6294e13d3549989a9332e4598ba98a53429c7b13d14a33cc588536c958a0a0a56ce10ad2622da838bf2822e430d352c24dc4ed050e129c748bc94150c4d59d0793555104dcc34f45c840a66404fb1771774d4a68a393724620a958628be464808796047388f14744c6048f99e49414a23c3c8db1c26a8830be14c24d5328e57cb68b92fe4953b06d15b495310cf29c23cfb61cd7)
(k 9 32 0x24a29a6b93d47c6293d29a57d071561ec9192b2862cc23e6b9b62daa08932161866796b1c639cb3867a8e2023246b9472da2e51302d2ee564798e310e42ca38e724633c8b06199e768a19f619e17e9b8ab0ed38c5c8fb4ec1ce5c8fb4bc314798d514341c9b8e916659c979c217230c8f94e28e11a5390b156286678e124627c2952f2ce3b47da622621e646ca694326e8f90b27a2cc718ed10e3ec15683a262267384fa8e1011c41c4bf1f6654c08479363145dd2514e11c51c8fa626b8618a717f35d3b0a51ce9785f83c9ae4bcd511f1ce3b44386520a3549292f28e5645399e14e314a384789f11b51cc31e63a49786b9aa25e5986aa6e7080e2260c347c138c515a57ca08b928e2c49e91326611c59a6e38c838ed1b621c1e6619ce14730ccf1f61921266188997e19e26e61ada2cc27c6198a1071556112520e7d861841a3e4947da620aa6a84585320a0fc619726b8404a1a622fc319591da234b58e729c2e52f0cf15a0e72e5070d73a4538f325e1ae6a8b33847f))))))))))
(br 48
(br 105
(br 106
(k 8 28 0x2bc899422ba59859815e9aaea1da0f58d1264b4a112d38c858f7113575810b32fc36820210581126579d20af0f24a9760751a4ab0c322e5c85c87688d2bc5598a18a1d471058c899952166192505d2cc44c478af53c44ccb1ad22e38879956509411da2a8768950b948c7b85d27253d270b31861dc6590b12e12a558791ee31c5d8bd3842e46290f0cb0d24ec6188d22e43c578952265d90b0af2cc6384792622621e509da1410fe5d85caaa2547b8ed1663142488f2fca50c50f62cd4f2f648c6585d12a14cc08691c21b4bb1c61d4a38f321e33c618c70ee20c4688f1da24c81)
(br 98
(k 8 23 0x1da2222461a2e20c458732862aa6b8459724142955d0db4bc76888a4a4c435c46d111da5790b1ae8b888a8622c28e8d99e49c26ce30af2ac46ca78d726e49c9ca4a14a2044487307a35cc71ee1f613d2bc5c9131c68b88b1ee10231c4b9ae22e6185599e838f605e8c32847b40435c558b114420e4b8d72fc53829cdb14a5546b86b98614e8785297e42c66cab0db20c204cf0a14048f11d1420f44488b0ee29c8989c91d1642f83d97623c41876a0226e8782f4918f62c4d70d742ccb08092b0aa558b90ab2cc5389892a444e9)
(k 9 31 0xcf15648c2e8f716261436873474b688b1761143c94102fc579131d45e8d75d4618730f288841112282928618db0b11725d861aa221e768ab18e25a494f70ab1862bc6390f2248594a4c40cf45d7528e26c1d4c317623652846ccf15697889a4e14a9b84d8a112e5e85d825ccf46d2505794238d550af43c294859ae0a5444810a52241125298e3dc136508a389318e5c8a517617651c4995514a5790f09b30c3ec498bb0ca494a199e14a44811a67942176528b213614a508c71ac22e5c96124a5547b8c735c1c650935405071ec5390e2fc4b87b1361ac41cdb1862168d8af166534768ab1c633c4483a8ed15633c5f8529869c81d4a51742847690614e31c418db1362fc598af0da3b50f0bf10743c8d09288d1263a9760d61125f8ca0ea3c83aa024782861c6509671ae23c7d8e223a54cbe92322e4dc558592c26756d08f554539410d72242098114d1a4408a6b2a8383ec714bc30ced26a3849509291926258c3897211e9c8d711a2548e8e316243c368bd29a4ad050468f73b41da8b8a3a0e2fcad93d0f62569b89b9ee1120e67b98e18e7085da161ee6b88b13915e47829cc743ca50979c622c2595f0fe2949288b90746c538d72d622e5f87b24642c254ab21e5888b8f72162ac2545125a29e8083fafe23a9790f17e5e9962be19e4c43b95b4949b8cb21e19e8391d1c230c4a897a5a46c30c4787f2b614a928cb5ac3dcab0f719e288929ae25a66caf0f71622549e88f2fc0cf5845083f1ae3849c84912aa18b10ba46c33c58986144658ab0d728e5782545319e5f94e1724b48d94b28e22d0b08f0f64985587317a1869b8cb2362fc32a022d641c5f91124624c538cb26e51c5d86590226e8d89287b2c25ca2e1722ec40a827985386b8e62348d8b918e32c5f8b30952ac2547108d49425479155224988e1102194e9)))
(br 93
(br 150
(k 9 22 0x39c5392523217c508bf0e90871c4b90e74c44c51f0a730c2e48f0b933c22e5fa1614a7085f85c99e6a85c8a11121e4d709305f94a438830bf0bf39c9b09535c7186b9aa1365987395630c21c4a94e0db2e44393b1862248f09d9ce4c48f8ab18623c6b89517c39c6b9c22162accf10719e5e85589b285b70f318635c2e4c905a32c254d50b92241e410e659aa2fc588d7119324a50d736c2949a8d515c464a714723650842936196354e313b0a553d2509307126c7987b14a3846a97a0fb2e45091e5783ecaf12f45c35c951961d2708891da1c245c768651f62e42e94a28a214448a532a554b595d1da2bcbd14328454ca3147172354959532623ec9d91130c514328b929d0f09b0e24d8afa3653c8f88127664c302afb125284287127a5c8a29555e45053529a2be5789a8cf4742945893d3841748b8a71d232433cbd23a1d422d350ca28a5582945d64c5c9950e9554605415b4324928b93265c5190a50a7156194478e336a3a45c8bd2aa428554b90ea26c9ab3a2542949a91d172674c49312aa3894d0b914a6a8988bd3b421c769192622e4b1544494494631c21c27488da32216c582e4d711c35d3529a2362e46a8e217229c509c617e2e49b57423292865a2e2628597305d22ea9838a8228aa395d14d1c240838aaa4d4474ed0a517241c518c61625dcae8931d262c7094d17a50c14a65a5e4d865907136474709c62e6204a28ed24a17235c6594a2f4d55ecf7)
(br 123
(br 162
(k 9 32 0x8b88728236c6b90714e2cc41ca5050ca557c8ba4a39c558950b92c421c4d94d20a284318a712a5ac5897f22e658529922f426cb314e5dcc495321617ca51c2286748470b620c6b83b0a223c45d192025cc494db20e2be23cab12624a739350c918e36c6b8ed2f24648394d1d22545e8515054f0a51727984087707211c318e91921c23c99d0d21747686d10a24c468831172545e9aa5c8cb12a504768b116615c958ab10e1968b85112624a738508931dc294c91791566a93b08d38c2e4e910b31c8e8528438772c28ba021b62e665a622aa39c838e312a2cc495730a529c9198a0cb25cb98f314e21c5e92b1c646ca39230a2286838e920224c9b0ab14242c9391e10e3548088f12636c26ca71ce254648a117c50c478bd16b45ce14bc294448831163b4408cb1234c4505272764d43cc930a517c14c952c21a4898c918a23c6b85289708e35c658350a66743688311623c349aa1e6538e92fc2e4588930f22248e8cb2263242f8bd16635c5088d1da21ccf)
(k 9 29 0x2245c8751252844a8b105f25e504799712da544a982117e24a1c94a1d2708528c50e2384504629722f4d505c8d54f4478c528e2368b85ca3e24e4ec62b524bc32d31057a2e4ac97893ad6ca8be931414678528af8cf2e49890525e2be9da4a2fa2fa23e52885aaa1aaa887532a27a8c8cf1365c855912286555052721125e8c2ae203a4a88d192a08448ca97aa685aca398b2ae38cd088111aaa88b0d52942e58518a45cbe92324e4ec22e57d554e431531232172828cf3848506aa7a5844d86a8d25041a54d3025b49a9da0850b94c5170ab0a5495133361b69d857d2549c535730cb414708b88aaa5e23ea99051925ac8593527653897a4625e41c3191719620c8091908e44c70afa1733148c95511a48c36ca70a71d22cc468d51627089323c14c659071b528c5988f1265b4348e914e2c4bf15f1e61c6979272b60e4a893d29a48cb089328e23c9b0db27626c4497731e3845e8b122669c2796128e53c4791f2a648c499ae11a47c4786d9722c4234c914218a4d82f8a198a2e43189b2946b836d4f58423cbf0e332c2be428bd11a2ac52afa0f2234418851d21c4648bd12617c5f9aa45846ca50a5196988e93b51f2aa294d497132a31cc096d26a2242946321623449cc91051a42145f0b938c598c197731e8d97d25e25e7085c9361d25ea82156172509051aa2345e8872da384cf5744c4cd8930e251c658cf0e345caf88da7630a7688d8cf44c57d4d24e32a7993927a10129c57a0e13c9aa3a08547c8994317e29c838cb1461e6384178bf1624d83b4af23c555250a10f62146909b24a254650be1624385b51b1c24c4e90b11c2408478e135c2ac574bc97d232929411363a4b68712a2554708b123a5c85583490a4d42bd051da648518aa8a3256494b93546d))
(br 141
(br 162
(k 8 34 0x4d87d94a2f42388341c7f12a20e428e91422c445ccb15610ebc93114f3b426ca89ce3cc45ce315f60c1fd8f0c523c31d0b131256808739c228226c9c92b51c15623d171ce42c9193518551ca71730a54c4cb8db172216a793528248c709511c63ec38ce71d24aca3a5e2869d8af8a118e3ec7692f1961da738e30fb384479012162f865880abe2ad130d5166284be939196174468bd12a21ccf14719b23c8084da2e39c9892b1670fe7d8a730c31c32d071e64bc739612723a42e4d515b1a44bcc91394042949515b314678e310744cbf)
(k 9 25 0x26aa18cf2ce4acc1a2645c718aaa9e256a38692022c4769050c719e8e88e96d32c9181c54f4bc3546184494a4bd3b1352aa9883a56d3848117226c8994128e53413cc32764bc42ccf14739c535190b914aa8827a0a19e708899da19e67ca7a3a14a26292862a3a30c898cf0c3354828529c23f85595529a624708a094a654828629c62be5b4ed09535422e6293627233c738e322641c5c9634948c95e07b3145e83b13917e52864a4a44415c7111f3a45883da0a14a5c8aa9253cc534a795614a6a89c94f41c14a448951c2a084a070a5ea893b28e44c4bd4f14726229d1f1132fc5352509508f45d411192d22c4509232da58c61a0e1eb1a1352bc6491711e2041465f9725542059512532c4485897a26a768aa91326c24c8b9862724ec92a0a2aa1629a92a38450c554e71174942896d0e147c808bf20e628408953546d22e50ccd97d2f25c42e8cb25641ca6a4a216aa8505251da53498a2618a9c8e715f2166185555f2fa6245292512544caf15f12542d3b2322624bc838cf2763b55113b4141f6628c322e2e4e11010e7544385952562949c9852b651c898e2a0e1f6829430a1172414cf4748505c8a54bc6a92529a2249c94326a21c45ce128e18ea08a38a093954d131411352e46592541c3b4719ce16357c9c863a3e5849898618622ec78e725e9d82acb917a354598871961a4508e133d5d))
(br 87
(k 8 26 0x11e4443a9561a44942091d07e4bc838da21c498791c231a5885f86d26a79826d252aa414498c52e40da4790710e2e4809c608d18a3d992156634bd047a0e4945893530a3cc498c917a4445d18d05d314e90e332c54ca508cb1a0b312a23c38b1a469aa0ab0c554c0d12a5542843491e232748069c23246a8a78d52945c8752a2ea88e8b9074956444c50db262928978cb4142ac8e874ac2648628c954423c5113d0b9554930c94041b63258511a384988ed20a47413664aaa4e4a685120238c690ab254314749251e65e8c29512945c9264bcaf83922e20c918cb0fe384479952324e43c88d20a314648c312a3b4a68bd35485)
(br 69
(br 177
(k 7 16 0x14e3ec41d170e339c57cf310730c294748f323e3285fd07445851ce57c214ab10220ecd94318647c8091749c3a45082f90a444d708723e584cb0a10b92ac7099e18a3a4bf10705f16638c298631063a4648bd25c558bf246254d5)
(br 168
(k 7 20 0x1431861726b9ae3144a88325636c6192335444c6baa63ec2f4e70d544441ce31231ce5585594320e8f86d8c31aa35c8891e2262e4888e92fc3545acf323e23ccb0e11aa2cccf0d50d7294354f30a22f4888539921725886a9c2222cd8889ce1562c4cf0f340441c3554f2fc2e44a9d220e2045c88f22527)
(k 9 35 0x1863845f39c6b86b99614c514f304f0fc20ecf91e11e13ca70d742c13c738811566782791a2be216a9a3e04f14aaf9731f6a18408a71722ac630389725f8478af89e35c5f93611e3a441ccf186444738ab0d754c7988399620e71871a3e3f8478b930a50c438ab2461d2144db1f645c5f8f30f339c54d1f0b9156678839c61534e51149c41c278ab19e48c479aa1ae2465c84098a2f44689508d14e3288394a0a5204e10631ae44c4d9964440ca529aa8783cd4518151c7d8931564acbf97722e19e314858db11a5dc6b93507b19e41c438a528e0f5430db2ee3cc859531962f833d454ac970a2a9e28aa39176ac23d2308f29e51c8b9234e423c53c9729c25c5c98d47c0d22546290a1250cf25c8522623c1e972294b691d26a6f5690cf0e110a30c8983d67c5291d13935c23cb973c41c4d8a5216384354408b9126294d70b311c958ab14e3ec57c6a98d19e20c55a2e20e8f8af90b2d611ca98e133e4ac6794d26a50d692463f8174b110238c6a8b90ea23426c891f628a5584790a11e15667a7219e2e4690d719e2f9230d73842ac4d90e0be5283f88f246538a195b2a63849a871a9a8f8a285153d1aaaf93128e50c9299b20a156a08f31065cc33ce11f620e9191f2221ea4e10e1aa5c8d72fc10e5585f10214ea38e11c62fce714a354838931f65e4b985f11e20e6d871156534768f3186384bb90b19e0c9a0e4b8f329a60d4714756c42ce9514e78588c3196384678b314a28e538ab1fc50ca7a5617e29d2315f39c30c538a79ce5fc294d71aa3b45f8cf4e457d1f2d22786a85089b0b93141948d17a25442ca50a540436c619792d642c6788f35476a8a5a488a1ecc957)))
(k 9 36 0x35c43a0e47c2f8e110723caa8b308f32c234c50c529c58458cf324a5c8544b11964a85c8d223e0e29788f9e621c6797a12a0cf254b144432c4bc7b22e404498bf15647c112388a7196798b90ba528448b312e2ac4a9d210212a47c918b3126072348bf25e17e388c71c2324a50ea20c558bd0e1234838cf11e1b4d505290a44421647c4948fac6224318830d2474851b639c678c308e999295071634447498e24c54ca30208e92023b5631e6174658c523a28cc907118a2b8342888cb2942d0892ba718444a518aa8830cc910eb0847c4488331c5cc918c314a5397d21e33c3f8512c224c598572a25e89c92520e24c61829471444b095317d26c2983d992544798e9102de8950b316345c519251da33c5f88318a14ac08418d2254d510722e494438e71862344b9430ba658e71b630c2992f10acc83d8852f4288bf09285925e5285d11a4088384d9963884d92f102598978ed2164945f93d6f429465a02196a881171da63925664cb20239c6187123a20c6d9510b406290a0b45f8450fe1ec23853106234c76645708b94a498439c633232cc90c517a748cf03509a33c4985d1867984092a0d718a3b88b966254a88cf1c26aa8a045ca532d4503a0e4ce8f32325342380d04a0d4298e910a17c17ca718a10a7085eac214ea986293638c3a8a30e92046a8ca08530c6a84d91a3cc1687b10e2244991e038840a4a18d4526c498e126a30c2045d14a1d432d5117a444718a32c47914514526c0a541c658f22343a83523e23e4290f0be1a424ce90a633c22e8398623c5198e14a5c83887a634368b19c62aca1))))))
(br 99
(br 123
(br 66
(k 8 23 0x28c6d86308c9726486495e0b324c7f1961192948f0e14e424c830649668585105508b9924c49293d294ab08910b324bd1251062cc9c85594a514448929ae4d89d92320a1448b93d15642c8c82f106538d502bc791c2204859470e25288f13620c3a8bd2344f457c5ca2e27a859b5306324748a720a508af8d7119514514988d750c53a0224a28ca08af0a2354738cf1662ac41af210b294ed11311732c76a3a17a4dcb99932ae574898e722e1c25587128a24653891942494408d70a30d726cdb0793b44c4b30812e4c5)
(k 9 31 0x1422942845d27214a448649391fc5546b8871ec294e10a13a4388409aa1da14a4497a1421425e8b91da414629890a1494448286929ae32c1d9171da4cc49901192474a506494a6a86491d2ac2ad4d15420e5549c91e29c21ccb11a1ae708838791ec284e90b951c32cbd08d324294d50890874946a90b1331726285291a20c24ca10e129c294c90a123e5e8cf1da518529311263542a8690ea1c44088717a0e2508c92ac35c2848f1d220c41cb908d12c23c978bf106519360a144c478bf16633c3d8790ca21d015744e421ca54e43891327a4bc5f8e713624c790fe674678811aa1a4748bd0b32e4a391d1071d2354ab07920c0f6d09920f2225010d50e218a47841a4a35c838c91d25085291d3b5451332aa24ab18ed08d4c49e846a9a1d2a08e117a2e4cf95e11e2022accb1022e4748d50cb234294bd0b33248e852844a021d45c91d1929784ccab22e4946b88d1661f8cf15517e5046b9310c5234598c90d51c22245f8138e2528509721c218c494b919e23459859106478748918f6538fe14a474ed0a51ae1b632ca11922627482e9261aa478529c21265e832ca54642845e93611e32c748c529c294ed0751122aa418d725e9283a9725788995317e5349e8d51424bcbb8a19234ec35c858db1066742e9791565c44ec708ab23e44cb8883604678d511aa085094e26a4ecc90c527aa384d8a12f44cd1d085a4a4cc28a620ea2f4439190e2266988a54044eced28d75))
(br 141
(k 9 26 0x738c314aaa81d54714e314c190b1aa9a885ae214f494c91254e415e718b947447462a0224a324ed0a114a2aa8e99524a5e8748ed2344e44ed2541435459186354438710c32842243d24a2041c4970a73244794a1365f91308733c7186497a17a4188095614a708748832e44050b5146194a9d8f62fcc59070a628c6593111e3a46a9130a29925e88f8e320e508324a536cbc84d98a136418629c228e3248106d90628c47cc91c23a4b90c326280aba1da1425793b26a39c97853a8e30c7091f1232e4328d50e10ca4081ec7528e26c5c8811c2628a3a16142204628919630f63a90b2aa355790979424c4618c914e314859190ca8087918a29c9b12e0ea4789310750c4042114f3b49d8769014741e8a191d224314591392221a4388a1234a0862a6a28e4085391f2e48c880a16384404c9295750bca3a2cc498a70813146a8b915f33c404adb122b64048711d28a29ca5062a6e4142e54551c29c578ab32a2948d09ba8e9d8ad88f0be4dc9893b10e624a08a560c1aa2e54f2868f8528c92ba3ed1311730c38c8f9312e2534d497915633c528c338450c719012468588f8c324a3849890546485)
(br 87
(k 9 29 0x932464f50717349caf897b3e30ca39890e132c8288e95f2843148f0c5444384d508d1c47484d8d230a41cb908b94a928938a51c2624998a32962e450979126405310c5464126a786332a5dc8993b31226c938cf2023b48e9922244994620c358e92f21343487108958c508448cb1fc9e8b198133c7190106ab023a8499360f6628a09c214a5e8b90c2ac6494619171724c4498b19aa29a828b18cb55465589163384a090a67c1124bcc50852aa5c8c910e1929288d20a0c928d3508d444314469353542246250724a4446294a10a5549296129a38c3f8831366585c88d18a4784ec6657157cbc905181534aa92511a26c2ac52ada23e7493118650a9614a0e947c7699211c8c8d09c223c24cb90ed3542f4cf06a90a628498a55e4314e30a5404658aa8d513b5349a88d2841a4658b91262f4529251aa9ead21351aac09311d25b48295525e3029295b27a534879ab0e30854f438d5518a33c3b5470a54ec9893511f2ac21cc30c95044d4930c538427a468a52f4494b958c9999f73c55041ccf14e5087b0d53842842510e32441c8911f29e4752f2622c25e444931144234358e12622245397a0f65c832585494192518b92fc26c468ed28e21c888979428b86b8751123545e850972388418ab22236c768591553542685e94e2845b4c93a42146a8e103a90a444978d51da2ac4497a4985f8a11aa1366291e20e32a41c8523217a628c30bd21c1d4a712623c6aa02083384718a71da5046b8692da47457cdb32c25e3550120e32c1ae6aa322ac8292507520232c82a3e12698844a82554224539c217e7689c98a24e192538c523e4148d29575)
(br 60
(k 9 28 0xaa8a711727629d3d2da33c8e85288540442cc929e10a828429f61129a8538db11e354dea4a14e408164a523424a2a89b14e14e708b3314c34f4bd23e26c50c70a16286978830a7324479071b657c47d251853eccd8510a545c6a87099e14229c428831ce2f429ce119e14a8988f3142f4e310b1263146a8c311e39c678d099220c7196614236c8394f2be29c658c94055d0a517a7685290f1ae31424caa94638c8087699229cbf10129e29c7088914f35c6a94d1da16662880a3e30c6785e9922624786a8c32843842cc1fc3a94214a629ae1ae618e325e33c2223aa1e3b41aa5085990a808888b3474494c911e14a4488111a2a82844ba2e5344d859ad641c214a70bd20e618e30a133c12d2f11e1867488106194a314891172346489ea4a2028e8ed51444c928851924747094511223c23e7094e26c7688120c1c41accb2223a42988f14629cbf6640ea35c3f85f11a4048f86923a26c23e5e8f6284678c329c2a8508cf1261ecb304494e648599011c4404ca8c511a324709aa3b41b65391f21624c97897a4a1c429d1122e23a808ed10730c53c61897354a50c51da29cbf58c202438bd11e1464d49d98611e3f9a123242c35cc50a126c6485e859a2646839d4526a4942f4750b23548e8c511a9e83a86b8a32f48c8591aa708658a72fc2f4ed05998a4086a995214448971f626d011921d4838a31b639c4988f97a20e6184290142c29c2f91f0d742c978d568428cbf1da1b61ecc504386a10126c4388d4e412e629aa2a63a8c90d7262518658d52fc26c5d1dac0829d0747426c538871262fc618bd1da3f832c9b1aa47c4087f0ee0445f88d0aa174108d22168894a0ea1c2538c51aa22433ca30a12cc409011da26c5f8c920d75)
(k 8 26 0xa51072e47d8cb10e3a4106628cb10a494439421b62e51f0db16447cb30e142c2cc6d88f97a1d25c845ca5196928fb06291e519ae17232c2c8db1c22cce30bd33caa8a545c7d94526a5ac3a8a311e39c5990b0f614a6a8db19e808658e31b60fc3d88119e8e842850a4a4449188089341c214e91aa6485e9da20e3a442881172136498ed19e47485850992384889860a224a324b922e33ca692f10e32c8e9122b6494808ed1923a45e8cb1aa1ae628b32fc166718ed11e42c8f8a517e204449471c24684490b23e24a769560c325c7485f10617a838cb07e1ec4684b9c20d73143a8832044bc8f8a532441cbf08e94a25c890e92e425ccf0b90a2972314679131021726d86b0a61750710e5342e4e91da07b19e20449992314b30a10a12cc7691318a6a8529c21665f8528bf2243b49299611f3247691d2ac2ac284a51861a464a2223a294559071c22f48d15563)))))
(br 81
(br 123
(k 9 43 0xa191f1064c48993b13663c8597f256474748f32e42f4af2aa1e65992f11e5ac8d96111a2ac4a8559ce38c288559962865086b88f14a2844690b2d65844a91b25e2ac718b11ce4990109b887162474bf93b2c21ec4a91f1666bb0a08d8e226c859275d4af85f0b96c42286d1ce2f4418f333a29cb084149e86d5045e92d2c232c859011e6b584091a14a4a8e92621e4bf05e9132fc4998f25e2aa578529131135543b0e94ec574a713b4b48291d3241662c4a74d42f4cf1272f21ec718db10e554418938fe65438d1306317e5292f14d2bc5593519633c4a8e117a6a86d88f172324c5025a64a82354368e3156284588bd172578c50cb23c32457caa97235c6297e17229ce10798932e4598e712a284528bd22638c628cb214bf850d412364acad8cb47c354528aa9922f4628b1093384508fe24e23cab95f1b620a5c95528e40454d1f1662942ccf3195276294e7196b5835d2b33c2e45f8c54c45b47085ca4e29c3c86b91e23450870927314598e31434c456c2955f4ec21c9d9621ae67843a2639c354bf0a717e4d89899614a47c708bf19e5eaba15e1c6b5871a7232c67a3a458af8f32164ac204ab0e24c4aa8e715f2c43c8a129a4e44485d11a32c354cf1812f42bc4ecd73144ed1308291f0fe1ac4d97d31659cd71e62bc5992b2b642c9786b98b55c899551964c4a505594255479a6a9282e46491d38c8f89799623c9d85ca261b623c54cb91c24ec919ae13b17c3f92f156798384e32f4598649ce17336c498e70d74ec8991d1363844a8bd08338c6593107195326a48c52956628b32bc2ac5e4e11470e6579311ce414a092d2862cc5e99e9985783a97312e24c41a2613146ce724a47c2f8db14a4ac2acbf0553026a89c8d549c51c8f0a50af2fc978b11b647d530e726ced)
(br 141
(k 8 23 0xbf47c718649ce504768fb13b36c48ccb2fcba9552fa584b89232725348c93b1ce5dc9598625eaf89790e12d2329896124a57c439431924accf20e0fb2bc5596b2a64eca195712e57c7995b186302678679ce3b51d41c539872d63a4b395523250c918e711e17cae93714a11e5c92f28247d4711d1e626217a719ce42c9b0ed0c351c83873aba22c7195713949441cbf0679922bd1f15d4dc324bc8e618633c8f8811122cc30cbf11a1cc33d2517238c528619ce2c83a88f99217a6796d12a29476a821da38c5f8ab23e418739f68986794717a2cc658db12d2c4738679c619eb5857a5e20c2e5411e642ce1)
(br 87
(br 150
(k 6 15 0xa51cc41cb916233c65879a621ae5083d93625e558bd23a19e2f4659c614a2fc6191e2324dcd50b90a73a4798cb112294e1)
(br 186
(k 8 24 0x838e723e44c324388628cf1c2449560ab33c6589b1ae29c0f0e12540ed412aa56c2249305913120c598e70934746d8cb0ea7183148311232c6d87551c4946291e1c6314bf0c940447cab1ce4143d8871621d479a4e57c6d87324632c64899a5e35c8382e8c519618c7985910e1d46b8c9186a39552a65088f8930c92fc2fce72024c4aa8d728e528cd8428bd24c928bf18a5c82349da8e5dc0f22953d20a4d52711912349cb905c9aea092f13d384d5)
(br 54
(k 6 17 0x8084049e876629050a2042708bd3148298132a3842b91906a2843a96212a498498a118a21c3a8588a2112809c61812244a97e0763148f0e1354314588bf2e42fd25)
(br 234
(br 195
(k 7 18 0x14141c8793b0ed4bc8f9472f470919196314a09251724ace31311aeb087d9254dc554cd8bf67429c678ed2cc2e45fa6a1da4dc7193540411a8798125e5045c8d714a3b4d509508d17a2546b8b91622a81e4552944290509e9268e89b94161444c8e99627656d010a52ee4d447a8e1aa41c629c2b483148917247c708b1123404718a71f63b45847b24a1aa2e87092529a2845c8b161527)
(k 9 26 0x24d5324a49c47d37154b09b114e336428cf1133b45444928e1812f46d92536232c4d4b118a718588c514a4785ac288bf54449941105534bc8fb3023b49285fa6a558a3927139474a693d1da49585049c554dc71a0232a414809b114244c7692501a20ac08a526a6a8b08154bf4dca385f8c50b2504e30c523c588a10fb2e418a7d8bf14e3b5850851c2584ad8a5172272929aa2b60aa618d517a18cca8ed40424ac5826d5156c4996b0618aa2146b0d51da474498bf24a558b58d51da494db54db713d2aa614808f33624bc8395b2225842a2b09552a656d1d1473b454442a9a49438d350db1ce2ac931271724dc418d714a6aa662e212539cadb5621cc087dada5dc39d5f0e723c2fc7715335c2e50f19747c35d6108f9ae6a8c09312aa2948e9411da4d54711127651c979b124a4d53752c2142a93b24e35cad9550f62a93708e5845b551055404398749371925f4a690524a2558d1811744d4e11012f41cd530ec1545e97e0cb2846292517e4783f95318a4448e9352fa2c4438ed2940ec629720e62342e8852724148c8e128e4d4931371c224a5c98128e1964a9011da24a529aab48bc82aada26e4bc7696d29a4d48f92510635c2aa4294e9883a9351ae294629851da494b6aee1c601a8790728e35d1d11f35430c649411da2242950124a1aa9a8648ba07b154830551d4154b6a728989a82fd351aea59410b94bc80871a8e26a495371aab48a393720229c28892aee47c39c8f93d24a988529aa1ce8e88ea5e998628e11374148e93513538c5c9251950d748c9c8e135433c5093916229585088a464e4bf49d99))
(k 8 24 0x5e8a51c6c693d22214eaaaa6332c281d90a18629c4388f91226258a6e0791121db6a05f97a1ad5326e4a87188fa6e2c42d0e1162144448851242fc4691e19238ca10c919e6153509390738c658a51f648c6188f1ae494224bf31430c678679c64d4928bf1d23624484294e1c6c28ed11e21d610bf13333c718830c94bc7689b85f99232c97a3e21c3242893523a838529ce142076628a510e39c618bf0c52c420cbd12c144750e73ccab03b18a5c815538c83b3619ec28761d43c86191e43c658d717e0e66488707984b17a1d8bf1924685f94a076314b90cb1c623c6b8b936c0f1071564148e8f32725342e91125e1e44689517e33c2e4bd1da23c718829621122e53524c5344dca12fa2545293d13d2f436ce31374d501055870a9a156618cb214214950d75042150519221c4684994a6f4155810793b49293506494a8885c8e12f46548789399e5548f83a9ae40476935284d5)))))
(br 69
(k 8 25 0x10e2fc2ac8f1ce0e751c67873abe2ac4f21609e9d8709aa1862fc838e72be38d3704f20e33ccb0e347436c498fb1561ae9b84d97e21c8585599e17a294648e139c41d1d1fc31411c33c29c8f314d712620e5886aa020ea5f8ab1da38c1fc839ce17231439cbf20e9b90b55c186204598799726b8cf20e23c558e347c1fc7385f2c254c628a717e1621ae6291e11e2e87399e1d52248107f47423ce30d720a494799852e423ca19c21ae384ca8cf35421c508709562fc6b8a516232450cb90b114447c194bf0ea21c888cf0ba294588512041e6709953557549d012fcd510247c4689323a2e47087b0ee3cc8588708711e42c5f88d2724055d17a18a5885f9da1c2538479663ec2266a99617a3144a865112678829ce8784a8b114a2f4328479722ac5991d1f63cc6d88713739d23)
(k 9 28 0xc917a284708b9162494998ed10f47c6a8208e133c31687a161c243c9b0cf2ac4ece30c321e2f4559751c62865ca621c643d1d0b906b97230c850d73ec5994125e10a8790b1da21c468e319e444558629851721944687520a144a19620a5444618b92fc444950a9a761729b8e30b14c465885ada33c33d1d1254bc30c589c29692735c4489518a174878cf20a2c4aa94d352232c08a11965b498939177494978ed1f68f8438970b92fc7693314233cbd0b09722c49694111a2545446194a604508bd0c347492a0e1561134cc6d8830ca2048e8cb41cb08839923b4718bd25e17aa08b310724e38c6297e13620e5298149436c494bf11347cb907193630c2fcb914a24c4cd311564742f4e11b6738768c51922ac4047f19617c8f9f6276286998fb2825f47992d12d23e618870972fe498628b13242c45116632c5f9610a14045045899e6b818a9987b2566b83da3e5ac3181da26404858ab19638c4697d17a21c284cf0bf1025283b9c24bc769aaba8aa0c513947c8595f30c928cb1ce1fc97854c732c44dcbd0552cc768588bd38c384a70e310a6786589514a408498b124a584768e71c633ca889511a16453862966478093284c31544088d106254648e120a614aa9350cf2cc7692535435c29443c8398a2c5372fa6acbf92f0c32466595f0b12043f8a89660e65e8598c339c5845e99e0c535cd50d70db1969b881202224650b10db3145991e14e41c4d901195136648c538d5d06298129426e9d95317a4443b4e324e2a86188f26c30cae9ae29cbf0bf19221e3985f9ce4bc478d51c22da6586a99e19e7190705e9c68ea5a18611e2c42345898a1048eaa618c408a517e17e768588a55f430c628b132424c4a8870f633c508db11a4bc769aa1aa384cb0a719435cb311323a294838e72f432452a4a1ce33c8c93d2aa314959010be3244797f1aa47c929131da2fce30c917a47cfb5d479)))))
(br 87
(br 66
(k 9 27 0x6491910624cb0844936262509950751012acc50c34ec3148392526293864996a78c52ee2848997d24e4ec499952c27b85590120e20c5388f26204922cc539c30cf307d98a1a4cf07b905186508c51e68e8318caa2e2947988714e3dc468db25a22e678988a224d5314d11a25a9b9c223a314950c914a3844a8c519e6b83c966096a4a14c7b89520a584888709ae9b88306b5ac838f31262cc6797a0ee23a4b896a3218c5385e8772944682251d26c224cb0c53a44653b04749731429c8d1363c8658a50bd224aa92520a4b4498e923214a6da9e18632c678c51c4186528831361243887510414a1d8ab1663cc248411361125e8c319e29c6914f071314528494c43147992a0f230c8f1310c5474a111d1863ec8b89312a3363dc4d8a51265e92d20a70a360791c21c2839052721c25592f2f49398524a23c599190b232c53467897956444aa92531424d010e121c6d9c614f23236c9da0249c3a87f186142a688898a50474832cc53844a8930e14b44f4e30c33b409651d4d33c1a4254e12f42850535435c49ccf1aa3cc354db0751c433c63262504a883b0d22f4414a893d2ac969190a738419e5585397a4481d92520e4bc828a717a45c6a8fb1e62cc9704b14736ce306d8ea21c8f0bd2462cc649361072566b88ca3e3dc9d8b322e584b58ab1f61aa7186a9b64bc6791d08b1b623a678e710648c8b8a746c1aa8ca0a04120a4ac6d9ae33c8b9e62326489b24cb9)
(br 186
(k 9 30 0x324254b116633c2fc509721727485c97a11d3245ea720b941c4490527a3b4c507d91f12a398a117a164988b31073148d047a0e35c2b8bd17e5286188f8cda0e24c2baa64ac418bd19e2cc6d8c91742342e4b117a33c2b83992a4e45293120a36c711610bf20ea9839a2e3b432a469d21725e89899e9285087b18a1c2748bd1ee33c6da9a0bf11e57c39cc518658c899272a22c67694723aa98cf44439c23c4c51f3cc958478e211e888528c5164599014bc19223c6b8bd1d21c27b92554ca38ed0a2404324a116633c5cafa32c224478710c54048292525e4746d8f319e1c22da6296323a414cb0c58e25e858abe4ec22450ac23243142f48d1ec3a44797212aa082248f0711423cc989962f43d91d276384a50db1631da6183d99220c8e8cf54cab0950c51961d8c28b2554928b90ea2f4968bf0c523c2f49320271850a6a3144683a94e18a449191c22025e8931ec958e90809d24a826a3899e8889b1061064ac8e8929da33c989ce18a0f69a88d2a24ec92941262464959110ba53c1e4bd1c2528678b12e429e3d96627251c8093b2ce5cc4d9552624ad2f049a724b48088929e504979251725542c91e2ce4ac8e8bd22e56ca791f2022cc2c9073dc172899b62a241ca385898618aaa92525619ead867a22404598809b64bc8b9920833a44e48f29e544538592024bc6d8c92225f82c4cf0cf41c808bd1c2718a395511a26ca896d1ee45c979411722a29885e9c24ac9293b3cc4c42c8e9202324404c520e51c544c32264149592525a46432541083384cb46c4d434879aaa4149693b28262402ea6a8f955254e11796541e6ca8cb4f43cc49a3211f2848993d0420fc1c9410f65448c9271c23cc5e8aa3020829a86d17a4bd010694ac2f4678c535c4d41550118a648710c526a41ca992f29e3dc4f4f31ae32c29e4f4c51ae48c9788d1e621cbd92b1eeaa89597e26a498809da544a092d1c25283a88f2e4d5)
(br 150
(k 6 24 0x2324d4b11c4319311624bce28db1ae0cc5f88f30a554a50b133c08daa2c28e2658e11d22f42aa3a4951564d84c49b13d2952509538c11e4a8711d22f4709aa1125c86193b29e49426cd726224a6582a81a23ca1)
(br 234
(k 8 25 0xce90505d254c292510e24caa82acc517e32ca52c20ba208e90a5105314c90228e63485585598a5e85896d0d224c5285e9122b84aa320ab254e115f0c54f4769411552948894d0a54943889ba8e18ab0847a7626e938a9b121e6828898a547449d7d23410e5092706a23c458952320d2708930ed174268bd14a6a834889202384224658a710e24d1d38c0d0ea119414749110f75542c4c50c54941ec5e8cf5844dcb0b0a12a222ca9555f49a8448cb073554a097d044a4a4794a06a2882e88f24c4dd0110526a2cc2c90138c19289850a4e53c9d8d70f65048c935126384598bf17a294d50afaaa4c46b4a0ada18a8888ba3a23a938e29da2dac48a9a9a18a266afa0a0a5164989c211e798c29d2185294c08a9aaa4f5250528e62ad350a50ea5349a8e13553915403412ca10c621c348db26a24c748751aa5c9b1)
(br 54
(k 8 22 0x4145f91129e3246293b2aca09550cb2621368b85117e2c4558bd1c2655370c317e324284b994f1c224c7b4d42ac588a117a838a11928287526207b14461a6a24ca08bd19b554314bf0bd14231466ccb22456c4154745c2250146c46c25cc90a218c798871264d4be86906a384254a13a441c414c538c1d4708ab1b624c5f8d723c2c23a5353b40761c66294224c6d83897a35c5f8cb2aa14244a7a162284a788713629cd888f0ea50474862a2e5c84f4629422c42c8f31721064492b0a2928aa8708cf4d47692511e2e4d5)
(br 198
(k 9 31 0x1ecc52fa36c43d051ae3ccaa9171260f6284d50cf5b4808ed0f31aa9e82e8db2da4049e8ed1ae24ce90c5494404678d2181254bf1551aa2ac498b124a21cc905091a44834a221aa314258cf2023b42348908a324589052f42624a86a0628761a4809422688293d2aa24c4f4b11052f4315a92c2494c28891c42c232470862aa61d88da02224438931e65f51d044aaa4149590f1e629c495273122c4499312025f4b68ed23a384a50a10891648083b9aa718588559425c8348648c520a3cc808cf1064686295624c448a99c218a224bd0c538c314710ea0932345e8830e26a8509231121c4b68e317a29ae28ed071614951312c4314106629623cc4aa3a30a5e4838f336a5a4a88b125e4c4be98923a0e2829551c2528528c095535449da9136464a884a9c25343544a9560ea38855ada474534b126224a0b2628709aa7184ecd50d5384829e61961ec9b93d2aa1748973c1423156109b224989070e218ab69410a11d47489514d2f4c48e11550d26a9191312c425e50498aaa5284482c5b5474988ed1aa3855146c24a3a9721288b8679aa0e223cc51d224c534950b13b4234628951262fd051c2504449550b12e42c4210b11372346a99212a3146a9052f4354aa94a0573a4888cf126404769052d614c8389985c9d22769296123c30cf30b924e6048c8ed1c2494d523a1aa1aa49ca1534284658c50b93545e9c62663a42f43a87b5849d8d511e558768929d21c467889172a085e8d511d294808951da5842c4c91722255173c2c42c58114266c80898a9a6a449d8512526c4997d13d384314bd1613024a8ed08b98a4447097d11a1d4528f347426ea39850e138d050ed0629c68eada061a66a991f2c238d554e40ea648839420ea67845a0a24c4e51f1621ce2f4e307b3b45c8989c220a385891553a4135190ed2764c52514d3542945b4891c22e54105297a162388951722255146c55)
(k 9 24 0x1aa44471947202474c49712aa18a4d4838bf1aa4956113d1aa1aaaf90515f2829a91d1c226a5b5550590ba4bc7187111e5dcc552c938da8e93126549a8b91b61c26a905544504aa96d2025f49b893b2e19636c7696b51c555a11275e49d9711551aa8291d0a11aa9e86b90126a5048892b1e627aa397720a24a66d3123a07b3155509a9aa70a96c383d8710d5284628b9136224588389562023cc950d711a354628b923c554bd1614742026592511d41ce35ec26c708791122c44a8a113d32c8e89aa221da928658d538c504b697d23a838618cf14732c1d8931ce1ec748f3136298c29350c9234b68ba555630c918a2c49a9050874943148913d18a6a85889a0d5494389111423b48e8ab294284b9098905284478ab14a0fc1085092a38c3d8e11723487491d1722c47697a068684b4aaa47c589891562be9289bb0a49cb68511263b42ac88a6a127614284c54f42c247a8e19e3145f8cb38c4d5010c51712021653d2822f43a8e1355390cc9392623a5551da464708a591f0ed545350a597e928d50a8a9e384b6a0a26a5b4405550c526ab09892621d45c82116d2c4708509d24445e8d518505d4d4b09111d23547091ac08588589423846a9250f32f25f9171da4042f4e9172b491a3148f96d16636c67852a6a414928929351a45f83d97a444388389621d4718b91aa19e30c659011aa5084d4c32fe79ac618a1d25e8b12551b)))))))
(k 8 22 0x9b2ac28e8997a47c538e30bd3846b8930cb1c629c558d7324166648a120e2f826cab0f6324db0ab1664788997e0c52accf11317e23c1aea29e616633d1b0c921c23d2f0c51ae708798d72f4b10509e641c658c50ca3242f87710623c718db102234709aa0d72fc4747b0d724a658870d72f42f57d06d8baa986b9c2041174c90bf196c4829d1b39c474798e12ac4985082697e388708792562ac658c90bf404388a13542044d8a72f2554a18930f215c2f87114223c6a8d71b64294a0c957c929ae102538ab23a46c850da1c44d87997e05f294d50d728439c5998a23aa386b91224a204cf010a4a5888d9c628e21c2ace341c35c294bf15618a5886b23cb9))))))
(br 60
(br 105
(br 162
(k 9 32 0x24a32c768f323a26c6183122e6847493e1c4928870ca9d2249da0e4448c718646c6b861a0e18a1c5170bb1863d897a160c51ecbd10b3cc35c2e21897e41c17e189ee1e6ea8bb23aa886282b88917a1ac1949718a31ced1166580c4c50c50ed45c7099641c7991a0cb2fc3dce90722f47990712a1646b8c31143b43b4c73eca50768c09ee21c799510725289311e2326a8cf20422c5d8c3674254528d70a545c6789f2cc3cc5f8c50a532c768bb0a63ec224571861662044d8bd0c60fe7986292630c45c7d8d71025f5072c2188294bb21c32c8e859166638e30b313638c3b8871062ec4a9aa1122cc3f8530a526c2f87710e2ec4a91a23cea8cf4f42544fa0208b9124f92512e3b48089b1d241c9e89a0468890ae3eccb2a2314a192f2944193b24e41c8e8749c214a6d8931860ba32cf30da14a4a85333a23c6784d29c1ec294cb0ee49c6d9a11c614c4988d1aa46c44cc711e41c7991d19e21c7084d16630c6902c94a31c438c311e43c314d721633c7189e9252ec33cb30d53b44f86388f13d48c409470b33544f99610e3152f0ed0c52951b0ed1aa30ce908f0c532ca708f1963546288722e10e2a827cc329c6ba0223631c538bb1c61cc1748f0a633c2a901224a103f84525c1c4bb09b0fe3cccb07f24c5987087f22c1b63f88714cb592718620e8784b88126a32c859231b645c3cc9314a22c7197e20e2fc87a5e0c3284cf0399164f83989b1b62fc4f90710649c8e8cf18a30ca703f99622e4f89314e2f49d91d24e43c618973b4b1)
(br 186
(k 8 27 0x41c9394726a50c9e913162294534d741c9598a42c23d0108f5f4768a39074bc23c6510729a4d49e8972764c48e8e115e2c4cf0ed1624d44f8a710233d1110119e2c4a18bf17a7984787995128e528d70ca3844f9d217a5984053914f3145288e96254430d351c225c45d3127618647861a561f697858a222fc2cce92163cc45c978e929c9288b91d18644c1eccf11e76a3615e4ac628bf11e42c8089f2fa58cac9312263cc9e8d732c51c5e8a3a362368592719e2849789e8cf19648c9791d41c314888479425389a8c54047498e1c232c32c9f22623c23caf13d4944947109f2542c4579362262bcc51111965f87094e71832a5788f13620e5f9861065294f21624c7192f0c095e15eac8978af18e529da1864f49790722e1483b4c317e4584589f26a0a497852a765648996615e3b45f8c527a554ae84798e22c978811362cc5313d384d5)
(br 74
(k 7 26 0x1266297a6149aa0e4bc798e91761244b8751c21266a88d1020e25288b9961d2354ed0e11ec2346a8bd14c0933546d1da348629360da3cc6594f04a42ca88f706e3ec6b8890ca1cc409d514a2f49f13d2cc35c4dca522c24ca7)
(k 9 33 0x28427a628f714741ca50ca27c1ccf311e404be8aaac21427188111a2025984f47996d54c828811964bc0851708a6547687197a1c6888532c42942aa5298a42cb09d22163142985d3124f4be94d09707b26c494c29e6294b10cb27c164a690232a554c297d2da14c6193d29a638588cb13e718988e205d27a658c329a186798532864041a8cf05d1d462995284285610d223c314554a68b14f4ca9052f42f45289a9628883b4a50a52aa629d2ea802517a9b9862b8449c626c26c4d42a9965648e9530e21d4ca8f32c44444d4891242ec4d96123a5547491a00b5b5284752025449e85e8aa3848f12510112623c8714e3285e87b9c68289a99e26a3dc809512c24f46b8692da474aa8e90bd1d4bf13516221c328bf11a26c8290213630c4156d196674654ed1254f4234e906791a208748cb4d47198a36827a5298a584ac95b21638c679a12023b45f86913e2ccbe8bb33a14aea80697a272c08810a1534285352a2414aa86289b14a468e135422e5e8c30bb09b986a38f721632c7d8351c618a4d82aa7a27a439350752cc2ed012847686291a17a1f865935186204a984d8cf46c889621761c430c889621a4bf08c9627093b2262843989b03f20ca392321624cd511743c4952f0975f428e8ba364dc3a8f30712623f86596211132cbd0bf2cc1150710f1e61d45d98625e7d821c3522c2c450ced27c18a389ae21e1aa7691b06b2cc8389724a3dc24cd70fe27c618391121d4c70c50bd1fc638752a22246583f86e43c22cb31174bc22cb12fa26e31ced0c53ec1767692546c1165d8c717c2f46393e0be43cc31eca50a50822ec598891421d49d86586a314678831b641c938c329c25c7985f9365847490f20e31c478988c529c1426197a24e5985e8b135c028718a71662084d91312e6a84bd3111a5646a8e32ec1045e91219e2f41d4a72622fc409a11da348e114d5d))))
(br 99
(br 98
(k 9 24 0x15d294468510a11ae51c468832f44485ea464747085d9261c2534af24c739270ae42c4b8811332ec5091d2ba428498bd0b249c6b8e109b2242b89723632c5190b102ba82989b1266d8cf0ba91a216508e310225c5d8114970cb0f64d85f11239c114930372bca507b12e2ee26c93214284cf45c1cc1368b94a28c8e97e22e26c428810f617c3b88f0fe20c148bf1c636c5d8cf0e6a282bd1710f2349d8e11062ec24c7523a44c5188b99e1ccb309e8ba8ea43ce112e47492821176404418731ae26c26c2c8bb1060826d90b1ee1361f82c8be1cc4790123e2aa578659ae15e92832a7a428499421b61ec0c49d91d234578bf21e1fc5e8a11265288790733ca70b8a02176938750754c42a87311f43c2348795e23c234564af21436d4d0bb202354878a20bf28c499121c6678478892ba5146597a14a2c84289320c4c4529022622be51945474ed0ed1ce2ec17c29ca545c28cbd0af20c294d70fe20457cdb0b338c215010a547c36d0f0af33cfb)
(br 118
(k 9 33 0x1f65189b29e4bc8f9310a61742ea4c4328a329c4490b1863d8830b69572964f48097110a529470ca20c4488730a57ccb11e3a4a682eca54940a51369ca4a14ab692f2ae51c21531356136b1842b0a1764689ea3a0942f55d0853a4a6852a2293830ca511a49c7f0bf2ba408659aa098aba1fc4e5112944f88329e21c8e85e89f5d427252a4a3a44785391149c2ecd529aa188e821c3d8cb50ca38cf23e48c578c32d6ba8e922223a5f527089474d48bf14f38c50d0104da3a3588f1d247c26c4709b0ea3f8a78a21c447cc35d46753b4e42763129397d5d47baba052a862bc618cf1969e8e97141869ea162ba328ba8ba89ba7647c5794a32cd48e9236c284757560428e619270321954d14f12750cd51171754ec4f90b1864bc1294d4942864043f9891025289711e21436c929833125acb196711e52d9723e2768588ba3a53ca393d0a54cc5e94d19e49c4189295e9895a2d214a8589b23e5d4a790131232c4f8a78814c4ac88311e14aaf91d1d2354a68af4b40d8a86808fb38a4c42f56d10142c27d891894f459d470851311175b49794732d390bb2be1964f90b25e1c5250fe24a164d52948786aa4e474478831d2a28928850852165a4ce95d1121a4c09012b442d1b1270d24c4b698615a748469aa146c28a1a3a2ec4c5450ad2f4c908916d14623453c6195b1d406937276614d293d07629e8e95a50c49c2b49795e50c498c3154154bf055494228938ca1f6658710ad3a430cd50a35645b5311272ec129451024b535)
(br 128
(k 9 31 0x5782951746c9786597e1b8bb26a06a0319962728395710b2149ab6249ca50521446794e23a346d8abe45d073022841c82e8d21442945519e21c2499d2c2134a6986186aa8658a610a3a80ea295b15d41d42902e8522a85090a5182147508546d9503a9862ec8f15528a20e4281a8491d48b9920ba4d4e90939420fe27c3a8a315e6186199253c5f8bb35435428c428ea18c288690f60429423a94e27c268bb17eae806a29e6594e24c8c8872bed8927216154ca8a30e235429cbf19423a1361368e87123218693aea44c292622ea5281499e3240c34b4b8939294be96129a22619ea18a1a3a47c50c7f25a46485874a4ebab6203a9b633c8b85230cc086506b2949893d2fa2a82da939312d627c678db0c351c30d815d43297d226ae8b181967d90e898679461cc4b9310fb47420e61a664b41d4af13929423a6181a112294a74d45749a9aa5686185388590a1549687711f30c1ecd732a5c426c5d9aa0b4a529a1445347511721c0f615c8585525a4d43194a6585289b3ec7387d8bb33c1c4bf0873a429d5d0d532445)
(br 158
(k 9 31 0x14e0ec136618afa161147491132a6151728a2169691912618624d35196226a18438ca2fc1c40c65391f41c6c57f04b95ab58f71170dc26d7128e11945ccb1354444450b10b10b2fc8795f29e22ea38fb50c29c6192615a4382ed434ec29c6587110f14e1fc8f8b5a0e1862fc5786b35c2c91d45c444870bb3ec450452ba15a5749894723a514d38872762fd7529e3dc65aae25a518a18a30f63dc44b2a5285d8519430e2508f728a1f6448e917e7386b88586310e2be8b91315f4ec3dcaf09b53c1fce7294418514afa2e2bcb19274e52502c91f12e35c918a12948793311e2143d85307f30c3a82996620c284af0c324c28ccf15a6a85da2e32c578539f65c45194a1f6af853ada10a2a8444a54d4aa8528d206e259950bb1142ed4511724c36229ca5474a682290e14a3982b4a711224ca299529a23c5792526c1ee5da260cb29c5695f20e28c7d84b15e47c439951768784099e3543a91a061a2e3365da4e5548890b19628c0c65397e2229689310b14c43c2668588735c8f92717e33ca795f1ce45c38a860d724c3187b17e4749387312e29c3a8c30a52145184190e2bc450a523e7d87d83194e468514cb1868c8ca8a311314cd51430a542c478a28fe14a938b598f276444479610ea2e94d0a56549c8e710614abe88d494bd0bd3125144b8bb16622e164418bb23a4ec6794e20e468e91aa28c2994d26a30ce1)
(br 70
(k 6 22 0x9291d0765155f2da5748e9450b321c412222fc4994306a4140c194e3a992262b891323a214499052be5149b0aa4d4858e10a727639c7b82d12642c8f887146384358550ba5285e88a1c4408d5)
(k 9 29 0x48c8893510a13126c7d8b309b2148394a33c5188f3360a529c5797a21c738529261c62a8528a3126618838fb126564a19252224d52d0a53842b4810a195a15a5189b14c312528552c233c8f88f0a638cc296d23a4b49a91129aca89388398639ca191d07390a278a52da1862945794e0a730c4d88728c25a4797a24c33c7f02a8ba4e5350c317a569420852f429cc320a0aa9a8418f6384450a52fc0d7574a718644cd888109b2944983132a2147d853a62114c90174c319e39c5f87b126324550a71232ec6782a9ee1868589b9132be49c85a8e24c1085d12320e8e8569f624a478ea51435c2c8550d6284658a19f642ca50564fb1922a8678ea294a390b17e3dc2d0c310b23235ca194a1862a852926534568c91f64286592f24e24c838e911e2145f8cf14614c2a82d1941d25388f05332c3b8cf23628c9a9c24489a85189190514325cb895526a2fc2a95a9895f09b30c4950712d0fe148d48c3272494268830ad4c4498c97042e8082a195a2cc6190a44414a4d88520426c8f051ca529c590a72f42ec2625294e38d270a70a726c9a95924e24c530a5236708428528c629c5290a8382117546441c5d09f2aa1cc898af18610a8ca4a085295390c30a612741ca710e5b45799210a3850b12525c3f8928428a72942e8871c24d8164a70a73252f1171f61681dc3d94e44c1688712e26c999552ba14c928fb32c21626c878af19e474c317e29c2e8471c25185e89a22e14a494c32860b4a28cb0ba2fc551070b60848f19905a0943b8fb1464e4e904f9860fe7d86193625c30ca32da1545f86195e0a41784d10614c710a72161f628c2a94a1fc4ecc315e0ea8e82110a464ad23e618ad1c620ca791d2262bc5f94334e6549d99d09a33c4b87512632c2941294e384298e94d489143115a1042c531861ec3289b17eda86b83d93606c1b94f276568c922e384d5))))))
(br 93
(br 162
(k 9 40 0xed09388927c870212363b4a708f0ae1fc1687711b17a4b82530c11e439021da30c3509f23608a7088208b2c4b311b1623841a8db2023b45f88116646823c8511238cc513d2f493a0e36c7386319e27c23c7f0d742c41c5316629c7d8ed1274049593b0933a4989631ee4b43151320a20e9a8ada8647441d1b0824bc2f4cb1c6508808508b33145f09e8e12f449c7087f12627c9a90530c408d223a30c8984518a6485e88d35430c8089317a11e4f8cb112194718d529e1045992a02e91e21e3683f30c768f71ce17ca792f0fe32c30c631922364a89f17e092448e310e18a0d6428e72341747389313e14c2884390218c988e110638c8286b23a5884f895962214710839863245f91d3cc3144984a9861da6492535421e628450da2547994e0cb22e43cb111e3cc498e910a1a4458a713e254768ca4d83a4c527a1f650cab90b07d8c0a1656d4328e0fc5f9d227222cc4a0e4b4928b11940f732c6525a768278971ee1fc5fac629e0924b87497e1dc32c9f06515c1285d0fe2346906920241cb89a1112624588bd18a9784947b2841649891d25a5645081d13e36c850e930c17e9e81111651c988db23a6841283908b224809552ba214619e60e918a464bd10aa882292507f3b47109d92325ac08e09da5549588109229e8c8628831647088090a1c4a383906b9992153d0ed5443a4691666a83b84b8be26c388cb0f621cad89307248ca8862a2e0ca5892f1122261d24d9da25e3a4a712b39c544768fe3cc17c3f95b20e7d832ca72fc39cc346ca5)
(br 113
(k 7 21 0x12e26c388ad1b65fc658bf24a35417e4bc9aab26149e83695a26a8e96d49c354950bd17e4791f08e94e2fc928d512a4f84d8be08b21c4f93b17e28c7693312a14d130cb4c4508c50d50832f44d8c510a3ec2f4ed16239c32c9f12a10a5095e0f729c8b8e71f62c4e1)
(br 141
(k 9 29 0x51c2250725e1167b84aa0244c9d82b81da6233ced11d256b585f95b4948587da3e14d4ec529aa26a1ec6a8e93842b4588caa78411ce17c6786512a324c08b12ae5f4438c312508d3153928644c4bc678874d4554d514f51c4953b0c34147683ec5eaa230c4a99520a3dc8b8ed2028e8588c53842323a9b523a4d42697d20a24c1c99504a114408951423846489a9da348da19e11f51c29d2f2bc2bce70af41c3542bc9332a61847c9794720257b6e15f2bcada2e15e3ec8b88ea7642c6191320a384a1867a624b8a692f0a54c4ed1432c63152514f1da2be9c91924a42ca1995276414534e13dc2626193b10e4742952f0a33855721445c5448594a57c8c92520221c39ce118633c53d5b28e19e4bd1f0bf44c26c14eaa94d2e6a794713122c9d889abe47c478af93b14e4385313926a234988b11464bce119e7b830d1324a83aba11e1350eca3830c3b39c678a111e354af08f57453d2f17e09e4d4a70cf50c3ec5f8f31ce4d90b10b4944ec5794745c2bc739da1c24c46a8aea4a2a24a8a7ada4d4aa89a94f474385173dd2d)
(k 9 33 0x391992040e92145e9861b4658fb082628479261e6b188e9b618a4a8bf0d715e7b8214811246149a99e27c1f65e91a21c50c49447a7a568c90c308117a2baaaa6226c9a98508f6544382d19215e26c6185717e3244a94f30ab68415441d48920224a14f50c8791723a529350a256429d2d1f623e798f71da4bc2b45197e0fe6d8931514141864292a14a36c8d08733c3a4468a53144f4294c53842f52715a4647511a2fc498db2025344488b9da10abe8234691423153d2da1aeae8579ee33c2ba629c215e168c08c51c28287b94610a1461d5310af1b5510bd0c523e0b4c32544647089295a9683484497a4148710518a4949b23c214c954c0a54949a8710825648e8fb202414498c554c428e71c21b46789f0692f44a8891941284a8a192526a42c4949b11a29a76846aba13581076919604b4a5a2044ec8515d49c2bd3d2a21da6284046182345320a32c5f8619262087711e20a459351351a4af25a0415445f93e12a6485f9da18a59827cc326c2bc9a95519231415e459ee36c4fa9e09b3143685911a408464af19216834aba0e22f5250ed21d5909508a10a2ba5687f1024f46935c21442c8b92321e458458fe664578bf13e36c35c629860f7574acb4a11643861a660459072469e9472862fc8f8858c32ce54c8f9436455d2324bc999d510e18632d1154419322cb1a7a45d2d0c30e41d24ecc09712b27b8aea2621cbe87f15e4b49590f25e36c659da06baba9e84d53d3dc838db23e4bc0687f15e1d21c4c50d730c35c6292e1744683913e9289688393522e2cd270727984b88b186544be8ad3aa6f476a025282c9a517a0d4328410521164684d0da14a9689f0748a52144082911aa8875384d50a51ce3dc678529ae24a294870a54145791d04a384b1))))
(br 81
(br 113
(k 7 25 0x2f44f97a54c368e71620752f4ac8b125aba856a0a5549a8a12bc3d90b07d9052f4aa89e9624d48990e15e6d8c3913266226769273241da579aa24e29c428732aa604598fb20a4c499aba0ac99293a4a22641c4a85395e2f83ec7695e49c4b98a13e36c2bccf14e41c8599623a5c48286d98a42c9b14311636c409552ce63c9b8f710a2f42bd072361b63148f0af17c3147f10727c3149599617a4cd2f0bd254574d512f1ce7d9c20c52bcbf)
(br 106
(k 8 25 0x2ba10e6786ba4a1ae48c4989f17a26c798a54cc18a9d9b61ae658928d72b25f88f9191d21649a8cb1ae4dc3b89b142ce97529a1744dd5d1592143b9911d24d44ac93085464084bd3141d4498cf17a3a46b98105a645a109592a4dc4d9c249428481040ab23847f0cb2564644d8d74043145091f0fe62c4aa7a2765682b5812762549383910a4b4a530c22c8f8870f60bf314808a6a564643b9a115a0b44d93d1012946449e9c261862a4a19e2ba5f9253dd13057ae626c4f8f719e4ec32925322226568bf0f711a226568af104154e927a09f2fc628cb2b240449887294ed)
(br 141
(k 8 28 0xbd0ea5c4588852ce50c8092d2164e44b54d2462029d8e718151c4c52f1ee25e4d88720a21615e7b8871362252502b462a6226caf18651ced0f319e39c61a3a0c32625f8931b65dc1e65297747c738ed0bf5fca384da5e1ce6788757419e61a0e23a1da739f605ea8e678a523e26c418772ce55c9b9071262fc2729a8cf14b4dc9d883a5619e98883a3a23e7698618654d251660ed2bc4d92517e30ce71f6898474c30b24ac418f71315ac598f30cb294314fb2164bce1)
(br 125
(k 6 22 0x1011054cc96a6e3148386b94e18a9d8449ce19639c70a5e24c9e8bd0a547c1fcb308f0808fe5889524661c9a8ad2aa1d2808da29c3993d10227657d5d10a4b488a6e11ecd893356618ed)
(br 155
(k 8 20 0x17e39c79835d1f1ce3dc2548132426cdb1122843246b8a52c41ae1ccc91ce26c588a527a27d330af2ba14e919960ae2fc4f8b114a23c32a021ae57c35d1f21e4bc428af1662f45f98a0459962fc62aba8985384798a70828e578c5664589572328f93521e5f5590c526a8096d10121ec393d10f0d747d5d10f1ce4948394730e06d9b08911629c4d87f2fc4945295f13e0a28f90211f01c8790724a968385b11073143159b19d5648f8aca0226a96911544c3)
(k 9 37 0x166678af18a2f40ec6c45118a24e5e85397e41cc30c317a314998aa2242221d4c315e27c4694317a18a598bf0a1225950c519e15a5f89d9312f4829352d60a250ca7604155010820cf2723a96d2b6614ba9051122ccc38bf1ee36c9a96b10e29a80ab215a8e82147532417eb583a89527249c9a8bf0e9314c30f356425485a5a0989024e4c315a324468bd574314ba893a3e4d430d592022b283a660c33145f95d0314b123c428ad0c61ec649ae114ac92d14e2549a89232a186629352b250ced0ed20217430c7508a224458b10b12bc4695917a168410ed1928e85889c9b639c968ed22250c3199525e2bc5f90b1e620e568a11d229c3d8c912a4d84d443d0730c2049b25e42c116629b647464aaa062aa2619432be42c9396d0c36542f53311a1425792d26a17523cac94325a5891d0b13248f24639caf9432fe3dc8792f19e2fc368452fa6541b90b0c55549993519218a5088d5742042a8c53b42f42d0822b8618ad11a1648588b17c2bc4082e8f721620d351922f4870d72b64e44992f28615a4389b15e475050cf08f30c748f31124b443cbd0c5554469350c52542ea4789539c59c6b95e11eca90b0c519e7b93338442c8f94a17a2fc578c314a4047983da461ce56d3303d90f30d1f0a73dc2b68f9232666b8b395721e4ec9790752c898a593b11333c618678c356c44c7b3b439c6b93642c47c968e1272324d593b2be4bc4d90b1ee33c5553336c7354c4cc6289997a1da5f89b14a1626d8b308f22c650c91052b45e99612730c439131ae4f4332cd89a9332fe4bd592761b67691325a50c30d5b12723e5f86193b4f485aa617a7b81ce58aa61ce768db1ae27c598f75f42ba7bb021da39c6512f32d25))))))
(br 87
(br 106
(k 9 24 0x928649363b4508534ed4d46b8c30e20659da1d48b9376045f8c907230c7f09a88f89e415812546051917a2329684d9132aa9e95115f2aa32c9d92d14f3dca893324a1967691929414aaa93b24a4d430c9529a1448287518124c7182a99e12a5e846b2a6283f81898a6542687519e38c6d89b0a649408e2aa9a41476a4e24a654234c52fa4b42683926a3b4808452a23680753144d8aa24c4588b9ee684719016545ac52ac629ab48648751a4a5042404418f31363dc6d8cb1c635c149b10e22555113d3b49c8618a14b4a79052aa428a69753142089b1964289f10e1663d9050750c530c459421743143a85d2fa5e88f8712026c44a91a0415546d0411429a81eccf17e1fc5e8d212a168a686188b3143d8bd26e464be9a126a2345504591a64830c5f88a734ca94a0c3315250bd142294ce8c92aa1349aa5a1c647c47c4bd012845293724a4b4648bf3b55911727a21c4f8f31c61166c55118633c314290598e33144184d0c64b4438450ee45c5289f11e32c591551d4e1)
(br 113
(k 7 19 0x6785e9da39c6d84bcad2fc4b84792520a27c679620cf27c4154725e4cc2345310a6582fc8f1143b49b0cb11e33c414bd29c2142589b19eb38569255541c2299661da27c4692a1da2f51b26e49cac90709654c73925202468b11c223c6d89b3ec22c6793b0725544a8751ce3ec5992b11e2145392728422cba8b10e23b49c8b312e39c888bf1b626c9a9260e727a428832662c433c5e96d2aa23c99a0e494126738ea32cc5)
(br 141
(br 57
(k 8 19 0xc51922b45e883a3a39a1ce30c8e98a2a824cc53622b44a8ea2aa1f62a9cd29439c8fb2a13653847c5541433c5e90717ea7815b5345522cf711d0cb154529da11a23e528659623b44a87695a284538c54d40bf1551f13b3dc30d5b29e9285dcc31da14ea788e93965c5f8a89ce14eb3895a0a494315550cf17e404a8a0e1da9daea19224c5684999e29c5089514a1265e849986494850e119e53cda89514e39c23e52962232808a89353dc508c913649426ced4b42346784697e2f4798e119230d17)
(k 9 25 0x2ea3148e86287691e255010955f423ca38f725e26c58926186b088085a2fa3848ea2e2da528648c322e0c315cc52be26d5508f9175545556b0954746d16b1868286d815d17136464709513624149193126e11e2892b32d4f05720a0f68e86290a5f42a280aaa11c39c931061fc3189b232538468cf22232452937052a02aa8e107f66c545051364ac4990712f2564dc9c9ce7d853c98a2e928498498a52242aa6a0a5192a789a9da49423ca123a24a958f302b8c910e18c1689b10636c928cf44ce72c618a32ce10cf4ec56b0a1311d4648f31962944c50114f0b43cd1d15a5f85e811e5880eba8a526a284569251363252d058996112568c325a2763cd3514b60c4642253551c2949510133c24a9a94226c47c57cb12026485889514a5e8cb8cb09333ca788f08930c30d2517a2944d9da2be224851123d8a5262284808550d62547b9190ee26c59861a562fc12cba8fb1664149a92514a1d22c8e214739c8511e18645ccb0e720cc512d0974c46d91d19e25673882a6e2d6a38c8a5e26e9d867a9e11225e8e94f3ec39c898a73dc6c47d9961b6136738cf18676aa21d21dc4792f22e0b44d8b312a20c8f8f31ee2946597d29e36c4accf20a708762be0ea45c1a9052da29c618cf2b42b5511352c43891912526c808658710a71ec32cb13141fc2b45391a5e83b4c518618c6590524a1a42891917a45c30cad136428494ad1621252c4c51312146591e2022b4950bd19e53c8b85e8a27081643a90524a1c4c531222e44cbe885276af94730a3848c935085544a512b25e2f49d88ca9a41c51d551e62628091d117654474bf117494404ed14736c314988ed24a45ce70c51314d482861a3a41c3cce71c22b68b81448d1fccf5d42943dcbd17730c5885e94e45c4d901192494678ed4b449))
(k 9 30 0x10a116314618f30f6494bd0bd2b41ed0110e3ec4d8809121e64686294236c12629cc30c34cc1f89b1623b466c8b99e0e141c47c8795f30cc50c549453c41d3d0c933c5e9831da4ece711f0c35ac67a5a20e2c4bf0931ce2c43b92d2e65549291f17e978459070c64ecf707699e2c4528c31426d857cc305d35cad8db0b126cf305094e27a588ed2aa8887993b0fe5e8bf0da51ca58731ee4149985939c56889849c4b47cc30c324e5fc7994721e20c6bab61122c48292f0708ba798bf0da1645687613b2b4690458d24a8588929071d4568d725e3582590e1ae41c8887f20a498628458f307f2b4751da0d4315250a71b44390510524c418450b23dc7b14b2764684589326c2f4739f60c530c2387f1364b46b9422a2284db23d5301cca530c3f88d0c636c7b88708532425e6d92e14c4f89293613e4bcb30c34b414a618e21d2bf86192a10730ca116220e4bc7b8b32b4888928c316622c4d97e18a4b4588b315a2fcd70c523e4cca39231623b44a8631ee12c4f83d8c91da1d48289513e4b44952f39c618ad20e5e86d8628f6368929051f62b23841fc768ad4949d8e9222164c317d35c22cf70c526c494db23d3707089298a30c3f935085324508db04d455754b10954b42c435ca5192155510a11172c49f05525a7687696114e2c28b90f0c921e978951421925885b45521e164538c34e430cc5135384958349ae39843cc523c1b62b87693e32415c828872242c8589ae1627085092a2b46d4dccb))))
(k 8 28 0x17e354a51621d49982942993b494d723a22e898931173b4214c910e384678438929ae45c4d95a39c7182289b36c32c32c5298a2f420ce111d35c32d1f0932fc32c8f1c65385e93e17a29c7191713e598628ad14e6947096b16245c7691316639c6784f8d72fc5e89335c538ad0e61c44686d9c23241f8f305717c4391f1622fc598cf0cf46c27d131ceae8709c617a2b45f91d23639c588e310e36823cdb1664d88b8f311a33ccb0c51962f423ca71261626d8659aa27c384cf09f08135cbf5148b))))))
(br 66
(br 93
(br 123
(k 9 30 0xcf2844b97225a5686927611c738e31661ec2e4870b92ac9891308c9725785789a15e628e911226c14cbd04d29411423c4d9722f4438508b617a354e111231446d231ce10233c579560ae2ace30371c650d2f07095a1f8579662364bc89abe11a11450a0215e26c1f8b322652a2e14a232234798569c220c49a2e2ac2e4db2a214293841a6235c6285347c1460e25288a071114db18a2245f08babe3549590723a5cc578299ce48c4b8ab1c64f85292f0db077224529c21c242cc727a1c246840936246236528813a421c950a528425ccb08f15e6b836ce11ce628a188715625c8d92b2624bc4bcaa98a4749d8af18539c4c52325a232639172e4a70a111242c5286523a38c8c8d71722164d88d0d531414a2e58d2be708bc91364c47c810ab27c2845e4ab33c3842ac9597238cc593b2c247ca98a72b22aa8e853a62276628aaafa15e57c8fa7a2be2d6a0a4e18aa6853a0aa884383891f14e53c3a88d18a5c8d51c227c27c9b09b11a1d4558e11ce27ca55742841c226c3892e1946b84b98a2546787b08e24c5f15329c3849f06619e55a8a17a284388558c50ea5c86b0be174898d719e27c1022593620c4a91e2b62b6af88f2564ec5395322e918558bba3e1ecaf9130bd21c679311922cc4a8a104b27c4985f2460be20ca50cf39c8e86a9aeab91604b9365286b12f2f42f4b32a62ac2f48f02a1b4538830a710463863a764c46d84095a14a5086a98a27a579590a789f4c51d09895e648578d533ced)
(br 141
(k 8 23 0x2e44782e48f30c9691d14a1fd070cf39c22d7f14549433c529da4ec98850c7f36e4ec858a199e8b81922949339c448cb0ee38ca390b2764b48088f15545d2f0c29ce18a8b94e22629c98a3e0ad47c6291738445a8a55c95867a4a172968cf9aa314aa94d25e4ec7691d22e23a44ccb26215a7089b1c6a787088b93629c768cf0e730c5285ca0e1aa38483a3e262808958a8a5e22e8088ba9e38c83a3a14141c24cc319e3b48ba8e23e106a3a2628639c989191669d92e0a547c5dc969f659c3ecc52761d27697d1ce2a2116bb8e755447c898cb1aa48c9d91d25e33d4711f2aa314739862aa8281acc51723ed070e728e41d19052a5a5384b55f4944bc9693b15f4047090745caf14f061ab64654514f47c718ed0ed42c5e53111940433d1d14f1d297829cb91869d88ca2622e3ec7685c94e628718ab384c7)
(br 87
(k 8 27 0xc92ac0ca4e29c2ac8d20a554969511364658314e14c2f85d0f654caa8c90b262941564288928d2156388284ab254748928c520a3cc2ac8f2aa5e8768c91241a4ad04495a314e111924e075495591d226c7095105324c36c3b07b45c4449298a22e9786b91e25e7d862862a4a838495190e2968938e12765848ca0a20a554c293b1c229c8b9e65c84bd5f1362545e8e120a31479a3a32c14741c97817cc539c47ab24c42b8559723b45386311f36c658e115a21ce30891b62848c88d1c23cc7694a1921ae22c23cdb1273cc918211c20c6828e32e445ca50c95345e8ed186254d5)
(br 69
(k 9 28 0x9b1ce41c51cc319e20e5c8b31230cf41c5f107172238ad14a14736c838c312645c7387b08e6b86784d8be3b84f8b315a384528d715639c8b90e0891424f88f29c33c51d1720e22ea08aaabe26235c67a7a1c2898afa0a1ae3cc7194754c2944f9ce4b82248f1422ac224b91aa384568ad94331450cdb0e738c54d1305155b23cc30e129423ca184b99e6b8a2a3a938508b92aa4146b8e10b931444d9309f65449ce32628f856c9b08139c8993b2a62ac30ccf0c638c20c7da861c68c90b0c331410e4d8ee136538538e738429c508c51862e4898b306e26c358771f68b86587099e6b83a8539c218a5583893e1c23480f93647849cdb2724c46588f1861c4678e11f638c898d713e8f85c8c532a23c5289b2a61aaac844a4e4c42e4e10c510e1b67087113639c678c31f622e7989889b1e641d4709b3b54504fa8a3546343dab2ae26ca51861024793108e5347691f0b93842e426ca53a4328539563ec30a5c9432467985299614e2ac4791222243ce70c51c24f8950d710f1aea28872f42acc90c923e27ce30711721ae8785c94a6a85c8b333c1022948e95a3cc558d51c682aa214e1664b8bd1c2254568a51361024f84b89f136b084f8cf1e65580fd8b0ec35c678a754c21c2054508312e3ecb914e3244f96107133c5f0c91ce27ce309f0b9294678c915645cd558c284a98d514a23e4f8cf14e39c23a5c8d535d2d)
(k 8 25 0xdb0fb28c8990713e1f63249b19e888cb1d2164a68cf0f61d4d71862aa20826d331c45586b8c91c22890113327653453b0a15d2e428d3d15633c5989f29a6a83897a195554890d5172ac90506d9021b65c88920230cad2821ce7681c45f0f61d48295513620c468e10c6164448c90ba52845ca525e2b4508a71561864795311735c10230ca747c2e4384e714e718a299e0d7284a086795f2e4c18c30f62be1369295a29c47c32cad17214a5593124685845ca509f494809711252b4a388f38a535191191727486194f2625743a9b52764746b8872023b4b497a0c35144084db6a2e426887202114769921125148c88c9724c4e131c35c26c5994a2e46783497a12a649aa07d98e528ad0c70c70c4438751d25c85699e36c01a8b8c72f4474ed1922542e4769aa28a45c0c54723e5e49e9312766185c88112f3ec618510ca1125e8e90a7284204ad192254768638a528aa98528ed35429c7691723c1f43d2d)))))
(br 99
(br 123
(k 8 25 0x33c6d817a9790519e5c89795a9289313e2cc5584955f30e27c469952c63a424d193121ce2ac9ba26324af04d8c5b2a299ae0b919629a6225e0752e46b87b2c6298b311a27c558d5192a0850cb94ec2e5450a1af25282cc9892f27a929452762ad0b09b1728ea7a4094a20c149952ee58ca29890ad1665089f19214a514890ae1562e459abe1261aa4d8a50f62cc558ea1561d50b1434ec48cc515f2325782e4558b310692822996325590c50cb1151d45c3a414c838812fa5346789f23a415332721368d8d511a294559c22762bc528528c53842890513b2f448c93272404179190c51124f83849320c1fcad17345c2e4a1070b0e85842ca51c22f4418a12aca704f93129453caf10e1968e8d51d2324ed)
(br 141
(k 8 19 0x20226c4693125e15556c8098a22e8586d8e3494a089c90b0754945394a18a8f8af8a51554c49d8e328e57892a262626185348908930d1911d2264eca093113b38c1d253a3230c47d0b10b262978a19f6216678a191a0e223a5c98a128648a518a39c558cf10e47c5e8e911d2bc42cc33b453c9d8a511f42c98830cc946451c830c90a542d01052a864689893b2bc225130838af13c9892f47414e5c8cf23a28e768ab11d4047d925226204c56ac494509310a72e453caaa8646433cc30cb42c5e5050ab1422723249194131246492979294324c351450c7d93114e30d1d14344c7f0a398a47c5588321638ce1)
(br 87
(k 9 30 0x47cbcab233c1fd9509f12619e65492912106285171566283fa8224a1568ba3220e24c8d09f196af89332e1c5330a235cb18872822f48cb524ec57c1452511e2f4ca827cc544446865ae623e828cba0e7d85647f11422635cb93a43146794e19628e2990125e1f68385088a5d4539054744745e9953b43b48c91123a32c828d51f63487691d1725688c9860a1314928b92462ac658284c545c978ad08a3ec618ed4c40fe494769191aa6544f49b57c5e8a7262c486a94a1594cc9d95b28e4649892d29a172518999313a49c905196354528c3156708569252b241c5c8969424144e555156035abe8091724a30c5c8c64ec8996b0ed28c6783a91a202528809264c4c90fb0fb4749e8c322e2f4a09950d21447692f0a13a44bd3119b0a2504229851c4224e113d2e41d4c90ed294314649af17a5fca78bfa6e2b25cc8cb324bc315312fa276bc88fa82112388ad0c5144a69691d22225c8a6a7a30a6b91749426c618ed3541251d5592c24e4979474145a48e8e940527)
(k 9 25 0x45c75142224599792022aca09951853a49e94520a14a09b114b91561063f8ed09b2cd250ed1726282e4e92f438c106ada4a2869e852a1e27a3155f0ad3a449d1f0e9404fb0a51da36cac8451566a8528769012b4598d517a658718db0bd4046789f18a505070b91122ac648bd21627c508ad13641cc31430c90d212c8294707648cb91ce19e618ed19615a4f8d512629849c859591aa6194f044a2e2846b973494ad8af8a1a4a6789320239c2e6929c611a9183a90620253c8f8c319233c38911246234fb0569122cc6a88d0e2204ed07d9722ac7694720227cc50b31862b4528930a114a8b8569433b4808769d23543b43a97a17230c928559da5ac738a532445c56a320bd14c7698a3f8528a197224c4189f1422166483a99e17a2854d20a47414c4bd0b23e928ac9f628e5fcaa93b23a44c39c47a4e718324bd14206926c5290b24e3ec8c95a8088982f4678a65c8b331430c5691d14723a529da99aea17a294619c208935c9d9311423a48f8b90afa4a4bca78e728647db514f38c8e8288559250d23550b5e424c558bd14a3187190b1c414a27d0b50447c8598624a2e44d94119223e618a10ae1d445c928a2b164bc2b5a142c2e4e30b915a26c7189a4744c48e9470a54eca794d2be5048fa86e485c9f614218c47cc323a6780954320e464a996b29a21caf8c91d2808404418e9224408619927682ac3b9963a4228cf102504618b9146354e111713e24c29450c5597a47c0e8ad29c5088719e57c76853a3a5046184d91721e27c498478a330c8089d9da38c5987699611115ca70c32ac62d2342c47c478cb29a114a08cf186354e11013edab0b932a57c14cafa3a3ec389410d74f453da931619e9886ba1613642d590e324a9d88390b30c224659c227630ced4cd2d))))
(br 81
(br 92
(k 8 30 0xca6b93b5fc9195f0d646c798c30930c61ec891564bc0c66b95e286878c78f739c30cbd1660721c2224d72b249c4d8bd29c43c798b342cbfa864987b35c899411f622c9191d24e2848791f16639c5587b88b24a224c915e17a978bda22116798458bd5648584389325a6185391f1668d8ea17a2ac216928a71f636c2f87715e3a98520a5e44488b38c42c7b87b0da26c648830ee13335c6d91f1d4598459e638cd50989ee0a53552715631e2acbd1861ee8588ea1e47c4ec35cf744c4448f8459aa71a7a12612642c6d9aa1267087b1f60e46492523a4bc44c478c341c1eca708f2f457c971252bc4bd1b1c62ac38c559ee2ccc5)
(k 9 39 0x1f6838a7051cc3224af25e3dc15620487a3a4c4294e932c47cf302b4c3204629ae0a74c537087a625e8768449867386288133c32c6d8cf0c523c0a2628fe18a4b895106057a6e5449985f12a618ed25e584858cf1261949687327c30d0f0893dc47cf31ce5f48088714e2345eab20ac99e2ac8587b1b6448fb0be064468a713623a658e717a4c4e30ab19e4dc478fb2aa43c6b8631e639c6d83b21621c4d92d1d207f2565843144983d8731441d92d1543151b15618c890893cc4aced21626c35c9521e0648e9864c4a190114e2345eb2a0cf204b30a535423c8e8c50ee3ec1d88d1b638c3f8cb0c524e0e49d94729a6190725e20c879050c61fd5911a3cc0aeac99e32c3ed1d0db38caf12725c33ce70ac99e7b8658c321c0c62accf61407b314af15643c7385799e988679ae0c319e2047b8e35643f8cb29c2bca693d0ba1548ea021864d87ba162be56829cc34b42ac61a3619ea186a8898cb21c8589b26e474b328449c618e720258430c928ab44c6782ccc50a1164738ed0b34045e81545798633c7389b3321cc4ac292021dac18a997a5041906a91a2f4618620618aa628e716624c3f8872fa2545156441c8f8fb0b230d1b07307f26c508b315a71826c551563a48c8cb1261aca88ad12a40839d3723632c5585793e2044b90f19e1da574659ee38d3113312d2629b85690239c808ae9aa262599ae17a155125011132aa628b310e35c314c3031a02568769420c5124590ad2051d08b18649c998ed11b3ec2f8315950ea414a192d27643c979011e63dc6da6e20246ce706d95e3b4878732763ccda8f70c615e678e754c2bc9b13735c3b4ad1c64481647510b22449911089664be8d508b4042294a6480732244b8a72723ccc31d24c4a18ab216a99050894dc13e5789324e44c478e7156718310c53dc41d1b08a18a41c98943196254a09160c51864491311e43c739f62944697d1aa2f4e1))
(br 87
(br 92
(k 8 27 0x1251ec31411a9299e36c6a95520a4dc1b6679ae508bd07399e45cb307b50420e8b95624a2ac870d72b49682286a8a64788b9121e639c3151726c41c67862a2e23c4d91925a354448bd1e62fe1ac8b9ae4146d9260c519e299c62aa1149591b11e36d1f0d50d524c6b9311d21eca092527623c558b32461262be599e61266286ba2e27a5ac9895911241c3541b93131418cf32360c68e89284224e26855a0a2d68b8e125a6791612d24e678c51d221c7b92311e1344bd5509b12d3a48891d236738c29e64142aa49cf31d26b8679422b2928db29c2a29795523658ca9883444e71d25044cd2512b4dc708998cf41c879271255f45551f08e99e5558520a2a239cc922e1ce33cbc8a14b4545230cf36c5d492955192ad84ec44d33444d70d723cfb)
(br 100
(k 8 22 0x1ee0ed26c224931ccda89715a19624a3998525a26276942136318b091a12657d7d0c50c5154288b218a18a26d3720a47c7692d19e24832caf8e63486289b47454d1915949c33c3b4b589ba2624c7498a4b48289290749c49c690cf3dc30cf30c3464224db0cb18c4d9560ae24ca515932a35c738db1166642a8ad1d22947991d2aa80a3a4bc96937282494c585f10644c112a09551064b41514acc552d950894ec17a7393623aa78418cb1369888c95a18c164348fe155404628e924a164498baafa5846d9112343dca50768c557ca146c5ac8790726e18aa787f25e47c14c164934ccd89172825f4228ed222084288a525a414d5)
(k 9 35 0x1010933149b8a724a2a6618389961966d8209da254968aa9c25648e836c691963b4ad04197a3844b901126314d709374439c26cf725e1cc7688f21e11723a564708fb2f430cab1d41163b4bd13c1d47709b14e3d83a94f2664f47491f21e2f44d92f1ee23c9311d4044049508f9c246cad92b3cc30c8094a156658618cb14a4f86586297a404878659ee29c938f31264184986924e2944f95a13e49c529b61370e63eca691d1065e89335c890958559f638427c9309328e458692245382022587d93e4748908913e49c3309f3b4202448ae23a20e7092618c38441cfb2acbd22236c4388d2627182ac5292f0c346c96ab2294aa85d0420941d91b30a4b441a4a1fc8920244414a448529c21142387f0c66588c8d221c2aa6292629c384950c323c30cf313735c6d85111a0e2568b21833362f47b87b362614654979260c3314ca8a745c314950bd20c4bd010fb1a48785e95a1869388e9ae4488d1b6b08294bd18a584b3025646c9c92f5349285128e1748e98a4487f25a4145381642e98a4a85447d912584385a932a39c839592024f4928a5a260d23f9c62729886291b2f40933148914e21c458bd24a1fc9889f1cc38c6308949c4699e08329c30ced1ae5e4c2959126134999511c633d7d0a50e26a8474cb24a44c0fe659aa156ca93b15949c15d5320e2b2799551ce20e618a70ed1869b84691e4c43dc5346a9da23c4493646c116939c61aa6b811e928ea0ea3999b30a0ec7d92b1064bc1d4ab12b33c8d88da3a1da7b822cab38c6b84691d0ea738950388755347b8950ba03c398ed0659569291d27c2343b5611561ec250daa368082542aab20caaaa618e31041548b1ae45c1d53d354c50cb11d3b4a51594b4a1)))
(k 8 21 0xd729c658450748d2528798ab2e44a8658932b439cc50cb1c4294a11c622e6a8294cb1ae6484985acad14c5599e14a25655a8227c499ae17c7188f23627c3891322e254568a11923146589b10e598204c515a224a08d519e324db06a9562b45e8c919e7684087094e2b42b8d514a18a558478c515663ca79720f632c598a738c35ccf06b97a4f8658f317735d1f20224c5387b35c658c9236354628e30bd39c2943f13e36c36cab0e733c3b4678cb1663257d0a70cf2e4224bd3857504089335c294c915646c2b4e30e2314838d508127c294db08911a658cf5448b)))))
(br 105
(br 88
(k 8 22 0x4a91b5e54517a444a79ad33a44cd88651f627c41c1fc6791130c46d4f10750c33c8b0c31c443c8b94310627d450c55747b20e5647115627c5088918642c27c752363dcb89314945142548d8811c650c458f61428883d8ca384988889f65d83d92521e2fc4396b22e42c7ba5e2f22f288969145564b895109a28a9699d17b5748d8a2ada24c9888a22e828889da29c1368b87b90e23645caf0ed22e718928af2ac2864bc83a8a474579052ea388929ae24a888979173ec27c7184fa6e4587d9c2658495310928a65d4b909718c0e25c8890aa1d4871254ec24a4da0a22e8e8458b93845785788b30c3dcb595d14e45c4953105341485911126ca8358c32624a89b8b909a32c409110af5d4a107f1862465f8af35cf3)
(k 9 41 0x4798a1c43dcb92223cc348872ec97846aa242cb896326e38c1084b0b226c41d2b08d33c8e90108f1d4ab0bb43c11e618a61746b86193e1567685d926156658224310e21d48092d0a24443487b1e6114af18125430c4d8870d242c808f71ae254e904695e38c6787493e32c4a97e0f322e5c86297e1ec9290115e23c498ed19e13624cc312b2ac4f9aa1d25144089b172404348e31b67d85d8812ea33c6193520a6242e90b19624c4f8ab3842bc23c6290121633c6b9865f4224fb08a1ec3ece12221865581149b1568b83cc890f6494389163b4224cb0e10fb4943a8e328e4bc32ced15e5f4398ab0f64449f09b354224930a25e84482988118644483829936474db0e94b43984799e45c7684495627c4987490e35c36c4995e4042882120a1744a8cb29c1740cb27c5d0c62ec7ba2e034a982e9c64ec858c308913e7982ea0e36c49832c748ba40856480a6e2ec30cf31c62548d8c514c2eccf04b9e6134b915627a40424d071ee32c444ed0b943c27cbd08998a514cf07f13e6b892893116798e21762bc5e89da361865c8931563a86785c92e19e3b83b10720c5e8690af1cc4044b8fe32c7182295613533c811260db2bc9293612525c61aaa19e0fe5da8a0fb2e50f1133dc1fc619ae1ae2bc9f0770d727c2e4cf22c4a8f604a8c324a2f4755641d8cf1314f43a48da8a15e2a8618e328a2f44d8450aa3487310f32c5544583aa4a3ec5d9721ee08a96875134186968a72fa2043f85e9ee6b82a8bb22420e2bcb495527a26cbb0b92f449c8311135c8789f19646c6798a0c52d64bc83879a7a2e4bd0f736cbc8cf1f638c2f4ed12a29d4309d976314314bd0bb48c558af1f63b48da0227630c9323ca1))
(br 93
(br 123
(k 9 32 0x62925234451c619458865a8a4c423c2262289b09b3cc258979464ec9692b08d08a3883922e928e92e41565c88d1a40d29289b2b449ca2a0a4d40825c81362294f0c613496972409aa0cf2e45690e1262bc4485890e5e8678a292d17e4f8d50811144384d95a2f85ca3a1aa6483d88f11217a438478c909227c468e918a2ac8b9721926586d9052b421c73a6a5382c48118a15c478d523a54c5e8629462244d94724624cd70810a6134a888928a5b49a905192a08408ad38432429c9b1ae5049509b0c56349388dafa38c51d1310e0c94e56d32a2e44b4d526a4747087488f1b6314658e11ae35427cbd06293e4685c871192384cf0b121c35c955143846b8b9136568092579120e2354538f30b2104248e92e4708708d5196568568e928a504708cf1963544397a1921aa5c8e132a29cc490512a468b596212a2244d9aea88204711ce27c9a9050a21d42489291a2248998927211e5f8bd1ae3a44984090e32c6484d8cb2c43d8544b917a314d50929725685586a95a6249c8b119e70aba928d528e4d42e8c91e636c1387b0ae17e33c6486617c6290b29e11c418771ce17e15a3b88f2ac674198e723a33c870e124c21c2f94e2545e84a9ae18a0becd9421a465aae458508cb15e4ac27d1319e28c74846a4e474559530bd21c4a8c926a354ed)
(br 141
(k 9 28 0x2e4928254cf14624cc311729c10e8ea9e19e9d89d91e186988589da1864749793610e8985c94f2fc30c7d9c221ccb1c63147491921640495865a8e49424ccf0fb23c41c530b94bc22892a2620e8f87d9c222e2fd311da14e618988538f63cc3eca328e3b457cc339c2e42e5432563b48f8930e74c42291312a414809423f9b714115b2aa50d351454ac9291922e38c45d3b0a70e733d4706797238c5f05c94e628538ab28e2846912b4bc186739da1868085ca1617e51d1f11f22e17273a6220e51d131351aa314e155c22c2aca797220e354c314745c808a79134ec33ce71174bc2c4bf0871562b4738be23a30ced0c54c430c5f94e2024749891329e3b49b05690e324cb0a89f633c8991f3849716d1355a4838d52fa48c82850a4a4ac51d1d25a4649d89d9ce246ca89693516270841d4112553c8b92d1da38c9d8e708f9165fc5e95b1d25f4b394f1415547692b18a2c4828a722ea3b0214f5b48e9351c2978709174c426a8f88fa264ecb687d95b25a9886aace2ee5b5070aaa5ea786a9daa889581dd1f30c51d0725e44ca78a893127253cfb2b633c8b862a0226a7688391f4944bc739c60f655892892972254d558caf)
(br 87
(k 8 26 0x494aca2241ca1092142aa8f33cc8b9550d621c8e8ac9732621ac43a4a35c564db0592fc9683891212536c8f2e4186628ba17230cad1963847485c8f33241ae5c8391da324ac9011263857d09a97223c4ac8d1920e4769952b2494618969c2404629aa1c20e123c892f447c23cab1c24ac658c91aa8285590525a1441f86310e27c4992f1ce2fc678491ae32c568891aa4a841cb926a4742e5110ea4149c85d1963b4b111111e28e8392f26620e6a85314e20e738929f63b4e3)
(br 69
(k 9 31 0x568839723ec79871a3e2c45f85691f50c41c9595520a66cb09011aa50c5fb86384204839ae1da2c4cb19d32429cbd0b91aa678e71451aa748718ab1ce23c8392a10758450cf3196102464d517a3247486a92a28a58a1e6286b08247c7d9310be2248e9431ce3cc538871261747098920a186354438e12b44d47996233a6486a97a23e6585592a1866b84a9d2ab8ca9551624d46594f22635d1106194222e4f89e90e1ae5f8950b918a5385f95a13e58855a321e63485f93610e708889ce0e217c7386912a35c438d51c26786b8e30bf0bf29c4fafe1ec798c622e33c7d90714e1126284497a38c738830a2254224c90f312a32c8d0b9136588588d515a474988c31c21ec799560e22b4658f323a38c9a90513639c4a923156508fe17f41c3cd610f6172568328ae0fe20ea291e192b48c51da414204b09960ca314e9082942314474892fa4d4468c91da2c53912a15a324d543dab06596238c748c918a224509310d209733c6d8d717e47c568e91e65c88b8e315a33ce104f8f30a13a43d9721426b8950bf2b433cab0bf19641ce355c17e5c8ab354384e70811562848284714f114898ed0d23544993b1ce4c4448c912a2f8ab8c522e4447086b19e13e748ad0c635c8587f0f6618838d71e6102739531c64d8838d50761945888b84fb4e18a8383b2e4354ab1071aa6799520a3cc3cd1f1071ae1dc538f623e33c7389b1132fd531171ce10e50cbf38c3549549d6309314e27c4a8891622852d)
(k 9 26 0x6189794e2fc8b85592a3b4254d518a39c829130bf26c7d8538e31da33c738fb17d27127384aa8679170c341c5cc531ce3ec7689389f29c498938cf47433d1305f13e4d88e9271aa33c8fa5e13e3b45397e24e39ce173ca283883da0e2b4748f31da12661861a1613e6287da2615a708cb09f11a6aaae08313c4a89b0bd29cd708397215aaa8569c22e43117e9a84105c8bf2b51d0b929c355590b20ad10c892da0d50c45f84b10e26c65070862828408aa9aa1d470b2a186a281143a9726282e4d51c64f42293520a2fc99a820620626285d14632c32c9b10e6246a90528246821c891865e8449d21720c44699219e1126192a1111c2174659314d4c48870e226a6189528a588748b13b5510b90d530c8b99524a1869d8a1a621726b87d9c208104d1262788591e5689f04a0e48093d1623b43859519216244885a4a2f45087190b2540d13509f35431029cb922e4ec6a89315638c5e89a9c2e79b71924c44aa321310d530c718e123a35c73b9e1d4189b712a4d82841aa1e25443c5d10f354d89255152d)))))
(br 81
(br 69
(k 9 28 0x4b48094317e26e0da0e18a38c2f30624c1f87099e1dc57ce71da18a2e473a8e13e2e4b10e721c858a394e15535c8394113e21cd38cf2be11ec586ba2642c718552d62351f0e72be35c33cbf14e354468ad0b11ae475070bd28435cb90db0511e66b8ab1c61264391b14e41c47a3e3f8898e710717e2a68f90b1da2c4c30b93ec39cdb0bf29c2fc5f19535426ce30d738430c5f89f11a1045e91d1622ac6a85f1c26787390e9386189f19613e7686b8fe474808c597242c588e105f8e1196478bd33c17e61ad619ebe85c9aa0425ace31350ae1aa6b8fb24a38c588b94dc0ae6788f26e47c588ed2d68d85f94e142324588a713e38c469191c27385c8b111a33cce8a721c44c4c53717247c9191b0c339c8e88d216aaaae1ae2e47986492d0e22845c8bd15a4446a89310209c4390b30c2f4fb1621aa7686594e186678769ce878a38568932fc3885f23a18a7089b28229c238951da2f44687b14238c2e4408a12ac6746a8512024b44d8ab0ee384508ad0f624c8e9b617a438e715f1ce5881043f8ea3144483a90e254468e72023b4c915f32c1126b99e7b8c91869a93d2023b44d8450c9234405551054ac234751374943d8224571da46c538fb1ee2344998a112555410c918a678d70739125f8588c32f4494628bf2c2144449d223c3b43148d2543245f89320e2844789f13635c5e8711965685890119e3144994117e71811a8d9071e64e4b13842ac4b4db0762fcb90b9354af)
(br 123
(k 8 24 0x2e4c90c94ccac89b0c92fc8e8ab07111a5e85f9251361c4448b12b42f5050a707b35ca11610a71722b4c923a26c929b60c90d72e45317e2a8558d723a6582fcb91252f4650589ae1965792713e38c29cbf15639d3509f1354948f89315617a5f95344c3249507515119d1d44a8bd196299aa17a7084ccb912535c564b117a32c5f8af156384c508d8d514ca999e1724945e8c95042bc8e858897a3a4e5350af49420c4b15349c3245f25a21c564bd136354ed)
(br 141
(k 7 22 0x2c425cfb1374ed5112f4046a8c521656c39d470e718a7695f08f33cab8a38cf17e5545c93744c92838d1319636c76a3e4c52f2724d4a590b2a656ca198712e574af9572262fc8f8679ceb68bc93728651c7da0e11f2f24dc73a263eca389b2ee5448596d50432ce12c4bf47c47d3728e5dc9310266c28889962678d52224b4768bd0e2284808b921629c42ca9a620fe31867a3a4ec2c4494ed39cc3)
(k 9 31 0x1862c44d88f17e2e4404aa9aa5045e88f90b08f986585591c633ca188d0d71f60628f8e31421c6498cf11a2983ed7519623d011110b123e2e438ccf5d47508d0e221c4f8ad15643c678b123a32cbd0ad0bd2e4478ab26e5f8408ad354550751ae538172162a89ae2a2398390be3553511e1ec498a711a21c4d8ab17e2f465061a6a0a66a8871263a43a8cf093324554bd32a2344c4b11141d41c41862e4888ea23c2e45316238c284bd1544e4bf5d46a93508a2345398a0c32b22a88e95a50c718d511a204162189193845d49b17e21ca08a74143144486511e38c4d8711c21865092a0cf41c8f8e727635c9793128613135c531275844f4cb05338c224bf0a29286485505530c47c9790f19e29c4788d3144a8bd1427684d53709a9ae589590e926e4449e9552324bca192554c5e90b0589ae4d839c9b4c461d1d09b30e7185885ea66708298c59ae3245f91f08930c1d4a715543c51d0b0551ae29c1a90f10ea997217e15a5e8cf1963284d8719726a82ac9b992474988a728626e318710ca23c6a9191c626c954b421cab16224c891061264a89c9da18688858858956284cf0b11ec2c26192312695867a5e26c33c8d0ed2c2284cb0cf186be8659d20a71ccf30a136c2c4d70931d25f839cb12f4a08448ed0ab2c42491d11f414aa85311a5f45e99211e39c469f616230c2ea44956708538899924047d9251425682a8c906a114ac8bf18a5c84f4a70a227258858a4a25a568619ce35c5e89a972266cd8bf09b26a8084692a11e4ec7491128e1c48091312a1445892f13e26c5e8b911a1ec6b8a7314604324e72260a26b8ad0c366c39d2d156142478e10ad2f45c9f625ea0a6e1ce142768a717a1da6289315a18a7d9410e72e49284497e71876875354af))))
(br 87
(br 80
(k 8 27 0x6191b1613145688f09732c36cf749c839712c64ec318b121e474738f325e324a38ed0c34447b8db044a3e26c2ad0725e23c878f332c2ac618e74ad5913718626e9a91d1da808445590ea5c81d9ae0b9186224808a72da2541d8570ea3b42e511564cd90510146c564619e623a2e8ad33c1723b43a98a20cbe96b2a641c41cd70e632432d1b0cb23c2c23d88f23622c5c9560b9234588890e620ca70cb3dc2ac8d91333c175270cf2b427ce90ab1ce7983a83a91e3a47991b20a5f43191d15a1ccc345c2b44cccb1563ec5385d0ea23ce309a8aa1d41169a8c62ac1d4951c633c478589724952d)
(br 88
(k 8 23 0x24a254678311c631413e718619562da6288991218a8d844a4a6583daa6192474b907b2da3ec988ed23a35cbd13524a4ecb49592fa4c446c950659da1149d95618a255072a62e5810cf18a0f66b8e31da29c6183307132c22e899f63243145c8db23418a2225c5591b1062b2928e224c9e8e11360e49583517a4747684514e26867b2a2560a24f8d72a643c498c94142624947112a35c468b93cc22e494712b22243145c8b6a6a4b507302654709310934145387992a3b4e707b07b46cbc93707b30c2e426c7b0d6398bc8ba1ae229191790c414c8915638c75)
(k 9 31 0x1351aa3dc4786d85e9c63cd5513339c1d5590bf45c1d4fb06924c4d4cf0694b43dc538930ea6b867a3a30c1a5011963b41542487507f05924c538cf1cc4045708b1552b4d50ac8825c82b53549c46d190754b41aa9a8420921d4809da0ad1d4bd1566485686aa224d4da9192f21c47685fa7a4b4aca4a1ce564808931592fc8e8ed12536c6b8cb26c2f49a8d709a5e4a89950765644984d4b909a6a8cb1860e4e109a89a992568752f20b42b8ab1c63b4ca8e11aa494510cf0d535c24cc319629c5e85686489a2f43f8a2192d09790ae26c478ab1c60e50513d2464441c8ed2a22ac5f87514e4a8104b90223ec109011ae354678bf0ba24c65832c9f1c622e558cf2b21ec9185d1261347102097224c6b8bf0ba3a82e51724a4d48085d19635c5f89329c618249da1d2708254711448298a0aa2d632c2e9472b22e44798a10e5f8b684224c7081547b84f10e36c2988d23c7085d1723a823cbd17e21c6183919e24c658478ba3a52d01749297a3a94e3063a4478693b48e93720e48c8d8e728e24cc51d25548e90f0d21741a55f27621c678d717e504968a70ea3cd350d70d711e798e141426d010571d21548e88d14e24c174411e64b414c731392ac8087517264870838d8132c9507099e32c6484997e0745e83998641427c470c323c2fc7f07f29c1749507512e1088d8e340425c712b489)))
(k 7 25 0x23d2535c35cc922632c35d1d0c90a44685386b97a2349b28e17a9d92f0d724c718d50b927c29cab0afb2e5548e94f27624c97865a2e6b44796b2260e655846ab29986485598a7386485350426c739da24a2c4db0494b914c898290f624ca794111e2ac5691d1da54c97839a36354cf0e90ad2e48705338417c2ba62cd727c4d89509f2842b48f0ae0fc2b4b114e13e7184da3621c21cdb1ce11e5585c8a71ae8f85c8d511e678538ad32c8b)))))))))
(br 150
(br 78
(br 99
(br 72
(br 141
(k 8 24 0x67a4a3550b0d14649a89b9a61aa38869a2e2624d86895a1a27d85793207b5146a8a625e3025791f51c09b604650a6282929492da654a28928aa4d4b90872761f626ca320e36c4eccf30c26c888d51194c4579d21864eca7b223023dc838e3286172a28a19b63a49a885a5e232578749a647d9b13111e19e858550e245cb692f23e0c6a78fb1a226c57cb68a635442cc361c5748899128e66c574e928236c678af3864bc51a4e052a32b89411763a4a19171c670838d4b13147c264bf1f622e5d85998629c2bcdb14b33c47c938bf22e8585c89b24e514e90d11c636c679c219e2fc4c54f1863846db0e29e97ac6071232529113122b4748a28aa53501)
(br 81
(k 8 27 0x41c57ca693b2b239c0d8ed0550ea35c539192966187da229a93d0265111c4a51350712950b07929a1d40d8a761414a4c8ed266345430bda4e4cca59812164ec918e32b2b5853a621324d45694d4bc7488584b42cc90c94644786310e66c67871286224e88f71ce48c4641d45327c5989910b23e67c4c8871ce4f4b38c32322bc97ae2111534918812b4127344c089bab2258e7166264a18ed57c3eca19ae9284c4938649ce92936143264748c33842fc2fc530d14ecbc8e92e2504998939da18c344fb13b50c4187d97f26c48c8f92735c18c9910f384d507108f18c3c86706252cc09590a21a22a96d1ae3ec2645314e4c423c3887910e19c1a8511ae3a8928630a21d45698626c65)
(br 51
(k 8 25 0xaf26c30c752461549d8b31f647c4dc6a8fb18629d3530a276a1847d3524626cd7137039464768a7294465310b31aca194f0f29b88f11927c9793114f35426c5710e2fc464f70c935c204a719e47d2507b11e26c498bf1561ee59861ad64bd0b0f71f636c1549b1aa14a4d4c31311368582aced3a4630ab1d25342a94314e194619352026148c8b314a70829e578a63b4688a709f30c2fea7a4a26435c92a161aa7486b89b14aa18749c22222b48c94f12620c6d8e91369889894f1114d48c88715a26c748e1195991310bf42c8c8751c27189789796643c4f8294992fc264e90b325e298619421d21369297206a26c748a529d45)
(br 231
(k 9 27 0x591321a4094390a20b42687513e2847684794e3841e4b18b30712fc3d8bd91e3dca393129a14e359850cf13230c298c91aa9283c85f18618c838830ee36c3488128e4c43583c8db53426a8a0bf3541a95a1884c8831262945589f1a626c3586791e21c708ca1722b45593114e0ed1e469192204268e13a442c3885597e14c1783a8d518c18d811362844944c94e3a44d421cd51ae1c4c093113638cad12546424c558ca3846d059a7a36c30cd513d1ec7b82987b91e0a635a4a04a2946a86a9b6a289290e1b6132889351aaa186da9a1714949a91f28e3552f0630858a26a8712b4354559d20ea1dc9788f0d63a4a28a511220c2fc711a2328538c33843d05698615a9a8811261aa6889a972036a28559d211e3a89f0c329414c359661aa5f8aa2462d6859071ae2b4718830a51ec2986b06b3442b4d50d11543a4ed0e93ec514ab12526c1c4888ad4c429ce108f10e26c3d85530c47c8884f9861e48592f0ea3544d8e114a6d8260d521c4989b06b1d4494b326a24a52870a5e27c21cab0ab29c27c49c99156132808e314e5f850c8712620c7d85399e4444f8bf36c47c928a10992b4598ab1f60a6539013a4430d724a36c3c9aa5048090b262494c30aa0aa3589390e46470824d6750c344838752fc4ec6b9193dc49d2f029a4ac28708569869a84d8e325e50c6183626a888354ed3a43a47088f24a186568d119430cfb0c32942ac3a8e929cbb1070e21d43b8db0a726c438889270d64c4598fb2d63d843cd524a49c3c98530e4784d9630d134d2f0890ee1ec6a8938e252835cd522241c938a71863ed350528f741c4948f15613e888e914e26d190a723e23c264e9384af)
(k 9 21 0x2b42bcd508f35c41c6a8f62642b883a860ca9a8689c23a44d497a021868886b8992fc264710651d21d53105fa6a21692a320e2164a50a51a64c434c61a4a36c358559363848c9430710ae14c978e110230c29c6b0b21a84c86d98608e538511d42b4528ca1662fc30ca51b644440888a622e4354ad09918614c7092f0b21a8708650ea3582627a4c43550b0db58cac8328d614e5f86a9361729781c8d523c1c5191c25d88c8651c2748621aa2ac8b8a71a211e30c5c8c61b629c598831ae1b6a193208f34c448a51663d8194c313e38c538d11ae4943517610e35439031a4a4d4ad0d525e50c9288f0d64c4568d12fc494264751aa2fc688e214a44438c52a4a8c83b88110b1d46a8830f623c471c20b92646a8e13a43d0568c30a614e3a8d34944c9450e23a40a8618bb1a66a84bd0b1aa8f86a8e93841447087119458c839112924dcbf90b2864bd350354646d023d2535c4ec6ba0e20e648aca221ae59d4306a9d2b5870a5e0e93246b13b09b564a794326a4bca28d3232bf85fc5313235cbf0f24ed2530a5ac2996528a50c978e11321866a861a3e10e5689e9ae2fd7113107147c708e725e5144cd4f2d625e529b613553ca2a0215e4bc4393b26e222a189ea3227c48ce112f45c2b4e319e26a4bc8ca3e2864bc7189f1b64450b58c43)))))
(br 192
(k 9 28 0x8c8f61a42e54129e1326b88886185c8f68586191215a80861902306508619a211130c30ca522e35ca1925464550a517e3ec598ad11e20c368db0ea21c4c9710db1446b8790c3284889aa1112829a8892ca2942c8791324c4509252bc36c47ca31ee2fc5794e05197234498a1641c2a8838551a22949322220c438ca7d8db2b24946190b28632419e329a2114344438aa1d46a8a391e5140a3a22a187553c9191724a3369d95928a23c85a820672643c94a1c642c4397e06214e618fb5c42ec6190214e508838c32c6808478750ad2044194d4c42028c9251aa578c60b9444439011422046a8d73a42325d8c91f650cbf94f2c6494568d710624c558e90694c42b47b0a529a808929421762fc1f879202324750a529c07b8f23d94736c5586a9923a48c8d11420ea498892bc23caf9310ab2bc7b8618a54041eca314f2b24c4518c91eea086a97e202748a117c53c5f9022621312b4af94f0ee2cc5381b1ce18c528a78be21cac8f22242885f9723293629e41c264d70e951c8089b9074d451c47a361ae5287b947354d319d23e0993544051b2b223e5d9331ec46468b32236b688d9472d6618a4a461ee50c8d9a92c636d410a3a36698479011763288da2e1472364c8ab1664049182917674847cd528a3a49988d98628d4d0e929ce1)
(br 60
(k 9 26 0x5c47119227cd715a3b42645f14e57cac8d1222236344ac945232534204d503d88e35443a4e23283824d3144444860c9f0ca24c4647b1c41aea2abe6180e298986264498870745649883a8991263a4472bc14b46c74a6215a8887717e21c578991a4216618811121dc4183a95e5147489310e5088890b4d42b4388a325e3a48888724e08e428d74042cc1a5310e2a189291b1432cc5f92f1aa41c7d859a2206c3a84510e2045394a0992947484194e5b4448510af3445687118b1126185386528a2fca189314a988a29010d141ca18a194aaf84984c94e224b88d142c30cfb1111f69a8438c314e1c44990b28463076a4e30c6892336c7688117524c23d431ee15e7491b4c41a474abe2e21d42d03d8c31d5010d510e24ca11270c94c4a30931aa5986d8a79aa324d70569b649c738ed0e234585063d311ec648811aa57c43a4a10e1ecb889314236c6b81ed5f19261a8a07b1b65790b0ca514a715f2940a64988b90223c6a8d110e5f8564655310bb53452aca6d4295430e961450c56ada41ca2a1e32a24ea495924a5348b8a12e297936266186b889908a204d493d1d214653835d195d42142125e1aab58b5a0236c918978bb51424c408c315e9885151b194644b59312cc3549894f13224e9e9651d42d66a9751a226ca78e328a1769e9190ca29c989175649a84c8a7294e1)
(br 204
(k 9 32 0x5c926514988e11ae2028385f12f21c1b6389451ae17c438d10d23848f1ee11e3583495a0d60d62987715a12862470907264568ca11e354b894515627c808a715a1942e4991a23247088120c1aa48d4114f24e4c5111411aa838a0864af6928408a08e2a289285f9aa1c841dad2b2514b69313dc4441c5071ac106a084c89314c354870721ac2510729c2e450931322204808d11321c4ad14712f2e46196d2b24c46886b15a1444d8870aa1a4708cae78508e1262324809d224e23c5c9071b61c4344f73225fc5157107135c192ac843a8a35c5c87128451501069322708808e13a43a5312142849292f14a2e4288750c3384564e90db1dc3846503aa9e4d46da2214a264d111910a3883a8711ac21c708711d241870945204232a28289c23549a8708d235c3550b12f11e4d8504e16541c56d14f1d4409593dc15e4c86910235cbf125136988cebd94726e50caf8d51564d456899232172bc96d0ea2042e47b86b156354d1342146495311315345954b098972294264ad5d428ea793127c41c6a88134249545035a22648ac9a109b4c4a11473524c4598bf28aa083882252729498a02262b8883899a9a5c441cafab213727d1109915aa596d0baa3e6a898a1e15f27aac8bfa0ec3892a8a2620ea2a99e618808710d62fc928a71172847493117211e4c9ae23e4644646a4813a4989012e250461899384310a50438a330aa389b1ce2945784d51143c7529a30c49cd532222443cd111115e2ac3293508a5346a88714e0ca618890a51aa6887a28e30c879892824c4e10d126a504708fb31230c6a93208f384d715914f43d0708893e2044499b1a2172a0a4a1471434c5751ce2fe6890f232644b695a1911a498871112262409253a45e48c8d70d2294b695912710a889921432245b4c90e22864c93140449)
(br 36
(br 216
(k 9 22 0x50ca793b131384748591312b4625c5336276618d7123504648bba021113249a88894d26a9d8e11b621c618c89ae6243ec289172622b47191b1023b4319111cea085ac8d9c2286988fb09a23c738d11da80aea2ca4f4c59c528223eba9491c646c2e498a9e354cdb5a1112caae8e920e66ca68599aa2fe9a885a4a1c47694156435ca18d520e4bc888991a22fe35c859922023a45f93153c35cc30d71791ac98a762762025fd3129e5b46a9352b4444709411d2225590c91c22b4810749ae438688b918b4c47084cce13a4a694f30a5249a90143d7b1312da66c4c4e126a61466d4d0ed1c4a486b8ad8a2204888e926218c73a823442ea7094d1da4d498a0259440498b5a24a444a0ab2a593e3244c96d0d22b45984d0cf194708ab0454d43a82bc8735441c4f94a0af4c4709361c26b87686489f1c22ac6b5ac2821ec8ba9661868931202204bf09b0e23846195926a3ec749ce20e202979372363843b50f14342c4d4e736d63)
(k 9 30 0xb287483190b44421111324525190c91da4945396d1322048cb1220e4f4619371f6354c29252da764409491923a83b4b915647c7d8bf1d26446194927c525a10e214f286878e923698859092a625694112740456c4c44448ba4e6145354951cca8a3aee2fe5dd9b1434d451c4d5114ec22247cb68fb2623a45697751c27ca3b8a28ecd8c370c3849a9311771d493a0249465450ce13544c4a38e15644ca5e56c8d9071d22dabc8ed0e22046889b3124648893117230c928d514a5948b95962c1869891921666c9a893a8262420c43885404ac992ba8bc8c9147192ac870a8228e9894f17f2ac30c385351da808b30b92025f87d89910e30c9a95aa588889f2163844d56d0871ee41c92a9e1c42c8b699229e6d8a3ab23a451d4114f0e121488a0217550c74885a4a46c80a621362bc4c8c31b666c6a93521e56b0e15d2ca8898520e354749a10d24d4a69492da3849b9591254c41365288d8e92b25ac83aca2144c4d11022243a4e1089534b694930a4d436c990c91a26ab4a1a221c591111c42ac59a8223210a2a8a6a62568928d52623a4bf070a6a5b5011412223446197f0ce4047094d0871862bc6d92f1a28d8688a52642acd50d12fc2946d8c313e83865d310d2264344b92b418c768d53a41125788f9723a434ce31c215e384a79a22649a885a8630d6b0d117e62c719ceba84648890e5046d89b0d12b4ac8a71662825f870a0230c98b0eb188c8891722b428ce11d213498898a4a4dcd7))
(k 8 23 0x1ae0c93448094a36c508810d61aa708a09d21ae5c93109b1d23851b0d51254f4c30c314540442d3117150c4c86195a13142c889354ec28d191010ea7087090623e262929112e429a858e928653c1c4a511e26c5f91935d750c30d3494568a347ccd98515a43c809710d21b66b9772da5ad0b0d74d420443cc33544c54d0d73a44ed2f0d70a54449291f26a465430991653a46a8c33844046b88515f30c70816d651862b235a1e0a316ca525e1c26a936bd8ac8a11ae38427cab0f71754c4ad0d753c67859a5e20c7486b911232614d69651a2284b909314a35c35cc33241a25290109935cbf0bf1ae1b423cad25e384324b90e120c9b52c2e434ce9166464229350ea2ac6a8a50a73844c8810b923e568979311c23545285b0da4d84d8b913e2046a89914a2f8528b923e8d84299e0e235c8c9711024049897e1b617c8b883a3e33c6a91b30d63))))))
(br 123
(br 72
(br 141
(k 8 23 0x59a4e5fca32023ccb88932fc3985f95f14a9d8872ee33e588679c217633cdb14d32417633cb397970c5f9aa19e2fc9d8e153c2fc9b0528db2ec738ab0ce67c8c8c919e1aa5788c9661aa4d89894929e5f82cce14d5810bf36233c22d9f2e4344768af1323549a9191674ec70a9606da6225442d3b0d52bc354e10d5295810e14d59312729245c568712da3241c4bf1aa0c64c89897224ac28938a0acaa789b14e12668885a761767085e527294354709313a445c6496d0e223c598bf21611667893a7617e4d8d12558d0cf24e3549d85f9560ee708e30bf39c33ca10d521c5389a8e636c534c90e92e42648f0b306523c5f9620be2e25f94a11e33c558b30d52fc951374bd45)
(br 81
(k 7 29 0x15a8f93129a57ca38510f621c6d81ad412ec7688f91e27c5388c95e24e9192f125181264b90c61aa4d85c96217254ce70a52cc4dcc5a0e0ad49c6d8e72ac354689c21aa6784c50b1d2534978af20e39c6d8cf137202939534ec36c36d1f13e0e25c9311c226ce3)
(k 9 28 0x498b91b61326786790725e699170ad3447089b08f1d52522e33c6d81d45b0c64c9070f6204b10b91d2d685f8aa2542fd3514210617e4994a1a614c4c94e0f32fca28e31b634c3d95628aa68ed0211d26486b9171c618c3d8db1a621c6792713627c298ed35424c4d9370f624a6b8db2661aa678e30832e47095e24a2e4768d70a523ca689799e14a2e429901126688950f64d45148b9e62b4294e32cc246988838751d245c7686aa4a2ad2710b5ec38c6110b6045ed192861aa4d86a86122e3a4e11ae24a2c4648ed2e43543d94a1da9a93f2ec4944d89925634c34c859e638c9b8b92fe4045fc9f8cf2569892f0f317235c5093b0d6838a990b26e4bd351312bc2054f13d2567084950b534354b28b2a4a3244a9d22162944aa860bf564599351761ae578e114533c494b912a4c4648e94643cc2fd4513e3a4b889915a33c978e31aa4ec2ece11928b82ed350993549295914a2ac9b8e30d72cc3b4b919220498a3ed88494cf04793e24a4c9072462c42388319e5f8931422322469397229c39ce905f26c28a838f31424c4749171da47c499560ed33d4d0cf14e9785c95a13e718679b61566485f92713636cd50a5384671070d7354588870c642c11692a6e1168b92f0f617e7982fd19246494e712738c4d85f94e29e38c6a89b16218c3d8871264bc799171ce35c671b63b4354d108f1aa6982b5531d241c9792513e3543553b1532bc2b5350d726c4c4e32ec4d46a92323245c538d71d24dc3389938424e3a4a692f1c234d371ae2bcb30db4cc19c5d9172f22cc8c99e153194ac93b1254c46453d0755b4a0891a92332978569c6154565372e593)))
(br 81
(k 8 21 0x9b9070993065c85c9362ac7185ca364d48c8295431729d8553244c8648aa4d4318711ae1a28c8689365644dd0b0991ce4d44d959102538ab0f32cc2e4528d11922bc568d72025f8920aa27626c6b8926a846c3a89f26a354491767087085f24a154438af15656495823a0e2fccf24e9285da5e24c6789523e2b45789f26a176538bf1ae1669985793532426ced0b32642c4354ed29479064a5e4049888f2563cc2e43c87135c39ca708597248ce10929ae1ae9393b1274bc23ce11ce23eaf97614a4945c89b2161a2708951163b4998a71322f86d9561ae384b30b888da025288095e2b6958af9e61cc3cc9b08b35c504991d25f85f88715e2cccf11b24e66449d23142344c49712166a8c2a18e91e6504a68ab1c654c2fd1b20e21c2e51912a262578649ae4d46a8858ac97218c959231ae38ca9a761ae6788092b26e1e61763aa3248c749c20d72822a93147d81)
(br 153
(k 6 18 0x2ccd733c9f42ccf12536c358af8e6504978498a53445997220e4bc5299220e57897aa61667486489292b33cf30af232718598f32ac36c798b926c2bcd5)
(br 162
(k 9 28 0x107664504349720626b85c84236c344cf0b914427d010f628411646c313841ec499360ca43842992062588978a507333c2fcd71923c850ca53540c4938599c25583986709f2643481894a2542948909b29c34c7b1aa324438ab1721542cc294d317241c6a90a0f86b82fc632647085c96619ea68919d2172648708f617e6ab022623843cd4116245c768799a251d0716223c7387727a1e6688e125e38c559351da0e44f8db05f33c6488712b1d235cb90b951c6a8ce0d119c64a0213e10e2c4cf1c22ac648e91ae1ae3b44c89524a114bf0bf26c2fcd522c491b11e6264678d70f6684b884d88a40433cd10b923c6d8c90d724c2e4a70b14d45084d95619e7082fd251e42acd51b40692146a8c09d214a388c091945c6b90b0b149426c52a361b42511e0253443547083227c50c1b5251d243821c6d35c26c5352514e46c408c91aaa793504d8da7687694a3c8c084386d10676972184bb0a52022642e44c9a213e23cb11ce13e34cbf10736c2fcab12313e2fcb31472466b841cd117e17e8b8e91aa30847859a2e4bce10d71c267883a6a29aa18c90bf0d134c5d8a70a541c7488728e1e6648cf1ae1e69a8b946423c5f8bb15651c9f8c91165048b8ed14e3845c92f42c5b)
(k 9 25 0x2e41246c4e34947092f1761628d87099e25ea98e90493541a49513112a42cc90f325e38467943262354648651650d5384bb0aa29e3853514f1364a8578959369283c8679c23384c4c925e2644789f1562ec688e119e355270939aa1a2708b915634d590e126233c538bb35c176d88d70892e46486223e24e384748f31a612a978a52ec599370a72ac2944399220e3ccbf0bb17e3cc9b05d9a2324719171322fc4a8f31662f89189397e154538e117236ce70e71b634c8b8e10f22ec5593e2464eca394d2863cc8387935c67810e70a3e48c6790b24a2826b88b9921767689f1321c2558a13545b5ec17e2e5251c224c7491723e534598ab0f64bc79a624dc978f31021ec4985508a38c588950b917e688ab26a36862c3190b0f6bd8e31e64dc3b53532438c4a91608b94a35cbf15e6a81ae2d8a705b20c4a82d8f621c1e8af0bf6042a8855ec250a50bf26c708b31e40b61725f8ab0af17e64af635c45aa60da354cf2361cd9f)))))
(br 105
(br 135
(k 8 28 0x478f31763848094929e35c4ed5917e5c49d90127a20e7998636ca79311ae384508528d12c5372d61764dcb3a8633c598af9112e450d2f1591323845895108533a688a1202644bc9312922caa1888a6a5acc4859a5e0a520e6d4bbaa25b4709910a542c6796b2563ecad9312f2524a19532e5950f30b34dc950f3222a686254f2fe5ac5d94313e534678951662bc2e4a4a4e4ed850e111e3eca38af14e3b4b68db13e264988b93a459c1628394a1a217ebc9174bca38ed13e3ec509012621621ec38947102284b289f2627484c99e14a428e11070e13a48b848b2614a388ed26a5d8af9075341d2589ae26e1475646d93d12a2b2344850b15350726260cc307493e59a8a2225449b88b08f1764ac7698645c25474a8e09f2fccf0bf1dc2bc830c3384544938679c27d8388951061dc6792b42c3b4a10a12ccd5)
(br 162
(k 8 24 0x6b90719e4dcaf93b14238427a5f9862e4558b330226e95847a8e27c41ce31173b412d0107b1e633d0b25e2ce1763a4a695b35c4649ea0e404678b3a1650c48d2f1071e61e66b8fb45d3f2a2058892959071361ec478cc9ae1868092f0b151c1c2619e62ec1a25d8d51362843b8831562cc264bf1123a43d8b109450c4ad0720251cc18db1e64bc41ce90cf2142046b8cf2ed5110726a36ca68b11233a46a94725e3cc5d92220e4ac928e92e52716717e36c708a4a5e45c1899f2561766785fb26256e49750bf124124a388f01c12d010a73cd1b)
(k 9 26 0x5f9070b922209661836d3d13e928d1202578928712ec595510bb3542bccf0e119e718a0838d251d2a493d2da054ba8408b15941a4751311d2ac82a8813541d26a8d709270870aa218151c8d8a3a5624a6b8bb2a21c474972c681acaf2164bc88a6a4fc4449784c9721326b89f05f9627989529a4d44bd472023b42e4cf05ca2227c708a526a5d82644aaca2044f9471da748ab1c619e2fcd50870d617e5d9470f60d629e43a0e2223cc8d8d51da21d1710718c3544c8ee2e421c3b9b610e264cf0a50ea3ecb113e22e154e90d114730c768fb26233c539172544448da6a1e61d25c9ae5784391e48d113221949e8c69931933550730a10e5285fa6a0d52fdd50bf1aab5848d072542ca8892570c44483a9a0ee1ec4189b14a254b10b917ea189b90736c3ec4c8b92a629c9289f28670c9a88f2fe9786a8c338650c6b88b19e7985c8bf3a41da38c358e963459d0716251c858539b664c7991719e4bc1d223c4cb1a5f90126a8da4e488264af1da1946b8e113e14e528ab26a38cb30929111e627ea787113f4bca39230e945c1f89ba0e1ec9116607c1c42e5271c617e20cd50922143d82fcb91860f87711e2f64f80f9272ac708b367c264244bf0911ecc28a71d21864a849048a4e3886784897e6a88507b14e528244bf1dc1225d8a71662e48f07d9372445293e5ed8d1071226b853849d2f20e30cba8e92863cc30db113f4c4bf0f623c598438c30ee1cc838ab16636cd899e122708919272e445c9f09135c2481f01c5b)))
(br 93
(br 135
(k 8 30 0x35c6897122e3cc710f35942fc6b07136c5152f0f3254438108d75345380d635d4525e256438250f2839311c228a5399110b60c2e4db2220c4851451b62766b8a294e2fc35c7135a534ae8a29da3ece906b87989f2147d8e125e2cea68e91b6a2875222478af88527651822d3530636c9e8e92b4444232b29a2644c39431163b44d57722e1b69e9492ce14e61861a9a27a97861a021a27d8ac93d1063eccf09b39c322568a72025141ecb28a70d2254589d248c5297135d532fe49cad98b27a27c24ccf116445072f242c9a8a309108910a204689b1564bc9710c24cc9e8a347ca792f12715e6d917021cd149c8b8ee11e49d3b0ed3a43b5431062cc21c5197e1a25c4a78711d27d86188310e2fca5151266674bc9350c32cec888b17e1267491735c47c6196726a574a78fb3063a4998830e935c8b92f384d5)
(br 147
(br 162
(k 7 23 0xf2384d5162404988524793a453485aa210b5446d09f19e30c8f13f25e33c6a8b117e23c610e750c488af87397e2146a8c31c233d1b0738a71b6a78cf0da23ca191b3cc0b28f2438ab0e24bc5c9a2624a495916c4d8a52861645c8bf31236c16c9525635d5107daa2d08929620b64bcb69892f27245f8b11842c4409d22a23ec929654f4214a108540459d1b18d24507)
(k 9 31 0x11b20e2326b8e70d12fc36ca70e727c47cfb2462e641cf30e72367084f91b14a54d0110711e28e678e70c327c7988f9aa3326b82ad1f2be4bd530d72fc80aba0b123c41ccf17e19e6b85f92f2e430c438b91ae8f8298fb2924049f03f13e39c688bf16529c35d3108f3845b4cf54420c2b88713639c23cd708f1dc1845f0d73ec23cd11c62fc21c6d8e129c9161c5945c8444611d2262a693d2da0c23a89da460c270892a9227ca30e10640d235c61254ac82a94d2fe59cad81932253cac8710d2524c49aa0bf19e3ec8384d8e21c2288af0c21126b9aa1aa3a870aca186528534a34c4294b10cf1ae38cc894f25e5942f8af13e21c6a871ab24a8518ad2626449e99d0a53b4c29b525e3a4b954454c13e8f86797e45cd514a6b4494e30a3444354db16b36a62c719491c26653d11121697852b0a1aa36c3246d9c630c6783f41c33c5f8c31b648cce8e10db05959cd51073ec33c5f871614528e714e44497a3608f21c3b91714e26c53d0724639cf3061a462ac438bf16508b354db0cf14e39c810895e4a38b130a0aa929112b43cc28cd509536cc28bf1ae74864972488a08988aa1643886914d14241cd096d30a2b4751d224a5051120224a1c4af94735a59c748da1228c92f0c8922bc8e110a165494b927a29a495492b2114244a558caf97f17e4bc9d9532b653c8b88b0da494228ed29a384648d116659c349890e792247d59232444d51257242245b0958d18b08538c9a8d5081254214e92a66444f9591622fc1289114323e24a6b86793e3ec9192f2222fc33c4f9ce13e5587d8d71b6c58a1a0e1ce47ce328c0c833c8c8a72448887113630c308a516239c6b8b68b11ae50ca6949352338679422b20c86a8d2146428a98489aa70854d494042fc47ca331627d311e57b))
(br 87
(k 8 20 0x2a24d4978fb0d5444354c6a3e45c4d8d7172222719310d546c35436c2d2a605a798e32361a456931594354e911914e30c6d9412625652509192a14e23ea98ed2369a82c5196341c49b1d22b22329e9412764fc9192f1da4c46b8ad23e928618570ee444438d70b23a4929171da26cd5071232719220b23ec6a94a0689222cc6b9492326a86b1b61b6a68a71623a4c28a53844286b9350b153433d1125e41c5283a84d88f16635c791d26a8358672be4ec748e11aa558359c62be3547186328e39c889b619e39c558e349533)
(br 159
(k 7 18 0x1ae53d451c28b874ad61c2798a2a62404a6879a3e24647cad0a69c295833cd514e3cd0b10b4444f5251451ae39c83a861aa3445294f2024c4354e10da644d697115a4451919123e6b41ad590ce48c798b925e9a88388525e4948894326219e708e91e61866a8a19351c26b88b8d726c3a49a8d52223cd5309b16735c4fabe2be41c464d71f645c9191e42d33)
(k 9 24 0x3168f8d724642c8885f851a3e6d847cd73543858f17b6841ae8f9115fc29c6b8a320c35d5f0bf27c1c26a8f326254ca19252161726b99e1ce47d4f0a325e47ccc9251ae26c9586b99948c28d4318b53c4ecab41c35c8389545c4aca9847d8922e42c7689ea7653cd50a54bc48c8ba0e23e718619314443551911105b294b913b26235d252361721c67389514a42c8d88398633cc58e112324a6b86b9aa1ae38c8d8e126a8f8a3a6245ca7b8623250c9191f0aa23c27c7126214e6b86b9aa1a28b88c851abe618618d742c29c5f8d726c51c3a51f22e344e11170d523e7094f2622ac8885697267af60382a66b8d50b917e739110d533c39d8b21620e8d89ea620a735ca68e947c3852f0c25196329eea86b86aa321ae4cc749c22e4354ad24a1728888f93320e0d53851724a08a3b4a50c6444494a29352e445d3116c4945142d8e71aecc8c8a6aa1823cb913e1266a8810d22947111f25e3cca1a1619247c8b8d125e2fc3888fa621e46a88f38c344648a51aa14a6b93126c19e29ce12ac27c4395f0251ac588d714e36c479860e72fc6792f46c344514c323633c5390b15945c8f847c7d9aa708bf11f1727484da621d26b84446d93123e42c6ab02136618509ae4bd250872546d0c220e39ccc90b19e26c26ce31c235c5b51f0e34c4a319c03842fd0b3544790724454d232221f674848a320386173c1220e32449288f1f6214b915330cc28a50c335439c8b9c20d51b4cf0479226b86173c53c478a790a13b73cdb1f63cc9795328e1ae7382e58b1c24f8c30d71f647c888b933c5b5ec8d9d522e7087126a42c9191124a46c27d2f1b650c3551f1c639c4d88b94e13e33ca7a0e2fc44449474935232c08a2871112a88e111b0b11d2cc8bf2b4544852e457c29ea28b10f28391723e46c9794a13d3546d8e90cf17ea290b0d545c41c8cace6b86119db7)))))
(br 162
(k 0 0 0x0)
(br 81
(br 147
(br 135
(k 6 22 0x47cc320e4f4a395b1d25ac979431da2a66789d9072fc26e619ae17e30c528e926430ca98af19e7984ed832d635ccb92f2be4f4a394314333da70d162c344b308f9ae5c89b9530e133c6b98b29c26e619f62a635ce7)
(br 189
(k 8 29 0x8f1b63a4a1aa64ac8391113e2c4928ed0b10b43889b17e3c86d8aa2cc1e49904f91e5c85fb1632a3845397929210eac93116241c5c9a21aa7d86645899e3ec838b92fe4043d8679922fce30578d53448389f2ac3249589f17e30c6b90127a5741e5a12924d53711133254c2fcb91e61864386db163547d88f0be28e664cf18c2863cc7494d6647095d2824d4928ed2925649789f13225e918fb39c27ca187928e20251d530bf35427d190db38c30d0b23e1a26494a1b62a6678e72fe4c44bd470e74047d8f316617e21cd50d53844dc6a8db30c5048c8b31aa6b8a08af17e4c4708c32e4610c30e333c5c8678be27cc58d51d24bc7d8f309947c6442c89f1d26b85791f13e18c679b61a25983386190227633c4b0be29c4188f13e2324c89b2fc91)
(br 198
(k 8 25 0x7493152423698a9a4ec52871a7a35c9b8a49720c92954702394d2caa09aa1aa1b43547538441c9b8c35641898629c2f8ab10e224919651ae40427c6b94a1a2598e91530627086aa8e159224809311c2578529321aa564a10492c45e4a69472321d4b299228e41c9793727a5cb3211e19e578e10e129c8089897e2cc588919926141d4b911949450447d5329456ca6af210a1c22da648bf29248cb28b95044a8a71a22848918418647c5510b1ae5c8569623847d8649c627a7385cb0a2cc978958ad1ae38cbf0e132a264889072366789b91923e324918b31723ec4f8bf1ae9885f9d22223849894e13e2bca391116241c538e717235c678c96d41924c44492f1d217d9515e35c598d52ca4aaa2068a4a354cf1c635c1d4e716b4bc4784dcaf18c529230af0da51c6a95f1b61c4c312508f11239c951ae29c4c8db28e1ce919850eaa48768cf186524c593e2367d8679c224a598618cf2c407565d652e491)
(k 9 28 0x618871e62ac7192f2a639ca191928e444709232162866d87d8d766c2546256529c54c9ba0247cf32ce4f4749431b63b48384d94a61430cc926a1864f8838c335c46c57a5638c27cd509f17c29cb325e2fe39c8f8d726a5f84c8d119130d0169430c7d8ab2d615e688e724642c888bf97e1e65988897217e748a1a5e15e38c5ca0ec98688a71da6549e9790e33244f9311863cc6b89aaa6384c299e1ae1ae618418649c646ccf0d157c558b30d75fc3552f0a51664dc768fb18657c918b917f4bce7125125325070cf1722c47698b0d73249f0db26a294718d51a956c888f31c24bc9189b1f618685867a0e19e5585f0d12cd9904fa1648ce291127633c6b97e22280aba0af30c7391f1b615ea3844a0215e918fb0af3cc2fd070e310e2243a8a71722ca3ccc323c4bce11531b662c9b9ae1ae2f854d2526a3842fd1b1ae3cccf05c8ae4dc858db3363cc8094719e4f8618d708f33c718b317e42cd561c51c594e314d6a4ca98526a23e9b8a51562cc47d7f1354bc4ec568b29865fca392f166384f30d7354624bf97e4042ce618359ce23c7d8db33621ca398f0c333c24aa091228e7083c9e61012fd7f1114bc0f2618e31b65fca38fb2622951f0e748c4bc6795b2763cc619a72be48c5f8ab2368385c94120e2fca493135c38c8392f10733c41cf319217c33cab166192538bf0a0abe958d094211e1325f84723247d0122219e35d311857518b28e4dc6a93e1ce33c4f8c31ae4dc6a8bf2021da11e9e8c593e2a6808e310e29c4052f0e133c33d0b1aa2a64049597ecc80aaca86aa82564988920925ca3e14a05a618e126235c7d8990c329c26c689662b47910719e35ca98d519211e5c92f15612f384b10859012242397e14e888708bf11e48d3118436c4d4c912533c568fb0bf3440c4750872249187693e19e5586894a1564a8d50cf11e35422cbf24627c5284f9f6444c30cf1c627cb30cf3849161d9f))))
(k 9 28 0x79a6a4dc6887911e18cb38e314e39c7489f17231e8892525e20e2e55f0d7162345190d11c411e618a11d22cc388ab1f636c9192f1aa1a2718cf4ec47c8ca860cf35ca08fb1c629c749431564bc588b93844dc33d1f4c423e618cf42c41ca38a38a71662fd191aa20e7186199e2469784ecb918629c4ed2f4444dd0b10714e33c354d70e28f89b9a119e524ba98b4c441c23d5f1191ae5f8e111927c2fce31aa1c238ccf1234bc38c5c8cf2ee928709470e130d1b0b342c35c5c8e347c4dc6b94707727c67a6203b0e1b64948d9432321f6bf8b31c60c31663a4a18b8a4a46c23a7638cbf11b222978a719e1ce30cb38a73844a89d9ae2b22fc6b8ab2769186b9aa09dace5fa1608c9aa6b8a714a46c4f8ab2864dc7190b10e8f863c8f97e35c679112463845c9474c46709b8c913b4bd1b17e1a238897a4617e6b8a6ab22663b47d88f1a22945691b18629d1f05393746d310919ae33c318e11b639c5592f3cc2fce905ca5e46c9b0bc8d11c629d190ad23ca08e91423ec9792b2466644658b23e3cc62cd713683812c3250708aac8d509129426cd719e4aca08db24646c978ed23e4c52513717e05533c1cd374ec30ce724626caf92f2628895e0d512a478a50ca64c9aa6eac88319e5ac3552b25e3a48395b0ee3ec738a708f0e2324978991f63a4568830ee27c738cf2c43549a93735ca18588d125e4449e8444a525eac9722cc2164acc31d25245c9072864bc4c97e0c330a38935246137545652d657c538a98a89e65ac73a321727087d9071b657cb595b286a38619da1868589a96b2566784f49a90b2329b92b2862a65c876ab239caf96b69c4f5334ec1869b9772e648c578bf2764acad98b2d62cc30cfb28635c748cf4c50f))
(br 135
(k 7 35 0x5ed7927e4ccb88a52ce9b8b32ee524b995f13758cc333247ca7860d072225ec41a4e1374ec5391f29e5f95b25662c30d6b12726a53c8b9f639c6792f1d227636cf30b69b63ec739361d241cd70712b249c9a8c92b64bc528bf1e636c41c30cbf12b33c6da761b6a784c9ae12b30c1dcdb18cd51470c3535310c2a9a3a420cd53844d44d56b25e3a4b9)
(k 9 31 0x132a99372e627633c9b8c60d2444e314735417e93b2a2b2388928752e424c290472b42e420d254c42a84451924a3558115328e33caf9251aa24e2393d302154c30d722247cb28cea324c5510750e30471844aa4e114344d51535642c5b10951d24448c82a9aa225510c31b635c748f34c434471634224748d70f61a25c8d526c6346d86b0f23447492f11f1c66a9c226226a67cc3061a3e8c89b9ce3ec30ca71da1b65882a99e0c34d48892318c534479c21c230cb311132454cd704c94d15aa8919344464b91d2236236b2a4a23233ce30a88e23448b8d70c620e2543191122e284c3192494d50d11262e4648d51f61aa6b8b31c24d92707509e8da23e6da4e27c498830713cc318a71f635c73808359c712fc4f863404444ed07138c49cb31c224a3547091b22e6787187519e5883092512538d191251da74836cc31a23b436cd51d21663892a1a21da928d51c64d82c43a93d494498991f62cc4d8e92a236c389ad32a5cb1a4388f1d24ac9787b1c23244191f136186558619e60ea309850b22e47d8a5125172688d506a90654ccf15324a2e4649ae0a64f85c8c32cc28e618d11ae33c748768cf354951531074dc7989b29c49488907172718a795904e21c53947262534798d719e26e93838a3e0d65287993e3a4709b6bd92213b19e5c8d703c9ae36c51c9b54c5993710738c4653104d972388988445590712ac4c8ad2624ac6791f1e68c9352be6186786ba9a7080ce67ace4dc8b93b11941c978aca6a35c648ab0d726cd514f26e26a405191592c4232ac9a226c6d9952464c48b8b31ae4a86a89b3a533))))))))
(br 72
(br 105
(br 106
(k 8 22 0x23c8588315e3b44f92f0ee4dc45c4594532c4c89b0c32943b46795616733c5094f2e4172bc85c89318e22c238bd0a632c4aa165f821cb950c0992e4cf3ec0c2528309250a133caf11620e558e113627ce30af0fb31cdb0cb3a426448c939172fc5084c93e22eb99470bf13e6789d98e112658719c23b4f70871171955549386191e4947195e11e7b86193611e2548b061156678a7a1e24e29855841caf184618cf21ebc85e93e20ea182548b93e7d84388b9ee17e9393f21e27a5785f2560b2928ab1f624c4f84391630ca51511162049790f1f627c41cab3a449c4d8ab1c620c254af3b4bb)
(br 104
(k 9 29 0xaf0ab41c6d8658f6264498a521638c23cf70ee17653835102176328a191b2cc46c2ed0730c2f279a7e30a4f4808bb33a2044797e2e42fc1e69b94e24c578bb15626e6594d0c341c29c5fa861325348108395e71853972b286653905a2e4da8c310242c768aa20e3dc9b871a7a9785a52f0c34e498898a36474ce88b9c620e236618b313220485a9a22e7b84299d2e55508b90f4e438ccb262674a491d1f646443d4320e4045946d0ab13229c978b31942fc97a3604d4bc838bf654404550af534c71ee43db124e4744d8a112641c5381f8821324059d28e1b4988b91025344a8db1863cc5d8bd0c31725fca189b16617638c448b94bc294f31013844a94d0992f48510725e6d46d9311861b429465102404bf12f11e714a6a3613d294555142ec358578c721c9395b1e623c1760ba6394e8c88b9c62e23cca195511e57471a5e46c4bd0715b26226461a9614a5f89885c8bf29c2fcb19862ac91a160a72fc24e4396618c2cc7b0a738c2cc638f32845d89b1720d62e4993dd25)
(br 92
(k 9 29 0x338990710cf445651112c48d9910f7474a49512646c45f8a60bc6508117c1c41a95e43c1c52f0871ae45cb189318e29c978af1652ec879473a459420cb1091aca749251762846558126222438839282a29550169d241c550b191b25e4dc638d70cf41c06d4715e4c8550b13a45d8894d43a43689a0ab0d48f071040aca3a5112aa23d6d0992225e8aa84cb9e604a09852861329291b08f51c3384799e38c494f71621510d42b2b2a228380e283ada06c8d9511ee4bc298b1132d88959191f65046794317651d351d421caa9351b626c4c85d8cf1b42ad370a138c1d49296226aa282a93520c4444d0b13a47b08321643caa9370ea35c33c9e8833224c4a70cf22447841a0e2628e885a8e19e8d89286790e2ace30871b630c0e4cf1ae3768797610f264e912323a50c9d90b28e57c2cccf03614caa8a122e4c4748a0a5e7b90a13b29c8d85d9b64d42652f26e1769287b14124a858890bb2ac4dc92836a226044d4fb07a1342a9312c4494bd185232494cf11124a4c4a78fb11250c9791d17a2bc558e2222718f70652ca2224c4851173dc2a9353a553)
(br 94
(k 9 24 0x1ec41c5291e23a2945510735c2ccf719e10426cbf0af0945887d92325487848c8f2369782bca50ae254f30d732c1844581164aa0e458af28635cf365c61852ac612a35ccb1c222e638531f622e888889da4bc222858529c64044d8ed13e0ed0d6ae9591121748f0613dc46c955540c252b2a27a15e4792f0af2fc50845ca51568585d9ae27c27ccf13d142128b18e315e33c4ed592242ed230de912588439da3dd250b40b4186168690b243c579190e60ec63893294808b10da4c885057871b1254d5511e734a09b118e3ccac879907654558498c4843a3642c9b8f3174aa84a8e226e4f8ab59408746c7192f2bc30c8f1961864f8b321410a4bcaaa3645c388c713e32c6192b28643ced0198c703338c45c8589327e4185b25e1865faaa2c5110b326459c38d2726e24e63871a22222768938ed42c2c45ad5d18e9d83584d9629885f9ae0bf5ac42a363dd256d446c33c33ce34e4a98b295631c4e4f31b123c35c988af11e46c7107553426ecb92a20e4f4808cb2b238450ca78e14e498a8213f504850a617e41c4289e9e6618aa90118e4c833d1b27a554878c32b2534988c71967687195319e1da659f613225441c23cf3214588bf6540d617ec291d29458a223223849191119e42c588b6a7a4752f13d0ab2bc619370c327aa58e317e17e85865cbf4c442cd71274bc7ba4acc8479071ae19c638fb13251c32d0b1c61ee4f8cf07bb0642d250952c46545504ad0b4948b9da1da4f40d96d23a978528c31322ac4a8252a224c8b8bb19e2c51b0cb23614a79907089494678e30a622c494b31362c4368552fd45)
(br 88
(k 9 27 0xa990b0f32049191d2222642b94f29224c54d2f05d45c6597e1ec1ecaf10110224ca18a526a0812fc48d07544858ed1f62cca3876a2e32c3d8a38fb4bd1b0990c33a4a18fb26224c528bb1962bd3f0af1325583d8f31327b89b86735c4945588112a1949c8bb14a1172accb27c0ba4083388890b2fc384f714a18c27c3ba7e1661d87b0cb2042fd2712727245ca78fb41d3709f2ac2ad2f06720e1dc7090b10b49ca78bb166494619171f63b4a3a3603b46c5595e1f89293108150c3d88d9f6444238ab2ce2ccc299e0ce2bc3d89f1f62cce31b513e1b435c988c31cc5992f0a9932ca832a0e26e748bc8a506d1943b8ae0af4dc7b0651546ec810a717e50c678bb29a254598cb1ae9a8409068782e9232b22247185988d84c9e64945d8810f33a42997e12520ccb0a9932678ed1943a4950832863cc8e93126a2ec678cb26e20451d1711630c76a1e05f836dd8f719e3cc3b91b15435c7b0e941c1ae41c3f0b333c54d2f5342a65387497e534838d719e1782e82eaa620ca513e0f32160ee8da4a24a8389915643c40b4219612a748749e60bc3d89793e33ce69175b545)
(k 9 28 0xda06b1b63a47b86912653835a1e5343888731c2a8611f62547688b10732a5348582a9d244427d35053a7a31d250a73b419c932be1564444389f1161dc9a8f30f6254cf08f46cc30558ea2f888895a3626a8398506d0ee4ac8da4a4bc798619c21864f88d92b20e678cb0ed10733cab0679da7195e0d74448d93128a1ac1ec4449f1744a8cb1d226a709660f648c8f2546b87709618c2f8558ae2bc8e8e10ea45c799111b632c5143d90a20e15e618cf25e8d8348cf1ae214798889561d830c8d91ec5861a1e24c05a8793e25e7182ace94d4bb11708e92521c2b88f03f2ac4dd2709f46471853a22598494874fc29c6595e24ea18329ae2163b4c30c32322bcf30892321944095b21616693a3618638c4395f10646c6b8af41c6d87b92323a45ca091123623c1942b88f1ae4644dd1125685847865a2e718918f74941d47193e2166197e18626e3cc418d7256858cb2861ae50cb31da41c57a1e059236a292f0761849c8670f6214888fb1b622c768af15638c930398932fc8890b1f62bc718ed0d723c8d89e90a4bc3d8ab116a9829cfb15e16c4188b21624c8d8871ee27d470a711222e9e859a222ac2cd2f19141c23a17c979da4648389f32c19ca108711e7185593206729c9303a91e14e428cb13227c38c732961ec388b310e2e8768891c64944bca715636d0b083a8a4e46b9172764c48e8931252ac2cc5f13e7b82ca1b88945c5390711e5f98e0570f732c870e224c41853a7e1c64f83887199649c5997e10a1d87189f1b624c5f8f310657825e839c63d88389514e558539110b61944a88317e46c659020816c4619070ae444ca95d0c23b45787b43c4f4d72eca5))))))
(br 93
(br 112
(k 9 29 0xa313e08b9c65689f25643c5190b19948c36c4fa3a10a40aaa16b2b56509f0b411e215530f627ca10850946145695609795656a6a08526a24e618f71aea98610ba7487194313e524a791f11e204464c314e45c9e98e36243c68aca6d9412663ec8b93518639c6b86d99e1864d92f0c22245989f18e328508ea15645c9a8fb2c450c5188b9c652853c689561a24289a9862f44d87516679831d550ba48cc289994a19e688b115a204329351d26582b4cf10a2f4b283d9ee30ab38e90e336c47c6798610a4787b946093534c79a21a26391746c2365291700694a4286d10223cb299511b196154bd14d3cc2948c8c20f6618448a52c414e659170c323c4285319418e52a822b24bcd151431c8b8a19ee60c06e4490e30c22ca48c305d2c6b59412864bc998919f69e8558f70e422c2b4f713e2ac879ad3064cc61aca23e30c7dab204a2be26c619123c8618fb28c224610870ad3dc939172461dc6585b2b24bc3c94311b28c3288921e22e718519f626c638639566886190f23e4cc558811063ece90871d4d5)
(br 77
(k 9 26 0x648a70da1445e83593e174c70fb2bc688ad0f30ec17a9891e192168648bf2e432c738830da3cc688ad11e27c810bd0bf196344568a8a622f4324af0bf3dc3baaa262478988b927c46cf31540a32f48b8e75947b8ad1d22e4978b293e285270bd35c21e22242cb695f272aa83b8ea6389f08f3a43ed3f1112e479893a3661861864a3608e5789397e27c6b92a2361e45c89f10658821e23cc316227c7b8479aeb285f1533cc3a84597e17e4a8cb25e3284f8bd28e4c427c4792f45c22ea7b0a11e93853aa61ce579c6186216638619721a41e49f15a18e5e93306198e9e8f70c94bc4c46515e1e61dc7d8cb20e3dc4f8c32c454c9794327e28ce3083b063dc3b491a9e30d1b0c735d2509f06190a1927498e1d2538f717e0c35341f85117e478748b92c42fc648853cc6b8429a20b610a47843c5b1c4418d72f446c408c31a22f46b92a09f23c408351a23248e87498e38c929960f32fc418ed17235c658a70be1a44f8850e232a8a0f72e4918a31963cc7482d92322e61845c9f3ec23cc70b942c1da25e7d93e45c324c70c73443a4af1462fc2fd0b0bf44527079a4e57d430c314f2f47b8a317e6b84992720e31c688e32564bc7d8c346cd5)
(br 49
(br 147
(k 8 27 0x4a8a70e314e4ac4187712a22c36c5f2b45c81fa7e14e6485394205e5885c8a50a738c749ee11626a444ad83f0b65690b24645c7b9aa18e43c3b9ce01f986638bd1b63cc7b8e7256354a308b2ac3547487482fe61ab67d90117a62ca18f341c509171623dc17a83a5e1d25393e1d2286718d51e6a9831c688509861844585890e1567b8559aa15a1aa618c73a5071793cc8b9531ceaf859c830663cc7397f2b638c5386490729aa791717a30c588ab0a73ed1b15f22e3eca78f71622e42e48b27e29cd70b90e74ac6a85e8d538c354d716b36c3551704723661874aa61065386da1e1867995e11b4acab31ca30ca174d788128643c1f8ad1621845796317216c4189f41c36cd70d154c7985c943354354558b915a2c44094f2621469586113e1b85794315a54c638a321c8b86b8d522ccf)
(k 9 28 0xd10af2e488869d23354a98718d52b451857a5e1aaa28b395f3223dcd709d9aa4f4988a343c354a510f28a14e528b10f354c718470c714e738b3afe1ceaf865a7e23a284cf0e34ac3ccd50c70fb1061844cca5354d70cf18e29c444a32e431c6a8e31724f82c4d70d74ec539453a431c2e4470e93ec988e746c1969e91b1464bc7989f4944ec5392b0a357c2d89f1ae7ba8623627ca29861c63ec2f830a0e4bc689560db2e45694d0ba1ec798cb19e46c23a678c73ec53c958c72366a8519ee58c2848da761562850111d54c41c678b91aa46c31cfb2025354509fa0e4446d9861723ec638650e730ce914d19e3dc7d93f35c5146389d9861aa6b8aa95e4ad0f4d48b8569862e5250ca56c49553262204a18929a218435c7513d1b628ca715322c2e4888e222228c53b0a18e41ca51353a4444951671d228c9993b2a65587b85c9ce958928388ca2f41ecab5142bc568a19b62f4ad857b0a4fc958a512a15e5594513e4282949f14e1a2579c60d1514f30439621065286393e38ccb05f14f2bc518f30c72ac2bce719e3a46193146d190cf1ae10e4c50f18e2ac43ca70cb27c35d6318628a31d8b0cf1968b82e4a74bd0b))
(br 56
(br 147
(k 9 23 0x1a436cad18e38c4198529e13e928a31da18638ca192510a1946389515a4383b4b93ec2f4a11251f62fc6ba2e7d916648738c230c3247b0ae1347684f92a16c21c5c83512a1863d9461da8b8648d21aa3284a93509a214a11112b41ee2e8798e9324598950bd3ec3cd4708b4446b8c70d52b413e5e8c915a4446ba2e13e236578ad30c1d45e8c928c3dc3a4b914620c4a9da0ab6a0852f421caf0c935412cab28a2fc3b8b33443449784a9ee564254d51512b43547d92f18e28d350af15947cc190f324508aca220872b46a8a11ae6a4db0f71b6988649d2a68518ed10627c878c72be35c7d83d9865287191f03f30c6a8ab14a4746d8610f22ac6398612a6d8559c616c0fc830751dc8786195a1561ecd508329423ca141c14a438c323e7d85185ea4636cd722e27e142478ab3dc0d621d0704747c5998b17243c6d8d725e38c418fb2bc21c478d522e344bf59c1f63687d8e31a222c7491b50c9f873a2e11eb38719ee0f66b8db0a520c8e95f0d72bc3b44384388f2ac569011ee46c285450872945e47d8749ee23c3f0fb38c43cd71592825789d8f350c3b4a18db2da30c7d93e83838d0715a31c30c770b635c1b82e91e24a50861a6a14c184830db27c46c838928d8ab27b99121e35c8b08f3ec1ee308c32951f66c30c514ab10731c31d170ea1563088b9c61ae3288891e186298989172e430c649b627a8086492534519)
(k 9 30 0x870fb2f459459972344568a31312fc3287694a8d8b294112b534ad93362c2e49f0e92aa88b163b44a8fb2f22fcb695b27a48c9895527651c55511694594b391f38c57c889230e92e45286511b4ec76b0a14a23e4ccc38872ba3b42f93b595530950752e461874aaa4443291e1a23ec9da5e35c6142763a97287850447c6895ea78c30af27c3254d2d24cc2e53b10744420e5c8cb17e1dc68a1e15e5553d14f1065e8ac96329e32c718bf11f3dc3d92a2ce23eaa95a10e23cfb0c31f61f65c9ae1ae30ca535410e8d8d51722ac4784597e1722986a9f63446187b9aea286d8d71ee57c1f6a79d2294619530ed2762aa61ab2246798999562768096323a19b48c80a8a15b2fd1b13b34e514a79471ae32c4ece71113a47b91b2be958578508309aa294dd8b915a51cc30b94742b48b0a354c5f8a79ae1aa7b91b47d3524a45c31c5689291d2f4c282fcab54c9d8b30ab4d415657a3636a46d310c95142b4d70592361866394a14a27c559110be1845f88b99236ce306b91b294458e315632845888986478738c915646c9d80d0c26c4a28651861b446d313222b4b90931922fc6391d1b62ca1286512a68a3204f474929192fe18ea288e93e2fc5153110746c2fd1f0e34fc3ed0f08735417c5084593e3ec9989d9265c85189f0b90d131d3b23aaf88e8db534504598d111b494bf8a113e4fc9791f3dc2844391e17e294494d51ce3ecd711d3cd4308d85e98e1b8a18f72e46b8db06522c2e4499aa1ae294870a51253544bca3192284610d508945c8f0c711e27ced13b34418e3b8d730c31c5f92b2ad0b))
(br 42
(br 147
(k 9 24 0x348a322e2bc830da33cab0ee15c4f82e98e1c6da8438c71863d8530a520430a7191ec28d62e87b05f32417ca50876446143b48736c254b1183444294bf0c6969255890bf7146392f46c204718c71d4236618979f62048888b1da9a98d1a22951b0ea2629c8530ad62440845a2231c2b4c322e35c174689392b230c4091e26a7688ba5ea98478ab1664449e89a8c245c838d12867981b98519e35c649531b63a27147d8c243c294c311731c32453095082768811a21948509aa225c830ca88b91f65ec638f32224053511e214c28a13a42ba564c71634f4af885a3653c565492724fc3ec298611da2845c8d11864e57b31a1562b54d0bf2725885eca323638c46ca529a284295a10bf2c431d1113e1da9cad21a23ec4f8e71ae2c479b1609798ea08bf1c61e4988b11163448891b1e62367499231a23eb48c31e6306718c69832862b5910bf186bd8d719b31c62c6ba164bd5349428c28c2f28617c28c8711222c6b8fb0ea1ec3249f0d12f42243d95a192a68c694d2f65a4d08af0ea4f5490611da52831c6795921c47cf713e2f4648b91b61ee6b8a89d21f6518479c615a2867d9a22b22828f8e32bc4951166c1a2ac8439f61da7b8db17e5582bd5110e292648bd29e0cf20423c8715a2acd116927aa082c94a27a8b8839f617228ced59cd50a11792d64f4b68bf4c417d2b08b50c2c50712f1e641c7693117e1624791929a2e525167354748d0874aa60d4418ab25e3eca09072da3542fca55444d5010d534545)
(k 9 29 0x45c999c62b43cd532b23a4ae8c5a62194294811a22768d9251251b60c4658cf13e4785795353c474c710708e11e8d92b30c2c4529ae1864c49991720e162748a51a2495450b1b026449895105190a8883515a5c8679126a8db16225422458a9a28447cad28615a8e93911f46c8c89996623a888830ab1aa7d8475451aa31ccb0b91962cced0679863ec8d8d52822e47685f28c3548c91b2aa50d3b0638d547c9c919196254888fb35c196458a318e51422cd52fc2a26a91b1729586a8ed0d729a459ee22223a56a021aa35c644888e715941c9f8b92be61858a76172458bf0c346c7b8639da514809d29a8a2817e9da4a9892f0cb3cc4948b17a1b6a68639ae24a23cad0c5a4a22cb18ad5044c449595344344ed0c74444cc518611965149292b0f72acd511b0d7514648d11022ac7692a2663553507b86e17e45c878c223e32cd708127c638ed29421e1a91f1ae3cc6389515628c588ad11e3448709191e2c44a8a31e62ac8d88730d0b))
(br 35
(k 9 30 0x1311a716223ea9a4a5342b4c312a22e4ecac9aa1ae958988c31264d4ab12551435c6a9962a6798a293122e8d8799434fc0d26183687226a638cb11e0ad46c8ea8e1564298528a5641689f06d10a5c49a99215623c5c88b0f61e42996210a688688c72f42145e8ea0b123c368b890a0e4568651ae92a321b5214588b90b1194a2892a7e2fce313530c21cab24656863a9a564168571da05a688a128610e648214af0ae5e85305e8c346c5f88d946324d38ba27c18e838b91ec21c236cc98612a768d134e2fc4f8ab2b22e48f05591e2145c93d1d45888388b95a3ec31c9f236192858d70b139c2c4b90ed50d8b0ab23e30c2ad3914e35c639830f61d41ee5e8ed1861d4638bf306479352b2a9854d4f20e1eec885306b564589431664f4f3064a6a61427cb917e31c429d20b30612c43291e0d46488794d22e508c7107162558a894e10e68842972a28214bd2b2324e305791e2e4a28e31da3421d50714e46c2f45c9460d42362e8753245045c93d1ae14c538c921428c4f48f1ee46ca10853a41ec348e36442cc2598b1c631c8d8a70d2214a08ca14623c559a215618e2e87b2b52505d28e48c21c8b0b653c9284f88b3241eca30ad45c4284a9673ec17ea086518445c579073b446c92a160e366c7504a93e3ec57949282494718ad5344f427c892f41d42bc8390e1f6428692461ec5f8c91c6558878ab06250c7193d1ee31c5f8af0a6164308850af1dc5e8ad02a0e4b592319217c4591b0ad216214648fb0be19423c6794631c5f91b174d102f0e927c518e311217cae877095324858d72361465f86499b2ada135527)
(k 8 36 0x11f49429cbf0b950c6b9110b92b4799011621a249c950498b12fc53a364d429c2b8c72946ec8d98609515a5f8c32ac46ccb131089494a194d5142b4444a31969591720ca7081214a50a746c3c85684a0ec5945b36a2bc4f82d19614e7186197a28c3dc928a624a6488da2210a368888ea2ca2f47195f19e6144f8bf28e444d685b2b247830c8512504d2949895a3243d8a32ac2946106b0c210a8d8c304190a2fc498cf50c4f9252e409a928c32c41e458854d952b4648610e71868d84187b10e5292a1b61c6308ad1072561d49288f30c5c91b17e3dc3508118635c6482535a0b47b8ab0da2e4ac8610ea9a8035510853dc80879162a28929670f260c5885f0c236c8d9351173254d0ad04a1844945e8da134499a28c8938aca4a30c6b93322e444d5083196768fb)))))))
(br 99
(br 123
(k 8 25 0x2ca14a388b30ea35424ca3a9a05e7089790e3242cc294cb42c2766b94f26e15ea390723a47c4f4bd10746411ccf13d2045693227635c8c91f19e38456a865e91b2325e4ac85ea9e1815648c9912e446ca11792363596d09f0a14f5450b92cc6484ccb915e3849c8bf0e4568859434c450ce30af172384a0912232384509552628e8a629a0ca1d4709322841c9374d43244945316624a8d84d9562fc3d89294a15665899a0e14745cda9812f250c4d9351b65689a1ae384a294929a4741c8632da26caa855262284264bd4041cc9d82e8c620c3b8a31724d4c08e903a15e4c83190223218c4710b24c4f8ad84c93e4d8b319226a9c8479c2538438709664dc3892520e5e4988a3a3242c5c89895a172464c91252f248d3b13d2162aa8d92f0b951c8f96b50c46c918b315a1c4678652325150134409f565172f246ca38ada46504b88539924e429d3b12341c46d3523e474ed)
(br 153
(k 8 30 0x2eebda8e2946594531e5fc11ea18cb59c9d96b30656443ca193b3a443d2f0c325e238a1a96286418ab11d0bd53c879ce2866a92318f28a53d070879b628a83897a2230c518a2a7651c324b4a3a246748a7ab69a8a18a1a5e92829e4d94b444a28e72fe2aca99973064f4928e92b241d371451474445c8a3a3a35cac8c310148c9293b57c53c504713024bc8e8d117a29c5c93147c4449894529a4bc9b8e323a355170bd1724d45585294e1ae5183299e62c9b94516619e4f4a7a4a22e4f4e319124a35cb38c32e24484ed796746591f11d40428ca5a861262642aca736c494499d28c89b8a2abe56422251861a7a5346d8b943c11e8895330669c5596b2be5144c8d528e5dd8f0cb45c404aca5e24a6788ba768586a901155286659492162025653712f23e9e85ea3225e8b8539d230ce1)
(br 213
(br 112
(k 5 13 0x2aca514e528539329784cb1e1a251868a3621ca6853880a36598679aa23a5e89e90130c404e9)
(k 9 31 0x14e49d0724a524d117a51cb889322210a5c8cb2022e2a2892a8224e8f852a9e11e8b82e50b07b4947694b1a249c429454c4276529aa24a45cd710614e36c929420ea10e928d524e298fb0bd10f24a7691f17e222ac88b8d12aa57d6d15a284298a1a6251c559010db35c46cae94715a22e535310c91ec14c768991e42fccb09335c6d8a11312ad0b049a164ec769aa15a294344ab11e27c6d83a932202598299aa938e211f2166048c972126558a115a29c9da6a1271195649e81d22480911047a1e838ab0871467d8b311b29c42c539b621649893849a16294ed0d50db41c7d93e0b93b4e930c534719474741c636c3989f1568594f30a3ec7687526a50ccf13105197276835525191246224658ab3b44fa1626238c6b11f53c42c932da13e7d876a6a33c345191454046b83b44483b1561ec3596b47c6b95b20227c7d96d1234d4888e928a39c8391b2766183ec8d9434d4af8ed29a8e89d93115a284448d70d6474618e91f624c67a2e08730c27a6a95a4d4285451723a4978619b6186688569061a25f87d8d12fe41c6792f17e5143b53d216558a7966938aa1011650a6a195a45c4c89f0a79b645c24652a6a53832a761b63a8494329727688ca7a08e90e27d430a629c6d9c61c6404478e2172af828ced19e2862991d1325e8769012ac27c8093535c51c9d98614a2be33cad08f30c33c478e929c9788893e1f655a4e22e222718d721e4986a94517a14e6d887a6227c9d89305722e36cc59c61c69382998625e558cf42c630bd11213e1e4618bd0e23a89892624aad85ea8a2646885e83a99214c7d9851a22a84ca7a2ca8083450b08f20e619420768d62881509a15c4c8d116624c1a9ce1662e43589314e2f4850bd20c1e4bf0ed0bf42c21501132558388db14629c53c8525e4948e8ca0ab21650c7d95b28e30c2650f29cad0bd12f45c7d8791063445986d91e718768d73549b))
(br 33
(br 141
(k 7 21 0x2acab2fc264b30bf45c7d8599da23cc88559aa30c2fcdb09317e5c8558d11724d8598871063243d89b1742cc294bf19620c4d8d111e3c847a8e18636ca10ed1662ace910108f30c978991a2568319251da40418ca529c45c8f88b97e29c6d89b38c4bccf)
(br 156
(k 7 17 0x14223c32c938752f46d91109b24aaa92f0ed1f69a8929d211e32cd10753842fc650c692871276474889471c2404978db1264d43a9320e2246318cf136246929a12aa224ad08088f9a2388e107230c8b84c8e129c32c8912605a7689b9271c22fc4492f22e328318a72b447d250fb474a509b1561c28f94317e2b4d5)
(br 51
(k 8 26 0x2225288f8e208ca9e9ea4a2642b44712526c50d6b29a0f2ac84393d1ac59d450a560c1e48589f32c1ae92a0e08e344650ad143294db0c335436c569111aa9a89292330e4752f14f30cb687b1262ac6893129a27c8ba1621697830ced2024d853d2556435d1f15f0354951919e24a26ce30c33544bc52a6a172294569b627a1c49794517232af60ea2645397e14a4945146309a45c294711173b429c65076a223a8891a724c1c51f19e35447c97a160e22b46586538c514a18618ea3548f91941c4945690b26a50c8c91f26e17aac94d0ea32c4758c4bc264a51aa534618db384494648328e22b48c8630e1354e9)
(br 231
(k 9 26 0x8890b1da3246d8cf28e336b589eace2224385fa021432cc444c320e26c30cfb0a998622471861a3e928ab0ad29c6593513e2865c4808a118641c6a8a536c55449435a7a6886a8992fd9f19f06546414d352d642c3ed4309190b36c9910b2629286dc550d11ec2990e38581088b022cca19250992b4b390753423e618ed19215e2b4d514e23e929d224a47cb39714bc4ec4dd431ae30c988bf13645c91852a3e2628592f0a524a0f685ab22861924da3a11223a8083194e2fc978ed19e4ec85a6a0a5264749c211250c294e12162649d84d9da2fca79aac3850c83a4a4bc4955f1431021264c94a0a718652ada136658539254642ac918bf0991d465a1615a26c33ca709b4bc448e313e1ae658498a60e23a88892520e5c8ca13224c8f9d213642cafaaa07532ce110112663cad97f2be27c3a874a3e564564c31da42c678bf4d430c5584995e27c5689799e3a432cbf1b66a83d89e9f62fc6d92f14e5046889934e25e9286d87b2fe38c85ad6a9ac628e4c9250ae41ca785f17e24c8f93b19e9e8618990a6858a7b0a10b4946594a28eb594d04da4a748a78bf23e32c7d91d19ea18768cf23e0f68590e15a2943a87d9966d84c8ed14e33c9d9232162fd350af23a9781d49918633c479c223e35c889430c34948b89b3557b05052f294679070aa13d42c8384f8873b45f8e310b4bc4bccf4941964c9b617aa68708ed3a433c2aced3541b66589313641c5c8ab2be30c4f8cf33a534478e919545)
(k 9 24 0x3a4174388aa6146882a9961723289295a15a3253503295a8084085f8ba1945691e26a4c8408db10e3a4388690ba5344f839192384a28995940e40e4ad0e22e46486a15e2aa9e865a4a2245696513d0d414cbf202264bd0d125e0d6659192ca10e29cad1172fc28a2846b4041c45716b36c3b49909922e7094a1f62fc2fc9319618c578ed1361f6679aa2165142f57f1712fc4dcd729e15a8f8c09d220e3a4c90ad1b68e88b99e4f42945f99927a3a453d354042949293b20e45c1949b0ea4d44651f16b384404e91aa23e1029b8c32d685ad223e45c26d251aa4d52f06ba862d22b50b23e1366a9351693842b51d0d146424c710c90ca1d4e309b4045a48884c8c342c9a8b49c2354a511911947ca199b0c342c9793b13b33c2e4e30c93b421692a621aa70891a02ae8b889b9c226c8c8712163a4648d712f4054567c23c5692f0b2a0e4bd0110751428a8093223e6a8619ae36c3541a9d23842b44ca3a938d713285892a2241cc28655ac8393d29e36c4c92f47c5694326a2324989b17f33c324ed1c627650c8f92f332b886da3a15a4d4a68e923a53c978bd40470834e47a7a4c49a96b17e32c3c83928647450cdb15d222978659c215a4094a1ae47c5697113633cd55ec0251752515a3b42b4b90ad07e33c978ca26aa283890b26a174750a732c29c6790b0652b49912f24a32cd10350ea32c8897a24e4641c54312f42c8e853a4a27a42c8c8721b64bd5310b38ca512f1a23a4e10ab17e20c9b88f9c232c888e91f618c47ccf20e26cd558db1)))))
(br 18
(br 118
(k 7 24 0xe2324a288309f49c4d83293213649972174194a729a28a3244d087125264d119613e29c4d89315e61849c6d1325585c85d2cc2aaa189323a1464d8c3111264558cb1d41c4a083926e3253505989b324850c309b2bcd506b0cf20c28c8393632c2a91109f214bd04c94e0e2938b32be52830c9887b4945e89393625e878a509927c888518a729a4ec5984738c27ccb26a3550b)
(br 106
(k 6 15 0x17912622e8f87524a1ae4d8559c21260bc4d88f9b621c5589f30c578859270be50ccf0ad3a52708e53ca293b19635c4c8d11065b42b9431362b4fb)
(br 128
(k 7 22 0x5748394646d1b4e4a30a21a44f90713618c32c5d29c5554d0394445f852a9e071294fb0c48e126253c88942514552822363ecbd02c94a1c4990cb1461744c9b528a33c3694d0a5214d10ab3a41126194917a504c289b2ba58cda94f0a633c5394d0a24c44c8e315d3ecad0438ab1a21b64c8e917eb29451ae1a44f87526a38465)
(k 9 28 0xbf0a6174838e130217a449832225b4136136618d7224a18e123ad088f92617aa2849d1f61444449c5338c28c85849c75284c28bf1b63a4a291d29c29c5e94151c26ca19f627253c838fb0e26448c80d2223a4a0a6a1944d41923a92f10e464c28acb02445251d25c85c9251346d4ad0a70e242c5690722220e4994a0c925e8583ec9f192718ab1b6042c894951f30c554a194a17ea283a885a4a2945686514220c2386597e28a558238a347c7494e23218c8592611232ca78db14e232858bf0a72e474883992505355e429c2e50b26430c134a50722b4538cf0ca156928e1132514d10af0ab34445ce309350c3a89294b14c1d442c4726421649a6a1c63188f84ca16538539c223e27c45d0b21e216299350cb384a7ab224623627ce32164d4708751ae06e8b8931324388f8529c6074648b9282534389b629621c18c990b59326d8688e214ea788fa824c48b95951c23249d1f29a56428d392222bc49d070ab2169a8d70d70d6438db06896323a46483a3e36d5f10b18c4d48393e384c30bd2962fc718719b656443d3912641c9b11f0631b41b5192625c49a94313238418cdb08321ccf0c93a56529c6593109621ca28cf0472845c85597a2caa0897939344294688aa0aaaa833c858969285595f2aa15667a9e0a54ec67a8623e33cfb0a726c7484d91922242ca096b0c66d853cbd1a249c5308394a51418d39123494aa829d1f42c4d8e930c1965294319e11c4996614a21c5988317e0d44d852a8a47c348bd0a71564287519e4c849d1f2621a242cc30a62e4a284ca4a3ec1e46d9c6388295391d2708439412320bab89590ad444988710aa1a4709451953d))))
(br 42
(k 7 15 0x4f8d511e24c344ab17a2e414d070e319e224ad1b51722951102e4ed324e909f2828087197e36c3445e8a515627c2b8cf0533b4719f615a33c49ca520214a4453506b36c3a88c92655447d2510f26c70823d9919224c8b8ab42cc3)
(br 87
(k 7 19 0x1011351922f4a68ea2c91e538a310e1c23c857294345470d157c3848910724c1d4cf0a53b449ce308394e405191352e449c7d8504c313e3245c9651961745686d22e358891a238c710750e20c653a4a1f6494718a726c18c478831b632ca38679c226cd5)
(br 24
(k 9 24 0x1e42e8ab14e1da6a8388ca2163a8ac8d625e9a8508a51aa6d89e95910b3543293626a136538532fc6749a89b23e3556d13127a2e2449016942f6618a70f62e4298ad34a1c89e92546424c24cc31661364f8ab0d12fc26c5f94e14a2e23a93214a47442cd732c53c0d85393230cdb58c5f8a726ca68891da1aa3c84d00a05418d352862e4328ad09b0d4b686da32295810bd0cf354e10c30ed4d442c52a4a26265898a861562864794d0bab2867901125294ad06515a8889787b13132c298831262ac2f54d2221c84d4630ca3245c83536c265190538ea4f4568991b64d88586311e14a2e84723a1b48c8c91724d44f4991362f4a6a8a14a7083890b05d33c568ed355b103da7a2b45f85fabe2ac4946b19617e9a89aa9626aaa87693614a2b4650a536c4d47195523e4ed2f0ab132344619c204747cd54e424c2cced2027484c429d3742c42cc319f47c30d3908910b1d45387d86514e318351c635418ccf49c4dd8113723e33cb695f1ce3ec8392f52c49c3292550c18cb915f35c1d47690f20238c539361922cca6a3a1da33c498a71c64749e8388ca2e46b832a625548084997a23892a320ea354528e3384a3)
(k 9 24 0x71174288591321041a8b31360740d4ad0751345f818ca50722b44484d08f1962646a8bf1d42b41d6c414e3a8bf14a1c4719254e40d4294a708094a9a89e9aa3b4082508991aa3a83a89a0c8528cf14e21614e318e11d44d8b30a714a568284470e226c708ba24a2644c4bd2862fc598ad0354644daf624a3b41a995514498a717e3a89915a464708929361c4354891da3247183a9661aaa284c8a725e444a56c42b42847513418c32ce11323ec928e90a50d46a84795a2fc3889b4e44f0538992b4708711122fc624531da354650a71962b46a9a205e27c678c91662fc538d115a1a2328d71aa518ea33ca29251c61944c8518c929c8c8809a20c652828c5d3840d4710238ba14a3287107612c2b85a1920d130ca33b40ead88892f429c3a82d1a40d46a8b21aa2884d85f17e1945688214e4d49e8c320226433cd11422b41d08f15a268618538c61c48b85393224c7189b17e3244d54713533c30ced1a21125e88f9aa9c8328ad2cc37)))))))))
(br 162
(k 0 0 0x0)
(br 87
(br 106
(k 7 18 0x1d236c1c4bf1a222c8d86d8e2a78c28f88b2762768d9ee32c5e48d99e14223c3a967276618a78752665646ba6e0f76d4ea9114f44448d8ab2c64dc658bf26c2e52522e0cb26c679da13611f53c4f83929a54c6793b1dac89c60c341c172439c622c47c8f1d21dc388719b63cc6b85c8711a2294479ee19e38cbd0e926c3b43b9921c647cbf49c27a20ccf1421065e8930ea23c47cd70c349c4d89ea2e48c38cf71d24dce1)
(br 92
(k 7 23 0x18c9323e2ac4f8870532c49aa661925387116647c45d1b1d4445551363ec688ad17a14e2c4bf0b31d22fd3d0db23e29c7495f24e26c350851ae4489a9da13216539c850db554568d7166136749ee0f6264838b2a32678475512664ec9e91f1ee26a6d8cf24e978b59651a24445889f25e2fcaa9c619e35c155271114f45f867a3e3ec564f711b1ce768768c910a2b45091127a4cc9b0f71c4718b28b248d25)
(br 113
(k 7 20 0x1f61c48c92f2f468846471116444a506a2c46d852868a326584782ca4e9286594e1963449b02a9270c66d8ea738ab25e254768830bd6644d89f0ea1f6498498592b449ca514229c6d90a25eaa8939192223b42f449a3626c4f91f0ea5981a2978615540b4a50a546c3456516549c8c8b10ea29ce10358429564ec458db49c1696d2fe2c4b5870a3612a8c84a8568a71169388541c2cc7507532ccf)
(br 141
(k 9 26 0xf722e5043a8e223c538b11da33ce299529e0cf6149d93728e5242b8b149c17e2a8c31da5cc918cb4d41629aa722aa4d89c8a518633c769951625589a9c20a51c44d9952643dc7694f4940e233ca78a72da54431a760e28e93911d1964649b24e58c17e388f30cf11c33cb30bd18c264751f626a738cb0cf1a22946d8b127629c8c98624e4d4b28a517e52ccf98115c5941f650a6a8e832c5fb0aa784a936d887686314a53c658c30aa52cc099f0f7465250a516726a5349ca4e5948c8a6a02106588648d117a4bc255672aa4d4528db14220c631852324954f0751c414e73936b48798e71f630c18ca7151644aa89b14f36c464cb23c594659353842d055067a6a4a8539920c930c7691717aaa84a93626a8c8e10bf0f25889915515530cd105523e0e29a90119e1f6588ad1323845e84a18633ca1059a4e15a9a9191363846887b132325850538cf2545889b0f624c4c8e1192b2851c57127324508c32143b4678f70c90ccb59312963ec49ce70e22fc8ca4a14e1ee24cbf20c3b4599650b12f420cd10e2214aa89b1423844c91e16330c648e110a4bc9881d96226a679251da26c8b99613623c7d87d98629c23cbf1795544987099e4d411c9507226415c6194232c750a11f60da769171e622c5e83b4bd39c2c46798617a2545913224a68956da9531367b91f22e29c3a8ed1422c44dcbd0aa6547d8e10bf3cc2fce70d117e6d84d91f14e648cf14d0ab17e4445e8cf53d190550cf23a1da6a1c22c4768a711e1c4c30b324630a558e726e3a4b38b12ca26e5f8fb0ab36c464c9088a9a3b4678a124651ca09861d214ac18f71b62b42b4cf25e2fd3549c36c768931562c4508a50e2988b58ed2f2624c09312725549194b49599)
(k 9 29 0x41853852a3e6188c9b626268893a4a23ea68539f61ee4f4d71361f636ced22e6594d24a444bb95f2a641c978fb1664043893b24e27c4642950108f2c4295950ad0ae92865a6636c5954708f57c428508e2554154e130c1c2478851662b45297a0b145c568e923e2cc4f8a12766b8539921160d121e938a72320e4b18e126628e809863244d8d7224222404c311941cc295525e4944d88c97a35c8b8c939c20e43c8f26257c8889913e26c648cb1b67687490724a1a232d1f3dc344404551d24bc8b9250ae26c7b8a72fd370a30bf30d3515105f9e64942c8d125e8f85e8a510a5347092f1327b9331b63b460c9b0db19229e4bccb1ce1a2808e10e72f4264928fb2024ecb18e90fb444709860b24cd174dc26c748e724c29441c5044ca02564988e91625f88b90a4cc768fb01faca4c49a89932c32ce10710d639c3689897e688658989ee928ac90111f2c4988ed2224948b93f0c639c465331c261b16558cf)))))
(br 147
(k 9 36 0x4ac3ec739472864f441c2a9ee2be6b87390a42cb91e631642c688810b927650d6536c36c950a3b06538cf0479ae43c2f8cf11123a51c748f72864085cb0a19e5f90b14221e0aa5f9924bc102618c92542e44a8572223849789b08f494bd067aca6d89291f1e655840a6aa98618a99ee35c6d94a1ce5985390b23cb397f2b60da8f8772ee4d46d887b4e2645dc3297e21e439861a25c94329a15a5586d8bf5242165fabe65c7085f11f27c42cf709f11e5cc958ab3cc2fc5897a2be5988f88f3ec29a8f88f1ee13e889ae2222225f92539d370ed0ed2f4528e70a60cf2f45690b102294c79a21dc2cca70cf2ca64853afe0f654c5890b47c1a2479ee19e2f883972116494678a72fc344679b6718464648ad1c24c4a49791162649a92b2e639c1999e17c2160ea494409167b84599e344529230a6264bf14328e7185cb223ec47cf30f319e5981551f1f6294b104c956b38e90b936c57cb3847a0e42c23d0114211e439471072562625f95f33cbb8db30c2fc4785f99e3442b9471d24e47b8e32e620c7d8b31b62c433c6324626ca725e8d833cd11562143a88729a2846485308f19e618678be1ec14c9f13215c30ced0c63ec4d8771e61726d85c92321e6b88583b8d713e618ab1f60f26886313d3b42fc4394333c8905fa5e1a2679c6384d5)
(br 123
(k 7 30 0x5c93705ca763253b1254c4558a712669ca096b246664a9a16216bb898b1624a398a8a0e24a8c89ca3a2369a89b2fc39d2f0c90c94bc479b625e5648d907276718a392f32c23a5f88c8d12e4588bd0872cc4645c9c632ca1a3e0c5a5646d0b2fe51c9192f1e621c4f91f17a38c6589b3544c42e5472465345293519626c47cd50994dc9293b35c48c8d85f0bd23c589c216535c928569c2354cf)
(br 135
(k 8 31 0x9d888972204b68c5a0e4bca189d94a26c4f8f30a72fc17253ab242c29cd10c338430cbd16632d39222534a195325e2945887b19241c23cdb2b62645e85f0ee4044f8618a720e3cccb9432b642d3b0c32e429c8597e2cc4ecd706191e3245e8b320e50c4fa662a241c58885ab24cc70aee13e5351f4dc1f62fc6595b28e4f4890c22f436cb91264eca18659c26a8a98bf19650c838e71f68e85888113b102564709863245e8b333c2ce5946589b292222a38a4a9a3ec6895d2a2276bf88c9d228e9c86ba869b8e712633d31)
(br 133
(k 7 31 0x2ee5647993111635457c752923384f0c361c2f4611a22e44c8e32869b8798be48c26e6199633cbf13111c6d8870a98c38bf46c67cf327a19c0e92b1328f9332864d49d94e18c61ca19112760a530c599e638c6793e0a74c5470d526c978e1)
(k 9 28 0x24a54c3b4e314e26a4386d5192a64bcaa9354ec24a739561724944c8a72669b8588618aa4ec6795357c3cc9291114e9889a8cf18c2f439cbf1b633c658a710ea1871867a32708478cb17e33c4ed3335c26a47c550c66a8c691f23233c838fb0c647497861a6a19e70a3611e1e65f9369b8b928659ca38ed22224c4f86b8d11322fc79a0e20e9d88ca4a0a541d1d03129c3b4632462ac1c65f9ce38438c50d4720e4945599e28e47cd50bf0c328e17ccb953166384cf23e8d85f9361ce26e1868da0e2fd5f02a8ab4749191b24a26d2f67c1666788da0e4bc658ab1c64dc2f8a5083a6e478619ce35446c2f96726e17a979c226a30c8e85f19639c7115926c4f81d28f9231f6b68889aa41c5c92535c47c539371ce26d310c7a3e50cbb8cf1ce1ceaf8e303929c6589b2fc370354891262acbf2863b45885f9ce21ca384951f0e74746a8ab27c17e8e94e17e41c9b088a6e39c839672a626c4790135c47c718a713620c73949156988978a718c35c7392f17e3545595357c2c4e1083a86284478d523e2ac598e333c4ec35c7123e3cc918db13730c438bb94e13e318719ce062a988c87224a4d8458c329a21c7393b57c4949aa5e1da26e8c88e9c626caf88e93e18c791372322e47195524a17c4986b93e9888c9c20a511e4941c8b1126838e72ac22c54c3133c47cd501c29c18c9f17e13e2fca508b1f66b88f8b113b2948f071a329285f93610747c479861ae709230bf1ce558a999e23e444d508f17e186678e125e47d1b03894a0e2b28ed14e18c38ccf1ae1cea189b2aa4953113d870529620e68088c93e24c7685c93147c464ab0e71334652506548c24c5f89b2024ec24cd71c44c46189d9ce8d85c88398635c1f89326229c630b91b650d2f05c9ce57c798b113e30c5385fa3232c4da3a23a13c9889f20e2fc8f84daa220e47d1938c46c719c22364c46b898986384cf1351ae4dc718e135467))))))))))
(br 54
(br 105
(br 92
(k 8 21 0x116184bb2564c4ab09933c2ec6883a962578264d743ca18679f62165548e90f15e2c4bf06d85742c3d93523a094578cf0d6638e310614521462488aca5d4445311a20ea44898a4a4d422e978ab2462226d8bf12f43c21d1d19e3dc6b9321321ccb110f1027494e688bf1325544451d0bb29c4748b0bb17c9585d98609e3b85d861a0e4785895e155264c70a720c2c42c4a743c2c4354619763dc5788356c23643843a0e29ce31551ec4c4959564d89e89293238ce0835125094c88e111d214988f71d2444a1)
(k 9 29 0x478c322e508a299e3dc1d4d71c619444428431d071e64442ce508774dc1b650aa627c449861428e83a53724a3dc3291d1023094f13d33c9784c99618e4d868a3638ca70428bb09e53c4d89f24a31c978e3196508db09b3dcab077136248618e119e2ac328951ae1cc7184926e32c8b0ea3cc8389ba022ac5d91130c154cb07531c14e618bb4d47184a99e31638c9f09926c3a483126075284891755941c624c951c42845653d1761c4988e34943445644a9012622ac91ac6224348712142144c8925785d8af2224bc639251c62ac6590e20e2642654554443c4c88390f2247b90b19e20c6585518e5c4224ab0d2384888813544044187108f2ec3448923a43c2285526a4943454518e1d4718cf0d235c7488109927cbf06594e19e618a981f68e92a3cc989250762251b08928446c8308915c7184a871262494ab0f62360ea8e93220e4995e14e0f661a8a3dc29c3cc3a95e30c4393610e33c4989b0cf30c8b0871866b87198b28a1cc9f07114332c4d87511b19ca98a290119e42c338f726e7988b8c313e6b8991c65f83d898937286798550734d412620c4d8551cc8ea0e186408515070c33cc4a9352d63848b1372ca888398953a50f0af1565943a4bf0af4c42bd7b2761f6444cea3a15e9a88d98624a6783d87154c184749ee28a3a42e91115e878679c224a6b9765883987d9124c4c099504b3843a81d45893d32251438892ba8930d23441282488a18e2e85506a4441124d8c74940654f4a09195149907d9252244f8691a21c43d8992bc2bd5505d8f727c858cf0e62ac348512222bcd509293e2ac0bcaf0b2112188192624740cc710e11a443899214114405810ea5d4889552841ae444a39623b48090711e33c8d830ca10ca35cbb0509623a84d9c6142708ab10119e0e4b28490b21a476941222564438bf1561c4c70752bc1766890a10a6aad21123843a88b17e262494b11423dc67850a1e3544c8ab184bd))
(br 93
(br 162
(k 9 28 0x810ce1c48e88e9960942c5650811742c51b0e94d44c4329261620c84d88a1ec2048f1810d432c23c46ce938430c80a0e3dc3a4d71812e4a109b13e194f30b91863844390a11630c6b8fb25430c10ec09725388e917172214658a1186648a0870b0235c209a11265c4448c9354354928b11426884d93f0c738431d2700d43c49ccf1ce4c48e8b49ae4bc4285094e3dcbd0870ed2e44a96d11b474c090b1ee0bd53d2f18b3cc464d526a3849895613e3b4998fb12a30c8783519e10f224d509b3443448f0359622f47b8391b60d4988512ac1124d91d19e2ac2f4d12142f45914310e4084d8be29c2546a89f10214e8c84f12632c27d1d21633c8788517a4c4c90711626b8674893841026a95526a474e48e126250c8d8511923b44749b09f2360493d1072c474972a88658c30458e21a24d8b921c2e48f09398650895a1610e6782e4890712c4798cb2fc12626cb135c2f42e8c31922ac3d94e11e4085c88d8e22046a8850cb2846b90f18c3a46b8cb19e494498b10ba204558d517a324390bd172708c21ae4c44f4a11963847185090219630c9f0d729c2c430d2522426c708cb26259483951202674538870ca4648f09b1426885886b2aa23c4f9e6302748b89aa0d7354950c332479)
(br 106
(k 9 27 0x10e27c8ba4e748c729223c9291f30c30cfb116449110c91442c96908918430c4d8648bd104b88f21a210e4d8c30641368391723e43c678ab2162fca78796040e4768c30713a43095e0f24ec5e8310c2112618ea15e3484a91135c2243485e8e2324288611ae428718fb1ae20c50c6b9363dc578611467087b89f1541463dc479c219e619071162542252f22236c504e9047a4e3dc458951e45b47b93622236cd08e91066386181924a3ec8b96526a42c4a89b2ce24c7b85935c5f84a89b2bcbc8448f71d241caa8fb24a254bc8791a430c712b421c4bcb39c232a7b8db1162fc384e91926b43c8192b227c7686110a4085a46d87688b2fc3191108e3842085a48121c9f0ee59c3d8830871b656822456a0e4d813c4da5e1043d8831c245d33023cad41c9293f26647ce909f28c45c568569b622c768bf0ee1864489799e8786789b2141d236c5f8890e262cad35c26c519231161da4f8ab2164948b9ee0429ee034a30f71dc478c208f36c23cab2bcb9)
(br 141
(k 9 25 0x2a8af05195a4945788551c6496315e53c9a88b504888d10cf2c4b90e74c422e5c8e7262aa8438b91a416d21d272f45a4524ad88f22e59c9794f2bc3a885262554a11271a24489316519e18741c7da6a53c428692be4c4a1a3a1423a45196729e2d24988f0ca45c7b9c20a119e2392312b2ac578a89f61d228ce108f36c2c5170a339c18ca70a742cc30af9d23dcc794f1265542c4bf25e4d85882c4af25e2fc809b52868e8c90616542bc6915328468830d1d55424c6193613628ca1919604554a1a9e15e53c9389aa3250d3b2624a854426d552e42e4610222c40ea408ba2f4215b51d22d23889896d154445b10b6b6a9c89890b18651c9d857acac085088a2922e5950568db49cb188ba625e4b895530224e858aaa764e52515128e445190c91123445096525411e5c919322708caa3ac684385187b07b41cc31da0ed2e4c90a11a43246194e2ca1725690a15530cbd0a3464498439560be17aa78e725e2fc9b165384c7)
(br 113
(k 7 25 0xb292a8e8c708a2fc978a30aa1624d84db0223c92847b2a12a1111c56524a26c4f8cb2bc554bd0c91a412a4389b0872c4ad0bd99636c6482d26631c518694d426a4a9172844285889b1a260421c9f0be1f62a88f0876544ec4d97a494428ca0ad1363ec6896b4742a9250be1a46488f142408194bd2aa9889a92517e1a231c891920d441ca893e10e888831251252b48b1511a24289aaaa28439c9b2e41ce5691714228ce1)
(k 9 28 0x2823445fd252e48884514f154b88408e915a2ad631811d228c76ab23028e89306895a4288e8f20e25e8408d20e26b868a7228217243a6a0ca8086189b17a33c5589310a404a10d122230cc902a9865b421c56a3a2a2d288509e97b21c538a12ce5ad2725e10721c9f9112fe5ac5793325e5659504aa4e4bc5e91e2cac68b2873986254a3058a4e928928c323a98830d0718c30d0b0aa8e2222569331a235c7b8fb0db60c8589a91130c1d4938e706a5ac9f98110a3dc4790b2ac2ca838c21b6979b1045a6a47ce918145c0c25a4859b64c4c086dab245c7d8d709b30d252e430260c4488522e5c89797a2b42e444a3a1d2438790bd142555390bd24c558d10b93240e25ca6a1266b8a093921e6198ec58284c715a045a86c58e92e4e10db594594752e45789b2fe2ca6184088a0b4da8890854e44c4e90c328436ced1433842e4cf1551b67983a85532426d2f0fb0fb31c174f330656450c3aa2259c2464d9d24e49797a112384858d12222e47d8812ac31c21cb91c224c2048f03910226c919591da24c708711e63c8891942ac5c91115e26cb111f1ae404a0830a86202539390a73ec4e4ab21617220485a2214e798448b91468c84448136245a6a1692e4588d71421024d83497a10247c448cf1462844f09b1723883ca6224647cc304dad2504b893127a9f8b48a12bc2bc478c32be3ecb2871222558938d71e65fcc38c70a650d0b1310b92c434889352142688bd1844f458a72928619391352bc8889aa5e554858a31d250c6b89b25553)))))
(br 99
(br 92
(k 8 26 0x9ea8204d8ca3248cb6233c85855282568989691c4194872aa1da9a8518ad1d45a4a091e06442c8f1ee50c64a620d4738e30aa33c2696908210e689912aa4d4490d122426a249c210e28c9a88f09a644aa8e13a416542ce11ce6447b8871da0ca6883114e4641248904a144389452aa4c820c194811d23b43888f0aa5545e89926a18a220995a4a116d08f14753c6da86224ac8af14748c6b847a0e2229a8a5a2e13687821d3533c21c50ccf57c494a197e15a8f8538c31372b46b8992d63b46794109b45c8782b4811328f8a112534426e9d94524a47c4c49b50c45c1ed3138c15a618d10ea43a16352136568db36a23c5e9311921551911b2ca708264ed3a581023c810d215c6bb62324678af1321c47b8870321043a969169192a080a9a2143594e11420623851d064b624489891155485)
(k 9 32 0x18307521624e24e6193708a5788583595e9a867a4a20c499421ec1c2578ed0af1d4d528a09360c9b9072163444dd3524a354ab01d471b066bc3886b0aa30c6d82a8f2494419425144988f222204768a327c42c9ea820e43282bca11454047b9d218c9391b20e1ac8e8fb13528c658e31352bc3b86b90629ea189304722422425284b28618d115e928ab14526c35c852320e43294e0d7384870a110e1396046aa6a1868586aaca5142bc850a150c8c9920a7264224d512423a3840ce16d752841a8ea1a44047090a514284c488a4e42b250a4a1c228c5591714e2c8809da232495310a244409f3a48509224a30c4f8e3284710a132406324c42cc30c33844f4690e2508f20895143891d264224444991c21e46509f1ee20cb4939072604aa8cf0a242c578a32222141c2448ea6a97a1a20ca1d48c90b1d21e49a945404388c91021323442089f28c6b9312fc38c6190b0d60a130c9a9251aa2144089908732a8f84d49c1d5330fb1272bc61a7603a93630c7924a324748d110a204a71ee22e344928871861c6858fb125464a18618e66789d8af24e49455885282264688711029e820d650e210e4ec888809869a88513220251c328f710a5549b13546426c816a433c1e5010ca13243885135324b888390252426cf713547c26427c4d9f643c998cf19247c5fa8618159467935464194d147414c7d83a52729e9a90b0c329c028151270949d8992860494d4b2a3a0c61099502232a50850a4a2048c95510a354389712244444486b06529c7b9ae11728e28c27c7b0a74dca09532363a45e9362842a84d91e49c388bf0d747c23c428ab0811b6a184ed650ea9286daa617a6591b08d84930d1f17e8587b89f20c26c3594347429caf047aca2150109b0ca204e34c4ad))
(br 162
(k 0 0 0x0)
(br 81
(br 106
(k 7 30 0x5683a91e8587706327c9791121e5c88311f3ec3987b1e613e4391915936c0ea5f93608f912619331064448c8fb1b6558879261922e4e30e32f465849cad2bc20c49cd1102564cf0f71c626c748c91f63b44f8891263cc658cf21438c2e4619921ec6d8cb0a24444f8cf15e2f42d0891864c847cf73026b88c8d70ad15e678679863a47d9c203a936208e915e18668868a3218633d0b0c226495)
(br 113
(k 8 25 0x4495e32c594bd0b2504308716d4938e12c4888a71961c28e8472324d438aea0e12c53107526c4285684d962688b58bd0be42c6d8e10890e12b4cf1273449888f08926c1a86890a248659311c2168688a719e16521d2711e4942f8852623286782a9a23848117e0ea1ec344870be17a5590b1b61025f85ea4a1ce3ec9f0d14ac9a9720e11d43d89323e49c9a87714e2e4559420794742769a91f1a25c85f8ea284988453243dc8e857a6a25e9daaa15e33c95)
(k 9 28 0x23a18617273a6a26ca19191e615e988aaa1e286938739433dc2f48f0b92142e4688b10ca30cdb0c332c21c3a8f714e6b89892315924e738c319692859cdb23e3cc658aa9868586b8bd38416c8592a10b30c0aa57962192738578db29c479330b13445f89a9960c626a2a9ae1ae4d8589351a2168ac97a30d591b64ec4f8cb26a2fc5649b1272b46493321623c6baca2641a26196511f1ae208e71362b2658bf10b1544c92a21429c10492a1621ca189b1322f4738cb26614e6baaa27639c6b9ee1111626b8bd1a230c7b91f11f5544d52f21e11130d0b075132494688e72fcb910b26a276aaa0210108f42cc309b2c43b88793e2fc558b924a19342d1f09b2bc738f70ac9862e4e09ad34639c6b97b2ba525271651722ca88a329888090b1ce3a49789aa3270a6e33c272444e728623c808810be1ec49cf71254bc4c8919261b68782f9563cc4448790124e192264db1262ac870f742c324979431252865ca3e1026786d9c22b239c4dcbf14e18c4f48fa1e4442ca879362723a84d90a2e423e9389aa02ba89ea7626a47d5511f1725ec7393d2664ec5f9234944dce130c2e47b8a199e30c9893947447c888888e74dc444b90e70b957d4311f0e67984988723c13c8097e09b2c45c8e7126254478991942c5250730f6679aea981723885f93547498aa22a27685c94e2029785793117e4d89babe49423d4314746413b2bc8ca6a4c4a19250ca588a8a3e2761e62b4c79772be19c4d98651c97a1623a39c619430be3b4af88f21647c8710715118c2f8a71ce4bc5f92511e47c8c99e14e1ce5f95d0ca25433ced1423ec2b46787510a6b4858a717e1352b56b1924741e4a10cf18c29c8f30c4c8648be1864d8578c319e214978bf2f42bc9b84505a12c9791f0be26c5f89917a192558b134430ca48af49419273841c8f30c2b4bf0e7194688d8a4a4749597293815a57986214658c799e3dc6890b3851b)))
(br 135
(k 6 18 0x1c22649e85395a24ce882d2023b46783988f1422145e8c919e4d511088a6e32d551374bc554b91535ac0e2aa9d21861864796b25e48c8c8931ae39c67a0e11e2fcad9e612632433c951322e4458939da4dcd5)
(br 189
(k 8 20 0xb911753c988919b6474659361b654c54cf31d22fc678cb1928c8a98d119630d6d2a635c648ad2027384d9b633c6187b0f2938988ed45c7b94725e41c474b926c6193b0cf17e3ec4da4e17a4944a90119e32c68a32d389391e254768b119e19e2992f0cf1ec558c954c6d8cb18c1265e90118632ce108315617a2c4708a113233c23cb908f25435d1154c618cb0933247515322e3cc6590723eaa83cc47ce927215d530fb2ac24d1118632d3514f0db49c445250999b68c8cb1111366b888aaa3dc4d51f09b4bc2226b8e729e2fc619551da32517117385370588d141c4d8688ed14e4dca09964c43452709f5549289297a21436c6797224c49c4d95326e24c5c87326236c65a2217a2b48f0fb2667085697e7185c8569c633c1d4558992541e4550d10e423c4d08a2fc1367197a1723884a8c21da618c90d71c233c6191124cd5)
(br 153
(k 7 22 0x2a647c978d117a41c6495524632ccb847ccf38c9d88511e3541aaac8a79592e4619652aa6544f5531354ec1969aa3aa884da6e1ee92838a6245c564c59310db2e4ba9351264ec3444d4d71922555319e19e6a8679c622224d1d46423a2292323e4dce1)
(br 180
(k 8 33 0x24e26c3588f8d74dc1da93a2e0c61c41faa633e3245ea222228e847d5320e2e45591146445c5e9c20ed2c44948b2a635c3d8c9172554418bd0f22a87689523a3246889f17a1624c93d13d384429862b445c979270cb47cba91d20e464798db51c17a76850972478a98345196d49312f0d147c9299e24e2ac588559c25b48ea021864acfb36a57ccf1563cc20c4aa3e36a3889aa3226c4988f1ce19656876ace5440e667b2a15a748db034a3e654bf1b555432a5549534428456a021896056512749408e4a87111929c9288313623c5f8d12aa168498b132433c2a8d12025944787b0d2114648750c926a1c4ad2aa4948c89b11d26423ce11241c23a9252f46d433ce121436c5882a99e3847d8ed1425ca3617e0b122c509962f45c85090a11e7085ca8224e254155351b67d85c9812da689551811272e52538c1642e48f12645c164cf26a384aa8d71d2324d5)
(k 9 23 0x4a9622642da9384a9914e4c5885282565b51b55546d53707692a21458971292d88dab02132d285b5b554436a938cf2222c45e975192ca89c8b115a63ce103092a3a44788915a3245e9a50aa4dc429514646d4aa981494b284c8a490a28e97842992136568ed16528292892a225644955507215546c46ccf17e4f4588e30d126c7692f54449ce91511c4136a88aa5c84d91b3840c8a70751624d842a32b189f0a723c19e5caf20bd162b188f1a23dcab1111192142c5314dc186238cf15613223c9b8ad0826881099646495028972384808d1162444870ba9311846886a32a344568aa2365b5550ad172344589070db26c26d112aa718419790cb1d48c87b0cb21c1966891e35c7486917a12aaa8350751325c8e10bd1ee32c678c31da428c61751a22b49890a1b61b6ba89f26e38caa92a3882e48511910a5699215a344450550b14c46c4b92aa48cc0893a22465251243446d8cf0a893e604678ab2e4618bf12a12a308e90953b43a415cf70d224c38932324d5))))))))))
(br 66
(br 105
(br 135
(k 8 21 0xc714e27c8e93120233c618b30892a23b4678bb166a2830ca50e627a4bd4523a10e709320a7344514bd19eac8688bb26233c4bc8914eda87089f19410e528bb20449c186a292710e5291d1474c46b8890893844990117633c6b10728a264950af36c2544c4264b35142a64797628e444c315e5544f5390c2508344c49114bcac8c323a50c5e8af94335c4486190b23c444bb0bb41cb58579b62226797213e2649e9012a236c7696512674857833c872e42cca511236c6584f8af2ec2ecbd0b9384284950a13a4d5)
(br 99
(k 8 26 0x9c8e11122ac619312ca56c4f8a389f42c4bc529c60632e47099e29636caf0e113d4e4928af032144a0899174384d512f2f438c679410c62bc498bd21ca128a1a427a52ae2156408b88af30c4189b0a135c38c8eb2224c2bccf17a1f6a0850a6225e7083a8a12d233c4194f23a25ec88e11125c8528af2be33c4c94f0b936c4faca14a19e979aa26e4bca791d23238c45cfb18643b9214e724988710d224c4f8b324e5146b85789921d0114720221c5589f2be68497853af24e4448493a41ac9791724e36c4391d222204988e91aa768528498e10713b46718642c53d011066884f85ca8e4c47088710b30c8395b0b933c6a8ab16619e5e84bc9f17271833cdb20c13e529da13e2944dd2f172d88358e31da4bc43a3a27a2244f94b35c3845c9d21c229d01083186404d16ac2ac4e59912535ca39011472464649914d47429c9f1aa1323b4bd12533cf7)
(k 9 29 0xb58619c23a4a0871102444768cb1663445e89f01990e30c9e94a14a6b90109916949c7b8211ae41c30ccf0a50c41ae59996254b286917a5044bc0c8a12e4288e91651427085e8a122449d010bb1722cc6188094129a2f5072366885e8979ee3cc748d523609e838539861aa67aa235c8911e3ec838e31d217c988cf0ee1125c8870d21125388caca156bc85e8e22629e835902102598598b934433c539861022e4388529a23844d0d113276901125450708448b9124a885c877264658811da7b8cf0e91725d86798619e1c4b30e11374bca706913210e528bd14e8384ad51246b88709511444ac5d84197a2ccd120213641c558a71962cc988d723a4a8838cf1a24bc4f880aa65085c8cf1421862a25c94e0c24787120214e7089793e13e5e841c993442e4a50b935c2045e8a12545145c8d53a4474708d732c35c8e9112cd690ed1ae1265c8cf0a526413c4f8cf29c6886b8bb32c21c33ca71c227cab0464672e46baa22cc14e528a10f62f46b8630ae1ac2949b2aa5ac6897f10619c5d8c792f12541c9191e17a4f89796622e679ee29e136839111ae25e6597f13e3548b85c99e2f821d0715345c6b986bd8b60cf05929cb91da444388d11674046b8951063a4af)))
(br 93
(br 99
(k 9 28 0x19ebdaca15a4c45fd2530c565550afb0ea7850d5547430d3b2c60b966585199136284318510ba40430c750f66b82e8cf34435c4bd7b21c30c5c9120a35942e4892925c44ed8510223aaa8873240c44bd7b0c914e42c4493e0625c90f23e58c8c94a0626a8528812325044f8cf1724c54506c5312821ec20893232444e91121c45586b2e23dc9784d9460628e8a510e514bd2ba14607230c26d8328429d01082186748d113d1a2438509ae1a48c85053d2e4102a091108115a35c558cb28a35452a7a174b89011923a5650db18628c8f84721635cb393d10e1a4388b90ad14f0365c84719627c2ea821aeb887b1aa3a826cc92f4294ed5a41d4618e91561965284f97a1442c8b923617a6a8d11127089194e2b49297a3ec2b4c303a986508508be1d20948392f1a4595111271429e8b30691261423a93614e30c2f8539ae26c6d8b32222b563056aca2885e8e20a12ca6190209f21e61a8a1865949e89b11430c8713d354224d120213630cc910b0cb27c224a725e102228e108147c665012940724d90b14e6d47486527630c878d519e24c418d119223ced1e46646b8294a10a55042950149c664e10c32caaa829488b4a385d114135428470b6a3441a29399224a9d829ce150c28427ca51d22f4a48650651c2b28d11929881e51147539)
(br 135
(k 8 20 0x20e0ca20e618d112f3842f4b898921c32ca50a536c2859d11d2e54508125e5654d2221ae1a45c8db3a4172a899230a1886b8db10eda8890d21ae8091103290e688db0d1204554a10712e48f08139c204cf0f30a897a748db19e30d450c31725349791111f2be5c4a4aaa578c90b914e52aa60af384294d70612e4408519a22246783492a1124f84fa8a0aa59883184194b914623c28cfb0a22046185191233c2249f1da11e6884f8af255510e91aebc8959a716735ca2ae21862bcc93540bd384d50e218cd49b50d52548e93119228539)
(br 81
(k 7 19 0x2e46b95f0e339c57d1b11f4c45655308f3845588f9aa03e4f853a161ae384cf0bd11b19e6185397219e7097f25e11e4d8d70cf11e6a88f94a0a54bce312f1f67385989527d2713b47d8f3452714a24e92868b161725397f12f3844bc9b09d90e56470aee13698823a3a39c36cd70859720c23548717a2ac4d8a094a14c17ce11ce4755f0a53b42044399e27cf7)
(k 9 31 0x21ca71a25c88923a254318b30a72944989b2823b441cbd0f745c2f57f25e20e6487185e3ec798cb18533c6188388391e30c678b335415a2f8cf186738c58d511e15c5e89b0c6254d70fb0d530c3494f14222e7093123a29c9f0a09721c668953192284154c322e0552e4cf0c61c429c32d6538429d5508715a33c791660bd41c9b0db15624c658f31f624e61843a5e69c8591719e3389787929413613643a5e29c29c5f1c227a618539272ac679ce24a3a4a090b35c2e46890b2fe186ac8e114a33cd50951d22949f5a4324718b323242ca18cb1120f7504a51415c44fc7b9c21725388ba620f24f87b97135426c56cb941c17ca106a9663844d8e91512243dc9517212a2f44f94e0f72e44f87697a478308810d45a4a10c325e2864d8e31aa3ed5315120214a508471362e5070d51921dc830dc2942f8b914e53c099a1166284479ae28213613e708a894e11ed08b32f41a8db14217a6b84790614e2f84399231e26c558c930c21c53843a9e0d453c8b9c630c7d86703cb425449f10639c0fcab1ae528538ab0d22467090b106474b90fb24a1d2978f31aa4755316c2e41292520e3544f93d0d230c4a95116621c21cd70b9324224bd33c22e7089192f0ee4d8cf18641cd15145780ce3c8db24a2cca71d20be7382fabe2545dd430e71863886310726c3542b479172294508538be5447083853f14274829c5f13669c5086a91e3394d1661b64fd4f0d547cd7079136354a3819a2e41c9f0a506739c539174bc2e4cf15307135423cd10093242e89f0951e4978a513115c5688c9c61ae38c4793611e538a10ab5dc38c5287133212856a3a1d2324679192e4464738e314e324a69b60a5114a69c25785c8d742d33))))
(br 99
(br 123
(k 8 28 0xa18a523a40470824a568559424d8bd282404124e12860d28c850ae22b25148b9121c20cb620926a8a388719e24c408a12aa504b91190922bcc90a0949384bc971142404990531724c413ebda2e13635ca719e47c4c4af1312862854f11728aaf9191194041ae405451724c880a3a23e474a19652365346a9c2cc82ccb9232284518af0ad26c4c8a709920c5150112f236708648e1224d113e4dca994723a4ec8d94d4c4a78e72be50c29c45232224678530a740448c8d8e938452499097a0220c6b95f11e27cb288919ea28709a21366a8c911914e2e25197a3c8a182ac9914229c8b9c22b43889da4a47464a7228e4c42bcbd0a542ced)
(br 153
(k 9 23 0x50c4f8529b62f480a8a2868e830d595ec9d8a29ae1ae23844565292644b910b2025ec8e94f2b21986d8b91a28c85c813ca54bc7108c9722b28594618621e5189b2329882954523a2e8db172a38618ea2b4649010a71266b8a2afe14235c4c8bd112324358ba1ae4f8a199e0e28f8539470ea40456a5e0db44435971474232a795e1862be6b90b28c08f28c5298624ca18bd27a39c8b8ab13e2bc6794f4c59910f2768594627c5791f1a2134678ed11253c2e4688ed57c5645d11d216978a1a821ae474a48ab15a4ec8c9b617a4c50112436ca2867a9e1345dd0114522e9e88590f222978b29411554f55913d4ec3449d8993b44651d5a44c4a195f3524ecac91909a5144648916620426c6d847286404a71aa17a4c8499432d24bc4784d28247caf972284e90db29a1ac5e8891aa33c32c750cf50c3a48f9721122945e87517250c85a5e7089b9250e94c45fc52a324bc8e9070550bd4651108e12642c630e153430c2f4931c44c4888e929a53c579361c22168791f2be33ca787129a3548e8538a6a184eca52cc1c252a021861124d9921b62bcfb0a13442868584d90b29cbb8af25e53c8f88e9314044755f19e2924486b8e234442d3b2b42943183a96647c5785387514a23eb4865384678bd264474529433b479)
(br 213
(k 9 34 0x4c50b1111ac9795923a1110e5271aa294af867a820bd2e519111264769452e22243246ba0218626cd1052a5e28c5c8e217a2e84451715a14438c711f614e618529a214e1d48ea3e1726783a9323b44484ca022222e4bd10114a51c68855132202988b950449071a8a2e426d1d1af50c80959262508938979412bea291914112f49d95101186398a314321c4048c88264450d7110135c1aebc955322464a78d228229c8c9721928e88e9712ea49d11092a4e4f5591112e2c482845d2822f4438d120232414252a5e1ae5c8ad0cf5dc32cab13d28d0b0a313e474a798928a26c9385ca329889e89390e644b894126229ea190157450c4bd4f28e24e655410834f44754b29a55449cc30c91f6ac8809ae0cf2045ca6224b3210b063344a50a126c26cc30b964427a68a321431d51111135c345011194756909b05749c49d1f15629cb4847a321da498b93a42f45c91b18653429ce91aa14a558cf2020a529cd112f28642c264771c646ca68e922e354688b4972224a13842945194e3a44991b3848393d0ee57c2a85e9864947d8ed0c614638870a4e1c24188391e33c2951110214a262708631c64dc30c9f29e4947d8832be1543894217a4385e9aa11b30c9292f1aa20ca788f26c2f4c90c334435c50c53a62474af898a4e28447c4d8a130c30cfb36a186678b89121c46895a14929c9897123258c2884529e1543886329a14c7695f19e3446488740438c2950b202194748a72cc24c30c529c23a43289f1aa074768cf0ae2cc318bd26479)
(br 228
(k 9 28 0x51c6885c8fb13217150ca71864d8a79472f23244c8d14ec36c619012d683850c4ed4f38c632461d23369e8d145c29c4c8d14bcd11f61941c8510d23a4408d515615c648b917a5048b8c31262a8928fb15635c618ad1432e4498e213b04ca864d94e62c388d50ea87851d311c65c45094123a56480a3e2864048f9120754055f08e9362cc5e87495e30c989da13e6782028f862524c589f15650c1053722e58cbb92f27643c664b18cb2864dc80abe1926b86490f19e24c4f8ed14a404a096336c2625389ba4a45c32541131344768bd1b635c4f489202248528891426c45d0490493448706d8618d633d9921e3425052f10e2e5450d09af284a08d72222823a8ed17a4045cad228e58c6592513e2b40d29e9ae222b28528b298647ca39174c429498a8a2626484d9da14244853a02262688f20d7444809411a22249d91f19e2e49942c11d3b4618d757c718a723e33d3908f9d242c6d87727221c3a8a31561a4ca84d10250c3a4b929a17a9788b93123e5088f9861c68d8449aa1126881965394a8085391720267834a8210b146514a494e4644486510221c498d516530c29c751d22ca5c969264e1)
(k 9 31 0xc31121561d4a135a2cc268e71a236c4c8508c92625291d0590c626c508710d23848c9491125c84d8b319409a294b92b42828586494a4c42f51f13147424cd70a32be3a49389b27a4741c986136808528d1222284a710b33c284618b9132534689c20e138c538930a136c45d3d2f20d28c86311f1c43ec9f06713e4c5432be15e29d2709eae20bca6931282564c492723257cb2a8a1422f8938e11aa678358339422645289f42c2945d06599053a32594e92365653129a5242f5710bd444439550a1494318fb14721e27c448a130c3ecd51361aa4c86923a1c41aecc9712624443891f29414e5089ea621c5450a72e22164c9192923a5010c33240ea529660471c25388914632820c9934445c5753108e3ec38830d310e221c652924946895a3c84049f1674f426d4f11738417a70a3e53432430ce11322b5b513149447c4daca1853850f0988ab6644c8930d72246315957c14e7099e29e4c470a861c229469018d3d664665010a2504708ac9a21c4268c924ae88349591c2494208711a23288f8e14746aa7215e0a71e432936354a08d10e2324ed)))))
(br 162
(k 0 0 0x0)
(br 81
(br 147
(k 9 35 0x30c29c688f21868d83547933c4c856a3a0bd15a2542f9491e44d9c61a2354b30c323a648709561ce5c8708c317235ca504cb325649e8ad192082508a50b20c65c8768ca1c638876a8214a808708b2ab2174c28d56d41a25ca4ab48664a51ae19e2091d0d5385390ed0ed28438cbd20236c2f8988e333c284870cf35c4c8534553246a86b90f2e4172ba901262a385e9014742e432a921922945e8b913242d410e317233ce11842246888f9471d250c9c85f1c2538d51923b429cd72021f6718718b941cc2856847d31594709792360aac299e28e27c579851aa35d7f18f2a61dab28cf27a5acaf89f39c38c474cf216598ca9650e332442cc31652e46b9b512a17a2ac48cb36146a89b93e23e678e111f2ca5651d6c45245e5431aa978678c8aca404c28acafe222b395f10b354355b51d21aa9786793e17a6146a9653b43553d5a42ca5390b16636c6b8cf1da4050f544224324a51d22848589b2b21ce38c5711e27c408579aa0a133cab0cf1046b8e123a29c29c578e71ae5c86892a1ce33c7093215e35cfb04d8552bced08f1da27a528cf0d542c98847a6e4745c8e11532362e42d94e10e2bc678a73443b4e730c43c578579c623a46c3a8ed1562e4e72be4bc40453a0e27c264cf1aa5eb1a56c599ce4c4a493712a2e42b9590d141caf8832164ac8e9232823cc508579322044488d88133c2e4ab0b917c8f8d50b936c354770bd29c2e49b9ae27c354ed0db06d972a08568bd3cc15cd110242c5588915d38c7392f13e23a678ed324f7)
(k 8 29 0x1070ac9728c92b1f64bc708a713e23c29cbd08cab20a71ceac92554c4f95f0c661843d5926c39cb306b9722a229cc31425ec70a6e0d736ca38bd10227c598e726ea1870a021c229ccb125186558389da46c21e3ccc32d654c9292f192384568bd1ee50c8d8b342c23c9b861a3e3dc4092b1662e4888ab19649432c4dce746ca188d8f742c62c29c889192a25dc7d8cb272534b59232564f4578e730d0f1371ee4fa62236444838db25e2a24c4c919642ca19c61ee39c538af1662860f74bce109f224598db142204648ed38c2f46515330c38c5552f1b6264af8c32e42865c9ae23e1ce5ca1e12f3ecb58ed2624ac838c32be50d1b4740c324d3323e38c4d8b31da076a1e4ac648e3166aca166a88385e9c621c708991268c8fb2a24ac618ab2ee18c20e5e8f71869b8f32a6578579b61ce64824caf35c46d2f12f20ea189b94343c17a7193e21e21e8c9aa2361aea1abe14e85a7626250c43d0b23a2cccf))
(k 8 28 0xb90c23444d87b08094e5e8d513e174ac8a5106254a085ea221c2404ab0d7196354a09112b2748164610e11d4528ab2642f4688e226e2e4c90d114a20c8e8c93b435c36d3715115a36ccb0ab39c39c8f1660bd544e313723a53d5f09b3444753b09b2624ac5988920e39c9b95f23e45c928a71c62844c9722221b63a4d720e32c928e30e320e9d91d1531ae79a320aa2e46b8a50db1eea388f9195cc47d5f22e3b4d51371563b44dcc597b1da4ec5514e0e26a86330c67830c9b8e319e8f8229d21aa9187db1e2d2544b2a3a0c363d1918f2e4e14cc459aa29c3b89f12a294b89311423cc738632be49cc593713629a39c618709aa1c4b89310e14dcbd0a71ac3ccb30a53442ccc90a532c4e4a98499d24bc798e72241aa2a88f9c26783549b8471363ed271b639ced0db4050f))))))
(br 93
(br 99
(k 8 29 0x2242045091e3a88597a144b28e92221c4205190894d43d98615c738db08f33c598830e933a4e4a68652ca26ce103d9128083a45188130c9f0d713d30c1d49b20233c9789f17e2cca78652ca4982844050723a4bc288e12e220e3884f99629c9a8ba202749310ca1ec5996551415a6193b23a49c808b328a06c4989f1c2114870812ca6882da6b94f2d29e9272c659414c75111604104448a22cc9a8711020b4ac94512627c709aa1123544ed712224c4c91da05d284388539964c4104a312608930c068b31460e4d508110b4f5110f613623630c931140998ba42c389391863191224d011012224c43d9da0809daa2876aca4648f93b16635c1c4888fb23e45c3d8a324e9e87d8721d4444810a34744482095a36c870d5384a5)
(br 135
(k 8 27 0x8e86194a16735c6d8f319e2f41d86907d8ca224871861511c48092a29c74a8a0932c4470588a55143485326232c6b8e915c578514b114e254578690952b450d5523c35c858ed1e629c678a513e4742386326a28a619420a52ce5b4958fb514408cb0a628432c6193d1452fc438ba2a6a187992a4bc518a72724447487515a4d8808212ca093116a692f2c45193506a1d4529393840aa508ad077254659073444f8ad41c598832ba53c4594530209c28c550b31a41844448b294294770953ec4f5170cf2042b43ecd715e1343a88f13e1466190e15e35c5695910e154470a530242c438e93b45944a9a20c32b4498b30ae0b4a289f0d221cbd0a3071294438bd15a44822ca51da14a7d9172223446188f08e42d710a50bd27ce135435430c408d147ca28e923a6a4c2949162404988bd14e26cc9)
(k 9 31 0x5283891746c7d8c320e089294328e110e30cb10c325426cd10832f432498a9a1ee2fcb30bd35c534cf10727c1c245ca51a26a8404a529c20e588cb27a35c6a8a74947487da0e47c9f1264944184529a3cc67827d3f2f47487b09f2cc3b86b8cf2c4194d119214a4082953f54c45c839c61c602519474a7e204e70e304a3a4a74cc254528e31a233c5381ae1294a5244195112a4c4808d119e2cc278bf51406513e12893514b113332413649c52a8a47c279875a40bf10e0689f1c613d4562c354810129aa2f42791f10233d535ec38c2a21c4619aa4a95e09993e718cf0cf46c27cc31ae50857cb114251426d431c62cc8f09b21614e478cf1ce19c6b95a2765a4a51ee6a8cb23e14c7d91d0a535c7386596223e3d8bd0d5224478298299aa5687b9a21e65986ba6213f2944091d3842ee6a8e34cc35ccf133136464238511a24c4858838cb11e42c8f92f1d2bd8e11ae538438999ae4984eca527c1364fc688e124e1dcd52d259c589171ce29c438cf30c29c6783a45512a4794213620c618930870ee5246d88317e144679aa13e3d848cd541c32c79a021269884d91e24a1dc6d8e727e2fc3388f38c39c6b8bf11e27c950c317a688738d717e33cb308394a494a70d53a445cc902a9ae1dc4f8f71362942f8c319e474a10a51251423ec4799633c6d94d186344648951d235470902a28b62360529ce9db0e0ce4d8cf1861da4f89d91e2ca51d310cf384384d51871aa29ca9a3e10e10238c9a94e4bc46ccf2623542f4e10e32944d84d92539c36c9f1232fd2712711b544679012da54c16247c6d863236205271271543d85f126604648bf2aa254d108729c2f51d1424c44d4e113e7b8938af9aa19c8e98b23e2fc739071ee3ecd70d74cca3)))
(br 99
(br 86
(k 9 28 0x3521ee9888d9c62649990721e4bca1898b8230da10ca4d840a921644d4cf2be1448f90b24e21614e0ae9534c4a729e534b48ea57c9b12721c0e927c6b8af24e2f53145c1ac3a4a730c42c9281c91129c718af2aa1444386185d5311f66d8bd1ae5a4438ea478990831c642ca38bf1861328891f14a21c250a72222f49d86310e2645f826d3138c5795f23e2be47c9da16145711aa0ca67aca1a10a630c929170e44c8bd0c642ca10653442947109b2162044c8b8b2a48c284f723229c5942325394a39c4188715e5b430ccf1c653d111953445c5a90c31c442ca19271062bc4e5551a298a7a10b1ae2a8af24e464648a51f61445391d2241d25388e8a72643884d06a154136a79710e647cfb09923c1d426c9f1c61c48c8832bc1b65786b1ce42c718a329a9a84749f2241d4cf1350b48ea9381b0fb10c9791f1ee2ba678712be4648590e1122644388d9351d44f8a4a3a27a4d50707526aa68329d21391d48f30c18c1ce8891d2362949194726c5d4510e211b30d0b19e15d1d4550af4cd310a734501)
(br 104
(k 5 14 0x44a4a67926598649123dcd50f62648e9651651948093128a1c2538bf)
(br 82
(k 9 31 0xbd1120e20ee8f9862045f8b313221649c4d86591113241c4c4e309947c939232163a91929c2280672848f91236da13ec5c440aa645c9996b28e1acaf8870aa888892b24ec718b314635435cbf27247c18caf1f649c136978af28647c2245c4d7136658811ce21c939190961ac7b8d50d524c29ce30b228ce110b136928208931272165098628a42ca391f15e49c718e214226675c9b19698a7a049a2e2650f23a49ca588c9c26a4718f71aa044af8a317a041384af09327c24c710b221c42c5391f2fc1d4810e114e1c8a793924a50c498db1ee47c8d8771461c428cbf1392f457a6222e47c53912b289884d8cb4446a8a30e221c1048891d2625f88d91247c112a1a9e0e24455f0892be6181ac2ca2222253a4e10e578393b40c630c5196d07232c8cb064c4b497106350c29c1ca1613230c8f89f654af818d991c63b47d9d12bc59830d0f20e46c7b83da5e2324c86b97e53c9b0518bf15eba8aa2861366593123639c448b313e0ea2253314638c359c203f1ec598450cf9364c8c30e2498319331861ae53c8f9321ac4bc14e4ca1e47c4989f0e23d84ca0e39c2655f19415e7d8ed21d01)
(k 8 33 0x46c7524a4483a93e114519312f42f4a190b1430c30bd35c450830bd114e109a32c2f4891c61ac7d841cc329d3d1274048e85385198627d3526224e35d251011c430c9b13d2bc36c56c5d52730c65ae628c658b990f58c4f4a7a5e474448e326e46ce10c3534888839ae186af8a69114cc2bcd50a709330c8e94d2225e8838db23628c678d550c1c6708d51265988d90e19610e7194d2364dc4095f18624c5991113241d171353ec49d251891aa2f4264531c646c4389e9864c4a692542c2bc9b1d4a123e88a1620c4f94d26e4bc988cb0d710647ca68cb4cc8e9072860a69387113629a3584395e1ae7b89387138c4f48889a3ec11e3aa02202384e90518ea2cd350af4941d451912508aa05d384ac82108212c928b31b624c4d93523a0c4268a3202444988811940749c24497a1d4408af594264bf0993b4051a022e94517a29c6a925224c9))))
(br 162
(k 0 0 0x0)
(br 81
(br 113
(k 7 23 0xb30d521c29c9a95e17c3999e4c42c4390755943281aa68a4e5695512b4941d51916d1c427c9514a8d8d514a4c49792522247c8c88c92624e285071071ec2b4a70b327c294509c211e10e9384994a4cc4a93150c4743852f1cc464344552661cccf2f4354538e142c1a2938cf14e42c295351122f498895324192439361372bccb07694a474bf)
(br 141
(k 9 28 0x13642d8f19e10eaf97f0674745992f0db16670867a3e19e47c5889dabe384538d11363ec769251aa5785f89a95e4c44d9191a22d6709ee15495b2a384809a130a184508d13122a29a8c935226a136d1a7226430ca51a93b433c97a3a1ce29cfb24a28e594a18a1aa6222a6880a3a4bd870c90c92e6ca92552423c42cc31ce5fc5f8cf4c5270ae97e23a688ed1b633c4dd2f0cf47c26c859194947d89d8e71c23b46791f30c2bc5f91f19e8382955d27623e2bd4d175262a48baa3a15e30cb68b311221c738b10bf2947695f1324749784a99e14ac28959aa4d430ce111f3ec474d1545276c41ce8c833d1941c9787128626c404bf0bf2944d48e9da17e8591f10719e36c418e730a2cc4d9650952f4648d11aa23a7692501da02528bf16d42c324a749d690e70e13dc50d1d2622d6528858e74947d87da5e14e494688fb41c4d4ed0e12624787393611e10e30c7399e1865f9310c32946d97f25e938618a720e3dca59810e62bd1f67c262618679ee4bccb)
(k 9 26 0x13109911e0e449ca11d4474cf1191364a8478e25542053509907130c6b8e92fc11ea692509b3242d8712aa23a9a83a8825682c4a898647456c9b10622c978f71262244c8d10992fc9a8ca11e232678bf1ce5e8264d750c8586889d9861025688f8e71cc4d4af0c355423cd713532435d2521c35c9c90b29a3a49796707550c448771a226c2a9c218630ca728642c4d8f711e4044092a112588aa8ba21c594d70588d121626d6d166328990651962fc619711361363aa4a0e6568929011368c8ac89393b1053506310f1b61f626d1124a4cc411ae2b28f8f7162c08192938ae494999432322b44d8448e624a2fd0b0ca36c7b8b31021ce3dc9d8d72565b430caf25e2cc4f96224a4d4565071ee35ca115911e204688bf30a4d45986512a2b4d48e92da3dccb1552f4550a395a27c598e70ad2fc7b84a9ae2bc2b8809421863081364eca71b64a8a13442bc61842c8f26cb109524e42cbd08f23e2c423c9b0ae3dc5989f17e2225e949195310752660ea2b9271124f47b8b31023442a90b385370c913324e385371960329ae5649a92715e124bf88905fa027995f08b17a8fa6e2041dce719641cc3131186224658d749424e8f9f60732bc7b88713e10e649431663ec6b865106588930813b4a50958ac986678831f61dc2249f07532c4c8c91b61665782324aca1b6a30ccf0ee51cd39331f636c9ba7618c27c2a9da1860aa8fb021da2242e92f0e647c4c89f15a2f4678812fc204a50cf17e4985291f10e7b89391f13346432493127284d710f10f42c5e8fb14a7088890b26cd5)))
(k 9 28 0x872360ea4c8388992c41c84d0b133c4dc9f0cb26c688679aa039444950b11a27680a4b1404294c911b07226c9e87124a4d4a98d514a264ad0588c63544a91f2aa0e4238550a51c4708aa9a232456836cad4055106d8ea1b6568990b1384ac91e29a1c220e8c8f30bd35c498d124a20e318b31cc418cf26a1663842549314a4dc6d8c31da6a8678bd1c21c25092513e718a793722e3846b89323a54c9b09b8d526c8e91f0ae4d4c908ca6e57c4054f1425541c4d50d126c2f46913138c4c8344712469d91e9988b8c32a65649d8591d22cca72022fc43a6e0e6648d10b12f41d49a95a26e7689a99e0e94dc54ca515a448618979964f81742a8d11922f4449651cc3b0a120c3a4930bd0872c4658771a22cc388a123c36c05749d37137464c30a739c24cd716611e6588c99e4a8509170ae51ca793712647c658c90722645e8e930212a265192661c41849594a14ab8876899344709aa17e41c448e70761dc4f8b311e2846889526d0f)))))))))
(br 156
(br 60
(br 99
(br 186
(br 82
(k 9 26 0x16d38c1c4284c54cc4cca195f2da705472b62beb289ea462467d93509949c6188b8d312f48ca714360476838cfb22629c1c4c525e8d8568990ce4cd1d13d0c64ec3d8a330256c6189f2ca2cc768c910e2fc718628871922cc44ce326a49cc09ce928674f4a395b2964ec6d9271f61c69289f2ca44c918af09f25e49d5912f46c50ca31860a72b47f17e14649a621734f4475232b254ca58e717e28e7d9072f627651ced13e262a78c8abe132b28768e22be99871a4e20e9a8698bf11a89a22262316a18c594e5cc918fb0d757c618afa4e18a24861a364d40b4d51da8f88f88b96628ca3849a660770a47f17a22e1788513e2e626641c59a461268f90510736c9389f29c1268b89b1a9264578a326627ce311721ce104d91729c45cbf2aa36c518af16614e2b4565273ec44d3507f31429ce10a724c222b98af1ae0f6515272b624ca187f28e25e9a8a3a3e18a2cd1b1272b49907115b48c8b9532b235c4988513e302aa94513551c45c2f0ad29c35838a0e4c4888d3a3e9988b8d724e3849a91b22623641d450d721c57cfb15553c4d4599553146a51f08919624c9a8aa849a2e4c97e3084f8aa84f9335fc9b1272bc9a91f30c19f5551709346c5788d9f624e8888ba3e2be61854d2748c49d433b501)
(br 86
(k 8 22 0x49c9a9312ca3b4448578c313e29ab98619aaaf96693857ac61940ca3f90e0145193d5b44d40e46944c4293140492849d6d50c2644392547450c1d52720217c6a9a20f628c4186590e15e19489853986414928c65c429cd10ed4eca1850a3a0fe598c91274c44288225e39836c9891310e6f427ab2a4e28d0124a32451d4323a12514e8e9a21c6c08d50a68ea0938ea809433220d4c49da474538e32621c6aaada4d88982093653434443a3a4149a82d0d2684448af23414729d3135c5949e8ed23e49471)
(k 9 32 0x1ce478a32ba0e62d92647c318cf0be2765791b08f90a6d94e08d1c236c3f8cb19e1dcaf5340b232ca710424c8d91324e39c9b0574933146585786b9172b647c8998a1dc8d58c0e73146da62928510a70a724d010d344408f2146b97a3884c45849294e1dc8d2cc18433c5317a302519aa13628cfb09288260471846a220d4c90631ce36cbf0a715e1c4890c93b429cd105991a43834c4490a344c30ed0e129c518af17e30c6a89b36a3ec8088927c30280824c5953d38429d1d28e1664397d3444042d0214e11a6808651a4053a3a4d9a2768aa8d55344f54502cd2313547c5cd2f03751c8288fa36352898853844054d0e128c9d97117e494c50b31aa2889382ccb1981146629c2044a48c33424944691d2e214649c4d92f35238c8d92514e4756118429c578b335c2fc9f15f4440cab097a16638932014a02708bd13247405324ce120e0be48caf84f29e4c870a7613227c839861329384391e22423c2d0419c221c889074d42cd4d14d4c42f51d0bd14e23c619463a86aa8a23e9283a8899c2828cd8554751864148e9c212c6a91329a21c31893966428710690cb2cc7f0598ea1327193616624c5e84494e414d70bd0931b657ca58d520a28c4bc5ea4644c1d5332367094d0e226c7398a1b630c2f4e111226c6d0184bd18a8b87d99e29c808e71b627c4d89a1ce68428e6194e0c20ce3a99e19627a69a2e10e3f8678853541c46a89a26c354619b6034aaa7094d0fe1c44d83aa4e0d69a93109a5f50107527a36813c1c8ea4949f02914e33c688610fe448c52bca1)))
(br 174
(br 123
(k 8 28 0x27645c59a5e17c9a95f2ca20e808e31d250c8d9c22b427697a622364c4a69350fe196ac9072b6bf8cb9472b260c9793d26a4cc8395b53c53c8d93729a4ec648a32467688b93e11726248c4c53b2944788726a145250308cb294bf1a115927a354e14142e657c82865a7a4944f8db246264a527641c808e214a2be5088ba624bc4182f12f22e13317e33a8a56c9b15b54c2943f0bd23c3849d90e11a4f8c8a0e4047308b8b317a56ce113e4eca792510e324448bf584494998db29e4ec4f892aca1b66288914e404385312da50cd70599c268865d3147c6789285f94f2949989309b46c495351a21a245d4708f4dc8f816c9927d13)
(br 105
(k 7 20 0xf633c719311ae23cb30ca24c4488d18a0ea45c3292711a46c929111124ec6b94e13e488438990a648cb28cf2f4314fb0a73b42024d4a11aa57c4d8ed30c444658494411325388dab636c2fcbd16613246cc50ea0c34f44994215b3150718318a448888a116641c9103316627a3d89e90e5944f9052b67186592325e59c7191b20a57c6d91310ea384f4a71b657c4989f26243c8991b1aa5945e9c2528618932b244c928439c62fcd11653222cd4d)
(br 141
(k 7 19 0x12f0a5262524508d117ab68b193b29ea188b9115941fcc32021daaf897874a8a12557cc316d44c5f8e320a4d82853528630d1f6449896118f684538b2ab6294598718e72fc6455f09922e808a3a5e26262cd795f33c44c7d92326e15a3f8a714a61898868a8e8f8e8843a8a584c89012ca4485691117e2ccad8e314e47c9a8a55b5271310e72942947b1b62cc9d96120233cb698a13253c5e862a0214a8b92f1c6344e1)
(br 177
(k 7 17 0x3a4b38c51c6988989131c2979b5073a269e88ba0218aa38b290157c5948ba4a56c9a89d8a39ae27c4eced1a217e98898a5e4d41554f4a73842fd0109f30d230fb22e6788b848a621265f88719e5643151318629a9a889a8634471a3e22227a9794323e4dc1c6bea260f65fcfb0db16b48cc51353a433d0519b1015cc9795f24656482a2e262644b0a4a0c347c679010c54bcad9131d22fc3ecdb41d27)
(br 195
(k 7 28 0x44ce1384bf8aaa62594315372da404cb870a8e3ec6485d9ae262a1a2e4eca789b9860bb4bc49a0e2266883156549436ca710522650c6a99e06594a8b96514e28c4c90136a51c6a8871a253c838c33b426289ab6176af8989434442953510f26226297905047b1e6b92517b5942947dab262c41cc5abe3b44149f09b17656c808ed30c385350ed28e9da460cb2e26d47193744c31489a62344a68a6abe30d1f)
(k 9 29 0x918b6ab651ca799715a3a43b97f1f633c51d1f26e50c3151312344447d3515f4bc514ed070ab22466b9732aa45c65d3118b18aad85651750c2aa9893753c48cacb360d73147191f494a68bba0a4443852f0c34d45fccb96729e56ca3862a3e18a9b88b947384c491126a5b451d2f44dc30af9733065ad2326256ca799716d47c5550529a54c47d430a52dac48a193149448d1115f4bc30d351172da51ca688fa6a444498d118641c3192f44c30ad0880a6226291891ab630cb29c2cf8b689ba260a54f5252ca5345b5232224d4618cf1472863151f1a14bc11724659c67a7a41ca795520250d4523eafb425b4e289f19224ccb8db26256c8f96b32260ca78b6b125f45f5012ca5dca696720a18a898afa226b8a994725e6d48b8e31315fc4699719e56cb29c2c9852843d4744c988fb04fa266d8a1a9e21e7384899e4bc91826d4557c5c4cb94d2ce60c829731f648d8b0cf2bebb8898c50e629c48cb34d42b29a8d70fe4949894530c19e6287f18f684808b324657ca694f0bb4bcad868aca70a6630645ca2959107534828cf1c24c456cd10ad1ac28c619421da5e8808cf16641883abe2b61ecc508093645c5397e18a29ca523e0652f430c8995a32430ca10c329428cc51592cc4c8c8ab64bc16cbf07b48c29d05336186afad614a13e5391115a47c628b306b33ca6847a2e146bf94f15350d8b062b3656ce310723e2b4354ed19e38c888bf2ca6d89e897a8a294628b09aa1355850713364464499850b42448519c62627696508794a5b4989234445cc91887262688b396557c1226893147c4f4b0a0a1ce415250d510a2844f830cad19462a025d86899114a63c92931316684c49852fe2b46496d15936c9a8afa2e584ad947286246d38b3a9a142829653ed27))))))
(br 162
(br 123
(k 7 24 0x41c2be509371250fc4fa46384978ed2024c4384d119e53ca18b99074cc24a8e8d62622f54709e9c24dd0517d33657ca994b20a594a393310e24a8e84d91e3842fcd527648d170b5a2e56c9d9832ca5346894719224ca98cf23a4ccb996d1334d49ba26314af8cb45c738db1aa5845088b926144136af8c6414a693511738468897a7614a648599654742cd1308b94a4382ec6294a384bd09333d1b)
(k 9 30 0x5290724620eb28afa6e4d46a819c9923a414358b319e45c4f8bb1123552f1173b43eccb1170c341d011231da74865a6223a41d250e117a28e4c49325e44c29c9b0bd39c3d84d91218a6788708530c4bc6785eabe4d470a0a0a736c5e95b1ce33c4489325e4d4828870e2468618cf1264d44c8a724413662aca0852249f09f3b4604c907098a3247689909f244d508518635429cc540429c9886a88d3245e91d2fc11e539431361fc5b49325e1cc4385099e17a71853b6a0ba809351c21426a88d2ca3b46488a122264d10c511226c4890125e21c2f45f932328438d53121ac718cf14e0ba619350fe1c47091d0991946888d122324b3043d652be2ca9b8b306268c50d6d13e4d4aa859b0a564358cb1174bc565814041962cca186b25e29c348c34f4708d55c4245250c512627c358659c62246a92517630ca10af9422be1ac3852f24e264b98cb26a53d011f62cac085fab622e928db24683817631913166ac88b9962f44c861127594be94f312072b885e8e248c3b52511a4282653d4142fca39011174bca99274c48e94acc88088725e35426c8d1470bb3ec8b8afa022021fcc31c25286191e17668857ca52fc2fc294a71712025d99d10a3a4a493126a5847088f59457c978a197e4c8498ed18145c7d88305e2625388f1172fca698a2be475250adabe53c49d4705f94ab28c50a53844697a17a21ccf02fd0125e2345392529e41493b42344649668d8414a713621c4798127624cad8531f60a54f4829732644c4c309a36c236529252b621c5f8c324e48cc090f1063a44791d3b43b448d3127c2849923659cad93b24e26c3488d29c6189309138c4789f1d20d71965098a4c489a8e1446a8284a758441c5389133c05d45c8e92329ce109e8a745c679661131864c9a214a46c629811d241c9388f2c214a4f8d51c233c288fb099345650db18624c8d85397e22468913404d3))
(br 66
(k 9 38 0x29c34cd70e314e46c9792326c34cc3092b42bb96509b14e808ed0e341450d3b294a68a7284ad9331ee57cd292f292414268db23e24c6789f29a7443a9990923b4449654742846a90109eabe4945791f1a6b293b0a722257c979672b647c768892ca8e9a920a5352713d1764748d0768f712729c8091f2948e86511a4c8b888e0b25e8c91013143142cc284cf17a5944f8c90af246285250b32345f5052261423153d13d17a6186494318a265334743dcad2023543155558434a8e9011442242022ed2726c7685294e22e6288b9ee1cc404b896522208e9989b0a1354828528c52247695e24e4442ed251aa2cc4991f1da618619251da59482a7632227a50a3a15e314598a708a19e34cc30f61ee439651261a56108e882468bd0a23255913d15e30c294ed23e2ec268cf1261ae44852a0215aa18a1aae202564c88db2fa30c4686194233cd494d24a938e90a51125e85115723e648490ca584628e215a15e3b449ccf23e29d651056849e84d91e564da89309b1da1c49e92f13341420a20b1215c4f4b2a4e46c8791f15e528929052b233c498af11c4ec319ee22e0a547427d43292d290527633cb08bd09b1d48d19720a49c610ed14e2cc6789f34c4747394312527c679491a6508cc89b1a63254d16540426c49c22e468753b45e96113333c10559202578bb14235cc50a316614a539331f618c5090117b30c4f8c915aaaa622b24bccc9430ae33caf93b15e2ca565272022242b4470e221c698993441642941eed09b512630aaa1941c84d0918db29cc508d98ae689f1076c4294d519b155584990751363a4c315531244cb49593520e42696123a595050265731d4ac8d52e25f41d585284262164c513e4146a98553445c48c4f90f29c9994f35223eb48cca62584594c522651c9391b40429c48c75344e1)
(br 105
(k 0 0 0x0)
(br 54
(k 9 22 0x1011da23450882a7a22424e9b89388a2f46496d2aa36a3253510e3a8569aa36c9b10624c24c2f13e1865089ba0a20224456a6a14e6489397a21c4486a91ae784c9351c42f4718450ca122a189912624e5384c8c326c14eb282906a26c228d55b426cbb0cb0e230c4d9422be828284af1da23444a6a11a3446b84507b29cc918f1250ca9e89db6a68421d0517e286ad847cd151c414cf0cf2226a83aa6a13e354890d10ca38893931404ad58c2f49e825176234329a120227a828d53845542344da4a1365786baca11a9d9471da2466184d9554c41aaaa8a10e250c3291f5b450c5944f936284b69111928e8488c3126354648bd19e8281d4ad20a4ec928cf0712ec6a88d19219276a6a27a2f4748a326a354e161c1ae498a11961ec3b4db20222e708cf1aa224c509118115e1fc469da684b29110d1474604888d126a5684897a58438853c8fa4a9883556539a2f468ada13270856d313141229a89317a30c9b91f05a134aa97d0e25086a8ed24a2b45e8679865945788723e1fc468c50e2448b694326249c708a109959462a028d8494494768a746c918c7a760e14dcb6a620c5494d71370a75b51f05d132345130a12da8e89894326a64b266dc4ec52d13171474cf89da2e4c4b68899a208a2f4688bb3844c46d98a2627686286ba864d4a76941da579252762da98864931474284c50912f470826d8f2a68b83293b15e414628e224a6b84883195e39c6297eb188094308d4c44944ca2631470aae12235c4c4c526a21c8b89a9da2642846297a2c28e88b8d1384142988689c229c6b91d26c2da4d91d13150cad61cf7)
(br 123
(k 7 21 0x3a8c511f4f4998512ca14c234bd10e286b88cf14324a9d862a9a1ae8288990126417e5691b24a5648391f19e354648bd13221ced13b24aaf828c568211ae41499a624945e8c913214444a3a1424c4aa8ed29a4144f51d042122288828e2c488f91d4d4126989a207b31447d071d21945e96523635429cbb0bb344e1)
(k 9 29 0x9994d44c44ca193e2a69295f2da2aa91891a223b42be68a3a050a0eaf8c52264955915f0e241c618c533c244aca5e474ed26638c808568f620c4991331230c2947f1d2444a68a124a344328bfa8631467a620e21f6898a1a4a1d44690126230d1f10123a564264a11aa19446a6a2ca4446a959087284648890d52648e8534d5132474d110161419535117494444bd0769aa4049e84056529a3a9252624145e9862020f6af92f22e26a488bd20a4c48e91130a2fca1953295270a114a51c6192712241430c992e25f465d6d29a18a8e85f2ca1428f89f17a7083451312526c6b93d19e59435d5f0890c63451d04f93682864a6a2622847688923a4046798a26a2b4c3061a3e474af92f1361428b86793228c2f86512227a68868aca1424f9c22223844697a0f621c8f82b8c53b46b897a0a5949a93b2261420e28b8fb11428d1d0fb1dc47c8913b02091a245311c244cb28be1354bc709652642be4d98652b0e2aa23a50c809311965289788a0ad4c48d13128641c5f30a4d458471a760cb4c4bf09b1863289b9aa314474b59c20c557cb59ae18a67891a0a1b63ec8393744c5944d92325e114388b314261444cd53444f44f50728656c679892925348e888aca314988e12c26149a96b0ed2fc4c50504f9f68985d8d51c2224c28a114e68a4e1da30cbf89f19e0e93b4aca62474a384ca0a20a20abf9c6306276aaa5e2623b54d45c2aaad9352b245cc795f4942b42ec56abe4bc2b4e917a2fc5385695f32c6289a95524c4d49892718a51d490bd4743b424d8b20c4045693d2cc494e30ad14a1d4aa8c541d1f58c29a26501082604899a108a24c2e93530a234648bd0874444d4a515f5c4b08afaaa14a5953b0a1414928af8c334421c61a3a276628d38bf0554ed29ac18e34bc8f8cf4c42648b8d13851b))))))))
(br 93
(br 113
(k 8 28 0x13b22634c8e8b10a2839073ecb2955166514b88b291e20e4d53b1c222c4ed432561a28992521c202538e1066bf93f10727c28e5788313e8f83195513e1ecf7087087474a1843a364ac8993f05b3dc3157110638492afa25e14caa8ed2fc3ec4c5272aa44c9293f54c3dc4fa0a25eb585694f0f63ec5887123e10a082528b4a3a3849993b27c6286aa4e44c3dc8389b0e24785e8c914327c0e247b0e1fc838ae2aa34cbf0a50e129c6984f5553dc3dd430a51fc2226993e24ac388089111d2c4649132fc27d050e147c8745c20eb393134e1eea195525e47c55551266286b889a8b897eb98c511f236709050e114e4149d8c50ccdb09f15a2fc0fe2f48729c2fca314528413e928db26228ca883fa0e1b69a9012222e628cbf294294c50c922228c9b0bd384e7)
(br 141
(br 162
(k 8 23 0xa5162162478a11ce839831c228e978950e724450c708b133c404b30cfa5e34c4794e10756c8b8cf2465f8588ed0cf30c438fb1363cc23ca71ce36c5285f25e51d2705391e2fc6a85f9ce0ce8b8e119eb295f39c5f90116245c798cb20e534898738cb21c5348f0a72f45354f15f63c41ca10a133c4148996620233d2f047a0e33c5891714e35547073ab641d251fc1664385f08e1dc738c512a19e5f8769263445085ccbf29c2448f06118a6a8598bf12423c4192b1a2708a3843abe11c5f8e726c2fcada46414f7)
(k 9 30 0x4749387da2e1eca18b30e741c6d8cb22622e20276a5e354478a187dabe644be97716649c958e72024c4cf0fb24e4c45994e1ce3148097e47c30cc315e36c698cb21c798bf08739c708cf11a2543a87b0829252b47091e15c4988f89a9f61f647d25125594769012625886c4b126c1969a95520a254c9067c929163edd52cc10e325b124a1945988f12a5388287528416663c550ed6c4d102caa215c388c320220e7694a1d21c25b46d2ba26ca18579925547d94d3549110a10e47453880a5e4c4354cf047a0e6184d55f47c2442f88f23ec08419434ec3447ba2623a4280be769ee528679c20773ec1b49b10a49453853a5e7386789314e5f9460928fb1fd5b28e3b48b95520244c6884da0e1da6793b03b30cb091f087194294d50e10a1a0e768229622fc6890122e6148292509294228cc50ed20208aa69852aa4143151d17e3029286196b47c15e7da2624a688508a514670b4a2a83f91d2762fca716d1272445184894226c5f8c516d15a80856aca2025b4b11112944449d9ce27614a938d10a530c490bd1a270aba1112bc6a8e719e294851710452c4678ed33a23caa9c10ad962c88591d210488961127344444691252842c493a3e091605431651c428501022a6a1ceae89b11e53c539171a22f43287523a25424cda9aab68d09811da3245e89520a1c49a8a9aca5b4c50b1142344e11b569))
(br 106
(br 162
(k 6 24 0x15f2d22cd170d243c678c340469a4e10f4052f07b94a26d2b09a4cc59499ae2266c094920a18a9183dc9513eb08b292716631476992112928708c32f43dcd1)
(k 9 35 0x3b41a50123e44c208d710e19216549ced11a4882911f2445288d2e65f5b10525b40949aa2226c26d171666141ae528f723e3b555149325a50a55c42929396d08221c148d7136a88368ed3142954708094a3dc578c92e25444517a1849e87d843ca5222a7849cfb2a2b2852ad60ee8b81f9111a4295472e23b4294c32fa3242bcc517a1448512707730c7d88f1ae44c4d88d2e25445993d2b4404468d318a5c44d8f722e51c9e9cd29e4cc5790f2a218476a9a3021b4649274945b4928852b24f430ac218624e9290f1f65f4a7841a7661415a57aaa23e3dd1327a24ea68b309388e26c853442225791f06d0875ec1b49b44c918368cf30c18636aae222594122b68da584c284da9a6f44793d24a3145e8af49c3ec49c928da51c768939a23144d9115640284a89115a3485546d08a5347d83694d47d3304fa66428938bd10a2da6493d15a5350f0850da6b8b311f0770c2428f730a5c430d512fa124489350fe2fc9294a068998aa822ae6428bd08545c45d6d165344489473124d4368369865849e9c21811b4a88e130a4f430a0a14a4f4208d109a62464845d1326a30c4fa4a31230c9e8c222650d1113d1446988b9da26a2865f89a9663a4478d34ec404ac97d2924f4d0875146224648d124a27ca88348da44426a4e10e42880852a2233cb09810a2244369a52766b8768ad1ae11442a9a14a708a68b31d20a46596d0ca0514f4ad0c215a4189f2f4828708a531455049c911da3ec21cc309122c0aa438ea19e318410911b648c444c32c26b95a5646988518a3841f644c6191e32cab8671061dc3f8632462cc30cd726a104344e10d73149284897e518488cf2222f45f9712925846988b0c2104428c51c235c690631223449b0692ca122b886708a2cc42893933276888f31c221ca50a51863b47088f27c2a27d89b17e214888c532444c709253dd5d))
(k 9 39 0x3b5072464ccc089f0ba36c298930cb14a808c324a4bc32cf30cb1ec2c84d8d614a4485297a3ec32ce1133254b0861a6219627cb30ed05332c5f92219641c4885317e4589991d24a604224bd12234c61852a0e5384886196232cd10bd13e4282f50f1ee44c298fb24a2fc838b30c27489191324e594828930bd2b46789f07130c154d11331ee44c6b93115a928989255741c44f9361e6598428d121c2256d03dcbd19e9e8d138441c429132d693883a469e94d09a0e4288612ca22430c9f26232c7992f1da17a32c978f326617a6196514e3b49101c9424a8db1990a134ce11ab49448c9792614e688b30bd14e4387091a1270ba24e799311b644c97b324144bce111332c2243891a11705d30c679731a2838bf0ca4c430cf319636c344e10e1234a48aa494b108324636c345071071a2b99551a622e898419c2414f7514888214aa95a22e49c829131ee9785683fa2e26d651452ca588a79e625e518aa8b144451444d1761445c284e11552b456c829492c456d450d72f523061a7a1626b9331da34d2554c8f0c314e3ec749611663b53505f85294e3dc44a8a1645783848f20e5e86d12a05d29a619421862282f4a114e35c20e47986294570a709326ce7071494294cb0931ae51814e41c6510a25450a8a6d8534a110735c428e71462bc7b12529a24c988ea17a06929ce1136468295311f64948e91317e1c48085711a2544996614e0e1284266839511d2524c30bd0b6988a29661c48090f11726614c930c336c154610c317a9291e475613146491f))))
(br 105
(br 162
(k 9 30 0x30ca70fe16527a5394d4c43b8870e23dc18a538f720a5948991e14e768928ed28e4c49f053a1e5fc9795f13e1dc4388f1424d8978c346c314d505297a23a4f89b38c30c499351f646ca698136a13438c9f23a59458cc50824c4398ed33c14a5e8fb0961dc38c9f10f35ccb48c128c525e14e6584f91221c8d8e320e22e6a85311e22c268769712f43dc628ed60467831e959170a632c678e31aa43c928bd226b888f0ee22d3d13118a2089893613e4a82ce389495c499071584bf0d514420e5e98f2be4bc6b90f1aa1167b89919e708194c50d546c1225391e3dc314d7135384af8b199e44c6594d4042146d8932464bc8d92511244c8e89b1ee534268ed11a1543d8e31961ee5e9a2186196264bf11614a4f8c594318a4bc6886b9262947088ba6213243816cbf44c30c48cbf10e1c49b0711e64f87688913e13268901292658ca0ee314494d747432c27c93136284458f61262946d88ba9e27a87883a020f7294cb14f21eb4819c6597e25843c71246a98878f60d722e87868a7a4c843a5e17e7689f1cc13629c618539ae3cc628ca1369788b0f60bf2649f34225e988a149c50c45c9f14213c3593118a718234731e66786787f13614e17e6187b24e9b94d10e8d9620f625e438399422148d89508738c808cf11b09933c4288f1d23ec5d0e135435c91a762b64053507b8850fe438e31aa46c9d8878f65288788b99e2365e8fb1a22fc5388f1341cc538cf3142ba588cb1d223c5292527cb3)
(br 135
(k 7 19 0x5786294a5392b0925b48291d29a27c809864d43149588311224c458fb10e264d50c52fc0d6808a72cc214444d53b429c528ca1963aa50885166224bd06ba0e4d4b109394e1b65f89308f48c658b30b6a4eb086b8e61aa3b439a7624e8889ea5e202708618e127648c939621aa9a8b0a2626e27662a62ae8938b322e384588a725e474798fb26241ccf)
(k 9 29 0x2a61329b8ed1c617c4dcd725e2f48284c93e24e9a8718ea41c508a18d726a8085993533c478809a20a12f4d50a51172844f50128e2f449865962202888ed0839c68e8588bd18633c18a2551b1ec5984d89217e5280fe8d8f62e8838ca202798578a51cc32c8993e14a55480a2214274841caf24a4786292535c284678c526ab085e8a518a6a83b5171c633ca391d13754c8388f16dd518b0e349c2fd1b0e64bc2cd0519e1d26a88f2c229a2c4a10bf32c6884f8cf2225e848a6a2ca4f4799351b623cc795f2ce56c508d127e30cb093749444cc5137117294d708711e584928c520a1cc898509aa30c3b49f0539c29b8a39ae2d829cc31ae44c4da0eae8529552b252ce360cbb93b2be3cc6d89f117236b2824aa614eb0871ab6236498c30e30b132c61a8e06146c82965162678618493142da689da1423849393d2264144f8aca4a2648f0ed0cf2848b9aa1c2284ac92740419e7185297e17a384d511e166898cb18a1aa6182f4a141c5b08f35d750a117a142528e1202352284c52156902628b97e4bc1c29799eae88b86a8ce4f8c39ae1aa9a8a706aa2e578c38f31b656c618d52be27c768af49456d2b18748c38c338b319e30e5f92b18744c57ac20db2629b95310738c2c44fb0e0e64988b94e246a88aea8e4d45752f15d3b445cc399e30e1cc479ae2a635457a0a153574978cf1c65549aa2226e9592227a294354af20e1534dd5526215e4888bb0a22e82888a6a17e9181847195e9282483735db711715d4dca98ae9c62ba8386194e4ac4bd230ce2bc4f15d09f1ae32c9892f2b69b8931c633c9a8a70e34141552315d41c2bc768e313230c538cf1664789ba563f841ce347450c1a28e8bd15e30c5f8f32028b85fa263a4659110cf4d40e55f26259c16d4711e2cc23d2f1aa2229581fcd548c23cd75d44bc2d93714e19ca892323a1aa1285e8af38c16cb32157b)))
(br 162
(k 0 0 0x0)
(br 81
(br 113
(k 8 24 0x1052bc3b8570ea47c39c9114e36c2f86d8e732424e4299e0f636cd509399e26c7f09511239c538d51922c49307f0aa4f85799614e19e22a6a125244bf09b1b61ec6789f0fe4d54309599e4ec978db1da5747d9251ee2645f87b3141b6578cf2ae4dc3b84289b39c44d3514e15e4f8bf28605d1c45f9223984c8c912a3b4458551671261da568b32f48f9350f617c4f8fb03b9266282bd3b36c3149b0c53546594a17a07f33c978b319293905226494aa89794a1875443a95524a3ecaf12b11636c479252762647d98114a27cd511d0aa604aa92b24a56422ca51323548293b20244c578a14d42c49b1964385389313236c9a92f0cf31416cb10cf44c4f9371a217aaa862a0a1a28d89a96617f44c8094326255c4f859a5eb584f8af35446ccb1f64ace1)
(br 141
(br 207
(k 8 22 0x26c618a710e4bc6587b9c214e09b2fcf739c49cd516b186404688ed33c39c129da8387f3461ce7d87da4e0ed41cbd1131ceb58b31014dc3b52f1131da20e678cb3dc5f8611553442aa488a116292832c2bd6b3dc30893a02a48aa15e30c769252ca50c21d2714a3ec838a725e2445fa3e0993dc5ad3123e126a39050933843dd1d11320e47ccf12534411e499273b4384384f72223447d9aa1da29c7d89b50c49c98a023686295f1c250c808d51a2614aa9250f724e47897a3e42851d9b12629c738899f6524aa92b24a28e76853a863545f9012622cc29d1f19b1ce33cc28d517e47c9890149d75)
(k 9 33 0x1ce1b44d430d1d0b13840956d2861da988a50619da2f83846d315511074944783f86d1b62bc3b436aca53447b022cc4943694b1264bc9b8912fc3b48994320e142619492626783694d4041b452c9b95f122a8a3e1863b48e925262689990cb1b625e679071312ce24cbf10730c48d3b0c324aaf889a3e1b620e6793132e29cad8fb1da26abf8b38ed1f6978bfa0217e30c888ed23c4d51f49d5d30e5cc61d5f33c30cdb286324958ae90e20c4d8c399668c3b92f14a3cc5996b24a03898a17c4889b41c6797e3ec30c344cf1f673889aca1867686794e1ce98836c8f17e9b85fcaf91d26a294648cb18a5ac979624045f89599e21c7d9250e73b426c6194e3f91f023da51a2738d51e64bc6280fe61afe53850c8988e3847399e17c20ea6a3e26a494bf0bf0b139ca50b12cc47c244cf17e17e529851e6414599251a23ec2c4af94317a2fc9b8cf39c2fcd5575270648d12fc5e8c5055294494db09b3b4474cf10a34a354e111d21c534cb0cf44cf770c52c6286585f9432ee4ec4885f1b62b464870a02c38b11553444d87710e1865787f15b494418a71f683870a6e29460d2f0a7162136618d114a494e704d95e1fc978cf3b404719ccf1ce10ead8629f661433ca71134bc59cdb0cf50c2bcd51e62cc9b8b297e0c351d0149c1f6938b6a8e29c978bf47d69))
(br 106
(k 8 27 0x186749132864f43dc879134ac4accf0d74442c28994d51c4ec244d749424489a6e12244d2f12f19eba89292f1135349a93d1da3442349147c166528c51ae3246789aba21548294d24a5842fc611a2524508bd49c34423e51c9995524a1d4a49371264898626c30d0111332c508bd1ee2cc62aba20229a574c526a1ae2264acaf8bd33c44d3d14a48c2bced192314b28888ed6946d94d49c344768db3dc3dc89a6e29a57c49d35246ba865867a26978618d73ec35cae971302114508cb0c23dc678bf15e2cc5e88d0c344c76a3eb685990a0725991f2262fc4199e1fc46935112254648c52462226585f8e64942bcf308a3b47d81dc318bf0aa489112aa19e18c229421d4498bd0a6a0232c7f0679426286290a618619360f312226cc322232ca512713e4ecdb5640a6898898be4f4ae9431f64dc27ccb0a148c1786191e20c3b89b1a22cc33d2f101294798bd0cf3dce1)
(br 155
(k 9 24 0xd70f71543ccd11b61ae618890b141c30ce70554bc878688618aa808589920aa04a6198a16241449d3d29c30c48c5514e494bf07baaa30a928fb0953145550113d444af06da3e324aa8238c925e554bd90f29c35cbf2860aa628629c218649c6ad3d122544a19620c398aaa8b15b454462a023680aa2288925639c8389f2ca6c482899222d290f1923454d1132622aa314a887111227cc31ce30a6b86194a1cea190121447c649270e114a6b92f26244c2c4f707b2cc29d610d71862986188534444c4f97a1ee14e62a0e0fe7388997eae8588c5132244af847d2335c4f94d17a1868392f22228e3145e9852223dc9789b44c30d250c3344314b30c339c30a6b90f1ee36c1fcc324a4bc629960c329449452a4627c294bd25e1748897e24e3dc738cb06735d050d71ce36caf91150c650af1250b12feb29861666286192718a838cb12318a5f892862a0eaf8738d718330c5795f36c2fc4881f8fe60c5985f1e627ca188711a49d1f093a3e3154d1591e65f50f057ab25754711f1f6978aaa2217a3145f8619ce3dc598cb25e8991e619551f615a918991a229c57d250c62b25f85faa639c196ac88d4f418a92a0a14a97838a5641c35c98a1e11a8882a8659b639c979072224d86295f1622f4528b319639c4f865a5e70899a2618a4c4928569ae2946486193e2fc2b647aa62ca878c2a9a1ee82870a5e17e89aba50c73)
(k 8 21 0x1252663dc12d230af1ec4cc9b0bf50c4051305508520e618e728687862a5e13610e879b61422625e9130f727c498db0c30c79863cc7b92621c5e8cb25e2cc4f8bf15a2024f430d655b43ec61ab21c2afa460c535cc09111da2447385f95e2b46882bca717e534888ed18a24cbd0bd21c3151310722643c524b3a4e226cf89190f29c404d712324c4957f05157c5f986a991e041d752ba6149a8db20223c731424c46b839a26a98bea4e41d0f18622cba86d26a574a390124e32c599431ae44cc511321e8292b2226791f)))))
(br 186
(k 9 30 0x714fc3151b25e41c3548728e22e8f8cf08d90e768248cf47457d3514741441c5f8a713521ce31590e354c4c51b22e524a38ed39c47c34433c738d158c1425690e1a2ac83597a2225f84998a718acb1e0fb38c9e95320a4bc918c518645ce10e32cc5284386d0d12b4a88c51ae184428bd1322c6528b33544946a8fb0b13b48d09b08e2343f8c510a294828b325647ca75ec4c4978e71d256439d131ae4ac9391f23a256828fb296a68388c5059a2e1c41c4c3161494318531ce54c718599163ec7f0d10bc474990e33b444445d1b296a68ae1cc12651c93a5e41c898372e257c1d5112ca18a9a861a9a2368b845ce15f41255320a1428e89e91d222284389050e127a5892b26438c8fa4a222404d50d12022f4498851320dc4d88d18a5f4a99bd352768508e122e2c43983723a47c7191106d405590b1294308ac8314a12e2344809c62266a95f11d3841da6aa2e17e8f8a68cb14218627e9a8ea1b64a8930e3294c2867a2e2f4aa870a0a1c66a8b58e71062651316d2fc3b44c95517a2c4d10a54942b450a3a18a6d4809668d8feb4828e3fa364948e95926233ca88768e66487da3a2f5510c94d46592b22630c918a7166162338495533143154709b14426c9310747c6b873a4e4048b88babe0710bd38d591964789791724e0bc798db1c633cb293d20a3b4d506a966414b896527a6a4928a510123c8e9112a63b4690af9aa45c9391d352a684f89b07166c478c324635c2890129a324499174c438c9e94d22e39cb28fb20a4c48e95338427a93889a9e4ecbb92b28e29c838fb0cb4bc928db08f39c8e93163d33)
(br 66
(k 8 29 0xc50e147423c49a62284808711926290519e36c4f8990c50ad23c8d0c31b61b847abe161315a91113cc3a4468ae0e63182489f12623c9b0494745442f4c538c534718508ae404248c519e4ac8291d3853306194f19e44c6b9174cc889aa2be8d8a8822eaaa66708931124046a8c32363b49294a0db04b08f1ac3198626c8e8b30a538c6486a99e99830d374148da4e1363147d8479ae186b083153732c6d8c90bd071314931124044046b8cb35427a6a99e0bd564ed05399614e5e8c91da528629334750f)
(br 42
(br 54
(k 7 16 0xa123c928478a1314494910c514233c58aa62aa768cf95f13149467d0546c2f4568c91623b4928cf4cc4dc2848f3846a84dc2908a2c46a9615b48e8a4a36e694f2f643c998cf1923b44a8a10b11422b8454d4314478ad1965ec405331da4946a9c615a404588ed23a49c2c49b1aa254d1)
(br 210
(k 9 25 0x4785723a73445c20e22a361ce4783155304546d6b37e08a7d8468a54741144d9a338c57cd11fc114d50e311a57c6a89123a7683f86a9da38d35071aaa0ed314aa8fe4745290526a39a24e769aa1261ec6448f1b63544515527ab0af60ae2368f8d11862f6718939da404254b88a111e628521312f62848e8fe14293935236124315492c213e71a4a1cc2fc4dd2526a1c6a98478e93b43457d10533c16224858822c28248721628d8458bd12a6289eac20a131428e9b96b1922346d93547c474ed0c546c8889e89f2c446c71aa62d618a8d8e356cb08fe36a5b4a48a12c21c62853d22216d114b11a2cd841c7f18a4ac7196127a1cc9311135424a689111c6354344ad18a3841fca10c558424a478732362b46aab63a89b9551f618a768e311b5ac689610a1355015a4a896127a478d72622443f92b22615c5285296154422e83aa627676835cc549c4dd050a68a66a8a89a21aa18614293ab21c4bd87318a9287988b8d725e41ccb1664d83a55509554c939053842a252a221aa3b483a6a4740e26284a99e2944d89f38d33)
(k 9 31 0x14a186508ad22230a5f8cf1170c311f5a5372a24ac918ad0c0a3eaf897a263662b5531315b488aaa73448832d1f16243cd110f4744cca99174141230dc3150f1ae58c8995124e1444d87b11a24c1a4a50a162424d114f4be9aa10f49cb18952a24ec9891d0e29aab49da1555a44bc99a7a4444451d113414e3091a7a266628f723a6b41aab4afa1448b868b0a2c42247307f62471a4a0e62d26a8399923b443cb10ed2443a4bf4d438cd12265b4988c322248d3d0521147d88d12613676850a021844484892a2c4124a518a18a8e83553d2aa928708c54142c4508e21da555510d513745c958afa3e48c534678b118a45d1b15530c44491891a7a2c56b0c2ad27d86796958445c298891864ac4c53d1f648c48a0a36a2daaab1227a625530fb38c22eaa89b18a48c315313b414f4f55f494a883b4d50d545c1969baaa2543b4a529a29ac28479f62be929051c6bd8388c28f346c3d90524a8e8fe08a494308ed19653c5085f8ae35438d7b19e246808e7059a367d8734d42c22faa9aaa53c48d0509344c4f4d51515345349eabe4ac57caaa3e44441c8fa6a22244ce324a18a45c54d9b4753305f87498a33c568c954c5986d861a0a9b8beada1622024aa9a0931cc5f94a2aa688a99da19e23e404d71da314898a520a384d512b28e41d3543dd5)))
(k 8 27 0x14e3145883f942384b283a93e1c24c8aaa221ec3591130c0e4951ae20c658f30298ea2289b1ee36c4987111213117e4991a1364c84690e2ca1b64a9c247823d371363845e864a0a48821c8f17a264588c93b49a8aa84a9da2aa48867a224cc554d10cb4dc4dcc308a21c244c917a1da24c9909b2b48289a843a3e70876a4a6a91d19f15f4942442443b4d462832cf74142441fd356044d468d0551c1929aa3e1224786d8a12223246889b132aa88e9553b433c629652da6a83a83512ab18244c312a26a3a96529e2f45951d20a344929171aa122444ed0912fd6917d2da6c4b28aa92a8089a816a0a354b6aa28d86a9631654ccaa9050bd1c42f52516d1969a86a98a18a498938d521c142678cb10e2f482870962344928d522204721c709221aa9b8aaa021c424c1d87124a25482a3ab488089118a1fcbf0a7132112688ed0b1494499052aa24e6a86a98a23c21c7389f14e5e8bf5ece3)))))))))
(br 66
(br 105
(br 99
(k 9 28 0x27ab894a1428b98327638c8294e1252446d9da1443b4710769171acbd0a156c4749d91308a5144f4c326215ea384f9da414cf088922498448d21da51d410a1354262228a74043ec768a731445c528cf08a554498a71f650c6b90f20e4446a94918ab2845ca518a4dc3194b13e60c7696528e1a48089122613e2bce309123a6787690e19ea089ea0a4c89785991b45c515470a514e988ad88730c4bd3b20244cd10c5226404e914520a226678e323a2f4e10a7126132438711d222421ca11c240443d5b1b60a14bc8294124a3b4ab2ca17c4f4c30570d620c97abe35463c558b310e1428999e498c30ae404298fb07e33c268650f61dc418d71961c4a686322621c30cd151c284285010a72949f0d7226628328a511230cbd0941344c4c520229a67955186414b28e31da224264690cf35449820c4d9225e8349d217a7085091e1c23b4d109b11e08a1ac930b321c38c5d1c214e50850ab61c26d88d0a7a7a5591320a354a51842cc3a44d89e9b627ca711b22248c8e8690b31c4538db0a52644f8e93b4474932b615928488a021564488b8ab44c404898a53544dca38d530c2ccd70aaa2e2ac4c8891ae2ccc51250a1564cf0cf1da2264f84d91e2ac658809c221c828c52f47f11312229c44c9b11728656c6b8a792f32c4f93713d48c4785993b44c47507282528838990fc262929135cc2ace911335423d050990db29ce128e1121ae5283293223c7097a0989668b8e1202594a3913344f7)
(br 135
(k 7 19 0x489760e25e98f0d13b41a44498a264c30c21c4b08992024747693d18a3283a4650e123c9f0cb0f3186479420a1514808ed2cc82854ca713e17a4794a25e3b4628a127a1cd4d145186404988c518b49cad8db2264ad3719e1962ec59845ab2176448931861767688998a294d5)
(br 162
(k 8 33 0x156509370e245c23c89186125284a389b12614e61a7a384798e912a504176678e31661429e9aa09133c990e30e333c4f0cf176b28539da2e223c988e127a5e8504bb156594b08709c68388389f08933d010bd0a529cd710714a35c5e8991da1566a88f1666583d87329e1249786906226c26d0113135c5e8b31131c44c4e93141865389786712626c659222f4528b334414a8b94727636c498a7a0a48c19c918d727649d5f45c599732b64dc7497f2b2524a696128254ca38db1063549d893256768528be17a2449893e16648ca712311e32d2f1372465245393159470849a0e33c38c3a52f0e123c6889e8ca1166a8689da5d81172953d11651ca11b624cb089f12a264678bd1da5951d0d52268084d8a11ae2ac5e8ed314f7)
(br 72
(k 9 28 0x22e2ac718615176c43995d1ae23c7d8a719e3626187193e13e7681d9b61dc2bcc291b2aa688528b3b2e2f43dd630c33ec67a4a18615e6889f1da3ec5391d25438c598cf25e27c5593218624a5591b1c619ea688bae25088089f1a22ec41ce31562cc614cf25ebd81842f4d11da45c54db12bc6b87313e17a55867986186b183dcbd2aa38d37132318988ed28e2bc97857a2e17c4f88f1ae658a988f12538c8d89929a8283448b8d72bc398e326e3b445c6894e15645ccb0bb14e24d2f07f25e7b89d95328e4dc5385da2e35c7bb0a17630c770a11c64f8508c3254165050a71561c6578f710635cb309796630c99047a4a67b6a10645c46c2bc8f3b47d85994e236658531b61dc46c719a216638c5e8e60af2f49502b95e4c84a92727c2bc2acf711e27c709472841265388da8e27c9b8ed5a41cc9b8ed2366182cc4a94711e20a539411ee5658d2d23b4508d14bc07f2ed1719630d7b13d1ee2ecd71131ee384468bd15e1666151b33d7d07718622e202768cf13230caf1053dc32c5304a9767d9aa1ee30c6888f1ae2cc65)
(k 8 20 0x6a8d11ae1564fc708bd97a32c4f8d716c49c6b89f2cc2947688d0e21a47190117a1d26a95e0ab166508509861442847117a2bc348891aaac8618285075a46b98a14a1663146189ea7e27c5b0a11dc41d1b15e1c46ba3a17a26e6b92f4c420e6191317a2cc6a91b11e2545d8af2621c47088933c7bab24744c4ab0d236c2be5992f20e529410bb3b4e9166234a98bb1c647443a2e18a4c85649895e678ac93119e6181c899254224ac8528e235c4451d0aa4c4bd04c94e494618599ee2f46b91762430cac9232226a8474af0d72ec5e8c30d27087b91b20e3849888f34441c2bd171c215e308719661aa6588b93e2362cca71da2644943099e0a724a5098520a594768bd47433cc310135c41c6b8cf314222628a51a5690a1117314838a51c2194479130e135445ced0c34ac44ccf08ba628886b870a2e15683a3a28645c929312567182bd1725e29cd15ec7f)))))
(br 93
(br 112
(k 9 25 0x31c4684d87735c3484719e27c578308be0cc2f43494e11b0d4a28a22ac2aa29ca52264183491723c514af9331951b25e5ac478ab0d72b659c95a465943dc5b21e47c898479b628c39c518ab9ee31d4d09b14647d5506193622c6d9261ee5788793e564c511b23e17c6a8cf1c61c65387715e234a68309561444788a165186524558db12627cc50b6694b08870a338ca285108a2451d0ab4142363a5450e72467d8459561b63dcc52aa2028b84787b14c404c70cb18e1eca708da9a719330a330c31c478ab29a30c998b60c52ac718c723e4148eac618e23e478e32864cc30d631d4a1057aca2441a49894d11630c468a123c5291d2aa0d23ec459c62c61c62285b11624c528ea0d21445288d3a22843a95516432c23d131c63a46188b6d41a4651652ac3a55116b14e4cc458a5404ad10114d15a8d8a68af3543a87b88095523ca697a2ca2082887509a24846cf711b25e36caf18443c9194e2ae32853887922a28a68e32841d48091b31cd1)
(br 147
(k 9 33 0x26c8f25e27c2d9630f31145985051b39c58cab29a5447d8a30a311b20e2bc4f9d2389112bc8285f136524b498929a62c2ad7d222174c295311b39c7994528427c3ecc51121c4888bd44c0d2112a297a544988a112a44ca987b1567b8889590a123c248b30be1a4cf11136c2f4d704d8c3224d50d50d52625e9453442241c5310d123cad0fb21e12546caf316514348bd08926ca99430691945991f1ae4451d0750fb224e30a28478e319e30c3dc65092688808d20ca7397a444344510822ac5691d21c45c6188f0be47c6a88731c236628cf28a2cc4f88f18e2b4388510921946a8a297a35c7686923430c7b85f0ce43c284a71464046b83ec5b21e26cd51ce27c988e918e1121b630c928f72848f8af3825a4b28d51da54480a36444598872940fe8d88d94641c5087b23e3cc6d9051ee2ac4a88f9331c63dc749512945447ba2622e618b4a7e43c28c7b8e905e2cc2f8a51364f88d99e04910e4151b1b643caf09f354889920a758c2a85394a34407735ca52563a4a485f0a6414648d1136254d50838aa29ced1531aa444769171a259483a9a2a61a214a6aaa2c2883a3a1b621c539c61174fd250ed14a24a1aca68db1ce21c97956414254648d135438d1d2bc6394515f15e1ce97873a8651cad8ada0a15ea8892a0e24a8f8cd85123c144ab0ab1132f50108324a3ec839231e645c344af1cec28578d114a6a8508b31a250c44c4720a30c8b8d51ce67a362ca144689052b26142ad5128a0842e8d516627c651d126219222e5089f514354a517d2e645cb292323ec28768a628e5142bcd11422b53d23a236828a297d0f62944fa4a13673891830a0e2268b91f24a55839d1738c36ca73dc91)
(br 98
(k 7 30 0x6192f1464cc7993d23e3dc3f85f14e18e7391b1332aca111f164388ed1b61ec4986197a3547484f8738c71ee9893b29a474888d2262598558a321e3dc39ce332408d1c4565252c6534ab076ab2b4819236b1aaa899a3a1d2284b08fe07f324748ae17a20e748f723c2542ace95ec30c29d171ee23aafaa60b34cce316143c6a95e0e92bc0e32bc710f61942e85f1ee448a311e26c5390f1aa4455113114214257a02142474d7)
(k 9 38 0xa098e44c748f3186494ad92309f41c9992b19c31c738be12419c650a78ce7195314e35c45caf0c317a15e9191e1ae878be85ea9e48ca392b20e47c799632d239cd28cf20a4699b1b628d1b11d324474890f710146c458cf21ea2846c9b58456c80aa61360a1474f7192ac82944da36248e91232664ac879864ec6b8282618ad11a4fc9b08d2bc8f0d723647ca784d95e2cc519590691925293b08e6a830876922224b08d520232827c9115e55831c7684055553d1b1ae0952bc35ca535432c6b8ada3a20c638ae11746c528922c646cc30fb14220e9293d20243c4a8cf1661424f8d751423a9e92523e2bc958572c230d590d711232835d632569f88f88720e4048d88f9d253c958839b63545195615553c9f8d51665148f1fd5f0a78a791e2b4b196528a4fc958fe26c2486526238c30cc714e28c899071ee4ecd111f0c309e9868f94f62cbe830d3d4ac769551134bc828619aa226468618c61ce4d8a7a1e48ca986aa7658422662d8d048a823ec678ed53c634c32c65351b0fb0c69f68d88da0e56c44d9114a2cca78558b34f459471a3e17a32a3a0bd244898ad0e25844a91d35c254a38a325e1564f8652c223c538d109b3dc1228d8ab23432505047922678d721e98aa2226474749311423dc488638e722e4148e8838b3a3aafa36544458cfa7e43c3dc4399e0a50f744c5384731c8288b1e62f83891d2629d8438af9ce2a88d88d8c92944907f35c35c44c911944746b92b5840c65289f3543dc28a6487394a8d85190e35c2d90f0ca27c33cd514e2b87b84893133c538d53444749899f11d4fca297f18e2367b91f38c1c46887f23c20abf90711d51c8b86393e54453ce311661ccf8a299634454ca71313dc3ec16c9f44c6b8b499f4fc5150f1312a624c8f1e60c746cd526d43))))
(br 99
(br 123
(k 8 28 0x26244c6a8c90b35646d8931324dc3484d8734cc28c8720a2622cd1b3521252cd4514e4bc5592307f2b45ea8615c4c9892a628c898af93636c4986314e13746cab15f4ec50d070b311b1fd8f0bd27c46d2f20a26e9194a0e92364bca096727660ca39332c25354f2aa144cd8d529229a9b95b2025949195e16348c57d7728a2cc8394f26229cd708d22615a2ac912ca574a69a914e28c4989f1ae48c98a3e266166768508c25242b5070ea45c6b91f0ad5945e88929a3251d067891956508db0af27c4787b0a128c2d94d0751c45e8690e61424c8449da15e809431ae32e538309661561014c49d95e44c449d26285e8a11d222e578d52ca46c53cab04caba8394d08b95e50cd10931171ac55a3e2ba185130bd4745ac8d891aba5348e91f2265642988f09927ca38919b6628498af33ce1)
(br 141
(k 9 24 0x14a2445984a678cb12753c4183593607633d47080a4e978570cf3065588f12729a202af94747c494aa95e04a618579013847243b4ab15a594388c315e23c708cf11a5e829e1c48708e5683896620c7089b22e24e9788f15e7182ac718cf3845187125e296599261461da33cab18624c579121b649c498a512726c478af1865382cc9b055a264c8a70a12bc474590e128c494711b6224c50a393611d57c3b53129e44c828db1aa578930b3136a18a190121c324a194a0bd404478e31233148b8d13846185289b29c4bc5084490144c7489796623439ccf0c329c284418a736c2bc8998a1116851d0b2b526d438ca50a14948e961262314a30831a27090549c6111f0af1b63a54f20a494678b2a3a24c8985791d2f42bc8e93629c474e30a111d2bc3898a1a20ed25e44cc53a5311a11da28a504578b322e4c4e925e20289889a4a1b6678978fb26e7185790131449497a3a4152706197a474678d518a4148b8a13847f)
(br 87
(br 153
(k 9 29 0x9389395a35c9d86b19324e9787f28e24e61893b2e27a6293117d326644315852c25043155528e22251c499556a44f4a523a898938a72be828bd862aca2f6b896110144c939053a40bcaa94d38450436c7f0a111238c538931ac58547202282b9847122524988c891d2fa62862ae223ace85ad3d24a4eca5899192244b894129251cb0b0a18549c8d15f2faaa83fa0a2d226eb091d38418a49d3d2aa414d51552ca28e6297d24a414488d6a3a18aaf8b313132438936de853c48d3120e51c9b33cb58e7029554bb9250ba6a4769612a659488898a8e4049195f1ae6286d92338449489932155384c309b1c2828488e1474614929651864746b95a23a25e7094a0a3226ac90714a3844c95f2a636ca38b2a2248c8e8ad22e27a978e909b2ca828b08d114447cd512f30a80a4e0cf494c29551da57cc966453418a13e88942988ac97d3225843daaa246929050893b42f55f2822b45851d1aa1c63b4a50752023b43d89311a314b30a53444c876931126648534ed1c624c631171122849195f0e22b4598db23a23a4c8989923449b14d15528c6d90538575)
(k 8 25 0x5395f26238c8f82299e2027086aaca17a768928ac9f629c6a8bd0f624c1f8299d23b42848931455942554828e328249426cbd0bd3a47083d94e142438c31230f629c4890528e3ec67941234224489da1c22245108d36c3847492635429c508b30821a46a9323089389399e0c23a49b3240ea708710d526c4c8c93441daaf9551ae44c618e92ca3444490114e5687690111224c538e1294192768a726253c6283ed313a43a48d15f36c6180a55f1322beb18ab14f3a43499f15a1ac8e93147c26d050748aaa5e8f91d19e314e114725e584b286b246384828ad24a2be8e8cf12638c870c525e234ad91f28e30c4c90514a47492a2613d564629471aa48c1ed170e71a44951d1c226e8889ea5e2229888b9132b44f489a022c2504989d226e3ec4692325e2cc3189b23c54c97a0e1563ed0549c7f))
(k 9 29 0x8e91309b404558769012946786791a1568892323e23a1a276abe14a21d3b0bd35c44c3ec4c8db2b650ca395f11235c9b3144c46288fa8653839c9b14e44c6798611f2648b86d94e4142352323a7084c4ad8e328e0bc9b84d9d2052936978e324a30af64ec2b21ad1723a70855abe17c23a7099e0ab3848ea3e1d22946d8bd50c828509312861ac8f8cf2be224ad0af8cf7245585f0e147c6890e17a10126c2f8e319e4954512212f1d2bd90519e988b0a762f633c7123e31419e5391f23a344e10712628884a0a747cd70a730c49445c4c52f14e3a47188d5ec6788eabe35c8f8db0d731426cc31070a745c918c319e709051fc282cb9251f632c6d92f0c51f61c4488c91a2d298911238cad9472f650c38cad44d6311f113404a195b1ce23a0725289b5d426cd50cf3246185292620a4bce315f2763544988f14a768929013a424c9914e2621ac8e973314b31429e8ab25e45cbb9832ca51c9b8489c6564889411a247c808bd01a4e91a24d8c94c43a48295f1b621c7111d156628628a517a708529aa15d3845e93d0a741426c830c6534648890a735c5087112f1434746795a13eaf87690e11f384ab09429c3d94b1b611a528748c4a3a55852a0a156af88f0ab21c611b52622946ba761f6294978d114221c4795520a6249e97b2b651ca190115a22471a261c23b4c30ab0ba5348b88713230c6b93b19e57c19e8ba8647c828a72cd87))))
(br 162
(k 0 0 0x0)
(br 87
(br 112
(k 8 19 0xaa8c28f9591c662830a2e1ae918ad14a36c29c999471164044bce317322e6a8ab32c54c3553333c14a30a821aa2f51b15519e46cb288f14a7d84a9550cb40439cad1b62846784d3440c24a8c51551a436ca6942618b286108d8c25842c98a2ac314a12ea54d1d0b299e51c2ace30921aa289410cf24c7b95114a8281b6a7a0245cbb88baaa48c9d86798618458ca524e47432cab264344ad3451b132c286baaa48c839171f629c3543a8a723c354a50992ac164c311b2021d4a11ad52474874a0a47491)
(br 147
(k 8 31 0xa515ac696914643c9e9333222243a54113d1124791108f2441da5e956131314a11320ed24a4f53713214a1dd7d1372b4564a128e0ce8d98629e1369b8fb1ee6883149191123acc8992fac28558c32368b82b8fb2365acc89492a24f4508a6aea51c8e89b98a8f89991f08953cf307f0a22842b94e1361863dd1b2cc1ee9b95311f46c47ced14e6d846c8793f3144c8f723a45c30cd119211e5990530ab0839d3d40425633959159314179530a617cc5855a3e4048b90f14e2cccf0bd04497a2448f23e36c8e8b319e324d711b10619e2385e89924a738c3966262889371f61323b4ab125142628558d129459c9e8712663ec9b8a5166808db38c2446782cc8f8ab33c918f718a5f4a49751915348890122e508db1ae18474899192294d5)
(k 9 32 0x871ee48cab1b6404569051ce594aa89526e1424d849166264244d157c32c8f1ae54c2b4c327611b30c248f322224c539012c211e6b88d9ee4ec2cd1d19e5e823ea78cf46c46ced186122a989b9362be47c7b94d2ca614829562be6b93b32432c1b6e892f0ba48caa8572fa0db53cb19173dc888c92b22cc4f4c311f5d48292b13d33c186488e91927696557c9d9aa196898649011e698862c9b91b47c978e70c64ac658f706a99639c5ea9e1ee6b9111551a259501276528739c61123a43248f90119e6d4c29560c253c8e88f9864ed1b0cd9562f5611011122490f0c91da22473071112478222999227188f9552364f4d10d11da2ac6d89b1267448291d186224748d71964a8398a39c635c889852aa4ac9b90103234499091112404e885111a43cda8e903e584248c90891ccad0d11c61fc5588215a0fe46cd125e35c344cb1d21224697b0bd47c46d1d07309326c8d91f2aa234ba8ab3244dd0f202988aa847d3d192a79752ca414a68b31da1226193b35430c6481e9a21c423a658bd1d21144c8c32ac5f50f13d3540f4ed09e9a2418388a7234a55442c25589b8534552acbe88d0f629c2ad1d21e32e555612461568b9420ea2848e84911d5842e9120ab2843101742ac4b30ca13222f6a79130722094708983aa3a509c62c23081d4a123c6451b038c4f27c4788d1366a44a87f0da29c690711ce30ce90c93b45847191b24c0555f41751d2843095b28e5a44749eb0a5248d9d136a124ba9652aa24c7686944454c26ecb83f93e226a988f12a5089bb822b24ac1d89214e184479175ec2ac6919b46c1924ccbd94226e6189f11e2ac39d3d072124b28bd0d23b46d07124c53c59879996196bd92b0ab26e8f85e9462aa899d226e878999c69888e8ac937156674b09550c2648554711927498514e3b488aa21312849ba0214247c918339863b464951354c5)))
(k 9 24 0x17a7388999e3cc6d8cb15330c49c7695614262838c7127c98849ce318a8f8d70c317a6a8628ab0c5284739c219e262688c30c326e8f87196613687865a0e122538488821866285e8e30d12b46291e11d30c809ae12229c992c223e43cd5041d37226ae90523a33ca68ad0592f42f4d108a708658619921a2768992941012f4e7071922678db0cf324448599f61224f9070c92ac294d70bd38435cc50c50ab2946494d20a384aa96130c18a30a3a2ea4f4988649aa2a68e9da2aaa206287519217c3bab26187694a2cc404e710e24c47ce314335426ca708f23e2ac6499e1866b823cc51c633c5350f13e708438cf4748b0289432f4c92f4d11322844785f25e6783b1123847d8f31b60a2618648cf12a19e8388f24c21c5089129c50cb30bd20e3ec5592f1c236caaa0219e1564bc9116630c7692313659c3b8a526e29c9899624e19e398a731430a93a3e1566aa360991d2344bd14219e64892a7636c539a90be22627c8f92f1aa528529662a24d88f91b24a29c47ce30ab32d3108e94a26d5f0b30e34bc46ccf23e48c33cf311f474324ab14136c26cd511b3b453a4e2a62ccd70991ae474c50ab14a35439cd11162b47998f14217caa95f13e2646794120a35c6d923384f7))))))
(br 105
(br 162
(k 9 26 0xc30933a43a4528712fc598588f61624c83299617e5e88f0bf38c45ca11561966882c4a52ca57cbf8731363845e85e9561626b843a2623c4f4bf12b405070bb3541c68b88ba024f84f4bd07b2c44c8ab1666782c51323a46c30d171421425e88b90127c404b311d226ad85391e22645c8d8b3107284479411326788b9aa0be0b31fd1713e3544794a17e4c4929ae1ae2fc838931aa23d2319c2949787f11e7682c4bf0be33c4051b0ba27aad9471d21c24042696520a27c5f8b313248c8f08f0cf41c928ab2f423c5f891ab627c3487b0e22ac8d94a20e9b89785d94e1dc2f8bf26e7187186793e0ee5f9aa17633ced49c23c21c558b99667689b13e51c6189306a29c4f4658532465f87685599629c5f9a236c23ca12260e10ca9ea0e3a49a90519e1566a832a02638689312b64042ce41cbf2c4a687b1ae3a46589f0e214a5984c9da166478ad8952f42943cd171f629c808530653443d8bd0b12cc769761a20d14f4a531c29c5981754d2ec5e9421666782eca50ee33ca68c717a264509aa87848cd11d24bc6a9172622fa45d132aa24e44d410bd2263445306aa2e504ac8c718d5f4d88bd33224698a4a025156604718bf70ca09371aa4043293226253833d1322e4ac6b12525e44cb5ae61762cca988f39e2c4638cf17a4eced04ca7a828ce8bf12362cb28b14742cc594174b1264918951aa2842cc5505e22ea39052620fe0fe6588f11d33c5f93116b1c48b29a20222d4114124a53c6d92f14c1265f8979666889e9432564c47051d3b49ba968b92725e2cea08e92aa5f45993729a4d4a392b1c216651d2312726c9d8d712f4c451c359372aa1549884c99620cc590744c44c919aa1b64bc929475cc535050929422cca68b1475ab10722e48c988e911332c6a8749da5cc8285089e97a2c51d58cf7)
(br 174
(k 9 28 0x3a86b46c7d8e930a2cc918e32c44f90709f17a33c74956226978d726212320e3a8cf23635cada4a2462f645c748d74145512728e41c478809a238c7492f1664c4898551ae3b53713d0b14dc4151b2a251c808ed23420e9292f1263b5b509b14e27d5508f26e4bc988b30aa2a6aaa1e2aa2ac768a71326389e84b0bd4444995910733c1969e91b2341869e88227aad85d9b63a4a69472843b4808ab18e29c678991a22c4a896528e46c939255f41372fcf30b123641c978ab264599251da1a2718bb19626e6b87116523c638ca2be1dc7188329243c5d8bf1f61564c85d9361322084f8ca36c748ed3543cc598bb132162559511da3546ba6a0ad986384599312aa50497a6e60c49953053962a386190f3b423c838cb20a24c8988717e6384397a1da23c8391317a5446595617e45c9e9472fa43c538cb2ec2ac8b9aa25e264658831161325394f10523ca39072fe2c44c4930c70662c44c8f64fc49cab18b27c45cd538c4dc588c735ca5)
(br 198
(k 9 30 0xaf2b6528ed1133dc3b4ab24e24ab4889ab2da89daa21252951d3b4719311425c4749591ee224938ab2a24756d28e4046780527a1411a2aa9171da05d5541102a7145592a142a682e9320b34948e91b13211c9e94d0a22ac1a96215e5e8da85d0e238c4789917a829650528664bc678470b64743dd051053cc7491113220a5887199b4941e65e8a21c6404a10612a235c8094719e5342b93d2357d0aa949136284054af19613e5f8690af0ab45c5f8fb19e1c92a4943ec7b94a1424689913d2aa234bd0a10c413e4a89914a1a8468891ee23c4f83106aa685e8a26a8aa86ba6e137262399ee51c8088b9da33c4dc3b5534944dc61afa26e54cb10a50c32c42fcbb35e5fc67aca246236b29312f410e8d8bd0e22cd05021d071fc8292f1130d6284f719e55830d3717e2ac1565899e15697a4e13b46c9394f19e254a389f2624bc2fd0538c2942ec9f0993dc5e8ab19e284d50940b146c7515625438c4bd7316d4c4af95b0e354c2f4ab14d544c4897a362aa4bced0a751c3850109533c1428098624a554a6aca0e925452962cc8308bd14e30ca68308e32c467871132828aa87527a524749471263dc4589f19e284928fb0fb26421c6594a11e769aa1e82948f12546c41d552fa4bc8e89305994a32c588c32227694711b33c11e599ee111554838e11264bc938f716233ca38e6a7a7148e97a236828da87509e95e5297d12611e8288b97a344ab049aaa4745797d13e534508b139a3ec41cd10af3b429441d170f7345251555dc6788da0a71830d3d1da27c678771361dab68fb0f7284a690535455)
(k 9 22 0x1862ca3b470913396555371562aa32c76965132808bd0cb17e6a86a8990e22fc5e99e073132a99623dc35491a8e14e33c9791e0af1ac4787f27633c9592f38c595310e30bd3cc748879aa2cca38f741429c45c4f8c3224888930a5264294ed15524a688e90c335421ccf0af40434432c7b2ac594aa8e211124a529552cc30c838fb1965cc3591122645c9891d284c70d51da26c6b89520e0bb294754bf38c4944490526a504768bf33c1aa5d8cf43c35c838bf30c534aa9412da51c8e9052f40c31f69e95e1c49889f29a5549aa0217e14a5d8ca12f38cd11052c4598611da6d49592f27a38d551e6194534d51122466589e97e20e6887196624692838c952c5370cf25e49c5a5071aa1967689f26a558f71542a222e10e76aca2a2829d133a1daa38a896538c20e5e8ed1a238863ada2ca8095515529e544a38b14dc3d2b653428e9a8c324a55468821d4719e754bb0af27651ced30a40451d4d156b48808ed24a554b495b2cd1b))))
(br 93
(br 162
(k 9 28 0x938af91e48c57cd512751c958898a6a0eb68af88f50c2f4648ab1e63447108f23a48c950508d110e324538a51662c52743c38ccb0d52344ad3502e9d21d2878ca1aa474919c225e3b48094726245c35d2515633c45c9195b13e7987995f39c1e63fa3a0fe25e808b11368389290738d6302e94a2cc5384f8808951543d8cb16629d630ae26c478bd08b0667186a8a211e1165e94307615c3b86d14a0e4709350c6234329621aa24e458b316239c538f33243a4919251ce5083889391e3a4738e31c23cc978a72adab08b99639c2b8db0bf38c3ccc90872f4618d10e32843a52f07b0e26788b9aa0fb33c918bf10e47858a6a17e33cab1070cb2c4739da0cf23c52883acea38679172cc344809c21d244c5f8951aa32c9b1011432ce6594719e17e558db11e4143d8e91666385087494a34421ccb18623c5594e8d8558e2838a11922c4b592f1da344598a70ba3543547b1d226c8e88e99620e2829a8d144c49ce3068a821a226d732465546d8a723c3a4e112b50c48d3115f24e24a478a7a5e32c32d1d15f51c32d311ce48d170af88320e468598a11ec1c4ab0a625433c64a4e262748469273544789397a4d449c9aa3a24a5049aa2603b94a459c20c6284d10d50e72f49b09191614c6588f22e384b146c4ac9e941414f7)
(br 174
(br 141
(k 8 23 0xc38438d11468395f0a520e22cbf1da59cbb91716339c3197a4595a22e718a10a6286739052023a43a4679aa10123e4bc6128c4d4ed12523c36cd10cf3cc7da4e04395a938a323e23ca70bf14e4d87d88f19e47c5295524a35441d1730c2ca5f94f23e4bc4794322e33ccb96d2aa98829e52a0e17e898d6a6217e4d88391e2ac23ca7199624b28b2afa57c67889a0a23e56c98a4a18623e3a5273558d0b11aa49c808e314a3a4e10db2ca4d433d1326261429455a9e1f6738e322e24e5f88f25e2da57d551a112f2ce529912aa282b293147c3a48fa4a0e90ca9391f22e29c388b3142808ad8e3414c7)
(br 69
(k 6 18 0x8b8d519e3a449c67a4a26288855a7629433ce11860a549d130939aa58cd711353444c92a6a14d1621c4648a549d0f0e339c30d070b293527a3247491718650c498a519635d8b2268f8b3)
(br 159
(k 8 21 0x27d13354ab86a97e1c49888fa4a414298e90d1194112544309aa6b85fcc31da27ca50bf38c2ace713518655d0718b20a45c2993125e8788789f55424e5595a36c2089b25e6a86a89b1060d8bf09b344768e30ab39c4bc8f90524a538929d226a1c693a0e20e27c688a10d52ac16ca70a738c58858afa24641ced67c156cd94d0a723c179432fa3b4298e355c1a245cd525e8784d87117e648622aa4948889b0a635c2fc6b8c894a27c4d90525e324d508f1c4324e311f222294a71ce22647ce915317e7982ad2741c4311f25e48c7988f20e4c4cb)
(k 9 26 0x11131c5f9b531645c829250a627c35ca186397e3ec678ab1431ecd50ad38c57c888e21aa1c51f11f22674827c752463a46452541c1c4f312332c430fe05f98e1c617e299aa93888a6248c1ed1f1a741c31c6ab160f633d5311326241c8fa5e23e5588f8d513679835cd518e65af615b1671f69392f29a53c439aa1aa88826cd513e53c218ab14e35c5891123c838889c617e35c87a2629238c8888093344d650bea5eaa8a98d54d4226558c7aa6988a487495a4d4c28b316244c0c56526255430ca50ab1c62fc7d8b31945945643134441c9a88f21e35caa8e229d1f54443c6b93b1d250ca78998a747c9888791e21e829070d7262c58639c614738c638fb27654c61a260e302aa3e4bcd554429cab0554c4638fe09b31c7187f15a8b831c8fa864c5252ae2264c47094326a3a49286aa3ec3b7a07749c3d96b1e632ca18709c641c9791f0d547c52a4e5949d8bf262554be9050fb4bca186797d44c69d230d8a4e44d531460a51a22fcd52fa3b4550d551c6b8e71271c64bd07544cf9696ac4d4648d119e21cb294329e10d512664bc5289b3545f8e718e25e898a8a6241c414528e138c5946a8c72468881dc688bd1366a8568bd1ce18cab10531c9883287544c3544f8c7294246558d521e645351011aa8886391f38c2a26a98b2a63cc3b47b1561a4354750a3194828d091e156e68a891f57c2948315b21e9a99f61c0ed544a541d270c72264bc188e12623cc5690745c22e50c4349599))))
(br 54
(k 9 27 0xbc3890130c414ab13f4d4095d105098e2986102511e168ed0710cf58c494611da5e86399213623c5692334413627cc5ac632400cd11da16c150ab15c58c7508d1942b4b110c28214e5094f262638c920a1424786515a3b4588639a27b83287d8c30e74147b8a71da55aa22c65442ad3d20a3b40d8531541565e89b08f1d4588c90714d4af1351e62b4538a991e4589384d4ad1271ec518168e2558650871920442b86521e35c8b0ab2bc1da5591d1a24f4b68aa26ca192a13644ca995f2da2269a8c327e22ca88950aa2bd5507105ea4e26c5fa4a10e3285514310749cd11271d45088e99241427c829c2554e3052535324a79171421172861c44a992aa8aa8aa2aaa083897a1962f45f85311e4c4618a714249d250a126c17450c3ed3521ca8830d350a62fc539172546c4350710641c55505e0e27189b18e23cad0db18e32c6188d1942c4e10c32fa1548b8611da2343a82d29e26c5e8c963c0e2aa9a20ad33c6d8c717e154648bd1422344da0a05fa3ab28ed0bf494638928be5b4a78cf25e47c508568c716236a508ab2a2525351311862bd5502895a328d88cf2d268ac68d85789b1921d41c86112a24a468d10af18c7682a89b30c186b68fb11e684889512b22f44d88d31a1d4308b29a22da648ed20a93847dcd2864cc7d89b08f95ad8843a4a1ee519ae11f5b4a48d1384d5)
(br 42
(br 198
(k 8 28 0x1272ae57c2eeafa9e1da405172b64449195e30c5553b2620769391d08d2aca494730a202a6a360aa8cf46c89a2e4044995913e35d7d1252bed2829293a364f4d28d754c23e93af630a2fc8f8aa87651c998d12461d4da8c32765b4e89591ae49c8e95327a6955105455546caf843a4a0fe6d8b113e2ac8f155384284be8b30e921c5e8558b61363a4c91413cd0508b1f63247693328e4ac8396d2622aaa88e70f72da8b870a264ec5f87117d694888709a517e3eca50a549c2951d0bf4943850538c20c6481fcaf21c2bd1f17e4ec4f8689812f6928a891716c495131f617a6b876b4a0c23b54d0579a248c8d8e914a27ca09c2414d5)
(k 9 27 0x1351aa414689510d53b4a99311354745f43226a9074f47ba4a554cc85fca787f70c5f87095e50ce311d13b1490a151d692a69a94f0a35549885f93638c4d4e116961421c76aa21ee33d0146c3b4a890511e714a188bb1e324b687512a0f69a86b8bd22244c8b88f1a22b44953d1da414d509e9232ac8391125653c2b9132864c46b8be9311ae5b4a18bd0bc658e22cc5b4929c602d3855555c1ce828d11da714da9431c24d447cd51ae15e3888baaa49459a660d126a6a9551da87854422c611864c49e95614c5ac29a478c2828ed14f2a63244d931302664a19854942ad410ed34427a33cad2762bc1f668a4e26c344bf28235a9289f163294494c914308947cc89ad4d42fc8f90f3a43247d88f534404449a12fa45ca489b30a21c9e94d35c644688752f44950535428555117083a4ea695513649476859a7624aa18a8a6223e3eca69411aa70852895474355051250f7504a338c6044db0a2829a9892e20e49191709a684739ad2fa4942268093b554224b89f6cf85788f2624ec8e9251914d4ed2c620230c9391d0cf3549291f30a2fd691c22921ee929621625350509317e50c519351c247482882b0a284989491623a823ced5451b75430a6a847cd52b650c44cad13e2cc9e8a315311a5089eafa0c65886a9361aa998588c94d43b42b4d53dd252222f42ac951352a6524ad9310ea4f4be88f5343b44d8bf1ce3dca392f22e5248391f1122c43a97d22635c9891d1864f56d0950ea355051255543548394a192344a497d2d651c6d96d17a5445289daaa3b449d110ed3543b54d0d11965451d1553844950538da5))
(k 9 26 0x23a3b441d251c626c33ce11ae43c888f32a6354ad94349c5f91708b38c8988b8c749431cd70e317e30cd3a0e20241c9ea5e25ea38219a21aa18e1c51122e32c7990733c27c7189398e194b28d10e350caa8d506aabe45c5395529270a3eb188f8ed0a51864c4898d717e47c4316334458ce30d538431c988c31c23cc6a87f1ae28ce193321e4db7a1aa35c5707d9aa30c38d252fa33ca393d1da0bf27cab0769c673849ce317e838a99ae0a238c8394e2a633c719a236a2849e90715619e768d12fa444354f316229c2995315d3f05291d26a5b5692623846b92701a28dab18e18c3897d1da39c31c9f2a64d42b8639562f6718bd93626a36d2f12757c431ae2f67087f38628c9990f27ecc86c471a4e2346a86a9a21169a8328e91567085194e14e768469491aa684b28470b2224748a10e250c9a8329434c445d1320235c688e131cf70a50ab1c61163f97b0a5474a68a8aaa57c4d0ab1c4294af88f0b29289283a10738c5d0a50fe2ac308210d20e43191715e20e2b47196d1234f474a4e26c9505d3845f48291a17e414af83b56549c2fc348211c60ec7119915ec289586212a4d8ada3a2aab687991a1274152507707121c1c45703b63c3dcb3127284284e329433ce146c32427c578ba0ee4683d8288b21a82e86211a5444f85d0fe2d84685d26c282938690a2a68e135422c9383187b0d21ac22c518ae1eea98610fe4384588b9aa5ed4d08f9ee39c5f89f38c1ee938d53243dcb30ab1922b4529551c448c534f71920eca993615b57c8f90128e3b4cc8a50ed23ab282b9655b46a9490a0b0a404a493b2625cc73a9a22e4ec8f8d529a324618e75545947b95b4143dc3b87114a39c57c8d1131fcaaafa185414e10f71ce2fc828739c27188f92520a474b68e12925586488729e4bc8f95529d1b0958d)))))
(br 99
(br 123
(k 9 25 0x3f0bd4ccb991713d2b48980d0ca2da6a9550e1276285050a1a269284d525224384328d740435d470a59c2224d108eabe624a39731aa4dcaa9a91d21c4689433b450c3a8a1996988264b8a4a0c22f4225352622647f15f404708475bd11e3844c94a2866889a8ad0ea236aa865a4a45c829aa11715938491b7a24a8991d2624153d08094a2b4688ca2aa246b293529e5042b51b29a4756d05b54f2ca3f9a523a768508a319623c4d4ab1063444d4a71993844d50503ba366a8708ca3187a29e17a898d70a34149891d2da2fa645351354044d4ed10559423c991c21c22341d4a734426cad0890af26c5f8ab1c22b4d50a711a344651b42341a84d48b9962b6a78af8d12868399648c6b94f0ba38c5991d22e5f88d87f26441d7312338429c9f03d23c4bd31294a384ca0a24a368e907b3243b43693d1ae23ca185d28e27c1f9aa09da4a45da11aa51c9794119e23c4f96d3925944c9051c23b4bd09314e2ac2386323a264594e11814d48294703f4c426489a0227c7489b19545)
(br 141
(k 8 23 0x35451d6513523a64467abe414c18689c255420a7194726a59438c6795a3b4554a19a21943b4d51b41da9a9550fe26caf8a530a4946a9922cc13650d55404a68688264bd186528ab14b5944c4a70c325e53cdb17e3552f30644c4188f22e2d65f86d18633c4994d0a5194284db13629ca1a0226e30c7d8cf136355470e341474a8a1654d4a196d1da5c4a494f0c89814d4aa96d1c2368a1b0a4c4a6a3e2ce50c8b8ed09353c59893abe29e57d551015142cce318f2fe2fca50bf29c3545699e1da9a8538c1955262769011c24d46a8cf36c202504d79372e6938b68d12e24042394344cb393147c03a808a126a748769130e151c9aa5e05697e30c5594d354404a11132f42683516629c285352764c471b2223e9289b8e34155d)
(br 87
(k 8 25 0xb4508769aa0f61465285f87b1fc9a8938e23426a838aca3a8529121420991d4d51a21c4448d70b214498a020ea354e10710bac38fe1dc4c8bf20e14e64867abe0ea238d126e38c2c89e80e94a3547491d0b2708479121ad404a389917e344b28891c624c9e8e208930ced262de843850b4a044418890143844953508929457cd51924c41515f4143544f5bd1da38c4487114e2021647194a568202688ea24c568e32da164404e10a21a84789a94a4c47693d1d22b41d55f1344046a8830ea1c49899106a414bd03853517e4c44983f10e49c7515a2f40e4d51921c433d050d138c0fcbba4a1920ea9388329c4c4184932343ec8912709b3545e8833b46d)
(k 9 28 0x19e1c54320a1da5949b0754041d56d08d29430cd50994d4344ad8bf0e22f45688e38c0ea294a39a27084dc7693624c6795f2862024385f9921da3883893730c3446520a24a718404c33846d0c217e414889430a144c9a89aa4a2b43293b13724a6a8989da11a8f89a92520a6b87693114e4d47094aae89786d0b315a768a18b326a6789897a57c9d8d70bd13e33c6b90730c5f89a94a16d4bc4bcbfa6e35ca78cf26a3a448d2519941c4bd1729c0da1291317e718368a719e1568991d384308929172221946a8a51373b48293509f1474bd231012fc50c1d92f0bd384619231173b444c891ae3faba12f29c618d52261aa6789ea4a2025f8e91921965e85e9c64154509915f32c2ad1d20e3a42fc469aa09345cd726238d1f08e98910e354749561564d94f1554c4ad85599e51c1aa4f4871b6554978e926244c6b84a4d444b4a1b420c49cab40449436936568839261d2324688772b22b65e8d715f294509071b624cc309912f2f46793e14a04a45c888cf23ed2852afa14a3281e8cb49445ce92b6598898d294a4bc4f8751b6194709c615624c738db0a627c4689b1a25f85692f17e36c13b2b5a52947084bd3d0ab47c5f9321b6508709d21328b852a220db2b5070929d26494e1474bcaf93b2fe53c71889a4e50c3551724a1aa6788b8f628649cc29651aa57c679354441ac5f8d126205e9394d12759c97a3e142226569d20ca2262fd2541d5d097a4653c4f9171664045f9311c62846491317a3546786ba4a3a4405075142650510d63))))
(br 162
(k 0 0 0x0)
(br 87
(br 54
(k 9 27 0x11e38c58833106404a499d2da09b414ce90124e5e8b5959494658d1092a6e4748d8e32f6404a896d2aa3a85591a2aa4a8e126c5e91f1d235c4f8fb1b60aa678829862646588e9a224ece8ed093a6e24e768769c648d2508f9564685952546c26d6d1370d10a24d8a71b61d4468a155419628cd11624149516311d2c4e10b462c5688d85a9a846d351351544d5051626484948d98633c384e313624c28ced2aa0992b5351ae15a5f86591a09a99624cab21e29c3cc5591a11a3a84685e17e2b8558bf39c32ce31671c6678d72c42b4564a395520a265371362848f0508d133c5f8991c449c15c552da35c5091f14e3448e91711a3a426a46aa64c44d4ed34a2368290f325b510519e0ec508939c632c768718cb5546d8828ed1424a85390519e4945889395624caa98619620a679c21d2554a985599e3eca7a6a0ae6b88296d2825cc2a8772620c2aa8ed32426c929a2be86484aa6a414569331552f4928809963447688292530c4d44699e24e7188096d384d5)
(br 42
(br 198
(k 8 27 0x3a4519250a51551a23f852a4e282be8b129a2aa76893a4a0fe6d91e1622f44189508f11c9b05e8c323d051251d24691d049c678cb3dc3b4671429291f1d266c4993120225422e658c3554a394907b8ed2be5dd552624eca491d5443b54d1516151b1ae3dc619911d1544988cb15a1dac48a12022be6889bb16445552e2714589850a54f49391d19eb68618daa367089286197a47c414a136a192c28a50c9504494529a214a7089eada1116d4ed185534ab0bd25e4ecb594136a36c598c28934747d89b9da1daa684a9622825f925036c956143a99e11323aa88e124a33d0538c24e92821d4f4f48088311724ec78a0aa213747d5913726c4dc8f89311a59d13127694344c90e317a828b6a7620a196769d202f4f4929ae10e708a08ad53424a659411864ec648cf29a414499510bd384688ed184d5)
(k 9 30 0xd51250d547d3d0d56149d93120e44c919112361332ac8d95f2b229e769014d4614c8933474614af93d1c22fc8993154c26e2253d1ee404be8ed20a4789a8be9c2aa8e689aabe4dd0f0890898c28f88f03091a9e9551eeb688f9c627a2c47b91323a4cc8292526c4d4c29131c64c42c505105474b6848d375548d8ed5453514247ca08b312a0aeaa88f08b1da4d8459ae48c29a4f4309aa1c44a91b45c5b5770b34ec9891d1353ec17e9a8931aa45c479372024f4c314727a8286a835501292309c21c22da4d9a22da414769231f630c355812ee44c5293b262475710d51da71845d4d12a554689051f6c28bf96b49438c8988d8ed1b6445011921da8f8a6a4e1aa4994116d294af84bd3d33c58830a0a14a2848fa3a2be9285f8644ad1622fc508d546cbea6ab49511272463b45551f29a2c4838a082b953554950d52465585e8d11d448c9591f28e2c4978ab24e3ecc29992943a50515520a25476a2e23e0fb614e347466455a4a1ae1aa8f8cf4d57b13714708f4146114a4749a8712aa0c2ad89b912186768930ed29e8f86aad6186598c29f6324554324d534435ccf43dd51251252be9b97b2a624e4f4e317a1565a45ea0a24a468829c220aa6888ada1a238d550ab12738ca500d1251a29e8890ab57d9f1251624dc33c478519c61c67087b23a688929e624a7491115c24e38caf9a28083dd254d449c8094d35403d2953d1566155113d20a324448cf2da24c3a91d14a202aa93543c12a7b8d719230ca690526a354499a10772c480afa1662229b8f717a17a71931196554a689b19e234648619aa1aa9d89395525441d353b5a5))
(br 30
(k 9 29 0x9391e2b4509232541fca513d384648bd07114a2f46881a0d42951d3a2262aa8594aab322c4388ad17a4c82c441cc3196164a53b40e33329385117a3aa4a36238c708a8932324156d88992563a4708cf26293a0a1a22aa344e122244cc292524e24e7683aa0a6a8e21fcaf96d26e14c2b85f0f6384a384b1263242095506a734688a89aa4744f5251da2ac24e508b117e2cc658991c62f4688c292a132b28929aa2a2aa8c29d15b4344e11da3a85e8b2088a993d29e1aa709512261f6c293133a1aaaa8a89da05a8e83844385a718998b4a3e44c1c4384c315957d3d0e15cca38619da49498a6e05a2aa7094611d5947095146c1c646d5125e4c49595523a45cb492508f1eeafa0a27a4942f44a8750b48089330a24a2469e9852266a89baaa23899882911167554b196b544bb97131228cea91d1b115a624bb98b5944cc7088f1461c4989c62be6151b0e12be324d51313b492b3227a21c3888f88f9595553711f6247693123a878718615b14dc8d94110f3b56d15120a3547b9011da156494d2a7a6145188f0cf1c4aa855a661c22b88dada43c2aa6190514e9b88e90532433c5447f38c636f429432c1fccf3549387510107f694bf0a10a2a68658de8c6558318a10a51fcc916611b196de8679aa708de8a12027442683520a2642e8ad1c5351410f74141753d2022c4558cb1da4741c8751a232446c9b8a796b57cbb98508f5ec55833d051ee47c808414ab4f5271315c476882a3a24eb685658571441429caca4e3b48eaca25e1fc6782e9272b4518cb38c65c2f8fb11b2aa5687b13e2ac5091720224c3489919238b322aa70824e648ed14a38dd149446ca38a49c21c29e9331ae1c28b93b05699e21c5296531e9391124641411d1314d087384898c62aa1a2ac9131c1414a494d4dc53c939da2460fe52a4a24e524c93558d)
(k 7 18 0xb28aa8cb57c7684a9551425284a95a14449ca089a0bf1563f86319e4f47685108e9288d9251623b49e81123446c55936199254aa9c228e15c4693d15a23c15a939862f4498af99e38c70a0a11a55abe6591717a3247685d1860ba4a8fe24c1a48b05d0ab104478f60ba4d81c9c20842345689b1c238c2b86117a2882856d3020c24a8a50d4d5))))
(br 123
(k 8 22 0xba1d45385114a3b44c5650e22a257d5516547426429d33414226aa89b1c22f54115f17e235251272661b69185fa4a17e6a85fa6e29c384d1053127344558ed1aa8f89b8cf15647d1369441411c950c24d43897e29c6d8d713e4d410e388e654c648b11740e29289538c2f4e1071095344588ad0c21443505f29449cd50bd07133c538bf1923a8938ca1e8a18688e2478678479622cc978599a21dc23d37068a3632c5f0cf54c474e30cb0b33451f11f1944dcd70ed3544f89b91324e5c4ac8a50e3554a493d26226c20c529a24745697e11b1a247d132460c29389d9da4148e97a2a88293511323e8d9531514c423e8da86156478929c617e4d892a6e11a47c979512be3b48292326e6a84d48b27a414999250cf2c40d8e312326456856525344298679da29c324db49c2c4d70bd3846d)
(br 141
(k 7 25 0x1c6738b11da25e438a712f4c48e97705699e385470c917eb38494bd1961dc2f8a713623a5fa0e107107494cf57c41c5fa3e15638cbf2f45091f13614c569010bd534598991e61dc2b4a70a718cb3839ccf2c42ac650b5a4a294a68ed34419e64a0e3ec29cdb14d3552708091f2b6c797728e44c24e4789a94267833d476cc2fd3112739c33cb114e0cf5fc630b117e3b43b8a726c24e929812da5dc828cf28e66c6a95557c41d1d08f384c3)
(br 69
(k 8 24 0x10f1ce4c48f3165f43b89310e35c1866a88733c2f89f05b0e25f86a8ca19e658c904799e558a708399e17c568bf2ae4ac4d9c62d638c2b86537a1dc4794714e35ca18cb47c49cb308084395f4f45397f2fa5c4c09772aacc9432da44c30d471274c46a8939c69b88792316207e5f95f10e28e8385893e11a1c51f0b291e414688d713e3245f95526a7386a9da11e5389311f2226783168f9864f4438e930a3ec6d90514a39c6a9112ac19eb28a513e5546a905256384e308395643c738a72fa3ed1d5442c43a880a1e47c254bd10733c354bf10126e6586a9da23e6485f95a2cc2fc618e12fa21c738d52ac3548f92619253892850d1f49c6a9572aa4149b867a222942f50713e29c7092b1367185f8cf4d587)
(k 9 28 0x10725e24c389772764c48888d2564744bce316d43c4f8bf0e133c3ed1f0be91123a494b989f2ee5258326e3cc7392317d5ac958a4a5e2ca3b53b15d1aa4dc9eb6a11f5946aa9a4143a47d8a7192a3a4e0c302f2fc649aa3b43a8b316229d3505f85fa3e6a89b166af81c4cf24e47c6b90f1b657d430d50d535c7395319e15a4144f956136414bf01ea0a554298d523c2fc9b965132538539da23e414e304798647c4989f1c6234598711aa2fc650a717e6882acc3093344588ed11e5281d5011234dc538e728e524a18cf0bf4bc54d3b10119e888ab12f41c43d5526a2a6988b392f26614a9b95544c2da618a5126264588b30d133caa89ba6219e6b8a747c2fc388e109944ce3574162448a994a33c5586aa6a19e17e879264742b21d4d526a24cc28b1166254678529562f42ad810cf44c9891d47c614529410fb354e308097e33c6486520e0cf0f66a8bf22641d5d16638c38ce734427c5e8cb26233c9a9da2ee44471861a26aa8aa29265cb114a264978fb282254aa8294c32b46aa6e344598bd17e3a4c32aa51c439131f64bc8f85e9ce1aa6b8db15d2cc30cae8e61a2a686b99629d01048cc30c34053713e4bcafafa1ce4448f9561aa498ed0619aa3848990533c254828e71312fc708a738c2b28784ca3e39c598b114e9a8618a512a4bc688bf2be4ec6b91f19e4d444cab41c1051c47089b0aa4bc598fb38d1d19d51)))))))))))
(br 78
(br 174
(br 123
(br 192
(br 146
(k 8 27 0x3a46d94a2ac58a624ec5c8b13a436c8d0d121c45da90a64d416c7b13b58cbb04da8a6a85c85b1aa3a89d9322f63f8918b59892c6684b294a123514b91b64fc8294d26a28a1643aab22be29e2da767986d8a28688fe528891323545ed3b14255d7108f1e66783144d8ce3a4558991314ec3d8d526a12826223c679769d89b26e534a313120e2ac598d30ee264518bf16214c4396119e4f82e4f3316284b889b2c23547190b1664d448cb119e998518d514226c3d9a923e13641d6329a4dc999351634c44f97131c2e4ad0998c72f61b6ab8a6946514810872842eccf0cf2347485097226a2925c96229e29474ae226a29291a621321324ec4f9372c4408a51e629c3d8a59373a4294d50cf1aa5089db0a8583d9312c227cd315f26229e9a8d327628c5ca8604f93217e798cf1762b4811462e4b8a326b8ab8b10872ec568e72fe26d13)
(k 9 31 0x9d89da2653ca69892f657c239472021662fc4c8bb2e652c49899a266249d9ae175314b92b211e262a18bb2ce56c9b8991aa61541051a62319490a531256499a8a26226e9a88f27e564a29492d6624b08ba9892925651f48c2269a8b190147c871a628a2828d9362f619c699011c6524ac91f28a534af98910e4cc898991aa8b88d94e6297e2ec398a323e2eab693318e9889b1a635c4c94d10e44cc288da8a51cc49592be354a49d228a2265d4d715a34c288e92c2284a68d117226ca4a0e051abe8d9672b653ca28d114e3a48392311e5248b93f3844dc9194928251c4f95f27e2fa8b9332b24ecc49612ae534678991aa21c6ba161411331e6709712c644d7514128653c648c522e2ec679132e254d3128e4fc9b83091327e33c5d8a726e47ca78d317e14a988c94d41e65f4438a08a312463aea38aa49710b9594d709f0258a5124f3292404a38d30a531c538bb0a53148f034a6a31c4cc5319e3244d4bf13547c229371761c253867a92345071131c2c28798ab126166678d111e21c1d4529722fcb1852a8e47c3852311353c4d53f141524990d719e262998ab2be41c80887226264709492b42ac51d1b1ae27c598bb0d71a221c5c8a52ca26c5d9e61324789aa824c46495951447c53d3562413235cbf1461946286113644c438e118e5c4294932665ac0c54dce122e24c4389b0622fd5928e2b45d86ba3e324c29d28c8b08798d318a524992661e6109711465648f9891452c41249b94f384a68a122e35505))
(br 60
(k 8 35 0x5d88f1061625f9071d29286526c998a728e24c899010be1a47688507f17e17c538b334c4f8991131a227c730d12b45856d13136c1cccf0988ad26c8093d23251c6789f13263821c748ed2ec899aa0db26c809313141da899594d46484da0a2162ec9190526a9d8a287983898a0452fca30c51ec718388fe18a598309a621531312464464990bf2c436d3307f35403f10a388452ec24959322204999071aa264c70f314e464b18d320e31c4f8d51329a947192414a50050696a48c8a70e22943550523e0e2294588cf1aa44ca991f29a51c648933a26f49e858a0ab889eb221aa50852b2a29a8084792310b2fc4985f27e17e8f91913e33c495134c44656d35c36c29ca79e64fc29cd722646c51859a5e21c498cf28e14e4f88d8ea414514b89312942cc979a61a64d498962162688d51272461a28c9170d146c4c4cf13d41445c9194f4bc9a89f2ece1)
(br 48
(br 99
(k 7 16 0x5f1a2354898e126a20a494d70bb1aea096111f4c43248f9d20bb414988e122e42c9289b4bc22e828d51d24d54705f1668082ed1920e3a4295311aa36c3a5251421765385da0247c5991e14a2e442c5c9ae1ae828c91d234435d312025f841ce10bb464928b9192414cf)
(k 9 31 0x1c6458810b251cb0941514739012f62c44185d9331aa25c4c4a536c2ecd10b93244fd1301f98a20a5d9ae12e8f8a28a298a5982c54520a3848c8d52266785586a8d72ec419131da3248097e1761661d25d8c50ae39c718679b6338b108b2fc19cab13b1ac35c8f97f0d666c388571ec2ac1f19b17e418598e1404264588cf1ce38c598bf14a3b48f0a544c44c47a8eab852835ce129c20cb91c623c404709660a52fc538e71c64b8cf17c344478629b635c36c052324044585f17e4d86b8cf14e11b23c799071aa3a46892523e26c3197619e324b121c1365d86497228a1ec6490e27a3991b13124a748464bb10e2e5570e21164c8a28d735411e4387726e41c354e313639c6d8d713233ce106b932262494f31253a49a962226132708872ac33c38cb90e12ac4d88f4cc6d10b1562ec9d9471da24c808a71c639c598929b62326889d92544c648b88a13542ac928049aa8b8404b08129a879a0a11e41cb993748c4f4a392322e2cc64a5e17e17e528870d535c2fce70e14bc11e5d91f36c508414db1ce264748bf13520ca70d751c3846b8b915b48ca391334c18d010871a21a25f8a70c64d83ccbf11e35c6d9352c44045f95612f53c478bf2cc49c8f8d717264af628a35c708b125e1b69899e1ae1325c90b1c24c4748c928e4046a892a2e11e41d23059a2e9786b86b9e653d1f12528e35d1355c33c4bcb114e2ac808e31362cd3316cbf13250c9389b2be2cc508c51353840850b0f63b417e6b99e0a52e4db0b908b2fc8d97f47c3152f10e11e418a70c638c738ab0cf2c44bc6787191ea38529aa0db4c449cb322638c5f9491aa6886a8d71a2808a08809053841aaa0ada26c46cb91622942953113146436ca71ce0815048299e1ae2945397e1ae48cb893529a44c9d85f17e5847493d1aa33d250a53b4bb0a51722845394916b26a6b94d324a3))
(br 204
(br 24
(k 8 25 0xea2fc558698c5294688cf29a24a89850a6a51c57c5995a262809050c53843cd411922c44c41029894a404678cf8a9a62899470a56342949a9c21c282898a3e518408409c218a228530a31e66353113134492a3210a2944f93d2be33c449611422344c9051922c4b912f3423449b9711ce5ccaf8e12820bf2046896524a2e4b5a3251c588c920a404465350f3314749c218a408d719e354354bf06520c7685c93217e448748e226a509590f350441cd10d14042e5470b932426c708b914a5044c8ed24a1d2988d11243a4b149c34a928a133a41cb58d728251cac96d216384595191aa57c9a9051074bc648b148d4506d9c244c748809ce24c569591da2c42ccd10b138c514c912717d4646295f28e284708b120a324749721c21e6529561e635c5993635533)
(k 9 24 0x2e4d710b33c688ab1c62c46d8d519216633c6894211e08a0a4b92b20a6898389d22b24c4a70c55b45289a9da2026886895908e114148cf18a404234e91942e4990c5087214510510ea7094626a464b29312020e2508e10352c4648508721454508d0a24944d1331131ae5985114a504a38c91a40d736c7120242c408a51193848b8858be0d724c7088324a23cc5a9623247d4f0e121c5584c8a544c07229c6712f384808711024d8ed1131724c49290b344c705cb1a18a495311aa1ae8299510e5b4528c69c231a4f8415b15646354d0d74d4a384ca0204a50449cd12623a4508ac9c2172a39011310d14947995928251c808d521449498ae21aa82a8a26a144519621062e4388529e6116589470b12642cd7109940433cad0a31322e4528b12fc2645284c972a0818cbf354384528b916251cd11dacf84c8c52e21a47990110245c228ab0db1362aca716242c768d10cf2cc718d54cc2fc5c8ad1d26486a81da0e3a4a68ab22e3b42955913236c9890b25e4142b46d8a5494c71fcab14e51448d3d1721b6999430b9a628b8b113220e638b095a5344c4e910722e9783a5312b21625ca3e1230bf1a293b3a3a45d5311724f4a32ca079a4698af218a2fc5d8b92b222c768b11a245c5688ba623a51314f2ce4dcd898517e3a4638d52863248ba1619e45cb591313639ca39230f317628cab10e01233c43a8a1c2838bf0872e41c2538d72821d4678bf14545c438a098e4f8c90c75b450441cd117e45c748bb10751463871295191190813cc978d522e2c50508d26a3548989899107a464ac9023444d4d097d18a3a45c840b1a5e4e281120a2244c9890e2464a50b92b4344870ad1722896549449))
(br 36
(k 9 30 0x1172c5453222da1a252a821a4ca89d8a19e614a2f85888a14e172cd99233cbf8c70b92b45fc9d94d5243cc9b9ae27a14e639492864fca793519e26a6b94529ab1864852a46688458d7504684ed22604594ad08cf19248d174c413635d4128a8288c94729a4ec6b9053424d5890c595731a988c723238cbe90527a5149a87b22615722c8989b17614c6397d27a634539462244c48128e116a085890e2627698929a41c6aab208b9022246d9c5314d093d162624b187508b33ca385d9ae50424645a0a23233c2928c98a4c86b91931c4649b883a465385d9aa38a51cc49a22462468c9a12b422c354ad4d4e1059cd50d5505232fa314a294d1454d4c49791622469885f923162ac868a8e13f384db15918e8f86b91932489a022ea0e2ac8e930a1a2929951025b4468c52162824d86d8798d62ec8113e214318409a2324a18751da44c1d25f92345c3456d2321d23894a2b46786292315a2149287509f192ac84284218a33c712263b41da5f94a23e6d8188db26c26cd12e53102e5434c4a5852ada48c898ad2c257d3b0a19725048709894a9a8389490f6644439131d25e49a8ad21626c998991da344b68c92c41e62ec999722248b89926a204648a5414808628a72662e46893b1352769889fa461354653d1352bed094531220e3cd591231a29789893313546480a26354236638d55044dc2953111b48c6d8d542c12c359591028b82958d2b2504448c738a404e90b90cf4d48708b236828b13842627993518e2ec648db0bb4047491327613229d231452fc4cc1c4918ce858d50e1246828988e92fa534c491920a57c6a838972928928a50ea414b135db1)
(k 9 26 0x5f8b18989e62646b86ba0a2c29297226a898d51425ec3d88d8459e635c48d252cc1ccab06da6220c9b0ea26636d0107090a5681ec8d2324d43296227d251b624c7687b19e5941ec5696250455892a322640b5350b9384808588ea4146a898971202172468a7156628da29a2325685c90a46c319171ce3b4689413241ae2fd312364d46a94129431489881282404678919664d4558b105a354494bf0f3564b68328452942e4c91353b442c929770c547c8d8ab22648c9d8e71312fc679160d74c48085f1da29c9791926ca309f0f62648389d9311667989d94614a538799562763a824c9b404718799b60588a65f9ae20a494d50588b335ccf071166568988cf1c636c6b9050ea354978599a6344569c22466482cc69a4641c7094906a5fc6b892a263528c84794e22674862a3e3b4414991192b4649722d8408408899ae5f85998a5b4ac86b93e08529c228ed294418409121d44c4590895c43cc510e94042945693218a5085296209a2945ac5332436c494a534420c258d714a35456875166166698d13844949186d90a46c479070e23b4978990e73a4b91fc5943a925101354385050e11365389890a1251b49883893e28c5689320a3244297222e57cbb96d32a4bc35cc529a1d450d3b216414314829c21c28989e9aa172518d110aab85c8459c22046b8d51922f864a821727686a8d724a9a851845294bb))))))
(br 105
(br 135
(k 8 30 0x54453a0e4dc44c6312602a808808d52fc4058908753c132a3a8624e799052b22029185f9629a83ed2f64c3888f23c6792328651c6388726e4bc3cca7053aa24c8d71512e452822d27564544b116125e2869a89a26ac48bcaca3442c2799429e87d8991864dc838b3534132159405274f4e912f5c420a3556145c58483a921862943a51713d44c18a79a4611eac8b1071674bc897a9a33cad90105f98618e748c559429d354c42ca989450e920c6299b16627c678872be5246d8ed15126421d230c6534618d513144c45cfb26e18a809072145941229a9012e254458880a6e4c8665355844d5b10e142c1c5310c353429c3849921624ce909a94d264618d164c2e429d071072ec4c4a52a22cc850f318a14a4ca2e52420c79870a0e22e6790b126c2a3214a5f4a98939aa1329a863ac626a9d89d9f627a4c4d1142122598619361365885893517649c489472e449ca694927a30c9a8c727e584598b946511)
(br 99
(k 9 24 0x17ce113e09f3a4859ae14a8891b07b41c67852a5e202508809131ae1846891b21c35c1ad0130c099494d70db41c21ccf2364bcb90a29321f68287914a27c6294d1d24046b8c31aaa3830c4643db028087527a1844048719e294979560be33c8b9312464dc464e929e0f64f86a8a6166478a186da6eb88858b314e27c6a8ab4bc41c749ae10758c6a8bf13e2e2478ed1634dc414929d227a6b8748d5404222978830ee4dcb88cf1ae4cb6213d4bc838bf1aa27c7690b2622327489d91e17e9b8859ae1315150164c2e488a8e24a1b65385ca6a172828b30d62845285f0b357c1c4ab14735c8085593e0aa6a89b85293241c6b9011d2354bf06514a1d46a8f209911264689652325347d91b22e41c264cf1353b44bce92b642c264d70e11ae2954711127c4d5011aa08f4dc888d51ae618fe1b411e829110d644c6d89310e1b65c85f17e4c43b4e908f27c9a84948f35c23c678f60ea808d50db136558478d71724bcb28cf1c63550710c91)
(br 162
(k 9 28 0x58a4a1889ea325dcbc898aca232ad885ace38c56d132be062838ed0314048288ca6a22e6789ba762ec4654705720e9785f90703c9d24946d11a21c6791326a3b435c384790d2194808592642c479a9a2262659912f14225e838b321427a1292f20e46482850a4a04d1710111b384d503cd174c42fd05042a6267898b3251c838d7147464409251c420c5d8c51a22ac4d8b91ae3d8838d71322e45f91e4b81265f96b0c4828b125e2ed231671373a42649713746ca395f0b145c828cf0f34ec46cd510748c4c54d0588a12464c4898791d23559f1b6928076044881328da6a4f48593727640446d31107464464989d226e2fc979e622e6b8af9731b633c30d192d622ebe93729a928a79651da42c9793748d3f074a8e35c8c848a3618a83885a4a0afb368d88c91e2fc9182ab1a51c534e90e14145cd610cf66438d0714d5049a83c9aa5d8d08e12c21ae8585899e504688c320e51cf30bf0bf3548b91b10e2c45653d28627a7485fa6218aa391911e80a4e20e58a9e859634947d9430b2534598c50b0a4aad9132ca38c38c9f1da18aa39411811c22c4a183d4d42fcd50bf16680891a0a0c535c494bf1b644d3108c9ae2b2929d229659c828ab166384898b91c63b48b94746c24641c358e12ce50ca52823ec8d8592262cc5c9351da414719474bc1864f892972384cf0679323cc2fd350b935c8086513619e4787120a2845589f29a2cc27c929d224a838d52447f)
(br 72
(k 9 30 0xa38e926e5c44f8b1047ae25f90107b1666b8989e623617e929052221328b8db30c1fc45cbf13213d45c3d98633c4952f1c22864bc9b8db132898528f31b62654f20213d494a994126250d191b16144f497941414a389290510654caf8db4ec1e63f92f07f35d231b11b126e9294d0478fe979010bf4441fc9f07f33ca3baa0bf3cd3501c33c1ae9e8fe51c8d8e32022ec44ca51c22ac61a0e13716629c4f8d711b2a66190128e2ac35cb913541c7f70c50c2fc3fa2e24a9b838ad60bc3a45f07f1ec2fc8f2760fe8986ba8e0fe9185fa2222e6788b85f8fe2266799f28e4452f07f38c4d44f47f1ae384809471c62ac6185f94a2eccfa0ebd81872fc7093528e1dc9b9011362ac6192373cd880e284d50989252fcca892a0a51c808e31133547d8ed1a21ae4f8798d728e3b44f9860e92ec3f1423623544790533c11e265b113e9788c891a4a5386a86897629d1b1251ae48c9786b94e2984f4c325e8384d9561d246492911262294b10b924a132918919aa1e68d92f2629aa7e479791075649b8e31f64c45086b2ce36c33d5f29e44c29d2f0572944d87722e5fc30c6793e3a456c678e314e27cbf0d52ac2fcb11661e641c9b9ae1d21aa5f91140445c6d8872f2414b285da7a1ac858650e22646b93710129c29cab1a22944dcb310b5f4768839c614ea385f96225e51c7197217e23ca38a716638ccf03435433c8f1d22c4618d11da3ec3a4a726e2229883894a11ea6857d0b26e2ac4dc9f5fc2944f96b2644f48ca8e1d229c3b49f23251c67a2e0bb4648292514a8d87689f18615c3b8a50cf2cc7b06d22e808494a73cc17e6a9112ca2950713d172494d763527)
(k 9 29 0x13720e1729887b25e13d4944950b1da404ca9650e251c9b8c51d21541ed0525c41c5fa6a1071323a4a388f1da4449714c25c5f9aa1e62224b99e22e1ec799070d74d4bb953276444978b899e26ea381e4bf22e4c42b8f305e1ec53c9b91e27c4c4cf13551c44c41ca54bd871195445b0a790722e4b87b11719e30ea79472764dcd88b61765447994726e314859254bc45c929aa13e35c888a704ca4a05e3d85519e3a4828c51aa17c9885d8b908e2647125c2fc838a71ae2d8070c44284a17e27a838b325e9183553722e4bca38a399e45cb912525c9e9012da5644bce107b4c4246928aa24a1a867a223024950709ea4a74891b6a20aca8c08a61c412ec09aa1aaa889286932a4146aa4e105384184b92da4c4809590aa2a26a89f062c383d86797244cce8ab1861c46a98a111494b28988e22646ab623686b94a6658d27e0a13cc6a9112364bc2fd310528f6598768d51e62646d87927ca884c8bf29c35d4710e3843845999e14a33cab0bf41c6884459f1b149445c6ba6246c979722624f46791b15f22e2c445cd719e799472221ae3550130c18a2fc45d254c44053728e1e69184fa221ae9a8709aa14e478a399e17e27d2f1471ae385075ec7f)))))
(br 99
(br 72
(br 141
(k 7 21 0x14321647d350d69a8bca4a4148b91f29ab289ba9228a3ec5988f17e4149da82322508d112514a224b6ae222e22e85a624bc2fc8393710733caf8e311e4bc3248c91347c262a29da2389b885a8a51c7693b48c4d49da222324dc45d3120a4454f01ecdb22645c4c8e911951c9789295a35444897a6a415ab08e25e918a349c4647493538412c8889326248d01)
(br 177
(br 51
(k 7 20 0x106988d64ec6b0f64ec8721635c7089b06b1c25983598616615a9a8889aa24cac89f1e422e9291f0d6a48355255142aca512541c20c858e31665644d8ab29c2ac26cd520e29c7197e1c64c4db0651aa48c83a0223e4646aa0a11f494889312023b4e9)
(k 9 23 0x176344318611322acd52624641e511099294898164bb17e838928d61aa51456d253a43b41fc991c44d426cd520a29cdb05f851354898db132134098690d64c49a8712b418c4988890e1ec0a86b1b624a7493d262464389051b42643b8710c312c3c81524a294468510991843685319417e5688886335445ce904744c4d4db0e20fe828a505920a1ec9905317c1fc7086b0c626c1ac6d9561b45f86a91a025494510fc4945fa0e13217c24c710fe1ac298ca2187486195a29450cd51114bcd09411594d41e49909944c26c3b8e941c48c9787723e498889352322b4708d620e20e9290625e1dc524931c620c8709a9aa26a88923404594748d50614bcdb04095a49436c7114a20d310e9191264a08c31f6828605352ca414414e91861f6889070d71b6414619aa15625e5994a1114f4978db20a3a4bb0e92224f8f6e7856861a222fc3892f1b6404ca8ed28a15a9a88894a1862ac4d4a793b22e5d88f90e36c9784d97e6a8a706d8ee14a3588714e11c7094d18429c9e9d218621c678db2460541a88d20e5144989f25e1da388a50ea3286aa0a2321c29a9051aa2948584194e2ac0fd1310726a464a197e0a26d932d883b838a0e156568d510e126298569c62cc354239361321663c8568d626c2a8d50ab21c2cc4d8a61261ac318cf1841310f23e418098c312626c828ab0d62cc528771b63a44f8f60db44c1ad1724614c4f8769d220c50d072020e2988358e91f68f833c8713e3d8358ab0f68c8861f60bf354748c219e689171863b42b48712513e35c828e91ec36ca72ec2b42b47917e53c2651313d35c44cdb1c21072b4a2a021aa8284c8fb14e36c769d225e2b5311fd93))
(br 195
(k 7 24 0x8c9b6838990a0a6a568d13425c4bb8e11194dc89887ad65249893b0879aa91851d1321e978b2b2a09f4d4b289aa9e5244c5191aa23242d2316536d11050ca32969a9171aa4ec6d92f5341c5850d5282624a6a0a12f414e90d71560a52ed3b11e29c3197f1ce33c5691919227c4f4b90d7594172a19c627a4d89da1623e0da85a620cf13e98ab61ce11a8f9d2928838839ae3849e89b17e44c385191775343858529245c9889aa223a501)
(br 213
(k 9 25 0x50d6514a4f42ed352ce4dd9b19b14a8c864a0a0e7464af93729e4145092f12f2254708ca6a4cc829ae1814d51f2164d49e94b10639c4c9070fecd88f25e4dc9988b9ae56c8f94f494464464c928e47cd1083b3627ca08cf0e951c2acd525e70849ce915a988ab44c5595a358fb1ce4dc53d4b0993a43a4c911336c4c49297e33220ec89311a29784494614e344619372be3b4a5ab20ed4c4ac92f19228d0b13716542c8b9ae232445470e726624c558bf21624e4cd17117514156b2a624d46d8a79254bc5186199ed388890714630c5593110729c3ecd517e1aaa48e930a262a293e26a3228ca0a0e94646d8e319e5649788f30a624a490b22e5144bd0538423c494144d52325b4a49124c482a3ebf89e8bf25e42c769472be9188888b94f44cbb8538c3564565051435144f892a9a51ca088f9112b69189295f4bc4ec9ea162e652c4d8db1062ca8c91f12553d3111f5b4464a29233857113e47c53a6a3b4d395922e14e6190b0ad2242cd43111694ca9230a18db44c0347da4e42c919aa1661ac7514f1b64d8559c222248cbf0d51f629cd70d52265186a9d22469884f4d529a44cac8db2fe624749331da4648f86561501)
(br 204
(br 51
(k 7 17 0x2b29a90109aa22988c329a354534d71352628f88fa264144c4e910b23e9285051f22e29c9887da9e26268a861a24d44f5231d247c538839864c485a3226a354e115924a22e9890723e4bca7838a8a1466a8e11431c27488f91136c4bc70a0a1712ac30d350db2e4a18b315a53c4d4fb44d3305e46133a64535172202329170a226a928e927a624b88afa2241499)
(br 81
(k 7 30 0x9388d48c23c630ae10f1ac748d706c3882e46311a4f818c3284a26c3885722407e618888a6414938619ce3b4688aa1ae1768992624a5fc569431d2534808db1064d531107112444389312844cc769a127a1f84a57c2986b2320d44c90720a1945589311e20c3b81514204c4083b86513620c408ab064a08328e21aa144408aa238979252864645086bb0234444d7121626ab6891a2224a988c220e2869392f0aa284688a731242c7489aa46464e1)
(br 201
(k 8 24 0x53c510b315689888936234858e1135404494d70754c415a1288f1ac898db2463b45f8150960ea358690f4478791a215c710a1a4a284809410ee23c9e8e905f9aa389651024c434a8a063145190a141417e748ad20e1c43483491e268478ad1d23541fc6a8ea13e3886a17e0f41c44d0f21ac5382591e5282642506915a2643d07112c1c43509911c2b50b1ae14e0951902a1325283c936234288ca0e92e444913087344409310fb27c39cb30d54141c5231072ac768a50e93845f9170839aa2269292320a444c31542668992314f45caf83590517e514748d746451d1f14542c1c488ada16b44c4da5e20a7089e8839322b43a96b2223a50114305344456a62218284d51d211e9293114f4444946aa461724d4469323841d28ca0a27a464a08e141c0a65f96633c61)
(k 9 28 0x2b224a89856a3236c478a7a2226a9789297238420d310611424bc3c83da22384c88929a2186569311da24a4c488ab222253b3e0a626a48c41d252226194314e4bc768d10ad4c42b430cd50ca15a3895f10c2520a28a494989d222e4dc6791f25e5fc35d2511741c494e31da222648879a21563b4e91195c54b1052644d49291129a2fe98898a9e35c2995f25e2626d89895a26442cd51431074d4298fb13226d1306524a7488c9134144d48c9c2998ce90728a4442693140459a222343b8d10e236c768a700a04c898bf1020f4444a50d20bf4d4218512640d4538a117e2241507929e5683491e1c21131a579282404508d13545044d5252222643894d262308809d20c60d22024c9190ae1e81504f97e1a8870d61350f4ad08f494468218a20d22642888910e128530f23287491908f4946aa0a0685512f20e42ccd9170fb4946497112535ca286a889a6a1ed011c2132828688c30e24148592346420c27d0120a3b46d91123c4d4568e924a988a3889afe1ac648a1a0224a3c8af9d22fe7088f9ae222b880ccbb13756c858e12ee3a51903d9d24bca088f1aa82892a629986d86d986414748bf22e336538128f23846a9a1135284c4874947564322618a71d22f2568fb5fc29d1111f3b450499056a6a3545fd111323a43a5051112b29289291168447cfb11f3b44317f3442fe8b9434c41d28899b119384a08cf1b647c5f93d35234449531184354688e93241344c5111d250d0149c13553c7d9672b623ca3a4e45cb59431335344cc93a320bb14d41d352021d51f11126a91883a6e20e344a693714e978709325c42ec2ba626142b68c8d5514232038d53a43550543dcf))))
(k 8 24 0xcd9131c659ca08b38b8a268c90b1ae1aa70889a2e9a93d3125e4b696732a6148589e94f48c8ca020994646529206b4cc4653551442c28c388db1f6325074dc2264c85ca2226a6a88713353d431234ec4d44d5134bc2e297a0a09aa826b9790d5564c29952ca2d68992f2e252482a3e17f21e88a6213b4149791328a0ca98901222748838d5186568cd86493d564678e315a62c59d1319b514a7861913286292998a51ae5dca290b5fc50c4bd0b4c44646494315a35c9193b5e42b29a9131d235c4389929e2b4918c947d25))))))
(br 60
(k 9 30 0x495112ec9292f2320851113d2329191f20a6043f9350bb5141c4c50ea10a28c43cb318a58d310850f63549f0a751c4494a2224185d8a2176514d10d1262648444692b4494829350322b4888829f628d6116d2842b4348bb28a808a48b0a4a5c450842c3f95a2ec5f93d11e11a7686da1e26652a6207b4948728e045325010a5314444838e924c494b30888fb49ca193723645c97868a4a36cb894d1266a8a28a2a4a738515614142b452901065444b680da62262748b344c14a899312022b51926c26a444d50ad6044d48913e5948c834834a0e3291b1190d435435507524444444ac8d24284d46a91f13e808ea26a5644d5112ca2254d1352c22029e8712e22cd450bb16146d051450fb57c3a89f23e928b889f166166164812941fc5681b2ae4d41fc6712527c4d50127624c6792311b45c9e889a22464222b2a1e9898610a01917643c5fac21c452957286a2840961464518ad16141ca68ab945232168929421aaca8828d203a4650113d14ab681d4812762145291713e24a6188f14222e918528e24053135c1133a53322e48c27a53a5e46c6889a98626626474a0a26250cac92f18640444899214264a506da022c287a0e14614e748a5053a62d48d10352645994d26a48c8084ca3616661a3227a2849a94320241c688a5354e1)
(br 192
(k 9 26 0x13309f3846ba664444c8a290722267d4111148c4dc74a3633c4387497e2b28fa3228a80989276584568751115343154907519e5d446d1f2464448b8629d21d2a28a54c44ecd50a793714a29d471174ec33cc91ae11b4dd2323e82860d192764447188c99e564538db08995f28d330ad1ae2263eca32da29c9ba8e2025f8d51da42c1d42868990e07f0f6184678ab2ca42c59941354c3132314564a088e15a288a69421aa5281555941c5c93147c17e30d012c64ec708b926221d2320a14e57c2942b55f2647d8c31433b411d830e72fc4dd0b26228e58c98a3e48d1b4d45e444c5f9022843f8b299e2ae8595b0ac90641d630ca17e314e90a4ac644d1f0d72c63a5310d51442944d48588d29e888529123546b905089afe2eca31ce3a49f0a318644474ae209aaca5c91f2764cc858c305a3a4b89452641466b8e908126c2051311746444c988b330c262409131b6b094511e0bf204991725c5a908993b26e56c8591f1444d887099164408d72e22244d4a12b42ec9892313730c2eca313b44c5f8a534525)
(br 48
(k 9 30 0x2628d92f1ae1144398920e505195ace124e4c45d86b29a2c2618b09921325f83d8ce94647c871af6245090105541c6ba6a0b925e9a8e207b3148f08c87126243c2f88d10e26dad2e2344a688f2021122a9071ae3288c8995142da9a93118688829e88891a829a8d12e24c4a294a6142948f8a723252468a4a12321e2845c862ac69894b19221ca398528a464928d71b6404851311314446d9250a522649ca28b911e21c4649890a39cc49252c25c46897614a4c4bf8712e21766889b2ac4d45951130c41c295251866b8b09192e22c29288ca2253c979322c2445470d120e808628a522e524b88d110a23c5c4929892ae8c90122420e4c9c29e8314809b1724478b30a625ea797117e164ca8a11a2684c2852883a6a404caa7a222c48b893d514404a29950a348c6794f25e50561028b5aa68b8945494d508726a52c46c584a0a4e57ca32e20d54048b94d51c23d111195dc23d3b1352228982ac8713547d4f11f2222acdb11f0e123d310d70d714a6d8ab49451c438b30d230ccf0cf18620ea79922021466b93b29e172929311aa2028897e11f1929a9254bd750672822ecb087129e1464ccb295b29e5ac2ca1e624264d70a53ec654a110f5242ad4d0e11aab885299247c2eca096129e29c428592e21c51917b292284b288137a92a0a1363844cd192624dc8b85da5e226384ab11711e5391f119262404bf0db1c218a878988e124c508c92e445c828930e14c449d5f27621cd71191aa3143b54522449d11131494e9)
(br 36
(br 204
(k 8 26 0x1f640a220298227396b20a44cb28d114423972204528ea0ea6181d51126428698897a6a7082e4288929a23a8e114a43c62870a0a1c2468652324783283aa4a6b8bc9aa41c384e913123214a2142e42886b0ee3a8c34446b8d520e348929121a24d427ca7a223889786ba6a28e82855a0e3a49e8c31aa3440ea4f4b92628888886b902264448d149427a888619114d4c28e95b4112a093116617c3288f10f3446a8c52943d021d3550c838850811da45c42a622244c8e91a26146a840a4a56893888a82534748811ae414ac992282141354e127a444648e92324c501)
(br 216
(k 8 23 0x205751654d53120a0e14d49897d464e29894c4ba8e90ea4f49188713226c85a222624d51b13134426e988b91914949a95a176a6830d1124a57c9e8d726e5848c92320a21d490d75044c4618e917535ca68a69c2344d69415dc57cb693513e2b4718ed2169d8408d12da48c8f9193426246a853d75444a69411ae23e749053243848d9192465e4a48ed1924443a488a9e22e9882146918a2464d4d51921d42c8711da2364c8d10e139d75404444324888989763857f2761768987113130c43941564878594871363849a85c887414598b59ae10e2e421d352b23a5130e91760f668a4a18a215310590b91364394a0c65390714327659c9b88b8fb57c978898a60a6708979a23b44dcc308ca62224c88d147c2148391120a878d624a4c4808439ae564bf0cf14e4bc5d9890cf0847188d26a132708c50a21c4808ed18643c46d0b36d63)
(k 9 24 0x4790e4f93d15f28d272961469b93b09f2be4dc3fa4626a6d8ba8ad53c26e439132b28b83a93533c5046b8d12fc5b44d5592924649e88114a3445ca3e43c44c57c7090b5049e8b90c31a251c5694f2264dd1911f5348b9112762fd870c91da2e49d995222748294a6a4e4f4709911b661c8fafe28e4d453ce31d22eabf90b27643cb69371c23148fa5e17248c288713125e4a693523228e9795941429427a30ebf923444445752fa1c49b8c515a56c8f9723a46b9914943b49e93517e4dc2954318a26a97862a4a192748bb10f344315010e910b4bce10a52fe6b8e34c44043853112f1924dc8cafe5e45d4b92761c2a396d11f2ce52c678c92fe36c9b92f2ee5e4a693b2266a985101314385050c92629a89894a6244c52546c2ec748e12b235c444bc91911b2e47087d9d226a9795907da22928889324387096629c1762045590e1c4a520e11127c4d4e113b32427cd728214e8b80d8e11144c4ed08520e3148d94a2d6494c31172028f8d6159404988b91ae5f84447b1d26448589b1aa2ac628ad1752b2988d7132224264e10e229e8089897e24a529b628246c979892f2324928a541563)))
(k 9 27 0x2e4464d70ee43c649012da2b4928408721131c48f0db20c2ac8714114a354750811ac4bc4bc8f29c23c9a9112342b420c4693223c4387f2023289f36c559311923846188897228442cb329a27a6a95b0711aa4d86a9f61aa1c84786549441d6d12529c4446b0b922224eca812a626143596d1aa29cad73c4942046313241c494808ae1a418d110508d22e44c96508e204ad0832224043a8ad07a53cb68e203887a4c8418a621c11cad11e404688ca06193e3882395a358528751025383b8d72621f62988f2324944383495a29c2b46b0bf1b6264689011411acb692529e2b471038972328fec98a689ba5e495050e119149482931202748408538b90522b452a4a464348438be28a4c93104a20e708349d234451498a020d2288749411c43447490519428435ce10ca20c808b90e23590a05702991315a2a8e11d48c84c533186494631da34428872234358290e207a21435c811a240464a8211115476ada1ae4048f9250a244c9903590a204a70713a42026884708a0a44c8ca518288358a7204558ad0a71d21b6708871262ac69040966a08b904988e48c558ad1c40e2a093129e48c928ea13621c3889a932418288813243a4438709a2325010289322ac4d4c30ea154ac84c94a0a4808452623281451312330c9884710a5c4348689922946b84c485384390b91112145988d0d22b4558c50a329c388928e13a40e4409062268386b2840ca26256a6a414539010c31c429ca510546430d0b0389723246b27c67))))))
(br 81
(br 147
(br 168
(k 9 28 0x1072b250c4294914329c29d1128e26430d191354f42649898a06330d0113533c4658514923e6a8618a71434f50515929a2b4c49612be4bc6a90127a6889a90127a7d823c61a3247c538bf29232a9e8b2a6233a9a89eb1226ab08ad1053543cc82a5e20a678b297344444c8c8648c3504888ed2924fb7a8f90b2465dcbe9132a65ac58967336564a092f14150cc48829d22c2a68b6a3219e29531135282a389a95b22659ca1947232614b692f262ce89a8c344459c6b8f3595990c331e07e8f8bf25e4d423cd529a10a8385fa2218636cc18ed29257c9795b20a46456d7f0bb66c7990b27c21c4f8e317e2f824519222594cf61c4149b89eba251cb0848d0b22646ca696513eca89ea765b43a4a68d728e709490c51233cd3113d2629788c8c541c3551113d0e94c4a56346bc405070fb26e8f9232321d2af870a0a23e558b31c62be739111072229785d4ad1472446a8c91e635c9a99e9985f96b26e13554cb395b1f636d0729a2144c4e913b50c4d51113533a59ca69953124456514d1e650cad961384444988e91ce4f442919404384ac8a51663cca692f2ce56c6888f2863a4b69113544f5490cea32534b08d56144f46a94d4150f)
(br 204
(k 8 22 0x28241c47cd52ea23e504aca6a2b2af8e90db50c6354d19128250c6a85f1924d4aca0a2b24d4a725e1164649a99e3863153104c9611d226a6b86250c8c9312fc584354aca9a4147492f2862024593127c3a483867b863b4738d11313865394215b4d4a38d544470c8f95b1a2464b084d4894f45344f95b4c427d374943849a95927a2865cc9ea82b2870931147504444ed1474d4ac898a3e6142c2a09aa1c685827d4109f444598e920e50d010d5286465050c2959534a1a6e3225e44f90b2ce56c9b882a862952516726251d2315f17551cb39791053a48c8d11e64bc928c1aca4c462d9110550d3d67c634989051d2314928f314e2b24dc83aa626eaf898afe2829a84f8689e6809672b624a4bcaf95b4f459c30d1f12535c7189b14a444d51732fe59cad90726247c80a862fe465474cc354808a6ab22669e8b5abe59c53547135314ad8e922250c50d312322324c4a5119614384c89614150f)
(br 72
(k 7 19 0x92a925049d947141414c497914966ca4a9a4ec769430994f45951914d6544f50528e33a42c9e8ed192524569591654c54161c0e361c8c88dba2929a21050ea6558734e48c56591284282829c21ce2ca678c321e30ea389f1b63cd112021535e4ab856a8244461da1187494a695915b28e4dc56501266ce80bcbf266534cdb22236c48999015f53511323e50c2f8478531da5d85d9c636c748f30bf3244d8771f62844450f1a335cd5)
(br 60
(k 8 21 0x26a4c4b08e31c24644653d161135384525311535648991f1532947197f15951d7b0bf1ae2958b1591862944d4e12a6262b08e94cc2029e8b0a6a2b288925262ab86795914a43816867a7a6a89a89a986222a4816aca3a43288511f25e43d3115f10e262799134944c4c520a1311ce4da3226e4eca393d35c494a50850c34c44f4d51323a4589c2de85a17c6b96d27640470876b0a31482889a6a2625288c87b2643a4db1352627d89e8f320e4bc6a88fa6a2ca8888894a2fc385132620e1464989aecf85293149433c16d1909927c9a97f1ce1e6438aca220be9789eabe47c35cac97e186565050e74942fc988c51c252af626a10e44559135384598c513d2946b9490c514a988aca0a878838d51e64bca68ed2be2169290514a4db0e1492a650cd394d4c423ce120e2951b)
(k 9 26 0x53452959162156a092526a1c6594528d544438d6d18b286524c49111c64649e8c5404202be818a7a5349d9490d551c5357f1196d57514d202246a4a6e16214a4d51120235c618c520a286be93d26ebc8314e113630c6b84f94a9889a855a6233c645952da31e808a1afe26aa384d4a399e7085f94a1ce79a360d533c66c479e644439d012fe38cb08738c32fc404fb11152438ca08cf2666487989b14a38498a5e17238c5391f19e53547070a324c49a9251921728f85c97e262ca898a223541ae6a8c50ea6156d16726e584af8d51ae91847d3d3cc50454cbf23e4650108090e17670861a8e19e6b91f05ca326485fa2633679891ad639c3cc344871c235488873a0214e408750cf2fc2f1431ae58aae11e26267847a5e19e798c91aa2c2ca91f20299835541295bd0d508fa0a4488c9c24bc5093513541ca496518d4948886a84797617d230cf3cc63c8f86b9aa809614142253525e47ca691910e3849189eb122024f4d08d12c22fd790e1674154a1123141464b90e15941d2baa92282528b0a4a4440f6a195329a524889234c59f11f0632fc4388f19e50c47d4729a2c26a833c1b44433ce719b3cc2ec2acbf23e8085d8ed28e3cd2f5ec26abc88094d292b09191c218a9891114a87b0e10e2ac23c689ce176538c90e941c6a86197e3cc18683a021e641ca546c61)))))
(br 135
(k 9 38 0x2622eea997327a3ecc5867a8629c59937312cc8f30e15645f9a10a74c4465611929a830d192144d450d313141429a9131c24c4b9135266ca88f9193a43843153122626c42a5e17e39ca38d748c4d46b9311c23a44294d40401a84895a8988d133285350ca34444d0123e48c30d6d14d1c4b88f305fa6a98b32754c48c4ab23a4428aa1614d45c93d2322644bc8c94d20e89898aee624b886653514eac85fa02214750e10715644292f2e24c4a515911f4f5850709131ae9a93714a5c4d50d51720b9664b28d526a52a222464d4595314ec2769889eb0aa484f4cca3e4bd0508c8c34cc1e661a6e13ea68b9107314b098513135c41d3d1c2216ca92320a4ec48d011aa4bc4bc8f8584315dc9b8a712f4c447d6b15926e79883aca26e4bcd52769a898a922324ed1154426e798c52d650c7d8e71b651c83861a0257c888d515348c9784985acc315a3cca197947c8c8679323b4a391325e18a538979f625e50d310c342c62d114d461497a920d547d051314ed87)
(br 171
(k 9 28 0xd72265c4808929354c4405670c319e9d8808989ae4686190744450c738cf2765b491935222588979c21c2858b697d2628c8898bb93b226524929ae17e7197d2c2226325371a21c235ca7074a324948f8b323c464e71254442fc73a5e42c6549899e3080aa5b51f4d473833ce14645694917749438ca0a762768890b0bfa4a8987491f15a4448ca62c08414838ed1e6ac8808c34ecb685f9191e65b51f0a55c45396111f4c451d2f2162267087093133c584929190cf384be97728e5b4d71055247911312528e44c56533464bb89aa462cec787099e232b68a1a764bc4686193511a8886b86a8d74d489a3e1434d48892f071235312164885fd312fc79898a325c4a18a9a0e4042e4e325e2342c5056c41a2249aa26a54d230d721c85824a220c941c8290b2469d84cc989231aa42db138456450d3325e3857d06ba4650c9a90b25eb084f4a0852a4a56498b624bd1317d51c2c28c94127a2668993b0a11a292838d1f4c441d112164bc5dc898e151c611792862968f94d2ee3eca3923133504b395b2c2232a48b8a4a44430d0b2761ae51ca691f44c44c5c92328698b0224623e22699a324946b879a7a2b2a4870ac225e988f2ba86454113526e8c8bf22626e9e91124a14a988d3a5e18a5b4d397f202384679c625e18a929134ec47ca18e927a44c44d251414ec8885c91331e5fc6794d222988739134bc4d44dcafa323cce118417c4951315f48c30c71a6251c4f52f11933c30c6b9011aa8f8f226e1ae5fd35312232a18a19ce33c8288d22611a9d846535246b688f93719e50c9d95329a38d3112320e88891937385811430c347c929192262ee4949192f276a984dd191c27186a9115b450c889192929885353526e494bb83b8bf4c4494e71c24458b24485b0e2863ec8989a9ce48c92843a6e4bca484dcbf4c44c50114e42c33ca68c31125e4b894120a6248c9771312e4af90b28651c4390747d1b)
(br 51
(k 9 26 0x14310744c44d1f2ee26a6b889a221134dc71a7642c2469791f5b4245010cf1a27082fd3723e56c85a3226a4dc35d1f11f4bc858e11232be47d1952c2fcbf8cf1254eca590b22244cc30f323e35c675992266a4be85f9c633c889014c4494bf90b135584b8919292504325050c94bc44d1114e3cc4dc718cf4c480889a3e8d93d41c5653728638c56873a2633c55883afa26ab0847c5d8c31f666cb39ae44cd513d3a45654d13d26ea48b28e723e26ebb8cda469290b1252b2888798871f642c67a5e19b202838c320a2946a95f0e32469b90b22639ca3a761ce1329a96544ccf1e6113544bf1f6404a496714e44438d2513619ebb9a725e47c91a360a1a6a41c9e99e23cb384fa6e4bc828919ae1ce41d011f63445390b38447c5388f88f87e4bc7197e3844bccf4c5c312f594b0949494a682955147c4d887172262ac89ba266244955f1ae1ae47d23087236a0867a222ca8394712539c4c44c52f282b68679c218a47d0113715f44c989111c251c838cf27a494b6a32c68ac92520a42c918719c21c625e9da6e1c689844d3533c44d1f0f30db276bb85852541cd712f0d547c931251c62be8c8d711951c919ce14e4bc67a62bd8b38b92be5fc35d1f28e2b2919611c62be9d99513b4bca18319361ae5fcc790525e3a4a693d1aa4ece12160b133c44471a8e4143f87732e1cc4ec619ce3a45985998a2944d8739723ec9b81fce735c59cd50d747d131231194dcbf97d2c24ec6189b1c242ca19114c533)
(br 63
(k 8 25 0x11f09297230c808931ce6b88f1f623e538e30b350c24a4d4768e3126bb94b2865fa3e29ca589b29256c558fb1c6584749772ce39c9bada14a23e29cc32da2cc5c8fb28e918b68e314e2b47993d202314494bf41c4d4688c329a63c6a8e9166414e114333c1aa9ba1619e8d8799254bc29a5687da862cc5f86a99e172838e90cf28e8d86a8e917eac8619da28e978aca4a1f641c6a8e325e2ac688b317e52a2619e30c5f9011923cd110d70c30711d4628ab11a24c528529ae3b4bf1724bca18c1ace2cc29ce30d727c708fb1b633d31)
(br 195
(k 9 23 0x19e4c9ae27c8393b1ce534a486325e1132951114e26c35c738bf13e33c438a713638d25125092534c696131447d0121623e41479911226314859861864d45fc8fa6e28e898afa468c8a1867a0e1168990b38451c8f9370aca6a385990d74f4355132ea584664e91011594646da860d16644ca5e332858ac8acb32a688c8e1524664ac9492c29288994319e1cc4396d2ee234858a7032888859234ec5645652524633c8f8d711f2224946b899534565491e5352a61c2a094d19e3ecb39431c658447cd51413a4739492164449289a9251568989ba76c0b3e2862be91870ab230c858a6a6e4bc9285c5254ec56497a2213533c618d723e4dc4190144d7b13723e444b38e3226384a18fb11f35c67a622822369888386313e9d898a162169786ba0a125286838bf19e4144389b5641ae9a91f26e18ab28870c689848c79a0e8884ec8d24624a4d9ce25e39ce118d04747cb393d09f42c8d9111ce8085dd1f25e48cac90b15944446d3b26ea38a184d54720e5ad130f32d633c859431c68f89aaee19e27ce124626e98a3225e47c44d471ce226929771251ce9d8770cf21c4bc8f94e25e47d2316518b47c4794904748c44d3d26e1726289b35c5048091925e42c768c327c19e9a889937464e10bf2964eca19112ce5949792313e98b3e20e35c9d96710e2764bce72be51c6a8e323e2b248c89b1642c48ca1936276564c3097a6a44ce116d25e51d371411c654c9b96125e25e7093b21633c88aee26e35d315ec07)
(k 8 23 0x4643b88c8be2326b93d11923c4386a9434942be8caee0e34ec67a221c241c790d727691833d195b430c97ab229c8589b9592265f84d4d718a4644794321656435ca720e8f835c9f26e35d1f2fc2f89aa461ae4388f0d5162344a511a2324d87da8642c35d5f123444564a70bf05744c44d5f39c35ca39592166785293711148c6899530ab68898cf4bc30c498d110111e59c9ba323a44c8a7246564859c2cc8405332b223ea68bf27a42cb692f0d720229d5310750c9d86bae2332af88285ca262468f8c521629d475d447c5c8bf1c633d31)))))))
(br 135
(br 168
(k 7 24 0x12f10741c979265cc36cf30d61865891f0ad1e65f879b1633a41d594d43154310a23c14e529d2226a9874a322fe262a19072ce535651354040f235d350b35b4a386194a23e438fb28659c7092f1d26a89394323253c30cb91275949a8fb4444c5491272b24f4a78ad276354708db246c284f52726629d05)
(br 195
(k 7 23 0x1271b62fc898d719e6546288511e56449c4395948c29ce12e21194d54d0d54ec445171353cc2f676888a4e4ec8b8d12e25652f1013a46446aa3e2fa2148987494a2fcb088f18a4bd3116518aa486a92f27644ca48e11e653505)
(k 9 28 0x9896126a266a294731272430c29545246584711f645c9391f0e154c828488a520a97848a2228e2629e8912b21c4618fb2265248393b2020a73cd3522226a3a8a514311149d5323e0ed4d44d5111a29785c4e94147910526a262888851da614529452e42623a5652b41f6938d70d72023a4ab88b1a259d132e21c282880b1245c4051f2225e4d520e839422cc6b94323e4653511e344589711c20f22c461a622621e69e98a162c28a2a022c23a841d195944d4808fb2628885384fa223cc7088f1369788b85fa22528998ad90b4c4ac98520247cb28e71da4bc888fb3a42fc2fcb38e92c28c8979072668991709147c689010b944498850d35654c295a2b20e1186488ed2ee5649387919268480870ac2186188a54d447d65312344889711d2514d513d1a128a9392f1c25dc4cd1326a29d051310c34444c5351c21b6b089aa9a2622629e98a6146889885f9e63b4c49591924d4449231f63445853d5140c29a91141c36c748b12b24bc8893d2ca1943a91e10e30ca2a022b2444d5050ce12029a8b932a4c4c28d52b4584898b1414496644eca791317d17d124295112c2514b392f14e35d310bf27a83856a4615a8f850d3522647d531454042c25e5352226a8979115244bca195913642cb293b2ae59ca79491d24048b91f53439c6194d1d25645291128a345190491d23850508ba6244c888a2a3248c828898888b12c238a6a1c24c52f18447c618d722641c918a2a5e28a8c9010e12229a8b28b2986568b88c32226a87096126a828f22260aa8f93b24645c4690b1a25c426a56a624043554511f3cc4c48f2922e647cb889f2ca45c4796729250d4d1313a45149b08bae28289792338439c6194d20e515192453f)))
(br 72
(br 147
(k 9 27 0x19f2628595b23e9284957d2b42fd11056a4a2a892a5e4f4222929560395942888d25e414b90ad38c11e928ad2223b4718551ec4945f94146c31a9291111b14c719231c23a83a8e71991865686193e14e298569ae998478ed1f64f461892b3650c345330a635c33cbf0f236d0712555c8082b283a4a33c5697d24619e829171492fc27a8290729a5ac4d8ad33a2fd4110528e6b83c88717ea88829c22828d9570e34442b4db35440488879a4a39c8d9310ca3ec769d225e354988b314e27c5f91129423c8f89f12533c5585597e2463b4b91c617e33d1b074a2215c238d727a644d5047a7a8085faae3888392533a624bf9111ce27c15a5c8a72fc62d0119b14c2b54d17d1ec7985f889a3e6a85c91f5644bc5f9131591ec79aa655c8da6a09f23e0f66b89b08f21c918fb1010874d48c92541c528439560652b4a70d72a24bc8f9a12bea98749ce0c25f86a88f38c8d81a1253cc11e5fa36414a3892a5e20aa093d1053544950707532e495110bf2b44f501634abb8609aac65e4989331b65242fd0112546414c59a2213e3581a2c65247d9352321950700d08e384e904798b034b90aa0f6528239630ae23c6a8e216321c479c61d435479a0abd82fc9197b13e98907119744c489894d2c44c54927a4d4035590a550455ce120a404524a095735545)
(k 9 25 0x3ec839230b91c68f83f0f314c3452f08706c2fce71da30c2b49792329c2fc8f90725ebd85f8a71da6349f13124a26c8f73ce184bd170cf2b692847a3224a798d11255dc768c98a641c8088ca6a0cf2fc4050746c49426d1116b354a688712522e97870aee14c46489a6a1ae7485f9173cc4943251922e3a480a0e20238c7985f99e8db622b645c8ca8e1ae2b49a8a529c20c6d8f3246414858b908f30d1f1ae198ed28e3448f93115a1dc4448f90e262ac8839e613e5884488f41426c7094e10b21cdb08f48c45c4ecf320a48c718a709b10e27c8591e4c4bf1071ae748888a199e42c91a5ecf86a8cf28e22e198b106b0f22c4d70534146d86194e1ae74a6613b4946190139d3f04599e41c689531c639c9785324a3d86a89a9ae2865690529a23c9d89a9194943cce90f31ae9189f13527ea383547723426267947226888688d522614c4f8ed11e978898678e22b85f8fb0bf38c6187b45c1d29294e28256435cd51bd44c9d94524683847c6a97114a564a08a726a2ac9f8f36f49d9172224bc67a1623233ce109885f29e21c4699e25e7193b1aa24a6b8c30d744c7086ba4623235c748ab22623435cd547c47c678c342c4948f94e1724449d91324623492a0ec385f88c96d2469895f20a09c4d53b28e41c438d50bf2942351711929c238c322642c70a361454949a8db20223430d1120a3cc748bf39d57))
(br 153
(k 9 25 0x1654444d52520a3cc538e907e354838679ae2262348f14f36c4953b03898a29c7491f1ae528708d71aa23c5f0d714e23c839863cd1f1aa444ac89f28e39c4d52f11f41c678309112c45650b04090b215051131ae74847943113354839110d5294314f30d52b446b02105354748f33855710726c45c738589ae30c6d8618d6384384cf06d414af898a3e93841c7391f1ae53c1ad270d123c6d87099e3082508b8bb97230c89834a0e066a78359ae1ae8089b0db295b10c41c21293e19e45c568e713e0c4b102515a3cc7487125e17c479cf0b62a83e22651c6a92311345c938a71b639c798e320e4149e8af9d247c9794519c14aac85294e23c59cc30c34ec3ed5f09b4c457d130a547c45c4955f23e6b8829110e24d49899e2324148b9c21ae384444d53a479079972246838479ae16635ca510529c858679c24c430c6ba2e226226c092f1112c47984fa0e19e9e8e914e19e6d8678a71ce53c718f218636c8f0cf4c444c2f8db35c17ca78e720e1ac978a5184671050e920a338a718a62c8c9310a730c559531c68f8838d726c35c829251ce2cc4085f2024c44d898a2e18c45c8c9c227c41c9794a2266d8679314441e48f8af90227c828b11b66192e1c225e7490b18644c7186316657c8891715a25e6a86191e1866889794336c29d1f08f35c5644452526a3cc44d3120a15a7099e93b320cf26a47c839724048288389730c4bca714714f47cd72161ae918a791f5dc44c88a761724d874a621721728894d09641c3c99526220e2c4a50a53a4c285f0b91d26b8529132b2a383c9aa1868289ea0218b3cc6b936938748d713133c739c2a8828673a3242c8892f1a214c3891311f1b6414cf22e19e6a8528e341c45cf309ea0e0d6898db1263cc9195f2162c4679861431b66791f20e3a48591e40444c8b9192be42c918e320a4bc3593629a5043b8b126a41c4189b14f23c498fb20239c4652322e4c436ce935d3f)
(br 162
(k 9 24 0x17908f1aa3cc1a90720253c4f4bf282b08828e1282748b10b126a1546ba620613a51910b0f227c5f846a7a0c247883ab235471a4a142404709ce24a24e30c6b907276495611724d4cf0fb2be4ec918e12b25045f519113414808839194d5810b919e3545f8d71c436c5887b246504829190cf4c439c929d222e4945893e24a1a24d95f20a27e8b87094a2c4384e70e136c36d130e133c534809192624947998616624a5390527c3a4928b135c41c5dcf31ae2947497e3c84a11e2fca79070bf2322c5251074d453853a024c42328392334434429cc314c384e91da25e48cfb12508723c9e8f31d2414b9847a4639c3150715b50433c79a6a1128088bac625e21c9e84391e27a4b9630d63a4a090517c4948297e13541c48d250f34c5190e122e2b69293d0db41485861a32336918839ce11e5888597e20e464928532ca7489e9311d22e4708e72024d4298919621a85348ba9e5949788924638a7e308be9232b240441d351173546654d2824ec828e96045b0cea623a43a5612b25043cc74a3239c49d5f12728264857d2f41457c429ae1d283a464c45893b21644c928891273a441c4489f4bc6b8859190f348ce108ca4e73827ce91ce48d0514311957d4f6ac48cac92725e504388e127a6a8749131f63549e8b125ea38939074d42fa8b8bf2be3849d92319e4f483833923464a0905105354a38e726ab183cd352324f4b18a0a6236d012ae1ce33caf8e929e36c49d130e719e82889a764d444c67a5e1d2768464e7226a38688e941c5050146c5ccbe9653123cca690528e4eca095f2da40435483a6a17e8588394d1014d51912535c524505612024f45b4d51594d43a4b113d594978d10e14c44c5250e120e6b8839e62e6a7a4e232495234fc49)
(br 171
(k 9 24 0x13527653cc48550b94643556d1c245c888929072224ec798672942e470ab2172a187084f94a314b2a6228644482941202464a392f44c2b4838a7a3244c628a51aa5644d53b1195b470b021c28586b9070f23ec298a71a23664f90b30c93a6a494b8949058a4a24a919ae24e8889f98605e8f89aa9e0c22945890527a8c8552b213d185530c31ae988529072b253cb8905276718355351614949d91f2a64c4464e311ac08938cf27e47c6496d2fe30c45d4f13560449531202c589e9410d74c44451911741c7da2626235444d2f26a48ce10ac86949c7089aa321c4628a5125604b8843a2227a89880a762466b8a9a620d25f5491e5bd11912353cac95325e3844bd1322e30c9d84f52550c24a678d74c429d0b18b2e242c808839564651f0a717e21c478e138d871a50919720c222a4a2624f5651da42c31595061262619410b90c31a5350391d42c47490e2da6a8928c30ea1723a46a8c211a4385a1aa82892ab21540ad4d49192f18ad8887141354799c220a4d4838d120262441c35162464b89651312b44c52508f564718711aa24a0e26186944430c43905524791352b651c8095913f52474847d351ae98898aca0214d49da0a11aa08898471ae8c8919c212533c9191f42d811b45647088f2ce5249d9172321863c8b127a23e978bf1d244c2b4749614c44ec4d53122630c85a2228e4048b8d510128e9a8f32164eccd9a72c25f49786aa460a550c9a91920242d114fc342c38c51921a4bc8a79a1444b088711963461867a622326b92718d47c85a4a24a4fc4c51f22271436d7f2b642c8c89d9353cc42d171673ec444e707b10e4788c90b0f226a5899e14ab68938989b6618b0a0a282445470c340425e679310b145ce111f20253c7092f28e5351346c49)
(k 9 28 0x11318a26c124b91251d44945452f2623cc495650e21b65688ca224b84b92f3541b62a88717d7252309792e48c5696538449425d3125e1aa8894720a46491a3618a4bc23ec0a165b4ac8d51134444c5412a2282808989c21aaa38a0a0a4641a462a7a3388984b88d097314b921613d25cd711f30c1aa4b9c248d9f091a7a464b68b92924ec5853108f4447983aa0e2c2388ad141354151354988aa8084ec3097292a4e1610ce9796524a27a6a90b2b620a9d833a3225ea398b10505745c8594754c45d2316317254d1f07922e1aa5f8ab17254c2fa3c94e23c23cd707947c3ecc31071ae164688a71562e4738631b630c4448394a0a65f83d8f325e47c491bd384611191192b4888d520a67a4e67c232be8679352323c8355594942323c94a10e2b2be94729e5851104f8f261829ca193d1e4a48bf4c451ca19724ec5f54113514748d510a71ce53c6b85c9b633c8893b0d719e898b0ada294654d51861d220c3d88f14a438be8979aa708c20f32fc839560c21e47989b18a30c7d8799cea98929012624bca8a3ec383b4bf0a624e8387b14e26c21c8f1c27185f923584a496528245c8c883ab217e6b84188d4c427d110c23a4b91311ae47d9508d23c35c4f8d11c52fd1306d9723a4898931562fcc50c513b41cc30f320e20e618b110744c6b94108f1311e4ad22223e7485c8ed4bd270bf0c323c6b9aa26a494898c51421c46b89298640422630c8590e8886ba622f8544d517e314314e708f30c4f4d726c4c4354d738426aa09270873546189a9c25249d93d33c1843cc9b1c235c354c30f6828dabd93f))))))))))
(br 168
(br 105
(br 135
(k 9 26 0x61a8a93893256328bf11a0caca832a462cc49ca68d7246584599590f69a86b8c30b42e44f545314464951271273cd0503926a89830d2711e3143b87329e6a86a9352225289b8a72c2444478930e2354a696d2b226c29a5e26a2e4e10a706323c3d8cf1869889a89fa5e44c389431d223c23d312227d848d011774d44f52f1353cc25661a2214a48c3894d2e622c9aa0a1662c2538b92ce5fcb98fb2864dd4f12f1f650c478e926259d130e90e9264d7179262445196c420e6194f09b4f46b99514a2e4588a6a2220e564528d54d44446a90148c4049aa261e67086188c94e9884ca0a28a132b589b2da5348889aa7a978b29052d62947086129a444e906ba6a30c40861a624445c9f62485645792f4c45c93d12644c958db0e94642e4991aa1728389ea02262a68989f620a6784dd071f635c499492464c4c30a5444850f31474c43cd3d20268813293a6e3eca69791a2644b0923135404c288529e524a289da5e44ced)
(k 9 30 0x9116b6349f96141497a7a214629491c63ec4f5131aa50c4ed1b1055d4635652da24e4f49f8e925e314ca9812daa692b08287492221466cd76343ed2f28646d312021ae9a829d3d26a888579351ae29a618b94dc09548c95927286362828e313546cb2882a32488b08589d2988c69725f8122959232fa5b44bb6249c4444052326a4bc678854f4ba8a6aca314634b91654650713716d1315943a8d5634c297526a4045f9da09b935286979071d289967083a26594499850e23a4a19591aa54d632023ccbb8a715948c4bd3b12351c48ce1083a466b86790746444d0513520229c6b8f328e41d4f047a5e9888c8a79ae444618d529a33ca3a16bd8a18f311b1192fc959474c4b393b12b5042ce33d1b4141e6989ae25eaf8ac82fd19594a09131da36caf94d28e4bd3712b2368089fa0e0b146cbb94f20a226839010993ec859310cf1ec0f8b31ae9a84c8629e6384b88e329a50c6893d35e5f4808b315627c768a399e2564650713d26a50ca997d29c505050cf3542fca09054bc354a390b22614e97b362367d827d2f57c7f03cd192fc4d50727a3844d8e90994144654126220e458ab1662ec618d11da3552309b9e653c504bf2163362887b30a1d2bf874a86286b08d512320a9a8224bf404a683cd2b33c48c82a5e25e8987998d0a710a808fb1b638c9792b19e4f5070c32562fc414cf0e21763d9431aa2144d5070a73cc3b50146c29ca18d11da3eca091320e1e68c8a38fb21c264bf0f327c42ce11434f46b8768bf3a4294d50d74142ac5f8ed4043cc5f8ac9763547d90113e2466b9862485fd191ae50c478a71a23ec768b3a5e25e8993512f48c38c4892b41c2cc838a740423c414bf10141c6b8fb10129c4c52f1322022053566427c30d0724635c8287b29a33c9782e4d73cd9310525e27e838cf2145b49d45))
(br 93
(br 130
(k 8 23 0x23e4644bc50c8b2b42b51b0db14a24c43830a662c45597d13e74842c8b0af4cca48e30998c53843cd3126a624b18871ae8f8648e946449067a7a2bc3b89f17e21c6b91913646c1127089b1ae2bc47c91504c8899a926a8a290f5844cd230af1c249c6d8e31ae1b68f84da361d29987394a1b64294e0cf3844d8c517e35c74a260d5504e11663145cd3126a58cac8459568f89b13344c43d0b1334bca2845a3658435d1908b38c4cce753435470843a3e3cc12caf26a584a494526221e4d89f1ce46c584a711b1365644fa2661858461aae2bcbd94526649c48847d4124e6a8c914615e749230c929c3a4c512735cfb)
(br 154
(k 9 29 0x19eb192b0b344c6293b14a49d111c229c6b81128993f25e5e44595b1ce56a9a18a35c7b26225e8f88fb622228585387b46c122999b11ce53d8502cccf1c64ac7d856a5e8d9110ad39c8588f9ae27d570ad22649d010d89162f68897e15a25697a4612b2265cd4d23e5dc628b31721847d8711da2fc5398b06797e97893a9e1ae29d312ca2950f28a5646c48f88fa8e1c6ac94510f1ac5652b0c34042368f9921621623886195a36c8f9ae0ad2c4b08c328a4f4fb0bc95a33c2b4d708a122298768b65ecce9112c229cbf1591726286191114e162c48bf08a6744594a0550ad1b4c317233c438bf06d1272c4d713316c2b54125e48c46d1f0191723086294e0d61c48f8c52945e5111da28a7d8ce838ac8ac82a8ac90e838ad2c653c338af47c528830ee22c36ca086d91633c4392b35c22ce30c09ae24e47d412fc38c569c223e9783c96613e27a939f63b4d50a798a21c80897a6242c8d84592f15a31425d3315315a538dd8ac90e618aba368f84f89ea0e30c6b10758429d5b06b2cc18a14c7394e5f9e608998655c798db16638c9d93e18430c5e49133c768939ce04f98683ab21da9884f94a0c23b8679c20b141c5c84a9aa6b8899270c6444858830339ae679311c246c978771c666c768fb14c42c4452729c35c8389f12f3ec768a70b33cc4ec870db5644c5650d723e3ecb09aa062738978911c2a491143c35c488a72fca3)
(br 158
(k 8 24 0x10e448e912a24c3c8b11722445289184ba7661430cf318555c4cce91451aca18316c434435585162244748e31728f861b4a17b3554d1d53143444d8c328228cb691305a294538590ea6944890212648cad1451272ce25c5598a30c858919ae4ac3cd1922614a8f897b6a1d435d4d0a71ae5189792a2fc514cf0852b5310550a51c4c32461b6a092f26620c438b30a64ac7d9aa17e8c8618ca0fb354268a211435c919c2159062998bf18629c7910f246614a69431e6384539a214a898288d52541aa798919b644c2463c9ae4c48540435c8391925e2c25f4aba4e1841548523e16b354308db25eb687d9d2146708d11621d46348118a2e5490e31ce55c678fb32a32a314c30fb44c9f843db553d11)
(k 9 26 0x4c49149c8797121657cb088713630ca08b906a2942293b06a9230c34ac48c9390e2e4b884394a2ac3553b32a8893f09789b254578e94c4245855b44c46a8da32a27644c97a2242cc2af618633c651ad0c31223549530a3a8618ab2a6114839611aa504af8b927642c32a660935944a8db1f63b4979333a2654c0821e8991f594594ab18f5f47187498a2c2798718c54642bd1b0954bd311331c25045511f0a305a8c9aa18a0aa6a8464c32664bc808e11cedaab209f19e898911ce30636c6555949c5951909146c11a628628884a8564d14658553426c26251d132b23844654320227c738629e641c46c64a2232a43861ace4bc6d8d5112a68808e15044658514a2e4850d70a1a4e3ec898c30db46c3cc7494e1864bc558db48c33c7997e27e48cd74c449d070f356449cd527621e29c679074ac738718c326648c7386b12235c354791272864fc679670d653c295331ae2445fa0e2c41e49588b30635d4d0bf4c42ce5f90746c1e4a710726643c5f94f2866c5130cf2466843c8a717eb0821c64a4e1166b93314e2ac4f9130bf244529d28ca8a25642c91836ce919e708a295651c9d8b6a221d46a847a321c26299130a47d49))))
(br 162
(k 0 0 0x0)
(br 87
(br 92
(k 7 22 0x5f82aa22464ac9475d4628c91226149f0b266c51cdb0db47c919631114ac47c999e619e44447cbf2440c2898d61da47d3116614e4cc41ca335c28cc54d45051b0214f320e4457518a3248d89130ad884bc8394729e5641a8615d4c291f18a3ec4891b232c687d89a99e564c28a31ae2225f88f13d18a47cf30fb4c44291943c4448cada18a748d1)
(br 130
(k 7 18 0x36ccf282798e91c635429c4a8a521e35c4998a39c588539660e23a4bf13158433c568679e6354628b31ae4654d0d71aa9188c8a746c1226791b27628c939231d235c629f60e31b6524468510c248932568f31ce2fc9b8c913d36c9d88da6a5843588fa1e1aaa4893a6223e5388d9f621e9180e4ad44cc3)
(k 9 28 0x15a594d128244436cfb1323544499e40404b1d46d8e10ad255310aa05a6a86d89524e5d5410990b12451130c4cca3b0a0619e69898a08c9333547914d25e988ac962314a08739d236c448990ca98648848d1918a186988871624bc748771c63546d94a0cf4c4d10878d522653411d07123254ba8e10d5166939863cc988fb1b63a44292f1c680867b0a9e8254c3019ecd95a93a6248c978b10d1294ba9010912cc33d4130a3544d8e9132234ed03da6253c539411aa14a629ae1aa2825ac97883a1e1aa8c91330a14a558a7404588e323e584748a092f25647c4c9e62924a8265a50c3354899270ea27aba94f12a888568539e698852aca3148d97e0f3226428e94c4619071a2564c0a9a11b3061dc808bf4c4979072b23a8b10c344444862a322ea3084505a6140751a298a9a4448c8e931a1156d0c33543683a92229ca48a5324594276839532c25ac599111c34bca31c205941c79a461668d880a6206a28cfb11353c2364188915a1fc2294f324a386b8951065884c9c609898636ca319e53c718b317e164ed19512f53c529772b21666193b12f4c4918a09ae246798e128ebd8519b13545648096326e2cc6d9131922265685fa5e0a330cf329e38c6b81c4c33542264bca78b329a2349114633cc093212219e6a9c28f8236519863cc5292f1aa444a798a1e64448d88f8f30a333d311ae23e7092729c1115f49108094929e838c5a2259453889324598c50ab2948f95327614647ce10c348c54c67a5e0618c52ad0756441c8f8b31ae36cd51011662467088999e1c4888db5842b4ac8e138d330cf08d29c33c910a735c3ec648aa2666295914a2c23886b96218a88898a9e2fa598a99da4dc5f86b8ad0773849907699e1b64c9aa23e2f68386a94b17e9593b22625647d3719152436d611374c4918f30db444c343d35)))
(br 130
(k 7 22 0x15a14e2fca09ae19e598d51b61cc44c9b1134cc29cc50ad384438a52fc8594729a5248c91b25e29c738e326627c599411aa21c9909897e5586b8a4a7a4bc264c52e251c708c921e4c44386794e4cc428c213333cb1064a3e7d9e627c2a853ab232455cbf1262b26a8b59ce11f564648e71265ad0f06aa6635c73977262ca82fd192944643cd316041265fa7623e29c2fcad4d449d611612328d8ad9c23ec27a324d548c2b498a26524c3)
(br 154
(k 9 28 0xbaaee1869894d2964ac4c54706ba3e23edb92b1e62fd0711f4cc35ce106ba0e564cd9311665ad130bf4bc0d547cd718a6c49984fab26d85c8c329c71883a3623e35c4cd4733c56456c8da2673891a76236282ac861a464ed0b09f15f44c35ccf2b25aca38f30b92268f88fa6223e5388d9aa0cf46ce70c319e8588f99d4bc2768d90b25e19e98a9225e47cb593b2be51c48ce75ec4bc39d131aa51c9d92b216998ce1861fc3ed2f11333cc58a712b61cb297744435c29483a66534b08ad06d9aeb586190e2ac47ca70c644c598e30c32fc2fd2f1c342c8d8898a3a367385fa221622565f8c926218aac99e93820e61ab248ccd92b1c62ac598b117224e5f9471f662d272f669cb297d2b634e958cf16b6549b9492c253441ca0b0229c7d9ae1015841e5374ec0421c4d70f223e9395a19e8592f0a9ae6584768a6a6e3ed3112325e708e70588c324429cb92823ec4c4a51c221c3ece746c5849e92f0e688aae11330c678ca8b10c46d8b097e48c2fd2f23e1863c89593b6745f55708095a2fc8fad623e6a85398a2cc2cc6a88397eac86197215f68cac9951666249798719d5aca512725e73830d0730a1c42c98924647c648bf18a55c264a52d656473aca27620e93a921064bd310c583d8d6618db1ce2ccf30c54450f)
(k 9 33 0x1191191545288b1d235c4484f922222b28e10d72c23149b89112a50cb28e925e27d3109108135c529661667189e9b66141126189b302294708912ca6a89906a83aa46464444a52264ac444a713e314c32362b28f9492624bc718b3404246619113ec2944f4539862326a8871f638c6d9492ca41cd109143c9e9572a647c9b92f28e1148d9231c622c26cdb0db3ec3b8a704091f2a64dca39234cc854c4186989a24645d45529224e5951113d2326a9852b433c30d072464bc888831f63cc3b8e314a19e738db2ac29488832aca2ca2ca8d99e38c688991f62ccc2962087a224ac80986614ba89f1f6354558e72be38c9788999e7688c8654c31ae9e89114a2b26892f1c217523e4448995924e6188540476888aca6154111917535cca9410c344411130c858e710e29d3d43c35d8510747c368630d72cc4c5651f627a6d92f1c6276464d113e5c843c6d861a3e4bc718871362448d9071ce186888939562625888d131464255590b16144446798a11947cd5534594a7172294c901517521648c798919ae4644ca021aa2291f1275244f5130ca6045c815948d3d256354a18b32944f8771c64bc8988b19e39c93a2229c4f45c8310539ce8889eb0a2444f8ea2e66291b091aea988ac89ea2227cce9811364c46b97525421e88913594bf)))))))
(br 123
(br 146
(br 107
(k 7 22 0x41d072353b0f6314a483cac22c499abe4dcc497d0bb534598a114e5c414a5f8438a59e65841fabe04a4f8d518a1b62cc6993215f2947b17b2ae4784094e918838b11415aca699e50c09f2cc4894d1a64c84c8bf48c628cf0e22045083c8211023145390a17e36c4d0db2ec504a68990772c45d8b597e1ec8f0b11022cc629e617e48cd50439411e68c8d516252a162463cc5854d4c42fc528871622ed13)
(br 72
(k 8 18 0x1e62ed4114e26c27cb90ac972264b109923427c899aa17e56469083b426343d8e91aa5cc8ca921a25083189b2325ac6990b04e2fe5c85acb93cd8109f03f2643d8b11562046aa465c448c97927172344698cf11e17e58a6209b2ec5995f06224e3d8c09d242c284d317126434c939aa2c4ed17e9e96650c5dae241c939192165040bf3ccd118e4cc318ab08f29c604ed564604564bf20450c8707114e3c8264bf0a72ece917117e344859192828d9310bf2c4a5)
(k 9 36 0x988ed2fc4693e5c8a729e204a68748e62244c8ab032172b082acbf0f638c678528b927d4114216333cdb0a51646a88b8cf3441724f98a262344d08ab1622a83d88b15646c858555c45c4194b16042fc6105c563294790688e90bf1a641cb918a584308a1156b1a7619e42c3d85102d94a2c25c93e14a27c790e329c308a117c4c44c4b90f236c29481141144558d213e4c4678b894a6385284b0c61ec8393616227c204cf21c2625fa4e0a534c294c514e42cb08748d32e42e45324e1564d88ca862c2978a1099113314850ab41c4388c92325e688b590733c71874a3615618a529aa958b085f93f09397f10a529d22869887b0e92561e4d527a1b4b09020a53a48396228668845c9d9434fd130490ee38853898a5e6388f1171d25344291b08d23c17e31a46246439131ce4d85287114e4f84799e09b49c1d2409592624f4a51a233c5f0d10b25043886924641c988e91b612831942021ce9124b108d23c428590e94c4345411122944f8710d2584234a12e4bb04bcb106d564448cf10a1a6a089f11a5c82d0b91a4b08c50e211a4097112f2fe4fc6792729e42c8b8ab2c29886d8bb2b61fc738ac99e53c408ab2e24382c5311ce27c7915f2c24ccb99710e658cad96b5342865ca7616149cd508f22e1a2ac862ae246cc6824af213222c9392b2362ac9d92f684314a1a620ce2fd0b0d10c54c4d30d13543450705b2625c8989b618117e4fcc508a58c978db20e5c44c4612ec57c458249a236c4f9072c439d33294f3)))
(br 140
(k 9 31 0x344bb2565ac4c8b31621664792314f31421c5988f33c718628cf0f6558678c508b35c27c9913619e999531c64f457cc71a20cf0c631c4fa66314459720fe8d8d395f48c51d3741c18e8091b13e5385289108b09929457cd70c533d0714119eb088391e14a688839632024ac6b8924c41ae67a8613253852a9e26ac184ca0a5f85d85d8419a653c5989311e14a648d722c34c9909931c26e9192729c2ecb114319251c6ba6228e0a6aca6618a39c6389928e2c47f0d70c09325297e749170c082d94a5986289939c1c4830c61844c9661343194111e0b935ca71a212c6b08b4143144f8a79a2048409d218a5847912a0fe1286d03894a488318529664d88b94f1cc1666892e2fe4982942d9c225c2c941122094368932ec35c870d12c42ec2464391e1fc6285313225c5886293e69827cd729e99829ce7324124a698112a224408790d22ecb087114d2624886b90e08a4c859a6a314cf02c94e21c9990729e24c228890e2584a09170c224458931176324ab1231224f48586890b4dc8d84ca0a26c345312a645c1cd410af9329a812c8094a23cd72fcf3)
(k 9 29 0x27e49c48c9b8b11422cca68a735cb197f28e28e2ec504a52b68d8b086ba8221c504e14ac5054f0799ae2950b11b25e71863a663b44dc748345370fe27cf32663b4bf93f05153c6794d0709e62ea5c8951621e422c911411c4314e91da1da428cd9b118a4785d9360b33845d8589b633c429a28d86784dca78ce7997f0e34bc4da4e1762ac18a599e631c6789f12f23ccd9231628b83445dc9b48c8593713e33c488a79d249c48ced26a1d2b097e28e1e69194f17e6b879867a561668b8256a09e65f846cbf3a46b895a4638c934c40629e6be8c91b631c678b29a622e4889f2c24ac6ba621c442ce920e3545f8e713552cb989950c24e53d072822cca1852a36af83243592b1ce53c6793312735c6283f94231c598b12629a9712ae1764c49da86214478a39d23448b93d44c5648d8c711e978e92ce56c9f9072942ec26c529aa28455a4e18e7389f26e136236529172fc3a48da2623649874a66167504504e914239ca1a5617625e52a620e922ea08ab32441cd705f89926e5293b2b241ca70d72c4504989a622e62947053c7088741c3cd412fa39d2728e2c4a693318e55ca192f1664c5350b0a8229cdb4044ac46cd50a79ae798a511e5649d89fa461e6bc84ca5e13e1667994e16111e9194f1aa244508e12fe55d3d0bb116a686d9c614f1625252b25e5ccaf88f13e39c6d8d31764ec7193724e5e54312f06a976294a3a7a48d170610f353c8b879af236d310d54cd05)))
(br 105
(br 72
(k 9 26 0x2646784596627c538d10db22635c8388f19e5f86ba9a1665585887113e2ac459e626a1329294d13e4144a88f0f636cc30c32362ec4088d1c224c35cf328e24a838e32025342fd171561d2588ed11733c9a8a089ab0217e928f32e227c6b8e10b919e20aa497124a58832a0214e559329f89f91720e17e9a85da021dc9d89b15617e2ec3b90733c2ece11426a8928cf97e3cc3853d0bf4bc505130f236ca48928bf66453495142132494b10bf4d4565050ed29a4953111926242c5f9d239e14d2ed071da2cc2cd2f0c345c7487190746c7b0bf1766a85f8c328e38c504cf1f63b44d8d109929c2e4a108f3845589e8d72cd9313120e1aa9a8b311e3a50149c4944c91b06a5acad88b9ae24aa788da8633cb29051233a4385270d746446430d1b51c44c858cf147465630cf5344942ace93b433d0709f40420283a6a09b30cd531c3849e8531aa4dcd09010d54d45651330c678533264fc6d93b2c631cd08a127a2e4599375e4414a70e948c414bc9e61d2b88fb0fb2865e4a78a719e034388c34c44c51713d12b42d2f1a23b50f)
(br 192
(k 8 21 0x4dc9a97e23cb885d9ae33ca692b0ed14292835d354046d842c91a4a1dc8089f2c459d310cf4144d492a2613727c494cf2024141ed311134d44dd2b05f9325389292b59c236414d517c132678f351c3845291e1013cca39ae14f4d492a0e4b81e69ba163543d9130d725ca389ba0e4047d8ed3a45da4a4aca19772164c49a9471773cc4953715b28e83824a2e48c48c50d3526e4ac929313528c85c8a524a3b44789f2e244c508e128e7488b9072ca6b89b871a6a4c4828f321645c918b61d24d5014fc3544dc9f20e067a0e959430b23144f92326433c8bae21e63d82fd3540414e79a6217e4784c4919072fc769013a429c5f8e91721d248c50a4a2ccd71fc27c4d501262494828e91ae41cc7)
(br 60
(k 8 25 0x45c53a0a3a4ac8832923448384b93635cbb0bb43c344409712cc3f835c990d73cc8d8cf2c4384c718a2b2314a188916613270a6a17635c3f90f1c26a4a11711424d4388b20e23ec878d718a3a48294a132052345492b20d44a8e9099294628cf07138c2955b0d15845c4d51256745848110b1a4b297e11e25e538b30bb46c929130e92fc398c516230c6b86b8bf0e129c42c9f12610a528db0d751c679e6988798799ae59c8d85fa862865389f0e217e9886891e20e638d49d21d26285d9aa1aa598d89a12c29286193116430ca54645644c49326a24e4c89f1d21267d8499ae186a387d98a3b4638589421aa5991314e36d01)
(br 204
(k 9 25 0x172428510e2294558c51072c4598b89aa0964c8e909e85f0532ed3f35c28e3480a1c235ca70cf0e22845895f0be2cc830749072468c8db10e4f4384d52be4bc50879ae20ed344749231ae929350770d42f0711c24c49f0990e2808328528e21341c50112a1323497e1e6262389250a13a4b292313224a3449890a27c3a5051aa3844ac798d71d241c628388f311e35c7697e1e8508859329a8839251da4bd13076a2e4ad011fc35c4c8e90db4046a94713e4bc4f4a51473443498e0b3354708a70e13a4194389323b49e861a6228414a38962262478839a212f4c5711351aa80a1e359725f9051d231c4f9130499066b8798f614a172748c743c36c7994730ca68ab13721e414979660e236c558a135438448d2521e14468882a824c86793d57c17e9889913114a749131aa284c50db41c0947497d286534928d51314f482a32262204708d54d444c47870a0e3a46da020aa3a4b10c31ae4ac36cf310626a838478d611e748988b34bc2cd010711270e22d874a6227a68874a0223cbf0a70811a25289b0a541c508e115633c4bc929723f8749622264f44f874a024d49890519e4bc3498e1d225e9e86aa32594ac86aa6a534589050b12646ba1ec98622861d270a86409e63843d14a2ac0f4b919e38c7693d03d3440f52f0e12cc20c618bf25e43cce8570d29888c93123c628618e21722cc9903d0a21a29ea4a0a217666c5f9e644c7d8ed0090895d5250e10bf4c4e912561419e42a2e0a24c8929a218a594a393d41d8d17924a4643a4b33541d2989621c22c440874a0a4f48b87156405425883a1e2fc6b91726223c748ed40449)
(br 36
(k 9 25 0x294bf1762c8b31b6254464a6a0a3a4628b90a250c28e7981644a9473cc82b1259cce94d0e22ea8d9250d73a53105290230cd52f243cb1b2a41c4c8d52da744d093d23227cbe8871aea48bc8a727a4144658921e33c5c9497144bc2e46b8422944f94d20e35455846c211ae534bb0b93a40ccb32826d4d09c20421647992f1da49453ab220a1ae1ae3a4f31321090711a1c4ac96217ec28a08a0b3610a9882891e3a4624a09e6342828a4847a623a4828b12fc24e8c92f27a282828c5162c780151924a28e98af22321e698a1e0f34c4705412da282748e14ac17ea0843a326a833c92a62b38d0b0a2323555963441c50cac94f3cc768709327148c85da820b26a9854d41ac1e66ba6a23c438bf2363a45388d9b63b501137119714495130b242c7482ca0e24a4c48d8f317e3543b4e926a2ca8392e1da2366d9354044ad230a78a517659c8991720e0f87b14f2023853d35c10b4949e92e4d48092357c3cc4b8d71c24042951b1a348c7691e0a52fc588ed1a21d2628691561a24390119e162708591251d241c3d88f23636cb90a71662e4404c526c3cc6790130c7f11b24a48c44c8507145c42d2b1193542628b9e62c63cd371774d44950713d24a41cd71351da80a7e1014c44c52b2264148b89ea5e1c26a8ed43db1)
(k 9 29 0x988f32325f8ab1664ac618ed10145c6796b0d72943b52f11e20a1ae9b871a0e45c4ad011055c4494c31fc3cc44c4f52f2322c2798c543ca6879a3638c768cf09f3544dc6a8e91b63b48d92e21e1da8ba021e648c808c335c505070d11b63a52512520a204b163441c41ccf4d448c4ed3722e27c6792f31c9f814a7997e29c6788993e17e718ed11931430c52ae236c2fd0115611a14cb108f17e27c6194d1aa294558799072c48b03690526433c7b0bf27c3886b94a3543a46b90a1365585292b1ae6288f25c35cb30709d218a799711c63b48086b94e41441cdb2262ac2fcb304b4bc3a49f12533c22e7989f30c7f13714a2026b90725e638749351674c4808d11f61e68b94d16233c5352f1da87b265c8e925e5c93238c7d8ed2e25048089e9a20b4408838e944c0e25c8d22262f85c98a2845384f9c226c17e9294a1e635c1fcd11ec3cc878829ae29c8386b1023446d8ed20227c851aa2ac3a4808d50ed43c4c96619e4dc6b92f1aa41c4c50131c142928498d631c87935262214a59671b6414c358c1da9285fa4633c6d845cf31d22fd311011d24951b16722eac879a0e1174c497a1e17e29a35a3214a44c9886b11940436d0f25e1e68d84493e1e66b8662762f2919320f62653504f8d71ec4690126a588879192465948991b2823ec619171aa27c27ce34159f))))))
(br 93
(br 141
(k 9 31 0x314678891b648c9794f24e3b468892a2e40410a3a48c9231e53107123c26cbf0e11f6494988bf04c3cc6d8e711e53893a0e0da404a089b24e4bc7d9311a289841c5f905094798e71d22c4478132e43a42988f12a1c4708c21aa45c5394a24a119354428c214f1e53126a17e82852913604405070bf0be5c838c3f1ec36c8f1071a23eccf0d11d24c43c917384c72621f81f9e64ec7383ccbf4644c49184e096078530c61ac3d8749121ce2b8470e70bc3b849cbf26c2fd2f11738436c97a6a2628988990701267848ce719e17e989352262f85cccf1f626c918a728e4648f0918e7324950bf4044d43a5270e34644d92f14139c42c8392725e5287497219e709170fb1b6808b121c33c9788f16642c718a51360c2234bf16248c8ba0a24833d1310e23cc193111331c49cfb14e45c70885a0a19e7387096218e918db30c30c6d8d50db20e26cb89052fc98883a2e1f6978939073a417e6aa7e39c2fc809e61d25389788f1654d4988b11b6414cf04bd4d23c6a9c225e24a478cf04744c5890514335441ce91ec91)
(br 159
(k 8 33 0x4fa2616121453d3d45c3b52f0ed2fc998b10d736c232479129292b28e4049a8a68490f2b08d74d43b5010711842394f29224e4288f1195f4c488ca2e4ac56d250fb29e9e84494229e4f49592f24e494b11013444d42c5250e31b68092217d2ae9a9410ed494958db605071610e2b2897a620e24bc23d0143c8586b88c91e39c5fa4621e7088ba0a079079224610a224e4894914f12a60cbc9412042c289aca48c0c29290736c5e4a19491f697883927564464939233444cc9592325e8785e5834f44bc439c218ab883ed2f1134d435d2723238485821cd745c95a02192246ab89128224656d830d7604b890f1274ad0535423caf9412b24cc6d93b18617e9289e92525c838a7a4e2827397328e29e9a8cf15f42c829233cc56c4153314749c978ab11e5242666b9611569e8d50a636c798fb26224627c5c93124e4f52512b59449d0b1da29a8091312741ce9)
(br 177
(k 8 21 0xe92be3cc8c8c31c23eca392b1174c453c809ae39c29e9292f33c0c297a0a1e69a89194713e30c739170538fb1da5281d9861b4898e30a7384790bf0bf1e4d70db1051e4799071566799e4bcb08f3071a328395f2924f453c839621d23c88c8716844bce111934480897a6a1e645d311244bc738528b141caf8d11aa404558c31c233c35d3526218a8b8e3184671221410c22e23c8d727a2c498898a5e928e11832b24f4f30fb256828464e720e7487489290b3541ed072444ac98a020f34653555c10a27d2528e39c8b88ca0e24aaf897a0220e6790526a2462fc979251c22c29e8a7ae23b451cd12026a89786ba4633c809052164d429c9f1ecc7)
(br 213
(k 9 27 0x798ce2ca494d11d20141c5710d14044d48093e0a420e0e4672c427c74874a9e33c438851aa4b8749c20aa648988529d2348679252625086b9071074f4589171da34435d3115f2fc44c36c89186928af8bf19e4948ba323c8b28e110748c9590b0cf35c4946b9d224a27d170cf4c58112f17e24a48cf31f620adb897a5617e4bc919b739c13e83a6a12e12e8393d1a26dc5f20229e9887489744c39cc31172be48c9a9ae12e2cc898d733c25c738a503642c6189f12f414b29232622166784b9ae42833c978f307ce11251ae4bc505070d72544953d1072c470897a0a25641c5852f3a441c95a0225e988ce101504979350c31b6b093d14f1d2928cf0a390e688b113d48c4bd050bf4c43a46b89f3842c46790559441c809433cd2712507286164538390f61ac60455172594918939d24143a50b1433cc8c8b098a4c42c471092a0e33cc302fa0e2246191726c3543556529e246464d299b1f65f45085f4948093135c3147486a9ae584799c2368d09251aa4047088c9d24c49106b89720a21d1712310e9785894141c2c435cdb1a230c8294307c1251913124a4d8498b1136b288391727c45c979c225e1629299e28222e98a0224428e678a19e641c6188c9aa1122452514f2467686b9171da80a4e4784d5131b626a57cac8a73125c4bea5e42c294a790b1da2f2b8a4a20ec08858839ae919470831562fc8b880a7a5c44d52f0bf49427d5908324a438809b66048587d88b9ae919aa1254bd3103b9aa8289e818a06a4e3b4d536220a3ec9ea4650c488d13025c498aca25e4649a8e32621ac6d9c22465b4a487118a50c29c55a621c28c87da0e232c0891a4a3b4e931c30c838a992f0fb51ca79491b656485a6a29c768a122e344b889592f1b69e84f4d54144d5232622622c44bd351b67089882997e24e8c93516641c619e62624bc29d2720e44c9e94f2563b4808fb3a50f)
(br 204
(k 9 28 0xbe98a9ea4e5ac998ab14f42cad88988f33d2514f35c49cbf1c21b680829d2f3ec42d2b11708f4bd230db0988a50e21ad712f256c4fa4a2fd4308988f495730cf39c4cd190db51c4c50f20a1f6af9350871f65c48088ca0a266618e313613e5284097e1c21126050524a1e4b890105b23cd705f9ae6d84043c93d49c6789aa5e36c9288b8cf6044bd71119384315470c92324cd050fb24a9198e22e49c929052441b66b84cd1944ca78e125e45c4bcfb0c34f4248619a220252891133564414528911c2b88ed43cd512f24e13148d3310b4942fcc530256435d1310f5e44f88293125644ca18c556c7388789198a8c8a992359448c739da14e3ec6b92b25e1f6a78ed2b2a384cd191f63b55f12f404e90e914f2868793510f4bcbb9470b348c4c487a2e1cead88791e1c24f87490e41426cd511730c42ca799e36c4941e5312ca4d4808c52322946d97e798808a106b05535c6d92f11e59c7d92a314bc82517229a24ea09223444287695b266928af86da4e35c5297d1e44acb114724ac48998c56046547995f48c504b39361724ad4312545c57c91a7a3a427c6794f29a3ccaf889a4e21ca192517e2b6918a39d229c48d3d46507)
(k 9 24 0x13623c4387b16236c678f30662ac508748709aa1c58d0ed50c1c4e708390a25e538b11ae16221c808ed23c3cce716c22e978f31ce24e8386a8f34d441d2b0afb1a23d191191e66792e25e20a6792329e4c4588439d21865395f1ce23253d0712f4d441c2d9e6ab89e88b962286798851aa294a08739d221691a4a19c23470889864a4a978710e123226ca19273a414a9286625e8388388f24a5948c8d60e957c48d2526a4c4898a3a9e26a838be3924944299e63847811e238da48cb89aa314468468e226c2c4a50ce2824049e89eac25c49893531c29d0509b3ccbf16120e13668883a1e20e808cf13e23291848cc34d426c9a9e62b2528e911911e7086893d312978258a55c41369791924a3cc6ba6220e2a631eb3a324c4b884f9535f4748b89ce51c48cb891724a9787389f2467d8b991933c2845956157da542cd54d44051912750c405130a2123464d110127a53c5f91331430c71125284495491436242352f1e62027488086aa6a708618d74c41a4a50c35c449452962ab889919276344808e925648c21c52a5e51c294618e919e738e11134c44946792f42c59ca796b2da20e7996112557c7d84fa46262678a517e8b89293d2464c46792f0b14d41c2b08d2085404a51015255706a9253445081b4d5584a38e92021e6988618bf19e6b861a6a2025288096126a70a4e1aa30c838929ae1ae918a11d251c98898a5e2944bce119e0e29a98e2622469797d5c57b12f0fb3a4b58a5186464ac8f3162828f221e1c4216ab8810e2928749da1da8399d0e95940a87494a384468879233cc55c8c92a24a31cd5059ab22ae6aa6a0a60a69994141491))))))
(k 9 30 0x17109f2ce44c42cdb0d62fc418b89ce0312453d16149c1864c83f9724cc4189b09922659843a9e12e5f9ae13e3325c8610f2648648db33c26c858b327a31471a5e1ae284989711225349786d86b2941e4bf1f626c6acb304889b5c55917133c26ce31da47a4a12282898a8e24e36c5042a8ed2e652c558672625f8c511729d0104fa0a4c49b8e11a23b444a1e21e282898e12469a84fa02214338831223b41acc522e33ca793b2ca44cab1c643c7d85f8ab12229c9b0388f22acc309f113404db0bf226199404a54f44046d92f27ab186da461195fc6889b24e505251810c54d47d9252666b88094218a35c8793d2e50702ac998812951321626c0ae5fa2e166918830a543c42d2519e51c4cd050d727c1661989f11e41c4d9861861661994216670824d810c20ce6188321c35c5284384a3d85f8a094a2049e90536c246558833121ec4d8db28e4bc23cc30ab414910d113327a564438db29a4bd01042107405351da0f64f9891574944d4a128e12f28e6253d5c482859872324488f26a86d8e105f18c3885392214f1ecd71f62469287092639c36cc513e1c2559410ab5942ad0709b2fc2aca110f40424a4d8c91228984d9da226438998db22649c6488306113620c508bf29c4f8ed24a24aa08710c9244b694318a41cb93a456c8581e4b30b3062344838db0e957cab14e2850114f59429c929c61d2264538e324a5f853caf94d405190a53141ec71a6a4142e4628c313b4645e535062a381f655a823b4b297f28e2e4c4876a4a1c29a8a129224a988c90ed3a4494a707b24ab88a3a0a13214e1c47f38c2f280a0e4885f9352024646285ca8e17e989062e225e808871721d2989251192fc8f091192504b892f156314988e11666784d56513626e448a0a322aca78d114238451d2329a099414910ed35451ce907b4c42ad711661d25f846537404929076051b))))))
(br 162
(br 66
(br 105
(br 130
(k 8 19 0x32ca7294bb32c8e89f2ca639610a73a43b87118618e6b94d0a713235c858ab29e504499e610f2947b8d71c624c3d8db13227c4c45598e1a26193605594a474a71c623c3f8bb29a14a8d89f2cc30c950bb21e1c2558c73541164f88b94a30c878d721613e584991560fe1acb30fb31c8d97a17a27ccf0f722e48ca09190cf46c244c70cf1ee31c48a3a1c63dcd126222e2ca8d94e2623550f1ae0a74c44bca79433dca08890c32ec5accf1ae79898853976124959130a735c389410a708f35d0b3a4b9)
(br 140
(k 8 25 0x5d9e617a6b8e9314129162a25996105591e6587f0e930c0c532c9f45c3dc8b92a08b29465a8231c2a6478e12824750707f0a63a423d072442d214e798c763cb38b326245ca197218e8d90108b93e1fcd504fa829283847f1aa30ca08910412f4108a714a2cc3c93207ba2e3f907166246939a224a474a68510e10bd23c559760fe8b89592642c47579053972534959372962f44785d4c436c9505c8fe51cbc8ab1264c85392535c41cc70c746c35ce90bd09e264638339566585aca722e23ca696617a4f88b93d12631cd52021361e6538b311236c558ba9312e42651324a62a9e1513dc9288ea7a224bb9471322b26590b13d45c1864098a0912ad4d1792a25354312527c4ec3dcab1327485592620e8d8628db4042ec8b9aa9f8384f31313a4545070e21e68b859922196b084f8c53545449d94d26e4ac6a852a162245e91718e6847093214a27c989672264ac6d98608f186538b31b641cd10b34050f)
(br 128
(k 6 15 0x12a3b47b86b98a3a49e89e850a563a5591e61562ccd50c551c4c4931b61c249d3b0c51669b88b8b35044f4d1)
(br 146
(k 9 29 0x1272444d91329a44829c913dc5ccb30da11442d312c21060c87b8f2216b49421564c485961092104349722627188d17a2641ac898e90993dc3c98a18a2886189723a114468b30c52e4528a11c411285814c893dc4682493217a129691664c4678515042f22f2988c320e50891a92584a08228e214274850912124174c510b2c2b48510c31e4244e31342245e88713230cd10bca0e18a4dd0b31a1726894336c14e30c4ad0b2943196117a1865d82d25292b0fe3dc2488917a48da12e4244e30b314e30c5c9321326285105390e14a14a598832c22e45ea2e688688bd1767988b91d1c62ec7b88b17a264958f318a2e49387109241c258512c25585c91d226142b099e0a129c6290b1ee664678e9132224248f30a26da7a1a12fe15c8d8972844c4508f72ec6d87b97a4bc27d610a211aa0826cbb0a52ccd111b13e4187ba7623642c53887156938244a50f22cc938d10ab29c4198e17a31c438912645fc939234ac46c18e48899294979613321c4348490f249c3dc4b9761451d0a712727cc30bd11e1cc8988918e1426199e18649c2849b314ed)
(k 9 29 0x6394e31cc28ab17624c628ed2aa57c5293b28630c6da3625e9f85993e1434bd270a5a368b8769ee18a87862a4604089e5c8e312a26c7d8c512214a598492a69e8d711316102f0c72943b47f18a979474f42ad2b09f35c29d0f0bb1ae264fb0712f429ce113d25e9199615629e5c8cf1432ec5e8558e230c87852a2e384f30c318a24c4c93f2a21a40c6cb843c814fc18ccf04f0c430cdb08227e24849ad61025d913113314b90cf144a68618e214d20429d610d21c46785c9c221c5a51718655845cb915626436c43aa2534b292208b2ec5c8c71863ec719172941e4bd41c2ec5983dcab09b12f29470a2e6581c92a1362acc517224c3846b8a713e2cc294ab18a254e9052a2ea18898a22ea19662a9a25e38c628931362ac5c87093e22e4897a30c32c5d8b3246688cf027cc52ec558d71c224423c8587714743c6b9724dc3dc488d732c22cbd29650424c48cf7344ad85c99e1ae6197305594e30ca18d14acf314d19e5e4859412464dc33d712aa3cc4ad7510652c74845c9131c89a3698889)))))
(br 99
(br 123
(k 9 33 0xe135c35c9f20213e8c855ae25046a88b97a2646890519220a176b293d166314558e914e20224c8317327c45d591922f429ca092335c4f4990e907220c3a4c517a5052509194e13e8b91b2d61ae27d2528235435cbd09f4142e5470a534445cc91471124c862cc80c4a53b41664792f2be25e225251da264a384c90624a4f852a0a354688c90ed14e5e8cf1e410257c82b621328083149b2be3c98911a0bd1e4e1125464284cb1da8e906294718db2a648c6893b282414478bb2164c49b8930cb51c6490115f24a4382be2e4628ce0945e8514949991d26229cbf8932026b94d1013845fce90ab11e8988b93327654c858bd192a188d8e114a2be92859ac224c988ab192192688e946424a3f9412024cc709372864ed0705c517494749070be534bc9052321dab09011b651c1268e9134cc4954328228e988af9ae23c44d730929963442f94311e5046b9011d24385d9ce2367088d8ab20e32c92a6ea78d511d11d57c709012622028d88dae63127193720a51c2ec57d1d48c6490b171262a1a5e16621c8999e3084d8a50a542c748b929a3245e84d94e24aa09650ab32c6a89d8b91368d90714344c4f49916527a688c7a3a286345010d54141251854129235c9d8cf0a627c979232663a4ac852a7a1968b8b89a25944f5050cb2ce56ca69071328eabe26e20e3f8d117a17298933246282928c913e3a519048ca557c5389f23a41cbc8d51d232426d31216768478a08a74647490538491)
(br 141
(k 9 23 0x15f2028e8c310129c7d9730f29383fa6e232918538be42c12680a824ec2d6978e91923845d8d12262e45e8c34c45fc3ca4a101262cc92510647851cb924e4ec8e8db10144c7092f292628cc9011274c4688404a523a50c9da960f24052f125262619da24a474808ab0a11567099e11e57c6781e5272ec8e92f2aa53ca493b4144dc6483394322e38ca7a4a11e709711a23b4808afa8211d45c718e92263452f1651c282ad224e33c74833d4f44c8b88ea0a2be918c50e93b4aa8898afac236c6885f2e29286490519e2ec53a162ca57d3b04f1662268e9892163445e8a717268482a5e25e42c739232ca17c898e91a22e4618cf2aa9886291e14e1721a25d8a7464a791d19e0a7414fb202a3844cbb14e2cc558932e24ec2e54715b5047693120223c831843445987095b4749d85f1014c445d4314f46435476abe202748ad8e914e3b52505f20238d0b0e329e26e85a0a1f65c42f4e12024749da8e1071ac5c892a2636c6a8bd20a678689052e251cb292f1da4c4808e923c91)
(k 9 31 0x4cca510e2f4b08c31b614a1f8d11c23142f8830c7a4a5fc8b9ae1ae4c8b893e196a38385233a44f5051610e2344c9161097a7a52a021d23842f52f57c4148b9aa2266785da0e19e294648814741124f88094a2cc6188f24a345190d713e4bcaf8871b63b48592332ca68cf09f4946284991e44c202529aa14e619051e440462a0e1c233c1e5014742666592f2c21ae629412f21c44394d226a38599d231e2cc659061ae2624f8a51da1c28e94113226cbd0c51da558539013442948e92f2824c42c22a8712b65e44f8d114229498a4a2f4c914310641c529721da4744755f1a2314988e121614e6b9011072668c8cb11351c3ec6888328e404a087129a21c23c628cb2cc648a097a4c4315130fb22655a2e0f242c4990723a384508b948c404d51791aa4bd050af9ae2847091318a38c7d85590618a8097308f33c2845e8b90ba36c53a0e30c404d512f4142466ba6224a33c4788339c2e453a8e308a198f24a464839d233aea2442ac8591326207f494689172b65d88794e2be6a844cbb0a253c6a89313229c839a121e45d2f14f0934c58315b5045844f53151c2be684bb4140f29290b28e324989c614eb289e8c51ae9b82ed250554c47494720a2649f1711174c4b094113229e7490721e768598bb1191e4988ab4043143145512527c5ed23186414c48e728e32c9d88b95b24aa183b5255c43b50f0c318a4c862abe20e8c8979c28e89891d2be3146a901282384858a71321428299e2621b68c9411da45c5d88c92f3541c274a4622e46491abe22e4bd050d533c43ca08cf25e45cafa7627a4c50b1732ce44ccb867ab655c8c97f13d4dc5ed0711720c48cd11ae2f6a78858d123227c2794157d250c4ac2534a18e119630c7697115b161315250a11c2488b894a4051d19d63)))
(br 93
(br 123
(k 9 32 0x1a48b3842ac810e235429cd10ab254598a50db17a9782fabe07e5851d0e10692048c93e15f46c6a8bd414344c907140423c2f89f1c21569890504d104a11272324748d9492c2414929311ae194384c503f3444089311e27c27c9513132416c5289f236508f21660559165c8872263442d8ed24acc83c9ae6786d13d0c914a315190a54c44644f5272aa5c8e127644c2cd2323a0b620a558e72469788c8d10d14147091d57c1c2b593e13e26c688a51c24154109f23a384cf08e94a768539aea8806e36c3f14f23cab11a57c7684693621c0fcbd11d32c21cd10bd44c0fcc912625e4748c93111a23c419132cc344950b935c3249288f1a22545e99e35411e5c94212b0c69785597a35c9f93105f32c4086b9aa23a7682fa4a5287088c9a2494529130b917d49c9887e10e7682cc5f11ea086a93f35c2942f8b31361dc8ca5613629ce709b20c4fc51c8f14235c538db0c64bd730c919617c628bd12a20c6889b0d1384538859ae3b42f0d520e56d230ab33c2e4a889b23258470a3a2d8c217a2049f2aa48c9591d17a17a458ab10638c48d1b131234e105f4f4598db13107211436ce12e48985392521c5444594a3b41442e44d8b3495410bd414504988772324144196116644c628988be6585599e10e1d25c99218a475010bd1924a8504a52623147086594e4043d8cf35c26c558692463b45c8a51c26a82e4e1166688920ab10e204cf12625c538539ae36c4d89f06122e27cc910724a3cc8d8cb12a45c5ca324142846d91e1562e2478e31ae5e8284a50db3b45389b1922f88b9c212f2cc8389510e29c6d8bd11e12e679a20a717c4f8ab05f284478e929a195010808d7504a490721648c9e8d135491)
(br 141
(k 8 24 0xc30e912b1fc9d8b8a0a504e710528e40462a2e2cc59ce30e34c4769ce354559051a2524539a70e14ad2f1171f644873a4625612b4bc828fe464478b3202c783194d276414808891c24944388f17c2e27493b24659c978b311eaf84fce722e4bcf30ab0b39f68ba9e11e658a38e323a4047392341c2829da2628e2568285ca261745984092a192688cd98624c3c8d510e2f4cf0b594f49cc29732aa30cb088922648ca08418b924a31444a0e5c430cd10c5404478839052025092f19e384db)
(br 159
(br 69
(k 7 21 0x22e4ac538e71c6564494db2862e29e874a62384808929e642c5650f12548c39d0512b1d243c45d053542f49591920a29c989ae1073cc718e722e494508bd2e23244a9051ae4051d13122e2262f8d709f23ccb0cb0db284cf)
(k 9 32 0x42c294d50649862948b8a746441c1a4c34ec3147193b21636c678a720e298438559d2478464e929a33c8b9c213e1a844d1932c21cb90c94bc5086c51912f43c858cf19614e8b8934c4584b5a4626245cf30ab14e1c69783497a324528f34143a47d8e319e2845c8cb20c25c294309712c22f4d71963cc9788291e12e7d8951072ac544e70ab38418452a6233c4649f0b909b2f4531611d26285286113625464a0213132ced0611d230cb48c529a41ca11543cc408ed14e36c418cf1560db1ae2f4a783e45d071922e46195320a8e8898b5ac23b4918a51175c4439671b63a4bc8718552b63a46da86464a0a4a14e32c798cf2262447084093624cd1216544d49891b61049d8e12be5a4a50a25644388920e10e385191260929ce674b29025a4a695923224cc5106414464a89aa1aab8835ca52163a4768491c221c738a71b627c988c918a808cf0a709b30c4385b13e47848c9b19420a47861a6238c6a97a14e234d10d724a13e4790528441c539254747900f24d89510e0d43f03f0d27081a8ee2824f85c8929ce9885c93d4143848092518a2f44a86535c18427c791924145f0e32844bc2950719642ca70940fc5c8711122023245e8e71c63c8a11964188f12511d1b4808cb13d45c45cf31aa0876ed071011cea08b08e12824046a8d206a88a3b45287e418419190d247874a0ab48388fb1da30c82881192a881c43084a17a348830f2544cf1071ce2045c8890452ac30c918cb3761a81b1421864f95113d41423c530db19641c7495129c0fc618a711e6b86b8b914e23c830a514229c619da1562e45e99e2d84f85c8352943cd0512a0873a4528a71c25e8c90a712a508528a71a439ce30bd1424787387398621c7095613e1aa558c317a3cccf1fc3cc918a734467))
(br 177
(k 7 28 0x1868394112f3844389119223a4bca5142344418b308144c85891a2e4ac7d901089a0e21c9e92f4943445099e41436c4388b0a133c9886b08739c829721f6a98af9192024acb38c51361426793132c3ecab1312fe20ca990127657c8591324a1ce979d222621c959aa24a5847d94120263c4a94d2ce414a197f074a9e9883fa2624a8b85e99622c494cf1254ec958528f207f464d535c50ca89011963146a88b0be384829192624ace3)
(k 9 33 0x14246462986478871c64749784f99220e1864cd1729420a8b919246474e112f08f27c670bd1422946584a2e230c709ce102678688e118a2cc65016ca123c30cbd19e6b84bd0120e414679aa27a4ec498ab1da42ca389f0cb4c4a09832b63ec618e316148c95827d0f20a6a8414d523a6b94f0d722e898e712b23a8386599e20e584294d52026d84c4958db1f63150f1ce29e9e8a110f5c476873a025048989194141ce90d511d41c738cf22e23c79ad214e39c83847a2e11e89a4aa79726b9072821c4208630f61364388d12a3445989317a324204e70e145c254cf0812ac53ca50988813143893e0e21d2409da2d28084088b8ab5a47192320a4c46588f2843241289f202134511122be33c738e923a2ac8b9131aa38c610c319e1944f91d24a3c84d8e9216384988a50db29c464d71ce4945fd5911940449d131054ac8e8ac96120e504679011924f856525262384828872468b892cc9162442042049b14a09330c6a8bd202077354a51e4205410a50953550502a9360c2529121da2548705294d25e32c81474342294a98872569783c9d233cac8db1aa504829c217a1aa5292210e1362a9a21e62326a9920d141c6a9c61d2294b905c8932b28395603603534283a3a0d720ed09432ce53c41c351568c83f90634435d0511d38c4ec8294151c2466ba621aa8588e9312326585c893a321726b8b318a478a790712f48c8e8fb39c4745e99e08ea5e838e92629584184f95625c4a9051923445989b44c67041c9f224a791328e32c56474a4632449c6ba022262f51d0d741435d3110b33c4ac4653d1c22e435d4f28e33c30d050e94c4768fb226262658db14f19691841c611964ec288e112a32491a3a878194f312b2a64148119238ce722d51)))))
(k 8 37 0x598c91022664f49b9435447494127649c989070ab4bc2acc509123c80883126166798479c626453811e8c8230761242b87913c6109a0744387112b3b44c81194e11e4694332c4583f0fe18c17a2793624c718832942448293b1322945f0c927c464e10a70d613646cc51da23c2f89f13242cdb0b30c210224ca714a6b8324812842645e893106404a38c90c61ec438e30e744c8393b0cb294708db3442f4659aa196284b08d12024c4a18c51c221ccf08114a2ac48833cab1ac23cb314e0992cc409a20e12948312f0c22242b86321620c9b12523a23a8d88331419e799261aea3879917142464c90bd1ae748a188e90e4cc95a0e1ae6a86a91b38cb9))))
(br 105
(br 141
(k 8 35 0x17630c30c9945c748e3142186478711aa12526a38c9794e5c8539660e929c5f12f32c1ec6a88f1d2178768892f4872d654c9795f12653cb9997276224b397123250ca090524a2ccbf89b2264ac8e895842ca73ccb912f21645c29885996718b2935354475271250a519653976132808d12fc2329f87f51c5543f81fd353a44acbf0b140436c55a822022f8af91e52cb39251c6838508bd1da151264b916242c5984c92b2e22ec4a8d52fc52d1709911e3ec508ed1aac185c9b610e36c5994e2920ca4c8d522e9787d8d5292828bb92728e23cf333c2fcb29071b64d48b91d19e2629786da2626aa3853a323a429d050d5404c7)
(br 201
(k 9 33 0x24a2644f8db13512545c2e9591b62ac5084f9967685398614a4484caca2e25f95b0cb1daa8847876a4a5d88b84fa4a17e27d2f156196509c62a24982fd251421ae2eca392b22e9e93f21e4641372fd2532c265050994d46d89542c63a4e85a4a5fc8b8bf25644c294bb0ed474b295112638c32c8ba8636c4c819652a7ab584088f2542fca18bb14e30c498db46432d3505d0e282823d2f24a49c6d8bf12a68b6221e17e43c9f92742c2f52f0cb51cb28d113226a49d5112621ea1b3a2a20d42a9131020e4b28891b6414b91251422548e99e1a2494b585511e5641c88113631c5589294219e5e9130f236c33cbf0ba1254f48e94a2a24945299d0a636c1945d2ec4947199605b6c49505ca8e9aa0e1962ec32ce318b42c4c8db25e414a88cf5340ba65a020ca24a174768931b648c618328db41c809353424c88c8d091741cb68414dc4944d1252242cd4d17a24a2a8a511706542ca194d26a06b8ca9293527c9199611620e6595606a32c7b0e34c4534988cf2045e4ca8ab1864bc9892a17e82847492859a6a4c9232ca0f45e905112204269310aa5c9621860bf1ae10e318ca4bc6d89f12a1ec459620b2408bd1561321ac9788924e51c3d90f2e415956d0b23c494bb05d17651cc493d4c426e5f89f24e43c838e21251965390717e688264b14044954d13113f13e6b84953742c8e90145c56c9585c91e679e626e24a6b857d370d749c9f8bb8534ad0b0bf4648985f976172a388c89f43c7d8204351062ec8c8cb20a24a4c8b912a5387089a976838ab05fa7a3eca789b19636c8989f1662629390f20e254a38e11562ec8f18117650885861a7a29c47a0224e768539251323b4c73a4494b88811b62544c89b17e594a394130222e44cbb12643c82923216282938e117954441c5d9174041c68b8c32165284c8a53b4d5)
(br 51
(k 9 35 0x2f4a74c50b4f4048350ee3ec2597f0f750ca38811c223431d170a50872169797f2861fcb31b621651c8793523229c9891d22e1fc9f12617a718951230a542c7190f12529cce9471c2658659050ca2545f8db26c29c7b8e328459c5989514223c4f9270712f4ab09297a35c528b308d17ca392721e166978f61562625e9512ca224498db5342f4cf06524a5c8918c72fe4648e9131da1ec8b9860aa8082ace304497a2ac5e51d3dca39651320719a28eaa205514a384b488f284719472ca5245c8bf2da1948c89916d5453d12a28e2e5350f753436ca6a028384d48296d202328bd08245c3d88909a22c6b8350aa254528cb0b311645c6ec994941069299d2021544a8a52da0d465ace24a9886589f25e5b41949920aa689288399e43c5294d0fe4c4c30cb3b4b10b10479ee4dc8397e27c2652f09f49c41cab1260a52fca712532c4a8095250aa5c84f8a51c44650f08f286414cf14345c494bc9191c2504350ad9622f23595f24e33c5e9171862ad1d0a89329a858858ad623c33c9f12a24a528b91b69883f8cf19617c8788f12a27c438db5344f48791d24e15ca389b1252e429c8f1862ac4993129a6881c465143265013cc49c0e6604b126e5f86da8624c8094717f3dc898fb1da17e3dc76a4a1ae43ccb0cb5342952f08b0652c49889f0995443dced0a63ec539492025982c4bf0bf29d070b125430ca107b94a5589a93120a554479720ba639d224a2267b9232a243c9a8e30c342c4a9170f729438c930cf3ec49d010a53b4d5)
(br 231
(k 9 30 0x14e264558ed0f630c5984c851c2e9963288914a564b108e96248c9b92b2b26853d05f90f32cd10f71c44f57105e4a532ca10329625c8ce8ca174b898d0d2164b395514a4c84ca2e344264711123ec76a5e0bf0cb2c42e9272b227c65142675010990e25e8b587120e654978ab1193448092a15627c8089aad62e54111714a9884c4bd1a22ba8c88926a2c461981172524550c317a5c4a09311a21c44f8c7166186558618caa689193d2fe6249d94d26249cb591e0bf1866249e91719e5886189f17e4c88c97a50414a5e89b23c3dcd10d11c4474ab04f93207f30d4d0e2808589720ba9a9e605516630c5d0b586a2987122651c4a89189f28e4bc8999624e8086ecb11942cc618bf10215c809493025c4990e123c14a7b9563ec294ed135284404c70558a7186989727487b85d2b62cc4f87985d13627ca988b1941c86194a2ac30c8f18e1ee5085399e14a5e8918a1162839170bd14a3885882e94e31c448a511e14a4599609a112164bc8e91ee2cc1950b5c4838350a515c8c94914231c5c8cf0e22f42948f4f420e679f618d11e44c988b90a67b8ab34414e528bd27654c689271722cc7d8cf11e7186842c5715ac9191902534418c7190b14e52941264196599232162f45587b93e1c4bf95311e49c0ca27d7117a4c85898633ced4942ce9e861962859d2684c68390b11344a8892822946345d13d2e6674bf85123c3885896733a27c5587111eb29130bf56ca384c97a25e68853a8631c464a088b1a248c638b323a7b8fb07133c3a54d14938c8ba0a1ee25642c7da4a554878991c26348b8e328e5244ac4d95529a50ca49810a63ec87917404226a094930282852a7a16545d711251862ad790c73b4d5)
(br 216
(br 106
(k 6 20 0x11727a24a5090b24643ca51360c34f4bd13d49c369652922543ec5e8ed50444c7d93d414284e104da0aa8826cbb27a808a0905264604b9)
(k 9 36 0x24a3b47d8d10c70a5414a08ed33a4c84f4992fc9a823a7193248c8792b2163b4a09355ac6786898624a5d82cc8291722636c31967194b10368d10e24952f17a2ec530a51a236d310d146414aac83b2840e2b585d1b648c7691a1b64a90109511d3454d03f1c257c369171da5cd2f15625e2cd1331a504449192464ac6b8bb16225ebc86391729e7188f17e1da4f891ab69290b1175ac474475255341c68e93d2824a87b8689c62ac768c728242c6b86d1c442c8e8632564182fc8325e48d3120223a57c36a6a246a486893d2164647189f29a40435c918ab1ee50cd09622f43f9326585249193718e49ce297d09a1c44690f1f644c8b98d216684a093117a1ec265051125646da5e5c85d9170e322c6889921e1ee5f8c31b623a25e929620bd4945302c51d1948c8bd534094cf0cea3a4a84a90f23c4f49b87b11e0e4a08a124e8081ac6592f2be654b585b0c3534a78532ba3288b0b2504448fb18e2545d87b1562853509318b2942c5350a648c678db1f625eac8a111e254a702505891902a4c8d111a328392822046d88f2e5070328ba42c53422c35a325893d09894a4147105929a6883dd1d2864bc9b92b1c249c6190b0ae26c0d65f96235c5589f26449c2646533c2ac06e9e8359621b4d086311e344c090b17a504992b25c81968b9274f4165790651861fc688bd17e3582e9ae1ee5c82ca464c42948f0a5162858ac99e928678d729a23c458bb24e29c859412620ca6184a9568082ec5d20e2ad353cc18620e23232c654d4565250c348c5ac499351028288292529c69c4c82d2324dc398ab1963cc92a1624e4a88992724a979623ec49ced058a0a32c479711c214cad90b1f629c4aa1e0ca48d810654c429c49c8f1ee2865d92f08f41c3889e87ba6a4c9650bf14e5884c9961767d8919da528c717126a50842d35404e9))
(k 9 30 0xbd23a1942ccd10d1294478ed061a9a3453111950433a7994d1f62c50514e0f323a53845996262618fb29a1543894117a414c48ed1742544c47689532ca107120e3b53d0f322e4f49b8ab0e249ca08fb11e344768c717e2cc53a020f329c618fb17615c116659623b53515d33a5c812824d2f2c448d5324e838a529e44ccd8b32aa3ecc2a3a45c1535451d50c295a10d20cf194e117a1c6688a896531a49c8b9551f660491a0a20aa0819442c25544c68a99621a42c50519e38c9aa320ca2f219491962505c512f5c412f3458938a33c8397934220a588589c25c53d0858ca345011350b119e32a9a0ab4d4859011162fc318710b21740d86912e2044791d10f2cc638979a238c544bd27a1fccb0529962f4a69da4c85592f21614e3dd170a523c7d8530ab1c4294259530da284ed08b94a5f8134a50bf224d10d106a162d0a7a142294c30a133c1310fc3f9072be4f4348590655240ca769a2658658ba14c5f87113d2844f8cf234216479072f42f45d9310be42c718c70b32f2558d70ab5045f89f18633cb884a2f22c45e8712e4134b88294d72622627b9430a522c4f962156a08559a20ba678558b12f4f34941623dc7324e4c4b89471da4049e86d06196224c8090704ca6a4c4bf1163ec650bf494194528ed17e6587d8aa1963ec9505d0d25d81512fc9a9623845385d0fe4c8951f651c5da0a0a71969890213f5441a97218627c195350b1414768db20e154318950b114e30c4a95f2b241c4f8e12048786914c2944f8952ac46492852a623886190717e2ec9e851202478c705d14a2ac4a9427482653514a3ec44c9b1514148b93d1352e4294c0a4a15663849c9f2ca544bd0c33b4224558928fe2e471893284d5))))))
(br 99
(br 123
(k 8 30 0x2954126e624859431da4cc9d96b22645c97823ca515641c232529170a627c41abe14a6882aca53b4282af91727658cb88cf13e2fc55a161da32c9b0d120426cb90ab1724ca4a196a38ce832ca5172928d14c4035294b888f13235d252ca2be9e89b13d1025c9471c214a9891d1943b464a9a14a4f49b88ba5e26c988a128e535011372262cc2994f10251c2653321648c988ed29a4bc64a6a0ca4f4b89012324d4708c93a4294b894f13e41c8b8e10a64f46889b266264508bd28e404d513d1aa828a08a5216448ed2f223cbf8cf2924652528e24c36d010a62e25392f0712162853108f26c404e112547429c9897f1da5aca391d22614d350b3324a68709d22f21c2b29472025244d88d1013549908711a5c88e8cf28223c8c97a14a174b297f30214ab893529251c4d8a39724749894d1d2328b89654151b)
(k 9 33 0x17a509071c2594294d50b494a154cea021dac08709174648e85e94d1429890505d202748829922622f48391a13629c509a205547433c57d3d494295350e13a44c8d71aa928e3186524c496d1c24ec8590f1ce45cab88bb2e4dcd097928e5957110113217519097a0253459a8210b4948e919282648b909923241c769413425e8768e90cb494679174c43a4978611328288c88c99651c6d897a6a26e898709d224676865a0224a1965fa6214a3ec57d254742951705514126cd08e114e8382652533c5950512322634470891a0a4dc809aa2188591727a51c8996521e68432d191c21aa828b89d224a838a093d232808748bd29a9885097120a4946594d4746758c404b88d12d62cc20e9b92f28614141d3b1014f432d350710c4345892e2b18528aa41458c6890b2f233cc089e97292897a9a4c418ce90a723c6511709195f2fca5859cbf19252cb1a169289314e24a67852ce347449479052a629787188d44c474db0918cb4c47095f1aac1858d0b20e9a88993751c23c648539075e4708cf1a22ac59899464464929d211e2aa4c8d5414504a396723a384b893115626c8294d1d233c0ca4c9723242f4d559414f4bc47a623a42e8992d221c6c54128e35433d711b60ba8e8389a2768688594d399d504a783291232c60c390cb5a42ace11273543c9812942ec5f89916630c4d8930eca69311421aa2a8e94051b))
(br 93
(br 141
(k 9 29 0x749410b32fc1ed4d0e20e226c50d353545e8839f61c62c52512522e0d85f8bd14c25ea795b17a354828db1d24644597728e49cb99e61160b1174bf256254b39173243bab606c978fb28e3b44ac9708e284a68bd1b620e3d83d9560f6718a69c27382026aa2e17e799073442c4989352b6294198e108e2ac919052561fc7481fc510f6738f31053542c48730c41c23a8b88b11712cbf1071fc748a111e3845991332c4943f89312e2f450c7b17e21c2fc989131ce4bcb102e97e32cb30a11626d8a69174141c4b914f3cc254d533c1b64c4b994723a4ad4f2fe1068b85308f63c5c8d10db28421d2f1af24c20c9b098a9a4648391d1da4049593505d36c389251d210e658a19aa4b86a8872b6918479562821e69291324e2e44d88311e41c24c8b09b35459c6a9311e658c408459d2558829a232cbf0e90bf57c979ce2fa11e2ac5091624ab59350c9504768b90ca1668b9051a2354cf3dc3dc3f86599236c93853276464828174a51364c4e91272843a4c30e941c5588f172344a7)
(br 171
(k 9 30 0x5f9d210e27c769961963cc5d14e23232cd70651a2708a39012623883897242c1969299e1e68b86b8f61e64946baa638c2948090b1c26a89e8748e20ca2992514332c45ccf0712e42fd531a71ec7184f935354430f31231d24041c4b941c739171c61c26a91622e3a4ab08f1aa17c3b8830431aa6b86b99e186738618a63247194317a2cc978bf29e20e658658d550441c478d514a194718bd16614a6b8e728645845861a0e504f30e91aa7d86a9311071c4a093d2264748c97216641cd105d1e62e4a7544225071071e42b86b15642c4094a2f4648e328620c5f92f1960e27686a9072865c87688c972478478478c20c22e88d20a38461893106588c090119638c469351da384a10cb1ae2fc35cc319e4bc1967693e2c45588306c1945094e1867982ad25232204658a71c224ca69a217e36c2c4c32161965e9411a22e4798a714c24a658a19e624a6a9311d248c8289191e2029a8478b1192162748a51968c88ba162185f91728628695905246234544d52be384808e711941c85874a6a17e2046d8cf1ce15c508b947450cf322d3f08588d17e3b42987b19e658f312a344c4832cb120e3b4a08e7216a68c90b1102748bd1422e414a598ed19e284648bd1a227c7105f9e63b45092521629c978e92ac4bce312b38450c85892a322f44a9011b63848f20a0a5494a092320241476846a263845c8d1354f7)
(br 201
(k 9 27 0xe905f87f3a4810cf0d71fccb22e0ba0ca74a0e0ba5443504315c0aa329071e65c84b89f11250c318b32942e89511a22e658ca33c4d8d11922f4508e20f31c4839561967181fca18a1a2651c218e12a2b192b26648c41d353541fc7d9232324799f21e12f49420e7da2e4749188393e1da354cf12514c44ce31b60c63b4418fb32c1ae479d219e0d87492339c1d2839e60c2354658e913e1744d97e20e2668789a9aa4948e8478fb48c474ed1412464952f0db1f64949f1c60e24946a90129a2348589f1c28b8878360773547085d23a6784f84fa0e13e4b8d719e2f44d8a11c66588b8308cf4947495113e5f8174ed162738478e929a494f31540aa464ab0899072ad252da384a690f28614c6589b34419423d2529d3f0069963ec41cc308f35c354cf16629e41c53125284294a709712529ce30a72fc3a4799ce18613e6a8f31f629c7691d43c1e63a4c319629c650e311e24aa69071aa6899f04788ca0e618d70c314ca189b0c332458829a5e06c6783b49f14226c8c8d732c45ce303f39c5f8d10cb1d211a9294e1d279a7e3c83ec6d88288f33c798e913639c708c32264c4494d721619e39ca3a563f88b8cf21617e4f50727636c828e926a35c32d310cb29c57c8591923c3ed231ce24a45cf34fc8b)
(br 6
(br 123
(k 7 20 0x20e16238d2506106e658a71da504234d10a12ac0aa8397a1561288c91d1563b48387111629c6519233a2be9282fa324c42b9891252ac5f89f2943b5350988469969292314e624a682e9b633c4a9411a21c4174c917a7983ccb11ce33c43923156284388151da134b90810ca24a5c8a114a3b4e90d122e829561dc468790f622c22cbf17a33c22c9f11e2045c8531363b423cd109b2029e8afa8e28642ca092b414d5)
(br 69
(k 8 22 0x9f055a0e679471b644c5385f9ae14e33c8391e17e749051050ab3a4e7113135246838bf11323c538839ae24a2ad4d0f34c4738839d21d2958838e31ae658fe839566a8e90c63849589b16629c3887498617a6b87b1251ae238839c61d29185592322e7d86784da4645cf312539c544b98fb50d270a691e41c658c925648c5348114a1629a91d0e92e4545051352f245c9e90b3550f0b112523c4a8a1a1629c52815ca5194162749721f67183443521c32cc90d713e27a8293535413e4786513635c710e939c36c2fcd510e4c47490b1c25dc348e714e3cc318812ad3f)
(k 9 29 0x1071aa2f4a38cb13635c5885f94a20e4f8619d219e7683694e23241ce70cb23253caa8809aa414b98fb24657ca98768fb20a30ce9156172172748839172044f87b0d732c6789a9173543ecab0cb38c9758ccf823c4d8c230c7689f1ce41c499350d23ec538710cb324688a109f2943cd0508f2e43b4528709862846490b1727485e8bf14a2346792f07e5588c8f326a3a42e90e20e49c8b9011021a23b8a50a535c679aa9f861861a0e32ca78e31f62e46a86a99223a7683b4cb33c534bd0ed2da6848090523a14ce710f18614c739073cc5f852a823441c46a85fa5e29241d252ce21c2026a9ae0d427c5312532c30c6a971202348839d20d238c97a8e2922947d88715627c5f0e939c19234a9a0e914c3887f0d20e41a8a515620e658e329a2683541512a344a98b109a2accf0ab1aa5eac6196509b63cc7087711a33c5f82998624c439410ae45c7187494d20a5242d88712a478fb08132414c829aa1aa3483b8691e638c3286b17e2541a94a1862e4710d52f45347494222e35412d331c627c7d9961d23544c48f3b4354d107108f1268392f14227c768fb1251aa6788ca461da748e11ce55a7e2a8768f320e2fc658fb06a254748710a89026485449f17e6a81dcc31aa3eca50cb2cc22464a4a17e354389a211e2f4a108f04a538354cf23a4649192505f1966b89297e24a3cd1714e18614c588a114a0d45384a24a3546d0971ec194e710709b354e307f1c5630449865948e8e317e4c49e9012864bc6589b08f3b438ca70a718650823ca114c1313b46520a5884c4c33cc354a6871126284d14fc79)))
(br 123
(k 7 28 0x409962e4b5962464498db1da29c9e8710a73449886d94239ca08c91252f43450145c458d714e17c8989f17e24c739532a236c80865a3a42c2b8a1a7649c988ab1c252883847a4a918528cb4d41c42945d08e14c3d85912a4c468857156504648bd1252e44ec8f1314049a9e627614e6b8c91721c49e901262384769d229a828468a088f49c41d2512542c709230952048b8d1136414d5)
(k 9 23 0x41c6a90526a324588ed1e61867486b9f62941da749ce1d25382f5271e635c3a4e716341c49c58d0753414a74a0a04d41d250ab1ae6a85f8d545c2c47386a956294798b313e29dab0dcde84f0899d21d24a858a0e234a68bd125174108a08c324a7985c8a51ec4048f08f1e682879a2e2166a92e67c23ca0847a4a3b47d87120a0ba508658e92941c45e9561625248e9051f6504988e12042ac91865136688294cb29c2161c4798ba648298712e44144f89b22e4f426d253553f05d12a204528e324a1f641c478bd24a59c5f8d711a14c9e892936344d508f2c423c0d5051347686a856cfb27c988ed0d53442b8a116629c5884a1e60a6838a70c33a4658d11947912511744c9195930622e8e9052e621ec78ac92b1252569e879a4624a8982bb06415b71231ae6d8a193d57c38c8b8a1a0abb8194e939c474929232b62b66b9312a624a73883a5623c3cc6588f1723550f67c49432838923344a68c908d2c45e87194a4143847d9aa2becd84a8a546454c748879e6a1a4e4f8d11621aa4d88316611e5e883a3a4ac3b8bf1c63ec41c6a99e1c665841d3525653c6788f20a4c5c307494a6b85c94e29a41ce75441067485cd4f1128384393e26a7d93123a4ac4952308f29c354928e32fc194e713b3cc17e678fb50c45c9193d1d24ac839131ae6585288f20a14a6a882a3a464194b943dab13d1aa3a48594313e1026b8cf2024ec828e72624d45dd2b58c3445889a99612a478f309b0951c46517a0a68282e8e31e641ca51412264944f5171c248c8590f19e5e4d54fc8b))))))
(k 9 30 0x474a50ab3cc494b312a0ae5e94d1c639c6d8d713633c6a85e942071354b90988c27489f0498ba538558b91aa838598d5196344a69131d239c718710b950432ced14c09b2ac611ae3d83cc5c93f2764748993120e2952522e3243d92f1ce2ac718ed1b633cb10539622845e8d10b91a28c8a529a1c683853a021c42fce90b944c465051253b46d91e1da1e66791d0ba1b45acbf0d724c8084194a24a7187b15636c658be8a51da24c5f97a1e62fc85a0a0812fd350cb1722f4d52641ce648930b133c5590122e3b4838e31aa26c14c6a9960ab184a514216615c5585512a132828cf172354bd0b136c0ca928ac9724ec4990514a3546782a93e38c658a72fc2cc5f93b1aa14e4d89913132c5086312644c3d879a0e38c678db3440d0b116627c3d94120e2f46883088d3421ec6883097a928688e21929a84a94208ea4a659da1624c9961ec408772766245e85d1a2264499311922847484994e156769270bf35c2fce31ce27c6d8b12941029283cd19264768c917a23cb90688933cc9885d14e53425679a3a504a791741414a5f9011172f45c9aad88598cf0b92fc4189b1aa1543d84c93e38c5091712a29c2fcc91b61aa6586494a1325588585897e294558799921565e88b9aa23471855a0e17a3d89b0c929c6d8528d51422fc5e99630811a558bd32c6a8db3b424c3cc67ab251c8292f20e1ec494cb12a0caa68d52024c46d9a23382f46883997e26c8b9e617e4991311e18c438cf0cf2acaa9070f61a2658929d219e6a82fc992822ac45d711a21d26a9250722c4a50cf2842fc6594e11e2045e85d1a21e42f92f0f620c538b117224c2f4b33b40765f8cb28e718928bd08f2ace70b136d1b)))))
(br 105
(br 198
(k 8 23 0x93a622626b8b299e2627b98520e35455498a462463cc25d072aa44c588b914a9e89e9555243a8b28d88408fe2cc5789f12a4284cb6a32c2654d1625f441d951d28c849ca72461c46791329a2c52f0658a5594aa9851a22646a8753b42762652f2ce2e46b9014bca99011f64648d949196538c30d751c4bd5d12b41c6152719e28255452aca2aabe8be9da27a06aaa8e91f63b4d513d2c42154d4444c42559528e8e84788e932464a69471b133c798939d217e7b87b9aa35d05)
(br 174
(k 8 25 0x17b2229391b1e651c49d2f2e69a88f0992ac14e9ea0e362718899232e43894d04dd195ec22293947674a68e929e4ec8d99159416627c9f91329e42d191964bc8505f8d7196d894d4c44448c9312366785f8d8aca5e851caca322769195f28253d850f317e2f683941312534979a217a215010b323617a5d897ae258ca69471ae82891aaa28e49c9190120a6a84f53513527a9388f0b96145e8ed0a52ca888889aa3ec3550116514a6884dd2f44c294749135542ca8ca921723a4a6a624150f)
(br 135
(k 7 25 0x5ea56429430814bcbe8e129e5b44a87da6a44c938b693d1b45981b5275cc2146b0069374d4b113d53426e50c6d5244d4529654746882959525629ab2a321073361d43f8cf2644d47b0e25644983d30a2aaa188f1e6464d88e92da354b90a9a6a25e6a9852024649d92311e664a693751c26a9b94d4c447505)
(br 234
(k 9 29 0x2364dca1985292654769012da4c48e93d2aa196194988ed23a5b4b28f3232236828da1c42ec4651b2146c48f0b11072148c88b1f65049e9c653446ca695527a5ec7b8a19164dc71898a5e236294ed2f448c6c48ca36554414e31da534808528753622c51d0a523c2fc329024c84151b30a29c2fd3720e5544bd7b0e32cc4dcf73442145552f2fa474294e30594d448d1b08549c678588c31945fa2223614a9a88591e4447d9aa165292464be93119ed88594a51f68e9b50e12a629ce891d1c64444d9012625042c48e9312bc429191b4b694d27a141594a68bf25e3ec8893d2f43ccd11660d11ae428bf2a62c4708a561444432ce35543a41ec46c991e6d897b0e25346aa0a1288c9350d7444829071c226e30c6a8ed2769187ba262be8e8978bd1aa678979a219e8d89b29e4dc7188f2862148c858a0a404b693d33a3695530a3542f46a92a196528ca91333a38ca796d23a50c8c90129a614aaa0e20e4bc528bf312688b30a51054648093d29c126589aeb4b861da4445951d27a1d23dd0505e90ac2824c3d4d43a49f08f2226a8988d533cab09785f9d2444988889e61ec6d0a223c5e9190e25b4a189aaca24cc28853621c617a97943222286678a1a0e3dd1d135354b9)
(k 9 30 0x7191919e2e89191d27a554990994147489e9aa1aa888b918b18b48c9b8e923241441ce31652e44f4d50cb1661c4418b94459310530a1624ad3514f35441c54d351aa9e96709a94a9b93111935c4c4b919530a6885e8a55b4344ed6c4414bf99b28e414ce8f3222939132461aa30ca39811e64ed1b13e2ac2c8d74d4a084caca27a5e89193540427a829a227a38c9b8cb20e1d48899d2ca8c85e89f14e2c4659072564dc409492020d4328752225946aada1569889a841c88919256654a18d63b4a78fb25e3dc71b6223682859099344595892620cf1eed88e22551d09a9aaaa82641d95917630c558cf2ca1953506550c344f327a48c6a88f2824448c97212a19e2e41d258a262542e833cb9445351da1c4478d10b9554254e317a2aa6a8a78d72622f4b696528e554768d12461aa7ba1619d5951906aa5e33d055ec6d29a1ee256538e32223b48d91d052a4eb289392a1062cc99143236688445274dc414978f75342649f1b117a6a8344bb23a838988d532c4dc5e9ae17a254598ab33c4bc8e9075542628e91327a6147d9411d24446a8f71a25c89b91113155480852a3a3ec3dd4d1da4142bd2f19e20a4bcd511325e41cd15ec85)))))
(br 93
(br 141
(br 198
(k 8 30 0x1232fd2f11e38c1d8ab2a63cd311553a45547ba0233c2da9895f75447c659572be3a4aa8e3222b29070bf4ac4bca9a260cf4c474a9e2221d5491c232a8e82553153466d4705fa624453b088aaae88aa89332a104938b13623a4839692be3ec95947282444b915529e54cc89732be764be90724e5b4d88ad28e3a4a6941222da849d112ee55cb395b23e324b192329e384a48b96142149894929a5f409549cb3a9aca96d46447c2da8991f2aa4ec52a8256cc4a0a0db47c978a51723a4a48352ce4ecd5)
(k 9 42 0x30a50c479052025dcb689b23e23e4bc6a95d15a41d412760c2528b915d26a709491732da6d4ae9654c420c5310730c7d88f93129c33d111072be8e8e71052fc4d41948f95a44c469114d49594125e59cb893b21650cb2858a921d46d08b0d4a784aa621f6c48da9053240c2368e22f4644b914a344474a090b3aa294389315b41314d4858da3cc8f9712ce23c3a98914a286b2b2a09318615c478b92da3696528653ce919506d5945696d14a7684d44d51f1b4ca8d129e5b4769673544d585036aca0da8ea0224627e36a3253439c5f94f19e47c9794327657c295110ea534a4941063464b898513f414414d520e1aa80abad889893b23a2fd5510703edd541c5509330a9587695553c24ce911d2146a89a876aaa354a48d14bc29e97aee12f555671111134d44051d2ce595271271554048f1552da5247195b1aa8289a847501214a711150c50c768c330a7384749a8aa53ca08a72fc0d555511172384838bf0bba7632a9385d155594d38cb0d53853528640424cb596529e30c769273621ac80a3a3683ec658c8ad629c618e14d48099d286534a78852da8f85f8829a28cad21114d4aa8b915a734554711a23b4ca8d5282276c289aa161732aaea9712d22aab693b19b534be8b59c244c4d4aaa3a2aaa197911f2944d46120a23e41cc311d40433d1111153c3ed851353544049a9055041028e9a22a8888a1a3a4d48f96d20a4c470aca155404988d130a2828291117230c36c6198517a7390a0fe23a4293524e444a70989494d48297930a5b44d50b6c4474154988f714e2fd350ad1c45e8648722341c5111a25e43dc5f88155424c75071214234768b150c3dce11552da645050ad404384569aa1115549a8e15044d50b1b46f47496b2f21c48892b10a2e49894f46557))
(br 113
(k 7 16 0x29c738579b623c2bc528429728885e93e55c4bd1f14128644cf711146450c0feaa8a74bc8293f3249faca2869d8fb28229a9992f2ba202aa8aaa7a2661b693b0a15536c8094a15632a0e15e13f25e83a4e5347092b23e6a81c54111149c8f851a3a464bf0a720e3dccb)
(br 106
(k 9 35 0x2826747b85d14a2be9192b076aba20e61ace5e43b4ae9d21d297806afa2162f4da85e95749c0c50f316294bc8529d24bcea8189da62430c91afa6045506124e6b9a50da15d49d6507ba46aa89795947c062878d720e60435d1f4cc4f4c6a9a23e838d715e2b4558b9a4e58c7094727627691883ab660cc30d8ab22b52b13d3dc3dc87aaa20ea7828c9517c4184a97e32c21e938f313e2acbc92322c574350ae86b9072e68f95530c49cbf29e3dc418cb3a41866ba1627a1ae7489510636c6586195e9985cd4d1e6604bc9832c64ec858d727a3844acb914c266a7927256978939da9a822c9a96726632abe92b1725e53d3164bcb294313547d4911f0a323e5349e847c9f33aac9632a633c6b9811c29a89aa4626cfb1271ae27a5790723e14c35c950d13dc4f52b15938443cfb29a5248509e92f36aa7867a862464d89e8c2594ad8cb2aa29e958a50fb1163a46d8aea6633cb19ae28e35cc312f1863ed350839da0d43b8d71161845f8aeab61d29a92b49c30c4f4d708336c9998325e9da220224d115a235270d13845f8ab47c47c87a5e25eaa8e912f48c2b4a093b2ba2bca19ae12a4f8a193627aad899a9227a458709f632505)
(br 169
(k 8 28 0x4a88317e26c738d71163b4618fb4c45892f0fe384578af91644c768c32463ec30c9b1191c4748d717e4784094e2ca808384f350430d1d08b2b635c33c7093b11f49d430814cc7d86d9d21021d8739262768784796528289823c651ceae813647a0a97842898a5e9188992325e7684097e2622a84387b4041b682b0a14e8e95a12725e1d48f44449c8f9732623cc5f95925e9a8106a19110c615ca72261ec9786118628c7694a1e6504689330bf33c2bcc31da1d27d85fa2205698921c85a3e4ec2fd112ce538829ce558798a710215c4194124644c4d8a69411da1569a9464743452f30a3ec8899202fd2f18622c7995a9a9430f60f4689192821c43a88f0e92468889a8ad2bc465850716341e6b28cf0c23443188111a1d4b38fb2ae21c978e92144456d11f21e4749789b23244cb3843286444578754f447c458fb2fa2343a92f282226888d12865b48c8aa0aa344ed1653dcb9)
(k 9 25 0x6792a3dced2b444c8b0c230c5391f06a2fc2fcb10ca11d2b488a0e1f697823e6d86b14648cad0ad3ec2b5110c2022d012b58b26261a6a0fe20c5f8a72621da214713244d4518851d413541c8c91d11e186988850ea3248594926618688b1610a5eaca0a74d4618652fa4fc9193311226a2a87514623c308b117a79864856a9a10a79a0a0da0f4ae81e8ca28c2a8931e62fc3ed053440569ee53b163b44191114622c6194a25e3ec62cc30c218c4f8b110719429cf70c339c5f9d215744cb292308e294798e910a39c418f627a0a2438cf24c30cf30ad4bc2b4711bd62430d9d15d25688843c8b0c25f830ce956464d8507da2228c754d4c691911150c4d48c9672864ad6503887b90a3449aaca8e874874b36504ce9b131a23cc29113b44756d15f18332a97aaa26a3cc2ace907a4744298d2666c4479430711d531087135444559570ad33cd288f2ca6c44d4e90e919433d432be5644d4f306ba4644cbb96d24e3cca38e92ca1947bb0a0855742aa32be88e844565256474852aa4bc575311110ea7685747524e23a8390f22642caf93f27a504978ca282d88aa9d20768e21946783910218c46ab22b46b849ca71621167497e08d1951d0650d710b2fcad1442fd110c32ba0ca8f90b23a4983362a8af1c4751bd6153562cb9)))))
(br 81
(br 66
(k 9 30 0xe32ca30c9b89f1563a4888751121c6529070c30c32acc908120a132b28a20cf21661a1e0c333cad14323eaa8445591566d8569ae0ab154cb0658aa35c688bd21e1d82ab0a20e38c2f887156498a994e0c220a678a72cc3cc4c8bd0ea2cc7390b27a43c7492f222614719720a21acc28979663cc3a8db186332768d70bd33c264a719b2b42ac8c9921564985553330a5c95e1961c6286b298522232c4b9572f41d90721e47c538f30a511e2bc4c8fb0761dc539231e632c3a9661cc4dc47aa61da17a5795611d38d5511d36c328d740410133cbd2225248c888992264598f31194147091d0e720a47c649f6166ab823ccf25c33cab0af36c39cb914e262614cb0cb21647c0e4a730c474808c341d1b0e71c626665865a3a1965689f0b33b42628d99e0ab3255311d2e439ca70a71726b849cd119e55432c7389f19e3b5330614749d8e12f4294b29051c227ca6932362674a68cb1ae2e4aa8c91daa09ee27a33c5c8f71a24045e8e31c232cd5)
(br 174
(k 9 26 0x798e714e0f3295190a52021d5432aa14e828cb05ca328389aa5e19e4bc9aa2225e9d867a1626e9189a9c29ba6a7391f18624ca190123257c4d88728e41ca08738cf44c8898520a3851b11f17e23cd709aa3e444d513d20242c9d8a1aa631a3cca692328641d3730a25e88955074a7a39cbe9494142fe8f90b3aa50c7397d2be5b48993119e8c84bc88a6a614a189ba322ca769722264c43cd2329a2ac4bd1110723e39c9195f2fa33d1913b11f2229a8bd0ea5c898aaabd852889a32226888b920a384e304693d2da17e85a3e6ab0e18b47c29418a3223e51c558e7414a4889a7a23e8388fada0ea8088c91f26a2aca18e74c454d111312ee26c82a5e55432ce308f87111e2f4a19190c4978bf1325c897a7626a70847c97a6e51c70a1619e41430c8997e4048c89894e276838e146c0a54d51f354971ae2b4598bd1968f88f9622ac7689ba0e132539112fa0ab23c3a9ce26297847c7514e5f85c8d72464ec70b0a33c4bc5f8cf38c4bc35d192268285894a19e1728f9aa2621e68fa160cf4d45349ba622948096720e20e8c889a3e19ebb8679c23551b19c0d68f91b0d160c9d8db1013ec978739da202ad8e33362be4649a87da3ea38ad95f25e2cca38f31b6858a48e927a444a70651aa3cca3859a6a4146b99e11f17e9a8589e650c27d311da33c719111655243cd4113727a1aa9a8b3404504528ad2226d4be8b12462e44153d20238d196c447c35d7f25e41c4bce719e38c33cd512f444525472029988f8bf1623244094d2622165288d8d5414355490e91322b41da321aa71888972c6a4e26a22649cac94317a655530f320e51c5654310b23cc49671375356511f48c6c5851d21968089385fad650cd50d55b44d53b0d5554978aa8f31aa614589431d226c5e97227a1d26a92f1f6465110b1384a48b294d27648c1952f4c42d6bf95529235cbe8e1226534a192f4150f)
(br 54
(k 9 26 0x1ecad17e3b450c5e88595a4c44aaaa1cc594ab102101554bc9b111e54c558ed23a3a82a8e324e474859721724c4469d22c42e4990678bf49c8889b26e1548594127a3a48088d1ae32c6506baaa6a83889887da36658649ae4ec308d508b1aa5f85f9e61165586592750432d330632164c8589da1b61ec558751e642c319071da2fcb91970e92c4404bf39c2ace12fc738570c257c5786314e0ca47cb12b2404748ed13e0e62e8564e917e64887810a3e2bc8891b0c242c769553541ae4a9c20748aa648e20d62c4990b90823a9861791c21ac858632b4388c90c222c194309622647699e9a8474952ca2ac18c9910f3b4478329720aa2ad0126e2aa2e53d07191d202aa8ba5046a9a21a22e43a8bd10e324bc8553622b49ea321d227c2e8710733245f89b97a0626786185697a47847943126554329a224e35c8e8e92642465f8db19233c749352924751b0bd15330c2d13510b46d890991861d44a8fb16227c679131122b44795613233c8113123a44ce30bd09ea3a688a70e35044385fa9242c9a8c924e3840c668a62286324fb1629787d95535505)
(br 198
(k 9 34 0x2b95717589342988310b2744be8870ee0d4448998d120246c4c5551c4074ad1320b2ca985195162a684a82a20a2940825ea36344ca97d29a3240d4ad50417e568a229a414a09022e410426c8d14a27a2e94d1026a8aa90523e55c798991d241c709991aa2aa80aca362254a6a3227a35549020a6257c4f8310a22f4468a53b42942346190711646cb297e27c678b932a8e812641c44a3a26e7b8b1216384a50838e1294e30bd4bc8d8ad09f23a7694d1596145354129211d59519038b62073534ad0b24bc1e6a68c22a6c489eaae14a7485f8d12642ad1914d132718a692f2d68d82b4bf18651c798751ae2f44ca828289d905282404709495542f44a84a8c22943ec3247b174419490ea6a88e9721281c4aa8d5116528810ea2c4539650c33b46790b17249c16652a3a23c0ce5f90b15e35c5923226ca6a220568e33b24ccc294d744458a72624f4588510711842b43931217a6885f9021024c8751d2828664568e90ea828b1202654350ad5544dc458ab23a3362243a8ab30a262678bf2025248ea36236ab85f8f74bc5950711d20a6483d9c63a49505f8f742c8e8e91c61328294a15a20a8d8aaa023a4e111f1910774052710615e46ce13541cc588e314e644bd85f93e35c028f71124649e83520e0c47484715a5c87a27a27a4459509781aced2b53132a36a8888706b57c618e91ae3855510215a444b90bd0a54447510154c3a4ab08890b4044f4e908e3ec8f91b3542aa888d513e57c6791f2fec289e88d927355051054742168093153446cc48cb1c21c4ab87710241c978a6a822247491d254344998c323aa48a698546455)
(br 42
(k 9 34 0x71861a168891313d6147b91f19e35ca49331f62c442cc92fa20233c658652b23ec998559629a8e126230a30c998531f62f4be93176425438a0a14a20224c8d9862c4e91331c65543295320a8e82c5351123dc719192265c8554bd1966141c8a51622aa618ab0ca33cad0f730a464389010625b4da9952aa688404c31962e4408c912f32a48d112fa6044f50511146c5e9aa12a4445b4d53b44d44c442c8f8f719e44c988531073b5351c623cad19201524d4d0528b939a50c408ab29a4c589162654108ea23a8087092a17e2bc8e97a155196534679012b461871102184bc8650ea6d56d25e56901226734299b50c23b4a982123a50c1a8570ba204478e326232a4a8754f4ec85883897a8282fd351c215c168ed11e5b46594d0ca3244a8a5262414e90ad1622fc408c90ca1d4a190112a4154913d29a14a74a320d724e6b4be8cf4d4828d6a920c31da9aa9a5b45e9953542f58507baaa2248082b55538c938ab27a12aca86530a4649b8b9171354d10bd27a5349a8c920e42c899190e2254aaa8222625e9393d12748c2f45d1353ec35c9523213ea684fa3a26a658a6b0a17e39c8390f1aeaaa22ea88f8e911e0ba2162c4be96d13547c8c94a2f4444a692a33c3a89330c2948130a4c424624cb11022cc478c917a7d89a8c30ea5342b55317a8e85888111e29888aaa195474939130e2614a690b23219e888a538c2b4658e31661965295517a7682c4e91e627c4d5111123dc7197d0e2324b68889da2f4a19192e43a4388c341419e569530e20ba82856955474449191024dc5c9a20e94d4a191f355a5)
(br 210
(k 9 27 0x3888b1d4ab0c9254688590ba15a294730ab26e1a91906317a2c40e83113d2947695506a2ac8f14d15a2322e8888ea1c82c8679c21d48109e92a27a709c60bf1ac5799d01a6247489910e1dc3d87317a23c558311121642547111c13711e54c6323a3ec4998650c4c8d1031a6e658951662fc718711944d4679aa10f0c46589328647c438b312e54c6d89f17e38c29ca68ed1a21d43903935470a160a749c4c9331c61a24a87115332422cab1c22f43a8659da1991747094a11354c6b8cb18c33cd53dc0723a8ed2623ccc28e915a2f46a972187194b108e4bc8f8cb1d20e25f8b31c29a81a9922342e8ad17a18606330cab0e132c4594a2a62f42b42e8bd30c45a9a17e1325c8a729a2f45696d61411f54d1d29a614538b919e688618ab0ba29c3dc5911a1d42988b0ab26430cbd4145f41d4b93ec2ac1165598629c68865254232688ad0ca232588fb08916217c9789f0ea4445786194a29a6581c4a54d4344b29312225fb622222c44d4bf28e52456865262464b68d15e4264bd0990e2444b94dc2fc5c8d123a2b4658c9262aa88283668ea0a29c2389b1c29793725655c8c90b24e614b2833cd11164ac9390b1323ec5ca8623a839550af17232caa8bf4c45249509944427c658b1194e30328b917e22c4ca6a3dc32d0b2da1d4a68d120a38c679aa2564749a89f0b338c33d310cb4bc578329725544ecd53b425)
(k 8 21 0x22388623a44a8458ea17a2b8a50b10ea1a2388a523c50c8108f0628c8538558e20e8528751167081c48b38c32c1072b4528d118c311662fc0e8e3194554175051961051c2554ad26e2f43126a38c4c8e911c43c3a8bd23e50430d1117e6a80294326a2248c8ab1da0546a8750e41d4aa8d5072464b913713d1c4708470714140883895a3328c88887123c35cf30a53a424cb9063354af0e11651c4b39771aa5b48293b10750c4d4caa6220a9b8a3aaa26a8589a93147c1ce9da328d89a9551da4f4808e10d55044151f17a4642645ea3a0d11c4505352f242c708ad674f7)))))))
(br 174
(k 0 0 0x0)
(br 87
(br 66
(k 8 32 0x658db17a8e88d1b65644f91f14a264479c64dd99155504a485e8a54f4505850ad4641c64f4bd4142aa718db14159432d1d27ab588c9d241c32c7695625e888da91d222648598cb3cc2225691b1e636c4cd1d13223c768a754c4dcd70ab0c94dc44856a9a14e8d89328e1c2aa9111653b44cd1d30c1c69787197a5344bcdb0e354c748f30cb2ac1965599213217a738ae35c3b4479860ce24c718b329c12a5ea2219649d855f42b4538c31323448791f1e641ca08444bd15c614c933c22246c9b97929248ca08e91eeaa9312322ac7984f4d7614538db031aca6788e9925646897219e38c838cb236594415551da04147cc3292444748c90972e4d5)
(br 54
(k 8 24 0x31a5e4989371da11a4448e8bd15a2223aaaa32aa981d48eaaa5c88ea3212a5585585f9110cf264b90b146c2ac538ed32c46cc304f9d21c4ac85caf61da998931562d2c488d8ea17287931035674c90b10e915c558d72621c461b622fa41c950a717e4f47b933202264ad4d434456867b2a2f45c9c60cf5f466d4717e4d4b591924624c648978cf2aa49c7b92314e30c5051f29223e9b93505a624748b107b3251b2b205a30c649e608f3cc64956828dea3e56470a6a12a6196715a2f44d88f2fa35c998b91353b4404cb11f5b4404e30c32d6828618e3524444751791863b4cf105344d5)
(br 42
(k 9 29 0x11f0ea4145e9aa2c46789aafa6247d86a9952e44bcd111138caa84048f11138c5c97d1554c4ad0ad1354cd1d1351aa7682b4bd1a20bf38c8f15630c588c926a2aa2b4b90b91d44dca520a3cc344768a0a3e6a85897b1f62e4e975441c2551117e294658f31d214a3a4c30bd5344dcd120a23e5b4d56942f4295372aa1d46585e9da33c648b115538c7d8951374c48f8ab29a2823ec74931414415191073444151d12b23e3448c8fb2e58d045a6a5ec5e8f31964bca089aa6618468895186404768a5133047b4a809312da4bd3713523e186d295626a2f54d068a1e1da8888f24e2f4a691f2926a8988dea2271820e6194a3443a94d4642f656935474184ca8d11aa828c486aad627a7992f29a25455949195474748ed12325e3eca691318649c8ea223122d688aaa2aa5c856a32c6b9e11116232ce313d23c2b8d11923cc232618e323a4c4648d10ab4d4a51371d438c27a718e911eb48c9266aa83b53526248c8f9192d223c388ad2e44f49a9a5135444d511d2d22f69a8ed26217aaab1226647cd291d1e6505050b39aa5547488f19611e618c939a54c8f8e88d541432d3112f23e4c5791052ac32cd11113b43b4b90ca9aaa4888a3a4658d0beb1a4744756920aa6b262222fc7b91f2aa768fb25653c5f8e323e1d4ec8bcb12ea89a9d22c42b5490cf196be88897a2aa474a517d31a8088e8ed5b43254d19517e33c6591d15548d3115550455585061282828126c695a5c8aa91d3443b4d51954651b)
(br 92
(k 6 15 0x838ea11b55483a3a3ccf320e48c5f91f1da9a88e91231a3089aa620ea2648e8f317a4d53d1353a41d44d23204a56859)
(br 30
(k 9 24 0x1693d0e915a829310754747684caaa2aa6a8384c095a1aa678b31f629c358c90ea224828570992c5350990ea38c8c8e11122aca50f316413c528209325b49e83926211c254b10a538446cd10952f476846c688aeaa86894127a2c4264a526214a74895414414ad1410d74f44588f98629e6793311f32c4d42e8d141cbc88393d59c9b81c5354ac254e912344430d1b1da6a830d3515546c29ced20a15667838af259c4453d0ae1354ac89a1e236709231114742264dd6754c2f41d95322632cd70b2156988c62768c88984151b2564f48c8599a2a091120e32c8e8b11da05d2b4a510517a29488859264989c6de845855911162618749661c4658d11bd2f4414888756544f44abaa19618682a9a20a5056507f3b414a7491155453c3b54122232ca49952625551b1011b14bc53d1f2ca49ca48ed29a6a91e2463aa246828954f46645549789e9e66250519641d1f11f24670844c7531232c749561e65ad5315310515ae8ada1e6b286a9da0e22651d068a0a5949b9411053554d08f95a2aa5e99d3aa32c8e9954c41863544dd99246828e920e4ac2263f84d0725b4748ad1b6535011273b448c749772a6474a6a6223a70a36246a48ca8d50c34f4aaa2214d23c938bd6645f8a71a2324c292b24653c9d9311d28d99d13232c5353d20e474d29114658d)
(k 8 26 0xa520e15c979233a21341a97d1231373a411cad4148c841ca547447c56a0a8c96733a1647485725e2cc9d9791f648c9594920244498852a3a8d8a68bd0fb46c658c91561d4be91a30a4749517d282768295112d632c838d109d94a4ac1d53146c4d91f071a828289892a3855504f47147c439271364cc808e327651c9b880a5e2d6b38978ad41c6492b2f219e888189113a4444ed0c91da674bc93b534a49aa12626a6a8b31960ae7b8cf14e2666489aa923ec4d4b1135534324ed17a46443c5e98929a5546b89ba2232ca48cf4f4404d116506b2945ea3a3629885f8658bf1a25548f8ed4bc8385119e4c4a68d538c27a265111a247c64d1d21e19cd88f329a524988474d11ae2fc3d88914e49c879231863a479a0a464ad0cf0d530c144871122ac3a8711f62c44f5190ad2f468931255a5))))))
(k 8 26 0x4dc2b5132623a4799071c24ec9794f0e3474474ab1373b44650b294328369da1d46b8cf0cb1c426a369325342942694919e9e8648c2192ca842ccb214688b317a26a8089ab0a17a264738c919e57c558530c2654b691b29a2551911b1a2236718ab13e39c6d8d719e8288291b20e4d4c2a9ed886591b0bd1925589f1daa0876876aca1a246d050854745e9012921a29e8428bf0ea4c89e84094e32c688ed2943454111b0d1464899491dac28688ed5558d064a620ed132558b332a8e9350ca2044f88f1ce35c418798ed2f4828d12a617a5887699e9986488e8ca46c748550a75547697219649c5e8b92363b4d5)))))))))))⟩

theorem closed0 : ClosedState 0 238 (0x200000000000000000000000005010005000000000000000000000000001, 0x4c5048000000000000000000000000000) := closedAll.1
theorem closed1 : ClosedState 0 238 (0x200000000000000000000000200210004040000000000000000000000001, 0xc5049000000000000000000000000000) := closedAll.2.1
theorem closed2 : ClosedState 0 238 (0x200000000000000000000000000210004000000000000000000000000001, 0x10c5049040041000000000000000000000) := closedAll.2.2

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

theorem result : OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1.H2 := by
  intro c hr hb b0 hc
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl
  · exact use ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] ++ [(120, false), (122, false), (114, false), (124, true), (108, true), (130, false), (134, true), (132, true)]) closed0 (by decide +kernel) (by decide +kernel) hr hb
      (fun q hm => (List.mem_append.mp hm).elim (b0 q) (hq q))
  · exact use ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] ++ [(120, false), (122, false), (114, false), (124, true), (108, false), (129, true), (102, true), (141, true)]) closed1 (by decide +kernel) (by decide +kernel) hr hb
      (fun q hm => (List.mem_append.mp hm).elim (b0 q) (hq q))
  · exact use ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] ++ [(120, false), (122, false), (114, false), (124, true), (108, false), (129, true), (102, false), (90, false), (84, false), (132, false)]) closed2 (by decide +kernel) (by decide +kernel) hr hb
      (fun q hm => (List.mem_append.mp hm).elim (b0 q) (hq q))

end OMA.P_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1.H2 :=
  OMA.P_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2.result
