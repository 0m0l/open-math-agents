import OMAReductions.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Branching certificates for 2 groups of fixed cells with cells 0, 110, 237 red and 111, 126, 127 blue.

The lane-parallel unit propagation checker on `Nat` bitmasks (`step`, `advance`, `splitLanes`,
`reject3`) and its soundness proof are adapted from the merged `Green14.W_3_15` certificates by
Michael Siebert, from 218 cells and 15 blue terms to 238 cells and 16 blue terms.
-/

namespace OMA.P_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1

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
    ClosedState 0 238 (0x200000000000000000000000004010005000000000000000000000000001, 0x14c5048000000000000000000000000000) ∧
    ClosedState 0 238 (0x200000000000000000000000000010005000000000000000000000000001, 0x54c5048004000000000000000000000000) :=
  ⟨(br 107
(br 123
(k 9 33 0x1325142a8452aa3b44687b10a2f4648c51841885113e26cc895d0a2b4257ca388523a4a4a69553125744d8e253c4d45195528a598499a62ba9884c94e08519e9894714518a4092d17e2922cc9115e0ab184208912f45848993518a51c2ae1cd4512251c9493542c958a326e4b48e9329284c85598a166a295f1a6b882442450b494519292da55ca68a2ae2324c093119a34cb1018abe9564c43998726e26d250ba262184d32aa26625889a8e5cca989c9460cf22631c9ba16ab892a5a3244990f23c15610269ac21a659862a6a2566688d09933c5785397a51c6484e92b15229c40851276234648af3b4494910ab1a6518698408ed12a5549a8cd2a45988d17a474949392921563b49a94714ee38599256841e48599e324578a30a29983350b0952cc69962066a6634cb14b410b19e334558c52de4ec995acbe8390a323ca3ae216643ca590b27e4a49895511e17a699269784989992924e136678732a617e69893256122968b099a122638c912b3150b15e28d0713509b1569994732a61cbc8a7072324a78539a6808a293515e5d4698a3116584ab94d2261352acc510a29c264b317aa889989495e1fc3250f13b4b41fc83a3a03289729ac2ad68f877043d4b24cdf9a3356234ad84b0c62eaae8c514634c264ad90f4ac6485dd2d2c6234628c92b647c94a66256aa82f9da9782cc3b4ab126a58f623e2669782fa7618cc496120eaf83142a44b1a6558b326a28c47499122156768958c64c52509d95628c5787b2be2be3b8b344c1521fcb112e57c628af24a18c648ed51c18e478558ee104298b314515f5852f13641c3f876a568582a4599262bc8b09715e0ca474a924a152c0892a620a626879179234408988b32142a84c88a1624c495101162a285899215e4ec8b0950992cced33ccb)
(br 135
(k 8 32 0x4e92f1f69a96b1da12c548578ba274408651061266387d9622f4a68978cf0f65993222645819e7d9264d8989762aa6985e89c93262810289932428588991064ac698b345c2264c9ce6142c45ad131351ec584d32b61da2648509d27245ca78a73143345893625e31469a9a26a5442cc8518a4fd4b12f10a9896e19a2ae5b8a730a3149d88313634c5da4618a2143d89923a34c4b4ae8c71a62ec2a8c911229c4796717a2144d8c54e4c312b29ab284c9511922a4554c31652d24c4a892a4ec54469afe3ec2c48d09325e254458ee19a5b842b0a1812c43352d2c22344892f272254650a916e25a4aa2e1492548992f33c2a81e83aa7e12a6686714d2c42bd2b0995442c4d314b22c0f4c30914b42aa6a102334539131922541924995212c578bb314cb0990cf3ec3ecc91ce2dc334bb29e3b42dd811232f4699511162fc2fcc304caaa4a4c089529a0ca8e96225e2dc2dc7b23a4e4a98e752d07)
(br 153
(br 125
(k 9 28 0x2f45d89782652d25255ca49312c2544bd0b10b1444b0838a72214cd0af2749312f5342c43b99631c0f24c8af13a28cc52be132928498af11e3bc9399215e2ae18494857a4a2a6398c728a0e6a6854a722155f03895e2b89d89e2729383888891e4a442a9e0b132cb389199abb85854517157cad9a525234aa49392a628c57d3b12d11ea784d5255344ed27066a6a28c9d4bcab2c53f32c51499112274628d30ba1e44bc6326e49c2654f0ce24e4948f18e4ac24cef0cd15e1565888f57c494bd09909323c4b8c517a222bb8d354c2c466a8e19a32c3c90a132a589617a4bc938b12f62a669a0e09b12e4b4bd0bb444a885f12f5fc7795f0f215f444cd1811521e4c50a93244bccb24e58c638768c71626984bcb119232c638ef2be25854847a4a4e8398a89763246685f13232c638791a62ba160aa26a2543a85198a32caf0c54fc9685e91134c2f46990a1272f49289925a32c8f0752742acc7091222838578d0a5e4d4c09011462044e9521323026589d0811d44b9621965393e0ce0731d4494bb2ca2548f05da5e428ba91a152324cb0cd5442ed390b10a916224cbb41c25e8895e13a2bc5492910a22495abe19a32d351130ee4a4478ab13e32c548671de28a5e881264cf)
(br 119
(k 7 21 0x4b8bd0428a30cf49d2f12e31cb319231457867a7213e13e519a612f0c23344c8af27249c9b1464ec8f08d17312e0cd2f1a629cbb12509f4bd1f0d324a28d13113272244c09452a653c44d1d13611ca690b2624b442d2310634c93047a5e8b88114624d610a2534c89710cd4a48f8baa3a2ec274b10a71629f92d085a26a884a496a169884c8bb45c1ac4da7211744caf05c4731262f49b2a24fc5785b48cb7)
(br 131
(k 8 21 0xf24bcca8d30552f44a84bd452ec618af0514a918a30d952ca2bc6113b24ade83094628aa49390518aa94ac21622dc154bd15e60c9499114525442c2a5a91a42044b9761626184a946d0869851b2a8885e84995e27c678b705152c494a29621022c4a905893b19625c61a4a45c9592922233d0b08892a34b021462dc578a2962a88588bd12a274958af1763227684eb02216bd93908f45c2bca789d12a28c479a62164c88589f32c2ed510b123e1464f98648827ccb1832dc13e4da1631c3085199215e2c4630518a65d8cd92d33ccd)
(br 133
(k 8 21 0x34c2ad5726e51c4f879256166a78bb0d32262963896e9295105baea61495995252264b89352a227c6996224e262644c0957494339172a24acb197553416e26cb117658cb895110a5843c94d33c4a8b1534b48d318e5845d8c90d35748995130a122b293510a2ea6284a9322dd1102ecb714c444499322224291718e57ccd04195225c489230b613c2992b0973344ad370a926cbf89f28e2be638bb13734ccb1492aa5a417aa29490ba3145dae20e2e299117153426ca7ac609b27c558aa98e2dca784d94f2cc26ccb14525d7514f29a524409a12140912059128a928a7a2211e6984a819d632646788f1552dc5d81daa2952524929950c26987905518e64858d952e25341c4d32525e8a296940449d456acb587917a5c4e395f28e52c599350aa2ec5154d6641e42f8cf08f44c91895274264274b733453d115852f)
(k 9 26 0x2cc4bcb111e2bc224c912f2f4264c50cb2ae7698a4ca6a56cbe8a32ae28a939510772bcc294b26e0ee2644a5610733244e8850811149aabe0ca7684bd3f0ee2646491e13b4e4a593722431c4d53f2a252c4fd3b15e4dc532ac31409d3524e5942b97d1da544a593713c5449a8ed27e8f8a396b196494a295526e214b79394ac28ca589c95715f52ca89560ee0f84c996132478978c62ae2793f04c8ee5783b8ab102448d193f2522982f93f13a24c94a56196a381529f8a65d96e13232c2ad5f1464e44188909e2225d8bd1734ac5991f26e27ebd897ab6166938c28bd19a2569caa213f5ec97841abe9d99e14657c9f90132e0ee928479962eab7851ac2224598b708f27e4989593a618226938a931631c990b32bc9182d97634c47465ca695b26e4ac96971302a282ecd311e33489a7229a988cc98a13e5796e1663a8478c559444cad93f2ba4bc2554d25a8889589f857882b08548911dc5b8bb0b128a5245b85525e0bc4285b0ca0af2acc514e1625993734c1e413c678ee0ee468af1cccb45ca789b)))))
(br 147
(br 136
(k 7 22 0x2ba51ca78a39863b40ba85aca20e9d8a70b71868b83485517a45c8eb0a2ca534d313928c4688592522e62851a3e16545ca88a323e41ccd0b9a7621669a5e176254ef14730a4dc9d95127e4bc2a91d1de58462a461862ce778b311a42c4c86717a2729790a246474a896d2d24949c8cd25e256c894d39c60c928ef4d456c8b925185262ae89cb1a2725e892aae4dc5a4ed16d2caa889895d33513)
(k 9 38 0x514b097e309a114b4ac9d98534a4dc969796a49c94928a226c49670a2132ca8b29462d25847126a9282fab09a10e228a129694944c99514e4d496b824a46456d0a3254179574a28a7322134cc8bd31a2babe9bd312234148712da6545143508ad096512a4d4949620855845523a122a883ec9905d44c7383940444c4d4fb3343ec3ed250ab44c544e719124429d0119eab895840995584a49392da4744a88eaa2a6828c28c9b2c2214558b0a26216a9854cab3bc44ccf09b39c5851708f26e52c3d9472c639c8997e1a62c54f0254d5252e64ad312461f629c8b90b0bd08542c9d8fb28e33c648814943ed731ce15d2ec55991252898899324b42164c93158c2647d96213234c739a112a44cca929192598648bf2a62cc7386998a44ca30fb10b515231611ce42c7d8d09629a85195315e2ccb589aa2639c3ecbb0b345d014bc42c588c31da6a42c4b28c510a1e4ab9910828985109b0fe23c275130c52345954d2724acaba6211313a8b90b404156a287f2644944c8c52bc262929460d35845d8ca95626c5193518626494902474584cd11347c19a30d1354444ca893124a16c4d8af20253c5d94d39c538859573222ec8e9651a64b4988c315e4fc739172a29196e0a9922b28812fa5b4ae99d29a4fcc496916b4acc2845071254428550955449c8a8a521628e85f98a3122964eda15143ec8587d96227c9586119e2eccd14d2ba704b997d3123349f96d29e524a98b723a4a49c92318a1a6a2a5e1a61a6348699f628c2745bc9530c17ea2aa22563eccd58507))
(br 64
(k 0 0 0x0)
(br 150
(k 9 26 0x2a523256838d327622e9c96925209134d111075145142c51757c5957120222259531125222a784794e11ea98495312f25a49c8548d2154b8899112554889011465b85195d176a889f888a2e28c6394b08f4c49d8cb30c40452d5147c20e578619764bc2653b1521464593712547caf898a2e2ace711102cd2f24434c51a22918b72ae7789da6a1762644a95f312594a993b1165a49b94726a13e2ac254b3162889290aaa22614328b112a594618bb5c433483a8a26e17e97a021765b8b3aa20c723c8892b4c42ec4d9961234949d84aa6e4d44988908b1842fcc310745c659a685823c930af41c638cb1522c426c24d2f1de4dcb19460e42646193f18e2f4548962e251d5709b12a28c6995126e5950127216235254ca792b25233d3919a545350cb4c428d250639364fcb19571452a49a90b1de9184a88b1464ec5891713e33c2724daea15e6595d13f2ac32a66aae30c334c70bd1544fd910cf3bc2bd2f13528e53c77907262544bb0bb42c4ec538692ee4c4d3444fb)
(k 9 32 0x5b9252ba1a61562dc8092f0612c44749295e1fd4b0699964a8b4b261074ac52d2558d1712b1a6ad8659360cb52cc307b20e5f85bc978af1866948092945c928cf14e23c4d947132a981accb31cab8b09871622f42bcab25247c5394f1122fc34cc308d55432d510af14cab883a5657d3b0c31da2d28b92523e5d852c932a6554174b5a566685148b9252ec2ec97a3e256a596f2ae738494538c32be5bc579574ec2fd5316e5aca392f15652c6993128c1964ad4b2ae58ca98a2a5e31caa89b2a256c51a6e17e31c2fcd31621964a88895e30cab8bb2aa26c519512cc9a84944bd1134cef13b23ea58cb0ee5144795b26e55c3f8d35acd186327e5745b97d092a762dd4719154c4ecba9252e69889aac20a34d49b9121662eccf1574ac1de9897d2ba2bcb495526a49877838ae24c45497522231c698cf1762bc9f8b13468e89f85198a1546489110a1324a8bd1a62ac598c730c0f46284ca4a574c68cd0aa948628b1ad6978624a9099314a288f9de30c32ca596e12a588a98932ac514c38b118a5d85b9a613294a2e89828a978690aa224c888544c28981097a26154910b11329489498a1629b94d12a19a5d5710951365c4a994d113515311295444ec9a8bb29a30c538ab26e53c768512a2615111531862a4698ab2a22ec6694d111314948a8a6a958265111892a49a8d329631ca38c329a80808d2bd6f1de3257518e0934bc3d8891321fc6396318620c9b98a5142ed470ab3b42de89a4a0f66984c8952c453d2945cfb)))))))
(br 97
(br 135
(k 9 25 0x1f61f65b4b38cd2f2534a59313029a87d90a314b588f32a594ac84c85984ca521665a89d32a8996509d302668d10992c44e535028442899106958892dd4d0c559c5c52312a7385884496a6985b97e2d4cf29626c428c72a222c5b8c52aa23cb185530256469923262654b294d5842f4668b389d1165845088309317620c9ba265a86796609554419a448f65783ec952624ec338cf29c4c4b091e26212a5388f1665845798a10a6984d8e711e5881c53129a5dc8e96e0fb1ec274e711333c5b88f296214d104e99e52c34d1709d2dcbf46c1fc458a11662444f9550951424d468a6e4ac5848f04f8c68b86792e26c538c516e6585f861c6997ec489d14223c2c4910b15642a86b1da1a6b08d2a9a1a4534ac8bf136264950b132c564768c924e9c8ac8d3292534535431742c4655590ea4b49491d1c42fc605652dc604ac90a2722fcc50b5292162274968850aa9384893630e24471093ac24a8948d24e4474c533507)
(br 141
(br 115
(br 95
(k 7 22 0x22b224c851ac63f87319a20c2d492939095444488aa14612a5a97a24e4784e48f0e42443393611758d4308f1326284888f23a444958a59325584d89924e2ac5a91107f4d41c84a8aa132628320594e49393f22e314128992561cd370490ba4448b93924a6481ec7f07f26466935099314a709913528c938672742643b8651534c4a193b24e1845787309919c889352c426c5184d9161cd0713917111d1944589d19a4c8732621a4b7)
(k 9 29 0x519171061c42543d9363447f0a31748399f23e0fe0d11263f90728c2ec5f1dc1f65195e31c1dc670d11221a4418672642ec53a8a1312544f08894914e5fc498c92a62bc2788322e3142e8e34c48f03fa86524c896d22e5bca591126a47c57a7e2dc1372244d8d12464d4a349c19750c9a94626a71847a9645c6393f4ec0e250c4d8c927ea287516d2ec2e23a9462a220c4d88207f2551105193624c4189507f23c50a620ea28caa93b0ba494888451266944098d28a2544eb021469a8988988ca204209272dc26c4e86509d07a20c538fe544888390ba0944a92b14341c18caf23e4d4912c429c524498fe8e8ba94324e22442844883936604688a728c124993522742ec51b2a24ecf8b18aa1a42f453a3a20e2c4b5107514544a18fb14e25a2549b0755ac938390b220495abe1469a99e11e19e8e8a393907f1649d8c526a2842789523e12a5795513a15e4888f5bc224c711d11d51caa84792247c2785f16ea185b8af23e1dc4790628e5bce316726a2dc588910c52bc9305f15e648b791f0be23c8b1512864c4b494504a11656cd114357c479551366449d8a39c6338af8cd95e33c33c934ad1308f25a839491924749193126e4fc4187b1264d8479a21cc2ed1f09e1469a84a96a32e26c68a4e1a223cc70d12ac1d49a88912a2d49395e0ee8b8418bb15e62819e319461ec4d88326a17c5d91f27e3145aa860cf1cc5791f29c29c27507136344b711f25a15624caf19e2ec3ed430b765449d174accd))
(k 9 27 0x26e10a638ee678b226c479430858b25f89334c2bd750bf1ec4c8184bf32c31c85b2211e2bdab0cb45c1969b8a32c645c5d8d324e4acb10479a657c8b8bf1325bcb72ee176398a7050ca327624c57d512166786595e3144886793934c4e4b70b115e9f857cb1514272b38c723c19e8eafa5ac4a8ed16e325831764ac9f9230a159c418c70c72443494549c1a6a294313a324b193b16f42c4c88ea4e33c24d392fd071390cf4744893f0fe23c5b8bf10745cbb857a7626ea288517649c89a8e19632a42ccf0fe29c5b91326e8f867865867a8e57c9c93332a61c4ad6b0595f45acc717620c51cb719217e91868a2e839712262accd09b841a164e44c97e226639ab2861ccbb94723e45c5ba9631d4526a1042e89105e18e278932de45c5a8c51171cc698a30ce14eb18629352bc4dc335174c41351dccd0c626c428431a619c34ca714651c514c749c5d4518fe25a22e939492aa51c2f8930a750c2749b10722e9f8579a64d46896211e444afa2627e4e4176b6a8e1cc638b189b41c25489a8a28e1cc3a8a129a54c49a0217d4c4b18d12c28b8a38ce6786383f92745c9f9472a610cb789352cfb019caf0e22c44d8850f62ed272de61c20c338b109e5b8a70b748c2c51718312a3f89384fc991fc4e83f89e24e5787507f47cc797113945c2dc7307322cbf12d16e47c2e94b1362845d89395e5f447c8324631cbb88e0ce2ec458af16e31c91a0e14e2c42c4af3ece3))
(br 147
(br 131
(k 8 26 0x13ab48d12c21745887516d16aa88d2afa6f425448b1a574534450b6aa2328336b48670a212c64a9a5645b85d0ca1d4a88aa08f5645951138a0a32c4508820a32b2ca8aa19e4c99d19d244a4a5a0b528c50a522c2544852720b15449c8852d25651d1592ba194c715b2d60a356c4b53929a664aeab24cc9d8ad8aa59c4e4489da0d315eac9376744ad1d0b3a9a5744192d4444b53f2c29289c8d219e2ee2b26796229c5849f1da2dc918c751423c29a3892a51429c810a24748891f0ce6284f88308324434c750b71ec478b59322c64492315e5f8595111062ca2149d9765144896b2be5fc5b89714531ca98c923a4a49c88882a9465a85fa46314cd)
(k 9 35 0xb515e0fe0d68996e1d44884ca6a07539d4d0e752c1ce9c9431ec16e3f88f2141c6a693947c39c2d54d25c16e2bd135844a8318950e2174408bd0764787b16e16a8f87f09e1dce71a22142245b89526e25d352c2286638c52664aca308f16e2768f97615e514b087f29c28c9f1390b703b91f156225a50ea4d4a30fe52c579ce1a116e58cb396526ea18af2be146a585d2263249abb20e4b08972fc4e450ca30fe4d45594d2be16e958c725a58c1c462a7616e9f8a1a960e44ecbb5ac4749c8bb3224049a91f16620c4793129a3444292b28a6782bc9f2265ac678bf0724745d9a61131f69c8e72968b869a1617e0854accf1392868987b1595cc28cb114e1625b84e9c61c6578718ada2e2c4b19730a6284cd8cf2d64ec9595f26e59d3f0cf1c62dd2d10b0c923c4f91752c1c6a296323a4b4638af1462849902bc8f44c4f89a8bd1222d46287b1324ac4d87f1923b4a309d15e4b88112b272204b108f29cfb05588538cd092d17631c3d8a31428f847858a5a1fc4b9692b21ec3884cb22154448899422dccc8969a247426c4ca7e2f2342ac9912742ca4c8b12729589c90a3a22ba989990b26f4ca850ab225a2a896b221dc8e94615e5d9ce92839cbf1c691805728d0b2024e48e89a9322165899e38c0a67194352c34cb518a13218cb70e30cf34cbb14e1c6256a89472bc38c92a2e15133d730991c623c5788318e9683d88513e1fd230639c64048b91d2624e4b997d2c62bc42d510af4b49b92315150c5a89f6943144a9130fe4e4b187b17631c9a85bae628c9b8b547c2d24e9312725344ad3703952c3349713716a3149594d19ea885cd4326ebe80e4aca569f8264454b42d56316531c5949295e1131ec5ba6a09b33ca3038851a5a4749c8ca29642833a4a2ca5785519210a62867a6a10a28d4d14c5441c4af1463244c90113f4c49692a15e31445ccd33e2fec186716e1365197612245d2339d11))
(br 153
(k 7 22 0x45cb150ca692b08999634d0b0e62866392d13e5546685b8cf22e58c8e85f4dc44c71a4a1c6a584889f28c38d390bb22642d471172bc53869a46b9b76b19551454e42ed2d28e162a682fb2225ac1867a221a69289f25219e9d8cb13f2c66686985b12e2444f9461a645c8598e18e9184a84ab064ec4c83096218c3159f1635d458c691da3345b95e83825685a6e45d5f08989538c8e9512024b438d430e3244445351512c4518cd19e57d1f)
(k 9 34 0x50ca335254c9d93f22252c0ca8884da4a33cfb028d0b3456b07148c4ed7325617639ca1916216494bf13f23e7188f9252dc3eccb1511c633caf095a162fc5b87b28648c5d89534c42ca58e719a254b6a2e2aa15d19a29ca30ee45c918a1a6e13ea385191639c3443350b0c22c4458691365f8ae8e2b1867a8a2dc8f88f14513c514588cd4fc14226c750ca4fc5b8bd28a6384944f93654433caaa8e18e9d8b28b550c26c858713344fccea8a1465b8679a65d8ac96d12b1d4ad9a538a494ce9952ea2d4639490d22566993f2bd072227395928a4c43888511349444cb706b27c5886714e31c39c639361ce5bd3507f14e4ecb394717ea18a393f32c31d2d11116e59c9f94333438d7b04fd4b39c7694524a59cc397b26a19c9d96f19654d2b0e70e750c338af25a8b8578c719a4ecc795b2a64ac730bf052c7f47ce70f631c338cb136b18898af0cd39cbb16f34c18e8fabe08544c658b713f47c34cc74dc51c8b9131364c47684714e4dc951131251ce4288f33c47c578508a1a3e17c4789b17e1cec7873a764d44d4c752c1c54d11f32447d3714e27c28e8994333caf96312a32c958c525a518578cf0a711e33cc19551265748b8a1a3a4a4d319a2ec4ac54cbe88f26e50cd32d434cb71556942a6698b50d2324be98d13260c8b91f27e4a4a391d4942fc8e94726e23aa1a8a2a2286b1a7617e47c8e91724a1326698a15e0f63889112629c2d88317e26c5b94532c27647494a86514c70b713f39c314af38d071171434dca38c514e27c2ec8b92a2226989b94352c11e578d31765884c88b98e3d89b833a765185795110a154898a71662d45089687f1a25194507f24a51428d1326c4ed3518a18e5d9ce22e18a9b9963060ce3b55f2b64b46797d16a26431457cd354c28d4d15f51c4b492a7626ea28c71634a5073ed39)))))
(br 102
(br 123
(br 101
(k 9 23 0x14917547485829082624388832c24ac2ad291a226698857a5a16287849a025541d44095922612b132c8a2e624a884ca6a25e8584a84b1261284b52f43c57c8593510b26458c808499624c52f18317426d710ab5642c49ca2e2565ac8d95f0ab45c8598aeb85589a8932642a517216344458ae3b84195f22ea38b70771024c96a174264b70b731c5984c95e0fe268a191e0e2204a904b16a3283b85a9568b8204389324b8264b129c2a8688b72142c2204ab16e44cc51650651743a85590a344910711564a8599160b542c5251721e236559012aa4bc2d455a623128e8588ba156628c2d588b90b18e2a42163b8b092e31c4ad590915ac4cca704b22647880b161222644a88326a8f95607f2ac5497e0e242c5f0b52c2a384c8a29221d42653508f51c2450b05f20c2641fc9317723c5390b12c5149a88a22cb10558b310651d352bc20c8e8b109a1ac538b31561ec3495511e1543286896a31425c591161162d5010712a425c812dd7f)
(k 9 21 0x23caf29650c4089d1552c46495710a27c688b514e25e9581564c8a92aa4d46489f14e9c9ce1565f90b2044993a4d4b30652a44c462ac210a6783296234424cb513e2244a49691715633d0b1471ce5cc5cd1721e55433d352be47c948a88b34b5430ab2b251496b1208329eab91d21629c879322162d4558d11924cc87895a020852cd1d4bc50c89a4e26a226194b111227c538429562a5392dc17e898ab0c26549389d19239c4b89f16a29c33d2b4ec2fcbf15e1d44888518e2745892616a264458c513a12c9396e4bc5386384b0af145654b72de53c106259de2042cea397e1228581327395e3a84a885116679360b115e2725b8950ef4bc2dca726c2e95326aaf818c3a9266489793322647820c5f8c915233c688c714e49a7618a11e47c9c853a5e26cb707531c9d88092b12231c8ead60ea5783a88f12a24cbf0b714e2fc978f61526483885a8aa26448a6a17e8595625639c6785597e50c77a2e12a43c6295510647443cb1122116204750910ea33c5d0b742c2024a85d30a2bc5f8811392445492b0aa6480ea4299e5a83d93314e2d5351a259a361020a22d6409392ba49d432e619ea98a916b2c4265330bf184488a19a2236638af14e32507))
(br 115
(br 141
(k 8 27 0x5b93a25e399562bc15e4c96a1e42fc95139224488a90af2c41cc6399e16e5384905392623e6290a1a22e90713928e5c48f03b8af16e33d1318e41ca18f63248782c4988d143c258810b122c5f85884c96a594628950e2274b598710a2043b8ea0992dc430731a25584c8429a2638444c72442d63a99e11e649360910ea344ab1874aca395527243c4f11d0752045448932a3449d95518e2bc5587110607b26c4184716e29c2dc3d1513bca18b8b2a344991472745481d4992442bc558b726a20c538d12c426c5399251862a2e13622c1264292a08a538911921743bc678ab1925187109b2c4bb0cf0a72d45592711231c5485d99226a4e85d08518e6284185391e5885a91125658c6792308911e649551765783a8c941c2bc558bb24e26264848a2658c6394615e09b2bd1128649c4092328e314638a928a156418a7264fb)
(k 9 28 0x19291838ac62ec9192f2de174af0ee7d89f0c54ec5487d89c9922ac3b8cf23e3bca31111222ec7f07da22638324fb0c948d4b03294622448a261921f6558a719e31c4f8c525247822e45a224282ac969071028899519245c6794b30627c9d85d2469f89c8ea4d8a913a254628851de47caa9292924ec2e24a53951c8b853a0e2262e93f08895e31c1d4ad92b2763bc1e95528e3153915229c419f6204990c90914e47d899296146154a8a2623c3c89d2562141a24da7ea188395125ea28a192f0959562264ca72226a296f14e16a5d85da7e41cb712e2862dc6493919e2c64b97929e09a9068885aa72214a28b70834ac33c590ab24464a261324788e93913297821499152314a289693663895a2e1469d82d455a224bc9d8b72ec6442ec559464acfb49c1a23147d89b13e2fc53cc714e574478ef27e9c8518d123a24458888a7e4c44288f29697845a4623a27c6896e11328c558cf14e4fc95ad6051ac69c94f256a184b4518851127d8c523a4a47797611d264989652462eca188f45c2ec4ca8a25c930b509b2649f92322e4ecb192d14e41d0f))
(br 119
(k 9 31 0x26c578c711e4c4458590ea2448f95f1662ba4a4a319233c3094522e42d131172ec539370bb04d96e31c53cab92e146a59730a357c33c771928989f11e1468f88995e16e598610b329c4e50f08913a8ba66132544989394b419e0cf28d394cca28c929693857a7619e45c308912164c4408bb2b22cc649f617525a19e7d8a70c22d4b1ae22645f8a58990c24a48e8bf14e638810c913e2ed611134fc44c5d8fb1224b52708ba4e98a5e18e4cc8592d1335149f87f27622c879171f62bd2309926626ca393708a2745492f16a57c638610e2276678af1332c42c4b713345c49d5319252c2d45b95925e45c3f89718e2c4b094b27e604a2a168388384c98e4ec5494518a2d44784a89929c48847ad61614ec53976152858858ee13628c4ca5e135264a897e1322fd170479622a2b090209a98e49c539924dc8b90b2c22bc5f8a32cc428a88629754c4bc9390d2224388a90c9274274a30329622259511720429d6113525a5c4c19325b8548b128a2542dcbb13616e4985a9f65ac22c254a712645c838b73241842ec512fc2ea98a5a14617eb092d204265370309922a4c733d1b)
(br 125
(k 9 23 0x7b117146444ab27e6388511e11e9d893a0e22e6585589d12a41c3a8b515e4ac991170a349c7f1568b93327649c519552563245a95328e50c83a6e2544c87914e41c9d92713a2244d8a92563248b95e9783d89ba2232c978bb16a2545796625e41ca18a913a2444d94726e2cc539172c441c9392e15645c96a160ea2745a88912a20c4289708b9964c89b17687883865a1e4088785a9524d4a89110b642c4e8b319226c518af24c0af2653913f4b5514d53914744c26d2d08b1ec3284c96a0e25989aa6e1745389790a88842ab2136a494513b1134cc8f088a5a5748595f2e2214a2947176324ac94926e63826631cab9a557ca190b16a8889ba5a5445493528a988888832761ec545472925145492e2628b8979352728789a85d92a0e2a8826a4a8e251d1120e18ea18548ba07523cb108f11241ca70808f650cb50712142543a8c72642c42ed470af4dc264c714e1ec51d0f15f32a9782554741c9b46ccf)
(k 9 41 0x1364f8b72b24ec8e85ba8a4a4428950a893624c752025dd2d2b24c441827c918830ee1849493255820e31ca332c5b0e62dca594510a2246288b42c58c9d0cb2a4345390fe1a257897031d0718a658559a22044991f0cb2625b91d4cc1324eccb1a28785789b09f3145b94e2524749c84fa169389996653c1d41fd0b23e46c4990121e2acb51071074cc9187f25216e8792f1594e44b4ab2e246c578934ac31c97a2612e41cca88da62624949590754b44b4bf23a5248893914e2bc3f92721e8b81fc26caf21645c548b741c1325b96a29c16c650b74d48996203c8cb2a28390f25a20e888b526a4f899a4e1c48d89484fa2e18c4496e2ac899762762648f09132424e1fc389762dc4e8a911b26c28c990b512a4b425511162274ba8a91324dd33096a2254c44961111264398c725251456d1b1361468397d0b51114b53708353c28c8d93f26e1fc4b94f50c16a1ed2d2ec3242d51109b2dc8d8ab1074dc2ed2b0a1a0e51a6614650c9992925697a1623641c5fa2e16a1328d88d90a8782ed070b632438838a8a2acba9354e40c6838b12024d49891110645ca70851322dc9309ba360e28f92d12618c1dc9b0fe2a455d2f10b1742387b0a32369385da8a50c4ccc708b2dc43d170c74e4274a72cc2bc2149b0b52ec4fd3909b46c5f8a8939254ba8b308da1e4446112728c8b897a8a8984584da362c43187f16e2748b8a913217ea98a723ccf)))))
(br 87
(br 147
(br 90
(k 7 29 0xbd11227c2c8ab12e55c9a9790a30b23a89d12a2b24794938a03cb12a8b4a4a430888a5a2845445e4a4a362849492d2644d4948c5142534d291d2229784ed512922fc96a0e34ad48444405496244c8a134a5348eb2a18d18a4d5592a29884c5951512dc83949112264b694d30a4d561058ab2344c6a4a0cf5848894d16e5646907507233c5583ec7512c20d352fa29c33c699423b423c9513e2266149a9322b2888584991a4838348992dd39)
(k 9 29 0x2b23b44ec918c90a71da39c648d109f3ec8bb1a664a3aca1542361568baca4ec899332c234c71a221595956912f1111557d0d299b0aa45c951ee4bc549312b23454d16e13e13e4e8489313244c4d109d2ac154b70989923486497e02aac25e45bb2a448a4851c7527499091264532747d8ea0545b8453162ec2a69894228e8b889169094689d5594274c884ea925883dc9d18e28e738d31de2ec718fb1122c49dab22b209a129521322d2d297a1421565f88d992192638fb0b134c3244d8f722e4f83c8b13442a63d99e1425b8ac85a565244bd1520e7444990752252d4941f69685b88f0f6264489bd3224ccbc9111767542458d2762a4588b2a5a2b25ea4a2d2d296d61405d3222dd25284889a50a1534068c904a2f4de8891a224aac8a91624051d2520bd19e3b4918d114e4cc9891d16eb2aa2185284565612022c467531122474c68c934a312a48b09855a44c8ac9da1625b85bafa0554945e8990348895129a5b539094946146d28b493a236a889729e12527511094946224ed25a0f653829c949466884c5252662ac348b49a2324b70352a43dc7786897e28c3d8b719e4a47d9130fb43c991331c648c2fce717634c954d4202b08b4b4a1c4a8838b0a1a6888751320f67d84aa7245c8d053047956156448e705b906274478e2508790c20f62c25589b22e4ec599920d2184a912a0612ad1109d1de3dc8d9071ce4d4a496d2725647d91a146234738b724a23c4497a1593ed510fb1762dc739172224f82f47b29cc5))
(br 137
(br 123
(k 8 26 0x5099e688ea324589a52a622c4791717a19645c9516e16eaa845cb731433c659466545545baf26344d46289b53c2549a9da0b755c9a96a2aa4d45a9ce11e2fe5b8309322de16e73946256146a38b54cc2ad6305d1dc5f4998b515267a4a14b16e4c88f2625f4ca96504a634d288d2aa15455ca316a4985b93a12218a5553316e22ca98e732a5e4688b096a3b451d2514757c555650a30a11d43483a9222a44a85f9960ba5b8ba91a1a224499131274184b54d42fc8093116e6545e9550bd494bc8509da26a64898925094494b108d31422c92b1a10152cb50c5272234a94751b)
(k 9 26 0x2d253c4bd6105d9a64bccf1461f6aa83d8cf32c8f94b28e0bd2dc989de5449b8778af96e27671aae2224989ba2e03a97a518390ba4444782a8b20c52aca788f2aa22e9992a0aa3d8508ab22e3bc3985d11e1ecc912533c0591d47388b1a25185d224345911520c2266aa9620cf1de31c8b9471ce2a45eb7a1141a86924a4c82c547068a6a33c9588f17a4c8a94a41f6498aa9ce5646588ba8e1ce948498b21262648914728439ccf0fb1de4bc558b307539d352d41cc5e8588890f49b9550692d40f4991525b89a8fb28e24c5f9172223bc444c923432c6995b26a1a656cab09b152174648cb33c4984c9c619e5b95117e11e444ef0b708f45d530e347c2645a8d11223247d92517a1341cc5d1522226289591a1de2a5170c72dce70e7336344999bd27638c8b8cb51d751110b21740ce1c40b11e4a88b8cf32c1c4174a10cb254c50353908e99e13f33ca8a222ce34d2f2aa1567794b0c28993bc9f96d1224acb792f54c26255aae15631d3b0a938c55cbf1331da3447d8b51461325b89c8b34bc6792616e3143388f1062765984509326c298778ee3445a89917e3ec678f61573bc5ba3e11aa38494af8cf1a2518e315624c5bcaf8d119e7d8b70551225449d0250762729297a1a23245889d0c928cbf12a2a218c638889de2345e8b712a4c88898a2961a26556308a4ec9b92513a5e45d4611115545452b2d418ca392b1de4ec638b8a721de7d8ce26a549ce8d8cf0aa1f6d284c92a18c5988311624d3507b16e5a865b1a12aca8c72ca196aa8c517e14232cd30b723c9185553911e7385a8b70f67785489312a3bc33cb50e759c628bf0b734c5993718e272478499f61475b4699968d82652f2d24e84e4ef2b2324918b718a18a948cb55d0f))
(br 142
(k 9 29 0xea34c34cc50d317499a723bc494bf10744441ca32a2594aa9350931de5a8991071966386999e2ac3c8b325639c4497a284b28c930213428d251620ab3bc8d05b97a838928d11742345e94f26641cc70a312539c639331da604688b11d441c9d9a613641c5b93529e1dc698b133c24cb30ef26a2ac698e72ec17468cbd12618f2fd951423245888396e20c468ed0ee53c2acc7166a58cb1521a63bc2dd251ce2cc54a2e32a53c999172222349782f4a33bc808cb3151b0638731664dcaf85715633d3947c13305e9dec0877a6a5194f34a64c2d4b128e2f28393b1664bd1b0e752c52d3f0b12ac548bb19620e5c4559631525949a95117627ca48cb16e4bca593f34caca462de236cd9310c65949494926a614a395130612ea98ef2b241c4cc56d250c52dc5a99b4e451d3b0b716f264659072b230a4fa4614d46d0108d8ea1a23c8ef2f20b50d4b111a2362a8c512e4989197e26a48c5d8932562dc779562362d420cbd1de2ec2d4c52a25645f88d14e53ce738c53434c4489897e9c9332466041d43c88d0ba1c4919950751ccb118155459c5897620eac86592e2a46245fb0a0eab286598a09b39d4b43c2d42a2559352aa9585d276494604ac8932762fcb79462a24d44ed9b13b2fc6285fa724ac66cb724a296ac85f84698a8b85b9526584d83aa56314494b513b28d8d097a56265530b51320f69a90119245ca38a996e41c45ca59962627682ac615e43bd3313b13b57ca392f1a54dcaa8e728c29ea5aa20755d42345522e3b44c925162634730a3aea5442fc2aa6a0aa6289a9269c84d4aa8ea2d42685517a3242f4b71013143d0c52a51b0991ce11a5b8a598e2368085eaaa162498bf0c54d43157d17d2964eccb38cf7)
(br 157
(br 156
(k 9 30 0x1c42ac950779de3ec718e71469a892b1a18e6999f0933147534a164324c6891174494bd055a6a2da338711922c49791132212ad2838aaa1684d4628c93023a8911a422450ae2067634688ef06647ca892526aac8e29712226b4768b12a2244175a54c43d03ed6d2925c4a898d0f46999e0a11d4aa8b117a22cda8ed2621744d09553434428d552224a4538fb2561a40681e8ba45c4d52529a22ed28056144682e82e9321ee32c778e31173ec2654b2546895508b1de23c29a4a24a3d8929ce17a2344d0ab1462567d86306739c9287d9de0e2266779c61de5f8958cb2e254c54d1b2668b8638bf12a32c979663a85f92f2561627d9852a233cd30290a1234928648c2142448c0ae20f658451a6a1cea887da221524984d467254234548598321cc268aca4a39c9f3157503d0d211628d31114146ac877a22324c484d30e3ec324a1162099254a911b4d41d5011353441d4451171a6b889aaa20f753c5f8d317a1de8b8a314e344549256152d0658fb2622ac4891a23c598712a2236928d10604c946c234cb1c624d3511734c2352f09f2a26284d4ab12232428c8d1de34c11aba9a54bc2ac8f08b554a10bd2663ec3dd170c634c4f88911a28467935254550551353bc4788d9461a6888abaa21269889aa8e1467390709513e2fc2aca3314b5)
(k 9 27 0x32c9a9961c4e31660cb604bb06765498855a360e21de4c92620e9b83397e4ac13277a2e12a8788d9a617324c4b93719641c2b91723c17eb885faaa3146495114e27c4b9470ef43c838878c532c52c9d16a3d88d9071922649f96f22e13352ce315663848c7697726e24c5591721e2543bc9928e1da83a3632c549296345cc8799e1734949492318e4dc4cd4b20e4ac8b9f61c648c8f93719e5183eccb262635590baa36192629311da56446a5e14926a325b32461a41c4952b661ca78549da1c69f8ab22e5649492b1f62cc979ce1920c926e2c4a34d46589928e5642924d51b23418e8fa9a11a8786051b33c32c76aa219e838c0a52196c689f0a311732c87a560d15645593538c41ca888d946498548c518e39c32d2b16a4a471a5e0f63244f93312541cef3dc554b882a52523cc49591f64bc678b517524669929058952658929461524c88da6a18e2967796f1c64bc678bb4441c62a55941c52c222389911a6b69595452d))
(br 152
(k 9 28 0x979f609d17a7d8e238c6293517e0c65bc738739ce54c5387397e33c979921da7b85fada5441cc598a72a63dd390e73145a83bd531ce4187da2e1171ee39c5a8ed1d5711ec0ea3d8b517e8084a8b31de5ccbb1c68d87b9111de2d44a8e34cc26c6385a88d18a25a6494f1663dc548951de739291392363bc9fa2e0f7324bf12d4043bd331652eca387d85a8c52522a492a5e7191e18e1751265944a83aa6a2d4e70b53dc80a362229687d8489de9189793e068a367384d9de4e45a89f18ca384e49338c2f47d8e34cc20d2909a89b3dccf28c26c5d8489ce4b4a38a92a248c9a8bf1733dd2b076a4a2349f89317e252518c52464ac718cf11e2369789c92a4d4d303d8b096a4d51b17339ca392b24627d0f1330bd494458b10ba1e446c509872f2154978ed2563185e96a0e346c639331ee68854a5225287877a2e1766785088f24a6996e2960fb33c69a362d455888a72152928a5a5a4ac43d330b52dca389ba4628c4d8bf12338c38cc513307545c8d8c51592ac768b70d14d44cd2512f1352dd4b12522e3d8e33dccb)
(k 9 33 0xaa88f29a2644e48b91f25655cc28d32a2192969231394d45e4e885517a888b4a9a1322e8e884a272878ea2ea4e8bf18a3bc6993f0f20d4508d12e2584959235d40bf444b8922aa88da9262494848a6a17e4fc94852491234c683493a0d28d83a9a22a45e93218a4445d05f8ea58b522362723a8688c7264478e226a274450c5132524a892326a126698bb0bb1c49510112234d6511115261434c524ef244689512ca314c4a0e2c21e45f8b112b39c718998cf4444d4d149444424c992d4494b71072220ea25446d174e44fc99a4a4a439d372564d41546996e1891ecaf8e70552dc3bc5baa616e94899a0e4dca89353dc0f68d83da2e4a4bf6042ac34d171554a4ab9510fb0b52aa4ca56272a394914747c9f9652a62568785bd1120247cc689d1da5e4284d126e5c4404b531e6841557d2a60f74e58509b1c6a38baac22c29f965175302a495146c1f68888daa654446d2b1c634c9482f511142344af85d252978bc9523252d04e471444a39530f61e4a49992de39c638d109952c9b8bf252584778f721e6049f8d34d56d0594fb45c34c5b9254bc41ce329a55ca894928e1c69f85bc8ba22959351392568f895a1e22255c9f89696e57ca88ab26e4d52317e2562e24ad4b26e43caf9170f61dc679533dd59))))))
(br 77
(br 137
(br 123
(k 8 20 0x14b0ce5ba72146b196f15923c296959da17aaa93f26e19e65852c8357c11698a0213a32c930988b52dd0f0ab2445b49923627213292867a6619e768769962663b8a31395641ce929162be5a85b8670ef2ac32c7714565451ad68e8678bf0992728090f15d50c214514bd3442f4c50bf1623a83b91b2d414c2791623a46ced05899e2d45484f0254ac5ea4a19628c5f88b1c609c2dc7b0c61d44a8c5152132638ce13248854809d254e4a894b0f64a44b88518a2d4718b39292dc28ca191b49c46d2b39d4709917a5c44689999610267865aa22629f93724e4ac9489312b2dd0b)
(br 135
(k 6 16 0x9995111b4c49392b31254c948429a251c508b146c1de5e96a18e4c8c94e44e4fb09948c1a257ce726631c678994bc46c950c71022ec9892331433cbf08532c48cd3)
(k 9 30 0x4bc53d252e64a4d297b18a65cad87da8e52caa96b0bd18e3366789f92f1225d85eac60d24c8a2ae22ccef12528a8e8514648911f69790b23a49815cc719e5195116910b3eca38912aa474b585b2962ccafa862d62dcab0af99e6985b8cca8e5ecb79af12258c6993f2a21ece303a99e9b823c392220c723d2f1a22d410c990ef28c30a67a6e1567185186397a314e70c722c2ac2645588d16a2c4e719c126738d124a2225183917633c6997e2224cc698f60554cc5f93f26e1de39c4598e33cb712b1834cc6783aa4a1de39cbd325391650678ae2224186714627e97a4a2d4688514ef4cc106678bf12e31ca58952ca3445a92351c33c558b317e3446312f17a5b86398a256af92908899ea182145196e10a678ab2524bc488bd0a1a4a2f4c91894042d4688cf4e44442fced58c2f42dc67314404c739c17e31cb0a8e404559110652dc5093f1de1ce678851454ac991252664dca386727e24a5b9511254bc94a1624a39c4052f28634c5d9f69386718e1d47db8e2ac5193112a4945a95118a2f444477b0a12f324cf0b15bc324a9133162489010b71a263c9995129e11a638fb26250ca593f2de498a58fb24e598888c712533d65058a5e18e6791d0fe2d439d43122a3816e499de314c3847106594a397613933c5d91d1061fcb386718e69822d4724e50c9f9370723244994f18e3449280ace74743247796e1ce3d8bb19e34cbf02fd4508f5bce736e2b62dd2f13920c278bb1313ec2dd4f2862c6938494978fb29e49cc9176679010cf4741cc42a564fc6ad471272cc45aa618f2dc7388b1022544884c95251c4e8b116a3142dcc90e71065948e95128ec18778ea2ec699c68d85150b2524aca894326e19c4796f24a2c45a8a32962ec4e54712f46c3f95f1da22c5f92313f34ccb)))
(br 147
(br 146
(k 8 27 0x64854ca31769782eca333c41c564719911322450b2c428c2c4bb20c26e678b74cc2dc638f217638cb30e329c236679de2661625d93e0cf1022c4b1a163b4a39732223bcbf0b113333c33ced14e2664f8e32366982791d23642c4786716e0ea1ac2599e2fc4193327227cab2862161a65193f2362443c94b4ac4bc1e5472ca2643d8e30b331c538d313957c559f60e317e2445d92b42cd10b312e324474ab23631c3f8479911de51828cfb2d22646891d1422ad2f1471928889599e16e18728cb11424442c51b19e27c5652b2ec28ca18bb2221ec8e92f2ba5645997e738678a71a22d42cccf2965e56b1061fc5391d18a2c43d8ef20e2588f0d128c33c811da2fc4e4ac96e2b27389593946c58d0b047ab2988a192b51c25ea391d38cf7)
(k 9 28 0x4b458885a2251ca78ed266344b097d1613225a44cd115342c48889d38a5f4b08ca25a565bd0bb25a988acaa212a26496b1a2b2ae8a68c91621948097914e2fcc694925a2924c95d1a2545a514323c6a4b70e72b212a7689923629c33cd313a38c29c4c98e1c655863a963dc4c4d1083896a3643c991a62a4ac9432a2324129311da5844e8d12fc5446753129a4cc688a4a865e8588690994b4b706914b2f45d82751156450cf72156504086959498a520ab5653904c90a404a888097a2ec3dd590a12a41845517e4bc648b136a344caa3a0589763dc598e323a28db509896273860ce32dc1247b09f34c224689392925e86911d0bf2dc184d12da1ec4484a8852f434b4a17a2dc91ac209e4bc9189513e1fc699561232165f8b7156284990559624046893117a9684bd590d22dc2a94d18d4c48d92b0992b29691d1daca86991d0e748c34d512561ceac9332168896a0a11c64c85a87f1023248095d17e20c2985aa567385f8b727c948889461928395924617e858979332026388d8e34c45d89594e256878878bd34c29c14c9f15639c4c8693ecc54fca38851663dc989612024acb395326629c978a38c738c2fd0b12e27c42c12d1b33c39cbb19256450c5f871a361a20f65988125625e5e8bf27e09e559ee12f47427a461c66484293e0bd38c539672ec3b4c72162162cc418c71922ec4e99e5b88d94321616e71868ab22ec6491e10648c648918f64747394b2b227ca38e33bc2ac5648f34c51c8d9392ce50c539f62b229a5d8fb0f61628595f1514744892341d45))
(br 152
(br 123
(k 7 23 0x4e5251464a48790b2664ac33c2fce746c2c5470c21e4b52b2244348710e6234518a112e12a5488b14e0e42a88518e314cb14b25638c8d89fa661c43d89ca4a55860c8b11d494a195925225a958e727e4bc718589a251c46c5aa1e0cf344cb14742c2349f2dc20c2fcb524a10a4887528e27c2c51d0b5284594a3097a5627ca399e4e451c8d0b5254ed)
(k 9 28 0x518c716e9989699e38d0b0fe53ca892912513328c5887f48c48ce712a47428d3927e13a2541d4a316a2ec4b53f11a2c4428b589d16e678c51334e51107794b494a69632a250c9c89c92d19e7d8ba92e266718e70fe3d84fcbd96f444b389721628c99a5607b2163b44e8b728c468972c24fcbf0b54bc2dc274bf2961dc9b8ab15221419c22c8505f8f20ce4596e4fc29c7f0bd1c42d4254852ec2dc32875156589ce2cc4bc12aa693314e50d1116e2fc14e778e72864ccb287709e3d92533c39c4b4ef0d12fc678928f2314809332ca638b12f4488791422742b9651a2254254bb1011a252c598c74bc3f84a97e1de678638b126e7d839c7f12a3b4b392f2663ec2f87713a2de588ea19e4685f8cf11652c978b318e2dc9c84f152648c528c3bc5d9112ca314598c727e16a0bc494ef2ca4b4a196e29254496901152314a1a462de5946393f1d4e311116e1deaf885296296639370fb4bc3bca90ef54411a5b9c650cb28c553c296638c516a2fc3bcb71a216e9b92f14f2ec80880a7e85a361ce1467796712e2fc2fc8b18e4fc4f94712d4cc222778a917e2ec978ba9928587d867a36a185896e0d11f631c5f8b70aa4fcac94328e2a5754e43ec7389f28e0ea3bc1a85515625c5d9394445b9c62367685d91b0b752c638ab13e4fc7385d547075324769591567d98d0b72742a89991b4e45f92f4940d62365197a2845b89f06b2ec2f56509f1e4ac90a0ef2ec2cce712e27c3bd332022fcb50bf0a631cc50fb4a48f03992f42c5183a99e48ca58970a331c5486790a18e628951da22c5392b27265849819cef0a72ac9289f4bc719232662544b8b111b1a24cc5896518a2d44a8971ec494bf0bd19e29c4190126e5192b1966982d52f1965945887511b25459ccf0cf58433cbf07518a9c89798e1ce4784aa962367d88d94d3bd0f))
(k 9 29 0xa88ba9de59c3c9331670cf6145890128e5b94f08324c558738c748c9f85aa8a26e69a3627c0e61262f4ef2de8d8b10fe27c678639561ce2d4929762465cc518b51764e53312354c24cd30d324633cb69492ce4dcb794566c4b8a920297831d1b50c2dc5989f52c3bc51cb114f12c3bc570bb18c499430d627ca98ab2524fc5b8f246c889492725bcb687f1232e2444689ce0a339c5dac652c2153f1562464f853868a4639c5589f19249891a0216e628d32869789738c4bc33a5616aac81cc39d390734dd1b13931c46c9b966236a18329522365d92925634c4b97e2466585d83f8bc97e0ea678679a62d448d510cb19e4c8679da53d1b12e0f26383f9c616e29a5192926e51c919de27c2c52f0a3445070b729625c4f95118e0f29194f2a629aa185a96212334cbf155564c28a1aca29a77868a6e4a45553319e8782561dd25564309292be0cf564a69714bc5a8a712953cbc832d7109f4bc6985ba52998a293724a2d44296f15253c990cb52434c524bc8cf32d3f1550b5a9a9595929253c5f8cf26e8085baa21335ac5b88d13332c9f8e71334bd391a1266a385b85b932266598e731a8784cd2f12f4943bd292a22be9c98715151cb694914e5bc4945ba9e2fcb38f61a625249a0e0b72f42dccb16a166588e717e3142c4cf0cf2841fcb895f17e314aaa9626e31565097926a4899a8e1552ea5245aa5e8084ccb70cf4052b0c510f33c8084697e10abc8b55451b0b719e3b4928a912228433cb116a314699591022fc6594602f02f2dd2f0bd3bc949070fe17a5389709f34c45858a4a20e4bc80a7e20e25e9291b1162785e95613f2ac3391b12e29c5b94711628ccb38cf7))))
(br 72
(br 137
(k 9 34 0x659374e44487110a31c31cb32be54c3bd2f0aa2344e8a312a28432cc90cb4cc688659da2f419624cf71463bc718bd25e858858319c64787193322e88877888a16938b585fa9e0574ecef0b33447692f46c19277853102234a18b12e62248d92f1a22f4659f61de10a28c42ccb24c719760630bf4449c97a2c48d9a60aa2fc264ef0a931c5089d25e8781a82092534a5949a8111f620c659625145483ec514b10d43a8ba0ea4687782f48b0ea5f8591f64a8979a52ba8781a92609517e5889925c2cc850771922a8479421a64e85f85fa4a5747685e875264498b11763447d9463d8a291148c179264499350aa2542547b22e5f9231da1c45e88511b2ec32cc91a21253bcc70768c245c918531a217c4a88b24e6984c8cb23697824aaf9ee49cae8852463b46894b1a651831cbf1762f48b937166274458672be34c648ed12a32d111851ee2cc5f869aba3248f131256264809712d248c8f9372a24fc8892f42c4bc85a660d34942a4cb10a22e88847932344971631174e43bd1b26657cfb2ac27224e1de51a4a094a784d26a1546489d11a1645487312a0a346ca795d132459172fc3885985995624cd1045a4a53c8b8fb2a2514768991522ac4a97a1a22642acbd1fc2ac4790a1922aa4e4990c62cc428714442cc4986b0932ac4949d192143494bd0995145089a9522362ac4790a11a2ac5e9166384ad25222214970b30c65ac4582e8e21fc9a85f91a2ac4e89329e254508989521522ac5989d12abc8a288f2625882f9da146649ee43ce7)
(br 147
(k 9 24 0x18546c2ed5104298546c64b1a5646752d2ba694654a689894d46c4bd491321e42ccf72a211b264bf1512c4535692b212f264d15142fc5d8ef12d38c698b298e25c4f8b32ba3a831da12ba5a4a68ed35a644be9590ea324a8a72145276214979763dc688bd17e0972c4d341c142308c920e27cbc9a51da20e688a2b2a27432875154236738639a63dc71883a7227213e739f629a978b10b31a24c8ef0a38ca5f82e94e5183f8851661ce2fc9514e17e838558ca23438cbd09892a77863a1610a69a223321325452d1a62c4d29690acb0a5a446d6d4e43b49509d5342364ca8a18e1ec878ef1022a877a22325350250b3142518bb0fe588ea075284c7152152328478aa18e4e84ccc721423d0b0c734c28ca70ef23e3244e869a6239c638a727c10a559ee1de2ec810770574b122e7791f2ec538778a713e174a904b3dc27ce713a0ab28cc706513e7692b64414917647962224324410c927409f274a38e714ca31521628e869abe29cbf07196263cb58ed32a534548890a254caf8f71a631c5f8684bb1063dc699428381845652d192724ea9492723b45fa62514c296934a5e831d6b20e2043dd0b25638c768fb2fa2145e93526412b3dc9c8c734c4191f23645c5589911b39c564e30e723638c810d329c5d85cc9f41cd1035063a0e3bc750aa27c698653821923bd312b21de4e89888f45c156598e22142d23097a2165dc990bb1a6768bc94e2d210a558b20b338c31c9916223ce744525)
(br 152
(k 9 34 0xb99f62cc5f8b10ba2ecb58e729e2a49c8d314e9693723a4aca686525e3b468885063a228b8a593969438c519ee08e98e518ef4cc3dc50c479c6b282ed2d0bf51c9f8ed27217a2ac7d9331c655c7693914e518e713b22e42ca38a717e39cf7069a9655d2f0a31ee4cc6984e9de4bcb10ef0fb38c3c87b29e2fc9f92d0e31463eca7a160942a92f3242fcb28bd22e1544292f137535110c71de18e519371a239c3f92f14e2152349412f42c34cf70fb4e46489523d4526a1161de3443185f28c9f92f0d13dc998ed29a1fc31cfb07b0bf3bcb30639923892b0ab1668885fa2e1ce508518ee11a5385590a1461dc958a72a2344214fb2ec3ec778e723c1927782a4f72fc3ba1618e1465f93a13a24c508a928a29c329511a2214e30ef34c23c39c7d92f28c2a94522e11e5d8950a922c4985f9564ac38c97a9e1ce768739a212a38cb32f411eba838cef26e11e7387713a9289316622e4a8649ee2343dd350ef34c3bd331da22e328fb09529cb146c13a9a92d34a1749c8852ca8781fc85962514428550592ac4b8ed18e1c6688a710b0718ba9693e14e345350769ee4d45f92a2ea14c4a92f3ec2143453543ccb)
(k 9 33 0x514c29561c659a36236a584ca563244b8a1976156658508a70bb21507077aea1769c9621da0ea588bf13e69832842a0e47c58951117154bab4a23e132778a69672968ba660d30ea8d8bd34a6342a83a8f6ca846cb117e2a5650cb43c4cc264508a913e7790f1ce15283899b8a13e53832d752c5550649de2846889714e27c8f8711ce32d3509918e1325f8cb12e4cc1c54b20229e738d320e1651116f17639c638694b14e42fc5da8a1625e9672660f6a58839960ca548710aa1a6428a10e33445a52f222928344cb10a54c768bd10f2c4559351393bc739232224ad590b114e0d44984c8ca34ca585527e1c45084c93e39c4b90f1e446c54a3629cad9430b61d43894d2222cce71623245d8e312e47c4f8ed1234ccb280e673a364cc9da4a1490f247c4f93b2fd3717926651c1523bd1b2fc6896f13e47cc71252ca17e91a0e24ac684c8bd15625c4f90a26a214bd89f1da3bc9194324a41c4d5334bc9589c8469c66587790712f58cd328c24a5488d0652640dcef0ae1e4108328c638c494d329a063264710bf166268126588ca2e80dcab14e18c599461528381a8f624a4f98d2aa152428a89ce1ce2aca493b1a624a5646982d0ba3b483b0227c7188d0855c4a298e24a4d43f89f1a6174a684d1630c23b4acaea0826386b11a404428711123a82cc852362a4698739464bc1ed0708524ca397a03f9963a8e7072174549070ee25c458a70d327ca10a896632c550bd324f7))))
(br 123
(k 8 23 0x5186889933c9590b09a9325582e91e1467185eab20e4408ed133324698bf45cab20ca18b313a23e1089c87a4a487895aca21eb08a192b11a1a8358ab23a678195390aa9a8508b20bd50c9c9920e3235551310ab2342cd5303e628a595542c1325590b17e2867692b28cb70c71a2152678679623145f8a185899e5b8508b2554474bd0a32742fca7a5616e1da3a91e928404cf23a224418a10ef314c18629ce18a4586792616e2ac499252f4132598ee23a7193b0b723c114928b313a28c6885985a5c43a8390752c45e85d12a33c478519265f82ccb70b724c4d4a30a6116478e33251b0a317523419ca90b15142a8850a29924d4950990e21dc4a8a315c1fca10bf31c62828667ac2146328d12cc2a45f9262ce40555064abe85849855a2e9584688b166878628a111e2cc858991920f42c94b2dccb)
(br 135
(k 7 17 0x1350b74e49784a99e4dcb3861c8b31c24d2b2c616e5f8bb12325e698b38933ec2cc6989325e3bc9d8649ce3ecb3a363b8bf18a254429332a659c4c85b9ce25c4188f18e22d6b0e70e72dc5faae1324dc2fd510b725c4bd5d14225eb892911e5544594b27631cab850cb734ccb)
(k 9 30 0x53cab45c5a8951621dcb38931112ec45cb70cf5ac45d0125654c1de9c9250fb4ec4e84e4cf444b5a6629e266779c623a3bd51151047a2e9c945246ab82dd4f22c42ccb08599e9b89985b91e58c34cb326e1666387d8ee2663ecab0479de3ec7192616e2ea8e9011922ccb18f21de4ea5e13b0d62a4670a92ac4a4b739c59c5babe18e1425b9530ba33c32c951261dea88a91323f87793726639c88893216274444fb0c70ef39c990ef1fc7195f196a5871822cb734cb18c708d32cbf0ef0cf13331c324e74bc3bc7925648c42d372a60f232465a960e733d512be26654c9b94b21657c9596e0ea494bf0ef274a30b517e3b417e7389297a5b8d30d34bc9c897ab6404478514bd38c2fd3b0bf5bc38cc905f87396eaf95b1c6688af93916e4bc649011a61a69b99e0e34bc9b8cf4cc4ec8b097937296274479432a64044196e59854d672de2fc6997626e4cccb12f1ce7d81de5b8ed1ce32e67a5e2aab795128632c39cbf2964ec930559811665b9112aa1fc3b8bf11e5b4b29511f65ac9b88e9a64ed4f0b71ce23aa897113217c8095514b4ac39d430b72cc3b88f25e2ec718718574ec4bcfb12f4cc514b58fb53c44537196aba361063ec1a4ef15607245c5e9112ae1de929920d29488093a2029895113b4749b92b1c64b85b91715139ca78d10b738cac87397e2366788d96616e1ce9c9292b2574ab8a913a34845cc0a7233c778a9252494689571766387185b9ce2ccab8792a28e89720224a2aca989a859a724ece72ae3b42dd330ef25c2acc726e48ca319617139c5b89ca76152928972ae16ea19950ef45c4753726620caf92919654c91a9642d1f))))))))),
(br 97
(br 135
(br 154
(br 121
(k 9 26 0x5559708e1cc11c892ae49c53ac22ccbf854c9d47c9994923a1040a115d611329b8b781dac25251b0579273ec4851f236143225132de1f6658299662368889133450cb7a9610642cab9472ca544598a511646d311490530ed290b7959286b091f2223288f84493a0ae29c534814dc674652aa2aa0ae9bac25245844e9f60534dccea3a0a60a62bc52ab266c2e82f19613a5ba622260a61556f11620c7d8a72a2294a49312969489b82ba423ec899590552d45788226e69ae61274dc65c9884b8be244238a11660652dd3744c44d4314e5246716309dac262c1cccd0ae6241ccaf1064dd2104fd613369089944cb494907f5443393307f47419d030fb1964749bab23360ceb0a5213a19ca19594c53d1211590614dd7316d3345cd550894e44c9110ca5252d07311f0994dd431315843351b11312a1d82545309429c528ce5643ec8fa72132295290a716612a2993a0992cc65859a6e1965b8bb14e3ec50d310a726e33b0e13a13a8997d0b746d9d1114b4d1)
(k 9 24 0x19e0ca6386399a19a3988b2962525887f12a0f62966389526222c7b18e2ec264b31620f66893133c0872bd1334c19c639060893ec3394e8d8b0846c993ec98973202ab82642a8d346cbf0cd1613ed2b2b20b34a4294c735c3443451339c8193d0698832bc50c2bd6112b46ccf0cf49c1c4bb0b540c5284e89927c09933cbf07f20227c338b53ec528d34dc1f638a3e0834f4688992064cc54d2b12619c2556123a49cb783897e4b8b795312b46ce709d31c2644189b8e26b867a6e31c0fc9d25a2bc23e399f613a738e21ce1c84ca720af18e7d92754c8d8679392963ec8183926624c6389724ee082e8992664f84c8fb19c5287396a14a22cd70fe59833439ac234c1c821c6318e4dca9ae61ce6892107b4f45d92b0811030563993f4ec19a4ca721fc2749f29d110cf19f1622564b419d272cc2cccd2fa1a26396514a52c52d1b1762d5110c74c4949211125650b0a68d214d2c2398aa32a3295714d2567384c94a25ac1895a521a64045f9232965652713d474174b0a6213a18c4b94b0d689834d1324e4c48f9572525a8898a523a564a190123e9c86b92b2528584086bb0647ca58e744450c6994d2964f4898af2b225c8e8c19132953712b26e58c9494d13a52c858b308b4c51b0d325220c4c98e1264a4cd2dc27c5f825cd722c5383995e324588528752441543b1870d212e528a72723282a89b89714e42da525433ca38bf13225c2250b2d435cac8812dc2d42bc730a716a4b84a8aa252a587d8cf15e4a49907d9024ac3989e4e47f09bae6254b783d2724049589b97e9684092d30e254be8fb0971f69b83b15e57c5399a1664dc4c8b120233c538bf0810ca47499b068182c559079226408672be2a2948564792d461d3b031a6e27c5b96122c8e81fd2926e6b89ba5a1024b4cd09f19e1ccaf15c0fe45855166294498830ce2bcb3867a72334858b746ccb))
(br 178
(br 82
(k 9 22 0x13268ade948688c7564c488392645c7d868a7a0994a5711073b44dca9a8619227e94a36252764acb0227a4dd5d04748528e5459d2361e4588952564f43289d4c42a251c9da2652ccd95333249c8b9432b24f56101eb325446591b404694c489e96e41c4f5292ce564a882496219a8d93715125498a5a35ca893218e938e72622a6a182bc991ce1cc7b2065641ac9e9a628630e458d327e4b4c095141c4f4949e60ce6484d8b73344a4b107f25449c9892d23c4a49699616e3249698f1624ec6996d19a8d822caeb3a5c45094b27a61c9383593624e818ed1133064f4969ae19a4f86694e16d2e29e927296334a88ba116244b10a715e2444f8d709691e2e8cb19a26c9516a698750ca1cc4291b2b252c228b11e629c174bd03d2544f85b95e2568189f99a3fa6e9c8698a59173ec4c92713e4ac23d7109926c858479172dc22e6994b2464184c91d24e4c4e7058aa62e255c428814dcd709b93650c8599614b2744d893932ca87d8d7262b084c91746c26c4f8970e65649193122e5848d84ca1649c5787f25454ca193f2e63243f89b21621650caa829c65474a8a6e2b226ca89372744dd2715919a98961236798838fb0f235c334990d72c65b49391b102564a590326c2ec5d0458c66990b31d11)
(br 90
(k 8 21 0x16260420841ca125a4a48d94d19a9c8508b15c44e46915926e604ce8ac92b5549389ba9a585110668a9a2296999302575010a6882404aa92925aa88948cd2ba565130a68cd4e54919e5cc9da6e48cab9030cf46cbe9972c22e67d891b3a286c8847aba1f62dc9d0b109b59d4d06690a9588da2609242c5b54d4a531094962164ac9390bf272c0883889936a88c08c216eb880ca358854dc3ca2226e44821d8726e3b44f8970fe408838d31cc34c5fa6222641ce708140d1d)
(br 50
(k 8 28 0x1e97e8e91120232a969791f64acb094918159c4b56d18e16d1e44591d10a49ca48d4aba5a4389292c29e89692a42c9907916e35c9d84933a2144a9672264a4b093a09516e21438a22474c09c51e6584899394c4179714d48d1274249613121c440841196604a88752025244491d272ac81c4693b45d821c9e94e41c4c8bf2f44f44e888abaa587d93a26c8d92b1965a43890b444ce8611a2404a4929051214b08bf0ea1744098123a4e45d99a0991e62ec1e49b0b2132b38a197e31c8d895107334344cb29c8587124429210238aba2f246d2d1374f4444991310994dd1d05da5a2f440b4a19a4f43ed5d34a322968cea362d2bc88da92a98ac9531325e48d83b0ea4fcd494b12e664a89711ae40c4455d33a3b4a48d12742d68e93716e6043a87913a4aca492d19a205291230668e25e52d2265448d8412924a468981624b1)
(k 9 26 0x4c43c93920e20c358cd10218e5d91d2ce3442749708213c2e85b9372560f48389d2362046b85b86b474b388e9134a44eced1225085b8c39424f89c89b252524b38fb13e444871312365e841d132161fc498cd13e65834850a3a23a9e8d1139444438cd1f62444f96726420423a9e8c719a4c91b0722dc4e84e8d14c42dc4c96723624446d1d28423cbd29c08f35cb72ee4ec9385bab2334b191b2222747d89152c1c45f89709594e2ec9991713e0d35652d26212d29c5888b444730b114e25ccb0a749c26e9c893a224c46595f1e65785e8731e650caf8d31163f82bc3d0bf4b4a9896a0e0f24c84f8d225a265010794442bc9692213e29c851271272bc988c91261c4cd23c0f25f8bb11234d0b01f25a4d81c511112214918ed0b115e2fd2d2924e89586797e3062fd312ce2142eccd0bf42c7694b13944d1b0b119257c6684713e42c3f87113a534b09511a60fe8d899142524812551d39d2924e40c6b9790bb162408698e652c1368399613219e35d1d25268464a6e564334c7083a7620eb68d12b219a6591e28e50cac9e603d4745885d31a714ac96d44c4a4475372664ad9d083a5a50c6884ca6e4e8968b112a3244e86933a3344c9f6129554a19695242cec899d2e2604a4aba29a2ec5e8bf09d46cc092d18e4ad3105ea522444c89d262428658f32b2204839490af2644eac215e13e5fa020c21361fcb1045254544c089526480859098962174d10af0e44c5230cd2ba448699261372646693e2d69483349131c34c4fac21224282c43d36a14c14c63ab2584a589b284564bd4e475))))
(br 170
(br 141
(k 8 22 0x4c49b84c55f3ec4dcd113f52c27289b123343ed9709b06725a798a15b457d67153226a184d85297651cc72948b2dc29852936284338af2ce21c768b10e65450716d29a4449893b2c24a89f851d513ec8f94320e59cb513b48c4cc44d3924627e8e93b0b119cd18948fe136a499713f47c63849ace20e969110674c4e70ed19a3ec9991f2a2266a196f4ac604988b7a3a31c399390854ac474d11122549d9a616e4749887f2224eca188f32c4c45b96311652c438c709b3cd0b0d316b44c9d96319a52cbf)
(br 99
(k 8 30 0x4489b1320f22c690894a264744b4992768396e57cb19672b24744b88fa864847d8bb13e2cc5384c8f62421a6898a126c288be9224c48504848f13647c918992951109953421488891101264bd03c9362dd4b06994a688598b721c2dc2942944789f14e48d4313640c57a0e6685e88890a2847111116e2ec2dc9d92913d12957489a0e1a69c841c9b16e3594a16ea5829c8512e9084c90e10a1365297a107294d10539a6398428e222834c47a0e14c4183d8bd26c41caf1292ec4854d1211c46888729606941ccd2622cc751110bd26d0b)
(br 71
(k 8 24 0xacada44485a425444982ba5a2bc3cd1311155c15d4311140450c85a3e26451c96a0e28e4c55f0855244c4898bd23e50ca89891324b4a6a7a25a484d71011014847691f1ce544afa722622b29c92d4cc1f62b86b89892d15ccb15917e698a5a721f69e8e71e61f68f89ca9228e8389911f57c35d5712d33429a2652d4cca18a389c9e689ade2a20e6968cd20644c4dcd32be4fca493927a4cd3b0f31064fc968899ae11673896b422b2c48af11357c8187d91134c5651f1115b44b54905ba5a4c89ca9a2f65b48996b292838588a719a57c428b514a18cb09031ce524839134ec99aa60751392d51311329444d9516d62c6884da625dc4f53b0cb42c5b8cd16d2763352d1072fd29)
(br 148
(k 7 22 0x16a4f44c8690e21f64299f2ce1d48e93b0b510b294cb09952cb687d8b129643858a7207141c1fd3d2625b4a59e62564b4a894726e62cb699d2723cc8ea420b52047d8692624e42485b94a5b4af8d31e68989b8e720e42cb099a32e1424c85ba4242cab8492a234444d9d1625dcb684c99a2daa68698d5ac6b0842ccb4c444d3910b0994f42852126621c295131626bade162264344852f416a658710cb2dc9e94b2ae4c4588d70754e4bf)
(k 9 29 0x20e4446b91316e4ec999510b11212d42d561256524969890b512a88883a461072065088b2762542dcd70b739c254bf1661622dd110951fc254af0953344ec970f329c731391393cc8e92d15e1fc7554c41c2847b24410a888a72f43384f416a40a3a2bc9688892a2968088e8eaa9845a262225e866a7242c991110fb2d4cb2621215bc2dc850bf2644853d1716749d8ed28e53450d1f13d085484891a223a3349b08158434caf1071593cd490e296e585131874e45bc2dc9da7a9581cd1d4cc4850126227a4ad510459e614331679b324ac41ccb0f31fc888bda7e4ec245031433ec4f488aa20aa2d4509511ae29d6d15e10a3cc8389916e29c508578ea2d4d315c0954453119a8582049f14210e0e64f8af2543349b0b51341cc5e88a0e65383b49535c1cc9c8ea0a127c2d4bf1ae2625b84899a1a65789d94e2b8334995752d4dc429e6654cc97105a6744f56111d222398bd2760671a69b93216e7681cc98a6e9c861cb70ce44c2b8bd1ce35c9d8aa1a62424b48116612e7983ecd31cc7685b89ca5a4d8c61da15c968409362484092d62424223a3996e2b24dafa09b4b56d15947c4dd0b15357c4b5511371112963cc63d5322648c908b35ec1e69bb2e136b684088527c25497111102858e713957c4dd515bc4e44d9312421ec738cb404498242b0a7a16e9b87323e34c5849913d3b43389b93e4cc4dd511374044dd2d07d8d74dd390d31324ec3189b2c20f44a9a525a222588cd29c44c2649ba3a4ac4f96d272b78b78a391d23e798ed0be19c6b9331375444f8fb13b26e58d2d1244ac9ba1610273a862be474458af0ae10a699030b74ac2bce711d55c4dd3915316e3d8408ce2a219d6d1112726b84ac8144c44523137404988931fca5)))))
(br 90
(k 9 27 0x1534444a47f12b32c4790316326c7389d1292427989989b0fe8d91f11f08b4acb71671274850717d26e4a48f8cd42c4844088d99a5644e94926e448ac8952c54d16144c5f9011510b74c4b09532021121e645a42262cc898ac61e64e827531444294809672224850719aae84a4f30cb19ca988b2360c64a4cf1ce11f5ccb39511ceb88739da10244c7f11f20e5f88da6240d1d09b13a2b29b88117e2241696d123222b088fa520cb4a49c96d3345e82056d2644acbc8a8ac2102998cd262bc8a1132204af91724ec698311b42c32c5984da62b7895ae626e5453917954c15e9b85b91b4c49989927232cb39172e64786cc5b96b26649dab2e6948b69312b28f85b5212254d11b093a9a68481ada48c809372764449993941c34c8d8cb23e4ac14cb711f39c272d09111626445b8cd3cc4c50119d29a262b696750c5b49ba0e2da94a5a041c615849c92b23e42c939a12ba56420ada6f44288125a352889da076a52ae89890a26479901222564584b695910a6948595f2561545785d27e909892725bd810898fb136195390934a48d90315d6349891123e2de8390125652854d3705347c5894b1371fcaf9670b32f24dc58921102898ed17329a26c76ab21e65349193b2be544a991b1a639d7111b4c444d03475b504ecae87b3ed4313229a2da47c5649dac23b4af8af484c6a4e1cc3288fa5245c4a52314d23e998b6a0234a17e5ba6209b4c4998cd2764048f8bf14d41d1b0b6a864fc9993144c5b4b58bf1da48cac943202a485e491a0e5bcb8883aa26249d94b266236988a8a262cc88a3a2362525b89931a44c5853117e42c8096f4ac0ed2c4aca9a7046452106a1a4309a12da102334992e2132564a109940413a8392b4445bd314b595)
(br 82
(k 9 27 0x21448c88ac29895f20e20e5cc4995f21648c889172966a49493b48450d33574958ac8958f65754323e4cc3395113331c35cb7136888bd2fa57cab95325210a4c49491306a1947d8af0851cc28639ac24cc1cd1f3cc2265b93b17a34d2307d9e6238908b092350c2152927631aac8b112a2c24449d95d2064ccc691e31a3399912683a7a1362dca89530c741d010a1aba3cc8892b67444c252b193b24641c4a513091ac2889910655453d12a252668a5afa42c99041d6f26406c18eb78f220c4790b27e49c62cb795d334b492b08f55c10440a42202a8a2213a4c49995f2e25884f4994a422c95079b12a9a5a19a4a48993f2664049894b2c28d844c45c35a6e224638a8ac2252cc89893a58c50caca961628884e9f625283aba1542e8b092a3348089b96112b444799471274ec40873a4645c5453107f4a411126c6731c4444449930e0ce94868962222819131114c44493a0fe0fe45cd715350c4b894936286838aca3e48c6388b89b39c4c5030612c418c3f9311748b4f46245b4c893122c2e21d4d71e63ed6114331c1051725224c2c245a0249d2107dac24a4808e70922224c8d12562dc638898c632c9b893a0e578989590c744466894a4240495a161911362b25b8f324e24e50d394f48f92b2e24044f53113d4a42a65891154441c668aea7a5b46ba6e19a5b50b0458bb50c85881254204948c74852d15114310b254b094b15eb687f2fa44d1b0d72a22a2a19311314b426d6919a09b4dd5910731c8d89887996e738484838b731c939570fe2bc9b9290af3ccb49514f455ca58812365b4ac93d13350c50cd732c31d03475a5)
(k 7 24 0x2220fe9da76a195907f48c8b95f1cc4449b1a649d3d2361e6239812d22c2c6823d111a6809490f34c44449f33a1e62a24f8bd9335bc578768b08b14449d12b26c4844e88e13a4ac9893d4044ec8882c4734c51b53408120e26c57a7a4acde96b12b3b4938b6af620e429592469093333a4fca4aa622246cb693213220e5bd4d22e66456466aa61324d88db162a69190b1072562042449d16629c4d8af4442749f0f32224f4a48af49d2d))))))
(br 129
(br 105
(k 9 30 0xf2539170cabf89d2c252c858812462548985326435c8705e22e4fc970be01fd175fcd3927494c713f0a624e2f467296254af90b33c2b28e9232ea12a8b93e2464d40a691a4a5f80d69f8a126485ad609399e928f60ce4dd472421211da26ebf9392262ec5389399e54cc586baea929492022044991e0d7494215592d64ac4a93520224c4d93f28e4854d14712649c539552426ecb091d2b619e49c9193129a808b08a719c31d670be2624848e95f45c264e3a6e2024d84e8c734424c9087313659c2f9372be1fd2b13711e49c8b97e8d82f42fcb116a2ac528854dc27cc713729c27833a8e0fe8e85f05f93e2ec528b52fa2144991d2a623a538ab4fc18e18ebfa8e2fd750bf59c214cf0a72aa35c639011314f44c54724227a9b84597e0992fcb505aa6e2ec4990119ec591e0a72149386394a2d49aa361395fc5fd3d29a154ca8bd0852945aa2e09d23c494cf1ed11022d171426b8a70d727ca89472f24d45fd3127649caa88f0d74044d91b25633c1ae9f92714e33caab361274ad591012b2ad9e60a523ce3856c7dabe1e69fa4e24e898538939425045a8b114a5d8a2ac627e57c5f28e0a6b36478338b11425dcaa95b26e54c8746c4fd7f13f4ac256cd8a51426b8565792a24f4b18d728e11e5d84b14746cd792b48491827a9f9f646c9196728e35d1713d27e4982ec8726e5246b89727a534a38bd14e2742589322e48cbf92b4040d4358a111b24c8b8b52728e8bc859d2b16b49c9c9132aa45c919372364c8b38ce0b1136a29ae16424caa91e5f8294538932264798e14e0b523ca98ba3ec8d890a8e22c4084ea56116258931274441ac50a3a1163ed171392424954133d07)
(br 133
(k 8 23 0x2fc67a6a9aa6e21c4794d2ae8d8bb2564ccaf92728e24c638638cb26e8088f92e0cf32d2110135c5048d8a297e2629091f45c192b092b1ae2744d9271262646390a15b4844dc6ba6226e93867a5655465d1f0aca6a514959612ac8d8d13cc2fc6b8988aaa3613e938aa8fe2cea09590573b4be8b3a9a13e63863a669b89599e13160495a7e1554c55d0bf256ba8564c7236a3a2219f4dcad82744fab28f87999e1e6b18cb2560ce13a5892123e584d706723e26d1b12728a6045fcaa8cf2d648c959210995159915f6ac52d1f13b46c49d632fc3168f863ab219d750aba3e262658659ae2cc588b19a21965f85f8b514a27c9945d25)
(br 147
(br 128
(k 7 21 0x839234dcb69531391d4ab9212c231c2a99513a27a4848b8bf0fea28b523e1329a89e8f226a12a4c89b17a23c838b514a8888f9112c68e89093b1ae1fc9589da6e2caa984ea6a58c5597f2224748b84ca3e798838cf1464ecb5889a8e2d65f9231452944dd3122247d1b)
(k 9 25 0x8e93712b27e20e47937494b385294e4d44dcd711b13b2c49a99e1661545e96732a28d610990854e444d110fb46c29cf309b21c3446b97325626c9b9462724445391e08f46c4f53f2264dd070cf20e39c4fcfb11335c4f09d12513a5189bb0e10c5582accf19c27867aa211e41d571074e433d11137156b18479131256a49b91f19a474889310cd34495a360bb28447cb51569f85a93927e2ec9b12322219e8d9571e60c68394e1d851c8f14d35c2f51123a52444448d3728a5386b8a74ac5348d95128e48c545653ec44c908ea1ce3ecb50a708e2bec189299e1765a93341c35e4798f0821fc9fa6224a624a496d47c5166c0ce518ab14e2cc958cd2b647c3349091f1422d49a8a54dc4a96127c4cc51c7999e25644ce70cf1fc6dd7f079a8a54d1d27248c2262b8478f24f5870a894e33c410a89ceaf8359311140f29ba3e2a27d823c4dd1f0fe55caf8cf1e4a393931c23a27d250f347c8896158c36e88a7e1e6a48b189b91ea293b322344b697924655ca49413ec4955f09f13c595872ce4f419d3917f272a889b8a11f69f89fa3a14228cca97906b28a928a733c58ca992b2728fa0eac89a9132562cc8f823e4c91b2445e8710553244d46919512288851ab29284c96a26e47c5a8552b244caf91e26a66855847a921fd3111b2224a828d1b5b4444af9da2922649da7a2360815a5254742d64c847a36a284949d0409ae4f8bd0712c41ae9294517a338590bd21c56c4da6e2ce8d89c91123c28cb512e12253838a3e8397e34267c6697d2b26448996d2825342b9111991594fc4e8bf13e58ca3898a8a53565145099494a09312ae9e89f9392c256ca28c917624aa094757c4f52105fa7a8e84ea663cd17))
(br 154
(k 9 23 0x2cc4f89ba3e18eac86395639c5d9110a346c28c6b8ce3344986ba7e1ae5887991f15928c498bb19a1668d93f0d71965899e1625142753723e11655832cab2442444e91b28c5144088895627c2691d3242229b93f3342649291f192334b30a32be7397e1372fcbf15647c7717611f0e25f90e2a6248b313f19e2cc5304897e2cc5d1370cb47c8897d28a3ec6793e08f9754948889f28cc705f9467385f926052912639612223d85e4932c25249e93719647c23ecd98ea38498519922745093903f32cd711113e32d0115f11b1d46493f17e27428cb12221ae3286394a19e48c7b19c33c9b88084fab28f8ab0d75849589b9ce4443391b3cc5514e1391e64fd591591ae8f86b8ce1568882946691d0ce4493e28e6789ba561aea289193f58466c8e8731564dc4dd1f264444c70a9a224fc919261964ac24ce746c32c2c692a6e2748d8a993716455d391ae26e35d110a36545dccf0ab32a33ce705d10e654a71665f8fe196226b091d296222a9851a4211119d470cb404398739562be6382fd3f2be32d7715f4ac32d59060d7f4446594d13f35c798bfa0256467d2112157c639494dc44c4fd9b46c63)
(br 77
(k 9 26 0x15b26658ca384792112541c809392c69b895afe28e8e85f9330fe8989185f9ceb385f89993ec8823a5fa464ac8088392351441cf3111274988498bf4840ca91a7228a5589894523c2629ba362964fca392b0bf46d1302bab24742fd1b2622625152311b2044449d068ace51ca093d2ba41c59a2626e4789b907484e754446c2ac39c3f8ae5753712e29c3d8d70a69ce9585f9963cc9f8558bf47435c9f09f23a46c1284f11e5749fa8e236a484dd5b2a659c63ca6a3658c485af28e5fc8e8a9a7e83841c54d7523c8e89f31d6d1ae564a29634dc48c6715931c9997f0f613c0fc8f0b566c46ccb1774048989292e53451cf313e31656ca897b0fb2b691858a7a5342fd5315344c60d5d17613e9588088f17e8d8a2a8e838a393324a4adab15b23644ca396d2665653f032a7e18e8d8ab4744fc7997d16d4ac8093926627c8e85fa362ac63b2226e6ac5d8992b619c495131074ac4ad1d29624a9f8c705fb220fc9b8a528e5dd1b39d5f)
(k 9 23 0x1612a6514b089713e28cd71174dca0a4233c6384ad4146c405131372fc32c6713d26451d4913d28a2fca38c72368e88d8f34fc4f52309911f3cc3ccab25639c2651b0d74fc32d5909933c6389b8c719633c9f8d723e4785593728c2d48ba3a9c831c9bab2514b395b2ea1f68d8cf0e74fc33873a2610a27c9b8a34ac4dcb30cf32c4f4a994535c5656111d09911e8d9370735143388711f5dcae97e08e0ce6b91f0b23ec5988518e1ec4fa4611208f514d723a47c9b93f2ca14a584598ab2ae5644ba2629665d632362fd1749426e9086597e4e42fd3123a2222425f95619e2fc871132224784e94a17e4b888888a564987d9472424dcaaa360d7474a7098a720a32fc8099691810a6799626e888b314e295591452c24f82651328a2728e851a6223a7988e91b4fc8088d91148c4f54d0ab11b29c29d591ae24c4a8bf4ace716d26244c4f8bf09ca46ae8d71656d42a85d54d10a265110e72a62cc6ba3a19a5b458531068d372fc8393f46d550ab19a4c458846d31254451231da1568e851a622628d89d166254650851012549ba7a1555b48e95f26e33422a421754c4af8bf27a48c4f9330798ca2ac59a3a15646c8389f13a23a22932a28e20aea7255c9e8f31ae29d8b07128e205551552143cca517527432d4d3326548391b47d51))))))
(br 141
(br 131
(br 142
(k 8 24 0x34d5f2ea509831122444d89f90e5b42395124e16e26ce30e316434d4303ca7e538e70af31c34c2f2aaa7e2da9c98f2be0f45d4aa9795144fd6f1431922c59548410ea182bd550d4a8927179164cd0a718e39c938cb28c2461cead9172a65147196e49c49cc713628aa1873b0e0b739c63abeb3809e69a8616eb388716a1cc2c85b99616e458409361390f44e4712f460d272fc32c639da28645cca98724a51418e4cafa3b46884988b0f621c388ed28e2c4658471361d4a117a2d4cf)
(br 146
(k 7 25 0x9d1322be4fd9b19e2ecd32a639d130b72c4538af94d28428e6988f1224ad1715e26c324b397e2aa3985da5a19e28eafade0ba7d91f03ec9b57c638cf58c28aafaee0ee33c63896a3e4dc518bf42c1cc76a760b12827d8d32ce0959f6489da2c29c93b1131a458c9599e2c69b94511f2fd27)
(k 9 28 0x7314d20216d535871f62c6c88d12c250461cb6941554555370cf4cc58d5115344c514d196750c57c33cd30b126e508a72de3245296315e8ba722a645ca686995e33cb796b28e95838a3e2aa28aafa462da5353f1a92dc4a94727e1ce58d432c20bea68af0a32855505555f31eb1afa286388b0aa22be5a821c5055f19e2fd631915d491b2a32ac48959392822d56d0af0e744cab91f29454c89b4a30269857d5327e33c7398f1764dc919a3093504555472c26547185f843aaa405510bb5e42825353f0e62fc9b90127248d9d2aea282dd3933a2bcab95b15b4fca09953064cc405373225bc50d6d45d2108fac633c5788f27e28a439da06328aa1a7619a44c769792ce47c5056514554cb593b13933c404bf24665527051d3f484519692fe56cd296f2da33cbb94923e3349196526e4ec7692742c24c47858879083534388991135bc669332726743484d90aaa89ca4e05524cbd1273b45389d0ca2844848f91313a49c9f94a0cd2beaa8bf2824e47d969246a385ad656041427693f4ec4e4ce94d0852744c87108f2c4508b3a922ce33555063936bf84785dabe898b692b33d454a45142dd671462aaa190b0ce15132c8f8aaabe294538c79672dc959170c617e8588fa8655d6314228e478a8a762de718519633ec47c2385191e4e47d8a122e5145158f0a33b4398b51264eccf0afa02514418a709e2f43388f9225049d97f19e1e45098e3124ecb38a12422948f8a71362dc47c518b299e2aa638c194a19e509231433ec595c558c3359d0cf14d57d452ec095624ce93926e45ca097517e3ed63276578c78fb2920ee7194313918c31ccf16a0e323c4c8cd14626c2389191f3ecb595f13b294a1ace29a958b3a8a2fd271271914ac24eb3a02484bf9392ea51caa87334d2d)))
(br 125
(br 115
(k 9 24 0x7713133cb394e798fe5446797f28e9586789e2c64b51f18e0fe8986707f286544668a110613c4996d26219c7b0a728c22e4a8851222743394312628c28ca115f1fc2f4519123884c83fa56a288f9172569383f88312724a8b8cf1464d417629d9b0be1444c8a30ec29d2d0ce24da91510fe24e544a1912b78a283fa625dc9394b10e444339354fc54ca88b18f34ac49cc714144c4444a9061e69889394229caf024c338ee5043294528631c57d1765c8992d2224a4a991e15e4b45bc93a3e24e4792b27e33c11e9698e2c63f81da260f2a281c4af24c1fc5122e2263383b88f1064445087119e17c630a30a523c888931061ec428bd14248d310a513f2c4958910ce31c508bd19ea19a216229c58cf310a264bb88f27e15e52d270c65142bc9322e19c4fc9096324e2c447a86718288811a22f42987b0c649c4a8958438bb31cb3831946a1863a5a67c3223f92d26e4acb3b1e18e63cb39532561dc438370a22ec5399a2be2be949af26e504a392333ea28dd84a0fe498668cf9762624a8b110e44479a7e2de54c54d4318e8984988614760caf8ce1da5149891326e10c31d2d33c9b)
(k 9 29 0x2be32e98892a4e4b449d350a8aae4449497725a4ac1dc604b38769a892a2e0fe4d498a6e19c4d4a709534c4989aa7e1dc808a71925185389e4a45993f0d148c44cf322e22e58833a5623e4054b12b29641832e3b91234c7b49c2969393514624d612bc24e79893a5a24eb78a8a224fc918930ce1ec4291738c14a3b8809124449492d0ca54c49cd10af38c2d4328850aa484ba8ed544494712aa44c8f15b1a228caf94d14d5bc0d15dc439972be9a88147cb08a0a020c9534889532aa47857a2e24ccd12150c4845d49524e38c45d3f252544669355145941fc93873202a28b1ade4c4668bb2524b4aa9511da4d465867146444630d328a4d4335271c6a389493618347c58d5f11e23e28e1a25189b17648d2d0a5405270af2026985190a11e57d430afa8eba843a7e26251c67044a968b8a184389fa42504852024d49695303fa424a49193f2fe345170bb0852943d93517c278a593225aa3a8a16d50c4790125a2144dd3115e14a8f917068a5a93850c9394a4d44ca8a1122869f847a4e47c47d35244cd12708f51cab89aa3e63c51d4344cc70c709d142a38a72ae5245845da86126a58b119b07350ccd1435dc28e899a2286b18948b0a8652c5389315e5245886734c50d2d0a3a4a4b4a293619a8083b87f0ce444b1a56179494bb9632ae19d6f14b24a4d433a6228e50c588ed14b44428a3899a484a091312b4d5371b3222252be92531e204a392d1a2334b18b145c5e44047147ccf))
(br 133
(k 8 27 0x49d2d4dc34d312ea192b792926a28cbf29a4cc484b79e61e69f82fd4532c13560439885515432fcba99310a604489212ee62c9996729a50c4396f4944c40ea9b8e32fd550f324eab8b79271176057f0cb27e26e5fa8e24e4fca193157c49c4485547f38c9f84f2da22d1f1270932fc508912ae51ca197f17a2545195f0c622c65ac62ec23e988528b31922ac908b714657d4b13f2bea28bb31c32ccd0e311e59c809171562cc45ccb19a1cc458bb1e69d89b8b314d2968099f3222028f9750f3334444bf19650c4dc92afa4854517e21c4c9692a25fcad9772ae5bcb6898a5a4a4909332ea57c9d8755c42d53505fa3e14c2f87f0c632c80ac61e69f8798ce1028b8478772eccf)
(br 115
(k 9 28 0x5a84dd351644d82316f17ea188eb220bf4dccd14d49c59cc89274fc26ccf03f82c91618d370d133c9f82c8ee20d7902ec9526653495ac62ac9c8a19062d42885aa4e3b41fca70732fd1f05fa4e24e59d651c64782c438a5612a4d8b71751346486490a55423cb50b10e22565597e162718428f33441463392d28652a6210a0912aacd92b0674c47f04a0ec499570b50715549c845a62494af09315357c3444995e0ec638cd89e12651ace14649c3f88b25428e9c96d28a28ca995726e1dca58852fe49c299422724784d4a58b3a7249c4392511e02caf0f61fc5fc2b26e22c63d5738c24c24c948fe4dae228c489572424740f8c926e68c1b9b724e0ec439bb0ce23c6384f2aaa189a93705918e2d45787b51c2f88f2be2da4984f055abe26c77256678aa9412a254c9a8a31a222d1f11d24e12615e718774d41fd5f1a32a6678a9a8628eaa8938e36a449c7191e14355498842aa228e57d2914323a9c84799a0feb68a3a4e26e798c926d6f12704da3a9895328a2dc9289914723c9c8165793224c4b697116e8f8588bd0ee26c2f4a316e2d42f9395545444e53516e4dc9399216a4e4aa89911e49c4e8ce0ce192aa92524e26e9c89123a1e447b461322625ba5607f26c1fd3528aa197e8994914309b8fe324959290c918c9196214e4a8648928f65f8a1a2224e66871a421432fc3b9274741a2af92b38a2fc6492315e5bc88ace0d150c958a19c6508c18bf4b517)
(k 9 30 0x252b0812912674d7979282a3847a6e29668828cd113926a484809122c82ec8f1fc31c830c726c0ee6799157c6dd3112707751c4187f4ac23c9893735e20cb713917c2bc9baaa1171fc479355549394d23a4949a83b96619c1dc8711f222bb8a71272be44c9aa8e26ab0850a2e11320293a965788f9a20b345d3706722623e1987f19b24e289472de32e8094d1374744dc54c8f5140fe93b0e0f22644dd6f0a219c9383e13215e8998711c24e28a9623e23c57cd14b41669b90132249c4953145cb711704624e5d52b2aa698a289511252c0ce1123fa2e4e4519572de444668b317658c279512dc57cb6a3e4d423cd3226ad822cb726c5d44c4a2aa229c4dd350a9a26939491132969584ad3734c49d5711d2260b2a388126aaf8af96f4944051f33cf31472026449484792966cb789b59c498aa93909e23c4e97e14733c418d12de57c5b8bf50c5545b8644d31a623d6f49c5b8938b719cd798b19b4c42dc57ccf4dc66c831374ac2f89288f2fc2dca3aaa55c45a262deb394904590644d1f03b19e6394314314333c989271122d42596b1922945b86726c4991724629d3f1960b2a6e888a508e2644c48996e5ac4ed4b131226111255371132dc4e97e23e44c9b9e624e4d479a7e1270ce8988f2fe4fca598e0674dc41aee252252274b70be4fc3d88f28a5b44581d98e252274bf1555dd470638cd96e5bc64894a8e4449d91d44c598a208f51c9313713755447a5a08f2dcb094d2aa5b4a491f25ac3831d3716b2fca712714e21c508bb11631c5789ba4252c654950ea294ba94d13717eaa85f9211fd010a493147459d5525a4949a8c727e9185f9371272cc6391f0bf22c9593f50c2cc13a2ccb71325f89f90a2945085397618c4dd7f1235bc2944f0bf2549d83fada13a16e5f8e211e4fca692d28248d2705b8e6588918ce16a2c48b13731d1704714b50c9285f16a5d44995110648c9093f2de254588b726ce3)))))
(br 147
(br 131
(br 146
(k 9 27 0x54c999492761a49c96320c674972ce56ccfab219e1949e86918e4749c94934c33a7996311d33c9c92b242634b999f2f631ebca6e1e69f8c199f2164ac9f9730c75dc9d9672b67d85646385b9c657afe15b5649d92b2c654cd593f2ceaf89c99929259cc690b10e204af8ac93a4ac899531624fced08f21656cbc92b23a5fc5887993aa287687996709098ea089593a4ec55d612922c69c828cf32723ec8f5642747da8a4fc9f08f1a633cd70d70a72a642c9096723c898b510e2c435ccc8cc93e5184eb561f627831cd70fc42c4e8a718e4b8c1999266b189b94527a484c1a7e2b227ea29760c76acc195310e474b18b5b2e29ca49731f64ac5d90b34c29c54cb116a27c409370af9da5183b0d32ec6b8588ce6780fcd314619c665592ae57c6bafe38d9b05753b564bc9490d71da9e8cca822a64384096228c9fa3e1216642d44b8b115329aa28914fc1f69f8bb2946451d09d5643cc8718d1e64fcd315b58c3224e48f23a5a4909414f42ec5b90b59c31c25cf31c642c53a3e11e1928589b08f56c2447917616ab192b23a5185e88e8ba2049596b22238253885b5e1e656c8f0692ec4aced1ae6785d8e30c7b064fcfb2b618ebb863ad613a67833a722d48e85dce34dc3ed2b2bd6f15b0d31ac2f454c8135c34d7917b23c33c58ca334e29c28d5327e9d83c8d344c0d669ae613e9b91f15e5f87d86556f56c9f93b2820a356cc708fab255cbd92b13e4fcb594167456ca53322725049dace1913ec9d95f10233ced0d311e1c641a222de6b8ac88f1a45246895b13a31cd497f31a35c1749f16aa286984e9ae5f850858a8a5ec9c95d17e11e58d110a1345370489c6292a09672562f4cc95d2b64dca28a14f52d)
(br 178
(k 9 26 0x23a13d511393444e85b9914a42853d139584a086981f9e68885853d31c2747d8d71c62225d87528a50463a5a07993b1ac2e9410a52f53d2a227a4e89c89b2dc1a24297625c4a4968f210e3a8a09390ed1021e4d12c214a808ac9422749494612d5b44889ea8a4e4b10d10f3274b68a54448f08108128c4e8970f24a4888692c63cc9585897a09e8e8592d416a478ed1014f423ca2a5a11e3c869aa616c27eac93b2462eca713a2047191109d27e4b92aa892d10a1e49b95313f31c9e8b7b2258457d290f3274c685b13f25c2ec6393724656d112560f30fc9593b2ce8e8c7a02176bf88888358ccd0cea52252ae96d342644b097914213ab394d1da18e5151d1390d44dc9494d3325144ca5a10a4dd1104c98e8087d8a10a311cb50f325a4a8224c728a274949ae4f82026993963c4e53f2a21e44e9232be1ae9497f1da8989f93b272524a094d2d628c2765198e4cc5a4cd12d3cc9589696f26e4aca496118e7d86984fa5a5a89b94d192504ce961222524668f32748989c8e318e2c44a9012d6474a6a7a27a2249992b29a12e718871e65b89c9da5781d45a89d2f22445187b2ce256af84e91e698a18ce2cebb869a261a69185ea765ec5ac5392e1ae4fd0b11d2bc48c9f2fc50c948c4af2276c891d2fa2b23888e9912149984c9295744b49d9452529e84c8815045156115b0ba26ec3a7216127ab5a9a0c74749e94129a2da9c9da1062f250d3715e1625f8349a635cb08b5444cf)
(br 162
(k 8 30 0xa74844fcbd1321c44e891142684689410f34ac27d7f0f319c27d2d0bb1e64a8908bf97d4fd6d09917f67466a5257c3cc564d15242e679ac217631d0112118e2ecd70c70bb2d44889b14e2244851d34c7144dd212c4256565893b25853d02ed7d4846b8a1b36684b49411a24dc5356113e524638909621f66689105d4042ed2d10119c9e84059b31e5cc4889087917a294f30ce4ec3cd2d2924f55923c0a09769f8d320231d2113233a9492b27a48d130799532764793d22638c2d8c719a484bfa7225654c2dd592be50456d1312b42c274ed13e5ec2d8a72464ecbf18933e57cec88f2a65ac949c91a2504b68992ce44c9e869a42132484c70f32f2a6895ac22825648ea020b9ab269a720911365d8bf35ccf)
(k 9 32 0x1295b58717e4b4b5256324af9536d4d987112d67407a25a5aaa22f4aba22151294550a54cc5753f0cd25aa6858b525a42ae96ab210234833ca696a324cd92b2be2fcc693f4841614fc4854314a634b50ce4cc3297f14d1425cc3299d4a4649595f4575491215044a44ca7a03cd7d2d690890ac2714a08bf31a48cb52924dc9e92a1110d44c95f31254c910bea7a5648896924214c4455d2a6504a48694043341556d09ba5a5049f97d2942187189e2b29e852ac216aa985b15d0d25f4a693d4a42b27d94d2ce4f4588cf2de38c5f8ce34c34e4a52d26e584be98e9c89e84ece347c4f89b25613e9b96f0531069f8c72be16a57c9e94d56c2bcd317e33d1d012929433aba47ca494d2a638c53b0ed28c711d13a4449e95956c298cf1a61a44a90a0b21d41129692115d5f4810d32144846912113e4ec959015844d91117a1023b82152138c9187185791215e5a89f1322425189691133c4b4d309d2fc2ed492464049512923a4442d52d1c648c6514d25a5ec9d8e312d56491a7a12d17d2d4813420e48594113229c9d9290ca214274c924612a579f631c564a884f0b11329684a5614f4a08b0a0227a4289fa2248c276968889c64a4af1292224f84f4992b22144f8b133a1257d101254a565415f57491a424a450c9f3522449f9490c91624454d15d094288588ce14a8093912913f31d2d1534746784c97e6b89c93d22621cbe8a1162274949692a25349f8bf2de33c4a949151159162a684ba2231c9eb2a12d31ccc92b2de654a98cf47431c9ea6e504ed))))
(br 136
(br 113
(k 8 19 0x9895e328620fe52a82584528ba2b290a4a2a2b68a59671021952d05d0af5ec4b96224a20c55059963332bd84ca3e29d3509926c294bd91d2ba45c2a86518e29cbd05b535174951512140671749682e8f26440d8a549427485202254a891e26223cc697d10a30ea69350b258cae91d65419c4a8bf0a52bc96a722ba918ae896a6250c128451311fc9593717e29642c558ac8fe2625f84e9924ac5d83fac6929230a52629c85295b24a6351d08b94a4b43290b0e22e8588bf8e2a68b388f2541e6bc9674d431c5446721565)
(k 9 26 0x12108f1562ec4d4bc92534c2fc8708f1ae678479da2463f8450d74dc23c5889b8632944d96e8994d08f156898b11655446989f2466b9592ae534a194b16a26d7d2c611327e6b8ed276534b18cf31c5bd2d09aa6e1566b8679021ae479250cf58c664c70cf4b423d3f0bd34c1fcd11372d41561a6928952645a8452fc1324dc5a93333c4b48f1672fca30d729a5b84797d16e1566792d20d0b0b519e58c4d841a5650c528b316e48c539171924e84c88f17e5786b9512c6564ad93b28652c5a92b17e0bf35d3747c44c928a52465349d9351762269f8d314e11e6391f13a2d4998af54c8e84046b06b20c3d93715624a598b50d12544ccd711d6a43452317626647c558ee05b4dc4e46b15e1ec5597e03191e2648e8a536e20c2d8c71761fc9f85988f13a5fa862ac9b0792a22745a8a389d16a9284ea6624a578c726e89844c439951c45d8898f61392ac7716e5353511f1022ac2cc674ace71a932a27c9095919a5449c82048faba1a4b50bd16a47d4d125344808388854c423c9505aac25bc4ca565b42cd2d1612bc2d51d0bb34a55c5785d13e4e498965099902b094a2de165350898ca4ac1948313240444c0512b50c5844193627e44d531a1072b78959314cc44ca6aae0fe4ac8587b47c2d4a18b116e29c870832bc1fc3386b11320227c8f12b2bc2bc5b23e2963445989b54c5cca713534c532741dc8e9330e22e644c8f0d11ce8f89990622e1fcb30989ae4d88f94e2c25792b2ac23aac88708727c6689522624a909510a34b426429d654d423c5ccb752c0ee358ba16359496a7213611e3396a0ab0fc6b94358429c5b89b1ae698494cf16e14abb8591ae2d50b1a123a54c6b8d14ec404ac94d23a2d4999652de5dd2b4dcf3))
(br 128
(k 8 25 0x6b941023c6717a28463a269c96315f4845fc45cb7242a189f1172bc2f4274b534c2d4cf1130ca21c579f61d454495165132584b68d728e54c3a88996a2ba9d94616e1322bd1315d484af89d32a27caba4612116e12a67a7235c918a717e1327193713a57c4fa6a1ce8f8264e74b42fc679174746644e94109726a419f64ad5f17a2d42d89aa66b085297616a27a4213d26a4eb1226a5185bd2158c4f4671174e43eca192b2a65fcb7868a8a5949e9a604aa429e95e4b44d438c5d27a57c5283895e8e83c85a89f0ca2dd1d15e4c84854516126a9b99e13503f45c29591584c393116a07e164af8bb51435d9d0cf5742649a9ce17628c278712565b833b121765bcd08b716f4d5390af96b4d44e9413225849c9572bd1304c93e2944a9370ba1125a89ba7223cd2a3e7988b87d866a6e2424d44ca2657c4dccf1356243ed2b0a8a6e8f89aa9211f26495a5a28a9885b88f38cf318e2fd0b)
(br 133
(k 9 26 0x4841455925a29438cb119a21c5f91322e13e35c0d75145292e0d7584671424c82c24c8872b20e498935274cf0cf4b45d8b584e97e6984c86b962504439312b23253705997e7186b99928e28e4b81c9a655c4383b26b899142698c91364f88ba421c63f85fc9f3444b46997633c8f04c8fe0d25f8264d327c504831c63244c56316310434d3317621cb704e9c657cb392d11e11e7d8cf47d251374a427434c8f082664998990ae2842fcab0cf4dc528b70ee26ea684793624a8991f0893ecbe92928caf96f28e574a087d91e2c2908cd29665c89844d315b4bf95745c28d350771125453717d26e2884dcd11f65f4a388328a484b09131c643852a5213145c519374b44d834d7f11323c9295717f2cc2796f13e0a30f22ba6e1424c84c8831144dc929312824a496a3e23eb1898a665b88989ba7e226988d124a27c4dd2b07f35665c9d9492963444d92d10659851a3e67857cb4a8a5049894926a2c455844d5f19c4f91f09f34c45c951134dc27d29089a2e65d4b25a6b9e60ccade332908b1a961c69687195f25aac8b74945bd6b02993e44c9086b2c635cd30e30a51562ccfb1ae8b83599e4fcc7)
(br 145
(k 6 20 0x8b93f2b25e56532a4c49095728a27e1c68b96e143166514508a74e56f31e2ce44d5f11727e7d88b95e3b45bd351394b44f91d)
(br 137
(br 121
(k 9 28 0x8b93a7d9372a22d45098f2be2dc718bf8d616e288a596619c35d6b0762fe16e2cc2b142958af83f92eb789f8d72ac2247b1361f650cb78531065ecb581b2a20ec4dc6b14708b8fe528b71420ecb58671566b89b23c2cc25cb721c35c47931296504ac9970d751ca30ababe18f57ca19b72e6144b79575fc178550ce5d84dcb715638cb7a3e2866a49e98f12557c63d471c61468f92b29612e1589288213a2fea292b14157c9e85292926463d391fc6846249292b2f6ac8672720ed350e309b5ec959061060fe4b89b1562f4338b31462d9ce18957c9494726e0d65456b10e50c4a4833266ac19c5b0b28fe6ad4b1514e420443a4a23e23cb794324a2749708f4fc166a296509e28c9293634211caf92523e63cbb33c4f44f4484ab2ae52cb29411643192b08f5843b8b3139644564c8b1a16a2882ad252568b9311611614942942d0821a45856d03f24449447b222c4a08511bd26a9887a112668719211664c42ad250944d41652522e3ec478b31324e8a988f4a4af)
(k 9 27 0x15634aa884ca7a0674e4d732a27a2a8a38f24844e85baae242af852a3e0674e4cf0739514e45755719e5ed2918e27a39ca2b321334e4448a11021640f9212be25c2a87913a4acab96a2729f89f929336564a98c719d5453517d0a527e4d4b718e25ce3055a722641d45d9c65785f84396e4a4ed0514cf26a35c5f89aa7e2a2578a3ab22ca9ea722d61ec5793532a5b94b17615e8b95f34c25269c55d174e45e9832be146694b394b262664908552fe5743c95713a638d09da654a29f616e05b94a9f8a10f62ac9589b20c35da106b92b4fc558b507925c9917d5ac26a2fd3f19c2fc4185990a23c9d047847a8e4187b2de6dc51c99117286a09352b247cfb0d74cc2ed572b62845e8bf26a2ad3913a1c47687b19254ca58c716e51c9596b2bc3220b22cc9d35c5f8c92e647c278bb0c92bd5f1bd17e2f435d9928c2fc478a11592829093115f0af2a631c8f51c21d3904795e5e82bcc945c5149914513a27a479ae11e55850a567385186b9561ec26c9908f2ec6393915e6785acc709c96e26c8f31a0f64e8ad95e3ec072ac95627233d3514745c20c9f8af26a5d8165470cf5155f05315e5044d87727e9584794513f584d709913a23cbf34d25))
(k 9 38 0x5f85144794a9e8ab0339434fc6a4a494e71c3b8890567d87dae62845594316a2942b8a192e14eaf8e723c27aa38a3a7e4749908527eb1823c359c6a98739731564754b07f2cc57d6714b19117650c3397f2824b53d0ee58ca99ae0b123c9c8d708f344b094110a11e4394b24228e4e55717f59c515430c71ec23cbb2c69d81924e43391e7d95e28a1f6639a61121764792d2e62bc698ab04119cab94b1a24f8478d72fd2505783f0d150c5895b1562845d8578ce27c698d74952b12116216225aac9f62d4b18a10ee11ebf8aca862bc2bce71a227c6b8bf2ce34d3104b8a38c92c62de5d8670f65fcfb2ce2cc594a093150c5a51d09d27eaf8bfa562b62beb796527c35cd307d99257a4aa684e57f0b627a6b98f13227ab789d2e64ac2746b97e13aa582648f31c2fd5f15f4cc6989593e2bcb709f1c64a835cd09472fa928951a6678b98cc8ab2621664f84f4ac9083f93f2522854b12b0ec27c959a62962d84949594552c6997f30e58c339472a64c54307f2863d89883d91e58c968b127e7181795e11e0b74fce327a4ccc796f13e57c5797617b25a4c4a29652961c48f12e12e718472c655c20d430770af23c4b9431fc4c57f08f27ea38928afa7a5249c94525a34ca194e04c91e9e8b1156274d709d0d15bc9f09f94a51c4f97f1a22bd2909f28e55ca58d325a2bd2b3ecf3)))))))
(br 153
(br 133
(k 9 27 0x1e4cb26e4ac34c34d290974c4908ab11131c35683aaa0bb34d2d26a9f87992b1cc204294cb1066b810a95aae51d251371373cc4d8898908bb34c41890a8e324798808bda4216e3cab21a6bb8ed41c4849514b4ec34d310f35fc558b303b9a625ca889d0f22ac26cbb1123cc5b91735c45c9b835a0e20c730d713f22e4449696708e4dd071763445988ba8644cb109f92e12e26cb732c32c2c4d70c71629292d25226c68abe47818f41c9897f252698f32be4ec4d9431963b4b891e254a31e69f81ab3e57c4c9252de5fcb392325223c5594712135c6984a9073069b841ac622ea584184c8ee3444484dc7341c9f8d6112254419472ce6684ad0704657c948ab26250ca30ac98e4d820d074ec5982dd3722e5d4b192d12920caf8d70a3484918ab11e6593e26e4a4b193b166654a48b52ae4ac9282c52535ca289fa260d32fa4449097f12a504832c22744d89f3365bc2ec928b64dc638a341c62c899372865844b93129633442883a42265170d74d4cf)
(br 131
(k 9 26 0x1371ce4ec8b86318e22e484899471e64ac544d727651439c428a8a8a5d8b533c544a2b2e2264b85189b5fcbda9aa1913484a095b2e61dc32d3714e2869585d9ce25a338638aa1768b890a521366b9452769f84dc8f1965dc6ba4a48c28c19e5d91125a56c958a350c5552915148c25c4e9290aa4dccd0955145a8aca4a2529d93e28628c254e32468f8ac8cd2ea5549495e2f609b06923cf308f1ec648cd202136258798b24b83b8d606928a9f87726e659772b635c32c5647928624c968430aa2d44e8d72b61ac4d93e48c38c8b8739e635c45cb3a8a27e94923079ab24f8cd2ec176164538e32821943b8931a23244c8d74fc3cc7323e0e64e8b627e898bd8aca6e23c898529c62269487993a1415349292d0ee5a95e0c62bc9489f3b41ce578d728c14a8b93922244cca8cd1462224b83493614448489a524942854d09e2723287b066a024949493a26447d2331cb7034a4256c56c9082ca22678309392bc4fd170af2724a89097613933c9ea8a085146484a090109b25c1e4bb25a254485391254f55923c1a4a2a5207b136348810cf5144e9370b72ce948a2a2e4f423c9092a2de51d6b0b791e4f4a29171768081dccf4ac4948892b4fc286b78bb56d130929134fc45cbb0b725626ca982f12e51d631465dcd715b48cd3)
(br 139
(k 8 27 0x4f8950aa52c558a18e233e7191f0f60c64792d27657cbf88914e4f8771c62c4508a187612c3584f9561ecad8a197613a47869a7e47cf30a12bc0ee69a2604b9e65144a94d13211c2a91f16644c39a865a8b2aae14e2cc898bb13e1a6888af1c647c47a7214e27410a4e9a62ac5993b0f644c35d112a62bc638e71c64fc8f83191e56cabaea13d0b556c730971ae6dcc7a5615457d5709710c13e50c6ba56338acb3e5fc1cc4f0959e623ca195947c5846b9760ce57c4bac626227cb798b12b35c5d9a623e2d91308f1a63cc9197326e2753f05291f2ae504bb25a4fc358992ea274959c623e23c5d85b2bc4849e91331c44c8f94329a694af8551ecb70b313f0ce2ea1dc2253f159204f30f315457d2d042a8a6b89f09716c25d1d2265b8cf1222bccb)
(k 9 31 0x4dca98e623c35c732dcf31ac5e87b0b6908ab1762c2a189bb1e5ec5984f0f316e4b89b94e19c0a53ccb727a4d4b184f2c22ac338bb28a50d2b1372bc47ccb11d18c6996713b51c35c57820cf32b651cb71a633c24ab48e31a64fc499012569a8cba9616e4d4cf84f0725bc2aae64b44fca1959202344578a71c632d7d13b59c2dc47879a862aca88b315e1e66586ba56255370d7256bd85b96a8892911f48c47c9a94727e6388e9352e659cab890a56264a19450b713f50ccb8b32ce5cc958c71c626a57a224a4111294aa96e1d4264951590a544495a862025a85bd111013cc8e92327257c67a6a13a5d52511113554cd70888f23cd312768f9ce0aea624f41e52d16a5544fd2511169435d9728a1ae8e89f9371422d42388350c274678b631e538588ce7989f1762026395f25259c9b028c9b8e22cc50d7b0a31549284796e2a29a9ae28e4e98f0d747c5acaf06ba6a6384b8a895f33c2dc718bd0ea2ac2ad351574944d49516627ab795e0ab2bcafa6e16e13a9aa3e23e33c47957222638518ba98ea19ce26a2223888916a4dc6586b96e2bd3f0c724a2bccb85f0d62569b86395628e5d84e88315e11c2f92e26e5b8a39ae28e5ad430d70a2a4aa38af1564a49babe11116a50d370f62ec9593b2be809a61011461ec33847a7e698a187e6944999716e33450c4f1371c64ac5f12557c5d8cb26d13))))
(br 144
(br 131
(br 105
(k 8 27 0xac9430b551c8f0ea6ac9c9b718e42cb69172464ac2864048f36e31d1315511331e479231e64ad870a3a2632acf95e0a323cd713912e8e8af90b3262be42c94b0251d6318715e23a514972c42bc5355f15d51c85b5e1622d4bd0b711229c9c8448794944a91d08f1025142747323a5a83889516e5897e2c22d4a291725663cbb15308b5148e97b09e2ec2d5290e616a61d631374941ccaf0a1942514c715d1873cc9d33c13912cc9abe44c56c8994726ec18c3b6e30e5789ca3a15e25cc1ac615e51cafb5e10250cbb29414a5b8690ee2f43a825d830aa5141891e12a514bb1110ee3eca992923a58c4e96a2522d45285091e308ad8b714e142478af27a4dc5e8a518e4e42ed2517412a9c8bb28a3882e9254b53f)
(br 133
(k 8 22 0x27c4fc2aa2853f3cc970cb28c5051f246102534948a30e67d84fa5a28a3ec4f9012ba4b45187323c25c4e88f2ba4b4918770e622cb70952fc4a4589ae2c64accf08302e96a3248091116e4b88725a48ce30a30a31aea391f49433458d2314614a6b8cf2261128f8b0a2e07760c47a7e11e4e84489d534514508e22c648c6496e06150c67a0223e9298e09f9365448988108e48cbd8732520eab6aaa1135bc950852d450d3f106408772ce1433ec8f09fb3aaa91316e51c51cd70cd31c55ccf28213e91867a564054516125a2ae94aba28225aa288fb32928428cf1462c4af8a290e4a459ca516a494a387da3e35c5558358cbb)
(k 9 26 0xa119e4fcbb19a2f42f45095130e334678732c64f8830b15d44e8a70b199e5185391e1ce5f8518738b19464dc9c92a4745d85da8a28a28a5088a286474349372724fca28bb2145d4af0578bb2545899a08f35c8e9530e7514b185ea5228639822d4313e3a850a022a26686597e2864b8af554710a72b61ac5d8730d71ec57ca3294528cd0e64284f2da4b43588f116504ab85d8f62744985556f28c8f8cf09c94a1ec8b89335655ca68cf33aa28448a50f628cbd08f0e24185294e638b524a12911e5d85d9ce20c7d85b16a61c9184293e295431463eca296d31e11eb78cd24a3243898e18e3d8428bb2da2c45a97b2561c4518bd91e2545f0cf12331c9d1960cf2ec4785d88f57cf30a198e7186655f44c5bc58ca354c27c6795f4dc28c2ec5a91e4b8a287d91e11e6b9532b60bb2848119f61c56d1312a1ce23d3708f32414e5d9c62524181dc3ec9f2145b13a08523c9282507e6f4898fb0a55d47188913a29c3883a9623345a85a92a4b825ca388713e798439f639c530e30a122254c66a8629c4e85658331225cb694a44cc709719a65a7e0cd2044b92911e5f9362be07b14e45ca0a8ab79531ce2de718af23a2b291831d431e64f8919462de9b8cb23e1769591317e1e638c226718509e621c449831264acbb05da8a4785889f22c2a8a988b3342ecc90448bb3cca508109e6585a95e19d5152909592e22c9d15328a4742ed131166388b94e9f85085085095e718a32be1c68f8c711228a31c8f871116225430892742864e8cb15e47c509920cb284b119a146504508af29431d530c748c2862851f2a656c918af1ec2ec9f94e1ce54d2b0972fd6304285d2ec3485291224c5891d2a613c238508b6154918c913a47c5f89f05514a4a4a335cb7)))
(br 133
(k 8 20 0x8914147c3b9872f64ac3b9ae2be8b84ea824b49493512b222a1aae18e71923063a3e57c38d110e3324b89011ae2aeb0a9626c47c31c5088912a274224a535c3082b07745d470e30d719e58c5aa4a5f8638bb2ea1c68f82e92e5b845d2534c45ca196d2f24c4638bb3163eccb8cf0cf26c555611112fcafa7e12e16a678bf04292e5b85f9621cc6b83b94a4b4cb092913224a1852d175842d4cba7e1ae4e84b8a613a584cf0892dc13ab7a3e2c22087da522de2ac5b93f13f47d2b05ba7e2c24951709750c27d2b10e56c9d88ba8e23eae84b8b61cca59c61764d9e619e2ae3cc31ccf2264488fa2213e6592917e2dc6997d136584a3)
(br 137
(k 9 28 0x6b88128e39ca516a1d45d8c92aa2deb08a393613aa08b0ab2176579730d72fc08b57c648c750c9c96b23a2d4318cf1361ae17e52d432524dc639392aa22c495350cf544e7015d37256b08a398e31e9c9a62a25d873839c75256929572a2324af0a99572b633d4314352c62492abe24a57a3e51839ca318e55c8f87f0ee4aca891d2c24e450c2747f2463245e8ab0f26b85e8a133a22c4da7e0fe5d90a2be5d8410e21dc29973112324664a114322e6985120211e498af89eaae5192b35c6689716a2ae25cbf11f0bf2562855f12e18ce711f13f34cc715f2b21ecad8a9b0621c9f89317647c949172bc52c9b2dc27e4b8af0c61429c8958aa16a4988b15616e4e8928f62f43a8950b726c8e9352da718a3869a2e4e42549b1c62749591d0b519e5f871aae1f66485ba3e135324164a50c928c5891d1062d4e704b8412949587715631c9a8d317e2cc6484792b126324b735d110b123a2d452852c8b4d49585aa0223e648e313f2965b871a2e2fc4d99616f55c3b84e81fcb530616c972ae21c6493509729471a7e19e508ab9662ac564ab94614626a6793f0ee20caca8e1662ac528b54042be4b9372ae67cc78830be5d4e709a9511962cc50ade18cac8478c492557c9fa9638c4fd4322c0fe4941fc8f09d4d49c9ce4a4b08e327e1dcaf1472ec176b79572aa4a42bd5f2864dc478cf1c639d1f0579760fe504949373966bcd595b52c2864ba7e0af1fcad8a12da4a57b0af1542bd9709d1024a48f96f1422c4598ab35cb98e345c35c52c95a7e13c598529962847384e88f2bc26eaf9462ae574cda3e12e47cbb2dc2569b8bb26cf3)
(k 9 31 0x17555c38c2ace758c58c7f15750455d870f31542dcac95e1593cd3f1430a33ccd712b286a585e8d72fc1c53b0f332d1f19e5f455561135159286798b727e9b8274e331c6dc9b0871c64ac5aa4613e21c6797314e2a27396112626a335370bd35c4f52d07131c38d4315548c214a1ab226e24a6397516a3cc4dca319e176a89362862c26797510631c5d8c628616aa88e71552bc8f8a34acfb13b28612b54c4aca313e13a7d94b1760e235ca595633caa89b2fa26a9b89bac213aa39e62562ed450a328627caf8bb2c22ad230ab32c256739c614638c4e4fb31c3ec4dcf327647a021234441e688a6e8e8888444b524a2845195514a254404d73ec4ad7526257ca294723a2dc3d8bf2466984e49f97b3ccba99329a58c538bb23e55c6396717e1162ea4b9732b613912e9ea7e1ec58d1f05da7e718584c88b54fc550e327c2ed1108b0f32eca592910438c4fcd72fc0d747d2513d57c4f96131d4309d1ae678358fe3ccb1971282564a691f2525bd3f19a1845a84f0c71e44a41fc79a7e38ca097618e3984f92525c23c4301fcc7494668aa1c688850ca0a7e4442aa722be3d92d3ec09d3ecf32c657825d3d2222bc6789f14e1d45093126e2d49496724a2fc1c44f8b514259c538bf51cd30399e6296478b112629c5087b0e32964b4b39372bebd88f87194e336a19412ce23a20c972ec143294811632841fcc935c50cbd93a1022fc398e30f6ba8a585d2524049b97516a6986b8719769185d91f31c5796e11e1622047f23a27e3a87309755cb187b13f2ec578449a60d35844f8af25a4745a84908f05d225392941745a8821451a62e87b14a3b84f467a868889f8b0a8a4b49b9a515e4443093923a574715b427e22cab8b115647c4f9e629cad85b9ae5b44a84b8e22fc3b8af2464ec678fb32d17))))
(br 156
(br 131
(k 9 26 0x9b8bb2c626e23c428650af48c8b8bb23e0ea948ad9c626e4a53f0951a44dd1d1c428c3916d2864a4a09531c62a823c4fce31c57513f29422233cba88f18c8b91311d4a4aa92323e6392516a27e38c67835d3f24a5d88f14357c5bc719f625223c538fb19ea9844d29222958afa462262264451d0ed4944f92331c9b07109193e5d8b509f27a8e88ba56302b684faea23c33d131134945fa8a15e14a264428714a43cc918ca1425d8528731466b85d8ae0bb564578b523c35c94a26226264b38732864a48b92323e27c8e8a70f671826ca512356ca69530e21ac4fd131c63245098e13218ec3a8a5b8278752d4bf0e216a4485f96226e488bb12928c4a42454519c28c5a88e10e2f85f8b226e5283592a0be508b19f623a2a226c588951225f9ae12a17c17ca117628cb38d71dc09e90a9ba7e1225f8bb085294a70ac9113560dc4a5870ce2b9532c656c4a96712651ccf0992bc2fc5389b84a97e588bb0bf2dc19ca114a137564b395129a4a45a97517e444df98f19d474af08535c730a313f56c9b89fa262bc26d230a31ec4f48b9f619ea298e0a9ade574bd93f0d2ac9671ae5dcb694329a2d45f91330e25444d2923cd3)
(br 137
(k 9 23 0x3f8c72f65cc479171434dc8b17613761c6725614b1948f9350aa2f4589372fc67831d8729647cfb15618e4d82dc9491715531c8b0b719c5593519e47cb393739c5ecf30bf27a1cea591f1e63eca39352baa8839d372ea02ba62264e723c959250c711e4a4a2a8e17c11e518518fe31ca29252f618cd70d72ae6589492b2f65d4a19e62529a852d472ba3ecbd8b32564dccf0cf0ab35cbb1432ce39cba8c71f68f9175bc39c9b92b2ce45cab8b70ce31ce3014a8ea6e6b8bd3a22fc6786b9622ac5a83891711e5d4e306590e9a81626b90e5d85b96f26ec789a852a862dc588fb176648929430bb2dc9b08f1892dc678bb2f65446495502f1564185baea26e8f9351c679a7e2ce112a884793226a718c388e95555cb708faaaa088f93d3ec51c9b95716e9f89595127e798950fb16739d250439f64d42d4e332c2521d5511965f84d4fb28e2de7399e11e8b95e22e15633c992ce51ca18711171565796b0f64442ac3f9ae11d4fcb70af1369489494712a5f81366798e518286928c79f67444a8af14aa39113762fc9891e28a1365286b95619e2f45f8c714a518a3a522aa294af0652d4294578b515d19d17052a52478358518fe23caa8bf25251cb74dcd3)
(k 9 29 0x1374045d8e711e2fc678a5aa28894713557cd38bb3ec3ccd71514fc25a5653531c404b747cbe9530fb1a747c5f8bd1961ce6b95f48c5bc65d372a68e847c9a8b718e5eca995b2028892d1e623e7d94927e2c69b9c618c3ec9b9472a233c7991d2da4d83f91116e5f47195323a18c9f97b12326d3104c48f8bd48cb18d708f1ce528919f633c5a88f9e64d51150c0c71a22fd114dc679a62aa2de9a8d327e35c739534ec0fe3ec214cf0a88fe8f8a30fb4d49893b0c8aae47c739ae33a4dd3f0f31ce2ec5f9361c6a186b8b51065d49a96717e48ca99a688a56584a292924a18e0f32ec4f88b17e33c3ccd70c728a58cb38cd16255c538f313e33c5f8e72644953b50c5592b17518e23c6782854315f11e798ab162458b52ae12b1fce752c31c9b8bf27e8892d0929432ec5648e96322c538a599a2b238c8e9312d438d410419c6ab97506716a13279937514116a18f61761766ba4619a3cd2b0a131cb70b29254fc31c66afe09b8fe5646696f24651c948994fc494c709927aa289e95d61c67d4b1871cd5f29a2863d91125a7d8296478952a619c5996718e4dc9197717e33c9891d1fcaf08b0e62ce4f94b0d74a429ccf0a11ec5a8af1620772c49e97f27e2245296e1ae4a84c97e0d717e4c8a519410a9ba222ac0e6539750fb2fa444ba98f0650ce2649485b2949f8fe4743d8bd29631e418bb07f14a29c958528be5b85b94214e2b86b95614e438ac89527c27cb515e798a188717a14e3598e698579372565dc9895707a514b689514e16e4fcd717e2ac254e32464ec678fb32d17)))
(br 133
(k 9 27 0x9d83cd3724a2aa9597734e58d570cf4a4918559372b29f89f96e20e5f999033d252221c44d9294dc9f8b752c24a2dd374c44dd47055cab47c3184f2525ecbb89b28e57c9888f62c41c5f9c619e41d450f320e8b84f9f60cf26e518389a2b188f2464dc49559041d9b28c6b262ae8b8a9613c41c41cd128e504a584f28a5c4989013ec29483a2215d41c7d9010e25c44c96d262514a11c60a311e8389910e52c6789d1c63c8888892f45582b9070562645196e2cc51c9b1072be2dc4f8ab1661466799a6388f80565f8ab1e62954b494ab8672ce444959071626b89b89b83e35c9f95f22e3522fc919115743392916341c41c4f1313225a4a095b35c478932c62945586b1028893b2ea3eca68f329213c18427a0e4a413e888449e69f88384f20227d231371f635d175bc20268868a4a41cc70ab20e2744f9374ac23c35c9f20e48c7334c2f68398b07145c809472464c49f841c9f8bd31c2b24793f126b78cf2627d883b0623ea185199a24a3ec9b1a62865b88f857d472864ed0719a798798352763067da52162335110839624a4d49ae11f344ab058a8a28d2b2ec3349893b0c21cc5f8cf1554a4cb)
(k 9 33 0x2de2bc638bb2ce2fc3886889ba6a50c4a8d714e54426e69a7a1dc5d83987da6e54d2b0bb1a226e799ce0f31762f4488a528e5793127650c479c62fd11055a3e6595f051a3e2045f8d31ae4fc478c72dc1f627e5ba224ecaf8d348ca285188f9e632ca288891f4dc9fa3a4a43cd3d24a4c4a99232761aea691114e13e959a61ecad9671662524fcfb0698fb3cc9495e15eab8cd1292225d879a3e15e47852cf315e6585d8af69427c538b716647cab88f196694668bb3443ecc70d32fc678e70a70be47c4f8bf13a718529932224fc294d73121c44455d1764a45fada8b848c39ca524a2d45b8951162ec33d2b0fb27c31c4f444658bf1c64a4af93602ed431635541a8651c4ae8d708b4fc33cc74445bd231234a48b8948518990e62fc328e24dc63a3a13d654ae97928e1d4a691f5645bc91aea2864fd450c713f23ca516a49431c22d1113f17e5b4af8f3474949511c611e309250e351c47450d3f11e28e92871a4629a9497627e958518c74dc9b0c914331c2bcf314318e9f88f0c74dc564579c61e638ccb1374ac2829fa8a27e6b8a285b15f11c47c831ce1c6919111ae14a6382e8a524a508a694616a9492b2ecb70a18b12ec5785d8c22aadb89514614e888bf13a28a91894aba28a3ec28c8f13756caf8ad86b9f62229f9512be5153d2862d62ed1d13f4a43ed170d72544fcaf1752fc2fc4ea46b78919373061a4db95928a474c70af26e2b6af89bb6e35c6793f1461255bc9f89e1852b34d07)))))))))
(br 102
(br 154
(br 129
(k 9 31 0x2ac8597e55439a36574a78491924cc7d88921e122324a71ce0f7264b511323e418648a953431c71099294264b11131ee5988997627c6b86b88d94e39c9593713f1f65585393a0e2588b50c71564c89f07115631c30a559221264e85d13227c2ccb109d29c254d733c2d4638e71ae5fa221ae49c2c94717525644ca388750c33cb123e53442d2f0775f4528a708b4dc5484e8d713e47cb30a93ec2ea5f98e1ce1165f95652caf8932fa694c39212a250cbf94133c39867a3a20caa93b14144ca387710e28247cc711f26439d3724e28e7da3614147c50ce70fe27c6796912f4ccae8b51ae5d94611613a23a4c99e1ee264bf0a32c45849f1332cc07322cd74dc2652f028c9d26e2989213f274878831321249192723e22cfb14a1573ec7b95611111122cab24614ce70fb21e22243c9d1ae39c9185fa3e3dc9384914a538888fb29a1ec5190b24248ca496122647c679760a63ec47d812160c42a9330551f642d750cf4c413a33cfb14e27c52a4214e7b84e8352a4264bf31c2ac8794724e4fc4589f1663dc5d8e726e5a86782792617714ed38772ac4187d94619e8f9230639813ecbb0a73dc4fc8b0fb2cc31c604a72fc29c7d8e619e4c4908bb2222acb546cad11f08b4dc4c8a715a2d442cf710b46c132539112625042a8878993ec998f731c35c28cc71cc09926eb198e2049f8b510e154458f72361ccbf11f14e484b09310992b42655d09153c9994111d2d44c52b1662467d84c93e132859566585992b2861a4ae8791223dc2986792a1ec33c8d92619e3984aa7a2224e88d14a2b44f5330d72644f4e70bc8990f67b9560ab264cb21e2c25142a459a6e1ec6589115615a7393e2362acbb0a199e23422c9315649c5d8a79ce1922ccd721e13a4f8cb4c4f3)
(br 133
(br 125
(k 7 19 0x4e8c719250c971766789f95651c1dc96a5e2cc31d1f2b42b8812ac5d88f98e1c49f8998bb50c978318a7956cd8528ad5842ec4bcab24c988a18c71264ea222a24fd3728a15a2665587b16635c31d0f2a24dc3f8bb16a2c4cb09592e4bc31c8b2b224c25cbb16a4dc5985728a204ef06395a9385994f27e4cc514b51322a45685d8a914a398ab9ae51c43ccb10f4dc938ab3cc08762d1f26e2544b9512964cc9792b24e1fca3)
(br 104
(k 8 24 0x2dd290f32048f92f2ea4b44889505ba524f840966252a588fa7e2b25184a47996e8d8564658f762c468b11de22d3713721e4e846cef0ae2367b95326e4ecb689f13a4c850c518b323e48c9895a27c3f8b70ae1668798e21e544c496122216e7b8b30b746cbf08317e12a8785729e25a9597625e255331870fe3cca79690ee48c9b8bf23e44497a260b33ccb693113a2543a8b19222ec4f8bf10652c3f94f2ac2ac518a51624bc598951222b49491b21e2741465b8bb25e2649f17e31d27)
(k 9 26 0x2421ae166889430d74ac7989f4ccab94727e4b415a3cc2c45697629491829966999de1de878244798ab14cf713f4c42cc33d4346c24c5197e10f1922b45189f0ad20c1ac8d08115620c4f91335c135670d75553317e2241121842ac9d0f228c5352f4cc4a4b11543bc3084f2ae554ad8bf112ae8a52625b89594f32c294baa3e1669b8949610c746c3b92f2825143cd2724616b2822b5612d22c451851d33614938878d62ae3dd75161544aa8a89414b52b12b12b3dc8d93f2aaad8d7604a893713e52c8892f24633c9f9270d72ac9989b9e65546055d3125d4bca9e0f333c97858ade31c3c8931960d69f8c59ee25ea185b8c76941fd4b12f554a78bf246898398cf0f325a54424c9d2dc9b91b18e16e44ca309d2c4ef067a4e2fc1dd1b2aa4fc2acc715735ca78888b124620d0f08796e77a3e4c8a788f99e141485a136e4ac4c82b54f282584db8f3132778bca6e1deba8584b729e9f88f93131c2627784ca7e254bb8778ee2ec2dc830ae2cc3cd3714155ca3a361111533cca6a4250cb08abafa5bc2c25ba8a2426393f26eae8a295d2fa52c6847b18e1c40fe798a51622cca394b44cd28aaad62642653710e26e9684c91348c4c49ba3623615a9baf27b9161c12a223ebaa825f4a2855a262fc714810ad53cc4887b024ac5e4504ad4dc5d55929a0a411311362579342554529025b44a8b24a4535a90a7a3e0ee778ab1962fd211790825889b8569562365f899a9e26e9585baa6888444a525212e2487312a2a5310731750831e65b902624535510f34bc28d6d1962b4878569454842a6909596a4514a88cb26e8d89b91b282544ac8a514662555051a9a24c52976102544bf224b5)))
(br 135
(k 9 24 0x5b846c9996eb089d12a12a988ad0ad24458862477976254979372365a858a72024cad14d61256274710bb02b4b714a27c9f929584588a74cc1c4815a42565d9370cf46c9e95d08fa662d53b1311ed11035ac22dc585391a50352451b0af2c49909593213f584b727a5a49c8af09e9323884ca2229c2d53114746c236498812c42653713e6582a6959624dc4dd1b4b422622651d1b2d42b48da3e4c49e89ea5215a9b85d98e276ae873a9e4bc6b91113732c4e8714840c74bcf710e4ec4f89d23626431c32cb713e2649db0e39c4a9113442d40e665a6e1a29484a8c254c2342dc9946c2c25ba9e32446c604f72cc16e658ad0b71cc2d63994a1a2598fe2442242b4b719625d2109f12a1328f8e70f6244778cf15c09344c4b92f2d24e44fac22369083125a39c658568e2244a90ad13d3449d16123e32c599112bc46c6887923a52446d1f2521a29693d15e244bb18115e584658b725250d3309f2c21064ea627984c84bc578f631c1ec711062ccac87f33c4b84bcb135c4b53b17625e4c49594f1a214c4a8af1762cccd92d11a24c2642c45799e35c710c299e3fa220952bc8d926126908a71210d424c911814c42a83886320c46c2a55362ccf1311242423d83d94e1ac4b93112235cc71a210e1226396619e13a4b96212231c539762da44ca793b28e49c6887f12e4c45796a28e4b4a511b1534ec35cc73bcad08899e9b86399607713a5289916624c55d8710251c2424c4b087f27aab8930bb51c264a992e176264549022ae5999e2429381fcb34dc2eccb3ccfb)
(br 172
(k 0 0 0x0)
(br 137
(br 123
(k 8 23 0x2a22a2685392524f4ae9312c21ae46d410a0aa6aa83084751c9b85042fd6b2f652c9326e47d430611320b322c4c96eaf88f8aaa7250c4b9312669d82fc5b88946c9b8ab2d4256264b726e2fc9d9a216e11a948731a74f4af846a7646c3b93706b88d1024f49927e2fc3f95615f1dcb532c4fc1564c9274e4af93148c262568bf2aa31ca18b70e20a69c8d139cb711a12e4485b952294264ab06a2827383f92a282578678ee1325d4b09ae282658c0a5208214a40aa210235c504b717415e4c8b71c4302b094129e47c389660b322c4c92206127aa0a6205baa22625591649c8d8b514f244ad0b315a2fe24ca793f2b65b91b0ee274b79a23162828f95525233ca18b34e4f3)
(br 121
(k 8 30 0x14123e32c558bb2d2274505630fe51447daf2565b82043d96a1144889d1066785a92e112bd85488d96a9f8a0aba2aa2cc930970ef51c55ade0b747c9b96f31e15c679750c22984b9373ec9784ac8b1115049e87716a2b49b97b0af5bc6247f11125c9488da8a574e708f9f64fca3a722963bcaf8cf2ea2acbd8af23e51432c2acaf4fcb592f1395bcd70b71cea783bcd713f0692f2a092b09e5b8972642bc4184c82b4a79324e59b1f65584e8f62824084496a15e2d4b31514a434a578b31568d81d82b9f65d8b08ab12ab7a4e1271461fcb70bb71c2dd310b725ca793f1264bc9c825cb7336778559f615a5996f196688a29291ae1029f93725e39d43)
(br 101
(k 6 18 0x3062dc18e9c8c62bca791f1f69f91d2a26144fca293b4e49094f16f47c2bcb70fe52c959564a43ed3712f1ec8d8bf)
(br 119
(k 7 19 0x9c922584b698e15ac1856abe544a58b10f62824084856133c306a18a1a8e1ec9f95115e4ed3319513a7385b8ae08b4e49995127a52c98a5213a25d4505b8ad0e62d49ca662665d8bf2a6514c392b4bc1514bca30ae514b798315e4a5270735d45b8d115a4e4a318e16ec1856a520af24c830b72be5d8498ae0832dc5693218519e7395f3ec2aa4995f30a47cb785b9ce3ec770adade60c9f85babe4585f9661f639d270c74ed1b)
(k 9 31 0x2b44bcfb32651c2e94312f0ab15a22c4488d35ca29290ba5d8a516a0fb2acaf0d715c2b56b0ab48c5484fc4bc9d1390734bca592b2bc5a87f2ac4594f0ab48ca194726415663a3628e2eca79292de22c8d8a795e3d88889913a1529c96e16e33c6396612302aa5e559ae4ec1c4568b72728889798e2c2a386b93a52c09935d2f1764ec418950d64c459a8a19ea784e87318ea186b94713328e53c158b52d6c1a421ae3d841a5246c9302ad1b3ed3705053f4e48f92f0c25f85944b9230fe53cab0549562dca9945252225390fb0c25d85d97e3445991b16a938ca87f17e5fcc79812deb0955276156af9232f6264c38504ab47ca98558c28bf2de48c7dac693840aba0ab1660e49d92b4cc9393a4a449d3735c44435c932f66148f9472464eca99370fb484598bf252a88af91122c1ae5586baa21fcaa89316e50c5bd5328e4a467a721aea591b1a22d4a302744a95e558689263243453908d2942bcb10632d415a5592e12f25c771370c651c8f91615e3f84189c95a638558af252548559ae1a21c44597e1ae17e2747b07b4e52111b1262744591f2fe5ac9484ea5e1a29c8892dc0bf24d1b17446c568b72be4ed431390b72be8da8a13a33c4a89132a2242565592e1565482dcd12fc25c5788d152af88da529384494115212a558b528e55423e888b56142bd3d0389566888d86b8f65b8b6a9614715e88a4222220c7f041a362743f95a25ea1868a720af46ca995f26e50d3b05d242116ba8cd8e218cae8ad1b54e4938b52fc2741ec834a4224b68a092a106568a91622343895d0b54c42ad3d122274cf28ce7)))))
(br 123
(k 0 0 0x0)
(br 148
(k 0 0 0x0)
(br 136
(k 9 30 0x30a9382b4ab0ab1c45ba361ec16a06d1f13e53c3c89d2565b96d1855843d8af49c1dd5327e62cb48af13e0ed1f2965f44e9614cc5a44894124e2b41c52b2fa5849b9211166b847d3332c1565cd852fa9c82dd1f04aa3ec296111f4ad1b12b0b547c6b99e1464cca393b2362044e88724e34453cb716a20c6593f19e969e61162362bd1f0c22d4319660d62566b92124c28c4e51f2fc47c6152b2ba1eca08d729e4f457ca759c19e8f8bf1965843cd53166a188f88dada9785b51f31c49c798d70388f322ca795d2760a60a695a661e65a88d94e16e5683cc999ce35ca791d2764ac57ade50c6389597e8f8cb11f3445997d2c25d831d1f1ce1850f60a2b69ce32c1ccd72b658432c7398e26e67a4219e54d7725e2664994709d17d15766c4c8cb07b2ae7395f4ccc39631161ce8f8ab98e2c2235850931fc2b53728e1ce798cda56256baa9e26e31c4848d15a29c35c391661ae4dc711263cc5a86399e51c31a762c231ca387f2da61ca993b26e1e4b492b50c2ac2ad1f09139ca18570c65dca388719e2649789311f4ed3f1332a6a5821d8511631ccd8e725e4aca893f05a50cbe9534e45f431c21cb19ce288b68ad16632c4c8760a2bb85da8e29cb086305784a678a38e750c498499394bc9fa36038ab6738d719660ca38f32762cc4dccf14f19e63838ae618e46d3307150c1764893b25e9f8ca87229c2b68d8c60bb1549b89ba3618eab89113229c39d476144cca89a94ad2d3ec1dc5b85728e4dc3f94f16a25c5389f2de4bc5f85342fd750b45389f29e5949e96d1812b6be9a115754c594bab4a27eda88d88d12e27c4914b50c5bcbb39c2fc9d0fb31c9d8cb1ae57531)
(k 8 21 0x579270e25d8389562045893713223e29ccb0ab23e4e4aa8c9262292939450764b4a998e25a29c548d125e5445a8b1196a38999552ce51c5388b0e63d891a861e6498498254f322c3982bcb358ca285695650c538c716d1ec31d470810e215e499761163cc5d8931524499e25e2ec4185f0ab18556c3589526e4c4498a91761126495e4fc6784494e4ac49cbb84395631c49dab30218c9784899e282548a70ab4c449867a8656816a4a8a65344c4ad272224938a30ad1dc689e617627e3ba8a739cebcac6534b08b330654c678710f62641ed310a315e4acb08b33064dcab9e630e6392327225a93858d851e624c2bcd1157584a4941123544345430d14c42652756c2ec3cccf15e1c49388d16224e4c8a0a5e4c51f0488952cc5aa8a15e63ca49431625fc8f9670a7146738b314531c2b87b19e24c9f92f4ccef)))))))))
(br 162
(br 131
(br 93
(k 9 26 0x5d12145c3c93b24633a948852de55c2492157c73901292574a797312229c9d890a56242aa9694fc29d3d14d04b9e657c638d717e9f95d1629382049488f2d458b0e0cb4fcce95111e48ca688d19e7d810d293442524fc794cc2c44f8bf11e0b5175891f616e538c494d3bc688a88cf10635c7d8cb1ce4a89b4b425a7d84322e344808998d12dc710798fb25644d3f09f10c9190b30e4ec818cf1a24cd6109f09529c48a7211d11d292af97350cb094d28e27295890aa211335c5711d5e42052309f1234e495aaa1e648cfb1130fb48cc721627231c91a761392944b8b11362fc484d730261c5a8292923452912912a478234f333e23c4f8c7196404ac8bf1ce2168b890a7a1367d84da3a12e8987392a242538912564ed3f0a5122554a493d1a24044a852b3a969161212c6779792d640c4a5332ce21c4cccb0ef16e32d4f15548c16e539271de2f8d10a710e4ec7390b10648c9387b2d4244b112d2548987111e33c31c5b88705f39c478ef19f33c899360e25f88b9673ed1b)
(k 9 26 0x1e64793e2042c8772d42d49b2b2094918d709b19e0f42c9012c2328891220ca4e89092a12933c4d90a0b532c32c9f10a164449012c21964394a17f32c4787127a234938f71324b85a9a216a29432c9b24e16c4b8f70b2264a70cb08194e44ca511612227c9b0a933cc709098e33c8589725e49ca38f32565442a52d0a535c688873ec31c214b53bc40c40cb50fb29c4b8d139c2744a84d96a40c688b09011c433c650b523c264204b511a6597e19e4041cd2b05a9060f750d2b2024d8958b214320d6713331c26c2d4831ec46c8f11b39c26cd722e3442cea69172662963d88d90e226858998d74a41a29495955458c1ed1357c31c95a4609ebc99612e26c33d330e420c47890868a7245cc089910221648cf72522c448d4f22c13c2d5211211fc8b9291ae10647a7e27c484969232522349d0419ee1187b89929628645c479012525a9631a24b82d46506525d2712324e9985448091d16a7b92908b484a79361361dc3909ca464b48590123a544196d5a42399e62363dc9995310650c738ef19e45c9388f29cb7))
(br 141
(br 129
(k 7 25 0xa7a022144c50b11223ccf08d2eca384c4571f651d270c748c9d8939414ac2c43ec571c4156639064dc45c6896b152166a08bb3cc31c67a920ae31c8705dac2684baabe1b533c799414fc12a678fb11e14e429430f345ce712f1012ac2951710e1c4b098929a57c9f8810f72c4cb1a116d22e2a4a68ae316859430fb282af8833129089913b2562a433d2731250c8992309939c524c747423439c651021149585aa3a42c6593719248cbf)
(br 123
(k 8 22 0x1c4852162246599d10223d172820d655a2e2165f9732c217e4a8558ee0c24d8459060ee2fc8f4c4554165174a417e648a616e23cd113222e24c959e60b21a2419470d153c658712c227639c7994715623d39055a72488a7a661564c45308f2642655f091252678a0861325130ab16e32c689231de5384b52b1323cc6784b13142cb096a10a25a7992b282524539610ab4e464a6e0ef5c4a88991392fcd48b12f22266792f26e49ca4a3a0b333c488a716a51c26ca504d95650ccb0770b333c648ab0e653cf305597e4684685383193609e558f31665289d197156478a791611e418cf17e10a584b52dd01)
(br 99
(k 7 23 0x658549270f6558b329e16b214cf0fb10a778528f215633c4293a14a42c8b33c93865a1659c779470f62cc2993b1062acbb0c914a404658ab29c40499a5e19e4044191e156688bb1224b4a08791021c43d9f60f654931066274559331663451708ba624987d9392641947787926e2144c9491161365d8d11267385284699e11e548e71962ad130e71de5f898830a0220c8995f29e344294548bb11e4e426cd126e1525992d3bc4049d13245cb7)
(k 9 34 0x15624c1661de439f61de859922946889923a20c9586887799e5b44c9232aa5243bccf90b12255c7d8872da9b8830cf24c53cab2567989b96242d4f4c4a89652f262cb095f27260c478d1136474b995b256404405372dc4c8a89f626e3ec2a49c94f02a09c259571023ecf309d27259843917254204b51324742cc910b716a3245d0452c4cf0b7162555470649f621c2cd0111a1668589114a2c4689260cf3248e9492e620c4392b2ac8b0c904a9925ac3289b22e5998323a3cc998772462342a49310b2dc4c8a50cf2ac958b14bc1927d92312651c3191d1064ac9b864a0226c9f84f11a2dc558b1132538484fb09b1e65a89595650c6888316e7385b877a162649b92b136404bf24e02149b3ec5a87d9262345b85ba166786494e1123ec948951362cc9d93912621ca509320c5ccb108f2ac919470cf0a73ed2708ba6212a20d43292738678738498ee23ca39230fb49c5b95b26c3bc499662c48587d956798778858b357c5388324639cb98f61de42cbf05ba2e484aa92d17e4052b2ec14a73857cbf13254c8b1622d49d8948af9de4ac9d8b12fe4bcf30c39e69b8594bf51cb384185f91659c4793b26eab85ba7e0ef2dccd87111e2fcb38b12ec14a79a4e1ce11677893106254548530ef2fc938cf13c24c2dcbb4cc1368e8bb2764bc939292022fca19a20324e71cccf3ec3cc39c9796e23c55d5b0d633c9f92729e2ec7d8c92ac1e65b93b15623c679672722d4689371f659a2618745c5d91317e22ccb))))
(br 121
(br 133
(k 8 28 0xa995b2662ecb193f0fe55a2e26c6789712714cc394b2aa4dcb0a6216e16e5489f0951314fccb1132ec4c52912b2cd41054d4f14f4fc4f8bb19e9893b2024588996a2824c8939f614333c938871412cc4acd70e22647d9bb19645cc495f25e2ec94a5a13f2dcbc91328627c5d8fb224544b89410cf404bc9612866045d94f2aa44cc48991f6c282ed2d19e5849f95729e2cc3f8a5916266949de0b33bc22cb708952c2dc5994113654877962282a389f15632c09b574a09166b90324e1121de9592f13e51c5d8cb1362ac819272d44fc6151345d21)
(br 137
(k 8 28 0x33a282344b189d22e282af84f1211c44dc8b0e65b96f29e13a13d1f6e293b0ee504a399d22e26c93a421242d48ea7e2c4ef13f2ae2c4498a097632caf8fb22e27e938791743bccea5e2f625c9f95f2a23ec938b135c49c6748e90a2c4e705a8811661e4b189d5848e94f33c1f61f6a193b0e64a44fcab2961de2ec6598b1563ec59b562f22ac65b0e356324589631f66b8a393f2d6a885d84349c22ce704333d2125e53c3c8d162423c992ea2b60d73bc4786b94f2dc3bce722c5b53724e33c97a7214a8e9272824c42953f09e24c4d8b51022c4b71222649c841a524dc4e88b8b51324a49b91e1022c4cf1311dc4a89383447f4a45a85ba822826795508520420c4ba3a4dc9181fabe598b594112b45cc90a0a624a48e8c922e254e709707f22cd70b316a16c498732a222c49d4f0a620c45cbc98b0934c49c96e0fe9b8950b31dc1dce713231232c408b723c184d72acf7)
(k 9 32 0x4685996e8e85b9ae5b44cd5f2a623a9d94707b96a53d2711e4bc5d95d1a22546489d28204c54324629eaf9ee2beb79662244c45b91e23454895a5a262bd859a424fc2dc599311564fc5a898ab648c1dd2b1521ee4ad2d2421164f99630ab189ca6e02d96e504ad8ab29248c968b132c9b898abe58c5492b4cc12e53cb325651cad931126116b19333bc4dd2d23a484d79012624e4b70f655c43825cb722c5494f05b91e7b92f0f71fc3bc7708f27c4a86595616f13ec594f26232d2b19239877839996202b18b18f229a9694f2ec296598a59de0ab6354f07b4b44483bcd127a5d93f49c2d4479ce16e2945492b13327c185271271ec2cc931331626584595653c2cd630cb1569f9ae8b829e4588e93110248d171525989f11723433a8e9621665048713215f2867b96a22e64893a6e1925044fa4226e324e708b2ed030294969662644e459975132274468a92964989395632c6ba2e5444d9333ec40c4852f12e26c9e9310f22dc7b87da564b4b5859a9e2029388113a2c499899252504cf)))
(br 101
(k 9 35 0x45c5997329e55cb188323a2044a94b22625c9b9472662ac1ae12f474f722e558791162648d0c7282808bfa722663489c91a21c3b87108d2251729658c40809e7ba664e4ad94b28658d1d0d154445c790f723a2348b08b2649b9211065b835d1d2422ac9b05587b16e898a70a78914fd172a422e5b8988c65344394112a1a43c8991024ec9b9211521cc9c8832d43ec8b9390be23c3889b2ec44c4051d1ae3f89e8592924c5290d722e4c4b989b1a22d4438a71334f4949212c416b5049ba265cc9c853d4311661cb49371622a5171764ccaa85bade4ec53889a7e4852b09ca2e0b14848e93335d230a51331315acab9473064ac7b8bb45c949234b411a6393e26616e2ac179752764c44d88ba6648c418b087e9f8b10e64a495937094a664c44cd612569786b92f26e21d4f09726e5a84c45992d4bc5853316150c9b848a267b82d4949ee3f89f8c727c25a9593285855c8e9173dc418912025849c88b94e4bc2dd210992a44a83fa4627c5d97e26e2be22cb09374f491852a420e6b18559f626e9588e92b242978478f21628985291d22645cc70af9564dca096d28611a8b9ee2622fc8ba1628627c31c7b87145c0e28b91a2d69584fa164845f8639ae14aa396140503)
(k 9 29 0x31c9919e1562865991d27659cc396327e2fc968bb08f35cad9370bb3bc4592345c948e72c224e9584ec2c8c910a2ec808ef1ae4e52f10622c2c4f713f27235c4a4811ee2ec6495612a2ac818811925445d885202274988e22a259a260992624b4c292b45c94a9a25685873a421662724a4a095f28e4ac4e92f2c661c3f8c7139262474738cf28e57c5a8993dc93822d392ad1329a1de16b3dca584286915221d392cc4c84bcb335c13a22a9a1ee11e4bd330bf44c689561661de2cd392be2fcb196f29a33c4f91614a264a094d25e57c4498e8b8808d72a2624ca95f19e50d611134fc4c4779472a2989292723444e4990b11328e889a860831a2405132d44488f14e27c4aca195f10e224a525e7b88b99e4dc9389755c22e59a5a0558a91122c48b0c72f651c959de1064b8b519e5449fa264dcb092d14e5349790124e908474274c93dc9b8c727e51c3dc59a5608d3dd3913e166938939ae4b49992f48c4cc192399014e494873a860e69192d0cf4842589f1ae5349b0b188ba7e22cd72c231ca88778778f25849589b2826acc39230ef4e4938ab09755d131ce22e9697614b4c43dd2d1314a4919470f749c4f859a5e29e52827cb31761151709099e8993712d25e48c9589f14a1fcab8bb0bb106908c3a4e6b8969322624a4398ab1364dc9789f1765a84a422d4f10e4cc308931434c49687720c4844f8a51764486ba2e29e484b31292424d8969290972ec59a5e246b09de12d4c4809611561169097e1de13a224c913e63a165b844c9f93b2b22046492126e25cb189d26622c4199e29445cef0bb4b42ecd71ce4ac9190b08b31cfb)))))
(br 170
(br 90
(br 141
(k 8 30 0x1661dca88f72023448504d9ee6584992a2b428873952196588598ef16228c9b92b2ae51c739e606910e798a3196224af0871475ac23ca52c21764283bc959430a45d8a311222c3b9261265687d9963a8538fb1ee2bc598579e63d8c89712723ec3d8691122546596128240ca18a926424c504992fc28c2c4ef17e39c8112125a2643d8ad29a404399291e60b4248b142ca6a6244c4192328e4a4a08879e66aca7849a3a55c44c591393442ec811132a4538898f60e63bc9c94f10e2bd0717e0c26585d9070ef26c658961e61393bcbb3465c49893f10c1dd0103525a214259313dc1dc2049314a6544c92917e4fc7987b42c0ee908b11965049c9312523dc799711024048b1072624e45d54116344c42d2113129c8e87b54c256838a710744c4494716347c2ec539ce2fc499310be4bcb890128cb7)
(k 9 26 0x13f0f3484979312c6146588a90af22cba95112a738bb2f24fc2c2909de2be3b89c93b4c51312b1061533ccef4b44fca708112139cbf08714a544a087714e1ec9892b2664bc518bf2cc21e5fd1332c30e949711a208f44d3109b5244b52f1315444a54108748c4ad431de7b82cc8728e47c4b887887a424c4ef1ce4ac539233ec4a44a50f29a8e8588734a44796d48463cd109627e4082ed1315e2526584b584484bf1213bc534f70f32da968a793e11e32ca994b21c2049c95348c32ca99f6042a2647af2524242164a88d11029494b12f256b08bf1614fca481cd2913e604b09511e626458a722a67d8799ee10277ac61969d8535293025d44c854a5a294a397d27652c9f9231de8ea0e1e62260a5484f321e29c9893b1462cc5f8bb1f62543c8799264787993e47428923404484838b1907092574968bb191264a898909f1522cc5189312e1fcad4a43b84a4f72fc564989de4047da1614a26473a0626616e8989523e4ec4788b2462fe28c9693309627e8796d12a798589f60892dc3b87991e28c258951363eca90879e62543b93b1f62bc570919ce53841c6596e438b089b4044fc4c50f42c29c529ee11e4f84c8f30c223c738951f628cef0cb40c2945188f15e2b4659661ce21665885a46404818f72fd37))
(br 82
(br 125
(k 8 27 0xafa724b49090128626cb090f0ef2cc1e64788728e41c498ad2462cccb0f32ec8185da161ce2b42ecaf2ea1e629c5d96615229c46a7226426277a5a272c4891a8651c8089792332d1b04fd330af15a9090721e092968ef23c8190b2562ec919ae2464fd4329653c42d3325a4dd2123e5c4878911a2674ba885a626244c841d230fe484a08574e44e490a7a40c898688ad09926cac8a939c4c54705da1651c28ca936a26c3f88f05a8098e10a2364bc9593f176b0859322152458912824ec688b133a26481)
(br 104
(k 8 28 0xae1843b88925a1d40b25b8890c2398a312627c0ee4486112a17c3a8f74dc1cc1d88b25a46c309660e64884b4b70f74a42b96d1221ec498a3262a9828ccb2c44b44290219623eac9312da2449d89311628c5991e1ee1329498507624c408fe12943c9705b9ee2344889312e1fc9894e11242c4291f0896d4b0a020913dd410b1b061ec978b32ea22c1e6879232c24a49d9ee1e69b8b8a562c4a88a34f441c9ba3a23643c4b55339c32d030b710f4c4a093d25a2b4499de16e1964dc44a162648f88714324c458409462024c49b10b2344b432d3941c2cd3d06311a53880ae215a81891859a068e8598fe206738859de25cc70991ce3bcaf)
(k 9 27 0x8586a44c839872d64f4de98d2d25747b8cb0f3485632263dcc396b0f221c9d96931a5742dd31085611840b717632c59921584614a48189893b2863cca990721646cbc92b171262968b12a2205750449664d96e32cae8a329e4ecc70b74dc4cd2910e1fc2ec930b323c2c644c738791ee9996b2d24f4ba95d256245431331de39c4687f11e2dc3b184398909025448509924261ca89d929e0c22cc83aea6244488347408740444c5b9ae3bd751020ea7b87f1de2349f97d18464891112204851764ac1851f06163473830a06604a89215042021ee9886a4745185989896e4749f90a146584739532de4ac9f8812c6a0898885b3610a8188199618e31894a0e262589a546c202a7b0214f4758914f2822c5792d210a2ec44cb716250d5d11d20e46c574c710e5c48093f1ae22641c9f9232624dc9588f1962ba798a7a3620e80ac2504739034842bc99047c3525641ca795d246474ac971162baa5a4587652108d4c4408892f22bcc88c6879a424c45d8b311b5047bac22deba8b0b0a1324c51d0798d727e3248799d1841084c88240c7b9750525e45d51d32254894b120c4968b12b22484c49baba5848393b25e4ac948f71624748d82244c86242d790ef2164899511d0a408e44a821629684921e4ccad091a0e4b45052b1ee4047984ed5d2828f8a0a3615e4c8ad8b2152989330922c487a720b088d8cb2ed074847b9712764b48e9510792c4474910611769883f8871368087b926176a987b91b18e32cb30b74dc2cc8f050d6115a21443a1e25a5d8ef35c2be8d9ce1214bc739232a24dc2151b1014ec59a0610746c6b90f2ba0b4248871ce4a4588be92248539091264a7)))
(br 74
(k 8 24 0x24227e103484b79264788090756440c7da8e192918479011962627b92d20e24c8b10711e53889a563445bc2ece743c39c808cb21e40c91a3e16685851847a2632c8190b28251c990879de4f89693f13e5d43c949122544b09411ee25a308d12043241ae3bc838e7324f310727c5f87d93920e344578e211e428778399e643cad0af32c4b48993216640a6e03939c418a61d43d8851ee262479261dc568798874b448839d2120442d4f2720872065999219224c408b5b2a5f84292129c3ccd11611a25c4538a328240c408612644ed470bf1e68083092332d1b)
(br 58
(k 9 29 0x28ce7018d2d2428387321e589392c2224428912161925685693e13e408970af24d330cb4b5070fe25cc298121e50c8588392d216196879ae2465f85f8af5c41ccad0f327c63828cbf1961466390b0c61cc910af58450d4102265197e918b14e42265787315a498969024c89995117e8085f951092484b09312b240503027c530478e248cb109f31cb08908932824c4798e720625c4d92d3253315a5d82b4c92b24b49c92912623c6591d1021ae5890f20221c799132cc35c4f85711b2525d8810ad2fc264a08ad196518898912cc2b48389911a5784fa021614e48e92110224446cc917632c4385750727ca78b32026386b88996631c5f8839765646588113e40c8f22c5748783cccd8bf48d292da53c43c8da8e0e423c38ab215942c42c7991a988838879e68e87ba82204264931ce1ce8190134424224c8f1370e754c4387723e3448395e15e9689705751cac8b784799224cbb0b132c21c2244685911e264968779264bcb68d12bc3187719651d1b08d99232c968932cc53c46ce731e5bcb6864a2623c659071662444e5312b243c858971434ec4c94725a638388674b14844c902404fb)
(br 30
(k 5 16 0x102344a31c4b112631c2c8830720548e92928227c34889)
(br 66
(k 8 29 0xa21a210e23c3d86b0924f44193916427d2314f324ac87d8e71a2388972ec4c90123411a42cc719643c930a735c98a364bc899330d15a4ae88d8ee1c42653908da624e54111e23641c9c94e1de132b1a7a26220e4c51b5d42ca8d93114ea8853a3a14e28c4b87713e54428a4210f3449c89c93220e53a7e14e808398a735c1a441c4c8931ce8d834a4222663877ac229c14e8399635c32d0111e45822cf3324b7044c4c9164748f90720223cb096e43c242838d728263863a06124688fb11b32c1fca72241363cc8f93d0d14a46584194e44cb72a64dcb08971ae7b8908492524cc46ca70a61e46893106393e21c2dc4d1ae4744a4e710332424d3309f126298499f612432c8193107926c6394e288248721925048f2b40745b8c918e1541c94911e27c2c8469a24084c46493914e8d9011ee32c56899244122998459f615a31c930922dc408d10c229cb3)
(k 9 25 0x2dd1b0770b21366491a5849485b8d20730ae4693e08b2dc4111f21e46c808839963dc7d9a213e1a25b86a11211a2b8f71de35c358cb0d24a4478d11061cc610420bb11213e344b70a2998649f60e49486912418422c3191227c1a82124c0b74c46104d91a23d010820846884693e3c8909411f6344c49610890f24c4358691066489f0d10d4344bb0426388e84585a388484a88e713e4dca493d2c24494111e4a4688448924b4108fb20409f1453921640cd118e23c2dc890c239c2496119224c5791a1a43887932a1124097e2cc20e8d89321e12651c739f632a40843c7d93b1ce4844c49494f3cc45a9a21e8f8811ae4785348393624c4097923a3023ed0f54c474d11952d65e468b120e243d3908d8e6204a9883a724a4658999ae474a313923a1e42621854d234604d11029b81a9892ea4f9132c41f6288908fb5043f8790524c42fa5b9a2112b08210924dc32a458459924b4249390b7344b09311c453c43cd109214c498fb14639c3ec871ae1fc4f9621f64783ec8f0e4324590479f63482c48b4a4ad)))))))
(br 178
(br 142
(br 90
(k 8 20 0xb70472eca49532024dc2ce5b8e72ac2dcbf07f41c236739462664c4cb028ce70ab2267b96e33c590a69392f62a211a6241ca99362be81833d6749c2c4a912d3cc46c08d5b2a65c41cd0108d8bb39d311812729b81e8a521e29c41d1b16446c5f9536744dc7f0d21124088da061e665a8610333c7b8f320219e448659a21ee9588197e292c49070f75445787b8f314a204688af26640d270405373cc959131ee1ee9885298b2ac1e4d111320426440a522fcb73dc9890122228c5d9392361968787327640c2dd430cf49c33cbf0f74dc43ace21e4dcc187b1462fc5390315e59c988ab26c126bc90332a44c9989895a262a895910350c5f8891132046552914d45c26cd113749c6848739c6b)
(br 82
(k 8 19 0x226838d648c31cbb12d46c9c94f26619159c8ba1e344818c5aa218e888af889a7255c3f8af2d628c888d11765453111b1ee938196689112dc44d310f75446486595a1ee8788395e40c5912d2524c4ac98127220c9995150c0dc1a48b24e184558f71462a44189b86315222ccb0cb2864c8b498d2a241c4492753c4f83f8830ee28c1cc6b15627cd11291562b44190712225c0ca9f9273444a49f1462c88b95e7982783595e18e3f8a722e226548358c740c2dd1b13749c22228cd114e45c5912b27c20c53a1e2a2839ce1162a49982b845a528b89f1ee22624d0f13926440853aa240c205070990794c46246124e2a49488111263829d11404d7)
(br 44
(k 6 17 0xf315632c5381fcab24418e488d20ea2284894615a24e5399e07f244bf04f95a1c8194ad0ea3c84290210a22cb715e12e12e3a86107a174578e21224484592716e41c3f901106184c9)
(k 9 35 0x2ac2ac2565588b0714dc809ae34420c31a860e250c4908b15e8d835cad31c226a89012f257c8d84926e564771432147504c9ae3dc8b9592926048d89b956184239795f42c468a520d710a998770b13444994f01a0541c9510ad1e48b83888a29d310ad104568691062fc388451964c8939a21842a2344318ea4583498e07513e888c750c5388da2e156948470ab18e214308b10e24987f0ad5f427c392b2358104a89321c44596e07126435c7710e24c8b87a2361ac428711274dca88932fa19631c578bf052948418e61620a8a708a2dc5d1511622ec8109c8921ac98881074088568bb15e45c9b97118e3445b86114e054808732242fa9891127e28c5d8b713e112459011026481d4770558ea2fc309010f22ec264d11920549b1061a2184890c729c2ec5f88314e2e83aaf20c24e42ea621321e833cab1160eca18731920f42e8e22040e8bc8392b40892216704d8d64c8cf17615624c5306b31c49c8915153c224a3abe26e58848a8621411c6106b22c2265584ca6e2a2569ae0451a21843594d10a2b44993639849a521322c43b8ab45c750c88e24dc0d638a225e57d01d1a2192568af16298831c9930e27cb59172f24049896e0442515211b2c44dc970a18730fe568d124c33ca30bb2a628c7b8cb29c1ee459ae2369382b4794a414e4898e17e22e4cc9b87f09220c1497b0c234453a62146488cb24e1ac0fe35a2211722c308a735cab13311628c81048a662622451714e2048509b8a720e4e4204711ee5883b88d99e1c4a78810c24888b0fe2fc244c726c19e3890314626c22cbf1221845385b9ce17e0fc3d8971361ac308491464ccab11714e5f4ac92d32c1ce48b021226389c88baea589291a1204a90a919e29c658d71712dc3a88122465))))
(br 150
(br 82
(k 8 24 0x22210e2ed0f1026391b16a2367b8479e64a46489d02b4bb18c9483194621c9b92b13e15e46cf30bb39c18c830f30c6444ab11b3dd270d0a724dcd4821102174c293d2f226426591312236808a32a44cc39ca710f1626b85397621e6589f252322544888c71128388d8cb3dc32c638d727228c478a90c227d010c7202559360e6b786b24e7988111746c23c7989d4c44c45d28628c5d92918e2627b845d3130a9c8b7a4608f194b38d71968089893e1a24c82249b1112ec688b50c220435c9943c16a80b1208f252798b3b0e48c5d8bca3653cc48949ae545072dc1a26385f2224ac56c262ad9e64a4b713215a1e85b8d20652b4d70cb2544ac6b9520c717c7b95616e35cb389f0ca41cbb10f3ec1ae275432522aca88b56250b)
(br 90
(k 7 23 0x9b1cc3ed0b0f32bca183d9021563eca30e73dc5f8959960fb45c8f08f1963dd0112b0cf3ec659312168784aa0e5e47042dc32d0b0724e480a221a2b68a922e4c42164cc652624ed714dc39c65a4619616e8596e4dc538870a61a4448951022a50f0cb41c4c47324e5ac5d89385da166789595624e518318b715a22c2c84ca4e28c4788726e11c5491739c4ac4048f3cc286878a391626c938a320e2bc919f68d82c98935234529)
(br 148
(k 5 13 0x40a462ac4789d22e42c49971282204750ad164d48d1)
(br 50
(k 8 24 0x3ec2dcab24e43c5181757930a5c43ec712824c49589892745d1b13d2021255326e348fb0b722c4d8bb0b20a4688752a2504538890ab2443ed010a92fc518544b141c3cc954e440432d0f20e638ba83895654c5d93721e858478b111641c6886b9071a28b95324e43c9b93a21619ea390114604143c9311648c2dc9b8d724629c678bf18e3ed170b74e43cce708b9472749ba0e12242c4fc9d146404ab17118e2accb05894e1761ccfb20e32c9195f22e22e5b8418fb49c3eca30a92fc4dd0b0930cb2fc8b080a8e23c5599122e4eca08a92a6a7a3656819e348879627d880aa2196518591022443089989d2ac26d5f0815042ac8b0c734422cbf0d11629391709b021d1b2b4ac94f1ae45c9b92b17e678ab24e32c26c558d72c4a711b15127426cc70c2204390691272ac46cbf09b1f64dccf2541565f8d70ab3ec49a1622e15a688a70d118429cd727e49c1c4a30b231c2b48b08b9e6348812dd11)
(k 9 31 0x1f6578479461cc1884529e0e2278912c46389f11122c808bf28215e5684888745c2224887142c22c488f224c184c90b10b117e1f65582d8e21f663824a8627e238b591e156bc89364422238a6e282148ad2642c82b5412e25444888397624c648af22434a29e286b69f6888a7aa23dc46d0b11141c5b4a78e72b64ec559631264e4c708f1224487d8a7956808888a7ada544a18893829b845ab20e22ad3111b16d4ac989672022167b90721e648136738cb2b21ce3195b07735c83a221f68784799211cb108945c27c244b149db5055a164ac6b88f1e62ba9881c4994cca794121e11e7d87d88b26c2fc2909b1ae5884c8c700a5042289f2be2b42c95e1f64ac7b80512231c149310b25052710b1475c4a0a2e4e85585905928c5d8912822248101c9531465dca389f0994dc9b0d21644395e41c3cccf09b2744786b94149c26ca70a732426ccb1022fd110cf15315e79a1e1112b4679471260b43cc9d15328c658811924054310f1361113ecb38590d223c4395e2ac9188110f3241c87113309b3eca189311e29c29cbf127324878812ea4ecc49ce2022bcf7123122838839968d8538d717e8b826c4c5274448090f0cf50c6d4c913e15f46cf305595a6b87d8f328c6586d4678d749c8f11b19e8397619e45c2493719646c838f72ea1564c9890ab09245c8393728e5684f8bf1a24e84dc8b3250b25429c5599117e32c4f480ae20e449959024c71282558830f62b467a620c24889d112548b7)))))
(br 158
(br 82
(k 8 25 0x28669445c658b75d44d96b2a650488a263ec26cbaa06282b0a62226a58af94f27e58489a462a43dc6ba022629d83923c95a938889012bc3cd691274dc22e2bcb0aea48ca993f1033dc9ba563125a5290568f32dec8888ae22a453d8926e2e29496915e2644dd012c2878808bb1162bc568992be6249d97d1ee704948b126e49cb097941c2525b9332de3822629fa2e4444fd712862c66a4e70afa2e7b8899a96f45d5071295b431c94b121311fcb0a4e2fe24e4793361431c658fb26e1f68993119249d0f05910112a3482d2bd39)
(k 9 29 0x5783c90a2fc48d5d22e2c43f83dd232b49d9372d208f03450c44429254b8888aba10a4c88885a2566884d8854cc214aca2e30abb834ada2c5390992a42ac1229f91315a4287919e5e4b687103a15a649a51392dcae8a91620b531089a7294815d40479123444b0856a62428bf15e17d12a6253f4e423c5b8c726e2fc5784a94e204f71390b4588a934a0c50f1331893dc1eec29894e4648951395f4548d4ac210ad288885a2bc251752260a20e2344539613dc50cfb21e2c5312760fb445231464dc3cd2915d41c5496927425498941266584888610f22044a49902657d156568b8b0a12ac48af95e9c8b09012a4575a5162266694a6961162344989072562a49d1144c454cb08c7132205432562ac919891632024ac9dabe4dcb48a92da2c5030fb15d2d22724aa2e264264d129a4dc8384a8490e25f44c94d34ac8842a1e1a29486455d27440894a8230eb08b120693850c478e2614bc995322504488891260e49889d0b2204d287a21e16f5d4bc9132925c48b9621565f8ba8d72145d88898e26654887a0212a214f711116e88ade40c20881906724ba879899a221c47d88b08a5b4ab2fa191444c70c743ce08291335044fd79098a869d881a56524ad09fb2255cbc94949c1f69992332c5c537252175444405272f269445b12246b082c51115d4ccbc90141c40432cb72e240c55941116274409332ea2c569048d1726643d8f26e2026596310e2ec518fb0914443525c4712227385ba0e1767985c498a7e589294e465))
(br 166
(k 9 29 0x13f45c4dd112c2544a088b2b4688990f328c7b85da8e20493ac2644bc8e710b4a45d8591e61c48b88f08ba56568568512829885d9a25b84a53114627c2b93b27e23c6b9471022864c52b32c2b49b9611372ac7b94910232d030cb1371a2569032ea35cb48bb31c10e4c43f90b27643c8b8790f6504249272b4fb18508798e2ec5b829282989922a2444a49294e43448911b1514c49f92211b5048b8f72224e4b088b922808196498a09929882d0d2264604b483ec9b88333d4308f1fc6589b9432de23cd714324e8b86b96909285855aea14f46d0107134a49c22a628885591b19254816941524264a98ab0348af444ad12608a1a4a90932ec33c490933dc64a72286544659024a89490f192244b68af28e5e4b084e86892a26e23cad0732bc255174445851b14f404a48b141c42ca785911e35c808f32621025d8ba15a4a44489513626445c9592610b4c4ab10b28c12687b1e10f24caf18f3ec17449a022364cc8b8fb4e443c8b96226e32c5189b2a25840a51b51c644a89613125e4b4949146264a088ba5293887939206404a099225250c8b9611a22443894720242d071022562c62be43d331624d94b20e45c2de54d3125622cb0937296a184dd172c2574c09394fc5d4c691746c4cc879692ea52ca095723619e5593f14615a9b90742c1f653d1b10352c989175b45b45b52b5444ccb499130e53cbc95d26250414d2b0ad1443cc3ccbb3444c51749d111d42e64dcc7a6216e4dc4c56b1028788791e216a0887a922167985b90f4e462c645512c2674a497941c8187993751c63ca39273ec12b46c4c5532865849bb4a4e41e69c9312c26352712b53ca8979444b5)
(k 9 27 0x5695149c6495f2d240491963080a0e244b398e2029b880a820bf16f50d2326623cbbae222654d5b0a8a6e65caf9772765a4b395931256cab068a4e26e8b9b32ea6249984796257cac88baced4891a1e9c8a1a0622648d9129e5e448ca08d126e43c6489916264499951206a4865a162044e88591717643c678e70a528648c549411165444e8bf20231c5a8e719e21eab96e06890ace99611754c275431271769f88319626ec394911750450c8b2a214342cf71332065e49baae216648b5a7620655c659531f69195a063a2e525330638ab45d031ce1e642c612762fa9f88bade33ca88799f6ba8919460a90451c4938cf14e27c5f89145c4fc490fb14445c59071404518cb07121e2fc6889b1d45a8b89593422d4d489b1a23249993b246428659ee545390cb1762fc58ca315f2ac50d2714342c22c2ac93316244710ad33c196528bb24679862ccf14a1ae7993a14a1e6af8859565e49d9812d654467a6e0ca23c294ab05131c4e48b1172745cd3328210654ca9042aea3081951706522c7121e5ba269884887509987d956898c720e3888393a2a25285590a2d449d0111334444cb1a2e28629559123226b39910c884e9a29398527248c9fa8210344d5b2f22160cf4fc6b82c49d156a7863996999230cf1ae79893aa63424cc4e8cb2863ed170f300ea4e29d6330e3ec4797539c2143c8912d6528a996a286ab879963143104275172ce22e9995712761c4cc73a7e5d50301ec2749b49d432bed28af8afa7e6853908ba724fc738b514a27453d0b22d3101ec4f87717e1d4cf1ce35c658bb2ae4e5310a793f13e24d3109f29c6b8bf16e51ca595919627e3296730e6384fcc72944c95b16a41c4095343d1102cb3a5443cc3cc9b9ee302b594b2826d4ad19d15a8793924e1172b468855c688725b8cb2964e40e856b02205a901d124af8992d224ea498913941d29)))))
(br 90
(br 142
(k 9 24 0xce8b3a722a21de9c879a0e40c1cccf54c658445592ac1e4558bc91346c249a91521a4ad0bc93b31aa8b1215646c9915313222439d112045e4ac91f22e26255a5a09b46c558612622a501088b1a2f2ce88b9122b44ca6e11f4443bd312de564bc8ad1322044484bd1b54454921312a681745454d6449c9a913b262c690f4a4779072ce4ac8d9b533a6a4689490726254d2fa1020a24c8ad2922ac588d15444aca6b1a12615a5ba022362ac5450131a4b52314d0b3644999792fa48c819012262ad2105991b1a240c838bf1d43c88125a88b2a1011a24449098925a62ca1b2aea814f3bc53d4d46c46d2b3025642ec87aa6256798cb11b40c4c4f71174ddb510f29abc8cea02286a487baa21e6969295c45e44cd5f2622627789896e0f75358b2fa2923298905da924082dd371de624989015641012dcf722655899a8615626c98889afa818989712922cc288bf34251cbe9112f2404c4a3633a33a534a98a91de988ceab251c8099525290858cab1ce46cc48c69de29294880afa3dca1a4e189093674569911962fc8889d9e6236a1a262764ad0711b1a29388da925641e488a020f341c811494a461d4d545a54c49988727653c3f9232861cc8f8889e62a414a8d9de222679171662ce4aca19962c663ca98ef09e60c9595727e25d130a929a544f70ab11346c9d87f1de2a496af211b11b544f74042265b87f0933dc544ab1524b48b902236818819532861568b90156575)
(br 150
(br 202
(k 7 20 0xfb5d48785448f352644b188fab2a685b95a48c47c5b95620ea48264f34ac5d4c4a0222e2b65b94914943c2951f246564344a89024a450499242a982ed2b1f62fc8390b28688941216404879262c42c4a89324a4168a094a624294491532ea4acb70a1b22322a88b321e3ec24d49312a6833ca18b7534a090220e9188f8539f642c838ef14a9389387daa2888a1941132544838a4a1e256a690b3dc3bc545074ed1b)
(k 9 30 0x15910f312242a689927250c175012a2b7855a2248c3450b0752221e5311911115652b0752b2544958d12622a25645d1914447b823ea88af64488a9a2dad4853cfb1eec48a895931245cef54c50ca796b2da3ed070222d49311127049096360cae9511320ead78ad5e41d4a8ada4ac80a6e1874849c9892ce2a65b9110b58f65e54d3462426251714d4ac91a3612b3dc518a72f24bc4794f02e9e61d4538cf29a58c58885af24e42dc7bb168f83aa626243dcbf1174447394910b3ec54d430f726c4ac42c733bc2dc23cef2225785b865a1645c77a462228384acf30b719e858ab14a29c658549ce2e27d83ab1222e888ad88ba92d68658ef1e66247d91f29251cbca9a2da534919a141c1de4591716629c838cb17ea78d09ad29a624a48a096e292839711de42cf70bf22241d3b05ba0245c888e70ef3ec1564d8b319e9893b2bd1b5d49c94747cb196d10255ca496714e26c5f8459de52c678558ef4cc9d8e70b89e6484a889b3ec23e809961412a68fa1644442d431410f342c2ac938e744490a5615616b47c779711363dc4f8b327632c7da1623c6454f28e31688989292222a1a9a0d154c659112424043cd1f0b74ad0f11128e8385e4b8a2240468885842c889463ed271ee4cca7aa20b75350f1475248f89da2e2769095d0655b537083888a161268789395e3dc2bccb0992fc264ef139222738b68d21121de67ae23a8a916e21e0a3204ef0d242c5f8af08749c4cca916d59c20499196132444490992dc16e3c88113262488a9e2e89c89caa21a4909892e23dc4c8af011744249410cb42c4e45da1e2a27794a16e0ef286625912de55d6331651c50d513064e41e5270c22a2bc97129216e6886789222ea087989b9de9da9a8db0a29a68529))
(br 166
(k 9 28 0x8384da520991743a8fb2c44a82911211b09b1d5395449c8fb15e32c5896d112838950f2688b78beaa24dce291f31e6a4c0b3a0fb3457111b15161494a8e23e46cf72f2082344a18a1b4aa485596d16e25c6794f42c216c899d2f252541149184ac9612062d60b11d51b08da2e3c833c792525683c99610b24cab10b22eac8b0a8e11723e49c959576949c8e72dc46cbe9292d647c9c95910b49c7b94754432c95152988c88f7191196689020a9166d792b2ce47cc8846c9b2ae4dc678b313e16e2ae5891e25c184952da2b454a625bc60459aa612a9c9851028785b85b88b15341ccf0f327e8b84f9662a27389f99627e778988b0a0e2b2958839ce3bc8f9036d42acaf05da0e53c739032621267d87d8952bc5b5510752c48f08faa687828c811562b42e8b112651c3ccb710750c988839de20e65ac60932ec5690710626c224e71562dc5845b94125e4ac33d030bb20c45d311f6b185b4bb43c204499662b647c5b9e6156658778b116e5788fa7631e36a5b8b153c4ad4746c2da49d430a243cb78ab22e2bc58ccb29e24c588751662a44d8ad05239d294841cc4a97912625c208b305634a161071552710f2bc42ccb11e15623c9c8ad20e27c9b83aa4e3f83a89208f33c5d07534433c104cb0f64acb10cb0aa4d87d90726e23c3f8491912b23a8d11621c84f8a22dc2bc23cf31f62a6498b319e11e4a87993e3c83c84989b3cc2e8cf1f640c5183c9762acd486a42914315a208ea24e3497939c11e4dc790390e747c858f346c9f9790fe4289b8fb2764c82652723e132858b71ce56465aa20221072550b095584d4885996166319511515e4694b720511)
(k 9 44 0x99aa2b08ad0ea1a44c8b322e42c310252149b8610fe55ca59870518f321629c598bf1366acbd8a913c2486110a2924a42155131258489907146694bb1f6938585290408b71362fc658e7484598ca42c9b971022074149911a21342085b9122ac4c9410214a431121165512921fc5e49b8cb1f642844a020629892e10a9c82520f91320242c4294129250c42d312229f921146695630e61b52c2938cb2863ec26d372b25244c47332a4044043ec9891e888f224e4c4b6949079ac25253f2b2404889392426950f10b21e2b49c89922e524ca9413bc2024c442d5129250cb09472c63bc839394cc2aca32a626697923151204a587d8e71fd751410a21643c97d0d22244c8a30e64dc4c54910248503033c311962fca9890a3e39c778bfa0e2645e58d11151c42aa255c41d4b0e62269b91729258c1d43c9494048787f2064e5850b11111e6a99410b2222308a90d20b68ea32c5d8351462c56314a16430a42161485370cf0f2485010651ce4481d52113e48c8b8490b222483937206408b0a922a24c8549172164fca491f26294848c89901222a887f27e0ea5596109f2642aca90ab1a439d294e44311710a264be91134a1392ed5129652410a1e4e74c44e4a913651c65890a0e0b754d23123584504810a92729d8b094922e9480a75f56338a55cb6a425c49d9592924c42ad0328226294881a2e9b8504f322241c9192926e85839d390cb4048391131242c948812826553f1070f34dcef22c4a489850d0f25e3cd6121640c5850712f654ac84ca922c2a094730a5d45d4b0a0220ec48ca8b72b4f7))))
(br 82
(br 142
(k 9 27 0xd128614331c4e483a6e20e7389c9562064857d11f20429c491393dc204850c7202c4ab233a77850cd15bc15e7391720e2a44c9590d72c62bd391393228f858ad211648d4311749c2bc68a1e18e8184c88b3bc44479171272a989c9ee9e82c9792025c4839431a21252d0989ee45c9692720240c8788b8e711727a202a89e635c778cb20e50cad129206b48948ab1840ad2aca1913545d90af2d2e28b4842956c48459172041a23cc5d564564490a71a22069e8a99ae32d110cb171222ce97d1ee2044284915a49c90888a7a116b48cea529b894883aa240c458f726e4b4991031de44c8b8cb1ee2d2428ad27a1969086b91627a97887a5a25232d0713263b4a1a22bc5f4a713241c96937286266779871074a454877a2e614b784055125e45cda90320e4a4a1abe2868793f29e7151b07b93f2c6ce8ce9a27142488131a4b5d50ab2ac418991a246c2027baa25b89315216e4d87992e28c45c79a5e27c2bc5451b27e564969ce23e1668989f4e426639cb716616e8da221ee4e44cb120854044c92d2d2564418b30c66249c88d11b444498af276538548e740c47c24468a26404888a8a061ee4d87b9021ee4b89f32c1468da0e06157c538970fe624a88578523dc839032721564c9ae0d1132558a72d6116918732ae4ec9c92b15344411a55a0615e739130b741d7b1531cea1889896aa641cef081943152b891f1134e440c54b1241c345592f25a4888658aca0610345c87272af883a5a1a21fc549662ae1313dc611322267396e13157c73a361262ccef31d75)
(br 150
(br 194
(k 9 29 0xad21e8790251d6311e49c8592313727caea2232ad48e8a424042b5710ba28ed691b0810732b42e971544d085e4ab93d28693a82143282888445910a1a16a088111155c45d0704459d3719b46c204a0aa2222d48809175c4589a15b411e88a9e13e43c5591f1ee674ba8b4a9e45ca09a11126583449f11e49c548ef1129d855b124e44442ea9c92145c8588f8af16e4f46b9461f6bc83ecc70412aca980d09a3455d0b12a423c31c8141c1f6448c90b243c7991139241cc497946c644228991e49b89221e0d146d3913945c2dd2b27a28224848af2184c48812a221e9085b858d3946c2dcf31ae4850115316d46c3095f28c4ac504c48ba858bc88f18e45c30921162205070c5a729b88b92114346c35cb72f25442ed011011a243d0b136117244689de18e1e44d9511044045752117931c3c8d12728382dc858b2244ab16f2e258877a6e5684ecf320e09b3ec8b8b731c32d1b0c739c18e4d88b35c22d5124e28622c9104d868a4e4794626e2aca895d1f685a2232835d890993449d)
(k 9 30 0x1125e4b192309b29c5445b90b1564c9172023ec798d115e35c738f713227d6d112282c89892ba6a49e88da0e25e16746d0b5e4345292d204d3bd170329161e48096e032ada4f5791621eea889f24657442d910a76243a88915e264248792522828b96949c20e948a1a3645cb49014ec0f21a248ad27048091b43cad0fb5641f64ec22d0b0a749c4c8b726645cc72b639ca887d9562162dd2b0fb0e726c8f13d2de52c9f93b1762cca19e616d3ed1b09d27d1117133a0f34a47d97935a6545595d166688b696247c26589189124908bc8994f451d310345315c51720220e14e41c689711f63287d90b48446d311014dc4c90f06545c11e8b8ef13649c878991a2654a890757431cca8ab26e3444c8923522e263b1220e9e95a0998c726e5e4c4b3a54454d2b24241c5d56423c398459664ac408bb09b39ca8873a3645c23c6b96e13221e7d94b2a24ac8b99614e26c9d0b31ae79823cb725642c9d8fb1365585b8d72bc50c45cc74bc4f8688999ae31c538fb15e45c5c50f1794f5370c493d31c5b5a10af644a39572b223c4a95110683a22d29390d121632e24669d0b14e53cc713b15e7d86893a4ac1f66392b4e42dc8588b2727998917941c47c42cab2e24ac7ba02202af8638af1e64ecb689f2be41c5388f4442ac31d2f26c266c59ce09ca2e4bc45cab1ae28cc486ba225b86ba0e1072dc8892331c2227993620e45ce70cfa2eb6822e54ada7d93b11f2b256c41cd71ee13a988f342d6f15f24616ea097150c22e7990b11f50c3452f3bc2dc8888fa164bc539231463ec2b6859de25e4d85b8fb39c48c7ba8616257aa62ae54c3dc65a8259c32d2b14f3ecca81a221c654e5a934a1f6a189885b9eeb88b88a7a6277898a1628e404a1af22229d89ca0e2ce4e58946d75))
(br 141
(k 0 0 0x0)
(br 158
(br 186
(k 8 29 0xe758c899233cca394f28229c598b78761ae1e65b88b45c2721d9361ce32cc718e29c7395315a5f4b087b13218c28eafa720783fa2e7d89304ca7254889898a2ed282ab121562be8b92308b8af14eaf9f62de898931392a48f99514f6253f0d1132152c4ada2722728b91f50c2de738991522dc9d1170764088891755c26488aa222e1229c95141c15e9796d2864c4c488b88b9ae5cc7da661f6ab8568d11fc32d2b40435c4049995715f48c4bd312762c65488d1326388311141c7986b9ce4ac8fa06133282898a5a4605b2c66a49d9a5184a0a622e2568a0892262a89790a0a62b084c5173441315f5172469c85c54325635cab89b2c65e4b69512c24ecca94e2568389931247c409ee17d45cef)
(k 9 36 0x11158c26d5d11a156578a916e4ac688ef2522463ec778d72f279887a0e31a29cf70a922c574879031f64c89787993aa187b92754444449d5d52c5b4888ac96e3bc5494324e64517079a524ac739791f61ce81a7e3125651f088aa29985793f2965441767daa62862cc2142dd3f23ea990322c3eca716f17615e6388996e0aa2dd3344448c898c70d757c3cd6d2ee404549272ac2fa838a74a40e68899124649c77929082a0843cf3222214558c714e9d8322b6abe5f4a99572ba8ba42049a265b4739032763ec5b4ef0ad2bd210af43c2b51f2c62021567d8b72ba3cd2701a916948348908ca548a88613dc15e2b5214cc1ae909032a2408911620f7286429031622bc569a215e44c41d330f2274818d11241226897926621e538b19f62fa5499123e405310c3ac2624bc9332ba47cb4ab225256457a2e2c243c8b93228615e20ea18b721e908991a215316e909a945c808ab8bb56414e8793615957ca19d121e48cd4890ac26449ba663364cd510bca6e5445d873956274274bf88f31c5750f40d116949c88b86b8ef22e2bcf314147c7386b9ee26e818478f332ca18568a1ae25e4a095934a624578911a25a47b98e26e878544c49472b4bc93b41c0fea8aa6344f31462ec598ab1ae3ecb496322611411e7b9370fe22c578395c4c489b2da0af40527256324116798d218e838688621275f4b688220e548459225442451f16220262449cab48444c8baba9c8459021662ac165c51920e43487920e2049d0c48b212a689c10aeb12ca8290c269451d792821e4c695912420e4e4c708b4dc4189baa61964787dabe26ce8845a064cc5e42ed6f2021cee08cb0225055115118e7043f8ab352634a98d12048784918b2be23e4e56f12140cbf853aa22f6a984095943c4ec73a8653d63018861162105212e24ccac9531594e46d5510f257a22322044a88790c25f46888124e274448f726585))
(k 9 27 0x2b21564689b1629c95129618e26c599134cc25e98a162a231ca0a062225bc7b9132dc4bc99898ace57c458a72ae2227d9472b2cd82cc6395325e898488c2264a90f721639c8194f25e624ac8812a647d431de1314bc44c8f2be25e9181da4e27c3dc4c5273bc5855112926413142d33122084a90819331ee9892916e5385b850d132be3bd3122245854a3e1534cc444a1a06344778f728e4ec9b98956444b4a0a74e48f8c9296204818bb0c92a48895924e83850cb08b13dc4c8811521dc4899124e5a47d8d12b2444a9a1e0f73cc9d92311131c4785492250c3dd331629c8791732743cd5729615631d035d44e55309c9035d49d8b8a8671443cfb11f216a99b524e4447796928256899a6e2049489ca0e16e44a2e0810a1a6252c54d3b10651c8382ca6e2c4ad25214341d6117f24c41ca922cac93308b1f68884948424e1de5cd3b2960a9275330b093a97941484ac99d2b65d411644aa21e47b822d3b28229c8b91f4a44a49d9a2133585a908522281b2a24622c22654cd398b10c839911944f94f3426d47391722c5f4f71625853926e222ac86110211147c7d937504a588fa1e2a2858a8a063bc31ca08638bb4e4818f324e4cc2be56a6e116b08a793913347c3ec22d132963ccb78611063f93b13e54444d3758c87842d6305ba16459de11615a545372728383bd132063ec8b9410924449c90f24e4cc8f484192548b096e116598a722e044a08b12745847961416d4e46b9892a227c5b8979e61e64b888a160d14e4859952a67b89897350c3cce70a19f6505235d442ca89023bc4e507085aea818bb1074a487894a4e4dd3f)))))
(br 148
(k 0 0 0x0)
(br 186
(br 74
(k 9 29 0x10c9f830849136164d719e8882c8fe1c4af2862fa548a70993bc4e4b311739c48cf711751c2acad0899ee80857a0e15a4e825e06a721cc4e9012a639c9d9312820d40a97925648cc90ad1668185482a50124c648404c935c4c96d27639c7788d65433c8b9022224e4548ad28e204598cf47c196a888d12626c4f90108d3cc4e92f1ce2b4a18a91de3dc1566b8f720e152648799ce1e63f8fb19e274344ef2868b89995313a8582ad1721641c6b91f40c32d470af9310cb42d171173ecc495109d50c4e4ef29241d7d12b166408858a09de202192a08410e20d2be9951311842cd111175ac3c88d1112bc4e49933c2b4649ce192518738ee41c4e5470ab32c40a36a689c91108d40c4e864a025f88888b8799161844c8d125e32c51a1624673828d1b15a7788f085a563bc73aa620245c5ed3153ca488b8ab4f41ce46c918ef1ae55c8b8870d2578a70ef2cc808a3a1623c659f617e32c5accf1ae27c53a862162cc578ab47c2023493d26229c308391260d20a8479ae3bc738249f632c0b5231120920b46514d47c104992a446cc891141d2d)
(br 66
(k 9 36 0x8b939136544298fb13a13a8589913e2446891a41c2aca309d2cc245011010e214345c33d1311e47d31131504689072b41d498a922042dc4fcf32c21166b88599e0c7274fb0b752c4e4a32a226659a2213245c4f8f208d1465444791f2b244d311024440ea9891120e3cca98d11ce4e88913281845cab20e40ca702169f94124639c898f34c4a8a2226439cb7146222598ad22e11122d391171ae4e4cb08d55ca384c49322ead88988595b2068ba862864e4ef13941c4fda91172a29788b8b990b2464bcd488f2d640c5928e324a99610d22244c9591a241c545411027b82453120ea4afa0ad5059515f0b8a2e1a280b6a544565d110156c3bda962c5b8932f63bca195928e1ec3bcc92de1e41c8210710a49788da161732751708213a68814a561749c861032d17256559031a228c6491a0c93dc914c42e24adb554c2dc1a48b93a3bca890b04960458d9530a1746b53914f3254111b282a4819256a62274488991913ecab8a1a8215a6b88910b53c5c4a7b524fc34a98a925657d0ad0c946d071021ae22c8587f1f6104298d112e2722449b08d8532ac8598e18e4f87d8f32cc45c46a061565e49908d41d115342dc4c89105ba621395f4c49a510e24463a2e272a891f2ac4e4a31021561ae2644fcf31165b98908d544488cf444286639f622445c958d727444c798899112dcc912313a59816e8ba663ec45d3916631ca19512764bd4d09912226d9506796651c8f8891962350314d2725688891712229cb0a0e05c5172ae624a49072c254435cfb0b218453891654bb84ea223441529e122989394053d07992f29a5643c9174c431d110b88833425b851312614c897946c9c9950cf5444f8c903891a399010648652ac910194510eaa8891202624a7853af231c5e5692625346044927256848831c8d882889791124c84882991a1dc81030a366542988b2cd1d)
(k 9 24 0x1170cb1462467b8e713e3cc32d071663245c47794345d3921615a818a49622a24e84bd0b12f48c45c46a72246a189796f2742cc5bcab44c276898bf25e344a086158448cb10ab22e50caf93f25e3bc6b8cf22679a621ce33c6b95b1624bc8394f2ae4eca58f7266a988109f8a328e52ca994126cb084da262628591f058a6652d5109d40c408e711f2648391702ace73ecad9612161ce4f9171ae1cea88a8a263248391a272274839512fd110f71de2c4ac8c720e3243447d8b5b2262cb890145c1015b51b2f645c5bd431dea0895a1622e15a2d6da8569a240c3c8610ad1cc930e747c1c4958f30ab2455916b2c447d470931740ae31cfb22e1ae8099216b46c5596f2be5ec40d5111b3bc3ec9b09b23e8091e98846c64a7247d5313323618c32473873a565789f04d95e7994727e2de6b8c59535ec3ecb30f31fc2cd0b09110b47d010c70f332c6b8cf27e2cd1720e1564c5030b695f5bc45d1b18b4ac5e53f08d54c6b90b20658a2210b47c839172054d159046a66c58288c71512b4b498529a564448b12862263455340c44d6f0e72863cd390ad11234479a021164e5071432a68b8739733bc5442fca88cb1ee24c56a6231c345013124e42a2738bf19633c63a262e6779070ef45c3bc7392350d1b1531ce1032fd1b0b245cac8f718e224309028e841ca39f64d9312224ec798c925e4047b84d97e8d8809112cc404ab24620e8e87b91120ebd8839430ad404a994157c8f9170d71161166781856f3dc33c8fa361aec589797e1ee3886b93211f33ca311b0e6658679f615a83822d1f19223e8d9010ab3ec47c9925e1368890731d0b0798c946c8389f064a8239c4f91d20e1e44789d2b4ef13108d9f622cb592f27e4ec568895b480845907132164448ad5ec3bd1d0b8a22af91f17108f505172bd2d)))
(br 152
(k 0 0 0x0)
(br 194
(br 66
(br 142
(k 7 22 0x18108d1026a42054912216e4c8b315a2369094f312a69392e22921a4208512f2694809111021843c8ca292b48a493922c3dca48455bcd0903306444a5822a661844c95f5c43c90710256ca39a52f2be813c7791f22c448c9132244879272661e47ba7a22e11a5d8ab14e11c5989c92724559)
(k 9 32 0xc92224dc8b90b2b211f4e48b91a57cca94b21e4cc93864a6e5844f85f4ad4cc7d8c71921143d9070cf29c9d0b32c2ca88391a39c4dcab17610b22c799330a793a4dcc898745c3096e16e658558be98e888a18ef1921043a9611071c53948416e32d012224e46884188f0ee5446888124e4848d082a081c41c45915922e558c94e4f704e8b723e23c9b8bea821a4ad0be95a2ecc932a3448085b996448479531e412722ebe96e4c8910518e62ac38a459632f2544ad2822043c8e29320a22543294112645c48c909161843ec458d22421c86889215c4784598e2041c4c906795f22c891231e44c8289ee5a57d0c7156116e2a0224431c184b729645c478d12d2156a88b1a1e40c58d27151156c485b94e202658659ee0a620e16e2b98b22c689110d11541c8490d22453913216e25cc92340a2678c71ce1c4409951560734ccb7202202c485b91a15c484830909162dc39cfb28c50ca702295a5e5071a22649d4f427a808650f22744097d5242e91b095a22133444fb09d45c308a8a4e5743eca786393a51c31cef19543c2ac569ae0528884e88a2c6b582284793a8b88ba0e156308cb1ce0c25b941176908d1058d7d2de23c4acab302564a093b484a993722c4889915310122ca8899a225f4155211a949c45cc721e9c8909470889f65e4b890f0ef3cd3331a6243bc7d9831229c8419321365589ca6e2868589c921504d284853354450c50cef26e41c688994ec4e49595b26e5e448951282444e70e729e3ed2708f1566594946c1362044392711a29e648b70c23444f8679162362ece707340c324c098e175111122644e9491e428241c8089b21e4dd392f657c938ef2865248190b3dd4d))
(br 150
(k 8 20 0x47c2acf32925ac264d713b236a1856a0e14358d9d24e0e2248811514444849d0d70fb33c3ece717e3dc26d0f19613ea191f07b45c2fd07067a221328d90742c45c8091b09f41c8f11115e5449991729e524938492722e2d6a6e26626424840a825c49b9de24246c1cd112824043dc490ab0649384c8b6236578888f216b744649392921253710123cad1170933ec458912747535c739f650d4f31e2a4a38c90af58c4452710b4843251f12723c33c9d1ee3bc3bc7d93743c5bcb591f29257c9b94f24e3244091145c2bc648bb1f68387d88390b2021027d99e09358caf2d650445d1111e49c3bc799011a21c4478a90ef2bc8389915643d4f10b1f63bc6497169c54488a721e62bc739ee8d8545370d722e47cab32d4d)
(k 9 26 0x1690c907233cbc94720e23c689432b41363bca187b48ca8a7211e32455a2217d11e889ce1561de9c941222348714c91ce24c4787b34a6249989ca46a98798266a88e24e47da22176308a9a861112bd0707132c538444ab1244ccc9282344548a99394048d0818712f2888d12824c86b8a0a263447794b22e41c5f92721e3dc811011712021e4d29592a22293a2ae504ac94320e2645688891e54d9513728e1365445590b20e32c4dcd711b2168f85d91723e7388daae143604819ab19639c5c5512169982a86795e39d0f4444ac4ac4cd1721e184a1b6a42ca0926222272249920ef26e8d97b3125644448791a57c5495b15141c8190b20250d7d0b1867a36344a0a22b089d0a89f626e878d720e2648133c739412ce5e4549d516642c879431ae7244e49922e3dc7793d0c23eca3a4e126272a895f21658c93947102c682a2998a894346c5456d2162c2bd93d4449398d1523dda51390a4ac89e9075f5a93b25445483891a0f4164450920b21c888981104105910cb51c1a4c91472241149594731653c67a021112ac5d9021962ec6111122e5b44ac9328641ca393b0da99ea789594f32465a3612b46c2048923e53d410ab15e4042ed0719635c8798729eb0a42a681274e51721e654408994f549)))
(k 9 30 0x46c5588f3ec0d93f30e5ac2ace72f62745489f0cf2cc11c8b1ae1568b84993323e5794148456881ad23444c846c730732565d88394622e5992709d27c27cb790111e2cc8b95621639c4f87990b2ad1f03990113222ccf1a2b08908fb22e6ba222422764051b2163448b95913227c4e8a915e448f707395620635c9f8a71f639c7790f1112ec27449cab45c549070ab2bc5fa42191545010798ab14629c88a42c480e2a8a2220ea99596f42ac4cd114bc1464e88b9e6624471210cf29c778a19e622ca08d15842a664881224072888ab2b449c308899ce4fcac92317e1ceb58a71114cc35d6108953411a7da3e276778d107110a4446798745c8785f8bb2b28392f37a2b56f1073dc5c4994f42ad4910f1014bcc488599248427aa99211f647c8789f132798978ab48c54ca310b0af26cb6a2211142c534c949c17e39cab5644445990241c1eeb58a30d74443088894e34428c9910f2044448f11139c11679a2e1e648c738d747c10251a0e1e62cc444cf1ce224fb12113d4441e66ba5647c7b8ef08741caf0939ae21e678f30f323c544e70ad3bc54c73a8641cbb5bc5442a27d8e25045c47396d2f208a688912b44acf70ad192132c496d49c324c79795341cc958f329a42c939014443dc83a768da5a22627a6251721647c87858d3d13d62447d592a259c898a748443ca0ac20a722e40497885485071615b44051b1a22658d)))))))))))
(br 107
(br 129
(br 99
(k 9 32 0x508a92642e84d11e1942a54b21c188750aa08f264328ad10b2ccf7181099444428552da49c2cd1d11151c494fb102514809311e43589981fcad2467da422961664c9111225ac21856a7a21e3385491e1ad170ad13e1ee548a11364e84d8f70c246887a2613e1f62a8870f22cc8f867136234a994624627a9d8fb13627c4d5211234441ee428912b44846b1465383f91d13e2343a90b26244c5991124c5d88591115f48c851965fc4f51f24e0338c2c293b13685a4a0b348c0f0918c2518af821d231143b87641ca983d95a09442d0110b1a64ec9903f0ce34cbf96b2861943588919641c9d9520838feaf8c61528782a49951c0ce3f90f28641c4b8a32765fcfb07ba169982b417ccb13a2648596623443c6311241c0f23f98721e1acbb0b344c54a2e0fe0fe8b88593249824c8582910a274879522648992722e4443d91e099a423dc370d624c9f13b06327c1962344e8f24dcb183f93e34d172ce2647b8b30f726c26c9329ca504b0a321610e599212621c421c3b0e69285050b29e5d4ab91d0fe4e51128613e8385b0d60ca2a45185513a4d84ca2e16649827c990ca478bb0992b4bf12309b17e4c88f2160ce56892ad627a484bb12129c998538f211e2b51710f24623c4d8d33ec2a4a389f14e4185d89b1541369192133643c2ed3b0ce1ac418a712145c938909a62468093313e42c27cbf2268884f8ad27a4dc8094f23a44c8f8a7099294f709909926c26ca713e2fc9311724652c5f84f94a24c27ca90792ec2fc4793323e45c3c8ce44c26c4f9ee11e17e919a68397a1462be2ea1e47f17e136569131462624851f0ad2f52529a1234950728e29c5049326614b4cd0f0a30aa294ad8790d63dc9d95f17e2668593e0ad48454891a4a41ca38a1a962ea519133ec24c5986745cc9)
(br 155
(k 9 25 0x5f8ae0cac984fa2222cab8d2a86534be8d38e64c84c8b12b44448d056865264b32822a4a497e2b6738a104927c7d8a729a5153528e29e5288990a3cc17410e338fb48c9d91703f0e62cc199e627e2fce713e24643c9f92b276132528bf13e3ed572648f88d1522244b93f21e1fc5f89f2fe25853a8e13eaa83cd5d28a5844f8a28ba2fcaaa865342c44d93d22e17e598a72fe5348793f13e8885883fa2227c2144f8590d65284c9661363ccd311124a38852c85afa2945d11222226cfb17e2b97a17e48c9d06844ea8a5f90224a4e4a59572865244591f24249c899312da2045249d15a518518a19160a955c26d5f28628c89885ada2aa9889d29215a8b8e62045294511f1162cc278530be4fca78b129645c538413cc1cc489311172b47988117a2948512b10b2965742cd2511a7989d0672c4388bd0a517a4284593e1e68b82c49b3ec4485197e1e6538ae13e2cc9293f22229c27c93946999920808a90f22dabea4214ca3888a6243c4453308b45c22ca7111264295272262fcbd0bd2c4408a3292478698c905295a0fe47cc929679843a2e10e2b451840aaa4f827ca90ca3184ca7e44c20456a8e43c3dd0b11e11114e4388d1361224a88103594e9f9472be2ae4f90f09b23c2465388f1f62464c89f2263f89189f28c1fcb18389021cca92c4cb)
(br 136
(k 7 21 0x14e2148592b24e6549a9252ca48c398bf19226c5949f963494184952c42549b1255d48e856aaa11e7985748f29c43d3508f21423a5d9510f2408478a72ec850821dc8385d0ca2b4588f319224ca554c0732f55312a4d4429950d2294990569ce51c2f8a72fa2c4528c928c204478529766984782a89514e21c4c97a4f85f8851252f4538c933c658b3)
(br 162
(br 121
(k 8 28 0x43a9e56c9d9432aa2549a8cb0a9484739472ae24c4852b12b48c13ca51255fc9f89a93114a2749f1a624627c9294e19e16265a3a0fe13a64a2e30a32c9f91e1212a5011470b147433d212aa4fc8b88f4f424e929171a683892853a2e4ec998afa4624a29c8f08f27c11ea79260f7494b895126622498afe282494cf1314fc27c4b8891363244a95728e4ec49921282858928cc8c25449f92313e2649c91749c54490a3a29e48c9e92112e26c4f93f4acbd)
(k 9 35 0x17a4048984c82c44584c96659d0b23a44c9ead61161662e9520bd2143905d1ec10a5e9222822a4811f617a5ac589760cf2a45f4bd2aa5387b93d16229d2314f27e2c44088f13e4d8684850cf2c44f89b24621ca14942cc9328e5442cd350732f523256474a69534954f2023ec988a70b35dc2b9352ce50c9091324e5fc9d9170b114e1fc6527e51c498bb1026989f8f72a25d4b59571063ec4589309929c5989f1621326994a13e116408bd14a4fcc904953d11a324a09650ce8b869a1640445d3326a29e42d3109e9332be8ba3a1664b8908a1a4a7b853d172be2ec8e89726a3dd8f10b24a4f498aae216958858928bb50c50cb1296474538fe19e55cafa8e22e28251c9c8a933c2795713322e5d86344c24a3ed4f0be204cd869952918589172024e433d47262bf81c4b112a1132c49e902584a088d1321626493326a5b4809314fc4ac214a927c4948985887945c538850b12344f8a52823ec4591e65826c3f10208bac249d89292714a096650c5885899523c5251d34227c1286988f246524448cf10e27d3916b134468550652549a8329262ec398c92fc264588bf2c25341c9310e22845392113623c528c927425415250cb12fc469612824ac2fc7312e16c5e49b0f606545c9f933122154195252f417e4c93e2467d82be504439a12a69284b12626c959392fc2f521286234b685512a458584650bf45cd30909271a625c4d91e474851170ca1143c8671321043093f29427ccb0a554450845921161179194d0921246928409f62da24240a8208b484928ae05d4948f169242a3816258c7f51c8999f4e44ed8d16159499890869afa50c959272665ac9d9252ca474488b12925a49fa7a276a897613d1325f93a1ce2424589f40507))
(br 101
(k 6 20 0x1025d87b2463cc3989f16621c518752da4d490b02234ba9852464e49e95510a29c548731925089526210456899)
(br 169
(k 9 26 0x1460733cc3d8a314e2842449910e2e89b10a24c09417e92ad612e4945f91e1e6ae89294e17e29c5709713229c9892626cbd09b48c2c4678991e629c9d0ae91e5b498a8e0a61144a814cb133c998fb28222c5388d15224cc08850d22648108b94f24e4cc9893f594539250ba1369188399e2465193b1e65f45094747423c5f84926651c3cd2508f29caf85f9ce14e2b8a110228d550cf0a31622a42fce7494b094d2721ec508fb14e3cd35050c9d03b15a51a4a4cc128448a23ec808299262424591712529c0a34d4ad14e284408910ba4a83faaa398570c624c4d9070b220430869112244468951251749c892a2e2c4bf0b124a1845f83522e15c2e8951f641c1cd6d0ea2447103999e22c4d85d1461fc5548115547c8793f2a43ec4989b21e2445497a0a91022f47f19e45c4587723e15a2784e92e244853243cc838a70bd26a26d251026983cd071212b4858a39a624c9f90f24e44c8b8992464749a91f16228c4094a13f2b41432948719e4c45f8ad17a17eb584796228d2520247422d391335442a5631a64d4bb)
(k 8 30 0x5509284f9622984288a262549922624844990f2cc41d412da14d3248792a0ad3248b24608a2cd1709b29c4c811656927266214aaa86262a68679661843242752128c44c549f60ad089946282988fb33c4f93a6141550706919254a4a0b3494a7901262224468324a12b4548568d21842b4fb22ec0864822cb31071149d0c21cc4f9173cc0c93cc519232cc5694e17e4cac208b1541546487b0e21d41d4690cf3ec9d09d29c28cbf10a264570821323cc910be966214839a620e5d8bd27211a4c41e8891364944c4850855ac4c4711265e8a312512a174189812da5489d1421423081503897a1a85e85a06451c27c4d90f24e254ad126184928a313a2a8275250c22a4bf0a314e40899584488b123c28c28e4f4bd10e27424a5ea422542344997e2eaa092326a1263ccb309d2642f45d9812464d5010c2b08678532c41e6548bb20420867922328214c91325291d)))))))
(br 135
(br 154
(k 9 30 0x2cd2f2220bf444b32964e4579321544e9312421ac4491331c468a11372c45385999213b31cfb1ce2262742a88b2166784e93925642cbc8a912e0992743997e17eb587695e2562745311122c5282745525a57cae99219e2489c8859323b4c710b53c32415225d2f2745284926e31c2648b3ec4b46794e0e654d330cf39c166648a70c72fd232b44444e8a510e39c9195d2262a4458552422c46490b20414e194598af25a9c8551422425288126239c58a521112264c92911642c578551f6274529060638f61dc274bd91321c578830735ac4592914e4ac7d8444b316b44d3b0bf22249932154d3022498a8614c3598e5acab94d15233c94856a721da5f89fa2619e4a8a11ce0ed2b4999292c45445786127e34c988a71ce2952f1025d844d2905d09913944c948b0a564fc651a442c8d1421a124c55032aba2ba4186a06942d230552042264f43b95f2ca48c318a1112ae890a9e5284e94e10229649855302998ca95e0ca2b49484cc812024b4a50a5154294a10552c4bb04c94b25e8591314e3b537129226988b085394a44454cbb24e53c54c9bb0213750c5d16b302a6880a7213a9881cd3d4a4d315710234c4c8cf25a1a69ba3a5b85d8a70ca17413d871921d44a94f0b311324c7b8b099e4fc5896729653452cb72562ba918aeaae17685a52113262132a58d322c4096729e2ec538899624bc4aad60aabc83987f16b22c8e90b12a2443a8971f627e3dc458b708252454459b4a0e65798523a67845a761553704b8694a44a91d05315452a660911cc889214b4132174930911ec858fb12e17652c578ad25a4585531ccb)
(br 170
(br 99
(k 8 27 0x132498872ba9c9292424b45f91d2f24c444a4625e5796b11a1665084c91e53c2bc658a941c215110a1196858429761664e4659161667684b5110995845092112244cad0d329c286658658ad3dc3dd331331ac41c88aa60ae278539764dc0994bcd322243897ace4844fd4b0932423bc99a261962b44285990e4e44b49ca5e2ecb58b1a66132c0843b4a1dea59211ee44d2312129632c97897a663b50b2942264588717e1692b4ed1a6296578459961da59891907284908aa20e4e49991325a484fb)
(k 9 31 0x85214d32dc7686994a4cc7393b0b748c838910f644c1325b9262724189894e25e7d83994225c2845492d2ec0e2284732c42dc4c96b2ae534c48912a22c488855292408888a7839a26654c094b2422424096e25c58ca72760b7484a10634c5610588bd1ccaf16108b1021024c88e9421a64883194a3dc9890a2a69992d0aa102768bb2cc2dc5d8af0f648caf88716622450885098a1624c5089122c538992b40932b4bd1422445889914a204205072623a85b824cad0ea769072c22445495d1325f88583482a88585a1a51113734c444b10bd244405951cc988a520e4ec3b4811ce4a84c84c8a52424444bca712e22d37162254204752763ec3d95f24624ccb0991510921332264bcb70a91426585495eb085742b8c29c89c84a0d208224b0a19649824a5a5283b0991963984ca9a1c4294b105291a268528ed11a1c4288a91ce2647d8cb07a1ccad0b10e6484bd09308b2dc768831a632c3082494a16e294a10a12043ec569622a8858b115a5fa522a62a620cb097d2be204549391612a64ec54a5e0732f4af3ec42d370954844bd3117e1da4e4a995d2865e4b59372428989890a17a604988910c69985e94e226458548af252204538751426989c91317a4c8948a715e584429371611eccb088a1624c358871a62c43094a26642c988af24253c5088717e2c422c9b1261cc5d8790bb2165682a8779da4688990a29cb715139c8f))
(br 178
(k 9 27 0x13213257869a663ec24c888d322c22cbb0a115a2c85d9132663b8988b12f4474324ad17a63898ac25797e888c917a6443d8bb1421421e8b115a544a48888ad244ca876b021962ec6993329e44c9d92324e524caac20cb4b45f8d32264ed310b08e6c6896893a222f4498c91da5f4c6876ac239c8f13311e49d072541d48e90209542c254fb07541c4893a2dc4f48e97109d44c408beb0216eda88988223a43876ac209d4c4950ed2fa5244093d2442054b0daa7a8085f53d4448501a5396a4b6844d3924e352b895705ba0244c9da6e4c90706917e88832d3d2b42dc5b53d15a41c89b2222258896847a2216e56b2a2026f4768bb16e655610bf16e2c476aa22042449d16d4a42169b89d25231cb0a621da4c494b0226e50c44d3914f41c918bb27a26e988c70bf4451d19423c9b9132be2522a69b91334c5e869a7639c4d90b0cb2265689ca46216ab854865a72498479290ae7d86584797a8388890214f41ca88ad2ae4049896b21650c429112ec32c408af13d2ec8090b26213932d3758444423ccb20e64829cd32022ec2da4749c9312669e8d32c6a18d29ee0c6899371232a432d4b13349c34cfb11142c2a4698a5b1e4cc989a524e4b4b190b45cc7143274a5)
(br 82
(br 194
(k 8 24 0x4853b03dcef0b1a427d98e24689907123544a98b114352c4e5331394dd5d2e24ac1f6ae9532a244c45c812d659cbe8b72962c42a85d4a480890911065ae253c479992a641cb68ad1390698b288aba63845cc75f4485571172e24453709c98e57c4ed89332286be8491ce2dc838c4aa62c4809512ae22ada6249098b3826a4cc9332a24dc4495738a23cbe969196284810888b7b2aae95104a284be937352664b89072d276854cb722e645294f44f434c9d8792429b9672464a4704b113755c9984795f13620c5998b2e22eccc9392ce54c498e7246a1858ad619642cf712341c18b574d0a220b2af8f711241c509332525acb89012d263a5a0594e432c96811042034a10594444284b5692b4242b68921624b4ed2ae242838889028e8838c918e55c9d)
(k 9 32 0x9080f5216f4479131f65b420e9098e226b8847b1a54c2dc470ed5f409e88ed3ac2544c8a5218e8088ba620fb4f49185ba024c4ab8b11924e84a52f3dcc0894ad22be274b699d2d64fc9d93318e1292dd5704bc4731c41889a46988bd91e1167b87b9323ec16e948bd1768382dc478bd1929e91f17627a6390b08141c988b12663ed1157424c50c32288931574c70c92222c45d90756c405530b15a45b85da521f6ab894aa20312649d4b431cb7296654538658c745c339432669e957050a52c682a8671244a4b1122684c089ea2220e50c4f51166422c22d29242116c08ca27a40890845afa4284a47d9331162153d286624c097d0aab1897831d393b4f709ea6e4cc2ec8154445c91863b0e3ed01063afa4bca89172229888b82a89e95e7d8832661daa88f7216478b092926650cbe825342544589312744457109c91326628642d1119c9881ec6729c5d8fb29626210e9d9430f62528f88932242c7391614b22d17151262588b089d8ef15226c5b90b22c91a4212931c418639264848f91313148c42c810ad2f4588c908b41cf70b120e4eaba13932c32d4b26e54c598ed1694cc4ec579532ec26440aa22fa5c5234742b4286b891131c5c55315d4e441854a522c44c4b70a92bc21665aa227293885a56216484588b715e32ca88832629186399215d31c569112a25d89d4b5a5))
(k 8 24 0x24d210be8ca96e1548b8ad2141572dda94dcc089c85b9074844e4910b72049ba9a11e274ed6144f52f07d8aa29a97873a0e1749c9714b423ca791714e184508912924dc4bcad272b68908a147450d1d4dccb87b126574699513122c45f490a9a1629696d2be42c9199629a1232147688d2fa49c999bd15a41cb6b0a5249eac21811226491d1712f4c704789d1662b450855102ca8c726e60458891196524ae91d1d40d29693211e3ec17a439211921942481556d1672442b48f091324534b1059a6e20899b2a4a8a6ac231c4f55d05520410290b021a68eb0a2651107d8bb13a478d324698929)))))
(br 131
(br 123
(k 9 30 0x9c8478652f4244c9142254428589292949184ccc910a244a289b1cc1955d09334c4cccb1331412bcc714d2042bc9d05292924647caf94f10a534c713e21c34c479292f4968af16233c4a95217a5f8ad23a584a50be1c4428a90bf25c2c86b25e4cc23d130d31dc9d8a088f3cc3989d1020b13cc4791310a678a115e17e34c830bf1e6518528af0ca244518972c26589495a0612f42988327644c6585e9a6638799470962bc4b89d0e628c9f49417a3287310231c5485e89308f12e858f313a1e44194a2844f8204bf2ba4cc549461451945299618e2c4ad0cb2bc2525f92b292474b08f329a34c588b299633c408ea08313e7985e94534c578949460c66582e98e0ea34c568a115e09b5144e9620912fc579463cd230b104a8e85e8f3122504658ad1062844e94a14a40a4a11309b42cc719625c4386b2a233c5089d2142bc5f8731024a93222618e14c54a16242798930be4ac2f49f23e28c2162e93b0ad24c4a97e284578638e617e678418971a652c2b8cf32c28424c651e633c2f48f0e632d450ad1524e8679024589691d2524bcaa9452162c44289514a2844384a4ad11d2c4cb0a32a44a48593e2a66485492b2a62c25f84d2665448e92711e51458a72252494cf14124a14b266694b791312e1a4aba16b08cf2a64f4949392f4ed)
(br 153
(br 82
(k 8 27 0x9293d24645c34cbb27619cb28ad2824e46485195e1f65e8915045d9231ce3ec7989114624c4f897272324578ad17a888b10859a6102908c954c12f28c8122247c6513917a23d450b71461e4a99752aa2bc648bd4042f6408499a665828c8f4b412f26cbb27e2c49c8aa95e4b44c89097a2b42c48f4a4264484b10972bc9d14b04f48c48c5707e090902549a61322588ba7e17cbf84995e3eca791f0a31962844793b22e52c9f31c204478af122484588c928a2ed51)
(k 9 29 0x42cc71752bc698bb1292dc548b116f3023985313a214898cb0cf1365184e9a624a93a4213a5f428440ac2b484ea8229aa885da921f64946998e24a224654a11842244e8854042151709d2aa4952d1613b432a428b1444214545534e4162928ad2424b49393915519e2dca117a9489286117631c588bd11a9e8aa181494ae87115224a5892d1122341688f1024f44e8ca13a2c46984e9922a45d8909025946589925425c638bb17a11ea193f09358c4f9230733cc5784787927e15c4c89317a2f663aa62169d863a2610a9383a99618e69854c7317a5b85e8a90a931c5d4ad1940f24ca520c711e428ed2ba1763a89922e4acb291f24a2a43291109091e4a82bc8f1a6899296042148105b90a1144f8651521d434cc719e1521c4952746902a89d09d1d44a88d3cc4c90b0ed33c33c4e8e645c4f8930471f6638146bd98e2148591712a2c45e8f32a291863a2606b31c5485f28e2541f8f334c658494c71522c46797613a5442a47698e328938c91262646389f10a34ca894112a1645d902488859392f650c9e91311e584a095113a4941cc9c89292d23ca892b0a94a42463b8f325218c9b0792f4b713f27a5447390b12a48ca593913f24ca79061e64f85e8ce1292dc5089d12a2c44895113e9389492e1a680852c899291024949194f12f27ca91421e4c703989b2c4a591312666cb985b1f62845e99e1262c611e94a5e1423c8950d32c44953f067b4296896a022469e9512ed45))
(br 147
(k 9 26 0x2f434ca50d331c5782a45e8b70a52bc164452c62b4f316116e4e85286507b2743a84196226c8e89134c14c5497e09b42cc70bd4ec2bccf0c70d318e8588f19e5d89f4943244e8f30b734c4f94618e2bd2305149b1452ec3485892e17e4889f0bb29414c489462266384d85910a1e44b83a97e176528c71922ba518c2929231a6474a890209b295290a517a4a84883da263ccb58408961365e831c27cbf26c5888f2a233c8988313a2dd0b0bf4ec3cca292e1469584785b9064bc338890ea25442891029a164b8af0bd2223d8a124628c2948e8851221ec259021029584093a2b642c5098e11e42c518ae0a531c4781929a4d9a64c848c7b1452fca0a46494a793b29a60ca49511628595315e18e294a314225442cc910b23c678b714544c2ec54c9b5bc28aa0a52102958418a313e4e9da0bd57c9188f1462a4b7890a160f26486715f4fca88258c927448c5195e2465152f0bd04d9924792d2720fe5795111a2644f9293cc28c81051ade5884949d15c12a8585289b3cca889d14228c589a60a542c2f83f98e5349f8af12a23c4a49f8af11e768bd2ecfb)
(br 144
(br 142
(k 6 17 0x16e32c89a7a2ea698cb06531e6755b2ce5cc968a28229522c4578bb2e6a6830ada8b8af8852ceca8898ea19d34d550a65e495923)
(br 125
(k 8 28 0x2f56310625c548a112a28c0fe349922bc738871a613a588570ca32c5d88899e13a4985e8cf1924781a4af8cf31ac090b05a624d09bd2f248c3a95d25a4f54f0bb1924082223198e18e554bd0c719257885a4a2166588116213f31c34d772ec31c91a5a1624e94a15e2162eead92325a53c34d3d31c410c6939554ae92f0ea14aa08e71615cc6146533a2aa9694d34a4fcc0a522aaa882a8678cb1922ec951552a43c8588a5034154810a5274298204711d423c5e8cf17631c5485d0a431d790ad17a2ed5d06394a3285e92f2aa62434d1713a9682c8814a4324518a919e544be98513f4a44e8af0aa0a43894d5856d08597a3cc0f25e9260c72f49f057c478ca5290e09b2f4950529362b82ca521cc48cb99632a634c9796f27a55c7b0bd246294e70cb0bb2a4810c71fc57c23cbb61410a5d94205dafa4587b13e32ccf2a227545)
(br 139
(k 8 30 0x5849c93f152534348551261fc738712961ce508b092a1cc2dcb119214a5e87517e2b42ec8508514a63896b4a14a5785d847cbb0fe34c5789d2945f9530813cc39a4a15e2ec4d0a90d32dc4188517a1c43a8a10e64a44789517e2ea58814a5d8f267cba9870cb4fc7389f97a52c2a8f351496832cc72bc39c528f315e268c2216614269232261fc2945b95e0418a1514b713a4fc274bf19617e4a84a97a1d4638af10b5d42fd2534c3714333c2749487315223c409530e229654c8595b34a1a64a4bb23e23c42c852e65bc4996e17a6384d1423564f86395a39c2dcaf96f2e621cbb96331617c8f89f2da254508ad3cc2a4af11317647cad89515a31ccb15333c8b)
(k 9 26 0x174272aa8cf31a4f4890c923c4f59530a6743a857c3a83d1e633c495e4254352220aa428528b257423d2d1394a407923cf3071514498a313e584948a113a2055328652cb192b2de4fc5188723e27c5788515a09e112a09e626c6596e2263cc699610e2174d496d10a514ca8ad1421d57914117a6782f4d313a4446787b2565543a89715e27c518ad2fc6382dc44c5f90e5e49694d19ea3894a562ba409611ce31cbb06391350c2b54b2a25344a8d32f22fc6785296e2aaa38852c25dc63c5054751495a1621626cab8cf05ba7a54d432962bc638cb53c8b0b12c62c65d8bd0bb4fc2185117e08614a329524b41ccaf18534c0ca104a9013c652dca50a51e4a68750f61a6438cf0f31364085048132c194730bb25c4f8a30bd2fc2a4af14214a5691610e2fc568a112e55c6993a07342c8992d27a4e48f93f29e5344f98e1e60f332c8114526c1622943ca8a41838a5a1e64e84e88110c2a44e88b1a41c46305b93a1c43a8a134c1a4af09b1965181ec8b1364446487510a2b4518e615a1532944b8bf17a285451042942265b93a13a5f90b27253c2fd4519634c550a50712f4c71142a44e8650f323c9789b14625c154d308f10226ca10a354c7381697e33c5144b8a12ec6382fc69324142bd8ea1764283297a0c72a44114d25))))
(br 64
(k 0 0 0x0)
(br 150
(k 9 30 0x16b0950698ba17e928cf13e2ea458996845ea8a124aa87514a2c65d98912a58cb68ad145675a134a614b284aace28aba8891163285895e23a22c5792354424d9109da8247ca19491429f95d2724442ec4d8889a62dc45d0b2a227ea18a1ace2865f93b23c13f4442954334a1a6438c923cb192b1412745095123e48c9d8cb4f45147994355c23c7d9460ea5742f4fb1da1425291704f90e4f44e92f2ae2a4a48bf50450458a8a31e45c4f9571462f445b422ca2c53f4a42162fc514d32865b45ea821a6488cb19228a588ad312196a488b9a12bc45d391634fc34ca323e5448ea96132296a290b23e8085f8858b49a6488830919229e89d14b12620c4d8d61e4294a109927c2645296f29a154b692923a47ca313d2ec1643489d1a61e4451162169d847c6993b29e4759111f5045da8627634c9190b0f27d84585792612c664a0a461e45d8a215e1762bc910912a44e8791322fced0c896f1262ec7d955244228652da4e4258ed252514710ed10b244c908ba462868588b23a55ca694f19622e9293f1f64ec64a2213642c42cbd1525145d91f404c7)
(k 8 28 0x215550ca5749e9251622444a89b34c3cc93494b134ca193b1f62ec495670b15f424c952ca55c9e83f8399a624a5da262a6508a395b2264f52329a2460e6504d34bc28634cb147444d015144755105528c17e4a91d2bc8f822c9b1060830f4ae85915a194ab9430aaa087697e2c25e8b2ada132d485291a5441547123a34a2882ca8a0e64bcab96313e30aa29811522b45794214224a295912ae1841c4a92c5290e221c358a5a2e16cb715a27c4d8b117e19c678a316f2ec9d854aae15e648ed1253eca195112a28a34d2f29a1a68891e1532522c5251921c48096129a5944946708b57ccf889a5e50ca891125647c494b0ac6191494911555b46f51d4fc48c8f93b25e22612634d2f1f652c41ac625e4d869847926518569162ca1a69297e0f61a649897a465348f88b23a2845faea1466489193e1f60c6928d31365540ce49a5e27d3f01ecd3294548ba91d24ca68710a527c2289b2bcc7)))))))
(br 133
(br 123
(br 146
(k 9 30 0x652d613a1fc1ac589020569a84c8860992147309d2b43184c9354a4b309d23c122175452624d4970b30ba4d45689f12e548408b12ac28a4bc9929e5f4d309948ca3853c993b4264205451421024e9312263b45691613e1130ca50cb1a8a26cae9492ca6542449d19511427c410ea26e504692649884e88125257c4193b2aa4c47696209d3b448956166568b089f2c62b4a195f51c2b4559310e4264b08812aa504baa6a32a908ae84ca9659ca38568f64dc5599325a9197e2560fea794a302244244558a094aa58a5a6e282938264415742ac978772862a46789f32223c79a6624e96820a52122588ad15d2525d4c492d1623885f5610e23cc39a42073214504ab0ca51c5f8a51492645048f35262424e574a513e0c44785d5841947909913e3885596216694826ced0e623c3c84d96290a8a5e97e574b08ed10e64412949052164208a288a1ac3d87f0f21223a84d099274264bd13b27c264a106125e26e4ec2f95f574c89410fe23c264810d09661ac2d89f2961e89d09b2a44892d252528b086525a1d4c88a913a4a471242154988194ab17a4bc2a45296610e3f89f28623c488909411324c4bf8b30ef25e5584c52311e1e4908811cc27c4b0bd0ce2c297aee4d90a0ee07a214ab0b312c1dc8b0e65698e1332cc484b08b1ade4ec9b9311635149694314f1664ac9493715258a5e25e25c5f1631a651c9b9131225149986725a50c21d8532e638604988c253caa94118f4dcb097b0a512c184c723c0eea78fe0ee2c4ad0599322142aca1058a8a4d83091e1564b92d33ccb)
(k 8 21 0x2644bc91a6e25e4b52b1291ec1dea5891a5aa194524221450c8f0c92b54917e1c49496115657ca68572ea33d31053252594a293525a4c44bcc71433244ac932462624dcab0c2998598ed44c4184a4992626989b82653533caa8c713723c11e998c72de4d4a2a4217c51490abe1323f84c9374bc4ad2d1330be50c5694d19e4b49a87f25e9889081fd1357c4852f11e242969da6589594d1de44c558bd2964dcb58992924b4286a5a52458a18c70cb0cb57ca5a264ac29e949332ca44ca998528648ca28854dc4dc959234b441aae12e26a20c9926229448433d2b22c4388989923c33cb112b4cc4cc9308126c14a9b93127c26a33d2b53c0c222cc925644ca689913e5580c29a966204c494d15a594998a94a426e67895a5e266988978be2423f88f2be1572651332c4d49495f0ab4c42f89f34cf3))
(br 147
(k 9 27 0x2025d94122e14d2ec9493724647cad22614a44c4a9661662dc899320fe7d858936324638d30a696620ca7949226404969171f634d4b17e3222aca28a5102166a583391e2145d854cbb2dca08af89931c1e45b93711e2ac2646b14113c5e8bb34c4c95f2764d42a949282244b313e25c504ad0b331ccb83286392e54c25c6326e1323c86729257c5e87b0726993104c8a92be698299064785b89b58c23cab0cf2ecbf1611520f2cc85e8b71365886717658c67a660fe3ec26cc70a52ec1ecb30fb55c45cb70b72ac2842dc9d14a1ecb18b134d2105d91e27423c5e9a60f65f8328bf18c2cc5d90216e2ed530bb58c23cb189d15a2ecc70c747c67847cc71a623cab08316557cae8a0aae56cb793326a33a269285053125257ca789b2a2484769891352b4514699353ec44c952b63164cd4d15b0a912e2748b8850f2b098d32226ca694f26426a98a920c21565044d93245c7d9314041323ed352925446988f1454a4a784ca024856d0a4a029684d8b32c62dc2ccbf1631565d82fd6318c26433a5a13a478999f613211e328911560a64f85588265c0f22dc5317657cbf34d254bc18414aa09472a656c8faba53c588bf244b18ad16e26ca38850fe54c2e93709b31c6988f13e92892a42125574295212d227c79034cab2c54d0611624dcb39234b41756d030a262444daca254a88978194d32fcb18790bf54411e1e4914b42fc9b0698c72fc55aca5344a87f0412c4991531534dc18d2513e58c99892a422dc6385fa5e47c0ae5da2617e6985590676a2225e3245688f1521124e9510a789d494c89790ea444a49512c41556d0bd25419c649512942625eaca19e25c7da9a0c926d630814a42cc9493e2a209d494c906744c4092929a5584e8899562653515113319c478ab14b4944d96e2422c44b89b94f13e478ab112404a492b26a698888b72624dc6494b4b4f3)
(br 153
(br 105
(k 7 25 0x24265a9e19ca48992965ac4a52f10a12f2f40a65e89a9562ed4f13a1061dcb309f31d2514f25e2cc5888d0a620c358810ee5b892a462e8810a219c1f89d1962845d8929562c45b97b16620cb2a264b42ec27413cb710a5bc498970cea7831d2532c969232aa1ac4a91361444c890f3196808798bd16e2ad2b1312568b84f8ab1262eca588f12f2dc4889d18e2c43ec8930a4ac4a8979e62f84952f4442224948f13e25537)
(br 99
(k 7 16 0x5dd2f2024dc9884d88925a9081e53127c498ef1370d63ec4485d95a45c9d89323c4bc598ba156504aa8912863384bc59d6132e9293730a2248ba8a1434bc1e545302234bf8fb0ce4dc9899615f4bc484ef29248c8089322e2864c8fb58c4949793b125604489012624dd11050499252978559574945851122e32c2f88f1f64dd13)
(br 93
(k 7 15 0x5292f54555544a692b5148083ca221845456512f494575211451422b4a98a9156428584ed162514544a29133eca992125460454d510b74d492ace2428b83bcb096e22e5685692e28a4284052f2aca98569532544c4c088548453c2ad2f4456304f0ab4bc4c54713145c9d8ef14a12f495450b74a52d)
(k 9 26 0x16212516244c52d2f264b70ea162468890852842cc598a62c23b88906526c8b8929450b21c8932824ac4dd012dc33c9b889256898a1274222599211f63cc498891622082e8850532747d87511a48c499c535e5048b9132564453101996e5584488f2444bc7992a24616232852c8f494af85ba6e2c6a08a59260b6958598cf44c7d8679560ee23c8b8851361e49105d254ad0790b110a3b47988125a45c4f84d0b64c42a8ab079234448429425b8951222787987984993152c209231561568996e26c274b306513c33c53c50a5e224498ad0ba1ac4d8ce2444a9520b72144985b95615612a4bc9287922e4e937262568558b14ac2349289e10a888389220b70f24289523c3bc5b892a9e4444b53712a45c559e66484948ba964ac468799622249083caea20c7d89314b14b2b4588950aa5bc21493202a789b0b719c2629695255c4a56304da4a4a4ef042966898ca92d0aa44d2f09f1454bcab07513e48c498b310a32e5596315754c4b53711154489888a564897a19e544499132424bc514790aa1665083b95a28a968978834a40ce5596e25249489a6e19e26450898a5a1e4498b723c4bc33d4f2526bcaf8b38be1e44d8932f6b199625616224aa2aea126898810792266786799609553cab11114328a534a7aea5c449a5e24a5f5490cb4a44bd4107792f2f43895709e25452885125194a989b11e33c94a9619e32ca091325e5483c94d4044ec659134d42b4408854840d244c4f95626aa2834a52162418978be28a778558679e6a9ac619e2c42b4bd14f4442452f06599e9a8299924043ed2154410a1e44c4ad20225447992264528b327497))))
(br 144
(br 105
(k 7 25 0x4bd4f30e204a889883ba8a2754731628ea992908b2969d8a59471ec918a2a824b43b49304119619452d2f1028b9550a5a9e7d85e91224a8988ba021da11692a5632e11ea392f256224809e607751c9798e12522e5b97e1f62c511)
(br 99
(k 8 23 0x65156104b187b28627c0feaf93612c5fa4a54c23d1725d251ec4395526a2962244b94a614a684293e62c55ca997626c5bc5f9131de45cab0bd14a259230630a655c3992317f0d52f08b2825b48994d1dcad052a4a26c399230e22f4548c22ea4984783d82b11e6a4b09162c64d97517e0e6558a1aa6116294b31262ea8982085690a299230a518448c8144417652c2989f2b4a68710e662c408a904591e5e9230ef2ac18c27c730ca14cc592312e274408ab0ee3d89b3ec444a192322e2244952f17e2cc548ae24a2cc979230fe1cc4789320244c2951f0a62ac4485586145c1569294225a548295573eccb)
(k 9 33 0x55826c2485d2944286952c8b2aa1cc4488325a2094d2ea4bc8888f10215cdb98b2be254224a789313e26c3b49292e1e426d6325614c979430ba1fc24a44450c39a964598b2b44c4b71026484f8494ab29ea59012865544d8cf05b9411f65354b2a24b444a8a24c1947f14b51c25c9d92b24a1168f9e644455d2f05594b55ca392d14b3ec978f30fe26c4991e15a19e92a2e12e9497a0c92ac5b8ad2842aca89960a595a4594f13633c3f8792521c44792f14a534438b72742f4042a824b4b726a14d614515614944b89b19ea58a795f4c44e826a4196e2142f89324a5985eaea4584a54b0d25689502b89716e0ee2e9b73421fc2549d282a584295a6484ea5e1f66595214511e929112a224c444ed2c40bd2dc5684112a4592f24615cbf15312f51454d252fa5844092905f8ab2be252515434b450d8b11215a23c659f61f6a785b52d262cc8498bd2156f1252224182ad6f0ab57c3f92910219e4789314f2fc2149714554453c888ae20c8b1132a651491823d514bc2b54112d45c54c8b0a512d5152505122e1d42e8531261c4448851252845488b2057b06923e584928830f2554a18cb12f5143126584ba4a47cb08ca2de5f85faa61fc2264595511248c978cb36e62c3f81f2144442acad19619ea287f1cc22d2958c49454ca191f26228e2faabac653caa89b1575448314124a50caaade3262a4571432a6969232dcbb)))
(k 8 30 0x97828a2fcab93b5045bd3122c52c7914262c295671912c423d2f0f317655a4a4dc4dd2901dd6329ab792926e67cc59772da55c4a92f1962c51f11f1764487da465d5312763bcb88a12a22c4c896725e1768b81a8b667c7d85d88262c5bc5d8c926a3986706555c4c5372461169484ea921224c832d175b4ad22219225e1224384bc991cc98aba23c3bc9316717e768dd9362a64bc5bd43246222c389e0bf4bc568ed1422249888f2a42b432d7f3ec4bd171161322243c86b2622f48f8ed19223c4f8514992524d852956177644b69712c645d2f20228e7d89352c28414cad17e2ac459766387791f16e524afa5612228e479110e62ec558a114a17e32688ace17c2f42c4bf16e67c9493714a4f88ba9a1629583b9962242fd910bd16e7986592a13b494a28b126a2844a8a513a24c558731763eca49294bcd3)))))
(br 128
(br 139
(k 9 30 0x27a22632cb74842dcb32c24ec4fcf312227e97a8a28a3025142890aba89cb4a176ca8a2b0a25e5f84c5392f42229f92f254156798cb3244f4a29430f63ec9d88f19647c979a52ea4c82293a0bb152a2ada13d4fc4f94f2da4c4a68731a6614978a12761551d1390ab2642fd4519e32c64a960cb4fc458f33425f45e8918cb4e4a09652963245989fa6e2ea8e89d2940d34dca096e48c88879a3e5b4b28bf13952c9789d58c35257c34c9f8a14c457ca18fb4dd6508717e08b195210f24fd450854446489d14552d5d06b09e8b29965353923a654a28bb4fc188bf1214bc3d891ac61764589ea221e42647f07f27e2fc8891d34c2a89d31c4e44fc4f54f28e52ca094a126a696318e2746995e1a63a8598ab1761e62ec57c558be47c4f85524211f1cc90b0a5b8ba84c8935145591f11a27ccb0ea29411ea28cb4fc0834f4a90f227a468710e66f44e85d8aa2ea8e95e0a532c3a8bb0aa654c291131c27c21489a7e25450d9509f444474af34d3305b95623c2dc9fa2627ca992112a0af4f4bd2b650c9d8fb2961fc2acc90ab33c2acbf0fb14515e55a5e1562ca479761692ac90a3a2862ac5298e44527)
(br 137
(k 9 36 0xab0b596e24ca591d2a49b9512aa51c4287509316e1526587b0529761ec518971222cc638f719634c4185291a1c43a91d2ac2ac7307514a5085053931251caf9751661d55d12f28a32c87184176528c70e657450aae099a72559ce33c0c614a5584296e998f7242648488b71332a44ccbb2761ed4308d3cc33c4ccbb10a4a85548e8490e65743a85d184388950f623c34c7990a5946397a26a0ba4e4418cb1392f4918730ea5b42155d2a614a9396512a309554442dc9d12f16e1d43d893192444bf0b596613ca991110e3cc4787f23e1ec9f94b12e2fc6384498e4e41d4af12a9793730a23c6784e4a0a5eb397134625e5b44889754425e9c96615b49cbf1394fc66c9eaca14149d8f1332722bce723e12f49d5f13552c4e4a09452961cc999372beae81faa628a7995615e5e82dd6b34c194294ab1a623c2ac7510a1e4cb09d0b332d3b07514a194ae84310a2a23389ca7e1e44195510e1fc3987b2a64dc4e93b3029186589188fa6a23e5f9272be559572862f423cf305d33cf707b9564f4c296d0f64eca39650c752c799432ae5544cc5ba8a33c5e9372a62fd1d2642f4b587b9e64dc3d93b0ba3244e54112124c3cd4b11123e9f847c771392fcb293d21c31ccb13516e6549d87517a254a98a512e32ca589d2aa4c85f9395143dd1d0cb242af89b849a42739161522ac4589a88d2869f92312e1569c86528e4dca987f0ab2ec2acc70aa94a50d110555443cc9d06394a4c84fcbb0ab2bccf1a612f4f4bd04d49d2bc4c89e92e31c5d8d349cfb)
(k 9 35 0xa5a3a2968f9472c26585493d2ba26c5794d12213cab29255c9893928218e51441a5a15690855ac24eca39962ec938bd4cc4cc8fa8611d4cd530ab10a5143296e2743dc5391e16e9b839a220648c25c4a894311a27c298874bc9c89b0a739c9f95f2964ec5f8bd0e726a18e9c94316e4ecb09320fe5d87393b50449d1129e32d2316b34c3dc5182668e88d0e25e9652964d4438a312214a2dc4387547c4f495142264be89f0af27e52c97a425589796623e2942ad2130252c2a9310ab5f4c927610a2f69994113252c9f899a42918559332422549d9a61926787b85ba662d6538cf25e16e8f8679665346494f28227a88a6e27e27ca994b2aa4bcbb93b1414dcb696529a5acae89929eb08398a512a3254505599223e9993f13e294a083596e4e8578a2a66534c593d31e1744f8a110e50c8f96f28e48c29d210c623e5b8b3276504b091132c0a94845e8950c9294538cb4cc4892f15525a524ba96529abc96d12149ca2890b0e27ab594f2822648f3cc0469562dc909551967987319e4c4a38e70b7274ad93b47c4789b2c25149e84d5372ea4f42e94714656c648e728a2dca1a3a52c888c712134c5f8bb22c08b2de9692a32c9b88526a1564b43d9570e227c9a96731c4b53b0bb2344d4d31920af10a25cc095d2f4a18a697632c2ad351a631d330c91462bc3f85597634c1c4bd2ae50c4bc578ab2765142a87124e1fc24cbb1a64787989f92f26a99aa619628d2305d1612f442a6e0a32ad390691232942a96d32a5143a8c917a5dc4795329a63a420bb4843253b1372bca399e1e62bc9693508e1541a857a9a50c388d3274fb)))
(br 137
(br 123
(br 121
(k 7 21 0x1372be52ca2b022444e8ab2c2594af9450c92569aa820bd22d5d12b33c1965053526457c9fa4619e1943a9852ae13252854aca274a29954a41922bc598cf5053109917a26a57a3a2a21472bd4111e1fcb285eaba2ba569231414ac504cf1414a48eb0e25258827e55a3a51490864a6224267923162bc89a8679324849884ca525e458a4e2be2c267867a8a23c23cbd0a915e55865a3e28a5052708127525)
(k 9 32 0xad1665146991d13928a49caf8d323e474a085791d2956b0aa1d456c2b5431623246397f32a51c9d8a28b1a82164408a13124f4ce98e33c4485b13a2046497f17e5ecb19372deb087112e0fe939992a2b595f4d4aa88e94514a654b28c912e55498921214294c72648f8a110e5ec9d8812a249c4295f28e33c5883b17a34ca585b07f10a1e44b89d1ec1ed21262ae8778599da514d199510a1844189caba51ca08c92be21d570ab19e4797905b0ed1ec56839aa24dc9485316231c9c86b15619e958575392aa4ec4998b15e2c4569512beb589caae47427227a5f87523a2944e4d3276b58853466544e8ed2f257435877aae4c94616609926e5145985510a1c4a88bd15e5587f1de50c15cc793f34661ca092618e4382f49351c4eca39a69c9790b33b4356519432625e4a59451da4fcc90c923c21d5f22c27a1569a91d33c8f95709960ccd93b09331c1329c97a34cafa6617a48c6785f8515292b660c9395f33c5151d03d99e4849c8972aa5853515f2944383292b1225e8918c6598154a31322a4264bf20417a2d98e0b34a4a28a513a31c6b0a322c2f45891e2b616b3bd4b0a355cb793f14b33cb29832be27e1225042a9314d4399212ae0e4269890ea514318ad2fc31d7d0bf1425789a8bf1ec4784c89a97e2b4b10679665bca2a4e14a23c9193b15a4745f97a16621c48cc727619c588a311e699569282c49491e24aa38ad05f57c2aca913d13c3d8b304d499262484a89411da5584ba4a554a395e0531329e86114613caa89991a544a197b12521c9fa3e07695a28c8715218c478af08f1ec8b0991623f8948299564f43488f12228ea296d11a5444e5730a950450d3718128a244929290a92042c47f1355b49915f28a8e80fe56a6e2642a8810a332423a389560fe5788f129234ed33ccb))
(br 147
(k 9 29 0x3cc2c250469085244a88fb37ac28348ea242b692f0ab4c42dc558999170ba4bc2ad391845053713a22eb68af9f613930a9e96d1062c45e8a318e478114fb26e5682ad391422044e99528231c6993226222e9093915679840aa25285d8a6131266888fb3125842ac8b87f2a63ec1c48b91e2bc99a722664a8a98ea5a4cc8aea6e2625a4a89395046658d1021e64eaca2625b42dcae8184992829c8fb1e65282ed3908e978c78a62fc3a89ca66948a084794111717a798c70a63ec4fcab1a64cd313120d32a4528b312a2f45089118e3ec3ed2f4e41e4678bd18e2c2284488b734c9f93216e2629793a14a4c4b114125ea88a188b9e63ed210f355d4512b18e2224e4ab30a2fc738cf122325410e2694a394b18426628e518c22fc812de0c2a282eaa62822acd28472462243894557c295370c93cc2acad2521564e8a8820ca509134c588ad12e222679562ba4097b1514dc1ac5f87b1624e8294b73cc2fc4ea561660ce5b8bf0fea283188327e2bcc70cf52c990c912f2ac9c8c73ed3504cc19c41a8255a22282a18a09022a62ad2112b2742acd30ae9569b93d25213a4f494a5e13a9a8ab92f252a285589797a7d9da1320fe4ac2d8c90d22c48117e2f42049727e12b284bb0bf244294a31472820f2b08b4a8a2c29faa61791ce52aca176324fb02ea2e698a0a722b44c45485d94216e568e71652f4648bf14a264b594b0553ec61c5d94616e2a4529a6478988ad14a2f4af1310d3594594a513156c0ca6788e142bd8ed0a616e5684199216e5f8bd8b75147d93a0ce2bc1645046727e54c63561594665ab04a2c4ae8a09612ae54c4e94b04733c5893325e2cc5fb220362444c8b12ae4ccaea2213f5953113f1322445988f34c3b5a509d1469085a5911a62a8b495711e264338d327a5053912f282a295614645c4c8bd1a622ea0855a5e5ec2e851a6a22e5d8318bd2f68885595a51c7d88f31d25)
(br 144
(br 146
(k 9 25 0x428af8a90aa51c9c9552820731a43c92b2ae59d532dc104af12b2842dc99939332554c596f39c6581889d15e6784e84596e0b322c9f90a1042e8cb272648678c925c1044eb7a0851a4bd05531c4f4b111717e34c18f57d172dc34c32d3f17e22d4718e19e4b8ab9ce07354c6595619250c69a7614727447b420ef5e469a8207923cbd5142a6508752de2cca393b0ba16e5893911e0aa6583997e2ec0c8d318e3245494605db52274684cf0ba34841156504285391961566382ab7a568d08b0a8e45c39879a8a2a454cabb2a0e69a8e70cf4ec6384d4cf1332b4ab0151da3244d4c40d49c9911f632c0b222d1718e4e49a8bc8c70ec77077272b0822cb327e644af8fb0fea185582220c184a11352862beb78cb1040e9531e62fa8b93f2ea1743195722c519332de2744b8fb19f2f463822cb732c6506913a23c0e83f8ef27e23ccf8ca698b08a10ef5bd2b03090e32c116c89563cca38c88ef10e55c4289d272ae9551915045eca0a2e54855c3b96e32c9992b0be25c588c917a102a99990a596e214a18a94fc1dc7f0bb2842acd30a38ee6382a95e16e4e88a0d218e2ac188b2284588790451fcad065a8a214548a107f2045185b93a196478ad3b4a5)
(br 118
(k 8 24 0x27eab8cf2662ec2686588a2044e9510ca1961fc9f95a2669a8c29461564b8af1621521fc9f8af2a25b47799b0b72ec4b96f12652845d5f254514bd0a92fc6341e95d11e1fc2e85526a6987508b12a27e0e6209761943a8479372b44e89f8569765144e94a196ba8528529962043a89527616c7d91219e2048e93728a32c5893f32427e4997a16e252518ad2a619e4e9370bb4ccb31171962c4d313f1751023d8b11a62ecbf50c2cc34c479562c2348b70e21e42dc850b754c398a99620bb2954117530abe89ea3a11d614ad16f4dd11)
(k 9 24 0x4449c87307355431d430c734c9b8aa90a4fc56d4517967434d5d25216d5749a93928a2fcce8b252d852da4ac9d8a29e613a5553506a54c39d731632ea9e82153d28c51412b3a2861545b9812b450d1118110a52c9c8bb0b72b4514cb0a22c8ab93926e31cc689d0d22225b89ca8a5f83aa5210a5442155527e634bab2215316150cb728e4a44dd3511f5b49889303f96e1c4508851562fcaa96d1de47d3915f2de146b994b26e9d85493939c55c2dd7b15747c5093b28e5bc479e617634d4505b91e4d42dd1f12665aba4591d094a6a5d4529111351de6393716126e55c9c956222af8889ce1964a873aaa34c4e84d54717a04a5288506166c584cd9412f64dc568e729656d4313a5ba662c24f49c97526e1454fca5867a862accb14558c5d5330a5b3e0cc678bf266d285d8d310a2ac678bf2de57cb08c96142ac4798e16e57834c3f86597631ca51392bc5f871162888578d31964f4afa3a1a64e82dc5d94a1422291d2ea2bc5493f13a5681fc2b4ef26e5145585597628a5487b1a69e92a15e2a42bcbd065939294514a91922c4ae85795a2745089323e1ccad8ab2dc22c3f92326e47cad89d2ccf30615431e65d55d07211c2a8ae8c61c4ca85dac20a4228444a557c698951d5171752aa2aa228989a908b5543f9511421e4851430b46156d1312a64a4408c71622e84084798e2ac5e8cb0cb08b23c57952274a509517633c5e8a9654554174a517a324238ea196214528c917a544318ab08f31c550cb15d2c48b93b1ce2ac678e20c615e638931921ec738f328c31c444af1de57450ca9a962769984b96227e5d8798cb2862a55f1854e4518e70f69a8498c90cb2ac4fcbd5144ec9f91134cfb)))
(br 156
(br 125
(k 7 19 0x54c33c4a9353bc9a9330772c4ad0ab4bcbb0730d24c8a508d0af1ccc912528651c9a898a2e4582eccf1fc324738ab28c33c5285da6a94827e5291e4a5550c92aa9b85292f2665d4294af15554439816c9b9514f43292a176428a895d2ac624a1a4a27e9a99611619c39d335142bcd311750caa9352c6214548cb2b422cef246156418559461561f84695e4cc2ac8b8ae2763bcd31232ecc7)
(br 139
(k 8 26 0x9f8c70ab13f5bcbe8b1aa62ec5bd851654dc5056d16d26e4ecbeb4aae89f92a18b294b29372a6322e899f34a6a54b0654a42eaa584534a2ec889311545d4d29532c62ec694bab1e674779852864ecc0871282b082dc69aba3bc5d92926e58d331750d3122529bd30a144588a5b224449893f1de57831d5d1a64fc7988f0a92bc694552a61a69484453725434c7b08b4ed470ce9a154c5c58528e162c89290856044dc698ab4c51d0ab2bc2a88533e2fc9f88f19ea58d0b6669452d7b16f1c42dcef0a52c4c18a59632ce2c4d0877adea98549534746851f26214aa081ecf3196a38638d31de58c9f8cf27a2c5430698a11deb092b2ca54c2894315a07a155411692c4ae87123a94a4a07f2ec2dcbf0bb1ec42897a6e27a558978e616e77897a6632431eb199e14a2656f0bb23c16e498d32861ec50cb310a3bc99877ade33d4b08d1a621424d2f31c192779e618e4cc978d332d45)
(br 146
(k 8 19 0x18ea38ab0948fe8f8a08a12a4504bf0e223e58855941252c88a99294f4a293125610e23cd38f35ec2bca39ce0654d561043a8658c9f8af1562c63daae2d60ce738b1a8e3229f91d262176a28a3a8633c22c5593f2fc4a51f2dc574479450bd5bc4ecc716214a4fd230e62acd3302a39572a6184349352ba5542ad451475049484896215e2c45d9451524a45b8b311e2f42cb5214248ca38b72524d4588e22ea54d1d16f1a951c998a31922a4a9ac2342988c89894f4ef)
(k 9 27 0x912bcab86930226e5856d25247463822caf0fe262284b7093156638a191e1529794a094aae4dca388b0e24c8655942dea38b0aa64bc48d432da5444bd5503d67c31d7b4d40ce3285d535073254b783d58c8e852aae26e59c22aca18eaa8ab8aa1285e8c915232c294b71dec689884c53d252594228a1162529511312547784ca6aa58988328ab0e65eca8a6a4bc9b98d0ad55453022cab47c22d372c24ac9195325e23cb28cf0fe4283f8baa6211650961162a285e85b97e32cb385f11e26e5785b96628a9d8c70993bc4ec5853526e4443f9475bc28a97a466984dc9889914223cb7162116658cf17e0925e85daf6156ba82142a4a547c9796312f24c5e854a521de9898e2c21765588f2624dcb897d4fc10a468bd2fc638cf1422dc588ad2ae614be88f17a4dcaa8490624a4209322989d8599262ec979471964dc31d231e639c588cf0bb17e2c4bd0d44bc4888503d8874bc479290fe51c9b88316250cc294a222989a60c726e50c988592941eca110a5c438822cc71a45d8d330a544295111622284d5230a8a7e45aca01dda12c2224528852644184534cc387f2ce33c738ef2ae2ec98a8aae8b699d15e52c246b0ab62c2da8ad0c714ca1830b0a2ba9b8b0aca0c2958aea3e025294489452ea23d55062444264510990c715d48c9d9552863168f92b2a63069b94a1cc14a5b863932a28568a620844aa218e5749a9452a6458b095d4a425e529351292b418545164256aa9532b6734b694733a18ea292923ec089f92f15547c959296454108f92f19e5b8978b08a69a96f2aa146bd9470654a4a18c902aa5ea28579de0e6478264af2f411a224ab31c19e7792b15631cbb0b19de254558a50a395e58c56cb59ab35e5542da5e2567391f4d42e69796f5ec42855a222c62accb13d2ba2ec5591e50c23d3718425e4d4ab34d33))))
(k 9 32 0x1761662ec4087710634c518abac2af99b2dca2824cbb4d450c9591f39c318558891a61c4509911625c45995113a2c2948a288e9562749496e0c24289495a1da4781dc568a091255cab2e21742ec7510a6445e95511e5ec948a697817656a5e58c5893713a214ab8d328a324fb1290504ab4d4a288f2522cc7685b0892f65ea5e2eaa5897a86252698a1a6251c57d2b5ac47456a7616b0e621469a5e23ac89652ac28cef2dc4793f1225bc1d897077093224c89712ae4a4c70c72bc2dcb10d34ec2dcbd0ab16656835af651c4fd2b09352ca18fb2645d42bc568831665145b9471761467391f3029a8853224c4479851455949b897a5252c9d92b33c33c8f93f1025d44888926e2746396b296264478a29754bc4aa2e2ae126a89292c22beae895129554a089104bd71474d0867256614b798122e5042f96151459c8f1292ea15e5499e1512be5585855f45c2cd4312627e678478ab2541c47516b2c22c2a09295142dcafaaa98810c9f9514bc278a893f33cc296f2ca60424c2ed4551c2cd5f0ce15c5b89796f28e6985595e1568f863a764a53532c33c2a45e95f2ae1cc55c65584508b318e28e318558ee4742ad2b1351de948a292965c57c4d477957584aa8914bc2144795a2be52ca391f0674fc2ec4e95e1764796e25ebd85694518e15a47a8612e614588bd1922bc959ce1565849d833a5e6989a8515ab27655c488e72fa9791d4f5250318c291a1c476925584204d31ce0b76dc9586989e88558c5e8cf4fc32d3b28212e5985b1921a6389562fa27ab0876aca2f2388fb17b155511a9131595371512ca2a2ad89babe5bc9d9472868e80c91ccb7a5e59c2a8bb25634cb28afa7e1627393b2aca3a6a13f2ac5e96515e45c8f9372ae51c1dcd331d11)))))
(br 123
(k 0 0 0x0)
(br 139
(br 147
(k 9 26 0x2564acaf52c279e656cb704ea56339390834cc52c5997a08d2dc7789f1122144795616e9087994b48c256598a711e56d432760d6192579f60c92ac950b71663ec57932143494c70c90fe568648559e62cd1109f94f3cc409631da60ca994b252514b595b16e18ca193b18e16699a5e24650c3894b0ee2844788316254c888234af0ca58c429e61f6338a1ace2745b85b8ada7a58c5793b24a5bcb30579f63583f92a0af3cd2f1ec1062565589d29e52c4f9292cc4787b0fe678b292b24a5f89f95f142474b194d26630e4fc58a4a0fe56856a5e2545f89f92544448d2d12b1de558979434a42822853b2be2b49892d16e47823c8325e7d8528a711a2549495e5d82748508527a2f4c7112204468af063a7a2f42bd392222ac9913d1025889787e132494bf055a4a444671112ec9089085395614e4e85394a2de3d89f22250c2ac4ea62266418af17610617e46a5208350c812dc4e4951452524ac2c44a85f13a2844c8a72ac7d89f3ccd3)
(br 153
(k 9 31 0x52c52ca296e2044a98b2de4bcbf89f23e28a5849895653496997302614c595e47c1d51d0ca28a4092932c07e27d5f11e12a578a54dc20c3983b0af12d230a715623e23c5796e1562bc6725e0ecbd2760c2274a289f11e196768a70ce2d9490cb50c1523983996e58c2785b06627ca288fa8610c64a560b72bc630cb15e28a5b88f0c62962bcb09e61969088fa460e6418c925e1da4f84fa863882acb715e4aca494324c13e2bd312524bc9096315a2568e96b162294419de1212144087713259c5353d0ce1ac328cb126244548b10a29962f88e9454bc1cc950af2964eca29de0b72144a9431de4a53904f96e8887514a5983c8548af23e6148e8baa864a49f87532c9d92b1de6784bc2bd3d15f4dc9099618c50c55966638528428a512a2229fa7a196a285794d0ea2948894915f50cb116b0b15352d19925a2e2a2a5e2422be9793915a39cef2ec32c2cd3d17a2ec32caf18b3cca68578774ac4e89094d03b91a9896e24220c5894525215e4aa7227a274a5911252254638a70ea4ac33a8626227479943256444850a69962cc990cb10a50d4904f10a4e4a195d15231c8892127c112274bf88528a264798d64fc18c9f0b3444a1a6e1e67785349da7a5ccce96132a474a19634bcd3)
(br 144
(k 9 30 0xb73cca51de1fc3d95f50c9498b25a474a09772da5345ed531f60f32bc4a89d10a1565685796e6494f08e97150cc29a50f62acb9ab6458b78b72c43cc658b724cae853d6f286a296e3242bc951422b4a98458fe15e7d92f02a4cb3cca788323c2dc7b1292c42dc9d0af24c2dc9b8cb2ac9fa9647ca78a113e5bc498fb2e654cb687b0ea254578ad1622ad4b32612aba8e60b70e67985b95624cc2ac60b707123c9896313f4dc3d8b787f0ea224730b75144a8a73cc3ec930fb08b52d432f40ca548fb0aa4b4a98750f21ec419630a92f44e8b11562b43ecaf33c2a4578ef4ec0a55147983908e1543187932c5687796e07b22c730af4ecc996314e16e948bd2a62ac4e9662fc27a57a4606590a4f8750ca2fc578b324a11108b2b4a7831a7e4b4fb0aa52c5992f15e2a448c932943ec9d0539110ae51c8f8bf50c978933241c4bd0cb14a5598e13129e9f96d2466148e95d34a15b4fcc78adb560cb4fca0b06196949470f64e5450a19f6515630b1952b78c695e25e9691f052a4a48c8fa762de33ea19de27e2fa48c949962ac5794d23a574b79632824b4b72ec2dc3c96e1a4b69730f35842b89313e2045897515e5282e9521422a83b49ea96598c70a10a789e24c2a45398e27a948ab294584329022bccb05296e5e8408ee2fc20414a9c849282685451451ecce98902bca51561e43987f17e9eaea2ea5e92d13d3cc1eca11de534890cb26217a768e20b7294a68294b70afb56a189f2523bca6a8a4ec7db2a2c2494ca9752e62f45f8af1123cd2f06b2e64c49b8ab1e616e1594d0b72c4c58571062bc60cb325e4a46393a28a3ccc299d25a58ca69612a62ac4e99525e1ec7692a1620c724a4dca52cc5f8bd1e62ac398af13e2dc2a8691261c5111291d4d3)
(br 156
(br 105
(k 9 33 0x12227a0c74f4b693b342ba9964745b9564b49193b2c6534ae96713d54c475c105a1fc5d9a11de1cca130214a3bd4113d444245490c750c475830c73ec3cc6392b4c42ee9e9312825ad6109eae24b4ae9412c29b84a86390ea38988769962dcb117e27e2f45789b8e61dc5d832ca517a2dc4745789e276439560a54dc7f09527c2624444c94d4f4c70548ca2dcbf5940aa9e8f330652ce086b29e14ab0841342644a092f17e1c52916326e162949a1185162a58bd09116210e508cb106529650a147420d410439563b84fa562c616ea58c709e17c5795d2924fc6b0a487f1de2bc288bd47448a7a2c2614959474ec19531048ac64ec8e8af18e5045897e9283f94f1e629e6591d2922ec91953286296b28fb0710a11e6208cb13e2de3b94329232e989620bd26453ccb2541fc1fcb71965fc7d8d61761625ba8e17a7782a8928ca5f8b78b7a6e638509412e23cc3cd311f69785092b095ae2388ef28294831e62cc987f284188659223cc28865a924c57126e5f432d8d17d6a4285614f545)
(k 9 23 0x14e7d8d28a5a7a0c2b0a96474a088f1424c5251261de4a85b8cb5943cc649564ec296649f62fc8b2461aca525e1062e8730918b658c7d92a196228cf0aa2fc598658fb1129b8af92d4a411e1cc5e8cf17e54c64a7a5349b91a1f6234548e21962de5285d0a92f45faca23a32c54cb125e5b8589372523248e8919662dcef2bc1e65b89e953352604af0fb4ec3eccf0ca2fc2dcb32ca24aa185ba3a1de918388af0af2549686732c25a4948b2ba534b2922c282dc8f14e32c8f91d2562ccb182cd4b2f657d3724612a2dcab2ce4bc85092a5224a478b1a862c6b08bf046a529585fa7616354cc192969416d6148d11e2dcab17b4bcbb03bc598cb29e3ec55987286a5850d614f4988a122c52c798ef11e2fc870558cb52c4c9472625d45f92a0174b352c3887b22c4f8a713221c5f9311423ec7f08559c53c670cb2c458d2325ea281cc50c633ec57843a46132a295325a24a32c832c60ca262568bd17645893123296558438cb2cc2a53b12d1765f84993d4bcc7))
(k 8 22 0xf316e2c4af91d13f4c44c4cba8a16ed283ccb758c4ac4a9562c62dd6712548c1e5111234ec19e399f612a4443a9456242dc659292be24a919112ec52c52c579e62ed6d09516f52c9d8932ce4dc9494513e2ac678448a126223c3d96710624cb713d2ec16e2f4f32cc3cc872467784f4cb31c48cbf023cfb1662dc9b94b2a4504cb2c657c79854a3e18e949492223bd2f07692328e2c5250b12825b84bcb75c451d492622de4f4b284596e2fca3a2224a2825ba9622221c5f8a91f6534a598e27e4bc9d8fb1124aca494717e5d897a5228a4a8a089325e5a453d311454ac5b98b1f651c4f44f56b2629b8b78fb4445752312b2ec5152932c13c294b113e2443bcb784f2f45bd5d0b754c2de5595e296a385893a16e948a5a6e1252952f3ccd3)))))
(br 119
(k 8 27 0x1750a348c13251956294294aa98e5e44e47da8e18e9f85589190e9d8918558a34ac9514324a4acbc93f1765bcabb1615e2ac4aca312e574b197910e51c9d9e623c5dd2d17a698cf16e53c54cb317623ca1856a764ac4e58b33229e7d8958fb55c4ba5e27e34c7688b17623ca78fb192be98308f2564d4b112b1e64fc338b325e554a192347c214aa89ea5a33c5b8599462c434c528c74bc4ad3f12e4d4c1a6e27a164b6855af24d44f4a523a2725ec69a5e2c4c1869aea122614bc9551c45d51f1354fc4bc8f544b088109191d294989251614ec34d3529e2544c4a696d2864b49c95114e584a093b10a4d4408951a679892a569381254acad2ec9385d906176a18650fe2045197d0bb2c43ed3712b47c49cb09391272ac399e61e623caf056956256798832fa23cb713b2cc2ac5ba460968f69d8ab1264e4398a30a515615a51a4651c8f87131c0f62ac4596629c7d87111e2ec7992b34d21)
(br 115
(k 8 25 0x9ba66254b192f2de24c5987b1161468f8970a32ec6785d92a1dc3487b10627c488e215e7988b0ce25c428a31327d879a7e1e62cd271370b15b49e9950b21a48e9020fe03b3cc999022863a8250ce24c438af1f64b46494a1922669b9210f31542cc8506725445826d374fc495231232ed7d0b32b45bc54c5196e13f2341c49e88b0f64c53512f49c4c58316e116909761e64c833a6e0af3ec9b08b2ccab0651561769197e19211a192979213ec4d8b717e2ac8f)
(k 9 31 0x2a611f156929232da55c1c55d0754c44953714a34c1cd3912a1a6aa962256a888b08b1334dc22c5596e34c55d751261922ac8f28c08f2e656ca895528c9bb06b08c89312ea929732b62940f91f12655cb11322a68e95126a554a092b2464dc4289aa7222cb0a7e0952acaf855a7e22ca88d327650c939374b44384fd1f11f4dcbe9792624ec4b96113754c4088f17509311a5b85b94a23c3189b04292e9f823d3f5ec23d430cb4d44b458d6f34c9d81cd53156a7a669e82b434d8123a24a22cae94a29cab2aa12ea193b24651c2c29295514e2948e88b1355049696d4dc1462ba6989729422cb30e233c498950a250481125077294a18952da5544593d23d2113f29e51cd285d926262648baa565943f855a4650c2866494f25e9b89799e1235f4850ca34c2869198e2562569bb0a1852ad3509f0d32a64dcaf1161a65389b95a55cae8a992b27e18c4397617a494349952ba2484794a28c2f49f8ca136558568cb4d428c48d3d26e6389b99e9696110212f3024d82b56f13657c8f2ea2ee4bcbaaa227ab089791a26ed48a194a17a6993509f19e40869a762c62ec428971364dc4dc7316328c979561e654c679471572ac9ba620c90850bb254912ac9f88f0f22a6c08a526225ab78812c227a9b89eaca162a1a9e09e14a2f97f11e1569f94f31d330a315329eb78d998e4cc9f9252ba25c27c851922f21fca793319e3b4d29952ea2ac3283fa4a5749d96d162c08c0a6a1565d84dc5552f5b45693327e1042d13f2664082f464aaa4d49993f24a214190658c909f246638b6a5e3029f865156569951023489b8bd34c34c5b49293b50c5792d2ba1929782fac612ea78638fe2729a88116218e4bcbb09b27e53cab2940e25582a8691cc3283fb021e44288114a0e26382a97aaba427d8bf)))))))))))
(br 87
(br 137
(br 146
(br 147
(k 9 30 0xd2d49851da2c4ce8a5ab2344de97d2742e8bd15a4c48d8e3094d7898979634274a511f1a24fc9e8591654c44c48f09d584a7b0e242564b509d57c13a528249121d4b285d9222fa208d11174c412223c638bd7045126a2fc548deb32332ac961132a08284b514115539090ab2244889352625e4338bf2be654c298d272d282ccad16e2c671871a5629e5d82d48331a4c4a08c92ac7d8d2850a422745998d3cc654ab9672562ac7993f2a64d4128a92de6951b052ac26a48b9533125653914f2642d49c88bb1a47846c2c94a38c1ac718591a448835b325e4638b09992742dd591f63cc56425595ab04e9222fcd28992221c4165714256a4275952720b4208a91420bb18e2dc654ad1da324592220c4d48bf1541d5590552c45f54f0ba0b3444692c2b482224eb523aa9e9a5058ac6ac8889e60ba444be8b16f4a985ba7e27a5958d09d23e5e4b288f1f62ecea89915a635410ad0ba2ac2b4b72ca3ec58a6205d564348ab2629c898941069564b51a91569085b89fac25949893d2823b5950b70ab34c3ec2a87931c5d87b12b274478f3295911390550ef2acc90d61fc4b883176344294b71220ba23c3b0632c44c8638c92b431d211363aa1283a99e2b22b2738ab20e23c3887b0ab3cc33c9916e4e8798c91625e42c8a21f60ad61c3d2f42fa5e8cf0b21c6d289d15a344bc96a10633c51cc72fe2965e852a723cc0762a97613923c418ad2d43ccfb06b3458513d1471475f4b48d10d656d6f165444a794b07b122a08348a2272b38fb0634bcca93163418c274d120e236778e309e2b6504af8ad4c4b38fb19c18e4789920e3dc5d8d31c621c5597e1063cc5d8c745c3f)
(br 123
(k 8 25 0x750bd57c908ad15f51c0c75d4a9294245390529962c58d09b17e2a8a38a527451c9196a14726cd1051abe04ea399e0ad17b3cc48863a42548591742b44a4a0a8e474988bf13b554cc87685d38e5f4c2b4a276cb92b0a54e51b09d1471da54a660cf1643ccbd0d61128e8b112b2743882c91e3444c49b0e318e4188b84d9a2568568a527a1126791d1065496e07519e6586592220c244ad0cb1ec1cca30cb3cc5bcb38398f357caa87397e2eabea3609133c5905514a1a498a52156344598cf091282638439c60555bcad0a20ea4c8b3b4a2aa948ba9521325f8489629c83a8a395a554a08830ab2fc46cf34853548c91264aa92b0892942e94710623c5685696e17a688518ab21c48d8312957c294552426344e83096a18e48d3b1621625f8b30ab45cef)
(br 141
(k 8 23 0xc784fc3cd1f2dca914f59c2dca088f94f19e4d4a92ca32c7d854a7eaf88f8ba8cf2a4b28cb1a63ec8e96160c59c31cef34a27467aa619231c658e31e633d3b06995215267a0e0648f62525b89d10e32c719072a55715f39c02534c7195233c7991f0bd20cbe95f07b16423ce751c2444a4ef2be2cc798bc8fb23e41ccf07b19e6984c8e6654244c90253024e8274552dc47c738b32ae41c778489953244d5391a4244a08a08d25e82b4550913445e9072ec0915d5412c24843492934a4e4389a932a2ca4e9522d423c276309a628c718910ef1ecb48d11661de8f9531f62c24acab1e62827394a1663bcb4a3ac29692ac3392b2665ac4e4e71614d4a39650e741c5987399e32c7d8a396b2be6986996756c21c558cf53c3bd3f0324ef39d550ef26a584958b329e4fc5d9e62ae8fade1363bc9a94f1962766389a95628e9f89aa3e2ccbf)
(br 144
(k 8 28 0x26a2cd6f1ce4c49c95b294508a315a41c2c47393611e8b9a50e72f4548b50f31fc38854d4b1ce1c4c28ef2dc1a4398f334a1fc5a93f26ab085b87995665865844aa65f8c697615641c2ace71426782c877a8e45c5d9a60a315a6784d9412dc19e2b4753245bc8b8ef2965289c8c92ac1d456887272ab8ba97a0e25498e0252f42f44b9e60ba548aaa561312dcad0872ec55856a221a62c99538c56433cb70630b2778e722e2d47185b9a61ce7685697e1925485a94a19e3ccb30c931c9d)
(k 9 29 0x38c3bc6889d12e4ac294ad13244431cab12f2dc4d4c939c38d07097ad25d85b99618e17a739f617a2d44e8911f61ec9b09b13f3bd5f1351ce564cf08f15620e679471690ce5b8a596a57c5a53f1de6981846912247452867a6254851db31c66946399714f39c2ac9b2f61ceaf8fb23e55c2ac33d6f4fc2dc5d8bd3bc5655505d9de31c718ac9ce5553b09d0ba54b0217a23c639831662943495b0ea4d49787b0e74ec658fb16f34c34d5f0b71c651ca908ea5e39c7d92b1925584187d8ab31c7399e14626a738ef1c631c4893aba8116588b30f62464d8e717e16e478ad0d2224488cf08f13f32cab0ab3245505d2a42ac1126996e0c223d072a60c271871a3e0aa2d8b300b2a46484388a16e458549f64fc73847ce34d4a513231c5e80b241c15517107634d31e620c5994a33c1d4638558992aa698b7282c08174a16945f8510e214a6484c97a26a568224412a4694478d21422a4a085d0a1564648bd3bc34aac96925238c648bd1662a51d17b4c431cac91f17e41cd28e71e638c5688f2a618e7797b31a1645482e86a4887a1fc3b8d11165f4ac91d0e619c7987b10e324989611122845483996e38c5d0d24d434c3f8ab03f3ec45c732a638c45cf316f47c31d350d12f42dc8311f2cc264e7117324a50550b745ca391f0421a45993519e1fc778710a51122e85116433c778cb15216e7195a055a2e658a328e2fc1fce320e1c47784c9ce0bf48c9b0a51ce598f305909b0fc3999e2de5847795a14a5e88b9412c25ecac82497a295530730531567795b0d24c4c91d5751610f313533cab1962fc5048f14138c0a52915a1c62c8184753020c847867882d288fb220b2294b30b30e70ea529a21662951d0ef4c42ac718b726a474be92902223c41877a62588738438b334ca12d539)))))
(br 154
(br 90
(k 8 27 0xc19392dc2552f2561cc224e326e0c252d993026995323e2367788b2762fc34d2304913a4445f8951667384e4bf16e498918b71ce90846d3929622c73a1e16e1ecf711b252236699f603b8d63bc1a29c96e01a2c8691324486992a12a7d8f72ac1d4598fb1121cc768992b4798568b084911f1ccf30494ec4a44e897256c28b116d264614b70d64e4272698fb2ac2ad1d0a340434d1126224e9b84a8399261464385d15610e2481d44922424d1d03b2845b4a093223a998509622da49d3946ccf13b1c62b25bc5b8b32be4dd2f17e52c51cf70631566784c8f61567988da1e16622c988591563452911125ccb)
(br 78
(k 8 22 0xa59692661a2e2829aea67433c5b4e72368887bac22223984c97e0e71a651d5b0f624e8d8ab1264ad2f0a52a42cc1cd11404264b71921ee1665694f1622fc5b99d2c24cced0a50a534c9711b17e53c5987b1da3249992328e25c5b9de18e13269a7e1322b49194f27e4ccb087312e11a46ca5a2226e808d33ec33c7d8ef25e39c6995932625c4bd9d16e53d0f0224ed08a8d8548ed14c8095924e2952110f23649c53ce70c62549894725638c7b84c9662dcf3)
(br 186
(k 9 26 0xbe99e9f94f14f444ac92115228247ccb29629e6489331c4b84ca8e57c51d6b14714a57ce70991ce4a87397e08ead6a594129e47c52d231da34452d3b17e39c4e5472be7b88888898e4fc6996e2ce51c5b94f11a2967b95a2ca544b48bf2f62729096f12e52caf93f28e47d530639563a8ad0f651c439110c739d390872cca8921192094444551392dc4a94b2662944b9de05954c8f93f0fb3bc3dccb3cc60c678b793312e18e7389996e3245f9562b439d5316f3cc76a5e10e29625c5a49796e6588b0b751c9f9531de196638a5a4616e908931ce18e39d3b0e72fc4bd951393cce30c71413bc16752c2b1412acaf9ee47c2cd2f1c619279814c688567381ec468d11667b8e709892b3dccf25e4fca38649e6196698e31390a151cc713c2cea592f27e7d8638cf0c76ac7b88b0e218e558e31ab39c88852ca33444184191a19e2c83dca31ce6481f88d0c92942e8d31ec2cc459e63085296b14224c344ad25e1a233852a6614a4c8ed2dc15624cf71ce34cbf056931234528c71962dc094469321c40d44a8ba3b4a90cb19e156688a90cb504338649ce1ee3b49304a99e598e325e2625f87ba3e25e6988f8993cc324fb1cd1b)
(br 42
(k 9 29 0x6151b0f72660e25584499226697ac24fc878999762d6122879e6162908544fb16234490a4e16228c2ccb0969344b6855ab273439c6988a4fc08a344ab32c4bd470a12562a668a52242284aa84aac2a785285d8fb184f303b996484799c614280a721222a62ec5f8d31c624467912344248468b22c2e28950c7175410bb0b10f6688a51923cc1144a9961a2988418c916246a2208d10121c909953325a45894a1e4e2868ac2444298439064c43889b887284498c92dc2c4ed0bb1554e4568e716e0a121c2848914a2c4558691551f64e4b091a166a0855922338568778710ae2ccc924c23633a6e03b27246caa8f366d4b0ad22c19ca58cb25e22cb08a5926638c38639330d261c670674bc21c4512f28c1c4308fe24c458e61ee2665593718e1a24382999e272918689ce116ca8b68c226621ca8a5e1962b49895511a8885d8c724c324f35bc2b4688911922849ba0211a2442b9371560ba49889162768a08890ba53c0d48d2c22b4658ed2fdd54cc248772f259c8f8499de19e398bb24621c2b9892222fca992726e2665588898e1ce9785d9c618ec3838d3332c5442c455a362d2889290ab18338c8d92b1424a53912b14ab09a211b4cc978e305d0af912529a21c66586888d116278738a125ec38b0af2444b712f0b339c5f8ef1564a4488a59967687389c8cb2ac9d92306733c4e4a9ab215ab0822459a3633c488cb1ec2c246d6724c4bd013ec0ad39c879f61769392b28e2dc658e33cda5)
(k 9 32 0x57cf71da54c9486598e23ec08bf19e4dc738ef1f62ecc397b38a624b485da4e0cf32c33d2943c39c718f728c6254b0714841a23bc9919264c1c87315214a3d8bb24e32c5b8bc961132714c08ba2c2ce8b09da1c446852899192348585514c51b0fb19e2eca987da364ac718488c95acf30909c614a7d8ef0e31e64c9310e72443cd2711b345110b11330c746c31c7bad64c8c913939c5ad871764bc1424c8b12b24049e93133c26511131122294ad0529962fc7392a0512644dd2b38c2a2448528b3264b48610991428e84c8e22b45445292a2a29882fc2d24457d590a2688599e61320ea678870d22ac344b10f32366485592913931ca50f32544a48d97618e554a593d2c24cd111390715443d996152254325270e4fb0892021564a83ba02779564a87b10619e2aca110443c5083231e32d23033c412024a8ab2224384a9262aa4043db2a1422251d0a339c2ac658bf106284498a32c425450a620cf2647783f3cc284c90a22da19e4c9990c929e27827a660348792b0b4aa653ca89a21ec7110f1f65487d961266504450b11121464a93727e2a487ab21a205a43c4c8711a28d8cb0752ac3ec40499152345371417141d8112442c87d8d12c2694b483b2a26542c9331521322fd814a40b35848e9690cb6042ac910a21122e8c098e4a4229321325883d952302a08589921224ac878bb23a2cc2c8211461441c8a119e1149888312656408929099174738b1344250a12dc1248d89a1120e6638e30ab404588c90b72ec65864b561c6889892b21a6a8899a5239c28c4ecc71962dcc79370c2444d10c91a27789c8cb43c344508cb03a20c450d116428c31c991ceb484887f1de2ec2a47b1a632cfb0c91422cca896b1c67994ade88e8411120ec418e710e24c558492a2144a09592621643484d05d244648b116e2a4568353b43d)))))
(br 142
(br 90
(k 8 22 0x909750b6a62308ef28467868ada5f49b8bf1963ccbd8509a69c8b6a3e2cc594595390f45bd790f312152c94aaa2ea444568b713608a9c880932236404890ab47c9097d1665e5510ef27215f46ccf22e16e9b88f9e62cc4e4bf54c2255909b0b71de34c989561e45089e2ca1ceaa88ba624bcac92312647c28ccf0cf56c2dd57083a36485510e74ac41d5308da727788791b4ec34c28cce9312227383523e558658cf3cc1de73a66398a99290b72ac5989b2224b85e8690ea264338d30c62fc5689708b32c2dc5e8d32ac4e4a88d30f29787b8cb2762b44b8593cce3)
(k 9 33 0x1cc1c49b1a611248446c76a62404639292343b5892f215a488468322665084488f8ad2662248d14234d6b08b2c453c388ed1843b4588710934cc132664a78591120b45d84c95a1c476aaa564688bd1a6128889562849c817e48c4487112e1cc99554265391a632c8b8871e618e67845d3919e50839c49a36768508ed48445d6508d56426c508bf2ac124448ad32a5e87184c8914e44e44923e2b2508a3abe688978d12ca1563bd33665750ad2ca222aa9510492344cca12a62ea559790e734476a6211b11128e689790e61244b92125eba8ed6340921c499aaa2642647693634cc6a6e0ad126265554a47515205daa22a87322e1e6224558cb0d21965d84192e1a27188b8d133a5944b87b1da5096e18532c998768833dc718591ce31c4486123445c7991b18e39c419331da548889511664c82b5a51a215422c68a2217a4c8c70639171a22ccc68611556f0553cc549de0b25542e88d12e674989651324cc509a6296064b69553125a4ac88b0f720e444b78f30bc4390e67432c911e628c8896d15a1dc9889310647c4688b2de264548bd4e4345510cb3242a453cd32cc4cc63907116bc8979111a63cc83b321ce3dd570cb10615c4591713938c838c91de9f8838f317aa98999da1962725e9791a616663834d4f21c184c913b3b51b02ca722a4648f32220c2658971062b476a42ba94a04caaa48c498cf262564888551622f47522e0c29c8ed31a324688b71520d311268821cc28c2ce84388a0d4544949322cc4c4770890ee24c5d8d31de1342a8590d620c59aaa1327684cd99444a51551da45c508c916e2a49893d1a24cc1d5116543d))
(br 118
(k 8 27 0x56846cad2945456326e24426ea8b0a53c46c5d87a2767b8295a532c2ed5919214aa381ea82132624154ad4a432c93894a8e624b51950939ce9894119634d2f1292362d5070b54fcb7655070ae2a4ac96f2be54c8f8ca856a627b8bf26e4bc4dcd30a521c9f85b91f25e8888d95726e7d9230bd39c4a5890672664caaa12a16a584569114c41648894a4fc4fcfb0a50f483aca0a54441545d99548461454aae49c4a52f20e594b4a7a10717e888b725224e1a2b295a2944c9851924e84f5632661f6b28912aa48c1228da5e41c7b8a911b2b464aea11b4844a44907a1a24c8350bd41c2aab096a1a24e88d8ba11e4a8912b25950f)
(br 170
(br 90
(k 7 26 0x12f236295391393cc46cb70b25e43cd1f28e28439c9ca421ce8092311b4ec1264ac5b9ce50456a620f32425eac217e9f873a6617a21c5693314a9b84dd312463ccd285b8b68722649186314a9c98f2f213624c5ba422729d89738c39ca9a1e2a20aa4d8b74a42c24a4a097a124f70ef3ec2c426c4c88912e22c3b96e2be918a310744448cfb276658978294aca72439013024ac9892107348c1d8e30b590f4e4c095127e57c9794b2dcd3)
(br 42
(k 8 19 0xf32722224e4ef1ec569110b310f2ecf30f326c3bc2494615c8b3cc3b93b0bb41c2b89c94644491aa220e9987991e4dc28c3bc8b3125ec5692f31c1a73bd1b24628e22d5310e23c979370999de638a107317e588a60bf46c838ad26e122889290baa367b89b9332826490f07a2820ea15c568a511a4bcb699223c94a72252c49ce176116638b10a315a4e428cef0a34cc22c490799de839890a326c22c8f2f4e30e32461367989b9921ec979960c222443911246284589a60871a69793b0c93cc998cb0269968d88884791131264c9c96d4bcbd8ef276ab869a6e1de9182f49b1de4cc4792915a73846ce731cfb04191617a13c0d49b15a4688f0808e70ce18cac8a69989c8ad2242943d0a52c40ce568e2284b7)
(k 9 29 0x3bc2643dcf31224bcac92326e0c22344d9c65e9790931165d80f4bb3ec264d30f332c264250498990f4b11310c9484184a08970f20f31dea09072f422c8f1121226589895a34c4bc918f33ec3cce30a08e31842f4a891649863880a825448f95f1e655ca39320d31e68daf2ba8a10e31325884ca520d3444605230724c44387d97a5643bc9309943c7b87a27223623c38cbd23e2fc8b1a60f4bc8ab890ace25c919f64dc5092921e2c58d1d413b12a664be96f12e4a4ef24c7d89b25e2a44bd5f1c634d3305049987f12a4bc752a25c4a395f27a484125312b25f57507a2c44c41c4c9246544779a527a4a49c97a192c484a8bf1142fca08c7076565112ea4bd3929e4acd28972964ec9b9470c74a47990111a272a880d08a0949993d21e2f4990348924e4498479925f49b9111312be6248897d46c878452522c58d11b2a4254504989512ae52ca991b04a2347b89105a5f4a393d5d4ad39c5b8949110fb4c4bc834d41034d6d6f4b09111842da9ca020892a58926657c7781a630859284418694a42364cc996642f69ca621e88d09595f2029791f28e52c738bd90143c1853134a2363ed6d11b3bc1a69cad62c25b89ca7a202c49790469f6888ad6340e353cbb2d24dc4449893932c7389b99231c9f9161a619212aa2097504d29333dc46c54834c872465ec838f71ce3ccac9533121524582844d1a6234b74e44055f1de28211b32d11202a8899873a363cc778d315a545310ef0e731c8d8f32a67d85051b2722a480992ba82a6444c297d332af8b708f3bc6138a4a43bc57c7d8c21fca7ac22ea445392f21f65d8ba98e16b3cd6d15a6544e4569292222ed41141544034d3484a5)))
(br 82
(k 9 28 0x2728088f2b21142e9330b25049384455322e68a722643c811122184cc82aa022a2a08ccaca1a22ec6990f11e3bc638f35c4e8b0a5e436a9c9995a42cc665110941241eb8a21e15529094a7290818539282b092f0f317631c114e71c624e34444a7218e4688f11741c548599de1a240443c8b04a2c48885208d0e70f5391396242cc718ef21e688493324446641eaca308b5af21562a47786491e4a4688e726e31cfb1010ab1393ecc727641c798f72f24c8244d11122ec3c8c926623c4caa22be2eca59792c62528f890a6e1eea389525e1f64848893b4cc8384c9c60fb0f45bad2252879511a265b4a22234a4843ecad154458d31211244cce32a20c2688cc9324a59502a8a8aa69c9212f234c80845c41d391847b89086254441ca10554056119511e568878bd4dc71869a8253c2025b8ad1223bc699a22021375c4c59832b636a32d5920e23ca89571e663c738acaa651d396141844e4cb1423ec698bd1a2948468d32a239cca8b71de38ca08d14458d0f31063244851127418e8b89927e1ac7d9a69c9210524acab8a0a0220c2a4c915a0ce264b714f0ab2dcf311722c2a45b9ce13922e6993123e6885196d1a632d071390a32823cc8d1a2a986893a1064cca788d2f255ca088b38c41c68880932a889c85b9562747191f0e353cab8a7a0e5e4a08569f62cc2ccf31fc1845e8d12a638c5588898e778a094f20e2dc2450102c8c25b53915a13918499099192a889d0b71c6688ef3dd75)
(k 7 21 0xbd1394e468ab21c4a38518ba54c28d2161450845c79953614488e72b42850709cb0a2b4a08912b247856a5e17a4dc5453917d5b45452109b3443481cc4686917e244bc8b3614ef05552c9fa220d12b47d93a202445651952de9886653107a2fc68880a5e2b4599470ba444b48cb272b0849d3930a4c84c961222484251110f31569c85e9a234c3dccb09933c445531395b4284988e719ea389c82f16625c698cf15f32c5485915a9089791127575)))))))
(br 147
(br 90
(k 9 26 0x888738fb1de1a6534b2a2228c478949e62368f96d6349184c9374d433c264d316715a52c4da6e1327d8ef1513cc5fa1e1612a24a41a5a9634768fb17e694a49230d15b5070571111a28d95922e2848f8f347439c255111e623cab0ab11721e4a48393134c4d8778a32cc2cce711d48c23a589e60b719e8393123e26c998839e639c49517156c1847a5e12f264568f327647cac88f20e2ac9b9231ce7d894843a0e1467397e9c85b8bd1f62ac739c608390f1ac8f8591f65644a9112c22cc4e937544529392824c447a020a9b3613ac29a62ac8f9292621de5996f22e0bd34c949f648c43ced0d34dc0f63ecd34d42ad1d16140423cbf10138d211732551b20c929113cc718770d612a8384395a27c5580387915a2848f0ad1ec2c49b16e1a60649d0a10ce2b45887b0a226e3c8a30d31c639c5591e0f25b8aa10e47c0c8591f6082988551a40ba3387b16d1e45b869264294294bd0ee26c5589d22e2547d8a12242244391719e34c5986315a27c4e4a50892742dcab10f20e48cac8ad2224a9293442cc8b88d90e274948448aa236588e32fc10e1e49787797e3dc73a3620e7184796e0ce2fc3ca0213b3ec2cd1b1c69b8478809c6bd9291b528415c2cc79146678224752ac404698f714247c718fb11f1a4838a52742dc5889f07927455887112294949a21588892b1172dc7d90719e1663ec889e60ab524e314d222bc8bc9011f62c4718a32222ac255311071564a47196f146b39a61c65b4684a09011ee2c43b94a2dc8f11b1a60d2948e32fc610e717a08f3cc8b9a648c1e6839c61a27d8bf1112cc3ed1f13d2d)
(br 154
(k 7 25 0x9099939ca096b2a24ecc18a594f3bc4f93327229e979214442dd230bb09d444f309c8a7a2271ace13a2ac9b99e2ca27c9c8bf23a53c2384f966484448952466982a9422727b838cd11e64ac968b719e4f4ac8f71768f8ed2520e309e3bc958b346c5898526e4a446d6713252c6893d2b248447c9c95925a27c56898a464ec9098e236699f60d12b44bcd316215c988e7192444678948c93cc3ed2b0f32ec5b85b8b34dd0f)
(br 146
(k 9 32 0xf30a7906324479762c4a591b10611e5e864a627989945c0ad5bc9e85523ca98a12ce5644f96647427a3ecbc9471e6564ef4ec2ed2b08f0aa2f52117e0770b227cc91661ec9d0bd1e67b8559a21e65b89b0b328c1eccf13d1e63ec2fd2b11e564bf947242474518b734c242564fb1a651c8e97f31c998a58699a26442c8699da11e538c90c95e45b8959ce59499847a9e1e6598bc99e2fc4ecc72b659d1111d2565acb293d2b629c9995f16e33c7b85991d39d370b108e96e0b2798c717e1ce5985997a4ac9d839d4b1761629d8f321c2f4a78f311e4bcab0631e64ac3b8d118eb2a2271821d632823244ed1d1de51c9089d0e36343d85e94d31a484f31520fe5f89f25a4f4a48cf1ee8f81e65598311b5cc2ed2b16e3dc6787991b3ec5cc2fca4a364ecb30ef34c28e8d9593065945b92b19ea982acfb31d171464cc9b8e323e9c826c1426794621c58a3616e4e867a3e2d67b867a6623c474b392d4bc5f876a763bc4bcbb17d17a11e236655851364dcb708f0d42dd1d17d11c2dd1f38c59c2a66993a958438c93ec2f452cb7a5a28490871962296c68250aa34c23cb71360f75856b0478aabe8528c954c2dc538fb0d24e91d14b256679e627d07)
(br 82
(k 9 22 0x1a52627d869a6e47c3ed070555f45b92105998e38ca092f16e634589511292ec504d311715a4bcd10350d20d24cb2a0e33cc63a624ec8f06b2dc5695124228c838c70f34049b8e312b242a0834c8f18e38c83a6622e768aa156242638d29c612843cf347d3d098911634129b52524842a844b0a06887840551189564948610c743da5162284b49211371a20f511159034124888b119239c698b326e9c856494a0e2cc52d1f1e646c47d510a74ac4dd3d1564058d17927a2ec7996716640487897a661145511b2528b8c293918518541d91185444809212a25e54f4742cc8091b12f34c798c92742765049cace52c48cfb27a12931d071412dc43c344e3544664e714b3cc544b391b1565d89c96233245c839ee1a24e8bc939107564345110c29c6c387bad61f64c8689622b25b88897a26e7686890714e15a718f3162a88ac863b228b85d97918e64b4a23620ea595b1114c49f8f311b3ec57d1f2522b25452f1072ce4ad3b1072da5e4978e71565653d13d43ca987d93d1122dcaca2eca8505070412b4c48a09a231226468b223223cd51262176345010d14444e8838349a6404888539c62acc707196e7b838cd12c439cc95952d)
(k 8 27 0x4e91d31a13aa8879a522ce5f9490bf4e498901063932968bc883a5a27499a4613123a7390145c46c308d13dc5e5471f61893ec879c5122524ce89d2c24c48094122245c99ab21f64cc8089d3240d15644c8799f62454d056a728b9230394040aa9e8d21232ed211072744447da362daa08839da27a4dc95867a0e27a79845c913ec45d470bd40441d1f21e19e4e838c9117a91a5a13e2744c88f5345e9170c238c538518e33445fa223b42cd3d1a63ec0e4471123dc2ac88a4622227c4c88391748d0112354c23cb0a1e2b64c4a48991235048f9692c21dab692b1628db2a1762f4878f71364ac9185f4fb46c4e8bf19e4dc718a30d493d4e4b58bf13a54ca68ed19e27d070f325aa3895858a623cc719072ce8885e89931a164508fb262344ac90f22e80aca4a8b7)))))
(br 142
(br 131
(k 9 28 0x1551214ac32c39c469552945f82d07f2d40ec9b0b5272344ef0d124c6783a92114a698344a313634d810492ec1d44dca527e24ca99230bb4ed790470b21ac52868946196bc8cf0bf2ec698490bb4e432d170ea2a8698832a41762dc919de33c518cb3122aa69859099112244a59392ea68a4a8d82c9e62842d454c870f61fca115a25c4488d2dc4f49317e59c6488b2761522d634c9596e26e9793b0f66585b83d9a21645496717e3244192b1164ed231de27c3bc5a8cb28c494688992424a49e91729e4bcbd96b27643c958a9116738388d30f22a4468a32a667892850a36236438bf2b24bc2952112b664be8b3a460d4bb0a11764f4a892121e52ccc8471ee29c2282506a5d4404b512b5bc679793cc730aaa522fc43cbb25a5d4928a92de52c91a3e13214a0f64c8bd2426989313e13946c294d32dc3bd6d0d309e28c8d0cf09b8ea918d326c54c918bd14a234509170a11a26989baf20e6c98449255bc550ad14216eb389f25e32c8b9791ac45c91a3e14a548548ef19e5946889324a9d98e14a1d44c88b1ee0aa916b594f26c276689de0a52f4b704894a2655104a5873449e86b0d15e49d99530247c7b89e0b7132a596f4fc13659d2d2ec4b82dc264d3294228711de26c35a7218e2f5210d111225cbc9511965344c84d9a61329185b9420d68f86893e4ec4fc779e65a825ca527226c4c88d0d3284a711b1695542c4f7494e3)
(br 135
(k 8 26 0x659331523dc34c26c444d313d3cc3cd1f19ea98798a51ee34cb72ca4c465865a963991a5296e2d45e9530f720c4986b1a22fcaf89b19e39c4c4d32ce2cc45c5ba6e2a45ac79917166654768d117a39d4b14d25e4e4798f74cc154529333bd2903cd112ae624b593926219e658e69a8698ef48c4d43cc588d117e33c658c09a6398a489a94f1a29892f08a224c28872ec2627b89ba6ab2898b1a1de5a83bc598cb29e3cc9096a4d53913117a19cc189925e3247b85719639c6994a26e26c65a9611a0ee529528d89a8730b34e42654b1162222a88308b0ba658bd112196468968cb2ca5683dccb2dc1cc264f71a64d84d9312a4c7)
(br 128
(k 8 24 0xf725e2dc9f93b25645c16e6595625c548710552344d8d10e71665e82a97e2ec166529e60f32624fc508cb46cb50a5222136568b74dc46c7999e0919320e613c528930e2568ab14618eb788d1961969a9ee444798971d411a1e43f89910e9194d0553ccc0852976594294c70e211b5b44383d09e4ec998ea24225e798994d44852b11b2fc3453712e1361363a9350c722c26c5baf22965a8a715116e2356f11b2fc4b9ee7184c93327a2a4468bf19e6989994f2a22d49d8f319932c5f8bb27e33d1f)
(k 9 31 0x15a23429c6894a14a73895a424f438d390ef2cc2365697e4ccb283bd314d41644c9e617a266344e347c47c648f31a22f4ab0e70992fc5e96711b25639c4394b15a38cd10b22cc2ecf30d14bc769330e347c750988a59ce1ce5fa3626291868af2156a793b1e61a446cb32fa4cca3868a5e47cb50419c639d250ad1313cccf092a3e19caa9852be51c5f91b16a4849693f19e6588d92f15625ca5898a5a4e49e8bf16e4cc928cf34c236928d112d2423ccbb17e08d284cb12b5d42e6988b12963982c942262c193308347c389960b4f32565943d9630e24cc778770d647c418762fc9697517a24cf701e69e9960d495892a5219c4c87f2948f8bd16224c5d8d31a22fcab12924a46cb2b321de2f45f8d30508b27996a156264284f30e22363b86b0bd3dc4987795925e2dc9e9a6266989655bc32a8d93125e52c57cf323e4cc6887727a4ac658a92cc176778cb14e47c4ccb30999de9482c9a65942d4f30991c457039996678798929762cc549ce1e60b53ccb10e20d12c4be95f4945585da5e2b44e53d1332cc9f94b24217a7b85d9252424bcb294b2562656717e33d530ef15616223e799761ac2acbf13233c1dc5f8294ef46cd312532c7545c1e45889111a2369589f0b14842f4b711b17e4f4a58bd26458c699354fc4b9390b3294344694a593938c4ba5e14a8b81544d8bf46c4452114a1de1fc919664e44b88d96a2a4948492b4344919961a63bd3313347c2724ccef1c69285999e3dd370778719ce2ccbc8732de59438c4b4ef2b24e5234444e53d0ef4d4a48a109aa228f8719351425553308d16e7b8a9059a3654c698ef2464cc26ce3494c7))))
(br 157
(br 135
(k 9 22 0x23c2ec2225d99e11e658a99e62a27d92a196324a508b9962cd370a692a4e83493d4a42b47d9da2d4404a7894a922fc6592b26259429c79a7a252cb91b11b45ca38548992ca9b85f8a91e6614249112a2484389b712a4e89b8ed1323ccb2b02698ac8a596a29ab083597e20eca9490b54c47b846cbb484484a52521a70fb4b498923296889212d22a4839294f417a264b095b2ae27cb317e30269a6e778888d2ac25a4a89011211f65a4a894a1855349b8bf19641d1b1375246548da62055535392522743a91a13d23641c9c8932ca32c96896a625289d29a638538478b132c6891b05da527388d97a152a99370af9f66386397e02a91a659ee2d4438fb4bc9c89f26631c31d3112f5349194f1e632c69d47292132959012360a74bc8da6e6982ec5451b2fc25aa98f32c248d3d11b4dc4e456a52137444949072c246c638969762a4a50bf2d44e45e8bf52c34c5d98912d54cb09390bd3cd591ee77aaa1212224e4b09933ec96898962222a584ba664ac9186791f1a64ccc18d11622251b2b21a623e8d97e0cf46c6997615a738f70cf1ee2c49b94b27a3ec98a5223e21c9e9492c22d4a78a9ab219ea59871ee7989093d262564d3961256244528690f627c698c398e3dc7982d45319e2c52932d35)
(br 128
(k 6 19 0xe308d32a38c7b94a54a365245453d2621c62aa46a221e65555f1553ec0a965465a36a6896a560956545454d484544aa92117e274558cb1f68f83dccf1ce19e8fa6a29e1ee5490759433c8f96a19e6984a96513729517)
(br 90
(k 6 24 0x53c8b8d125625a9b933262484a891f1561ec448ad14633cf3272484d295f2da5443d8cf15a2569a89723e4cc518473ec494aaa5e09946cbf13732c3ece725241c23c39d1b2b24bc5f8ab2de25c3192138c41cf7)
(br 131
(k 8 30 0x39c52a365448d30a4ccb09591e63ecbd8e304a91aa68a125e54c9592311b2a294846c952525652d27a6044b92522e08f46c2c4529c611414a7191b0e61c646c71494264490b14dc4e8c098e0a39c69291b2da54c9b9a1246bc89993958427ca10e3071a6692a7a2aaa08348a52829495227208daea3b56d2349b89d11b4b47189714a4947509e8a525aa8a2202d9061ec1ec8f27e3dc3597a5e4458731b31ce5d8c913a4ac9b95309ca461ec648a546c4b4a989d11e4a4931292727684a9421eead858a2e26e8886497e1753dcc73bc56565)
(k 9 33 0xd30f6778a726e23c9984792a51d1b25624c192778a52cc11e929761329e82cca94bc5d48d0950a9294cb0f71753bc3bc9694a5683d8ad14a34c978cf18e3dcbd84c956624ac88d19622817a92a362ec8f85d91e1a64e88fa6e15a648648992ac2b48d9392fc638cf0909333bcac86894a738b9996c28294f72562ec9b8ad11eb2852c2ec951ee4ac909de34c46cb10bd1c46489297e31c67873a5e624bd8b99962a88f8929664fc909311760bd19225a5d896b064ccef17e4dca3a3623e4c57b05d9393bc9695a2e6659651d4106494a913918e484d31a24f4294c907158c4bd2b08f3bc1529c8d119e48c9b8cb13a569f68b8a31c63ccaf9552a24d419e4dc27e2a871a5a24d3507226e468f33eca38bb09a98e2745592b29634452c798d12b29e8bb26e0c73ec6893338c4dced27e55467a3e23e3ed2509e93724a4cca89852423ccfb19e4d4538bb25620ca39a613d1c64695148c11a8f97e27a4dc92858c8d12a90a2e23e4dc34d4126634479a3612331c978c60abb0a67c2489926e96811e5689f26e968d312e324fb13a2ea4f4aaa5605e88f3ed2d26279853d1726e2fcb5947156a58b79c614d5bd1f04a9553ed5116f4fc2de69d2d48c4b4a592523e6386391f4d4b08648c715a4d49c94f0fb4dc5ad2323e4ac2b4bf1761567185f9622564aa422aa166a784c9c629c8b89b9da126568b3a7229e7985ea3e2729a8419313442aa9b94b34c53c909768d9de88929)))))
(br 152
(br 135
(k 9 24 0x8891b13a5c434423d6129a498bd2e22fc978d12be11d1b12d48c11eb094a29a25a678d31a2228b08f61612945e8e723627c67b1627a5bb2a4dc236236a69622f45359116e1e4ac8d115a2fcb08659ee4f4beaca0a54e432c5b88d93934c7b8e7534344699de6044b8508950a226c47b4a5a8c099515a294de850b4a25c5d8a90a52745f99d11a1c5290b8a364440cf24c598fb0b54451b11732c64a9a19e4e85aa52294468ea332484979950aa2fcc094b29a63879879a5212932cf717e0754a4ef1332526985fa461334a4710a525256c689332562fc5889f246c593922216259c2d4599a622c34d211f652cab8bb152694688cb1674047b87797e8d88d96b16a344e70911a5294568bf37a3ec5493931c162ce8538b5444568cb0b52dc124a50c9a364795913e51c54a5a25e3dca3a6eaa8958b72461f65e45f9211a2a587da6e18e9787d93a2964ad110d30f648c5b88b1de1267d8e746c5441544ea4251c5b94b25232ca784e8954f47b9593cd35)
(br 139
(k 9 27 0x12a48c48c4d252174cb236274ca8d117a2fc638479ce0ee2c22ed5f3cc3cc5509c8a94f4ad0bf4442f432cbb53432c14a2ac319961565d8bf1ee12aa98c70c709494a7a46c4e91a152678948cb18e46c4b47125e4dc4ac65a9a3445f9a611b15623c3db2a3dca793908f11b3cc4b8a91422c4a39571ee4857513a12a688a79922fc949373bc3ec2721e47f28e274a793d25a32c9194a18c678b29a64cc32c479ee768948698fe3bcb50909e62663cc9183b8c2234cb0a53bc49877976274a68cf1a61c49b96e2361227787792913e398ab13a2d42ec7996e4dc5ec8f2e60f3484b32ae29e9f8f718e33c2427991119e46ccb0798bb56c9195a39c0775845687b2e62be659371a6908910d32c4fb0f30fe3dc73a5e1de34cd1073a363dcbf4944844947791112a5b4ca89346c4e52d1115ec1f63d8e72f62b57508d31c678569ee2be156778732e60e69585f0ef2cc4e8ad252798b50739a24cc9f89c9765ecb994f18e2fc7b91e056abe7d8cf1ee48cb994f16a2fc9992d3b42fd6513332c75)
(br 128
(k 7 20 0xc75ec538952be25ea88c917e4d47b88896a25a9f854a661c65b84bcfb0a738ccb111256678659a612138c978a71214d44e8cf3cc53448ccb28e2f43ed2f16e2ec294f31354ac678aaa6e2d44e8bf47c2d5650f314a5947b88d15217a2eca59111263ec63aaa54491888a6e2fc4dce30cf5b46993f09b9f61a3554de9e63dca89a52f25ac5499516a1ee5b89d4bd1b)
(k 9 31 0xba8b115705499e9a8bd136c099314638c698588c93bc29cab9762ea96867ade4e455d4f16f0f691867a6e15248cc70a926a4dc638a552c1532465eade2943f88d0b7abe54cc915f33c3446715f1a2ab8cda6a19b4d52b0ad2ec638baa7e2ea2b4a912326e2a452a5a738518a58959de73877aae498aa8c90588bd3bca795748c2f5751232ac48ce30bd4ac3bcbb13932c4b4ab9e627252c7689729a5b45d88d12a23c6593751c6783bdb50a531c5397728e1622944917a3cc67a3e13a3b44dc792dc09d2f64d9f6b285e85d4ef294d30d30799569591f4fc31c48d6f2d63cc5688f1625346793f1c6ca85b84dc790ea23ca39464fc3d8ad19647c6796a28e39c7d94f0ef38c5d93f19e928638b70fb25a92863a8e4fc3cccf0fb2467388f92a2d53326a1262947d8529ce594598e326a2aa6882be969372ae59c9f961324a78bd26a24c5691f0b1344718b31d418e344a08fb554539571ce2b4b2a4632c3bc8f94b3cc2dc5589d1ce1a45696a1261de798ab2ae4dc4e9a52ca2d49f9351ce4a857d4b12d3cc3ccb126614e518b733c33c9b9230e22dc798e334c3bc2dd912ca33cbb46d1102349c9ce4588da6e2beb28458e34d439cad14e27439c5e9a2272768d316a49428c5d88d16a4d44793751c46d3f19647cbf0cb1da152649391567d98d2da5344e9750fb14e2945497a1c6688b52ce4dc1f6398bd14a69c9c8632ce5ac5a81fcb5162689ce1c654c5e97e0fb2ec4e96126e53c5a863166344ed16731c6582ae7d8472a29a8ed18e29c9b94f1964e4cf46c2a28d9351a24dc4e8ab1962fcb18c7296918aa8bd2dcbd89184f9f61ec79963242534d303cca88bd39c8895714e8d96324234c558b519659c5f89d16e4ac718c72529f823cfb1c62dcbe8678aa9e85b4bb326554549390f627c918cb12e58c7697b2965649e8bf18e2dd1f24a978f7))))
(br 135
(k 9 32 0x9b8768b70874b53914a29a4b94b30222213d1932d4bd26e4847389f192b68d094d124c5895953242445591115840c2b6a5216a4b4ed137352548999232561d49482f56d4b5bd18e64c839594f4909510c246c9597f2d655c9b8b536e34c444689a1202324908908c22d44b5514e437a9eb1211e2b4ed1522a2ce89bac25285a8a914a4e84791b14a162294a913a48832cfb25c4a4918f32b21d45aa961911375649186917e59ca59512d45b5211226f4638a5605850c296a664a496937a634a889eadabe891888a5a46c9b868a520e63a87d92e3b4b085da9a3265a89ea96252c094931a5456509ea72139256a982c4a52a2949470a2de849ada28e488c19bd6044a4972962a424cbf0554044a49ea4611f4e49bab20ea27a2a891302564a6b3212619c9b87bada6045f94b05fa528f9231294f43489592a534ac90163460c4d8b31f61de919472a25b43ec9f1ce34c39ca74841769491b04394a9c8690e73063cd111215342da7985e96eac8509012a410e5d8fb2442dd370d31f663a5a18132c4b4ef1473cc738bf07334c16e9089529627c4a4f326e162658e717e9c87d92e5aaaa2be31c6589696e266a385accb3dc54d3724616eab899a2216a2ece71291514f4f30f318e34c688bf27535)
(br 131
(br 146
(k 8 21 0x10e2aa1a93922e6741c4a10832dc798cf2b6058a3652c4f52125a698f711628e4bccb1ce2a67985b91b47c46d2362446c46c90b125d816cd317646c5492f13d4cc458aa98e2364d85499245c588e71ee47831d5531e2b6a988b15527c2c4f3222152488e738c4a4d12b22c4458529524784594213a4a4590d34dca585b9362aa6587999d45c4b52f139302638bf84727c5a56719116b5a4c09112a68f85d85b9c6738719eebd8348aab0e54c4389d0fe2468d8719624a446ced1592aace8a0869aa639c9089f222b3869a7a3dcef)
(k 9 32 0x254679534847b8f316e51cc594b1470cf2a65a9612a252ca093359c2d4a0afa4bc25ab68a916e51c8092925e8b84854d0d411ab68b22420ba9ba7a1f616846d6d3b440490b0224416a908b6a5a52c978b71de888a9ab208d94b22e3ed2d117252164a38e72a6b69331dec29812b2584be92f2942949089cb024a4979420f32421d57912a54c9491b2923ecbe961302565230798ed254b792325e45c4e95315333c2587b2522dc6383487f15246ca992f13d17a5b89f3aa27a7694a1d51f0b7a5a2d4b6a3631c6898313e9c8c92b225c9997b2964fc26d1109b39c46cef1522429e8a39962365b8658a3a364cca51412963447d93d4bc4ccf311b2da7685e53d1f660476a460952dab79472b63b45388327a22c9188f1ce11e5488d9963bc79a2e12331c444e319e3cc624b716a8f89c88f236a8aea0a0a46699812da3ec4795727e3dca88ed096aa254c4b53727e535110c49a68b8948feb284a4f312f1392968f85ba42718b59761e67d8889ce1e623d3f28e2da4e4979890f63cd531630f652c4d93728e7b825e7d89529624c5d94a548909de25a3bc5b8c726e91871894aa22a4638949de2448fa661535ec13c9b04a2544389c9962eca8890a962669689096210e538d114b3ec9f8f313269862567202644a09810ef16e5452113924434c9b9212a232c9508716231c5b93f26e504991533dc484c0a9a2a6b694b46d55))
(br 128
(k 8 22 0x46c46d212be534ac9415540ea8d82ace32952d16a1c69a8cf23e0c7266ba8ac891222aa93f15947c738979754b44b4b50c72b2918a95f45d8792965843992325a23e63865a424dc719594d448c2349a9961fc5d8235111767394a7d8ac92f17533c73867a967986051b26e35691aca11139c5b9352da32cac9391e625e67a7a1322dc484cf34c126698c924639c34cf316e2a452a2e0ad46c479590f64d48f9171965f82f55512f1214cca515552c1c4950cb2d49584692b0b738d351ce2364d4649e61e6b288d99e2ca8b84cd214f4f7)
(br 115
(k 7 26 0x162999f69a85da5a44456a2e554a393f266779791172cc5084715522e468c711e26c12a2d4aa8a52ae4d4c092b3ec469334dc27252c9b9551c44c88d17a29c5f8e308e2d44d92b18e3cd2f0a518e4dca68711422eca904448f3ec3d9331521f69aa4222e9286896e1171c63cc5da5a176999811524d5230b54a43ccf7)
(br 139
(br 144
(k 6 19 0x4449e8c715632c32c282a698317b2ae9eaea48c498209764b49787117a7d89ea962d45b9922fc5d98328e4fc9792d2b6274a693718e5849e9592a69287d87533c2369c96328e494d3)
(k 9 33 0x92a722ec294b092f0529a63ec733cc9b88f13a25a5a87db560f35ed9f0a12c25489c93728e32c7da3625c1e692b022361a64f4f311e5648f8975d49294114a564ef2e251c2c84b4fb3cc889371922b456479a7a15634c8d9761de3891f11e0f246c3d8930ee0b2b38779765b89e91a15a2542c44a9e64f4a90591a63ec598a916a46ccb5bc6389295f12b25a779470b747c4b4791253b49b896b0624a978bf18eb185d4ef13a5845f92919631c91aae35e59c968348d34e4a489297e25a658ed12d5642b53712a14a9e8c70a525e1a4ac9f647d4b0a50bb16a274568bf196344a69112524dc6391b2c657c4f4a54b42a557302b28d499e1d74942e65b9965ec2cc79a56356778b2aa61969e87991a27a294953dc34c4e45b852a7a34c2b89d0a546cf30d3234638bf19e9f89e8cf1963cc2a44b4ef294be8baa9a5241323cca534c2c42c53917e0ee7b95725e1569e923058a72a981751b14a1c4568b11a29691126e33c2fc9d0a931c2a53f49425679aca2349105e92d342504ada3660ca38a0a7a4dc978c90f332c54d1f17e2be63896a561c43246393d0e22845f94d2a46785a92d18e33cb094d25e2fc388a925655d290a11e65045d8550b21de3d92f1966bc16a949750a54b43b9590ed52c4ad3711b31c4e8713ecd3047d752c29c8c72524dd3f0f326e46c8f94d12d59c5f92f0b34ac3cccb0e252c67a220549f696aca23e2527793d11f3ccb29eeb682c4ef1921a6798799760fb4b56508d8f328277a4a1a23ec9926e0fb3cccb18e2fc1cc79893192344564bb13a4dc5f89919631cb30f34fc1e4cf07709915a779ee1f64791f0958a12c23ec949374e44891a25a5bc768bb28e23c9b91f25e2fc638cb24a33cb293f44475))
(k 9 31 0x1265995721c9589489c8bb1967694919255c9098f59c4bc718ae14a3b98527e12d55c6992933c53471a6e25e33d530ab31c294ef0325213bcc494948c4fcab8cf1922eea69e626eb284589eaa23448d93515656465b165f4b79611265dc478e31570ee25c5e8cf1965648d82ad334f52f02ad3514a8f98e126aa897aa67d81a4cf2744cd6511b51c9f8ab95313338c9f89d2962ea8d9e60aa19ca882b1062cc1c9772de23c5395f28e4fc958c72369689787d8ab18e679362a62acbf0598cf2ca61433d332a638cfb08723c52c9d1354ac5fa6e1813ec2ed5117e9184f4e30a52c44d52125a0b29b868a5e33cb2879ab25b89098925a4d41e4f34943443cc7d8e306925a14a3c8711323981a52d2822444c832aa83c8561c6a383cca54fc20cab0e315a2fca9a6e14a0e690b0a1262946111b2ec4b4b312e1222cc4c85d0f43cc48a720e31e61e627cfb0712acbd09689b2725e86111a1c4348ab2643b44c97e25c908799764a848c48cf30d227d552da2a29595929651c9b82fd5505692a7d8bb4b452c968aa246155210918f64aca385d27e254388aaa5a3cc591d43ec5fa6a07346c9193a2463cc55a4a7786788d9de19e4dcac87f2363bcb292d14a7d88f25e1665f96a888f7)))))))))))
(br 82
(br 137
(br 99
(br 104
(k 8 32 0xba8339ce4cc21ce316340c4b94317522cad1021c64c893a1627e7788b8993dc474890a334c3bc930b1a6a494baa3627e27e25c398670c61dc569012ac48cfb23e46c7b94312642ccb13a041196438a32140725687f09e21442c61112204808a326c22d0f1032de4d44e9570ee22ca58fb043a5e4dcab1751fc21d0f2361967b87b92613610e4c9ce23639c69a4e1ce21ca310f08e95a3fa3e1ee859661561960cb21cb334c7d8931c63dc4e4e711d4fc3f9471dea284ba0e1161c63595308b28c8b9470ce39c13217d392ac47c4398b0ae1dc9787f23a2044c9661ee39d0f0a14bc178471c628c39865246264839372662246594f4e48788791625c4e54b1ee49c1fd1b0594fc4fc5f0cb51cd310f3bc8587b8dba1e4742150113220492824a824d831841216404889312821144b88d13f4cc8d88b15d2ac21c6525211a8382ca3a0feb29350ba26421c4283d2621fc492b4b7)
(br 125
(k 8 23 0x4d8b312523c5483f9a615c5d84295627224a549612f62348b8929a6338494a924e5d55714711a2a41acab32c4e42ec6713662ca792148c1568f93b0e726a469610c62744d8d324e5189393b3bc2ac3bd3b4cd4722e594919290822642b52726a63c55865a3e15c808670fe4dc51c158671324cc8093755c2ed3f42c23e658599de23c9f8bd16d26cbd8d3266266242c286711e858558a387f42c6313948c23d1744422c4ec8b8a319640ca990e11e7382fa461ceb785688b0c63f89fa162ea5144893f28e264ef09b4cc4fc5713f2165da8613262d0f08526a24a5686711e0ec2aca9147404cd84d8a91acc58a997634c598a31964cd1b)
(br 69
(k 9 27 0x7393d0812dc574cb15d2343b8692222b628c8884395a0565b8ac8b343d4b1260631cc4c50f2f42dc3dc732ac1de908658e62dc32d1f0b723c6dc9101c83a423992922e19c8faba324489011474945756323a0c843c2e82509c88877156de8ba92534a58c8894120e2de494d2a4215c550735a441c23d0123aa28778ab20e5a4a28990b723d9310f1de8d8284ad1223f87b9211262dc55a7e1424841329285d2365987321e32c52c879012dc244659171562645b94527e58c3dd470b726287aba12617a87a0e3085993a11e234324ef22e166118930ef4fc2ccab0ef16eab8598ab126444d799917a18c8393f0bc2dccb1c61212b44d8811c62848091111e41c4ca161de2f84d8b343c5041d54b28a284888ab34c850558650ee4dc8094729e2243f96e28e5bcbd94314248c9b27e1668788d27618c2649309341c23c559461355aca396d0ea2444993b2462b4cb07f17a48ce305a50f2dc8b93f0be234508ab34d3913b09341c8b90b1c65d84d88791e2b44c89315632c97)
(br 76
(k 9 34 0xc22ac19d0f1292b45cc751555c4409170ba5085093534a41c9f9395b410f15a1e55d2ca46da11461dc81927764174850222e2449851554f45c5d10aaa722b4cc93534ae089e84e4b32ba614b29176848582f5d41d5791a64bc4390f0ee2cd3904146c1195514655c46cef21638c838ab88da1e5b830850a1e6583b8a151c5e826d391941429a9121121d4ad09b26a2cc559020c224c188ad06642c438a123d61055467216508ad0921a43c865022224b282b893102879796444e821c19c410612253928e23c49cad0339664293d2f22754107f26a38c8390b0411dc910751610ab1d4ab90b09b15656856a2e508bd0ca082488aaaf2142a38338b316e5a4a385ba2e23e56a8216f554559020b3244a90ab27525026c8193b22e41c499420f4348489660bc32833a820d414a7232c9f83391e1429a8790a151c448815141562cc498699c63bc3b8278ad26c9a96d28424d0f12216612250c9c96721e4fcb28bd23e2dd9126a0a4d488915a32a3a06916e20451aba0946997510a2744987513307542c738ef236584b30ad2f4504910b30e74ccb793f24642c3f92711e51d7900707642cab0ab2163bd1f4441ee658bd12611e3dc439522cc9387f04704719c7b8ad0ea2da5983291e4d826cb39ee40c54cb32ac3dc8b87ba8a3129a91f2aaa58598ab27423c9795531250d1b0e342d01)
(br 86
(k 6 27 0xfe8d8b30564fc658e31764d46b29e19c62d310ca0c421d11069404d0885a6610ea08428e641c6482c8ee28c2e84292e0b21243294112e4fc399112344cc9b)
(br 48
(k 9 30 0x272ba8d334251caa8d097646c5d42b93928c3bd3b16f10e2245d9a10ba5e89791e25e8389092720e23e1fc518e30ee26c479072629c8bd2dc2cc5d8a119648c6990711e51c5e85e96e4c58b05095621c9d9851022f43dd6f47419450c8920e4a48e9522622f4479221762ccae8bd1565bc33a2216128c19c8907f38cb293d316146778a7b3a112358ae8ee2ba1289785726c9f877815c892dd1b1a112f574cb13f13f24eae9692421de8d87f29e1581054f25e42c9f9031ce3bc58421276a282025ba8a34c3a8a32524449d93d1742a4c59292761122765191f12e23e6593f136de9114945141aca290149c498671ee4fc819211540ee4f41548962c2ec9b11a19c8514506b145104ab9ad46c9f93d2ba484888cb14734dcd0e71a64785988d9351a6559230cb4fc4fc9308738c244ef0ef32448c55aa61668883385490e478558b342c0ee5983590e26a5589739c29643a8e1564fc33855a3e4bc7789c9ce42ca389732a5b83284d90a1d4bd5d42dc4d87ba164bc9182392124a2a8d313b23c3386999617642d2915d202494478ea83a821664fcab2a655cbd95b0e651ca594f2161568f9012dc4e4e31764bc73844a0615c34d0712e1124981ccab206156698409664bc719471762064b90b20e24ccb0a11121d46987303f24c59834c6b1fc5d13f206215110b721651c648e70e738c2e8932064781ac9c90a444478d30d36852745c8784ed071460fc94859a2e47428ce713b4943a83314f25e4fcab09312f42ca199614634c24ccb0cb3dc838ef21e4fc3c8ae0ee34d1b0d30aa8886590f1565d84e4a78bb1461363b90a1748f90f12225c3997a1392249da6a0c619c5588588f45c1e8811764fc4fc5f0e60e72ad4f0a09ee25c978e747c52cef1831a68789c91d17626c9f90f26a38c8388f1de3b84d84d95625cbd2dd33)
(k 7 38 0x4044e43f85f1968e82b2668b86324e1ccaa8212e22a41e961242206809414f48d8ef0ab166a790a1424088e8ee1de4cc3990b0ee32cbb0a08d67182ec7f41c32c20235a2e4b82cccb24c2ec6585f1024689d0b30cb2ac9387f09241c4b89d1a40795144099625c5d89d19416e358979610ee47c858ef2cc80a222722eca303fa2ea384e4672422748384386523a548bd26c10a598a120e6490f)))))))
(br 91
(br 78
(k 3 4 0x215612222222f899)
(br 101
(k 9 28 0x8534c4f1174cc13913d2f0f4918792d651c01c99899a9e1dc548790bc25d6308b8b22a41f13952c4449babe0be1f810e9c9a625c3ca7e22eab84a4bb42c1c699899a5e57cad06123c25c978bb24657d0109ba7e4584794f3cc4cc8b8b32521e44593f1e68f8838698a2a0e61d4f26e58c798184a19ab2460d69ba8a61c55a7e116ab8458812522562c94f15a4b8af91d3b457ca58d30ae53c889571da17c8f13747d210d323e2ac9b8ce2b203d3cc5092111e2d5291024bc4a49908f61c47423c33a524ac988b53064d44a52f1a226a8f94f2669ba1e0472045e47314b0a3abe238be0e61f82f08ea9e4fcd305f2e613c35b5627a2042046515a4b82f8ae15a4e4c79ab116c5852cdb9a52562f9390aee0826d3f10e71823a3cd3f2562b45986313c4d8970e65584d84d8be15c549290f61cc178b31292b47183e0be1cc17c811c60bc548ab1164682d68ea524d4c18670a1a52af9411e64051f08b9e626443845987404404571470ac25d0b1010f417c350972347691e06533a308891320d41ec8d16123c615b308161d0f3dc41c09b41c2a45f70418c7757c21cd314723c8f96925e3366144fd0111a71869a222ad1b)
(br 105
(k 9 28 0x21c8d97641c3081d8b210668859c8345c9b8448ce2f8458a351c8e85ac6b43c41c2f18f1fc0be2c835a1e4fc589234e427243c6b71c20449c8929e24a2c92313251c9b8d123abc85d90f2362a41d85918f4fc038c5ae638ca79790be3288796b216272ac8409064789f91b0c623c3447f21ece81ad8f11e16476844a4a0bb5853d322256689af2e2176bc92910f674a891d1629789081d9021025886118b3445d86708f1648b8ab2461f8ac895a162fe3591d15943c1ac338478b2344589292f24752f2460d68bb560be45c3f88f08f43c9184597619c3092f1a21a8514af91b1c64192915645c85887a6e9883f83d813c592625a492a3a42d172b224e25e9c8ce27e0f84282ac594e45f0279c6a389c8408e64a48d90615645c17c3f2b21fcbb19b0c68788f28423ab58a30be0ec2d660d17242418af8662d6ad8485834a46ad4b12721e8d844a461ed4311b11e45c6897127213f20d471c6474918ab26e4bd1101ec4586b19c2ca7246c4740bd184214990ab45d8f0464ac46d114e440a5e22e9085fc67102164f71170d648c2c87e0a30650e633a722f83c89590a938979330d68788d92757c57c8f16b0f757c4591b35624e8590f20cb3)
(br 104
(k 9 30 0x1cc9b867224958830ba104588630ab264a18fe1c6178ed07f41c0bc4f08108d91d4dc18d632249582f88d9ce4189c883234a30e30fe438a195a1ce0e64692923a6bc2c85d0418fe0fe719291329583fa3e13f4e42303e1e639d570e313c8384e4f345ca194214608938c6b0e6093a4a798ed2864bc20ce746c46d3713f19c4390a0e31021320194f11a3b88320e18c9fa6608505928657c3390723618c8928c8b8831ec1ce938e326c2368f8e70f34e4a589b15615c2184f10e45c979330f61ccb314f06b1ce8f9160ce3cc39c6b0e60ec4ccab12f1ec0c5071164b866c595852865641cc9491b30e56d1d26e2b64d9e615c959010f687825d6309764c9f85a8928674cc4288a2564585185e23a4d50f133236a1817aba4a44d48722e2acef14b23e0ce3f91720241cba8731163b50b11f14157c252428428732be598ce0ce4b8b53161de47ca312328eb389caa623645821caf8a99e6598a9a3e1e644859afe3bc62c5993343ca385895a2724db0a06b3cd7907f17f1ac1ad1f23628ca38470f341c4e50f27e3bc4da860ce142599330ae1661cc830f623e5189b4c407f2cc8127e26c7784108b224518b111a43ca9839a7247c2e9315642cc3f879abe47c7793f0852045aa2e21e13f3cd452368088b8590ad47c224ef20e23e7990127e27e4d8808ef46ce30811252ba948c39de56c918ed42cf7)
(k 9 28 0x891160623f90112123e2ba4952726e13c404ad29e2224c88fa721322d48f3cc4849388f45c23d2f04f4cc28c6d48b0e621c4cc8f25e5985188f41c52c9393615352c1cc8528a224478ab152574568973bc11e2ac8f9e64dc1fd270f21649991b0ae21d3f1213224c48082b91b39d0f047a424fc8f92f1464ac8892326e5542c9010e615ca093342c4c430a521321068089b15522420c410ef23e3084487345c4fc8f38c0fe44830a560d62784588e1569f83120e53c94847c6138c4a4410ab50422459044afa478309de11e87822ca191b40443c9f9013cc518ef26c27a8088b2b4166568569e63c9ee22e15724a5cd5f1e6284ef0ab53c3bd292a64443f883a721254851f15313f45ce30894bc1c68b92f1ab485a51decd97325228c4492105e53c2f86b12e4bc20c3323e41c0bc778f625e55a661561127987f0ca48c8f9531c64bd790508a9a4a0fe4c51738c9995f25e61c3395120e07e1ac2194323e19c3c92f0be514890ab4852709a89aa3a4449292914f54cef1254cc5e5870ab13c3f8e30f349c20d4715f41c2852f46c2244193917a1de4594f43c22e418f325e50c3f8672a20ac8e92127e41caf90f1164382c24191129e909652521fc8f9552d261c979232a649d0b1431424a48b8bd2227685152121e4aca093328e54c564a126246c80867045a1ea1892a460a1a4a79a4e1de9790b26c2143484b87f1043c87791722c22cb12c2286988891170ba1e4a113342c808672b4bb)))))
(br 115
(k 9 32 0x9c89888f85e1cc519272f42b8afa4a2742f48b09d21c4c9110be15313a5142f8ad0e613c3ec8f0bcab9112cc4e4a90a885e2b4c902546c544908812f2504888c926220c2f91715217a1843f91e2484e84d9ee46c8182b11e20cb18478b61cc1fca31360fe188fb2f45985a8be16a4e95626254847a1e11e64b3617a15a5441fd1b222264a788f1661f6549562362f8494a332426d7b13943d670f713a5d44c8c90f208e929572f608ea88ad0be4448391b4cc1cc23ca30b613c2f93b13aa182ac978c91272748896647c09d2cd4529e55c7b9115bc2cca30ab13c26c8f21e2d43f9072362b4670c911619c2f48e9212acef07b89b2f4a892e23e2b4344f314523cb107795615a0fe1844d94624e46d2522e4cc08a9892509e5142b8873bc28c8b2f4a78c90bd23c10e689620c24c4ae8911025145895217c28c9738c43c2d4ab24c1465a819cb50810ce24a4e937156598648ad2c4550a30ac2acef0d1444878518fe1568d8559261744b8a94d43248d)
(br 119
(k 9 34 0x8d9171f648c3b85f08319c4c8a328e52c1e64a8a115a4bcbb152204838990ee3f84309e19c1561eca394b1223f89915c2ec7d9660fe91a4e1461dca594524e2cc33b9e2741565d83b8f62644e83d8ad22c4853f0bb59c598330ae24ca585e0813cc8d93b13a2645686743c2ac498a78909e650c9f95106628646ca893127a5bc9f84f23aa985f09aa4e97883abe51c9d8339260f61cd0f2ec1e50b1662759b0799072ec4e9232162643d8b326c43c1cd9b32428c58439917127324b313a22c22d210bd43c4093f21c07346c8789b11245c5a88113a4fc4590e3185046491d21e598951120c44187715a4d4509210be19c4093120e7b85d85d8f699857cbb11b3ec4983fa4252ca887da7e10e87849a663dc38c8d8f722c7689d07f2d4b10d29210ba38c79876a664947d84a8c258c4fcab10705d2b4419165d820c453244a50f16a0ce4d87310e2744c8f725c2224c4b08c92cc8389b1322d49491e12246c46d5522e19c9792723a4ac21d4726625c1ecbb21e1464bc8ba0e183142a39231564ac2c88327645c5d96a698698798ab25e50ca328a48c8b8670f647434d331261e68d8ad21643cd1)
(br 125
(k 6 22 0x10e8788f17a1fc8193715234c5892e2748d8ab9661a69989ba7210e4d8f315a23c970ee0cc318990f626c919572724dc4e91b23e2cd27056976558569a2196648a3)
(br 123
(k 9 37 0x6b22e16c7b1fc9488508127457d270ac8fe858632cc4c8bd12a688731560fe4183f91210e2d45e8832de51c9b0ab23e1223f82cc7f28c13c559363b88d1527982cca78d10ca274718a91129289510610e4d89294669849caa893abe504448a14943b93b26e4cc819570e615c53c9b9234e41acab15b47c8d8a919c34d3f03f91b1365545e85eaba264a98a923a598ed2665ac2b947276878132929a610ea393b22e46c34ce31da55c8f01dcb32ae51c9f88711a2a4b790f3cc5188f24c01fd7d45c919372de43c278410ce57c2f9e626cd393313240cb301f84090f3cc8191f2a622ead89b0c642caf9664388b95228c9d94712315c34493236a18494a296f2765941e8731264e4f313b34cb105e9a648c1ec8f0ee2849d8f341c34446c5588716223c399e611e3b8599324cc7686711a568858ab11e2b47992e15a11e5991724e146a0847a66234a189720e648199014f4f30b22442d8790ea42c3097f1c617d3f286324568731166ac9493b13c598798ab2ce284a193b53c2a442c989568b8d30932341562cca292911624c699c12864ec248731c6278f60b314250c9d88d53c5708b84f10a3ccae93f29e11cab1a2252569511422d4a1a3e0ee16456a8e1263182ad1f08f9a29a92504891a7682f93918417c2b08e10b2ad3f1320c25a84e4ab2c642c4695534c235471920be184b113f18c0ea2f8b51560bc9b055a6a42c8b88d0d63b90e0d11161241a9391922242b881162468611a624c2782a9660652b4598be27e2ac770d311c1dc6996a18c3f16123a51c94a1e10e47c40895206282559391665185982c517093324a91da1525a85aaa22869985a8aa1e64d82b93742c1848d10b34c1265495111a34c5a8912163b4ab23ccb)
(k 9 31 0xf31621022c4478bd13620c1d4cb21e5d8ed2760ca4989915a2a45886997a1cc9b88f41ca986313a4b8699a211e7192304b8718339123ccbb0ee20c5889314611a38c94869a3608c358239624bcae9962b612a4595a1c66885da1e838699321a65088f0cb3b443c8f17608c23d5f34c1d8330d64ec808932461527988b2a61dc688a126a18c32d0b12e5a90e0cb1e654c9b865a823088b26a5144e99225e3b43b93723622cab8cb26624cb30698cb2724844591b41c0e332c2ecd31622d44d9591528388da8627635865a6e2745090e5ac499531462cd03025cd30950d62248d8832ec499030e31a61187715a3b50709334434ca106a4c434c8f1663f8234f347c55838c7993f2ec4487723e2ac34c1e4242a79a64fc3b8f326e4b89992627e13cab10b154319961e634d2704692e6485f08b1a62ec4a8771565489993224208d32c489291423243192725c49ce313256834c8f8931062844c86316a27e859271e64bc9719c34c25d2f23e3246596207925c698890ee17c3389915620c7f0b10910ab2b4cb2163ccd106495619c8f04a89934c5592f15a4cc498e323e5e82ce659432de5ec5090e12a459572564eca98771e65cc9193726652cc39750c64fc49a722cd17)))))))
(br 147
(br 105
(br 91
(k 8 26 0x988b30a1ad68b95317628695850d1710e27450c6b3cc638b38b32ac4ad110a11662648e93f25656ce30a585f13f1ac53d671668b87ba5e2844f9212b631d2509f2561ac79a6e3068d84bd3d2423cc4b8f723c0f6478959062cc2650f0b34bc23ce342d4b2863ccb586112e28c3d96711262c2794126627e9c89ca9e16a4bc8f15f2726742d91124628c4392f17c474a0a362ce13d0b05f2b6958b395927a53c439410ca2ce359432664ac1d89292e5d85a96b13d4cc95a1e0831ac7187991e2568783514659c99090a7e274af92b0be4bc4489908f18c106a986321c1ac4b0760b5a7e9495f2463ccbb236538478830794442c830a421064b9231a507)
(k 9 26 0x10f047946888e324242c548479ee3ec8b8a110b2564744450f27224a77888a2e51448c478fb0ea45c4e90b2564c9662ce23cab09d88f26a514b32460d6428879f613223cab136132959470409664451d2425389c8831461ec8594717a4ac8ba3610f3445089915629cf308f1f642c958791063cc58a0e3ec8194726a514a791d4bc9b92522e27626cf30479e67b84da5638c23c54a0e0f62843c89b8ce344429232244793e104a994522e1e44089d0ca224358e320e20c8892b42c21c83a360ce1e64289791e13a88898a461e64ac2b92341c4c51b12f08f21c7bace11e9083396253844842842a225388891e5581ec8f20e20c3a8889e62048591713a1e44754b2562ac9908f08f28e4bd0b1363eca32d4514478d110e6345593508397a8e92b28e0f32f4948e31568b855a2227c508a725c25491840ca70a1a8a4fc53d2941c2150f3cc21c572a64c49292b1c62cc32a71a2220e3cd1b0951428589f9061e658cbc875112484928e32362cc419de13d214ab05f1c6254408ed2222cc25c831ec1023ecf327cbb08d93118543c9091e2624d8970f20c65384852522e4f84785e9368881848f107224a30a747427cd106b28445c8190f3161ac4448193621ead96b14e23c43cfb1462968d90b2cc25e8191d2acc7))
(br 99
(br 141
(k 7 17 0x872964ec9f881a3e1c6888b713142c52d4516740442ca595f222969170a31f6738a7080a063ec45c59a96296264e723c53c48d3128e66cad8e71da4d49490b25a978c192f2467789685ba821414b4c491d28c819292c24e507)
(br 177
(k 8 22 0x444e723e18c4f9671561669193d4bc3c95b14248c7690123a4d49884ca7a47c4f459a72818888e743c4bca19de08527a4ec8b99714e56d251de9084d8d113e18c918a11764cd0b0429390d62b28ba4a2062e9f603d93629c718d648c29c949212a657c8f9232163ec7184b97a3c84281307e1d4949392764b4858e317438c4b1a22465083c932839073eca190f28e45cab91110e47ca989e9211396142a91124a27c26c83a8630a8ba063bc40c40c8739c43c77a6620e85817c871ce718558969f6494a1a961f6154b318b1474949e90113e43c859331390a126d0724225a2e8bc842a7a8e81d8e71de9aa5e56892897a2e22468883a964dc4d8ed1322ccaf89f24243c4cce70e748c318ab2dc2b425ac28812be8394316e2644ed1d22220e4d87716613e738179c60c239c475012424c47690b11d4949a96b4bc494ab0fb12f26c3f0e73bca3)
(k 9 30 0x27ccd8bb45c3b89b2462228e95f26e1364f83c90e52c495216648f8718b31764dd0b11d1762b4274449412628b89f23e738889692b2504b085d24642c1e4992ae5148f921404478ab04ea0642c688ad13e23c2750128c0ad2c2495991763c82645993a8894511e18828c91889142504688ed26e2f43f94f2222ac4f8ad664478aa08891738c5d856a16164768f247c4f96e03ca0623c9b0ad1325985996e5850f08513a32442ca30ba2865694f24647c2a90121e55cfb0888bb1a23b4519212824749e9292b6cc9451562b47d9de0d62462ec47490a063c9410a32dc9d84eb560f2474949c613a8594502653d282cc8d123a80a0e4e43061768e9c6564b595f0ee59ca589b15941c3ed732421f645d231174ec48c9f0bb21c1991f10742c888ab1113bd3f11f1230991da23c8094629c264d113a1e450a0e4c43ed0f1ce2b2218739661593ed170a33bc2cc5d91711e52c98851a164dd11077a46a9877956022a5e42c83a4a4a442cfb14e1de3452316e15a11e4bc9da7a4751738d2d)))
(br 93
(br 79
(k 6 24 0xf329e41c538d617c8f88916642c7789b0360dc4a84316e24a588332042e93904a9e68887d9da1f62b8a8a062a2738a3)
(k 9 31 0x4843bc3bcad23a10cb59531664ec959432664b5172522522e855a461ce494959431062c45988746c46d1f0a2a368088d8779568880fd112464bcb712f16e8784093124217c9f89b23e5442d28f8ef2ac53c988ad4444449096e0ca53d6121e22e50c2cc548a11362c53123e948102a28ce1549693f15a10e1dc9087f2c6c591f2667d8a893f26626c8e8670951f655856a3e2cd0112f29e8d9e613d2662528b9111334945a8873cc7389ea620af8f24b4919e6a28888892ce4f51f1172b439d1b1451ce59c8f95340c46d010a71213bc819232ac5b8f607f1de7394323e21c9193b11f3cc9585f27a4043cc919011de4849995f3ecb087396e1564b92928c20c508a7a3626c20cb70e740421d0f07791b214a70b71945987d9464a45712515654c888a320647c958b710685858d0b0948650fb5853f14e28a13629c4aac22857b07d9023b840abe47c879e603eca1aba3c959584a290127225e2e8b112a444a093d61c47c31aa210eb38409293bc2052b0a11de9d85194f16e18ca093b0631e67791f4cc29c4a428a3cac27994f0aa2dc878a1aa259d230ad14e244808a12224952d043a164184390b27654457101097545030a746d0711123a5b88324a444a089f95a48c988c59f62c4448b313f25408a5bb4215c0d83f90e0dc96a2e46c2f8978569e640cb38798ee2224287b10610e91843a762850714f4cc25e404b70b72c4b508720e1e60774bd0707f45c2f82c8854440fb4bc632b44bc8088359c7913d26a444950918a120e3ed2f0ba20c23a5a1569f84bc8b88903e20c9f8f307e3c8508fe21cb70ad10a41c0f9472761ec9188316e8d94e16e5187985896e8f810a9f89508e8b8b1a224b45880bd1128c2223f95a1661fc8711d0870fd4f11117c4bcb72a225e8d91f39c5642623c873a5e3d91f0a12c447cad09759c25d3d05d0644944490a0c25182e96a146558b33bce3))
(br 104
(k 9 29 0x2528b93311a2245a91f11b1dd6f204b308150c518a789f2748f84188d9668892905196e9b83595615f29e5cc9b8ad17a7ba7a1ee978950831663dc873cc1222dc1584f12a1ac4ea2e59c9b91f2b61661acb395b26e47caf8fe28c8891e4ec13e7992f23a4449da462368188f8f72a253c9b88f2024bc9705b9664449b0670fe1665184290625c4f80d68b9112cc9d0972b445cbd0ab2964dca291e1014ad5b117256445431112c44ac9b27623a3dc588a32222d50310346c1368189f276919ce15b13153cb70f34accd95f24616e9b89595626a8085ba3e40d0b0928f728a58c9c92d3cc9ba0e2a62621369b91f27a4bcf312a4ac81a1e07f06716e1ee3f9e613c9fa2e22e8e9790334bc9b8872b626c8f858a224ec5a5030b62748790712a25ca70799660911fc5d13a1ac588599464fc4bd1b28641cfb0f33bc2344dca70b33dca589b0a746c3dd231f617a8891f0b31324e85a9de2c41667389e9254747d8ab0be47c4b4ef28c29c5192e08728c41825a965141f9232b646c31a0e10e858ad9372462d44386b0811068d92b12e26c8f83cc8742c5148ea962c42164485923e4f49889b1663dc419461464bc4287f11e8885190122e41d2d2dce3)
(k 9 37 0x79956178fe598990c6428750f21944489510e1213cc4a88742c548910538fe6481127994e5a85727e0ab11b45cbd39c27280880a368f8598ab4444448b88911a16c5488521618c5f21e1ce23643cb30b650c7b8599174cc3cd0b0e715c7685993247843c8f1ce1942ccb521615c359f607f2f48d8928f710e1ee39c43a2e23c9982f1122b45490b0f22425b86509e16cf31173b429d1114b2645889096a43c830f72021fc9e92d1334747688596a254538a11624443cd0f1521e439cfb26c28614e958858e719259c4c91d5149b97a3ec5892e08e8b311d1fca88791521565691b39cbd13217c3b91f0c929c3ccb121e54c4b8fb40c23c544be92528a5a4b08772568d87394122251c9593323a8b89b1122a41f62c24951b2cc3dd3d05e2243b8599364ac9999211e39d0f08f14546c7b96222243c798892d44b9de0991ce4f448895136184bd07f3bc7d85b9ee236978738ae25c8185f07d966478819da1ce5894621643d290479e628d0710227440c1fc5ba022224c450d3f1223bc9da2e2224794b1f60ee23c5b9ce2064449b11147c52c478fb27648c48a0e2022448192546c9684d9471414ac798ad1992b25b44884294e2acd094116a8098914140c9488daa218754453a3a47cf708716e41c5a8fb2c225e278819ce2023f873a62222778b091e5182b48191d11746cf722239c504a30a3494494970518c24d88888f47c2f50703c9464f44e93f2465148091726a2acfb1012222f44788e9121845084a962162a284396611e488978a11e64ec928912ac4bc4c4ad4fc3dc3da5a274a732428c8f8549011fc7d8b322e2542acc91624d481a167183cc8b92916e4acb320e2d4768e71022749f)))))
(br 157
(br 105
(k 9 33 0x8e93d1170574dc27cb3106254cb13a878439c612527c65a7212d2668b9232642ec92899242255030b325a5dc4f93128e22c4494f1964dc8f1470b54dc8b8bb42c2d48887913238c4394b12a4f4931170cb24a598f616632ca909b90f12a13ec497528a21c85996588888cb25c21c4ac972ac21c20d1109313e1044488329e4ac3c91743c4c8952f450c4dd0f13219c9290315642c3da3628c4bc09e658538ba8784988f13e8194b05d3ec23c7b0fb13323c4893112e47432952137072478d142c2749ba362069182f4198650b624c2b91238c888118b24741790e26e0ba9e8871c6474a58752644bc1322e8e623c9091b284aa9312be274a3aba4dc9a92327e5648e9752ce6044b8fb24a5141325389f40ca59212361ec4390b1e42f471946043a069782f8a113a4850f10f4dc1ed1b11629c40c4391e1c65845852f42c25e43c870ea2745390b26442ca308191b4bc858ae5989090b23a5598e24215929d3727a2545491b0fb23c5e8bb3cc11e2d4cb12627ca189712a29c42c8310f4ac9c84b8a72c49e890a0621e4dd1d12b2ac4f523031ca7262658b7a9e6bc6883f15217ca98832ce14e5a89f1628b84c8cb25a4a49189f14623ce310b2724b4948e321e5e9ee21e47429d331373cc908970b323c2a4c710f3ec2425388f1534f47187b08f2f49b89708723617c68921246638ab10f26e1749794b24246c4f8e317659a2224a7b82cd112c4ef)
(br 119
(k 9 30 0x1768ba3653820c7b15d3cd0f12d27c948931322149b88f15252c11b2eca721e32411b43cbb54c478878bb2b410487a6e4a445c5d9c639c43c9f2cc4e84f4bb10e39c8b0bb14e23cb1088a362ecb51255142ea9e96126253ca296725251cab85f13e27492a662361764a49992f10e23c9189d23624c5a94e2524dc4888711e5e94b41c3b4a29250ca4a49a92d0ae2a44e8e31164cc5da162ea45c8e89f2161762c50f13a52c9703392e46c53a7e266192879f605e90e8d95927a2644788b11b444ab11b21e8d9732ee59ca392525a39c4b5170a710a4093328224c29cf32ec8589f0a751427c5f11721c29d2913a2be9b8559f60ca58822cb323d210989567b82b48794e2444c8851261ee3994b22227c7d90b3442149191103d90a568a113a2344b88128e1cc22c2427d8e614f2e23d8fb0ce56ca29252cc2cc4b0a70fc4b8e71e44782867d90f2b4338d10ae26450839ab64fca289691e29e8d8879124381a453a222b68594524a2e819445a1623c878d62462ac9308b0f646caa92528a15a4f52d02b8ad2c65152160cb393f0ce5d8216478410ae88ab212e5653317526e5cc4b86b27a53c4e94527e29c54cab2363444488f126978a289914e216929c62464c4878971524a4484bb25a51492a3a2162ac9288f3dc48c548bb12e42ca59370f722c1cd0f41cc7)
(br 133
(k 9 25 0x8389b91e2a4b10f22149488b9662642b8ad10e09e4f88b9f611a5588796a2525d8234f751443d7f08312e2347d91f41c12e51d0f17641d11094a5a3dc478ab2362cca332c818bd052c4aa5a688611f6324a289722e264a793f2062ac5991f38c43c7b87ba6e4043cd0725608d3dc971f62522eca30a347c5849b89728a47c7b89d5642ccbd0f72ac9790319ca317cad26a4a4a293f2b256c9892105f0d64f84a42f4bc6888710728428ca1a3e24c5584f8ab11b12127c2452d23e568979371cc2ac4f83e15a878928ed22e43c9789f2ec3449332c57c3ecb0a1e5145594b1a255c2b52f26e324b30658f624c989372b61ac32d5512e2ac598879a25d44f8c928e27897897a5a3ecad896a2e23e3493f28a2644b9c61c655caf9451874dcb191b22e594ad88913e51d030aa94b2665149698f14224d0715523651498a5e5bc909471924fc878bd3dc3dc9b9070c22342d8971551660f9430693240e468a621eea388bb4a21c1a4fb23e1662b483a221f640c4988b1661747b8c951441d291031433ec65a4224225e98a1e2963dc4990f25a47c549071f64c8a123cc7)
(br 84
(k 8 27 0x20d071463cc9892b2ec38c8f1f643c4f47196627c4c89288191e14623c49a0e2069082589a262648489321f687841c612ec41d1d10311f41c738479c64c487a362ac1254f48d91e2748e9666381f69c98920e644149310370c4c70821742283d96617a4583090211223d610a311e4841492b1761144e88b49428c990e720c798ca11e2643240ad1721c38c632421468393f0fb43c2cc570874bc272639ce24c4f88b0992ac95901071a0e20e6392b21e27cbb1062f85d8b32c42ec838e31665a85e92e1c62cc2ece725423d3118e58cbc9672aa4a53d1173ec9a87d8ab25c31d1d28a22e9b8998fb27e28c9ba3e26e584f31434941ee5594540445c9f0b9a2e494969372523cce30a34ac9184988792e2ec648b113e8386393713e28c459012f22ecb18831172ac8909690f23c9508b91e2acb48a32028d87d8c72cccb)
(k 9 32 0x2a632c478fb13a3443ecb522e46c2ece30cb3dc29d0310f1c64b8a313d08f40c9692924614e8391d3025d44b4e310351457cb19033dc57d3923605f13e4a4a292511123cfb26e2148e9471264bc8d8bb1ee908a3883a364448e92f1962647b94624603d9f69092d1324dc4e88723a4bc91a1eb798e1962ec8d9372cc29c4f86394e1844e8d12962d4fb25648c418870cb18e599611322c50f0c728c574ab12e0c65d89ba3a56ca288f9c618e13e2a8a715938c798b128a2d49fa0615a2ece7063a1e8d8318b0a1e7b8a98e328a5844b8f714e264558cb4053507904a827a0e2de7192b0c64fca71393b4a085b56930e4f4a0a2e2421da439065d8508ed2723ccb108d8f32ec49a1e2361ce79873a0e24c8b0e728c29c5f0a71627b8539f614345c978539f64d48d8a31e60872c49b9612824449985694625d070ab28a80847d0726614e9f9172ec46c79858a524dd0f32c0be798e31062747b8a31f63249f0429964788b89c9332365142b8831026589d04e9c64790f15639c4f9a227e26a46ce311b43c46c8b13d41c38d2f11b23c20e46c7689d26656d031c649819cad2ac41c8192f1765189091b20e45ccb0ad22e4a4a285723a43c40c5594e7b89c853a4226e818659ee222d08891c60d65d47393f12627e71a3a15a0c212a362ea1768e8cb1542b42b50728c3ec7b95615613e658e30aa0d65d8911a228c5715d1611f6ba9422ea38c4390f126478718ab2742e28ba8ab684849c85f1a22844492929e52c21d0f3ec1467d93e4742792f28a2725d851a3621e4dcf709f40c7382b4fb27e2748f57cc72341f638c11e8892540c9c87da424dc27c8b10328c7b81890f48c43d1b0892363098e176798831372ccbd)))))
(br 142
(br 135
(k 9 33 0x14e4f58713d53c9693f28e3b4b71ee4bc8b96b15a1dc5e89ca661a28f8ad9de25c1de3996728e25c9b19202c4cb1ccf32a62344085a90a1e64c8ad28e2f45c4345171121dc5e8b593d13d32c56c5accb484f30b126c45d2f2dc41c25aa18f329c4491f0ee116598ed0d60a734d173362b48703c9e64b8908b73bc2dc9e8ef2ce4e429cd34cc162798bd1667b8c94dc0e63bcb31ec4dc6582f4b741cb38f726247c3b8ef29e4cc648970cb45c5705b9a626c3b91f10e33a0e69e9172427986515a25cbb0bb24c1de998689e632c9f0cb09715b2665447b8a12dc4f96f20e7991f0f620c4394313632449a9612127a2a6aa9a625c4f8ad1963bcab91f26212f5542153116e47c4c8ad94f26215a8b8854f42c4b510723e53c5a9373dc4dd21018d392dcb68b513216e568399764cc988ef2840ca688cb2cc9f9e61074dca896729e47c659312ae2b82dc7b9965449793123ea586897a948a18c694f1321a2838ef1366989323e918698a740c7383cd3715a54c4587734a2f45d8aaa0e63c4c56319209332c539ee0a12dc68a961eeb38988d10ee24c2ecf32cc544888f32044c5431071172ece705552134c8712d27e4cc9b93110e5a419cd31170f6b38bd1a22647b9de8d8498b189ea4654d070b726a908b32864c450c8d9333bc2cc7791b11b50ce713330232c12921092674b289926c1ce99ad20ce15a4d87923e4d44c8b19962a5031071a229c248a11324c44d9a61522625ac8b88729e3b44c9111a24a4252862ec266d29ce2fa8185981a4fc699354e419c2a4508a71a62d64d9814c4768ef11253c61465a42196aa890a0e2ca645110cb2443bd690b720e142659112043bc949d10e74c455449312444409691a68d90a22220eb78bb1962a48b8d10f74cc41d2f4b4c7)
(br 129
(br 99
(k 9 22 0x2b427ca715646ca5855a4209e27c25907296bf8a91430ea2425e8ab26c09b53d4321c0f62aca716421c558ee1a60fe738d61111a22ac278772424047b9330a1a7aa792320e4d8ada2e1655f021d1753c9a892a464444c9331ce59845c359672aa55c9889e18c9184fa861daa38a932c51814e999832d2514928266d29353125b498b329e8f255c6953915613210e598a1926136c18a19c62da4c4768d152c838a1a2e14e9a81849b2344cc4d97a28a09924a4c54f19ca994b24228cab5d445c5593532c0bab69a221c888791da3f88394f57c2f54510745c50c2cc9b26438c5390734245c2f050a7a3452509914e18d3503f03f154cb0ed27c34aa19a329614e5ea8eb18998992e2548928ed1072a45e846a2e13653853a6a22e13254966132719ee14e4c51b13d27250c4e4991431174f54523652c9089f1171a2988689da156d093505596929eb194526268488a4a17aa39a697827ca927258c2a58b14234456897868a720ee339332625549a91a156538790a94942a5070539562cc548991fc54d43135286718409692151f)
(k 9 32 0x1351522cc2344c44fc3f03f494c290108518c2354513626227827a2e7b9230a14acab0b541ccb021c1fa964395615ccb4bcf727e20c4d87b9624acad92312651ca1850a0e2a45fc839112d40b54ac83a8a3f84c9171666887b8a920e4b9a616626c34c539ee5e89788b9566489a81ac9b0ce444be8992ac4088d15228c649ce1963245e93e02f232a0ec4897a4a6a4aa8b30520829c89295f2244f8a110a24a559015148887395a28cbb0e710e51cc78932560cb21d3f11753c39d2314614e558539174bc29d0106994e7982accb17a7b89a8a72cd1b02f44bca741c34497176698ad15659c7b8a31921dd5301646895126a0c4459561dc1c94362c178b117a2a63f85520e27c59a3e0b61fc41822e46afa5a4972aa52c2ed1f1ee14329d5112628c3a83dd512ac3dc5386122228d350ab09f50c50cad0ea28ce707f156598990cb1561fcd106326a5a852ce71565ccb498726653ca994720e45c52cf72f415629d2f17a10a3f8b312e5a4ad94b09751c95853a361969f89322222e4c87b93e6983b8bd1462ec3dce71921466895312e236286978d114e4393326ce3))
(br 131
(br 123
(k 7 24 0x5baa638cd090128434c7b12e27c4989b1222a45185197a14e9082526996e38cf312517a2243b86994e3bc4989f1462b4b3a562de53c4c8972964e420aa2142588a88e30ce4dc20cf325652c548931122524d9230f31fc5187712e14e4f8ef2d44a51f04f0994bc29c4d96a04f252798a92dc1374bd554acb384bce347c52cc7071a7ea39961453bcb68b10e6544418e31968d86392b3b42f4c9)
(k 9 27 0xa18278ac9762f239897a22344e315925e694b2a6e2dea285551140438d6712328634c5a94622238c80863a864dc2dcd352c34c978c79763bcaf95914659d510990733442c4a12fe185291371126249488118e5485d93f0b103d9626893d50c38c9f2ae145136358e352c34cc715310626c638ed444514e711732c34ca18672522d4a88731c610ea799d1649781ccd304fb02588718d639c4fcf31922ec45cc715316e9792927a0c716aa98cb14f38cad9431324a59128438c50cbb59c0fe4bce317632c798ed28c2ec1529798e1da28c8b12f34d234e42a2a29114ac17a6986389c9a6978750279a68b89b9162d632ca38ad4fc4bd6f0b74a422c59ccb4ac9e9a659cac96d38e554a897527e25c4989b22216ea592b15a55c7f0a294b16a9192b27c2ecef12339c27e22c5387b25e698ad2ae27c778e704090a48c2f2a1b124e4889761124e45692d08e44450ade28a5e9e60d329c2dcb52de52c165110b74acab92f18e1dc448699361369189319221456aa630e32ca34842842ec1cc5d9425b45493917a9081de909a63445ea861644fd4b0589de458658ce2aa24c5e8a11dc1174853f296c184dd172967184d8b71c63f834cb70ea1ccbb8bd25260c4849499d25a40517136252718d617628abc8bd122344e70930930909ce3f871a9e0c27797616ea597f2a6b3826ca70f254c9289917645c718d31a259cc70e72a216e688c919634c639468d82ece30a33cc9e8738bb1fcb695f15205ba5a63a4625c4a48d25654d1f))
(br 128
(k 8 25 0x5b9c625a568bd13225e6888b0770719ce979461c6a58c906b071a469798e16e428998969e64f850d334dc2667994b4ac2a68f94b1664b55708513739d2107196e6587389e9c614338d2f0f355ca594f10e27e658992da2a4b2a2e13222e9795b2aa51c4cce718e4dc4bd2b29e4b54502dcf34cc4188b0f334421c5585d9e673852ce72cc39c9e92f4ac38ccb4442cc5d9231fc05e89e4dc9f9c645c688c72dcb68b6a9625e518a90a757d1b12d0733cc8d8a7266514c0806aa229c999451c69785ea2e1e64bc7f11627cc492b23e4fca890a1e625e4d95152c26406138d55214ac96a16f2653513725c1326395225e4d42789f11629caf8ba2fa4f44488316a53c958651e6ab88d0bd2be45cc915b099a7a5597d28e62456cc492d38c61c7153352c25e6395a3122644194716e38c7999322e2a54f17329e95853ca886712222c4199311752c4f14651c46a360852ad1f32cf7)
(k 9 27 0x6991b2c621c4b8b50fe9794528e20ca5897a4a16d4bd2b12518e2969589c94b4f43ba9e09c92f32d3d4fc7387393e59c4aca797624a2b49985b92f139495b319659c469a52b626256d972da10e8d8a7a5625e969c62c61c6979532f627cad88da5659c9995f12e52c90a6e27e18e3dd392961c6929570cb2ccad9530b74ac1ee46ada39d1f0910999961ee8d89f17634d311314944088d9124dc4c9520cb27a1cc94afa58cb993728e56cb38b10ba90e4c43c93f2ca514d099916220c4b8a953c39d1f2ae57c9781a2cea5e23e9e9292722c48da6652c90a860d632c9997512158c7183fa7e196318b525a46ca58d116217629c970a7236598659520ab0bc1f9ee14e2ec7b85923e2be598551a238cbd0a1097272588ab1572629e94b28a1764089ea421422cc438fe46c1fca589734453c57d1f3dcb703447f29e46cc08bb13732ca70cb25c26e3fa56236418418a12629f89493e699e60b32365d8891a21633445596925aba937099b3a6448511b21c5e8999321a256859a7a10a34d2124a24a7b8a29927782ac4ccbb1968f94b2464b48d8b31a60a790a1468f8832dc3189f11a26ca88b11963242dcbb25a272698a588da5e47c4f92d14e638a391671899a4216e46cb7a7e0e31063b49789b1a629d3325c2ea8f9352a226ca392327e4b4658d30fe46c66d2f1922ed2b05698e38c4394316e3cc4842ed1b26e5389b9da16e92899038c6b1465b8639360d69587524620c1fca70ba21cd105594e1a25451b2d42466389b2cce712d0792422f28d81aa6e21d55146264359251214d448d3d0c755c53d511231e62653f11b1642ea4b4ac8c710e6356f3442ec5ba8634a1a29a890aaa4f49295a19207b46cbb2464f48311b1762dc639572463ccb305da424c4d2853d1b116324988b55546992521468ade246b18d31da5b4559571763cc46d3f2ea5acb495128e5ec4f8b5256644929596044b91f3bd11)))))
(br 162
(br 139
(br 167
(k 9 35 0x594c57d1126a4779ee6ac9498d256614ae898b023bccc9671124287790e39c838b39f62549b95f2460d31ee2a5a12ca4c52d1022444c4b112d10ab489691b2062545898126268896a965c49e9011b505399650c3248095b32631cab1f62ae4f96f11b2a47388d8979e63ec738a957d3112f2be50c4f9852dc2547b9de12e39c790b721c5885f5034f48388d8a09f64f44c5654b42e2988b12da6f4809b53529f8b5941302958b692b52c4b49e89548c236978c99654b56907da823cc598a1246604b4932ba857d3112b3dc919072d24dd6105a8c90e727c225411de4f43ec5c4cb40463d615d45d92948440cba8908b496e34c484ef28e21625e9b97d4c446d43684b38891a23561ab764698b30520e97f0aa34420969262a08d5859d4158c50cf32427b8909032a42d259ac21ee6aca0a524f52502accb0f32cc16ca593d14b3cc459412dc50d2b3dc4f8a926e41c41cbb14b35655c598f31567d8b48ab3564dca993d2ae27a7d9c60d13cce716325638d7b063abe36a548cb12a086718b111651c2a8719ee234ce98527a27a57cd0ae21f69889ea6e2bea0a06176196838ab0cb29c7b8a18e31f62843dccb31c2a4991ce2863dcba8cb3cd6d040c5f252504b49371c66581ccf72dc32c650f74ac5d8495032563387193e25e4a91b1371967985a9f61424f5070f726416e7b906129284b69612e23dc3dd4310320e52d3d13d5a44f8689e631e958b49c620698883a6e11aa089e2524f4b89372c21427192107b4c44f44725626e798639ee20ea59410bb3ec27c54cb72cc7f34d39)
(br 177
(k 9 25 0xfe7b9324ac998955fcb792116f42d434e49926262c8090b2424b499a5e1dc159a61dc8088b1061a64f8932da2ac858be2c252c4c9f63245888197625e5488d03d9431921dcc792b10621450ce31fc85a3607b31c10e688992cc468a90d32f4588c92161f6558bb1434bc4b89f0eeaf84c9412464b4648fb2421dc8596d26e2c4494c720219d3f1852c238c599de2721329786719225ca08ab12a5bc548b12424b42f8ef27e4044f84298e2cce7056490afe34cb794331e25225a53a5e2069f9760fb5b4bd94321624442d2f1a66385092928271859d392be5d4b0937296808539a206b1ce5044997638c3d8339a652cb50d324a38c6896225a214ef04a9a631c9941c2b64e4b684e4bb50d21121584b88ab12516a698b0a6e162338b09020bb494851222728084947f1523bcbd0f712f2ed3115b1c61f6af90712e4fc57cab1392342d4e70973bcd10bd1a64c9e61c631c96830ece93741ca58ab316694809254bcaf9230b33cc4954312d42c58492a7e1e638d3113112f4ccef0a99a64bc988e312f2ac9992334a1a6bd9652ae29cad90b1e62624e5430e331c20d0113157cf70731a257ca39292024e42f8b318e22c3f8f346c1de3cd251ee5c42c9a91664dc27cc70ee40498961484b7)
(br 67
(k 9 30 0xc94fc57d370f64b4a08e316225ab392f0485a15d56d0d32cece89f9372140cacea523442eab8847ac255c509652b25a49492f1222c468a7a1e64c850cab95b1925653d2425848591b1de504ce89f3dc51c9ea0617627a2241089f1432ec5588d32c484b717538c2ed0715f46c485371a2264ce8b085ba6ea0a0220e1a640c50c6598e39d5f044a0e3ecbb1c66bc50c3f8d32641fca9ade20641d8f1e60772a48391e0f334c5d4e32dc4a4b08909a640c799232de2c4f715f17b4f48396f2ae20ea98f74bc11a458bf9a631c479750ee3dcb393e9c8538d33cc4f92f28258420479a0e286718b12ec1226990a3dc4c89714320c50cd114332434cbd08942c2ec7715609f2d4649421a65486590b23c324799de2863bc5088311e324e70a90bb32c478d131c56c57d431c64dc285072ce42c978ef2dc5fc7d8c72de4bce38149761dc718d591e26438cb7152324738ef1e6132859660890d64fcd30d11fc2cc688f61dc32c429c639c51c8da1619627c83059286978718912168388395213957c9f90725e5b87b9de09f34c688cb2de1dc598ef2c2196419e610a32cc90831a20fe9c8e718e4c8a38f71de5849f88313e32431cd120647b161f632c6887720e14e738e317a504b08c70bb2a43ccab09f3bc3bc689661072ed0b5dd25)
(br 57
(br 197
(k 8 22 0x4e4d35bcbd95321632cab86990b4b4272b7a0e25a27c4b8e71ee2753310b2da34c9e9531f64cc3450713232cc7b3e1a68184689f4841e6478819962746999f0fe5485ba363563cc2350750c22d2134d3718e48ca711a1dc1a6799371fc27a5389616e34c63c7f20c4886993e1ee2149d0cb1952062648d95334cb30f342c27c34c3c98e7d87d8f32362748f068a4a7381dccb18e2ccc90698fe2dc73976af8638638e32cc5d89b95f29c0f2af96a16638cbd08d46c2f45d9ce33a57cab98f2a64ac9696e1121668d9522752f106908fb25a3244b57b1ce5bc39c9513e38c585332ea25c5848d97a344a589095616e7b86496610a3ccd30c923cef)
(k 9 30 0x2965b853ab64dc8f20641c958fb10739c5d8858f327c3ccd32860cb3cc5e8599ce1668189f05b8fe5d83f98e20e59cd30f2079a863f9673dca196e3cc968b50ee48c818a90cb18c4587f11e63c8388098e2444f89d0c73243ccfb15618e9b87b8fb1e6698639ce2fabe139256b08b3a024944dd0310350c948a0a5a2ceab8999034f42c26591b2ae57d3116133a7989e94320e132ce98f2ae5856d4bc4844acba90a38c598bd10611b2ec9596e25e9988d8ce33a9685b9a22c248479a0e12d19c950b73dc3248f3bc4841e66585b9a63443088d1521e626ea19011923f87b8ee0fe858559ce14e7d83dd3919634c3c90b2e2324c70e71e68389e8f32ed5f1c64ac29c3c8e32561e67b8d10d62c42027b93729642c838c72dc3449527c0774944a8b127c9691b196ce83cc2f8cb20eafb1e26e1ee38d610ce2c27988933a2be65c4f92b176a1838ccb20639c598ae2c250c63a0e12b41c6488d8912024b46493911a659250fe5085d8cb156216638719664947b17520e5b8b0a669789097b27a48c9b8d12962cc4f94317a2443ccc908d9e6998f71314ac1ec5ba5a1e659d073bc2d442c7996e2f4488d30d334442ca112f4ac32c951012561dcb78e33dc4e4488f363c32c3c89d2524b4338e31a6b3932cf8b68638bb1a64f8ab16632c2cc659520be29c23c6308f3ec5e89f1432cc1ac7f0f339c32cab07f2ed5f0cb18e2ed0b07f0952a4858d32564c82ccb691ec78538cb1924ac498e31761ee59a3611b34c818fb2023249988d15242c4b8659ee27a63890a869787d83ccb0a42428429a62f47b92d0c923c3dcd13bd77))
(br 47
(k 9 24 0x3194e2fe57c998771f62a44f84298e598d30e31a683846cd31164844189711e18c598f72d43ccab0f713d38c990a716634c548a193e1f62d90716a42c27c4ba5615231c5990b4041ac41956658538ab39c2d438ccb11246c50c591c66584fa0251c598a111b59c32d0726e1fcb709f4e41fc6599220622c990b31ab2cc81a86af8fb28e3249f90714225c2849f1a622cc70cb16e38c4192b2ac324950a916e3b85b8b39964dc285071a612e9589315652c1fd0317f3cc34d6d09f0e33dc4b8c723431cfb12a6885c49895726ebe88b15651c958c0a363ec2dd0109f1e6909691752363dd3911b16ed283cd431222dc598771a24fc4f96b20e1e69987d94320e8094757c11a719924b4a70c918e73b3e1a612e7992b16e51c559de0c740c23ce31924dc958f30c72ac41c81a1625432cb10b52424cc9b92b2724b4588d14bc18e718fe0b714e658f346c1c6638539e642c4f9660cb2dc27cb32d625cbd92b07f48c7986385999627c91abe4846489315f286589030b342c2dd2d0d12d4f704694e18e2cc4a87712e548791e642c32cab16a344fb04087b1062864f8a5a567b8a19c62a47d879a6e2568584892e2628185889c9ee2553310b63c61c32a0e1068d83ccb70b73dca188112a4844587b0ae2ac498970f731c7f09f2b29f9a616231ce707b10a3445b9473bd8b)
(k 9 22 0x1370949160f34e4d313a4cc9685ba7e19683847ac22c25f494a4a9e90b081a7a4b43b88d19232c6390b2be52c598f212952c9f054d032ae9e9411574c44c92916e27a999612729789794b3bc296638bb20e56c9293710622c5e9431a62dd1b0f30ca176b0863a1661432c8926e18e2c25d8e741c584599de20e6987690b13e51c478e716631c32cc91475849ea4a0fb31c29cf30f334d394842dc6988f18e2cc9793f3362624f84f4b74044950b29617a77885842a62a3846d3132450c214cb16652c97a72166958469ce26250c7989f48c969ee18e10b31ccb13e10a7b85496211a688b50c72f421465976176778818fe106af84b9a61a63bc5d87746c32c3ccef1a6838838638ef2144a9ce3dcbd286778e3206648572563ec3c86713e16c3b84f97639c549331a611e658c72cc34c8090712e39c99053885a6697879894a5e9f89d1163bc4f52d0c71523bc5da361de344bd0970f31de124408c90aa27429cc7214418d311e9089786993d4dc9595b19650c4bd3f0c723c738ce18e27227cd352c32c4f8971a63bc3288917a20c790d31562d4990cb05e94ea195b0c920c50c8f21625e9589f0e33bcf7099106494778f311e1dcb312d77))))))
(br 133
(k 9 32 0xbb32ca18929c655c5b98e18e2f82ecc751c18c558cb4dc206928951624848f0cb4cc5a8830638e32668da0212540c8092e25e9489492153c2ec419a6236798819311661dc9a9012523cc7192d27c2c494a5616e4584853f10e4dc999293ec554a39a658c5e88f0bb2dd252b624a4b8c72ae24216e79a9624c31ce316f54c48523063aeaa187d8929a6a78658bb1245e53712f4ac4ac174a790e2f49789128238c639511424dd3f08f29e9983567d92d11e555892a2504e2a522ce56494951302ce89086590223c484c733a2445092b1a654431e90a5238c8509088b2ec9f92313a2549b94b11e0c66384596e24a6987991a544958928799f659cba89528e4aca59a111e19c611c659476941584484928bd0c64a44585d85f31c4853f46c21c718999e680a0e25e24258c25c3d8c624ca984ba660ba5895907b2545e83b8233ccbb0bb2cc0ae429333ec3cc2251b1566488711e1922365e88d95612243892976236b18b1a8617a8384396e2429498e28e2422dcbb0b73cc9192b26a41c4796a116324428b525227c958971e62ace33bc202244c71f61fca78b51562dc34ce327e25c8193514b20c79929256254990f30929e620c8f0b316e2f89b9472961cc5593512648c98ade1564883ba56132b182ac5994332ccb858a0e4c4b1855a5619c2565e96e97879b2a10e0965b9a624a16634c958932ca2adab0c0a5623d291e62569a8a192917a90a9e16e2248388f28e544a092912232a2ac5e8b334c7f107256a984d8b727c262658989da4a48d0b72c6262a398e09f2f4558b33bc50445937324f7)
(br 131
(br 128
(k 5 18 0x12f16a51c4791b484b289926e2b29f94127a54c688e72664b4958e3)
(br 144
(k 9 29 0x5b92907d83d94e5d94b272cf97b2a26345496329629c819169193f0792d44e4872a61232ec94a5e51c0fe1023c86525e2be4d83c9121163982ea5a5d89d06252cf30fb25431c8f1292a221c799261e64bcae89316a51cc394f10e4dca589f28248cef25611b2ec8306b18e7b89496229646c4dcf305929ea387b0259e65e9410a74bc08e5ba461062ec0c4f34e426c3d9f606254c918bb14e4980f6418f30d64bc7788f1f6108e7a721fc5e81121c1f63d8b51672dc4e49b8ae208c489c8829485a85b976204a105b9e6958284b72c4639a614f4a49b9031e659c498798e61424389c96216e3085d8b118c40c6b2f21232ddb70f31a6d385394f12e7d85b8408b12521d843ab224c399412341e69f9372460799a62dcbb34e4a52f12916e5a92b06b2c44d8ca13e4bc9f94f31c4e49f85b8732ce34d4f1263ec95a3612e4bca79292a4cb09197a1644396f2a21ccbc893045af25449f8a92721472ecb713a20cf3049254ba8b114223ce7)
(k 9 26 0x91891abe438b107f48c7da522beb09590cb3cc4a49f0992369588da6e4fc48d030ef16250d331614bc5d4afb4212357c91048a465d81a291a7258446c873424fc3c92f0d623c54d591f65e83c9232042364399513231c2e94b0ef3dc3588f13957cb3a82282684b088f2563bc9f8d113a4dc538c71293dd6d18f18e9e88d94b4b448d7911b25250431d4b27a2be9784bccb3dc2b24f45099629c4787f13e3ec830bd6842044186119623c9c8a140ca981646138c25e5492213f2dc408bb3cc4fc26cf71c6312798b0af6196b38549f623c3ec7f14254cb504f8a132c7194f2a64fc948bcace23c3f962162504e701fca393f1324dd5530a31c4dc8f1614cc8d8aca5a4bcb72ce284819a22965649487988351c3c92f0bd19c548911962526381a91b2ec1a2328791425885d8f729e9181ee68891554c28bb20646c968791622842c5330915e466d3f12c2ec2dc8311e53c4d8a919631c274b5162b3828eaf8f321cfb27a6985e8439e62c42f49b1522365a86894259cbc89198e27a5d9de92846cbb2b24fc7b84904a89948c2e8919121fc479a6604ba885091a526889720658551)))
(k 9 39 0xc62cc5d8c74bca395b0f354c9c94b1162e2091a42638639ce1cc5a94702149b39ca396729e4cc3282152f3bc25e779125b4598832ec3bd350ab25e60c4d86b2ca4cca390110624c5a8f31ec4c8e31a2246658718e752c2f45d8ab254fb02f52127e176494478873bc4c9371213244e4c72027d8d108f32ca7057c9b4bc799510c760402d4711a7ba3627c202429350ce25c4f9252463bc598cb4ac5886585594e264af98e5acae811e55a022a54f2a218e64a5e1227688daa620c4c547116132498b11e62425a829d2f50c0c25a8ab17c1015049888f26a264c711620ca18b116a3f93d14315256cbd93d13254d2505398e594a393d106164a89312f49987b97127a51c5885929e29c9093517a4c4419511e69185b4c714e5ec928832863cca89a21061367992e29e26ca18b314e24c5598b26617cbb14713253c9e9252964c49997b26a50cfb12f0c93cc919474ac32c4852513a5449a8919f62a4458b116a1dc5992b1e64f84bc8720250c928fb1067193f0ab1e614f2146494e38c9993f0b509b2a25d9431568d8484bb2a41fc4a8a11742ed350494f326cb30ab17653c4f96528e5649185920228458935166958af8ab1625d44f8e318e4685384da462acd112115229c8091e1562be53cc7264e740c1025a92b27232c5988d86591b4e45e88b1263ec4b89791e236a389f28613e2a47da4212f2d26589ba36242478bd1f659865a5617a7989088f2d49fa060b53cc832660bf98e9c9351962a44994327e3ec7182f11e4cc798b512e20c9692b2643ccb10f32ecd31211de4ac799394a44bc25e5a92b1c64fc9996532a0c2a0981143264a9854d39344969ee4d44b897a6e5647993d1ce2ecb7))))
(br 77
(br 135
(k 7 20 0x631232063ecc71ce34c18ccb0fb04598e8894725e3a84e9e60f731ca70b74dc2b51b15d15f4bd2912313a1a63ed11216564b58889e61e6be87bac22a28d89ea522556502790a40c7d9391a62ec7391b2d45c53d1f6af92b28e1a29789310618e9485b9764ccb58af863a165c4cb0c72369c90311b39c16332d2934c0ac99a6e15232c23d5912679aaa11b4844a8f30e61ce5696511e4a4bd)
(k 9 31 0xe75bc8195155440d250f318c20d5d2b232c46cab26618e544698ab2ba918b6a8e0e724681aca2664b8a1863a464f8b6a023cc928b129618cfb0f628c568d115651c4e88f12e27c999231552964049798e34c6595d57c40d2b0a31ce5b8638a0a0250cb08ad24a51c7995d12b34c689ee24613340cb58d31966393f1214ac719612ca3bd3d08d9ce2dc6594713e4fc9c8f74b42be3cc308d31ce968b10fe53c4a8738f329650c658c720224c24c6346c9f846ce71c616e798ef2b252d3713915313a32c731a6958778baabe9786389689525e8d956272194bd1230fb27c688d309e25cb38bb29e4fc9e91b12a2c4958cb17a3cd3312f1564dc9989f29e564738791062545893f1e681a220e750c8d88892113a25caeade59431d4f1434dc0ef4bcc726e5bcb313910655881af654439d0105d8c746ca895d12eaf881a8e15546d3f05051b39d2d0c74cc1f66393e2369582ccef0b339c4f89d16a2846884a97613e718b115a2ac3ed212a22a281a460599a28192b1de4b4f70f732c39c8d8a39de4049988f0b33444b89f196798ea1433dc3dd370c21553dcb325653c9f8318a91564049589f4bc2b4d10d12dc4848188d0d64b43c92f13e1fc4a911256194a989d14646cf30b722c2ccef0b70a932cb11013065a82cc8b32446c9695127e13ea588f116344648a913740c4a97a18e32ca38bd2a653c2149f16e2367997611128e60c5688f0d61fc9b93f1566392b3ec4046495128e4b4588ad19653c9f8f30f32dc5589713e20ce342c18e282126a59333dcb287b91b6044bd8d2da1a2a885ba7e858ed27a29d29))
(br 167
(k 9 42 0x10316b2b65943dc56c859ee3069c8fb5f43c83c93e28634daf13a4f5752de2c55d2ae0f713d40cb794727e5ad755cc2b25957320665c85b3a2facd85496a39c9b94145c778baabe25eb09512964cc5448b90b2865845b96548c10a4f5654a49584e4d396f2a62f48596115a2ec738ef0f72dd5d0ea635210e71752dc2dd3916a7544a8ef4440cb50d652ae48c4a8bd2be52c979332424e42ad1127a4a48f9da2ca4e431d03242234a8a022a28d84e47989eb4616e4f86999639c8f8c9abe48447c90a0218e8888da8628256aea5452d03ccb71526ac4e96b236445652965849c92111a4f50f0bb15a12e1de29c792063ec738a92425e85e8e33442f45692a16e42cd30819c616e6991e15a6388799612f42c9ea5222243c7190b2c42348d95f152504a393714e324639712b254c9692123e24c809572725d4718e72067b82ec63a3613e6586591b19254cf70cb2b496901206216719391ce3a88785ea662c2418a72062ec2095f2b24e4214a9a3e4049e83ca222c424cad15922296842cf723eba8888fb216719e6aa821e949ee59c538fb246564a593d0f3444444b51112c2af8b595947c4a92f2424044857510b1e65586392115234c34c638e72ac5d8658ae27432cb50e3175034d40ef2cc5894325222cb787ba362b432d630f202fe799a2598973dd4b2422f41167b96e32446cbb0ef54c5fc9f42c9191f1c629c5ecc71ce2361ee51dab13a324b792d2ae4fcbd88b0a734c32c6992e0a76ac799760a734d530f715c3445503f8f213cc713e1534b48d96e39c54c8d842b565f4ef085a06206d08b2a361e6969571763bc46c3dcd32161dc798bb1debe92910b50440d2f1cebfa2e12118e8188595a2dc9f9292be9a85b87f0bd1433cd3344525)
(br 177
(br 57
(k 8 23 0x8516e2c47b88d19216e658fb1ce43c8d96e21e7388b9621de719392421c634c50a5e2ac4b4a30a321e4bc4aa161a645cf716f1e6658658e340438c518ad21e42c558cb3242b0b714e1ee65b1e16e8f8bb1111761567d8b311129c7189f0ea4a44b90122e2b4818f70e743c6983a996418468611de444538cb1f6638b98e71ee31c518cb0d134c4942f1173bc8589293e18e9788d92d4ac9e90f0ef05b8ca798bb25e1e69e92b1371567d90b0ef34c5559128632c4b48598e2ba644d28bd0ba254588b53526050f0c9274504aeb3249511087a163dc8b8f323622e5b8ba9662f2808858b74b4ad57c54c8b8a316a5bc57cfb11739c45ca90b74042728f97a5ec2f494aa20ad31c6305f1f68585b88598e2d44e8a927c29cc911715f39cb289f2165d855d1738c42c598b717545c8793d3bd33)
(br 47
(k 9 26 0x94848a364e42b49c95621e2dc9ca22176428819c64b43ec458bb3cc3dd650f745c2acb5085a52176798659a639c42cfb0762367180b51b0561984bd292d446d01085a4a2868d92f21e484b6871a5a504d2a2e1761ee949da22e38c8d8cb2ce4f4518f731c3cc9504bce345d030539a231c948d316e9b842cc72222444a86b07b39c8b8b711a558b2ae2c58688d327438c42ca18b32824bd170b5a2e5b84f96a2365092b27a1c62ae8b8913442dc5c4c718c216799961924a8488690ae91a1046b12a5595d4847b9431c64aca585d07ba2e8d8a30f225415a85a6a10a199d30e32d4b88aaa224f5610c70c72b4344f316a2dc4a8ca16616615877275751290d12dc34cef23e1c646c5b90122240c3b97132c2dcab0ef2ec2ace720c31c9a8610fe42c688ef12a2eca881dcb31763bc1fc9a95610f1049f62c46cb107f1de5a85d9061624e8779923a85d8ad1e62d431cb713e2cc47ca71733dc3bd1717334c46d430f71a631d370f317673868888873a366390b13e3bcfb0c705698e428a91a625c32a1e10f31c2ad1f27e4bca18f34f442c5b8cb22e34d2b0c71a24acba88516a42c648a91062dc9d068a4a94abe0d34448d92b2162365d8929171da6888596e22e5688b9ce2e22ecf303d1e6718799961762cc718cb1d49488d87b8771222345698e1945d8b0ab225a718738e31de9e84893a1669b87b96a348698831114f4ab0d125533)
(br 37
(k 9 25 0x948c70b32dc778c90ea1dc968c89e625269856a6a129694cb0cb2d438d6510315a5e8538853bc8788224a4448596e0f63c83c85d2442dc94a7e14e4682092e1ee18e5b91124240c8593e14e43c4f87912e358638698ef0c65388d0ea0a84f9460ee2ed1f0bb18e1c65b91b0ee56840d831e64a4879960e31045e8719921246381d9a22c43c8a31fd8b0658ad07f29c318b68ee1943a8429de316458a3104ab10b1431e638c5b831a1624a32c7511b2ac410c74f49490112943ca10a72742dc65901216718fb1963dc3d87524624c4598e39c31c9f1de4443dca70ab08d2dd1b07b19429cb10a11961965b8799a639c2dc639661667785b8688fe718888fb27c344bd04298e2f4494e32224b45551b0c625c3d94e0d612e568ca2084f8429de23e5490b1dc2c46893a22e46c4e8ab24214e698cb0ef42c2b5d438c42cef22e2167b9231f640c5987ba5232c4450f11121e6985193a21e3ec909031de39c3292e41859a3648c6389715652c598670f64445889f25e3b9430e74ac698f721632c42c2ccf319634c7d9171ee25cd11171ce4e445ca59f642c2149f12e4a47b896a025689591f0ef48d3d0598d687abe27a13f4f42e9473ec7393713e22258846a4238c9292910f42c4f4ef12122242c79a2e1de8d84a4cb23621e809171da4e4779253dc2dc7990b28d33)
(br 17
(k 9 27 0x50dbb2e6157554e296d27242d6122e2aa9582ac4dd175749491b256252aab4a2aada8698c71944d46996a236b2863a5a23e4a4888a32420ecb28b525a1dc9c93e11b584889de2aa2d4518f316e55c9a8a8a364e4b288fa5a222779c616629c4a91b17a16e3b85a93e25c27cfb0b524a16a71a2e31c50c8593516a2a427c3d90a26868aa21560fc3b8f31660fe21a0618e1ec7391b16e3bc6585b8d645842cab2d634ca187b96e32c5b12f2163cca38ef18c10a2e8cb13e9b88ba5216e574798348654a44a48516a0923a8b297a45d0f4d4a093d13e4e42d94b14632c6994713d3dc46d5112e25e948698bb27232c5b89f25abf89caa61de1fc5195614b1245395728e4f43b9432a2878b58e34fc39c6588d96e27d370ad8b0d127418e0fe7194e3dc5493504b9c65b8931661c66988b8b73bc2b4778b71a6318778ea18e6588894623652c8189f1464fc658971a679852c6b22e39c7d9212364ac9195706b4f4968952824d43b8a32ac42c4e49f90b2428b855a5a39c38d111de1de31cbd12f0ab42c25ccb1a639d030e307f12e9784718b47c778492c22544f8650f71dc3c8673cc1fc2dcef1e629ca191723e4e465a360ad3ec658f72561dc598d316e3cc778c617a1de598cb1d4410d310b3449d5d445c0fe8b91146c809472961de9f855a161ce818f71a24a4698cb15d1263ec888a743c43c9713e1a64e9065651f296504a18cb0c70fc9194725e25ca888da0223e7b87b93a22239d3d25a4fc6988d9de2425bc7da561963dd0b1172224b4418f30ee2ec5b8b319639c7792b27c19cae8d31430854445486131cb595116a8787b90b16b43cd2a523063dc3dd1b25e9babe0c745c5387b2ca43c888910e32c4928aa8aa9de8d8ed1591c64949093e0ca9688d9260d13bc8309f16143d2912923e46c779460c628c7794327238ca892117a9e8428fb14e25c718f31524e8328bb25533)
(k 9 23 0x11b2822d49a8fb1592f48099d0ba4e42ad1109797634c6596d15a574558653cc4456508faba564b2a2e15627d2d11b3dc87a523bc46ce72021665acb2a2e1765a8428b712a1fc548972f42ccd306317a8188192d272a986886312e3bc648774dc16e2a44b9434a4cb06b31d291f63bc498f72a2404818d312e4fca9859a6e27c6387621eb885184453515234c4e4b70ee42c5183d9962083d92a55b161a234c9d06b1de14e7b8a912a1c6236978ef12d45c458561c64b8719461ee22e71a7e0e33dccb0f727c1111fcab34c0d65ea3e12f0fc29d1f1663bc4f98e2ce50c52cfb2563bc3cc9a90b38c4451f07f1a231c9c94323e8d85583f23e25ccb0b31de1fc6588894e284b71043440ad4b12e4eaea1de3ec3bcbb1a61ee47ce30e32742ec7794617a7385d8ef1d42dc7b9961de45c7d8a720652c648cb1ee5590623e27a889531de2369189f27e34c43d0b25621634c5b93a15a1ce8da6e4a44b48592327e5cc9b9561ce2368890f4bc52c859ee1a25cc858bb0ee54c6391f0d34dc31cfb2568babe13a3cc31cfb15347c6588b9c62229b84eaa24844f5010cb42caa876a5218e3dd2505ba3e8d83ec85a361e6879de2ad33)))))
(br 187
(br 47
(k 8 22 0x5d8ab1663bc969330b33444449714625a4f8888c62367b89b8f74044dc8d9614849484dc9489d29c718a92f63b49689f1de2acb2a2e1761c67796a2de39c9b8e313a4045596e25a2ec978c92421a27b9332063ec8ba16176216689371ce8788d888a1e26e5b8799ee2ec4b842a0629c55859a2e698598568aaa4a319471174e4ab85693e0b352d111171a22b83b8ce2dc3dcaa90f1f6948568b74f438caf85997622ce70ad2ac26651d0b17657cb890127240c918ab13e5198e22e0d23c89e9c63cc43d2917159c3cd4b2363b41e50311b2ac5b858a1621e15c4b855a0646c5ba5e2065185986891e38c808b508d0c65392b24a23681879a3e51c38cb73dccb)
(br 57
(k 9 24 0x43cf71163bc1562698e5443bcbd10f1e44e49790f46c25a5983e27429cb50ada1e6987392f5ac46c7b90f16a2747f0f720243c6393e0ae9ee8b95513d484574929674e45ec9eb1e2aaa8935045aa28587b9011cea585b9391e645d1105d11e28c5698f1969688b8718564ac8893eba8778e72e632d370e71ee8f8d110f0c728447cd10cb3ec7789f1462cc3f8638689de21e658ee1de5385392a2b88d9171e64f4ae95120232c45d0f0d3274738e32722ae43c8f1512164d490892a523dc8089d47c544a1a5a23e55cab0ef2a22b42dcf71a64e45daa621643c7b8c91f634c718ab10f32d4b20c16e7987d98e39c958ef12e24269896a1628c34d4b0ef26e2dcb08970fe4bc8f8e719926e79a22216a887985bcd12f2484e70d345c5d8b31922b4658659ee544555012168d8778a59ee34c7d92b15a2367990b15d4a42dc9d43d5f04595a4ac4a82b9961dc45ca70ca1a6418959e618e738d105743d0311113a4b4638a909d43c48cf71564a4908a18658e757d171532868d83ccb749443d5120622e768798aea1e4045d92b42d33)
(br 37
(k 9 26 0x3dc339170e334c4d45b9562065e82e9de47ca892d0b290a3bc3c8cb17a47d1b0851ee1c6568a3166458638ef1d43dcaba522c217a63a1e27247c878a719414e09e659872a20b28d8d313e4282c8f24dc1a42c9160b22d83f8792164b4ad0568f2318650650cb31c2dcab1dc1dc4b8ad28639c42cf70fe3a8a18d319618c5b8f30ba5088d8d593f4845185687f3dca88d325a0fe3c89f8ef25e3284fd0b2221dc8d8cb1d42cc45c770ca87856c585393a4b8750ef2aca596113a2845388f2a248c2ad390b544434d1b0568d64ad2108f8d63bc4790b2864ac8d89e1942cc23c4f0ca4583a9624b418e9191b1523bc6985ba4216e1968195a196858518ad98e3bca19570922162788b2cc32c5b90b47c1e4458798ee328821f62367384e9e632c7188b8753dc31c598ef1c685829ce316e48c508fe14e69856ba88d86388b93e658a72964847b8b10ca2cc42c3dccb21e25c3f91e14e5e85588f28c2f4948b31465b8ae13f3ec698459ee1233dca713f54c34c7f2861a64b88591e24634c23d433bc3bcb71ce2362f29f94b2a219c9b8c912e40439cd12162cc8789d1ee0d6274d30d332cf30f71ce3bca357c4843392511724238c5095913a2c44988d4fc1e47196127c23c1e4cb1213eca58d21ee688652560f25989291747c538538b32563ec8f8a91c634ca89234f438c4989f1622164b91b206544770c71662b6b084f9f647c959372368783b834a16968858b51761965995115647c738e31d5330a90a89ce558b31de1ee858718ab46c1567796a25c2228b8f334c2cd0f0bd21e4444b9011564a4b70495293dc4a4b70f738c9690315646c5187732c83)
(br 65
(k 7 23 0x571524b422a1e658bd1922366983cc8f1a68b8649de1963bca30cb24c45cfb094a1e4b87711129c2dcbb13f11e4f87ba022361de8b95623e8188d8b324a444518b116e324b99ce14e34c3b91f12e2ac588c92744fc45d1f2163bce3)
(k 9 29 0x5b863a361a67787f2424f49488b91158438c8ba7225a15c7b8b7a1613e23cfb0ef1dc52ce32c212545d391394043dc2ba6a2723dd5d04154447c272a1a2e5448d87b94e5c45e8d312b3cc27ce740c1567989f0ae4ac4e89511e4e469a42d083cc569f648c8d96b0ad45c5a89515d0f32b44686116a658d091725a958d10f33bc34d3d13a1a6478638ee879254b43bd2127a2b469848d0b23634cf71ce61c8f88db1a3cc3ed570ef52c405a52ba16a4f4a0a2e16a55431d2d4446642b5210e74b4798cb5ac2b42b8e74dc15d510c725e4fc7ba720ef4b49f8e32964e4a88ee1761664ac8b0c71dc4b89d05723c68a1e17f23e65a0618e40c518f72a647c958e70ad4dc8d8b71e61fc7786506529c11cbd0a725443c5b8ef26a2524f8931ce31cb30a318e3b850d170ef42c9c89a966718568c71ce3bc5b95620b161a211e9295d1662d4a093d0d310b32d170cb48c4b86593e27a31cef0ef1dc3dca70f311b3bc4ba221a24ace723e18e32424c6b2a24d4444d31a7694548cb23e1dc55863a161173dc5b14625ce30ef14e27c6390b0d325cfb07d956554638e323e27c4aa0616e4bc40c97016c4b996978b717a51c3388b31c7d8508ee39c284ef0e72364a82ad3f1e650c7794e31e2f49f0ef2361dc738c713e59840c249c68f828c631ce3cc28cd316e3288213d152659111622f4518950a32cc42d1f0c729c2ccef1012165b8aeba83f8d31762a647c7796e1de9188b92f27c25ca32524dc29cab0ef42c2cc45d1b25a4e4c710f25a8088d90118e2dc698a32167b88d9371de43c958d116631ce757c27e544cb14e4f47189f0b318e27d4317a57c46cbb0ab39c39d1f0c720229c5191f21e5b83389faea69832cab17638c7389f1d533)))))
(br 57
(br 197
(k 9 28 0xca3bc11aa19c6444a890b0c74bc5545aa5625e9e832cc72163bc888889a612155d2f0b75444bc598d315a3dc34ccb46c2b4478c712e54c908f711139d4b0519c627a9795126e9c88d869a2e48c6390b3ec2365b8a1a2e5ac46d2b2961a69189aa5e1235bd3d0f725e638e743c2b12f0f732ca88bd14e34c8da060b63bc9592113a3243bd7b2a242d8f0c720638c4ea3e0d61dc42ca11a64ac3f91b1de27c4a44a4a72dc2acf71372f4444d10b72c427a65935174344538cb49442c538f60911dca3051922598518559964a8ae1de45c808d320642c344e70b729c7b83b8a8a5a8788da862864b88793e1464e8858f354c52c46d0b1e639ca9871a3e34c8f20c4b416e328599a21dc4294b25e1e67d89f2568793715650d9f1665bc4792f242654b59ab3322726991b3b24b45a9372823bd171172a61a2a19412aa52d2514615943c8092b1392ed1f03ba4a3450b02accb21647cf726e52c25d010cb17a8d8a313e23c2dca72561e65d88d88b3ecad11b39c10a29c559173cc6490f1762cc638cb1f62369c8a597934c9284b50f25e47cbca7a1de3ec7391f2723cca9aba10f2dc3d8a31924e863a1688abe1233bc738f30ef3eca990118e27c5553927a3b442d2513740c42c73a2213e43c958e31ee4a54311155c2dc9e88791b50c779572a68b8ab09e96e4b446cef24a2751f0ef17525a8b90b2a62969b89d5ed33)
(br 207
(k 9 24 0x2a4a18d32a265865a3605b38cb70b748c85843c9e8e31ee1dccb0d346c3f8e713e21e3448090b2dc5713919416e16e4446b5d43f84289e1242145d16210a3c8888b71964588893e43cb304baea4a834d1123629c9091f18e2ac858d10b750c6583bce323e3443f90f16e2b86892a18e328f612a2066888599619642c648852722dc4f8ed3dc778fb252518ad9352865ac8f9e61c64f48d8b3a7225ea18771a24789c92d1962dc7b9212360c95d51715b19445cbb21623e7992949447c8592f20612b4bcf72aa46ca892326a2f46895a30e56c9485da3e22eab88f8fe21677843cb752c1fc8fa461ee16e878d327c32cab08daae738a58d311b55c47aa62161ce5b8ef17634c8785199622e55ace419de50c478b72ca4d4ad890a6e25e3bcf728255434d110d342c3cd391ce2225184e5172ec4e52b252272a889190b52c34c5588b96e2ec598c915a3dc3dccb20242d1b0cb30263c738c194b2de39d112723cc8d9512b65944452d11b5542b46991b48c95885a5287abe21e21e0852f51f13e23c5a8ed2dc2be689ce23e43cbb07925c2dc85aa207222246cbb08e32c928952063eca71430bb45c5d51b17542c42d253bc4e84ad0b0cb45c648e31de654aa90124a40c738ab3dd33)
(k 9 25 0x1f643cab92b6dc7190331e47c2dd6b12623629ce70e31ee1ac7391f1de3ec1792b4bc1663ba161a23a8950db8c6658928719963449e87745c1c646d2f1ee39c34cad877a868b845c2b4842868ba1610145cb88e740c38c5ea3e1c646c59d0b1ce47c779231f6236a589513a50c5715b2166885b8d31965949a8634ac2cc9786502b28cb095513e4849c95112a32c958eaba85d89ea1e9480ce8f8ae2dc47d3d0b71fc3d82b92a0ac344a32ac1c6978ef2a25ac458d31a263cf311731e0ac46ccb23e23e558bd1a24d4ad0a89762f47788da4a2b44789f0bb2dc65846ccb3dc4b89198e1ce5188b8baa7a6983cc7da3634c778e723e22c1acc712e28caa95d2a26888da9616e23c3bca712a3244b4bb11b2cc4b89698e25a5687d9968888d8569653dc5d84b53934c34c9d1ce23679a1eaf8ab85588f1de47cf72963ec8084b94b23e88855a5211e6988fa0627a8790611e11a689532c24f49189bb2e196818659265bc7d8e70cb2ac2dc7b94621e9583dca327c1e65b8f71f632ca709f2365d84f8b738c32c5b879af62be8090321e4442dd2511b5444ea3e0bb45c23d3d1463ec6390f3bd33)))
(br 197
(br 37
(k 9 28 0x1de08f484638d31374cc9f8a1a361623dd2d42c344e70e75cc3ed1f27222c8f26648c6984913a13a688b72364d44d46509d50c4d59b11b5944dc8da5a1a62369a8ba87832c3f2663ec584f317a9e869a5618e1ee8d95a16632cc18a71ce55c46cf324c48c9794738c5589b84598e1fc418ad11e16e798ab0b129c21e5ba861745192f14338c4cce714346c46c9305aa3677846cef19664c9c8bb0b62749f90f26e3ec20cd321696a221ce46c2a4c70570c64792312f42c2ac2ace30412ec7f18f4cc418d30e74fc2145e95115a3cd1f0c743c31c9f40c3ec208cb14e2dc7187b8ea27c8789e8ad25a2dc798c60ba0e86388f19421e9e8459462ea9097a1ce38d2b12b2d42dcaf8f324223c859390f746c9baaa8081d8f3176494598931252564bd0b1c62b4a1a520771c64acb085d564968d111e2b49c8325751161e44fd5f25a27e5b8819a62753d15d4948d82e89295d32c3cd3d13a65c9b86525e24a8d846c654b45749683fa4a5c4599432b52105b9962cc63863aca27432d2912b2d454c798ad2162752d15d18e47876a3615f4e4ad94715d4cc968d313e3bc9f91b74c40c4b9812164e4ae9611923bca995f13934c7689a1a60ee798d112f31c5a96525a46d950d133e38c4e86998e40c778b52162cd253dd17)
(k 9 21 0x47c8b84b96e4fc324639ce236998b69432be34a8d9013dc45cef0e75442ec638e342c1ac31cd1274345370bb484344b50bb0c911a42c689c607e6389d16a2a447a0614e2d463a1e17646c7988f13a38c558b126e2d4689f67b95f1e629c40d510f34dc8886326a1ee858889de2ec46c778695173cc5d90343c42c9f0551de7387796a0c246c3c8a113a5b84293528252c4a8f30ba27c8188f16a4dc688779ce7d9661764bcaf87796624c2d4f703f2dc3bc7b8b71927985b95613e2ed010ef4a4a305ba2e4fcaf8fb1562663d90b1173cc9b88f12a24a908ef0b116a878859460f618e858b710624c5051746c5d9a62c22aa5692d25218e2b49e91f0f4978ce92f43cb888f1613cc4a48b8fb1464948f894a4652c799a27b83e8b8fb0ea0cc2ec4d2d62341d4610493cc458d316a3484181d15a2dc798b544431c56a0221620c4788b1268d8419560c71568591713e3cc770c723e46caa95121e52c918f325e3dd031170c950caa96f26652cbc9511a64d431d1115146c31d230c742c4fc9f38ccb))
(k 9 26 0x4bcaa871a8654450d0b1ce52ca392b101194558c19462224a8428b54dc2ed290c704729c6993711746c31d2312a27a2e8718ea22e48cb31b728c38d290b342c1c66597618e5584290f3bc45ce715c0d345c3f8a31661dda1236404318bb2e22acb71b721e42c5592923c3dcca86590b28e8b9552a24d432cab0f728c738752b438c698ef12a2ac5992d26a25e659e608538c918fb1de1fc7385b9a610a648b78e32c41fd0302f2d432c750ef2ae192a18d31392acb31431434fc888fb2de3bcb396b24642ca398e19234c9532ccb31c54996859111622cc5a8d112b34c5189a8c71d4798ef0a718e45d1b0cb18e5584fcc714e8f8598d139c1844e4e31e62848d8ab2dc0f6639211a62ac778f316a2dc651042ba8193a12e2ac5196f1a648c2549f0cb0c29785591e24246ca725622e7785596a22e494d10e31ee46d390c725a484918a311e22e8590128e7d89f85ba5a42d110ab236344e70ac27c9791f2de46c4e855851a8663864a7e236778599ce10b3443191e2025b8aeba819634d170b33ecc70cb3cc958196638d11922d45692d45ca70c72ac3cca312e166478859173bc494919761a646c7788f14652c5d96e22e26e638638b74b4858bb12e888598d311e46c4b8599e627acb9671761ee918ad0b342c9584f88f0ee3ccef252878538c72ce4f4958ab39d5f0ef0d345c27c8d99619647838cf747c32d0114743c43cbb07ba1645c8d8d31769485a87b9664e88d9ce22e39cab20c1e6544cb28251c9194b26e3ec9091f1ce22e39d111761a68d823ccb16e1d52d17122228c5691f11a2dc9491b0799a657c5baaa5443a9a22362dc889da34a13ab28ef2ea1a29692b42c28c908d32ac3dc77869a2292843d1b11e4dc73a022aa2cc9510b40d33))))))))))))
(br 77
(br 137
(br 146
(br 123
(k 8 20 0x2fca18cf091514638a10ab0b5214678790c213a6891d0b1244214bd0bd0b333c750b39562d5610b318e33c1e4b1284390cf1e694850879850d472c47395523a4a43914326451cbd21c1e65984e95628a58858aaa1624ad4714731c4c91d09e162328690cf2a413d194991621543a955244810778b50ef2cc851620693bc9915538c5cc5f03538e2f4bf16f39c244a313f3cd2304c98e2ac39cb311e5687189933c8508520c284c70ad1945887993a13aac8b511e12723c308a199e3bcbd0831e69586895f39c0845688f2ce2d4cb02854f5f45192732a2c4b289d15a14cad86919c0ca31d4514133c5e9391563bc7188f31e14cad8ad4fc19e508b116a2f51d0b30832c44e97e5b85981ec8d9664890b10e51c33851962142658b70cf20c274474b32fc4a4418a0a362cd4308d91d2446b09123caa8778b723a21c7392727a50caa9232b4ed)
(br 147
(k 9 23 0x2448111c9117a2b44c9472421322094f504688a7aba169575a90b7584344244c9082264548bd224286a3a722f2b28648b304e88a568d491e0a43248908918450c6988f2f42dc991413b49c8a089d34a5745e939112488d2122508b50ab0c931c2d2678a64442c4ed0cf2dc2acf308539c328558cf27a3245baf218e5e8bf0b72d433c5d8c917a0a63c8d30bf2d4b391e19e31c698bf266a187395f2165bc9c863a663bc6789117a23ca98d29390aa24479b42598229c6ac831c738d1166428bf1622643444c96e0c72744c8bf2be244a08bb5ec3425d8c71062646529e2f45051b1534e44e4d30e729e7685e8ed0cf59ccaa560a1674a08bd2f2225470bb17a564b551411c568d128e2d45d8ed19215d5bcad98d28a4fca3a721a640c7995d34eb084fcb75ec4fc5cd395944e4638b5156644ae95207211b244412fc33c2385598e2a428cbf1de444bd8b50b52dc349069885d87f28e31c478a39324ccb295f2163b4fb)
(br 129
(k 6 15 0x47abe2d4568a288f18e599ce2a43d8bd2662ec2c4cb05e8ad192af8cb266558979c60bd41c7687b34c2ad3f)
(k 9 33 0x4a4ac85b98e1943d9de2443a8fb15218e59894a5e2d43bcbd0b72be5d8a5996166698a592b2b611ca38fb0551a620851a0e20e9e894a862cc6cc4bc69a8652c1054508f2f4c71671a63bc6390711e2cd4f0ad10625cd985ba5225e838750a323cad9621a62044f33c11e699430b73bc11c1b19641d3f17b27e16e3d9c610b25c5b9732966949893d23a38ccb8fb2ac0ea1c49896231c3bcc90f32f4a18b30c709f8a11a6638cb162a38a188f32441c730a11410e52933c1a6639595ac3257b0c704721c15d070b35142f4c92b62ec659830873cc34e4c9f638d230439a6132778cf2fc28e52c8b19e19ce70a98e318e6250716639c989430533bc4cc9f9431ce348778b1a5260c798e726250c678bf514b70b595931c658e310e19c799331ce55a7227e5bcc195b0ef4cc958b50b72eca1863a9e28c2fcb10ef21c3d8779c634c658f3099ad6504989590615d4be8fb1e6222699431414fccf10b2f43cd531110bf564aa856ccf0cf61cb718118c16e2288b16a3482dd552f427e5eb3a16e17667a8a27253c5d93f21c33c2a4bb3cd0712b14b13a1a4c939c2ec5f4a799e42c41ccb2a61a67189f9633cc548718cf0941164799d04a58cbd08f2fc3bd310b710e63885a862962f4e751c2fc12e7796e28c858bb0bb34ca98fb19676a422de3ec5892110657cb1a864a4a29610912a4239550aea38672ce1ce286638472de4387b15f41c5a8638a1aa64c49f97e53c2a4839670c621c4c8670f62fcef0af9ce41ced0872cc2a4cb0999de0aa4793123a1ce5f8bb29e17e678614c915a2ec5093154c9f8c299650cb712b29618ea29330b74e42ca73a8e0e757c730cf5bc3bcb3a6216e5985ba9eb587391d29e2dc484c90cf5043393f26632cab0b738c6147786728e28e549313cc1ec9f8332ce4acb58d11663bc638ab34d1b))))
(br 162
(br 156
(k 8 25 0x7986917aa39070c26784796222c41c670e21e64c846ccf13241cc704c90e71833c3918c51c79ad61e628e838f612919e8399614217a1c9ee18e0e4e708f2cc5f83d9070b317e1ec5e85516a739310c720c658f31412ec2ccf71f63bd2309914f16a698ef10646c799560f32367d88d97a2c48e8951434cc3cc8b17e32cc9017a549328d8ab1622cc5d85e9de1544bc3bd074cc1cea78bda828184caba1de6883f8f61325a8cb0c738c20e5d9e60ca188838b3176344798e30c72ac658ce18e244428bd23a7b8a38e73ec931012ca5045e93305520c584598892424ac9994725e2848e90153c344bb0853bc09e638cb20e33c798bd06b2ec8d0a617a4587989923c3dc176478612f4b39311de2cc338ca25e3bc5d9072865fc4594b08349c738992d42d4688ef116588808b52fc1ce4284686b22c8e8bb162104508e3324b7)
(k 9 28 0xcf0d12dca58a916a2f4698bf18e51caa96717657c3dd33142083264a08b10b53444e98f166132799670652aae284c9420ca274798a10558b720c856751b0831322f45f8bb2669582fc5b8ab1665ec671a12ec4e88d97a1a29585516a4f4afa5e2661523395f08f264cb06591b504948ef2be4dc2c54714349c39ca3aa62560ae5d8f328e57d2f0b719639c5a8ef24e244978bf162274ed09496e254af97512251c2a445996236978499e6388a38831e62c44912725e91a620ed46c4589391b584189232ea32cce93f324264142428b10ca3cca888217ad48a88e2838658214e746c589330f68189790716a2fc4bd711521243255116225e4c85a8b711c5e86502ecb74bc6b0b73443bc4bd072e29f8aa9e61331922ed2f3564a4b30bf1ce18e83a86087264408545555d4459b517a50c9b929175614545a13521791523284d18e312428bb0aa0e2544bd5c43bdc5042a664a4b89422d44ccb10bb2f26885e8b513f604588d16751b474428510f24ac358951ee2849917e57cac8509563ec24cd11a6132598bb159126678499e61240d62845a90a2cc688b2ac249c479430a11ee9e82d03593217c5f84c91e0e4418ca15431c9d2dc17631c4984995239c939591a2428739f61325088e84a2441685d92a5bc5f84893a23d9d0b71a224c8d0b728e16e5aa620a12dc194991162547d8e21f640c4b93d23a39c5b8389e61f693865a6664a021ce16e214af95346c46cc90b55e446c7b0649da6583b54357424e5a97d29e808a78921ce7d85d8c95043662d51b11b3b4658bb19e1251d0b528239c7791d1a623631c835ac1765b8af8832f44688112a2a420c7b1a94a46587106a2842f4b119e8382d53f214bd04732c419310fe1e43b87b10e2ac598350b5254468a91023bc4e8b108b3245747107f39c2ecfb0bd9f62eccf3cd21))
(br 170
(br 90
(k 7 21 0xb32651b16e5e85ea1e4cc418474bd2467b8ad01a97a8384c8790ce2b49f93304e3bc8f0e71de7682fce72c411e3bcbf24c24cbb0bb42c132a9a0610e7d8484ef1ce1248e846cbb4e42c52925648c7b9e617a0d23dc9790b2dc589c60b713241c3c97e16e7990b2660ea718fb15a9b83991b25e38c4c88716d23c16eafa6210e57d592463b42dd1112e1521844a97e28ccb07d88f21cd3)
(k 9 30 0x9e1fca30752b44787b1e646c48d4f25e2467d841cb39471c653d7526e2b51110f0e446c0d09527eac885a661f64981a55d11423c892f4548cb10208b2cc3bc9517e2ec65827ea084b97a40c978bf5d4c720e654272598c24743ec999390ee31c453242624a85e9115748d9da2624e46994207d89184e2fc40911574752c41a44884c4ad31c30856a224fc7988197625e99823c6395a878639031e6244238e741c2b47910726e4a8184649467181da5997a7b83d9a618e6586488b0e21a44987510e23ca78479665f8811121ee3b45d93711e4a44e4e717e0c217e738bb4442b51d0731da34c9ca0e222bc89ca66588738c710e1d4a115418e25e598ea3cc438ef1462844684509e4ac5484e55d2364742448e98e13c3d93f10e2a4a390f0e723a4444088712623d0719642cbf01a1ce5e83a9a64c81242c41491653c478512342354b2f21142c4ed0f20bb1cc3886918e4c4499411c656881112284b70e71411762a4c70e757c2a45d90e1ce819290c71de54457cbb0fe48c4b885a4240c22c872f418e48d751064a43f947216204af885a2215c5d92f1267d85e84997628440a1e0e72cc3f85720e21c518498f242c509321de3d8838e73cc1927790725239c2869b8e71de5e8a30c952c3252f0bd1e68784ca6611e568a388da7217a9091d12f28e9984ca1e2662650b2b24c45698e2665096e1de1de4c95324622c858459522b4739c608f3241a43a88920642c3f8871462849932c31c20e09c872f4d314721e48c8592923a16e7985b8722a47187b0ce20c9889111a2545688114224c658d33dc85))
(br 118
(k 8 22 0x11130ab69112b25748194b5d422290a5648c2ce88a66222938a1a1e2362b4f70cf1213bcb714f24640c9109985ba36baa3a1a639ca1a6e2da1cc7b93310a9892909d236254738b119240c508bf1335d47ba0e08e13d4757510b4849899622219c3dcd30e743c41869a36286838419561ee5b84b8b72ec5685d8ad12a6596a0bf49c8e91b12733c474b72465845d9331a642c50c5b91b11e504c48992ea5acf714343c4cc9391b41c21460499a625084c51b3ed65)
(br 142
(k 9 28 0x1224c42a4ce881af25ac4fcbd1761fc8516b2fc2658705b88ea78c91332c44cc33c850fe568d105d86b2145f8d108e2ac33cb12f2204752d21022f2c09292844f4428c71a62fc3987113d444b313948c409472641ce4ca8627a2a823b0e28e2ccd117d484ac82f4991e641c5b8bf14c46c8b11b26631c4592324213446855192bc8ac92124651c9e8c90c95f45b8a9116508638689ce2ac658f32062727ba6207529e9c94b20e48445aa616e132344bd085284344ad19222ce35d417a4c4b797d2da60d391e60ca438838ef1fc7b89716d27e594ab1435e439c878b7050afe71ab21434e4bf12f26e3dc7390721e17a43c988b346c7713917e4c4a195f2964848193720ea984e4932622144b9333222ce5ba520b72464bd312a6ca84bc238f346ca185b9ce2ce39cab1914a451ce30b14c5512d42ce2465995f20e32c5f8bb2d22b48788128e4ac9b9212f22c4750990994445d8c904c96638c9b9694f42f4b48e2204809333bc7b95f2465cc9594b20e4dca39030d6d199530e132bc84c95256453c530c943c2ccad14327257c889692f2b287f2140e242a5204585087a5e0750d25443596a2cd390b548c46d370a62ea308428b522c34585085484545292d25e42853d11b2ea40c908f721e4a5310e70f3344214a119222c11c8386b2f42d4bf19eb28b2898aa2ca8345752358d)
(br 158
(k 9 28 0x4cc7d8cb26e176a98e31111f60944a85ba66738cf17e2f45b88f2d6344229891224ac949334e48387dada32d6509a1ce38c588bf1964689b8aa2222ea32c95242bc8679110c70c71f657d3124e4cc479992225a4575591275b440929595430cf0a193133c358e325421cc71112dc2c4551a24e8b79271de43c999391ee4dcb31210e74441f69ba72654408e313a41ca18cb111202b292961450a6633c7d98728e266838639ce3dcbc8b708b0c91791a4fb1964a9691111313ed3905b8bd22c9b8baa5e49ca0ad606928e34cbd19638c4089d152ae82a8396f44c45eb5a1f6a7864933222504144bd16e2048d04b9f633c7b88a266488488488c74c4d1133063a0250c959a921e324bd2f234c509371023ec324b30b3244658638f716e5e43388f196244509272ac5d8c22061a27390f56443c698f716e5d43452310f22c47868a5632c4c55f14b5049b880a0e142a7898a660fb1a6998ab20688834461245651110639664896510238c9b9270b33ec4cd790ab254de8cb1424c898a5216624e51c9b8e30d64cd3903ca66888a9a0e2b29587bb2a32a948a18548fb2ea2ec6948431c648f35e46582a8ad159266349750c22448f61485)
(k 9 25 0x1393ec888cf16e41c7b88112243c0d49913a53c2de988f72724dcaf94f20e43c71a662724c48b0f325e594a10cb34451a72584a385d8b326e49cad1311a28884e4d148c5d47993a1334e4b1068a72a783088a16d17e244599331629c9321754c4a896f13243ca9b2a1562ccbc95911a4c4184bd14227468a022821664cd7514f404275511334dcbcb0a32a4c428d5924639c81867a5e28e9389c9de43cfb04c4bd1329c90b206458799023a834879a6294833cb30a62ac5f86148433c4e45da8e21c918569562463449310205698eb28e71462cca88790b3274918ef4444c433cd132c1c6ad96e19e838568bd1394c4698a91e63ec4ea5e1754cc9185d9a26144094118439c2469c9112f4a08cb2062048b02cc914e45b8a120265499065a629483ec1d2222645e8af91a48cc488128e6146155120e654ac9611c654c614a08a110294b021312dc67861156444798c8a8232c5da42428948694692a616e1c834a8e3ec738e313a9088f1325e45092f0395b4588d11395444e455a22137105010a9a721a22ecf3196444be855a660e64184792f1393bc7397938c20c9d16f57c2dd375643dc818bb21e176948e717e2744792616e1d44e8a90d21525f8f71421ee6589c96234c5d9294c4b5)))))))
(br 147
(br 146
(br 131
(k 8 27 0x19e54c7b85d82c55933c6384f0f62a4568b5122509a90a151442ca997e18e81850a36096698698d238c8895214c9989d31a21c768ad2b609e18d0b18e2f45f94b0c754c8d9031ee2643cc99a720c2162649c61ee5a8889a64783dca12363cc7191126e8e8a71930532dc7993313e33a3cc519332225e85ea0616e7b8569c616e2ecb504b10e6989d16b2222dc9912f16e33cbf085ac634c5a91d1ab54c4e91b206b38b393f2663bc698552f64e44f8ad13a2d4444bd0d340c5b8819c63b434ca72c46b0a593e2c44389913a28cc796f23625c5e8bd94b23c42ce327e29c11e5d89f4bc25a6392f11e3d8b29a62d4fb)
(k 9 29 0x11b16656c508a916a2ac6889f60c5b8690d15644c8bd0e72b63b4b193317a46c46cbb2724845b96222269823ce31562cc4c8bd1f613139d1b1a627d0308195b484c706387f24227ce752c24224273a062c4b589928e2dca5a8a20654c5193111e5ad6727a15634c718ad14e7b827ce72362c49f8a194e2dca58f747439c9e93328e1ce5d8b506489939c559c63cc31cbd0a761c4453f0c727c444d32d652c968738e33dcad8b71f69784f87990231cb392f11e2ccad94b26634c5599e23a18e4ad110c946ca58d328e1ec6797e29e644588bf10e564908cf1111624dca38692421ac4389925e798ed16327c2628895d0835647196a224a493928a2b28e92b1424f47b9333bc274274958ab16556c489451126785b9652564cc8dac62c6bf9470c72ec2622cccf3cc09cb38b32562565d87709e40d4f16a10a3cc9f06498e53c4889f2563c8678c7a9e594ad96716e5fc33d6328e2ec4f99d25640c3cb0e29e33833c2992f18e674769461e44acbb13e2d433a5a0519e6598a097e28a4c859a361065b8519772c652c4190a23c16e5f956096be83cd5d27c33c5b95a13e5a8b19da079a8ab597a11ea39ee0679667b92d0ce58c408ab13a0cc278b510e18ccb8bb0f209e648598f72fc33c7990640c690d106718e9788f29218e4c9c617a27cb195f3ed0b))
(br 162
(k 8 21 0x9798e1c6798971ee4842728d91d39c40c992d6242a383cd2127c5f8cf16e9792113a2545497d28e2cc46c9087f176678bf18e2368189099213246cd319d1327388d88d9ee5ad39053a427da0257ca7a0631c3ed3d27e5bca595917e4849692923a5ac7194316e9186496d2ce7784c8a792b1c6a08969ee4843dcb512f2625f9291da3ed0b2426789111e54433c999625042c4991591765f87990e0bb3cd0b09959c4cca11213ec5a83ec8523a4e47b89998e2fc5a89927c2c45d89d12a4842a4fb25a38c2c4bd23a2d42d4bf09c31c2c49097a2fc778509a65052312b2fe1328e939216768698cf40442ca088729661c9085a8993cca892b0bb33c2f52d0bb46c9c8b095f25a474a09672a240441879162284409ee1e64e8bf2dd07)
(br 178
(k 9 25 0xd1f639c8594117e43c8091110217a3b47d89916217e548790bd2ec3ccc94b44b4e3083a5a40d3d05f962204438891221a49d0558d31034fd3d2a22741a4988f21a92b29c95319eb3881079a7a344a88e704e2acb396e262a68819da42c5644a8bb26288834a360f62dc444cf2024f4478871022642a4d328c2ce4f4bd13e324ac9510954fc338648a220491071a9a5054b0412c218e98a520692725e8d120634cf70bb19931c488cc93d2b25e8c8af24a45e48115218e508769928e90a12a13e3588f28e48c5b54309f286ca97e094568a129a09f33cb12642284c90a2da48cfb1391e6ac81295d13956533060cfb28c3ecb12ce3dc5fa6217a48c43cad17e262888812da6889888f1462448d92d20e324948ac8fb31c5f93a0bf05b31c819321fcc394f31a2844286117a1c6998bb474750bb17a7d979266254a09310693b42f47d8e2224308a89322044890a0c721469a1e23640cbf05f17e5885b86999e1465d89503431c8190733a59cbc99128254498929102ae88093142c2fc474ae98e8888e8950f3574a909e96e1ee988e31e634c3a8fb10e17e5893a22213a4a8771522dc56cbd09ca02444a098e25234c63a1e14e5d831d112ac2747b88393116e889da18e718264bf18e23c988bd1763b471a1617a1e65d8769a639c41d3f3ed2d194176ac8ab1621a6b388896e504a58bf1ee1f62ece711b38c28487a464a44b48590f1030e72ec55a22988a0869ada26e888a1202838838a110150c46d1113e1c65596713940c9490f474b5)
(k 9 28 0x81a669084e867956888b313d1844c4a71213ec4c848cab40429a9092338c4050f09d54c564768bf42c2de989012468d88d8ef1a62ac7b8a0a021762b50719220e444a714d2cc42cfb10b54c2b50f0811da4c89f4b42b24048391113214d6552921c1122a9460d23c8638b715a4e488861176908538553dc41c8894b244444275211463dcb49512925042dd5920e76841c69156264a88d12720d2808a192220eb58ed1a951c40c4e50f5653d02845e8ab4e559159654409492160d2949612223b48db7a0ce1548d8d30cf28c809591526842b4a691120e5e49c8a9156908599ee2025ea3a20643c838cf2da2648583ca2220e5f8bb0fb51c8d82a9023b42ec688738cf2f4558690ef38c21e2397e1de0f2888e721e59a5a4ab0a2862065e9010e74c419d391de0ce8d85d8e73b44e4bf0ed41c4dc98a22202524a18c6a6e59c544f71424843cc739762bebe92947423c9b9612a6798bd1ce4c50f13a38c564ab28225e8596b0f72dc4dc7da522629183cd5d1a45683b50346c1a63bd5d26e6a4a889b8aa1845bd1b1371a51115325e0d27992325225e3cd0f15942c5bd890f757c254bd1395b456a5a1591d49884297a6248d97d15a154b089525e8085e812cbd2424e56d16e8381d4ef2fa2a4b68891c62dc5089093941c6895121e143544aca0217656929475b50a6a1e12a8884797646ca487da522969188da162da5f8aca0217a0e746c87a8e2ac589ad08a48c5b8ed2225352d076ada838a696d21668b0a2623ec768ab2b63bc9589093a2644c5231314442ac6910b38c63d2916d46c17a90a0e2da1c6a6a9220e544ac8b7504216286889070d3484948b315a2844ea9a38c9185d96e224688bf2022a83dd3f1664cca594d1425b47790f20e20290929474264888ef0d341c9890b097a367d8afab2216a98688bd1322fd0f0ed4a4534e30bb2b52d654b5))))
(br 152
(br 135
(k 9 30 0x2f48f0f2124afaba4443a89b99665473885a5251c9196a0cb196858ef22240cb116621423c9f28e39c2c4bd0d2254b512969464a9a252b6888a3a1c41eeca95a33c7981767796e0b539cbd07b4e4858bf14d34c34ccb0b53dc7d8a69e62226788d14d3242a2ca8ca2a225aa6a9216a33c6488f14e58c658bf23a0d1214b76942d56d46c46c478751e633c918390ca2346493758434c678c92065745f88f11a2dc9d18e04ad1b2e29689d3166b44b9392c448d6728e57422d0b11b17e9b8aeab240c2c4f308d99e6f4a8939139564c68e72068e84a8b517abe85fa5217e639610b512a428678b714e2be584998770ca2549b89d0ea2b4919472d42dcc71ce1e64f8919a234cf70aea227daca0b12ca4e85698e39c5b89192d3cc658a8a5e4a53d05a9a6444a589715a42c22c5b9ee40c7d85d9de0e6564969a21d45986997e16e0e67987b15a5e879832c68a5a999731161267d84fada2442ed031520aa5988197e122428598b534c34c5f8b11e6214bd23c3cc444732543cc5ba461767389085b9ee2429683f0ea2465d85b99616239c5e8910ea2b83bcf71ec2dcf316744439c4b0e72a480832cb517a29c931112fc1dc9b87796e39ca59b725e2e695ad626e1e6979a617724c3d9373ed1b1391423dc46cad1de40c4bcbd10b3ec344e731d55)
(br 133
(k 9 35 0x28a2ad250f24a4b58b71233444a8b11232fcc88974bca887191e25eb794f27e1372fc8085712e3242c4b732c9589ba5a1a24188d8c70ee1cc4289757c324bb06898ea38558bd12f14d210cb1a24f8658ac96e9989b92122c5644e88b27e28c4b9e62965345486517617e9f88515a3444a8a334a5b42556525a564535110c1a6eaf99512e29650c458bf28a4dc51aba25a9588d8f329e5d48889f2b258c4b83b88da6e998bf1769284948b29a6acbea422662dc4a8bf24228c3f95959c594a283984716e52ca331c50490a5e6782450315a484508b11662dc5589d0cb51431d5f2a222c24d1b29e254ca92b25a768888c71524aca294d1661754cca2a9e18e9292912648c2ed4715617a5189f9c64bcfb0b71c651c2dd372d412a9688b03aa226395112d2d44794515225cb594f10a5841765b8cf192254b0a424a43243c8a31762dc1224dd2d1765e8518b71c6a387f14d4bc48c97a8a69c4845ba9e17a5a8909560b72d4b149453c5d9913cc4b45aa7e16233c15c3d96620c7197715658c3b8af9763cc4985e97122253451864aaa2ec9689d1e65b852c184bf10a4dc4e897952918bb31d1b0f325a61ca689b92924659ca38b1152a58cf2c62545f9111561fc7192f27cef0659622548d8a310a15c4e8a11e62b41a2c394b17e5b8ab0b51622b4ca8a31165486586325c2fc5a9de16e2fc928ad266598534b51a251c458ef11a3b86885fa4a2a4494ab10a4bc3b8ad48c10a5b8bf2062a4a28950ee2ac2dc8d27c23458d552fe4dc4891b2065142b52509f2849695909e1da558b312612c2dc9d0ee28c308bf12317e2ac498771464b44e8650c25498e12e31c5987709e2a42dc8b12527c3092b12210a3a89533cf7)
(br 129
(k 8 22 0x7b1da978cb0b14943b469a362ec9992b0bd1268892312f14e494c90be4dc25e484d296d2fe65cc712e18e318d12a238c2f95612132cf34cc768f715234c5d9450f74945980a24298e718ab1f622c144b52a22c44a8f327c15c8d8ed1334445191e12331c4dcd325611a5391b14624c4b8f72fc2ad3f12f18e25e8d9510a29769f91d0753442ecb50d11625988d943222958bfa4a16a4949f92b2a65149b8952fe3b4bd0932220fe6395612a31c5a8d117c28ea193e1762c4a90e31523dc4585f13e5144992b236236768519662ac46cc724a908b297524a554a293753c15c8d89f48c4445e838aea4945a8b11265145597e0bf46c339011223cc4589f16628c5e8a929e51c9b92524250c564a3842a222b87923ce7)
(k 9 30 0xf315a1dc5a9431461fc3385bc5e879106428770ce24cb28b114e1267984595a1de5185896a7382c4cf23c33cab0b53443bd4f12f29a9b86796638c1dc979a60b299219c778ab26e738484ed33cc70e725e242638e3176918a58931662c4639374b49b93913a2acbd99e1fc4b94b11619ca98c71265bc9684cc638d327a1accf0b13bca98a325e24c559f61de7189792d15650c4b9ce2665d8cb07913a234558e325a22cb78c7196554a596e2fc39c778d10a32f438cb10732743ed2f156214272779a61a69b85d9e60b14dd330e7255230ef1ce22ccc9670ca654679751e6274a38972c213a99a560bb1372c43599e39cb394b2aa4bc3ecef0bb2dc658bf1394ad3f0a58a316631c678b70913b499a72654969651552fc3c85f92a27419e16e738d15bcb3868ab629cd28539da2c69b8429c64cc16273aca3984e4d128229c9b8fb2663b5230fb09316eaa9651375354f12d0739627d8bd1661165f8bb9a21ceb386898e1de718778bf24c998639da18ea78ea32c3ec214ef34c26e33cb113928c3f88527e7983ec9baca48c658d329e4fd4346c3bc2fc2fd2f12a8d9371f625c5185b96227425c7505696e3d8b31a611e4f8698952ac3bc51c852f4659332d5111ee0f34cc214539ee2743dc8b0f34441ee429ce4b4116908ea50458c7b88f13a4cc889372d448c7ba562223ccd3090a5e274a393f25a4cc568d32562d4fb0bd18e6786589ca22b28968ab1ee4e46792a1e634c638b52a616a7b94d51455433c63a8a28a2dcf308b3dc3dc32cb7176998678f728c10a3cc6797a1e44e8c929c31c718919ee3a86394f59433c534fb1264a8978f72d41766787b15648c9b9a68d87b9392fd01))))
(br 131
(k 9 31 0x2f2738971ee12e1325b9962fc6794f1534944f84c98e24a4090a4ac979372521cc5884d0c627c2ec8b0ea12648cd312f28c1d5790bb5444885895a30e2c4cb13f2069281251b1325f8498929232f46998e1627683a9020bb22c8d8b71250e25e8ad0e640c1e4850b16041852d0ad544408930bb3b41165e88a10a4449693251417a19c8510f2c42dc7913e2fc5696a1aaaa10a11aaa99228a404a786116a1ce9088b192302408ed252132589523022f4ba92115a4b4588588612d46494e0a790e43c9f92f2b2204b592134c3d89f20616e27cf30ad39c34c7904c9a65f85a946179264cf06119e2a86785da36768c90791324bc5f92131c21446c33a462dc8185b1e639c698cf027a421e4568b520c4b8630a305431c4d05a3245f8b129c26431c6794b6942151b1da0349c921099514444a293924296858aea14e2c4a78992f42c45e88110a2a85899210a1e4b50d4123264872be4fc878438f6564318810ce3cc1a44092f1325b85a97e16a7389f19e19e768c90a914f2645684ca026388ea180c6588ea1dc228e31260ea07524c772d44b8e70959765b8a90732b410a92992125214548429da6784f4994042645698e0872d48b0750ad3b4b582a9624681dc4589f0f628cb507b34d2128421e16e5a9373cca591b1de28c7b88d97e0966982ecb71cc2f42b89f1ce2fc93079a6e8882f4b51462c44b95922216c9b8d338c0e2589022d617e2dc7996a2b43a89f1521cc739392645942654533c1262f4b5102818b598e25e18e52d0327e3cc8d8b71032b22dcb10b71429ca4a10a6488d92b0ad31c4088d9de1427b88d8c74a4589373b46b)
(br 146
(k 6 26 0x445591425e4aa8aca9a634a48d0a8a246c08a2a5628a79863ad22be9c853c68a8a7382652f38c57cbdaa62be3251b08115639c64a7e2b21a297825b026849f9112363245895350c3cc5f9528194726e2dc778cf)
(br 129
(k 8 22 0x1964e49f8a72aa2b4518e32a60a10a14f4c70c72ac648bb2e62cc264bf0ca1e6358b518b1669585395138d2f0aa98e8889793f0ca4cc9588151c2be638f728e324458652ca2d4a28f32b64ac7693946c1da3dd3d1260c74bd232924fcb287516a53471863a2246d6703b499a5e52ca28d317e63863a2218e6586892e22252ca889f14e3b4a390e27a9c89caca46c958a9a7e2d479a8613d2f2a19492b228ce30bb5452f17e2acb485fa721c63245fa7e28ea289f2422a24052308528a958958bd27a7982fcc70b54bced09f94e1325f8b39563dc438a318e5e51b39c2d2264c7081594998d11662fc5898d1963cd0f)
(k 9 27 0x1429781769fa4624cf313225c2eca1a66534a98751215146594b1560a12a23443994f31e7194346c4fc16e71a5e27c6885b9434ccc70aa98e2eca291b09e57c9e88b12e5984dd1b16a2cc658fe13f4dc6b0f333c2cc73a5607b31c959a62fc1c613338c53899a6e5e85ea9e14e4589b93e4ac554d328a33c658638d32848512316609f4bc49a663a839ca5a5e16e8d92b2461a646d370bd2ac5987915a2fcb50490e22b44294515431c5f8b50fe329ee2421ac4dc8d92f0aaa184c97527a4845895f19225c3f8bb2cc4b49c96534450d3f0e73cc2ecbf1373b426e7393912e54c6596a122324c08bd1662c4278a710a5bc4f8bb19628c4b9530e74852b073a364fc638cb2ce4f45592f33c2ccd30b509b8bf1a68d88714e54c29ec9a5e39cc08c70f325656c6989f2ed5513f29aa8835ace08b53ce305d93716222cc0a363cca696616f0e65646395b10e5ecc09a51a628c29c59a424ad5548c38d470ad4f44b85994f26e6140b553c9f96d56cc696f1a28da727784f8cf12e4fca58bb14659c698c725e51cba9234cd11286b298d2b2544688a10ea6d421443b4a2a6ca8810b717aaa82a9620f34f52905d9a697869a3619e2ed210589e64cc318652a62b48d89716e5a88da9659c0ea6992f1762dcbf0f316a59ca789f14e1eca595f2522fc498ed23651c9789996e7b842a462424a4e70b525a5249e82f4b52664f4d2a9a65416a998e73124a44285893d2b22f4439e61e6918a115f1ee2cea98f31ce8d879ad61a25ac6b09b9e648d49088ace2dc444a8a7a4847b95aaa859d85222564a887506a4b44ddb50b56946508b16d2d42ec688ed28ed29332464f5393bc26e5892f0933dc214cf1376341952d24619e8d8b532d0f)))))))
(br 67
(br 137
(br 142
(br 90
(k 7 18 0x549452a621e5d89c9462cc5f8e61a64088792e1021fce71530f222c7383b9a681865a7e13f32c6990f17e2cc73a6e28a77828444991204f70b10599e64b8a30b34e45f8798cf43c33d0307f39c3cc22d030cb4dc9490f50c33c659321661ac3d8bb1a2698a29de328908971e61ee819392ce39cab24c658bf176674444ad15150c59937272494948418470d62cc5e8d34841060ca5fa865886595615239d670b308e5184e56d0f616e699572851b)
(br 146
(k 8 31 0x1a61a68d859a9e5ec8b92f23e1662dc4e4bd19231cef46cb995f2ca5649485b0f21d4bc95523e2245b97e29e51cb394306b45c8fa9625e2fccb08d9de5683f8599de28c5891f2a64588397614646ce70b71de7985b88d9de214699c618e39c509472043bc8d8d32b6514a58e70c096e8b92f2ac39d570b13222846887995605596e33c5e9a6324408bb31d3f12e44415a508af9562645e8c90a2a8668855a2219e5884d4af99ea98518c717e22c6312f38c38c5984c98e284559a6818658b313d27246c9d8a311255432b2213f28a2cca79992ae46c678611c61943890a5b81947f2aa47cb10509963026387f12e144388911ce2e89c8c72ae5ecb295f2aa568164b32f4f70599222042cc850512b4a9)
(br 118
(k 7 19 0x9719e28c8f8b71ce3bc2cc648af96e7b9112de1d441d3713b0ef16634ccf15f3dc33cbb08b4dc838e746c46c1e8991a26145f88125e55c8398d10a4f4aca1e1073dc2151b4a4f725225c8f90f2de2fc9a8ef26e39c698491422a41e94510226555)
(k 9 32 0x10a1a60cb19e222698f72cc4fc308b10c712e658832dcc89010b2a9eb397311225e518ef1941a633c650fe2246b0c747c0f4a106b14f2cc9f8084b3146679650a61fc1fca120643c948208a13bcc390a2023cc489112061663baaa1e647c5086b12228a5891a4c8ab0358bf174509522ec284c91c44992f20e16c3d9232b2094d0897322484888c911a47caa8ab1762a42cc8898d2422ec558a9114489010b2224bd0ab162284550b31d41c42c81c575155286428a90711242cc650a4c88428a24044c8911626bc0b11d44891644480a3e59c10a459421510cb18eea89915225c58891142459374d450cb6b9a196264545012ca324288890b21962299b1222c454967094ad0568b30aa4a49ba7226a3a84d5751e62ec518d32ac2b4970f22244085f8cf0f247c5e8b726430e9caca0818f32ad754fcbc8a28930b328a9c8ad1351548f9620c88ea4f53928428a2dc556344d416e1cc3c95112e46a8a1a63297927e228b2939132879a2033c6525e40c879662fc68932224c39292aa134558a115206520646c149915e45f8a12222a49098731a2ac45176324568bd0ea155950c715f32c214e30c090a5b8739074847785b8284a78a916247cb74e49d9ee15a3dcf31753443cc55863a8e204428ea1012149f8812642142422c5851a2284a38bf4e5291032522ea90b2a09950c5583f94259c3dc9f90320e3cc488d311650c4986b07e2ec5e87f2141fc509031325982e8b72fc2cca91dea2850834c9f92f1a25b8a917e2ec51cbd5143a8a29e610a569910bd0812645f91f2b24858513d15651c408d110624c5d8ef17e3cc83856921614551450bd485951452724846511517))))
(br 162
(br 144
(k 8 29 0x156494b88c704a1142a85490a16a5988d8cf2f44a5471ce1e44989709332c4688d92a0cf2ec570492c42c55518b1ce5089d0415d41422cd1b1960ae2a833ca111a3b88d9c60cb254548822243bcbf0b30ed28438d252dc254558bb18e32c5f8b71124799209523c5e8b719625cba8a11c433c34ca92aa4947b8ef1c618c94959246234458bf16225c164cb2a60b2498e713a285071171122f42cc7b0a9234478650a1254254b10b12742a433d0712625c8d8679ee2165f8b31561567796a1de31cfb20c56c6798729622c9d8509962aa5ccaf97d57455869a3616a27630af20ba26eb0a9e16e2c242cb54d42ac4dccf3ec2d4e74042542f26588d15246cbaa7e324778e3156176598590ef23c494830973ec7389d07324a24ea593b11a2ec41d411923527d8838b339c2758f038a4a5893d33c52c9f87f22cf3)
(br 156
(k 9 26 0x17e8d85f96e34454c9511e16eb28cb0954d45d48d0b52f42ec4511b3cc7388d8ef24c3445e9ee16a2f4651171a25889394333c33cb325e8d87b0f722c8b85b1472fc46c599f60ba24c404bf40c2fc3ccb732c2dc799c614124ce706711b1c65b8a931c2dc5fa4610a0e23292207a0e2468a12c45e93224a2dc7b8f31922fc5d48f1f62ecab0aa25e1cc2dc46c93404778f30b2244738679422366482dc6493b28e22473a3624c5d05b90a0a12144c9666385082990a155290b738c16a5b85905a688598952ec244d0962064aea4a8852ac0764c8b107f2dc5a8ab1de164650cf05d244798e31de164254c916211433cbb05d4a43cc7b8952ac2645098e0b73bc638cac5826a4c8cb194264a192529e8d97e14733c33d2722e176b788b15612a328bf5944109108d8932c4349010b25047d92a1224c84d28e0ce2e8bd0b123c5c422d61324448658992841a25891a08a13233c952a4494478cb1a22645e90a2b8494d30b638cab9031262fc49cb70ab3dc33c3990358c918bb0f31ee8d82a85e96633c229ce27646c2d8ef1562a46485b97a2ec4798e418688cb1ce28e6785887f24c2dc4785d2fc77824cbb2f42f44a8552244bc478bd17e2542e91a126264168b505d2fc4182ec471145884197a548428952442c833cd311a16446c718932dcab89128507)
(k 9 30 0x1613565983395619e5d8bd08f2fc6389d03da162ac4195f2dc2ec41a7e1f669834d2950c202548951de38c2c8911422f4588d11da8383b53f0ce51c6485513a13a688558f3244af876a0e1e634c991591e42dca11692c473831cc963d2509d16e51c2ecf355c3ec3b47d9062ecce85cd51302a78ce8b233ac6832ae2106ba8588aa1620944788116e32c50aaa1764289107d99e2c4479e63242647992a28e26a5d89a96e3bc7389b9e6214aa96a0fe22c3d85d33a2ac5e8d30ce2fc6598d2e20c74d4bb0b33242a5470992445d45911e55442a821a61422a5470d34a4409631162cc648599de0a10f622caa9572c659cafa8e7d89d09d38c3bcab1ce16e276779e6276274b11791de2829495b54d2502296e2cc2a88512a324ba84a8e31e61647d8ba152498cb27680a3624e55c4c89318e53cc69551922aa738639965c449c23c31ccb0932652f4042f48da8e12e2fc658ad932594a3a2e0c74bc5e52550c2e25f52f09958caa92716251c494bb4f44045fa6e16a1625d8bd28e4dd0740c3245da4604b9e65b94711e3bc494a10aa2f2a087f0672141020eccf09732c229512a6252689031ce3bcb50ee28e1627993a1272dc8d8cb0ee9a8950b70b71ac8b05a8cf4a44e8b127e58491926584688772b248c388793cc264d32a22c4398ef31a1fc4589192625c46ca12cc2e642c918b311650ca088f13a5b98e14f2cc162598cf4949109496e274a88b21223ccab0b10555b571071147284688929591162acb30b22344a9511229e84a8658851c624c7393d285550a0a4e2ac638cb12645c9d93d4042ac9a84592a6482ac912f4f7)))
(br 72
(br 146
(k 9 29 0x33c5682517e152648a12aa34c3bcb195527e59d430ca1542fce7056b0239d350a09922ec658d32ac192779e62822145187695a38c838a151c52c5f8ad27415677b1a2ccad87f1564f4b28cb0721566998e166a98e311e1352ccbf20e26a2b4cf0851a6ac8638b39ce38c6590728c33c50a8e20e5d88d8519a62acbd1b50ba54822541325390750ca26a082308aa2f404477aba704548972c43ec46d4355c888b49652ba4d4d08588d14e4a38c9165056aba3cc649471a6694bcba28882988f1e62ce34447a2e41c7688390a1ceaf8639f6ac84292f0aac68e889d15931c2158d27ea08a38a08cf20ebc8890ca2842a842a728da4e068976638639f6194698cb11f38c45c8b27e41c4448f15f5544e98d0cf2140943292726a2c4644208712aa2848513a8d89793f19662c4fcd323612eaf88b2ac31a8d8851922744587939c2364d47689d33c698cb15623e718b18cf2b66049d91719239cc70a315aaa8aa8185bcb32aa282bc95917a38c6989708315a15a329552b215a738bd1961d42a8a131c33c719a22744fc8d94f24e4ecc69a117a5045fc518ef24e39ca088f1162c4598bd4e42b8f32acf7)
(k 9 32 0x23c9f8d3214a993704ca2eb284307522c2f4551621233ed5511f53c5556d1652a42ace68d329e4aa7222e47caa86520e1d4bc9ee1163bc698952ca8d847c28c59a72405552ca33c264bf0ad2ec9f856a2e2a4594ab13a4f54106990a3dca788b0ea40cb689195d5d4aa91b08fa22bc82b48b132344678f72a62ac4e93d5042a6a18cf0d623c4e8ab12ab2aa22ea0ce3244b8bb15611ea090a4049f8a11522c45685d07a634554550ab254e28bab4a2367d8638d345c574558ad12a3289ca1e2752f11b14f5d4ae9553b40ab214ac9d14e4594f30b109c4a89d12341c9791b1022ca88880ada324594ed49c31c5f8d310215d1942648d9274443eda528222c348f31ce2ac809661645883926e4c9a622c4a8ca1e48d8113822a23885891a2ac1c859112404a084a2ec5d4a908b2722242099228421e9791b3b4194ae87a11127240479aba00c4091b07a268504544679411e6404b310225d751a628c5d8a115239c768ba0e21814e4ac8a92ea3cda93824042c9111922844684d6f45e44dcb112a1265f91b1ce0447694111a704388ab0f63cc808bb0ba2a42c84d112324508c205d31c1295f21e33c978519761ec798810ad4dc5f85f996284d10fb1a23245f93a0c72aca08f71ce3b44586519e1dc1c43dccb23629e649661665f82111b2f2588811a51744e8ea14146c5588791b31c46ccb0cf40c32d391a61da5d8bf08d08b504af99217632d110ed2f24e4b105d2042b49d15535))
(br 172
(br 32
(k 8 19 0x12309ea7247c2a4f74dc0b5555374bc768818399ee9a8b093952c40d250f316e2a65f844895142678cb10134c76a421663ed270fb2ec3243dccb1a21ee858fb0389a24847b8a139c4e5030a92fc214bb1671423bc88854966699561de26e8f9111763cc3bd672ca3eca186594241caaa7e26e0b554cb71a62ec49a1e064a7233ca188b0f25548b94221e548bd0a10f2214b70b732c808652226381d45488547c5087792a2fc97a4a22c858ef1a64bc818472fa5b49b93d2ca8b9510b1142938508889623dcd107f152284b29551ac2dc839112aa4849394159ce3)
(br 52
(k 7 22 0x274ba82ccf326a2be32cbb25c398b30f62a4830925a83a85d3242255522c499652aa14c838c911e2742a4812142745ab22089274110a90499562a4b54e42748d054a4a38832d3520e4a83890724a7683ec928ed28257c4eac224acc8832d25753d064a42b884e8bb1662ac4a8ed0224e49e87111a23d110852aa22d0105490a2343f8552021664a88912e2d4bd)
(br 42
(k 8 29 0x5b8d31c62ad3916e2ec719370b62ac7d8c928c2dd170831ec6585196222c20c8d011c718c71ce3ec831de1fc9785128d411374041922d467a4a22c358bf0a32c45b93a24e20d1113719276840c55a4a2849c88d21e4048f17a0b32849c88f1562343298d30a2c44ea7a1422045a876962aa88886585d4d49308b1761da5f87999634c878b52542ac850f72c224a64873a4e23caa93f0cf17e4f44799624e9b90125e15628d110a116639c324ab26e81849ccf2ec87abe0ea3cc418bf2ea1ac808c921e50c4689312a5b44955522e24a7685897a2ed07)
(k 9 29 0x1a665a022c4598bf25e2f44d4b70a59ee4e4f30f71144a83cd2529eb28479535540bf555394dc4946598e11634cbb0d11353dc5e8b11762755117524aab8559da04a1445f89287a1964a9922aa51c798bb4444e432a7a2ae3389a8651622ec3aa7e49c2cc2482517a2341c9111a21443c8388a10ea254aa88d0920349e96209714628446962ae8a90a31e64e8ae27205716e0f49c98719253c7d9e69a9650b727a53d5513a3b50f0b7976694979512865d49e90320227ac5880a8224a9a8f72aa0ed51c918ef2fe5c432cc91ee40497892aaa4f43ed275841d480a6e26a3447d95d43d5f09d0ca1d45d88d17a1764a8ae89d12aba84797e24aaa83a9da2a507093a4a17a808c917e4442c45e97108a26a8085ea8e4fc468a3a222b8458852ec2069292325eaa83a9271e655cb50750a12d43382f17e2ec248b111a10a2b85d0572f40a4c94e433c5996118e114324ab2023cc718cb1762dc5482b97516e32c234c92142a45d08f2f41d4284812d415cbf4843165a8f31a25449e90324e4e41e90111a274248671942ec39c5d9173cc9e92a0b716633c9f95111e7992f0ce2750f0a3156222588e70d13cc0886b1922a4318228921745e85592a1023382891a1342224083d04a5b8928bd0ba3883cc81194830428bb2ac20d5d2fa5b46594327a5542de649472e23dc4fd812aa4bc8098d27ab084285ba029b85ba1eaf82845e95204a5885f93a5744945f88317a23cb709d12a2fcd10d11942eced41c19))))
(br 182
(br 42
(k 8 31 0x28c2ccc913923e7d8610f240494888995242588890b120432ca12f22725a84fd4151c16a144410ea5e430a361462cc7333c6884a8ad194888811c62ac2d4bf0ab34c0e2568d131c15a5f8d31a23cc659161f64e86591a067855abe7d95a32cbc99214619e5a97619e2ec308519291564e4b51c62727391b1a618e24e679a21a25f9061a2166a08509f64bc9393f21e46c5d8ae1a22cc658cf11f2fc344a33422d45d9629a838cc91762fd5122e23e142282568bf162908659ee27e9789aa4e176308948559461cca894b20655c658bf202444d122e2f461468a729e85a8bf1965e42c51713a33c648d141c2d4a08a0aea204688b10e216a6588d8b11121c4cc92925e5e46885a91b584939890ae19e2fd470cf2ec15d0f11b20d351350ad3456908daeaa88948bb5541765691e2a249c9b9472825551108f08d4a507095156206889294f4ed)
(br 52
(k 8 21 0x7689926a59aea51c6390f2ba5c48092111a272144c713a1645995f1929a8248190e24a84a99e12a4c8aeb4a5685d4952f427479a5227a4d5650650ad264c28c904a184408bd0f45d8654950bd3b58d0bd19234c5f98d0c222ca082b5752541290107aaa833c10a423cc309072aa1243c88d9272642fc9d9171762f46795d4e44d4ab0750c294824cad156288bc86151c4d49d08926a4096a15a5aa4238d610412d5350e2694242208995541da4aaf21da0e8bd11a1554e58d05fa361e8aab2207a2895d1614a44e971102404a9)
(br 22
(k 9 35 0x1614d5411f623c5592a6a43a87911a6444497909ca6a388390a21844d4a1095204a889088d89a8ea569da166aa9115d4b29270264b31462ec558ed4d464876942194838b12222b4d28bd2a226a39d550f44e44f43d142204a09211928b8d10ed19219c588510c22048b88f13255c838649e62ea9e8d31a25445e8bb175444b884aaaa194879656544d4648610ab2848b88d1522f44ca0204c9661e62cc1f8511da1d41c84107939c2643d15638c50849112568251a60ab194bf0672ed3516269448476aaa2828b8a917aae85f81598e2225893a02b465574769432364853511e2844e8b10b1554638a917a9480bada8750a22c40898f34a51c5094132276468a526742c246c9f9892ae4bcea90b28e41ca89953b4ad0ad5f42b57504955426e505474e4b281428d99e2cc6994b2aa236878a9a3e25eae8b0a4e15a32d2905d282bc840b020ef1e68d8a14e42fce70b09462848586b33a5d42b49714f3ec3cccb0a34e4458d32aa9089c92f344344ab0cf0ad196af9769a85485d404b5)
(k 9 30 0x126978d123633c888fb264bf194c75742c84dc754842647904caba6983903a2367682c55d2363cc909116f42224c8ba15a67856a820ca264a98cf0f225c9b85fa4e604d106719e32c5685d1ce4845583dc8d8ca3b4b10a21643d0ab1da50a6a0cab28194ed21e2849095d6945d825cb118eaa8908a13242b4891552c21741e94104a2649e8892ca5e8a905d1da34cbe9470ad0d317e8d88d9961f6588ed1a29a89e9761552ea3b4bf17a33c2fc648cb19e49cb30aab4a5da2227a1f64d42cc9922e1e8b49da9b846d3517634ce32540e6554c492a1c69c99507a4dc5896515651cae8b2a22c6818e42c31889192568b3092174de86113234c5f83d04a9a98d2362a4aaa0202cc951746648798124e4c8bf1a620c688511629a8bb2ca554a88174be8511628d91f2a2594518d111632c23e9a893116a088320e39c9d917176575391534044e4ab1351e424c224ab0f23b44b9551622847516112746c9c8a117654480a8e5a80f319c65aba0e43ca6a694574a12fa07a768bb31a15a2c5551552f40683a8ba2a529))))
(br 52
(br 192
(k 8 26 0x954e45492112e0b40b25eaea2044483587a47c2689091a29e8885513904131c5b95a1d42042a51f1ce5a8ed554948ab13a15a152184768b52144047512140c2b46513259416ab0a524fd5d07189d1523dcb71561566586595a16e5d85d8ad1327982cc990aa2b4c705598e7d8639ce1525045690f0c73ecc90c9196818309da0a9192bc87bb4a3b4658f31762b451c498639ce7da369a85d52116a8b82c8bf1061f656875065224288128852ba23c568652642651104b956224b505a92e4081ccf327525)
(br 202
(k 8 21 0x3a8ad0ca49c38a8222c448429322a42fc454942f45505543c4084a93a1ce141664d32d4494ba8a20c20e63888116a4f5290a095a274498811da2345e89521e2d443d556340f71e69a88f10a614baac2144b4aba0498ab5043d90f4d44088511e41d030715c413a2b44ca4a2d4ae903126c8849cb2903574aa84a9556345057113543c5d4fb1355e48d969405410aa274c897134a15aae93d1034bcba88112a4ec2ec39a6a169282575274fc2b51f1352d44bd550c91352fc678c72ae59c9398d3223b4b2a3648d110bf08d2dc809570bb16a799171da41c5e879875554ae92505e8c920e2549aac23cc6380d0b61fc468551012748911e16a1dc9e8971262044784917a5983b56124a548324b316a1644a9070b72748503d0ed2f42f4b31c521)
(k 9 27 0x7d95a1e88b1a615a2cc650972144485517a1324682fd350ba5d44295226a4a82e80e88a32cb3847126634aa95d0929352644b96a125264790bd4a42a87510a2341329a917254610711262a48f0a908b2144685512a6489d13910a40c7d9751162cc2fcb513532c6789a92731c20c7188f34c4689d0baa4a64816a5993226a5689519e16a5f8c913a26ab28852de6351b4449a88f166614b0aba214be8cb0aa25445d7515d47c4e8c2aae2ce8398d32222e2548fad25e45e5110991f69791b4042eab095d21e4a42644792949423638b221522b85124e274ed020c65222b098d2d24f42688f0ce1124e8710b22542a44a99243c24d292042ba9491121eb8a225543dcb717a33c4d50b246236ab8aba8e49c5d53b0ba176428aaa522225d53d0649674458b0cf23c39c679e60cf2b4798fb32c2b44d4b51e64182fd3511b2dced13508b32c3d9750cf1d4388409da23c4488d0f32a44e8bd1a6ae8548558e72d43088f11a1564a8cf17a1529ea720fb3cc658ae0b22544e93d15a23d070a90b7152aea2e0ad23c7d8b533a2ea8f89ab4217ebc8648bb2cc2dc6497a1a6aa85985592e54854a721661665a9160972d4cb49521)))
(br 192
(br 32
(k 9 29 0x2c8aea424e4255550f29084aa72242ca8ab114448ca9426942f4aeaea095504c923e2c4168751391372f44b85eb0a2ac588a12022a4d6a9e1941129083aa222543c8909ee4fc328a1162034a38492725a834c63aaa4c82ec63aaab287d965246574a083aa722c45aaa23442e88d9da112504648b114231c9f9372d21744c8952728b8b2a52272296484a097f2ea27251aa621e2aca89414dc43d610a14a42dc9b9a61a67186999607343c47d3914f16a908d30cb4a4678b09da7b832ca319e88832cab17e2c25b90f2aa9f84443d15a5044b929242284558568ea224184551922a4c70b519618e678d322239c7689940c0792ccc909533c128e30ca2dc228610b32ac32c991a615a264c70ad2fc2fca91552c41743a9428da6a0892b4328b531a15a284850271d44e4bb1070ee2fc3ed1f48c4d55d0fb55c0aa5b9c6162265550ab44439c790678bd16e5bc8f98e19e779074fc33c8f8ab40c4a4a593f19e25cf304484c90a9c8bb0f21242dc6513938c7987517a2d458a8e1211426383387b12e2c4458a315a5b89cb3a26a5582c8594c7284589210b75758b0cf3cc718918d147c50c9c8a950425c2f4a3554f70750559422ec3c899152569da15217a428a08fb0fe47caa8cf1962245688526428c7931a2ac10a5b8e71e6508508bd1d41d4b10ad1562c45546d25)
(k 8 25 0x1212d42dca105d0a256879ad22ec818a09ce11220d391472823a83cc9d1214445095615c4e4b116132d612b4fb08a14c308d30fb51c2ac56a8215a5a8a09696842c28d976624688a38a3ac22be5d8e749415ab0911404162afa1e1922c2508b14e419e778b70732d4718d108b2fc2fd390c939c4450118e19e57cd35d41ec5d9e60a315a678e32362dc558879a22fc2049d0a124c1ec950b33cc40c1e44f324584d320d3509d04951c344448b12b46490f2227684855f0ad41ca089d2145e85195f0e32f43ecad08339c2d4931210cb184408c941c0b70a2569792de58480abe31c498b522c28c5704aa42242bc9892c42369a9da11e2d423cb14942c49c8b705734c6388328555))
(k 9 27 0x2425bc3988d20642c8f892a5e45c5b9272862544990113b2d446c928c90c22549084e90223439d010812d42ac205272244945984495a5b8909eea090f0b717e146444ad1a215a3f8e7166284589550569de9d8951262d48795152c2cc5692713a2d4ba8bb25e43c55a46101505710ad2aa0e6b09911622344a89321e5456909d11b2b4a190f24e5c45a9da1ee2ec46cb51da43ca892124e948af941324458ed16a216b18b117b0e46893f1ee206a88b1b0a56862cc9554504bf0931462344e96e142236afa1e1612b4a092519443cb09032ec43cd30cf1922c4818aa9ee39c948e316a34c468d113a192184b716143c34cbb1ec2dc4e8a31c631d010b317e494509111a2404878ae16622c5a8d116e204468a113a2ecf30ad282206b092706796aa887d97615ab485a911184236b09da1116942fc9d494336b48ed2866887796723e23e808e71e64fd7520d351011230c73dc288ed20e569790b733622cab8ab28448d711510e6888808952f44441cd352c44bc9aaaa26a24c509552e25e4478ed20e3cd0f18d142948429252aa43c798b14853d))))))))
(br 142
(br 129
(br 113
(k 8 21 0x49c888cb2fc428612968097ea193b24e46c9c94d292176a98a1ace1eea596d4bc2ad1f11618ea389d94341c4bc408c90c9564265272b6176838932f65b4a3897b1e47d170850bea8a1751713e47c8d0bea4a63cb29451395b46989718e68825e32af2214a39070991fc6889f0aa47c45aa21322145152f13e0e4214a58fe1d4324aca4a0bf264d312f1a6aa85988b4d42cc4c8ad1163442a8a718e8884291a04f88e5d92741c6588b91b24a22c5f8d120e25e659351a62c8a88d117b51c8ba3e15a45c21499236196838a72854f)
(k 9 29 0x1170f724a34d2f13e2fc3387b22228c27e27c9e9967992318b49c5d85e9ce4eca995609ea2e658ad1521e4938d119239c5e90f19e2fcb28bb16aa7853ab619e09334cb517e8384093b27e2a4938b317d39d670bb5544bc1624c82d499404428d627c4f4f329e0ed26a2a4990654e433cf30cb2d4b333a132aa86593d2841968b8bf24e6045d8e72aca691732c9787b0d21e44f8631125e4aa9a11422d45e8f314f214648810e227e3dd27152928102588d6284aa8a913e0d3264bd8971a22ec5383099613e3d8aface15459d272d449c250cb2141948d0932f507073a4a2f4328f320e2ca8a19e2c45192f28e5549393f2a2214808bd1922ec0b5174a695111a8389917e1c44f8a105fa0e264468ed13e284679620f3194b313d2f42fccb0a920e32c5e90a16a0892d465404648538cb1669aa8a1462ec5f89f16632c550d319e3a88b8e710a2b45199108149c9794f2220e65153d2ca92a8608b9ee196428b51921dc5f8d10a628c938a928641d8b08b2a67989917a26a679551668f817856a9e43c2a407f4f5632b4648932cc2b4599a21a28083193215619c68893176404bf04948350c9a87b25e214498a9156c38508a91dc0d6598ab17e698559ee0a92cc4694632e3b4a1855a2e0ee4c8bb13e658c585095a324aa8bd24e644284850ed5c42b4992020fe688244850d15549a91a1062ac4c86b0863dc3dca354d1f31c22e342a79664fc4e4bf27651c3dc9f9570e251c4699619e2fc5189328ea1892ace5b4908c7a9a19d514baa5e1325955112325e25e638f35542fce716717e34c538c917a27e8085e96a07734cb11ee272658b3a9e14e2fc590cf48422e5a8679522b4a141c24ed09434d51b))
(br 131
(k 9 38 0x4bc56d530f304c9811944e4969a25644f8cf5142245f8ad0589e6688e61e6a58588aa13934c8503992134d170459a60d6bd9de1d473a86145654c8911202244648bd1621c45685149912229c568e7345230a992134c2d4810bf39c7baaa16416a5b8b111a10a20446a9e132538469a23243a8ad13e33ca10e74ec5548b8c58d665848ca98e61946593f2761454e49d93f1422b4549233ccc891149414e6882c4ad0b5344f30a906b2d48102a4d350ca293d1ee41845cb72fc2d4a2a8e16e0f622c7b8972d44f8ad1ce50879a4a29e5553b0d316434c8b98b32d2912931613ea190f24e52ced0cf1252920f30d32d4589761212ec8b50c485550852854507343c22cf712f0f32ec1222145a8b1116408cf1451cc5d87b34d5b0d31222c82c92f2466585d8e71969daf219e32d6714b08122c3d92527639c4ecbb0cf3b465946116494589270f22349c899346344259a65389108e0b25184954b1161d4a114b0ec204688b60fe91869a9e16e4b85b9121627785b95a16a4f89497a32468c25d792fc17a6992d1a20a11ad4b12e3bc6489f45c284f712339c2f2798f724a296978bf13e53caf8a3246658a59da2469da6e08e2fc1ac8b0c650c50ccf0ee54c1165d9434fc1dcf70679da494590cf1965085a8cf43c1cc5f893152164508b745c16e29c5a8b117665a9e0b22f4509de06517a2c517322544bc9211430b12044fca92d41948d2ea2441425a8aa1425e4cb0ea21454c3b93f242aa85fa4a1625d8779461321522d42d4491622644695510a494b729c2fc5099e10a2c9a68d84a50f25a1d44a53b13b3dc5f8e72965d49292324e8f85d86589753c51893a4a08d344b712612e8b8488a334c2b4890d3284194a70b728a2283dccb236494488bb13e428929ce24e28c539951ee49429d1b08b1ac8b8689a65e82347f17a45c458b111f4942dd1b1de196aa8ad13e4c821517324e3)
(br 128
(k 8 31 0x474bcb2a369389114639c39d3b28a24ca98a92962ac39c8d9662844b8c909914224e2a43594f1562eca292139cc71061ce4589393e14e6585b9a615926e718a2a4220c4bcb311b15439d3b11b34c3a8cb0e75d438c9f2ae52d1716a57c9f91f1270939667391f27e24e5b93711a34c4dd211212a438d1b0b526427ca113f32cf3053a362dc4b89f18e444658d31521644d4b323e55c5a8d12fc2369789714f49c9f94b2b61dc5d96717e20c65879a3e31ccf18112e12f45ca990a54429d3b0ca1d4548b7a6a52c1fc5b91649c9b8bca461ce5a865a7e14e4f89392f2764dccf0cb47c46c5585ba2e7985b8cb34cf7)
(br 135
(k 8 22 0x13b0ef54c4c8b50ee1525f8aaabe27c67867a5e1de8b9663449e9651550b71392153d1de242da92d32a46c4b42aa6a12d2229a8ca13d29c4dcbf13e2ec688b117a20ca6aca2223a84f485222c684dc99102444978b72523445d87b2d44e46451b524d30b547c7387b89489496a5651f13e16a2dd371374ec1cc7b1ce32a598930b526e408a88ee22247c54d3d4d416a5397b2b62ecd315320c2dc699de0b54dc5b94f1ee8d9e60cf3cd4b236214ef1a21543a94932639c5698909e8ed50cc703b4852cd111354e434ca996a14eb287393947c46cf71354bc4f4bb2ae3cd23)
(k 9 30 0x1272cc2cd1b0e356c46ca11274ec564cb1272fce315a718b146c3084f13e53c428a912e1c6638939662ec38c5bafa4bcafa861c62ed1f2ae4fc5a85bc939495644c89115a2c4408e705ba865d8b32ae2ea8f95b0b146c4b8933cc1c61c65f97b2be4bd4315227c4b8d116a2ac9291f2ae1ce46cbb59c3cc6592717ea5824a6591b52c9d9812e220c5389312524e719530cb142799ee23e1d4a48d317e59c9d85b9c649d2d02dca150c5389f1622b43a8ab1764b4d499129a57cb68a91a63dc5a8f34841668d8b714e2fc9686512e49c3d8750ab34c564bd12517a56c968bf26434c5f8f72d46891f1e67785443cd4f2720b293a460bd26e1326398d2a23b4b31061dc2f4591ce3251b2960cf24e55c4f94b1a225c194c72cc51a761373cc6b13918e8f819d2730e55c638cf2de4fc9a96512e47ca597e1a29282c51f2ec0853bd4f0bb30a594a725a344194a195511a9a86891b17a3a88daea1a22a873873a869285ed251ac49c3f9e6135176938d12aa63422c851515d51f38c1e61cd3718e26a8f89724a23e559960428a620c5f9350ea1c432af23b4604105372d4654bd0ee0d67981acef3441ad250d1164d34443dc2ca2dcd319656c518c74e4a59632ae4fcb4869a4e14222ea18cb27658c519572963dc9f8a761c2cc659da2429b8909761427387389f9de91852d112c6664b493f152204a995732a4ec93a3e2866449192f10a3dc5091f242654738ef19e799790b71e6264d1079a725e4b483d27632c328851ee2864e4c3865a3e5a43495f1273bc76893a5e4ecb1b2251491a4a272a88a7aaa4d53d)))))
(br 162
(k 9 28 0xbea0251c7983250117a7b8ed26a4a4738b38bd2824b4639f650c77833d011eea585b97e26e58a362060bea024dcb51c6324589e657c5e8c717e2dc3896729a5047685ba9e56c77a421622dd3d1a210a17e8d8ef1ee264bf8909432fe5ecb494b2a653c9e96f1ee7994716e3452512108f19b40c4c8912822cc6894f16208f51ce349438cbf1ee39c9486985993239c54cf72f62ed390d31567785088128e8d84e5471ce5645f9211568084e54348c1610bc8511b18c558bd95b272484af94b16248d3d095154208771da2245388317e64891864a86504a390113a23c4c8b30ab34c1595f2962ce3dc92a365b8a583396646c324fb0f625a38c4049f16e29c29ea191e33290897a365d8598e33bc1ac7d9a616e4c9e68b817e9b96e65cb68832922049189ba6a4bc4054f22e3b4a68b105da82585250b311e31ce30d3284584594cea9ea38a38cf3dc59c809572a24fc7b8e348411e9291b56c31c2ed2f1e64d4919f64a50b0bb0952c22244c8972d4808e311a1e6104278f72964843c96a698850fe1ec7184192e5b82d4f331e4ec7791b0ce254818e31064e8910699322d4b109288133c4b88e0994044a97e17623d59079b1e56ca5939202244d10f31a61522f4bb20246c3cc8129c274590f31a2584779a931a2fc9c94148c2725b87f132204778971222c4a108f19e176408bf0b2284b38f72b652c16a5da4642c7793e17676827c7690b2ec919a125a1a6a095112e2442d4d127246c4e8a11324ec3d8e33ed07)
(br 72
(br 146
(k 9 31 0x12d12d04a31c7790b2a6bc91f20609f5345526a0aaa497d18d29231c9d11711eae8ae89a8555a4b305517d574a68575a11324d4a6a96c491b1ee4f442c638bf23e41cbeb2223e444968f71c629c2e8ad0b24f44b865704525a519109d17ab293508e47c978f727a7044495d6644f4b2949214644534ed26a624d113d16241d390b49da704275491922f4fb15a8b8ef1e638c4f8a73422cc698cf0ba42c5f94713d3245e4a90c90ed6449d0412f4204648ea17eae8768c917e2f469a0e4d433ca38c914e4f41d5171a64d4a68ed13522e3b44187b0825d8bd15a588bc96929a1925d97d2ba35aa385fa6a10a9f8e709431ca105fad245c2f58f27268822e22e63858a36b492f3b46486491b2d26957d17d524ad95d17e1873248d9911da3dda104ea829aa0614e27c27c6312e18e2045588f31a154bf0ad4d438d4d146216b382c93a13a58a22e8827d1712e5742fcb118e19e51840d5f2de54c718bf2ba2c51f1f61ec2c42c4bb13e8383d0c7284548c917a17a888638bf27415c4e863abe2c4838a106891e5981b8891425187d8d15240c75250b22241c531d4216af8afa2e1c6208bea9244445ca70a741c2f4f72155919108526a264d1342102c68b1992216635a704711e838b189f14e1651108546c2ecc68a12162c45f91118eb28649a1224504f708515a134bd0739562c45a4bf0ea3ec5393a1a21c6839531de39c7685da2e634c7876a360ea648bd0c918e38c2c89d0ca29d111323dc194ad4b42ac328a715914e5d8851522844c84f8ab132688d2a6a0ca888559a61a25689d3cd95)
(k 8 26 0x1012656713b344568bb14e52c7b888880a722645386515656c9b91b29eb28ae9f61592ca41c8da72204cc91732a5e5a90aa32245c9511f1854dced1651b50ca9c82cd393ccab92f0bf41d3d0a68c28cf17e29ca4b4a34a9e98d2544095323631c26e47c3cb4a3eca49410aa3a9012bab687693a12a2ec6785d9a231c2ac670ea0ca388568aa12a4e4ed10f20e4444e8a71422c4d309520e47c7b16623648cac8713ec3442c565166324f31852ca5342c4ad18e4451711120e518639329685390f2fe3291b2cc808a11521ec4f8f31ce2ac29cbb13a13246c8589f28239c5d8ab0f65f8c90fb222638638e213234c8d87b0c639c558bb1e62a46484d0ba284610fb0e23a831c649f62a88d9513b41a67da9a26e4045454d24668831d1b2025045f8d12ce53cb79111de5f4879534e535))
(br 182
(k 9 25 0x1ee11b13945c4e44a9da43c85869694a080d594b488f9212924f47d8a713212a5f93a11b3b44e91111ac6862453aca674508ad09d22e888538d22caa08595111842543ed4726422217456aca2643cca318e1e4d105d94e64a5a0d12745f8d30c22f4598889762a868871b225049084b2c2444a98564952ac1551b31a31c408348588aa28625511102968a693a12a76b0a18e2b6968bb2a21fc4b89f1562fcac98d1922a450a0207a275292ba15d1763bc87879166274254c91a67d8b117e1392b4508b13b41a4a71012822552d079aba4b4558bf162174a68a334434453a221f64b49911b1620828888f91118e1f64184bcb343c2cc63a724c8969e60972b4638ea1a6348698c72ac1e451902146468469762244a86393a32879869a1e344af94d1da0e347ca795b21e9cab20a6946909610fb4042cd4f0c93cc3ed0f0fb4b421e7993920268911155350cf34d0733d7d2364dca49391322c43bcab1ce2f42095d1212de585591a22fc3ecd28ad1761f6a8877a0e242c290b3b424252c4ca0e45c8590315646cad8508d13eca498d15a0ed23e42c56a52aeb2a2c2264bc91f33a2c4508412862f476b42076a369caca09920416240b1221e9c8bd15a9688f9171de21e6796551c236a38ac9a6808b08b092914655cfb2ce504ad867a3e3b4558b11ce26e8194d1de2fc40d3913926e8d9014d4b5)
(br 172
(br 32
(k 7 19 0x2ec8589b9a61565982cd0b33c3ed230cf50c778bf085a4a638638ab192af89091f11f2ec778c919e2fc63a7224a42c80a5e1a28782cd0b1a12acb70c724a42c878951e6418598559f620c9696f2a650c778bf45c0572ccb523e50c63a221a683a4a2243b8831252a44a92d2de3bc8596717e404888838a32164445f8a947c358799662ca5088f9034d4e3)
(br 42
(k 8 21 0x2d50b1ee928ef20c9b89f1de798a1a9e10b2851710b14c20c7b0a34f420ced1a121638c9ca0642c7188d20c5e8ef26e4f420cbb23c45c47d033ec1668596e26a2dc5da1e1928089284949696a418e311a1c45d8bd1624dc808bf23e888808e31064dc778db8fe34c4e8bf1f64a84a90a0cf40c7d86498e39c9a9231254b416a7da2e23e7b90f20211e9e8598d12144449516eaf8e323e53ca193b0f67990f202234a08fb1da324418bb17a2542ec9f17e8382a641c7b8d34947d8c734e43d2d29a1445bcd126e5f4c29012c221549)
(k 9 29 0x4e426e69c73abe1a6818e33325f4a0a4a28e2ed1108f43c284324b13cc2d2af94121e4fca895d29a59ca195b6542859d088abe4a89c9252f233c6394159433a42d3707ba1619e7994317e38c5e8c927239d251de0ae54c5f95b1c68b815d2519256cbe89516aca90f6dc5b8344698fb17e2f5250929c65d94121e2a429cc92a20a749450a720a94b49541c0ae0f25a85593a1e6128b70b141c1e48117a176328588e21142d441cd318e58c9b9110bb5e42b08fa0641cf70c9332d2a4a25521045cb54945f8b19922726885aafa134228bd15223457c9d0b51949190b21e17a43d11286332a08955842243c9214042f45090f1622a44688193a2724a95107992a80a7a24a342799392ce3ec6393d14e3bc42c79a3e2fc878b74d411e928450750c7214215371de32445c836dc328478678831ce634968db9562ec572d44b4fb1370f33bd0f0f347c24adba7a254284418e34d413a4289526a2d5010b511a31c3f8951769c82844e9111f631c598ae2c43888d26a106284978c92a23eca090126a3a89573440c9e94b23e2229b89b90142c5390f1ee24a7d8929061f64a89f98e48c9aabe21619e8f8c3a6e31c9089b91f3dca887b9a62867787794e21620d0127a23e768778673eca308526a2d4b70810ea3244f8cf16e10a2ec1c4bd14e175251252fc274651da8383208316653c9e99e1ec7d8409a6144388af89523c1a65a95634a4482b9c60ea5f88d069abe4e86784e96e8384198e0854944487511a0e24a9922c227c4a88325a2acbd12f1e641d010e3057192799014d46909f1626845e8c92b657cc38e72e64ed6f0699e68b8b7a3e2ec7d9a510b54cbea4a61458d0321e16a4a82ea6a4046448531a58549)))
(br 202
(k 9 25 0x10227442a825b8a0a46282704b51791d464846d2325413a92b42234768b09254d416a94aba0968a22549188d2c22143a97d505911356943ec9aa1e17e2f43ec21525324979791252dc2dcb512f3b42142147dac2ae85a8a94d521092ac216e9aad227a0a91325b8429924d4b49914947695d25a3886782dce312533c798c70ad2ac4caca18e7788396a29a7682ed4d6942d52f16148441c2b52527c30aa6a3e30a2ac8f8d32b626464aba0e32b4710e316a9a843d4348d1116509d14e6455d2422224a8539922ba8b85954127e46c979a512a5e48890a634595694044845591f0d68896a3448b8fb083a5a76888b320ab444b0ad21f63b4b092163420e888811c62cc638bb5f46145990a2a2d08534814a42b45d8ab1e65a4b08ed17e2cc8b8e30825b83b49516e9e827ccd90f1e62b45e93d34a634be961535491110c727c7791b19e34c7d8479760e24085d88e0a32b44790a13e5985688f3cc7b84e96e15a2dc8908316627ca14942cc888a11f64a47697d2425852308f9792b62c4fb17e5bc8892d21e45c919511213b47b861324222a88a9a9238c639172425a4b08c92fa8086892d1695843ed511de25e87887a7a29257d010b5484104b70b16841c6208ef17e888739030b53cc968b327a40438cd111143c77887863a4a7d8879da2a240c88a36418518e71ee47c3251b2de1e67785aa2243c574d455)
(k 9 25 0x1071562fc4088f0aa40c328850cc952674be8fb46cb383252528eb792321e69431c8d94f1e614e928f71de3ed350bf4a429c468c711e2741c55d10211e2a86533a59c94a2e25441c929351f65a8c290f2c22fc274ed1372d440c951a15e434cb70f323c15a7da161f69787193941c6151717905d1172dd6128e2069a8819921924e8b0b3222e41cab99d30a5bc7391f2be2c2818fb53434c4d4f713a325a149466cc297908130a4a44aa2ed2a420a92144c8ad13a1025f91b08227a2fd3511a17e878955a44e41525d8ed13a242698bf494d089517d2d4d29650b52ca94890a46102b4b224b40b31a6325372a651cb797d31abc8590c2af2a699114d53c4782fcad2de23d251653b45bd1f14f30e9c84b5254bc6949aa420d62746488533a53c5994b16a26a9089529a59cbe9a558438c5f8b345d1108d8ca12a9a907045264574328bd11e635610ad1540e47518518524241d5d2142ca9ea2e2744d4c912d44501))))))))
(br 72
(br 137
(br 146
(br 85
(k 9 28 0x6442ca1ee23c5d8a917e3447f2055f07534cd28bd5e4988d127e2c45e88915f0ea65867a3655c7d8a323e39c479da1413b4548b61a63dd330d31a29c8ad0d31024e829653c65604979410aa59ce08890c72844e8448f623e5f854a623444e4e71760d133c5f8c71ee264ad1e69a89a83a8ed09c4289d0425e4478bd22e2a4348bf0a94c471079a6a624c908da8216f53ca98b14e4b48bf2f2274ae8970f72f4ab8a90c75643cd450f72142f28d9922b28b87b8bf204ef13d1ab27a07e51a722ba9f842a8a146af8cb1e60c73bcfb2a653cab92f48c25c53cc72ae2fc7388b0d34fc8b9231de8882f4f713a19c4088311e2cc588c92d24449893b1763442cd2b15a38c5f95323e4bd0b0c717e2cc19c988e31ce594699911ee42864a36102548428ca2c64e82c9e61462fcd10cf13a2fcb288f1a62c49c9a528a4c84c95a1625e8504c91312846886992e57c8f8672163ec7b9171322b45885e9ce768575691a95949885531a6945e8d344527)
(k 9 28 0x8f0ef2cc568f71064d4b10f73bca390711b5bc398779c60f646cd31171665d84c87b25cbf0e72744e458c7b97e918850b32a65043f8ef1c6688738bf28c1668b8d13b42cc719961f628c8b98e06997e5884e8992cc5da161761ec1c4b321631c268ed15a54831d0b2c625c3888315f1a646cb312f48c3d8658aa2144e8639172161ec458e3146778891a218e23cad09798e738c616605da7e4796254c388a310a3448d89d1ce79817e554998f60f67b9c62cc1ec9f89917e3dc9c8ad1112cc798ed23cbe8598fb3324c4938d32fa5543ba3617e265450f71c62624790a06a1327b97d15a514128851f646c46cf30cc04a598c60b33cc9708595a45c3898e1461ee31d430f23bc918ed1167397a2840c61c4a904a1d48883d94632c2a88b8838f632cbf11b10238c4586311e3bce70174bf0d46590712e07431877102044269620f6448858630b31eca113a6484bd91302504a988915a27a5148e842902638390ad4c418d470a91624b89889728e6582b48f18e5e8658fb12e20c7bab215a2c49fa222843ec4c9652742041c49913a1d4b787b072444bf0c728c2f42cc7787f13a2fc3896b26498a360c0b0a53c959662745f8ad1621042c9410fe224988a112e54d350c703724e8b9921a62b47d91b2ec264588890652cc2c48f1355f417e98aa616418ca108320e6383a872162648a390a1125e8224a326a2a5410b118e888264594b11942a8b78c71d44292b192408c207310a3dcad1522244b8552f232c64875102264264650b351488846c752842044c93a7683d8639272fa1433dd1b2a62b68592f12740cb3038a365e8cb03a9663f8408bd2ec3b54512e18e1eca1344cf))
(br 154
(br 42
(k 7 20 0xd119619615a778d31f61742b51121e50c8598e2367682acd11627387707f1de192739e62ea39c568bb57c1272ac3885d0ad31c9b8813448185585693146cba88124e5645d57928a768ba9921761a22eca30ca254648c20c215a68a8220649c9d06144428c65962678689564dc818930ee2043a946272648bb2aa05d28d7929e27427455a2205e388458d11565988196232cbf)
(br 50
(k 8 25 0x31d2f33c4585ac569ee31c5ac4c9562a28788b246658599de0b333c658f71412b42ad9d0c74c487a3612a1e49d02364c966679271de14c3088312e1969796218e43c4e8f70ee33ca18672366986791b1964ec9b91f12e57c3184486399625cab12f29647ca393742c9187b9da11b345270412c457c7728c2ac15a166679461d4c739c51c33c47ccb3dc33ce727e49c39cab11a28c779e619e14663881236156a297616602747cb79a524ec299d2645181111251c9784ca0225e3bcd10ab2b4c70fe0ea73823e39c979a131cab0b22a48d0d13cc2acbb0d32c5390fb1de42c8193724e10b1f6639272de254659311626787f13939c1a633c9590b2cc4693f0fe4dc798951ce3084c91613a8d8274c710629a2202b5032ac8d08e25ca18cb06124c408cf1de0e719e57ca31de1d433d3113a43cd10ad1fc5d833c991ce43ca916234c4e4d49310c74443f8771a228c938971272c4698e72b2598558f742cbf)
(k 9 25 0x1e63442ac3081b1753b42cc5d9a2264cf0950ad2347709515a3f83bc8d57444456a6e26e2550f0549921a4e70352040a24683919224c2b8610a6344a287931c06b09e3cc2c9560a8391ee15c8887716639c408a90a61846489a02d2544087a0e231c338d30ae18e5584d0b222c2b4e71590e41c4f314214c33c9511a06a6493a0bc91a2cc568e70d42096213d31c9b88128a679850fe39cb30f646c4689e9622ec13267a563b41fc530cb17646cbe93734444833d1b18e4dc588e72b42c5bd0bb25c5d11b156264a28212724c4448690ab1c4255110992c42c8459661461664984c9622544b8bb0e72a424d411742044c87a1a22685d42c83d2361a8c72b419b264418e21449894109a1643981aaea22c3485736a06ac08558a62c40d4ad274bf0cb11b1265cc5186728e4dccf05d1964b8678930d65ccc705998e3cc648979372363ec4b99611a958a32ac2d646ca399628c7790f2761ec7989514c15631cd11da22c6491213232c518c91a636a9c8ef11a1462ed1b1dc1a253c3b90f3cc8d8c70425cc449ce0d390b31c738bb12a598598a33241093f2e614c2cc9595688828cb313214c659620931561ecaf8cf1ce254a31922ec15cb11121566885590f0994447b83da365d49c9661965d5312fc75)))
(br 162
(k 9 37 0x1630f24ac3b9b52cd032e64fcaa99d3821fc46838a36684a88f71c639c778c90c7224458aa9761523d8f308d9664fcce8f71922342c95522e5f84297a0ba5086988d0a92ac638c92a2684544d11161022a8931c63cc5f99633a5881928d9431e61e67b8612145f8478ca0e24e8429a210676824c852f425e42a06156168b14c42645584b90a23a5997d2b22842fce70f73cc6889d0aa8088d9333422fc45951282154768bb3123445e89d11d2850705d1170852be7d9331a26845f89d4c4ac907162625271751ce33c919431e63ec2153d39a236308d10cf284282649561e658907102624950991ce49c798f71de0992cc5e85311a1525590a1666988b11e1665f8678935f45045eab2262a38559761e62ac951a909526245c610bf264ae8e68225642691d17a234b105f858976308cf2821622ad331a608265907154264678e71267d8ac8469266882ac8511619e4a9231ce508778214ab1849892711a504548b132539)
(br 170
(k 7 21 0x1eeda966134088a09765f4468639522845686d4bf2764dc478bb0932cc5497a15d444b10599324e4ac8f715a1686385997a2c456877a7234cac93111b0f69d95f4cc1eea092a19931cbe8951c653c9ba460fe25c479f61662640fb2a51b24663859a220b4458a093123a57c8888f11a2a84c96215a4a81687136a1fc588ad1ee2a4bf39c222778e707515a8e9da0359320ee42a3a6a44a8592044cd0b)
(br 178
(k 8 30 0xad45c2a42b4479961ec4087f16d2ac9908f5445195f0ab49c4748e9521acac94131c8895f24e544988570f62e8549e622c22cbb0659561dc319230f633cae90f262224838f30ba2ec610710ab1fc9390f152768918ab34c264264c71026883451d1d433c05a8e9991d4a111b1167384e4a91312ac68833d4315624c9891115a1eca30b25f85595f27a41c408a11ee344738ed1e634c8d93a13d49c14ca91022fc4589d3244c48d85e4652661dd1d3120fe20431a2211e4598d075274444ed15a58814c838a3214308d113246c57ced05a5e84048f12e2fc6591b13a3244f45f90f26e6348da621da2ac64a2217a5d49189d19234ca09075443a8811392c4324e725431c678bd2023cd0b)
(k 9 36 0x4ca3a2b4688bd2148da7223ca39992f22fc6491109ca6e599a657d7d2ae2a48529610a87865aa21a6938aeb3210c188791813dc4458d065ababa88f236c2834d5d27246cd684d15d272ba97d4042ac888639471ce5cd39256344214569476647b91b17e325310998cb214474cf1ce54c478992363dca38bf246324351991744581515d42b90a4bd7d1522c45e8bb26e23ca088ea2276888ada08f0d11cc2f4ab2147688091a10ab782648538c33c4c8ed0b3405bd10321e5a499ba231c8e81328891d33c8b947246202a5842a4e1342acad19609949cf321ecc81844c97a51c979572661663dcc905d2a46890727e24633cd304a9ee25ce308b9562a4cb0649562685491a05d1a2e88bd2622a45098e2229d8638e32b4768698799ee38c9ca3a2725faea111246699312724fcd2aba2c53d09c8128e31da23cbd4f4405372362ac738c92622c41104ca7a3b4ac9412ba5b45f8b115240880854a724c48d8810b44f48891d06246cb68812721e819633d910e22244797112a60485202564a09111ce4c44695d02a4932229e95d2ac12e428a610a56819c679534f4518310861e48d8813ec10a5589e95d11a679a6085444ed1161666888d9762fcb68b11944c49d0bd0808cf08f2cc254ab2f48e85e91a1a256a7a39c474ed0ed0b44083099215a564a111d1944f49d1622a841d5d11e4e4173264509071e6ae808b31c3b9074e4acaba5188f34e156a98e317a664a596915d544408f72360650d6559671392223cc3f94322e33c444a3126599991023b44ec99af2166b48a992e1969884bab222446c558970a6234a10bf38c5ea3a2ba4e82cc9cb1638c5f9a72a62044e8f7236a0aea254214bb1922c475))))))
(br 147
(br 146
(br 136
(k 8 23 0xa6840c6997e15658896902b28970bf29c5e8408aa2cc428b4b4a282978d28b2af22ccccab218e166216698ef2fc648bb0aa2f45bd171da11e539070ab4ac2fc4110a4f85d89d19e41c29cbf07126431c411653244288b97a2b55d16513e2c80dc8e97e23c2acc91060d6308ed17619233cb10ed2b433ca717a164a30979de778e31021de2b92f0ce18c532664ac27d770bf42c14d070e340c4e83089f31c575170ab1641c4e70c73b42ba38c6111e2b4bd1a90c750c8e8bd2657b07195622e47c7b0b339c95871a5a0f68382ac419c677859a163cc678539760aa5645d0bea625883c8b22154f)
(br 129
(k 9 28 0x9894e1c65f8c71ce2ac2c453a2e28a5488515a1a633d6705d4c4cc93f156574698770e2224838988eac196718e214610558cf28ca103a962574c699913a17c6397d10ae882c48bafa57c83969112284b984ea669785691b20e47cfb07515a284978811527684e9321a14dc29d1b2be38cbe98b0ca6644289888f2be698ad15219e509ee4f433c58c790ce27c7993f1ee39c718b58ba46c3dc338ad2ba38c9f90a09f214d31531c646c4f97e15a1758d0cf2162845504c9021949d02aa3634c3893f10a27c548e71461e4509761ee31c31c9f11b39c798a613e564fb13d06395a6784f1322743c86393e39c7b8b10bb634ed64423617e3aa622244c8ad10a5e8c58390532ec2b4b18bb2fc9e9350bd19e5a45f92b13aac84f9f628a768b192f31c515390bf324236274c91323ec7386318e2f45d946a084b8274a32ac448750fe34c3cc5d8bd23c3b8790c614c46c851591c4292678ba17a8385598e0965684793919e25e3890b17e524318ad1ee34c5e9320672ac4c86797a39c7b98d3b4d1)
(k 9 30 0x3cc12e3dc4f9de39c2c97d0f65586513a31c698cf2361b8104b11842c4acad60a92ec4fa8e17617a31cab16642838c8f2b25f86488f19e214a707718e3249e942079a9246cd486b0f23dc2ccbf14e31c4289d684549022623dc214d3256768b587dafa574b495a292292a09320ef2c43ec9f08f39ca592b14b2645acd30b7a766783bcb118e39c53a36046cb34accf3dc38c4f4992fc2ec07f0dcbb15a589e6c887384c9e62b24f93b25e34ca98a11de38c4f412cbd2ac4c4ad0b3ade38c8d976176a38a38d32fc2eced18e68a2e1e68f89c99128c27c256644b334ca396318e0e25d85d9e622e4ac1664c88f32a20cb3b225e49a95933c524719922245acad17a21434c5984128a33cc592b10a2247984797614f5f4b497a22e2d6308b21e65686783097e648a398e0cf6351f1ab0c7644e31da0c952c4bc9f3ed41063b4218e4f8f7284176308679e634c518a126e2744f95911f14c2fcc70bd38c14c678a32b43dd3505315a38c8b9561c61c6298cf3246444f9f63b53104e88f34c17f2fc9f4dc5087f1373cc8f9330b333c61c850a79e65e96310619e8d8429da236a38978850ee20c8d82997e4acbb15b0bb2fd530cf2b415ab198e38cd142c32233c8f12e2245389f26e2ba638174a90a913e478518aa3dd410c938c324679372a631cae8711da3a86793a26442c4f8991625f8678359323ecd30c18a2a5ed094219e2fc71876976568505592d62827696913e264d295d2f4176408a70572f42fc2eca327c4c851b1e2b4698e334507)))
(br 154
(k 8 23 0x8591f27229c47cc712f1ee2c446cbb17e25c6789b93e42d6b19e254a389f1524f4ac88126e42ca989d47d030a8a0634c7da9a15642c3a89513e2fc42cd31ee4ac9e89714e4bcd11233bc12f3ed1b39c2b43ed2f43c40c40d394744e45d8cf1a614634c8f90f1f61a26798e19eab897a8a4dd0142ccf4b4558950aa69427cef2721328d8d2a062ec648c7099504ae895a6613243c77a3e4bc33c77a9e15a2c852d3339c6653144416616620ccf3448788d2663242ecfb09f1ce55846cbb3bc1745994e1f66985d8a72b488818cf7264f3)
(br 162
(k 8 27 0x11d11725e2c4a4a723b4649311764dc7797a234548ab13a2c445cc92f23445387b8e730a2a4639433b44c9370b4a727783da3a204a39510bf0bf33ca585f9ee80a360ef4bc4c89f2a24ec4b90118e2ac46d671027d880ab22021a661d39142274648b12ae1034bd1d4f422e9894f0ef3ec4f93727a4752309911723c7b88d9de48c3ed9d2864752d0c719e1325f8fb3124ad0b08d9662ec4b8d329638c7794327a564968428648a0a5e3bcac93d4e49689945c53c7ba1608942ccf0b111727a68a3a176345013cc162328970f627ca68a126625434cd10d14e4a086897a17a428768992967d858a7a152808a688514d10a9794b1f64f4c70bd38d07)
(k 9 27 0x3321073b44ad3109f444448bf1a22b45503885ea2229c58a5a2b415076a623446489f20e428988fb2e61dd7d05448f5bd3d11138c044888ed48c5f429cad222808744ad24640414e96b12272be99d1996a438d95147282a68ab2b234a4b453a229e9412f241ca3949236264919953a2132888535796646645e98927252480a3a272475691111074f5512141c61fc5d13e1ecbf0968d11112f54d2d25644c97d2da4f4468c715a2b28e9dac28689230ab25a6486114e0f69e84c54d2c4535530a738c3504aa824c43b9070b34442aced09534c1a62acbd23c29850985266524a096d117444bb14d38c4b4b10a14e4688bf192146638990b34747510f0ce44428d39574324236a68bd4b45f91722229a688a707b9da1e4449492825688da462223b56914d22271896a02168a69112fa1848b933022714ec9a933a684a08a9132644ae93d2923448e90211117e34d9520e3cc5197919229c7d8ed1a24e880939282272638e72b24c4769111025b4968c28cf2c44b4d317e23a5485893a32a3a869aba0ea688ca2ba29c568a92924e49e8329ce3b42c9310bf09197e42c8d8409ee11e46ccf1da328d32ac39c569a207528c3f8631c6206548ad50ca6808e4c9461dc3f8971c62b5070ab1ec5085188f11241c6893e0e32b4c688129a4445489f2ec2fc539070ab2642b4e32664f45e456976534769620ab4ccc91172f40c25d8559a20ea678831422645385d95a6344e8c927a79828c4f9da14c1acab13d3243dd4f0774ac2f50711738c2ac990f73445388d8cf29e4cc4f8d122e43c859591e6192718559a65d8558ca23a4090a22e32423cbe9591922ac4c4ed24643c8b88d9ce11e3b8839c60f46658d2f43245314e23639c9f9990ed34c808790b11a23b4558e314e27d2d1072024c453b1a20e408c192d444bb0c92746248d8ad2221ecbf25565))))
(br 152
(br 157
(k 9 29 0xa629e146718ed19e4788d1a61622e84797a0ea5f83a8e22aa4f85d975284688a906717e56868aca1162cc3587111a54c768d12ac538ba94d24629a6483251b654538d12aa54c42ced0cf69446c858859755bd110ed4e45d49f25410b444a88d12ba3244faaa534a4a6e0aac08f6284698ef0c615c5489717e29c3986904a3244a88d37a1d4888711115d4534baaba27d351030bb3023dd0b1352b4575570ef26ab783caa63ec9f9110ad2369983bc508cb45d39071a162168d80a9662667785e8ae57c538a129e9680d4bf14e154978f71562c4d319526a534aa96517a27c9c95925a68a4a0bf28e2ec918fb2c44985595a3b422c550e211634859a222162c8ef0399627985584f2141a47692a12e31828cb134c2ca15a7b95610b2b46b0ad39c2b8558c61e44787688b28cc70ed34411e588c712618c2ccf31d450cba93327238c3a91b2222c48d19416614e639a22164f4bd3423b45d8c90aa93d215950d32de888aab4a1392ed650f722e928558b31945d4a910f2c49a885847a2e2729789523e43c5ac42d7522e65442d2546c43c8da6a5f8aa91d2b25c4b295d1e6634a688511b21e40db72a257d370f71115d431d551ce1663ecef1034bc46d0b1553b44bc9caa6222328f30f34dc1528d90326e31cc096b222928b78cb4d54f0ba9392ac79a561a211b25a4fc69a2e25ca5951152ba9332ca1a2858859f626e1335d51769425eaab2a2225382ad651944445197712e3cc8e847a0652c738ef25e47c9f9331ee27e8d8699a2929c6da82fc6393727e48d4b0c75d49792b23e1c64dd1b1253dc8788d8f74d48096522e29c2fc718d319210f2cc8f1422c4518649da29c798ad14d34473052cad3dc344cf11e43c4f8a70ad18c525371e62867187991a1063893340c9d)
(br 167
(k 9 28 0x42aba1ec2158113e3245e85d2222a24a854a5a6d43a835254c954b54d31a07b4442fcad2063ec6994d10b32c878a713e13e15d370b139c0f627ccb1c640c1fcbd14e39c9684f95221e6991e2be4b48d8931521d47798eaa8888c71e62b49d0659872aa31d0321e594be94b0ba21e2fca988194d31c31d5f0c259cb7a2237a52d3707395a9191d15d2222b52f12323e3246896f21ea8a6a1653dcb795b0f742c3dd8328e2369b89c8d318e3bca3ace2365f93d2964fc4bc8d93d0a73dccb9491ce236a18bf2e6554a595140c1268b94b4ac22e9c9f612a1eea68ab4043cc478ca0f742c4f9471ce3cc5fb3a29a51c7390318e9993511b48c96a8a0bf46c719431de79ab27b9e646d5f1f6236b78971cd2a432d3d1ce55c56cb9a7e1e6b284695a1e6328af8ea15f184d0991474ae8688ad0ca968e694125a2367989d12e5749e9de8b8798ef2aa4f4ae9512ae52c7392f23a32c80a461de3dd331331523dc7191b47c3eca598325a2fc5697b2be51c4f83dccf2f651c2a9965ac3ece707f1ee7988da66236a88d323c33ca094b0a627ca389715f19252c4b8a917e594f70b14bc5055515a3ec604a893f2ca52c5f9a21de9191f2ba8586385f92d23a8d88da2e29c4b84aa6688868a6aba82fa8599e3bca38bd17627c6495309e356216679370ee25a4f88d9de25c538ad2c434d230478c946c9189f25a5f82ecd5a2e17e9c89713e52c7b9c61c66387b9ce15242d1f0bf4443cd350cb2865ec9aa7e1ee2ea8d95326e6348f9351526649194b4740ee858ef1561e4688e324629c638e723e47533059a9697860d3522e236a188d9ee3328e8aca3e222998a297d2a433c850bf2b23168fa5e0ba324174cf13ac6845d7d0f2564588588c22745092308b52c2c4531a21927695508f12e5e8c396327c33c2b90a4cd0b40d25)
(br 177
(br 57
(k 8 22 0x5d8519ce33c5388b97e8d93d23633c9eaea34c8183d25a88812a3bd1b2222a4698855d53910b222d288894322e43d5d0aa9ee38c9b99611a42ced0fb11757427ced0ba388678cb0a738cf30cf17e3449d0a310a3283589523a25c5f8809ee554ad05599e24c5e91121e2fa6489d03f95a32cb10a727c196958ea4f4718329172722beaa8752fd6508fa064dc33c8590f1e620897abe2a6a585693a10347cf71534ac31d2310b28c19e598bf46c14e3eca69416054910f2068e8d282e87a445bd0fb1de42c648bf18ebaa6a27a32c598c719e2fc7683bcbb2be2fc67865a6a29c79a361e632a8a0e23cc6587f10a46c5584b95a1ee2c45386b33c3b845cad10a4bcbd06913e4e8318ef0d6284750cf1a62cc388ef1c63cc5d87519442c68aa617a33c558c913e4e45391d25e518888ef15356471858a2e7d81ecad2fd25)
(br 27
(k 8 24 0x7b8ad14645c3d93911667839d1b2ecb11424ac234d10d207a4f8750bb24c2ecc91522160ca569372fc3243290a2f46588588197e2366789723a4045d8809ce27225ca310b3ec15a67a221ee8b8d30973bc46c5691614e3ed450ef1ee7988b8a89ee2f4778bb1ce1de53897146428659171ecab0b30a12ac5ccc91524f44e51113e1e44e8bd0ca0d6156598a711620c3dc8d2aa2f43c89d08d19433ca91ce5684e8931162ec8b92f0ca1d46589f1c424c494ad2fc42c658689de4d42f4558e72164d44f9f634cb28859ee474a331c2168b88893e39c45c930b317e2f4ab0bf1d40f49d0c717a5b4968b117634c5fae210aa285f99628642c4b8e72a25954d12522e514859653cc12c444e7194e3)
(br 47
(k 8 22 0xab33cb110b2fc548ef14227c48c8d2aa1e6a286788d28a2e8498350aa5144f8a11c43dc9d0bb34c33c598f31f62ecaa94617613a9288d3441566887999e2745f8ea14e4ac5f99227a428688b1176324468bf15a1d88d8971ee6583d8bf07b3dc6d4cb2aa29aa28610424e43888513e3248888d85fa163bc6790110b3dca309f1e42b4690ab1ee21465055996324ba89aae61c4429110ca3a98e2220ab20685a4a29c4945fa2e0eaaa853a661ce45cfb0b10ea30885917344e3)
(k 9 28 0xb30ea23440c9f17613e6886890a39c3cca9032976344ad12e29c2b4298752fc1a23eca38532745f8f60cf274c90bf2f4658738bf14e14e27c9591132c29cef1460420fc0688525c29cd30688fe25c4f9e617e858958959da2b49e8a70a60f65f8a31ce7b95612f22e4dcaf9561da8585393d3dc3b87bae61a27794718148c4449321e1251469c96509d1a27b89c91a514cf051a6a738738f21564f89291b14e6482b4a313e4bc45c9e8d65e82acad17a1948797e6388585fa2e4dca991f1a22147d8770c925c5385698e3bc4f8929772ca2144b8a72723dc8e92f0a7404a30ab15a25c3b8fb14e8888b91b1ee798aa8ef0bf514b291114e7387789f4cce30751a261cd1296504344cf13e43d4d2a64dc184688ef0ec345791791a2be857d7525e4dc8baba18e2224294b2822a830a5a1567d88b14e0767683b57d4f40885d8bf21e3bc698c90bb17e518b3077a665488596229c3449f554126428979563bc8f90f0ea444588f31172cc650710ea4e82ec55a362743d90b0852a42ad4b16627c5e92d0f748c3c8b117e4f545076a061eea6881a5e3cc8780ea76a06658a309d37a302344f746c53433cad17e3445d89714ea88444651745354511b22242d754d41466389711f4447b83b93e55c5587da6e2365651709f1623f87b94722e29c9b8ab2fc3dd1d25e17e9f83dd174e415a6789d1561942e8791921dc33cb11c622c32c9f0ad2fd034944b))))
(br 187
(br 47
(k 9 25 0x929812224b4a88cf15626e3b88197e236634969412663ec75064ae2604aca5625a17e4ab2a07f344931813b42ad3d0f70cb2c4548d32061a4a888893e24d550e31a24cc87aba0bf1d48d1372a29a86588d11e444c716f09546cb28f71de39c9b8558f71161a4aea6a0a32ec930ad2fc2fc589c63b42c4d30ab19e6883a98e1ee5d48d1941d443cc913e254518a111a1665384f8c727a24c739762b485073a6a31c3a92d0a949445cbf13e17e588ae86595651ca896f3ec9e89aa021628888f0d328e534af96d2a24f49689f34446c7389a9622144f858a223dc819a52542cc998bf11131c69a6e18e2c440cd138c4d465a1ecc8236679621dc48c539761569e8c90651a42ea588ba0a64f8569a232c2ec3294d15a154559c626e2b468aaa246554930ad31c236325352342a43b8648a61949e8931552b44a89e94223631cd12157d0cf0b123c568d114b31c648929431a64bca597e20243d350cf18e2b4648a717e3dca305595a216418570a318c3f8f311a34c2fc712668193a1522141268d8cb2cc46cbb12a126254f30cb2ac2cc9d065a2e5884f8b12164f48f05d2fd45)
(br 37
(k 8 26 0x8d91d0f710a7b92b28639c71a6655c3245ea361e44e8bf45c34c6511b3bc4588d8b10854cd1111b42c2ac5fa5ab98e326e4443b85d1763449e8bf13a0a922ca30c22845384995a2362b4bd13e116194b159438c4bd1b27a7d87b8a726e2c4ed2a613728c718d31f646c6583a97e196688a71521f65882fc8d9465e839c8505a5687d8cb25e38c3bc9f1524785e88315a08aaa0649ee4accba2e3441c65d8ab46ca589791b48c5e82a8f21965885888d9eeb986597e0f34cd3d065a3696a8a13a46c918c717e34c658a997d2025d431d1b3dc7786594e3441968d91118e5649e90b3ec4450f0d15153503a842cad3eccf13e15a7b9170bd3443449a9ce0cf2b43a8ca22e42cc90fb15a558214ad1a242c7f02acf365cef0819ce42c28cef1034e42b4f719e5f82fd0b23e4fc778a1a724cc7b8ab38d25)
(br 27
(k 9 26 0x24617e888598ab1622fccf17e32c7d8e710ab783a98eba82fd756945d57d1115e450d730cf1752ac6389d21e47ca9a7a2363bc859c61172151d10b0b14b45088525e4f55d04290b5d4ad11125a11a8090329c0ba2b44995131e5b44e8bf0aa51d752ba40c9c90f2464f48e9a21560ba678bb1942748d8a195f1464ccb114e42c568969762162b4ab0651465481d4bf31c2fce30588cabe89e8a8a9a194ae90a0ca46cd35941fc3dd6515642c5889311a3bc5953d0bb1d4639da14246c538469a22a45886999611a568318bf42c31c4292608f20638c9f1ce31c2550b12e2c45487395a18e4997aaa83289d13e29c4b8a11a61e6558a917611b2ad2f0e32c44e53d11b1ee47847a0223624c5587927a27cc717e23634c254d125648c858bf20265a8a14654c24cad0d127429cf727e34c31ccb11d2ac3ec6045d85da9a2aa362be5342751b544918535372362e89590b5d448d454d42ac3f9172161c433cbf10b3dc4285f99619e7983ec9a92f28e3dc768a733c658c70e2214548692b42065f8a199e7385f8f723e4748b8cb1564d49f11b0bf2b4739732f43cc2fca33bc28c978f71961da5592313e166a194726a6884f91723629c738ab1de3dc9194715d4447d93338d25)
(k 8 24 0x29a8195a2ec9990f1948b9390d22cc8d9110bf2c42ec8f28a222798499963243449f1b55545e85384f4bd3b45086797632c6490f029a7a34cfb10b55424c469a2428478f3222308598ef1a205a50868a6a13eb282842d5cc4e82387f216478638ca1465f8ea0e21765e8f30ed06c5089d19e2a45680fc6915a458568a908e0e42085732a2ecb10bd162698318f332c3cc7505314e5f85f9550ee4f432c6326a3b45152b0d22846108b93e2b45089d14e2fcd10bb1924048b9231a61a24f864a162fcab25433c4f8689de2ac40d1718e4bc508429ee4d4568288ca32c4e86786525e3dc7187199615c5e8e713e274b10cf17a348519390ca3cc5d8859622849689d19e3a8858530fe3bc3b89d19e3b44299220628c919112fd25))))
(br 197
(br 57
(k 9 26 0xcf1921c44f8ef26e34c25125274494d1126234234c70712fc234ab1255143dc14e71a4a24aa286113a3b41502a4f72b492895a1626a7d87d97638c778e70cf18e8886793a34c4ac9c96534412e569e65146510b22e25c638ef27a3445f8f62ea34cbe98123a1e48d9391a240c2b55d25e5143897a0bd2961ec978f716627458a4a2b4318691da4783b44951b2b46888f18e4f4718bf32c4d41ec5895a4e45ea1e17a4d5550c90b327c3188d12618e14ccb10b2acbd8ef2a225e5d8fb0ad29c27cd309f3443bc6789315a2ac4f8c721e4f4bd21425e4788b1763dc648b117e24c8d8cb09f284344ab0bf2742357308f1943bc5f90b28c2fd2b0f7142428ea0cb4cc5d8cf2962828d8c927a6949c9351ee26a8188d8ad216274ed042a364e4568cb5543ec779172162b43b8a72728889a90307725a2b51b0bb47c46cd11653b57909f1922f50f08b14e3b47d81926a17e3a8390825548b9621e633c9a8b31561c45e8a3236308b583251b33c3249d0e72fc33cef1a625a2fcab0d13dc18c47a0626a2b5530bb19e7688f92319259c4b8959ee2fc5394612346c648d32159512b2060ba8b8f31a21e69190151495)
(br 37
(k 9 23 0x31c5951b0bf3bc1d55326e32c0897d1a622e4b44291f0ef4ccbe95138c3bc3bd39196aa95a2a44b8a313e34c5f9792aa14c538b11da344f71331331a28d92d22e3b49588d9c6858678f322250c6983a97e2ec468b12163284792315614e8d8c722e0ea2e842a7a194fb05faca4e8468808b8a7a3dc850c94ac3c8548ca42c5f8bd13a52c4ccb10654b5450c71de29cc9885a6626e7b89d28a55c47d4b27e33c28c7ba3639c558a395909d27d170b34e445d1d0ab4bd2506598e194325371bd444d289d2964744f8ab20225caea6a1962a6978b12a24dca595709d10a8d8a315a1ce2155511b15a5f841856a2e888718e715625c678f722e3a87385eaae9588b95513e34c4585532a664c6a3a28a45c7ba7e47c2ec6389f17e3ec60d110c226e2e87b9e65143b4cb4d42cc638cf1521d45ecab1a619e3b8c90d338c45c6387730610a5e8f719e4d45589d27d2540c2365892f0ae0ea9a89a93a162798aaafa2aa27c5508d1950f)
(k 9 28 0xca46cb30dc4d49316214c778778a9296504978ad16271824ca712a5f8319461465051f0a743c16c7b19510a5d8b59030d221e4682509a29a568c70bf2742e8518ab1949c91608540c778e311e3cc518b11924b55d0b11d4444445031034d5250b316213a4a8589522fc508a334c4bc38d172562fd0b058a2e2a4518f715a19e738f312622239cbb0ad174a88ef28e9982992515a1d4cb0e30e31924f9910ca5ec2ec5324649424cd327229c2e829c692145185198e192659f60752c4718c70f62849187128e24c468bf1962146103d95a324558639f65445ccd314647c5086996232a5d8ca9de1ee858639967685589529a4d4ba90f10a15a108bf11a6886384d4ad40ca690b1c61c62ad2f1461967b9330ab4e4ba855a5a26a958598bb1c67988f22e27232c3288ba4631c5d8a926aa28a68ad2222ac3297527e8f8678a2aae4dc5d8a711e38c6398d13539c11a2aaaa3cc154c90a145c5152d1352745143289d5951b0a113a3245187d962272558bf22e162b285083b962308ea23e156888c926e23e6894524643c4e86517e34c9505d0ca27468868a961ac8886389f1de33c4b9392063dca30b127e9783b45899e1c4348a92b525029992344468ad14e24c24c650c24281e1111962167193712e588ab8e72ec2c52b0b12fc45c45c9f1761565f9a222e36a4948ba06649010cb17e878688cf15628c6498e23e4f423c0e4c717643c4a935344498c90c71dc959422961e6ae8b117e25431c588bf2de1ec9f90f4d43bd7527559)))
(br 57
(br 207
(k 9 35 0x22e5f89f12e4cc7b90319e54d25176634aa8c71568d94d12e2ec9b8a30d32ac9a8b1302544c69390ba1115bc3b897146ba8ad13e4a84a8ad1762f57d11115a3cc6498d15627c5d89a15aae8664bd0f418c9293a1563dc8191a0ab13e2747b8e20c65188195a3cc4185f9c64cd650951ce768588ad1e632822c9513e3b47193d15a43c3291e19228c568c71a60d44e86392627c5594e0a745c2fc2fc8f46c80a8a15a47c3f8548bf11721e6491f2a21fc69937254254308f63b455955126234cb07787f2543588f1425449a8c911a2747d8ed0ca3a8698cf152428458f71f63b44290f19e2ec638ad42c12b23a568bb4d47786390a17eaa8e30bf27c6984299223c2ac750ad1a64e8678c92cc1dc47a8a1a64d4f30bf0ea2ec6995528a1ecb108f15a2cc5f97a06a2ca568a923e43cb695517e34ccb11b11b14e518d325e2166587b15a15ad29371653b44ac850ed5f454c91a7a1ce3244f8ed19654469aaa2361748593713e47881895a369a82fc329662c41ecc91a64e8958cb216a292a09a214538970fe1dc42cbd1de2fc6986926a17a2149f0bd39c5083d87110a64827c5d1461ec3513a2163a8698750c63cc4e869195250dc2b41d4c713a34c8d8a31de38c4949f09f19e798cb13524c2aa5988d3dc3bce714e15a32c5d47526a5588b8cb2fcd1)
(k 9 33 0x4d45d89a96245cad1de34c2ac5895226a688388f62842c4778932742acb317a19e3cc28ca925e17a8188e97e0ba3f87d9de34c2f4350f742c094710cf1a42b4678bf1ec4e98d49411147479a4a2846393e1e60d432a8a0b597a5d48b92f1ee5146386a1ec5f97d22243c4b8b314e2842fc798bb0ee5889d15a18c348ed23c14e3443b87f11e2fd2518e1a433c931566585fa2e40c508ab1e62c4518ed0a93ec1785e88217e2992f0c61fc9aa4a17e4e9510c742c38d392663dc3b93d25643cc9043ca910f2ec22c5597e2c44ea6a1168e89a9da184999172724685e89f1922c43194511aaa8598f72e64d41695319e46c468931922fc24ca11112ac23c858d61661fc859332c42fc9d0e33cc23c651010c22847d9730c63b4a32563a8a58e714b33c6389315627c2369794e25e8793311725e32c928929da29c6887695a43cf707119e1dc4f8c715224a8590128c18e7b8a291a3290a17e20615aa9865a6e2149c8d333c47cf710f2722ea96a2e2063ece712f17e4f8659111de26a9b95615a95877a4621640c4e8ef1ee29ca30b11924f4cc91f2562ecf30bf25648d450d117e25aca82eaf232c2f5110d1554344ab0f328a9a85589a99e1a29b9f60ba4d4a70d31dea085f9752563cc7790b2666489595515a4d4ed46c95))
(k 8 22 0x678ab17e5142e87110a2545085899619e568af86131c1ec1853d23c31c5f9c62564e89f03597e17e174b115a0ca739a32aa3b44f8889a61a647856861272638f311b0aa658639424585f9032461ce9796f11b3bc9289728e23c8091f21643c3b4c71c61c64f97609505d514958572fa1dc1548d15631c2fc9d27a23c8b15f2143a9925f97e8b92b0bf3249b92512522e718a39764cc38ca908b31c2a48511e1941ec5888d023a6aca95a11a49445ce31561c65684d11e1d4328d20ad0f49d09d16646c5892f12a12a4f5110b349438c3291e10a659f619e32c558c71de15a888fb0ef27431d0b0b3324ed09517e24a598c7196214610dc0d4548ad12a1dc4288d08d194738329260ad3cd350b10c63f82b5352aca709311a2742a86515614e9a8ad2ba4b48783aaca2ec235550cf40c2ec65a8a2b24a85183a9965f82b463a1645c274bf494d1)))))))
(br 157
(br 167
(k 7 18 0x17e2f4b89331625e42869c8a92d292869aaa43c3423aa5a21e9a8aaa02aaaea5f87916252c8f97129a4e4b493d15540492a2210120e96aca23655471aa226a13eaaa6e0c8b6a3a9512f259408b1a0ba2a44f4a8965176328bd19228485)
(br 182
(k 6 18 0x77a5a46c808f31ee38c9c9812a22564dd650aa9328385d8aa17e4049e89ab02688a89553b4146838d31ee4f5750ed0ed155031431815951717511f4e58d)
(br 17
(k 9 24 0xef2642728b8e71a68b90320e6387b1769288384186a588639020b1494150b32843bc930e302531c8796f236594068932a24b4ad0bc8ba548599113240b4970b155434c5484f94243c67867a9604c98e409ee1c43bca199228c5690a1de1a62b435022524808d11121648f95507311ca88c91525f81429793d19228c9590a28ada8d11622b40882d23404aa186b0e24ac1a8931924dc9e88b8d3524b890f2a24048f9111252ccaa9b52f444446ccb0564dc1c8bd1da0f42acef067956388589760715d48189991b0b48796617a4486794219e38c7795323639c448bd17e9685987797e408851d43c95a2c45085b1a2116358498ab2fc318750e24dc798639ce27c4bce30b31962b51711120e4cc9a88b1da298234c718427c5e8611923dc2b4b117e3385188b97a34c678979e6444588ae1762f485053106408aa1562cc8788d2862243890713720e658e30ce18e73819cb31e438c639761666989794615a5889a88ba4a1565485596226a468d128a22e6584c9a61de3397e17632cf30b326a17e40d432ce4cc878ef0bb4f43452f1511327b89a9621968891f33c65)
(k 9 23 0x2d6325b51a627a9a892a061036d49c93513e272878aa20e1a6da9c62724b56f0c918e42863ae22ac17ea98969c65546d45698e1628d93910a888509431522151717910a2a44b94b1ee45c689712929b88388d9de3ccaf8779a615a878b4a062a49a8d1103102a885a5172ac5456f1535c4204aa8c723688850c9ca4a4b44695138c5949a8a94dc2d1792922b4c28a910a2aaa8865a6a8087788ba725e48390f2224046896528610f5952d1535442ac6391b4d42a6b895212e25ab2a6e3282e84bd1b13e3cc5e8f7214206a88e2a024c8e291b5a4545750c49322ecba8bd196b88b10a92e26154d1434e46845090717a624bd95f15292865a6aa28b4a72928b4a0e27241d431a64cc9a84287b87a87892a062ea49511143534808778f721e9e8a99011355bd510653226bcec9cd29a38c9b9513829681d463073a862c40d4cf1945e85490a165650751de4bc068a930a1345688527a22eba9420d30c24c8c711229c5d8a11521346483a9622f55531a236174688a11c62ac9b89f1121e420c5110a3245e8710ea554550a89751c41d48d9333bc538ed07534c548c91532722a2b7a6a155444c71516349e8a18ef26a4f4a6955494595376d420e779892f61764295f11734c9a87114b2cc4d50114d5442a53d09a97e4bc2a9a22064055551441))))
(br 167
(k 9 25 0x1760cf31c4c8498d31de5987697526e2147995a9e85d9ce27c2ccbd14b4b40caa28a5a4a27c779591962343a8851922f5170ef19e54863a362ac1de2e834c3bd1b31c5d8339924284295a0ba8b92d0b30ba27c550a2aea4d4644c73b43bc5d84c9ce15a679171da34c308ca10a5e8545452723bc9a8d33443cc7790717640c468d31014d47511b1352ec29d3306526a818c91e434cb18bd1522acba8a28f292a5e13226a46c798992ca3c8850ea878928ca154a487b12e2b4ec9710ee4fc96a2e54483841d2559c535791435942cc7506543c5153516544441c2a9251a6aa8538cf47cb10990d34e48095f26a2a46789282cc5c543514c890124a1648f8ca3242c4552aa2f4494ad0cb0aa494750554444958d40c45c73a5a1c6514554bca36778818cb1ce33c40d011a64d4d115523e1268d91726e8797e1961562f4648bf3222b48fa065b44acef26e1454e49993725a534b684d33a1e41453bd17524bca3615aaa8cca1e1a6b283cc5691b23e819655442b45ea0e272514b2869aea32845d491a6554ba832af25883bc644d32669c91b23e4dc3896529a11f644b393f1ce595752aa5eccc9454942064297529a7448395525a548cc9391325e4879252ea4dd3516716b32c5e8d30a9284aa959404f7)
(br 57
(br 197
(k 8 25 0x2cd3d1ee46c8885ea062243dc6987f1e6538cb1172ec40cc91421a6588a94945f84c91a2063dd010b11453bd070a1a4a46c8b8a911a1fc5f90120e5684045d4b40c62a6ba99e4b40c692a5e39c688bf1c634c494ef1171a21622e8fe17e1dc3192506359c7108b92f4e4bb0c71623443d0ab2062a49a91123618c3f8819625d4718e725a59841d031c63dc738f305899e8b85986312632cd312f31c2acbb112132808bf1de3442ca8a0d628a688b115a47c8d1941962cc65032b4a678bb1de2fc638150ae1ec408e713e614468c917a87877b1a0b14955501f92f23628c9687b09e598b125641c8f88d13e1fc3cc3f9752845f83597a1de448ea22e3b45385193247c879590a74f44f8c70b314e32c2a4ad09f5442acef1ce28a264bd0c72842ccc90bd554f704f10215c4987f11a0ae2844f9523245d95117419e3bcf74cc85)
(br 182
(k 7 19 0x889434b56521e4dcb48baa9a564a484caaa4f4694baa720a70b2328a161c1a6328710fe3bc408c90ba234aa8a117a3082c4650f438c3a8a311a3bcbe8812924049e9552566888d8969de222878d11e69a85d91b26a43ced13927a5550317514b2cd8d)
(br 17
(br 177
(k 8 23 0x1de2ea698c92224c8e70f62ec5e8a31423249985d8e21a90f2a20f727c738cf12e2fc24ca11123a8538ab17a3185e8bf14e2eca893514632c998710c6aa892a8a2a44443453517a2a4589452343bc878c8a2e56829a544f7604a2834c6589321e7bad62042cc4bc9f1262e83b88915a0cc6307b5542a4a311b2ec8511705d40c838b11760ea5f89eaf659c8f88d9de132a88a497a2ea469656341423a861072344768a72aa1dc238710c62a4a291717a96899858a4a45c2b4ed1a21da41ca30ab22e598548ab1a41e82988d214344750d318e32c688ef26465)
(k 9 24 0x9b8ba28c238630ee2ac4487128a1ce19e2fc718d31de2e9660f22681505d8ea5083a8bf23427c5faaa0ea5881c42510318c349510fe2344992d2b45488f8889de1745d8e320e1fc5890f25e19c3b8688ed1621a24c84c9a66787790f22e5487ba460ea18e4c9ce12e39ca19e617e31c5592b1de45c31cbb162498ca125444c91030ea24c7790f16645cbd06b0cb19e1c654c3b98e2f4388c915a7b87996b28c5ac53a5e22e33c658d318c46cbb0b32a20fe6988f99631c838779462eced11b554850498d111a554350a11d44d4778e320e11c3b9320ea588a9067a4a2c4ad10712e126568ab2222c4928638cf15139c779321621841749945c6507527a0b33bc5d8d313e0f49b868a8a635251a54d4ed0cf06145c688e71923b45d8c743c1341a89f0b61a4408bb1263245592d2aa538929451de43c499172f42cc498a708232c3888d2d634c4f85928609e358418ba19e5184089f13448ca10932f4604c90a72ec46d552159f0719760a2a6a0ce328e7264b31121e61dca10cb19e45c779560d30d4a717912532cbf05e5cb17ec090123e554448a12e224ca91791794942d8b31534d41a94d11a554ad06513e33c9a8ab2064cc34c658d616633cbb025534c708b86a64828c7522e5e82ad811121dc9789f0a920643c9796618e50865ad647caa88d9765ec46d430699665e8538cb5442345e95a18e32c6710711b45c9291113e1dcc921577))
(k 9 28 0xca2a4ed3445696b0651c43c8e714611c3f8c70852a450d652642642c8c624c174bb0c714332c38c658ca17469a4a24a5f8390650ac952678a29a625c5d8bf0fe588538d104a2ac5d84d1a62a45893e20e10a92942162aa8c905324a0c68190f2f4344328e718e2ec839252ce50c5191f0b31fc7785997a20e5085e9123a82e84ca4a24c588318cf14521e598f317647c5f8679a239c31c16cb124c2c477871152928128b31da5145119414e6893e1de34434c6b1123a84b4752840fe3ab1a06a16292aaa222648778751525e8ca2a4a18330b6164918150cf174269551c63cc2b87b1260e44f8711422b45d8750992f43dc3a8bd34c8567c1a64c83a8658ca4447391b69cc69070991fc798890a728c8f824c651c41c4bf10f3bc1d4bb0678ca3bcad1031ee0ea3f9354941965983a93e1625689a125194598ed0ba634a692d27a47c9a8892025483a89f28418c2649f1261c4be945554648548630e25e8554d30c71fc5e8ad0bb1562f4499012a414c71215770ad24a0ad2ac510679431463bc428ca286928809521663587f059a6a514929a64c839034cb31652a465116588558b223e11c7b06993238c8387112632c798671762fc1c87f0f62b4350d109931c0a8bf1624f82e942132aa8c91911173bc548b13425444590121e344bd0ab18e2ec688f317a32c5186311220e31ca11d563))))
(br 177
(br 37
(k 9 28 0x26a3bc4c8550b32142c8a92045681742a9025c4bf02a50323e428f31764cc458d126e23e8b8779662068d8a111729c2cd1113527cab05397e2aa689ce0cb1ac598ad27a22c538d10824cc518b117e2029a99e21e0f71de428a322246cab2f439c2fcab2362ec5e8688fe2844b8891d5012224e4089750b214e838a131215f2145989911656854aaa24a29841c85104234a310723677876ada0a6284aa8bd24a6992d050a0ea28929a21422b465a6a0a63442c87f20e32c5088b12529c4c86a1322ec751231262f4738ee073976569451a628c5089f12e4dc3a8f20552343a8d11ce34c598ef152164bf31c2ac77883855083a4a1a96525a2349f0ab3ccaa85195539c28c9e8c21a2a582e86b2143bca593720232c8f9551924ccf70bd31c40cba9390d35941d47f13eb683f8a38aaa88aa8ab1922c45f94315a539c61ee25c2ac2ac9723638c4186597e22d0326e4443b87b94e1567787b96250c60c91a0e51c23e5985597e266778a19768b85d9032021dc8b9e609931ca58d10aa1c48b8bf10a8784688397e2ec768812ca1d4e7043cb3214a58ad0f21d4448bb16220c5f8970713442cc5394318c19c8b06b1112cc638bb1a26448d88b1dc2b45933c65)
(br 17
(k 9 25 0x17629c778ba34c4b945106164468a30d62ec8108d1910aa409621965689784a1021022a97e26a738778bf2f4678798324928bd3dc8ba063bc25cb12224dc80848c8529c5187797e08d29d350a339cab11f2724ac9b90f29a444839251a219e798559a60cf2fc4b8d32c42fc67992a9846840c678aa39c9a8469de5689aa5a06a0c892a72594175750a1166a286887a0a7494991173244b84f9520c884a9292d28a5e8265032e223e808c3a724fca59110f723e4bd1713928c46d432661ee778aaa1e4298e053206598bb156404208688e22225e84f94226a448ea17617a3a8b11562cc2c4aa9de22e998bf2f2116888ad030a2e428518d317eb283bc3b8850fe3a840c532cc5d47128a2b49909f1ee538a290712f555510bf1a650c2b503222929c610a2b4298f31da17422e569750e21748d1651566887990215a928750831462ac598790b31c46983b8d63cc38c5988512e1ac698931e63393215a2a4558f71321a23b8970f23188b91109933c8389997632c8787989914641c418c208225ced2c465)
(k 9 31 0x2869e91b18d2cc40d1f2de23ea98a5a6a6845c52b13d1a656d0f0c739c4d4194f31a69b8698a1a2e7188b92510a2b44f8c73bc514a196f15a1d4a988daaa3bcb2aa228c2ec53897206236568cb1e634c215510ef38c265451792a43cc5f8baa8639c6506524a24aaa917286588538b21123a82a4c7285070819525449e95f25a4cc698e31e656c9b8ef1465581d45d1a748c33c9322e156798639c61564d4b305d8c7174a90852f4214394047b8ca25c358a32021743f81f1c62fc7387b13e0e4404751260b3194458770f61d4b10752842c5550928ca548c9065162a287389918e2a4bd0e319e3bc8f8930f62f4aa89f21e1d55104b9661ec4f85e9262846485d0ec0f632cc71c61c4850809520a29a8f317a38c778c91a65588209326455832af26845397d28e15464896a6a21e4d4ed30a2d25e49aaea0ea2845592b1662b4809692928b98d5b425638c5d94326e4fd1727231c45cbf1da22e8f8cb0bf12639ca712e10a1262148d8bd26431ced13d32c458d10cb18c4f865a4a196798a190145c8fa0618e13d25645d031a61ec5195651c738f311746c4ac698f32842cc658bf50c3b880a6e47ccf03f23e39c598e313e1dd330f725e214ac9453bc48c798e31de968678f31661168d8549a640c8f859aa6102a892d43c3bc3d829c93146678239164fc65891a3e43c33ca98fe38c40c9710222e5f88d86539c4dc5e87199679a0ec5863833d651563289695a34a5d8ed2aa20641c3f8ef494c68554ad15438cc90b215a33c558bb2142c47502d2f511)))
(br 187
(br 27
(br 182
(k 6 18 0x1174b45d8a91071d4b79692ae544695392a61ee558638ab20eba846d553bc54c8da1e25634287a6a2ca2ad030a18ea2d2aa97938c5d58d)
(br 197
(k 8 21 0xbf1a2324678971420fe3ccb10a331c5482aa020a9494bd21e1662a42cc551922849f90a14626428c850b13cc8d1251322a45e8d31622fd070e72e228c2a94d0552f5550c71622a46787710a658678a309f3444949914228a4684f8b1594aa8a91252f413e2e93532c2d04ca8a594698cb0a14949a95617a27c6388f9761e428c5597e18e3b84bcbb0fe8d84c902196588ea22e2d64d4ab2aa2be4d5251e64442e8991352c438c932b4166c88cea8a344b89110d124a4dd3903d1d421e2ac8da6eb2857cf721428abcaa226e2cc8b8e74b433c3a8e211a18c588ab17632cc7ace0e2166929435d439c678ef1c623445cd310f20c39d4314525c5b0ba91a2c8798e347c65)
(k 9 24 0xae31c194630652cc8b83329a01f9323285733c1663282a1342a83913e025494bd0990ae2c45993509f0ca11c2c8a70c66788918e2e8a113524c53555051a6e1c62f471112284694c71d42c4c90598fe1d46494d2ac46c2365e82e94e638b3176134494f30ea146264ab0a90f72cc7115111a6589a95a0ba17e928f31262acaa8a19331d48d8ef0d14e40882a8c95f4154ad14d544e31250aa3444c8a910617e3a9021e60995e4ab1352b4234710ab2cc1664c8ae1252ec5f9620cb4951f07f1622b4558c71de11c1fcb30ee47ccf1942303f96632c29ce30ef31c31d4311b2ec4bc2aca11322084c8411942ac208778cb31c2b8bb2a4444a897d03a9de208ab15218c10446a06518548c9204850710990990d4588c911220e508ba11f50ccb06328c2ce4697e1e638c3b86114225c51a6e06a55818d2525a46c2ac9a8aa5682ad0123641c8f8995441665d45534c28692aca1da2b49a8991662c449aaa1164947196516647c155452f44d45d8a305d0b22a902146206559171ce1fc28c9f2ea22c4b8792963dc5e86897e222cc8778c71a227c990d120432cb11d42aca914320e19e818ef1e632c1fce310320e38cf714554441c7191f1ee3bc798ae12f46cbb0b31524090a0b62355932243cb58e32362ac7baf22cc10a598ef1ee8b877a2222e50d750ab1deb38818ab1752cd3513751c1035e46b1e638c778d30cf50c519750e263c1ac774bc1e6bc94367429c5f855966918598bf2a22069a8a71523dc5d9ce175234590e70ae33d1f195c7)))
(k 9 21 0xbb5ac2b8aa1a2518991352ac5d4ad22e2f27685d94e11a31c611072f417611a768569a25f4a28711555511b0ef31c40c46cef38c9a881a220ef26a56933236284ab4940fe928598aa4444c8ab2ea5548109293718e38c3559418c9733c5f8e70ee4445e92d0a331c7790721e11f2644b8f309a554838893dc1dcb11072462f4558b154c2f458a360bf2ad390ef15631cbb0bf0ee19c5587f38c750892a42848f8cc85931c2a46489315f2346b08d1c43ccef0a92043dc4e4ef28c32c5184c95220854a86156a883bc67956146639072362ec5e9a60cb31c448ed0b33245d0ef09927c568a109f4cc538a323e16640853899166a19c61522ac284bb17a2b90a0a72fc568a315b2ac878778e30b61dd1f0bc97e47c3190f0ee3bc2fcb131e3cd530679462c51b0bf15643d370ad15263863897a3643c8389ba3e16c718bc8bc95247cf705b1566987132c1a67b8a9286444a991f14338c55cef2a24b44dc4d4c743cb30850ef2cc9b8c716465))
(k 9 25 0x3885986393216658a4a2e85b08ba4a34537035324174a109b84a5683894522e558a28891662b4bd125554a115a20c27ccb1462fc27cd11661a26784598e116a9883aea2be33c68a6a11614c4fa6e11a2c45e8c215a5583ccd108d28456a2e0ad31c1ec7f16227ced1541fc9a9550ef2642cc552045d44b4a28811c61dc5091714e0f49c8c91565545e86ab2831d0325c224a90d318e43c598599de0d65d8818d32fc494e70ad15448c559620aa4685f9110ef45d750bf1ce2ad6504cb4a2ac8187798e34ca8865aea46ccf0cf0b31dc5489311a3881a2598b89528190126e166798e71761768387b9621962c8ef514650bf26e4945d8e722e3b4318d10fe31c5e85f8f720639c5e8b107738c879661628f8bc8b146c1de2cc992221fc588bd0bf14cab0532242ec468cb0ef2ac639423a818e33c6b166698e713e3bc978ba9031a62a8809035444fc40c6114e31c4f049955132978d346c14e31d1b23e08e778888654e44b9460c75f41ad1b43c31c598a90cf5c432d652aa3bca88549921de2c9450cf1662b4bd3dc45c8184ca1e4442a91b09a1645d8c920485)))))))))
(br 123
(br 162
(k 8 25 0x1a64b8cf19232c448591021422a8ef06a6886320248caf8bf12e1e64e95509d4ac8e88309913a4684e99213a4081a93d1640d4ef0831925096e1262fc658810672848e84ca021647784b9922e85f8831ce3cc678658fe25c4e8592024a83f88f26a154c70b7023c2112e57cb73ccbd2c6af92113a48c858bd11e1ec499032a6196678509ce324284e30cf31c0a4ef0a61de4596f0ee254850cf1624ac1a692932132858bd12e48c73833860d252164c9232be25c4589297e5548085511e3bc4ac9d11d2f46496e59859c991390ef2dcaf94225c214cf236254264b113a0a12dc1a8450ce1dc408b112e2544e99211a2f4bf09d17e80812a6499e404494a7932284cb18b29e2cc738672de2fd2b07f3ccab)
(br 142
(k 8 26 0x970ea28c498f31064cc24cc919e2a8c70fe25cad0252cc146234448d3102324552ac15a4594224a3084d4b697137a568c905512634c4096225c5d13924a1e8175a52ae5c45696d26424cbd22e1621625082559454825cb112533c2788911616e548590ea1662249287a31c2ca2a4cf1265b4a78b116647c9a8752b43f8ef055262468d31672f4650556340a2b88bd2be66422d211922342f4d31716544c981099142408a7a4a2b280835aa20fe33d3109bab24e51f09eb0a5e4ef04591a28449953146aa90a0cf18e4c867aa62b45e96b13b1962f5330c70a46487789345c2dc530f325c3bc8b0b72a64e4658f347c4c45992512e5f82cc851461fcb788b23e25c41cbf1a6768658549350652dc908e71395bcbe98e26aaf8ef13924a5f8599da24a5acd309933c49433ccb2761125f85997a8d8339392d629e8d9921967995617a23e5b8ef1162fc8392538d75)
(br 152
(k 8 25 0xa18858ca57c4f4d3594214cf2dc518b289d3445085517d2b234caf94113a4ac8d095a2e6484796208507243cb088d57453071184b685692a04a8ab216b295a4ac599da0b159445cc93cc50cba95f0a15744984aaa242c4f48d2da154589961420d15d4ad1662c42e8c912a3a8648f315d14228ca990b0c25b85b9daaa8558b30cf32cba9792da3451b103076b4a568970d15845486490321e52c9d0cb66415f43ca98bf0ea66543202564ceaba1372aa8d90317d32ca31510b346c64b262c23257915d5d45d5410a316e2a4aa901184344f34d4574919611e61e6ac9570a14e43a99510b28c57d3314b63448d3b09d2ce584458a32b24ec8fa6a1e633d4108f9067683087755525)
(br 52
(k 8 25 0x4ca7a5994b135404ab9912ca27a91887ace4ec4684e9251da1c65b99147c4785b92533c48c9d93d2f22544288d19e778309210952a5551352723bd531252424dcbea161124944a9022c22c2d099131a214b295511a2045ea520bf17a929012aa0ea648929da2a63cd350852344f49288d0ee65ab21162664dc229655742f4aca7a1844c8952365049cae22ea166a98f31ce694468cf31a5c42549a90b1e6a08bd1415541e8498aa27246c9497d0aa2f46498d34a55cac956156b28909351a64e8ac9a12fa5c4a092945d6d0ed26a16632cc911a1325e85998e13a4089304caa618410a4195219c2c84299224a4e84291a13a2a96e1e629e9a8cb1021525f85912a2742fcc91de24a679562ba24a9a9532da5c4b295515d264ad60423c5989315625cae93d125264838c71e626a214798429520425e8c90c91544d44511a184215551353b433c30a4a5b8648bf13d266808ed2aa6049288f2b595)
(br 42
(k 9 29 0x648ac9da4ac928f321e214d2901065a6a509710a14e42751712111427490b1a1e624c638cb10a28c598ed12a9e86113513a254d105d46486a405350921744291a142aa84043a9463b4bd0ed2023442299111a5542895a18e2425ba52121494569712c42aa5187510224c678cb1622ac1622b5892c22dd3525226a9caa22aa3b44d46890b2762ac5eac255c9323658cb38a32aa2f47992b484554e714f5cc4d54b1852aa9b8768d15f4b88418c926e17458af21612b4aa8b714655c83a460c22ac7689d1a242d331391e62ac329850821843a9370925f46388f0ba2f455489504584769a120e57cb898d34a5d5891416442cc8522e1e62ac5b88905d2849c89c96218e2dc8b2aa16230a4a1952aa5e4205611e69a8cf11e214a08bd5442fc598b71a233c8b8bd4044d4494a14a58104d51b22c2fc2b4b32824dc5592b21634ced08b32c83859a021352728d88d34434467a520ed28ce71352aa798568cb45d6d)
(k 9 25 0x3242ea654ed0953252122e4acb8868a820cb4d4f30ed5448384c88fa825c49d98b20e23cbe9b51a245d391756944d5650891922ea4597d17a0e44788d13a808798e71da344588bd0ed33c8baba09d264be8bd16269529076992aa80d4750d1274329710cf16287822a02152468ed2aa24a5e8768559162f49e82293a45cc90450a316e1152517e3b42e83a962324aa83897a3443cc24c754d428501092a562dc7997121e17e6490127a6349d135055a6a5b9072aa10a7691a2021742a4bd0ea34465065591d45986a1d4a11354ac1d50f08a25643c65152132a081a99215aaa83a8ad2f42ccd11622ba69428451a4a1745e850962505290798d12c29a86885aa88284ab1532b4194b717e2cc2283a99224c589852aa9c84d4a315a48c838f3196264174a117a344588448d15044d4d31411a2a89172545745693915358459895142544aa90a24a4e4aeb1a0a1494285351da574c68850a254468941192b284984a99219e7795d24a12a318d31322425e8a89552c450d290ef19e55858a3e9d83288b8ab126428ae9620f428c751e61da6784b893344648790558ea4489297aac821ed39321c44489510a55464917155095325210f32f4a08cf27a8082c53513526447cf311f26e43ced20e19e8d84e5756942ea7694f4ac4e4959212825445753d32a564d28bd0f42369c9413443cc5747545c4e42fd355944d4769394a42cc548b10e24e4808aea6a34c79aaa27a2764f4ca8510e234480aea5758d5b441))))))
(br 135
(k 9 36 0x2e28e8bd2fa5a4c89612025740ba90b02204a88d108f15d0ba1ec4991642952184819070fe31c5f9331ce33c1c497192344214ed0972c423c4282d1da474c68d31e440aca10a2c4688ef1023246987a09312e568811923a88e91a0ea5088e96608518e2a4408b10d30f51d11d2843a8fb11e57499068a622fc9d10107d932262798cf5943c8970ea2fc4748911a324264ad0bf2742dd2108b2045986112923a2fc5e897132768d215a5ac5f88119253c5098d1a227476ada1ce082a88a995713a4ec9092f0ef41c9c85b9a61e6418a992957c3b4349322a620aba139153544b71a616e9b849ab24a424cbf1ce2a64ba3a2ba25c9b9f65a88e8b70ad4f4469892724c4598a11622a89e880a0e5acbe9231ce3cc9789910159439d311a62d48d92a1de3cc3cccb13234c638b304c96b474474b5129654c0869a6223e2d5591072fc2145a9de1162d5530ef31c9996e0d331c9c95125255c79a4626e2ecab86997e3eced0c71662548d9ceaa87d850d6717e166275371264a459c830ad31c2b4bb33c699392363bc5ac768830f62ecaf8264cf50ca985aa5e4ac998b59161969494f23e0bb2844b8993bc34c4c93a19e5987798e5b87792f16331d2315f39c0ca659371a20b54dc349322a6508ef25e254b68328b525c1c87b0b5274648e73cd35)
(br 129
(k 9 26 0xd30c62b426a63847c6728c888bf0d12b44e88b2acd312e4ccbd8b51664bc564a91324d46488b16225e3f99646c34c318bf13a56ccd93b50c4d5530ab22e49855aa219622c5a8bf41c17e18c8395529e1dd832a24d4a191b2a628c9d95b2661fc8fabe12632c6391e092a2e23cc72a646c5195f25e7d85e865956324498a316638c7b08d0991262d429e4b996a29870c92045d4c391e29e515350a28771e49c92554c404558c62a68f82a4ab08e56c9d94b17a0ec4ec790b62867d86331c32c7f06395a23caf8d112a2c45f85197a2d45513316757c2389928a20c2ad1f0ae28c9d0970ed2ba4cc3b53123a9784ba9e12ec28852ca196a293954424a4c92f34c3b42f44ba4a24c408c90931561fcad11a2fc2a42d53923c0aa5688315615c8e83391a34d6d063a862c64e8c94441525588f1322c45a8ad0971e4cb45c8d8694ad16a1fc5e4bf27a28a5887684196a478358a6236c585f8b6152638549a632d0733c50c5e8469562c4325350c638c28ca912f1fc2f4a888b23c2acb50d11922f45a8a916625e519252865f82c44797e2d4a18a12ce264494d146c2c45a95f3061eca789914225c54a0e18e16628ca923620223c4096a25c1547d8c954c57c469631525f8998b31a2a88838b320c28c478b32c4151444670aa4948d9561922a49d33ce7)
(br 141
(br 115
(k 8 25 0x17a1622f4319561e65a8559de38c2c94305ea3a5b44693516a2244e85e8b126a594f328c54c9325e07b28c3888d13a2c4cf11d286548a29352542ae50cb7284112678ea1a22749d9372ae57c7191f09c8772d4a310616e508fb0cf2ac671251da2dc7191e1da20e678931f664a4a5a4b69652e2514508932de1c62ac7f0bd57c2f92f13a2546488f0992a42f4b107f1d41d4fb59c4c4b38c91c624c2d4a14ac1a22dd1f192458548b116e274a18448770e24dcb888d13a254a31433249289ca3e0ea4797e17e10a5b80d4428551165b97d0722c4bd0b51d438c5e92a17e2d5790bf132928a11da3ed55)
(k 9 39 0x2da2bea785726a5541792b1062ec33820cd12f23244e89959c5492b00e19e5448893571ca09a70ab1ac2793330665cdb8bf0ce22c33cb304193271c4789d1422b45597131a514224c90c944419cb51535cc9583d953306aa8aa864a6a0d24852526251453d890a3444bb05f95650c59916af96e00f95511e66cb98bf61c989330ce60cb724c699de0ab34c7f15f5bc6fccb0cf4ec23a0f9530ea18c3f8b117e2be9d82a6a29262868e9250c64cc4c89d16223a4e47693312a51828d5f1ac4eccb33c32d3704796e5bc9b91620c2be504b723a69a0e11d069a829b8ad36e20cb39352dc6495311628c49ad627653ce303f94f137132274478b528a53d5f33a132aa89b94225254c830b5132b289b9161de9296e5bcf305189496a3b49b8a8abe2e6998aa9962648096e2525585b99e0bb2dc699390cf264b79334d41de24c549312a64dcb71961fc5ad392025bc224bf2668e83382b9de30e5e85b926126278698fe404648cb11d4dcb7ace3cc4dd6d4bc2b64bca98265353cc3498d08b08a26555094a625a853c6733c544aa8832961fcad95317aca84583495228c3448d15b264b887f2ea2745eb0a50c808a99352aa204458b313a25e6786e2a67696e5b45f8cb47c1e628a499312964ec1dd1120e3b44c9de3243388f0ef38c4956726617ea78b10bf0bf2ad2f0bf0ce59897a3e126a193705aa8a302909672024dc4c8d11213b44bc688b51da948798a92022fd1d1622be998a9a861de3cc999751da50c9091153c3bc94a9609d4a4a08e32aa9288892f17e59ca9a3e23ab296e16e2accb55c50433c49a8a5942ad352aa4943d9670cf34cfb))
(br 144
(k 9 30 0x22e648ad1263cc328973248889d30e2ac2dd0b0b763c32567272216ab88bb560971564d4c913a4a48ea9e56c49a961ce3f87396a1ce9b8599460f339d1f0e73ec8382c4fb16a222a78a59ce13a558851251542993912607f2d50709c8ad2d4b70950ee2246110b15656c9e93123e5057515123c0f614ca312a514790930c928ced10b2cc1e44e89345ccf08f88f28c114ef38c16e8393723e4d42a88516a13c4a8a792612e478fb2763b4588cf15628ccb03b9de1312b4cf1c628ca891f26e0d23bc71a0e1de7d8948b739c15a6795219e494858549c624cbd09b93922e6789c9ce25cab0c91f62cc418ed24a2ac738e32024ac9d4cc52c738478e72525548e8831295acad85711747c95aae1169182dce3514af87396641c41ccb0932625584991f54c24a1ece70e741c6591f0ad2ad6f032ce32dc4ace72462ad370ef23e14c4795b0ee2b45b8ab12616a8394f22e32ccf2fc48c5b81de678f324654c792820f2a18bd8a32dc9a8316645588391603c96a8384296e23e458ed1f6a88282558fb0b757cef0ae16ed58a8a522a2478a8ade1de8397306232c8f93b2a638c91aae12345c8f97e26a3f9760ba23424a558568cf0613bca306138c838469960c25f847a2e2cc5505517a1d44283111e4986587525c3242dcbd19e3ec3185092624aa28cb1ce2fc324b31e428a328931254d4659520b725c1e4a31961961543c91a2285591f0ab2f42f4b7166286509071964598e16e16e5088d0f625c6785ea4a2864186597e2744a85da221d42ec8f017cb514f23457d2513a22c48d1d2dc5f88f0c611e67854aaa0cf1ec950ea8388388f3bcd3)
(br 153
(k 9 22 0x2dc85825d2f32c988bb09557c3193517a3ec4c466c42d712eccf04f1468e863a3e25e66c8b87517a254319c60ed2842d4324bb5848e97115a344989de18e2cc5b86795a18e33cab20210a8b87b0cf0fb31d0b1260ad33cb502f32c2045ba0e1de25e3bcc70e72ac85877a2ecd839cb738c10a5b877946959322b48f88f11a41c768e71c606b166418cb2dc5a8930aaa625e8b099e1c618e598b719e24d1d0ef12e67c31d6f1ce52caf8678c951442d1766c51471a563c8519f632a7650cb31261323d8809563444d5111450c72ac8b95b14633cb70c90ef4e4989831a245c889015843bcad2561563b44c8fb1a231c8ba1605e1325996a19e24a4d50b32c22e5b8e71323445a9c614632c5aa0e33aea29e29e73841a0e4ac41c978c7256659970cf57c59c6394319628cfb0cf2be9b883a2e3ec5599e0dc5e99722e2846593712e2dc15a6789714232c5f18e5981068399e4bcaf8fb2ec7185b8bb1731f6b38858c665c83885b0645c4955f09310c598599ce38cef15f18e3bc9790b20e45c8eaae2ea5549792517662c6596f16b38c3d9172b655c4dd5f0c73bca1a3eb186588e937156a785999e17a33c8f12b2aa4049a8a2a5e8586793728c29e73961276ab87392f0aa4d4ac8cb1da324b08b50be9ceba8ad57c4445590b6542b2839761ce5149b8cb21655c518bb3ec2dc839c615d60424d1d2b223ca2894a0e778a18af9de98839cab16e336719570f63bcaf93b47d5109596616a156928a31522c42dcb32a20fb2b4598831ce47c4ba6a16294859a8a6789e9455c43bc92a62256718598ab4049d)
(k 9 27 0x3bcbf0b5544928b312532438ccb08d17a2fc648cb073a6a678144ab0554ac9e8852ba779650710c441c778bd495630ab8ce4c8fb0a799e54c5448baae238a112a234589832a2338e32aa16e8f88fae61de9782a95612647c8b1874ec16c4a91f26a234d592f0661fc5595123a28461c573cc47d230cf32c0ae58c5688d106778b12464a433c6594325e8b9f60ce478458cf1262acbf2ec4ac7195b1f641ca18978ceba833cb30cf2ec2cd6319628c4d442965262514649531de1fc978cf2ac4d4e305d8ce2ac33c4324c5d42b4518a111719cbb26e2c6b58b19962acb7044ac65e82cc9d8652ae60c718891263386b15722c5f8bd86b2dc5e9ce6388b8b688b99e1dc588e32d63386399618e9785d8fe19e9b8778cf23c33d511372fc17358ccf18e4dc649751168382eca1b0e16c648cb2ea22ccd8bd23e2ac7d9373cc31c7193b11e33c31cb30a32a44ecbf0bd22cbd9ce0ef18e5d8f314618eaa8e70c759492aae18e39c38d1f2a24ac9787b3061fc59ccf0e725e5f8cb0ab3cd355bc2ce47cb59371c65b8fb1261164041e8b11523cc178458d608f154a30ae10c49877992738cb1370a339c5a89322e32cbf0b717e838b7863b2e1ec499ab2a24ec5f88f19626e838fb0c73bcad8459c6a784dca315626aa888f27a5c4348951f62a4a299e0678b720e2a9463cc2c651a822cc9b81f0a111221449895344544991f655ca79171fd4b02f4b31741747b1162245648d1422ac3bc3d8b348c174b11252fc41ccb01dcef0ab4bc3f91d2a2344808cb1621ec994d40f63f88b9321322a4cf08a48caa82a4bb4bc9884497e1122c83d90117e1fcb311619e4796e1de166678bb11a2fc5e88f444d3)))))))))))))))⟩

theorem closed0 : ClosedState 0 238 (0x200000000000000000000000004010005000000000000000000000000001, 0x14c5048000000000000000000000000000) := closedAll.1
theorem closed1 : ClosedState 0 238 (0x200000000000000000000000000010005000000000000000000000000001, 0x54c5048004000000000000000000000000) := closedAll.2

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

theorem result : OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1.H1 := by
  intro c hr hb b0 hc
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl
  · exact use ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] ++ [(120, false), (122, false), (114, false), (124, true), (108, true), (130, false), (134, true), (132, false)]) closed0 (by decide +kernel) (by decide +kernel) hr hb
      (fun q hm => (List.mem_append.mp hm).elim (b0 q) (hq q))
  · exact use ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] ++ [(120, false), (122, false), (114, false), (124, true), (108, true), (130, false), (134, false), (98, false), (132, false)]) closed1 (by decide +kernel) (by decide +kernel) hr hb
      (fun q hm => (List.mem_append.mp hm).elim (b0 q) (hq q))

end OMA.P_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1.H1 :=
  OMA.P_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1.result
