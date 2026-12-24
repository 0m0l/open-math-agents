import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Branching certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H2`: the first unequal reflection pair
has its left end x in [95, 98]. The x - 1 outer pairs are folded and all cells between are free.

The lane-parallel unit propagation checker on `Nat` bitmasks (`step`, `advance`, `splitLanes`,
`reject3`) and its soundness proof are adapted from the merged `Green14.W_3_15` certificates by
Michael Siebert, from 218 cells and 15 blue terms to 238 cells and 16 blue terms.
The reflection step (`foldM`) reverses every lane.
-/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H2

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
theorem closed94 : ClosedState 94 238 (Nat.shiftLeft 1 94, Nat.shiftLeft 1 143) :=
(br 80
(br 90
(br 81
(k 6 19 0x19e3d47490510620e588a71fa14e8e8df083274858838b32162c45910b3cc3a8698e721a1f48389b38c27458a3213a5d88688390e1fc828fd0e129c34c6a96e0bf204719ce808498f52023e4a9)
(br 84
(k 7 17 0x1e6708f522238c8090d0750ee1ed090eb3a48c823c3d8e73a48c8f32021d84044910d19c748ae1d67e8869f221e1f633a0e0763f46b90308b3ac698b60f61d6498888670ec41c5f37c202388869fa38c3f45d1111be33826c9341c4247c91e0261f6498f93544f)
(br 91
(k 6 16 0x9d3cc5d84fa023dc8684fa2e33c3d83da224143ac399031d235cd50cf36c46433c414741ae5d8e12127388187317634d0b0749ee35c5d8db20242c9b)
(k 9 25 0x6e87b17635c869010df1661fa4787b08f434809261e25f8b1182092689262ec8289b32c0e424c491de8d81983904889d1244787f0ea204930f68388310740c3ec838ef3cc2ec4346738c3bc838810642c446cc111b3543883f8810e21ed070e123c2ccdf1a22c8868689fa414728719ee3cc444ed0d13bc3bc529c21667a87e8b33ec2cd071e41ea3f4869821823447d8e321a658e10f137c26cf307b41c3fcd51a42c4768479a22226e9030438571fa65a0211e8686b98246c37c6a8e311e33c808c13bc2cc478df3d44442d87f13638c7f9031e6839120e54447691521a2022ccfd0fd33427cfb0bf18235c668cf3d43dc5891137415c588f7176828829151f63bc8e90f3cc16d070c135433c3590d23a7880acbb37c990dd1ea1ba7f8e720212629c670db41c19c889ee1da2c4bf10d0ae24c5390731c24c36ca71ee26c589de10619c4787b202678608d104e2548293e21a1ec479072023049d4244042951121e424868eb0c71ae4249f0eb414538308eb11616c5d96613e126528831f645c24d0f0fa3d431c53a126084e8a721a2c43b5111c62ec8f0b313629c4f88f37429c3ac9f1b624c3ac87966838348ed1ae1c46088f206174154731d631c5d8ea10f2cc5d8e31da3dc2ec82a166f9d21e61fa3d874a3633c3ec779823d48090d09337c3d47490d12226c8f0399261ec4b9050fe26c990d30a5186244930d120c3f87b17626c7ea221da2944d87b0f3216888b31fe8387f9110f66a9f205623c3589f0ea27432c930e21b63bc38a3611e7184e8ed16638d070839c63d82b8789c63946d9821264447f8e31b612e454b13540ae4c84b9961ea3d8b11f227c16d070953041ac7c87b1ae6a99e13e254378c719e2c46d9e60e621c5990f1267e85987311e27c459d20ee1ec1ec8f1ca24c24c9f37c1dc3d89711e5d86f89d12e2fc4f88941519))))
(br 84
(br 107
(k 8 20 0x1741c50111e0ce1fc7796e11e7a8df15a10e36c404c923a6088985d10e36c758cd1826a88e9d20e23cc8e9f23c9167d91d1ca4047490f1563245f83707f44c12c8f44425c498b73b43e48088b1d218688a062022ac15c931863e4748e73f446c838df11b0aa3bccd0ba2dc568459822068a89709331c22cf30b7126474818970e27ea321da3cc45ce31f6374749011011e63751b07f0ea194388dd41c1d4ef0fb23227d1d26c4748885c9263f47c89b3dc26c6e8f51ce464bb)
(br 131
(k 8 16 0x18e4188712e23c2986b09f37d01404931e63dc45ce923613e43519081424a709313e7583746490924c82879906404b71190eb1ec8d9030a644c7d97e1262e45f8cd12e4244545b9061be1ad190934042243f94e1f24647b8971d64248b8f6658738e11f240439c2a89e394464e91be22a4050328c38c15cdf1d63fc5b86f8e319c638a30893ec738c3212558518f10be4645c83f90641415d0f09312217cfb06b12214ccd07f0ae43c8c88f0be558828913ad1109f1963bc46cbf19e0a67b84348291530cc70bf19e7d8324754249b)
(k 9 27 0x3b48484d0fe2741ecf12fc60a2617c3c4708ed1d63550d1f215a2fce91720638a31dc6d86f8a32fd1310d2e4388ab13e7a8628d60f339c8983b0ae14c424b70bf1ac14d1710e80839d0118a1b67a86f8cf15624c6da260c744cd30d511334d0d23c37c8590f22e39c27c7690544c2fc2fce71823f46f86b0ec7c8318d316e3b83d9e68c86d88f1ce6e844cff0c539c818f31d6418498971fe19e738c71061ce558fd0db1263b48a9012dc31d0f07b16e36c2dc933dcfb1131ee1ee34cfb2161f6818f31561ee38472a2e11b3947d9111da3ccbf05f11e2fc7d8f336c9b04d86b1061dd131ce5d88b8cf2024342786e9ce0e617cc70974741e48d8de1fc1943a8d520243c9f1d21ce2b87387f13e7286e9011d23548f08e9f64348d8ce13e31c4987f0ae32417c974141361389f21a2b426c570e743c25cc310145d150750ca222325150cf39480917089414bf04e99e31cb7037a2617e8688285f24c7d84e96e7b99619a3fc648b718a32c3d420c5199a3ec808c307b384629ce1ce3eccf0e91f63cc519be0f6226608893dc2243ccf50f3464888e913e6a85b84f8b71ec878609be2028a88908913a3fc628df2fc22c518cb33ce50890da236678972263dcdb05191b39c479ba0cb39c7497653827c6f98e1be438570c729c3b84f91b0c144c44ca311e738869013cc184204a73fc0fe2989b1ba17e538438830bc26c771fe0b620c5f91e8b8648e522a3e4488e91e22e4cf0ff13e34c5f8a33dc27c539f614633c4f8df10e1da8ba327187686b19e474478c721a20c4d8229260fd45c608e72321148e8df0f5354970f53dc26c24c738f512e8c8f310612e8e90117e3a8474f71ce21ce504ea323ec6e8ed1c2404b708722e2fc2d88309330c3acb718a3dc7391d414ef)))
(br 120
(br 82
(k 7 14 0x478f72266988320224c718e720a22211e4586f2324544b91d30c25c668ed1ca3d48084ba0a11e25d0d0731268a84ba325f8298679065d84390707f19c418bb2cc23c438c31b622c8386b08738c4984999e0d624c71a322ecc7)
(br 99
(k 8 23 0x10511e33c4c93228c48897434778868c21ba858ff10d22c5f8df10b41c7c8588f74242c4fb0c51260da588cf176878c10c311637c478ef08b16230cb90c341c27c4b8830fe23d090e526422cbf0973ec70a221162b48586b0970fe24c369622227b8c11c62445da260d220c6991311630c1022c4ad1c2848124df0e43f4858cf1be2c87e9f63e47184448b11124c4797217221c9945420c5183f91e41c49847a163dc2f8bf1c60fe1563395a1ea5da2e1263ec2b5170c51ac719031023a4678ab04192e0d42f9621171e4bb4641e4618fb06b4647487f176454255090ef12a5883790922e454f90630554449908289a2c48a8972043dc588e32e51d)
(br 123
(k 7 13 0x49a2a25c1bccb0df44443c870fb27c27c8899e1961ea3d8932ec1f4709130d221c618839725184997e1c61c6518ef19e2ec5fa2e0cf0ee1fca30934541dc870cf2ec41c7191327c77a360c322c4b8888f62fc30c870b927c28c5fa2e1c21e45c8a31de3784b8a32051d)
(br 131
(k 7 15 0x33c7912213a2aceb1ca19a2788a89d30433c304ab1662747f0ab13a4644f8b3182819da16c2447f13e3347e8b31860fe3444c8ed186878eb04f1d619c7909313a4544f85b0fe60a3610b27c3bc7092644443d1909d2ccdf07f18a4348c83fa1638421cdd07f2367282181e8f26f83c88f3f4a309f0b12fc6585896637497)
(k 9 23 0x17e43c898ff1de0be28c418498cf22a2ac518fe3fc5d8878db1fe2ec778cf23c38c1b88f17e15a3f4858ed1ca254828dd22a2384788b0fe0b9be0f623a518bf1563e4588de8b83893e10d11a678ed1ca454878f50cf27c3d42ec9f3fc478fd0cf1fc23c7d8ff45c8286e8e322e43c8488f18a3d45f8b31f6414df0b307f33c4f88f17e7488d88f166778ce11b1fe43cbf11d33c7e8b30ff23c5c85f9da17e7181d85f1ba2e4df0933bc2fc558a30ab1de3f8558719464786a88f33c43c3091513a0e43788147433cbb45c7711b1062ac3fc24cdf19e658db08d9be7186f88b42c37d0f10f2cc27c5188b0f92fc4886f10f1f5130658ab37cef0ef1be28c7f90f2642166f89319e3e46d9010cf43c358b31c627c7798616622c454bf3441fc2fc8b1a21de858db22627c33d0f47422a1dcdf0ab3bc38c8591e21e5f8558bf1fd170c307ca3a5f8399561c65183391b1465989f40c870df0df3ec5891308b09a19cff0ff2043fd0310b1667787f87f95a8a88aa3a1de3fc478ed1a24747d99e2ec4341c8ed1192c4898ef1261fc5da1e2162c4618589463b42e4cf0cf36c36c40a3a2ed1725c20c2c48f0bb3a4768419021564a85d8e21063fc7090921645c478be1fa62828c8f2b43b8398eb0fe28c388952fc20c5f9a212a8d85f8950e28e93e3cc6f8811b6344749191c219e2c4668eb176878870db2442ec518e922a7f88ca121d24245190d1da33c40a1609e27c458db46c12c408db474cb0971460244586705f37c4647490143cb306b084a2a3f90b0b324425c558ea1f26283f96216651a2612e32c1d44b91e27c519720fe0fe5d8c311b22e4785d93e2cc1d4a338c3341cc4ba0619e8d89d1221fc244bf3bce7)))))
(br 114
(br 88
(k 7 20 0x414a30a3384338f51be22a5687b1323cc2aced0a33f42649b07f8df28c558f51c65c86aa3a146748638df0a62ac5f8328f519c7482f95a0d267a1214624c28ce91c2858518bf0b934c4e9f215634c1fc538ab43c34c8b19e37429c82946474274879368883989b1ce34cbb)
(br 93
(k 7 19 0x8b8ce22e378770c746c808558c744c4b83e94e23635c4f11b2dc45c9f10118a454798df13e738528be0de27ceb0a713e37c7691b2261c4294fd1923145b8e722e7b83b8d723629c39a1611b27c2f91726c294638f51d635c2f86513a6786386b94e44c648c51c6414ff)
(br 142
(k 8 19 0x29c4482f0c21d42b8f62645b8d51033048899e22233c6b0cf0f23f87787920e4985393a226519050570f622c678a50cd29c44ca30fe14e498528c927c28cb742c25c4989d3e43245188292622c335130c93743846a8c93ec29c6493e29445cf90a30d2444b73dc35c7d89b0a32ac5385187730429c5589313c444898cd2063047e90518a3f84c9de27c24c5389f0fe28cc938c26c4b85b8fe22c4f8c51325c83f8dd13e29c264931560ce4e84e9461f2608499aa13e24cb945424c3f83089f07a1d44487346c31d090b727433c3a89d28ce9)
(br 138
(k 7 15 0x19c519ea26cc10a342428d010e12023885f87921226cb70f5212384f30d51824c832c691013544f97213621cf90c703a9be5190713a34c4890f46445c5589b09b1f45182ba123b43b44d88320e5b835cdf0da44c9f07926453a36182264a508da161564d8249aa1362c8539121123c88d93217e3d4f90f909252a22232264156408694243b90118235c20c359f228cad)
(k 9 25 0x519ee17241d011013fc404849031466284f856956878890f710943c930b92023b50510520e43c8493a0fe2ac4045c92606c3589d1d228c7ba261461468394e2022262050933c44c6090114e28ce309b1922947c8e122616e848a319a2750b3b4448df1c640c708591922e426cf904942427d130ab1e43049709b3f42ac4b89b4141c4cd10113625c9911320216c3a88090619c719462021cc678ed1c65288789d13e22c848a33a44144384049d156354e717e37425c459f61ce5286a8cb43ca745c2126284b9da2e4608649ea1da2acfd0d622427ca70c524c6a8538cd0d641c438c91c28584e9d21da1ec4d86b18224ccf1090b93b4858e93e429c6794621613a748d72263b5050bf20a28c28cf91d21467a9ee14e1261bcf91da27c5c8fd38c24c1fc9f07133435c9d0490fa438b709b17e20ca3182294124dd05293636c76a0a80a360df3f4334278c11163688d8b618a1b47e8f233c46c4988d8f214a3988b10214e6a8ab43c1e41ac718a71cc678c50ab3f42ac8b40c314858cf11641c66862a3638c314fd31c1d4538839c61a68083c98a5184f8cf1f23bc828930a718a87853a0e1461ec750a33f44492e0921cc124cf1da3f433c570658e6808299c62ac5c92216e29c1568d90f3b4404c50ed14e858b910738c9d46440c558a31013ac404ff18e122718cd0d718c2ac790971467b8819fa3cc2ac76a1e1c63b5130ed29443ca70730fe21c4189b0ed1ee5b86a94e2ac7185594621e3dceb45c3143151742432c6e86ea2e1e4878a533c34c52a160c219a498891ea1ea3a8a314e1ea29c44c9731419a498d30ae35c8ba0210e5584d86b95676a362362025188b12e24c28c3988b122628790791462fc678910fd1cc75071a2e44837cfd3b5190ed2160c742d1b22e202538f709110e3dccf27511)))))
(br 78
(br 91
(k 7 15 0x759d6808fd14e33c768809a625c34d150848823a45c9be21239c5c8d33dc4245c98e23634c6b90312612612d131051b6599820b337c778cb1fa1ce698d71d23b5190f51e6474868c5192404748a71da8886788f1363a46b8d31e644cbb)
(br 141
(k 8 19 0x7a90710b3bc2988306b3b44d88a8c51ea718158f529c20c448b935c38ce90d114e41c828e91ea5986b83086741c718ed1d2658cf0f52ec3d421ced0fd3143d4bb065856538e30a718a2546a87133c35cb90a71ea5184385741412a29c571068aa323cc1c64a8831a639c26c158e21d25c8a70d33b442c769de0ea658eb434434328f504f0ee718870971bc3d46b08306f144ed0698ee5d8c50a323253a2620e1fc20c769ae21c15c198830b61cc49a2e1bd01)
(k 9 23 0xbb434434a311e434a31ea14c338eb1da878849fa1fa28d0b0e31fa82842ccd41c42c43ca31ee3ac5d9d221e424758ed176798df0df1463a48390b1828181f639d073047487497634c19ceb0db1ae7e8868a732c424489be598879053542ec1f68688f1064a83398a1626a9050499fa40c758c121c3ec972023dc3bc85a0e17619c6a90129c29c838ff12e34c6796688838ca31a233c7688f0c53cc698ef1ae0fd23c3d8f7146888419d217640cdb0a730425443a0e17233c848e11e63a47b90f32c3f4d50f51d2414df44c444848e71d63e4688c105c996868869461c6828d71fa20a23c768e71fa80814ccd1fa304fb0eb2068385c9ea1ea404d50f52166f8369d28b8688c921a17e7a8f70fb42c3dc858a33343b4cf2021be6a89b1f2136414e3083a1e7083190916620c6a8d10f5202519ce16220c23c5193637cd30e11ee3d4738e33143f4888df14638cb908b20e3143b89b0fe20cf34540ac208571fa20c355011ae14e2c4869c23e40ae4a9da38c37ce90a71b41c65190d1764044188941437c818cd1fa4244ba0e0ae1c43d8849067a82b88f14639c4188707394638d0712e29d150df1c639c5398a05e20c3986b14e1bc2d9728c85f8f51ce35c23cc719a3bc808d51a61ae3bc598c71ce29cfd0649fa2ec670530ce3f4698db1de35c618a71aa404f706a91e3d5150519d2848eb0a30a21b443c378a33f4868b31c4354479131d221a3386b8a722687847a1660828cf51c23ac779130849de2fc8791e8885188998e25c5989b0d12ac2043886730c424204389868885185b29d070b114e38c738f71d63bc232638b942422c3091740431c309093a4254b307518a33c43a1a6581163f9b61bc8990d0c50ea8883b9ce21222cb93cd1d)))
(br 102
(br 82
(k 8 18 0x1c637c79871a223bc758878bb216206458893a41822ece91c6434c9111344444e11171763cc838e910b1a2458670f27681b8459d23440b8e11923b51b08b1e64748391b0e28081b4930f242c63a0a1d27b8708d111e2648d9072023047e90d4543847e8f32163ec808ed0550fe11ce909311e778738ed26c1ecf742430411c699151b4184bb12212c4546188f1ee4589744c1cc448ed1761764582b8371de8d84f86791e474d308b31c1fe458f225d19)
(br 139
(k 7 20 0x5199e3f8a7044498679ee2ec1c8329051aa2366d8f540428c5d9c609a6f826c3f99e42c5d822a0232c6f8e31847082692e1468386f8f50f539c7e8fb21a40424cd70e334c404d51c28a832849a363d48c9121be45437c9711e14424c890a333c839621d21323551b09b0aa478538ce0ce4243799618e8382b89537c9f11b0ff224308499627782248a9c63d428cb106f3ec6d888a0e1dc778bb3ac25c478b92362ac499110932c4ed)
(br 131
(k 7 17 0x4f9192222cc7904a0dc4148c9111ee2c4970970f22c4799094543dc5507910625c5598e1fa38433c7b8f242c4649716c808849111662ac7f07907946c4484b9624043f8ab3ac46c444598ab43c3f51504542421cdf11b3ac1fcf71111663bc828f23086f8d123a3ec7692214e2c4718c118e3ac4351b0b137ca3)
(k 9 24 0x38c46c869091d621a21c8ca066788d8ee19e5f90b04599e7d87d92e4143ac81875a3a4643d440ce346c32d0b0913ec40ce908f2367e8ed1766b811c40c5d9ae4a89f12e3d482a26115206639051fa3b425cd729c424688e11c63ac40c7d8b1444748f30a744c8582589310e27c558c94548287a8c920a3cc898911ae8d83b4459920f42549113e1fa6ba326f87685194e0f64546790d08c8f68192a0d540c749062322325891d1c423c6b8a71968d8769720da2444b8a30fe899ce0819a63f91910b31c7590d12225c25cc106d1d6224678971823c84389712635431ca721a4051b3bc4143b4ef21a0c627c778893d42450311b0ae798158931da7e87688d91d1dc5d9110f3454588a30f31ce1fc7792a13e33c6d8f31724343b8ef26c3b4498610fe439a621a3046b88d9ea44428c888e72c46711b1a614646c87076a3628c770d315501067044a367a86a9e636c7798e14e2c48590106734c4b9f620219c768b13841b433c6718e3542ec5186d46ce90991f61fc858ed18e2321b4888c716625cb10fd1f63d432ce718e5385899e1962cce91e414e7385509a474868bb0f50d45985399e1d24f8e10b91062287d8ce1de11e2cc778c11dc8884d1962e4650b10b93b459a0a146808288479822cc954250f09321a10d1f65f90f0d51fc61a3a23a4149b1ea21a0b926d1d1da37c6890e09346c588b91c24b884885a364f827d0309f0e23046aa3a37c6890d0e11268da2a236454a73dc539163d45f8471ae0de2788f08b27c698570550df2c48590e1ea338770a70a311497105176638608b311233c8090d0ee11473a121662ec878c119e34d130973dc39c8592a21a404d5045a264342e4c71ea16479870a124047da2a10f1b4488c11761764b8a302d1761bc5891634c33c8a89514684a3205529c809091a23bc22cb30f52ec7682b8690f21b42e46b09529c378b312e8c83a4770d21263e8710de23d1346cff))))
(br 93
(k 9 24 0x3e4970b73ac7f8731e61fc4f8759052326399608118e659be2326d8f50f507a8f63cc5b9ba1dc14c358dd0be344df04918e3fccb0810811dc658f91563fc879da899961a4868528d63e42951920230c28cff0658f2298f50ca36c5585f39c15a32ced1d6344184f511544c7c8dd0f93048309509f16e528898ee07a3c8610da748848cb11712217d1311716e25cff23c3745286e98e32443d1308f404374c51090c914a748dd23a6587f8f53b43747690122642c7b8f330c25c528dd36c3dc878df344a70ff0d20d2828c90ff2441bc4f9172067391310322e7583c86d1228c9c612e34c194a50811c6404eb19e0f25584484943c46c4489939c0f2529d20da43cf90cf21e37c7e8970928c81e50531c3e4408c711e6e86ea2a089194478808ba20a658f70f905a7f9150ee38cc10770a52247c88aa320f61da288e722a1a48b244d71011032945390b0a73fc1dcf512e27c868710ce21e19c459ce122294cf2cc33c424869191221b47e9ce34434d1307321a23c5b8810f731cdd0f707b9fa2486135c43c7b91b3a41847b89138c9b09718e2547a9010973740f5190d342487851a0a0c24243c90f13625cf70f721e25c6f91911636828849454b1)
(br 72
(k 9 24 0x21e4b83849719e38c59a2218e1c68887b8ff0fa22ce10c74146a8888e143c76a2a22e7c86d8dd1da5c8569a215a2dc798551168183984198e1c24987799e38c1cced0c71f2818639720f90fa20c7198e344769922cd1b0ad16e36c83a120da7e90111d1661e6388ad156192384b70c51c22dcd51b622a42c5b8791de2cc868db4441fc808cb0ef30c42cb33f419c5b90b18a639d61d61fc8e9962cc618d71e63d47388d1268d8c703d12625d0f08d1de71825cef23a7b8368f540c234458649ce3ec618ed1a23e484a2a1de45481a2e0f70e64b90d07f31c2f8eb20627c8788f09f09e17c47a2a858768759aa39c6384399235cb70ed1123e4648158ce09e1e845a2a126878499ee1964b83244f16e22d0302b12e849fa60818e454e320a608db1fa1f636c8b0cf43c3047e8db25c709091da8c8658cf07c99e6e8930fd0e131cc50cf39c314599073ac22c8d8eb18224d010809ce2266a8b31368588387d38ca308911b3b48990118a24c7d84484b9da4043ec9330425cc707338c1e81e8891da42c718158ea10b1fc7692e12e499fa10e2262f91d18e27c3f8bf1842543390118a1de4b91d11e27c7d88097e2dc7f8898f922e1fd0b0a524d09020d011da2dc7f0439fa3cc5b8ae0764750b08738c3d4c118e8188d87a92e1c43d8ad16e28c3fceb18e1461ec610973541923d8f91c62cc41a06678868fd19e294184f90873ac1ce4b9820c2639010771032fc4d8e31de399ee6982b86b0fe24c314dd1822e47a832c47a126787b8eb38424cf90310f546d19029a32374779070d63ec89a161fa28ce31172321ee1b4279051c68d8448e31fd11089a2210e8c8b73b42e47189319e44c8d8c121228c7590f2ccdf)
(br 96
(br 54
(k 8 18 0x3d1d2374778ff2121265987f404518a719e2ac610612266985b87f21276842c6131c0c23f9c60c24147783d16e2941850f21231ceb10f3dc29c43cd30ee538f520242c8289f1fe8d86e8ef19c404d711d31c1de3b8c714a758828f54647b89e0c22361dcf7216404769193f44244249311e19e3f88d21638c7b9be09f3dc7a8224f71c63b46f9013a46d87c9011ea518e60ae1ee3086b08f1163dca70f7216404891c633c17c6798e13e7584488f0fa26c23ca511a20d0f0b31d503)
(br 138
(k 8 23 0xa33fc5989b22645c7c8fb11314641c7f86b91d3cc828d51f63e4c70638fe7191720e30c7a91938c4b8d71564147f88c88f0cf25c3f9ce09e3fcdd0f522c30c3f89f14626cf346c3fc3e9091ce3ec3f87d9f21a422cf505b2acdf05684b90e4147984946c3388b3b41e63d48c88b3fc3385f0fe18e479fa11b28c1f49316e0a2538499fa1464342b92e3ec27c768b726cf707a90e1fa3a8890a31f421c3e91b1da22421c611fa2d8718a719e4188b40c35c6189b19644c389010cf15421c6b89b20c22c518871a420cf503e9468c8739568787f9191ea3f428c431e61666988e89235c2c86e8b637c41c828fe11e354868ab43c790df1f23b4478f523239c808ab21a38ca5)
(k 9 29 0x4a87984f0ef1cc7f21a748870ae24c829130d61d4768e311e154538638323fc1583f84f23244c8281916cfd04a0f445c698b314e35c1fcef1e638c7f90721a44c6a8df18414e848cf19c3c8399160491ea374748e607c808610fd0df202278430ef1be35c3789f16e13c808c222c370aa38c1281b88713e1de2781b96e35c4588287312629cdf04f20a3c85516c1c627c4983d37c2a9d604b13e438ef0df1da6d8718ed39c32c598a72542ac790d51ea2dc538ab0e339d130b314e3f4809d214e0f26fa0a3f88086a8a7184458e905b4241a43d0aa1e48c99e09e08b37ca713620a184858d31263f8868fd38c1843d31d1b073093154278ff04a0f48682a8808f514a3f8250c90f47f86f1013748283f9ce8d83f8ef14e3fcfd04f8fe6f839c7309e184670fd22224c793dc4248891d07f9ce2dc378833ac5585b84da2e3cc859a644c8c842ce709533c404b70e60aa13ca70859ce4644d8b70f4404f746c46c1e8a71c66394608b1dc3787107485984a8ee1a4448651068d8c20ca3e8b61542cc671011ee1ce5390b28c1de6f8f28788783a9ea4246d8ef10b34c45ced0ad21e464df07f0d3324838c321e2cc538a306944c4f91d1ae2262946b8f51fa474538d51d42261d4ed2164487c9261da3e4cf46c37c888498fe2362d89b07528c2b50909b1de1dc31a1e1363f4b73dc9701f42522c27c678e314e278448f21da14e224838e911a26c77a1e338879be0ce2a819cfd1cc1e420c4494e33cc70ef21643c5b8cf3ac1cd090cf1ce1d45b86b14e31c8290f216518338809463b4308793dd03)))
(br 126
(k 9 24 0x222172558930430e63a4499960e11723c966156314858b34242dcc907f0954248185d2020ee2cc314498f26d86d90e1f289845c738e61e45b89321638c898da16626d1509b166589a60610da39a361a62ac4988707f1622cc672064548d8c30c21e4eb07f07f0c542c5391b4241f21b47d8b923246c5b0fe8a82ad150c44443689210e24c6107a8fb19c538db0d32c474909216398338b92224643980c8fe7184986295629c588e909338c358f2638294a70c70e6438538f23ac1fcdf07f22a404b707f0da4d9ee18e19c6b91b1d61e43f8950a70613fc3787f06143cf71b621e4648d8db1fe1cc2b0730f436c3989e0db1e50307a95a45c8886b10e3dc6b8950f71f6658db0539626891937c19614e7d8a537c7b8849d6185050639be1c28a8a705524c455012068986f8a72324047b8c73a48b0859131f66f91510b2263f91d1131f68b90714e34c648d7186464598d537c868aa226478698b32127f88e81916277824c218b11f234c552121ccc70731621b6569051ae16c6d0d11091023690703220e3f8d51fe094869d60671624243487a14e32c459ee2cd0f2062128d86b8ad1921fc49856a0a29c8586b10b21c4a883a2624821c638f73246a9051ce2c4414d11842125886d2263248c84920a184b925c226628899ee26c26c6120223c22c698659ee36c7f9031d61846396213632c6d07a92e1b4a706d172434698d51ce07c218eb1168a83090f11e3fc6f8e741c34c558e738c1d48c88c9151648e8f315a3c841c5b22225c3696620e29c848792dca3)
(br 132
(br 81
(k 7 18 0x22e698c70924148087598a04a688739ba1ba34c688f21021e41e46884a25c879031ce7b8678ff21e124db0c91ea3748190f37c1e4758f721e4047f91b0327083e8693e409419c610fe43c8c9d20ff454ab0b118a1fc8d8678e718a3c83089e1727b9051ba464878df1561885387a98a33c4743fa161ea808e90178b125c8190f3dc55)
(k 9 20 0x6719e42c2789f05b1d60ac7081e8fb2262e4c537c42d0f0bf0ee46c6d0248e719c22c7a8738ce0ce6e88c9c23e5150708e719d0f0418731623388111e42d0322a6e8e121e1268d8a721636c738e919e2a83144488319e1d48da2a1888a8951262c43d08c8ba15a628c919e3842b487a262fc3d4a71b63a4414b11b4c707305524c4d8b70c22b41cc748df1e627c8083d0b643c818758da2b48b3dc448cf18a42d030aa43c42c4f0320ac1e86110b1c23bc628eb20a6f8ed11d15a8a8b71ee3c8858c50362345384445538407a8391320a3bc1ecf537c2c4678eb3a4314559da0aa15a369921561563c8b31263acd106722609a3cc349be40c7b9164047f02a91e0c48891d16e40c0aa3b47a91d12a398cf16237c6707a1171262cc4916e40c3242a8bf12a2b45898e44d150f513219c8091d11e3f87d8dd2063d48091321a32c8b06715a44c868cb2220ce1cc31ccb2260e64ca2a2dc46c44c7a8ab2b48085316e36c4747b0653cc7f0830e615a19c298fe0a65b84940c1cc5b85f0ea1ec3385b0ee6f8c20e627c1cc8921e42c36c8b0734048e86d8ef2023e48d8bf2266787c9262267685f8f515a45c899011fc4745b8ad3dc1dc45c7f18e3b4b11b44348b87695a3d42c456a321325985299609f295110dd1c25b832c5f95a444384b708b13e6f88f0d11ea2e47f4547934c23c3847595a19c4c83f9be23a3ac448df1923b4498a71242642491d0552b43d0ad1130ea2e83f99236c6f8da0da20e569ee0923ac478311320ae2e89507a41c264f718e878478991961d687888a0621a3d4ad09341c3acb70ad3dc7909907788e568db2c497))
(k 9 22 0x8e91721a2fc738df0e742c37d110ff0be2cc5887f41418a36a321ee314478cf14e2cd1b0f70b145c638f323a42c8c9a608b3fc7a8ed03e0c4338f90871ce3446fa063dc19c888339ea1923d48b0e32e422c658e7172398b11aa1361ccf931c28c222638bf162458888993dc5b9d61462c435c519f21467a8519722362b4c91a2404374ed0951562c4688d515a459a60991727c8f5116404688639aa162768fe08b3cc31c798ce3ec22c519ea40428cf91da10522c7f07d8e11ea3e4c71da1fd0f1a246c818798c71320c45b8df3ac1741ccbf1c22c47c9010b11fc2b5130ad22c17458a22698459031f245c8e88d91a29c5b89f0819164d8638a32046f86991224cf71b42643d48b16e41c478698c72b44450321e0c23d4819461111c22648b0b7146264610861283d1111463846a91b16e35c838ad3dc97079a1a45cb92323e4308c906711618464a22264c704941c6884595a07321c4a81917e0c4249130672c4d310d20e264808d11aa1cc568b608f45c3e91913229c68a3622e264798a709942c6a8d10d5132344eb0f522c3250509911e80888a0e1363cd0f1fc1c44151111e116374ad0c72641c4569d617e8d8da033a222b48c98e2641b88b0921b42b4798993ac8382d8750fa1b4538d146d031072362b47583099620e4c92e06d31c1aa638f520e88827cd32644b87c95a7b8648e12221ea5c882a3218e368f905d19244c4c8ad25c699be2a8518d12321fc10c6b8a50da1fc708dd37c5c8f90a31d6588518b21463e4759e60861ac318731f2146499ee0ce37c1c43385d444344ad13223c5b8889e60b28c879946111164f934c1748389920635c3accb11134c2c4ad16e23c971e515))))))))))))
(br 92
(br 84
(k 9 26 0xd92b46b1c5190421ae208610e535462821c838cd2acfd0cd0d28681c51911d2ac4990d37440c388559fa45c868ad3a43a48c9da0d606b3a43d8a23dc56a120c27a9150ed2120934243d07b0d6108748ea17e8c87495a1ea39c2b51918e4387e8e910e1ecd90e93dc8a8628371b21b2159151ea1851d2042048783b9e642c7286ca3a4544750913e2b50506108b1c4769151ee10e414798ad1ea3fc8a9c61121c4d71de41c469f219616e8c8f315a3d47488511a2744791508f156848a736c4648e8f922a3b42ad0505b374354569de04283821cd71de2fd0d06b42c3188f0f70ce7e87c9ea08b115091ce48886874a1e1746d8f717e1ac2ac1bc9f11a4541e4930e26b83c9f613e718fd0bf13e528718f50d6488f301b8ca144618af1ae2943c84589a8e87e8ed1e63a48f15a8884e8830f71fc27ca707110a1ec568fb24c41c32c5f23c1d48788f1c640c4e9d236c3cc478cb15a4583b9561161e4698ad25cf10870a70d6394890df10e428538ba1123c8539b64543d46a9152342ac45a160ad16e5f91721a4b8459da12e0dca508b1c63b4e90e9274498498af16e7b9c211a2bc1ac9d12211a458c306310e558338b727c41cc50ab2942348f08f13e30c3a4479563ccff1ea1ae16e4389f4642dd1508f2b41f4458690ce30c1e8578b20c63783186b134194610432ad1d06b15e2b4618ab23222c11a478f52050905791a16e8e85b11653a02035a0637ccb10629c43c5f9e636c294289ee3fc404404e939c3d48f08f18e1bc358ff20a1443a4bf0f277823cbf15a1dc3d48099636c8b9a607b2fc464ef1ce29c419ba0b20ec5589111e46c7f88341ca30c319616c6386512e464418dd0ef3ec20ce31561c63bcd30f315a2328e99e14632c7291512e8784790d21e25c2fc7f1ee8388791720e5388a8671ee2948c88714e6d8808e521e23c5691d2bc9b)
(br 82
(k 9 19 0x1b43f8eb0dd1c23c87190b3944248b9130f27e84d9e20f10ad184708d72268a88983f97e4144aa121263c8868b714e7e83f84f8c21e449a366383dc8911e27c3845589f1fc1fc3c86118e384e50953c4df05b0f209b184359ee24c16c7f1151cc1e4eb03a9ca3383c8c740c0ea72a3607f37c7891b20240d090f71c61d4d321442422a249a60e93ac569e21fe818869151d227cdf1011ee2b4208e93f415a7e8e916e2228a86f8f63c8454df2141fc7b89f18e3ace522c226458f70ce46c35ceb0d11be84824a060da22cc70d11be384610f71e41fc678df2140f722ccf18678845c384788fe8a88398a24c689a60fe1848591723a7292e0df314728ff1132061163f8709d67b862a0236c6887e91545c1d4384c51fe3085f8b31ce32c5b8d618a498394c71d62fc5b8e71ee36d0b28c2fca31d66d87398a4c8f716e3f4610db1462884d8db39428c209860a2658658a716628ce10e51c269831ca310a3f43a4e11da1847119e12630c4d9e21d228c7b871206384768bf23a6f87085b8c23acd70a312e3bcd10ed1c23a46f8b705b1da678f14449d19c5b8a710e0fc1dc688be13a214e30b712e83867a3220e4d8638b71ae1ac404a72b419c809172ac21c5b8951fa45c2e8568ce698618df22e26ca303f1d217c568d722a4984088b1563dc8287d22e16e2b4eb1fc29c7d8ab10a20428c8706f8a23cc8b3fc2b44389b1662acef09b27cd9)
(br 78
(br 83
(k 6 13 0x7ea1a38c264d12021328986f91e28c404ef10114646cf50711468c87d8db2367888090d1fa38c759c209b17cb7)
(br 113
(k 6 11 0x2644986747437c8e9061167983884ca3a45420c79a024f8e90679e63a49b15e1132bc8c83ba3a20cfd06110a1c48a8df12235cb7)
(k 9 29 0x3f51321a4646287991e116234e91111625986f88b186424cb0c312e778fb0bc1e64d8d30993d4288d12321a6464d920a1167e88d8798fd2549108307739c8b8951f626c829e21e63ec8c90f1c41fa658fb1668184387516622c6184b8b619d1109b2225b83a9de67830ccf1a26b81ecf51b63c48686f98a18a758e71d217e6c862a3222a7d8749ae4a8cd1b63645f9051a23d48989116e34c8c85b93612a748368791191d51108b23226c711ae6783b91d12e21c519de218178b108644c6c9c21c23e478878a321d4e509f0df32c3d4b30cb2dc40cbf20a2326c85f9f62bc3ec20a2f98a7785b87744c3146c8711c26b827c519b2116599fe0af25c7f8671b62326b8ef1ce588d6132212464779962cc068d31c21ca34c658eb30c465170912dc6c8848521133c4709161ce186728ef28c28c5b8ef1bc7f0c71ca34c6785b9ae1ae2dc6787110a7584789922228cef0a316e6c9262321d61d64da264141ac758b11132324d97e1d628c7709916e1328c9661be28c1bc6b1d67783a9f60d62cc518fb1d67e8898fb1d626cc50c30d63ecd70bf22e1b4358b31d6264788a33a4f71111c207a4782da361de3d8708ef37c3bc8c90f1ea5186787b36418c4c9d21f644c118d123233c879fa1963ac308499625f87f8fd19e1dc6887f0914648b0971052c4f32061c22650d0479f6196788791ce389da1360de19cbf0ed2bc3b44716e0866b86b91223c31c23c2b1fc10c31c7f32c0ca5188f1327784386b92a6883f88f08f254e10610370ac3788b1ac23c26c6b15e7d86d8b70d63ec7589f1367b83a8b72cd0108711626c4f84a91e1cc26c478d60be21caf0870873ec4790512a18e24c479de12a8988e12621c4f89b3dc44c358991363d4748cf1dc1ac2f87711e3a4778fb25c27c4788b08f0be4389708f12e4da320f20ca1e4871121d41d48b07a8ca454828950ea258710d112a1c4772fc13e1ac972cd0b)))
(br 114
(k 9 21 0x3e9260f22448b8fd2ac2ac30c930ee1fc8090a1265b8f50488cb1f6459011623b4ad0af20215a558ed1ea4245891e15e2b45ba2a122126428498912c43c87196e1f47aa3a12211649a3210f2dc7785f0b11fc738af0348ee4796616212257823c45905214ab0b12042c4790fa11631c778b122a23c748e12b4870ab0d518e8d8cb1be3f45788c86b95624cad224464658811062b42fd0111e216588c50bf37423c6f8ff08b2b4578bf44c24c5687f2021b43e8813bc24c409ea0df2c47a96606d9da4787d1be20d0728c2448c8c514645457844c912324583e8fe2dc43c488b71e41843895a1168583e8d7232638f50890fe154488b72168087b8479221dc3a8778f239cf127c5b9ee39c77849a0e3ec8b8650d21ee368369621ac2c44886b1ea568e10799ee2c4848611da3647904d15a4743287d1fc212568cb1462dd0b07391711e588a30d918a3d48e96e408268b11c24644987f023116629e24b8738408ea1fc4783f8af0de8387113e0e223c368c30de1d459a1e109404748fb2321f68390a17e0d62c48f1aa27c3145ba1e4642dcb324430c308eb0de3ec6a8913bc9b0408911f28a8358898b680847a362c4748fd10122659849897116224408d720223c58a160771c4488b341420427d0113620d07047a2a314409011622cd0906b13e22637c388fe8c830c578db11e26cf707f10c3750b1c67887f90f18a3bc588d711e41d1d0b313e0be4b87716e41c2dc4b89322a6983f8d31cc27c5899a126519ea0519e27b881122404588e345c99)
(br 81
(k 9 23 0x4d90f09b2bc6387b91e20c3dceb08f37c3a4ff09b40c3fc4d8d60fd3a46a8d31a236c31d0b20625c202638f50fe25c68a1e0ee3fceb32c43cb7045a3240c40c3a8b73d44f8cb18e0ea40c429d20fd40d0104f8d66897e24c4798e1ac2a8768f318e4a89b06192a3283e8c33543b4808f12324748a8c30fa3a8248ff1ee3b84786b19a1ee43c4d92a688478993d43fc828651c22ac378dd1324383c8951221bc2c44c87a0ca3e8f31b26283c88723a3d48190f15e3dcdf0790c71f4368811be4b9de1d211c11c3087f40432c591062024784c8ed1ac3b43589942c204429b273821827cef3dc4987791e20c0f61d96216216227cef1063f85fa0210a454368fd2022c4cb45c1b27f878a121de8184d9e61e2808eb1fa1368783897e1be214879a21012fce90793d42bc3c9ce5386f83a9de14e639010773fc1a8b708e0b68784c88321c20c8088088e29c588ef1fc11d1507f1ea21c4b8dd0a74644d98a0ee344538ad21e5783285d0c61a4808612fc22c498ef0ad29c8b8970972c46e91e0f2454808b112a19a268ad27d130ff0653bc6c8e715e1de7e83d4ef1fe6987a8991a244c589ee1322c47789137c3dc579031b24f9660fe1d41fc8f0590bc3e84d0610fa30c6d8862021363a836c751a2478c33dc10d171260b626c6d91b0ea6c8498d91ee4f87e8808f73bc4d9d209a31c4788513636d0b06510a42c18c8ba0a3843a9621320fa204ed29c0ec218cb21644c0f47f13613617c9914e6288889f1ce42c5889b2cd07)
(br 75
(br 120
(k 7 16 0x42c6b3ec2688f0cf20c8783bce921e414a706b32c8384f98a1b23f8778fb24c33c41c359be33426cd30cf3bc124459b25885888b0ad10a6c8950fe16227cc5136898458459624143c8ef1b2384264d31368a86f8ad1960fa839da0b134c578fb18626cf7)
(k 9 24 0x22e4599e314769be1162bc598ef2c48390305d0892c42c4950d21624687d1091625783e89911a888e11242347e8249320924a8810fa44c5f8e91628486723629cdf04943c818321131d22fd0922e39c3390711320e3bc768f92bc4248b8b143c6d05382c95e166588cf1e60da338579d61128d9fa128115091c22540f84321e22c8290304a46cc703ccd30633ac73a122042bcd107b40c8791b1c21883cc8112a41c56833c8d0fa2b41249505f31d090fd12a4145895e2a8458ad19246c779030ce2243687e91726422c7098e1f46106b1620da1a28491b224478870fe1ea3f4309020be22c550fb20e35c7795a15a2dc950fa24c819ee1ae3ec2c4648d71f6474798ed424738ef0b118e878158b73dc708f20c505d162344550d32543391b0c33dc799be4146a86a8439ee6b8234df10e354f505f206124879de1ee578868f718a2c47c8b739c6387c85f0922b4ed2440b122c53884a163e48385f8f910c4886b06622c868bf15a474fd19e698458bf3a42c4488612122fc74a066f82c4d339c314e10e946c116328c911a8785889b3cc21a858c53ac2b4738eb0d13ec39cf920a384af214354628cb1a23844246887c90a3841d6588f31547a82ca366f86f84d9c26388485f1666b83c9de2322c4658d51c23bc888ad166244fd0f30b2154319051ae1e42f8b134c26c569da10a1548d8e120a1e4a74542c4858589f24147a8738b11de2246b222116748589261d24648899e08629c7f0931d242c8c8d308f17e458778e911e598fb09126cf710507b1944487d08a1e41e47f3b446c3985f0f21be368538b1102348b7454cd1131ce3ec6a90b0fb2b439d1d2320850ce2b48b04939c88a0612239c338ad4241f4ed0df1ce45cb720a0ce2dc458b108b2b44d9ee1fa8a862855a222228a90509f4342b4d516e7583ac5d0be2321ec493bc214888950fa144588813a42541e4ad13e2ac5b89b3ccd9))
(br 102
(k 9 24 0x2347891b1da43c364871124642350908b4544548f11b24ca712a34c29c8a89510622a7185b92612a6988387b40444d0b2bc24c9109332c22c5890b1a61fa4691112a40419c4a8f910e2dc85922598538b708594e6f8458af354338539ae14e3b48f08d10a838878eb24c11a6a88596e3b49110b1aa45c498ed254ab0108f60f51fcd511a42c1168583391a8881a4673cc46c3bc793a48c88e9031d22263e8b32dc2ac4891e0672347691522e3443bc792322dc1d67f91642ccb27c12a778b10931fc3dcb72163f425423caf23445820cb12441ec468b12ac81016e398ce878338e710e698878fe0ce2dc6a8d92443cc850ef12a578579161d21ec428a71ce13e7986596e8187a9e20e719c459d610a3c47387992a244598fb0de2c4f70951ee23434486a1e45c5984a9c61d6778268711666a84489332c53a364d84685587f20e33c439622dc454af11211a24c8a94e8287e8459d238c8a8d111544437cf90894242250508ca2a38ca709311138c8a8cf1ee5883d84a9f22c44f8e73b429cf109113e2245891509b16e27c733d41da2384593e2bc828a708b13e3d84687a8b6438f142c99)
(br 72
(k 9 25 0x1062fc898d31ea73a126790b1c6454768ef26c4549316e254828b108d9162dc3d49b3dc1ea848ff1f2404738191091847b8d110a5686b93e1262dc1ac5693675835ceb2ac2dc6b96620235c6a8cf22645c6d8ff0b71a21bc4c9013ac3ad0910716e46c63849863214f70631f226c6d9171627387b8c71327788d9da2ccaf1050ce0da2023e476a2a638f51aa3bc738b720e8788e87f22a3dc438b718e1071c4568b71663dc438ef1da57a0617e23c7588b22a3dc5b8b31da7e8589112120aa45876a1a31c20cb30872ac38cb70f52542fc45871956474ad05527cdf0d506d3dc354fd07d3fc6e86a85f3bc2bc5505b87b2bc588ea23a424809191be3f44989f31427c7e9e60ab254ed0b70af3dc798fd1628283d8b71da4d86a8b721e3cc6f8768da4342bc553ac34c5689b16210c2a8f720a4284f81595e2b43cc8516e3f42cc79454d911303b0be6389b0f711c37cef1fa15e26d1711523c3bc2b49b12623c4f8ee0674442e88f1d427c950ef07f31c6784f92a658588f72264148c89312a12a55a0e1622144a9ce0cf0ba2c49b3d4f1)
(br 108
(k 8 18 0xea1f644c790fa2c43c43a9151aa27c6290523423422c9f18e4481ac7d1622247e9062042348507d91a0ea5586520a2145b90e1565983c8ce2b48b08b1b42147307918437d1520a0fd2345b08a8f22b4438c527c16e3c8c71ae2148291210e5787e879116788418429164647891711a22a4f8e210a22cb329c2bc788730f12ac4287488323a21ca71153cc29c578770fe588314f122a4f87882d962569260ce27c8d9071e606a588e908b13e46c7b04595e3c4709071265688683f962428738851ee424579071d25992a10a0bf39c83a0610a7b8d322a27c778338b720e42c7b91b11616e3998e08539c778f320e3c48d88b0853dc6d10715a3f83388522a1cc3f8438752b47988396e8783d8b32bc9b)
(br 87
(k 8 21 0x922dc3dc6106134c8d87ea0607b184eb18e20e3f8b30fd109404778e319c1248b08d15423c4682a94e1de41c868cf18a4449537c4f8354df1a21a22ac778d53f43ec6290b21e31c6b91d1de398e708f3843ed0510d184790689be3ac848611ba4c822c4791b1be1e8a71321a62646109b3dc17c568fb1cc40c2dc568e66388893e3687e8438fd1c21a68588999280870a1a202758759aa202828689be37409b124f71be31c6991b0f23ad1109b07b0d626ce718a3747582f8ad37c7fa120610dcb310b1162cc4a9f20df38cab2141b41b4dd1a21ba758e10d1222384588fb1e443c7f9011ee4283c885414354428ad16e42c698e13e43ac7f8df4251508b0c9202428689131323bc7b06344438c4f8e212a6386383ca068382491107a3dc838b620e46c388fe1be31c8f10b0c21fc7b8fb10524cad11308b2545688f1567e9e20ce27c16c44c8b16624c9908141c41c790f10e637c8f0811eced)
(k 9 23 0x14e21447853a1211e558588ab2544249913e13620a428f511e264818df09b1b442cb70ad1e421a428992cc3e4ab09b0f623c5b8b31322b51505f1262b42b46d0f51e42acdf16211e26c308b71661ee2dcad4542550306d8b13dc7f9012147f0950fe166588ad0732acfd34c1be24cad16225410634c7f2641ccab0ab1e438c4c94e1564f9e21360808aa414539e20ac8a8558930f47b8fe0fe24c538921150991fc4a9a629c4f8f718434c4c8da1263c884a0616e2c4888c312626c5590a03c94e6f8ab3f4eb07f21a23c204a71620f65b83085b8e6498848438a7404404f908124c3884c885444708428e10aa34c2151b0671b444d0926c314b14540ce4c83997e23c1cca71961ec19c539191f23846287920c5b9fa0aa46c374f727c1b64c89b1d23dc19cad20a1362648309b24c2b47912a0ce4f8858731b626c3088a8da879e2638798ad2223fc2a885111374688d50a738420456895184768798ff0d33dc474dd1d20c276a1218e3fc7b833a123f8444e11ba3b4454799a63a50f0e11c636c768e946c42c318d108d1321a24a8b10f70fa56a2a0f4eb03992a1d60aa638e926445461099214478b708d29c598ab3f43ac4d89513e15412a2dc539d63f442a2a3dd030b112a2ac4f88a94e2cc790650e92346e88a8a72b47b9172220ce2b47d92a1028685396e4648491718a7e8ed1b634c678898c51da374c7196434688648671068a8e926429c8f08707a2146d95627c29c4748a8a72b44a85b93e3c85387f15643cb337c1d43fc628678ea43ca70a745c7b85886393e3e8d30752ac2348b93611e24c718f71fa37cad0b126427c538d313232844c991262ac953c48b)))))))))))
(br 86
(br 84
(k 9 22 0xc3205070e220e8983e99e112888438e51ec44c678d726c35c44c9b25c1ae8c9221fa41435c419d221a4647d122324244d90910c24b8448cf12e8895e18612e4d873122788838971021da5d8691e243425c913fc3a48682a84121c0bc731131f4348fb0899da4d82d8571ca6b88995e2227f8208552261a47f8af06cc108c89135c7f9053743c420cc31b2464888af09726c6ba2a1161cc488af08b35c658899367c831c6e8ff2bc1bc5f08911a618911364550104122622c729172363f43c49722240427c7d0aa39c395151223dceb11921a4141d45d9d22327e8628d92444641d4e93041b23a4db1d63051103da326483f86e9b278889a2a0722dc1ed1108d11e648ef3e43bc3bc7d1fe44ca30479b630c3ecf31e23bc828459d611e7484786139c6ea028e82f9191fa3ec8290d1012243a5070871d2464808fb30441c5188b0f6888499d60873047592e18246480a2a11e0f641c8097e24c8889707191a639e210123c7d8d73741ec659f27a83bc490fb1cc7a90d11316e6e88884941c234374469c63dc5f86e9da34c649022260d67b8a717638c748ca1d23ac234890b216e27c449ba6a83d8eb1123d5010409821c66e89720e3ace70bb13e444f105b9067c9c21de1649f1f22dc7b14620c4584d0d618c18c2dc5911133c768ea1165383a8ed1165d84c88b0321b44b9152366282b8d51763f48d88f26c0f6408f113e22c4891b4643c4638e10ae0ea3287291e4350109b0be39444cf516e2bc758d70cb3dc519260a7204458931f220c18e838d71ac2bc8f22446c4490d04d0861e48117e3c4828498ca0ea3684f9d6454c309711e3144f8209063bc2dc9321a16e7d8a33fc1363a8e717630c808c51c201a43cd51ca1d6458dd3a509)
(br 76
(k 9 25 0xfe21c5290b1f613c4d8f73641fc6107f3f46b85887f4241fcf1087136758698778f314e40c5ba1235c788eb1cc1fc3387d87f1cc464fd1ae1b47b8eb3942fc21ceb1ca23a5b8d722c1840341b4fd44422cb10fd34c3dcd10b745422d0907f2162c47b9e24b81de3741e8ed34d090ff40c278818fe4344141ccd31ba7b8458b74744748b8b11074449711d3ac4144ba2a16e45445a321b634c618f73c4910931361ae2dc8b0ff3f411e4d8eb16235435c8e9131d63548b34c23c5f89b16e4890d0910b130cf108b1e242c4992e8788488c9ca35c2dcdd0dd43c8e90d20a1a63ac868fb1ba888d5036909202069d21ee1d6489a2116404f1083a263cc7d8731fe444879b22063ec798eb05d3c50b0748e644c868971a2404789fa22641c6e90d16e8a95e11606e8f68a90d3c414a789361b21c6789b61168c84d9d20e622c4b8821d6848324389361ec22ce91843fc8e845a123c47490220e38c86878a32364911030b644c8c88321e1e2458538891b410619c2da2a3fc6111d1fe48a020eb1ee4588e9c634c89821c8b2163acfd4443c48788b0e25898e0e62443e89b10e294578cf1093ec8687d91a4541fc57a3a0e6234eb11d20c6383947d8ca124638d51e63a4970d31064344b8d943c36c878af12e7883989b15e8c83c8d31e211641878a3a434469865d8728d71ee34c034730f22ec1f20691516e22d090e524401a8a882976474699d60911ee34c0d1361fc5d9e20c721a888d11e24b9961e21c430c5291612e368788e61a23c47f07312e22d1508b1e23646111511522c7890219e0933f4d11ca3647892211922c3a4f108b166374788c2848718459024344350b2061e244c818ff32c4898e122424618731ae3fcb10658fe24c4186f10e17c539761161fa6888121222a788bb1ba3fcaf0f920a22c25c6888b4545d8af3acdf)
(br 120
(br 104
(k 7 22 0x7b8cb25c7389f3ac209150e309f44c7d1153bc7d846a0a0fa8c83242e8be25c7b89342436d1d09f0fa1d66987585d2ac8c8bb11530c5507d0c317c8f03b8a339c4f89726c27c2e8e320e5782f8851863045d88992e0be4988f3fc1942c87120e40c7d90e0831443147d8e244c3b84b8af184a505f15e28c19c7d0a32944d85191d2363ec8b91e12628cef2041fc2485f11e3f44d86f9f62064383f86338c28cef05f23491)
(br 72
(k 7 14 0x9a6f8bb0e32c4444c50951fe474529b23dc8a90110d10e24c5282995e4047a88f45c18c808c516284826c2fd091246c83f8f743c610390b23bc3c83310d22a248454bb0c224c5886b3741247b8ef424c308310e17c3b9071367684789b1763bc5f8df0f621cfb)
(br 100
(k 7 17 0x11722a3a87f06102945480a1218a228629010c21ac3f8a624c14cd910909f42c3d50120a0d47d065a127b83dc930831964f83c8ee28cdf11714623c6f89f136718718610a240424827c7d1c44d8308a50da1e4e922c1fe5f8cb09f1261dd132020fa384e33b426c4f8af12e3a4478748f51f48d0ab13634c22c9f3ec0ee23c9b15e104104848e64747d87a9051f47f8208af38481)
(k 9 23 0x9b21625426c57a261be4983a87f2060ea2883a8b20a27b8930578e718e3dc510d68083a8fb0b2214ed0591f20b2898490fd3a41fc2c9e61f27d88a8478a22bd0b38c3e48589310b2368488490b3ec27d030ef216748826086c91311a1b43d88992e4546e9091ea1f66082c849a126587d9061b23d49b06c8ea24cef057a021ec498c317e30426d0929428c1d48d12a20d07184364839190d321640c8c9131f414441c9b20a2485190b20e38c41c4911c38c769151b226c590931de2348887b22a294444d910641cc509f14a26cfb09f1f62944d84d8ab1f43ec951132342263e9161462ac5792620e2ac4fa067c8e21f61fc9512643c629d6126438849fe1d62e8768be12e22e438fb1b418a398ca30c23a618df1f63b48508723210e5188f3841d4439360c222cf50a312e3fc7491917626c8088f2343e48887b0da1366d8609260da83880a2a3e84f8971363d47f88d23a255052c441421445a322323e91721e18246c578bb3a41d28e8f521e1d275849a2e414208464c71f4708920923a48b8ef1ce1dc42cc718445c3a8e31263148a8b22021d23f8ef21a2163a8518e52024786592618e58a121162c45d8dd14a31429445a2a6f84a88f1167d83b87091e254528849363fced03e94622c2947f91e414f720413e1d64b8951162a82a88f464828768ff21a11e8c8f52162f84f88f08f17c411172bc4347109f0971747d11122e4247f8c32321b63e90515e4684f8631b225c2986d91e16c419de14622c3b8972944447f90b1be294464318d93b42ac528e243851876916162478ab1022144241c8a51fe4544592e15e4698a17e28c20c5195e30c558873f479))))
(br 108
(br 113
(k 8 19 0x5788714a2ac21c6911d324871de3cc4a8550fa1190b0870d21f48d0be26c28c5284a8ba2343e89b44c22c6d83c95e398b111d11a21c578a516e26c911f615623428ca712214e7d8469761a224c7d9a63bc589fe1122264588d1262144d826922254224a51132dc3244287316e3e83cd1b0fb2bc9f09b1762450735c41c1bcd51f244c254529fa1f422d1d11123a5385397614e428488af0fa34c898bb43422c4488d45c44cb738427c27cd10ba26c3e4931161a62bc6e9ee10e7d82f83893e3ed170af2541564889b2dc2dc5789b294eb)
(k 9 27 0x1de3fca315614e5d846a3642c768d31a42ec2885e0693bc47069069212558d32fc3cc28c7320634ce103b8bf1a45f00b1de7c8738bf3ac29c528349fe3e4578e10d32fc6491e08f2ec058eb12628d0722222e0b62361e4ab1161ecbf11b3bc1462acbf3ac5d85f9a61462ed070bb14e7983fcaf2122122ac7f8731463488723c2307b0d32ac4587317624cd70bf1a61a67787b0a529c3ccd70a51f24586b9761fe0e6778bf3ac2ec1643c90142c7991e298499031fe1b6538a31ee2ec758d11ae1ba24d0b0d71ee3acd305f09a29c808d53cc46c458d114e478858eb176425071ac2ac8d8819c242c2f88594a2125784a9ae2365d83c9b659822c9f10e2cc5d86e92e12e578428ab13e21c5994a0971cc8188d0ab1b64290b17647857849116539f60d634c51857916202328529661ec314ab09711628842c8b11a25d1708d12e3e83f86b0ca7584584494e3688d8f920e3ac324ab24c2344991b15e1e4519aa8986e8ff0f31d21567f8fb1b639834a261a67584589511a708328931041c2389131f4b10799ae16636c2148d9ae3988d99e45435d0707335435c8494a1e641c088fb202578458a516e8e85f8b73ac2bc22cd72026385185f3fc1661e85111a464ab10f1f26e9220923ec124d108b0ea254b10af44c1cc411922123e48a9191de2063a90b0c71c2898898be1ae538b20a219c3bc7d15e4048c855a2614a3b51b1a440c39c492020928d88d9e62ac1d23a98e17c19463a26308458872dc34c5986b95623c5b8c72449b))
(br 72
(br 132
(k 8 21 0x1191f62c4738599ee32c33d03222156758448b122a7986f82e8b71266b8cf0ab21a3acd13e442c294fd206414589153041a61e89b0f2156758bf14646424cdf11a32cf50cf40433c5890105246417d0539411e41d1911a1cce105b966454838a50b337c2945b85712e1bc2d1d66281e50d20e2248c90111b1bced06309217c5f88d2063e4859fe1ee42c808759763946f8791ce3d42dc4591e45cd50730812cc858a51a21368d82fa221ce8a9190732dc7f9de126404858f71123bc8b8d722a3b4dd)
(k 9 24 0xd51de1f67a87a91a17c8d1f63cc778e321a31c518799766187a936202414af0a31ea2ec7e8d31ce8e845ce51e62027b8f51de435191190d33d4ed0e323a43c859193746b8248cb0e53ec778fd0bb38c6985f2067f85d90d2062328a8454bb1567e8f70e320a57857a0217634c7d9ba1461165da1e688688491a61143091717e1f4888ed07d224358838b71a23bc628770d626c591ae3eceb09716633c758dd37c17c148fd1f641c7f89523209a628d510632c464ed0e33bc3f44d8bf1f62348c91b0b33dd011191a66e9621154640e8e31190e445cf50aa1fc808eb0c6232888478d11766e83ec838e33943ed011ba468ed05992e4148c83586911c2cc7f11e8582c9190d24d8224f51da2cc39c8f34c1a4248890f24143fc39481464559fa14626c80919166778468d31fa35c3b4c31be0d63f48c9a2869820923dc80903059112124c10493942248b08e9462fc729110b28782c8af092868124c115e0de72a321122ccb708111a7e820cc114a2ccdf11d07b202449d67086085f90d20a42c779c61ca678fd0c13442fc398d11562dceb0e13dc40c7283eceb33caf1052ec3b4ff10d1ee1ee3990f0ed2145d9ae1fe0f271905176234858f71da1a2434519ce11a7d8598931063b51911b33cdf08b11116e35ce31362ec85847a023fc1f46b8eb3b48698e0f221c8e89b15e1ce758ff0eb20c4448d119345150af1462ec758fb1ca224779153541c25d8e5374f9))
(br 114
(k 9 21 0x21427c539071c43fc8d1d24142ec42a021c22344b8931da2c91122a07189314485144808fb11624c7d2061241f47688aa06194591fa23229c6d0490f33ec8d07f1011a43286b0f622c36a1609220c7688b09f1444683e8ed1a4428930fe1da2ca2611a1bc3d87f10e29c5289f126389820f73a46790b0e24645d83049f3e45391108f10e27c46a2a0fa7687398a3c85188d0f24448aa1208d1161242c86d0f26083c86927c888e10e2294848c211e14e28c870873a4464464c11ea31c8d861222314708d32340728c91611340451a124087c8fb1d23f46984686997645435cb34243a4a71091fc3ec3fd09126444424c33141a4528e21761c44389f0bb11634ca511e25d171013b42941c86f1fe24c6e88d0fe1c4408ed37c1c67d8349860e24587ea2e29c29c888fa37c768598fe6086090122a40c8d8fb1c6124ef0c10711de29c4912e21e458ed202214e1224214448f515621e2fc870871465384492e10625c5f8d3156468858ef11a478558f939c29cfb10f0e63ec2fc7d90e4581fc8d0da214808a3384b1)
(br 126
(k 9 20 0x33c5287107525c69071164234389f21461c46d0691f2248348c70a28082ec858f7106144e122223449870a024146122a1d61442ed0719e28c23451a1a45419e8d9151fe4b88d88292e3083095668826c7520621c49889901206468758da14621c4989b1c424c3148aa2640c8509314612625c7711a8586384287494a898638e21cc8b03588325c578a70ed21c498418510f51c4819168d8459f6648458d115629c3dca51061a2518458d114e28cc90eb156234871e433c809091ea31c37cab1c2146528429660e14242c9050f275826d011b41063d45389333c2cca30933acc904a8a5166428c713618e468498fe2ece907688b14e648a31a237c888bb4543845d8469a2324ff2042ac498ca29c7b87520a1cc1d4952047d835c759363eca50611c2176399160ed1ee454a525c25c3848b126859030831e415e25d0d23224c5d9030774048d0498c222c2f8af09b40c3f89744c40c20d151261cc5d8eb1133b44b90e6088c87d8e71a24685395611a698208618631568e85720e4a8db11d2264247590a20a1cc4392e11a21ce11071de39c539365884a8af16e222384970952ec4648b04449720d13095404254738fb0a2464439562124045b8b33bc2045d9011b640c648f90e3444324e1103226558419f6528628b72024644a9da1d6106698ab23636c718579f24043acbb24c89)
(br 60
(k 9 19 0x1be2146188b1093ac7188c9462ec414af3441a228c5da120af17668a32204dd0dd1c63dd11081146464ed0ab3d41d6888d11be2ac215151071565d88c88d18a1fc638bb22c2fc558d10a23bc888dd28cf905b0da1fc4b8850c543c464318dd2ec25cf7045a124684b9d60dd2ed0b0ab1026f8ef3a4ff10236c8e9131be212738899d63bc7186888f1ae1c44091d1762ccdd2321a225c52905102888888830d2204ed0ab3d46a9a60eb22238d0521a1467c8f70df0714146e8f714634d151ea3bc21a28c611de41c35c7a8dd1de888698b714e22c478ab1466883986114640a121167682bcc51de749921462ec6f8f71d63142ec519f210e18a4b8e714e22e3ac8d11e1ce459a20d628c8c88311e22cd510512e7a9622321e6828528d723236c7ba223fc718689ce11a7587699223a29c618df22e1f48c8479061be369033d421c43c9f2321ce3248291a21a4a9f21464646b8971661d646844cd31ac4747a91e6e8678ed1c63dc4650b0fa0ee2a86e8c63bc3bd031d623a1d62d87d1564690f3a4c1)
(br 66
(k 9 19 0x384588459a244c6e94635c8d8f31d2156464869052222247c8449ba2361a4459d21f22c46707d404bb03e8e73dc808673ac116708459f244c22d030aa204648b11d66f912464828e91c644c2cd010f73fc25d0b0df1c2798294e110532433c891a28d8708e90e3344449052ec3ec8d8d12161667f9f21113242491d1f2414748893ac3dcc72bc324348f70e2204678184c907220481a22414204ed0b32c48c88191269870870a3a3b48c840c7d976748ef0af404474889d607540cc71a60479ba29c751c23b4404538ed38c3b42bcfb21640c8b0e908d38c459a28d87485388922c8ca0a2223cc7d9192023fc5591d0498666e844a0a878828e11d23bc34c5f2028687390b1921fc4151911d2163848d1de7c87c849a3232c0ccbb10d1ae3ec7b0c32cc2247c8e31acf73043e43488c9ba1ba808688e2184888458889364646f8b70f942c1c5051da6486e8ed1a2408468ed1ba3442c827a3223222cc930410e738ab17e3b48c9628a839caf0d10c2204eb0a340c7488c96222c18a758679de39c409050c53b4d30af0b134c8910f11b39c8188e9d634c465050b120a7688589713640c559d20b235c40992608409131161163ac611121925588c8732c4859be0af404324ed1ee4645388c9122c4e103fa164544b8cf2021667b8f90d71561cc529be1ae448af1466e8224cf2023143149714e1a2588af3ed09)
(br 54
(k 8 17 0x2c47c8448df1a23e48095e1c24b90f0b122c10220a8e8971a23fcaf0d734c589ee12e20a4589b1be758898758810b122c8d8af454709460e625c6d8d10c21c26f87f1367483887f0c93e4324dd0c2112888c51aa061454818c50e222485a02202588e931c2243248f13624c19c1cc7089207a414748651848791b2064584f89b0fe224499d61266f86e8e91a23840a46e9124b8248590c225c6489313e1664495e848218e11368d962718db1ee384a30631363847ba1220a3d4d30f31fe28c838f91fc8e83f8e1216758448eb05891622443a1e4247fa0612621c8587f37c13c818d316242c758449be3dcc70f92023748490513634c708e608b4147a8a520220a858f7184c106f0eb20c8e8fb0fb2942943491d11282851903112464ab0f725cbb)
(br 48
(k 8 19 0x1567590521a1d62f8490eb2165788198e1267b88b08b0ea12a808a51da0591d47ba2212e2950d10121a3b4528ca40c5384188b12e7a84587113634d0546c1ba3d51d1da45c1250d216414818f737c2544f88314a24c4485543c3242944d9ea1da868459a23543250510f0b2588648b11ee1a22490f1a42046488b4042342ccc92251509b09b22a24c8120c6e8931be46c858fb1d4328ab09b29c46c9f1011d23843047f20a2c43ac829151cc4147f9a24a83290522c1ba688689463a4398c122a2bc30440a021aa7091a15e15e2d84f98e12a3747f1052ac5385792622a4591211a2bc6391d1be27c26ca711b1d41ec8b1466482ac891a23244d8c718237c414810e628c204449162fc474950d124ca54241a23a87d91a1367489314a1d24a87489320424d010c521a374598629d2404890dd1a2388848e91123851107f8ce20a4b96228cbb)
(br 42
(k 8 20 0xb10d23ac1a42c4e10b1344819a611a28cdf0b10ce6382f87510b1a47f1761921644046908b09b344710972c44f88f0692121166492a2125282885923431c468690e22ec589f28a851a023bc6e91e26c418eb0e324c28d1307525c4649f1f60fa858248dd21a1048a8511ce3ec2c5132340571d44da3638c758f30a344c588fb2062e8538dd12e3287b85f0e740c3851b0e738c44d0f08f34c43cfb2164a88c86512a1041fd13075164a508d9190e634c859461242d85187a37c338c70ff4545d83ea06059232518fb43c7107f0a225c5d87d8ce42c6d87f91a21e809071a4c1)
(k 9 22 0x7f8971ae2dceb07a13c1463a8ed18a33c4982d91207a22c8a962698384971622042d9be1a62c4859030eb28cf70692163ac2c88910228caf0279a62164b8eb1be878464e11ba42c348e922e0dd19c81069344bb08911623240422c892047488a9620ce1e98e0971f642c1e89219e20a19c4389337c8b9072ec2d8538e306e16c5d90b2265786f98e1fc519012221ba1568e8a51da12a2950909b3d42ed0504f07a6984f9de7584789f0671166f9112022bc51a2a1f238c848490e63cc28ceb1f613c34c498a320a5d84389337c4547f10b25cf7022c4f1560c8311ee0c8590d23e47a8559d6424448c919c6f85181a14623d150af0f41d6338860dd424758ff21a2484688f11222c5b0670921463a8f90a72bc7488931c4448e8ef1a6424638e681836c7300d16c731263fc6d90907320c16cf713c8190b0459050f4bb0e71b6414459461ce27c7783599e35c7b8491be0f45d84a1f21e646839a3211a5d83908d3ac8589b1c257830c8e87d28c0f4af31c1f40a51d1061944682787d464578688f92ec768dd1fc44c3a4398cb2223446520a21c6b8af0491164d88291a11a6e83a8891762bc7a8ff1ce3dce125c42c3b47a8d11ba3f9010f919226c3f8491a2458ef0af4641ea3e8251064746d89715e0f4a34551b07087a176579092321c218c8c818c8b0f41889b2120945d946112248518b61363d46e9092322261da4083e8e21a4a313c2243a8930fa4b81f4a312e85810222c418ce10c8c8930640083109216c0691b02513c1e8bb34c25c318208511023ec8b0e24643e4bb37c23c3d49b23220c618890d21f422c8711d1565d82d90b13628caf09b25d1543cc1)))))))))))))
(br 74
(br 120
(br 82
(k 7 19 0x1323dd1d2063cc37d0711d43c898d11da3843143d88708e0f63e843a1a10e85a2e22e444ef03b86b176518531da1168887b0572642fc6d8bb29d190298230e65f8871161061bc8e8cd2bc314bb07733c24c7987b0e640ca746c22c39893176384628839a61ac305134543e4404a32cc0f25d8f71be36c1dc8594625c598ef3a424c598571f20ae539f60c639c7491b23a45c17e319fe24c22c778c71ed09)
(br 137
(k 7 13 0xab17e24c244499621dcc717e17e348771225188e8931fc46c8e8699561fc870a32222c47d8b523a4b834cab1164e83e90916a1a2609111da4747d93e09217424d1b0b5116244cb0570fe2d471146598458b523a4c86388713e2acbb)
(br 131
(k 8 20 0xbb1262cc3e82f94621c848d320646c21c9121e17ca717e2c45590f10f2cc28c7910b21e4449d04b4246984384b46c489d615626484893092244598d33d41d65184e9561d25884fa123a8488870d27c9aa1ac828931da44427ca32060ea418b30752ec3fc598ed2127c8f306910624c5f0831662ec8d09142c1d4ab2bc0823787d1fa33c798e71221de4390b2327185d89f1320b638c5d95e06f11a7194e15e818689e62cc324599563eccd1172324347a88512e1665391513a0be5582142b2c4e1)
(br 141
(k 8 20 0x14e19e5189d13e1a620c434411c613a214fb21c21c4f8b343c12c538f51660de2086e12627c598870b343c20cf91762a85a82a9fe3e45984b2128c8588a713e8682d0993d48e8d316621e33d010cf3a4518f33ac154c517617e27c598e942438c498b32063ccfb1cc29c29ce319614e7a9011f6264698538932c45d88e8f52cc7d08e9c619e29c7d1ce464474ff0e31043b8858d60b6598718b31e64195e14e1268789f0eb3fc27ce71ee1ee3d8688b51e645c849192fc13e29c4388c96a7199e1967c88e9f62cccd09f0f51fe5885f96a13e518fb1662bc9103a93e22c2cc9311928ce1)
(k 9 23 0x5a8f71be1d27e8ab1b68e85da320871c628c598f513e234709d624d11057a327986f83a9e6848698db11d21c5189f1ee2cc559de1ee474849ce1112cc8487584b20c358809160b3474db0b324c768a31561627984c8db1e628d190f32ec3bcd33fc19e758df0e313a8e8a70bf28c628e70a327c314f723224c558bb1e6868778bb1462bc5587512e22c4644f9f216a2f85d8a315e27c628ab20c1565a8ed109264b30378b639c4b8ab16253a060e620c558b317624c698659ee3fc2745a9e68a88c8a71e63e418c4988b2d43cd150a725c22c519321c64f8bb0bb27414e798931765584f8ab1da2ec4745d8ab29d0310310128c6a8e92cd0f063146519190c6658558a314c28c850a335428cef0ef1a63984f8bb15614c6a8af146818519820b532c518af17e888818a317c34c7c8530be4984e8ab12e2c4e90a315e2d4f308e8b532c518ef1dc25c698ef1ac2c4579320a639c6690f17e15e798a305da323a46492e3d4498498f32aca7028d1d3ac3d47d1821ac748c51c21167385a9221ec7c83e8c534ce342c3bc2746d8b50f32acbf0eb07b24ca70559de404538f328c29c558d30e628c77a1614e2d43e88311634c588c510e274e30530533543a4b1222234519661c64045584694e14e6e8831a2818719192ec42428d1d1062d429c870e322c3646d9662ec2ecf526517053a2e156798298f90fa3d5150f516a1d4459960ce848658b31e6608539321f22c45589f1a66f84b89d07129c5a84f9823f459a3211625c8a89f08b2cc2cd191c28884b8df0d342c588991562cc3e44596a8e8558b323a23a17ca70ea748354a72163cc29c9722233c7c8c11112744c99a11127c598f3244fb)))))
(br 116
(br 88
(k 6 11 0x31cef16cc109215e3e4fd0fe15e3e44d96a0df16a1fc638564b87591921a37c5a8be00a0f4d90e712e3ec6e8ea15e1d509)
(k 9 24 0x1d61562ec418fd1f22cc759fe1fe2ece30ff3bc464db10d0992128c8bb1ce1e64d87b10130c4685d9092ac464db40c156374828ef3ac71a3a20625c4e9f6648eb2223846c8fd212404258648b6166324809091aa6d87b13615e40c518c913a40484a0a0b62bc2386f0a24684e9f614e15e6c9011462148495610a2bc7c9ba8b8358af11926c499170791ec3747c9193cc3d8ff25c6f8cf0a514e37c7f85318673893192274719760b62ed1d0bb2cc28c538c916620a2bc970b3234eb037ceb2747e885212558528b313a0c345c8e9466d83c8df10a1664e9f6838304759460b31467b92e3b4304bb0fb1828185990a0d128c2cc53a060fa294bb03fa06668598a33dc790eb08f0fe638d918211e4b8851768483146d95620c4b8fb275130db1962dc44c8c94a16e8b8990ed1b638caf0b721221a5793616e32c709172324e82dc812221bc6596614640c6c9012265583e8d113615e5b8c50cb264264e31be5d8558b313a2dcfb10908a22668837a0e1667d8718af1f47a883851234144658b31f625cb70af2642945d8a31566f9d68785190f1ce2ec28c29c898d71de3c85d8aa424ab1f61ae1fe558df23a43c9713223a2ac5d9360ce0ce758f72940ee5d8a312e5b84b88391112e558db2750b10f11a1662d87908e37c4c80f94e21e37c6f1fa21e37cbb0d720c29c3f86f21e186598df25c43c53a0a0ff0e31f46a94e738718cd09b1f4378b30b320c464972bc28c4b8790e61262786f97640c40c7f29435c5d8971ce37c9d0c110a12e6689b166274fb46c07c6d8598eb21c8484d8a210e2d846a361c6428438d210e17c6b0e311211a2244932c4442885f1ec0743598622625c59828a1a7382f90f1ce5d811a339d646c3587b1ce26c5d90933419435c9d11e25cb7086919224ed04d97628c598af1063bc479f21ba0b7384651f2186808d13ec2264b91b13a38c7d8ff42cb5))
(br 108
(br 82
(k 7 19 0x41c47a2e4442991510615620cef1361ba5382ed071b6374519661323ccd70f31be264fb0458a345ce311509f45c40ca71c66086686e83d45c55a020b219434cd113e4044d90b46c18c6785314622e2ec7b9fe1bc87a26202424538531de2028b9fa0408ee26ca304910247836c8f14c23d1b08f0fa60847a0e2cd19)
(br 141
(k 7 18 0x1464348c89910e0cd38ca71061460ee5a91e16a22c499f608f0e429a0e0cf29c9b0a735c1f47187c8cf3344189b0c31ae4895e0cf28c7f90f44c14e868fb1ae3148090727441c41ce323243c7d93e09615e8c847926122678dd0f627cb109321e36c2d5052221c227c711133b427d091ae21e424dd09f10e29c678af091335192cc19c3b47d1f238c7987119a464bb)
(k 9 26 0xf9434578db2323dc344e721615e7f8e108c91e8483d90d2cc2d5010eb1ce424578e129c2d4759010ce7d841a0a07b2ac44c9d22e0ea8c90f0b142c19caf3f43841fa7090524c1d8670b33ac578910b115e38c7d0e14043ecd10ab3347118a13e2ac7784b8ef2c43fc7e94e176226558cf13e8788c8b13ec434384fb1f241484870a265990135426c1ecb32163fc5890114e2bcdd1170cd15625d0b1ba1de186678c71ba8188b9ee0a616a7183b1ba29c419fe0a73143a8bb44c45c89966518464589fe35c778e11da2ec8287d9b63e4628fd0ff4242ec558fd43c354244b140c3ec20d0f12628c7e88c8ab40c849050fb3fd150c31563ac418c51c628c5d90345c46424cab03d2bc718a3176859be0cd28c898ed1f239c2ecdf0c117630c759134247b8fb0af176878fd10942c3bcd50fb1011ae5a8dd45c3e4458fd0425888b87d1f2718779091ee38c7387d2cc990709092ac298bb1aa43c20cef14e02f9568a98a2d47c8e30c51563e4d111518a2ed0505f20a3ac448cf1ae76822655a2a4145d9ba15e1a65a8851aa22655a021de44c4d84794e0f22bcab0973ec38cb50752c5193cc2ac5382b9de2ec598d71924043ec8318a1fe5787597e11940c7f98e07f2c45383a9562ed1309717628c3b4ab1f6858858490ea8a88c8b33dc2fc5391907d9fa424b111928c4e83a9560e327c7c9920831667587c9e630caf45c29c5f89b1a2224719191ba186598bb43c11c2d8bf12e2ac878ef0ef1f24187695e5a88c8fd19a29c598ef1161167d90f0ea1e65799e0fa1168488319a116238fb0631fe1c42da1e4ca221321ee244669461d634c38d0b10624c204bb19e2164d95e09626c8c93a1468984b89b09112e6e9052c43fcfb1130e72ec7d9111d61f66087b1b61a63083a8e20791bce30d32c4b307f12625c4d89d23227c7190110b28c7e90f38507)))
(br 88
(k 9 24 0x38cfd1aa37d1d17e29c42cef16632c6b9070fd44c4051503bd151323fc7e8b509942c30513236738609f67a85d9150991822ac5a8c73d47ea1a0993f4c50c12021766a8cb18a1ea3bc628b522e24a0a115264ed0971760f4248698ef244309031322d46f9ba1da37c559051e63bc6b8591ba1ba35c6a83997e11c4907d9fa3d46e89d1d437c5d8fd0892bce34441cc05a4487d214214690aa1565d835c490d222c478ff2d43089d3442240fe4498237c348398913f44543290a22a4e82c96a7085d81e90322c274428fe13a344428fd25c1fa3f8970fd274414bb1cc17c458bb15438c17e3f9fa106808ef1c24146e9220630ae1bce32d43d420c8b0d21f4344850851cc3b48715e2d44883e8df1f63447505f0ea708991968aa320ea3545990d1fe0ea289190ca0ea4b8799060ea3048d1562fc3ac2fc971be2347a8923b43b4464df10a3848a8b3222458ef10d1165a825cf34142ec6d8f51be35c994243043fc779031ee2fce30b31e66986091b26439c698973f41ea2d89912e2445d9ae1828888186b92e22c5a87e95e688609190ef1223f4d309f2eccb06711645435cbb08d1243cc6b95e1f635c9d0888c61c46133c46c39870a321fe6584b91e17e718ef0bf1de0d4758849a2468149ea0b67d83787b2d4df0d322a25cc50fd12e122758418972123ec850af2d50d04b8922ec708fd41c25c1ecb5374f9)
(br 112
(br 90
(k 7 15 0x2cc309668ea322dce31de1c6358778889ea3cc7e93a1265f8309ba0c28a84f8b30ef474738fe1fe46c44c7f13a1ac71a1613e474a70a31e63f48d8e31f6464ed0352360e48491911b3742f8779f22ac444799fe14e4e8389668081a8510be3744e8ab12e2ccd7)
(k 9 27 0x519ee2743f8fd44c2dc31d13424294848e71fa354638890a72ac608970ed28c4e8f943c2ac7389f14e35c6d8f31fa31c87a0614643c609133fc28c1e50921a206668850f72443d48490d14e4b88493a12e44c869fa14a274518e321a3047c8a743d0710f11129c7f8f937c43d0b44c798d72121fc4289112e28c2ad0710f2743d4799821866f85b8f316643c44cab3ac2ac8789f34c43c1e46397e2acef0a31667f8899ee20e1564d8790a63d44489f40c19c51a163e42ccdd4542947f8810e638c2b8a70d235431c6a86a8fa5189d0658eb324818d31f64f8489091ee2025187d88499220ceb079274b30a73742fc8789d13e28c6f8d330c24c51a168b83ac8996628c6f8fd18e43c8d07321218211e8792e2062dc879091be488698c508f0fa6094614a304538df05f102518aa1463dc538ab21441c27c9714e14e878b30530e2528878a540c55855a163c817c9f1463dc7a83d20224428c751c63e49d4641ac3747d18a39c194b71aa3d47d8d70a31f22dc8f0734340ea8c8b725c24435c4887f304304eb146232669661261265286691517e5b9361261bc9d0f71f62dc769031031da668eb0bf39c28ce31fe4f85b88f07327cdf1090f27ea36091206274429151fa23251a2e39c8887b9de14621413e389820f532d1507911a7e86188f2441f25188f1824ea2611e28d090a719614e759be12e30426c9d0971841d45b8fe13a488851fa1262cca30a32ad070dd1d628c498c5156454448970971125b8718d53dc1c644ca711e3d49d1f28781d5190792ac27ce30930a4354391361a426c8921285841ca307527c4d8698fe1664b8d718e37c3d47c93a43c738fd06504b1e4878d71be34cb746d1d))
(br 100
(br 102
(k 7 16 0x799366f97e868a711539c2d4e30a71ae818b310d17e3ec79a0e21a27c598d73fc27c599ee22e47438848a3243c409de16a2fc518bb1f67c86b9d61071823d8691e61223048f08b21235c3f8911de25cb711116a2ac7111b264f518e5f8559ae2324e84e9de16a719030b53d4104730b53fc40c8d9663dc1c42dc9122441c8107c922204873b4454398670fe16e8e88586e3ec46c8b0b7092424b508b29501)
(k 9 21 0x4d8b31a62948d91d15641c6f8b7206698768a731c3fa122121fc3d0638f63ccbb0d10aa26c2f8731d646c1e9460920d26884110231c8a92e21e18e458798551162dc87a120f44b8a30fe2ec3104b8f70a50f476a1206b0ae224973ac8785185613c25c7310523a424528cf21a3fc38c732ec28c5b8d71561f2528f737c3b48487d8e63d411a2dc5f212444eb0b314a2a8598b735c34a2a14a444558558e2345031e437c758d122238c738db1de0aa1a440c9b1f616626c870fa6e823ca33e4474d704da22344288814242cd0121431c4241fcdb19e6983150935c5d83ccbb2164243f9ba0ff28ce31de10d3fc3f8b706e17c7c8d737c474599153dc41c5b8f91e6444558a33ac2ec8a8b716673922464f52264347385f13621a7188f1ae29c5984787d34444c8685b9ea7c8538459267d8678df232888718f30fe17c4f90f16e8087c8cf1d631c698f72327785da125a8828ff1d61a6808539b61223ace31013bc2dce710116e2d48a9ae08737c6ba1a1d62ec858911de3ecf90ff0d24042b8739060d24387317e20e6b85d9d6768758631461cc344f30df20c42d1d07b2026d8539da10a2dc7d9ce8493a2021ce598cb1be109206738ff16624c6f9ae1ae3bd0d1013cc6d85a87338c10a718ef1be8885b8a31fe27c599171e632ceb10b10116622c5b90935c5d8cf0ef1d60747d88b32c2d4848a336c404f314e8284588f1a614e658830b524c2d49912e1c629c9b1d60fe244778972dc1ce2f8b727cf50e31464347d8a509713e6589b0b51262944f8753d42dcef3e41de38c6d8fb2cc6b8990f328c3bca71ea17627ceb374c1))
(br 104
(k 9 25 0x698f6288631860f64086e8a608d34c6b0e61764184085b8a241c619260f30e48b8558559be36c69a163aca303f4ff1aa1cd0b0ef28c425171d63cc148320a510529c5b8d313e28d0946c22a2ac4690542438a261a60c214a6989d1aa848529ea12634d051053fc4243ea1e1a6738848f51ce3fc7e90525c8985188f374490bb14a2bc55a062260a2249c60722aced09d23a7d8818fd1ea16e69869a2646c8e87e9aa0fa2bcdd22239c31419cab43c31455a0a16e16e558e71ee6b84b8df1ea3ac7391d10f41c37ca71de3fc6ea123ec7911512e1222bcab0eb354718e706b3d43f4428f71762bd050ab3b43ac7e88d2063dd010e71021ac4b84b956235090bb22a3dc71883a0a46c1ac6b9ea3fc7690134c354359ba212878559f64483047f1fa1cc1e4af0fd28c30c8511b1f446c398aa23a1867e9c6182124a5033a3638c7d8e714a6685285295e2ec539d614a7f93208f28c2951d0a327c27d0f0a314a4c8850a525c27c9b1fa0d72447e8a32dc38c3989b0d646c3e84991e43caf0c52364e9f20be1ac4791510e1462ecc303513a1ac5506b11e848818e323a42c8495e15e2ec7d09d07e9827199a0a72ecff08121e334ab0550fe22c4b94a07327c1acaf0db1f45189b0790ba62889897212334a50c52751b0732360c64785d19a1ac7f89d15611e1f4e3202488559f68c875855a2a15622c9110b17e2acaf0b7115294d3035084a3218cc519611c3ea1e25c3cc768fd1ae5d85b8a50ca42c6a9ee10a1e44b9fe3ec0c24b84895e12e1944909115e7e8850f283837d191563f44051d1762643bc57936818878558f216e1ec9709f12e7b88544c690658ef1ac6e9130f31f4478fb2322321f47d88591e2246e91338c36c6e8bb14e3bd0911b11225c4789d35c224758ef1ce40c2e87923228c479561c60f23e8f91f63cc5588b3fcb5)
(br 76
(k 9 20 0x668510e22d4528b30bb3d442c598f51fe1da69a2a214628878513742d45da0a16a0f6768dd1ce4084d8e70cf10e23ce31da2fc7d9fa18e1ba518ed1ae10a3f4eb1761de3b4b51193342d4458b719a8685d8b51fa828458bb31423a5a9ea888398a30f22142d4429161c46b84f89b14623c3899a0e613e7191b11e5d8528b537c28c529fa7c8798459066d82882899a3d48e81105b1047d8579021fa3888d8c26a8308511360c28386a919226104bf09b434538fb0612cc778598613b431476a220f21844288a9662bc5a9ba23646419cbb1662dcf50bf0a7464598669ea3748142479a0a1ea848831de1a67e8e311a4345a9150d31061043e8f5216424dd0e308b375111151fa3d43788322642c869110f26686f89f19e3bc34c8d0de42c5a9f20e32ec658fd23a2cc6e85939c24c4d8c713e2d4fb0f714e1dc7191517618c204338772250f07aa2a3dc7d86e9962ec2248e9c620a5388a8f51f629ccd0449c67e8b3464c1042a1208522a3388a9163d43f98210b4245294614e294578429462a81785b1ea18c388b314a1a63751518426c7d8ef1ae10e2ccc11da1ae154f511d38cb50e321a2948d91d1a62bc6a8a73f501)
(br 72
(k 9 21 0xe32142248c9fa16a46c7b07e90a1c8428fd1243487f9131ba3ac8b9461f638c7b8491a61647391e23223c558af3cc28cd50fd1ee464678b50c718a829010e33cc6687e8668f23148c8518a5164df0831f61e48990515e2ac224b53b420c3c8bb15e0f25a85da2a3ecdd0630fe0fe404ef07942c7e9d6888448f31aa41cd708921a2225991311d1e48588091d1be15c698db1668c8d520e7a842cf51b6428a31fa3ac8991b0851fa6b91120e76825d0b3545f8778f53dc5986b8d30af3ac5f89714a2cc6d98a0a2474558830f32d46aa020ea2ec4585aa1e6e83a88d9ea3144591116e8a84d8b313e2d44e8d53ed091190bf34c0942c8731aa44cef08c9de39c8999e37c4742dc4f8871d669839d1b16a3ecc30ff1f63ac5a99e44ce30ef1be8785b96616e16e3c841a321441649b32c16e2c9ae0ef2948c8af16a26cdd0730f225c6ba161172dc1a4b52163fc808d721a41c818a53d4f91ea698ef1d637c738791f626c2dc4d8c34245988a9b6166828848890f26b88c9962324241d4a31192bc7d89f37439c7d99a0ff3ac3ece31360d338d070cf1a63dd1909f20e2d4389be1c67983b9ce16a294f53e44044d8fb1de2dc405090e2224d509717632c4e84542b2d4809fa06f16a719070e33e42247ca164248c9150792ec8089d434c1)
(br 68
(k 8 17 0xcd2362d4334b70f713a2945584d91634cfd08b17616e3bcaf0f31be4b8798df43c2dc5791d1f6428358b31de5a8798b7404f910b1961967185d9ae1ae638c50df19676a2219a214308fd0f26a88a8af1762d50510114a2bcdd0cd10122c3987915e25c1fe3597620234c7f8cd2142751110d2d5190f51061ce2bce32021c6838868798b25386a90120a1a8cb0cb1ea2d4868d60b2434ef0b515e34c378e720e36cd705aa024348296613e26c888b33ecc11063ecdf1f229c598ed1ea40437cc718216e19c05ccd39c3043e4851ce06a7986082e1568384908316a3d9ae1de19c4289b2363ec608b30ab41c31cb734c25c5383496e2acdb0a516a2bcdd10f0e729c8291723221e8e8ff1be2ac7b8dd35509)
(br 96
(k 9 20 0x3345b89d14459a360f68590307b0d6475130b71ba35466824d194248110b0521a6408a31090ea798148822cc14e84a0638c0a620c2082288e1f4868b34242750b1c63088487544c090810830611ae3bcd31e626c18cb309b2050908142c16a80a263a88304216c2e85f0fe0be3e8290550fa216328f30c4144770850fa17c8587510431a320c86a87a90116632c719130f54542d50d0fb3f41fc3a80937519051334710d31fa1a63bd090ca39c2bc5287e9ce47484a321fa4b88c9092d42cd05073a3214a2325a8b734c34c5b0ca1764b90320a7a83acb316a184538229c66e839c7f11725c4e8b511615c2dcdb23a898920b34046e8df0dd0b338d191ce14a778719fa11b30cfb0fb0a5434f31010ef12c618290c63cc8ca121f61f68ca1620e464419ea0921c45291110e3d44286b07f42420a261c816e4447ba028d8f308aa328188ea0a14a7d881a1221289880909434082718a71de3ec3e9aa0fb40428ce314e32c8699a16a26c808af14e1ce25c9d22a40cfd09f16a3cc4d91d1fe294819113d45910d14e15e1028c9ba2cc32c7aa0a35c42c29cf53bc2ccfb0dd0eb13e354f516641c818fb0f538c7784589f4347b9051e6888408f509223c8690514a8a82dd1121a3ac798ef22a668528af3f4790cb0af16a718358cb3cc4e8bb0bb26c41c465032cc3ac719de22a38c6789d3ec3ac8790316a16c3587b11641d0109b1f632c718f514a8585b8bb20223c5a8a31f61be5288c9960b538c9b0752cd1b0bb11d2745185b0cf13e3c84591a25c2944f9ce0eb33cb544cf9)
(k 9 22 0xa316634c618b50db464811b6194469021ac4591113632c3dcbb38c3cc888dd3ac2cc204eb0d61ec4589b1562ec888204d31042046d8b31760448884106224a120b51e628c6a90237c65840a22415030811fa2dc658df20e0cd1e5113ec2048491722a4744251919a0c42051142c08120c838eb062315090721d642c4589b0220c45d89232c1e44105a8971048c90518e888db44c1e612c148721021028c89237c1e4205194446b86e8f318e334628d51ae0446f9114242d4411ce36d1b0f91462ec2ec40a2232c0e47c91734c4451303a8671aa408d718a848409113ac42483897176214205131be3fc8b91121e2d4f30813ec07510a40a124745284e915464718cd42c510811462123e4851aa2127e8798e30120a45f83907d1248590918a8890718436c518759562025983110114426c55a2230c41c8791734c15e8083b0961ac3d89b156445090428a34040888084220220851136444e30b544c658848a316630c4248a9170966983b0d626c559110851aa758559e632c610973ec2046d8ab1963cc7d9111be33484a320cf404798ff13e45c35d091da4446d8e746c0a33f4188cd464869091ba3b47f88ca223d482a062c87c884a0e3fc2cc518eb21237c288c31162ec65a1e2027d8184f942c3f4519091be2d5031153cc33484a2e1f2425192263485184906f0fa2947a8eb1763ec879f21f2428458a317631d110f514a2ac828c51da3f48c8dd454464b50f90d241c8c91133471))))))))))))
(br 68
(br 118
(br 88
(k 6 14 0x33460a1e0fe8d86085590a31d091ba0a743c6e8691365a90a3146e8b51f6414738f92a42acdf03e92623d150ff2122ac7c8e32443a43388484546c424c111e37c8a92e11e20a4d8b53f431c7e83fc5f1fd19)
(br 135
(k 8 21 0x548e930c609f616c24cdb1921367c84da121f226c5f90918a7588889b40429c7109b1264084e9c214a6887d8c524424cf709b09b2dc38881122344708f92028983e8dd07d26c7c8df2223447a836d111a2384b74543dc2bc830e61a44f8e70a640c8483049342c25c399d613e2d8e345c3ec1cc719522645791521a384538549362745a85788f205190898688832bc618eb09b29ccd02e1061984109e37488853a0a13e3c8730a73dc26ce91b68d84b88b89f0ac8a8a713a1ce578899ae15e3049308d8ce618499152940ac8090d424b3)
(br 128
(k 7 13 0x7e93a6696a244c707f2a43f48491718e3385a87f1b63347d8b6434334729090b72ac598fb21a398728338f31325a85a8b34247e9a615242c29c4996a2646e9093ac27424cb544c39c1cd171f62446e8a90a72d5030a91662ac4d86509b4146e89909b2d51b)
(k 9 24 0x1563ec3388d9fa37c3ecc119622e3d47d9190d61747f8478e31362cccd11b4340e68d8ff15e3d45a9d214e2cc5a89b41c3a4274ab14e1d25aa1618210a5b87394e37c3ac9d09b0ab42c818ff2bc13226c4e96e3084d8af1825aa2621a1564b87d94e41c20d1b13a3a424cf91e4c91b605a95638c598a71ba648d91521250510d0b237452a2242433c758899b624c86889956196738578ab16a335170cd0cd45cfb08996a45d0b09d1092cc4da0e3fc2bc848b50fe1cc66a3211e29c5589b0ab0de4b8ff46c24c2bc5594a2744b8f206da32888ff21a46c408e122e549ae13632c8d8b30cb10a37cc30ab2363d8fd09741c174b71191362cc3f44d8f535c8399e12e7f8378b74441ae578b345c2ac3c8af16e8588589b1566d9221ee1ee3ed1720e22e8487b917212858464750da20e30857a2e0f24282499e1227f90946c334578839221d24b86135c4248d9131ee3346490537c1e46189b0fb16c35c832a41248b8b740c9f0eb1be34c818899221228d8d11fa16e668f70af13e2ac4e8f714a29ce105b9a229c82877936454838dd3644c8b50f50dd26ca9022a3644c295031ea41c8283896a4347b9d222e46c5390708691517cab0af2d5090bf10b2ac1d28b89113635c619f63dc2a50d0ab41c328dd071a2e528488a913a7a8558a515e8985b9322262a50507546c264b54441b44545491b31c1cc4895e15e2d8538a922a7b85286c93e2a44d8a721420c4d96a8c9e62121fcc10c23fc838f320a424488fd44c44c711b238438d1715220a8d8598af314184898411221c4f910918a8583e8e34542ac828c515e2a44e8b544424c31cab14e1562cc8893a0ab41c6d91b18a3f87e95e2121c4a90af2641c4b54644241d4ab204e5))))
(br 116
(br 88
(k 7 13 0xda0c136c7f92e1ee5f90f1cc374af0fa5484b86d4242bc368b513e1ee14c9716c3044b82f9b63387f8b507212c20c732224584c8b31ee394548af1564285490912e44c778cb1113745a9be0da16c0aca90920be31c558a91cc81)
(br 135
(k 7 14 0x3acaf06391e21c579521524183988b1064e85793211e5289f0830bf0ee458ef2263ac2950b00d182478458c65b80a548e23142f9132063bc808e316a05b184579b216e17d0b26c21c7a89715e404274b70ee16e4786e93e1165a8a52ec0ac4f84b95e2d44588d0af23c4e8a511b1e4b3)
(br 100
(k 8 23 0x1964b87789d40c04ce31031567588c8d612e1ac27cff1de7b88c9f615e274810974746b15e19e5b86792e15e25cf709702b2dc6f0b51ec25c870529767f90307f92e2ecdb0973f4558678f73bc3dc474af1763fc8105781a7388889737d1301312e274274810d62ac5aa160972742b8650df3fc6e8e5099474358e315640c8509d09d3ac888f70f240c5aa0e14a2165584e9022143687b9de2d51709f09f22c4d87294e25c8085d8af1662ac7c90a15622cdf10b2d437c558ea8d85388e93a18a578529fa1168188596a38d05)
(br 114
(k 7 23 0xf48986919a06344c8492e12e2885388e1ba2d84b8ca23216c790af12e29d030a945c36c2887c8c246c831ea22246854a02116184478972022cc4f8a71be5f85989715e23c538a91ea4047f96a14e2644e8539521864387f93e45cfb0d71be3bcab09707b29c4f82d9568384f89d15229d0b0f51be3f4849170bf2a44c901176274828538751ae558549ba42c8105d872156548312021568888c88e3ec3190b0ab3bc2a45d8731c41be7d8ab204a5)
(br 128
(k 7 19 0x1ae1e9030c3194bf1820cc2383791d3fc26d090e716c40c8322646c20c26c6523a0cc5f8429090b71943d0b67d86a84f90a294dd08b1762888d8529528285491d23440c2d83d0a513c8295614a1bc5390318e3f4274870d92dc6087c9fe3bcb5)
(k 9 21 0x3c8c116a25c1662bd171fe222838973f44b88b11e3847c8a513a8987e9561322cc538a51361fe4e8af1568c9ae10315e37c2bd1708b42c464f71fe41c36457a226b8961161ae81845952116364818e31be4e8898b72bc40c7f99a418274548af0f637c838ab35d09017d1735c6388b9061ae7b841a0e3ec35c83a0610b2d50919c2747190b10b14a116548af0a926c2268592e6b86187b0af3ac718b30b219c8b8e73dc20c6b8a71526ca1a14e1be858cf1b222c7e8af0689164c88d0d727442c6b88b1d632c6e8fb20a548858cf1663649b0df1ae5585498a8d88185796a16a858579fe15e5f8889f61f6828364668852bc25c8596a89838c9b41c2d4264c51c62a51709914e2a44e9ee15e21222c608579b23dc7a9522641366c96a8c84b81587929c464fb1ea44c468b50af14e4d87d93a8d86c8f714e2dc5f88ba0633429ceb2942a4578970f51b242c5b1c6559e61fe16e2950309742c414859d6103465070d70a51562da2e1ea1ac858f721233c3eca746c9f06c8f214a2d8408ca1bc424ab1f23f42ac758f911e205031be14a8687c8fb37437440c794444b85789f1561566b8b313a4344c83793609a29c9746c464578b70ca1bc5287c9ba3f431cab1368986189914a26c5989d12e364b503f0d725c6e84ba3612e46c790df2ac44cb542cbb10b10b12e8c824a0a38c3bcfb0a937c0f25490513a2bcff10b2ac2ad0705b8f22bcdd0bb20a2bc8c8ab44c3bc7f87f882a1a3d4a908327c8384d9661a24e81ec7529c4443a9561ae4ca360961bc638cd1fe1664083a95638c5ba2e0fb0ea32ca71c608530c3d95e27c5984b93a7b88c8ab1f6374828cd0ab1763c8d10df4241e4672951d))))))
(br 104
(br 88
(k 6 14 0x1168d8bb2221f2578970cd23c454668af12e428388cb15638cb511516a6a86a85599625d090378db2143c86aa123d4558b537c19c424970b51e50710912e2ac5a9e612e45c409090ba1c63dc6f1b63fcfd)
(br 60
(k 6 12 0x21e21e2444e88f2bc2ec5792e226244498cb08f27cb708d1265a85b9de45c739051743045d8a61ce6581f51b22e47877a2a558244ab11a24ce30239821fc4787395653907)
(br 135
(k 7 14 0x12e2cc2d45b93627423a4c95e13648a2a2dc348d70a64246f8f32941868694e1ba46837cfb1de3345f93e14e2bc2e84b96e21c4f85d88595e4c85a9b616a4885613a0ce578a51aa37c838be16e29c4e86d8832941b49b11a1f4e1)
(k 9 24 0x4fa2e1be3bd0509136c27c245051768584f84f9ea7385d8f513e6e85d90519c2445d90617620c459fe11527cd505f09d27c5a8d909f1245283316e38d1111513e1ba5d8b711746c8385d90617688885384f52eceb1ba37c2ece305e1763386c9ce13e2ec428673ec2ed0307a1648384289116a2ec8308313e2ec429c28685d85589722e8990d14e2cc7786709120c7f8fb20e235090bb09714a6985d9031de3388b1ee44c29d1b0ff20c3fc8b91b27c848ea22646c7b8ff0832d44889d3f40ba20c9114a1d42589d0ce7c84b8888429c25d84295e10a758428621fe488428578ab244f91151768688a9ea16e7e85d8b31b42dc4786710a5a8385111f2264838df1fa4e82d4cb0f62144c91b11337c7ea0a6483a8579fa18c7f87d1f210a4b8778fd2642d4d51171173047f8db1f229c8f05d10924c2ed171fe21cdf08310d1c4779131fe29d1b10916a2bc4f8a71f22951109741c1b44e8b51763f418c5d2acd709b1761764f89908b2945583351714a3547e91b16a4e85598a20a2945a89913a25c558fd36409438cdb0ba5386697e14e2745a8a53dcf308b93e2dc4d86b96a1162d4a72061162442d8eb29423c454e719a2346982296a3f4114bf0494449d40419c124af0fe22c2bc610452741145d85f9261761e84ea061983f84d96a3586e85d88a1ac4d8f325c8482289b14a424db0d90933f4849011fe1b27c8f31c609a8987f8d63749107e88d24c5a99a14e45c4b8ff20e3f418c2ec609265a88d8fd20e5586d88b3251507592e2bc2ac6d2123f46682bc872ec459f621619a2bc4e8dd0af1ac6da360e2374438c916e8b84589d1222dd133841de4b87195e2cc434b51fe41c558a54151d))))
(br 119
(br 88
(k 7 16 0xda6686d2a425cb508f10225c67097124114910ff06623c248fe3847d86984946c3948d8a921233426cd316c0be4247e8d31c68c8931566381368d91e10246c7108f26434c618c7106608e31aa22e7ea1e2024248e8c71522d4729151fa1ec3f8973ac17e498970d2244334a73dc25c6e8c521227cdf)
(br 109
(k 6 13 0x9713623c4985484ba3a8a8992263f8571824643acf71ce0e61bcd711925cb30c11365a85a89913a26c71a221362a44c8798a911137c972dc444758b51c2404a711b12e34c488df13a2d42dca71c63ecab)
(br 102
(k 8 27 0x1be4747589b09b45c618a70791f4364fb196708fd13241426c6587f2168484d9f216e1883fc9310d26c4f8b309f1a43f8c215e2cc8106121a136409ae2123e44d86114443445d0913e4543fcf310621a648378ea414c110923a72824c4d8c1434548f91c42945989f152304729221220ce4d8f91822a4f508a8f62cc1c50b1860b31b43f89723a4d8298718fa20a378b5186488358a91f23045999614e1225489d15e7da3213e11e11e729152a44e8b508f0f73f4a51820e619c6089d2dd01)
(br 60
(k 7 19 0xd9182374538c51963d42ad0b119454678558c138c3f4bf20a2a42dd0909717e20cf911912625c539093dc44c418c31960e620c558c34544e88994e0fe19c879c6192858619ee70842c8295625c3ccaf0af314678f710927c910d713e1c2538f70f723c6588593a41444c5290b22e3dce309f0d62147a8590fa3745388f45511)
(k 9 23 0x1846085789f1c22ac6d08f1064e85a85591b25c43c9d0ab15e428418ab1366388d90f1fc2ac738ff40c3948d8c91f23542bc7da22156798b6198208c10f62ac6c82e0e316c638df24410f1fc4b86c90a1981982e37c7e89d47438c5388695e1568a89d19e1f224cb30b33d4628dd13c3045784b1ae8584881d1ba0be27c488820be6491d04138c8588886720641c126888921c46a8660c2324858910667c84889b06642d0f0b5464434a902b0be0be7a8dd232057444493050504e8e61fc16629d11082278a940430c29c5788233c45cb312e1d63ec598d312e4f80b8cf0fb30d1d0b342c14e27c609f634c6583f89710a598e30cc0be1cc3315e4983d89313cf70ea8d8719223fc8184fa0e43c3051713a1ca3f47a9031be6485b8c22128284913218a38c3a8494443fca90d31262acd90b33e4414194eb20631c288d31928085b9c21ba25c498cb0c630c699ee2e84f8d9156354444e50e124c27c831111563d42b86f24427c49992236738cf0af13e2ac478d51321328d8cb1ee858658d522a19c418658d5222489f209913e579fe22625c4f9e613e3e4558e71e63fc8490b236808898f91c60493ec4b9ee8e85a8671962a41c45f0cb2142bcc10b54443043305794a174408931242a45789d1e671a0a2265b8d616a0a53e4fd22a1f28287c98a1f28c8dd1aa43c3f46a90f2323149105b93643cd911d0e27288c9020ab3e42151d1aa2745a830d193942d4dd14e13a5b9054441841a4d926419c294488eb394294fd0910c2204af0ab1b4204558cf274c904892e12e728d31524f8264af16a2a4244579b2204444649ca7f8528d913e19c538598a722e4b8868e52a42143d95e7083391716a2a416d0d19242c1225589b46c2449d09d34c274b3404bf)))))
(br 113
(br 88
(k 6 17 0x5330d1923a0fc558899be34c2bd0b06718e888619ae0f623c4c8f31ac21d1704587e7b822cc343c3ac5a83d19a37c810911521e657a0a12237c8890f11e1be438439325d88c8911a64145a8fd1562eccb)
(br 89
(k 6 11 0x6aa023e442c8098226443cf70c13ec3dc5da2e22e6f88286716a3343ca0e1d635c6f8f715e41c538994443f4b7)
(k 9 26 0x44c2acbb19e21cc10993943d4db1190c12ec699ce1ea4882dc911ba2fd0b0f51ba7f87298a14e2ec578a51072ac4e8c5474264488bb4341228c8799ea6685da0a20a29c6e8bb13a2ac2444e8992322ec7f8538992d4529ca1562d50d16e6481ac438b714e3343c8f7304d505590b0bb19a21c87936264c120a294fd0e50f33f48b8dd1150ab3947e8f730420c4887d21e295050fd0f34646f88f3d44145d89114e868b70f53fca908a871091414df0df19c728858f61be4288a89923c3745d8af18e35c668db0ab23a629e61566a88a90b2dc24c5ba0e23a7b84e87396e2a42a4af132334fd0899561fe538a508b26c0d6388ab1f62049d0a51522747f8b7245190ab067354489071322ec7e88295e22e474b708114e2dca9434d92a47f89b09b1fe5b87920c7591d2742dcaf21a1522e9072160832a5051261fe1525b8930840ba5490e16a4c8579ee2fc1562ec9d1268986f8bf2941e44d91717e4347b90523a44c8589911d0fe394a504b16e3744695e3884749d0fb2ac7f90b17e2947b90d22616e22d1505f0de1fc6793616e578529131ee498c20b736444c838872ac7b8ff2320d512c6b0fb094474dd0d50e5464c308508e91e5b8d71aa3f8899ce1961345ba2a1522dc55a1a0fe1650508f08f3cc678d516e7a9221522bc5b86f8b71ae3cca509b44c4c8fa7c88b8b518e3dc8c8bb21e21e11640c1f51544c8585d96a3eca70478832ec538ab2742745a89119a4d86688f22a244438479ea3f4a900d10a13a22cfd2941044796e8081e51720e3dc7f90f1162ec5b89314e0fa4c84ca3a16e2a48b93642c0f222c5d94e898559221ae3fc5390f216578538870de2dc6385b9521ee5f8438b72442dc2c8a72bca54441ce2fcab21e22639c878fb20e3fca70eb2dc4885392645c13c5585f1e62fc2dcfb20611a7f90f1ee54815d0f10e2dcaf07f13a13a7e85b8fd1ae43cd30a73dc2dcaf2942948b8ab42ce1)))
(br 110
(k 9 20 0x1a644c45c8f18e3dc438790d64151d117194244d511d11e176328d544c7393e22e35d1b0970c13fc7a8eb1262265d90910727c304709111b28788a885264b707b8f935c8687711e3fc8a8878ff08745c7b9033ec45c5b8e71e626c830710fe2dc8491121a26d1304289946c8897e5782ec7b91119e1ee6ca361ee18c2688f2642ed011c25381d8868be20a3b8a708514e7385b9061066286b11d15e3d48f1360fa37ccb0bf2322bc7c85791e11e539ee09217d170f920a2fc7b91b2022448ca0e04091e8b9191aa1b28e8464932142047109b1168d9ae5488a8d911e3e44b8bb14e1168086da120a22047c9522222a4910eb2023e4608f31ea2bc9b2d41ee4885789314e27d1509115e458578eb1fc1168d8490ba3548395225c26c8c8a71ee2a44b9072d43044c8fb11d1ece51be0972a4488b53e41f626c3585d46c659112ecb10bb0bb37c8990309b16e34c7f99636c45c5ba3241c17465865952488288913cc174428df3242ec710f71b24c86c8f71227c8628538bb0d66ca222121444891142c22c848f322234c810af2121ac409c217642445885404a5)
(br 101
(br 85
(k 6 15 0x548ea1e40ea3c9fa0cc8289d1a642442c8b873a0e44c4e8be1527d86f8a920242cf90c72060ea548fd13a244f308515213a2f9c21522743c8d32dc1d47989722645c638c920e40c6d8fb07537c1fa3a9ca384c1)
(br 128
(k 7 17 0xbf0bf0fc358a61cc4d8bb0d67385d87d94e2a45b0730fe468548b134c1fc1fcd317e1642348f1f63f41f93a0de5988386b02944c8b9921622644e86b1f6418652dc27cc91f23dc7a8e51b6192498328de1a61942d86f4642444e8931364183dcb11363547d91a8d83549d1362a43a8e520446c5488d19a20c334fb1166186187f12216c418bf1fe16229c728fa3cc1fcb32d42c44d89f14e2a505)
(k 9 25 0x6986489d1d634cff16a33c2ec60917212738899ae0c93fcdf0e142c6d827ceb1ce1d6898ff41420a898899d6728828b51928181acd322630c4089716a3246b8d520a7984b90516a34cf7093166294fd0590ff1ac3e8829ca40c164fd1093cc6b84990b19e598589f2212738538b312e7ba0e15218684a1624c538bb05204427c5309d176358c33843843d0bb334424691320521ac7299214a2a4468c93e41c4309114142dc549fa1c229c648f919e818549021c24247f9821527b9f61ce274324a513e116828990c91ca274468c710688889a122a43847b8f925c27c549a61be27425c1f9662a425c488c71924f9f604941434cf92c4c503d0290f22984f8d614407a3986316644c2445491b14c4c86b0d7424e711523640c8306b09d0fc8d91a13a2a4889861151763fc859ce3848e91b16219446c8311a3488390b22a40c27c3288d46cd30a71522c48e8fe15226c5884c91b4245996a2122a44c88b9621c47f85d8a911722d1141434c5a9050e61a63f89132429c4983e9522347d8990b53247090211329c5888323a13e8284193a1fe6989b0931365a85a99207242c99304f508a9621ce3ec7f976162334848b21f64f91d0819766485d84910a8282a42c4e720c8e89f35420c648bb1627e8898f533c474474fb1ce324db05da121e433cfd0c52a43ecc112e1b65a9e61161622f8cd1a6192798549f21f25d9ee23a4143dc549fa36c8486d8ff2123ec4f9173343e4c90f33541fe5d8730c914a3548b39c13a3f8790e61b47c838917236459ea0bb17ce10f52d4d70f70591f635ca713e41c8b84e8a747427ca51f22cc17c40c8b1823e45499e2125a9ca17e1c25b8cf08b35c35c4e9fa3343ec459b61163d4f70870de25ce50f31c2394f924519)))
(br 95
(k 9 23 0x3f4709d61153642dc7388f1323f4f907f96e70a262260b7314d937c3f47c9e60ab0d240c4ca261566c9aa07b19a8d8851e637c1fc559c2728a90e11f23f4b10758e108b3947c8559b289a221e4699c212e8888a8223e45a86999a1267287b8fe0fe7384b9621b22747f881324136629fa2223150304e9f2348728a90b7274ab41c44c2bcc513e2ac548839628282cc579c24147c8b11523246c83f4971923346c8888fd2bc4f8a90ec3147c83b1a42681e94e40c22c1b45f1f25588188e98a2ac8a8fd1f2898708971324446a8f92dcfb09d1222d4548cd11139433c7b8c53e41c4559b20911ca3885f2367087d85f05222246cab1527e8888b113419e838a91b2418648991fa38448845a222c47ca266b87d8df0d739c1e8eb1e612e37c428b506b245111114146a8498a516e07a5a89d3e40441e9320932bc598a5384384a703d2a40f46b8972c41f66c9050853f4838758df15e36c5b0d92a4ab0488af13a3144586b3e41ace10c93dc588589063486f90711e08a5b8f31322227e8cd1aa2a5034341ee23c3d9b23345b8990fb3f46981c4548b11327b8c919a1fe7e9ae15e15e324d73cc2c4d50249ae25c5a9f21922a46c838a0e2c4408549e61fa5b8d51327383d8491fa12e6a86a8711023343da360f61746a87e1fa0ae38851117156888d52142ac4b89f14e799ca1ca3ec2ac5889746c4448b95e31c3ec598b13dc39427cf71f444ca738519029ce11ec27c839030ce3fc2e9ca20e6d8eb1ce0f66c87280d09214a3390d1f6156294538a93841ecc90a50e27ca22236236388c9107274394b32143947088b1a62a42acd91ce478228c315229cf30b109b2a4498a5156274459fa15208a4e87f87321439c7591616621c7f16a5b88984e9152ac4984d96a3fc3849f0fd3cc7b83094e22a244b135501)
(br 89
(k 9 19 0xe510a2c47c8c911733482a0e3e4808c93ac2c4f70d510a3d83d87f14e3dc5785d0e235ce104e89f192339ea1c21f6728d323c124458f51f24c88388f1323e4408c939c41c6286d8e74647d909081434204f50c92321fc55a0211e25cb13f4499ee2ac8a87b99a3f4849170f7384394fb1aa34c464838d7045404e70558b524c22cc90e716a43ca7102758878972260923f8870de23c739b66086b9011b607f36c539ee3543d4d30c11a63dcfb1f21860ba29cd716a34c464808d333c34cfb39425c2c50710535c5783893e1ae25c438af3243244f8af132899d68d8499070f520c3e4fb0d71f2528879020753ec710839c26287b8d70a62050d0e521a384628f544c1c46d9626f827cdf0df3dc2ad0920a3548087b8d720e2d4f50d721e34c848c515637ce50d70b137c7d986092354828579ca2027e8839923d48986f86f186459d60b113a878df2260de37c7507f35cdb4444043acdb19210d202759a63d436ce70d31d639ce119e11a194608f937cb7)
(br 83
(k 8 18 0x3845a91919e106738709ee1ce44cf30e1324828758cd0ab10939cc10cd324444bb07998241ce107d11e5488d93a7a87a84ca322328d8d515220e848b111344441cab3946c85d8c90e11fe234db05f39c274708c73ac6185a9560eb21c5da1e08b23c4c845a223cc3ccb505f3545da2616a39c758ab2c4394434d919e82a020b54042326090911e11e2ad01394648159111d624cd908f3fc3ac2f90b2063243accd2643dc8c9aa20a3547f8cf2026d8558833844448d9ea1fe1bc478a512e2acf302f88b1766091b39cd70f22a41a9e60fc248eb0ba0e28d87991b19c3d887911214394364f32642ac274ff21e25cd50578ca2222d8d50f225cf706109d4244b8a941c04f2266aa363cc478f715e738668a92dcfb)
(br 77
(k 8 17 0x16e4342c4fd1133646d9110f94248c8358db1622a4f30578e744d050fd12213c368851528385b882a0e0b741ce111e19a4f85b99e11e16e8990718634c2d4991767386689d16a34c5d9e60e66a836ceb16a589ea1c22027581486aa023f49314a21640433c809ea6d85285d89a7c82a470a023d45789d19e2c4710db1f23d48308319e204358cd1b62c4558c93cc1c452881106739ae0ba27c39c4f8c923a8082e91e2bc67841c6b93e21c20caf10133c7c8ab24cbb15627c8b8af20e054418558d512c30c5d92633c648be21220a7e94a12e2ac589b615e3047088f1563546d96e06e15627cc71ce1ce5786d92e2165b87088c9264050f44cfb)
(k 9 19 0x558f919208a8be558970ab2dd0705583b41c5b8852228c8558a914c17c8385d95e0a62bc8b085a0e3ccab44c44c8e9191e615e4285d9323d43547096e1dc6b0f50d930c558e51f22ec25c559031ce20a3ccaf19e2ed1310334c274529b622e39d1b09f1b2264488e13fc830f71fa4347c86fa261526a8444af39413a898a5384294549ea1522dd070729ce34c79956478618c71262ec4e84f88c91d236149522223841dd1b1ca2147995e12e294489111f23244c96e15e27c2bd130e224d0506c93e349f6226424428830931066a8990db4443ec3ecf3394394578a91c444cfd0fb37c41438a0e58845837c8b18e529193047a8df1fa2648888f0df2d4bb0a521c2ec2eca524422e4592610e22e498fd11e1fa2d4869012325d8418bb47422c5d99e5488e86d93a1ca5a92e09a2ec2f8990e11c4424910fe08e4b854a1a22e12648a261263d96208b15c4647b0df1bc304e706f94a20d0d10d0ae264638458c712e7e9261062c422d130be7995e1aa1aa888fb23a0cf3ec832123ac17d071ea192364848831ce3850d09d46c1163851d134588649111c239484a262364750127c444849011b61f67e838a0e1a6478e708f20e8b86f90742c4446f8bb17441c758831ec3e48589f09f444738af44c20e8b8331f64247088b2168d8419010612a4849133cc2742d50110b1ac6d83798a2c4d52acd7))))))))))))
(br 62
(br 88
(br 138
(k 7 15 0xd7115112cc911162a4374a30ab3bc4f8458931ba27ca70499ba2344f9ea14e2cc990714041c43d4d712629c18653a1a2d48091e14623c7d8d31ba1de3b4ab10f264739a219e22e458a718e35c264518d5156878e71b641cc5068a222cc6d8911be3b44789914e24cbf)
(k 9 28 0x364e302d3b4668f50e6424f90338e71de2f82d1be31cab32c818c51be064058111323cc769fe0e321234c5f1da1564780b18e1ea7f86a0df1461685f13228816a360da3a47c88b2061ae37c3e5112bc5d87498e364270cd16a1b42acd317640c6c8c71942ec4591b0da40c6c90935429c6f8b506596a5188498e1ea424bb1a683813857a3231441c6d0f90d442cf50d23a441c1aa02788368ff1c60d41548386d17c810710ef16a0d48f19619c4c8d510a0ea83a3a05b21417c6710731c19c428b528c3a4af0d522c2d428cf906228a1a1762bc4688b10e0ee3b47c9461d24d85188d1165485a9b216a3c4a705f1f24c9ba21a35c788cd0d74643c4a710d3b46a85588713224cf50f520632c830ed1b22d50706f3ec1ae1950f1164d8464b51ea14c5d8739aa29c438879326e87a91921229cef10d10d23c5188b1363485a8a71c61ba4883b87321a44c8e91e2350104d9ea1b424c4796a214e9304304458670df1f2444858f310a2a4bf10e1be538af0f121a63863a060ce2bcd70c74041a233a0e2ec7b0af0f22a4488c11461140d262a1e2062a46508b0c216c1486b1d419419c538ea668229b219a14e338610ff28cd50913d41f22f8818f24044f8f51ce4646396a10e37c7487718e39c6b88f1fc17c628cd1061c4104289aa3642d5010833a423c4f9a24299e11a0f249863a0e2bc5483d93221e4d91d10727c17628c8ea0e42845cdd20e1ec910af3e5050dd1b213e3645491b1ba45c4c8f31fe888e109f3e4768c709f4243744d85490e16c668f94143cc378ff31427c7f89b3a41147685b1b221c930659162a44d8a713e8684d89323a29cf50a715e6d87c8769367382f89318e39c538df20424c39c9b15e1ce53a0220227c498d11365d9d611633441cd91ae39c26d0302e8d50e61b4cd11612629c859828783a8c52444347c8e119a0c6789461325d8154f115642c818868d91b6738f9214b3))
(br 121
(br 141
(k 8 18 0x1ee468d10931d6528bb0932142fc1c6258c328c9116a17e14a419521264546c8ed2022263bcc52bc22a5f8771063b45d92e11a2441dca308d2a45a81dc8b2941ee898bf17645497374498c206e808d91a213c5d877a260fe8a8e311545c28c5498a16e458549f60b7314bf0b71dc9b08695217e4d88895e06e5282886d14a25c5d8d919e518548d91e23ec809131b62dc578498f28a82b8fb0ea33ccd0dd1f63d4b523c18a5284988b13638852a123d422cdf0792a45d86d91e136314c90793b4a7)
(br 120
(k 8 21 0x6d9a27d8869c60962951d08f1c68890508d1aa7f84b8a914c3445f0d61524248c94e40c12623ca514e27c55a0e1264d8434a91072d4498ab13e3fccb08389b28c5d8a71561f64448c8ed2a50f0538a920641c858af4645298a21244435452a163ec7f9072fc43447919055a1e629010f715e25c838a71766e84f97e8a86587f23227c5d8af156898538ab1521c65288990214e4b8bf10a17e1ec9306ea2628c910bb14a25c55a0e152384499368b83f8a7176294688809363b499)
(k 9 23 0x1323ecdd222314808e119436c8313629c13e3291d1c2658384652fc879151130ee1222025b84917622d1d0450cc244528971321328098616e29c4b8d214629c8d3fc22c3b845cb716a294cb0b716a2944ca0e0a915e629de19641c329060d220a4f87b1de2342951d29c36c8588b1223d4748c11de2ed1908a8932bc4f8a70db20a528528b515e27ceb20e6b8388f523a464748612fcc70518ca234488bb13226c4f84c8931767f9a20760f60fc4ba1612c4188594607942c669161267d8388a926c2bc5aa261d244c7d97613e538538a51526d85a89f0b5294538ed30c14a3389732c7791e0ff4048a8931da3bc39c52a16126152628bb22a29d0f0df21e1ba48a321228387686114e42c32ca917645480a2e1d6244d10bb10b2448090f22a899560d91343a8a708f14e26cbb0a7176308931ea1ba678ed0bb0fb1268e8f519e0842b88d1da888578a931423c4d8af14a808878bb14e21e4d90710123d150a515e858559a215226c468af156344444a51f68b8488470d128c8488795e12285818a2e17425c2f9ee12270a3212e2645b8eb1c22ad132040c227c8084d3dc444751da15e8982a46116e2945789f0ed28d170f70ea135190752020ea54a3a09a2a41c83e47545c808430a91844ca2a2021568591322a3583d88b19620c4789b20e102518a522618e5b84c93e67812848a2a14a428488651322dc970a31842ac7f99a49825c7907919c3848b15e28c3084795253a1a1a22325a8d911e16a4d85a9262447c8244b51364b90b02f94e4c85f89b14e5188b9566a86f88514e2d42d49b0830ef26c538b711e5485494a16e29c9908b0e11228a8d108b21e6c8cd27c24427c791ee13e2948b0f60964089b28c2344888106911a6d8ff0e72ac8589f2bce3)))
(br 117
(k 9 26 0xe910a1ec434df1820f11527d8f7071404428e91568e87b9461d2344d511d264354828f745406f4748a9ee21c678ab13e7c8679011f62ac24c679be38c578d71da3dc4fa220a339c2944f8ab3ed0908710a25c4989914e152888d514617629ccb11d1763ecb33fc4746f8ab2227784b8bb0972cc4d8b505d2bc38c628bb0b339c619462224fa060492946d8810fe1b64c87f91a2444d8599ce0ce4f8930a712655a0e15226c5f8c51c61565d8ef15e2942bc9904d922264628d71763546fa2a0e226c7785f28c124548a512626c4f8558ea22c264e30818b61e4239228e88885f96a27c4749912e2ac6a96685838c4989b2d4538319321366d8354439825d8468a313621c4b8a718a3a4ab0e91465784d9111963b4498a727d0f10b0b30f64b8679361322344d8a536c26c42ca5152438548b32125384d92215229c25c4d96611a579ce0a71ec6f9160f61c4428214a94444443887b21e214cb0f93549f0b510527c7785aa164981bcb513e3a4ab44c10a29ccb0f908d32d110d915e3d8bb0cb1524f85287b10a27c4d8ce14e2ac7788193e1fc579d21362341ec9710f24c530a90cb26c5788d07b27c499ae1562bc548a51166f83d8af13e37c37ca92442343a49f21622c4d88112e1e4488d93541d2608528d226c3f8931563b4539031222eca30499662443f89714a2ac17c7b41d1711721c5f8430ae184678cd04e29c3f90f1646c82c85e0b243c4f10f3b41d82591614613c8a88b9da16a458ce21e5985289b1522ad010e31f22024584b1da334c710f1de2cc538bf36c3a4518871522bc8088d0ab43c3d4931d425c5a8cf0972a4468558fe23a4c83d90521236ca50c516611c7b95e6484d87490129429cb316a2341d24d9132ac0ea4689928c3a44089925c26c933951b)
(br 120
(br 72
(k 7 18 0xf24248d9ea0aa8b8471da2368a86791518e444750c70f28786f91b1c645ce50992362b87686b0ae36415ce305733c850cb0df2fc4d8ef1f62cc3b51719c27c4d8af1527b88c91b0792ed070e50ce09e7b9092d41ea5d91522614657868966212548ff31438c4d8839a211c7a8ef0779ee404b30f943505)
(k 9 22 0x531d26f8ff30c29c4d9f61b63ec731260a53ed1115628c3dcb31761be1f6888850ff23c519a61f610a7b8df13e444518ef38c36c2a4f71fe3b4cb1192222ec598af0e71fe518619961466789f40c40c3ecc319639c828d30ab38c5da0e748bf0c92a4578ab18238c1c4a31113143dc5f8cf206404638e71464d86e87137c2a4558a313e6588c9de09f1265a8a341c3e4528ab13e2bc519662ed0b0cb16a2cc32c9b0e20ba1c4ab0559192a4e90fb29c498850711c65185588a88712e548b314e28cc10c320683a1e0e9474878cb15610e2fc778479fe39c4f95241c41c849110aa3044596a1820e25a8d910a5988895e1d213e838d12ec1664b8b514a12e3a90909f2bc4589337d131130b21a43890f1024742ac2cca71367d84089f17630451a06364698878a736c3c9aa13619c3a4468b523c598d30c11c62cc850ab0fb29cd50d511a3e424c9b444394889011b21566a8f61c634c7790328c184768d90b221459847a021ec3a8e50f911a26d111aa898888a515e34c4b89314622cdf08f14637cbb0a3049294538ab41d170b51361c642842a1e2268e8790fe16a4588d1a618a464228930f23b4a30b50b526d0108d1265d84d88d11e16c3f8a32bc4743a86d8ba4047282090e1b6898338751ca128324933a419c7908b11519c80a0a14e26cbb29424c2d8b50ea28c3f8ed06929c6d8bb0f255836c8f1361c24588d2a51b0670490cc1251d10138c44c5f1f23344348090911a3342f9921468784d8b32ec38c5989b3940e4518718972cc529ea09214e7282fa02226879ba16611a808a317e1468e8bb4641e4094210ce4748783f90f0be5d8bf45417c8789b3a499))
(br 116
(k 9 22 0x1264445d8c31ee354445051111f67187b8559f68c92e2a425d191f640425c8511922c4688c95e16e4d89f40c136618e315683840c8b19620c498549c626c6da1a1fe38c214fb47427c2144994a4448e84648b10a548ab13638c4648d42c16e818579b63247d9070a94648590213630c7d854a162ac6d8d122241cef06086d2a4518578f9136468419561f64989f10b25c2ad0707933d0f0af0e319e35ca90ff25c22c538972942d45491e14a5d8548a539412e294a91fe24c538e315e2dd1d08d12e4088e9aa21e1fc5d956898578498af2d429cb71f22ac1ec368dd2a42ac81849a165185593e1520be4789f1261e47d94a06128d0745c16a2ec8592e214459010932ac44c8d0af2023dc678a71b22d4858bb26c29ce310111620c7288d176214a90d909a19a77840a321841dc3d8ea3d433c9703a902838f9156314769460c3474709011da40c828539164441fd0b22e3bca546c37c5490f20625c25c7b081a22204a519a1be25c669f21b226c808af14a8d8529761ee4344f8a7212838578a534499)
(br 141
(br 128
(k 6 12 0x244b526c4385990a16a4688b11e1ee5d87188316623cb70851764c86d8dd22621e478478f9364244e32bc3ec2d86f11e2ac4687f96e11a459521b613c20cef1ee4146790916a2eca5)
(br 104
(k 6 11 0x419662646ca3a3b4910972ec2444ca1e3bc12c3d8279ce22c4982689345c6194621a3bc738d90e3414464f90c33b4af3247b8a320a38c418db1161d47694a0d6116648830ea0c28e90f18a2ecab)
(k 9 28 0x19234c538cf3b43b4db0b337c3b4e70c11c47b859876992424859ca2128e8608b3454394768f222a3b4810911023bcd509310b23c1a464936294848a3384454769c60e33b4990ed414394828ed2a42fc394ef22a424828599da6c8728a3047a2a4184c8772fc558c30a916a7d90b0e32941225599643c599f21da1d51103c83592220cf910223c1c67c88f1aa608294ed11e8484c9092fc3b4a70df1da548718a914a7087184c8911266585288709a4d88f17e64823c779462a4578ed2123ecd94343dc304490e11763c86088111a294d90a30f28481487b1a41844097e0e62cc4d8933242941e4259ee7c8408ff0a512664a0a1ee304889320f63dca909914a21c7b9051642a44d8af04b164528ff44c3e4518c911e2d45787694a3641bca91c4384608a31522ecab08f11a384324a514e11e5489936c0e25187515e2145d9051ca2d491374414468769222dc28cf711e38c5d8828f92cc4244b8a32d421c4794a0fe2ec30c499462dc9908f1da374848f70ea2eca909312e2dc4c8ab0f71c63b4b33242042eca92123b4a73d42ec44c9b0972cc388598d91c226c930c922a2eca509912238c7a8389f25182651129c3743bcd92bc3245d8af2125587d86922220c718438bb2127a86da263bca93140ff28c578e51ee2ec8591116a2a4dd14a14a828558c91522941ac3a9460fe36513115394bf0bf3ec42c42c5b946294e30529c6418418528a30d92dcef0e32262ec488ee13c42c8b0b71f6818648bb1ca6e86489109e22cbf26c454394751923b4a704f14e08312263a2a0ed244728ee40c990911462146f8af176222548769161262a4828a317620cc70a3176818238f715240c2e8a515e648548ab3e4c50911f212643c538c90ea36cc10d219240844c9126444cd9106122708728351ba324b52cd19)))
(br 137
(k 9 27 0xe10d7354591aa1a43c89145c2bc810af3246785289139c21a8b9011de478388851ce6888b88511e848479da0fe23ca908f16a214599f216a354558a915e27c5d85d8af1521a48f42c2cc528a93fc12e7288d19e3544f8af14a3bd1d0b341425c5588790d1ae22c4b8808f523ca91fe1161ca4b94a3dc4048489319e414b50dd2ec2ac5a9aa21e45c5a89115625cb332c1ec2a4cb21e4242d48f15e1b65d8ed1de5383d8a51fe3bc678d515e2a4d90af0dd1a224ca509323445c970e30e2464a7067966488205191c25482eca916a294f508b16a334878711a238c8c8d508d4546789712221e598709524f9be0972345f89b09b1663847c96a29c25c384791be34c17cbb2941fc2d8bb2ac4741e45d94a234598a745d070e31263dc538e10d63642ac428559221282d4489162bc2b0a90ff2bc8b8c106b2145a833c8f1fe4b86e15212e408790ca38c698af1aa3086a9054243fc3d8d91565d8558e71ea2a47b8469fe3f96e08f2a44b89b07b2165285f8973e426cbb07c9525b8859660f65388483a9ca334ab09112e26c4344b94a2dc558ef4742043643f89742c4d8ab2d42ec428cd0e22a47789109112e868548a538c478ab27c2dc26cb514e10223c689761524f9090b30f65791a13e2d4598ab14e6aa221ee0be4b8cd04326c6991d14a1363f84b94e0493dc8681a98217caf0a715e8788688f27c19425d0d11e3fccb0a71666a8248e51da3dc2f9760ca03223c792dc99)
(br 135
(k 8 20 0x23c5b0c629c971321c65386790d28c33c9f32c16c474cb20229c76906146498488d10e14748c8659c63b4c305b45423c698608a338c5b88e99609938ccf12e4d8771521e4e31263146888b9de29c848ff2ac1a66a8c71563fcbb08f0a9444428df1763545a8b736c3bc27ccb1aa2ac8c9f20b73dc3dcd7106424478a70f732c2a455a020f22a4ff0cb3e48b0ef0712a426d191763445789f0ef196558478ab20a355010ab1462bce30993750b0a316a2ec6d8519563b45b8a718683832c91073a166886910b0d232cc10e31e423c6599212226c6a90b36c2bc499b21aa37cc31f22ec839662162444049f09f216548b51b62bc2dc1b48f20a434518f90c341c9b0c91b63442d89b22a4b88b8910f22bcb309713e1965b8b315e4588389914632c478c71ea3b4bb40c2ec488930812dc7f87f9662d424c5d9560cf1ba4c94e1361f24f8a70e32ac2d4b345c4445b8ab2a4fb)
(br 139
(k 9 21 0x3e46098634c2144c8f61de4d88f0a73545b88b15614e3dc27c610f715c2a4751be14e768930f720a5d84c9fe6585d8728df32c458d71363bc55a2221a3bc658f714e3445d919156518668f72cc4788339c498d308f30c4289904b1a4176488ee23218a6f8853942ec7b8d920223c828c11ec2bc5591a1ee5b83d83da0223c6f8e515608423c5591a3fc768ef4442444c8b3354db05b8a714a6d89f19634c518ab41c22c22c8510e116528f711a0f22143f9320ef2a49b0cb0c21d4419461162ac7a8e51ee41c598d122a4f9c614a23c32c8711925c2947f8d52dc26d1d0972d42444d8b52cc32ca315e2221c22444b8e712c9f0830f51fc4f9011ba1bc578599ee3b4479761462dc4f8428e20cc618cb0e311a809162322dc5a8689462bc598578ae16e174808ea1ee5d8f68185b84c94e11e24cb52063645988194a1822345b85591e3dc278e72ec176488371151b4338f70e64f9f61be11e5488a8e216a428549322ec26c3bca51762acc10428973045a9661566a87c8ab166295070f90ba156434479da38c434718e226ca30f91de166518712bd0b)
(br 133
(k 8 20 0xd12cc671ca34d0715223c1e5150a53641c6528c91528e870a1211d32c7b1011ee2a45985a8af1ac2bccd3042a4428a520e27d1908511e1ee8397602a8e12d4ab0ab13e23ca912e2bcdf0a510e26c48835cd3136344af0912ac498548ab0f724c8389b0e640cb50479224f85a90312e244b3047a063448d0af38c3ecbb4440927a8cd06b39c39cd90593dc39c4b1f237c1c42f9221ea39c9f1da0be71855919166474338f73bc2cce50cb2eca304d9110ef2bc8a8819191de5289215e6688093e0f227ce310114a7c8468492cc124659764c8518ab0ff264d5)
(k 9 23 0x8090d20a21a6d8454d313223a658659461a63986596e24c26c869b621a3284d8cb1b6638bb0992cc6a9ee1a636ced11d1367798e2dc6f88aa0a364708d109914a24d0909b09f294f90c723a2b8538990bb294810db20a37c730a916e2651908113e8885a8a70030f65491922a1864d81eca92650d0f923c2ec5a95614e6a8474df1763044889b116599f60e70e714a7c8489ee1ee70851a3a265151961f62a44f8f723a26470a1a22a3dd110f722a8288a9da1f62dc33cdf1ce28c3ed111aa8c8889de718718fb14e25c468559221f636c990ab1a236c80860a3261848854956518608fb1ae344bb0a51462eccb0609f6264b307524c28cd50474e322a6e8fb0b72fc2a4a70b735c3eccb0a53442947da322cc8b3fc23a4c8444af17623a479521be6186188f29436c888c31de4b8304db20a3e44c8df186444870993543544648e9862d4a30658db2643e4a50c31222ec971167f85190d119264294df1da2cc4344c82586b28c769ba1528a8bb1153142ecd508f23a26c59a0273832ca50e323c5f88b1222bc1bc9b1de1c61822b89b1761fc9911d12e628728f71825996e0f625c39d1519e1ee1de67a222324745b9f23b47087085b93632ca507909b15e4c96611e5d93e81828c9914e0f65a8b30e316a23a698ef26c3dcbb0e51761c65a88694e2dcdb0911c24245d93e12229c2148a89f1765285d8b524cfb0b31a63147689f0f216a648911f2404719960c328c4b89f1da07927c6d8ed29426c4f8910f225cb740c0c27d8d32ad07)))))))))))
(br 56
(br 72
(br 98
(k 7 21 0x533ac6a8e715e16e2bd0b10d3cc27c7f0cf3b42bc70a060f72bd051152a48788594a21a43c768f320a6184f8af0af1fc7690513a2951b09d1522bcd70839c227c5286f19e8888b8788d527c678690d71ee294c305f11a13d0b0f139c87a2608e0dc2b87710e39c4047395e16615c4791544c384b71ee41c46c7190d11e27cc921e20e404898fe0e654a3a0752bc5d88894a7f84789308728c6789d0ed2ecf5)
(br 101
(k 7 17 0x4740e8e30b34050123a38c21d1911913a1528086a618294c320221c4d0a910e6e8439ea07e2a4f307a96a28c529071521da4d99e10e0ee1f89318e3cd0d0a91764646f11d1864f84f85a8f50fc438d518621e7c8808de12637c6189f474ab07f1071567188e88613e294bb0c33b4464cf09d3dcff09d11d28c4c8ed19e1fe5d8791922a4e70a30862a44f8390ea3dc4e82a9262ed17)
(k 9 19 0xb711d27c5d85296a1c651861a0a1f61dc7191b13a5785b9de11327c5d8a315e1e277a2e13231c8d89314a4345a86893a2a4559ae4f8bb1562bc8d86b22641c828fb1ea3bcff11316a294639050d12bc518a91566e9110dd2022ec318828f323a208888d70b74148e90d1fe33ce322e0ab1c61387b13a33c5d8b71c28c82644e90135c3750d1dc21a718d71522dc778e141c2bc618a310d2dc7f9a21c6294fb20cd120e35c4345709a1ae42c750dd44c374788e11fc35c8693a1e228c8ca2a2ec1ba459110f636cf703d0dd20c35c5b23a1ae378ab4041a2528a91567a84f8b71462a4578d70a93d428c5491d20c23287956718678e313a16a374bb1012bc6c9f64786d8af156156778579262ec15cc70a320e2646a9ce1c64f84f9f61f242c738e135c3848285d1ae2ec8791d19a28cb70ed126274898559c61ce5d90b1f61f24f87c9ee618879191ee46c7d85196e35ccf26c4643b5011c236c758fb22e23c45caf1132024f8e311b04f3f42d50135c0fc2b89f1d645cdf0833bc1dc8588707927c1dcdb11e8684684799223a1e4d31f620cb70d71be2dc8c89f1c65596636cd94747f8994643947f8d145c738f31520ea0f7274a51b2334729f20761cc478c70fe38ce10751f22950b0e11a2474d50e31f21f63a87c9de3446685994a20e5a8d53c4214598a51462d4548e1216134fd1190db1ca678d913a42c394ef1c63ec6aa221ee4646d87f1e60f28e91721633c3942fa221132ac4c9c66e85b8931362745a8859461c654845956384f502c93e0ea558838ab1ae5287a8753cc1d4a31170a50d42c9fa0f946cd50832d4444478269fa28cb30b50ba334fb404bf)))
(br 76
(k 9 22 0x4750f26c26c8b20a1160c91709b1166b8458461ae7f8168790ff4745d85f91722c7390e1ae39c7311317c4744748b2bc0b44388e91617c43ce31f639cc3078916274578a91462d45d9154642063f48b1be2ec67857a2a07433cb520e11d22c3d86623a3750f0bb22a2025a8be1ae7188223a35cf910b1f221c718f71192166b9030db3ac8a88588b4740de7b8a720e7987c85f3bc3242f9ce19e39c3987c8cf26c33c871e62bc8a90b0f73ad0f05a9ae8b822ca90459524090d18e1ee3bca706d28c7c85786f2cd131544744791910e22e4f89b0e61865884990f14620c9d05f20a204b509b2ecf507b11635c578879fe1ea364808be22a5d91d0af16a17cdd08d1167c8859031fe1fe5a96609642c738cf11d3fc454db21a3d4eb09d16a3fc274f53b438c2fa0e3487c85789d34421e548b51467a8879ba0ce28c0e8af0b6808688660a34748b9c616a1e44e8af1be2f85a8a93a42cc628cb2ec1543982f8b622a518b51768c94a23a20c2c49b0ee4344787d8ef1d65385290d1fe4541a8f308a4147a9a214a20c1bcd113623c5390d18e8886891941c222068b11a21f26f8f11760873d4a306f0f24545a8f31062ed0d32c2a41e4a513a2bc4d8bb11a13a728451aa3d45a9d2668294a90e61e423a7f9131ea518474812022949d04e9ea2951509b2ec20c4d88f2264348a96a14a578628e91b23bc4798e13a3fc478c7334b7)
(br 82
(k 9 23 0xfb0f943c8696a2bc308f944c385150df0fb3e51d07930c2ccbb0830f224c619a61d222670a2e18a3dc1ee3c9f21841e4ed08f454678bb46c10a2d44f9d22747088310d23cf30790cd3e4398399e62d48984d9462ed190e90e91243c91d04e8f27ca220e73844d8d719e1a4769d604e1fc828530d21c28ca1612613a2145d8933a48a8299461d2718598c21a4232399f244d010f908511d20c35d1746445cdd11e21e628ff05da3a45ce908b9d23e4f52161264544289f13a26c47a220ee26c4791d0f221d0d0ab12626c3f8874141263288515621c5aa02548709191f63a4738c31011d22f82498e11945c8291d1ee37c7f8e92a445c7d8e14448108f0ce2ec4148513e3bc1ca8d88f2263aca70cb1e42ec7b0a71fc2143f9c61e63d48288c94e4084983d91e6b8558cb1462ec698eb21c29c7a91720a3e4698cb1fa274708bb1053b43f4479de13a28ce320c20c4f8879da16e7c88c99a3942ac671764d9820fd4642bc3d915166478e310126c26cf508f11c4047c9f61ba26d0d08aa321a45994e0f22363e4859261a430ca3101274c50f518214c718bb0fe13a8e83ca321a4e93c42bc2363986d3047884189f0b64284091b18a464a30e119a1247f91d1d64e86986d0921f214ca3454214368612326b87586ba3637c7f8f720e47434d151fc1a4438811461fc33c832d4444538af04520c4d84d9f631428c8743c0e64789f10a2d45388d8eb1fc499e66888d84d8871fe20c7d8a60a62285794e152378d103793629c690a72d41a5170610673c45a9de12618e438af14682854854a1e28c5a9561e23e4828f70eb3fc1946ea1620a798fe13624c429fa03928d190a314e2023bc8313e1de2a49b0fb0de29c8f3043145588321a3741fc9f37cc9)
(br 60
(k 9 25 0x344748b31063541690a3945a98641438c538bf1663a43ac2d2bc3a4168c335c3c4168169ae1b8168d71d62f86182d1d23540c8af1ca3e4688f71cc3942acef19641c7b8e920614e7d8169d605a6890b21c0b46889f3fc23c6584184b4640b4eb1d235c2d45f1a23fd1306b85a4142345f0a91cc0b4874341265884995210e5387496a15629c29c851624787d8bf1963bc858a711e11e7493a15624c4ea1a16a1e23a49d0e32ac29cb1234274304a711a2dc5a9a26688d90f0a32bc3bd170e61b22c4d70b144c858f71fe41c7d98a10618627c851161864785f0a91cc23c7d89d2bc21e5585395e41c8691a152438558a915e6b84f89d3fc23427c9d15285829c5991a14e4e88b45c2cc578ff10621d1305f1191b4428c720e3042fc6f0a933cb510420c20ca90822348b88f37421a478a308f1ce2ac4188b1e642c6a96a21e498eb0a710f23c868eb12644c5190a2163e4888731ce3ac5793e1462a4f70b110e214629153fc1624788341c092438931fe35c27c4395228d1b0ff15e146498cd0bf1625586289311e232418dd2a51715420c41c9f04393e2ac418cd21e5a85890a1562cc5191a1ee43c538cb10f2fc6b8454b53bc29c518b144c2bcff09f2dc8391e13e04b1246691e18a378eb06f21473837a2e4e9c222223c43c8b0a945c688bf0f60b12ac831761165388393e13e5a84594607a35c9d08b9562d45388c8932c428cc91a2469ea0df22e58873916156478ff14627c27c3fc8b2a42a453a1e1ee22e5584594627c5391a08b27c518a72d43ec468b51c619a3996e13e2c4668b716a315070688d643420cc510f23c748a71661ce778b72751d)
(br 139
(k 9 22 0x8b10e3a8af0a71165596a15629c930bb23a5182ad131fe3d421c4591527c1cc9305390e24ce11ae14e24c3f8cf3341a2518ab13e1f26e8d72bcb10811ae44c2acb50b128c46c878e6236578409fe1468191e22623c598bb16a11e34cab1f615e83857a3216638c798e114653851a1a19a1cc478b1404324478af2dc334898ff0bf16629caf22c29c15ca33442bc898eb1c215e8591d19e498dd08b0d21be7585f0e31cc20c5995e0d26c8cf1de4f90a1163a427c5798a28c1d4458bf13e438538f524c1ea499de0833d4539c613e22c519963740be3fc349131927a87f8e62bc8788723c1bc3a48f0b62ac698cb126668478af15641c698c7196216498bf35ca910510629c478b30d232c5f84f8f11070f45f23a0aa17cf50f10be2cc7d86e20a2acd70ff09f17c29ceb20a35c650658fb3fc6b8bb2168c8688eb1062fc8e8f52325a86b8b50fb3d47586b9060b21a4a70fb2cc46c8f0e92dc15c409fe3981bcb314627c28c7b16a708628e923229c5a89f20e2dcaf2742d45b9a622c3990b10638c8e93a0da538b10c714e3bc304cb17e314a30b510a2bc6b8731c65984788d93a0be7186098e2cc9309313a28c7c8d91ec1065189313e678578b310327d070ef0932041647c9ae19a6c8518b51a459a2a16e1e23a4a716635c7d85193e758478b31c22c4274d714e10a2d48a93e868478c5073274578a70c52ccbb0bb3742222b8f31a610a2748a9c617e5982f94e11b3a46c92616634c719621c629cbb2ac8d)
(br 141
(k 9 20 0x8f0fe11e5782c8691561823449f1d213e6c8579f208a5984d85f93e2ac8b2142d42d4e91923448c84fa2a5382294611e2325387390726c26c7b1f228c7f84748b14623c7c8b320e26c5d95605123c5589b3cc28c579b619a29ccf2c41ce1ca23ca70ac5b8398af3ec0acb10ef2140ac7790f1164d8478419366384d88f1de37c26c871fe8a86890f28c3bc598a3384814448e8f317613e5790516a2c47c8b304542c13e718bb0ae1ac589360ea3645882f0ae2ecab11d11926c7c89f1a22cc5596e16a28cdb0a31622d45982d0d227ccf0f337c8d0690a71664750521e3c48c8638e926c28c428c73fc29c8c8c30fe0ba4349b1162323e4511191192c46d8ca14e8288e8d723c2b0bb19e38c5386b0a735c7a9f61f64642c88b1f221e808e614e2fc7d89b11e3448388d2324546d8f123a6686b8b313e11a3c4c50671363b83386f18a3bc8f384304b72740e64e84e9c61865188508b21c8388893e1168587a88b02b21c8e91318e2bc8a94e3743d421ced14e1bc8f08b0a743c7b8ef1c64d84f90f13a3a44588308f314ff11d14e21c29c8f10d22c475011da10e22d0b09d3fc22d1135c0c24589b1ca274518fd0b622a3699a5483aca710f1dc30cc708514e2bc548b12167b8539be0c93dc9f0e1136778598b11762a4578428af27d070a91623247790e1ee43c30c5519a4342fcf50af3842a5190e621cdb08a9363144588394e37c599561c23248390f0c72045489d2dc26c668779522044e8c533c93)
(br 137
(k 8 17 0x8b0ea0b24d83a90d23c7a84d851a3a3ac6386696e0b724caf0cf3f44750311d15e1f25b8fb45433cb50b315e2d48f0a30b61843a48095e3441b23a4eb1664594e4683f8a709a364429560610d616a4591a2bc7b8e51d64f87c8cf0851268287c97e2d42fc53a320aa6e8e70a316a16c579032ac182124850af16c3f91e15e20c42c8d34c41c5a93e0c22d4838d519a4d9621aa156459b62ac8790118e4d89311d1f231c9f1da0ab26c6789f38c8583789b21e2bc458b523c1a43791d1564450d08691621a4989b1aa8283149f1ee4448e85512639424c8b3c422a4790d18a35c4084f90a28cff08b1260de43ca717e32c478dd3d4a9)
(br 135
(k 8 23 0x214408871aa31c31caf08f1165585593615e14e24d0b19e39c28c5398641424cd71163d44d86f8a712622c4d9561467f96210e26c26c49a1a1262bcab0a31fc6e8559c60f13e4608cf22c38c868ab20e1b48f08e8c122c418f92226a86b88f3fca92ac2f89b15e15c768479c214e3782f92636c2ac1fa2a18626ccf0c31566b87d8933d42bc2b90d3cc204418f339c29c4d96e2328583ec8f08e1dc828d71067f88a85121a24d1d0fb1362043f87d91e24c5d8db16e8382f8931da1647c8bb2167593a16a29c09c2b8b52ac444c319212626c3f0a3072204e709b156204649f61d63048289b1263e46f0b5176274558b109b0de474af06c9562c4270a339cdb09313a29c6a8e342c2bc4d8830721bc5390e1923ac8596e1064444788888f23a4e8b70d942cff0c93748d)
(br 133
(k 8 18 0x2cc850772bc3849f09d1ec538384b521c6b85f8519fe2cc6b9161c21dc438b516e35c464a713e468588b71662043d8af1f2464458d214627417c8b2a413a27c578b53846b8ff0d229c5491e1d618e17c5b1f63849b0b10a32745487b08f1622a4538d722cf509d1ea3ac7787d91a0d73ec208b61d21ae6991911c3ad050f71ea788c90f52fc930d31946b9261265f84f91a37422c9b16a13a238478d20d25384e9d213e648408c91d27384988110a3a4a308b08a23c8a85b2a42d4578cd102214539f62dd1d)
(k 9 22 0x2acfd1b63ac6e85a95616a8a9de27c3347599e20a444f11152dc4541ad1d11e3c48c9ce1a628c6188e9112a46a9ea10e24c4f9151d62ac678759ce6f8519f223a7186d87595629c588b70eb39c4e8a918a38d0d08323a26c428d509d38c3551903f881274ab14e2223e48290122c4548c8cb17e38c8893e1624986a8e318e468588a91f24046a91e202464739e20749ae37c26cef2a50d3cc2cc7985791e11621a23cf32a436c8708b33c1ea5494610a26cc31190d70494742b19a44463915274414888f323a30c4d91538c2a44e9d61a61bc5f92616a1527593e1e63acb73dc2ac2c45591e2cc24ca70af0ea33c7b93e26c46430c7991e4e84e8af1568285789d1768884f96e7d82c4a31f616a1624193e13e0d6458851de4346b9520ee06d3cc830e3214658eb0cb232315111663ec9d0158b316e4646393a3847d90211d10628c5993a468558af1a636c458d118a2fc6b91d1f61624f90e08111a7984589f17e3bca90853ec274db232479fe15e17e2bc7396229c2c49f08314629ca909f1fc2348111916e39c8a8751022bc27c5590a16a548598ab15e30c689153fc8f07382b14641457a3a2d42f87c87b82b474558a708f33c344e71068c8538a323235c5786d0d11fc2aca945414e3bc749c213e2f8f744435c7a8cd15e474b727419239c474c315e3dc2b08a14e8a9111191fc2bcd71a62dc8b0b511a4447f8850af2048a90521d0311d0fb23c2a4831661fc2c4478fb1b63ac818ff21c5b8588ea2048c83ac9f10e538588a71522ac828b32d42a42c4f321a3ac408bb0ab214678e716e36c718fb26c0de408a70fe14e558738ee0a926c7b0630de7f8828f123a464830c31f63cc6d91e0ae36c9306ca321fc8a8b515e4f88096e4e8718eb16636c49868a063642bc6c9e63748d0a90852743784289d1f65584d9061ec4385487993a3ec43902152498248579521845d9621561848d44507))))))))))
(br 50
(br 76
(br 82
(k 7 17 0xb745c498b71da5f84199e106738c30590eb12d0b0519fa4242588323a8985185919242c57a0a1a23c428cdd1f6338868c92323b4789b61be2266584735c4747387b2ec2bc7787891e3fc84a021e220c648fd16a4045d9d20bf20c6284b9962ecf3)
(k 9 26 0x14e8c8d11a639c6590d1f63c475825ceb0418be6b8321e632c20c191de12e758b508e0cc2d86f1a63247d8e61d68980c91721c2364f9360e636c78812cff3ac1e44590e2267d88993612e7984d9ce10e8587fa3216842c5389b23641c7785a57817c4585a0be418d31de4048998627c4b8b62d4748f30ff20c7e8618d13ec375130c34043ccbf0599fe37cc90c334c30ce71134145d8618b521c41c8993608b25c248c71fa4047c8ef1fe4448b9132322a46f8d51da41cd70d11ae3a46e88190b2cc4d8ed1fe578821fa3546790510521c1e4d10d524c464af0d11067385393e3cc23c4f8bf19e4d83c8e920a7584f8c3226324798bb43421a248d51ce3cc828588be38c4d8e936c0f2688bf1d214e88a161a220c7289b13e35c74a2e21a28c398eb13633c4f8f331426c538d108d35c478439063ad011541061989b0f312c25cb70b746437c6309b1bc33c410d71363d8930f327c4144b8dd09646478a161920924d88116e738248869163e51704599e39c648932222d416c5a96e2167789f08b45c870492bc2bc3184089615e759fe8e88c85d1a2314748839063748091b0de13a22c548dd35c1bd1d0c31cc174258c31ee39c678f31b64d88096e10b2eced0ef18616e6d8f30df39c2788e8b7202679d609b4042f89f19e374378b71e6474af06f0e61e4418809e20be589fe3486e8209054443990d0d22bc3dcf103d8dd22d190f32326084590220a5d88c9620d23fc578d7186808458bb1de37c5791d17e74a1209717640c5f0ee20c1522fa320aa6983f45f2341822f85a1820da5d8fd21c21cbf08f1664448c8408be5a8518b505a394124870be64817cbb1468282d44b8be6e8438b31063eceb0588b3124f106305f1ec6d8b70bb21c468bf1063485a9361ee0be4b8df1d634c46ca330c0f624c49232092208e9424f5))
(br 82
(k 9 20 0xb61067189310f22e458808f61ae5d88b9361862ec459fe136598718cf09d1c66f8d711739c39cd323a2dc7f9964747490111e878e71ea1027f87ea1a10621c3da0a10e23c49a0e3b4db11d08120224cfd21e30c204458933a4204670f61268387f9467585b8db1d6778418114a923c7589f09d1d61ec559191b24b8464cb0a2344889160f620c479b6152474931767982043b8d11764b8a707b27c344930932cc1248711e13a4d9f616e274518830f21c6344658b314e4585190210d21c4588126c15c45c9d1da1363f8868d629c5d92e8183147b1020ce3b88190e1025984088f28c17c438fe3240db2a48f10321c648e32741d25991118e458548a31921dc5f8611664988288110e53a161011ec2fc4189b166518518533a41e428c9313e26d0708594636c7d8e10c1152698359160a23f91e10622c2fc7f0ee23cf308b152384cb0f11761fc2ec8b37c28c808808f641c6109d06122c499a210e1522cc629162fc3d88308b23c7d84593688a261e218641841a0a4443748c93613a2dc678a923c104444e91068b8419a20d122c3587709f20c5d9e614627c4389b4043b43a87f0d60e92a4358b727435cbb1ec1ae4187691e19a4d8bb2325584788719a8587d87e8d91e46490b1a25384187721615e5183b8a323c1e4a736d1b)
(br 64
(k 9 20 0x136739051c6136474539ee1ee8884b8a911a26c499d61c65b8478f31ce26cdb0b71ce136799ae1ce3ac799be11a23c498a71b611e5b8c319e7d85489710629c2a48f166464588933fc22c29c518cb18a5486f92e21c4da062120ea8885aa3a3dc7f9de11e14e5a8e10a73fc6d9050db28c739190a74742bc4796e14e4448d11926d070870b325c37c578ff24c1043490923c21c519560be468558b722d0b0b11461fe4787d9564142c4b30a315e4147f84996e2c48d11d19628c28cdb1ce33ca90db1c62dc6793611a474479e68785f85f95617e23ca908b1da39c9b08c9522ec23ca316e2d4a704789b2a4dd0b735c28c498f11f668826c4595229cc50b108b24c5b89b156598424b13cd13083136478d51072a44447b314214bf09b11e29cfd0b135c43c1d48f0a926c6b8834342a48c9e6097314df11910e26c538ed1092c47099616236420cc12cc32c5388e9522d43ccab32443c4d8930ea6e8598b11aa41c538df08b2a4f50b511e1924288d21e18617c7987525c819a2136216588819661be5784790621ce90b115680a2e11e20c23caf08f3347b9051d211e1667091a1012ac798c322245c5395215220cb10af1b2324808cf1562cc458e921c1e44188f1563cc5994614e4644648f18a176418628b12a4748859664b82ac2b11610e878158de2dc6785b8f610e618f326d1b)
(br 70
(k 9 25 0x19636c26c679ee0db23c4d9053cc3ec79a221b63cc9313e2ac38cb70fb1e6618798379f6434e70db1ce33c799d61c6474ef10523a11e3a4fb11d4443dc6f9ba08e184618fd3c41147d8633ac1e23b88b1823ac479e623a6488e9a61628c9fe222162538831362ac474539b60b129c628e93fd0309d2020ee8c84051d2c4558b308f3742ccef0cb2dc2a44994e1ba2dc588c51de2ac538b335d0b0dd1ae1ce538cb1b28382aca320e3f47c8f10a3166748511c60b234475897232708d90610ab365030a71463e4598ab1268586d883216608378ff10336c858d213a40c7a90b0d27987d86914664a2e1dc4d88f1be474db0db21c36c47a162cc2c4548b31ea4643199627c19c4d8ef30c7382a4cb0be798549ba1462a44f83ba022acff0b30cb2c4818809521382285891e41c3b8658ff31c114ef11117c59872206144548338c21a4830610da1526e8970e92cc2ccf90df364838f324c23c6a90308f2a4518de1e61268596e13e232548b314664a1e0d214e5d8b716628c37420cfb21a23ca90a93a41ea206778628fb21a358819d6648f30b31527087f1864146107594e14e548593642dc8c8a91962ccc109313a688518cb21e1ec478879d23cc5f8e717634cb144c144308f71f22ec2bc588510c20f6378579b61b66c84d9d21c65b88a1563a4690b104523cf104788a3d4868e91ba1dca904513627c5999208a25c34c8f1561a4d10c316233c348a90b33fc558c93ec1042a50109f3a4689191362ac2bcb13851b)
(br 78
(k 9 24 0x11314e474d722e42c7d91107d91b2168c8791e636c548b123c29c5590b1262c42ad1d0a71ac798eb08f1dcef11b1f636c758f31521f66b8b11e24449b07b1ae4186c8791623ac308c12cc2a4898e32fc3243b85f9521343c86c8f129c30c6b9c21c24d8898a7136608349662265885f9061ae474418f710b23c599de14e0d22a45891e22c419c68686491d0932a43c8b311721e3347f90b1e660835ca92360f22a5130d2145190339e2424b10cd2dccb07f0f323c3a86090e1363d89313e1e65584287b39c7f8438c142c21c3687b11e304cb0bf0bf1924d8cb45c2143d843a2623c23c4295228ca70b10b1144798410c239c818d920d010588d611922660936232418419521063c8288e121220c3c94e2222c4b31012fcf50bb202174418e71b64745b83b4cf1ce658768831dc1e41e50f1e239c4b8ab1133ecff08312e3ed110b71de2a50508f0cb25d0b08796e2d48886d9f60c22a4830b117c9b0ed09a32c46c8316e2acb30a910b2c4348b70c21f23c88e9925f83d88f0be44c3b47716615241a2e7487d8808f31ae14c478ba1563cc618cf44c3387b1de1524346491d0e63dc3c8613f436c8588b07b184df0310c24648190128c1842c8a90f68882c8368921a470844ca91443c86132c2a4458f906912427c510ab1841a4e146cc51e65f8f11ce43c268ed1fe17c2fc819063041a68591e1de3b87e90d0b1474cb10f08a8d88da2e0e72c4b30610f345c5d8b116640c2c45da361e4fb04347942c8d94e11b20c808a735c2c4559c616a43d130768e610a23ce110e3ac6b9921462cc42ca71162ac46cb51c63140f43a9f616a29d13464d1)
(br 66
(k 9 22 0x39c5b9ce3ed0d1fa4648490522230c1627d9ae13e136318a706628c498b31c630cf709315e3ec5f8cf13e798718f30e13dcdf11917e13e718db1d6344798b31967f8458a31360bb22ca940c46424cfb16e3fc79903166206889de16633c758e315639c6d8549e63ec33c6d90e1528189b41c29c518971fe22c2c48f0d12bc6e8778af3146485188f0d241c7095210e35c771092cd0b0cb05a91e184848d11da434b111640c2c45b8cb2224749710b28c4f9051e626d0f0a911e2ac588ed09f4142c449a161865985489f1468e8459363cd1308f09b1c25b86093e16a2dc790e32c42c45d8b71da5584f96618213e33c7929c27c7488313629c588b32bc22c3f90918642c4d9528d88e8af0be38c8d8bb0a31625f88b0c51da558499520cb212548ef1d63cc748b12363049f0ab1622a47f89f1dc27c16ca312e24c5d9060be22c7182fa323f420d0d13e2ec8094e0f22a4688b122616232c7d90b464868208f11628e82fc734048f11323a2ac3148c96222c5d82fa1646cb31130fb22c8d90119a43c1646126d17)
(k 9 19 0x5908b19228c6c85992e8d84790b12e2881ec9710f22c518d210624c7191313e28c6109f3cc21c46c8340c28c2bc4996637428cd110b32c23c6890e1465f8708c91a23ec6e94e0a71767085ba263cc7493e3c8898ab0833bc838931c632c538a31b41a444cd926c23c628eb1ba2cc932363c84188d91d1ea4247929c8184f88f0f624c7f0d118a29c6d08f05d1e46c9091265583a86891e4b88987513e43c848cd15e1a23746590f30c7f94607925c23ca70ef28c1fc9f1a4384888d92322ac618e726c28c4f8bf1fe798478a321225ce92c420c5387711316a478338c111e5190703ba2e41c479360fe13e418970f11065f87898a1065390d232162304a30f70fe36c9b2023484188f0c629c30ca30479fe4b8bb1cc25c4d88f05f09f125171ee3d82f90716e32c6491321e49842d1b0f632c32cb721a4586788791e11e588359c61c6418bb08b3141ec86a0e29c424788e12327b83487b1132324590745c314348e91861cc4b94611944c589263c84b85b8cb22c32c791c61165386790711725c7b07b11629ca30a724c0f646474a2e41c498ab1e64d85f86293e2bc831d4a9)))))))
(br 98
(br 70
(br 131
(k 7 15 0x6d8f34547994e1e64f8f916e2ac2cc41459a1e29ce70bb122384559fe1fe1dd1b0cb1ba2045b85983a936648559de1e226c5d8cb1b62aca745c1ac2f89b15e46c4888b9c2808264a709126c3946b1fe2cd1109916629c4884891b26ccf05d94e27445ca315e09a164b30811224da2610a25c308911761e42dc559463650b)
(k 9 22 0x7229d130a740ccf44c648e92067387389619e132738a31aa37839d031863d83dc2cce744c7c90521c19229ce743c11e8985899643c810a7146888678b13ec26c4e91120a40c5d8879463ecdb0db24c39c1851327c1468795613612242467a265b86d8b31063844391109923c5589f1868d85885191e11e578ab13629c46c9f0772dc29ce709b17e41437c6494e39c28c8f44c06a4d8b71b64142891b0da11c758dd1f24741a44091e164374558ee878444b13ecf309304399621433c8e9462643bcb720c20c518ab17c17c658990821de3490915e324274d71d221c7994e16e444eb196404788d71a6488e91153cc35c848f91d2324558fb184244d10511c616e3484d0da1dd1b0d11ee2fc829131764088c8d72649b07889d1761e4a713e1263cc4c8ee7a85b86990a32c3a4eb1761e2518992cc1ec558bb05126c30c578d746c3c4429152067186189b2647a91e10a12e4787b8b319e5183d90232c26c499d21267985988f14e8a9621560f623c8d93a1325b88512211e6c8d30cf11e384759461061bc3b88f2ec26c429626da2e17624440c5d90f22a5391b0a72dc2745917e13a2dc970b726418e348fb1321644893e13a27c6d8fb1562f88d8b70f329c770811922ec46c498a71e44c9660b229c419627f8708559763d42dc4c92e0371d62f93a16e164a30f71e20ce1e49d1b64146f8a31761850f0d216e13a5986b1ba3fc910df0b728c1e5150a32745d9014741cc478470ee474558b30d21851b0a31761224b8599e226c8e88c8e646c7f853a061a2558538d212e244d74242cc558811b628cd3093226264519b212e28c5389b2c50b))
(br 66
(k 9 21 0x17c3a9b64750f23238c36cef1071b6474878e33dc33c2a4539b63bc8ca3614e36cfb12611d46cb70b30db29c5ba061862dd131623e433c4d93e2ac43c478af21a21c4888d93621a1b27e90335c26d011ee0b21ac4da260b213e47a0e0be7d84d9c213a236479f214e20e3585919216e4188f474e71110d71f24184108e09f4745911d1dc8785f0e71be53839cc90692749b11d09d26c53a0e7988d8970832743b85492226446c648bb27c2f824cbf1c64344e9661562cc2fa0e2361be299011b61bc768d123cff08384f9ba2046d8b711d264808fb0b7274770eb2264248e88d84b3244248e926202708324752ac6d87d9012dc9b037976156438eb0bf22a3c8454792bc4249f07933c1b23d9191b62ac5193a5382d8872c417c5b8dd3e41b64d8eb0b240c3acb10eb44c3ac618f211d3ac770bb21a7f84b91324444c8d95e598759090b22fc578599fe44c7085ba3a6f83f83f9ba1b42f86f12e32c4f8f90a913e2ac6d9fe0de7587199e0be4645793a12246c759660d221248848a3239c788e115e6f8b120c25c4f8df14624c558e70a644c2444c9660ee2385914e1e4649de1861e41e48715211b3c49b06922658825919244244d10a32bc26c7fa0247a2e09723c7f8eb0b217c3584b92228c25c9b08f44c21e518aa1363484e9c216e26d090910a225caf09720e5987d8348513c46b8e715e1324b94e09729c898b31c25881d4a713620429d0f1a62222487708f3fc124931920d25b8b34750b)
(br 72
(k 9 26 0x3ac4143b8464c715e2dd1d22279844cd11324244b8b719e3b46fa161e642cfb10b40c4745987713631cdb1031be19e3b87f0df23c4f8af22621c4b9861b63ccd7052a3a1f637d0b08f3cc4c8d504da3a44cb71da16e829ce0be1dc5b84b8832cc2dc8d9ce7785286c8a92324044c8d123c1ce40485a3a46c770b216e2f8ed11141444c858b72364d9ee0ee1241dc7506793a4785f1067f820c6785b92e1d43690216e364d51d61d68682886d1064e83ecb70922fc808831642fc738c91c24447d94a15e3ac4e8a519e15c5f0b71be1ce678f51da21c7589715e1fc4f86f976598678eb14a3d48e98e1926fa323446a8bb236364738c72221fa868e51133dc3947aa160973f4728d713e39d030c91ce798289191ce8091e0921662f8830a326c2ec8f05f16620c1d08f1ea3a8d53c425c23c7923a1642c46191d20c8286787d95e1463689f17e1fc9b4541d42491b0a914a478990a61644d85f3742ec12424c751dc419111aa2642c85f3fc1661463cc2c8ee1045f1a24043a8b722a77a2e0ee1d438cb70258ee444128990b28582487536c27c519e622627c858f31c238c3ccb723c4743a8a51ac2bc528b715273823ce31b632c444bb17e7fa0e13e1464d8b7093132354778fb1468b8769861365f8299b616e1647584c9da3748ea1604d1fc829e60a67f83b8be40c16c14c7912e1ce26cb72265984d91b20216459a2206f23a3a9131e639c1c84516e1ae44c6d1131861bc6906d1e47f89d23d0f)
(br 78
(k 9 22 0x1111061dc25c4c8358c922c14e4c8f62264d846c8e932418c24585f1c61067c87c8920c22a851059324188df07b4447890123254903064a2622e3088b83da1244c378ab2a41fc3b87b1928d84d88f0e320c5109f18639c8886316e4046d9320ee0c24d88311e7988987b0873d484a162e88d9030610d717ca905f1166888d9051112a4308920d11fc4989b106288da0c23cc8981fd131741451b051154e10418770f65490b2260fe68844c871644149936436c2ad1d05710e858838fd1ea40c7b90f1f62cd170830ee8282499e1ca184ff0613cc1ec45c7f10e708438418be788688ab1f62ec859f210320c3f8a71c2738f21aa24c558b719233c888579e63d48683990d10d44c35cf70e536c45cbb30c1843b9111e61ae6784216638c3b9fe1364648683341437c4c8e91ca404798d515c4142ec6b8a51368b8f315e3d8438789ca26c8090f1923cc5784c8d921e2a4d70830ee7f9ce2220a630c9b16619253a1614e3545987738420c2dca708e16435879a2a222529070b71dc59a3a4088084391630c39c7b08b2ac4f84c96e136184cf04d9ce474558c3204136739e21ce474e107b3e44744789b3cc1dc3c47b232236324871322042ad1d0873a42c88f0f107b2a4748c926c29c268728824742ca0220228c4f9668b84085b94e2cc4c88f3fc69)
(br 82
(k 8 21 0x2261842091b04d0be092479090d620ca91130fe3644f82d86f1564582dc5120c6908310e3e44b8d90d22c828861384831264447c9010e73c438cd904211e188ff09210429c548c20771846d8f33841b4548d92062c8308f120222c691d44241447506d2362483105490b1b45d0c91044247e8d20d21442a85d2221d4849b2164709d204129c8e8b308e116358308b222e3c48308b3cc20ce71e41b43a88b22a1644b8a30510d28483f84915e22c4b8a336429c6134430c2487b16e22c20ce703f1964d85482f99e478838748f632c5b8df1766d8338793fc2a4f32040fe6188787717e4443da2e2dc17cdb0bf0fe79854a1623a2fc879fa1763cc6f0810f73648f1012221e4ef08094637ccf06b2027f84145d3441ec3f88f19e1a43987945499)
(k 9 19 0x16e14e5584d91616426c34cab23c23caf0538af13637d1720c22c5d8cf2163bc5785594e26cb310f20e3848b83b8ea42c6884d89a4b84b8124970a322c23c5398e11657a2e16629c4d88f43c25c369ae0d629c479be14625c4d9ee10225c9b0d32bc458a345c4f8ab117102618728fd39c7985389b0de7b84b88f36c7f8ea0f223c349de13e10e4b89b09b205072c41748b8478808f63483c9fa0d26a8619131ea5187c9d20d22c4df0933cc1bcf70478d224cff07907928c4f89b0c28391108f12e2e82d1be0d507174c310e434809131347a8af45c7f847a1e12e778f72050f0a61643584d91e37c738878e31ce3b8758f5124424578eb1862f84d90911e25d0708f13e25c499ae0ee7f88d8e60f11dc809de368458308b12022ac691fe444134459028e8858768d533c888db0cf3cc7587b1f237c1dc4183b9561ec2c85f19e136758a70971246aa2e12e474e708b3dc26c3f88741c752a41fc3c88111e14e1642049b0ee1627383491e8784f8a73cc204db10f1e642c7383d3dc43c2a43c85f0c25388123a2cc839fe1b21e47296e07d8de19c310811fa3b8610df4341fc9b14607f1843b8598871e420c5f1144244184d9022cc3c8d70614744648f15421c104848831c623cc30cf35c2a8f508498e4d87f9662e8588c30b129c478518c71a64d88705b10642c43a023fc598809ea3446945c99))))))
(br 44
(br 122
(k 9 17 0x2d4bf156212528658a32742945589d12e7f89f16217e3250507513a234488b1344274d71ac8b88e89109113a468ab09128c4f84993213a3c48089f1924747310b1d4264871170ea20428c8d1ec2ac4f87310e5896623a0f6558d509d132244b70ab0b527c468f71462744b9a21d21244e83d8ba0913fca30911a23c451932354bf09110b23a5484894a10e8b8b709916e4e9960b50e64c87893a196488b72cc27430d051663cc839623b81cc5188a8fe45c9916231c408528f21624b84c8b1126548548da1524684748c99638c3591b0792323c42b0588be4c831cb1174474cf0ff28c2c4db274830a91462641ccb50b7244234690910e32350f11321e444859821322c45d0b716a244548f7093234798c31b425c518ea0be1624691323616217cb50dd0be4885a8ed152398879863c8608678b63dc3dc7306219e728a32948f10722e1221fcb51173bc1b46103f96a34903117204898309030f71a44094a22e588698ea1072043783f14620e528930e336c20c7890512e888828b52dc9d0913ec9b)
(br 116
(k 9 22 0xea1be44c5492640c85824c3d8771d4970fe1521d48591e19642c7d91323643825ca70d62a48d89f1a212625c7711e13e5a87f1e412e27c752c40ea5389714a17c5986b10f23c810970a921c5885892643c4f8418a92d4610b108125c5288f1a42d42a4728b118e28c408ea1028d86926c4348c89b1563ec4646fa120d61dc59a1612e295130ff18e27c858ef1c23251d0598a91d4db0a510e2cd110598832950f11d33c29c438a912e27c38c9322214a4189b46c2cc5385988324c2cc870a31dc33c33c5f1664049b0932a51721442c434678b72164d84d90936c4246b9ce0d6768859fe1028284387f45c404828e31be3b44389f10f23628ce70ef2326784d9b61f28b9061fa17e1aca9102232478478c942c3242ad190de3e47f0751b64d8788ab1621acef47426c8085506b2a477886a1615e2f85291923c5ba2216a2bc6d8eb0ff11e8187e8f220c42c852cc9d2fc478d920e29c7b81dca914e8589b08c90d2024789b1ba3aca30f324c42cb3073a167187c90b2222168c84e9b627c73a061c6678538b33fc3fcfb0598ab23c5186f0ab1462f8558db1dd0f059a0e42c8e98613a17c42c7704ea165982d9c617e818fb1268b8404b515237416c9d1961ac1bca70b521e59a261260d47291d1c21d46d8b52c48d0d119a3f416c9d1b60fe1fe20c732c427439a220a22c4189d60e60c4430f90ee26c4ea360e62c4ed11142416c810588fe3342748109b35c2cd110b133c2c4ed1841065aa0221e2dca90e30b1474274cd3c499)
(br 128
(k 9 27 0x14e528a30a926c3243b4a91f23c46c8d11c23fc8f1261525a83990f1a631c7591320c15e3a86d2c41d4610d110e45c20c9316629c3e49b07514e1748f16e0ea798e70478ea8593a1de17c4985b90616a2bc369ba13a2d4b30af0de24c419361461d63d9a214e20cd704922a3c43fc5b23c9936c6388715e24c848d720e1c25284d9563e44f8729ce33c21c478f945423cf307742c29471a3a1c20be4183d0de2a82f82a90614a3b9fe1060ee20ca51ca26d170ef1661662a90b1520924da0a1823cc838d110726c5996a23645c8e89b11b1dc249aa488438a522e18c5f8d720a3b47784d8573cc3bc4b0af10e3d8778ed216106528d909b3249f06c97e3bc9308796a20c478e12dc23c518438bf2cc2fc9b08f29c434ef11d19a4242fd1310e5784196e6d84d8b723a20c4f90f09b16a5988e91323ce7065a3a1325391122e23a4d87d86320c4799e1062cc4f8fb10e3843447d8a923c294549ae14a2cc3b49f20a28c6b8ee7f90a16a1062d4a5226136578578ee32c2dc5795622e22e4d8de07b132578cb1568e8578ab3bc45c5a8ab22620cb309107728c578ab13287842ca320644c5790f23c2ac599ba13a24c5286b11e31cff0519a226c7688596a5888e89b0a27b90210a34c7b88385b06a1362186d2741064c87b16e5a84d8f70ee43c419221ee34c3595211e274868ff1561ca538f128c1bc3d90f20e3e45584099e27c5b8e72bc2c4518a911e29cdd0af1462ac5b8a73ac8d)
(br 110
(k 8 17 0x4f8fe29c4186091e1845195211e5291108f0d90d68d902115204870870b328c2e8611561a48c897102588438a30872942945a90b2261e48f10714627c848fe3a8588588f21843a8a524c1dc2945591e22216a4797e15e5985b9261668b8831461561a28b93e22e23c708f12a4850d91e24443c4a715628c184a90a923a2ac599c21e628cb123445c3990b10e4741742694e10a2c4b31192224684184296629cd10b516640820cf11823948f0851a25293217e19e3648f0a51ac8288a88799e3b4830770ab15e2d48f14a3b42c48320a7185f89210621c6f90b0d623c5f08f12620c848ab35c1564186b1522943848f32c91)
(br 104
(k 9 18 0x4f84f9620af2048f10e10621c2ac8f1a63a83a8f71b23ec768ff0751da2c4269024b84b89f1a44d82c4971b427c25c4796a2cc418cb09b11e46c4389729c38c839464287587194e2cc4f89b15615638c7929c478519963642acef1368588591d09f45cf30b316a7d8558a340c25c53a2621e16a558970ab16a519624688c9071c610e8e8789091f23b88c8cb1d63c47c91d1ae4d90d09723c1d65a88d13634c79871a36214830f121a2225583c9d635c8d8db29c354558c10ba00a4d87f8d644442a2615620c20c8a90e17c3b84b91e3cc6b9de4e81548782a8853c42150d1fa158e31f210a20c450b14141247c89d354166658ef1368a8579f62dc990610b711e3f88321a0c28b81d89b3641ee5b8659362fc8e88f1062185a93a1061365b8ab3bc18445c308cf0fe8589d17c20c798858be30c738429da3588e845c9b0ee5b83b91d2328a8f70ef20a2a84196a2688e84196a7f9220d940c214368ae1b28b83b89b33c21c408bf18426c478771c2868268c1077364309da1e639c2b8471a63dc4d8f907738c7793a13a13a8a88c9ee2d48d8fb05f304848e11d438c798e129ca5)
(br 134
(k 8 20 0x16a718ed20a364589151ac32d0b22e0ab4142648593e2bc32c870a924c2ac4f8cb1268e8ee0a317e6784888b8b5274444a31192c4e31113b42ac588ed13e2946b0cf09d3b4430ed0af16a45c8e9c635c9309f15628c4c8b11ae8a90621d1d15641c738fb1de1cc1cc410a91de2a8398be0c321c6907b9964882443991513a6191338c13e2d4519c62a45f9fe1192c4548ab35c454559c21522d47694a478528690cb274468850ed2444c87e9522c48284f8cf081122779aa0921623a9e21222143487e85f264768f909d15e6497e1220ea3b47890a2bc589f611a16e4e87538c1d4468e3162294e126c41c7e88511b1d40ac9d1b238422e4285f93a3c84e8853045584296a2260b47e8830fb424558e12041e44396215630c648872263848f0df1c2528888fd2122ac828f1234a7)
(k 9 23 0x152274134991c63b423cd91661526d8528b314e3244ca1611e7c85390b11d10e23ccb07741c29c8308f36c38cfb09909f2d45486594e10632c8a94a0b64e9ae6085a83588f22a2cca511a14a4987d93e29ce109307732c1e44c8e129c29c8304e8a346c7988d23c264b309910a2a4fb06c94e28c7b0a711a2a4db3c425c3648d06b274274429ae23c5984796a1467184288d29c2fca52ac1348a8134c10c42086a8ab1da264a92221526c8888859b21045493a0b6454208c71a628ca50d9152056208f91d42648d8a91462884291b3840a26c8e12349b0d90991cc3c4a90732d41fc7193a13a1ccfd07f45436c598d725c38c2f86b22e10e4183c8ee638478a728cb140c538e71fe43c778b30bf42c34c818761c26585f88f2062884d8a336c364f31f61fe49859a261662d44ea2e11e1e25391122a2744d84e8a720c6c8ed46c1be5389b11e6a833c770fe3fc358429361543190f0fd21c2f8598831cc990d503a1ac788ed2c41dc4548f22e20c384b314e10684840cc926c8d2041ac678b71da10623cff1ee36c2c4f304989d20d070549967790b0cb1f23b4838e51dc20d1720a22a23cfb08e96a2945189f0b52ace30b712e42c45ca50ee2a422e5297e22e588ab35c1b6268268922dc858ef26c32c444a51de3b44189f21614a26cb72cc91)))))))
(br 38
(br 116
(k 9 26 0x27c408cf204548c91623b4bf0793e4738368813fc2050506d144124458aa20e3488e8bf1f24685f86491a1ec4588142c2045d0738da1e4469c611d2fc409ae1622a4529ba359170349130f238c7d90717e4e8b10b11d41e4469521921a48989d294414529071622022c51d2647709d0d2324274990db2d41bc5d0da10e1ca4696216a3a81685f1e47684c8531624088d8b11322d43a9ba08b3743794a598222468d61663549d0ea14c5a8b114a166294588be1e21664e8d91764447e93211a1022fa2e688408f70a91e41bc8b8e715644c8d16a0f220e4c8d22262d48b8da0b32d4548971d427c438931165294e0a32047d8b10b11d425c7586d0c2548274b11742c4548612d40ea5483d91d204a503a9522c4308a216a20422ca51a40d64e85510222c5493214a2a4349f21322043a9ba4183c49d06d3846c84e99211a608368bb2d42d4510932c423421cf11ba5485587b9623a8248a9294464348871c21ee528fb2048f)
(br 110
(k 9 20 0x3493e29c5191322e23c4988108b0d525c3f85890e45c4089306b28c8988f1e464823c25cb30d61de4d8d9204518b546c24c19c359061fc4587d8f21024783c8a71362e95212622220cb115226c1067f9461521fe5a91e1fe444ab11b16a20c5589b30c20c4d88f20a17e879b61ae26d0b0ff16227c7c85f2224748790b20a1623b9e612616a4d8a945c9107714e2d43481ac6b8ee48853897204146489361022d4b318424c1a48f23227c8f1f2414858d10ee488530809222e8b708f2040be23c911092045b8f620a51854a0e1021c248a221071a45b8a30be29c598c25283fcb32221662a51d0f726c21c83097152478324773cc444518c911e3547994e1820be548598f233cb70a710623cc70b113629c419ae15625c3c8d91661b2588912128b87987b14e28c44c8f16e738248a311e2a48d87736c2ac518a911126c434a70e123cf109f146184548a741c2365589f14e2a458a324686c8b11264341e4cf10d26c2d4ed0693cc7c9050499068e90b0b523642c3d84d8da5981fc6c91a1a4122444809fe2e91e12230c278671ce3d4438d61ae1e4a70b714e43c810811061061fca916a1ec26cb10df2cd170518fe1ec3488129499)
(br 122
(br 70
(k 7 16 0x5b828c6b0f6599520d44c8a3162418719091ee6d8f30ab1ee35c35a221e214632c6a9664744ca1617e35c6584c96617c530548648f67e8458ce2648288496e0c63cc7f8923b8598931221fa58897192265170971e22a45894e10632c5f8d71ee1e235a020c90a2788ab1c21c234829cf11c23c8789623ec8f10510616a4786b17e0925390b0bf24519)
(k 9 23 0x25c4789308317e29c1b48f2a429c2c44987b1e4610a91261a44387b41c25c5d2a4b1424349011f246c464e117e34c29cf106b3048183f89318246d0b0971e4688c91d423c4387f13624d1303b85585523c3f8f21ac4389b2d415c368498d617c2e86909326c3d8870c1152418558a90a23ec6d85d202384304348a91b48f2941dc4d8338cb21c3d8690d5111154830a917619c5aa2e0d20aa519660da45c6d91e0be182478831e420c3f88f3fc20c3c96213620c518970be21c2d48f0771e47f85a9662e9320922c41fc8c8f20f2598889192fc8e89b0fb29c80821a418ba42c7d89b144358414770e61ec1243d8b1132358870f23083d8930962a8358b317e1e43fca71a40d4184830ee54854899232226264288d621c414791e620c538da4e83e4e70c90be33cb307f3cc8787391714a22e5b8ed0d33cc770773fc2acef0ff15635c7785f1da718738f91563cc7f9a21fe3586790f1fe35c718359de85842ca515210b25cb32fc2cc6790b1fe3cc7d8d122e1e635a0a0b123c23879093144358d120a2cc43c599928e847867a163e48e85991d0be5f8b120a888739130c945c498369b61fc45cbf15616e3e4829111da24c8ba1e40c2dc5584b8a628c4ca164d9224b8fb05f22c838a318e3ac178475071fe5f8838de0d63f87f91520e6f8839de20e3fc5b9ee1ee3fd1911d1361c6538ed22a2cd030a51666784c8b714a4645583c94e8586b89b23a33c2f84d9062165f8f30b71e67fa1e21a1464c8489662a453a2610621a5483496e2ac4244c9361526487e91d20232c649111d659a2e17e16e8b8ed1563cc868ef11732c6b8768d617e7f8518a517e858419a21923fcb346c3f4608df11b22c1bd112c481))
(br 128
(k 8 19 0x4c87520a3bc528ab10213a2fc7f0cb2342a43790e13a6b88e9a224c6b0991562d4518b10991f63bca508e93223448a0a3b83c49109916a4386b0de16a3d8488fe16a3a87893a5982d45289d2cc2c4518ab1ae2cc7745c729fa32c7387b14647486851a0a1b64c839c9d1165b817ca320e24c4f8aa0811ec5b8990e722ca50f914a41cc30ab1de1ae528b511120e4f86597e1165ba1614a204368cd1226784e8813549b09913a2345287d89921c5f835c9111a205170b5081294c313e122234518673fc204750a313e5884c8811461b4e708111a5b828c9116219c308c71026785889f1191c22dca51461024c9e60672944c87f11a28c43c7c8bf0d6458550bb46c6920c204244a511b0e12946a8da1022e8b10e32a424435ca5264264408a31622cd07048a36294750bb15228c8d0990a92043a9de1a62ec8d8a90a92344e8993fc8f)
(br 134
(k 9 20 0x22e334878f221e3383c88a8c206a094a7083474264b31364e83d90b0f245c550791151751b0d507921c4d89d106588418598a713e39c858d11ae3c96a0ee21c3587096612e4d8678b120c6909910e26c4995210e2a4498589063a84186092618488887087264a50438f227446c4e90619638c5ba1e14e2f84e84e90624c4c8ed0b1414858ee14a1dc499ae0be38c83884a1e42c6d8bb1a235c9b10f0ee35c518f33bc26c418971fe29c3d8539de2951d03709e3583982993a424649664084f8bf1b613246c658df13e2dc7707721626c5b96622e2fcc30d622e43c8307720a0ee8b8831de35c2fc6b3cc38c5f8d123a1fa3b8419de0ee6b9fe19626c17c4da1e13c7f84d97e14a3fc6b39c910b111d1623fcbf20a0bf3450b2220ee298358773bc2745589f1262c4b305f0d67185a8b111546c4e90612228c789031b625c5d93623a414688d51ee4447186b3cc3c425c9b1fe2326b8ab0d94144394e4691d3548885d0d51d42a4ed0752042a4588d73e41ec3988e98635c38c6b9368b85d8fb102498348bb1362c49f09b2ac7085891b36c15234875102384b70f91ee48828c8d20e1223849d0d52c4549e61221221e49d16a122548339327f86083a9e2384a50ff16a1e23848d041264538a539c8f)
(k 8 19 0x3a9562161e48d10213e488a30ed1f65283c444ca51d44086b91a1021e45193a538538911d613e6b8a522e1221fc3686a3ec9909d1321266b89119629827c528ff1dc7d8b122235c5397e13e2ac3789311625c588b513a0ee4c88e8c9126244f10772342d46489f11a474752cc0423640c8fb2441d4290410c42444906d2c435c3a8a20de1b4990b514a2744c8ba19619e7e8778f61925b8d213a16a4885191a6d81f25b9221ec6a8788ea274589ce16635c2f9024d8409e63fcd502a4748b8d90aa0f25a88e96621e0942aa221ae7c84f9f60d911a8d86a9623a86c84e9c6264588bb114244ed0b32223c4174fb1c21ae7c94a102196528bb0c21e4464910a52d419c8d414830b50a72746d85a99e39c348810a744c838839321327786c9071c62163cd1b11b20e464f11d616e464f70489668988e9f623a8191a0991b44887920e7f86489f22639c474911b63fc408ea2123cc6a8a32c46b))))))
(br 32
(br 116
(br 115
(k 7 11 0x14e14e468e61ec4688b1023585288e3a8a710a1e4828bf0d62f842c8d8ff27436cb10ed2a41d4a51dc10a4f8ab23a1664584288d14a27ca745c2a43dc358a71fa468690ea1da5891e08b274528e32261a42dc990b720483)
(k 9 25 0x2948786d1521e44c89d0b72342988108614e46c850ab12e8485a89d1022948f04e8f211a2048f1921844ca220772945f04c8851dc1dca513a25c47a3a0d613a8e85489723c218dd0be13a1e4549011dcbf0931da444b10eb236294898bb132274429660972c44e88793212e275131de10a549360ea2043b85f0d61766884311e2c421a4d9ba11e1e44097e2222943a8852cc1dc3488129d070548b123c37858a220f2408c90c32946e83d8fb156294a709f06d29c4705591e2944e8851022645f0a711623c5289913a5f8438810a72945ba3a069234428718c244c4083993a2c45493608d35c4f8850ea4046489b08f136234649fa1ae35452a1e59a2e0d614e889071da0d6858e311d37423a2c44e8d614e27445a163b4275110ea43c5297e14a30c538992cc152264a713a1cc52a2e2362645b8ef16a2c433c9d09d204830eb0d64741d4b321e23a30c8d88520c2748d0832c4d10638b52fc6b8bb15e33c778369062cc8784b9622f84088d19e1628685490e13a5b86f23c1b42bc9d10f13a638ed1b22a42144e8b71cc2cc5890b14e4b84e88d13220c8b09910a20e3696a4d83c8850c21a4214b10972645d8ee6d817e5589312e27c458d645c2d46484f94a2045488b1321a24694e14a25c1e417ca5176428690a52363a88996216e4743c8c920a4e83a9261922dc53893234770a519e27c7a8ef15e13e4749d1ba1021d44e869324830991622d43c4878b520e4248d0d12141765a8ea1022351302f86d20e468850f620c5488127442c2349d101214458c945c9b10d0778b71e48593a3d43a91914a3446483a86a8f22746196a16a1a4b10a91b240830cb51522bc8d23cf305f0870a65387311d1d42cc850b1186458528b313a2c4548a70df14e32c991ac21c5388b23a1cc8d04e85391a22c7908d1a42e8611621162cc750a510a5484285d25c1d4931dc2645888513a2a4830b310629c2cc970b11664988d204ff))
(br 128
(k 9 18 0x7714e0ee5b85f18221427c538770be6584388110a598498871162042f8770bf2445308d0fd2224287196e4d8528898a22341b4a9087204244bf1624783486b26421c26c7b0ee0ee4882891a1361dc851111cc136538da1d4324378770f621c8108b1222142944d8a71923689d0d72a40ad1323c14c438851aa29c3b96616e2cc5590708f2a4528be8b835434906214214b31520d66084196e14a27c488851dc2cc5f0a929c29c6b8408d62cc4285886920c234548be8385386b264ff0b106d2a4308578a924c348548a70ee20c6591610222e428b726c26c548a7196354838bb09b2dc2a4ab2348d0d6214838d504590e2dc9b18214e6581a9661967a85991320c344288b11522dc8f2742ac5782d8831362acb309b15e3b8559b240c5492207e3bc6786f10e44c6386ba0e08f425171071de3dc639861021ac549fe2dc2a4f52641a44087b1921024789109b2a416c991fe12220c558bb41c20cc11ba529b614e1ec1ac8d122122294428ee14e2145288e1220ee688691961cc5f86d42c234368611222151104f8b63247a89d20c2444c8531168b8468910832944e8b11d42dc274832040ee468a51022445f0af1622d4548458d32643688526c0c6488b11022a45791e798528831622a420c9d0832042fd0b08b17c2a42f89d1028b843966102234770530ee48840c831662bc9905796244c5289906d2a42a48b23ce7)
(br 122
(k 9 20 0x6f8e70531627f9663cc2386939c234f91322c4679091923b42648e8c936c474d10bf41444c8384c9fe598468810550da35c689221a4829e6358408a51b6116204b10b123418246c471e4234f30532a4a70ab06129c458488992cc244358e61e42cc4c8a721c1cc408399666585385d1e619c598b717d0b05f1ba11c2c4548a50f22044b94e1222342045f13265a2e11a1ae2fc778ff1fa5481b4ed294588458ff0be2a4678f32743fc5b8df1fa4c90612623a4886d91a2744389913e13a2a50508d2ac3cc488612dc1b41e48b05494e468468ea0f24e844cb321e434970b71524885b8db0c21e42ea0a1a20ba7c932738288750f32745285d0d709235479093244ff06f96625c37c930e11ec4c8d523221c558b719e30c1aa3c9b640829ca914a1163a89d11a2040acb30b33444649945c2943c84e8924647c8598b724454848932858ee07911a1d44f9ee11a5382f0a710c7c8558ed1b629ce304c9c63b46b0ed30c234548913cc1a44687c8491d4b10879da2a49305896a2dc4f8a533c2d4488a50972641a4a908d0ba2d4b142c8f)
(br 104
(k 9 21 0xb107929c4685393a16e2f85fa3614e4c90309d1562144f8fb09d3542445d16216e4c83b8b11da8390609f20c588bf22a3dc2f91d08129d110b110a2042e8992cc2cc44ca72943ac478cb08f2ec2ec530cb2fc6988d86f2ac40d090a5232324454990752044e93608534c528e119223c6a89b2cc43c7591b2262cc44c9f29c14c4d88f2c426c528770b33fc26cb711529d1d45c408871260f2428eb09d17c17c7591a538e10ab0cf234648811325984e89908727d171220f21a42c49d1320b13848490a156408464ab1d42ac5a9224781e23a88529ca50a51622ac334a710d22c274669660eb29c5f2fc38c888b708f40c498b30fd30c708eb0cb44c4c93611e234848c913211a4884092616e45824c7529c1ac4789b14e438868468930b723cbf10e3ca3a16a16a428690a719641c498f22745991310716e44c6f8b32443f44287923444c8e8d71c64c8538931223fc5b9aa3ba1608110a5a85396216a4388b06b94e2c4648832341663b92214e2cc4193a16e2f82e8b710f12242936232364648c1294244244718f71d47686091915e25cd711b20c2744297614a6486a96247848848986294325131da334174d70b32ec9936c23c23c9f0d62645f84889d20a1dcab1621222044285a93a2648306a9562343dcb117c19c4587b88b2344286a9322749b09d081244274971262644144796211a2044e9368e88d86488f0f2234b5132538498771d64348b84997e17c3aca710d2747094a798788e11921e41ac3ba320d62750909111a7c855a2e10a17c469660ee464990990d62442f88391a2144708109f166428a51221e42945f0991dc53075091214324a51091a44687c932232588ed0af23a2d47923c46c3aca511a26417c9d20ce7)
(k 8 15 0x488b1152264528d645c2341ac99236132428299021be528359171f62342fa165984f852916102588b51524642a4529260f24c8788a9234a739c4986a94e2ec898c319e36c2d4538932642d4548cf1822dcd905396a3a8579621323846d9e641821cb70cf1022dcbb13222e244548990845983a8812943b4439151622ccdb0bb1662c4d504c8b62ec549e64d848844cb72363cca90792942945d0a51142a41ac8b8f214a488b30c242826c8c922384348c91d42cc2d9621e22a42887b8d221427c910a71e47291a1be14a3384d8931743c85a8672dc2c4d520477)))))
(br 26
(br 122
(k 9 22 0x7513a1021d44e86d1224d82444c9368e88d0990fb2043751111a1465588d89d29c488d613e1326789104ca3a29cbf14c17c204b511a34c299661020924e86d152102468549321b633c5b9220c22649f1dc1d44e8a91022ac5285f0a32cc4d9de0d227432c5f02f9221449b43c1d45286911a2c41b4a9132478538539090d23e4549160ea2744c88b26c26c9309309b1d42049d0da22c770a91022984e84e9320d25284e9762c4830258ee11c8e9221061b45385f0831a48d05d9321d45389d11a0d2418b12cc1a43a881891294368b505d2642d48d23d1708310216a1fc9b14e22c20ca906b27424c7512208132c8c88494e4684889d0ba2c43bca909d184174991dc1d44c84e902244468be7993a14c2e9051e61b6858f905f13e378c916e3b45283b08e1322164e8769462ac17e599222946b0870a522c17ca91621521ac9d0b113a4694e1562745387f0691523e47491d22d1706390220e4886110b13e4c85287514e6484889d14a8b84ca1e14a22c5aa263b42444c89d2c49b04893a0564c91716a29429ca90b51143dc2d8ba0ed274529051863048d8a91d2136404598d72646106112236c248aa1222a48d09111a288768a72c42c4538a50b528c898e318622a4382787f2643bcc923220a548558b7234811dc102404550ba1b43ec54899234234b10a71da4046794a0be22e2a48111a1b4288db2364e9061ee1225286d21e1448b86891a1a64c84c9132d4244468c72c40ee5887f0da5491e7384084e88121c4644c9262cc1ac8b1220ea122348990691322e91e14a244598a61022445a86d0f116a4e8479523b828ca50a32645a97e132274830ab23a11c264648b120c2a4298ab1dc818458912041548f2341d44749111e1544e8990991742f86116611e468830a912231c693e4ff)
(br 110
(k 9 18 0x19e2cc4f89104994a4785f0d62c423c429521de41c3dc6d0ea2441d49f19e4d84883f94a2ac5897e20e294848b32641328e9091d617d0f07514a5382f88386723c6b8488a92263b85494e4683b88514a08e488530851222f87090924c1dc2f91a14a2344994e17638c868ab20c2d45389f1265982f8a71064c83488d0bf2142a8a90d919e3dc5d92211a198878ef1526d83a8991748f45c09929c488851ac29d0b22e23a688468be0d21b444c811621d4428a926c2344291b1621845486b90d244770a91322c44089120cf304685f14a1ca4989f2cc548588a92360fe2349929c2fc7b913204264408a511c488458930a32c42048502d23a1b4990e1244548d614e2043f8851228b846834932214204a911338421c910ea12226501113144589061022442cd1320a3547d848a361224685589f122295170912d41d4468a32c418c539523b889877a2e13e36434881206528788d921e44c34a161025a88991a1222342e93212210a558811b6234a923cff26c6b264ef17e5284c9fe14a828408a514c2044289942c1ac910532cc295170a52261744c8638911a48f085091132348550ba1d45d8be14a2445a86d13e3b8408c11c243ca711720c28c4c8a50ee2441a48f2a433c3a83a91e20c5d8a723429c4d8b310e102418992c4e7)
(br 104
(k 9 22 0x14e274598588be1263b8409032944749109116a4784d87d875244498809021028e8b110316210a2d48123c1dc3987b0a617cb311b1622148794e8b81264d92244c4090309b46c45cb12342cc5384891e26c3b85391a4c8468c91fe44c1d82916a1e28e8ef1da11c1d6528648ab274428691621e24c82f8f1234a706115610e232588430f61464697e3ec2347b8b51a41a48511d226488d611a2444c853a3a24c5fa2e1172445289910235c2444706938416c2f9d613a244ab0851023ec558a214e24c8888796e4684e90320a5884986b2265a9360922d40664092211416c6d0ba0b63245a8fb2143c469855902214708fb22e3a85b8cb1d216a4285a9025281d4a51442cc89919102468324198472441d48d1a43ec2d816c9144c469323b87d88b8d20a2698808a5244244348752fc5586991a11a5a85f8ab1a61225a88d204274488bb15e4c8468ab16a5891e8582ac770772dc2dc5293e3fc3ec1ec454742344289916e2049b0911da2144085a9260f68ea2e1622448788b90a2948291117c21446869132539e62742394e244468990a70ac228c31f614e44c7697e3cc7c835876122828488798d32744685109d2647709121e2745f05f14627c538488a65984688508e245170490812642147894a1b23a86496a1024e85b9224d841c5b92245c5a88d08d16a28857932478428b522a1d44e88b2c4e7)
(k 9 17 0x14a2641d84c89d1ac1d43f8a622c3ec4d90a1564988109b16e24c8d0cb0a62ac14cbf4441624d86117c1144686b0be384898b52cc3245591b11a2a4a709926c538771a42143d8552743045d0a213629c6d0fd2c422c4d87b1261a4750832a417c368990ea2c42891a13a20c3c4b30b329c6f9020ea1a42385f10252a2e23a2041ac3b06b42c3a88d0a513a204588c91052345a96645c204528408d62a4a706b0811825388e0b123442861152274770991521b44086920cff07885fa323ec6482e9f211a8285ba16358358c92266b91708d08d35c308690f622c4984286397e4c8558bf0ea1a4e31dc2ec3fc4f8bf294a709914a174548c90b61523a82d8d210a3fc371071b44084c8a715e21478a2613e15e5f90d2748308c8ab2a45a8548da10a608690692342a45110b1ca2d4828ed0fe588588d50424c8558932049b3cc771dcdb0812dc768408773fc8383b9c608d1dc4704c8ee41c3b04535c3ec5306093e274b30b317c14a3b85f45c236428a911a538548b113e29428c81132274830691322cc8389d09d2c444c2f9032042c4e126ce7))))
(br 20
(br 116
(k 9 19 0x4d8b714a24c26d1107190a16e468791021664e8d61d42cc5289b17c26c4c86111c27c1e4490df1d424c9b0be5385488d1922744988d8691525283c96e3b84e8a7132204215110be768618e10922266085114a1d43488123c12e1fc9b0810d21d48f0972ccb101885d13e5584d9461922c45596626c8d0f2214478a5132258868308b113a4d875146478990be294898f516a599b615627c4c83a9362042cc7f08e6b85889d11a1d44c87910a0f2239a21360ea4784796e0ec5289f4742a43a854936136408688f249817c8514a2a44c88108e10e2048f32c26c2346f11e11e3a84709917c24c1d8470fe384792fc264264851521842a48113a0d2588729010862cc7520c24c4f8870f12044c87f09926c4788314a3841a4b50cf2a4a745c38c5b8468b115e11a558729320d6528a312e5986ba2e1d40da2143a90b0c22741fcb12cc5f0a516a14c408a911a5385385f9322044288d0854744702891a46c1684503d2943445d0791a4308b10ea1664e8ee0d21e44e8810ab2165491e7f831c5488512e3584ba1645c0be3c82f8791ac294f519214a3184c8852ec2342f89739c2644f88d14a2994e0d618429c5f06b36429d110ea13245c5313a2c42ec4ea3a6885389911a23a27c768d611a17c5322e6584286493a17e4b854a0a152538a30792023449909913a4142e8f60f2264930f70e72a442ccd13a2bc8d1dc2144c8318ea2046484fa2e0ce688e721a156204a511d20a4349d0b71523848c9ea41818861069214354e11da10a6c8d103490a60846d010f70be4e8bb1da408878bb10b45c5105710238c9906f03a2745d95213a2ecf50750e72744691b2c49b0e116a3443a8490fb2741d45109d1a41a4a51920a2898868750d25887688d0ea2c48123cf3)
(br 110
(k 9 17 0x4c8851762ac5385396a27c215130a70ee26c4c9520fe1dc308812941e44c90f2c41a43b85f0da1ac9109314e2941785f09f2c4358ea0ea21465848a021d4379132144c85a8fe478298888be3c84d8910f21b44705d13614c598e12042cc1a49b0ea11c2dc610d11e41e45f2fc2142dc9b03b1d43ec7909b11d1d0478f22a4528990ea53a2e16e2c423d1d05f2cc3642994e1131764d8bf1662a4848d31be0ce1a48f42c17ce70d516e2147723438c5b837c8d10a3b848a2217c1d44c87f1021ac3b88791a5388e8548d71dc1dcd107714c3d46b8a529d0b0528be8b87782f90a2a43b8b10ea14646936075102528a916a12230c708f21363848d23cf30a523615e21c2bc379262ac43c8d08d28c4b96606d0d23f87b8b31f627c790f720428c7507510e46c6b29c30c4983485f14a27c3a87f10e2a4a745c1d43583a9660a6468854740f21bc9313e0b317c970ea24425c1bcb30be4282f91a5f93e2048991b14e0e146c9716214a4390511b28c6b86088520237c8d0a5162498539520d61aa859223b9e62892246c2288d8aa10a1d44094a1024685d11b0ab2446087f1a410b17c8511a1743aa061220fe38c8511a2051307f1024c8848b316e2d4518f210e2043c9f62363ec4991920e38caf09114636c71840956234a923cff)
(k 9 18 0x588990ea0b13bc790be5189b0c234c5d8932441bc3c87529c29c24c8f21430c4d89316a384810a70f22051d08f1622141d8810a617c7d89932c24414c4d9020a63a8b109b186429660da1842745a8df2044c87913e08615c3a8b514e348264e73b410a809f212e589060ea27c5589712612620c7d8d31e437c818af1ee29c428de10a1d49b2fc1b6238ab1962cc47880a061967d823a36264184b12341dc14cdb1862ec5585f09910e25cb309113a2144c8d60fe2dc698fb075a3a4448d8d61662f85b8ee498498e31a61dc6d8ab22227c46c4b9860d2244409f6478558b311b1be40c7e91e29c5d91a7f8184530a71fc2e88c8bb1e41fc690438a63386d0470f65f83683486d1ec35c850b1132438349024d8408888fe1ec2cc8d10a11a2144094e1022cd170871b43c8be1662343f45b9364343e49f1be2223f46f94e3a8428698f22447088e9093c4558558fe3ec29c559fa1021fca30752d434c8c8fb16a4680288714605e528fb1223846d23c1925789d09913a808538f235c3ac9f04f9ce2aca30eb1d41a42a88713e5a83a8d72124348507513617c838ef11e4884287196a274698d90fe588d64349113e8993a26c2448f0bb1221448d0cb2942745309d38c4247910f08e3dc5988f28c3d45b8910ef21c9309f11a6183d45b8da2344285d19a1a49910f1aa2dc6f9091223f4ff0768ef1fe4349111a2ed191dd0b09f08494a19c4e8809224184690f1061d43594e11a1064e89109d294428ee12245c5288b93a2f8608f110a2749b03a92214a1147e8d51a42885a8692348f0bf0be20e4046b0d319e4183a91e4083387f136464848972c4f3)))
(br 14
(br 104
(k 9 21 0xea8e8408b11131d414ca50a50ec1e4990b117c2949329c4284082f0761d44b85f10a598408b10692643989710a1625a89120c1021a4a50f246c4291e13219c348750c31c610c588ab0f60ba4986187513a0bc498b1404830991621e4489da07933c4385f08e0bc4997e0d28a84d8b722a1462c4579de4781a4831261063a8794745d83c8910ea214f70670ea0a64d85590117c3482a9065984087505f88e4289d0f317c1a48f09d2365294e8b85381a51b23c0be238a70c247459a2e1ac0fb21a808c213a2886920c45c478a73cc8d04085f0bf1621a48688713a2388d8b50a6748349321ba21d0f08516a3348794a5383484985f2047c84709113a28c7b8f60921442a81d85f174348e62061222f8b10d23a93608e2d4338a521216c3490f0490d22649b0671260ec24c47132354e91a61465f851a3a3eccb0398911d4228990751ea34c8d0d327445c57857a124283a8810a2174558d32942143a89d3548f08d0eb2ac4d8ff07544c8e8a709d066298b52cc244f923235c848c91d4898b10f2414274a708714e35c8116e16a1143647539c13629cb53dc39c690552642dc6f8cf12223c7f90a0a72145589111e1d5070670d924c5f9010914744c85f91d36c3d4c90fb444184348913548d1ad0b)
(k 9 21 0x790be0e6738b710e35c7c8468810d213e428338ea4d85f88111a43c6f85d8c70be5399611a1d44888510221c1d4439b20ea1a44287933c8f04b8d2174308750be5984c89110a2a46b0df0a50ec578e90ab2162944893e2163bc548e323c19c3490714e1851d0ab05e14e2391a11e2345387935c38c4785393e244839960be1243c8a71025982a4690f21843a8811227a84c8691520be3c89109110623a320be20c20c7910211e3986114e15627c472fc23442880881184548910912d42049926c0ce40851192184216428811a42bc910b31e4264a714c124288611d21a45287484b2a4464791dc21c1ec838ee37c5989b2c517132298c233cb31b20be218d71621d44988ea1611c17c238b51620f143c8d10111a4c8748692323a94e1661664c9051ae0ec2cd0b12611c2f09912611c11c46c7511a538850d9204488f94441d42d4529151325388d10a244cb0991662148e90b2261321d51b0552c45485f8a51ce488d614e13e2f83c92e24c14c6704c8be1783a88508517c3b45c3ec3c479113204588b51521aa4881aca30ba3a8808ab10145c850d316e37cb31dc10a34845cbf46c226558811d254878851226324144a90a706234849102468348791962046c93210a17e3a83a89938c8b82e85514a0e4d919e4891e0f21b20c63c89116a2ac5d07a1463a85a8791542aca90671221d419c692342a48c9011261e48520cff))
(k 9 18 0xbe2ac474bf13a2644384708714a2744c8408461162144e89911c24cb529c5189f00f8cf29ccb09d13224c5189f14a2cd110b10932044c8498992148987989f274488d60ba1d408c630871b41e42f0910ec13a438d60b61b4370f51222f84887f1b22d4a509f17607c6923c4046185f09d16a2ec7594e0be8882f99621e5988785e4143ec5b8668eb1b2738871ae27c488d6468428b523610a202528da1ea4e84c89f23444433d131d44384787a93a2bcb108d19e4087a89f2449b08b08a1d63c8ef0921842d48988d0f21447d90a1c62644090d174244538ef07b234428aa08d16a6d8930912dc6d0c913e4e84f8ab14e1924e8ea08e16e0f8d90b722c558512947709b11a21420c528b11d49b1f2424184531621247b06117c2d4578d23d8751063244885f0de2c43491e16e3bc6e88321a3c82989b09b294579020f22042985b9064c823c690b51c2368468f211a30a3a08517c2bc4b8c92043a8298f70d24248f05714a419661060ba3c8468be2cc2c49b0910f23a8678c25f8408790461022f8438ea12e4c84b94a0b6468578d25384288114e2645285a8d30f223c910e31262dc769460f24e82d91a0ed27c178f320a244f702b9665788790d0ea27c971dd17))))))))))))))))

set_option maxHeartbeats 0 in
theorem closed95 : ClosedState 95 238 (Nat.shiftLeft 1 95, Nat.shiftLeft 1 142) :=
(br 93
(br 85
(k 9 30 0x1c6409e64548290121246c4f88d98e3243b8569b63ac3ac84a063b4194cf08d21222c5c8d143c19431cad19e1dc468ed42c15c338cf21e4c863a261f643c3785090221e1d49309342c6d8ed35c42c368850fa7786b84f90a1d421c8d15a4241f43a88d15a638ed3fc24c828498499726a8cd18a40c2c4828fb2b47c8f50ff2bd070fb21646c2843e9fe1fe418dd0d512c798414991223349339c2241127d90a1f4879090ea3b44684288d2843b4c53dc35c5687da2621c66876905214324388831de3b4750ed234354828e50f65c8468851527a84695e1322e4264431121ec6a8499ba3c48a8fa1da1f4428a91e61da4f9fe8b88390b1d63dc778cf22e1327384b1fe23440854917324214ed053132354469051ba3b487946112184768811ca28c5c9be02220a3a8ed102224f3049932424ad25422a858c510b3543a88108515a41c6aa0a18c3b4710af2a43485691b2c43548d0932162bc8b93215e7c93a13239c7b9131e64043848a9be3b437ca10891da8284c992132112508c9172405170e720641c308cf0a246c899172a4414769fe07a2543e8490a21844686913a8494a02a0c22142921e10a4e8608df1ce3b47f8da234384ad03a85244ccd2361be2364c8d51fe1da7987d90a0ea214e909941c898348873643d0838da3b44288d0ad16d03095132184429fa10a2844e8a511a3f4f711b07a14430881374a7)
(br 79
(k 9 27 0xcd0e61c24384c922184264899162948187d08b0db29c375170fa0a71b43e9961964c90d06ea2e8991213240c8596a0ff1921c46c8469c2285170e126c0eca50a5142224a70e12643e82646c8e27a84c8d32d41b284799031ce17c488db1173fc264469ea1e645ca51721d2394738f51f445c738b11327088b86d21e3fc4599607145c25c7a8fa8884689b1c23fc5c9b22783d4610990f61ba4088f08d19a4584b8c71f4868868f227a121ea20246ce71a643c434e31113a48585c8838953d4f910b0a645c5c9ee3cc9d06c91a1166687a8fa19a4a86693a19a528749ba21e5a8e52023481c4f310a1ca4788489b3a43943aa3626436cb50898d240cf51032166285c91914a224589030d2264fd1011ee26c848f50f329432c6d9726083e8851ea3f46e88d4446f06f0cd29cf107d22a3647289d1ea11346c748fd20e1327a87ca121127f98a1c25a88a9627d8298898de14a8b8808fd0ce468528e21d25a8798b51e48581a85f0d21f4991011ba58839469254254f13b43f47d8658ce3a4539070a11723883e8738c72344a84e8e2888508b913a798738f71de378538f67587091711a26445c6f0a119e8890d1aa0d5454599fe2123fc598dd3243fced11b36c3b46291512a3fc598669e64045aa16142274eb0459fa1ec348ed1663044c88d22213611cf31ba355130798851dc4388918a1ec7889909910a3aa1e19232c888991aa1bcb909d10a2545a962688738319c24041ecc91621426d8708c9236858819071c27f8428d91ea7684e8911ea3843488d14a2e5112a42164691b0cd2544e88d94a2645484c9721da4443e9ea0eb1242f8b93441bc7d9170d5184718a944c3ec7c8ed1ea384c509d2d4a3)
(br 73
(k 9 26 0x12e2cc709ce749363cc6599a2645c879942132518b10e7274838628cd2b44a88094a19a5a8f70f30a520e2e45a83495a748688f34646d8df0e92327383e83e9d27b83fcd13c43cc7f8e715a8087885f44cd50c50e9334778ad4443ec628c91a21342950119a22c7b89d0ef13a8887b89d3c42cc508b514a74a2a14a37c458c91f64242e4528b338440c2d4ef0df3cc22cfb2123dc990649de1fe708b91ce3dc8d0748f72145289511a22511434294568c91aa44442ce104d18a4d87ba2a1de2944c8fb11a454b305f2d417ca33f42441f4d512a1664684a9e618246c808ef2942cc528b53842946a8e12e439c6d8491c244445c9d1721666a932222519ea0ad354738509e610a19a798cf1aa888fb0ea2321b66a8e71f6468518b319a26c579921361d46b8691f65c8598b938439c708d52d423c6086d15a2e4214e111a454b13942c44c86d22e3342c4890a32743fc950f3284264c50cd32c224fd0df2b43ec4c87d8993345ca1a0ff284428ad1623844d9de18a2b44ea021722bc7f8ad1623250709d20237c848af22a5285c899146274f541433c7b850a263f433c990f7354518888a11ee6f8899964142d4e71f60fa22a5a89913a2bd0b0749423047a91114613667a1e14a284ff0a1077294429e608d29440ce72162d44e8529422bd170ff0771a65287d0992166b95a14a3fc7d8cb1aa26c6088f132384b13b42544288f05f15e2e51b042a360ac298ef27445c6d9661666f84148525c46ca510516642c5c8f619e404748b32b446ca302f936294768ad1d242ccb0af0a5122708df0a51667a8ad216798598d72c4dd)
(br 67
(k 9 26 0x8084e8911ae2ccf120637c1027c9ba38c20c4e87b44c16644c9513a2b4f309d15a748599032268884a8ad4344245c8f312a11732c6c94e3ac274970f32bc2044a9fe12a3ccb31172a4c90489fe7a87c8d1095334428c90e32344e86498a2d42e44aa1a1e61bcf507984e12c7c8e31ea204d50cd192192818d910a0c26a911414990579d63a4394ff04911a658d30f522e1bc309ae18a20cd529442c7190920e15a7c8729f63c416c348f13fc3ec38cff216578578ff3acb12b50537c668b514a354628dd0ad3e47290f10f3c443ce922a1f6848878ad1028c8728579e243c859091f23f46ea2e19638c6f87d3d4394eb0891be3447483aa323d4528dd3cc43c264ad21686863852897204858d10af2cc42c8b3fc234858b90813747990d1fa899c206a09a4c830871102888269031523385b11e13a8d85a89912e2a4d90d92b42b45a85b1523d8038b30952743790a09917c4e83b0c64044088b12a15a7c9961ae254588a515a3b99e11931c8190b1362bc538f91ca22a6c89907733c17d0109938c2bc4d8a513a264728248562d46d0df1e233c828c509d31c454d70af364808c92a42a44e89b22c20c6e966738468738a7264478468829ce5488b8a72368986298e33c22c5396a35c7f90705f2cc878448c511a0fa5992e0a917c8b94a0dd1243a48b274db)
(br 76
(k 9 27 0x811d4258779da444d11f20a545c708c60961382bcd10c6328898ef1c61f8428cb14a20a858af1bc3448888d36c5a8778d120e3883e4630de448629131de42ca111520a354b106b8ae344648b12543c4628669de3e421e6b8cb05f3bca10db1aa8987586938c7b1131de38cf30ed1aa1c43289116a2545288919a678778cd1ae19a628af1c21ae5284b9f633c8395a07f314718fb20e738828579aa15e5689514a2743ecb50d532c344cd22a1f220a658a11ce324669c61e6899721093b429c628e7334454538ed1c2568768f113a5285287114e6a8878972d422c4b97210a2bcfd07e94a2e4d73a43c4454cf20616c7482588b0ce1d42d87b42c3187690a0fa254528c516a0f6669420a732c838fb2b43ecaf0578f61fc7c8ad0d626cf30c522a41c6a8b507e2b4579b618a1361ed0539c1a63f88511623c568af1467ea320ce45c4b89b0951fc39c1c9060792cc368631bc1c48988315e6d83d8a319e5282d44e9ce3347c88d12a8884a8318ea5c8788e11660c64d88d15e28cfd0ed11a3e46682b9fa275153d406c44844906106858779e619e3cc4492a12a284448ef0fc294ed0910ea254528961923b4668f6112214224738f31063090b44413a224528da1821e4b30b345419c8b0f32a422c1398e378778e115a4642591315e294db0448da0da3387491615c3590b2e50d)
(br 88
(k 8 18 0x868ce1dc8d87b11e11e57873905172428a518c3d8b513a3bc3e8688b5374374710b5405074643887b20e3fc738890d32121fe76a021f44a8839ba6083f87b1a222c18c9b0af42c4349511e7e823caf12225c5288396a1f4db10b15239c8a8a50752543449b37c0fc768e70de3743d8f909d42c3e99614a2e46e84a8890e25986891e17222c7d4442143d88f2121da388b507b4341a4848a522a2e51107b414a10b90fd3fc8283d9da35c6a83b9c20d23842f8b942c2943e8ff1fa41c6f9b633cad)
(br 82
(k 8 19 0x549ce4446b8f61d446c6990315d1705714435c738b91bc1d66b8c60f635cff0711122e4318ef38414c568a333c6f14614c848ed1be2b426c449fe2d41248d0cf2366a88291b20673a1a0ee25cf305f12e314db0750e7236289130d515a28c20c711968b8828f60661bc3d9ae0be3183a8f522632c5c9fe0ea2744b88915a3b4f31b63e88b8548e23cc3146307398a3d8314a32244248695a22e2d4768a935c244448c91526e8218772e446c7985f40417c5a9b63582b8cf0854346e87b0e13cc214db0f32065696614e244598a31aa2742449702f92e3ac668751dc25c7a8e70c63d84899e324e90ad19e224318809720d26988d99218a4d8b30ad08d15a778b921a8886f91b44c3b43b8b314e7988c90d32c1ce6f9091da35c3d8893a4a1)
(br 70
(k 8 20 0x1b62843d4c515a2e43d4cb0f5374688f70a71ce2e436d1719a8085c91b0d623d190f91170b5130e70c645c598f93fc3fc5988f42c28c598a93ec2e50d08a8fd21a7f8728f91363786e90236c36cb91ea67837c689ca2266e8e31f2284374cd0b33f48a8fb0a12e426c3a8cf0e636c39caf1728684287b01211e0d8cf40423c3590b22e39c3087d99607e1d4df11530423c6f09113651a326487d91120232c4a8424452845686d8ad1f41f4dd0a9146364579ea0f642cdf06d90a1ed1309b1ce36c7d8ad21e42d0d07a87d28c89a3215a404fd3b40fa8984d9fe1ec868df0c639c1f4479b621a8584a89b14e5c81e4f538c43447a021ba4647f95a6a8464a31a638c898489a22d4598689191c634c971520fd214dd0a33d42d45697216626d0d119172738738568f71bc878db2bce1)
(k 9 22 0x508818a11120f4454428894647489d3247a8a7152648f31c61447389d1223bc8d8d7404225110a7414226508851ce768578a113a3d4db0c910a708428a91221b45a89d43412c39c951052e43cc8515e1be09a378830a9384254d505a8d135464972868434cf1fe136768e71c2778739c61f21e638c768712066a8b91c27a8868b93ec26c5c8cf0cf2744889714e206578a916a2b411e1f87314e2b45c9428c8ea1ba1e63fd0711312c3186f1f639c7a8db0a14046910d0910b32545a9aa12a224368a11727c842cd51723bc750d50ad224719074142025c9131a423c2cc8892a224f308999e254388a91ce1a4ed0a921a1dc4b8a718e2266f88d9ce1de284f702b08e1fd0f0a10d52445189710d0fa4aa1612274844a022025c8518a71528399212216a4b84594e1da5490736c7b0a118a18a304788cd1a635cad19638c708b907091628c4b8891e63b44e9152027d83e4349031968388537441c548fb1723347089b32412e214e11f21ec315070a918a6d9d21d22745a91709d33c22cad14225425cc51ba45441c4b87736c2bc648f6778378db22228c2247b19e1f44a8c11111b6214dd1013cc7086e972898404c519e3fc7987112a2b43746b0d72e43743d8fa11e718578a7136749aa0853744548f13a2b4104ed0a712e28ce10b536c29c3989b28436c258e11f423c578a110a3d8708631fe46c5687b3141da6288f1721f4d546481)))))))))
(br 81
(br 89
(k 9 22 0x42c7c8690ea1ec37479a0a3ec2948591145c42c4c8de0ea20ce705a8954042bca51f641ce10f71c61ce3a8738d63ccff08122e7688b83a9ce1ce8590521e2165287086f1da294f30738ea7f8a111321635c99235112123bc688a51c22228b8771ca0f6428f50f542c7c86ba061111c4ff07539c6e93e1422a46c8e10971c2688878a921a6e8a50cd2543d4f908531419a7993a10a8b8549ca136194258a12163fd032dc3e48d87b22e39c859010f1244244759be22e3b47c89931439c8119a02b3ac5691336425cd10ad284bd07f1124348b8ed18e22e43c639d218e70875a063742063a9fe07b41cd90d90fe116449031c26b81750b10b3fc568ed21e27ce309f1fa22c7a90d2167b81b88b1da7283689513e1ea4690b0732b4fb0d910b20426cbd226374569ce6481442447389a185091091ce244d70911cc2066b8fa11a2047f8820912b4788e917a3645a8d21e638c8d84fa222f4cd09b0d62f4a509b12218c799ea2363643d8729ea7087a8811ce14c1f4bd14a1fc818819fe8587a88d19a2b45e8b52843f4204850ce314718b513a4c99e1de44c7a8e920216a2547b11b2f46488d93e21e26c4590b1112250d11b216224b710116e5084d8d719242c5793213622ced10b294d5)
(br 79
(br 133
(k 7 15 0x2549d1721c24aa2a0fa868ed0b91d68283504a9a23045507d3d42e47585521e5e82062f9d239c7191321a528699131c216c749030ee2f47a98a0c93fc8d8b91564348190f13a3c4c30550fa39c7c85909a204288f11ea1ea648788ee2f4cd0971d617a679071723fcb5)
(k 9 29 0x2dc2e4f71ac809091031ee2d88198e4146b3dcc322a4141e4991e2404709093fc3dccf06b35c1ace706b0968381acc30ec1c22445c8f1182344778d67985c8ff2123cd0f05b16e3848c8a944c3cc1ac9d07630c8990945c17c7a91521e3346b8898967182d887a3245cd306f132424688d31da3cc6b889a2e4147f8f60d638c4c8c90ef44d0d07ba223a4718bd10a1ee30d171ca2dc678618b919a768f50cd1ae38c7890d1ea6a8478e318e3c4e111739c10c489150a635c769032263c4ff0ff2267c83e8c306e17c7f9190aa1a481a0a4586c8852222f43dcf918e34473831a1e22a778738f740c4445e8ef1c239c7aa0e21e206618f31fe8488ca1a03130c668b90b93247fa2e0e24644c8fd15238477a26558778ff0ff1c68a8f11fa33c30c17ca941c3d4618638be3fc7c82fa0e8184983e9862ac319154344642745f0e5324678e32061de4686388541473a2e12633c7f8e320e898548ef1a213a22cfd11715a8ca1e0ef334708a521e44c318f91ea6999610306f3b5190ad3fc30c6b8ff1ee8b884a1e1ee898709051fe4983547e8de1864891544445c4e8a939c2a4f50913ccfb0e11e23d4838e51d23dc11c308469ae3dcf31071ee778b71111ea3ec819321f6444e70ef1e639c3bc11c5b8cb1ca3bc388a917c6188d0f51711916e2343d4d31e630c548994143247083da0a294838b71ce09a79864a2e8482e4b71322246c8d31d27fa361da22c82882a361ec414fb17a38446c3d8fb45c7f8dd2d42444a86695a2d45c8bd0b90bd22d030b720a3bc7c9820e23e4e111b0ed2b45c8bd3943fc3e8951128688c8b709510a688bd324eb))
(br 131
(br 91
(k 6 14 0x254613e4688c507d19e818cd1da2a4192498a54344140e47d0ea3b4d90ed1a23944aa2e0ea12a3e8812843b4738d119a43c6e8d313642c42d172f42942acf90e545c205051da4e8488950ea2a4ef)
(br 85
(k 7 14 0x254f91121d4e515a3f4394ed0992222a4708c915a8a83a88512a5e84c8bd42c3843090129418c8090b1c23bc458ed3d43942bd1708531c3848b1de8283783d92a12a23cc917a12a404ed14a628828c50ed35c42ce90a520a6f8648891a23b4e50e92f49d)
(k 9 22 0x2e83d4cd15a274811193fc8884090d22623c7d8de1c28282b4810f61a46309b0cf3847c8ea102454899192223f486870a0a3e446c7513a3fce70cf1f612c738ff1d642ced10b1021ec33ced1f245cf32364088b0c53bc3187695210281847a262263485a9f21de1da318df1ec1a51707b0de86843c548eb1723cced1c22548d84a9f23a88686f8f622d050288de1f23a9fe0692142b45c90210244a22618408f30d216a4148b89d2163ccf90ad172344859151ba20482a2219e3a839ce50b93747e8b53842044290f15a1fa5a88193a769260e129c4e8d91263ac7f87e8f91d43d4cf07512c33d0b0eb0ea22a709861c242c8307539c1ce708f941420c738691f27686187b19e2746f86343c31c548d12063e4d72640562b46306331c6f87b23609b18c4c89139c7c8232258630ec791860a11e5170810f245c5c89942c4045c8a11f2244619260cb1d47c8c3091404859fa1022145c91b0f222e4987b1f26887c8319963ac8d89b40c204489010754445088b98e4e97a0de1fc2745090209d2044793610b454990f51f23c84c84d0ca2b47a84c9a22e4830e90c630c7a86515a1042b5190cb2845c8ea0f21323f83791e6286890d0bd4645c8a125418e318e91ea2e4255192142044542f9323947c85d0991d4434692243946e8e11da1d47a86515a1c2428bd24c344395091fa2a42850d12a0813944a8c7464284f90a10f51d4bd1ec4641a4f70ff2a48583aa2a2b43ac858b92f5110e508129c1ed0d18a3e4224df0a72548b88b932232548368a930d053241244485798a40c1349313a1d6254578fd0f646cf70f71263e44486637c2bc4989d1e642c5f09d12237c629d219e3150f05f18a3d45688f40444c444e11863d475870a1e37c73a2a22213c8b89d20223c748b5334a5)))
(br 119
(k 9 25 0x1520960ea2a4cf112216798449860f11d4630c339c899054340b930c7507f8890752e4c30678ea1090b3b4898274ed0e433c2e9ce1867085689d075254428971126a90546409b4347a8eb33c136899863ec708d21170913cd0d0a93a42391b11923639c4299e122358389f63d87983b8a712a709050fa1ac3ec3587d13a18c2887530c1d4798e720a0fa25c489c28c85699e0a9464f510544c810cc138f508e4146886787e12c378868f619e618578c61523a47510b2363e8688868ea7388da220e28b86a88106a11ce106388113a8c879a362167391721a3583f4711be42c4e9f61e63ac6786b2361ec195170650c68598a4681ec879221034542a90d16a338c50713d4414b911544419cf705c9221e8244e120a39c7c91144c2bc538e318a32c679031ee2582e49145c2e44450d21e45c45cc51f23d4750750f60ea7a83c89643d1b1111aa45c8d8cf1ce419321721da729091c20ea2e51111140446cf92261728284e88d1868788d8879727984c87a9727f88d8fb0f922638a2e2023cd0b0891022e4ad24c244878850ea1323e842848a2a3fc4b8c145c21e369130eb18c68912212404608d1234454951132364e8a92dc3c43d48320224426433c9511245cd51d20613547698a0ff254e50e71fe6e84c889102828444d121a3943fc3a85d20a2346b10222e769821053dc4a9721322e44a9c213a1f48b873922384408ff3e4ab)
(br 84
(k 9 22 0x18e1ec2e8750cd20431c8d13218e44ce119e1727e84c9131ea688618889a28088a8cd1fa5b8708992225587a8d10d13cca506391a3845b8ab192294ff0d12322e47f9da2322346789916e29455a0a0ee0ee828ed1ea37c6283188d8ee7d831a022321dcfd0e722c29c45a1213622c628771568883748b14a899ca22a1ce8084584f44467815a1e21e7688098e14e7f8728791567e9092f41da678768cf234348378990ea888638752ac1ca5087b1da444688ab0c66483489911a8285096e1e64447a94a1da13c7f88b1ba31cbd4343a48c85e9560f64443f4750e929d0d20a38433c55a260c639c3485e8f61727e90b29442ced0ff1564c83a84d0fa2643a469a1a2b4769828b819cc90ad21a44c6f8f530c7388b1ba08b144bd0dd264116728e71da678468df21e3148b8bd22a3d4ab0738ce38c188550e517c2ac2e90d17a38d15294144558558812941387f99e3ec2f9171127b86788b17239c5282b9c63cc204a108b11a214ab4240be8c9172262b46390f22a608fd02b1163ec558fd2dd03)
(br 114
(k 9 22 0x5287d95630c658e32121f61ec558e314a33c61a321fe295110f717c3aa3224c718df2124547d8a718a3b4f324c6c8e302b1c444815a320ee12a458fe33c1128c8e118c0ad1511911e4348d08d29c3ac618479c233c31cab315130c5063454226828a546486889a223b4738f3274444214528f34643d47121220a465131d21947f8528ad3f4284448811da0ad1503f8b2324239131fa226458ed1024683b8811ce3cc318ff1e253a060ab0d28987b1aa1ac2acf307b3ec2547504a9f640c2c91a15640c1dd1330c142558c10d733c6a8c322c5288c8571562941582595e20ccb45c1ea5087c9d608d1c4ff0694243a4c307b4040fa2042b15a818388f10f220450a265e88285e8e14647a9090713fc7686508b0be7e87b90520274840a2a5c817c4703b88e274639094643151707d0811128c8aa3fc30ce109711e254fb0a50a60dc618fb1c21423790923411c1f44a91114a205153441bc274bd0e922e4b8390f607270844c7329c2947a8c93c47f46c3ac3ac631863fc3fca118a1428b8d71fa37c3fc8b9e617a45c508ed1fe2e5031171723fc3d9f60f22847fa1a2222845e8eb1b21013e5031e28d9361c21d63a9051264447f8619f21ec24cf30f931445c3ace111b3fc8d1c613a22a8c8ad08129c5c84487b10a2e48a897364d50e30ea528225173b40a220449972102788ed0594443f4d92f444c8d8ff0e32368b88b33cd30bd1172848186690222c5c81d8bd1167a8508bd1e40ec408951ba424458e210a2845e8669023ac630631ba204368b9274b7)
(br 129
(k 9 22 0x4043a8f710d11a288fb19e2323dc8d1f22c91313205d40417ca513227852a2a091202278d904e3dc933441d43b1da22618a42ca50d21ba3a4628ea126768428f526423c499f614a0ea3f8690c52150108787523c858a11320fe42c738f71f4448a7464630931f61a43a8e721633ce311921621629c6b10b0ac2943b1a20f32944c9d60fd2943a89d3a423c8582b1d68083186f0911a2528b60b68982b4a51326584e8931327d8ee1012d47a8b914a16a3e4678564148c84c8e71aa3b48786f3ec2366a86310a1f27a8ed1191da4e84689d1da4d8b9454810d5186063354810ba1a41f8468931c629c51082926204469921ce3247503a8c139c858eb1bc434ed1321863b48a8c10ed18249a2e10524c4c9f20de1d4468509260821f4c11727f88c9171ce404348c31ae3d4879111220fe2351b1f26791614a1fa8a88d92e11c1866789722a8b841847856294570a542c22ca702b1fe1643a8671e626c4b91b3dc0acb52f411e848528ce0fa408750e726442cbd033a3229c8d1090c23644286b24c4242f4f912e22452a2e2162e44d84f07a4243fc5c8f51364283e07a94a3e8751921aa6e8ed15a1024698209622e2b41bc4b2443988c87644c6589b1f619c8795e0c23143e89911711c11d190529aa468529368d82790b13243c4b85b03226c308fb3f4c70c522a3d46e86286e14442845c5d4641450b1fa1fa216288852942167f8851221a28a9321ba214b903121a3444e9da09e22c8d02b22a2b4338c72f4ab0a70fe1364e9092363dc8088da2a3e47184d8ab2f42945ea1609a1424e85d1e24084e85b0ea3fc7e87d1dc29c8590510a33c758bd22cb7)
(br 104
(k 9 23 0x4342f4eb2123b48a8e10eb3ac7987f14a86919182424578e1106738759151be888d704914209c3ac7716e22cf71111e6454fb0ed0993e46988c9c237c7d8771193cc33c7b0771a65b84e8cf4450f4343285e92a12a2b8792f4618c919c748d506329c708f714a14e2951508f22a35418ca514e4342548b4642747390d3ec43433470a323ac4491544439c708f11aa21a528932d41dc324a117a2648c96e8588587394238425c2796e14213c4e99e14224d1104e9323c450a321260c63f8488ee25cbd0d50792f4468a114a2244e9e619221a5e8d71ce3848b44c44c8a8d71d63f4768459f61c28083b88b46417ca516e0c21ac3188b1d65e83b89721e26c409e65c86787584988b3d44e82fa1a858d504f0793ac5b8d31ae43c899e21ce384139ee1c22f5010f712a29c4c8a516e7c8739f61ce1265289516e3dc539e614a2545a8f714e888459721f221213ceb1ea4045b8d71011ea898739f63dd1504f1e63ec9746c42c224f31ea4543b88a9ae09d254fb0b746c1ea8599633c758529ce16e87956099099354768e142c1bc70842932738409193cc192898f32021f26b8e924c144798e10c62647b0f3234464868628931ee8d94a0f542c3589d1b22343ccc51da5598e1fa44c6b87e8b6404788264f10bd3f4284f91ec30cf70cf1ce3c4748f726c26cf30f31d220cab0631e61dc8a8d60fa2742d44ea1a1e65584e91a2f430ccf1c204e0f44a87b1121b2679fa10647870a2a0060dc6194a8583d8ab0e742c579da1ee39c264f11c235c798e946c3243246f07d10a4988c8ba18c254ab0c112e44c8d16a7d83dc590cf244748fd0ae14a578428af1326482ba023b42948332d17)
(br 94
(k 9 23 0x6e9ee3fc858788dd25437511057334738f119a7587b18a15c3c4668da374679ea15a3387384f2160f27583b11624c444f709307622c7b43418c618371ea26c434e71ee214628628767682544588e3fc328878ae0dc7b8750b90e220c7f9ea314fd0389fa3c4888d91be0f2758458751ec1b4759ee374a70590ea0f26e8eb0f620c3396a21e20c274459ea3543385709b1fa3a81d88b1fa4a88498a0ea7b9f20c233c3d87d0713743690b1f25b84984987619c7b8e709d1e45690119a3d45b82449313ca50b71ee1ee468ed0f60ae618670ed26c26ce70a109e1ec4589316e18d0d06f9721f4a70991362dc318c3295150f91e63347687b2163dc3c45a9ce1ce6187b8cd10b44c7a8f10913f44e9aa0c33e46e9d621e38c1d4eb11e374144368a53347b99211e274d308c9422e4788630631ec7c9be3b8848630f21ba3347494a23c7e8788fd1dc0f230a264b87385c8f11ba294cb2360d27c83b8738c68986e87512e444570e72ac2349311b1ec234768ab12e46c898768e27f88589343c3fc3b49321e42cd303f1021ac8d87b3dc1ec769c66387c8911e21f21a87c9421221e25099e1ce1ce218f10d20a67c91611e3cc9b0711ec0c21943e8713e43da161223c45092e1be32c4d8ff1e61a6858ab29517)
(br 124
(k 9 25 0x27a1a3247a8750ea8d8f320a4448489938c16a3698a21a6c81d84f059225011010cd16c38a2e13213d0b03b22e43c3690b08918a43c758f32162794a04e45c264890da7b816473a363cc8b8c321e0b2858d91ee11724c4f274264ed0911422744c84b91113613c4494a2b5150d915e24c708a5029a1a8b88f10d22e508d715a1c21ec5291716a808b72543fc8890b21e45cab0eb1090eb3d4808cb11e0ed1b1ae3dc09c3e8f51ee3a4478538a513c5ba161be4246b8991e6879021420b21d4b51222644045393a2b44344c88b8b524c5692a09d46c648d719a37c8a90f1b445cab1172dcfb09112a45c5089d11e35c4c85089d2041b4fb156898889151ee3ec6e87ea1e13289885a120fe11c2947d1a64247f87f96e1fe87a36142404628fb1ea44cb50cd2262942945d1fa1f41f4b745c1ae628ab1ba3cc738499153d45b93a22e2d44c8f73b41d40dc3594a41446c8790b224509d23b87383d9863ec6488b8b51923540fe8d99e4147a8e124c33c498c90d52b46f07d1ae4088b8910ce35c9908d93a2043e8911fe39c7a8ad2ac8b113122226508708934542751707d08e56839c610fa404878df1ee26ca510f09145c509320c51743d8c91021328784c8ea18a5688492621226ca546cc7)
(br 99
(k 8 18 0x1721723f513115314718ad1133743ec24d153d443ce90934043cc6f8992941422e4931ea3ec52a0a4c8931723a47f85f2021ec4b8899ba38c354fb14a8483549309b216648e309339c4c8798b918a7d9010dd11a7084c9092951b0630c91bc468990c93fc44ce10791ec1aa468e11923b423c3e902498408930f6264e709921252a321fa3dc808e91e62166f82c9114247d8f50a52043f4e104ea1222d050953b4ab06b9321328c8e70f61e62c82c8952026a84a8fb23411a4990120a2b4628e11aa1bc73a261264544a8d31aa2e43594a0fb1962948992a55a2e1ba46c42cab15a1322f82f8dd2364687b0d52322ac768f309b32480a2a1921e47692e13a7483b4349261ee3647691a1ee5583c8f6608404e70c63cc5583ea165281d4d51561b4738972850d)
(k 9 23 0x19634c718f31d62021be4c8fd42c16e71a361c61d662a260fd25c758ad3ec46422c930c11b23b44e94e0d63ec7691311618853a2a0fb14a3b874a2a2c89724c8a85d0de1ec278630ae1fc6a85396e164468a540446c4c8a10773144689d3dc1dc3044b9260ee3d8a50fb2dc569c61d219a23d011960b21d40ea32678898648e124c4c91916e2950b03103b86218ced2ac46444c454468a5216809c235c384899fa18233cf110b1a62e4789be0c11ae34c391723543551310a7984050b3b42145c8ed2ac3f4769960b93846985c9ae454768f11567d85a90913a4143e8b70ff1ae768a538c9545c0de6a85a8c113a33c8d0d517433c691052dc2d4751da1be4c88290f0a1132324469fe19a1fa879e60c63f4739aa19211a8aa2608f43ced1b435429c309e620a45911093192444c316e19a3546c8b539d1b06f0608d522c8d0f613c3dc9912e1425b86342c33c4e88a99a1e239c8a94219e5a85a87d226234489828b848899142234155052ac3046a8c92b4404789091423046683c88f3548589d0f73241543fd1707b424324b738c1444249315e6f8288f1182324d7099142324558c336410a44879212264ed2540f31361387389e368f70c609e2243ea163fc889172950d))))))))))))
(br 87
(br 85
(k 9 23 0x1363091a6b8871ce3bc3b90308d11e2b8739167191306104713c7787190b1fa46c8b1ce41c1850305931c9309345c1928a91911a11a718df1863f44d8ea2163541ce2c879454478859960e21c63a9261c674846a2211a2443e9e60ce2944990b0ee41c799171847f0e11921ba548308e11f25284a8a11521d48d0752e42e41d4a9192424619227b8748e522a4343550b1f2374414931c220e46c7f8df05d464748f922c1ca549222120328691520a4686e9361ca17c234f928423c8587d0f22a44d9fa588728c90d52345e8468a10f23f4b910b206394a510b20c2f4f306b972284950570fa899da395171be32c859110d71b4444799170ca7b8769151f23c4828851d44447d1111da4684292a1ca4447094a1be5e91b0a50d12f4898399621065c8f11827e84285c9be2348d8f91e686832c851de7491211e0da1d4a916224c2e4548b12541943690f21a46ca10e52224883cc8f11b3a439cc11964684a9071fa24c4888d11e52a021821ca648a517a1e630c689c20f6214ed0670e28284488d12608a4d8ed1fe7488c88911a3d4305051ca44c21c878eb0a67491e0e61fe3b4610e2295070f320a3b4fd04a8b13cc508509c6142899aa112858428a90d52540d48111a0be3e82f8ea10238a226281b51b0d521a404728f5304354f90df1173d4628cd1c442c7f8951ca2e8bd0911361aa334a111a2e47b06118246c7f917117334548f11192166f91e19612a4788d3b42a45c8f909518a4484a8f91c4789fa122254074b11361721c48d44444434889162244e936442c364c912241c8187088d1f68a83a86b3b41d48903f9da798638ed22a498468951ba0ee6a96210a3c46f8cd1ea43c2c4d11b6216549ae4c879842a2a434879191321aa7c83287e89543c86899226828124f310f214648df45c0b1254f31da4144391741c2c44383311a45c649051b6102618f91aa8887e89906c90e8883f8993546f8e342c9d)
(br 77
(k 8 23 0x3cc7685d1723fc3388312243c8283e8851ee2d4829171ec1724284e84ea1e2547f8ef36c82a020e71ed0d1f60851fa3745c8e51d2404c91f63481da428c51ece10648a73cc6c8f920a1bc11e6c9b63b410c538f322e3d8768e12e48d10d1d4192448f722a29c29c338d736c18c448b33cc9905c85c9da3744e8a7216314c941c3647e91b2023d4779131be3a443c990810ba46c748990ea7384ca0e22a414878fd10a0be628e520e374f308d1722d4ed07694e31446d1517241c7290b3249306e854a0a358a10ff1b42a44ca1a2e43f4c906d3a4204459e21222e51110512a849622160a61b43e88907b434629e62645c8214448f93cc0f8530da1ec849d20533cd171a21e61ecdb2f43d47491121a40c728659ee35c7389d1921ce36c7f9621928984c8bd29c3dcf30350c92e468a2a0b223c6b8e93b444c6d9661fe444c50f30fe06ca111514e44c7b8658ea3141e4699622cc234f345cd5)
(br 73
(k 9 24 0x35c838359c637c38cf70e339c41cb31de0991ac8b8ad1be3f445d051aa8183e46b0914543e4bd0df38487873a1a1c2598488e145c2c48aa0a3bc4b06b89645c468613cc45d130e909922e798c30e32b46a8ef11741c2cc8b8e31ac2d4649011ee1b4729be3f45b1171c2354799071ce3bc21e8998622e414d31ec40c7c8819621d44c87c97a1ce7085689944c3f43c5031de2f4599071f2385171132063848aa0a458488b11c20f622c8a94e45cff1927b8a51322c45e8c707510e264e721e1ce83883880a0a43d131de0a530c4046ca0a3bc468b138c2c4d30e715a1d44c91316a6a87c9011de39ce10ef12e22a3e8a721e798818e91e62cc778d320e8b84c8613fd1b06b1161863d91720a3846b8469e63fc698e33b41ea3bc6b91921e454470611ae07c1b10342430c7a8611de424275051cc39513095182184489091da204304e920a2c48d0611823c44881b0e645c589fe0f2304688911625a843c610b145c468ff1ca414e136c2248387b2361222e8df04b3f412cf70891220f82395a1822c4b51de1ee17c5a8d721a4184485a9062442d51b1de7084b87b2362b48aa1e096254569e61823e48a99215a8085a88f1ae4244e9050f12b45e8ef0f63b46142c43c588848b1304728879d21072142c47b1d2488859322361ca2590b20e1648f0991a21c4fd0879d22c48da0217a36cdf06d22643c868db22a22c8b9ae17a2345888b8fd21632885132799f61f23b43e4611222643ecbd1092c42f4318d71da1f2698ef3441ac589922367086a8ad16a2745e89542cb9)
(br 69
(k 9 25 0x41c5088c8ea37cb105c8964c87c9922f48085e8d21062cc810b11028b88d10b0993545e8659621ee25c8ba06132758768b138c264ff18c3fc5e84c8c908f2f4708ff42c468661aa254234ad20a3845090b0b30b142c99056a162ccc90f93ac6e84c87d8ea20c809fe1322f4589523785e8991623dc838f522617a859050ef1723c4c909716229c7b90732c17a5890b1de8b83bcc92cc404649da21a3948a8a71ea42c769fe21e2cc488f70ea35c729aa3d8778530bd1c2218f92361c2198708b132c2f4630f91ea41c8d8ff2022345e9111cc3751310b3b442cd50e11de1da7d9661de45c7f9921661924c8f53ac2f43a8a71da3550310b1aa18c8184297a3fc769c64386f8fd1ea384688899ca3c444cef10d20a3848d8d117a808899da196878878b322a20c3a4e51152448083692e0ef43d073dc46c7f0f721a3fc778b30ef1b50b0859be25c5e90f1fe3bc728790c21027887790d1ca8a9d617a0fa318690de204f908592e41c7b87b9423f4368cd1223b454a060772544888d0b125c778808e91a4408409da09a2548738cc30c90ea07512c8d0c9154324cd08f1d24348b96210210225858a1a1bc469c211a8285888d18c3ec759131ec29c598eb2062a4870ad0fe37c8391b0361ac758ed1ee1122cca90751664a986738c10da3ac7508644c39cef12e16a3542f11140c6e82e4753b42025c94e08629c608ed45c3846a9051193b44d0a73e41223ac5a8ea8a82045517a1a46ca1e122404568ed16a8587f8bd20a3ec3a8d51823e43051b1de45c768619e21e28590f18431c42d0d1f62b48c8b522a39c828a717a358768bd16a1728a8f921a18e488810ef3542050f1ca1221f47087523c7f0970dd3047c91511e1cc1bc6b35c2e4408ad1d24141a4bd1aa20a25c708b923423c8da3222a379c60f922a204ad1221ba548b53d4db)
(br 65
(k 9 23 0x9645c878f71be3bc3bc871ce1628182584b9c67f8f508f22e898b307f0d23d45e86310e1bc409e618644c778d306990241c5890d10e2f4f31ea1a639cb31fa3fc5b1ae4141be39cc32063bc34c8390d1628b82a4c34447a8888b11ce7187aa0a112244ff0e712259858972358314490be1ac668828fd2243fcf70971127987507529c23d151622e47b0488873a46b9190a93843a4bd1de0892a43f90d12229cf30f314e1e67b9f21863d4779b20913e4609112540ea20437a321645c8e90df21ce30e31863cc5ea26222162478a50e92450305288f22a889e219a2544790f0b134c819a211a2f46a8c32cd1b0a90d22447082cc48a324087c90e10e7387b06a8be2d4b11ae0be2b46b8b329417c4499210211e528871628181dc9709716c3f8b512a668344d51862c459a1e2e50b05a8951123043488394a8588d3b42744a88120e354778f50631028c8448de0b13547b0858e3354870d51863a9050c31627c83c8c11127687689122a42c5499212e21c478b11da2a4e110d10d1d4448b129421c568b91ea4699609639c308b10ee3fc2944889d12a618bd023384444308de14a768488971a23b4e51721ca3cca70c515a4345c85c8e718c7a8ef234eb)
(br 101
(k 9 26 0x8f45445ce9074a2a828f710f22a45cff1051d27e8385171727682c4e91522e4528994343a4588ed1b2648408b140c1ea468871c611a255150fe12a5c85891e1c23447b8b10fe868879022444b8893e4304528990469f2508811221f2708891628d84a891142838528f920e1c67987c95a19c2e4c942c8984388f14212e409130c61bc4e8549051f23248d0970de3d8234e10de2e4b107b2442364688115a23c7f87c92261a020fe648aa2c4478890c60b121c4485a2542c47d0970fe224549860aa4684a88d91a2a4448de11a2b4688dd11e2848a88910b2c47b0ad2042344b9aa1423a4898893b44342547c88f15a2a450986668688609421a22b46e8cd3e4868a92941d2468a51012a445454942142869c219a2d4548dd1b21ec374c90ea086868648d60be8787f95a4c83d83d8ce092378b12163241249d0fd2a4b907107b3a43e8549012844486b15a0d62a4b90f92543a43747b13a2e50d245110618d638c7f8708a129c21c4689711e6d8990ad1fe1c621ca11323087c8fe1327b85388095a23c718809427986e84c9fe3ccb110d073284162798e321c4c92a1422944a9da1da4543d86b0760ef16c258da1327b8a9087254890549ea21c568438992541544a8a511e5084a8cd2250b0871323545690108742c468b114a4e84b89d1121bc438b10ed294468950552442047f88f14e274588f71c5174640da2144c90e23221c808ee2b43e8359221422646a8851223d82164e9922b47694a10e364b11010c21ac878ad06d274274731d221e338910a70f62742d9e62c4811070852741d8fe0ad1ec58a0a1222b4858a91c6132538de8484049113229c718950951928386d8952c437ced0a10991fc8c8953dc15a4c8950812850b04394225c4a9de1322541d4a72260d6509fe0ee21442cf718e3948f0c9202434798751862c44a881274f1)
(br 113
(k 9 19 0x1d6102258b94445082345310e1d8b1182096788298a511a2c50110136c1b62224a87f0db03608c1983b1623b84789d12a2585897a11e3cc8115261a3218621cd51422f46f8c11fa8c8590d222425ce9111202548408954241bc42c871fe6985e91e2d8528c31aa39c2e4508a90d518428456a226d827444c8f1426d8a51d64084447992a39c4287d11e21cb104ea1a13a25c5888e3dcf111314a4046d86902b2c43548c9423a45489716c23c508ad08f2c421c970612e45e8a542c631010df2944687f0a51be354a11120fb21cad0ad2023ec6f0813a44b84086f14a21d1908d11e354489ea07592a39c8717a868548f308746cdd2cc06c2b44a8f536c445190c1212258e92263f47690d212608791d22d88886d9e63a43388f1845c8408e206f36c848b51da2045286d8ef30c2945b4044647787691a35436d13111166529422123cc13c379fa3dc5e8799aa40c8282948539c354b92c425c478871627f81bca112e12e6d8d711e708618b117a23c438973ec7308518615a1111dc7a90510921c852946f8fd11105321c6f87525c2e4bd07a92e16a488ad3542f45693a0bd21a569120fb21c5e8b123c6b)
(br 97
(br 53
(k 6 15 0x1c4408651fa264e51e2414708859f6568445193bc464789a21222b4dd0ad23c23d010fd09912256a1a10221c4c88f1ca434809be071102569ea20222e5288f0e61bc21c4c94e1ba56a0e216244508a70c9264d5)
(br 63
(k 7 14 0xd11c21aa7c847a323ac244588548911ecf307991e1c5011322120f6244f3206568709b214e234808b11223b4549d215a244274a73ec12a688849222c480a1613a23c4689509d1248d8a90951bc29ce10e122448a22232204888ed22a3e4849011ee2ccf1)
(k 9 26 0x204771e218c588a10ed1aa4a8408bd16c40c671528c8479a211a2550d08f122284319f21c20c68c9ba1e27a8508f1162384688f917c204388ef0a1162434633a4122338f11522c4648f51a236419c489d2384a70e90a123c2d85f0c63f423c9508f2350108f0b11223b89508f205090488b63ec6c8712121427c8355190b63a4d10dd14e7091b07c8b624470902236244328e121a808319621a27890e1c2232394811224147e8389d20d91c23dd19344364b10b122e7890d07d0f93a44486512a2846290d117384a708122e254204a73d41e4dd04b0a71dc7d8914243ec3948114224458a260f20ac248870b510e338439d28092e0ed184264490cd2a43ec750e143c3242b4e928443c71115244284b10a11aa3f48390d1d2374898a736429c45ca91661026d8409de14e394e10f724414253a1a14e588408a52f5190c9142334879a218a3dc878a915a2f5090a710e25c47a020ee13cf11ec1dc5390b0ad2544885986523417c668649422b4538f60ee2364a86710a4384b85b10e2cc314328f64081d8430a612c2a47b1ee10e858dd0cd0be3b8e209610c3d91e8886d8a91121de12a36453a3250850a0e1d236c538dd1c436c3d8561663247e8671ca6882a9091ba414348a52c4204424b112c15a408b612e284e10950f61d21ec971fe0c247a021b68685887b10a454368dd14e17c39ca51b223c448b31fe8d85882196614c7d0531661c4709ea13a22417c9710e23cfb1cc2a4428a710e1a24a8f10ad1a24e82cc31a221c48d07d1f62f4b10f30a71ee648ad284255090a11d42a4439c211a2050111914a454454532023e4258508f63548492210e2547b8bd20a4043a87b41c6f)))
(br 89
(k 8 18 0x571fa23ce142c4689917a4c8eb1f62f4858e111a378ed0a5132254479fe1122a4408990d73b44888d0ed45c5e8f615a1ecd511518a0ea7f8779aa1e25e8892160ea7683850b4048714a25435899454868690c211e2548984a8be284489b22123443d8fb4042b49d1da42cdb07f8ea334e506b15a3ec758e507f1da6d90b10335c21c47897182808468bd14a489f212e1ec4388f12a1da23c4491a2164c84c93a1327b8468c91aa629e621645c7c8439da18c8d83d9922167f84388d0d2798bd09514a23c8d89736d0f04a8891f63788d0ce1ac2a47b10e2444784888f3e4e7)
(br 61
(k 9 20 0x3ace11923b45e8d518e14a8b8759be41c3acd70509b21a67691511229c58a260be738538a512e2450106b15215c539fe2267b83ac6b89215a50852a1e4050b0b5101234404b91da4441d4e508d11e3bc768e62c4898479050fe3948b84b9da244114708b12a4490248ee8584790912e2a50f09915a29435917216394828a717cdb08d0921ee444a10ed0924b8509221427888893211e2b441ca146422a4689920e2f8708509da2643848717a4483dc6520a454234c54241dc588a715a2442b45f404f308712e244214234a91128883a97a3c4364990530e63f45c8ed1e211e1cd010b90ad2a4398c54442f4869172162a445c971d669824886942799c211e244588488ea11a508990993b51906d1de394588bd14e21ce909922e2347990b1fe11e6d91516287842c569b21d48a8ed1d23c4f50629de2f45490d424fb0810ef1c27d88c9ca1de798450c61e63b84c88d192294a90c9132868318ef1e68584c88931ccd)
(br 57
(k 8 19 0x6f10e3844085882d8c61622586b354204ed14a0c65e8528a13fc236738811ae41c829130de2362048390d32421c5086f3542846305519a3d48d17a11b37c8b8c71f611e70962798358b106b204738468a111e8d8971f681860a362b4898818d91846f8fd0de34c7da0215a40823d013a42262b5012841bc528bd102354d108512a1fc4e8710ed285090e906f4045c8dd2c42544783897a294284478fd3b43fc478952c5190f920223c6e8a91012748aa2214a21c4288f384db)
(k 9 22 0x7087988614c2643a8a720242c770872320d84389944c2450d16a3b88d1ca354768990ad284234c10fd1ca5887290f1aa3085481b364304468b11427485896a15a23cb90471721845a9a210242c478a744414e4688712a8685084b8ee2545487994e1bc19c7f09d0fe284819151b247a1213a12a2388f12e1fc3b488a0608e1844e8fd3cc729e23188182da2a0c658847a162023ec8c9da206218d93e43b4384db17a0fc2b8ff14a2640de888f113a1a4254eb21c13228486a123a44e88491e14a2c4f9052a225485291212a2c50116c1fa3b8710ea1fc0b12546a90b15a848692222743a88916c4b0a9172364748d108121c3ccf91aa1028883f9092944247c8d110141c6c88b9d21d26a85289d444b108f08e1bc4b8771ca788c60fb1d44c82d9c21b62648106311e16ca50532f41bcb1464d30db10311e21a40c878f7265190238f2264448f73c44643d4990f12f4589b222a1d688982102464218f13844644c9aa2323c44ca0e22210e8c8eb46c23c4e8bd0a72944b8859191b22a43490e17258a021721326d8f10bd14c28443897404fb0a51222244b88f20e7c8cd07aa1636c2c86910b1b625cd910b224548b90b114a7c8868db1f241c6a8449022946ba220911d44650f15a7f8438a712e3fd0134c14a2f8db0478ad22e3547890d20e17c489a627417c389171de4b8a509912e414529d6248ff05289934d0f09111e25cf90a5132404cd4246b))))))))))))
(br 75
(br 89
(k 9 25 0x23d1911937c838e930c234750711ba304318df20a3b4648e92041ae6493219245cb10df10a45c4a8ad1925e864841896444769aa19211a8886e9aa2f42f48508541c314569321aa2b4609c220e3acb106d3a43a4428991aa324c321c3b445c5d1867c8668ed11b3846f87da260fa16a44d173dc3f4569ea1be3dc719ae1aa1c44390f22e214c302147d30c7787690e2b50307e9123ec7091715a839261ee186818568b1106838fd0a14042c470a320e28488d13209346c839f2112878810930eb224568a10fa1d63084d44443c88a260933bc1a90f0ba38c6199212630c3c47145cb70bd0d940c778d71031ae8985e8f71de838818ef1ee6984a8ef09624c8388116e7d8878ef16e45c7d8dd38c17a7d9da222214838ef2061d2358fd1627588183b0d643c7d9f24f82386ba363842d8ed21e18c838499f6107384848e21c22047f0ef0e28987a8ef40c09a498fb0c940cb706d12a1fa429362262c44c9d60e51b43f4f5464f30d68d8ed10a3ac7d9150c3162458638b11e42c5090b13f443cf90fb3042c4359ae21e71846cf934c2c4a911e15a2c47d85e9d61c44a9ca1424d8668498f22a4608bd10a8b82847d1da2b45e8d30b10c27e8a940c2b4b53fc20e6c83ea2612a8484389a1fe3484a9d637441c8d88d93a254548ad3d43542e89f11218a224c32142541ccf54643d44d8a935c274768c11aa2c4569420c22241b8df13e3ec8391724c11c46463089314758d30fe0fe408ee15a3743685694224c3e4408e91362e9c20c12363e8dd15a2747f96a6d84443e9010c40c4db1ba2021f8189061ba3b84c89a09a0c43b8962224047c8d209a1dc810f90da2a4b708d1de7f835c7f9821b45685696a1e67889d24c3544e8cd0da0da569420913dc568338c22747586b96a3ecd904713a184188f716a18a4f83e9c6818758dd0ce354568b72f50b)
(br 133
(br 136
(k 8 26 0xfe1dc389922e41787b0c721c0bc6b04487d3245c8370d61e8818c90a71ac750bd0ea244e907d0ea31c4b0c90a53a48c87510e1ec5907c90321c6707092a4185287091a274ef1030b61ac748eb08722c0347e9323143bc83126568648788d621cdb01e922134668bd18e1064e86095a838528ad34c116568bd3b43843d8569b638c768e91e23ac25440a121e2424bd0ad34c9f0a50a140c548f917a106868308652547d88490321a164b908324cd70a5091464708c323633c1f8c904b0d6509130a521c40c4396a19e17c9b4041a4498e313a13a4c8a51023bc294409da1f64681b8930b51ac750b523622c4e90e14a2d4508b923238c8f0670ea5e824475212324608bd1322844488127d0f0619092943e8ed14e0a64a89d01f0a65e8870bd27cf3)
(br 132
(k 7 18 0x8184d202464cb0c92847e86a314b115a2842c44388e46c8c89619e1a4e10678952b4d90cf3d43bc4592619e2c45297a2322f4538ee0d60ec589131022a424ca50872744786c8a738c4d91a1f240c828770609064984993a13a7a8eb0790ee5e93e126284658a70ee27cf70931422f46d85ea0632c4f96e0792c41dc6f9031c42b4c10790da408912e43f43cc9d11a2b44f86b9262f4fb)
(k 9 23 0xc111b13a2d4f91be2c46c8498d917a2745689f1ae3346991b3a433427cc11522d46c9da1f23d46b8f318e1f2488a940c3a47c8a13ac668b93e4548c516235c27ce91f61327a87a9821dc5e8d509d0c92dc5e9261c66c9fa13e2c4528b51ee3e46f8ef10745cf10c73842e42e4f5079364364510e3244364810b714a2e49309f172384748a5152648a10e11422a47a8b926c1e46c8ad1fa244548cb40c45c4d8a716a284244b710f23c2dc9f1ae3ccf90f91421721ec838a51e6499621863d45a8549422941ec4192626c2c4d93c5150e11d22f43049b13e2743846c9522d43247094213a3dc748c11525284d84694a2d46b89f3e4294288fb29c2944d96215a1da5e8a715217a4c8f90c32c40fa898c30ce40cc90832942a4529367883588b10626c2b83588d1921163c8c61b43b97286814c6c9161ac6586c9061062a49b0e934c718b10b50b126d030c910652829c832e429c6583d94a2d43b8b11b2136509f209920c6489f1622b5130e10f9284588b930c3a4818529f22f4f30868f52a4538b110d224204a10bd0be7483394a0d6569e21ae3c47a8e114a2e42c49d1b249a0a1fa0a51ae60a1e40c458550c21b43c8eb13a33426c66874952284184a546c488528a1126788318f320a34c6b88719e3ad130ad36427c294b7142194568b10a9186538869220f64d84d91e8b8528678e12b46a89b0ce1625b96a80864854a3600c708db13612c4f8d511b284408ff0cf0d32845e88d2942949311712a1d44e8509021425289311a2f4a705f136294508bd2c42c436ca91ee384608933641842589f0ae3ac46c3899235c2f8fb2e4134468508da2a445ccd2dd19)))
(br 132
(br 129
(k 7 22 0xb923632ca51028b86911a1165e899162162678870b124c6d85889b3fc23c21cdf0f946c4c8b12842845e8b127c2e41247587f2944e9e60be1925098e14a274488690e21f48885890a3fc5e96e0cb1b626c7d8ce5482e8648a54348884e9da44c4694e0c62dc114931ca1645e85b99631c5483993e0d67f8318493cc17a3587f3acad)
(br 119
(k 7 15 0xb14545084fa2232c3d4509110fa2744696e16e8794a2845488111a44c6d89b14e3dc364b145c2845689d0ad16e58926142142528a91622751933c709111fe2dc6d8698d614a3d86d91626c6586d8b124c1ac5889b3cc2dcfb2142043e4a51b6234548798a51f6568b711127c2b42950d1ba708314932c51b)
(br 99
(k 8 20 0x12c3588b99618c32c830cb1424984f8f60da2c4eb1071c63ac6b91636c17c508b11c24047487b18254829cf31261cc3d88b1b68786d8f30f624c8b9be1b645cff1f605f2a44e88d14a2844f84595a142364b14544546287f142404498fb0592e42042e94e27c0fa1dd1514e4e8b146c27c508ad2264445890f1f6354bd0990831265885311e3cc658450e92363cc9f20e1ec2f4539aa8c82e86911a354528bd0f64d85e83b9522841e63d95a1c64f85392606a174b108b1064c854893404f1)
(br 109
(k 6 14 0xf916e2748a9111e64144d8358c52a42a5171da364144274991921a46788b91a5384e90d1f23b49f0ed0a11e4469130790bc6486c9fa274b1)
(br 139
(k 7 14 0x1c23d4768659aa17a6c8e51e25089d14a18c2949315a26c589be09510a3446e9868786a8ad23632ccf11b15226c608e11da7f84190f192142364e50df25446c9f06a962458099527182f43195a0a11543c8d939432c3b4b115a2f4830bd2447f85e8b13dc3f453a021623fc7b8bd10e4f8168b9122549a614a3b42548d86b29c568a90932c44348d93a21a1f49b0cb23cf3)
(k 9 26 0xb12023b470845434588509fe4144e93e444434d906493e8a8a709f3dc1141f43893e688588d113e46cf90f90742323947c93e434310e31ee3fc258d31d61ec7d8f313629c7092a0e3394798ff09f3e4590b123227c29c530f638449902222284274f5162384a90c31063fc30c9f1d61ec1ed1309f0ce6586b1361267d97a1260f2618658931864f8499f6196418368bd1f61142c8e51962a46b04d1ec354409360d61e44d8833ac130719621ea798ed13e126708369920da20c3587b0e219d0506197a7f85e8d119235c7f8e54442542c8ff1f627cf909c41435c7093e13e6284f96e2222dcbd06d0811cc4f88333c2941b84d1fa1b43c84519e23c4d8fb3fc33c5e8d61d82c48a9d62a4878b7192354619132321a2828831c23e43fc930d11f2394258933cc24c509c61d63e42a4b127c1ac868f61e63fc709051267d8508fb1d23cca718c33c718f70f70e33949d0c319233ca90b143433cbd13e37420418c7f1061ec58a0a1e62224f8dd1928a86489f31413438d1b22a2c4f909f08a324ff093384394274d51c227d0107b18619e4d89f0c62a4589d61d62f4ed04ea0e3ec898ff13e2f4d913c2c446c8794e3fc898589323ec5089f1e216227c8d95214e2c51909d13e5e8539d6384770589be374698ed19e38c759010a72542749f0d71da4046e8eb1a2548588bd1a2464f11c21627c824c5386b1b47e8f13dc3e45e9f604f8d70ac898fb1c63e4788da46c4289d09f3ad150f909f3b4539011c28682c44d0d63ec7c8a73fc09a1c6588a719e3ec868931d6368df3948b))))))
(br 136
(br 92
(k 7 14 0x3049f33438ca918e11222cdf0f334c304668d515a2f50f20609a224719221164284d96a1da3a433c4391620c498d31364e8248a90891da4587f10a7583b8459021d63e8a90f31ae2f87f0f72441fc7b1928a8568711be1be5488716a19e2f49d1362dcd9)
(k 9 23 0x2649313233cf31c614a6988b1b612a264fb0a52742747fa0610d29c77a261ee3f49f0608a54649b09d1e21e28b9423ac4141ec38c9f14a8b88b8a605f45c7089d284748698a51e613e204a1464a905287b45c6d8c31b21e64f8d5136284448e93b41743d89310e19a45d131fe2543b42845488533c4c8a54343547d11710e4682d8370d921c6890d36c1f44684b1ae43c80a061b61de328a71d24e96a14a22629430c9d14c2a4750a724c1ec468d62264383383090e13c2a86b2d43244589d1ca35c698eb22619ca10d31866a8548f11d62548993e5e833a063ac3d8d34043eca912208b40ce5048a063fc7d90730c24472926152418438750f623461a2e38c2449910127c2f4768eb0be1cc4fa261222a44089910e3bc4f9e61e22d4a508b1124641d4c91524a86184a88f1f63484293224424c8943cb707b1aa10d4647b8a918a3343dc809261263a86197a2643bc758f65088d0cf1523f4638c11e63a47790327c3841ed051ee3945e8c51173f41ec8d1a63bc38c699aa40ca506b1a621c5089d3e417a448cd20a3f43a82593a1e68694e22e21c678ff0f510e3e83397a1d24e96a0c91ec4388d0a713a314a51e63dc3dc798891925e93614a142868bd1ca38c4e90322e36c7987998e2a47d91e8d8698509c63cc2350310214a7485a8468f92dc5e8a713e284990991c63bc749221822746d8f31d63ec35c6d8e11de8d826461a36508e91642d43e8f319216a468e10ba3b43b4798d32f446c9f1fa448234c11863b4204531123a43c44f90534c8186d8e92741cca12a440c548a7365150c112646c4e90301d926898cd0c71ec36c4c90f0870870841f9073ec8191621e3c48300d1ca43c898549f646c3844c8a933c3d4ef2066586488910618e548991b2214eb0991265284c8d72363a4488629121a4148a11520b222ce534cad))
(br 140
(k 9 21 0x11b1be3eca11323745d1aa33c4c87b0838ae33ce129c2649d16a2a42068d93e3f4384b70c30e1284528729aa1de3147a8cf1be3ec7b9361521aa5393a1422263243c902244388458812244c96e0912949f02b0e33847d8932d5170898db0d52d45289f45c8d8fb1d63848d06d96a10e5485499e11a708931321264e85499218624c2547b1022644694e1ee4542850113a24c648cf29430414c8d98e192428dd27c38c4f9aa8286d88d891112498f513614a4e84c89322e5a87d89920226c4391732c4545289d14e404a10cb27c1263c8710fa16c7a8992dcf911b1aa1b4264cd0c119a41ca521a14e7486290d2d42948d0a716a4d88d93e1de40c5089309327cb70991367e8749b27f8538b71ea1ec6a84a8f526c2d829cf51dc404a510a1aa2943d9261a24f9e620e20e618fd1d21428d8cf0319f646c3a9aa1e2818c90a90751ecf311b22c45c368f326c244708028f2658288730c63743cc72902295052f435c488931c60c217c2b98e1f21fc7e8f63941928a9361367b86a875992678a704a8d51ae8a9e61e63049f17a5c81728b90a083214f30eb1ec5b83c9b221c678db1f23fc2344e9261aa2dca11050ee1d4318a71723743f46d2f4b1)
(br 130
(k 8 21 0x6895216a6c89f13211626c6897a1ca43c6094e152528548498a9132688e3284569267794232c6d89f1c630c3446190d1ea5387e94a364758a918264826d170ed11a5289f0f514243c869152a420cb50cf2b4e10e51a62747b871a363ec75830942304b90a918238c6189919246cf309b1de264758e31523042b4c92c42b45485497a1de878d513a27c30431ce12e41ec6094a1fa1de4996217a29c589362063642c46b0f62f43f8a72d430c6d9be748898bd16216a2c4890b525429cc906c96a4f8449421623b4ad0e30ce3dca507b10d2d4569321a62f45683b91644c588a52a4f10c91d21642851b0892d434c8b91336424c748a12941fc27c810d92343cc8714a548428932c50111708d1362751b17214e7a87716a1b66c87593e2c4274538cf13e0c23c4a524c1743e8788934344e89b284f9)
(br 134
(k 9 24 0x6997a404768ff1ee3bc1d23c8893ac3b44d8ff122818e30a136c224549f616e3fc8d0eb1064c87b8ff3242dc538ad13a264448db1f62a44890118226cf30f30fb1e6498658f620c2dc8b10326c224709d61da3cc5098638c14a709b68785b8768b73c46888d12211a4d8689e629c528318d90dd3c4bd0c514e1265287f13634c4686318621d0144c3647d8933e421e254324bd14a5388d0c13b4294449362741ac659012b41e23a46c882304b707916e3dc910bd27c2b426cc928426474901136364a909b1f62844f85094a3fcf945415c6c8c30c33243647b0ad2342846588b2f43cc9b09b2242344c8912dc3c445901136548508913e444c798cb1da3bc7b8e31f64fa2e1ee40450879152202348d107514a7486891a22e4c87997a11a2949b1170f32945b85293617a4f8a10a124ce10930752844c82f2023cc338499221265b8f53e51b06191a3b43488716e27c7f87c932132235171171da36c438ea1da3e4a517a5a84f8931da3445387494a2341d6418e511a4d8709320cd26cc90c717a6c8498a73e412c338e51b227c5e94214e2f4728d9244b91171a61e6768808913141e49b0bd2a45b85c9321523647c9152d42845e9860962447c89b29cb1)
(br 138
(k 9 24 0x2243ac7f992449925b8a516a27c2243109f304d10c1117344410c91a228845c7f8ad1ee648769a2354718c20c93547a9220a53445907f9924c840c3c8c13b4718eb1ea508688ed2c41225b87a90635c35cb515a27c589b21922dcf30fd2a43446c86c8ad3b4264649fa3ec26cf32e41365e91b10a17a6183650736c7187589511e1942c8dd1c646ccb0bd3cc364ef0ee16e1e45e8a516a2a43ba1e1127b87f9421322845a8a93d42f420cfd1b211a2f4f51de35cb93842c4688a91222042c45c90a1fa3b4930c11071e47e9b23843443ecc10c23844f9961032e4f53a427c285171c22265a82063c8d945cb7162079192539b61122c4f30b116a2c8648f716e3ac7094a1c21c25088d206294588d92a42dc589d214e37c8b8b511632c7995a8084d8fb1b61161f47e8bd45c8985b88b11e2f43e8fd3fc0fa22cdb2b42dc5489b3cc15a3c8bd052324448a93b444c6d8cb08913244cb51622a44f86595a1325098208b1f644c798e331c3c8568bd192164618b11c62a4eb04991230c719be15a7483c85e9164c8aa1c630c898b50e62645494a162254798991163bc284590e11be3cc891d27b81ec791e611432c871fa164568409ea1626f86a9d21d25283c8b71623f4549b21164c85491e699e2196202538529261265a8649b23d423c9103c99618c18c659122742d8418913d4498992dc23c4c9421aa798798eb27c26423846c9d1643a5031f61f45097235c3b47e87b1be23c2d83f1b21dc508d72c4f9)
(k 9 25 0x2b46489f152344f11be1de3b43cc9317a8785e90f1b220e348991d638c5c9ee17a09f3cccb12674833cf1152284488b11a63443b5070ad1b63a4d90f314a26c5e8df45c5c8e340c41c8393624c488e11a620c619b217a37cb910343c7887d8758fb0ac791921e224c5e9e617a748498d30f23a4839fe38c2f46c8c11c628478a2e728568629da2a45c8dd12a344344bd44c40c5e8d11c28d8913245e8ad13a2d444c3c982236508879c21c2838490b21b64c8a90e12e445c4f8ad36445c839131727d8688e1132192264c1152364ff0bd1321da6889f08b2b4508a940c2a45e885132274818549722b44f8b53a42f4548a116a27c4c8ad3c46b9ea11b29c29d131fe33478840ca72d446c47a0e1ee8788999e14e24c5090f13e2d4c50b71e22845287521e2d44f9da0991e6498a12c41c227c7b96e6c84e8ed13e126244659ee13a4aa2e35cf90768b118e23c6b89941c2dc29ce10ff36c4d8cb1c6878768ff1d630c5399e3542f4488ad1522744c8c114e2c4f30a71521522546896e10e588bd11e8982544fa26334878e114a29cf909f17a3cc4e8ad0d129c588f91322a43246e89b3a51b0d913a46c244bd05927c5285b89213e18256912264588459e213e2c4f915223d1705e8b7364838e91da46c22ce11031c264853a261da29cf92e4fd04288d9365b88d94a2c4538549da3ec3fc708b72d41428d9f21621628da061032dcf311b1f65686d8b113e33c7c85aa363cc56a262060d48d9130b22c45a8294588d64f88198a3647d87e8d519641c4884e9f6324a70930c929cad02e9362b47684d96e3c4a109b1622b45291e14a2843249f16254a2e0c33b43b49b0632a48d8f70a93843843d4ed2dc2b44d8b73fc3548d9f20a130c2a4db12632c32ce30893ec46cf945c3848b91b152478d743d01)))))))))
(br 69
(br 119
(br 89
(k 7 22 0x4b10e0967a8ad1f610e2e8648ad1cc3487d0f130c3c4548751fa4d8df0fd16e4888d9c215a8a84c8951be2a44e8914242dc748d31be3f50d10b20e75837cc316e244348f91263550f095152244818558c343c83054895324879ee0a91c633cc93fc2a4568b70ea33c6a89b15624ce5)
(br 138
(k 7 18 0x2d49913e186264ad11138c538618810fa588639560ad16c43a261131cc6e84aa320de5a85f0ab3fc8510522227c45cb51ca3fc930d11223847c9ea13a1aa558b51627d8558b115a43c2749342c244244b526c0fc1d84d13e29c498b11c242c3349d0b51dc899720832642224996a26c4f83b94e2b47a91334c2b4828811a23144a82d9622d47a85a8ee29c4d8ab3ac14e668718914244d8f51d63fc162858ff1a25587b8a72e503)
(k 9 21 0x1da549e22747d8ab18e0e12dd131c61aa8d8d30f143c3c5170ab12a2145b8ad13a2d4358a11527a85590f3a424c5a88d9b215a7a8569ce45c659f20a72e44a8b710a1aa314428950be21c618eb2c42dc3e4ab1724e821d1317214e8d9172b42e4991131133fc638f126cfd11b17229c5a84893e21e46ca111b0ea568538ab13e2844da2e15a26c8107686118a274731ea38c609528085b8ab1422042147f8c713627c879da13e3b4990e50f93144a8fd2c4144a90a71562dc4f8a93d43f44c8f91da2a45893a1522dcdd0350da2647c89d1ba5a83d8eb13a31cad42429c3a43c4992dc4a8719522d45084e876a2e558408f126c2acc74142dc548951362843f48b8e52b4408b50e318e3fc284b909d2d4ed11b0f92b45b9ea1d62d47f89b13a27c750751da2744a9561020ba4e8f11f22e4678dd1d62d4b108b99a19e5a87d9722841acf51fa172559aa13a26c4f84e95a13a5a8e315282a321422144a8b512226c1ec5591b11b1d4a704e8ab244b711b16e2749909916a4f83c8750753543186193a1aa349130d53f43e4991c25c84c8ed0514645b9528684a85b9220f121c488cf1022143e96218e3547a90514e4048693a126274868f513e8c8408c71e23fc8696a0b53b45b90d13e4c83c4eb0fe38c1f5030f12d48483087313e7e8810f93541ec852b42746385d1da1e22d4488c10f66a8ff21a5081a4b50fa2b42d49d1fa07a3a9032e43647f8e10c13d4375090a70ea788f70ad10a638438db2d42d4538ad3ac274589be10a2d49b46d11)))
(br 114
(br 89
(k 7 15 0x11a43c932444288920621e1ce2dd031f6568638f71c60933ed0f2542b4d308490d144368368fd3247896215a5a80ccfb2064d83d8c111e214738f50ab44c8285b88d2b4a907a95a1fa48854a06418468951623e4748fd1c66e87488f1fa2dceb)
(br 117
(k 7 17 0x10721a30c2a51910713e408539c63fc2c51529c548e322a44c8c86e9621524aa222e41ea3d9560f631c468b10d921c8483d9562e4ad0a91620ca5691e1961967c8cf063234588a10a72f42f4538a915a888d13a41fe548fb2062e4b70e9172222588ab0c52dcc90a90f62845c88f08f172568ee11a2c44a8ad09e184fd)
(br 129
(k 8 22 0x1ba3e45e88f1a27a87d1da3542dc285151a27f8538ab414838538a115a8881b8a10ab2a46a83695a1071567b8df0947c85b1224546e99a11e2ac658df16e2b4838f10ad355090ab14237c7aa1a1423b4648bd1625c821cb91fc2e4488f50b14342dc489fe1fe3d48f0a73e46f936156284488df10e156618cb0d217a3e4f520e0b73fc9b0b710e2f45690722e134b909b0ab2e4509053442ac7f91e8782345e9526b81c4a70a72a4838df12620e5583983e8cd38c478ab2b439c7f86912258a261262b44f8b70ab29c6b89b1aa2e4fd)
(k 9 23 0x3987690218e3f41ccf71ba4982dcc32e437c8f0549863dcf10639428387b9aa2261ce5490d17220e2f4b521e16a0be549ee1525b88b8931ce44c6f94e0e23247a88727ccb06b22641c588a13fc1963d470905222374f706320a7f8fd1f23047390726c1524546e8f9136619ae16e1624987b19245c3dc548b51625c837cb92264247a8e621a226398b9224224f93b5191cc8b9130f63243688911337c5e8f922a7884f87b22637c438b72042d45c8ad16e4784543da0e14c3391311e35c428d516e7f85c8b116a29cc705092627c2a4ff0ff2dc14cd522e879f610a464878c322641c43c8992637c44ca107ba26738f507f162184448a710524c898f90b1126879f61ea43c898911868a84491709344cd705690744c418631fe3b44998e558478478869261cc31883186658ab33c27c3087e95a1ac3f8ab1ba3fc1365c8ad1fa15a6f87d96e3741ac4993e15a2e4c7404404508fd22443c214b916e2b4d90730c32042490911e4345598a226538204b51422accf0810891ea374f115611e5c878a1244c1ac6088914e7f95212a18a3847a95626c5b8a7454db0659722a45b8ad14e1fe2dc8391943458841d0916274884a2637c1ec2dc8ca0e17c8b8893ec2d4539f208f42429cf921a1f223c408c719e444e117217a3e44791721a1cc21cb94042dcff43c1fe548951262b453a0a1f20da4090d0be16e679173b427c41cad16e0da5386385b2c5150b114e2b4478b91fe26cfd1151c23fc5b8cf0e623c2a4408ff2f4868f93d433c2b49f1622547f8b713629c29c668fe2a4f134c212498ab05591e8b90506e9622b4a70b143424cb908d089122568bd1728a88696a117215190911722147e93e0ff4445692a0a208a448cf19617c4447b1da1125684447aa263fc5c8cd3042c4dd2a4e3))))
(br 135
(br 117
(k 8 26 0x1a49d1c6818ff0da0b71a4c12362ac40cb90d9182538d71c2445031562b440cb720e2646d838d03204478819063fc7086d1541dc538d716e3c88190708e35c5b8a70da1e4192120ce1ba8d8bd0f510e5685e8a11dc4a84188929c2544e89915a5b8508ad1da3743d88935cf10f11ea1345e86511a16e4a85e87514e254469b20691723d45e8b719d0313c35c2c4568dd17a78882a122364a8568bd1dc41ca70cb2dc610dd11a2f4568f506d8bd274274ad112284444951ea78841c5b93a848e6055444508692262225e8e321a3d4448b92d4284538b7156034618310ed1ba4345b8a73c43081ec318db0f4618870aa2dc790ad21a3d43b90516e29c609b26f84c8a10552c44d88696e2e42f4ab0a117a6b88894e1b41723d40d2d5150670c341c4791b1be2065b8b52cc1ba235151da0aa6288a97a2542783d2121b4f7)
(br 111
(k 7 13 0x1152b45ea322dc2b4154750bd1845c87d8fe22a5895615645c5c8bd115212569320891265685d1a2234224bd2842c45c8b74450915640c41c8716e24441cb90b942c41c62a2617242c830e33c4a70a710d1125b8a126c2b44987c92226cb3)
(br 99
(k 8 23 0x7c91a24cb512a1ec8384d1ba2f41950d2322b4374839b21547e8561c221c2a90b13613e6d8509fe12a304408fd2e43fc508d635c24cf51131ae2847a95a8a88a870a265584f8f522645c7d8589c62163ec870fb2ac3fc5a9b64242b4d711714e4d9e20912b42f4a717217227c930d32165087e9562322b4768da0f51562e5152741d25e9363087185697234c7d8ff1ea35c234488f51ba8990907a8e11fe44c5536444cab0f21b47307b16220e558f91da3fcb308498a2545687520a3d46c8790322751b)
(br 123
(k 7 20 0x3641907a7084b1ae3547f8250ab0ab384478d71aa3fc550da0bd30c708dd1ae17c5990a184234508b1152398374750ca1b2284c50d92542c46e8da2f4f10e10d2184399a62e40da254d91522cc9b08396e2cc538ab1422e41e8730658bd094a91e28484a8991622ac5c82b0aa0f4399fa09b1847a8b904a8a891)
(br 105
(k 8 21 0xed0d517c8c88a90313a2586b9fe10220a6a90322a1944e90e09623ce90538a915a7091913e06a439c60b73fc284d51021aa1189d11e028848811fe4d86e8b1424868c32023e4309151b47e87913a3fc818e607f9ae254628731fa848679361622b5150e130c4348aa2e1f6384b70e129c410810ca23c398e313a3fc4da261b221421c21c851863e5091fe1b22f46595240c190c303d9da2cc838f94246d88886a96e29c549c216e898d210d4047488996e3444e85b97a0e67e9032e42044789d152464384ad17a354274b70a93fcf5)
(k 9 23 0x2c4898930c51565b8bd0f91ea21c7f93e10d2acb90914042ac9502351b162869421962e4898bd0fb46c5b8c529c354354b117a3b45ba321da254628db1f22e42dcbd26c22430cbd142828588d71fe38453a222260b73c4e10be1f6438911032e46b95a18638c748f11da1da898fb136599b2454104254568a13d48a85587694e2dc6d8ad38428456a0615a284349ae1ea29c9b0e90f9354718f50a71663a8368719aa8687192a374569221c23a4678e315a1fe768869965c82189509524c588e314e1ae3ecad0e3235133040562142c4509c22cc0c8429da1967a8588bd3e4214e315a17a214fb0b31563444d9ae12a3d50b09e6ca120d91ba38c374c3226488589e23b42a82a8d71cc3c4690349ae2448705e9e22366c8618be1da8a8dd1033e4f505e9ea244599361963f4719132e433c5b8f520e32c6b86e8db3f4718ed10a8481a45b9ea21c40cb91621ea2e48a9220d220c3386344c4d9824e87a82e87510d1ba3d49d0c131444c9515a7887a9d2182768468dd1ea32c568bd21a0db1ba38c7a87a4ea123fc11a128b70ca2f47687515a0348623d4f11b633c4d8b9274d906b8bd11a158ad0bd14e2c4748dd1ae0944d8b92747fa0654821ccf1f21e47f84888336c42cb90a91f2298930ff26c24cfb0fb32c7a8454498cb0821547a9e23fc868708ca3187f8cb1aa3c4868b934432c7d91e10936c658650d74345ca2611e1e43b82090a2e424c65a261a45e8569ea71838d092ccb5))))))
(br 128
(k 9 19 0x3f97231c848eb1be1926c87598a3f4789ea2e44687a875a225b8438db42c455050d720a6a85c9f23b440ce72741b64e8e71fe33c709072324885b8f71ce3ec8184ea2e41c858e121244c9f12622a10a5c8f71c2172839111223d4304214b913a8b85e8b944c2e4758bd1b23c4ff29c3643651b03d19a3f4931d62f40e25e98616e2f4b910717a3ac8da2a17a2164e88918a2350306d38c1c47e85d13a46d132ac0ac6d86d8df0568d8819a617a788428950be8484482b3dc3048d8cf21237c478353141ee8d9113ac2f43f8e119a0dc4882b1e23ad1509517a8c85e8e708f1dc214a71b42e47f8f11d64548884989f20a8d91941ca10851ea39c41d0b22613a8888b996464354539192441a64386f2842545e8e7112464509d614e7187c8bd30c2844a87b10a3a4930c3226126858831724f84f8f917a2543c5170892dc9b2d40aa758b911346c154b504a89645c5e9e216a618788be1be2d4758bd18617a788e61be7082d4f912a10224d173342d46f8f5244254498ab0eb2f446c8d3f432c6f90b1f61b475a120da3e45e8a71ce11a4249140cad0ad17a3145585ea0a156448559052043145e9052122ac9d0033d42e4ed0b913a3c455a1a0ab21a2f89d1e220e3d8099820aa1d4114371ee13c359033ac414891cc3244087b2222f48f05e90a254468f514e7f84a83d8c13d44284f8ab4342b4609da7185e96a1ce4648690b0f63844f8ab374a9)
(br 107
(k 9 24 0xd11523645990317a1020da0d64f93a2361ecbd1fe4d8d30f641cd109d2cc2ccad0b32ac2b45e9525b8839f217a2647e8f903b0a5110810da3e4689da31c0d146c6a8b32dc5085b95a0da4f8838ad17a142264b31bc102569da15a2ccf911b3fc4d0ad12228427c9d09f4542a4fb119087444990ad3242a4ff1fa13a558be16a2068c88c8ab0728384e8a91224643e88516a5e88c99a3142acf50548a146431c7c9563788c9173b42f42a50310b4241e4d12dc40c2ac54a2e3e4449fe1322a47e88f1363e5111c42f47a89f0f52cc2cc4d96e0c540c8b8bd2a427cc70a916a16e4f8fd34441c428bd1ea3fc7b8c72ac3544f9f2418388831091d646cb7083244424388831923e49d09f17c1c4a10f50be54820c9d22a2447187a9523f4ab36c274488859522d44d89f43442c638df1b23c4758d51152ac5986a9ee11e7f885859a2a8387089b16637c434f71e21667a82f86142c2b4868a936d1b0b716628454a220630e66d841a162cc618fd45c4445b91722a2b4fb05e8e14543c4b7212698599c61667c92a15a1c65990b1fe31c38cf706f40c4549f1b618e37c7b90d0f71dc2f9560991668196e3ec3fc2748696e6992610916a3f4548bd45c7b8d10a117a3f88284493e638508bd454444275051da10c2d4890bd2223f8274f11fa8b9b61522f48aa061521445b8ed1422745584286d26418c4c9a28c84445e95a7c8608df1522ac5ba1a07f09910cd91122d48a8ff2cc2cc8a8fd0b717a4e837cbd31c0aa5ba0610a7b926898638db1f242c488599261665e88d8b31fa3546f92a1f23fc5e8932265588890b0f623c5b93e0852d5070ff1362ac858b32a421a5b8a90d92ac2d45490d39c2648697a224eb09b40cdd)
(br 100
(br 111
(k 8 20 0x7d8a704ea062b4428c13a429cd51da3846888189d2223ac769f207329c6c8b71c221468a0a1aa0ba32c9d0aa1f45c8910e720a21c5ba3617276a3216e29c568bd3c429c8984393a4146d8c31d61228c84e91e24c7084986394e3c4ad0b726c374993f411e558991427b82f8b118a3dc478769e215a6a8a717222229ce30e714e2dc8ba361053ec5e8d11ba7c825442a322887b42426442cad17a18c42cab14e2dc2849b0ab14e708eb1548285f22e3e47d8f720646c438250f226c848e11fc29c5889d3f418c408992e410e668751323845c88323515)
(k 9 24 0x8c91118219a8283c9d20c28581b84f06ca2e2f4850e67d85586d0d91ccf909517a2b45b91709e7884d8fe1ce828da768dd1b63d48507a90a3c8f922216c7887f092678cd16e464508b31621ea2dcab13215a7385598626c2c4ff365030931622b43c4a71322363f9fa0b61b43e429c6d0ce2f46e84f0ad0ad29c508991ba819b214e7e8f14241363f8609320dc40c670da36c848f118a8a86e86e99a07f45c73a061567c87d8f91ea6c84791b0921ea6a8b91b67e86c89f1562c4ff0628563745e8fd424911a2071a122e4fb1d204f364f91da20a3547c8cb0cb3b439cdd11914e7184d9d22e5031a210344c7d8849b639cfd07ea262e47190919a8a8858c316e1fc8a8fd0e61f4888e906b26c1fd093c49d0ff06119a44cfb030a368588586136c2224a89915a2c4f1066a364444289d1722442b5052327186687a9e2414444828f938c29c4a9131822148d8991427d85690b2323f4db0e310a3ec2b364334788fd1322b43fcd511b1fa6da121f6212738e30b13fc730709ba2267a8d11aa3e42cc8989339c768e90ad08d21c8990938c27c5e8b11561424c8a71661b4fb0950da354688e90bd264384893c51531c3144689d0fa44415a8a9191541fa2a9fe0cd172638888fd20642c550d43a4451030fe42c678ff1ce3287e8669ce304470738cf4547f8558aa338568a111a7a8568671563d430c871d4264568c518246c7a92a1562f4508788ed1f64443b5192b42ccdd1dc40cb709f18e284598b7414eb07f8f11ec6e878a0a2cc2b47a98222e7688d99a1ba3b45585b9171cc65a0622246c444e710e232568b73ac3fc6e89d1ce1ba598f11da2b43d8eb424a90851aa234499050e92844a8849962f417a8d90927c7e849a2226419c3887b196538748fd11e2643f47a922126889660e232c468851ba2f44c88f1da548254cd2122147e8912e4f7))
(br 86
(k 9 19 0x46c858b1172216708328d3236164588bd3c43c5130c71d614e42c8b8bd0e641cd916a7c8789033b42e42f42c50b1f6558b71862646d85c9da216708588f906a1e25e8db1da1e22c85e98a1127d89944c17c7891b45cfd0c1112264548e9414274748eb0e71f2558b90e731c7d88281ccd93e4858829a63846d0f90ce45c7b1031f232c7d9aa1aa24c7a8e70f228465a0e12629cb542439c788619aa1fa828d32160fb174e90df1aa2f4f50788f6768748f11a639c54a0e1da2c4eb04a9da24c31cd517a6d8668cb17a2e47a8b53e519082836a12618618aa2063c47d1f2106748718df21c2f42f4790ed2c4448a116a3a4eb0f91d2284cd0cd0a73a45e8e32443a4508913d42ac438b11da414669822062145e9728a91b3c4818b916a2a4244c10ed1aa7a8e91fa00d3c48d8d50852e4d90d93143e46199a1961527d8eb3842a48a8cd1e240c759c613a2d47588a9826d87e8851c63c46a87f34c39c4688b9320d64f821ceb2265e9070e319a858d509134c6d98e8883b43b4e73648a8d50e933444c1e51720a3ec7086716e3b4df09119a384d30e71ea384b50871ce2c4558ed31cb3)
(br 79
(k 9 24 0x6187597a36416e58a221113ec5390b384444fd0d31c2828f908735421c538b71aa658438a716e818339c61a63ac42c588fd19a4251110b3e4559051aa638ed10921a4146a8cb2223f4718671f22364547c94e2ac5b9b60ce1964448723638c7d9030cb1fa46c748e31aa3ec7094e3b4cf0750d52c43583a96e36c8a8428bd224454930f53647c8e30790d1204898531da38c2c94e0c62f45ba064145586d91516a29c889091d638c6c9131133c46990e7f86d886870a0a8d8fb21610b3d48298220a818f907aa36415130a94440b22c4c71f240c4e8790932d51509d1522d45ea120ce46c3d9090ba1c42d48f0e640ceb0b110a274fd0e91f2234828d51fa3b488a3223640c828bd2324247596e738539131861628181e4f11da464738f51c236c848b9204374444e720a3d4768e12a41744185494e4445ca1a13a364489f20ea29c3598e2362148a8f516a2747e90524d0730c758a11c23647691120a3d48c90717238c3c47597a2322f4a90c51228184151b31c8990908314e44c4ca1a3f47c8ab3dc17a7f88d8fd41c7d8f50bd162212549c619e3fc7190910a08538cc70913345a9d219a19a74a061c6384899ee19a23c438f513a6a858863a362d4549191f24247b8fd39c0fc618ed20a698508cd11a3d48291936517)
(br 72
(k 8 19 0x1071ba0b740c8391b216374e90e938c3745a8cd1aa7f86a8b70b73a46d8d117a7d88381b4d511a38d0917a42c424ff236374e11071ba3fc7da321aa1562e4589ba7c86687c92a2343e8bd1ba7b839d090d92122ac61a3636c6e8839d21f68585a9c613a212588b31567c821cd918e7f8508b30df1664a8ab3dc2cc439521ce29c838870e73fc5e8c508738c5b8f740d0d29c898cf1a6424818b517a3e48c8e306796a2f48990d2742f49b16e2362dc6f96609346c849562a4f50cd0e731c708e903399a31d071c61d24e8668b117a354f921222633c5b8991c23546e9090e936c3850717a18614cff1c65a839913166182498499b6166719f608f0f63544c8e931c718b53dc38c748e71b681a2a06529c24d1b13a44c7c85392a2225c8628951f28c8889192f42e458a2a14e5b8628b72124d845c5c9624c85e85e8d52c44c8f92ac1c4418b72ccfd)
(br 65
(k 8 18 0x2dc8586a91538c444db0d941c44c858c741419c6a8c11967882c4f116a3b4718f909b34c445153fc2d4671824a87714e1b283905232314559d616a4547c8c50ee2dc638ab3a43fc6184a8c53ac4d84a8c518e354e10a91566684d89d424e709d1172a44d8a716e7a84e88291516e38c7c9072ac4d8a737c2f44c9171a62742ac8589d2e48889b0df2dc3acb33f445c6c8c716a12a839050e112a2e46d9fe15639c7189d3f43e4df0618954348c8ab3ac2168c8ff15636c388d11154445a9e21527a8e946c2c45b8ab1723fc2a44d89d212334e71ea818738709b22a462903119214f7)
(k 9 25 0x1150ba1b47f8768fa2a429c608a91ce6e86291a12a6c84393a2364646e96a16a22a65865911304478e943426c1968a92a314539fa1fa2f4768e10aa254608d907d12a3f4f10d513a2f47e915424284b509d16a2f47e9d21261b4758fd17a1546c9f22123e47f86d1fa3dc758b54642742e895132354284b5182868398ff16a33c6f89d1ce5b8964a8a718e23c8985911318c8681da839621da868db0fb2f4709721b6172768fb1c24149905c8c6364890e71b23dca90630ed216699d2162274538ab11134cf9053226284538ab2161f6548e946c42c738632368c821cd31ac152308b13fc12c196868de14e3d88a9561f2438b70b536c23455a261ce358ff1cc4644788c952414538ab22a718838c516e2147f8b530c3142f48709510e2850d1fa2ac6190b1a24148c87696e3a4b319c1842dc9d21a1fcf50b122a2cc7090522e0c33fc8d9d234c3fc759b61fe768599151fe7a8829be0bd162788d50a941439ced1fe868549150c1162264479e222a7082dc931ce768709be22a24d050c116e75a161721267f865a2e2cc6f8d309916624c7a8a919e2e50b0b33846da221151365889d0ed2a4454550b73d42d4cd0b12ac434c7172838588589e218a5485c93a1c25a88a97a21a29ccd0b70eb29cf50b50eb2e4ed0b74142d47f9667d84d8d313a46c444bd0e929c2c4ab063156448429321fe384b33f42c4398c31662f43d4a919a2d4558b90b324c539ee3a819e42ccd1723b4750963e47e8558339622745089b0752a42dc2f1ee6182ac751b62a4668588ce7f88a8a720e2dd090e744c29c3a8b720e758559ea1d67187e8a945d03)))))))))))
(br 89
(br 63
(k 9 26 0x1be6a99a3cc7d8f914a244708f23ac334234d512a214778eb424548849e214226c528c70ad35435452a122a4670428ad424798ef1d23acc109b1e230c758911521aa84a360eb3349d0e31d63c4bd08f12a2944e9ee12a294428c9112274275191e226c468c10a512a214f70a112a2744685094a3dd090879425484a9c2768404d52d41cc234ed0ba3e43ecd91c21c2234769262f42f4890e12324047d9091dc5a98a0790b7274609220eb274838df19c1e4c915214a19cf70a52d41e4488b513a418418671228483c848a12274588e11822a45a95a2120f66c8930b1284950b122224436c9335c244424f310612220c8511e0ba384798a11625b82b8432b5134341824984993a44c5e84e90a1e40f68790b3342145589b14a1d65ea122025a8809520b1274498e32266c84984090a1e25e92a6e82d49311b16a37c769821da4e8a90933c4698eb0ad0a515a338f32362542dcd516a1c22dc6a86a5084a8933dc31c31d1313a30c314911522d46f90a2262847c90b1622b42b4910fb2d4d909d0b729433ca12321ee3e8ad08591a3ac3e9ba1f65a8ee14224c46c8513615a26c499b22447b8eb13a81a2a126214568ab08984295a8d8eb14a4683ec8d16a294758db23c34cb108990a548558bd2243ac5285f0ea30c4043896e2c49d0e11561f23b479a060ea348cf1b22f49b07d1c23cc5b90919a162428a5254e511b11b2844d84d96a18615c3e90b19e2dc668a52742948309317a33c798a123443c1eca119a4487b85489d1ca8d8b50f63043ec4114a4a84a84694226c4ea12828244ad091214559070ab122528558d71d62d5030b11565e83aca51622062f4ab23c1d4558cf26c0ba3bc91364244669111e23847d90b23631c2c8711ee2b4728569b219a38cc124cfd)
(br 78
(k 8 21 0x278df0df35c2185e8c31ae3387e98e1267a8388b51063bd030e50c30e47794a16a3f47306f0ee1cca90f520a4549b1d48491710920a46c4f84fa2e2ac58845cfd1ca414779e6186414568e51222c5110d11b2858418e71622ad150ab0e640ced17c26c5285f1ae3ac679a64343cc2447a9ee2ac6d8549d61be45c6d8671de3ac79a360f73acd309b09f1366b87291130c8487591e2ad032dc2447588c8911de3f4244b73c42440dceb18421278936212214a51ae06e10a338d916e17cc308312226c528d72122184f0eb14a2dc2789b122818c707908622419c911a28a8d30732a50f09b1ea2441de8790720a1de7890922a8d8731ee096136879a61368183788d0ee2944f8b717a7583bcf331c1cca908da323bc33c9b18e424549b20ce0c43b8c71b23d45e8d515a8599a1e24246a8cd23241c6c9112022d44d89310f3b4398bd06f0ee4248888515a7a82dc7712682849877434a1)
(br 84
(k 8 27 0x1b619e7f8951fa23c38883226888893944443d86913636c2d8813b4244ad0c94045884490d0e61a4c50fd1ca232324779ee136769072261c6758c71a622e2dcdf1b61128090a067394b50ed2020ce7284ca061dc26cfd3041be2f9110ee0d25b90b0773f4f108521e35c6d8df20e3ec788b52063143e9130da2223dc6f8854348a8429da404d11150c707b3dc4d8e63f43687921213c2d99a0e62543384f0b626d0508512a26c828db2162c44c88d37415a1cc9107e9227b8898ce0e64d85b91e12a6683dc990e62b420a398f72551b0e52d4d90830de1ec468d90ee3744389b3841ec2f88107b1da468488ab3344044a8ea15a438c30f11ae17c3a86e95636c993d417c418850df0ea4448d20221c4a83a9120f636cad11e1fe1dc6d8ed20a3bc438732067190739c0ce7a8cd0f53b43d5030c10ce8688a96a0873b46d8b734c19c1b84f4141dc818ad0f615c688db424a1)
(br 90
(k 8 21 0x6a9e2498c519a33c2646a9b23fc354e1056907455111111e25e86a8f140438c8d8c71d63ec2c8bd3f43f4dd04f91b24cf50d50ad4541e44986d3d41e4fd17a1823d4dd36c84818e2f8791228d8eb1fe1fe7183aa320be8986d8d514a3fd0f2127285688f2022541e43a90115a4988c89315a1cc479227c83c84a89f1cc1cc370790c478867a120e64885b09106b1e44a9ee22a69a2e0c3244419132022348588f1ae3644a8808670d616c8588f12634c4195a1824f8d108089311ca106b18652a1a11a0e64d8a50ce2844349904f2550504188127c5688f1362125285e88f0ea4c88d92609f1e44c8a53f427c3c9ee13627c758a539503)
(br 72
(k 9 21 0x808608e918e404c510f22633c70880a321f43a5171a242c404638eb4447c99a19a5684690f1ee1c2184498c521638c639031171e440cd33341b4628e3162215094343ac5b8e923636c698df15a1d637cbd1c2212688c73d42068886186da023e41f4b70df4451b0cd17a2b5191030be2dd0d11921a7587d8df1860fa7ca261133ec3bc471a21ae4d88d0c906524c588cf2dd0f0df15a3e4708a51a20f52b44699e2c4738bd10f0be80a1210d0a4228530c23ec5687d31ce520643c899171d65b85ea32444858818eb314434e90bd3e41ca3e8ef0da434f511b21a3d49511b0792dc638f91be668628f51ca3acd311b0da3ec7295a0bd0ac4a8ad1ca45c27c4300e43c2dcf70f537c2dc478b11ee3981286e849b20851a20ca5b8f92166687d8b71743944d0b745c23c5b9ea19a2dca512a2f46f8991171be3e9e21de11a21444c8f1e64444c91731c7887a8c7236818ad0c722e6687286091a2545287d19a7b860a1e1921cc790f10c28483710d19a35c738a115a13644c7d98e12a788ce21a234214e50ba334334670f21f4eb4543ac3ac479c615a7d86f86b15a799150d31ce858279823bc1a65b8d709e8d815c3288f37d1704999a4446f9090cd45c6089911b2347288509b3ec324b114a11e2dcbd3dc37c8689f13624c4788340c2943b91706735c24c5e8cf1e48d83287914a314cd0673c414cc122a0372ac2d8d7212304f743cfd)
(br 66
(k 9 25 0x3146a8b1424748e30d31de38c16ce90f3374cd1e245c668d104a41cd32320dc818ef1ce3986698e1360d638d1b0db206848373d434c40ccd10938c448b13ac3cc4f90915a7684d8ed11a8a8688b120210c69850a1286826c6994a2544c86497a14a8a8b13dc1a2434888339da374cd22e1aa374c311a1a236c588d51e245d090cd3bc0ed324cd1ee344848cf16236cb70d11da30c3c90d2126291543c3348182d9360b67f822a122263384089534c19c44c5b0943cc40cef1da1cc738da0693fc34c778f31c641c8699a0a643a1e08d1ce628611122c413e879da7587690d31c17c3bc5b99a26c468ed3dc4244d87d454c10779d634417c5b8cd4247387589b14a1366989340c3ac5b8772061e48481f43c4648d8771ce2784489b12a1d6528f10ab14a1b85589f15a8d8ce07593e3d43e8ce1825b8771ce2d86888d13640c3bc46a362dc2dcbd1627b826c448d143c8186088915a8d8b14541a28d91331ce51071d61563bd1b07d45c465130952c4568439260fa2549b0b10fa4c84a84f875264569ea16e26c6299a1d641c779130ef43c1b44aa36424699426c8838f70f74242c8831e63a47a8ad0f213623ce518e1262644d9b21361ac3bc5b95636d0d0ab13643c2d8bd0fa21e399e203e16c7987b87930c3dc729360f239a2a02f3cc2c88314a758378b71b6699be09337c1e47a8860be848f70d926c27c4d9ca0e66985b8fa1a65287b8793fc27c5b8b10be758468bd14a2b45599a1321b43589331cfd)
(br 60
(k 8 18 0xd316236c2f4fd0bd18a2b44a8e51a6334d90bd1f245c6280d0ce3945b0798db1f6404b70674648486c8a126c334fd0731422f48b9a68783150f19a1b2728f1162224394f71fa75824c611be36437ca13043647a8a11261b23a84994a0ce4a8628953ac3f4f7093394c707f92644c438d71c23ac1fa224f720e4245e98626c349091d64645ea1e668670e617a24cdf0b72847d813e1b8c51c226c5b0db1b47e827c3712a3f4430309f2338384f537c2547336437c668ad1aa13c7a8a112a63a361321f44787a93e24c314811421fa528698991fa5682dc992f42044188f0fa44c628b72362b45e99a8187e849862932384384a11360ce4a9b20ce40c5091715a37cd30a112a7587a89e12a14a7585688911a6f8509a6304284678b613c284758d920e3699a132192498d314a7b8528950870a60a66092634c26ca143d15)
(k 9 22 0x8719c364618d12123947b8430893f4cd05b184758f10fb13635c689091a63ac6c903095284c108d13624c478c737c1be308a11ca4246c84d89914a3f44a83fc750be1d234ca11b416c849d61622948882f8670b6189ee0be38c508369b27884d8a50863dc7fa1e0ce2245090915a234cd0ad1622944d9ca45cc70699422642549b30515026c5b1152dc931aa34c439072222848187288d12a7b92621c6b8d321215a818a110718235c6490915a2541367b91a284cd089142204569094546d0a117a17a2dc304951848485b8b6758478ce0b61262246d2062b42786709b34c588993f419c11a1ba4a8d5184838ad0670b63ea2a1c219c2d8ad2127e85099a638568cd06e3dc1b46689e31c338369320da5083689515a698838811ee2f44c8ad40c254f10a106d25456a2a6c81f4c10b71b41b49b0c10da26ce506d0fa7885b9a620a2dd0f09b0da7586b8ad364df22e8d83244a8ad23637c27a2a39422a3a8b72262846d09f14a7e87089b1be3fc5098205b46cf1037c888950a646d1516e364310c2094609d645c1b4f70a12361824789b40c2b45087590e1ca6c8568a131c234408c120e3549b07191a4788a8609424aa12103204508638a11b21b5151ca3c47e9171d63dccd1031022842344d88f0812543ac890ad284d308715638c7b85081a45cc743c73))))))))
(br 77
(br 117
(k 9 22 0x678c91562648a8db0769821be85a061ea2065a90d0a71522d5193a446455a0e11e2648389a46c264338f70d71ec5388d8a713a37c648d73042a43b4b521c36c558b523c42c58a0e20a11e7f8cd2160be234db3a4d90f513e3fc27c2309a424858691c2226558f723633cfd0768752ac528b116a16a4f8558b53d4464e107ba363b46f8fd21a44c6916c274338870d244c8d8f70f529c6b9e603f1da3fc2b95615240c638d72642ac549920ae5287f90e0c13cc7f8c927c21a294538871ae4144fa366782d44936c850858f615213a159e62641ecc71074543cc869150a741c851f620218c868d13a4bd05889f21e092558b91be274134cd0873fc478539f21582c86997a21e318ef1524147f89f3ec3dc538851522f829c850cd4147a8e513a1124398e20a3947a87290129c648b13f429c5e90b2d42645e8d313e2165a8b90fe244324a9455111e62b91b11241c6e8b90570da204639fe1e6404330751622945ea1a0ae3a4294cf11e8c82b8798fe19c1b06719e1f8529ea1de2c48c8b518c33c33ca50b93cc7f8de16a2a4728bd21a3cc678a718e3d8588f317a31c870f309e19c878b918e10a7f8f527c6f9960899de4286d13e13e888d719213a7c87787b1227a84f86d1da1d4648d720e6c85c8f339413e898cd1ca14c334f32042148a90b14a4045a83693a3b5032dc40c3c8f70da18429c728b921446c730a513232c7f0ab16e2c4df0bd0be19c4285c8ea1125b93a2161928a8590cb2f4910810762f4324a5111274384b70ab18c2f4a70bd27ccd02f8c614c398b92d4e7)
(br 105
(k 9 21 0x8388f1a244cbd0d52c43dc8994a1da5a85a8d52743b4dd0a91ee7f8f50b11b25c85c8cd0f52f42f45089f3946e8ed16213e21cb50bd10e3b45a9171e625466952808528c51423dc7689117a0ea3b4509b237c25421c769ca3dc608bd2d43742d4ed2a4294478b917a1f23851b0b5354cd0899ba58a321da0ea548bd1ea3847c9e22022944f8b11113b4e514a3fc478c722e254838c52a423c8d88512a41cbd11935427cdd11118a3e4808b11da5a86e86a9ca3645897217a17a364b91032d47789f3d50908196a27421cb122e0928c83595213e2c4750db3e42a4cd4142c4818d90f927c768f713a7e82745ea2e172438c720e464628d70fd2223fc7c9131ae45ca5036a364f8529ee1aa3a4878889fa588df0b13b42845e9110c31a43b47b0bd1bc3a952868528b911717a2a4cb09927c508608992224786b0bd1ba3d46d903226465070ed222304b50b514a6a86a88190f2028893a0e1304d70a911e11e8786d0fe2644f9190b613a27c7910e7985489d3ec2946791320e13e788ff1f6374294ef0a53844181b8873cc5aa360f636c8c82d96a21c4e8f337c1d44f8e11ae7ea2a2121aa8b86fa360ae45c8713a2941fa2fa0e19640c42a1a09124c46c8530c24c428d505f09a1e452a128c8499721b6898428f11fa454348f73840fa5486690a2444ea221a2384608931962a44c91143c0a28788d8cf17c4c8cb3641e6255193d4a7)
(br 90
(k 8 19 0x11b3dd091ee4f83992a2366388b9ca1ce76831cd51da8388091512a44c7688716e6f8398ed1ee5e8478c720e1e27b82449313e8d84f9062125ca1618e878528ed0930e66a8b13bc254418bd1ca18cd70a52a4670b62e42f51322e3bc6e88a9ce1173dd1b07519a1b44a8fe0f93dc778b913c8584f8ef41c8787c8930622741d91b21618c728951526f9861a22548c8f71ce0e624c284bd23220c6190f0ea1ee4c8828fd2c47f0f71e2424828d23042545e9da142142454873bccb02786518e2e46119a304789090b720a3e4168d51cc838808e51da344858f91ea7e8658e717a2c46189f11c4445b9ae818658688ce3546c86589e1cc43d031033940da158a9216619fe0ce1127890922a0ce878d509527429c1f86e1fa638788a713a8282749520e3988a80514e0ba37c7a8e2358439051422f44a9da10f1e4338a73bc27c879b221e1ccb90d721e27c72a061da1ae8a90b20a43c5c9191fcdb)
(br 84
(k 8 20 0x1033f479a2a1c23fc2fa3620646d0711b43c46c4d10319a8987289f0e644d170c122646c69172206192668a513e1346b8b91da44d1904fa061cc448e116c22a478531e62650d07e8b21fa2950d0e11b4434dd09544c4349d10b1e645ccd04d0b21fa46c9513a2388d86d13e3647d0812e43943a8b93a4479961723cc768db0db454778fb2060be7f8618ff2022ac6da2e1c21d4d705f1fe8d8248fb44c8510f2061342d85f0d20be10c854241ae878829d22641948289222a434708ea11e84867a265e876872a1a36c688729c2364384e911518a39470a121021b42f8df2361a4708c9404304448db414a10cd1562947e87298631cc320a3cc30d0714a0a2868b137c37c588f714a30c8a9013442acfb06f0be4547d99e0c1334ed0509ca7f8f10619be3fc788c71a2898858ab0f627c448429866c87f91336c2948a8670a222420cc107f254d70e919a5c86d8cb1723347282288513a748d742511)
(br 99
(k 9 23 0x1ce13a364db43c6d8f520a444499ca3046b827a0e3fc778f711121e394ab10520229c848808a71da888659de818434cb22227460a1610a3047b8bd13a23c838539aa89819c89956264529e210a182444848f720235c729561323d84c88522240c3997210a1ce6593a0812e48f0db20644cd509113a3ec3991110a354a70769b63fc508ef2162065288f22683a2a06d1aa36c838ed13a3748695644cdf03f8c222a4e89109f20242884a062063dc6a8f20c23147d8e114e2ace50848be2ac3987b93a1561987b90b2841f50309d43cc11151c23148990b37c44c224ab17a78a2e20e2146586587d8f635481956156454434a526432c818fb20e5384c90717a5c88591312640c6c90f212508308c120639c6c8d523c3643f87b1ca2444e90f444394418a73a445c819be8c88983093a45c4288d1132164c84ca060894547382f90f45c4f8c911713e8c8e5294fd04c88320e558f70f61ce5290b10b1ce8182984322620c3c93e2065088b8a121640c528dd09f39c930cd1ba3948794e11a3f44f8a710a7f84a9090f23fc2c869067234b903e8852ac808b9067294ef0c5216156538a111a22624c9d37d1b)
(br 111
(k 8 17 0x45c9d1221fc498db02aa166c88911113a808509da5583c8509ee1fc8585098a14a1249d1228d89542c8b91b1ba1fc528c51ca3b41a46c9033044896214a14229481a02364315191e642c364b10873b50f08113237445c951171031fca50528da1fc4a83f8e68d84aa3222e2846d90a0d13f49d45446c40c778d12c5130ed0911b41b4e50f222645c8188d1ba428528ab1ba7e8304791cc21464852a0639c7a9112323a44899a1da334408dd1f26c8799030da10c3589306b46c43513274b710d0992ac49855906156528811e613a898528ca222788d51d219a40c4e8dd46c2ac7391316e3cc73052956194488d51e27085289d3d4a7)
(br 78
(k 9 24 0x658311031f67885d1032243d4e520629c5b90b20e35c7385e90a216659b23386ca120ce8a90d05e8b63e47d8e72021b4788c21ca3e48690b0593c47a8672124884090117a42c3686e0d71ba818851960b720a818d71b62c4628829f6434808cf3943e4c10d90b6748f313c3643c4bd1623448a90b10c404338688672ac528d71ea424fd10516e32c728799e241c3c4e71ae39818c5387897a42c8488104a39479a062448a99a21621460909053a0633c13cf32166685e8e910a394849b20ce8a8558b936c17a748869ca4046d8fd1cc0ec338813c50f0479e21b24286c9d24546b8528bd41c2f4f30cb0593c42950d1b22e4e50d914e294629aa2121e26290d1f62c46790122a40c85a360f3254688db2162127c8cd1b23c4c11fc2dc1e6558a11622948c9ca42c368509f23ec3651305b9aa0fe8692a3441e21a8798da44c5297a1f644ca70bd1112ac3e48296e10a7390b1e61228ba0623242c364b72e4f7)
(br 123
(k 9 27 0x1e6628fb0f12945086e9722f414a428a106204c2141e49f202158791f622e4c90a1c4098a10862782f85290a3090b0e907b19e3e4808f28d8250a11052144917214a2e43710d21609e3bd1b17209e8c8da1f21b503334172728f10f63743681304a16c43c4919c29c508558a5334374b91fc384898fb2062e47304a90a2944c8b13f417a5287914e1da5c8ef4240f65590311e1626a83c87f2e42ac3d4b90bd3544790a162788ff0991627e81e5191e20f2808ff1f20be8882ac853f40bd052161cd1b36416c8d8a109240c368b90b91a22045086e9321841b83c8a11322e51b09916c3399a14a3fa2a08516c6c8f121640c14241488a362145583c9da184628cb10d0b740c63119156384318cb24ce50768f21243690b0e5364830b909516c13c6d12c10d46c3e9ca3b45911b0f20da278f10922062d8733cc2344a9fa11b13c778f31fc2ac5b8952163e44f8ce0c220c264851721242264290b1f62e47a8a105b8b681872886124790b914a14a778fd1a23fa2a1f236477895424216529ae0da1a227c3e4810dc219150b60a527c7085f1e416c498e10f615c4185f0ca8b8858fb1e63184691310a77816c8519d0f1030c21cc768f10fe3f484886a1e45cb1304344214ef12a3e45e8c30c20b71428d85095623658839972728628dd17a3d5131170dd2364f83b1132ac6b99a1ca1ca839f60e68484f844c4f2dc5c8a719613e668ab0932c4c108b8c51c23c9191062e4668898ce30c60a2a1b216c6084309f22e3844a89e858368a71ba3344f8ab17a7886a8588f91aa5b9092023d48382da221564785b8c31ce4282297a09e1cd1540c91)
(br 129
(k 8 17 0x8d0da2c453a1e3746a9092361cc29c338dd22a29cc10aa04c6b90106e278492121cc304f12142945e8d11fc2643b4a508d2c43f9013f43b43f8a70730aa8086b8ed4240ce768490891fc1e6224674046e90a0921b48b85b8ed43c790ed21e60a1e1e44c8d504a0dc248338da1126086b14e8a8558a73f413e558fd21a2045ca161151b46b90108642c294539fa8d99a2a84d1820a71e4651ba0f24683c8b71f45e829c6718416e7784f9ce0dccd0c120e278739071fc3bc838669ce3042ac728d51f211c791b42845c8db1821e25b84451b3bc284c31963d42e5070bd35c8506716229c5c9fe17a2c42dc429562223bc8597210a538ff43cd903688d11e2646e8d517a3f47a9b20fd35442a0210a3d46aa121b22145b9821ce1fd0b10b1ea23c1b8cd0fe3f5150e51f63d4778851ce41c45cb729c91)
(k 9 19 0x748611de2a8608f30731ce4f8da10d304790ce42c8081b44f8e60ef334398ce07d19c430cd17a1b9b219a27c8b81f0861243c86702d8da19c838bd1ae6ca2a0c11f63cc6190b1fe39c6d0338ef27ccd2227e83387313e0aa7791522e488304fb0733e4778790d93a47987999a0b67e8608bd0f2284888911b28a86c8bd0e63389e19a0e60e6499822945e82d9070e719c8b8bd244f102d9a21b416c9f0ce1e6539010671ba6c86c9173f45e86684f982778558b714e404398649b22f4f10c51aa3346e90d22a40417a788ce18a7e922428608ef10a42c5091517a10e294429562e43bca72023f83c84f90a3fc2151705b3bc5880da3993e2c41ccd91ce45c7e9221423f832c93172334418d71fe22e2c45c8a73ccc139420409a2d8f217422e678ca21a4a86591a12614a2d8671a23bc728f51b62846d067067394314c112a2343946117a4882ac538bd14224c418b914a7288686d14e4442e86291a3b4c12141228686d11a2f4768f31fa44c730611ca2544683386489e154778e51820ce23d1b2141e21b4398ce0da2d83390a22a468f21fa1e4728c11ea489b21ca09e2488a8f23f4398910ab1723f486873424244f11e617a40485a363f8cf14e3c88a9de30c478508678c32147791516c0f245cf31cc3bc1c28d89e0b6284f33043a42d8508bd3cc398a715636872888a361cc4304f04f2141b43c9561cc509f613e3bc910559fa3cc7f1010e6658898d12322dc558559f61de5385c9f21b24f82e4f32f4658ce20a3e4d70671220ce3bc8b9863cc3d46c8a11e42ac8b8fe2e50b3350f))))))))))
(br 73
(br 105
(br 138
(k 7 16 0x2f4870f25883996e0fa538639720c7184c109927420c4f9012d41d42c49f1ae5288489914a2c47f0a114a1426b9110a527435c732028782b07e124528e61842dc790b514a6f8528f62642d49d0b71fcc30b73f42d44f84c96e3cc394878f32e4f507906d184508d12023541e4fd22e414888528a71cc354768f914e4145b0cb16e4e83686f0c65a99a12a21e5283c9422e4ff)
(k 9 23 0xd91fa3a43fc2f4529a21fe82a2e1fe294c10710a5304408a143c3645e8810ff414608a114a8d8488b513a294568993d4414769621fe1b27a9720f20e68d89d16a1ca4890f0a7334f911b1222d4828f31051fa7b88d9ca3b47a85aa0e3fc8585e8ff1b63e48da1e708538c315a2dc508b114a3846b8ff18e1da3e482a2e15a8390b3c429c58a025e8a514218e27d170a517a399050f92dc8385a8b720e4a85e8a116e414990c729c42c5b8a112235c4f9c614227c719020a52f4f10a516e6a879885132354828e50e32dc838bd2c427c3cca521e3bcff0f11ca40c2c4bd0d52d477848a2e568538f916241c7f8bd11a42c2545896a1022c49f0b51ec2f47c94211e5683a50b09f3145e9070d52c4a50a10f680845ca11aa41c5287795a404cf0ad3751b0911622548d87921e1cc3e4cd18e3945a86e9b20761bc828fe2f4b9424142398910bd10a27c589030f3162488508a513e24a12122294478373c4122568a73f43c48498e1222944290f0c22c436c4f95a6087e8f10ad3d45c93a162274274a115a728478cd17a274858ad2d42c42c47d1ba3b43d49d0e52b47e8fe888384528da2e46b86110e35c6d0f91cc689010cb27ccd10f2143349d03d8a11a2404cd1e41ba2751b101335030a71727b82e46593a2c4568fe1ba3d4669220c512a3b4a71422f45887a91b2b4528588ad1fcf10bd1823348b8db1da2b45c96a16a1de568b714e2e4132668d11da3146094215a838b10b118a3b45e94a8483d90713a3743a8f90850c2225110ad1c42d4388a13542d4b9394274768a715a182588538b13742c4e13642e42744f96a2c41fca514e13a2f4a131c27c4a91b1862747d8bd11b1ae569fa8c83fcc11b245c2144494e2f41a43c4891b25688d8fb27442c3d8f207529c3f4ad0bd2949108914e5b8618468c51a4718b51b23341fd110f33ec288889ca5088c8a70912dc214bd38446c6c90b2e50d))
(br 99
(k 9 23 0x1131e214a1ca43cab3f416a244a74043e42ad011fa274ed0f70a743c4ea0a15629c7e85089110b404b50b53c42643b4b51fe37c55a1e3dd0d10b1fe29c829ea1012d46e90f0a7162264f710e0ab1f2608fe1ee39c178a510e488ef04f9827a85599a14e2ac438f514a2d42a88616a7183f8910861cc779721fe1de3144695638c5c89f1423d4e50a10b1344648991f22e49d4543e43a48289244c6a8559fa1422e4710e71722848f07715643c2c4558c22e49906596a3d8588ab14a27c294b517285a121722ac44c588e6212818fd0728aa488728ed2121550f11317a2545c89f3dc2ac5c8f70f642839c779964248996a10e36c2e4e713e41c9d0870a51724e83a89d2d47fa168881cd091152122a90f10321a0f623c838994247e8f221e27c1e465a125a8438e12141e4879151424882347e90f20a444a50912d45c93a0b616229c558e61e4488f510a7b832c4e94a1ac2e4dd0e711a558893351708f09229c3050f1ca2d450889932334428df0791222648a87f0ed22e44cb536c2c45c8a71422744f88f38c274264b51621225284793e4147284ea0e13e1647290528421c708f5172408f732c424284a714a18a2950f10a7984888996a3dc4ea2214a13e6d9fa1051ea234f311e354304b519a1e64286ea223f46fa068c8454a509d1f4348e117213a4384f0dd40c7f852a1229c68823a1645c89a2a3943c88a91a1c4628e13041e43e8b91c2274d90dd0792941e4f91121eccd04e94a29cfd0f91fa1d48089f1ce3842e44390939412c3085913e385192d41841e4a50d20c2438df1c222e29c3887b3345b0b914e314298ff19a1f4738711c242c4c8b5035a2a324799011ca688859be21614c608691321ec38a2e4883a8cd13245c5388a96a4285087a8911012225a9092326084384e1f25e8508a212a218dd0f60ee1d4a516213a3dcb91fd1b)
(br 63
(k 9 27 0x7287d10e4647e83e4e54445296a2e4394e11ae16a4047c8f522e4142850d2164e85b8530ba1c4528ad1ea30cf10b11e2234808c5232384778fd22e42d091130b538c3d45a9f645c395071e63843a9aa3846e8d11ca36c2b4f30b532c8383084f39c3cc5690133c404849d21323d4438a51728a8888fb20258a360a51c2278b542c454ed07994a354648e1162236438d71da7888d8fb15636cfd3043048689d0808788ee8d9f21822746890213a0cf454b536c46c3b8810453c5090e32f445c6d8773f4910e31ce3cc8b8ef1e2668355091ea454648e120e4047c84e9f60d5434848ab3942750b20a0963ecf11fa6c83b89d1c23b44283c87c93a4241423ba1a4642846d0e32f44a99a19a778db09d10a2b4589ca1423c448a2a0c2454708b92224342a96a1b63e43a4ad1423b41b4b116a2e4d943c10c2743b4ab20a404d922a16e2b5091171e41e4fd0ad13a2dce50d92c41ca5b9721ca0b7222158ad21e4e9e202e90d244f11ca2151b07c96e3cc4c8b14640f22c42b2361642c4852d5030e514a2b4468771f6122868b52021de8c83b90322a2b4b70a11da88876915222404ab37c17246ca11b20e12364a96a16a8c85c8bd27435c848b92c4324608a11622e47a8fd2acf7)
(br 57
(k 9 23 0x1ae6087291a1828c85501b98241c4290d1223c8429de122214b70853f415629cd91fa284528312223cc2189145417c568b12222447c8a106d2dc778f11ca8488b8aa41c748ad16e6c81f09211a2dc6d1c20a542413c3747a8aa344a71f61567082aa2e1ba3948691a11339c7196e60808e068b713c2dce50920fa2a9193c42445ba2a23240c11cc5119234708b721412a608a70f22ac5e8559b22b4fd0853bd1b0a715a2dc558fb3343ec6891705b9f24148889122e3f5091ce1f2528f50911fa3d4c31724e82b46299a19a7088d02b0928c8ef0912dc29c5b8e146c19a159b214e8a8424a71c2154778b722a4290306ca1246cfd0b71222323bc48a121567e82e4cd1f2538ed0ab1422dc589b23c85686e96e2328888d1de3f49d43c224284b70921567085b8f212a8785ba2a06b29c5591517a4885891a11a4e8454b107129c1f4b74642744f8ab3bc27c539fa7b8538ab0792846b8ad03d94a22e558d706a905424ad1132dccd07914e2065690a1fa192368d71f641c2f51b2024e9be1722947e8f517a41c8b85e8ef22e2c481986444768c10b131418a4889f15a6d8489a223623c839c215a4044f8ef1228984a89f20e23c5b85b95a274cf0db1da2b4808ef32c22a488b711e3b4809ce0e34046089d37c21c1ce4793e37c3a8f50c12447689d3ecb5)
(br 45
(k 9 19 0x1221f23c8588ad3b41e44888529c254184898f24c83c9860b71e46d84c8c1214394e1216848395093ec18429c790c32dc27905364364688a70c343c4344f8da0da7d887a2e14e2ac529150da7e86c90d22e13c70a1214a0f28b8851de2dc5688993e08533c778e3122538fb334539f245c38c951ca27c21cf31131567f8849b612a36c990ab14e4044f90714a688fb3051b2445b8fd216454434c108e3847787290a19a2447a90b27c1e48905b8f21b4d93ec8786d1623bc8a8850f50e13049f03493e7283043bccd27c868f21422c4569120e1214449fa1562c4334a112a2b4d946cf104b19e36c778628ef3946c8fb22e18644c9f2745a8da27c488891b44886e91235cd90750fa46c609ca14a2d46e8431ca308f51ca404b523222e4f8c9274186488b513a3fd0d0910a73246a8a53f414e3747d8da1f272a1e4541b44f8c90a743442c9d1f214a6e8f20cf0ad2246d09e18c4084093e05d13e36881244cd1170f227c869090d73f4729e60792d46187d079454224cd10d274ed09d415030a11ca1c2184384c10c645c258ef06c184779170c414e6084f22a18c429171742ac891072d4df2165a8fd1f6334558dd0304e71847d8f146c40c1f46e8791fa30866a1a728284cd12a8788d8b54546b8648990e52c44f90a132284558d737c42c508950a146c284cd1562c46b9b20b730c7a8dd1ae17c9d08394e1125a8c913a4343f4ab1322c47c87290d1645e92217a2c5051051f62f48d87190329c858d7464f7)
(br 39
(k 9 23 0x4042028496a0f51725a9ca3348a8611e604916e6691322a055a2e3e4cd1861627f90b1723c83c8b91013347d8ab10c16e60a0636c18432c6d8749c63c9031725a85b91714e3ec2dd090a540c6191516a788668bd2750f0130f506d3343947d1823fc5ca061721f4668e119239460886212309151e26c83c8878aa17c3487d20e2064e855a263fc304a510f4545c8e11012d429c588a522a2d46c8433c48506d10a1d2214529923f4215010cd10a7985b8b91422c4e50fb09542461886a2e19a7284c94e19a33cb70b114a11c4c90714e428478c106d3d45c8e92166c8428c32750f46c41c7f90b0ab344324e714a0e52dc6290b0ba2648893a1fe2ac5b9fa488528558911423c848848a36538294bd2364e8538ab2141224e845d011024644c88a942344792d42ac508b5091394b709114e2264290919a2dcf337c08d46c158b113a13a8484690b10c6d2024541ea3346909630c2747d0494545c8f20cd13e274793f442cdf05b99a4551b2061ec6e9070be3fc3e8e130414e2650f0648486089f1ca7e8311be2a84f8a12323ec588589e23845c96a16a3846188d8fa3c45c88d8491326688d8e943c158433644544f88a9190fa2dc4e84ea222e47f85b919156469ca0da7885c9ba08e2dd0d1152f41825389d17a3fc559fa4885b87094e254334ab1620fa4e8b9214f7)
(br 33
(k 8 16 0x29c588658f11561827e90b1e4848428a713e368558f121e3348489f36419a3ca2a394b93dc37156094769090b90b929c558b13643ec1f47a8a546c859fa1fa668558b119a14d0f40c1b44286694a2dc5685b8a721e6086a8ab19a3c48a9030b71563c85b86d46c5537c40435cab1621b42c50f04b1b62ac659e21727d86599a4e842c6da1e19a17a2144f8b13941b50909f1627890304b0be30c848927b86687d0ab172344124b115a335030b13c446d153644e8c2156264868d117a27c5888086289f3c4214689ee11a1d4648b136485a06488b5)
(k 9 21 0xfa3d48a8b9055424b506b8c24e8274508c22c45e8708f52d40c8618f2368679150da3246a8dd1ae0643c8374611f62c4849821e858a061563cc8c8c23ec898d117a35c4f8da0ac2a903212274cd06d1ae30c708b917a0ac132368a113a2360c831056668b12128785b89f14e0a6068ab206488232728f245c8791b0aa264374c12120da29cb51626c82d4388891843e8a106d154818369b21e4589e20d52ac5e8a713e2c4850558cb43c2ac550261ec128491c230421c2b487a122946690a14e186848e10da6c85e91721e4884e89116e045244428cd2ac7a8e10ab2642f48f0cb22e5285583c8c28183c94e7e85690d11e2ac81887a2a304e50791ee454222488a51f62f49d18278812d1513a2b4608f10709062b4612d41843690f1228d84e84687717a488488b707716e36c9d0d943cfd0369222224ea360b72748c8c214a1ec8d99a0911a23c96a0e92067e9ca13a174868888c243c7b86296a364244790771b4729e216a3cc5384449d424244d919a608368369064248090307a46c798b519a3942a90f4542b04e8ad236334b50ab43c1e86d0db2142485391921e2148685b9c611a4651505f14a384b509d10a808738f242c610e510b2743c87189914e41c6a8d622a43cab0ab3ec0924e87936c294558cd15a819fa0ad1422d4e522e274c10a715a2d4248851823848791b364244274468be1e42884e94a4548d8cd18284817c9d20e294798dd1121ca428728771b43947921e046384748a514e454c11b24242d47085b8e11b47990f46cf10dcdf))))))))
(br 71
(br 140
(k 9 22 0xf71ae3ac284429d63ec7c87da1a3fd1b0e72b446c809ba689171c23e4748dd19639cf70f72367a8418850a618c3998e354c10bd10a878588ab37c122158c70c11e5030ab1012f46884a8bd2942f4b910317a508ad0ff1ee40c3689127c3ac8189d0d638cc70e313e1b44a8bd46c2b41fcab1a67c99a19a3d4758b70cd27c1d445ccb1aa1b44a9560db0b2278358e63ac639171053444090d2841a68795a6c87b8c31ae44c7d8749be2226e87d9fe1a67085e8a13e41ec699ea0f913e32c6b1c22c4ed0ed0cd2f47b9130c50fc429060d63347b8cf1b2758488991427196a22e162768911f22f45a85e8b12742c4d10a516210a5a92a0d62f4589320832644e8f31625c8818e710a3649f0818f214a3d49110a1ee2f4368fe559fa09f14a2444c867050a0637ccd0f92d4c318e27460861a160732845b8b516227c4c99617a30c6f8b90ed2d48990b1ea418508f7162798284b50c71cc2a8670fe37c3dc851b20ce21a4290b1423446c9220ce8185b8a115a3c9d60c20ea508790a20f65289f0c51f6448608792642f450883204d30124c719c2b47909934c1ad0317a1623f9b616a0d65085093a20c809c68a82948d8922447190f0d911b40c869421425b8768e30fe3645b92a10a184798912065584286119a4148a880a064f84f86098e45c7595a18e45cb50d119620c3447317a30c324a12750910d05d40c4c87709f142768ff0c1122354528730fe6d8869620774344fa221ee1cc8183b09e8b845ca51562c4568ed22a27c810a11223047390b0912646a89d13e2d4d109d1422d4314818cb2c4334e715a7c84c83cc81917124a516238c0ec269132847c89f31cf1)
(br 136
(k 9 24 0xc310c4f9d61d6398358398b93ac8d9a61d64184b0b716c43c548831862445ea162368b82e51b1ec216528992020ce5c8b706728419c9f0b71ce549961722a42e45499a1d45b83f9092844f9e60b52845b8913e43045e8b91322847e9b617a2dce31146c8c909110a2345a87f0c609f18c868548d60c310cb92367591309d12c2dc5b09d1422a44f9a60ce24430c9d1521fd0b07f1be40c668b5103244788758e51ce5485b9b20de1f440891424244ff0b71424046790d1fe3984f8b13e4cb0b50a532c5b8cd0b719a1f46ea061527f8319a6152758489724183c4a116e3fc1ac9f11b2746e8b936c052548eb0cf2dc21450962374e306115240c8b8570e719a4287290f1fcab0ac3243cc6994a2f44c8528911ae2e4b10d91ee2945e8b123422e3593e1d62d85e88d0752c4830b53e420c658db0a51d4e70b11d62246e9c61521cc488f61f22d4548b91b218d0b31c0a940c7a8990c63c4cb10b16e2c45a8f120c2f4589b60a946c7b0732362f42a4b513a284d30509522dc4e83e9627983389d1522443d831883164b90a103da023d44c9520c22044c89127ce30b510a16a4a87f0b112a4883193227c424358832745c9868a86689d11a2647e84e97227c8d86089d0e65882dc4690a559f615621e528b710a1b6488b50b526418e3f90d284e1)
(br 134
(k 9 21 0xfb0ce2a4d90da1cc2546e9131e42c4fd0730c237ce10eb1a2284548e10a92c48513a0953642c8398d22a43c8890670fe3dcc9117344c10e10e12c5150e11da42c4e9151be5c85896a142638588a5142274384238b72442945889d3f46f856a0615a549d21da2646d8ad19222654818c85906588588ab15a7085489a1c22a4648911325b8679151da3dc858a92942ac5a8a51ca3ccdd3c427c3a45b95a294508529122a45c9a61422944f88b86094a678b90b72ac34c709da0922846c8b71da5682689f0c645c87903156184639521522ac5b9ee06096e3988327421e658c31223b45096a132274508b51aa3b44f889956384e34245b0e61e4284eb1221ca7082a49f14a2b43a98e142214f106f0f63f46a9821064e824835895156344fd18c2c43d8fe30c1cc5484490a1fc1c8e12dc1fc1ac370ab2a4214730832748d0a9072324c50449822e46387913a8585583a96e1c25686197a6c85b8b9087186509a62362acdf40443c6084887e8fe2547ba36122758568b71b4398568951425a8df0831422165e93a0c144c708eb1422d4c70a134cf9)
(br 138
(k 8 21 0x2443389d19c4e8e52c42c4e10b11e44083c9420db1ecc10e11823445091b34c0a45b84d18242c7f9122641ca284e92e420c688a11522f4659920f61622645490625445c7f9051c2658818cb42c2c4568a936c162749d66c8418749522744c8a138c39458a261427d84886293e2744c84195a2842a4f50990d33a45094a14a2644e9a21f41626d8c7384f109d16a0f642cad1021f63d4359420e6274b10ad0b11cc4a8d1112284913e440c5281cc9f2dc7e8528b9274294bd0911722943a4e116e304b105e86d314ad05e91a27c3d8d1073324528b12a5010ad0ad2dc6489f13228422e858c620a31c568db34c2944e87f1727284889d1427c85b891142404bd06b1061ec4c8a12342645089f1d27084e8c70e345cb50d12161424e8cf0371841844f0ce11a285032a509)
(k 9 22 0x3244e8b50b526458a0e3242651715240c3dca50d92345e91318e7a8b7324838fb2062f46c8f5162234899ca1e227c5e8ff2061fe728d118e6a8214f11ce41c648d90f721e3cc899ea40cdd0569b21e45a8f142c15627ce52262c47190b11b3c45e8c73840ab0e27292219c234568bd1322847f09f3046984c8ad2d42f49d18e7c87b8a921e1e28187f16a34c40c558fb1fe43cd91be0e67c8789c21b27a8c73b43041fc39a1e22e42c709221ea758d30bd16245ca910f2745a8df09116a7c8d90a921e3643f8f91be2d44e9da41c162355173c4639d215612a588ff0f146c374e91e615643cb90cd3242945e8c721e2c45a9c20dd2ac589b21a28b84c8bd16a274f91a67e82ac399032a41cc2a43ca361b216c9d1f609e16c5290a5b88d8ce19a2ac618b11523f87c8a920e344589d61868986c88999a3943f8fb2341fc6c8fb1e2858628559521ea214818a517a2c4b708d18a1fc5b8a619a7d8f907913a76a1e19a3d46c98e0492e48d8bd162324fd06d0f7214398c71227083948d1f22844f9072266988d866a2e6fa021da11a384850aa2062d86088546c3047f1a619c6f8c711b1cc2e43b4e92d42847893a0561143c51318e1568b8891623a48d8b915a5484c8a102b2a4d908507318215462952236368588fe37c3386c9ca34c2849d4050509d0632a418cd90d90ec138c11da204414558ee17a278508ab1526885ea2607aa36728528ed0c28784e9a21cc7b90b09d2f49f09f0ad1ca30cb70b7264348810ad3542acbd0bd14a2747ba1617a7688d40c2b44c91b0cd1225586994243cf906796e28438ca90a11562b8548d60d92ac7f054a0a3549d09f42c7683997a6d88d9be13a40c5e8f931c1844289d1223646f88d0fe156858c708538c39883050952658549e6216618fd45c1a2818bd1ca43c8b8c72d509)))))
(br 65
(br 138
(k 9 21 0x1e21ec5384e8338f64284b1da2c438c6b0b91523b438c7b1327a8878a71c62c45b0618a716e8d89f0d6152589ce1ee3642787f0b637c73a1613e2dc548b11be8882a4879c641c3f8df0e31ecbd0a90ad1624a8f51322f422e2751b0e64f84c94e14e2a42c49d1be85846c9f14e43c6f90a10a489e61ee214364888bd10a878338bd27445c274f31fe3f4898a71da6383b4f32361d219ca90f23f446cd919a39812427a22214910bd0d9122274c31c23d47f09d10a2164a89937cab09f2121fc244b10671222c4678ed0fe1e4789321566f837c7529c1fc188b913e4e9b612a2245884a90e07f16233d192647b839c8d1521123c8992ac06730c639172ac5e8a91ea4245c93a0f320e38cc71fe42c1ad1b0f22a49f02698e41c134f709e3fc2ac548b719c38c6d97a0e66784e82286e879226585885b97a1dc7a91109f16e4c85e93a232232264bd1d220e2dc658673648895221e539a615a214538559220cb15a4695246c29cbd0879325c83bc7925416cb10990bd2a4558f51ce438568a921a4245884297a29c9f3ac274204a715216e8884e9621323144389d11255860881222022629192024347487d16222417a309724f85b8a713a2a417c2984f22e36c991f23549140c1e46f8c70fe01c1181198234c464cb2361624384c87910a38c5b0591dc36c9d09f16e264bd09513a3bc548991a68882a48714e75888a163dcb5)
(br 140
(k 9 23 0xe610a1ccc10921541fc613dc3d4428a70fe124309d61d608529c4c842895344468ad30429c468bd37d1b017c67304188730aa185031a2428e71b632c7f8f508514e818ed21a13a758bd18e3686e86093a434768bd43c3045e87c9ba48827c4c8a7304698ff1d61ba818bd0dd21a3b45ea1e2447910310b43c2644e94e2245b83689f2e4274bd10b1d65684e90124404e3bc592062f44f94a1c61ec858ff1564a84889d15a0b24c9010ab27c7184f94a2f42f49546ccd09109f2142142690113e5284f86290a5685684894e438868ab22e27c8d8c515a448ed0c92220e918c6f90214a8087c9222e49d0851222b4538b7234e510722241433866a1e3b43d4c701d8ab42c8b9051da0fa799ee0cd1843b9be18621c6b91334c27c768f311a19a3d5111de0ee4450b3ac2ac8b8619171561f5110853243d8ad16e15a798ed39429c8890b1ea2f4b90c91ce1bc538b71e642c488b117a819521112742a4ab0a912a3249f09f3042ac7f8bd2648084e8ff0f62f4b90b90b92a48b9121723fc5e91a13a2a4274e31f24884896e1821c4819110f532c334910731da3344895636c414eb29418a488e91fe3b44290111b2f4ad3f421c4c84f86289d1847295213e4084e96213a19e738852b420458877254214818a91fe468118e919a34c3d83d90a2c42c4cb2944341dc5890a3745689d2445ea120fe2145e8b120613e2f4a91ee10e214a71ae1da29c5495614e2b45e8cf0e12c49911122e1341545884139c8985b04b40c5e88599610e38d090d10f217a4c99a0ba29c5e8cf3d46b93a09d43c7584c9fa0ee548e50a7186344852941745e87710a0e319a86a22202202248cf1c6334e5244f10b721e3e43a8728d73dc769010cb46c0d46ba26314718b10d718a3ac718ee1c62c48508910d214588f914a1d44e87734c38c4a8c50b627c3147736c19e7f90509d4447c97a0b727c468bd1623e4114a940cb5)
(br 136
(k 7 20 0x6695211a7b84f0f7156338e504a952214758d31ee3985589910e2244fa0609511a548853f414482860873234234851be8d84f90f23621c3389514a1cc6fa120df08a468559323f827932404ab0e545c7c8390ca4246c8559d22f4144a90eb2c41fc7595a1fa334809a62e49d0c10fa2f44e8fd0b13746c8cd21a1fa374e521245c62922132254408ff14a5a82144ea123b4f1)
(br 134
(k 7 21 0xcd09919a218f72124f83349913c398df14a1be448951e427c538c71b42c45e8ad11a6985389f1621e45b04c8f2254398c215a2644a84c9563383e8791622b45288912a3f8788a50992ac719010d5254404788d127c17cb10708e54246c91a42829d1b0852ac42cad0a532c5e8699624e84f8d917a2c44c89d1962545296a16e2ac4a89915a2944e878a161b2808b518a2f491)
(k 9 20 0x3c43c51708517a3650f0f110e35c758d540c898729fe1e21e2899da2063550b08b9e22f4648ed20e43cdd11b30433a0641c4e8c71a61fe8b8818d91e22b4428bd43c5a88789f10a7285389914a46c839ee152769d21ee3c4718eb0f143c6991b1d21d27f90b1da7085583dd172142ac4c84094e0f252a362167084f9d622e364a90609563844a8e514a2a474a1e2364e85388713a2544c8ad0ab45cf10e144cf50a511b29c3a45e93a1d6568234ab13a8786c89d27c29cf116a25432c5e9227c8558a70d917a4e8164a70bd2ac448953e42ac4f8b511a324b90891723244289d1d62d42894a0e22ac528c12a4236558b92641aa558a70ab26427c770d93d45a88534414a2d46493e07529c870a5274274bd0511a24c9d207c9b2558a51d22646a8c918a4884a84494a324438eb08729c1b23993e17a5a88d91a15639c429321124884fa167085383849f2a42ac950e92f48b8ad12215a4c84e96a294f13f4224428bd0e52e4588528b50d72149f0a51623145e88910a8d85b8b51624a843ca712a5684f88d8f22243f9560e52141fd1b0612d427c569820d327c529131cc8d0c510e45c5e83395608a798e91be46c568cb1ce4e87e8a716a344628e122e48a022361c2548eb14a0892a4ab18e34c45cf711b0f13041f4548e607d2a4529ca10217a428730fa3087688d9523693e14a42c36c6990f29c448a91f2394b50c106729c19cab10146c7291a05917a428468612a4788b50fe4c8294c116a4a8558bd1172a43e51b1b23a41c4b916a4ea0a0b114a3f4768c70b1234a71ba1ba4c85b8f321e4148982ca362366588189919e2c46490a36442c549ce2f411a8d82f9522d442a2e1627c8388588f22145a86d0f63e4ff27c1e24c8a511a44c3bc7b0bd46c858f31d656829cc50ee36c7f9171622b46e9012443cc8b90519622e718cd1f21d65686596a2f49d0770eb2f4738f525509)))))
(br 85
(br 99
(k 9 23 0xfe19632c9d44c4386608c3047910241c3e88b8fb066428888a522629c530a924408e89856a161f49f0d10fe29cfd0cb23413a46c330b6448468890fa1964a90f10c1fc35c890851e43d8858fa2222149f0d72344088595a4042350f18c18c859da0d621444c7f07d2441aca90cb1bc1dc468ed1fa394a50ed2223d84649129c1dc5486f10a17c214548ce2125392a1d23248c8a91ce1c24647c8a92348705690e3f4378851131e23e47722432c4289d1f24247a8708ed1e41e4e727cf30951420ce28414a5691210d150a14243f4448a121c3541f4893dc15a50a1e0fe2a4910799c22c46a8bd27c254508750fd21c448bd0bd2451107b92a21d0507d15212a32c75a323743fcef23445c839093b47303a8ad162468891da404234528891ba404c507990a5482f4829524381b48d10a2c4ef0711122c44393e0ce3050b0c10f23446f8399ee4883f8a73f5030738f933411a5387518a1d64a86c9de868549c215a7483343694e8c83a9e20fe1bc889fa1d63847883d86f22e4247d8aa1423e8889228a83b8fd22a528368852121fc4e9aa0be14c7f8751ae0a6378630f627ced0ad37499)
(br 111
(k 8 20 0x308c24a87d1021223047b9121ac2242249542c224e30951125486c8a91fc0fe4894e12240c358e522e3043f8e314e12a7790e1522164a90f2361fc7184894e122428ea1aa152438f71ca3848584292a0e6254a72c44243c9da1f621c798891c640c8d87f1828a81cced095454618769ea174828d521e10b1fcbd06b0fe29ccd0ed0ba21c5888940c0f91d4828da2f4ad2841cc3d9091422048d90f0ea29c40c7687690a3cc7f19a0f6548950a71ee44491294162398eb2363cc4390b06190e17d111c610e5482a4a119c1a4398c60d6254439172165e83986190e6583994e10a21c4486740c1bc6a85f2221ac538673649d08c8b129c29ced20a3d422431a2a0961e6768fe1425c9320e629c4390b0a712a244ef0d61223f88a90214a2044a87f2dc334e10c60fe3248886b2a501)
(br 63
(k 9 23 0x1e622e548e919e39c7788aa0e113454fb0a942c2a5010798e64345e85b91115a72a1210e244619b2122334f90d91222f438ca71423e4448993c436cf50891b6708448911327e84e90d14e073274e50cd0d5364a11011e63ec6d91521a08713a2884314a7291a1f24c82dc9914a7a8439fa0ce274f10591a22045e92217a384284e522254a1e0e51f63988a901122898fd111226226678b91d2202218fb113454648428f11b67990b3043cc7d90b13a6186e8e51ea2945c9132a51b0c31b25b8f320e1c4568f9334628bd2361e62b48d0a72c4274a11fa11a5c86c8b92243647891309617c990b70a12647e91529439c18d111da2e4528529921ca5b8729de2264c8fd2141da4c8a53d42647884e89e2f4668fd1a248a0601aa2242c3e91716e4e8b90852941f44e8cd15243c274812841f245c9d4043e4889e61da1e45291b2222dc8d3dc26423419ccd43c7b8a1091404234538f53942b4890631120dcc904494e3b45090e12229c22438a060c430c690ee3b4508bd274eb)
(br 129
(k 9 19 0xa70850ce27c3b88910e16c399ca264a114e2444c85b07690a4f84286f0ce3a8489121dc3244290e0b619c1ce339620b6648870c32f43d4ed1e42c42dca106d24417c9f1ccd90e7122192428630851bc21c7709113e2346d0510d23989906f0ee1cc893ac264448b915a19221ca109923410e4288d4443fcb109910a3f4a5085992444913043f44443750b2344c84448527c2c4910e5224a906b0539d63386590e10a15a42c3290e3e42b1322243f4a508721222638ceb1322945b06f0be3f48a86b2441d4448850ee2786ca2e4e842ca508529c2dc8c90b2744c89f06714a10c398a113e2f47906b24427c3b8b71323445490b44414e3389f22e21c4447319e2f48d09f0de414244870ee7c99a14e21c3a86894a13e4c90b0438a52148d08d14e2164c84c8d611a398a113e0561ac851e454829c8d21a2dc318898ee41c36c9f0b721c9d06113229c5b89f2450f02d94a1e4448a90ed2843ec3c8de10a488668a91223983b93e11a09e4293a2dcf7)
(br 57
(k 8 17 0x44c2124f88d1021422f48893a43d1b0709826c84e9fa11a8a843d1717a21e4f8799de13e7e90a12a274274c10f51ba708729622343cca508d12a2750508d13a878bd2a4222548ef13a1de788c10bd1aa2387a89f1c443c2051b2dc9104e9961e63b8630cf27c43d170f335c274549173ec21cfd1ce668ed2046480b17a4543fc3495217a4884091a14e3d4739114141443b99a1827688885493a3143b8ef09112a5388d08d414648ed14c224428951223bc2305b91210a7784293e8984e8cd1522f4649f6152214e13ac2843544a8a91d22dc7e93a22e2c48d1133bc2749f11212a334d90a11521f43c87b0892044f9821de4447f8b11922544f8a9244f7)
(br 117
(k 8 22 0x274bd3c48a83390a1b427c438e11322182309d14e10e4287613e17c3c89613a298538870da0be4e84390a2b8338c60a719c9105f2a427444c3389929c19d0d0dd18c2b0a718227414ca90c66d82f8538ce1b429c911322144489e14e0fa13a338d11528885499222a4486310222a768bd1322d84384392229c368668b618cf90a713a0ed3349f061424788a909e45413a1b8630e144c7390b0b61e50d17a0a91d23fc539e63045c9a20b7274f907936c770898ee16c4e88722a13e4883b8c61423c9de17a1133944f8fd17a4286d19a0f22e41323c9b23bc608c21122f4910892a4338f610a27c488bd1f22044c86c891086448a910716e6d82151317a46c8093a1f213a7486721c6f)
(k 9 23 0x3689f1b62c40990109242c3fc888f5216548439fa17a3943cc6193a36c5892213e21c588e51223c4244a70a92842443e4538bd3c49d113186448668f12645b04f8870a92344e8ce2244882309d1122451336421a234e515a2f41e4428a112a2361dc8d0e321c3a43087927ccd0791527e85483b88122a2645b2361b83e45b1c23bc728da05e2645384a88513e2784286e788508850f918c33c528ee4e87291b1621ac9104389116c5e89d10c13a7d89f08529c13a429860f23a442a2a1864884f8952641dc2f49d3443a41dc3190a3c448a1212a444438991e22745e9fa1226d8ce0b71e47884c8a72142149f0b606729c950790672264288d1ec36c3689d0863bc870b7244549b28785387a92245c5091110d2344382648c8611d22da3619a244309ca2222849d02d86743c5887793e244838338da10c7690a18a374828cd21a38c218e11ca5484c8871422244e8ed3c42744c82c4870812745b0e710c114850ce24476a1213a0ce4388794a2a443c991122343d4430e324450a2a09911a27448a1e6c82b4870f61f4448a913a7e9820d63c88d13a46c308f512413c6d0a72223546e8f50d648841c6d15244cc104f0892a4359fa1523b84684e88112a1ec4f3342143b8778f6788278810f6848334508892123c43c4911fa1fa6089e8a84888d1132843b89513a09e5383e09e39c3d9130ae1dc7e86f27c10a218218de0f68a82183e09e099111aa2dc8384293e3183b88108623445c7b04327c2b06313a1524488108b8b90fa0ee5088290d224e51ea14a7e8f114e4283743b90a2049f06b222454910dc13a408fd09d2548d85086f1822944e84494e2364f90a14e488b612a12a434850d61863b8fb14e1f41dc5387d12a4e8548951224f84f8b114e408738771522944a91a212244f919cf7)))))))
(br 79
(br 105
(k 8 20 0x1bc2147712a26440a323a42f98610a0ce1bc1dc9112a8c84907710a2c88a8d92a44c8388770cf2046e8719220e23687d22a1ba3785394a8484889d3e453025a123846b88d91520a2d45489d14c870428951022945e8990d13fd0910513a204439520ff204284873644440dc8112a364f11122364444c881384289122045a91715235c3a843a22274204769112143344393212a21d050812945ea321c22546c8a9051224888b113a808b61422543b8f10a52c48a8588f2274414768f11aa43860912212708f90d11e22b4388e91aa2847d038d091b24288922a19d110c11a2468c60538a2828390cd21240891113354508a5074942414868f5384414bd11b17a1c2828f31aa1e4b10d11827685e8a112a1f4488870a72c4f11031423d4f910510e2750107c94221c489fe0fa0ac4a88745c730a9089081364e11e63543c88a9322f44445e90d10222e70a121da354888813a42244390b414434709e23e47b)
(br 57
(k 8 22 0xa917216c30cfb19a186488809422c4244e10c33241ee3ecc3344394428b513a2a51b02b4e130c768e71fe414f104549130c1e4b51ca3344e90f3a440c4890f13a3f4f90c30f2334828b513a3b50911731c24513182236324748670ed14a8c85c9b210e35ce50c13e4284439c216233c43a1220a4e831c9520a2747c9ea0ce46c8a9fe6d8748338ad31c3951b0f61b26a8b70c720646c8505ba02464a90e916e488748fd0d6669c61420b62848110321c20a1b51b2143f49d0c7394284f706b3342047b0492321d4618dd0b645c5888b90a488438cd13a1ec489e2798244e110e2323a8709d222a424bd119234274b10fd15243c778b71da6484285b1b21f4254e72061ec4683e8953d429c5490e828708ad0ad234778819fa12a3d84896e7c83248d10e1c43d8913fceb)
(br 61
(k 8 17 0x4888491b1522d438c851091e42d4448853f438c0382b0861c6319ca63829854879117214e308642c2d4db0c644c2a44c8e30c6122449f60f131cf313c46c44cfb0db14c7486588642c2a46303c9966383c9ee06d46c3c9e62d8638fb1c66c8e51d23345aa361f678863a1614e878719f20e146c878fb4243ec2a8a932c1ea878dd20e10a658c6122424879e61f63bc6c91b10f38cf719c42c7687d8c64545a8d11c21c60c6709b21928085e8870d2334808e10fa244a91721c67c8218f9424244e90913cceb)
(k 9 17 0x5f17a4444883e88517a4444309110a2d47708522640c8746413c2745a8ce0ee4883aa1e202818488862322751114c10321c388810fa4643687912c13c424878ce0be6385c8e920243831c913e42043886d46453063a320da4544286c95218e218a637846c8c83390940c531d60674444b1dccb3344888510241419c3a8fd0ee2a87294a10a2444ea2210a1f62f89913a25486a120773346c89116a748548914043ac339031e2424354ed0ba1de64881091444870750ee1e44a90910a19a44848a02378aa2944888c89117c434d91c20ee74842a1223263844a022323ec21509202378448751d22f46703c85f464688e9202439960c719c608b513a0ee4c88c9221523a4852120674646390f1e61054251b222454871050ee2448c8e11324246f36c5b09d0a11c23c43c50309d44410a8ca1e658284cb1c24445489d16a618f709d10d464444e32263044348c99610a2b45e8e10fa25446a121c22a4b13ac4543c45c90721a3f47b8eb1523c8b542c1c28c9091c62644248d3ec394608c70f2274f309d186234608cb3e4630c70cd1ea2e48ba060ea2050f11b2063086685b9ea4e8668e12a443c818b924413a6384f0ce11a368e509121c13c3390f1fe5484c8f91e4e31ee09e19c40c7e8f21fa0ac910672a432c488860a60d44c91116e8782d8bd0de5a98615219c6c85c9821123b44387d11a6385c88d43c3d4468872d4db08c88746c46ce90812dc384ad04ea027e83389d10246c224e90f52dc344f30c113a3182486724421ce33c43cc618fb1ee3b45b9f210e17a4e861087245113ac6b))))
(br 83
(br 105
(k 8 21 0x18221c8481723f8870ee2851930c1dc488608fe212214d11091a23e4870d12041d43ac8d4042124387f19a508428871ea1dcf10910ee274204438fe1bd1114c3641c243a3210e7c8990fa10b15a305191fc404454e11f23c4890528992243e8950a516e33c8519c2543b84a9622948584c8c31bc3ac2a4cf1a242c2c8f90d53941850714a43a1216a19c3f89d0b521d1116c1424691120e11a338468f513a2548109d11a3e828467222304890b70cb41c2c4fd07f3a41fd1107f3cc424f921c63122214588ad14a3dc63a121a22048d13214a2444c9e210e7686e8c72a48a89d0852e40b62444ca126c84c89d09914a3c88389d1962e4874642044c8a522a7083f8751522145887918e808d610a18619e3a92a1620ea2c5192242745690222219a5089d10a5283dca5102354589221e21e23b8590c63cc8386d21c2143b48711233c7b8912dc73)
(br 57
(k 9 21 0xa910a3646a8f113a61850a0e384868f130c7a90916e12267a1e0d930c848cf21e41d1b10312233c4a8c114227476a2e02b07146c838728a61ec429863046a9ce21e1867d903236394ef035889109204c33dc2251308d91240c609fe21e6f8c711b0f20ea7d8769420ea428424c91f43047f0751424088d8951f65683d8ce10e1b43e8c71e2728f70649e2304878ad274e30298ea18633858a1e21e3888692212243d071be23612a338bd1823d81dc872dc2dc4487b1f23f42dc3890e7283a9d27584e8891820ea438608e22043ac6196221e21ce109d10e6483c9f20ea2b48507290e31c2550d10a1acd910f1f23eca110d1f63d4439221ba274488f516e19a1a47a8e11be438c73c40f2438913fc1021e45090e2445686887721463a120ea2844383f992214e932c2841c2449522547587f1723f4284a50a90f24384a8850f121cdf0a50ea1ec4085487f1d640c768fd1be4398216e39c4246d0ba354618ad244f3)
(br 61
(k 8 17 0x16a1be2a43e8c12363dc31c953f40ac548e50f28a837c8d85e90e3dc790c711a308b510c31c4545c9be30c8782b2141f4284ff2361c618e798c92e446ccd21619a3fccb0db1e646ca511b0f22a4c319c19cf31ea43ca922a1ea2844287939430c879b221e2a83c833942214f70e30463a4348a11966085a86395236487915182158224e318e2182e48d3f43d4454e92228d87a9e23f84c8ff0ff38c898cb1ea1f44442e8db05d46c5a92a226858838f92842a4fb0850fe2a45a87d8f90fe3c90e21e46c46ca90dd20e1948d8fe42c6d8b50ff32c18cc72245b03ec791ca8a83c8e52a43f8b507f0ce2a84c87a9fa6082d4e50ce2248589946c264729ee1b2384528991ea444428b508d1328c9130b53ec5ca1e0da4545490f3cceb)
(k 9 19 0x988d89d38c7988c88d1422743943b9024044285e8a10963f82a89110a1e40acdf21c1d64386714a1bd0914c0ce5a83393a152428662322144e89912211a8088609d07108d122748c921a8887289d0f2244d109d3e4444a107f404530770de0a62782990f10a338428f10c23647f06e8a60f114c5094a434448cf2445484688707f1125490919a2944a8758b71724884893a21a32618224e50e51fc325091112b43c50f0891a2384508f921c264394851922b4848ce152808404eb099294368dd2442443b89506f2242745f06f1862dc7a8e71fc464379320fe8483f86d3e4164448cd1be40c1e26c8eb4646890e10a2443b848a1a275010d90c32744a8ff1f2464848ce6582745490e19c3e47d1be1126386f8c72541e4b50871122d4770791124044c8c72141328187598620e4046f24410c2885f0e13ac2444c91941c1422f501224404dd1fcdb16c0f216c689963ec4086196207932ce10cd16a274609f20f230484a162067482d42d47f40d110c30fe31d010c13cc2a421c9d14a1f45085491a11a6384e84e9f24c9b60672842845b05b1bc1dd032020da4387c84ea0232c8188105b3047f222718c6132192668e520e8c98618c748b91e60e530c818f31e42e4789521150da618f11ba6c8438813846083f8d518e2745c8e11fe80826480a061e45486192210231ca509113221cff0439e27084389930443c7e84e9b231c608df10346c384a90e92d51132c27443c871e636c4689909114421c3b90303a2147a8e716e3346d08120246c638f32942444388d33c40c638cd3050902f93a1e43e88390231c50891081454244cf3ec3a42744884e9de36c728c70913cc30a321a48083b8fb1fe244858e522254839c5f0913344550f40c17c879b21fa1fcb90c30be2dc858729ea0851dc8d9e631c2742751932c8187289d1227383ea22455093ac6b))))
(br 91
(br 67
(k 8 19 0x5283589d11b1521acc309538c489be13a46c7c86b0c616a1e4858991526d87c89137c7f8718a91ec5b0ef2263ec3ecb906b27430d0b06340c7f8589c60d630c71a36142798ce0ce1847e8851b20dc48996788db20e42c36ce50a938c3c46d8e34447e8549e629430cb117a1be2a44e8cd1968286d8a51527084c9f215a2a4fb1fc36c36c428bd2223349d2263e43d8ff20619a154cb0c314232c368548a136c8d1032442a4e30b51523346594a398428429112646c84a87f28441c719521da3e45091129414a5487f0da2549d09913a4047190b40cd30888ee2844a84ea0a2b40ee8694a324314569f212a212818da0a13b4829521f2022548b51222b4e1050a0a182888690a53e48d8509fe778568ff0c9284e50a5142264548ff42ceb)
(k 9 22 0x4343e8fb1f2404cb14c2b46f86d21e3645a8a91828c843c911862545088d9321428484a9b64045b0ad1020ce0f1194eb254508a91110864c8c60852942a48d2122c43ac878b52645686d8c12842a4df0789d60c43688122e3e45e93a358444f30ef1526491b1aa10a2a4ed17a2d47c8449fe0da1acb104e91a215050f114a36d170c511730c6d95a1e636c848bd284730b11322d4264792163fc87843c9d1624484e8912142a48d14225433478a0216a2844ca326984885291232433cb10a542c7f8f922e1c68288685e90d244769421421b4668bd2042a45e88494218a808f92343645488121e17a4882d8889051cc394eb21e4295a0eb19c3c84f0b634c1e5190b11174051b0b53e43250f0bd424950a10912a4255091f27b8f640d1715a2342a4a112a344354890f22e43c4c91172f44c8b10a1152708749b242c234254a90bd0c14149d1c20a11ac890b92c5010c90e71921ec859422f46a85890f1e65284a8db0db2745ea0a1623945e95a0bd1ac994244143cca92063442a4db1ca0d61ca345091821ecc91e2172204488e338519091091119274d70bd234708b506310256835912122304c90b93942e5011f67c86684e8d23045c90b12243c1dc6d91a2f44a88790d1e24c8488992240ce4e8a12d432c618f11d643cad0a1226274b10d31be3dc899c619a2447089d172224a90990e6354d14447f))
(k 9 24 0x2947f8cb384384b910246c2a5051b214a4c8709222165a85292a274294a10f12b42942a4e91422745a8ad3b41e46c97a1521cc408b92c43c4548789c2234c908d8d32944683f85b1a630ca1065899294610ad11a398568f20e64a86996215a489f211a244738ff17a0de508b50e31a22d4a50d33e5010809422544e81ec99162324b90709a61422a90513a3aca50eb10717c668d31425484896a8483a4f517a2544c87a93a424708424c3091264b50a10db1864e8ad091264b905b21212c3e8b92c43b45a89d11a2f4a54442f42365a92a16a7d87e8952163ecb10853cc16a2c4c30ad32c7991a1be718db1a63ac2b43388b9be31c3f4d311516a658568bd16c1e4630b92c49920610a36421439a361be1f44c8d122e638888bd1b24888688d22e3b4878d118434c36c6b1865a8828ed4240b28d90d1f238d0328423438c510d62041aced08116c4149908d1d63d84c88136c40c3c8db1c65e87183d98e46c808db22e204c92a43f48686306b2c46a90119e2f4828758b517a2c43e8b94440544545b1aa08c1aca11d22f4809da2222c45c90534c2b4508d52123345e8369722c4cb27519)))))))))))))))

set_option maxHeartbeats 0 in
theorem closed96 : ClosedState 96 238 (Nat.shiftLeft 1 96, Nat.shiftLeft 1 141) :=
(br 92
(br 82
(k 9 27 0x250770c6268390f90f931c7f07d11e2fc750fa2fc6fa2a354508e70da1dc611052ec2ed01047a0a17e8a9b60fa3447988d1f22ec8b0d522a8b882865a2a7782fcf922e31c4590529c0ea2690721244c82867106174798bb2164048b9ea0ee2fc8b90511523c1fcdf1de1b41dc5d0d642c5d9013941f2418951ae2346383d0b20ee22cbb1de3cc4550106523224c7d11536cc506b0e63cc2d45906f2ec37c3f90b394202298b71a26b88497e8683b8691f2424828632221ca658e71263d41250d04591e435012b43dc3188a8ee22c568e51b63bc6890b2226c8438670ee37d0310106119c538379061ca3f81987588e568559ee2fc2846786f17e5d9fa0421bc31c37879394829010d9202348638f7344404eb0d915421c5f8db1161be5586f8751ecf30db2027886387f12e3ac818f72b41bd0b3b4222809191ee3d451851a2a3b436c8591313619cbf0f93f41965f88b3cc4050d0c3062165050832021643587b35c1bcbb2740e44d8e70ca22c3d90d14e24c24d1508b0f320c8b89b1863d45aa060ca88822cc720636ca10819167e83948b0f66f8628a921633c35875126274519960de3f48889d2ec9f)
(br 76
(br 115
(k 8 22 0x2023f50108f3dc848b31de3b46706b1f25a85a87b45c08c6da2215e23c4f87b1f615e3788c9be3bc175170cc1ac518cd1f619a578719e237c7e89f13424c44cf718a1ae719170af1ec11cfb2041ac8c99e1862bc4b8b313e838698b71ae23c418df18633c71a1e2220564f89711913e2d8fb1267985b8769461dc28c830cf2bceb07889a1940c8a111a0cc4a8c51ca3b4464231022d4cb0a30f61cc4187b90237c6789f12e23d0b06d0672547289f1665d842c9d0ee27cbf)
(k 9 24 0x3743fcb702b1424f84e8b74341d5150f716e19a21cff1fa22a2dd1111c3fc3fc9310e3f421ca108a1c64e8b31ae338158ee10f3dc971362d82d9ee3fc6b82da0e2cc31d090a13f424c9d04a9c6438439071f682831cb34346f07f8ce20a3788113e538434e1087374788ed1171426d87b9d60e51ac599fe19a5391e13a3fc34d1704e9ae7c88a86b38c3fcfd1ca1b62d87e8d714e4548708f13a7b9071fc1fe41c7f14e3845986b1f624caf05b08f0b61585198e1a459859911284454088c72bc1bc579c221a1fc358d11ae31c870518fe4e82848f1562bcfb0a129cef11108e25c7f8d70950ea1a4c70d711e49831d0f146658558d520a1ac7695e0de5386b90f15e24cb742c35c3ec8f15e19c798f710e29c868fd20e45c3ac7f0d527cbb06a91e11e4a87790e34410e8a91a11a4046a9761de668669e213e1dc579fa1aa114444fd2d435c22d0f13e3cc9d08711a7699e16a384848ab19e414658f31a2434898899da42c3b5071ae2dc3b4ff13e1da6e8708ed3ecbf0931a632c23c8713628c1fcbb0672fc4b8b70d11de578718bb16e3181383b0de18c77a0e0c33bc5b8bf20e38c770d11da3549f0fb17618c5b8ef0ee1ec65a2e15e3444a8f916e7583ad0f16e2bc7f8519de16e71857976729ea1ea1dc425190ca2d4468869aa11e6684681ac8b4344e8cd214214bf0b31e66e86589510a7884789f1667688688d1e22d46e87717e3486a9561025384f9191563ec4386f284224688858d629c678bb2bcdf))
(br 78
(k 8 21 0x20a3d8ed222384b311e3a43b8e31c229c7517e1d21b6798ed1be29c3b4c31fe3748707b1b67786f08990e1d4f51130de7d86e8f91ea334628fd0c3444828bf464232778bf1ae36c598e32163a40561a4874047d9ce1e2444828e11da314254f50bf1da44cd11133a41d46f1f618c3499e05f91626c5d85d89b44c1ccc31ae438632163e433c5f8cd1bd0d10d22246435cbf1ba1c2718b30689da385130cd1f23b45f9ce17628c478d73ec930e121a21c5f8f31da38c4345f90b1da7484187c9e61da5f8bb1a2898438bf1d2738828871ba39c6b8e936c2a489a1e1da39c5da0216625cef234144538498922ec4588311e43c6186f88f23411a49a2632c44c5f8d115242d110f11f2414539111d424cb327c2024686b1661662a47390d35c26c829f23d435c770d738c538bf0b320a40c549151d23d4538bf1d4b7)
(br 70
(k 9 22 0x30c374fb21a1fe6f8375152127986ea0612642c5a8bb19e41c628cd39c39c454f336439c7191721e315010ad11343426cdb16a31c4a9033c4454869de1ce16a598c313e2dcfd0f31ba12e778fb08f42c3cc9f0e330c1de619fa18a788b70b306527c498951522b45a9ce1f627c5f8cd1e68aa222a4358d94346288495a21a8a8cd1fa45c23cb50fd2cc2dc8b0b337c779033a42ac8087798612a3446d881a16788559a60ea1ace90a13f433cff0e93645b84389f1567983f8a93750510909f4048a90d04d8f2404ef0952027d84f8fb40c43c698d92068286789b15627cf30a93fc23c508b515e34c599fa6a8868f319641c568d71ba3a4444789071fe3f4598c71d271845a060ca3146a8b512426c1a48b44c22d150ad3bc22c4d89712a22a54a1e112829190578bb2b45991516a3a9c21761d46a91523209a778f307536c358438d540486837a161c220c4b8ad1423f84b8e120639cc50c522e22c3f843a022ec6893e21a1e68a89713e2bc878488cd2cc8192612638c808c52dcf910910937c1364ba1e4048184895e1262a8578911d426c1bc911f640cb5081414244578b52022fc7f0391d21ec598ff2a41363c89335425c3f8a90a924c868709363ed1507190f25c818e742ced08c883212678888d61966c84f91611e5588b86b2dc4145b9122bc2bce30af21631cf90fd0b621a808d90c723c7f06712a1dcbb08f10d2bc7c8b512a2dcc507999e38c5d9360771964f8af3b4eb)
(br 58
(k 9 24 0x66859926888f518a4f86e94e22256849a1615e3344f8911522b4cf09f1b65a8798e71de27c858f51ec1e6539fe06e93e888888d21d27886688a1ec2d4ad2ac15a888e922a3d439ccd10f0d14449f2042ac4f9ca12627c378911a615e418b51b67c8424b314e6184f89116a2ec2ecaf2121022ecad0811565985589f15e538668ad2a42a45389f21d0509308116a4f8439224248a8778811961fc3588f166518898f91ce1461a4ef0f62246795e12623cad0b538c454378b31c63c4a91151e228c39ccd29ced0dd1da1ca598b515a4548281bc9310a454a70f52bce10b30731662ec7593e20c719131ae424122898ab08327c5d8e12bc15622c85a0e112598e32a4314404b328c28c7d35415e4988110a1262bc519522b4828893ec3b4538b51a215622ca90a928c39c8387916a3dc828d71fc28c2d4933ec21c5a8731ae4f97e16a13e3f8db0aa40c778d90631663e85f8da0fe36c818ef3545d8f50f51aa5481c4a91fe44c7a8ef3941ce778d53742d47b86a946212578d91d614e3987c97640c7298a11123cd30848e633c778eb1b240c698bb0fa8c9420fa14e28c479ba404444af20a2027a87a8d120a378464b315e728838a727c0f43699e2fcb702d8eb1847d8bf1de1b63545321e09a1b42e8cd4243bc6d8f12164584595a20a2cc638cf08b3bc7c8de15a1745f8a33841dc3d9190f92fc708f12163e85087b21234c418fb1e23851705d91527c4586d1526885687a99a7983d49f0fa2a4508ad30c95)
(br 73
(k 8 22 0x790b41086b1961dc628114cb0ee1f46e8a220c6683b4628fb124508cd1741448f0fb2cc28ca708522a6b8668e915a7187d89509f19e2e90b0853fc3b44588a12a2b4e71562dcbf05a8a219a2e8711f616a5085f8c2186428ed3e43948787695a1125a8f907d334428950f93145da262223b41f47f11e0fe23c850b527c2d4af0e5176334ff08516a5f8898cb21619642c7b8bb2cc7a8659ca1165fa1e21e7c8308892b4690cf08a35c6e9171fe154269070ba1e63e84595a1ea2dc9504a96e7484d8b52123e46b8d32161f2738cf1560fa2b48a8b53b45ba1e16e1f23087d1163447d8ed21211e3fc5b952136388848fe1f22fcd33348110b0b718c4582fc539163e8358a317e434748bb1ba4083e8bb2cc23c5f92a12a549c21da4341bc7d0953341dd030fb23c3f84a95e095174bf0cd1762fc8b0bf0c68981cccf11e3cc9f0fb1ce38c798cd2ccd5)
(br 79
(k 8 18 0x1ce2244d8878ed21e1c89b0f62048a9aa2a8c70778d20f44343f9aa1164096a1523f48c8ef0d71ee668c70b439c26c7788c8aa3f4f716e1425a8da07e8a941c5a8922845d02ed0721e2d42b0658da638158ba454c511520e1e42844142e8f27b88a8b54043a4558f9166768839763281743946d0ac639150a91945d82a82b22a174869120ca4884896a285170790b722e19c8117e1366a8390ba3e49501a46d1e44091720e414194c71f23146b8d522a174a70af17e32c889191160f71acf911515e4083487729cad)
(br 85
(k 8 18 0xed20a4487b3ec1ec6b1061da4d8708ed1a226d130ed0f6384cb0829de284a70e1142216659661da3947982108a7188585088a2ec87876986838818ed20a1124297e08b1031b66c90d38443d052b4214768c320a2d456a2215e26c8888515a0ce6587723238c2a44508530c36cbf2041c240cf719e404394b30dd2fc394df22e2d43f45aa2216a868394a14145688687d1ba2b4519b634822d0f10121e508d10da2ec3885d9521be4481585088a488429e608a3eca30892fcd5)
(k 9 21 0x5387f1c62cc3e8bb21a0af12e2e854851444cf0e50fa7c86e87d3b44145f8d20ca3143e8ad12a7087c9ce15229c4d8a32026a88c9051aa1a47388515e186509b637822c47942116448970972151309b06311c3986a9061dc3588f06944441c6a90d1a2378a70690dd43c318689ca19c4896608a384319ae0fa444368e11fa374e30fd0d2355130e12fc1bc3f88f122828378911367c96e1013e47e8ff1ea08a2b42e8f94142fcf31051f2348349ce1663ec26cdb3842a4569da2261064d87d07d28c548ed1122441e47792a16a0f251a026a82cd1314e1ea7086906d1521acfb1c61c64a87e9f22fcb71ec2cc254668bb33c8781acc320e458679111e63946e8b52323b445a1a15228c1988b3ec1646b8c521a21a459051f6116518f50af43c28c4d8a744cd509513622c5f9053e44143a49b07d464598569f611e2b50d07f1465a87d95e11223ca936c8b12e3bc418ad1ae41c6e90d1e60cc748f5051a0e878e310d2548c8f938412a6f8dd1ca1c644c4d8d50ee45c8395e35c478ff0c51b237444a1e146828bf0a713625ccf2dc8106931c228710da2b4548790fa768768898c51442ea22222798458658cd39c810e51fa4451905d0d235c538814343b4408a13fc21456a0a12e22a114a115e1da5389b15a7c85f8df1c6196768669de3a4315191761164087f90f1ee38c9b0cd1427a8508c744c2b50533c2845788b1661a6314911d21c68991916a2322249b0211064144485d2542042e9466d8288e51be38c6b87e8819ee37c7f90215e4a91106f15e2fc7f89b3e4b70c51ba3f4328951da1f45a8b315228c464ad0973bc4345d8db4441ece70ef2bc2cc77a061021247c8a93d426c5d8b315e21a4b8fd11e28ccb38487)))))))))
(br 80
(br 82
(br 93
(k 7 21 0x1da399ee2f4888b722a2228b8d70f720245c7a8ae13e45c650c91362dc36c6917a7f8698f70d31ccfd02b906828769261ee86824c730ca35ceb07111a3bc418d343c3d437d010ae43c8285ba1a3a46b98621a22c4f8bd1b645d13049113194399e611a20c538b71ee27d03)
(br 126
(k 7 16 0x25c7312e6991619657827ccb29c3cc5b08c9a644c7b0d30d91a63b4cb24c24c3f93621e13e698a713613629d031032bc404b535c1ea27c379b208b0fe8b8ad3143d4750f329cc70732dc404858bd1165584d8a71567b86b87696e404458af1ee758254970ee2f43f8a7156718658c71c634c4d86c8f527c738b70bd2ad15)
(br 138
(k 8 19 0x32c9310d26c26c8b1ce1ca5591709b3ec2ac8d07f11a1ee4d9c613224c3189f0f222c18c4985b3e4c50af0a738c4d8379564350307488b1963789b0cf2142f8498e31fc55a160fa18c2548d0d61e43b8551f226c22d1730c0d66196e0d91fc348591171c47484a88b1e43a83f9f26984d87c92632c7684f8c639c7d84d9c62ac668c342439c828f90578ba27c46a062ac6584287544c1c6378751a6858378710ee87a3212626c4581da1632c6996a0f124c558f923238cbd)
(k 9 22 0x4244249f0c713e838414d118e27c848f942c18d0110b1e6728799de36c3a4394991013cc4d8759263250d1561361e6849fe1e213624c4fa1212e26cf71ca38c6f8ab1d65e827d0915e15e808d718a13683a061de106768d30d333c404a71263641c4698d90ee2a88d0f70f93b4728832061ac6c9360da1e23786508613e3d84f42c08c2d8f108662a1e18e0da3d5090c643c80834d0f36c11a879160da24c718a740c4a83887f11a42ce508490e1ac4c87f14e868869093dc42c728e71ea3dc9f10f3e47484d88b08b1fc434d32f5130f12121ee5e9050f735c6a88b0c72bc2bc4b9a213e22ccd0af12231d030cd0d140c7190917a5585e8a718a6f87c89b0c61ea6484d8f24344c8788431cce508710a10a2787904f20c37c8b0df27c27d090f73b50f1010c63bc4583093642cb5444618930f629d0f22620c36c6f8d525c3f8899ca18c20caf0a71da4046d86d9ca398698d711e2bc5f9e212e1cce310f0f9076578499be1be3f8e31a66c820c4990d43c3f93610617419c9f1c615a3447a8e31be3989b40c11e388870931e41ca4b8e31be3f8858bd14e3983988740cc710d10e24ceb45c2bc33cf12120c27182b86122e22c49a022020e220ccf1de87871a0641411a368790ce1e23b8828f61cc20c82a1211e39c719111e641cd131424c6796a1165e8758cf1ea38c818af1563944990b17a11e2f4418bf1cc7504fa06314488af0e325c6683ba1e0b68094e16a3946288d06d11e828d50ca15a14c790fa1d4399b28c8888d31e23143b50314e0eb40d0107337c29c629031be33c80a1220235c6789f364b7))))
(br 90
(k 9 20 0x710d63bc678d30f63d41ec6f07d8f68686307509b4447982e9071e61cc4d9f21367685f89b3549310d10719e498f31d23bc7a86f1a4354136499da2cc798539d21e68084648b202254cf1ea1aa1a66d8753bc870770be20c4791120a0ee344888ea29c4d8510f11aa6b818a0e5b87d8871de7384a8ca38c3a9ca3b48a8738ee22c2545f98e2026a80c88708a41cdb06f17e5985988f424424ef0951ea0ec808ef3e44145f8f716e31c498cb1b62cc8aa1a1ea6f9321261f44247b0d21d6438338738f90ec3d94603e1fc6f96612629c5187b1bc2ccd70691a21fc8b0eb10622a718e91e63d4518fb1ac112889011013d47187b1f20de7e8fb097464848e60fe3bc4786f0f621c5b9365e8888479321ba5e83a8b31327e88890106941ced0ed1192f4789de222818389011ba3bc819aa1ba3551710706f19e25cbd1de1da478ad4341e67188a92a4443ed010d60d624c770f326c8386a90121a7784a9667c85e86d1f2404568ed06f4347b88096e828498751062dc5785310d1bc31a166186a86a9660ba5f85f87220a23c424b31aa1665f8ea18e23c7b8d521a4c84c861a0a2cc6908f1aa29ccf01da1633c6a8f32f49f)
(br 118
(br 94
(k 6 14 0xca698f108737c4884d9ee1528a8338f716e7e87a8910ca398499d616e26ce510919e2cc344cd1ea2dc8987b8911ca4d87e9864b8728f729c4344e8a71e21ca4984d9668783f87b93630cf3)
(k 9 22 0x26c1363347f19c2263395e0ce7f88a8bb1d63783391e1130672ccef11e3ac578599fe438678af0ef2ec770bb42c2ec3b83395e87844c87087454338a91661dc21d0f37c15c3eccf22642c878872fc08f33d1321e3ec6a84996630c858728a937c21caf08721e5f8648d51267f92e08f19c7f8370ae226428af17e0ce7a8438ee7490922625cb30b322c419010fb1668a87f19623c7287d9130fe5590b08d15621e4c9761522ec878f118a6781c5032265f9ce3646790b09d21a5d89710337c7e9de0f2368db0ee11340ca90932cc758809f60c913c358b320220a438791d27f86d8fb1fe3ace50e72fcb716e779050e53ec868c915a21a26cbb1e610e6e8ff061a166587790d1ea3a5090bb43c19c6f8b70a921c3f8971e68985d8ee0933ec3951318a136549090e93e43b8cb2fc3e4688771f61f25fa2a264f704387d91a578931ea02e1ec658df2ac3d45792e106216398eb15e5d8748848f6214578732fc4544589711e32c558eb4343bc4b8911063d4898bf2dd17079a2a2ec578c30868893bd0317e1662fc8a8e743c3fc868b31ca6583b91517e7b8328e319e3942dc728f31ce448f721e3147a84e97e13a68a261221165f9012063245d8489ca1ca828868bf43c678af45ca70af1051220fa4196e32c22c818af2ac454428f32cc2cc54a1222a40c458ab202424cf09719e6d85b90b1165f88a8b7126538458b337c7c8598ef1b632c678679563dc6f82e88d1a22167295e152244b70b33cc40c7b97e10e18c498c529d130849560c6578930eb1fc2bc971be0b73ac7d8ee2a43c48b45c21c5980e9561225b8678871fc1fc8b08726c42c930f723422c488453141a46690918a3d4a94440b62ac758c511a818770ce24c3dc7f0c325c3ec4b9520d23c4559168686f8b314e2bc7b93218619e5787e9662fc4d84289d29c2bc8d43d07))
(br 94
(k 9 23 0xd21f41f5150ca8483f88a8e222c870914140d2849fa0fa23c3f9aa3cc254730dd1d22449f12a3b8dd09523c39c6a8fd21c444970e211520c4b8721ba6d8478930ee2a44b9110e28681589508a378698e927c1523bc89176829860e3244e508b11e3a48c89311119c22d0d0771ce3786789318639c970931867b82751919e24c4b8789462cc8711308f32c5993e66830c970f60ee23cd30c338c3f84190e3cc4046786791e25c8b1110c91fc8c87118651837c8b0e320c3f8972ec2243f8e91761c49f0c90c922c478a342cf508091a2a47790b1a61de7e8848fd39c7287e83b8ef394c909f16637c669f60ce4346f8ef10e6e88883593e2ec869011de7a9d6069a22638cf1a2464808930931866a86513a09343c4e8dd2cc38c8c89d2ec164328268de33c3392e6b884849a2a14c8c84887d0d6424a303b9463788f02d1cc1a65190b1f64b90503599e2264b90522c3c47596612e35c498cf2ecff0f120e42c778fb0d546438c7787f1a642c6e9ea1ce34c39c7f1de1bc47a021943d5090ff21639c479fa1ce37c6390b176829561d23d45d8730bb0df324678ef33443c779861763cc7287310e21a7aa3213a354598f335c2a4ff0551ea3cc548bb37425c8790d156858458ab1e630c598831768294e0fa3d42ac91216146398258692ec1ccdb20a21c274d71092cc3f43f86b07a25c43a2610e3fd0d2dc3d479812c2e8c91f63346b8f31ee8a86520e718d10f7354414db0c71c6728444f721e7786da121462ec7b8e53a43947b90d13a38c798d3071454748ab32c36c8a8bb2dc9b)
(br 106
(br 62
(k 7 17 0x1267ba223e4718ef1062546e843459a065b86f94e1b240c7b8911e28087b8e520637c8590112a2cc7ca26222758819fa2027f83387712e15c858cf14e878498899661262e8a70a73947c853a1a14e8087396e3fd150cd0cd29c4a8bf2061e429ca31fe40440cb70e336c27439a263f519)
(br 140
(k 7 21 0x5b88f1be3647392e37c718e535c13a788e330c3c44e8e71ca4386895e17e2bcf308595e274f904b9ae254618f91ca8084487309a1b22e9de1261545791a0931040b4d70aa7e82e89d0db234168551fa28ceb08a99e2a44e8f90bf24c9b05b05a2ac3ccbf29c17c778a712a2bd0d0e50a944c4189d12a10e2350111133c26c9314e668668a31b24142a9fe1522ac4186f8ab29c7f83092a21a4c84a96e3f4f5)
(k 9 24 0x10b42d052fd030f13ec718f319a1012fcd3085a0a758df1011f66c88d152255051264046b8eb192334859ee29c42c4690339442cdd06c8912bc548a320634c6687999e1365f8489ee868868539de21a6e8830833c43890143c2bc29d0f3e4202818f11de37c758dd13a28c548cd1c63e4f50db15e1a468866a1a2447a8f73f4414879fe2162165f8ff19e38c28cf51ca414156828dd314538df0f536413a549fa1b242c718cf2bc395010f111224c808a72cc11e818f71e62fc678a315e16e7f90114e8683146b0863dc548a71fa3d480a1e13e274598a73e5130690f242c4a8ef1e20842c8890ba1e22167289521a1c8fd14e1e25481c9013643d47786d9b235c868dd20241c7e8af09d29cc90c30c62886485594e4c82c8a921a394394b71924d8348ff0f71c66d89516e264539a221a28c4e9f28b85f89d11317e7b88d09d26c3287d92239442c818bf2bc2bc7a8910fe234df07f11a2a48587d96e7584d872a163d4cd07192e3ec18cab45c11a7790143c18a579fe09b2743287507a1344f85d10f2fcd309510a2dc394871262344587a8f28684a8931ea42c86869206244dd0f717e25c878e50ca214274ab29c2243c88d11721c3f8753f51108789b2fc44ca716e1a41e240c71a0e1f28795e1c616e4d8af45c35c538b739c2bcdf1a611335c469661ee0ea5f8a30d24e84487b88d20c3b85ba2e1ba4e8458ca1463dc8988d1063488588d1523dc538fb21424c5b8f71e4c30af0d24144d855116244ff0991261a446865226668808dd2262447f86295e12e6b89d1010fe8283596e1263c8f71c515)))
(br 91
(k 8 21 0x202404ef17c7d88a4644f88f4143b8e50d61ce418828ef26c414638d919e3744189f1ca1f50714e12a5984e8dd0fa1947e8c51ce3484e85488a3d4368e50fa2141c8952fc42434c6f9ea18a6c8f106d8e6728899ba2bc27c3dcbf1123744ea221f62cc4ea2a1b27e88989f2062fc5987f9f636488a0a3a8478bf1b23c40c40c44507706c4f8fb0f128d0509f444d71050dd3bc6b8d30f73ac8a88691740422e5f89b16644ce91133c42cc4d9131ae34cff0dd0f141486a0e2122ccfd0931467291a11a1ba8986ba162543ac6b8ff3943ec6e9ea1ee28c6d8bb1d6628868f540c3646e8e51ae4347aa2e1ea5f8758af212364818bb4149906b02c8a937473a2640444c35a1a0d67a8e509d0ff374869461ca45c7f90e21a394bf07f9ca3743e88093a7483a84f8bf2147aa0a21a21a3ec8f13a41c3d465254c9)
(br 124
(k 9 21 0x464628789ca2ec7b9b63fc5987390626c36c7287d0ba2267e85995a438468ad13a42c7a91941c234428ad43436c438f52023c41fa469c6274869133cc29c4148d13a3dc7b08a3e84e8de45c4387510a3941148d1fa0f617e29d131b24043185390d1bc4685610e1bc858f70ea3645398e10a20223cf520a56844c8720218c29d1921a1bc21a378830c646a2a1462fcfb0a711a21d0732423428c9d1063bc4288ca0221c244758d715e3bc950bf11a728468bf146838325151ca3143fc8d0f610e86a26087136898ef20223c454832b421c868af0de5388a87b22e4644d8518d62325d84386f20cf533c31425d1915a4247e8df0c529c3f5170974543ec3489110e26c7899e498538f101f25431c8508d15c808788c719429c788e61fa4788286d92a86829cc71263ec8689b314154168412121a4878bf2b414e6385491523c2550d3d49f10b095464698631de1941eca903e90d0ba3ec8392a7a84e87d1d445c6d0f526c7884a87b0f22444389322226c3b88f3f41d5050751ea1744387b0fa22a4e8fb214c30951151c662887a1a37c738f11153ec1bc46a0a12a4447fa2e18a21a4a9051fa8c84a90d214464f511939499)
(br 130
(k 8 19 0x830e20ba3a82e8c314e222598bf21c21c314bf36c1f63bcc31bc39c29c450870bb2b43f47513a61a320ef1e26d8570bf1843a89d0d913a6182b8db0fe448c505721a8586d9ee468518b314e2ec3a8f31ea7f8868db1fe39c6e8570c31b6479151e21ce234b326439421c868990e47884b0c31bc3145d1193fc42c6191a3da023cc8390f05730c1bd0b18e40c40d151b23147b831d1529c7a87b8a70971751706d1525f86388b17e7393e1ea15c1d42b98a1071de6288510c868dd06598a178378ff3943142b8ef17e3086d8dd0da4349d046875444378ef17e3fcf705d1be1bd0b0e50ee1a45f8ff2ec1326e8d119631c7294e5584784393a2ac374750bb3947a85d8ab21410c41ca70fe27c2e88531c3bcff0cd0fe1d41fc9d1ca328538bb1f6154858668fe3d50d0bf21e464758ff212132208379221544391113e4a87e86194e3dc710fd2b44647a90d13e23c7f8671ba1be394772a4c9)
(br 76
(k 8 18 0x20e1f645cfd1cc758fd18639cd107e98a848c91010ba3f47590d1ee6c86d0ff1b64447e81b45d8ca868d10f71543a8df234404868d1214234f1085a124448a90d1093247d88a90d4043f4f125445c7d90f1fe4347b868a2622e8584694614e558e710736c39c8b98a6e84790d156454888eb1ae1e6688559ba18a2acfd0ab3c42ace70ab36c42c468e722e7f99a0af4547d90113e36c2bc648ff1f68687fa2e3c4739ca0cf1742ad110ef42c45cc91e61bc7f9ea1924345384a8a71d620ccd09719a8884b90d34424cfd0e312a20cf10953d42542acbb10e29c68a260fd254628f540519)
(br 70
(k 8 20 0x21a4a89f0ea19e8a9d21e66c871a023bc0de799863c431430c5d10a24c4aa160869e641c809866e86790b2ac2ac8c8ef1ba2cc799fe2063ec838df2023c4858ff3943148089d1d242412cad06f3742e8ff0ff334728ef39c1f6678d31c63ac778f10eb19a858dd1ca0ba618349ce8b8718869011be629071d219a2a8ad1193946e8898ea1b22ec548cd1c6314851ee2324a8f136c37418e3fc9d0a93746ca2a3bc054146438aa114779070fa2450d054a2a1344e845424374751150554343a8dd06a114ad11510b22e36d0d2322b46502299a1528a8ef1ba428328dd07615e798eb09b12621ce310d0b4858e70921cc7f9ca648648578b31d44f8598a91fe8a8648ff24c194db0e71227282a92a7e83a88c9ca2ec8082a4e31123dc5d89d1de6d8668ca1fe4a87290a19222e80a2a1921ae72a1621636c8a93e1e62321ca5f9b66284390b1de13e2a4db2ac095454dd21a37c668fd30d11)
(br 58
(k 8 17 0x1bc1c9ce40c39c8709f0de30cf320e538f318645c839031f62e84b11936c1fa61a262061fa8990b096464848f60f72fc930e71b67f829cf515a3747e8ff1ca558ab394848e91ea206478f118e3fc3d47f8ba18a3691311520e42c898fa2064e8ad33c33c348ab13a21c8a8ad12a12a4f83e8d71d6858519ea13e3947787d13a798778ab3742cc3dcab3f414e859fe888849011133747788a9ca15a224fd0933ec14e8b9153d444c8a8e512a22a54a0e14e2a44e9170a9046568e50671e634a220fa2b4478fd1fe2544e85d464c9)
(br 52
(k 8 20 0x49a0e20e7986f1ee3ec7791306f39436d172163d433c6d9561567f8678931ec27456866a16618fd0ab14e2fc6b8869ee41c7d90f1de3c42b43bc8b9b64384546790e7f88a9e618a33c2a8e52163cc598c30f72fc3cca71f60f317472a2a4982b4c31ca1ca558650e51ee438a71e689a2210e33c2ccab39c2fc758d718e1ba8b8df1ce3947b93e0449ea3e82295a3f48b84d0f51744047a8891fa2a87a87a8e64341d88f3341546690d1fa4e8868f51943742a47713e15242c7e95a0ca45a2a11217e2686d22a45c2a865394c9)
(k 9 24 0x15224d0d10738c4e88f0cf3fc3986313e13a374314931fa3348484793e6d84788310a1cc4f869a1a6187a8cd12a394274bf13606f8de36c7387b1e645c7fa320fa4385f8772ace30bf1ea4048495a2161ea38c3e94e1c44d9ba19a374568bf11532cb303f096144404668c31ba3d46312a0ab4649f0ab0fe24d0b152838438a71261ec4f9fa0dd0ee26c4505a17c5790110e22e42ca711e14641c8087b2fc1dc5f96622a254438579ca45c598ab32c1ca2250727d0d0e50da2162fc4f92a232228618aa1663283e8e52ac30c85038956464f50f710a39c6b8f67d81a91508a27c2550d0a9126254e50aa0da558728cd195191d2444848c32024348389515612c318fa1ca1ec850c310d24c3d93a22a5682887b11e6e88389d17e2b46e90e14e1ec479fa14e17c21c8f13e10e5f9ea8986f90922226c228229860de0c2668fd464194ad0651ca7d83d8962323190122e41c222729011b65588c8a71567a84a8cd0952745690e779923c4212438fb1e636c498738e20426986d9521b627c438de1b64d867a160cd3c4798e71ec32c738db2ac27c3d47313a1bc3ed0d09d1ea3ec4b90d1ae3d8218868d63bc4a90e10e3f43b89f2a415a4f87a8f621c650fb0ca3d4ab32443c43855a2e156818629f618e35c64a16156192438a73fc21cf30dd1fe324618f141c21e3fc6990e2ac5487933c3d4838ab1b63186f8fd1c63ac788cf1e64982548744c0dd1e27a90a3141acf31fa2b49f4445d)))))))))))))
(br 86
(br 90
(k 9 18 0x7a8ab2061d4518749161a6498831f235ccf0960be738c70e634c17c698b314e558df44c24c234898e51ba1a4708f91a63d9e614e1865987a9e623c5f8869ae3585599e324598699ce1de408be30c39c899161031ec4386911a7988082fa2640c75045a2611c518c320615d0f32c30c3e9031221225f8489de2065782f88322222a25a2615e7985f9131de2bcf90c33b44445790310a44ce136c1c43a4b304d24c18cdd11e25433d010af1ee418df09314622d130ff1ae2bca707512e24c519968586b8bf11e21c2149f1261de418728bf20a6586589d0ed23c3987d44c41cab067a322ac4f98e7582bc9f186434349051f209636c8d0f93b41d46289d13e4081790b3242743588b2ac1be3a8e51163f86f9ee7d81c4db12a0b22543fa262266f849a321a67a88c849a263fcd10b337437ca70c521e22c3e9961ea464d70a71b27793611615e244930914344345189b22a384f50cb1d63d47b10d1e209a17c65a0e3bc8d0951ba7d8578a3166122498fb21a3d43da020964347a8690e638449a260823247086b16622c6d8a32ace3)
(br 78
(k 9 24 0x871e61e6348ff19e32421cdd08110e7686690d2543b43744f0ed1d44f87998a2544249736425c6c8c536c1a4b107512a7c83489513443cc30c907529c8c8b113e21c5f87f4543748a8f11d63ec3cd0d1fe3b8748f1212404768fb1011c26287d8ab37429cf91093bc21cff10b1f634c5f8e31da3e50d0f12123b43150121a156708f91628982ed0f0a93745f8f1454434438b10754546e8c51562fd1921425c4390d1f226c849191562ccfd0db0f938c25c719fa0fd324589d612a2c4f70c31fe3ac849da0ed22e648f9162789260f11862a42ec4117e1523c4d3214628a3166828698fb1e638c748db06f1ae838eb11924c20a8c96222e4647d9150d63a4c9077a0e20a3151917c425010a312e232499fe19617e758f321ce708c90d22a2fc811f23ac8581e91517e464cf1e61bc434434e130c1e21b4e10c324c30c708f90de288f317425c5388b1868284088b0a330c498ea1e630c678a31263ac870750ba1dc7d9621d2414709092023747c9da7a833845a2e17c2d84f14608c41c4b0ab4543bc5f90e20e4549b0cd1c23d4438bf15217e75847936878648ab0ce3d45fa1a0ef146339fe09330c7f89b34c27c45cbf15628c37c9b09b156538d30a71121d4698ef13e83a2619e1864f88f14e454758bf425030950fb2268b8eb13e33c7c87a8619ce314c70a314e3ec44c7d3643dc3fce71d6818618cf2a43d430ce71e227c759a610339c758870fd2acd1053a2e2a430c5393e28c559c222e3e4678a90dd31c448d11f6404ed0830a71f421ceb2027782fd1512e6d84b8c713e30cb30fb1625d8708ff1ee3bc768d943511)
(br 113
(k 9 20 0x6e9ba294fb08d3f429d010eb2024187e9012ac33cd31ce32440ced0fd19a146728c7192374768a742c42c559e22167a88086f88b3d44d8d71463ac6987d9012ec3d4ed08f13635c708ed3c43d4f945c4042bc519e214629cf91ca3747e88d10334c1127e9563b5130ba28c549ea364688dd20e152728478b315680823903152224fd058a023742c8c532c254548fd3842047084394a214af0a33c43ec51976878438af0fe28c28cd11361a2498488e10e63dc4a875112294fd0b315624c7d8a31366e85790f2062ac728851ee0e6618d117653842893116314728a51468b82b8e515e3c4528c50bb1ee3791a18e1fc5395210e3ac34cf51c21ca3d46f08733ced44416c26c7911e3fc2f4429a62541e4698fb19430c930a91461142a895324314858c71fa45c778c912a34c8d0589ea1923e8e108e42ca71071ee37c648a72ad0d21c4886f21c528f71fc5d8b310d1ec8085e90120c1fe768d128c43451a26106294519012ac30c598bb20644c558af2343bc850f91a63c4648ed14a18e2e8a30cb146878ab22c3bc698570ce28c579520de34c8b8ef11628c548ed2242348090d0ed1168991e19237426ccf09b2ac5294e8a84583c86d1462064494e36c2243687514e498910a331c244518e11a6598438a31228a87d91e1fa40c458bb2341cc488a30c7234a50fb1ea21c678a7254bf)
(br 85
(k 9 25 0xdb1f4db19220c3708b2447883e9ea0fa658528c23743cc6f04884605a529051ba12ca70bf0bf08cdf0a53442fc598cb20e66825a121d240c6c8809b621e738dd1030a53ccdf047112434fd1e210222cf517c06e529f610a234459c219a40c748fd0bf2323f48b9e63c43c479a121a636c7d08b3ec124459c20cd29c3e88b244730450a71fc3cc8191608a1fd170f30fe378464f31be2387e8fa1226890e0479a23386990921e498499be1be8082450329c234489b610e234f30673ec29cbf3fc2146e8df2161f65e8858fb166338419a21f620c688e51b42c4678f7115294518a73d48688787122a3f42f8a721a3e84188f11222c46a021c23dc519092066584788a91a7885189f1f61c24487b91a8398613e3f45f88110630c4388907531c5288f1c229c4984fa1e1e243c8b09721e7286390f1a68a8859052023fca30bf18e33c5188913e21c47a060cf40cfb44c3245e8419c217c3248f07711e4087da221f65f83e88f17e27c638831a2425133ac37c7990b1f636c7e85889340c3f49704931c24c629d60c2102628b114e38420ce90851950f0c71ea3f45e8759b66c87f8f11fa374248d94549b)
(br 120
(k 9 22 0x1c47088108139c2bc2bc810db2350b0c511a3d88a88f1f632c8c8970a3234f704593e5e835842caf20639c7998a52842c4f8d645cc30f91c21ac7b8c32064381f4bd08b29425c518af2342349f08d0d642c4f8a91ee3bcc90e714662a0242c7093e13e358c50bd4643987710b23c3ac8709722227c658bd22c818bf15e28c32c2f4af17e22e5189f40428c4f88730c7501526598e3842f4d344c3f4eb17e1ba44ca30a930c31c31ccb17a28c4445e9a617a74a161f24447a9f61a21248595e10e1e64b88f1467b8fe0bd28c23c8a8cb22c45cbf08b25c2fd091111ae40c5e8df27c18e28d0b1150ce4588730c32c698d71be1ac5e9361ea7d8658a33dcb109f1fe25c4d9170c535c25ce70f718a519030a50dd2c45e85e9fe22e4d9a619244c6d90d22e40c7395e0a21ea408b12223944387530c2125e8811ea314529be4987f836c832f43b8519ce12e8988198614627c6d8649268784189b37c5f8389010974243c83aa0a07917d0d109204469960c52024f89b1f60be868bf1f24284389b11623d150f918a16486887087102214390871e443c728bf2a41e42c9ba889da0be20a5883b23245444c39c45962358e10e111c384771031625f83b8bf3b4214579f61ae1ac1aceb2061dc30c579f61ba6d8bf10e888414c51051e66987d0b118c438589c210e3851932c39c4f8db1921ec3f8e13bc89)
(br 99
(k 9 18 0x1928190b14639c88a063148c8633ac27c528910d67984089113e5f87989f13628c830bf1da1f4db06b9460a32049b10e3cc18c184a914640c738f619636c8343c1ec4396614e26c27c529a20cc3f5171b611e3084388337c3250b44c14a478409364444f9a61ae10e2d8c50c62cc8905b14a27c3186f0d211e6d87b08f39c36caf30c29c18d010a71cc3b8398fe21c5986c87aa1e34c5e88691a4149b09b17a1cc3187590e2cd1909b11e21c8306d91e2cce70831a61ccbf1244147f9090b342c4243b47aa16698ef0b312e29c4f9033f46888486914a3d47f8d710e2cc1ae429011fe7986d95e8a8234a313e3444b905216838778610eb15211a819961d6358769b629c85a2208732c3f8dd1fa40429c6b1d636c7782ea16898518a714a42c42c950d706e4b88710b0f647a1e3a842c798af22630c838190f51850f1de0e637c1c40ca1e20a4b9ca0f51ce879a61ea12c6b8f315e10a2bd0b1072161de798d12026189b0671ce32c5e90117e2bd131071e6226859b68a84d87994a1f44383e98644c4f88915e1ccfd0fd3ac8b)
(br 127
(k 8 19 0x1030d72443b8a91120a52bc950e12345f83d8891da2c43f8751c2234244bd28c428c30d66d8d71de232758c50fb2fc688ed0bf15230cd30c31b62f45f9764784a8811be30c254a91621ca1c22b8bf23246851a0a10a628fd2cc166588468a536c1be6d8d342c43cfb06f1625d8588e11ec0ccbd25c25c3cc5e8473747386e9fa1522882f9090ea3e46290d1fa25c8d11111a3cc598bd4644444783a97a234d308d1a6424368f52fc930d90eb2c48785885f31443c69926192234f90fd12e3446197621e23c338e112e768618a50d9125150bb166125052224d85d8798de2cc758758c53443b5030ed3f42ccef09b44c8710f05139c3d4790c3294848738cb21640c7788e1ba32c859190d122a798de0470de618cb41443cbb0e744c29442c6f1942f4588bb25c21c528b12fca7)
(br 71
(k 8 19 0xc319a8b85d98626c6b8af1c26d9051ea1de6982cc519ce1526d8d71f234d1307b1ee2bc808a322e16c3584989b1ce35d130d32ed091051ea25c5e85e8b33743645e8f534c2346e9262bd0b0d30793bc36cdd11a1a66784695e0a330c36c76a26424e708a9a67aa061ba20636d171c2424bf0f71c234c8486d9861662bce70f72126b8618d33d434c6da2622626c588a51768187a97e87834c4920610a7c8ed12e28c2044f8c91624582b86f1de34c818709da5d8244398927b87b9192262bc5d99a0d935c5d8b113e14a61869a2626d0f3ec11a35c588a517c828f51c23244b8fb08a9a625c7284b9763ec1e50320a248818fb2fc3dcf90e11a61a4648c30d717e7a8699261c27287d9b214a2fc7da0687a1a12620422c729031a25287c9b61ea4247c906162235011092fc324898813ec234dd1de3b4eb)
(br 64
(k 9 26 0xa707f41c898c520a69917216212414b32544f885126334858bd1663448b9133cc6d83fa2a0f51d48390528c27c5f8c519a28c769f60e728cf907f1467281fcb33f439442cf522a44429cf90fb1527e9070a71171f229c599ce26c6590b20e8495e22a44c859051ae36c384f91da0b6194419ca15e7d8598c31f62bcfd1151463f4ef22c4145f8d706b94a7d87d91933c29c2a4ef34c3ccdb0af41cbb0af1462ec2bc5189333c6e8649ae4144f84f97e42c4d8ef3ac17c224a706610a4f9151113347c8a33dc1ca6b8dd0933a432cd115e2123751911938432c57a0e14a2cc769f60ee37436cbf3ac28c6789b126374438f717e34cf510716673824c5720e19c43a268784683e48b2944889510e15e4d89314e42cdf0a51ae16644c7c8ca0be22a2d8f912a8484d9ea03b0be2d84921e4244a81684520a1944a83e3ecc90878b612244cfb05b42429c499a61e82245e8930a726cd31f236c28c43c9f3ec470c922617628cfb1442945189519211c4883d8fd43c1ed191e41ee3e8911a615e5288aa12384828fb2350d)
(br 57
(k 9 20 0x1d213e5f90119a364414df097394404eb1053dc3f4749051ee818819de1b23ac818931862bd070bf2027c8698df13e24c6187c95e166838499ee2942f45997612a26c538a540c40cf30bf3ad090eb1ee2f43dd010cb3bc384b309341c6f84886f3ec82a3212618c7b8870cb166818379031a62f4ef0fb33c1de4b8af2066d8599071de3f47d9860ea75a22438913ec5194a2fc384bb21219e578728dd2026187d93e1f62ec838f7222374db0833a43eceb0bd40c2f4729ae2a437c5f9f21264d83ecef0a93748c880a2232cb345c3242b8cf1f22c45290310336c7989f10321c28c699031a425cfd0bf08745c404cf4441be819160872cc850f319e27c324a52bc2345f8d712e2a46289b24d130d304925c4244a99218c2bc34c64a0a2265f8971ec334649f617a24d1906530c1da6d8fb1f22fc6693e0893348990e1761e44b83c897314808c90c2464214fb29436c4d8e51ee12226c5f0af1be7c845c5f1ec2f4bb2350d)
(k 9 30 0x5786692620a2bc25d0b0e930c8a8de36c769091151d2314698ef20c22c8492a11634c6d8fb2168c84b9094041743149f12a2348ca2613e21c548910af3a48c89b3840e24388908934c26c7d0bf09b34c7b8fe0e24f9051f617e4886689125c17c528529f23848291a0f60be4689f1362224b83d92613619c4b84d8f62548a90a2321e4468bf1fc17c4691513625c6f8fa0be2cc1d86312e29c499121684b87906b1f41dc2549b2bc5982c49b29c18c469120af2cc5d8fe0db2fc538f917a2cc4d9261262344d8498fe1663c849a164f8928685488d17612e3f89510e15e4d90b374758579091763ec424df22a08225d131ee34c39cd705f41417c2d0aa21234c6905d8df1ee3bc8d1263e85e8932443cc698bb26c1de79877a26384870870f622444c26cd316636c9f04b8f62f4a70871ca5187092205f44c5d9012350d1d61d6424348c91de3e41990d0864041e4631f61a685851887a163ec830f90c51e4349b60d342c930438bd24c2fca310b20c42ca707b34c3ac9b09714635a26528ae20c798d333c8c91513642c188578fe28c4589f07d1ae3ec74986216358778d12cc42cf92061e640c7d8b11f21da598a32ec3f44b8a322a13c364db13e7b88587d8572cc798eb0a540c8097a12e464378632223241d8649a621e618a3164414778fb20e4548c89f394394828eb0f31d2578db22a404405191fa4a840c8b10e1fc3bca344c2bc4d87b90f27c488cd0a513644c439fa444518e51b4234648bd1d2404a90c321235c7094e1922948289f079254848648fe3ec1e4851a610e2a4818af1362ec8d0870492342349b244176248a91a6444970c31f253a1a12e12e6b83d99a3ac618a30c32bc2ec8991526c5389137465)))))))))))
(br 82
(br 74
(br 109
(k 7 20 0x4984b88d2bc6c88a9ce40c7088aa0a22a899070770cd3442c84993631c588e345ccb24ccf21641c3a8b11b21f239c8b89f31431c7ea023c47181a95e1063e8478450fa7484889b345190489fe44cbd0f92163ec3b8d31ce2f48396e16e162578d117a44ceb08712e7986985322e37cbf)
(br 95
(k 6 14 0x1c63d4758bb2161ca668d11a62026a87e8990fa6b88b9be07d3d4868a33c42ec4390b2bc3e4878fd1a235c6f9260ea0e6278cb13e1dce7)
(br 140
(k 7 17 0x1a67788f1a6858c509b28c2bce301b41c25cf306d2dc2bc418931ce2164f88999e2dc698561c618a8388f16e4346a87a8cd16e7791610726c158af29c26c26ce315e27c5b9010b722c838a716c42c518b719e29ce906397a20c2f4a30c73bc828a716e3d8629051fe3647989b1463a4538bd2ec19e868589c22347e8cd1a623c688e31ce12e2c45d8a73a423c749b219e23c4f8f321a2bcc51152f4cb)
(k 9 26 0x9740c518e9414618c919e354688e31ca3c43a44c8f10a34150b0cb384414f910b20a798849f610b3ec81a0212e3247e8cb1be38c818648f12127f9010ff33c42c849c23e4424458bb39c3647e9013ec3cd052f440c2c83321638c629011863ec748930d918a404f31e2345070548e51768286f8bb3242c4eb0a33c42bc5e92e09b146828652022346a8cd13e85832cb1176748fb43413e8484f9fa3e48090d3dc13e828b71aa17a7c88719e1167f87b0f924c364e10f92162347e8c518e3bcf343c1e638c8d0a241c7f8849923f47a85b1093a4424518af18e7884f87896e7d8848419f63c446a021d628c7d89310722c5d89b0f63c8538c51962ec7192e1e219a718d11361e2838ff18e354d31090fb1e44689743418c4d87b1461464f8b117682a2e08b43c24ccb22e28c46887a061264048186b116648468bd42c42cf105186345c858930f12dcfb05b1163ece7021cf945cf30550ce2bc5b8e52c40667d9031623cd051ee0b1164738971ea206209768887e86a8f51ca3f85f20a1173244b91e1ae1ea8b93e18a344748eb17624c8191a0d30d33f423d0345c758f72127d879a1e1a226c7a8e313e384bd11717640c628fb11a24c8789709b2f50d11117a7386389712678a261ca2227a90507d8ba234e71093bc42c7d1f23dc07c628279ea404328d13fc3e47b81f1de6684f85d11a1f4491110ca2647c9053f428c4d9c21527487a89b0f65e87f88d17a4443849719e45c22c51a0a19622c699ce20a7d8158993247b91e0b21ec3a4a31362ec389021ea2066f8ef2163a428c6589b45c70a1a1261ec858fb3c515))))
(br 83
(k 9 20 0xd30ff43c748f12021268387c8cb1ea3a46990730c3a42d4ff20a26cdf05e9fe27cf70931a6738698c31ce5583c8771f4639ee21c668652021c41f4809621567487c96e19a6890738c3e43e4e90ff3147a8ab18e4044f84044139c22e3e4728c920e2c8f11ce3d424c428826187f843861414358c316232a060d631c37c9f1f2394159011a23a418c43c9f0e933c3e5151a23946399609732c3f8d710e7184d97a0c639c4f9160c239c8b89f1ec45c1f4739ca31c5e88b21a55a261ce24c20d1701b4147c8731c62fc5b8415171ec7b874a0607a344408bd1ca1d4489fe34c434244770c243c3443e8f5394c33ac3d45e8f10354347c911063404104fd11715641c3b8e31642f48b9a20ea27c808e20ea20e458771f432c5587b1f24148998a1d61ac5583d8ea45c4f8cb2fc32c7585598a18c3a89f2021ed193cc13c3d47e9d21fc2084997a2744645a8831743fcf70931ce1046485709320c9f11906f0f620c2e9a238c7a90143c3cc758cb1362ac3c48b0c620c20441a068287a88f21a5884590d13e3a43f8eb07f3fd0709d1264544784f8f6204c51130632068288108130c3295e0ba27c5a8cb21a1026997e85818c5e9e632c898798d522c0e6799151ee3b844c8b34c18d0302c9e640c9f097444bb)
(br 95
(k 8 25 0x212869e6368590ea3fc628ed22a404718e7196212164808df0751b428d0513221cf91562dc444214cf16e226738ff0cf2221d88d1465484d9190ed3f4589ca1520752a51114613d0b05d11a1a428cf50a339c888f91051e22344f1ca196868af344174518f91ca1522347d0e31523987291e1264d8418732163d48145c3448696a0d61c6398830333ac3fc7b11724c45cbb0ff28c32c719560ea4647c91720238c6f821c2b0fe628548cb26443c8d08b98a7e84e8fa7987596e1a25a8ee1e641c3ccf712643c43c870f30fa559130730be2ad1708f0fa758899360fa28c2fa166387e87104d2344051908d34486846a162dc6f86896a126454d306f9262a45d91531424c9b36c42c418730e532c51885a264247b842ccf22e6988b8879a20a4768f70ee1ac378e51ae7982986f2ec9f)
(br 98
(k 9 22 0x678e72062dc748f110315626cff03b87d3fc4fa321b2465070e11da8487684f9262ad0d0930f526c55a1e23239c5b90f2261367f9f20fa7987b907212434678738739068c826cdb2ac26d0f09b2dc44cff0cb3cc58a0a07b1b64d86791e2dc5884d9f21364f8ab0431c624ce74542c47e8cb274368fd194234af19a4346a84687894606c1d41b99e1ec4189323c20c3090d19623ced194818a31a638c498f31f611a418328a33542bc478f62f821c810da7087689d1fa2bc2f90d16412e4586594624c5b9f22062346585195e24c34c5d8cb156738588ba0fe3b4e10cb0cb28c738f53e47d0bb0fd2bc2347fa323d42046c9ce0f643cab0594342c4469191c63e4970431463ccf11dc0f63288b1461021948307b23c23c930650be698409764f84990d13e1647d9050ee1267a8499a225c8783189f4645b8499b61ea1f2498e316e3d8ab26d170992022344881b454946418418de11e12e518ff11a2443e8f622a4084b8911d43649b09b08d23d0f09711923c5b8549366b8378a33cc2344987b8a920c6989710243c838f327d0b0630870c625c7714634c18c7306316e3cc830770630b21ae41856458318f31f428c4f89742c18c20d0311634c5491e0ee20c25c3f24c06c318f31ac18c6c8932123dc879360d6234478771361464190d2025583e88d067a2e38c808ca24c5490509323c13e409368a87387708d1044d8932ec2c4409050821261f4358b71241046915278a2222641c8488122a31c4f8f90f51d24045591521234c234f91090933b4970f93542bc498971067e87c88d0ca3fc838f30f23d47391338418c3f4830ce16cf145c22e49a1a0bb1462bc49a2e3547ca1e1ea2bc498398832042aa161ea2bc868419523e4798a341471)
(br 77
(k 9 22 0x46442c7082f8c60c67f8290cf24c3d89a0f5134ab07f919134b701e5191567aa2e10a1b4db0cc5742c8c8869860fc444630b510b4641e4e11bc15cf90f621c3d4930833b420c548570f6828858fb2324f87a84e8be3e471a2e13e434db08317637c1e4d721a5b83388319e558b220a19618d0d06313a888678b71868c88c88c9c66d88c9b22f420a618898c31062c89f10e1027f9ea2322f47b1190c62c43f89d0f62ed170831ea558ca1da4642a48c8d5176678b719217a7c88c9c20b72146311916e3e46f1051ec2dc7690e19e498898cf27c33c7a87298631c7d8b70cd38c16cd742c0ee2f5190bd2dc718df36c1da419560d721432cbb19238c2a5133fc710f706b35c898ed07787f3947911919c19c7a9462323d46c9062c45d858883176434b71f404a7288aa0a1ae43c3d04221c5b8a322e04a6d88b90b20a36c768b209a1463f8ed22e21e4e89319c19c8291922a2ac5b99a22e3ec499061ee4142d4db1f64f84189f44cd1)
(br 71
(k 9 19 0x668c90d08242c388e50710931b27a8b10ca0ca1651943c3f4750751f46688182a4e745c36cb71171ca7586da1e34c6f8498fb1ce454c91153847b81ca7a8bd33c65832a1e21a698ab16e85834c9f16e43c5584f9b613e3b8df19e1d4ed06715236c468e521e1dc8b90b0ca464ff3a42dc40cc31522ac678df1ee3f50110d39c5896a4044686593e1864988287f16a518f71c218645c49a0613e3d4808f73ec698868f512613e3a9191b24047ba2219e274588931ee6d83a50d1ca1d44f82ba0636c464f707b2c4444469268588b9031522347d8db0a6394ff35c1ae43c4fa16186588d30c31568887b9031033a4588eb1ac3b4658ab16e4386188745c40c7584ba02464cd1190a61947a9fe0a62ac264650ee464699b61562162d48b1d615e7d84249f40c4047489939488a0a778818871a63ac30c752163ec6d8849221b64f9190868b713e33cdb10644442cfb07541430c9340445c4189f3a445c17c8b19a444a310511640c758d30738fe748a319a36c2d47513a0fb27c9335c4548c8a33dcd1)
(k 9 24 0x870cf44c518709760be6d87ca0218e25c7b8b11ea22257a161923e44e9d20bb22c5b85890e1bc2ec970f51ec18c5e926176435013fc33c24c7d84691921a2bc5b8ab1263b9131ae8b824c4ba2e1646c8651ee7c88c88b9f25e84388b12e24cff0ab12e35c5787c8d5156898769d23941d4871ee2163e4a31f442c898fb22e226558558a31ae2c8898ca889a20ea35445422c2388722e2f4d706d8766a86b8a6324454ed1f42d4770772263347aa2223242c8b8cd0b535c708c91643cc09735c519f242c3dcd51623e8ed1921dc5f0a322225c45cab07d42c651131ace320a1c224c1d48711a204558c90c92323e43944d0ef1f2464464e11112a4559ea0ab18c444ef19a234549a20e6234578871c439c468ab3a47709d0da434898cd1f21a4718c30ca2a44689f1ac1e43f51108b434434db1f23d4394869461567b8889620925d85a9d23e8358871162648c8594141f4578278e90fa1648892e21a5586507d11a444a342ccb07a8e11e62c426a322ac6d8650438b28b8268ed1561d46ca0a3e445c5a8730cf4644989d156748828ed2162163e4f516a388124f515e3e842c751e23d46a8e706510240d0513a3e416e858fb15c394798f915e2ac4e8fe16a2bc7c9b222244c5b8f32027682bd0b24c32c579190ba19e4687d0f124c3a88788127c4ea2e689b6164738f720643c3e8d10c3204708f510b3e4364748d120227c7c8ca1ea2487ca263cc42cd505720224c3a89f1aa125190db1ce33c7993a3c4204858858ca10232cd90d91246a84f8571ea7d8931e22ed110930e22743e84e8790ba3cc4fa323643d44fa020cf464e905713a688579013c51735c1942c87e9d21c45a8df1112323e8888889ca688688e93c43a4689da222465010d14242448596e07d1da5b8f517a3f47482c44b8fa1fa3a8e913a2f5190d31463d5130870ef16e7aa127c86f8698bd444779092322dd1738c83)))))))
(br 90
(br 81
(k 9 27 0x10716e36c6a87990e11e3bd170550b11a50d05e91714e33c874448581548715625c45c798d28983ac208458d21e9130320e31aa348ce25c0945543c21c888ed39c1322c45f41423c2c4cb1e6254c30f31627d81a45590b3c43ac5b90e3b47986ca0a3bc1e2869c616e738fb0b730c73039877a1a3b4808e904c3246a8d12023b50f1161e4368612bc4446a8458b7414768f126c39c7685e9e626c255110ab2bcdd0970aa3747890d0e91e2434628d21362c46ea226b8868789aa3a4738d91ba16239d111e63e84a82f50d1f48880c91106e4b9050974042062a87d2ccff0d91aa11e1e4dd1e63a42f5010554142f4799e212e2ad1102a83269a3200e36c2c8d10751da4086d89b25442c6193e1ce5984d97a08716e3ec738a705f35c39c9f0993bc21c41a0220a798322a83a47899638c4649d1ba39c6a8f30551ec358db15642c38c5e93608a2acff1031ce24cfb0941ba121321ba3bc890e2344408790fa21a17a87a227a8628419d23fc3a4a7109164789111661aa3e86288f46434c538ff2542065386d16627c4c89512e2acdd0ef3d4e110b14e34c7a85b9fe1ec0f62c9f63746584a89f0f642c59a1216e4d82f9d65f84e8510b2084688811321fe3c83c88230c4b8e709744c17a4991e18a5887a87940423c7510b12a3246d8f51ce1e434c9d3a411e2a8691021f41b8990ea848808bd2ccf9)
(br 75
(k 9 22 0x30c7483d9c621e418419f218649871a021f235819cdb2cc2cd070c3166888f50599c618e588db18a558418c31263a4444db08f0fe2bc879072cc7189520a658418879c622a618b320e4d818c8a8962cc09ccb17a1624a8768d612a2cc768bd44417c9b07d13a3d89f3cc0f738c3118e1c63f89b0e30966183f89b1ee38c7b10f22245c7f919186374809662ac2cc578c72221a2224930893dcdb10f1b63c4838f320238c17c808ed0ea7b9960c319635c38d0120a41c7f8f51052ac598739e648a2a15839cd906b38c3fcdb1de2222f41c4d93cc364718f341c32c618e308736c3b4f301a638e61de32c19e388631a221c709e639c3e4b305902e1ac688831ae404839c60ff2c4950e50ff3c4798e918a3e4778e71da6d9161661161e6439121c47c87c87e10e4d86793e2dc2cce70f31162045e8e71661cc7d08b11219c3f89d0e64a8158e50be274388d90e63c5170769c620a2f4e719633c444d723c35c4882b0d21cc7a89b0954346e8bd31c2ac0b8cf16253a2609545c7988b882434768f90b313a244db09117a3986d89522c404ff20e05f1843a8f90751fd0509520a3582e8dd17a1a4388ed13a214e93ec26c498478c61366d8588db20c2c44692a1b236c7307315624d1710d12a3846b8e52043a43389d1ba20cb307316e364bd0b11262f4399e61ca3a46e88117a05c208951621ad0f06e856414898b11b60a6088f122a1b6498349c220a6a9161ae0ea5989527c1ac2083984b2c47c859a0a1962dcdb12a6384687521e1ac224450db204798bd0c52cc44c8b2021024aa22858858579c640438ced1e2166728d90870e336ccb1071cc224ff08f3dcbf)
(br 74
(k 9 23 0x5b8f306f22636c8b8398bd1962dd0515416e37a161662bc619f20aa1b6829a611642c6d88224c4f8771a64645b88f154438fd08226d0f0c321a888828ef0730b1064f30f342c34d0310b4044042a9be1de31c411f20b117a8c9011927185991313e42cf10b320a344748f918a38ceb20c1ec18c3d8aa26c6988b3fc154578410b33ac7f913222738618551163e48a8731d64347f9f61922047989916216e7c8758b12162f44c8749e6378588859922f47c82fa2a73843cc91f28b88986f1e22648c8d341432c2f48b13e24c799f611e24c4da227a8858798f91f62f4e91d6136435030f92041e68a90d2320be7f9172c4454e70930eb2c42885d11a3246991536c2c5110db2cc2bc3d89316e204f50eb0ce1fc4585b9ae26c438b30f929d130b31ba3cc4d9ee3e874874a020e620c598eb4146e8408b11920ae5ea3216246480a1a1d63751108b3e430c698e31e620cdf0830b73a4809190a73cc464419163e43e4b34541f44590d17a38c6e8df1d6878f701939419c4091111e3fc2dc891ca2748c9150b71fc7b9fa48827c36caf11e344538c91b23747f8923ec3d47d8c51667c86187c90d11a578a738c5b8f71050bd2dc539150b727c7f9171ba6983147a8e30fa29c4d9a63c50f04911e27c7f89d1f61bc878b731c11e248698f63dc3989b10a3ec23cf915e27503424162788650ee43c3f4f91b242c3c45988b4542dd0908f1ba21e539c610331474a0a11e24c818f321627cf50f30fd3ac859034442cc889ca16638c5b8dd46418c598a73fce109309345c24cfb0fb36c7f87f87b1b63c4850f526c214eb05342c5986d95e1267391105d1321443886732cbf)
(br 76
(k 8 20 0x8f136136328729963bc1963acef1c620a6b8659363cc32c3f49b45cf50f50cb4446b0328ab0e330c5b8ff23c6da1a1364188b9051961ac3290d1f23fd0102f8b220c8697e22624c7b87189f4048a8ff0d52028b83517e598788ed1e63942fc619c63dc38cf522610e2fcb307299634c798eb36c32c7a8bf41423c559de19644cd70550be35c59887404891170f21747986508720c6d8b108b9ca1b49b17a11e224ed1c20ae26c5888f444194809ce1b61d47287b8d221cb30812fcdd0241887088a37424ce50aa1641ad0122a3bc394d90ab13a4047f0b33fc404f70db0db1de35a121b6115050d91c233c2aced16e39c7f8e52040d2498b711623c3989b21e1ea809f21661ba2fc8909a10e478248810ba3b87c855195190ab1193d44589112618e84873434c5)
(br 79
(k 8 20 0x84905232344418788833cc4d8b11053246a8fb0a719e14e829561563cc76862a0a3a4e110d1da40c22c9b1ba1ba7998620a5b84d8d11ba3b420cf321a6d8798e10d2354869131023245e86d95634c0aa3a986414b308187e9262f4649e22ac22d0d0c30931d46e8d31562f4648e12cc314479ea13a1d4558c74250b0ed1e63144e90b11a2163884e8852cc409ce1a21065985988344c2082091e1dc1748994e11e3d42c8e908529d050c50d329c6190122a1fc87113102244f706911a354538f726c20c538772c5170710d221c4e87905920c688f51ce1c239c931172cc3c48690742cbf)
(br 78
(k 8 22 0x1126a936444464cb1da11132cf51191d43a48306d1026e9050c929c628d107320e42c648fb20a3e43f83bc6d8ed17a758ce3f4910c910346419d1114e415170b110e1f4538d118a8687496617a36c5b8e7206364d70ef0df24c438d70ab22c22ca70fe1fa1fcc716e8084588720220e599e60a7192244438b71cc32cc312616e464498ea2cc418558b3404798f720684836c2f449a261ae7190b2021ae23cfb0b306922cf30dc09322c588c922e20c21d010bd35c3e4f31241e8610931961ac6d8e91ce3d444cf32021e620c8090e2c43731c3fa2a11a39c678b11b61265b8d906b3f40dd090588d6205150731fc2dc6d8e719cbf)
(br 77
(k 8 16 0x42c4143891a10a438db23211617a30ce90ab0cc648873cc368ed21e3f46e8ff36c8910b1d21b6758f31c63e85e8571c63243f89314e0a742c618d6394910ef1ca0b33f4e30ef2167c8499ea1ea7487191720a6982a8f53cc790d30b71bc558db0f51122150f0f31f43b4538893243f4871ca11236c8290b0f241a063984911e36c728651da1862bcab08b11a7888587737c6987f9b21262f4d52c440c798469ae2c438c8190b1e637c8a8f20fa5586f87920c38c858711fc489ee1da1f24686d95e2cc778799a21f41648f0831225e8dd0f50ab2443e8b11163fa2623220617cb707891640cb11da3d4bf)
(k 9 22 0x8f19e3fc798d3031a224390911910e618258630f65b8618d70c732c6883d8cb2cc4247c86b1a22cce30812022f4688b33ec1ec6786b1c61bc419ca16630c418e542c30c5e8d70d642c318648f6186738739c610e7f8134e30511027d96e4783e8cb17e414598d136caf0339862fc838e716e10e38c244449fe39c8384896e578738b720e468d71963d4e91123746290120a15c728d10d6464889e60af17e234b11a24147599e0fb344789071ba3d4808e911a858828d136c8b0469d23f45f834a0e1e68c8719120be8985fa021c25e84491335419c0b46f10e2fc34a1a748790fa23c44d0b20e1a2208748ba1da448838d61e6438709b62063ec6d97e5787e86897a4551111717e224479072068483e87e922434838738d2658d30831d231c8588b8e923c45c7d1aa1ca448cb0c544421c3e9012fcb10449623a47186897e3c4868cf1a67a9260930f26488117a3443f8888ed19222c83093404224499ca1c23b4888cb0673146e9621963bc5d0b121635847844a261de58864916438888871a234c8591a0da1f444881166234889ee1de39c728dd1a22166a8b31d6112768f72443dc479fe093444838fb1de344628dd1663fc459b611e1643888918a404458469062f4394d11662144043588f245052ac17a7584399622645c930cb1e459844c8b1026988987938c2041f4b11c61623e4751fe1e48f0751f2798658bd15e1a44187142c24c3c8479621d24390517e4282288b1a63ac848ab0e23244346990e2cc41c32cbd3cc3a46b8bd0f22ac848af42c2ac328f31062122ac7d16e899121262ac35457087a163788b9621662ac870d53843b4728ef1fa678399fe07d44cf30e91ca3dc4296e4880dc748ff3c43dc870829d64484798e0f27e84088f111224af08910a106438d711e38c7308f112698858ab1ee2fc359131622050940ca7))))))))
(br 78
(br 120
(k 9 26 0x2cc7a90d1de1867b85990321a3547e8dd27c424ff08b41c7c8838932023d424c9f152878d72027582291624c4a84a9662fc41c21505206698698d61ec40c9b1c60f626cf710936c22c4989b16636d0f2dc2fc1ecb710e3dc40c1150f15238c8508541c2fd0b1265585384aa0e1de658f318a09321640c43a1e3cc4a9ba15286a2212a1de889c213e314768cd1fa3d4868889527d84f8628649122547e8bf21e1fcb70ab24c1d4629963d432c6d8e311e3fc878d71de1165f8df0bf2dca944c1fc538ab16635c34cdb10b38c1fcef07f3cc1fd131f61ae39c7f8538b73f425443a0e1fa79849a260f4308370ac7b8df0ce22c2d83a4b30ce1ee5391317e3d41ea1b96e87a2a0ab2fc688952022cc1dc3f9e61b419cfd0bf0c32cc831031266b81fc8b17e0cc4387708f14e719150f717e2f9520ce13629c799161f6404b31ee878f90c905b1a43d43488e10a5f8ab0a712a24d0f2dd170a70f913e5f91105f8cb29c4987b43c7e85387b2164a88188517e5585f8ba15617e8190e17e8987388713e33c37cbf0852ac27cf92a443c898870b322c5f8950f91ecb705d0ea234e94641cc4184f92a1c67088a9961a47a84a90e1660ac8a94e1e621c688f726cbd0730561064f87a9be21a2548b09f1363b41785f1663bc5b0b31363782d91e1be16d1508892a4547f04392a5f8334871ea3543690f3dc3ac4d88885d1fc7e8889861d64181c89b43c7683291a338658931663b4828870df27c24c7d39cb1)
(br 110
(k 9 27 0x19245c4088c9aa0e718c87105107222668870d66187b8751ae38cb71d21ce1261aa4589b0de39d1916e3eca308536c3dc818f51be42c5b88190b4546d8fb0591f635c74a0e2225193e3cc3fc20a868993cc80846a16132518749061e64f84990121a3dc8589f3ec3cc3348a89742c7d8a343cb30b71fe444708db22a3cc8591713e3d4659031a2899b6334618d318e3b4708ef1f640c5188b8b31de27c7d88ba06354f71d63643fce92262263ccfd11509f45c89a1210a44d0504f1464050d0c922a44c8189342c3ac7d8f310e1261fc66a2e40c34cdf0c742c868438cd29c1dcef44428c4fa320eb324b72ac18c438709962224685b9021ae2684190a11a3d49708393e7d84f9ce1bc234428710b713e7a86f10213e6591343c1864691142c216488851d45586189122228c5985924c39c838479de36c598d25d81ac690c91f43385f09333444c830eb1cc11e1ac7d9d64f8454c93843248c8d520a4d8f507b9051d21588313e848454932322344f8b71f644cd70810933244c8ab16e868348811de234378ab16e5d8558bb132798458f51ae31d0f2a43fc4b8438f522a6f8db08b16625c4187739c39c4389722634c7f0951664f88996e1f64443b8953bc36c2dc8a9661c4354419023ec7786f92a28c2cc773dc26c828f31661dc4a91322a6b84986b20a2cc21c7722620c7190b43cb1)
(br 95
(k 9 22 0xcd3dc688d91aa38c434f30f71e6849150d93f43ccdb0eb404538799be10a828409050db1fc7c8711fa21c3483dc5f10e1cc9308d1c637c3f4871dc6b8658db365170f30e332c6d8eb39c2a44f8bb1d62dcf509f16210d414f313624c6d836d0510526c7685f2dc2dc4d8911da5586794e11616c4d8db1c62ad17045a3238c6d86b096738558f521a3443e88921d030870e61ce354a7166264498f30e70e6244258d710e4f8438b31323cc699052c410e214eb12632cab0db1ce2c45589f0ab2dd110ab13224c5b946838258698539ce364eb0888be488971961be39c930a31527a83643695636c588931ea4d8358231960c517ce70e2434cd42c1d41648719610a1643b8cb3341dc32c8d1b67983594e216848678db1123483ccd110e1a2468b714e3385188b0962dc4392210e112359362161da2a89b18a2dc699091767582b83509a3d44a8b71c50f06c8d220c17c7f0cf16e354671be13e2dcf50f51ee37c6d0eb0d26d82c47d14e224ed08f0ce2dc6d9c619a16e678d31aa35c6d85b9c6414414df1fa398559e622e2dc5d8a73e43dc7a8f328d13)
(br 130
(k 8 23 0xe916e404518558a9225031fe2c42c4e922645c7b88317a2ec8a9010bb2241767f88316e8c88c8b7162389ae0bb1dc2dc710a3176419111de8383b8ef1464443587106796244c8f3ec34c798fb186434899172322f45d90b0bd20c518a92227a85d89f1621a65b9031463a42dcdb0778ea206439524a85491320e4448a87a8799ae34c6d8f72f4454a30952ec2f44a9f60ca36cb711715220c8390d2ac9b0f90e72062245e9074648588992a112254ef0d32262f45da021022f45b8e223244c1946d0ae25c418a920e7a81546512e0e2878e12328684490d1de33cab29c1061ed010e22127686c8ca26c1c51922a0e27e88c90121e448868ff254464389013541942f91533435c3b8e73a4b307a8cd14421c2a4eb0bb35c830bb3ec4d8698513fc29c4f8a916e2cc5b0a338420c4ca121ce3846d8cf13e3285b91a1b2444518b711a8987b8ef0ee3ac31cf32acc5)
(br 100
(k 8 15 0x6f9f617c76a0e36c1da2a26c7e9d20bd26c8384d8ee8684349b23c4645d90d1191d65b8e9216186448ab3bc1d6478478cd1d6254892128087490b12a26c8326d0d2a4478479d217a8088b8b71363287490621a3548b8fa10d2544d96228c3fc548bd08326d19119224d707d07d43426d152161d24342eccd17a44824c5ea1a3ac950ab3b42145e8931b643c708428bb3fc2145e8931d60c68ca2e4785d88c9562f4548a320ce31091760992ec848e9454404b11b222a7e88a9010fa254a90fb212434a30410e31f4868650ee224ed32c1f48083e9aa42c3b4891012f48a8a319a07310e898cd1462ac21c7d4342f4818e72024a8708d51ce1c25e8f90891ce444cd464a7)
(br 85
(k 8 17 0x8088790611a598710fa1a23281e86522435474909166434214cb22212e6893626c339011aa0f43288743c8989f1062ecc50849022645e8bb21a35476a2e16626c4485e8ca434428cb0cb0cd2345989b454fb10b10b2446189b1fe44c3b51704b9fa70827c8790a3145ba1a18a5d8448c516626d1505f1362cc0a8639a2889a60d9222488830eb21a2650f10f404768e10d32ec7194e0ea2645883a9b23545d88517a10e3544f8bb3843f45389f21a315110bd1761d221d0f1aa20d1711128d19)
(br 105
(k 8 19 0x7a8b722e16e7685191721627c7a8e716e8c8479193e43fc768e11e642cfd1191c21fe5b8f31da42c8b8c545423c6589b11728c62a221c632c4d88aa2235cb109f12634426c68a2a11e748858f94641ea2f8751c63449708d3b42348ca0211517c478c712e888448e92dca905f11a1cc8090b10112a43ceb05f2dc2dcd70f71327f89b11136cb308c89b3143a8e10ca2f44a8d50fb132384f5080a1a354778f91d23140acf522a3348b122598bd13635432c4a9ea1f2618c51a20a288879a1a1f239cd707111e3cce10f53a4490ef0f33d43fc799c211a7c8d10349fe888469191f6808e90f43d43d88d1021943a86917a8987a8b722e194ed0e65d8809132223f48a88890b1940f4409111ce8c8669132dc214659112168b88b9b21aa45c9b07aa266785d90b19626c75a1e1ea22a8c89b40ca7)
(br 115
(k 8 20 0x41c7321637c7e90f22a0b6759ea1f616d090b32164546f06f30c1d6238688b633c708598833543446f18e38c6c832c6a8832ec8b8b72222cc444599622f87a1a20ee2dc3d16629cff0910833d45e8cd2020b60f4848a708e334870a72122cc7e9113ac17a2d8521667f810e239ea3fc848b3384150598524b88487aa2e40c6c8eb03987a2d8bd0f922e6680f45b0cc2f4409060b68a81e9fe3f41d61e853a1207a818d921e33416c2917a08e8a8ff0873f41512e6b83e90321643c32d111662166290111131c6883e8a71668b8388953ec42c659031a238c538c54541f4538870e22ccff1442c44f84f95245c454a71011322c45e8ff1da5d85e8fd2cc254364891665b85b90b1322f4a319432c2f4598773a4719011f21ae418549a21763347587596635cc52342545d87c9523fc859170cb1fa8888888b9064f84a9c21764487c97a1c60f66b8bd29c3ac718992dc3ac7f8d72022c4b311128d19)
(k 9 25 0xd72346784187d3e435ccd0831f2688668d73d429c5e8b12167187c90b0bd38c7f8de0ef18e22c5d9063fcd505b0de70827c8b8cf17a444831c2106378fd19410131c8306e1243686f12244c709091fe194df0d51626c88b90120e3fc858f91fa3bc598598f92168a87a9761ae44c7790b1be7b8589b221670833cb116e2ece325c08720cb110329c29c6f16e2ec2d8d93ac154428588a73d4708709521ea20ca30749064549b10b10626c3297603d28c4180c8ce4888b86d9f26b82f88c93e13e3b85110e26c6b8a71190a31441b8258e319c2787c8b319429c870db1024d8de6687a85d9220642a81e8588b319ccd051214308d90b340c3343706f1945b85b9167582785184189e1661e87188e6686c8f5196288f30b3194428a91d60de1065e8932ec63a120b114e2a45186893e7c8f344c2a48c8b30ca26cff0cb0cb06b2ec6191e3f4458670a91626b83dc8f28c2cc3b9da18635c870db1762cc9f11316624cb70c32263e47985e9c24245498e4688886b97a0ed44c858ef0d504a798469960ee7197611a465170bb18624cb70d7136588748ed20236c7b9662321162894e4ba1e2cce11d23d47c8db1b20e92ecc50b311a768d51fa11a808df0932168483288d27c3e44289322e27c84a2a0f512e3e4bb1fa27c6aa32071112469190f51442da0e09710a5d9191ea195110d51368184983288f2344da260ca3f426cf507a0de288d70d716c76832a2a0ee469620de20e7a8ef1fa0de1b4650fd2124b87a8c709325d11119454384db1da5e86b86b89525c26cc71961fe5986b9761124f83288d36c26c4b9e65483788ca2a234768378ea232628f528cfb)))))))))
(br 74
(br 135
(k 9 22 0x13e38c7088111e196788d520217a23d1108b44c20cc70bd21a21a8c8f321638427cc50bd0930ee344808bd4651520a5187390509b1765e88f1c63c47f9321961462ecbd1b63ec7190125c28c4f85191e3c486a2e0ee3c47f83a85744c25cf52022324988c8973f425c499ce10e1dc4ba121c2335110871263844d87914625d152a41aa8b87098e21a899110899ea478344cb3c432cff1f21be2267f8629c239c7790711e3c5150e11aa3d48890b1ba3f4e30859c62643e85f10e26c7084da261173849108f21a2f4f54643544b88f1fe2f4bb0eb2322ed0929c1463c4869de1a63d5070eb1ea3b830d0b23c25ce91091863ac498e93ec24d130812261943dce120a1c2869361de28c4b89b45c24c6d8a317642c848eb3143bc6f85711e39c28cf129cb70750fd2f44f90508d1942350d10d3e41bc8593217640c758cb1b64347c8e3204434b70cb1fe478458a71e610a5d90b18a364d51031b60f42d83595263838ccd1b63a43e85b28c3cc2f4db216126428eb12e31c518bb424af424449011ee32c6c87586a18438c37a1a0eb27c449aa22e7483088493e6e8579461121851509f1d6184748e71b23dc4987d22a4346a9f21ce3cc578c3116434374719263548d09f1b241c5b85b9267d84f8cd22a3544488d4442446184f0aa2dc1d4fb05122a3e9ca0f620e378b720229d050610ce154808652f4b30850a744c8584f92620c6d8970b71764d8a305b0ee888a90518ea3dc5d89332c28c498f538c22cb30db2bcbf)
(br 133
(k 9 21 0x8a89f126354789172262fca71d613e424bd08982f9c2424658cd1a68c8649fe1965f86697a5188b8bd3f40be364a31ce7b84f8a717e37c758f726429c28cbd17e4b84545f94e1cc29cff0a30ae3fc7c8bd4643ece326c20c4989909717e6d8f90731327388c89921a6184c91727c4144b97a5784b8398921b47f87e8399ee17a848fe1fa25c889b20848bf1de44cc71fc4289745418c478e737c25c9b0971367285f87e9a637c8b04c88b1bc418bf1b6454af0d71c218e3e8e71fe3d441a06588708a718622237c268f525c8b8198971f40cc4b95e0af40c6f8f11d64183aa121f61ea4b8831ce29c5799a11e6983d87d9ce3d45797e548898910913fc4687d0e715c354830d525c264650d51526e89f0af1522c44c89f23c39c7f8eb2fc11c5f899434bb0af1ce2648c84f91e45c3ac8291a18e234c908d4341bc4789f14637cfb0af1be4b8478992fc20c498259ce3a8488972f438c6a84b9ea45c498bd34cb7)
(br 137
(k 9 20 0x6b1d24346289907d206176668eb17e3f486810a2e20667886a2a22a6b94e3c418c458890ea1163143a86344424c4d06e9ee2d90105b45411a8c9b208d4650328c12e8687d19a3bc2b84c8c31aa1ec7f08521c1fc848c723428c8287d19a4784388a9325f815c3f9320c6469ba5486e8248419161d47f20a12e5382247f20e414538873f41fe24c8b2fc30c5d8a71263dc5f08d23c849628888f1921153248505b2344190d0833744b8788ff32c28cd307f126354639f61b63bd050ef0ef1f43289b20e6c82f88b2fc3ec4784f20a194838ef11212e4684997e73823d191923c43290513608e26d0d20e8196617e40c39c7594e3f4264a31151fa28c530c72328488c8a730c40c698dd1ce25c789621d618a34cbf12e5d85f9111a63d4659f64f8848b31d634c5d8dd1f60ca2ec7987126c718a30a33c46d97a1de1ee4782ec77a224f84f9fa1ce3e87591a0ce0fd0d0712fc23c39c6993e1fc8683dc5f2fc8290a13e33c468e318e39c5f9260e21462b8592f4b7)
(br 131
(k 9 20 0x86a06454448818de5387511a14e49826cd31f63ac990d30bb20c424e722a1363790d02d4447d88b92e548db0a7126264bf08319640c6d8759f63c49f38c438cf12627c4c86522c4d8719760d6618439d6264799aa1e632c759e212225d0d0f3176829150870ea24c4c9fe1e61cc818831268b8bf2bc2fc7d86508a22e388ff1e2454186378d31061d65f89721c2444284d32445421d1737c3c4e70d31de24c548712ec26c738bb10d2a5112c4464688498af1863c8718b621a8a8498af1b216cff0bf12e38cbb0c936ca310d13e36c6f8eb14612e3a8e32023f42444b89b2bc1fa488850ce26cb104193e6686689729cbd0bb1064143ac5485d883424668fb1ca3dcd51b628c5f83ac7d8e31ee6a8fd22a2fc930fb19225c5f8654341b66a8971c62c4810d517e3d46b8bd34c28c5489713e2bc719e25b8748e106f4343247d1f210a5f8af1150fb434d90b11063dcf120227c3c4418d91033242bce71a63ec3bd191362125d90d0f12063e8bf1b66a8518971ce3ec698eb2f41b4758db22a3a48c8870db1cc4d83fcd31b64b8f74143ac198e92063cc6d8bb334b3)
(br 139
(k 9 21 0x1ae198b31c621218c6483e1e8759191c619219819a120667080b03323210223c1f1c67a9051e228932244028190822f48288295e3fc2a8cd1ea3847909f1de29c7f8cb1361fe424c70e61ba718289661c214e1cd091fe35c9134c2f4538539a626c658549ba1a6648698b3136414288c94242cc5189f192758648a93d42cc539e223807c818e31f44c84119a26c5b89f1663842391a1362cc8a91907929c578b71462f43d440ceb27c4246e91e15e2a4fd0bd1622cc5b9052341c6538b316e7884d8599d61aa3c41cc494243ac2d07315416e638d5384166398d522a6685b9c61527f87e9f2698b615238c5b8bd0bd1ba5885891e1624f8f108f18a3c45e94620a23c6e8f10e657879901206599061a62cc6584785f38c3d4cf10922a17c808f919623c4f8548dd37c7e8cf1a66188c8bb16e2c4f70b31be32caf0a715e2c4548b33fc2dc578a91626d92e13e3f4598cd1e23dc3bc9909b18635c7f8eb2c43fc5b92e40c13e234d919626c6b87719a444499467d84f8cb17638c212718d71aa3c4a30f51ee37c7e96e29c3dc4249310a3c47e8db2c4214b30b12bcbf)
(k 9 26 0x17e15e5e8c9434638d517622c3ace3126588b713e26d112320b717e7587b12626d090eb28c8a88c8df12e2226e9861d6444e10809093acb308684f97a788c31ea3244b88697e1627e91922a658162889fa454668889c22cc8085ea1243427c419f22323c87891a21a404618f9324ef0759f2384db05f9961cc3d89b11620c518bb1b6828778f91b617e759a6022cf51ae354789de1de698cb1b6588a715e0bb424b303188d1fa355111a61dc5f8c51f2344848b7152334eb0fd15229c6b8cd15e424e339c152868d718e0974347aa2a4048290910d0c7454829092642f47886f12e39c4195e1192a4578bb0c63bd1108095e3ac2bcfd1ca0ca12e6382f95e24d1513612621c4da2212e26c75a0a0d730c4389b434b110120a444a31667987a8d51fa4342cd050934542c48c91e2ec4b8698499625f85fa2220a3d4738eb136444b713e1b624ca310d364f71090c71262cc478e716e11e22cfd0848f51fc35c91454b10b325c668434f726c5182f8d71c21f44d87089b17e4286b99617e7a8930bf2323985f84988b2dceb2a40fe5890d1ee2dc758a312e2ccc33ec2a42a48b0e72ec478549e22324c88c966404265050bb1668485986f4542c47a8932fc1527a92e0cb2fc32d111be46479915176538868bf0f321c8c8630ea2cc499151de0bf224659325784994612626c5988f1967d85786f0f23c46489920a29c588c717639c414b308b25c7d97a1322cc8a9a67f83d457832c4d8fb31d151865488b09923c2028c8cd29c1e6418991961ec22c6f13634c7d97a17a3e49f0a715e88838c6f0f634c3989b0e714e458831261ce20c4691e0924f8478931ce20c7a89f2122bd152c417a464ff1e63ec7c90d20a1a28889f28c39c3e91510523c3fc570f219420c8119a3d4718458b134c8697606f434478869de13420c3c8f11f44649f0832bc1c23c8832f4668f32cd03))))))
(br 72
(br 135
(k 9 24 0x16e1da414738f944c30c5b8cf1fa42c8b93e6189f2263b4738f91b632c8589718c2f483097102434898bd4641da224b719633d031c62167982066396e176868d51c64c86b9fe21a31c798f913238c7f9260cd1144345e9ea3fc22d150bd1742f5190bd3744646e8478e31d65e8fa10b4548d1152323286588f1d44443e88911e6a88a86521a355170f5414414718c711e354c528c3fc4d87b09f1466d86a86333c498971c21967c88f0ff21c2650507d11e32c4d986093444768cf1765b81dd1111e3e4e709b21a24c3b88110631c5b89711e21d172c41d21de20d191362028587796e6684188d3b43cc468ef31433477a0a0be23c438b717627c49a2612628c4d88d434234438b71ce44cbd072a32216468bd35c1925b9051ce2342dce51da1f45e8468e71be0ee3690a7588684698a3245ba1211e16c5889f21225cfd2cc22a4187291e1c47487793634432cf321a1a2828828bd22227c869661363445996e13642c519fe5581b4310369ea498868e73743d51709308c434668859ea2e84346d1ea42c24c751ca2d87f88f1a41b48a9aa12625cc51131ce24c5988b1f423c6a8831661664b90a1261268589b1860d21191331c3ac778971362ec7707d2323d41f49b18a33430cdd4441fe23c6f89b1562cc5b11631c2e9151ca214d904ba2e1bc4f8e71190f27f8cf1566585583683b0ae2ac728b645c2ac4505610c518c705d45442a065387088b9362dc24c4d86b1b24485b91a42c8886c8b22163883a8a33d43cc434a716619e518b731425c4c8a716e7e8708a31b6234dd05996e27c4c8a715633c7f90a16e2644f8ab354bf)
(br 133
(k 9 23 0x5e8bb0bb26c2d91918a18e1a65b9194447b91511906727c418d31c63cc850c93642f44b8dd18a3a46b8d91e68b90309b3d47384d89f18e2047a8d51c63fc739264041266e8cd1fa2ec7f9031b239c6a8f52fc2ec3d46b84d0b25b87d1de20c358651aa38c7f9012642dc45d0311724c25c639fe3d4234829de0d52fc3e9ce1365e94607d2fc2fc739ba1348c85ea26194448359de1fa83844a021361127790338c2fce9039cbf1d4718ef20e2643e88d1da2f48c86f9366886e8bd1aa27c8f06a912828468f711141c832ac4646287091e1aa0ba6b8bd192388194d717a23c890ed20c8881fd1726c7f83e97e1ce3fce30628fa19440c8c91222e419010bd1fcef05905d1c41b4429062fd070ed0ef2147f8970a345c344bd20227d091051aa3b45f8c52ecaf07d13e3f4849151562fc698bb21a0ca6284fa0a0fd13c2f87f13e2fc8d0e712e1465b97a14625c5b8ab17e6687089f1863e44086516e3243a84991a33425cbd45cb30738d71fa37c451170e715e6a8ca0ff4548c91737417c33c6515440ccd0f51ce17e498bb1be3a87782d8ba2fc7388392640c8b9ee0f531c868c310d25c738d5214a7)
(br 137
(k 9 22 0x41ced0b72f429c3243346517a2c4b711a34c6e9c216e3bc5387f0c72bc6f88f1ae618708ed14e35c8387096e4049f09316e3ec808d109f3b4579aa13e2ec588a314e186778af20e1f6176778c71ee2f46996e888588a715e2ec8c82083547d18c61893444cf06187d146648324b72342c4598a334c33c970bd16628cfb09b24cf90f70853bc3dccf21a3f46e8af17a19e0fa7790744418c22ca715e4641c855394354c72ac33c5b8bd16629c28d070578993bcab0d716e8685e8b737c15c7b07795629c4490e0c52245b8b314e41c9f414bd20a354d516e29cd30c92041921991e19e2bc698f216e2cc288598a31e4328af3ecc91de35c458a306594e2c4519a63ec57a1a17a1fa5887f11640c518fb15e2d83288f0e64182f8778b71ee598530d326c418cb234194828f51de3644147310211e4288d1fa8c87d8cf0d934c5e8cd0ef3f47a9070b116627c5e88f3dc9709f0812c45e8889666f8468414e91ae364234e1314314f50b71f26a86597a25cc709f09f2ec579ba07491a5791913237c4f8bd395170a715614e4d8df09b14e204369623ec388588fa1563948f17a0fe3bc8c89b14e578539ae1de1124d8d714629c698ab2ec14e559a21f63744689917629c828d3314ff05f1660e23746a95e192418fd0b327c20c35cb34142bc970ff19e27c8b9f61de31c838f72ac444588991c23e45984695e28d1903a9862ac6a89f29c2cc1f4a71125d9e612611a57857a2e16245c9709722a8484b84495e888990cd1ba234a307111229c3e8539a2558479f22f41f4449112dc2243148d0892bc478bd05f15e1cc558bd344b339c4347583e8990aa6e8759a23e441c374f73843dc718b73543144d8b73d41ee5b8a31562ccd90711a229c558b33942dc22cab1627e84b8b10d12dc539be116264538d10bb20622c338fa0ce83a2a12639c468990c52c4558d52bcbf)
(br 139
(k 9 23 0x464828c53b4798d733c5e8e53ec818c31b61b66586290e12e464d10c5414464468cb1267495e22a4c9f68491a37c448930da4643e8851ae1da1f63ac7b91a34d0d07f1de7e84984ba32668448d121a35cbd2cc0743a9ba09723235c6696637482a0215e2f4768df0fb1e624c808d72cc2bc4b1021122bc599924f87d88720a7a8468791ea39c2348120a3ec4b8179920ca25cef0db0734047f097136404659fe13e1944b87d1366e86389b1667b8454b31fe2244d92609222c6e8893b41ba3b4491de3e4832c411e7d8af18a40c30cb31a60f23848c8c911a34cd708121a2cc8188f3342c44b9ea13e35c478891be26c234c93acb70ef10d30c4346993e1ce478970fe1d65784b99e1ae2c4618f731c3ac21cd33541ce47a0620a20632c18c6d3743e8973fc39c4f8c31aa28c3fc7510a7994e1261c25789920229c39ccb0fb33c4346a9b616624c5389919a7986283910e34c868dd0fa4246a8730732144696210a21c2a93e12e3642a8d528cbf0d50a30e626c599d6166798398712fc2227591e14623cfb0811aa23c7a8bf19e41c6d8770b21c4970eb102778268bd1266984088f1de25ccb0af1122f4808a33fcbb)
(k 9 23 0x1d6808d71ca454222324bd1be354f91d211533cf50d73f42bc6987196e37ced0eb1be35cdb0db4145f8888f90eb2cc8487596e28c578a717e3a4629ce17a1a261861a0a3f4628f51111ea146828a71da3f4cf0c321c33c9f0e343430cb7043a22414558971fa6d81f51114e28c578b339c414414831663446a83ea227c9de0fa14631c4b9de2bc828cf1ae37c18c7ea324345f9e61e63b43e8991ce3444989b14e16633cb713e1e621a599b61262dc5f87d1a22644d89f3e42cc6f8970bd24c3e8a71a227d010db44425c739867b833c6187b96e35c7a96216e33caf0b725c344599261623bcbb14618e2dc7b8bf18a36c6f8d727c798478b715e22c3d87f1264244b8a339cfb07909730c7e8f721216c4383c88729c1d48b0a73d435cbb07d14e7383d4718fa1dc828374af23c2c4891ae5e8478a31ce7d838c4d8fa29c748c5112768659a634429c5d9be7f85e9111c23d4809191e62fc1ec264eb1865985985b8e723c768830e722c33cbf08b3cc4f96219e2fc930b70df2c44f8db26c3845f9050ee21c738d728c20c6d8991ce2dc5f95621a464808ed0ef21c629052221dc5b8f517e2227395e1de19a4294e14e28c578bd15622429c8f1a21465f87b8b126cff0a31621622dcc712611a4f8449561264d8bf16605b8e12f43d0cf13c598dd1ea3fc778bf18a39caf05b8d71ce1591629d1508516613e134b103b962159150850da558a30d71de3fc5b88717e39caf14e8487f90511e4244f9d281827c9b26c4f8fd1ea404bf2323b426cbd1fe1c63ec7a9012123b431946136578438cf29c0844d8718c62ec394bf2ac2ac578a70a7224e709b17e2ec698eb2dc4442c48317e7c8578a73cc212588ab1f22bc5b8bb1fe464ef1111462ec404bf22a464538b73142fc578a716e688739d216e34c5186297636c5585b9063cc388a741507)))))
(br 70
(br 137
(k 9 22 0x26c6e84789f10e5d826c7d88f28d191192021f4204bb0e223c971c61ca414e909b09b1066889f19a1f425ce309721e4148f0a33a4b70fa414dd23214c8390d1f6404778e90833448883299611e32c3e8d6548888fd2323dc788e92023b47290521a097464708711a620ca304709317a4b8832dd170ef0893a4658830fa10a32c872c43a48c91120232c26ccd0821c632c7d1061363b479874a0a22a65912578454892321f45e83bc570fe27c5e8753745d88c9ca0cd3dc768ff1f24983550f176394d106b2162c44487515e8283888a9c2334689e60aa1f48b8f317627c454e116e8684785799a26c709d25984b8b12022225188c831cb311c8b9260a32dc9f0851b6444499761766c85da0622e2c4799052223b445c799071264d86696e31caf3142ec37caf146154414b10c72a4444b70c53dc1ec519ce1ce2dc9f03b47124c6e87b1e642825caf1462a4e505d2020f26288f0fa8a97e15e15e4b8990a33a4478409362f46e8588629365d85b8bd27c1ba479521363743890b16e16e27c892cc23c4d84d9622ec6e8b71528c82c5171e68085984f9521765b8a334509)
(br 139
(k 9 28 0x4d8c31d224c4547d43c678618830691d24d9ee1cc3dc7f1161366386686d9366986388f0961a4678731868195618a22426c3993e2ac3e9761c62061746d8cd1da5589721c26c26c4b84798621d0f1fa31c21cf72c42c42e8d31b63dc768c910e1365d93211e32c4d87d0558d543c4799a518218a30ee24c718830f71fa398618fa2ec334419a61a636c718f91d24396e19a3244f88304d9ee438bb0cd1d45196610e1a45e87d1a222440c8f0ab2324d8bb0e91625b85899a0c72c49909b10532c669460ab1d46689714616e2f4c91e22ecb33fc2ec1363c8770e220c449561a65b8728bb1f23245b8820422acb30cd11e20ca30b31032223dcab19210a5b8fd21e3485187f1f423cb13ac28c448518933cc838bb08f3ac61847a0611e39c798ed0a61027d9070c93bce91b622a2ac678bb12e28ccb0d510f206748fb1de4d8758f32ccaf09f09f1f620caf20a43c7284d84d9125d84d86996627c9710d10e588869320711366287d28ce10c523215e4d8d90499165190b20238c4c8bd06495e4f86a87512621cb30c321638c698eb15e5b9ae0a335c5985991e1664c8599ba0be34c5d9360e2434499621660ea7b92e05f1e24146c98a1aa688cd05f374599560be1e626c678629d6578bd0ea0ea589d20bb2ac42c971327182ec8a9562c451897404264558971461624986b95e2ed0f42443c28c790e634c42851a061564782cc5d1064c86592e22a1f4b10f72dc2cc518b11764d82b82f9264643f8bb2bc1b6578f720632c5188b136348798850e631c31d0327cbf)
(br 135
(k 9 24 0x1863842cced0ca374688e91561566286497a15c80821a768b330c4085d4142cc428af17a2ecb708912611224c7187e0462fc4109331482845a021c2394ab0ab15c30c6f0933741bc558c60de2acd14441862dd051da444444e31761522ec71a06438768ab1662a4d50519622222f4ab0652bc698ed0af2ec444a90578a915cbf0ab1526a8548bf2dc40c518af152224768d9414db0c30ed36c6c8930652ec2dc9b09b4244385995e2f42046d8b7206828ab27c2bc4b89913624c688b33e4444598598bb19636c9f20625c4c87c8e120a25c6b8eb132588b63b4828f11d24647b8bd1ba3547e8df12e15c729150c331c45952065444828891265182b8e308f16641c5595224c2ccf90372ecaf39c4644989f0c512659887186224768d90bf38c26cf717a19a166738c710a21caf0af2641c4448f717e374499460fa2fc448872a4f30479621aa5d8a909711e5584d966166378549be1ee5f84784796226c5f90117a6b859885126144559051322f4b70759562cc6188f21226c9f04995612e588bf06d2cc2ccb70b728cc542c0dd1c6499661367d9050890cb2ec5994619625c4996220a8084b8931a628cb70891464c87488911539c4995205221a3887d18617c808cb2acff)
(br 133
(k 8 17 0x1667d8cf2a4238a3093152838ab0b315638c4585f39c2a4ef08f26c232549be14626c6f10d1e22ac9f0e90a93444c8e31ba3148c8558c31fe588839360ab1d44293e338388669121f6384b311e0e2848449fe3bc37ce30f71a66289b25c39c5e88f08f4248c8738be19a348c30c510638c5993214630d050971fe4d87f8b31de26cab05b10a7596e13224c4d89f08316623ca91fa1322a4b704786b2a44d89f454d706709b3dc454e71fe1265b8c50a925cbf)
(k 9 23 0x424789191263145d9ce1a63a5151da3ac3bc5d88c9d634c498d13e4414db0e72123c51110517e36c4f8c91ca3b48aa1a1de3ac688c30a932cfd0fd0ef3e4738ed1d6424e30e71d24347c8bb1c63b48a8eb2226f8758ed1de4450104d8892bc6f8889521ae518b31561ae5f86f8d731c3746590e15624c0fa889522fc4f8b339c2c45189b15e779e611e1464447c88f2a42c4bf0b117a3acb70b145409a549661b630c970b32ec2dc799361e63e45988a9092c44d926212454868b7202444ab3dc1626b86707736c2b8499ee1b64787b92e1ee5f8518a931c19c4d8eb1b62fc638d727c38c7b8c72ac2c4498971c21f22223b87d1092cc5f95215e4f83e946232414889093ac2fc579ae738578f721a1767398616625c869111323cc4f8eb13630c31cab3bc2a45f89718a23c4f87c9321064d8ab33cfb0f313221a4644d90917619635c8287d1125184ba021f626ce90e11e64996217a24cb722a20a1dc8888f0fa2cc384e51aa2fc7785f8b30ca4285fa2a16e5d95217a2c47b9010f34342c5051da3bc5d8758ea4542cce52ac24cc53fc3b45785ea0a2c42c5111a211e106829114647f8478f315e5f87c8bf1963bc7b89f2ec3847c8ed2222fc6887b15e36c7993631436c5f8bd1e623257857a021ce588ff26437c738ff1762bc930f30f74442f88b1ae22a7390517e5183fcc717e1dc1dcf710e222344748e32122fc6991539c11e3dcff4343b45f99e1e6444ef2ad030d11660871662ec818ed202418d1194798558e21663ec688ee132176598d71f4344599de0ca1ac3887d32c2ac7d888996434769030b33cc32d15099166718659fe196779190a906b2cc518e335c8905d8e23bc7e8892324d85e9111762dc20ca93742244d8b322a748778b31f6464808dd31507)))))
(br 66
(br 137
(k 9 23 0xff0b31125e83988b10d0fa598830bb1fc2bd05264264870fb1328b839cb31320893747a99216e5e8869f2414970bd0bd25c6a8e10fe43c24cff0891664c844a0a5585785992e22e4490d0fe21a439052c435c0d4af0990967f8df10e2f43f8419f60fe729520cb10624d171de3b43285f1b621a1642f8bd42c0b40c90919a134b31ae1623246a8b30859ba4186aa321da878ab2240c61fc894149f0b319a2ac5b86295e1e620c7789f4548688b9ea21a3147a8972ec2ac5b87f1e634c7b89f3b422c5b88313e424788bb2f427c5ba0a0ca3c4408ab1668786f85f15e6a93620644a1e2ac8a8769ca464464e71193c42ac4b8d317a8685ea12126808589ea0bb26ce10971527c84b85e9367d858a0a1526b8548828789b6588bd1362cc758810ed20a424758f52dd0b07a9522cc4d8973fc24c464628e32ac7c84490d0c25889b1661ee3949f0a9404434970e51f23b47197615284a2e478458b30931fc4388906e9764249b0990fa21a5495e15216e4d8831ca5584485e9363d48087195235c5991e13620a4188b8d23d45d8ab27c27c6b8a909f24c16c35c43096479621da4345e88920a1e6688d31ea3648490125d1108b1561025b8a907311657857a021162dcb10e118a15c2f97616e3f84d89f1ae2c4549ee1fe20a4487109b23c314ab0812cccd05f0f619c3f8a945424c5da1e1e22bc768629762c4698b725cbf)
(br 139
(k 9 24 0x410fb0fb1e42acdd12c096668dd1f41dc7926443c970a727c2f49305b98647a3214e12c8a90f0c3105050791261b84989f1522a86688292e2a45f0a740c192598ab0fa2a45890142430c5b8b103f986558a913e348118b70be12e1f453986103334618a921a479e219a19a818f1058926848db1cc394558408819563a50f0e93245e84595227c27c559e604259829d0f424334bb26c1748482f93e43c4246d0dd16226c7d0c30da4784b97a434196588a72022dc5d84da06156598db093424cd21c374748c50791192ec3d87129c4485d8a724c2ec838ef16e3ec5e93614e22c498832c4e109b08b09e2dc3f85d92e558e90df0fe5488088b1da5382f8c71032dc558bb27c2ac4f8791524784f88f14e58843ce315632c32cb11ba2ec873d424c798a70fb12e1cccb16e1f66783c8d520a42c419761ba32cab09710626cdf08692e3ec5589b41c3d44b8ab3bc1f64789708327c1cc7494e738618619f624c79a1e152424498e136c19a2884d21a424b32bc1f6478f31a638c818cb06912e598598bb1a64d86d89b26440c4589911e24cab0e52023cc5d9527f86487d8c31063bd0f0ab40c7990721221c658478932bc5e8b102f91e5483c8671623a47289b1e609633c9308f20c364e729c4444989b1d23241a96615e20a4d9120d317c17c831ba1063a8b719a1e62390308f16631ce71560932cc588af21a2ad0f27ceb0c714e1962043f8712ac4b87b0772ec698fb0732c46d87087518e17c699521a60b6799031760ee5496609b2cc3c9051ce21c3b4771f62ec990ab1363948187110317c438732dc2c43ec9314e1fc2b8bb2bcbf)
(br 135
(k 7 18 0x14e2ec659090cb11e558ef0a725c858858ef2cc8f364a720614e4590d1d22225583196614e1c48711512e29c43926588538df1f63b4c509716624cb711917639c12e7890d2c46e8bd0ab2dc858810a73542ac4095e4c8578df1033b4344eb21217c4387490d18c29c419ea14e3bcc318a4f8478f10f32ac2650d1ca1e682840a16206768db0932cc2acc526c0b46a8812fc27c4345594e1a25e8b70a72cc5f89b11e698868e51f22bcff)
(br 133
(k 7 16 0x4649f16e1fc59966374384bb22a2f42dc59a323ec828f12640b62f87f96e20c9b07d17a3fc598e10993347a9161520b4308e323c1365d8b725c20c598458b322435c5b8e124c1f48f0f51ae4f86b8c513e4b9620ca25c17a3bd1930c3c4eb0de0974649b0cd34c34447a1216e33cf503d19a7394e328791051a4629191621f4414f50b711637882906162788128b125c26c39839932314cd0cb21a1cc6a8a71663bc629761c61365d9fe3acaf)
(br 131
(k 8 18 0x3c4a70a71fc3186e95217a4d8809121326886e9a61ba7084c8973142c4f50973bc2cc588a71762fc1de1c48b2ac2ac9f0af25d0d053916264708d31d63c4e70bd1761062ec4996214e224709521d6334b30778ea558828651121f48b0af25c22c9b1ba888788a71ba186578bf1f61f42f4870a935c132418e90c6828549fe15e1f4439661ba22c9b0970751064c9ea8a85787f1b227c2d8eb1b62f4134319622fc4342296613e5583f92e26d0915e7987d166334619090b32f422c9b1c22fc26c7594e2ec26c5785d93e4b87290522226c5f8c517629cab0ab3fc26cd91093bd19)
(k 9 20 0x888444f11d26f82f48c9d62cd090eb40444435c4f8b142427c61a0a20a5b878956778698db1093ac72a1a0b13ac33ca913225c498b71b67c88c8558a712e3c44f9de7a8678bd156394668dd1b63b44246fa224542c45da1a1d6809c6222454448c51d215625c4c8c5464809ce1522ec39caf0d529c5986992e1ea80836458a322cc709113bc3ac678af10e3950d0599ce638bf0c51a21f47c90514e20c808bf1362ccdf0990751165489713e29c6c9ae18e2bc6f89711616c27c579ce156384bb0a912e3744d8bf3d5150d31521ae578cf1b23bc6f897166345093cc2fc478e720a30c8888c8b729c4f8619761d630cb30d721a4141fcf510e384789091d6548478932ac2ac4c89f16638c7a8c345417c9b3dc2a4394bf10624c7c9051860ee20c24c3dcbf1de448f907b414b109320a2ec868d32124785b8dd19623c4c956738ef18e3346f8db1ca2dc6c88c96224c889150d72644791616e4b82f8ef16e4d9f6132176116378810f617e4c84587b1326d8479265486d96617e394438991265586b92e1662ac448932327585984991625c559e621a22c9b196364ff08916611210e458e70be2fc7b8931be5486f962166778378ab17e34c7391910e7f85b8d71be19a538bf1fe1be3bcab07d17e598448a7166424bd0bf10e7385f9ba4c8808d71762dc7a8bf1c22c45987394e34c8c8fb1264782f46f0d21ae4184487110623d090d31ba7a8478a739c334ab0e717621c7b97e0f622c5d8829e63ac888ab3bc1c4b327c30c3cc8b1f624c6d85f16e3fc2dcab26d03))))))
(br 76
(br 94
(k 8 16 0x6a9123e85911e41d1907d1942c5011010af23cef16e2322249b04b91e8688789720a10443c7d0d746466832c8f0e52ec891052dca70fd21a464788e71062065b8449a609a8096621a224224cd1e226c618eb38c44c6686d9e23fc144d709719445c478770fa414790f721e7387f87d3acd110b1be40c658f123209f32c598db12442d0f0db1ae3488798616e578859093ac20a44875906458519150d23ace33743446b84093611e5b85b9c61462dcdd0f116e418228fd224f5)
(br 139
(k 9 26 0xab0be2cc5f82f9360be518a91622dcc720a3bc2fcff05d11331ca709b38c17c538832ac3644f9660bb1348f1091ae26c478e11dcc5036481314538f50ee6a80f47fa0a354708c91ea3c46e9120ba37444a02166374174a917627c17ca73f40ce1ec268811061463c87e8ee628549ba32c399a21921363ec9320a3f4688cb04d0b31122e8d537418a3c8fb12e3b86ea221622fcf54343841644790e17c6a87089a1524545d9ea1ea3847305d11e29cff3b430c2a87713635c174e105d3d4e50cb1da1a63b51105d1dc385031113f440cd51b21da7a8658408ba28c4d03315625c6aa1a14e2c45486993e1666f8ef3746508f1c2324789150be3f46e91305b0fe3f443cc53fc3747e8e61fa6186e8fd11e25c738c91e2455090c911e40c5987735427c2fca92263dc588b71767a87f8658be4242a8d10a91767a9da3a82fcbb0e7424424ab0f53dc2a44ba1e17e8a85b9922227885f9461462dc5d9f61622fd0d0b715236c5d89b3943dc1dcbf34c0fe1e5151c232c78858a1e424549033743fc31cb11527e83c82f87910e518fd226146398259521ea2acbb07917628d0f3b47d05f0cb1031d42a91e14c2c84d0cb29c3c4558cb26c1a2718f11dc2ec8904d9562a4538b1176498d505911129c4d8d511223c65a3221621c448c909a14e2244d87d24d0d07d1522ec5588f0a32fce70e315621e4d8cb2121cc3f8df2063f43fc479522244f8bb3d4cd)
(br 135
(k 9 23 0x478a71110aa659051f235c2e88f0f926cf50e314e688539fe0aa26d0d33426c26cd104d4643d0970cd1ac498738f623c3d4771162285f88314e23c869da1aa22a2a8d11e236488842ccd4143345d8af3d4334519da3f489079404112859151c614e224418810d62e88f1aa6e839cdd1520ee5789f16e354e508692632c32c2243c94e6e88289a1124d8448b723c3b81dcb7344808438890ee2fc479ea2262c4e50a91564647a8e53f41ea5f88f0bb29ced08911e29cd51b42fc478771060bf3fc890bf1623e45489a09a6787c8de1ba454d108921630c6893e11223ce70f51ba898268f511e224728688a7375190891c6464689763a88c87995e186518bb0ff2c43445889b1768a88a8f71e623c768bb1623c47199a2ac38c6b8cb1a267823c718d11967f9ce08a1a47384d9fe2c455a222322ac5b8bb1622a47785d8e51522c5113d41fe588e505b2a4539fa23229cf90a90ce28c578e512e858518b11ea2ac6c9aa3e8548bf0cb156538858ab28c778438ab12e3741f4932c410e548a744c1549f10d12e5b8559e620a11e548b739c29cd90a711223c29c548b71623ea2a1e64587387d2ecc5)
(br 131
(k 8 22 0xff42c8c8e71fe2fc1944105a7e8328b20aa448328a71123d50d0cf14e2062ecbf15e3fc8086a0ca1ea4d8891343545382a9061e8578a71066e828c8914e38ccd0bf0d52242688a0ee1b25f8869012c4548809562ec3f4868bf1763347294e368448d10dd112344bf0ee38c750830f51ba3348686d2fc3b8578bf0aa539da0a93b48c9151fa3bc1350121a202224868772222bd052cc28c698df206374454b10a31ca758f710326c464558f72268482f8f91d64446694e16629c778ab2ec7d1111b633c5f8538b340c4382d8d927c2a4ff1052ac1f45988939c2ac598a709a3b8548829560be4d8bb3d4c5)
(k 9 19 0xee2cc858b110e25c5388185f8f32a440cb71032cc40ca30fb0fa5785d8479522bc558b33ac13c3da121762c46b83996e2cc4f8a30492bd0b0b3196404799a67387d83e8e54441ea3e8ed0ba8585886d1a629d030f52222dc7d8ea07523c408f133442c829111f6424c5058a222ccf31aa14e2dc818fb2168a8818a7216869de0a33bc8583e96236c15e888eb1032fc42c818e5464e710b35c37c5885f8b139c438db3ccc70559ce3bc3bcb30ef28c4f8638752bc31d1521a0ca4383d92e1de0fa578d912632c8594e2fc18e344ef2dd130931960930da8887d1ba898888931a4384498d51d64245b0ee3644242cc5b89f44ce70a31112a4f51190d9394434769963f42dc5b0fd0fa7387086f0fa368d50b70fa1d4dd0a316e7a8248751663e45b9268581b8c30ee17c898931368a8538f51c24244d8d71ba16629cdf06d23c3749f40c1bc548b7162669ee49966578b70d94348c8588fe22c2bc1b85716e36c739d621c12e5f8c31b62ccc71e253905136224738b32323d45f9460da2223e9a615e6f85b8b33dc414628cd1ce3d4cb05f95e1ae548579e231c31ce51be1a63c4518c717e598549fa0a31ec6594e0ca5b8598cb3dc1f49b44c21c5f8659662bc1d4a71560ea5ba2a1522bc2fcb70fd35c314ab1be1ae0fa3c8fd0af39cb10670fa668b30af1be2aca70bf1b217e578cd3ac1f46f92e1622a4648a316625c6c9ee858648dd0b62223446288911e7382da2a08e1e50d0b70521ac538d91465f85fa3211226c7b8a711e11d050538ba14e3288f2ac2acd340cff)))))
(br 84
(br 98
(k 9 23 0xef1da10e44cf70f710e33c7796211e1bc5f9561562043e87f1061ec8089710e4548984594e22621c8f08f3dce70329ee1ee7391527c3cc2043d9122ac7b88889736c738a708119e479fe22244c4d8a715e43444cc71be424464d7162454930ff2222bc779090ff3dc12424cff0ea89849a2a464d50eb102464204519111fe8990d21632c2242244b902202478ed0ba44421c9b1fe28cb108f1161a43a88736c23c6a8b119636c518f611339c6989717e6784d8589061d44b88b1a64043fcf31461b65f8bb2ac1e6408ed16234c17cff15e1d4679260ea1a626cb120220c518478ab21d05103226464828bb1a643444c729561ee3d4848fd176454650ed1ee3f4729ba1ea5f93e8b81ac8f08f1dc308478ca1a43684b88127c1bc9b07291e2bc828a72323e46789b12e3c82c48f1f424c8908892e2bc4f86e92611e7385589713e1f44999613627c498ee12e14d0922a2d8931da2cc4d91320a2fc4789f07a1e42b1ee7e811c8108124c23c3b9627482ac5f22635c4d9460931ce204788c722a2a8fd0af1f42e86d21c12e5887892621c4f9be1ca2ac7789f10e4584789f15629c3c82e92e22cd509313629c224438a7464459e68783b5171020de28c4f94e42c3d4408ed206464891fe1561549b0750a73d45792e10221a27c8944507)
(br 106
(k 8 16 0x21e45c5507b0f523c4986b14e2cc6d09b11e5e8418879160d25189f1941a45d0f523c4f8931166e8ef1c63cc27d1908b0be4450d0af26c790538ca1b44789b0870f28b9a211e3bc739111f61366b8798d61ae7a86e8f50ba25c8c83286a539020a320c2c8ea438cf0e645c7a82e94e02417486916136344e50a71063bc610750ba4b82a8678da1cc5e91e1361623b48f0ea21cf70831de3449f09f13622cdd1c43fc818e711938c3fc9b0e745c2321e4e31ba5e84d85f1868882d9111f624cd10f31ee3ac788ff29c20c3a8839265987d8d10f329c718870ea7a824d1921a3747a888a2e1068183589b2f424cfb35c89)
(br 58
(k 8 15 0xef1011a21024f9da1948c8558710e13c4408e30fa7283e9ce2bce511730c8a8872121a26b8e122435c539171662128a9260fa0f2769d20ed15e27c709ca11268a0a4b8a7087344518658af40425c8b06527c498749021d2404ab0c91022ac719ca13e2248189709218451a2a0891cc558ef1028299a14e0e66590118e3c4778ab0e938c7c97a0e21dc6b8708ed12635c8911922e1944490b05543c324698fa25ca711734434453a0a0ab1be4488b0fa38c4249744421c2ac8b2fcf5)
(br 62
(k 8 15 0x589010ee13621ce522a1366e8bb0d60e514e648f91621944095e051a2a6e8871133948688f40c404298d12124347b8bb1e2455110890ca4544548f1063dc4044b94e394fd04da221ba408f90748ee8684b88f3245d9a606512e798e72120d622c479fe0494546484545c3851108b3c4454329f222a29c45a02394bd04094e1a4858f908728c12c8f04e16223d110bb3fc2ac4399210e4b9ea0832f47a8408f544c2fcb10971bc3d45f90e1762fc718b12dc26cf710d3942cc47a02344ed)
(k 9 20 0x578ab1b645c4088909b21e65844a0615e4f84090f1122ec9308f21a11e21c4d847926388678e63fc8385883d85a448610499111e643471a1e3ac24cff196394839151e428c3c87f07124c1cc9b1160f325c55a0e0f224cff0f71ae45c838572245d02e8f72248b81545b8f51ce0e9ba1ba174828f51c42242505522e1680aa438b71fa0a4728f743c3d08941c1da454551148109310211c2b87908388a4b8f50551dc2acb705d102448559170b23ece710f3dc204498b31461fc459fe2699a22e15e4588f07f2241fc579fe03a19629c9f11e144144ff069112359ca15e33c970891661a64789b12e6f8c703909708923c6586f1661dc23c713342bc4b9020a61ac6d8e92264649b0973d41ce3d45b28c32c9f03d0d60ac8b43c11e29ce521226c5189f3dc2041c49f09b2166d8b710713628cb10810e71765888791727c6f8b722429c7083193e25c6908f1ce20c3b90314e22c4d9926e8ca06491e8b8f310626c5f89f146748e11f63cc7a8748f511230cdf2323442244f8f50a724d0d0f52ac2c4648e11e671a1e11e398519fe11e1cc4f89b3bc232759071de3f84488313e44c388898f523c414b304790e718bf1367682dc538eb10f39ccd0eb20a1e4768f11068b866a0e3fcfd08120a3d4418a720e0e93fc798e715645c9309f3bc24ca31366e8da0690ca478cb0da1ac1e47708b91e6e89b08f1de26c2c4e91fe3d4811190e11946588c9ba1a432c5908b3a41749729c106749051961bc738dd08f3d41be7a8cd29c23c4d905196558e2186334708f50773ec40c3ecbb1cc4384b8652224d85388b1ba335050f50de728378bb1c27f85ba124488886194e26c4389f16e33c6d8f91fe1fe739170730da38c639066b84786b0d70e62ac8910e11253869404bd)))))
(br 88
(br 58
(k 7 20 0x11e3947a8dd22c3387129c2bc478fe13e23c879020af27c8309f45427c29caf1e23f48910721e2f48ca122ec2f47f9ee40c32cd910f15e1964787a93e3dc818bb2ac2bc5383b8873745b87899e212638d90c541c45cd51d21d28a8748e32f429c708b739440c5e9e6212224f728c39c478cf1171dc6f8d90f51745783594e1665e92e1ca2bc1c4a717a3d4464810fa12e29c3e90e3ec3ec3e8d328cf903e95e25c2cc7f13e3ecbf)
(br 68
(k 8 26 0x43c698a71e42687d08f0f42a8738f521a278539ee21e248fb1071b4cd11631c1b43cc9718e4447a8b61ee3987b8fe14e1cc4b84b8fb24c8683397a8487287b9264243e8cd07b9266994621e21e728e91ea3cc7395e1053fc414e70fa17a7a87d9ca3dcbb09309b1261ec74a1e06324ca310f25c29ce70e72bcf10a712627c5f8d71de3dc26c174930f63a50f09313e578731760d324c5790928ceb0ab07f27c10c9b17615e4b8f73f41e46187f12e1865e8bb0fa18644c828ed1c221a5389743c3348494621e57a2a12e12e578f71d60da41c9f1fe43c1b4628d526cdf)
(br 64
(k 8 14 0xd522e3948386e88f1541750f10d0ba0b28b87f87a0742a88684d1fe41c713341746a84d8d543c1746e8e2156355171d22291e174768dd1de41c5789f09b16e4250f1fe329ba3b45386e90d3542fc4d0f12cc2ccfd2320e2828e90d71d2434e51b443c2487a9160564d8a307124c4784b8d3434124e92f4e71da3cc758f109b4247c849a322f42dc5389b3741e2518ab0dd26d0d0fd3a47a8fa1fa22e4b90315e3cc4f8d709315627c4ba1e21e29c4d8d71e66f84d89741c1743287d20e8a84f8f93bcc5)
(k 9 21 0x25c269050f621c7f88f05a0d41e8a733451a1e13e25c6e8f71fe28c3dc419361163d8639261fc5d0550ba13e6e8ff10e2bd170d30e62066e8af20a62829c8b0d526c174730fe1be4388f07f12625c838aa2284388311e32c3f89b15e29c4f90319424c6a82a8b726c868c50ab106324a308719418a8b8dd27c1fa5586b16635c868c529c384e520a368464cd1150e322cf51ba1c6374af21a0da2ece11ae1fa37c7b8de3fcbd022ceb1ae5184788b21e5385b8c90a321cff05395e8985388b1fc1ccf50af42429cbf0629162ec668b721e0fe2ecc92121162dcaf0d534c9b0c51aa3d428c5794e26c830df17622c539091365582dc6290b40c2dc6a9161761fcb31b60aa354bd1033d41747688f1aa16e738bf17a6392611629c478f515e2ec19428cab15e3d478a1e40c43c3f8af17649a2a3e8404268499ca2cc6a8669ba19a2c90d43c2ac2c8b30933fc6e8ba1ba11641ccd0591541368788f12621c711142325986a9060aa164a70591ea4790d2f420c3548b1261544348f0bd0e2438669368b83b8a70ba32c268498dd464828e115e1165587687128c4f88c93614e27d0d202368478ab2062bc2f46192e11e2cc87202136658e31ba15e2f46a9461ba2f4a719432c6e88307123218ca720211628cab0dd1e24049309311e22cd50511267a87690b1b233c6a9071ea4d8fa0972bc3ac9b1463bc818398cb22e28c930a71f626c7e8b743c1bc45c879263e4354971f67384d9be12e83845c591ce40c779070da43c8b31479))))
(br 68
(k 9 21 0x5584f98e2dc498478ff1e65785789f2cc30c7f8d712669823caf2162dc698d71960d743c5d96615e5592e13e13e30cfb1fe7b8618cd18e2bc8794e13e092538d51b6414354f30e614e4585396e3fd03071a1e16e7d8f51aa45481887a0a424638ab09720c25c8190732435c4b8c734c9b07b92635c879051e61662ac7b92e6f833c8592e24c24c4b96e1be658499c617e8185e9e60bd25cd31d61d23345e8b319634c1b4668bd18a2fcbb0ff4146a93615e12e598bb0eb1763ec828f72048188591e10e6385e9aa19a5b85d97e4f8598d71ca354858419360fa5f8629961d63946a8ea15e24ccd06a96e4642e8728ea778808c52eca30690c90f73b4eb20a17e414870bf1cc7281fc3693e23cf50870fa5e8888419ca2f4c30eb06d3ec6583e97e5784190513e4d9568b89e28c7fa2e30c5597614677829caf39c3945b05e95e1fe2f4bb1fc216518ab31c17a638a31170ea2f4668a32bd090ab1172bcfd0fd21218466a0e13611624c4d95e3f4838a33642ac2acaf0b63f4769090fe20e4f9e220e22c7e8838bf15e2acc714e2ed150bb0ba1765e8550c531c2ec518ea3349708b9262ec5b8bd1170da4f85992e6f8518a716e2fc7e8df0df2ec28c8496616626c518a72bc05f1745d8b745c9f3ac26c458c519e35c498e517e1365d85797a40423c5e8ef1365585f8739fe41c8694617a41c3291108b394a705e8da41c9f40c1f40fa8c94e3ec28cbf1fa3743b45d8df22e3ec8f0752cc2cc8c99a2f417c17c7a8ca2f49f3dc13e2f466936384848d71ee3c42bd190b70bd2bc9320219a0da2a8bd0ea5384d8af2ec2dc5387525c3347787518a2dc6a94618a1e2204cd10e1d42e9051ca18a578d509b2f4b343d13)
(k 8 16 0x42c758b315612626c8a91e0639564d9f60a33ac4990e1362cd030ab1e640c830a322e31c5d8b31ae45849877a065b84991507f26d13093077a0644c9b11e1d6184a32165785790f09b22c518b317632c3287709341c8c94e15e28c6988790b22632cbb1133dc26cb716631c970af0930e920ca70d12dc22c538d10fb23cab0a715e3b9071ea1f629c5586f95e15e798899761967b8d325c1ea898cb15e40c870ef0d123c30ccb0c73d436ce911539c798b328d130e219486909232364838d71192ec0ac328932cc394769961b224cd10bb0c2749364089f)))))))))))))))

set_option maxHeartbeats 0 in
theorem closed97 : ClosedState 97 238 (Nat.shiftLeft 1 97, Nat.shiftLeft 1 140) :=
(br 95
(br 87
(k 9 25 0x32c258721ac748a30b61ec7188b1d636c818e11e63ec558888589162545e8f116621e688749de0871dc5e8b33ec890c942c0843450b1e21ec3e47e8d110a588e90a7146708859562543bc808b53ec7910316225423c4e9a23c44047a8771566c86c8759c238c789113943647b89517a3ec708893e4274528819f23ac7d9b62cc3d48090717a3fc568a311e354174ab1e22148b02f962224e91c4354518f310b113354839091c43647d1121f24a9010eb1f63cc8391e20e7481cce90f622c6c9070b61d45aa2e0ab17c438e11f63a51108d1622d4528951c26587d9171662f4ad20418a478ad14632468880870a222b4dd0770ea4287f9aa09222245a2611a42cab0493a43e4f324422c4a89713a2cc3bc891171c25586d94a0be7b85586b14a424cb0e134c21d0b2a42f4454539a23fc6c851a0e0cd344950839b23a4848f12c47382e88d2a47d87796a1a2244b32643cc3bccb1c62167d84e9a223c3bd1710f28c1ecd51323a42067d9133dc3344aa020e6204274a71f2838358a92b43e4b514a2cca1)
(br 81
(k 9 20 0x6d12a1543946321612a394790131151e4f90792a40c63c97a15242c5ea1a34c278648630f20827287292a384788698508e71e4d10688f25ea2e0f71b443cd10a5394858a909e33832c8587f45c1d8a11723c42788f1ba3b509091113254548d11131b22a8bd22e0e1454729171e41fe3c9fa0f25a83c8e53c41c23c9be0d12e48ba1222e3c45c9a63b83acf9156156688a91ca1568b8f10e53542244c8911423c473a1a14242cf510d0f72243f88f18a2ad130fd1da41cb922c35c428498813ec5c89104f122424448e743418c869ba16a8387f8b90e25e8468bd102284a70711161fc448810ee19c2844491718d1308d1fa3248b87d26c1723a87d1122d42244b90a5ba0619a2d45683b0790ea1b44a972172888858e20792e4891d24241c43c9091d27f8a91f21263dc3dc8914e1d45a9021522045c8e61d22a50d0b53c4ef0b519a1c2568c91f21e4528a90a53943a47c8e50e25e83c8d91d2324529aa22a0da5e9721e24444889911e8687b89313233d130f312e2dc758d91e23ec6b90f344344488b519244d1727c244244f91e63443bc6490940c4287b97a2843447e9ea0e24344491339417c448ab1da6c8508851ea34c27c4d9b28287a89f1ca3cc678671be888488cb14240ce70511de2f43a9052e49d)
(br 75
(k 9 27 0x1126c8990a2414488b11e61347e8fb1f21123250d0b10e2848214c91523947c92a1123cc728bd11e10e86a221122142250d1627885e9171662a48690b0bd0e22247b8f92545a9c21fa2c45288f1be3cc590710bd32c1c4659c218c32d0b1a626c54865a1a2cc1c47c93209541c5f08944c45c4e8a90a92d4b714a508548f71a64547e8f31d6142868a50c93c438cd50d52d48382c84308b2144889b1fa6c8bd1f4364264429c237c528a91621c6264869921fe478f90710c91ec448911fe204588819f25b84885913217c4d88510620438c428fb1c43da221624445487b9227e84888120e3e4508b11f610a88a2662827c8112217a658f11623542c4df1360e22c4428f12dc3c4b509316215cb33743f45b8b50b50e61ed111262cc5885a8b11dc24ca505896e444a104fa2e3dc838a132d010cf1963643b8b31262745e8888d51e21c45b93e22632c5b877222508728dd21a414b10d31e2394758a920e529a20bd21a34c4f8e51f236ca513610a2f4b11f62dc2f4df0bd3dc2145e8f714a83858966748828a1126444254868e51a243c54903424244cb1f61ec3a4bd103214344728e917a4d8429c25c83a4ff2161c4879171f60e26a8e31122548183da0209a658658fa0f68983fce912a7e85e8f922e40cf3091132868488810e23ac3c8f1344354b90711322e450a0e10b3cc748d5374a7)
(br 73
(k 8 17 0x911544686d1ee056398190f72142785c8b11422648b07310a13c84a2a10a142398278f21f6454910a122c2dc6a8a11ba1ba5686ea1e8199a0b91623c8589163dc7f0bd13e2cc2cd130852e435cb13943e41e4a521226c6c8e12222dc859be0852122484285616c16cb720e42d0319a43cd922a1622187b9221623dc7306a9da36c7c8f51de4548b0b315a444688733f4122648711b242c889be4e8368851011cc8a88120613e6a8749ee43445c7b89d2164885b89920e6c85688f3f44446c8e121a2650f0370d92743a4850574543f9722222dc4f8ad3fcd30849012042cc910ed2241f64a9f20da224991014341643a8ad2842848094a0ba394b90852c42245290d444b5)
(br 90
(k 8 18 0x1322e50d19c528731fa5483a8db06c11e3a9c644426c4c9b214a7c84388f15a33c888f915226d0307519640c26cd91de1784f8708f91522cc750508ea6ca2e152254728ef1f2284819110751328698a1420da4388310d22c6d86d95a1de2f48b95222e2445e93e1163e48f0808f24250310d18a7285988f1b22e49b1ac20c7c8730851425988f1b20ce5b8871360b220c4a8ef1ee4051517244823c449072dc419011363742121cc5521c21d0d14a588488c5222454699030b21e22e46f10726c0c4b10c51f25088697a1a637c21c793649d0891014346a89d1f621a5c8809c62023687d9012cc37cf90e62947f)
(br 78
(k 9 26 0x6a9920c93948517a284698549fa0ce23c2f4fd0ed1c43f4d53447a855a0a21a354828c92647d19633c878db1121c4768a10873448b8e7216112718eb0fd41c324468d11072850d0a71422dc7e8a91a2264389ea2262844d8cf414d903d20a1fa288ab1221fa45c838b71e43f45b9920fd2ac4f8b740c509f21921ca4483c8993d4868ed0a722e6886894a1ee738448a90b721a648f940c508428cb1a223c7190d1321a67e8df0350968991721614e434cf3641c4688f31322dc8699a788448428e71b6204509922447a8c50f13345495a2060e25b90d04d23c4a8ad10d0e2658388f1102428488d11025e83450721a5084f84b2650906705f1a23f8850ab20c62829cd10891447a8f11ac18c7e8c9156568448e60e64883992a13e2b4478e20e6424668f119e354a10830c615a4489914286a221ca2845e85ea1a0f26c8f10eb1e25684385d11a76852887344b105e9b23f42dcf920a3bc1c4ed1ea3442945b8e712a8885b94219621450911324b9)
(br 69
(k 8 18 0xc92023c47c8d12165e8b916e2c44c8a11566c86c8d516e3c456a120e736426cf71fc1723dcab3f417a4f8b712a20655911162728728d51322b47ea2a13e22a508409362544c8ab1fe3f5070e710d3dc7f8dd1b63e41c632cf73941567291307a4550f1170ee2b45b8f740c3940ad03424910b90432dc3d8ab1e22cc569090b3156668cf132548838dd1de1ec8a8f718a3e4868cf09909a1c8428b721a5885b8a9136354568d61ee3f47f34c23c598428792ac7382c48595681839cab15a488f70993c43549b16e20e3dc338b72e4df0950a120e558b10b123c284670ab1dc21a50909162438408bd3dc3f4b306717a4f8888951a64144395218a254b711112a1dc338b7264eb)
(br 84
(k 8 21 0xcb15a27c809e21325b89514e1fceb1110b42482b8f120252852a1a0cb3c4248df2064d88087694a45c3a8c505e90e37c7a8c94347b05b1e237c3f91720643c679121d615c5b8ad2cc1ae2b8698760b487832c3b0ae1582f8861fc26c4904919c1fe33a068a83b4f11172944d840467224394698f6212599020f6214384cb21611a175110d92163cc708ce1c43c83a8bd19a3448b87f3a445c990f73f4ab0708710ce748508f61744a83390a0ce2ac468834445688090d14a35cb70709563bc5b90d0fe254cb0ad16e3bc768e120233c791cc1ca6c87e8e92ac3a48313614a888d10f61ee8484d8ef34cb9)
(br 72
(k 8 19 0x3c8ce1d4448f91c2314314fd0f940c2dcd90a745484a1e07d90a334808f9216818551031e4338860b72144f04f0b926c3787b0a71dc2dc279660fb13d030cd04f166428a502607cf10ab14e26c2947b10c21a228fb2162e4528ce06e8483384f1f23f419ccd454f703c9b219c848fe07b1b23a4c50819ca38cb708d16e4247c9011f6388f10e9202434568b31627087f1cc1d46a8e512a26c858f70751625585595a2dc4247b94a1062945b88d2ccdf0f921a294508ab1e60f25e87d96617a7b859a1e09e36c538cf166858508e919619cd1055a1e294e503c95a2c4728a740c3fc5e90f27ceb0f710d1fe4f9031be36c14e3b9e21fc358668a13142dcb104916e7e82dcb118a7285b8a110e42c478ff364d3)
(k 9 24 0x33850a062b4758849ee1d64483648d1422b48487b14a254424871061a221cbd43c204708b71fa1c414a4489f12a878468818ce254a10a110e29c1ee3887f9024f85092a6984789537c730a10a11b47a9030a73f43e4df0fd3c4284eb0a7394284770832f4284398f91ca37c7e8398670b63ace70ab14e5e8f105e8a7284688b71ba3247fa1e10222456a0666841c870a127c468b31622ac43c838cf1a63c49b0d32124c84488d2127b82c49937cd91e41b23690b37c2785b0ee3bc799150a51727a88a97a3ec790bd095424730d93c4658568b114a39c55095132224eb0a51be364294e72223381342d8bd1e43d45e84f1b429c550d31b2758468e60ce78a1e172294448eb12a7b85585e936364539ca21e29c698bd1172ac7b89b14a17a5999a0b929c5985e8c918a2b4788cd2ad031fc1b63988b8b31ba3647917a45445c778b317a3f4798b90fb424369153dc16c3984f3c42182127799a2cc408db19c2c45089b0b72045e85c8f129d030848f210c818708ce1b25b8709de3f43bcf73ac43c4f8bd0d529c4448492a19c7583bcf729440cb91e22c4e509505b16e3cc588e92227283120a4547e8550e6424338192729562b5031fc334284f120e2121dc7e9321ca29ce10ad14a27ce90e51365c85c9626985b8b31092b44d8f311a0b31fc2b8bd2943bc598bd2642b50337c85))))))))))
(br 77
(br 91
(k 9 19 0x1ee1b42187b82190a3950306d085172728d91be40c838b610a29c7b8264670c43684c8b6878d910c718f70b63948a86d18e1ea7e840cf143c9d0839ee2746690f10a19cb507e84787d365031153dc2cc40c8f22a2e46fa1e14a23c598729724288386d1fa31c13c63a1e2e49d0c91b23947c8e911e5a8f21ca3e47889d0b60894543c89d31c10c728b109e44c44c9d07909e7891518e8182550f20a40c7d8a11727b88a8f92d49104e8ed31c7883589d1be8784a86b2d443cd90d922a858828570da3c48590f40c4542550f1be40c5a9ca1667e84c9151727b84f8e52163cc778df0562d46b8e13748b08914a3744146e8f322c29422cdd22a218588a5116838354791423ec6f8671ca2f88a9ee0b51f6369f21ee19a798e32744141421e94a3e48391539c1f50f0c90d11a4568f50fa2c4828a53fcbb06d91e17c3784e87938c17c478e52227387e9e60ae8187685f11a7b8218798f722c2d90337c39c1f8e91ea3e4349030be20e479760be3dc8a8790df284748b942c3dcfb0df3841761f8f322e20440c893fc32c5c85d0bb23c52a1e4b8508b118a3bc7f8a708a976314851ce142808ed0ff14a3e50b0e11428384e8c91327a84883ea062144e89943c374b90a10de2744a8ef21e2647f8b93dc1bc6f8bb2166c9461263ec428ed21635c6c841c6f13e3fc3e8b540c17c838839f629c5c9ee1263dc4b8bb38c3b4a10a1166254448dd37cc1)
(br 89
(k 9 21 0xce339fa2b50f3342d4f12d4748d50f2728339b221e2d83c8b545412642c672142b491056a1e5481b43c8ce16c21ca91220b65aa0620e19c4f8cf09110a15283a1e1e437033a064e84288f09d1521c5070a92b45a8861f609219c3695a1c4404569fa0a92b4850fd1ba4c83c8673c46c83c8388a14145c8e11f6838e50ff16a7498e0c740c7890f0d21dc35cb50d736440cbd0ef3a4424868e91f6568548b110a2d4fd1fc214248710cd2122d4ad1fa20a868788ad1fa4c8799ba2062848291735431c668ef1da3f4679d24582f8950e241c808389aa1626e8b906744c7492e0853fc324e90b521e5687fa0a35c25c6b9623348382f8a11a243c9f3042262b45f1ae3bc1bc7390f24c838408c11627f8728a11264347103c90224c154ad1fe2d50108111323c4f8770d71bc27c7f16a1c64b889a1a6e877887903414728b11fe44ca5087942314828669223a48684895a14a2b51515220e609da19a2d44888b9521fc4e83c8b521444c9736cdf0e50fa2f4455071ea3a4868e710d37c2f49d0c133419a434953cc25cdb0852942945e8b9122304549da0e23d4779013f4f7)
(br 119
(k 9 22 0x508378b52a42a4550b64543685498e0d73a4850a9244384bb0a928c1e2519072e42141c62d96a1465485086e96a2787b8da1463dc910a31e23f8568fd16a2a45198e1d214a568f32ec2ac5d8911462c4df0478162ac7885a8488b50e27c88610a2f8a512a8782948a95207516c3696a12a278519be2ed074240ea10c669ba28428c890a109c2c45f0f61a21b4a510738c15c449520752d4508a91227c8548549465c844ca90b93c47e856a12404888cd21e638528cd15a2a47ca2a3386a847a1e1f229c54a2a1e229467a221e2518568a51522d517048a2e454810b52ac43c818f11ea5c85c8b50fb3f4668d51ea384c71151ea254408c916a1e25297616a1fc668a918e2ec2846b0fa718f22947b9130a545c454fb17c748898510a54341d22ba2e66886a0a1d2204648fa35c0bc5297a1ba45c5e88916a324528b91d42947a8851fa2d4a10f71fa2ec538b120245445c2a50d22a2fa0e1722ec5488a96a7c8508a71621465c8f121c2f452856a1240c5d8b51fa4784891512a294428b50fa5583d8a51561562f5110b531c31ca320e1465c8589fa879a60fe2ec4a8588da2346385290a28c45ca9041952375150b10ea488818e91465c8488d32f4184588a51221623c83ca2a1465487b3343a46e91117243cb53941d25c8f90f93d4288284f5172344a507c94a1f221a0a146294454b9162414dd0b13f41425c8b50ad294748fd4043a4588bb152214518fd33c23c5d8cd0df2950d0368f22a4508568a9142408950cb1ce7c88aa1a142434b941c8b)
(br 115
(k 9 20 0x1ea1fa6e8bd18a1fa41c718cb1b62f468a1e394769130bb1322943f42ec5f116588498b144c68843c409ea374818952e441c5c9461262646795a8897a41c5d8df0ed28c7985d99a19a28d110f544c444519ba17a21c798e52d428cfd0bd2b5090ad1462f4488d92061961465c9ca14621e589131a61a65e9da1ca6e8fd099087394818b11ae2f45296a8082125c8fe2442c4970f339434ca30ad17a4e8144b122c1c4838fd06d3cc4249914a28c6297620e6f85d8a314a3ecf74342c46787f1261ba1dcbb10714a44c5691614a7b8529c60db0ac4e8c715a5ea0a16a3cc888fd0f11422443c95a16a284f90d93447287e9010fa518528932ec2842b4a540c7da2a19e28c7e9010a523c2d4e307f2742f8a120e0fe33c4086793a19e63852881454498e32b42b44e8a32f435c718a343c3f47890f116588519ee1ee2f4728a31021dcb910714a37c4c8bd2ed170d31b227434c818fe2064887e87116c4548511517a2e4970d922a2f4a30a344c41c5e9761222f4f70589fa15c43c6d0cf28c2d8808fe24428cbb1c68b94e22a0f23687f0d91624b88a9111d24284c9e218e34c4c8f72443946c8f92d4222638868c71f28790722a3a4fd0c712e24445cb510a3f50905714e3c4838e140cab)
(br 83
(k 9 23 0x708db31c8584b87f3ec678f11960ce2b4728bb2067f82784a99e698678ff3cc304294ab17a234688d33dc3f48486ea06304788e91ee1f62782789d34c2a46f0a933d071242741c23f8f34544546d09d172254970cf1e4274678ff3041e4418d31e2548369767c86089918e13a5e8f30f318236c3389d41c7b8558f33c43ec8999e19e27c728a91b62747b8c71566984e8f713e254869c22f8206184c70a515a2e4d30951ee2e49d0d32a425c4e9822f8911768b87a82e5091e28b8f91fa1767f825d1743431c19ce91a6898ea1a62a45d9071b24542747b9f2304819114140f12a4971ea0a9444568fd0ee3b4c709d0ee6087a8692ec304930a917631c4e9b27183c47e9090d515a8a84487144cc70db1c62783a4e51924b87d9171fc31cbb060a2e2b44888940c15c5590313a6987483e9822947c91521a1564f913097244419ee6683cc7a8bd3647885ea1a2222f5010991fa2b45e9f615218c568f517a6b8548549e6264638fd1821c4e50fd22a22e658bd15a7083f8ab1ae2b42b4f512a24c6084f94a71856856a2a3e4ed0ed1825c82a4338973847185499683a1e21e1bc43c5c9e234c2145e8ff22219874888a0e6e8449ea07d21a6e8d321e3dc7889221e45c5c8ea1114347a9920ba1ba4c91121a1d4fb086a2a7c87d8f91823746799a09e31c878a91d2828128551722f4868ad0ca3d4838c544ca307f9463047e8d91f640c878788b90e2708839da3d4b1)
(br 111
(k 8 20 0x669131f22543250d1d22842749709740444cd306e2842886393e18a368d30931fd171da1521fcff1171a6818f729432c889151b23d44f8a120e8788b8d70e343c374d920614a3244c866952364cb1172843c50709542c0da5089514a225150891327a8768953842a4e92ac22a718d711221a4a8e90e92ac274dd30436c7487718e20e548e51f2254254dd09510a364509ae1262847f89538cb50d722a0ee1a4818a11ee8b8899d23747a94622a1ba898f51523a4455090274043a4510dd17c44c6999e1528287889d4343846d0d743c4344998208145c609131031828694a10227c868952062946a956568749010ee1ba3a46b85344432c558fd1ca848348c53c443c458973d43747a90f364204889090da2aca12c40562247fa264347485f0da3dc0ce468854541224a9821326786e94a1c6434ad0e93e4226528c51427a81d4951522d45284290223436a0e0da5186e8f52c4bb)
(br 103
(k 9 23 0x364488cb0cb27c7486990a10731ca51fa1fc3cc970a121e898f70d71ca2744f8890a525444c4a879344828e930422e698bd10921e638848933043043ca2a1da38c9108f274ad0f93946e90f182388ed20a23c8b8850e9354304749c22268384889510a3d4fd1071823a442a1610641c3c95a10e41c4b88392a3dc789e61ea20c20c9511729448850a26234992ec2ec2ece918e3047186991537443ced0c11d22f4839b20d11da314790d67883691513a3b4f72e41223dc7921218e428e50e513241cc104f18e1fc9d1011ca4144887525c3dc8990734cab06f0f91d23c47b8e3216848379ae1e27f8888bb44c145150f119422a3e48b8c741c748f20e90ea8691325c304688b91963e46b90b1c60de7986a9d2508898bb0f225cfd0d71112546687e9d22e443d132ac4341d8710bd38c3e8799d231434cad414a9072a1e0ae4e86987f2a44b8788e53044442a43b8fe34c5ea0a1322b460976588788768f132c2f4d30ed43c444a11111022944a90135c2f45288d142688389ea1da5684686292e284878e103d1bd130d71e63fc4c909374a3)
(br 99
(k 9 20 0x20e29420cbd1072d442cf10a32e424c5ea0214a404f508097a2d4748294c1176508a341424c8189517230441ca51460ae27c8297a2167a84f8e91723ec7a8e1285090c113a27c28c4b90113a20cbd09113a5d87a9fe8686b8fb16a3743746a8a32ec1826b94a1c268851a02132254384a31fe5c8838609c63747d8e12843f4f54543248a8d31b642c7f8d11423dc41cb909938c1644148319227cc12a440c838fd1b627441c428bd3b42f4e31072067a8429fe5685185c91e1c42d8bd0a31f2394990ed2124147f98220228cfd1ea14256a1e2f48d4344a8f115a6b8a10bd2e4434808d337434ce910b3d43d45d80695a254328fd0b9304254a90e5294e306b9423e43f85f12a43c80a062162e45e9f60d33ec748e30633b47a8a922423c2b85493e2b452856976275070a315a3d47d8d70c67fa220e22843288912a06a254d10fb4045c85a8bb20a404dd0839c6374808b921e16a6d93e07e3245d87f11e7484c8753fc4548389d1423fcf50c10d51ac309072061c63a87a93a56a260a117a7189f06b40413c4f8c213e7b83086b0f720c4685e1ee3546085e8f63f44307a8e91ae4f8f11f238c879120e32e4528a92164043d50f10f1ac7e8be1127f84382c8a31922f87a8f907e3386ea0a14a8781fa1a1ea7f93a20e2e4448990ad2043c8a32ec264748c115a152428792063847e8339763f842899222304749011fe1f4930dd0a34042d47f0e51ba4e85a8a52243045e9261ca3ecb917647a2e1aa3fc3044c9b23dc1fc7f90a1fe748bd14210a5687090b3d417c4a9131ee698548fb2161ba3389935c19c5689940427c338c920243c5687b40c4048583321e1d44e8f741cab)
(br 107
(k 8 21 0xac8b8a11110fe43c4b96213a28484a2a1222849f0971ee12e6988a9e21ca428878d5244ab09f0fe2844484a93a424589827288f13e01c8881b05e15c4a8f70fe43c8582b17a1422f4648d9454b50e31162745a8c12b42547687298a4046c8b11ee43ca31011014543e90d0cb1328788390f1bc2747921612e7e88088190a20e2e8cb27c3dc788b51fc0ba888853fc1a68695a22a27c8488913a2c4c12a41421fe69952206488fd0a943c6c8509ee498279150ce2943b88a91e1fc378518d51d24b8378a53043d45e89d3e41fc5a92a0de1024787f374bb)
(br 79
(k 8 17 0x1964050f22643ccb1d23950319221e3ccd10c115a3c4748f334c44c609aa11619c548bb38c2445d8c13ec6e840c671722b45483f8ee2d4ff1c210a2063f8910d52ec21454852976244670bb2062a83a4e51763f47991621a2946a83688502cd30931766085c96a8b85a8a936c43c8b842a061f6608db1032d43d4748dd17238cbb41c41c3544c972548cd1e62ec8a88aa0e718ff0d11f2156344a90d42e4558da16a2e4f10a117241c548be0fd3a4c10f118234c418ab4342ac838b54042845e9f61821d4828bd294f7)
(br 75
(k 8 22 0x344ed21a16a748a118a2e4708768bd1ca7d85c9c622a6c8868f320a2f47c87ca16658559a621e19670a0607744c7a8d10a32e42d4e90b93ec0ec950ff1ea458748c14345e87fa067b8588ab3743047c90f18a344448c91b23a43d4791f42c4db0e117a32c698d91422e4749521053dc7a85c97a36c7985e8b93ec6e9aa2060de1d50d1521421d4bd0ce17a5d86c90315220c718bb17c1d43cc6f3e42f4588bb23c3744290d1ea2acff1051822e47c8bb2223cc78a1e36d070fd07b9721522e45d38485870a061ea6487a8f71c24143d4f10fd3ecd50f5192344cd0b5176284589ba1f62063c86118a24440cb91fa2c4e507b9722ec5a8a914271854881122224589fe1153743e44e9f64341d86e9562e4214f10893fcd310d0f52c45a9b68b88b87b90744440cb50ab3640d2368872a41968b8ff1ca3dca31ea22e50841ca12c501)
(k 9 21 0xe511a22e5e852a1a4147a8fd0e10bc7f8278ff4541bc2b8951823d48b8ff17c1bc7f9560be3cc3449915609a1684a89915a5284a8ad14622c751ba7d8f91c6454528d516a314729171e63d4770771567685d84f0c11dd050b51723ec5588a93a2f46687f8ab1e276854a0a17a7a8518bd17c3946a94a15286838c77304f70b50752b45d90f0f72a4609010f72ac7d9fa3f82f8b517a8382386e8de384828a30e12ac418fb1761b2878548b51b21ba5d9e608b1bc609d21092ec549c60be0be628f90a91bc7d90f1ea698728e90fd3ec899070ab0ab454590b93d443d0920a2263a47a90719c41c5a9133cc2a4454b916a1c646a021e628c4ea1a22a1f22a4409562e4868b520c304749767b87b8879462a45a9b64385c8ad16a16a7186c94634c4984088b2ec80822c5e96a4348b85a8809a6324858e1172374a308196a28c7e8da1924286a90921a4145c97617a2d45d8e14550719a1031e641c498c51b4188798db1465e8668649b68a88383797a404d30ed1ca3248b0ed192318658c542c24c45451a0e708558b51622f4d911715a2d4e311510d22cbb43c8f))))))))))))
(br 89
(br 79
(k 9 22 0x2126687887337c3ac3f8f21ee37c7890a0d11564045099a0ce788339d6202284628f137c3ec3c8a11e26c83c8a11cc2e43c8a11e267a1e1e21d60687b8932141e42b0c90ed43c558a119c6b85c8bd13c3dc7307910f3c47f0ab1d63a4798f11ae3848b8a136414a508f121a45c469be48822266a1e3f47a8839e20811322e4dd3fc6b8558cb1d61acdf0dd1fe3c47f10f1be3d46b90736c122879f61ea20e788830d92ac5b9ee4e8898b9244448d1142878509d61c67890b0791723c4f705b8cb43c7b9921d6244508d91ee7d8859ae12a2746f8f31327f82850f1728384c9072f442ce925c41c43c3c9133541e4df0f320e0c8408d112242838879132184cb15a09510a3444144432c428628653cc8b8899be41c6a83a22e1b4569d21e60643c9fa5783a45b9f63c45683a8b70244681d4572ac15ca105732437c7b8bd16e388688d72041b44a88517a274d921e608274231221821fc788508bd244578ae1be274788e93643a497099122304748b90af212304a115a19848a1a1be304838e60d22e44489133c2447494a828334558eb2841543ca1e142378508511de2dc7e8ad18a1fcfb0df0fe8287087116e42c4087d9221bc5c93a1fe314838ef20243c748879421f4899e220a2ac7898222e3145c8ff17a254970e11022440c8708f21a4748f722e57a060ea384669090af3ec878d709328489850a0a1ba284f1093122808508a520a818579030ee35c898dd21272832a1a1825e83a9013fcb5)
(br 86
(k 8 23 0x458da6490509e16c399030c919c7b8738648e6848748f22063b46f92218e2150f0e70c722c8790510511a649fa11a3f46f8fe156202345051ee424418e11b61263a4719151fa36c849920f238c338f743ccd07e90b126878e111612218a5590b0f22886519a1fc4687e8910e643c3c8cd18e829ca1ce1ce45845a0a1be388739fa20a848739ca11a86845a1e5486a8e910d404414a107f21a888e10e5424234388933f4434898954542144991e5a84a87919a36c7288521e13224cfd0792d4dd1030ce16e1fcf73ec2d43b4c71ae37c7d90f20a2a4c10e32163a4818e108d19608e5a88321e7b9090e941c3244a86f0fe204f30a913224c609fe1261f44c9091c27e8808e12122046386f3d42043a85107511c2442891a41ce70730c245c8190f10e1c6478891fe7d95e15628419c828b70be7386f9ba2d43785a8fe21a5783c86e962224508a943c1fc3386f3ec43c5a91e3049d)
(br 116
(k 8 18 0x4a8778c933433c489fa2067686391e454778ce11e3c86790322c4287f1b43f4244cd0a54343f9ee19a1b48390d11e758c112e20e224b508516a16a21467095112778779d620a608de18e35c294454cd0ef244f71ea3546690731c828e51e20fe7585c95645841ccd122394790f71ae6084a8e520a2944396a4688a86b91614e608b512e6e8588a519a40c4a8791ce1322c44a98e0ee1fc738ed2146d84a92e3ec2644b96a16229c4a90512e609fe102224428db0911262251720222e7d8c108f1265a8459322843dc8b8ef1ea4a8508b50e512a48a0610a116468fb0f22844a88341c2847d9171326784c8853fcaf1322849116a25c8a83a9ea2343f4e51561728684687f2062aca50913b42344c8ab12e3d4368fd35c244808d71ca305050b53342643bca116225c558a537419c468832bcdf)
(br 74
(k 8 21 0xca103324878fb0ac458f61aa868972123dc324710832bc3648f08f0e270a0e0f741c848a61222747f84e87f1d68690710d3345a89710d2bccb08f0f68087b8af0af32c990d509214c478e5132424f50418e52643dc7b12238429a2a106354878dd1ee3b40c2879f21ee488419321ce7290a18e2444e90f10f13c1ec47a061d65a8418b60de20caf0e13dc22a7092e21e40c2d8af10a3f9e60ed43c8688f0fe3bc4b8418892bc43c5788a9ee468668813fc29c3f8af27423c3d8853743ec5a8912f43745e9320ef1fe4590944c274b144443c488879ca079424758cd22643cc70eb22a1de8795221e18a7393a19a7b87a8728be4245390a5b8579031d61ca798ff20e3648a85790f3e443cf70b711a7d85a8e52e411e5c8dd1e6708798fb1c22d46e8e3424c1)
(br 67
(k 8 17 0x29caf3cc23c8d19e19e388898679ea428468b52641f4468cd0af45ccb1032026081687d91a4151111511a5b8ed0eb0da0d25a9030af19e5484698220a1d48b08b2ac1b43e88325d0706891a2d439ca919e09e33c910cf2e41fcab3dc10a468818fb2dc5a8c10fb1b63ac60a0e126214339620ce5086088396e3548b1070ce2444299e12e182538ab3cd0f0679aa4343547d0c123411a8787d39432c7688d1fc3046c9171ce6e9ae0ea2a48b8550da3743e83e8c52642bc678732345c9de1da3e43e4808e5304264971072d47084b8cd16a304cb1ea20e8684687b96a3043dc85444bd)
(br 123
(k 8 17 0x9d0ed22497202212828ab1922342b83a0cd0751709d10a7f86684c94a2745a8bd0df2347ea1a0cf4343c8648ae0ae5a8469fe25c7109d1a203a8097217a126448b921a17a214a50fd2264b8369321723449d0d42443048d0bd0694349906714e1fc9d0fb1d41fc8515621a2f4b509925c344498ed1923bc1ec65907156358fb0f24483f46710a3050f0ab2e4651070ce1563d86890a10a41cc922a11a2150f1721522e4559fa07f24c5e8cd1da1724b8a721e6087e8c1264224718ab11a4142950d17241cdf0992022e4214d10f64182a4fd0ce1c44c8789153445c9ae3e86f8890f11064e8af10a10a458a715617a4b86591a0fa2344e8bd0ce434993d4244304838d111a878469ce3ec274b91ea12e234388f51722643d86c9ce1e47d9ca404b7)
(br 88
(k 8 20 0x23ccd0792348190907d17245852a1a304182468df0c11f4ab0a516e30437cab1b414a428a72024248383e9124342146d2a40f2539071f6314459010852acfd0fd14e2dc6b8e70a716e39c638d71f42788899e0f26f8869051c23c48d244294dd0b70b73347585b8da172889071821826e92608d39c828f11ba3043c48698e4c840c418d71f67a8e520a1c4244729724341826b9ba11a04c7e87b2dc9d0f11ca2148b85c9ea1ea3290118a0fd43ccd0e73fc2dc3c4851b40a2234879fa334558f10da6f8299052266e92e404df0ce1544b8f318e384318868e242c4c8cb06fa065b8a70fd41c40cd70e10e2678468a743ca10971821b222c4b9be09743ccd0970ae488878b90a63f8688ab2140943e90140cbd)
(br 60
(k 8 22 0x212454f50f54043d4ff1e63ec424531171f6424410ff1f63284286513a888e31092221ae3d5172f41f4628dd20219471a1e1fa404498f13041f4718bd2242f4498a516e2a44ea0e1011dc32a0616e7c8244c51322842f46d152394264488a11ea3e85a93a152468418933f46083ea021fa5c87c89d126454dd09d12640c7d8c120238cb741438c6f9011aa3e42445289d12e8285e912202708b91050fa728528973747f06f15e18a38cff1be1be3fcfd0c543c36849a0e0d24e8838ff1f63ac579ea1262747f0fb20e29c7a91e0da1fc609126d8629070f13d4648284f520e3e8728f3374206508628fd22e4988f404224719221962044b88d107414608e1077374649012dccd)
(br 53
(k 8 17 0x15e0ce428578da0a122d030e615e3f85785e8af24c398ab0fe6f84686b90711a7686d1fa5484590f3ac3645c88927422421452889324234a913a638738711e63ac789012d41be7583790a14a8786b8932d4344a90fe1522d4839126d9428590a29c2948b22e1d46288d13a142688e50a52a43248790514233c5791220e5a85b8d10ea20c789020af24d0133419c3f8868559a2538538ee1e63c4324fd35c5781a98e13a24c388c70fa2e4558a137c91)
(br 102
(k 8 20 0x7b2bc4589d12e1be354838ce1123248f08d0ce8888510720232c6f91120c2a4509fa2025b883811a026083f5172264544589d182489b632c6e9011a21a48889d1b213a8186f9561b63bc6f9520f1224e308193a1261a4673ac2944ea160ef19c538cf15e25ca10ef13a4443d88f1f237c718fd244184468a711232cc143c1a242c89a1e1a2788ff1f238422c8d17a21a528488a532429c5b95211a3bc8a8c921a38c7587587b43c8902316e609ca0b72943d8770fe14a428ff08b2345583f88116a33c4491e10a234af09125c44cc10c721a3bc3bc671ea25c838b7274f3)
(br 109
(k 7 15 0x2142248312e4e8a143c2747306e92e60825d0f24443ca90972d425c538fe0a50fa788608fd1524e8868f12d4d70448ce304df0d11ba3d4508648ea12c4895e21a38c222629121123e8dd1e23045c8b70531ae25cf509d16a7085a8991ae25c608af1dce507d07d1424986d10623c434579321525c8768338fa354878f52242bcbd0eb1be2bc368ff17a374810af29501)
(k 9 19 0x3c48d1323045397a6e91a3ec5c8b5394808ab0c1204094418c11e25085794a15e1ca6084697a11a5a8b90e71e2394a90768ea24c8513c25c428b515209e458961a221a1e240c608fa278278c11b429436a02338215071a23545b8199822e422ca908f0fa0b88943c1945490d17a20425cab14e24c5287d132224d708d0d111a3e45e89e05c345010b50ca6b878a1e224910c703337c3d46d0334340ccef0a543c22c8d033142579e60da102818991be1326c8ab1ae0da2bd1511510f29c4798214a2347886f9de42c629220c5244408b91ba2247f08d0d5182508992a44108a90f41c35cdf054842165110d11ba2e4e507d11a1d4fd0fd17a3747589715e4c86b9070ed1947f91105944c3447f86520c710d51071c44c8653242a4528994041bc3f88187f2944b8ab0892743b9e60ca15c158ab1ce0d442c3f1324884487711625c4e9820b53cc2747109d12e2981c497116658508328e3212394798e26f8538bd1224545a9321721e2508b51561d64c87f3540ca4589d206244234774440ee374a116a107324c50e52e4fd0b91ba274c10cc2e49d2166b8c115e1ae304818e615e274e50fd1fc304eb20221229c839012a423437ca11521824e90131c1ec6588b15235418a339be3050f0e517243c31511192404688809824886c87782b244448a10a14544c84190d2743bc6e8a510615c3f9be798820e23244e8c117a2d45c90108d16a22c8183192e43429d0f2025083d49d0ee2e47290d22a29c809322221061a8c910d1945c922278488331322344984991604a4e9012dd05))))))))))))
(br 83
(br 91
(k 8 16 0x10a0e6214cd0f1192414a90f114643c6d3dc4286d14a324548cd2ec294334eb172488dd0f121e3a4214991ce424648f91527286e84c9d62267c8a91721d6488879120fe2ec428d1202528ce728f11d63f45490f0fe1123fc45cf12166686694a1d61b4528d11ca42c5c9221fe518879ee3c9222a4429031421aa3687908091e1cc891112165291308f1aa294f906f11e27cf10a92e4d303b1020fa838a51da264424b10ed4343b4dd10d3e4434b907b93e6883f9c66082e84ca1e1bc2f88f06d13e1bcd70f70d7196879170d7284850ca0671a6368851d61a2878bb1053346e94a1ca2147b8891021dc6d9ce1ae0f28b86b8b91e2878db0e539c374e907923c264f71fc899b212275a1a6ca221e24c88b8cd324838789523046b86c9ea3fc4446c9052841bc324790c9284528e3182848508d31923b5130f50c61f438c991027c87c89f2e49d)
(br 79
(k 9 23 0x793ccd940c83885122274364ed1073c43c4a91ca2167e88386721634d010429ea404338a913239478a1e20642c2ed071b243c678f31c2344f90f315a395050a91221223ed0f1d2868568e91e6848809031b22447e8f10ce1fc759960eb1e434c7b9b22841e4fd0c51b28187b9071fe354708fb1a6294bb10f142488488a10f22ec40a1221e2f4a908d3c511222478489963ac428ef1ee1ee6a82ec5590b43c9910f2843ace908094a27450a0619610a7195a14242c569e61aa1122651107e14a2743e91e3ccfb093206364b910321e5484089d1fa3ac7487313221420ca9176838728a11c22346e97a0da244688731e215240a1a8a81c87490602114a1d8749068487a8d74441d481156102788848f141c4c87b90f3241c441c3d2ecc108183f9761845482d8bb1b40d122176142218548ad172274728f31b42750709d3fcfd09d19a1a63687f1222a4284bb2061a24448d0891961fc4e911194670798ed1b43887f3051306d13a43c728878b61d63f8850751424883ad150ab1e632c6d09916cd90c91065481ccc72942848286510643c1fcab3042346a8e91ca3ac264ab1c2668508ab1ca3843950f40c13a4049109d1b41e86389d1cc2647f37419c488f7099274fb0c714a3544e8ef15644c418fb0c11e62a50d34c2a4648d91722845e90b2ed17)
(br 120
(k 9 25 0x3443fcbb1b21a2678d70b93b47b8fb105394808304a513a42d030f92062c87f90b20e3dc810a320642c658fb36c40c8290b14a6388190b13a778768f7202204638d11b638477a122060ca2e46e90342c32cc51b258839caf0972e4528f31032446b8838a330442cf70d7274274ef4343d4498f91b23ec2c8369620ce24cc706d40c7783387914a355011ca10a24c629011f6164658d918e3bcf743c1641dcc10913147a87f88d20a1946e8991ea588628d921a388588bb22474a22434468a320e3cc7d98a3246d8839621222c4799071aa808679012944049908d38c404528e31325d83c8519071b4719720f218a668a507918a6e86d21a0f24782f9a614a3d47f0f32bcd90e32746084684690a2046487592211e52899061304394579032750b077085204e109d12e304f70f31d213a608869322066e8428fa0f25c9568b82e45f13210a7e8235171721d25289912419c224e543c4e87d90b0ef08545c490d943cd50a5112264428af176275070839a236c5899608d3143b82f87d264449e60fe1a27e9821b21da274449922e43dcc10e91b6529c613a294344990f221a4487d3e51507d0793f48683c8f721a628ff1aa3943d4868cb1ee2e49d10722a20e5c90d234a9)
(br 121
(k 9 28 0x2ace911a2ad031ce3dc7e8a113211a548699a238c2ac528dd4044042a4d11d236460a0a0921a62f8e3142838828678f5304579011de38d0b0a920e42cc908f1de33c3e9f209741c808cb21635c628ab4244248390b15e2847c9f6206708398a918e0ae1f4c10a11b44886b4341b233d050bd3447087d1c63dc658fb0f21a23d4608bd2542946795a1f22ecdd0ab314358265091c23e507047a121c24a89120a1ad0d43c11a264f71524148584690f3241428085d0d61e4d90c92b41e4950a919e1761ecad216152404d71de3ec2ec338af41ce90a921e3647d8e1176284910833043bc368850e9254f90e70f223d094541ea468a506309e3bcbd0a50521e4810af1ca1e47b93214a47838c7915e3f4950d30952bc828790bd2ec428c12842845287f1022644685d92a6e86387711248a2218e21e5d85d91e12a6e8e710634c0fa8a8fd21e1a64a91a11a428c10eb2a4254af04310d2948a8750751b4609220f23748390d0fa09e3ec838bd254970910d3264468ab3dd170bb0c22848a88318e39c25c579821fc7d83a8298d11de5092212e558578911761fc0cc4a92e13d0f09115e1422448a8ad30427a0a20246a262123948b8d31b244c2545697617655845c6d15a2bc4a8cf3042ac878d71a232c7d8508ab38c850e10e634d0d0ad0ad41c469011562150306d2267790e1c20da2bcc91ca364404a90a945c15e899821ce5e8368610f2224488c13741dc7a88f20e6288388d18a20e5e885344a3)
(br 119
(k 9 20 0xe91cc878409463f5150f241c2c50f1462ec8f10520e44c65089404455090af10234c518bb122888688e11074447d8899f22841ec8aa1e1c25e856a124e81c49d0bd3f4748911765585d8a345c28c1e448a2a1f24e9721d2518bd0da769052c44689d142254fd10a1464c8ad076a2a2ec508eb41c1c44485c8f93f4688ab1328788390f172394519c209d224688ad1621762f4a110511238a220ea3346e8a12124147c8ab1f66784687c8de4441bd0f0fd2e4324f50f9176418ab1ecc707e87a1b43942849113c07a248fe14241c8893a0da2444e8af1cc45c878f9142428708f93342b43ec81101264198f917224466a2a6a81fc8499a13a1fc7589e21e5d85090f19c334508bb1cc2ac2250f21441caf38c244578bb0e62045189d11e2ac5ca1607928c24c67122122578578911623f84886715e28c3c90b11e234eb04940c3e4518eb0e62e49d09d2ac1e4688ad2ecff07308098e8a840946444212408fb2162846695e1f228c5687ea222e49d067132224518ad2450d)
(br 116
(k 9 21 0x1b68a883976192558cb06da0e75a0e454488cb1ae23454a0604c95a8a9ba20e2b5050d520a7d88a88f20a38c678ab42c20c7d8ab3fc31c338d91761e435d150793ac3fd032e43845d839cbb25c204709ba1ca20873a0223441c468e2344419051565e883856a1a2648584a9f6122404b91152ac82a1222a31c3dc7f07f9ce5480f646a0a1e8639060ce6486488915a20c658fb2bc1ec408fb21618a2a50125c3245797615e33c8288d244244ab44c42c5e83d9152b42f44c8893742b44c9560a6224910a939c2a41c5010ce2ed070991222b44a8bd44c1523787f92239c8d4441ac1b5011c21b68386da2a0c941c4310137441cd119e1c6858718d51fe7d88a87f15e28c548579063d8428af192658468952162e4548810ea20ceb0b908a23c3a8ff2442123c8611ee19c429568b810e739023e41e8970f2374374bd0791ba3a82f8af0fe6482f8850ea828498872e425cab0810ea489820db45425c85101156818389013ac19e125152444044a8e521a8483a87297a2ac4c8c92ec1d43b8793041cc3f8d10d13ac1fcc120e8b94a06f3dc608379761764543f05d98e3045f0bb19a4786099e21623c7310511e33c7d9b20bb23c1f9fa1468487d8c11ae45c6d91111e2ec689a619e45c7d9071822ecaf06f11e2445d9011072bc2bc8940ca1)
(br 112
(k 9 20 0x7b9ca768951528784ea2e15a3288ba0e06d93a40c479f641d1110f15a8083d88944c41c4789d08f44c80a2a0af2243c88321e3744b8d92f42745191115e33c2244ea1e41c25d1711317a8a845c971943b8ae0f63dc4c85d8914445190920e3e48a82849d1468983a95a4087589d0ad3944a84c92e3e4274bd0cd44c3f4bb2ac1c407c7b09d1da3385d93221441c8089508f2c45e9fa0e21ec479071522ec41c853d437440464a0e3d4899466388a87913a22a338991b618a1f44e8dd28c274ad2e43e425c1aca13dc3d4cf0ca17669850a0219e6e86e8830f7284d710f3ac274729131ba5582b47a88145c274bd0ad394848f93ec45cb93543dc284a90a94242a47f07f18e2188f10f1523383c8f725c23c879d609a0fe2e9b21ea4547c909274454af0b91fa2b4364992ece30670672741cc4e86d8ce8384b86713a4c8668971b62a48284e8ce6585089d132224af08f11232c889220732064e86709d0f6578912b50d)
(br 124
(k 8 20 0x1ce20e50838a162166887d1120ff23c3e8cf0ff42cf50e71a2628d71074043fcdd10b3ec3ec1f4c112e31c528f70ea39c3f48320235d0d0c13dc76a0e2943f88912a40c62883a023746b8478d70fa3b425d0d182294b10993ec404838952ed0f0410e518a8490d05a1a40b4588990f26683146aa12438868b13d4264a54443341b4438830ea8789d0de1fc39c650c50ea2750507512a2ec639071aa2748f1fe04f13a608fa1327d84e94a8986788993a2944a8869821b2222808c111334439cc528434c3c8fb1422025d905264132878cf11e58a2a206414878fd1fe1124e873a0e1624785d9132641ce368a50ca3fd090a51422750b0872266a887a1a5581bc80a0e304438d713a3fcb9)
(br 132
(k 9 21 0x1d47d8cf1da08f344569ce1622a44488343c1d42248599e3783690d19e224870f70b68b89908b90e15a43c470d50cc33c6f0b93ec4c82a16208134c5289240411c37a1e1622e4438893ec7186a8a520c4445b0ad1fa3a85215a3046a8c508f1223045687a92a1da449a61a2314569011ce4183b4c11bc38c990f4e73b44720e1648686f21623c528c50478922bc2b4750fe11339c7b8be698479c61ee4c84e8ff15e7d8898870d91a2358b133c650950520f445c651822c4304409ea0da0f5010a333c5c92e1ea3ec6288711e26432c588991ce254528ad4047908720e2543a84a8a5172478838cb14c23c8895e12e2e46708128c38c9908313223cad0209ea609921ea2a45c89d18a2265683a8e5106528454d12062c4549121ca4ca0a10a45c7f86521a294324ad0ba14a6286493a2542144388941c254568851626686493211e22442a0a5584e8a90aa182698c5202182768838f518e7e9112161ce7d8404638bb23ce30fb1fa314af0e71c643cf70af17210c4485f36ca1)
(br 128
(k 8 17 0x4b8a30eb1c6048638e20e2678fa57932224568c51aa18e488ce18e1c5030911461844b8af06d2a4234bb3fc1e44c8490eb1c4309030b21a6448bb23c991aa718d52847285197a1925683ec678dd28cb10a312e2544c8ff34428c28cad224162518992443aca90f42c4454d1192224488a917a1426a8ae132284448bd1925586a82b8f219cb905c8ce18e4b833952152324af04891e698ed0490aa3b4568a911251a1a43c678971ba4c8eb20621a4487e8972a44a846879244354389420da2344a8ff1d640c8f0672e425c758b919e224488678aa2546e8a128c1465797a6c88385ea221ca568728ce3ac41c5695e364a5)
(br 136
(k 9 19 0x2263fc7e8f71ce1a48d1763f44e8c119e7a8628bd25c32425cf51b68384e8f53ec41c588c11323d4dd0991523047aa1a1ce3d4758792ac5f1221a617644ce71f64343d4234f715e648558bd19e4347d8d512c758728d31d62c84a9ba1a23245489936c394758ce1f64343b922248149050de21a6484e90736c39c790f51ce4687a9aa1325587390d1fa354728f511e6983c8c91ea7d886838a0a234688ab3ac2b45189311e2544e85290d244608528f26e8164c918a2547b83c89d244688bb364cd0758c51ce3dcd12061523547ba0e1a24a88395a1120ae608b11527a86c9f610a2c454899112156468fb35c454588d10ae254224d914a20a5e87a88d2ecdd43c1a41e43d48d43c264970cf2b42341b48f19a41c6f05888943c379153744150d08791e35ce70d91627d84c86329419c3c8992ace3048a2a33c5d90b1c635c5491320a0bd2242689d18a34cf70bb18a274589ea1ae20e389b608114a6e8db40ca1)
(k 9 24 0x5c8ad22641c2e4a31521ea5e85c905314668cb0fd1ba4c85c8dd22a6a85c9da172488628f51da2a47196215a264449ca0e33f48915242c4a90318e34c2acd51622e4408e33d42f4d70833ac3d21e194898cb1c633c859031da20c7e8971561c4e503d3740f47a8dd4140f515105294c106e9823fc7d8ed1d639c718db18a2645ca1a4545d9ba1fa7d8a512a2b45c8c50dd32c699130dd0c539d0d066a1a7b87b88b9f66a87b8fb41420a7b8dd1ce6b88a8893941c4588750a9414478609422e4f5066a0641c898cb0c71622843b9ea1623050d1ca254ed07118218c3f8a938c28423ced0f73d4658e50ed40c2b5052acc90c108f1422648b8c519e35c718eb15637515093394156769ce1767f82bccb072976568569ee39c60a0a1ce324448991ee2a45ca1a18243c224549461827f89d10a1824783599633c408608792ac2ecb90a9192868a53d441c2d8831a625c6b83550732434d1305f2e444d0508d1221fd0f0b938c20cff0768f22e4ab0f71ea2a471a1a7e9a221a21a2ac698bb21e45c7d9aa17632c3148f1ce8a90310a22623c8191710a7a8dd0d5394274508910ff2c4438951173dc1c4298671968983d9b67e81562c4dd1c67e8729ee32c990559fe3ac588e30bd3dc678d50f51fa3dd1721a608508c11fa134304dd0b219438844cc1224868c54144147687b0d62c47d91310517a3b4fd1aa36c629721fa1fe8a8f50911152343ec950aa45d0d0f52e43fc8b8f71f6454234e744c2ecbd28cd9))))))))))))
(br 91
(br 113
(k 8 18 0xa91dc37883244254b51fe1521ec8d0b524c3048f04490a3f8468950f23fc4484796a1822545a8eb2441f4a92bc4144982e4829222a4870c63843ac7092a15e4795a07e1dc4487f11a18e4883c9e6254a508d1223ec608b916a3cc6d86315216a234953dc07920c7d95a1d652a2e0f60c645c3e8933e4468a51623b42443e8ff23c23cf30ad0fa23447a0a0fe24c6a88f2bc9d0648e714a3f85f1ba0fe2e5052222c41fc871c23bc2146083f8ce3b84995a0e62ec8f2642a43c4850f12bc42c5689914a3c85c93a1d66c87990b1c23dc828951ae3ec9111111e20c4aa120de3ecbb07d4049f05ca221c44c8510670993944f9e21764885d8db1da1e47b8769062e4c10f90b53046f8d91fa3a48496217623cd50b1176244788c121c23c418b10cb1f62c4890fa1c4f30609171624a88f14a2a44c88940445c7f87f9323543fc8f15e3f4439a216a23c4f8af38497)
(br 71
(k 9 24 0x708c7216162384e517215e688398913e41da5789d116788768499e242c5a87f34c3fa162bc4b8b51723e4648f11c23344c90d112245090fb18a18a728899da41c7f8689e60da274509de122274f11325d82883b50b1f63c8891221127c85a9260f25d83c8f916a5887f8f120439c7d8409fe41c194931766486487911245c3e9e6265150c715e2b44ca022261267d8898e12ec6d8788e2176244892120ba5c90b1321120ca8a8a512e58825ce50f22bc5da02878628628ef324284569761a62449d1ea212858508e13b42843ca0213a2148a89112e5c8990cb3e44547f3ac3e46887c8d22443448910b25c4447a8f1284808448f21261ae8589d202848448b10a22d43c9968185088a89d1766b90d1f61766e81fcd71e444839c7f932234528ed3441c4b91172c47c9821ae0b235ca51124347a89909d2c435c1b4f53043d50110b1761b47a8932842643cc8094a2c44b8af20e688818ed1f23ac8b8930af42c799966c8176578a10a142c13cb11ea3b42ec76882916818818358f222c73a02068284588cd18a3ac0d364e9)
(br 65
(k 9 20 0xaf364858b11051fe5a8399a61627a8578b118a7c87d8d31de2d4930af1a62446f9da15e1e469a0e1fe3cc7a8dd1ce3ec778ed1b637cc70fb1ba3e437c730dd1f2638810df3fc3bc7f8d911242c8399a5d8068671be25c83a0215a2d44a8a91221b225c458912042ec8091a18e769fa448931422544882f92e434284498951da3fcaf097132458384af1ea39c459020ba3bc7d82e98e4049f04ca224048d0548c66a8459721de6fa2a0ef4542a5071073fc31cb113241441c5a8ae22a20a5a8850ec2144a9f21fe41c858d515a3982b8ef07342c838d51be52a120993d48087d1f23ec1f44686d2e427ca10d13b4c10b5132214498e71152b45c8d71be1a23cca90d71be4884c9de0da4685c9827287d8688d9294194950c71ec294d71fe0f23fc448d74544545295a15a264dd0bb1ba24c588891f632c970d73041fe3e90d20e152358d72e50f1150b525c214b91f21962344589741c608548c116a27d130d13bc2b44f8db0de3cc5d8912023bca10ad0f63e4828b9314f7)
(br 59
(k 9 27 0x778e71f66387d1ae45c3980f4c7285151070a2568270ef1aa368568a117c42c7d8f52042d4cb0a906b284569e20f33c46c903314284818910da22c848954342bc5189f3fc24c848af1462c46c88b10b1b24f90d37440c7a90122e3cc658ef0ef1e645c7308b1967f8898dd1ce34cf10853ec2c4709021963ecd50a316a839121462ec1fc1fc819e23b43d2161e22646d0ed1ba428468a12441e4d90f12a4374b52941da688489623142c4871260af29458907126448528c726435ca90d32543ecb53e42bc314790f915e6587d94242c3ed0d0a53a47785688921a38424c4c8853ec294cb0cb244670cb39c224819ea0f22942d8e741c2bc7d8b51ce4a845ca512a264648ef2162a48b0ff0953ec83a121426988390b16a414698fb0ef2846f3ac3b436c18ced224848b11c22128884248520628c48907324384648b514234c6f95208b1645d84b2028b8519b21463ac48a0a152254529f22067a8f61ae2ec808f50fa254768529423e4c10d71b244c7f90b0d624c28cc502b9fa0da1785f1fe588608dd1fa44c9f0e71d63f46f0549e2364cb06d41cb9)
(br 101
(k 8 19 0x1ec3f8870e127c458f70e1112284a90c92444246c9172740fe3591a6289d2161e4439151ce3347b8ff24c9d18a364448af12218a4b83595213a5c822c0d11a0b48b8e112618cad0eb1522744b8b5285112248b8a11ee2d4284af05a8a10344895a1b23843a9522122243e93a15e2b4ff09742c3c46e84712e2d47d8e124cd507090a4c864844a222b4508b92c43cc8b8af0c513a3586c8a927c3547b12e5284c89f11a21422ca50fa2e424c7310321c2e47f0a114a3d8759ba8283949d1d627c5790b1122021f50306d942224973b41ee3e86b1123bc7f8448b12bcf90549aa344408f521a1ea5c8fd1153844c8709da2945884988712e7484f8af3e495)
(br 53
(k 8 19 0x22c6285190a14a578fa2e47b8c52745487a8e715e4c8578852b439c7a92a11222c518eb14a3785790e1162bc5493e1a237c7392617618e7b8a910a8886885489f22c468a30e72243e8528950fa2b4f50af21c3d4569268384589d1ce1163d4468fe12a8887a93e11642c588289524984691121cd705b0fa2e4588e114a1bc739420fa2242bc9f0eb24c3148b1071c445d0b09944422c738c92542bc8707315e509de126444508f51ae2e46f8e709d1be39c5ca261122e44aa1e1427b8e50a10de28c278671ce778f60f21e2528af1622b42b46f0f62e42bca10c512a27c768b10fe5181e44087d28c9909921cfb)
(k 9 20 0x4489d0a61ce12e7a90b22a374a111122e414858a13a417c508fa1ce3a4951151ee19cb90b906e9263e86e90d10e1263e8be1263fc5790f0a6688688e21ce344950b912a8082f89f09d14c5787e972344a10a112622c368f90c91424a8398931462c8508e23445c9ea8382f8b108e28c57817c9d15e5085d90b16a2049f08122c091354f70fa17c4984b8a119c838af13a22d1306d29428c993141aa4f88b1ce24c898c913222a298e11071423947a86313238442853444588298a93b4034a52b40ce24c4b87b2247b90521613e1642f8e50893fc3e8db11743422481314182449011ee414858ca1462644b9720c615e518578f624ca10a30a31bc424530f51fc8890f2542444c89507627c378b92b443c578ad0d32542f90e7d8628498a316236c3d9121fe3882984e9da828324a917624c7395a11a1bc648dd42c2246285295a15a4c8e110e45cd110d1f6122628871323a4314d14443ec7a88d1ce1ec6484587b31c4e92a08615c318670be0ec3dc548fb0763d90507b08c1b45485e13a2a4930f13841cc6f284ef244608791f21264c88296216227cff09f152648498b93540fa498f53843fc5d8933b428c459e61b22e4799011fe22c3f8e211a6883887f11617c4fa1605b0869c26c85f1f440c4d09d3d42990b1a28b87688b0ed24c6a8871c21167a89f2b424c4f8651522651106c8f6264889011111764088890e42c4f8698fb1222e4839260f63246f284444508bb1fa34c7c8f50d33ec1f23d87f222738b5254d7)))))))
(br 79
(br 119
(k 8 19 0x2e43a49110534424478a122067e87f9022127aa12334788fd20e37c698f31027c85e9c219642c2d5034042d4808910e23c4244b91093e45e87d9c23cd0d0a50c22e45490d0a916a8085c84c97a4885c8a33c50f0db0c22a48585a88915a78845881a025c8fb0789f216a384d52041fa4a88924415c5c8fb17a3846e8670e321c5283e88e1bcd14542bc2650f0852b47188b12217a1ee4888720e5c85794a37d110f10f11ac38d090bd3e42bd110cd1c61985f05b43c344578a90be2b48b05f3ed130d10ca3ec264d3202204324329220832bc6b0ad0693243ac8322c454448cf17a2d8878a523433c384eb2d428c458b52e43ec2f49116a3845c8e31026e86487494a23c46a168b8628c906f23c384b51a61d623c839fe2a43e8d11073c45284888d1e22d4529ba5d84c8e51e21022546490a1324687910f2442bc818952d42447c8892f41e23c8f71165c87287f344ab)
(br 131
(k 9 24 0x106319c64348f14a74847a021ac284771ea858748e31f63d47d0e91da404879091e22d4ad1121d64a837c6da1638c568562020bd38d0b11223c7a8aa14215a2044c88342c4a8891b2324dd0b50aa2f46c97215e2ec19cad1722f4324850b93043c45c9b21ba2e4648ad2d471071071284448951722941f44722e4447c85517a8186088188121a2f4b50c118c6c8a335c42c668c121240c6c8eb08e18c879960b9182498cf19a036144810c91644a87f97614640c6097a1160aa788c113a8686d8b920a2f47996a222434274810591e46486b12a2eceb0b519240450899172146788bb42c2744588515e1ba5d8b920230481a2e4686485c976172558a31b23344e8508dd1fe2645c96a0b26086390322e568808a11b23041bcb92542644a883206364388c1172869fa0d635c3d4830e221a7187e86f17a5c85e8849063243790f1ae5684284f0931927e91516a2f4a10ad1ae2e50b2a41fa5d8468893c42ec5519a07e4e84e9961ba4282ec8b3645084c8c92061f4b506b0be1bc658b92a42a4878b52b444486895142414768898889025495e0b62ec51861152424a505d946454bd314414444ab18221a568fb0a945c28cdd17a14224c5e96a142304558b5324e1)
(br 107
(k 9 26 0x424374b514221621a5aa021427888088b142818609ee2850b1c23146e90d1a64242845ca06142214b50c12163b4bd0b52b42165a8ad37d050d903648321a22456a0a608e10ad3c4848811963b4f3105116404ff0ad1be434e3074a0a364768e119236c728dd2023fc7890d1462a4f50e51a63646f8f121228c5490d3e42d45690b1427d8284c1212434518a915a7e85488497a0a13dcc10f717a4b84594617a374529e61166f8529fe2127c852a063ed110d30831426087b8a90fe234b90a12d47f8f31c61162848895a122304bd1f68a8428068852f46f8a31e619e568518910c22a4a50f72023cc7e8d30fe608fb04e9824785e96a898528528ca3f43ccad1ea4242d8dd0dd2e422c3297a1c61967c95215218e5c8bd1fa4187a8c11e63747e91a0fd22c3d4c128434c508c12122e45e8a940c274569f608b2848990d1925aa2e0854445a8fd0834542d428ca94343e4428f53942a437c698ad1b42f49d16a8b8428d321a45c3ec9d0cb2a4488b544cab)
(br 113
(k 8 17 0x41a2e43c3a40acfd1171be8a9f245c7e8d14444146f09931cb90a918e45c4288f22a898f31f619e13a8791310f12e548389be3a4af06fa260ce37cb906745ca10668d50c623d172220ee7b8ed09144c22cb908511e3f4899ca13a689561fa384254c520217c3887714222e548388992e4bb06a90a45c478669322bc5d88b88e0aa1e4c71e61d63b8e90a11e6056379ee5e8438f708d4147690108e1e23b45c8ce20a2e4fd1c211621d130c707f3dc43a220fb1cc54a1a0eb324398fb45cad02b08b37c428658d52343f90b1d20a137d171173cc22c858c52b4a5)
(br 71
(k 8 20 0x868f908b32c7d88190e1dc3ecf516a1da2226e9050fb2b4758b90eb32c1ac558bb1963b4c5032cf13745c8eb42d0f043a1e294888773cc28ce91b2518cb1fa2ac6686c96a3ac788bb0b53ec11c2b8bb44c2143385a8ea3b87586708e8a828867126819fe11315c238671a23a4438f522a3ec7587736c3741bcb91d232c608f92061d255860a021722acf537c1ba659011a23d4748338a13ec2acf90b921a1a6788e91c23ac808fb42c2b45a9e615640c608eb37c28c5d8b544ccf0fd1f60e524c338d520a6e85e8e93e437c6990b1f686874a021d2374f51a21a2798848d11d2404ad0ad1722eceb31c30423832d0f1462743e48b176628808cb15432c8d0878ab09d1226e98a2d5030c516a6783d4550b5234fb0c709118e43c6b1b210c2b8cf1fa318728df1762d4558c142c1822748d3ad17)
(br 65
(k 8 19 0xff10d264ab1aa214858713746d84c9721ba6f8629fa30422c22cb514a394578639ee304e90ff10914a798db1ee3ac768fd2b4334428c112e182748a93443cc4c90b1823dc5c8c70ab3fc254eb1b61726f8fd1ba7a82c8c70de374858eb1fe3cc6fa023c40e21fe3b47895a43c0d0f31ca4c82d9aa0d13cc5690a1167e8164d130422cdf08b0b622e5a9ba0c24446a8bd2e5130639e6444858f10eb3fc1f8cf0c145c304508f11ca568699ee15a8783a9fa1fa304d509518a8a86085096a4c9f60cf1943b917115214748ed0c11525e87a8851d2578df07e8a91e2454571be11c3b8de1422ac569ba1172bc5e8ab3fccb)
(br 125
(k 7 12 0xf931471354828ea17a0e2628be1562944b99617a1768b8b23151717a3043dc9916a3b8315170bd444388ca1762ac5a8cf17a3e8658b52221c45e89909930495264752ec879111923545583fcbb1822bc628be1e632c819152946d91219e43c5e8f30671e65a8488cb45ca10a107514a578e513a30411c76a1e2f4ad)
(k 9 23 0xa91d62ec348518ad2ac0da6e8e23843cca10a11764c8264dd112284798b90b53dc6b0d51113348a8a30d607934c5c9ee68855850a0a43c2bcdd1a6298509171ea0e1224dd0e13e42ac650dd1a238867867889234284e10a134c8585d8fa2f8508338a317c2ac651b6112284d50ab26436c7d1fa37cc52444583f9ee42c4686f8fa22e5087b8e24041463cc7f8cf314890a93446d82f90e0f32846f98e358609110a135414c2321e3b443ca309d1822f92a0d63847e8e51e23b422e3388717cad0c51ba3d47c8459a22541f4354609a22b48b8c517c2f06b0878d6448ad08b11a2043e8c115a2f85690e0be388568c11fa5085186b2540c42b4a91822d5010b50be6e85088b37c3b10f1162bc4383690318243c5f0fd1be3e9010c13444a83447d12a2044388914c4709317a354788db1be3d47c8a12e5130d31e61aa142808b93dc2e503103374758db11315a5781ad130b211c748c53fc44c2c8899e63a4608d91d64250d0a121a2a48885c8571fe435130ea3e4759be1e61aa3a4d11322b4388e10ad304304799422ac5c8b52f42e45088515a788ee06515c3a4790ab1dc3048d1420ee6483b91121e78842a0a2163ac2e4f50cf344808e92262066e8c90a13c4798db25c1b65c8ff1522ac670b917a3ac870a3152182678d90ad0d68794a06f1ea8788783b8fe6e84321a0f24887a90a206848889e60432544288714a858438a54542b5131d2578488431fe4148190b10d4244446f10a3744142e84745419c4b87543c1dc4ba2614244438863077234a537c3cc6e8ab0dd156174408b917a12e52a060fa6486e8ab20a1166486294a6f83a89110a23479a1e1ea2f4548e10a93242f4dd3ac2e4578469fa2acff0e91f244c7e90b0eb43ca145ccb))))))))
(br 75
(br 92
(k 8 20 0xba1a22f4548c735c1750d11305cf71163d4548c722e4548190d0ba8786b8f70ba41822d0d1ea424e50332ec3dc41cbb1223943d4838fb304658f21ea32486872836234288848fd3543ec7b8fd2ac20cbd05122e7c8869c24a87d88317a3d47b8868bd35c3d47d8d112a324729c61f6768368c70ed2345ea26438788e522a3d4768f71fa0fe8984897a5182f8a515221c40cab10d26424cbd0f51c6679d20d11c6225151ea43483863a160be284678ee0fd3b4748e52f417a418912a5050fd1ce34c6c8cf03ba126f8479071322986f88f35c424e308719e1ce5e88f3a440c838eb22e43c6b94620cb1)
(br 113
(k 8 19 0x11a45444473982226265091f622239484884a2e374a50a91d2264508f31ee3ec85911414304548798a54549d07f9170c945487850a0a54a1a0a11ce768dd0dd3f428448a1a5886d8f10ff3a47b86290d2027c8749e61ee668b10833841a4952d4226478c90de0fa768712220ed3a43c8b12241ee414888793e43fd171ca2c4772ac589fa608e11167c86d1b63dc354ff10112a3050710d394828a910d34408722ce521a34454a260951e4448a943c2a4434730950ee80a1221a1b6378d11523e4558a5444af09d15e1e63888b9c20ee608911322c443cb50c52842345a92a1fcbb)
(br 107
(k 8 19 0x368531ba4780b03a0a644c7d216388591fe1f4738fd3142f85887d1944547c90128417a3e4650fa354950638f914c5e8ff20c20c479e60f32ac588709823f48483f85f1be518e921a2a4770950ee2a4434ab1428888a8c117a152849010db2642c45e93a1828886d9463ec254314a11625d83a8bd1623947b8fb2acf502f88b3fc888508b11012d4284f70f72ad050ab3ec2acf910143c2f4f32242f4434a90f943c6e8f10f7284808368bd4142f511086982518fb0a91022f48896a1621d25a9761122f4588a90e2254ab41c454254b1176414254468bb4442a434cb12844445187a9426088a90f2223b42390d1ee284a50771132244a87d2f4d1)
(br 101
(k 9 22 0x1c239c6d1162a46e89317a8288282f0ca728739d2083414728c905e14ced0ed0bd41c89068a1a384769e220a7a88787f1527c8578a91422d5010e70bd3b43f8c52061c4404891f28485a88297a3e4449e60ca2bc838a91d215e868278a621e7a90305320e5ea1615e4242ad0d15228c770491a21a2434710a920c478869010ec1ce4ea1e21e2bce51072242a4558be1a221a41ca91f6254449421013948390922c28422c8312a2247d8912f41dc578891167c87b8b513a2948381b95228d03083142344448c520e3a4db0ab3d5110a50d11f4344a10be2541f44a8a62ac206558a91dc2ac7c8a117a4484a87d2742bc1b42f0ee2848f44c2a48783b95628c21e548ab17c5a85e9161527c84890f294344548690de3e4529428a8344590be404838a911a3142945e8f914641468901142328414932023e8549151c23e4274439a24a87b9011b2314299921f23448f0af0b637c528ee16a2bc5491211a11a2f8e51923ec6895620e1944188f1424042342f0ee32484a161be2747d8cf11e234384408c10f6578993d517)
(br 80
(k 7 16 0x11e0f28385f1060f941d1308f2261324187717628c548588bb17cf51151ea6a86982f9460ee2bc879fa20c838478bd15e31843cbd384549a206f9ea899071aa36c6790b21a6084c8a321a16218c648d31c21628b91e1621dcfd10635444c838a93050137c6d8629da28c2f4e110744c828f510722e3185d9071c43e4519a642c44cfd0a320a6a883913304dd087a22414788f922a4345790116a28cfb)
(k 9 22 0xf92223848983b9122f4828fd0788ee16a4491e1122547d05d92a2245304799e11e7f8df1ce11c3e8531941dcf708f22620c5287717c254448991062d4529f611e1622bc951322a47887d14a0e25a85ea0a83841c898738852c42c49d10f2ec41c8695e4a9051e23ecf507d22e22e1f45f07111c44c950f90ab17c7d9120db44c7d87d8ca1f67a8d508e1d84485f0fa19c19c710b114c17d010952ec2244a9f6838578bd162294648e91ce434708ed0bd14a2d4549091ca3244c8f542c0de838cf3e424c70a221ca2d4519f63b82ecbd15e2942bcb116a224831131da20e788428e73e4176838b117a74851a1a13a2bc17cab3f421e838650ee20d110a31567a81d4b14048f314294578e10951828787522e2c45d90541c628850ce4445f09d1567d87c8b21f61c24a8ca0fa12a838a505f3ec3f5110b2194828a61522ec7d8b11c42747d8af1522c42f47f8bb1ee36c7d8558af274808a91462f9122262f45190d19219e5d852a2a15e4c84a8e518a33c44cc90cf19c828818ea12a5d956146548ee0e72c4578d51c214a888f30fb3f4294c11071d244ca920c2ac7f8798a345c4e8bb0c92c42ec710bb20c41c8b95e18212a5d98e16215e52a0217a2ac579ce479a20898ed13a298528a31562f8fa1620a641c7097a3e4950531072542f98a20a328294558bd254fb0b10e92f4518e11f620e5a8af2242bc2bcbd1924345584a96215685855a0a0a3254449f622642c8b90d2947710918a22e22e5590a16a6c8829aa20e5e8af0bd15e2ac8b84496a5d8134ab3d48f03895e3a4708429e24243ecf91133f48088a90d2d4828bb20cdd))))))
(br 73
(br 138
(k 9 21 0x5789910f28c5284195213a2a4ed0872d42942a469102314468d51325084587494228c43cdb132304b10ed1be07e264a115e21cc90b517628c4e8a91fe2c4438e339c2844c90f0ef37c6b8cb08f2c413a7794611e1dc418a1304529f22943f0da14431c9d0513bc23c2d0ef13a4c8289ce12a3f85a9be1623b44a8a11823f4518bb21c10e0b44c9626e8549fe13a2846288396a2a4cf0511da06c3f8dd1de1bc8d1c6888a11f238c4e90d294578a90c12d42a45a8d21824087c8a11ae0b43684795e5885085a9f27e8528609622a47e8589de204718489322eccd0a520e28c7e8c1234284dd06d0ff3347e89d1f63046e8bb14638c23ca50770fe46a2218a23c23ccb1a235c35c7b8df254719070992842846f90615e23c3f94a64a2e0d1162334808fa22e3f454942202778508a91642983e8d638c2c46d8a90b21623e98a087284cb0a11761a2588590a540443c7d23c2845790607321e15cb10d12bc40ca91c6354890b11466ea0a0ba2843e86b0cb1c65a8359f63941e50f065a0a2d47e8fb0a23985d8b10fe6e8178b10d5224609071a2698688488d72846e8509062d46d1052224697a0519163e88514a2d45083f92a1f23bc7288b1c62549d09d116628509521823a444a1a10a304338e91de1bc4791a2f4b9)
(br 134
(k 8 21 0x222324818e90e33c48595a1924a8569110ff274810ad23428c8791222228c911011225286286489d254478770a52242244794611a3c4ad1c25d843cbb1ee294838c70a518e889423d88b1960c5284ed1a640c5d8839d61427d8990f924421c1a87b1d66d87c88f10e7385689511223c2348319a888769012941bc2bc638da244758a542cb50a11963fc21cad1131dc4a8d708795a285071d6222414a511116a43c82912548912644e8a312a284324a91ea15a46854a0a102578669f2086244578592942a45a98e1523e43e4b54242a44a8a118a708849c613a6ea2e1d232c478e31ba44421ca10d31523b87a91211e444ad304224879070b5284518a915a35c335050ad18a35c828a516a334d30651c64e8489061fa2d46f91a04a6e97a20a44c4a8b51ba304294e9132244244639421ea4e88595a2f4b9)
(br 132
(k 8 19 0x4a95e4c8a31522c44e8589a22842d4ad0951aa5284a8a508f2d50f0cb1421a6688ad1ae5e86a8bd1c24447c98a1762b42bcbd1b215e2b49907c8ea5081d901116164a53742b434c879621e46e8f11ce3642b4bb04491e5a8a93942742743694a1aa578579f213a5184e96219e354589112b4f503297a2a413430467a02314b505096a2a46e93a1072d4bb068a161064a8ff2bc2f4ad3f432c7886b0ee15a4787890f1ce404569061622b4e90839d22b4b50af15a6e8548af15a2c47091215a19e5a88f1ba0ce3a8a5284ed0a11f244c134a51da3f45785297a18a678769460cb33c3f4eb2a438c6293a1766e8758859ba33c5791313a23c5095a8284c86397a176478cf1521765287f962284134b5054a0a374858b52b423c3f8c50a315a828dd274b9)
(br 136
(k 8 18 0x518519ba08d254c10952c45487896a1ba2d46515a3dc2d45d8bd15a6a8608b51d2529625a932274568439461ce2884e99e11a1fcc109d384264438cf1c239cbb0b115a2244889d2f42244e8c12a4e50718c51626e97243c5e9621442f49d1c214a508688a12a4214ad0a516a5c8d503f0b521c288851c22f4c50a913a44c5c8b50852b4cf0770fe469da19a0b51766698a34c708f745c2b44c85694615a588790ca132132519ba15a3045d06d1173745694a182174b90cd1527688b8e12340fe418fb18a31c35895274f50328d12f412a328771a2518dd1c61a2608f506897a4e84e84c9fe3046495a196404899527e85c8899520da2144e8b92c44c87b8e310e404a106f2b42c4568e715231c1551320e37c2c45490a38871901152274568b90dd15a3344687f08d170a91122e44c85d15c2ec4e8eb2263748b06e9161b42ec778f10da3788f1a25286e8a51ee2745c9072f505)
(k 9 24 0xff0a50f7334f12161d2146478a11122e4569da1da8386297a1a23c50b41c4a88918a16a345131421526b8899b21a2708ef17238c7d9aa0b91e27f85c87f8da11e7d8e91c630475a1639c819ca2163ec6f8e319e15e838588569073b4719de39c3c4e50e945c7f9ba0bb294588690ea35c408ff0dd2642e4d519214a2c4858c11522b45c89945c2e4589c2216769ea32c20c6b8859ba1ac478fb0ed41c7184c876946778bd1ca32d0f10f1463042bc910ef2045a8d70af2244c8699131f62d4950bd16a3d49d0c11ea2d458a2e1323bc769170ea528a11727c844c648b51ba858859022164689919e40c264ff1ce1de508578a911e2744085d8f52347f89945c2a50f0e11d243cbd0579762447286113a2845690f3042f45a8c53e43048391321e2a4509b20830fa578ad21e284ed3f43fc578ad0ff2343fc8110f33c2a4a516a14a7a87f8b139c3fc568e3264284284bd16a7c85e9fa17a3ec5a8ad3542b46a9921de3d4758c51ca354718fb14a17a7c8dd1ae8583e4af1aa708518ad15e2c45e8a51427686e8f519a2f5174042c4808c510b294748ad19614627447a26226718898ad162226748d11b428c7e8df15e2b47b0fb20e294a10fb3dc2c4890a315a2a4cf0ef1422b4748e3196758458509462b45886395215a72a1e06d2c4f90c711e274344ad1fe38c6a9ba1762bc4e87a95a3442b4a910a23c2a4c707b122508e9101216364b10ff32c404dd0b123471a2e152344588e91f2334bd10310b3946387695238c7c8bd2e505)))))
(br 71
(br 138
(k 9 20 0x1461de578bd06529422cb141ce72c45e89113a3c42c45293268844caf1762f42989a14a28c590628520f2324379a22d42c92a1a2122578bb17a2d45891321e7d82446893a264e30cd1c632c8385da2629445cbd11335420cc11f65085e8af22636c608bb16a28c3e4688e11f6589120993442f44ca121ca3c4c522611a1fcc9182192344e32b412256856909284818509763e4708d908b0d32746c97a0c92744a8ad14a5a8658789162b42b49d16a3ec274d72c42244c90914634cc143420c5086094a21628c508e144c2845292a142142788d11c240c7c8af0459424a962192304424648993c4ad3d42344a8891a619e254a3095244508579f61d63bc6f8911a6528818b142c2c4508af1c61fcb50952ec16a898c71aa45c758af1c635c4690b20e3bc5895a7487a8a50a541428d131d22644184c9760d1264910868d11d26388722e35cb109914645c4586743c28c1fc850d12f4ad0852d417a6f8cf1ae2043a4bb284b906f982067264608eb0c25c8e31a241c1e44584c98a3246088d2b411a308891c2518818a11465d83f8f921e2f44c8a1122578328e71423242a82f0d62244694a1221f2668bb0fd28c6486295e0a2608e12c501)
(br 134
(k 9 26 0x1322ac2e4912063644a85297a1091ba5e9460da28c81942122206898e32b418e254a11b22f45197620618e184a31221032848b2c4508f909a414368e70c63fc859110a134c451113941ce2ec4522c4a83accf0653bc698589074446b8e51be3fc3f46f8a3162738561c6284fb088916424c715a1da42c628b115a818518699162ecbd0fb1a66c96a1964444442b1c23ec2841f98e3fc6f85da0e1fe348639b21065e85aa060d2364d710b10940cad2742d45e88193a2941ecad0bd28c16a3f4c51da17a4e8c728431430830a02558d90639422f4bb0cb1da21c22ca11762e4809628782948b156284568489463f41c63d8651fe5a8348a12162549d1b21221424585096a41cb10588e31fc3d4fd16a42c2342a942364c704e9be28cbd45c2d443c6387d8ee35c950d115a5283b96212a36c568b11ca3282a8911f21f4848ed1724386b8b1103294568a10ee31d0506c8da31c6f9ea21e28c589d60914142846c9b628c184b145cc1)
(br 136
(k 9 20 0x529a23245e8608429562bcdd0dd2442ac990af2ec374194ed1b235c5d96a17a2145287116a4e8559c60ab1ce324d12c42d4578669562ec4e86b9621463944e8bb3442bce32542ac164b11768285888519e0ab215070cf1545a8528ed1042f4588cf19a3ec6506718218e579c61c62ed050ed10a2948289d344a11071c62f42f4a505aa2676872962142374588d91b62ed052242444a8a50912647e877a2e1fa5e83b88920e38cab0cf0c2224529462c5010f11461463388b14a274324af08920e5d8588c92d41a49105f0b5176159320ab1a4708db17617d030db19a2945d81595e20a5a8558be38cd90f91462ac5286915e2eced3142845a8e51220ce528509622ec5e8950a50fe5581544195e12a559091762f4529be7483a4a509543c2f4609422127e87790b2ac2c43f8cd2643b43bcbd1b63c4a33d43f44e82587f15639c4a9be10a638e909d3ac214bb0bd244154c10770c53d4f10a32942247696a414b9)
(br 132
(k 8 20 0x5e8bb0fb2b4508cb07f1d2344448c128c2b43644496a2546095606f41c9d0508ef2ec990950838ea5185e95e80820c568ed16a404bd1ca3bc6a9072942b4f505e95627432ca31ae0c941cb51ea2b42ec5e8b53ec2ec858bd1121746e93207528cc10bd1ca52a1e1acef1ea35c268890dd33c8383fa020ef0746307f3642a8fd13a1de5a8c910721e2acbb0b514271a2e1923b4374bd0ed1125588596a18e4c851a0e1da4e8518bd0da1fc4e8ed33c3948b9c630412a238891c22d4379761c62f4f50a136d130bd1b641c448c71a245c678bb0bd274b9)
(br 130
(k 7 14 0x20e3b46d1ca3e46ca1e14a36c688d945c3f88b99e38c3ec7f86f1b23b4838992ec41c3650f22e19e5d96206d314768e30fe3044e86099e265130bb2e42c4578cb11a2246c8568af1763650f0af3042ec991721e228c5d94214652a0255972518cb0ad2146c8c10a32842ac91096096578db0b91ba4e86d8af26431c458dd1de2e4728d12950b)
(k 9 23 0x1ca2bc2bc639d235c8b86784295a334798e916a17a8b9f62161566aa0e09512c4086f40c234578bd1aa7f8ab3a4528a11d638c328818a13cc3bd070e142c568890893645886e9821ae324678e71e63fc839a22e4ed1131421c41aa859c2264738ff1b22c45c8c119645c72a1e15e14a81871a0e3ec678b918e36c45cd913a1425886a8e113a3cc568fb1ca5d87191313a41c354bb37433c5d9fe15e2ac609171721aa6e8a516a2c472a1620615e858e31ae32436d1315a2e4839da1b63950f3c422e558a11b63a4568579fe156819070af42c5187890f2c434c7087f21638cc10990da898b93d418a2f45884596a11322d0f2ac21442c911121e2588879da1ba5a8f528c44cd30ab1fe4c84592a067374768d316a5085a90f0952846590b1a23d416a4085d9928b85e9073fcaf05d9ba254858d118a4e8578f516a274c13e41fe578818b106f2845197615e4e85ea1e1d2354718ff1e25a868907142204588838d21242f4791d212228458a26558354bd1ea2846783f9565c8738f91fe2e4990a31721765084a9b21fc5a8cf0c92c42f49913a8b84e8b916a2c4194284990fe55858a1e1468b8f506717612c4c88314244caf42c3444a89121e284558cf16a2e44e8d7304fd0ad11a3fc234b114241c6483b85ea0e558628ff24422c6092a1722c4991072941767f87c98e3cc468e10ce21c77846a0e32caf0af156354708f337c28c5787f1d63045885898e0da234bb0b137d0b0bb35c3f4e70a30f11946e8fd04f2ec3d8bd0fd2c42849118e8b8578991123e4638910711423048b87c8c2224588fb28c2243847a9462c47f06d37c35c629761222ecb944c2f4608b91621ca578558f215e2f4d914a1624c87a99215e2c4e304517a5d87791212a2ecad43d01))))))
(br 67
(br 136
(k 9 24 0x8995a404284890cf2e4374204a12021325c8509d22f82b5131622ac578e73142b4950bb172226558990772bc8a90f1ac43c5591718e2bc738a134439c638679ea3147490111542c8688a9e644c7b85095e36c6f9060a122c4e8a30ce224b120a1943b90d37c748558688f939c5ca2a13a28c679ea1ea6d8738ab4042b455a061be1fc679171b62b5130b53cc1ea8aa16156404868f5146344434ad17a7b83290d05e2ac448e11d63e4678df06511c689170f90f23b8ad2bccb0b90832744544e96a3c48684e8d12bc2bc5c91a16a2e4689420ee2e4a30a316a5e8408591721c43c83c8b9234518910c52847c8f52ac1d64595a1a20ee344ab2164047a8cf17a28c569aa7784e85195613a5882495e3e42645189d43c5e8658af146488ad12a7d85188910915e4c88b08b15e568578ab1f64a8558b51162bc3bc8328420c698e118a3ec7785d8a117c05c2c92a1c218cad275070890c72b45583f4a30c25085191611222cbb0bb3c428cc10bd0a12c45c8ad23415a5d8b12643044c9b26b8234214952bc5d8990a10d226422c79091394578c11121826495a11a2ec588a12e42142bc8d2ace3)
(br 138
(k 9 18 0x5a3842d4548af36c2bcb10e1234234508d11b23ec3c8b515639c0a9052f42242c45f08d2b423482a261f21562f92a0ad234770d311a37c7c9420be44c2acdf15a3e4830a91563ed010568ee284af3243e45487c9c239c85879a0a45c3e4324828bd284549821825185e9b61c242c5096a182344788bd216414ad17433c648a91223e47d8a30b1254254e10831c24e8508ad1623848d0a115a718db09d07e2d45088d0ba2b50b1bc7c9f2298ba41c3586f8ad1dc15264a2e1142ac5f0ad1d21f24a8a918a588518b115a6b87ca161c67786485f1323e4a10e70df2ac578b51467087388088345c7097a4083c4ad09a17c2b4830ad32c2a46b0d11e22ac458fa1b2384950954241964a8791022bc7188b146748418953e4344458d713a2ac1a4589e2254304f917a40ca13b4284274850df1ec234e90d7304384b506518a2143687d1c2518418770832345d8c920a4c8779521521fcad0a11062b4518732f4b9)
(k 9 23 0x708d71b63bc7d9920e33942a4709ea8b8728ef0ab13a70a061ea838898b91568787a8ab42c3d47097a1ea384991171f643c2045ca163cc748ef2c41e61528b9ea09c3d4811ca42c378db35435444cc90c941c6890321e0ba2ec41a2e0e91522ea161aa378db0f526445cb13c4354548d115e3d43d4991ba106224910911165585792a22e44c4a8d518a2f4a10dd2e4f92f4649522ace11f63ac688708bd40c324e71133bc44cb10e741c6d8648bd0f13145c85e93a1fc254b145c2f42545c8db38458a1e1462644a87f13a3647d8cf1c66a84e8950a317a5c8990418f25786d8b2162508898271725485e8a3172234d90ab3a50b0ab11628c5082e91a264f311714642c284b913236c4a8833e4fd0830fa1624a8ad0c116a5087e97215e718689e61b23e4608c515a35c718b943c2bc508b10be2b454a2613a2ac5c8dd3842ac508a91ae344878ad3c43e4578ad13a44cf53b41e66a8af1721562e45a9da12a7c85c8951123b4689521da3f4a10d514220445cf905f3b43b48d1125185e8fd15e354990ab12a2844c8af324172518f316a45c4889912a70a021422e422cbb18214238c779521121725497a1522e48d0a92267685d8b92642e42e4bb1522f45093a18e2e47790f1ce33c2846f2c41bc368b917a2a4648ed132568558a11162a4d14141468b8579123247c86e916112404718f91f62c4911172ac2bc8b8f3264354578b11b63e4228fb1c24a8578f91ba2648794219228c5d8a91322c50507e9f24142e8cf1521b44e9721721dc4a90714238ced0af22e2d44a8a913233c589de8486a8578ba2c473858872152378e10d31c2364608d508342c6e90213a254c90dd16a1bc8797a146325050a336c28c548dd1ce2747b8e32022d45ea2e1121ac3b8830a32444a9f21aa44c858db12a40c8b9050e92b4234c10f92a4354b528440c568e91825c81a4ad3b50d)))
(br 87
(br 65
(k 8 24 0x34468996379170609423cc4d1fa39c304388fd22c468658a12746f8ff0528de09a4e88383a234488bd22a3fce30a113a1a82443d9423ccef0cb0f6214608df1e62223cc5090921e718ff224394659111f6328688689c6304778fa1c641c7792a2221fe658f70853ec3ecfd07b3bc2146a8ef1fa3387d8bd162798779be0711fc1fa2662883868a262f47d95a0e32227c8889621aa344d90f31a42843484921223477a0e13a448468879423d8888f11c242cad03d92218a4149d112294c908d12a7e8274ad196254df4342445a8b111243c798879421e68b8ad1be3f47388a93a41c3e4838b11fa43495374434254ab0a522c448ad10b2742746c8c91c22246b0a52a42a44e98a0f6778548d9162468859f67a8162178f51563048892a1c47b9130dd22c7883bc2f0e2508458a92262d82f4952b41824a9be1167288b8408b64887b8a1324e9)
(br 78
(k 7 15 0x448d12acbb374344c51ac838ad06b081076399f606d152398359a2434cb0ed1ba3bc630399ba32c4150d15a16c1cc6714c1cc2acd10c632c3146715a2f83e8951122b4658631e27a8838811a22242843290d32c7a87d1152b47884890515a628508ad2ec7b0e706e31c2f8398ce7186a8dd1a22b4628f506b44c2b5071f62f4284e11bc16a8887d8e20d6658e320a31428c7d1110be5688985345c7f)
(br 101
(k 8 19 0x7907b0b64090f0991f4549171560f65286f08128c36c264e5152212528509de3fc21e518773e42ad172141ac1e47b0de384284ad22e1025192220633c2d477354869031ea44cf70869422b8838d115a3d46b0993c42b464886942408888773fc294f90898a51b4408f945c2b4e30cf14a3047c87921e549161133dc284a920e206338509de1028b88b8a11b43dc7a8cf1521f4568c50de8291a1ee3bc5a8ad09943c378fb1562224885691a3f8368e506d45c778a506719e45cd10a53e42b464856842408294ab1422b4a92243a42943c8914443a4991fa21645cd51ea21e7c87a95a1c62b50d0d12c495)
(k 9 21 0x389461172162a46798a3b8811c60ca52838c748ee1c4910838ee3141dd171de0ee719160e21dc434529162221dc911ac22c1c4913741823a49110b18237c7987e9c645c7f8e922c1160c52c4911c67f8a537445c810f32347d03e84d0ca1f6358359b63843351121e39cd10759a2444710c93fc7993211610a518458ee0c10a68991a11a1aa45a0e11a28cfb1131921e23c8c11022264684ca0e3ec8494a0e2374269012442a41e4911ba1a41e4a538cad2948990d1f63d41dc7b0a537c708519de1de558529c617a79837ce31e65483d8df146468458a31c64883b9821fe444990a91561f2778990f914c0ca558be0f73bca30993ece90e11d214a7d888a263ac6e845a2a2267a8459c6569122220da1ec2b4811f27d84715608d38c888c91bc3ec671460de4347d8a610238c2988d41c4348b0fb10213438c711923b46a85f045a1a3e5070ad20e38d011ac3dc8591715a20236c529f621a8387d9a21022348498a3741cc80871182718ee20e404a90e91112b44482f9a222e7d9050cf1b6298e30db22a33c6e8ee10a2350707718236ca944c324204ed12236c1ac4587b3dc2a50f0ea0f73c4bb0f309134483a160ee3a5010f30ee719de508888718751170ec14cf91cc3185f0e322c17c9906f116528718e518e3747a9150be5887c90120e5e8458298be7683b4458be14cab05318a2b4888dd1aa3b4a30d518a2b46881ccf91a27188aa020f93745597a20e7688b86f4446b0bd1fc454868889d2194378b507c8f26e8d10f320e344728a11ba3dcab0bd2b441cd31dc2348a90120e0891d255a224345286e8d52641cc3b88b3e42ac488a30d638cbd3bc95))))
(br 81
(br 107
(k 8 14 0x86846a2a11515c31c124574346b04f09d21a2b8e621a21a27827857124508f60ae4343444f1fa4582948b1151ec868991121922846e90a112264294569161ec1eca10e91724284ca024350517c27476844a1a14a738ad113284194469961ce274658d90b91d250a2a1422344c9011f22ec459ba06b234448811327a8468dd0ca2e450a223383e915077a0a374ad0ef17422a6e8da3d4264fd0df0fa354549da1de8083285f07e2b5131dd174347d21214a7386e972354374770448771ce829091a42d47290a0fa3fc5c8f932c23486a221ba33cfd11110a364739da3d47f)
(br 59
(k 8 18 0x20e2f5072063e8ad18a3743dc4c9fa20e2e46e9da20e8285089910a17cfb0851122444a9fe206424858d1222414808fb1fc2243dc829162647f9ea1ba1ba6387b8de1fe5683f8ff3f45a856a0e415130ff22a44c838db1a26583f8bd0f73f46690745c224569051722843b4829221f48385c8892047d8659327384c87697222641c890fa1724084048b2b44043f8bd3741625c8731fe204cb10519644c9137ced3b4671220f4899171ca1b45687d0f92f440442ced33441c898b13742c42ad0b4542444590716a6f82e4993f4264f50852ecef)
(k 9 24 0x9913a22c7d82b89511209e254448fb1223988b0a10ae3d81d26791607c7f8431de39c3bcd3057424728459be1ca238f71ad0d02e44488e254278a11f6638cb04707d3ec838f618e2b4508c50d313c6e8cb1ad15068a2a1a27d8679d2156628b915a1122b4cd115172768cb0468e114a44cc71960c514a67a0e6e8448cb0cf454ff1e20bd10a638c522e17a6e8f13bc2f4708c92261ac65878a2e3dc7d8ed39433c2747b1168283887911a2b443c6e8fb254fd0a10e521e4a81790715a1943891611610722c7911a8a83ca0a0e62848937c5f1424148b89111212c2e8db192868fb11a20a4e86789d3d4414ad10717c4045890b1b63ec778f543c33c888a51b62e456a2a0d61c48b8ad1727f82f90711a3bc7d89d15a7b83a43e86b39c2f8f70cf0cf225071f67682b450a261fe3e8f50b91422b46e87541c2e4fb08b0fb2845ca0a1a2224569da1de42c3ec910e61ec3448b1328698e33839c4a8a62b45c873867a22384648cd1aa36c728ff1ee4547a8ed32c22a4a8472162e5070cf1423fc5689522632c41cf717235840c950eb20245845a263542b45c8a10f61f4488d6274254328ad0f62847891313a2f9be11a7d83ec7d1420a117d130fb25456856a0e2e4c707d2261c2568851621ee5e8f922239c2545e8e71961f4858d613a1d4459721727a9de378658231aa384869172261aa3bc428bd0d94342e4ed1922984a90f2262e5110531962e5050404bd20a7b88988915c648cb0cb19c2b5111131722b4648e945c5f0ef1721f4e704a8893bc3b4bd089364738434951563c473996238434cb19e414234558f120a37d131030d1444428bd21a7787b85c95219c789da1d22e4768c939c314339ba358358899121de14cb90fa7a84a86911a4447c8ff08d3641d4810530ae45c851ea206444428f543c1f4e73ec7f)))
(br 85
(br 130
(k 8 17 0x43c991125697a4e8a106d0e6448459322342845e92221422cb50cb394d709d12217d0d0910a913a22c5733c22c428f719e2741327395a222488a10d714232cdf1723384188915a2841424589109e234d704295a152418a119d150a10ce1ac7e8e910a11a3d90114a08e17c329160ae284588e91c4858458912b4c70a1106122368c50912242845e8c722c10a509de41c224a91fe1de1c45a8a929422c4499e3784c8ef19e3dc1b4788ef1ee3ac8691a2842d4588ad10a444c70d52ec32c4c88b2a422c548e722477)
(br 138
(k 8 20 0xdd0791344c88513a418444528d622c4c98a0b145c358a51a2264650dd11635c688851dc264528ff1da42c7d10f08b20c648ff10a11a264a50de274ad44c7d8e322e3b43b8cb20e39c39c7d9071c632c831131f632c6f9ee1762b4cf0cf08b37d010b122e6b86690b1a6234a508314a15c37a1e5081e47f0ad0fe359011e61763b85f0ef1ee37877a261be142638ef2c48903b91a22c234ad0c915a3286f9021f4418458ad14a42817c8d1e23241dcad224e904188d15214cc72160d620ccf0ae0c720c38d111123f837889216778798ad35c910748fd12417c588f61fa14243c6f21431c6f8572642124c86f10a1ec7689e0de334124772123747e88d13a8883b95a1ae1ec658ad2f495)
(k 9 21 0x748528c54245a8e108d122808f11de11a888808cf1e66a8f12148b8429aa42444cd921e4040fe74a060fe7386a9012b41dcc10772023e4cb10f14a2244aa227286e8ad19614a418bd1aa6f8469ae41c254508668df2442847f8950f13148509514a3549d09542c2146096a0c1284818b50e5254205090c12243a4798b510a304789163b8418cb0cb394788d10831dc5c8a508d3147f3b431c398a906e3dc608658c115a31c6d08d394335090830cb2343c8a914a1ca568568dd22c404638771f41ac58902338384a11526f86e84689e20e43ccf1ae428288448a520c328811e21323dcc91fe106224a910a3f84589511a214859da0ad10a4c8a111a255113d42844084590f0f24a8cf0d51ae4c82b93a2222842848b1c21f24c83e49120c444508a92064e8ce1aa1764a8cf3bc354418990e12545a8e510a274c709120e2147b89d18e2a4888429420e61523286b9423749508313a22c588d51227785e96a3782a45e8ef2d4429031ca22c7d8c71ee3f9fa1323343dc448e62127e8468b610c2545488d394234d30278620ee308a91133dc8b10f032906459031722b43e881196444334549423388790311a3dc568b914a172548cb0569ee2c4891fc1fc6f8f711a394449820f71fc2d8570ce2a45288b1121bcb50779422d44a8e50fe29481827a224e83a8658e31ae5a8d914240c35c339ce1061fca50d71962b4952450d)))
(br 93
(k 9 24 0x1626f87899e19e278779ce45c3bc6f8ae09d1bc2c45699e39c6b05f41c2846787d1122e4688ad0de3383786b0e2224234df15a254e30b91a22b46e86e9ea12a769051fa638468911722c42e4ad1c620a449070e51ea528648e71a62d4951dc274778b11172b42e44494a1de3d4a102fa0a4c8fd35c951a6414788c90e2434294911f64045883e9ba38c6884c98a182244b90bd12a264810a51ba2644a90a1a62646082945f12a588cd2240ee608670b92648d08d1f643c6e8f12b419c4a96a3f8508c11072a4334ad1153547282f4ad1ae1de5093215a2e49d0828c122a508d93b44a8808d5182414839a20da2142a4c109537c838e10e51be468d50d71aa3049d0671be1fc6688a99e4c84e9727a84289d15a2446a8df374254304a91323d4809fa0a52b47f856972244264a107725435c5693a869061fa4543f4830ed1ca3790d1ea1443dc638cf1ea4687a8f20ce1bc4190d22e1723bc608ee1722746888333c3bc6498e5083b8858570ee41c7798e4343385c99e5a82f8529be20c468e313a41c4889506b1de20c838951fa679ba15a1be528e30e12745489919e828244df15a3bc1ec5a8ad25431c5e9322a47f05489534c365050f53743f4608572842f47e9320ce3748690709e4e9ae12a18245442905284339172023bc44460885294294e9107314434d708d2a43ccb50a920a718428f31824e9ce0be13c2944c8fe2b4274568de21a414c50b112a294569da10a1bc304a512a1fc589ea13a2b4508991228a81bcb513a37c828ad1b263a1e0fa3a42a4951a212a6b84a8d11724449d3fc8b)
(k 8 15 0x10a254668d51ca3b48285e8829ca3b48689d2d47a85a8e512a3147689d0953d4b10bd1ae112378cf0652e4779070c712a314b116a5087682e4c743431c671ca21e8b81106f1e45e94a0ee20c17cc50c51c43a489077434434952022845c9521ea17c728ed20a1521b45e8d519a3f4728de1d22647f2b417a434950dd2d46890109d2e47484491219cb90be1723b8728ca1722f49d0571922d495105304990b10b92d42d45e9323dc1ec9509d10d2c4749ce4883b8bd35c8912a35c6783f08e0be2f4c506b112254608fe18a378449961a22547711717a33c8097252841d170cf1be3143c4e71d2588879a20ee31cbd0749be14a678f72e42e5030cf0de1dcc10bd2066b9421c60fe1ea358830a11bcc70c91da4141fd1139c44c4c87d3bc1bcdf0848ce6b83f86f10641c264ef1ae748288f320a284468b117a264770c70ee2243788d06f315012b515)))))))))))))))

/-- Zero-based cells; `true` is red. -/
def cells (c : ℕ → Fin 2) (i : ℕ) : Bool := decide (c (i + 1) = 0)

private lemma single_fact {f : ℕ → Bool} {v : Bool} {p : ℕ} (hp : f p = v) :
    Fact 238 f v 0 (Nat.shiftLeft 1 p) := by
  intro x _ h
  have h' : Bit (Nat.shiftLeft 1 p) x := by simpa [AtBit] using h
  obtain ⟨hle, hb1⟩ := bit_up.mp h'
  have : x - p = 0 := by
    cases hd : x - p with
    | zero => rfl
    | succ m =>
      have hb1' : Nat.testBit 1 (m + 1) = true := by simpa [Bit, hd] using hb1
      simp [Nat.testBit_succ] at hb1'
  rw [show x = p by omega]
  exact hp

private theorem one_case {q : ℕ} (hq : q < 119)
    (hcl : ClosedState q 238 (Nat.shiftLeft 1 q, Nat.shiftLeft 1 (237 - q)))
    {c : ℕ → Fin 2} (hr : c (q + 1) = 0) (hb : c (239 - (q + 1)) = 1)
    (hs : ∀ z : ℕ, 1 ≤ z → z < q + 1 → c (239 - z) = c z)
    (h3 : ∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1)
    (h16 : ∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) :
    False := by
  have h01 : (1 : Fin 2) ≠ 0 := by decide
  have hn : ¬ Goal q 238 (cells c) := by
    rintro (⟨b, a, d, hd, hbd, hap⟩ | hns)
    · cases b with
      | true =>
        simp only [if_true] at hbd hap
        obtain ⟨i, hi, h1⟩ := h3 (a + 1) d (by omega) hd (by omega)
        have h := hap ⟨i, by omega⟩ (by change i ≤ 2; omega)
        have h0 : c (a + i * d + 1) = 0 := of_decide_eq_true h
        rw [show a + i * d + 1 = a + 1 + i * d by omega, h1] at h0
        exact h01 h0
      | false =>
        simp only [Bool.false_eq_true, if_false] at hbd hap
        obtain ⟨i, hi, h1⟩ := h16 (a + 1) d (by omega) hd (by omega)
        have h := hap ⟨i, by omega⟩ (by change i ≤ 15; omega)
        have h0 : ¬ c (a + i * d + 1) = 0 := of_decide_eq_false h
        rw [show a + i * d + 1 = a + 1 + i * d by omega] at h0
        exact h0 h1
    · apply hns
      refine ⟨rfl, by omega, fun x hx => ?_⟩
      have h := hs (x + 1) (by omega) (by omega)
      change decide (c (x + 1) = 0) = decide (c (237 - x + 1) = 0)
      rw [show 237 - x + 1 = 239 - (x + 1) by omega, h]
  refine hcl _ hn (single_fact (decide_eq_true hr)) (single_fact (decide_eq_false ?_))
  rw [show 237 - q + 1 = 239 - (q + 1) by omega, hb]
  exact h01

theorem result : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1.H2 := by
  intro c x y hlo hhi _ _ hr hb _ hs h3 h16
  have h1 : 95 ≤ x := hlo
  have h2 : x ≤ 98 := hhi
  have hc : x = 94 + 1 ∨ x = 95 + 1 ∨ x = 96 + 1 ∨ x = 97 + 1 := by omega
  rcases hc with rfl | rfl | rfl | rfl
  · exact one_case (by decide) closed94 hr hb hs h3 h16
  · exact one_case (by decide) closed95 hr hb hs h3 h16
  · exact one_case (by decide) closed96 hr hb hs h3 h16
  · exact one_case (by decide) closed97 hr hb hs h3 h16

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1.H2 :=
  OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H2.result
