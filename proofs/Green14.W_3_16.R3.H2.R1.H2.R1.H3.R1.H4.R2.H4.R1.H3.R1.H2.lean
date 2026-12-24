import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Branching certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R2.H4.R1.H3.R1.H2`: the innermost unequal reflection pair
is p = 105, the pairs inside p are folded, and 2 more cell(s) are fixed.

The lane-parallel unit propagation checker on `Nat` bitmasks (`step`, `advance`, `splitLanes`,
`reject3`) and its soundness proof are adapted from the merged `Green14.W_3_15` certificates by
Michael Siebert, from 218 cells and 15 blue terms to 238 cells and 16 blue terms.
The reflection step (`foldM`) reverses every lane.
-/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H3_R1_H2

variable {e : Nat}

/-- Colourings (true = red) on the cells below 238 whose cells in `[e, 237 - e]` agree with their mirrors. -/
def Sym (e N : Nat) (c : Nat → Bool) : Prop :=
  N = 238 ∧ ∀ x, e ≤ x → x < 238 - e → c x = c (237 - x)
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
/-- The cells in `[e, 237 - e]`. -/
def maskE (e : Nat) : Nat :=
  Nat.land (Nat.shiftLeft (low (238 - 2 * e)) e) (low 238)
lemma maskE_lt : maskE e < 2 ^ 560 :=
  lt_of_le_of_lt Nat.and_le_right (low_lt_512 (by decide))
lemma maskE_bit {x : Nat} (h : Bit (maskE e) x) : e ≤ x ∧ x < 238 - e := by
  obtain ⟨h1, _⟩ := bit_and.mp h
  obtain ⟨h2, h3⟩ := bit_up.mp h1
  have h4 := bit_low.mp h3
  omega
/-- Add the mirror images of all marked cells selected by `F`. -/
def foldM (g F m : Nat) : Nat :=
  Nat.lor m (Nat.land (Nat.shiftRight (rev g m) 18) F)
lemma foldM_fact {N g j m : Nat} {c : Nat → Bool} {v : Bool} (hj : j < 2 ^ g)
    (hs : Sym e N c) (hf : Fact N c v j m) :
    Fact N c v j (foldM g (tiles g (maskE e)) m) := by
  obtain ⟨rfl, hs⟩ := hs
  intro x hx h
  rcases bit_or.mp h with h | h
  · exact hf x hx h
  · obtain ⟨hr, hF⟩ := bit_and.mp h
    have hr' : AtBit j (rev g m) (x + 18) := by
      simpa [AtBit, Nat.add_assoc] using bit_down.mp hr
    have h1 := rev_at hj (by omega) hr'
    rw [show 255 - (x + 18) = 237 - x by omega] at h1
    have hc := hf (237 - x) (by omega) h1
    obtain ⟨h2, h3⟩ := maskE_bit ((tile_bit g maskE_lt hj (by omega)).mp hF)
    rw [hs x h2 h3]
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
theorem closed104 : ClosedState 105 238 ((Nat.lor (Nat.shiftLeft 1 104) (Nat.shiftLeft 1 112)), (Nat.lor (Nat.shiftLeft 1 133) (Nat.shiftLeft 1 118))) :=
(br 114
(br 140
(br 141
(br 107
(k 4 7 0x14623d230b525c524bf0b927c48cc3)
(br 97
(k 8 16 0xaf84ea5e54c54c18a5eca32fc2fc6f31e146bf83ba5e9189f0a324623448c692d22e44e92e0be54c2922924f4a348cbf13e1fca797724c29e2921ed3d132498488ee5745148d1721225689d2cc172978ac96905b2429a98a1224d44d49913616e4b8932cc0fa4b8b36342cd294b428c9a92f15313a4b48507950494a6210a2b4b59490ad5a42e4569661530cd5ad3d12ea0894abe03896912ec89662b4ad9314d44d469d534b4132968ad27a1663d9314bd1f)
(br 91
(k 8 18 0x5044a53d12a55c23c5fa462e40b31a354d4128e2d4b4893a469e83a89ea4666a921669789185cd2f1491064c957122122a082edc51253d05252f4f59d1416342729eafa27a569422142a6af88f2de1575dcca9270ea978514aba46634b489f5246240ea428ba5d49e9395042e42d5494a55d1530931665a4a483194a4c53d2be1665245a8a54a41414f4af92abe8ad47c5b45b53d085047ab6b1856c8517c4d8af92f3421d56d1a10853142fd3d16634aae1c45b45b45a5812b29e89c89b16666a922ae5245b57724c57ca483e96356c56a3e9a8c5949069166294574a9840ab25246451f4f41881694214a42a5e25e14659a8e05d26ad0b6a14a2681ec97a6a166a989aa8e628268976342fa4b8b914a326a4a524c52d)
(k 7 12 0xb492f2b6166a9823c4996628423e598a32644848515f4c49f18f14111a3b8b792e0be97a4626250428a1264daae4e405234249b12325490a9a7217438a7a9191f25a1264b48fa5226a2eab489aabe27ac28a39494a454d3127cbf))))
(br 151
(k 8 20 0x12905ca5298817c9f10ea98a993118c146438508af4c42bc6f20c17c26a47c9d27aa984e8992e493a46106286b293d15d48c06447c428bb67c2b40ba568cd2bc968a156409722c50876128ac93926a9e84f52323e12ea58cf8c6b98388ab9762b23d8174af20c1ed2d2055309895a5a454ca5a5a4f42d2b2a860ae99845ae60c68f9494a44f42952d28c54c3a89c98a15a948ca0a9842946528835942952912d1652b46d08308312d28d6523e146b692e48c22c752e4b70a7aa60b7184469294b43a856929173252252568a32dc6912929e1f8a591f0308572dd2d2e44e85695e2523b8a12cc5a425c9d13d23e9193f26213e1fc9f89113a16e3d95a0ce5985792d27e5244ba5221e2742552919412e9695712a0faa488512d264b904a8852e44a49d15e48ca330c11e2e5650b96842bc40a7a30cd7)
(br 156
(k 8 16 0x15e9e89d48c51427455c4a96d2bd230494c447cb32b4274b297203788115d172b60b92264991754c0a29198608f48c8d054d450de47d2313e4b4b28578b49532b62d88f9232b6a285791f485352642645549aa424297616608d5149086d2ec56d655045f84c454d3d68c38840852b0a5a57f173262b682bc9eaa60f626c8f88508a478a99869182bc8f13d54c5708f95548c6508ba8a246a9a8e2da23cb2a820af5949888f92e10a919720de23c514654d4b704e85fa62324528af18a30c5b82dd3125a4fcb945c4fd3505794530cb78b709b2fc478b948ca3)
(br 161
(k 8 22 0xab85c8da0c624c46847aae9189885ca46408a515d13a5bc91a8e10644cad8918b92b64784692d25cad08f54c28ca088f0bf45ca993e13114a8b8a98a348c4f95e2de28a8b8f609323c378af28227c9909d0731ec5d89497d2a651c19aab8672ca1bc9492d1eca790f2b45c8ae8b92fc4a49f09195e4c89492e618c4836840823cad48c48d6b2be57811e918972b493093a4627c6529233468d3d15b4b54512302b44aaf2918a2a7a56ca49652bc258409864b4a78c9a1ea9891a8e0712a6408a12b6081176a29732b43e8851533343346545c33449d3d5042bc5fd3110a24e9e82fe5695e5f5732920e296a5211725c4c55d14a5f4969232e4b70ad246524d7)
(k 7 14 0xb18b6945049ade2dea98a315321423ccd45d3109e9060ea8b94714652856851c9123cb30cd1174f4aea824cc54c0a52fa309352b4aea8a08f0e2a287d0a291eb78ea12a20c9a856a624cc8103e90262a461332b4a5857aba1345058d25a22e4b49995d594b9)))))
(br 144
(br 141
(br 115
(k 5 12 0x2fc22ca317226425aa194927a5b84a93a2d5230b72942865f96f2628b8a192e2464c52f)
(br 143
(k 8 18 0x429411762b498a9a1291eca08a68a4a9e2f24f5132624984991e0ad2be49836a8256c9a9312ec2fc13e23cbb5044a47b2cd531490971b4ab84985dc1f45f24c9754cad8a08f627a5293107f0611a44f496949504b315b12d15a4f5774d41662d2a9a52b19332dc14f25cb793915a5b85985f1763186f0f64cd2f07b09e09e9632623696e4d44692e12625c9d17614954c3b89f19159c5e535262428244b751404ab781dd8d19b2cc931121354f4a48fa4c8648b726a9789a89cad2568b792f1812e4b38a0ad22b45049e9321229aa5a618df)
(br 111
(k 1 0 0x0)
(br 150
(br 93
(k 7 21 0xb109b85b4691b5490b21343c82c4b956413e194b12249489b2143e88d0b11264784f88d31423c4f96a0852c4b70770da26c5988d0b728c5a92f1741a44783496e30c9492f12f0654a54f0b12e4ad02512616656c5252331ab683914d2240fa314890c52159105c90ac28a99414f499)
(k 8 16 0x29227c4a426c9490a2a68bb3a124d88a7a9a2462a6a6ade0c20b627a1222949ea52bb86f04792e2d4b153c30a56d6f16a17724c25c83146a799f17c4d45c9591595b44f9490695049b0c88c6972314be9815342e4612b24c4262a79772c4141292cf94f2c462ada4296e1622b64f9ae0429620b127c3e88911a245532fc48ca512331454d1715a2cc59ca31cc16e4b83f8e62da588b911a0c50932645c92e12e3f8b789713227ac086124425db11c42dc588b91742b25f48b8aca464d4315412da1125cab64a4505771234c4850b904d28c26c6145c92e368c68ba1464682144b83a5889915908d264c298a4c54d12912910a2356f146262ac8992b4c3))
(k 8 23 0x14d12350426653c8992b53457ca32fc14d2ed53246598a0817ca78da4c54d2dc8b8b6897a4611e1622d4948918de5ac2c54130e286b782149f54cbf1232cca78a995f16f50c5bd4f2ce4e4988be8598f650427cc94a4c30a319315925c2387706f124c31162cc1bd4f4bc246589aea684e96d0daa281432c48534231464458a5e10a16b2b24285a98558c6d4a54d0fa5b82dc0da54c46a9e9489f15313457d235343e89d19d28a57cbb05d8bf5356d1292a62525ad4f15f48ca298649a922562924995b14931a53d531415dc3b82dab397e5dd230bf45d3d26a0932444e8ad0932dc3b89e92f22e48c1dc30986b7853c5889b0b125e6184d062a465f81e5a51923085192f2242249d53485051a462de694c335c5044d42746287753444a5e0ee4f51716924c1a4ad95f04d97ea28a4a5e26a56c9790a11e6ba461236745f94f2be4bcb32ed57)))))
(br 135
(k 6 13 0x25c2bd2f056d4150c98898a2e2da294988a315a979722a615a605431434b42b55751425d292dc4e89d8e61454d4a093122e13a28c3d93115e2a6429294bc50cad09f946ab8a29312dcc3)
(br 137
(k 7 19 0xee91851a762eea482ed2905187b30cad2762e4a9a9a1231864eca992e4c83bad61261269190e10eab8948fe0b915a4a42f98645ca993e33a17213a5193d1762a68b83d95a4dc28c9da52618a99294d53906191f2ae569232cc1ec4f88539c4a44b49e94d0911245c9351164c5432fc2daa99572ca47ca495f0bf1ec26e2d422cb927c4d9234ec48c5190e0760f65f93b24cdf)
(k 8 18 0xa313b0ad0ad4ed430fa5c8a493b4dc2e450c9754c17256aae13706f2e4ad23c4b42ec588af13e4784494a4d42e4ad4bc26e5689686f14a5149aa5e13f1862bc4fa863984bcb923c30c5d893146ab93211e6f85683b85f5235149fa7215a4291f25a11e0de54c830c9a5a274a28b7aae518a98ea50d2f14325e2764c4968ca12d25d692b626251454ca50be96d55d2324e272b185dab61391c56b28628620d290a990650d2f23c594a281e5570988b155c9486120d2d1572b44ed6b06d0ba1f5390af50cb92dc27c514a33021924a52f04ba5e5c8429292865b8262594b93165049f95326a5f485286ab84684a93a2465683e84993a5c84e9351235143b8c290ab6a726189781cca330ce704e5452fab68b29294f44e48f93b2ae2e4b71452345652d2fd17))))
(br 135
(k 1 0 0x0)
(br 148
(k 7 19 0x9788997e2d48f8b708d25a2469e81885b93616e588c69864e43249113e27251a9a08516a28d4d246bb847850d232dc5347b262b489d0428b928a4bc1e8a1a5a12a9e96e2344e85b9522442d4b10b728c970b914644a36286578b3)
(br 156
(k 7 28 0x13514d13a14a96a364fc9b828cab85cc51a26254930b94b4df10a26c618b701cd1354c51885136204bf11e1468d93328a2369a95f15e91844c9694626ca986f93e226998af28a30c5ba760b99be2e454d2d13623d2313e0da5d8a519257ca38af1862dca28b7a369894108518628c9693f13e2bc598bb4bc26a8d94d332504978c32764cc4ec738af1864b499a469392b0598bb12621c9a9651366f92d15e27c5b8c32be4bca0899a368f917)
(br 150
(br 139
(k 4 7 0x5f8850bf28c4bc9911e2b657969)
(br 137
(k 6 16 0x5a92316d33260c4894d17655cb31352b49daa61661325d9721be2e4ab8bb28c1266f8b90f65849a8a313e204bf1862925651b)
(br 143
(k 2 2 0xa6935)
(k 8 29 0x448a794326e1349ead21864bca0b32172505710628b9152634a0ac24dda946c13e0b123d2314739c9a8ad90a5845bcc0a9a53ca0a3637ca5830c5d84ca461beb48a78915351b06d2e430c8928a3152f0b91625bc97977112a1873a6e2cd4911b2d29884c8a32ae2143994354431a0ba548a78d718613e3c90631a1ce184a789f186ad891a624dcb08ae524122308e62642942d47912216615c99091057265b515b166a48b09521ce48d7d4f439c6191201d882ad86d1320c356c5728253c39d372922b4b10990572dcc50971ae2dc548911422d45d8b315a328a594727a534a793710640a3629a37c979555141064dd5325e2dc8f0194890b705d30c9b9ce8d98d2821626344d2ca544b956410a73859ce71cca097729e35c9789b15e2cc5ba662929f93b11b15b5649b84bd61286504589372aa594b92625442645089f2822ec598c352437cb08c310e2cc9b9529385787b1264ec5992716e39d2b))))
(br 139
(k 4 5 0x11b4f44e85189ea3698899)
(br 152
(k 7 26 0x26a898498d706a9ae22c4188755c2b4bb12e2ae2e49ba2622635d3b0b69aaa48b4a3e26d231231ae938162274194b910a24c50a265ccbb94737ca99411922fc5d96523e4f8a995e09355cb318639c1762e4d70a34ac548a513a1ec3549715a2bc6f8b313e47d2f16e0ada9a3465fd9d05d29a9a8a6b1a5d4a286d15b1af48d3d16f2342a4518b111a162aea5e738b31765051b)
(k 8 26 0x49c4ec504932ee51c5793e5249e88718618614927d3d4dca98b71ce16127a6b851a8239c28cc315e2dca18b32b29793313d4ac515510a4a361aa13d264b994d33a4ecab8af544bc8a48bb166448a4ae21a43c8b919215d50c6a93d19aac89793d46d45162214a0a4647c0a15449ba468984bc1ec4b8b111216242a921ae508b71262f25644e86494a1525349705489d1ec52ad229a4484e84b94d296b4a9273a360c346c3d9330a4a369792b5045993f039d5b2da17e1f5492ba292b48cd2fe2b46f95f46c29a8dafa4fc49cab95d4dc2b54513a5046aa4625e3555103f89f14625d1b1be54437d272a62ec37d2344c2c26f94925e27c5d8b718655ca29410549ce30d1b47d35)))))))))
(br 111
(br 103
(br 136
(br 90
(k 8 17 0x4785b93f09551cab88368c2dc9331a0864b8d184aa3ebe93513327cab04d08724c5bc478873244bc810e25a45bc4bd131135f44907710e4d44f5671e49d08f93324644c5108329210e4783595609f44c8112448d892f2192b495908f1562261ec930712264f8f223a4b8558d213e54ac228e5e46643d90e23c4188509f0ce20c9508325c2ec51c4d11e2bc4b8b3274b91210db4fc2bc2192a0c425c27e989724e89aac60fa968978f22920769c8b2ab21a45c8ac8ea4084fd4921e4745bd312722ee4f442a422c655d4b6241264a93d0f2a385e4aa87527c4d4c91022bc4d4b393a4f459d5916e2ec21e5c92e2c644c919854e458c8f15537)
(br 78
(k 8 18 0x2669784f96523a4bcab09693909525c0ee20d672ae43896a7a205330951024f5631330734f497a6212a49897a4657897a9625e5a44bd2d055041a5ec19752e664897aaa10e5c497a965d81dcbb26e254b389744c2ee989372ce0794d48103ba6a8984e479594a29660989060f68f92a4ec59821c0c64b9471328e8c913eb39314cc474b5899ac6968988950631e42548e9062cd4b2462661065789f9362ec45842a4626259a5e0cb1544d93703c93e4e49744cb9)
(k 8 18 0x96a1a1b62a8812dc24c6511e4c82b9662be2664c4750b713e28e45897194194918975bc26e5992323ca90329321231949e9525582a489021c448ca968bb1064e42889f92f55421c8999227226aca5c8978aca8e58c5487b0af5544f85b90f10624c1165b92e27c6507b15c16c549760be20c7309b20427c32ac223c2dc48d4515226c1ccbb13723cc90891061065649b08b2ec4782648325c594252e48507912e13c1b613d370ee2b89d9161d447c671230ec25c5586705f2a445822c9326648c2a5630836242aa8a3289b88b2c620c58c58d1d2663989b93327e4e44189f2ac26e55a5e0d24752313326e1d83389f1b62b95e0830d2578790c22144f902099a3a5787b17727c4099623c51c4481e43d0420c454a3a28a4cc2249f08951c6717d4e422c1cc8eac68781c81c8aa2bc2253310a1362147913556c832e495)))
(br 142
(br 106
(k 4 8 0x2f247ca485a9262ac1a4b913559c2e495)
(br 90
(k 8 16 0x14c4792f09092644c54c952da9c8a989519424c6931212a54841810a5a1cc2ee9687658c25a3c8aa0f29d89c9262ca1629c95e15224c694dc25a07d1cc388922a4c396315ea981da6e11e44d735240ec4991f039a3e3c8b983c9529d8978b123e96849a720f25785cd491b62495604624631e4989226a3c84bd491625783cb120e21884987928e1dc4c4312ca525792742742749f09793a5783488f9225585593724c27c5688d122274558e603b4848f3240f2544a39231a4094af15107d4d491a5a0952bc9698d11e1c84a8790252464688f47c2ce43895274b9)
(br 74
(k 8 17 0x5046526e5b8510f22342dc4e8459523b89c95a065524b90b70339725485b8770b7156339161165889d09d1d44885587d0ce0ce1a4b913aa88559512b51f0459564dc931911755443288fa625349c8544793524e5352920db4dca9891b2aa083291f6144ec9793924650c8f9495142dec29370db5149c93531a5e4418909354cc4ecafaa21516451f12126e91afa2be13247d370992ac5e489044a6e265890995142a2244895245e45f54927424c1bcab11647ca90a1a764d48f9331534c490972aa95e1622a42a4909312a24e42a51f0a91a4ab17d31e24c9aa920912a42b8730d22aca895a0a8b324dc6f01e8de2468fafa2a246855d3926e0e4a4931246a384c49f15e99891b2215e20c1ccab1744e5352e4cb)
(br 58
(k 6 11 0x2241f4598469764c83e9522dc5782a4484af194595392a21322ec578e61064795a15214c9793929621c12e8985d32c264af0290925882bd351e49d)
(br 50
(k 8 19 0x4d08912d2922bc87a8a2662987f12d1674cc879492e49892321c9d13b1ac192a48a48972e651c9d2629785482a89707f32c6493a13a598b744c68421c26eb2a26175492ea0d6274a493713321c275350b90f23241aca911a89ac20b9296438b31561ad551354c42ae8f93b2a2594274558b916e51c2da921a52f1f42bc558b736c23c9b8919562465ca4214b55432447c3253318344c4689159c32489a961ad61096a26548a8af22aaa0834a620555452f0a91653245c84d0994d5210a90a9514c497936cad)
(k 8 21 0x568790c78c2268590e22aa2e81663c84b8ad4e4659490612e44893a164554710d3aa62e86a1532a4648b912d4e4ba8792e209d44c268289b6b085caa20f2988a88a88a48922c29ca5a1e44dc5687b2c22c2489921a8fa0871221722e8ab2742c844c9d3257d0ad17229216151ca495516e48c871650ad1845946d1123588a152224db51414548c5b8b647c4e94709a1961135849893a2b5790d22f23c84caca25e54cae9411322b421c5695e2dc5599211a2746d971242c482754b4e407d5449d2821c43d88b16e2ac5789912e23c2c26494137a2b4910cb2260c22a623c558fac2a721741f4b108f16423c794d455))))))
(br 137
(br 154
(br 155
(k 7 15 0x12f30ed4992484ae94b0fe25413b27c65065594a988f9222a615d8717760c589415fc2744b8c197b2765fd510c1a5e1fc564b087269460cbb326136c3a5a25a12a8faea52cae89da628782dd1f09d4b44f8326a8a5a3f95d18748d63)
(br 134
(k 5 10 0x9915216eb4a5a2822ec93093274264549662ee64816e25d2d214b9054abe12ea19232a64fccb)
(br 92
(k 6 10 0x5760c176b3aa60f62ce30ea9b0625e4fc87b2e4b8ad8972c2715770cb04b9775448790e25a4bc54d1f59c6702715b54da709712a0fcb709718523e2e2968f60f60f66591f21c3229690f15347d8307f2dd7d)
(k 8 18 0x1b700f9761225bb0e1cca089f88113a32c8797d09d61c5b92e13127ea98a9a9e0554cc968a0a7e2056116127654c5849743c13aa983b8f68f85a8db1960c9274ad0c91cc5d8b319c0f64896e4bd770a08e629e20497aa60772744cc815f41662dc0f8f660c97a3e12e204598bb32c27454c54a5a2fa9d8a98972fa6581cd5347dc30568b32b62ec5891f25e4e83c839992a985892e2ddb50971660965d82ec5330e338a996e1685d8810ad15338a5049d1dc3984087e1022744b996176176a98972fa15a408b72144959c0ce05495b1dc43ae2b0895274242b393f25e13121d8754c2d425a588932746592e2dda70658b3176bb85892e2fa5b8ae15a2ec48893014c3fa66b393127c1921925684c9664eafa13e2cc132439762b4548b398717724cc954c2d4970c92dc65))))
(k 8 21 0x954dccb25a2dc0b31922d5750b559c9d0b5064aea9093d4dc21eba96e25a4e44c49092d5d5c50b50b34dcb90b92145842e24eaee59c8f85445899b4842d50f4dc9e88f89d4e427c9c90f2e25d52d6153b075694255950b48998264852dc4b4a7a861929fa1a2fa9da822044fcb90b1a824fcaea6e1b65a83aa7a5244dd3916747c3243253704b57f2b42a4c95044dcbb272535215945d41cc4dd7510a2dca589689693d61d650ea2724a890a3e13e9884b5c313161c9e8bb8e6524b393923ec2a76a986552d10205b8b315232a5a5249e939594204a492a1532049c96a2ca12a9885aa722146497221e3424088f9924e8a0836d652150d4bc47c5a85a93925c4342d4812dc4f49c9631969b8418b916221c24cb725523))
(br 145
(k 6 18 0x28ea082ae9a95a2ae3e86b5644d4aa82ba823c89688a0c2224a88a28ea25a9e91a28e348a097305d90a13a9a8a3ab2ab8a08854b52f0bb044a5e5055531a1b42aa5691a2ae3a82ab2a325211573550d2762c44a91f)
(br 144
(k 5 9 0x10a1994cc4cd3f25e634a9aca2ee282ac8b2aa60f225e4c953172564850931924681848553555)
(k 8 23 0x1412b207d10ab2842b421764e84eae2978264ad2824d43c88d36d0d16a969490aca1a9e9392622b217215251c568b90b909a99842ac650c4188f8ee0672e49512d2c657c6b11f1e5670b52661722664a9370d60c61ccb193326e3c8548b55946aa3e50d594d44dcdb039855c732c68f94732650447d830b1aae51d73055a6e2185451f2725841ed55282998b4a869a962073282b193310650d3129613554c136a994121a4c48515329260c831311a4524bb90d4cc2ce54c9b1592664e4a8b661164ccc999767c59d831335cc59cb7aee2eead9370b91362e6a4a8610e20c2ecb52e61724d8b117d2d03198b21aa998338e5dd574bc2e413e9a89a8e6588db097254a59968781dc5dc8b2a64e433299839aa696858b062d229826e4b4c3aa64c43589f14c2a69b9571574c4735642b4db296878266214ae95f292504ad97714cb993143d2f1372c24d49c897a62a193d1262cd3b))))))
(br 93
(br 89
(k 8 19 0xa293511f23a162998ee2aed382d51315e4cd970b50dcc388f8cea988991123a5153724c9596724e1bc2e49992b099abe474a2a6e49c44d3d21a444b5889858a6e3a55327c07711a4d89b8772bc5dc570752b61329a8b921a898de0ee4448f85721a3182f4908de18c9991d49c5a84ad3d23a2a21375453544c99899a4e4fa5e222474a29330751451d28e91312f43447ca28ca3b8a28ce61c56c3794523a61c5151123e9b8ac9450bd484589411214752704745f93755c5093247c2e4b10b113a4984f53707549d130592f53508d0ae2728e9272d523)
(br 145
(br 134
(k 8 16 0x534ac98725a4c451c96aa215327a4384f0d625613d51c22d2721ca782e44d2fc9b91a25651853c5b49690aa39792b24dc9ea5ea284acac99f51c9b92f50428a5f9332b621c2252109d44c65028d8351c5ec4c49b90a9791324218525a4297d282ad8a3b2a4f5a5053cab8ae2f8a9a8e4cc17d5118f2a6468a395b2a6cd82f93305f4f4acb122a217d41041896a66548c90ae2e4511ab15e0ee17c9d09d4b52f15b1774bc5449691a09d114af225550bf15153c2eea885faae2f9370a79329e8ad95949c16955cbcab62622fa5e15925e419b92f2288bc8b94cd35)
(k 8 17 0xb08c88c88bea884dd9130648407a07a55aaea8aaa1724dc2ae96a425a8a885896a4d52f15d0832f465a8e6141965f8a8b222ee97a8a1572a25c8a3aaa2c4c2897b224dc2d421c45a5e9896147c748458ab91d0b1a5a16e57c9798510e5aaa216ad2aa61372d55d13125a29e4bd532725055b0a8aa65749c91d23e3a84195f4f4b88af8b925e2b69382faa22a29b85c9391324dd1f4d5130891211554b4851471d44aca996310a8f8274754f49982e52f06b09e4695317b28c5c4bf1532f421c8508927aaea8a089b1a47d39058c434e42f8ce2c63492d2b21060c247952087274b92d511))
(br 152
(br 47
(k 8 18 0x12d29223a4446ba6648451c88a1e2224ad4f24e47c8990e13a2c45a8af1422b8bd0de08754c2f51105a88ea3ea9a2615154d3711d61c54d6b1ae13325aa982152d2ea18c4ea2222c8fa8e49c930a98fa47c16aa9a22224588aa8b515220444a3a5043a4bd0da1d221a9e93a558434749212aa2d496aa621a1a51107512b284c482a8fa2d4570991561d45789b0ab2a45ea3a21aa08b12dc6cc61ca88af07e2f45a89d54c54d7315110f274898bd28d2f)
(k 8 19 0x1a44f4ad15121e47c9e842a22c284290f21a2a8568ea474a084bc368a093a574a8886a423a949075155750a993d11288844a5e28243d2b14149c1a51f5140bd4dc658b923e1751d04a1f4274329411542a4750bd56c4288e962aa824d5316e2f4d18b12ea47411e428cb1d42147d13a28e2429e91f13722647cd08b113a4f4a2aa60b71a48e8ab27a2c5a31b425e36953042912c288696e2ad8f12f4ac23a4e86517a2155510c9a8b50cb11d14925e8889c9454dc32ca4a5a34610a4b54321a8789a897a1a93a8e4842a6aba260ab43c2e4a9a5e25e9a96315e4b44453724e4844bc1d57514515ca0a1aad82d52d12d55444c9d1552bc54c4f50d514484a48ab28a27486aea998888c294516a28a9a8ab54c878b10af4bc54c8993525e5d51d47c51))
(k 8 20 0x44423e51c652224ea8a1f4444504135115e4851130651494e51d282514504504c94342a6898a9a565151113913959c959712d254c9096107d444a2a3eb28969624f425e4aca89410654cd1d0654848691104521a2663295151451c9393313e2c4851650da2f44e9950656144cc3252f2141957544c61459c9594925e3288524223a8991147c9e89781062290a2263288128a5b848488a5e5142744091144c8712f35c25a88814a422ce54cd74dc28e54d0d2aa5249b9110aaab2544ae90d12d504888754bd0f1212662dc96a3e12d4bc4996128e21a4594949d5b028e969454bc4bd1143c042ab697a5a5350d0ea086a5ead8cb292a082229684189b0ee87a5e9b85052f2921d55108690a908434978ad96e429370ea4851309794151c4bd4521e958ad890a1a534a0a4e031a22194215134bd1f27a09d26e2e52f2aa27c868b108a4444442dd2f13e4287512f4f47d5a489))))
(br 143
(br 88
(k 8 21 0x1725697113a58ca692316a4d44d4730b913a12cb09650b226e4c49188716e3a8b54e4a388f1565549586a5612720bf9371e45687d13a2244caaa3a49c89a913614551354c403d544a59855f49c8a8a461322e45497955425d9125451c9785491227426e979662dc9c8cc8ab9515844a8e9272918ea0e22a44c5392d416aa8939262584c29652aaa6a3a05ba6a26a21cab4c45c455a7616e959672a61563069a87b0de2ee4393b3266141bd6908b2dc4e92e28eada1e05c8791528e89d09aaa68793f2ac2c8750b92ccd5)
(br 78
(k 8 22 0xab96325aa98ada662e44e48e8958ab48c32248d1128a4b42bd51262a9a5e24c1112ac4996a0156a88932628e8f20e5792d21d4a48892f4950c90b54dc389450ea25454a7a3a4a591308ea2626a2a68e84ba964985a53b4f444c6f0ada269185dc3b84b0ce3d84747b0ce2b49ca6e2264b82b4652264d444c750552e4445451bd2f08e8ce2b4ab2cc2a64382e45685c92e24c5790e4ec59a3a4f44ec7b0b348c26a26e9d88712a2f4932222a647421d3516691a260871532668e8b359c9d87927a48cab32c08758c2f44448754c9d95623c4d8e9296878d3)
(br 68
(k 8 18 0x554b31723244b8bf15e226256878812dc4ec9310f51c438ab1134bc2dc32c5caa62ca5e44dd5503356159c6498951444c955dc4dc2cc97226c28bc8a99455844aa9a0652e44aa563a42ca4b424c514cd17744c971941545f85e84f1221522ee4988d33465226598a69552264aa9229216b52ca3899aa616697aaa342968c2b4a2aa3a9754c51d051cb0aa228e3342fd6116f4bd2b22615355496a623a51d2d25644298527e4f5230b718312f19410e32a5610a2a848cbf234142a397a3385b88a1554ac6592a28e0ceaa8b21532bc32cb314209316e15e59979554b18a12f45fd2b1d458459ca9963554554a98ea29a998c4a8a8e8a38ac96e17a4dc5c87913758c95aa62ee998d343c1944845b90a1212142ad692bc484468aa1563081acaf1e410a318fe64a220792acd5)
(br 73
(k 8 19 0xad048d5305baa69a89544c54d651351d42d56f15e4094702bc7354c32c698b751d11048c9d95a1cc48a2612144cc9272554a3811a2bd550e63a8571474e451cc94453705a8d30c92bc599394445691e06511a4ec5e8ad5942686116648c9a9792a21660951947b11a2223485f8e90b417a328971661d84926e099444731394d4408eaa2828ea98ce192b29392ac25c59825a4ec9baee3294b29a44c44d2312a2aa98aa60599522646515ab28988692f22ea549131494dc44cc91514e4b5054da1184ba8a4939594134525655e4524956145242fc99aa64ec2dc5692a272918ab1d210289ae204c949335770cd48c4dc998a8aa6898951792ae9882cd795d474a6a8e81d4bf16a2ccd5)
(k 7 18 0x16651c4d82b425c2b91a5983d84392a0aa4b8ad0de5c85f93697859996055155445312d2534334284b3194285450f612e12e8884da6223cb505c88712e328da1470b54454d28a468ad07b2668784c50f11121d5b087354ab12f34c11625450a620d6244558a690f2547b07b12a2649691d17c07b15410d0f5441ad2d0ab1e49708134c07e2ac9707928445856a8a19a408b92ccb7)))))
(br 88
(br 106
(k 5 14 0x13b544919350b21d4a593f0bd4ac17a8e839a6a879652662769395b)
(br 135
(k 7 19 0x2b24bc3a8b715144c4a95d15d50444c9c859c5b95d2a6ad9692824dd5123a16925e54c39aa23528ea6a4b92725612e36825a614afaa26944a8b92144b5550ea49c8e91225a0aaa5a9793b12a2ee4b53525c4b46d27217a8e92751c2b2979272765445b836d130b953c9b95b5dc9ca661722c29a85c4b9196a38a3ade05ea5e4d5472ac2dc9d9474cc4bd2b13b2ba4ccbd9574dd31)
(br 85
(k 6 12 0xb512e4e44494d26212b48c2d5310da2254717913255444aa20f226ea39511961a44c9391d22a851c9196f24c5e81e8935446581121e887544af04c95e15e549391724d42a49d16a9992a8e845)
(k 8 22 0x9095126651cb796115328e5bcb089d256398b92462ae2ae4d495aa22a2b3891a8e28e48c2bd4d1664c4112578a904ab02ba83f8f20f2249a507559496a662629a83c8919474e4b54dc154a882aa6215e4cca89471963a89c8551511d44d533262598749392541e4a394325e49cb2939262c283a8791d22549a93930a51d231395340f2bc9312d49d025d511554c495022d512c2aa98548c599652e51d015ab4979126a89594d45449094126a12e5690a1964a89c8954f44848e8282caaa22a2c28a8a6a13754579157594b382cc574fc262a88a8a3ab7aa626a9189b85aa3a5955f24e2e258c49c9f2729e8e610ead82155128225a15f4744e5235453524e2ca978951392d42544dd352722d53d2744d49c8db13f4dd3319505e87d12a4f91d15a9a85190a5ca2601d44a8b0a6a91895aa6a89650498ad12e27d510ee9d93712317a25a9b8cb29a1364ba8e8e9272b64f48f))))
(br 153
(br 73
(br 106
(k 3 3 0x2b251c5d527)
(br 134
(k 7 17 0x2b52309f8eab2848c3aa825149696524e36d5514554c48d4d03aa8a5349f94b2caa38a2921324ba85157f31a5c49f9571453242423aaca10aa3a22181554a397726219627e6692d0c0a8290a46534ba89894529a21464a2222627e282908c957c968a0a8e54c93aca32853d2305b8f62c291abe4b42a55728e49d35)
(k 8 17 0x5249f93d484a38a38d74c4a78ba9211392625a898a8e1ae51cbbaca9b84b55358435c4f57715627ea39390bd4b5450d725a4e44e4792044f4548992924e46493a0b54f413a5a95f31a9c898a8e28e274850b528e4aa468892713f13127e4dd5f1ae56c5c4274ad15b3249baee2224b49b93131e60c2829b8c95dcb704ba6a55c4a8bf36d1305e4b353c36c518952745dc810e62ac32d432261b6264bcaaa1d228a2f4b312a35c51a6e156514594195455dc4a9122a64447495117953c898aeac2554224db31e1325e4748aaa4eb88a9a42a68275751752545c474aaa152ae947054aaaa989c8af25a5445c49d0921565496a9889b84e4b51551552fc791d2cc8bb9375142aa57b7a26e2bdab1214b45e5351472ae584a9aa21923a49d48d1d)))
(br 144
(k 1 0 0x0)
(br 137
(k 7 16 0x9516f1660c95944bc9896a5040bd1ed5f0b8abe2cd6724e9a93e12e0ea599b64e815f262a682555f4fc9d12e4f851a5e4380a91ec13eb8992bb89b07b4bcbe81ec65aee4b8599b64e87f0598f6ab84e91235d3b1750754dcb7)
(k 8 21 0x8e89696104d42bd4525ca93123251d5dc58455a7e23aa684094556c17e17e4ca5a4dd0f12f137535551110ad8d69694d1928682cd354ac29a51c17128eba93e9884f53154c52c5193d3529682d43aa629d855854a8a224649b60b9192a285dc9f13b324a3a9212e968aba7a4e42eeb28b9a7a4b49aab69785182d5774f52344428c9787484dc97aee2ee4089da9e6856725caa8514b336c0cb36d775c44446d8a58e954ca3a9a29a36c2f5472229584a8a9a963a452d2b4c454c2a4b30b32e4649394d42e2a89551d228d2347451c9a896a222cc6d8cc8b95dcad81322e511142b88ad2822a44489a99251c9f95529a9785d5471029883b92f15a2145595710e4dca389baaa25e51a468680c6a4a5e26c6d8a30b512d2ac5c89756c658a7a3a4ac4444a94b2824ac8e8e94c41dcc943c9d0a392309da9a48d1d2922c2868db27527))))
(br 144
(k 1 0 0x0)
(br 78
(k 8 23 0x2cca289aa5a28c1aca9097854a6e22415e448aa599474743248e8972ac25e9a92d44c2725995a2220aa969351262150d0558b3474a595f28e4e486889a7e6590f05796621c4354d14d4d49f94712a9581ac918b312f0f248c9728e2b6988a34444fcab15a1549382a4b309896625c568d313e3a84ac9386a558a10aa4b41b649c889661263252325a154af077262192919651894454543425e25c9896648c2848894927615aa99374d51312a26224e4e49ba2619215aaa8b30a951421c9b927272504af1352ac44c55111255231114b4cb4f427e27eb18a3aae4c4b492d4444f49193144c44d2703d89f8ada5e4c51113e36caf898a9a51c445234f4169272c24ec9aa7243c8e8e92d45e8b9)
(k 7 19 0x28c9711225e25e55a2244c33444c579511565b8c921e4b48109f9569a82ccad1cc4785182cd1319243c5693b1562bc518ae15e55d5b28e50c2cc42a5a24d370ad9320ad96e4b49711a27c5588915e3245fa5e15ab48b329a8684ec9529a2ca2d2524890ea1b51113b2cc2cd3516f4fd2b06996e4bc898bf19603096e4a8895342dc548fa0aaa9a4a8bf15244d8511a1965689a846af2514a48a491211e548ad2cd1d))))))))
(br 105
(br 110
(k 8 19 0x4dc4dd4d28617a2dd2f0a528e555111472842665b95244a5216e8d8b316a2b413d4445152f224ba82bc891962dc598b553451d1b15a4e44dc2dc13e5ba9a2b446a7211a8d82b4cd44454c66d670525454e4598254b75bc4bae297832c514b7166b385ba5e25d2913903a92e2bc9c99a13e6582283f0f65942b55513e4bcb705b8a54a4284590e612a5788d0732964face9e8fe8f82d51b1962ce5b8a19474dc4a57b2e254ca481753d10e88846c5b85aaeea68a9a8a27cb29554cc28a5687116e16c659712764dc5145aa7216e046a7227d672a656aaa1392dc4b87128eb282a6a38fe2aeaa9332f62aaa489f1674e4b8a222722365a85e8b52dc244cb1390c692a1225aa7a19a13e1a495614a386b1775c4ad5351f21a4985b897996434a69472665242251f27246c56a4e1271274cd3921a27ce3)
(br 107
(k 5 11 0x428ad2b62d52f04d48509f16e1ec2155127aa48a695e8d96224c2dce3)
(br 135
(k 7 23 0x868db02dc4bc1964bc710f61949f2b454a5a948cd0e64cc8d82b654d2910e5c4ab94326a97a1a529625144b51f1762a227628d290e291b2fa51c286b492f1a54ccbb8a898651d752f4ce9112ba9a8b492a23428e588bb23e6682525b91101952f23d5b1965e8a31522c41532f52f2864442528696e51ca513315b2eccd23e969121628e8e3)
(br 95
(k 7 12 0x25c5299609524cb711e052a1a23cb71964482d5292c44a42c53546c4ac10a5e85ea3a2365a88694a58a5e08896625d2f2ec2cc528893344bc2dcb52aa16e2f5110b72144f4950b712f2224794a13e474cb0bb12b047a3a2ed495843999a0b351c2eccd46d1f)
(br 91
(br 147
(k 7 18 0x3252926a27ca692f26647c47ccd094912968a6a1a2b45a91d0bd056a3a0ea5e93525c4a8b504aa3a46c2d52915a23e254cd25a5545248512e4341869488f4d54d24c3342cc529690cd534568ae25423a2951b2d44845aa520b50b54bc574b42cc8e92f0b5a524f4a51330972cc3695a2aaa6a1a588a690d0ad21ab489111209789f1d569149594a688e886a6a9992109a92e2264f84788a4497a2d4bb0478af11d57c3e96a5749e92d12d434e3)
(br 143
(k 7 16 0xaa9b88f14d0ba2964bccb12f44c5352111e94945145054d9b4f41f42a65da7a4ac894bcbd01d45292e28a3c8550c2bb8b32965351107514a4bca6a7626e53459a3a12e0912248e97a4a89796512a11e4dc888b129426eb49192fa4854d09b9532a2484ad2564e53b09ea9a464a4aaa12e2cc24c754742143563f8892952d059a5e272a6a366683f89c9530f44bc851622945e8a917614a2542948f334b5)
(k 8 18 0x5a4868998a699a2b4a39510ad2729484f50d2a215d3513519a8e89512d05746cb52c427a08f46d352f42f50d1622a410d23a252a689259446c1d50d4cc2364344510ea283aa4244cbd1692521424b427a8a23c434509191d4ad25c5a97628e095224b1ad24e4aa8ad16a4743249c90d15a4749789553417a2364a454d1d5340ea5e92e2524a9269985e92f2565285296621a12a2b52914a2cc7f0a6a3a48429451ccd46c4852d0574cc26a8d92112a5555103fa72272978a693928e248a6a3a16a9a8954a412e5985999a26a4a4a68a1155214a52668696209f0ea13e57840aa65e95504894522626a909330aa25e9e97a1453722b5774742c5551351624cc850871629682b5770b15a44ccbd135484cd25c5a9769b84b5290b1474e3)))
(k 8 21 0x1960b332d3d0972b44a88507b2365a8658c305893d2b45e8bb4bd2d02ba7a2548d91225a25e9487310246caf93b2225145a94a10a16261847493236334ab93947c6d893a76276a1819a2d47b27a5345d82baa890a448a515a8d825cb14cc22529019c9b8fe294ad0ad25d1f10e978434b111f27c295270cd2ec4499609594a498890fe12f49c4b43c91d10d2145e93e588e328c2b45e824cb51452b42364994a10a5ea3e25e44897a528895e04dc5d97a30d3d11129a224cd09309f0ee3d8b34742225d92e36d1f0122194bd0c324e3348910a2b4bb0da2948f87b2bc1ec598fe166ab81532f4bb252254c325d2f1c64781fcad11117a0ad4bd2d2cc23c8912d29547))))))
(br 102
(br 135
(br 113
(k 1 0 0x0)
(br 93
(br 110
(k 1 0 0x0)
(br 152
(k 8 17 0x16f09d0baa5e156a38b783aa864b4b756c23c28d3718646d170b731e51d334742748508d2824cd4511d47c50cbe9452ca5848da6a13351408712e51a8a8b847abe28a5b95d0b5474474a29562b6978a398613751c578214c325e4749712f14451d654d5110a4aaa2144fd4528e74828cb10b2aae1422cab4a8652d2f0b750425e3aa3a10a45da51415145588e85b91d3323c93f1590891132863c843a7eb489fa8a97843a5a1120a318697899106478cb2754711b4cd0d05792f16e25aaa93f28aad82dca345c45d590ab4d521)
(br 159
(k 8 19 0xac96b10a9780ad146a2a2e564b29551622ac6cc18a1956b2be5595322e44d4118b4bd5b074a5a8fa4215311930c9ca3e28ca18cb25e9a868c8d92e5cc30d452a632c39865a2610e5f86d51c15a55855a8e99890836a6e4cca383b8619330a22fc8747c2743a850890a92628da9d24641d58525c2ca558ad88d25c2ad332ee26655d2f0a345c644c3056d5317d474b44b4ab8bba661d4bc8c30c593956ca4a8eae8a783ba3e4cc1655a5572f251c9992e4e465a6a88845d5b28e0be2bc50ca995756c4654709a8de89a5e2fe12f56d43282438198ab23210ea3a6609904c9132362fa8e9782856d23c5694330d0d)
(br 75
(br 187
(k 7 15 0x23c4d51b2b62b62425a5352b25244cc8f92115b4b49ba8a88846d2d13a55854c5251156d171960874cc4dd4722e59ca09132b630a5252d4bc2e697aaa0b2a5a889d216e26654d790a321c5585f862a5a332b7989264222a991352456d170a596e4cca48aa90274a3a22e08d90a135264a151cc315355c13c898618c615ea996e13246d330a993328e4c95a32d0d)
(br 173
(k 8 17 0x56445d2d2924cc20c29e5583788715e9789ba2e969134844bc18a96a221114b5652ce18aa0aa612d54c4194323e46c2a696a2e5254714925a9c896896a42ae88d88891313a969d20ca035445750655248b94116b16e5d446d5322ea28ae850a72504550e928a45d2d0ad14603b224489112dc0c42d9321e45248b8994b4c50772925aa3a28a12d50c9c91125e6287516225e2868b8ab1964e84e893a8620c8f0b11475151b096a2eb68a38589564b44b4a9a5eaea3215e47c93893a8a5a49b8ba88e8e221456a5a25eac855d1d5042f4b294311755ca08968a48de52c56a3a9088b9964e4484a09390f22422f9753a5550b70871b722e12d4dc899334bcb70af4755312f20445ca994323631831816c6331e64c519374bcb98de10644c10e9791b18d47043a8632c3791723664cb989691728a474ba946b581dc58a322f43c8992ad0d)
(k 6 17 0x26a12d50c34957196a39592924e425aa396b5046044b4cc8cb226222ba939292a384d881149445334bc585270a1a225251709a8c511133e32c9391328a4ea8e8c8e904ca5a9089093528e4451f)))
(k 6 19 0x51cb72662fe4cc4393717a284329471022745f88f2929791719647c74846d1713232c4345790e2fc14c50c99106236518912dc2dc434b113a318438b73a55b)))))
(br 109
(k 8 21 0x8f15e15251c3897510a4ec5685b8a99134bc9da722a616e2bd2f464a50b70b74645109d94a51c43a7e11e32c5f09f88f1ed110276a997b5a4b7021426e328792e6b2ad2584b11552742c4a518a979111651695ecad8b9a7e157505532fa16e9d84ea2228243a7225e11e14a5b9621ac4e89c9963154905b8af1963291115a5492e0a914a4b847956069266568890ee6583a88930c11e558c31fc4444dc7148c94125d3311155c4dd3917760c2ac5312f0e6b988f09d1121025594612e6195e15e45c6188914a2225189f91e186a994711f5048712f2ee46454d5b23e4ac2a69c94a2d256c958a5292968979125ba8a1334444e45042bc7928e4dc9d84dd691a48c90a5552d2562255d03ca5a28a12e2745695917a2956904ea8a4483c89d4b52f4344e4dd)
(br 98
(k 8 20 0x1ac5949a85b81e96905856f6652d1428893228e2c84853514628e96896a7e9c87914514546c4e8ab2d216e46c2dc9947c21488af28c8584a12328692e13f4446d23a6186194711b0a32ad1908da920e68c9332da1021cd6511b574aa8389194b4971d20a325d210da0c3017c9730c559212652f16e46d0d09b474bf12113f12d0b4a5e284c492d034a5e4caca4850d23e618908bf46c8e8e922404394525e4849c94122e9f95d2aa1568c8be4743697e05f96e274508b11068e9212255b03985b84ca2255812a3b9562243991728c2dc559194347497e20ca5)
(k 8 21 0xb72924fc4d43a886985214aa91d25c4746d30c88a8e56c5785b897852a8a4d412e9782864cad25e44d4a9262558558af4650d12f15605d2a57747421a3d9372c40f63b96e99830c7311d28c418dd1172948f1d227613b2f4548ad12f4d4a392e2ca2342bd2f15b474ab09726a4bc25d1d2623f8a344490996012e8691e21a518cb30c32cb751c908e92245f82dc504969352242dd3b0e62824e8874840bf10ea28fe2dd1113126a59ca9826e4d96e51c9d92e2742fc874745789d8af0974d412a4ba3a13913f4445b93112e2bc0974fc6532d451455541c4a48899969a8989674744448c91d11a5149d1fcab0b72c4088a6e9f95e51c4389a89f93b0ae2bccb23604a19626a25454b365bc2847d274275794442752d0ea1560a12f45593a8c89c91b2c49704a96e19613b444af274588a212e8e827e2351127628a4b9412423f8da14146cb489096b2ea46ccb11b2ae54c9da7e5848930d1f)))))
(br 141
(br 113
(k 1 0 0x0)
(br 95
(br 98
(br 134
(k 5 8 0x1570be9fada18626ab692d51c51d1317f49c5642f9792224f517)
(br 136
(k 7 17 0xa492b51cbe97525e28a998c08e92f2584a4a6a25e898a3a9e15630c498a28ea16e598bb2568f8ad9475b428ea2a2e27260c0ab55d3f14a338388ab09924cbb18325e5b8ac851a721d44e4931862dc33ada27e7480b2d189b29656d3916e272c694d050a729f89c8ce55c7b0952da95a7a22e22e51cbb1865343392b4b45241ed7928a2cd1d)
(k 8 18 0x59d391630e2a4a460f62923b822ca10ee4ba5e12748cc0a8e0812c23d8b712655c11248d275254d179292292978af2cc5245ac978a4a6a0c311aa48489669e89ea82ad8a4a728b8a093924630c56d2f15b45c28c9ca7a2722dd1f14158c4f52b05049a89945d5b14116a234b32468ea4215d56cc097d28644c16a514475214bc4744c97514a8b8672724ac9e93313551d4912766445cb1ab247d2d09314950451ca085055724ca48a385d947525234fc2944d4a32ac9684b84990a8f829459a3e4ac9196e1ec0cea6833a5a32a3061ed4d2823029a8a09569c89c93d66c0765b8ea5fc5352b17697a3215b2cce9)))
(k 8 19 0x3aa7e4e54729a23e54c9ca6a282b88a3a4614547c2d87b2462dc47d3d4444fd2704d54d2228fa5645c9325a3a4093504a991129a0a6a8249a5629ab1a3e4bc8ba420b351d0d01e4450772d4134850a2a422d4751234d5170cb4340ea2b90d0a34d45a88b8964091904d0aa15e4494d27a1195144491a1942429189b27a23cba8911663a82151120428c4887515e112508b34d46f11909a9321328baa616628e8c84b842a2e90a821944d4a104b87754c4851724e5a8428790d2123464b51121948d24c4d42889a82a8914fc5f11921a3689a8910daba88d121194ab2ec27245c2289aa5e2f2ba86d117204524525172d42d4938991122a8498992344d49895609351451465a2e328598af24e3a9762551d))
(br 91
(br 93
(br 134
(k 6 11 0x44d2f027ace9b8999791352ba515471176344d457838b128e85051d22e26a1957112d17aa386957949c8956c2149087530a4d5310711174dc4dd5914549c4b4625452826652f26a91826a97ab648c4bcaea8e51519)
(br 136
(k 7 16 0x4f4b528a46442aa64ac9c8bc88fab20794bc45d3d28a6344843898a58c4d57913947d5b13d5349709722e2e23b92b4dc2ba5244c9394bc4289ea2e292a2861a9a1d49983b9174dd3103896a117264464bd16aa28a4917314b194d26e918dd)
(k 8 21 0x1265ac890891324e496a5e17a25e658931862bc4dd6b2a64b84bc5a93559cd195348c272ad8ada46524a8abe1516243596f1394f4ada9e226133534959a34dc4dd232b6a389e89c86556c48c6292228a5040dd515dc48ca30891452725049753425cb51453225044e4b514548c6d49c26eba9492a20ee4bd5b4c41bc4d453d4525c5e4790a34c49c8b545c09b92f515a5149534652664f4c8935057afa288c8a3e23e44c314a2a9a12e1856654d2ae58cb695d23a4f447d35296ad8224af4dc918604b1ab62f28e94915b314b793d45d410c28cc98a4c85752f09945c9ba924d52d03364dc8555c8f8b25248e82444ba5e47c6922e5aa4206298d1b447d795349a89a92e1169185794f2829e93313508b48d47051c8514915951c5e96a1868f8aba7a2b690a9a1d45b49c9131754c4c08ada429a8a385aae296a5e8c8dd)))
(k 8 15 0x13d4d4498abade8e9210754642561234f56f2bc1668e8be65c246b7a2e23a978a6b061374e48b92f1391d415e4981c51725c25c9924e2ae978a347449c9792215e20cad56cc500ea2f92e0c62cca488912f534672be6286f11e3121dc88a3aa384cc4ccad272266a38b8897a8e86852aea26a23d1d1265889105793325e8e8912244a94532c22251d45262244a08488ad4d4968b10b14844d56308ca7216c5687714d4440b64896613916ca987724c4e4b103a8499228ca8e26225caf30c24d2b1632251f))
(br 139
(br 87
(k 7 19 0x23a13923a204570de13a44a7a0285390b2888b14f44e52109e98a4c51d30c044aa25881024487912e4d45698a3123149a8a91622b53d30c30c569668e831e5247b15a62ac618a88ab631a18d13252450939126a285518a9e8abade21455d351ba1324e42cc7518a4c49aa3a1454452d1590970f2a2855ca290a4482e88914525c994340ee214498ab8ea4e432a8a11225a4ba6a5bc4b4c527a1631264755b272288dd484bb)
(k 8 18 0x2cc9c84b15a6593a4345a89b1463144e428d1d0a91354749d05f15c2a47509798a44817cc524c0a34e4c54fc478a493928e5898608f13229242a8a2b42652d27228a24c968851c44f4b512d4d411e15a2d54f049a9e23c7156c25aada5e0e2524b327225a988c094928e9b8314991415d42647115a4e42947415127aa2a42296ba935135126bb92732c1c49694314511e4fd5b25e2462b2ad9495b42756f2f2091a72228314c329e1d8408aa1462745689b126388a59770960e24d8ea2d53d1792729a8a7996888dd13d2a22b654496932146245370715e424e4c99626a888968b10852f45686d2221464c858aae1326585891110a1c4795650d2ec97))
(k 8 22 0x9c82fa49849a325687547c4484f51911926e9c98a4b4a88314890da13a59862ab68e89386d1465880ae859162ab8250921b51d23ead8315b728ca28364ad2f047d374e4b192d25647521051455a5e2644bd5b0ada5e9a89baf25bd212ea3149e84bc8c822a8a58c9593918a9e98d2428884ca662a6017d7f4846eaee4b87723257c978978de0da28406c139490960be498484711bc9730c2b68896725e2cc99a6e11e30c4984ba66222a286518a55a3e2ae31a91a4e0568da30d4515b1241b4285454bc998c5474bb13525e12d49cc5091a5e15925e515232824fd5b159544a9893986484bb26686861843490a6a5889c822c572c52f0751628f8618812b44bc20c8124e47ca997612e9999657947)))))
(br 147
(br 91
(br 134
(k 8 19 0x55551232146968b992d10a123554b891d2eeab8b99862324859511d0bd50c474af25aa28bba6a14345c908a1ab24d46eaca2ee50c4645956945c45c9ba62375751430b2aae8e9311694d46eac208f2bcb4891050d2d23248445ab617a4849685b5dc56c6195e4b85e822d2125aada4631e21c5d4b492156d311350915a5131ba979761194742b85784d2261dd2f0b4a5e25e9691930c25a61856ca3a5a9785da324ed230912cc5298a17f25a2264893b25650cc52fc6d851ca50dd26448432a3215a3f9330ce2ac4b8911332324996912311e0865e8911622325e49e8b1123097664991591e52f03a9350a20beb491955c4bcad0852f5311ba5d822c93132166588dd1a41572c456a660ea24d1d2a4cb)
(k 7 19 0xa286513d50423d2f2ec4e45a943276589334849a8ab1025846e94d25a47c1175e4c49615144793906293916228d172ccbb94d2462ac9ba3a16218c5989323e1d42ed5b0932fc48c2cd1d29a50430c504b347c45c6da8e0bb12657a8623e23e458a18831264acaf25a479335142eca189312a2cc5f8919175145283a8bb2c53d02d58d18a5d9330fe18a0b25a8a56e42cc99a3e12a17347cbb24c19c52aee36c1fc47c9332cab46444ce9))
(br 116
(k 1 1 0x9d)
(br 95
(k 6 13 0xa35144752f0a332c9696f2ec1262ac5a89c8cb266a29768c96102ac43a5e4c85099614a28c479268681329c84e58d1471bc28d775bc51d45464b08851134343298a23a484464a29965851f)
(k 8 21 0x2a236c4b943015a17c9c9964bc478ab93925e59a7a2865184b48e8478a34bc56ade27a659430cb2724bca396514347450d5b25a3754514318627a25a2868cab6978a1a3a869760a495b1c41c4292265d9430ac9765450d2c4971b638d1729a27217629a23a4ec62986246b79412b499a3222e22e13b26a594a0951514b7986568a1a3a9086184ba462949993b434434628b12320224ac92d23c4d56956c998c19572650d12347417a8684c9564f519135232a48dd2ed2f0810894343151928c718db04356f0d230c9c84ea3a4849191909d14a1d5414f4464909652a22184e8d61c52749091935e66432ab613a4484e92329a4e498921112504275194cc4f49a94d2624b490890a7212314a8688b2724cc83161474b10598ae2648e8ad96b0665e4b29511664cc4651d0b321a8b90e5d9965788c8c31b623230c992c244d1f))))
(br 150
(br 95
(k 8 20 0xa1812699947156888a3a5627a44d231530994450d28246421a5545988d29ab28972462269e92123a16a8ca5e10e4489092f09ea8a11a2565a9668889ea4625e4484493d4351708b94614545d1d1563a5512ec2ae2ec20455d3954cb089c95713d0652ae9caa62a674810e99afe56d614fc4bca78a9ab6a38a3a56888a491147402c9469f8b30591ecab16e8c81763a57f27a464ada22484b19551224ac8e96d292a282ca5a45f2262248ca5e0f62660a32ec5a442a8e978be44d7f2c64ad0d0a4911089a229c8e92044bc88a1a10257a2e6288c88e91932c9192f29a3a432c23d1914b23297895a423a55312f5bc475132c20fe2ec8e8b32ad1f)
(br 91
(br 139
(k 7 15 0x2628e8e90d62bc8c8205572464849791115e6293d11d1d224c8f09c8811d24651f15e3f90d0592c45183084c9023144e51d04316a9091916f11125e30c08aab842a224bc9913d5a430d1925c2142ca628681e49192e5a42c51909732c23d312723280af30d2f564a8931226484658909325245251d224bb)
(k 8 20 0xaba928e899a4251c9a8e90930a784295329e4baca5d807f264c325c998a9827ade5d87b31452a220ad2ec30cc527618a8e8b10bb4c44495e097444a992b29a2cc3f94726a3a415258a3a5444489323c0ad2b62bc5998a2a42ed3114a4f5110aba22ac857a768688693d02449711d15e588a507f44c4352336d570a52463085590d28a9986d88115651886a9611d2726d91911915e4cd0d31415e61921224162869550c506293286ad22669099916f4e41c5132922268e82d49093917a2b25883923ab291329221a9e85a8ab26a8c80b21e50d2149c8264851568894923a46452431314a892e09b8af5a408f2bc51ab20ca48ab644c2eeb48972650d0bd2044844395948c8e9492246f48ca9a5da5e16212f0ab48ca687f4cc5988f36c23d4b18622430c9706292e4d4bb26e13725c998ab9560d6b194b44c4dce9055a6a4bc2b48f4851f))
(br 87
(k 8 20 0xa92324845d9410cb1b6568618db4e42662668c996224266204cb2b4554c50c54e450c1fcb305b0b4a1a4455b21c4454504c92e5586294316613a88a4227a15725d5b15b484c305655b28a8688898a91846487132224445592929997619616f4655b332594b0945474a882ca3e14525cab8a523a2ae25ca908fa923b9390850fe8c822869434db4bc2b22b65d84e8bb15b3144e53d14a8885d9554842a51d2a247d2f2669b8465110c50992d209d5a466d1927a18ab8a22121554b1ab2524bb23aad8514cda2224c6292b27a47454aca18a18a5da7205e966978c354412123a61a5e28c6293d0b24acb1043a5e2ee4e4c347c1665d84e82992e2cc871521764c8569861663787b14a232474b105d8cea928e92f27a449968b8e3)
(k 8 21 0x4744c85495a4e430ce90bd15a8c8908911d29f8618514ab93a658b514a14a49a7a28c6745251d16a23a518a98cb21432c4786516a28c4bc854642a64bd191124dcb2aea2ae4bc4bd191462245153d2a2868918899321a4464932b426a8e847a7a4dd390264b4ab64e45704f2ae09e4655b2721e49d2ea1194d4390392d49ea225d81422b4434a34bcbb16609093a4bc2c87f1424dc409762d40648cab21232ed390f626c5286190d28c2ecb3444c516f06326a44c61a5e0de4e51d0ad06f4bc6296626a31452a1a588e3))))
(br 95
(k 7 14 0xa18a2847a2228a978ab047a22bb96708893d2650d2ec4348911113914d4bc5d95619417d0d15b4744e44ba2662847819488939296a291a264b18518e60da578c545c0ee4c8cb0cb19c4b84596e11e15e528971768884c8b70ab444658445532829e8921264fc444ab2662b8524b319424c6184b9d2149444ab0e91344a85599639852c9c857ac6a289f8af2ed1713944d1f)
(br 91
(k 8 16 0x2260890892720feb1a96116498b147ccb010ca8a3e4448f12619c8698623a47c2325890d30caf1460b287b23a61cab2a63f90d25e162578a31169982650d09e94f2de9b96519c2b6a79513322193311612e1168889911e504328a9935464988891ba8f82aa4750d2ca54c8b0ce47c99a5e0a98a2a86a891f10c544671ba4f517056c991114dc8b8ea061a5e4c911256b28444754f42641946184ca5e32c5144d49950d5b09921a9e94d224264b2a661324d445c6547c10a8c90d1351ba2b68e94d0990892146ea1a04ba5ead93323e48d1955425e4750d594b101c4752648c9352220da8b91f1ba0d228a3a84baca3295a5797609ba221114dd2309baae4494d2ec32832a3a47c2a29ba2623e4cc4bcab4642b64754545cc5)
(k 8 23 0x2942b88d24c4f44c8a90f62345291d2745e9962d4b189b0749111cc2a49317a23c4bc8e93a6189a96223a518a881bc618ad54430d1f1ba4f48f0ca0fe28a2d28893523c9c92f143194194cb1ba9f80fa4ca2226a0ea9ea722244752f09322621ccb0a195aa893a5d85d89c9110a22249d0bb2b65449794613a5988c8ca62a2e2ac972660b3aa63752f2a23149b825c1ecad4f427a4442b53550c44430d454e456cb29392a6979760931865698a8b897a660852ec5349c95a23c4c856a32186186889661761868ca5e0bb0dd4e55706e976478a9ad60c35152f45d1f1172325182c89d22e0fe1ec4c8a52b441810e4c88a194594850d2132379760992ed51088a5e9988b9121761768c85d906589962aa2c42722244d52f15a8b8ab15b25e9b97622e6293316a8e843815a24630c8f23aad81d55b264ca84392313230d85156979452225d8930c3314a893d434af)))))))
(br 135
(br 90
(br 113
(k 1 0 0x0)
(br 109
(k 1 0 0x0)
(br 116
(k 6 16 0x22212f12954c23d6509a1a4870872c4bb11127c1752113728e5582dcb102fa5263c3894902d23e21497a4215b21c4da222225e97617d2ec21d1117a07121c8995622290a7e1422f49d25c2c47b4b4528d5)
(br 103
(br 136
(br 153
(k 7 19 0x3d90e10e4184bd79254ad1631f4a58bf07d5d4a4a6a1b40b912a3d92f1aa9a8a49396344e4a2a964e820cad31451450d5d1aa5d4acafa0c7ab64382693b106ac82697e28a2f8ac9294dc1ec9489d2e44645c8610872a4ad4b41a43d85954325a3269c9772b604f8f62ac38a325bc64939152a2ace12a50c5d09d04e8af156b38f63c8274870e60f64a84e8952e45745795aa58a596e29651ca19452722c29aa5e14746c1d4b92fd1d05647b254dd)
(br 161
(k 7 16 0x19904293e96896a5e15ac495d0a5ae2296b78d997e48457d9b2760c610d2f0ab1392bd8347448579097961575470d0ac246d35155374474aa9353544e49893725e2ce4dc19257a5e1cc25e9b939664b193f12f45c98a8a0f26a8bc9ba232968a297e56565)
(k 8 18 0xf607e1ed1d27c4e8ad09f254528b38fe030a3a274368dd1ec4389695a1ac3b92e0971ed5704d4ab1e42dc2f97710e355191196241aa3caf21244644a92110e4b8968971a45948e92d2bc0624387b0ea1aabc9721214b55920c23a3d896aae12e27483083374558c60e61924a81cc71038a6a9089096e4b4ab014d6718c3b92121c023aee2991759c25a1c45323a56ca48dd48415496929256374988ab9371ba9a89ba92318458971421782e8ee26a358f611d18cc18ae921047514458dd1aa3d8af06309711c5784308c1ec2f52c48415a1f4551615746e89d9674b421d8d1aa9488eb32252375891351aabc80aa8e93126abc8f22baa49061294b44a5450ea5e44b4514795955958c25a4188516e374bb)))
(br 140
(k 7 15 0x55c25a9a92e25e26a2e69489aa3609255aea2364a420d2d18a1568e8ba2522ea55897929574b68812363896e13523e23a57840a5a2844d51b2dc3989d17251539064d2f54c958172d09314bd3504ea5eb785596e13a5dd2913325a484649171572dd4512f26a9c85b85ba5e2766494b23e2761ecaf12d23e1565b8af1742dc9882752d4bc9ca6a8e89791313328e47c57a6a8d81224e8579022ac949060ca55c488e66295a296604ab8419425bcd5)
(k 8 16 0x54c898ab96e50d3503d83d87346c5d85b8c8aa6ab8831654bca1a6a5682142e93546c4189aa26172a18a50830872b420c3290a2b6899432dd2d1ba0720ee2964d55722e2e8c917d1350a144c9b94716747cad850d35242bc8bea629c85d88712e5483392d1391ec9d8584af0e45594723e5c83b89f10e2bc1dc9d11a6495a22654c192a98ae15326e2b8832269c8a9aae09ea189497607115a908b117e28ab09130a112eba8549491493252f0198c954ca4a523280951ac630a14cd6307b06b2844ba262bd1b08b04aa7644c7709752444d2d23e0f25782a2a1876489565b84d477142296284830a955c1cd1f3551d)))
(br 93
(br 110
(k 1 0 0x0)
(br 152
(k 8 22 0x4dd172ee518bf1625cca191356c9a9332be2720bbb069694b4445ea8e5445442dca196545c9ca422229482528d9434d55d04b5832ea52d112724cd5502faa29782ac22c4848305726c4796e368484a58b113653d4322617c870ab1022f426c6911a15c3183b8b731e18c8728c272444a327c5f821c398bd0ae0cc2991e45c1cc9f0c644c9984382f51127c5f933252518a225a2b42f517024a364a4b70490272e44e91b27c50c8f09f16223cab25d1d11b11f2529a93914b1654b45fa224bd45)
(k 8 18 0x28c4b5472ae12f2b253cbb87727d1117c4449482ee88826c8f266979462b4a987328644c5fa5a43888a2e051c8715645d1125e96a8a0be11127c979374d45ac9a95f27254c5687328643851a2e908a2827c55a5a4d45b52f09f46c5f15a62843888a6a4b428655890855a5a51c28a96a32b594644c4a446c21cad13a1c4a888f4741494bc21450a72a39171394a52d2b2151272124429461c44748f18a4082342ca4385f15627d2d09f474a329613e5f854d9f4bd1112f11929222c1a52d15347d1d10a2ea5e8389372726288ea8a23250d1712f23a12d112dc2dc45caba5a0b94b5110b74bc52d1d4855b0850721469784d51b26e5249796e2361a45c88725e45cad09a89205196e4bc28d1760c4f82b6d9a5acc89aaa60a30e42497a9484b49f1062a628c872e5111350c1a522265b8189729789791e16e5682845ea52624bc95746c124274b94451d5dc97)))
(k 7 16 0x11654c8d83d91d11d13346c3e88e9164644d96e5544bc2b64b88b13651c8ba3696826a8b8f63988e82dc8b1363184f8e64796203d96250d1d35412e2dc7b44451828c9f08523616e0ca4fa2211146ca325c46c518e609f4fc438b726cc5))))))
(br 87
(br 110
(k 5 12 0x22211133c25e86a526589111136c28613150c9a822906b299e2c4949452a69c8e3)
(br 134
(br 141
(k 7 15 0xc545c9a8831560c52c43152130c45c61a3a13a6585da5e035aa2418a08c322e4d49798a28c5896e22e5f8a509d2ea56435826e26e39ab60a51cd632f22dd414846192f33c0978f267aee19e5b9370ad59c5049f8529624742047932c5186297e998e3)
(br 151
(k 8 24 0x2b4850559522144cccb0e210e1364b533153214a28438b2a66a195a12d2148316530ccf083152448ce8a90431064296209f8830de575651b49a93106f19e4281accf5145144c93110c4b9761e40c24b84494a4885749394b12e9981dd3310c174bb16205356c1dc9394b12d2ec4383b8f610c1ec4b54133c8ca664c88c8bb54c4cc8303da660a620c4cd3533cad11e14a54c15d294a58c932cbaa669484c49393e51821d35252324c314b096a664b9b64e85d8968b72243a8519622b63c86d93a5e85188512e4a49995b043a5a6784b9762661692324b8b0912968a52dcc5041841858aa6ad8a994315a629762945f84d8852ee0b72b48313a60c1b4568ab1522646594329426cc933c4a4ad8cb5cc06290a5b8991432b4bb14a32c14c60cac906324cf2e6218a31591292dc64986908e3)
(k 8 24 0x909570ad162679331865b81532ed432b4618e30ba19e588db17e428678c210a0b4906a1a423c8ac855cb74b56105448950c9f9220c3136679520122ab976b484855356c989292665b85f2f41b62ad570832ae45d5b0e6314998bf25238ca50811651026795b1924e821450c3aa42184b08db1225687f13a30c449291622945f8f60172a895a13aad976214998791122fc58a864c8368a1856aa630cb70bb5845289d1624a47191e32233c9888ba9613e648db24217e36c27457ca94a48b85499e50c9094a1514d4a58db5d42e65446d8e60a533c83176ab859d6119e25c9098613a50cab89494133c584949b65699604498a4cd4309d24e949570c52fc6d83696e38ca3)))
(br 142
(br 113
(k 1 0 0x0)
(br 103
(k 8 19 0x2a29a89099b4443382489c8418418ce8887109f30c2b8549562c4950831eccb1512ea0c49295d57d08325eb09964e4378ad943266888ba2420de1ec7707b12e5c9111124c8c9041827c8359c398bb186888672a60a60aa418c31769789521c0185831bc14c9f20c5493a1ac2ce1443326c0ea4186d2362dd530a910661820c6f186488144830830ee30c26e3d9522ec2726195f09d172c192909d67095244870bd87615254c1cc41a2e10e4892a0c921c8893e0a945c4f8d6a582e8a88a91331849ca6a2dc222438da1112724e9192541525b9351ac56c948952441acc94bc5444184d8ad8adaea3d84d92a2ba9d93550c10c5444b93920c649352c6c196513717756d5312f2369489c86f1064a4c3484ad0224194830ea4f8aa8e25744a84aaf60e23ba2206f1324b95d09930c988888f646ca891f4d427c4c9923c89484881c4c48ad1849ca4252c9496e1cc2dd1b0894441cc6184a87925e46c71274c5)
(k 8 19 0x1122aa998c1a964849d0ea2dc5891f56c56851511196242194b70711d41124c8cb11e2f4204888cb10c5b84eaee08c296a195a4cc26a2dc871022c44d49d20c6192e5d82ea25e30d2909792e2c49ba6647c9093a658bf1ec4442665449d12f4e45b92e106568bf2542b48f8b126616b2c47524223e2c4c31511945b82b4a19734bc6189f16e2ca06f1b4ad09d46c1b4b719415a2eaa1a5e1965892d0f22a9760bb1862b49d23e48535065861a3e4cc9d16e1e49092a186444bd17e9881ac0f252d5b03c89156d212dc5f85b8ba1441acad2ec2f85594630cc5)))
(br 150
(br 98
(k 7 14 0x22230228c6041629492e90b0652446d1f2724fc25d1904645b5391694a5114bc2ac8d84b9432b42b44ea220f20e64391b225212ec1565188f98621cbf09122252846420cb72929093909095a5849c82b48327218445a2221487121104484790852c4cf)
(k 8 21 0x588236429352ae0d432ab22c408956c8ca22514225292ca5452f2ec4a456c3285d51b06a444971114fc20d312ca5d91f48408544493a5230ca195123e5f8a31110c210a519b6021432ab64a4892625d898a6647cb71c61861324a44191914a4d42229a81064ea22b284647b18666cb5a52544514ad95155d6716e5d42e5432a6504cf0830660bb444464b71ac618a51191110a95944652921c30d3733c2522aa4e99e2e9514bc12921c2864b96e4fc17441a2e5d91f0f61294fcc314a08714c16c2698656c26cb714a15b252978c320c504948732b66589b883444724268a099660426a2e9812e446d5315720d631a131a28a888c2a824d54333d211460e610e36888933184444cf06512e4289a899a7e5181ec1cc9732c4cd35274619b638cad))
(k 8 24 0x14b17e1c6518b70e24bc21446c244cf1124fc4fcc90b72944e8da1342fc214bb2f52108109512e21cc30bd18606f2f48921421c671293065185e96e29421c13abe92a1863581c49d0f4cf0a31865fa220714444444848f9512ba44888a362fa5b53f30c25c67a3216d4444397638c2d21b6554328c92d29483da6655c979432741ecbf16e23e5d8989110e223628ca192f2664ea3223e11946c949862365d93116e28ca192f0b75952113317309518a554c30ce1ec46cbf1469089096e4a5512f411f112d897a2149889a11125232ca893a0854a45188f84d93125e5642248f2ec5b9432f52104497648838c9d17a2451917411b47cbd1c652a6a1431212b69c8690678b7484485552c214a979374a42944a49709b039274cf44433cbb85b821ccf13e1a45b93b20d451868c98a568a9)))))
(br 110
(k 1 0 0x0)
(br 134
(br 101
(k 7 17 0x12904e9464cc15144d6909f5ac970daa3844c9d15a12d44d3f22e9786309f2dc25c8baee16b49c2f97756c22e22ea290a1469789696e1d4214ad12f08d45ca914348423c16144ca1a8e4f851ad618c9d4c417c0652742b48511a3b86f0fe25d130e655cb58632420632d62f9060568851dd1313525c458830c65ac18c8d50ccf)
(br 141
(k 8 14 0x3a85ba8a16e48833c9b0cf62ca791317e2dc851511511515cd350a8a6a0cf274418912158515b2e620c5f93751428a2145faae468a2b020c915a4889d314a107716e4bd2114509712f0b119ed090a0ee4491a2822ea2e8810a396b5a545274061a264bc9d5a4584a894726e2dccf1c69a85045051317e4bc9089a8f2b486d23262a5a01e4852264f8a101d55b28a5b9220f24e81cd5b23c890448e323c568b70a3aea31427c51a8a2829090a28813c890852263c8429132dc44c2c94609e16435083464464ad25cbd)
(br 151
(br 150
(k 8 18 0x4a4970990264c54d45b8d4aca4285d0c51b42fe594c50c544c5c9121325f84491eb482664c92e4683b85484b93a328a3097314584b702649d0c528c9716e13e2dc4c91242ab613e4d409a4e8ad941266429322fc54cb995b286478e30654a45a4a096525262a7e0c34fc2aea9838ae6232a193317216e8992e568214ad1121741625b82a4ad2144c84b594132a3881274306428bb93a26cab88c95928e4c8b75540995849d16e2e4a39194d4cf04b82ac9728a5688f05a52925c409464881c48f2743147904491e2e82c8438f22dc5889d1121124f89a8be11230c4b97723c85043b6225c23c484948e2314519355d40de1469a93e25c56913186224854fcbd)
(k 7 17 0x18c5b8ad89d28c898e314527e54c5149711222e628cf1c60cf23433cae86f0a0aba4d46793e262d882fb4a25c9d19117f2344cd412b25a4275375142249fb022ae1957505baea2ea379ab485652142a42a4ad1650ab91e1e48c91d146ba8a908f2e6a285692e4e84e98a50821d5b1060de6181757525220ca318a2da4dc9884192e2ea20c7196523a4785954112490a8a28a10e25c899331e4b71212b4bd))
(k 7 18 0x24425c282519532964898a1463148515212d5046d05190a988988a92b454cc18a91128985499e23211e12e56851aae11e508628a96051705186f2e644c4390a618ab17e1172749f025c8513e5193211256498848aa22a4b704294613a16256a2e1525b8ee0971124884dc4dc97514388892264297a1412f461a42062a8ec28a396b594a99952ea554a28a39330e34fd354b41212a4ad13a1472b45ca5a15a3889933d43))))
(br 142
(br 98
(k 7 15 0x2dc5692113216c151485892f48f911097a224e84c848a521843c9114b57725c5f93908984f9462648888d9d225a3c85b8910f213e3ba424493913926e22e16e978a32441c48b12d2b428c16e489422f51b0bd01dc914e52d1842dc5693913231a96a42444264242a9897a968893a4b8a384b946444508ab2fd5b)
(br 94
(k 8 16 0xe90cb1d24e8a296e12e4b479097a521e5210748ca32c8895d25a1c41a84baca1d4895dc27454555074a4212e3a54501c5554842751b1413a48905552f4a4a48aa9653a52d19446ca886593a0e29689495a3a4274248712362b4224e90b71d23c8ca25a2a88a08f1d24b86590228aa383696e13e448eaad9350650aa93a7491115a15a3684e8e915a444751110ca3c84ea6a9881455d454d5525d770490e204d46c52d431961554504914227c6589d1d55b26a0bb92eaa821d29514899212b491)
(br 78
(k 8 16 0x378194a286e49c5147727c13e888a5a5e1027490ead9121d49a85541447521c16d171474d40a28b99611a4d4588c90da3b850986162458a881dccb1541d28f8ca11e32c749211d49f4c40811d251427ccb1422a8408568ee1d2658ea0aa1d23a99744415a3b8cb19410e2acad11e2646594551d5b26a26e25aaa89f15630c2924b4abad63288f92f4d432c9aa8e13528438c771968ba6225a2264f89790e0a11543aaa619427d3507113223c4cccb51c32d170de1d255aee4b89c8444a5847d111426182e2c5570a908ca660b64ca220ee258888ba13244c26e968b6524444714d42662ca96a6a5144d09aa3244424929152508c94bc4bc2aa5141dd1917214d2d0b94bcad0e25241c49084fa5e88858889a7250a862860ee89844d33286234a392e0be419961321421dd350e22424bd1109aa262c4cb46ccf)
(k 7 19 0x11a3285145089b33c45865890848437aca28aa38ca28a3084caa230a58a5a44497262025a4bab6328cf595391b41d232aaa177196949512262ee1c88f1022dc16e1948c88b88725a3a54525d5b1390aaa529684c85baaaa8897a361962e99e4882448c99e9a8749111d4194186132898fe21c1d49b0aa6788f0a222ca9))))
(br 94
(br 79
(k 8 18 0x1c55445ccceaea4a4b6a36908baa5e50c1e51105d46509d314711221215d4275112621a85d5210baa429794726a0f25b91312150cd88485690975b4aca2232c1c69784ba364c454ca1959262d8911464851210974445b9d2968485111850ca4642890a2242746148c83ca4213f4a44e91e26c4490a96825c2745f122518b711210a4398a0978be6285253f48417d6d2323884448512d2224e9d2a284b93128626a129484b6aea6152d04ba6a62862a8a12f2360b14b5b1214ce8c50c5514c4a320cb2da4c4949214d51104ba5a74aba09f9465045ba8a1e4988a2a320a33144453f2629088884b83288f22498a421541c4911192622244b93a12112e97851d3f16925cb79312b24a51112132c28cb72152d09b95118a969273a555)
(br 98
(k 6 11 0xa2894a2210e10a88a3228a248908a60ae4a44452d1454641f4ab28c12f56c4593f2268c937129444ad25c0650972ad212dc89)
(k 8 16 0x10a4e8a315a15d2748b94b04ea22618b11454a48f91e2ac28c9496e244a884fc545692222ea8f92e22e2ac7700b728ac1906a892e12e5189d15130c55a622a220c25e618be46446d290a20a6156619432248f48425c94815a47a42097595190ba8409d2478ad0c2aa8ca28a4c44b8614442b423c9d08f0974bc444e915425d171dc129514ad06f1868885192115a24223211294a2210656a8a478449272920de369d22282b4748ca154b703786191e97812e61a5e908478ee18c30c4b91945c1bccb09705d484e90972824a4b712f11725c4c4b706f2341e4c30a34cd112142aa5b4baad24a413a10a5892e8c8a39290892524ba229aa5a146113544b7089242888429214a413a4ba32032a5e25e428a895b55c98a4216e1c62b45b9651551c52f4641b416497085184185311122dd114b487)))
(br 86
(k 8 18 0x11119e174988911d22a45b888843888a7e3686784e92e0decc8889325648ca4213f2324bc6d154988909d2a28989532862420b74852f1622743424e8ba6555505ba4233d65226094aca589210cf4bd191132aa748ca1651724dc618b716220c8f054cac96ebe8e92324bc4bc5b5472820d2908e95940422e43490e8892e28e4444844b851a228b8545212dca0a62023d192dc7189d0c64b8588de13a888c310210e25d3f11416c438618b74845891333c44410e888a18e31bc8992e30c2e4cf1024690a094a2251c9c8889394bc60493a3211a15c485111294bd450b709fa722644849d445370b744c9731408526e2648f90e1844dc9b25c48818445c9d26651c5b865a523142a88f8439366e51904393a8892e252154544871021f4508438b90b2ada8c890a8a4e49493a0aa0c222a2267844c2c8909724a4971020de6e51908725e33d110a310230c4393f1724790a13254a5a4c535)
(br 154
(k 7 17 0x8d84bd2d2522aca197522290945272244b684b4a32756923208da424f91723211917ca190e4453f0ab85ba3e90949097897a5a44cb69455a4a4896a52428a1025e4ca5a574abad216e12d5a4979324289094612d2ae2fa7e8c82c8428c20e21ac4288727447c26e265694b48c9491694e47d44497)
(k 8 21 0x12104ba36ad8889214fc26e4b8711841c4890711e412f4fc8c96f17c8892728645c9b8510429d210a9091213250c21c9090a46c3b842a5e4b8a127417c4d0be94608221c851b4242888e9097464bf02524fa225248c93917ca18908514852364c89094658415b2152f4e414617c418a11322b8811560854849d4440b64a49c86d09f215111c4971210711462428d92e5244c88893e4482f82f9374a41bc5f91274a5a23211925c4b52128c4b5550a3a5a74aba16d1421e4972fa5a47491908fa420ca445ad040a22585650948ab48410a97aca25e4851106d1372a62ca948ab484899495dc970bb946be8e94b4b7)))))))))
(br 110
(k 1 0 0x0)
(br 107
(br 90
(k 7 14 0x9f89fa4617c8f0fe2fc54c1192dc7728a54d230ab22c9582fa7e9789782f8ee4b815c15d4948c5ca2e0b70408b117c5589b07e918974bc1772dc6d5bc8b8c605d1371d48f0d22dc4b91d0852344b4235492c422c4795611a464428492d21a45c9112b4cf)
(br 144
(k 7 19 0x5c85c85c92e428123122429864748694d0c64d448ca696e2ac67aae153525171234bc2da2ee3e90d21433d2d4dc15e4b5370ee1a4ad54407918ca327e11725e30c9912313516d4b52f12d45c9f9621325b8cf0a492e3b8912144443b9560d22642ac4d1594dc214b92b55b)
(k 8 19 0x26a2824d49eaae2daa486908d10225e5b98a149214af04f4a1164cc889ad256845c378b712212f264b98b712f5255104caa24684692f30c534cf0992e444433d4d2ae5255b21425c9f91915e5a44c8b92b49ea8a092292544469222e43e8b118aae851c85042a8a31456aa244461013461a9a4281ea7a1748e86d11a1f47903195b16e0da508cf2141b4234a108518528489089155510f20e40650978da2b9322e4264c311a4284299e268268790a3524478b70a32e406525c398319461fc85264b10851841620a34bc5f844ade4c85099e428fa146112264a12221853d08b86f0a32dc4488d08f30c2bc8999e1a430c1349929a2dc44a924293d2442ac5b88d0a619c8885bab21224c98a12e44c6785585655b5341352319e36818d59226428b92b52d)))
(br 98
(br 95
(k 8 19 0x26a90891889aae445972522b86715b09caf89f1574bc2ae4989f1dc53c8890d2ae4758709c94546412648d3f2844ac9a96d29a8889a9114b44fd0d0914754712d0ae27ea39560c093e8c97315e55c96897a1a4848e88ea460c21b4ab1231474a49359c14154c9319220424c6911a4bc112b38b328e4f8ab47c24c0b528c59a462ad1d0092448b312e4bc9128c9f14121451c89a1a9384c82cd1d14623a2492916a1b49308e8b552456c49a5a4f85248d0b3a469690a1668680e2a789b25c4485796614f1c49344517)
(br 91
(br 145
(k 7 13 0x13d0851225795f1462424444750d09122246444486a422b24852d6449c88e85e51d25adb8c914754c9cab621a0ec4d84d06b15e1748322c2449691924225a4288ca6a6ad494bc4d49e83bb4615e8691129e9b81dc18d2153c418889212722d46b14657d17)
(k 8 20 0x1fc57c578da0e31dc5f13e16a24229a8692d1b42f41214b54d1b54912d272ad88ca2697813d54d1309b1e54d0ba4d51f12f25a9b89a8b18c0ab690890a9e4a448429a9ba3a4a54515b4442a256d372142448ea8e26e56c8894d4b451c0da86a5a5444d45359b4844852b12107925aad8a10aa8e82bc4f0d244c3c8752452f05d28a44c9e84f45d4a41e52d2228f91227213724228a1d89089925e41ab644813eada8a2444b457aa286a2e0e25244188b2262922e614723a10a1694918c4444f63c484889131864f8be02d0bd9705091d4b5671b32965e86251d272464214cba2230a5e0834bcaf05098627c8995315e49c458830a10c252c5e8c6a784843b0329262845786d13c28d2f09344c2f4410a318f13d1112f1e41774851d1452724754104f9468888892123a978c69b89083893d104a491947c04f56d4f26e4bc4f8af45c97))
(k 8 21 0x894444f4bc4fc9b83289925c9e8224bd04f25d110592223ba4211959c9e855a6e74825c9a9371352ccc09491232b627a424fc6349684b97a9e82cd2d4bc0a784b25c289812921b444ab64fd2127a3f84b84ea7a29e564b50a312e96a220d61460fe27d594b43c89693a4bd0d0b3041a9e2f48884c9421c44f0428994842cc4b946242214671ab1ac9f0419461e41e49909f2143f03a93f484508ad12155c2b660c9716a55c25cb344421435a1a1e47f51427c25c3689d17a4f427d0d106518ad09f1a94845a90d25a888ee03189487128c3cab64b9390a792d27cb307f0f24c83c84f92244a3a8b813a4b50d23a2b424624c1c51d25c419468b8ab1d29382324991725e27c8527a13e13e20c55a5e24c9d020c9d0492ac498e233824c851744884e52f12615cad0338c304b93f24642a2e4743251124c1d52f04984990a8b85e8c31d4571192222444486b27c4dcab484af)))
(br 90
(br 142
(br 103
(k 8 17 0x9092d24c3ba2e17c25c1dd171425684bae657c5252f0651c460cbba2213d24c1d51106e1a4444970911dc898ad51c0971c43b8ad4444989c97514257449b1e126968969629b814f62c909635243c87123c5688884795224d370ad1a423cc9047a2e4442f972ab8b094b2ee0e212e5fa8e093525171210d25c86651144c2660eaa393d4445692d08f2852f19c18c2924e54f2ea55c4ad4726e5153d14f0e24dca4a422924dd2f08f15624c388f20908ee4983b44c116548a12c4b7)
(k 8 18 0x4b8ad92614625a0a25f8498c90c64dca34c411e4e45093e5982b8a991e27c258930692e49706d03b2cc5d45c11e0be348a497a4f89319c0b30be4f8bd28c7103944424cad2462ac13145cad9132ce17c20d7728e2b64f4999130da9b95363c918242ada2e262a99572ee51c27c518be0974f4194b149c91ade25238c9e9473264dcb59132a62924dd310b126ea688995317c25d770b3a4e91a9e06d49c4c5170aba6e2f893a46af855c9b13e2445245492d06d22c17c9f1a420c2da418ee27ca305f151272988a9a464dc48ca6b8208317ca328454c56d3144426c488949422ac2046127a27c3a8a8a465e85889f17a10418ca122e0fa204a3157444974bcb7))
(br 154
(k 8 18 0x97a2e13a214cf09127c47cad1461672fc91ae6908a10791925e949058a42172564cf15128c45cb197e51d2d24e13e484135490fa4f45e897a5a4dc8b8898912562f4a693d47c4848f8b125c4dc8ba4623e6796e15325c23e9096e4fc2dc8b99e23e5f94724e5252904f49794745c1c85f27c45c56c4c53d4bca684b85f47c9596e12e17d3f0a493e54c959132cc484ab8bb8b34bc8999e2ae5fa2215712318b2624b45f19e2f4b74bcb18564cf1452dc989471668f82c56325c28e67a2619e55d3f13d28c4444b48893e47c4b4cf2fd191670bf26e4fc4d92e55ca392324e2cce9)
(k 8 21 0x5192115c192978a493147c47d2113115c3496e04912e4842cc794449493e2521315752f4642dd271d218b5c4cd9392c24f48989894909b2425b8ba8389511669093e4e4a592b27a8b827d2f0ba2b43395729648c2dc544564cf0cf5bc29267a52cd848c370cf5444585f5fc95a42a784f87751c2d65b9770b7166979530b718c1b4ab1260ce55ccf47c22e5b8b926256c2f8b34dc28c5085891e47d2703599e07f1ac6792f13e8b8b109328c899271210e24dc4a5170a34bc8996e4b84785699e24c28e9484ad4749c684534b133651c94a5e4c44bccf2425ba3224e4bc27ca319e17510a8b821458a2e9192f09328d212fc2263481c49096e2352f09727c51d2b17e2f417a19e1ca5228433c790715a4cb93904d2a45ca2e13a4e4cc830952166ac8b90be9ba222ee2cc9b9273a52d)))
(br 94
(br 91
(k 8 18 0x4d4898792242452932a1b49e84bc42a6aa888e8ea0af0d24488b92246415b45c8e91f5d48c90d1d40d5310890d21961c48b9412da2da9b9194d48690a26e9189e91f25a368ad91d26647c4d52d2524ac86a5e9084b89aaa22a29193115409a93e429124a48e82420dc4bc975d45d50d12155c8c90a151485954b44d4490da12e3a8ca0518a3a5e1e52d21455c6527a18f5649e9471924bc8891f2524653523ac2845c5249ea5e9683ca6a49c2144bc890a32a2248428aa3250d23e25a49d190ad4741e44f8229374bc4f085091a926748c8ca5b45b49887526aa88a8a1a26e45d3d0610da464ad48424e4484327a13c919210a6a3a29290a5e2420e23ca6e47c484969190ea2148f8da29a11e2492923e4641247515a2149724545)
(br 87
(k 8 16 0x9f19d6706d13d0e2a284287116648a4e08f1065252f25c25e47abe24630c4848e91e15c48c931512ad571230a890a10a4a49ea8a4cd2f53c0eaab8aba8a2145244192e8881d4830ca49c4b8932b452c9796f1354f416956d350cdad258d6d13532494897a5a262a483a8c690a32456d352c6a2a42083162448428711063c8c94340930ec4191e1c51d45c24c4344644cd0d5144f44f5172669a89aa4e3884d4fc2429e827a9aa2e16630c498ab5148f1592b4428908855bc4bca4897a5aa888ea4e4cd3703890a25e4a456856c558ee9aa424dc2ac97a7a04ea7aa29694451f)
(k 8 17 0x9d0909120ea4b890966155450e913728a112b195904baea988acb4e2d257d7709d2cc4f533484a39194d40e90ce1dc9baea2cca293127a909470854cd2d0908cb5d48c9452444348884f23a4f435852d4506e1921253d2745885149d10a5180e259a8a4d4658852442443087918611e1d4889660ce5189aa6211242a4225e1629696f1114f462458aa205190a2c4968890851e50d5644f54905a4b6a6aad89aa7a25a0ea9ea8a9089a85fd351491064bc9fa8a29e65a4294823c488791963a85244914f2b44fa8a8e92e8b813e9a8ba89d25a8681c4b326223a4ba8a16319623c418714348545d27)))
(br 134
(br 86
(k 7 14 0x2a49388524224c2642649787511a2c4970a31624284c9528b8979862ac464968514592142a8a29222a29a848d350ea27a909525b88e8c0a8a444144282b49334d446897a8a2229085152126a329522c451436a5a26a2264bc3b88f2a45c9212321425893a27e2821722dc3344c44c545211ac504b1214cf)
(br 91
(k 1 0 0x0)
(br 70
(k 7 13 0x5444b4bf2ba4842b69092f2261fc9699e17e142214cf22216610a6795217e25e67a5a09333d215d433c2ae8baa22ea4b439a4249c544ba92d2fc6512165409a5f8518218b92fc6190a13250828c4c8225176648c8b94b4b993e17e1cc4744fa4e4bc1e4b332c1572b6a091d4845b44988f2fc4845f99628455c4c8cf9969e84d9332c24f4bb8c34bccf0750cb2fcc193344545)
(k 8 19 0x15c53c4f025079444358a2893996248b112d28c2249127c32caba7e25e27c25d111bc2e427c5089eaae24d5115209332c88957142a291e0379229189f0aba6a26aa296f0ad9321d43884ca8a1451e4548c932c96a7a8b81e5172140a1514514c92326153d0585454f56925a194245352de21432c42a6638d2f045d574d4369622b69095e0a1214a681d5450974cc4cca2aae1b47904313c174214888ea2ea32cab88a194ca856d5725a474888c925ea2a4213232c1f456ca091e1dc338a28a392f55ccb1d44647105d1553d0508925e41e454a7a2a6a284b8bfa8e0cc51c4f12f55c4bd3f2a299a6a1422144fd351922ea4dc5044d51151c4b861541545691754b432c648da485130cb10a4d4969212c4cf))))
(br 142
(br 95
(k 1 0 0x0)
(br 78
(k 8 16 0x2cc1464f86489732d4f14f1bd4531e196af96f0cb28a3241dc971429786592f2ae524618991921bc4984b8332be9a8a123c514ab8a11963a81bd2f1964442ea22ea88c7a86908a88c1a5eab8ab864a429e8e30ab4cd3512f222a788b9351511514d45592d55d2705748b85ca5a9a93956c939334dc26a194790970b311e3c8378570da35a2e09e244c88bb8ca55c45d2b0f21669ba5ea295e0ba44c3c82ea420625c46f14222e9c8ad8cb2bc0de9b971444444aba5e2a2b980dd2f15d0b15455713744c5dcaba7a27a2ee2e44b95f12d31e9b8bca220792a2505a9262ab8c956c9ca4228e2724bc3c8ee4849e9574cd3513916225e998991133249e84d53315211a4c8ea12f544651544aca4832d5b1376048892d06f524195294841429b94958453c6453725e11756c7952c1e44c8908791d42a8ad04f32d3d514cf)
(k 7 16 0xae95733c939170af07733c2ae3792606f2bd172e690853d570752229b8958658b953c48432c97af26645c9334dca389e49c0de0454b5292725e49e85e4cf55d2145c1dc2bd2f25659c25a9795b2dc2a448a4e15b19e96a2e358a31d2a28245451d222e28648a7216645c099484651424e45c99e2ae484a0a620a115e498a2548308b14b535)))
(k 7 20 0x18d2662d222e948a089195233c44c5dc6196756c9794323e94b0a0b2ac8458a6aea5c8bab4a9099508f28c19e5b9620a6a5e5b8c32628c8e90234978af1868b8b729a25e0eccf23e948234cf2e42dc97851d2933d1106d2a24c89e9211114bd592d20d68c8a31d2a2824c5792e0b12a297897a4249c0d6504971228f9231525b88b91f2cc2b6199591722dca191914226ea893328e07f4852f0b94a44a51311709d4bd1133d35)))))))))))))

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

private lemma redAt {c : ℕ → Fin 2} {p : ℕ} (h : c (p + 1) = 0) :
    Fact 238 (cells c) true 0 (Nat.shiftLeft 1 p) := single_fact (decide_eq_true h)
private lemma blueAt {c : ℕ → Fin 2} {p : ℕ} (h : c (p + 1) = 1) :
    Fact 238 (cells c) false 0 (Nat.shiftLeft 1 p) :=
  single_fact (decide_eq_false (by rw [h]; decide))

private theorem one_case {q : ℕ} (hq : q < 119) {A B : ℕ}
    (hcl : ClosedState (q + 1) 238 (A, B))
    {c : ℕ → Fin 2} (hA : Fact 238 (cells c) true 0 A) (hB : Fact 238 (cells c) false 0 B)
    (hs : ∀ z : ℕ, q + 1 < z → z ≤ 119 → c (239 - z) = c z)
    (h3 : ∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1)
    (h16 : ∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) :
    False := by
  have h01 : (1 : Fin 2) ≠ 0 := by decide
  have hn : ¬ Goal (q + 1) 238 (cells c) := by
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
      refine ⟨rfl, fun x hx1 hx2 => ?_⟩
      change decide (c (x + 1) = 0) = decide (c (237 - x + 1) = 0)
      rw [show 237 - x + 1 = 239 - (x + 1) by omega]
      by_cases hx : x + 1 ≤ 119
      · rw [hs (x + 1) (by omega) hx]
      · have h := hs (239 - (x + 1)) (by omega) (by omega)
        rw [show 239 - (239 - (x + 1)) = x + 1 by omega] at h
        rw [h]
  exact hcl _ hn hA hB

theorem result : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H3_R1.H2 := by
  intro c p hlo hhi w0 w1 hr hb hs h3 h16
  have h1 : 105 ≤ p := hlo
  have h2 : p ≤ 105 := hhi
  have hc : p = 104 + 1 := by omega
  subst hc
  exact one_case (by decide) closed104 (fact_or (redAt hr) (redAt w1)) (fact_or (blueAt hb) (blueAt w0)) hs h3 h16

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H3_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H3_R1.H2 :=
  OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H3_R1_H2.result
