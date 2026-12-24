import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Branching certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R2.H4.R1.H4.R1.H2.R1.H3.R1.H4.R1.H4.R1.H2`: the innermost unequal reflection pair
is p = 107, the pairs inside p are folded, and 9 more cell(s) are fixed.

The lane-parallel unit propagation checker on `Nat` bitmasks (`step`, `advance`, `splitLanes`,
`reject3`) and its soundness proof are adapted from the merged `Green14.W_3_15` certificates by
Michael Siebert, from 218 cells and 15 blue terms to 238 cells and 16 blue terms.
The reflection step (`foldM`) reverses every lane.
-/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2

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
theorem closed106 : ClosedState 107 238 ((Nat.shiftLeft 1 106), (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.shiftLeft 1 131) (Nat.shiftLeft 1 116)) (Nat.shiftLeft 1 118)) (Nat.shiftLeft 1 114)) (Nat.shiftLeft 1 108)) (Nat.shiftLeft 1 134)) (Nat.shiftLeft 1 102)) (Nat.shiftLeft 1 138)) (Nat.shiftLeft 1 144)) (Nat.shiftLeft 1 150))) :=
(br 117
(br 104
(br 132
(br 137
(br 115
(k 6 15 0x14e2242744e499af2b698b2be1c43f85995229a3ea52252a1850c9d15257c578b696713357ca751c2f44e9432ba1714a499956252598a389b49424c53a728f8305391392f4a189ca9a29299857a52252598638af3250b)
(br 146
(k 7 13 0x13a51d291dc629491262460a73142a494a8e56d0f2bc2ad3f26617151c624574c498e28e5254313a16550c771295ec3065689d1892caa195e1292349f48d1f050d232921fd475345a4a38bf9430b8a86654c747c574a6a524cc10e25610eb393a2b4919452bc24c438ab9561bd1f3146444d93e2ca5351915d1672745d94523227c6592943d2f)
(br 166
(k 8 17 0x2ae2f5371a15c4b295b12903e95b29e5945754352498a1624654a8e59c29c57c2ec51c91abe538539365e8a3a92037a625d8d226253c9495727e8588509f152152a389fa165984bc0669bb2651c5ad3142c64d5b1474a41dc1288318213a9483c86a29c51c51d0b1644c49c919216358ea0692044e8a70b309142d4717c4bc53ace57a2e0af94e42c4d87f2f45b5494cc25e66c1574bc53af2684c6a6e2ca5cd1927e858468a9057a7258c1d4ad1675bd0b1431e4524bb48c42d5b15725e9984e49b0a71a499a2e08b24c1f4af2da50d2912932cc7)
(k 8 16 0x16d15e5745e84fabe095aba62859d3947c57cad11223e5d85e88d5949985795723e2f54709b15231c9f4bc0961bc2bc9347d371470af17a2ec17aa389f29d2915f47d0f1471470fa28e5598e57c2bd29065aae1390c515a29d83196ae98e0fa31caf15d51d1f147057d892b28f8a397a578c74dc2bc3146f0a750c4687708d27d0f48c2cc2f455cb31520ce518ad29c2f4b68811292fa4e46dc28c7f27e1466297a326b094e17a3b85e8fa14e584978ad524bb052895314358751022ec12a5d84389b314ad0b529cb284d8bb06f17648c9c8ad314bd06295f2f5292bc09b936468ab95a2fa294c547ca496d31d17))))
(br 151
(br 143
(br 142
(k 8 17 0x26c51ccf14512548c9d9372963184ec6368c26d9312316333d8315928e4eca58a60cf0a5224a913a28e558af28c0ea4ec4f8af2a451c9b99e498518fe15226c2724d933296ab93b1292cea2abe05d85d8ca3185499e275631670c71dc238630670da1e44b8ab13aca8494a933c33ca324c6bc52cbd1fc2acb09252e29982ec5489d33caf8ab17a918204bd0a5ac631d2b12b48c9295726d5103f81fc4d886174658a30ec278750970fe318b88872ec2ed2b2bc0d43b84397605321c7f0cb15a15a5d8c24acc750c0eaab8b3ab236a9d9430bb19158c919431571914ac931711fcb3aa227519)
(k 8 21 0x27aba1ac5192b0c71764a8628b52fe2559d5142ac608be56c4e417c33c50d2b574ce8c9196a28b51b42fea2aea0e22685586792228c65833c1656bcb889ea8863574b38518c50a60c75749324618eb3af62e2a191a2f62694949457860c6308749421c28c3092642c515432bc514cb0b78ee558578a345c49457d831264649f2b416a326192628b28c5296b18a397b48d5d05798a568b8833c94aba329575445749b8244ab31c948e750d252ea2e812918a17cd18b1a6e32d71574ce95151409e32238895891aaea48afb06a28268628be9c833d7b32cb0817d450ad32c0fcb511a245311451965255d2b64657d1f451c33c146679362b43f84f9563147394306b06350c4d9232bc33ccb514bd04b86315d50cb395e544738544a927c8b92b17a4e8658a1893196548c117a23c0fea19192bcdd))
(br 101
(k 8 19 0x25c9b8a18c1a626393b17a21c9497623a8caa256c8d81064386f1522744789704a98e4f854d372bc50d291465da5609b97617698aa2262af891a6a50c8ca1e09d0a32ed0f1fc2a2184c70fe21c3b8972ca4a44e92639c53c3064eaa22f43e9790b2ace4d42beb38275672aea8a1e21ebf8a889729aa7a622a255d4910f10f494bc95f2f654d3712556c30291a3a21e11e4e9314649485453523a5751b08f15d19d19d6445256f274989834d4a28a889d08f2a42a5674745141f498a6a5ea566787391912531d33)
(br 149
(br 103
(k 7 17 0x9711d26e56cc894909d2ee928850b7ae25a4ba9474d426c8d55c0a88fa24c4284d171314439475242e23eb229a89a820c9d3152517910a22ea4a8abe8928174b889d33a4a5252625e5970b8a4a64448d6f4d4af83229a9292b6ab91d5eca8aba2522a20d24a4a54745e4810a9232234ae8c524c65cae8a9252929594ec08128d5110e26c45c6b25251c15b20c9d17d2e2a893728e9a851d4557464454579474bd)
(k 8 24 0x19d0578a913aa88935f4468dd2ba11e50d2515133a8e8a484d5171350d60d24d95e525512f412e22e4f95d26e43d5118ebc8bd88b8dd2342bc54a3a57ca18cea324953b0a8a1e0438972466548b97d6743893b2b26f45244b81757d4d55b274274ad1496b4ba8be8c92b2a28b89452f4514ababa578a288d13b5745698e62813a57a3a043b3a5789f1122ec63a4a19749427692b3a18e5451d24c4284d857a8a24c8b97a9480e2a48494753144948717a4a42a491aae0a94a45f2bc314a48bb31d47))
(k 8 22 0x28eb292323211942d4d0bb474739290adac62629185daa222e85933085a62514a6a8629e9491d16326631ca18a7a4643c2bd1d4648f143374474b8965067a4639c8f062a46a383584198a878a18e712633d5b252928be88c8bb13942c5689133aad88bafe0a697631d1959c5e88ca36574a291d25248c28c2e89491b09a99e39c63ac6ad8649452c64a89a94d52442d3911b15329e8bafe9884650b50c6e82ad4319e4cc948932b639d2526c23c8b82724dab657c4c52321e4948c83ea3a679430cf04d99e4e464a4643c6eaa20c088f22e98a9a15a4e519131614ba8878c94d50b1254a4a389289a887a4aae8bd31433c26aae8679470bd2ecaba9a4a5310aea6a8789d95749433ce704e4af176918ad18a638ad9474748315d057a1e2ec9da4a1352448b8bb17142d4d1430cf4651d0ca95e45c9a8e725246c4d50f23a5e8dd1dd37))))
(br 165
(br 115
(k 6 12 0x43c28c4e4a72f44e8a910b2bc47d5509ca3e59826a494a730455835966a381dcbd24623c5391f24428c5792932433ccb)
(br 103
(br 53
(k 7 15 0x9ca3223a8792927621e988b19552724a48c90b53c1063e8b99232f4499251bb246052a2ea295d5e429d2912921c5eaae2fe126468bd24ac78548bf9572bcce86917a8e822535246a4a5612917648d5d1470930931c52b16148c5fd3b0a74e424caf0a91351d0bb2342baa8a4a10e29cbd47c2329c93108ca1e4745ea6a4eccb)
(k 8 23 0x26a26c24d370ee1ec9d2ea514464812bc4788509b47c4488d11f2441dc4ac9d91e2563384749147cbb095a6a5348f93732c4d48c98a2ae23c4888b93620cab0c523e4dcbd030211eb395231446a3e5b4a493126ab98538a520c5cc9b09b4cc4d41cd1d42c1769b88fa3a10b21eab96b0ceb3a321062a28e8ae91d51c2bc1ec4182f266ab8674d451c999530ec2394909347c174ab93611f24ca493f23d2b08f93a2f447d3f2a65349d88f9354a4cb21c63c4a4a38b3a2e11a11a9a8ab9522bca74aca489b27642c1244ad512ca42c9da9e04994e33641a565248e94d216ad855c8e88eb1e5252b2164ed3709b90f25629a5395e24d19042a2e5348e9292164ec4dd3123c0ec1528e90b262096a29191292744694e4ec55442d1d1364ed37155276a4a3e26e21ca993528e43c2bc8f94e2ce4184984e95e23423d1d4ad2509aa1e2a48e8bc90f4dc8c88ea3e23a4d4872a65349d8a791f23226d2332ca3))
(br 135
(br 87
(k 8 19 0x11d1ba478b48655570f6538ca91e438411371746585a51924a1869589da3e28e5cc2cd9510c4acb48a63584388f08ca1651c4faae32c928ee19612945c8588f2cc630c52d25944ec4d4c528e3589d91704521d2916926e858628f22a2494a289112b24a56cc50c551c9488ca16309062e64dc4dd0b2542b44a46b167594a390b10b0a8a3acaa3e0ee4ac7948c59485a8624a2162eca3a6e1ec4646b12562c6e84655712ab992b2d6a988e9232521372ed1f08595b574675552a24949493a23a4a48f9671fc48c16650c8712a8595b2522526194e0c34a44952310e62afe2622561354acaea526294315b4dca390b0b2ada2b51912910b5744f92b2ce8f84e8af8a38b342c5c51947d1d0c30c551c5591f03b8c691919494a3)
(k 8 22 0x3b93b07732c32c951230cb28c59a3e4f90b18a33a06292921ca395b29e50c9892326e2547755c10e51cbeaaa2344f9452be0b328c3d8ab28627cafa3a0a2918568ab2551f1652566186291726e1574a5351352a256c8fa5642c8e8dd2f448ccb29c27c8f8ab18614c419371741dc1dcbb18614c658832163147908f854c6f55c47c4b2461523d94e2466581ba4292528e5392b30c9d848d1f0771574a4cb22e4ec9f1ac1372cc928ee29c61826aab929274be92b28a56c6e90a0c52da54519594374bb06b15114e5d95b32c1664f8ab10e2724c50b2d614e9b93b47c8f))
(br 139
(k 8 17 0xbb23a2aa157275352ca272a895e15ea28a893e0a72149da6615a6284d54915a2742cc5789f13a5e8a386286289998653a6a4e46752955cb082cc56ca79292725798a27c449330ce8c52f4bb133525450b095e15eab89f4752b028abe9765685395e09f5f47d16b2324e843846abe27c4089b8c52c2bd97a0a31bc29c2549b8a728caf0a71ec146274af13623c8704387b58c29da33265ac999760bb2542cc7114e4cc9f0a71572cc2cd7326655a3a2922be254bd5951f10b16d14eb995b53447cdd)
(k 8 18 0x13311942c28e077474a383595221c59c4ec7723cbb0a955c2328e9661764d85683f9462cc9489b2462a4cb27c9b8498b315f2ac5182a42cd1d51c24caf95627465a5209b32c1d4a90e2314514b39390ab252929769194e04eca304f8faa3aba5145e95f4a4464b5947051a322323092660c51cb31362a51d0ab50c1295fc519672729286494751450c136ac93a4649c95128a13a64a3a2c214e4d8c514517d27525232ca88c84948eaa24659514633a465785ad5d15a59c9d95928e2aebe828c772461574e428d372465385192363c318a393b14e5982fabf94e4dd3f13759d1d0ab95d29ccb93b0ee1732bc59a6e59c8f1495946ea1625228a4a49994e0a748cab13b2cc6e90b2351f)))))
(br 81
(br 193
(br 115
(k 6 15 0xa7a16525310b35445254329a51429c56d1f29a9c89313a17a23e649174a447ccf12923e928a18c125247d23)
(br 135
(k 7 18 0x14505e98a948a915148c5d42f56d4d44ed5b0409472468b8baa6a0b6a8a8b9672ba42c9d9552cc12a2e6a2aa22a4ada5610e2ccad9551dd31055d3115233d3532c4ad4323a06292a27c5990b1dc678ad8d623a2ba8594e19e6588eace24695a3e2aa4ac13a6296d4d48e8bb12b33c4d4cb46447c2bd2318a2861569a8cb0a71fc315472324e848d1f1b418cad11a0b32a43f84a4a947c9a91947525)
(k 8 17 0x52412e14ea29765e93b2aea7887031425cbb2f54f13a5542793b4ac6181ac988bd02cc7d4ac4a8c951448cad3144d4a715511b4ac9d2bc59cad8bea9e1922cd351fc176378538fe8c89a91927c2bd1d15f0a71369192921645cb984f8858a2a2e3789588b89212a85885abaaf96715d4945753b094a76b988b8ad94557c64d4324a51c9d8a1ae68e84e8932169195e08732c8c91714914e6294325c27c4a9568f8a4895895a8e9191d21610a51c2340649b514275552760b19392f4b98af0644d44501d95eaa89d4ac4ed1d45c262a288ea7222e6288ea164ed1f11f10b23a9c93b26a8c85788da8e4ec2ba515474ac8fa4a28a4d4ad91d1234643f91b32ccf)))
(br 186
(br 115
(k 5 8 0xbd47c5384689b33c4ed0f1631222cc45d0f11f4e41fd1b08d3250b)
(br 143
(k 8 18 0x9b0810b189d98a292515311f448afa2922f53903e84ad5152453afa4658d26e2b694a2e272858b8843d3707d13e4a86a4cc862448a8b3a24454a52122be94957414545caf14525cae89f2b409b2bc4f97a33c2a43cb722ce658a71171472fa102afa8a50cb89591342e245c678f21f4d09450d251c0955ddbd4ec064810cf2955109518212e2a25e53b2a44d851d392768582eca91822ccd289daa295887a864488593922e544ab8b1a8a1731fd3b25651ca186593712a29c4b9852a52947422e5e41905f14e5985393b2b22948715b4dc8d026a624a42353b2e650d65)
(br 135
(k 7 19 0x15f01665ea6a57c26a5e98a26a57a5232d6d13b26aa88a8aba1735b4ce95f059856d472d6be9375144a49aada18a56a2e26e51d3b1a157416d55d352fa4e4a79792be08d4d49d95d5452b4c44ec5454f42c45c1757d07d0a54a52b196aa89a855c658894d49494f2f256d3146ca191d0678a298a8b9352f22144ec295392622869a88d10a858cb13559519)
(k 8 17 0x11b14d2aa9b94523a2520faaa85b529474bca560d620c21c8d23a46ca794951c3429b9651391652ec4fa6a0bd33c568c307d29a5783ba8a22458c2722ecbd33c5793627c26e3e83eada26e468ad23c0bd53cbf92e2bc56d0b2cc524428be9572342b4af13516758c9c826afa06717d4715a5e94e9881661749b96d3153107d4a453aaa15e8e8b1846a8e13553cbd9472c24e429e9a939292b698a2324e4a4aaa1062cc4388f11a29c5f45e99e5b5511450c52f4514a72bebc82a262a6a554234a74a433c9d93528e8e85388522419e53d3b09f13533cbd252554bb4ad17))))
(br 179
(k 8 23 0x235475353113b09b21698a6e474aa945123464474af95108e91948caf88728e9c9492ca2fa9890b11d26251d550cf514474b193928a42d3b13b15157ca293127d1f28624a9a82ae9ba6a24aa389aa76554a28a38a395f47c8c9352868ea5646c16530c3489f17618665a6a5e4ad88515f47c47c54833d254d54711f26e0854d55742c0a89969284ea3e6791d48c25633c2cd0b4d457d1d2f50f05ea8a55c58c9d9234e417a578871862c62d4bb15b1865448f1515344f8479452aa5943597d2da0bd2ec2148d26ccf05d91a17a594578a3ab626a6298629a2c6a295b33caa88729c58c29c4d5632d25e93b42c5f4a2a3e9888d8bd1312a6ab93b0bd2b64eccf27228a8f8b0a8e9585493b2da57ca690b26e4e49aa3a1574c455d1d2924dc29caa9654e49184e95b4d44ecab8855344ec9b90f42d1945c09633c9294343c5489113e32c4d4b315e324e7)
(k 7 17 0x2362165445eaae9a93912b5148e84dc8793b2c25e4275552329590b12b47453c9ba466785854551ca4855d3515658c8d93928a544a389ba3a48d4315b246544a78bda8e59454491a86464aa9490a3a925753b17130a21e8e90b286544514a3af6594aaa521295142922b93b48c87a568f8609290bd48c6789ca3e524e7))))
(br 172
(br 67
(k 7 17 0x10b4dc9d94328a878a1887a6e8e8c51374cc17615143ccf2aa314a184698e9a8554cf2c28e833d572725153305451d33d3f4ac474474cf51c25628e5e93f4a459cad0ad5f4b295d26605f27e678b5a1657c42d3910b4dc4e433c9c8be9988795150c33c32c9313e2fe859362864e46785f28a4dc770baae650cb396151d1d0bd2725f45695d2325253b47c464a1853a6e43c9f853a561494ed0b0cb274dd10b09f4a4e7)
(br 60
(k 8 18 0x2ed3713a14d48c26e63862a46594a788789d93a9aa168c94711913716711a5552b17a9a823c0b254a32555371222f51d09ba6a2ae8e93b1334acada7e23aa382bd2b29a42c8d8bd272a7848d190bb42d4933c634675512fe2722f90f26e37ea495515151c2aa56afa2742f44782f49d0c21ad7f18f1d457d6707712331c31d0b28e4dc4b9676ac2ccbfa562ae15e9b93933d1d06344dd4531c658b31452bc4f95a13e5e97d1492753b14712b5144694911d4e49daea17a5556547c42c8e9330b315e152859262aa9586593a6e85e93313f47ce7)
(k 8 21 0x15f11d51d2b1562868794f12328e9b91b21625643d5511d11d087b0a85a8627c50d3b0ab91a498afa6627e0ab4fc4acbb0bb232568c503d2f5450a197f2f28eb0a36a3b81d4ad5244e56748c54455cbd2be4ec315616544e4b3850d0b13e8792955455451c3b893475751235942ac474bd93f03a95a31d432d6918a29371266d5471b54a44a4318c742c5ad6719154411a12e628c2204859b54e457d9d15752450d3b5751f06acaf32a274274ad1521dc46a3e51c6085398e42cdd1292ba54485894894976878ab27e9a847d4724629c8586399243ce7)))
(br 179
(br 74
(k 8 21 0x24620d1728e22ca18cb2bc448314af17a2945689d26a4986593617a26c9a8cb22e3143994e0cb2328f93e4cc8583382b04e51f27e494b58ce1264793b09f8ce579534740c211f2bd951361dc419332a68ea6e12629935193064a664744ac832a6338a9ad62d627c8f2462622f535095aa6baa2e24654c9293b26a6594304192b14e23d430a632c5ac9f21624a554a288747d0f2ec1ba475230a6085a3e8e89f29250cb288f9ba1ba98849a8a16548d251d423e4992326a26a6284994a2b44d49f28e1269988fa1650d3b0a513e0771cca910b2b447c5328620c47c85a662bc2bc8c98a4398e10f3040fe5e8ea32c49448c9f2745489314a26c488c918e2bce7)
(k 8 23 0x51c10623c6599e60ca19474d49f8c74ac33d3b11d374b285cc2ed4351c14ec084754318e5ac9fae632c9baa2534ab9492ca12b51ca186797619e6388d27e9a867a769284d52b05da1e594a6aa28c819e51d250cf1dc5ea1e31c8c98a2ae32ca393517a998464465432a69a93319e24c9d94910f29a19e4ed1d2ba5553728e23a6ea1639c2ae1064785329c4d819cb326626653833a562a28c88f2ec15a5b53128a26a9985993b0ba2f5650695244cd1931455c8793715a20c5a8a50e72325989b17685a2e17d18357d330e65ccb59472ca26632d3b0358632ecab96b30626cb985345c7390b06711e5dcaf8c88dd4acb296b16b4ec2ec8ea1632c7392621645c31c539732c63245ad472669b965044a6ec389f1374ec5445d9190bd3144988ea764b8859ce1374750f2cd1f))
(k 8 19 0x2ec2e643d2b15d1969d89d89313b43d37216256a1a5239c1ce9893529e4ac6593746c5681065e96d4c42bc5da6e0832ed2b13529c4ac9d9372aaa9a2e17622e5fcc747415e9b91b2566e8474c708ead624c408a4a8a21e9a9762ae4ecc50dd59451429c65a3aa8a3225613b2f268449a3a314b2849824d1d42c73ae24c450d2929245c771712ba3748d05c44b474474204dd575950219292768e965040a7631e85947252b88a2a92bf8558b99551ba2b410ea1a3a6388e97309318e27c4b2924ac469172ec658e617622e3b85798a234654cb18d1f)))))))
(br 133
(br 140
(br 142
(br 143
(k 8 20 0xb59514f49d8baaaa5644e4519872965acc19552ce17d4eca58d094e59caf861caf5ac6ea7a5640dea1a520c9aea50cada96565375c42e26380c750d7f5c451a965ed6f0c70c7286614bf9232725ad4b2f6b18b589eace1029d8c3a8615b5c4b7a6e878564b5a7a52c918b1a72ab81312febaabe4ecb9963296a89372ae8b8b8853aaa5d4ac89eac62eaada6a1762bc4d87314329c499230478932d45d14310f10e9b83694e15ead9660c7887156a19172ec2ed2325454450c2c64089a4a85d0932a2438a5849ab2308a8a520ae69c554874f4c7050d89564b89552b64c4b389533d3f)
(k 8 19 0x59ca709eb024e4cf0c34fc4fcab0c363c44cb5a2e31e4fcb30b531c08729c23cbb182176518a19561664dcc30a11342da1e1890bb5cc52a6e28c558c113730cad86b0771464dca733c2ec2cca11a44fca595129a4e44e51326623d170a11372ec1dc9b1661425386b31d5704796659c55d3704d54b4dc9f99e9d831e898fe4f44a461276226ab8872be1ac50c286ac83aa969f8aca9a18650c2869ba962545186b5d450cab93d4e455d7333c10ea18439862cd51054d3929a4a4b9a264d4aa95b2a21364ec9f9291af4dc89a968b8598bea7a27aad9590565372b65986b12a1372cc359461462e2ad906ba8acad615720d7f17114b2ae4189b8772aa58d3513954c5e4b30d629647a8610e0ce598c308727a9c83b94616628c0a54327e2389529d0f2bc0c755c57a96544999130be95e0a6a264dcad9396240e8af2aaab96b4fc11e59a765cc93))
(br 158
(br 135
(k 8 15 0xb311b1714dc59d7b25e50d5913754c2868f88fa6e55c6f09b91f11f214a8861b0223ede95525eaca7e2864fcba87d1674c49b93b272286979530b8b4215455d592625a49caca40850d592e25949c92f276276a9afa3625d42aeb6a6e29e3e93114b14f2bc1029b86b55d8115329668d730a7aae5959d09baae58d3b0a31732ea599a32aa58d1f09daae59ca99652aa58ca58aaa3e2a6d1b263024fca596918129c1812bca994ed18dd50c1565393b0ab2e6ab9671594dd1b1374bd35)
(k 8 17 0x9b82f9371763d99947c554534ad272ab96d2bcb382b45d4a19310874fcab9768f80a321c1cd3f2ed1f156c0821c98b2a9c96d29c26e4e4ab86b2b42ce564ab95a9796326a056aea2d43737a24c508852ae9f8102a49592b49f93547c26e47c2bd3f2964e4ad5c427eacaaa2ea4bc246a887b2868f840a72276ab9331494fcbb31c1132b6555572bc538b320c0ab906c09672929f8aa9532ce27220ca494ea789ca3e26ac684fd5513929c0faaa97d159604378811d463ae211e2864ed6713b61c1dcc70a30f626aa192347c292ab96d15e31c9b2ec5ac102a4828aae5ccbb11b47c9d8a14dccf))
(br 154
(k 8 17 0x14b0832cc9b89fa5e46c5245d93b10e2922924ed5550c6353733c33c978c9a6e33859d4f27e33ca709d47c47c23d3b09d96d23c2a42cca721429c2ec9547c1dc5399e4681356d18a578c88ab91f19156428698afa539370254a72aaac8aca76c6868c8f96b50c2d88f94e67847855ca707928cc316a2ac5d85d83c9663b83b99eb680b35653755c32654d375d43d89b8b318654d7315750c6444a96347c2cca7820946254a725e5793a8782543caae4bc8b93331c28c5f5772ae2946394b14e2aea682ccaaa9e56cb2ada0a537a55c4298a97a7207743cdd)
(k 8 17 0x45c9b89796b2b248ca193152ca495e0f65b444c22e268ad2921826295e528a993b4c539097aae50cb393b26e9f897943024c875b417643aae4e45652f4dc5384dd392ae0a555c234bb15a9fa261571494e53713c2b4a49131ac3665cc6726252c4c40924394a1e4ad1768b98e2a228cab8b6a9626e48d39151296b3852ab615e5254314b29ccf03b8b68ab94e878da0beaea8b95e0af2aeba98347c2fa989532ae1754c4a5a2e11b47d490a4a3ea185f452a3e10e98a7e4cc9d052a2e52409653a3e0a528cb585293152c43c8dab2578539265689c93f53427e15acc95715b13947d7d2bca6a5e12f0a1a5e528a71434cc9884b2b4c6894ada25e4c54d14b23e5f45352f4e4c714f34620c56420da309b0ee47cb3afe4e94908f84193abeab62ea4bc106bb95725e4e8c750c20ca7ada09d4a44fd1f2661d49c94e27256c53a9a67aaa0c72b4dd))))
(br 152
(br 137
(k 8 23 0x5f4c389f88e8a70ee4bcad9b717f0f62b2c3a7e2b24fd372bc156b0ace5251f14953456431e949833725f4b995b5ac10aa391d18f11f51cb69810adaeab29615fc60c2bd1d50c61d5d4fc10e9f94328e6056f0b5aba9b88e84dc9fa3a5793907f5cc4e4aeacaa9808d245654fd2f05f464a968face52456ca997f2c60af1824bd37574b3a9a6385341931422ad47534df9af23e63c64842afa578b9ac22fa5356314d54c9793f4e4b4a2e13f31cb28bd2924f5330bf94b31c2d2bfa7a9384384f51f2ec47d1d2664fc2ecaf13f2be15f59cbb29c474c709f94e5353913f49cdf)
(br 81
(br 115
(k 6 15 0x1291391124a44ca3a08333c5902c8832f51b24e17a33c6714b06b23e21c3b97a488a188f22e2bc29c9a97a8784195209917a8784185794e8e92715d4e420d492cc1dcab08d183224c9)
(br 111
(k 4 7 0x5752305589d59ca3a3e4e422d27)
(br 103
(k 7 17 0x1049a94d68ca591d27208353c9b89ba3a26e5d8c79494e453d672964d8a691d50c43c43d1d21c56c6b0ce122938b182bc9d24445c2ce9e942102264bd15e878a79275345553908b1356045ea3a538525390d22a29d94b13949c8f12706b18c5fca493916b4f52308e8d614c17c2991d1761ac630bd23a53b462aa47418d39176bd88e93945d1f)
(k 8 17 0x852cd370ae91d4dc14d6d2866195b0b320c4a845ca10b390a8787715a2ec49851c938ad57c5949c82ce27937264c32528788791d2465d8a892716743c9ca9e5e84f4b323a0c106b2743396648c3b857126b38b3a2e46d1f13503795f5451711e2140bd63c4389e2ea8b8890ba97a2849e8872cc3b8bb43c498a394b09d4742cc872be46c8ba3ec08378c329620c5689a9762aa2cc8d8bd47d4929c2ce8f9561374a49c89aa3625226409253a3a23a6493947c2cc3589b8ee65c6284a51d2b2604a71874f44dc45894b1e2cca791f4d41342f8952b61ac6343c5544e464a3e272a6a9221e4bc9193951c21ea797d17d26e60c56949554b6817a41aaa244274c928e0ba8794f2caad8be9374e4264a88a3a72a682f5392ea8f8a891b26e2a29c99f4751706f54caf))))
(br 74
(br 143
(k 8 21 0xa712630424ce71470670b18b3ae63a92653853a3a26c089474932a46485488609b18221c549263245312204306729c932ac19cad06760cc713f0a70ca638ad2bc2a45599e1171925586795e3182f4cf11d27251c3d8931be608c914b28e52452d5d14b07b08d29d5158c29c60a72638136638930ab5ec31aba2963594928e57a462fe15e12f59c9b91e1cc2ac3b1471ec0f62ac2329c4da461be3193f06316737c3d94718e23c5397358c298b1aea05b15614c4d89931c5ccaf24cbb)
(k 8 18 0x9799e54c938ab034e4393f2bd8750c3042bc2bc9b0ee22ccf39c2ad670e723c2bcdf04e8bd45c3052728e152738df53c568c914922e252338b392932e439472ec29239c97936286b38b692645c9198e1363748e93b09b2f4738ad14210f1529a89d2aa2864e44d5752b28e82489b2a65656d2bc2b448c8e9762f4738a105d51d27252d4325e106b99232aa5785d9263b85cd0f11d31ca4857aca15e18c41965554738548a133c8f4dc1beb386394708918e8e86fa722b49322e09359c94ac60ce49c87851c7392719e43d675846f87b16746c9c8199675fd230488ad48c5d8919be0468789ea5245c8da9e042ae614b124af04cace0d29e97a5252350c2ac1be9392322e50c9c86731c8791d15a2465d8e709925222c4e9492f47309eaaa2341a4ab1224746f81d52722e59c8e98e21e7388e9551ce9b8ad1172ec22c4e93d1434a406239893132ba894a924e4bd14ca7))
(br 67
(k 8 21 0x21e21e9394905ea4e182738b315a58c5d94705f31c09e61823d272ccb18b5a7e51d0f14d52429cdd10f20c6face033a4eb38e72524d833d3314d56433c475750b9aea638e7166a588e8ae176a8873a7227e52c56452cb59812ca9aaea166b3a1e2ce1b15aca694b2eaaa89aa1e4e5274dc4d42f4508a598e2bc2f4be99e37c33d590bd1664f4b39ce3751d50c554555290ae25221e9b8dd50c4589b24e97840851d510ae49c9a8aa96b2a28792f59d170930b39665cdc525e23c4d9af1221ec51c2b4b38ca6bc5e8910f664c978be2e659c2342fa4685d97aba9272cc2cc5729c2cc9c849a965646313515e2aa29cb30bd4bcaca9208f29cb58ad60c14e30e6f97f0be4992f58c52c2cc4745329cb98e615a2cc978a73751f)
(k 8 19 0x14945c21ea1ace2928f8dd24e10f50c08f59c8309f88f20ce70af2cc6f85e9ba9e8978508851662ace71be4d8a48bf95b1262cc6eace39d1f09f9ce5b4618ad99e37c8f8599ba938618b1867a9e41a2e2e823c8f94915e37c738ba25e6ea9618615a09130c8b8bd2bc4d8cf5542f5431ba5344e4578cda6a30c6ea4631d3714e2aa374a691d0a48aeab28f94e032a3aaeabe34e878aaa4e12329ca49ce51c21eba8df4d439c9aa9e054a3a43ca704c89329d1f29237429c8308e94d29ca7a46b38a78b3a1e37c284e750c2feb3aa621e31c578286ae88da9e5eca733c4a55f1be122939470cf54c106d195b2a67384d49c9292be538dd28e8f846851123087b320ea8e9272a48d8d2236bc9d111b20443db90498b35fc5cca1286534b293b10f39d5906912447c7399210644ace9e88b8498a389a296b198e48c43ccf0cf17c6185451721e418dd4bc6b)))))
(br 110
(k 6 15 0x538284598bd1363c83fa7a0afaae47d3d31c2b29e94e23e31c11e26ca914222455cad16a29d3d17a4382a51f0a22649547497949)
(br 137
(br 111
(k 7 18 0x5cd1f13f4f4a596d2a627a272b29812f291967091a7a5b4bc9893022beb8891891a7a2a42457930252d1f5744f49f9235844bc1d51f2be31cab8aea7252c6555327e0eacd96756447ca5a2e25ea689c8bb0771714f51f52429d33048ca74e46485a9469388b857d594fc27291aba152b8864ac204a95e22d390f2584bd29a4cd1d)
(br 142
(br 115
(k 6 18 0x51cb095b3365649e97b13d1395fcbb99d2de50c5795952ca6857a464a4574a194b0a747d372be050a6e5786f27aab96703faba99917)
(k 8 19 0x1370aca6e57857857ae230a5e4a59476d451c2bc50839304cc8c92ea1e58d171225390b899152caba520a7057ad69ba969e9670248b9aae17958c5e4c6aae31a5854b14b4a45e54d0abb5ea995e9ca2e0de27aac8b88bc8751dc3093d34e51caf0ad9791d450dbf05a97a4f4a70752f2508ab9129c855ca714d4dcad97f45d3f0ab94b15745c9ea7259ca19290af01d46312657b1e9b85b4a19a12ce565571712b661c2ea2d5392ba579595e49ea7e13755dab17115917d5d53f28e2fe0ee449a9050afeae88b89a2fa51cbab2a2b6156ae8508ab1dccaaf232a28ebc97f12c2c6bc8c21716458d4e4272a59434a41129c8b8af25656116b2c655d3d47c27a2eabc94d2da9f961252ce89b9710ba957564a696d4fc16a9f8a123e5e4ab9714f58131c57c4fc24d5731d33))
(k 7 18 0x15eb69571395d4a48c916b08752c58c594b9a6e50c5652f31c4e5532be53c5d4a795f28673863a920acaba24c63a7232439d4955d3d1372ba58caf94929e4bd4d02ace74e464a4e1732d69c9272e22ec64a2e0c12c65251713d5c4ae8bb04d31c5d45653902a272249432ae2725da3e2729394e12f534a48bb1925c533)))
(br 143
(br 142
(br 74
(k 8 20 0xa30930af4fc398a331e59c2bd1713d19e564e730428cdf1231362442385f14645cab09189659c59c4a49c8a32ceb584e9674d41dc67935096acaba2c626e59c9e89b48c3123b84b11e29d430a44dc48da331614c4d85752350c14e2596710e4f48bad62b221c9ca6a138a19731562c63181dcab48c1dca31746549e87724c17c48ca70a750d4705b15e0ca4c8268f2274ae9590d24097609e1432bccf04f19e274a72ce39c318539be45c6b0a90f213d48c4fd432bcb39172b41575e4c29392c252d2315104b06164c91a962ce938bf9235649303a87714e2ac935d44d424d7513613924c6b37a2b53d08113d2d61023baea272c28ba94a51c10d5d14b48c9a8a3ab2a198e2862c20495d53951c0a21e5392a2408290af4a40924a4af1be59c930d22ba142498792c215f10219aa251c9905d53964d350792724d5232f428e559290d639c19d5d22e2b44e8a30bb43cc9)
(br 81
(k 7 14 0xb518c1269b9872ba51c17d5715b4d411e9ba965789b8a59512bd170b895e15e2ae4782e1760c656ccf0872cc5f43c33e2044d39c4e4df13d25222e2f62d4af0a5aba6093d09c95e3b8920ce5989d0b30a193d2cd71028b5a3b9a933226ebc83795245d8104e932132608bd14726a4389359ca7)
(k 8 18 0x94ad62aabb8a8aea4dc1269bae21ce31c5fccf59c2ad3512913916316616316a4987352ca18a1b025393b5c448d5d117286388b18be4d42ae9e93b18e4d459ace358a89632be554549610c719e665670b326eb88bc8c91c451c91848c498b34fc9394717f50c50d351c448c48db912619e9aa6e2d6af8578c160c5fc4dcb35c5590c198e18e558c115e30649c478ab2cd5b044aea4dc1529b8155374e571155584b389ca7a54459ca39612864dc9e8e20e24dd1752c790a18605431662bd5928e58452d3b1514d42bc599914f44eca193d4a4711470af4e4b1851d7359c1cd3d3060da55c298af0548564f43f9555ac5a82d5732ec479660aa0922b4304c08e69f89f966a194e24e2ba2aa64d712cca3859a6a152b0894ae622e5c5392f227e2e694a7a27213d5ad4b18c0a7284b98b52cd5913902f21e284ae8b3312ac86328e4d5434dc87)))
(br 148
(k 8 18 0x2cc524632e61f5552e214e19ea491727ece93a19d1592545258314e4e84e90e11b28caa8fa9a8b581463ea6aba8b99355541f4932460ba48d4b2f409529252c679ad26e518b1843d3728ca5843ca518e6f4ada76baaaa5655d1710916cc18c5797b0af2cc58cae98eb58575b315d5ac9daaa2ca2c6ae94948c0a5ae2b594964c9d9a117748c9f9762ba58ca79570c74fd350918a32450f15d0851a12bc9113712a878410b36f4518a19571ac7399203f324b183aa3649c14edf8951829c818c3b97b4e4939432ae2cc2cc1ea7e524a11765545dc938b193f2baab93743c9dab29e8519831595ec63819e31d555756328645d2f)
(k 8 18 0x255631925642ac578bb24c24d2f3065241be649572925443385397651851a1e29264452c6b07714e18c648a3afe296a493728c4d57305d9475642d4a90ea2245689f9353245654924d3d135332324c484fcab97d21e9eab2192a894950c4d417c3a90f2964fca89675649b94948c6549e89788731a5749f8a592a26a2bca315a2aa3253d23648831e5d81e95e4a95b09552ca498926e5f47d2ea30a26a4fc8d2c23366289aaca5d4aa86d27a574da8ad26eac8a54e44f4b3)))
(k 8 18 0xbab1e56414b26648aaa49c52d632b29a82bd4b1465744a99251c24ea7a1e051a4e649712c629c4194721e4cd3d0a394e9183252912928e43d3d24e07912a57a6e0c129d6746c10e1925193d26a2c6ac93f4a49194715943d4309e8468234a14f44cab263c28cc926a2a24f54b29a2b65ea521e452d3321e28691a720aba7ab6817d3d155146538598ee6444dace2540a31129e96658c2725194e5cc4f49356c27e9e89520c30428cb319231c6782cd3f2464d859ae6c584f4a305650f2cd672462aa29c8313d5cd7f059ace4782369f8a32bc22455c6b2cc5585e8b319e14655d7130a48c9b0831462cd5d04aada1c4d191e3024f4aca6a1821c4648bd15621e59acea189c850d5913914659c8f304305890cf2244e4bd0af4a44f4a90499522bcc703f95e28cc94dd1d))))))
(br 135
(br 148
(br 137
(k 8 17 0x2942f455cb882cd1f46cab11f12cb9a8e23e28a5ead615c2f4598de2a651c4e8c11465d8468bb48c11ab6845abe5ec548f64ac2cc1dc284b3464464598fe166448234bd2ec1dc5d9520a92ec5d4b32f617646a3e14e14214659ae29393e014e3fabe5e82a9762a44f57b25e4642a52727c29d2b05e94e49d2332c11f4f49f0c622cbd95304a99627a12a8e97628e8f82e89d21c2ba8f89d1fca917125e2ad1908c90e9b85aca913d48ca70671472da4381bd2f5744f52b05194e22d2313710e48c5713718c54cab314af)
(br 143
(br 81
(k 8 17 0x6298d24a2c65389e10e48c7709b8988c667b462ea2c68da7a13a2ac3245d9962f417c8d13d4949f07728e1ec918870d6035aea6787f1a31dd8f0972ec1dc9191e10e274b194e04f63ccb1972bc51c4a8871b51969a84a91a11a2f86593d11a52d2511b2a45455b27d5d15118a14713e565634d427cadabe29646c6f2cc27c25c4e9962a4448c514e13e5d8d183191e2363b95628e1dc29cc19252ee18c872cc2ec15ccb2b65fc2823b85f24e558b5a6e25c32d1b4ec0ee4f8f613d0d632c9f36629c1225d5351355ac52b46564232ac8a727ab999eb8865868cbb99318c5298f0f6678a715748c29c870974ed2b)
(k 7 15 0x10e14e678970870d624a17cbb2b64f852c53858ca72e6c98af9630fe5592b21c5749e84f52b2b61962baa5b06af8a589615721cab0afa7abb91b27c07152c51d3d5d4ad8cb2361754f49f4ecb3097122214548229764a81969da7a1660c5254479560ee6789d99627625c598d619619e3b88f1660af33c6b0ea27a4493eb189b95752c21c7318c51427a61c65ab25ad3513d4944d4a582f95f4f4d896357523))
(br 149
(br 158
(k 7 16 0x2be2a42a47155c275771574dc32c7515f0c319e674a929c0c632ca92ec10e13157ca72f49b829c519862d4598b6aa630e54c4f8d0ada578538c52a633cbd2eeab8618cf306176bb93732c5d430e635575a4c897115d5653b0a9aae32d254d41669d82a48f0873145995e0b327c619966484684b8cb49523)
(k 8 16 0x12a2ea6786281ccbd55433c8d28c5d55f0a354c5149f0bd4bc28c28ccf11229c25eab93b0b64dc9d142152c68b691a52897820ca331a528cb2da92852c5dd3b5542bd2515515e30d2f5744e4634ce8bd52d2303593a234599451755b442992065a32a28a793a5b49b95d5642442bc5e84a96d5655718f67c52d910cb60c54d1b1592da9c82ae4398612aaf858c9545c658988c54ec64420c950ae95e358cb33c12ab6ab2ba86786295e0af11c5d4c50b30d63193a14b55d5d1522b25d44193923614e5991a0bb5746904e91e2bc5549899e25c30ca732c0fa218b3048aea628aba966444e5550b318cbd28d35))
(br 140
(k 7 15 0x14615e8e93d15629627a16d4f44d5591864f9175cc2748b8a710e519664bc2745d9574ec33d7f1350a9a6a51830c8716521428d3b5646348e92a2e29785454b4940b34ecbb87d4d4baa7a9b8aa8ab84e94633d3502bd3524a4c49d2548e84ea5e2be5649d92f4f44bc20c954fccb18d05949d4d414e9aab254c24a4eada518c68cb25454c276b693137a9a95f4f54f)
(br 152
(k 8 18 0xa706592a418b310e4dc6183ba5e0abb4621c539464dc23437828d6b315750c92365d53d0d1a6e9789782aab5a6e629592462465ad510d3afe62ccbabea5aba11e13e4a88725e429271372da5ac51cac8c302f4acae65b53b3262aeb185998651d375d4c1817533d5d4dd4b092b3a18755d5d53c5b45754f2369e8b594702f5735aca7a4e2969291b0a396b5cc68d8331e62428e6184aac65ad8b04a93e1bcc593b14e14e618b999e1a4a355c28d3732d3504e99e27c558bb05993706363d5b059aea4757328ccf8aba9e4bd17)
(k 7 15 0x2d606b30c918cf5cc33c950b32a630c3054b09b8ee52ca890eab853829d5b28e508508c18a145cb30b59472853728c2ca508bb4bc31e296518b3274b9822e5191e11e9e84e966a784895727a22e4789e9662e89e92309d21c5194e152166b9a3a18a9795e26a08b18f27c6b51c30d772d62ae31835835986378618f60622e89505aca926aae93d33c4d42354b28a5b423cb6a7a12a9fa4617630c4dca34bccb))))))
(br 142
(br 103
(br 143
(k 7 14 0x59cb893523215e27c27d231232ac244a752c2a42ac5393d12ea18a189f5cc1ac2ec7914e39ab21561524d46b02245d2a49a8a18f29eac60e64d4918558af50cbc88907926448c3b87b0772ac18c2ad232ec3995231e5e539057a8630455a324a855d630218c195e27a9d89a976bd84f4af2b23184dcbb63c29c57a7e1763989750c2f90e04fa4e238578cb26e49ca18bcb4617c630508c627c65952232538658659521522f8a763ca3)
(k 8 20 0x2984c91915956c8328e2a6549270c79352ec45898a8e09d2ec4313913127252c9b93d1315e47f18126aac83f8f21511ce4392f27a262565790d21e4630e23064d4b88af2fa1574d53b13b4bd1920d4311913520c5f0bd1190a8a32254a11252bcbc9590a8aba4d53117aa1854a8e0a115e2f543092a86b99472462fa48ca3a629e89c84a8a150cac9790af51c28638afe55455d3d09aa4a2989aa6e27a0d622c39952989271511354f5190710732545e8ce23251ace12a1cc51ab6538988a39232a4938989a32824e5431474dc152a394631e33228c4c8a5b1249d470894e525051d67296929596342ba988a35e44bc1bd7d46415e29c4e8b503da96548549462969ca4a1764e4952f256429c0d2b085756148d670c49129a839c7f1529fa622b22e237a32a88538584a9286b393702a55166450a4a1c4939191195c41744647117a1f415e8c92a245354f4cb))
(br 143
(br 93
(k 7 14 0xb394b29c28c29d6b34610c57cb309518c9f0870cb09f18c8c93728c4f4b30a31ed3b18f0478b30e29d90e4fc37a860a393f29c5195f2760c63ba865585589eabe8984ec2ceabaa2095544a713d57c13c3b87950c2f45388e2a21ed4717912a5644c8a72bc71027d2509f23c772be2645395234650c6304aab21255453d25d23)
(br 83
(k 6 16 0x2ac9aa8649c358a905754326a58cab31e2869f8955acaf89f1460890d6388a948c0fe15291a2615e4a8731466583f8a89824fc5493539c57c89827c3f8a311ec191921ccd85a87f0ce23c4c89713a1c4ab0a939cb3)
(k 8 19 0x254a59272ac26a559462840f247982294438558872d47385184a95b18c12a4f87d1122645e99625c3983249504aa465494318349c8c827c95182388552ac0c650c398ee438a19ce1920f616a4395e4793a1470af2a49d14339d1311924e26a738a91131471c439ca3a4e1ce9a8a922428c28ce72964dc1829b90e9d8b084f54749457d7f16317c25d5b14344cab2cc4ec4ec49c630de6586490e3047389a8505712ce32c5795726a3194709f2ce389191525984080770f454aae3193b2bc4c889182918d60870a944cc115a25c5788c84a95e49c4884f92e23c5a86f32c5e8ea05197a19c56864819ca332c2265449aa8e3585b0bd18c4395e4f89da861cc4d4938659131460c617c87286af8a18a30ee9d8a92cc28c9d8f619124a5989d93e4b88f18314750c30ea38ee21c2f83ba265585e91339c7f)))
(br 93
(br 94
(k 5 12 0x26a12f52c378aca6aa8a62226ad859a7a2b69b8790a0a86388dd)
(k 8 17 0x16d50c2ae4654313b2cca592f04f966276a1a7a3b89da6e2a68981ac55cb318112ea187f2ce4dc7751c21c898929672724c543276152598899434dc44d5f0c92721853504aace52c16650ca5ace9292f14325e3c8dd54450cb986f1432ccac92f46420c2aea19192628988c9435cc50d710a74d428e4192313e4bc6eace1430f26192323c54c89a6e28e1024f96626e50d3b4f4af1571172cca89431462261563b859a761664786227650c898a70a927650d5714309e8deab8a34644bd596e4152ab93d276156a1b3a22e2ac898a71344bc2249d9251c41c95f08995e28ea18b322e29ca905795614e8b8dd1fc50c89957276276398ab96a8cb0215eb9857837a8644c539731a55b0950a192a9889aa962e650c3744bc9f59c4c55916752d510b987548c319430a1a6a9da7a28e4ec97ab60fe2a48c94612317127ca909f1fc57d1944ccb))
(br 158
(k 8 20 0x66417413e25ccb30c4a8871563044795b2a426254af215e0c6306b393f32cad8ab324156929791e46c4548792cc9b8a18a905939c54cc944c32c648871562849d8409ce4489a8bb8cb2bc54c9ba762842a6be93555c204be8de0ab3062bec696f55d594640af1a49a86e84fa26ac8e721c2f24391210e9c8a89276541560d250aa68c8ab9671ce2ac9195326aaf82a8549ce32c2a49d16ab8850caf86f3725c46646eafa48ca924e4d49c82b4c32ae27c30ccb4644e4ab14430c0de6190e2ac21c4f16715e21d731991a43b857a261232bcb51ce1671ce358dd1234fccb0379821ec4f8ab15a374951d428e5647f13950c938712f4a7)
(k 7 15 0xcb1251962f49ba862620b994359d311ba5049faa22860ab52c4a8592723756749463d131fc2ce9895b14b4fc6e94317344c91abe2c224a3b82bc8712c1dd2314609d21c89b2a1671ac98887143246898a3264af8618af45c2bc3a9174dca90264a31fc3884e898a96548a5a72255350b314232d27)))))
(br 140
(br 139
(k 7 11 0xa5853a9e1a4b98a289d24a4bcaf0af4dc2ec4bc204ad1251764e95e17653c9ba76a88274aa95e15ea285196612a28c52d2525e5dab60a314e275652140632bcad1865084d497a7629c28c5395325e9b85549d28414a2844bcaf26a9586d1ac2545cd371dccf)
(br 151
(k 6 11 0xc52a2214554a889d8b8aa2ce86589aaae665652744ac898774944d41969aafa468142aa98a262b29592b413c1dc56d3f2ce23c9aaae106678b89962e25f4205131634d5834f421cdd)
(br 158
(k 8 17 0x1951652ae54d5f0a75642cd3b09d272b886783ba7657c276658a5ace0b34ed3723e1933064e91f2e658c53a9e388c2a622be4ec2b24e8a72e6a78ae15e30629e9d867aa658c538234c51863041f48116460cb1ae2c09690cb26e5cca7ada0cf60c5591f053ca758c8f96757c55d3b4c5750429575d429e5d4aa9712744c4c519e9d8aba3ec38b493b0ab29c5a4cb0ab15330c2ed3b1634c48f8a9843b0667b022eae68cb9572ea4edbf16308210e67931196c38302aba7654c678fa087604b39632d2aca8613b0baa3e6785194eab9372ce12a32c53aaa23e4edb11871864ed5914354d1b0cf15e3066595349535)
(k 7 18 0x43a7626e514be98628ace89b94314e137594cb14314e2b20ee538b6a6eb292b0d8ab226e989964e99e1f4314658a319e146438315911f45142347d02349568cda9912acac8b193e15f23655c9f19e2ae58cafa864eb1a1463224380faa18b3634438a311a4b846a6e9d850c2d14e174518519961f59d47c6ea6a5e4ad951))))
(br 146
(br 103
(k 8 16 0x26a2a64d54b22e27451c5482356d2ca2ca5497d09d5052310ecc84689d0ab89d16351c13a9aafa659521964ad3717d20d2f14324e5453d1351ce48c50cbeb061969799d1372b628656c22535174b3aba11630c658bb2963056f16f03d6344d021c8d2256d0a51955b4a28a925e1a5510cb14e2ce4bc3b828c2529c5c5912242a43b8a752c2a44092a0a3164992744bc1accb02e922514a91432a2348a294228273a7ab484384381dc87235670aea6a518ae9ce09548c55862946368a89274f48ba721511ceae86712326a2bd631635b41b49b94104dccb58c8d1ce11a8b9460c332c8b91f15e39c9d05d23e39ca586d21d89)
(br 98
(k 8 16 0x598ab28d1714722e08d54c9b966438ee30c14b146ab8ee5cc9e847986918274c34bc28c5093d1574bc2845b10e4b828c5153d29644cab0fe1565384790e2cd1f09789793a47ca902ac694d53d332152c487912f06b12f23c8993a6493906f09d30c3a8ab0f212b27431953156624ad91f3249ca8213a0bac49992721d547044c6323e25ca3b0630c0ee2e89d226558a748c21c3c9513065c498823c9bace6489525e8b83256532a0a55949795b0a30a325ea89928b829c21cb345c1f88b8ea15cd388bb06a389e9131834bd232b4af)
(br 93
(k 8 15 0x4785194e9193527a09954444c9e9171514bca913d28631843957048ad29ea6a27a27aabb3a1fc1929a84e95d5444d53d22615a2742daa88655994f5411ba352ae89191315ca9594038a4610e9a9415a53d28e3742825495a265812bc16715e918ee1fc4bc548988379691124e464aa2918ea28618c9aae20de12a44c518b327c9b932658544548ea2642649f1132ac54c2a55745d5b04c8a891a156624a90ab4d431a4609f48d7708d654b8814e91ace50d6b14721d1f)
(k 8 19 0x504e710e30ca99122d29194706b6543c80c665a6a55c5599214326a648a12442a491845d730ea21c15e3388b9350ee14c8709932c73ace1ce15243a7aa3855c7390e48d690e72462864389e1cead809d1868b9421dd4713d4d4578e728c39c9529c39c32c31aa3a8615239d6d0fe49cad94e89848ca391213528649c0ee9a95e21c2ad47274c909912e4d4cb08727a5981352a2654c48c6918872bc598d61894d42b49929c4d45584c93a304e704c8ab10e4f5512e2246544a1a823a8738304a316621d471fd1f0584a932c2c93515650c3c8c90cb2452f))))
(br 152
(br 98
(k 8 18 0x106aa9231655742ba4ad2f4f49d84bd6522455d410538d27389592f1231029e95512f39c9d9474e42ca978a59ce28a9cb522722825f4e72aacc87396d6242fa9795d1ce24639c429474f49d85584e94239c59912bc8ab88908727225497aaa8b8014830914dc2dac4aaa04394e1865183792a2aa0f4ab166b484bcbd4dc690b49475f45ad510925748fb529a8d486d13b23e6846a541274898439692b4e496d0288da2757906f1a148c739c90694d53d14b23e39d9913509d21c89b125483b92f2b645c618b309a966428ad95e16d4d53704aa7a9584d4ab47c2cce712344cc9)
(br 103
(k 8 20 0x2c217b584a91674e4a282fa0caf21144ea861969389e8ae9472a26142b6b3af649c2a5a30862f2a29964dd2f15714b04491a654684349529e95748c235751972b255ca5ada1994f4ac97d57493a562ae51c9393755428e564cb13d1432ca2f56748c8f9371454ac4dc872aaa0855d3d26e51d3b091943234578c10fe49ce70958cb28e978a72824ecb98c34fc274a897d14151c50ca584eace2ce5cc5385948950d831654dc5b5472a214e2a4224cb4f56916312329c4dd730590634bc3b86b12a13a134a93060baa899611b25e4eca94f44f49b96d50d59030ab213b5b460d9d2fa5d53d13d2d25f5b91592645655115d6a52b04a84a9465cc2552305312a65ab28f8a8820d672864dc870892da11247c9d1372a4a30831465e85e96d565894d41fc5384684694e08d4d44dcad9675449c9272f4a30831dc186958af1ac4ac4dc834bd17)
(br 143
(k 7 19 0x146254398649562cc5d8a726e033946658ab9521525393929627aa289eafe9182555f0a706593a51a4652c598b084b9572c65d55f12356459a7a46815e27ca326e9aa821664381962557d4d49f89ca7aa382ec6597534661c438baa6e9aa7614e2a45653539c1462d64eccb0e72544dca38e75cd351fc515130ab1ce51d27)
(br 93
(k 8 17 0x9b96b15556cb394626a2a2aaa5e2ce4d56d015e418a71964bd3515a152aa96d5452b17d25e1969a96d276a3913060c275594d4a19a329659cb6aa2918dd0a18cb4bca09231672b265c9ba6a26ab2957226ae84ac9724612325e6493904d14e2c89aa7e27614e658d21511a4bd08f3048d0691924e450d232bc25e6584395e59ca393b043a565a4559474d44bca3a462c22bc1bc752ae5395208750ca39732762cc2a5131752864bc44a6a15251c2c89708d0cb276548975e459c5b0d2918a1a722a8898af1fd3d)
(k 8 19 0x15eb589545c4d428abe96d5d4b3893aaa51865a9639c918dd2b24fc8982a4918550c918c9a95e2f452c9a83a89592357c9d83f87527697992246cc846821451226548978fe065790812760ba2b4208552a427c2d0a91d55917a658899562cc24e978771526642c22e93b1ba1d420ab225c9a87204ad7d28eb49520e432c918c92ba28c5a8bd156ac865a6a6642904188f1ba6189593e2565182f9922ac4bca3a2611b4d4939662c86589f14225c548871822ac5991210e5644f8af1561412d29591b30c256afb3251c1d45e95f0a917a46c9d48c5a4559120d08512a5230fe2aca08875e42a29192715656443a722be48ce729d3d)))))
(k 6 12 0xbd29d1f16652c978af04494e13a598599522868fa7a3244aca399113d2965991f0bd29c9798a2b229ccb050d5920c5584aa3e1125381f47932ccf))))))
(br 137
(br 83
(k 7 24 0x13d045aea28aa6862a361222f48e95e28e498cb09f2cd2912927a8f8ab91b23a4f53339c9f828e62a521fc999412364fc8e89b23e2acb59534e451c4ac9c98a4fc5d8574df1594fcafa7a474b38bd94b28e27c468a927e3145753d2ce2acaf9412924a51f48c4ac2bd451824dca093345c27e4998e11f48d310b3494a189e9712922644395b2ca8c927)
(br 115
(k 8 17 0x28e13d2cc659472741266385523622c4885593a18e6484e9461563f89391b2f42cc22c930bd23652c498a9274cb06b1661f455c9d2bc08722c46c7f2ac4d8850c72a4488418b32742a64284ac9195308b0c6bd90a9e8a10429422e8324931f4488a592b274af01bd53244ac99307522c468a108b2acbd315290a597512231c515630c74e46085ea36b88a1aba59d1f03fa964e49988912950c46c296bda524e499a7a05997150c8917a30449894abe4cc2ac7f0b30c131ca947d1d)
(k 8 16 0xb51492ec54c4e9232bc2749318e2cd3d0bc9372ce97a720de8b8498b994d4f44392725611210628c5d89b92b2ae57a7a2f25e8518af5052f0bb1172bc95a322cc1bc8bab66288b88b93d27d331710a11760f2518a596622e2d69b8a291748cac95b2bc2bd3f4e445c6389c9172ec565233251f13718e0a6a7ab184f5592fa9c95b1a72726392b4bc256ab8c727c99a62037a8a4e45159b2e625e9b897ad652c9f85a84995e91a3e2664e89f2be54d1d)))
(br 148
(k 1 0 0x0)
(br 141
(k 7 25 0x8c96d26a09a93a8c8692cc272538954c45a8bd08c8f26188923a37c554534a71be4744489349c9789f26e39c2bc598a71435043d8578df1969a89c95515a8c89f15639d1f09a93923a2f455a7aa381863f8b514e37c978cb15627c9ba7a39c8c9674cc2551718a33cac8a3)
(br 139
(k 8 19 0x5192f3143a88928e5148e82725eaa251cad8a291d4d42f59d04391e9d88e93b1a44e5492ed2b19e25e2460a356cbb1422c662891aa29b85da660a32bc099675512aa314ab97633c544a588514233c9d0a35e499a5618a2ecb3464a786054729c3124a84cd5159cc192f1515849b8a48a4a665cc39923166176518a8aea2a28ea6a0a35449793337266464a962564dc28d6507d5542ecb29555245289986ea9629cad9374749aa322969f8bd8a3296192a88c898346421c51a6a13558c9f8549792924652b11952d750f226697a8a16628c1fd370ab2e62cc5f0a330658d2f0af09b314638b1976544951452e26547d14b37412e2ad672e628ec195f15152c53a3a0b992a8e965112314539194d41fca52ea9c8a5a828f811e598c313ab39692ae49c9f9334c447d25)
(br 140
(br 154
(k 4 9 0x8f8b323a4f8599060b990e9f94e51495939)
(br 145
(k 7 16 0xcf5649e96715a2ec658545672fa524256a88ab564b286f8a711f2bc5d8ab4f427ccf266256629252540a7304af196594a48a98cb1675248f94f12e9e8c51764cc678d619e2b28f8c511f4f4b295329259c928ba0b3a3e32ca4926494a686f93a1574acc52be2ac998cf4bc4eca3)
(br 103
(k 5 10 0x4bc2764e5712d44bcbd97631459caf1732669f84d877106a494d)
(k 8 26 0x5fcb3853567146538ab2f65c449a4e0871668e9392ae37ca9a7e13a32c598df2769b88e98e2862d46f95523a28c558c34bc62a7a15e95824c5993b13a8e8274ad0ea50d490a593b5c49f05989f2765253d72c1395d51d7042929d85d549272b284e54b475b704ec4ecc7474b2ae223a4f9452aad689d8a593b5c4514aa93b565a30474a5a7a53cab95b24e594aa93b5c59914b28a5549db1e14b4e44f9550eac282557527a57d7b04994b2e253c59aea50c4e8baa76262af9554ac2e26396529237c256b18cb2bc2d44993613d24c9f4bc4bca30c10529262bcc713a37c4b86394e26c31c9f15128a4e44f443893474c389708711eaf94b2cc58d2f146b385992f2ac4ed3f47c2742cd1f25699847c0cb18d2b23e59d633062564188f92626ea18c34bc06f9435d5874bc2aa8f98e4dcb28ab18657cb694d2762bc5392527a59d4b28a4cc4ec4ec4bd2b26e146b3a3e0de3b9332b64f51d27e54cbb))))
(br 145
(k 7 26 0x95833cacade52ca889b19659c33c51897a8e59caca562a20a293f4d4bf89b2be51c5f2ba284375512964ad590a72b2b085742bd3f564b089b6444d41d55d27ec186446e9355445449a89d2fe27c95ab2324b0a5e26a52d672828f85651f24e5fca989b19659c97a668e85cc2ba5e52f02fa6aac8551824fd1f1368e8a1a965246592b2ce9c847d1d49419626a8fab222429c4751f2825488fa72494a496919228d3d)
(br 115
(k 1 0 0x0)
(br 149
(k 7 24 0x4f44f4cb13d19655c4f95e31c6195b2764bc1932a49313a2cc24ca185ea8e196c79832ee2a21e44496357c126bf86109349caf8b352c182578c74bc6497914728c29c9d04e90e9d89793e8e847449952224bc9351925253d0b34e51f04f4b318e30cab8cb13a8e89509f21d3313d49411f17a51844af2276324610f22a4a9a3a5a4ac9492824f49c9252ec628cf)
(br 158
(k 7 21 0x14b1594e4a49630a90b307f564bca3e24c21d3f0b31265ac539632b626c9f8cb4e450d534741515e45093914e574a4a3e44829c498bd2d20fe9c88ea4a595712ae14e9f95329249d331310f24e9ba33c143474b38ab47c988c52be574bd93f2a656ca79272929781525984da728e94d1461baa088fa4e30c6392f24a33d370aea3e9d82ce544dd28623a939930a722c4753727623e988c95644496929249535)
(br 81
(k 5 11 0x5e82f891254448a904726e5d84e9512d451c4986b11e1dc4395e2ce13a6794e8f8b3)
(br 151
(k 7 21 0x1432c62580de4a93737c4f8ab3063b850c5589f2beb88c25fc13758c5654b286ae99e09b58d6709baba18e25c558cb2be2a44d89d19eb18b8b2619e15eae88f156d196714c5ac13aac889192b1a6a18e99a3a099aa2274a90a92bd2547c938c5)
(k 8 22 0x9f850c389270cf057ab29f8a89754e433d672544fc5c4c799e57ca39672baa58254cf4cd1d0dd30649ca3851caf86359c9f96306f2ac4f85799e4a9494c41312c24a87114b64433d674753b0c75051f0a715f0498a399e8e92a8f853aa65346188ea7623a939414dc55c3746795b0610dd3124c5513520c8aa26f96330657cbe97530a9c85493a3244492a52c47c3ca6e8ea6a49426e54c2e6a8a7e50cc69831375e4b794e4949d89d0ae95904db06678b317926e2869f9275c40eaacaee8e96513957c1634fca892719664cb98b32868ea8e1992968ea765245653511d50492829649939262b18530e660c4f9772be16657d6b15633c474514930a69dace8f82ae50c9d8932e62cd1d47ca493f26e494bb18a0c9276b39594cc87)))))))))))))))
(br 107
(br 139
(br 103
(k 8 17 0xc509c951584368b70892124e4a9aaa1125e48485792a62923179205370a887d0588fa1b4d699d3144e840a9a142254b74dc26ea8a5ea48b4a4e27218c284a311a18abd91105094651d2712726c5b5234ac53418a2854d332674b4889057a124e90229ad689c88a11ab691d03493a514b688d2541555445ac9518a4e9630814e4a299d2daa4a622ba4745a46287f1512345a5271a41c89c8b215ebc8083544bc8731461fc7d1221b44daba123314558b533a4e848a9a2ec27e4e4a595d164b752525)
(br 98
(k 8 23 0x494a4ac25c44497909b89bade1ad7313144c3b8aea4a162d58be9252c24c4a68b15244c44c4814ed3912b26e2725793f3024c5090c88baa46a494727e49c5b53b098a92ec84c4b6a92e484c5496e4525a91256644c5891230d29b94d0ad0a34c44e9922621f44c5490a6a62508cc89511a9d9a905695e6f4988a1495390b68ad4c48908d2620918d29b8b8adaa4a12a88a388984542451c810b2224739495044bc95820d492f69284486921e142b692729a9885b87713128c3492b26e64898a121122851356c2544944fd4d2ba2c4899371122ba2c96d524276d496d1e44944dd95352534655852f25540d2c295524a898ca8116448d28987724a5354914d0da98a72063204519491252c6c785196e15a8993150444c4c54942565)
(k 8 18 0x24626c4e5490a12dc15a5b94f2d63248d9112729d85ba5e4749380b32853718249c7f059a6e2922749515a5b8524a10af050a9a2696d0851b42bd1d4c42144c4af234604b2a4e112524b995327e49d5509198e56818e4c98f2bca4a4a12a2bea48a488ea72264a11271a4578ad44c4949c82b56949d1129c49c5794927695a8e12310616e10252cad2c28982996657889052c37a265b8ee24a4c53b125444102568e725e524a08b58a4a5e4e4a593f27616eb08988b196eaa83487748d97059a7628ca297b2c6276a99112824e57f0811791e4575492729283492312308d26c9d856863254a58b196654caf1ce9baa215e9582053129651c4c53b26e292af92f2561255ac73884a2251c8d09f9ce24aa484fd112624dc3b9024d844897a925b8495492624ad1356cbb)))
(br 99
(br 137
(k 7 15 0x10624d4714748d6d234559892f62da2d4568ab2ec51c6093f49c9789f8c12c408d1dd6d0a64ac979494a42bc56c4ac9f97f51c4fd23147246142988ca498630b121c594a382bda54ac298bb4bc4a4ab14714e4bc5d88716f27e5581e96216229ccb03748c51c52c4e4a4a8e4fc932464bcaf4f427e32c872b4c5)
(br 149
(k 7 15 0x27e55d5f046a4628a4fc44425557142af9262be9d884a5e948afaf60f61422bc931661263a891af6a382647b0de5bc1bd2f2ec24d2716228e2969784e4af884a5e4f4932b29493b09724a4ecb09590368c487aab89b93f5d437a524c4a685e5292c65354b27a1254f4bca729185690e49cc5)
(k 8 20 0x18f29c524cb96751c18aa3a9e4a52308f2ec9f89385bc4f86295e44553292574b1a8e14e314a4a520c593948cbb96310e4a4c52de2ae5ac9497f51cad8b34fc0f494976928919292e6574a79552a6524ad9514ec272918c51924a49f83144a453a7e918b32a613f48d472ae92853a2203a5d93b4f4588498524931492c40b6a8857c9f8ca3d8ad29e10929c3e8fe1269498a09c8b390a5249483d86e53abe24abb8b54f426c9e89d9491ec2b4c52ec326498a8a9e514c78a483f996afa8e27e4a49e87f0b10a7314af09351c18aae93f53c938960ca0b15447f15a26c24d3d0cb2ec630a39292ae534a2a9e4c413caeac225214d49139176214949494f46f48c51c4f45396f2b64a49347443a6e013231aa2244bd84d98a2acab97618ac189f09924c93a4656c8e8b12224a52f)))
(br 89
(k 8 21 0x9b81a92724a26214e4c54924a1dc56a26a390f0c18b4a4a5748987d16a37c9ba7e4ec2751b08dad62bca38e728a57c4dd1d262444284449112be4e51302dd1b5ecb68b12be5454913f1a44e50f29d3d0a722650ca595f29e49c9d9311495744950f1134dd2907395f43ca497624a53ca1937088aa214ea192743c52c9b9111125cca795524e39c4f94729250d291274ec8e84fa364c429c4949313e2369490f16221e4fd5f09f49c61c8da862924a4498b12ad1354c2ec5389d82bd3b12551ccb14646c29d432344d84f4af9962bc9f94f0cb4a4a38c139c504738a394e53d270a114e24c32c4693a2c42249b27d2b)
(br 149
(br 74
(k 8 18 0x16223a2c49e89d4a44745d8a7a5227418cc11622ba9e99e2b42b5470ad0a193d1843e8a713251cbb03c8492bccf02bd0927628420a4a4f4c1234074b68578e72b65d849412444aba0f265a7a24a5d94f33c568c9046d5d4f4b10cb13a12633cb113228c24ca70cf14e2be9b892a7e4bcbb0cf22c55c9189f9262da889821452c4c94a49b04994e4f467a4e0791223244583d94e22427aaa8578a729eb4892ac23246909307b10e51ca72362ed4913d5641a4a7a6233a8493a0f246892ada12614e6082e8932ec588da15e09d4947d07d29cac9312122343d04f42c52f24c4f53b6cc5f4cf342324ac8564cf46c1bc9293f51c14951c931928484e45849ca1e4fd3d13d1844f46f1494252313f0a71620e257aae0d2508cba5e15e2842489d1622eccb14715748d491254ed29574c5)
(k 8 21 0x1821822d4b113a4953d0284b126c22450982162274b54a448c5090924a274498a314e2d428c929826781025799e274538e21362d4648a09264944e8498a3246679475ec4c4508cf24a0b25a86093232c2c4c915a938236a1a9227c5248ea6214e22267a4a4ec2ba142524a384ba4aa18a4936244cf2bc10224aa199e0a129c8d24e9e89912612629c39c9d89349c4d82bca309b54c57c87892a22a1893173234cf3041365a89393a2620449312d50f12ea182e8b52345749b33c4c89332c26c9499224e50c27aa388f2744d95a08792619e234a108786651ccb07d11a2788f29c978539ce4ec424284a719651815946ccf4dcaf93b12653c948e727e08d24c948811928791311b51c57448949424af0a70a329232ccf0c639d5b0a089eae649c9f92663ca484f11e27e9d88790e276a38a09ce5698a458bb))
(k 7 19 0x44c2369c89ea4e5393b25e48c0932dc2b4328b24f4a7494558af05094e5a80e8893242465b92f29e324938b52c4324a38a70c946d51048c48ca72964ed2511b53cb996e1365a95b04989d4953d1922245892f24e9482121421c5511222da60a469297b2be49c5899e0498a115a5945595316a538af44d31)))))
(br 110
(br 133
(br 99
(k 7 14 0x11d155051d27254a723217a8e84f17f21c2b4b34c43c92f16713157451d450930ea1235245396726256a1212f26229ca19112b2ae898a96488a1a324749aa3e1431672cd1d2924bc919190a893f2968e92f44415a598df16a3b8b38a9a865746b0952220954451d29c2a48c88907529c9a94947d3d)
(k 8 19 0x10e474ae94913251c4888326631424c458d32ca4ec4180874dca1a32569471224c4588c152414e8797123e51c4891d4d4a91362466f8c31310d347c27a9f91b11b27a574a2a764cc2752707710e13499a122928891f2b44f48ca6a26a2629d8b12b254c9b81269a9654dca78a7a2256ca18274b726e9d85356746c42855d372c259452888a86564a293f09ba9e29c49a6aa98b989fa7628d3146493a1e14313d29ca11621595ac9e84f4519425a90926627ea189eaaea989fa321431a630c8d8794f4a385aa668893523e8e9660d315b15516a9b8791a6a9853a8620c59c4fd3d21216aa19668e94f2ba2c68f84f4b316e88812f25c9b88734c9189b4245b85ba9a4cc2453d2aa2aa53a920b74f53513716626e8e98626e43c0d2879092dcbf8d30b38a31495551b30621e9e9660a926e5ba4624ea3820c9915a4f44d54747c2cca98a327a4d4618b70a993d2665b9352a51d4c4bd))
(br 98
(br 132
(br 146
(k 6 16 0x5489b21c87ace2a628e53c5955359c4d9660a90b328c87246958418cb18225c4d81229d88731c2886911e26c24421cc734c21c4895e06b2bd0f2a421ca31862dd2f)
(k 8 21 0xa34ad1b51ca59712864dc978978aea2e9892315d04498529eaea922aa8b852c28cba8beb0652d493426255d286958ae92b58cb8a3e2fa1534ad3113151c87ada12358c18c9fa565e4b795556499859ca5a3e46cc4854865c708892c21c2518a252cc8b2a6b4d09892e2ae9595440b355454a6252c9995925e17a9184ed5d15d51cb397122e8faca04398e8f93f05d51f2cc6393f4ac91843a2e12f31c9f91724658d655048c8538638672a24c44d89718629214a8c8b886712e32d1f11f54575133584196548c30a325e51c8f8cb2bc2a211a2aa4aa3e45d752ce5fcb317529c4b11f50d2b09d9472828f92f08714a2544483c8b6959310af48c14a598c30c72f453ac6384388638af28e29c4cd172460c747c43863a2e29d630919310dd192a4830bd0b88cb2a612e9da56a894b1654fc4ad5b16545c29d4743d45))
(br 140
(k 8 14 0xb312326a21c9da7a2548f8a494d24a4fcb3a2e11f2cc53859a2e0b345c9556c2045489714e224c712f276a88a48ad8a8887534a714d53c5242cd3b37c2ccc305192f5442cd83097aa26591727692822e32657aea29d452a257c979712b28fa5610a32c15e21d3529a1962c4594870a32bcb31535e4a70af26a3e86084ea7a14a5189e89e9530a559cb325e25e1e4b395e54a4a5ac54cc30ca92a2c449c4d4b126e59c1ad4b59461a2e8784fc9529a49475)
(k 8 21 0x9582cc349332542ea9592f10e28d1f06f91f1864cc6949c47c395241a5472f212b4f451ad214e918598c343c10f21c43cbd29a1264897f28e2568f94e504998df2a459c958aa821d5559c95a928ba621643c88905386329a2c222429c18d3f4f50f27645ca904191f07729c449522044d8cb16e4386594610e45c8d8a718628d2b0419520c65150f01e551052ae68d8ee47c0ba1cc959521fc698974f42989b21c06f2a47913d256a488d28cb31491634f49792b31d25)))
(br 143
(br 99
(br 83
(k 7 12 0x99846465af216c1ed4352c6b452ac628616c45cae9115ac32c708a91331ad6307524c14c498a88f652816ca18fe38449aaa0e60fe299430d624c8c8324a8ae9351171c22d82d8a56942e24a93517a3848bac60672542d8832c6b38555631c29e8821264f4b3)
(k 8 20 0x1521524bc4f4ca8771324b85d0f2234830f610e4883c911272508358a190e2da464a18d320c4653d0f6568888544709522448ca7a1f44c82a48321c9f08315a25c9508716a16a54a9609f1ac3b94a05f27cc10256a0a125155d15d0c69c89594725e988ae8a8a12aa8998b54f4b88578a927a2cd4919747434c5749e91d13254a4a14b1755152b2e24f4bca3206b2bc1dcbd12f2d455cb314b57c234cb0af13d2f4d31310419322d5510a2af28c85aa960874bd0911a54ace27a2649c94113949427a92a661392d4525334441849e91a9a92613228621d3d0ba294494791254d455420cad0a91e4a48a109314c5285d15d1dc12e318d61431ac4c96b1491e4af10e9781851152c3465ac91a5e2b635849aba1395e53d28a49c24cb316b21c2649e88752d67099a8a4c49e898aba4649a82b4992128e8a4a8613d4cd110b3a62266ae8aaa121e49e859a3ab592a0a61d44454b45c7f))
(br 101
(k 7 15 0x569312aa1020991223f94f0a329cbd5741511fc2cce1524b88794f44f4438ad4948e858a3222427613b4254527a20c14e56a4a51c48a922fe98856966474a913924a12546c495514f44f51d139162a785489f22451d310a793e8ca6a1352d4254af0ea26a5e8a90b38ce2baa393e13e4485496229e51d7714149c1096b44d29d2b)
(k 8 18 0xa92729a8ae9554acc122e1822a45893e15215d20c9309329c5ed4324612b27a498c60fe08a50c4390629d0903f92b29c359461511fc9a87511a1c4772f427a5751126245c25d2b0794d40f29e9260971e4b112b22e8e84990a0fe264564712bc2c42325896b4742686112b13e498a8853a561624f8439261622d89615d5ac7f11913e2724988c9622ce8b88ca3a1629588b9191394d4a492b0771344f94e2c9821522564d42ce565352124648b89ea564188c93e2b4870c19525196a08ca565186b0f22c49d2cc09920c2944ea92474b30ab89d946598ad25e4f9170ea1464489304f96616627d1d11d09ca224f9192968b8af2c42cc5691d13b2248b8af1625483f8518c61090ee498264264338fe568ac8a31dc1c47518d5d1971342b4790930934c53d15d0b3312565315542668887f29e2cd3519345c27a9aa3a22e4cc9e8bca3a53cb12f4d3)))
(br 153
(k 8 24 0x9d0c31bea58794acb2a2209c96618e11a26c7094e14e3aa561663fa2214e44816635a224e888a6a2a427e549394c406330c4fa2231c27cbd1523ca7a0bd2722a4aaa364d4ac94b2c44d4548c74bc2f52726e14e2ae4aca927226230216a9a91127e9e8254a709b1d52b56418e9585ea6aa5849888a564492f13f0b727e1666989baa69e84b8a94acb14744ac4747096634c2a4b515731c4ac5a8d218e5393b04f96e2cc5aa2218e97a4a23a13d4dcb989f2f46395d26a524a7a4614b474aa9433064448d8aca564c49292f4242124e8a59492c517)
(br 88
(k 8 23 0x13f4754128a06596a49c5989fa828e94329253c4ac2864bc59a3a2be9189792766c6552b21e9f94f27652449c49d1d0b51be95a8a8caa211d2922bc9d94b28a46d2b0b49894aca4aa2aa85249b57409b32c87a5602aa3a9fa3229e5e9454e48b82bc599394449184c8b31525651d12b45c54452a92256a19194d42928caca15554cae9351354ac4d54125e52434d1724e2a29c923119595370b98af97913f5ac3a99616e0f62887515e5a85aa561590d25382a4a732c2a44fd6b22c3c97a2be4ac59a8216a2f55747402b4a397ab588932d1d4e49d9490a78a702a4a72be2887510e9f8b58a7286a98a7a6a658599262bc0692cc8b1262bc9d8194a72a46bd3509d95343c3a8ad13ea796e37c16e32ca90ea4ecb54640a71752f45aa7e5051d2922729588d8bd4ec14e8ca6a16a2f52f4453d)
(br 158
(k 8 20 0x95a22524989270ad0ea31ccb26a2cc144b70348611368e97a38449c958598548bd6044f93947415259893aca494c0a362246f84950f1730a12d44e4bd1168e96e0910ea3488932c32d491392560c25e895ab24d4928591128890e02a9665a84384748713e10ea496e548c318e8c84655305990221c338910ea4e4cb12637c2cc65a561425786595a1352a4b70ad5246188d92b2ba3842dca90b54d4205492f4a30bd12512e50892a92464568af12209a97913e5e8b347421c9aa1e11eae8204ad106245492a42cd2b09130c444338df19651c4454331c6b11b12546424a29d1908894e29e98859a4a87888aaa1374d4670ea0a721c444929661e4ad2dc4d4af2560938a72b5190951191a4448ae8d687829d192562f24ac894443c8445810d22452532c27cb509aa5e4c49b92524e48c95805ab6a928d88b1191ac4d46bc53c9b8a710ca391b26249cb30b322c4d52f1464ad0f30c9d)
(k 7 14 0x9b9271a745c474aaa225945ac54d4329629695927236292888df02aa3a444cb06923a4c44c50f212ac90e11d24c45d3710f22e49d310ad2ce25646c8895e31d430a8a5643c1fc591515e443d6513a27cb325415e5489a9962343fa4a24a23a958cb1862f451535088a569382a45e89a2a6aa96b2ba8784452b46ca3)))))))
(br 101
(br 132
(br 143
(br 142
(k 8 17 0x2c2ba8b110e6382a55d12e448c94ec9f84f8a70a195f0f6b0831831ada91850d2f5ec5857131c2ba2544489d584a916602b95e3185797615e27d2f06308727dc315f65d2b12b0b125659d3b12b2a431cb313b24d5513b09956459d6b1432c53f2b4678a589999e31c5dc2c456a8a25c9f8548bea5657d5114527e6393948cb5827c6782598eba96b0b163ca5a76256256639662ee55c1629da7e2aeaf8a726ebd89d95127e256678b32d6b884ec8712e55d2f4642ce5f52f167276b589993b12f24c4bd8f2d6b8854a7e2ccc194b14633d25)
(br 146
(k 7 18 0x4fae221c5d8a313232425c1a63f8628c3a224398e1464994b26e5687d13a978e106546d0992fa4bc5459517d524ad0fa6389d1c22c65f44fb0613e5194b48c555290a32cc254d589da222224f8e110e56c94a7e1464fccf)
(br 178
(k 5 10 0x13f18e27e2ba1524a8c531c6d16625e21c48c9488725407c638cf26cbd2aa2524e919)
(k 8 19 0x11133caf89593f04aa221b49c8a1a560af2546788912b0da4ecc74bd492f2062b0626523252b6851867a5e5244cac22cd5d12b25218e4bc6d27e9884d031caf16a28d2f2223122a2639112925f52319e0892ec4d9111462225893e2cc7d0c746448c1369184b12e5fc2a2ac90e6390f12618e5384bc4b8874ac246246958f244c4b0712323093e1674bc13e91a92af827c7914e18c524af94314948c5253b12f282b396d31d110498ac98e918a891327c48cb12ce21d3f1512cc7095a13e31c0c7524bc96127c31c8701ba924b8438918f65d84b92643c5395a07918e29d490c712e91888ac23e84389f04ca52545234c46782b4c7025c7928ccf15d18e588b30a3162538e1314bd13111104ad672b4898952324c499abe4f8ae8b38589512b421caea922ea2b42b4a49672565898e2a24e8568fa88a760ba82c4ad34c9f1528893721e2222b4c72cc4ed3f09f38555))))
(br 115
(k 7 16 0x1292f415d55427d4929aa891922217a9496212a0a70d4b112928ca902c4a927c2a529129129535351291672ec4a4b113950cbd13714527209d59d634d4c491933d230ad1351924e5332529784bd3f1232ec4bd3509797a67a1e07d2865ecb89672ba5ea262224ec9a9292cc16e464b10ad4bcc7)
(br 135
(br 149
(k 8 21 0xa8a4a46424aa8897a625b45ea6a2a2538a28b10a297a2754b05499e14e25d830ad1350cf12e4e8ad11e5f4a9162152a2a5e2cc4bc9500f29a9230d22089516229d852f25b4ae97a0fa2ae29c9d0cf5544d55d57d5103252f12a5d49a95d544aaa7662855d4b26ead84bc9f99e88848c4bc4649f25c8888ca764dc4d55f5442f2929552326789194e5d8ab93109892a4e8aa8c912e0a92244e8b11745398a126162918b319e246b68fa0fa54444c4aaaa388929310c528cac8aa8b126e49448c9292a5d4acaba2b2c682aea2aea554acada9a80951663c8590d20ee549315145395d0a28951e489ada6289f2f529)
(k 8 23 0x1290fe0ee5d8c314e25e5b8b68b6a6a47419e97835a520da5191254813a5bca91469a8b9a3a26eada3204f1dc33c1fca325e016ec792352ccf1ac9782e97654a6aae89295a04d55d4945882c648cc6a4a9a96d2b22c49793a4752915a50cb0919094a4650c9b813291aa257c9d8b72524dd3f2ec9509525e2c4aa9412764dc29c4a424c0baae86d2da5b92a29667a4a2ca8ca6a1f45698a1864ec30c8ca6a5982ec5b82544f9460ee5ba5214667a6a2b4a68628c299e4a4b0a5e1654d5191669886292926e56cae97a17a2cd13))
(br 103
(k 8 16 0x9d0aa95e1629589798627e5d8a74644ac7d043891962628aaa7e26a8c91d2ce0974649f097062a6a8c85a8c55249f8b74bc8b0979674aca6a6204ca5e5d93727e29c1f427c992bc5b8438319465a85398a92852d25044a4a534b09494bc1794744748909ba5e5da4a11d5e4c5a32918479792aa3884898a17f48c9fa6218a11e52425d612624645d1370b19371755d09a26e8e89791d5e408b1755d4a4a314b4fc15c2246d23225e8e9622223c83149895517425e464a58891629a9671e49d4aca90948f221c2da48c8da6e12297a6a26a4a4b112f4fc4d49496157426a3ea62474bd)
(k 8 18 0x5249f93118a0832ce4c45693754427c9b8ad48c2cea89522b61f4544ad31411e8c96213718348cbb1863149d4ac25662a360c52ed6504aa4a28a62a522528985693312a04fb069788702b52f48ca4a662cd25091a4a8d84d4bb4c44bc26a4752f2369989aaca2cd190978bd4d48c8b331412a4949892f4dc5ea520d34bca0897a7e574a98b318a8996e11126a53d2b12b095aba94a7612b4fd3316e01fd3f4cc70a4a3149589caea60c46428a9f98a53c4dd335644ac2a24e53f18a8c89ba9258855ca2a56495292ca91829e5343e92b4a5372468985d854595163265252de23a58820c8707d27c5e84195a2466284f8628992622f4a91512d49304995b464a29492c415250d25093315294ac2529286297a53456a261511a64a4bea4a2266295f2324d5334bcc7)))))
(br 135
(br 149
(br 148
(br 155
(k 7 16 0x5d8970ae8b52822ae5552f0a94956317564c8997324c126bb85ea5e0932f4a30a311e2b98617515c1526194b2262c5771ec2cd8f12f18657861827a9aa4a254bf9390cea6aba8b15dc4d559061ab26852f09309728d8f33c494a7)
(br 83
(k 7 19 0x2be0c50a32f4588b5282af926116d9829abc9412ba44428d3d24a679351621ccd999316613a89b36226c184888d13e31e55ca90aea7a2bc25cc198a23e55ca29792a253d312542f4628458b1ade55c429261422a410cc515e3794628a4f49a9629186298311b2a4c3)
(br 43
(k 7 14 0xb524a16a12a5491e0a925d550974641f45884ba466284798609325e548c30c51865184997a23228c9f162cb83144a86327630c978a35dc458b12bc18a4185d92e28c9183c98669ccf0bd0e23384644a9322246293d07927a2f4c304a8678934649914b30c9e9520cf2eca88ae98a26a588c31f42c42a53d15e5a84a89a952296918c349557)
(br 35
(k 6 15 0x2a40c51e4bd093232494988c51314d48f95219e4a92e09328228d3b2cc37822ca916a2c4598c323c1dc67897aae2ccaf057846aee3e8a91422ee2bc59a4a0f21463392f30c0fabb85098667846a822c49f)
(br 27
(k 7 16 0x22c134a90bb8bd2ae2ec284b524c5752309f16a5982853d56458c59a962e8578bd097923494a916630c410a916d48d1311319c18a2cc970a930c47caf0af33c48c678a91864f825d7f2961f44f8549425e8f212e1572ec578a909319e45aba26455cac91353c95)
(k 8 19 0x57c23e4d53b18a49577054a5e619260f265c61a461772a43b85e98a2ec599461862a404f0b4934bd570b52321c44485194205d2848f8890c331455d232a4544bb0bd2cc6f1251664a8498bd1763d81125491918a1465a93b1dc4595f0a925c598c323c17923e57d772ae4c45084b9664689893d03d1665c4a2aba9a85da321312ec8c8a12a428c4b9860fa5893e0a32b63b89717630caf0a90aaa4a12625c8b1745043b8f21864f84f8ce0449524b9462c43146185095526225e6292e0c525d791a15043b97a0a931425c3b8b11f448c8b1324a99e18a264588629421c42bc274578710ce2f55d16253c4c92a12f33c8b13b2cc22628c4a8a123424c678e21322c51927c27))))))
(br 136
(k 7 18 0x4aaa22b4a0897a322ba2764bc73aaa588a8a4a1192742a55d2822865dcb697911249c8ca4a25e254bd33c0fa6a55109daa2589194d419e60c8c86792a12e12e5aa76aa92347c39c112584bc844a824946192e274c388face19c12aaf94e39c8d04ba762c53504ab324942b4a715964425cc93521a965cc38d4ace14eac942224224e72a41bc4587d09d2d46181f42845d1764b95933c25c5713519c564950a919e538e71c53d)
(br 143
(k 5 10 0x678c92555f33663c23c4d55704a91e538c39769191915f5dc4653b)
(br 115
(k 6 15 0x13d01269e916ae94f0a71f4a085da4a14e544cf4d42cd7902ed3525497a620f29c82cd3b56c5445d8a726a33d19)
(k 8 19 0x5d851aaa19e14e25cab8cf4d461d4d15d29e554a698a17a33cc3067a6a9daa228a254c39675e4898ab97d0ab96a12e1dcae9762ce62aa2978186ab92e1dc61cab84798a2ce5da6a1865a817d2f13559ccf09529c30e1522fa5d92a2da8999529c59c971876742e69aaba09f23cc348c1354bd6718727c5392333a33d4109a8679862a42ecb555c459414ec32430d8728293a7a2c26a43158304b818a3791e1d53d2a45a8ad0a930c15c5d95e27a4f84984989f32a44ca1a7a4ea5e29c55cb784f4b69521f5351326249c862af21a14bd510892dec799e12a1415344a82b99e27ccea7a13559c5bc33d634bc538ca8ca99e2ec950a719ea58a094d2da5153d54419e28ca712e12e2e8790974bc8997722d234942ae5dc9ba4a19555c929412b24dd5132e0b1926929790b1a4aa09752ba5644954d5ec55d392bead856caf98a27c25cc314e2ec5e4ca92518356ccf2da51519)))))
(br 154
(br 140
(k 8 17 0xb79462d628c4942746b146a5a520ca9781e5652ec4a4b106d183274c5055caf92f2eebd8ae22c4bc770a6a4a22c618712dc4ed37045a7612e618af2bea784a4c30ee28ca74f42dc27615eaf96e24c53a7a16e5ac6348d93124a4ea520af132928bb2d6978e715501493a22c4c93708d2bd652de0e29e99e0af1766793d5b428692a3a4a82c4a727a2d44989ea7658c51a3e23e24c4c84e93d28c28ccf17716e1bc458a70e14952909920c24c4f456440853d3114694aae27a4b93a09293a94aca2d64c83385f08e678a730c9f0a311a29c0ba09d1c58730c32830e3493126e6198a254588ab9370690b693a6196e16e5346f13b2c4144a753c5a8c1862986535254f45d830c4693f60c2dc13a3593730c5a85b8baa591b0a79864dd3b4a44ec49a3e39cb3)
(br 146
(br 74
(k 7 18 0x5b8e70690c916662814c9793a5493905b93a2a48918318a498298ae88a5d8c605b48c9904c8c914449a8e0a9192c1a3e2c652cd482dd4724628e48931274d28c0846b525a4b9862cb716651c9ba7a11298aba29eb582445793e24c9b94694827a44a5213718c2988e9311311042996e2342587b14624c399521292245497620415e3e93202f63d3933c2a4e1)
(k 8 18 0x48d3d25e648812723e89914b1642746192f19e1924489928c2744f42523187f48c518fa0ae4c97629c1832e29e85929a1dc9d14e5b84c453818c795b49d1221b42463581163599e978c68618b75c46792f1229e833d2f6440cf18ac58794bc8f846a5229c58c4a49d0aa47448a7ac183595d38489016d2f33c2891f06306f27a6798a09d3152904ea7a2343c867a5e1a45a89a186314591a93845d0b50348ba5343698a27ca309d13154451c618628a333d8909d32433d3d0891656716514b2ec33a5da7a2243169e8894a448d1f051b06535671434bc52ce112f11a2ba11b2251d2da534268d60fe948c18488b3912b194d4f40f4a705d1910b29789eac2296b38ee678ca548628bba520b191294a8e129152448c918a474b71460ba0995346a52930c2743c96e28d4b0c939cb3))
(k 8 22 0x27a17629cc1b16614574a1ae627a27a538aeb3a614c8ace13d47493ada152225610bb53c27a8e853a361e55508b14eb289ea221762aa5394f5444bc9196124e4744994f2aa2649513d1761ac2644e91212329c954c42624a92f1461e4262b2a864f4cf0539110fa9e96130a54439d2f24e1cea785391124e2cc4aaaa474b105e851c8929e564a94c537048cb12365492f2622cc6493912a4dcc5151112444a782ec598fa2d4254a919e09f2a4649414753d09548c594053b0eab8b3a4646ca94f4c484a9922c22c833c9516a4484a8bb14e2d4ba8bd3323e82549914e2d43e8b328d3103795262a3e0894c4b9853c5d48947ca6898ada4dc166ba98a51817a8f98a5885548d95d2e64aab227616a4dc12e19d7508933c2c6afa226e49b8fa29cababa48d3d0254895542253152d29)))
(br 159
(br 94
(k 7 25 0xa70978d253c15a5389d2e2504bb92f2a43c96e38491a2627a589371472869c897aca56ca8848c51d3d474b58e12768f8cf18a05eca74f41793747c2984a8ca1dc5b9734a44f44a4a716e888475311222a4978b10f24e4e7)
(br 89
(k 6 13 0xd384691127c13a474a085dc8b4a52514744cb711328e2dd5f0794ec1764a88c8f229c628b139c13d58ca5a525049d88ca3a51c6293726229cc3)
(br 79
(k 8 18 0x4319e27a56c9894f2329491f008e58437a8e0f88f2ec2969296e1521765ba5e2845692627a23e579a32c61252bc7720c5382dc738a74648f8832c414e9e96d2526245b85d88b0792bc5385789514e07a5d91a0f25489e96e15a13a5b8cf14e12a264bb65c54467a5e2ced28a896d16ec4a4a57d230929712b2554b71610a11628e93912a5c5472ca1528f89eabe13d57d310acabe8c85753d4bc47c589c28982742743e8a74a467a4a4c414d2763c8c1a5e5b8a7464c3)
(k 8 18 0x4f4a0a465787b173306498ad04c85a99e8c94315e59ca392306f0af33c1fc8b1261261269191e09948c794944f5131dc2c47089499e19e2268e92a2861321445b5612a2625252b25044f5290bb15a888b148ca718611f2525accf226385370a3abe53cb886313d534a096509796a16a9482ea7a0e637812c9311d2c4a70a744c4a54f14527a174c346416b4a4679132868ca6e0ea9182752904aa460bb0f467aee56ca39614f4a694115512650d1103b99e286918c31262c6948919769789194525213a9e8f212653829d3d232554989410c627a28a269296e13129c4f4919621e4e7))))
(k 7 17 0x4f42845385b4935542ae5b49b96e5ad3118151c2842749512f4c49f0458de1f44998a9484c40ee4a8c55552928a504538ad3842b2979ce16d4a4286899672da9e8cf28e5452313d19e58853c33cac9472469e8b304aa7a4fa522b4a2a3e0a128c1269492a1314a51319e0a314e5691347c27cb147453c2522be3f9512869e85947c4f4a90a92b511))))
(br 136
(br 115
(k 8 16 0x13e2cc5489593f23a4d49792323606157c43830966998a31524e84a89f13311e5482596621ca71270fa13d4aca8854a4649c750c70ae95f4f52b26a49c630458a94ac3e80ce458a94ad3d2320ea93b2a0934ac4ad3508b4649390e2be2861f5271951fcc183a92b4642869e952999620a914e554638638be2322343196614e13d770a91622554f0a91bc4fc9295d29e4e49993e1624f44aa8e9597615213f6749a933274514bca7a14e1664d53327a14c378a79792356d08996613d4acbb4952909f1630aa05d8fa4a94126c4fc8b0e22aa8c92709f976a18aa92e9583e94e28ccf)
(br 143
(br 99
(br 145
(k 8 18 0x8e82c489ada5e4b395a0af16ab38a928a2269492f49415a514aea4a12a8e9591624e53f0ad4ac5d48ea3212f2d458816a5889558c5e9790e23d94715d24c4fa9228e6345b413e34ca752429d39119664308af9974cc5b52515d15d614cb8aeaa25aac61124a4244810af96a29c70a92bc85a852ca72b2ae939282958948aea7224a549850570e2a293323222829d5d16a504708af8c614e958a4aa22d82b4a391d5e41c45e4998d324c4945b6ec52ca8ac62be122998e14e5671511512f4c19471194a4a18e14fd3d)
(br 151
(k 7 17 0xafaa230aa4843a6a11208d2244f44656324c551452b4284a48862bcb514913926a438c613d16ab392b1142bc24c5aace308508c29490a10e22662aa7a4989515a34c57aba2ba0bd1555127c57c59d512862bd550892960a6a48af022926548aea5292830a9e15a4f42b5251512d541)
(k 8 22 0x2ec2a4930ca10e598af494958ad13d1ec0932a4468af0872b5251621b8254871761ec548b115a299430a113e24c5787b17a2c4958c205b0ad34ca589344c254570e627a24c698ad1ac9585e9621ec5994329ca7834cad10ea084f41842f49359caa94929e4d4ae8432824f8732862cc2988c827c932c4b584992a13e3d94e18c2c4a08ad15e18c4990eaf827aae93f2aa50941292254a787b15ac1821c589792aa524890a9284568568e244cb5021c3c89519910e9e85554b4a44549452cbb0254329525e44684495a2cc57a4a21c372822c40b1284871662a24b80d6448654f4a58448912c4465790872cc93035831ac69e828a23c338b31c53d27e52c4890e24c474b12ecb5099844a4ab09a907f1625694f0ad4640d4449292329e815ea595a15a588f62324752b1853b)))
(br 103
(k 8 18 0x2922bc26a9e9621842ed252321762862c42448707d2ed3507d1c2a383794649c950bb13513609b2ec9a9331462c43192a49c7d0b122449d194ac29e578a324a5082c43892a538b506f06b29c3185b49e89f15d474a713a588bb0a114e4fcb50910532bc9711d49ca909b1420b5194122389274ac1645089d26d5523a1330fa544a2a924a5350bb09712212e4389d26c3189f95d50c50c790a8a924fc4ea6a9e84b8a729e49c999520792544d8a90a913d1e4a1584bd)
(br 151
(k 7 15 0x14913a13e4cc5e92509f2ed3507d09f58c49983286958b50e117a0bd544494d3286ae85e8e14d411d34c9f4ac2f48751c1764cc9f23c0411514acbd0e227a4746526a2244ccc92324940d35545e8fa4646554924a5149995a129274af0a30ad494a927c97)
(br 79
(br 145
(k 7 13 0x195524b096d0c64ecaf84e83ea5259c318958568674bb4aca728a4cd5f2769e8b089fa7a4651d14717915d1492ba1d8ce2a42a45894e2753d12b15a4fd1d2f42529f8a38ce1a653a4a03f8ad1e4bd2ce2348c8a923a07f4f454aba49497)
(br 175
(k 8 21 0xb884b8ad192245494f40a72823254911a384b31492b4ad9122da4ac950a78a752456942272ba853aca1a609992a28c698af1472c44ea5613a4ac890b329d3d12b28428aa495aae8a784d8d312929228a14ea493907f12e50aba248538722923ca7a097514ad13d584bd0a72668c8b18ae94629c151524959271f48c8aea8a384b31490a4a7658c1f52b574539a617a89aaa2322aa4f44e8bd29ca90a09330b3126538a393d5552b28a4e51d00aa574972523e9474f49382564a93d1f4998a959c2549e8a929c8c88c9395d535)
(k 8 19 0x12e13315c2b434c4e9662bd6732224ea5a4a12e5e89a90e5042c48d85727e09fa4a9394f2baa583a9272f459c5555121c23469927644274970aaa92ba81242ee2666992e0fe43966a49291c29e8518a49294f4a7813a254b3122a489e992554328a315e2ec9716715e929274d47d16714134cae91913f1124389727a3089f813d5743c929544971f425d4f24e9585084fce12a24e49389e912504a7a9214e9589ea8a27a27a324949a614e5482cc8955459d5157428aae9492aa28aa88489c24a84f55d27658c89927272226a484f47d504165451592262cca5853a7a58d3f2b421c9d85497a4e49e89ea7e8e827aa59a664c2a56314624e52cb34945045b44a93d6cc524a8ac629230e9e94164c34d254d547)))
(k 7 16 0x2561764383895249412689a7e28624c578a92542543b0a3226c785d8af2cca716726a2cc0952bca78892cc6f1523f85080fea49291f48c92a5045a8a34ec14e09329d3f2f6a38f612a4784fc508a489f89f96228d3d2a44fd250a90e2058a7e5488a498c3ace2922b85e92b1eca70708af1264653f017a37a7a11d07c7b29ca7a561761bc578571fc31853ace4a84f457a5618c8f48c0d64983b0a92665145e895ace918b309d4ec97)))))
(br 103
(br 149
(k 8 16 0x5a8c30952765dd250b392aa7894a8e28e4fd610870a928d4914b24a2ba50c928928972a49502f4a72ee59ca392aa7851c9516a30ca094f1c452c5489516231e51854abe28e2545ea862ce3189b28427430ca7465550a18a72a24cc61a960fa25ca316229625499a8e24ab3a6a04389550c30ca70b3ab2a89474fc246a885393a50c50d6309525ca9167286b6809f21c710950bb21c9b0ce51d3f13f2a44b819c2f4a728e9f92913f22425ca9574a0abe2ce9aa7a12a26c2bebb831a8643850ca890e3882865d9365dc48d3925c2aaa8a8e162162474ae92a4f53511d1168c83b89706a12ea184594223c24a284acaa2b39529785d44e42f54930c5894f2844a93315b2de6544cc30d5947519282095322a4a6a14128e2a54b49527)
(k 7 17 0x1e4618af1620319225b8a714228c588af2541464fa4a1474d51b11948c2665b8bb0bb0488a893d474175474fc358a31472daa784e97692a4627e8c85894705a9628e9672da93827cc326612aa793f13f4ec15113aa5a3a938712329a84a82a8754648ea36548bd))
(br 87
(k 7 16 0x1190a917608c90e5d84a9292322aa54ca39764f8618bb2a4458aaa729585d8fe09515c8c9470952a4b109ea32504c713d1520ae589190fe8da5e18e18e9c81bc34ca131c56925292a38b31760b70a960c75045942464c70bb5c4afa7e89857c2894f1bc9283da522b4a7)
(br 99
(br 147
(k 5 8 0x28a12a4946d12523428429d2547444c4cca296256847493145043a66a894f2c446a321752f529)
(br 151
(k 7 16 0x13908d4a4a18b1a7e24d130bb058cb115289a864a4494d327257c9aa7a52ca882ecb524a27a89a3209e97627a92a7e05d96a8e9590bb4f4a088ea4aa88a88bb4e40afa7e5aa7a09111252d5524aae88d4a52b0a48449a62b492a264a4499510438d325289a324d533)
(k 8 17 0xad13e4e53d2ca5748ea460bb4a4b89674943169296717a4e45892621c49411d54c0a12d5832ba919621624492509510e3845e9760ea384a74f5130b191d2e292ad62664653b03a84f4bd24aa893b48c50d7710e27a949332aa9584ec34d3f5545693928a50c8e852d2b4f424ca709e9434aca7945162918a4a6613d09359c70a461ac438bb12919552ca7a569285089991d24a3f869a7e27e91824ca91a6384a194e27a0ad5fd332464944fcbb2525b8a18871c21765b8be2720de2cd4553c34c8e843853a522f4a11751ac2842f46b2dc4a49eaaa1711d49e91d08d4a45e8258fe548e127d1351c28e1368e9354acb294309328e9e85e4a3a565b4a29554a40a94f52b2525b53313346416204694e2b45daba2d44fcb14ad3d2ca09ea7e95a3a2563ca4653d5f)))
(k 8 17 0x1595c4358b127c27d5f29c3f94305c4b3256c68a48a7a56b685897a29ea2a26a3853a3209a88752d2504aa4a28e57d2b1251ac4d4b129c23c4749f2de53cb2ab214951cafa269982e65ad535548ca520954f4568a093a226aa844d331761265697a2929a84e93546403a923525331764ec709292a5254bc17306b4ad29d13186aa9351134954725217a28e58c2be49a269984e9765541249a87f50c1d44f9624a52f13d2524d45388e9271624f49f2564781869e891a4a4085495a46c9388d9275542c545054a5e22c951664d40b32864a4b12aa27492aa253a329f827421d354bc5549aa322ec4ccb317a4ac97))))))
(br 99
(k 6 21 0x4bc39cd5873ac6292ab8a3a565ac2c4b1a5e13e2a6a38bb2e22b2958931334bcb58b71e45257505e9ce698af2ba94824ce74949f91f26248d13)
(k 8 23 0x24a58c9ba7a09d16227d2f18628c5d8ac8a48a3a7a57cb72624640918d32a65ba3a9e93929213e8ca5e26e4bcc51468da6a2cc25e8e86f2f429e9493515a4648e9712ce9384e8c51864c49292314224454a7e27e53823a5984e9764f89e94f13b4645d92f5245489497a48c46d3f1352366796747c2a49481fd4715f25e11228ea693d49cb70a94948c9395242369493147c25ea4ae259c23e24d472be48d3f13d23a52c9caa68982b52f149282254458a28a9966a784e93232a99a5247413e504a6a664bca794928a3149c8a68c51363244c88d0c52cc274d30ee1664a8629221662748d8a593311aa691d2a5290b31629ea5625e13a58c97858a9e52c22c9909f29c51497a5646c13e1bd2b4cd292725e8abace27212f2f5335742cc2cc9d09d4cc24c539322444ac9999214e56a4a738af)))))
(br 98
(br 132
(br 146
(br 99
(k 7 14 0x12626e50d2f1952b4358870af27655c4ec55c5c49494a4989d84189b2349195128e5781f443afa2a5491712b52f4ac126919490b62bc9d9296446542e25684195713615a69aba1232b5670372ec0ee24d712ca48a5e3844dd2927e8f82a457a5e4cca78ca92347c5ac4fd6525e15eb88caa925584ad2f54c25e57857ae216c4bc9351c1365545554f16b5cd5d0af4accea5238513)
(k 8 22 0x46813a9195e8793b057a5e1562da2bc24657acec683d43c4dc9789312b1832522acb2a1e5793a4ed3512b52409d4d50f25e9f82f634d711c24ed2f14e0b7256978978af0af2ec24cab0b760d0f08790e385670af25c4dc28caf29c9da6a5255d01125188d13a174cf13625c0e110e28d3b12f524cf14e528ad4ac57497833d6709daba27648c8d4bc27653d712b52b2bc23c9796e15e8991607743c9b89a99e5244ec55d0f14b15724c12e97a762963484b95e312b399e19ea4a5614714b4a429e0ee654be98328e59d7b4ad2f0f625244ca393748caf14f4ec25e5789b2ac0d24bc87a566793a18633c8994e1564ac2ce49929011d674ac8712908f12955d2b276a5825c4d94f2760fd5d11e07525c5589d1dc4ad0f4bccf1b42e243d2f2b4a906184983c9862ca10eb9aa6a5850c872e24a5470af0c651849a2687949276384b312303ba46524af14e33c48ca496751c708678ad4bd1f))
(br 154
(k 8 17 0x2364a92f27445c97859a1e11707943d8d11b304166ab8a72c69b95b234aa8598b10bb11710b25453a1e468be98e418a91570cf2a42a42aeb392a21e97897ab2c684a91607725e8b825e33ca91dd0f26622d9d0830a726e878952b25993a0a355c41967266594be95b14e08d117524aa8a4ae68588ba662ea4a95b1f5394642dc5994f27e33c91ada13b4a49b8cf2464bd5d0a7a1e4bc4bd1b24656ca493f2f429c15e8b86f306564588c325e15745c51afa15246c6752f12f13a3e85391a25e28c588b7952c699e29299a322865e897a625b52b)
(br 170
(br 112
(k 2 3 0x47c95929)
(br 139
(br 137
(k 7 11 0x29c4b09c8da14a29c4dafa14ab3a3e07d51c8513a14f09d55c852ba5b84dc1745b31ca48188ea18e268a92ce28cad15d1315acb284a48faba2b5390ad0faab85b89c82eaba31a56cad07b4ac8b2ae15a599461462cc54953274af)
(k 8 22 0x8aba8b895a10e4ad6715715a594a296b276a593f1623122b5391292921f41342ccad16112a20c4ecb32bc5f4ae89509a0f25683e89515a134428630ad2a40fa259664baea27214a9d8da15e2948f13b274a30a3946274a70294a32e63b810a4b8a91362248713a294b308715e4a820caf2663a84a83c8a525cd31a30952ccb1933176478438baa8e53ace1ab12cc7036aba6783128c93a0c1a76524bea8a0925452957462464ada32a28c6495aa581c8368c1a8e3789c93326e4ed6b1390fa224a506d32433c33c2bc8357423ca31740c26395a58a3e0d212e1922a451caf136438a71a633c4e45989c8b35f45ac5695214e4a85487d6445ad6d28d1f08f98919233ca0ace0539521522ea3e2cc4589528c5456d5d531))
(k 8 18 0x898a384e8bb0b315e548954fca1859a6e28e878aca722ba67a3e54c9482daa4939286594aca3e4fc0ad4fd1f28ebe8c486915a98889a664a442c2724a4a19495ac60ccf2ce5f412627252a16afa3e4fc53d47574c70af18e0af5745389d47c6799d1869582ea8fa5615ea9a822721431492ccb3a1616159c2ba8585995a112418932c4c70b328c32e50cb594529252cb9961574b398d27e4aa3e054a9233d1f46c1664dc6384992a85a6215b0b128e4a8c9574a19594ad3b)))
(br 137
(br 99
(k 8 17 0x26224c1765a4989370faa48524892fe5cca7a724ac949475744fd6d15d112294be830a9e2fe4d89347c5b429c9b059d2f2248f97324c1d52b29e4648d08b0c14e4136ae8958fa2baa38a91d453c9792b28e4a4858ce11711a182ae92a2a4832bc11a858b715221ca3813c872165041751726251c52425a4611e308b691a8f95a08b03c92a2a6a38bb53cab16e14729e2995e2524389783c8be56858a560ad50ca70b124c24ca906b2562548d09326cbd)
(k 8 17 0x2944e54915a5ccb289317a1672f4a9037b1e2b4ac8932be51c9baae058a3e2f5171262ad230b34fc2f50f12350ca70a483c97a51c548ab2828f88f88f952918aba562925b42ccb5aba13628e48c8b166062528c908b28e136ab91f1d43895a27251cb692a07d07b2b429a724c48c99d25628e2b48c85955cb28c2055d9129e5944a9664c56d16b5742b4ae851ad614c8b232468a783a9362a456d2b1760792b4a7a8e5ea2e57842c439470352a426e2ad1722c45c5e94753c2f49ba560a926c4dd2b254af4bc4bca985d95d14917a9c89ba8e1623249b13910a449190bd2b5171261492ca8b8bd2cc4a49795d43cb7))
(br 152
(k 7 18 0xae88bafa2f417a0e233d5d26e548698831763245ea2e0632ac5d8a90532f421cad31d2f14925617a1b5171660bb1d57d14915a2e8490d22143087d11a19e1dc8791222e234579925189186855d59443cc9252624a392a21e2f4ae9492ce55ca085eaea4a4a5ada15a2a519)
(br 151
(k 8 17 0x1610bd12a8b92e15931cad04aac22f454851d6717663842d8553c33c638af246bfaba17a18ebfb468f8c2a8654c9f812633d1f0fa30c578bd31ec282f425caf21c2f4cf0c719eb08c3276bf822e33d1f1262fe5788f97ac2b3a958296ae9431522c633c4789317650c57ac227262ca395d1715eca193b31d1f0af18e9190f2569b82562b4a912a09b99e4b89c9565645d97a17647821cad11e4ac2b49189314a2c49592e0772b4589062de1f4bb0971061a4ae8b110e24c4d97a6384a82b4d3256638918d33065485d85126e5e95e8fa9210f2dd79)
(br 148
(k 6 17 0x5186d06d55cbfa2e50c1f57527e8f847ca3574ac94b0208148790b10831752c4295b52b0771852c59116d5c4348a927e574e0959051ada2ca3e5e979)
(br 143
(br 139
(k 8 17 0x2564389b99251cab8cf1472c42564ec5c4c92be594a097d59c9198928c584528919760a38bda761996758455c91a56578b099ea584b8a384b94b19c3da7626c53899ace31c679571472c5830b316d3244acaf14e33c2925189512314a324af19e29d831950a72cc678ad2c451cc704ac568f2518bb14759cbd057a8e23c5e8a3afa33d4b4e409759c648a52cc478b19a613925c5b4d32c42c47b1560b14e4b08a933c63afe037a468a8ada3c8cf14e5e971152a38c489181e5616f4b697a4b82ecbd6745286b412e9d92b31e28e9bae2b084a8972820de12e5499128cc297a5b42dac79236258d0146a48622f47d11a2a57d0311622943b88f1495f46845914e224638711472a41524b8af18e1c5232b575)
(k 7 19 0x17615e56815a9fab2276be895126638568fa2ba4682c5494e4b689c84fca924cbd01844698e5fc15a3c9732f49c8c9564b6863aba2c64e45d49c98e43c31d3f19258831857a92518ab98952d2309718e5642ba63a722b29b8bd2cc5d45744ed6714660ca5ac2a385853f5047086dc58cbd1c20a3524bfa7618e58851827e2b8f663b069184b88f18e29c58a8251c58c48d832965dcc78aba8e17a9d99e21d2b))
(k 7 17 0x25611a8b953063ab2a489d856499a3252c87a46025d1726655c954648d1195940ad15245c87b1a9ba1651dad02469591715ed68a90c722ea495a5059d0fa04ad574fc1f45245252b28d1713943c46a325c454afa5b4ae8bd)))))))))
(br 133
(br 140
(br 139
(br 166
(k 7 17 0x9d89da7243c4d55729230416ea993514928c2ea419a626a2049b8b72de4a49d9575cc52454d7506d43c5696626e2b55b2c426e878b190e4ec98ace26e4ec276598bba6eb989bacea58aba5e02948b3325c45248153cb7867caf16eb28a2aae9c863afe0ad4dd5f08116e15e9ba961a6979291454fd13)
(k 8 28 0x35209aaea409852be56cab9a91f460b1a4ccc096514a654bc91a5849f9292924c45ac3e8a55545c4294b295ace8c682bd4b27e5d844d9d0b752d550a726e14aab92927e4bd0f2622d65693a1a6272c68a31652945542c58d2caa48ca9520794d43029a9332f24096327231aca9292342ca5e48d2aa15ab0b7a3364cc0a58d1376242b51f2ae4a49ab3aa28634a993f1134c44c53b29e1754c50f23e08911f2263494f14e3e9994e55513b069a7255c22415e9c95a8995b23e2ea9d93f5241534e51320455ca906b102226ab98f27e4ecb38b193947c8788fa624aa8a14f4e4bf9732b647c9d889a6259c9f89caea4bcb097123433c8782cc33c59a9e3e89d5d455c21468c4e5491f44ea9e51843d6721c11e3ea5e020c448fa0c71f4815d5392aa59c5d4bb13a2629f8699494bd1f09795758d5b4d57d))
(br 99
(k 6 9 0x13f0ad2e29b89c9664bc1ce5697127a4fd1318723e5389b867858a7e53af21021134bc4f449a7e39d3315a534bb)
(br 89
(k 8 21 0x2ec6f0a327213aaa94d29ca98ad1165e44c42354515b08525c25d370ee12955cad95f2e647ca70b98a74d57b13513755cb295529ab8829c1a4950415c4ad90a12a9d96e14d2143b93f59c1a4594c190a59d5307906b12a408a52bd4f17528610e26a2bd4d2ca57c604a2aa627a9489d11a538ba8274a755c4993b2dd8743c13947d3511f15e514a68ad1169fad60afa7a2ae2ae9b8a74d50f2b214e25d67044a6aaa88795a61856a663462dc2d69c95529c998c352415a5882c5494cc4385353944c274468b129ce7)
(k 7 17 0x8f8bb0b29312d611aa294e8782ac9d95e2ae16255a1e21e4dcb71571a62ac83020c58afa1653913a4f4cf12f2ed4f0aba7a534aa8e719e25c43c73916292b3843d4f54c0bb47c9b88b25e16273a9e33d3510f11633c4510f08b39c5309aa3e27a20d3f26e33c3684984093127a255350a31b50f08701cc875aca797644c9d1132b4a72a4106738c6a2615a9b92f16e9984fc831671671814fca70ba2b429c6b43cc3))))
(br 137
(br 148
(k 8 15 0x4588f94eae9271ce09115547c5d460a72044a6e5cd3922c2eca75749398e13731ca99272cc048a4e5eaa623c4e4e753c25e63a6627a2665d94d04b18e17a518a6a4eaa88f94558c27a5d9660fa39cc9524312b68b196d20cbf84e55d2ec2edad33a2f44e8910a293922c509ad1492a609b17444942ae85784b2f55517327231c64c2bd392945da9a1370bd5cc23d6d4e4b88a496d075122ae8a10910f22bcbd08b275550a78d22f4bb2dc2aa5b8e732517)
(k 8 21 0x13f11f099a2eb18529174fc204af2a622d39054b5e15e418aeb0e57d2f11715227e6394517327a3a8c949c1766384593f1d4af83297a91845d4511654c5254b07d11614ea49530c928e2044a84d84690251cbc840992a29730c919454a2e14ea595e08d2a68b88b94e5fca1a7e4cc5ad27033a2e29c2bd4d0af21c449271534f4a19660af0a927229c97a8a535170854cca588bace2ba29d3f27a2d69391e2ba15a4bc449532b651c9393f0bd55454ca292727ea48c945c17a9f94e25e9e88b8bd2cc45c9f92717a9996e2921f41f41f55526c268939550965e82a4bd19429c24c8923455445caa95d2256d12f08d0fa1845588f9129c844a8e29c2dd552b214e554a92b451cae8a708f2e667c55a2e1bc4e52f53429ca98b193928e14ebca7e4cc93a7a63829cc71764e410654a92185194bd37d31))
(br 143
(br 111
(k 6 12 0x1494a44a55d0a90a34e428d2914952c9f8b12f42a56705ea922729f96725419e29d3f2ce9e85d98914b13f48c4ba7259c58d4909714ea3816cbb16225cc387927e9498e0bb52c2252f162083524b6a525cd17)
(br 148
(k 8 16 0x15213a4fcb309c96626a5483ba7e578cf1ce2da09ca465545298e27a878a319eae85996d0b110f4f55d0b32ba51a6a12e16215e4a93d14f6c4d18a18bb2eac3a6a63c2bc589261626397a0b325c6789f8c709c98e68c9fa7a15e324b35745750f5ac7d10f0aca7a48c4995228412a43c49c8d84aa1e2c43d4f456427a598651f42c44d0eeb684a91a9a81635748d87a9e96d09a5542a46d166a483889110e28420ca927418f554a2aba2aaa481ec8d93f2c4418879529a8cd93a12a2a4bb13918743c932f4162b98770751229e9871766394e29617429631c5e8d33525d555574292aea8a2ea60c18953d390b155d450a14fd6d09c9372fe56c989855752f15527517)
(k 8 18 0x13d43c9f9710a30ab4d413f1673064185d9664394f13d31c2f4a34c4a90a95c42c94e2d62d6aaa92029cb31a45acc717a988c214f1492cc63863aba12a64a622f4b88fa1a91a65482bc3b9a6648b3034c599922cab19934c49db066240a928ca48951494bd3111aba8a4a7e2c4a59572e28b828e17d13cc71f40926394f0b34fca712f0d24fcbd057c64afa51858c7d0d32c6ae8ad17a9784aa8e1465d8a28ab07d254368578578ee33c63a5e0ba5e887555174c539)))
(k 7 14 0x24e24ea7a7a50c50d0f08797ab3893a2e22e438a396721e32491a62087a9e599232ba4dc4d89a94e2e28ba9656459c5a53d22e21c27e43c568af112439374c44d55946c18e5353d2b22cd3905988b06f5645385e9620de22ca953c4d49f9492da2f533059a9e4cc9f8bd5e44fcc714d45d29))))
(br 135
(br 140
(br 139
(k 8 20 0x1832a628c2a45544a81463b92a2bcc892f1f57d0952965c48d24a59c9b89d96b2964e4978a291a4dcd092512b2c652c9dae2c6aa2054b2a28c5d16e204bb94b162568b389389c85194e95841a96176978b38be2f629d2512b4dd5129ea6873a6a2ce1994d4ba9672746649d9311525689a89d82bd2552c4a93a2b4a284aa62a7859c950af494538ab94b14f29cb3931274b30a715a9b84dca72e61525c4bb93b24e494b9a961624ed4f3324bd4d594624b2859844a5629ca793113b594b3afa14a2049895a584468989370c7a569789ba9ea684a8b10a9a9a234959026242ca4aa620da2c44095aa284ad4b27e0ee55d2f12f60d2556c52c978a59574ac2c428aa592f2a459a9a14d55c6d09a8a51dc448b11162ae428fa0ee0eea58852342a44e94225529)
(k 8 21 0x9b97324ca78a52aea9a9a5984e8b88c30a94945b9269e829c93255291c2226979670931521574dc20d4305bb0e0a933c55b0253ca704e94e61a7a04793a4dcc0a4a0dab0659cc884188f6345393727a308408a50d227470a4a4a8384a792a2aeb395525e1312553d24a12a2e9370da674a298d0a5650951574dca6a520b1a9e28c4993725c578a709d27a4dc4199e39d1f05ba6e21ca585f17326e50c618e729c0a754d3731a60db11375bc2dc28aaf9530b74ec1acc32524285395e1dc73a9e1772a64985395e928738a747cb34d40529955ecaf29a2ed252aa24a679352e61069d91f29e19e7081572f623a9a11e398890ba53ca935a1f4468978af22d2909498621cb314f39d2b))
(br 146
(br 139
(k 8 16 0x538b38a754448d911022ac14a1bc53946598b712b07913a5989c94ea58cf05da569785186b1861864587f09d25c30d2f08b21c4786184e84a4952729b88d28cb712f2b4152a59565082ac7910e2542ac52cc32845b07711e29c2b44dc5452b3244dd472ca2b64dc64af21922f23bb220ee0c64e88d4a4a305325620ca912b20419eb08771462b6b982ca488ee5849c8a94dc5cc504274ab945654a92720a1574122ae9461e52953c6f4a78aba46204a09392a295a9615a59416559c5331e4dcab8ad9652b54b05690e10eb68a5b06b989ca5611a2754f0a508d3245695d28cb309c8ee4aca7855c55da9122ae96d2f2514b0846a72a58a594f2464c45993a0ba2ba2353907d274c889cace5192a04a46b186bda5654c418b0aca05d4acc94bcaf)
(br 89
(k 7 13 0x5cc5cc5ecd194b2b6a991324ca78898c34ac8f8a7852aa61654f41a4618a713d54d7313d4ac5584a88d95321d6724c8f81dc24c9759c949a9024d732dd4b29e1616a43ea7aa3a6a25613d14c4e52b54c54d470ee53c2a65dc530ee10eb094f07d0873245486a55315751c694f44e4a34d4af)
(k 8 19 0x2bc9b848a722721c24998323e48c288cf0e1105730f205d8915753d26e9485b8a3a3ea784989490e2ac2dc948f22a6b48948b72d22d255a464bc678ee12625ca78ab28619e4f51f0d216c890b705591eab82463e89114a4ba3e64823d29286246ab861a6e246a389194e11ea084488f21c22421d3d01bc871265792323e14427a0dab0882244cf29e538b481ea7a28c5590615e1564b8bb26e29c4391e055a3e5793711e2ec46ca1857a9667833c4190e24ca71dd3509323e8983b848a8654c5695b2269795210e1561b8cf27a44c979551865089483582b4a92522e9132f220d2f12933c15250d672525dc67a4615e14330d351c22ce1869e91348c2bc8993516727a918bb033a521462a53513514c8d8a993524e9e99e49ae60d64f49786089ca7a1269789e94659c9517b12948c6ac05d1ac6f04b24649a5e54ca78a72a42a4cf2bc0872a4930c654c538545232bcbb19927a59cb88358974bcc355d2b)))
(br 148
(br 166
(k 7 21 0x28ea78c08ca4bc4bd370b114f15e1f4539570a7b4e4bc24d3727a55c93846ca715e438a793d2cc29e604b714cbd09317a54a260532ee194aba264f49b8cf186b9aa625e3b817a22c54d372bd1312e30c67a5629e5d49594b4d455c614958b35749ea6217a9f917)
(k 8 20 0x1562e65197a4e446cba94b4d45880ee5e94b29eaaaba4fc51c0bd29c59aea2c42cd4f0af97529c91a7a9a94105983e8b1112baa6a2a42be2762ccb187711255c7d2469a94f2829e94b0a312a2c4988b982bc7105995e3f8a313f2444ba7a1463b8fa12228c4f4b1152a089ca9e5eaba8f83b93527e17a8b82f53f2aa4d4272ae94b28d1f15d2ea4fd311852c44fd3d5142ba1350932cd752fe9d85d577504ab94f0418a969ca70538de14e4a829d5d33c5494f48d1f4ac0bd45c2f55355495a5e2da057a46b6a5608d8a39572ca53aa62dc8f94f2cd3d02bd2f4ac28ca72d628455d472462ac5b91f5745b416e4ddd70b368d5d0af0aeaf69e85ba9e05b9161f5535cd5509c89354cab97301c5532dc54cb995751d3d09e91655853c5baa64c56b09cb0a9194e2ba53cb9ae216e2d629caba9e2a69ea8a0af15d21c930af48d2b2f513))
(k 7 23 0xb5a3652c378832a4a78b30f2152938c94d49793914109e9060589312a4e714648c6785929cc1a6a14ebc844ab62a23c8989921ce56c598bd4e4b7a564dc4a84380cf27a438e71462c4a715653ca90f21f42acc94d44d53902f5351f53b1c212a17a3e85e89a92a624a72824fd2347c17a256439372bc5384f4a92ac22cb728e2cd1314b2564bc4bd3126e4e517))))
(br 137
(br 146
(k 2 3 0x23e598b7)
(br 152
(k 4 8 0x9f85352f10e6395f12f4ac598bd)
(br 115
(k 7 17 0x11697821d3330e6395a20ca284cc8312f2ea2ca5acaba8a534ad45c0dead94d25e95829c504c7145524751712a62a6a08a724422cb314526612c831531532a4c9014e3788f4cd8f2be2bc29c53c5ea9aa2829ea3a8a4f57f2ea1529791b4ac2bc1361ac538af1bc2cd2b1230d62e97363c2bcc945d290558bd22c5991915a5ac22d4131a063a52a785094e48c4bd4127a95899ace28a40895a929c95d)
(k 8 24 0x2ec97927047c518b32aeb18408952bc47ca11490832bc8b2f20ca5ea2e24d390651390a347c4e4b727e23257a2e5a4aca461765492b12f2aa5aca29591264e55b15b15ea085b85e85e9662dc49959292b188b93a25ea093f14e99829a958bb5cc8f95312b4bca094912b21c574931662dd3d1c251c1472ccb725e25ea68aa91749c8fa520ea5c448c48c26cb71d48b8bb13725e33a7216627e9e89ca4615248c53ab2524a690617622e9ca324ac4bc939772725aca993d2b22dd5b1c22ca5245e953246a093328e4a4c7))))
(br 141
(k 5 13 0x2ba494494cf0b3a4a8b88ba6e2924952b067a568c81269a99e4ec558a31668f8e715e29c988a9)
(br 139
(br 152
(k 1 0 0x0)
(br 88
(k 7 25 0xaa94509d8b34640b2a59892ca332aa97528a8fa72244d694729250451ca288f92b19ca794923255529119246ce8aa93963428a8f97a13f4e4aa85cd3926e3389ca8a56ca384dd392445494114e5255d0b328e504aa9395345342049b95b29a4ad19129574539492822525e8ea1229a85552920c648ad)
(br 140
(k 8 20 0x5f5450830b34ad750a56b42cc5f47d5540fac1b1a15e5d96524a4d4368a4848c6b18625d4530249c23e50a721f45292526a5183da9a26628cc1847d670fa23e5193524a29d7d29a4389f95a23e534194a6840a5660d5b2fe29a4e4a792b2aaa48a8a6e0824a8578fa2b45292526a9785d8b1854976978958e11764a8959462b49d083195534a88951755249c82854d14d204c485487a174204c48791a63687d14d4e4c6a8a29a0a461aaa252256aa94d2749a8ad0b329c92a9617633c8d)
(k 8 22 0x1a45243f89728c3c8870b752c9fa4a15a14b21c2ce3b8b328c2cd3f0772bc9283f851c44ac6c195d07f166b39252ca554954e454a3e53447d352ea292292be89caaa05794920c5d8a31a68f96515a60499951514b0824aa29124ccad8792fa53c409495e4648a929a4d52f0a32924d4648a925e47d4104bd5526a254b997a15528d6d19d53c28caaa6e04893630c9c9470ee5ccbd29e2354b04baaa2aaba9732725955d19d0a712226cbd0b5a8aae9710952cca396d1755cc4bd4f1550c596e4d4db8a53365c54b2669b8c952426e53cb994752c60c97a921463e851851a922cc58c7907951cce9395d4296a493a2344bcbd0a30a352c9b973166438a8ada29617a5196d5149a9550b32551f12328e5b451825ca32b629c14251a928f8952aa4d52b12b2964bd2518f53529))))
(k 7 22 0x1022ae4a4af1362c4518a737c1466f8a70a323e5494926e0955452f48c9292709f9164bca599e14e73a5623e15e21c4994511e5248f8a70a59be9193724a25c73a56b1821c618a314e6f8cf1ce9c85392b4d44e4b309592312303da46be9892e2564951234a44ad6737c598b71ce4fc9a97619ea98246384be8bb4e448c834fc48d2f0bb1ceb3837d3b0b14bc4bd5b19e4cc4dd2914a24cac9254aca988d26a638ad)))))))
(br 137
(br 89
(br 133
(br 99
(br 142
(k 7 15 0xab93d0ae88f55c15eaeae29b99d0ae8af4dd8105ad754dd6722226215e2b4be8b09a652caa9311314a55d27a8f8bf9112ae9989c9ce0358a70de57a721c14e4be95547c47852c2bd8f116b58a9b029b8b71932aebf839c8f4cc2de9991f4c51702b5552c42c4a113626e47c889392242ea44a6226e4c4286c2a3e4442aa6986f6ed79010a9c8b508545c55af20892153355c0de34d792bc4e4aca228c8a691113355c5a8889162f25791f4f53f)
(k 8 17 0x28a23e23e46aae22c4dd432fe4fc50cc986b31a285551192ba444575292669e88c8aea7a27acf93123c1624793d13d4fcb71292623428c93f16ea6854c9baba5f42da98a8e67c4c53f2fe4a416236884a2e4cc4cd290951424c48c8fa047a323687d5b55504fd191791b4ae9474e4999310a15fc94a9a2b652ca98988255314fd4729a4dca488fa522f28c9334f429a8c93d10947c9b89ea5227e4449eaaab88ce15d4a4be9191294f447c94a8a5346a4a5aca11c23c498de27e2aa9489ba9a47c9eaae26647d112ec21222299a7e39c4fd1716b49c10e08b5947f2853104dc4dd17424478abab250d452d626227258aaa1a65ad651552128885aa7a8f84595d21208a22c7f08111a308992bcad0b68ad5544e43ea122345942b4524894c455c9ca3e0de23c57a22a2854cab4f41aca49314a4c9))
(br 115
(k 5 16 0x2ae3253328e16ea98a4a4e145525712864f42bc325494a44a5171092f42b56723e266ae8a393d1174cd1d)
(br 91
(k 7 14 0x2ac9480ad2f4848671fc50a6e55d7f05385eaaa325370a71164251928e10915a9ba72266ae91113723a51cc18ab21298a7e17a4f45594d2520ab25293a722728ca9e0a68a9594555814c45354913729aa285691e292a7815a59446a723b82c90a27e4e4a14642f529098a8a648156999532b6ab84291e2724fcbd47517)
(br 83
(k 8 16 0x1550fa2e29389d28e23e51ca595f1572ee5d9334f419d4d093a924cc2ed2926257c57841a8e5e8a4ace05ea3e9c8a497651c525092329b8a3aa61428e84f49ca3e28457447d8955451caaa3a23a9b93304e5a747ca1a624653f013a3394917a5954708f2ed310d317653c950be90231e98898aaa9c8a48d4aaa9482f4aaa7206f4a49993f20ca10af9394c54d13f05a97d5aca9830a9a182369654e41dc579761572ec8d052aaa4e8a68815c5190a692913f4e55706989d2524fca147c27e8fa622c24c4bd0b508b15caf47517)
(k 8 20 0xad264528a78fe9c820429a698c2594328fe9b89d0a54a464a2e03f9a64c49485d2aa8b89d1173245706711e5d828c4e9491161f44aa2e4f54700ad1fc3585617494a2e2b815c9513622c98a9210916512a17494a2e2b93d0fa20ca30ae93d15d431370fcbd13754c063275174fc2f216a4c453cbb464458712aa2329484ea928b85daa622e4a88fa7e0c64a53d142378bc8aaaca19b06552d1f15a9c94311f1429f8359654642844e4494a42d45da7a1422924f4490492f42723f83589a2ca308bb11e8ba6e22c870be96a4749489fa1226493)))))
(br 115
(k 8 21 0x11e49423c4aca0ace594ad97f28e152b58b724c57d3d02242b49b1528f98eae8136a194f28eae94d25628c5b8d652414915236927212b685091a4f44985496e47d2908927a67451d6d29a57c31c3789f1ac57aa62f427c8fa2e1474a4928ad2ce4642ac5e9294cc8e8a584453d24a26472d2955c938674ac49d5311945c574a99474244750f0bd47c9d15f15f11134d3311a5344946cd2b51ca989296e25627d2914743c8f869a3a23247d1713916e5e94e23e13a9392b28e1929485389d0c94a4a917a14d2a5090c4a524d8275091291295252721e2b4ae96e11e1f44e94d464b1)
(br 139
(br 132
(k 8 20 0x18911298817656a8a17abc8b714e2ae4e8b104695a27c5b8b12242b45892a2ae5ac88856a9aa48458abb262dd295b429c2b45fc52430a5243987f2b44a9129c93715e29c112a389cafa98a3ea292934c02051f28e2622c9291b45d94d17aa2adab284e49b8af47c5489d0d34c45b8b5a52176a4aba0a79372662a4b70a796e4eada5342dcad0fa2da6a49488b1622745b4b726c254444b12ca2665f411256a728f94d17d2ca2b5311314a4d35541b40fa9985d93aaa8ad15e53519)
(br 136
(br 146
(k 7 17 0xa281366155d14f15e358ae9891f54514f5252912b5e4568c68c294f0b7296469574a42bd2b15aa389591927451caba822c22325d84dafa1764ea7e0bb4fd65047a8a033ac6a28a314e2ec57ada2742b4ae96d06cd7155c94854844a52325475145049d34c55d3f064c7f5145389d6944fce147c5b527)
(k 8 23 0x23e4fc29657c6f962063aca9c8a914b1634cc6482664f9a62bc5495aa4899b0a57d1f0a4a665d95b29e2662dd470588a32ca2ed3915e2a4458b75049fa8a0ad11247ca48bb1bea28508a496515a9989d1765f53f5845842d2568c92922f49c9622752702cab697d2be34c4f93f0b737d3351519056d492ed2b04495d15e52cad94e594a08ad06145ea4e2a5470b6a8ea49832f2594b127e4e416d1c2b59654e43582bd391a65695f28e2e2a289ca828f91955406d4e4b71421f44e8a5a5630a2252723215e47cafa920fa12a5e9711920a953c3e84d97a2dd5523217a268c485b96d25427c538d6112a387706b46434d9d08c95d5b4a3b1a2da3e8bd1b45b48d51529))
(k 6 15 0x494948a38aaa52a48508770be53c4793f13e2ed5705ba525e850a6623a428a396329e4942d6305251254a44e54926e24aa0a9627237d570928a523c6cd7f2ae37c8ea7e176ae93328a8f8af)))
(br 112
(k 6 13 0x28e4944a492a4e28e27cbb9274f414f4a4b75342825ba6e17f23655cb18bd27a8fa7e0a74fd671495742dcdf0df54c54d1d)
(br 136
(k 8 21 0x57450c49434d3d524b3a8e2dc5545d91d57ca711e24a01fca1574bd0b51c42ae3055f26c4940faa591b266af9a614157d2747c514b7127266b393e16e09f09f2dd5551c569252bea9827d474ac2c249c958ad27a17a5745b92b23a4f4af93ea38bb2669f849ca486f51c4fc1521145746116a524a1a3e286378a5a4e4fc4fcd351c870c653c15d08d1849383095a29d1f11f5fc37ad64fc3383f05893f4cca492527a4a4494698b50ce2ba4fd091628f84fd390ce474a709c93350cb5a9ea395623c15a475330928ce3249f91d095142474b115aa396e638a389e84989ca9259d4724a31c9fa3e10e5d95e133176af852d3316260c939532dcdf)
(br 164
(k 1 0 0x0)
(br 160
(k 6 16 0xad1291811432245dd254f4a7892ac25542c4ad54cb291f16d0f25f45693924e2dcbd0af4ad0f2122a62a66396725616e47c999534fd31)
(k 8 21 0x17557d3d16e9494529a2649c94343cb08ad094a1e2dd3104f52516a28c2f20874f4a6aae5b8ac8a389f2849296a4e42d4af03ba8e5d94e56c2dcae8ad2725e8534a389e9195e4ca9372baab93a16e5748c9620a72f252ca68d63525155d0a91572722745948b29a5baf651cc49270c089b89baaeae94d1812d4d59654f56d0c129a28a1570ee5ba7a6156d0fe6245fcaf16d0c955ca39892a525027c5ba369e9892fe4dca293924a2bd4f0a28a2a3a555cb24a08b12555cb70931752dd1b046ca72eee5b022bd3d16d625194a50f54c6388f831cbdaae29e8fa4a13754d3117a8481265dc464578b695f0575535b4bb91a4faae2a50f4a46f857a8e49d2b02d26553115aa39252320ab0b70a996e51c4f8ab55c1449d0892ec578af97a53853916bc85d8a72725a4b8a4a9ea1e27a588aba6647d3f))))))))
(br 99
(br 83
(k 1 0 0x0)
(br 93
(k 1 0 0x0)
(br 80
(k 7 23 0xa928a448934a429a15e9ba1653ca195515a5149192f24a4c55d2ce16f2ae51c1d45656f28eb388ea2e17c37929156858479261264f92f2fe53cb8a6628e53c579571be4bca28932ba49c56a7a4aca493f0448aea7215d4cc34c7d474e72464a44749c94545c2a493051d3947494a162229e93127e5251f0ad1272162b5532ce10288845a7a2329589e9295749f949272474b1)
(br 71
(k 8 22 0x1672ba1368e93324e0fa1094cc4cd1914537e5048b2b49c91d2c463493085826a3a14942d1963430899912555b5119097a8a5344995d4cc44541292d585888ba1622e25e24c95a668c88c8a6a664ac42d67112c68568ead085692f282554a693911942c4cd1d60c4741168493905551729a588858fe135332b422c8904d26c42c930be15a444498b523a554578eab788b899a16bc8568b104391713e2c6588c927299a224256526249416e4d8b14a41ce5890b2522249f89b4f4ad82c48b84a94a4944f841885a2e0c642d67162569ce08704695a3189f1922ce528c116245c949ce4484a92648d1f)
(k 8 26 0x4d80fa9491913745caf24e859250959272c494a8e24e42c28685a3a1364752912924e4bd5509ca168c9251fc44454c4d92b2ba94845a164fd3d09316713e56850d1153c5b97f04595a53d2f2520fe1a65689342c4d93f4cc9880bd14c7f11a27c3095a24c59c568fa13641835b4628a42c1f55d24a4e495085aba588a18a1a5e2c4b589321648ca3b320930fe4d88315d24a4e4950ad2c58f0ad16728625450d2f0ab51cb58fe24e4992310942d8507f24a25e4a96b0ad2c4859235ec9480feae8589560a64d9ce2ba4982b50942d7127a4c42523f95728e48c26d2f0ad4949993926242d1727e5251f0c69554a49792b1622b4b09412324e412a73a3a51439ca392f2ba53d250b121649825e13eb395a5893909f4a442d55126494a28a18ad4744d93f4cc2544445c49291d504ad22e15a1844bca0ace45d6525208715656a725142b42b53922e4a44a89324aaa96127e5251f2621492564a93f4f489)))))
(br 86
(k 7 18 0x43c2ec44473843a7e22c5894e2ac699092164cd1715e13742c93a9214e13e1768e8af0fe5484f92623ac48b121623e164a093314e9c879132524266858ae8ae8ea8f8c6ada0205236350b2b64bc99a9224c5d822ca72c498a1227a8897a1526492b)
(br 83
(k 8 22 0x2469c84cc42d3913a7389c8fa8e89ca8228287887aaa4c48892927a1c46f81110d4479331333049e9522464cc9c8d62523e9ce16b13d1f02f4b71564fa4e16e6fa922224648594124e4c4578b717608d9652b6514879ce4e55d24e444998bb2165e92559c4a48e8ab0bd11d574489ce34c578bb2540bd55417a514aba52504888c127c4a539122464929ce49c5a8bb12943d5313905daaa5753129a23e2c65d8b724e53c57a4a46428e494b593952c52c92a3a5b4578ba8bd49ca695d2ae948aa89f2c62c4a494d2824a533024a4e88d272a58bd2ae9494124e4cd1108c982a288c8bd42414d3051d25285a2e0de9021175f49f1525d8bd2ba4cc55d3d26e1eca194d24e17a878d31be9f88b8a589e84fab25e4aaa665055f2320a693e464a294124a4e469a6656d8f1332f422cafa521524654f0a914b2364e4bd2bc1525e96243d2b)
(k 8 27 0x9e96e2449539c648af23e37c5a8bb0b728423e4d8698504849ce5c49b17620c87a522ca162a284a499899a16738df52442d6123e1ce5090f1764e49502bc954248f8bb106505672224740e72844ca3a23e8489ca9223a28a859491764cc9c92a162265410e244494aba1ce142ae9412ce4e439c88a92aa84dc7384aaa616e39ca14a45d93921644487a7a08e8ab24e4cd0b09947c9e8a4a5204f8ab4e55d284e71262ec7d1471be43c4f86faa69897a12513e5089b16a2ec6f9120c139c8f0670c1216494a088f14a2bc4d891a5273858992136698b505549293649d2928e5b8df45c0bd22e949251124d8c14ac11726c5e94d12a4f46993e37d3f)))))
(br 140
(br 99
(br 83
(k 1 0 0x0)
(br 158
(k 1 0 0x0)
(br 165
(k 1 0 0x0)
(br 89
(k 7 15 0x6f8889762dc45c44a164d44988f85d93342c5b823d0b21c47c9326e49d670afa160e74fc9a94947c39d2b26e49d590fe2aa47c4cd1710b50c2b4a9a8a27e45d1129a2169a885a5249c2fa444e710e4243689315a9593923a4dcb1)
(br 80
(k 5 9 0x11f13911211d2252f04aa3e3f8ac99e88833911272474b10b12b445d0b)
(k 8 24 0x45c858ac95a22e2163f89315a48d1f25e2b24bd292662161760f4a50b22ac578c1152264cf26c58842c42d6726c26c85aea2c415a2c42b23d9764a856856976264678f22665ccb399f3225d4b190e8f8be13b15a5893325e0bb1364a4951592b42b52f1492c51113324c1628ba122124e4998b142c6b0ad10b0e747c950544b2a122d49286f18637cbb0c2438929262569785289b33c770b1109216b38390b12b44252f2525447d04d4a4a3e45c9192b33c4589713e1ac428af0952a44c8b51592b433d2f1172464d4a691d0ad424b112b1624996720c26615ab390916a8f84ac548b527219d6733c5d888a522128589788495a17622e8f9232c22129896516d42c5451d272514aa93518d4a4955d44ac2551f2c4890112b3927256359172b4133444ad08895a8b9232b642cb125226c25447d11252978564951670c649c8b95a4bc9c8fe24a4ac9319e2ec8f))))))
(br 89
(br 158
(k 4 7 0x4d55f23a4fa3e23e9d953)
(br 172
(k 7 21 0x14f2eca997121e4742b4d342ce70ab85d90f274a69ce13a5788d2b64cc8ea6a021d3313318435a99af28884e9624d44fd291165344c9ce4ec61a5646c2d67392b0e70c14fd1115642c39c6093311a9a8959a613e5a94947c09542c569ce4fca491b266474b711f49c6f937)
(k 8 21 0x2d423e2ae4cd0b29ca4885a12494e708594e8b93724e2bc5b85348e9433050f0bb2ea05684a2124442b517151594a4aea2142e9ce216368df22445c5d93a1352662a28e92b39c2ec8590f47c888c210b224a49530fa234052a893a4d410e368998439121fc5da3a1f44cc5d9552ca5448f8b088faa28e96d1842567390b1262ec9d11ab39821454748d92b21e42c5da5226a22e949332dc950738b3a229989da16216a69290da47469839d5526a34cbe94515a4744ba3e37c13a13a9a9492a60fa8b89f9332b44d50f0ada1e4a499a56252a69ce23c24cdf2ec5448596e4dcb1085a1e2ce8f9432a237c8d92726e085a76738bb15e46c9b91f1bea488790921654443ca2a3a0b5aa25150b16e12a2350913a988ada4a49c56c8f90f23a5cca69492629493926e8b92b28c23e9593f29a54c9a847d1d11f2244e96d1622224a45897612a568b745d4b)))
(br 86
(k 6 20 0x14610b294879232548882588f8934244252314654c48d1721e444a91114ac524b139c56c812ec4f93d1a610b11e5484f0ba1e44394b16227c9993d2dc45cc3)
(br 83
(br 158
(k 3 5 0x27e888d347c9f)
(br 84
(k 6 16 0x4385643a94d12c4f8e623a1d49311f1ec2848312b216ba859d3526e5181f89890945ca4843c4713347c4c4a321c26ab9923175444952ec28c859a612a43c9a96e0952ecaf08792b534b1)
(k 8 24 0x8488739c24d0f1a621e679552722bd6716260c43c39c870d30e721e4a91b24e48c2364a86b524949822dc5a8c314907d47c8d86d24e48cb127c44430413e738bb4fc4d4cf1562dc1b5532aa4a827495216474a68d62c413527c588752aa4aa92ac84d4b296f2b68791f52c39ca301c4254c1444e724e37c39c8b29634c5784a8459622bc22c4e8af44412a474c152c8499e14d4fc33d0f24e48cb518628d2b09a9462ce5d8c32a22ac578c68bb13728c2ec578b726e28c35927262b399d27458c998d314630c5a8b75b42661fc4b92a2144e88115620c2c89f19e22c5a85195e30c8d0a318236885827e8593516e6095311f34c558af25484a3a13a26a4091f1292542745a99ea5814c518424c128a4fc731062624a49f89f12aba9ce23e558b515e34c5b85ba9630c8705dacea6819e528a686910a9a91634c5a96d16e23a2c86092a4444086d2c517)))
(br 80
(k 7 18 0xe714525247ca89332968b8608618aca3a6793d12b2c45a8b744439c4e51720454422e9599e2569993d59c30c296679512524cd175c413a5b8b515630c7393d26ea98458e722e9f94904399e29433cb11562bc6084acc11622ac4694927a30d1116e16a2dc998b123e8b93e25613a52c4f8c10b54ac9b8af09550c5199e30c09f4ac5199e47c9b93f1025893d43c3050b05ba3a2bc2dc9d11a4a4a9)
(br 71
(k 5 13 0x578cf0c126c2c68b93d26642c8796e0df30457a5611f2564a9172a49f84996a13e5d8c3)
(k 8 24 0x7d11127c5890922e1766f85d95634c2562564cd112b24d4bb11728c698998df1a62bc5190921615e28d0f3046b03593547d370af17505191147cab93145c444aca5613a5653511160cbb1352ac4f89990f10f4d44bd1713a27c1768f95925e5c4ab90f2922bca188b13e518ab12b21e5899e216699061094d425c47ca32ce4bd1713211f2ec8493e37c4d4ab046a6225ca91a63b88e96e1170b1a6e55c4995311f4fca195909f48c958a688d13226a8ba167388ba964f49797613509d1524c44b89529e8b92f1025d88b2562bca31560bb204544528830ea54ca49712362ac5793f2aa4e49509522c02945c8d911254409622221be8b88e9824f88883b9821025d8af12e22245909146958a933c11629449857a22424518a9156679a611d45c4a5232a250c9e84bccf4cc8d9272b64dc9f90b2dc23e1dc9e89d12e4fcbb2d49b)))))))
(br 143
(br 89
(br 133
(k 7 18 0xce0ad4c48e93250c2f4be89cada286a2a12015a3ab58d329d3f0bd05ea624a9470ba1aca18a30a34e44c5450bd4ec5885ea7a0b11f4c70c1a7e18c55a22ae8ae8a79622b628c21d6b2725384a54f1bd3516b0c94ec3255f29e2eaa294b14b4fc588b0a6a4a517)
(br 141
(k 4 11 0x13e9f80666996b2ce2b47f13a24c4f4b151c4c55f)
(br 115
(k 8 18 0x5649f86989f9529d88d42413631cac92515284ace57c424b59431524c49ea8e0f243c24c2ec54a1e9fa3a28a54431254a624fc9294145c14b4fca3a125649e89323a9488789994156453ca09924944493925245d3504e53543c9e94725217a8ea5613d0469123c8a905d2c49716322e518505172525c4af8a592b234a181e52b28a4a4a9099a7a1e5352ec2ed0905c55d266654949172825d8851be27a928a74fc4f44246f9175b41e4428a114a2b4b1026a7a1a4a59092ce4489491726a4f42344782b24e998439624a8cc89a8318a6b68589be60c849410ec0c62b45496226c4697f12a2f859ca595d22452cbb24e11231909494c709fa525c4ae852c8d45c254a926a4e8254429090a228c58853a7a0a64755f0df162558a8a2e274a90ab49cc1129089252424308f21ac538a334d11)
(k 7 16 0xab892a1210e4aa8e12ab58a48438bd4444252b04ec674451d095aaa4948e8f224a9a93e0448ce4a85a88e89597a0ce6992a0fca7092ace5d85088715a2740fca71fc12a5391e2ce2ec970a59822f44b81f44e96b27c7f05b2ce5d8f21762ea2e0ad1428b93f095524b29352c40275471e49f19c2983f0ee126ab8ad04f96a4384f92e23c4ad3b4f44ecdf))))
(br 99
(br 83
(k 1 0 0x0)
(br 80
(k 6 23 0xae8ad1670298b130a2f4b6b466a4b08ad20c268b68e225627a549452c6584b89392548b97f4ccaa82c6419524ac9c8bd246554589be2d422e574224ad5e454a4a888a193925285949)
(br 164
(k 1 0 0x0)
(br 71
(k 7 21 0x5889291752c11a2546b59cac95a37c4d87d39c9184899e162498568b142c2725689b93957421d6111212a988418a1962978931362944bd2507d234294c123a848990c127c2b42663d8c914a2649190b2544385d25e2a2498cf0d62c4929522d45d8af)
(br 68
(k 7 24 0x9522ea895b26e8e9551625b4b29712c2514a092926a4e49293d092af20d60f64386988d20c234bb2b44985693e12a558c10bb0ab494978929926a49b16a2a454445c2ad672fe55d3324e50c9d93f1675045959126a51452d550ad60c37d751352c4b0b1212a5b5291334e51111742c4a44e49884dcad4944d869893182a087d12f272c1aba4fc958ae951272504b68b559c282569621622555528a47509)
(br 65
(k 7 18 0x2544942ac5845d9525549513e2f4578b512f10e5683c96288845c9b15e2d44c99e0a8a7e5689faaa48c15627c4d8872b25845d95aa08a8a2e2da5552915d09f12a5689f9432c42ba4a96d5c460d171115d54512f4c48e92525659d09)
(br 62
(k 5 8 0x64aba8592f24a25e136438ad0ad2c4b6a124f442d1d)
(k 8 21 0xb39591635749784bd672620ad514952fa2864c5750955947f13133c254b59392525049303f92a6a4b114714307f2ba48c5da8a24c9c92a262272979291455655b26e1c57902556739cac92325245d6d05d97a2b25695d2da2ea988564ad4e4678a8926505610ad14350494931136aa84d8b389b27e5692325292a120a915a4d8498bb2545895b24a4251d27a15a0ad1be3989a9265542ec56a6648c951552ce2c40e64a87396726c589335fc5557509b6445f0aa95d2ca4e494945255a30b39172763f9630732665d86108648c14a5d92b26a5d439d67162268398b12b259c5f0ad2a21fc9a9671c450c9995533c26c931671dd6d02a5331364a86f8ee0ab26c5e89f15e2c430b222b42557f2822d53d0c907945cc29710c90c92b55d26a1362b4578b559c94825579122304578b54f454a4a88814ab38ad2524e4a184a9291432b5590ad1ac4a4359628482b5091761a62f8c24f50b))))))))
(br 86
(k 7 25 0x972ec55852923152474b5885854458a82515090bb4e442d1d0910632c4ab095216216519a61761092a5311451e4174ab23a8b97a4945151108305e9452aa848aca3a4945c51109545c5ad672ec6988b9620ee49a7e7385e8792364bc9e8b1023a448592b25049c9ce5d87930659c978d327a2c51121228d2b11e0792ac8889327c45cb510b32457949)
(br 83
(br 90
(k 5 9 0x6788e93524a43923067a968b88488494b58c39933246278b108e99e26624c5490e2c53d)
(br 87
(k 1 0 0x0)
(br 94
(k 8 22 0x2050b26a474419462c42ea48ca32665648d93910627c5d4b127e8486453508492e9893927e4aca5a1e0bb23a5188490627c4249d0ea22e9486118210920cb11044a428c709432a2474bca1223614684a725b42164cac25547d0b21c42624d4a313545c9f9372562363e82a4b10fa2ec4e8a320c2c8b98a90a63896326650c4990e12328c8b8358859464ac8ba3a2c494911284a481d487851a361c4a90925e4a085927227e8e87d25252488a7a13142409c4f9322b29a8a10b24f48888b95d4a4aa93910952495)
(k 8 23 0x2d64f85493525648c5744f9352b22e627e4a93509e54a222a2849ce246858879461092465acb1a96262514a09464749a84d4a355428c9893359c48d2545c1352564a89f843a6a10662469c9faa257c59d354444fd0b05da2220d1715f10b45ca32a421e4389d2161468b92b1121ac69041a7e4c93909511121c9f15d15d57d0939cc10a937c254549172c42665d91752427c12a95844a6a42cc109516254858a2e222274ac93d10e425490c128ccf08584fa2e4a9a6044533252264bb0ce46ca184324624c950da1dc2124f9825241cc4aa7e34cab))))
(br 87
(k 1 0 0x0)
(br 103
(k 8 24 0x8e8a314910248cbb27a5749a92b09f12b12f45cbb1560fa60a2224a8d8bd09b9452825e9670e25c425d391452824a49896d1f49f85d93e13eaa88923a494559491824ac54a12048a122649c8772f42c56724e10e9f8a51564d50b09f8a9444878bd146132858358a317a2a51715617a589421332ec2c50b0792525644f97a17a22294a6a2a22f4858948892742187926c26c45c4f51113227ca5976574ab08ba164d4c123643c17a8b942052a162c4bb0949622ec8d8c126c508508bb17a4f88f1569f81c42c54324e305111322225089b23628c5ea56236a488d860a2e24c9291110e43c478ab2a495)
(k 8 22 0x1112ec2c45da2e48c4249f92b13e13d4d44d50f1431252669a8fe21217527d111c44d48d05eaba858424532a4574949110ee2a49a841a168b845d51326162a197f1435d4548994acbb051a1222212ab196b1174ac9c93d13e09f4253f28621254854a3a1172a50b1371410de989592862124fd391174a49e91d2f41f48b9672b2505352ec9b39c27c4d4e723c42c4b860a2213e5888f24a5082c63b82e88b92a5e843c3e976504998d308a9a89915d2846088f39c6495613545c1122a44c8bd22e5d85d9568e9390955542a226c4ea3a98888a7a4fca485194223c649be13645cb5)))))))
(br 89
(br 146
(k 7 26 0x18c54d4b2345056726a878648a18ae9925a4a293929253d71135594b58b384693543ca4aa613a5c464a822ae26a87a3a2aca6a7a13d43c5d94b13229a8ea8e13a4f49fa5249ce72764dc24e156a789f28e4fcb39ce2dd3315d0a114644427ca396721c3594e43c12ea4856c95846a9ea5a2225456d0f09aa1e4dca793b28e52d672ec29643cbb27517054d0f28e52456ca752c286a3ace4cc9b8c72568491b)
(br 149
(k 8 30 0x8785f50f645572927394d2624dcba9614d49c927046a1e4e493ab651c998988e717624c5695b2668e829a739590a7224649491269a8c727e4dc938c328e9e84749a9be43d290e702bd4b1624fc6a5470be21ce721e4ecbb0a48c686faea574174b12ec574932ce0412c49d08729ce71864ec1454708912a524b38e14d48e8274b10b12943696712a1e451aaa162328bcab21763e8715442da738324e71625655127209d39d5527e22eae90f4a44a45894214b14b2ec57c23d4b08f60ca9047926b38949a60954d49c91a26a2a41756d2c4e71492da938df4cc2ba7383091d18e45cbb0af9cea38a3aaa56853ac206109b1a63e8469492da56d3311618234ca70c117650c4e86b0c6b8869a5273827cbb16a6f93b1869ea2222e8d909)
(br 136
(k 7 22 0x14129256c05f51753c559ce2bc5b8df56c1928b84a976a882552743d3515d216a381629aa2e9f893a7250c5b46f8a58a30c928e27c578df2fea48b113916252d4f45cac8a5a1618e4d493a862929f90f4a49d859d171625fc52d2712753c52d5b12750caca66099a8649cb39ce37c2ce9aa1e2c51d09aa164cc43c6393316237d3f2769e91b)
(br 152
(k 8 19 0x10b044ace9f8859675e51d0448a729e8586b56c27e8e85d8d621c9daa2146b293715d0a195d2553f43c4e832853a162ec272378af0c227c15142c6f07727cbb0bb17556d0f0fe518ba8baa1e54c6b0a317a2848593721e43843ca759c2ec9d45c42c0c74750b27e4a94922e27533085a3a13f24eba851a8e24e42c9b90e1aca69571928b8a4ab243d291291128d83242ec94a7e31ca09ce614bd95327623a9995d23626a87a7a14f0c943c9d94327e85829ec193b10e8b90f2ce4d4a193f2ec9994b28e24d09)
(k 8 21 0x13e16b42ca38a713e13e3242c22ae64a162165d8545095254f10905da9e5890b56c9984495b1671928587908919243c848879091f4b110b4cc4a983554a3a2e9a93928617a1175550b1574cc9d94327e0a713a5e87751c6f85255549c4cca58aaa2e50cae94727e15742d4918e37c42d2753c272296a182c4c927227d5710b29650d3f28e73a1222e5749f94928487a520a3a929496126649d3713f2b421e28628687a6a2866392939c266a18a73165fcb99472529f9272a642416e588a717659c9f90921e2b459d0b2668b8568a72ae9b84fc87961252ae8c716254c9b829d3716243d1728459c8792916254c9f851d5515a2ec4ed0b45c9989da6e4255b4745246f858a2e8d84fc1293250b2722ec9da9e23a4fd3304aa7e2f49494929c475412ba7391b1be4dd3d)))))
(br 86
(k 8 22 0x9882a29ba122ae97a2e4ec9c839d5b25e4251d2460bd1b92b2a4a462868d93b1a60ba236408932962122a435a4634caca6249c2465e85da2e8e851851a2e6484c45e92a5b8408a713748c9f92715d26e8e94f4e50b0a5a3a2ea4bd1731c2b68b8bd12a31ca484fca914e85a222162961232964bce72628491d1552628797a14e48c4187925e9f88ea2e25e45c9394944442cc751c2cea385495b28e28a28e2a29794f2ecb48c92ce88a2e5246389313a9287384a9111510952622050f45c91873a3a36a63873a8e14e849769584dca391713f1568d90f0e74ec39d2f2f45b95513e31c8892723a18e959392c414e0bb30695a222b29882ecac94e848a7a964bc49c9591d1a627c558a722e479ce18e9288896e9993d)
(br 83
(br 146
(k 8 23 0xaf13e18627e9490e2226785bab622223c4597f19e2bca31112544441525d8b51862dc579460b5444578b71ac56c5b84f2ce6788892a4fd830a353d170e74cc48d3d04f53f13d39d1105a8671a656c4e8c145c4aa9617630ca315e958c0a6e16e93852d2b1ce8489aa360bb59c135254e709533d2b04992a1ac9f08d2a451d1725213e1868b82051713e2bc6090e2743687714725445c2a48706d2544e8ab15e2dccf12b4f54b05d84a9ce2dc578cf45c95946878c7)
(br 149
(k 8 23 0x9c9312a626228d2914245c55d6f2b64cca3850ac249c9181ceb392a1cea58b51462bc638b10a145d1d043ca93369a8932ee30ca9887a465649493928e49d3d29206fa7a3e8086478492aa1f4c113d2ec618b517a43833d3d1065744d89f0fa5883e8871c42249e8690b11be4a4c10a627837c8719e1365882c4894f44f5392c2b382c4c111a1ac5dab21125182a2474a913e33c8703a182359490b2204578a306923a5a8c310f2f46394209d27e5d90f2862a46f87393d09227a2c8a38e122e10c6f88e1529a8bb13660849aaa2bc468bd24e5846392a88813d59d1126e524ac95f0a954ca693926a104a398213c358b122e4c41694d4a89828792946c52509)
(br 99
(k 1 0 0x0)
(br 158
(k 7 19 0xe7046d8743ca788da7e2bc5b82a51b42c46d494d45553309f4e426aa7873a7e46ca1a520bd48ccf1be02541829991146c5b885a464e5674fc30e304bcace879ce17a679432a68e82361528ea6a4e42552939c87a6e0aba3648c949332a626a15251d2327e26a8e94f252859ce98927)
(br 152
(k 8 22 0x4d45acab93911e17a43cbb14748c51d2715e2a2a7a2e33c45d0b2a650c23a43c4e81f4949c2264bd1162a4408cf29e8b85543a93a22e8e849a1e2ac16951c3a8d2574a48592724a4bd15e2ec9508ba9a5748e848c9b21e51cbd42c34d3f5d41752f4948c128d1b0bd09190b45c8d937252518adaa64fc9aa121351355d44fa1e17b09b4a449d8316121e22d6b15721eb994654d1726646c8488ba164382ec8ea165149c9572a60b4a6a5195b43c698b71262164d5091171aca38b1a7e23a9982f50f1a62445b8bb2721092f4a495722e4a93348c45ca993321c23aa88aa93527227cbd15634c578b746d6710f21621e27e8e8df19e1aca924e094a6a53d0f2f55904fca495328e5e829e5ea1691885a6a738949be2162f49f9292468788e93e49d4b)
(br 155
(k 8 20 0x5ea7e8e92716729a8b94128a4e42f4448a929223a8b92710b4a5351332725244751724eb08255172a24cc9c9672b24fca294109fa2e8e88ea3649d5519d12362c5d4951120a929a4d5230bb45c9994559ca58549354a426a919171235149c82f5754a59110b2722544e58d2de2726795b0bd4a444933236c29790a6a4612294848a362c4a587d5b445c48d495844d42c51b1164a55523a8485ea1e2aa2162f4919531628e9270bd46ca494527243ca1)
(k 8 21 0x11721244445d0f2364e428c2f51710b272216ab95f2a646c46d471be22e2548595f2a667ace0cf4244a90b4cc4e52916b12a17a8d95926642d5b4d443c34d1728a4cc9c8948ee93846c8788d9622553527249d3f5544d42662162662449ca4612a2dc5893e2665dace8484a8bb12327d11252738df02eca356c2122ed350b14448dace51c9f92304a93a2f4ae99110e222a58b1216535292728b84aa4ea48a488b92324e8891d2841468b88313e5644d422e9a89f33ca894714d4cd091175042a45451744455c8b94709514612258a162161768ba222164fd594a49c81822c4544bd45cac9474d48893943d4f0a124e52543)))))))
(br 80
(br 155
(k 7 18 0x2dc42d171624f51d2f254416e8ea8a5649c85ea5211d4f467a3643c2968e85ea4649c59d1b11727e87a624ac21e0b7186a588b12a4bccf29a8b89f9264f48d93313a92949057499a162c4e71274eca388322e4a49592f246494c7)
(br 146
(k 7 20 0x15d2e626d172a45593f1162549e8e70fe4ac608af16a22e6382a52f27a48c30c4fd3d0c316ea496d09a0af186958fa8885b92a31c5f44694f051c94a964bc5d29e2355d29a8b82544ad2f13630d1710e4f49f94318e8e8a395716e4751b14667819e9594915288a6625643c9d)
(k 8 24 0x264cf2f49ea86878c709b45c21e11d25517286679334c429a2c54927e25424c54867a7e5ccbfa7a5c49c91723a43c47425d0f0954fc2f4a289b45c45c9f906236a19494c4aaa5212f52437c678e70c31ce37c578b74fc87a7a31c8b8524a927e1be50c9c91d1362f53d21e49c8bab62c445d554442f41329f9361166391742c46c37c444cf24e48d491111be1fc9c8cf2625e8c70a5aba27c5e89b45c20d0f216a785a94913123a4a4a4a2e1868793321607359c8b95b27e5249198e4780c715e52d5d0fa2baa78aaa2e30c27cb517a8894d129514938a3262678a189b17a252aa92729a514b093d1324749c9492c422256c6199e87818e739612924a46f8bd186889170419ce58a6627a2c4458988b127c938e721e28c4b8df15e8d86f82e8889626790f14a0c74a4a9146274269490cf30c5a91227e39c8782ba45a222a463931132608bd14608733cc324d2b)))
(br 77
(br 146
(k 7 21 0x2562ec09d33c27cbb18e59c5284e8812ce32452a96959ce222292444254c133c3f95b12f12f27e58d2924628cb38a48408b515288aa211ab28952b62bcbb0bb2751729e4dc33c738a918e56d0924e19e39c57a361822dd33)
(br 149
(k 7 22 0x9a87392922e5bca98b5474518c937c578b115733cad8930df0bb22e2ae6f88b0af1bea88d30bb31ce705d8c1554578275512525894f1512724a88b8a4aa253d3517a1ce8e96133d110a885d85448b12a4e4cf13a34c63aba2a46f8bd252738b526e9e9270574e729655c8e95116a53c4b8c722e88a4613733c8b8c916a28c578df46c99909)
(br 152
(k 7 19 0x9489ca2e1064e85b8bd14660c45d292b252c9f96747407d54438a2e146a79732ce254a593f2865d89c91d48c19e8b92311b4a5091750bb19e5189325e564a591d56c39d3d24e0952bc8491719223a49ccf045caf28c5d88b91d0f64a88b99227e5b9594dc19e4a95607f28ca913722e6381a48485ba520be4c93d2f44253504aa3a63a8685933)
(br 155
(k 8 21 0x32446c5ba162b628cbb2da9a92f2464cc2165c5492725044e458a9a246b795b16706797658ca4a469a8a888bade52448d0b5b41632725256f18e5444499e979790911928d8544b11122a44aaaa4cd0924e1554245242aa4a97321626a44aea8b8638535551a64e51727e525912b24cc2548495d2c6978639171be4e4a094929a574bc96d0e7554978fa49c2c6848c918e2128b93948d2910b0a32f45c51725e10b574b89172aa4e4951625e4255292124cd1d08e90942cbc9652a24bc48c176a88cf2e23253528219e8e95b2728b927266b08554aea164a53d)
(k 8 25 0xb11928d85ea4e11b4d49394b1295149fa2e0cf4452f12f23a444558df27e11145c9f8a91562c4cf25499aaa09f8bb26a59ca8a124e48e84a8918919352ce2728d97a3250923a2642125d9528584fd2931ca09ce4cc5552f1be49d43094a2e2f499a9e0a2a5e52c5555f2e655c9f88d8a292a31d7f2e2325292ce4e49992317649cad815e45ccf1823249517a1f43f8bb1261172eca193527248c4bd3313359c8909a99ead8919622b693a2211715f46ca193f56c9c92724685825ead96323650c5da6a4e44e4ab95113e31c8b8cf48c99a1222216e45c9c92a1126f909236a7a9226a0c927254463a8653c88a46474ad885a4e4ccaaac226a4a48e82551b13e2f4cf1be1355750b18e49d3d)))))
(br 149
(k 7 31 0x59c07907d20c3d8670da214488971162749999e37c6324e19e4f85898e19e388a50ee3244685795209994b4d41acdf0a627e3bb16067225791331064fc2bd4b13f1dd4303e93e2bc8d1525da2201a4cf18cb115234c928af23c4fca294926a27e94a464c408ea883255115e35864844464976928a94f42a25d85da7a264548ee23d0f0388449be2644449f2ec698889522bc5e92947406b2bcc117a43d1b)
(k 8 18 0x11b2122650b25227e0a908b2bd0b46c8492918e13542c2ed33135216848c750c8314353c9288da22162978ae93f0bb27e4bd090949761262525d8b3a6a4cd0909a9762dcc905d8eeb1842d5d47426a859092668da6e4444fa462169385d884841a163e84194616410685a6221633c91ace15263a2e08598e64899a2e58c42cac8c913a5446793d16e4a51d13e18e32420ca953c27619259d7142c33d170b719233c498ac90627d630a5a5248c9293325ea18859512668ea6a4782ed3f24e4748892513e0c60fa42492a861dc648919252dc4f4bb19e9a95322e59d0f)))))))))))))))
(br 111
(br 137
(br 143
(br 112
(br 104
(k 7 14 0x23a2122724d96e16e1e42dd7127e274509262f42744bc7f2761712751d033a625496617d33c9e8b896e2ae54cb0a3a3a84482047926a4d90916a2f44c89d0cf2a49109890e1dc9383f8b12dc2448e9262463985a9665f819c4ea5e1bc49859ccf5dc24cb716354c4bd0918714d49cab96742c9197626207b2dd3527656d0f)
(k 8 21 0x18c275a732e61cb3a72b985fa920b71729c93d1ac59d0f2621229393f08903d94e43cb91061365a83189190624cb703b2eca902e4bb14e549231262465a8bf13c2e41622a49194d5e4ac893a62584c8a6a2349f8da0794e415b285492a44d8b11492d42553f1763b89893f26aa980a74d491ac61424e9092dc424930a734c2549b0b933c2e4bb0a12d458c84aa61729f9020a5a62b19672ee272554cf13913119c9ea7614ea68bb05ba6e2aa52d311714e44c4cf2668e81bc1bc9d0d32dc555751375bc99a924252f1572629182e42d9024dc3b81fc950fc29c584b70b7126419424f4989274d456c2766785ca469c89eaee54d3f2cc2cc9d91d14253458c4e8539529885c88314217287a6a0b34453f12f424bd))
(br 132
(br 152
(k 7 16 0x176919552e24449d87512f4e418a2e57d0b918a0ee4889534cbd14d2a49f85d98e34429a0bb4dc0a23d8c748cad90b57539016263a9a91ac60bd8b742d4b5c442ca6aaa1229f97e12a0932745385da5e5e8c30b728c126a98b72e230c6896609354d3f10b31cd70be8c7296918d12765c50f)
(br 164
(k 7 13 0x2cc892ca30cb90b33145f8a91a21764ec5554d12a2944dca695b2fc26e4495518622262a7e1114e4254aa9122fc9f85f56113b445372cc67cd145c52c6282ba48a7e5fa1614d4e46893b336978449370890b34dc951774fc4c85993f25e4e8a595b314d7)
(k 8 20 0x11a19d244b0af25c4629722f2648648448bf1922c4a58d312322e48b225c5852da43c4a8d702226295316e2cc5c93b2c22249b9522fd3f09f966918598224b948c2b64d98a35c5c4bf45c5845f8419122c4468c931d5505d81dd1727e648b348cb889f9ae22e2f69b97125e5f891a1e68a8a0c548c123222698699226288d2c2112122264528d4aaa2bcb982cd5533c3149b155534d30a511112a4494d0c2314832e5170c317229c5ccc51629f8a6826c619529f8813243150f0910f25c4b695b0ca0a517a17658a2e27eb09722cc5845ad552548797e18a117314bf192638a693f19e4447349d85995b31467a96192b085f517192c890f0a708d1624fcbd94645c11a36966146628af13f07b2cc5b90f2fc514c90c92ed2334539)))
(br 136
(br 107
(k 6 11 0xa72621ecad8499422242bc8316a13f18a688a4889284648c728c2442aea49534c4bb0a1044892a483cab22ecb3)
(br 145
(k 8 16 0x1462dcb914e25429cb318e12217e9c9424f454828c5d831d8b1cd390da1425782bc598a32d51d34460c2fcb30bd2e4689610ac98a53c6fd614ec23a9d89da8ac5854a7a0b53444e4bd0a160c34ccf186858aa9392f24f54b4fc2ecaa8b18345652c65d94b1922c22cc324d14ed452b62765155d2ae0a35143453b4fc1421fcb914b3140a52a5650af27a0ce2bc7b5acb302e4af1ec629a62aa6153b0b6a9655cc314b3442fa5c85f92a3446293b2ed3945c0aa9594fcaba3a32e3f94f17613155d372b65e8aba5e1a22aa42d3f262a285b85b9762853d13d32553)
(br 155
(k 7 17 0x17b17a306262a98599363063598b07f52c5d96e5ac06b2cca9b069784e4648bb2dd950bb82fcb315e4d8d34e45553f31612a12a4daf625e106b2a8a14910664cb0ad635864aa62a664d4b00cebb9352a63d9665da2e0698a14c45da96614bb8c94ec4d423c4d84da2e5c8a912a03d1f4579a21026281f4d112a2a47502e4bd34c910b909b45c6389520ccf)
(br 165
(k 7 14 0x56c9c89c85ca7a67854a6254c28433cb94fc2e48594e0674c45098e2f44745383387526c474b314619e4eca989d2ecd1093186224b582893f54c42c16e9fa3a2ecd1042c5d90e4498e216528b596627e5551711756cbf05c9660b359d3b0b742c629570408d399e2c4529722f45085899314259a2e0cf524a71712fcd30b8821cc32a40f64d8933453f15531cc9)
(k 8 20 0x4ed5d0b1089284bd117314538244ac98a5245e8b503389e8bb34c8e96622e4189ab2609c966244d314e6786995b04092223c5995b45c56c834fc16641866d3b5248e95211e1225897a5c89511706993f29e9c9662b642c4d90624445cc52842cc2f44e89134c5245e9532e2244a10b94d4524a92e60bd2e4a9906254638c54c451430c5b85aa2e292548bd2e44a91a1831ec22454c9f9710614d55b14527e4d57b04991230c9ca624bc4c56b0b91862897a2b62b644a2e131224c70950fa1361f4a10e25643c85e9122ec578c32ccbf55428a27630c30c5f1120c3315170da9f87726aaa8a5172648d1)))))
(br 152
(br 104
(k 8 16 0x4484c89a92343c246598ca112498de05d95e0da538b95f4448b70af09324654cbb16e32835c579262dca59662741764c89d1441725b89185e96e2a85ba7e2bc4e9465f89b85126c534057a9a65523574a493f13f52d391395c42ba9aa1e29228ca993f35c4e4a5936508a693b13a26e2bd3914b13a17626e188ab8fe3e8b30ba912328589595f4548a4b3a8e8aea6a1720a72bc548498a719c2bca15744e93548c22424c9f94b15e2ec2249d27aac8a59232b22e43090227a48c8e8d2488ac826a926b858d5d19e4ec4e96743cb5)
(k 8 21 0x13505387d4d45e9a61120931a62bd5d1124bcbd27e09192a26c991662dd352fc2dc2aab1aa62ba0912ba48c95137514bf4d40e5490bd2049f8628a996e2bcb32ce4ec26c23aaa88309e8b12555d10212aa2a6a32ea48be86127612227e5f8289462ccb118a22442c832f4d317b051aba5ecbd13517656c4496613d2ea9aa761a6b38c343cb904497221c5789313a26c2486906797221c2ec9b26414a5c8890d2524a703b8891864ecb9204488bf2d40f4398b521e1442d45b146638878328518c31061a63f8a74d44d88113d21e26ca993b2ccb91552242e53927e52427e5998e18e6294212f04f4acb4eaa93b29a5a88ea9616ab1858d4d19e4ed231232bcb90a13142cd0f13a548d7))
(br 156
(br 104
(k 8 19 0x27e09f8518aa5cd0b52c1ec28d3f30a2ec5b96b1614dd1717b5dc9a92f2fc2661125651d52cbb96a2e24fd5b09333c0f63f94517614530a163154bf17a8ba9624cad8cf04f1765ed2f26a59822e4ea965ac5c55b2ee0584a742c8bb0e56d3f26a4bc2c6a698715e4bcbb9766485a8a91222c62447937a23a9f83385399e2f4588c761c2fc9d0cf09aaf6318c3a7e5785b82dc318f20ee5789d6dcc78c385caba1876dcaf29c61c1224a96e0fabba7e09eaf6aea6e1926394614b5f452d612765345156545c2c6ad824d5d2bc2743a8fa16a2bd3b0b0a768b8c3a962769f8b92cc22e0ca4c8c513532563117274324af1792d4bb48c0cca766395716e29d231875c4b3833d712745d84ec5d99e53cb58a1a461663c8b74d50f)
(br 92
(br 139
(k 8 18 0x136b193d15e3022bc9da464fc112b18b196a5dc20d3f5842d4224910774f428c6114a0ee5942693d05d9662446114a10234ac2698679611612057101503e8eec88c788126c2553d112294b116105896e2bc9d8a513627a4a8b305992a30826c59122104418a30ee4084d986698488812d47908109148c44891b025c4584b523428c2243f8bd2445285e84a96e2ecb12fc2c44fc8913b48c4d8a532420c06b19c104b15842353d09620cb30b10b14f43294630c1ec9b03f8f65f812a3f8f64ec5a88710623c5f8c30d326ca513d0a526cc515502c8f65884b12a4ed3f0c514a20c488c942ca1)
(k 7 14 0x5a90b1421469181814bd49204b890f2cc2d45541a6528a714630ac213b2464090f2a4a485484d83d9a659853a4612a859422453512310f10f2cc15e2845b8508b7554950f229c1e48134d3527a324b1041a462340ee51a1e5241ecbf0bf42c5785749a8cf1dc979671612ca2449f8892dc555491234dcd309f8c20fe698c530cbd))
(k 6 16 0x274bb1552dc508af06d02445097330ac3b229f9811175c4b39522fc6396104889e9863564098a17e448c752431d35)))
(k 7 21 0x27e4dc4fd1d04ecb335c4ed3f13f5f45dc8b90b2a6166a29430b34bc5153b0b32d44ed874742ed5b11d122679a201ecc916a2fca294313f2248b96b2a627e9ba3a22e9e9a223a5288e99e56d4b1a628a535551270a532535))))))
(br 133
(br 152
(br 110
(k 4 6 0x4d4911a22d228c458c34ac344c7)
(br 147
(k 8 18 0x488af14b29c5d92b017a9194d285392e257ca58bb2566889b09c89b14913a5d8512566889f9721725796a122628a98750c70b11d4708b9554444a993f344a4822422d391422d4bd2121a2424acaba18a555490bd1554444a89b2be17a4459d4fc5cc5e955139445232442124e82f4952c46893d4d45c4d382e5872ea888a4a121729f85246f0a72b654c99a222955f0a48b5136222caab6b4a561a21392be9587b4444453530209d4442dd091c2a48af186338424c71494ac2a69594b26a888e10b515e444d12ec6d97e0a15cc4c8bd1c254cd7)
(br 151
(k 8 21 0xbd57cbf027e95abe5fa224ec9c82baaf8912c62c65e97e4e5770b9012658aee1d4bd0bd4acbf18a36d5515f16a0bb57c9590ecb8ae93948c17a2e4628a15545244484ac895543440308961c22cd39352ee42830e95977554554bd1a22d66d8be2e45297e15f4fd971450428aeae8b121265c4e5770b912b2c65f8b52aa33d3548ca703155d26a19d870c501b4214870832945097234e589162bc15cbb16a538bd0ce2aa2225397e9582ecbd0cebb9a617e14634c9d8699629584acbf20c4ac9b13b29c4ec810bf28456cbc97a3145a8489b62a46885755b0bd2c6b58cf48cb704497305ca7e5152b1492764a9a65744d8d159c48c444508a30289424d8a52fc445091521426898e0a734450844a8a384d7)
(br 107
(k 3 4 0x15313b16a284d1)
(br 145
(k 4 8 0x2229e88882847752ca19555dc95945)
(br 175
(k 8 16 0xd32e406f52cd104e8922443385e8ea17a5a4aa9165f8244bf34c244a15dc958ee0b597a1a2ae8a96049f92b0b50d12fc2ed3d1694aca289f92b34d110698ee9d82fa284bf244284c50ce18a3a8bb09913a2a448893146284d15dc22c256698891765e8a91a2b390e1633441ec1d4474d124c5d97e0753446d0bf1a20ba9586d22c14934484973044a56888bd2fc5085fa964a85a8d103396a2bc628bb2563d95233c1123188890e264d30c39722d45f94a5386289f89faee2bcbd86553f2a6445a72fcb38aa9331a60eebb967284db)
(k 8 17 0xa4aaa23aa596a14452c6515520c14952cd118a22c4a92b5f42d5530a95c4554a11694d45788e891256554628b92e24d4bd012254d7d2f4639590d14745f45f5391594751152c17a4d54b0b967452d1125636d910a5aa64d4a105254b3449a9631b64ad6915e0991721729c8b72f42c5090c3a222852b1a72ee6d8b891d5245c44c8751622f4c71c2aa97e0a49693445389126656c958b92d42d5554ec162172438a12ce4eca485f93a224224b72f42b69d84ecb15c52b13b2225385c92b14e2c4c5088ae24d45889936cd3)))))))
(br 112
(k 6 13 0x2f45c96729a0b917a9793329a33c2a4b517e17a9fa922728e891aa612f272a68498a34fc3d828d3948c888be93f4cc6b855d232668e82d42d4a921c5c8b133cd1)
(br 132
(k 8 19 0xd714aa495919e5345c8224d734445d2b22204449f98a5344ac8f52456d4f2b21715252f2fd2712f4e49d9350525272725146d830d391114d45ca7e2be564a794328a5944e573224bf02552728653c4497ea68cf55413f314b98a50b94e469cbf2be958db18e28a4ad1713f49c5549fa6a0da689922920bd14a2c464a2e2553552c2d29585c92f276295170b925409933d1729e55d550cf25e22428d2b14aa484491e256116528cf31411218a4e4a522c2953519e254a734c15750cd115d1ac2e4890d11f42bc8f0992fc30a5ea8a2aeac8b6961254152255455544ac5e85e96e2541943c8c1992688a9a4e162aa8c731417a4fd390fa07d5e4679a20a92e55509fa721831d52b17a31c5f8d3315110d12c231cae8bf5340e4324b1016e4194b53c9f8c75e454d43344479554d523)
(br 136
(br 110
(k 3 3 0x13515d4ac2dd33)
(br 95
(k 7 17 0x49c11295ab65bca58aea5e5dc9e86482d29594917a30e36cd5a4eaa91234ca5a721552f53523a4cc2569e93926a4745654b044812244a5e1f5d132a2928eaaa0aa97a4489ea56af83e8a13445654b5741ec1725e8d119224d5f0be2be698959b631c550c930d3f03e96e18c4fd77061aaa5e9450d127e938c748c31ca5)
(k 8 22 0x256698648122959a65894b05897a4f5231232ce0772c4bd24e5184389197a5097212b5a409c9921ac47916204224648449061ed550a52852b2e4a70a117a548c70a125456c5c93612329c9997110e59c2949198629657d9f2a614ab986b07515b1362be528aaa461b4294548ae49cb38b73242a49194214e55c8e9232aa59c61d3d13f1b4d34ac0a534c54945142459712ce54ca59021062dc9515714e10e6986512b284a597a27e6d83998e6285c8a529627a918a918e25434c64a7e5a44d91a0a72b6548a519e48c2465c85388956cb48a54ac638bd2d44e49984ad3f09c8fa1a44e47b26ab491d3245742ec4f4af0bb1f4508ae8af24c4f5a70a59068e8ea28c4f41769e8c92d22e4a792f2ae52ca724eaf8be91d2da53ca597a918418b70be2ec5489d05196a49d4b33cd1)))
(br 110
(k 1 0 0x0)
(br 156
(br 107
(k 1 0 0x0)
(br 104
(k 8 15 0x7b016817c810f63e8b90d664ad213f23aa595d2fc07d1955b4acad218ac2897897a2ebb8508c50aa5e53f324a691233c5cc5349f9812bc16426458a9a60d570a72ae24c6b0af0a712697857aae31c2d84bcaf324c506295b2de4bcaf0ee2b6398459725e81680e54d244244733021462a85b8990ea3e94227ec5824caf073122312244a30911d4b08bd05722c2894203a0dcc515d2ec574244c52c2234c58d693a4605e9872bac78af183083254ad8bd55d2317e33c4751729e4cd43)
(k 8 16 0x4493f03da9a5a4aa97e22e30d2f14a0b20fc2aa5897a584a48a50a708eac29d88ba922aa5253501dc679628b92b2bc56c678678a3116588892f4d30a717e2944491a17349c8b86b10220c14e6991729452d3f284b91171462945392b15e162508aa97e31cc515209127a5c8c717a2a42e45493f18e2f4449422fc5896a09d82dc9f9723d91695850a2e25623a116958f623a2f8578a145cc511702648145d691262844fca70b156c22cc52242a44ec57a2e1725088b8ee2fca514931cc902cab08c32de5e8b092b09917a58aae0a155c5daa612a1625e853a7e9a817a2249119e325551763149ea4e5c85c848a5e55c4493d1574acae84a8a14fc5895231d23)))
(k 8 23 0x95811255d692be9584f54d4ccd311709f93d4ccd32b65a4a28895545552f09aaaa8e89994a019eb18d72ae4f54b266534af93f2d49392f256a497114b28449c1275253d4fca59352fcd113d0aaa665f8d11554d4508d717252c54ac215f12f36cbf08934c34c9fa6a31ca58b91521b633c528b12d55913d13d4fc4bca513f4cc25657c36c890c51b62a48b94a4cd3d145122604cea3aa48225492965a4d1049cd128a4ec95a921121b5172aa27aacab614a5a436c548d127e3da6a64923)))))))
(br 153
(br 109
(br 136
(k 8 13 0x27c7b13f2246545242fd594fc9c8a296117644a822765cd310bf2b217e448a157c0871ec53abe14eb99920c926a524ac94529ead8ac89a992afafa2be23a5141e55929215e64a7e9b8214b711a2bc5f8539921b45844096217e3c8b98214a11172bc0c4508d329e22e3c9392c47b0af1b55b03c94244a32042a325b8af0a11175042255f03f4646197e1361f42845907d2241fc57a321171624d98a6983e83e9a62542049b93a30c4d4a09423c83e850a3214269981234b3)
(br 157
(k 7 15 0x14a9a8bb93f05394230c5d99d15e31498ae6a083144d9611a22cc46a823c82f88913f32459aaa0f209b1e4498a72be23464a7e8c8244a694e56c618b7069112988af0a726c2dc2f85ba62508579571365989f83f9192cd1734c2dc698d10b31e50f)
(k 8 20 0x9e97e27213f5cc59a6a65cb389ca8263c4e55713f26a2144389d29ca104d4c0992284599312722fc8c94129c27d5716e5782be53a6a0bf29c64a82464879264dc1920f2bcafe4644dc1a83257f55c5b8a72bc2cc610c912d1d0324448bf6ad2f05ba5e9e9371a6a482954123a2bc1a6a6a7217e9b82fc448a51a24684b524344a48598af1625cc9918a8c8225631365d42822fc895341ec5055b2742b61ecbf17c5cc26c8934c2dcaf91964c2dcb11390bf1ccaf19531426c9a98613d15b2e6524892fd7709eada0aa232b6b021a63e87914155c6189c95e5982e68c8a296d524599572dc478c49192925f84d98a4d53f05f9730f24dd4115e30caf94a508448af0a516234c3c8af0964d86d32517)))
(br 104
(br 159
(k 8 19 0x1c22828b8aba7646403da3255c53a224f82765251927ca110645c5f89aa8213e6eae214d2b2bd854a7629e2ce222ac96d29ebd95731607957c57d314eca2a3222e5fa3a1112246e85b91d08e946af8a0a6a3d9921ba514a49312821468c8b8afead863c09145c5f96ecd93624c678ac95d1929798b0b899b19e4dab657c26a44445d3711717e8caf62f622e5b983136dd8bd8af8bf26a5b85cd3745d9b05396a6798b11956c7b58c6b80ce4dc64abe60c9f2ae26c438043a222f4a31ed5f2dd2b)
(br 87
(k 7 16 0x1461921765b9355342c49f25e25e498a09311429d8a6936262ad857c26c5f8c50bf2ed17126ad89f1194ec4ecc915f4dc5042d450a6ea68f6027c5189957c5249346424d371e428c45c4f93a29c9b90610604e4984e94e4dcb509d28418a3d8932fcb311d29226e4f8a4a2e31a1668e90622e9d8a48ca23a22e8c96327656cb502cb1a26cbb33c16224cb7041b2e5cd172be1724f4889314dcdd)
(br 78
(k 8 21 0x1468b89d92604da2e4ac8795f0a09062fc878e6508e123a4bc4f96626e45cdd12726e678b88a14c41492ca52c9bad60aabe94d1928b8930872929a8dd19e4c47090a10e19e03e5993717e8b95911923a5d89311d17e43c285394d411a5da5e08343c5f88911756c98922384bd0bb88b8f622e2fc9b13e17e399312cc708871262b207d07310e5f49e9454c49f17664d190da22449898a763255f03d90e4ec5cc5f0b307d1ec2589b10e338bf12629d5b08e88313e2ed190bb0be24c3882389320c5381f9665a8af9274c4cf07d0bf2ec7085f93624c232af8e12cd2f11737511)
(br 177
(k 8 20 0x4f48c89329e2b633c988dd4442ec9591904996653c45c7b11233c6ea2222235d7d57c56c6e94d1a43368b94f5241172cd7729229298a6e0b325e4297e43c1260a64f83b10a5d8632ce45c4d95b0bb1ac9585d82f90a59c6781cc9f24c5f89b22e3d8a49110c609e4989b22e34ae613629c6285989f24c8b8dd28419eb58988cf26c978a6a2e374162888932cc26c20d6b1ac21eb586b62c72c358330f6ad8588c54ac4311d17117b2221ac2cd6b136bb96223a45c9a8b3a22c285b8a68f6498509111ae1264a91216245c62ab616626c26c8906b5ad2f11126e5045e9490e143ccf1113747901ec95966af8b58588a71ec9583dab625e4d96e18a18a598adb0a8b817a4fabe0f617a59a2e4bcbb0b528226e5e89aa1e26c4299e37455)
(br 186
(k 8 16 0xb396e45c26e5c8bd16e29ccf04f97630827d1113228429c2325d93e2855f2d61492d4628a14ed311ba0b20358d727c5b1363153b03997a4c8611425988889d8bb21e6784697a5245088888311a17633c8e89913e2be9da6245c890a1314192448b392b524709590614d48c85ba6221e67ab617a0994ec408896041ae9db32184509665189a8a099e176988dd2444741f470966282648891ae27a2ccc508956c45c16a2825ba224dc59d194744657117a17a8794933c6e8f227a4d4b58449425640831712565dabe5ad11044aeea4a621362561768b96e4bd5b1ba1c21265a8c517226424ca12cc2dcb384749f12229cb511a1768c8dd21e6782ec4d49357c5052f2b6126679171bab98444cf0cf13e5d89b0b724c29c4988b9361262fcb356c2cca109ea82a68dd59467)
(k 7 14 0x146474b72764bc256444979462fd5b06b27c47445cc52324d81128ea9a4bc282ae949232368d724c15f4645f9622ba1f49392635c4ed0f2cc4645256729a13eaf859cae8b517aa795929a8e8b38b3136385410a4a328b82da4e2768799e1264e4dd))))))
(br 112
(k 7 13 0x2c56313a98898897897a72142a0853a76332ba9635242251d2cc19e4e4ad9415256705dc6b93a1663382251133c2cd3b5243c9522622544c45a8b133ca68abaaa4f427d2f13b2446ba7e27a5045a97d0e25842dc4fca705396e4ed3d0b72744f52f03cac2589420ac97a09d2dc5393f24c95292aa83f94f16e4e429c9fa762f2978cf04aaf28885b8a75242ccbb2e535)
(br 136
(br 107
(k 1 0 0x0)
(br 110
(k 5 10 0x9f12a8b85051726e9c85ca7e2e213a8b8c54ac4e4508b527e2e4892b22e264845cb925650481)
(br 98
(k 8 18 0x6489f1ec4489d94a2fc9b96308734c06b4bc8317e4dca093b2cc464cf05b8b327c21c488d326c172bda3a6ac46414ecd93726c69848b56418bbb162c6ad88e97e15f27c1ecc33242824f8c928a232a49594ed3f11909f1a62fd3127253ca498313d2d6c29932b62be2fc9c8c92dd2b14513f2fe56cbc9852ee4acb89651711769e93919e8c8a5812891142a48b8a7e57c0fd450af2326153d34c26c959491452b65dc44850a925b56309f942548549761669ca821624fc528b32fc26cc288310e51426d3f06194a1aca932517)
(k 8 22 0x45c9d92b13930d410792725f95f045d2b2ea4ec4f9662954b28430ca91490c32a45d827652cb72cca70589662ecbd014113a399651525996e21d5f13127e61a5607909b0fa27cb893917e4e8af2cc9f8c30c32a4234bb45c1e4cf46457c22e95a821429b91d0bd27c4183091a14617e22e9588313e5089512633c4ac5f94e8c8bb15244828417a50a4e55c465170af0a157ca70a94dcb31625a82624d88325445cbb12617a6192207d13b29c2d62ee2aec2a722ecaca3215d1f49fa7a4744752b26a079142ae93707e204a52c423a4acb14c429c3da922bcb30c32f4489a617645c2cccf1172fe2be45d630af1629c826d592e28e858a5627633c4f8538b295e599312ed190a90a94d44d47917aa58b084d8ae962598465172ec4891d13b29c45d2b057962284bd34c2f4bf2e417629c9f0da56cc9))))
(br 140
(br 107
(k 1 0 0x0)
(br 139
(k 8 17 0x5d8af0951521620fa4095e2f4cf0cf5dc5f823cb117e9f85ea822844e81bcd31061623c95b0692824c8699721322aa9f9932ee162a0841ab61521065c9862ec8119213f08526d412244ec4d85049da8a5c44f46956c5c97728415e28c6184d96e33cb5ab61865f9850bb3242ed932ee10269b026282bd410732c4548259420b62f42f4bb12a1526283e91213a2a45d889684b08b093b2e411a41854a564e4a113b1a134c684bd2c4810a10b68bb1ec4184b1bc1bc5d2761023184e9864285c44e96108d2a4274852043085e8b927634c4d9621020792049b17a1623984c95e2d82c29caee1024e97131213ac9942b58a284093b0a15044ec4d8af1549d0cf47430cc502bd71314b90810d32e4bb5f413e4282c89f2745c93b08109d1f44dc9b1d45e8588fe0a12c4891862a4628cf2dcb3)
(k 7 14 0x57c505310678afb1e5dc61af616e0932c4b30b72a4a28b51553242c4b90d34c53b09f0b92dcaba569f82dd2b2fc2a41b444a820ce0575249924e2dcb319212616e629620b327c5494e04f94e49c5b9661492cc53ace508b68d327e2c4bd09b0c94ecb985ba7a27a19e4085e9122849fa925c8598c32fd2f)))
(k 8 20 0xdd1424da7e1a6958bf12b02c50f256594ab9176649b85895e12a5f94b16315e6ea725d42aa16628433cbd14e9a8a58409372bc5e89d96629a5085e4b0942528dd45c98a720b317a2bd394acd30dd17a4dc5f8b51429f85f8dd12f21e4dcbd1374fd592e40678af2aa8b9711173148126a18a5e93134c26e629422fc4dd3d524142524979722829f8292a09713149a8810da58427c524528a695e62a7256d170b929c6b8bf0a51174f4ac96114e14a35d390f65488b88b88b952a093f0af584ac881374c9))))))
(br 158
(br 112
(k 7 15 0xa997649c9895209f4fc6b96a0b10b72844e93e27e6788b0932ed350a48548a129cb71ae4a85397e1491394444e4a14bc4bcb715722224d5312725ea093b09faba9182dd2709f4c4595551769a9662e213a224ab93f19e97850a6e4ec4fd350bb0a14e5271491412dd6317316e2446793b17691848c49d395cc5054919e4449db1a35cd1)
(br 136
(br 151
(br 156
(k 8 15 0x5f93610e95867a2e13633c2445c8a94ac2e46989114a4ad4909b31da90cf06b9523445f56c166248cf0dd4acbb0c50ad94f464d126e2ba2a55512b6a46989b9a91120f2589661662c4dd1d454c5ad5d2924fcc5843869936ad859a2e1a21ac5b06f10e2ba21d832e245d2b15b08726c930ad926539420dd5c434826caf0d6c18ad89b0d22aac185609648ca98548d25185d85daf64984d8314d12ec6398b0b30dd1363a9714ac170bb45c5dc4d8bb33c2ec6386e9233442eca90a545c2aaada7e34c532dc4c44ac2f94922e5f8d10aba622246391746422e4499218a4c4d31171720831a63e89fa628c9661729b84dd1710e52860c688b31d52322c4fc598911864c4db)
(k 8 24 0x1172926455717e2d46648c8b112b1e46888c952035b7a34cccaae5c46d57529ec98ab91915d232c9b022ba2ba9597133e35d7b186598325410aeaaa35cb31b617ec59375dc55c2be959530b11a6ae966b18ab8a113e1a6628951520d31423583c9535746b86dac65991219234c9bade137314292699372cd4505c97e30a166ae9a62a4574b18db26a164dca822aeaa9a928a5648ca6208945caa92b1b6332ae8a094a0a95746d8d358cafab603a9a20b757c2dc754acbb8c7575230b31a2274dd0b7863a4634d5d2e2464cf17106492362c8b0c58c316645856c8b4c4aeaaa262b1856c4991633cb1af611956c5f8d31ba4d818cb93061315e4870ea14ab884493a30c34cc51232a430cd99925252b08b35c5542a93136d3f))
(br 145
(k 8 17 0x25431c598aa868af62ccae8911d4554b096369c0eac1a560c498a3a8a252d3f0bb296a795305c95212b1f4d10b35dc0b74acb92b21425485b97e2561a6588458a72ecb35742c42cd532aa325450a90a712652cc50b72fc52c0fd2b3444acd315d2cc5cd7b4fc4ac498d11a62cc4acbdac61acb58bb4dd5f05ca569d89f95b2762ec628c733c4ac5981165b8af2c42c49596627cd30489a65f81e4b3254618528578892c46485785fd452aa1b12355d2724593b0a534c57d932e4bb0af31615d234418792cc9f8b12a41640ae3c93f059664b315e28c649422b61861ac5d88925407e4a92232430ca92742cc54d392b60cf86b2747d52c9f9a2137176aa81922c8c712a458b5a72a2861ade0a12a54b0591541644e4952824e82c99934c28a579a229622d3f31517)
(br 140
(k 7 16 0x27e33c594b784fc750d32dcb69452aa678b58bb27eaba2e27e2e2ad85bd4b5dd4f033caf8d62a4b319215f27c59a7e31c1669f9a22ca1a952ccf282324af97f27e8b8628bb35d3702c51755cb29412b257ca78d72c652c275713741664f8af95509f2dc13e22d5f58c5dcc32fe152678ada7235d3f2825ad311454ec1376553f276514db)
(br 139
(k 7 24 0x2d62d65994517658587136634c097b0d333cba850ade64c594dd0d713622d3f1892922cc359452e66da6e2aaad8ba8149595771a654d394dc19e5c8c50c32cd5505494a64869ae21794d4dd52c1baa5aba1611375554b1991baae95b4ecab89b8a58a59492ba6645c97e2ae64ab60bb55c698b515b5049b8ad8c513a2ed4b2cc554648d34e45bc4e975186162a58c53752b)
(k 8 18 0x1522f29a8d72e2514ac8664bc8bf4d55d1530bb35c2d4b18a118935d5f26a5c46e9a21632246b9352e2638ac9b62e29c82c4bf13a29c35d5f07b2d4678ad8d737433cad9a62b633c539360b91a229d390b92c4374cf15322454a96112564db4fc55c34c2d429cbf1160f6648448b313e698bb2dc2cd570b754c30ec49492626d8d985b9b617e26252ca31b63d9532deadabe30a06309f34c688649b62cd3f57cc9a6e13a2eca59860ea2724e9710953142dc8709d31cdd15f022cb9192ab8ae96ac397f2de504b98c2a6e374a4a769594f)))))
(br 140
(br 109
(k 5 12 0x1652d250c154324448bf4fc8784c8b10af1ac8796630d2f13f2be3d89ba8a28a9d941)
(br 139
(k 8 18 0xaa9652822ec0752dc2a96620c4c94113e3242ccbb5c4604a093f35c6e89397207b1454fc5cc54a46164505492844293b069172b89910939425ac6eb0262852d4133c5fc3753912309f31448cc928c3147515b1fc274275392cc272b594b1392923b95b2765fccf13b24e0deab9491233245b97515e5c448d392ec6b9a21422ca15e344a19454e4551391652822aaae33e9d8b885216b2ca2a86f16e48c9f145276aa8c90550bb4ec4f83daae0d155ca6a7228405c9387e1a24e5651654dd890a593e15e15e2855716e9c85b9766749b93b16548c55cc91ac1d448c3a9421724f89199213e1363e9a2192b68dd5ccb1)
(k 8 17 0x4e93114e2c53f15f284b296b0b19a2a48b298e262284c30d1262a089f99e0988a30a119e9c9a243d71181192448dd0d71a205caca2bc4f9491166896b14f0d1126ad96b4e5712ae5984d98715955c55d9d0caa72152aa89f1ae55ca6ae61712846ba92183059aae499492e61263391633d8b4fc63468822c378b7344ac8c921e3757136630cbb4bc0795a45656f43cbd8d726e55ca2a761861a25783d96f0499a2514aa8b908b28461ae656467af652d23)))
(br 104
(br 152
(k 7 16 0x578b7049cb52a627eafae69a90f0af4ec2769a89aa4e16e27d0f1124e4a104fc9354d570ae84f8a911250957504112a09762a65a8b48bb35c5052b2722ba2850f0b8aba9da5e27215f14222d5d0934d5730b31161664f893a721ec504bb2bc4bc61caf4ac132c0a1e21e9da4621e2724fc2bd7112243c9d13607716e5985493926cb10874acdd)
(br 156
(k 8 20 0xaf0dd02747b2842bcb309d52d371768b95912622e0a71871266ad6b28c28ca9af656d732961421628b90f14b28a4995b59415eae92b31e0bdb0e52ca69269f85194243c8b02851728c35b020274a122ea289317756d6505394224d811725984c8b28dd2bc879172ed2314d55c4dc224c9524099195284c784586b2bd5d17645cc0a4655c48d4d292938db0290a12e62fcad87e2bc62d3f0b3574678324509162ba5d92b1720a317633cacaba0a1574ac9530994ad732bc0fd8148c52415d6e5232b2246cf9732e2578aa0dc995176ae98148ca48cf1ac6542cca143c26c274b33752f)
(br 160
(k 8 16 0x5752f0db2e69386da1e2929d817eac8db22e374a595726c4ac1e467a5e37487093ab25c4730b40b4d70b53021926e8cf2462f2324ac8ac93b43cab8e619e374870c09666b88213748c5b52f0db18d1872cd6d29a14467a4e19ede89192f12349cbc8c96544bd751731231592cc6e95b292aeac612f04148d5d1270b46b8c96044bd572bc55c55d812ea14233c9188966448cc096d19e284af276091b021882bc6790a2482493b224ab979624664166508b19121dd812e6132ab85f95e2c84d4b10a348c56c9191225e48c5798a3c843cbda5e26a939571b654d590c995b2cccc893b02a48aa1261265252725e25eae8418274bb2d4cf12b093ac69191717c22452d232c6ad8958aea463d8918575234ec6da1e1b645c93aae37491)
(k 7 20 0xa58a293a4fcc697145c3f85b85f2ec5393515f26e50c9d90f36c4985245997157c36d3f15f5cc14e6b8a485cca6a566dc6b91255cc95a4064573515694ac6b8ae9665dd370c958c2250f4bc18d1b69b93527e292aba2e3d85993729a29c4acdb1264d5610b326a36c4494d2d64bd270c929243d5912f33c6e923))))
(br 100
(k 7 21 0x57829444a5e4dcb10bb0a493a28457a2e1369f8b11264d44dc9582848927e2ed2f36c6197e22e9d80a12952f27e6249a9b6538295491222845897217e2e47b09aa82918a9022d3948c24c48c9fa2e549812e2256a48a693f2b62a4b99232d24e5271494ecac8b8822eb99652ae4eca51124f84e5230af294a92b228227e22449869186144b4830ca52854d0a51f4c086b5252f3141168b88b9126b8958c3a8227e6392317128255d172c2564dd)
(br 92
(k 8 19 0x91850a9a02652f22c2652312a5089f09f04a9571a65989b284488a345c28c690b70509464589f12a579621a644845c6996215e4dc93b2214297897ae26044bd5721e2ccc509116e6789187b08b246142878bf1a65882dcd32542769195225e2c416a538ada6a9d96614e5a45a86b55c2bc37453aae9f859aa61422ae29cb31fc29c2152f22415e91887aae6049d8919a627ea998a0b312a27caa96325e49d3527e67a62034ca5284c516a58427ca752412b63c6f01dd8f1bd2f27606ea76989652c245ca50af2ca604ae9532c2215232b22a612a9da6a524bb)
(br 107
(k 1 0 0x0)
(br 88
(k 8 22 0x9957c45caea6e5f95915750413a59a1e0d29d88b89b97e16926e8b966564d31813525653515f024c214992e2aa97906d8932642e6cca72132c09425644ad6914d48c14a6d95e5f8a94bca5855cdb17128436cc717348d0f12b0995cc55d4d2b236cd3087b122ae1b648cd3264ac8a92969d86d96a2762642845995715d2fcc72a621e574a989d92a6d86dae22a5410b70adaae9f857a566e82fc9393f14e4c8d306052313e4c8db2be4eca105cd0f24e4993f56430e2469397e2dc5a89f2bc2dcdd0b71665cca94d531)
(k 7 15 0x12b09b9664fc6193226e9c8ab8894c49a82f92210e2942cd411a64dc13a26c4c4a52cc499121a42822352f2ba3884c89f95e45d550989175549103aa56478b29812921a5352fc04e966448599329781dd314ed0f04ca5e5a43595521e22e6849f89792a9b8ab8afa6ec48449371735a4b1989256a080fe5993934c5faba13a12b166449a69d84e4a513a2ccc30a093216e879892d234d310c0aba4c4a693f4d4a1)))))))))
(br 103
(br 183
(br 104
(br 135
(k 6 13 0x1232622629d97625eb285ea323b827c48d092ec5b020c872f4a30bd29c4dc5d81dcc726e2341f49d0c74641dd091312f453a765984eca31a448c296b1a6238485)
(br 110
(k 5 9 0x499311672bd3922e0af4c44388326c24d350498b691963)
(br 140
(k 7 14 0x2624994903a9262e41d48707b2753909304093a0d649a725988bafe29645cbb18314f4742ed5f14923a1754dd6545c4dc63d1d53414b57d1d2d6988c7a860b929c5355b1392ec35a5e27e9190617603aa769f96747452d7113f5a4b2949212328bf852c88a6e1aca1859d114ec91a3a5948485494913a0f64d83da220b544445caf28c15e598770e621cbd0af13621c934e427e8eab23c8ad845c2ca724dd3b1591d44fc358a748c8d)
(k 8 16 0x2ec4c53b11d58cb58575312c64bce113b4fc8482925a96529e5b49d95b4e4aea221668b93528a1112b254ca68910b92629a8888ea5a89f89f9174e45dd370b396a315494740b32d53f13a27e8b8564b52929b9094ec12628c599591368e8f21392d4a29430ea4fc0752d56b3665fccda6e07f0d25a91726e8e906a5826e8ba724248d016ab9aba1269da6e26e2c64dc5daba5988eb4e1064f997049a9628c9da7e272234848e10e66381f49354c2444ed3906b2bc2f49d94628a888b545d23))))
(br 112
(k 5 8 0x12a12f4e48e9720c7a3a4ed490a95cc4fd114c44c553)
(br 110
(k 5 12 0x1310244c345ca78894440ee22e4d90f4d4548a3166588871611624c5190af48c43cc7)
(br 98
(k 7 14 0xb127627e9790f1068c8711222329194910921e23291a621022451104d96210a5984451921e53c2448e93b4dcae8518914bc9197a19c52426c16cb127c9194e28a11114d4ecae962099464b94e4b193f15524415e8884f96222248888afe136aa93b4dc4449c91948c4e51d45cd3)
(k 8 22 0x26a17a45d0934c0770f224c5e9024c43793227e11716c14d45d392464dc5d91d2b24c4d318e9d96213b26e48c81262578849068c84095205ea122a51926a4684881942249f1e44744f966246564b897623a37a324c42545985da3226c831092726184fc30a989392e653d350b347491afa11d2f59308ea6a4dc4749ab0e9d8554989662f48c87759c4dc2ccb89612f226a1354ed8f14ab397d4e42c51d0bb1221024c89d9621865e8a5425171370af45c438c30830ee4d88f444d32e411725ec090222211130c9f0771c44e4810a9464204d313f1614e4b32e44449104bd492765c85e91227488a622c4b505ca7248c2c430a5c8872f4639731269891943c1060e210a185312e44a84ca32131464891091721392e48c8961ec8108797254826a2da7658966444a7)))))
(br 178
(br 140
(k 8 16 0x24c1663146990217d4e4ba8831395a4d10bb505494bc5c4af93714959ca294b4ec0af1f5490792a42bc15e9b8a4ab6314a09454e4bf9a229eb8a22292176b897a48c2e450c11a2e469a8a9b8345234ec848dd2ec979712aa0b92e226463c890af18a2f469b02408b88b915e5882bd8f1710f49b05e98a13457a822d64dca58a94444eca18bb08d5142754b09914d2bc419366886183aa766ea723422865055508d08d2ccbb0af2e42bc2cd6b0b31763444dace9c89c98a93a2e17a59d0f)
(k 8 20 0x48892224d315d04f9662f441a7217652c1369a93f062922264448bd4e4d307b1761612445d8408915249a9a65753709b5151708894f292214b315552c4889c98693815e3b85897a2e688a722225aa460a4a7640971234b90c55042e2a493913f27627e504c5139554314b718e918588bc89b14a53caf9a64bc59c888915253524e8483594127687888885106224b690f059972aa9c2296212879110af0fe43c468915044d89a82d56d0fa314c28834e44695f28a1355147089da728785b5394442eaa08af28a26c88a6e28643d634bc25e9c9110b92722454b45c43c4e4b30ad9660be4889f21e35863888897a723583b2fe49816693846a2e4dc6293f4e414ea5a1e2d84989f21e9d88494111726e25e9c86920c2746392750c4d45ba1e2725a8a2a225da466889a813a579a29c89aaaa2a41864897243cdd))
(k 8 19 0x6e911091a221125246995f1552e53114f14145cb393f424709061068c86e8e14ec262374835c407334c5e97346470831c4d8e14c48c906136385352129782d4b32122352700ee254b925e29c4da626991716a2764c4dd1714247089883b93148c6e9a24887092f15e25e45d3521251415e4bc849a215ea795f11e5545ca4613b45c8897129e5245c849a5e8c88484e846a3248cd116710a2bcb949c1064448ca4615e5c92a0772ccd311924e4d8dd2ec48c31c5ca622624ecd112625ea98e12328782e45e927254555311522248c88c8889a62ba9198a10f3148c98e26c29a4182e511053a7e53ca6a326992711a0d34bc444b92d434d35296504709230ae8b92f50f2cc4c488859d3b2228c9ba28210f4bd3b1ba52c5051129a2ba31c53a4651448cc793b30e5dcb3a6a5244d46ea7e53c2e665c539351669191149c49c2dd4f29a6345b53b32a6149f94928a48d1934539)))
(br 98
(br 173
(br 152
(br 109
(k 4 8 0x28a43c9589b0a1222aa8d30a14ec26541)
(br 136
(k 7 20 0x5d459826c2be41a32548bf0464a94fd715542a54902c581312322a497127e2e44ed195541ae5f8b99724657d13f5d4bd14905f53b34cb48951521365090e1ec17a699861425b95313948ca58be95f0d8afa97a8237416e458224bd244588589665fa561ba35c1a69d94b2823752b5b409f8b720d2f176be9572925b4a296b2a62ea2125dabe4ec9c94b1452ae49d2306f35cd1)
(k 8 18 0xd127610943c28c9c8b31266893b14127695845aaa26c1463788718624c2584ac672ec24cb10a090a4d97e0871574252b16630cd34bc126879522566e89d822454a822fc87a5e24c3d87327210f28cb112b34c6194216243cab8258aa8aa9069f97b0bb5f4a68bd0a6aae654be8508439a69d8ca97a186b9a56173302be9412ae4eca69393452f28a8c810e958ab93f2ee8c92714e1065b843a1e3752f2a65c86986397e2a45c85a487aae2dc639a21a29d85881d48b29a6893b5cc13230c3daae4ec55ca117a2ae4ec244a11725b95f0ab8f64eca74ac57c9390954d23)))
(br 151
(br 140
(k 7 17 0x181524204b985c864a923685f1869f8a4aca11234d590185090c92aa2fa7e43cc09652aea085c8a491117a4489fa825c53918f073172418408676bc2aa36d3f282af8a0a1e0bd1bc4e48321ee584195f21e36d9f0af06722e419860af2722a9112fc69966272918dd0d287d55c2845892b2e417293957142ba8d892703555ca0ac61b64ad9505993b1423452b0b76544989597a1f4c596f29231c6da725654d)
(k 8 21 0x59cd34e42ae889171a66495f069a920d15a4891928490f02e5654e4b697510f295530ca9654ad23053a56222153444bd16232463917224b8aaa292272648d353c2a68785b52b34cbe9752aa57d3b0d750c2222f49d8930b943d391861625f966272222aa8d35646c4bc8a11662a41129c8a52da648649625f42956909157c5c81029c90e30cd30815644e4d109b4246da7e1a621e849811422fc2ccd1084b2a91859aaaae8dd06493b15e2f56d3026542ceb69592926042453f2d28889f8b317e48cd121e24644457863a724fd091631114fc1a29c9492d2da85293f3244e4bf302374918889a61a2c58daa1e2da4fcd3949425650bd2ae374688689925e4ac8abad217a22c5a5b51023453f21ebe8be8bd15e256588a11ba2765b5392aa2a55d5042cc648a09b645cae89c96d2a436d81050a72b89590a096d4e4c29812be564d10b38d10d132424cdb4e4ae9752b2bc84e5ab172172699755254d))
(br 147
(k 7 15 0x116ae9a22fc63a461a2848c923252428a4fc5f5490c2644524811491423257112b3445da3214517634519166c085f4b5ae25b45ad6517a5750945c2441368b893554a98508af91732448a8a0d74fd5916615f05d0d1595172a617e8ca922be9fa561495542a630c9faaa5a46897e0bd30d191669c84e4688b351464a46888db)
(br 159
(k 5 15 0x1f45142bea09490c92825545985248b34c6ea7617d504292c1aaa4ecc31834e51114114a6da56564a9917)
(k 8 25 0x879a2285392aa534a78b922eae8c923256411955c0aba32bd97930d452965741356d14a245172722da8788b90f344a7a8205c97a9caa61921551128b9630a9324bba825bc689592be53c53939445231b652429648cb597f2beb284386f1025ac5b95f2f2344bd21e05945c688bca465ecbaa9a55ca98af2765bcb48c78b703087e3122ca1f8b14245059d0c3325172e6119345571174ec31d0f09937429c69828c618b248d17284b4820cab8bf45cdb5145e4b488ba82ae848d41117042ae2a5a3222e5e94d1414ed550d5a324eca28be96b141424529463246d9692a634caf94f52414b30ca10b33448793b2e231ea094f2ce9c80a92128bada524b28465175c465cb7a46a58a714957c57d692a608752ca4a9e0db1175c4438b731ea49232caab8aba7614f4ecaa9231b66645ac91aca2aeb79534e5114ac0beaaa2aaa695d1552baa0a2e1021a2ae98e18ea98b494e565231b652543)))))
(br 178
(br 140
(br 164
(k 6 16 0x25693868941112a6911296256a28d4868a122e4a68a15a42e21f44bc5131230c449661b4409a91722b28894d61417242539112565770ac88ba72599272765c4a08a11b65347b)
(k 8 19 0x31e539571ccaf9370fa2e4618514d121229aab8b92be2be5895e0a728c5b8c72ae20455cc3285230794ed2b0d10b49411a2a68619422d244a5637420468842a56598a09092b26045c97a162344a6b0a978959691852d24dca09771a255d392b25146ea220af50431e4e5450b11f4348b90ab9412041624087e102224a10aab325e543139286b5857927645a11410fe2ec5c8a12dd4d061861952508518c32f420c6d020ca9424a2a8217f505910d307d27cb107d13e28c348a134523058911554ab8588d12be1f93700bac09669ca862866acd0a9a6458514d0a313e2842f8671361ec448bf4e448d5503e9551863a89f2cc6baee1724acdd45c28a5345156921434863926444509b60fa0c92e4b10b922e408db1170d12145e8b712652c6d96605e893535391ec2a4a7a2225e3242ccdb1429d86048b9661ec9c826cb31b6bba8237571))
(br 136
(k 8 15 0xb328a4dcc284492b0a70a54dd4b12f515491492b234c36d4522e1eccd8152cd8bf45c648db26c2e54b0811a25246da569f8438a29494fc5a4a12b261421c9f91730a5f824c6da7e2f8126a48bf4fca28db1ec14243864abe4dc8b8bf30a528b349c6e855464969332a09592a6344af8a98a09731728bb222d2bc98548c17e09b5dca117734c6da2e13f2845f8c9292344b88529a61a659a5e0bf55459a4e27e4dc194a497134c54895992295850548c64ac528ab854912439271422e23a83a8a92cd6912b22e2843a84488ba5661464ada106bc8bf145344344344bb875284c28549925659548d39)
(br 132
(k 8 15 0x2ba4fca0848d531792829f854cbb2f6ae9850c92be13e529b697859850d4548caea2e13f29e91ab227e27e9195d49c2468baaa10f5a431d2322e5b427e17a919175b4ae969504c29554ac14e978d317a344c28a2a1e9d85e468a7e28228234d8348c48d3b0bc95548cb88a54ac48c9daee1264acb88bf10f4bc5796617948c27e449715b42e4bc96617948cd12f5390166939431224fd1727228cbf0bf0891a2b485b9662952f2761b62949796934d49)
(k 8 16 0x9b93f0a117e5ccdb2aa5a42fc5dca11a22bc2954d27e12628424d4d27e448a94bc345271720d20a52568b85f1122c4a115e5642e53b34c058a562764fcd11b424c8906d27c2842c46d29252a5e648648488c913f22e49cc28a611714caf095992a28a98325795ccb693f2562852f1271ccd102986513e508c9685234e41b6bc9492b25a4648648324db4fc4ec50949294598a34bc93895917095b823248112b5745e89f83d9422fc879a21a659a7237427e5a42724fca132252459a5e688852245e4344c6a56664d486896231c8b9552ba91852d2b1361662569189ca2e674c895d3446e9492a541))))
(k 8 16 0x52abe5542d2a48752ba34d3712f13f24d4d15f08e9661a6a690a95853827e8ead2535494642924fcca9264653913727e5083282649513a4fcaa8810695a4a10b89752124fcbf5248e8d34c40854bd4d0932cc25e5fa7e25e268b9a321222d887a724ac05127c5a549294af94225e98a822724fca2897897942ab9490d25fd170b71370be2924acac8a4a8228a3494a648214a694e5fc8b93926e2ec959a610a0b14ac4d9a643c499662560a2348654c44c422ca50a260c8c9429d81ec692720f624c4f89795f26e4c4a705094e4182b84089129cd34fc2842fc3d89d0bf2c53f08b93b13a4da6e0a74fcd310c4644c46887f0a15a4bf13e1225d8a214917c5399209ba32698a299230c5d9391b44c42c44e9a61f4418c32cd11)))
(br 93
(br 110
(k 1 0 0x0)
(br 173
(br 104
(br 145
(k 8 17 0x13909c9161024c49321e9387b2ee15e15e4993b0af44424c6716a15270849d2f29eb183b8a721e3d8889452722bc9d8a742431c708af21e29c5a8675055d1410708bd5748795f4c420d3907319c9d855caf9065789cb0a5b9190850f64449d855c4d2de43c20d310b32045a95f29c23422c5790614e2bc6b16a5b8579112625bc9786f0fa338ab8b731d2b14d29e29a9380fd692625645babe16e708ac90924e16e9c97a4ed351350ae26a3d8625792968c89d8fa276b088486495ea18b714526a2cd4117927624e504b344517)
(k 8 19 0x14549ca190f29654c709411b611924c708db29650c5e9592a649d392224ec6d03e96a9a89784194b59c19c5389aabe55c16ab383e97e8b8878a74ec7b1671111ec878be95855c504932722d433624cac8832824e46f46424c58909232274bf17157c5050f4bc52c4ad452ae256a094304b0ae58d2f09a83aa2237a4e2faa9a2e02fd4b4ac84a2e55ca790f2824e47b10f36c22e8c90f4ecb308b9435242fd452824e43242fca08379412ae6b8c9524ac90f0870da20c4989917e5cca4a729786490f36c89045abe1662fc9a8b52ee5749caa646457ce12de59c8795704d4bf49cae95715d504274459c22c65b93914d09320d190bd43c07c66c932c6292259532d52f1690b52dc878f60ca55cae9394ed31))
(br 107
(k 5 11 0x9889312f264ab91231c9da92043cb324c618c74248b8912764a8e1)
(br 92
(k 8 15 0x6724e0cc4648716548c0ca5994954c21c918ae11a9d84bd352224a857d3526259c4d488a4e21c8c8f613b2469a9862be2ca6185f8ab8af21eb385714e97852c8744430c6f10f2be3d817e5386722c9785387e1622b84c8771bd2315f18648c48c5aa762768795213127629a37aae4d452d5f25e54cb39272cd2b15529617ea293b24614b5949196102348949cb2a8a16548d431494bc48d3b464276a4aba33212a5889dae2a68a48555632d4919792d258535081135106918579492465f93b0aaa6a14aa4a22222294c942517)
(k 8 17 0xbd4bc478c32a64ec9192b22e4644a884828c9904d9322c2918932224684c9b68c8294db1191bc91a1e262464b109789d9b6ab83bace29cd302f4428e624c529325a81bc4693b1264c51911243c5a849936548a992f384b315921218e26a2bc4ad5748c8885992b18ea9a6212b424498c75242742a8ae8a5888aba2549aa9284a2e2927088b9922824e46384a8888a6aae5952b04ca4653527145282af971272c48a0a922222252f33e2ae988934642e655c4c4aa98e9795f2222624391736cbf))))
(k 8 19 0x4ad4d12f05b47434852a6a29a4d4af22226a4ad093241b4534894642bc23245c3d92a1024e89909d224d30be13b2be10a8c97723a699571cc5296616614e9d92b4c406955cc9139464988ca15e27c4993708ba324c8de1920ee528b3232254499060bea724643d85249c9690744dc5f294388b22ae12229451052a5e2c54d15321d310aba2e2381ec8b23c26e2aa9c9412ee5757923208724c57a6229a8b88b91e4c8534295095e4aa99208d0512944c8b78d22152f10e0a288858a2e23c890890731244c85786615e2f9665f82884c5572ca23ca0a9a15703f2747713211cb310e0e614a46a76878225692ee194504c90f62824648489115ea684bc59917164ae8892fcd1)))
(br 95
(br 136
(k 7 15 0x9b82b68ba5e2da9591d26e142478afa624485095d15d19224d5515d2245142c8520ac93528a2c8be1945511e122285314fc0914c424d5f4fc1f94f26a4742ae53a560ea9b84d85895e1629887f18c15e9b87f02ba6e1fcb125655d171ec2840610d24393a4dc3aa622924484288b0fe2bc488951ec27e3d8aa95d22413aad8438d32842747f4c4b7144214418a28959a6ad89d0754c419c2f0a115c54c8b8fe24c284af09d30cb3)
(br 139
(k 6 16 0x1372ba5a48c94523a2ca0b2a929ba725542d29ba8a574af85953f4d45a4448a48508ae5995f2e695b0613f32e5788f0bc4fd2f2ae04d55c55d5d12f2ba9f897a925148cab612f2be5148c8aa67cad9891865747f)
(k 8 20 0x4ac9b93f053a6a1452ccad898aaab89691574dd2f12b1554c4b294f26eca8aa9792d23a98310e28a53c2cca49090af1712de5a4aaaae0892d23b93f525314bc4c497a6eaf89895727e4255909f8af932b9965155171131524510791a2318b19690634fdb51450892f612d5727e2e6469320ee61a5e60c43a8226e2ae5645c54113f554b482554136a30cc0853a6a0e69889888e282aaaf227e2aebca9226206ab68c32cc504225731494c44c4951495a41dcc32852f12f28295861acaa68a7826ebe8af4c4e595b14a0fc2bc98898a1e2924fc9aaaa5054d0a514215e15e58857955285311a2ca8878b726e5984c4284988b29b8b31732628787515415e3b8b730d2f10e60d391b51372ccaa96927e8c85253709308b5253f0890a753d8f1710af4fc98a5e2bac084c55528253c166c195d2a60ea2ea6e262b884490e2d24dd2b55d1d)))
(br 97
(k 6 13 0x4bc9584e96610f4bd3128426a2cca287715d524a157c0af4c5732c253d550b320c2bc284b32aa46857c3f9668c89799227656cd3)
(br 89
(br 87
(k 7 15 0x204550338ea4d45392a2143d88d0812722b61c53b22e4d44ac8b8925649d13926e56caf9572625fc9f884a564c9a60af94e14245c5713613a2844c88b9363584aa3269a8213a13525e50477264509371bc040a2e9593523a4dcd30ae3c893)
(k 8 22 0x950a482a8b693126c9d14e272a28ba8fe17d4102b1f4aa89fa325081cc9c9422624e465c1f53b30a4dd572744a93543c13aa48a104ac7726e1d4791410ea4dc4493a464368672624fc9b03f9628e81fc0fe4d95b274770c219c13a3e8da11d2724c48c82f5bc538960fe8483b83b93726c4c8aa13726c4d4ec2844c8b62564fc9b82753126a4ac284792322347d4441029583b9364d42843f84f83c9429d84d12b09b4fcafa225882845ba7645c445192242248d11e13b56c1dc224a11644d47927432628a35a5619c9893507756c9f9322541dc15c4f81b27e2763f94223c1dc359322d8e622e12a9b8ada6a1fc56c9a88f0ce1fc9b055cb14aca1a1209b2751d0ae96f2be43c9fa5655c8e87f15b2321628ea763990a0950ce4d83c87f12a02aa565084aca11369d8e68b84da121370ee508fa1424688f14e2f9a60fa07d2644ea1e26c43c8d3444fc3f82247f43ca5))
(br 104
(k 6 15 0x15b2bc4983d80d64e89b5349f95e0da4c99211d3249f0328b493b4fcaf1325385391213e5b83d91a20c27d0f)
(br 91
(k 8 17 0xd307b22e34c4fc2b6348a9888abe4ed494c57329e26e1061ec698be0a2505314ac0a29ca1e2220734ec4dc7b2729f89da9a4bd192842564c41e44d26e6b41223c8a4853a56464d34ec4649b89127e65c3f95b45c58c9f8910fa9782a8750fe4bc1f4c7204a112f2342765244e45b53b4accc843c734bc10ea087f26e8b9424749d08d2548904ad411392920b52f07f45c3d8a4a6a5087d0a12548e853a6e5280d63d83dab622e6bc9d9372aa19956d2f2244bca515b27698942142224488a52349b)
(k 8 18 0x12a664b8a5e4d4958a0a2e12f08b4dc9594a5391909b94a4c43b8a72222f94220c4389b09f07d0930ee0b15a47d2324587b1a603498e97a12274a707b1cc43845d3f13b25e4d42a92b14526a2ce08d4bd452ae8491d53414a2346526a5844bd192224ad3f29c4fc4dd1d12b4d47b2bc0490af554a187d13a5382f89790221a7e1444d47b0d614a24cc70af56c9b106332142639490e62143c92b132274418d313e21c06131ca729429c9b2242bc0fa63847488a7e5794e14e5289b23cc9)))))))))))))
(br 109
(br 133
(br 135
(k 6 17 0x52828a528a318a2c4a14acac8628a891118623d2b30224d3112b4244c422c26a9496309113a618535395cc4ca622563d8a5912508bb16228a29a45c42ae65285286d59425e49a125f8d1)
(br 105
(k 7 14 0x14e57cb385fa960a4922a58142a596960456c5d8af4455f02d6b3a225fa7e5cd31157424a389f89f9332e64d49885f8c55254f474324848b71122929885d986169324af13f2fc15e2728492e4fc29d311312255f05901d92e1474c4b706b324af16728e25c9a98612e17d3f11250a561422bc2bd0927e47517)
(k 8 18 0xa789a843a624bd4913144434a2954f2ce56cc89694a422e62aca1362b62952922e508988284974a4a38488a145c3691d30c09321da732a30c8b90928e26a4fc565311312251d13f0c345c44a5eaa92b0b48959632844acaf4c42bd732ca5dc4c457949514ac8186988cb95e2cac3853967295292e6a785a54925224d091491295142bca4a128b85794f14f2ce15ebba6688abe11d25c294614508614a551444a522528493323a1174d49eaeea5856c5394f4d57d052a3ab98a291d2525953f061a968892b09ea560ada92528af14e55c4490927e948a7a22af82bc28ab895f2ae5b53d4ac1265381864baae628a114b1ec42429caf4fc44a525245151112b15760d1d5a4c9)))
(br 139
(br 89
(br 132
(k 8 21 0xb98af29a21e0a0adeb98bb3328ca5e14d25e8c8d321e52d671834fcab97f14310f3443456714a52452c994d40891563c8391190e64ba764d4ab8af07334d1d1431ce9482ed6713630cbf016239a8217c9a8c3136186aa94b2fc50545286039525190bf4fc2828ca7608543c528c34a4464af15608e73ab621e0c516c518b793a21e5d8162b78ee6995b4ec2941a63e8ad8e62b6b4887b062944307313656c46887aae3583993b2ec850d310a0971dc55c5b9a62ad3b0bb52d85044a32232398448a55942544d11950434cab2720c5464698b61765fa921322fc0d8d114a0ea2ae4c88d1cc9c89d2bd2b)
(br 142
(k 6 21 0x2ec1a9021d40794acaa9432ce409370ea25c9d1562fc2664d96e15e6180ee4d8f2628448d315630c610892323881dc57a924ec224e72865e4a51a208c9a63e89711926cb10b717e2c529)
(br 97
(k 6 9 0x5f85792e12e3c84ac9705512ea084c97e0bf274af07d12e3c9422aa3f83b85704c8ea234af0951a72765782aac61843c9421fd19)
(br 157
(k 8 20 0x1020f24c8698604d35cca195b2c42741e4974dc514214d32ac738558d3234264950a285511a2f8218ee508146a2a3208658c99833956a096e4d8a0861d4513252cc08588990f273a3243c4443b9432566981dcd34e4c504287f1ce2ac50819d372666989d26c52c698a12324489996e3e8a08b10ee12b2c4d311e1a63e84d91a1411ce4d93a2545cc990ab344b38e613d2722ce999352866993716f2da2144c88d2b68c8ad8d657813a5788f2b63987f14643c5897607926a4e4b712b16e56c9ba1e2eca5)
(k 8 20 0x256a093d142256a59430f24649f85d84a4bf1cc264af4cc52cada5e2045dcb185f3142ee5fa6a1a630e08d27a999434e4239320814e495073932282698e62dc2ecb117f314274628c210a1320995748c85f8b23a95e20c518254af25c4087f16e5084b86f344448508810bf2bc2d85090617e4685f93910217e5787e2ae878ab2954509d0594d107312b594d3514948792bc448a51f40754e4449110af2853304e44ac750d350caf514a58b118a224514a510c2661a6958952bcd58d6162214214c52ca25c998a30e6142514af1123445bab61fc9b)))))
(br 95
(k 8 20 0x3f94a2ce618a2a8e14c18a5289bb0630c88906162698154a52ec20c2942ae4b94916e15e3d8d194a9a9860f688889026ca530cb98a283594d58c234c34d509047a129f93d23210607314ab1a1201dca152cb4b4e2c655c3b30d2926ead856c84b0647431839ae634d6b0972ae2d211a1848515b2e63ba12534224ab9671068e9111420971acb68a115b58caf0a889d2c62caa39420a212e284c513a5291103d8ea5781edab2b63598610618342411284ad25156306294a618c615e5a45a51d21269a561734fc4fca4a8a1bd0972bdd31450971cd7b0551116f4c356c9c83998153425c12e39ab64fc27aa295b2940af1555b30c1cd7f2e6bb8528508a529261939052986a697f15b2925fd450a5186368a2a7eb1839c35474474a491122533)
(br 149
(k 8 18 0x12a18658c5293b1a6324638ad8c3146186a28830af1863b89db264b94250c0af25c30a6193b294a109d96356cc91562ec8f07385d47452529109083051a8a4b98621230ca094a14a504295930a360c28d730a358c28c534ed5b13b4e4c50a10b714a424478c956c3d89d9862f821e4a43c94a5049c98a264294359622ac578da0c714634c2665296e5090923a4483993b1124ccd104d92e0e60de4b96e12e30c5f0a131c5d84099213b2ac588d31463245b9452240af1469d92e688588ab176224579194241464b8891863246d0b7192276424891862745d94a1768ead208c936618504699863b84d8d62324785b98e14a6483245b8a5284ab05b9631a6508a398e588bb0a11652dc588a888caca9d89d94a1869c98a0d630c4784ec973245d95e18a3251d08509715751425cc90f6578833454d)
(k 8 19 0xa184d8a50d182ad3b4cc1ed630af50c9b56c698c7028c9b0c24b96314a618559061ad0734bc9a88313b50c9c93612e3b84d986b99422ec11d50cc72fe34c3b8b711e30c950c30a30519111a64ccb113a2925093620c4bcb725c25e286649495041365055b4a4878e723a4e4a51291ce3d8084ab63b9574bcbf91126c1624b8a523a999395cc0a128c5b9369f98a19230c314644c91764788959c0fa588589562ec324554282398a32bcbca661928494b0b11462bc9986d50c2c51d0973144ecb726c21457ace286419a2056cd12864795e05b8972722f69995e34d4511231c9b099a8a2eca50a294a628a18c51221626882c65089d0fa314a32dc5d83695e18a52829a628891564d9a69d8648b718e2eca58d120c0d1192a68da2924b82449731439ca48f612e448296a49925296947537))))
(br 132
(k 7 12 0xa79653144492f0b88b330a628588bb4bd5b0892542b6b8967464232979a212e20c359730da56c988db98732e52cad833ace5985b89d8892149c9a20b33444f89d9a62946484bd7d2d212f61539262628c355d2b0bb894ac624ca7ab6126a58850a28da16952c9785a4854ad291a21268caca2624ad73014a95aca429574d4bf)
(k 8 20 0x2769485f0d32565889d95d0dc86f2a20c29a9425049da5625cb7156176222588ab0d34a4252444592844bc99aee2529a97e12b4f44ac05e4dd2b2cc6488f0a14f53b13d2fc05b98a2ec558971429588f2f69d9374e456d590b7176a7897a660284b3126ab93714b17eb98ab9394ac2cd3b4bd310598c94ac2ae95999166584c09312ca1e49c94f2b25fa6a0b1a565089da6223c5949d83691e0b228585166628164a11354c53716515b26eab97e9494a0a14a488825c4f52f28452c2851126a988b994a5f854cbf20c252988949311832caa694106b4bc2626152910e88942958285292224ac358b72e69d80c455ca12ca1429da561fc498154970a146424c4e8ce13927414479444abae60c0a661fcac92e55d672ccc3))))
(br 113
(br 133
(br 143
(br 145
(k 6 12 0x4c45c8bd9530ee4a4b70911094e45c8832964b8a58425394fd970b5106c382dd595fc565570d3aa2222ab93f212958d084c4bf2f547)
(k 8 20 0x26230c9e827e13213228cbd11a13c31aa25c8795542bc711092745297e16e2fc26ca30f2136398c30912bcb505597213427e0af1dd512e42e44d2220a4bf0be1c47d0132aa9112722dc5289d53c2924e4a6aaa4fd090c3212b185555114627452afa49cbf0bf2ac26a4e4bf1562e49d9275cc9514912a2ac388989726889e85f8c310629e4a8ab1ae2e5552ae49ca1163167122988294b74e42922da5e81bc872e42f46709355c2e4b708925455d392444c4848c320cab1652722245a88325c30c20cb51d410e558849721724244396e55ca78ab88712a61aaa29213125c5558734e2c6b390619c93859ca78952dc4b8285311311c4544b912a43898898ace12a8485ea221729484aa72618a496d1315c49e8b931a13a88a4e488ac9311d4bf026c5f8c317125c834c42e53d1a22842697f0e24bc4249551c2dc63c5e8ee54c1dcc335d4b))
(br 149
(br 110
(k 6 17 0x7b16e444488952144c89e8a88b71743097b0ea2be448730b9594a313a1724eca90a322c1dc5b8a728a2a44a92e132254444a530c22c284b734428cb5)
(k 8 17 0x11226a59c48aa255c4ed3918629e29e8485d5472bc51d4509fa922f5310938c8a1269c94a9231e5e86454959449cc3893a629c8a79492122629c9551675441644197288abe5f80a35455544450935276534a292923428e292af898a7e5f888a7215ea293b045a72509570524bf53c20d09276b48a325c0870a12955f091444338b726a5f8888ea2aab495613b55426a98975111424a297e2be155262a8898a7eba9450b76ec5d5ad28c4e49885b97a29488852a769784ed310952da8496367c1114255528a2944ed3159c424a6850a8a2924a8aba6a4bc4d55512f4e488ad2698aa9471471a35549d9492aea28ab2da31e98927057a6251c51d272ae2ae9dabe9e85b8bf27e444ab9390bf0a155d4512f1e42e49a92a29e2fcc30972ca444a3a7a28a2fc4e51142523))
(br 152
(k 8 20 0x2bcd72fc5a95d1a64fc172a295127e17e978d3244524af93f18135c35d8f0ea17258c5085aca12921a8d728a5343e93d2454b0ad8de1632ac52450972292224388b92fd4b27a9380ec5a98f52d471473425643aa720a5959244cb93d0ea5f85ecbf116a3ae616a6e95514f0a72bc5b94b03ba5e53cbd1530912965e85e9725649e8a5abea38aa8a11552bc5e8ea17b51ca594f30e4bc8319115f4f4a38c8b02564a584585ab469789794b2f53948c35d3b0d328a11248cbd96f0a9112418978c227a3a95329eaa90927615217e374449221225dd2f04393aaf85f8eaa5828555106142a585fb4a1720960caa5922694d304d8a916ea593b4246ea8e0755c40e2644a497e2e54b0a148c55a4e10625e59c29650a8e4ecd305e9a63387558c17e448bd13a4f452c438ab2c62a4578a30a74f469845a5e15612e4396e0b252cbd28448cd14e511)
(k 8 22 0x2a25245c5451ba51c912762926b85954b05297e6449395905fa522ce254a88d1322a485c9a6a59570bf5cc6e92217e292ce8b71a2705470914ec2e6594a7942345230a14442dc5f9ae9e85b82bea8922284419475148889e8b728e55c88a9eaa85cc9489112318b0950bf56c53a46534594c3285270d355ca8a7a34456457aaa4ec515112929c84e5232529a8193554a12b24eca4891a7258c48ca4b225c4a88a78c1a462acab9632ce0a52fca7abe0ab2445f8cf16e6993b0b9375114f44453504eca134d290b735d2f))))
(br 143
(br 132
(k 8 19 0x988d12864fc5793717233c2b24a89d29a52c4b825d4b4c45c9532565b89898612a2c635c889392529b868a6221c958254b593b2444ed11106127222a99764e459821c950ca59421cb930c444378c333c498555312ae4dc2ed112562a6c18cf2725342e495a525ba960914ec5451129a4a41a22e56b0874ec95a62ba84a85d9122cc8887d2a24e5592ac4ac2e45ad552dc252a3851c5110e9894952c2225bb0650c52c5b94324c262b18af2ac4a42e5492e62564e55514b14b2e53130c16eb589b8524692aa2bd6b2ad772fc2ac4a407abe82ec9919455a625f89491a25407f1564c88d2fc4ec52d39254c1aaa12a68831a4a93b554beab2061959255391e523)
(br 136
(k 8 15 0x1514ac2ae5452b2bcac8a886193953c2aca50c358c18719c10ea996e55cab06725c10e30ca12753104397225c598c31761769ca761560652ac50a62156c193b28e93a9618654453c5d9770e65f9632762a693ae62aa2c69d8750aa8912ac4ea6251c2ad391311662dca10ab49c5fa6e0bb5444f5470974ac2aa9da720bd2dca3a9e0bf156338af17526e51c9d0bd1563a8578ab4f425c35a7698a4609d2dc4dca395e17a33d5103385dac6a58af137544918979774cc51d3b13b4acb90a390648c998b1a564ecc30c30bf2960af5ed5951c564bb49d19)
(br 156
(k 1 0 0x0)
(br 154
(k 1 0 0x0)
(br 140
(k 8 23 0x19cb71662da55c19e3395751c1022856b20caf14716e16e4d9760af4ec4ec57a8e43820d2f2764cc9f8ab16e9585585d85d8ea4fcc7a8e0ce2ec9b021d6d51c3e9314ad2709b8de14b17643a8e1ecb98ab27e14b20cb730604c55726e51c8358c5dad633c1375656b16e5945da6650c2aeaa93f15951d232ee17625ea58a3a7e26258c979291634fc670a8aaa51d235b410e51cbb27e9d84bcb70af21c4bd8f2d60b721cbf13f2a2558ab94b48c9da562762ac4c4409762dc67a4e5c8c092927a1c42aebfab258c988a381fa962c6ab89fa4eb699105a8734fc438b1a9616a59458c590e6a38b5a6648c830bf10e1025ad4d12a1574c5472462469da561471ac3b8ab08121cbb30c17e55d4714330c5b82cc2ec9958d2f07b2840825b8b697a15661a7e17613f6b42097a132618a14ec1652acbd0bd166174c325e28ca384c89d2ec2844989b146274b752cd7)
(k 8 18 0x772dd4917e2925e85e8c2508990b31f425c122a59572541888d03b92a4e83453f184344690951e40e64aac2292254990a482ad8f58cb73522bcab83d97e0625994205d9a2488790b2194b688d0525c4b08488be1862fca1106aea7a07d12f2fc618b74f4644254d11341662dd3d194062c88732daa6868a92204388895442442fc578e209f9564ec7116e2cc4e97a0de2c82cc711942fc6889d0ab55c9f84e8cd9565e85e96e4485f8b709b1dc51d3b16d2ccab89daf61562cccc8af1a22fd5328531))))))
(br 145
(br 132
(k 7 22 0x50c2e4c090a0ee988931ac0d69592744451d3b52c2aa4dc688449729d86929e2aa4294b0b724c344af22228a2222829daaa3746886910a31a57a564a83283eaaa2eca384ea2208304ca563b92955c9394f27e2569b96507d12b234af0a2aaad4857b361574a57f0af51c2bcbb2e41f49a855d2b08926e5e5110bb1dd552544ad4317d1a42aa2253124cbf)
(br 140
(k 8 16 0x9e84c82f97d254bb33612a4fd551551e42f622d5916e2ed471310995552f03aa8a28a5d9272b220c5097e578a28a397e1570eea88a1286514a3a62444c196527652d2b12b068d5712ca58338b751cac97e262132a3a5e2769e82f54725427eaa92b08b2560d64f555296a2852c6b11c4f4a10ab97e52c9ea624189d9590f606b5fd3d28e4ac65c1588b52c2a235898a569781cd552ae4aca39592f63629d8a3a961993e28e4ec988bf30e49c214a38bf13ea185489f1dc584a712f256599765c82b8b71412764fc99afe2ee1514ed5716e5655524e17aa381564f8832aaac9271e42ed9117b06b16d13d471852fe51c9f04f8d62e8791475549f8a087928a5958f52c28257d472625549f9512229e8a285d557254af9910f22a29d8aba62958544af89d34e25d2b0bd51c5446712b0ea9f84c94520c5545cab22964fd272fcc3)
(k 8 18 0x1764dc51c9b9725049c95719f0a1155142578d102faaa5ca7a2aa2c2a3aea172a59570a511a4dd2f5145549d8bd1a20c295e2aae697b1955bcc89334f4a8972ac89d827d4716e2cc5f8bb15116e16e2bd5d296aaa7aa78545552825a404ba964dc2152f2765caa2276ab8d153c9ca5609f2aa2ec12ea89394ad3b30c938aa8aa9162ec558a38d65e451c5da960a11265545b8b314e2bcbd17218c22cbc8a513a52d5f1762acbf0bf12f0ea4ed551564cd3d17d14f554a0856d4b51c9ea562de56c2746ac892fcc885094a564a585b8bb0a12fca3a7a29617e9b8d613a4f4c34e531)))
(br 136
(k 8 22 0x9f2aa27a4c4aa91924e2e2146af85b47905512c21c6715e5084288329425c634ac14a3193e5b80f43c95f09590e4e4348aa5089f13d2cc9d83c8ea1424085991a224d10338518318d62243d98317112c4ba56025a960cec38974ac8713e5b89ea762562764f9a22624ac7510651c9d0a10b757c3a93b15e5389393133c2624e92215d4f4bc8892564244f49d82344f84b94eaa84f96695aa216715112e5ba5657ca38aaa924dc4d8cf276a5895a6a13d0c695a662569389794b1671651f44f49587aa884f96649d19029648ae24bcd8a7a044129a109a66c21d2b0910baaaa625c82552b2ae2564f434e9589523260d4b18ca38cf0cf49cc3)
(k 7 22 0x14b2ae30cbda8e514a18ac96727a172a581729daa251ca58b54bc4bc4dd3b137172a59a21a2a293e13b27ca89474fc62d2746427e52414e0b659a7659d5105190a1f49d8a95943446909786b54463d6724e57861a8a8c93d4acaa8aca72172488a10b18c30598ee958b892651d190439a24dcac85ba5e2565484fa7a24447955272578a150499935028c4fa76276172a5945186a38a392b67427695b1e276c089590616a28e4faae8c89127255531)))))
(br 107
(br 133
(k 7 23 0x13d29211229a689534245092904485d8af54c26426553254b8a3e22cb38a9a4e1491531265e57351ca781446295e13d24c911092f45a8a113212a4484c8bd59d270a5ae6418a9a7629254d4302ea1218d2f0a1a5e49cb18bb0bd2ac9da1e13d2542d4a71421261cd4902ec3d16a56d730af424524bf24e12aa5aa614b21249cbf95b54c49c4f14e4da3e688a28c74a5310a6a128b81362ad314749d92f384344c9)
(br 97
(k 6 15 0x1b4284bd18e0ab4449e94d2964a89d9668f84ec18e9d84ecb3274629428f96702748fa7650a2e0dd50c27e63a3e648bb46450d0f04c8c513e65c24d1127a4bd3f2ce54c4890921e49d31)
(k 8 32 0x1322922920691325189545cb990f2d2564d15449c84aa6229a488dd2229d8732ec12f276a495d12a59c4582554d45c6e9762f49fa8e23a4185251f2e24fc879261c24e80469664451f0d1464bb2ce9d93f29c23e4c488a76244508c9064d1f26249c458af4ec4997314e2a2879a24fd3d1173140bba3e23e9b947344b48dd1662f44dd0f11d45cbb13a3149c9270e144450909192a9823e2b2989a24bca09390d14644ed1121249cbb11f2624bc9389f27e9e90f58c9482222a20b6a491118e8f96705184ca6e5a49e9a28b9272729d9092ec6292956c1311664c9672e22545e95d2a624408fa925a4ac967544d08c52f251cad9374c4a28a8a7a50447c59a5e2a28b92709ba2e22c49a32689764246492952c0bb5249e95d26254c48a7605149ea3e449192ec51d3127e25c22e9b8a721e599a2314509091924a543)))
(br 110
(br 133
(k 8 21 0x98831c68a6288897ac620c1a24d888849d7329c5488f4c55b04f4d15ccb2a4616e09b4c412a53a4668887952a789190950c4cc18e458a18c70d12dd510589515a44b95d3523145a89518e172c49465153b2ca18b4f4638c55246184ec538832ca688b4863aa2594a13245cc136b49552fa22d4913b59c25c57c544544911022da7613b152c18939162e254567214a302dd3b25e5196712f5cc61a62848398830b50b893d54c1d48310e5b93618c3444183256316e4585098e53868a662da14e0b91ac3eb0e6748b26214926a6394221e2dc9d12a244244c504a98a528a78b7192588b528c10f27a288c525e25d71063254c34452b)
(br 105
(k 7 18 0x20cab86797145c28e2cc4f8ad89ba2e3ba7622e5796224c45d490b319e26e8b9021172c45b9128c89126a2e61022964d44e47726658a6e56ca484ecb34c44ed194442664c44589c8890b35253d444a79432465082c50f13d19e0889494f5372669ca2e1628c85891216643cc52e42b29191725e4c4448930c551d09)
(br 97
(k 7 21 0x9b4f422e99822c63a7a648811334c428e49d2b12b27c8b9228884da3211921e4ad3d2641061e49e84f41ac244b92d2b8a222645151904c8ee5193e117524a694128a4f4954ac47820d112cc2cc578a150c14213e99a22988959171429183252b22e4649188ba864c50f314088a669e97253ca18a1a3267817228c4a89922e0a545d5b4ac4ad310992cc256ada4e22e50c98a466281ec4b8834aca588f51d0910914346493)
(br 153
(k 7 18 0x10f0a4ada584a28b91621e4a882853d2769c9591264bcd10d14c445c9e89da5e5844e55b29e2fa988b997926e4c45913d162958988a125629c628cf52449c958b10cf16229c4e5314f4ac89da5e5ca221a24c4a0a46598c9)
(br 163
(k 1 0 0x0)
(br 158
(k 7 23 0x9597215b09daa26893943ca096b09905a9428885514a1112142148d131294214d113227c445392e454822d1112a0ea43d39152264b116d1112a26896928a2942c5311312a49d0c595f29c3c8d15242e468a4e5041275249c93a654888889728b8272588d10b9972a8a1e5052308522262a561652621e4b995927655ca889315e688a913926229c62972505432cc64919)
(k 8 22 0xac831d0928c1329580ea0965c82a87d1160962882593a2540fa4c4290f22da4c5751d51907d57c1dd230573441d4994ad510b25989324e09f54413106b1162324e8a712e2555f03593a2083e9a213b344994ac67aa25e42224644c857d2b2e44e48c9a250d5156c102574688414aca28cf0d14d4adaca5989343c465172c40a72ca9593118e1834ac12f264baa7687879172598a0a4e525090b32c4544c90b28a91410990b62141024c85b1f427d65152081544b94ec26440961152505492cc348918b12bd2b4644c48c92618312cad88c8ea4d8b38959628b8524a88b18a74bc25cb126256cb9444c5)))))))
(br 104
(br 133
(br 143
(br 145
(k 8 16 0x1224aca30a897e5d851828c912dcc38bb28e31c142578ae926538674a70ca2645f8a994717e5794b2ad3102f54f4d45b8cf13f2aca694705b8a34fd3913d444256558b512b43cb78772a614e5d82d52f4e4a5a625c85b851895853976244950a62fa3497e21e1625c8f21465a8564a694e2549309c932648588a70aba7e16e9c9312862a64fd4718e29d590638b714eb197e0a6a59568e851c7906329a2ecbf14b5ec2553f2a615b14e5191a15b0e2ae8488bb2a646926306648358bf0358b72a24a95b11d1c49f95e31c1aca72a60a7256554aca72544a684a8b10c728d3f26254c5f09114e14e14e5892a18e519311471ac732ad090ab27a2fc55cbb0f61dce1)
(br 135
(k 7 17 0x27213a0de848508650bd156488b509a4744a90968c68c64d0912b544b94c42e44ac7b60c05a8bd2e4548890892642e53b28c21c6384ac89122274848e61c2296848c62642a4a12ad3158c2ed732a650c29629ca30574c758c3ba762f25645ca6a2ec179474b394b545530a9aa214698a7a2b69c97315150ccf)
(br 165
(k 8 18 0x1261c245c5fcaa9614742e52f2ce2f2474ae93b4244ed272a650d4d139524525111394f44e440855a1221217e8eb262124449eaba17e5444692727621c29c14e3d97e12a4488d26c5088e96a2ac2ca9c91156ca30bf0bf0c70bf58c7b1092ac218474b5224b784894649844b062984251d2b25449eaa60ab225434fc1492242ec7b3421765c85d94e2922ea5c9a72a68e96a0c9a9214e2c51d2d429ca30debe84894214e0a764ca487b24c29db30d5a92a98525930f6ad8b90359720da5384c92a172a984d97651858d5b5ccbf024431c9329d632a609158c1361f88f212a992a2c6ad8b904aaba1ac8e94655a620b391724eb1858cab2d45d95318c254478a728ccf)
(k 8 16 0x2ec9383994927e59c3f81e44399e4dac624ed1849d730ae4fc58ca38ce21cd1956262c99830910ce33c4c4bb1470eeb9aa60a8a6249c632fc2c45a8a49761ec930a68e62c65649ea6256c0e64d8ab346679930cf60c1ec5255d07314e9882249b1bc4085387315107309133d632e460d5b5cc4754313107f21c50d2f0e62c4bb2d42921622aca72d44a92f0da17c931270b52acc19092ba59c2d53d12a5cd530590592e4274bb292176559462920eca11491122eca889f9531ec4d48e92650c1f89381f4a321250ca9a7eae8888aca724d46b11d2122b2424938891ac31d4727ea6842470b4656c93ae614e112ad89f9711b449c5d5635246d45389b0d612aad9460b2424530a3139212da8b392f5246309f92a57553109272146a893f2e424cbaae69897e15e2725c89ca120f614c9b28627649816756d871472fca304e3062bc9389b2ac1f44313b05c9562648b946b1828d1154c1b4a48b950d3f32555))))
(br 149
(br 145
(k 7 16 0x9a8b72ae15d2f42dd512aea793f28e5342a25c8574a70fa8880aec1946578b70bcabaa3957474444e110916e594488b90a72f45785eaae9c820caf15f0852f55118e12aa791d26a534b19392ba5cc87a6213216e14e51d730a88992f432a5fb1e578c74c41392bc63a628885f4b285caae57829d3928e5a407a9895d2caa897a1725b45195b2d253c4c55d18b594639474444c455cab4d5091473852f0b91c225e5790f28e4fd3d)
(br 152
(k 8 22 0x64ca1a5e49c0ce5449c8a313a27a14e58912112e485789f972dd89d8bd15eba8519471622184ea922229785193d17228aaa5a824eafa9210a266afa8e4d45b85185c96710e49c4cd4757c2593516e5e85ad5f1362bd7306396754c939752124fc2ceaf85ca4e999b33268881091eca3444b18889064cc444a11671332ea214519725e8888bd5242e4674a49462e641a5eaa97e22207ea78425672225c4ba95f2ba17ace95b17504194688a9e4f56315116c16226a5eac64bc9e8d21324f5930bb16e0a718eb185d0a32dcab4ec5442d45f95f0bd4bd633264ec9e90a10e4f4489420c74ec09ca727a65cb3a862220b9445754cc1165f89e9764ec638b75cd0f)
(k 8 19 0x2922bea88a3a122be2be9d8afa9e9c8a495f2a21069c8bf2d44f42c49da12878af91105c90f4ed3906485faaa9c89cac23128785c90f445271062722729382685f1f42f4b90d22929e85caa2b48b49112a64eca1888a72139445554242925f91138422224eaaa923848795115542593022e5f85fa4e4bd69192a48b4a7ad091228e42420ca996f28eaa94f4d42c428d0f08b2725f89b10f276272554c910911121293ad226c2ece12242d244b422b6c98da474474a382769c96a51cb0aaa2764e4979473841125fa7a16a9aa9a12228c16ec185a96251c0b2518834444a82e51159c9793d212aa8b38b70a7111554a315510c2dd330a32ea5a49393d1c2a397e0b10c1946afa72088aaac1a3a0ab55415651943545750c497944567063b06a4815688a3a3229c97e0ae9469c9432c6425691114bc28d3d3253f)))
(br 139
(k 1 0 0x0)
(br 152
(br 145
(k 8 20 0x265732fc63c4bc938cf2fab994e50c508cf92728615e53829c8323aa597a11e27266457d0916b5b456ca6b6e5f9590ad870a7a5f88f2b252c2fcac94b49c384b997f15623d8f18f53c1dda30a88ee424aa94b5b57705f2b61f4b707d20c49d870af0af28420c2d58f022caf29ab190f24ead887b46978176848d2a5857ab22ee2124e55b10915ebf98b2b24440d2458bb15510a4891d14f425732fca710925ea183e98eae8aa97f28665408e5fcbf146cf95b15953c51d871632dc638a3a7a057aee9eabe1632aa5fa4e52d53)
(br 136
(k 8 17 0x872ec5593f0bb51c224b9055ad22b6aa93617a27e3d88911e5a85a96e31c9385aace1064cc26c5d4146a593326c93ace1125c85199e2bcb529c1554fc9389f94e5a89392f58c1953304cc4193623c678bb2d41064745bc7b2d4a317aa5a9e0832d43a84196e29c5585aa4e2bca1171043946b39871161a328c628b112a3464e8b730e22d4f0a756c62cb595b1568480be5188323c558398848b928c172b3956284a758c266b3b2629e2dc2e4a75cd0f13f1761123a82b2aaa7e272af8b3a4e24e5fca4a962962c420d3f2e55321e13f0bb64c93aaa13a87859d5521ed2887ad227ebe88317c12610644844a122854f13a14443c5f14b54c2e5275cc4744d84d97b5d4708b907b2bc57d3f4ccbf)
(br 142
(k 7 13 0xae8286af8bd2ac9fa9653cac89d85c9462bca499f2b25cca18b1029d4f4ec14e5189d04a225490a72f4544498bd50d4b2d429cb68a7abe2962be0692257d1944e857c892d54913f14b24d5514714b286a493360429c5253f17d0a2a18afa8e578624ba825893264a4aaa09916a49abe5e97e2961320ab59cb91556e4bc9432725e95934a5f50f)
(k 8 19 0x48859c59c458b550c31ac62ec244439460dcbb828d6317c14e41ae65e8a483484e82f89d212385730bb224930a2176b497e16e10922426c29c328a987a5fae64995617e2442da194bb089245492142244988527e5a84f5552ce0932aa5f82f93631251ca994d52c709120e6156b98448b526c750518e16645128428c45a1e14e1261220964588755424ca115518c24d332fc5d8a390f27e54c5b93529659c2244d50f0ea5f95614e2fc2896a5e80da146564b9863091175935545542e85f0a25a49cac62e6a9857d734cc5a97e17e5095e938849712f62dd3b))))
(k 6 13 0xb995717aae93f0a48535492ec892721395246d055ae62f45da469389ea661764fc4f523444246ab8b12ce4ec9999e43c51c9989d99e444535391475251d)))))
(br 143
(br 93
(br 145
(br 132
(k 7 15 0x8b8979515949894d11709112a4bd912bca585794b2624bc5e93b314ac81795148d6843297d2aa5442fd3104897e9c8c50ab29a314aa9512764e4c957412a5897729e444b095529a4dc988a295ea984dc19449a5e5589b92f2545f55912f46451853a962b2878b1853a56534bf0a70e254c2e43289d534ca93b3251d)
(k 8 17 0x1a8ab8648952f21bc9c8bf575112b25784c4ab54c2dc3ba1e4d412214d5e428a5fa72262acaba2742a5354dca584e84e88619c3482dc3595618c3b95e464951b50b76452b03b8c70b64a85fa32194378b51cc26a4e8a317e2bc3987b29d1d027a4e448b223595613d1c49b8952fd17015698aba3393d0538ce4ecbda2230e8c833a6a0ae94e8e8cf9632769595709786f264a3a3223a3b9375441734c5470ee44553026858a3217ea89611514d5450ce0ce9e8b193b445170b114e4e42c51707b12b4c49a88527a4e4bf13b44411e5587722e4a8be8ab1925ec9793d464af2e46449e888a5e564e1))
(br 149
(k 7 16 0x4453b0b3424d094516e3d81552c6ad90917aa493d4447091247411a8c8b50a3859a8a8c91126a0f6a5ab62322cc6d0a5ab6448c945c2c62cca597253c2e47b24e0ca2c628c1cc764a31ec5ad43464449611c23264bd490a72cd1d14b05a9025c8e14e49e93553416e5242e48c88ca8e524ab14752d1d21217d54cd69750ceaa6a59194440a361c5396a2a658d4b2120de8c858c21c6f18cbf0aa91958cab2e62cd2f08e92f4653b11143d31)
(br 153
(k 7 15 0x87972474599371c213b45c8891d0871722329388ca3a26ccf15421c2ea664a89192d45517e385311315340e615643a3a11a33ca993525e45c2fc631665c89b0bf2224bce119c2628e8bf0ab44423a4389b0a2be82cc67a221ec9b95323a23a4488ca925a8938e12344751711d3249d11d0ab07333d1908f17e9b8a6919324af)
(k 8 17 0x8d055a624bc1ccb909ca924bccf2e617cc889796613533c710b12a69ba3a10e8793d02a89d55c4989796625e1c8abaa625e5ea2219e17222e26ccf0f64451911211a1f44883f97233c4388f05354c4981463d8fa2f42122f9222bc23cb914329d3711d0af59c52cb399e5eca185351d25ea49af2b607d17223c438af1aca1a2e27298a3209e18c6797b05f54d0f2ac4448792712626cb30888a58150564e56321e22ea884111162cb914b26e4648b93649c2966d563272524464c88b919114e5246789352c2625caeaa89671628e81f49b8a7474ac8a590f2b24885991726c9d2d414c9a8474544a752c5788ea6e2ce8c9095344dd4303ba2223a2c444a9a4bc8793d17c0a32928c9530af45d4d2b24446d3253b))))
(br 145
(br 112
(k 6 12 0x12b191054c959562f82fb1653d2f0b18bf4d5834744f4678bf4fc27ea39312724d4a89262565644acbf11d2c509)
(br 89
(k 8 16 0xea2a450aba54c555190ab0b1146bf8578274b12ac5153b25e9b82c44e4a35fc731350f64eca709752d1d07545c5fc55c45d5b1464f44f57f12f29caf4ac5fd0f1370762c45589c92b13b4749d0970f22686389312e214710b1146bf88d15b08b93a11756c5592e5889fab221e2ae1dd1d1c4306388ab2fc730ac92e1265f95e0bb92e3994e848558b108928c5a88d08e90f12c18ca30ce0bb9562dd0f2324d48b93f0d99311cc42831a9e4ed2b0bd0631e4388890ee06d1e44d474b115e4b88e94b27e04b18d2b21e2d42d4258f611a5594e1332345588f0732144c8af33cb9)
(br 81
(br 132
(k 8 17 0xc71470bf0bf07329d8f1568e89b98e232bd86b0cf56c4b2a645c1125b8c702c462b6a4b8978bd56c17255b4e12ecb85fa2e1172e453afe16229c2b87d15e2ac8bb2211e6389632a4aa5610a18a5e82fc792741a48d1522e45902f95e2fc2ac8f07725c2b6548c524c23c5f93a13f24c4b88f29c4dc8d07912b22e4288f14e194b932463c3141026494ec18648761562f4950892e44fd3701f51729aa294b2765455b0c50ca9880d68eaf229a648a6a62978628952b618a8e9552a6ac83d83d87626e2586b15b4ac5c8a72fc91)
(k 8 18 0x2fc0f25e84884b85b5fc3d87717c2c44d07d06787a4a96e16e6388c8d21560892ac911454ec4e9a94dc2f42ac5a8b71621dc5f18e3989b92b12b244bf0c516e2fca74741928c9372ba07d2ac60d3b17e5aca182d57b1ad1d0ab54c15ca3a561914ec2723e9564ac565190b5ab25393d5fc0790f49589d0ee1565f8a74749506496b0f69ba2e57864853a722649a9511225641dcac92f14e8c90f56c25c2c644879272648bd06501f92e3c8a70ac93b07925e5151122418c8f13264a3a11e25c3d0b20bf03c92a2b86b5443093124409eaa24c4378bf2dc544974ac2dc2dca72a63ba1e0f24fc4e4188648aa27e4ac9e8f28886495e28a03c92e2243b8995543ea3a2569caa215e989620ae0408995449f8aa91e4ba561f49b84296e1dc1922563683d0ee4c8a911e214a7464244a289589d91228a889923128c85945cb9))
(br 132
(k 8 17 0x17a4480ca489122a41c4af19231c244b917c4ac1929fab24e88f09103592e254379722a46489d16ea584785ecaf22e3599e09707512e0ea4644b8bd1cc5f25417c3e8f632412a1923e95e4e85c89d1e44fc639372a625c9307912a0d28e86d1262a48919111717b13c16c970f4308ac8971e4b1812d8b52c4983c84b2a48f2c418e21e15c3389d2547309612a57864a2e0461d8b70931622746391716e9b8449725f83a82f92a05892a1c4498e66385891e0ca4484a91a1125c8278978c61cc9f831a565644a922274a7)
(br 92
(k 7 20 0x2f817a4ac9705e1f47916a2a43389902a8972c48f18c3d8254af0f210f13917a8e9771174ec790fa4fc971520fa25c3d9321188d08f0d648845c4a92e4bc0c6189221744f53f1622720ac8b93f27a16c2722f8c604b18d1104b8963244305b17a478f2122b191211d2bc3384b2fc12c132a389722e4643d8792c417c910a98be45c4489704743f17c9133c0ca4897e398358448974ac544b127e2fca7)
(k 8 17 0x272564548990bf8e22d417c4e92f17e9b84e92a0be6382f8230e229c1922dcb19776445dc4ab464dd2f04b52c1122597e4886394b12a9d81623c8be16a388a706d13a31cbf1cd1d22e18e256588bf4643244e83a9522aa4a85ecbf93751c64a3227a05f11e3aa2e3245ecabafe4d53911156c4888ca5613a08896e498ac8aca72678bf2562568c92a23c0ea4a99126e4644e48f25654c2fa4a9a908f26e07a4a95317d111532fcb115728e4dc2a475051d594fd1935238a3a0634749e917054cbd05f33c244b74748b93d2544653709526e5f95b54451c6487b2562443224b9472c24f49b864aa219251c95a3258888ab29d8ac832a722fa55418c35a5e2fc95a3a12a9e9194c4af))))))
(br 161
(k 6 14 0x8c93f2c2544a294b27aa684ea2e2964490f26a06f45c26e2964acb92928b829d192964dc1bc752ad1d11710222e97a124d412f162a893d26a5149ca2e9d90f2cc46493)
(br 149
(k 8 21 0x17ea688893921e17297935232028d1945ca48e12ba4f49aac60c893a368544a32251d5341e42dd5b25c44484864a9643d5315724e04b56c5c85f9732762d48910f274a311d07e4244eaa69885a88929c11a8b85556b222989834ccab070888ab642417e58a622125382ae9897d2662dd1d1462124cd5b15717d4e5114641329a85ba768784c50f1c245ca691d04c51124e384a6aaa2aa8e90f2fc892ac7313317ec98016251c755cd192663988c9472d6518464a3324a5a3a5582fc519630b93242629d8519634749ca32142a59561465b93304c5192924f45f9471cc518c95ad114fc23a70911033a3a2dc2dd4b1312ac1563854b17256d094bc1425b84c54b2acad90954c4753b0594b1a968491d11d64d1708894b1314bd5b12f22e4ec3891d08f0970972f5551321ec4287d2e4b1025ab64ec9f94d04b474889275242e48492f29c2e42c44d8752929791723a5b85f89b0fa62a321354ec4490943cb3)
(br 89
(k 8 23 0x12f0cf1391374f4751392fd1129a4d41e4a88d585ca5e1c54b12f2624d44f05e8935fc269a313929a54d3717258867a920fe2d4bf4740f25493d142264588b21360ce0ab4ec0f2ba8a70ab58c5896e21e6792f26e52cb90ea2624ec9d27e8888c93b2bc53c5caaa5340b707f4ed7708d33d0f17e2bd3513b2728b8989c21370b595322e25cc1a6e5549b2a23c8731373842a4879392961194e4be9551c29b9622bc45cbd93b296134879464bc07916c2693f132224ab09704d2ac4d96e2c28b81195dc9d9564b8992f416a4789933c5797216e1365597e0ab25ca747533)
(k 8 20 0x3196e1624b84444c51d21e5baa62744789981e48891242454c2c51d5343b96e4fc9b059c6326214cbd8772b65b8d61522542188d13227418c9705b8f254c468992c609518c9127e4244e89b9524d89986710a43cb90632d425c5a93307912e2d4b714c3599e07928409a3c9524fc4e82f93713654c5b8a4a3a5a854a1216e284bd0a9a125885b84aa122f4468a113a26c9f89f96a9d9261262fc1722548893d13a2d4cf10e0752fc8e9264b825ccf1724d8e611113a4f5472661fca692f12229a2ce9996312613c534535332c62fc97aa62a69889892f03d2c4b3af607a12e9783c9222745a825d352c4cf47425c13b33c9711242488aa64e45bd311350a38d667ac62224c55b43cab))))))
(br 135
(br 149
(k 8 19 0x123011a25cb34ec444a34f45e82ad3b02aa9897a1e4b315653c25c13e4ba4629c4589a8c18a73129185d2ac57cc94ed510919124c5111114ccb12e44f49d0b326a5a45ad3149c2764898a16517a51851a220970638bd5bcc19562744589d9460972cc85544b1015691aa245c1bcb30c9444b156c2cc55848c3493118a2ccad96221c97a76444a742427a88898ab603155c48c2869882ba4645d3b2e4b28bd5442148882c4b948c5996517a4582245988b5d5270870c711145c9d93d10a4d459a4e4e82c52324e21c545172a64bc2f2644b6a8a4649c897ab6b2891ae612f22460d2318a2cd3b12714e4dc8b8b318a272bc96f26a2b691a2284976151224e1)
(k 8 19 0x9703ba720aaa3a51c999372b64baee1434d5692c45a4bb0399434ec50c8526613356c4ed55444cf24e067a22708b993b0bb50d2f27a47413a8e84ea229985a469142b184ccb92cc8489785ba6633c4cc5d429d2f27a4cd3b2ec475570a32844bd27045976889090a897a4456307d10a2f4474222999729d9412cc2a250c4ec5a9694f4b913b09c97a519572445450914333c4249793d17e15652cada7655cbb0998fa1512c42c53317655c2f49d95733cb914259a46ae84bc88ad22ae549590564b52865da761732cc518ab2fe50d2302d4b92869da7a9a819e339725444e92710a284b594128e24443ace9885f89785893d0b158d1110a544a39725945081665da5e0bb19e5ca2e27a98a76033cbd2862ac5fae259c2742e56709b9662e4ab44443a668e8988b342519))
(br 139
(br 149
(br 93
(k 8 17 0x5a49b99213b544b902e55b2668886749c9c82d53b05fab6938bd2cc2fc9e9272bc56c1bcb31b449c9d88115e15b06b49cbca323694704ea7a44a9a05595e0732bc5997ea28f604793d0ca57aa24e451815e5c97e2545198308d4d4a093906f2765953d17aa282bc7b1125049129691811a2fc6f4644f88c85f8598e6ad8ba95654c56d931ec58c2ac4198359458cbf28e17e3999f04795e254a58a311a2f58f2221629da4615e6484294922210a2fa2cd49246234b39392fc894241565e9792de51c4649d8d2684a484ccab2bd1d)
(k 8 15 0x64a7a1ecaf17e0d65e8a103c8d62b62fd530732b6a68ad88f28c645631454cc1364b84a29aa19622a24cc09d49c9b1229e8b923a4483255127228e52c13b17d912bc2de9d9412229e814619d912bc2bc7b0e614514657a7a4786497e588a88519724488348c33e2129b8b111e4ec9e95e52c594a2ac6628a48c52320a495ea8828c973153b29618ab189e8814cc444514578ada7a4e827c9b3152708515b2462fcc517a17e56c9195e8483149b95e524448b108c9629da3a0888ae1bcad87b2f49e8852e4b3))
(k 8 15 0x204b31721364dc5c859a1218c8d0e626eb18ab1471020cf23436a6e2ad4313723a2ac7b19219e0a32bc13aa48a89722ecad85594b2e627c9c8ea9d9660a309d4ecb358c1554e417a214b12e426d492b60b65784697659a4e09d1362ecaf0d22ce2f53b4753303a8ab49c9f8b923a5f89b89ba7a1332fc2fc2fcc093b2ec33ca31810be9ea6e0bb5f5435140ab2fcb984e9669e8cf1912ed271370c90b32acb109eab65fc50d372ec2ec2ec598972c44dcc92969d9721062c41464189d0952ecbf0ad976558644b133c56d4b42523))
(br 136
(k 8 14 0x9ca4655c1744b92b2cc5dc4f9554c427c0814dc4b966166248bd11a2a49d13f23a2745f92f1722ccadaea2ee5d4ae96d2c229e2751d2b22249e8f29985a452c9ea629596505c8895d49e92b11a9995b15b0834c4274a304e95b1bcb32669785f4a4a624dc979911755551d0ad933574574b6a7a27aa98bf48cbb0a590e4dca485a89d15b4f5310b32629d8274274792cc2cc8312e2dc59426c830794ccb905547523a598598c61ac438bb2a52f0c1a7a15d2a52f48c18320c9d84b9394cc499632dc474ab03393d4cc9d9372461263a93f2a44f89d254cf)
(k 8 20 0x2cc498bf1914eca28bd12b093b3a63c679814d4bb48ca4825ca3ac22c2458b52e25042e45989712a225510918f227c1c8b32624e8a3b1228e848919532a22f49896f12709555cb886713a2f29a953097112584a19312f5331574dc930a588b55cc89271912da5e8aba6e2e4bb0790b15cca38424a8926ab88909316a5d8d22da25e5d8ee1392dc2d42725ba662a25184b9566342ad2312f2aec198515116ea693714d15524c5a93151cb1055d5124e17a1f4b92c44cc95967134389372cd3b15526225ea8849966a482d94b1751dcb38ab8aa9235452f342091aba9da6e2464dd9714363425c9ab060634bc91af21514bd4917d292a384bc5b4cc4dc4dca58b31e43592310e4999e8e93d))))))
(br 140
(br 115
(br 105
(k 6 16 0x12310629c4d88725e09517a5085090e23e1124a9729588f85cb0659c081544a11321726293f2ae15147d1113a9584e8a72824744f8cf1764a823e5ca56254bd11d5642e499a1e59949)
(br 145
(k 7 20 0x5145d93128233c0952ecb313e22c5553f08b5eca380d60b2599162055b1914a42051f28e166c18948c54fd2b059a5645c579521551694acb31525e96205f13e589391e445c8e8b1847c7b4fc20d2911f2dd831412ec2ec9f8752c4a303d90623e50cb35644ac2751f28e4cc67a5e0418d68b84c8af2ec8e93928e1765c97e17e22c93)
(br 149
(k 8 20 0x4bca10a92d2534949720b1444c728e2ea4bcb70c518f18aa88a724e14208917529ca14bc3c84aa223144c80d62244a8bd0cea8a5e25e549728f9330a88952f44ecb92220e658c16cbd8b74ec1025b8a912a081544b95d412eba94e7344fc5ad4d6842548b89d152a289947c2f4b88408990fa539171162a4c515b55c12c45cb94cc17229c1bc2f98b6841bc4b0a72b6274810ad9725b9115445053305e94e6446387926627454aca13b544a29652665351f43c31c4a8bd17226498933282315272c4b31110b907d1125a5111114c4a39621624384a8832dcbb)
(k 7 17 0xc72c49895147c2d656c5acad8b933c162b38a92ec5f9661551ac5d96350c56d3711e0bb2c42ec4097228445ca904fd1d17e3d86b1764193947c474a88b18b1ab64ec2c4bb26e23c20cbf45ca388eab25e88e92605c96633c88a2e4c4ab4cc14916b60cb30734bc2fc931411722c4548a128c19e598bf2ac4bca494f11e4dc8f8bf2f498a669380ab0951ec2acb91761029d96623d3345d0f))))
(br 98
(br 139
(br 105
(br 132
(k 6 16 0x2cc2e40c21632652b272598cf1bc33c5d28e0972e5230a31a413633c510d21749198505125420912a884492350448cc905c9664ac9d93719e2822552319251cb1)
(br 142
(k 7 18 0x4d89c81bd7126c4390251c26e12e8f9022f52f12b03f92f5449c93610a598408c251c950a58b31bc18f5c54b10e4094726426452c52c5cca4ac65c8a1ad6a8b2217a254418289325185988160412aa89391461856108127e64832459a96a085997e15e26c0f4958812e4136c7afe133256a894317e256bf9295ac5ad3704d88b25627c813242e44b8cf51cb1)
(k 8 17 0x1391630961ec2f94619220c971634ac254bb14b12a1063d83d9624d8a48a19231362968fa8a08347cb905fa469589199261850c9f9864389187b17f14605ea22518a58a32840dc2f9624f4b90bf21d450a127c1422c464899a22a297326d950b18612e4448b110218688858b16166bb8c91363e833c52c254811425ca8ac0813ea184f94733c2fc7b2c606b4dc5ca462465d84a9674ac4f4b3514af0b29514e44441422f45f30c578bb47c2552b051d512bc2f98117a2ec26ccf4dc598b9847c9712a28451a7214c08118c519922f89f936136a193728e0632ccbb0b30ae21c5d9474ac2cd0f2e53b)))
(br 97
(br 92
(k 7 16 0x23a2cc4744751f13e28ead8c921e9d822cb358c0972cd3b19e56d4b0a148c51c51c610870b30598968e97724e4ec7912a27c8114b21e50841a462ec17c524973254305e92e1362e65089752c4a83b87b28c47c84a5e08b2dc1652154b20425d112cc544b097b48d2b)
(k 8 18 0x10a41a4650452cbd292a289182c8bb8caa964f5231434fc4e5491a42561647b29226d2712e0ba0b220c1648b09527d2305905920c7b0a598356cbf97a17e21c4c8832962fa4a92e362a4a8a5082dca3ab633c888b360425c52cb3a8a12e978338f217f654a28aa4085d8811f42866788114912a4bcb347427e041a965ea461064a8a20b325425859184c084aae28484d83a881033936a492e12e1dc9503ba463584d9420ea50c1e450a3e0ea9190f17c17c4448e92a59850c9f90228aad8a294b27a91895a2212a474b315b28ec08918a59475049fa1241952041a964b825c5d25249c9582052b69cbdab606756d3317b04ba3e9d95b26627d7705049717c5f840a56a68548288b20d641856cbf27a2f88148cc9))
(br 77
(k 6 15 0x2729d89ba3a2e425caf145444444bf17627cb34cc534c90a08b906f2645489d8b92c41e45c902444b302cc4caa2289111625184f9929584448923a418a1)
(k 8 17 0x2247d4ac083254a116220425ca90b08d22fc648b30b12bc07e1f5511922a4579065050913b16216227664909152204af0fa45a4615e15e59a4e0b11f44dc57a668e8212258774ac10a47c95b0650c60d0920c1b4c9064a8a4ecbb80f69b96b58c9d8be2bd61111296325910c94f43244ed2b2c49384ec4a92e12a25e87899a963c84747902f5335ac972c4146958958f22a423c4b95e15e0964b8ee2884b810a2592e95825d2b0f62a4791844ec958af1164fcb192744412b16eb184a95ea8895902444830851772f44ec5148352c52d111624f5232ccb9052cb92121128eac61b428d2710914515b2cab190920cb304197264c49d5b4cc0b0a964197515e29688ac65049e8448992fc93a460a3256919492b64bc2e4894ecbb08890611220c58d3b17ea68418f64cc87))))
(br 149
(br 143
(k 8 21 0xf62643188f2e49d8590ea25e1065b90917e5e80f65c94e4bca386f2a42e47d07d16e284588a731c2dcaf0af09726c0af61c970b12a2254a5820454896978de43c12c672e46384a8f649c1ed3b12f5242c426c1e4a3033a221069192f25c87972274b70b712e5396621c10ea381bd091925f967015b204830ca1bc874c459837a463252f1752dc9d9760259025c8af17a68c2bc4b92a5fc25c254254b921209b25c5796658d2f1631dc6f14917a2b84ba766988e8b8a5e0d28883b8439069883d84392e306a5a7e0ee2761749748c12e4c4408a10f64184b9111112845d49194d2ce4ed3f09728d4f13225e2a41891124625e508991dc950438bb21e5c89923c51448c992225f8264a114b2040831ecb94444a49d91d4c40b920c9715e172438bb4bc1e48897e2c2050972a88b1a22978979462b6264bf48cbd1232520732e45789d0972652f08e972164418810c21e49389925412cbf2ccc3)
(k 6 14 0x34c22421cd309da62849654bc4b88485e8a70bd424b72ca25e4ed1105d909544b293e514b313b0ee2f450a9a10e9382cd111574c49998615b2cc9894d50426253cb905996256c9892f4ec55c98a9a59529))
(k 7 16 0x1262844bc10654a22474c30da22420430d1133c534bb1110172a5a3a3c9021020b94e488a5e99869976598c752491815cb90919493243c88e8c94e4474948ea13241894a8633625d3330c4cc2c61869c8f69184ba762724d891a5219c59c5882dcc352c59d331a62fc2e441891986246b18cf1a652c2c53b1ec4cc4b8bf0cf34c4dc750ce4da3a59848c831112cc48cd305ca4630c30d4b0c334c25c53a768e8508b11643397a07d474c74fd1f)))
(br 83
(k 8 23 0x28c2fc4eca48d303da464f4678aaa5e41825c69a762dca48cf06d2ac3592f474879660c647420c9493d48ca91362b62ccbb2e4058a7e0835242dc55a3a6990f2cca389fa522a451cbb2e44aae20524979661468ea6626ca58a90ab2ecb912ab3a3e27c2761632ac55d2f0ab4ec5da5216e5184f8b5943222558a32c4445332e40a112c2465088d25e0964b91d21e0ce28c4496e598c905b8630e6918af28e16e979060da25c1552f0b3aa225cbd16a52c5f9561234ec28cb71234bca92e41462a45f94748c558b72ec2e4548a315e4385b82545d8c61462fcbd0ea1469d8b748c4389184285897a2fc438bb2e4ab4251f01b52912908109713223c630890b72464288f2965588347c5d96b2cc4a48726651cb905ba3e4a89f34c1764a8811564d857d111662229d8a1a8e93a56017ab1a460f65189b4240fa9194347493a3e24cc7)
(br 92
(br 139
(br 93
(k 8 20 0x58825ea8a8660c339091672b6b184d88f5a4890ad9465a47b1869d88317e17e5c451c38827d63306a8828d6318660c468952047b06f0a33241ecbf2c42761dd5116347c2158315128c2d46486f2c2ad8648378da589120f62aac1a229581b54d1624ec578ab11111f2043b8c326cd307b12958c9794b4cc5948f93b10909b1ac17d544a6a6e9da5e22223e9d82356b13b4446b286a585451111a9e8af13b0aa2bc33a660f627c4092a25e2144488b0ee444a583092a6984a8214d31bc8896259825497a6628e26640851c8d4dc87847956166888b14ec2bc9d8690b10da4ec1b52f06b1949b15609b4ec8e92a6999e10a32441858d2b28612a58c54a3ea5845aae2bc23e58c958952aaa59374444445784446b4ec93a7a15e1dc2bc8f1322541124a9561bc5996215628e4a884a3e5945782acb1055962a29811b4515112fd23)
(br 103
(k 7 12 0x23e28a48c2222bd33057a664aa7615e8e86b2cc2ce999290bd2962fa3ba8656c20d230a3a3a8f9861731865982ac4e4b34452324e9e84f91d1232ac8f8af2c409b20d1f2ee2cc20d3324650c87843c9526e30c578ab12e51c4da7630623e15147c6f059a765ba960b71752f474d3)
(br 88
(k 8 19 0x8f1021bc938d61461cc25627c8f48c4ad330af266a195635215c7707347c1e43d1474748785b825488a56264a193b43c2f40e64ec31a563389d87e1dc22295a1e4b842a4607a02b88b54415d1f4ac9390f09ca7610f2147b27e998ce50814524e378a5a469589ca222664450f19c8e9562ce2520fe99ad652c21e99a76276958424998e6474132a89334ec9727cb317e2b607228a958369564f5232665c4c902ad11142474b326c4ec2864cc8f93d05723e9d9662665f88f93630a0598668e96b2524e4b294731623ab1a9a18c9da561e9230a109ca3e51c970951fc4388b0950ee5785e9562224d85788f94b48c4d8a107725c23a35ad29580ec3d88f8dec783921e05763d2b03d88b2143b8999425b847c3b1391ec958ab1362e85082f5394cc5452b2524f56b0a5a564f447cbd13b23e9ba461333169c94521e889663389183b8a32968f8dba562ac1022a93614226c8b324d3)
(k 8 17 0x5984bcb3544518a2a2234c19c1922eea8a76102a588325c3693315607626c41826c419555449ca662ee339292cc3248493b156ad851433a2216352d51102325230d31450b356d0914548c34c1c425e95ac65982042fd5110a84a46418a5891a864cd811514ec1665e8951361c42545488f10e408ce166326958ab1060c1906518a8a9691a221512cc3897727e8e8698773248914514534c4bc48d4b2cea89292851f025c7717e1cc598a910630c34c284b3186358338f60b71664a848dc117e34cd694612a368254b32a4890890a95c45f8952ad1f184152918a89332b650c9d91249d3d))))
(br 149
(br 153
(k 4 9 0x5595b0ba9564445f8bb4c42a288a1e23e61947)
(br 143
(br 93
(k 5 10 0x1670c32541122049529a97855a7625e2a5470ab16228c4ca4609c92923ab38ee5989d91d28e2cd27)
(k 8 20 0x4bc4748f14225448c558a3a7614b48d8b29e0ab2f47325c2842cc3195651c918c911e3d8870952fc02da764292e5b83195e0b88ab0fa9790a444918a10632ce55ca384b93b2dc95067035a464b97a0918ab2f4970ab51c5b87d1e418c4b86f1dcd302f92e2ae07325c6f16e28418c8f2cc5784a8f621c810ab04092e49c5b9664d8c383c96e17a2d65b8810854bc4b1560962f4570544ab25d4724e1568787710e324a30444b72cc1bc69a5e23c25c1b45e88f34cc3a462465f85ea8e21c2ac25e12a399564288716a25c0652dcab10e518a389495212a5b8630da2045d42b96619c4a47712925c2a44b97a9189b0598c669906047479098a229f9092a42465e87305b28c972ac4d8bf0338971325452f03689192f554970aa1e43e9620b725ca32cc2dc588ee0518bd2cc972041b4104288990e2444bd0bd204d312c4a40da889665350f192448c3))
(k 6 10 0x13b1568889894d12f2f4b980d655a5e25e2ccbb069a5e5ba76a8847844966162ab8599760da5c511088ada514a914229a2c45ad452f4222988a330d29)))
(k 8 20 0xa587b0cf0cf1ac9713b53418c4c912698619560bb2229d867106176998a12a42229d84092f12e2dc53cb19069994d2861a60ce97976067a765da5215127669a3a07f4cc9d86b30cb30be8bf2a22843090604b33c1dcb134c2c46702ac8348c3094626c17a5884a8b1012cb148cac92e2d40ce4b8b72ac48d432968e8ac8b12964f4cf058d4b48ca189195656c22244ad641929016e1dd3b25c4c8cf1571ec4dc9b1568e88934cb306117a4f420cb330c64a7e8f89f)))
(br 139
(k 8 17 0x1472222ccbb0b11760a10b22ec9b2922646493a1b45ea6648c5141232ec7717a0bb51c4b91f254b1025cb12555102aaa20bb5a4a896225c418e2123515110f20de13a3b8a292a22ca109193a2c445992578598599624fc1765884e83e962598a6a82162388974ac5445fc51c9b15e25647c7712b5a4b107703793259976698a889727e64a3a1321125d89181152306f2465d971264224bd05107d12a2f4b887112e958792755108f8359472655134c0349124a8870992751f1842bca4a820772465d85d95e55c5e869a1e5882ad1f0a32bcc942425412e0aa59afa0b212a2665e8ea9190f0918592e2389322dc43c95a220fa284c927429a64a3a424c3)
(k 8 19 0x2ca97911266958848b584ba468e8af11d4bc4c451c4392a53ca282ccab8de319290f612a55825cb30ab0ab2ccb11928e88e884966284b709889710e978ee0b31625784196e112111254b1475234ac2844b81643a8ab10e4e88323a4a84c92b524275090fe18c3b8c930c48c52c9992b0934bc1bc5893f48c9909321c48c58a12039a46848b32242bd1113f0874ac978ada465097a28e48c2c61cc9f9492ac49891a862562c51d424438474ab26c25e91891a8e5c4a497628426c4bc5f47b424498a110e4fd3131d1f04cd1128e959292ee57c25650d1f23a324c325e48d27))))))
(br 143
(br 95
(br 99
(k 7 16 0x528919371268ea622468896250c4d8aa85acb345c8e92925e14d25210f2fa399569893f22e0f622e5d98a07b3147907b1765542fa2ec2ad2b2aa25a624ca4684824698a565089e851a465548e90911d524c90c508d0fa0e212698955264144628b1aaa58a1244412616a989621ec88852d312ec871423242624244389897658849a221425589893228ca4850949324a5022509554272938a8a3a42449d3d324b994d09922298936858e1)
(br 94
(br 112
(k 6 13 0xa383da5611248849844aaa29c15c752661669584a8894c44acb94444a498a1e21e1625ca6a1622922e5550f214e4b8589a62cc5aa3a1a62cd09)
(br 132
(br 70
(k 5 9 0x2924440ca558448654444a8af12e122444579a629cb9)
(br 210
(k 7 15 0x25e4e4912ca5c49589fa922ce8e8244b90913142445ca3a5342dd2914b16e535491e42c50f0b70448b1514a68a228a628c21611e41123ca925157d09b95e1a6588a5a9208512a9194d2924fc539721e85889f93716d52cb9044aba5852b10b525111491292922244a97253465)
(k 8 17 0x34d511ce28a2ee8ea4611d64d0b16b59c48d0f09118a12221e399125b82e48944410b6d491051c8326e59c9fa622cc67561224268268b212316630c3b09a42c14664469922264833141712449c89d52c449475257d032291a964fc2462729fb228592b31427e4888926e2c57d22212a1229c9290c25c42551110b12312918420aa2022a52558c312a2bc51922b6822485aa229e25cb727e5f561045c9734c319625c813f42c959222cd4b0b344456c859a6a48f20ab0f22644b85249934cb916624c1a615e8592229c1e4b331448c3150b09534c599621e8be8be83112a988790988894ac6112321688828c4289942c4483f956156264a72e465)))
(br 136
(k 8 18 0x1493143592905d0911266187510e0eaa29420d3186488a723a24e1226191d16e29cc50939423c86290e092578f609331430ca10fe254244ab0911e4538e215e2dc0d6318a728c468871860671863f8d31230911fc958c325c1a6ad8ae29c2853f2623d97224625c26656c958a894ea793f2e42e494a6214912e3f86b56430d270a707f42c98a3a172438af10c21629e5155b054c7f544a7a464fcb90c21223a89193a1861841864e84a8274a31a6508721d4914c4244c514425418c8583c85155534c34ca11ec989720a64384a8a124cb10a12cc24413a49c911232625c9592ac25c2dc8789302928458a626984cd2b0ab48c5aa3a2cc89)
(k 8 17 0x5782465789142c216488711263da624cc4a52b129272558b3026898825d31554a5895a46a89a60435442a823aa5a720f607b4c49942c369a61a64189c82653122e2848e9a64b8fe025a620ba48a1643c8908e84ad2342c2850f34c57a5211e0a2564b887f186488859420b720c93891a1e4cc112288654753107f10b2449888d0c22852915e558918559272a651c97a561564ad1d1171569483d82aabb8d64741f92e1391ec7709718c8b8ab1234a4a1a1658819c8529c0a154cb896726a87898a3a4ac4888783f9421e456c9f8879235353923a244142288958aa9062446115510a2545091d151244390a14a41fd0f4c50b28cb9))))
(br 89
(k 8 16 0x4a89c92947434c4ac4ad39059224a14442221eab21272562bc618894448e8f22522ad490528c34448ea2e028a625551d26448c1171455101f877144a50c249c4d98a24639c9fa6224c2ec98814ab193f31498a4627e398ab85bad60b752c2ad230f22352f0c545c2dcb18b2aaaa4a564484c862844a56252252918e20571c4d30891855121ea188e89784aa46958d321e2ec2aa5da2e58824c4eaa24c4c3424224252a98558955251d05da929c88e8ea12f2ed2b27e2928488487556ce1)
(br 74
(br 139
(k 7 19 0x246444858bb2e44ea8a162444af0d35c44e4699891392bd610b930c8e81555151114d474b95444442451d52434c07b15d2ad7722251ca6a46286ba92f1362462ed4b5442b652c5589d172a89860d31869186629619152d512aa8585883319154451cb8aaa95830d3f16234c9793714d1564dc61ac629295861a465b88592b59d09)
(br 154
(k 7 13 0x13910f0b148c888878d30f20620a23c8fe2aa9ea160f2ac97213226cad92b2461a44885d90f0a113269885a4610b14226c5655534cb126e5c8a88a9955091891144b92c44ea3a0fe88a62093a22aa93928634c222aa942a4853829d510f224c9c83c9728e8a8852926878a495563434c6127a0d343c4b8912c4e1)
(k 8 16 0xaa93915607724e57887176136a393213a8785582ac3389d4c4578919861a34fc4ea3a48a2223430c29e888a34c469942093855a4630d552449e9391e423a554912da0619224e8a718a22499a62a48698b88b99a68582ae8ea6291819d2343c48c5592718624e2c50b0e42184d0990abac62bcab1862b8518534d30864e50b2e23084c50b52410e9890f0578d34c52f2b648cbb05553f0ce448c1a461565d90f2e2889720b734c6190b28e055a165444b898ae24fd47306aa84e4a394923a858ab5ac2d655846a8e60d2301e491a72b5a1e15612221c5b8ab112aa8b593143c244c31622a291a22848999231231125588e96234c18d0b1231d4224a68b91e4e1)))
(k 7 14 0x27e5c884aaa325631421929188487518a57873048a46584a89491514741ec0c6b189ca46528af15d50c15548cb92c5090c294a5dd0b2ec14a2a291852a922929c98a2845c82929c92f23a4f54b1fc3a89582950b27a14a324509233154b4a4c30a8a6e4f49c86b2ae4acb98c327e28aad94b4440b94254d26a4a4888314b195e26a1645d87f2e5231114fc2843f90b30c5f45b935474d3)))))
(br 98
(br 100
(br 149
(k 7 13 0x6515b30c4489caaa29a91851962246524d31454f40ec21c9797642c5188584789a4bc30c7156c52d491090254fc56caf21613c918388f24189e8af07b21ca70a712e1e49e92f11152c5d94d14a4d84d89194e1c4b12a414b4e491a2e2c481)
(k 8 20 0x1264bc4184f44454b21c8584091d1e41e52f2e643cc303196253885a460a4986136292444c328eaa94d0754a4b985150948c48d1d16b4dd3f25e12327221648cb995b444948a4a3a9f90f26e9d8b08f25189fa6614a5d85184089c84882f9421c4419526192e4dc1061724da72698891392ec30c5d94a14642461a461860a330c99861a462eca9112368a584f53f14a8585d93627a12e9780ba4e52f2e25294d05d2729da9661827642d4b27a61ae617f4ec5c8bb15e0e29e84b13d30c4248348c10918c4da769b84e40ed772964b93f0b612e4d89fa160b114650c8592e4a48905b27a534a5a462ecd31dd1711712912312722e519528588596e4cc52c11c52d092c28b81dd172b69188eab2246a89861862ee56ca952429410e52a2e292a689ea465d83c89194633a589a620553))
(br 132
(br 105
(k 8 20 0xaa8aa8de18c44414abb8f251ca595503baaa1623c8bb48c48ccf45c28c6514b5f42542554b5240c2518a4932246988710a5895a46294994bc28d112b20990b63787b25410a9784794625c1e47712a44854d2325e44494833a722aabe90f08baaa9588e895a723c8289554c4b12cc01bc911444c9464bd9103b97307715b12a17c971065183b99e0de0bc3f972296a49221844ac991120c2524b31e41951103b96d23a2cc7907a58888a6204ac9722e288ad8652149b9470379224189ba1e1220a8752725188902c69893748ca38a24449c8932c42ee33c919462e4598611122c4795f4bd)
(br 135
(k 7 14 0x9da623322f4b10a798e04a8b92aa51a62baa4630c4c4bb0858bd28c5d89d9662224aaa60c716c112584a342d83042d312f4a18a99472f62a5231535c54b0be96628c48cb710e30c5c4638bd42c9d9290c295b2e2aab0612306f42c61946328be9552a650c9d90b2ea3ca561452568594714525663842c94aba54d4b19e2cd67)
(k 8 16 0x9505b8ea0734ed1d2c412d2f04b276a59662443d8598398ea2e45485c97a0ea8b858a7e0792f42985f27e2a24a8a9b2229c2e69f8772a614d5513b0be8b85492f1949128c56c328598a35543c852c8f152a38aa8954e417a48ab20e22ba5c9590bd6451d0264bd12b1d4a991d1dc59a5e618ba8aa931222a984ca8e22e52d830b75642a631c1952b13d2f0990612a21fcad92f0a24a4b311717a4884892642c790619722e813f184528ca1e48b92e0f215c528c70bc2c2178a92b616e1cc5485f25c52825cbd22e488a22622e4308379223e845cb90952445e8a9444a320d23)))
(br 136
(k 8 19 0x23a09c865154bd15255430caf13a1892e430c0774acb928c914fc05ba56518a727e5e86195227e4994231c4fc61814648a761463d875285170254af1465482597259a462ec0c30af2e42bcb30b1a2e548a12541224a4bd14212e8b85796631c10c8b9525185485d8a92e453d594bd2310e4189582562a97a2cc186958189662ed510ce59cb90589662485e9291643485985e92a4482449d4e4176618a317a5484398e8784e5170b314a0a52cca30a34bc448aa9022c4b9026cb1296409420b328d490b31172c4618a14ac614194a324424c2841d53923a0770f4664a8891214584511425c80a4a14a4a30e20ba408890a58ee14c388891260a4598a12c4bd34c05d4bcb303d2c4638870872ece7)
(br 148
(k 7 16 0x16642c1ce3b8f20f248cc71230f45b52b10b21e508698af13b48c5997a18645c2850f0a10c894a21d0f23a3c88b90f6944ed370b339ca90bd29604c4a12f52b1a6878b58a94fc4d8bb1ce4dca4830cbd0d34dc87a3a26e39c4ec4c523256879660c89a64f54b0d328427a919862467393745cb9)
(k 8 17 0x6381549748c474b301ea721995551d0d21442f48912b43cd31ce18e5084b91d0a98a3a7e47453d4b34c2ea85a765e828cd32cc12b5f4d34bc5485e84a8c897a8e8a6952216cc8a58644d315220d1d1424f55348c12a34c6649e8bd48c58d4b4ac548a6ace51c8ea1e14628e48c1666993747473a7e4bc8793d04c52f16260d231a62cc9d8e72969588e93b59c1861ed4512b16252d3b21626c5d815e2ed450f29190647448c2aa9dace4ac58c6193b1760ee4d8b30951064aca28bb16640a960ee07ab092b09da8aaa9622da2245d89b256684294cf4bc48d3d34d174e417a698aa87948cb38e721616d1e55d564b905083788ea62aa88e8f226223a379590cf1e42550b52c52d3d34d49)))))
(br 100
(k 1 0 0x0)
(br 92
(br 139
(k 5 11 0x48848c589661fd1123a27a12aa897d14b59cbb058976848589362662eca69432125593b)
(k 8 22 0x2cc5d4449711754c43f939067ac648c3c975175256219522c4554548b506207f25e3389719e10c5457525412e52cb09492dc5d92b14e6989787f1e41363f8bb07925c44962599c24fc13418ca91351fc4483394e0a94e53f0b1a925449d9760ab56c9fa5613d4ad231231dc48ca318634c19e1fd4b05b8e719c9c8338fe33c2a63f87a164950aa8f252448c44aa20fe699630a912e34d2b15e9782787384f4aca71390ab4ad3d146256224698d63064a4b10709ce1ec6994926e48c5a92919e5d966888548276a792b2c29a9c222227a9a9532cc94a1e27e10e95a1612325e4e4b34244ac11a3d8a912f2161124a95911d2c49f95609712a29c4bcab474b70b734ce1012a449c24c458a3a2145787f256598a311d10f34c43cab1669c8598ab272848558890ab14e1e4859520f22ac5393f0d64b8d308e92e59a2230cbd))
(br 112
(br 89
(k 8 20 0x142b0a2229e9a9550b74f415213a2a2449454c41bca14bc2a98314911d4c57527e1ce24d4b2ce22227244531152da98913c554419395642d4549392a613a2242eca916a2f44c4a10a90f24a4a2850a7297a2227aac84b8a90e2204508b75245d1550bca6a2f2989892ce8e834c22585475491311d49f82f51d1a622254a5605096e548794f415241ab227e0b2475490794ac9ea724a82dc8e89d8958d326ea98ab246aa8bd27e4a8176a4b3e279614240a94c4212aaa562124e43d1095b4b0879474b1)
(k 8 19 0x5244e42ac418d34acac85492b1a6a490f2124a9530a21e426a9992310624c13a19c3ca22222959232a4699420ab0a92922ceb18b3ac224695a2243ca12aa09315121241a920f6549230754fc52c5492f162958419490932248529cbd0b08919425e842d3f24c21e5e9231112a63d85ea565b87d1a62acb504b96e4c416e98a562c46994d27e4d81111e4b70a929c2a50f1029a88916a1629f99e13a032a1651d63326175224bbaa64cc8493656c498cf2461332e648cb39125e8918e20e29a85e91e1f4bb))
(k 8 21 0x9d8598a90bd13f12a56cbd96654c8ba12918639425444ac8ea5204e8b11020f22542d95214e44a5633c2c64ad7552cb34442222453f0a31425e84aa563d8274ad92f424359110a94ac830519521ac930a926c4a41632a4918a74ac518b12b209b2a4ac966889431314ec9c80ca2349508931d3b04ca7627658891a2e5989da8629d092ec222162988a70a92542c4549762f52b0a74244ad432ac2f45d44695919e888a14cc09ea564d5392b28885197a22294891091254d3))))))
(br 98
(k 7 15 0x5997224e88a6626c2722c4a693d28a4eca0858a628791d4ac948598a902c4851525c85052b2ec5fa224ed170b112f08b2c42cc6b0b32fd11045cb34450f09115254c5f8a14c44ad1d13f24d2302950f132598bd08727cd3)
(br 95
(br 99
(k 1 0 0x0)
(br 139
(k 5 9 0x26617f48d292861411794d49b8952865d8aaaca8491d)
(br 94
(k 8 23 0x29e94851849a661311d429c674a448d2b51c22448c4a84b2e425404c4710f2459725589112e254b10ea0b12ac8951c22c3aa4e2624985c844a82444b085ca629985885c912112a489314949d294740258a1262a390e58825453a6228e449532ac29cb713125249a1e13143c21c2e8a386329cb3834d2912d2b1262625252713128e918989472a619f51d2b0b912c4c5491290f249a3a0895544ad4923a0c2988989614a41ac8797288a1639c2161a44b94e4d47390f17284937)
(k 8 20 0x1114c41265da464a42e698a4e166a489881574c4952c45d9392665853511228ea48b92528e8998b34fc48c2c42c52329250c70966738162939232549488921e2e498a124dc85885843ca12462dca7053a3a2dc4390b212a38508a71ac4441ad23234216a49221354453d18f2643089888711126653844853a224cc2d89190b214268a48aea3849d0b28447434d3321248d570284889221e50b4f44c485853a123092a12a14622d111d41470a39321a44492a4293355c475092524f41424bd5127a3b90b2ca588589660132449294748b21224e85a9248c9e8a50588ab97229d1d14942c9390f4c42cc772ed2b))))
(br 92
(br 149
(k 8 21 0x22c4a8214215474bca589552451c2c5314ec2629da5225e599330a312a4bc10e25489146a38a89350b4a62a389d9660f2949625e8574624079085b95748926a5b52912f0a72ccbb14b0a94a53112a25235a2214d51d2713112f4ec2242ad3b03da6a5e86d06d27c528952c4888889762625cd3343c4bc2c5472ae444948429769180aa8b8b10b326658d3516e51c9fa5249c9c8a71a614e4ed0f12948c4cc52c27a8b92f0f2598a12ce2ad5b28e6144b88ba460b32a2285172469485d89b14a11754421ea88ce2aa1892902b0c63c8bb2ccb11332529f89e9a6889ce0bb2a4ab837087222b394708314622c91931322146408a51672a4a708b14a48c570872ce4a8444b4853a7255c594a3a8a14e9493b22c21c9508714e5ea5e85909)
(br 152
(k 7 16 0x6649494712a08b2a49f0511249ca920948cf16cb328e4cd1d058aa60ca5397a1292f52324e08b4745248e97a49c9c97142c53c184a8a8e2a2bc85ea462ec9395b2529a8296544652b2584518b12529a89a8a62250f12921610e4e4a716249d3f)
(br 155
(k 7 17 0x1462549780f28e91228ca88a72b65e89491d2ba2c428c5897a59826c26a2259428ea4a522c4b0a6a2521624bc5197a17a8e96143c4d488a462529f84d428d3f444698bd39c1669495b2464fc73a4e25e2f509055a224ed17)
(k 8 19 0x29e9794713e6784f97a0cf1120ce9fa5e9984bc8d0f225e1e4cf09f2c65395b15d4e5291592964bd53059a5e5d8b994f0a896a21c3c859af225416569d2f52ccf12f4fc9d9614d455442848d4f099893933554b15842c48903d4a4bd09799e48c44a2214f33c28e5e9512c45d95754c0a89669799e25e1674d4cf51c2dd2914749d4947425e949270cf24e4a45da3a1c24a4a9a462a614b48ca89471a69a93f25e59d090a723a25e474a88910f2949091a6a49ce0255512765bc99aaa14e939234d44e488ab626a33ca92521a916216ea7af2554698a724630c3f8cf11d2ccbd43c4bc43cbd24e0a3a765e9272668e88ea7214e9fa162522464449493356d1704e52339c9a92f2524fc4e50b097135216a49391ce43c93851d5119e4d48594b2b2918a51332a2a68b327e27e9490947448c948ab13659c9791d45c64a8608b88ba1e4e4b89664fc549354444d86a5232ec4d4d327650ca49271114a53d))))
(br 100
(k 1 0 0x0)
(br 89
(br 132
(k 7 28 0x39c98839d4f24ea993b0e74d4b392f09894f28660cac94b18e25cab93f2ba918c31a61ac9d8792c24bc3890f4a42ba26aa18952ce5da2e24e34c306a782ea5d9ce2b69390f3064fcb12b245c2144e93511a2b64c931152aa8575312a65b4b293f4bcb08aa89aa9e4e54b0831e5230e2678aa93154433c739175249b92b)
(br 112
(k 8 17 0x12313b2a62729f95112316e9e8bd25448c9b9764d42d42dc548432545d9654ac27a678f22c262425cae8792760ab1752b0a14c53d4a416a9189583094e5b8e713e2ec2040a244a624a49d28c19ea485b83c99e54c2753326a9c889026c7533ca496513d2dc12a67aa22341f4b517aaa81f95d0a74c52b053a622baa48974a41123b856d314dc5385393e13a5197697807f126a5a525d45755126a28d310890894a49b8cf5243c853c5454b2a66785baf24ac918d317a4dc951511322a4889610fa4e49493726222457d2b2a699a3a15d4a527)
(k 7 20 0x9aa524cc9e82c52b2ecaa89aa864ec2b6958bb2c225688828494a221144a96912b2aa2bca94f49a88148c1769193227eac89581234a4b14ac998cf01364aa2250cb12ecaa88345c9aa8209d445490a912b53d310548a48752662244e881142ad87913e8884499e2649e888a529389e8d31769c81a63ca7a15348c9a8ad8b717a17c17cbb4ac564bc85e932275330f2588589521524cd3943c4c51d)))
(br 83
(br 99
(k 1 0 0x0)
(br 133
(k 6 13 0x4fc27e5aa562942947d0a4952448ab12a087224474c284bc8920c25ea3ae61125da92262112a4ac226648c84a7e29a2929f9232629583084914b4c4184590872a5552f4038a56225312c212b4a4a12125e93927a588cf)
(k 8 23 0x19c29426c3d8920e45483f8d64f84ec4cc1a44aa7a9594712b4bc2a45f4c426254ad212a5296e12a5582c88b2aa234448a92ec1524a83e96a4a4cf02744c4a92252b1312542664a99e25c5aa3a08892a284ab83997695a4612a4acb112b020a3a112164950f6a4844a824d45088ea52222b082551148c574296a3a3a1115d53314748c1dd5b0895444a5354c4bd1230bd16aa4a4e0b72544c4770948ca2c4a105ea5233d5d131224b396d0588a88ab17c3d8a8a9613a99a6216252a5609f16e50ac28784f84cc9f2b2175310989552565cc4d93e9784bd332465e85e94606751c3a9592553f12b15b09584f92a34a5051d1465e8a50952dc3885b8faa3a924a467a1215125617a99929384678af1354244d50f14221e588528951231225d8518bb2a4b38af16233d111112129f89994727a4bc948cf524e7)))
(k 8 25 0x4a451c3c9730924e85193913a07b2464996e5489f93d4ac2f4770a920428c8b099a624fc5293e5084a4931f406b27d2b06b14b25643853d474bcbd12b4f44d91233c09d22c116979522348919e4d422c7d2ec2644cca91462dc4acb116a8e84f89597622c918b117a4781311529e96e20c4f93a122678890934745892a49c12aa8849849a6a2629584f89597a56cb14a42f56d12b4cd0f095a222a45585092309b1764a96e0734acb118e26a5e8162a3a2256ca18cf27a1634acad89314650c9b11e48c50a4e1730a9444bb27223c498a31a650d0f39c112246488cf13623c63a22252548559428b84ac8e8b729a4d45593f52422e15112756d3b26a4d94f2224c4918a391720cbb11e4a4e721e8484f42565494d2ce1672a467524408772ec3e8a484aca49562924aca31115844454b12959cbd12b4f4a11492541311d49e8932844485e9569f8cf12b12b21e4a4bd2c50b)))))))))))))))
(br 115
(br 132
(br 105
(br 109
(br 133
(k 7 14 0xdaae94d1322f417a47c518992548f18e12e254c909309108514f1b44088d23caf11f28c2664d46d29cb906d0b906b28ead931232272899291134ccbb95e2feb382488f03c93236856c6f25c2789a95726211e9495eb78535450731b4bb91347cb3)
(br 137
(k 8 18 0xbd1295349a85ea324d9332ee04f23e4e44ccbd2baa695631c648515292660d626c478f61f42f8952bc2e4b70c08999575bc6d0fa2dcae9390be53811a9da8a2bc3689ca6a29211ab38bd16f1b457a6628e51451d4d4a44cc9d9493025749caae5981720735ec954a46d0fa614b888d292464ae899a76b485751f0af0b91320b64796611e4494f55cc680ea369722356909b2ba3f88b04686d2e44c84a95e5384681ec5d5741bcaf2442649f0b929a1f44696e23e05c8deab8aea3e4d94f14329e272524a097d55caf1161225b97a16655c59d6932523)
(br 143
(k 8 20 0x17a2ec13653c929125cab60574b8956a68a68448ee2f49c88f28c156448a21122f97227c5bcb71921325da7604d97a9c93319231c5d8b71ec54cb994314b2da5349dab69484d8518a08da2f415d2c292af65344eca0b3ea583b8d894d26d392e4998bb13e2dd2306394b266558b71762044c8c94c403f96e4cc5f25436835a36a9a246ae972324a70b9042a66075264a31f424a6353b272468a09470a34ecbd0bda762825d498b3e146a589da663682547910a12a998be25228cc683d2724d89d89d8da39803727c7d0751cc991022e4282534b90398ea4c8da06d1d44a8730d62ec8d514b3)
(k 8 20 0x1430172ad983326bfaae4d81fc4c91908d0bd26d5b0e21363e81d4b32557f14713910a2ae308bb56daf2bc51d7715d286298238d617c51c2b2a395e17c5253b1475dc8f0adaae28e32456c2d966bf8b70a615351ca591e62ccbade11e1fc7714e0b7112538991350a754cb92922ec5ea9e15d29ca683597a26464847830a4d54d2ba5394306128c6d09a11e468a797a08d29cb70a71dcb917656c2764cca185716e132c58a7096266b1ade08f1b41b93325c5181025e86d26428c7d0c9234684c392a1471b41aca389a11e234bd2e4af04095d28e1acaf0e658c266102479472bcb1ade157266b7a76d784783589717651c4795e1d4bb93b67c14e0de578732645d88927c234408c79722f45f2cd67))))
(br 99
(br 103
(k 7 16 0x1270a354ca389c8a307a1ccb1a2627c4380a24687d2ea44840aba23c1e85d0da2bca505993b28c0c227c35ab62ac1e5110814ec38a2625c1dc9d8308d613b20488aba2ba558972662ba3da3e24e11349ca30614bc4b8ab0ee2268f89b0be92f47c899352ce9d815aa648806b44d670b354cb792722444c4887b27614659aba8782444691e0d61128988f139234a3088ab20c2898b31023ca16568c1)
(br 133
(k 8 16 0x3246b2b21fc2951315223e0c24451313946423c898f22265488892e448568890ad15d1224499b07f6342325bae28f8b18c111289893060a2647c75060a261bc1564895e1274949894d2328fa8e0a91129893b2a68783589315a15a25c753249511f09511f28c15a98ace2ce2891244c47d6109994625447d312266485283a8899924685188fa2656a221122265684695240844c7514d4e4648a68ab14d2550f304b31392262b44a856847a2615a3f88708f28c91098aea266b3a1e0552ea574369121f42b481564cb)
(k 8 20 0x26e49c29a5499619109f444892364c426e448a193712297824e979125195954c06d0550da254b78c225cad08f2f44d8b322411a8d8b32a416e898b34bd6709532529044c1556f2a61a42f95a2bc5e8a6992948fe0a932d492ba12214a5b84d93e1e455813652a5e534988228910c24a85290256852a262ba1135742449294d2525195956c29a8994a11a98828c6b0a5574408ad93151c2448d96e0ba3d92a2ba0e65e8971461111b4a926c4c42a49b23c294548951531565682046d2a61ec52ab6136268ac975234b305351346c2953b0ad0d644ca385193ead88f0bd26c2f4c111313907b2b53b0d62724d90f2cd672240d62ac1f4771364a8548951e45188f24d1f)))
(br 154
(br 137
(k 8 19 0x4f8a90b92cca092314d30415429a2384091e29a5988d1b4be95d1331f42e84787d2b489055a8e1ac3e8979663255b0c6ae21668889a081156083444a511a0ce5c96f2246344497a0632bc5189b244244569111022bc9f08f304cf11b089244c8859a2201dc9b13e4897a1725299e03e83686922451c3907d0f54d1020c2be96d08f33ca70cf1745e982bc85c84f84f9220592e4af1465e859a22192112598ae9722a4a706791a5b45e829c8d17a44a6603099e20cb914a22c9991113e3faca1122a44ec5e8cf2cc5c467b42294489250bd5342044492a17ac884a8598648daa78a90fe174678bd3041125fcb319e5bc9ba2285816654ada2542724f8b90892a44a95a05511ac897a53529)
(br 151
(k 6 15 0x172678ce24e23c6589b116568c91062443f8a90ab11633d0f0afa6633c5594e09b92a5393146c12317221d5b26c8788f29e2ccbd)
(br 179
(k 8 16 0xb48a316d0912b49cb2294881302504608bd025454996948304519522523249529c5ea3617a0c117a43a361824c44c4c8a46604b89192543c82da8229a12ac695d0c6912184bd0bd2a5510a1a36152a88514954c4599372669497615f0cb2f4254a74cc5197129a8782865d8096a693b29c2eca99360eea193346c9892a12a498a1a52a3826ca329629c12328ca7877224a393b2cc2ec8733c14f28c224a916e0912546493b2b48f17656c1761b47f05d92a4cc4c48743c9484ab1e2ae48c9887729aa789191b2041822ec6497f21e4a9165381fd1b1254ec4950f10248c2b52910e444cb19e0cf0be9b85691e08b23c971525e89994b27655424a879822a443d23252155544ad1232624083699221e888928c9a1e445472cd0b)
(k 7 16 0x9b93b4642ea165742ccbd2b61762b653a3660829d4d17a1e523059a1646d511712a210f42d1b204304b89410f2494a890f33c4dca7a5215553c998478aaa662ec2ccaf49c3f89494f29ca382a62be4a97626ea38fe14e57a362de12554449531179304bb8aaa46a789293151c1694948f252554608568a72253717f163272a787f1dc2cc578c917aada1613124e51c9196629c49d3733d4b))))
(br 94
(br 169
(k 8 20 0x60a8e1192244c8812c2244790b709b48c988489821825986b25428ea58ea02f89b2544c875504b08b08a092a3081fc8952c52d31089141098a3e4492a43c59c65846d671449894b095266264b3a3e919222a40e64c47714f13e1dc3796620cc12ec1bc9390e0b747c8d8368bb06d2254b11f24624e47c5047f0a091291848d1f17c955d4438b0ab2948919461662bc246a791f2521332548f5d41cc518bb59c574b38c10ad28d370b32ce06e1ac49da347c2ecaf52c5d45189c91e658224b90812cc8742c0ea20c46c4d95a246246319228f93913149c87a5e047a6e1fc8595a2ec4388b13e2bc56c23d2723e07747c2ea9621c9b03594622c4f95915ea784486b0f21390554648121e5348f94514f4a4342d2a4a252185410614c4992cccf)
(br 148
(k 1 0 0x0)
(br 164
(k 8 19 0x2821222e2505472622466092a28ea88b3a4a1512deba8af2d650c9294b4cc8c8a7ab221c48c4589f09126c4182464cc891232eab283d5042ca4cd4114624820c9958451d512625983c86d28225ea8a3214748d37048a4692828e2b4b91390e61362b43d2456709195a27d8b04bd710f24ccb91462244f9815e44ec2b6b19715042496604d8ea48ac2898c133c15e12a478cf1121664dd235d44dd6704892a988871231312ccad93752c2cd2510611e1fc929960c159c28a322ca5c42e4658891715f49132260404f51cb3304244ad44d0b065a4657ca695926e09532c3b95f16728cad94b42c1225d8812b244d4705d99656ca19134cd1b)
(k 8 20 0xb88c109da1e56c4d94b0e60fa2441f4735ec4ec97182a08c8a4a29a32887a620cac684b823d2329a141184972e403d2e5410a21e45583c93e4884bc4a9225053112f1915e42554d14d494408a0aee282918a0a624484f9823f82d8ad892a3e28a8da9615287927092b2214b47ca6ac226427ca68b3304a882468fa6e5ccb596312356ca59652a229a48cada76a0848d1f4c410f2464896950492a4e4a89d91b21cbb0535252e224a32d69244194514b3304408a3aa206b2cc9b8224b344c204ad4e42a24a8b32d221c518a58ca20432d7d4c50b02a8308ca1f44d889264568112a0a260c207aa595a08f12e20c4d95a97969089a8220ca310e4884896111f26e20448a82122a28f23045044081675057b28a0ea3b9361e44b8369662f6a5a4628aa795102449b44c5ed2f1668f857a1e21c50459a4e169245252e4cf))))
(br 89
(br 164
(k 7 16 0x29a5542352311358c48c22c48caf56c44d3b19f2ad4714727c1b44e47926207644c3e84d09231a2bcad08228228856a624c81244695d0f240851222528a088325e079204a0a8e4e4a69726785c83c95a51d5113128e4446086094f2544ccc684456952d2713321ca29762a229618820946144234b923244c49d610aaa6648c48d471714e451d312042265785795215a6797f4442542543a87d51c1e82ed4d134535393050b)
(br 133
(k 7 14 0x24aaca1e15d2b4276ac88143c3e84791a3c8a781847d099a9e3cab22bc8f86e09a0dd4b16708723ea587912424a43899a961829d9311b42b44a47910e4657514513b2969294715a24a9982bd3323eb09270ad4a4408b3a624a88c846a8a4c4aa89393b63419298aba24649c3054f03a24a2694b2ae9c8a5927111234aeada0c24e4464c153433c3a8a911a0c2648358751bc23caf2b4a3)
(k 8 18 0xa38a309f4cc4095d32415a5bca79114a48918f544196b394b11929653d2707d5642548728a5d93b0338832252f0a0a4632a53451d2f06d4a4ae88d29ca88182b3a465d8ea12f1f41763e8b091a16d4bc36941296938a71064c8262204b69412252714b2bcad09915b49c7912f29e59c278872e4cf0b89320c2aa94715a0f23685684689b1252b4adaf649c5ed4b14f2ac28dc30a5aaa99828d11634890990f2a282d850d452664a97612a0da33c750b928c224ad26620c648a597635816e564a09460a32a4c92de9d804b3244f4ed2f28e56c358ab15b27c5d94e8f8224acab614615a2b6519590b72ac8947c4cd670a316733c7510e10254455a5e26625e2fa15297a66ad8458b3a5ea38ad95d29e9d8a689da8248cbd91124a8f84a9565380f25689da9a235432ed0f)))
(k 6 16 0x23c554cb0a383049548d6729628caa88705546d11c4cc8f2ca8984cd5556c48d3129c4cd5104d133234bb0bb11e4bca389b226938c68ad85caaa5685ca9a12a9895d0a714d254bb1313044c4aa88f32d0b))))))
(br 99
(br 109
(k 8 17 0x1560e6588bf0c6131286998e21fc2aa4eac617e4a8a191e13156c4b88926c4cc10e9984397e3f96d14d0a52fd1913f1122945196e10ea18a69432be4c42a96b2a24ccad8a50b71c44fd1953c0e62256f2f60b71cd3f05e8a34e55b26d1f09b09b14d2c4bb89f13a13c89026c7d1531b54d13a47ca50a54e42944e48956c4d55d44c2fc2fca50910ca1225f97a1222628f9290f21225f9251024649508144c1f4c903782f49b27225c512dc588bb22422e5893f0f61b4438ad93f2744985e92e1625185b94a133294bf32d0b)
(br 133
(br 137
(br 100
(k 6 13 0x358d12345882bc7512a28a1893916f1acad2cc28811e5689b12a5997517c035a5218c8d2cc930751822a43e88d0b31ac6d11f13545ca5)
(k 8 17 0x44a22112ae96115d2da234d105d3045e94d040a928c824a9c93b16d4d5470bf31e9985b53958c4cd5526e13a948cf22e032b329c94d2da8f8ce046a72448635472764a447d6d11f5f45148f2cc35e9393b5a41129cac60b32e6a38a4ad2a683688d147275550d133c7509c8d292a8f9772d222c2547f0528d65782747f32c5341744e94a22c8f07f08f274ad8a692614a5188b2fc0ca5f8939564e43984e8e22242fca308b23c13516e21c44ae2b4947254c104488d2aa3689d26c1562bc9396b26c3383992728ccf2441e49494d30211a464c88c23222248c91f4e419647d2719e26c408791c42942ac9d5841b43d02ac9114667852b0a1561e8469668882cc32c2e87a9382e97b33c0a4610478b349c308f22668c8892c413a224811554443889129a0ea518cb2a4ad))
(br 95
(k 8 18 0x52823c79232116aa9662f42942544e9665d8a69260652cc65ae203f94a22cbb58c2b424ccb4c41754705694727e0cb10c7b2de59d430b1126b182ac569762c42acbd14c05d10c308d624c938da2364942989c92524cb18512763068b82ba43926534b185127645c2199652817ca68b39110ccbb0da22e445750951115bd3117529a4d45d53149c4c5394cc2b45342b48d4943e89297a2ba3683b88111e2f49899624c0525293a1764a9464884e49aa6626cae8ae89d26a4fca31332ec11cb319c28613c0a49307d28c910c214a0ce4e89129a24d393040daae8ae94a534cf8c104392612632d3302793510c294928cb182498b793528e999560ca1e49c83289c8d61489ca4a254a324406b2944689993a9c899922338b134422c4d8952da234568a302b46b1362cd5d26a4fd3924e07b4a43692612528cae87d0b322c4a4931841f44984595a588494910fa2665888d07d1625996d2ecc9)
(br 88
(k 8 16 0x4a8e656427e56848a862a42b48f04795a518930bb15611e4992a9b833895116b9845ab608f33c17cbb12e12e1e4ba919224274d10e60be1311123f8ab54c438558e623c951672ba5b44893f12e2249347c2ec5c54912515b53425460c552ec7d2ae24a23ea68ce33260c3e8aaaae3a8a29755b42ec87aba0bb1022544719143ca393a0e6648458938792242241e823aaacc84648955c4944b84489549c3083164456c56d272524945d51f5ecad2cc49c8d9292be4c414d17a28a620988fa59c8f16e21c5f0ba2741444e94a4884fc4e8be254528892b427e4c47d13a17a1757505d2945982f95a5646707f09119f1fc5f14624c1fc6f08606a1263e83e8bd4c41f45f07d16b49d3f2244fc4fc6f1265284489512649cb39665d84cd191593169a9672b627650c9988ca9a0a2b3a622be17a99a4a1354c52743ccb)
(br 81
(br 186
(k 7 13 0x5b42442ec3595a9b84888c976194468195312328792a8f9490204ad1822f448a6e09aa196d0ad1924a91e11223e22e448c92540625d86b15a3244d091524478cf26c09da1e448c911e2bc3e92a0c143c568a90971ac444bb1922696621e21e2b4891262f42f4bb1521bccb)
(br 193
(k 7 17 0x325453025ec4ed272722322ec1acc90a916727e9b88f9920da3795a5247709b92243c649a214950c2b55b07503aa624ec9f8a50da49c951274dc254529120324ea3e081244cf0b89225793627245cbf8af064a86465310954442bd2914d292938a1945093912324952728f96614a4c450ca693943c2764c50f13f1bd1b06f4a403f4fc8946450ca48a6a624649493713ccb)
(k 8 16 0x10f2044e8598ce26c4a91258450c9a95527e4ec43c4dd1f2522ba92a72688a68892ec2a4604549392041a5612da5684d8b69a243c55cb3155152254928358f25689b92532d1116d1374e44e9820af1ac9f89d86d47c5455f0ad4a4499920de05495a9b8574c112e4a91e13f2f69d87310e0464ed630528a98d64a93710e298649a227658c8f47c152a495f0548ea4949b95347c3589d11f2ec25ccf0bb11f244649491cc2a48f26c09d4443095a23e5fc47d3f3246789291f2925d825511067a665748fa4a8796621e2b6225252765542b5112fe4a4af88f32d67)))
(br 172
(k 8 19 0x6d2545485493a15214a2a46118d18d2ec18844a9a104b695d2555111112a2e81848794d2556108f05593a9c9692c60ab47d0f07a554d10599a202dc894948ca1e4a8d619606d22414d43c5da325492a388184b30a914c2ec5489b11e2cc8715510421c5d08d1acad0ad0af21c26ca92042ec5986d3241922b58d29a23e4489f9672924957d0568b314a11e4688cafa272a69522ea449351842b56d2ba0a19965484e9662946790223e5242252509ca3e524b334412517644a865149f93926e33c5b52915d2fa5485293f13f2ccd7a3e888f211216629a87859a864a937045a1e47963272324c1)
(k 8 19 0x1f44653108f50c54c998a39262bd37029996ad80faa98fe0fea18af26c4a42ec5e9962bc730a6a5251498898aba0e68ba3e2522a42a4ad0f25844c4c91314442b4810c921e6096609716e2987711e47c3040e4a524c1dc5f17722c9d84484989b9430ae24cbb03fa862255d14c1b45f12e4d8648a519643c4589714d11a548e60ea2625d88f9120a287854a2224a4cc47d6d51c43cc10ad204232b6888aba0ea5699259822413a488c66585323e23c3988b1262ea2b4b30950952cca509320424c4e93603aa1e2ec1ecad2ae5993711e26c2cc5309892a5f4ae95517a1c4731221124995210f126548913442ccc121d67))))))
(br 137
(br 103
(k 8 19 0x1cc5048911a574b30588b626a06116d3908949ca30a50184a3224ad1ac60831e948b111235922ad815a518811062f4608910e62a828cad23438ad608f912275270ee20c3e8a09661fcc481042f87d1550fa4895a14438a6a46424e224ad0fe46439962304ab1470b311a5691e24c1740631cc9c9563e96706b24c5985296d1350735bc8f9392442cd5b0a516c2757b2342ac358fe0a30fa5346b1391562988f85324c59a4e0832453b34407527527051823e519350a359d3911e5e8561f46892213b0d25e8891662bc7306d29411a1595a1122220b26893a0c81f4688ad09d12f24d3524e1cc9113e135344569562cc5285311e1945e9190f49b)
(br 143
(k 8 16 0x4989b99243caa9410bd1521cc69416ea6a824a88f15b1410f2ae82454d11a444ab2b48b843d4324e2fa5b9a24484685492630a5049b133272558345391525f4a692756c2b458a2209d5c4a989b091286ae8a68da9294a1a949c194d115d224bd8ae9065b44789392a28c514a916e60820c2c451574a68588aa18c4d89c94d2a40d12a4ab16e16e4cc6b11126c930c10c22c43d0d106d182b68b10fa268648bd94a0fa93afa2b6204254a69124448d0a324e2dc4689b15256843cd1094b06152b694156c4e4c104ed392525492716e26c68b0a1022ac5283393644933274b3)
(br 148
(k 7 18 0x26d4d2aa61c2b59111e1e42f65ba821564cc2a645c9a956938b111e20c534468e62b65189393624e5b84f8b7185692245a4588a906d1922a64a8369522ce58868a6aa689d24c17513eb495b10623c2aca907d2c449c8b2242749b1442de06b152b6851c9d6358729a688c915a5542b49c955152325110b713a26d4112f0634cc49d3513520c274a92c4b3)
(br 77
(k 1 0 0x0)
(br 153
(k 8 18 0x49c244688951825597d0c118c5482aca5222504548a698229e166a68a697e23c6d4d451c55b2a2fa14a458bca9a2a583031a720da6490f21c21c598a52b610ebeace03595620c458a35a49c86594a46410e6586888b1ac478bd0b49a252a4e11e5488b816d0ce1f5654d4be9a22b48b9564ec4e5412cc45c4e4ab1a212645c548ab28e599673049d04991a2f424e598504933045e8ad52411a1664ea924ecbd9521828b8ea12609d1354e4ab2fc2a48912a2b44783699619653444af659c295171fc0e2a68458c61742cd1922e59c5544e8a69962aca904e952b68bd15a1352cc8b8d10a6ad23983f94a2a4ca860a222256f0731660fa2cc3d0ba2745682a4b317a2b46160422cc18439961352b44d4b32ac56cbd044a6a3244d4ad16b51ca0a9a0a9534a51493441125585696617e6589f16d3251749cb1)
(k 6 13 0xab1412322825549a85694f525270555742acb288f2a4b307d1262e89f0ab13e20c478599161060c85492644819cab11e3442acb31cc1525993b0b3574a5))))))
(br 141
(br 93
(br 95
(k 7 15 0x266072528830a51fc2a847caa94308759cad13e038a924e92508d0e29a856aea0feae94a1912b47d0b894a15aa8a9a1331ec4cc2994a27e4189b17c1062f89b08d294512442444448310e15a4589f13628c4983e94a14a46a620a512213e588fa28c4ec4c41e94a468529112b64a48b88d17453426c8317cc9)
(k 8 15 0x8cb1224239391462a2106588a1ace10651a6e27687816244906358295590aeaaa58818468d11564224b11e459cac8b122251a3e0baa1e21eac9371310baa864490f57c1fc970bbabead9061069f82f93721e2869983fab659c298a31ac4f88c93114754c59d4d0b3a9a25cb8a522a650cb38931594cd3f1314451f25428c17c23e5256728c9109505f23e4889f10eba82b44e92a3882feb3857d7550c4f829a3e4fc950c62885c55f23e51454ab20af8a326251d8350c8fa224d84989aace12a3c911111099a6a5549dace194be84a8f206359d9124426a224be92224c208a51191848894612a2b45e89d2a429468c1b84e8ad1ac1c5550791645e87d2255905d0bd0352622fa6a44463d1705f4a4544ac8aa81555f56c545671674cd3506f45c2b5111432aa155292244ec889351522dca52c4cb))
(br 143
(k 8 20 0x4a427456d292fc9293b07906b2244992a21c1b45e8a686d54cc083d09f49c2245eaba25c28cb70b71ac5284489127e2a44bc6712e4e84a4932fc9b0a304d94618c6887b2665482a493936498c11d41554c41dc93ab614aa682da7e10e2987517e26ca32b42fc2545355917e1525e8a624c7f0a92224c42a48d12a2220fe9785492a2444e83f95a2dc5193625e4986097e41825cad152125574892c449c4889709d14a4d95915d1261fc4e9522ba1e4888712b42542b498aba2a4b103f9225f8a384f8aa9221743e91225e3f82faf24a44e4751622522725294526625c9d34417e20d5d304ab)
(k 7 15 0x2744a8ad25e12609721e5594d15a27644489564519750474bc5e99623205191a49a721a26597e08928c50c28638ab22ce4b927167097255750a928c979361222ce2b2097564b3ad2a19124c459d5515524c2223c95513a4c4379464bccb04ea8655426c7b262604bf4a424c0ad4dc60956418a6850d291274c45f0988beae89314d048aaa50d270fa56c5491216e21c5189329417c4485494a999960a55749397e0892a493a8e25cb1)))
(br 101
(k 8 18 0x9f85ea622762b53315d4d4b104ccb126226628c53d3150d831431434c457d335d42943d97e4d4bb0a793315256a5e09f8aaa66c78de12c2ec5d13a54c17e4bc9d4452905ad752c22fc59a764c40a9aae58b2212a2fc2444eca095a4c45e9621532b65342dca1a924c4b1224888298fe24d755445542dd434a42920b12b4cd95b50c499395452f1630ea2f42cc9d0afa5ea9935089050d2f634b12b4162a494f27c274294b12fc5248897629225e50cad2328b861444a82544688a90bb45c499295553349c4ec28698a2e2ba2f48c828d174c4929352ce1b316f4ecb195b4bca795514346436a2f45d55d50c6899f3229388ca4a3229a962a885584649d4fca6847a2e176565830a35d4b38464534a088f49c4e88c97a8b85d4a6a2ebd8a91a2564495350b311e9785eace58a660894d42ad2f162162ae8a6ace1334bd5b24d0f)
(br 93
(br 153
(k 8 15 0x13f13f0a52a6baa3e21ec19270ac952254c196d09895b28cba898a3e12a26254d752245d4989593248d03e88ba924fcaca9a4d4b108916249c8b93a59820c94aea13f47c4951110f5d42cd3513f60ca4814a4aaea4d5170519669391209e22e5992723e0d420c8f91207b47caa92717ca9033cb326e8b94f17522e8f8a1a7e14f2cd8311f286879352c4ad09d14d49c25449d49222ba89b9310a8a4ea496236a2b53f09547cac88b8953249a97e1515d4a29392da43ca194926a23e9294726e4a567)
(k 8 16 0x1371310f65f85f9662d66453513726a6782f84a83b873244bf0bf2c41925f96616267a4e0e656ca1a8e17e928aaa5212a28c9a82088350d0f2b259c49428c4dd590a3051a82488a91922c49504d9225faba2cc058a825285899eba8a0966a983d8a18a32b43985f873254574b310456428cb112227e2c4234cf174564a90891532545f84e1660911ecbf2a664854d592ea12a988a31365b90608909128c294bf1622a459aea10428c831515ac2fcc945c4e42dc9895d2720a85495f16e2096f18762c2d6baaf64fc28c2b59d1f))
(k 8 22 0x524c182b4b151caa9392b61166489d9411928f8929493445340792c57d272568c128258c54449cb1282305191921922048d1273442ac8f95250d2f12f28e5f8b99412929a89da7e0bf0a958c398b19124189382c57514615b49c30a5e448a92b41ccc945c4445b5191535049293956453c4653b1253256704fd3b22ed188c8a197d4bc45d7556c22d6726a06556d2509d0d122e1af4bd2756c4d59b152b6843897ab625e56d4d15b33c68d3b5ec29e15233aa64bc8f9172ad0f)))))))
(br 93
(br 109
(br 133
(k 7 14 0x2944fc5f1231731233249f8f629e29891a3e13f48cb70533165194e23e14e22d3f20c20cb98a8aba25c57a861432ce1dc8f895234b9131094b0ea281285c8a528d3f1770dc47d6f0a28deb484fc6f4cc67cbb91f17c514af2cc2cc4cc92859ae611a91989252b395509d0fc5ac9ca3e16b2745d14d4c41ec8f923574bf)
(k 8 19 0x2cc27cc284f80f53f5ecb31675dc59d6f4d427eb38528bd28c4f96f2fe8c84647d262a789d81bc910feb996e23214626a861332bcb7ab60f653c488892b650c6b0a308d2de598ee16650cb90b3053ac6254a32f61fcad90608d1222624c9291ecae89d15d19cbf13314b2662745054d2322dc9514d11a274bf09524c4ec418a7266519430950952244cd3114650c29a4a95f2ba4c4534b08bd1fc17ca297b13a5b943504504c694aa9821c7b09fa3250cd6a9a234b90bd09dafa535192da266a196629650c504aa96e9480cca714317a28c488b91642284ed4d14d59cbd929262494ba94b2542f58505383f0aa9f96e04aa76114be8bd2dd5d48d1f0a30a313f07e4cc3b0f65395b3165aca18a18a729e2869f84f0de4189994313f20c5309996b47ca7943106358a694309526a4697217a23e50d4d2ba1344e96d0635444cc3793f15e4c48d0a1a7e9a9661662942929993f23e48c9891a0fcae89d2fd17))
(br 139
(br 153
(br 94
(k 6 15 0x48c246ba837a6e5891f14e4d42cc19637865a6a19691b1a4dc5451f13529d6736e0b592abab3626a2c42557558c5f45d4488ad59c33c59cb326e2ea8fb1a2cec189bb6e19ecd8538658a759c9d91943ca310f23ea58d7)
(br 84
(k 6 14 0x8f91a35e2620825b46f07308f8f65b56521c8d2cc2549d1314dc11a5997229628cc18952ce658b085d48713752c8d13a2365844e96d59ca70a31a12cc9888c92a122448a5a2214e1128890e568d7)
(k 8 19 0x9f04749cb132c5c94323e29c51865a9613e31813a8cafa3169390b286174b68288a52345453109913104d5248d05119e304a193a2c82c575012164a5a9a09a14aa688a0532449195a5f82fcaa83ead6224a188d1722b457ca708b18d67155196a58834d46b8ad83253124e2c85344d1721125696d0b5a9a22227e658b20b2b68529062e58550c1f46582cab62e45396d15a8c84c4889410b1634ad2c22e4608b096b2224e8154b113a28688ada1ae56cca96153549056975132274892c22925c8c92342a2b59412229a9662a26e4262ba8b917e0f48d13a29a328a58b6a924c4d6ad22a28c84451f13123ed6b3e044a225692360c2eaa693713a50c5b56704e9752fc1fc890b325c1ec8c94e568b3b06b18c58ba8c196652c65a8615a539671354650f0ba9db085182518bab4e4fd4d306174b399224659412c58a32246a28a2b122d2a68c91234a42ce544bf2329ab1a35c95)))
(br 133
(k 8 17 0x51414a59d1b29e584a69194ec52cb30a8a92a18c986b8a2aaa27e1f46f60c5ad431434642544e8a9155574be8a4a9a22ca513f54c514c94dc32c5854f49c224a28579222b428ca917e59c12aca8c12fa2b451415e4a8d724412ac49825e88d15d1692c4429752245d09394651487a9a116116ae85995a18c5ac164ad1dc0a32b465922be82cc870539532ce599462c4a91bc0ca0bab288b1665542457d5745f4ad0bf23454832ca31662fc4a95d21ea694a0b129e50cba85d2ce54451854ca192acaaba2a42685191a64a6226219215a5488b1661743e9a11bc4e94d17a255291b72ce04893128cbf26e32d493162bc2d646d6320c5fc3049dace59852426d6328a574a594f21eb388315ea184fc4dd6b1665199364535)
(br 141
(br 148
(k 7 15 0xad89aa8612e8895314352c12e32c53a222fcb3865b1e54d4519213564426d8104fa8688a4614b5442f4b153425c5194b17e9f826ca59671235d43ba8618350c8314e44848c9514d15a5185695529a58867569146a182647b2fd31)
(br 173
(k 8 17 0xc12224dc0c950d3113154454d111530ae8ea324a8a8657c5ea4e18350cbe96731254c9b94b48cb6ad253458c1369185793f1242fd635a441a6a1432e2246d88833225453514352432217ac19750bf5f5694c44dc57543143525c31755344dc246a494d2cea185e52328657c9f9514d58d2444c4c7850cbe8d72ee2e8a1aca32c8309f2cab1850c632962fc41a6a2864c42c4a909b2fe5dd35296918c89672eaa9a8a2fa26a4e84dd1112a5249a858a460ba1dc56a623f8234558fe534a902e8dea463f97a2624d4af98f0874fc1f0438fe49c3593713632c49c771bc3060faba96732cb186b27c5445242aaa494b44450d7513157d2713735c27d671365f94614621c20c9195150c60d3f29635d0f)
(k 6 15 0xa54dcb113e2a4a583b8a928c17e418cb2ba2c62fc5dda313732cb58c1a7e51a6254c5745faf213b262528c922252d431491112622fc5a54b50c52ccb49c4c4af94b2d654d670a5ac613758d674d44dcd7)))
(br 145
(br 143
(k 7 14 0x2622624c94127e5145f94b0a09360ad0a32358929654aea2ea29a5845853b0953322c45696d30aba8a2a6eb185fa7e8c803f5057509528c9b1612a42faba84aa825bcb393f4645d454a225ad7b13b0a92c49f8ba84a8a92c2a2af611a5f82fa2b4a994f5d49bac62825f81eca092a2fa54a8a1645ea32418a597b14b12543)
(br 103
(k 7 14 0x4d9113126eca69750aca5822d4526a2354f2ce13527626c3189a93b2325eab616d5854f1674a42cc8328c29e9389a9490a6ade8c853d7549cb114f52c4d56732c17a5193f2de4c45a4b1ace9b85193f16b5ec8c95b08b49c464939661fcbf)
(k 8 19 0x5554329a2c650c27ccb5d45354f14f52c32c53d4b286b3858c539451fc93846935286a794b1832969f946131614a784dace3122b498a86286115991434d4bf098afe2cc5f95d2862bc8789dade5a4352a190f29e282a4a965ac2c44ecbf16d03a927262a793b0fe5194358417ebd898ac6c7865d4324e8782c4a0a1e65850d2728a43d7f14f14343c20cbf296286a48a18b12bd11187127312464aaa62b5b0631e26a2da888a4a4e2f49d9625ec5150f0a4a225f82fc939292cd6115552cb3b220a92f64dca18fe1bcb698711113b2fd27093b0e5b49f15e11649cb3b5e13726259cb15bc50d4b145262262bfa9e28629ea693b14e52cc497b2da5150f5d55b)))
(k 8 18 0x5255135a9392902cd41252938524a796768d350f60de4fc5f8a8a1ea18a8887a9e2e2a4b26a58378a2a7ec185f97521e4189f8a59b731620d3528ab589faa60ad13e2fd2728a4fd1915303715109b60d3f50c6796f4dc0a55450f1514fcb29294c42a22fa2c45d4c4a694128a2622fd190a8aba01eaa228d312b450c8d13a2a42fe62d270baa4e504b2a865ad4915b2faa68568950a30988c2beab62751929412aae97131250426226a9a11a11a93a321f4c694532414f2b6419496445fd4d0b167ca194b4d42863256329e286bd94b26a5ad3705d162534598b594d29443d7523259ca58a8af62ce2cc2de59b2229ea5a6a2d60bf62ccb49ccf0bf28a5048c8a92fe6b4a685185d5d4c585158d2644c4a6851a322a22324188c89b5ed7517b62c2cc992945ed4347d3b)))))
(br 94
(br 169
(br 145
(k 8 14 0x1591450a191209950c61565410a72a451c20d430ac92a8f84189a92a464939660fe449822f20a450c1fc5bd4328e4cc3ea824a8a199648858c358489368f8af292a593104a91221e208859411849888f91b08f92a15ea18cf26e3184f89b32c254732441849889128c5482364a94e12a5985395e1331cc57a9660ace1362b4b38b492727e10687a8613624a26c9519c4fc939632662b4989674dc0de4d9462ea29e59c93ad62d6c689fa8611f5157f12743c1323e88305251843d4351cb309b0a18a2b393146c46c998baade0fa9f82a48953c4c5630518ee5984d9252322eaa793f33c262b393317c5d52732cb1)
(k 8 19 0x49c9d95913b21e8c80a26093f2c253ca492a4c48788fa325b8aca8616e5643796b21e9281668796b29656d334d429d4714713147c9aa522764a49a996050cb1252ad93f26c3b843a1e1292448ca3e4cc56c5a4aca866584394e12226c3f927232524d708915d56c8f8a32664a53116723e1f4a488f8d725435d4326212a9d94d05195912a4fc93ab651c5894b4d4c146c1445254b11b286588588a2a624fc2ac8905994f28658887ace9a8cf0951ae12a539821c843d2513564c6592711f1968d9615f463c60927152518338166304332624382a33d6b11f5d42442442247551c2097d14621c5788f8525355fc47d1b2865889b9330af5254b1275d429e49c8d9622628f90f14b4fc0ea17c953056b12c0fa4d852c51162058a621cc390f4910772742c48da7e0cf2c4491a113a2c833cb1184948988b58d733c6912913f17c791a1143092589752624489891f3045d09127e304518a92dd0b))
(br 159
(br 88
(k 7 15 0x1329494928e56c19e91a324cc6b93114d03d48d1f14726a4c52712728623232d2323e92812a9188b296a692726a8584651f16326c9b94326a49c50ccb09b2de2e6998aea3e2a49394348c2cca1891a324d4999271274c420d0f23e85ad624647c2bc9d90605d28648c350431123e8a1a3e106a3936246123525432324c4cb16b35d1b)
(k 8 17 0xd75449528a1643483d2c215435c7914f28620c50448d0b264264a184eaa22a241a3e5e46111f083292a88991465857104c92324e24abd8c243c8c8919270aa32c998938c62dd411435144111f28657c8594b24e0cb1e42faa229c4389b1ae54811a548610a2a295d0a9224264950870f53104b8ee47c46c25c5b84b936d1856a7647c4f94615a448a08a18ee438568be2164ec8309889aa3643c93a860b3b228594748c3989aa6628c0ac246d093324e20a3e20c9514328e6b9220631f42669a9472461fc5b90b29c28c9184d0a32748309191928ca39320ca21ca912226646c8591211b28c4e8ba09db164cd1f039a8e4d41f5230632dc48c472625394304894651c5b90626613359d0b2b652c9d8a291943c988b8a4a0728f9272cc9514335cc1))
(br 154
(k 8 22 0x29e4dc918b33045497114133c189292a224658c998c585748319f28a98892af662c51b229b84c4246c890628cb1a6e51c9b15b50c2a233ccb43c43ca1899a9e5996249c2922a4cb0de53c2b63f93746cbc9430a1a6e858939664cc166a7a462862cc9b95e2be50ca785715e8789184e91246c28ca929d4b16309b0a90c6a3652cbd89d524a0a464ed5b09b28ca381dc2bd2326c308b48af11a48c9128251d4329e28e48ca71732466082bcc1162598604a8a362829c94729e50d3307f2be2bcb79250a3544a39294dc1192cd3311b32cb584cd4b29e91859a86878678c68cf236286b792552433d33048a6650d0f0cb24aa783d8510f225c678999822cc5742d67)
(br 164
(k 8 22 0x28e3049894b15916217f2ea5ac9f09f28cac94b15ead8adaee20c56ca719628e31a51c9caf65945754b196b3893a9e91809dafebd92ab39592629b88c89da4e4e4a297926257cb794724a4dc6099e31650c659315440b32b69396729620c9b8a748c2448d0ba2ceac8919522469296b2a250c1ec93a8e998a692727648c24e4dd6913748c0af50d2356c50ccb1ae588489234cc50c595471ae2a5510baaa209b49d234c427c51c918a329c2555b3051b13713926e4cd470951465b81fc50cb11aea396b46c25c2251b19e3045d0b728a0b71fc5195f46ca3a622f658c254af0b4a665154f19e162a58a348c12a29e5cc6085148d7516e21c5194b49d0b)
(br 145
(k 8 29 0x588b394132c504a728a16242d832b22860763f85f15a0be658a70a1a824e4a2ada2a42c432d4b49c28d0b26414308e4c9275044b8a18a09272649894d1441e8858c1a4e26c3f8ca4a856c6311252ca78c1a4e2ce28d0b152282588f20b7182ac847c98afa564a096241802dc632444d85b254891624c49387f08933cb2a8228c6849883915252c519990a45043d35210b4c46507324e3c851d1f29643cb790b2b64ecb294f64453cad9430a25058117b5842b55905f59f4c4518950f25ed4d2f2161262244611129caea0ca0e620c2822285f26226493ab630426cb32164a8584b31e45484a95a2b613259a9629caf)
(k 7 16 0x27613721ebe90628cb58d18b496e304b7a862cd0b0de56429e50d0b51cad89d89da62276b1851a721469b851a8251c28e6085eca2ac63b83b0bea763190613651cb305bd4135a4953b50c50c2eab60b34ecb589baea21ea095b13b494a1a968f8a189c8ba8b34c50b2b61661752551f28e56c92a7615b4ec9894f60d270d714520c27687aa22b2a184ed4513b28687a3e56c50d470910a7304a893158c54460832a16286b495b28d1b))))))
(br 89
(br 133
(br 169
(k 8 22 0x9396114a48c162d09430b1704c0894ae25845381fa224e888aba0b108b10a2642c8890c2445990932549d01eb32a6832d3304ea9e50c4f60c534a717d1944d44eada07aae86e14521c14c952345141252c453859274888c917213a60b1a4c424a589110f221d7d145262266a891a2622c55d1451822c54d14712a24a48c608b6a224c44f0cb29e59d7d12557448c9a88d53435e278fa19653ad22484e9990c22345485889215e4a87901b96228a24ada568529270ad065192c195527224a5293b31e272baa9e1272c4988aeaea8f89294f5fc514cc8a752c21d4311f16115533d330eeb394612a5fc2a25896d09d3049f93b27216291961232a184284654d0a92344e96d1542c55d0392b4a3092ae214f2969293360d1104287a194ba82244d12a27899ada2224688b0fd0f)
(k 8 17 0x4c5270aa9464e4b694313b49d4b143634a384eca35ec2fc2c5671ae0ea48d4f0679622ce33c9d0c153d190c11045345114f49c468548b124a5f456aa22fa5353118d28e88a660b2b1a554a7a6652c8893b2620a291a8a14559caa8b09964c4a194d1434a48888c93122215a1235acb10a7445450b15342744c4b113412a4ead2128292a285895a1295d08d324bf29622228628691a8a17ea884aa4e24631688a922ce99868cad4a40aa5f84b8ad15d1913b29a6085f51123250c9d96723e2b494a625184384c97e31a4696d12728aa684a88927444479111145134b108fb3e23ea3af6162568b39192aa51d330b11821924687d17d4c42c4ad28c4913909947c60d3129a2868c967065a8a464445312961e88c92322d0f4fc49c928a394b4c43c8c917e2e4ac833c9488910a146b8ada4ec664568b6a32a682689e1943e96212714d4945c8c2252888b154429c4ec9d30535))
(br 145
(k 8 18 0x43c999470a4ada4e8ad13314116b24a4ea925bca68998951325848f8a92625694746428a8f94914659c15a8f89994716731a4e8a3a9a2b5494657b0515472c45ecb5ace132b088ca622a6889360b126c988a595b5255d0bf2fe63c59c56d0f056aea43d7b54ca5a861472c429aa7a6652c2bd4314d0a32fa09a5ed4d183274a5ab619e568a78cf0f619e518af2963064ea6611119e2484c87928cbf07b17ea3a9227287a4e063499664288a72da2e414698952b08a1a921e415ea497b4445f91a2c25b427254854a924e85489d1545ec4e8c62922a41e95a28a28a569552722669294d28e8c856aba2ce32c14a8c9461822490f2ba3e85f97329e28d27094a2221eac858ace305431290519521324a8b9292b091a9f81446093b5ec59ca58ee704c89810a32965153101e56d13a6645eca4a9a588b933c13a2b4b14a459cbf94550535)
(br 135
(k 7 20 0x282ac84a851ab24e458a320a32e44a94b49ca3a7644450d311434d49288888f8d727e24e9293109fa768c94651c276a98a92725048893124a53454c495112624685491924a2c58932ec997b12532ca185cca1a9653c9d9472aa465354cc4fc9284aa822a2304a0a6a4c4a691f286b388f89395150d5d)
(k 8 19 0x11a2645445ca661ae53c09916d3f4ec54ca793106ba665452528c53c9f92a9382ea8fa8253c469470164b8b4629c534951728fa768c83791f28e23e1822c5592529d95228a2a22765d51913b2a5330c914a24ab480e44aaea99828d3b2a5270c1a7e564b79635c55b1271524e4264bd95949498aba0992a6272534a98b9464baa765445ed292da51caeace0a556c54ca694727656d330a35fc51d9114705a57f2c53b182444bf5242765fa6a1274941332ea514acaa68f8a894e33c5f92911f2664c52529e4d53b1354445fd4952c05688e6798f2fe53c9f946162c68888cb8b627cb6ad20ad524a58a94cc13ea995d26a4fc5f32c05b2fc132a38b09412a2595834cc5191129632d4914147ca796727e4d543))))
(br 84
(br 159
(k 8 20 0x7b63411c17d4526611f43c43d6729c29c5b1672249d00c653923554a793728647c9d52c26a439435b443c52c2d94e49c91aba0e24d8b902c89b11252c26c5b2661122787b2748f8b90fe3c8a58b8a320b631a8c830a66b385791950c0f48d0711822c8912624a80aa1047b2da224a71225188581550b59ccf9272660411dd1f0b10a74645289c94547c42cc110b18291ab226ab9812aac8792e68f9492aaa383089523409a42a965754d09312a50cac89484aab2244890861064441c44692a5547b02251b55459d1924ec18aca46112a5823511122276234234a70614647b11f49c5544891948ca317910f47cb38a1887322a888892a28c5b54b02fa22c18f2568d7)
(k 8 20 0x52c4a88c857ca8aa62aa9996346c11d2303d91a134a307f31610e578b3abe26248c99a1ea594e1671344f8af13a4d88304dd4b5344e9961e42962aa4e88e5889b90b26626c59ccb0f22c459d0f50c43c6093312313a5895111aac81624c44c4ad48c56c9d28a2449b1394dca8898a660af11c9894e14507f534aeab62ba122a3a6e274182b395b262998a294d266a1a362365742344e90629a4d81183d8b25682b5370ad235311672ba5545194e2ba29a53a9e8583c82d92326653c9d26228ccb5246b91f))
(br 154
(br 74
(br 133
(k 7 15 0xa892728e07d3045c8894dc1f4122a69251334459f53c65838a86123244cc96d29e11c50d59232324b103e9312465f89888d1925389ba8617e2bc9b52c122144a984ec4b94f2443d8fa0a2b89235746748c8972745696d64432c3054907b16208729c309821e4468c91f42356d09d8bf8fe5bd4929e4fc8792914309b4fc5705748c4707d14e544a1a661712445914d4c567)
(k 8 18 0x59c4c459c98a52594dd9492669184cd0f2524c5ad0bd8c1122a696b2922ce9989baa62ce53b3e14f4fd910a689d48c275252ba4dd4b0aca5250ca5892aa223248d3332c2de4cca1a4631a94a7617e15332c5247d52c2fd332460adaba5694d4c5270b126e0a713a608559221962b69b9623e8609111962c84489b962305430b8aba5353115b2a20ae98850d8f27e54d5f21e2a22bd3728e5254b13118228e48c1fc4397e17e48d91192488a18439472fc46ada15a27450d6d4a415a48a660fe35848c6449f2446486481f49113a289192c49b0919311443c85b88725c528c932c574a68ca24615124a2fc918970fa052c89224c5690474644cc3593b0fa51cae94d3043288d15d324a759d1b))
(k 8 22 0x8d57d3326268ccb98b29e2b62da16d29aa4887252286af97e02249b2c42e92260438894a62544cb46c244af046867ada5f84e8fa50c448b94cc2362e87d2662747b0bf5056709d0e232c6647d15d6041947911a1966480ca3ea36448919360cb28d712a213aa0ab204c5530fa4385359cb184cc875644a52329c32626ca8abe5246782454351c9486795e9b85883e82255f54ccb1722a6ac8a99460b124d37098ace538bf14925291b22196236a99230a30a367c49828d8b2d69993123658cbf49c59c5191b2a648c54d4f2862bd0f))
(k 7 15 0x29a8f92928e23e4c43224a5a316e564a3326322a985fb0619687858519252494a6a669d94311f2764cc27699ab223eb389328611a29a5887914e4cd29064a5243824e9491932ca308d15f15129a99a7626c26d4328e0be534932fc2c45f97d2ba2bec8a228d89b8a488d5b43e83b8a71361fc5f88d0fa28d1913716228c4d8af2dc2dc999960cf51d5d0bf0cf5552712911f264c194950d23)))))))
(br 96
(br 133
(br 94
(br 107
(k 5 11 0x11649d2521e50c4951b1271669891f0a745c27245a322624dd45)
(br 89
(k 7 14 0x51c59d5332a22651825c4e53320c4649a89928c6509508126a898a2a962269992714427232afe0aba4aa394b1391957114b12711e58ad203a92a2964e8b134aa39690f428c1328c95e694b496716414753d7522e28e9291f09512ec888706b28c8c8c893f20c6712517d0b14d4d28ca24aa2939098844a6a3290e26a2884c57d1625349c87a0812c4c1a3211220c28c4b8fa24e2f89390e278144610ce246204af0871944d45f2550f)
(k 8 19 0x4488716220c15e4cca719e898d290f12510f5f44e4b1a462ea4e45d0834d4a728c4c49cb72328328af15702991625c39a8e1165b8aeafa08b26a5f4b120c43848d3928c194151350a24949c88743ca7644135644439130652fa21d0f0514e4a71222242917d08b08b2922463592513a21c4cd135f49c94e1e8262116419250e61163a96229e4394e26220ca3286b480b120d4708b43cad9432bc8988985a48b2621ed0f10f194a725444c9b8a309cac608145c0fac1a1e32e9c94926a1068994612eb383a93f2625242a56751ca71392ad19)))
(br 78
(k 8 17 0x14e2ac2369a92724ab88a90bf26a598a5ac616656d0f13517101e9168b92251c029085351352fa575713448895911751448c2ac292cc345250290a1aa64d52543d6912535c9c8878244c892a4588789520c6b88fa722042aca91674fc524ae9450d720d17036a1e21e458730879496445151317e2969c8ce2da998878670e62c8c890f20c6b9662888b88b1572cc28a2769a9652c2599172da878b3828e2fb1a524a996624c518872544d49fa7235d19)
(br 166
(k 8 19 0xa494524a2922925e487a6a594524752541469c90f03aa8e54c519931931355bd0f255190b323217922c9145c2c4650458af5ac5f8a734251c5b8b5892913276524998a3a4e45cb304492a24a30848d0f2ccaca6a35d691531945bc8b85784d56f43c9c8bf13f21e518d72cd191b44c404a04244a9235d6926a1661c9390c2194d10a703721e61443c8bae21623a96611268afa1ae47c26a438a320c35c291190f44645184650f2cc6f0a714428d130ca2aca9017eb4a4ea389397d48cb394b23e514989530989ae20c528a32d216620d493444c5170419a2b189986523e4c4be837a4e25c8ba1e292549390518a721e15929d3f2a45f8d74644d)
(k 8 19 0x51431a5989a49c2cd391190d14e4890a3966a488c84e4b321c1c85119233d35087093a8e1cc998d72cca18d127216664864a7e5256509fb22344a49691453247505888949443c9aa322329f8a599213b51d130b152428a408599134d4a4a2e1925f89a8890ea0f4d11f4175192214a72928b89a9a22e8a90d10344a358c3448b17e328a392a51428e458a21a2b484dc8b3246b834a448ca9c812241822d3508b4c4b1a2e24c519621d49c94902c5173241d4589491948107512512355d471572c49c8a32cc156a3832a7212a489a20cf34428cb32247d1520ca19c3084a947126634910d10892456909289114475169734225b91310a2b1828659a4a6b80ab224650d72a4c6b22144b28610ea0f5391470938ea4fc9c9662fc2f24c47545c9a88b8bf11f2cc2e86b184c91b55d))))
(br 137
(br 103
(k 6 14 0x1560591469984ea4e2bc87a6a1fc9f0ee13e5384e83e851aba5346512607a0d693ad207b1f4513441564e8a722e43c93a3223256cbd)
(br 143
(k 6 12 0x5045589554c29c7f2ce2ba17a2c5272ce1fc8d96e1c44bc5e95207f2f424a328889272759107a534d1054933514a0a2e0938ce59cae9332cc93)
(k 8 29 0x1ad350fa26468875052ca743c5e51b15e49c498a92ac10f29ca5a6a2f46889524e4e8116aba4e0fa4d50f17a14b12a4d44093b19f5344d48c97a26a54897ae208b2a5670b73450f29c49c7315b2bcb304ea8e1c43f8930b193a282aaa4e52c555390be8318f6504b308357cb689382fc590be1f43296d0da21c2748b2cc2745709d1ac5188f2ac13a3388722423d4d15e1fc1664e92a2e429a4f87d13a0af1f44e96629a28c55b3e0cc2765990213e4594e0a68b31b4630852ac2e8598fa21e2cc8724c43c29c87946166309270fe14e578539565ea6a28e126a68a389a0a309649d6d4640e4c917a54859828c831662aa244750ab27ca70aa94b16350c97a6a1662c64bd3550414640a8a4e8518b132517014852cab1664ead22d2538bea1e4e42f46534533)))
(br 141
(k 8 22 0xbf13a4448c81d4614575554ecd1152464ab1712ba3254d14d07f1144ea7e1a2978232244a3056cbd13a5349c946878c913e1464fca985491912cb194907a4e464ab22929794e17ca1813a9a93e5fa6613e2644e868911254d709997ea385387d1561528f85ea8e254b109aa6635c538978979464ccbd05fa6a6882b2a993527e2541468ca5e47d3356c2fd47054ca497a5393528e2fc2ac9f12a588c18d72862a497a2e41806159c978c917e9a8548954642a5374cc6b9160bf152464a18834cc4a91f13e23e1f4688b14fc93)
(br 161
(k 6 14 0x5e83984d585092a6aa596727e1352ad1709d21e3d88bad62964fd1f4cc13f43c2aa35ca593a5348fa2e22e93a662bd5b0b12662bd472cc47d3b)
(br 145
(k 8 17 0x2924c45ec8796e0b159c87a7606b29d4b0811628c9270492fc524b385e89d92a13e4bc9d16713e58a322ce2c49da6a26aa5825ea49625549aa4e09d13e5b4a68e629a5797e9984793b0d64bc49c7b1532ba49d47296a784643d97b29a5b4a986b4cc27e5ba1e8f8a991915e058a9a5f43aa4e24e5e96d09d1275b43ea32998a984ea662bc3695226643d1f56c14e8b89f13f2725988b92e54c21ea79551920fa17a324734642c65e88c8fa4b82f4a9a3226a2f5491a2535394cc1392c653c5511611652c878c65389f15b4dc8f84e43e93f464a59632fccf11f27212a2f53513e33c7f14d2da14e5e95d0a7344a98878d65b88f87f23222ca78598da5749b8931370b185b47c1353b1634643da9a22cbe95d29c43c56d192f4a915b12227216653c4d0bf0ec4aa662e44785549d19e2c5732fe2669b87749ca3)
(k 8 21 0x5593f5b4325171260f43e86326a5f410a8c91704b94ebe82243694e9a828d4d13429e9a842a3258a1e0a945c22eb096b24a4e49789fa3e54d1912f0a5a6a8b949152be827287a32b693a24a22e0d745ca38aa13915458a1e15631a3225e27e8faf623247d6d2f41a1274a4941594ba817ea495b22228ca086bd5b43cb193a35c5cafa18328221e9793a13a8f9755b42745048884994b14762d4924ab68da2fa1475f5491f4ce8978a39692b643c9c95553c8f8d7534554275693442746ba2e17a3249c90f13e25ea789c86d29e24cbf4d527))))))
(br 84
(br 133
(br 94
(k 7 16 0x4cc0f4830ea44ca70ca14e14e98833a8a0ad2bc3326c468410f221c26a5885ca2655843c4d4a490226291898a720f648c8d29c26227287840a3e538ad4643c94614e5b8d705f0ca2461959128616520458898b228c891a2611e3c83c8b235ccb)
(br 86
(k 8 19 0x16e308b30621c44892a04091a5f49d87b2dcaa88212a2ccaa87b52c12657859916898899361262bc870751e40412cd3f14e15529c59a6a26a578578f26484d8204444a28bca6253929246648890f22340d24088f8812e463511262aa88fa9a9f85c498898aa244c8894e9a81a922524a3095025c1053129c69136518b0a2614620cb913a22517025c795643a81431ed591e47f16e24c5383b87b0f249c4484d8fe25c598d72544883685984d8da2547512e12e4489300d49708220531232538499225185992744ccb)
(br 78
(k 7 19 0x8888c9292cd5932caa8af1192dc2665986592723247c9189343c5549b03f99647c7512e21e344ab0a52bc32cb711f17355c91a8e5885b89c966a58235390b327247c4787f14e5b83387532c1d4831854cc20d9d44c438d7)
(br 70
(k 7 16 0x59cbe89a955292106a69a251cac9661a24a859a2611e44caf1ae0af44c0ea598590751a2418ab067122524689430b20ea0aa244a720d4d2265186897528a1a2a89311ae4a96e04d0551335d4b306a1eca72b264821eb38da946146898952cc4b88115e2446b8930930898ea25c5392a11f1552cca728c2524a8aa9469196e12a2e456d1315e21c6b8fe14614504d0bea762a9662444792312e0d2aa9465385395e1e451c953258d)
(k 8 17 0x3449883aafa13f13f262aa89f8aca6a8792732ca396215711943c16c87aaa58967098a325194b11f44cb70d12bc46430871272344b90518419a2aa83d11e2545549c8832622aa5b85395b12a878972cc6b89a91127e12293851a6248c144b709144ccb0b70b724caf0a311b08f87246c9191713922223668aa24dc3a946538790752a214e1d4a307524c24c790a35d4ac99623e344164cb166309921462bc146689130a2254b70ca1a25c4cb3421b128c4aa625442cc1853f2924d44385b8e244d191590519a25990f1ae1c47953454428cb39130ea8c8a49220b74a4d12e46d)))))
(br 153
(br 101
(k 8 21 0x2a22aaa69111ae12a27e4d44c425a2e246b394e564308888f229e50d2f11144cc914d26a55824d552322224089f2245c8538d12222aa1895549a96215511e9a8612a61fcd09610ea54445d313254d134554988b327e2aa8b9394a426453b3a26a2a698afa0c2102918aa8d729c24c9106492a2325194b24e2aa9fa6227e8888ba5212724c8791322e598488949269a95a12209123c9f89193f43cb12c20a3465310b235cbd0690568bd21e9189f9192ce8dab249c4e456848c830972b47912a22287a5e272a5850d0f11746408f20cb390f58d232c42b48c8bd1a245d130588d11842925895930248d952a649c48d4b1562b4b0aaa35c9d)
(k 8 19 0x899121ec5293f12e5f456923020c48a46246a68b089117546cad29c47856ca744ca308912e47c8d2e46b88b13a1565783689a91a11a43c1c97d2244985388d204112878752fa29d110832fa29a224538da43c25c26287887a262463a94e1e425c9323443c9c89329a8f8a396215615ead95515524ea488b83db064a56d10f29c8993a688d715a59823c52c5355b11604f12c8712a1a289966498a993f11322c4b897a462547523627c5185344d04b91a1ec4446d5b49888f84ed1f2224692909da3ea69350d12a64fc1b47b12a4bc45a4622223e4fca32964bc4ec8745cb31312224d4ad1552760e65156708d15ad693746c1461a29a8b6a2e5987b44ca71230879514d452d312cc9f8af2365899211f1311629194e17c2c94311e2744491315e35cbd))
(br 143
(k 8 18 0x4a90f2cc438b68891e4534b10a721e1fcb908727c12a8796e162514bd046a76112172368c9089344b30b145c0da3a83453b2dc0dc1d4a68962b69d89b3244fd0f29c5b4498d10c90488bea7e4695f232a68a689a5b41a264aba538b146c222538b9053494ac224488a464ec4448924e50d3f2b42a61729190f0831512348ca76538911172c43c97a518d70469122625e82f8bd2e449820c9b2c44e9561293442b62b6948ab129345632ba2aa45d4d14d4e49d9465bc28a4ec569461fc28c535174a45c53952c0ea1b4a71565e8a282cc5ba72ae96729a276a995512687832428a2e6cfa9a469a22942ad5d46d13)
(br 148
(k 8 18 0x4d4568568790a589a64a2e28ace88bb1a17549d6d0a583f95a93a5e24e2b43d0b122e54c1fd2f27426a4ea762f44dc106aa8a30c927e22c36a9a0da1d46511a5985b95a1e45e8568c91611e4488a694b27e1fc488c92c41e4bd32c51459859cd114f45c59d3508f5ec3242b55552c3249da7e5185e96253824c792bd23064a862aa5685fca3162538648b22aa1460a332468858cc926c4d286a6851b3a1b44ec8d4c40f26597a0a7324aa96e1623245e8588f2578d746c0b917aa18d746c22e6593a14635c8d0cb4ec599560af172ad8b716206d0c950c2ca9a688a68469128b89d14d2f423cbf94f08f1390fe5fd7313e26a569461961629aa4e16224caf48c2b629ea58de0dea285f08b23c1b52f046a22344ab95e0419a24454f1624bca32cd13)
(k 8 19 0x2b4a728604688e43d67135276aa868962898d708c91a1a225e2548d162515232ba04f48c6d24e2b4b30ad94526a5344b93f2625897a2365584a88c91712710f45cbd183294b684d50f57449c7f05783526c32c0b66491908d4d2aa35d1b04785e85ea32325312da574cb2aa4584fd0f24c14b1174c48d8a713416829c4d25d4d2ba518658d72ac50cb32c5510588a2a762649ca4627644d19059a26938599362f45545e8ad16e8d859956030a978932b6444a5a1e4dc4ecaba4e1432951b12f5b4cb1172ac2ccb717a25cb15449d)))))
(br 109
(br 133
(k 8 22 0x13125455c0da4aa9e4cc325652722465ca862aec589c83191e1230a5a464a5572caa186d5fc4985253928c595970e64d84d852c949364d4bb98b2f64fd232662469894f14a23855c8b22e50d7309311e4cc3b0970a1aae29e9997b23cc59732b611c6b057cad97728ea18730c265d932fe61cae9170d65cc2e54f2f62f848ca6a664c45e85ea722469f94b29c49452cad95529208d495390ada9694aae28eb78aba662668c8b59574fc55c56c5f067146cb8a711e8b89292926a246494a2a724c48c88ca8e1a28b89ca66a196613348c24aa3af62b6b78a3a32266319292be2968b8999934fc52ca792924cbf14d0a51669a95f06d16653d452b650c22e5b4a789d17a99a5228e9c8b89452f6524a3aae57429261c4aaae53c9493548d13)
(br 137
(k 8 19 0x12f0b32bea68bd85e972172ae8a086a3225f4610bd23411a9ca92918554b91412dca79492da57d851231814a51712904e8bd29a9195d28e614af9171fcb89451452cc7b05ba8250d69051c732aec993926a2ce50c6319d13511a3687f1554e4554b353450c50d81292465694cc4a44cc2ccbd1a226d39053cb92fea688d0b327485179286272b6a4603eaeab61351cc9c89a8b7272a694a1552be5f54d0b9464a495d08c8da2f4a1a72232b4829abd88cada9789ca861725f468a6a3124d5172cc0da116b4a9a2f52902aec89674e57b167234a7850d394d451c9a9430f25f51948d6f)
(k 8 20 0x4d45195b14525246410d352cc4a41a25b54b0bd55cae868a6ab294f50c146ada6209891a11e3f9350b311a8c8e6312a195b14e998a3840899023c6d464b90e22444fc9a9922745cc8d29c0a63f82888d0b655c19ade28d4312504ea864642f97a4a95b09903697a5c87914d32412a1ac631472f54303a8da2044a89d29210229ccf8752f48d08c88d13a2f57b4d4b319d12a4bc2cd350e229cd104e44b97aad85e8286bfab63a9353260fe4798355c2e415d5bd430a61cc8c9492f54715b0fa234c90a345c1fc21897183494c996f4fc55c98837e4bd7f5ecc9a8617d7309d04955c0bc0d85f0e63684294606d1a23a8c915c17c6b2cc5393628e136b792f0611fc2d8a329e5b83f89d0912f45b46d09cafe9293113f62c1295e57b56c0730fe4e97314eb69312341cd3305c8fe1222e46d17a1624e8488b92b21c43c86113a46a6a2fa2745b44c53523436b1206b14d1846d035a9a1325e8fe5a5192fd23)))
(br 133
(br 104
(br 94
(k 6 14 0x262148b712314b49c8d8d292329a9293151c15b6e4949712cc3e82cdaf69448c94af20791225d5a550c98a7207a0fe4cc8d931226a3afa16252c4a85f11623c48c52cb893328e9293126a59a1e22e2cc9389899e4a4d7)
(br 78
(k 7 17 0x20c6795912a2449c813667ab6254479461cc35858a9e29c898294a32fc2fc529262523d813cbf22626c1e45748333c2aa52a865584949ca96296c38792260a3079644aa94b4e445c9290f20d5b12922e5c4bf0be94b2463a93351cb3)
(k 8 22 0x95051d752ba19e3a9221342445f8cf166094aeaaaa9a3087909121448c878791221262f9292547d19210612355c1262144d8755554d1ae116878fa5885882468d94b19e19eb7922214554a38751ae588529923eafa12ab68a3972272093a4a4c571272624534591691844c4625390e445cb88d74a4910a2292494a69391e451c6b92326243c950910915248113112ace88793f0cf28e24c8981ca461265b92221424531166ae84a84997e33c408851f42b218452d652a2aa8aaad243ca517116d56c3e83d0fe294c91b415b2c55d15d51c57539098852956ae9870b1053aba50c5c90626d5b1390b120cbf5546b849428c4da624e55d3241021844948daa21d433c390812dd5d05b95b0ea26a4e4cf5748b9310da5b58903aaba57c8b9920c666d2924406d22c518a50fa8782aca551c950ad94334622c33d230cf4d4a3867a7eae8574bf1ae4cc89af645cbe9296745d)))
(br 139
(k 7 20 0x2fc5c48b2442fcb109a97e29a149204ad1914d40e44f24433ca50b117e4e8568b893a2c817e378a522c990b11162fc630810bf1024c8daaa85685b54b226aa841afa25c4697213f262b889714a4a8296409724c45687917e2949a96629e0c2c88992f42e428cb10b89664cca89612e656d4b13533d0f05ea621cc5992735c4c45285189f96b1464597e25c2fc2c23aa9e5989a8f20a74d4a892952c22c53c811228984d55d2c4c9)
(br 94
(k 8 20 0x9509544c9f81fc9f8b2a4e28c4ea465f84a89e25c911ae29c1ae0bf5c415a9192958450d3f0f49c8972449b0ad10454c0dd351161fc4e9560d715a5e48b01f92228cbf14e30891855caeb2623ca293f0634cc919024a4b30a8966252146234754e44e45905113528a40a1e2a256824abe889a3240859ac21257104daf228c1ac67aa606e9a8bf27e23c912e41ae4090f2e21161ac3683faa628c6789c90f1d40f43aae24a4911831ae3085f9454fc2fc41a6a2fa4e4b48655753108109b4d40e65d49184b07d4fc8b12ea3825d472ac11ea794343c26cd710f28cb1)
(k 8 25 0x8889889890253c9f91308d08d28c26251881132b886b14a0a30da22623447820d8328c610495b553040aa63c95a648950a9a960929195b454d5b1195c4308da51840a265c85c829eb69720da56a220898ea5697328e2e43587910e254a68c22744fc9909933c24c6349928e1465c93f11a27e4e902bd85c4a313911348c5c5252655d1190a21555b4a6889a8e5ca9225218413a338d7524bf08d06b0a5a2244d290ad0fc288469292ba5399221ca689d19e9a966136294559223260ea28c24a106898ea4d44a46b2b41f88514a24a44cb69321442641d4ad574c9292149204cf0e22dc2949122c44c26c9109b13151cbf1562e4b1))))
(br 137
(br 103
(k 8 18 0x1b42d88d06b0a38f60fa35872235192643196616622e3a81b45685910a4093220c4e9362c42f649c9b2442321ecb30991ac06b2e48126c41822e159363169388724449c49d4723229c879625e80b7ad64d84d8b32b5172042f25c49109b13a5897a9a824e292ada3226c990f64449a9262ac15b03d93a8c9324d45848d2cc498ab2221c43e83d89310628cad1622440f214c569a724a5ad3510a2f48b859a4e4d93e1231e44dc949220275715bc912d207a4e45990624a4bd474d409d1e42c9361252524bc9b51cb8ada2ce2f6978ab13916c3589317f52c518fe0910f24d9251262cc3596b12519c9f13724a51c4fabe2721fd3312527226a518b343c28e498c592243c43ca315b4e42cc9b49cd1)
(k 7 14 0x7d4a44c9232ba1924d4c0868aa65c4a095d292a684a4688da24ca38950f628e264204d12f4a7068a462fc5b9332740389924e53313a6894a14728224e4d43d9191023099211a5c95d08d0b94d44654729c4cc3587b11a4e899825e31a6615b51c97a524e9a2598b384f9672f4a48990d160c3441f4c928e2f5290c928c52864a662acb1))
(br 141
(k 7 17 0x13412e4d97a24c2f8a500fa5893f06b162244bd48c9a8358d12fc9b1ae0a726c6b90604897a9195314a4d54309b24d470a70d104d9a24984d84d9a2588b392aa685391a2b41624d97a9481b4d14cc0bf0f2918949620592f53f10217a2555109f97e2f51703a97a5393617e998589262649d06d1171722f410a3d9a2538d709f17a45c68868aaa19298a522941ec4f9262c4a3)
(k 8 18 0x67843caa8c61ec52ccf49c45849c4584726a18ccf46413133d272344d52908d0c629a9a8952920c65f82d90f29a5c82155b27252c4d4468979929389d11c11cd124c2a6534c926a2965c8979a253829c3449d18c29c8d09d27d170bd043172588998da1363d84a8ea05f4a443caa8c611a4cc878bf264b304322c4a47f0298aa92722e2b4a589c8372f55b26c4f94f14b12f2969388b02e47917a274750792b4aa83a94627c9b1312341724d8a515a22c4e931146565192cccf0266648f21925f8d12cc252648711222dc9b9162524e88792a11a464ad94351c3449b0b30998b3af643ca79669794b1166781e4b327c589261220ad192318369229a89a8fe266588710ad26c1224d85191a1462b4878d626a5887133c2f46784cc99192554b312a26c58a320f6a394e918ab))))))))))
(br 135
(br 96
(br 156
(br 149
(br 110
(k 2 2 0xa8913)
(br 94
(k 6 13 0x54a6a35cbb025c892cc791254f42cd2325e0872625d4a123e4f49789e9766988f8a725e4f45d9562862be9e88727648ca696b26a27aa9a160d3a6a564a6a668985d9131ae34d1b)
(br 158
(k 7 18 0x11b5dc590b30ad831aa6bba16688c92aa35c5b4adab28884ccb318a0d15dc8b1f415ead9592f25392728a19f05f15e408439524cc6b94e10e4cc8315b16415942c5d2d248c979553453105995b32268c998a74c434c8b13e2a44e93216d28418e0de24c638872cd0b5c43b8bba460f22b26b9230b33245c91b2042bc9f00f5592ca859a292913)
(k 8 22 0x2a610b56cb306b8be1424198314e4942a46347d13ea681e98330e172999412cc286ac8b91a2ba90e14f1f4999411e428207b2cc698cf0fa4cca71410fa4455b1721769290eb385393328231c4d46b8b90bca9a31c6892521d8d0f229ad6a9613a2ac15e988a2a7662a5e02c8628a513236a9a6b4408a9266ad8d08285c1534534b314d19e6984e9569a899a4a8985d11102cd112464bc2e53504b2746b52c6990b1671334d4679410499666281493a2662651b159152222629561562cd830c534c59d7502285994e368c752c9d81424ea2297867a4a1722850b21c13a0ba998cf17242c5090e8c88f8a092f46499a9a026559296369661722651f05c9252cc4ca1633c688a11673141b46885a19e978f223214d4d4628a91413453344d6d))))
(br 154
(br 110
(k 2 2 0x8d913)
(br 137
(k 8 17 0x23c9314b2da558a68fa09315231c4ecb31b43e89d34228229c549063451f02e8b30a9344a088f2743087d29a2e44ec0b3534274a3282bc8b91b42745d09d2ac5347d29c2f65996d2760b42aa9d9a12742146849d07d49cab0ba504894cc55415625a9e504b38b885594e52c24c634a59532ac8b09d344a0a8e0348417049d1c1534a0a66628274154a39a252c3e95634c49851a9a2663441e47d31ccf0b6a662ee5bc9d04eada2c2a39692969d8e594f16d4ecc50ab1614ec584a58c694b1616144e94e53c47c5649d2c25593b4cc5a4c569c2d650847a822b2a1ae22b2286a09471261ec34d7b13352ccf47411d2847f14e04e956d08bc9a2142554bc87d0f2e09274cc2964e8b6af254d4702cc3ea8e538bc8794cd8d04f23e11631c53a6623e6991207d34ca994b33cbd)
(k 8 22 0x28ca98d128e8d803194e2f9250d65d8a31423445c90e17a5794f1a69984391e17b34e22c34cbd21c4e95315659857a460b92820bb21ca70a75ac6881e53b48c5ccb6a168f8438b9b222e42256d0b885990b4ccc990e2ecb594147442c792a6a7829c5e8a10fa8f8d146c2f62ec4cd0b2ae34c9191b4744cc3695f0b353d6d49559053cb32f65ad3328e33c53c6d4c296909d5b533276634bf89991d2e42bc9daca17a4ec6899e17223a688b342d5950c564b89431430a8a3a274858bd176598cf4942cd3b2aa1672cd23236a58578b98ab2cd2f)))
(br 159
(k 8 20 0x11b2461525d86998a34405ea165188a0a356cb3a3648c17c519a60d35649f08e94f34d3d042d4b27a27a699521749192611d34c5e93b4bc216519312ce5cc8d9a25384ecd32162ec6289e94e4bc8314f21617c53cd30549725da861a202ea2228cd6a62614c6879246594b694d42ca0834c564534d3ada2dada8bdae2296b4821d7156d0b53c5d5432460538a28594113a314d14741754ec0415d54f2865e50b18e59ca346422c9d94b4bc34d252cc46cd7)
(br 169
(k 7 21 0xb3855a5e9990b236132a18a2a9e4f44652722648c688296ca9130f4ac848dcb694a385c4a29bd42c918c94f434d410a5a1629c6d0bd0bd51c9f0cf27a59c898a73444f417c438a342c919412742cc8989d282638ac9ae92835d3324614e8da2200555c4b095142d3d296594b349427a21cb32862a4d30b34cc9d853a362f4604d7044533246598bd4bc50d1363417a8990b24e52c9d92f23648c9993d5344ccdd)
(k 8 18 0x43ab65dc52d4f2cd33067a3a0fa8f856d1d0a952ca3a66146b5a261134cd1b1472325643188c9134752509308ea26b5831454a26a591e3741521668f94311e2e45048e94e998558a70bf9566285591618a67833d1d28d1305195244c3154319e918858478652365a4a32e617b42c832821464592f11d4ec6349e85485596e29d1d0a333c2b6b598a0c74743e8a320c474549168988e91116e2a43294307a0aa0ea1e8448fa22628c9d2844956911d5049788ea76598dd5c4d111305ba3e688d30a333c6b8b89660fe53859a165e8bb)))))
(br 136
(br 110
(k 6 12 0x1434ac9389d02cc93116438a892a12e64cc094e14ea584a96e8585d45ba161669596210b12e5996b13e5191b)
(br 142
(k 8 17 0x24a98817c22c9518142cb311f28c2a4ab4cc8d842c9194e50c56c48d6729e47d3308314e23e6993e2a25a453c21d672625a45a4db95f3262b2c09461169782845caa26653d4cca583aa465984594b1a642cc74fc53c46425421cb89668595518953d670b364469c5d8cf15631285a7a28e53c2cd332aa6451f1332964954325e1924bcd318746d35034c2b68c96729e47c4e8972cd3318e9f9232e213314b53d3f11e5ad0b5d4314918b917d13d1e45093505f5815658d1528583c8a346cd1)
(br 158
(k 8 20 0x2eeab90b0a992b2ee4fc46c9592e12e27d994cc4ad4124a12e8b892ae22ee9aaa218a54411eba92b4cc24aa8a1646c91a9621622e598bba562acc69230b916e2165dd51192a589990b12b45ca909d34dc903250b25456c8d84fca947c928a095509a958a088b9922e85ca6a2aa4eaa25d8a19235bc1e4ac9252aa1760f2688b912309a54b6e5bca58a99256a4236689236242a4998148b92e24c58911b172cca2e12a12a5c47d325450a1a2e0548655f42cca30b32ac3d87a01ea8634444afa8d96d14e0b42549a8d15042a44a9929982e4b30fa102a18cf2da91829c5d9666981a2be842ab26a4bc8699722b6254c92ea1e82d14e0e8a184f9a63444c4b30b30fe3145e53517d46c4d4d34cc2ec4fcd348c254c91741f42a4919532660ea5c92514e4d42cc988babe8bc8a214e648c742d81)
(br 78
(k 8 23 0x5095513f52c464bfa8a28a518b10288595949513f232c8868a822a292892855a8204aa569297128e4fc5954123648d5923227e52ca7a8a17122e4fd2523648c93919166518acb2214b112929192364ad671590a752d551192c56909f9a15448ca6a2ce28651c28663a8a505690d3899abe33d693324bd35059d994642664bdb12a55105392b12b2ad693322ccd15b428416f5b53327e8c92311751434aea13522453c5654327e54519151282cc88ca4a14f05992aa8a322b2ad84a9714946887a2321190854fcb3b062ac8b8b4a6a5c45496631422e8c94e3454504d52f162a88d12b248d550d4893a8a544a095546468aeabe8928a5ace56c1169989798a2cc2ed4b162959550a2ab65b42c5250faa1817cb345c4cc51a3e1595144d5253441445552f12b07d1352248746421d4b15528c15222c871665086b29d8d)
(k 8 17 0x1583d853a5e42a6650c4d54b0448c54ccc709e5988f849499a8a51ca1aa65c42d2598a592a9aa162b62aca90b294528652c5c8c54d46b92f46c918a09592ea46c48d4534424e2ea60d332cc4d4a91ae50cb88d323648cbb03448faeaa0852d75564c6849d3314e5d42324a9675045052f296a88a894b49457d354ac4d42ca5057546419e9a8b710234c859190bb1464a94e2564784d45c5754acc512b22ea182252b09518a34cbb1655e42323157531a21420d3507b514605250bb34d330892dc5d44653f2a6634928c89255142245c5454d50b2cc2cc2ad0b3447d)))))
(br 140
(br 192
(k 8 21 0x8f8bd09a8fa2f426a929750c1afa102ba8fa0cc8bd1f4d698d24a5455b0da15b1b56d4bcb30b347c2da2f53525e20cada369982cc7d1351332cc4cc9a8fa538bd23e6985d4ac8890aca6659cbd2ec2e8599262b6628b39351ac33c7711e30a3691b23ea1854c12e40ace1e4b318a32460d6d08b90623cb69250b309288921c1ca6ab397a098946beaea166aca1624a0ca8f65988b07b0b328625eb399d34e64c5a5254fd7b2d608950c6551f09f29cb08ad83d94359d7b18a5d89f8a196628c4797a2ac56c112598f61665598e998a894714e2ae152b5a7e858286858a728c29d2f12a8ba3a2363141f457d1b1162ac554a1a3a0ab475474d44755b0c72da0c28e99e28e16662aa619e5ea260c727e10e9aa1644cdd)
(br 186
(br 74
(k 8 19 0x2cc0b345c9d2da1b4c68a08834745ec8f4cc8f8cf0a712e2c413253d4d14d07d3245b559504c6864a2e5d88f8ba00a1769d91f19e45c9798d2746ea561126381f40d6a0aa256c1ad1f25e958c719e498938bb2664c44cc54d1f17911f5345357d4ad4112b4bc8e9a609d91f0f64acb32a222c8519e2662cc25d93286276b988f8b334c4cd1711f0b3504998cf0ee4c52b2ec4c46e91f6953f099aa627c6791718e03e966a993f34ca309d93f2ccd28bb0b325c2cd670a79664ecb7a3a13f1ba594b330a5bca6a620a8a628e89d29a8b8c98c9b5e1664b81486489307ebd9312ec2e8429ba95a162664ad13)
(k 8 14 0x16621644c8931a61cb5a3a116958162a090b226598c72663e818d2b1668b86993322e54c8992b27c2164cd3f256b6859d4123e4cc21421cac92f13a44c6eaa659828c9d8c98a34cc988dd17322cbb25e31d3f05da6614685a2e1660c206f2b2a68c92ec8724e274978dd226958da09722c3141b56d0ada662824bc9598a3e98d2cc13a598d34fc23e59a3a09da663e85998a47444c8ea825b42ccb79a642cc70a310614642c4eca70873143c96625e958b145c31c42d2b37481))
(br 180
(k 8 17 0x14310b2cc16695844895b224c4bda1629e63827d450b353492a7e588528a18b328ccf92b45c13a3752b4d449c9d81664d53b2eca389589db224c463535126858b5a662568d9624a89d93110b49463459a6a1334fd4f09aa4a28655ca689910a29d0b1524ec2f68589a97a3756b14d10b594ad933326a7a56ac812a29cbe9662f4b695b1a6286166639534953314726650c31c8b8a7a869291d0b34fc4753142c1ba1532cc98976132548970b362cafa1631442ccf12556c50d334ac2a6859251321dcb783629a94e545332b651ca1a36b38a395311d0cfada5f48e8a3ad6534a716211d4ccc51330b318e428fa09e6782c4a91335bc534c52a645827a4a9a899a5649d13)
(br 162
(br 137
(k 5 11 0x638bc8a998a2e429e4e8a34cc2665396229a28c6104f33d351474942a499a562824cd27)
(k 8 19 0x1430a8aa65049393b2665981bd5329c8f89998e14e1dca086e9761753f06d2e417695854c951663e9170ad96651c56c5d2f42ec24a959332cc9d0cf14642c62a7e28645c8dafe1572ccb18930a395f276be91727e30a9aa165fcb082a50b5344945394614e4ad1b09d92b2cc8f91b2ed9113528624c4f8b733e2bc8d8a3374b104ec9a94e9f96b11f4cc478ad96623e6388faa649447c9a94d5cc4d54313b0c8a765fd7924a24aa08a1925266be8a8a9a05d6450b4ac24a959baac8a1845cbb0d650c494b32c29989a8a7a9a102ab95b28645c2cc5d855a2e9284798e28e9f8534b314e98a1614f42c535352a68f827c64422d794d4a985197a27e9894e4946394346c29e50d932ae49417aa09591934d4ab11f1ec2cc8b11f694166214478c76bc594ab29e15725c29d6b1750b13346c29e2a50b29a504d307714122e0cf11d3513e0ee648bd21c11b21c77172ac8dd0dd1262ac254772c4bb4ad67))
(k 8 15 0x17222e5ccb314e22ead859943176a784a94a1666389995b29e50d3f0a714d14a4a8b333a14e29a4a8b333ac889590204ea8242d2b1334fd7d05494e26637849cb3254bd02cd175945d1ba5885ad1d08d89daa6b694323a5351f262266928a798e28206b504bb1410de36847c4e92a858c290a14f4eca917b16b4ed4d12529e6ea56276b7ab22a617a2a46e8c6854a9a628cf4ac5182a4bd8bd12e1528b8adb16598a74cc4cc45a369784742865997a2544992e28c12a32a5e831da547429d4d25d0b1a60892ae534a728623e558b691d33a374b088ea86534b30b294e4ad1b08da5e53c988a7a562f4d32a4474a79172821a697ade23a28e42ca7a661dc4fcb30d35044cd432622168b84a8438a692a3689d159674a798d141664548bd22e3752b2ed67)))))
(br 152
(br 180
(br 110
(k 4 11 0x14e24e494a196652c47a1651c9d84acb31a29991b)
(br 94
(k 7 16 0x27a9a8b5a2e4ec9194f25651ca704c94e06a1c4a9286164bb13b35c2c451c5d9325443a8a716e5984a9a606bad60e2149432a42c47d07d2cc688910548ea4ac4eca70ba5084188f1ae2c8951232650b09189929ca18bb0ee35ccf05888729c6994306910e598ba8bb35c0a4950a728489)
(k 8 21 0x5998e4d56702c4892b2b885926a52d2b0ba9654ac324c728e48c1489926a4a856c891675e4b2a2e07a6884a84aa2e062428c70a74d4124b30951644d4148991540aa859a224e42c4a84aa46324a3a8a28605f1a20fa538d72248506890a348508896644d49502f8d12ca44aea5142665452b3245d1522561572cc590be9652b2958c91666f4b894f2ea072a092a0d71640724c97114a3249545c254c711b15614e859a20850a429c552a44d0591170a727ca79521f43322845908b94e505351a21d45848d92a0c92468b94f1a21c4a96f445c45c85a6622e5d82ea5622e4ec958cf1352ed230bb55c29c4f92b46c53cab2140d28b8d10954ac91aea1ea7a0b70bb296ba92a6140de518214874fca911e31c42c325170c9544918ab9522ae6996611b2d64386b31423648c8b94159d3513f35d1d027e5494e14eb3aa24d46385b9512ae598a88ea35c6d)))
(br 162
(k 8 23 0x24c45d714f49796b24651c6f54108bb1251ca09435f41f4859411d445c919472fa13440aca0d11f44098a17128417a9eaaa5485d81d4bd5549a82d1425043900faaa845d71284549329e93512401d1f53d1230725e83147d5057909e9410b135c4a90b1424c925164664264a897a0508de51c85850a464ca7a4d4690ba0992ec858da2821412f2314990b2958a10991414acbd0bd1a4639355345e446c51d0b2a4dd1ad08b90b0d329d7d1ad59434c9ea7e3e8589ba2a424c3750b31c2cc6d26a22e0a9254a88b30950be51c998a1ab6bc8da26a588dd534c9)
(br 186
(k 8 23 0x29a47453cbd24631c256544a6a9ead8dd0dd34417a16642d8f17948d1704aa9a50424e5994b29a166369236242dcab1a605b92ec49231a65e85e85e8b8a9a55453599624504952ec2aaa685eab65fc4a9a56b4cea5608155468829cad9510c5345554ad7d10b1768e8858ad96628c6253312b34cc71330bd5aca582ac51afa284918a894e2c51711731c1429588127a6948baf22545f4d1332d4829aa88a0a861766982ac6542d2b5640d32f4588a11460fa474b35648593d4fc8906f10b2045d92312a2861661669e9020fa228505af25452c9397a33236a5613d19e1b45ea5642cd11172168e85e93d21636a8ea7e2562ca6990b5642ec9f91705da2e12a95a862564fd0b34a3141665e9a2bc8959ba4c853cb385c55b12a8b8dd2cc45c45cbb24634ca70ad858a161dc7d05f5442cc45d712f29e85d8da2e229cdd4acc9)
(br 168
(k 8 18 0x2e9d526a0a75bc5d88e9a214e5e8b11025f559154248dd0a685eb7a328a10a7a7a4bc22e5e93514f13e9eb7a1e8c482cea789f0f44a8896f49fa3a10b285590cc93d42c6989ea56154ac84a0d16f4dd2a44aca79851babc86391708a0a9194509590418d72249513322e53c3d09f2044d4448a7952348598693453d09e853c872a4acb122546753f3528e8409ba42853ca19172ce13e8d844a4a0aca864946ea1668a3a26abc92b69453cac8811a93742662ed553026749a8dd3228e9b919d0698a5a36aaa3a2566eb121babc8256ac8693724488b9520f54d1b410a29e27d170f447c4d4a71352cc2148f92a18953c4f9528e88b8a74ac14e548bb2661662ed1730a4d54d08523a2e88f8a78a70b34d51d0a74ac475330bb2168b92f1b446c5952b374c9)
(k 8 19 0x2160ca59a7a494a68b110a25436850a3a37409442d3d0bb2c442d712f469829c29e10ac49231426a53d0f45346d0ab1768ea2e13d624d1165374a90750a1a7a5048f90b2c25549934a9f85e8588d117a4743d0da3753506d17a2a4c29351424f4d28d287a1526eaf2266266a691d1172824cca58c4a9e47cad89a8d30b72548511b0d32148598e15b50d3f4f42ccdd32417d1176247d2aa1746513d07d21415499152508aa97a24a17d48cb89351a6c497929aa084d429d4d1f49e9920da14e4cca119248c10ab8a168e8689252f2246a095569489)))))
(br 160
(br 142
(k 7 17 0x53449c344c514e598b392627e4d4a30b326a5588fad6c0853ac22862865ac558c510a5a4166b49612be9ea6a19e5e89e9a28983029aa8e56da513529a1672cd435440752ed172d29d82a24eca59474fcbb29e0bb45cbf9712b22e54313d44d750baa7e23e9a89aad226a89a462b2123226ac99929e9a89ead223e4cc4e9475d4d3)
(k 8 20 0x143176314c496b4ac0f244c6d06d5a44cc9591247c3e9a53320a5a66a19612e22968b8595434ac53d45058a666496d5f44bcceaa22d2314b917914314359d6925e33aac8a5a265e89192b2265446254b1516c431650c8b92b5a5992ae9ea6a09a1454ac5b976a6850c4ccb395332253caaa260cf5a4ac9892f25fc1432ad1311648c50cc59a6428bb4f44f55708919229cc8ad61124f4bc89eab25e96d0b311f08b14e8989191f50d6d0a71f46d4d4a6b021472da5e428e5eb028993d09a825d434ac07a1664ea5628d4b4f444d5b2deb4850c6b81bd272ccb584a92664ca9ad21ae6789ea6a5d8a584e8b91352ccbb0bb29c24e4ea7a2c41b4a681ea7a3c89e992a88b498b0e228c0af33d6923e9a823d431fc89825d692dca2a4606115454c2cc5528a5d8a9aa20aa148a994527e53d470cfa569382ad4318e0b32ed5322649c16633e4a976958d669a4a12b2f575))
(k 8 18 0x2b24cc0bd29c5789d0a72ad3d1ba23eaa8549169a88311f08f14b29d3d1ba08928c2988f8d613f2a46e94e8e85bd1d20c2848fab6858859672f62168b93f0eea194511f0a315952cb7852c8f5a454d2742c52c53850b0249c8fa669288f88ea166b833c2e85493a9a8830a92ea50d0b28a9585491f1350891355651d2560a31e44585390223a1945e9429281bd3d0da5946e92b0a74d4a942c4744485850b4d4a392f28a9d85653505ca4a4aca185395227abaa161528f92f4cc0524bc891464e84ad35314b3))))))
(br 105
(br 136
(br 84
(k 7 15 0xb310e25612f2629f93512f4ac2cc62ace438b3a8e47c46c46c4493511e2cc2153121c4fd4504f57491a7a53814eae89610b2ba5390e5ac939461763c856c298cb11e1bd3d11623e3184591b0931161e4479969789786615d2ce50d95306518ad8adab22b64f52b15b4bc0a329cb313123c38ace2b617659a8630622452ada0de29c3d88f07b2cc9597b2e48707910e28c6588b2ad33)
(k 8 23 0x4e82b4b48c910e488c510a63828d5127c59831d2b02ac449669a88b2ea166b49592322d222c590599161e43e9024e89f2845c84295905c85ca66274b89b10fa4285c99213aa089e8b493a1762747915a3255d0874d4929660a12144598e0c728c5392f2454512713a06b0392744d479284448bb1961674d495a661565c8648ad1462746f033c5f1065091611f0cf106958cb1722ed5d23aa088f80e47302e8558bb21646487146d989595e4d44ac5791a474b9214214215350e6248ae8c22246494e5985753d0cf0f229c21c3cab25088f9462749f08713e4881a320c8fa665fc23c859165084d0ab32c17cc931d39))
(br 140
(br 84
(k 8 20 0x13a2664a8b090e3225fd3106d28c2ce438b92a628c5094e27611b4fc98828abca16958958bb2eeb5ab227e14ea68bd28eb380873153f1122cca74bc50c97953059aa6b389da3a16b2ce5391b2c22745e88ea8623c87053a7e4bc8f9850ad59c5e8a51265188d8ada5e50cc725699aa20ea26642c08b3152f12f51c2f50b29e47d3f13f5c45b5535449ab020814d5130a712f17a4382cca744c5b4a88bd2a629498a6615e2c28995a23e42ca30a30a3a269a8bd18e8ea7212f4c43c895226216b398d145604515612a64c8538ac895a7610e99aa24d4c084a88e8bd4cca10a893b5658309a92ab08475594c42842850b10b4c4a30ac953256166b3a662ce4cd4f1323c84cc50a6a4acb88c544d69)
(k 8 17 0x29a6157909a174b68a88da4d44085987d0b315129c3e90a12f2cc578b717a39851d4525e9388e8c20b317a4fc42a821c4990b785b96f29ca10a164c285270f212a308895a45d93a040966369720a52ce5992b0205532cc95a5e0519669d91b2861465e85982cca3274bf88528629d5313e0a733d2b26a25e29ca78598a718a43867a4a51d672842da474a68bd2e2508a704085047d4d45b8a718a5085091627c5e93a0a12742754129a0cf266a09911e52b44c26aa696d32433ca691d08e90a59d3f0bd4ac23cad2e539))
(k 8 21 0xbb2cc4f84aa6a27a23617ca18a110e4bc9a92613d4741468da6a48c978478349468f94e0a711e4398a11f0a74f53508b24c9190b1353145fc9ea5e9595215263a62184c924a1e41025444c966504a992b0c515e22611ab689e95d56cb30a326a6584d4b32268e9532145389a89a8751764f46296621c4fd2f1712c28985091325e4f52b0a754ca909aaa2144b0a4a256494282494891428f87515224cc712f14f2865982cd4f1e418aa097a14228d3308919e2ce29a224a8a6623a539ad0bd644585130a74bca90c550413321c2f45d88d5647914e14118437a262569796623a09390230e4bc611744754f12f1bcc6840ada134a684091a5988e8ab1125c467a8242a6a2642843083097a24d252e5390167514bb0a72a4950a94bc1025387728d312a612f4ac89a7211a09557429d2f1963689c94618a8983e9132faa0a6a1832a49aa3a2166385192f09cace216314bd0a74bd3513f12a8e9724889d)))
(br 99
(br 84
(br 104
(k 7 22 0x4493a4189598a14c2f90b15b09526698a3e2b61065893901ecab27458ab207a2223c91f23a9e93115b2769781b4c505f42c588dd21cb303ba6a13a314b344c04f4b14ac9391b28652cb785525e8895b28e4e8888b142c27495014aaa89e4e93d2563755103a8b487a4aca89629891309d474cb11f23a0a8996444892d25750b0529352da25ccb042962234b323a47c419134f4a3)
(br 139
(k 7 15 0x574c784d0cb2f5312c431429a8c8bd2c42ec871192541bc5894652c2f53d5441622cd8f2fa04d2c44e902a28978bb4740bb2de42d3128a322a889d2c4979332969a813a5991915617727495a7a4c451a6627e2b89e8518b316265821cb32541cc7108da7a544832ec2a24398a8884ec2ec9f8672542f90b2ccc9)
(k 8 22 0xb313d28e4742c4c532cad95311111d32d4b12b44c21c27a4a88d90632c32c59a56106478418c68882544188f13d32d111674e489a3a2269a80ea4a95b2cc60ccb4c42229e9192c460c4392b2266486597a27232d4d15923a4d45856725e0f26284c48c9964ac598d1a7a19697898a3e23c68c5f0ab21c3880ce498a31120ce659661c44188f1421765684398a4f56d09315d0da1d42242ac85926d196616647cbb28a23c4c4b389332c9544424c6292b2a6ad91308883c976204b30ae2843a87123644c858ad3245315b07b23a286c192b09559d192965749c92f10b4f489824d134d456c24d133240ea42c958512cc2ec17c60c370f63a83a93e0eab784a92f144cb0588ea0f62cd3d20c1a3254b308db461c4629761ec5190e18d1118533)))
(br 156
(br 140
(k 6 18 0x859462b646c51c9285685587d27433c9d9022f53309d1840bd1e4ab314a68ba94a0a54cc8544c8594214647c6d06791f28444cc521643851a2214d0bda269994232d2f)
(k 8 22 0x2b644c528444bb234b313342c47cad0a594f0cb4ac3156723e8885f1ba44c910504b311a2447910212b57cad32a5c5251331ba25e28c418dd24433c62902495310599352144ac28a99a1620c9789329608322c8595628c8d8999ba8891328416667826a1603c84753d17d0b11a5991b11d44c42d1f0832ac1f45591b0c210a4750b14a234890892dca10da2260790d659a166480da2840f48d1870e49e956204578f20f2858a531405d0c52941c86299e8989711f0b4a6a359254ac26a89a4e28685819e89a6a47c25897222319560c520caf11e05591a9e9251251e48e8a326a29ea18ad8c64bc56c7d04798a57851a4e15618a2969a8c6294938295352351311325e4ad3b09591f15650d3d14627a4749d92756c56d4b0a30beb8a165993a17933c33c468b72ac478c525642c9103588302351317c3a8258754f4b310b18c42c7d274488b732cd1))
(br 162
(k 8 18 0x12525db724e13314b44c928f232d4127a1172a2b289727e494465892e21192cd410d24f444c3148c96927ea0a6a508bb15d24e25c5a55f0975449e81841f45b92a59859b32116678599020b3504a78c7a2e9389713323644d350cf2f5192c4059a26b49a209d504a68295e41c8690cb0b30f4a3842c9991b254c911a3144083e90b28442c590cb3446ea6204693a68ab20a196628ca123e12a858931761752cc2fac288da6a4e845c7d282a696214d12b274b10c89662044691313c3687b1bae0a3242842c9e9412c424a1964d4b38cf12e8c91f2da4e8204cb0cb3448f96d12a3ca662662322162da8c88f23e5649fa664e9420b34ccc9068a3e32d1b4442540d24d4a3ad25891f142344899410d119644c508b11e432498a4a02b49732c69216164b69250cb1e46791f44491)
(br 100
(k 3 6 0x1ba358af11e2c42c4a3)
(br 152
(k 4 8 0x9aaf2254b105219402a8a25e962b48a1)
(br 168
(br 88
(k 7 19 0x25410621c950de5d8810cb2f417a95a4e31a63d170bd5bd1911967417c43a6a24aae859a7a4e804a966bea321174658d274ae93d214448244ad3326344a85fc929412b45dc9d12aae84d49d5a41e55916f12a8c83c8cf4f42742749521511)
(k 8 20 0x224938610b7254ae9790a1a6653c32d6722e15624a5dca188bae24fd4b0a19965181b44ead228c418651ba4a9121755a4518770a30ab1acb38c532c490ab4bc8f92224e8c84a9195642325990212a3744642ac951ba534ae91d2844093d17f4d45b4692140cf2ad1111e11d464b319606d15a28c6591d26a4884890ab493b1190c2aca8204cd252765984ea3a46c8581751f06b23e21c2447b0be23e32c4b9534943b91d04f2cc2cc83274399562165b912214d10d123e23c4182bcd12825bc3444f24e12e8c96612652d1b02f90b3448913532c2746790b18a15615642d6914a2bd1115b2368e826a68a5622c62893146a092217513a17c41a560a66591f1ba5d81bc3a8d12cc558bb21479))
(k 7 13 0x4884f4ab5a4628958678b344c5651d1963c8162b48cb2ea4bd330419762ac8d899a3e0be658c624a02cd25285691640e42e8cb08e6889108b1a42ec598a12250b0a3043a5625c42ccf2ac348ac9760a2658dd15412a448692dd11)))))))
(br 87
(br 156
(br 104
(k 8 22 0x13319e1522fe0574fcae94e4d43c84732e1aca785386b68c1143caa622ca309e8f29583468dab648d4b13d17c22c9591e8581ac4955b24e29ccf16e898898245352ba4f431e4186d5b44d4c505f49ccf29e25c988c795342c10b294c50da8f24bc10642c9d2a29a84e98a67841a629583c91e55852c9d25619e2b69e82f916938a70958978ba5844599e266bd8bda8e9a89a84790a56c4f8a714a2b648c4bd2b274c513d09d23a2beada6651c4ac4594b2864cd2306626a2095215356c4ac9282152b27e256a9ab62b651c9fa622a48ea7a10a1e48726a26a4945fd2b23aac85645655b21c56ca304eb881f83cab22224944449d1722be0eca9ab6146b88a94f428d1d0792f42f44944e8cf03b2a6ada7a0768e93517427a23d2b23a2f5750f4076ad83ca3a4954b42c2964ad351434f412f5ed3524a6784ac9d14a27cad98a26651ca944cb3)
(br 94
(k 4 9 0x184c52161464e8ab2622a45d891)
(k 8 21 0x4c4b989329c6b8ac8bb08709e94b2ec5ba225485086e9762445499214e5c91306291635c928991725583583c8ab4f43251327c2222a4648b942c814ac5184cc4590e1ac8582e4bb564978810c905c922284a910233d1314605c99e171324c544c51824d335645d93e9a827ccf0a192b33d110812be4d4c908d08d2e4bb0888238de24e42c612e4a088b0fa294930648958cf505353142e43e88b29e2162e4a9a66314498bb464474205192642849a843811a43a564fd6d1355746e8aea7a0fca68ae850a6a1024699e2665345d9132168c8ae8cf29a4f4611322b644c8ca3a5c85152b2ba1162b644d2b0f625ea9a66266918a98ea27ea389a89a9468589994f12b4c44091d4f459c3c85ca962e29e9766490a1112665349a8c521c9391d13522231464a162568c84f44d53321c199474bc26a99919037a2222c4ca562847913548c56c9993d44ca9095a322569f888976142a98c5274b3)))
(br 84
(br 136
(k 8 20 0x1311261764f4b314f15b22c3d8369262ec2cd2b0e217641a664383309f9330b3266ac8d72ec9508caa23441ec23c9327a62c45d5b25e1fc2ec9d4cc4cca10bd9723448bace35c7911705c82552b29610e9a9172cc6b97623c2ccc94cca38998bb314274d150c1729987f1a22744acc51ae5586289985953f22e1cc9590652cbb1ae8d84a83d8bb2661768b8c514e5982755d4bd230950870872cc3c8de12a106959162b6a588f041aba254d10b32a63449a89e8954aca742c20c23c6289d42c6b86b97629cb1)
(k 8 19 0xc523d4f42c4a9162dc6e86b89881d5514cca192328e23a55d0b11d314b32362163144e92b2ac16298935236a29a224c0999665392f24646d31097aa28e9921ba12a5344d17a29c568b31ae5d85997244c4cc8b94f11e176959130bb2b64acb30730b329ec8a1609510b21c47a666442ed170b305c90eac85d8f23752b0bb14d29cb124ea88999510bb1535449509aa8aac91360421c4c4a711e2844acac9621762c44c95612a5988e8b11423c845d511432b69991b59c4cd135a423c314b34bd19))
(br 162
(k 8 20 0x1622e4368254b122c07d465412cc464811224289585c85daa68c9171222f49902ed3109897649c97a564594313e44c4ac1c4176598c556c6ea622624f89a88123642c51a3214d505132145052532404393d2e43088112a284b32144cc679462ac2e51b0b3122b49591672b228c58a320a109ea9e5c8952142cc8b42d1110b0469722549e96610a478d723226435cb109e9666482851917233c9e9254ac5e8f20318b926a5987116e4291b0fe2c4629131352acd10a19a22b21564cc9595b16910653c5588f236889a22ec4ad511132162ecb11e42ec9591711e2f4538b346449c4654127a2325e8b12649d)
(k 8 20 0xf428224ab49352261e861344148dd1322cab2222249612a2ae849cb3059a4a23c4191d34458862a361a252d0b08884bc632ccd10d11fc4d444418c689666784a8b10e44d46894f42c5ead21566285988d818cb35644d4ac9561462ad25345890ce9662ac344cf0632f5510b3056d114ac8e88f3449291b146166919130febcaba24c50c991763c85d9270ab1622864acb90b112b2e50b12b1165d93109985da363745091634447842d1728c4f992a88992440254bb1ac478cf15658a562f48b8a71332cd19))))
(br 156
(k 8 20 0x9a92b032e489414ac8b0c514e4386586ea7e54ca33242ba4f85913211d2ce244b92969a8f227410a4589594b1ba488b944427e2ba47ca7116296628a18f235d1112b2ba324912ce1ba28c29cc91ae2651d1112564cca792324ea996114b0c9244544488c90be20c870cb4442c28fab29a814e9f895a36888538c91ae519671ba989520475310a5444a92ea5048f94622c2e6a6a562829aa321121ba4743c8494794d46108221628ca58375532ba429354444641464f4464469351e4678de03127e4394e5751113d1449282948727a0ac9292723228c4d49293f0a3464471842829a9250a22a97212b0c4518514c40a33248ea6214b5c5412644740a34d5511351e46112b1468c85385386210e458368f208b4ac4aca88f228c9aa6688823a43a224646c488946989521334449d2cc21cbd)
(br 84
(br 136
(br 174
(k 7 12 0x1bc56c874f4b315529c6b80795853d0f46b8a725445cb92621532cc52d311512965653f13f57c2cc4acaaa968b899a6a5685c94f14f4d45651f256146aa88d9992b29880211e5b934a449555446d0598b94cc988a1a9647c544859474d51d)
(k 8 17 0x8321629e8f85899627e5994b0b911756c4f91f0e635ca783d8b332c565850b35b53305c95b4cd530cc8d74cc85a4e19613d45d4f23e29cc295318a23e4c53348c4cc4cd17296166a2899a8623e1335652b61445d770519592c29991f1432aa47c8da7a52cb58448ad02cc874ccb90b332c628de11b1595c51f18a2cca38ad0731664a94e45c6ba7ea888b8b895f2aa45c07b4cd3d0c553d77256615513224c53502ccb112aa88aaab2266a2859959059aa29594f0a345c53c999171175154b2b445c9591b27e48c1849d0614c46d0c1891b1a5189589f953246c6ab2165544a2a962748d0ac86b9174cd652461664c4a7a8a262464aca56be845c8caa6166a292328eb68a58b9a669a82253126a1594fd3347569))
(br 92
(k 5 7 0x4ac59d3321c4a82b5332365180c41c51b21ca706f15159d17)
(br 140
(k 8 17 0x3d87109a91637421d3f1912663756113f5656703748b4c49fb062361166589d166374b10b111b4c4a30b30714fc1c4b10b3144c086d1ba3c84595902d69891b18ac191629d2b098ab247533053aae50cb0966143564bd16b1594cd5303783094e9f850c9995b06f0c253a7e5c493b065181962c5310f22558315a8b86e87728e14e1ba51a6231455c989332cc45d431332164c495a3eb3aa218d56459c7116726a4a9810a1966b083755926a45c4c89a959254b8a6215a20c45cb31962a2c89811e44fc9a8c180b8ac8dea893510b59c8d8c2518528599334d4a38a214306f26a45cbd32c12a2f93a0de598dd2c569)
(k 7 13 0x4ec4a8a89331ba9581bd5145c12617c9503d1ba5384ec9590e5991627aa2821c8b1434fc4988ea460f8a58134b35446e8aa0fe2665392328647d1b07713522e538dd01bd3f0c4298992d24d4a29665188b84c91755ca186585987a2a81dc9546c0ee32ca89172aa1968d89a6054d0cb33eae81442f85532c8d97a374b1))))
(br 162
(k 8 18 0x5916126a3cad20cf12e9581a850c610fa4a8a32cc8b86799127e2cd3505f1160c2679960de08e4597a375190711664c9625c40cf4ac4fccb04592a59917464249710f24d46eaa212a06f2ae2461e4b9444b30b3256545350950a706d464a59724f44653545c254274b326a16288a8212a46432d4d4c432c13a8c9664f81664aa622625749e8cb1724d4b114d1ba30858838a6223e9aa820b32542ccb92ba15b2ccc88379729f93518a8899223211b4641615343ea3248d3f27a4a8b92648511713504594b2869a93f14d22e2c4a5996375313241969a85894b0a59332a228cba9960f241ad23146ba2e8885d45894b444b90991ba15b18a4593f13546ca88dd3245c87924a9584186f28e2560be658d23748f8d72f491)
(k 8 24 0x5a4458a723ea597513e1275a4858b70d2282b08b0a6a03ca6a31af258845caa92b52c4f91204cd3114629e4d49294b2a68b852d3104aa164d43594b2663151732c4fca5a8626627d1f098aba2343c85d1ba4952b3240f222464916196518a184d4cb099a56a1a9647c31649c6b2f22e5751ae4a88f93e889222cc5e919046cbd5d42a92529a0bd17d11649422d3f1ba2f45b92a0dc8b86f464ae9352745e4490951ba5a45e43282924a988888aa4484a84a9664449e95d26a2249890a13d4d48c8f213e5c825435aba47c3b93529a64962a8899))))))))
(br 141
(br 96
(br 136
(br 104
(k 8 20 0x24c32285a7a27d7109c90b01c81851d60caf1ba28444ca74ccca93d2e2498d70f63191f0bf23a21627a0be9c94221631a0d68595e3c88f9ba4989ca620a18f2284931834c4832aa142a28ea45c1fc2929ba5e42c4bd1f13915514758c8326e26e3b89b8b947d3d24e0461cc938af52c13a2253d0b1b3e9794e0a10ea29d3917224e073164939491271d45f274294af0c527c4197e0894cc2e97d2960892753528a13457c538da07b4e453a3a14e574a58998a12755b0fa2922243e8a392b2721946d0b6a668e98a2ba142ad8af2de4bc9b97d4f41335753915d4f51f44cab0ab09c9564e8aa94e15629c2acbf0c68585595d47c4cc0f49d27c2751713d35ca3)
(br 139
(k 7 14 0x3689d14b1312664ad5d1ae02e5270fe4d55b07f4cc5d09a5f97613a176274bf31a28c6b9621562b62b6254bf0b112aae9762847d0958559062ec9d172628538c92863144e89f0c5155262548e11334d4545432ec4dc9992f09f2bc17e5787714ead85fa62558bba5635d3d)
(br 99
(k 7 15 0x872260af51c49956b591627a588dd0b116742c448a11baae91f0284499060be62ab21065881424198a4ad3d06b59c978a48c913e11d2ba57a722bad9843b165f81745312a3145fa3e25e0932fc474c298a5dd391621928f84aca495d2ac5891f64c2845f55d2d2448ac93d106224aeb020da23a5086125e574a903a9264aa2614647c898a137533)
(br 149
(k 8 19 0x1354f53313d2725386b844d392a2538da2c444c5248c97129c5886f2745ac244a72260ab4e453a6615e226539262c44642fa9e98a3746b9761563846b86f0b5a3a29c6e8a12bc2ecb9a7eb491604591329c6d08b24451c5d8c55a47709e94e25c588af1ba13e898d720426622662ad2694a387925e6644cc439131ae2ae30eb494eb684e88e9515a4989352962668987933223eb697b674588ac82ad59274a587925e2c57d16b0c915e99a7a16513a999bd2d29c9520731511512bec1a66162c385495124eb58a897922c5a5a52ec2ec5792644c951132662661165395647c4f43e8a91ba35c47c9fab631a3b89f8b71523746b8462949389f8dd1ae4585393e5d827c9e8ab29c3e8b934d5d)
(k 8 17 0x7f07f174274251492445746d2ec9182fd330bf3845392620c1c235d3328c29c2fd3347457c21ca734c2aa4bc51c1b51f5749e8b109d134a709d13d4dc8b0bb13a47c64a661374c43253d2aa57448d671462ba2f6aca868e80de36a663144589b93306f59c52d5d2622c4a727a12a55462afa18a5743c8988c5216b4862a722e51d5246b9521f44749989982fca723e5d85daba13328d1357c5248b0698898b114c46458ada2ec4e99f57c29444cab1262545d82e855a3a5f8b129c44c4644755b1762262fcab16224ca70a7322aeb4e1bc1a744d331332ec69c9b8c624c588a322c1e49985594e52464a7a4f817e8591628e2ec9e8518a495d18c898319264a94eb88c084cc17643ad6be8c4a7a4e86d05314e0da4188b1764f56d08f8448ae2c45093129ca18b8a262ac4585c455b123253d57414b5a4ccad618a9c889a662ce3155128615529c4cd135751d2a535)))))
(br 133
(br 107
(k 3 5 0xae8bf1761769c917)
(br 95
(k 8 16 0x28c4753505188e8b8244c90a308e1b4524a693d59442a2e14219215e3a91d11cb1933028cc924430959594c705884293515d17658cb122ca48459028b95917491a621474cca1835839127494a30438752f22ac8b24a1426483a95f4cc934e449424a26aa49222383113b17491848ac64f4ac848c31591051b4e5bcc8afa375490792e424d711425651d0ac9421a75257d1ba5c4575694c40f46245d0da1f4b689d29a24a47d35063a8627e4d45184cae2508b8a620c7315910a28ea7268826aa39632549285da8a204649513024e519)
(br 161
(k 6 12 0x13b4955d0c734415e5e85484cca94fd590558a35644a8b727e1bcd10af45c1422dd1d13f2ec254c928e1469c91f4f4264928bd22e32445d3d2c483)
(k 8 18 0x18a156095474af34414668ae21a24c45b93d1464653f0a94d43449c8a12f44c468a2e12a1312f5231125888e8a928e3240ba688874e42a5190a91a25fc2c4c552452c9e8b12f42ec64a2e0bd2c46895957c494494629794e41a69f8d114927e45848aa658d31058a6264858a3223a51c5757115929a51c5e9a24e418cc91569a8928c50854c51756c11d1fc9195d5249d93326e51414668a4a0a33455f08e9a29f8a4ab219b23a48d6909f9763689fae22be4fc7506eb0668c0f411976518afa6651423a9f84c9ba4896313b13f2ca48c654952a4af8afa2e64a6227e28a2ac62a6a2042eca91928cace53867c58ca118e375310a11a24fc0d6ae98e1423c8519521069aa7204d59f195312a65d84d4a918e6484fc2ed351925396b13f544639394651f))))
(br 139
(k 5 19 0x5f9c211d56c2fd4926e0f29288311235c474b913148c528952ec9a8c91a229c998ab)
(br 137
(br 112
(k 1 0 0x0)
(br 140
(k 7 16 0x26a2642a49594e1261321f4c501fd35116558a929c2da55a9265429cbd07561c63a8e0ab4d45892b18e92825614e9a8c717a4fa8e69825e4e98e152958af93b13b2de69c2ad5f5a415255b562e5350a12f53313b09d2da29c648bd4d4a3)
(k 8 22 0x28aba1422fc51c9982848b25eb38558fa34c3098a17217f28431cab266184c50c52743157b14668971063b2a28eb4a9218a5389997a9c8a58a18a74e499a7a4ac524c9064ad24cc5a4c516216918a6442887934499a7a266a285587f15252c17e4384bc9396f346534bc9161166256b2ac308958fa1892acd10694ecc5146097aaa5a54d28e59c9d8bd0a396f09d28e534578c498ac7ad217e518b92ad3305398a2765bd3329a2f4bf9a60a29565385397a31c1745e8dd29a6885084f94e6984f8bd18e1a65345ea663082acd118a146998a71f51f4e44cc30eb38b68ae94d2dab98c90b4b1e2fc8733629a5b55512f61c29cbd2765dd3308313e16d554508a94cc5e85357334464a3e9c8b127aaca6a26637251c17a156638fe34c5b49dae68f94b1ba9c82ce9a8a71a69cad2272648b10a594351c9d94d2d228a939354f525)))
(k 7 31 0x4e420c59c29c1b51910657d3929a474929122449e87915e1f45885389d56414e4951924e4c97a254548c926211647c2c4a90fe25c5d8d70952f4e106b95227e8c9462ac2ac6e88317229c474a917ea488ea6a06d01b5472fd3f13a232a493d23a70835c53a7e9c8831462ac649311522f49a93e26246447d3328e4f4588c51062acc7053946688d3)))))
(br 105
(br 133
(k 7 20 0x928bd26e4e432cc70bd47c20d6b0638853255d09ca324c84494e13f4cc16e47417c13caa97f2ec9c91d21c1f86f0b39a34c4954fc21caf29c2bd7303149a90e62cbb8af0c9254a756c12a2620c928d7927a1cca70be0de17d3318a9f9961452f65d45b8272c38962dca30e653a3e1460259921069d94e23e59c9895b26e30a7e17c192538591bc5789910eae8998cb1e4a9)
(k 8 19 0xa70c51729989119218a29a2f4464a904893eb49120a1464c72569c84a49a922368494c09222be51ca48f6a284657129429492aba13931444c29cb715e2ac911461e45d89e8569462728988994e648564508b921c658628be47c2745184e4874f459c9893d23e998b48628ad15e4f4a4a666555929653852ca727aae8ae93319647c9b92b4bc14e2dc629121ed1316719247c5c8bb1e40934ac3c8a3184898a286293d14211d315311124384394644ca713d13d0ea9989eaaa27ea59762ad6b09f2d614e14a898570c29987509998a28ca18cb4fc21c29d330da44c3ca560c54ac9c8a72244f443aba1722244c4c91bc3151f1762995207922656844c6113127e544ba952272a28515131b42bc853148f89308c92f20c8f89799644c9d1131262746f31d11))
(br 93
(br 84
(br 136
(k 8 18 0x15a274a58274874fc8e95d0d74f4246a486d2be27ca313f1e4136274b113d2ba4a8c50f235c8b0a28f226e4a8b10de0da518a608b2b45744a9963146b8c229627a438910c522c52c951552c451a6a047d6b54c6b92a58c41847c564834ac2549e94b0b4906c188f8d754d3f12b1ae23ea98c6439230ae91f06f5ad3f1ae5188f94b09e90e13f2bea5ae2aea6a538c70b689d23a23e9e829a8648c950a72e4628ad09f10e31295885041a7e5c8c513f18a538314872be2ad1f0958c521c47c7954c2554906290e10e4a98eac89e89892a6581b46f039a864c53f13e47ca993528c254b11ae998528c915127a5546baba1122697d0891331ae9e91a33298815e9ea463269f851afa27a3d9511512fa32c6b91aa289488d27a2de2bd5b5b421c1e85111a48c3c89527460c2354b09a2aa52d6d04393632c4a933274294b11aeb483d85a54b14b5446326220c9193307f04aaa21e46d1511bca32b517)
(k 8 21 0x8fa6a27a6494e252a18d726e56429d4d0912e414439a3223e5889e86d1794c4cb1ba1314dc6294348c4a4aa85f5172860a719664a664dc4fcb389ea2e58a6219627e4dca746457c9fad627e4c494a3e35d5105ca662664a4cb0ee26c4596b27a27a1ed171334dc538c918a47428c538dd0cb11a1b45ea5252c12a264cb2964f46e992112439730bd23a9b88b96227a45c26637afaa1a6235d690658990bf94e374c913752c2c54309547c2555908f83d94e648dd28c132658a723e9e8874c55d047c6594e9f93317a31c9a88b13123aaea728589489192b5a48f94509ea5232c5c8894fc28a94a9257409197236a7e9c8dd14a2a2146146224a88f25c8650b952c5e85e893946658a593a374112148511ba48cad1331ba28d3d0dd0cb20c3286eaa22d22749b10a58a6a26a5744f857c9e94b2245756f5a49ca3a0ad07f27e27c52946b485191a2a62884da7a194588dd4c4e1))
(br 156
(k 7 19 0x13f0294bf24432c4e8f24c49593e2b4349c222485811612292a160fa9986b324948831963145689d31c2bc20c2fc998dd2444cca5912638e108b4d427e31c245532861e4919332fc448a313d384c895927d1116d133324568890e14ad1909f26429a28c469c252448919028c7908648c398530c2264538bf1b53f27a5c8bd)
(br 78
(k 8 17 0x12e45c24685a7e12b09f4d464444a7e26a27d3d1baa885253f22e27e375355142bea88972460deb7a3a70863ab22920c75243b94513e2922caaa22e1170d2a48a298e1e9295a426c3e8f215627a9985fa2e9a825d692546e85252b13e47c6383743488912a45879544524524c72ba4d53314913631a50c4d45255d5542257d0bf315510692341f47945c5d42889a97e06297ead89f48c2547b5145141965b4c5a8a2a2ad92b1128ba524882f8771461224f9c28883c83b8de266638950951c23087d1331c245885a4a29c44a3222e38499)
(br 162
(k 8 18 0xa19552e4b486d4451718e05fa2e4f46391f0f68899218e18a8ba6229a31d192562164c88b9c205f85f55cc92da1ec538e127c37432c368649174d408e648dd15a6394d256988991720953229a86598e29c4c8639924ad290a895a18a1332fcad296638588fa29c52d350639463685d4c714e0d62fc3e93717d4c46ba2e4a81ed1706397e52c58a622964dd3522c52c24ea49372ba5b422d550ad4a449d432fc3689526691a2212322ce1129175135234ae96d16d1b51124a4f92205924670949216264384970f6374bd)
(k 8 21 0x494a191f42c2ce8e8dd24a5d494877162a492b13e2862b431c6d26a0b684a97e56899abaa199f2ea1435755518a35d1708f8d7254a706b23e574aa8bf1620f49f09f87b0a515e36a2e1844f91a2668e85883589f2243d8a58bf15a9f8ba98a2b66b9163751110b2f427c1b53f062a925e94d02b4588ee8b88e97a47c2f49f2243145f1ba7082f48f89b24a0b126c4fccb15e8b8a70638dd15a4a436b2232c3b97e03f8b145c2f89aa7e47cc92d223a6394d15a3745e9292550b25627d31)))))
(br 84
(k 8 19 0x899461464bc9da521bc89162274628112949192222951324c46427c4ba2208c9d996058825a264f86f0fe4fc9d9962f88f8f61c209e8a6475312d20a6af87f09f44c978af444ab0a31561fc2fa169989b16909e86f50ca695b4a44a53526e2d29591d1294c413e6596232470a2e024c891464d848a860914c428d1d32c23a65a521224a498a3e2964dc2753d19628c26d1f4e50b04e83149d2953509a91f18a9ca9a67411a94a7a14a2455d28a27a4a4a6a3a1122946291f1b46ea260a8a62858c510b4a49988328a8b8ae95525657c42c524ac93a2c4268a34fc24c8d23a0794fc6d0a4a3a2748908f857a7a9fa722164fc5894a21612a8f92911f4bc6281e9629888f91d03aaba8592918ac2862825465a662c42951309b3144e50b2745b48989d23569444d1)
(br 156
(k 8 20 0x214bf574998afa4a13a13a9b87909ba62524928790be5f8558af14a23e2bc9f8a517e54c9d0a515e14a4e9260d614a4e9464d9a2059294cb06289d1126886894232c92a528583241461dcd10af1ac1f4474929a211d325312d2284bf0a414a5199624a52d290299424dca18be8596710e4bc9108104693a0c923ea694326636812236a9a2acc50b48c511f25e4296e1923689d04ea524cca693d12f13c3691f2ac890ada6a53479133374d144c2ac1465fa16087244c525213e1964b85784e91f18a43865aee528859920cb57c62a622266ea6613a2162fc214c50ba4d8971461b42742894a27e3c813a498a34fc5284d9ba5780999121ec958be2bc4b93a05f225295a49895668a22057d694444095117a4c485a668c8e1)
(k 8 20 0x8b85691d5a44695d1334fc4fcb49622944cc26cbea2e6291f1333751124a4c404711a2943685d06b374bf23e64864858a664952904295f4cc9b89b2d647d1142c13147c518cb16e14a17424c8d12710c2f8499290ea368dd2fc2ba519271ba1ba28d532550b14924a4d49489725e998c53447083742fa59417e23aba64a621642fc791334d425c64a5224e65a16344708988a4a7e5a46489394b2ba458628972628ba220578b716247c499373250b2b222e22e1a2648f614436858aba5b44ba223848510b1c28ca8a0af34413f124c59690f231456d5527a05227e948dd0f22255115d564d113f5142c51942c5748589722e116528518a4851a2e47d3f14a25618432ca54cc91097266156449420959369f8bf1562d25289734457422d33375111c24e84cd5d09aad214b53545344508b11923848c84cc6ea8a4747091921513))))))
(br 105
(br 153
(br 133
(br 96
(k 8 20 0x28e15f5ac5e97529a61c29a9e9595f449da74ac2be4f52b292b9827431c59a7a28d3912a2f5250488bb29d6714f1270c74948f27e6484aca593d17a9c93f4dc27a58d49272192b393f48c27e53c29c47b46495311392f46389ca6e8e83254944c16b24e898cf0a792723cab8ac99eb98a78a78b344c3f92b2dec38a794648c5e462a96325392ce4f49fa6a1492ce54c44c9c843ae6599351534dc8f02a59f05cca94e44f55d1595d45f15159c93854a26afa561561d4959160be0be262d3a569f85749b91eb78599831bc44c7f044c9b9422acc708729ccf4441592cc8e8bd53c28cc70c08a32c2a79474fc9a8baae61760bb33d594ac2f4b58b58cf4ac3588f2c611ea38c9146b38185351490c751c9591d17a13a2da8e8bd4e48f1491fc4e4cf44d19)
(br 156
(k 8 20 0x324558bb0ad11e2bc25689a324c4949251923142bc9d1966389917202fa6a4448e93d2e44c8474b928ebd8c709aa2664888aa628aae857d111734f48e88ea9e11a92888a5215e5bc4093b2be23ca29922647901729aa9e525132a651d1911902bca12928ca264e9660cf0ab19e52a2629c658c9262156518b92442e42324d4cf29a2563092944c29e9a95352c22c9d2ea4f49897a26e26e2e52b15352c538a78a790e5984ad112629e82cd1132c2cc4d561122252a68a50a51692cd11088b1e9595d44c23c9b8bd26a23229644d3523a5745ea9e11eaf94654829d6929a4c4918c788c92e57c98a5614eb98b99472cc5a43d8b344cdb)
(br 84
(k 8 17 0x79146409272562445085d57d10e988b912b4a48989aa9a4f413d0a728d310f2584c92ae53455c584ba9665dc2854d1554c44fd1d4a453c55d5926e23a21c55c55cb5a7e524b326e5544ac8f13f28d751835845942b29f97753c5eace8caa214624611a4ad4d14d13455c9d15129e28c6496114f5549713f474988bd4a49e898a920a155c8997513f2d68e84e850aceb08638e227e988bd46569053823ca72545d8c54c49e9570f2ae89b821c9106f2b4a3ace0a359d832e627e9582b5291764ac4ac871512baca8b39462ac4c55f0cb23ab785395eac857a9630e2bc14c870c951455a7a16614e5797711214ab795f44d11)
(k 8 24 0x6592b12b59c2844449a9120db27ab483151d2a222292961284aaaba06f1a459852142224390889422485a4a11642841fc4d495156ae8f212a545492744c88897212a64831c5e911244a6848b06565291674c42b24ba32222122a89292625a464b0229e32c1b68893a4a4988c9232ba88985e8c94d408f24455a22324c709d2626d812eb593a4a4649314ac28c4ad6b11e1428c96613512b36c4dd1112729689922102598da1222f4638b332c5ac649611192e49e864a6216644d11059ace51c9f97326e53c4f52b099464db21545))))
(br 137
(br 96
(br 154
(k 8 20 0x1430cf55451c172a39552be1568fb023029794b24ea092529a04e8c2c093d58451d4508eabe52c9395535e28ec78a909f5bd6918152433224eb498d152b594f2922baa294d4ac256558cf05993a57c1e9490da4f845a8a0cf2248c8872be2e5bd0678a718a4f8a59662d2958b917457c958af8a927c5a51d5ec5a4a2b4e88814d605a729c6055f276514c902848f2743f8b683ea3a558b912f1562c29d859b0e1fca70ab1a72761e58d0a784f94255a3a628508c7a825e45dd3b1a155459d6957416b1eca592b13a5087d15628c1ec8f1022e45399e1663144492b53431213a0f667ae651c47c6b05513a3f84489d174a12f539)
(k 7 19 0x19e564aaa3a0595741e42ad5929e8e8a92c228ea294d27a23a929551920d09615a4449732aa23ea0aba0a118a4599b29688823a9d8962accf4e45649504f93a8c98e29c56c54893854a224ec9d09d5749e94b02756b28e1f5112769c8cf0bea8e3252529a2325ea9222249caf93d1694749294d11919e4f4a6a8223a11e6792552c5054508f09391e14731ccf4444f4a4aae53d5d15927a5045058f2ae53ca69254e52b))
(br 156
(k 8 21 0x17a1e4db292324324a50a795e08d444a531436c314a527407514f2ac51ad26391914e2641568898a3244d4b90912f411f31c95a222e4a522422463c32c892ba47c6392b44409110e31c9ead22e45e949225810ab294b084894e5489a81529a912948578c717a214db14932452a9a2ca1841164acad8ab2a45cad226415210a5c91f25e30ac2222328234b4a22a589d861554172aa90218d2224e855a3a1743e8b917a8c84443a9612a4449920b947c8e84093a31e4c92f192a082343e9122524d48f8db2745ac6d8ada5e538bd14f4aca10990bd4645c8529124a447d611422824649d04ec9d1845c91f18a5484099225247c4e84e84e8db60c8face2ac3e88b444792cc4ac444184232574a38f649453966314a582998e4ed350c72ba27c3c90216b24e8888f4ac4d52928404e9669a95d284a488118a4a48909aaba23a2347914e5c8276508511e43e9250c24a418c912f44645052b264cf)
(k 8 22 0xa1099276ad9852cc07b2cca133c57ca9274244a51725342825646d1525840a72e4314c913a2648507d284444a92cc315af099152152a687f6844645c92929e13a36c95a4e1b64894d06d90a524489115bc2e48894f57432494a962222be628a72a55b08c9424a442949141244cf5141ec4d4314c92aa5988c99e524ad95d013ea296628aad9752ee42894922184db6040b34d46394226436c36c9a95d14e4645ac9d1320de5c96626a1b6ae89d1ec1428c91133d4515b19e05693a6385694514e6789918aae86d9352e4534c92444a412915657c8ea6a31cc502f95a4744e996514ae8a718f2be15e9596688818a22c890ab32c4a4b34d45155d6044ac568a728ea4815a44847a56295112aa514a693d23a2228c9811c45c82245691d2ba31d11172234911810a48da47446a226489495d26a57d612a569)))
(br 147
(k 6 16 0x11e0c92a65ad2f3062ec679660ada5e3044bcc95249b95f19ea5851a3e16628615aa4a96296658a1a5e47cc70c727c67c5a435b1e57c8f8cb4ac1255a48f2be33c5252f0cb17c8fa6a36d11)
(k 8 19 0x478a7053945112534648b928c4882cc9d23c11e2644493a13a9a989262282a6aee50c1ad4f047a3a2e44c45c8a7245510911450c25c8989122f862848d3b2e4a689913b23411e9d95a2ba1723c8960d648853448a7614e2ac5084f8ab2b44ec9169ca18be1565e81bca314e23c2b48907f1ec2593a05323c5dc5f1bd4c5b313553d3947c4bc27c979664dc32c59cb327a2ecbda7e33c28c978bb8a327c17259c792969584accf12c2ec55aa61352a46d0c517240829c9f4fc28c59c9eaee27a305952b2139256508bb33cc182f9562ee26a518d611d27255a5e52cb347c0f25494526e4fcaf0c50611564dd6325e52cc7069123057b065ad391d44e55f2522ac146565775144e52b1952bea89b621d1108fa724fc4b8408c2272a88a72565a43e86d13f1490f20753053f0ab4d4b309f9491e4246259464d45595231c4e4db0db4ac43a222f519))))
(br 133
(k 8 18 0x5d42653d13724429a4a93d53c4f55d24a1665d84794611627a44d5d0574d49f94f13211f26a3589aa265e8519520fa0dc49453d4928c495451250f22f817d3d21c61c9189944cb3045a2662848aea9c83052516126218292a961524e49286295d5244c53504aa6231c9a90a9e8574264a34c42b5451314e43c898a7a09593231d315ad7504f4c1494b08a944cc900a29296644c959531252f49aa72254b906791e08f22c07d4e55d44cb3045966378458aea26c3845a5616619e23c2cd1f262a58aea56182c1a4a16611e899528882455727e183585512d218314251857a269c8a2aa6948db)
(k 8 23 0x324304a688f22c53d2f2829c98a1410fa9c8c913aa380c94e46098a2e4a0a9e274aea922644e4a69711122a44e49d139182a4a3218a9e8a0a4a12b46428a9593a2445044ad193042e451c9ca8251535017d411729a949574cf0ada9216628aa68cf2c29aa528995112505555b4d4494b92522646d85751328c28d632864fc9593b27a505391352a4a89312328f91d050a6a2261694d55d2a652437a824fc52c8988f821cc514637a8213a504959490a34e4cf0c113a5d9662721824e4cf28a1964dd5123e638a914107514b21c15623c358adade9a875292898a599e6295d0cb0de4dcbb146458a585a5132741f44598260c31d2f0b32ed2525236d11)))
(br 96
(br 133
(k 8 19 0x8e84742443a97ea4844a3e5d4b49132566888e8c94f4a282a6958c893d2cca585356928e574a2a2627ae0a9292826e5f8b8a7a689352e61494749baba4ac2ba11662922325130488c513a899752be4f49b92b4cc5cc47c4e97e13a8e82fd6d6bc3242751d2ccd684597a059ae26894523e4ac7055d4f5254e419428c59811c589925f96312551c1925fa720915759d0c947c2449ca9a18a3065d4954ac7d0891921920ecb30b313917c5f8479920b34ac5f92a1e81e8bf1c40be254999662689ca3e9e84e4bf0bf3240f624cc92cc3251f28e4ac6d0a11465e82fca32566ea623845ccce864b1647c12a4783a96612644d2b23e113344b598a36899afa1220b34e49aa2615d5a4bea9247c5d4588ba9a29593a25651c64a4a1373448f8a4a4a58c99849a568e8458a337511)
(br 137
(k 8 18 0x4d4cf14512b192928d12ea5a4ae8284cf18a344a68bd4d5471c214612b1229a92f19e60ca08adada628bd24a9c851c5052b4645051717a5ac9795d1c25345053908b29606b17e4e9562c414cc509f25e33c4792614f14c4e48f4ac648b34d53302da4e8558b3314928bd4e464a6a2c4708525471924e51912f14628e4d45311e67ade05589d18a9c8b315228268a6a324a58e147c1624e45987f4cc4485583f88711e9996f1620ea3449314645c5a4a391916928e2668cada4593a0a1945292ae86b2aa52c5d33c0d61a2559552da2cc5d24a8f84589a0950ee2cc9304cc532ac288b33145ac55a3e2821568c8512746d133133274aa8c95f5110958c928ea08478478b490a648a91a21475a4a4a569a8b8a723853d)
(k 7 19 0x2962ba8e89d116888a498a47cbaa662c44cd192cc8b93b13322e11f15d314a087d29a599452624d49289d52c05f2749297510e889629584448f8c92b65994633c9e80d6628cf16223e59a224bc222575332fc2cd1727a4ecab)))
(br 156
(br 109
(k 1 0 0x0)
(br 137
(k 8 23 0x384166688e12a4648b48ad4448c86489a9a2384629290c91a2a68628689261a2449190b32847090a4584999e06d4444695b26a2ba2523683083799e8892226aa691914d3240da499521922a4514a09714448c966578998629a20c23444985082acbbae6ae98d6644484491688820493324708709534645b42cccf14a2d2a68bd0a515d33d111c24649eac60a123e33d11252ba8f21292562ba4d56923e1224ac67ae626a4bca094a0ea12c978a3a52599373444cc284309410b30af5b4d15a44cd5d10b15e21c488de266166689415dc11f2ac5105498a42c872945742ba4d8ea4d4a495529e42c9588913e2b42f88f1221a21b847a66184cf4444ac54a323849d)
(k 8 25 0x3061520a44da6e152478ab0d62cc5d459931134d104d192b5868a664950b10b4eca18859963848c89b8a4a662665b48e95d5d4166baaa637454ccb2868882a25986881f4c92453113a85885a6a262508a88d1122284a1a3a1929482754926a574524baa661a29f89996b28253d5314950c6e89994332d111c21928c97e0d104e89114926e8e9a25f93115517e94828cb58792444599214a928a942c8cb224ac4cc959490aea1623a51c5ad732c647c9d26210b4acb890a14942d3311d32cd125227e524ae92b29e549431c29e832633ca09192cc508dd4452f)))
(br 84
(br 180
(k 8 18 0x4ac9494d28a324b595d2624f49a91d2164641629882ed2b262524336a7a966b453c6595611e12a95b060951bcb1444524ae9472d64d5130adaea2aa9a98323a948e1089a5654c9493b23a8ca662525548589fa9210b44cc911324442d3508899626c9f09d18a4d49d95b11a222859551ba514a6a5625242d3d1c20914d464aa20c90b12ea9589142c574a31ba989a20255312c50b044a262b644cb319650d2913a14d42c4ac448859629e89d3448e8e12321132be9984db06266b787f4442864ad112ed17)
(k 8 19 0x2bd0b27e9894f25238452c28e6594f23e4dd334440a119268917162988588524b3286998a49334c428d3f17606651d61456a6652c4ea9e27e8f850a2e888e15741494f4324a5a3a2b60b15ccb34a413d21c4a9a228ca10b126e534b584f4d14acad8cb0d128c192ad9732aa13c658d110e0c92ccb145d3142c07523a2450b28628c4f933344648269628f94f1c214f0474a3a9e5cc2f95f23ec992f4ccb30cb216bb82565d8de9fa22a88054d752ccbbaa24c5334449793b46434446432458a52384274649632ea4acbba225988913529513))
(br 162
(k 8 16 0x4c49491742c45d492c4928a12260349964b88b15e2922c885a7e22667832d6d1b642c2ed3314b2664589986d6352944444c33d293447084dd0b09981f55d4c50b2fc4dc8f23e4eca192b29a44c6e992058a269489487d4c42c8ae846a5211a5083c962888588954642c4811c21714a4598e12565449891f0b3444d1056d3142c8b82cd33444252498b127a898db32485089a6a544c491f2161a432c23c9f8c210b33c6d8de22c2c49707962451cd11491642164cc6924a15d1a549102344b344415a59933122166266508914445d91f27e4ec6d8ba91742c44d414a42264acb30c9a2633c2cd5b2762ec9589727e58a323849d)
(br 140
(k 3 5 0x166998bb1754ad11)
(br 78
(k 8 22 0x26694833c11e678de0de528dd18a488b31510f23422544bca51bcb11552fa2341c88f0348d623d5d0dd2aa2c8c522c2921bc2ec378b714aae8dd24492836d551ba44c8b14111ad48379422cc890c22da0d21bc0d6374490a4a2e3c828ae248b2a06f1e4b102546f1e5251612921641fc5997133a22e348de0cf13362caaa924583c8598691bc4748b24a50aba19e54465828d5112a2848b0de36c891610cb1b6254899120e45983492b2ea44c6d9420be4d41883d1e42c84d5612aa32cd4991282494248710b2588c2b48998bf94f2da8ba528880fe2ee1e46ea661661e44799e28e2ca22244aa827d112246293d052d6944535089474a8aba47c8b92902923a25251c55d2b0a14744909a8b154431456cb35242928893d26a1e8f2252494899121122ca16688e1)
(k 7 17 0x1430971ac478c5252658ab12b15e23c5f91f4cc67a9619212b2ec8d13f11a6583591f11e3146d08fa668eaea0cf27ea18a126623c518b297ec18dd44429219237456aba988ae8d62629291d0cb11e19e45925296256aaa221928f8888bf28432c4dd334a412a8e96d0a52fc32433c5d4945ad31169534534529352621752944a46d19ec691a374d11c28588b933252978db)))))))))))
(br 113
(br 132
(br 105
(br 110
(k 8 17 0x26e17e26e55d390ea564a5aaa137504a29615fc1325fa6228e4ec57816a48a6252d4d139122bf8a38ea26e1495354358d271372864c533098a924dd0b021d432142cc5a8d20f63b84a8f20872a45c93916a2dd3705b90e658438770911a414a489960f612a6593e2724197e8b8295311314e46288b8bf2b29b9334440ea5a88d18a1743584115e0774ec2bc7f28610651c52a2227cac80c470943152c1852a222d427670b224cd7128a5182a48319e1d45b8e22722e493a6216a224554b914a4883889f09d93e8881c84b912184889221712645a8b924e514aaa622629c81c53b20c445592fd25)
(br 139
(br 166
(k 8 16 0x46a620cb0bb2253104693208e32cb9036881264608e2292268a394526e5547d67cbf063d492d65b4948a497567c2ecb9192a187d25409552444a6e50450d291494e49389da9e1794ec2ba5ca92282658b588d0da2dca308d28e694a090e0895bca3afa2a264a62b38225412c20408da5a86782090a35a268cb2e41043d13e2fc4704d1c42e48d0b51721552244f8ceaf24685b84499e27c4d0895042ec5f8ca0a3972469a51c411233c5f9272bea4afa0e264a621720cf2a4b71ac4c44c444b5a16a208fa2c20d61a41bccb1225b89f0b91f41f4bf25513)
(br 170
(k 8 17 0x2e410e314a905498a2dc9707f2e4a305cb025f8628628cb2a5130524c544c5c91b246b782cc5293b4dc648990a510a958c112b1375f4514bf2e41826289ca82898af85bc9f2be8985957d0a5166628be9465456729e12b222be9571726784bb3a17d25c9c97e988fa0b706b244245232522049c996302a492a2822ce988b68b683156d2865f9132ec59c349315bc2fc3489125d4901132256f1a45da922ae5c8a35f424450c775cc2ec09b1569b93e2fc5d9430a31769598a13744c294bf2e409b124348b93153144444c17e4ba22524398bb09f2ae33d2b29e9d813e62a92444a890a46819eba9734c419e9d94729e55c888468a8a6ea4ace18a3c89da860369326584ec6d04dc3d1b4a099628a3e84891a1962c83f1765c83e8b62921dcc50a19728897e1372ae5c92915725242c225370fa36a9da6213b12932d3117e304c544d5d)
(k 8 15 0x26254c9193b29e4dc4ed430f2167141192988b3aaeb685f8b68c94c438b3a15d28cba9230f22cea098a1964449d8b909a2dace88544c26e6297915d44d8d1b4111262b695716d44c6d1376144dc3687a1724c44d5f42625f85b4b7972b383253144cb08504b917d2d4890b0a6ec68a0844a625a4648bf5743c84284face1e40da6587725c2145c99e22630425c510f25198a3e88985c87132c9516d0f22244a96916aa489585a42e5611dd3b2fa1a4b68898bf4c404d5456d09bada4484b98a0b0a563b8c16742469b891266c695d1374ed4914913128c8993b21418a8984482fd8d2e5370c52262e56d0c90c5225314448d)))
(br 103
(br 137
(k 8 15 0x85089534aa92517b1974ac5356727226c6289f2bc5ad3b04f87d0a68fa5aa4a2140815343e89c9465a91211a5b89895e13e2bc7104d8ca11a449522ce04f4949889ab4220c948ee14e5b82982793b19c5b848a365785789d91a959721461821644c91a27c296a29522923055d3154708903496a2bc60a9228e1064ed4518d07546c4ed295549a8276c69492352b2e42e51105790a52425654a220a308527c890f226457afa2d60ae9d91a62a6e18a0b2125314a09311f444419d255b52b1491d452d5d0af2224893918f5344c45c94959d27)
(k 8 17 0x1412aa1320762ae389493140d629e5fada5ca8e2da93a56574a685f8b516d2ae1462a58308d564182a595911aa295d09d9465f98a5344ec444a693552cb94dc18c3b8a585a97e53c9f044a6e9c92b24e98a3603b93e5f85d1524dc9986b09da960bf27c51c2444f8c52fca4a56498498a360c24e5f8b613b1cc27d370610e6136a590e13c2e8a38931ac770b507d30462ab2262262a595e8da4a12b2344956d2ba4c4a589288d1111065dc22246d7d31a4a45195e4ed5511b11a3a85dc938af5b4235451574945642a493aae2bd7d4ac18248aba09931444a729b816eb8a6e26e9c894906a6846846a9a14921c8512b594214a689a4ec4ac5c95e0d6236439270af4ac7d06292e29c52ca91743147953d0b))
(br 147
(k 8 15 0x888c9088a261115a4bb26e236292988b4a161326293b4ac6491a1464c58510b1132161129589597215e62885ac63389885b2ec9c853992b68505651765242ec4889c8bb134891652bc156244b714742cb90a8a62262b28752c24ec7d161075099a265d8a3922a49391921f49553428c28ea6aae634b499130a5b4b0844d4d147244b90af3155d14721614646c4892b0ae98aac8bb2bc1465a44895e216af91e2162224786283c843972a393916a2ecaf44c2cc5745795f18aac94b2569d857446ab2534a594f54c1465394b25c28e52c59a1614b68c1dd8f08894744c44c954ac68d8357c2242247d089185590d7ab2a983247722254c184af28cb715922226229295849ac685859a7631a0a52cacf8b52446283e94b1344442dca58ee2cc9d88725633a8e08b2449d92b4e45a4bb2fd25)
(br 91
(k 8 17 0x5645249292e1024a460925112444611252a42aa5c93544c2aa98838a4a0a921c890af13e91844a362365ccab92b09a9452e51314526288888ac20c232c44821c8342c5784d14f48d251f57d0b512a2bc48ca5972172928128e21315e409a4a8c128a1c4b081351b2e4495796345a8a28a2972a8827c912247d05cb024a4b085792915f5144c49355c515731452aa2965c92332c2e4a5a2214b13c1ac5c92ea482fd0b24630294a4a36ada0a094b28e8d9290af196899721c4a49450870b932c5bc5f9262bd2508512632c4947d22457c51c859131842e551246216948928b92242465c8c932c5d5740894c41129897227294947044a62a4a2615e4a50b0aaa962fc6595f19227c99a4a0408891664a8c1634134b9060941634610aa92ada8c088928e928aa8610e26c4649251225c470af211211a548bf172325311392e251d5146d4d)
(k 8 16 0x16b17d2da28e27d5d55452d2b2722765749ca8a28a15157424d6d04c9223084f0c6aa84c84f0cb294458b516d2449f08d0fa12e494af862a76b7a5615518a3e8aa92a524929294e52312928ea6819629b06126256245b304395e258c091129213d9f14953c4ad1314f27d470ae93e55c498f62beb5859c9131a314598a6848aba3d8a292514d4c46293e0fa27ca48a6a622ba6290613ebf8c084f8a884f8c261459d7b6058d19f52c24c6056729eaeaaa9d8498a385293e9d93948d1b04b2a22924944389295e276989132464441461f4974ac6713b292036b023094928aaa8a28a54448992907d2da22c972564185b4a497d52c4ac94a4a5145b424c7d25c911251220af20cc524644c94931099089245555740a34c4498951f4254b30c1314889494e50b))))))
(br 93
(br 110
(k 1 0 0x0)
(br 107
(k 8 23 0x912a22dc3149d046a56569412ba5349c93f04294d4c54345ca589f9432b64acbd96951c57a92146c085851712b0952149296e1fc4945798a8992907f0bf8b60f6a381e9472745fc7f2f22cd4903d93a2b428e9293128a544af2ba15e254855ec1432a2a49294fc429672be30d8f14345d23040a8e15134a2754928e91ae624a4ac988a68c544c948254851432a6a6a2e5b41a291929575650c307b4c41ed2324a4a4254b7125634a0826d3128257420d3f0ad11ab68a0931292a889594b70ca18988b725631e07a1fcb717e9f94b05b8b620cb584695e0b8b18b70b713a9f8f6cf92211a0910e45695651c5045d09d156234b71b152c54c9588124a12c8728c4fc2dd8d1515b44fd4105b4490c64685d4c4be8a08d12a22a2c68a0aea04096eba89b0b76944ca622a24884893a56846848c914955d5ed1f)
(br 139
(br 170
(k 8 19 0x6291f28cc929218a1e4bf05fa621e427d132c620c5191213129c4f8991492fc64a9a34413e0b621c892fe149534b744c3c829c6922251852829aa491f1dcb905c93146d110892524c4590b51a4bf0b92460d25f8ca0349112521d8a4a3e4ecbf1062e42fd1316e14a2e4899561562948996f2669198a0349123249591f252519232226891a09a4a447c2668f8afa261dc65d493125ac8d86911f53427695a8a4a48d2ca32d8d047c46d23524a0929234544545112d24fc9c965196bd8911115156d25412a91898891226534bf12305196a3497105d5511a4234890c6314bf0b53454900f4988d24089a14a12a91a822460a1a822081347f16a18c8105b2446297e34416aa08910b625c2549993f48c4396e8f81ecb515f246538870d125c5f9961232624e4bf2d22ac6351b2de28cb18a9444ad)
(k 7 18 0x24e56d49051d2711a5fa2609aba88501fd13192b193347c2756557c3449982742a23b9112fcb28854c46584e95d2ea898ab08d4cc94abe2d45b40d251ca1a221dc5853b27e5f89d866d31444a4a2632d2315f535450898bf4c45bcc6a9205b534939514ec4442fcb69852c21dc9d2ce5749598a2b42d4535451432fccb16717e16e4fd1347d41))
(br 143
(br 146
(k 8 18 0x9989f57cc913309993a4f95d0b75ed230a513e5a8554a528c2be4ccc921c5b5271392bc3242fa2bc8d09f274ae92e16a3b8578b551c1c42e8951460feae8324be8e228c9108d294b70b716a28c328ab089244439872b40c92443f8971c45183893e2d56d0998558c957cb70c927e2acc30c92a6a384c46b2d43293b49d4b0471231dca583441c4c90b42d43f12948cb713f0b50fd270918d249c3b9560c927ca990e36248ca395e8985dc1fcafa7616c1b8a312258c5792e61c19c3b94d51c11aaf8992f60ee488711c23149f0898ee2d42687087f48c6f1560f69383d89113a49c5581ec6316c2354721cbf)
(br 178
(k 4 8 0x5554b2265d428cbf15613e344224b72d54d)
(br 166
(k 7 16 0x9f855856a7e64c8da824cd131a256416a1c93306196aa08348ab44c44cd10810824889990ea585b4b52825189899225215aa092a1a24c44489d1332ac4882e4898d65a8234c9254324a327c25c3794718d28e4389f02693e5a97e0fe2dc2ac8d12e4ccaf)
(k 8 18 0x152304428314bf224294548a313e17e649722be68851c2e47089115e4b93e16719c4b13b12a2bc338c613e19c6f0f6044cc957c52cab28e2449f21c1725a8ee0b525c2ce9d8f6146a385189716a1dc9f1560991fc3790e5f8a08a091205b254a789b22622499a4610e64821c894c4488b514916a6896e46857c2ac5a9330bc44c452f216c4a96e12e9d8318224a89792962296e17eb383c89f89b2545b31e2cd230224b52265b8b30f64ec3708d17e1e41e45f8b61fc5188e0349564a4708a5a565b82706e11c3393b04530c5991e16e16e228a312e4ec618b351c16e9489927634a25c20cb7166318c32bc2fc18ccf9222362822ac5d4492a6bd99f1fc1fcaf0ab4cc548a321cad))))
(k 8 17 0x538aa8898c511e9296728627698898a524ac7b1961bc3188987313b27429c235a315a51c4953b11b15a224a38e118a1dd55125594495351a44ecb48b0a8aae80feaa95a65a460ee07729e4fd1b07744ca094d2dc2b49a8b30911dc234569565f88993148c15614113aaf8bf28e9a8c344c4c4314478bf44cae99248d11098949274ae85ba22192a690a23615f4949597e9da4e22611b174cb0cb48c1dc4e8a6a260a689d57ca894318a48c771328da924f8918919312344ad2512e5340ce438628bb8c5494478ab22649c5154f2ce27ea393148cbf12346caf)))))
(br 96
(br 146
(br 95
(br 100
(k 6 15 0x14416e24d3f24e26e8891f00dc8113aab9450921fc1fcb0ab2308fa194208710b309d294518952341f429d6d29a0551264ec7d2744d)
(k 8 19 0x28a28cad85ba960f69b8871161462dc43a2616e9184395e15e28d0b030af622c46c25caf48c24658c9b91a2f24794d13a0690ab2bcb284d16eaa8fa5c53f13f09312308d5545ba7e1ad1b116a385199e1b7554b1832a7628e306aa9772764dc91a7e24611a26e369230ec2785ba8e2057b47c09e15f51d1f5ec4b86342c830ab8b69462d4a697d52d2701eaf215625c5287d13a14a3b8af1c42085783e8a24a8a381caca5c86503955406d5555d1710ee3844b91a2545554b4a4910af123234234632be0fa5b8ab16d4a425d3b0611572224b94b2760ce85a6e0a716e3994b16f4dc6d0a72962ac5189733c4fc55d372762464b93a26e137674910c512d274ac0ab93a34afa0c519c03d264675545289d2da0b719c4096a132288aa8aa96a2aabe88b20c7d12232216e4e92a2ca1344892919539))
(k 8 17 0x4ba164ed590870a389b44d2312728d1f1650535472d451d2314712eaea3e4ac9ca962960518ab98aaaa9656491891a262da5aa3e5583e8afa2610e9b83a89d2265185a5131343694e0c952c2bc4a8499469b88704ac870bda72a58c905595e51a6e8589b94b4fc2752306114b1564ea2606b06b51d4b091a964a852cab28c25291a26106244b50aa94648cac82ba969c85992715318d2cc950ee09a3893f22628cc947cb70a308f85b8a38b71cd130a31ac4e5595549b89d24e5a89b92e0971469b89c91f2ac10b11a28c750eeb68250991349496a2fa4e88f8af24e08f2763e9291725aa262ca0b90b924e3a96a2f2bea8e4dc5588990626a5b470aaaa6825d3714529e55abaa584689d21ccf))
(br 104
(k 7 15 0x9592923e49cae82392e29a9c9910ba11a4aa6e2522568993324e4e48d9474d41461462724ba3e9b8ae8d62542551b0baaa84dd1b16d24e5f459c9485ba6a49d3744c8b88baaa29229aaa8b912926e89a3e11352c29a4a54b23e2265188fa166792713a3596a28a49c8b91f14b55523)
(br 98
(br 170
(k 8 15 0x5f91b22248c5bd3722e1461d4970ab11715e15e91a6e03d15e5284ca8a5f814b20cb74dc8b84b2342922bd1322246ccf5f412e33c750a312e958b19068f816e2353720c46c750958ab2bc6782dcab0872bc6d47c5244dca38971324184dd2b25248c9faf24e4bf13717e06d47ca293511f4dc8d08d4a43e8ceb6826e578cf11f44c8b93523641855c9fa2691812647c8d20c1f4992fc2924a491a3e2589489ba3e46c918bf4e41395051f2964d48d84fd3722e91816c579060fa4997e11728c9916412648d1f12e0a325d171d55d)
(k 8 18 0x17b27e49cab94325219e53cbd85bcaf1462ae2921649d94693889a9e1ccbf4ac4ac5188325c0832769b94329e5f85f88344d632462820898ce33c8b9232822a52b0cf11a41b1a0a26a56904b88594912e51cbf14b0ce679174ac2568985ba3648c1451708d51c83282be828e9b90626e0af2fca591a48c1dc469065a4a0a56b6a8a2da2bc918ea091a925b5350be859515414e416d123274bf26a236938bea2e9591f5942fc53ca3a6e17951d3514719c4dd3924e47d5d))
(br 92
(k 8 17 0xbf2822c62f216151d1f2e2614a196d52c58d4153405aa362928b906a2852c88913514912529b82f25fa6e52c2fd1b22e50d2b0b68612fca595d48c2562564cd4744c06120d372868d92729248d35057846a5616e99a6e26a9f84d49499e5a82da9599e1229b82fcb72524187546c1811849497e5f43a96548c14d2acaf09548c1e89492e0da5f8b283694b4a4b70b71521fc5b48d134594505291744a45b83a8fe4447d11111b4a59d09596e26e4686796a16e1849497ec6855c57d410730ba518b3af6948948ea2521858d22211aa4aba8f88993716a21c8d84892b08325cbf11f4cc3022a43e8ee444a345d55)
(k 7 15 0xea4689a5941d420c4d272a680b692948caf234518c947c538a191f5340da52446a6e24663497111324b281b56d13929694852497534634c906d29ab2a3e5b846c7f04cb1a57c9491a27e7089589ba364a48889c86107a166a6a3e23e1664ad8d27e524972dc0ee5b88d45cbf55425ca585b8932fc16d411066449193a1060919472223092b2ca4a55513a4e4275272fc4dcaa92e32535)))))
(br 87
(br 107
(br 133
(k 8 20 0x1321024e88f95a53412e22d9329a3445b913048a4a4c4262494a98dab68aba9aa5863caa94d55c24a11a8fa96bd98d6045252315718a3455d157545370992aea396913151453c18a5baae265390628b9062a4a33c9764c9c8911a22152b04ea5616e122aead62aebd846820525274234a995a5754904896d13a92a962ae49547059a3e9889b95d23ea68988b75445844aa8a098a8ab59a72fe172ab8a595d47c4c52511e898309612a23145f5314e56f0b916e1ccc084ca964e44e4a595a4c529)
(br 137
(k 7 13 0x57c4589597e29a0558f29293a234095344ab26248827c831564fcb906f2b4b714d0bdad6ab85b11654c4ad5f18c0f26056d2fa57424a3891a274988ae9726285744fca39371e424cd131433d5f5bc48c1bc4992306f27d4b27e22c7f)
(k 8 19 0xb92ad530c9a5611aae85b0612e4c516e57c3587f1ab326a889b0468b29792520922449f2e42747908d254b70b734424c6f1661471e44a830972628598d154c1362dc912da0ce2dcad09731410662aae0912dcb90c51722b49591a6783b89f14d1b427d9b25217d33d532ad4b1250345814945f89298a0b29565a52558431539137524a29510912d60b74945fb1a8fa7e27247c05b184afb023449b8a71225a4aea4a5157b0d624a31a9494728a4e40f22e44885c9a255a6e66c4954b55c2e4628d133a0b9166a586292e5684e956988b682355709115a2fa4ea962149c96e2cc25cbf0972962962ae569a22e4989393152b48c079314488b92ac4c4a596e0c6af81ad5f27d6f)))
(br 95
(br 147
(k 8 22 0x1355048889123e54459cb90afa7213559c8f8898b38b38a0a3ea6902644b8859a22c695a08f4452b049a82488a09725454908990b2b5610244952964e54959451c1328d94d2ae9a8be8b514d4d50b4c44c444c07a4ea164ec8f9571496349495aae8a098a2be15f5847107111f0631324ed4b13f57c2cc712b457d3913733a958988564956444681e8671c4912742569b93928e256a59311723082ac7d17213442ca58ced084e93b07d4ac2cc2451f52c9caca157256b098a928b38c52264c52308f84e95a9d88b092a76a389dae629aa59230c54acdd)
(br 143
(k 8 16 0x9885457111b51d3714b17d26285a725042b44c54757c2542ac439725341329193b2b42ae9594b122296a3859a3629637855c6324c4acab2345ec948a31512724a4c692a0da1f494a621312debd897272be8c6a9a1724a49f8a3a364e4b508357444452d292a256a16aa8bd85195d234ab9ba12b12a14425461554375650e26285693b055af610e8d91a0fe4eda30418a3955272488ee2b412a338ae84f244b786301d9229c8ad5ed0b04e95a5988da7e0e212a418ad31525)
(br 155
(br 133
(k 7 16 0xb6a462da98a7251c1325356b06f0ee659222aa28e4c45c8ad1472f24882457b31eaaa4a04c93a48a2654451cc552c2729193529a9f8a69350ad554b6a520ad1969194e098a8a4889a9312b42e498979494534a295d4e4604308419830992b4a2aa20ad54421ccb29a4ec910ad13b0e5b50a7b22172c088d2b24458d05917226aaa13a2b4b318a8d84b949059a4a11aaa8cb05993b49422233aaa1647d1392b419cc51115fd6f1514d52b)
(k 8 15 0x11129ab89512b651c5152b27218a24cc0a5225c3145bd572722b45bc8d0994fc3f8116568ab18a9c84f0c50fa172318dd1844b81c84d2622ae4fd512523148d5546042562beb7aa2574a093155d3548c2342b49584089f9221c4a392b0458fe56abe04b184c548c274988c50e29aa4a08d4c4a695d2ce2ccaa95118a49494a9608d26a2c951179122b68b313b07f2724385044fd311fc4b93256898a4a0de132468fa28e13cb693505625c3084ba465c80fc931861c851cb913b2b491848a4a30c988e2282282618932d648c5053b3151b))
(k 7 17 0x2de444ab93954462818a858ab554a094b0c515f04baaea28af9675845594b4ac5dd3948c3155d13b2568d88983e95155462a6224646d291412625acab94f15648c94a6a2bea6a7e12b57c2b43193104a9862b415a3fa46af94725604eaf21c52312b2ac8d0a58e262a7e42d25))))
(br 110
(k 8 22 0x24616e5555915559c99827e49c95276246a0ace574a28a2a6628a95a6e2aa49d4b1492564e4870874c4534a3054452cbd9721852b06288d4c53b0d23445449155499a2214b1fc504a995912a1a46896e1755455f157266c685c887134234998ea0fa1e43498a2762ae28c658518ea554bc8b512aa58a59534cc4e4a084faae5bc27d331514ec938d6a685d4245594ec2e2314af9514c4a49271554ecbf94752c0a94c456a961e4b79390a34eccb07948d5d093ace2aa50488a96292ba85bab21394eca5aba0b63152b5951f0b70308f2245270d289392b274b08b70715943e8ad1e46288d14513a5749387f2a424e388420e2188b29270fa234548ae98a2082d8490fe31446a221360f2938a92444aca356418448a7e09389b11f2dc9d0b72d44888d1e4628a94cd25)
(br 145
(k 8 18 0x52d3955cbb8d657416abf95a2344fc9993b1221a21f407cad2ba5b44a8914e47931a1391614fc7919127e4a89ca16a38468bd8772d4252a396e2764a58d15610b55ca38b54e5131571574cc69c15d0b0793140291e4ab2522ae3596e16642c5b92ea584ec950954fcbe95d51c282abaee0ad2541bcc6b4a34e18d234952cc5442524a92e2d43688ab385e55721615742d4b10b5ec1144fd0b2dc4e56f0658b65bd6744c1a29c8bc95a1412dd330ab52c4cca592e296a3ab2aaa3e16a524ba9314d4a28aa92702745542b2ac5555f1391529496eab96f26a09598a4a418a4a4ad5540b2a0951514555252dc27ca29252aa688f21451560fa1344885d1671b4a28c55b42aeb691b4d43149d0830b22223595a5b84e8ab15a9292a15f5bc1394fd672545b420c5a8af9562162acb719689aae1392162453f564272aca6616a234aa95d2769294747d37)
(br 90
(br 137
(k 7 15 0x5540ce23e4e8b089ca924954d14b0595053520424e928f210b205552525683a8a209c93a56a622962b49393707f24a2c94909d4c42343ea9a51427498a822149101e8ab47ca384dd2724c9a89394d2628586045553153449cad0a22fa5349115f14e4dc93a826797207f4e4bc95b07f1392528f9311392ad371274942165354b51c958a385ba6ea289293959449c4dc9382743e99eb6a96127274ad4d4d1)
(k 8 18 0x15a345252da584a89412929b89b8599a29a826875102345551251472e41a43f95a29a94851c5ba4a544948f20f2122264504790858f21744b94d28e0d65b9a26781a29b9314d434498a4a93898827ccf29a9b92b2e51b0282a6aa24a4534752b4244408fa2b2688ac8b72ac4dc9d0b95943c8489311a22352502746b204544a68d2a4a4ac4e9a2d6851c3ca4a24a569310ba554a09a109a1a25543c9495445c84e5255957d47d4b05108d23e49c49423e93898a6a49449c27441a6e8599e2621f811ead95523e158378fe4aca091b1d4ad2042169287f09d15a27c989252525e4b3a6e13a296216af89ba4ea692b2ca8f94514b27e46c2143ea3eaa89b11f1292da9b895a4e24a0daa6a165b9a226407f5554b0ad0ea4aca0a4e2569a89b2e4a3))
(br 85
(br 143
(k 8 17 0xf5312920a4ad64aa821724682e56d0290946357517552c1e82963e9112e43c8a914a52427c5288d3155d1a229611aa89572665249c8d115357444d415f41f41f5312ea226a0a9a2a64cc0d64ec1bd6b2e42e45b90e2943c89c9292554b04aa661f54108d13712952cae9721e4591392924a423d31282282445133141e4ae89534410a262309721e44acd117515744d4128c6d5544e44cc4f95356455d5508d0c195755468aba2ae4e82ca7213ea68aa84fac24c56d0b90e22346887d29a5f44e922a585556b27657c2788713e54c9f92744d25)
(k 7 13 0x14d4a42449c85199e92894ae29ba964ac14b244a349cba849c4e8938d12ba6293509d26a13a9288d4ad375644cc2442752b64c2aa42b4a6049a894aba2562ba48a9624a07d2969594119c3a95d10b5352705b85b98a30c68a6e9c89f131091272a692b12b4d42a5551332620d63e9721374fca78418989222754b0d14e4b709b18a4e4ae89ca6e4952733d13))
(k 8 17 0x2b43145c4a913a2b44695106b1a49aa960fa52c628f22b22b2aa80ad554a4ace3143d05b1a457ca7a8a122ac90e1722a44f8a58da3596e10e18c534a090618a0da1e46b27c444ad1224a84a859c5653f30e5bcb5aaa54ca58a5b3e488aa8a6a3657d5709c94929a30c59953565330af9715642353314b25248a4a13629624aac87a10e29aba8f85993118a2548f939055cad46c958912d24cd6749c19e9289ca3e4d4aa82ae2b4cf5544a89c96e51d4b15713947d9f31a24a07a525590aba96aa92229e4e415d1ac3ca9667a8a18a1e44894b49d0b)))))))
(br 84
(br 107
(k 1 0 0x0)
(br 103
(k 8 18 0xd226ea284d25c4588d29a49ca08d6a5836933036a2626a95a4e18a4b95907f2744595601d45b92e314469331169ba962e826c448628b91443888895a56409a14b5546b2b21c413a2226295abea6e1e92e12e46846ca592ea091321c19c5693511a3c81225689b05147525c0ea5687b26c2f8650f212c4f98a5345b8b34dc469461122963688d08108f8e606298834a4a17ca312924444c488660e615b1cc8912211b24c8f9461a40d292af20894c48faa2208518ba24a1371a5550932e224a1fd3752c23e4dd2744c4a4a591b0a344ccb1ac09da26448820d6618e14d4ad07f06b2560a6ae235a362cc1751f1255f54b11f18d44d410a70fe24c4c51b1570a2ada47ca0a3645c6b554b90b09023c96a29a127504ad14d15a9894515949428c9392245c42c21d254acdd)
(br 139
(k 8 19 0x9113eb394d23e4fcc884685b89985ba8289a9a1e4b505ba9ab288daba16a29a5c8c524e5d42e48d13a55815721d6713a9884c4a32f209728d6d12a5d54508f931535133242224393312b12b1414cd6717946c22d1308b4fc9899226e25c9988b2ac4c45685c8910894c5332d41511a45458d23e5697903b90e628b7058cad57c8f93b2664fc4ed5d19614a26c88858d5106d4c4ad057254c917553497027cad2f26491a196392a68988a89025684b91212e29c8d16e5a832c950b72e46295651aaa22612e1455b45b51b0ad282c6aae23e9989f2fa5743144ec4595a9faaa4c44ea46276254dd)
(br 143
(br 110
(k 6 11 0x10b21c9daba1c29289d92a13125c9ca9627c658a593913113152cb18a5a723f8488988fe9283992a5184c54b0f22cc122928e156533)
(br 71
(k 6 17 0x95055d6d554a592e13a939312dc398b30a695d0e65b9962d4518928ca22455c998b527e49cae94d07f12e648a32b41ccc5)
(br 74
(k 7 15 0x11112267425c64a9a0ad4cc244c90570da0daa695f14129a998999392965357525c3251b14d28d55020c4692e2b491aaa5c8a693a18611a2e4a313a059d3f2eaaa85f05328c6d11a24a504c695a24a4e92e2be24aa592b49c06d1069b92e2351b5b402924a1c4a68911b56d0ba274918c896132565)
(k 8 19 0x8704190e6483185aa52155236269792525d45454b13a296a6893a264384a48d90eae95a2362aa4385d12204c46d21d372462d46715516a569121122ac95855a265c849464ab2266aa8b906d29a2344e8234832249381b8b50e63840fe9284ba9a38439a66112534a0a4e4acad52c18c93a2608d2b46495505995a9284b8b5224898439728d8d60892b43249d0ad21cb28acaba2a22056713f26e38860c392660e2ab8569124aca0a963c86488d8b71cc46c4f156123276998998ce1dc4fc5688d23648d130c32220ab4cc4d91b14a385251e47f061912186276998910911754b16a4b85c830cab1923145684d25c3251b0e64393e05c83f9964f8da2cc24cc50d209994d2565b91112e5c88d11132c5b4c52ac2e45d15a0832342e8409721021ccad2d42b421cc5324a3))))
(br 79
(k 5 16 0x5644fd2326621444c8d9292461ac4a49312344448d4727e5944dccb13722246c898f25b851a7616a53887)
(k 8 22 0x24e2169b9312b6254918a72264fc494324565252620ee9592337421c4d0a71a41a4ad12b0a349c8d87f29e4dcb312502587728c5384d0d26e96a44c49c91931131494c54ec28c2e4a70a33248512b05aa4a554a092923648c5051313f4dca71313144d8b324c24a6488f44425c494c930c5582449886b11e928aca46658a292b52c48c18d2b0558da21c9496f13f53cd086e91b0ce53c4e46488334257c7f0a312924c9293105c9268da7e29e21cb38a3159246b793f25d5714b0af8fe53d1b22611a518b7a4a88a6e24a99808946d372521ba5192b55cb29110dd2e4113535571ba9990a26223c4449ba4a2224944c4888beaf898889a4aa789b888a4a4c4a68d24fc50c48c52d2529aa789192b23c48c52d4f4c4494a6a7e498dd0519ba2545c93521527059c7f0988791fcb5095324558dd4dc4b83f8dd1922ac9188f12ea587332cb7))))))
(br 95
(br 146
(br 112
(k 5 11 0x2f216d4a49d8fa2c2468250930970da125292b45f5271325240da4c96509f1f422cb28d25244d)
(k 8 22 0x13946c4e41fd4b11a2365bb2211213b57d91292938c892e16e4f8812444ec8f81cc5b9464183d0fe27e48c2dc85a8e4b84b10b03189e9f87313f22cad14b0a493a56a4e0da0dab298d1491232b4a193a9c89191323e4fb022521f46e852d492be1f44686d1060658255b43105a124a695a4485697211a1224e8692aa0f4329020a713a27c5c8dd09120d5f07d55491aca296594090af95a18c9d85103a0a41a88d0fa2e4245291ba2ea6213b15f20c52441a9a23449c33c4f17b18c9d95a9889f17215a216418631270cf0da278770cf4e42583b9060408b6534cf26e0b491a7e07f262568859374e46322447c939230a313520c478930fe25c8159449d7113ec08469321e423452c56a621e4234b90ca0f46e84a11232c988a203e94e1fc4c88d1dc4f8392442688211f27624c4dca592b2dca324622c2b4468cf0812dc288fe26e27652ca488f93a5692b49d61))
(br 110
(k 4 6 0x12714347c28d5514b24e98891a8a24e5550b)
(br 86
(br 170
(k 8 19 0xfe11a348988468e68d84583f839a7e9c88ba360fea088f9312ae1cd6f08591b7254b2040c6348b325c26a4b9912e2102a596128218848c4e439a3622c591261168589724419e6591728e5cc9d89da3e6041fd6f2ae13245c3388d8e111b52c8b8fe1264587a08b48c8b86713c2be4ed3909e5049a91b28c2e4449491961a408233c3691217c5ca622449711f22e19e2368f917204488e11cd5115110b0812765351b14b48c4ba9238579030c46c9f972a0869104a588b13413529)
(k 8 19 0x12324e1268d844855d2725644d4909d4fc32ccf2046053b252246bc84ad2712724c9d88d9512769b844a7e12e49caba8e4a5311c20a324e46d6d10b524106ba95b15132c1a51326e9891704592752c8b88f27e5e41a52913952491045c8f88d525375c452c93ac225245d69131127262349812a24a42682051332d5f14b26a25c9393f2762e4b09691712c225d372521080b54905916e5d4932a24a4c296d22e16c47c23e4e94324c1f95113932c810810444c4b0842a084689382451f14149c8593516157d4929626e5056d2244dcaf92728255c9daa25e426e3596f0a742c65855d1f5445ac3489ca6e8b8a3af22de89a622088f93b3854d))
(br 50
(k 6 13 0x25c1264085525223e1b48910b1129a8994c4268938b692929a545350ada161cca1aaa0fa2987f07a0a226891091174b9)
(br 92
(k 7 17 0x29a468a30fe13756d3552c23e45c98a365f4b28a71462fa535350fe398858a6a521315342e28f94d0511346352b2355108f93ea18c38aa0fa4a56509f18c2447f1231315349492b4d49701354d51d271172ae22ea692923608d93e2449192e4689ba96a288588d92e4a4398aba4612e1f4519962aa51465a2e19e1f4a684d2524988d8488fe8f89a89149d6d)
(k 8 16 0x5389f09ba9a1549c90251411256554155272659910b71a42882214b5551f5f5512da34a514a5a5212e4eca593f12b15b15749d3111b1fd351415845057113504c83e882a682354d20c959750a4a9a56d7d4c449ca5acaa38c08b688f83e8c307d49d372ea0faafa62a69412c29c82344b12e25612e46c8d0a31cc1a45f06a30c6701fc8d0ac0a31b53110239833c8111f30c9720c2a220c0e8495b42045b8c32b69896107f1cca0a720a2268b68c88b236e338faaa8b883994d06927493a6222c4b9220a22342341050b1375349492313929a4ac6d13a98813928c4112e988912768b81f4244931054151489))))))
(br 137
(br 103
(k 8 17 0x7a5b97f25656c24c4693551c5b51f29e24a4c41124087f14e644b080fa409125b94616e48aaa098946a58b912923e1fc7350452c2d29f8a5a3e15a14b1cc89554344852dc504989474d51b0a491f2961554e53f28d0b0568912965b89d11a2aa9d85ba8247d330b2a9a47ca392b1310ab534b293509f95b13f1a4279292824993551c9594952c292a69255a45348549c27e30252cad2565b8398b616e5193b23e11a29c2aa4296e47d4707309f1fc770b1a3e93abe29a2342789c94b133296a48a490a16ea29812763f8514349468583f89d9469a824d4d1674e4b192b49d37)
(k 8 17 0x4d846cce9411cc5583490a14d1a446c732824fd4b0429121453449c94627256a6e5b88b098a9634426eaf96d13109d24446c9f1532525049f8468e65696e8f96f09894b15a1022b5550ab49409c61a525ba722622d668a8a3f85b84487924a3f91e0894c468898898aaa9c94e25610a4f93913627226c5545bca694e2b4bf868a723f8538855153f09f94e4786889f83f8a0a7e9c91223e5696e08529c2ac7719623c8b050494abe398af90a4e45356508508557d890b904d8b7534be88d4c468af60b732ca4a8a99a2e2529a8ab8931391675354924a0b2a6a6882be3595aa48a5a4a0ad57c9283faae156499294c4192af84dc0d6568fe448a59a228ca3833992a6a3e5b828253a62244136398ee2b48f91e45d27))
(br 81
(br 146
(k 7 17 0x8fa4e1fc4ec4dd632164cc42c60c7f37442c568dd2ca93b022c2d089d8aa90b0fe6792b2b646d4b04b94b2242be06793a12a964487d13e3745114b12e5c8469922f208f99ea584a3246e95505d1bab29020fe52c19e8584e44196e0e642c55c4f33d8303e86e4fd272241d56513e1121289919220a621433744e4b721649d710398ad13a42ccf11e2728f89489d27c1552251b26e1dc49c6d23e5b9a20771d423c569261a49494b12729ce1)
(br 110
(k 5 11 0x1390bda16224a189896eaaa3e49c708a5927256a0945)
(br 91
(k 7 14 0xa189489591a49cd10b25344e87d08504b93946ca689b24e4a4d115545d370a0842a36ab88d89f24c4fc1a49591a3444e89f5253113903ea52234988814dca48c9106504b689d1371374e4af94109b8b20ce36aaa26e4692b06d15607e0dc8120c4fc9d2251f)
(k 8 23 0x9d846c9d97207f0fcad0b911a15a5349ca766881f4d1262a385c9568f8a487528e23c988c92568594510b07f17542d3911a1375348524e1923441121fc5707f12911246ac614e8583d840a16ab82e844aea2f83247f46c2c6af91f1bd550692ac19c4ecc9514224104d12ca1f53f25c1f45686594e4783f88514d1563b83ba8a4fa2e03a8820694e41a52709da968f847d551cc9588da6a569025144c823e46a624a41fc08147cad05a1b49c92b08d08d20517252aa8d20814dd2703482b425d4926e4ac695548142c2045515f17c2888d91f24e32c3fa82262a2841a6a11a29a9389891f256554ad0fe45c2149ba163e91205692e9b8a28214c0aa24e55545c4dc9c92b49c2764fc8d94b5541a53742c15a1f42f91a24e5254d08532d1f344cf))))
(k 8 18 0x938524ad1a2918658cf08915a9385992513a6888546c2ac8b0cf2464785153f3744dc9f0cb23649c554cf4cc1fc5bc9ca3624e2443e8559123844fa4a594122939ba8f8598ab14f03f95a594a6a4e27ca385b458d4d1fc4d8a0ae209d1fc56a662ac4952747cb711617224a18c4f844a6e0d11a5272dc4ecb31964b85b81fc9392b1c224cb7494418cb28e5148f0e123e0d24acb8a3649c5c45c5311314944589ba4e2722b44f8cb1fc17149d1f2ad4d14751442c9383989747c2625051f2ae59495ae24d426e49a8a04792e2dd1f2ac3f847d5552465ada1630e60e653d7147c5244dc3b191112928929a21342b4cb2ca8d88d8a6a3e93afa6788d82441dc8910a0c6568d146cb711e0ad13e2764d4d146ca299e19e39813e8f94128e4a4959352b467a6622c2b4122bea4a24a47d6d49c4e4dd1e54b)))))))))
(br 141
(br 105
(br 139
(br 146
(k 6 14 0x1644d867a762921829d8d213e6584885a93632d310b705933cbd07717a70853cb924e3849d871071274988514b560c49c9d810c2cc6f1723859f524c11555741829396d29e4ecb4891262c88c193b4e4bf)
(br 162
(k 8 19 0x2e414d2e488b362d2b885a5675fcbaa863144455528216516949c3e83e94a3842fa8898aa1a722929785b4a51672e42f426d6d2a41f4c189d18a9c8a49112fc70a6e2aa1572e48d29a4e44a4e11555d4628b2a8249d2b05e94f5f4324b295507f2841bccb17a44411abe87707b4449f57c53c20c6f2aa4dcb705909118a3849f24e26c3789394e13e4e44e8b51fc17c0be2dc508bd60d5f6bc958b68cb15f27d7528c2144d84faee49d3f0488648fe16e51abe35821ca12ae2ae2f84f071192314598b517918a5085b45d4a49f0de14221c7f0cb06f21c27c5c8c50a721c855241bcbd09114914e1c24490a5344a44297a5b455c5ad6d17ad189b9a31f42f46f08512221ccb0428cb244649725b85485b93a2f42dc8518a88a5e05ba6e488e11726784e8be8e267417a48caa8892448880dcbb32c42d391bc1224e9420b9112dc96a2f23e8c52fd31)
(k 7 14 0x2a219e9ca860a94eca08bf2ba9b92b2521412e44a5550b92fcaea9e256938192192a8b36438649576a4b88bd92f4e45a85b98125216e408c928c4dd6b0544912d449d392fc1fc518538850bd14a10a3e9469c86d0cf85196e27cab8b5a5248a5e1720b928d5d0a32a2528488b968c21c5389926c294bd9334e427c97ace548a88a8aba5f85c84f83e89f18435aba2245182e42e46f574bf13614a1229783797e9c8528bf5d4b555531)))
(br 103
(br 170
(k 8 16 0x1d49285a8a297a12f1f4ac9752bc152a28811b43ca321721bc2e47d4444449d94d29e6089889892f098a8a0fa88a6ed189baf612f29e989454fc1f49f2861729592213714e1bcaea2223229d2f27e53c9b13b16e14e34a282a694f5dc9da7e12b5dd7905ba7e05baba22aeedb89290e27e5d42455d57ca28565a50915e43388761c256ba95d36e4e4b4853a7e16917e2bc8716a4f9451292224e5874bc1dc4a5690a10bd2449d911514514850870871d453d2b3043048ca9a3225046084497a594b551c5a4988634504bd594a685ed836045354909f4bd392ba0c5575354dd13)
(br 146
(k 7 16 0x93815ea0a8a0a9182146a48b51d51316614b44d2b1453854714f11349d6905147d2d2136988af29e898a907d2d25a92215e1472445493144c9f027e48ae249d1306081ac2bc7d644be9223151351c27c935741ac7086295e51451d3b26257ca792726e2cd390630914e50b)
(br 154
(k 7 18 0x4bc13744cab98a2d49f12b19c5740b54dd19222a28671574ecaf0a4a5670825a4e13b29a8c82a49f23218a2549d165222958b51828989b06749ca1820a9216a70a8e24e5245a8b229222213aa4a8e49c9fa722da2260e1534672225452b1133046348d0b2574b91572be54531)
(k 8 20 0x6316d4fd31286252c285ed6d4444a947147634911334644657f026e4e93f0b52823e8ada4e2f42f5334654729e50ca48c51d412a284af18a28e8994925e5c426e99862a8e888a38bd4a49f11309d04b94b2ea2f4af504a88c127e55c5b4ac8b549c304b91c28c893a922ee98894a5e9589883e8632444445e8ea1dc26656ca7a6251c4a93e0ea1f42a45093e628b2a569c89c88985c93119c19d410b72269ca560ce6289b81f5312da224628a92821425aa720c551d291264f86296d1d413eb889d927262a897528a304187304b594551c75043a2625c544af113564988e10baaee93a568c80b718c3b9392f69884497253c9f92b31a51d13149262949222e614b17e28c9392f4c49f9221d48c92942d4d))))
(br 95
(br 147
(k 7 19 0x13727e0ea494a59350b503c96e21c8583aa9ad188ca9616e9a8592863ba8e26e2729f8a393f49491042d254e4ba95101dd4721692abadb8494a2a7e2784392313a2229c89ba1613a5b9662da1454c4948c6a22b88c52324d56704ea3227e2cd2f2220874653b11948cbb1130b294b2aea29752a22269aa8e4452b)
(k 8 22 0x2621768c8498bb24a5047084948c8f615c528e10e11cd8d34631667d4b0de16a57a8e0754ec970b529c2bc5da46122030a4a294b514d4643c87151c989512720731dcb58972749193e28e12551c55c5aa262749f2464e44babe0c126a284aa839a564e498a2653c529292dc27207a5a87555413a9da8e85860819c43a8e565350a89451822a252a8e16a4fa320b91dc9127227221c52a9e13a27e5554b26a27d3107d28a09c8fa275590c24c54129609d4ec988794d511060ade26aa591126226226aaaaba09f51d3944d370b4a32564315391393849d8c3967122988599670c692b4e5132a23042da9c97928ea09a304fa269489c8bd2a25751113117518289a32aa82bcb52164447094f52c2e4a48c504386f256899514c49c89ca1652c27c599374454511315f29a5a844d415a43c885aa213aae88994d4e42568985db66608e14d52f))
(br 91
(br 147
(k 7 21 0x1424fd2f2ca5b5832ee564ad92328e5443365455f25e22605d395342ce3249fa62858226b6ae24e4599471495352903e82f86f176538af4c4a1a221134e4859512824a815d325312daa292b2e45a4a282d54d51c306a29928c825e98a82574c689514251c574c90b529aa49394d44644ac5d94529651c378c92722cd5f1195bc1bd0b11353c2caa39314fd25)
(k 8 19 0xaa817a52caf1928c9352bea29391222160b928c439192bd3110b29410aa285148729ca59354444e49594713e5dce1125272a785485793f464b89552ba14e2beb89554c457cc11792663051116528e9ca2616a0fa5785dc9f8b34c4a7027c912725e5312b214e2623eaaa4cd1112a28a1125490b1825c8aca561354c460a3214559d4f06494e09a2aa94851a6225230427d31184a10bd1420a51344ea7208529c1fc611221572923247311a244b5146989120a351432c9889d4e46096906f5047d0c11411969c87d2542f42444aca74a4244c12e459c4c47d28e10e4ac4f8538428fa1bc63554bc8b3a668884e96d0fa4cc5e89494d5a51918309c89e4ac8727e5ac2d24e443aaa3189c95d56ca38658b52ba2d2a4a9a28e59d334d51309889f28453c55d312eea68bb87d33e9a8a28959525c9193852f))
(k 8 20 0xc5514b49112769b9515acbc82449c8a89575545d8c54c45c93b2b2ae93313150418c063554b8b4613d312ae51d4f14f1392b255449a62a69291114d495827cbb07d149222a28a932c2844e4888549332ae535411842047d3145149c85093229d310539525c8555372625a82625a8a29222f40ea4890e5c89d09d1f49c8951bd130b4aaa2d2131544b55b45a428eacaa2a6a320a2b0ea3897a7625e8884e464a625b44a8a697285898a6a27e9282e45a86489e2ce9fa5e8984bd4548c1454c5392225fc9494117628a1bc5aa262629a84e50b2962ed251131131dc59a8e12525e5da321254652b2bd27)))))
(br 93
(br 139
(k 8 19 0x2aa30ca194930249c186aa92f4e43249c8a88449650b30bd166978c9544294972d4a083797e48d5515515729a4ed2f10e48ca08bf664272a683797ec0a6212717e48d391c20a35042c62cc358a52d4ab85b93f0ad25c4f941151244a318621d552462fd310af97eb2aea08d2fd110ab8cd95732cb285a8cb505310b54a4b4825e42a620cb2765192f28264859a5248c5f813698a923b8ad186aa8bd0bf26288aba1430a197e5ca52129384c50aa8aa97e5c8c52fa5a52b13b0b54a4d11395040d23142aa3b922a484d08d1512aa6494132c5485b85d14e0da27c1a46589f34426c8928c2e42c97e5a855c17446abe6484193a29c28cb529a4282dcb50911ac4397a0b291a620a74bc49c235552fcba8648a9504b48a1a46888325392521394acbf2554504ea920fe4fc7705c8488de4ec4e5311c2a4857c938c56344e4e106354567c57c9d1bc772fc16a5f9962f525)
(br 143
(k 8 21 0xb920caa93313a0d12668ca6209555ca092e29a274c90872fc48808114a3d9723844ea320e104da32a8891186a689da8201b4b909a26d4d17a8c8d12929891327c1552822b513146a68a69274642c6aaaa25b96a1864bc9d8b915e3446494914d504c102bc8d2da274b29824c489b021822a28ca220bf17744c648975349d85a93e2bc88a7229a1412fc31a46a32608b6aea1311a226c708c30c32dc345135d4b504b96a5684f8af97e324c089512e3044c51109f4645793a131464aa887192604464c12a40c53852f15a28cac8af2aa3244694d17ea8a6a09ca9a8985043da6a4ec88abe52c15a4c4b717e55c99887554444af12eae81fc282a395f2fd13051cbf44ca594127c2dcc912e2bd25)
(br 147
(k 8 22 0x2dc36c3c8b51dca58bd1921b630c144186a4a965044c44d9672f4b744c2f41925b879524a088d21c21c56d2f1b648c24630c770af8ee2a226ca39232f457d251bc24a348be2a42d41ccbd1fc2d4634a8a9217a92aca18d17d570c12d254454ade09b2265a8c11529796e8c8918328a696a11a1365a8e114a30d191392321bcc913148cb70b7192438a491310e3253521459c48c5b857cb728e48c854646d92e28636c9193524a2be5992f4ec36c2cc9894e4d49188c8f288830c6085949197a29c3694d09192b1e5410aca46468db51412e2a56928a92a324e4ae9352bc5248c8272a4a262a251519145272268b3ae60ee245650535474649c95e4389a85144b0a3a8ac190e2cd11059a3259d3b1472323d82351913a0eeaea4636cbf)
(k 8 20 0x13632412b27e448d12d443a9a2a46086596913529a6089d0de2f51944c9182f54d1822724e8a915a70832c5eaaa444648948b538491149196554889132942925a8cb11a44caa8c953c2325a5550de2442e421d131134d43794f3045a441a9a4e4af14104f8b50d159c6288d15e5ba9a29c4d55529648c888c9574232368388a69111b66091a2b43049d0e15d402cd1923477554534b493144c708cb2d429cb38e14e42da57d131c2ae84ad1308c94a4f88997258c55d591c29a89c89285aa6a89826250cb92d444cc146427ce106d93a29ea88c12bc44ccb4fcbf09a9411964449896e44caa8989113242245051318a444bd0a096e36c439350873248891a48c44ca38c509a5ac918a68cb46444c7b07b1a4578579b60988de21c8d2561c463413e2c86d8deafa2611aa5829d134d459c98aa23844ec4f8c13152f2fc36c2be444a3887196544bf15f18d5b51304d96e544b52463852f53d45))))
(br 146
(br 95
(br 78
(k 5 10 0x44c21d3b12755c1f4472922b252845ca550c20c8b9273145981f45ba26134628b314a1c51f)
(br 70
(k 6 12 0x16626e45c7715d49c4315d1bc9a870837a924984387716645c93a7629211949d570cf44c51ce11370ee36c938b34ed4b04653b52c554db14529e2452304892751d0b26a5781d53f1135ec44c771660af57441a163251f)
(k 8 20 0x57857a4e2dc5391316a12a12636ca508668c5145254b24e16e708ee27e3153b01dcb950c708de137554359272bc6d13f24e9a841841a325548992b1221220de3a9391dc1dc6919221623224e85a962dc44c70a7e27e9187091333c931134d44d451420d814643250b12245d3b1f41220af132ae8da14749c751552969c85a89a898b31920529022e45a8fa2545ec6d42d1f0a69434ec0da21c831223251f16610e0da47d0b1b62ccaf0c91062445786d09d8f62dd3f22e4ac458fa168d2848847c751022cc4a5652d42d4610f2324aa889906ae97d2722ba6286291f14b4ec122ae875232315130753841d448a4e1911f470a72368c88c0afa268ae84653f26e3e8bea4e0ee2191713767450c4a47d22e3783894b2924ec4d5a42542cc28c6053544c8c8fa31445ca508cad2574b916913419e898915f4604e16343d)))
(k 7 18 0x11916e24d270971272dc4ecc945c5243f9c233c8f8af15f15e15e28a958a72723249da4e09510e3a8591224e45a99e2324d9350cf09119293a1616a49d4f10b0c94e51f564256604b4a3242ca782bcb721653d3705c9161dc4a8a32ba24e0eaa29494acb193912253c4e50b33c49d3f0cf0b542d1f52c0c689d28aa391a3a8c8a761644d8c316e04999e5c89b08f9a25b96a13f5544e8912f24eca707d09faba5b90624e64a2615e25cdb))
(br 162
(br 103
(k 7 21 0x42c4bcac87d2aa9b89381e4949651a2555472924dca7a9624e5191710a25c5253925e9584bca591726625c4295d172554a144455422cc792b52cac89d83ba962f69b862a4e24e5f85796533e5ec2e8a730630c438950b92fd2b1c28c8a393728624e95895a7251870a5e3a89c83aa562f22fca48b92441d48d03aa560a14a45c9272444296a13728e3423156d096464a117e88a2616a59535)
(br 95
(k 8 18 0x29a5c93b0591291bc9595e8c8418b94d49794b2222569c95d28616b2ae5b93b23236c1164fd2f1b6af862955181465472968984ad2f2164449194353c314a493527655432495860cc54e51306f14b53c4e85c94e88823555172a0852d4725616351c5b92e48c0a71d5471065053b09729448cc914b44d194dc4ac489c227213aa489baaa4acbc895a522ba7094d45c18a2c88895d0dc93a13403a64b3a2c82991a4ac94a92534b6828eb4b465b5191491b645c9195b28250c8c88c9924aca3842d6d4e46f0b6a325246d8aba563254b12b4d527)
(k 8 19 0x5245093b0a3186888c1a524fc2aaa18b52460c930c91a320a11fc14a509191272aa6492a2ce5194f4dca70be89d17a8c94330a3444892b26a4e5590a3a322d51329610b4dd2f1b62721744ac68c7511a654ae94f2729384689624e488c990612b2524d49ca4e36c4650b2d40b551cb884654b4ad270c328e9b9795044e4958db25c12ea38db26a9f85aaaa13917a5752f2329195e1132162e20972344cca12bd1116753470a6e13922660c444529b69b94b57c55468835ebda6e53c59a724aca5a82064abe88857ca119289a6a29648d290c695e0a68b220caf95e1cd8f0fe2beb185a95f0960af57c6d906a395524624e18ca5913166648e146449c60d2b25236d3f0b9064a724a8939464a49fa2e26a07d1a22ba5a8a917253d3715d4a4a109d444468444226b6a7250857a56a0888a96384918c94bcb7)))
(br 154
(k 8 14 0x53458c9d94d2ba9b93f085b0226442cb52925746192f51c15d1ed4715e0ba2d44e9634dc266438b517e28d2f18628e0a22bc438631849496e8985f95d14d2ba9b8b528218651c1f4998c32dc2e4b544ca8a3e16d057a5e2d420c49cbf24c4dc2952f2dc1f4cf44c12c2bc592e425e89ab2b488881f4af44c8f986958ae88316b3144a8d12be14214210e418509552fd1350491a7212f23e29447cc32745057d15d23216e46aaa49c034b025088992a4e951524c9)
(br 170
(k 8 19 0x1170a8a6e18a22e9ba765244ed230a12a248cc3050986254c944445d4d014a5fa3e33c4891714e55d112b25241d4648912b29b8c30c32b2a7a8209b8ae97e9d923444a795914f45ca69692e430d29099b0227e8f9232565b42bc0a71d58116a2f24cc831363252f17729452cbf0970755b4688a097e8fa7609591f16a67ab258c5b98612f11f2fc64a762dc67aa28c816a0da8faba16ec994b17a2a52927e604a693705a84d2521f4b712a0fa5f84c88b266628a94e45744591116a4685f88d3242fc26c6286347d17a1b45aaf69c8b9033c5ba5e47c58da328455d7b18a2722dcbd97e4fc24537575410bca9a5bc548b917e17e21c9991a0ea6780865f8bd4bc21d3318625e5b89799e5ed8146513)
(k 8 21 0x4ad2f28621c5f8a719e47c244958504ae92728e9497e11f5e54b44c9b8c905092647c3788316a21c4b8af0cf2265f847d2742c6d82dc5f8b32ba4cc61a9225c6443298a17e44ca5942322a08a71372d4284898899672d4d10489a25e82e32419e6885f98a23e8585f9c224e578a69c85f94345c2ae17ea49672f2595470b263441844c67a8e9b82a51324e97815e5cab259452c5796b44cc39794ac50420cb5841aae654b99652825b4b9136a8836c125275a4419130fe2d4c301d45ada55a452c830af47c68d2751d3b12f2264ec6182fc2bc752764bd6949d630c324e64833d2b38519)))))))
(br 153
(br 137
(br 103
(br 156
(k 8 16 0x4d8b71672ac3d86941fcab1731ed371112bc27c9b14eb599b27628a2bac29310c517a18a9d92515e4f8b09252ce4d54b51c29c1732bdab2225ac4e8a2a922f45a4aaa76b393d4bc5945796716b444cd9314ac2929a95b29a156979b334e1eccd94749c0f627c418b714e4ac4f4ab2442f8489310912f4890912546289d8c50a72849e89d98244415cbd0b09312acbd8dd2dc554989454ac7d0a90aa9222742a4c113e508951ba155284c505913e4c5a91555043052714e096444ab26d17)
(br 96
(k 6 11 0x2dc4a9254a4494bd0428438c23d89b15552c830c394b5548ba762aa3a822e9e922495111171172d4d392529e4fd4705ea8a292508a92d24452b)
(br 162
(k 7 14 0x9595e52c5188915629c5b8578912ba13a254b70da1420e2284912f42dcb90f4244b38488bd4ad270910914442445185b91e5e8562964ac4dd5d09b83e89e5093e1b452c8b97a28e9396a1695c452450a2217aaa8dd0bd5842f43d86289f28c2bc670bd2dc95a622aa5846d12a26e9e8509811612924fa6a42843833833972a38bd1360b51552f52930a2546e93d12b4949115e24a284750a70912251109913714c4886295e0f65a8a727ca9)
(k 8 16 0x14705b2bcbb848a4e4dc8b83194e15e558559252dc0af4c4978ab24a2dd5d22214b57453d3b51c4ec24a488f62ac3d16513a4452b15d0b715616e2acb924421c5ca56258154b49773149889127e132578aea6e17a8b8a727c5a44f5111d4a90488a10fa5849aaba0ba2aa2aa9faea495310aa9250fa5849aabac6848ad25fc56c1224ec9795b574282aeaea2d224aae93710ac0aaa26ea59061352845796327c2e4a584d4aa94d0d261d814ec92919262a38b08bd141284555314acb5))))
(br 139
(br 91
(k 7 18 0xb915d09d1fd310de4442544e4a11724657f0870a31ac4f44f5392ac41809d552ed2f05f2e61220be9c99615d1ec7d2561965d93e15532cbd9194fc27c5acaba726e807e5955f15267c57c234c48c93903fa72bf8559391768894913e4ac12c1f4338f617caf83789e61c5558f32c58c9c99f1390be558bb4bc4c45eccb4fd45)
(k 8 25 0x16b0a1554534910e2155284891450b090eae94d102294658ab192314d489d4e4534a289d25420462b0a0c52a5790c52aa51549155374036488c915611a5d8b99951462ec4688728e294648dd2a45546114527426e5096a08928cca8aa996184b9a729885ac529292145497516a8c93e3042ba5a84c4b51b428a22430a6246844a820b95744c48d2441924f92f2a428a5a8fa16a5149d09d46451c8c9821492aa5089d0b52765741f4cb1769882855d29a97a725382ec112428c51922ec3f93e09a5489887d14e4e8285471761f45c8796754515d5a45bc6297f2ba9c8c12ae88810e514b8942294628c917d17128a4ac5f4c48c84a93a119262a29764f85d8a2a623248c94e25e608b8ad20bd27cb993114d32c648c514e098b664445cc98b124f8628be1963146f0fe1552624f97ab78889820a76cd2f4e53d))
(br 91
(k 8 19 0x23c68c56d5f18c6582be9a89aa7abb93715e514a79314ac4dc358cb17663ccdaf624e176958a5a7227806b4e494a6e57ca48cb2eebd8af97f59c648548854ac3788f5ac29a3d84e44b13a1ec5fc912522bac785f4dc5c4a5098aae32d5f15e2bea78c48b5102554af9454ac5d93e0a295d14a57c9cb965ac9593e2bc3788f51c1ed3f14f0a932c1645545499620c2ec8f05f1f410ca127c12da30d613913c5d85acaa9964448c93517613ace14532d3f04f13f2d46095d272244ab0aa85745f27a66c912ac9f88313e318b98574889123745389533e5cc419765ac3188156d2f)
(k 8 24 0x8e0a32d55718a14727c27c9b23c5c82f49f0c657811c6582ec2714532c35833813a764f83395613e2ec09c874d456c438de366a3ace29e2d4a38138d395243b1e16751c5716714527243b0e1ba27a9c8b38b9a72ae89d16a51d5716b05c8bb09d6716732c1f85729c0be4f9ab68c55c56cab9562b62d86b3463195e22d2f15b02853559c31e45897ace5392b2ee55897a8e1ed2709795660862d4713614e51d2f1829f818ab88bda729885c93917a262a58fe4f48892714e2ad37))))
(br 146
(k 5 16 0x9714e21c9d27a2e4988cf24e4aca593744424497a8a24e60939)
(br 154
(k 2 3 0x46493923)
(br 148
(k 5 12 0x28cbd1495741722ae5155d31a8b8b8a4eb3893a9a22e33ea296b28e5752f15e2ce9194b)
(br 136
(k 8 21 0x25e2f810e4e862b1a2f427d3b59c488488a528c55c26ca72760e493e244a554427c4884695f2625d82956f1524c49b17d0f2055294a14e5451391192ec658989225ba7a05c5451c42849889b0f25047d4f44f4a32ea27a97853ac613d2e653a7628aa4aba0912ce1921222153d1fc5484f0bea28b7ac627a9d89ea5e5ca2e16e2e4a393b2324c4af1390b72964ed2f1394c49b9ba2ea4ec574a89454f44f479147374438af33c2964c545131564b38b390e50c9b92f49c50d2b)
(br 147
(k 7 24 0x3742ea8b93b19e51d19514978af2965640bb2c22f519514a796725e91817f18a254c14e4a88751722a25e9410a524429c6794207d4e4488a15c44bcc9053a5e1bcbb45c4794f15e0afa728b8a895e9185da769e8958dd5340cf2be9e8bd1ba8b94913d14e21ca4ace2bc45d232b252d31)
(k 8 24 0x14e244173574468bd18a98aaa18a284bf844a92a291902442ad632be988aea760fa8c84649c99e29c9b14909c8b2aba4289111a13e4e89c81749f554bd4c44c5191194ec8713105ea322d4af8fe33cb945c9f94f59c45c17513e4d8b927237517514a692a564a589ca5e2729185bca8826c9daa2292b7a8a276bb832c4d93e4fca90584358975144e8a90c2204a52ae544b98bd4e4102234509963741364184f99621c2a4a7214294610dd0a529c9d0a914d554b94c4514ab8bd0515712aa4e53132c5cca8a7613e2e4dd2922542f46589714a10e5b8b9276304a12451729e02f6b29492a252a725cc5e8b945d370658a8a762dd1724697a7a25e578284358d2827248a7aaf843852a8ab794917515529432d3d28d3105e9466784ea3219e0beaf94d2d25ca2e52cac94f15e4fd2b)))))))
(br 133
(br 100
(k 7 11 0xcf83e8972ba14255ca714a9c8b90b922e13a4e424c9d8a1294a71491314f4b389514212a0de5391e48a8a27613a30462a920a75249d91e1724b85292692826228d4529ca587909298f2de23d4544c4ba2209e16a898a31722dc53c6334657535)
(br 149
(k 7 18 0x2b29ba4a2fcc3824c548912b29294928a24a0a51bc9a84d1426094517a24a9e97eb48584a916a1355a4c12e22849ba265445845855718a14aa485397f2ae4942754918a1462beaba2e9e8b088b94f5246295744c3129e97a1595a53b4e4b38a491727aba823c9116a5153103059149511)
(br 156
(br 44
(k 8 18 0x24d5922692885276444a489298a26250826e44c7d142988950911311c25a8d1ab230449a4a17e1f4494af3157d13712522e89889aea5e82dc1323e97e314931571224fcaf0c592218aab93121416614a459175143365f93f1565a45b8af2440eedb817a2eab82bc916d42745793728c2fc488c6508478c11664c46288b9425e85196928a24455c2849127ea7829c514bf16633ca118a8b857a4a12270a929e82449d0bf3143e8a2862aba1e4a787d169204116509222f41dc59aae0fa8b8599c29e8b51495941229e9131c22d525634057946b495949535)
(k 8 19 0x16d2265082fc57942142598650e11323047d0a155c2cccf4f4448b50c11c29285f8af2f4322b98412ca13d1162247d22ea28651170b6b06215312b213f1f46788b0a545c2146794e9e9420b49822fc2d87d0ee45c45d652ae2bd3d17a4a815e3b93b12622c7d07d1bc4a849a7a2f432a4a488605471650b510224c328b752444922614ac84dc7d27a525311591495a49b8755b54d09290e2644b84ba2e2bc3e98a05aa925095d0ba0519573045bb8222e384b30b32bc5fd654f42e69e87d14d2d5310578fa4c49ea4a10e26292857a6e44c8b98a24a1662ba50a7a10e9891716a24a4897a3384391324652535))
(k 8 20 0x16129a53c8ba8a0dd2f4b29172a228d752225244e9691825749a82faa28ce3741f49d04ed912fc8b8bd16e6081d4c11645c42ba708ea2dc579312d52505a4a292f5c405951d452ba5a4378a38478bd336444a4aba16aa2b3a0c61dca9b16d18a9a9633a62c28ec58deb1a4a54417a5a8a1092a8e5649d0b5624274612ca2ba9e85f55f26ea69111450bea8e9eaea2be112c994b38a62469cce91157424a4e96a59428c6115d4f452d4d1455d57114715f2c6a6aa29880b95f44dcb70bf1725aae24442d569494a8b1a2d21314f5712ca1425155d31255c5b54d4a451c88931374088b3a346b8aba18cc685c48b1a318d6913b45d255fc91))))
(br 137
(br 103
(k 7 14 0xa5857d4b5149289b04e8b559d390f608889d139535672c65584f1630b9922444b4a7220459cb745c59d4b66c1670c645c59d112449a956c580ea29d1766cc582707668c9fa8e0912ba24a9c82dd254bc9aa7e53c33ab610a2845b498919292262a6a8a14f514af1192cab482acaf49423c518c131a4f4bd09d182888445174e52b)
(br 95
(k 7 24 0x27a09655c9a89294929a5145194f3668b96f4acd38988ce1eccd95b1a11d445d831350eaaf8438a31422565b92205eb369598308b0e660845aba1169c8a78a6ad25b89c8509163d89c839a569f848855c73116958a30c5272378b08f68ba8e03b28a13f1454c54712cb7116a58a28c58f62624e4910964d4cd94b48c21c5b8a78c69784389294544418a45a4616c958978a2a228b8275171822e44a8ee2bcbb)
(br 91
(k 8 15 0x24a4c5652522ae6343b9694f445d450989562c69293d66c4fca5afe09aa9e48c4493116a27e504928b5594ab32424a1bc9793f3255b0d60a0a5e4c49e92322e2629f9564953904fc911dc5394129e19cd198f22e12d4702a5695943053d28a29e23c5a4330bd12d470b52829c85a55f45d2b01cd4523c5342564bc7127e53a624d42ae23d310b22453d01cc9f8e21948f2564bc8ba4a2323582d44fc37a8a0eeab93905f4bd310d629a5144fc3ba4a0ee9c80823997a5a91e4489f86b14a22eb392a0d608a1848f2bcbb)
(k 8 20 0x13a25613c51c3321cc18630549672ec2ec1f5655146452b2ac2ec2829798a9c8ae8a0a725142654729e9184d89592f14a464ab28e2329196a3361bc0da19b275452726486496a2e4489560adabe55a7e0b38de66d2f2ec56c4fc4a956bb87709e91e9584592b12f12c9fa8e06f0c13245a95627e9c92b18c23c4bd5b0c92ac4d8bb3361bca3a4614d0fac995712b06f25e22c9f992988559361574c4bb09f95f116c987d62c28a5594209651a2e5387b))))
(br 154
(k 1 0 0x0)
(br 166
(k 7 17 0x29cbb5a45a49585a9452ed470bb5d4549510ea3242dc544b494504396ea9850cbb2a633d9b0872ad1919253c28a16e9797521ca18be97e176a386494728d311531ba4bd391654f42629e8b38bf262488b928216a10eb39751768ca561692865154727a504c792b12216f4bc9e9929da2e2be22e1829e9832965656913b57445d45126928af)
(br 136
(k 7 21 0x4bcc10988a751c0bf97e5db0628cb38a3a7650d170aca4650d6f2e2a2826ca3a4a0929232fca5b065daba14628608954d452c624a9d92328e23d2f2966484c5172825bc6294726e9c845c48cbb27428d5d2d20cf494a91224dc9cb1a2baad848ca3a2e56c9baa202ed5316d50d1726e56ca594151422ea18a28c94c55d5941393162f54750ca59252c66e92b)
(k 8 25 0x17e5d96d17a17ea382754709528a91a7a28a9282d44ea8e958cf048a7251c2845c85096524523151246c682ed232f42722f42f5471652ec64ad2a189782fd8b29ea18ab1922ed5719b2522945594619228667a762ae09888555ca484a97aaf85e97e314294a14e46793b4ac17748ca096f2becd92f1462469498d2fe5c4a38176b2a469e80de9eabe2465fa7225e284a194f091a62b28bd0bb0bd67448d6d2526354954c59cab9411414c52b05297e51d3b1392624accf17512b5243044c4691421f49e8bd0ea13a5a97e17650d3f16d2de6489e99e8ca8a0c251c3893f1523844885f2de63c978c919e2be29260c1f58d2fc176245694bc6904e52b1364fd3d0b928a37854d4716550c1bd2b09d16a1ec5d12b2dcbf010eb097ea3a763b89d8b4a7a58c28c5fb061464f5391764bcbd495170a88a95041415854551caf04c4ae8b54e45f9191392462449da7a8b88b9394944e48c93d58cdd)))))))))
(br 99
(k 1 0 0x0)
(br 109
(k 1 0 0x0)
(br 112
(br 132
(br 105
(br 149
(br 103
(k 7 13 0x26a0bb47423e8ea9608da6a5dafa4e424c9d8bb5945bc8ea8a8c81e9491192cc4691d554234a90a51590b34454721e2923493b0b6a229b95716724c14a2d5110144b117eaea7610e3b89309322287916136224574a72a52509f10623c549570ba222a58930bf2ec488978d62c4ad)
(k 8 19 0x8791f0bf09f2c45d95a2a424c2ae93a9224e8c8244ad5542922ec9f23222ca522417e23e28c2dc6351f2445495a17d5510b1b4a48a38fa14e4696d23a2326188597a4a84a55d4942b45254526a28e9285d92926623a5149794747c9f05ad2724aa395321c9b8978939251275244ed2f2c44bd290ad444998bd0a747cb70978bb2fcb489293949c2c51d26e8596611f2aa8e90b02c527474b697926e59499829c554b3464b2a3ea495d043d6d0d62f451a324bd4511f08e8b10ea224b2a3e4cd490bf42c94814e93a8e43c9991f5549508ea222dc4745b810b1a54912ad089f0ee5fa4e3429b8bd15743c43c1a52717a2dd85494c1))
(br 154
(br 103
(k 7 15 0x2ba928ae82cd5d2fc27d390f25d44cc4cd2544c54a8e1528784a53b09f2724dc2a55723643d2507d5944ec8996513e43d191dc2a41345888914d49454892a3a55c9b8eea4815a4f848889b5254a4a059852b49555b415aaa91224aa4a2217e29c5685695217e3b88c90222c4392614d44c85)
(k 8 18 0x9f1394a492849c4a42d5272b4b2aaa2529296e09f15256c891665d85697305994e92a6614e4cd570ad12517d15d16aaa95a5b96d0a752412647ae626d471291851335352753c14c14932d4d1492f42ec889664496d0cb14e4a89b0bd11256a5e14a2b432cb346414d2666049f2c4538951666442f42442f41354d51cb115b47428ea689529d491332b45258501dc4fa8e4484a8ada3a13e928ad2c4b2843899a9a498b35540b5266a68b35245697601b549254b10574b751c891472225685eaa213e24e5e9a7332928a48852324742e95d04b93e32c7d2ca444569769784ec534ad254b28b34a4bf05890a030ad64a865a9a1752904a4a70a551c9992a9384a8fa2a48e851c5685f92623c948bb12932c538950953262ed732aea6a4a24a0da56ada04a8b1224998bb0be1ed6906593e534a54650f))
(br 94
(k 8 20 0x11d24e0279124f88e97e8fa921122fcad21e22225e42ca3a8a6e858c4a92f232a48bb21651c6e9272824a45690f59c1262ecb190b1ba44ca094724ea4aca0a38dd16655d1f16a28c47cbb10e12e24c4ccbb11f374b70b71ac0892824f91d16a8f92f2fc51c9785aa3e58a921124646ea164a45043750b102184588bb2b54d030ca393e13ed496147c47c1948c84896a5897e12f51d5d0bf0ad17e9786e8970b549c12f5244997ea68c151c51d370b34742d51f42c948498dd2dc32c6e8b32660d62c51f16a5d8a685891229a658bb08d2b421cdd43d2506e9252ec8c91d28204a95f495334dc9d8a39414a4858b10659121dc18225497a4a266534cb04d87728e53c955149f1450b7534ad05ba9a8c8978a3a4a2deac84a92652cdd0499625d45b85b9474bc4aa3a8f89291905b95a978b143d53)
(br 89
(br 164
(k 8 19 0x11d1472325384e4a389529ca291d4ec4b84f91d2c42c47b47c224a310e14d1bc8e89288914731a07f254448b1534a293e1760b1464a75b51f08ca9a858a690e97827d1f4dc0fa5741e847c7d2c4a289794b474c114a1122a8a905cc530ee23e4cd192c42b812ea6a3e448588891d46d2dc16c5448589f0b64cd270ae1fc162978449322941f51913e25e2d97624a8889c86096e0b64f90b097a3a58849d0b1474bcbb47cbf0730711252648896a07d0da4e4bf10e574a51020de4684747309f534b102fc5fd7d51d2517d2c4a296d12411aa686d22444c11a4cd471764495267853c950c1132294548cf42cdd)
(k 7 15 0x4952917651c8890b23616229d2f1334643745391d29a14b18416e3084f5bc224339821cc23a308690308fe5b92e0fa51c474b711a25c9294e2a411253a164a82556d04493ea691d1192ec858929ba3c85391d1252dca0919163266aa88c955534b147c276ab855d474741fc54aaa09e0ce8f89d8d255d2f08fa324ec7911921ccf))
(k 5 11 0x3743751f25e42c5391122649c11233c8d09316e56c659ba9285d91f5544bcad85392a3051d)))))
(br 93
(br 104
(br 143
(br 110
(k 1 0 0x0)
(br 149
(k 6 11 0x3265dc16e678911635dc99a9248c222a4a7e5fc0c54bc7129223c25e3890e2925fa8a1872eea494524e2dd65)
(br 142
(k 7 15 0x14929a13354c4894d0cb2dc28aa993333d4b0a8aa65dc54c971912dcb985b9862ee91891b0e13e54c91ade4cd2f14b24e5f81e52f1912ee4b89789b9226789b9332c4204184cf12e598939332fc32caa832a7229a93b32b889789392f26624c5993e17a5b85d0910cb0a2196378b533c5e90f0aa92e5b90e2b62960fe5ba6e122978f229a3325a8b5a1e58851c9f09125c5994506725e628b52fd67)
(k 8 17 0x2ce0d6674b38524b32a648d2f2f448dcd19d15b21d8d0c52fc18513d8d13309d63491162aa8948ca31a4447d11915b55425e4cd45674ad0b734233c5682785997a888c8a522fc4a55515348dad0c52aa6145e89992f19ece87d0cab28554910235115143e8ad6642fc6517a26ea984dd3942ca3afa26e44c998cc8a292359ca9891a924652f0670914bd4712f232246a492728e4fdaf0b30a492267a1626e2be2fc2be5a95533d670bf4fd291551194bc918b12dc1e44a4b50b514548cb7145234be9192f54d))))
(br 136
(k 8 21 0x51c8d92925c1e4449455a428d234dc89899891a8a3149a82253504ba6a5245aa8eb49652523752f2b62cc9f89f96d2aa474bf13912f524a782d8a799d0a5a6e51ca7ada25e9593a9a89baaa09e25e3c91d2ea554ac86b17ea28dd087266274979132b45240a2bd89b8aea8e4fd694d46e84eaaa3e82264bc3cad20f40f4a4b4a5f49d2aa374810958979135b49d1555146e90a0b651413a5f5352ca53cac9451351e45142dabac195504e8b6958dd22451c5685496e204428fe09590e4fc3c8dd52c8e84e49d099b069a9292ca978bf14744cb533c2da634b2a8a1f4ae9ae2d24fc8d9592a650c21ca2a5e58415a9a8a5a52584ac9334dc1f52b2722ba2249f84eadaaa8a99554744744bcbbaba4a42524baaa4fd5b056c8db064acaa93a4cc30c3b95212e5699e3750f)
(br 101
(k 8 21 0x7912e24e07953d512921448991923a9789a9234dc48d6f0975944bc89937137555291ba5b95b2164fc4cc25e5891242c9181e4168ee518972fc44c9991b23a4a4226859231454d44fd690ad2962ee4e832a262a45f84f96299a9e29a0f2ac96b16e64427519079322ae96517712e2ca438c3a321225b4b74d42b43ca8a978534aa858ab6948793025244e4a4a664bc1269aa365145745ec9992952c4e4a6ace524a292f4744cc9ca269b99e12e27e2d65186308950c8993e09727c6f16942c6e84189fa2626e9989733d0f)
(br 94
(k 7 16 0x4a4970895a53523251416f25d3747452451d131352925bc47a6e5152315d0795348e853d4d18f4dc5fd6923623aa48a4a4e4b91922629a1735157926e26e6cd511672a651c8e94d4cd234bc6e96e4fc25230c999532da9b95d04192e03c986c7830d8f0a3a6aae93325d370c78874dc2f94f5b5692322a653d1d2262ba4bc25e50c419514dc97266594ac927043a8a9491956c05f44c8c94312e4dd3514526e94a7e3750f)
(br 164
(br 110
(k 1 0 0x0)
(k 8 17 0x31449c4894d27e5588d091a7e25c978518c65a84b84595658848d4d0a3a465144ba5e097a4655417d512f234897ade2251d2dc286246a691323651448c428a692223a858b316a9397e14621c9f8b113a4b92612346c9983eaa29b88e8b32ba23411a2254d23a9784b96e0bf2244b92610a0fa4ba6e09a1f53f27c21458858a9a2a417b2c489a6a4e89a889a5e4656504e90a2e85a8d210a1264e86911246846aba26e51d5509d51423628e5a897ac25146929a4d49c834a6e1351d08591d2269b867097a324b89796e2d84752f1395eca2811abd88cade9795b66448c29a18697b3221d472729f8d9897a7e634b191b16e56c246cca728984bd9942c9b8a890b11c09113a8d8bf2a2a38972ce13a2394f1694dcb1a6a11a25e5bd195947733c30c6782149128a53425cb50912dcb7a5e0b712f25cb509790e51848926a383493f0ee5941a4c52ac19e8d94d2260855fca2a460d28ea6e10a0d22147d2c4d7))
(k 7 16 0x11923a48c474870ab10e236679472fc4a49aa262da44cb7119226474d711d0b3554d188f23215d4d5911ae938dd12f23216224c252588ab1366784992e19e5985349f12613489044d6d2ba9a92b16d4a45998a4647d02fc932d49791a2a423c4cd6728e0cf21c859552528791911324c25221e1190a4649716d08533c278ee3069393a37565))))))
(br 94
(br 110
(k 1 0 0x0)
(br 135
(k 8 19 0x156b488c95a16e04890e928a31625685e54b24a0ad4bc4bcae89aa86c297305f464a7ad22a6ad832d3524a9f821c8594709aafe46cc30890f2418772756703c855af23b84395a464a331417c1f54f0ca03c946274c51dc53c4395a4656d25c0971941844b8ee628439130c556c8913f07d4d51907d5349593e15d224224ad23c6082153528a28cad94d051cb984490e15c61a5e2b2a18a34d447d454fc10ead8ae8c14bc9a85d25628c2d4c486193e9fa4a0ba4645192e11310e28d192da568c89190c325c89859314a7)
(br 91
(k 8 20 0x16108952489853a9a14d525190b549451c998144a3089abe4496f0c7a9e4b84b93e62891a4a24aa684494107a44c9195a9b8929822921355245251d5a40a56d1410449330a4474a1883244a081ea8a0d649ca28a21065188e8d2b4829e449275a479314282a48b52daa685254d49451c448225354cd191271291432f2574b396d26e4ad355a4b08b48894741129aa321332254d0974945f0a28ad474a6827a362ee17c9394d136a8829d494cc44d2514d2a646c958a6ad2495190c524e5dc8c8ad17f26d6f48c29a8c9253052f123099a92464b38b553431431549232a285ed2f4ac464c103d4951f)
(k 7 16 0x1124aca693503e89a14721c4cd132244bd0b1191463a9510a3a3250421d355944bcb4aba25e4fcc552427c2cd3f2561469a81853322485828c8d57460a4a1865349f97b2160a0a8a439235646297505fc875156716a13612e5a8b311e21c4688928a0d2194c514b4642cd2b4bc4cd1315326624430ac68c11114cc33a43a8aa482248709224426d133144cd1909b1665a93e043896449232b51f))))
(br 89
(br 103
(k 8 20 0x671f4468771524745241f40f410e529595357d0a5554b684991a99846aba11aa288f8810935b49786904c8e20d23e88153413c8d2d40ea5a84c8fa2251d08d09944ca903287129251d330fa58a4a0b48b64cd1327410e9f96f13351c13f2d499854a5609abf90e16a89a3e29609e44cb50998c25fa222369b8256445bd3225044683a978999621261bc1dcb109a892438b7a5e6595a12607d4d42d41dc9d17e2c42751d5244bca5ae612f534a291d1a5471472aa4751f04e82b4bf47c6712323eb582b44e8ce4983f04f96a0d2999354bd671968c8dd)
(br 95
(k 8 17 0x2e624a47a8e64c1f89aa3624e9186640e69a8fa9396d2ba0ee24d1d11a24e1362645281475553f1a4c129e0dc498de9185d492a4627ca7aee5ac0aa28a609122aa628998a34941129f926858628998c116a3e82d47718a4681f45aa3a18828a3b91a1f81e8b62d210e4694116a16c2889a97a9211a14957412b4958d28a12ebe91a9f96d0c547416a4acaaa7e56a2216d4fc948a5a9a4ac4ac2165ad7d4fd471514740ce4ad470c624cb589748c5242d6a4a4642d2517732648cb585150b06748ca0a922da9591b266b384696d256314195251494745bcad4bd1f)
(k 7 19 0x1ba2161446e96f23611928ca589ca26aa925162a4843a3a07707f1462094eae832ca725c28ea48dd27c32caa9234d452d2b49c888930b39372a652c5ed472364ac2943148d23a1024c92b12b5142043e96a37487161232224c292b1ba3c862843a8e49494a7e2aa28e92892a5e898a48a3933464b127c1cca385f2a667c51425e54a9213e99865a320c21fcc511d25e5a8dd21c0fe494615555251329d1f)))
(br 84
(k 7 17 0x1366791f4746b849c5553f32cb289323e1962692b11d0cf23a9b94727e23a97828c4745d29d270a719f33d1f52416893821d1f25e575492344bc9984391325e8f8cf27424a08e4953709989323aa487921ccf0ce10e5393635c89047d3f2b64d4891ae14f4fc9aa1e23e5b89a95b13544c4fc25e9a96d57c959a10892da9985aa3a88844ca29670ee9f92f23a8f84a51309aa269f88996e6599e568dd)
(br 79
(br 110
(k 1 0 0x0)
(br 154
(k 8 16 0x10f13a8c85183d0448a31221c4850852d47d04988926633d4d0be91d11d51c89214b689a08533c3b9362dc04d2952f26e0978664490a5384bc892754903e8aa1e42f8970991341e8244224cf1f41e8975240f2928912943888ea320cf12e8c85b8f24e9960a209b1963ea4a888ae89d14b022513232c892b2dab28cb0a50ca06f32c891f50f23a56c32c14c49d2f1ac43c1f4114b72244c8a528c4392e111294a701c48512e1115b5751f42fa4b87a574268a52fcc5)
(k 8 14 0x524979290bf0bf1334651f11a23e97929304524978a28a298262aca0519632825f8b2a5ea4ad224e24d2513713a0929335dc8d13a5291d30a08a5256944426c4288ca3e266889971635dc478a4a6e67829c4cca397ea682ca134bf14926c7723e31a0f22d4a518288a4a0894444442225294e4696d29aaa8ae82a92507a4a54d2da514aa99614d44ca592f2742baaa85251101892f63452a4a05921c51cbf25ea2818ada292ae91a2ba2ce52d55274c5067a9a2668f9454653f)))
(k 7 15 0xc50c527431430452aca33c6b92613509124a5155d25e182144a291a21654451d6916a8e97e09b091314a8a5e2c4439332dc232495472ee0912664d8d224ccf085945224464cf35d490a5a1e51c1829289296e147474c54bc2dccf08935d1108916e1354bc6b92727eb485aa46568dd))))))
(br 96
(br 107
(k 5 11 0x24a8898a18a14e14e4a89f08d13ab284f962498ab96521418a92a229584f9112ae6790b)
(br 84
(k 5 10 0x2aa4a48f94e27c4749b08f94e24e16e8faaa26c9292a12a87813a5388ea821948911a678dd)
(br 103
(k 7 13 0xa28235470da0e63b8972fc2665fa3224a0da3f8a391b2663988b26c47847d3321e5388993a049462a4614d3f0aea4a9793312f111083214a70ce24d4b14b1363591612f27c5895510287814e18c998852463e82c42aa3e94e9faba15627c8d099a9e8e91612610d1b2fd2b)
(br 97
(k 7 14 0x24a4449f1292f429a2cc24aa497a1742f51d1594ad4749ca709494e5b825c28aaa94902da3a8c826a4e18d59ca5a7e4a89f892a368996610f29d2b08784749525ca724a5ea3e16e1663f89714e4d817a4ad4949c4ad1f11d0a697a87a3226d0b)
(k 8 16 0xa3831a4b8b291151cc51452249491a16d017a762549322246a4a28e5885884993347c4ed7713b5acaf92f252a6849c99a764457d03691b1254bc9498a18a4481dd252c488aba1161eca192929c27c28e929552b6628498594cc24e9c858a3a8580ce44a9a09546c4d1a52369294514531a2d43fa3a12e46c8d47c2043148f91a24e49867027c891628f92921624c46a9a11a5343d09f12c11f55495044a9a3695d164444315391120b64984b1623ea7e59822d470b549c9990f23e4a4315450a098a4f8a291f21610a538b125447c1dc2148f9715b45957d15728ea498a2de1dc9314742c9391a25e51c9d8a48a4946858b6a522ae44493aaaae82352f0588a35745394b51c12628c88a7e9483ba3642c998588e194731422d0b2669389391143d2511f16921628648839a3e2d442ca31554cd274752b)))))
(br 84
(br 107
(k 1 0 0x0)
(br 103
(br 110
(k 4 8 0x4b822cb74ac5051b5149188da4a27e46cb3)
(br 104
(k 8 14 0x14b21c9b84e9629493f25625288888a922664fd2311f046ada32d2911f4ec918ae85991a2b52f0870cb1e42cd4b15a4e848d8d14957421d7d565452263220f2af887aaa5d41dc2c4cb11e26c554959664e8959235f45a8650cb0b544c4392f2b411b1e499949274be83cada2d43289a9a81dcb127628e1662225a90e32d3303b96232c5b8ad1868789b8438149361ac24c3b25c5b44d0b70655248b0619128789d91f26e65a961111e44dc6594934a5885896a8d81dcbda36099b72888f255c0be458459665a90f4bd1d)
(k 8 19 0x4744283502c52328e4ad5d5545294104f9964e84d14505d2c425c99aaa4d84e96623632825d1d31a4fc999452ba3685991a11330626c958a294e0b626a252af99652430d1114421eaa8b70a4368ba1942c44101455d2ac144b714e2cc5916a1341e816630c8722451c5f429c658ba4486d09a47c4cd0f2c42c4b504594e4a422c9990f0b30f5a54bd1d1131121165391a9281fc8711f05aa4a8881e9454bc635594fc23e9faaa0ca8e82ae4386d4fd5d04988ea22aa81b97d093554aba4a27c2d4a08374bc6593b4d4494aa8928e62dc2b6b08635111964dc7f2e211a9c9592ba5044cc6353523e5044e891a72445554fc28e99a963464951b12516b0cb495552c2276a989da3e87a260b521c3389308888d86724c3d8aa8b64bc8743c9da562220674ad5913504ec9728e59c3395f25653d3521e4989b0690fe618878e6a584953511a97843caaa524ed131acad)))
(br 110
(k 4 7 0x9292f46d1f146106524a994b2f45153f)
(br 101
(k 8 14 0x14b4741ac5893e2fa1628f80f24ba3e4493f18d5b442d5d4941624745989d5544792514947c9513f13f09555459a3e2aa9a95a0928ca5151f0ad5043ca5e25e2b43c84cc4bcad292bb92e2942c44cd2525e9185693314a2c85b4aaaa612e2d69492f49c2749995d0a7a3e8ea924a96e2362cc1fcb111e27452893ab616e2549727e42c47d2f3442b60ad56c9d16212e3f8ac8b1252478b734417d56c53912928949412aa9a89292f2662b447d6d15d26a9490b11f1134944e8ab584644be90b2ba554d14fc4d42c49d2950f)
(k 7 18 0x1290328ad2c255431e539129fa1e5240928caa384945192f51c9a8a497a4484fd5524a568aaa3a5390f49c11d12aa494e13604447b2b4ab92a538792269f813a4a8ad29d2725614b24e17ca72462cc29c971cc07f224972dc11256a360a98871eca723a87a3e09f8fe16e4ba3e27417d47c8e92e878aaa6a6884fc25c9fa3e24a328255271464488f95a14925628d254bc8794e3450b)))))
(br 94
(k 7 18 0x3991d21e4ac930d214e28e12f27d4d0f6474b113f27625c5b9230b14bc2c50f09f0939624984b94e48d4749426c4cc5353f24c95a3e2c22be4749792b645291f42460ce4b94d1f49fa1608109a4984094e2c84f87913525613b5357124c24c2f94947447d4511d42cd12fc23a25cbf23e598dd)
(br 104
(br 107
(k 6 14 0x12e46c5452313e4ad4918d4fc11b1463e83989709751cbc92b1475bd6d52425ea38a1a4649ca8a9a58848c97a9221493ae614924e58aca0fa8890b)
(br 103
(br 142
(k 6 11 0x2d83ba1e9c8930e608b27cbf09f23e5244796217e4bcab91146c4dca4899a5e1623323baae2468883490e07b2c51f06924c1352c43b8e224c24c912fc9702dca492e3491113a1662dca394947c0ec4b91b24d4b)
(k 8 17 0x2ca4a44992310e25e21d9d16d634ac8a5afa23e4bc8d834a5248cab83589490e615112b424c1345993e244bf13b0790972fc58a462924650b26e52c2ce3f8b3a328989b9334a41265242fc7b25d1f13f2264bc9b89f15a5c4c794b06747c4bd5746d4d0b10f214951c9f0959625949482364f90ab6849937162278fa27204d214408910e6a687a27e1cc8d95a2da2ac56a1e25e2c44452917e4b8c692909e0e6568ba28e59c236498e62c424c4d0b62268889f9114bc9d02d893134328810832144789112e126b689791914946c13ab2a22544948fa16d2745d09d86b5cc0e2d6a2255cad52d3509310e6e82969f91623221c9192908747c21c5d4cc35810e3d93e2ad0f13316627e4590f2fc5cc9f8bf2321acc884a48f90e2fca889d2924dd6712917e2448f85f872ac92325c1065284293e25c4ecab93a47c2750f2c555))
(k 6 11 0x948245495348e88e81d9655249488e95b1c40b2a689a29289a3e246b68136a68fe28c1944996d122a392b21e1268ea1611627e29422c7d27c9389709709627c0e21ea468e825d1d43cb1)))
(br 107
(k 4 7 0x6789289d14e4ac33c56a224f90b)
(br 103
(k 8 20 0xa71c48d13a47424a4bca752c125524a70a389293305c3392f29c4e89e3e89d90623c4284983b8931cc24c444499161268ea4a1621254ec8d90f0948f64cc61a7ea692b11923eb6824d1923452c4d5332368e97e0854d4879060f620c3991b15147c4e8752a64ac44425e1f83d89a16d3f041a964ed2b1c42041492b1dc4cc4951f12420459059d134ec978c6a6a4c89d91107544c932b44948f27c24c1395553f11152ca991b1fc0ab95a19d3f093524690b209e3881588fa724dd1b49426611a44c4448709f2fcad4fc47d5311311f4951b0ad1023e85f88d90e475491cc3c8a592b1492221dd2f27223a19cbf22c24c4582b55509d89e928a5a3a3a83aa3611b1263a86d5940e29783c89aa26998aba3622c9d464b312b0b321cdd)
(k 8 19 0x368ad01b47115a3f89793a4acb327d1f2161350266498a703894d272bea769aa4a93851d0f4644d52f27c8f817c9f03d83e9264fa6624a9484ec3d96b25230d2547c29a9d92f07122cb1012e6643da9a56c9985395a9d93e48d19053493222928ad12f2da464a74d53f13f2328587f1490a512e8f892a3a08d9132b51f0974cc4ed4913f13e8c81f5274749311d15a16d2b1274d413924c2c8714fc9591d4a4b32fc0948da1224ba6a2948f93e5b8dd)))))))))
(br 105
(br 136
(br 135
(br 139
(k 7 14 0xa11722f4a88575432aa3025b49ca52041aee568a11765b433d252523055104ed6f33ccc93908704593a56a5212927221d312dab2a8a978ae85c88912213933cb51825383e94a2620fa5d8cf2524f84884114a224a882448115cad17a5f8ae860860881224618468be262304a929c29cb70ad27ca3)
(k 8 18 0x2ed1926223463525097897a4ac6811a25b1a28d452a416a92821c3ba4a28c495912b25497915f0a94bd552361124a4549594c55d0ad1462364c4a95f46e89c91d0a2a8e2d413a1b433ca2a3aa3892a66548a39554e44c45a9811554e57904dca958433d25172375514bc4bc515195d45d51f25214e2dc979751332fca30c312f1391526195a1521465a94232c33cb909c8fa5f8dd59d3505a885972438c115a13e2a25b460b3e5f8b3b222da25213a8c8b92a216a568569312a5550a916a2e45fa169786789c93e2a55901724395222c5f99e2b25a88927e305254ac514142464b542c988611122162dca909284fa5e1125b856ace0da519522d4224bf0b517e85a521a32842fc4495a2a26e9222aa10a5fa3e08f2849d05b87932c56976304bd))
(br 153
(br 94
(k 7 18 0xa993509d22602251f5449726e166608f228c9f2d227a13d25ebb8c11baa8969056c7954c518a48bb4bc47d5f51413a3745c8ad2321e57f03caa22cca2a3e9a8b885495b1828f89ea6eb396e2a29580be374bb25659c2849d2525baba1220ba92b47c7915a2ecb7226ab8498b706f44d4702a29ba3e28caf96728e4bc9f4fc0ae4882454527e4488582da8a4988f96a5f84489316a2a44e93717627c87)
(br 89
(k 8 22 0x9a89ca7a28c1132b55d27251c9596e16e9b85dd2f2268e84bd3929ca593a2ec2924f4a5aa244d1f11911313913e9a89ca3a272c08bb1350b709e97aba0f29593a09e2ed3f33c29247cad93128e2926793a4dc33d3f51423247c6e8cf2624e843a564fc6111d25651c8f93f04ad614d4256134894f44ac9e87b49425650a3a23a3299e16e4b88d03da7e47c4b95a5485d89d2320d26e93711947492867a8a0cf2a4a29252323c85487947c6d13d2fc1534bc8723e4dc21c8f93e0bf1fd0b023aa393e3393f2364dcab87b0311452ba4a42693e1a48713927a2fa5754908ca6a4749ea9610e9581a4874fc52d3728407a0a62e86d09a439521574f49793a03c8e24f83893a2b45488e6784649790e27e47d3d11a27c4bc4f0cf44c5194e5a85b8a325625e5f85f9362a45d81348913a3749f11329cc1)
(k 8 22 0x8ea8e15121d352b24f49c8a38f26786e803d0fa9f91d284910679429c97e26e958ad08ea3227e9e88e91927a508979392b44d47913f13f2324a48727217f4fc4bcbb52449843abe23a21c98a8e1ecbf09f94ea982593f27a57ca99394ac495371ba26a17e5393f47cb513f08e9424899627a0ca92897a32374c10568449ba284498a713d28a44d1f4d45188f8932fca38c12624dcb727c49409e89a92145145675492da4741824e5494f41026795a1764745697234e2a2a4a4a9786080be9aab697969262a98a48b09451355b44d52533c609312a6a389c847453931292a392533d2b04f48999e304b4a924c45691d24a9b8a984e87916a2ba5089795a15d494be972678974fca9)))
(br 103
(k 8 18 0xae87a28a26885139474b508e8c12a2a393128a13d51d352fc4489c8a51824d89b82096a56851c9591d28a4fca113d0da4fc9586b12e5684d4ad11d4f44489b2569889a97228a1392ea25ca884fa8a26c619421424ea7a1b45c89ea3aa49520b60a163444c9b93a1291529e9195145ca7e4740f24a55d13d2a44754507909d465394d426c5ec2756944ca295717e21d491350f22a4610a923223aa48da03ea723387b1132b42b47f0bb8730e21e53d2ba1b4104ad27c4f4a495213e1ed1d03ca7a1fc1247d15d4d4a50238248ee8983f8f24e96a598ae94504dd91224a485153713916e2cd6d16a4a42fd4915250a7a26e1222a56d2b45b45155d2e517027a3aa72598ad12252cdd)
(k 8 19 0x1452628b89c812e4e42cc9f09f2b49d1492525489c9ba9789aa6e5b89c8794fc3044bc2b4ab92e4e86085993a4f84b89f2523f86089f8c1274b68dd1d5174f44dc9313d0a4a8e5e8b325e1fc8b92b2725f813d27ca295721c3b89115ac38930b313d2944f44c49b1af4bc2249896627a4c4bf27c1fcad1728b89e844cb51825f88ba8aa38978b34dc292978bf0bf2ee17c2fc8712630d3d13e4b85a43ca5e464568438c345cb71ba5d84d55309f2b22e45f8dd5442b46ea722a613e2d49ea6a5446ea922a26085a93d26a5243584f97ea28a88b71822920c30e6a992e26c5c8ad26aa28bf2f42f45141c53d2625248993707928a4641e4a115a4c57727d3f0b71822fd2b03c91212e1e4b71662e427cad2a51f03c89794224d3d1722fd1d))))
(br 142
(br 135
(br 96
(k 6 17 0x12709ca8e2753b25e2322aaab90b25454430c10aa389c9629d8bb29c85a6216292809e53899214b92522f51715224c8f88f)
(k 8 17 0x1b42d43d962a997b0ad08726a3d93905f9134e4a894525e6793e232544b4a6213a0464794e44889d51cc9867a3e49ca8a6a09110a17c4e9934d4ad94d0dabd92a1510a8a5e19658a624e421c2822b4a12766786d29e898998f6515352b654855d3930253417267b262a25498515128abb8aaad217ead9315c4095274290b21f4928a91311625085d4cb2dc24cb90da2b428a2e49328e252859692fc4ec16e9985ba8e2da4958109524c2555733d35179262a6aba14228e2869d89daa24a4bf26e2a214760d391525885453b12a2524284e4a12c454b023064649a89daaa2c630d2555c51ca88990bb1625d4b790b19e18551c678a7a16508a89472169da72172369290a712a33c0964eccf2dc5d89b8a12c45e85884f92a2dccb27414729c85946254a94c455cb982a56b0de2d65d8810872dd3105a95d4c5294bd17))
(br 141
(br 103
(k 8 16 0x14f28e0c62ba31654c2529e8b953d732dc4954745c4984f4928a3aa2c0856d2f4c445cb926e9a84bcb74aca112502f925544a089e90e2c4a90a8a6a2a22a53d12f4ac9892a09525e8b8978954c4b904e8a928412a50aa259aae02fc954e54716e55ca29370b704d9764fa560bf136948bb53c16e4a44e9420912844e92a2d412ac093616a2fc9f03b96e25c618c607d1dcbb45c4ac27c8b97e2dc2d5351b444c948c12e40d69425b90e44c21c4b92a28e4d8b992612a37851d371dc252369624942525085912a9e9520690a38b71fca1274264284392d42a46d2cd49)
(k 8 19 0xa9099929284378772cc1392ba2b52f03753c20d532cc53d2b2c41825492613a5e8bf2dc152978bf0a92cc2849d21c09d09d2a52f0fe2fcb712602969793a508cb26a2fcb72cc274978b12f49704e83c9662fcb70508cb2dc3f8930951422b492a8e5882dd2f4cc9f01692c49f5442cc6592912929a5096e30c4a459a8ea48ad172292292598a497e1492cd2b2529ea4e1352fc49cb315a2a4524bd1725d8a48a105996e4dc5e86f0be17abb89f0972ae2f47709f16e6585e8f612a60a7a1732a69e854aae2d6a4a6217e2a2c98cb15a2e45082a4b30fa149254c10e213a2cca10972b45cad2172bb82dcb78c603d17ed596f13e29e5bad665d310568b90fe214508bf25c1fc9f1492d25b82e4bd51c2cccb4a4b105c92e2926084b95a0a492e24a4faa213e5e85faae9881f5490bd4a49c8990b489128a1c497262658a94f42b4b72ed17))
(br 137
(k 6 17 0xb71772d22c22d216151c5b96a508c0a5e09d8b319d4731e21cc39431732dc13eb9a5e9c89ca3e67847d392d23da6a55c27537)
(br 103
(k 6 18 0x5993b0c08bb00f49792a2b42a85893e2d4a112f2ae342c1a3e13e49a729a8274a3a6a2fc9ea8a2ae5152b093305191532a454d5d)
(br 147
(br 139
(k 8 17 0x5a427a2b56928e5d96f1694a432c4bcbb0912fca704ead22445496205e93abbb2612951451d391454f44f49109d5dd8505fa920a12fccb1722d6bb8b5b262d2c2861b1e1bcb7a160de42c05e4b87b0bd1bc5085b0ee28c16c1d4a329c9d02f8a712ab49770650ee4949e8ad1bca909d0ee32c5d8a70952f45093e087102538bb28e42cb50b114942cbf2cc2dc5c81624f425458aae28ebaade538851bc9794f0a70ee4b89f09f1629d8a38389620ea858a19760b751c9eaae5f858851858a321e4ba94b17ea390b2520fa4653d17213e9d8952cc1bc588b72f4c1)
(k 7 21 0x14d0a592a538a484f4948b1524388ad2dc524859822163086d0f221c5a9661491822d4b327c5242922ecb52cc0a89262dc8b4ac28a42c9ea564a92f304304a29331664f87b12e5f85985889d23ea48a2a165d4525510b7304bd08f98213a4b8871864bc42c16a2d260a162cd4925e5acbf09596a25c6193e2925bae20934a49c85f89752417e28e59a925343ca4aae84391f087126478a498254935))
(k 5 12 0x32cb30b716a26aa293947c2cd4711f2f51915257495937))))))
(br 96
(k 8 21 0xa39392dc5d8ee4cc55446caa8a3a8aa984bd334e4b394d0bf49d1f026d1b13b29229243c6d0bf5f49ca8e28a9989713b2929388f96617eaa8a48cf23e5384e50f0f424e269392661dd3d10f10a12a8f93a4fa7e02121e1cc9511620c4094911f05ba3e5f842d4d176878da0f442c5d09b2743e8a2aaa11b33d391412169988f85394551d271470ee49c9da4a9586789d09d27609517e43ca71622aa16951d3d0da5dca2a9213a9d816259a7ab28cea529389b1dc2525249d2148fa2e04489516e4ac266b48bb28a4ea4e2c4859662c25351f0b72562ec8f09716e5a493a3643cbd)
(br 90
(k 8 18 0x2fc4fc8f92527c24c9d95709f47ca3a6a14a5b830816d552cc14752c9f4d45d99e04fa3e13e53a7630c5b84f49da7e97a4e09aa3e4f89e8b329a5f90b16e10e2cccf51427427c4e91f16e13e14214e8999e97a6a4c4938a7aa60a14bd3d29a2762cc9ea7e9c8a385b822c5f02c9425294e1429485897e2741f4bb4f43685395a8b822ccf24e28eb6893a7e2ce9c817c9f166a692f22e9585b859a2e09994726a52c9f2c48597e5e829a438bb4bc49897a4e2cc1762754527228e978a393924e498c347c2cc1d41dc52cb32565092512647c4d54551cbb897aae6785f97a26a0da9789a97e33cb746c26a97836a8a1762ca3e8115390b991f135352ea23e4a52b1351b54d27c25647ca72ea4e83b89786797e28c9f05f92f27c812b42b415a5099e2ca2b46d05686d4fd8d06794e4ea2e17913f284419261464e8bb2f50f)
(br 156
(k 8 16 0x10f13551c5d9652b642c14aa38b392f4ac47c878a396212e998771169a8fa09513e5888794e07a21e538cb27a5b810b29cc343d3f09f23e5d8588931962dc2c5711271ec0ac20d2b041a1e9a85ba664a826d3525c4ac8b2b414749d1f2a628425e9985392b49cb721612f23e14212a6628e3b99e26649cad2cc9d12b24e4fc8789f12b2ca27411f46caba6a5989a85096621e4e85089b1664fb1a3e823e4cc67a6ab68ba12b33c93a8a494a9819c8f82844e99e8790b25428e23e4a89a1949f14714a56c4fc8d93e12a958971f447cb324ea6850854d2f2cd3d1e40cf29c4d4b12742b47b1962ec428a527e12f2750b02dca72744d48524a3e82c8bb102254a285544f9574f45c4ad021a7abe8b4aea28eb285697643c1bd4527442a4e47d17)
(k 8 20 0x16717e8794b17621e16d2fd2b1b451d270bf0712ec32c0d599d2ca4ed8b21e1b4529122644d2fc53838976a693e08947c27e46c1291044a85f2fc99a4e0932fd0f2244393e0ce5c8499361024a4a30a996e5d90b2f449c2944b89b2ec5382946d42c8fa2e13321624e4b89b2f48b8a71742545688d8950ba6788714e30c2b49593d2762ec0ad46ca487525446cb79668f96e14b46cbd22e08f93e9f94702dccb53c21c518ad12a5249f27e5fd1714b22e95a4e12a22e22ca127e4acb38cf1352b429c5b9962ce5e8bb43c9d))))))
(br 135
(br 136
(br 93
(br 151
(br 104
(k 7 19 0x852521295d4c39532864fc5c84e991514ac9815543c919099aba4c48c9654d44d44c426a4a55d5548c93a18a2522da27e5eaaa50cb2933274274a915aa2ad202eead8f232cc8aba4e9314742624cd6d2ba47417b2749588b16e2664fada2b45499e10ead8aaa7e9c8dd1430ae90e2f531067a8e4cd1d13112c10ea589ca3aad84c494b064d46785cae64cd770ad93557425a7e374b5)
(k 8 24 0x2725a45a55328654417e29c958ae8929724ac8d2d46296d16d2749f1ba47423a5b4ae89c96a23a5c8dd27d3505f0aaa563749f304584989352da4744d4c5514322448aa90b28e28a949354c44c4cb15a6a427e57495aaa5b55124a66424a275515e424492ab202a644a8ab498a5644913f164224c11312d46e8b4a321963c97a15b2a24482aab48b92b4b6851c8b2366645a95d4c4998a54d426a2e43c912b88bf88f08b29cada7e27e13f4d56114aa98224124b95552b09f91a5b48e89f996116568b718211a53a4a548c688c850ca294a28a9f96918c198548ad0bd25c4490611e2b4539462b664d3121c4c41469886f17e18c890a9a8a5284199e3982785690e2e45199b0e65ad7708908125cb48c126215a20ccf12915a5e8514972324e4c530d17))
(br 95
(k 6 15 0x28d550570a53148126a2722e55d1168b822e54d292325a8c52da0872349aa72272268c127c25c4f84b91a224558c534422c13e29455a7e12228643a2e42c448c12349aa8a039a868b95a2723041f4688752d51d)
(br 165
(br 53
(k 7 13 0x16e2ee2a4608dd4ac14e528ad97722c2055315237451a2e286678474a930c12e928cf2723749591d1310ad33c5c8c512e375351b430c4acb90c545c294a714f256bb8b59963749f177073186a388708515a5b8a987310e5a84b8cca524ac448dd45cd1)
(k 8 16 0x4484095d0468b8ad09f1ba5e8d115223c5381f49f14e31429cbd04b9726884e95a0a72f44f84e9a24798611e11e8b8ad94e2946e8e607e2dc3146ea360ad33c528892a44e4b29254fc2e4448a727e23c664d10ad244aa8dd57429c488b91125757505693f2a4224c51baa884fca910645c46c9f17a0fa15a4593f3444aca705caba528dd2d40cf20cd10d223c20c4d4a746445c6888d88909a8a2554b711e5495a13e11915556c4911e688ad1f41a4419390a5464c51ba4e90e05927c448678239126885b49f0ae93a22433c473447d09308e17853056d391723e8890b946497030cd1116224cf20c2a4b713f2565848c96d23a28eb4844ab63048f09716e0e6689960c112e5c92b2da4745ea4a37479))
(k 7 16 0x5c91a439311965945e85495a9f863545099a7e2f49890e5b421d710ba68843a56574574a88794945144cd2b1ac6e832d3503b089204478cb0e68b8a70a72b410e538b691709d60c9291d314274ad1dc29d2b12556416a4647d18a2b4bd0b0a7e08729c21c8f14ac19523745149584f95509d22436aea60c2a4b704e81ad4516a2e49f5d41122f90b1dc2d47f05a89f0492757521c17aba96e2a4aca620bd15d2aa5a88d112475752b21e497344a3))))
(br 101
(k 1 0 0x0)
(br 90
(br 94
(k 5 16 0x49412e2f24991d26256453a4a24aaa97e2ac29cb715203a942a2a32274688dd)
(br 103
(k 8 18 0x2ba94824cbf2e48c86d13a296094268bf14517e15aa5a522a28e89d04ea962fd191190bf2e5394d42e47915f0b9040a6a5686d1352aaa590e1e42841e487474a909f2aaac8186568929312324e53526e2324e8619524fa5e05f8fa1b55d05447d155474b911d4c44a45488309a509194d44bc9d1ba45862c671162be5485c93b2624a48ca6a2c608b0d2bb89f9525445dca5ac6aea4a3044c4aca722726ea561192745c8ad0d65cc3985f4569064ec31a9da5e2a420d4308325e39a9605d172418368831acc30c30d6ba86e8f20e609f1c4229865fa2e03e93e4384395a27421c3391b08710c0fc730d64b84396e16716727ca28b721c2e94b0971ad6304b89f1d49484d0ba1b4a284b93a3748b0971192524e46b0408693324b894ac6438aeab223a3c8428439292aa10eae93910ab384392f16350d4b2b24f90609d2662f2a1a5e1ac399632acd1)
(k 6 15 0x774a47323e28c8e8c309597e0bc474a912b4dc9308b07d24a564a72b61d498853a8a4743fa6634427c9d0d142c2e4ab)))
(k 6 16 0x12a53931172314b684ac5f49792b4fca717e17a8b809554cbd256538b90b92a45589596e9484aca714a2ac4a89f31555053a322fa45c22c1125392a4e8bf13e2a5550da67827c8d2fa1465e8b699e2ee4acbf4948e8dd))))
(br 142
(br 93
(br 104
(k 7 16 0x1411735444e849ca332c5a85caae2668f84484b93a2522d64bc2aa5ba52a8852c895148c97a22e548544970632745b88b8b72a48c84b8a213e2f84b8da6582dd292d412265a7228a2664ba3ead8184659895548c88ca725040b75758f1024d4b533a0772d4aeaae2ea26a4ea3e11e47c13eae99654a62046d4727c4712e15c8b88704e99622ca886323620ca19531dc1165888fa265b82a64d4630b125e13aa19063b8ba94b1cc8f8c355ccf)
(k 8 20 0x4f8cf24e25cb90ee2365688d8a92322dc569163141125b8bc844c895a45c84e951172989192724f839854a266782ee4949719e2e49f4cccb08919e24a25e9894f54423c67972ab85f8a30494ad95a5184301bcc128ca717e3b85f8a32e414e62cc986d18225c628ee33cbb90626250cc98e617e1464f8b70ca1bc53c5d44ea8698808ca324e4b8588b720c20ccf32c21cc5aa61822a4c345c554224c50910c524a44aa24645445b8f213e10656c439371455a49714e23c106629964e89295226a13a0aa56aa2464b8a620ad912a88a90cb0512b444c4a421d69152544a70da2b4428b1225310fa1e413abc84387908715119650c9ba5e4e894a264498a2521e45486d2ae4c5255742a4b50a32266097a24a2d454454d672f49c89a9522622e456aea3051f))
(br 101
(k 1 0 0x0)
(br 97
(k 7 20 0xa6a524648b812aa384f175051a325e9292de8b88baa2584a709d8a329c3c97542cb88cf23e6086d04a92f45ca9022ea394e42c8f87f3046795d59c0a1574bd112041a324949886f2f4a889323e538c513b33c518a927c1722849caa20a10e4a8af213e8f84fa2e2045e86793a9a8d1)
(br 84
(k 5 12 0x25c25c5888b4d426a508b10ee4bcb714e15a3984594b2264984bc7345c29cc10ab9a22c4ab)
(k 8 19 0x12916234418c9481ecb134454d1f0a723e3984593e07b4a4bd01eca745ca356c265350b105ba3e1a28589f56c5eb26102021962509a228c45c2042c94e142b89161424f812c5ba525e8ada3e28e9aa6205092e4c49a9192f49302c9621e45f89d8a2a6a2848b0730b12a24c4898930a1926a389d8ee1434e48515132669d1f4d49f1351392dc4f91f126b884d48f8692ae5684f91f2fc6d0b922e13e2e53925213a51c5b893465530970a3a723028c92908b5cca104b9192725b8a99422744f8b685b85b8ee63c4f89d175285292722e55d0b745d3b09d5f41134e4a11332728ca6a0971569a88704b8f65ba3e6899e179094942ae919494aa9315340c60a38b74ec4289f1643c89520c12a4297214c12a538f60ee15b22c6314728c0c293129ca351c3155b08111928d0b14733c544b14ecbf17a8b91f1262acc1)))))
(br 96
(k 8 18 0x1021b41b4cf049a3ea681b54d11ab988f93a14e11a8f89d30c47c3697612f59485842d4d4ec27647cbf1862766794b13b18a9793312f42d3917d06d172b68a70951772fc19e30c955954d10219e45853ae655c14d24cbf14629a61a7614e85828c8d17430c9d5152b017e3b97519ebe8c333aaa82557d21425412e6188317628c55441a765393a8b811f59d3f2b254c4191325e2d22522baaa095514a6abe61842cc3266c092b16e5e828a49a561765e8a58bb0b18ee3e88d45d25)
(br 90
(br 186
(k 7 13 0x45c1b468494a2e6140308fa6785f8b92ec4993e175355b42ec1f49f27424c0e44999e2dc978c30b70cf4d51711622eaa95a14a33c8f96526a12e2ec518ab2b44d444c5099e2949d0cf08999e47cad2dcd1053a6a21434a438b7162189291292849796f2b65954d)
(k 8 17 0x11f02847d33c2fc6d15a13ad082fc6d13a28456a7e2c42ec4eccf535350a127e5352f0b2a6a56d5324a2164cc61827eaa94d22c9299e95809d33caaaca19e85ada19e4ed8d45c33cad89a89d99eb682156d23433cad3440d61e49f129344276a5847d673449f8498664870ee9a90b2769589a84395a15a68ab2678a30bb13f2145b8a145c4fc539312f425242c13aa599e5088f1915642f4a304991f27c469726184994d1322624593305d8a706d17623e56a9a4fa6a0b24689588d20427629a498bb27c4d4812ae9f8aca1615711a5d8cf14e116569291428b8518a713f26227e3a9420311d4dc84925c27c712f42ec2ec8d14a4d4d12fd45))
(k 8 15 0x5f8da17e09914a5f8da4f9171170c56148d1351e42dcd103ca364fcbd0a519e04d1066890e10621c890b714a38811e4497a5388b95a4e846827ccb1e417cd108d2fc36ab214345c3b92b04e9a2614595350d132c851ac27e8b83b88f1a224c9d29a27e2745b8a715a5e86886889d24e6584297a13a2247924a2e49f28c5944991f1330c529a0a69965946d1e43149d27c56a6a0c347c24c8f8b6a9aa38a6a5e55d3f09342c2742fd3f0850a35b45694a4c43824098514b0f2a292542c1dccf45c2aa9882da9aad242c25d5b1474c4274cf55c5cc2753547c0b6a6a6793a13aa28aa91a1b4cb34539)))))
(br 93
(br 136
(br 162
(k 8 19 0x13c5e93d51c16a4dc659474f4b689e98a2e5772be2a6a58a99514bc2daa79372bea48b6a6a27a13612227d3d04e97a5991213e5449b9721725189789d10a04891a25ecaa9227a645291721029c92e19125c3d3142d4ad16525251c53d3d15aa584689497a0d6112518278ea0ea3c92e2523f8a7a8e68a2e1312f42f49b9522622624f4ad1468b8790bd04297a8b89ea3e2b44dcb485a8e2979a2054a4625c388a51e4cb0c126a5251909797a54c5f5171193448f98a5b85a811260aae45c278792cc2cc5904da2e4582b46f11426c568a496643856a6a2ac16613c4891a4749f04996a6897e2620b31e4a58710b34bc2b4bf0da8b8b68792e40da0e22b8b91128baba0548512253d1729f84e898a5e33a13ab698527e3683595a5641ac3ca7a2fcd113d46427a448d109d2ac0e4b50872cc8c8598d12fc144574b52e54933c1374f4d10b52b4d7)
(br 142
(k 7 15 0x2924ac1e44d8ad27a4c45f85e96a9787f04d96e0a3575231262244e9a2272598548b321c2d42d4bd17e4b8a88449822d42fd390c11e4344a91724f83784f85993a9a8a89692624f52b044a964bc9e87916a5489e85aa56568266a792f1e45757d03a97e2ee4d52f31a4f460d392d42d537344cf)
(br 110
(k 1 0 0x0)
(br 96
(k 6 13 0x45c1171449b17e1121125f91a112be846a7235c1649c98a1661669ca32055224d495d17a13a2cc448bf31aa4aa29e8b9)
(br 180
(k 7 20 0x459a24ea8e4fcbe93709493a8b8a517a136988bf4d4488890bf3142f40cf5b535344a905f8cf4d411933c5aa6a5b8751355f42ae8caca5642a5312b42929a9792daa882629794316d45c51913054ada4c4b7094a625fa6a5255d)
(k 8 19 0x2262f2ae899afa16a8f8a4a5e60445c575310d133c22cb90bd2dcbe96d5d4131574b52fc1a25ab4a3320d1262248a92d45fb220895e4a4aa230a5b4790ad89799e04e8f2b6a8e5f49fa722f4aba322462525642d52b3022925e85a92216a54898a7216a8ca5e196234569491b90975f428c9d4e46349c96a15a54a2e1573449885252b1590a9525571571fc4d5330549332241dc4b8b734456b7216a48aba0b531a0f2999a229656a72068aae60cb512e26c659811122b448afa16a8c99e2923449f89117519e26c55c9b8a497a25cb31062445696a8f83455709f062a728b9221c431a5a96d3025982ae1a47115a45c689832565aaba5f8958d5a924e42ae8b91a2921363496a2fcac83594909b2d4bc822e6291f5248d244234a90bd135152658bf16a3c811abc9126a4152d496a56aa29e84e4b695d45c58c979372a24e4b51394acd7))))))
(br 84
(k 8 22 0x292214ad8cb056865837a6ea084a56926e328ab0f24485f05f12f28a1263c91268859d3714f32d232dc608b3024d3d1964c456ad24940ce658a28ee26c1acad07911d411570ab9263c97d29268824c898791bc2687a0f2244658ad144162ab92f2e65583b848a922cc359251255ccb50b10b12d4568790d132c928d215151c55d6926e1962b4b70599962d456a2e1260f224cd124a3b8ca25e2c48990a67844c0895a547524b987914755c19c3ca5e0de8b99e5c82b4918919a25b8c11722cd271ae8e91f)
(br 140
(br 96
(k 6 12 0x6d1e4589331451414ac2cd5309f1472bea49574fc27e49a465f85248f93e9782d295a8e47cab99e09b4bcb70c096e5e8d7)
(br 90
(k 8 20 0x25ea6a724949e93e24ca2843830c9c92f28e515870a6a522ea9e93325651c514514b314529535036a6a5149ea721869face4f95715328e2cca28c317a4ba3e29216527c49a6a4a56909b48c24c4d49f23e0d248c9a844c67191252439265988f95734417e6886b15a4b85d4ab8931452aea48a3a26494b31132b44b8a383993555c8f9a24e47733c2f49192b49c17c27d2b02b6a693d4bd570429294bc9a92728aa48a98589261c49993947cd113a09f12e48c9b06d49cbd15a5b86783b93d12b2dea4975344d7)
(k 7 16 0x2da0aba7e2748516d18aa09a254c2fd2b26a08d2964f81acd1102524af93527425655d532fd1f14b2cc21c5999e10a6b86788f8cf2a651c4ad2f16d0794fc2c499a3e0b247cb706d33d35062a564693e4f45685b8d727427e9a91f24e48c978a3865a7e4bd6d0518f225c939491492145b9450cf5cc1b51f5341963c91f4f4d10cf0678b225c4948d0fa49c594bf11f4f433c9d1e4b34e429a4c459a3e16e16695a822ce9a84ea7e48cbd)))
(br 143
(k 1 0 0x0)
(br 96
(k 7 18 0x26c7708b1311dd2b55c18c5f96627c24c156938cf102044a4e2e4a297e4bc9f4ac9b84c8a091217e1443f94106f33c25c7726c28cc50990a2504b909597e598428b127d1708b08313d1bd172dd4906f08ba8206b2dd6926c1330a4b70a21e52f24e5ea3a4fc45d65)
(br 142
(br 90
(k 8 20 0xab12268852448879344569371dc534bf00d69796e634a2a924dc5c93925c524b3025c2ac771572744884ba9668a921229a9251320ee2cd2b1472e45699e09b3449f1770b349c0b913230e5fb1a52ccf16214d2fc9f136a48238a499e4c55711324a4c4a39492dc16ea4a6e4981022a234a92688992d22e4928ad2726b809f2fc8b13126d2b1ae4281dc13a0ee4b9a21f44c99e20cb489b1ae2e41364590aa483889b0bf2e41a4d118356c2b69784397eab85f99e4f53108707710e2fc9713e292679668b827cb70f20d127a07e4b9474bc9b2462ccbd)
(br 156
(k 5 10 0x12513d26260432c5048533d1709724c33c26e2823297929265922688628d116949d730cf2cc33c79)
(br 78
(k 7 15 0x48d2f0a45193d2f4575411511e456829eab8de514428cb06f2dc09b2242687d08332c56ad297a2e25e17a5ba4e17c2928b8518792ccc797312632c9f04cc6f4c42cc891961665689f0b112e514d10499a2524ab068aae3c99e0cf45cd7)
(k 8 24 0x6288129213e5d4a28a885249b9135f4d10a89a2a089e9295d4b486895a214cf24433c194a284f82e865344cf1170895156914915a314511271a22f922ad868840a8aa682dc912f408914549127252505455743142b428a2289b84fa2ea485f8ad4d489244408a48cb3445e8aa1120cf2b4628d12446114109f3140eea485b8cf07713e8b9495044089b8a89a20cb56c2fcae89b146a4865aee8bafa11727a5b5512ba26c56ad24880b4a922892909f50517244bd13d24a0ad18a4884897a35d511a22e46125c33c4280ee4891217a688b912635c55ccf544948f209792754419e5449392f344a0a92488d71515a5232622cc0499a232c5eaa21a2948065544cf2ba68a9248845d792925f4ae89497a9280d6a895d344791724c46d))))
(k 6 15 0x6e8518314449223b8374695a44ca2e514374cb0891e40fa678972d40ee2d51728a9f85a87755c22e5c84e4a2a56a495121416aa889b90a28a5bc52c690cf51c16a58ca28894f55116d1b549091504d1)))))))
(br 94
(k 3 5 0x27d110ee2744651f)
(br 107
(k 4 8 0x13d08b18a95a22274588850dd27a2c517)
(br 103
(k 7 17 0x45c514488c8a564d812a9ea2e5f8097255492a444c22d2b2e40f24597e30209b09b2554909b4c4448ee1472fc978b50f24284292f2e5174745145048b88b92a2fa4aca39230e624c269135244ac9f474c513d0c08b54749e8a9525290a596e5cd4d027d8125250489a92172549374942729e92b1522545ca7e14722cb784e49714125e4454727d19)
(k 8 24 0x13e598a316e6445aa7a888930b346427a13a18d27c2e92f52427a4faa68c94d2cc5492b47c22488812aa2a321b45ba3e5c82c4282144b492f3141dc89604958be99f11715d4ad6916a5056b18124c89891a3228a9fa92051d2f04cb5a9388991216649a922e4b6a3a29246545097858a2e5151d2c62929595d4f49faae256b283144f462a2e0a3a46514ad9668c92b5244ad654e42d6a8a624cc28a4fd4729a8f827e23e95a8a4f5190a2ac651c2d4cf945474a8a9294863c3151712a18a95a7a0a792e4f85913f0a2a922d4aea7213f4e55311f28eb8862a2e9e862a5659859a3a8897e095a7e4a416a8b929052459a2e1e4b12523b8932668e97e47d25))))))))
(k 1 0 0x0))))))))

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

theorem result : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1.H2 := by
  intro c p hlo hhi w0 w1 w2 w3 w4 w5 w6 w7 w8 hr hb hs h3 h16
  have h1 : 107 ≤ p := hlo
  have h2 : p ≤ 107 := hhi
  have hc : p = 106 + 1 := by omega
  subst hc
  exact one_case (by decide) closed106 (redAt hr) (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (blueAt hb) (blueAt w0)) (blueAt w1)) (blueAt w2)) (blueAt w3)) (blueAt w4)) (blueAt w5)) (blueAt w6)) (blueAt w7)) (blueAt w8)) hs h3 h16

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1.H2 :=
  OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2.result
