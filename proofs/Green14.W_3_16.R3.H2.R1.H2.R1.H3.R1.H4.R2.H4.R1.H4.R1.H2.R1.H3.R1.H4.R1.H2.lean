import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Branching certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R2.H4.R1.H4.R1.H2.R1.H3.R1.H4.R1.H2`: the innermost unequal reflection pair
is p = 107, the pairs inside p are folded, and 7 more cell(s) are fixed.

The lane-parallel unit propagation checker on `Nat` bitmasks (`step`, `advance`, `splitLanes`,
`reject3`) and its soundness proof are adapted from the merged `Green14.W_3_15` certificates by
Michael Siebert, from 218 cells and 15 blue terms to 238 cells and 16 blue terms.
The reflection step (`foldM`) reverses every lane.
-/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2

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
theorem closed106 : ClosedState 107 238 ((Nat.lor (Nat.shiftLeft 1 106) (Nat.shiftLeft 1 138)), (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.shiftLeft 1 131) (Nat.shiftLeft 1 116)) (Nat.shiftLeft 1 118)) (Nat.shiftLeft 1 114)) (Nat.shiftLeft 1 108)) (Nat.shiftLeft 1 134)) (Nat.shiftLeft 1 102))) :=
(br 112
(k 1 0 0x0)
(br 117
(br 110
(br 158
(br 104
(k 8 23 0x6589323e17a0b1aeac89b12be544ea8a931a196c283cadab88af86591f24ab8b5a3a2a08b18bd1372bc638c308129c5c45491e24a102939452cc8fb2aa4849a5e18e2bc2bc6f8f215a599411990852e25989d2a4871712822c827c539524482f42cc9f1be2444e8a483fae2618b69963c8890448aa1143789309a2745a8b32a41ad5d09d0892a4a985c4cb1e4225850575749894921d790c0843c914d4a385489aa8e989451a426a3495f6846045933215f1a58502a8d2ae8b189f52415243a8211e2a4604a109b302358b328a2be4d4595c418e5a912b4832c1d5490cb5c4498972ce2cc388816542cc09d93ec0ae2208af94e1544d53110e0aa5693a31c4c4979350d206924c4e92f32ab896a15a21e5c4b316a2624f8c72a519)
(br 99
(k 7 14 0x15a44847c8917a4384746f90e3481bc870932d4a908310e8c8b48598c521c474a92329a86591f52437c4d51f16642c54c5e8fe2d2465431491d42bcc508b11a244628bd1520d22a48c96a232308df59c5d14e10b23e4cc20d3b1114759714705918a4745eab2292314690814642b4896044cc494538612b4a3833a6a2681091f27c29c910ad17132c1c51f07f2cc5051d18c6b)
(k 8 19 0x4d8511961968f8870578915242829b8a721e474a19572dc5044eca185097913b2e250434ace23c488835248b06326e378a732c4ec27cb72365a9521351365b8a71864082b4870a2a4a3c9470874744f86591125a2a46310f286ac85884594121c232408c62b23c8878832a53509a9251421e49f05aa6a49d0f14f51c53c4dcb524a504ad4ec2a443834971098952878a1ab29a89f57447c2b53326e2dc9384f8568409161a4b71be20c62a76162a382286591629c872bea49661d425c5089b12247459c578a710e14318cb589aae23484d56465d7905ba9e29e196458b55742349a94e5482c5591e42b22b2879662a453d3713607f5e44f94708b2a4438b506929ccb54c13e1235accb0812dc8b09b4cc1bd1f1372bc15a4589310227c428692cc20c5484095a27ca715b0b353c4f84f99629cc3524bd)))
(br 140
(k 8 16 0x9d92525e59c344b325a0fe10e15ea1ace29c29d4b12d2c65148f92712d4dcb32621231434dc9396e4942b24396630c21c4b8a731c518b152447ca185986b59c18e43a62166928b2a5e6895a166166688c34d42cc53d3507708526c2f29797324a6589a8b12cc59d2d5c452465afe29c25c29ccb1a21465a97f14b25e63a3e25e3069a8a7a7631d2313b49c4942a4638b51629d8a59a24bd8d27c4ec25cb110e24c55c9795229c2d46593e2bc04996ac08b3a4a5989296e5ad530b330c2cc21c9795e2b432cb53450f)
(br 143
(k 8 20 0x7f0970b31125649198a04b966698a310ea38a70c522e5791d20c338750a924423cad04ed49274929170fe4f82b47f10a0ea59caf0b345c9a89393e12e2cc3589f29e1d4264a31263b85248316606112e27d09073264ad26a0ad25c418a62925781468483f932ba9111dc2c51734c4d44d4792d615aaeae609f5aca72f41662a24d4932bc52ca73441592cd350873448b8b12d414e5489d9660874d4a78752bac28a384114e5e85e8a60f214e548b522421221d4909927c9385494e5685a94304b2a49a927166689962d62a417f344a913117118ca78d10ee4c96b4bc55c44b120d15c4b589893b25e57c4995b1c334c2b52359c8ba1252434408921c992b4358af14e10e17f3446b24e34ca90178872b460c69ae216d4952c16a50c871324cc4d42b4634bca78a7564c7)
(br 146
(k 7 15 0x2dc0d150c4d8a359c538c51a62dc870d127c34d170c52a626421c1fc49c872b42b5471272766891759c1a29d89926645c8303c94628e6889943cb30418a39a69d87f166638a18c71670ad35a10eb58d131c265471432ce87854ac665821d6b1713449b0a94dd2f)
(br 155
(br 151
(k 6 13 0x15e09b2642443ba121e42bcd12f40d221c1fd090f21226897a0fe2823a95e2a65b9961362865791e0ee28c474d311e4086584c55d424689522d23442a44c92247535)
(k 8 19 0x244a90a091e5ad69053932424878a88c4a6a0914255d2f4474a928c2a4b4a2e1022c428ca90ad45c3387503a82a8fe5899d2c61621fc911471a45ac519355c4bd52468842ca394517f49cb884c853840a125ea5a28e8b95a1d424d631a607f2cc5c4a926a2244c87528c2b4212a49662a43a9451a245ca89351e428c2f43587f15e6589b14e2a48b8df24413649832c9916a1e42d4a9212598548bd2dc5049a93128a5191747428c1e4688bd132598cb43c52452517132045966a48af2d226cbd1121a9474a89490f254962b385388e814ccb13634c618438c6b5826c6370c32c6b1ad2a64747714913412d1dc99aa63c97a1895d4a48a72ae9a84891e18626a49c6251d2c650c619966884755b2a651c21e3c86188d23d610c329c2dd6b45d4b))
(k 8 15 0x13220ca38638275472ba6893532c4784e8a708f13b25e13e638a70c742c32d47344b5afea58859351430549a231c3453532d2f22e8e81fcb302cd092b44c97a2168e89793e12725ea39ad0c623cd893b34637d3512f216ae94627650c16b574a32f42a46b1470a915e9794f14e6889d96645d0f01042994e34cbd18e45c29cd11531dc4f859c4ed4307f14645cad51c4f88ba3a13550c51a1e21649c65d4721eac96623a50ca487515220c3383a87f0ee2744990914e5699b26c4244c82d5470752b4c712f57451cb31814d426c4252f3442651d32c87))))))
(br 107
(br 149
(k 8 20 0x30aac95d3325b428e2c88ba4e0f213e24c578aca9eb69791362c2af84da5eb88a6b5a2f2534ac902614565212b41e44ec9795aa18538ad16a08d5646909f2243c8ae99215d22c2d49b16616a3e8c619e565274f451c51c812b253c9d8638cf13653c9daae64c6652706d62427a1b48d0cf49d6109b4bc25e438b699e2ec2cc5694e4ed4314f4853104451714f08128d230af64c53caf99e12665867a362bebd8a7850abe33d572864d93b0b5212575475240de5783254f0ba1f45687322615a468870af24c126a394f0f628eaf91729c8b0a489111e55ca712e45c29e3787d28606353c2391629c8995e4086791710236845c812ec524b10978af24caf97329e15e15e37894a9e2fa3d92f48c0fa49a762124391731cc5)
(br 137
(k 6 16 0xfe24627a9b97f2b65bc2526299751c51d7131c8795f24e5ec37ca396e27a9783143152325a18a979270c92acc716eb389192f16e49c9f)
(k 8 22 0x252584598b085c56d5e45088324642416226c968ad32444909315170a3afe02bcad204368508c61a8274a3afe14e5d8c92cc2842145085f15e5987d0b52b4a307119216652cb712d1708133c624bda422f629e15a1224da4629e4596110608315e4086d5cc53ca345c2ec8931549057a4615a18c3144b10e0fe37cb3059ad6bf893524315291924bc9398e0aca4e9092f12d2920c9224b49494ec2b651ae62120a156d7d25a5b5630b7292d88968a1276524b69276744dc0d2cb89d99225a84aea23c39b4e2c61662b6c188d0c921456aea5ecb993b0b31644ecc70a4a5a84b2614956d8912d29209d2dc42a762ca368c75fc5448484eaca5a42bd8528a15118a2748125a15a2755f15118a3489b8850d2c4a9209d5244b4690c52bc22c6d18e0855248127664ad6112b0a2e9881921a53129248d2150c2c62ccb982ca7625e4ecc92c28b94b2424f85ad5d11227651d1b1273249793113e43d3d)))
(br 104
(br 133
(br 137
(k 8 20 0x1474244c88489921ca48b196a26e20c4a49110e628a399231e5d8b30a49312bca69712ba4749196f14b4cc0a115a338bb2de5247f01bc6712622d8f0935fc5bc4590e5783f89325a5245307715321ca48bb19251c2fe598bb1bd434dc2de4b47f5dc15e3789ea8eab82864744b54d4dd7f156b382ea3fade9385d8b8afe2ca4b53714d55c648b8a8e2ba94857a6229a9ea5e6385697126e474648b3176242a3abe1612bcc79192665ec94953242524b38519661fc5753753c1491a4bb0b5a926287913214e2ecbd1532ae484af1314742d4c7133324df)
(br 152
(br 83
(k 7 18 0x17343ca38c716b49c4dc53ca5a1e49c53d1713730215ab292d2e6a3843ca31be31d43096a2e52c56843869654c49295257508ca6a9e88e85183f90e33c9a84385116a284a48518d22141a4c515a5e821d471d44b043ca32f457c2f50f16937c87156138a3a7a1761422f50f24e10e6f8c711933c81126b384f4c4a8e10a2f41a49ea8e28e5948795e58d6b0bd15e8e8578b28bd22e349195f421453c8c95e9a851d2724d21)
(k 8 20 0x33c2926484182748f0654c927467a421065d57d674b385197a2d25f52f53d1710f49c53cdf10e51c52459c1dca3a1e5244d4be9be41a8607625e242649366381764195314b474cf18628e28c7733e0c319226aa1856841a1e2eca30af13c26a3b90eae97b4bc93843810e175652bccaa5e4742eccf2921464bc67a6a4781922d4a494f2bc4eca7a1e51cd98ba9865199f2e64cca9a2e05d17f2049790f26a5d8ad28e32449ace08f0a62ea8e85f11d26c8731d3708712115b2a65ac649471bd2ca17aa7a4221c8da2e2d44854b2bc9e9670baa6e56caf93d0a10a14dc284a38be3249eace2929088ea2e638638c949cb3))
(k 7 19 0x14625a1dc578a904e90e4d8a99329b921047829e9aa7a57aae011e42a6e578a54d423c69c6793b2e29b93aba89e97d50c2aeb6aca54426e21c9d4a459d2143c55c19e968a8a1e9b89aa8656d2f0c309aaee4f4b898b11e53cab97f14343caf58c15704293ab684e95e9a8a12a24a50f29a4b49094e09b8a89169788728629c3b8b3246294a995e524ad02942a4569764385dae21042a44f4dc9086b17156c14a5696629cc7)))
(br 132
(br 151
(br 103
(k 7 17 0x1362465dcb09962a6928a7ace2629b826e629251510834a4711022a28ca764d425c9b28e06a23cb08628c89714d48c9061362684dafa1365f45f1191ac4a44e8e22c28e8cba4aab84389326e26e9a89a88f25c2a523131464cb4ac051aae4ed2b20c9ba2e2be1965482a51d4dc4dc658aa1361369b8c61964b49ba3226e6283154517d23aa88e24cc2ba5c5514951f)
(br 99
(k 7 15 0x14759d2303a95ea193b2fe56c658412621ac438a995713b4744745499619d2a46d09195206d2a49318a152ab823c2592654ca194a30c24c4d976ae89d8cb2b52b0a78a78ba51ca28cb48c54492b2632a358ca90e4cc3157f087156a1a3e29a51c464a695a18a13e5d91917f2d57b035a9a54851d4d15aa192b0a505d29a5489f15651c578ad57513)
(k 8 20 0x9f0cea564ec3b96511e4b4bb26616a4cc2a4a31190b191928e514499932263b9761235ec899361920931dcbf8a30ab48cbb17a0ad17ab1996a88bfabe12b4646127c68cc1933314a1a3e15627c8c8a1862a8e324cda46474b88ad85f08325c1c42d48e8bd5440e2499314d4549191233155728609f54cc18a318a50c5fc24ca9232286928c51914dc874ec474ad91913a314478ad2fe171675251ad4dc28c5452317c314bd63c15c519371760832ec8732d2b1932a64d4136c19534c426e98b466451706118a06316727da325626ca315f2ce6645598524a4b4b2819238aa2514928cb575231971962a457d2360c5e4b096550c3151747c1534dd4315351c5343189696529a46d5f59c5742b54515d25a9498a2ba17aafa562d2136a2855a9e28aa38a2952535710bb14f59c2ed3101acb559c9f2568ca265782f52b09ba4623c9a93106305d3145c5190aba32568bd15b32d2b0568c54ad172bcc3)))
(br 137
(k 6 15 0x498ababa5354725a1162a45ecc4851d6550d1f0535892bc3192918a2f53714d15d2563789b1922b48fade5fc51c2a51f2daa79190af0af59d5f48c47c9f)
(br 99
(k 4 5 0x23e1969a89f09ba6a9d94d)
(br 81
(k 8 17 0x5448c855ca396748cbaa561521256cd234dc9884d84acc513733c8ca462ac4648e93e2ee5d4b3a7617627c26e67a3a4b8548af99e5385389f1564745987f286a3a3e09baae15359c3ea324c459d450a914c5d58930695862a8e534b5a6a0a5ae22baa79474ad290a399e474a79672468d8b882f5752c2246a49293142fa628d22cea282bc598c619d5d583044aea62a6a2765483e89b95f15e224a78d9afa4b4c5057ad64d4515831925f4225a926c28e578bb1660b360c5da9e0af57d670af23c1bc6194e27d5b15613e2eacf80942cb3e23d6b0ad46c7f0ad2a5310af08729c292ba8adada17529cb3ac221c4798a29e1ac55cba99e3189f152a58a29311670b898a969311234dd610c55fc58455d492ca5456b0a2a963f82925798a27c67b062762cc4d84da5a244644245610914c4c50c55257504dd61474a947d17)
(k 8 26 0x9f0a2a3e0959668faa252420ca99572d657a2e26e28ea899e0c52928ba762ae544a9833a8e9a94d05786289b2cc4783e93e12e2bc531612d63fa2e32c67a622ae8c94324a10e32cad84cd5f29c3b89d8478c887509b544ba8abace16a4395e0e221d1f026d6915235853aa64f84f95f10e198bc8822d227c5d88725a2781c44a59516148caf2a62e8548712a63ca568b8918ca9572ea9593326a0ee9da9223e4a49a93b53c2ba9d8645952d2061d61655511528f896ada2ae9aa56a39431431472bca8a4a15a8c93108b82d5172a65789b196438c31265349d92926a9b82cea2834a5a57c4755105789b11e32c618bd26e27443a6a1965495f145252628628d2ab81528b8d24d447462ae2147645295d42aeae89d2da92a560b8ada2e2969ad2be95891b2a574b293b52426e9a8874641ad3108713a2942d443aa20ba6745851d10e5488b98a4651f33d4b)))))
(br 135
(br 137
(k 8 17 0xa75e44c8c91531422cc2751f2a44644f8599425ac3141fc9f2f42ea4f90a948314a70792ed230bd1425ec429194bc48c29c9ea4e28e9783f8f624ebd8949230c6b6943232658558c90ab2a4166af93e4dc2ae5585997524a4c5471314649b8d38ab9561565e98a948d18b4832c99575430ae116cb8438c628654843a322329585e96159c0c960cab90e17d5f0d1ace28e4647716a5585487728e4fa5e0ae8c60558ee51d8359d4309929c264bb17a4a432ab49295b429d5f16d03c8eea186704129c50c9092957c7105714e18cc548caf)
(br 143
(k 7 16 0x584a083c8928ee574674a18a91ad4b18915d18c5494628e2ac286d4833c5d262ae9521a43c84c435264295191371f46488ca7a2f5350cb1370a9484a19190baa329ea6a5fcad94b4ec04ea4e5992312315f2ccab9522d664a9609f48caba7a50c4f53513719e57cad82c24ca8e2ac7f0b31329384715207f544939431914d4c928d1d)
(br 140
(k 8 23 0x958a89772b655d7d13d32c9b820cc30ee16615623d5708f15720d432569d82ec8f19e50c5992f4dc57ca7041ada1dc1752daab96b20cb195f29e5c44bc8f27450d3d0419862d655ccf2864bd370c32cc2d64e94e578b68b6ad65d497943090b3a6a5310a55c565157052c7b2744fa765dc30d6b13d2d4538275310d6678a5a5e65a6a2fa3682052b2ca50cad05d43e8c49664f4b5ada9a85b49d674368156538b34d57d15aa9825621d4b14e32ca7b3a1422d614e5ac2d6baadace84c94a4e86d1a36b49794663529)
(br 146
(k 8 18 0x12112f252b28b084c8c928c9492f296ab8664315292855d12f2ce52c6d1574f42d250b020a318a94821cb38792da2525046352c45c2e6de94f314a094619d4ad2316950c9d04c51721c4a41e47f28c4d0319572ca504a1a9622e9595d05458945c98891ad2505672b43152116726e1432a29b86b106ae8aba5697864a7a578978a12ae2e29e9171a428c5f448531131131174ab98128a15236aba32a568bea7a97856a822ae2522ba568792ce274a917d4f52313d14552d6d0c349ccb)
(br 152
(br 151
(k 7 13 0x970ee33c9388706318a33c28c618ad1474a4549060bd27633d432a215e619760c322e5791e9b86498f2864d52b0c326a57ca38578bd88b30c67ad659c4dca3ac60cf58c77117256ad8be057b464183791756c6b1370de0fe27d5113712e15c3189e8de28ca9059cae932b48c94d456d2706b13228e0ee51d7d5a41f449c995acbc92933ccb)
(br 139
(k 7 15 0x47ab615a01d93e4ec63c6356cb328c14f56d7529c24253cad8b698abaa6e137242ba90e2b62a256c93aeabf8578ad98f5d4b2ace0c520c3995b056a9e17ab38ba94f4dc24e538a9484a303fae649c9d95117658c870af60d6b05d4c515218a9d9469581a52b0a710e4756709a8a359c8317556c28d830a953d57)
(k 8 16 0x5ad4b03f862ad632443aba49d750b693713752c4b8b4a7a9d8a712b14e15e4ecb357c4dca58b314e14e658658d614e14e5197a0cb28d830a719219265a7a6181ac274a959c2a4a314b2569493d33d350ae9832762c2c4a8649caf94b28a53c10a4e87d6a44ec9b99290816b5b44a47d28ca785b56b29eb38d88d64842d65b4448b330ec48a91753257d1874f53551c1320875f451937274ae8ba97a19664a6a1969e93b2b6a08518a90afa963f8152a38bd21c32c9f14333d67032d611fc17430c55ad6312a393b2a4276d49921929ea4226e13e0fa678c332c264b303ba6e2cc18c6187f32cc90a310e4185e8cf29c5cc9d8a716755c484cb1464f4a94d51d)))
(k 8 18 0x11e5795707d29632ca883249d2d251869157574264644870a952caf17a9a83e8b389aac28ba8a0c90b32a2c8aea5b52914b16130d4313509ba6a3195b09aaea628a928a9d82ae50dd15a4a89614f44f4538a5aae0d2196a594527a285612529189e8b38a150c5e93b24e5d5210619420c963ca192918a574af95e10a5442bcc54ec20425d232f44dc1bc972e24a4649962d22d29ea6a27a0ca2bab093d1742149d88f294a284e88314633c6589a196368ad2a52f))))))
(k 8 20 0x28e988598b518a2ec53891b2222c324b4a7a0c948c7913b21cab89889d051a92488994d44d429ca327a27d6703a95e29d1d091131264a48a148408655c4490631c358ad9764ed2f12f135264bc879121314315492f52b11713b26e514645351732ec4dc5599228a5451d08e89ac19462624eca1864a9253d21064824d87245492629e89ea4627a4c44dc9899b56cc38bca462a238895a3205aaf26a4cc8a3372205510c94dc57521151465914bd1f05e5372de59c5e557332a991f04c95e2ae2ae439922be4f84dcaf24c5c5650b5176518ae851ae28f8989421360ee5d98e15e17622c518892ee31c4d90e18c4991f3141e4a097a9789e9450b5504628ab937464908ab9453242d4c71212f427c6482f97631c4dcaf116a9a4652513))))
(br 101
(br 132
(br 143
(k 7 17 0x1493062da8c84f9125492d0fa0b11462a49f2b434ca184b9434acbd11309663851a4a0d32a26389315228c958b08c289b31c31ca90ad2bcc50bd6444ac63af212631c6485695717a31d2b4c4184545954940ad564b097d27cbb8be99e31d194bc187246568b12766396d25609d97a2a4ad14e1625449198e15292a9233d1105ac9f14eb085452f27663a3a29210e31c4995a4ac629312324dcb3)
(k 8 22 0x9a8919192c211e2522a69191919352cb38a29291754d48da9e6289193e678892622b52b0246a799e4452b23692848d2915a8982c25ea2615a638c525252c988b32364ec8e93519e494b7050ca917d025c912f4ab89b0bd2a58515d2c49284589d2bc24613a22c9315e678c90debc98a0fa4f8578e21521f44e84e8b38fa6786297a988890be99e8c85d8c307527c9888718a56a560ad2f45496e0174a92862bd2516a2f52b04c94d10e9295a10e1324ad2558458895a321ac2f64ac5798a18a5d89f15a13e6982384c8bd2562a4d35842b49186f18aa189b84fa9a8ca2613e17a30611e44d7d1f52b15a9891d31d2f))
(br 135
(br 144
(k 8 19 0xa148c24e3146249ea9a4a52322c2dc3ea3a0a195a5f55926e52ca68458b10712dd3508b29c4d47746413a13a4f8b295a4f519192474a3a6214d50c5689f045a5e5b8c508b4652511947c0ad25c539164dc27d1924e958899110538631324f467a464449b89ea3a4d56112b4c42dc61825d5927665450d3118d2b4be94d4bc4dd4f16b18653a3226a2764a42b52f4ac4e931226628678678aa2bc4f93b47c2b42962854517d62c4ad950a188f244a2ac62c64e8ae94d0da274655191a52f0ad4c5252a41355d4a1a764448e82c92b30c929661794f424d7313e1dc25e6299113e29a9e9274ac18abc8fa18a56833d3547cbd)
(br 149
(k 8 19 0x5d57702a5a117a5657728c9885192563c27a0a95dc478a70a322cc516650c079315a363c989869a84a5590c914d23255c132ae8ae8bd30d754d455c9aab25185493d2b227a7624a5d43066189f045a762a53d17752c1e4cf4d4b38519355645d064a76564a79192525880c91743c8bb9864ba7a0c35c52514e2c42764f95a8891305091a4d41dc08f1dc67ac65442385a93d0974945715761d452ce2862841dcc51a4a90899521dc9e9512864d4278b129c4a4284628a70e29e8770992b44f97a0ee1e4a18bb8ac8f228d9716228a3151330e14d2b24453d29e50d6722d230b50ae08b27424ca91dc2f45486f0e6152518458b09521766293524c970bb19e25c60cad8bb1bcaf0629190cf2a42845488b0fa4992e6182d44c499116055494988b51163795225c6191e1260aa9285095d0bd0a12a4a5af2a8892a320fa6193527d2f)
(k 7 20 0x265190fa56c5094327a18a4d48b15d12e2dc939474c413229c1f59d2f256c9f31628462ae24dcb38ac89e9194d488a3e044a7a28c3893b13256419ea18a18c328a5b4a688f4ec52d771594bc08930c6786196ea198b23e0f2b6ad628a62a329a8ad1420a78c56a4274592d647c1c4cf17a9a8a325298828697a7a899521320c515214f3153b30c518b11322d49b8a7464a38bd22659925)))
(br 143
(k 8 18 0x30a7a2866785482186731c5796a0792665e88f0c62c44388916629e578de292a08638bd28e1522684391228e14291ac25389e85749f0792f42f41e41e4870599420825e92e4f869024a6a1a5474f42ec5994e034d3b27ca596644a923e818e17aa093e24c6129221c5780b161c1a649c5e8a35254b4ec25d2303f97a9e8a4a424f8fa1525a8588a192b152a394e161184958b54bcad03ea761a414759c3d88f09325d3b28649c2cc872d69085795229c0674ec891222765498e18e91890979112978194a933d25)
(k 7 21 0x53c53d4b0b495a9796e24253821ca5a4e53c9e8549694bc5d92931c4f49099e09d28407930c9984b97a27c4586709f21c3189b12f59ca133c5743e89d28e2ec2cea1850a8e678b349428414650ca59421e49787d33c58a9e224494565491494f45d8b10a124a4484952f53cc708b0c71162d46195e56833c9e921162a394e16213e23ca7045942142548b897a1f4cf08f22427cad49d2b))))
(br 136
(k 1 0 0x0)
(br 98
(br 137
(k 8 23 0x25e1361710912dc9588723e84898945282c28ad4bca38a7014ca795e2dd292824c50f27a5e84acb9895a1215d424bca8225eac92727a5e85e9be91829c2dd0f04c52f25251cb7424bd11e36815e8fa46a4845828e2dd232bc29e9497a8794923e908908ac97a34c464a716e5248105050f12f4aca795e2ac47853825eab95e4f4518d34ac51537156918a3923484a489290f10e8f9272a417a2ae8ca1e0ca909272564b4a496614a2ea91855847cab841ae2a293317153c564910bd4aca1a5e2e2564ae96d17aa389793716e1222ae9595e1522c453d372f45b52d4a40fa2b4244bd6144a55328ea08a38b5a3ea4a126380b728e57aba29ea489790e5e9270de17a5388f03252728ea496612d2b41749195e15aa38bb17f13d15ab885e97629a59d474bc22c99a4e638ba94f2d621ca197f2de23c53c5e96e0b257a4224217aa496911232455cc737d0b)
(br 143
(br 135
(k 5 16 0x2daa788709329c5045199e1523c85e8690f2c48894d42acb30fa14e1f52b09b8a72a5210cf4649d925)
(k 8 24 0x14928c9795917f03b92620c4d8488ad2bc20cae8932a4614959620ee20cab31c1dc4bc28cbb0dab18830a559cb99830c914a6985592f04b149244a933c20cb110e15253819208a3c94621c770a364410a519a60f21896b162578588979a6638538c74cd1742432497902051a92292638c942415a8b8c72a4149424451592da33cbe952958524a90ad1762129598e0a915e8b95f1262ac679464f55d08b8649462ba97a1218e4f4a4a562c45905197515919e5492f18e15258a1231829c34c67a2e31d0908f52c322494c74bc6d1192052314901e45710e2aca325e2442ce3c84ac275591e52312326ea588b95212245c2752b4bc0ba4190e5782a49ba5e63851cac9415241065189b15214626c26a568b88707707920d2f33c5c48b92b056a46a496217653a124f4bd0588969712765054f0b122412e2ec548c9644528a329623c4eca495e29c874245245d2cc25e2a99915e90935))
(br 152
(k 6 16 0xbb2fe2b51902fa41a7a9a8ad17d45cb695d17a878618cf2a62b454a5612f42d5929223284941022ec194631ca594949529)
(br 89
(k 7 16 0xad09712b14f11e5cc515570b761d354dcad8ab88129c09710e50c95b0659c9e8ee485250569731572a4bc8a5a528b89327a0ba53c5341f53d10e9a8a32ce8c89e9351924a44953748449455d4f4acaf17a87858856a16848df)
(k 8 23 0x9584b85d96320c95a425fd2f2ae2dc53848c909be9b8cf24e276544a297310e29c4d41cc5149ea6e6186d057a6a5392b48494809a2bc830be6184e8a2a6a539521634d477121029caf4845589eaae4ad351372dd4f43ca48978a791b13529e26e67a5e25e918a74ac5ba1215242c0b14d50925e48c48c94a669b8cf12b53c2ecdf24e6382a4b993d2468782e625e2e95e534a3941147282c0857a52878932ae4b49d9234dc3249b8b9a964849693b25ea794313631c2a43b834a5212928c1469491752c2ae28d231452962ceaba2e57a1e3069d8c71290a54ec4e8ad0549263b89d97628c6188795e0a955c2a4a88e243ccf0af2041c4a10810af2fa15ea68a127628ca91a6c7857a2e97848cca9712a53d25a4852b292928bd)))))
(k 7 25 0x12d5fc5ea162a613767c4cc9b856444a8e15ab292d29643929132bf85d96723c0fe568b3a6eb78a3899adea48264578b292954c2c2aeae215aa4a6e2ad8f02b4af044ae2c7a6e23ab79871494a455aae8594131c51c5e8990c623c5394115e2ad4f2be27c474958ab12913715d5b4b093d13d505570b725250aa62be4f4bd0c4a6eb2a1e0ad31c29e156184ad0ab3250b24a5b88c86727a494b38c72925389f2565052719d37c2f51f)))))))
(br 111
(br 137
(br 104
(br 140
(br 109
(k 5 12 0x9d82c40f2b39771f52f13b4dd4d242276534a1a7215ea2897a8213f26549)
(br 151
(br 149
(k 6 11 0x2b65945c8a7b2a1462e62764098f1912dc7d0a30a31bc690ab96e4d82ec519024385386f0b32c4c5972a6866d3b2e655c5b82853b57d31)
(k 8 20 0x9c84b21e66c26d830c6136b58cd89ba9a9d89c8a318358c87916408594ba96d20428d4d1390555046b16b1873364d95e14d4dca0916e582ea2aa8257cb496509f0c50bb1f46f53573058caf6043e8b92d25b455d4d17a2ae654a6a7610271487aca5985e8af2ae58c6b9394c432a0af11c63c830a12e6ca8bf53d3915b5a4ba85785ad7356c5cc26c57ab6508c3a76302b4a7a2625e81f53955c59cad9952dab289d99d262af8be858c2a9422f4b98438412bc6756713d0aa1682aaca35d8116b0aaaf84f5632ea98893aae31e3ca8215b63c55d6d16d66c9d81aeb692633c1f4b68de5f57317ea6ae20bb2e256ccaa721570bcaae4986910a5a57117a595631394cc13a878b3b0e5d4b9a764dc56d7b2be50c1364dcd08bb55c5a97b2be4f53161415729a2d92613b24c8b1722e66484993e0932845e8b535c24c8302e48b05b4ed392c62766b966049aaebd89cab61734e4aba762824e4c926d3f))
(k 8 21 0x9c82ae9da7258ca793324eb884ecb303ba769c88717614e5b94f146b389da9216e4ed7713f29e5ec35d372921164f95b02fa9f9ae56d3127a5253b266af92113933c958b68265570bb4ed2b14605193214640a5627c6e8c91760de4fc830a79912ae13e5da564298507d2ae18958d3f5ec4fc4ac5395b2cc4ecbb0835cc55c6b22d450c4a8a499430b1a8aa0850415ea0acac097d32a1a45c9692be908a793f13956c5057b4f52301f52b1161734fc930d22e457895b3624e31c5bb1607d22c2bcaf853a6e9592128c2ae95927286ada4605ca724dca1a46b582f4908af48c2bc9095713a3d88713e24cb39712925d97705b53f13e2dcbd92b0a7966aba4659c15e91a6e2465da7639aa085d99e26d4d)))
(br 156
(br 110
(k 6 12 0x15b11626a358ad94117d4c42bd2f26c2bc15ec387718e2d90f26648d3b04d88b1f42e2b68d66a42758109b2e426c290931160da5784c942a289d8a11722a89d89dafa276879374c4b3)
(br 135
(k 7 11 0x6784e87754c9d85d85b97a2a69da6a13a16616a4e97a1162d8518872852f16105d8eea9828ca14ac33a461570ee21c9d16e1462848b1e42a65c53b12f2f421c4e94223a59854c8b48c4bc670bd0a34ec5c8a793b30a5b4b0a3a48c796644ecdb)
(k 8 22 0xbd474c79831312fc474c90c514647c47d5712b05884c98a4da821464dc8b2da4f498942116504b31371375ccbf0c1a6e12cbb157032b02a096a1660ca315711064fc5a93117e49a5e16e15e9785f8c0a826246483aa624985f97a2624f4a11790a16d53554c1765ad3733c302b392f2b6514aba760930b992630e5cd3b1426481e46b06b5b4628a116a578458fa2fa9886497e979415a41262bd2f36c65450cb91262850b05d8deaae28c9aa8a5dc42d3f1261530f4126578b71952cc24c8584eab853157514244b908b0750832649daaebf8244935dc54c959765bc5e42f56119e4ecb689da822c2a1a7ec38c68b12425841856d1266155b14d0b70ea27c4ca562ec5c8bd17d1832ca56d6d26a4f4bc9852bc1f49308b1760aabcaa62da4f4bc8858b3256ab9534fd2f063ab65ac5156127a2b6102b0a862b6a695747d23)))
(br 144
(k 7 19 0x4dc2d627c795e4959691722845accf06651d27e5a98d2fe9d8bb09115f2d25045054f2866744fa6a55c56d4d09d95f61d492a61429e9922d211d282cd91f1161fcc592b2b62ed532fc27a5a4be9353242fcaea3a858af88ea6e6d8b085330e2bc2ae418d24ec132598284690f2674a34ac2cc4c9260b90b91e457b3a4f85c84c99f2bcbb02454d282154a12865a4c28348b91532bec5a7a29a62992918dd)
(br 152
(k 8 21 0x9f826e35c5c92b5f4bf4bcb5851a920b94bcb501465ca5e5e91f43c224224bf0933120b6aee5ac4f9531029ba925a8c4afa17e5c84993228687a3a2be4dd6909103495e274b51322e487a7616a13f574bc97134a5d5490a4a3a5f90f1674bc4bd690ab89b4bc5795319e4ec5ec932654101a49fa6e5a8bd09b96a5c8af8b72fc4e85a4bf12627c9d93217e5245784e96aa0a6a17b13e2824d93225ea984c92621e34826d4115e6641c92f2dc5042650f06b8d2a4a7613e0ea27c4990f2645049796ebc8b389d9ae4aca98ae92b23e54c9dafa4494229209924c63c891722dc9a97e1aeb4a1633a162b886915743cdd)
(br 160
(br 142
(k 7 16 0xbd2c217624c2cc5784587b2f42d49b1b63c9810db07924c579231dd790b54ec26e4fc6d8d76d4488c38ca16ace88318d4d46289d0b71b65fa920d60a62bece95e55c322cea76276a489a8db24628a5253b057b1262b0e64848849945292276c39922465f86295743c99)
(k 8 22 0x53854c14235c8797113a2ec6db2a9793309f2f4555e49a843c48c551b64d53d35218f04108743d356046d8176578aa91af2374990790c185da4e4d49d95b266b39712a62ae2853d13d28c3742d1672ca26a5786b142bc82bd2f24d81324b4810e4c8b3b22164b089a624246b498a18a25e2bc9d9325859909f3740a310e97923674c49690b4a5e4cc605355e46e992a289a8990648b74d45505a4ed490368de48c43d35024d5730e5d49f835ac69795303527a9a8f21421765b85c577057976428a69365ec09f59c770b186a518b38dabc8c0a7a4fc36a204871329aa5e2f2a98a9a4613d2ce9798d2669d9920bc8bb59d2f2465749e95322416b26c5d90f4bca981aa6adc82fc5b9232ae2f4795844d42ed5316e4cc6793b5242fcdb09eaa61269f93517a5242f5671ae4ed890c937491))
(k 8 28 0x878315731430935a45a49b32487a5e21e9985c4c93129e95d026442b026484d962244c483c97e9a85e4c94741765ac51a3e5ccb493325619b30e24d3b2e66844192b4749a8ce8c515f35ca994518e5acb397329e49c9e87b10606f42d2b050a56b4851a3e4cc14324c50d6357c8591f4d414559d3529a5cc9d95727a26a9593314530e24c9da3a47cbb12b26a4d99209309328a54cc92d658d3525617724d1d0ae27c3785dcbd0a2a6a22d3b2561ab4ec35d774744d4a2895a765b5650bb23aa983fa9a5b8a281fd3558c6b92b13a4fd5f08eb0e67a6e13d17eaf9332ae17e4f4b4a6e6da9211d04acb54749a89b11d0f25f8a112b1a45c96e1724f8db5241e4cf093abe8590f5846e923))))))
(br 100
(br 110
(k 3 4 0x1028ca7e26656d41)
(br 107
(k 3 6 0x13e4ed192729f967)
(br 109
(k 7 16 0x2c42742bca723a1695b4b985f8ca528302c895e5256705294e418b2162234a491d1ac1dc8903588b2bc4485790e9d8276464a093d26a274af29c6191e0af0d69784bd6931255cc0959292b385393d5042c45fa3a14e2bc8f62c31c24c478bc95e5f86b2764d89a81a8578ca9b89aabe4649ea8613b12626ca510a2925f8499620a512b2753b29cc5)
(k 8 24 0x14e0a122c5d98104854d14d1ac8b162614c49452f213718627ca79572169092b342625690a6a424d4772b29e972242638369121c4409412da04098721656d211424d444890857caca428594d15f4d4c089f22c59c8588592112b2425153b6442be515353426244396929ac09765c94110b31d49050a421c41434844282052111e588959574fd2308b1025085093f59cb912331ca4a322d22321392c44293b4ad232b24742054104ed714ad4905dd874e42bc538990850a61a62dd871860a657916a4833856455c81614b89275a4102acabe858458da0a64dcaf93e09f2e6ac8acaae4dd2329a0a71722dd4d08b276aca321575d48f8853520c614c57957654209850a12e4a49710532b6a6848a826053d4844644f4c29194ac5e5414bcc5))))
(br 140
(br 109
(k 5 13 0x22c3c8b386296e0af4dc4d8b734c4482cc9918a53859a1e13232a761264189d8af23430cbf)
(br 164
(k 3 3 0x26e26e2f56b)
(br 144
(k 7 18 0xfa15e2fd8155d390bd1372ae9c86798619cb90a729a5842e4654750b31aca1042972654c54ac34c272698ce5fc518af1262721165c93e157534b9b521642e4690ea1baac96212b27256cb49612822fcb294213b1654e4b311a3147d3025646eb1a10a11a214af1262d45e8539a626e0af5fc9caae31c538c51a64c97691971)
(k 8 18 0x1ba28417a17e18a5ea5e9c8dd1722ae2f44bd9b0dd1314e53b14e27629a4d9722763d93e9f84ecc702762a92655c34a7e514bd2d66b82ec99027d574bc5e834cc3a7215b2ae6e96257c44a7616d534618af2829184bc91aae2f5631230f6418d74fc1bc246ab89f0a697d2da9c9454ec55d63098a766ba7e2c606a6b9392f4a10bda464ecb92cc166378578594b99025095f2ae0c6c28bd584584bf1322ae6284e4bd6c44dcabb221b12f43e96513f4e41665c87d55c3145d95e588ca8ab86195b2ae1662f54d5c4a11122e4389911651391bd55c7d2e6172da99d14d32a2e4c50cca9a5c4332a69712cd691395b42f4bf2c4083614508509625d55717298a5e3062e2ab93f0b71392e55b034d315c4c50b357c919650918bd2c44089194e314315715341914dcab962315454ed2b))))
(br 144
(k 8 22 0x27e34c992ae4ec59969038a3a4d48582c97e5889cac21a63e82c53b2ae3c8588d34f41264c9060af2649d8b70d32ccb49571024685f93d1665a85dd3b5242cd2302f4918f209b29eb489f17a47cd3262588b493220cc8865314a086742f5391650f25f45294d27a5986948c5e4265392ae2f422cbc869ae22050b3144e541091ad29d8afa6217113624c3f96127c9ca6a17ea49420fe14e8e8832722345d8cf0990a70bd0bd18ca6a3a17a9c8b119eb089b8bd2b24fc2f5351950af60c234bd4e422c5e862a56af8cf0cf0fe4faf214d0b726e959166849a8b34f42bc53c3286b0ee2c48b27a2d49d976918102af93b42ca786713b59c57c870af4dc4ec771232922d24096726e9c8a7a6a47c2164f53b069524579232ec2849c8bb2cc16e9597a27e0fe2ee20477073102348458b5136c393f52461c5a95e09a5ea3a698858bd1760ee4ac9ca462ae2f4674bb0fe8e97e5c8dd)
(br 99
(k 6 14 0x2142c8892fca491d14113736c50824cbf18a36c4e53b23a8785f8ca20c16c6d84c97620c6189b1665aa6248c6b8dd)
(br 109
(k 7 14 0x55c5b82bec2aae15e332a094e30a5b9652fc16e87941234272c2a6e0bb1dc810498af2620994c49c87910ab982ca9b932a497e9a82dc9593d13216c9b9669d827a4c95e4e4a48348f20bb2563145985897718a98abe2ee878598628b31f5370579669a89b9369d9a61494dc244af0534813129ba7620cb392f13755d1d)
(k 8 20 0x26e12f2fd53169034d694bc4c9573145f9534ac26e2b2878d34bcbd0d317a858ac95d2d42724fcb3374166142b497d1ba2d4990d22f53502250f5f45f8b52d254c43cab85753d27e2e6a295303155c8b17d2fc5aa5621eac89d93d27c54d37050ac643c56c27a9da1e2ec58c8786782134c508ca26c43c9d93e598b98772f42b69d90f0bd514a99494ac2f4508b52440832f52f2fd350a185ba922fc4f869906af8599354dc27e9b96a276878bd4744fc2765252b57c5a93542c43cdd050a6e55c9d808b29c58ac228462a464c4bd29216e4bc4ac4ed692924dc8b09b8b7112234508c52f5231732469a9a62d44dc5e8a12764f8958a308b4d41dcbb13b2464d5990bd26269a1e2766e85640cc6988b2ce40ac243c204a10814bc9d9490814742c26993d1425888794927e988276ad8ee2bc3f9ba59a725c84486297a0a14d48e8dd2cd41)))))))
(br 110
(k 7 17 0x2e41312c49f26c4188f34c6882e4a316248c4c4d115908356c4e53717362c5049ca4627224668a862664450f4f42e2b99672b62468794326e9d8d703c8989728794f282264a49430888b24d48b8264591624ec9a97225c1dc8b9069c89e8ea1312768893e6996627229e35d1130c08796228e2449325e53851d732864d9a28589e91712331c858a4943344c9081034c9c9669d9492860c950cc32b69f84c98e34519)
(br 113
(k 8 20 0x20c90ab25c85d9861869581025d93d0ba24d3b16e33cbba4e8c89793d244a785e84649d2244893d02cd4d58c24cb5a764bca109b96e1495acbd14d4bcd135c9c89084bcb32fe2424bd43141634a791f2ec508d11614e41062cc5397b16e22c14e5c97629422c5d9864fc8fafe0a1222a289923e9c85c8bf49d3d145047cc295f242a79752ca29e9485fa6abc97228a618358af15717a6185097e294a88891a24d4a2ac21424bd6d19f46427c9fa760b328a2fcbc9612a69b93f1862dc2451f4f52b48c11157c9580faafa7aa794312612b57c9ea925f82fc949270592944ad11102af94217231e9e9491491674f55f057906b99a613d28455d4f04856153cb695f1454bcb92b249d2312b3450b)
(br 133
(br 158
(k 6 16 0xb90a189db16584b91275b4b18a143c524bf0539272c66495e26c4ec5c82bc29ca157c4c888972144bf4c43164d55114258c9c9492e207343c5a8b927650d3129ab48449ae68923)
(br 98
(k 6 14 0xe41a453c4893b272878a39270a10ca2bc2445f90e9893b16d29264abe132524589212561e4c88c94741a49b0a1122142449ae68847521272918d3)
(k 8 19 0x19114953c2e51111d156438a794958c4852704297253c4ecaf8b11a4888518418a750c2c8af91e2868e8abaf2578978690b72e49b0aea3a162b492f5cc2e62becea924d5273242ec2bc292b68b39729d8913242fc909494742baaf93529a485272d42dc5d89f91617259461ca712125eabaa2179192265210af2c42acbf47448497a224e523088a9e5444449396d06b4bd3b43c1722884887a0b92f44c89103d05c94e1f4a49115a55f2fc4ec5242bcb92225f8beb723282bc2bd7d222524bf10f0932924c88111215e5c911195a50510931942bd6908759c5f50f20c43c4982bc2e4a32925fb3e176b38ab1620b29096a26d311491692ac5a84893616a5784289b15e499ae6880b153c9dabe6484984909c916545210b52249390f1324a4888b14c432498ad234c28d230a303d946a789192224eb189b0be8d757c878c309917c2bca70d1524948711a69897e2e4a1)))
(br 135
(k 8 23 0x16708eaf230c6296d27a5f8629668889da6202ad3b08b16255c811391b44eca1045ad6948978c30b14eca78b5a8a5e89d97d15657cb589798653d4d0588aba6228c2ccd3186978a123e2f4b72e430cbf24e95a3205453b2ca5c45fa56016240972a89714ecaca5e8c9173245444ec15606f17a518cf1dc515531665caa29188ea6611d2769982cca997b2e52310e8885153349c08b09e96247c57c5597526e5192f0af962264b354429d6d4ecb080894f49a9562cd3b03c83c89eabac89a92fa4e53b2c4b0a220918c92da215511162d53b2ec27a649612fa2a2b48bd514939729594104444453b0b51629a97214248a5651ca091d1411162224ac9d12b50ca88265752d216a97a765da620588b34ecb9464d100518f29588112e9d84e96626e499313144bc9a906214a5062891444c30812242cc30d3b23c4d4618850a5564888ad8c32569897e344db11f2221269b8a1252324d7)
(br 147
(k 6 16 0x149344222484b889934462a765d8c347c6d82be36cb9a925f92126295823e444bb344a18c32d235c173142a4a2e22e6292126e959925048c923)
(br 143
(br 107
(k 6 12 0x2928b83449892216a0ab34491524628508bd30c284790bd5642926399217a2ed194ec13a56ca12e2444388812b2224b3)
(br 140
(k 8 16 0x156c8829e5b9472fc28d832da959751474f4ac8162959725d49e9594ec1729585f9763e89c80b125d451422bcb18b694e29aba8ba9830f29d9722ea5ba56598ac85f97a618c70bd0c50664b118c988ab03396e9d8da97a599721322ccc303ba622e4bf0b30588588b72cd2b28e564648959310874ecbb0832f4b9055c5b976aca6609db2a276a69021a610261ab22cc2ccc38d34e414e2e52b2b6565313152106f02da765d95728e17221cb18932aca1895a9e29e4f5330bb48cd10689762ac618bf31d2f)
(br 145
(k 8 20 0x771862ac9f91d2fc2c4b30775e49797218a9e8c716319113f4e4bf1621850ab0bf09128c55a8ac891d3243489b93204d56c51c644b12b62f8a705da6e5fa7217ea795e23a23a0c905d89312e48a3a5387d26e56d790c96149caa29784ec9589327e4e4c929e9e831231264a764e55129e11d5349d80f4b10588fa8e945085156648649761564bc65544276594a693d32432b021622f467a9ec882764b86530253c5451d10a2bd912c62ec5a96607d5149f85587d0f211726e2d4bb12f29cbf54428d831514f44f54f04c8d628cb35e4b914505891d4e4474515392e59127a53d613445446295d27218a2ac9d94209c8ee9d85f8bd27a325452ba28a36a2e0652e4b310214a63864818a8a32215d4ec51c794f4a78b32e42caa2a721720ab5e52f0890890f25cb225849ca3a68a2211131559)
(k 7 16 0x2222ec2ccb92861421422769b91d2b22ccc50b118a988a392b1762622f51d26a2044ed170795244ac4ac5e93b45ca48bf4e4b934c6384ec222629175ccd32b290812109d9215ccd3314618ee8b890949204c90535392628e95b05c81c5171652ce5248b85d2bc24d2f0a31624bcb932411e5c8a72ad3b0af2fc28ab3851a765d51d11d16a1329a86f25e2fd312ecd1))))
(br 104
(k 8 18 0x14903999228a4b8b32bc17628d3709b8af12e518ab14318c998bb0e621cc904da6e0d6558974741462ed370b6474b34ec27a56d452fc132388b909c95e478bf10615e5d862c5094530654ca1a760e66d96326c2caa28a28649762ac9b04b9722bcb18bf1952845a96611e164628a11a415e59828d3b26c204bb13b36c7d0a49762766d9222e62ecb296129216688ada29a5151d4dc172a895326650c2f4a49762a259abe9584f4852da62c4e56317909c97ec18588479762cd9113718308f64427579544a30b789d946a883c9662ecbc82ec59aa25ca7a5785f85daa213a2e4a32440bf4e45453d2bc48ac22c688a4614626cd7)
(k 7 24 0x1362ac08d2bd390234af514b69321323c85f13b1cc3e83c9620f28e83f912698a518635c1f521252598c909ba8a4cc59cad89e93213a6197303244896930d631624dd2b2bc2c45a4a495728264a3a35c3e97e0ee0ee2928e94509930cd30528ad86916e4da769b84c90a2fcaf84acc955c6b9290bf2564dc948894449193d314508b9)))))))))
(br 99
(k 1 0 0x0)
(br 110
(k 1 0 0x0)
(br 135
(k 1 0 0x0)
(br 113
(br 105
(br 139
(br 132
(k 6 8 0x25a28c4b4bf0bf2d425a2fd2b1670da5354312b29e28632d6d324b90a8a563e888973282286658a092b52410eb385191a14a10e1663eace4f827d11292294bf0b5ac63255d4dcc5)
(br 92
(k 8 15 0x2421429789799e222b08b712f53c515492ce2fc27a57d431114849f92d12d2229789394f1ac2a44452f242928368a516a2044f4a71434949682aa225f976053a5e33c8310e59ca48a30874f4671210bf10a9e86b0cf0cf444a786f0d6524b388117eb1824a5b46d10a53853a9a14e9ea863a82de9ea4e4ec4ed2f1452dc16e2d2b394521c5aa9e09e678a2836aa24445084596a12e608a2a5e5f89389ea8a51a5603790e3684f0a14f45a93f12d27a2344ac5198509693b544518a2a229e90a07f59c6d25c3228889689a2852f065a4a4f5210ab1110da504558811ac21ca7085284908a32dcc9)
(br 147
(k 6 15 0x28c0b213225c5397619c3a96626c1112ec90ad25cd430a194e48429497325252ce1361368892b0d22be145444bf2e6438bd19e628978294a28b72fc518cf4ac4fc9b13d1d4a105094a4f47d)
(k 8 19 0x8898a4f827c58d5d29a5a45d91149440a422725183e90e16b3149709f282508272b390e4fcba92519ea484f81ba4a2d4a48a332432cbfa4617a5cc2e8bb1212a29185d9022ba2ed1114921c648548a125d3d12127a324448a32da59c21d4929c2ec2cd251491252fc224bb25a2145a93e13e0b8a224fa6e48c9985449f136b998a13d2ba2a69fa4a5d4b38bf2362042fd4929c2222a23f98a13653c5face13e3e88525c5243247f07d27c998b528427c13e6284f9461f511111494314c10c52223884447112b31407d1e5112fa504959125f8928a9a76282658a0ac29782569795d33ab08ae98a508608649b908d315110bf93b1164f89dae229295888982324a115d0bf1424f8bb116314549969ea8a0418db93e182a29614945ba5e4acba96704494627650a9222218d1429d94924a4f98a12b11aa49252da1bc969612fc5254f58ca5))))
(br 147
(br 177
(k 7 17 0xb085798a256a485c92b4f44949e8ce19e0af2ca4845e8a14ac1426796e5587b30626a57c2856517a324a597342c4cd2f44c4ac2d4312539725748485fc5194e4392542c4d8858d60d613d1f50b2ce5786492e50c598ea0ab2bc5b97603397f142b48929464845a9434acbf)
(br 100
(k 6 13 0x4eca70b729a2be43911286a4812f5cd1329d3d053a265c82dd5f2464bd1b18a23692829d2325c2425c92509294e89892a123150b)
(k 8 19 0x9f89d92546ca184646f16644c4794318a9184c8f62325b8b382e4af05a97e538b718a919250464a495eb38a744d9b1670b318a2252305a96e48c8f11925c44ca717e2324951b08c97a909116342b29284fcb744cbb8c50af27e46c92a5e54d710c786796e205130c502ad13040a262599e25c53833cab2bd8f25aac89f9260b229e4cccf25a9a81022dd1328659ccf1252ea5fc5b8284cf46ca1ab22945bc9326acd8ba83142fca144c499872922bd4d2122c29aaee2d261d112a64ec4242e4928928bd16a2cb121462a84087a08f1646b05197228a608a118a1f85189611e2b29283d21261c5244447557c1d52d16910928c968965f8c385c9022d4928a114c2844392e2122be0b247a4a53ccf18914f494b712122630e508508fa2245dd3d2ce0e62042bd373146742d2b)))
(br 103
(br 133
(k 7 19 0x4e89a9e2ce2ce2f5134bc9d92514f2a6534a882e54f5ec2dd6314f57c5e95927a31253c92a8a4449689ba7617524229a2e49ba26132b0af25aca7a7e33a29e9d8a7a2697a5629e25a3144c99530e584af0e62563147d11125a61d3d24a9c849459d6d16d314ce89bafa29296a564e509)
(k 8 18 0x2324940c152d450b913f5dd5925e4452b1195c44bc9b059a6e26e6283c89926c53a762922fa2e24456d4ad09042537142534c525650c4dd494e44dc57c9faf61ac928b598f2bea594f08f2360c509b18a5e8af5ac2fe62855ac22da8da6a11b2bc5f8b52053711b24a0a117e2a484a6e21cac96712d710bf91b4dc5593b2ce2fab8a7e2765393e1422bcb183b16e338b3820c1fca14dc2848714e1025c45f8a74ec5e93e97828a9794f59cb698b14d1422f49f98a29a4dc9aa921734cd3d13f49539029c62aee4ec57a9e14646c29d7757c5dc770a127e1ac494a7a9623cb7050a965a56716713b5dd1905856b2bcb88c10814fc5589f89616e948b58b0aca2f2a48c51829a8a697a0775bd3b4dc2dc57c8c9374ed2f4ad13))
(br 151
(br 87
(k 8 16 0x2564f42ec5451b16a15148c46c48c6d2e52b26614e92971272a78af82a295a6ecf86b2722ec8d853a4a12b46cb95148c829ca795d5144acc514f2de9285852b4f48c84391116e204b909594e2d46291930e2dc92ab214205553cad95f2b295906858a7827ac7b0e69c4f1735145653f272315630c384458714f14e409b71115dc535374ad0b031ea8a6e8c93e59c5d9394ec2ec2c29596307d27c8ca6e0c527c5c93f272d388f05397658c62863256c38036b19062e45045c83798a5d89fa564e42f41acc55c56702947d172418cb11923cb704d89d8872324f57f13b2369b93e16a2ce4ca560b72664f87513225641ae20874ac21d0b29c2dc7047d1c14f53928513)
(k 7 14 0x29c2052b2728589f17624627621d2b2e43389b89594f2e42e53b46c6e42da4f5732565089cb020fa28495b3a27e27c0b49c8fa9d84e851a6e5e89591e14607f21ca1315130bb19617663c4643e99601f4a1574cb0d69e827ca10a12f4a0b0233a1ad2544c27e858daa5648cb910b13944c81065a2622629c88a564e45da365b89b))
(br 95
(k 8 22 0x15b48c4449297129220406d18a4951b2be9d8929195c49c9771492e24f4b093953ca50b708114229ace95f5fc628a527227643a264f9530a522685857ca7942494498a798a54caf0514af48cb88932a64ec7502768d8c5294bb93927c276afa122bc5b95310942c831722262d2b88c124254ca281f45799328a4250b12e27ca98ce24c2bc44c3381f95ebfa46044d7f5e44ba4642cb397212327ca507d09f2eec985604c8fa91891b3a2f28589705512e5085cace6585149d8bba26226b7a16172af95328c44c5083e86748cb38849665b91b4ac2dd630a7828c5b97229aa294f4acaea160b915e14e3e88f2e24e41dcc542c2e4b720c5d89d93e12b5142844b94f32e6dcb914a12632c32ca1976538bba6e2dc2fe3193e4e52315f03e93e4e5373161469d86586595f4dd2305c9421464dc4e5231f57708305509f1f45c9425b8398b723c48cc544d3f)
(k 7 21 0x57a569184e57f055a4695971514438a28a794b46ca51251672e5090af42c1728492113d48cc92c606d53407f07d5ac918812be4ac5e93e21ca10af1ad6112b07d59431e958c15f4b188d2ba604284bd20c284579091352323eada0a52d4284a7212a482852b07d2324f9120a692327ca0996256419490a129d3d07d14129ae09af2929c85099204f0a794257a5609e6487f2e513))))))
(br 96
(br 103
(br 149
(k 8 17 0xb927e4ec93925068ada2e45345b45c8b746cbf08b0af08d2e4b56354b1252f49e85fafa24e858338af2ce05095e5aa4e4ec97a2608d15924ea6828c8d29a8988993a26a9ea9642cab22e0b726a2e4a10979424685933a31431427a5791b0b559c62b1e17226a5794227a5e93b44c24e9f851a265f8c183aa964b81869e8bf1a23e889ace08b1f4b91932ae49c458a328422c204af3142bc5a8898b528c3c8619422fc5942c28d174dc0c3296134ce88fada50a924ec8496702388711e20c9d884a166895928c244bf05091f26e6193322e1429da7a24e55cac91b15e45d251270a7af2438bf2ce4cc8b8688871092fd1f2e52d1591210d661868a4e2364392f05098657c5e93f23633a3e8b594903e8831022644696ac795e27e9d857a5e89824261ab21869da3e14b17e8d8872424cc266ac96d18625a93a3e0b52bd132e519)
(br 140
(k 1 0 0x0)
(br 156
(k 8 17 0x53d1325e42c44ca78c308f95e46c6188d98a509094dc13d42d370579568fabe11f4dc4f5172364b88f96a11b44c4893d2fc28413346c8b83d2853709d2d44dcbd17ea484dc5f91f22e3ea4a0619425e82851326e544a1850a36be94d5044f48f8a325e6048d95913d53d2d1370b585596e5097d26a8988b04a4a14dd0b048942969170a316d4b489a3618144c4251f12f2268593b11f4b4b507d13725e5141ad4f22e494a1afa0fac682dd132f496a8224a28c9e88725cd1)
(br 177
(k 8 19 0x12108d2d45183225ec3f9424fd370e60b74dc4696a8989e8c51424b85c8a34b447c9a95f1a24bd3311626e16e4b4929468b89f89fa5a8589e85ca3e44cbf10905a8fe2be5785a8e6898a7a7a2f699a8226e2fc2fc968a707147c29d1b14126e52c8d87d44c29c3888a45c4bc9391722c26c2bcb71dca111f27e1164f44f5370b227e9684586a0faceaf205aa489e88d1dc27a2148991f16a2782d08a0fa2c80c48d1dc6512907d44c8bb0a0fa2044f45902d4b41d07d1135f411a47ca4af2c694d10b4b425c5788b4f43d2e424e4dc8f9132842964bd1b07716a4fd1f2e56d05b87124e50cbf0ee0ee42c2165f96e1e89d0b22f44a44bc5fa7e44c8d0b28b25584683f8b71f411a3e90217222c3512d1045e859069194b54944bc49c1425a96e2369ba261428b89693d42c26e50a3e0b75048f8949252864bd4b27a2868588fa5a16e8b88b2ac0fa4b51f10e45c9734491)
(k 8 18 0x9f841a3e4dc47c97a4e14253847c88a4e4eca2a9213b4b4a28bf2924dd170939812d653ca293b4dcb793f26645ca084450b23e2dd2d4945649787d2960b25fa361862dc8d83e97e2ac9289284b15d2dd4144c3064f449d1325e29644c96a365091f12d1162fd255b41ac3e862d272161270650c689a6e5b85e8de2ba2e80e80ea6e5b4858b752427a9b8b729c26e93893a7a9694229e44c9293322e41824c44cb71f4328574932742d63e8de17b1952d2ac4bc9283ca9e5241ad1f2d4d1)))))
(br 95
(br 147
(k 8 21 0x1dc2ea7a508558771941bc8d14922c2344f4a10b2c283b8538a795d22ca15b57114d077494a58fa2e491026e5094129659c969430b547d4905096d234b90fa1572848f90b4f42041f4772be9284696d1214f447d251b657922b1919092abe50c9e8af2e612545d2d2964642868486da964f4bb9354ec494a592d444315130ab0ab26427455a120ee37a3e5d8509132764444fd4d050a165ec4e8b510b4255f1655f45b4a6a962969e8889512864f4a494b276c386da3608d4251f10b10b49453d1f4b44b41cca12f62d45183196e25a40896afa444a2a2e24a5349693b23e8ca560b92ec2ec5c95e3142bc2ed193163141dd3b66c3151125a24c5087d48c27a0de24421d1767c21c6704593d24452a6e0fe269422822044591f4640ca488a50771346d8b313a9285cc4385514a5092523e89847c71424c9)
(br 137
(k 8 17 0x1461fc2848d02ba3257c5081564e87d46405c8d15f4247755c5cc9da6a1564ec4e53515e23628c9329c4f43e8a142c29646c478ee24cb707711612628c28d571642ba459422c63f810e959711f41d4a12bc4ec6da362369ca6e1725048c83e96a27a1742dcb093508daae2c8ee5cc1f41723eb726042e852a4a0c69e95ebc8bc82565398711e5793b12b55c592da2dc9311927a15f2321577552b1f49296d1454f57970416416429c935e43388716e4d4268ab91ed789d89cae646c8c89e9924aca14bc2ae9c8438418672bc8d93b4dc106578a30ce25650a5e2ecc50ab83b9565d93707f1764885da6a11b58cb712f13d48d391253251f)
(br 132
(k 7 15 0x57c47d23059a462ec558e21431c52b13f2dc2768fa3624611f58c5d91a5c857d2516608d495234dc1945c89fa568584685d89a8b81e84d1762c89f8495232224ec85a5624ab189ba7213f495611252728f9171f457c47c48c8d0a32741c5252ec3382ea6e1f40ee44457a6e50ca491f2da2faa0a7204b91a9f91b17d45c2351f4acc5)
(br 92
(k 7 14 0x24a0b7096a361b896a1623e9f88f91a1428bac622e1dd2924423e11a5a847d2f1cca292927e2364fd4f12d27e85ac648c53d1720c50c8d85649da7e2b214e4f53f57c50d2d07d2769baf22f28f8be89f91a4b45b85ba3e15e8585ba36a781ad791574bd250a312946d174ac07a488551320a30f4a514f12d45c8f89a11645c29899234bb)
(k 8 18 0x1b618a524b093d45c20c9e9711921646d8b1a2e9f8b1a1612325a4ac8c93513942c8ba7e31a4d4bb90b4dd3b09d8fe978488b51921923f89727a8f88d89b8c509147c9e869c931564bd3f13f2369190b4ec1b64bd1b23eb1a9612e46c25647ccb92e2ce438a72ae9dab213b22e2c842d251941641644992558c4f539314a313f11131495814d1f055d3d2baa092d45c8c83293229d3b0875640c52048da7647d2f2ec0974945da762160fe4098a12e5085914946d4f0872722ac5d8438db46c464b513f42c4e45a93224a2165aa5612b4fc4fd1b24a5385392b2722728fa4624a246468c514254448d1927a4d497aae1251428f8ab12f23627a1429ca6e85811a92a569184188f9760fe8d81ba5642cc553c4ac9f94f15704698a2841bc9e8fa9fa4624a48c9e92b10b3152f1392c62ec958db0c54bd1b514af)))))
(br 91
(br 147
(k 8 21 0x17a11f524898bd28453889ace12e1c48f1411f41f446d370ba42c5e826c8d94242d2d032aba558b53457128648847c48447d372ac47c54d3725e5a897a8615f11b5246196729e4dc4b9424942f4ab28645d4106885aaa630d1f28696922b19190899632f646c50a6e4cc15e9b88f2d4908bb94f09995e8fa9611b284284b50ab52c4b51f28c45c45cb51cc4b45a87d1720c6489872fa3142cc8da6e23c970b294d14d46c4b05e0de4dca687a25c4fcac96517a5dc6746414e48abe9585ec972ae1dc2448f1130d147c47c8f4644ac6895629c1dcc52ec073574618a486506a2269e8c62342696d2842848f84b91e5488109696d11a5093d2cc0de1349b14e09a5996516a4b44ea4a648232af89ea2e5d8671224a45a8ab1422324f4c90b94b40e28c97a1f523)
(br 139
(k 6 13 0x14109712d1a251a124bc3c92127a04bca120c8486704d2e5371372d45da8a324256a28bb0a1484c309f9334f523)
(br 143
(k 8 17 0x9e96d2845754f1864244b85594f2120ee9691b18625c5a896902226284bd13711a1f4a6830cb9152146848a14b4284b513714b53cbd20c0ee618bc90e2ac5e8b3a668cac625a52c157535370b6a9aa593f0af48d131132942841dc43906618628d142459a7221214254c9ea5a15e918418b908348c5190957c20cb5012d5930d194ac0849563891310948d250ca30c42453cab18644cd1065464bb099ac65649091b0fe1022a51308115224509081464c9)
(k 8 18 0x28a908488558db0d60ab33641820c6b5ac2849158c6295e0af55ca494f18a4cd39149246106b1848c830d12449f95618a3d8fe8989092e0be19c4b89094f0a9aae4cc1748c93511a48d7907d674344bd292898558aba4628c1e98a22630ca12bd2b03fa26514284a32862cc4f42853f244b3808155caf44c3796718653d2b2de2265142bc9109125d4b42c28428a578849229c8b918653c3029ca2615f44cb3ac605f20c6194f1771422442794b44c44c848974d52b09736d1b03794246c9299207358c918ab14b4ac1722365aa6e4b49189e976236998c953c176919372565045b42454f2468d89c82bcd117a8d90b2d464a8a30221613a575570ca2ae5747911a9196304095d55d370bb63c8d9330bb2ae11b0931ac831762ad630a6aae95a3211920c5e93912226c3289b9571575b45358109b2f4ae9a223c4ad252d46489b8ab9815c426ac785e891272c091958c15e8da56324a144d2f))))
(br 87
(br 147
(k 8 17 0x4f49293b2ac21d1b14b30c97ae22760b53445ca362765092f5fc910978db186e18508b555c495212662ce5594158c8c86186189e94d4cc2ac9104d4851f25e36c2ac6f0ba2364697633a2cc2ca644ab16a4640a4269868f85aa7636c9ba5614a24c57ca7852cb524c6188c90e16f57d3730695850afe142141284c35c421d2f0bd11a4d4408730ba5d8db44c30e958238b2a565589712b1725a89e92b0a52222d45194228a62a6e4844bc28d3d58ca5a1604d88f242bf85fc9093b4f4968bd2cc629760972ec910234bb59c3c98b0facd8ab1422d523)
(br 143
(k 8 17 0x137048a762cc870ae0b224a26a464438b2b18b59a22a43b9562765048c8b525abf85592d16d13b3449113b5043a89da324986293b07d29a4f41dd5f26e4b4ab4e424ab69511525246292d27a9184842ac8d8aa52ca8ac62723447f1222a420c54ae26188c8a7a464249d82648f14a2444388d17a2ae9684687748c4ec4ca32122484972ac1a2479865d83c88702928c98654d5f0ab424a7aae08f4458727612e918d99262ae978425871bc2d4a794b16d48c57d3b212b3829a6183ea762951911916ab693d5dd2b)
(k 8 19 0x9b84aca11bc4992517612646a8a918a2a821768c92d0a09724dd63059d19166b197117636d3b1370fe5049188d0db4ec4ac4ad452e4b502e52b26e4945da8a5581d448a6e2be378959720bd55c9ba465844dd2527aa783e93d0c527a13946caba9eb89252c61722e29ea5a48c21d190918b50b54ed3723227648d590a688620455a9e2b2b1a568584984e46348c2f48707d0db1440fac8a3227a2826287a2ce55caea461260d69197a55855c62a462568c88c9234f420c53cab26e5e8f226e2444f53917142c55cb3a4608648c9da561068c94214a2322ac2652307d21c670992462b8508a2ace3b8418912461169586d9323153723429c1ac11ab190626c465412462443189aa7236caface0688fa2e52b13626a5389bafe5042da419352be42c958db58d7912523c574a12d513)))
(k 8 17 0x509632362ae46d1312e2d44dc898508971862ad5f2369581268994225cbf9115042acbb1131564ec97a3248c16422630c9d12f1945284d08b174a111b1c44652d049a7a27496a4a1a31675dc4da7a8588989eabe4ec55a4664848842c459229e843a5624e1252445d90e4acab0979564181fcab2364bd3714126e4ac6896a1112ac9ba4224e2d49b83e9365189092b48c30c25a4392f2429380e2438a349c4e94518648525136424c90bb12d2762e8b91272aca2847c68a5a25a17693a7a438a29674dc2e44dcc324e9082453714a1663448f9812c61052d12728414a9ba8a0fa4dc49d2d2e44dca688d25a849460a50de5185d1225a81a25d8b91861745f54529e9e89ea729184f414f0fc488ba14ca192111e6189094e509090f228cc925d17)))))
(br 93
(br 139
(br 107
(k 6 9 0x2fe9195b14916d5154311f10619f47d492b6b18688914ac11ab189096350cc397227a1fc5f92d2724842fd2b09d9062e4544ad47d7b)
(br 145
(k 8 19 0x574a4855d4f0ab9270772e456961276a482687131429e5c93b32c60c9397b424bf66c22213a212b69122da5149d856a125c97e14a5b45c98a26c61afe0b694a5f4bf1869c8d10bd8b94ec2e49d89daf6bf84e57b57c4ed6d0b92fc50c2bea4afe34e968bd49c2c25fd271729f89394353d3d0b908d17717b122a2a8628a5988f081314bf1362f661a4a09717259c47af619b5445a9652ce27e8495f2ae5f8a493630c5b4aba9e2dd1f0b927a514062a22529452125f8d14ec1e58713b30d2b)
(br 150
(k 7 15 0xa303458d4ed6d05c823c9b344c3a764cc9f8a88ad95a504688569575ec2fca89714ad274f45b50904d8bd859ada5c9514ecc0963212bc829a9595f08f63c5193f49c5ad792ce53d490b305c96616e4794912e2be10e4797e08f56d3d49c24e2fc8f1669d852af29288493f14d0ba9462fd0918b4bc92ac64f499a3e09d23c8f82448f324c3)
(br 160
(k 8 16 0xa286593b23e5c8939252b426c2e52734442493a9212f23e1dca510914a2446f05ca7630ca28baa4e4e484897ac6888a297a5589389d9850a35242e465a7a24e3790950c09f4ec91172154619453444449e888a5e1345c8ab82049d28c7713b5344f54912f32c2445ca429282945ca7a48430cc395f27c5b93f2128f99223624a31a4f43c9493149c91b294a882455315750c2b416cc50a51b30b440a4a9d82a89114a8885747727a5ca4e15a2444bd3d53c544cb0a498a55caf8bda868f88d8b951424ea4961424bf)
(k 8 17 0x14ac8a92514b2821afa63c54c0c56344ea925b52b27250c9e849444aa63149c92f2362aea1a8a888958a8939445090b1a128f8a8862d3b069525431274f4908524a28ee14958c8d98b4ed2504d16c53c850428a79225c85ca8a424cb22227425c21d2f09728c2442748f4f44bc9e96e13a4f9a2266222928929492665c85c9492562159d05352b27e2b69ea925d49796749c49c4f53363cc0850ca524e4bc9989c94910ab18559334ad5713f13355cc3097ac68f88f8b92ea59d0957cc9)))))
(br 143
(br 107
(k 6 9 0x5b4a885b8bd8dea092f2760b72b41449b091274c30914841232b5092042444ec7f18a1565189da3210221c9b2261220ca21c3195a28c244ab2dcd1)
(br 91
(br 132
(k 6 11 0x9696a25aa5818c4096a568569560ab2b4711531222e21c440a5a445250ba94b2fa57c89aa616a2b54d34429a544a09591c4c90ad1413244f8d13142ac57c7f0af2be5ec7915f44d23)
(k 8 21 0xf225a52c4f923494604275232b41e4969a20ad1532821acab146234222a79925754907f5fc26c3244b46482b553154a090e2bc016a9922a48544968c6bf9a225a2cea9ada15e325330439631465043594f52c52cc90ab4f454c2caa099152d2d1414852511b08534454d334641a2bd825d5308dabe153344c91bc29e214689891bc359561cc8c8568c5295491412969984393319210e52afe25ab6b1e1492862a66491b5041c46492b4cd7749c2965b49297726c2b559153484484912d421c5285489d464294410ba13a3585647927a1024e8ac9221dc5644893629e0c6ac93e2a4c90319122b428841a9a464b514b484919860af9672acbf85591b15acd868ae2a08a09860ab4942b5411413142ad4905aa4eaf93d1754d5530448c557c3885c4875044f4d106f122559922363252f0912be1cf4947110230c688c948d13))
(br 95
(k 8 21 0x12f2e457cb1ace2829380515242446d1729384f0c61123b8af2f2574ab54c21ca18af14619cae92f5dc4f83fa4609111a2945c8896e414a4f53b0870a52469d89a8ce5c8afa26a080e231a9da825b4b094a15f53cb695d4d52709a9512da57c958a7ac65c8afa4ebe821c295274ec5592f081242899233140a5246a0a765b51926454c5789f0e644c26527127244531630fe2342920971fc43abe07f14cc51322f64694a9d8439772bc18a57d7744c2649181e4c52bd570b695d2c65dcb8851abe228530b90e2264489561461b46f0914b5274942040fe2428ca765dca992f07b18c1dc6f2465c84fa260a52052707713e4896a2ba534b896711131429225c9c92515d1dd3b07b0cc1f8bd8c61bca684ad272ac15a489252725345594321d5f0ad11b18d5d4a694b2862beb8a9258541048956968ce859d4b1fcc997b48d09)
(k 8 16 0x14f21c4c91a1a22353b0478f221c9089715a6188483448c8f2244358c60b6276ac94b25cab8a7a5e44c55cc348c52c1e54105498a48c4784ea12388b8a5a18a294590790e28c84b9220d64c81a499123244d106b22621c53d2f2465c95613226a564b504d8b54ec26a0fcb50b548c1b9592e40da5c8de13d2e4d159c48c9d8bda8213664a2613b48d090acaae424b194b0c92ae918368bb9a2226b383f94d06b234b92d430c84a5a1a206892159cb92d461a322ae14b224c32122bc224688f228cab1dc24426cc91722221215dc4cd5f15744c2daaba9664899855abe8c9860c92966198725a9284cc4eb0e156a5855a5a8489d932234870379722765283b8ab2421565c98614b324a08a342427609a908a32e4618909665a8224c30c316b53cb915f1a284a5a05197217c68a7630c2e48713b19652a32057a7aa785784c9729d83ca1230d2325c9f))))
(br 107
(k 7 14 0xdb18625e1bc4289795e5b94b12f2828c8aca7625e9c87f0bd0de948344ab08f1725384793a0ad2dc5c88d18a578538579223f8bf0c30c328a44c9e9092fa4884e90216e10a4884498a26cd12429f840863157344a5a5e1bd23)
(br 147
(br 137
(k 7 14 0x918db04da5e55c6d96a09d464a095613f59c9799208e1b664b1606f2f42f523089136428244245252f432881065266224850ab2b48f06d1a23244098a2922f43451914911e468a496a13a6481a264a921c455923314691191a223c3456718a11ea5aae5b85597e08e3148487714e22c4785b8479861021a218a4d8f230c6f4643441c5670d114a14a5498a1a28c84796724ab28ab97218a23d232ac6d8378388c514a2e4ab2fcaf)
(k 8 15 0x1bc0e24786198a06f3157f11918a6884695a11a0de9e9663c83189111e30c5d09714317f1729e98d4845594e25e1bc47862956358db13d11e0bd26c538a51868c89f87f29e5045286b17a425430c905fd615253d3144841435257f1c52906b08f18a424a18f2324ab2dc1163b83b89129c4c84bc2cc674f4ab88f06d464af0af53c50c8c8b92d42da96a1206f15653d4308942462a225f84b4b512b324a09230b516692848cb395e166978c31b616722458c9b2dc9fa3224a2ce14e4386d9668c8b20c31a221d1919228c9794f13f4acc507f1b6a184249186f2be3b83ba4a2bc2e5110b54bc958db2fd1b))
(k 8 19 0xc094a11b052a368ca7653c9eace05959c9108ca465c86db164241215149690948d431430db2bc8f06f0f60ee5585b31424a132578234af53c5a81dd432e5230ad31a5b4be95f1568492d4ac1dc29c9a8468ee224568b233a23d1913b3151317711946c4389592527aa789592510e4f424613548c928da57c48c91242959412664f54f12314e8c84cd191b65dc5bac65785f82cc5e46295e24444a4a1566885b5574aca18358a197e5ca46a2859c6d8a514e26d194ec48c48c1724397eaf89b0db0bf21d190af26a59c9f04cd930be48cab1ac1bc4f85f90e47821c59d190ac95623291aae2fcaf15c03895627d4121c55cbf1a26280628d159d412ac5f9572bc2ae314a08ab9a2578b395761d1909295e9d8ce10e2bc6752312355c2f4b50b532c236a094d27a4fc1ad5711e32c40a321966496e1b604693d26aaf8af2fc2645fa322c81652359c4d8a90ad2dca744d2f)))))
(br 90
(br 139
(k 8 22 0x2e45b8a112e0815b4b089d1a21f48588d03ea3e5b84f95a84850c9f2124b45093f23e9d88f0a51922dc9b12d1422b43d8b749c27646ca2a6e678b58b0826c9d89f2c61f5372ae276959a25042dc89424524a504d84fa362dcd1256a28a113b10913e0de53a6e4acb914d0c91722b54349c4cc9d89dac68face17217233a272a1ac21968f93b4fc1025694615a10284a3615a0c6584b94ac2e455c9da3647c2b50961408213e5c90213ea08a185105b1864095a11a2943f82045b2b42b4b7244236858a30fe1865b942a484b44ac91524b09410ea48d2707f0bba862dc8598627e9d84f88328c2451b17128258cb0a4e27e49cad19f0fa5ca4a5f86889d97216b4ec17e5ca9e26e52a3661c11b2953b5bcb085453b23657d570b72869f93306b0478b75c52d1a26145682452d1661d55f12d16e50cc9142585274bc5844089996e2b4938a0a761226481bd4123e2c29b97248d21)
(br 143
(br 103
(k 8 19 0x1024f9431532dc508a924e2c6a4816e24e318a352441942b88b88489634943e97f106328b192f13e44cd10ab0a49372bc2f8734ed191132424bc2bc9d87b14b58c126a592e1cc9f06712e12e8c90612e5f97212e4dc8982ad250a3344a592108d11b565410c6956b0a4e06731a49c812b22856d1210468408c6c09411793458d4d425e564488f2a888992f0af2ae25a338972357f09750c2f2b6893ac22c20e6a0a12226282909722829795204b94257909181244688a5868a4e4dc4dd1309757d63055a262bd411135fcb7018cb72b2578d10938c60de20caf14b3449108d4ec2925b468922264509260c6618939092a5712b415e274329274640f25086197e28ca8a9258c24e48a9e0b8a5a57921186568464c324e3e85792f3442bd3b08125a29668a121563448c824e8c89a2b5210af232978655192fcb94ac14144c9695f12d5b4122568694242fd4924a5b93b18650c04bac2208a12b42b4c32a539)
(br 95
(k 8 17 0x2bc5c452c8996e2124ed4307d49c16e9cb1a12246a4a16e4d4918c30971532962247f0c65444684896eb88b893e2bd490af075204289411271272bc49cc30a15e449d2505b1966056110448c61830c8116ea0a120812dc2dcb0a4e276b68a126a3e85652724226457ae21270932358d16e488484509131224d45b9231fd392b425e9da3209315930d2712757c505352e423411a5c88d88d29457a762766180e451a32a98bc88d4d42b52704dca18ae29a8ca7614619c6f0c32725f57714b0c79864d53b57c7f0b915e55c14a5c91346ca5a5e2e2226af856a4e113494bd14d424524a50a117a9684fa325bac6286276468afa4e0ee9784fc579725848d9570b94bc4ed2704f92e0ea9396313b29a9f8afa360c63b9868c8618186abab263d5f30e17297a9613b46497a4612e122939092dd2b)
(br 91
(br 140
(k 4 8 0x58c7924e484c31562f41f467)
(k 8 23 0x29ea48b183e8bd25a17ab19422ac8324e14b186524a14ac26cc9033031ada0ba508f21421a89710210491033a5a1b46503f81846b2bd1309730c1dd4907f2f49f05793323649c631562be5342a60c693942504848915c42a649c630268c60b4508d63f8ab52c302a683f09b95719252d4918c9c80f63183f1963f8998cb2965789b58455a2613749c57a4214d5b4899791564cd2f2b424e408308a994129e15a938c60fe288a095615e5e848ae23c88494615327e275410ad1361949f24611e9c89fac63251314d22650451a5e2c62f4558ac939504a18b197149c2b4c90a9a4e9ba4292834835814b27d7f2c6358ad1f43d8890bc8fa4983d8be2ac3489793926c4e4b18e63251312f0ad2c64e51353c2ac8d92711b57ca8897ac62bea792325a07f44c93a9648892829a4d4af8fa1a56b2a62ad1328c13e4e5132941f4a98b18c924a4e5130f2179534534ab52c44d23424d1))
(br 71
(k 6 13 0x6b06714113524e4095a344931271274acc30d124a5595e24e5c4959391cc1569391321226c3794605095e4954b2424bc898a31dc1ac97)
(br 87
(br 140
(k 7 13 0x9f1334ac1565c85c8ee29a33aae1464ac908bd0f2bb82be35a964bab20ee102b385c8484a6a5e52d3715917a5b411a40a9a3b81f45d14224ca685e94d3444cae24f8284484b91a24f92e3222344853f1a25bca8a569d85086892629527)
(k 8 19 0x1362c6979a24896105fd130d41dd510c20765183e858c7d54491840a5a18cb927c0fa26ea693e50826ea89a24b4285494e495858c26d13186544499234dc2b24ec518fe338972b42b4604b8856a822ad4924225e44c7d352644c28af84f95a48c658ab5848d068a6e1534dc9195912e55d7f13f4e4505771561372b4c30a695aa78236bfa6e5649093f4ec6744eca895d25e30d372c2b18b0a569a82cc41aae07758cb915a2369b8974942840da4d84d15c2e47d1592561181191a102244b8a4a0511420ce3784d92630c570916a42ae4dc358ae26d2312e5684f8912956d09d8a322614b2268d92130cad0c326e54d630aca9695854c44c518ce4997f2363789691308da56a5abe1222e4298a32ad27))
(k 7 20 0x2045052525e4853b15a0fa2945596726a464979a2284a7855846ca897328c9995f11a29a485194ec28c4dc8c8ab4ed4b01f47728c9d94b07f15a2ac5092eac8a5a9e48c26e25ab1946979722441e43b93601f94a9b95713701fd3752c2943b9469d8a5a128d826e5c8ce9983e88d8a32e4972cc26e2fe29448abe48c7f11a2a44cc9b0e6898a5815a44d371fc50a3655c9989088d8fe2b84f0b925cc3))))))
(br 147
(br 133
(k 7 16 0x1263ea4a524c59212ce1265094b14b04095e27e538508d119ea58a48b69495351314b54452d710b715e2e45b5352fd3725e0bf2b262c9797108f2452d06457f23d4b2424dd25089a929195a2924b4a5ac61461655b54d04897e345490b72e20b891e5f922928524292a6a6ec8a264852b16d091494908b70b394e23d4912125cc9)
(br 137
(k 8 21 0xbd1b633cab867a9aa4855c8d95e17a574b73445052505587d3162854126e5386dafe0a48bd2846dac65f92223c59cc589794230c244ab0a494206896d1f44087b284268ab0be3f81bd631ccb70c3a962aca495f26e2d81fc8d96e3162522caa6ace4d4aca962fe918d21424782823eb160b231a318918e630c4c94236cbf13711b2c62463e8db11e4994e25e0ce8d95b0cf52c16733d4b13619e59c4d8a7a364854111e13826d670fe67497831a36236c58b3ab623cb711b30c0ce56c458b61ac5b8ad9360b684e2d9372421166889b5fccda4636caf2b4524316908a9967584a4a9629252d3505858f17ea594526a1a2b299d14b29aa4ad216d64460cbb8b2aa657c5e957584a28b294d4d42b4b68c893a2f5494dc57d590a7067ab2578a982daa9b1e484af14a5649312115933cbf0bf18d14d6756130c6d83e8670db1cc5795f11e5ba32958a48ab94d25e2ac9316e214c9)
(k 8 18 0x1490e629d4312e4644941fcad25617c51828d2b26e1432b45091924a12e5c85c92526e488c5946a599e324172b394e4bd1b24236c0b912256afe4bcb08730fa4244258d23214911a2cc84a6e494a1830c928db1e4ad2322be36d2b05087d30ccb89a0fa2845697226e494a193b17a1225091914d29295a7e15a94a3614324a4892b294bf0ad16d33a2cc26e6785b54d52c61a560d14ad670a7942ac89597e2465c8ca85b9a28c82052b4944945047d2ce17e9b9224bc6da3623caf)))
(br 103
(br 133
(k 7 14 0x12f52c6892d27617292896aae2964e51323224259c28d591572323c913061ab25f8a296e5f42a2578914bd2b0d114b15e92913256a78579390bca5e424b39a21424e4c327644c8c8b913b12e0f22125195e276488b913b2fc4ed6713b30c27e2a2344b352d4f0d1a9e97850a265688486453f44c9796718625c5f85ad4f2124fcc494512e30d574ad37)
(br 137
(k 8 17 0x4fc2d6a59612564fd350ab24224a9c82ad3f236b189f84194f58c32ca9a72a5857a565b8568b69424acaf94911e5f82bd2b46452c0fe9a8ab5dc2969c96e57c5dd191194ac7713503d4ac8d99b08d8fab188c97e4e4a718d15f58c9c9a532e03d4ad192da08d29cbf0a09962365e96e978102344a31f452c6b11946c28c8c94911b0b72b458c912723f8c317250846cb191927c2769589594217a4f94928c4648d8b6bc81fc5096e2a48ca6603188d06c1a28d8762ac9f14e156418b7052c9f933534d1252236a2949063c7d46561172172469214ac0a718d350508d65041f4cb0a146c4ac9d2dc1648d2b4505392bd37)
(k 7 17 0x4dc4dc6b2ae0f2ac84b9372325c8a30c6a6a234af8b8a322e53b27ea58322524b6966244af8cb27e0d692829a3f9a22da5346b5e45ca968489284ec9a94128a0b268af228a508b94dcac919286c185c85b84b47f3449a8b9a8a2565ca6e09b95e4fa3297857c9b922544a0848a9229e2c69b8aca4a4acb9142464bf15f26e15a2842b44f8a12561c94f2fc285770a125cc3)))
(br 151
(br 87
(br 137
(k 8 15 0x25636ca721615749456850a724d5231572beb38b18b18ad2722e45bcd12842c6c9ace1612845a59d55c2d2b693546c55ca2895a6a5745bd7f1532da55cb0ac62c694af29b82e43594d2363089d935135584928b7a9a4081f4bf98b16ea69250b9963534af895aae4959d17a6885b89a8209595347d12b27429a3e93b634a14645fc2ae1dd1930eb19372ba2b4232b18db29c1b656b2e4e458c106b193910219c58d5f1f45693317329cc28afa369a8a695724a5e49f85695757c57d3523231e55c8ca361b6604812dd41)
(k 8 19 0x13905b8a2af236c26cb316d59cd111a2fe9a8a88991422e25b95f2b42c63f86315a5ca369b84e5455845b45157f282928a7ab20d14dca783794b1a2b684c8ab17a918ac91b4d4af82b48d91a5ca5629a4acb1a322322be2d2534ac85ea828c85c91a29aa7826cbc8b94dd5127c6da7619114f2561661029d94d2b49aaf24e4c288db822a255c9ab3a9b8c792b14d53d250a5a4aac8408abab28c895814ebc9061ad192ee2dd630a78605792b537232564b181f4ad2c64645094e1462649b8ee5c8929715150b))
(k 7 14 0x2968c84dca78b1a328d94311b4fc18c46a561425197206329a9a86d86357c46c20d570a14ad1944c1dc3e8569194fc8d94b0ce4dd0b0ad24a11a1fc27c95896a1645885a265c8a524446c4645e8a09232842f4b18cb13f55c32cad0a09372beb18bd2728d8fe11914d18c2fd29156ab8ce027cbd1f5630d14e4528aba56324a344c9696e065a2648d3306b2f49b))
(br 95
(br 87
(k 7 13 0xb09130898918c695a322cc8d81dd1b15f276545232323f8db14917d5c4244a888db3a2849c95a4644952b42c2b42aeaf919081172216c08fa2cd791b64684ad231b6b385086593918654c29c32d3744ca895a27211e468b949448d2b018d772be0fa61a568c8db171048a6e1428c97d534478538a130e6bd3942d3f)
(k 8 19 0x56986a58a5a9e18d48d3b08493b25d2b2c60a18b330c3e8a1232cb81c9090a115a3f85092d2868c83f90b4ec7911a0fe14259c4d2165c84b816c8313e2453b13242ca507914a2f4b746c09f4ed1b28c46450822d1952c5b88d9391fc1f45088d0fe5249c8ad09f2e4859468983f8630a18a114314b53c635fc3990928a12e9597212e9d83f96e26e2dc4f9861864dd3903f9864ed190ad0c350cb892b07f494af8a10bd27c6d93b13b29a234b887f4641b65c88e21207730d5f2dd1b09909911a8d849427d1946d3b09f18c5194a102143424ad24212e5089c94a4ec1f49681dc4bac6a18832e44b4528c31912425ca560b918695a32858468bd03a1fc1fc5844fa324e44dd0b16329ca10512dc284858284ad1fc2dd1b0b70fe9289d8bd0fe8c8fa11205a20c288752be2f47d10b2845283ea725182b47f07722c8f44d3f))
(k 8 21 0x11903e91924a2454d14d0a4a9ab3a12294b185ea8248d1b12153c618db04b07d32c3d81f4afac25248ca661192da5242846b534514a6a6a2f458d5f13910d1b0ad09f14a0d44d8ad34431e2947d136b68568d21b64089ca920532b44d8d609c8fab6809a289a24fc21b22274292b3831ada5689aac25085086daae2be998a6a36525c109993e07d3452b12b28459d6346416346c3f0af92b55c4ad1b0ad25636cb3a66318584a1079102568a209a558bd674af09b1531630a14e57f2beb388d9396bc26c50b3a11b344a49211429584d9925183452b03095d2c629a8d9a220415e2e841584348891f4325490a31ac236308a912b2044e9631123251907d12915d1364f8cb2562744895e0c68d8bd0bd2562745794650af28988d8db50c44c324959465144b85594a30c4aca5856894a72898792bd0b)))))))
(br 84
(k 8 22 0x123244568b29511ae519b1097204d08324968ab45c10eb394b08da224b4b91ae49d3714b48c2342bea59372a205ba5a32c61ae21949111a24688810e388d711a4b92732432496946127324812b42446b9116451f5b4a083f84e58d24e3c89590b0369722cc4694628aa5a6e26e11aa5956b08a08a08d72b4b88c944c23e0888f248cacac228c971412044884b8ca5e4ad0b7324558d761412d2228f8ab21cb085b8c91720b92228fa6e25a6794648c0ca8f9611726c49592723613e3252316325648c5c92d1923888109714348c9992725a15a8582b4b732495a22a589c92b1713246452344d2501b49f4dc8984f84f9112ac27c650ab50427c4d47c2fa55a4e23e2e84e99214606d1925192e2ad170389110e62bc972b40a24acaf26e3248ba4635cc5)
(br 107
(k 7 15 0x4fc23ea596e1234a4a2a560de2045983c93727e5b826c4f96e8f88597e5688507f146292488bf2464688f8a4a564e89b91f157085aae59caf855a9647c9113a5b8bf44c5445449d2524e4a08469412728983c82347913a3895a6284f94f12916b15f51440a6e234a48b495a1a29694d282ab83e92d5bc246958c54fc28c4fc358b0a565b8c547cb9)
(br 143
(k 7 17 0x9d89c8b884da725453759c55891ae60a4ace5449c9572469babe5d444d4106d4b4958282be8912925353911a2463157f07904f9560f248afa6883f9720970974e4792e2534a095a2be48d2b1751a211ab88ab14d5e4c8868a4a2e52d52c33c296234898c64ed230c52ac1e46280dd2d0b65688125d590c51a24dc344911025044c8b915a518087275393144689912210e0f24083c9222764c846d2718aa08a30a3234ad18d2e4bf)
(k 8 19 0x12b24650411a58462a261491b49d82ad23544519452969589da8222642c2b49917720d7110b0ad44c91823d5f11a929412444ac89a725f8559252dc1251252fc8f07f2cca7a4e59d2d12d0c5093a565b89f44c8d99e14546c30c2364e4bca4a5241e446d792b50b2fc42c2b4bf10b4ac4f8d13141a22144089917224456848899172288bc91a18aa5a162cc4f946122166314bf0872dd67053c4f98a4d4a096129a5597f2ce1a29c86295a8981225f8b32b42b4b91a24e52d0888488af95126aab95a2cc2f256a4a4e407e2b55731456d270ad46cbf0af86b196ab85c9565b89f48d37))))))))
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

theorem result : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1.H2 := by
  intro c p hlo hhi w0 w1 w2 w3 w4 w5 w6 hr hb hs h3 h16
  have h1 : 107 ≤ p := hlo
  have h2 : p ≤ 107 := hhi
  have hc : p = 106 + 1 := by omega
  subst hc
  exact one_case (by decide) closed106 (fact_or (redAt hr) (redAt w6)) (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (blueAt hb) (blueAt w0)) (blueAt w1)) (blueAt w2)) (blueAt w3)) (blueAt w4)) (blueAt w5)) hs h3 h16

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1.H2 :=
  OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2.result
