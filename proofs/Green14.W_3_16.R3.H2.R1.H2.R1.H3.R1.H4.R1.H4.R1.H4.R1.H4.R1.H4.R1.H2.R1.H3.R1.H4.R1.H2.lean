import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Branching certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H2.R1.H3.R1.H4.R1.H2`: the innermost unequal reflection pair
is p = 107, the pairs inside p are folded, and 7 more cell(s) are fixed.

The lane-parallel unit propagation checker on `Nat` bitmasks (`step`, `advance`, `splitLanes`,
`reject3`) and its soundness proof are adapted from the merged `Green14.W_3_15` certificates by
Michael Siebert, from 218 cells and 15 blue terms to 238 cells and 16 blue terms.
The reflection step (`foldM`) reverses every lane.
-/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2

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
(k 0 0 0x0)
(br 117
(br 110
(br 158
(k 10 23 0x26c288cb0cb47c4382bc48a921414dc5390f23a50cab96e28227650c284bc89d9712821a56711e24441a92458319371bc5399627613e5b91b2d4a909a89b2dc538c320415a438515251e4a3843a3a27c32c8892d152318879435642c422ca090e119204631591e443c419529a84d4928a10f24f82d53524e878a7a8e29e26e5a92528256a7615221c1a4b884c4a943c50d594d44faba23e15a9993716e49c27c2b42048b0d25b8df1063153b0b151c11432c8b14e4395f524b30ea12e2844d89123a2ce2bc538870a18c65ac4d5711a426ab232ebc82dd4f14f0cb22c5aaba11a4d4a72a4162ac8f215915943cb315229e9b89b03faf227ca384595221c5a83494e65aa609f091ad66584096e4584da660de8f89b95e0ad22c4988113e214349661062a4204ad13e538ad859a9e27c27ccb14e61a925e82b48908f9122f48708e8df21c6903790e1265a95210621d191690b318a4388e952465350cb23ea486f89aa3e2cc858a98bd1fc5a48ca862923a85798a116234488c517a2a41a4549192d4464611beb38ba29c21647c99841a762228eb2e28e0b23148e8bd564524628d21028c856912c08998928a70c2569470674d44d02123e4f85392215a2e265838a3e0fe598a0a3a318d66386589323e17a2c6bab226c4af9513aa2a4c6865b0a0f2b6ae22be19647c92ae2d68e8a822c62f44dcaf18e30c204a717115247892840a4e514b323ecaa92126978638af0af1be3c856966504664214b8966274a921c5c4a08b209f14e549120bd0b327c6f89113a2920feb89862da658f22241122a8450de24c2689d16a2cca906b574274224a92a617132c7908961415d5d262524875e430210f2453528e15226aa3a625146909a8d257da1181164cc857c696140aa34aba2c627d4905490ea08478a918128426cc08d62cca28af9351657106396a44ad20cb07552432d7112625cb38b30e2205950b302764fb02b88822be538551354c44382a95a4e8c713125e4d43481a49313a4bccaae25a8568879712cc5a89893e31ca9464d1)
(k 10 23 0x264419470c704ea8e574d126a6588f09d14e11e2764bc27cc714e18e85865a8e6896b5fd4b10b26a2860a934463868a6a65a5e45d1d03f966059a12568992f442d1d12f27c24e4bd4735a18c479b127668c6fa6a25e42d5d28c4eca182d6ae9465e8548d628e1522bd2f29e29cd113b2cc8ba1e02085329c6997a31c8b8539a22a63b89f0b389da860fe28c8b95aa389f11747426aa18a343c42c938cba8e43d592cc474a19490ea2a4418670750fe1dc4e89321229cad3364d88489905aa8e0ea5698e25eae8a39663029a84d884a5e6884ca3a6590e0912a42824796b5a414e4c90921e2a23129a824509574bd11d2a4a30a92d28b8408b10a32a42b5170ce1d40ea0aa3f962674b185887f24451c6916b1464d5712f5491a242ca394517f49cb884c853840a125ea5a28e8b95a1d424d631a607f2cc5c4a926a2244c87528c2b4212a49662a43a9451a245ca89351e428c2f43587f15e6589b14e2a48b8df24413649832c9916a1e42d4a9212598548bd2dc5049a93128a5191747428c1e4688bd132598cb43c52452517132045966a48af2d226cbd1121a9474a89490f254962b385388e814ccb13634c618438c6b5826c6370c32c6b1ad2a64747714913412d1dc99aa63c97a1895d4a48a72ae9a84891e18626a49c6251d2c650c619966884755b2a651c21e3c86188d23d610c329c2dd6b45d4b0af04d9321221dd090f215e6897a06910e0fe84879091344bd07f1411d4af1532dccb09b1432bc8f07714623a6988f20432c262aea12344a91691a21522649123a9aa5e9b85b81a2a189b146b38a718a34c5b90e1a24f869a2e18a54c4c84383f89390e56856a8e24e4ecd122eb383453b1324cc8b90607928c51cd11328796608314734d3b0fe2ccc714318e2ce15a6b421d6b1a26384ca8e28659d0f0a958ccb043ad62e2689361529ba5e9283f84b8598892b248cc5025cb334c5188751c538629172bc8e90619c3a85492211e568276a493a4948b87f27c15a3f8850752ce57859a2e4d449c9f0971661ac4f94f0ea132518931dc292418b303089713e848399325693505692e20c531492bc0a34241fc995d4888ee1628b9a626a26a3c96b0ad5757304fad65397a0b315126a4995e296539a20ac9669a8439a245c5896a0a72a44ecb3043a6a53c3a95d61451c208a72f42f4530790a72a45a91210910ea484c93e49c2a4a72b42d4a18259524d4938b3344cb16b1520bf9a2548988b88c653c68877264b5a5e2ae22589068ae25ac4c49d92f2be24cad8e19a615a91ace45d092921a204490e4c95a1ac578a70870bf9a2359271a65480bc4395a30634d710b6a4a960b52864389926626a15a31a5e53c53ab263a3e276494979670d12cc9683f843857a86b38a70a752c4b4b194523e49c4b5372cc98848c50d3724e5b9250ac90e598c308712e29cc71462c54911f2861661ad6706390e98859a4a2ca979a2568598599a230d350b314f4d41dc2149b0bca5e5cc9299626a2c4b31674b571149196bf8a70970a732c6885196a5fc52c9798e8f8978c1a6a29e9d8c748c4ed271250a918e2d458a762966892f6349f13b0972c44389315725e548a70b51964f8af01265ab022ce9296624a5b96b54c2ccc30b308725e578ad0cb2d4d143d19))
(br 107
(k 9 23 0x1292c22cc5842e2b6af2284419232120b11364b4569922248498a8b851d7f015e569021b4284630d413a51d7f0a72ec6496614210a2842f8af2cc3e85a95a518388c90b32965b8968b84099e3125ed2117b14f0ad09126d2314f22cb08830418af20436ae629e51a2e1764498aa482bd230ad0c618a2588707f1be5982cd6b5fc49a9218a948c925e49cc7056527484978969490649125a4a4a7615b28d73109050ab6be92d2dab185b9496c44b45093b2925b493b3a26e06965c4ecc912d4257511e1cda71632cd5b60c4686490a2b5752f65cc9d8598b22766385252d425930a4ab6c489694904e96e2153b1651b463afe2a2424275652d215ec29450a88c513a4092d0ad13aaf8a88c51a44dc428696254904ea9225a3486295e116368c7042a924093b3256b089585174c40c90d29894924690a861631665cc1653b12f2766496145ca592127c2d6ae88913b28e8d8939924bc9889f21e9e83f89189ea6e5fcad96f09498a65d471475c4c721e57c9397b0df28e5b89ea5e0c50c548c96862a5e49c324ab31c5bace2464bc5b92727d130c2ab2574cc96d0a38b222e9383c84f89315e2b2a7ada5e44d8b0abe13697ae229ad68bc94d2b240985159484ad07913b25e56a8614e2b45a8235591a427c890f22ba6485748b0b526c5985a8fa3186795949d3d147147204ac94f27618e33c4d94f276ab99319949c1b58909e86d23433d2758426d2f09790e2da678bb0b315a5393b50c53d214c411145c53c204a348c2bd9314f2be6784999619e8d8afaf629e142af8cf55ca19364ec2d48495d51d4903795e0c953c2e87d15a1cc8985691a21c2bc93049a8e53c3d8a3abe45ca722c2922444795729c4b9170a78de1f4a1818d4f08e458a72265790219e45c408da117204bb1492c425e2bc932be5cca78578578de252a78be8f64bd2303e9269d88490e45cc73152b)
(br 104
(br 133
(k 10 22 0x14625a1dc578a904e90e4d8a99329b921047829e9aa7a57aae011e42a6e578a54d423c69c6793b2e29b93aba89e97d50c2aeb6aca54426e21c9d4a459d2143c55c19e968a8a1e9b89aa8656d2f0c309aaee4f4b898b11e53cab97f14343caf58c15704293ab684e95e9a8a12a24a50f29a4b49094e09b8a89169788728629c3b8b3246294a995e524ad02942a4569764385dae21042a44f4dc9086b17156c14a5696629cc70cf0a499210609d23c654c927467a421065d57d674b385197a2d25f52f53d1710f49c53cdf10e51c52459c1dca3a1e5244d4be9be41a8607625e242649366381764195314b474cf18628e28c7733e0c319226aa1856841a1e2eca30af13c26a3b90eae97b4bc93843810e175652bccaa5e4742eccf2921464bc67a6a4781922d4a494f2bc4eca7a1e51cd98ba9865199f2e64cca9a2e05d17f2049790f26a5d8ad28e32449ace08f0a62ea8e85f11d26c8731d3708712115b2a65ac649471bd2ca17aa7a4221c8da2e2d44854b2bc9e9670baa6e56caf93d0a10a14dc284a38be3249eace2929088ea2e638638c949cb30b9a1e51c638b5a4e26e29e52d0f24e29e8b89b9810ad5949697351c21e518df18ea184b5172962b421c34b2a62494a92ba8465354f447428c1fc8719e4d421c288b514252428c6910a0d2628ad2f410ea38ea25821e5197a2be17a878b49be438ab09c51d3d0bb0a117a8792708737c6388c99e4089359c27a6254708517a0d24f5471472ca43caf2c6b585e8af4742bc5945e9171a48cafa10a29e464af4d428e939269094e98851d09132212264872922c65a89b8831292444398a28e648c79762cc2924c4af29a5c4ae91d2465bc52d330284568ce2ecb79491fc06f19c4988b63c24d7f16f1164395e0fe24c9694914c1dc54c872922ec649470bf9662ec6f50d370b792d1fd770578de27aa3aae0a191d12d535375fc55ace0ba8feb7a4e1762e2bf8b292d4dc535571922e2a38aea5215e988a6a7a9798e15a5c49b91d1922cc5d890a8eaf8584af31e4649997b25254c909492ce1465987f15d4dd4f0524692ec2d6a498a1e44c8538bb2f454cab9212bc4c51d0b531c4ccc937d13)
(br 132
(k 10 29 0x9f0a2a3e0959668faa252420ca99572d657a2e26e28ea899e0c52928ba762ae544a9833a8e9a94d05786289b2cc4783e93e12e2bc531612d63fa2e32c67a622ae8c94324a10e32cad84cd5f29c3b89d847b221d426d512ea2aeb385a90e5783888747c09b5a4548d614ea993e13e57c438662f2208b489f17621c9689e071129654585232bca98ba1521c4a98f295a2e24632a55cbaa564cc9a83ba76a488f92926a4ed4f0aea76191654b481875859554454a3e25ab68aba6a95a8e50c50c51caf2a292856a324c422e0b545ca995e26c6590e30c4994d2764a49aa6e0b3a8a0d29695f11d54415e26c478cb1862f49b89d10e9a86595257c5149498a18a34aae054a2e3493511d18ab8851d914a5750ababa274b6a4a9582e2b68b8a5a6b4afa56246ca95d2ca4ed4909ba6a21d1906b4c421c4e8a50b510ea882e99d1614744395222e6291947ccf52c5448c855ca396748cbaa561521256cd234dc9884d84acc513733c8ca462ac4648e93e2ee5d4b3a7617627c26e67a3a4b8548af99e5385389f1564745987f286a3a3e09baae15359c3ea324c459d450a914c5d58930695862a8e534b5a6a0a5ae22baa79474ad290a399e474a79672468d8b882f5752c2246a49293142fa628d22cea282bc598c619d5d583044aea62a6a2765483e89b95f15e224a78d9afa4b4c5057ad64d4515831925f4225a926c28e578bb1660b360c5da9e0af57d670af23c1bc6194e27d5b15613e2eacf80942cb3e23d6b0ad46c7f0ad2a5310af08729c292ba8adada17529cb3ac221c4798a29e1ac55cba99e3189f152a58a29311670b898a969311234dd610c55fc58455d492ca5456b0a2a963f82925798a27c67b062762cc4d84da5a244644245610914c4c50c55257504dd61474a947d1728c47c32d3513e1374d53b29a63824c55d5d29aa392d08b1522f662428eb2a868f829ac495e18c948c517a9b8a68ae92b1bc4d8c915a47d6f2fe28e1528f96d53c8c857857aceafa4623e4fa2613e19d4ac9d8772ca23c969764cc2d49985494623216323251ca289332644c772ec246bd91326c3241263b97f146156919762f415a2f56332d5117f57c2568c8c24f8d19832666294347c2ac4f9191430c551c6499b48c8e97115b0be1064b83885a91d17aa881c4932629a8a923224662aae50c13ea9983146314a18bf84995246450d2518a3229b90e9d88e95b2322746288f15a5fc2e2cea4a35a9b8518a8a462f86297ac782b8a326e2ec1065d90e65a5632654c9a826d832a69884dd3168cc8a2e0c23140c62ce4fb464ac4d9462be59ccc8ab30a49496965032471544a2925196aea4632e32c548afa46c18bc9612caa1862a2e8f82a69ba862a6a38a686312d2ca5348dabeb38ae856a8a2ba4b5293145742f55f4ac5a426d450ab53c515471452a4a6ae217629eb385da6203596ab393e4ad1944caf05ea5613748c479352620c60ba628b8a32157464ad17a2b665a560ad18a95a2e579860a3ace9181d4af50c9d97f2b632c209310d621c54cab89da3a23a2a4cb0ce95236848ca9036952498c50a955c11e12c932a650ca518612626cbb5744ec6595a95853c53c5d28e51465a462a2495931951ac6548726618abf8438ab50d1f14d28e232534ad0c509f2ec8c8bf96abd81ad4d2a428ea68ad50c9585282e94d2a44f8ab28e2bc56aba8998e1362465dcb09962a6928a7ace2629b826e629251510834a4711022a28ca764d425c9b28e06a23cb08628c89714d48c9061362684dafa1365f45f1191ac4a44e8e22c28e8cba4aab84389326e26e9a89a88f25c2a523131464cb4ac051aae4ed2b20c9ba2e2be1965482a51d4dc4dc658aa1361369b8c61964b49ba3226e6283154517d23aa88e24cc2ba5c5514951f33d2f)
(br 135
(br 137
(k 8 16 0x29d7913232454c508b309d47ca911913e1665096b0c507f27cbd0ba93e42a520c529c1e4bb48c2f45097b10a4652f1230a727a938a3a5e0fe3d893af625248c31ada50c8c9961563242aca9059abe4f9370ab9561665d49293151c4c51926e34e2ae5585597a62a523462d232c99575430ae116cb8438c628654843a322329585e96159c0c960cab90e17d5f0d1ace28e4647716a5585487728e4fa5e0ae8c60558ee51d8359d4309929c264bb17a4a432ab49295b429d5f16d03c8eea186704129c50c9092957c7105714e18cc548caf)
(k 10 24 0x4795e55c1f4a58cb2a20c9274b49461a455d5d09919121c2a54b2bc5ea6a0fa2ce26ab0a2ea283242cca8b22ba96d4a452c584c350c4d426e9a8c656c26aba98a2a4a2a760ab943745692a25853d13d14e296ab834865a965149e8a158494a4627a2ce2854317a4ec939754841865083258f2864a46295d2be578429510af3153b08109748cbd13706f25cb8929192658b48b4a7a9a89e8328aeac24f45d08527623ca528a13a20c518cf196268658da2b4a94bc2d6a581fc3156b19221d5d24eba85b49b89ba9625c5a53d4ec538958a70af27659abe26e52c598a70a732c32c6b0a70a728cbd065946c18538c90c932d3d30c0d613a54ace152518a592b4a49e99e9a8574c193b1616254324e57ca594529e0852743eb522764dcc94840b5ada2523e94653c2dab594f59c6c46b24216b2da22459987624548ba992be8c3a7a9aa8e099043afa28c9b93a5745d4bd0cb325350cb4f49d95b50428c54857d4b1fc0a951c5e90e1964f8a199eb38196b08fe0ba1862ad6b18951c9d95213b6a4c90c94f52113709f07d33c619961325981dd371660c630c3f9966485188720c2f46794e2e64ec538b3aae242658a327a54a6a8e823d5b0ad00ec9f27631e31ab6599460a7ab6ba94e12129e56c5b4c55d53709b9215d48715b1512b649d755fc2bc56cc7aea595670629061ccad82b54f0bd59c5d4a7a6e12729c54a425181fd7324e4eca88bb2c643857b06b582ea628a90c54eca34ac0d29585388723ab384d451ace418baab6146c1854a9eaba2e12e1dc6792710e0c6314678518c315a28e948a920c17a4ec67a865442bcc32ec18645caf23d370c931e50c9aa561864d4af9470af17b116618cf5acb389b94758c19eb18ee22e4ad5b17c0af68c8306f22ead8d626e1bc1fc4faa226e25c2b86313d1bc519520b395d265691929a8ada4e0d626451c1dca3afab483e893932b59792526799697a6224225e4a5651610991925192925e52d570cc862a5250aba25e59ca58da2ae9e85a4a1604146315290439670f25b44a4a08c6a588b85cdbd29e6294128c33a95a462d2a193a098a2e4389483c8fe5189a0632ae594a094352c45d2b2ba0a8b128b9311235a4a0ace56862a422ce4dc286545370d620d5d1574ad2f0c94f4af12f14255c5c53d22e348518be890a622622622e9573025142a46d574654ad17d4f52f0ad50455c4a4574ad0f259c4e9522fa9ea4627a28aa5ada18693996928958a89772b655d7d13d32c9b820cc30ee16615623d5708f15720d432569d82ec8f19e50c5992f4dc57ca7041ada1dc5d4b6aae5ac832c657ca797112f23c9d1434f4106618b595733ca192f4dc30cb30b593a5395e2da2dab597525e50c242ce9a94c42957159455c14b1ec9d13e9d9770c35ac4f4b514e09d4c43599e296979969a8be8da0814acb29432b41750fa3125993d2d6b6a6a16d2759d0da05594e2cd355f456aa609588752c538cb29ece8508b585396b0b5aeab6b3a1325293a1b468dad25e5198d4a5191612820f224a3b95d19d2862a46b52c62457463152518a38ab0a1b520cf17498aba548690f21310d4990a54644dc7d1922329e8bd4d432c4dc2a5212864642ea8ca7a9a97f2b652d3b013a9396648c48c57cb32ae548b5992a5827d232ae9e94313d4d44dc6795f2b60b0932a38ab1fc2cc4ca4e11c5481fd5124e50c64535324a34751f))
(k 8 19 0xa3a62598b518a2ec53891b2222c324b4a7a0c948c7913b21cab89889d051a92488994d44d429ca327a27d6703a95e29d1d091131264a48a148408655c4490631c358ad9764ed2f12f135264bc879121314315492f52b11713b26e514645351732ec4dc5599228a5451d08e89ac19462624eca1864a9253d21064824d87245492629e89ea4627a4c44dc9899b56cc38bca462a238895a3205aaf26a4cc8a3372205510c94dc57521151465914bd1f05e5372de59c5e557332a991f04c95e2ae2ae439922be4f84dcaf24c5c5650b5176518ae851ae28f8989421360ee5d98e15e17622c518892ee31c4d90e18c4991f3141e4a097a9789e9450b5504628ab937464908ab9453242d4c71212f427c6482f97631c4dcaf116a9a4652513))))
(br 101
(br 132
(k 9 22 0x13512323258423c4a454d23232326a59671452522ea9a91b53cc512327ccf1124c456a56048d4f33c88a5646d25091a522b5130584bd44c2b4c718a4a4a593116646c9d91d26a33c9296e0a19522fa12e4897a55c4d85e952c28ae96249422c4e95e12309d116498af33c6486f5e4c507d27c2bc710a90fa27427459c7d33c314bd4c44485f4cf4642ec6183a93e4c4438c52b52b05697a2a4b700ba5494315e928b517a958264a6887494ad08709925692ac22c44ad190d617b2562bcc50c52ec4f8ad09f34c11c2645e92b15269ac215a48c378c550c4dc27d4d4651309f0bd18308f226be8fa958ad4c48e98e978524c18b6a3213e449524b43e82c4518a927cad0d328612e50d2b2f444c2598e14692834ca898e24c548a32562c230a26cc70c72a42b4af3142f59112b18ebc8498c719215a55c5e8c74ad310611516552502b5592c25f49f2ee2fa678c74652f061c9195a2c49d98e5b49582765e8a92b45385895124663854a4aa48cf44416b27c53ac21514bc9d98e8e8a48438c71265692b18a4c48c9372cd1f)
(k 10 22 0x29e29ea585a4ad4bcb712129c10e52d2729e4f42a4b4a5e2ec9498e27a484cf04e9420f2619330972f44f88b0ce13e4386313625eb3942678ae87d13a51c5d859d430a151ccf16692850828ca194b2843c92f0fa678b153c448928aca922929e8bb16214249489092a5ea798e11618e22c5a8c32bcad06793d2422c54729c2c427c4794e08b284284a91712f43e99e11e4484f95a93a560614f450ccf0a90430ce638af2d40f24ccbd11e18c588871122cc53caf1bc525410c717a51c2a44d08722451c28523584a713d0ae93e0f25e85e83c83c90e0b3284104bd25c9f0d20494d434a8e9e85d8b329c069a764f94b2cc895247d031c2f54127c498c2524438af0162c3834c938bd146a4a969d84ba4607f2f53d1494849f1f42a4b50b11432562a54729c2c23092b16a9795a07d4ec34828eb387b11e1264ba7650c9385990e5ad210af2a45380ce9d9122444eca931c31d231212f22252f03295267a4a8f8265190fa56c5094327a18a4d48b15d12e2dc939474c413229c1f59d2f256c9f31628462ae24dcb38ac89e9194d488a3e044a7a28c3893b13256419ea1a8630ca296d29a23d3b14b5dc5652f0224c319e1865ba8662c8f83cadab58a298a8ca6a2b450829e315a909d164b591f07133c5ea6a28c94a620a1a5e9ea265484c831454853cc54ecc31462c44c8b526e29d1928e2f4899664942eabb8152d08bd2b2bb9464c428c92b1e13d054aee23c53851916628b328603c98ad1b1e4c4c34d4252ac8648a69192ae0995745745e986baa6a2ae4d55928c2a49e95913d3b1252ea18330c4f822d3b1529e8bba960f267a6a59c28c9aab22e83253b2b253c8c9292c40648ba1e45dcc325d3d061ae2928a716213b27cad4448982848d26a0ee0478ee33d632a211c2d49e84ba4a2b8abb0ea29671431420ee628d254844ca90ee4f4a894326a13c5894e252142314538714f43b84c95a27cbd0770f250c5dc56479146cb8b114518a899870a69592229e94f286b39169185a85704593a126548ee17a2a4378730a928c22c584a90bb3149a9264b85d8cf12e30656c5d8de5783148c8679521422a44587d24c9730c16a2624c88b02aa4a4c45a88b1bca912e30c8f093055494284ae85e85095252d795444951907d30c9a93e97a560a148c24e3146249ea9a4a52322c2dc3ea3a0a195a5f55926e52ca68458b10712dd3508b29c4d47746413a13a4f8b295a4f519192474a3a6214d50c5689f045a5e5b8c508b4652511947c0ad25c539164dc27d1924e958899110538631324f467a464449b89ea3a4d56112b4c42dc61825d5927665450d3118d2b4be94d4bc4dd4f16b18653a3226a2764a42b52f4ac4e931226628678678aa2bc4f93b47c2b42962854517d62c4ad950a188f244a2ac62c64e8ae94d0da274655191a52f0ad4c5252a41355d4a1a764448e82c92b30c929661794f424d7313e1dc25e6299113e29a9e9274ac18abc8fa18a56833d3547cbd4850f))
(k 10 28 0x25abf8bd42c54c26ecf8999370ac88951c2b56525a52c872522657f0bb2ce4781fcad1674dd6f1471335bd4904c8af165252a985855d5c42b5494dc55b1e05695e0895c58f4dc4756f30e292948ab55d0b282638a38bd13218c478a72822bc55a9e57c4f88e92b15625226e2bab696127a27aa0aae16e4a4a154c57c9e97a1894dd6543c15a63853c2ac3095a15664a16494b71190ce4f49296718e524a713e4aca0a4e33a6f85ea3e12b0970bb2c64192b484bfa5e55c5b8a709192137d3719e49c4eca89452e621c5389a8398a293d4dcc30da0af4d4a72569092901345790617cc309d1454d4a72a42c69a8ee24205395e908ab13d55c95a6a26e5ba9e8794912f14f23626a53c4dccf4bc4bd2314e958b74242a48581629aa124bc918919294cd3719e256a785d9be49cc705497327a48d0f1734bc5d2bca694728228e505810af4a50f12655c9693b2469b86493717352c9092d2764bd4f28626c638548770694a425251828d2922ea5855c51a4628a52c59d5745caf43c60d3b18e25214a9d89d15a0a924c7713b2ec518c310f2bc152ab8549511c48799e15e4083894210215e5f42bd4d1424ec5195234d8f0af45d2f0919952e254a7a4b490a565252517a15a12e25629e23cb98a2aae16ec3a6a9b95b15710253812e21ca192b60cb393d1dc90a4a0ad2e62ae5497914b4a5171264f4174a78a683ea7a21d3514659d1913d26a32494892a6e908928aba9e9595e2f50f0b10ad42d091be5982ecbf8ad4640be9069ea6a2b45f5172da5745ea1e18633ca98ad1529584bd0b564a488ca1250408bb06518c7296525254a5310a49464bcac8bf81dc9310626c2445695e1065744995230a4acb10771065598e0ee979465d86d58c41852ace5ccc18648a534c2ac978258a49225499e106588870a929c0c90451e4a310e3b851b2208528cd30790c4b58b12bc2c44bcd331c29c63a668ba121924bc81028d4914931c64a120ad45c639520a4a12228ac96d19e5f4a94ac292548568bb1094acc70548af45caf89315633ca327aae845c324a315d4bd090c727a5252b1622c828cba8ac8cf2a4978c70a92c50918c14e1a633d1718e84847a9619124a63a5e3688c902918a480f22b8871565192f1221671e425613aac8f29189193752c45ca909122e13a95a5e05d20c872bc1524dd2f31c28e564a0a9208328c4d8a90a31361352b45c4383b83c9069799e2e245c9582b523524b10bb29d0927a5e82c44b4b893b282a78589120971762a464b222945194b11e276524af14e43a122922e96612f154cc8af4849a82daa788709329c5045199e1523c85e8690f2c48894d42acb30fa14e1f52b09b8a72a5210cf4649d92543d1f12f09b0b884896e4ac4391f4244c4a294161456a5e51c5380a653caf16e949412628793d2f42565cc4ad090aea125e54112f5649393d2f42f4df48c14e16e8782629792928e5ba125e88f1b40af47d2352422c14716e9195e14f4a4bd43ca491f484484564bd1a6232538b729240828287897a5653caf15623c29c12f55caf27a28c69a5628a9b8ab48c51c91a425244948788747c939520bd1574650f0654849392b25a524b30a517548c2ac23e55c20d71514998b8a9e2b24885ea5650d2f1712b2574b68bd51c4bc9b8b70911574acaf0a916229e9b97a2da96a5207d15a1225eb0a252a994750451c5ad1f5250931c05b9472bd5d14f5244bc872f49386f0bd29c47819293947524b309695a0ba48caf0ad51c5d8bf89e8ad5c42f4bb14d2cea3a5e1164cd2731c5d4a796b10e50cbf96f11e29e2f4b70592bd211210bd524b48891922ae639be85a2662911)))))
(br 111
(br 137
(br 104
(br 140
(k 10 22 0x2720aba769c96329e4cc93ae213b2cc0ee9da7221c5d85396e53c51ace276a485b93b5dc4fca797b0d74dca484593e56c0bea7e6b95b4c49e9494ec99abe4844e4cf2562da09955c2ed3b4ac5185193214640a5627c6e8c91760de4fc830a79912ae13e5da564298507d2ae18958d3f5ec4fc4ac5395b2cc4ecbb0835cc55c6b22d450c4a8a499430b1a8aa0850415ea0acac097d32a1a45c9692be908a793f13956c5057b4f52301f52b1161734fc930d22e457895b3624e31c5bb1607d22c2bcaf853a6e9592128c2ae95927286ada4605ca724dca1a46b582f4908af48c2bc9095713a3d88713e24cb39712925d97705b53f13e2dcbd92b0a7966aba4659c15e91a6e2465da7639aa085d99e26d4d09c84b21e66c26d830c6136b58cd89ba9a9d89c8a318358c87916408594ba96d20428d4d1390555046b16b1873364d95e14d4dca0916e582ea2aa8257cb496509f0c50bb1f46f53573058caf6043e8b92d25b455d4d17a2ae654a6a7610271487aca5985e8af2ae58c6b9394c432a0af11c63c830a12e6ca8bf53d3915b5a4ba85785ad7356c5cc26c57ab6508c3a76302b4a7a2625e81f53955c59cad9952dab289d99d262af8be9630aa508bd2e610e104af19d59c4f42a85a0aab28d76045ac2aabe13d58cbaa6224eab8c78f2a0856d8f1575b45b59b27606bada498cf07d2da3797d5cc5fa9ab882ecb895b32a9c855c2f2ab9261a4429695c45e96558c4e53304ea1e2cec39752e69d93715b5ecaf94304d9373422ed5716a5ecaf93d4c585055ca68b64984ec9322c5c8b99921264f824ca117a2d4d709320c0b922c16d3b4e4b189d9ae598126abaf6272ad85cd392ae9d8a09393249b4fc56cb28b914f65428c5cc4ec8131e3225b8fa146146378d21572dc9b05d8a3204870a70de1665898b2e54d0cda765ccab8b7050a76afa6295a5e2760b103cace5dc7d4bc4ed375349089d94d2869c857a8a25ea084fc99524db)
(br 156
(k 9 23 0x5ea3a63cc189897e23a648628a323e23eab8958b1264c526d410a326e4596d27a4c4a108b2825989b89bae65f860d370965d8ab819581504b50b306518ab888327e2d4988bf24d2f0b70af4bc2fc605413123241d53124c2fcbd13127a508bc850b6a9aaa60bb2d69b99e18159c9795b28a55d3b04985cc931872e69d8a13240f235835ada314508b52bc22c7d17d4c4324bf4bca0ad209315e979b632a2865c8931428582ec6f5571464d5452ee2169f8930a987a0932bc5b8ca96612642c2755c298aba8a1225c84583a8419324ed575fc12249aee2a64acbb2de2f217ab08cf2765b44ed4116150d3f61c634589212c20c2b689330aad8a685b87513e2652b1762e45e8be8c19652b6b693527a5e4c295e0fa498458bb0555e55316d27a5e442c5992b55ca9a7e97831d5b2d628ab093d15b0815854315b534aba3e9186784e87754c9d85d85b97a2a69da6a13a16616a4e97a1162d8518872852f16105d8eea9828ca14ac33a461570ee21c9d16e1462848b1e42a65c53b12f2f421c4e94223a59854c8b48c4bc670bd0a34ec5c8a793b30a5b4b0a3a48c796644ecdb43c56c4589a8d62b65045f5310af4bc9b0af057b0e1dc638b643c999234ec13622c7d0b8ada359a909d60426cb909b0a424c4583695e13250a8a2762845c8aa276276be89da1e4dd312ccdd)
(k 10 30 0x21e0c55cc50c24d6916926cc921e97887a66171324c4a7a57409910ac0992136588913120f25fa6a1793251d05d96b1468f9732d24cc95866cc38934ecb99a11064ad1d26ace8c515f35ca994518e5acb397329e49c9e87b10606f42d2b050a56b4851a3e4cc14324c50d6357c8591f4d414559d3529a5cc9d95727a26a9593314530e24c9da3a47cbb12b26a4d99209309328a54cc92d658d3525617724d1d0ae27c3785dcbd0a2a6a22d3b2561ab4ec35d774744d4a2895a765b5650bb23aa983fa9a5b8a281fd3558c6b92b13a4fd5f08eb0e67a6e13d17eaf9332ae17e4f4b4a6e6da9211d04acb54749a89b11d0f25f8a112b1a45c96e1724f8db5241e4cf093abe8590f5846e9230a70a982846b90f2e22745d8db6552f26613e5e8aabc9350878918aa36c9aa7a6a431e08210e87a6ac08db02ecaf155235e46e9320f21830bb49c9a93b2b64cd672e254c55c50a7a27a5186e85a2ce5944d4af0d628579057a5e49b0264969021c991676442c961134c4848d693143144bc5793b264b0b3213e6e814621d2f246ce9892d21694bc998c0a6abc8dd325451351320c916e9a8aa0b49da9206d1bc91887a6a049aae61cba93f06b58d2f2a606a4f5351e42842ecb70b8aee0af2ec8514d26cbd813eb38ee1630d4a31671b5791814f49f86d44090e265354bc5e55315348c27a59d2f31a4cd3b324179176b3a5e48cae93d2a64482d64d8bb21e979530354d5b905f8b724655c5e8f2b089a85daa62dc998cf276a485f9b613d54c24d3f26a2f4a485eace35c9db121926e92217a5842ec498598af08b0f65e85a93636c793021b60f2498af2463baf216a9d84dc9f8db1aeda8911871942d59d10631a9a8c513a16e36cbf5241ac14c57d9d2bcab86459d4ec4ed491351b648c514a4a760af624c561cc909109328a5244ed8732448cbf0c52ae879328ea8227e09b8d71724ad7d2fd2f2d6146a482e52f2d40519729797a47d0f0890892fc24cc482dabb96b13e54c40a6ea496a312be85f9721264c8a1a1e8e8af9375a42440d25789d2d44c8b921e9d85a84fd5d2f25c4d29755242928e97e43c59d2f12f5a42ae26d2f15e54c6793b17b24c9950406927e9b96a2f426e5a9722be2dcbf13a1692fc4989f2764c85f94915e13a5aa829a85ec4f8a09364c897aa6132498878d209b504579990724bcb714109943c1ae34a929d84f83a89f12643c9914125e5baf22ce2766b92b2a62ba4ac8f953276be912508a482649318f2245c8b726a5f86bad2858ce858ae21a455d0f375311370b589f1e5792565a45c8a116b33c1994749f96a634bfa762ec24457cb494114153ca199d13e9a95715b53427657d87524a9850a7a648b48474a0b3647c4587f3164acad8bb54cbf09e9692fa4d4c90bf2ba8ea162be23a9b9b62c214cc38af0ab9063493b04c9660a11a43c99d28d2b0b31324982e42e47915ece93e17213267caf2ec091534a0855284a196930a0d22e454cafb169e8a698a64a4637521)))
(br 100
(k 9 26 0x14e0a122c5d98104854d14d1ac8b162614c49452f24dc6189f29e55c85a424acd09895a429a909351dcaca7a5c89098e0da44871102504b6810261c8595b4845093511224215f2b290a1653457d3530227c8b1672162164844ac909454ed910af9454d4d098910e5a4a6b025d97250442cc752414290871050d2110a0814844796225655d3f48c22c409421424fd672e448cc72928c8b488c84e4b110a4ed2b48cac91d08150413b5c52b52417761d390af14e264214298698b761c6182995e45a920ce159157205852e249d69040ab2afa16116368299372be4f827cb9ab22b2ab93748ca6829c5c8b753422c9dab28c855d7523e214d483185315e55d95082614284b92925c414cada9a122a09814f52111913d30a4652b1795052f3142c42742bca723a1695b4b985f8ca528302c895e5256705294e418b2162234a491d1ac1dc8903588b2bc4485790e9d8276464a093d26a274af29c6191e0af0d69784bd6931255cc0959292b385393d5042c45fa3a14e2bc8f62c31c24c478bc95e5f86b2764d89a81a8578ca9b89aabe4649ea8613b12626ca510a2925f8499620a512b2753b29cc536c09f2768c9394fcb39ae040a329f89995b504dd)
(k 10 23 0x4dc25e5faa62d2069ad2978992ae628bf2a69584dc5650f1a69797a1a62f50b1592ba5a84e49f9666e82cc285692fa3745a9321a45ea6a044a1ebe8bf16a5a4a98879572ba9e93f173514a9818aae458be97e2d52b10f5644ec9e93e2a69b82856321e2b613d4ed0f1762c643c33c109a62846513621e4ec9f2cc5cc3b97a15b4ec8785ea8a54ca4a5617a2845a92204197a9797e9a850c2dd4917e27c34c8357c2cc9aa6e13f4dcb513b43c5ea3a27e13b29295abe2d49aa1621e6e8285372ae4ec04594e2c561142315232625e9490b725e256276b494926e4584dc5b88911a2846297a918b99234d4d316a26e2f45093b27c4ac51845a6a0ee5d89d92326acc85e93134d0f13b3742b206634c459672056121e10250840a5e4eca4840a3a16134c9e8a12c443ca493f4c413b56c7715e1fcdd2cd392e4224314bd050a6a4746e966a08ab8b7057d8555c2bc6654129c614b72ca5f82dd0f2824684e5854dc1763b90209315e4c4132989390f221573059537265492fd3505b92b27a2642d9372cd3b04f4992bc9c9490691e41764ac628b30b12ee3153157c5dd0f0b30c51663ea6e0af2cd3513726d3b34c2929b84895e0a6902625374ec4196725e26eaba3a6d82142c8892fca491d14113736c50824cbf18a36c4e53b23a8785f8ca20c16c6d84c97620c6189b1665aa6248c6b8dd31c9f8d3264ab93b1665a40e28e9352160b25f962272b08698fa0b14ecab8f216234d3d0499324182bc992762dc34cb32d255c4091a17e4f45996a1774ed490b348c0bd2463c826ca7ad227c5e91f34c989622d24c883322194c528219d0bd4e45943c97d14a5349e9661a5231790994e4ab8bd08b2f21a6b888142cc5139504246b4a762be9885c44d8930fe5849f2729a85fa925083f853a3a20c9c88d17633c26429c2f42f46329a8e85ea722c467ac226e2f4ac93f0bd4d46542bd8308d2f53908b17a18a95abe33c33c3f93ebc85342dc9ba56459a126a2cd3d0af14f0ca1ac3b8b122c9e8b52765da46040abe4ed0b29e19c4ed6715f21c2bd3713b1dc48ca48b490259c9ba7229e9a91f08593d4ec1a54915e48cbb0a12722ecb305ba565e89f83f8bb8811dc1cc408d21162d44db0e4fd4918716a5782697a8e9a62162f45d83b92b272918ab8bd19d2ec3fa3a5f972375210dd1420bd0bf0c52f52f4e46e8b915717a25ecd86e898a729d8a713b14d26cb913b1ec9f4fc27663813b154932ae1a53f28a5e96b35c1764c813eaba5e2f41a661d390ad957374b12be2253b0b6a9a30c5794148c25e48d5717ab189187b20c6ba7e0de12355c4f8534be96d4e4a2a762aeb184c53b35d3f16303535c9c97a5085ed232765c9660b31bc2bc2ca5cc81284af9570636145eac22c25f8991573142725eb6226e55d910d897a1f4b289fa720b32e43eaae18a2ecaf2c465455c30cad9570b317aa6ae2508891721c4c88b289c8deaae3e9730b96d4ce8a69951726286654d2e2199534b8966b489cada17a5f962041b0a284284b12eaab8b94c52f18317155c9f85b89c972ad81a698ae262859abe48cb2848c5e96220448ca718a18ab8a9a0c8a6e55cb118aa2a7695807d0af17ec0aae9c85e89b9574e433cc30ce5c85394d2c217232a3a8598d6508214b932a62a561a613934c672fe28c5789313908b2e49f0aba9a5cda90b2172348750dd564b10959392b65a4b094117e594a109d8b2a725988d18a3e9812b23758d08508d10a5789316a2f429cd3137057afe4e55718e29c628d3264bb48cb8a4226e26e2f56b52422c3c8b386296e0af4dc4d8b734c4482cc9918a53859a1e13232a761264189d8af23430cbf36d19)))
(br 110
(k 7 16 0xb904c4b127c9b10623cd31a20b928c5892313134456420d5b1394dc5cd8b1412729189c8919a2a189991143d3d0b8ae659cad891a1e50c9ba7635c3ca625ca1e53ca089929250c2222c93522e264591624ec9a97225c1dc8b9069c89e8ea1312768893e6996627229e35d1130c08796228e2449325e53851d732864d9a28589e91712331c858a4943344c9081034c9c9669d9492860c950cc32b69f84c98e34519)
(br 113
(k 8 19 0x83242ac97217661861a560409764f42e8934ec5b8cf2ee93a3225e4f49129e17a119274891224f40b3535630932d69d92f28426e5b85256b2f45352f344d727224212f2ccbf89092f50c5058d29e47cbb142344585390418b314e5ec5b88b0539725d8a508b1766193f23ebf828488a8a2648fa721722fd274f451447cc295f242a79752ca29e9485fa6abc97228a618358af15717a6185097e294a88891a24d4a2ac21424bd6d19f46427c9fa760b328a2fcbc9612a69b93f1862dc2451f4f52b48c11157c9580faafa7aa794312612b57c9ea925f82fc949270592944ad11102af94217231e9e9491491674f55f057906b99a613d28455d4f04856153cb695f1454bcb92b249d2312b3450b)
(br 133
(k 9 20 0x322292a785ca2223a2ac8714f292b1890a4e0852e4a789d95f162349110a320c53a8616457c8f14347455d792bc4bc3485b9724d85751d0b15a497ae617315f6754926a9399217615e1495b459cb94ec4899217e484a4a3a15d57c9a94d2429396a16e2ec4fc8b0b92ca30e5389092f55d510bc8c9132908579621565fa3a2424bd112729184454f2a222249cb6835a5e9da1e0b91442443d05c97a2644881e82e4a70fa52488ad2af97e27629215e5c9112fc5f5b919415e15ebe9112925f887849949264408890af2e4888cad28288498ca15eb4843ace2fa8790621e24c15e172519492fd9f0bb59c558b1059484b5136988a48b49562d42449b0b52bc2144d8af24cd7344058a9e4ed5f32424c2484e48b2a29085a91249c8789925244458a621924c5691a61469185181eca353c48c9112758c4d85f46babe43c6184c8be15e53868a924a4388d34c4bf1725081c8348a78912764e50f14724e142194578488bf21d312762da524c957c264a48b12424ac3c9911928e8349361422442848935cd108ea424e5231a66282e4286276c59612e449d6d2c62850f1492fc14e49cb19925789b13b1720af0a72855f1322225c8512fd310c593554450963272524b881cd0f16a2e49d9434c4a6ad21126b9a248d3d)
(br 135
(k 8 22 0x59c23abc8c318a5b49e97e18a59a222769880ab4ec22c589572044e46d13b284116b5a5225e30c2c53b29e2d6a297a2765f45595f2d625e6194f5341622ae988a30b334c61a5e2848f8bd2dcb90c32fc93a568c81514ecb297117e9580589025caa25c53b2b297a3245cc915113b05581bc5e94633c7714554c59972a8a4623a9984749da660b32a65ecb948c43a221454cd27022c27a5891f57c5597526e5192f0af962264b354429d6d4ecb080894f49a9562cd3b03c83c89eabac89a92fa4e53b2c4b0a220918c92da215511162d53b2ec27a649612fa2a2b48bd514939729594104444453b0b51629a97214248a5651ca091d1411162224ac9d12b50ca88265752d216a97a765da620588b34ecb9464d100518f29588112e9d84e96626e499313144bc9a906214a5062891444c30812242cc30d3b23c4d4618850a5564888ad8c32569897e344db11f2221269b8a1252324d7)
(k 10 26 0x1362ac08d2bd3908d2bd452da4c84c8f217c4ec730fa0f25883ca3a0fe449a6294618d707d4849496632426ea29331672b627a4c84e9865cc0c91225a4c358c589374acaf0b116929255ca09928e8d70fa5f83b83b8a4a3a514264c334c14a2b61a45b9369da6e132428bf2be12b325571ae4a42fc95937252225112464f4c51422e45240e6648a292e2ccaf05d8a34dc26e2bc4b9462ac50c632662ec398873241369b83595625d1d0518bb4dc2d91d2cd3b09e95b514bf04c8e22e42725791e2fc4185797618b142514c19532869d8399b658c9b0b2a8a28a1925d8ab26c12e5c8af2c62fc654a116a5984785918a284690579660a34ec9b0812ec4ecdb1f42925d89d9b6488b98bb2ca584a4859a22b68a69454753705caa254c999430bd2925d8a8966afa5613d214b698b13958c5e42725fb0616211e5d8b36444dc60c23d9109d5e55128c2de27651aa20f2598bb2f20bb166a89729e95e17e176a884e8b928c9102fd391514f4af122b08b1a229185189b35cd11111761665c9430a10a113b4dc8e959166628588c54c451c958bb13117a8e9351022768b83ca922562562f49da2e5245fa725c9a631c2761113148bae66995948409084ec90ae66998a30c7745c484a490264829a9c931474ad82e40e28b8b296729245c2e95e126978518b125e5c99208f2e4539569d85797e14559c28d3b2ea8e88e8b50994d43792f17e989766880ee30c5593f23a5f8589660eebc92f2e43153d18e2c632227e9c97e2c430a15617e122518ab5159123a6486913726409aad8a38c896256c5f14e0bb4dcbf4e42fd4f2bc4744741920bb12625c91474a70fa4dcadaf2192c29395452f09d92b1264fc9c99253d3d0624624c94ec9caa253c23aa693b01e9620b11f51d28a10a2acc90c92ec2ac978caa884ecb294d27a648656042c45e8cf53d9104ec970ca604a78a8a3a21457b2258c5d8b52cc0faa293f0ab0fa1e422e4dc5a97625e5397ea8851b062a29e89ea9e0991ac51966bc97228a0b123a9c88e8a2a725cb224f4a7ac2688a88c52ba4e43145593b2841391dd3b0bf17a4f464a8a5745146d45c0ca5c966204294c70c90315146442ba9d8a38f29e94f1665c8595454e42e4156bca5e1121121e4b9644b0939474d144422262ab29182ad91053cb728e5f851b065b52b2ea28e9e95902c52b2e4ba93d2b29d82e52b0bf2ec7d13901624ba8a2845796316d29c535751753061e53b2e45d4b74acb31590bf2f4c318e17a18a0cc962319311560672dd3b1b52f4b32e4264599860774c45c97e1660b10b116e59a5651cac8c912b26210e9d9761065e9720ab8b72ed594cc13b6544ed4d20434c204c3564598599871a69c829c5ca5656caca6262a420de05b4ecbb2ae51c2e4439631265594312b53c53c9ea66176919a20d12ec558c317e63a5e8c8525170689312442d415668922a48c50a117a618508f217aac8524c73242f45da329d8274ad9425c488871102564449666ba3e0524d10889212e2264d118a9d97630d1f1b60af8db2e6a497e48498a5608f9112ecd128630cb48d705cc50a928b88b98a4849ba566494123248d27))))))
(br 99
(k 0 0 0x0)
(br 110
(k 0 0 0x0)
(br 135
(k 0 0 0x0)
(br 113
(br 105
(br 139
(k 10 21 0x2226293e27d63574a6969176445251029089c9460fa4385acc525c27ca094209cace4393f2ea49467a9213e06e928b529228cc90cb2fe9185e9730ba2ec484a8a46176408ae8bb44452487192152284974f44849e8c911228cb6967087524a70bb0b3494524494bf0892ec9688516a4f84f82e28893e9b92326615127c4dae66284f4ae8a9a7e929752ce2fc8d8810bf524a70888a88fe6284d94f17eb384f8fa214971490c91fc1f49f2662d4a109f04f98a13e5187d444445250c5304314888e21111c44acc501f479444be9412564497e24a2a69d8a0996282b0a5e095a5e574ceac22ba629421821926e4234c54442fe4ec4593e276b88a4a56222608c92845742fc5093e2ec458c515265a7aa2810636e4f860a8a5852516e9792b2ea59c1125189d942a4888863450a765249293e6284ac46a92494b686f25a584bf14953d6329428c0b213225c5397619c3a96626c1112ec90ad25cd430a194e48429497325252ce1361368892b0d22be145444bf2e6438bd19e628978294a28b72fc518cf4ac4fc9b13d1d4a105094a4f47d49c4842852f12f33c4456116e25ea78a2a9259c5f84f4afa862229093f25a25a4452f12729e35854888a5e4852506d14a2d44089e94e2869292d055444bf2ec0a74bc6790621cb394914610e9e8ce24217e2153d0d619e19e8894f0de1aca49671022fd630494b68da214a70a753429d3d50c7505bd3d49c9d89da5e28a5b82dc5a56728a438b553c13ccf14506d544888a108b2d425cc11454bcbf12713d514a34ac06f21c6d09e1429e8b527e25a4f4468958a330a12d276a88a31454453d2140feb38da4b86451112d13450a5e0cb4949ea421562221b4a08ab1023584394e10a509211465b9925c8968a312d2fc2fcb50968bf4ac59c3694d50c4aca78a18cb5b4c92e42a2958fa2225cca08a19962824ad49043ace146468528438598fab393e09f444a48a52fc2d6b18c95753731509)
(br 147
(k 9 20 0x27e2764951b2861191bc5991311e50c62a461323d88c96e2ce0b92bc16a5f94e2dc62a4649411929257ace29d1366c59c2cc6288948c16a5b92323c4649711329c5f88c92546c2325ea424458d0aca4a13f2dd132ee3142bc9f91b24a979535c431e19e5b88144c3142ad13102898966789714e0cf2acaf63c96ab227e4982c8a793333c96a6a0408b744ca196733c494ba97f16e0a133d1b286ac8a516f24c9ab362ea0c50bf2851312661ca48af534848b0a6abb8b4987444a993b1090b924a24a2f45a8b2c48518aa1021e823c591ac1465c8a29822846287e146258478aca4a0f4849871491111d55f0754b45a4424a325a2597e30e172408b524a284530a110e4b8848af82c91e9294f33c62453d252dc484898c39421423e8891774f4b38398810af4dcc519d0b4ac2765385b94d15f21c88943524097ae68994e9e829d132e416eaf92325e8d8c511b49414e9192e1212e4928494a744c4950918a859922c215e62895a921724ad3d12527a3386782bcb292117a2852b05099e5b9561ecc189a95f0a15945e8c92965cd0b1334bd1312b0b50c494e5c95d21217f1465390e4950b1362163583584f47d42cb395e1924b9431663a82acaf16e5d80ce5fc50ad224a5192116a50d2b2fd63)
(k 10 24 0x2bd2b48c272bf82ad234acb8a8a21c51453ca5a36528928b397284857a160b94249089ea4664963036a9a03f83ead648c4095f2562f49f10e508578d6b089583eaca18f4ac60afa58c4695d3021425e9061422bc8489a9191f56d05296a142539095241429583e91927c8905349193e504cb12b20ca485094e9e83e8a094d704d79494e4284c9027853ca12bd2b04f3243f97289856d2311124a5c4a488106d18a4951b2be9d8929195c49c9771492e24f4b093953ca50b708114229ace95f5fc628a527227643a264f9530a522685857ca7942494498a798a54caf0514af48cb88932a64ec7502768d8c5294bb93927c276afa122bc5b95310942c831722262d2b88c124254ca287d15e64ca290942c4b89f2a6338930af1130ce07e57afe9181135fd7912e9190b2ce5c848c9f2941f427cbbb261581323ea46246ce8bca1625c1544b942172b39961452762ee89889ade8585cabe54ca31131420fa19d232ce2125996e46d2b0b758c29e0a316e5c8a6a8a53d2b2ba8582e4578538fa23cb89390773150b0b92dc831762764f84ad450a112e53ccb9b72e4528498cb0cb2865d94e2ee9b8b70bf8c64f93948c57c0fa4f9394dcc5851a7619619657d3748c1725085193713948c7d5dc20c15427c7d1725096e0e62dc8f123315134fcbf053840a564e50b13e2ec48c4ec43a565c86713712b29e5c85ca768d8dc85b49eae64aca11396041f45092b6744fc4f8169391f53b09d0a34dcbd12b23c28c0fe4394262a2617632c2ecc788c87d32c03e942ae9961ad3d04f9421425e94160467435a4a8984fd0b1b54ac91972216272899020cb44c44c539114ac9c8bb46cb71362564f42ec5451b16a15148c46c48c6d2e52b26614e92971272a78af82a295a6ecf86b2722ec8d853a4a12b46cb95148c829ca795d5144acc514f2de9285852b4f48c84391116e204b909594e2d46291930e2dc92ab214205553cad95f2b295906858a7827ac7b0e69c4f1735145653f272315630c384458714f14e409b71115dc535374ad0b031ea8a6e8c93e59c5d9394ec2ec2c29596307d27c8ca6e0c527c5c93f272d388f05397658c62863256c38036b19062e45045c83798a5d89fa564e42f41acc55c56702947d172418cb11923cb704d89d8872324f57f13b2369b93e16a2ce4ca560b72664f87513225641ae20874ac21d0b29c2dc7047d1c14f539285132bd2f11924a060a96a285c89faeeac92f2229588cae225e4d82cd371373141e44c93629d3b14917d171222b6a568482129b8a129a6292b28626ea4a7226e2be4fd7b0d64945acc795f52ca784791b06284d8c52f457ad617f3142ad6116d46d3508d95e2fc5a9029b88d9250508bf1524253710e564b3896b885fc8da6e2ac9d96717d5c53f13b29c9f0a115e58c1d8b719c59c1060fe50a6e142438a70812e22fc53a762f49f4bc1454bca7ace5b4c58a68a117a4fcc514d26e4d5490b9a669e89fa4a9c814e315772762bd4f0a323614ebbabe2ee3b85093f0d624a53d4b11e5b82854b2d2b38b389daee8c82c2b595e5c460840a7e2ac4fc4b0b74a45ac58565179524628c14d4534bd03bade9da6e16e2be4649ba7697a5689804e89a9e2ce2ce2f5134bc9d92514f2a6534a882e54f5ec2dd6314f57c5e95927a31253c92a8a4449689ba7617524229a2e49ba26132b0af25aca7a7e33a29e9d8a7a2697a5629e25a3144c99530e584af0e62563147d11125a61d3d24a9c849459d6d16d314ce89bafa29296a564e50942ccf)))
(br 96
(br 103
(k 10 22 0x9f841a3e4dc47c97a4e14253847c88a4e4eca2a9213b4b4a28bf2924dd170939812d653ca293b4dcb793f26645ca084450b23e2dd2d4945649787d2960b25fa361862dc8d83e97e2ac9289284b15d2dd4144c3064f449d1325e29644c96a365091f12d1162fd255b41ac3e862d272161270650c689a6e5b85e8de2ba2e80e80ea6e5b4858b752427a9b8b729c26e93893a7a9694229e44c9293322e41824c44cb71f4328574932742d63e8de17b1952d2ac4bc9283ca9e5241ad1f2d4d112108d2d45183225ec3f9424fd370e60b74dc4696a8989e8c51424b85c8a34b447c9a95f1a24bd3311626e16e4b4929468b89f89fa5a8589e85ca3e44cbf10905a8fe2be5785a8e6898a7a7a2f699a8226e2fc2fc968a707147c29d1b14126e52c8d87d44c29c3888a45c4bc9391722c26c2bcb71dca111f27e4593d13d4dc2c89fa5a1161a83eb3abc816a9227a2347727a2148991f16a2782d08a0fa2c80c48d1dc6512907d44c8bb0a0fa2044f45902d4b41d07d1135f411a47ca4af2c694d10b4b425c5788b4f43d2e424e4dc8f9132842964bd1b07716a4fd1f2e56d05b87124e50cbf0ee0ee42c2165f96e1e89d0b22f44a44bc5fa7e44c8d0b28b25584683f8b71f411a3e90217222c3512d1045e859069194b54944bc49c1425a96e2369ba261428b89693d42c26e50a3e0b75048f8949252864bd4b27a2868588fa5a16e8b88b2ac0fa4b51f10e45c973449158c29e8992f21622653c61847caf23630c46cc528484a6e09ea169b82bcab47d5f08fa6e27a8b91b25c47cb508da262449e97e142099a3645c1e9429b84e96a26e5e8bf52426e2fc8f9171f525030ca12f4142899372a250c2851b5f4a6a8227a47c5192f30246cac89ea9e9689b85ac2acb7284be93544c45825250a6e858244a14b48b8518b6a5a44d1b0c0a262128f89791342c9d88fa5a5a83e89b92f28a0d6a791724a50d7d07d63416e8997a4b5411251464f44392e68a724642e49f93b24e4941a2b68b914d16d1722dd1b2fc22c2bc234b92d58d52c494bd27a17ebe893a160ce2bcb381425796a9393b25e89823456493a9a0a3234a6a262264e89aa7aa590b2ac8b82dc9a8b928425e5091a164ce8c50c509e95e46c2d56718ac785c89a95e5089e97a4ed13093a7e1468997e3060eaa592e061a7a2fc688fa226b3822c7d2e464cab92711628ca108b0812bcc50af16a2262d4a30f2186508bf1650b0a345d37030ca584d33a23eb6942a493b21259c08e21c47883276212859a2564a30912fc14247c9b9864cc8b850a769e8939572b246c5791749449c29ebc90e2fcb393322e1a221c424bf47cb94b4564484359861a29388d90e4bc1426195f17a4fc8d8ce8fa2d65240fa20c4089911a5ab1e5789fa7615e97a26090986ac861a768f852c5fa3621c90933099ab25b461896a4e8f82d4af44cb94652b)
(br 95
(k 10 21 0x1b618a524b093d45c8327a5c4648591b62c68ba7e2c68592325a4ac8c93513942c8ba7e31a4d4bb90b4dd3b09d8fe978488b51921923f89727a8f88d89b8c509147c9e869c931564bd3f13f2369190b4ec1b64bd1b23eb1a9612e46c25647ccb92e2ce438a72ae9dab213b22e2c842d251941641644992558c4f539314a313f11131495814d1f055d3d2baa092d45c8c83293229d3b0875640c52048da7647d2f2ec0974945da762160fe4098a12e5085914946d4f0872722ac5d8438db46c464b513f42c4e45a93224a2165aa5612b4fc4fd1b24a5385392b2722728fa4624a246468c514254448d1927a4d497aae1251428f8ab12f23627a1429ca6e85811a92a569184188f9760fe8d81ba5642cc553c4ac9f94f15704698a2841bc9e8fa9fa4624a48c9e92b10b3152f1392c62ec958db0c54bd1b514af12505b84b51b0dc4b50b11f4fc47c8d0a145d631170ee9492211f08d2d423e978e65149493f11b27ea789693f42d6324629e8b90628646c2b24ed3f1590a727a9fabe2869683e93b4dd7917947c5f44fc8d25a2dc2dd1f0af42c2dd1b53c0d6bc8aba5e92851894a368ba5603d2442a89905187a528a7896a2e47c4d08b22e14c4c91a5d9722be23e9182cd231762ac710a18e29589f96e13b47d1b12308fac62ec8d2e42be928b3046a4a91a6e0ca2e44fd2b42c2342ec4d45c0f4268bb1644fc24a9191127642d2b12558c4dd3909fa4ab089293947c8b8fa2be23e2464685193a0e29297619c175370fa0772222bd372865248f96d17d50539025c8d4fc8d8bea2e11a8fa5662a121461fc2848d02ba3257c5081564e87d46405c8d15f4247755c5cc9da6a1564ec4e53515e23628c9329c4f43e8a142c29646c478ee24cb707711612628c28d571642ba459422c63f810e959711f41d4a12bc4ec6da362369ca6e1725048c83e96a27a1742dcb093508daae2c8ee5cc1f41723eb726042e852a4a0c69e95ebc8bc82565398711e5793b12b55c592da2dc9311927a15f2321577552b1f49296d1454f57970416416429c935e43388716e4d4268ab91ed789d89cae646c8c89e9924aca14bc2ae9c8438418672bc8d93b4dc106578a30ce25650a5e2ecc50ab83b9565d93707f1764885da6a11b58cb712f13d48d391253251f44c01dc2ea7a508558771941bc8d14922c2344f4a10b2c283b8538a795d22ca15b57114d077494a58fa2e49109b942504a596725a50c2d51f5241425b48d2e43e855ca123e42d3d08107d1dcafa4a11a5b44853d11f4946d95e48ac646424aaf94327a2bcb98495174b4a59190a1a121b6a593d2ee4d53b1252964b5110c544c2ac2ac9909d1568483b8de8f97614244c9d91113f5341428597b13a2d442d0957c5957d16d29aa58a5a7a222544a193d29252c9db0e1b68d82350947c42c42d2514f47d2d12d073284bd8b51460c65b89690225abe91128a8b89294d25a4ec8fa329582e4bb0bb172578c50af0bb464c58c50774ed9b0c5444968931421f52309e83789108745d9f08719c1164f49114a9b83f89a508a088111647d190329222941dc4d1b62cc4ea4a17310e154529424948fa2611f1c50932527)
(br 91
(k 10 21 0x515210910ab1b61ac15666c830418d6b5850922b18c52bc15eab94929e31499a7229248c20d630919061a24893f2ac3147b1fd1312125c17c3389712129e15355c9982e91926a23491af20face86897a525130ab15748c5183d31444c6194257a5607f44ca285094650c5989e850a7e489670102ab95e8986f2ce30ca7a565bc44ca28579221224ba96858508514af1092453917230ca786053944c2be8996758c0be418c329e2ee2844884f2968988990912e9aa5612e6da3606f2848d9253240e6b19231562969582e446cb54dc9692313d2ec46d33192a782ed2326e4aca08b6848a9e48d1b1390579a22f51b2165a8c951460442c274aeaae19455cae8f2235232c60812baaba6e176c791b26617655c236126359062ec55ac614d55d2b464232418bd2722444d8651372ae2aeb68a6b021365e95d34447895a4a5a8c9137157302b884d58f0bd1224e581232b182bd1b4ac6494289a5e13d2da508aea9e30c848970ab29e4241dd2d23630c4b8b512d20444c5097a26e2343e94d0619722a428d091429685096a26e296a797a4181dcc317921c558bd1674cd1958c4b4a582aea6a6e16d5354b27e15e91a262265285083b88720cc30c51a2848b34e4424284a993d4b42bd23083172106918a3212af84196a025ab261a329581092ac7122621291a4a194618848a795630c899a20ca8c97613358cac9212361fc20454a261022a448a121028c9928f8a084b8968d128d0925e1e49093d025e50906424338269729b89b96a2ed4519212b5145d850a426184fc99a7a91a2e05e847d492262f4a114e226b384b87123c5047d07d11b4dc2e90b17a09b2365090b4b40caae9562d4d15c4a192211f12111f4dcab11f1534dc9796a25ea195f46d4918659ca793712e509250bd2aca19175041a216aa98c347ca1a5a48ac646422658cbd91b1429b933057a6e23cb52422ee53c26657a3ea5846ca10a12d42ad4b12d47ca31171172d47312d16a1f45c83192261cbe8c50b32369b88f25c2ca5345351b12c1783793729a1e89713f2b25945e97719d19053922afa5617b25cab87709123c44c3451f11f23d1912b1a2558a7077314bb01cd5d1862921941a889a7a3188d09a5b4a10a123e12e4795220425a5b4469424f4b303784d26c538269665945a92d13a9299208cabe27a8b97619c4892916a2ac5088c93d3242e52d038a325e87d48d27)
(k 10 21 0x14258c8d8ab91b44c4b8b513722614225c618ab57c8da56049a26508972fe445410ab2ec44c5593b25e8c9230590898c32744bc6514a13422c5d28446c711194b41269e89d25a92868c59d771369ea1622627aaf93b1569199212210b11648a7a10e958938494911764392b2ac25e5590607f2ac8d92f4dc5049b92b1a25a8444ab26e908938b526e0fa4d9462424ad230c309690e4bc90a4e03890e28d2713a514619214944d9093242ec4b49d8ba2e449cab28a11f1a29689685da4e9e90e28a59d370b913730c93a420914dc528598d123e604b18414b449ca1052a6ea283e9371274b4b913729a23496a12518294379461744896a0689762e46185d17d514a7a7a27a9ca4613d053c3f1222e85328648447986242539424243c8a33249745c137256508de24c928bb0932354548c515410bb464968504b926eb182ce8c8b358cb88bb1b69d89b87f28248c4686da76256256a29725a81729593724a2ed452ac0ea2453715f1bc4acb905eaae4dd232c226e9293d53c1f49e86293d09ca3655d4f5c4929630b91714f52d24610e8c848c5a85aa769b91913b246ac8534431022ad4f15958d2b42c24c27231a4617a4383e86d8a207d6451913d1413143d1672ae5752309306b48cbd2ac2ae3152312b46446491a7a10629e559372f47913712227a9c8b8a162ae59d230432464ed2b083464a10a51191561329183e90e3384c92315c284515671dc20c4892308b4ac36c9918a9b91a14e0d608d58c83136232a092312218c4d5391b657d6703447d1729589b13529c4dd7f28216d20c9a95f2164ac6dac6bc89291e2ba5096a8989b82453b1664385705912513523221c5958c5acd11521dcab13b2824645a92d5fc2ac968b689d9a24889da821d44ed1924c3149d83e94d27a0eeaf93725a55a721255b4a88a92923149693d48c24215646c55296545631391a23f8911521062a57130c46453d232124ec132478a512221c468bd1574b42343ba46276265190912424b9560d123cc32ec1e4438149464c32a6af855a1253d57047a22c393b09748c6cc931574bc212c38de16a53ca58b6a462be9d90959c14d30c1f53b14a8c88c8b55b49eaee95a3e04f49293b2ac21d1b14b30c97ae22760b53445ca362765092f5fc910978db186e18508b555c495212662ce5594158c8c86186189e94d4cc2ac9104d4851f25e36c2ac6f0ba2364697633a2cc2ca644ab16a4640a4269868f85aa7636c9ba5614a24c57ca7852cb524c6188c90e16f57d3730695850afe142141284c35c421d2f0bd11a4d4408730ba5d8db44c30e958238b2a565589712b1725a89e92b0a52222d45194228a62a6e4844bc28d3d58ca5a1604d88f242bf85fc9093b4f4968bd2cc629760972ec910234bb59c3c98b0facd8ab1422d52349caf))))
(br 93
(br 139
(k 10 20 0xa56454928a59410d7d31e2a6062b1a275492da959392864f424a2255318a4e49791b15750d454444ac5449ca2284858d0947c5443169d834a92a1893a7a484292514770a4ac646cc5a76928268b629e42821453c912e42e5452126591113a12e10e9784b94612213a47a7a25e4f4b709d27cd1133111494494a49332e42e4a492b10ace8a6a564fc56d3d524ba92f2ce9389389ea66c79810a194a49c97933139292215630ab26695aae27e266ab98612f58d1f11f1725d4b3a12af99228a1964ec8f97224e494ad09b0b949cd110924ea484bc8f877294424528911bc1729d8c328a2ea9393921225eb1a2228a5e95624e27661428d490b91969e8938de42543027d3b2445c855186514d111127a2229784d1722ae081274a31dc4ed4d13d5244bccb09117290a4a0a51729e9210c330e57c9f16e4fc84a3e6488d8928c693d0f2524c527246ca52a209154c55d430ad05b3142946cc2d10292a760aa24452a2215d1dc9e9729385689112f4f54f15132c292629572be2f6a1a3e2362e545093a92585092fd410a303458d4ed6d05c823c9b344c3a764cc9f8a88ad95a504688569575ec2fca89714ad274f45b50904d8bd859ada5c9514ecc0963212bc829a9595f08f63c5193f49c5ad792ce53d490b305c96616e4794912e2be10e4797e08f56d3d49c24e2fc8f1669d852af29288493f14d0ba9462fd0918b4bc92ac64f499a3e09d23c8f82448f324c34b4574a4855d4f2ae49c1dcb915a5849da9209a1c4c50a79724eccb18324e5ed092fd9b08884e884ada448b694527615a849725f85296d1726289b186bf82da5297d2fc61a723442f62e53b0b9276276bdafe1395ed5f13b5b42e4bf1430afa92bf8d3a5a2f5270b097f49c5ca7e24e50d4f4f42e42345dc5ec48a8aa18a296623c204c52fc4d8bd98692825c5c96711ebd866d5116a594b389fa1257cab97e2924d8c316d2aea78b747c2e49e945018a8894a5148497e3453b07961c4ecc34ad230bfa4656c5245b54550c47c41867d1f524adac61a22452b046ac624258d4330e5c89e87f17e4b49c9210bf4ac276418b91512b51f5ecd7)
(br 143
(k 10 23 0x14f21c4c91a1a22353b0478f221c9089715a6188483448c8f2244358c60b6276ac94b25cab8a7a5e44c55cc348c52c1e54105498a48c4784ea12388b8a5a18a294590790e28c84b9220d64c81a499123244d106b22621c53d2f2465c95613226a564b504d8b54ec26a0fcb50b548c1b9592e40da5c8de13d2e4d159c48c9d8bda8213664a2613b48d090acaae424b194b0c92ae918368bb9a2226b383f94d06b234b92d430c84a5a1a206892159cb92d461a322ae14b224c32122bc224688f228cab1dc24426cc91722221215dc4cd5f15744c2daaba9664899855abe8c9860c92966198725a9284cc4eb0e156a5855a5a8489d932234870379722765283b8ab2421565c98614b324a08a342427609a908a32e4618909665a8224c30c316b53cb915f1a284a5a05197217c68a7630c2e48713b19652a32057a7aa785784c9729d83ca1230d2325c9f0979722be58d6714149c0a2a48488da2e52709e18c2247715e5e4ae956a984394315e28c3395d25ebb89f07f48c122234528b9112dc82949ea7610e14a48d3b13519cb915f44d4101c46353b504b69612942bea796d2ba9aa4e1352a25b4af92b14f58cb915f49d7d043852a4e9d8ab25e1024851324662814a48d414ecb6a324c8a98af13e1cc8984ca4e24e488a62c61fc46852412e3f88757c0fe2998a2645ec8d2953b0872ee578314afaee8984c92303c98a57aae16d2ba58cbb9710a357c450a61721c44c8912ac28c368de12296a4e9284081fc485194ecbb95325e0f63183b8de48cb909f44c14a40a4e0ee27c912d4574a69712ce2226285244b93924a2ba3ba760f61983f17b18c3794d095a4e5582b49124a4e4a68ab28643abe15a23631aba94d29650c57d71524b0a820912ad2d19d0b3a963f9932f691a125f83c89694b13e48d2518109d48cad07925a6882b5532821acab146234222a79925754907f5fc26c3244b46482b553154a090e2bc016a9922a48544968c6bf9a225a2cea9ada15e325330439631465043594f52c52cc90ab4f454c2caa099152d2d1414852511b08534454d334641a2bd825d5308dabe153344c91bc29e214689891bc359561cc8c8568c5295491412969984393319210e52afe25ab6b1e1492862a66491b5041c46492b4cd7749c2965b49297726c2b559153484484912d421c5285489d464294410ba13a3585647927a1024e8ac9221dc5644893629e0c6ac93e2a4c90319122b428841a9a464b514b484919860af9672acbf85591b15acd868ae2a08a09860ab4942b5411413142ad4905aa4eaf93d1754d5530448c557c3885c4875044f4d106f122559922363252f0912be1cf4947110230c688c948d1309696a25aa5818c4096a568569560ab2b4711531222e21c440a5a445250ba94b2fa57c89aa616a2b54d34429a544a09591c4c90ad1413244f8d13142ac57c7f0af2be5ec7915f44d23424b716d2a216e2f637a824bc9d82dcad05126c2449d30c24521048cad4248109113b1fc628559462768c84088726c898488328870c6568a30912acb7344d7)
(k 10 20 0x1812942360a546d194eca793d59c0b2b392211948cb90db62c848242a292d21291a862861b65791e0de1ec1dcab0b6628494264af04695ea78b503ba865ca4615a634b697d2be2ad0925a9583b85393508d1dc448ad16467447a3227662a262ee2328d88712b24a4f54f12b24a21c9e848c9aa464946d2be246489214aca093327aa78918a74642668c8db2ee2dd632bc2fc1662f2314af122225250ab3442daaba5650c1ac50cbf2e5235142ce36c528a71368ca762462460b921cbf57c4d86d85f90e8c8579352ce4f8266c985f246558d60de27c2fc8723c10e2ce8c8564ab11948d5717e578ae01c4ab13ea090e2ae5f8d1314031468acea09562fcab95e15718a50455cd12bc59cabb0e8c8494af4ec6708715e33a91891aae17a5a85a99611b504a693d27e0d6ab88f196205190cb324b70db02349e93557c5797e1322fd191640b291ace26c5485696e53a269783781c48f0c33140de62afe232314d108d2b42341bd3d2cc7906312223c618ba12e2862fe2e53d31a908ab29c4bc3788f0c52ac6b1b627a23c17a4d8a714a30d1913f0fe53ca08a50d62f484a861920bfac2a4a7a628908286a4afe38a520d611e314849431e4649565b822c77077122538990978598ce9e95711e0da8c95e15ea78a19191725a85b52d4240de2aca7a86112848c5444bf09696a2566494124616a2cd250919672bc2cd2f18636c2ce448b19365b93f46449459c29c870db2cd1916418634443a323245192f29e27e9598a0fe36d430849230de57c770774945785ca2216a9792b1b65fa3624636c136979571b65a8275192825584fd6725e6482386d992c581bcbd0bd48c2244d90a091091494bd0ca204194998892142acad23c1b4688c9102628a48bd0d14645244791a2925a84e992068992a487115648cc51a44646888f0d159c62847a96ab96e1565f8238c52121dc5388b11e16e11e618408688629363c8c31bd190d107159c3445285295262868a3211e59c92aca2ae5c86288f48cab1b60de0e2314528b92acbf2bd1349c36c6189786f10a25e5796e52c4bca0a322b29d897a721fc2f437a520d12ac23c5c94e11e4e82b4b71722346295e14e15e488fe2fc30c30ca291327a424be92213a4085b8429221126289b34490a7e10218c55cd12969786f48cd7)))
(br 90
(br 139
(k 8 21 0xb916e2844b82056d2c22746887d2162340fa8f96e13e56a1214327c8492d1424fc8fa7623c294648b726c4b4508ad0f62dd2709d91b28a9b99e2d62c226c9d89f2c61f5372ae276959a25042dc89424524a504d84fa362dcd1256a28a113b10913e0de53a6e4acb914d0c91722b54349c4cc9d89dac68face17217233a272a1ac21968f93b4fc1025694615a10284a3615a0c6584b94ac2e455c9da3647c2b50961408213e5c90213ea08a185105b1864095a11a2943f82045b2b42b4b7244236858a30fe1865b942a484b44ac91524b09410ea48d2707f0bba862dc8598627e9d84f88328c2451b17128258cb0a4e27e49cad19f0fa5ca4a5f86889d97216b4ec17e5ca9e26e52a3661c11b2953b5bcb085453b23657d570b72869f93306b0478b75c52d1a26145682452d1661d55f12d16e50cc9142585274bc5844089996e2b4938a0a761226481bd4123e2c29b97248d21)
(br 143
(br 103
(k 8 18 0x4093e50c54cb71422a4938b1a9205b8938c628d4910650ae22e212258d250fa5fc418ca2c64bc4f9133442ac2924dcaf0be1cd3b46444c9092f0af2761ec52d63049a964b87327c19c4b84ba324184b97e5c84b9372262ad250a3344a592108d11b565410c6956b0a4e06731a49c812b22856d1210468408c6c09411793458d4d425e564488f2a888992f0af2ae25a338972357f09750c2f2b6893ac22c20e6a0a12226282909722829795204b94257909181244688a5868a4e4dc4dd1309757d63055a262bd411135fcb7018cb72b2578d10938c60de20caf14b3449108d4ec2925b468922264509260c6618939092a5712b415e274329274640f25086197e28ca8a9258c24e48a9e0b8a5a57921186568464c324e3e85792f3442bd3b08125a29668a121563448c824e8c89a2b5210af232978655192fcb94ac14144c9695f12d5b4122568694242fd4924a5b93b18650c04bac2208a12b42b4c32a539)
(k 10 25 0x1022829292f2429d8ad07d14a2acb39352324bcd114253c2ac236544b99464ccaf88d14d2428ca7614626e46455a76a580fa3b9464eca583f8ad1562849756452d4f24613712d58ca34bcb91220f21dc9b00fca54dcab89b80fe9ba9614a1dca34ec52d0946c1372e4674cc1f446c519724b96613717f14a2455f2463f88d1522664d87344c52c0ad2269b8fe2851b2ae4cc48446c7f15c2785c92e6181362c6979a24896105fd130d41dd510c20765183e858c7d54491840a5a18cb927c0fa26ea693e50826ea89a24b4285494e495858c26d13186544499234dc2b24ec518fe338972b42b4604b8856a822ad4924225e44c7d352644c28af84f95a48c658ab5848d068a6e1534dc9195912e55d7f13f4e4505771561372b4c30a695aa78236bfa6e5649093f4ec6744eca895d25e30d372c2b18b0a569a82cc41aae07758cb915a2369b8974942840da4d84d15c2e47d1592561181191a102244b8a4a0511420ce3784d92630c570916a42ae4dc358ae26d2312e5684f8912956d09d8a322614b2268d92130cad0c326e54d630aca9695854c44c518ce4997f2363789691308da56a5abe1222e4298a32ad2704f899a560ab2e42e47714d19d570a32564845e8795dc15f1ad4b25d5907708159c2e42425352f2969b8ac8bd2da08d2054d1dc0fa2e8a11265342f4a69a22657127c1422425c8d127c9719111a2429f8d12de5452b4ec2843449314a93a325781ac19c5044d493902568d124c49c49d2b30c34492956578939712564e473055a4e44c8489b0de5181425792552c9092f22628c7706b25c8f0a7a922c60fa2f49685eac6508ab20c93852c619492852b09b3240cc0c6b682e9423c85086a25c408412440ce9686d1940fe0611acaf44c25cc30775241fcbd27c15e4cc8d92718c558af94d0a9831a4e50941212245710a992718c09a3182d142358fe2ad4b0c0a9a0fc26e55c6494b5246327203d8c60fc658fe26632ca595e26d611568984dd2715e9085356d2265e4559334bcad0939020c22a6504a7856a4e3183f8a22825585797a122b88f221251854c9f89d5042b44d86527c91847a7227eb18c944c53489941146978b18bd1562b24e5412862c65c5270ad3242a693a6e90a4a0d20d614b27d7f2c6358ad1f43d8890bc8fa4983d8be2ac3489793926c4e4b18e63251312f0ad2c64e51353c2ac8d92711b57ca8897ac62bea792325a07f44c93a9648892829a4d4af8fa1a56b2a62ad1328c13e4e5132941f4a98b18c924a4e5130f2179534534ab52c44d23424d1058c7924e484c31562f41f467464b70af17114b2265b88493b50c1f52705ba72c684891a9285b93524630c25c54ca58891fc3195111a1225bae22e24f8af5242bc1d4810a250449c49caf12730c2857912749416c65981584411231860c32045ba82848204b70b72c29389dada2849a8fa15949c9089915eb8849c24c8d6345b92212114244c4893516e48c7f4e4ad097a768c824c564c349c49d5f1414d4b908d046972236234a515e9d89d9860391468caa62f2235350ad49c1372862b8a6a329d8518671bc30c9c97d5dc52c31e619354ed5f1fc2e45795705297244d1b296978b8889abe15a93844d252f4535091492942845ea5a13e8c96eb18a189d91a2be9383ba5e13f15e5c96123655c2e52f13b49c13e4b83aa4e58c4eca6a7e2be8d8318ee61a32186061aaeac98f57cc385ca5ea584ed1925e9184b848a4e424b74acbf))
(br 147
(k 9 22 0xa487314ea189723224a0fe5692b0be28c146959370a195a2848c9250972e42e49293724462ca352ccf1920b959ca725e8d9211b605c8912b57f25e5843987d212212c69190a488d1664253724a50c1864946d8f25691915f1b69582843e98665c4d07d1422b4b913724a50c9d8bd0912848c8a69494ad3f0ad4a51b0a19252449594a5f8568b699d16613733c2daa6a9630d2b068a56b3853ca15644acbf1232e46542dcd146410295a4a24a2823e9670bf4dc9125e36d1b11e57817a36c679570cf535490ab91b2bc2f4ae96e688a0a4a0ab0fa62c50a824dca70db5fc14917a508db58cbf244478b398b12f28461848956149284344b68fa2043d9421345585f1fc0deb18e65b861d4b156524af93716c0fe46cb718b1291655356726a5654b17f48c690a123c1411f58b05918d18c48c73186264a11b65f89b88d9631231f46d88f24ca712f06746cad867a960b399ea589b0cf2ce26c53d1b242a088f09c136b387f33a4bc18d1b11b62c59d5b11e5b88d9860672b622c5b0d62dc56c9b05b42716c9b92108b3444dafe66d231b65795a29218b48454cb3ac25254b1492969a82c2c78bf52ca29350d1594ce8a594d525690b6b223065dc595532be2f4abac2514594a6a6a15a5b46449d17aa4a6e2beac853833d592bc54c16d54d8f242578a52b2498908ac99e5f85f8c68a6b3ab098636c1f43386d8e62bcaf88f2dd194ac52455ca692f156498b710a64a260498fa92949316484b384994252c52c1025789f94e14234467a962922da5254d44c52d5114b5c42dc578b916d4d4bf4dc9782fcac98b25e5c423c914b41915fc8f52c90937494226a4a46568a492d296b185185956d5341225f8d15242dcb882e24797e48a4a1490a4a9a9bb22899214ac5b4245252422dc2ce5388f524484973250b)
(br 103
(k 9 18 0x26e26e3595707956425c9b9192e45186353511a57c5c5191729d93f52c644a496d2cc4895f1964fc1ad2505347f3445b4a68d6bc8b952d0912509d935282514164d15e4514a11729b95923250d830b90b70968fe689351735144acb94dc1372bc9f4652f0af937244a894109152453c58d37159494959722848c97e2be4dc2b45085689f1424ac3929e5f850aee1424b98627e16b52cb092b27e9a8559211254e41569f91b58c4fc20ca7ac619654d3952c2bd2b2dc2b45b4a125657ca488f2fc15e95a3229607f4d455aee14b4e4b72be2ee8c88ca563b89a81ea5646ccd846c7d58c464bf272538c68afac64e4d299701ea568c96d04694e5f8504cb11b2f4b74bc0811a2518fa2963588ca36146464a488d85b95a2c6489391fc618b928423658c8c93e13b4ac4aca10bd27ca494623246c5b5e40fe284b715246533018c468360d146c3b1564f8a70ab20c5b8a593f266a69a24a446d452920c78fa8cac22e42e48d24295814e31a6a0a11aca083e9961428d89593a5b82c91a568a0a7257a6e8984bd4b1a24b49d85ca4a25aab8a593944c8c8909670a356455c8c8f244c186ac97e28a5b97d0a895e2452f4ac34452c57a4a44c95a9e15e4e42f2979092ce6885093930c9d9132322e44ec4b83c8849465789d9222e44ecbf13b59c4ecc309f8a88d12cd4b53c346a7a5e1428995a2121914fd1325e59c6189717e16b53c8493f3125144b8c355d2b4dd0b)
(k 10 22 0x23207d23249448a9a29a14953567424529630bd50491a36242a78c31b60960fa6587b03e95f584a49194cc2325b4a48508d6a68a294d4d45e8b1abe27221a3615a4f8a506a26c569a218f14a3e89b5b42b4690db2044e54902995a26c6b04e47d5b404d144d127e10d9113a14959c18d6d2b44d56128428436d5715f4cc5351b292e084cc9f03e9a2958959422ceb1a320b1a361f857c95aae2568d85692b1b659d3318c2c25083c8812b45104d2ac5eb3a5784d8a98b1850a72bf95f59c46c9cb5e1362859d08d9a2524908a14ac26cc928c1a2958184ae96314d46cd11020af17420ac21a4448fa192a48518d611b18454895902274b18891928c83e8948ae89b27c6592b13a244af06346c5e85e92b13a2bca32857944c46c6da862261924aca328a25c2aca518625652c2b44a53944c3c95e85815a61a96296a78635234ec2124ec974acb182862ccc30fa2848cb2e072424284568fe1424b4a1a320fe42d3b1e44683f8509671348597212e05b20c4f8914ec4c90b2941e4528bd2dd1b027d3b46ca311914208b4654b16e2364e47f07d1422343f9492722b427cb921651a260fe18c28628450c52d4f18d7f0e6424a284ba565c84ba760fe5b89b8b713e618619374e40fe6193b4642b430d432e24ac1fd252be2842f49f1b64ec4eca688d2e21fd1906d9722388481dcc357cb746c26426446a3612509f4651b4ec27c6314652840850d092b49084b9422725293b07d25a07712eb1a8620cb912d14a30c644909729582e461a568ca1611a2f40e87f07f16113e8c93913742c58ca7284144b70a12160a12b47f0b746c2dc3fa4a2762f43fa323e8448168830a21d4af8bd1f442ca114a0fa9c9460ad1fc1dc8b23d134fc58489844c48c634ad1916646c0ee8d8af93b2a2919191fc6d8a48beae212254446d9d1424e4ad23224a95a1615a15757c8c8408b910b6047d166bc8db234256918db59c28432c9c8c32a614e1969ba26544ad13908f2345ca4a2469580c6bb95f07d30d2b4646d8b88245370a1464bea9a23c29c5098735e9ca169f95e5f852d1909b94f1634651b2862369f83188d4ac284a32e40c6535350db0c6af88d841aae14295a328983b87d0ad2329f91b29619c9ba1615a4942343f84f92b12d42c8b10b44cb914a4888d88c8bd1412465085e96319627eab86595a14126e57d6317a4e51b1fc23229a3185fa522ad5719c04f97a3eac61a29c8a51574ac649468992d2dc0cb44c91a660d65e93613905b8a2af236c26cb316d59cd111a2fe9a8a88991422e25b95f2b42c63f86315a5ca369b84e5455845b45157f282928a7ab20d14dca783794b1a2b684c8ab17a918ac91b4d4af82b48d91a5ca5629a4acb1a322322be2d2534ac85ea828c85c91a29aa7826cbc8b94dd5127c6da7619114f2561661029d94d2b49aaf24e4c288db822a255c9ab3a9b8c792b14d53d250a5a4aac8408abab28c895814ebc9061ad192ee2dd630a78605792b537232564b181f4ad2c64645094e1462649b8ee5c8929715150b0958db29c85855d2515a1429c93548c55caface2c62c62b49c8b916f344a10b1b26b38584a1169675570b4ada4d51b15728a2569a95d16f5fc54cb69572c2b18b1a52bca6e0b90d65348d8c22764d44d56124a2dea690207d2fe62c5ba9a4942e658d4d2be256ab9256745e9a216e26a0825654d1f44ac9d0a68fa4ed8d2851917f0ab877464c3ac64dcae8ad08cac636ca706d95acb939163041ac64e44086716357c7d15a4cc5cca730a2be8da6a29a55c9297927e15a55d5f15f4d48c8c79572328d86d981204b7505132bd2f)))))
(k 10 22 0x4ac9194104696118a8985246d2760ab48d51146514a5a56276a088990b0ad2645dc835c442c2b51324608f57c46a4a5049112b2269c97e156494b70494494bf23c1fcb329e939674b44b431424e9596e27d132366785151b0c308d9392f29294907911b5e4ad42cbf10b0ad2fc42d2b13e344c50688851022645c89115a1222645c8a22f246862a96858b313e518488598c52fc21cb759c14f13e62935282584a69565fcb3868a7218a56a2604897e2ccad0ad2e4689394b42221222be5449aaae568b30bc95a9293901f8ad55cc515b49c2b51b2fc2be1ac65aae1725596e27d234dc4ec4e45c426d392a29bace2ac48d730525672a24e4ab9234dd5f2ea226a0836a5a4ac1415f44894929a9c88d12318abf83c827cab0792457d3441fcb904b84ba723c97129a504ad15f246958ba8d108d5c4558a6af26443452517296a9619e14b11a44c63276918629560f231406e9685b2b44092eac8628d126e1a2488812822645c8ad28c04393a9c98a2344c8910870792041e49113b264236938c55045185191a568c69725fa3e27e11f52cb7091a525152b06f1022cc1e49b93f2dc13627cb747c42cbf2b44283f8a31492445f92323447c5252b2744dc8f8ab842d572ce57c2ad4b23e4889d2dc5fa262a22a24e929272504234a093944c1e411a3c89d1c4ad31427ca78948b58afa8a2053711a5245a4ad0d14b4a694155c1f496ade1234ac62a7e14627e1ac5852b2dc62a3e5c9ae123244568b29511ae519b1097204d08324968ab45c10eb394b08da224b4b91ae49d3714b48c2342bea59372a216e968cb186b886524446891a220438e235c4692e49cc90c925a51849cc9204ad0911ae4459147d6d2820fe139634938f225642c0da5c8b311a518a2a969b89b846a9655ac228228235cad2e23251308f82223c9232b2b08a325c5048112212e329792b42dcc915635d8504b488a3e2ac872c216e3245c82e488a3e9b89699e51923032a3e5845c9b125649c8d84f8c948c58c959231724b4648e220425c50d2326649c96856a160ad2dcc925688a962724ac5c4c919148d1349406d27d3722613e13e444ab09f1942ad4109f1351f0be9569388f8ba13a6485181b4649464b8ab45c0e2444398af25cad02892b2bc9b8c922e918d7314a9)))))
(k 0 0 0x0))))))))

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

theorem result : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1.H2 := by
  intro c p hlo hhi w0 w1 w2 w3 w4 w5 w6 hr hb hs h3 h16
  have h1 : 107 ≤ p := hlo
  have h2 : p ≤ 107 := hhi
  have hc : p = 106 + 1 := by omega
  subst hc
  exact one_case (by decide) closed106 (fact_or (redAt hr) (redAt w6)) (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (blueAt hb) (blueAt w0)) (blueAt w1)) (blueAt w2)) (blueAt w3)) (blueAt w4)) (blueAt w5)) hs h3 h16

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1.H2 :=
  OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2.result
