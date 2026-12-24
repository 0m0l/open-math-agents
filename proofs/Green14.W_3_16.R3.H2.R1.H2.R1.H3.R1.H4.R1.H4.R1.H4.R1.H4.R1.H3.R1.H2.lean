import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Branching certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H2`: the innermost unequal reflection pair
is p = 105, the pairs inside p are folded, and 2 more cell(s) are fixed.

The lane-parallel unit propagation checker on `Nat` bitmasks (`step`, `advance`, `splitLanes`,
`reject3`) and its soundness proof are adapted from the merged `Green14.W_3_15` certificates by
Michael Siebert, from 218 cells and 15 blue terms to 238 cells and 16 blue terms.
The reflection step (`foldM`) reverses every lane.
-/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2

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
(k 9 20 0x5a49795b0b354c11e24cb314211f2cc51932242428afa624f8c78a088d1dc5bc9705f4bd2313128214509326d572720291a124d89192a4854d390ba1c53d48c8f92d09325a47d291351755a44d55f13d61451ca4a522a69893e5f8a0894a7a254ab8478bf48c5c8166346a9a8251c5a96912748d3d07513d48ccd5242cd2f1232e697a9220c992ae2442454105db8a24a7a0a4a5e9eb3a282c684e53d5f44f4ad28442854d5f11e5bc2aebb99524e1d52f0a295748cc696913ea48c481d485174ba93d272a085c85aa9294aba2a61262ccb494906329498a7a57c2cca48b514a9482829e95f2557d15a8f8b68b6a7a10a08f56d630ad90a2f89b15f25e6843aada34210a6285fa7a2cc6955c388b68b68b4b025653d1391362cccd52455ca48b6aee498af94907d2c6ad8ad47d3518b2920d22cc52aba54c205592923228fa7a0c40b4a10a52152f12f0a32cd4702e935685b50a51340f64bd350b354c4d5473141344bb1a17d25c5c8a5193525292629696e2be13a9795315306297b28cbf0bf1bcc7851afe0ee97a4627c28c9188d1231a4b48b913a4b82f9530a48a493d28d232fc4f87f29e5dc930a78a487b4f44c9261223b95d1452345c84895a274b305ca5e2b25a416c90a6a628489351352644d85b92e24cb303e92e2cd8d0b34a52d0a326a4bc54c4e92d2141e541252988428ad2d65242b5690b915a59854c3356b4f44ba82252af80e25a44bb22598ad2b64c5351351a754d2d04ca5a2b49e8598f64c52f47cc305188f48c2d4971492fc2e49f12330cd7)
(k 10 24 0x2c62da514126b78b7aa628c54c8508f335174c427a4183aa2e51c5194a15a1472448f2cc33445d3d2baa09331530294be8c24d4ad2baa2823c38a8a1f428a47ade3a84a88326a15a989332040fa4098a9184ccad29615eae84d1416349688b92d266575652e455c2e46d06312623423d5748c4c42e523204528ae89d2de48d4708322656c48c5c95b23c2349692e56847aa61465044785fa2e54c9f0988a545c54c51a4627caf16f14545c7b04991e1bc5794113e4c84e8398f62ec4a4be95328e0cd55c339650de4a4968f653c8795a2e45745c97e2524f848caf2644a49730c6241b420411e56a46246b595f2bc08f48c4b95a49849d2313e3294919a3469e8ada5aa28918568955e5231454f4ad9492ca5784b08130c9694f19343d5312351c0e254c8114256c1022ed452e65687d10a2a6668668ca8b866893a7aa08578bfa6221449d3d05fcad2bcbeae65241c52d4a422e4b898aba294be92d2465c96e15a48ca49aea1815e9e89d48c51427455c4a96d2bd230494c447cb32b4274b297203788115d172b60b92264991754c0a29198608f48c8d054d450de47d2313e4b4b28578b49532b62d88f9232b6a285791f485352642645549aa424297616608d5149086d2ec56d655045f84c454d3d68c38840852b0a5a57f173262b682bc9eaa60f626c8f88508a478a99869182bc8f13d54c5708f95548c6508ba8a246a9a8e2da23cb2a820af5949888f92e10a919720de23c514654d4b704e85fa62324528af18a30c5b82dd3125a4fcb945c4fd3505794530cb78b709b2fc478b948ca34e44a417294a6205f27c43aa62a64c46305190e1422bd310af1bc8305f09a91f2749eaa613a264b924e918418a1aca4f45752301911f10a2ed9f0ad02e95a334af25a28559025c8b1421d84a2b24e49aa7a13d48c8f84ba9633e31ae60e22ae5d8ac8f605d2bc8307b4b48154c262569691532969693d0b4acaa182ba66116b9831a3e5252913d0a54b4a31530ea27262856a523282a610a5194a20d650a54a44b4594ad1b420c20c4b4a35948f851ada4b92308b1d4b92dc29ea982dc6111a4a52d0ea15a4a45cc9489495a28cb71a44a4a787e29647c0c215cb74b4b913a15a578948ee284b31690972744f48fa464fc9884f87f27e2444e85b8f65683396615e4b49f94912e9488789d0954a46504ba5a55c4a83ea922144b4992e412a214b91292745792328cc30478b95942e5a10af1029e8c335d2f))
(br 144
(br 141
(k 10 26 0x29a246a084cca7913256a68af9465f829a5daa648cb314102f94f1b498a9a5b91716d12f48c23cb116a4a448c6f2d6162a09871435bc10a4faa65f89196653c54caf8b7a862dea79672724c45f42cc7b28213e64a52618518c98ac92e11c3b8378926188b1660dea7a5e1232c4d7534274b686d5140a1962429a118a3222c52f0850b59592142d4c2ac636a52a687d2dc16e06d2a62354f4a44f8a989a2be91a9a1f44e8ce9452be5d82ec5fa9ab68949531292d6a78afa46514c324d4912b14924cad8a498d29ea98a0aee1dc16d59cbf2ee9185fa2e9e9350499222745684996e1dc4f4979172460ee184c35bc29e2c44d85892f30c268315232fc0f2d28c918428c979121124ea9a42828d2316f34a619ae28226a13a3143ba9a2252f07727a8b8b49260d256caf826cbf5145252f1352b64bc8508f35d23091b3a2fca795f25e59976ab8a489f12909b252428a9a2ece84936229ea68918a9a9ab783082d89e8488a527a94aee1bc11e4b8b52c54f0c295b5bc5a85dc9309720c51a9e67c5f1351725645656d13e5241a54126c32231a5c8c52fa6054d0b9184ac931098a9e5dcb10504a4b3e53cb118ab690a5b8588ad93e6b810a5882c49f0fa2244689154cbf12329448cc515345c568b316728c7305b92e0fe398b69622e446831424c991724b84b8fe2de25c4c89eb02184910976c4710b71622e45d0ac97d22e2b2919350c5504b6844972ad9291415dc48d312142e4134a309b1851724b8da31a2e85191a08512e0e9622645642349930a629315344a44a44288d5bc51898ab2264ad30c2c426e16d1a46d5242c84d0f20b12e55904f8652c48925226c850fa2342c44991e13e234c508f13e5a8214b12dc1dc3689b1662342dca316a4bc5d06911e0d25b8c32524bc4bc1952953c2c4b92b40944985995b14948cc6ada0e45348903e8c52243148564417242b0a2a65053d264bb4b46f8214a08bb15a4c54d0948f65045345254f17927a8993124c24c8f05695f24c1b5412b64d49897617e09f11e5da822523d966a98a484b8da55c24c2ee0fa2f9264baa656c5047b13d2949883f8308d227a4b4a4a82598ad8968ad27abba6a0b316954d2958c9996e0a792e5bc9c8ad2dc2cc2f8bb18c3787b2669783d84f04f4b19311b4b726a2349709312e4e8bb0a4aa61dc4f8c8ace2f29a9312141225ba8a0255bc0eec68cd9664988909aa7a5247d2643245b9354bc4d44e5692b45bc978c097259c5056915a2824f4990914d52d30c6fa3e0bf08b28c5c899096a865249e96e12a4e8b548c2dca50a197e5bc98a2e2864b8919314bce7)
(k 9 20 0x5189d856856a76a187d2e45249da6e1722864baa60b92b55709b8379725691e25a1762c45789f23c224a526a17256a5e1372b44b4378a528a4d52f09f8c315e27d431cc25e5c91e1862ec498a355c9908f37c2b41dc2fa91a8a4fd390ad2148f92d08f06f2a641864d2d13a5145bd5728c54c75286978a192f13b2624b46509692eb495b13128a2a65285f4b6aae9192713958c2ed5b09c8e2b594314310694854c832869791e2ca5140f2ab84c458aae4a430906968ab95a276b583685d0fa9c857a865c96e13e28a519810c925297825d2f2e4214949432dc1312ca5c98b2824fca99352fa4294355c2342549d1232b41f424c9d2e42749a891a8a1dc614855b53930c4bc0e651986738272a297d5b459494a7a27247c9d9571725b8a291a2b29697e8b81dd230a34ec5dd4905da5228c3d9865693b17254d4d0918c327654c972641dd6b09309348c8708755c4a47f05c8ad25217cc322e54c9f19d0b909d28c9e8bb15345c1ecad26e1464ed2930c54c94a6a9c830c8f9572b4919660f627c429ce25225a4f4a68488922e49a88b262a197e16d54cab96523e524af85f8f613716a1165c93e26c91a7624628c8703b07b2fc9d9266fa260970af4bc15b505432622628b8b68a526228c56a5e5c8a985698150c50d2d0ad55d450974a4b713a276398515352824c48b84e8a30f64c4578a990a4a52f1432b427e51aae28a4c4b730d0f))
(k 10 35 0x9389d8a09265dca38af27ca493d10e30c30c2924fa7a9b95316e39c2c24f4d70a3504738519862bc5b9431665652f26627a958a2aa214946c35427a4c97329a6749d95715ea89791491762cc891495c4348791723242baa18d527a3355912f27a8da8a2c44294148c8f8142a893748d1309783d8971622242c48552435ca116e24c5e4ac89d0c92942a4a692e0a913a3d8a55a45348909d09729a52d69524e746c1868d87b26614946d2f256a08b327e073ab65b42fc3ea925745256919a5fc568df2be8d85351b5f49f8939572ba9b856a8a274a08d548c4bc6aaa207f13e28c4ba3637ca886fa4e54c5d86fa46898584df2924bc4f8bb16e30cab9452820a939c61a368fa6a13544c24c6b8354d711620c43aae15a5d8971571724dd131131ae9d85b4d55245a51f136918918d749c0b113a0ca5c885126285132e65dca39be54ca08c917e2ecb291f27c54caf049aae598c31ce0bb1726b851a562a45289d0f61aa4b8ad15e37c5989f23e978b7056d4d1a32fece82e94d4d45358d2ea514368ad8d7a469e8b791a15228c5888d0b15752f39c598bb2828da6211b4f44e85189ea369889945c11229e50c9b84d27ab486192f282cc85c9415c418a2e45498d282b09376a51b04f82c48f48c51ce726a2b64296116f302a694f2828d8df2960c31761329186fad229e2454d46c1b4b90c3224a28c54bc2e45896f25e5dc44a861ce9b8b352446cb4a6213228cab8850e650d510c682e95229e35c6184f8f2418c69ce184a789f186ad891a624dcb08ae524122308e62642942d47912216615c99091057265b515b166a48b09521ce48d7d4f439c6191201d882ad86d1320c356c5728253c39d372922b4b10990572dcc50971ae2dc548911422d45d8b315a328a594727a534a793710640a3629a37c979555141064dd5325e2dc8f0194890b705d30c9b9ce8d98d2821626344d2ca544b956410a73859ce71cca097729e35c9789b15e2cc5ba662929f93b11b15b5649b84bd61286504589372aa594b92625442645089f2822ec598c352437cb08c310e2cc9b9529385787b1264ec5992716e39d2b14d26a8f82d4918b6999306244a68bb2ae5989a95a4ed530b30992ecb90df17255c5d94609337c5c87b2c24d45189f1025f8c31492b28da2617e2142fca312f264478ad95e5a5174b44d45344e852a5a8d93f26e0a32ae1731468989524c2e52d37c4289b1862dc07344d531462144d8812fc47851a364cca288da6a57c57a4611325a5189b2a61be4f889a662bca28c316e9d82e66f8b91534b44d88f48c4f8369762946495f28e2bc618b728a2de8da62504214618a325a4fc4f8af1662ed2f09aa36534cc94125e30c9d93313b1ce2bc6192d26691a4e4ac1662ec4988726a5944d9be4b45789f16e30caf92f2822668da3e45d3912f1132fc5a91f16e11a4b448d3d0310b726c2dcb118d30c9c86492227c4e4a353410a2d451a9a48d7708f0a1a465b8a68f64c56913a0851725149783d1434b42553d2dc4689d0b72a44885a96216e5192e17228c8946c50caf1669490f)))
(br 111
(br 103
(br 136
(k 10 19 0x96a1a1b62a8812dc24c6511e4c82b9662be2664c4750b713e28e45897194194918975bc26e5992323ca90329321231949e9525582a489021c448ca968bb1064e42889f92f55421c8999227226aca5ca5eaca8e58c5487b0af5544f85b90f10624c1165b92e27c6507b15c16c549760be20c7309b20427c32ac223c2dc48d4515226c1ccbb13723cc90891061065649b08b2ec4782648325c594252e48507912e13c1b613d370ee2b89d9161d447c671230ec25c5586705f2a445822c9326648c2a5630836242aa8a3289b88b2c620c58c58d1d2663989b93327e4e44189f2ac26e55a5e0d24752313326e1d83389f1b62b95e0830d2578790c22144f902099a3a5787b17727c4099623c51c4481e43d0420c454a3a28a4cc2249f08951c6717d4e422c1cc8eac68781c81c8aa2bc2253310a1362147913556c832e495099a5e13e5948e92f2ac25a4e4254970ee20d672ae43896a7a205330951024f5631330734f497a6212a49897a4657897a9625e5a44bd2d055041a5ec19752e664897aaa10e5c497a965d81dcbb26e254b389744c2ee989372ce0794d48103ba6a8984e479594a29660989060f68f92a4ec59821c0c64b9471328e8c913eb39314cc474b5899ac6968988950631e42548e9062cd4b2462661065789f9362ec45842a4626259a5e0cb1544d93703c93e4e49744cb927411e16e4fc255472ae20da30b724cc682192e34612a8fafa4d44cc9f2ac13421c9316f11e21cc912f2043896916f12f44c44d7d1241dc4393513d59c7927423e4cc9191314420ca484391e0d655827d1320449123624bc864ad256423c5588987b24c1c48993e3c88e92e1563484f952b08a39791990f64388f10621427c3388325420c970bb147134478af12e2cc9d2e448436d3f0af0864a83109709fa625c93a26ab183ea5a25e3c8a481da722caac8691722b23a90213f5248791d16f4c49c8bb93d10a908b195752d8904992a4f43ca8e1792aa1d49f135324408af1352ce4e93d1675645b8bb0879724b8b19132466153916323c554dcb5)
(br 142
(k 10 25 0x15a1e431e3089a164388aa8ba0598f212e2b539196524184b91224e8591551c434ea98ba1a854ca91922e44b5392ea1e4b882751309a0a26dac2172a883ca622a22a2292248b0a729687913715a1ecb08b09226486a3e821c4885c8ba2ac9d0b2113274c95f42b45c8a48585472925545b92321c5942b4611651b4448d62285488936d4505152316e2d91f13a51c26865844d612624e8ad5e4348bc8f2132b28979532ba5044c8ad08715a578b71566484689d1b65c490b1209d52d3907d5449d2821c43d88b16e2ac5789912e23c2c26494137a2b4910cb2260c22a623c558fac2a721741f4b108f16423c794d45502684489694915e43d4513314c3f8968b3a6643ca49724c49190e4e89d8d60c95245244b97328e4e9314bc2a41544b83f9963249d09d2cc5ba2634210e137595130baa497506b13a5249b89990e13a9a85c8791920d65488d44d6105c94b21c598ab0d6aa89aa6215747c9d9512ca13a2ac5c8b728e16d490d2978fa15e2ac5b9b611e4dc48cab1232e5210a5aaa19223e192998c1a2623448ace19244d4b0d6b084b5132a4545791555041a53102aaa2978548b29922e42684ca6a90854854a8a624bc9b6568ca1120fa2cc234bb2641f4a916e2bc152242578ca2ca9c9510991762bc7308323cad0a90a64bc9c94b10e09744c2e996132578148492c415e9a8f24e8ea0a08ca4dcb70a21e44685b89d08b2a4771392b40caa497216e0672e4a90b70ee16e2ac6722c22cb113a13a3a8910ab0fa19c19c34972275510ab2a256a3e08b2ac9b9263222eaa886511f4c4a69390a88f26a49ca6a5241b69b9531236554106523ec289d92f27248ca191f292a285bd8526e1b6a293926a634bc88312126a9989d95f5442a2c8a3e2424dd235f457c2648fa6e132558bc9120894dc4cb12132a2854448912a48bc8bea924e84983795622c8f9521434ec9a91f2662a6989212e5552bc2c4548549212625449c854a3e152349562fa63c49935524122548570e61a4559512b41516649b8de03d1bc48d1f5f45448d0aba724dc1c94926248d4709893e2bd331236442bc418399562e89ca6a5c9964a82988f25e12124c898a992a5b53915312a328498d2624254a90830214b43985dd2d0ecb184b4791541e53b13924c5942c5392bc2a4498d29b84b40fa39871124549872c62bd5303b4dc23c89ae6a481d89323e07347c791730792a53b12f16247d2d0934e41e4af0b9a9236c492ac08c48c63c931244d479097a922c4af0796241c4310930f251c3b898862594a4af24e84e84e93e12f274af06911f244ab0ab26e4984f8ad11a2444e8ab1cc0769091e6481e4a89472463481295e2a20fa9a9234b412a5792d31a23c390950f204a48c8d11e8f859c8712a4e9725a8bc91f29216a498ab0692e44d5670b9254d5)
(k 10 25 0x504ac81f442aca10ad085d93a13ab8a5e0992b4a09350f2234db4345aa5a5242b286a7a4e4988ac85c95251c568b90b909a99842ac650c4188f8ee0672e49512d2c657c6b11f1e5670b52661722664a9370d60c61ccb193326e3c8548b55946aa3e50d594d44dcdb039855c732c68f94732650447d830b1aae51d73055a6e2185451f2725841ed55282998b4a869a962073282b193310650d3129613554c136a994121a4c48515329260c831311a4524bb90d4cc2ce54c9b1592664e4a8b661164ccc999767c59d831335cc59cb7aee2eead9370b91362e6a4a8610e20c2ecb52e61724d8b117d2d03198b21aa998338e5dd574bc2e413e9a89a8e6588db097254a59968781dc5dc8b2a64e433299839aa696858b062d229826e4b4c3aa64c43589f14c2a69b9571574c4735642b4db296878266214ae95f292504ad97714cb993143d2f1372c24d49c897a62a193d1262cd3b0850cca662669f92f31a54d651771415645955307912f264a98b92b2428498c92340c242a9aaaa420a3a820aba6a568ab8fa1ad591352aa0aea08f225a228308892a228a3a896a7a468a38d22825cc1764284ea6a28eacaae2822152d4bc2ec11297941554c686d0aa95a468ab8ea0aaca8c948455cd54349d8b112a47d2302553732c968b702cc648b55d42d5672742d4192baa424f537087aea5b8969391312424b5757142d42cd372e42e4851610b893abb96723e15116266d210b543d3727a23e2753909f27243cb89754b5854ec1d5a50956542d2266099214b712d29ea1864a7e868bea76a088113f2e42c6a093f2ba9b86d96a0ea9e9491374e459d1f0c90c94dc12d5fcad0a9325411372ec9c94d485651750731375d4428b729625a25a4f5875943a89c92a2428f84fa6212d70c4c58727a2ee399492ce4e48fb0a9daa61954b440816e2cc548ca9694927a4e5650812924a854c812725a8b284aa6216a9c8851925c8878d090223e6493a2820db594854352f11f16a16a4e49710d0b5204b713d27258c65a6e1062e4588870932dc9548c6dc03e5d84896ec387328227e2044e8cb21e5f42758716e4b84c49faa62a6a781553325a2829f8815845849d95316125d0f04eaa60ee3da3e16a36c6583249d2b4324731762cc6703d9225b92f5dc282398a788125ea981dc9d1332057d0598b703e3d98325e8f84b8811662eccb09d153152968bea762a625cbe99607354d1f70c15a2ccad8bb16247c9793a0f20e664aa61624b8b76d425c598259760bb14cc38ce2a65b85a1762042b454ce2941274770e61021f84089d12e6585d85daa625cbe8569022dc8512567033815256c7710eb8ac22549d090ace4fc9784c48761d530b509696224c9d1964b8b769c1962cc5daee1624b8be96e2b8568bb12224c0530fe99ace4c49f06486495a1325993abe84f8b304c90e5d8ad1522ce61c5dc93325530b525c324b71940aec182ed6754c1ec59c61d5360c4bc9f90f65c9715b12e584e2aee1960972eea890f21c4b4978a9a3eb38ce04e2b6a9b4e12e2541f96e12e30a47c5c52d1ec1ec1eccb23e4386452d21e2a68fb060fe5bafa5c82645485bad2968a08bb24c24c9d099152598bb99205b8974b4852e4152af84ba8648ca993f32d0d04bcc3b52649212ba52c3f89504ec9f194195652a623e488a985761c5dd831625057f09d12e3065ec9d97f5443069787f1592c21c9a51832ecc984db0e9689684aa3eba94b2ba27698a1e0b747c2752d13e0c9aa2968fe57461d2358d374d513)))
(br 93
(br 89
(k 8 18 0x28a4d51f23a162998ee2aed382d51315e4cd970b50dcc388f8cea988991123a5153724c9596724e1bc2e49992b099abe474a2a6e49c44d3d21a444b5889858a6e3a55327c07711a4d89b8772bc5dc570752b61329a8b921a898de0ee4448f85721a3182f4908de18c9991d49c5a84ad3d23a2a21375453544c99899a4e4fa5e222474a29330751451d28e91312f43447ca28ca3b8a28ce61c56c3794523a61c5151123e9b8ac9450bd484589411214752704745f93755c5093247c2e4b10b113a4984f53707549d130592f53508d0ae2728e9272d523)
(k 10 21 0x11108f9471948893aa287d11114104d4457921444c19452539474a09451411413250d0a9a262a6959454444e44e5672565c4b49532425841f51128a8faca25a5893d09792b2a2504195334741952121a444114868998ca5454514724e4cc4f8b1214594368bd13a654195851330c94bc850655d513185167256524978ca2149088ea264451f27a25e04188a428898ca204a296e1212229794509d1024451321c4bcd7096a22052908b395335d370a3953434aa94926e4442aaac9512ba4344b5412221d52f43c484998b725a8f84b52f126584a38869165252756c28e969454bc4bd1143c042ab697a5a5350d0ea086a5ead8cb292a082229684189b0ee87a5e9b85052f2921d55108690a908434978ad96e429370ea4851309794151c4bd4521e958ad890a1a534a0a4e031a22194215134bd1f27a09d26e2e52f2aa27c868b108a4444442dd2f13e4287512f4f47d5a48906913d2b45448791f27a10a88b0a10a43c868aa15a3a91d28212f0da2824e95d2a221a908ea5241d4555d42a64f444a22112978a090f4ac5052706947d450bd4dc658b923e1751d04a1f4274329411542a4750bd56c4288e962aa89354c5b8bd3462c4ba91d04790a32c750851f44e8a3890a7a47c4dc8991f3422c44e93d28aa982dc6923a2ac9e8b168c6d0978da54c10a44b0a21a5b8ab63c4bd2b08e93a1945e8855544326a2d432c47452497a22272515370cb292968d184292d50c86a1e26a25e86a4ea39210a9aae8982ad0f0b92a697897a6a58c5792d1114dc9392112f0755d45145728286ab60b54b44b555113274554af15313d435451212922aca289d21abaa6622230a5145a8a2a6a2ad5321e2c42bd2f1532264d4979754751f14425a524474888d74cc908a391143c44495a9e49c8f91321c274588b515e2845717a1bc10ea985ea220b511d47d5344c2a2a9a6e23ac38a9ad635c2664b553042a5a5d43189d4444591f51c939261531f48f82d553444448b115516a2a440889474a087497a1b43a44353d274ab0868e92425545a92d54c43434a220ea256509890551f45a8ae1322ac3a8af136156548bd474435411625b8d98c395115e0fc5e8b513aa98a9ae62a221e4e91317a51a5e2fa622c23223222faa2137644c192101e81e956abaa2aa85c9370aba5a9096a2a21625a9354bc57420cbd196a398506597e2a2c88bba5ea2855ca897228eaa8b130a25ec89370b508711697a625851f1d21162ae4742c69685b95f25e6144396aa885ab4aa984dcb55744c4968a792f54c9c94156c2a2a995d2724748f8ea10657d3d2e22be2e4978ada4e0bea88a8a6e1724e44c93747d3544c2244845552d21451c7512b2a658c42a3e09d1d53d2660b94bc1ac2791a54c5eca31712fc54cbd0872142249eabaa28226c691f4e416310d390be338b18d24b4ac84183091e54821c9d2e4b5444534ac98725a4c451c96aa215327a4384f0d625613d51c22d2721ca782e44d2fc9b91a25651853c5b49690aa39792b24dc9ea5ea284acac99f51c9b92f50428a5f9332b621c2252109d44c65028d8351c5ec4c49b90a9791324218525a4297d282ad8a3b2a4f5a5053cab8ae2f8a9a8e4cc17d5118f2a6468a395b2a6cd82f93305f4f4acb122a217d41041896a66548c90ae2e4511ab15e0ee17c9d09d4b52f15b1774bc5449691a09d114af225550bf15153c2eea885faae2f9370a79329e8ad95949c16955cbcab62622fa5e15925e419b92f2288bc8b94cd3543523))
(br 143
(k 10 23 0xb328e26c15a12e15c8d2cc1ec21c9505525c5686f2e42fc9b4bc2cccb02a8aaa229896929a19a142598ca142a287b09709744426d3111e5a82e4438971946d0a385aa22a69452345683d93343c2628788890ead8439aa558979a608b12a2853106b1222ac5348792a3d83d8951324b48e8be03d8aa08687aa20d6968558f24b8409a603f1564b83c94222c2b5450cd2045c9665b8568246a982dd534d44aa262a6b289a8ea16ab78af204a3815e39aa619634c5ba8e8882464ecad0e624513090a26649392aa51c08d15eaa8731d42b8a3a7228e64a229b82d46986495e2cc9ca222b48f03288d2762f456aca134308b32464d4bc9510b304a8ca3d88d1111a42fc7485a0bd1944b8b30ec2493704ca223989ca6a2047551414754c670c95949c95612e2cc12d2764dd77194a594d226226918951554c55302cca9132328ad5944c4349791752a4898a4a6e226648a8a725a82a6d08c25d45249caca09a292b2af22924ab0a29217e4cd5327616e2b49513948c558e908144d710264a499abb866a4626e4cc5455344c4a8bc9574c4166bcaea3a5354740ea5f8b51666a9261552cc5c8c912e2fc57889895a1e204b713b24c43d4710e2ac44d2f0b70cb172a98b29791375540cd5856719262545113255771370b325c89b0a2f22a65156112aa68194b912a958e90b292d0931453345dd1325c6505517e17a13c488548bb926234cd1948996629a5548992aa48a485ad4b28e266a9859a5eaa8d0a5a30ad28aa8ea5d5314741472c2a88a38cd0bf5845bd2f4ac89854d5525a988e9474b495910a6149f93d48c2dc60c4bc650438ca958428aa1232fc8d050a8e5e8ce16e2285552b1964a8a3833aaa2c854caf0cb2cc50824c5b8579665e5552c6284bd17f4ac751611672a658d551552a63a8a6a66312a2a3a28e2b25b85e9371721e44dd63256a98bba6634d0f06512116e428484850ab5a4af12111a2a8558c206b2bc790428c63f9928881e4ab354890ab96325aa98ada662e44e48e8958ab48c32248d1128a4b42bd51262a9a5e24c1112ac4996a055aa224c98a3a3c8395e4b4875292224bd2543242d5370e25143a8951529e8e929644c23a8989a8a9a3a12ea59261694ed3d1131bc2b689a461770ee12c338f611d1ec338ad2729b88992e0ad194899351131d4154b91115146f4bc23a338ad2acb30a990e0b915a1724b89315e4393b1668e93d13b1ec2cd2309a89ba7621c4a8bd24c888a991d0874d459a4689821c54c99a3a2cd672761e49e9232accb021d630bd11121d532765588f1363a4a5a1e34c9d05c95a5c44e96329a48c5a9351351cc2e44e84b2c25942c89b93124621c5b8ea2d53928e23c559552561a95849c82fe4dc7915a1f44e889132aa8e927226a44d851544d53100f5512966157d2722a29184c8b91525e5550976449514725e1524489d09ba5e598b72723322ae5456112a3a49ca463a8388a91314e4b505aaa24e49896130a594aaa9a8e816e9a89a8872ad311711569d85ba5659ca98558c1a6a1ec378bb90e4ecc998506f5a422cb713a4b8a3ab68781721e454a3a27426aa9a1e4fcab0b21d42e4b3354b1)
(br 88
(k 9 24 0x484a893328e5bcb08a99472de5844e92b1cc5c92315715726a4ad5115159c48d4714724615ea68b32620892bc548255815d41fc79079124d283aaca4b5331314d41e448ca3a725aa6e0aa544155310af266544a38cb1d44e42a8a88ea26a999312cc3a49c92a0f251ca192f24e5949c9316141d43c8e912a4d49c98528e9189ca9a0795e49896a4e812ea88aaa624a8116a8961554c2a462ccb29728e80ad5a4bc893544aca6a2a2484a09350972b4850cb2544e44aa7a24247450595544545851514d426ea8af22aeb29670598ae9f84c5511514756f54c4d5231370b5474b2abe49c5c4b189393e4e53d1cc21d5b042aa25044b42be8e89ca46a8a6a49c5952f12a2725a84a89ba6a4e45aa7a4e89a9391b627e9ba6632a0bd0fa2549f23a2b5350a3214b944c03a8951614d52312b54d512ca09315a25c4faa21dd3b26e2462f44b53719653426c9751d1d24e56c9e91e0b512e4e44494d26212b48c2d5310da2254717913255444aa20f226ea39511961a44c9391d22a851c9196f24c5e81e8935446581121e887544af04c95e15e549391724d42a49d16a9992a8e8452ac5649787516e2a2898952ba2baa08899390b38b72ba54d5b2d25049baa24742d24bca98735446a51d4d49724e4ac25c6d04b4c295f544d289517242896aaa1d49391d2244b41554b52f2762545dc96a6a4b8968da4e42f51d24ea385652f24e4eca88b706da26172a79372b6bb9394cc2e4585350b897232d471475bc0bd4bc9aa8e5585b93b28e99897a562765749997b2ae9ba628784ed512464d42c8752964fc2f52b05ea3a0e69aa1e5949989da4e56cd5)
(k 10 25 0x1464b88912f12f2ad1122619a2262bca88ab2dc6490f25a4084fcab4d4166568e623c28c166898c921e2b49d8ab15e28c570af2aead9472861662152d1269b856c99056cb725a4b88d13e2ac448af1922fd2f0ad5a45994d4342764a94d165169292448750da8889d9661669a8b7a7e95834cb725e44c5f8cb0184b725444a9a16e2a47d05554d2545f8a9226c288d0cb2b44d42357928a5245248908f2a4569668e8599451354b45183595212f0a94dc4482bc89154b328e8e86491d12e5584bd3525a8984e4b32b44441552d26a24c42a1a0ab1668e94b2be51c9c90d1134fccb21e0af2cc43886a9a29a9a93f28e2552b03592316625e1e49192e51c56d311468889f9562b42a9270549661312cc4b8ad1a627c750959270d4ab14215496836c939112cc24c64a464b42a95e0ee4c4325232ca31288a8a8684bc4b9312cc918509112924ec2b55326e9aa262544c449c9c93744c3242b555166152a284393724e4e4a095e26a558898aa2224aa46222969969e84fc4fd6314755c9896925a8889e92326289889a4e07b4fd5b4bc98a2227c6d95f131534a3888a469e82d24e5849d9354e48791d1d25a8bd1724e92111d12d2c209a857a8a4b95262464a3abb8b08ab4fc4754d08128aad82fc2fc994b49ba1e25e26ea6aaa22215b1ad2d29a3250d059a6a958534a382e251d7527d3109ea62a98a58a327a6a52d05a8754c53b0ab0a9514448c936c172325450bb93e2766494752425d2d1574f49c85dd651734f49693556d2f0a305aaee9ea468885192f0e909b92f5dc5dc8113b53cd0ace4b9550a29666d81966daeeb88888db14b1d2a99475345346d85ea8e4452b09515352c748a5a56988a98549661665c8c92729a85c5512aa3a451a468e8a393512d444598db199172bb95b02645ca222857115a50454889135324a393f2aa5352f0baa8e2053107725e2b4428ab2ae21c9b9471375544bca348d0d018d494bc4d8db14616a25a558b912ead8cb14f474958888952965049591d1d29883b9928793a14724613b53491a3a5245850d1b64ea4e12a2de2cc192b28979312d4a0817a3dabe17157c59ace49d3527c25c1d4b336c9d02be4c54d04aabe9f93a25c9f0a34bc8701523d827d71325771360f69797d03d8cb5dc970b336c9d0fe0b31ed5709d2246ba762ea0ea9b96e8992105249f93d484a38a38d74c4a78ba9211392625a898a8e1ae51cbbaca9b84b55358435c4f57715627ea39390bd4b5450d725a4e44e4792044f4548992924e46493a0b54f413a5a95f31a9c898a8e28e274850b528e4aa468892713f13127e4dd5f1ae56c5c4274ad15b3249baee2224b49b93131e60c2829b8c95dcb704ba6a55c4a8bf36d1305e4b353c36c518952745dc810e62ac32d432261b6264bcaaa1d228a2f4b312a35c51a6e156514594195455dc4a9122a64447495117953c898aeac2554224db31e1325e4748aaa4eb88a9a42a68275751752545c474aaa152ae947054aaaa989c8af25a5445c49d0921565496a9889b84e4b51551552fc791d2cc8bb9375142aa57b7a26e2bdab1214b45e5351472ae584a9aa21923a49d48d1d056a4613f1d565091875504a292d2ca49c6daaa28aa9891a9a075514a693f29659547145242649750a2afe634b893f2ae28a6484847559421547444302aa9472ee4c432c4fccd25a1815052148ca697513128a534428c944444c4fc50521192af92d14151ca9927594650a7a460b71ec5852357c96854aae51c93a6a868ac94717549cd524d33)))))
(br 105
(br 110
(k 8 18 0x137137534a185e8b74bc294a395544451ca109996e549129485ba362cc5a8ad04f5111454bc892ea0af224658b71662d54d14746c569391370b704f96ea68ad11a9c846a360ad3351115319b59c149515391660952dd6f12eb8a5e0cb1452dc59ace16e978974a44e40ea4b8af2726684f99608a0fc3d9650ad5544f92f2dc16e295290a11643984a95e2341cca593eb3a7a3fa3e0b546c658b396e28651d371295ecb895329205d4f443a2211b16e16abba9a2a6a289f2ca5553328a5687116e16c659712764dc5145aa7216e046a7227d672a656aaa1392dc4b87128eb282a6a38fe2aeaa9332f62aaa489f1674e4b8a222722365a85e8b52dc244cb1390c692a1225aa7a19a13e1a495614a386b1775c4ad5351f21a4985b897996434a69472665242251f27246c56a4e1271274cd3921a27ce3)
(k 10 24 0x6582cccb4f425cad12a2141ec8d96a19630c1624f4ad17a2ed2f4b40ae9e89523644896897a521cc4091b2be4ec8894516a5284285898611d24c8d8cd2ae4e51f1b624e9d89da8619a2d47b27a5345d82baa890a448a515a8d825cb14cc22529019c9b8fe294ad0ad25d1f10e978434b111f27c295270cd2ec4499609594a498890fe12f49c4b43c91d10d2145e93e588e328c2b45e824cb51452b42364994a10a5ea3e25e44897a528895e04dc5d97a30d3d11129a224cd09309f0ee3d8b34742225d92e36d1f0122194bd0c324e3348910a2b4bb0da2948f87b2bc1ec598fe166ab81532f4bb252254c325d2f1c64781fcad11117a0ad4bd2d2cc23c8912d2954716921a26629a668ad28e5442b49ca5213d434a88574d44d466a3a2544b415d1b2d4b109e823d1b4d4bd0bd434588a904348e894a9a2496511b0754353308d90d11443a8a0ea909132f45a49485092d09ea288f10d142464752b49716a5d8a38254892c6b49392aa2b45a91d0c92724345691d25e2554d05e88d9291534754d03a97a4b89492a49a6617a4bc9594a14a5988684a8ad4a4528b31fc29a8e9210a51473351b1214b415d3309aa364844a9555440fe9c89ca5e29a4e4a389229a8e85aa6a2552904b9661666689a92929a2845548529499a1a58827c3a84f95e102a997a5541225148989aa424cc2a897a7a5e8514dc8ad5dd1d0b15544d45893321421c58a5a0ad5dc2c5691332f44d5213349716a5da6e12d4a42c51d38c0aa9b88f14d0ba2964bccb12f44c5352111e94945145054d9b4f41f42a65da7a4ac894bcbd01d45292e28a3c8550c2bb8b32965351107514a4bca6a7626e53459a3a12e0912248e97a4a89796512a11e4dc888b129426eb49192fa4854d09b9532a2484ad2564e53b09ea9a464a4aaa12e2cc24c754742143563f8892952d059a5e272a6a366683f89c9530f44bc851622945e8a917614a2542948f334b547c1929493513e5349793323e23e6684a4894b45350d15a2d48e85e82b51d0752f49a92e2545a82551d23616a948ad11f12a6692d2aa2924289721a0c34a447a6aa692619a166294b4866a9a2b45712a11d14a8d96a2422d52905a85aa5e2ba5a1664749785ad2927a5289984b9661b4ad1555350d2c45348685690d5a44888904bc4f8eab48a4aca534474435354cc9084d49711327c23c45224bd16a5d823c5788eabe1f4b52ba4f496896a1a71a4e5b825c5299609524cb711e052a1a23cb71964482d5292c44a42c53546c4ac10a5e85ea3a2365a88694a58a5e08896625d2f2ec2cc528893344bc2dcb52aa16e2f5110b72144f4950b712f2224794a13e474cb0bb12b047a3a2ed495843999a0b351c2eccd46d1f2fc21a36c0b712f1964bc710f61949f2b454a5a948cd0e64cc8d82b654d2910e5c4ab94326a97a1a529625144b51f1762a227628d290e291b2fa51c286b492f1a54ccbb8a898651d752f4ce9112ba9a8b492a23428e588bb23e6682525b91101952f23d5b1965e8a31522c41532f52f2864442528696e51ca513315b2eccd23e969121628e8e343c10a2b4ad8b54bc13521427c5b87b0855449ea9229a57a36588930b738cd7))
(br 102
(br 135
(br 113
(k 0 0 0x0)
(br 93
(k 10 22 0x51cb7266bf93310e4dc5e8a10ca51c4089d17e23ca4a5e45c6591f1d211b45c4c8cb10d15e438bf0531432644188d946244b70b710d2c44e8c610e2dce956c4d496a861a4ab8cb51cac94927212d51cb5a8230225a664659131115d49c94951c26c408a4a2299a5e2c293850d112928b84d46288899f19649c89945275474647482652d4844849a9472228f8ac88ba5a52499841853cab1bc438af4bc4dd174b489a4225e0c54b511088a5ab29670c550553096aa620ca191f2361534b517292a38a492d4e44b44b52157446c4448989d4b4e906501aa22ba832a9245ca08b58b72ea236a9917514574285392822a87494522e968568a301d9122448896e06216c990f229245c4ca5a6283b9492d51d145096a864e48892f3143a8b112f14345c558cb27427449d43106478588a3a8a8d84b5175b451c2c4ab25a25a54d2f575190af23e49c49d452d24dc5d44747110a2b52d12f5642ae8ea8217a594a188baae5044b45246f2962b51d48445ccb2722425049c87912117cba9d2aa85b8438db917096a6e44c99a5e5b857a3aa989790222e54ca191b18c18c0b63198f32628c9ba5e5cc6f0832260874bc8d8c6a3821d431961bc8b91b3265cc4b48b94523a5d4a35ac0ee2c51917a1e44c95686ab611e26a8d95b15b1212d29a95929226647c908ada5a4dd454442369689d2ac2a629288ab68b8cb043a6626ea39172ce5048995b18529296a5e1734bd5505952d444e90b71332a6bc85190e2ac2fc3152d1995bcc493211154c89a922b68b852cb7266524554813a51d117046c8509a93250a8e618a9aae09e44c30c630af54cb709923699854c99947264ad19686aee4b8564b58854bc0568a3515172b2594aa8b11563660c50cab595f2aca9917226a08c5a5ead83a52d47d210a988c9864e51f14650c6592f4d434646c972e6186a29531961cc32d130872fc36a8e0ad2ac2ad474cc4841b53726651c1dc30c9985117e43a3e13a1d4284485493146d4e92320eac292e1652ac56c4692e156999771332ae97851a2e3226182b6a98bea3a5a25a55c5dd330ea5e461862c9cab65254757453c1dd1f2660b2ad2ab97928e4cc9727232d3544422ead94705f15e28654cabab6232a384d46f44d2f17f097ab6a194121c0cc5591908751d3304c82648991b17d474bc142b691e2b4a198686a7e2de13a1754bc2ad4716f07550c9696ead847851a6e30c8da2e16e63ca3a668e84e90a11a50499a8a23a8f8a197d28a594b091b4d4266a2810e25ca35151708f57c514b72ba16a8e88e9452ac56d2f14730c26ea38af0429864bc8e92e25e288a3aca9aa221495544289fa8a51ce905196216555c2845956950ca5a5e16ea084bc754742148bb4a282a28ab11d0b723a6647927e2b211222650c790874fd6913f5152f0874b422414630d2f13220c8f1964ea8e23699a1a0af25e2dc4b55527e5155b05b9468b88bab21569aa42988dd)
(k 10 22 0x16e5249f89a87510d30a4295523a4b88e8da6191151cad8af0b712f0a55149a825d2f143265692f226a549312ac2ac57a32868978ab02e952bba3a10d1ec9b96207b1dcb74cc1863988e94620c6e88b94a478e913b09d97a2a456897a6a51c9716511a15e978ada3a5584b93525e12e8e9311fc51a22484cb00974348f10d28c659861965ba8e484749122fc16e2824b49a91216e9d87314127443a4205f8875147f16e888989352ce54c13726cb728e4ec9713a17e43a3a2bc4ec5784ba6a09525d1d09c89fa222dc9889715e04ba7e32996a28a2aaa0e252444ccb4d44c4b3a3a2224648e88d28a4e8fe5585b9620445374fcaf28e21c4d44fc9d85715e6591b0250cb13512a2a59b2de1423e93a13abca2213a968750ab05097a2ac9d4644e48d9624b8254b70cb09da225793a2c45109747413f11a8893b14525ca09211fc6d0a0a365a4484b59752366588d9572a64ed3f2c2449868f81ac5949a85b81e96905856f6652d1428893228e2c84853514628e96896a7e9c87914514546c4e8ab2d216e46c2dc9947c21488af28c8584a12328692e13f4446d23a6186194711b0a32ad1908da920e68c9332da1021cd6511b574aa8389194b4971d20a325d210da0c3017c9730c559212652f16e46d0d09b474bf12113f12d0b4a5e284c492d034a5e4caca4850d23e618908bf46c8e8e922404394525e4849c94122e9f95d2aa1568c8be4743697e05f96e274508b11068e9212255b03985b84ca2255812a3b9562243991728c2dc559194347497e20ca531423c578549470e25d44293b15a16e2a644d2f2769c8a985b8af4bd192942dc2dd191442765294710e9f8478cb17c27e23c7b44409daa65ed692dc08509b8ca1e4b9acab49612c45549d0b129462a5e4445945a57b2b62e69f855d4154cbe85ba7613a888a090e9c89784785296e5886b13a272658c552416e2bc658ca444569524b82a45292e11e5581a49995a2243b9960ea224c304795630c7f1111371c5232504974cc445571374e45dd830ab14c4bc39ae623c274448409565184b986578579171862245288894627e47861aa651c47d4121c4bcbb91915356c8f92b0a9a72528b495b256294a4a5a25e4496ea284cd111391410af1e4a39372761375a469232429554b4958895740f2968a284b89d15a5645e8a55a413aa29120f22752d4bd0d139374db)))
(br 141
(br 113
(k 0 0 0x0)
(br 95
(k 9 20 0x3aa7e4e54729a23e54c9ca6a282b88a3a4614547c2d87b2462dc47d3d4444fd2704d54d2228fa5645c9325a3a4093504a991129a0a6a8249a5629ab1a3e4bc8ba420b351d0d01e4450772d4134850a2a422d4751234d5170cb4340ea2b90d0a34d45a88b8964091904d0aa15e4494d27a1195144491a1942429189b27a23cba8911663a82151120428c4887515e112508b34d46f11909a9321328baa616628e8c84b842a2e90a821944d4a104b87754c4851724e5a8428790d2123464b51121948d24c4d42889a82a8914fc5f11921a3689a8910daba88d121194ab2ec27245c2289aa5e2f2ba86d117204524525172d42d4938991122a8498992344d49895609351451465a2e328598af24e3a9762551d059d391630e2a4a460f62923b822ca10ee4ba5e12748cc0a8e0812c23d8b712655c11248d275254d179292292978af2cc5245ac978a4a6a0c311aa48489669e89ea82ad8a4a728b8a093924630c56d2f15b45c28c9ca7a2722dd1f14158c4f52b05049a89945d5b14116a234b32468ea4215d56cc097d28644c5a94511d4852f4744c97514a8b8672724ac9e93313551d4912766445cb1ab247d2d09314950451ca085055724ca48a385d947525234fc2944d4a32ac9684b84990a8f829459a3e4ac9196e1ec0cea6833a5a32a3061ed4d2823029a8a09569c89c93d66c0765b8ea5fc5352b17697a3215b2cce90a492b51cbe97525e28a998c08e92f2584a4a6a25e898a3a9e15630c498a28ea16e598bb2568f8ad9475b428ea2a2e27260c0ab55d3f14a338388ab09924cbb18325e5b8ac851a721d44e4931862dc33ada27e7480b2d189b29656d3916e272c694d050a729f89c8ce55c7b0952da95a7a22e22e51cbb1865343392b4b45241ed7928a2cd1d4441570be9fada18626ab692d51c51d1317f49c5642f9792224f517434c5)
(k 10 24 0x4e417d24c24d192b43aa3e22427a8c88c9374e4c525a54418a4486d09d2cc3155b47449c368a32c405742c8b155c128490da8e91f56c18adb9465141b25697823e9ba7258c9692b23a90828a2ad2f13225ead856d2f4d44dd792de9097518a4f425e464115452c64ac9c8c54f4c69214442653315300bebfa423757725c3b9192be4bc4bc6f06d14203609ca484b05f24c242388de4b98615b444b392f1664cd3708f18624c25d33111514328c52ad1f15718d48d2702b46d186a28ad8920da142a2a5e4cc62a3a5d89a92f096a4e62848d2f0ac92f28a9194127ead8acaa254c49cc32425d93343430c21a485352c44e41162b9629783a8b147c30c4095a25e1064092723e54cbb0974cccb2bca380b327212c569964e90d16a26c518c51390a34742a44d51d27417c570a91d425e6291205f31493028d393153f11e2924e4a396261823c4c8a490aa28ad0994b49c8a289325a2147113d2d44b5350478568b553c126a788f1c55b096ab6978389492cc9c896a62302524a3a6e0c5264505750991c4569390a51d05449ea8a908a5aea4d44d449aee49ccb07125a50c5144793f56c978918acab65256d09d5bcbc82469c88a0c530ca78761022a85189d15a26c498e22965dc258389363a8b54f45e49ca6a29e65a223744f4a88ad95125a4c8518914dc1c5790939326589aa2225a2c4214bd15a1b488851932162ab84c996162444428711e559434bb25c474272474408ae1bc274894f4050a72165111629e89ca4213d31498a3a618089544b10204890f225c9a8ad314624629351522c456a7a618618ad2cd1d063ca48f62b4c558c3151156c63431a264a48a127224d450aa3153d1575bc428aba6a3742649c8598ea3149893547428a88a5a2b212e1e5450ab9452148905d11228a4b9328681dc428931571d49c8655142244b4974d4b789698a4f42c624c8eab64e4511ba9097657a2e09ea6a24c55d6f4749083aa3212b091a7ab795e0b34745f32e1235bd1711d4bc5358309ba7245c9789c8ea0af24c0e28b92e12e4c9271574bc51a3a24e4bc910af10656ab662807517c9706316652444897a9a3395f3143788f1890ee4451d51c2662665693913351c5c44bd474342957513511e8e8932c44882bc9992f47448912254a299611128ea293112250424456a6a4b458858a4226ab18465390b62b43b8a6a2205b244b309c8b654c3b9262725881d424c914654713112e57986126958b19128f824cb59121122649c92d4bc2f44bccb12630c5789bad654c970978b526ab39a32a69184e55b15b48ca495157c2a2c486b2de2729e95b53c44c266a692b3469b89ba4656d4713d1390caad8918c5244514a081baa2bb89194611228a4e4a092ea684b96a28a644a089c96a28a918da9384dd752925441dc97ab69883789a8a7a8a4b8bc8f21469893916a8b813725ea2b4a292a68ca4cc9e99126a0af5f45119147c47c8986294553425cc2b32a69572c65b4ae91d27a23e9a94b56c11257a6e48c30258d5b179474a48ad98a5bc9ea2ea08614664c52642ba9784ca2e4dd4926a96819b26e42aae47c5929247412225d2f23e349172d5210314c68da23ebca9a4d44d49708b48c2bca79414f49989a845a46a3828e428a48aca8e2f4b50c347c55d3d15b4854d0ea2da4e4898baa6260456d214d451c2d5714b52f4646e827a5a945232215532564e45e447d5903ca5e22e9e94531a2421c4c52c626abc89ca3ead89ea9a4b84b9171711dc95a6e15d2922649ca5e2144f51714951430d4d0ea4cc1dc8ba6e9881c4b508b9322325e8b55145248b98a58ca693748c6ea221134bc09eb3a6e2665e44d4ae94551c45d8d13515e0e2c4a3a1414748b89a8655c44b45ea8e1a55e5272255b0852421d4c29354c41c445d371375645152712d189514a09994bc9aa4609aa5ead92312f2baa39454650d2ecb7)))
(br 147
(k 10 23 0xa88db12e50c05685f2726592f11e2ae4e4979669e8a194612d23a11e28d2f15ab789e99650c32c9c92f28e59450d1d14356c968dd51450c6189e8968a1a32ada5e2868ea1a5d829256c710710a48997650c2b25d951434b125c6d8e345ca689c85d8a688e93b18a61891ade504ad2668c88b88b84ec9a965282545452de6195a2868ea4218612e918a52664ed0d10d18a2c48c8224ac92d23c4d56956c998c19572650d12347417a8684c9564f519135232a48dd2ed2f0810894343151928c718db10d5bc348c327213a8e921246464274528755053d119242594a888613a3587149d242464d79990caad84e91213a48ca69392624844494109d4653313d26a5349892d2422429c848c52a1a22c9c93320c5851d2c41662b89923a2b65ac199792ca544599331194742cc86a2e439766595e23230c6d88c8c3264b091347c0a35144752f0a332c9696f2ec1262ac5a89c8cb266a29768c96102ac43a5e4c85099614a28c479268681329c84e58d1471bc28d775bc51d45464b08851134343298a23a484464a29965851f2fc274e905143289ea8211e979762722d4a193b2c499a424d4558812c2374a692d23e08baf2624b0a8a23c9c83149c8b11468b9665dca69231564dd1d0b10c62cc4991f0ea176ad84997e2461668e94d28218628259a3e22e36d4705d8932bd4311f11f22c50c418932565792d23c99a8a17650c498951662fc48c8ba8a2941d45d9629e816ac68c52ec9987f0c50592d452b721664cd1f0950b9a3e5d9260ce295771b60fe23e4999655a3222674855551232146968b992d10a123554b891d2eeab8b99862324859511d0bd50c474af25aa28bba6a14345c908a1ab24d46eaca2ee50c4645956945c45c9ba62375751430b2aae8e9311694d46eac208f2bcb4891050d2d23248445ab617a4849685b5dc56c6195e4b85e822d2125aada4631e21c5d4b492156d311350915a5131ba979761194742b85784d2261dd2f0b4a5e25e9691930c25a61856ca3a5a9785da324ed230912cc5298a17f25a2264893b25650cc52fc6d851ca50dd26448432a3215a3f9330ce2ac4b8911332324996912311e0865e8911622325e49e8b1123097664991591e52f03a9350a20beb491955c4bcad0852f5311ba5d822c93132166588dd1a41572c456a660ea24d1d2a4cb434b7)
(br 150
(k 10 23 0x4744c85495a4e430ce90bd15a8c8908911d29f8618514ab93a658b514a14a49a7a28c6745251d16a23a518a98cb21432c4786516a28c4bc854642a64bd191124dcb2aea2ae4bc4bd191462245153d2a2868918899321a4464932b426a8e847a7a4dd390264b4ab64e45704f2ae09e4655b2721e49d2ea1194d4390392d49ea225d81422b4434a34bcbb1662424e92f0b21fc509371025d8b5019232ac848cbb4e43d89b14a186434a30bb2cd113145bc18c9a913186978379394742b41bd2f18a5989a8c514a8696238c2a48c92117650432c6d95a18636d39099899a326588909988132cad1553143153914307f2cc16c2d28691156c871115141324b95618a50c5984ea229089e855c9756c56d2130c15956ca2a1a22262a4611921c4c889111564a4a665d86585bd1956ccc9652c25151d2a20b28f8514972ae2948e8ab8972a423ea48ee4e42143fa3208a1a50d36d2f0ac8ad97613a2ec56cc51394f452a22176555210a9474a891f4bc99a6e119444314264b482756919b4649e862ae2888485552c6ac9492ec8eab61453368889318a4ac9e91d152b28628629769c817a59a5e30d5104848e986978a318a4f42c92b2c410e978bb93930d1f05997613a0a64b8b321c5485d93215a618598de1ec5288c91d2c417633aa4a3a4bc9e91265a2e38caf055d494744cd2128e4d474849853c214a994f25d652ec03f9326192e4cc54c13d6f2ec3d98a295110569761866293b0c54745885da62224af04ba2254c9594d1661fca39351d20a92c51d2a22244991e05695b15e2ccc5152176988a527a88855d115642bd3b4344349e81224b88e8af2c45283fa2621a919b6ab8529231842ac869454cc36c408ab28c4354b08e93936c8c88c8af2668698a0af30c909120b1434aa86283149943569133484cc8b7a720e28994911347416a4849c8bd1592c41c91d5948994910d4f42d4559354640590f28690a4e4132428ab444a491d2322921898a5449704dc57ad204795e28d590652455b2261775a44b9328685e90224221caca46474a491237a4654d2ed2f0b1097855a465343fa662cc479b611ea58c31121864b83149726a5d93709b92e4cc55cab06b58ca5a2626e7482ad3525e15a47a428f84c51d1d21ac57919040aae48c9092f2222bcc527a23a3a44991e1391023a48ca3e2bc7f21a0b2588a30610992046289ca3a0862d5212322de2224bc618115570854449793227ab4861a324b8428594c50d03c92325cb4858a3212e65847a624e465015e61a5eac95126244c908cb121264a48a4a3a449768b96e286049a6651c55a2228e9589e91348c54c26511434a0919086955166234a6aca25c91889a7a4848e85aa32978439122424bc27aa284689596a59a2227a918979121124f50d45c22e51851517474558e9544bb0ab8bb0811574e5532c227255c4f4194aba72a98a99d2043a66bf95b5853f12f29e2a6ada8e28e95a222924451d00b251a7e2cc1647b2ac5ba3205d8e95fc9e9192b6889212c65544892b23a5b4a4a8a0b296917c898892329783d899828cbb16910aa3a5e2f9135fcb192b43429244422688a723a48112f2228684095e8b98a23223a464cb2464bca68e90cb08f46452c8ca5e256908e954c4bd6f11d44cb083f8bb23a2ccab47cbf)
(k 10 24 0xa50ae234934f44c8a90f62345291d2745e9962d4b189b0749111cc2a49317a23c4bc8e93a6189a96223a518a881bc618ad54430d1f1ba4f48f0ca0fe28a2d28893523c9c92f143194194cb1ba9f80fa4ca2226a0ea9ea722244752f09322621ccb0a195aa893a5d85d89c9110a22249d0bb2b65449794613a5988c8ca62a2e2ac972660b3aa63752f2a23149b825c1ecad4f427a4442b53550c44430d454e456cb29392a6979760931865698a8b897a660852ec5349c95a23c4c856a32186186889661761868ca5e0bb0dd4e55706e976478a9ad60c35152f45d1f1172325182c89d22e0fe1ec4c8a52b441810e4c88a194594850d2132379760992ed51088a5e9988b9121761768c85d906589962aa2c42722244d52f15a8b8ab15b25e9b97622e6293316a8e843815a24630c8f23aad81d55b264ca84392313230d85156979452225d8930c3314a893d434af11304484493907f58d4b08b24c58a3e6580865451f222478930ce434c311d23e1192c486986578a305943d91d30e559531fc8692f0b12bc5188b4cc1328684f4a796f4dcb28ce15b53ca899910c9988b09708b4444c88f28219454c9aa324c4448dd47c15523a869652a64586723e4cd2f054c515435448f8862a2338dd27a8b82b64c888a6e45c75030d2f2648892b5942223aa7a1320ca30c2652f19628a26a4ca86ad84c90d4f4a69121325953309926a22e32a3e0854648689a8dd15b474a684c84490a3750d025d2f56c9991f2468caaa12f23a86aca5880e23a9324649a91106d45c8f8dd0691451d425d65194ad2bcbb04dd11088a6e9184dd57224a69761941951d23e1514dd1311f26625e55a3215b23aa2a2e6296e28628a11e888a2a5e2ac11e88aee59c2224f499434bb10d2244444e45352f1765586505f43456d1d13912e8998a11e0652224e4a5a8a468992c61463983695e3151703b93232c32c6712e1165b84785794a25c5da221322dc2ad1119611154ca0a7a2484993f1112ac998ae1492cc6509318612e748525112ac3a44d12a156658e614b27215eb1a8a27e2bcbb45c4e51347cbf)))))
(br 135
(br 90
(br 113
(k 0 0 0x0)
(br 109
(k 0 0 0x0)
(br 116
(k 6 15 0x8892f4a55308f5942686921c21cb12ec4449f05d4844dca39560b72c42fa5263c3894902d23e21497a4215b21c4da222225e97617d2ec21d1117a07121c8995622290a7e1422f49d25c2c47b4b4528d5)
(br 103
(k 10 20 0x54c898ab96e50d3503d83d87346c5d85b8c8aa6ab8831654bca1a6a5682142e93546c4189aa26172a18a50830872b420c3290a2b6899432dd2d1ba0720ee2964d55722e2e8c917d1350a144c9b94716747cad850d35242bc8bea629c85d88712e5483392d1391ec9d8584af0e45594723e5c83b89f10e2bc1dc9d11a6495a22654c192a98ae15326e2b8832269c8a9aae09ea189497607115a908b117e28ab09130a112eba8549491493252f0198c954ca4a523280951ac630a14cd6307b06b2844ba262bd1b08b04aa7644c7709752444d2d23e0f25782a2a1876489565b84d477142296284830a955c1cd1f3551d157096a6a4b89789a8b9a5226a8d824956ba88d9290834b462855a3a2e8948ba95625e4a55d2da2048d8e25b84d48f88e95e102968a113546cb70e62745c9454e41934bd5325605cb424c52f4d413a97ade1565b84e9774a44cc9692119245c55cb75144bc9aa7216e16e9789d99252c8f89d87b2bc4b48f85596e2bc5d0b726209d4b52f2729aa3a25e44c4cca391f15e9aa3604893a15e408ab252418329571223998a568a59812ae1065096f3551903d81f87b4749f13a2b427c9514a2ce3f80c28e89d0da3747b10e25a5686b0ee4b825c7b55c1352ac792dc2f97710e355191196241aa3caf21244644a92110e4b8968971a45948e92d2bc0624387b0ea1aabc9721214b55920c23a3d896aae12e27483083374558c60e61924a81cc71038a6a9089096e4b4ab014d6718c3b92121c023aee2991759c9687114c8e95b2923752115496929256374988ab9371ba9a89ba92318458971421782e8ee26a358f611d18cc18ae921047514458dd1aa3d8af06309711c5784308c1ec2f52c4845687d1545855d1ba27659d2d0876346aa5223acc8948dd6244d46aaf202aa3a4c49aaf23c8aea924184a52d1295143a97912d1451e565565630969062145b8dd2ec66410a4fa5a25a97856b12574296b88a5ade3665f92115f66c9d8318434bc2ac4e4af60d1d1215e425e5855d51c342b091b4d4554dd11d2aa4d4d51392624dc978b393706495e97873097a6e4e5992c64fc4bd17262a283c9aa2f26e88ca5a28a5f9595954300f64384390612f5e4952b458c7d2962fc1f5752929a86d02e44a8f64bc6aa6a2924e58d13928aa593a0832b4c51451435746a9752b2be831ead90e09a4ec41ab209a5f8a28be2b24a53707b252274b911917218421ca92b52d0690f616550c968c9a725dcad84f8f62ac38a325bc64939152a2ace12a50c5d09d04e8af156b38f63c8274870e60f64a84e8952e45745795aa58a596e29651ca19452722c29aa5e14746c1d4b92fd1d05647b254dd4cd11)
(k 9 24 0x22ca991b07b23a23a2668d87d11d22c8c89b2dcaa897856c9711626ca391746d2d04d5171ec7311d05b91626c6309f1cc8f2c407b2c4a1a3a6a825c5b8f6888a305193e10a46c2dc1949f4442228d9464b88d8a31cc13e9f88716e4d98a0a312d51cab84bcac94f2ee1dc9f4445f1112520bba2209b23c99a5e518ad2a61cca191317e9690e2228b814721c5591744497a5aa282f84449f25e4dd3516b26a57c9c95315a1cca190e1468ba4228a09f1569693516d4bc27d1b17c5698a10e2229a92d0a1956242156969470a2a5a8cad65191312911b0872b44e8712a223d1d05252f0851429ca8e45c4e5294b4ac85449c84910a5187111d23c6290208d0b290e17c5589f4b427d1d28ca584f97e15367d2f4444bc464a488b0694b454d1f474428ba97a0e24dc9c98a23aa288c94345c4bc8e84b444b70b71172ae9682e52d4442dd2f14b4752156c2141c851a5e13546c9b94925e5b88d86917221c979172b426a2481465b92f0a345d8313e0adb6696b3226aa9828c390925ea5212d27c418a98a321cb94444d43069488996e0625ca5e25e4785b95a0a117a949892f255d1b04909d2e5114757725c26e8b97728c5f8b12e650c89ab64d49995f13905dd834b4a5a222f5472a22a216e50cb2a2e4e5211114a412946ca1a6aae825ac197529688939266aa817d514bc1561162424182b93623cb71b424252c5889b29ea19130be4385588117a1363488d0ae18c1dc5b98f0c6439461392225193e2fc10e1cc5e85706614c8f22e0e64f8632264cc21c17a8893e2fc9992928c5112d15a17a8b81251b2525b8248139722748d93e2864784f8b111e5592e8e88d88f9294d49c8a58b2a5a2fd1125ea2a62374bb)))))
(br 87
(br 110
(k 5 11 0x888444cf097a1a94996244444db0a193150c9a822906b299e2c4949452a69c8e3)
(br 134
(k 9 25 0x909570ad162679331865b854cbb50cad18638c2e86796236c5f90a19e3084282d241a86908f22b21572dd2d5841512254327e48830c4d99e548048aae5dad212154d5b2624a49996e17cbd06d8ab55c20cab91756c398c52662fc948e32942045944099e56c6493a0851430ea908612c236c4895a1fc4e8c31124a4588a517e3d805caa25684eab65d8852661e4448bf162a19320da28615aa98c32dc2ed6114a274589291c6478c88cf26222ea584f99236c9085f8db09d15f2a52922e152679432425285453529636d750b99511b6398294cf20c5daae167584678972426184e9432ae252504cf1612526d95a6581126293350c27493a5255c314bf1b60da5b8e328c15a4282aca910a2666587108709b25a998a990a51421c5953350cad09690a418b2986678418a922467454821883214b104fc4186f2bab28da4d4988378cf2140d667a8a28a2649888625cbb0f206125c224a52442ba49ca58974cc0ee998860ba5d8b1029ab63b92729625a5d8870771ec2183d896a82679194cc99119176a989990607b4cc14c41899a6a6795a23c294a982ba5294b192659754cd2909892727ca3043a6a4a46498629612d4cc9736c9d0bb12d16e448750a32c456c790db274bd0a310a25c949332b60874b4cf0972ec4cc2d2464971612252d14a5b98a0830830b154d5b1532862b4c52ec528bf09b10a5dc16e56906274c18368ad1562a44c8cb2865284d9926789495b196b980c5214b713228656976294658298c195920c6499e5cc431462b22525b8c930d211c69783151726a20c558314b10c5484c31171868e84e9961769780d6a890628230c8b93525e628a31625b88b97e294274ba9590d609b89b8e6ad82947358cbc8b7505211864bccf025e3c99ebb86796e4dc2b56714127e14a5891d0811e4cb14618a5fa6638d1b)
(k 10 25 0x52c5f8719462dc3892f08511b09133c4493f13f3242dca513a3684d0bf0852ecbd4842042544b88730c2f46181bcbd2248508719c4a4c194617a5b8a508704eafa4a8618d60712743d33c28c6197e8881c51111112123e544ae9122228d8be96d4fcc309719e8c85b51110e5d8e30b49b6554328c92d29483da6655c979432741ecbf16e23e5d8989110e223628ca192f2664ea3223e11946c949862365d93116e28ca192f0b75952113317309518a554c30ce1ec46cbf1469089096e4a5512f411f112d897a2149889a11125232ca893a0854a45188f84d93125e5642248f2ec5b9432f52104497648838c9d17a2451917411b47cbd1c652a6a1431212b69c8690678b7484485552c214a979374a42944a49709b039274cf44433cbb85b821ccf13e1a45b93b20d451868c98a568a90b1046c8526a55c1a865564588112ad919444a2844a52594a8a5e5d8948ad8650baa360d48892e2229f841a62594bb23e90810a889274a4619432a247cbf146222184214a336c04286556c949124c4bb1314cc8f96e38c30c264948832322949a844535020c9d4456508c8f630ccd96b4a4a88a295b2a2abace2dcba85ca8654ca099e1060cc1768888c96e358c314a232222152b288ca5243861a6e6784a45549d33c5d2a297825243850c972dc9f82e88345cbb23e1ec2529f98629410e2982d84d30cad84d96e2942b64a52f186418a09290e656ccb137106888e484d14132cc084d45d3025c88daa62ae41ac6342634515111855049aa8667a4228c1cc21c6d1112663088899e0ca25c851351334fca303d83992e65899a6a4e8c336c7195a22230228c6041629492e90b0652446d1f2724fc25d1904645b5391694a5114bc2ac8d84b9432b42b44ea220f20e64391b225212ec1565188f98621cbf09122252846420cb72929093909095a5849c82b48327218445a2221487121104484790852c4cf3152d02245553318352c9093a1d45b8b123ead8ad0a2a2232c4843296e0e23a82249919623c5e840911196218b709d5dc11852d432b49984d45b90e2045889a93a418c325cbb05d44bc61a5212f25c589374cc8f921274cb17e3d88884cca893a25e9c8b725c20cad17e4a85691f1624cc2d6588ea48447c589862a2328b70569432e6978c313e2dc5940de3695a13a8d83696e3282b45d5434bc32cb125a1e4552ec17630c5693a47c90a6a0cb0c347c9993a2dc3c92125430c8897a2fd3103581e4a5ab6079122ada425b8bf0b71742883595a5d85f0ab28c6198a1514d4484cda2219c1244e420c20c674443884f98615c2a4ab1624a8418f6658a8975062494aeabe84192f584cb2721bc56ca19334445d12106f0f63b83d8972e48888926464820c13e41ace1cc5d8c34443395305305520c618bb4bc4a90e00c2c18de0a64f9062a49d0d61670a21993607520c3691b16ea985488330c106378c32440a2418418771861371eca917613930caf84e8b960c9484eb384a9224385ec3b0a92a60e620d170872449506490e4449f054a2e27c6b52c174544548998c24e53516e11121c6d0889392748c92a0a92dc9a8d62b64a44a9220d664a5e2a220c26c56c56d751ec26c9515d4ec9aa860862a225c9c9063249a96360cb289b8bbab6a989791b4a44e43788325261a425681120ca4187527c554712ba2542557b0711dd1103789925cae84c9864c44447b2365448fa6a13e264c91e44a42440e2624568c24e5212964a4b70e616e8d844a220e630c2543c92f2363893a6299e38d1d)))
(br 110
(k 0 0 0x0)
(br 134
(k 10 21 0x910970a094654ca5922628518c52145484b5411b414642a622622a4ad1533062a444a261526788c84784b95a146ab84794218a2a58145c1461bcb991310e429862ac5f845c9d27c0972144f9464c844959262122a88a92dc10a5184e85895a8b85496e3b825c4492213713725d450e22248990a5e8504bd18690818aa3b0a28e5ad652a6654ba95528a28e4cc38d3f4d52d0484a92b44e851cad172968568e2264cf50c18c5b8ad89d28c898e314527e54c5149711222e628cf1c60cf23433cae86f0a0aba4d46793e262d882fb4a25c9d19117f2344cd412b25a4275375142249fb022ae1957505baea2ea379ab485652142a42a4ad1650ab91e1e48c91d146ba8a908f2e6a285692e4e84e98a50821d5b1060de6181757525220ca318a2da4dc9884192e2ea20c7196523a4785954112490a8a28a10e25c899331e4b71212b4bd09492e13213262a6a2dc6a5652142e8628da17f2ca62862a262e4890992fc2248f5a4133264972341dc2a425c9d1945184b98a2c25b81324e8629464b8b709f16e264892155b09f26a04d27456ca09332149917e2a65ccad94323c71832a522d2504b29293153f061a7e15754c1c57311950c998b90b744c972b410a568890ba0b12dc1525690a26425aca09951c4093a1832145dc9d13655c464ac9472645baaa04cac24e8b717251c8ca6a67825c1564b9452b44782d29492e204a32440e24793a18a3c82248f17416421c7916e2c44e88908927c4d45f08918625cbb91e42821db112e11e2424a47118a28c9aaea06f0a34d49f12e2b4898c311242a7e5ea5a9783a85ba8a16e48833c9b0cf62ca791317e2dc851511511515cd350a8a6a0cf274418912158515b2e620c5f93751428a2145faae468a2b020c915a4889d314a107716e4bd2114509712f0b119ed090a0ee4491a2822ea2e8810a396b5a545274061a264bc9d5a4584a894726e2dccf1c69a85045051317e4bc9089a8f2b486d23262a5a01e4852264f8a101d55b28a5b9220f24e81cd5b23c890448e323c568b70a3aea31427c51a8a2829090a28813c890852263c8429132dc44c2c94609e16435083464464ad25cbd46c4a413a519330545135a427d6b25c36a8e1132745684b5134fc8ba5e18c27cb709722ebb85ad270be5dd5b08b88ba8a42851a5e25a5b8750852b44bc235172a450d2108f058513286a393e146b58632753105f01949d0ad214468ee1bc3f89744c399572d618c90818cb58be41815a2147744c4d49711620c3196b0632354333ccb)
(br 142
(k 10 21 0x468ca14514226ccf11619624248437aca28aa38ca28a3084caa230a58a5a44497262025a4bab6328cf595391b41d232aaa177196949512262ee1c88f1022dc16e1948c88b88725a3a54525d5b1390aaa529684c85baaaa8897a361962e99e4882448c99e9a8749111d4194186132898fe21c1d49b0aa6788f0a222ca901bc0ca5143724e28a3b93e09f44452d2f0813a48756c890ea4d42aa0a23a90e0b68b8a3a6a05145ccb08d26a2c46486d1dc284c30b122c5440ee658aa0e947c6508f1963a4908ea4fa620408e928a13e658a11542042b4770e932c750550e91d4cba220ad1dc658ca0871565688f13232ca2a8ead93513712d5544f8ab18614925a55d6b19447c97a6a1964d54709a9421c63b8cb45d3112d11327c4bc870508aa1d5530ca13e9a83889911e26665a8e1968b86f0e92ad7725c4e422252c23e888a130c17162ab85484653305b2651107712c4445d0992261374b45b29222238a6a1331654b53528a2684d519222124948a928464a5e25e15528a0ee8c8b90a69685ca5e568712920e248427d2f4442c444d392854314307744c2269994311a51c9705f20ccb0990a10ee9a87112125e8884d51316265a366793a0e90cb1d24e8a296e12e4b479097a521e5210748ca32c8895d25a1c41a84baca1d4895dc27454555074a4212e3a54501c5554842751b1413a48905552f4a4a48aa9653a52d19446ca886593a0e29689495a3a4274248712362b4224e90b71d23c8ca25a2a88a08f1d24b86590228aa383696e13e448eaad9350650aa93a7491115a15a3684e8e915a444751110ca3c84ea6a9881455d454d5525d770490e204d46c52d431961554504914227c6589d1d55b26a0bb92eaa821d29514899212b4912f40b715a4844c85b054521624bd23e44425e8893a132122948610f24452d5dc9717e4e422613e51899222236748968f216e2443c84f8ee909124e44e49b88b85ba5e28c9107122c4b4ad0a305b922508bd46c2f4077245394b4610b715a4e44c8c6a5a90911099090aa625ea5a224e92e28e12e519111422acbf56cc5)
(k 10 23 0x24209746d5b1112429f84dc970e2308389120e23c897a7e464b78be4449394322e4dc288214e90854848909928610e484852361dc2152f25c5093a0be2685f4a304110e428da1214447484ba325f812927d112924649c8be50c48428a4291b264484a32c20ad90a97a720a30be20c5089915c408ab042a424ea2205b2524e43684f90a888e24b8908388a312146c972922644449f22417c17c9ba520de2fc893a52d11908c92e25a9094625aaa851d2d3a55d0b68a10f24b97d2d23a48c847d21065222d68205112c2b284a455a420854bd6512f2428883689b9531654a455a4244ca4aee4b85dca35f474a5a5b846c25e9692915650cba911484a29391225b425a5193ab4919046d2127c8b91908c8be50c872229f855c2dd1f484a484bc4bd2d2265b4a2ad25244b52921450812f2652d2ba55d690b7096ad24bc99214484a309695717d3f464164214610710d62144393a23e137132b4a5a464a48b4a723ea224ba6a22233c2e9311223a4548b71110871114fc6d0cf09d25c1bd99111264ac91948427e464978da2a9311213a5451312a650c48416e90a5e2c44e86849d174caaaa0b748467aca44c129594b124219e97a32226554e91942ca2e49b8c316e2c44191e0a99592dd7d1d2464978978b6a8e5041a5211d2b280845c86921d1125c51c888908970a3445170a8a425b9414c4047a325b8e313a18c970b11bc2751118620421c4ba7e2282d8870c316e908b122667888821d111431c63791325c6185c99e2048d214129444a3939111272978c09274642342b890a2225297a8a16e13f4e44c89093a88a6e16e8992e62810a4dc4c91f21c3089b9364b89103088b93a4cca38b70cb4a46285511f08726cdca320872751125c4a42a8a890e2043e8a10871721655b5191215149c92927415418445444cf0898591212e49492e2041bcdca3210e4bc67a221462046188727e2e48f214264a94b498a6a5682149d1462b42ba4e91729609d444c316228a9491f23c558519292dc4895109f8a8ad24445d51f25c45c558ee016e5158320d5125c25ca313a2a2618ab4c45444184bcc317c8c88da5214414c2acc32864491e9084b92902b48f48412eb2a321750813a48f15a18555194514988970c28885684793a11e12e978889d22a84ba2e3b8252a295a0de30d110a32422b44844642252944420cad5148f08924e5241bc6d3a4450568e91942a96e06f0c323d2f025cc34bd2108f1dc318618972328b83799612e0ba909d212e5049496e25e22e4b89896e0de4683c98614699a22428554b69755a4948274214b125d191472521124a497445354b428c226a896e11248511085242948274974640654bc4bc851512b6ab9314842dc38c568b72ca2aa38a5e8c83682c92e10a30830a622245ba229690e14512944421c215114645144912114c15c94888a5a28a8c83e95651825ead88b27e44d1926e2528895a4b80ca12e55a425b9126281c55445ccceaea4a4b6a36908baa5e50c1e51105d46509d314711221215d4275112621a85d5210baa429794726a0f25b91312150cd88485690975b4aca2232c1c69784ba364c454ca1959262d8911464851210974445b9d2968485111850ca4642890a2242746148c83ca4213f4a44e91e26c4490a96825c2745f122518b711210a4398a0978be6285253f48417d6d2323884448512d2224e9d2a284b93128626a129484b6aea6152d04ba6a62862a8a12f2360b14b5b1214ce8c50c5514c4a320cb2da4c4949214d51104ba5a74aba09f9465045ba8a1e4988a2a320a33144453f2629088884b83288f22498a421541c4911192622244b93a12112e97851d3f16925cb79312b24a51112132c28cb72152d09b95118a969273a55527cbd))))))
(br 110
(k 0 0 0x0)
(br 107
(k 9 20 0x13514126a4f55716d5243484688112f2dcc50a490a57827a508b266444d692b422e1bc5b89125e4c97316e25ea4aa20995448d08d25e618a699e1325c888867a9a55ca4ab64284b93f2322bcb48991725693d514124524a888d2445c87d1623155d0a390a085514628ad544888c20268c35348503d4f42e91d0da2343e8f20632b62dc1b4a119e4283684694210a30a509121122aaa21e41c80ca12f1b4572645c84c9862348508533c4d04d0f2146a488f16e1465c80ca4b87306328c3f90a4c96210a3082c4146978bf0895bc990a133c851f428c2244c94244430a7a1170de1465b88911a11e6185791333c348618269325345b8895248527a488558b711a14c339110b75642449931425c898cf0ab0acab6a6826a4633c6d031ab244c8517256a5a1721721724b90a123122429864748694d0c64d448ca696e2ac67aae153525171234bc2da2ee3e90d21433d2d4dc15e4b5370ee1a4ad54407918ca327e11725e30c9912313516d4b52f12d45c9f9621325b8cf0a492e3b8912144443b9560d22642ac4d1594dc214b92b55b48427e27e9185f23c3f8bf1530464b71dca295348c2ac8b2560be9fa5e25e0be3b92e057057525231728b82dc1022c45f15626c1fa4625d2f05dcb71b56f22e3181744dc7523c348b712e4742148d12d08d524b108b11e5584691910a124b4869172444ad33cb5)
(br 98
(k 10 22 0x44a2227a5e27e4dc1944c92e4f41125e82792e8882c9111dd2108cace4f42ad373a412e4d49b89a966604a489195b13d2127e31a4b425cbd4f416696a5e14f0964b8513025243688956c9fa424f47f09709d4f453cac96a14625d2d4441ac28c1fc4fab29687912d27497a1a16608353c5e9110992843889e0851329085989728c484428ce3563593e08328c3c83c93213e4287e07527e908a115a242ab856cc192e2d4ab84b9668884286b4343c8fea284f84b86d13a2f49e84fa1a20ca315a13e352908b521a4b5111dc0631290e25187956c9727214f25a4f9660fe1e49907909f2448947517027496a1a47456848c49838a3a4b88328d171563a52704649322e4bc4f90a4f427c27c418ab4bc4993a04193a092558931c46704990a2e89109ca5e24c2b95a06718609727e48c8545c8e864a224983aa5e093093215170bd1863a8ae232444488890d64f89b9569095e0fe2be2bc6d0718ee2f89f0b512114d434968da17a090a5aa68daa489693956c465134bc09eaa68984d8f2a685d26a8f89792d4dc4d458c6055b4844854f25224214d4dd1d252a28ada221512b69b90a122475471372b6444a6a5a28e06d4352d2a226a29acda422429589083c92d56c5085547415e278692261e43a9229782e9452264f427a2ea520f29691147c8913909b9211450ec4844c92f20d5b22409f56d4512225a2bd514351707129220c4591314917328e4742142d2923188889ec789091122630c9f17c05a17b2e0a123a96ace36652cbd0c4a3a4e48c842997444614bc1069795e0a130c4f9132a62bc9388b106142184a58bd18d4f09087606524c508af0da27851a5e1268985e88214631e27a2225e3c82ee90a3a28a4e48ea8209f28d111112424752f18d3712107127a209492328f809eada9e4dc9789f15e8b92e27a10a244af2be28c4848888ea1a1224448c88890d48456490a5ac893911d0bca3a4b5b719228ea993956c4341d89b09a0d62bc2e9064584892d2324844b4851194d4d5a929789a93d07768c2bd0d22253d3703b831a42a78831112424e45a8d628cafa2e9196e09aa42246226ab91165c948ae19c56c272be27c55d2f0ab92627c7714f222434ab91d61c272515190499234fca112b26a5b4a6a2226a4452d13f4342451d51c4b42b89fa8e5583024fa325cc5795725a25e8692123a23a9183086d2ac48c51d2924d6705055324c648810931a44692f044ace2cca393e2ad1f09302d4a3166918ab4740249122cc4b92f244a327c5048514722686a4e1320b34745188e8924a45a86d24c23a2d54915b1269693e1492342ce91a5a42859a1a038a9e26c9711215e59853c7124d1145cbf)
(br 90
(k 10 22 0xa32422b83252f1492628f88fa422622b8692dc09225c908598f28892927c4a4262aea5e8c85ba4e3a4316b899b2725849e913131292136484b71751c4a88b34849f27252c9593d45c13e9785d15a19cab94b24616e2a22b267867ade14933d2966c2461b867aa222c2fafe4ad2153c27c3ba8e16b2dcbb85b8b34bca985b8c60da558930672ae67a3e1172dc5c9312b617c59a6e1462842c48f23e9381accf03f8d633c9789f45c5884994644c9389087126e2528b851a5e44cb725c23c2b4cf1261474a4256a3a4e34229a5899b28e4a52f26225e679212dd1912725e13e518cf0ba88545c10a2c51748c978499469097e1131a40e2484b711a9784b93e28e958bf17a0bd0cf0e52914219e3c838ad265c9c8269522e51709d272664184a90b35645c85f4dd111771664dc939d296825e8b84e88533c2449f11f2b451859cbf246b9a422841e46497a5241629085c95933c544a31172c65f9474b49384f92104d5243e93d17a25e9693722e226244958bd29a4f51f12123e2c49713722e9188f99e5b854c9708fa425b93f0b722e6788f97e51c939494a413d25e51d1707217c9f11715b1314f52f29a12e17d1f2565b84b85f4fc2924f95325644cb31212ae2ee2cd2f226678ab97e88855c48c62c9892d17c678bd2dd2f2c615933c514b726251c59a3e0b158c970a399e898679574fc4f4a311112d2224f91f12d33cbf46459c2fc9b93f1364b95728e48c938b33a53509715b24c28c4b4144bf09319218c9b94698823c9c8a127cb305715323c4f84b1260d25c92e0da076598ba8b823c17c691492f49f12633816617c9f17a518e20728884995a48c5582628b95b22659c2f841aee51c56c9e9332261b5372a6c792304855b45c4c5532ae5dca384f8a317c12e9e832962939235bc4a47193d28e64c9b96b22654c5249ba621624dd4d1132a62f84baee16749d2353c0da93898a2e1574dc5f12748d5f0ab93627c488a48a925a0da4582f93e3484185b4831dc4f9460be2a24e53115348c9b89194d7041062f946508a98ada628884d891129284558408c24f44f87515148cbd0b113e2f42083194245c1f4409462ae8892e9796e09092d24c3ba2e17c25c1dd171425684bae657c5252f0651c460cbba2213d24c1d51106e1a4444970911dc898ad51c0971c43b8ad4444989c97514257449b1e126968969629b814f62c909635243c87123c5688884795224d370ad1a423cc9047a2e4442f972ab8b094b2ee0e212e5fa8e093525171210d25c86651144c2660eaa393d4445692d08f2852f19c18c2924e54f2ea55c4ad4726e5153d14f0e24dca4a422924dd2f08f15624c388f20908ee4983b44c116548a12c4b733d1d)
(br 94
(k 10 18 0x4e84848907525c484b30aaa2874a6e514225632b20975d53115969c5a4afaee13a5989ea66909472329a81d219c3b9375d4599452624f52128e10a99a5a121196ba91928a4888691109e4749e86b0a5a8a0dc32424a7a4e8b10a293a214a301c4b35149a8cb10a488488610f230c23c3a9112cc19ca31354c4224854844bc2c52d2de2229e8c48b15440a32145892d11210a3ca1aac89ea920b496d4d55b1354f44b41d53d515211350bfa6a29220c9793f51453ccb485290478910f232c750a489229e5689f5151d25d17027d3517513a4b50d0389664c4474975142c632c478830e28690a8ba4e04f8ceb383689e871514214388b3245270478832929792e12f23d5f1231862424748f0ae246498a8956ab8918544850852524f54526697a9e07555c55d4510a29220c974440ea4186524e25c4995a2964bcb789aa7a0b4ab69a866d692c6b689a9924a44bd2d1315241d4634851922b69a963515210418b1224214388831e464a1a04987620c8f0e28ea2e12621a23226686a8a27a27a8b9334d44d5271c426a7e1214f413d4d5170b318624c55a8a478ac95a21448442ade25e5244bd2d544475272669b81c48512f2522b42b62ac774d52126e1564bd3d02753d514b4a228f95e1352261e4890914a4ca86d27a12f10a9aaa223a3a82bc3491222e4891915b45c8e91f5d48c90d1d40d5310890d26587122e504b68b6a6e4653521a4289ba4627a47c968da2b64749991f1354b49492b21a97a4212e26aa88a8a464c455026a4f90a4492923a09083712f25d7517543448557232428545216552d1351243684b8ea32814628e978794b4851571949e863d5927a51c6492f22247c949194d48eb0a11714927a97a5a0f29a92708512f22428ca889210a2a8c94348f8969274642b51d07913e08a4dd2f13c214246a499d2323296d16d2621d49aaa22a28689b9174f4184369192b52109391210c9e84f24648429a8e8a4a42978908388f29b91f12125a4643a88523e368a68478924a48f9190491d45688525c91514b7)
(k 10 22 0xc69331691174a450448ca919e2262ee30cb3ab64bca191f4a58505956422c535752e45d5a5484ca8479460cf2dcb105352f2dc6193146474811a4bc578c345c5b94d12f0766791f4a411a6797216e4bc28e9499e888369512644f490888a5eac96906b464518e95141262bc970589514bc4bd2124e06b2824b89147c918a92dc45c8f96615b0ccac8b916e50c8c8a11375449994703fa429785ca522528988b84ea5e8899e9a8574ab99e49c8b85783b99e1571bc9303795e8b97348429eab83a9114dc4ac32c5ca9e2421964bd793322e499a6e51c4f24e06f022a5a949392f24f42f267aae90a2e0ee15e9792b2ce12d4bcad96e152245270ad8cf4b5171ac518e9514122a28e9117143245390b322e04ca42328a12722e4cf157242505310508af24c512a418458a5a9a82cc1464f86489732d4f14f1bd4531e196af96f0cb28a3241dc971429786592f2ae524618991921bc4984b8332be9a8a123c514ab8a11963a81bd2f1964442ea22ea88c7a86908a88c1a5eab8ab864a429e8e30ab4cd3512f222a788b9351511514d45592d55d2705748b85ca5a9a93956c939334dc26a194790970b311e3c8378570da35a2e09e244c88bb8ca55c45d2b0f21669ba5ea295e0ba44c3c82ea420625c46f14222e9c8ad8cb2bc0de9b971444444aba5e2a2b980dd2f15d0b15455713744c5dcaba7a27a2ee2e44b95f12d31e9b8bca220792a2505a9262ab8c956c9ca4228e2724bc3c8ee4849e9574cd3513916225e998991133249e84d53315211a4c8ea12f544651544aca4832d5b1376048892d06f524195294841429b94958453c6453725e11756c7952c1e44c8908791d42a8ad04f32d3d514cf2745fa3a0ae29e2781283ca221ac51449ccb124588969461124893e19655d3f12f13e12e888de17213e2844f557126a88a9049996444ab8a15148f01bc9148c4f855d35135514b7856c990ea1c4265450a28f22a4649964b53d45c0f28b90a142a28a2992464c2a7a0b0a8a9ead24b432848a6a5bc428658854cc71a5e08baae9a86d2c456d212bc1424294d03aa8a12e9989994555c368f20862782e8429111d45d465957114329950adaae4b48e9111924bd454842646583e8ad94123c3b86714514725eab9963a88c8e20ba2aa7a0a1124bc83c8a94f454d4509717f51c198a389e25eab897a7e545334d42844289fa6a3245d49b8a089aa22a38970c2a82a8ad22ea968658c91b490a261962149a92d2425899e2a225a5f95d24215b484979130fe4b4cf0bf0a110a679110b308533ca90bf12f33d2d04999e90aea19e15745d5117525a1cd2124e2a25d49697e32890b2a04d2fc28c10c5c97e30c850992841462641128bb324645ca5a5cc9f0bf0e623a27d2725e0f2599960ab95b5048ea422da24c4797e2422fccb1422ae26467ccb4f426c9996127a5dc61a5e6783a86597e60c99a22a291a2dc2a49388524224c2642649787511a2c4970a31624284c9528b8979862ac464968514592142a8a29222a29a848d350ea27a909525b88e8c0a8a444144282b49334d446897a8a2229085152126a329522c451436a5a26a2264bc3b88f2a45c9212321425893a27e2821722dc3344c44c545211ac504b1214cf2b50d)))))))))))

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

theorem result : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1.H2 := by
  intro c p hlo hhi w0 w1 hr hb hs h3 h16
  have h1 : 105 ≤ p := hlo
  have h2 : p ≤ 105 := hhi
  have hc : p = 104 + 1 := by omega
  subst hc
  exact one_case (by decide) closed104 (fact_or (redAt hr) (redAt w1)) (fact_or (blueAt hb) (blueAt w0)) hs h3 h16

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1.H2 :=
  OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2.result
