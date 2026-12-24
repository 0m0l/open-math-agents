import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Branching certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H2.R1.H2`: the innermost unequal reflection pair
is p = 107, the pairs inside p are folded, and 2 more cell(s) are fixed.

The lane-parallel unit propagation checker on `Nat` bitmasks (`step`, `advance`, `splitLanes`,
`reject3`) and its soundness proof are adapted from the merged `Green14.W_3_15` certificates by
Michael Siebert, from 218 cells and 15 blue terms to 238 cells and 16 blue terms.
The reflection step (`foldM`) reverses every lane.
-/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2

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
theorem closed106 : ClosedState 107 238 ((Nat.lor (Nat.shiftLeft 1 106) (Nat.shiftLeft 1 118)), (Nat.lor (Nat.shiftLeft 1 131) (Nat.shiftLeft 1 116))) :=
(br 110
(k 10 24 0x369351394c4a31251390b912d4e44d479244a32c644caf09ca625b81469ca5a44cb313916427251a5605ba264bc408b34b458897a1614f09b4e4b1494c91a22e244c28d4b25e2964bcaaa62a0826c2c86944c9c89981294708b2fccba2653c30c8e9361869c824531102284a0a3626a919720579328982e51f11e5649885ca265182051b08744c3889b2cc52cc34642cc2b4989728586185885c43aafe61817eb88b752d132464f824499ae2a083a8438915058d03a96652c8592710b0792bca313150ca89490af14626289a6622668853ca08ea0b43c8a49a261a8e14615e24615b5c44d97e9994b0a346c9909187528c22d3311b26d5f0b88af2464fd4b2b2296a192f30c50c870bf45d39057a7247c584a084fa465982e4b344c5c4c314b34451d0b58cc14542468c89b26633c858d104da7225a51820c898b11225a8b74548e8d11ce8d84d95e49ca90858858918672e226c43a72608ad23a24451c569a28a93b25621a27219c272a58b73444184e4c12442257115a8a93d12a1e44551d12714a8c98616642c8e88e9a25488691d09d2b4c90958a347c4589b23a4ec54842ca1a8e4e426ca5a46475154b4043aaa4ad3123a2b4991192cc2c84c8d21e444847ca723a4cca308caa2578b526430828cc122c0fa5191213323e5192f2445684d90606d4c4609662622cc934e420c12a4fc832cc568359364744895208ca72294a91191c42b4811152249e93525a2449291d262a082d51942c4cc27448842a6627a5787918225e918ad1524d83483590a21c4682552d4f42a86128a2a25148e8a2a72548979825999216e2a48c8ad12b2aa2729894f12625eb983ca464cc21454a7a4d85793915a2442724da3a5749514b262419a28d98e1352843c8524a882fd15276554a88921650a127d1527652d692c452c8ea7e9889890a27a2fd2d098a2647c8e9892f25649110d2244d4454508852ba1152c4b54c49693209d12648c5a96263cab93b1222248691d23e4b539048a1a4e4a90b109b4544c53949c274488c546c22aa491f043a2a44d4103024c515564a111547ca893b0455715049d93f525472aa24e4885c49146c13e0b298a2649c918a5a3e2628a8ac8a0a3ea395113128e45d4913146c3aa5a2661425c53127e5550d026d274ec9795b13b23e28d0d28648c45d4b05a8a94b44da36296214ac91f24e2fa9793124646d330b690a0a32cea4a8a0a78b2a4a6217525e428b65642c42cc591a43a842b0215965d1f1492621645a9351522a6d49594b5154e4c105f8989712725a96104fa4e10610e4796a31d5116628e4d4a485913e20c4e4930af47c56a2a4c820c8113e26221c564bf32a1394c58113b1362624d4b510415126d532c68e8599310e234826c8513a5282889c91d26a3095e2628d9329680fa5f8af264569150991c44d51b18622479282041aa2308710d2204ac84791308f20c3588999e2261ecb30b21665451d11327c184af4b411e4d8c719e938438cf1264ec578b350412a4bc2bc9daa20b434a722051b2a42764d88313b13a16949caba7222a20c6d2fc52891a260b28d93f11f2ccb1464d3)
(br 138
(br 134
(br 137
(k 10 26 0x26210b1cc508518a723e55c93ac630c5297f17f2c6488524d34c42fcb9157162a396a0a9ac6988b721651c598c31472e41729895615a5f9231525789a851d57157172a5a625348f858ca39571a698a9229a5c4a4ae648c574c494b1523022bc2942ac4385099eb18a1aba266a6a924189fa3e19e5c8afaae0f21365283f8d315d52c55d3315751d490d329630299b3226629298b122a42842bca58b751c3b91f2e49f09aae22f2b18b894212358cb928e48a82608a58a5ad272824a57af2624529352660f238d1f14228629ab19332ae5c9820f269808d5e4b9304a90892c5412e65d4b69652ba0a3a466249992526a2c4449652f2a0ac25a4aca1e15e01dd8f29e5c85cae6264af2c217230c585572a426a5cb0287850ae215f116508a305097e2441161464faae13e998bf505712460852fc2fc16ea089f55c938ab284918504ab9561369184397e17e48c5b8c319caf1412d61429996f24ea4a8e266504a59a60ed85c4b9a9657a8eb085ccb095e9a8b0a820ba9569a88b053ad6a685bab6505811252be07a6a4ca981534ba96d2c2aba1e6085789121e33c2c2af9692fce54a414129e2a47b28623c5598628e588931662dc24d5b09f10b52c525230a5aae157284af15947ca485085097329523122a38d994b2e655c999520a6a7eac854ac25e44c95d24612658a1e3226245897d21e30a50c50867afaac9810619422dc549220af292528ad535412d41e42842845b89f1562b47907510e136618ab2a4b514715e4c83599e0792d4249312fc30c9128c5dca485a8a1a460ad21ea6a4e4cc988918770bf0f2438a7504a108f96a2ac2b4c30ad33ca90a92e63022a4c31665252934c284879ca099584ae93f16b5043f84c89984d9330a163ca694f28694ac229aa09312bcbc85f85c54116157c5850f4a42ad79216ab8504af08d284a90528b755cce8910e88a54a4af3325e4988122949732ac2bc832161a58f0a52a48504d8a95049f9332865d4ae8a0887b12a6a3e0b1a462ba6354114152c47cd335a5286981429f8670ee4189f24e9192965451d311caa498290856cb08ad9664cc4994f286878b512913310f584b295916a54cb729250c5fa964fc2d415627e4594b15a8797110f51cb718b2965f8a5a929a8d319e4bcd9)
(k 10 23 0x16a56c4d90b156244a10a92c42c4a398e918163484a118e2c4a3a4643d331334e44e4e314b46c5c4a8a16504908a5a6e2b2558b6a66242598d33025a82b4519420a72849bac6264a3a462a431a24c55a466390f4646c84fc28533484a994314b0998c7a965ccbf13f2ae9b8b516e9c8a109148c4d49baa2858d9059c99a8e30287a469483c8ab152a08919c614b45ca6848a8248d1b3044bc534948cf060a1e58cab48c498504af4e42ad591294cc12f2826091b53c56487a722c4b30af14f2e62dd4b1262cc2d43b97e8588d8e532c17ec089108909f21e21e9494251c9c84a48794246d9107d2c5591391392ac679826c85995104fab24cd4114251c15e46d4f2724cc858bf03095e56ac626a544cb21e2c5192e442c2cc04c95e244c12ac4991919e16a484b313326d23090a8e2b472a1624269831cb30af2ac43c8b9a655d2912338d4f29423225e499290879269095228260860b021ca5c829cd3087a42504c09373046052f18142c2e2c0b1e10f34c488c08914845caca5084a5210a3a468c850a164e42969498211a284878d31565495e13954446521252284719411a616131c6097517e34ca596b14b146bfa46a4850869a3e147059152a093f50c4e52f11f46465a4225e948978e521e5c8e3051a3251c929391522722852117285ab20a097242c728d34e451ca68a7a1e32e4fc8f8caaca1565795225ecc8a388f84392f28e5089150c52d0b56434d790569422480e46902b46915e91952a482bc5494240869a729084bca391f2d442822c871a65dc2d445a6e5084bc8b0fe10e9b8a49411a69995219651847ca929c0b521c9b97f2845497527229caf0d326687a32242152a0871a72322a488795e2822ea51ca5a929188f8b911226619c6994126ea48a325e5a89089b947524ba85494621ea089f1122445c8cc86926e2252f284c158cc30588a9b0214a09b21cd318e394cb0992452f0b10b119c3a8658a1a8e28e57971023d492bcc79810592044497d4e4b514b2450b09c8af12255c65aa68b816a8c93729616232ca4a7214951ca114b2450b14934ca0a662c632c4495708c962698751321629c865922162638e546c50c2d465a5e61929072a3654ca19172164cc057a960ea5fa722450b08ca1652d6b2ae27251caba5e27c4bc678cb09b4e51b2d4b915725e4cc8b8a5854c9b1722ac1491465f961156af95e6053914b292a389142c524d30b19392866986453917229251caf1225950b25e1428d859aae9b84c8a1020cbf42caf5f446ccc8abb120eebc8d325252499a8260a620cb39452cc10c134c25ea596a51c2c413e6584fa92a5a620cb2ca98afa09126232d4b1524a469ad20608a151d2931a58d2306095e1565f9571c650c304d314721c38d4b2b22c50f12f12925e618a59560979420a1534ad58c2b57f2e212f17330c5495a948a6962252608e534c30d4716b16b51ca58991564a49b95b43c2ca2b6a49731561564f8a3a1e6082859514a1825195221e4980af28cc151c13e609862445693619e29a1a4c32e62ac48848b025a8578186c6942568b11825fc879a616a31ca385aad22449499691a4226225ea682b4a68979335fca109793e2acb114925e27ea6a42698658534ad2d46792e0c314a154ad0ca9422c4a89312d4a31950d315aac92963425e0ad58d4d252698cf1c62ac588af2a414a2d48d96b25258c999310ea69ae21624cd0f0509851625445c8a693114e2fc61957156a5898a665a8545232a5470ad05295a909812365c4449310ad2c4c746527))
(br 135
(br 104
(k 10 24 0x508f6106608a593227caf152a783c8a0a9e22cad8c2a4e588b396b2e423cc723e132142a7a3a02648c86b2c5471192ae49cb089924a47c9f2bc548ad15b4a428e439721792bc94852d2948cc105f8a38f647caf29d13026a505692c40f23d9170992c44f84c8d29195e4e4568a912710e2fc4c86f2e448ca888ba220f2a09390de57c439820de1ecc750c2265f91124e958c08a52a621c0ba1224f92d4a42a447c9a83c86a1f421c7b27c51ca09431cc2aeb594753cb90aba525f82e45a56b24a3c8a11525883049913513258853ca10b257d290c128a2448e95290827463d471dd530948fa2522ce9a92d2e4bc8b59428c95e14f24a638b919117e8b8976ac639670478972ce35a4e129222a78445435149cab609a49c50d8551c04e51ac629e18b514a19675a4a393913292831c64cbf50c444b9474af11d04b15e2c44c98e58c5ca3e03b8b492951d8f2bc49cc496b242c08a72ca47d1303585d11e5789117247c614b125a284a948c0992e4899829595628a0b92bc8e9570b2a8e505191414b4958378a14a41ac5e43e9422822828c91d27e4b422c48a6a252b095e2be5949292d50cab0488ba27c338a510a17257a3e15f232142bc95e2ae28cbca525942d65795f1a44a48523e90828c8715e2444285790622ca944cb7141069d412dc49450d4151c4c9610b71429495e2fc495230af4e45491725631d3300c126581284495191774e45c91113523218b26456a7244479183142ab95e1bc3045c88514e1bcb292215e52817e5f4af2c21bc2fd212ae0de888a9142a1a3a0bca861432fc4ea9e13ab68c10a32e450c8f03e91724a4dd4f284af1120b94748712223252821caf11e5b85795212d08727288a861f44898e5583980a3465350b21aca394324a4ccaf19947428c7353c042a9e244af28cb758c2be5181a4444b11825199d2322b45489d0b147428c9108c95e5285baca5cd4f25a15e23a4e8992fc8304e45b8b11912c2444b92bcb18a10af1cc4e8a950c8b42c10e50d112162ac29c5151124ea5852d4324e2a48c92347c13a4487d0ab2b4428b61563284e8b290a4184886f4b4224968b90a11a448d2923e143504a2a224e42864949b945284948a0894a8a888ba911282ab8a391147c50494a4ea5847cca9235e442854a22664c48a2a7249c4ad2948410e1f42247f47c2e4a91792ae2862d8f221441896a521a490832a4954b2662aea292d4a44943e85950450479125282cc8a296d2a4a144cc117e11f52c53d0b226728b58b59350ab2d610a1649aad22fc790bf31e51457c5e4928ad53cb0a429c81162ac3cb3690952a182a54354c5e4504a90a908b2d20fa568929211274cca95056b13513562c6905e5410a1494285655ac9f95325a8c82e6514999350a721ca15ac5fa52152464a991d0c123214254a8226a949568989394f2d64a49291f1272be29c348751734a51317e9188c947044d2126abc8899522f248a8218314a515415a4505231275442f2246b4a865c5111231569c828557156464bb92729e4449ba52272504c19294cd4b0a5a6a50c2ae5d519286a783caba1469696114f12326a4dd79090a86b4aa20f2888a19371430d6495212664b4a90a92a25851d121121156194538a19065e54f14f2fca5a728595e618e3)
(br 140
(k 10 25 0x15349c1711594b428d354ac9b8a6a9649ca117714b57ca998b2665c89c92d51c4dd410c092d4ccbf0a129e9084cca137c639861292841428f8285472d64d4a0b16ac850902116478a314b2fcaf0ab02fd4d10e5fd5b49c958a98af266b5893828ebd96b14e50ab224eba84597e1465582eeac99117ea69294ac90986698b389b8aba9e47c9c99d0b2294a10ca1d427c7d1772fc21c79032971284519752254d05092b61c9b92728e53d3330c4c8b71620a78b59832ee4cc96a565092128e504c31322c57b2b605091e9596b0b62bc2d45793e15e3d8264672fc1594b414e69ad64dca39422562a58b07b5ecc305098631e938974cc2842a49a9861524c86f16b2c4a389f266518b754c4cc4a4a6ae25045f8a723e4854b1726683342845ccb90b2ab26191f52cc0852d832be51c57a9e1413355b2c622d3315659825aab88f2ccb18ab0791611841025e55302fd8168ca12ae14651ca5ac620c9b97326616a49851c25ca12fc5c9572cd4f0a12a453cb12bc2e426a2e4999632bca31162945996e13f2664d4a38ac90e1211a54d06f2949b9420a5a6a494968a785ba664fc5483ca4a2e296ab22969b9425d42ae9f8abae651c27e5089a98153cb9ac64949ca42578a595917e4b4b930c28e4fc9685928414b18ca10f22e42c8832bc388181585351355349b8c0a66266929422c24d52d2cc27e294b32a429e508af2c65885482cd612e4b7059057d612da9f93324a4b49b843a6a296256af88724a4dc21d2d5c4674339575345ccc095725a289426199a09f926ac84c95e23cc742c71854815a548929124ad572665cc9a92600a0d32a44d2e61943e90a1524082be4985b15621d412961a44293f2e62ca9a842a8e589810e314d16b4d49490a24c9905f8b5166499721720ab2b628e09f5d54b59cb910a2b4528595041169a8ab25216492ac25c49084985cd352e46983e956116538ce97e588668418c58b2618b70ab11a5c881162548ab8a724e21c22c52cad96607723c5c956a3849d5324c992bc1722053524a55c34c710598b91322b2bc9675854d4b455c2ae64d4b0c660caf8a9ab63385794637c09a95e3592928c188451655c45492d0af56c1cc4b25637cb712b17e1ec6f92605196a4944795751c8b1c62b612721c3dad66989f93509095e5d429a93a8e4fc59535093a9a5a857a52a58b08a393552cc09a731e60d3305babe51cbb8cd66c0a54a57113548429421c668df6054113514f2dcab9530a94a57904d493b02a79290f651cbf88b2dae98302ce95e34d2516526a1412bd47242d785b4b0a6a5c4c79592829982bc9495f4d4a9b16b592d066a4a59455c9392153429d3f29628299af619a534bd96b24e4cc5853f153684a5853ae625aab8a6a4219a94a5661855d470570af1f4528b587d21c539862c45985296e0752bca312725a2cca909f2e4ab28513)
(br 146
(k 9 24 0xa318529ea1830a166ab8a15648911f0b2b881d443857d1f514890a61dca90a94b41e45495e898578a948c2cc4cd4751d5929e142a5ae64ad59296394549226745f94130c3b861926152ab82a4af00fac68acaee585710c31a4c10ab18257855cc3164a10a595e1610b768d7130a2a4348ad30c910af24d134a455c0b99a6b8a52204c118652834c890b992b15715c5cd61186504abae252cc10b99525989597e508548b31460ee6995e0de49a5214b18eb98af5a450c54c284c328e2bcab9814a5592166686090b04ad732466052930c284618812955109307725a10b204195332465781948113a10b2bccd6645488f84b5593344896d28a1dc8930456a721520a930cc5a262bc5fa4e2160a1304cd122294b1850a2649ca89320ab1661f5a90654e4b115f16b156a396916b28e5e42bd5150c3054b2722d251cb70b497944c53450969272a19860bf2ac47cc30c35ac668186c5a26a2828a608a2ad62fcbba26a58a38c294313259cab49c34d3956451c304ab14330c22630ca7ab22c815950c638b32bcad0ee23e699524e54122e2e6514284a28bf3349c9650a2ab20a15147913215928a5e4b09422c832a7228a53cb11590ee104a90a314530cad2bc50c51450ca1564b2851454a86a693924d0b0c319a5344c8638296ac94261ae65952b48431c624b4a162825985f8c10bf42cbc8a91851911821cc54a8a4b42cab25782acb31822fcd315918e58c5f98b49c2452b042c2c88b156a392729e50460d43256ac86997e52c50ce50da02c9821e460c9595a25629e2bcc2a8634ca1565210a1204142858aca5648cbcb320fa0f25043295a4a5890ab18e224729711210af50ca59424a491ad202255934c578a32842862861790e568538ad47c21cb32a4c34443344f85643ea821126696e0552a4568452442cc4f94a166608439a631cd9)
(br 92
(k 10 27 0x1524d4af44c9b832a660a90ca89891a669689a91f2b26182ad2d55c71982a090b25624ca8862c47a162e61691691354325a85b6a0ab1352b14348c6186194b28a5dca38daa468f896811767d0b186c092d53c8f8a7ace52c4ac6553319942d5919429e859372ce47c958c32b53911309aa5a604b98608de55c334932cc14759ca98b70b7604ab87706a24c2bc8f17e898b323a5585998b30c2cd371c61351c6c5a56948ac95725a10e304489592ae52c57461194114a309a234e08329828991d19a0ee54859b0a15249a5225a9b8164b3146394918a928a8f8aca862ae95810e37d35102328a08ea0b25a98638c8582cd232962a4c2aa250823e474c32d429e29eb194637c62cb3152286a28c30c352c37cb148c718a594526e85a220b32721169a90e17e4ac284b32463a89c855d592ee2fc9c889a3e9a84ba9e226959372465585b8c11564ac4f89717e5dc9f9374a41425999a21610e2dc4b9112ac3a93723e4ad633640a5a3e918a8a162962860b353d35175664ada1626a335230ada468f899a6e11a5495e28a53cac956156958ac92b0b32055704fc3052b47cab951564c34e4508b989326e55c26e4cca130c3b8af14f17e59c28caf19a918e34a411f28ac59865d45645724657c2a4b712b37c27c5591f2bc2fc9314b2cc718608a293950d0b4440b70a117e47ca798210e59ab29a96313547466911066a562cd293656d0b325630c45d4f14347423a918296a794d48c8f89a8165350ee558b31522be50c91a5a55c284c31230619522ccba9352251f44cc150429e9194b2b24dc61aa20b38bf15237d232e655d4f15730c48d4b0a32cc55c284af17e0b755c29ec0a6a558b312b30c4d49305595b53d2d055cc12a45082699a1f40e82fd85114335c10b2a0a264dd291c61174d4ce809a3353958481010257a6a9cb020aba9e9caa226e968710a792d4e4a895b2ae48c9b963256608a12b2858518504b348c7184ac8730c2d52d25225aac8df03d82c9562fc85937126a78b31c64a49c91f2bc0bbad6518ab48cac88712327285937475111410504ab0f22b45096e9a8df09aab244cb31414444753936579)
(k 10 29 0xce99a504ab9863d94b116246ad8618b3296578771c619a25a619231c625a5796b53c334aba56549814a41529495629ea88b70ca2d45f88984499a166135266a094729a1c62829a94725a5351f30c8589a9752666545492d1225351313326a6692b56434899019ac6952152ce84b5531732aea3ae24d5130911135c4618ca1131569a9570a94b54f30a4dd290a92664dc51c4a53f5c4a594323e53c2c9851ca12b2d6898bf2b233485a6a6656d0328e323e4ad592da10466869112265630505854cc9192b2daa28a5aa2608b101a4564a913285a9e4dc4fc0afa6a34c5789128e1d55922e475851a417942d3f2a46749950c9482342bd290b226454a9e918a39351696746752944c334ac857b0a5f8e3042d3f11e548992520cd42c94b0a01d4fd1326e216a28a54ac2ac58c9193542c42d4b2ae28e10b29aac98639a918c28d34d49b856ca5a262a48e9854a414a2a52908516a4c9596d44110b10b5645cd2913214e91861956958e31592862b21d48e8a599a27e23a91a264c9370994ac2648ead2051a8e8984f256246a791d4a4bf134604b28598af15f1292bc6911f0d2cc8959290e46048f96533255c9a94327ec5a2625616450d0b26e6682c869474052a261a448a52a38b726a4dd69051c5a91d21c9589315648c605292d215e5fa260af6649496905797e2d58123aa793232a4223a48c949370a5156a78b712216e5150b1c64ac4fc909230614635642894728a48c6925a4dc448348895a448c95853c4494156451a7e296cb95229e949868880f65b90b246598970a78ce3985993e2a62ee8997e22c1ccab0ae9351523351324451cd3364034c5a8e68985f90e2dc638639622442d54509595934c72986137116274b312916a48cc31c62b22954b0459864882846195716ea7a1657a42b0941272053c9b9426194327231d730e316eab8698468b489491a42caf09334cc30ab95e5b84dcc316663a420a59374842852b11e50c53513282b0aca07b06995e508b523a5056147ca90910bf1ec09122c16b58447d8b2bc5a90ea19860a914247cc316c2d410e2c49098ea19560a92bc8e8a511231c5896623a24215e5e4a1186a1854a3e28a589a62462b248d61272858e309096a66c6992712e2c52b44424408b242b093f28647c9596e34d13364ad0a11ca3647d)))))
(br 133
(br 140
(k 10 23 0x28e17e4fca595e4b4594e46184c94a0b309926d3918625e5292b12632c670672242725f89710e58a622d60b2578a512f2a68985b8b1152a798909315e22650a9a1312bd1b08730c4cc55c97ab231255c5c98116248cb58a6a6a4bd1301d54f12144cb89420754cc711624d88992f2944843a971164226564979352845c4c89355342e4a905a1851d452957484564908b22a2559861492be69c4854d0bf29a9aa260ceb8a26a0ea9794b1cc2c9420b4529863384c9c53125c4104892a21324bd6505b9422bcaf9061712847509963c5c8b119509921ccb25a2ad3151c2a2578b718623c14b0ca4c95e2244398109b32c968c317298a7224224238c5b9162fc978459722c40ea508b928e29c16e5092d4c45ad330e318619d5728c2dc042b29792625184ca6664458a2605bad62c432d2f4c49709931d2b2d42fe46c5a9422c44c8891461621865094e38c264bf0448971621d44c82713c3186b13f1642b86732c25e5face2dc27e598a69622a45346589f9624184196e2cc9687913616c5394226a2a4af19630215eb19590af2a4658ce62428cb121c32c9685a09891a618484549861ec8305498b2844187d28c234419361e420cb116e31c5f86399628875151262114b90b305118622c16c872be5080cb30c511330671cc872be509060508872624187d2bcc78a72be55c20cb32c46747518e2c828c672421b42c9330279361b45488b09b0ce2c8b909621caf12331c1dccb0bf20c9951c0a2358b30650fa41857a621d40ea579312e64b4659321325cc5885893132c16658aae4b4591729c844cb193f4b44d412e6597230c538b12bed58968b21464b454af214728c25ccb0874cca131e1f4285730588d61f47185197232c146618a91322e458942aba5666814289815e4384d513604a1062142308578f21663885090254469112113484a893209944c2d18b24204394626a579421425343aa42224690691644782d30cb50aa10259cb90fa294ad)
(br 145
(k 8 21 0x52a564cc5356312e0a597e4c841ad266875152a78a4a7e4d4bc9432bc27ebc93347521122394302394a291d18e16a30ca9122908b12b4142a4818c9b96a2cc55a9232ca11525786393624461a2229e5148e89922615a39466942b68638fa1ca0b529461a9209b5245296223ab091319a448618518974ac1635249594330c558992264446694551c5256d12239417522661a9253c488cd224c10b5a9231c9b828549514d904dc979822b4b19472a20ad2d5115144ac4894753c59c59d792725a4b6a3a2c42ace51371ca53ca392b33419a4dd3915f2c64aca3a8a26e8e94f222b082cd490b0a925f89ba726c9132e415eb194718e39466815e66982149305451322a4588ad4e4514d9226928143484a7a8e057a8e4198628e48828ca74acb393727231cc10890fa2921674fc9989b264bf1492c49085f8b10d24859147452458cc3394d1)
(k 10 21 0xb51392564844ea8619c1425aa5e1261725089b117304429465cc08e90e5a86713a28c3e91688824ca325c20c23a4e44e53f4c4418ad2d42845685a8a1a7298a4228620d252bc2b298969272142928b115a15e5c85c9393442869892699850809a2bd61265210f24e44482051d09b23a9892f2565c857a4a1724999a16d4742868ea9226c669253642bc4c844a9226608b4e44c8a31435a427e0eaa1a723e95e29450c99a561494e45f4d12c20ca888b54753112f28ea280caa19534c5251112b46698e1420c1ab25fd211b25689114a33416626aa19494e4b912144ca38a785c95d048936b8a2232e0915c5114e453c2e4892e20592e45b8b12e259c9b0e216e50a9215e51d854c44844d5492da27e4d4344911ca14656a9e0b9524569472c2a2853d351a28b829ebc8e52b24d4b90af3451b09aa9255cb0a2615e31c1869c94f14944d430a151c30cad1b2395251711110891324882bd2551cc10b709918f2e4af0ee2153905b8a351c4442f31c3042dc8317716463868ae271cb3a929895624a3446c82ca90a4a15e988d151c65c52412118c8897d1494fcaf1f531197224668c3061a62088abe988c31d45594d22e4cc9a89a93150cb90af11103198ebe8852d25253110e18e4d8c3345391212222e42acd92b4bf52c2842ac71953147524998334304bf16a57a72674304b31474446ca9e060ccb12e9595153c5cc2a6bc8668fa0a92925a8b115e5983592e2454f4e41966c95a394b90b917e2225089a9566184e451c5b5492ae60951139444c2972272928929115c450862d3318e9585a95a13f524509710f24448d8a5365450990a185fa965244b93a2643221a25f86763c1654912e5892f4e44685245ac871a222227e1a2639332bcbf1492c42cd2f4e4c114205cada0895ad4b524b882e254cc152c5ca221c4c189c96228426d6725e5a8609710b52e4cd018e9988896643ace1a2a58508a1962578a5a5e3342666083394b0c72245c94a5fa8e98813f2ac15e9c9612225f962988ad0b3a622225884fcb1172172579575242e4ad16b286b68a493f15e264644b94e4b52ea12e20ce5043ace2c4c29792a42c4a48196c7afa444a497e688b4825d390ca5c99a8ea6e1a22f25251d0a5ae252452d632242c87128e2fcc12d2122474b90524a58ba51c5c98268a620c14c4cd01a4c15245ca263644446881066094651c8882c24d9125f82fcb52e531131334345131b20c14e4889371b20cd2d2584b92ba172408ae8a1a5651c9c9829884d5391b2a482c82c29ca625f8a90f2284d10d1395b50d4564a497702cac6bc91d1b223a68872a260cd2e4508b4b5a13930549081444584d14c42925c86691123a2bd631b217e688608608a128c54c5099a2565aa621493445f8b52b289b9a2561114ad3119a3945c947025d312e45f9491512924c4d11b28e82dcd11322cc5f8b517289b3a2685c817ea4986b18b192b26e23a294558c1524d119a564040a865f9112361652e4a4ace172ac85c5112842925c95d2e2a596a2b24c85798329630c2365594a688444c4ae24e440818659c8717e13651ae20c352cb38d697e565490a32448914b25608b1cd28c812665f9592e446c564892c26a44caba0a34e461848972284d13042e4244a111d2e4cc8591124ccbf0a3166b09712d2284618c71224099a9886685285c5612ba98851ab255cc144c6c8ca0913442fc9912e564958a1152222618e50b796718e55d491311643a8a92220a593631c57a621126184d8b2345390469861c42c8cd1a22049105f9434e4a49110ea27226cc30a3ab2488d15dc31d2b30414910223c8908d30cc113129430c478912742c82ad311c44c8988592bc2fca10af4442e24e4998912ce989a214225ca958c1534c4b4959152b18e5122898d94952d)))
(br 136
(k 9 20 0x2b427e5088d894a4645caf25aa7861ab21c444825eb08c3284a191f5149389185088b8ad38d270919423e85095930c0e528527272304568b51232a452ca516221c890939c648d455245fc5a56329e1965149112f23e4d9530af38c2c457a4617e2bd592561c617e95a4e16348c8f92f0a54b45f92b1a62a4c31272852500fe5fa465086995a8e85f87286197e30455a4e1433949395e142a28c723a688a386fa9e23a18b51495851aa24a54f2729194538d2f58c95858a72272bc8c315149c9491d4dc4742fc229652c2544ac8815e4a296a2361614bc8e93953c93a824b416aa286c8b3a72a792728e2da95a9612b12f2824a4b19166c937236272a5822c959b2b093f24e1562d4918bf28e4ac9c9822bd431392b2504a2a3e34438c1866f85f9462a52b16a32ca0923524b90b712d18e28c57a361969b8c30274c316224c97a6e45cbf0c324e08952cac92d26e3449ca3650c8f9172ac5a8b325612954c8d94b18214a959a62e531)
(br 137
(k 10 30 0x4c4ab3049791d24a2b40c351c9aa624bcb92f64cc18250a5615658898860a925ec56925256204588994841ca28e609562645097b2b64ac99a522b64d85085c822c9fa9250a3a20c2ac2ac871611422cc5596e5692512b23a979b20de26c4d55b2f668855894893872a5247cab2d6172a98a4a6a608678ad056ae2292b091b23e4fc33d2b12b4945c5532acd90568d94d4182ab943524488b10a4ab2b096a0c34a46796b14254cd10c115f2fc9a8c313e3445aa422ce4cc5856d2ae674bc9251a22ae94a9a14508b4a49a9b24945f8d151c2ac4944a4bf2bc4188511a47ca48a126a33cbda62a581c627ca13042c2568938c119e4bcbc8810a11e420c8958c3896a4842d4a915651c8e8910fa2c49484d49095a164548b11820605492cca2855922678559451353049158426a489296f45255912f58c10581085294b716b474214b10b099e669420908ad2dcac8cd52460867a5e225910b111d525850488b323a5092f5e40872849785932233d4730a16e52c6791b1162acad2f216e8e96a15316e33d4911d0b7584ad2fc474a395316615a474cf1f4d90d91330ee23e568d9122304b52520a350cbf0b747404721cc296633d470144d92b42445696305b9b29aac227c4a51d2360913657924e559720d92fc284558ad24e16e4586c9522bc518cd58cd4971058ca130a6c9225fc4f947494284065285912c252492ac61dc8f9a24c5410b907d15a20458943252534548b916aa4850c5ec9f94b061a865f8cf256a48a49732ba949ca29238c6796314e49d6b25e2acd114d0e52d251cd49630fa29466a92514b2a4a2fe2ee9591d2c651c928d1252b08a4a829182ce25e2ad631214ad611ca474a3942173284890a14a48f81450ea4392f07b33ca10b319e2fc9588920d613640a74accf23a256928e50a92422c4678c127c394891690b3484948cd17e1b2448cf13e495471860ee39523524504494d91f41565a8bf16630c5895a162989a616a4bcbb85a8ee21c5b834c9f1562a4688b916e16a5787d58c2ae2aea696a24c685491a295827c9594918625693a9a564bf895a4616e2624f94d504df0a693e1869592926a2ac679535c4a38ad4642fc5c899156524c88a91b26044086c942018448a525c8a1394bf92b2c647561091564988c12824652d)
(br 140
(k 8 30 0x15e16b4cc0ee26cbf116164a111e584284b91020fa908ab37ca58a32ee31d2b12b0b917e28c90ac64f8891a22a4c314a05ca926f8c725a33cb59770b554c2925f92925e504518ab51c2e45893e1534ad8b12b2968f85788f8d116a618b91d4b3a4e2661c64cc504a595326630d2f2e44cd7119634c2c2484448672a2458b703a9425c87d10e959471322c4a7830c90a562e4c09512822c4b389f49d590979232841866fac6564242b194b47c5291b20c9c84bd2b12f55cc09591574a4a08af4c41429184852330c47cd317238c6589c89f56ca994b23616a03f30c9487111238d492e6294638b717223e588b592f1c63b87189b12e294678c716e2e45891b146ab89325a32d2b152668ad)
(br 104
(k 7 21 0x9d4dc528a58cf4c4a688729e4bd3712e296958bd93749c2e5410a51312e4938af1869699609732ca30969722b458a36728a90a5ac62fc4b91b1462e4588cb28a474a7a462ac27223e15693a9608758c26661a5650858d4b2562e8a592b0f2ba846c54d270ab4ad4b1ac12b33c8ba4e4e4a325e718718a348c988bf3042fcc7)
(k 10 31 0xe29292715e0834b45651f08914a3354914925a164c28ab8e25b49491f10a9386195e24abc8a4ac26084945789298649cc108f982224a51f41c61c655861a5a224c1246334910224cd2c229432982091495272641124b4c12a40d23c8bf0731046f89d10e26c58c6f9272944ac61a8a09596aac85252b5142926f90ec2861af22c248caf1224aca28a522e48c4f8e549c599610a4867106a58a325e618891322442b261af214930c8d95e6087d2a2182244ac88b860a5649d454a408730cce9512922456125249ca90a592f514948a916328a61959052a464dc4d94d26a45c5791f0bf1825d451a52256ac8a9524a38e512225252cac8e549ca8ada494669420ca224b123a0e31864ccc115234c588c2852d2b22e4bca48e553cac852cc358c32c95a4e494a1095a928ea4217f48c5649094f2661169592f30c284a50c308f92130c9991b52c91820a82494658c71a6938b128a4749495a030450ab25152b15e49cbf2e65a44889195a58c11d47cbc8930ab525231864cc6591b4e45a49c84e437d2b2a2a284d1ca2b57933a6144ac9cac21be33458a9230c46c48a3a1be4e4608b112b25e2bca1166a78b6a4e9b8608b08459825f8a92a648c55d2f16e0c64389195325c2d4a31495445686095124458c1856132246c488772a24f8938ad2465793952c38c9b8ab1222bc498cb14f0cb5b4a4a461492340ab6454f11a5649114f5854b05f9be334a38ab14928e91942948196948813943958112254414b584509474a48eb3a1293954912b302244b50da8a6943194a8a56674c14b44a41594bcb528a15aa49c646c13f47c96ab23949483952925ea794523abc8a1a720cd3948ea4629299a825c84ad8d091a56a484f949246bf8535913424bcac852d4d28290ac65c44bc9b9236a415a9088114224abf9715e4664ac949224a382863a9570fa25c9a8b3a3ea082c45acb334c5b9572c60b11432dd4161c11d5f2fe5081563babe4fc6795329e2be142bba5626cbf1350bf484ab939256294b504fca347ca18bf272644959125a42422c463ad62fc4d87348d1d0d3050ca10c1942698811128e96952492937296b69610bf09911a48c5045a88208d2fc5982c96a4092108d1f458a9207d06712f21c4a5372fc9f16a26e91829aa49712a65f8b55b410e58c9197e4fc418915842d5470bf0bf52c504832464943d99e16a27c9294a17e2d48d946246548df09b93e10e25e339232da4dd4723a1475848ea5259942668438c09b14e42864ac9ba6a52c4dd2f0ac93558c4fd4f2724cc2a51f15aa095d58427217e5696d2beb08b09410f2a59593521f5450b195958425e40961156505396446451d065c6b53c518a799a47c95a460a5a6a4f91d057c812fd3924602fd636d5430fa4fc4d4ad0a914f4d5390ad0a953d1b09748c0ab2a51d26a5649ca3e12325ea785dd4f2368eb32a08a293524647417eacabe9583c89ca8a284514bf296335375e411d4acbf28e0a1a3aba98328a564a591b33663459ca3a464cd411474dd85057c6149ca861f4b397e51cb4ab24dc8e94528248d290bc9432c62c4ab27e47ca993308719e2964f98306795f18295a524fca99332fc2be959530ea28a56a6e4e4284a7a8e06155921c9ba8e4a4565635042ae0ce8fa822c4c89392565a51d17f0b151c19ea399a16153d2b07d2b458d6b16b32226e95a8a1629c82cc9728e8ea46a49726c855c5793916a4b51b296048a5a2fc8f9562bcbe88dabe17ea193711b2ae50c95a96061491196a09173945792b25e2fc9b839a9614632d4328404d96ea0849a5a52c57a362fc4b52b25c468b52e44c86591b2c449c9594b30c59850c9594b282564b28cb292589a64cc52c284d316632c9993748531))))))))
(br 140
(br 111
(br 137
(k 9 21 0x3d8668ad95f6349696f15f0da909574ec49d6b06d4bc0c489324a70890661ecb708b09fa464bc22ca10b6648c5a3a5f82fc7b11287827ead92d554b18aa91623ab594b16b0aaa965351716522291825a5e9588ea1e5181ec48cc924c5784996e2d429a3c93316a48cb907b4c49f0951522fc4c8af9264fc9791711627e52d2320c162908832224ac9980892fd5b4ac908ad8bf11296844a7a112bba2e4742b68bad214d0cc44a7605c96eb5a6229a4ec0b1284c923a20c5342dace102b4893a6244a5e0935344accd07956c4bcbf0ea474419311b49b05a92b21c284a72763344ec8e9621ec225170b127c45caf0a713e334578aaa2e9185882d49990e9d853a4627621c4f95e45cc934c11e91816d504a48f6ad8ab9234ecaf92f2841ed8502465095e2dc4a8a094624e4b4909231e4408f62d54d1234441e421c919422469d89b2be20c296879910508f62545919aa695222248d6915b27622c0af4ecac8a929a648c1a562b6478f624e918499064753f13b050a9a27657866a8221e518f64bc38893a461e4302579024748882544fccd1ecc0893a462b64d89fa3a548a2149102508469232a44d89513e5c82da1897f0afa562c97134265c2d495a66508684b894265c8123a27c9ea626185085096e24c584b894b10616e15e5486710645d331594b42542ca622461d498a2206730c15cd32055503e90629cb8932224588b9061262484484a593325a50898a22142448b189d2c44bc9992d16e5c93e2462928b89317b1bc618891522dc266b597e0ce45cb50af2e51d0ab8b74eca593d2822824ed3343cb3)
(k 10 27 0x4d8bf13f1625442a99a13e3985f9321420b69d9172e42765ba6217227e31c58aea21c474bf24204b4744f94617e4ecd69932429885f89b20d2b0cd0a899a4d8c2a7653cb494d27e5dc43895a6258c28d2752c23a8b93910627c4995e09912a2c44f8830c9284af16a2a463858888825a96324578da2845f93d0af2545497209f03d12927c8b89c95688888aca28e4c51f2e43a883057a3a5a85c94209929e5c93124e2bc509621322a48f88f962284cd0cd31ca304fccd5542e4909114c43353b05489323e6693104c92e27cb94e4284579060cd2829f93127212ea889d98e8e9669180ea9f837a464a847d2320c4bc5545925226252c2d5714ec1652305925a90877023a8e2dc908770e421ca905109088b0b2a38932c69192f19c2ac625472524f891923296a395f29e4fc669632ce4bc96a6217c8321e5084a8a927647c3890f44425e184a58ce05b4ec2665091d4bc4e820d4b43c4596e21e63825e33a662347108d13a9189d94b0e2889660be0f691848ca6843a76a3827698a8e242918ea5090f1a42549193f0a792a41852c292adb0e55d4f35e684c285b90f4ec19a55d6d1832dc2ad3b4fc2dc43ac62421ec52c978908e6274b716a0f65f8378831564cc518b197e2f82f99a98819d3f07b5ec4c54b48c306534ad8ad97331e275490cd51c52c5713f29659488b424cc988f6939429582c84ec7b0ee214578750be23e48d210e227648d112544cc6694f2762da58c1f52724228e10c6919a9184589512724629e49d2b1511a56d02c8ce668b6906276878f6508165230592468e89b14479025657c978a2988878f621e2e62fa760a22421a43e8a309f4bd4712b1dd230548be43942067284b32041ec1369592f19c2045aa621562a44aa3a1528785b96608f19d2305a8189429584d8ce246548b313b43c3d0a11664f9722761426689d8cd0508b625655a4e1162ac5b8b91365f8f6156bb811e2853b4fd1f21e1729788f92f58c29e958daa4ea584ed2711e2e45b9474cc0712d48f156274548908548ce1649d8810a91dc14d51d212bc559422e463a46649862621ac8f95915645c2fc978b315645c9b0a13241d4648598ce1dc9b859a6651c9792b05889d0b12847b22e1e44a95e15c5382cc9918c26c930588b226c4c8a10591664496a25e222599474c41928b92f21e43a7613b4bcac88715e1165f85fa5615e3c85190210e5a88b847d1713608f9663e8931ec4b9314ec348872562d44acbf15e0fa60c59a4658a3a0da15e189712a21ec4ec511361843888914627c52c2b8578f643c9589590e29c499421852242f8b32d42140f63e826c7d4ac8784d12e9d81dc9b2461ecb98b313e2c89315e12b29c2249b47c29c4d8792a20ee908891c427c4852b1475c41650f284b107d1422145787b0b11429188f05f2d44189b1390da449926683d92f19243c4fd2b08113b4849785a8ab3245f83b8ab0b24a8648be918988a315e2043247b0a3aee2fc4a88148c3c8a2619a625e07b1365c85f95e2d45ba8e0b59462ae5f9272e52b02852f15e59c9e9330af48cb912f21c9095913126c9f0b520c2dc28e958c1ab69393d093a8e98893a960ab2d695a3e152ac8b994b15657d3b093a8e998d392b14b2d55505aa9616e51d2b1634cc830671211d49592748c2629593e619c609b0699364bc8788d1125993f4ec26c4982c44488d2725451709724cb30a128c24c4f88313b2c4a712922ea484cc9bab64ecaf13b4ac2c44696e668958954742548117e1474acc30af264db))
(br 105
(br 135
(br 102
(k 9 24 0xf24387f04b2362769586b2d46d8e70932b645c388a10ae21cb128e39c1b490a2e1572c42708910c2c4a15340daa68a20932d258890a2e52811c2b0710872c51b4fca70588da45c2c4a391236c5294607724c438f608924c3a86f1324782828d92128e5283d85087b53455d5b0a1236528ab9261752851f2c44793e14d2a44f84994213e588368369622a4a73247181ce1bc6d23c2885923e2842f87b2541840c29d93239ca98db28209f29423652a4236c2184eca54fc24d41093132294690be4a8528f20871647382b69d8f69094132413b22e2d45289da36908a91b4a70932c47184cc871ce36c4f8438999571474fc93a7646c4b45493f54c56cdb0a939c8b855cc699f2ea9d8db13b46c4ed211474d57715b05dd714ec585471522c8b8b0a4848b9355a432e548790c61946d89f0fa22623c65c9d4845288507d4d54d1eca12bc24a4d4a1015e41a6655c1d9132a624c5185f28424d2b4fc0b23d89f16a478db9272ea4fca70a907b15e60c8f8a70b644c4f9420671ed5315317c153146539392ea2546488f2252b1b6a68ab89991f25a9593b0479423d889294c304982bc5121c3584383da8e308b08e20e2a989093e45c99038830a7607d4ed210a545c995c4a086153b24a08a3592116913b0769a9122f6a6863444a76898ba92d2426152b16b2fe21cab80bc1e8438b23d8b54ec16d0c57130a53489146ad826662d471ec24d2b2a628c4ec1d91325628cc34fca12fc21c4cc2fa48450a8e2ea22833aae1420bd970a50a532e2247f2b623c54a6e13a294b14ec44c9f1ec2ae142338f6a986b01d49f19c9ba3611b2845188913b10e4a88f36c14216c9093e538224630672c46d9730d607f28e254a69394ec51ca90d63d8e313b4cc518cb8db1461ad6345cb3)
(k 10 25 0x15e5984cc7b21da5284ac8c713214a31cb10c349c4ec29c57a9a53c9f893a3a0f6619921862cc730c7a7654ca693f24a4dc44d670b5a7e2264a4518f622623a494871465994213b44c51b22252535711a113f26ebbab21864ec51a220c344c810554568c314e9da22534b396131c6053d06d24c5987b1ce4f48b86f24e474950953241ec6392b01ec954ecb08ab434718a71425544948d9664384f51d1ac1ce5788714a3c86391d28c49d670474a7a664f455a7e14a4a94d2764ac53986a88578b30888294c710d534954ec4496b22e438a71925895228e2568b8871865fc30ca32de5f85881321e45197e20c5695e2544eca91ec4f4c90428a91ecc306d8b38932aa28c5697e2ce4aab6938a78a715a4ecba8990873245f8b122421c2a64c91b0bf4ecaf282224888b39172a46d8b12cc0578c32144fc7b544a092a1929e8bf04a84297e5993d192408ab84e8648439662b45fab63d859a7a27621d3f05f2bcb10b11e44fc599528ea72017e57a3a23a899424442a8a50d203d94a509124f48518e0a3226b0951046ca32cc3589da264282944491d5c45086d2fc2bc39c8b84b0f622c23c8714a46c89966166558438a52fc952642245451d24e29c21c73a2610a5793d3242e22fc992a2254888559423242fc2ac8e942438518bf294294c72741931476053f24e294a10a1224c30b3043a7626673a2622655839d1315614e6187390e1865188ea2213b05a1649390e0ce89942ac822cc30c344d6709516656c8d8ad8ab44caf12713b44c2ccaf4f456451c4ec535271863892a2049e89ea2215b224a331c09392a284598e259435ae24e4c08368ac8f6474ad8b30d6b088d9022ee26629c9f9772cc5589f9868984389d91e15e5986b18647551092ab25453d324a94b404395e23c8f9322ea45c9a94731a11651d2d2853b0b5857a765088f0de17e4f8ad10206b2cc991ce2ad1305695e25a1f4499171161662ac87284c905983d94a1f4498874ecc7031d3f4ecc30af0da236147265950d21c42648111710e294c98e30871ce8991b184b301b6578a511b1acb308129c9915a2a844d3b12639c8b93a1e417f2ae9d95e07b4ed132fc3261e49931c1812941e47b2846489d30c7302644e8bf2bc274c307b1e45385789d15629c4588712a12c589952cd3b2569c856c9c93d2ee13b56c6d97e2ea638f645ca082b623caf0da9d847a5615e156aba2615e63a9a1422c44ed472d627c73917294226294958c2618958a3a2629aad8ad96231c7949c2bc27eac86951c11ea383da3e2545389324e9d85847b08f2565289d95646cc70af08731cb1043a760954ed3f13b44c2760812bd4d1eca114e61801b21c9c8b12aea38579570bc2bd1f0af29d3b1561bcb30ab9660b35954739c8b9529084ec0d22cd3b2d617d1301b51317e284638bb8be9da7e43817c6da7e10a38c5f84094e36842a9a10e45c6d96619229e54c4f8db2cc5891d4e4af03b956448ba89591310e0ae21c959429f821c63a7e5498608727a51c96913282448af0434aaa762b24490e54c284c306d2bd4d23a9389d8bf24e56c2b643a561bc4586b13e54c2fd170a94f445ca31532663169591b2d62d68b94f02c4b09265093d2aa2cc8b8409322a447a76a88538592ac1262cc479570874ac164ab4ec4f9172369082ee43a765ac4fa2629a2fc9d88f1122acc302c93209a9082c9021024491111f13345cb118611e22c2144b5993266049389f98b2b2b892123e9d899845a2e4f89d858856a9845ab608f54c4391306330c6b0932264851b28575294b5))
(k 10 28 0x14d22e5648f95e18e2cc9b2653b29e0fa61815ea6a766049a94f24a19630c790618c21f57513b45ca109b27498828451caf14627c4d97e30c56a4e13627c9509d3242fcb114a908284af1362545289d1621e51b10a13b3248b9332d2050a421429399245c9589f26c528cf15e2b4a791d16231c619520b114248453a46242958918a109d9622d650a6654d1707b16222e518a719622e5792b544baa2e3c8a127c3a88ba422fe44890a5647c2848f94e32d4b25e29a224c32ae1212bc958cb1864bc8fa7e4b8b2428930e238c2425894e32c4d86912a1423c81e4999626044f9121663a8588a325e39c2cc9f1962bc9990629a95a3649c4e8a517e3244c8a93344444bc2aa97931106598598ab45c95a7653c5f8ab969146938285112942225992b14a6788899631c4ecaf23a30c668994b451c5082841ccb30f228c54a8e4ac4ecc90b348c2fd171171662a49f05499249c3084f0e651c958792ac51cb194a908850519332b65489d8a926a4087115648444a5a0a3b029088927e46c938791526782d60615a490a665989b282534919ce45c5593b23652c9f92717e5785092305093339c8b93b29646c9695e4fc909311122945f8b333411e308890de569111862c51316d2b263434828e98aca4d43493d48444d332a2226262a593d0a15d4a896d2b2294549572364d88da5a29609326c54a4255c89889a364cd3b0cf16d29a44c9b14a2ca0c22a52d2a246c6d8cf29a9589f15a4f4aaa4e13e44c4ed1b23e1b69f92725a194569172bca78cd23a30c439112d41862764284499a998ad05f9322c5212224b44e8b519218e54a720ad056d335d452a3a5fc8896329a6f44cc8549c5786d2ae0d215a60c49d232b28e94b106638639662ae53441a6e09b33c57a2e13b29653c9194127aaa92746c2840f2578b14ec4f891a3a2364386053b15a9f82f8508b127c26c50a3a32a678ad11293833d71093942c09912c252c4751130c1a448da10da0a50ee9393e2369f84fc889415549b95926258c831a90cf564ad05496b45c9f81c45685222e3b8cf15693a3aa884393f25e5645891b23a0e24d82f9866496a05f21c8d86b097ab626c25c9f817c5396a4393108726299a4e1361e51b08527e17e3d8972bcb104d95b31c5a8568ab992087224b52a693821cc72bc4bd1d043a5e9989d897a662acb311d24e18e5695316a6782ceb095112f50533296618a6a2e54a7209388714a2466193112f10e2fc9f13152c27d1b043a5e4c48d906508569124e4b50ab82cc8728457a66252619110cf0519864f89514213e55848c6794260488a3a1861744a95a296578a688899e2464bcc0a3a4e4c749ca95a4162938af13b18649cad93726650416a50858a76142ba95b1274cd2f0ab48c2d4c68eab185085093eb8826c5a95b1662553b0ada76939314e40b64f8da1232bc588a50aa30c01901930c8d92f564a10aa186348950e20fa3c84785fcb1594348792c64f4a513b204612b418618e30c30c2d20c2882952f21c5584b9231d459ac618631c5981d44bc4bc9dac2349862cc1543495ec697f2b419e56c4984da3e2c45a8af29a30c5f51b4ec2ae9994f29a938c6a829c952043a9693834a4604130c1d4938d28ba2b4a90da06d21cb54ec16624eac855d3f46c59d234eca68276478a1104a6aee0588da1d456a762d4692bc2d4548a71660a908729d3b16a2ac24d2313e578aa0611861429193925eba850b1a21c2bcb11270f45345512a3e85889d96a9881542c29196511e55c9c8c1ab63483aab22461a54d1665493126cc94850d))
(br 102
(br 135
(br 113
(k 0 0 0x0)
(br 109
(k 7 15 0x16329e50962254c084aa762c611212a60d4d4ec47d6d11f2764840c9171412765b58526e26e3d942598498a11e42843385b8f261825cb88aaa36276a590b5c4ad91f53424a4ab021555059918d0b2b681ed715d4504cc802a76c294213b26e50a421b4af02853360414f4fc564b35cc4492a16e2bd8f059a9a8f84513323e4a43c94d1b4302b8ada16611a578a14ecb9)
(br 97
(k 10 21 0x8d27e14a9692a31a3d8c188d034a9a23e968af07b51c8592a9089089a14a2548911f08592d584b1953184a59331bc4fc44c4393b2cc2688f9065388585990655c266968b605b42d1f05512d29c4ea76388348932d42ae47d3f09d15e2969f92d25689851d4b2524d43598f0674b42ae47da10891571ecb8aea58457c5388913f47d2d15f484484cc9972522d4a54ad4d05cd3f15ebd85794a52c95a6608311e3d8f65344197f11e14e9084f01f15c29cbf14721c730a90a75345b0851692b20e62a45284199716571053a9a4fc5d5971a718d611ecb195e2ea152c68634aba7e5546354d13f15296ae228e195534968f649d211292e20e6528890892e2d883da4224d6919c08518c7b14710e55c9515216c2a4ab912c0a7612d0ce5384295e24c4384d48e95525a17c672ae9f89f87e13b19c484a511f5ac5a449aaea684b45f91f2ae9f86b14e51a1627e27e17b4fca724a47d0b10b2ae5dc8fa960ce2ae85a8e2e29b8871472a699851c538f624c2d2c784f15f19ca38471265dc9baae26e1f89b9472164cc4997e0110cec990e2aa55c2a529242d38a38418af1ec65c3f2aea6a76599420598f65aca583da5612653a7e13b2cd630b32bc2a44ed5726652c8f89988760455d2118313e4845489553444c5f14707b2bc5a8850ce528438a98ce14b4fcbba264ccb32854109328229a418af2d211e0670b249c8713e14d27cbf16916c4791213a0b2254bf1061bc478f60a39331ed3f07b2a44f8952bc17e448865082ae1ec9512d2664dc8593b24ca10579424185091214413e12c951124ac5fa82528f21422ae0c6164a122414e508a21123881fca716a2bc54a8215e908ba93f044d835357b28e1134fd4b15714d2bcc0ad61214fc2423e8852bc54865caf13a08d51d3f26650a760a14fc4a8bf0a14ac44aee3d833857a9618125a51d7b2722dd332c609308d15238ac25b457857a424f4a09391712c2ba8a08af53405b0d6cb95e4dc439429d84f43f0af25a5b4ba93927a27e50a762da3a855d3f142b885389518d0b2ccc9)
(k 10 24 0x4f15519c0f2478b12242640e63d89d284285270a711248464af226a3e8b72fc1cd5f0a71622182c47b17e57c9f04f91e2fc2fc9087129c588da0a91b42a54d06d2c41ec432bc2fc5f08907b2d21b429d2d534e704a97e2649089f14e2245494a13208947cb392a1922424b4bf29c5a8389720712e4e709517e2e4af03894e15e3e8892ce152739620795ac25c25c791ecab91b13a1cc5886716a2a4a142c2dc5f82d4af0b72fc9faae4b4508e704843ea9a18494858895504504144972e4b713227c4d4e714d15e50a3617e59c90825899899a6a3d827e9a925604b094d2fc5a89692e5085c96239c0fa5896e06b4845895215e20c739211522c4106588a91b42c48929d0b0b085c97e3094111f2c44fca14aca30584aa8498d64e42c9520f61b4318891465385849094e184c903e926484bf42ca0827e9da161f43d86f28e5885b90623cc7042aae242274588850a94b42ae484a795e4fc1f89f9550a12754712117d2bd4d03894e96977085296274b71ec03f19ca10b61422586305b8539423d9925dd754ec162428de192157504b192526a508a7a5a4f806f16119c7b162bdaa605b14219c0ce5a57b57c5894e9d8adace5dc0ce219632dc930648b14ec4f82742c53f4eca592d2dc60d5f14202d4a90c91c4504892be2be5898e9d8a98388611621524e8219929d96e2b64f85ba96b085b8508f64fc5789f2e6a3853cb14e41424fd472a64b4498b7495331571261724b8a726614204f942d09914d4c093908fb0a56ca69395043a99505bd2d5349cae2a9832847d87504870a68b119c5049a94e6547b07516a27c43aee2be2e60c64391324c55d531a72ee534ca9630734851f0afa429696e0af19c2a6a093e5dc5ba522662c42a4a71b72524fcc91772e49b818e4191f1625487d0c21532c44f5410c24489b8ca18e468b513f15f15e8992932425c5893715e2d4b924c2c42aea08b116a19c9318c57c4fc972f6c289d16a4993708262c25c8307e1cc339331632bc21c632842822c49b9262eeab96f05e21c085504508b169c9f94e2da998f6133020a7a4fc9ba826489e9621922c59508925a308398c2a824684d55f484324650528a90b625c449392c4a093720c13325c710e630a368b12e4b74ed1b0b114b2845796d45c29e548871571929d88d0c62145c85c85c8e208311a25ca9071274ab8d212a152152ab8e2194930830549261a471224184448953240f6548b92bc42ac212a27414a548950ca68caf06214f2b2648a50a90fa3092627a494968e227a42827a64a7e11a13f56c5f92a1f59704192a5286504b23653c9293d1c44b49db0234a4212d06758555135276a688b93313528c5652d2763185ec44ac25280ce4752d2941f89d146dd8969213420968f6ac91f1934ec28c7313b53d614fc4fc4d44d5531ec27eb09675542f69fa9a13f24a18c7b11a4e8c093f28da708bb161122e29f8854744b42b2be05f32e4686710a5782592e2be49826e3f82294e3d8930de0c62c93aab85557114f53429c29c872be4ec9bab22a65549294d26e5656d46ca111b03708517c1f49d11256425aae29e4dc29caba364fc3398f24c4d49c9572b28f8cb826a508a90f4484714fc8e93d1390fa5c5550cb92e5543d8aa99924d750972742a4a54ecb142cb3))))
(br 133
(br 141
(k 9 19 0x16627a5786d1462ea448b707913b2cc9726216e388cb0a92d4738a88951525c82dc951363caaa224750538da5884c8a9133284588b20388b51d4ab8e731a31d550f2284448b119c166c0aaa1775ed2d030aaa5a8e72843c8578e31550da4ccb326e39d5105a8a10f2aa8e216d09e5099612a5b8891321510e716654aaa0f2c6830a6a5882c429c4b942578b530e59c718db1330da2a4e706d12a4c45496e1992c46558c8313d13f28411f26a538cb16e12a548278a72848318e55d630b71d44ca421062345a8588da03e899332419623484fc3d9623c84c89b25c66490a4615e4a8418348fa59824a4aa422425982dc598c71444d83594ea895213b1352cc3e82ca3e5888d13a2542cca9132604890bd8a311a2d4752e409b06d2546593220caf11239c5b85b96a04d95e2c4992421f45389531c598b94c53905c92e4cc16b2dd212ae2d431818caf56c9b0b52664485787b12e538c1a7e17216e2544b84f0f6988aaab614e64d3f09718c1b499142498ad9392662ae9f93139c1ce655551515d4c1a4606316a2245b8a926c5885309884d9121ec6306b2b611c2647b04b25c9329c2bd330539269f8aa8af2629198e38c2b24b435a57853a9eaa97557c9a93d15729e2aabb83194225a9888509ea4225a988a9063284af131157284515c4554ab8aa88307529c2181095522c579261162ae5787e0dc1b41953309755cb726e1990f65b83e87b55419d3f31c2625d492abe0f431c3887e18e25d8f18d3b2ccc9)
(k 10 22 0xda97d4e55f0ea23e648beb2a2fac1898ae217944d170af48c2c4604c795e23e54899ae602ccc944d7d55c71ad60ca6584fc4bad63882bda72ae31c4d91f19638c990972d25453b09592a31c0e2598959365a81644589715e2543d92b2a4519060830fa5385796a31c6d8419665881062c8b32c43899625608351c95a7659cbf028caf33a5c46587b20c29447c9da7e11f4fc4eca524657857a26a389f851d3f32d2b12f5cc56c95aae50a9a16a16f2bc6042fd3b1329f859aae53c9c8c70990994e41cc2f94260c91ac625c670604b9a8e25ca107d0b328425c7129c2c45bb061624c85193327e3d82c4a74e48309d2e21596144b84595e1344ecc32844e4d38b89324bc5c5573063e83b97f18e30c53d5908b2cc22c1f571234950971572cd1727a64a6a14a0ce5084ca565a49c85085094a418518528972bc638419964e4b114712e0d64189b142548cb849ad6648a5899a8e4d49e8a6a9e1423244b8a390624d3b14f3029c96692826a9f8a526420c890598c2649690610c422939025cb91396555535a39cc92544283c88212a3089d16a2940bf31ca52655109516431c20c448c212e4d84b94e4e40e24d8a31062bc30c1cc618831446b06b1841ac9597238c554a754412e3997b0610715541c51d1722356116a4e4449660c222c4d9391122c812e3394b2ce1d4898831ac5993923ec8952038aa20731c45caaa19225c4699116a4e4449660e227e144578892cca70a9a7e8f9521322249ca6ac089984baaa59c5844fc471122aa62c6b1842fc5905caa2324b302e4a31ec99823a7e2240474fc6116a4cd8b0b22a2324b318e2084a8b314658c428995e42a69f853849966bd854ade58c56c5b8ada564fc5994d28e638618c716e2d89594d4942a66389313a1ce548c31c632c4745496e15922664966ab825d5727e1645996a37a11d4fc959726842648313f2ae1ecc94cc715c41320bf265390821323091d1062722c8b08d6932448710835349508a14d06115e4a9320b29c88e8752e41122e4a318131c9986218e38ae20bea72b88b72fe1391fc29cc716e4a85f5514cc578b53253104b8e20b20ea264b50548e24189897ea38418548b212e359314ac1329f8a509918e2dd2b199256418712541592549796613167438c55cb32542cd251574f57b13d2b2de81cc951344c49d93d69c5c4b52a26486548429c6185785989f92e58c4f2ce116618548b50b25385a8b315e99aaa2ae05b16a57a762c28f9370aa8578aeab93715121c2fc2cc4d8e64b97f0954c452a662e25644dd354fd1d0b795e4fc4c857906276264439530a720d590579862fd631974c499852a3aa38a589987f06925c2cc9309726c4487755cbf8b893b1ec25ca713305f15b26d5708d1611ec429661664852508b5fcaf15f2b24ec4ca5e2f6166909332fc2fe23521266554c0a6264855c970a698655c4b8b517e5192513f2ae1eca71314cd2b2852d))
(k 9 34 0x4ec989530e2bd8a129e5049a8928da16d50428d4f27a4dc9d9355d42855529a276978b656ca793714f112368b126ac68b5091962bf8ac94d4842b24f4aa92129e28d7b16a5d57117b2824942253d26e53c589352624849f0b716295a361b64ac2422844dc9d8892cc5c9b626c284a30a9a762e471b02172658b51ce2dc4fa3647c1421e43a95b2a653c589211064dc9e89f26a8d93123e57ac612e2856914d0790752e44f92b13a48421c5c946172368b516e8d8b154429a4483692329a5c9214e414257a2e29a0db13e16259912242508b746caa850a8e25e9b8518b50b1485230cb0a694290a562764dca38751065784ed213024c4b195527a8f8a8a2e5249c8509721b62e4508f2a5858812612f52cb12361428f8b736d4d27a5f49aa4216644858aaa11b050a425188d36d2b0b71d48e8589214e46187917b0f225c5092b2e53f18e55c1422cc57a4a0b914225cab8e716e31c2c871554be8890a11415c4d68595b4605251624842c446a7a2469c894a568d93522e20c8ea6649c648991524b45c49d94f0e72a64ac9792915e6449aaea33c9e94105fa821465c4a116a28eb48b149cc083fa5a0f6b09310a1484618b32964fd13)))
(br 99
(k 10 24 0x97a1a9c829a48c6793654c9989c92615a599525a4588c94ec08526d39192988598fa2940f229a4fc538a8a4610659952294444ad0ad2641669c96a868811a22726495e14a4e84ec9b01669daa24d87d1a22c44e9920a893a2d4c914621c58a6203687916a9c9362a43e8b12b221cba8b210a2744c40c69f93116a324b110e0b24a8a30ab4f53913b1922ac919525785a89d059a765495a2950b08d95616a32c8d8ce15e91828c672a414e2624c93f46c918b3091a36246658b32bc830558cb0558c22c49e94a9d82ccaf2a4ad06515226426411e9d9524d8605232ae1547d0af56411e4ca6264848c2eac0856a5e4e53b29626c5391a2542821ed231560f6a59392b247c3029f8468cf05520d2f2a22dc578598ce0d21ed234ec529526183d82c624cbc93213292a5619c408398862565494a2c41ccc90a911e15a528499921cc3e85290e2c4b30a50c92cc9f852ac62c46308d8539322a4b30b316f2e6a58ab1ecab81cc5f58caf0348ab95e5989f82fc52ac24946751cb48598694e44fcad4cc0bf714993321320085512642fd6f594be91f2952b09917e2dc5a90d0b2ac25787d12a15e5fc9d3241f4344344c92144a8b50990ca13f214274d1164214c90b32d4af18f19286a720bf19227a9c95e14a8f92b2c5311590428953026487d09f8fe1f4378ab10e5696615ab185aa9a4ac4ac64a461c44fc7909529425615a3e8918d2325632b228e4aca53442ac214d113a2d5311311812621f4b3246294a68870f24098685a420a92b41620f69089d8439624bd3912152c2648ea466584849c947222b18a30b548cab11215a2d51b05584d95a9195224264832451d3b2a4998568c22429c8a52621c4a88b5169224c343495a4e0a6a76166648604a88a9a724d8b316a1925789914621d3114a1863441322a48f94a958599920b312e64825d634ac9b099059324af04ecc95849e93f2962d4a69474c52142c4191d24e96815226458a3a58ca795f2b646ca9a6605495e39d4f10e22c931332dc1062be49a9e5594b05586d46c93162598991a21627382acb308d9525d4648b14cc7b04794a34858a3a17e3993905a8a51392365488d9114b4909663448709996226455906087474888d114a45847458a72484688fa04c90e4846113a27a0991851b17e2549308d8b22364a9520591ed111212ac6884a96212a5b95e9d814a6895e1565494723a5192705d4a887d272a988f87b3165e4aa8b74ec419569583d813a3e8ad24e9088914e1124fc9505dd815d454ca6b265fd3d4ec14e2cc7b112a584a98513d4fc4ea6605391f52c2a2349412ccb4a7649c4ed1d0b489d95e07b2553f2c6a591d2b20f64fc539692ca908a35844b52b0af4941ec1ec53865c5515e59a762242a22049ca76b6a9a5484493d29a2764a94a27613f4cc11a5284e92130a52c4e5931ec294b74ed750af494d10d12d22ea59c9ea7e0f6598b49510af2cc5a48916a5d54b444c3099aa2166969390558a89212a44845a8258bf0cea892622c55479294b8a7615a264810a52241669d89dad228c9ca22116688a899209981847b121194b30b69661b49314e4c91105994e4cc568730f2534a94ec1ec5f956047a42598a92961b45f84e4bf0b34847b156648a32bc484b18318549562345a8792944fd6d0a55642954d0234b7564b305489090a29c5d4612ccb199213a14a549126185bd510af11f2aa33a4594a14a14e498f614a59a76276558a32c4276bb84ca7e16160c10e4dc538812a45893359c5f9755a417f4b49b9523244c9331a25d5590814d49e85bc9d1a22a4889471614cc9eaa21692a52507b12e2cc0b2344bf10a2b40af264b6a7e25c8892aba8890951866484291f4f414e2bd3b0b347c8896223e54a7213227a5d581222544294b12d51d42d0f)
(br 90
(k 10 23 0x5785796614b3165990e2c53b46c5dc51a9e16f1269d94722e2ac478bf16e9b91d0a78b914246cb316e10229e9b95e58c2e42151b05c8b346cbf8a752c8e8579621665fa762da46d3342c4ed2b24e36c718528e32224ec4ac9d93d21417e9ba96192c082cd8513b2c29fa66172142a68e31b6939861812bc2e51113d14b2bcbbb4622499b021725f94d0b35cc58a1618b2e55704b82050b15110e9f9530631ac559665dd3d17e59d1d09ea16266a7986186958db034a3614b2cc0f22fc8142c8895e1328e82245b8ab15e2754b19217cc30ab2c46da7618693a7244c1562cc872ae0c3166388bb85990e5caa20c31c4790430e25f9811592762ac30cbf58454438c6189fa564cc8d9352e4a311b16717146cb325649c1664393d30c718518e316622442c9936a5f90207106930c2a4598e6166b78851570d64ac3b84796e59c61585130c313b2fcb394d02dd611862cd3b44c44c9989f14e1265f8b322c30d2b059a268d82dc534c314a2fd5942c7188992b1c614729aaca1627e30d1d0b746ca328457c5dc4f4a90548339666193d64cada760711722951d2c6152618bf15e17e9d85796717e40823a439662949d8af17e5082ccb91b50b09c98695a22968588a514613b16e05ba7e9a96b2b65194232513044ca113e52844850a7643838a164446496608f16617c52a26559271c636c2846d8e30990821b65b4a1272604b324e11b14222cb32760821dc5f24e1b51305b464a962c43c8b217c3684d0594e4c08a6a4e25c1850d0612a2568aa13209f2cd1312e2c45590b4742042c2ab9322c421c8b9131b65094a5785054d3265dc2f9612a229a5c464961282444a885f5649c9a932a6048e85b4850896042765088652c9b87110e1424ac5f0e315a649392229f82b44988e90a64911024d3b1c6ab887284b30b6893a2614118c88889a9a15e9da960894ec3192b2fc6d9422aca530c13f28ca08da10c4985592e44c11129e1fcab87e0965781ac8124d0b15927c17c508439269989689344c1144f49305290e52d1b13d12c99827a269d824d1b031216889132acb32561462164990d25627c5097e0672cc4ac9da7216639859a962e2204c094a0b8a9a4eca521a9398638c6d972ba82cc24c4eca109d9669f8a713e1b48715638c2fc3496e8985984ec4c90b2cc46ca365468c2cd73604558db14b15b0b34ed811561b5131c614b16e5ad1304ba162ac6d85f4ece4ac61b69385994f06d1472cd1309713f2cc89a3612e589271b638d592bc0a969417d932964e4ba856b0205f2852d0874349ea7e26e2aeac88d32a116c089c8c0aaea382790e10e19c858a60e24796649cc30bf13f0c34eca10a32c428442c326ca9614ecb316e2c46d8ca08591b226b2859a7e4ac990af23ca08519621e449c44d3f2162b247cb291b4ec9b89dac250b6a1621662164acc324e46c6d9421e489b0a13b30a186899421e440826962ba82bcb88db11620c5b8ab4eca78c32ce49c3c8b114e22647a7a0b34ec9e8af1869683591b16286821c8996630ca929521)
(k 10 23 0x4987b296142344928512661a236a264f4b7055a264f4998d10d142ca58460344ab1425ba264f4409115b45382ac8593328452d6116116629d13085a36688409265c8e305d12a2343c844c7b4742a82307b29a2ad590539592841ecd12229f84194a14b4441422ac4093f44d6124ab68508ad0ba1e4294951594fcb393d55cc31131265880b43445ca7a584a5a161662840a614259a7642d4b095294c3053a960935dd0b10a8d8ab91b1532c62dc478b91262968d93d4ecab0c315946c584a58ab1ec5394159c4ccb10ab88590a9f94b14e2361864cd4b13342c4cd5b1ec0d628c5591b3445394a25c2ae28c3d942598558c949c9d1b638d510d589346cb989d9661a25f82dc14e438b30d2204a685489d3244a87930c368974ed4b059a9ead82a4302409922e4b3236544a08d116299868829aa791f26a5c8f230ca309994d2b64593f1750b952d5317e0bf13a2553b172598194ab8a74ec5492628c2ccc327a2aa07b1f4358a713d555531555cc998c309e9722765f8c92cd4f11f2a611f4f447c2c8c35d53f0932e61723e92e1465cc998c323c2e45183d97e59a3a8585c8ada6627e1eca316630cdb4e41e4738a50c304a98634430ca929417cb4a262ea44d5b236ab86053f15913f44d5715746c6d0a11865445c8aba161728da9a0c31024f489a7e2945b8ac8a524e214899a232885827a5650b1cc4d4932665c8c917e4b8e3159097139235571922844282a49530c5f86193a59885873a26254518d113a294428bf0b3152618e329c0739465c8d146c4f4c909ea766188d8b92ac166998792fc3443449915228c23c4996e3240d15cca98e624c5993913928cb902a4b95dc528430ca16442a7a858429810ab0c21425bac215227c81053953284c30ada7626a619a22ae7392744c7b4b453c55c27e64821c935ccb18c095616661a9e27a53c9694a25a4d55942c2b4508d10d109716216e54a16b18b310b08dae6c2823cb32fe0b35cd1b2ae5057708b15727e59ab62aea685693f166b18ab3245fcbf13f30a29ca689f8f655c6114b5344b43509b8c229d692841424b41ecc0b1a2146114e348c09020fa9c855050a964e89a94b1e44fc19cb30b31ec5b85993f2b45396b2a452ca092d1524e49e9a261a761a2346858b32b214a619462ae14a9ea4e15628c1a221d470ab0da15664a769f8ce85491e5b8c305085096e32453d356042ad4b14b17ea6829650a9a61849853d4d30cad95228e2d6ada4e3d89d93f29a29a9395b0559425f93d11e1425b94a0a10612345399227430c4e8932761a485061204316ab91b12618627a254a74eca90872fc10ea389f264739668989c8650652c65b87b1660f6619b638d21))))))
(br 152
(br 114
(br 137
(k 9 23 0x4b4296ab87b2849484b4a5aae42813eab86e22e5aa2211110a8b94b6ac14b57c6706345c5b01ec42a5aab842a9648caf85c8a60dad3a760bd8968961fd7731e15c99a7658c21455ccd1ec2989f09f57c49d2309485a87f48d7b1164ad7f24c27c4d88b0851cc276136a5aae5545547f0ab9122843fad2608304594844a81b4a69451cc18152d5f0da514909692aaab992182528b101841587522c36aae14c3f9725583d8bb93b2fe4cc8b2ae61ca983989d9162152d01f49f36e45abea1848d5f0c913b2c4488f60f64a45254b2be17e065494c107b344514a10c123d2315f24c2465f9174b448cb90932d42345093e4d8a28468b91222ae5096952c9085c9620f62925892112a2940b2509822e41ed292fc296488a14b45097e1ac55c410a66149e8428ee1424188f28a0aa3e8508911625c92729a6481b4b90a2294888b12d4ab13b19207e2f6458aea769185c93e05b4ec4a8b91a20ac1dabea195e085344468b925a2d40924a47307328425634a4213a294136a293f1cd110732560e65dcab14548cc10a49424a4852fca305194226c122558a325228a48c5a54b4445553b1112d4c105a9424981a4bf0b54b52109b12328c2852d07b52cd133c2d42e4bf1366f84f852d572ac51827c8b50c28d231be296494c113a1724b44292215641827c811563042fca51261264d88313a1272e455c612242e4a18df244b511a2460912acb48a326c539550892d4968bf44490834894890841a96b486548c5c829c9d08528c2964a8852bc28c4294a0a32252d12d1465c97e6881ec27e514cd07ab08ab69c2bc8509552c2d4bd96909116a47ca4a9619a99827a42c9842896a9617e668578f6bf815e5f99a214214ab057b1614e9d89d956af9910cd61c17e66aaa129714bf95928ea5aae1820b6c092128a9385392717e25a6685f90a12d2fc4989112a458499722d543324c3)
(k 10 28 0x17202ac891cc368750652044298224c4e8b501a455a8aa488928415657832a725885088949c0ab2249b1be6144689d12a34428c2ad391125f8fa474124388810d22c4504d10b25283d88f182142518df0952bc23cb52445641a4a126eaea464ec399410be1565b86d11a20c9b2a628c4e4a730409126c328d25a8284b52c46f823429644922558b51626385089f0a31265284d8a12dc589a28da221570b94b42987711226cab0a98852dcd188928c26cb509495e4ec4a54d0af1469c84449cb1e4a4118608951722445083d8d25793617228d7f0c11a23344e49b4942725584d9064eccf0449392524d8ab18b334a9a3691a2e058885272888b4a422945c91b48c5a94125ea18a295d2725a43251b0912ac528a30c92d43240e6b49a25f8518c92865c853cc91770c94b5530af50c17ea99729d85188d8c954c949255544b410e2dd4b13b4b4a111228c6385091709722e9d97e041a6ea582454b54c8b9561362749489489684e9424494127255a360a292727e50c122aaa96348a597e614b094209e40830aa29422862452d23a449412d51132c25226c07f48c4892513a2549b24e558a728608948c4e8812864b4388952346586596a2fc4a49688914e5242952714726e18c948579964fc50d2709b95e9d97e116274578578a54dc26e5f92a12948c638a72349f9060834a4c125e68a22092a9688a3e4846485f972618129306af9961925742845f9729685f9395545a8284ae8cf28c96a468b92724a22e25a6493729627ca092347c16a2844d89097e2c517474498c34cc32c09b2e42d4449a10b954c2e53308920ccb0a112e64a2e22e91893153065a2e5c956524aca5a484a59414ac46c2365c85e49c8b952cc128e4fc939562c42825b94202768dac64d89494d2aea58972a6608b91422c457a6e0731632ba4e4c312e186a59371729d88f091284a48af3242e4524a750c50cbf0c90a59862bc5096a9982851b0d2224589460dd9424d9590a61c4d487730a5840b526d1b17e45c93854d2725e2ae4da965c89b94b4e42e4245690e220c468974a415f2fcb90b952c605412042fc26c6948427a5a88b13d24e4889995e2344a84aac228411a578972fcc932d0d))
(br 111
(k 9 17 0x1a62445f8619565a44b9371662762fd232e4908d347414f17e9184ed914ac55c335232b218a334aca3e6982752328c2d45f95e36d1d06daae06992b474559324e4aca7647d212c4296959420619722649991f47529052c979a62dc9f2462e44b4c58459232c4bf0999361369d89194b27cb514b25a25a538610b94ec2e46992d55d2b1590b12644f9494844ac75058cac9a65886293216a26cb924448c8344c0b930c97a2648c5f91f26e2ad270c3055a9669821ce30a51a6af9531862be6d89b94b4a52f252618a12d21125a45096250459937172186718db25a9d8558b525a2fd270558a14b42fcaf9c62c628c619290b91632455f0a10b9186559c62ba97a9614925e4f4af9725a85a84fcab2449c8811621642fd491c6aa86285fa5e1622fc51d4b0b127c871a74ec558509864b4d314b36c24e71852a9236c2249b0a1102618a4a76a0a5616229e58d4b2de51c1865089394733e5c82bcb917e589561472c53b0ea25651d2913909f12213e554ab07f2d4b92521724494125a9e8628bf1622e47185c8a52cc61a5e9185c84189f2562e55f0b712b172978ad96b2ee27cc321c2de8ea761d469c34c5aabe5c4aa8a107b2e49144d11)
(br 105
(br 150
(k 6 17 0x9d17e30c3684284493a46ca51924846685f96a8baaa5793d14e484648cd16a31c619223144a89918247c8e913)
(br 134
(k 10 19 0x6489c93d13d246588bf1b62cea596a1922d61924f5175a49c8b492317e36c9c8a5296a488ba766084e49118226ea497f0695a4a5aa215f2466086d15e215290a119292858a3a16229a50427d49048abeab93b19260a2600083132455cb88871964449126e5a82d49127c5c4850a6a6e4cd3911104e58b15e4889f2664f42c96a1b426aa48910b52bc5099254494ad202a84d5a46193e2d45a4850888bf842ac6b4842b020923b82cae24f95152434855c4dd69089214a4ae25452909ea9648ca888b8b18ba42a222d4188870db1dc9e855d630894444d8771a45c5295a4910ae85a8a71a5490a5aba5084381a49b0eea49655a425ea4a9e4f4c915b29a45c9e9331b64bd393052705a8a58ab25248a4e44c18293843a5e4e4c92a220c8ea7e09b2c48896909d8b8a22489b134a4484895719644cc9013e44d7f1360912d4284888bab8ad2449892760a11330a15ac9b24eae9926082244ecc15c4d298923a428224b10d24445c44f982cc8acaa218e544ac8db02ac9131c31c9b2de38d4b0db4cc296589591593245bd6715f4bc6d96a15b28c27663a965ec26c08729c9124e2cc892d51109b32c062982cba22b4852d974dc324e74e42142442d8a132429a52c9e90a15f2157d13d32457cbd857cc12449e8aa39d3902349117126cc957434a9c891142504ae8c20a73246d0550b6a72224429825c4528a123a10e304c90da255690a5a721624286d142a8b028d817e588da02d4715743e9626443985a90213e9388d1641c85ac24a5753b57d1b1814747393709118297a7223ab4849c27d5d1822c89b07250853c24c50a5e08358cb8a7627689850a4e2c94d0b14e559053d69474bc8c105897d4e4509654bc2d45f4c15244ed3313b44c245270835342ba5094329658c0ae9425a8974754929a30523050a3658c47450a5e4e493ab2348af95d2ca4dc56c244b294916a10a7648aca32c5a87d16530ca48762ca2a81f49129657a460ab57cb28b285548d1316b2ca938af89d8cb2ae5240d2a4982292d0b0610e58d654bc2964bc93922ac81dc99aba12eb48b08e65640911cd432b24ec9f9372d2c19490b54f44cd3947446c524ae8b548c4e45aa962554d1650a7b2a0aab2848b0a9195929a29253d1d15f4fc46d3707724652d1314d49c18a32c6092249c29cc34bc53c53d3b18612eb09274cc6d32521)
(k 9 33 0x22e449592a22a2349550c1264314599415a422eae8912d2515711690286b499a19ca10971a44189f169244428cb14a2bd170b519a5a4990cd565330aead25c4ab9222caac97d2a25149e93546c4f9611175fca68c091750cad8ab95f58c57c66a8e2d251ca495929a998a6a9690827c8d8af14a8b88b92209146cc12c651c264ae94d0a799aa496b2c22fe8d834ad29094548c2aa09948c999594842fc890db04ea464cd211549b12a2143e85899a1368d88b89d1621f462895068d7d204bd9811321022652312a20c3e8c54cc8d88516a578c3090a2e48c4ecc119622e46cc50fa15e4a9229c853c58922274558c12822bc9e8b34fc28c6289f15e19a598cb17e2aa0c522e31c9114a26c65aba21445c4ecb33343044eb522bacd82ac915a4142668ab18e214b48915c51b2a29482d29d8e345c274564c12a24e465c8b94126a31c4195e2944da362452513d3244849d8cb066a4226d5733261cbd899aa229a6196f2962929194504987710a32ca4abe52d3914a122739412aa2729f85055d27248455a3632452c6493f246545294ac46c52a5e22e485270a11812f209f46c6d92f17e30c4dad2524949820a149c5281a4165275a4c125e4f4304ae9b656491040922305390912c426c1644fa4e2c4aa9691824e8b544413e48caba422ac2acc92225244285a94b24657caaa8a2bc9f8ab8af14a325330cf46c14d2844c8c9484c544c2e2a684cb0212b27656d5f26e9097b14d14d4854b15d04d1ce4aca5a421333357d2da5553914726614d4853b326664264998cd2aa4a58124654c44a4a4fc2ac2c49499a2bca08b346c15e9c95d136888b50af09b2429c88929245c4e53351444460a4e32489a3e059334c08a4aa2276494b5ad24fc8d83351b25647d292222645a8c927244d1d)))
(br 102
(br 137
(k 7 17 0x28a296648a28a112a45caf0b92d42dc910b0a7e45d3305b8a58598c32848b51c538a5a861655bc7b1262dcaf13d19d5853f0a10932dc5f92a648a58a395e1f44183d8bf26c538e32652112112d23a5f85ca46126aa9331fc2e41dc8b97e0fa50896a561d4418652fc608914845889096a24229aa3a4651a1655c8d927)
(br 147
(k 0 0 0x0)
(br 133
(k 10 22 0x468b70a791f28e579360b589358caf1c62cc31d6f16325c29d7b15f2ca998fa32e5a447d6b25422e4d860d332cc498c314e5081f58126a4f429cb58e31662dcb8aca47d3f12513312e5094527a1dc0b19064cc9b63c1f4c31660ee26cb0865604af04b8ba6451f14f2f61cc5092aa583894d2d25a860445d6923e6493b14b254a681862ccc716a648a313d1825784d90213d324b1196af85c56527692a720af0f62965a92f0a62945893625c5385792620c518e31964c8a29350a14cc3f8a313931cce8998a363c08d1949f8c32660a750daf0f66489fb3a06518658c99992c08952bc0b32540c6538b4a7e4cc7d13f1ecc913f06757c99942192958715942be0632d2c09652843a8c0a2e1424fd3b0b0b0e4cc9507d13a29cc732438afa13b16c2bc37899136af899b26132a18af96628cc104c9423042544ec9fa9e29ec089f8a75ecc9064a7a534609254e54b1965f84c94529a28c1425185990ab28294c0abe132d394d0618fa28414264943132268a551c57d7715f60c12a284469652c23255f29a4b95e0afa8e9c84b89d264cb02bcc1992534958911963e89531d2305793324604a94612ec597f2be2d56315f2c299a563020b552cb7aaaa385c44c9962e2469220bf4ad43179065b5a0952a29992e1894ccb897e664b7ac28e82bc5918125c5f867c512d24ac5f8a31224a8b50224a31946587b27e27e45d2b2960af2d4b312240a725c92515928e17e10238a20ca319452c7b27e1ce53a721595749108927e204a28b9266958619451ce4945b8b315e0b2998af97226639c598af45ca5ae260817e0772848e95e4fc5aab22444096916447460814a4fc952849e97e1429284194e2d4994846389d857c5f9a731cc994e1065b8b517216e31c970b92e257891a962be52c671337049fafe0a714b266bf92a2989594b1ec2e4638af2642c64fcc19332545085095ed38116578b318ec183a0ea0952cc578a157c3d88a17e31c4a8b211f60c8eaba2a65b86751d27e564b28579029d8638b727257d7106392a0752544683d902598c118627e5b8638599420a25b8b22fe57a42b082cc4ec508f612a5ba66095246bd94e04992a5389996eb184c85f8b32545ba9631231c99a4212119c266b893b1ec5b95e9289583aa7e172c086182d4774fc4fc6f04a94e268af57c14e5f84a98e4c82bc29cc757c69c63b0615e1b829cc711c2bc772de06398653ace3188e92112a49426a7639d433252d059942272928574974746384ccb91125644a8a5065d1d2e4970b9264908e304db52112cb94296827a2452d30a38ca789694225a8e94b2e44ccb118eaa84b8c116213d25c4c95e15e1226597212e304578b32842e465d3923463a460a8a3a13d2042bc598811222c8e34b4b902c9429089c8991125896d2d44dcaa84d857ca714245c91a422e4af0514af26d4f1121550935745c45926c4e92109b133224950812e24842845927a20c2095e16e24ca74b42ba3884b8448c64844884489b24ca709ea5a4589da3a1364e84d96e2c45798e0ca112093246614c726ca794e0f622c4dc6528418f1749b23e588329821121448b96e9284d89d97f04498e2349b863886af8751974b5c5096b2e08d4858516553ca712d14e5c89694b27610d3d13b25a8b96638cc90a10579235149b0912c44c8c1060912234aa8a128c9989508932c324c739d1b)
(k 8 21 0x14912b58ca5846a7224428cc3059304164a4ad231c8e89196524a4d4ac8a5a5e1428f8a4923475370658a148c8f93f20c4c82e4a79370aea82af853a464aca1050912246949391724b8304588b948c9b959554578ee4ac918c716e2c4909390af252244638b71724b8a222e244508b10a10b95145ba8230438d3716c30a574ac9292425085092626c5984b906328990ab93714e2cca1123166294638b732c42844a3e37812e9bab258cae9372ca24ca28a148c4b97248448d391822649491a8d8b51ce2fc6492d))))
(br 99
(k 10 22 0x4a8b146c2acc10b504c9060ea1566082bc609362099206489e6088530c324a397e11a528951690ab324910af106518b18c92c5230c1055982264a4a462c41432acc10c32d4c90c94cc4dd3949c2462fc991274e4cb0b51394845645a981099484b48658ab4e44d9222720ab1124d81064da969c84c825c4f26c528af29c26c8b58c518b33040b51a41acaf04f48c739360d62ac3d94310622c9109da7249c5a88724c4a86d09ea7627248caf95e599928da1a09194923656426cc9186185210cb09094927a5a52318625cc09925a88d88d9929f85a86584ed1b325214cc3249d92f1ce9c81acb516288a1a47c4e8d14742952b25a13712e1bc910a7137474b51ce04ba722969b89b9235a4378b184da724f4ab1ce189224869392aa5a92216a4dc7395513a4b51d44427696858a6e52cc28e75640a98b231a964cc918a318a27e9e8b125e04f5630f622d4b18c9994325e112518b110e27239cc513309b2ac51ae24882d45912e599820912c42ad3d30a26c2448d16a4c85741124dca889e558a587a2ba7386124439c850244ab5751d15f27654ca193327e23e14c47ca30fa09128ce727e2554b26e31e9189fa7a2c497a72688558a716315621454cb50da3187b16e22ca1857c9b15614b12ea993a1564292a12223e2b8952764cc4c8a8a3a4fd3d04349b0f6a589d28624caf09527a58826c950932741264894e21457caf09d2c4d104e4358f62d49b15e5989ca5e6482d2608608ca182438814e414428c59982338a50a51269591d085029c852fc2c891594558be84cad20ca5595e2d2132578194af1569c84283a97d4e54904690a9598215e2ac931492d22340f49132d230518274ab145391862942fc5353b0750ca5791f0ab0ab4ec8fa8e6085289c9a248858c345392bc2bd8148d4b0cc8a757ca58650438af57ca5a724ac4742724884895e91848a96559622464ac8e92e0ce0650b24d94914e2cd4b09148c32c5f94b2c41d448848a563896a2562565a4a48a1a8e468264912ac0e2a489924a18a21434922256234489a2608314995c48ea5a0e650c998b312609e25c4f46094957d4509213623c5990a27ab48162be90a8ea722762663584b88d95e2cc58c6189329d5f0851665faca12e2cc8e89b15404995e2dc559369c8d788e4ac26c772740af104c104f214731f426c1821f55f2bc3b85992616616f26cae93d27e578b194e30c3b829c29c9b18c3b85992630d5f07d2fd3b14905a89113c3e8bf2bd6943411c0e65787516224c46a1a2de52d2508513a8e813c7d30c5913d29647424c9d08b1564885989347c9518717e2ac18c2f8539862ac4889357c2754b0851ccd11491491665f83d84f2bc2ccc308f1665885792213a2444102795e868b289124c5942444f48526a2d6b295e6884c92a918274274539221cc9504892a0e84e95e1223452505392a1a84a88212a2684d83992a2c8b54b4c94850b)
(br 144
(k 10 26 0x9993f09b52c4ec4bca789b2842bc53d1b45c4ccbf4dc1632bd1717e4fcab0bf26628d2b00ca2649ea7250caf2562848f099aba5354905f53d2928b8bf1331af5349b18c46d97165099534a548c324ab8598e48bf51cbc8beae24c95d44cb18db13f30d3b17d4e4a48b18c91712c20ab192a5b1e13f51c192a59492bc8da7609b296a390a5751309b4e55f17159452c52c2dd3b23630c4b992574b2939292998c7a4e17e1a4598ab93f32444cc316b524b28db5a411a6496319e51d3708d93627230cb31462fc5945f9b69786bc53a9655c3244cc9ea764c9a90a362451d4925e4e46d8579392be55c5296546c3252753429a5843389f2bc2a2be94d4ec4edd93720a724ea697d17b2665f54729628e979430a315e2ba6d8b30fabfa9209158c584af14b5257906912f2c2a396327a16346c29d4909f5ad655a415e599130a12ba6193d05509b46c938a15942bc4b88b27a09e2853b2acc948d0d0af0b32ad1f1ce4b408350cb297f0ce5793b1362ccc984ac8544c4ec2869c8ca12eb292b4cc1bc9c9460630998c64d8bfa7630caf09b2c406522caf2fc4ec9e9662de0c64d93f2562fc378c352409b45ca396512e2265ba662441164d98627657d1b12517e4e49e90d0851f44e49d933139214b795d15f60c5bd1326c1944f4a70f6598c32bd6932427e9e8579130af58c1ecbf0bf27a9f8975a42bc8d1465582722fcc397b434a689ea7e594388429422ca2449da660de5191b57cb504b8c61425a829c9b1865bca39921a2bb8af94711628c6d9321a229c5a8a32361f811d472ac2844d82c9a25b8325250971452bc5197f15f5bd6b25e0a79925388730a3442b2b19951925faee17e324b715d0af494ab045abeb3a9210d26c4f4b505a8a120d6329213326d3917127a2265f9662726189c8b19325242c4b888d9324f57712e5588d8ab10d4e4910a396e16e5391b09b25c29cb196f18659c630598a129e8689717e9f9929da960651362c2558a5a7a15657d871a2578324b325c1465096a16a9fa3e1422bc298a31325a4132488ca06904e8b760c13444c35174c9284324284b71645382dc578974949105b922329360e224a6497e14614d2de418911924d93f286a3850850a9a28c4fd434ac9e8a388d9955a42bc9925614d1223482457f2d228c4e85b91a2ad630694ac2bc99564d10af16e2ccc54b430c0d15bd4729a5794f25e14d51d63236146cb8b191b272bb850851cab19218c58cd89321465ad8709919c06551cb0aca14b51d3d28a57430c6717d28accabe60caf63c4cd67069c4e43f57c52c752ca534284992bc8d94e29e1462baa592b29e538aea5e4cc325671631635354752430c6494528651ca68a6a924ad2d48d0b)
(k 9 20 0x928a7a4645c28a59cab1222b29296e1a29b89e95d1432dc54d5909722e1462945c8559221d4b710e0b559d3d58d2d0afa4632e96afe15e12221c4184f05d1a257852caf1ac264448d128d2d13310e9bae21561ac5784e4af135102a5a4a4bcc912d1562d4164a79720b125e4d992598b889d9922e4508af8aead21421624f489992b88b908d142264c096252c52c5d162b18c6648589060c92dd132bc9b12328c21c6493d1463142845a86d10e57453c3249b1372c65c922314af0488e62bc832ac10a2d49b18a2e44b8a114620d51054c5396221caf1124bc14f58c4394342c2e450cb72ac51a964dd3904f4898649622264c95e4d8a318a22411a25caf09b2849c93716a5c8a727c4e428455c8927c9784fa2625e44c1363989e94e2d43f8974ec9c8264a712e4dc8b8a590e4d4af32416ea092327a4dcb92cd0d2aa4ac12455820cab2243a848a5610e2c85193d27c0892444f94622c5896e14614621c28c25c4c8630e61fd632443d9230b127a2649c95920ca71691462c4508369372724884893251458c592ac4f45899285826429d3942c6491718a579ce1461372e4a989b91732e4f52325647cab09195d53c48d9718b28655d4b133156c292b2842ac1dd2313e418ab84894222452caf25c25c449666d84d9131464e4cf)))))))
(br 133
(br 108
(k 10 21 0x14f04dc484b497e2b22c2bb99239c9b1552cd3b1632aa2b48790e2d24895149424603f06f144b33242dd2b21e24443c64a42225250b304ea1e2a264963494b495b0c726e515230b32249fac266814266923156152a28b290f48473a4a5289287d2da4dc5b42aa4b84b96e235370b4a4a24226d8527e304ab16a2aa5fa7688843d210e7334aa887963584a78ad534609210cd18c28c99156256324aa9614ec4ec91494a2a6a12f2be5a4aa87384e9630c7304af8e71666492b1ca16eaaa4a9d93709d9454946592f16a528318e717e4d52323ea4857cbe96921e46ca19551229d834639ca791f52c1629d94f23e254909921cec9819c73897146af97e4dc9b34248d25155445390a78c114a4fc598bb85fa6e2765ba5629e26eb6a362964bd4503a8b3554b51512aa8784ac2443a996a7a468891f2925c827216d4bd1105097e1666489c94932660937494495851511caa6846809659857577305952b2a58b1a9a445211ce56d3b26c8f92314f048a6a4e45a8cb46c5f8e72922229193309147cb94342b2638cd162097126af8604b126c669660ca565551692dc5544385244cd59554669662dc222aa8da142528892d412e2cc2d09728627e888339432cc8712b26c2d24fd0d292cc863afe2922842045089993b494b303ea4a5d4970d204b88e4389293a888868a126d550b490e5fc43440aaa4ac6d0b312e1dc27692ad215a34825c7d28621a9faaa1b4c90509666685b90d16b1514ac9726a5245554313f4e4369722d2b985081951110d1722792b12b2855f224bf05c97e172a295d0af98e21aba8b906497eb591b544494335511d42445c95614208e17225cbf5442a24fc770ce5894713f17e4956719a65831c8daa22ce9293528e598a28a11522e4869491564d4a38a4a7eb4828c8684b9729f8b324a31c4ad474440b34947d1220ca5c892a3e9c8544868fa90a4628613547d550a3972a78559432fc6389a85fa7217e9185fa9e50c88a4a17e56421c47cb31432fcb913b2a22449c95ab6a1e39d1d)
(br 114
(k 8 18 0x96841a1e9d91327227252496a46139564a491328a5c89189ba5a8e89ba1a25a13b4b53f26a61422696ab65642722c4508cb2246048693d4fc4e5770f68e821ab09493022851d1225656914934423a4b9395440a4a3aa895e30d233242923449b8971370ab48c478a72bc1a50f142928c930452492a5a50857abe29c568c71860d20694ec898854b448c7934414a1e4869252844b9561a29c84b889a464c8509622d4284284c109ead24345244e8b116a2842acb74fd1d0c130c15e8ea4634448c6189eabe29d1311315e142918974b4c90950c92bc689590d153cb083453d085304b09861612dca11611325692b0c14950f48450c9b88792d29e32c9b90d29225a58c4dc8312692a7648c48c9b92d1968e9131391434b4899210b196e92809d936a5956929373044b49b93909298231d4548caf068a7660c438c109b12315726d2514e32c32d0d15a558ae84b4a712a9289baaa2b48e92343c224b530d11)
(br 135
(br 102
(k 9 27 0x133605250448565371465089b9662dd2528e24a4cd232864fd690e31422bc638b7169204538bf16a1c5452e225c40850a8a2143e89313a2344a95e2dc5a8bf1e4488194af2c42cc4ac598cc8af5a43691f2f2928bf14e608991522465c93b26a4b48e8c90e30932e45948f92a2aaa785c92210e6556126614629d2b15f29a9193b0b345cc08991520b34ec9e9594b42b2969921f4059a7696923584c09b922e5342884c9929a85996210226a5c850c102498b32bc24d6b2e5611228e84482bc58abe648bf1322a52508ea6a28c999172561574749da5a30c25a475431c6488b100c640b5a59a4ab8821ce715e12e2242bc7d26a65c9f89e972598598494a32bc9d97e11f4949d96d26a6185c9b638cc14e44e42b29f80734d4c9246598c1a76346499632f22762ae649862fc4ed690b3186ac821c5388e8ca598ac97e27e2c8a399224c29c29c410a72fcc30af1dd4303d97e0bf2bd4326428c5352d27ead84ecc91855144c8a512e166ac87747c30c18243952264264972ae95ac2508508fa14f1974e4648304b3134126304a718c1a46497e1624c8fa2a416e5485495730c4b86310210a32e8e93b2cc1ec910bf264950c917919259b0225a0672556933259c8f98914e2fca504b952388e34f44e44e4b30b350ca68a52562ca4d46094d2d227aa589aa8e2ae9c92b14d0a695e274a11821423249350c24c25c5496612e4a8bf0bf26a5a44b947285730af1b63ba9e16153495a5a1420c957cbb94727a604b314a142a68a797e5641f464a72a285f8284c11525182fcc10ca578b704e8911022345b88711f5acc117e254c300c66194225c5b8b115245c69146264a512b36d6349521)
(br 96
(k 10 23 0x16e348a91350a1a5a46c998afa7a4382cca1a5a2f94b08f087102274b314e13a51a4a24aa7a7205f2cc53992125514a68992946049c9752a224a53d4511628a528a2a7e0d147d1b04e51f644468b54f438d370ab29e4fcb18b124a5452b09e9255152313d4b5110db4845642049a90e5d45a53d14a62cb195119224a14a11a17559112a283ca7224ab195144444438d451252cca893553c2acd12423e8888a5a720ab344c716e2c4444a527a38c6d9212b248856428463143143565110a90a9484832941e5530738c717e52cd1222a893326a2b29c8b34ec458fa599431429d95b3024cc4ed3913b1431664ec488694e4908a14b44ed5901f53b18a9ea220b31169d8c92728b89ca460b318a90a3e25a9b82041669e8a72964c8478f29c9114942768882cd251926348883ca46234ba8b54e48fada096a22296908b54f42a44848516a4d4a5a8648c8f92558c0db4e44122207907d1648f83c98a9c83c8409991651130a0fa2144e4c507d0f24ba42111314cc97924a234649692c2564a89392a53d16123e4dcb98db12e5085085a4a14444847d03e8f69c84fd4324a5389098a5f8e351414b2cc29d3d1393142cc2ccc520c315732c6908549a204ba423e8b09423451716b1214e41e8612365193726648c2962a5210fa24259aa229648450c55cc514e6841a44c9669c85f92e0832ac909520c61669c9929289e850c54ad29291b13d2f22d2629752da9c89e9214ec60c598634dc1e454a46888e30a29424cc518d10975e456d4b27238cdb53caf08f92b14f45c2845f8b35bc55a6a11f564d107a2a44b8468e70db47ca7a721521c6ac8b312e2b2146a9832aaca7a47cb3116166b9851a4627aa18bf4e43456328a9689c89ca5a9d82bca301124b9894f4a5a8a27aac96636c7185d53d28e5bc514a948c2a53707519118f51450d5916a10e52d7324636d1f0b34dc9d94f4e42b25b5391426945a98d30a26e26ea18b89531531e45aa72a282d53d4fc4f52316d27a9da3613b25c53d230da1a546d6f1524e5510919534e4a885f94638c6da561390a3057859564b317ebb86f4f45657906f50d2d444b911f15e1b6087564b1a3e4f4a59231569a8a916916620ccc853c4f4a93525b40b9a961e942acaa247c449a23240f23e94f051aee26a5c4538a92bc0fc599512ad591b69ca4a21412b27a302acaa26889baee2146489b8345b32e68f93d1669c9454b413d344215794b45e4bb8a126ea394b2a213d4ad390468b52729ea3e29613947d595b4a78b68478a59724e53d14238ca7a8a10e1696654b2f206d2242745645514a68952928478a314e91a22272302256ac94f4449989ea3e326a5a7603ca4aac84ec3c8824aca12d23247181592844158432450c41494b48530a74f43c8e352c1e4284c921416129e1783488d1043c94214c7193d14a5483e823c7d17d2d253a7a4ec71a722de4d452c3c96f5a44d5891230a1174b29252a45ec10e3492d5955908fb6a1f5390db8855942ceb2a960fe50d6f2ea2de9a8bca720d26453d53cd1484c3)
(br 99
(k 10 22 0x13d1252bc2b43c82b473abe2253d2762551d13d4b42bc929621592242aca509c94610e7395926e4b44f51f07b08f8e664c73a7227a4e92d11227e2ad1f36e39d3928cb1ab6614545770af8ab1222a4af15d47c9ea4627a4b4a54741ec5281cc58ab660c9e9774749f9634ec0f6a885e413d2b63c95e4b5432669c95518f4dc4e49d4748b089276614bb9632b25a4a5896a7a294c312d1861534fcbba3a545350c309caa247c548892ce39cb89852b28ea4a688578a52ca5e40f60c2a189d3248e887186294294c513b4ad6108e98a4885686188e92a548c081195229c2766488b1ec488652bc388c504895e47c9d84907a1e44753f1452cc428971f41021e4c52d252a7a15e23e2a4488a50fa9d89d98a564959320be4ecb983c87b0ca0fa4e4c0a3a2d53d0c52949589da3e588a1822d432944b407b1565783da76a1ab68e82cab494a61813a15630a862a4af18658c429732ca91852ab22c614a9d95b4ac185294c347cd11450f628a2c4a5132244515630a55a42a4974952113927604f21d1d08714a12d27a4849f82f276529564a88e91e11d12625c9192a3d8ad14e12a24caf13b09e14a15a09e4490e1ce5855912e2d49e9214741c8a72cc2745283524496613d474908b186711e24ca53144f07224a3d84395a29d4502948e92315a2253d60c928968c513d47491844a4a278528f629c959460af4f44f52b12b4942564395a15a5398627a25a5543c8aa85748930cab1375a49511d169295250ab25c4742a4359752425288b12a1694744494611a5798a1122949d8c324a538272459591565149d84587b2bd3f18330c27e224aaab25295a0549392b44e42153d2543144aa424951d03698a1862a53d0c54854548c91091926272558554c512a49457489123614bb83592e10eb4a3a0a921c4e9661661222bcc515a9d84855916a2d244824c4490e306598b50f25494a58846c909255a44ed8508715e29c4b46d1392244949bad203f0a514c9da7e5596d30c4fc4fcc32424e51d0ac90e4ec44aee02321c4b4a506d14a5789f88715661861ad25182869f956276474891ec25a6189e9372aa8e84493a276564a505f0852952122c2424b44ea3a2242bca90c31cc30c550d25dcb69690c32952334511)
(br 144
(k 10 26 0x4449d97930c4c95a2844fc50c6d29a0729195d0ad8690ada7a3e96927e6497912a23e4f4b102b664ac2534b4b020e652c4b8991a4a103183d8e6ad8833453b0aba7a2b60ad4f4690f2444bc93913227a588d14ed77050c8b56c9f81b53f27227a9198648828438d6525ab08969a2ac83226489d1f42c83222c4489924449fa7a5e4c51c61831666483530a1349695913ab0815b3256150c918e30fa25ca10910ee0b716650ac20b3324c88a13151f15b18a164244408515842453d0a58932c247ca1aae48c53847d3b1ecc92b5450931392cc25d591325a4b194d4943529e93527e10c4ec3149d93528648aba13f5a49293517b23664b4a0b34f438cae98a344b085853f2f2d2842a8e29a2ba4f48527ea1925654179574790c50b31564b95d32488a8a15d344928d485a92e56c6903d8f226a0c6b297324a6491151412e344c91f47314d2c2495590690a1584bf194718a71062cc584ce94308229c5f8b307420c350c34ec1322d4429452844d0a15e40c3093325610bf4ec612f22d43c95a2869e86489eaf23e84c8791221664ba4a14227e3d857cb112230d23099324d10584c94fc5853b27a1423c92509f8f2bc8d1315810c90652fc2b888a4665c46c6296b25c5394305755c5b85986498a5855b52c18a25c88b465cc2cd3d1735e47189fa8612e9289f9a29ca9e03095b50c4b9925644a9390972722c2428912d21e4c509193912e444b08b3315790bea721591434e55b1ecbb84c839a8e184a797748cd10568991232440aa3c8bf123314b14e40c54e4b1214314971661a22860c2568c54e4584973245aa7a8e95e0b30b3047a8a48c3253f014a3a3c83c8b34ec48a7a62824cc91565644107715a26829c9307b0ae21cad0f22ae55a9e0412cc2ccc947c24c5983d893324558b212e0b313f1cc4bac215a4599250839859a9e1422cc48992565250ab1261e4968458ee4ec2092a0f6284b713f2e61165dd2314f246419a2578e30a195e0ad2bc29ca12ce315230e31b4142538872ae2dcd124a0672bc15eab9432b420cc516e5992b30ca90244c314f4942440d253d610921e45a94228a9295d5641a53d0214a15849691d27a494990a131452c18469055ab239899099214d10419a22cc19cc30b318624c24d571572acc511a1eca92bca5)
(k 10 23 0x5652d13d2f28e9729c8b10a105689721ca9162244528890a515a28c0a7225450d24ecb31b62fc1124884492b14a48ca930c276449629e8224c314a25c25c930c328c4dc4b853c1789e0de3294b23e14b5551b21c23623c8712609e548a7ace55c11d372963a96612d0734f49d9661232cd4b25647ca7017ae230c9c84f4b311e56c9688923e4ac918570ee5497909b986c295636cb94440b3474548b14f4c912504b8bf27462a8a2644d4911622e49e91d1523242740c32a44c94a56c9f8a3a464ecae89fa6a09aaaa4f53f15d56c28c3253d17e91a3a215513445a82c22aabb9792862b2ad9233445a8b31424955115d2644f49193724a6489d9452ea5645a8c92e44ba5a16e30c8e8a91621594b49d9594b4519432769f93512d47c8b9330e748c14624c918f21227384fc7906524447d232ad1d091a3a5a8514a7a6a29ccc97125aa684883991617e2c49325c2c2969660aca5a102a2a7a25a4a84b53d244a59525c82e45f8914b42e47916202a55f16a18a3c9020f6c88ab1229e8122c8855a7a6287b2c42c5590b117e4f4599728e94b3242fc9181ec6b12d169514515714f425cb12b20f25f99212e368b349423650c9d810c1e4a3162a18730fa23cb9a3aad8969372da30ca793b09eaf253c2b24f47b50c62a3a38d3f07b2364b53502ac7b4749da3e4cc8b92504b4ab1951812acaf93d25aa399f1ce16253a3a919a29c827497166614314a7859986549790c309d51425c9109150c59ad2038c5d4dcb90cf9729f8244144b94f4688bf4ec4f4850a91662fd43050cc34f42c8650c3564628a112e2e5631434949f9522eeb28628b210450c5d0f2564718a317e12e50839a4aa2a5a2d227a6195957427a4b95d10a5a8488a913a2a2a196924a4b45a45aca91621e45983a8a91472acb90ab2d54516330d23028a2d6bb8eaca86315628ab68c348ca7845a6e9c85989c98627a2cc9d8a15645a89e85915a1b65c5390ad5643e8ac9420c32a4588a593f314186ac942b0a8a1435645a81749188f2a44b86d0ee2d436cad0b34e5452e42c4618b74951f02a53b57453c5645dca94ec50d3f0b948d5113b5a44e8a18b70ea4dce59b916269c628b516626e558ae8afaa62b29ea9e1721a2a7ae2159554a1a769c816e2d53b18a9e94314638d2d08718935227e588a9a72162b48a331436ca10ad1e420d591c6102598aa96a1661662c9711232962e23d8439662491f09e9529f8c88918f24b5811391f448c558b31c64b8489625ca8a8d85084e8c31e45a89ba5a0c31e49104a9629c827a4389e9465992308116a272ba8f20972d4589615144a83c8da139246ba9224b4b916d17d0da314912d22743092d10a284d28acaba272214bf062a72588b22ba09d13d48c8f81ed7d23e9f8c88da3c891a5a9c84e94a6880d66284b95aa28bb8ba6041e430c514e411e558369721724985096630d5916925a4e49506292648cb12a51d444af)))))
(br 141
(k 10 20 0x5749c94b11d2a296850caf848a3e9c8750894742bd3f14a7384949501e4d1565390aa9394753d296086a969c9594ec979920449364749151432539152534b49a22a29d89cab225c438a51222d4a290d0c9494b111d14327e2728e88e9233029e88eac62965cd5924a6482cc4f4ad3245a92d246a28488af31415a919620c912d1ed1d29a58cac91f24a52c469a2143474122919522c45a94a908ac96e5444a9591622a49e9454fc4d92d16a1392445892e1369d8578ad2cc23462a460954b4918ad04b95aa28d104998a5494a12e12e50cc18b34dc18c4e49b89b9434349148c1634f5230c51af2ccab98328612a919394dca925a15d50ce713f14a4b4d147511053ca12bc16e29468831450a4234471a5a0e31125654b2d415657a9eb1853a4627a7393720c48cb9068821a90a96344af13d2e425a5c8a121a88ae22944349293d28651450cac96717215e31490a7a56c8f89293d5152d11128a4d44ed21145564b512f24aa7ac61712e46388888317138caf05c9c6314928a55153714f48c5c4e72442e4418e30628a58a32e4314469065785c8b621431c2425b8e654c5982dc68a964193629e4f4ac8a58c51364346895e23e9da225582e53d02bd11276a591f071a96b6863ac68696a0d147c9b9430e313692a5a17927a29cab04ca962ad1f0b95641d4c5068956418999167389b8af93d25ea284b97291a7209b04da723e92d0e22964dd0d10d224508e313d27259a7621a0b24f54f2b22764d49693d4946a5450a7a1a4844580d6c893647c6502093614f26c9e8b15e47d086a76514b34e4594969352b251453d6b27e5083e850c9e93353c9f93b485512bcc93040af564971322c4548b916a3047393525a32427a918c983055f48d25048a4a2252d137162aa82f2b88890b3205251552469a8929512542252d3242c4b516312d4f49a93b28a53cb697215f3245a9250b948d1d029cb947c26a48aaa17226a4d8c13243052539d390af2465081774ec488af1a927250d6323a4a8549321c4644625233926a47d4f4bc95f1421822444ec5451713231c2840ca4ecb36144b8234630de24cc98c726c4ed7757c5b860a5a648a529a928b5484cd)
(br 144
(br 102
(k 9 22 0x29e13b2cc1dd4323e2ee2a52b4b430e29d2d2e655cb18b1a3a17e578b11064c851ca7a3ab482452d52c57c2b8a5857d1355c8f94310657853ca195e5f87714e166498398a70de19c3b98609d95f2cc60a264ac5ec1ec770ce4cc9597e45852d4f15d5a49592e64ac250818d4fc29c5795d26a4c9450c92bea78a784c92ec184b8a315295ac228e12a548990994ac328a7b0aa694231c12b284a718ea1a462d412b27208d4aca58832722dd6323a5484b9222045f87185398e25c4d8718d614e8f845c5389317e8991f12e31ca793b2cc69c4fc9707531cb73249504ec8b27e5989b3243248108b18e5f8a312e2bc9523e294608b125a328968c71822c44c88317e388b54f413214e0f648c1c64c94e25caf27655c8f9822544e4910932c42262bd913024fc53ca596508eb5857a4623e9c845d9d166e086093316331cc093f17348d433253d1423e85b89903d8975dc2c8911321c48d13632c5985289915e5f82c85f92b1624c8a69522b2599421062442c8418992846394b5a41669da72057c9b1164f4a195e2fc8f9822664a84091f14f2c4488bf194498a29592265a40ca468931622a44a8234af1655f0934ecb308b17e24c09a3989108e20c3384d9161fc538970af12e4cc3d97e608af96b0af18c0bc5fa8a4ec2bd1314b22cb3284126cb82fc4ed692846309544d2d32525)
(br 96
(k 10 20 0xaf8bf1944942fd5f1f43265fa1a3442fc3f942157324ab04346397e2ac38abe5a825d250c931cad8832569683c8b51794348f80fa34a1a0c71cc458a70fe32831942648338e358c65c928718f2524164bc94918d390970f607a5b9061066881ccc714e2dc9152c4ec2224884d1465589690604d18a9692e2846d89989f94520c314a32fc4ec51c5fa1a5a94a17e9182fd5f055c5b8a73253b52c5193f14948c48a9e0b308d324558fa5845a92d0648822965f93f2864d4494a6851ac29694229671826c2cca599228645ca393f2fc7d1525745a92d4f42ac2cc50a9262c4f57913d56ca689ea8658523020c558bf58caea7a0a94f45995b23e584aca8e0f29c8a10a1156208e33144cca183d851a72272b18e32dcc19432ae24a26c689225586714e1c62cc5092ea594713527e50c998868a10552a4acad22665ad5f1732c224a514ac93328e1ecb9a9212e868a5aae296af966648af8869425a82454728a4d4db94334a222b793f0a329cbb853a9691a9e0855fc1d410a6388691f1c6a3afe29c14ebf8ab0ab21c8304198a5b85592e21a2c64194255d4b09f8a493952d0d0ea5a8688650529423143457951c49450ac256c166a3a869685587b2ae1a24952d1c64885bc8f16932e50c9f84291e5094507930a32a9fa1a2922d2928fa2c25a53d0b99430a1524a7886aae1664e52527a1424b8c6af8aca5a64a765784343ca722d46888d28e156508a5848a664fc63939256918494a14b427a434a708f13d50c8f8af2ae28cab0868b21e47196a24615648c5395e1a248c8b2ae4cc9594213926c3e9230ab3448d06718e29c28c919562d429ca394216a8f95757c0f21894ad492847193d12b0539064ac690f20d2489a296ac606891a24a50a5a4ac9c8538fa5245a90d4ec55c518910c709114d4ac2a561284524959250f227621c3191a122559a29694f08d4e4494468fa24a4b56914b2d55915f14e15e58452c9f8672342348b2844fc2149b1c614d6900bcaf2844d04788b0a712d104af2844b03ea4a24a259451645242ac4689b53c234a788213628ea7831c8d4ec5b89f94eca85343410a2dc5588d1222bc204a71f53d324c305bd2518a9690d03f16e15c3a88b0fe29c0ba564910a35ec21c3444886524a3149e96e39820caf1d52d14f38c27ea58a7149434bf14b25a5aac630e2fd2308702d4628ce11cb997e32a2d22d47903397e29c991792e63e8a94354b0509591522643d8a352c4d8b52ac28a185644269561754b27e4cc5a8ea0851529f9872ba58ca582d53d444a2973286918888ab2ae4cc40852d0d2d49151c10e5f8a32462ba539570c51465749996e9582964d96e0a490d1491f4690bf2854b0bf5bc284a90a10d25848522c63452c52429246a8a3e83e8b228496a4a24a5bc3297526a515610691221951cd570fa2dc53a1a24a11a1a50d2a41f53d0a1214af32513)
(k 9 21 0x1632b657c4c8ba89d25a598a48955a45a455cb34442ad4d1a218557c1d4930fa494b32e656c1f5691222acc908693f23ea589324a50c5594d1ec4fc3c818cb30b352c4fca394d48cad0af992549251622ac2acc5514086a76c28a59434fc2cd5b2d264ab22760af93d2869d83d95a52492992598568c548cbf1590ca19268a5a16b4f448d3f2d252d632bc2ac2ae5684d88f0fa08211623e4f55f55cad10a2545ad2513b5a4b33242cd2d12d5348885256925a6886885599216625495864a1a2b5af04aac62d5990235631922894d0fa53a4603e89510d6315a0a255922618888688b19252ac2385118a1323286f0f21524b82a44ba7615288a561a233829c9130d2d15a15a4ac4c97e0b152cb50235630912acc315a26523294099314ab01647b09d294ab34424c4cc7d1360ab58c6189b17c12a4b4ab2ccc90c521a4f4970959920b112e12e4f44992b14e64a925e53f0619433255b02555721a6040c25795a64864a9210e324b12cc2764c8793142acd104a95232468a5a0f20ca4c85595252abe1621492ccc92d42c43069e90d2ce2ac4a9922c24f5810325810c94b45fa86688548c94ac3243253f0ad1f4868af89307d4e455962272272b19a22bea1854ac2a485a8af1362444f4a485a8d113659c992ac4b9962722a4b089e8a9434b48ae8ad5242a4c5055af24f4b08a513a524548753451148d1d)))
(k 7 17 0x5c4a739c4b922584cb11612e5f850d632bc12e95aa2196ac8b31612869d823e4b93f204a8a3a5c92502c6a8aaa4a8af2ae5449e95e52c55c9507f4fc208912e427a5c84d18ec084a84baf22bcb48414942042c24898e2cc890b1af252cad8b3286b899212e12328d432962bc8b8a18a74942c65493516e30c718af47c58c9f8971252bd8b12527a599829c8a1))))))
(br 134
(br 114
(k 9 30 0x49c12a1526094e5052f252608af29a6485391a564305510c915255949272091324be95f0ab2544697326e90823e2445593952ca72fa5cc27a53a1e2a49b8a5224255110ab2b424e559721725a9861865f8a14ec13b30c5b8832c62c45788f324504b5061a4e294bf1429980b74a46197e16b0f633c9098256ca69574dc2fc971422422228f95722e5aa7617ea09362960a909b304c314a9d8a69212bc324b90a5986889571374941214eca59862852f22e29693a9e28243ca301522bc87a76649862946787912e2845a85c8c314a5f82e4c328c25c9b13b24e5588895b27e9ba3a11613b13b47c5cd272666485aa6e2b41129497e24287848a2261a861823649c90f12e474638931922e45382720f2245415e44c8a11622a45c8d9192272908974ec4ed590b71728e8264448a14ec54893172528608a54dcab0888a55045a94d18251826cab12631c5a82dd214749b99e49d1b09f9433649d9410e2204488991272821ec61a960d92e5370bf27e17e6c883097146364ab1691b29489b93258446a7229a564b513716a16a9384ed4928409149ca150c2451b13b2728e88e90236511025ca14746185654112208333cada6e5353b4842bc17e3da4e1862c2484a095ea68949721422663da3a13d4749382e51d0a096a4853b05349c2429d96eb996114216e24cbf13b2a62dc509172bc97324cb049cc91429095517252c161324aa8244c9304c31360da292619272ba4842bd0f10f2e4ab10f0c132577061a960c12bcc9112b48584a910f304a54a4324324c12d46c816a684c12d256c9f8a152d11051a7e2942769fa424a4a68a38948f608d0e6554b48429571f52927e10a909272ac27688a2e0e6519821125c89d855a7e6c86c88b2422bcc92fc28424e5f982276948c315216a2acd933d13)
(br 108
(br 137
(k 9 20 0x26a28453d1d0c9524a396110217e8884985b52f22c9a853106bb90e52c55cab24e11b56444450912172368a58ab524b74fc28e4448928c4444bd3f34c26a43cb704ed491565ba7e16e4d8a31ec0e64842dc872843e85b9721564589091e2d45889905b8559490b74855f32420c2c220992aa8910b517e0a38914a4b7149484c90b721c8da964d85f94617e1dc4888f064a5224490847a224ecab34cc104cc305291334ec9b1262a45c823c4691112224c7b1125683c93f1825084d84d9825a96e01ed0f22cb711e24c6090e28d5b1ce1920ae5582ba5e24c09e8f822c8796a07b43cc1030ad250cc91114fd4717e0ad61c278c3a7e978a4855a962524fcaf88da764bc11c8b3244bc4fd3b2fc2d4b90b943c2fd115dc25ec196f2b627e4bc9088ea764457713b43c9e88334c8705a43793f28ec390f03d9929d90e2e45f95712633826c9091122c2b4bf16d23a508459562e4112129284730aa2c4369922528784d91623cc114b14230e22c908b943ca91465b8e72cc1d44185b9271552228e97e0b334cb3ac62aa28c6995a17eb985f9115a40d64ec5b91b1820ea4096113f09346d1155421c2851d34c445272d44fc60a8e39ccf)
(br 142
(k 10 22 0x6f0975dc32957444604a10cf5c4166d9936564cc8c38ab3564bcb595302c48722210e3e91658d3f29e16b50c6b19f4cc2cc0894446521c5085a8b30b3284cf0ad16a398b695626a5ca7626614210a3e93317227ea892133ccb02d33212ebb93615a2760ded28fa2acc788733ca10821792e4518591d934250a7e1a12845589b2cc1322848709b2e43e89f89daa2ba88896a2525448892e288558da27e12ebf8b3205552fc24c2849f1752b43d8b71622be2853f0afab2252d097915507724ec0a924e41dcb10329669090e0ab25c12cb326cc90a9099151222438ab15f26cbf09b2e4b88266288b954427e5a8a944464aaa2223089392f28e28e31a0cb5dc19d8d10a5fa5ea493313f18132529044ab21924b87b26c4fc99aa250ad21524bc2accb1624882d4cb12e33c5649782852f0a161426d215dc9e81ac9b55cb309b31c1965ac9d90e27c4d97e12153c5549b0f21f45a99225e0fa9e83ea4256826c4f96610e4b84f8fa588508ad1624882ee9792e50c938938bb966438a195611b4bc12760c8712e15d6b4fc4fc7b13f54c1ed5b0870a12fccf5ccd30438a117216e4195325c3586d13e12e12e2dd3b2fc2dc17c870e631cab09f8c693f25cb70b7172bb89f9561592dd6913e3d89e821ca10b75c5590b72fc890910c71ecd30872ee48420c458b751c4986b04857521c2c455cbf4e431c3d85096e27a43aa227a5ca762be4f84d444ab24f44f5392522fc615212acb343c73826c15a2fc7909b56d3d5d49396b03e9621d524414648ad6568a119e236598589720c71ec678a317232c34d8b5d462cb593b1565f831c7b1cc2fd8916717e645250568ab31c27a3d9960f6598bf26d5104c9511772845695d5ac558a916a2764f4bf9620b32c4b90b96243989b52426c5543023e8be53cbd9692ba49c3985748b1a64d81c972a48914bc29e0f2a882cc9756d3b14654cb48a894f4fc26ca386b152aa824469af251d2f13b494154ba85490a644a395509b2d53d44523)
(k 9 24 0xc716e156a39332726542dd2134e16e978962aa8d8aa8b52721a656a2216a44455b2628e5553d2cc48427a44450a960fe5bcd32cc4489eb263d8648484c2929324525930b6a8e545370a5992489392dc122a5846c9b91a648649666380fa5b8ab2664bcc935e192c98832fc4e4c19a62ee4444a5c126a4cc4bd9312f16e928a592f27a4951b554c10a593970cc088f2a62b2aaa9a26e182564909921ecaaab60d325c1211ecad1213246088d8852cc548888912424a98e0ce5fa4639c9b27e33d3b09726e1ec2fcc116633c2851b0bf15f4fc2b4cf4bc444b5027a4f92e2443693f28e2d24fcab19e9484e4aaa525f89f8b319e8d89f91b2d5590b504396633d1b58c4e44dc28cbf444a394926a4cd4f1ce2a24443d83d95a08c948a38c18cf2b53b1229181165b86d1562b63d9230bf3044fa5258ca78e71294cc27a949668785985a93633c9ea3e5c855830555055aa23052326c58864855a464bc324a91623049109115a5188f0b6ad613e12e4ec5aaaa2ac19c439774dc9b027cc12acb90a893f1565355526e498a30a496326c525692fe28c325212a2444b58ab15a9197e1424dc564648bf10e4b817e438b51564b9512b651c51ca99514fd550ab1623d8a482456b2ac4851109127a2fc4da5209e27c56c7b2a258d4d48ccb0559223045f8a681586097e5595328e48c4fad627648cb92b61221e47b0b91f50f0bf12627c12ad093b0c10936844f93f2b6438aaa5e1cc4bd230fa20832e439561cc3e89f11b4bc6592315c53c2acc70ee27c4487d1673045a8489962fc6d13b196a4821d3b15529221821aee6840d6a4a5e0c16543252315c27cb18da25e488888ee2aa0f6919560773243249718217e2546d0950da3daa64d9a639c2365a89791118228ca8856942644398950b54f458c196b685a9a6438a32fc2fcab05c9424443699956555147306918328d305531a1b43d9723e8e733d27)))
(br 105
(br 144
(br 84
(k 10 23 0x824d83d98e2820a58f69dab25780b4678f66188983c89f2bc0f4c315411f28456a264fc9992f0871ce9393b03153b12631c14223463a76c095a2ac918e72bd7f12f0a144c57b2a05081e9025a44a9862cd8d0b32bc5a8d211e5289181ec1a4c715930cbca7627e25d292b4588a516a4880f62cd3b2b4b58870690826192f14a26c7384a9224186296915e304679412b653427e2ccaf0b3af28d88fb260f6a695b0e723e24d2f157166678b50553053b09d9ce33d431872964ecc30a694f16a5a4ca91b26c4f8c34cc4cc26ccf2b62d65657327639d274e415a618478c30832be534a0861ae65852f1220b512c5994a0b33064dc8318a4e4e74ec2843693b09139d4b13b0c34bcb4941122998b48ad99e1d4c1863a9a1ac27ca51560e724459a7691848ca49865049f93926e50c26d33156a789d8ab13e21c4fcc32bc244a88b49434bc574a5a2252426d592722465645cd394ec26c5094b2b24ed4d05d18a56424c9115e56a4e09b14e4f84d91f33c348af14a0cf684870ab24421c831ce89ac60823142ac24e218832364cc5380fc3c88f0d23da3e9d9362462b849c06c7b2d2246a683a8be2449b09b2ac3689724c3781e52312247c9f11b57c5040ee138da0a146c9713324e46d775ccbe94b26e2047b17763c56c3f1660910ad1a42ab1e14f24c24d1b5dc2b49f8489810d2c68f60d224ec08c09262443f48c1ec9e8ab15c53c1364989111e4fcc0a462cc2babe0ad142919632b24f95e0932b6504af8ada6e304598a74ec2ac5953b53c4ec939412529990e0a127627c499369784881a466c7715eca8b29229189192906929650d490c15cc97a4e1228f8ad8c127e3529783053713f47d9d2461336549f941272a7a7629222c498af27618e2f93323e02aa5229ab5a4e12a9f89386b266a78f625e12a938a694e12227d231b58104ed271ec49cb4a9a27e97ab26186083d83d827c4ab025659b5346098604113f5654127a558284c32be24e5642aa9a305290c327e4882842a8ee29c488ad96714e57a46061a46a19331a45349f88dabe5fc5dd9b14d2b6c889fae62eea58ad95f19c5fd572462ad3b44cc908716b24c8f8535231232c65647510e5782b51b0c348c9f14d28214a1ec9188f26e578578ee55861863d2323ea19372729383b8a795f2468995924e948e70e7052926192578c31661683d81795f0ee498c515b15cc704a94a4e415c2aea79269f89384998e9184995b0bc15cc1164164244c729c26e578c716629a938a715f2b27389f98630429a9e9611ce52a3e0af27a4a84994e2cc53ca52c53b43c0b15cd6b13f3522baa49394ec4f4cf0adae699867ad2276738a78b184995f53cadaba39c4ec739632b6b0893825c738b51864453b16622d5d2ae4fd730af8bfa9e61d613422bea193f4cc27e22259a766845245a99e39c9ba722d656d5913f1364e5694bc2ae14a17d4324c5ddab0a565c358a709c86914e9d86d27e27615a3d8a12ae27d6b56cb482848715639cb343c25412e284871112944a98a26c24c25c870871569fa762222765095715e598ab8de15d2aebb82856b0f2558b5a7e3d84d8ab27c564ab89ba764fd2f05293f314e70c714a272544b493727a4384dc9327a1ec4b89b44418e4daae67a3615615f61ccb90e4cc15c5dc43ab64cd3b07b30c4ec6194e29e11b21c4d84389f5dc4aabe6789d9ce89828c7512a32439c512d2222678a194127e53c4f426d2f27ea4888a4e28418e498308f643c9f9271869d8978ad1114f4a7b422767383619e2842443d15a1e45789d87909b5241e98e11624c6796a09b12249992348b093f0c319e1863a8b5a26295490cf14a1d51106b14218a2851112a53cab0ab11e13d2ac7b14926caf1cec38c184bad60b31ec998a70af24c324811869d84dd7b27630d5f14f2ba5a4a195f46c524b08b12a225c1395609526c4599e14225c5588f0244f48d1d)
(br 100
(k 9 23 0x4887f182574a129e52444c7706594d46c6082bd5b14e15e4742fa9b9968d93d0ee5589c91d0af1661b4609568788e9134cc15e598559828fabe00fcab46c94933474931832b644d2718116a304284910551223989e85508d9360da53a9e061104ad16229e50861c2091b13630e629a153c912bc26c142a684d8aea364dca1a9e578d207b156578a4a9e1223049b2823e8a4849850956578284ab32c6046594918d1d0398ada4e284b28ee30e488538d215b29a585812961ac5395e89a4616229c5a8cb15a139286af89fa661364fd8325229291a3a978348478912962364b95e18e4dc7d1752d69385888e8412444b94d15a24625c6286d06d29caf24c09e4b8c11270ee25d1f16648cab03ca46244ad8c10c147c10c244b524c304b326c15e55a2615a31e2c42a82c4792ac508b326c5d5a72ba6149185531c338971960ba07e20c41284628810271590821a71058123419c9305d25c09c2e94256863831c8f95ad38adb1e11a4094d1e4194628da2c4af0411412b6d385d12a2c4c78ad92e0d2918c124455c3ba260568b12bc2b4508c2c085882ba508791d4af1a42bc8f86d1263e847c5095e2c4910ad1262bd1d063936272578971fc89aee3d84ba5e0af2cc53c284af27a8d81423daeead94b15b4dc12a3d9224cc5cc5cc5593f14eada4e0ea4f4970938c22cc538550f224e154b512aa68938309669785a9360fe2c4c108da9629639a2643a7623e1165ac1b4ab25e0ee538c09429f815e939222b205786710443a7653cb4a4e52c9985794b44c6111f2964cc898b388f98e49d3b14947424d6b4fc09e2840fa5086d04d23caf184408490aa26c4aa9a3d827e9d91317c4889b2d424c286468770da2444795e1225384892a26c2bc9f0690ad8c2578a7284137244539424ecab047a7626c3596a0d229c2a89395a4743e8a15252302684391f1f4a713e01cc7715c268a71f425e3484d92249c5d284134b5304c3)
(br 96
(k 7 16 0x25e4a426eb1a9212f58d3909b041936b183c92208d9224d88f12e2fc9988f96609146c929572c426c5889111a2cd2f4e40f22c2a49065290f4ec44425e4f852a22a497112f4e43490f0979111364f462b0621cb893923e4885cd3903ba728f8a48d228452a760aa1563149117e29cb4843c6928443ca529294a4e14224e0791e4871cc3b93eaf93b1864881e5296543eae21221e4831112d2b189184f94a49c3e8ae99ea486913d43d13)
(br 88
(k 8 24 0x29493845aba23613b43c93b1ac282509d9424752f071164a507a5d45744b8f612e13e52ab60972beae8af07aa68ad88e94a4d87d0af23a43d3f1e41e41e4712c20f44ed411b40ca314590595049104992715a474a10da36c6908309793b1262fca513b284790594fc14a9d8d25a81e84fcb52b62c98112e09b083294b881a4972b487a760a78774ed5d1514fc48c56a824f51d03d44c795e42f2898ac94a25c44caf62415e9193b043a4e0c5136528834ed8d2ea14a24eb196a1f42c64d87a24e24e5694d1243145aa2624e58c6d13f15d2b655d2715d50c4ec3683183692e2ba9393d294136285112865783c9561f5232268ea9207d1ec4b88789d91b25c2b2488be8795e430a7e8e89b04ec591eca494d0c29384896a2cd39)
(k 10 26 0x1e4938628791ec2f2b48938cb1063c94a15d5c4b4a520f61a45a82494a15a3c8b4a52ada222762520f44f97f23a2d21e4734444452748c15e0c74ecad1273151125c9107b1812c25458d29a0f20831e49186925e14a27b1ab482796a1231e43e8c352459820c5f94d0af0af0a0a928e98a278259960f479048c4cd1d3144f196c4827c2444d95b4ec314af1e465844c3d21e61897a3a07a67a522cc13c29e30d2327647c47513524b55743148e96329e19e2b42668e97e23a2b4ad9332c65d45fad224646caf09132c791664b8236236a094d5a49d8f223a9488d841a7687825c7911d06c9d83b89e0f273a4619618a58c791666251f0b50c348c65c970b532c21cb31a42fc918ab1660f273a26398ae848c948ad29428a925c45cc6292f2e24894d2ca0f24941e42525e594ad8a18c51b647453aba23aa494d11d2d4122358a719e2483e856d292444d8cf14f4742caeab48ae894a9259452c9147c52412e2d2678f26242d44d07a2ea248753322d2a48a761c010032ae8672c61d5491e42494d11d00d2942d45907a1243e95a43cb282ba528f20f28e8db0fab489e08e96921e5f8f25944754929a2b453821d692d41365f82507a124cf0911b6524c31a52715d1962446184904f09d98a939262445387f1162bc4ec26e50d1d15a3c98a29e61aba13b2fc618622762483c861a4e1294a09e27648aea1b62ac23cc30f458c2b44883d91d30d270a513d3f05fa3a49c3a89b13e2b4cf0a193b29433c9d89e0f427c61a9619ea688ea7e5a8488bf0871964bc1941c83cb1a6289d97e18a2489398639ca507b0db49c738be1b621e9d83107a1a4248c3534730cf2cc1271e43288a0f43a85d072124538af13b1226586797e2cc97564a1048cc30790a71964b8aea4e31418e9d85a8c352c314314a549d590790f40f45a57113e94a224894915404f53f19624e61a225692205e51125c2b47b2821e491314a68cf166255390af1862220a3052888495a4ad16a15a6289511112325eb096524a1574dc43d4312f52d5d087abaa685a91129a2468784a24e4744ecb990f2d221e475371831642ccb497f2e2a58979415dd5d0cf13f24e33cae8b221e56c678b3093a1e2b4a54ec53c9fa3a18618a5691d4bc2d2aea82c6833c978c31a42fca52d42769395d1274fd7556430c4448e8072528628b22a2c2a760cf3152f23aac852ae2494a0b1a27e1ed7511d69449015e5f92f24e56913156c68870614ab95e9d859a2624e91a1e1131ce21c2950f2cc4ec5912e27693ae224427c23eb895e21c4199627643c57d4326e4cc9f89724e1664ed2f1568e82cca508321ccf0a503ba3e48c911061750a49184927e6046781294a53463467aba568634ad10e19c8888319e2944892f2c25346911343c30eb9937474c34a4a10971111ed3902ca22408164159574593142b2c685a14a2fc5588627648cb515913e20c2265688324662a960861644ecbf13b25c315231772d5a90a50d204a2fd5907a0d2294b566410c5a9231232fd8905a8ab4746349f15a678898af0cf27c4182fca52b48e8ab4a444c528cf47c27ccb2849c8f23081592945912e1e4445292446d)))))
(br 135
(k 8 18 0x2bc9eac210a2d62ad8d2845cc604a12445ad5704ed13504579a129ac099b29a4cca78aba2659d6106191321c21caf0892464ecc52855d4a45a9525d40711422bab0a52252898b52a43c8812e215e55c4949dab2226b38aeb022b25a8186548895753d504ba99219247415917e32461585292e21e411a2d44a9922242bca9504252186b39522d42ac2547b23a30c5784385592a3029ea7e648db24411715e534c94f4938c3276254518bf1b640a7218616b15e2a6ab8a149c8e856ab24ecba8bf4a55108e81ec9fa3a9c88eab232221c57a4e2d4c9226294a896229e0415441425188727a36c5446da769389d8db27a214c30db47d290a129e4ed410284c35cc55894aae48c8f82662eaa794262c8da6a56caa94327e4f456d3b13b55d8101568f8b11f44f93b18607d284ab90a05a54844922c0a828989e91f1b621c2fd3b4e4c1)
(br 141
(k 9 21 0xd25a44ec569a91425a4ac89d8ad49ccb0ad3141e51d44402a91d2b2ae85894b2bca78ae8da44d4115d6944748993b1625657932425e4dc5755b2765bd1d27a8885a463a22ba80bea7a8e8b114662a2223a63863aaa23a56456966a895215d5048993527a4745884dc9da3a0af2b44d89188e93b102504a52846785689b44c790418912ea4fc658f2588aa95d5d51d2a249c4749f93d2baac93b332226d4821ca7142bf88ead22aa1a84d0792b4a90a924e44a221411624d8ae95e49c89975324b50628952bc678429662ac6388d16a1f41449b1122b4205270cb2448e8b109d8c713e11d254a911d28262827c9727a17caf2442bc2bd790821224488e9522b47909709b15e27612e8e922bc848a4e2cc2444fd3b224b10b30c51521042887b27e488488f22f23f88e8a795eb488ea66224810910b1104104599522246109b0892444fd1d15e5a99218a18a1122ac6da4e4884fc3149749c3e8b32c412e2ac288b52442c47b19e2cd1d13f12e33c718b30592c4610b11e40be1564b9172761b631d770c722418d5b244474b516633cad09d93d2241489e95a1645885b5273144fcaf1663522b2b48a33822d51d2a5114e41043e89e9222242449782c88722e5883d88714e2d4a59069c865487087604a98ab27a6485549112f0889512456727a36c8fa7223e64a4e0438bc94152cae94d0a090e9789caa24f53b1395c46489f26c4ed651272854f050429d1120d3b294444b88294b688727c5a49109f0a5554a7504099a824396927ac084fa3e49cc944cc1)
(br 153
(k 9 22 0x9792723a2b41228992727230c8e96a4a4388524104b5112408712ba4a42bc4d8912ba16a9c92958429a5789e96a44d7108f9234ec8e8af226a083582788726cb332425233c639174ecba9572ca6048faaa5f422e44c610a2b4ac25243025553b2da2148f91d27258cb4a8218a4084896a07b18625c4389e95e9d89c8c353c58457a2649c574585694744f4a492915b16ab0871061a5e4744a92727aae8126638c312e21caba7644d410ad15e24c9e86112225569604c92a41049396d1865048988723a08e88b9662b42b426d1d33c4fcc54a458d4d02095aa4897897a4e2548e8c33255d2a408999254841a52252618d2042936548af0920af2b4610f28ead22943e82d4579171963144a4c95a40c54a461a5e4dc152b39372aea091f22e252898948c949d5d24a4d49128448c93828c19e5089f050aea8ea4e549390af11d284488cb2968b8bf4a551021ca92e253d5d24e04f8af324b510a1f54904bd2729a6491d09b2cd3914a44ca89620c313e18648a462949c86389c8c90f610e618b39229d89d88313e529372ae94814b25e318db2852915252414636c690fa0d25889109b2a53904bcc308723c549425342fc26d494e4b293e1693065c44f96b1874a49c90e1e45a8a496264a4e1920c929a25e9c9362fc69041244234438810f61549385841629ca922a46493634a761270972444189c93ec090a0822cc5189394216c7d1492951704f4588db4ecd388ba5e55c5193627629264a4e2951f0b390e2da5554122e2449385484f9691a15d4b88b08214875c4c30412aa678aa9750916051728413624467ace9da520519412855510a49cab8ab93ebf88b8cf13e55c8fac60f6252504a489b1811424bc6904a58729a4fca4917136508b64382842845a89f5a48714d5d4672ae1228f84d8b34ec1f4938a923cc944cc1)
(k 10 22 0x648ad94d10e4fc9b96211d2c4c702ae635590ab6449e92f04ed5b224aa96229cc94e4508a51591421e42ce30cad18a2b6978db4e49289ca3a889230ac852986888c723a2229c8888aa2a26284f4893245546d4a4910b1056c6453b324a9a72574918a113944432c468c7095324ae8ad4a4915d414b2845cd3924415b445392c48500973259124442822272148590a999244842a92089325290da2945082844a4c527e1e4659a90c51b69c91715615a52861aba2ba6392288ad20894a46284dc618cf4a430c9b95a58c30d55129534929425240a2948c311a9c82458132231ca48e22042041541841845d1021a48e92504d524a15a4368c70e204aa5213f4a48728412a2ba50a525558127a4942d262a72142899226481d45543c95a19e4ed1d13e9493d2fe58c1594a4618826a4a497d4e4474c554410e8e92314a58c4f8891364a45687387386f1865684692225e8e96931c18e12d3b1c654d3922e1862b4272b99372a25a49b22667827c8993628c7188f0ea474ab05684f887089245635a454456949284284b4a3a14621c3d3025d49485586b2764dc43a7213e4e45292907ac898a0cb90e3b9131c62b43c89b2bd110871221b48895111258952044a724888131e4fc508a926e1c44394d16208ea92d8826c9783c8cb2049e858aea10457471524ac891040a92224162449229cb020dac88b4856d732d24f443a72b899233c528c483194325e52cae93f5a421c4ec91a3a1542a46d52418691891149352a88a22d2545590291561364f827caca3a19d511591695cc912940ca1d4a113e1525699e0c32b43491217e2b22c49b8b7ad22b65645fa8636c892aa28667a728896a0a10508db5a44dc7927e6649daa24d4ae83ca7a07707129c1361ada114e222c59751b650aaa3141dc1dca10a138c10e2b94e1564d89d98ab8a524882ac53ae21dc348b890a4888d0da31c1224388d23e1a4a34a4a69632242d249450935244593122a4a48528b4850b025449293d244549652922525185291f17154c9293525e534a48b8a26ab8b50b49574a4850c297307b2fd4308b58c4d85f929136a582d45514b17e52a6e25236c2529ba96574cc92524421ca498f2c697a224f816a9d8db1c64d80d236c672aea98e32865cc8f89f28c36c9d90e16928c9d8fa0ae11216497871aea888c51111dc5cd3b23e36c9108718a155286c897d164a696926e63a722ba4d4aa92529a5940898d25a94e23c1dc9b12f31c50a9207745c2c5530d24bd5713d2922c430cb51229d8a58b10fa44c61a3e1622763b91f2ea4bd39324c1)))))
(br 135
(br 96
(k 10 23 0x2840c98c71ecbf91f52d3b27a2524f95e504b189380ee5c9212fd3b093aca5cc29e1565fb02127534b931e5cd291294ec4ec948a312e4185493b24a5854101aa76584b9916578a8857b02276276276d38972fe23c5189f117604af0af5dc28d6d4a42bd6324259a462d6302558919812e6a5857aa20ab48c594a5a4212309442b02a782ad2349c28426a28c6393d6054f4a4152b1a3e1914f4bc8a116629ca6854b2a9085090e2256112969428494b32192c6894a8224ec082424f561324bc889172604224584871422d6909412aa161604bab1a94a9618513d48c4392152c93aa29d82a41ac53cb952d3b2ce54c5193d24e9c89d8a78a30c69422ce4ed811725cc22527146a5a52272a093d2c69998627a09195ea5a820a360499ace156908a59732ca55c589212cc152504af2942e49c8a110e50c448c914e13d0bc1ec5549c90e57966172c1829d952729085c9222c42e4a54ed1b0a10a32462964f414c318c38b76053311b58c184a32bc4182254b0c220c9c986132b2a9e15eab91f04684cd3926417e918f24a43e8a12bc272478c30ee5cc418c5244448a89650c2214aa93d29a604a500acab1b4468468aa17e30c4f13904f306a693d0f44e494b1a5ca766d8e3092848aae2da548b927e4f452d350a94cd412e65bc1c657c17952c184b346c45a760af46c5ba6a30c2ce619874cc29d2313f0af48c1568d95b2ae9d8a113b23e2856d0b74cca903c95630c548579572362cd7912242a821420892ad4b16630c5483ca3e929616049397503187b16148caf2d62ae5f88703b829e5c85e324b7122ab9350a38a527aab97e16b10aab9421722fd272ac34a5b4c98612de3e99517221cb31c62a648c4f85baae215730a12d6618d289126614627a2bcb8b7a37a9d91f2e61b32ee30c9db620ac1dc4f23e284b917165427648ac215ed0a961571425c8c214218616130ca14ec2cd575bc0a32e5472463245083d9572fc458e305095e61a4eba85f8af0bf0e357ca9aae0f65392716b21c52c09428c7955c5dd3d2dc1c65093d2e65d4b791f24e6185a4af15f5acb788b0cb8bf5fcc288d2f25c4ba8b911253c9e88552c52d7316b47d3515b11650452c870b70c359caf24e29a52d6b4cc4f42ac7553d55c4396f09ea9661861a661612cc5595727abaa76c0a5224617e12748c55b1e1165b97352c53c4798616e14e618c50ab18a1e8a68c349d1f14b1422fcab8ab64c0bf2842443e95f55d4b13c05613cab0f25e44ca762526a45f88b0ab1325285905f94a3c9790d242827a55d951570fa1951f52cd49660c347c27a3e8c34ec4885094a5a4ab8ab8a32fd6f0c689e8aa6144a5696540af5845504d14e315a910a2854d14a504a948513)
(k 10 25 0x2366d8991622dc2e450c39c3694624c1ecdb46c2a65c92e2645f82829f89726636d1b244244c918638c59a7217e24485029a5c93b1866da722cc719134a415ab0811a5c96640891024c419228d95629618113b4fcc32361420b443a2625cc914b54413321c5753d3244a89ea2659a822ba5884882e56929a122b0a261920a09722944aa2620cab184508919660b92cd332a210e9c82cc2cc872d244c52ac214e29647d4724e918998c095952c458ab534276a5a7261a5238ca909d8c0a82474509522044889b97705390e548ab116648e70308ab32447412e5598a548691221564c8558c922c8d88348c0c093f46c21a76584b300b45591f2a51b3147389124c23e24cad93f50cb7032a4623a48cc52c41625589314e5f82fc52c791229186d14a2cca31570412ac4088b1321525987d03092656813eab966a585494e49c2a44984786b1062546d10a2b44683690210cc915a5e4b492913e25442865106234b30ab294c51270ab24cbf0b0992294910ab0ab2fc62885132352324a90bf5e4b104ec7b2a414a4a9562c44596e28e1525742fd3b2cc428c51ce2dc2cc4892710a528648861664587391f17c2cd230b720ca1093855a8e57c738b32845b9468982824dc43a7627c3588b2963084698a29c4fc9109d9920da29c4a8b314ad396909da864682c9160d65b821c21c9f94d1044195a3d95212619c3697e29617c919631462ee0611ed6112213b07b2cd616141475845ba769f8a3a4620820c548f6504438598ba28c164549225682b9160610d23d94114e5f94212a324a78bf09bb0e20c8f9425598614d2fc17e3295716660d3b12227252cc336d2102cc6d8a8ab29d84895e47c4e5710db15e29e36c91913134dc99d5042bc4991f246ba9571271b6c08185392b25c4c0871282ae97205cab226e46c539331669da8249c5651d026a820d630d611221e4584ab1c69c85989c8b3a664387924638d811610af5cc08924539564abaea44cc91420348aca3e55c8b9271225c91d4e42726199244c509522265884ecc30a1030c69284a50da25d5913706f09d986439572a44f9660872b259a361412ae5986d11e28c4f8a712e294810c34e42bc79087021cb34eca12642fc5989d98629d2304d15947c479561524881669d88b0d62bcc31561dc0ad27a9d9430812bcc324e22c3b91d23c488a70af023d7721cb30a59572cc34a8e49c3b85994e2dc47c579568982ccaf9232bc898b71228d9922761562fc5084c94615e52a2646c25cb72c46da425a848c4a84ed3f4e4c305795206113b2a4ad0c68854fc3986115e10c9503d95e478a530c38848d3b14a123254539564882b4c322c52c338558aa5185493b1e42bc9d93215e28c2ad272c5210b54cc2a448c57c8e830c5bac25497f28608d2463087d0a70f6234a910a5781ec2789710e474615d42a43ea729d8b091615ead853c3269dac261a96908549320c29984fd2116a4d492890a464cc4c8e210e448909620b09869d861a86a896616e15e5584ec3a9664744fc598a729a48c3484a8b30d629c254932bca90971f45a41649516652825ca914a24c9112316629457962908579468d84cc2bca0a962a22bc4e5412b21e49ea765482765995e1410b08c25acc90af9929f83eaea1a4528714ecc30f290854821c4a9510d65496914a618932442a44ecab23e4c8a34a4c7))
(br 99
(k 10 28 0x30e44464812a26cab2a450c5596334e23c4d992578ad8558fa5884d98215a2bc498a7244152558c1056a3a4889b295232b219216207b2a41ecc10a88f6559360b194b2cc9fb763984192250d2310e246474608912941433042aca948c4989116207b019c931754cda727e5dc7b184a1a460c252c872cc3c81aca1966246478a72d41cc5f0918632ccc11226488b00f2a59636ed2316e4d95e39c152304649632cd374ec16910e6494b24699a5e0ab12353c8327229409b13c558c0a824745788e8f6918918ab4dcac95225216112a50d4714e2b48d16a2acb891d2b24e408d604529522ac94959272a08a0a6e9d8558a5052a7650450450d4b564569528f84684745aa7623a559390ab47ca94442725a84684d93b2d4a903da46a791d4cc0a595a9f89f85696657a760aa15214f2b42bc551848d04f1954eca684988234a462c62769f94d14352d5923a07a07b2b5751162ac7d02193304e9f92a02c28fac653c9f8baa9246854926292b4966276538514bc1a92a4690fa6099215626c5282ad1f19260897a6608d2be11a9d8ab2a426cb50b1952b489da3a2766084a84132523244c304d829c8d23a618a78a912e474474792444c8559620c3156a398291858d232fc30d1f28c48c132574a1941474b111d5643c94b26647c13f2b625c911368f804d8f2918a524459a22bc841a9230a2c52f27226499891a3a9d99611d2a464854836ad62141eca3a224d8909621923e8298af2d42764d9821525280a713d215ac2d229889252888a384a9114847b0b12422bd431115b4910891824e426c5694b2465a84d8ad0ea4e4a48892340af4448e84fd4b16a4e53b2ac4a46f11a0ab1269089094e224544950b51472ad1125e918c12a408e8f6578ab0430f6254a91162929fa422d41ed691121b40978b526d494ec5794312323cc11652764889096956425452c15edd84f4eca683ea9247d214a41829d92126e9c992618524a884689144428e889562c5231822fc9c8e728c27227622cc923c4a85795a24c192484b511a5449492314a28c9b1321920ba9361c43789516a6194b15e1e5210c94e4a89522c44b8bf4cc4fc2454314a52c9196929212e1c448c48d492b217ea58e72c44dd3948411a578c54a4cb49c1362bc3ca825a44e4b502ac4b8e716a2fa055574b8939654ac98112e649369d87d01e45587d14e648f64fc2a42ba52c45887132309811529d966578a50792ae25c598598c210e24625c9b3020852cc918a184d8871929d926558294ab2bc5189b94327e739528e89d8ad1c52113b27244890826ca74ec4e4af1392542ac2ad2327e224a914a1363249919628c910a916a12e24627e25c25c54a46bc843b528e85589d9965787394a1c5212c41564d82aa5589726e484599234ec1562bcaa8b52462fea08b34ed6320c48c14e2341554126d3b0b35a46a404d26c9e93915213926c690a929d954ed2132426c034a469093916e4da761ec3b80f22149c9369d9060c60c6539164bc448a318a488a5304136488c11ce28d2711d09b9235441512b42b44d89d996278518320f579052a762dc7124e3c81e5691ce18442852ab22c9221561e44749389b1790a49716633d390294cb0e22ac919221223c96a0914e42ac9b2242244885a95e156276a7a722944e52730425c5181ed3b48c5a8a513949c48c5455527233c20c5792716348c544752724d89c98a55873856537276484ab16a1a94853d0cf5451d0b51560f2938e22aa2bc8e8a52cca94451b)
(k 10 20 0x1564dc6d95e54c9789ea461552bc2be3ca722c497a8215e4dc4bd4128428c48cab057a461562dd391c6a58b1057d392bd670b92726d8a595f5045052f4444dc22291a7a4949989e9331621725ccb51469c82bd3959c4e52f04e56326ea593305195e44491a7a4bc719224d8a682849f5044dc9ea2252826d790bcad24e5412ce284c90ab0af14b48ce31660d62dc678f20641c8692ba1657926c4484f5512642cc2cd112a41b61362dc5986d87727a55aa28894d26a0ab2bd41141164b90b701fcc693615e5c89114e558b31c6a582ac8b88726c54cb72c42dc59a5e36d3911714b0992ac508b327a5783025796643826cab2442bd5d052d950a593d505812ba0f22c49126cb707b38cc94ec27645c27d231925349a8b127a57828d5526e9c89c99e36d2711129a2765582be5a4b7244b18488a91332e49f0832ae4ec3b8a995e2dc2dcb49225582bc9f16e5aa8216e14205b8fa5091f11f2cc55c5395e08d4ec556045e4a9504c944c25e6488328e27c2ac528316a494f28627cad97351c5597f192938598ad87b3244d857033a76324518a5122a388b0a394d26c58a4e09e56cbd87315252c24eb38a13241dc4193712e50c3ea7629417549c9117e20ca7ac6558628a11662949f2bd230c909fa9e66cd480914fc8b14e9d87b1160b56f15652caf51c4f8a348c2de64cb592f04d916276578ce9185387d12251887286b18a78a78a494f48c136a7a763389d90e2825b93d4cc53c57899ac69b89d81424889c99223c4e5332c69d95e13b1fd3f0ab1cc51a3e0c94cc29a4ec4a53352ca12722860fa284c94dc3243253b16a4cc8f0a595653828419c9b51c27c6f14e2d4558b49222a426c3e8539422762846913d244c948d2730c1792525789daee2526194914d4cd4730e276b185853b25c2ee51d4b4bc4bcaba6e2968f9b627232432458c558911929b85092e1dc9ca7627c2769996e4d95e3142dca513928c48cb18a329c678579b60208a695e2846a469324d693f1069d89f2cd1b0290ab16e3c8a598626432623ca187b13f28d23294c88a116a5f43e89918f2224fd6952c17ea5a6603fa96296b494a24a9f95d29e6a54104da962963c88116a0af26c40a461422485a8d210e4c9222de2a41a42dca308b2448f8618fea59570b54cc938961232944896f24e55c9983c89952c294bf1490912bc20d6f0af22cab92726c590a71460a328428c5a53f09b296939860a11ecb30c333d2314b08716e4d8a319e14b28c4da465f8ab852b1624648a8233a8e0910912ad2305a956438538caa8e59855833a8e5f89194133d6305ba9615e5285a98615e5982ae4d95e558518519272945588b2fc15491b5223622c47c3c90a2a54102ad292bc284c30b22d43c9224f8b493305cc7d22c24a4895e6341f45552c8d830c696a41692ea508fa2bc2a8a3a4e1662fc558af6a4731230c349c30c915bc21c9d9522ae0a15849286927aa589ea4e0a124541152e882855f13e48c5589d859a4627c22cc35bc5242bca4ad21169e92949c48c369522c22464cd690a11f41a44125234ade97127a5241f46d16aa5861857c4ed4b53426d232bc2642bca71569f827d4716e4ec61a6646c55654c944d21))))))
(br 135
(br 97
(br 136
(br 157
(k 9 21 0x1591524e42b24e51f02bd6162cb99422c2958f623a25a474958d323e509395e43e83949caaa4a84a55d25a4ac890c70a623c12d53d790e55547b0e52245149492d584959a20be6289b92d0729124b462a9e23aaa9430db49c5cd215a43445480f2578aa952254959a29f84ad3f2440d12a53f6142a452caf5dc4fcc516a368ab9724f4614255550912424f55910212b20cc28ab344484a106889b942938a19521bea780ad5746950c9b87918a5d5210c51528ead215628418a969554dc394890e509d554628a153c2bd3d0f20895dcc28aaa7a26e484ad06b3149115124295852cb9a9e4f4958892420e520cd118a54a522aa23e3d92b12b07b47c5652161460c8b4fc2ac614df17e5c94a11a2043144a8b904395e1164a91a2aca91290b92d44844a952508628b91b4284850ac91f17517e948a79522dca12741425b91f37c2ac0af5853d0ce1648316a1c4c712d252474508c51724496623e2a423eac94b3326896914b4e4508db0a930a5d4a296d0614875646d9a21a22253d0892725649fa3e948b986391f296688db49c1a2a593929e2962962248747c4a53d13d4b46d97216f5d44e5594ac28a68868952564b4939484c106094e9e8a65787f11e36c158ab1bed3869b8e14e1b82bc5f85f9a6538ae1822fc5785f1be07823ca711c18234d3d0bf53c6711f0fc3457714b2a4a59612aa6a45a83d9124a4698474f42bc2bc7b53c53c5489ea52338df0ae8b51825cd7915d554a8857ac2a1850cd11432fd69272a3853d692722529e83945795a47d7903395a59847d4b27a37c479392eaaa8274548ae9412544493927aa189ea3e58caa89091e0f6a59a214e224479826386094b08f37c51c672ee0fe5f8db2e413a5f868a4258cba94b49d23)
(k 10 24 0x624b4a9630227ea58c7b26ac84955929e49c8e8f62b2b5a8658ca9828e3593f5ac3045a42a45c93d3046b1124fc598d4868ad25e4b58b323a4fc8b16911f5644493f0b70dec18b3151242a593918c0a22944e53f5ac5c89c92127aa582711d24e3784f54b2dc7b1212c64757b1851451253049cad65ecc988fa960fc52c31966c782d2304271663589f0de0fd5308b2d6a3a86b88224ac98249c224a5020921272172a593d3044e49e8a927ebb8c19123421829f8c627a12a5c93f0636640b954451242a785ca4e0a22c85c8f2172449892944e5595c52b12b12b5c4db0b927e2b2093ab2929824e4ae842ace2fc5e4459254fc3045a46447b4948e95d4856b04915947c638a70b910618e4486d60c2c6499a61422e44482b2688b90ad1f0a11a24f45c8861850ac54854a7e2149e94e608908ac9835dc9e8d616b035a9e2deac8b927e4f583304ca8a71ec58caa8a8ab25dd8f4ac3045496630a1663d81ed3f5ac95831c7b34e64c2b2a18a1a422e56b304c785093f1851ac24e458928f61693049ea424fc9b92d12d27e2e51d1274ad4360c16f564c15dc24a4b55923a69af616647c60c49cd11122e4345712ce4f4c118329e9f86e4bcb06c784dc639829584fd835dca3a961824e4a094514b47cb49b6438e32462d614b2ee2964e5592426093d4aca38ac8a136c4e469ad21594ad3f0df0c152d451452cc938a393f0bba7a24a28d3f1a528ab594753c8f88b14b49c5b52b2f636d234a418ea093d0a726e31c60c9ca4e152ac9821821826391208747d3f1391394fc4fc15c484312b4929222cc1122cc928575a424eb4b260ae2cd3f2a410e6892d24214e13429d4f494554345592722ce4856951c49d2b12725a5c81b8c754c60c5e4ac93920d3d3040d615ca127a23c17e438c72ae9f8548ac83d9522b86898e5289fa725789e8a92725545fc9394b2e49096aa188f9210a54f449d2504856950ca10894ac21c54cc52565484ac44a4a28e9e9826981a25495e2d4959291722421522d22a4ac94223c5393950c564b9304684614b4a8655c16ac294a16c890c716702749cc11724e48fa9618a2aab4850d6930a2952534c4dd9311f0c5484699290d35e452d250b1a3e95892aa651d3f5ac14f27a5f8df11d62c47adea388e8df5b41be23d6f514cb94b31e27ebf96b14327a5aca592959c5730e1821829c94e14e8f92b0a39672962b8a713d08553c1c4909524e4591821a24f48903c9a21a8baa3e1211e42b4a31caa284a9666384944795527a2b85ac59166638b91471725ad1f0494ac224a758c2da2bc22cc734450c50d4b5544a46998a93a4638cab))
(br 148
(br 157
(k 10 24 0x161284568699521523253d0a931c5e49e9a22e4152165790fa7285498a1a21a64b48e93d484484c71ca2425b469aae2c2224b5b4a16114c6893d02995e55c4498a5497f12127a5b57503f9525c823c3e95e4843c8910d224c9d17524222454485083394698790c50e5554a902fd37344a11a55fc34ca10da214a8975484688910a931c47ce52b215244ac21a217eaa8d315211e468792742a4b9614193584c19534dc344548a12d69092716126e2424dcaf1213958515329618c3f13d1533263353728a544968e52dc4ac4ac9ea424ddbb0a91c411e2acd117e2249d1275fc4dcb091327aabb5e16b3142556116e1c4958c71120a92dc9b84297e16e27a5593718d2fcaf08d31cd104b573484a10e52e5770459726f94a0338cd584c28a72ea15e4299316e908234af1162b49c89514f27a22c9c8b72146286d3242ee668b715a2949c95103f22ca90bf19a2a49d0e20a52a4104548872b43487131c334428a92246f8b92cc5b49a9131355545542f0a629e05e548e526a5c8598a917122431ca711e9e8508a793527a5854b043942b788f0ab2deab850a4e2da9c9a206b112b0852d130b34f4b6972142478669272562cd5507d2c21c153ca113d2242a56d5ec9c8584abaf652c52cb59122aaba890a4e4e4d15dc2aa1a52aa8985b5592aa634484a953d612848f8aa91e065284a7ae614c1612fe2a4572ea49ca122453caa8e5242514ba8fa1562a42ea538fa5544384895e2944681a48923d3d09d4e41662d8a914a0b64688f0d22728f9350388a74d41957b11e5097239a2ea47ca2aaa33a5b4aa87d2fe14b20d755a420d2d0a716c2965ed61112508b095519429c4688f55c2148fa7210e1122d8a79420b653d1311e4e4ab345930b08b68b6ac23092710a2a4892aa17f554555135ec2969b96d1355848f92b34e504345451335ec2e5555ac4d4a589a85a555112a5ad6214b6a9e2825a44786b0892cc57d1f0d15553d1bec29820a914f0c995369caf94e1825b848a6651ca158432655c9c89695d5854f12b5b4479a2296394b909115d14b5042a4c914b4e4d10e51825c85cada0e6242688b92851f17512147cc54fc2d6af85787f27a11e1ec9f89d0cd5d4a886694f5ac2e4c105b34ca70af19abfb4e13d1512ea608479a653860afe14e15cb095f23e23d6b65c14f069a9ed392b5841525fd6b2eaaa864a7a2e4a704e3383f14f2de15e1ed9306b0b0ade64c7b1345bc8f2a23165d4c98ce0c591323cbd9a323ed38314b093d5d4d694f64d5f51c5748f869a5628e66a720c295151c5f8ae376239a72725fc47d6b5dc53c9089084aa7a12a66ac21a28f8598892c2275750d10f2608a5a726385c9be0579554f55d49d23)
(k 10 25 0x24a12a22cb31562c2644718d65488f0ca1666089293d1f4266242899524949e98a27e2b4a589f98a29e48c48913584c9092b06214bb82b23d9525dc29c49c932dea7ad60548cd17e998f62d8b09560914cc8b0549824d4a78c914f18232490a465e4bb8b924e3154b12726631459c55a46a98e3019c5187924eb594b4d44d5751611c645860b3224a3357128a254ae9210a688230e6688b1c62b4a90919252dab58e316b2b42a4b08484a9975584a6a8e49d4b0ad5ec2fc71af2182584ab18a578182a38a6ad653d6118a1562a5251615ecd344ca10c10a7a8e112a99671c628ea59232842849336c15a015254514712a2aa82547b15ab3846966314a90a9224047a569eac25aca8925122314c90d336c2267297224a53c645131c60ac44c20c1f44894d3245e4689521a2aa8c10d124a47ad64f47b0b7048d6b29e99818a263d89518ac58a789b9a2cd89e8087345471ecb0a6634c718a9a2657d7b125152266688a2a46226a58c10b74f47191618234cdb2bc26628ca926e1122d699a9627c719231135ec21c5b8a78c26d82a4a594604f29c432ee4dd2b08f069d2b21c470894dc21c9f22c44d270c8a2616612c53a960b598333660a265dca99a726e22cc88f628e4dd7b09d242296609b638c1ec538b5a4e9195e125296a391314f24624c4fad6296089246305135aca70af36c29c4fa5649c0f2274579524842bcdb0af2cc09e958db0ca6090e6686684cc5f8475ad4729e0c22344593f11e4384f93f17e65c47a5629c3052716b12a2fd53113256bd8578c136c5ad930bf11222636c959824fc5394669942b982153d26e15957c19a27451ad64844493f284104af94f30457c850a295928449aa60c91522dccd29a305774ac29a959b60f657851ca114d4aca78850af12b535453265dc93a9628212b0b6af860aa660c3057b1162aa33457d452ee1644a9212ba1123344595212a4854d5ac08a584c104522c688950892a4a692113429451cc11475345354534c5a51d2842a53d07b2423049e94b2c2142688a394d0d14844e94a28e296339665789e8689825a41a2b48c12844854d0a93148544c71aae1610b0a9a54cab95524e899230a7a4627e18e91aa69e829c628d154d8b2acb99371c62269982842ee508d318ea79575845c8d114f4f49c889ae649c9f8c1a6e0508c19a2a78b95853313351c49d2306084357cab93f28e5dc9193d23a458a795638d7b4b42be55c9c93727ec59530e637cc18c70c98b72ae1251935d4225853046699151c57c304af91251c534af322a08538268a351d231211972fea098124e6b4ca9892b2dc99f44c9c8ab8c9ace565672e23149e95d2aa5fcb7b0a0918a74946293d6155f0e504b114578448f20c12fec28fe334918ad54c16c918ab0c12462dc6f95751c331572ce555b912367d4526e4fcc1a960c1093a7a4947b1ca4e46695952c6f95766c1822b8c5aa631c919a60af2422e4508484688d62aca51ca28e2e4615410909525089a9a2608224c114a5d4ae8e51ec29d2344c9b93927eb58182abab22b29f985051860b5619a574b7ada43aee06f1261e4a306e37cb709fab21a2648c127a63831c668df54c5b54d30e29aab866aee21c34c668734fd450afa7a62cbb8a32ea52d234ac18551c9ba96182c096d0ac982b589b8cd54c284af13734c919b638d1f))
(br 144
(br 104
(k 9 21 0x50d1f0c91562a49c85952b30a53d3f02d95a2a57708f95a2a45f4ec0c915291a869680f62b43988f0ad4f445a760b655a46246b19272b2b4806b57c8d1a4254a92945a53b1165493915621429e3d855c7b44c6113b52c258a317b4f4b183d82ad355acafa8605115f0a731e358a794351d952823a83f03d89151c1ec4794e0ea9c863ad60d293a7614117b1ec9394b51c28cc72ad230918d22f64eca596b0e627a919921b69c8860574fc0ce4f52324a5acc1a8e0a7a764948f9632e65ac9e8aeab9371b62f8a793d07f23e9f9272b2bb8b48afa8218c20d59095069244429420962acab9991422883497e5295e0c94ecb496f069294e513d027d8527aa097525658c2ad4547c50c564a2a8e5084e52b10ab283aa461431e45a5391b60d64e5231231561441e4a149c20c29d23123284a92bc2a4505432560ab2a448a469682887517b1135ac4954b17b48c6da8e348a5834834a96b48ab14b1e41e5270a514e284d490a05e27ab08a528a5acab893b0a142cd95228a9ca760d22965087d092274558a08929422c84ed390a152c938f22141f41f5590794e5454d4c1)
(k 10 26 0x348791225a49c89d829a5f92a134c28cea5a26e9a89118228611a9d89192d12d156a691d1950b72353b0cd3044113b2d652d692a43344a86690a2464e851d232962469f8b31232bc1ec9f92350c410af07b3342cc9193f50c1d0af057a8e65c9f97716e9d89d9a617858d853044ec60a6e0f614d1ecb59632bc6989da4652c15e59889a46c686f0571a69f81ac8d2d260a9e64ac20af2fc2265f8a18274af5345f8cd1ec9b85783503da265f96629a34c5983a2862869f89d9664dc2f0730825289d8a5b0a6081221ec6118212646a7628c69864d3b19b1cc5189d9a6c189daf60c14ecab0a695e34c254a918289862d9330aa5a9eb0ab204791a2dc539821ec918c294a19504b29d6109f9525199716e55c93a9a5052b0bf26a3c94238c53c235371a648c95850c9195d2a4ac8a28930692d4b326a29427648c2bc5a9665348e952308548548104a9184af0af2744acb52844ec4ed3f26a26a03d96657a7644c9589d9a61165a91a11a9191d29a27e06716e29e6391d1ec1984f1845a8ab16f4adc13242841842cd1d2260f41a4c08aa6489113b31c1811a4afa8622c9b8912c64749f85353b27e89952b483d857a46294a31cab095a11a18234c3344689f8c2061534609234ad6106916a5f8e328406134d612b41c6508a905352b28e5e49b92323a5089325aca838c51c8eb2a3345841aa9a50860956245c10d325446896394938791c428a2cd3b1c648c55d352ea4ac5a54d15947c7d018e918a560489a8654448d3f11624669896b4219a8e8458a1a7e34c559412bc276d49671c6082c0aae08547493a720ab2bc69a9a548af92d0912ac50d2b16552c2cd3b059a768e8488b716615672aea2be8f9924a83249b88b0ce31cb314e28c488a515240823e698bf2543c8a511a2d4710c0841891889966578a68f224669a762765a84ed2327e5345984996abd848a565489d89d96160427657a8a0d39c14ec9fb024ad7513b1522d43ca3a648a52b407b166ba85999a3946a44894d12b4fc2904115f64450caf04415e34c8d29a3944285a54312a668b228a2ea1e4af37a0f4126919a6569922947d05d4a715e5e44188b11a28c528791f49c83241040e95e47c7d0795e423e3e9434e48f0e22a4719829e84fc5045cc9da9e47c9588e9235844759d0a122634c939236456b27a1a638c9d92b55c4f44196118528a25648d6134d4d0ab276c981bca5050ac2a6923169282106d482946b2ac47ca12bd432a44682f848c598c25782ccaf019514458951b44fc48d614742bc7d06d12b204550bf2c253c8508d0b32a44293f2f652c9583e8d3152475234f42d628e69a464899215e29434cc90d48a52bcce8a68a5644a90a395e5ac96a463c8276b592b0a748c24657a8612b4fd571412cca905f2463c88d5e414355c6999229c959411231e42aea19230648da53941256548369229c82a4a527e0f291946628548a6a5a0ab28e4ac538ad2a451cb334264cb49350958518f6b985592b4b45cd1f5342d2549592454315926a2a40b21bc8fb4e6d4b7a9a0c9334b7a5619a5994228a53c4d4c597b5cc11a509272de4e52b30429e15e59d4d14d31d4314d30414a578a12ee4fc4acc1504a3a96052d472565bc96a9aac88119a0ad284b5ad21470ab5845ed2d10451c538c514c2aca5a7a0578f6a695a4aca90c124423e5088f98224c1642a54f27a6045f8ac94257827e508c12bd4b14f25666a820f63045996523e24d35057852caf27e5a4a91ec4fc254538a2669770ad27a2ac5f96624e4ac2849e95e47c9698264a260f24ac9c8c136d25))
(k 10 28 0x7919a9290211f4944e9124ec4ed3510a24a19a13a334408c53326254530226e4ac495452aa4ec8f8c522649d7153448c6f8cd5e41a65e49d2e2314b4aba13a48d5116a214b09422764880614d55947c7195114e2e251c225351710ba92521c8f84dd2b24a1f895aa22ac66a6a44c939475641371952522649c9595128aaa9612849e816eac94b4d4b4a76214c10959271220f228c48a3e37cc78ab4d40db47cb88ab4d5810a6a5650c89aae4ecb915247426a4eca292547cb495d15e394548a123a0a1ab22b2cc942514728c727a4741528e8a18a948c348a594727e50c15f1a4a948c52cdb494af544429a204dd3b13b4f448c8e85a53d4ec474918dea1855c4f45fa465fcaca7657c4ec875ec22c30491a7615255ac22b295891969494d1166535514b409995e4ec3692d3440af2acd113d2965ad3b0a215e3aa46a8892aee09193b5449a9a25648ead2224598c129a648449251be47c638af07194a2fc6f8d318e28c494af11a3145693d1e4a88b51ca2b25a4929224d45c88525a2a4113246a285909a33489256548a50ca1526057106505094b2a41812ad13286ac96b06b334891994f51f089152b483295e928852760669121029e8495c43c86d2b21460f61e49d99a24ac082aca114e4ac9d859a7aac8e314a54a5a00f4652848fa4a19a96a6a14f1524ad251c64ec9eaaa19a5a40a51b5851caac92b1254f4495552762147d016c0f226a260fca90ca1029e9350278a31346045b5bd2d040a5a938958e3284a59726091d007a2ee50d1f5640aa48d1f14a54a4a4f4c115d4742a53b10a11f2ac3043c88711e2545f8a71729382d8e65741e4850638b62d2a18b39431342c21f93b18e4fcb70bc8874f485026ac61e46391f5fc44ca1aae5482d84584395649cc110a5184282ba4e294549429681594943d8a314a4fc9e9750aca89232764cd4b2ba4746052d0da0488f2ae83ca963043d023d250fa4ecc124625a495691592952710a28e27e9294b05550c9b89da3e49c1069289529450d330a9a7e8e851cab296495232a4af12d394d102462465095ea28ab94b03d8b32465095e6688f9232440ca508b095e2a450d4f30417e5792354525015e2a44a91f3358d2b224450d5149471923674c0848c6695e4d4559814f434c55caf28614259855a3e15e47d23474958342668c50825b41022a43299a578509221522455123e9288fa7ab284f51d18a23a9194b2565346890a054ad610e66a4a4cc8f85ad5f4749a92b24c0cd44c9f96d1121669b8614b34f4a1a3a27e8f92701ecc72d62aca7a3a19a5388ea4e595232ee5346092b4ec0d32ad4f0af2fc48c8993f3443444aa3e0da3452b0cd2c24480a72247b3341664a8d622c544ab09daeac0866a5612aac8af123344244c54f42b22144eccd06fa265f8c1116b084ec448ab1824d44d45f2c6b0a9e12a8f8e30df04d12a668b724e958d12841565a92709f4ac48d3d2e44ac534d30753042ee3052b334335430cd48d254b4c95042e49184980b68ea8652d234ec4f5650db29a2869d8d118293849a56192244918a949411e6d95328616105fb1e68a8a2acb38b3064d5f2a62ad5929e49c53d410a7a66a3855941684bb83e8d148c6d98228634d3f4942be91848d7b051d436056b3441d5331795a459a3a0a719291a7657856525030533256ac99336c1b6a6a8a2d6939470d35dc18232468b1e5749a94d0a38a73346d8ab1725356d48c2bcba93f15a34460a761a21a25ad2316b6841569199234c599932664ed1d47c2ce8e82551d4f48509fa56322a686096951c4ac50d2729aa98c9a3a12a27e928c534c27e9591638c1814f4aa9672ac8f99b1271d46694d11f62cbb9252569184485f9a22cc548c12aa2e455468ab23353b4b539))))
(br 109
(k 10 24 0xf6a693f2a22cc2424c86d1420b30ab8d2294a1069205210598a126e4c96d2149e8ab929554bf1392ae0992cc2cd3934c25ca12744cc9196206b28229851d232c4ab9a213a4ccb712227e0a6029aee56c47d471e53948c498b32e53b05949ea422422fc990b21e44855d03196e488b94ec92ac60d60b214c5693a1f44842765352124a46c7308612e998a3246508e3157254264ae89d34c5e4ae95107b2665f9a212e344a886b1a648857450a365c8498aaa6628c7183d9a6244568499470d64ccad9722dd3953c484ac93b2c64cc4b8908692d211aac97e2b4409390ad564949351624cc8891724a554bf0b14e4790970b72849d07310a3e8e311e1290ee2c4852f223c8f9550b61f44cc791561572c49d0792b4d10a103d94245c9497e15a9c84090a5981dca115a58c498e31a64881847b04d47911a3da723029f8b32e5452bc27c8f838ca160462cb1aae1461424f8a9b22ac894ad25942dc4b9292365f4ab96d077256a68b2a8a9d813e3c92116d5a446991514a88992ca428ac8a79a238c5fa7a11e17e3184797b246998318fa2722722143283bada1f5230559a24886314c21823c9091a0fa4b9660ca2ae5f94211a2145583a942344284970b30f65f834834acab18e351448c18c18c972421640c632a9621425d232844d4772720630a1242235231ecb59572fc554b38a62ce296194a12aa518e353caf11f14248c0cab0a7609f5155b2c625226646c6290ea7828a7a0a11534acb192329e9a89a88fa5627827aae4440c22993316e2cd3b0ab11a9eade1754f43d16d0da0b74eca3a665342353505195e55c88a9e04d47928d1f2224ec5988d51446c5551154c2348f8bf25656cb694729a2cd234e42cc8f88b91f1674e4599232bc2cc71aae23eb682ccaf142bb828cbb8e321c2cc7195e272b6a222722da30b1615e2ac284b311655d3b111276b1845cbc93528cb199708759c2993327655c9b8e353d4b2e4c10aba5224ca793726628a8b94137c1620772aa2c44091e51a3e0a32c48527611e12224260a7610a4484a8c11dc484224951468f96e24c0a64789193308d2da4089d29e5cd390d627269853c955e4ac822962039254a28f212e3b8478fa4a4af09f0834a44cc5904b87b1cc1ec4328a5042660be9f8ca6982cac630a234b9a4657824247c918ca579452820e89312903ba426094626614b494ac9211734a446c77065074af10624ca50534918a3a523d97514b55c8d877146578930bc4941e5591460eea292114f242564692c413eac86912e28c25c4fa52958164d330a23c418a30b4a82282ac93b2c452912508e30a092327c27d450e355c9d88d85051b11e99833a4645caf0a0a3e5184e48d2ae24c2bd1b25628d3d12328428e4dc1cc8711e508519452da48d1f0e3146ab84f89b8be2bc9307b15e5b850a76949722ae5141656104093a2da27651c595842682992a11a2553d4e43882096213a2c5592824a4075236579572344992923e5c8a10439175942155712916925c698ac93946c46c8d13d45d3b12926e508204a10b21b44aa4a10e2fa289771262729d85b1a623450a3e448e32cccd)
(br 113
(k 0 0 0x0)
(br 105
(br 108
(k 8 19 0x2cc5fa261c4554954a4a194d2f24f412a44d3b24e534a1a820734a451c8758449d510a0831c2826090eb58448ad29439a4e10eaf9564a44f8e72469282ad270c723c919472762aca395725656d130954ec294c70ae932938599629e8b517e2265081134d4a12cc9286d09d94721cc129a48d6111324e56a421692422c4a692331c484c116a2cc5fa7215a10e938bf44418e918a50a113d2b62ad4724a39cb3113166648ac96a14a5745d5210f23242cd1316a0fa5f8912b51d)
(br 136
(k 9 21 0x56c4f4908a12b222d3f2a44e88f0f628c539230a91434849192513d4ac5d461061152c084390a12129c558438be9c9822b427a21cab11656cb309e95626e062a7ad587d15a5acab514cd84f4ab5ec2a44f5450f25651b029952458a2873286236438a2937236c589baee58d5b0569250734f5452c628a314a948c9583c8554a1564156569226642fd290fa5b460858a7a12237c588613145042992b2a53b05a8a151424463ab23122764ad5d2c44084e92d5a4245291ca0a331492828643a8a10e35a7a10e58892ab22d42cc2c4c54ec3c9524494a0814e5450d221c528b131410e2463598a24692879162548b50c52cc328bf0b11f42cd590498549390f648a8a2fcad048d2110aa29291461e45a8b117e13eac8ab28428a5584f54548d6313909b9393152105298a9e8b513d2cc16654ab22fc4f47d062a4247c5887915d2fca14ecaf08ba864dc18a59d432ac3145a8bf16208722c484ac8b52ac8ba865282b4a517e3d8a18294c50a52fc3687b5a42956d4ec2a4555594ac2765296723e27695aee0b69855a4b89512aa484cc939252628b556c2846146b14339cb19370b12ce2aa2c4224c56149085188954cab16b0c551c8b16b0870b1242b49892aa2fc9ca862d2b1b161472a6628e756c314449750bf4e4aca56162087554a11121ec52a766085b45b4c5322555432ea48427cbf48d2712318a0b7a4a508ad0b1204478f218e18e3c9221ce5985745f8ad5645547924a4f4488294790ca1ac3b88314e2fc5992531c628b20fa2b618a9e8b52444f4b34e428c438a70d649424628c558872b229492ac227a2c98e1c4286908b304f9210f4148a5029554289394f4c508706b10e2cc5f0f6564a10c52c42b4b52a51d)
(br 144
(k 10 28 0x47d391165d42be5483d8ab51c4089908621c35a8615644cab8538ab53c5ac5591f59c2a49c91346c2a4b3127276564a093926a20c284cd13b2cd4330418213b2a4b327e6ac3589350c489672362725d4c593f12223c8da3e638558c713b29c918954ac2cc48ccd2bc11a4781b95a03d8ab2a45789911656cb3122a181056b2bcad2463d8570de21c4986b1564dca931c0b492d39ca92cc398af1228988996a3343346504f83029aa72474a2847d8128aae819a2623e2742b9523d89192645caf1162acc90ad0ad1929d94e0c12462b4a91c45f86388b15a23e24ca519a3245f92a19295824c3daba2ba59810ead8438438fe9d8438e722cb313a24c518649560e60e651d132fc2945f8438b3474246648870ad2cc4c8951a44ec8989191310e598c94a4af18448c579220579660af14326443ad214f51d590b3126948914ec5651d18410e0d29d91d28a1acaf09e64830a3e09f10e07b51c7383490e598ab1840871946115a29c358953243244f44d811ca10e06129420c459664c84f8b2132bc8c4aba5a839c12a2090e5987725627c49821d13166558ad03d9374ec8b823055a460360bc8f88f8ae3d9925781693f07b47c910b32d4a914d28a6084f9133062463183b09614748c7b1234ac48c9307f05a456c2f4dc1dca6a2650c7b07b12caf16a32e21cb32c60772fc5a9261666086094e10e3183894748d3b0578f67399a50ac214a0c089921c2ccc91842785a94a27628e0b34ec8713e48c650a19131ec77256669424e45496208f2bc1469c85a48fa4e22e20c4387512227c5299a538938f208f51ca93045a85493b23a294308af19a2d45883e932194b30538cd2a4588b31c49482bca902344888b24e3da762acc70772d4528932b42ae2bc9596207d2c53b2525f86041bccd0f61ac4988995649c4b439c8f9665291d055a7e578ad1625481041ceae94a1f48e82599a2523896614a639992723082bd811e4ba8e510223e488bf2543349f84edc148c2464ecab19a2e64fcaf1623e83347d16229c590af28a0f646c2bd3b3341f48f8ca2d4b30a2a72574d482765789324620b0207b2bd2707909395e0c29d93913f24d7547417c46caf2d4ad11f0ee2ac9c98264a7a28228a668294334c11668b87f2b25054f12615e558e714f28a12c4996b28e28208a668a6a8a24cac8f622c4e4a79562d62ac28e57a9a938508cd16673a860a7304598609561ec5343246695e47c59830255d4d5ac5993f28429a50916a38509ce898ab84f94d57c73a56928938990a50a507a169294731464947912912411652925184d282764ac8f9252947949c2953f05594a1e499284368b3073a7a49410e9d925264918ada864acc1073a7e11b14d50ca131247c9293d2c20f24c94a2cd8112b2362ac49d3b16111d27a91848982588b34e40e6308488a795e4f489a461616046d0610c091a578308aa47cb30b2a46939920410ee57843a26154604a79455840be9d89da3a1bc17ce70ab44ca3a7e12239c6386f15628c50c2b8ab2b60ee60c3595e1ce898be4ac156a7850c77614a682f893584958da9185589d90e56c8d855a4645c56caf2cc4ecb289d8a11ce439820af0f247c282a28e227647c899236441c51d1232761228da52c28590a2828da9614ca971322dc94d2ca9e88fa4a1561ad61094a7a53446d251a9164b992b13b15b48c66c4f25647d614b4126919250359563c89f11f51c4949e92b504584919cec482c83595b584928928f20ab1cea386b144495415a4a52a4c5)
(k 10 22 0x2c29d91715629c378930928ab015d3b24666893156b09422084389f1dc298c72564f44f410eaa853a762bc4749d98eb08968c72762bd410b35444b48f93b24448c9ea4e23a47c89a4a2c2184584af33410e6691315e5092a12344c9d89298e282668a124e4481e45995e44c5091713e24cad0711534741753b050567122578a088f4ec9590e2844ed2713d23a1262448f94a4aca304995e2449e88d92525647c9d89da7a1bca513d474951910850a39568f923276a084892327a5552d0a7aae5ad7108910e50a266284ec6245489e8b227a38ae228a244c514229433559044ca91564493b3344892314a6d4a1171204368c55852d3321f4c28790968791b4508e70b215651439c4586386f2ad2717131ac084499ab48224cd2e2bc8669132462943351f2a5250739335ac494224e74ac91844a3612721c488afa7a112a29563024b4112428c4a4e29c669ce89a6a2b22ee2b293946514ba879047a4e9e8bf0114a7166b884b54729a1e53d08b9254b5c111728e48d99049ca70f2534890d61ec4795266839c8708723c39c8f97712b49c969465d4598bf4d44f49387d0f22fc519450ab494c505390e3145f8794ed3912d11324e0871224ec4323e6b445554554938ac922515351612a421c284a384f9272443493b156898a288fa4e4b49d8df0872a4b093d294c508703ba4e184428a944c3489eac24485080c2a38a915647ca1246244aba2610e3b93949447c0c2548aaa2e13b2a48bb2e09f2343b82216628c548870ac11746c958be9a8aa8a91e42943d8a9114a109693b10a47c5989d89f22e1ad712253d11f1b4cd4a4c10a111329c598af156112898952362ac549660a944c7311353ca282a42b6c19669e8b529a66821c73a261229e961314152bc9612b23343d82095657844d6119a514498b094548c2bd5328e50a5a26a4f52715a25a48c5947395328e314d0a4e16648c731230919523d8b32bc49c9eade11b2469a94d07b1144a8a925666a4a05598a11229c559c11225653d1132bc1660f657923156b08930cd2665644f2a650a5a5b48f8ad4ec2c24b5472360c748c538b31ce318969231661669293f18a2b4ab13d0ab15a3152327e39c1f4628ad24c19a508af1261f49e8ad1ed3b02a54f15a4f46689f16a598e7126af86d47415a495591662246292d2f258459c6285792b4949393b12a438628955d44951d0ab0bca7e1ce21cb315610e4aa3a38293857a2e32211d5e4a89276042bd6148c2448929a0fa60a7a0c1045494a713b2a4578b3081254cd4e42842ac48cc51822cc2564ec968be51c3c90e89862827cb30910734b48f95627643a263053d09d95714e53460a7a9381cd131135cd250b32b41412b51327a27e488488ca09114d2b6a292d44c44d5927e2cca12bc13e05f09f65c7b5844383d9265088914e09291b1524f9421b4c106d25409b8ce55c4fac221c5cd1b284b304ecc110a59893152254578609229e99a94992045c6694e3ba4a10e628852760a902ac8bad244a4e304515134949d83b824e9198a2f87b15a2c2495390da1425995909c9561ec8b93b16a48d3d4740b34e43893b125224a708527624c959426699205044e459a7a50d79474508652562b4c930a58415e47450992928a554447c9e93b554b1))))
(br 89
(br 137
(k 10 27 0x55d3b16a0951024fd3b0b91ec5dd1b33455a3a52c156739820853144496112a2d412a668854f42d46688b0c219a608952e46f95d0c90ab2e4a9029ccd12a2dcce8a93243294296827ccd0a5857a3624c5499a1d44399222cac8ab0408a952c2366499aa28558538c11cea5ad219a28454866a5a39c628af604604968449ce234668da928504a90612841265497212d0932a46f18720c2ee51c918de5341263085104129c1ecb70332345797206f2e5550514954117e11225a2bc92a822e4c9055ca9554cb96d24a19424c6483395207b19c648931943257509695227c895845f942668334499424e87111f0a591f16e5586713e5c85f044952274329550fa1354f4aaa766689e90e1a42e4af1350fa19a11ac091b05b2ad1f2ae9280e29a992234a08a925a428278369350ab21c850832a4c516116108a10a12d2e56119c9aae2092b02b8a9e17edc8339120bf19d9907b04521c5595250982948928a919a15222c3345b3246f96205789da8e22cc904f2962365490e5684714e39c4e8a319a2dcbc80de9695246c3993f15e6689694615e3085b90a5d445a7a2b4504711025645f89925413b2d4a58268cd29c3d86699214b0538f6ad8a53344392a0de19a5786312d27c4988b1232d40c25a90e19a518ca0872d45195a08e21cbf15639d6116e5081a4cd05ba362ac459929284ec4984293e48cc91ce6281a47d0c9284b104c90a05a90e46c3e89e10ac98bf0c9334a130a0ac942b09692f2504c287d26a4a4bea96053d3b65457d570bc90aba864a8a146668ab95e39c7d4f4284b495927e6142852d252504a695219a3885b8a09ce2ac4f8cd13d2a52509d90e10a48c738fa12339ca90739522fc4695e629829085844ed1d2424948732e1564a4928df0b61acb386731656d872ee55c0871722554758451d3d29e22421c9da3a27a908ad24a3d86f13b24c10e2fc909420a50591f541045a7a9093512932a4e95a0548ad475412f247c9a961224224b915f2969296e39cd9)
(br 141
(k 10 22 0x27a25a928df16a18a0832253d15a8889916212604b8fa24294a7a2a4c10872b421c11a62894a7a9086b324324a101391169c54c9f0c913eaf831448cc118c548a10f6908a99235dc48c2b4af9922044f511123264931670ca4384f8438fe31421d5b0629924e48889c982264632da0630fa608c912a314a70a124a3da2ea7819252d4f27c2a53d0f621d59014f3049ca224d4ba92d21d550fa12130452860454992569114f42a4950418b689721ca59521945284b8c62340c621cd4a426484192a62a7657853ca90b72b45a8812421522bc388b54f42140a94ecc721c388690e6294c513d1f42c4890c718a4c8aa9424940fa638a09213144485795a2765a92525a284c94741334ed2d15e4d45051d029eeaa825495d26a194184c90b294829c499292bc42a420408874753b29a0c25752912948cac91727208353c8e9790e21929d89f10245d21254224534c923a1821b147c8905b8c627c43992a08a0a462422bd170c115294a4a28211f224224c14a56d03292623a9e8b291f2769c96213f324909730a9ae69485bd4f45ca102f65491d285c3276294ba9a927a14f2a54107d0954a539554cd18128a5dca19574b4cb94b16247c9ba762c6329552e6081141304ae840aaa153305694b4a5957141324588a12e2a7830541544c296d14129aac8a0a6a13925aa085aaa25644ed6d2aa19a2d53d13d55c50a3a28252c53c29eac90e5b421d670af0af2a44c9354f4c115125416e27d4f15e47ca31be14165c322a0a9e1945055514f5cc23a15e609529e814420a82b885b541184282604608a08c2a794266a522aa06f3424fc5a95b246dc89f89bab2bb9a353c16aac8ca13e59c59d432465186f85593b2d5750a08c15b448c53d172760bc329372a6aaa962b28f8b6895035a8aa585a946448164c28972bad08a91be12e1269f92d16a27c1ec5dc8722e1d8a32bc16a5dd3b2e24e42d49d8af54c5baea0b2ac827cb52462dc55a3a9e8b1444b9)
(k 10 23 0x3f859d6d16750c5890e5542824e4ab8972ac568544c712e55d3b13e0872d44b9722763e822ca510a2b456cb11525ba7a27a21cbf4744ec4753d2d252ca696126a669370cd050ac29b84753b14a9e82ea50ab24749d89b8ca4f457c2a53d25cb94a457c9d85b8328510ad5051d095276668b54f52114b11608713d2dc3e8cd13e8eabe928e70ba94d324c58a99431ce2b6609473169682be5c91f1168e8504c939c6094d16951c9a98b4e416116a8e9920cca7a64ab655423a66a7225aac88eaa29d94b22e1520f64d4c149423a438ad0a9554528c515b2765c96709d8cd2dcb989f52c28525049a9e2ce4f8a58c9a9e0a5a4a608a915a2e49d9611ed4722e5785cd590af4745b8b0a5a0bdaa63d94b53c305174dd2914328e53c2824e51d4ecb08e724a47cd94cc2a4485692c22d22a8c92f6306a083aa7211111250492a965ec4c8d92525289c8a093d2724a490a8aad81ecc70a1a7a738538df16a3249ca2e11131c948d924c1a53d2f22d5212722fc3888915a3643e8c92522aa761be31c5a8d913b62c648be16a2fc64831ca551473161050a76276639791ec3e89d98a58c1741ec214548ba648649251ac5a8ad9393046ca7a18a0f62b6a789f2c6b0b160c1314908d92221263ea7658cada7a4941ec9f5ec15a9e9171424945fce722c11e0a95ec7b4f56704cab6284a30c72542229e89ea760f64983da8612c53c6324a5f8a18a712e27c458c728e31e24a62d472ce29e1425fa2e3d97f03d9465fd770c15b422251ac6132324e71bb2429da96578548d922e284ab09ea820df5b4578b50d211a3da7a5553b0ab16a4fca0a3e27ab382ac6854b15e9e84f4b51b237d7514b59d4f14f0b61ac3d95f116518559628886ca6a32447c2552d08fa7688a7229e25437c4ec559523653d2ce0d61eca34a4182948a92a250cb08305294e4648519414b45a84b812ec194714eaf8df4f41ad4b18a15552c1ec19c6f2a42a51f0b26085195e14627c3d93b15636851856c9db324093f13d1644f5855d51111f2c5452e4062a865493d2ea4e44c82b462a422fcc92bc558484af1be28c4e8fa15e18a6394a286324b10df16a16a9e8a11625c80b51aca92e456c4b8e70f65182e4df254908b1050cab0f622ca531c1f4bf0b92851107b07b1569e97f15b4845f8df3651d04093d4741610c74b53b26a534c92da5554129627292815296a82296929822b62b612d19ca158419d4506714f2bc9f92d50423e1eca926a6083998b07b2bd7b0448609929e824c672842844f47b2e53b4a44eca389d23a6c8126a794e51cbd89701b2a592ab194328a474bda7a1822e64a863a861171eca58c7286a79394ed2133523)))
(br 85
(br 137
(k 10 22 0x57434427e6892314a3c8914b44949e83b86d2460ea1b44395b1ec939a227aa683b94a548850b911f4f45f92518a5344e8b093d02c97247c42ab63152d1610b093d1448fab64f4a68a29420f2968f65c8c9123494418a692a17c53cc52a40a66294a12a1d42946d0a914a2b6ae92724421c9d12548cd14a42b4b505c9227281a2a293e48c5b891a3e29c18a2ae5c95e59c23c6290e29e52a5a5d42a65c8a71222793513511624447c7d1790a105a548610611421f5592bc6482dd1f2ce5c49a972c085290a11f494a393d49c2149692727a24e9295939c27cab893912324968852fc23e214c98912242e89e94f10a0c258442b022464788fa4a29e26a9e98a0874d49e9a25785088514a2782ae0b97207621c2364f95e48c93a3e0a7a5a5c8410aa55d7705095e4285794a5496f05151f2e4418489a2534aa92514206b23e344b91061a25093e1a291855c770d62ae68ac22aea782b644a3e55c53cad91f2bc1ac3c89e2ae13d63cc095e13c53d3b0af47d9708922cb752c55415ca10584b92844ec8713d13d55c7d09910653cab8872bd4b0b90a51a25089e07d15ea598a18a55c579612140a35555725a9397e949821352642140772644694a2dc4287390e1ce4889e29639ca353c1e41a23ca961644d55907f18a29d6f1922e8264a6959252a785d49c29e5b952099282564e71524f89687d48c06516e28d610e63064ed4f079252528928be48ca107d4f4284b10b088d2843b8518ca1f49292730a4f4c10428188f21842a4514f429461ca90a912641a9e2344a4650c114a494a107929e1b4329620da48cc93142d6a6850a7e29453cc115b4f49d862a465f8ac9290164a52a4c51251b4488992462c45f92a32253c3085f0791cc324398992d22b6a596b147304738f6132ae852c4e8910c2ac8b38b0aba9494a015cc51622f8b755c2642e98214a0ee9f8da16e4884189294239c7b2a416b564ba8a3ad260860ab693851cbea862443d9a714315cbf8adad60aeb3a466895e05095e6485f982728b54842dc5a4a50b90b74f53f050a822fd2518216e94852a4239cd9)
(br 141
(k 10 26 0x12d0484aaa5a5944494a4e45882c821ca9475113145381ac930971f42526289909098a5494a16241a7611104f51d444591111ac8f92a1f4a292214a4b525111169294ad090844835952888ae8908952a48ea5a528358fa47c2d9a212554c284304304a118c448d11521a25194a14614630464ac643868854959304489390ad2d5430a30e5474304d10893249c8fa12e24a449261113945485696a3996e29612b0bca782084650c358aca22222b19463944a47323a5c830451a2229e21d291291462c4ab835a22bc8ad94259c48d5525a37e3f89353c4e496a8606d28d9723e5c853cc120c9080da51828523332908548c927250494a96282444485392c4444968a95554f1211411411422c6608c948455d1153c53d3712919585083051a52c2a3e6288f829a5ca721228889d14b126252b3891962548919554b44e52153c504a892126e1942e4909424d48e853ca9445852542a4909232722c421c14248c4b9391ac0fe628eed5894b2e25424262926a784a4c11948ea4a097246888a082446087f5dc15523091182518934a4589351574744ecad92344410e88935282a1894a3e5c9211211522e4948184484772222e4a903ca46588aa0a54441e49ca424a49a9820c66485e51107f48d3f3141172c4288294a90b24d4c1314489062724a490a4a9e8908608548991553d26e061091b0292b5665c4f51153c2ba90ab627648492ab232e56c4b9592464953913f2ee8f81543a9522945545493a28c314306919372a48f83b8fa0f29e8a31855652107954454c5189114248c8ba4a15163c9e8ada22b489f92327a6484849e8d665c54c91ab647d395143049f88ba4647c9b97204f92e908a2a7e27a60cb6955282918b94d45d49e84889eab628c41a8a0b25c9350b1a9ecb80e69e8d64dca79234ec56d590591fc2a45ca3e96817d7712d2ae64d4f0ab9231ac2ba762b24e51f24a12e47c4948f94648460ca98754f453c5555b24a91a8a9484d567091890a766745192d2ae3594f26ebb83d9631462ee31d230a992e48c909114f49bab620c3144a85498e5285295b65c15d3f0c1a7e65c3d96726e45c7f474d12bc4e4ad83caa215b31ca9132284484b11721432bd1129a28a0914446e5430b928c9d8a9857a869a89d90629d3924a13b0fa31543256286418a73469082e89ea22c189093b0794d44f56958c18a2e8a19722a4515112ca15310629da318a4eca1a72a8982738df)
(k 10 23 0x16e047856ad29e84494215aba9212dd1d1623044a94f24e052a3a2c88ea865344a888835a4a27450cc595a3052710663850d2712530450d3f13f4ecbf0a10b74740ba9ba7605fb16ac91d27eaa844a9e49c2dd430304b70d6ac92747cb909925a2e49c8a7845972948850459a2888550a19723e92508b3644ece508888e95a15a2864a8aa93d1b28e8b21f4911a2314484688648888bc95a4e46c9220ee444a79a22864e4c547494a7627a3144f539139139244d11b28f8729511523446ca4a2821a20ee0ee68a42494a9028d1f27a8e94524e53c2b5551213145a45482ca42a1a2209d4ec990259524944b4c110a15288aa225a0a60e68f868a5a1ed4527614f4448fad6948d9294c70368ad93b4f45f9432e44a52713b222364950b09728e8889426fa4639c1ec0f214294828d292fc23ca91320f2939822d46c94a112314689392425349e93525a25215347cbc8c55fcb5856468a423649c93550c0f650c628c12949f9234441acb74ec364295112a624525062a76344928484688912a4aa8c94b49485d5292428fa8a1a24a4928fa638949272aa6f803ca8a8f817a5a5b83b91f1ac8b88b8864ec2b228c6b2962a656c43943444b782f096a86538a66087324624c55ce50a506097e4d5592466c84f45885393548ca68c92869d89da52364df12d1b228c6fa4e5c888823ea1885112a589914316c13ca98a74e410cc705899323d6330429c8b08f25c444a91211cc50464d1127257439906222499ce9584a464825d452ce6885041623c95f4e45189113a514c192d344baa3a0275112fca111f16747454496ab65549696d16754459d412a68e88e8a94454717d61c4741dd211832b663888aa632296a4e05756c3b86b23e5b545047a8a0969093545cd112714a2f28e8938a96140d149d2115d2aa514a8a3a4458309d9924e4651115b4c511111115c9a8770774b48b972a18445451672ea272649111468e94b25214730e6880ee688c551d2122e23a8888e97217218a63a8a59d430a328ab68a2ac6b08a28a8852c4b23e25252d835144a9673442c411e549390a3b1e45d4b51451d671392556111109d4a496939132364bf49418a4444a4269a227628e3949c8b65c863ac62722294d154444394b928c30468a4e4d44a831c7d14311e49c5503d8aa5f8544c5122518a382893b13b272a184d1541552714528cd112a9085c85c927079272272489a22a8b19462552d0970a94853f0d130a928146c089daa2d38588aa4fc9291f14323e9c86acc7444152888b927232423d810bc8aa689250d11928faf6139444484d11723255b1b28ea7a0a19413452d12d4f415160cd14d412a96ad212a13a5f8c18c1ac20ee3589dab649c4b84d46b12756c8ead624e50d7f34414c4198729615214d6b14150c3246514662a421653244b458d812d268a4a090a76b584b9a2302534b90bf296276908ad9671214ed2d5849e9254a46c85080f44b9272440d4b51825c89d0a124ab4817e6893a3042549e9a50bd291b20a6274a909493f146688588bf9529e8911b218ab0849ca3285214454f48caf)))
(br 81
(k 10 24 0xa90a9474588272969720872ceaf8d1030a5248418d3906156c9996345c45ccd30419c2861fcc124a29c5694d0a12e42525099a5b48ea2e3d8a69260824a4304668b56a4a50c71629f95e13d2426682549099a29e60a4a14b304c5060ab6688689110d62a40d156ca695e3d83b8d118a2440c84f1526089714e225450c514522e18a948a9344668a2912528ac89687906d0791dc5ac344448cd06d5657712c5647347c4f4af0488771e42449353d290cd08f92b4a4c14d412e13cc128411f1ca4b54515e345292865644b54f057a529e9355041e4116608731b45087b1122a452897444b90509115e4b682e511554589430b94e462862a4208956c2bd3f34434449a4a8e96e08b94e908259a24e41b45b827c79304484992bc2224e4a725a08a9a94d13931c484b121c39822250c305352bc5ba7213215e8b9a222e549720b91629a94d334e709c917444b18908c6242b284f8ee1290966088b972528204c12724d46692149c42850a3a172143344888a10bb8f65cab625645a5a2422428e92514a4a43951124c2fc4b55b1621822e45a45c91f2723585b27e09f0e61ecb92d21729c92756d110bf1822642c49692727a5c9162729285149c9274458b0c10a2a7a5c8a1942182bc84e54529e928348c158450cb389e88a2754f2728895f29a27ab1aa22649aa9625a22250d2525a8b93d26a25a93ad21629c91d0b157c5c82847b24e4c85c9271111728b89927cd10609725349ca821321322b60f64ca9e509390a112729e4c88313e6880f60fa4f8d60ce45d5b0854f4d111e24c790a11a21ac9515a0720c63c98a9080d128466a4a4445c84846898aada8a2b6938258cd1211a23d89106b31456c3d9821225c85c88d27c49a9e0792e468a3e9484fc1ac53a86a29632ce09ea968b8cd2ce5044a466b1a4b43448553c45c4d4c149457c2c49a95b10633a3a2b629c508b90f63b8142358f61fcb985310601b53c7712611d7746caf04589950c34494893a4208b252a2a220968d92b2941ec44451d43294bc96701dc935149598aa791f0d112647c7d11f29e50c2646307b18153cc12c62425881e46323620d110a6a7a50d2709924caf05116211f2bcb4846c794440d12447960c4448918c244a90a91d44b41ec588a712a579328e85cc969212a4cd31c29e22e888b11a22e4c58962649c8731391691721729c9820b94e49929a132588539393341825c9390c6345412bce70295454a4b19612a2142a7941127096a9e49c8f9172e43148b25688845a3a334df48c0549424b4294489351e4b7246608b107910e2fcb916a1121225c8bf0b73445082e4548d118a5b85b0bf0fa23c8f8ee13a26a438452841a45095713a1425f84529cc10a124c26a49c6687910a24c4e9422b696a469481450fa2e4ab96d27a152968509a2948274a128234496a4a608732ba5b8935644a45fa3a1722d65a4bc92d30421c28466a8e3141ed272a60439065b9a21824f84383d8aa93d26a49cc11e45f9729489305f8d111e254568c514224e0f23d8bf2e43445087918d291269186096257829d2525a62cad8d116b23a5c9ce2c257c234870c506095e0f6688c548d2907b56448c48cc117e344790de18a4983c8b127c5ac3455b0d14fc628952be2944d44d45d1911e44a54f13e608608529a25883499a2d4b70c10a117e24660ac24942c42bcbf344498c52640aca6a539273043044c91b2b2578a539c10a4a4a094d23a11a5096e23c568c516a54a4237d13)
(k 9 27 0x12554c4486693b20c23a4ad3b0870a54ec2949fa4a3d83d99a5b8928b149c284b909d85553d162484928a124c4796e49c9702355524d2309da5249c9092508709718e1aca1810c9727e9e92524d1d0974aca58508b7334bf03999a55c5c8870399260e66696e4f88e82fc4f41e5590972fd2916258cb92664d44ec29457c9dab69e8bf4742f28ea422669296e48c2e4474bf29a2944749292b242af92310e4f9160933345f89492b2e48e9be39c0f60e66487f24204844b284cd0f24fc29c369929d88516222c2c49d1211927289d9b24994704f8122928b9504c9334368a113a112324459525641ec62a4208b08b2a45895506129541142306928a0a560832952911d25224c5889294a258284a52b624c56a4216d0a92b4529251829489282a5292b51d045a8e15a2a53b4f44fc44a6a141494ad8934847b364b706496e7384ec2b41844b4234a923a4d4b950449c911254fc4082a4b717e49c9287d484738f624e1225391d1ce15a2a44f47398a1ceb09790f29083283e8f64c83243d92205f2a449cb950418a5e53d4852948c3c98a4b4308912b2504468b70b998a1211ad4f0f64fcc90ca2423e89906b4945f9552c22423145b92a3684896111a39ca511d1230ada4655c5b93b4f42a46d0f6909552c227e29491a4a242ac88e972588d924c6095e0314b6a824f4933245c9be34513))))))))
(br 136
(br 150
(k 9 27 0x3942a42cab258c2251d0a545c979232864aca29290d2089850a56545612c651c9b821d4b15645c9f93b28e4dcadb3a4e4df18250c938488df46c6c9721450a9564348cb25e48c618899722b61529fa561429b84494a14aa18d95844d0df0918e322e4ec89af22a49391b122364b92864a85c8508579be34ce3075038cdf2e46ca9e564651371a40af13e7197234c870af1be39437cb926c12e7185b85b95e45c9192f15228c2bce528491053cdf1b25c8a5ac6146438912ee172aca560d316e4881969d8af53ce52522e42e52b0b9194a512317293812b49cdf25e28c609722449b8c71ca34cc301b4b89be6b4ae9728e82fce509d9caa784d9522b2a589123a4a44ec9181e4c31662ad3f0ea27c4889335a574b90b94bc2e439569122304948d9152a2a2609d9ca5a4a51a64a4548871822e45786518649c8ea860e52453b16e2045f89d18e658b313b18e48cc325658c8982dce518e2fc3c93f142578678b718e8d95923a2e44ac898a10ab15938c619232e4df1b24a8ad84ac8988337c5b8c71a6548a50d2204c4979252244244528b30d2474ac8d4972508d91c55513b1b20ab09f38c959be5c8564df06fa564e4b926e4bc488c71a661854837d5f24633c2dc9f0ae2acb93422bc418751228986f913159226549450954ecae8812e2244619129e8558b72264fc518278246449ca1b4519212a45098615663844ce5196938b30e52bc4e8a518213b0ce1643a98214b30491152166ac8448a9514578c3226284d31b292861830ce522e26c8995e2142fc890e523409b44ce524258ca792b23a49ca30518af0a114a2265185299649cbf394ac91d25430ca904d8c3394b713a2460472353b196638b91820a296e32ca515e083554c12564745c91327a8d8ab344284474a51865e49e828d2b2e4c5)
(br 95
(k 10 22 0xa285792727a9091d15a314528b108704aca31620e64acb8a968989713e9089094a26c5c89d95e554c112721424e9192b1a69c890a7e2a614253d230d31b68e8aa89392912e32a9f92314a508b14ac36c95a2e0164b6a9250a5620c254a2a3a8985791d0a324e2aa4dd1d08b5b412d4f12e95895a725c9be27a11337ca88410d2474a281d28448c899450a149c189550df0d4359432e41be509a612b525211822045696a1be63826e8e85194b494a194f0a387948d3b1230f28b81ecab19e24c24d3b28693849943564a103c9424a855414628a4214492891a7e2b61e5551ec27c5f0a333c19e9393b26d4914a23a2aa2bea4ade276ae85592552d69092a42292aaab25092944c15628c3e92944c5788b87932cad052ca4855a7e898a311d1464954512545c4ed431960fa9b88e889a46939421425291230c2968999330654c4ec92a2e4fc54d3724612115e5289f0e62242bc7f0f214a4289191609f4dc8992a6186781ac9193a6187f0f212c429130b61ec63861916a189381ed4329451457d210fe16d1311326ca08cb24c07344d4524a564a78a098632ca334423413e178928b64851314a24e11a0fa44a260011ec0e69292744ca10a124a1f4d126c44d5302ad2544c6890650c2bc2ac90a264e4a3304e50c12aa13e918aaa8a272598891410ad0ad4fc948b31822055524a5c4870834f42cc438b10c295d50c286aeada6645b52b24a484ad0ab1124d80a221cad246a29bd1365d4428891029e89e8892565aa3a15533c12a95a7a22424aaa9ca0a08ea4a8b513a2dcb312b5c413a92a3a2d214f0faaaa7e09321c5189515650ccf0950fa2dcb30b725e09d2dcb308916e33c2d84e956a18978cf1f4732b51309e9392464ad5f143104ba8b8a3a0afa7ad7b2211d10c9b96161448c4fd1d24ece89e8a1a522724f52f11d5045c53724e4ad6d0c1043ada5c54329625ea79130c14dc4ec5b54129e4dd8527e48d8b16d14f4dc28695aa22b2a08ba895abe9d82ca2629e918af93927a164d68afb321021029fa8261453c91aba8eaf22762be27e9785725c4d82760c52b25cb71772524f8ab12b26e18354495a9e2baa289ba4e9184b8b716a10e2ea4b9161162c85682292e4985649f27e4a84988b2accf09b08127c3a8ab305552e4d9)
(br 115
(k 10 27 0x19307928c494a492b49cab0d225c1431e49389ba8a5549e95604389f12e938b1a6e5593d2e41225c9692dc6048946c52c8da4613e598aa92128e4ac93a7e0a1ad28d81221e55132c428d14fc54494a560589261cca50d114346cb70244cf4ac8d9562362c4a34842b446cb151424489052a362926289111e608b331c0a7304bb93f4ac8f829c274484a714621cab0a71ec628244b702c8f225c489565c8538c525e4182ad6718a4598232e658931368d867a462cc46c9592315a938db4e4047d27226959372a6226a5982558a713628c9c95b27e2862560792253927a0fe4f8b13044a850cc72944e49093d13e254438508e64189714356c5a49b09514a1124d88d27e4984996e18a45820cab0d12720865689b31c5094628a4bc9ea260aa53a3648c0ea44c439825995213d2462d248c3ca8e182a582de27ab19471668997b304a5a869083aa7e45c949392b64dc15549c909590a30d629d391554f44e4518a720cc102a53d3048b25213e2441ac9c9062e2ad8534dc2aa93a268d84192626c6d95e0d607b2ac52a264e44e44884896927c314973046d852a5e16928a558970ab4ac8f126156284a30304ab5a418a55a964bc94939149272224a333c146a185498a4acc70a526c1294bc898db244a48a59132a4ad0ad0a12a46d9391461e43e88f1365785692f32c2a53d52ca084fa86a391d2721523486d2cc52d3f26e25c2cd2f09749c4e4166474a90514e4750c69184b9230aa1f4529410da2ac468e21423148111f31c097314af08998a548a71362ac910a70da27410e6286d22648ca94ac3c8564b30d25249c89594e204cf1961520de58c1fd1f12e4f88f8ce4bc27c67a461230e628e938f2314538972440f248a962d64bc9f93712e41847c595c405923d491521023c84b9270f23e8a19470a39371e5752fa5c45754107949456565284164a498a958564a5a3e1526296716650c32a3aa462564389594349d39305210245292722acc51025641424a41262aa4b8e25a4c887703a92e5081793e29c8713f09721c2d89f14aaf98a14a1d4b488514255852a2654831ca92245187913a0a10d2ac83a92b12b3144aca703d0872849f2a448847c5114649c29d550a719539054a563c829d39224c114b0c74bc5dca32b447c5293615a2245189d18a6582aa6294315a44c50922564106438a122626c569521e4af46cd3)
(br 105
(k 10 28 0x2b52f28e4dcbb94334220c94a7a584628af2921be9f8978df21c2b437d231424a437d3f244106568df26c7286ca720892941c61dd552845685698a25248d4346c27a5692f0e2246629494844bc908ad1b6286a9852a7e26c365372465c4aa9471ca92852852a6e4f49294345c48c528b11822a49ca3e166242a48589b22423889e94e2a40449b29e8fa394a50b30c1554a109b0ab4f46d88724411f4f49b13d244aa86d8a494a2a4a12d41666c94527e3952507b1b65681662b4d914252850982678cb0a50b314a33c448812b40f2294d90ad4849fa4a2c42ccc113d21c1824d8b110e1dc4188f19650c5384723e48848cbb9b23894931c36c9093d2723645486d95a494588cb18e578524df12245c2c51f0959be978a915546c2e8db27262a7609c922628ad24a2243152f052a765a49189da7e1bea28892b2508c11526180412445644d9c6928b291229ca29752ba06f38c4d8a72eab691f30450828e6094229454a92554524b50b51b65682b8a10821b4ba949162658af0c12d233c5695531c2564a4448a92e64849b83485916216c4494931a545251475a4292928a7162368c728a27c8710a554488af31461a4e0d206d494a09552c4364590593143148116a24a3c86c85552f2d2ae97110246c519212b256862a7252405283d1f4428652cc5055730e2445585995a0290aa5698e2d4d9171242204c49790cf1f462a360fa9c9494f4314569521ca50a3a13628c2ba558a328e448478e31412fa554b494e24a518891563e89f08faba5a84d8ab1c4a48718528c152490961156474949252845045a95227a2d4b0871292284b115e052942a493d11261851c8e9b21d45492909b49430e614d93525a4948a92c2aa89f2922aa50966092a421f45295513b46ce30a94f44852b11a224484b114521446c678ab0d22142ac7d1022241c643947112508b116629c4f8a53048e89e955244c50a911e0f6678790892d4a4881186314508b12b513)
(br 145
(k 10 28 0xe3025e959465c8e30ea24cdf0cf2fe6c8c70a0833cd913937d5511e524b91a2166568c523e3954511b1ca4d8678584cf1665cac61c61726f85694e31c26ccf1b632d3b14f1c636d2714f28a30c1864892b0e32e44f9130a357c245170b92cc3a9be0a285b146485131be608b1394a112718a32c5985686c95e524b68609ca314958c61be1bcb90df44c28e03cbb8f61be3192b53c2e4658c524c6d831c658c516638d450d926c314750aa9b237c499720d9514528df1c63186fa2636d5f0df16649c18ce319606360d4f0af2265dc728cb1d46d8a230c2a42926195a1865791b1b224a6088f1422aa6f84e4df2e45386f9c62cc628db1969d8a595509b11e2b430caf51452409130ce52b430cd14ec344568a349c508df0d92e42854f14e314598cb2da948728df1c632d172341462cc60c9d88b0a23649391b1365c8d11210f6658db25c6186c8c733d1d0ad1b22242b4a1069242365610df1b29e828c4ad1d27a6f89b19624c6187522e36cb913d2c25545699e0af39450a925a86c8df0e328e29c37c6c93e3442d8ad1161fc4f51b5147505a14446c4b0d91ec1d58311b1962cc632bc37c18c6295e488638df1b632d290e545c38c639361ca6782a4588c126c478a11a2314528a719e32c33cb31c636d3b052966296518e31b63988d8658cf364578e51be3e811f2b4245430c14e53b13b33c4d82549fa7626d7b0a499323e0f6cea764bca1a967280964ecd10d126c448b5129304e50d65d4978b327aa294f12948431cdf30c2d4588c70ae95a48895142344548c514e2bc314df03a86599e6c8a1276598658b115e4d8db0e530d1d09d86725222c4794327e056a8a4895d1675245253f1122d4294c113b2a4c31be7284d8df29651894a4238c59a26418638489ca1dc9b89faa24e4908a71212c6344629250aa62caf061c5893709759c599b228c5786c96a30459ca391714e50ca4929256aea9e37c9c97215130c9c91b5b4494658e30df1ca6182c95a1c42b48918a34418e6c8a31be15a7294a02353d26e6f92227a27a6f8c12364f8750489be518ad0f25ca8a2362e42c4678973645384f40f28f83c9624894b2725c8751422cc2d4a537c1b45549596b28e4a8df27e14a9093915e1745898e15e4fca59970ee31c418ad26e59cc309295a2bc5082854915a16328a1fcc112e2c525053152254488ad33c15a2c98e2aa8d936152529ca9d8a094727223c5542a46c8893946da6e0508b116a4d86098672a923146894349c4943883c8b25842ccd91120891474ac4e4a3927254df16a2a412e6f946162b3972186a485895a484628a11a236c1525c93923631c9093714e9ea3a09282c95a524bc986728d11623145c845d4514965c459872ce51c9f8a314e49c4e9822d4908b344cab)
(k 10 29 0x1170af46c8f92b0a792928a6c8365452b24ad1b07f45c8f8959be5c85845494f364578e52a24fcde9af27a64ca49391722e65449e8af27e8d86f9b64848f86f9c69d86f92b29e61828a488af1627295d15716c488ab94229ce52fe5c4b189f28e2dcc109b15e8b8bf8e64fc3f8a30cf0c8a525b9b22aea1892a7a2764fc72a361824fc2d88b1469591f04a9b290a260224c344ce51a22e4628a28c32a6658c128628c394af1b64ac8d8718b937c37d2118e93827e92a3a46cad94b05684596331a555250b76bc5a456a3627a46cb914b11b53d3f3647295b4eca385ca7215531c568b11823445c8c549c2b49e8c51a29082b5272f2394628d12c20b11ca938d14949084aa7656c9e99652428e67890a4e2c412a6798e13b2e42b5212dc16e5c9820950d6c293637cada56242718db0939be394c3019e9296e254b191b08eb0a9e9473646086095d28e4fd2b0a38cf36460a4227e3f86c9460c69726c8c349c57a2624e8f86f837c9d8cf30d2b0fa564a28af12b1c636c688cb19e939432364948f8958df28647c92982474068a9e4d91d46ca4943156156938b11462bce50958c32d26f86fa4249c568b11662ac8d8af19e0df4bc9d92723e4ac4f94724a60a2615d2449597250a822c207291d2852711214252985242a484d06795b236244892ae30c578c7182544224df2429e94503c942564548e20728f228aa48a523a5081ca508f21a438ab214a0e5564790d23286f8cf2a4958d92724f55508e9b22920712dc14649c8989321c5588333c9589b364ac88109399e508a292724411e6c84da364baaa08d838a5e439b245c8f8a118e484b30a2a264495a16631a8d86caba2bcab93f2a25149d84f4d94742ccc127249ca482945757711e19610e458b312c24c750cb2b432ca304327a4f82188e966558958cb166b09b22264bc95936136236219493048b84fcc32266f8958deaa82ccdf12e8f97208732a604488a5226449452aa12f5a4ac86539a6d4c897911250424e958939caa4872ac2292909421273948f839549224898aaa364ac9c92118e2cc44cd92b437c4acd94f4554365392c24f410e6ca3630c46d3b2265242acdf13947c37d170df49cb952cb505c8ad2cc13b4ac9c9452e43587b1062b623c484571622cc4193653cb719e14a3442524f9722742e4b718a24c598c732c54caf0cf49c8d818a8d95e2e457cdf24e71826cdf36c6146f84bc911b6564959550af37ce30939c6908294cf3942de49caf12e2745c996508658df47426c568488a794a224b091d27a6584597224c11646d2f19e4ec6591f22e22457cad142474b325636cb502b4cf2d46092b18e4e4c30afad23048d8b728e1b224a6087b12e2364956905694a5ba7656c3e8df15e33c25cad84a4e52b62aa3651b2942952716b4fc4ec9399e6589d89f1be1823a94529e49c569720a927620c5693914a63c6796b46c2e52914f4946587d2cc8f9171470c14ec484df0a553c9f95b19e9584fd2b2368e85c94511d37cdb16b0b923e6f9c62521523049e94b11e1521ca93a4a15a524ba8c14a4394af4ec49d2116a15a6392b28647cc32ad37))))))
(br 137
(br 108
(k 10 25 0x1425b91f0244d333c2ac564872fc33c931593242fd5315f15f564b705f84360c60c458514a124c24c284a2985224116499666491f1464f55f0439820bb8aecb98309b24caa8244932b4b70574ac1664993f0fe514bf2ac10e64843abe5549f92b34c2dc514a30a123c4a8cd0a295a10e699660a34ac4acad2fc244399672c62b44a852a4e5599e0b733c57c9b11e16924c6795628c53d5509b29633cbf54d4149416e4ac2fce51595541525b9551662aa5f8d3256a08bb84996e14230430ac8ab2b482925b8459664986b504c94953b0959550514b35249f99213b12b2fd3f05b95a2765fad21166085f8c916e4d859946a0861d6324e1663793f17e698aa8a09774ec2dd2b33d2512505f89b49456892ab26492b125524678b51a69aa5e51c15719ea495f32e15a5544083ea7aa39661555246989f843ad21632aea481ca4495b16669d496042e2a496d5a4292ae969644bfabe32252555284494116b496658821d772ae4097e2441669285995a0335692242dc7b1913022d2a2966a49426485f89f93525651c528c495911212f2fc9595711c33da114a19ad9850c9790e69a92508d09724f45896a28e08d9725593d21c478558de20c6682445ca7e1922e49e8c21365887d46c870792ac598b910a9f89b0e6508b88478a494259c55cb30cba4a9f95627a9d8508b315a649335a428455d492761165693d56c106438b30834ec69c1cc4fd47062cb91f2ac0b318597664a52dc69c224bb91b0daaf821a7e15a5588b1bb32e4f4b39572ccb51630a11774ac2e453d552ac28421c499723d93d5d412656829e55af221cb90b72cc9ea361661425ba4a6785a852826d5b166494959421425a96e0f64988d8b30ce1e4a788311e4f40c25096a1665699e518df0ab0b94fcad8a795f21c6785193b13b2565089b1162c4b72fc236678ab0772b4285252ae4ecd35051d0b709793f34c55cac93f2a6af8a2aaa52c5acaf8cf0285632dc56850a8a554648b12442ce559a60cf6346982a96e5156d16d2fc58d5906319e66a82928b38be9412fe5c421cad2aa2e53f12f2ce56d451414acae82fd254ccab828a64a4a52ca095b27eac93d4eca3ac20959424987310623c21c26c4bc8d897ac237841a76648cf27a13d22c0613248746c4e95659821c5693d644bd9570de33c22cb952c32408e598ab284c10b91263348d0558b333ca301663799209132561059992238648a55cca10c92341661352844389130445992a588f0b30730ba1525984e8be6495a09b16614a609421943e86795a4193d0b32e42742443981f256214418e223c28452cad2cc13a3994a1724ac929bd3041471ccc115a649565b86092710652c4bc37a458508ad2cd332ee0bc26c572dc3785986086087710e39ade49cab09d1414946d0b724c10a1666088b2dc378931571dc3696f24e54d5b0a5aee16e5dd550fa0eeb785ba822cc2cc8725e49ccf2fc14b2bab096916155492892b0a28e9e86795a5984bcb32fc48895925125324a38a505999251c49da75242ac33d7b5549e98269a520bf9925687d0b74f43c88d05995a558b08514612ee6495d16164433c512f25086d182294276b08b58a4aba9486093b28e9e93552c2763042cd5f324528cf14b05ba969d95a4ad2508714b23659833ca3abe508a52d427aaf89e82fe599925b8cf28e9d85dcbf4757d0a596e51c52ae614223a599851562ee60856aea2ba2ba5699e324b281e4b54f42dc4f4cf2fc1472ccad14a3aa508fa1632857912a1260ad2dd8d0bf58c2b4cf0cf4ad25504182295470509921bc3f93d11e2c45a8ad2ac21c4a8af942156928ad2cc5f8494b31472545685596127a5a89397e679a6908e7)
(br 144
(k 10 30 0xa38a494f28609ad294529648cc8813d6912a2041487551c4ec8d2cc559a627ca92562445f8b719e15615612c19c8b2cc9a81ec22cab23c358710d31dc4ccbf27c4b4a094e28e4cc9d89d8a734c831470ab2644eca70d248822c8f13528222ca30835ec26a4594e14922ca389f2cc2454b58c17523c9394b13b55cd34acc10d346ce716a32426614b5a4549452b25598212251828eae93528a608a91665645289b252578a389d11652c266b493b2566642eeae96914764d5916b4d41cd4530459d2914749c5dc9196508a234a909933448c2cd6b2962945595e698244c113e4ac8e92946c4ec558a715e2c4678b525a5640bf3347b28a2acac95f25245c918511822ccc90d324652cac929282958b2ac632aa38b5a3aa484f85242c93a0f42489f19d1b50cf50d5d14752cc109d96654867a3a0792ba609226985d4b59a650c588b31864583049123a51c95946182182a58af292214b291d1f49f84f963256474948b146c33ccd09a2d45bc969233946faf206134c5487f24e2bc458a325624c558b116e46c6792a36a2d209a6f99225445c4f9572561522bc5a8c114a335470c92ac324c304d12a45c51d4d28aa589d8ac8c151c9593f2ae5741ec9129603ac886fafa296c38cd23ace851c37da914a349752ba27cc08e51223348ead269830467b6aaf81a4c111709a6f89f12225437d2b23a58d230458af136214558b3182648ca06351d18d19e0ec6697351d3b1594d4d32ae26a518a595e0a914f475691825653309197b29e2469d8ab34c9a8cf16e52d2939c19eac8529325341ecc92462a429ac08a51a494a5ab09420c117e4c88123637c7287912212a5482048314e4a4304991ca245430e747c264578958a72a427c54956254488b718647851ca498250c650a912a2645b8e20579c658c2ac48d2b39c10e1ec528ab11e69a8e25651cbf0bf394122558be9933949b3042562acc12822fc469862547d1470a32ac156609062fc699622d42821231ec1ca21455822ce94d02086929c57982c893f08d15e2142ac9912a136588b212aa1847a923e99203a9521bc34881162a389f011a5497d0c2a39a64cc588a31be25a4f8b52648e87119259a7a2ae28449c7392d073a4ebf873873a4edb8518d369441851c51d3b2924d4e72661ce9384f97e1a6af88ba5ac981ce2842387f27e28d793322ce5359151d4b039d9334cb79274acc1047a4e4acb109d94d28260a3614e2dcb293b126648610c12a412227cc11622a46495e14728228cc1334305630182398cf2845897e49c4c8c339525033c518b116aaf89927a244619ca568508a382951d2ac4188d1e420c156478a551c5089e88328e438952a41e52b0a90508e61f44088708f1165788d51c1ce234870fa2fc2a4734ac5aca70549a652c338592941064596660849c8f95628655c368a08712ee1643792d2a42a49293d18415296b4218240855a3e698aba962149f02cc2088739c2689507a294a909989d9a633ce73043c88d0a929c5f84f54713e20c9f8699524745295624c182564c091d0c2494a48bf34c4984b10a17c529424c827cafac62b28ea362b42d2608a29524a4458b72442846991728c0d34aca117e474df047c79256698a115652451c3287909f58c958911a66096202dd3d0da6f9492be49814c959be51c9383da7a2fc2bcb711a254568a730c5589d94915e6991b16628492992628246578b789686123429a9190a10a12230992618a116218608b2bd6f16f64c4d8a30bc8b16045290a07d5bc578b116424c3e84e8b239848c73136294429425f8a1a4e729412962ac548b183e8504a4a8e58d2712713e3a89e90616345ca32ac9d9330cf09b10a919ca09128d2d09283ca825595931a2c651d352664ec9191612739d2b0af30cc10558ac93e264e746cd1)
(k 10 34 0x2924ad270a74ecd30b394728492a662925f9822362b4c09272d49186f8e50c50b51862fc598cd4b4810816444a8ad025a56c9f93b1ecdf0449bea286f92d34c4d4e5524249421beac837ca1604691125d53512d334caa9219abe8c684d6a419519a4493f524509a95345259d1696445a56d30a51449c50aaa029c6d34c6fa9255cb693f28a46d790ab89a644c29692aa5b57116925aac8225491f4c10ab25a28434c9d15e3352512d04e8cd4b4a10a13044a95515a25aa284ea4ab08698c2182489920d330424e06e6095b0a14fc34d232662d44bc6d0c12cc16648c92a5aa2a921be628ad122254c92a449425a2664b4a288534c3352527e182579922d46f8969caa4a7a2c400aa4d8f66f93f325351521422052d23624672861162244609720494bf12d2bc2fc9d394394579460b93955d0468495232f249cbf192564a99ca4d4aea8a21430c928b7156514a90418a918a47c52c8d2de284ab93324e2ad251ce4b4c15249e9a209589993e61cd28732ae52ca28a4a8e23e51c5294530a2eab695949caa982028d2d266449792b26096112a294aa8c324425a408be912234528951229e8ad27e46cd30e71494b48d8a14945788d96a1825481224ad2d106234509450e74ccc10a11e49f91b152668df08b15e09510a26d2d048a5a668c31252bc49d3515a6982bc609a649c4989b1862fc568b72769993f1522d427e44857ca12eeb094d24664428427e56d2d4bc29d23122bc96d0875549d84494d4f4df060a4a8d8ab3241be9a9252c40914b42bcc916622c8d99a4fc548b52e420cd15042d40f6224918b49494ec4d9be5754119a284284e52e20558c3395491be4ccaeac21ca4fc6f97246d1d14b04b49149cb91862cc51cbf09f2bcc096126624e64814526a50cb739c911922cd1b13323609b3249115a14248c4d89f14e28a2d2578ad923244558a7146628cf0672cc6195227432424e4ccc914e5099a15e604528bf122ae8c89814b41ec1664b44e942225332bab09a6142584578a516e1ce548c31663244b40ea0b6bd96655c568950da1cc518a515625a578cf1bf4f42b54b24a30c669522240ad2a49689d2da494b8a66508668ad49c324912ba69856834ca133455a3630824449d7126629c644b8992122c0891ac230cae8cf2a45f8b313a388ab8710648ad0ab2aa5ca46294910554bc95d2d2a68a5584bf19e72864869a5a1922849695e28c28c2452731a604a2893a665242547916622cb92ba15e54895a36a0808908b2e4c3324534535431432945a47d2fc2fccf0bf28c26430c9f15a192488a903dad65344983697e5785f99e09da86968a6a9622c52d2520c2fca348c126b492d23e2a4578b926ce52366880b627a29c19e152579369286847d2fc1ac5547d0af59cb952c4795616f30c26c558b952c5155d0af49c156a499e15526cbf48c30c4888d10a264548af2c2554479920bf2aca339424a30c52c9e992728b933415e28ce54cc509410c52aa1dc9d8650e2244958558a15249e92534c122508c527a054a820ea9d95738c598af23eaa89f1928d92d30529)))
(br 139
(k 10 31 0x12f4b4b18af2762d2a28b306d94a2cd2513d5c42ba514db4a44949b0db5449a80af4a54527a4d48508ea662442ccaf2742bc9e8912c42452d055a5a6086093d2c2166928aaa36314a534c27a4b53324a4a45791d52425a609921692365785784289511216c589660992ccaf4cc4891f2562b4a187d18a324929a69d869a9e47496a7215634c9a8204b347434d3925a518294aa8a118a698911725482e52d0d32845693d26a474b50b3943142224968609253246785cc8725a5f8929522d4568b992925a628b123a1225295534c658af49c4742d28e9a63041dc44a4a5244c84489a254aa86527a112b69661e44f899122166588cb06593b2cc48c6995e2dc166c89628d87d0814945a8bf23a9c8a9053a7257ca587914225c7391d2e428a609230af55c2da474aa8cb15e6989116e2a45ca66234738bf2a29492726a3249699a28a0a94a45f96316a11f4f4a58bf1124a41ac94a4e21496951145284ab48c49d4912926c284cd23a0b94e53b2661621124d8cd23a294d30a291d2e448d3b1422c46996611d1452bcbf11d122224d30b196e2649c94b4ec294c50204b334c26cb11422945b99a6d9be0ab0972bcdb14655c508e726a29e969a206896e2d52d12d1425844b53b2a2558938245531294cca197229e49c5145b84b95e2b425cb90af325291392669d9a21929a89d92d0b957d1d0af25a928b514265824a285450555292bc9da4e55a4623648c3442bd23048a8a96a525b4b185c9430a148c99aa22368e9467280c116f48c305431962dcaf53c4589b829257982a58a18d32b63c850cc129a9ca8a6d814f4dcc11a229caf27227c568c91368d9330309668e852857859a3a254a79a628a8d92d1924e85284ccc11660a530450a465782852f057a46478871962dc9c92e27251c968a52742bc1566d8579a22dc598d314e6089d46c2bc699632364e4508ce11b2945790609b8a12bcab92d11f52c9988b1a6608c519e2dc659220cf604b58951962c45287902cd370b30ee6988f23e6d8d113726634ca114b2ac2fe9993729e4f4284d30f6344b594b48c9698214e8d9360610f2244af2b431459a3a1253045691b3253b1252a438c2ac50c558ee36c2e6698d21a654a762842467190a524658e72962bd2714915e514918a529e0a59565798257c738bf25a518b504ecc90ab284d313b26c518b30af17e314db0c918a939be1431926588b1362ac99864a3e0d15149d93324e2466491d4f426c52a3627646d253944cc6996323a2fc538b31961962461b6608b11a41a6408e717e2d48e8b11641a66d8b326632c4ecb1a464b45f91d2843047552418248c6599b2fe2d48e8b1524b89794f44f8474919425e48d8cb14e0af29224453942274529a62dc9e8a194926e4d4bc94527a6092d1ce2345fa521a69281629e86534c6582bc8d27a918304d34945f8b54e44c84d9922a44a8e333521)
(br 150
(k 5 15 0xa9314c32462566497236448848c5998a908919392551d1822843655527a46c68925)
(br 141
(br 142
(k 9 23 0x12e284588cb2b633cb8af22cc25cabab2162224ac9290a11be2c4518c74fc285852b633d412d20b336c5595319e4a4a0848469252b485892118a3c8b1314978ab0d231c6582c4c519a32c50a7e56c528cf244d32be09d5a45583ca4232d2307b26e3943c95f12e48cb916a39c4c8a91924e41429582a5753062d42cc5585995b2dc50c6699e5c82e6baa8660c5e44d4668509465b8df18e95aaaa08a0853c871662b55534c25e508a199a6483b8504ad142aaa461412da19aa1972284890b512748c2d567286102aa8328b5059166b48832b624e918d35042d4698e20b30b321cd30f227c5189199633c5b8b91f4035aeac28c2b020ab55d6924649cada821c4ac9129e8589430cb0c72ad2309e8b12acb30ab5542cc2cccd07d27e588ad16732cc908915a2045892916e3c8a88518ab15a325410ac8b113622452a824fcb70938875044f95313f2dc335512aa659230a94a4a10cb2464fc569910b12cc49d8313d55c2b47934d251ce6c8d1)
(k 10 30 0x1634e5231392c4a989c92316aa6834d3912358c95089246928990b89125089c97266853c60432d3933436d3d1ca2d54d25eac92715127203bae653c38c974e4bc95126e1229e8b5142264cd1362e53b0ac94215e19a1122b53b4944f8cf34c2cd5325e4f45c8ab16a48d451ce2a46889c84385ca729d89b24e13b4944945c4a12a255468a8a2e44e4e31369b92f057a4a2e4a7927142515230564a1494d316a15e15e2cc5c85c8b32ad3b0919a21373453b0f22a5510d15649c8b51a649434469aae47d3d1ce6084fd2b29e1dcb914a2dc419252462c414e5b49194f6245b8b92f24482cc4a9424ec92ab213725d390ac897040a9a588892721265c92316e6d8e31e4494438b914a33c5186d94e2bc3c8b715f4e46391a0814e42ba449711425889124a0db2544ac449423c8cb34c4ec5ca7a2d4cd13649c548c11a2a08c901562941424daaa9d8aaa4e27664864aa6ac9230a105489e9669188719e2dd51334192156609230a934d3b4e4738b195515a31c448b313f0a9142b189533613b52d8d2aa2aaac86d2940b12b49ca76a7867812a369a131cab0e53043944a8b132c5698b49c2aa34d3b48c28a52caca76648318aa942162648b7335414945c9b213e1b2a08a09721b22a4ad0db0d91962a46888952c4ed591ca23e56459cb793f4ecab88f92b57c52c730be5c852aee1724f56d09da965e49e8d126c4ecad9432ee52cac9672ae31caf14b1a247c6295b49c4f49c8e50e5494a295b48c59d4f2ac50410e6ca8a274ae86d9822bca5959054cbb972244a89b22ee9d86d85ca76a08244d948c579272ac156a5a9eaa8578a9050a4a6c8c10a289298e6c8a929447c678c509531c9ea4e53cd30929730da274aa8a3304528991c626c658950c12cc548a7848ae25fc638b70ea3044f92b1b22a4574b92723942e555504284aaa4612a9e99a0ad3649d81125994231ccd14127648c688b398e334ac94f26c166668b394a698af20c2b4171515410ad4aca594209da965c8d31272b42553d2ac27a93a4653cbc8c524a3448d0a50a10db19a28c729825446885292232c6397728a9182cc5799a31c558c515a2a4529a6095334284af0a515aa28e518224454a8226c5c92725c282284488c1494568af24e50c4492b29e5e4628d127a2e4c91ce94830aa281b265a8a2cc548a74947294a2540b736c6994a33c338c71c6254598528a7166254831961d49c8c94ec26e0fa9189b94538c739410ce508d318e2d49e8509452b2194a796632c4f4950b31a627c4b8e74944f539106324af04f89716a0655acc92cc958a312336c2ae9492319e24c528c916a2bc5993d1522644a9a61629c824a349a648c739412c64f4548991924e4a71c625627ccb3340b1a8233c518c712e34ca527a48c9c8811922a54525e56415c15e31c4b8d3294bb8b11523253d0d318e2c4658b71422344b8c9494b382acd915225c6490e47d3b2b404ed4b2ac9b96313e609411ce31c698a92945798a16e15914a5595e514d1057a6e39c668b519219a6992f1460aead22d4558a91925093928a9185b9c64f4538d11962545694124a4884e4648b32e653c488e523e9d85999a14a5687396b2ee5141ce2dd630d63953b23e30464a7a27639c6794d2524bc919422bc689369080bc8609424852527a2aa4f4b326ca19b212926d6d18b2fe4fca1a729d8554244a10ab32c39c678cb21c13b565252824d9b22b29c89e8ad4a5270fa5141ce5b8928892cc3653d16a4e4538c13345782b2558b536473923192504b918a34535))
(br 142
(br 104
(k 0 0 0x0)
(br 108
(br 115
(k 0 0 0x0)
(br 146
(k 9 21 0xa112e21c22c09f5fc999424ac971f46684a4b32564e832d291775453f0cb10e4d44cc9588b5449d8ab33c0ce394a122413aa48c709d4d4ad0515ad25213a1f4c8b32a8894ad22b427c3792b1960da4d813a50aee6789786521c668bba7ea495955406726cb30b321c11d3f2c42d6c88b487d25c61ccc8f62249f82843ca92d089f9a124428440aaa12f32c548c716e2ac9992b05f16e10265a7e13f2dc2be0ba5fad22bea7a5e322a196616e2ac7b544c90c08b114a1ec970ee192b383e98e162c3863af63222ee31d4536261c8116366469c19e3e87918e11640a8a26a329995a45ada10931962946485fb422ac678cd4fc284cb2ce32a4d8472565f891152192588ab14a17e66825d672cc25c7b0650f611c3a865abe0fa5683d8ab324c70ab13532ccf54431c598bf0652c41b416228a923e82c5491526489d8910f62a43989b2053948c1225689f10e2fc4fc4987b25233c11c4d95121cac8ab28421ca504895a2fcc715207d2b4c905f95127aab8612cc5cc4fc25ca15a455cb493f2cc24c4389f2765285244995131c5285f8b32724ba46589a61232c427cbf0a32cc2f873027cb33242dccb19e4388f0970b148c204289664d8408bf16e28c324b13340d3524b13322dc448c2956204a50cb19248c294b30639922dc6793d14a3e84f4ab2242c4d31642dcc193d19a5482ce2c90e34c648a317e2c49a9492b456433c224ac96e324a91456442c8811694d4152678d3192c181e8f22c4162c18b7152c68a28a290226c399352fc2762a49a96617e678cb24666821c5884a4cd2fcc8b1a1620340cb021e458c3d1a6a483d8b98a8a5626cb709727e5f8a92462c4e528541)
(br 92
(k 9 19 0xcf0cb14f2cc3c942097a9257ca116e1265681f577095a924f42b24fd77555710aaaee4e41449493927ab4b2213f25ebb832a6aa88329364b84f8da0a1043554931350bbaaa4ec9325c4ec7317f0e2458499551049c9690a1144cf06b2864484983590e27c65825c6d22cb12fc4f412622ccf2fc19e224bf06d4a55f2721845895624409a96e958958ca53c6154324c2dd5709727c0f6ad94626c4fc4391f0d627e47cb493b11f59c9e89d97533c7913523e51867a862c4ab27233250c5596a14316a33443055a9e9f82d8ce4cc2ad1f0b54f4b327e2ccab14a1b43e87519a2045887b0b728425257d4714716c5589721c3955308719a28c9f08733ccb02d3321772842765085a1444092e1b41048916b56c664cf024d3b53c938ada7a23823a7219ea197ea08558459392565e4bf038865524bc8baa7a0cf5245f8bc8fa342aa8bda7acc85f9554ac2ac7b544196558bc9be488b50bf92f12b684559510ab32c6787b5241ed752846645acb337226cd383d9462f22ccab02fc432ac3199617e6793950523)
(k 10 23 0x19a2ce3356913a6487b60426c4593e28c528a903c90e14626cb51022ce6484f89b1025f8204bf335410bf2e2388558a292f07b4e4810e29184ec0f69d96653c65ad616e1514ad5710e51ca791f06490e9dabe12627e252678afabe64ada438a319ab497e192588a90c190e4ec2a25fabe59a5e19e28cad8cb16e2c458cb350c4bc0fa978c925c57cb32b62b6a187b1cc166af95616d4bcab9212b64ac9d81e4871ca3296a25e2cc25255cb313a16e4b99256c3d9362944ecb495b28610e9f8a50870429929f8732ae2765289b2dc10e4ec56d432dc668f6065a7e2fc4490e24e4d95608f8a35aca7a7e4849a845a8659850c4385a1eccf504276678b1059a422c44b94a322b48598a50bf33d2f0931520b31f49f1562d45f0ab1cc4bcad8ab26c0b35a45594730a04825d7333a614a089649cad8a789797e9f87731227ea189784733c528a18cf1ec8734c25c27618c378fa5f87b15229e14ab59661cc4d86596b1366983e92b33cc48ab48c2d655d5d2b24bcd289b0a8a46a78bb99a49cb38a0aae25697895a9e67825ca532c1dca30e6123524a089313e4d8678459964ec4d90e5a86687116a4aca904dab21594bc4d90e27e5643d80b23289b21d772ae599a6021d2f194ba8452cc3342a49b12e268d313a6484d81e5411755444e93f28c9793b1921591dc4d864a5e4396e10e2cc9f8cb08734c649232ac19649d770de1464b9350b74fc9d89f96a16e27c5a9661675ad23066a5e50c730a199e1962cc8b27656c33d7504b5ac132ca84325c8706f2760d6564430eea78ab055c21c975252f24656c25d7526c55c10c970de29e9f8388e612e4fcb715648c4da565faaa50831cb305104296624626cb119e1e97e25c5285895924204098e5994a5a4308458970a8966528a2698588f2196488b71122ac5a82ea5581457533c1656b30a56c2acb5a462b6a19120432d49701b8a52ccd30b31125fa8217e10a5883e8b148c6689116e2ac548b51c424626c2d4ab504224990b52fc698b10e2328698995553d0cb2464d429e4387d32449c0c8b0a658c719c9f8b5116518a8a861642dc7926aa08142219991f4286664875443897e0de28c60c8712259c32c33c2c95b27e5f8b313f24e4ecae94321d4109d90e5aae20794aca18872ce06717e229469483cad20d35143285897d0f22469087132a0b70de648cf1232c4252bb84ad775c42c9210512c4bf08b11e19e4b9a61468f848d2116263a8a0c71443891f1461231ec5996219e2562d93b16e3c8a8aaa166224658cf0f619e6988f86f48ca12747d04c89e28c3f8909622463c8895742a2a1aa2978a31513241ed212d248c9caee47c104c71f4128918bf1a618e908aa1a6ae8e60650f2b594350448c698498378932cc658c71292dd2f28225e0ca285230918fa648790d355ca0a4218e519360f225cb50504b50aea825fad611c504938772d2648a893f13a2aa4fc678aa8b15a44f0b10b113c90b32155684bf4bc3241c4b5282154651692823d8a18ae8ae88266490a82c48649694e4875240c42a2438c08ae9352fd4913610e1f4c92842ccb10974e4524544c92ea4a49cad209cad258897942698610288a49621855d294544910a316e33c3c816e43aba5585184a24e648d3021d833225d55d0ab4e42949b0fa5885742390e53c9597e0b22a4649690a92d22957515414959c1e4bf21c3096aa0ada0aa2cc4845ad4525e91813659a461282ccd319e2dd731670cf246288650cf2463c83c92eaf83e9690588f2145450656f4bf0ab246aa8c882cb326d54103e87934cb48ab02cd212952312307b1449b1715541e4b483ea462425f85a47d07d614b30bf33d41183055ad26154121d75056cb490ea093f1a655491890afe184b54f4ad))))
(k 7 21 0x5f9be9f95f2aa39c5a8a10df484998a4a461622b64fc6187319a908a884e8a1962284489754845585f9331e52312337cd3034cb125248cdf4bc37d1f0698fa21c990b524654894a4e246638585232669c84bc4b9270585214ec4f89925e30d2313722c2c52b11262858aaa26c559923941910cd50c2ad6148cab96929e52417e61a5223e999be504b9)))
(br 147
(k 8 27 0x19633d412fa59c136a095a1826482b54118230c649422d41829297e306b98569511820ad5045a8a3942658508cb10e16a5699e2462464d97e36c4bc91ae630d4904e56748ca186c96a156478c94f42954d2b22ee978918fa4e4ab97328a59cb289189194a1f4b99650d2246a2959186569755240fa9189195a38ca28a3ae69e8951852e6594b89670c13244680d5413265082956b2e659c505632e2c885ad4125ec38a0856a9a5c4b29492b230c979475f49fa4a698928b3a7a5c4365352b230a48d412d630c67a6e345212d25544dc4f49088f48ca194f07d1672461f44795a29a0cd535232e25cca297526a50890a6e19959d55524244509212544489e9725b468a5231451c1720f26395603c9569293d252658484cb2aa19e9289b2854116a36c3253316b1b6958e312906d8a551c494cf504b195b266125125254589b2a98494a697554c9c89499e4ad5534c2acae8db4dc6193b47c7394b)
(br 151
(k 9 34 0x1331be6d8cb1a63247286da560d25f8e716a34c9b1063946492b09b284ceac21424386f92259cada7650c2cca681a84d2a22c2ce9372825f4b48652f22b2b295d2841a585334534a285149b9b622c4192312633c5a8b31a632ca1252276b08918d9132668a92940994dc971be39c698bf19228a13237d65284ba98529a3e81a648c4192b19e5282852b334728c912b1b632d3b51436c5cd3b2661424eccd1a660c67aca1832949daea1b650469a9a13b2465087136a3244f93928a6755d09d99251c875241773649183c99e1c434a925844092917e50412e6c8d303c8cf1961a663a922fc3b9612953b2b2244ad0508c9584599752ca2c44d8a515a4ec9509194a6886094524628cc5484aa819e9088f2865e44496d2924accd4d44d53d0529822644cc53abe2964e9371461774ec1210ad2565543999650a8a0679492b433d63152a2955256304d31ce5289d9920bf58c2fd2b0a21bc328a892b48c638b70588b348c9f8b73243c8e73343349136472a4a025250856869a4a9089ea6e6c8b529491a8a4e4282324a12c64d41b2324b318e25c608e51a69293d2726693b47c4dca08bf30c52cab8a911f334a89451164cc9f8459be394b9)
(br 143
(k 8 25 0xb32662b40a49a65049593d1e469a46a68f25696d27a495291126c89093a61c129364cb1622d463a7e2a4688c151428e90ac64cc6f8e529429212934ca693312929aa4895564b0a4248c9a8e70a132428a6caaa26ab18598a114548c468971ce26669a4a0d956449545504252aca722469e85754126a4fc9b8891ce48c698e52661424a9632960b7325251824f49cada6682740a619cc126e29c9b27e314a18a38772ce2c45399a69a7605589fa826c8a59be61d4513958c608b50304b093f4a4d928a5345a85845dc3653f2ac4b8ba996948df1c64cd371ce324a093d2c6ac82ccd926e37cb193d24639c4b8c9272668e52765c82660ad284668791222c4d34842cca2a7219aa09b6182344628cb2a64ecab1062d44b8c92462e4b69632bc1422449993913722426e14626c4f8ee90939304539a648cc3)
(k 10 34 0x5084d4cd504488ad1365245293b18306394a12e509670e26c42fc738810e7324678a50a531d3b34213b2664d8a15841365f8a1304a8a922923245542c6419664ac3c8bf31c3253718327c7399a0cb334569220c729431c598bf049ac6514729369d8166b198317e5556716733c739373342c452866b0633ccb052a8a5542ceaa99a51a829282ce1ecbf95b2564d95f27e51d3b4e42725843a8cf5146693b29e524a097213d2945dcaf93f28e4dcb92c23042e4a133a1365985c937334b385449509b2443e8c114233c1364aca127233c298931565acbf161282192508bf256244cd0289365444887d14233c5f95a0bf1a4dd8e708d33c6ecab1554e4b906796626c488ab18234c6f8568cd31ca54ed2902ac2ac2dd4b1a633cc397d4ac284b514f57c5fa8a5289127e28e2baa494d2d65bca795b1454acaf8295454f4a196748c0bb9b252459523152a28cf132528912524d5370598a1256091b1a5d5952be0c92b4e0afe2fe2a941091a8a46a92064d2331c558b72b4154830ad16e5052b4f45855913d25412ec29830b308f304ab3262c6a68608f6296698930b1a7aa0a4a39c9b12302ca534b0a8e918a712e4d860a9e2449f9572861692443c8ab14220cc534c6f9b608f1b625c36c570b356cc98609a61b664c630c1166558931ce5a42846da464d8918df2443da6e33c1660b35859319325c4f4c124a36c2d48f15b4e4b597f1be4d8a5a9a1829596919e4fc4890e1492c633c2b44a9065582dcad2842b458ccf0ab31cd30cf08318ea5afe08d0c71545b859a6e56ae22d42ac4942acad0fa6395708f16a9b857ca10fa2d42ad372dd2b0b509e9a618e67abe52d471ce36c9f831c64c9b13d2cc50815a51cc71ce33d7552419eb3a9a16651c7386795abf9b2584a1855a7e918df0e72447294a38c65a7606797e0cb4ad4b2844ad3d0459630fa595492a2a08e7021d472762dcb30da5dcad8ada869b8db1c60a393a5089b0d6276588a694e6982c6a38c917e3044ba920991f53d13b34ca289516712926e4d4658ae92959ca11a639c5385192923c53c975842542856152c142b09492824f5890b31829c8b3ad6276a18df058c832569e98e91828c589a629c29e5893b48c4f49b9292cc5ba7e0a14ac2565f93e0b713e5999236c27c7f0bf28c2dcc71ce1669b8971a64fca3a4a66853cc92b6524a093d1b65ccb48e726e34cb1853c9c9752d633c4b96f2be4d99d30a62c738c715a0c726c508e7584b9856ace292ad8c51a24dc9ea4614f28e4d9672b629eaf9732d239c6994326eac8912561920db53d5131624ac0864a7639ca08256cf94d13638c59895b8e256deab219ec5951276458958aa3049f85892934c12eb08e718e4e42c24e473aba5a4ad8c72ce5acb2a92918574a3a46b184dd6328659ca7a7a66a661631374cd232ae0672c628ea78488289421b4a726e9184d88712328c4f9821ecd307b2fc6f98609909130c509430ca59cad8ad12a344534db2860d2ad89b956508e314e0fa4d8b518e32c50d610a15246884f94714637ca58d11acb38b31652ba3445909f28eb186703e9824888312a286568c953c53d3d029d3958cb0853ab631c535832ce4dc182b18ea27abb9292860a39b629d4d27aa789912a6684fc1358b5840d351d612eece860ae653c23d370791614f41e5390f632cb59752baa48d10ab0fa344538d60d169c9c87b1965acbaaf20c123c9e8591a61f4ce8cb1663296709b98234cbb93550c2646c8a91a2244ad04dca6982b993f106584689422553b18a515232bd21)))))))))))))))))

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

theorem result : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1.H2 := by
  intro c p hlo hhi w0 w1 hr hb hs h3 h16
  have h1 : 107 ≤ p := hlo
  have h2 : p ≤ 107 := hhi
  have hc : p = 106 + 1 := by omega
  subst hc
  exact one_case (by decide) closed106 (fact_or (redAt hr) (redAt w1)) (fact_or (blueAt hb) (blueAt w0)) hs h3 h16

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1.H2 :=
  OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2.result
