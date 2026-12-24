import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Branching certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H2.R1.H2`: the innermost unequal reflection pair
is p = 104, the pairs inside p are folded, and 2 more cell(s) are fixed.

The lane-parallel unit propagation checker on `Nat` bitmasks (`step`, `advance`, `splitLanes`,
`reject3`) and its soundness proof are adapted from the merged `Green14.W_3_15` certificates by
Michael Siebert, from 218 cells and 15 blue terms to 238 cells and 16 blue terms.
The reflection step (`foldM`) reverses every lane.
-/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2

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
theorem closed103 : ClosedState 104 238 ((Nat.lor (Nat.shiftLeft 1 103) (Nat.shiftLeft 1 117)), (Nat.lor (Nat.shiftLeft 1 134) (Nat.shiftLeft 1 113))) :=
(br 135
(br 94
(br 116
(k 8 19 0xa09210c0a4222c632921e4852a6102242649a208b18c688791372ea3aa8290b2a0a1594b8af2282c2813645a423288d8d124e4dc9793f2f2aa8a098a1f4116988a71622842346292f5042dd552e25655d4f44fc5ac938a928226d21095136314b993d57468a8a23e2ba155485410855245751b27e9e9274440695742e57d0fa5c53d19a564b594129a9c82656514e16e2b24c49914e59c29ca9ab62223e8bdb0ea18539795542fca1a821530548ca2555d0a9ae65b42dcbf0debcaca5053704d8a7276ae8c7a4204350cbf5bc5cc5cc25c9b09b2765b4468a91dc2a43e96d2fd5d0ad93650d4114e49d1f1530909112140dea993a2c5410fa4fd3d15d3451d)
(br 104
(k 8 16 0x5188f93925531324a3051a3e52a3a23aaa851ad602089ba62518c30ea685434d4628648be91f1b69ca7a23e09889cb5e5194e19c9b9650ee5554321411d28d4313947d5711d27228617d1f1b623a4a53d1395ac26c17d1f14eab98209aa8648c9d95f2aa9895b05ecae95b4c4a89555d4c893d4dcbb9570c39214d426d7726e8fa3608704c9869ba6205c906988be4e4909290ee136ad82921469ba6a9897e97863c2645949a8bab38bf16b18616559c5ca86286648519372fd2f0ee18a53a6255d15)
(br 143
(k 9 21 0x52495a464749fa3a306908db162136474a309933426c7d14e14e9a89510a28a6293d4e45c89a8db2922e46293d2624545742541c5392651d2fc18a4fd3927a2728eaae17e4f40b129d3528c1464f49d97e3d89919a2e51b0575772866fd3522a4742ee27e8eaaa3357908ea6ab689d94713a2c4254b528229cc181c4a7282a184395212a4da7a07327c5c429ca196b5cc418f6286a08554831355b4992e428c4fd1d11d4f45889f2851108324624ca189b23a6081392d4a4a529e98711509f9634a4a58aba3650d3d574b589484d89ea5262a821494a408d4a4a4aea2ea589413066281c5572869e8b94d44e4594959892362ca4aa6a2be48d3d3064553113513d2ba46ca2ac65f8b69792922fc9ea4228e4a4328b1a362c65f9372d69d817e9aaee0faa486514313617ebc97228432a4a97912714ea49411352e52b0bf292b685f9352daa289a82d45725c4ed471472862a4b133628e2464b93e1524d45894329c1f438a829ea2209550cc49510a9222ae8539474f4a08254bf10a14308224c54a7e5a8a39461632862a53f1f44fda909ca7acb824d5d26ca09855b41c46481c4992553505faae4d531474cb)
(k 10 25 0x1310351532e69a91514a5f898828ca70a34742f9174e4428771324445552f26eb385f8b225e419431492b64f41a32824a48e9462dd5b24646ca1a6228649c9091514e4d49926e22a264bf0a8a628b93613114ead82ca8655450c8326e1165f92a1354e43285325e1dc50c9b17e1ec50c2c4538ada722fca89291824d935264429112364dc7d13124626e4c4990fa46c4dc8309b50c539112e42a2538b91364bcaa85eca8a2a4a4a29551824d4992862fc9c9111469585ad2f09193628c618b52a6a18a18ee11a5387b0994ac27a5648ba564a44d9824dc22cb922246c5b8bf2845742ca91a925cc5052703ea7e8e83ea2a22abc89ea422be0b29a89aa3a4ecb991517349d550a356c09d28cc313618426c3089557493861a3a4fc2421dc3526430c9c8bb1363e8b550c27a4f89916a4741921e5352a22baa195b276524a322a14328c58c5755126a30d670ee2652f13525e50d3f14314e4d5210b529626490a4e9889395102d55f0fa5545dd411412a4b6a5250c2cea193948c55d9515d39c07d1dc5392a2aaa18a92821922e4508a92860fa4a85094e3a8a18bb8b10e25496a888948ae94e39d2103ea520a7444ab8aa14321575059c53a2255ca1aaa328750a92624a4b51294842c4e724e61a7a25227a90a8a2aa25e57465491ace31ea08c094e49c73a6212a59c504a59271515745a8a75551105caaa15122d3132e29d830c69574bc738739862860976a4b384b9923e8a7444a4a7a1550aa8e2aea7a014d5f3122555768cc7a6294a6a07d07929c14e4aace2d45d4a6a622629c93b0254a7262af8afa724bd2917513625e9883e952544a1aae1462aeafaee272739274f427e58d3d2522ce8892f485790bb8952861643883d8c32844f5670bbaba0fe6197217130c5c89549c654a74449882a57955c49ce713d11129ca485caae07f30d430954d523098967654aa825c254772649e8b907f30cbbaf22520fa0fa5ca7a2ae1f4aa9775e4508b19514c55d0c939d2f4552b12f0675295753d058d3d4bd792822ce555354dccb09389d06194d2ee655752ce60c23655c3b8a74a4b88948c35b4a72ba654a096724eaf9834f427a94a762ae2ae619272ce0abac69194e8a83251539d2b14124eb58515292e659cad9494e44549d95709b39d4309e84e8a90a728cae9832ce61830d292c52b30e504b589195d4542c694aaa27aa18950b94853502569a8630d224c9d1422a4519862424585c83c8a930cb49412d68a8a08c34a52f0949a131e6194112932453894a6a9b99606186195729d290ba186bd9434ac9c85344ad351294f48d9965ac2ce39d4d2ca9c814622cc310a254cb2725954348c0572a4a0a562745782b94609494132d2b2725ac4291b26c9b8bf4bd3122e2dcc5))))
(br 102
(k 10 28 0x5c83e97e888d701dc9d2dc5f85f85396e8c91f03897e4ca4a4bc24a2fc2365fa3e13f494c512518a4fc948628c25e4ae9ae0a522214a5ba4a749022e4538314748991922624fc4c8929ae5b846c7497e1bca11462c4619022e4538748c509914a2443d8b72a63147487494630c8c97e146294589ae29c444b919d8705b90210a6284d9d216e50c9791d1864d4628e12fc538b90b71251423148135d630bf05da22748591920e92fca309297e2249a9552921942c96e136558b11112840e2408509311bcd70bf30c538b90893148c93a90818a928990b756c398971560e23244884998a304314a535c3152b0c11f424cb50b72ec7704b8ee448494c54dc3141764d8a50fa2d4448ab1469284945b8992221cc51936ad8a98c54dc4ac4e525051ade13644a923641125b97b24eb282dc93314d720409338460a4a1c298845060926628591ae5387085a8bb1622ac518d720428c9b0538a511a498811466284092b49ca104ac9313629c35d5b1b23b94726e1ae2dc6c9271361266293728e929720ad96e16f18cc10539372e45d82349b8992e4c10b92dc285790e129a2943398a4985c8e636422429cc14a4771468ca2e4943e82ca2e4dc1648518215345c9b9354649e95b2524d88307b4ac2eca123e1364948f8c10932842ed1923a4a49a9320f62dcab1461112dca509888e84289d292b296e2ec18cc125256c8f9364ac9e8a314a648594a12524f48e93523e5a895895895a328888cab21431322351956c4acc912512326460a3e135265372e42224744d41e49322e5b9c21d45288d05aa3255870a3e2ea9c82193246c51854c8e9492b24f4a391114a47c9a92650cc12464a4a701ec908325252920c6485311534bc851451a5651425bc495473849e851a5204ca6a9295928e3041454a53524e304a194708ab293b3368f818b4bcb593b2368c8d928e4a5350d266c909652e62525e4ad94327a9585182ca41a6a2ce518ae26a9586928666d1f44416e3b88509923e98860a32132b782c2a193b47d110754f44c5210d22851d2fc2dc16e8c890852854c932dc50a2e929c248c98814245cc11221dc4086908121429c9b96e2fd2523e485290609232fa958b74f445c4dc609264ac268712ca12b294b29492862fc5384d8b91265b87109a928594b74ec24d1f0608a724c5292f28c5244bc81215353142741dcb71727492a0c14641ec6083056f0b9264bc9294648d8a34ac29c2e49e92f1068c8a359c2e4d3890888a3214e2e44ca6ab589a94655c8da3e0f656c23e5ca3258c978c12362149b13502c641841ad62aa6a8f9290a3125444419192629392f05188e49c264c31062322aa560831829296b25e23e5187b18c106b19365f8142494bf4fcad88d0fe7493e0d7232324a392925e928b70429721ae5b8a3504db)
(br 98
(br 104
(k 6 13 0x94846afa3249c9234f53d1d21d2ae85953d4fc1d2b395d3249b91729298893923484aa8a50af1922349c851957046946a190a2fa1529e84f4af4649c92908cafa52898ada10a469821462bd2f4d44bd15)
(br 84
(k 10 22 0x2d42e49e8911211354bc26a4ad4d48c9e8b29170964e90222e3487d09b2a645c14ca713d2469592f043a8e30cbf02ea7a1864bc4b14d52c46cbf122302369029489787d0d226a9189794312f5244c53512f52c4acb3a462ca90a9a2522ae46cb28e618c4985fa5647d7d095a964a56d02b8b6aa69484992b286979650214d41f4914f44dc52d2b45cc94945889586ba6a2148f84d0a527a27a54d351ae4dc4f52b2428d82ee51d25524a694126a4f55108b4ec27a2c6458a708b2ce9591b494908d748c2ce24c24c8da5619242a4a4ec508d745c2144946ba92464b18a1276a1826d2526a23224a4d89314251c9388722c22c5097e27a8d8d74bc4bc6194114e29a8d8d71e4a30a18754d4126b28978bf09312c812e654ca18a312f48c20451135167256918a317e3aa4a22e12f4dc9183b8af4ac4e85197e9294a15e588d70a52522ca123595291255dd3d1628f98204d543053126b1825c4da6a3990228c14d4d4a88af27e0634ac4d53d27eb1a4a29a8c8ea1a44c44fcb504d03b9269f8c1ad628d250731f4c90d72325888c88c9022c425d2524e61a5e35627a0fa408c90da192a689d4949091516235c9d91f5041ac3482ee92a7a256a68de0ae408538c913d0971746f102d184d853946c983c8660de204530631cc464205250b125651ae610229c9d12119209b4bd3d13d12b27a47cbe8d72bab18d212a4843c93a12508e0de16aa58ee35c6926a4841a435d252045d24c2d68f85193f4941bc5888b146b19372ae57c6325e66c9da560cc324530e6162b98fa24a1629e8348fa1440faa5892a5e4f43c9020d24e92130d2906b0a28a2a5e504ab8ee15c4b99228c0eab186f2ca30c58c97902192b68b94d44fc4bd974ac47c24aab8c623e3c8205251253256b4c41a42965394712e9293506b2048fa5229a58851d1f06916a0ba4599230ca0892a528a864a4235d2332c292a6824a3ea7e1b44e9852a657541162464e9)
(br 139
(k 9 16 0x9a8bc84aa92978bba7211a5353113725e5351928c408770418b9864a56a989c9c25949511a26aa683186196a24c1dc830a995e4d8a10b911232537156978b08a709d29a4da422920e24689505a84692a4bc26c914ad2914d4644ac4989b92b2bc890d712326cab826c9584d1a457a92648528358d7122498da14d13a3252b06326c22c6d0710ea5390a08d4a425e9489488d574558c32da45875284a349424c9491929a2b6a993114d28c8a825ead9372422baabaa60da11a1dca9a42137234951374bd6309492a3245294692923012a1dc932a6a5812aad93652c274a70951469baea928b1125262a6ae60af25e5cca08979255949315d29a28c6314948cd72dc1652349c9ae15e5c92a66451851a72172b9834aca9294904dd3523424ce146428a8c8d717428a8c88ca6a26e28d2503ca621a42c86d26a49424cb92566b85287926a4649489aa962c44e94ea689a89b8a71354ad4d051a5e928b892a2747d044851a6a52429a8c96245858939232494590499463692906b96e55d4b09493a4ab3a13a4bc5583b8834ac4da5e4992304194a1264e9460a34ac2e8771f41dc4d8d718c35c94a9612b1742ac4f2044644a54d13135c7909d0538fa54d252541e45184d919254495311194d48d5f4c1)
(br 144
(k 9 23 0x8a29c6b96e16ea08c309d08ca9a5742688d4bc504958ce13ac79811654d4284578831864ac5d1491c48d85b9c247d2508c9222dc5049282098612f4945d274368928af2464d8930910da4f44f492919274214e729c30c229421ce58c29d230af50c3f82d92e274398358890ce618c91061862e8928a726c5b8a123446448848a7a589962860ae8d8a994e0da9289492332c494450b28814952f16209a95e2852504d92224a4e8928b29292bc5d2465b8b10cb29c2dc928a71c55d0a70e14948d0a74f4950a526a0a512f4d4539454955d2da4ec9493d0de48ca315d594448c190a25eb7a4a25e2bd2b12b10a1dc6718f1025ac710a5464a28499c224a8a842a8e15e0b94bc854d49d870a3647c4bc8da5208913a929352322343023b88d1152146b835ca3292b286b9269792911917e584989374ecb71634f4739230e70b5895a8229d8d0a73849491a0b1234c303191a0e150cb10a616e29c9302f9622bc9d87086350c4b8531422e84d8b11cc4bc39cb111a2e4830b130c514a35740c6578235430c65ac9b1422c4538ad96f38451895a5216261a9a092b062c65c8822c62e835c8c88d2765b8978ba3854314220c618a71464e89494d4f413d69c73a564c52332c8b)
(k 10 24 0x116aea6e29c5a9ae1340894dcd716a26e9e8a713d2c4b29964ec4e4608ee25e16a0ee458932dc538a196b3040575cc5188d1629485a9154bccb0e14e42d56146446c851610c922a468b108918223658846d5d182bb858ad61629c85289e9824e413aba996b2a522e670a3e09148c4f45d0b6a5204d96e918a310a649192743a89194a1b47082053d2ba14a3b8579232dc28c4d12325242894926049ae6948948e12bc4f5651725856d24ea989b8b730650c9195312919c2529b9822525c41248109ba5232c8917d27ab4ac621c2dc9191f172648538e20fa2bca994312635c53828a3e1c4a323426e2ae5b48d0415cc1466583bb2622a522e6a98c99c22da28c15e949962147098d1191922a6b682b9c2232c08a8972584a4b5a16d32c5ad1f2a6384c18bf2cec981a1c2304519191d5770710b913c294910cb0cb24432c4f32459465a3213a5bc9ea9213f5942bab299226e8c822569544544b916f524a389f9692329eaae97a4a07116a2725391928c16a6ba5e1c224c15c81052a5e274a30648a35243305295e2281f44ea520d724c378c928c528e11a435cb686baee3851b0a516a2bc6491a928b10d7022902089232578b9142468918ea23227248d292952512f384514b13042c6be935172274498c91ad055c934a5770c9046c934a4771494d52f08da522324a52f2bc06712e4dc8d4a4c782e8c10de9a919069324a32d413724ccd9433065a8b924625235c4a4974bc4d83e8910d2324a3129048d29235ad17732a4a52f1771234bc55cd72cebe818d29246c789196760caf4942f25a9620b524c928812862c41bc3b9351629194e6582526b8292ae9ae9c979186272a08575494bc4e48f96118621497a6a282a6897a625149d853a46454a30a49ae4543b88734e4ec8f92312e59c93a862ba8c8a982d5492720c32a65794907117529093284a30bf224708234b394691851b7625228cb39351c249c3f12969c28457a861352d4648284d728cd38e1246978348d390a292978e119c24c708c795e15335c9ea928da4a1ae12a26e3e84d13c2e96a1e4b992626c29a4994225e318af94125e4d4af07720c5cca703314e06935c631261bca309730c4545e4c92629d85c83ca6a49459d4116717264a460c94bc3c9ce13d14e73941246588508a3095146498970254935d49e94e14641818c8d2824bcd995e14e58828c348b165d231869499606f1265a8e72461c2538b114a4d413a9a8a529214a518a6a462465c9392a62ee4dc6ba5218f35d435048c827ab9a52126d38948a1286c08890a19733064688112a6584a57348ca48e109314a2844484099648d2f494c122d2b)))))
(br 138
(k 10 27 0x25406b4749511a264325310f2274524b132c3249892f2ba6b84f4cb09f03e92317722c952822d4cb1568f8b72e42864a816226e5ca5e29c9523e65a3205182e55d23a5045284293aa189947c9892925e494619632fc08b3254328213a9d829d112829e91926e53425450d1926e1f424e2eeae8a1a82162aba3e23e9b8c34f464a6a12f4653105a84e92a648a284ea9628a5f891a7a2bd11494cb1ae54826e97925464a1aa624a4bc8c8a714612315746459ce714249cb114e5e40ba4e8bf494cb02c49789f4446489326a6588511a47c9197211f2864584989193d1424c48c93b26a2fc8b1ce17e1f54d1424a49b93116239c8b13d4d41c4c90972bd2f32c132979251925c847c8b2042fc9f09e8fa1165c9270a930cbc8938a92844089f05fae211665a3e12249ca18b90e292a225a817708325c73a221ce58891aaeae8a732c518575112464a49a85751147c49c91946222525611722fcb50b1222a181326485a8604b94d41c425cb90b52a5111514a44dcb113116750cc9574cb4bc192a89110bba225c8a89522fc4a450d115b4529274945e4172ae8b14bc538e70814951925414311a5a8bf25449ca11762940fe889722225882d511192ca8348b1172539ae958494a507b1f45894d3a42861928f9d2052a9a26447cc91451924a9d24d9372560888a50da58cc947c8e8b12fc15e4ecb914a8c812b2464c9112e45657927a16e11a97a4a284948a70a1a5651c8f88fb0e5892a5348e85b8af14e284469d20b75748c8e72f2222192458c9444a6a5e24eb28e74943249f26a08b534e92e42e8791462ec5791a11a3092923a0e92e499050d252e54108d2844644ac8c94722c2e5412c425e24e889724c49a839cb1464c314e4e9960412e44c8a71421965f84c8929434444948d0a522c538ae8a514e8e9d2074874916ae8a192f494444749655accb074aee17eb2a3e15e5392a14a19697a3211f32cb12a406593a5c916504989ae90817e9793223e928a31ae2c4db09396a4d4548b916e19216e5ca5e25e4c8544c9495171c226a2764e8ae94a27a2622ec41867142a185f0d613a464a704289d4c4bf28c2849794927a2956114355cd1)
(br 142
(k 10 26 0xc11250ab14e6892a26c1a24a99201dd253a44d93718650453a7e1521522ca74a4a29ca0a3e17e8c82865f94114e9faa61821824641466492a30cbf1b29a89b84a5192825849b9391366095511928c48c9c8609431562fc991432ce51a3e1592ba2685f95d4a4548893a48d9a252846498879264548bb0a311f3441a28f92a4dc28cbf0d126e12a5f8a312630d190d12a434553304708d91192c405b91f494a912a20c4fa7e22c538b39822c4e91d40929824a8754d4cb05f84dd65136748c3294458951960c31962fc9f1522c44aa6a42814623e4d94a688cb092a7e294c915229c708d913f3a4ae9531624682ca7494a9083252525e11b56ca526e8b8a18a108b14e5b8990c947c97846c9286c96e294988c91825f88fa6e1252fc8d94e9f89b054a5e16e27c4c97e24a2dc4c49394125e23e50c444890fa10a27d850da0ea50a4a2b29e97e6c8504a93041d40bf1143b87d2a4c912329c951c21522ba8c96228ccb1524d8772ce20c9b93d23e464518c113230ca08a724a0550632868fa4a5749d82651f364a08c30c32c4bf0891310dc4289f23e2865d85f8fa2bc2eca3494c913212a8c81168caba588c31c213f29ca0849822c298b72543e992929191861742ba8c96225e7095208913154414ec194347c50d1927a5f95925e2c4d932d3506c92513530451a32a984a8b11362b6648a71b25849e8a117e9082642fc16e2e8870cb26e3ba4a2543789b15b5053f1231f4594a713f54ca903785b2225b92113e29c8b01dd2523e654bc95d1651743e9531165494204443e8b72a53f2fc4c88314e5289b9827485b8baa6220c2dd1913228c928a745c14629d431432ae2ba518af1928f88f83e967132a18c94dc2c260a620bf56426c5f82ea3e264bb0bf294e90a115e4ed1b3449d0b7222264053a2256c52a7e2dc51a325493712504ed110f6264bf2a4608a347c2dca19110f64bc11f4fd111322325b95d236548a31512548b13105b97e2c55d25e2320892fcb724e9288ca7a0a12fcac93d1624bc3eae204f09ea6e498429431862fc370bb07b06e26e49a4a2a89289329c0ba4981dc934645d89297e30c5b8e62321bc464468bf0b25383e14e51d1f4fc2fcb762c7712f4653f2ba5842dcb1146286ac8bb9194f44fd1f24e4dc8b09e8852ee18b1dc5ccb71792551923e9f8c7a6eb882153d46ca906d0a1a7e5648892712e27a24c889612965451f25e58c8d95d2a57b151029c3b94b1763241dc9326e5488d1512553f4943892759ccb09f888a325f84192a09fa2228c8d97e5493e22246427c619432ca2c44488c89d264c48174951323b8ac85193e11897846414c8b494538734445191b2a40a92c692a3e0ee8c9370fc27a2c44ab526e4c493921447cd92fc2c23065ec9527698815158cc9276b095709b831aae4458724625ca92ea9e8ae8c9282a18989b24e4264097ac2b18ca4dc468751b24c424c0dab18ea59c3e88d26e26e979121992a2585634f4a92720fa2ca449922744dc1321524442f5449b93d05530426e549122444dc5d6649c811a2a9123526445196323e22452d115449885d8c191b16359c63584c90771431ec9d255250c18ba9912b2c795525ea18c79524f413aa196d262564979774fc15e1158f1824fcbb9bb2622a44949893aa5854a6e05ec9f92aae85893763d4315224ccaa3e27a9da3265a6a2a226a0bf4d45496d0d95fcad97313f4dcb713530451a32a989b89c94e16ea5830ca158441850a32564588a31128b84a8bf11720c5381652bd4327659d1904a94629c4f52347c50c53a621069b8b28a1a3e4d49d97e60853a366896a19717e25c5d9292d24e44288d0b718252850c7709d22cc90c1255250a14dc9e89b93d2be2dca196a2c42c5210c94c4d7)
(br 90
(br 104
(k 5 11 0x11f0a70a750c50d310774dc4dcbf46c29ca1a7208d20d2f1574f4b693714e5788516d2944689d30535)
(br 146
(k 10 27 0x88818d1712f07b4ac54a2246c4c89792b5344ad670e10e15745b927232c689594b56ca19370d09c24a48c9235b44e94228649ca69414f44f4a888d2242343b8a92ae50c3684ac469c24a89d11128614c8727a11a8c91b16e53819c9f15209f4ac9394308b1f454a5e1c21c2468a926a4a89a8af4dc2a44a93713e2e89d0ee1825389789a8a589d12a958a744449c97a9a11670a321374653d2e40a7384a1a7e2344e95d2924f4918b947c544a309794513a6042a49e8a1a3e27430c9f4fc5252744446427a47d43604be89d1775cc9b94d24e5b4b19314d4a988896f12f5e455d8114d286b88bba4e13a9a9452da54d2b030c51891284aa85194a8c8a58a323e2148d9521865cd8114758c58d310632324ad6d0a32dc1ad55d6323651c4fc5cd472eab5854a6e52c9593118654d354a40fa549295041dc07213461ada9a85d0634ac4d4a917d0c314d6051113f5b42a58d2a24ac51d1b1823e89a888a8630ca989f25646d5d384bf0b727a17e9a85949c84f51f0fa55498a529a8c58d24a81dc48c971351eca192a1749399226aa69411ce14e04b8bf29a4f4b38938aebb8aa5048ca6a0e4254b744444423967072a485b82558b06492a2644982ed8b2748c88d1dca6a6a56c9b84d415446992664bc949255674bc0af4d4398b193730650c7b12612648c8d09893a5e44992911a4dd2f0d239c951423182e84e8b73246c88d2721513243794348c235291324a84f08d174a085b97e30d3513d5241c8a19374649384454709d2dc498af1294dc938e71423191623211ab693128c0978aa4a45c9165b4239811469a89491a26e302978a346433a59d3528626a63d1912f13525e6492948c554b382392e29d111ce4a87394b27a93a5613d2dc29a8894e4dc27a09e49c58d3d4bc9316e29c13c9e9460931743e8a34442568884c4c34d49492e25e4286227e27aa681eca70c325c4d4b758c58c58c9595b24ca18959370ae5d87318625d2f09ea7e30c978c793d12a31297ac69482454d1514d4b197e2a80934d4c696d16e28c1958ca88508b185ba7e5cc6b13d2ce2e8a35340aa24cb712e28cc948c0ea2642e8b187a5f92311a2ee06b4d56311a29aa0835a520ea50cbf12b5e42fc2f1650914d49512b4dc18c5dd3f05d4a4c94f429c0cd4724e5181129a9792b64a47d26e31a468a6aa20b90fa9a9771429e8a18a1a9aa48a4a4e51459c29acb92e0c958d374ac2a29e94d4fc27ab184d56330e2482ca9228cb08b727eaea5e45851c5b5294f422d3f2562fd1b2a4cb03649c8c6a1818c8b11a938365272864a47118b524a885c84f432c551b213a3647122d2b2a216332c648af18236432c1572053d5240fabb9924e46c8c61723252f24e1534a46c8e20924a42c91a4aa6a12f1924a9652822349f96e26a2dc504a88979834d4770b75b42856516523420d2714629295a2e6b8db)
(k 9 25 0x4c45b8a32da8b84dc9796ea491b2866b9551722fc9e8cb2221411424c4524d92b611b08d236a18649824a8469161b2ca9414f4524565312b63886093909e94665a4e6b84aaa21a34f49c92a5845754918629ca094d0d6a924f48b2aaa186ba4e888888ae97d5bca496d2aa534a2848c8d4f4a89312e4146bc99528213d4448b2fc70a562624f8444918bca8695a3e12a948db15246427a29612a0ba50d3d464a08a1a5e88847d1126430c4ca6236cb911f21436c5391f04f44ea32444b92564a9433045b8a31110fa4c43322ee27cb913a5251114918c4196314127a27ca303ea229c88893227a608e10d184192a88851a362aa9ca5214698a3e262a688f8a9a5e0ee4f81ec7723628d491374ec172548172a18f62dc4c8712540e2ae94653459c959861864e827a524418e2105a312a29c3b8b927d111b60e26ca325f82ae162a492a4e454a3e5ac61858860a7aaa82385c8318a314e54845a923e8b389d03e99d236bb8a74f425c2523eaee29d5d25413a574c192a0571464b9470b192a59cb114e2c6575651495053d024c7b2545f9432e51f44415130663c9d8ee11cd38a312f1515744bcc32824b8ae92a19c539274ac575654c463c4bcb58a5ae613295aaa12e4ac4e98716e29d1104bc9f9522745752b55446b3a30215d6052f2b25349d8b7a8aa18a19371864ac3a84ac4dd434bc9f894986549894c45acaf9431a3326ab8b126e8fa320ab88d4ac2e8a8b1230c1548f9022ce4bc9491f22c358ab92a27a12ab0aca988c396716ea4a4665832d37292236578772222221412e4a994914918c989161925244f47d2722e5954ac21488a2e09d254889b20fa5255104449eb2a2252b26e948db35d35)))
(br 146
(k 9 25 0x9f4f47507535c3e86b8a4829d492529a88f93e4e48ca7a4a83491a24627c464888892524a93a11928c284d713614e4e93745c4a4db1652725f82dc399272a64fc9d14307395e0aa3e87f35c2a9ae9e95123e4ea6a1a41ce9a8ab22211d2705310a48c444cb26c27519091a5e5b92a2224f49f14309532c3887509f3044294129a368274d705b9aead94709b5443e88b13e4651705d36c0e7255351161161961569a8b70d24a86e1825d86d857a6a26c5391f23232d3f0cb50422d170da4844e89f23456c4a89f264b909704fc9532ca98499534ac2a26587b1dcbb1160fa544af02ea2e518958bb50c32cc108b1172744fc9516e1820459729787d1463044bcab08554c9512f45d3535c13521428d112ca4a97e0ba05bade1b8b2a7e4ea4213d27d1f0b936cc90a10a12dc08a2842dc196a19165c85b8a216e539ae1a4408c923e4649d22230c4f8ab1326c8e91c22a413a8c84699246c5b85092122c2dcd710225e4f86b90a2325f86b9462420bf3253547c0a123e459572e42146d36c5344bc9b26a36c8f8951492221f450d1f0c630cbf14635ca90a097228c47cbf1195f40da5956d2464bc4a8a136c36c8c94306d13e50c889491022a4bf14e0c327c36d2317e5ca9a29a6b85f91f1ae4e84e4d71571ae2844e9232e45791f2ca469821ae172464b736422c47c48c1cc8516e9f94915e0fa115112a42e45792a4a4649d222e2c60c6ae92154c45c54c575b454d890c111b1f49f06085497e3ea820bb194508c159425450cb74bc1820e65f93e0da9089089a242b2a9a1822e48d384a5)
(k 10 27 0x16b2ba9a84d53d1769591932c14d29c8b3040a71ae8883e90258a2e12709f8ba8c8538cb1f4b10ee2049905d0b11f4a107b09e92327ccb0589110ee3045da563a99219622e5384f94236850c5d4841324f92127a5c81f4c13442568886d24206ca9a958a6a425ac3046c8c926216e5ca2e6b89f05bc8b4ac9493109b1728b89f1f45545c8bf29251cc19652624ac94a6a1622e51f1352625e45f93704d9ae32c364a74ac2e51f1869e8e91b60c14d4d12143042148156c3b9724acae8a6ada6b9351322c5170c132c94845a4247c2e44ac8b46432cd912336c7088b99227c748d12345482c44c8b722c264b91d2364708a91a235c9ca2e29c6c8a9162324948e91325f468919242468851390b146c5b8c12522147499d2222646897d232368484d714229c7089915d4a4548d911f2e4748d12724c4265195b422250cc908d08b32c429492c460aea22226c4e48fa864a4938a92a23448c9310b15d4c685cada3847d04c962232468649ae29c5084d8b711a5c85c89599628c7d0bf16e29c4c8a1172368959175b474895917304708a91a2a2822e3488910a588b71172e4988c15541533045891b222524d716e27c908bf15206b9161922fc5c95111a6589194e16294a564c46d9210e228c5b8a91b2ae86bb0e47c8c8d14f42c40f23e858a7a53860a2e1961ae8b992159192464cb57422cbf0459962dc608850d723eb586d2e4708d9152286688994d49509589f10629c61895444a184f93219613f1649193b27a59c8f89922c5c917048c5922cab9171329589188c87f2b64191f10a28c9f0c350c32c952c445c4f82551708b14ea08a8a3208322c4aa5e958539422568f9433044c45395d162504182285311628b8d90418954848b9531b21dc484a0ab65c8174954f404d0cb5749f972174648a3182071304a722c22c378a194e4a89aa2e959ae2a450cd11d24e88882a2958a91b2889391b49b91f1114844c91b16e3a48c8232b394326e1f55110211945c6b8812364dc9cab651c6d8a92422fc74a9a29ab28a18a712135c5f8e92740c450c0daa6889162364b096f17e9591f13a888e912b464a48db152ce895a8a1463045391b16e29a9c9450da5045f8e923ebe85c8a19621466b8b71d2ae8a29391b64848d12b4a4688958234d72826084aa3e1ae3886b90a16235c8904a98219ca193723e5386092b4641ae274c110a1f4ae9722525251b17e3445b8994d4a5))))))))
(br 139
(br 107
(k 10 24 0xa88b1242324a09990f25a41da3354f4443b46498a15b1da444a39412b23646492353d7905e52f28aa794727e3148a92325ab586095b5345556d159222364648895840a58e2a893513630662a5e48c42a922e45b91b27213f2a20c12b649864850ab6518b9906a685ba720c52b6544a31655344296d54c13c498b71152bcb7a5e05954922423ca10a6b98539728d85084b5613042dcb082a2b792d4e4a3314182299720b50c53045291215e305790ed4e4304b912d2dd2f053caf4b44e818d2d2845a84697218a2dc5caca29eb98318a0936a48518860633045346d6322c153524669794bcb691b10a5345245897b16e0b546d6d2846481745b8b512224c24c4da72b194d2e613624d2310654cc5057a725e4c12046bc28c910f625a17218aac8c912d4e49aac20a11ec8d12d2744d4588c91948e9822a20a58f6608650a756c4e4b75848f0b1946182454af15164c39858ca36dc3049305b93a112ae91d5bc13cb795156c2bd534bc26c6088d1396347696d48c4d4b685189b1a45b45198b0a35c4af09b1464285188625a2bc428b55cc28ca11731cc5942da42869524468a148d1b2553718f29a25a479470a15bc26e629462922bc2923b54b22a518e74bc57424d2d0c7ab657451a9a1ec564a09355bd730a685056149cc154c2c2a391514c051ab66292f2de6092722a31815b5249bae61422e6205375bca30a651c504524968b7a6a9b95b2a6b184588f16c302b19491bd1b04482396a504298c15cc5c86f1ce88826d1148c2fada9491da4dc3358d1275845085cc5253728c5251b0daae6608b994960c9698a18a52c4692d2e618abd876a4e26d792469ca561492d4668c91352721392544e98a2725589ca9a13a534c913927c25e5a9023b44e45599a18a5389c8ed26a5d9462c65c8a498930613958cb99230b256426c9526a2048d026d4d0453347916a246448b097208a1985cd391ed652824742d424c50ac660d2f16b2466496e11d58460c538a8842474ac87513a25a6492a1cea68b08625652544b54d1362724fc93a8e28e4f8d189510626cac9752e62a69caa213627c5344fa4e4e44a8b20b22569c8b296e16a2545fc455447761404f9269caca08d4e4af12a39c810a2a9a3244ea6a2c62845ad6525615ea98bc9ce97982988488cd0926249a84d87f16e4e8334b51a44d46694a25608316ab184e87f24c8f0ab54c2c92309112a5184d85312648cb7314768444518912d449c1dc593041dc578fe2a2c48329362ec4d4a8a920b5544491dab484acc50c51257905baca2baa48284959462043884988d0ee2ca5591e11a5b98a19a5f4a38b72a62d45794a3b428c2accd1762dc4286294a3b52d09395119a3485088d282968850850e43889525660a7225a15612a20c3b982628398b8a46504b738663cb598b14d68ca594f07a5043356d0930d61cd8316322cb72a616e24c918830b19232ac68c9329e22c22c6b106cb85b4509411dc53315650634af504a4a6a10631a4442744596e2924448358c4d463420c9d2cac192a0c2b69932a609360c53c53c4110609d24c2ac418c63b8a4a56b18b2aa662ade18a2dc34e122305651dc9596d24c5d888a6a1632dc608bb326198122a792b18c5a98322c60c7313520ca9ab62922c63d9112ca4f84ac930ca2dc54c2ad6510645849a2214759495895a5a4449f49cb90c52de49ca889594b0af14b27e4dcad8d2b1828c694b428c95a22bb89b88325a12266495ac69784185452d08344451ac64f8478a31261462747698a27c608b71112965798f60c3b44449f2f251d230b69565245c8b51823155323a6484788b13f14f0ee9a96a26a2d48514654454cbb19214a0a6cb95b0de4d40f69fac213f1954124e48cb736525)
(br 104
(k 8 17 0x14b0f226a22a26a9794d23d4f1391392364a92f0534552f1769888e982d199327254ca32969b85388d98314d2aa0a346cb3a3a53a6237ca58a7a5e4855b08d94e358a792f15925e2ed3708f59cab8830c54e46f8ee11b11b4dca7820d2f064a5e9ba2a26e9691d16129a4bc629824e53126c2949c8b518a2729a862896a6e97a3206b4d46329e4fc9d9292621be9c8968c29be9792158c4c8c10e613b29e23aa59374e4d188eab62a22969c8c3a6a26c96896ab62acdf0c513525a5fd870b52ac2f5374bca300f29c89f304358ac9be399635cd1f)
(br 98
(k 10 31 0xae89514e524a28b8a5a10a4bc4a8773845757d1190c19be8f94f2365f498ab25044bd350952426689794a5345e8ed0608a4a3659ca796b0f696937146534948b0a3e37c0c62348f92a52c3d86691f0d656c9318619a5381dc951d45196129e92921262a38498792aa51c928948ad9414bca584da4a1aca39192aa6f8554df4844bc2248c9292aa9292a2c2534b103b4948b126ab1a3e0df0651beb1a3e5e89b159254aa845a4a464a311e41810a2dc771364a5251250952dc41a8e2960cd4951b2aa20c7112104aa4a8d9650b756c2dc9687b51d752621268c91f12516e2c57f1da13525466892aaa2c4a3ad60d256c8f8951da4655712523247d7111b5842dc92a5e0ed47ca311e2e21414dd2513723ca381363ca522c427e90891a52252a49255c42954717a8f82928f9252b29084aa32aa9be232a69221da11b5cc4d861963614c885b94b5b4a69794b4908df14614f22cb68ed242b088f0b8861a5e52c668951625dc698a34b45e9734dc294908ed0a3a5a588bd29aa488925e5745396d594574369621f43b8c70ea20413637d452f4468e12822ea94817c9785e9066f8710b123c698851820a797a504a5a8a5188d614594a08e117a4a5551470b12b259c259835b45f55d2ea129514ae885614a4965077252aa88929e4a814934cb125e608630da52c3b83c90228c4dcbd12a1061d4948bd37d2d0df2aa908cd1da4d51f05192d47c4097d1714dca78e11655141eccd1452344848fa6a535190a115619a5389515726e59c255530d22341a4a51535049482c99a4d8b389b0b73344784a8a147c3344f0ba92a2e86697515e35991153484538a622428a70935165254768cd52c485610668669827088f2a24dd190a094a5194f4943b5314e412a057a4a949673045751925a25a09b30525334e103caaeac88c9572523343d896afe58896aea09196260ac211f4e4a30698a319aa29254bc514bd12f4d47689287b25a564978ed1468d94d11e958146419291264cd1f2f25540b097a575452da2c51f4e4ad9491da48496822449858caf12e9ca5e1745244e52f1a44e54b12f1395dca3028d494bd2912f32625ec1a4226628c28c17d2322cb137ca691b09b26a5b81be418774bc3192316128c4bc5308f946b98b08894844bc112c18930d6ad8ada4231647d4b2464d85a92a928978b69464b4a6925236a782365788f21420ca34ac2f48da62648122564df09b9be5894715920c37d7513728220d6106528ca595747c5394f2624ac162419791223226f837cc959c4a8b92c21be4d92b0df4dc2d5310989612f420c8b12a4aca34bc8d8b712f23e484a58a32c229ca792b49515)
(br 92
(k 10 32 0xdf48456c2842c5790ea1f5512c22a4908a6a92254534b89412b62548d92128e4ec49d335b42741b541292534544cd2c24842a29588f2364ec9992156d5d15b594097a9695aa22149091b24e504a394d2761f44aaaa24e5345352b53c3842552b15220cb5091a9ea284d89199a1f49394e1632da38545163106514498cd544505230954cc58cc99331c2908b51a62a4a4a3e888274ae96a16e2a5670a5a9e484ac98d1b229ea892f3064cc4ad6712f2d48f04e94d5255b04acb391e8895924220c358ee13323ccd15b1634ac468cd26653c9b0a58cd0fa53c58a223044c91b29c12a6f8a78b68cd59c4cd910cd4fc59d61444c18294df5642bab18df31a26464a422c24ac66a5e51c2749787d14a254c193319aaa95729212a5aa3e9a8162294bb37c478992924bca28c116e46ca69412562d466a6e2968f89f37c47d332ca51c2556b2f255caa86fa5e5cca4897ab623ca68c116e46c888a729e4ac66a5a2fa9c8888209c2324a689d11a07089b2e2444a89272952d16a15b1b251cb296723e2eaba2962da10a284a53846d29a2343e8d60d62e68f89e29e1c2a59671323242a25b511294296045511123644e96a4a811627c3e8b50ee4188d05d92b20cb58b726a3194f60c14a70aa61cc2d51f29a2741749318658d2f09b09554427c9d1731cc9199a9282753512a988544950175592564e45b8b895516eae92a5887d0ca5143a84a88f15d1514cd2b09f13a5c44892b47c5147d09992a4bd390832965149d93913f272b98c3256aa8a7444444a794513629c9baca08b2c4b891a2b20da5889b89ca3e53c959652552d12f07f4acb694a38444495a9a12f44470829e9783593613c538a692f4ac524a688225a364954449094a928296b795b14e47ca298d1624ac9c9334444692d4d426697852c4e91f444b39391825b446a6a4dc1ad4d095514254e114b18d12f13a254a29a509563d5d444468df29a4dd251551115c4bf92b28aac96a19925a5444f84d93953cad84cd352a20d288a4f9932aea2a3e23e11e26d33047b3647c9993948cbb0a89395cc299933065bc3182dd5b24c27c73a4615b25e9aa66b884cc7714b12e4785349f1ce4cc589421ce358a88b148c4cd1f4ad1111a66a322f476915)
(k 10 32 0x11e6f9492f22c451a6e0a8a224d48f26e222bc847ada2923d85251113e5b4a390a2654f14956cbd14a8a8bd564b288eaba17aa292125a2c46692919225232466a222223245e91d4d4a48e12ae8f86f86f9625e4122349490df2c51f0df1e4448991494bc574c91b2b0823d4f304454274ae8bb1da2da524a515e38449c9a96a182668bd1272928a92d4444c8a32c29584552f08fa5e5849a96a2ac4e8af4c49c91b0c90a891a5a96525223e8e93518e3343045a89a8c14ac4d51f44423a4d452a3e3b4ab15e36470a4a2dc5483345240fa529824eca593524a4b466a562dc578769232665da22634b891d1523846c8b52724dd192aa4a827d2b1112545184452b2da4b4468df15528cb10aa88137c454950b1324545250da1dc91a6e2461465d99a05191615522cdf2c44fc8d0da2142ec950b11be4c89f02997628ccd47c45437c2c4a32449588323a2ec3687727409d48c518934441ad5b26e528978cd31c106589563b45b8a9182182106262524a28992a48889f254444bb0a54d40953251d2465b860a5a152578b11111111321c44088511d222488969125b8176a2a62474888ca85ba3a2352530412a292429112465b83b926c18b985baa2122a4892840976609115e4214888931122ec2ec6559448d1f0c11124e8031ade2b92f11a649654943a8892942448e89d0932ec8fa320ea5899a3b4e1012915e9b9792c22ed2f28c9589891f264a795510a524ab91b4548897a4d83843854b242335251da3645883348faa249c4d8186204bb1626689513a7082ed254b430cab1254746c8a90cd2321c205d3848e99a59c4a92f13a928a924e534b50174b14448f9371562ec5a93124a52454a2a3b48f17a16a26c52c1764c4c31361dc8e91915122ccd0f21264a88d15e25e529c24545e8ed1b22325143689522a232ae8b515d584aa91d2724b45e9620b14444452b26e4bc4092117a3649ca9a4c8252929c21e4908a90993346c8ed17a25630c4889909989f4acb51362bc418ae8cd2727087094a2a4768bd44422c6186191d3842f25d99a1e4768ab1b22a48f1c42721290ca25e24c77384595190635b43849913a11d2529a1268e927127454b51da2ac5d8d90992f44b4b11ec0929472d44899a4a43c95915219a8e92d3845792f22a484558b12222f51b11f0910b120c8e9492322ed2f2ae22a929372364e495946065cb52c20f64e89347429923384a79492aa5343b52d09d26c15207758c9525e5a92325a928b111a2463b4a512f1da889151b22f4b708f8495514ac23d271da23eaa8bd25a5244da226094204a89b13a52c549c22045292916a2f49a8ed55c5882d42325a91d254968c33842d4c113a3b43042d461a561825544a9321822c8338254458c319c8e9825ac5aa8e1864889f15631ccd099485250e145424427c2668caa25144d927334a3858aaa09112a6688c98251caa8991b22a535019c9929227c9499a09f334aaa322bc6c8a949424a6687d29424a6095512a2a4578d90f24d49d15d12a1c2464cd13a1b45896a19a969151da2f51106096a12a2a68c8590fa182254851426682f28ca4a1acb09590f2478c30cd444908af1623b41824c43886d13e669210c1464468ab18e284528af1b22c49917a9c81629a86692b16a8c858922162aa88c942494a3a2252c9093953425408955d310245472462349c87322429a4a4dc12a4987b26ca68a4a2253c1ec8e93324609326cd186f0b21acaaaa65348888d464cd1625b8888912aa23255d1f2624949b9472562dc9c94646ca7)))))
(br 136
(br 116
(k 10 26 0x165162264be91d0992ec5092d05751f28e49c22d4f2c4928a34ac4d4b713e25a4744b5270e26383691d48515254065a469292712547cad8950cb5d4a92aa4f42648e823e53c8b0be27d152b61155744cd2d2aa4a826693a2a4b4ad95512a47ca3b2a5884544395251cbf1334f42541d51d4952b11523e9093a13a51c3664e8952824f52b28a09529e9591f2e251d250c384d921255150faae85349d0ba5480da8a92aa4895a7e0da0fa4f92529a9a8c72e42544844e93d0a6a4e28c5891653c4b49e94d05c91626693877274518af17e958908c75249aa2a504c904d51d1762dc5c95249ca394f08f9352c2544aa94329a2e4b588eaba5494f4fc56d210d230ca484752b05b943136999972464ac47ccb9331dc93a3a5446b95217629ab288b28e2bc2fcb724e172618830ee22a7e047d3f24e8e86d31a544a908fa3ab694d4d42752108b1a440829c3b84e95226c4b9722241142a4a4a3e5f929054aee5d8af27d2511f03e84d91629c1e89d2e408e8f8a724a5f8af27c3662ba4f8d712a2a4b94ac2a45751f2364d5651330b94ac2a4b6a4e6188f8bf47515049c8b31a0238ba1495d1ae254369521064e89384aa9e4fa2a4fc49c9f8b69528e8a72c4494172162a684522d2b26a594c92940cb57cbb8c351c4d84cd5d2aa56d4316e18e0a593ea78a7286c493f1472da07712e0e253aa22c69f92127c2a2aeb6a189045ac63e93e5b45716313ec6a3e053b161343a8c92428f9632aa4fc5454f0fe266a18ada56a0895838a9e50c5395725a1848d93f30d351352aa5249182ee95a5aa3a9a18d18d50413eb397554461c7b47ca18c31334b458a8a28e2142aa9fa561368d895a6a0a7126285854cc48d450a70e25d429e9f92109b575452822829aa3e9e85041730f4648a7504b889547c5052b14911f53c524658a75045052b03eaa23db122a24acc34d412b4d4cb2f226a51d4f14e51555096a564cc53945534a1a4e12b0ee2fd3f2da56c5396113f09fa8227eae8ee0ee4d53308e0954d49983baee33858d352f248ca092b25c0e29a93f49c4d4a747c4ad5506188e3462f96d0835fc24e4dace25611d5f12b55c584a72b62fd6f099a7e9ea3a5e89985c89b27a4188f08e8a694928e59c5e95f4849e9654ccbf0b90bf18624aa3a8613f4949695705ea7e52aa22ae51c638b957c9aa562562f45ba460ce55c1724798e4cc1769a8ee2664ac9b0a51365b9431472661674ad352fc17a9ea36a784d8534a0a56254a2895a6a5c8a089d50c22ca68c725a474a114928c4cca508ea865b847850853551045aa253c8f2952b0a661a4e0d22fc5c94114712e2e45f9414d41762fc938a54fc49431831ab60c64a8a314a1365fa6a4f8b292526a13a4a91626a9589994116309f15b26d414d458ca2aea13e254bb97913a50c52aba1414d56d1511142f24c8a18774cc93a3a09f5148e9414f4bd47ccd)
(br 107
(k 9 21 0x554b99832ce584498b949ca185ca4e4fc254bf156a18931ce27ecd8a08668b94fc4a8c9286c186c8b94844f8a1a8e24e3b4ae82ec5a9b29f92928e4b56b4944fd630b94f409f93556d272529293d2c650d2f29209f1822dd3f16250c90a4646c07d24651a9e39c2997327e24c37848cb114e2845188514a16d254c1028c8b284cd26c27a4d8d917213666a820d91723f8e24945a82c4204cd4843e8408fe2c249453cb49614bca081ec92942428a70712bc2847f0972948b0318a08a1292bc91629e4bc6c9471024a4cd08e16122c5508b2829e84fc8b2c655d2508b1423b96a27a3349b07122a2e425e38aba28e9681fc7b07b2c473ada15f17e4585f9621bc574b096a28e48d251292ba3052f1ce3185a92f0af86f18d5d1ce29d3d04919227a609364aa860634f4be89688aac63649493912929aaa865a92a78a194e5cc2d4a31260c1a8e8d89f1474b49ca821721724f8810da4f42e459c458c65cc4987114636422c969821b25392a097ac650cb92d41c43e99aae85fa4a9a80f6a189b13e18d4f12622c30a1f452972224c695525a53440a8229a5a85a94617e2e451d431b292a4e3b52b)
(br 101
(br 118
(k 0 0 0x0)
(br 94
(k 10 20 0xc91ec4f8b10379228a85e49911629c1c4b524e8e88e850c35455590ae9691c4588294d42d44ca722ee5b4af8a1a5e9482523ea2a3c85a95d1432aa23a1c4b54fc3c9331432a22aa51ca08f24e4b693513913929ca3abe1476a4a90a396a948fa1352d427c948a92721475e49a9923e8a8a8297a7a13d25e2388e92d22a29c2d45b57722a29ca39350c914e54a7a5a44c8fa29e2d5270c9027cc914d2a4538fa5653d13232ac20bba4ebc8968b151c5dd4f07d4bc53ca38a72ba29e93a2a1328e8b22da57453c9e91527e49d9d29a24e2be9e9475e429e51d152da5749f92f1641e5555242d45749484a4545395bc9d96a2524bc3c8ca9e92729e2c2564ca9394b416a548ea2c2b68ad81fc8712e0baaf2a8a4e26c990c32a42d44e4c32a2186978bca529e8a396931223a549295745e42a4c3147286939295346241fc56cbb94b28e9384c936bc893a729685447f24e26d4f55451cbba921792baaa99505e55549d7b30658cbf8bcade24eb08aa93b28e5fd1d0bb252574bc8b794b28eaaaee12e5dcb0a5e0f2b38bb9472d20e21fc4a49b554545490972a450c999471625252753c25ca3a7a8a9422ee18ca38116a3aaa25419d770ee28e254971fc2c2b3854567554ad8a896212a286292619412fc244b151c13230c2a24bac6aa94928697a6a07d0a925c1dcbf4bc5884b92a25e2b829e4a8c61c4670bc9431423c84ba5e48419c618970f6284bf033ace244979623fa2a115186bc853cbb8fe28624c1fcc34b430d7155499835699ace9a8baa82938a88a09510972855504184546722c54a8e4fc51c9750c13e1066184896224c4b8fa07f2c497942b39334f4b909b08707126c4912e304588911451e4a181949b4a458c236318f24a53508712e64822c4d88e85325d630ae26615cc92a41363d92713e2aa27c492454909f1e44ca2a22a245350aa1355552f6f40eaa48f68a84182aa565745708b2644f9392525455901f4baaa29a89d122264309792b2ca80f24cc9d4d56d1511491331e44ca2a4a497a8a12919225c53a6a04bc8b21c13cbb2d43389d06729c710971161bcb38a726c1ed9b0492661e4a889727d3d13509b09d4d45927a51426c9a814aaa94850d5527a9c84193258835849c4f4712d41c4ae84d8a3a4ebc8a7264c4aaa2aa584938990ea1484c8b20df165590488d6248a1a728e92a0fa14e9e95509f154b694509f04f9264b83d923146624bb94e54827a43a5e29cc494927ea1861d472c44fc46c4592e4d8aa822c710874fc990c609716aaa89d2a425d3d2728e829620d2b2ce654b594529eaa92129208eaf29594928c1e53349ca1020c2844d49518c2fc7122c2c4df19c3c89901bc91a8e5048b1422645f89f24419c371362a40aa27c8305f92b1553312648c2654309d4f41f447282126548379364b80419322a82b2829a89589f4cc2392e26c388458c6136a18a915c17e53cb38df2568a9330bf1f412b5b5334d5272e51f)
(br 90
(k 10 26 0x13a26a27a44a3a978b90fa465251254ccaf94701bc11657c5c8c60832be4f45caba205670f6338572320a3a86af88d8588de2365ec4761c25e0471253d24a3185358c1553315f13c324a493959c18cd198f16713c8c9064383185c88a8c64a4672321164c83709e28cbf1290a21c40a62890e2ce2ce2a99209e59c8125c2442448b29d1f4d45b92a24a147017569474a3a4a29d351494e426a26a0fa27b5e9294923e649151250e61164191b0c6489432324a94d49c1d4418bb2720b903dae258d3d4d43484ca3a04896252c9e91d4d4a8aaa39c5b92a284979490b093a29c4a810e474ad85fa8658d1f14e4a8538ee23a5ba6a09d4751911d23e999514940a387d09311d255cca494314e47c8c92a93a7e232918a6829a349412322ba978b148caa8a3848a8632458a4e9f89289781dc59d230fa358a70ba2554b0dda4e5f8a886ca4e8ca7e5851d0489274941d54d17624ea2a922468a80d69393311e2d9a505f8b6254518fa05cd4b49cb08bf2ce8e8c963cb194d2ba46535029d2334a8e93b2665546f92f0a883496e504a3a4629ea1891a664ec46448d612ee979354953d09a9228d81ec24a4592ea48a492529c29d1d13f49c1262545184896253899a4e14711c3d0a33242ce2a91b1161266492e9a8bb47ca90a192f03ea865449fa7a2244d51d0bf2e4739160a09334f451cb94d4508e757c22c7701c40e51d22c53d4d0974943baee8c84707714e11924a5757704e4bf1724f57728e9a89aace0bf1624f535232a88e722c55030c50a3a0334cc2c4c310624cac8aa232388a30b13248b08e52d2705091d17215c4746750c8c88e84597e57ca5a4e20459c9e823c93916284bf29614297849c8b465250938b108928c57c5715e458874d47387718c115544690c94942c43249d5244757909d5649c8d90bca7a12f0f68aaba2c24d41bc4c9468e8aa85e55547422abc95d4f49a9491cea1823d3349c1744093a388ae847469102238388ba047474498b124e2049d0714d51909a9911f42c5611892e4b4991574448811625646c8692524e8a10e25e422d19065457577554d49854d48c93324e5e5ad03e95d4d4939332f22859d05caba33a0a2325352748c8e749410450d510e224423e4cd27286348494c91244cd5909318403a1293213abc824d552665e4929120299331a44993a23e4cd272f224697a3224658a3a1992864a5772b21a473838a3a9e8aa11d48c58425e4552510e4e48d8a59551b29faee47c05ad685d236a38bc9252ee8ea862c650d5f0a3a5e25e50ca595f07753c1ed475dc0a4c88412c2524b111f47535023c6750ce70a3a4a28e8a93532a1ce4984094653d270871274751918c9516112e53459d4f07529c9d82d894aba2c69e850d3f2cea6aee2661544bd1b15d07d4bc278bf1dc47ca729a9a8ae892aa212e8d86191b162a693f51c1464cc6c8b15344aa4e11b5345893d13d1929784b8c90ee29c2a2918b65355d12329e28c6199716247c5394d58d1514d0da22a5a44f4b18aaa5e2c59523e15f6548fa664a8d296312a448254a712e28e9e9420955552704a93d4fc4b85fa4e28c49ca3ace2c69780faa88bb51c9eac29284fd5b25e47c605334651d2a52b)
(k 10 27 0x12b13f0bb4ac5544fa7a1344fc8b24e9593b25e25691822d2b25e4092d2363e849c7d194a191d2c4708d909384ca563a9820fa5c91f0b10bf27d1903e8a327d2512b116368a10519234f4a924212b2ca9086d15d1f407450d214f44ac9f28a2ba9a8a4a4e2bc8d91f14255449c9792327a2661641a426c53c7f5255d4ac4849393230661ca59730914f5350b68fa94a2a2b29684549388f9be265210fa46c1be1be26c6f47c4980e8fa0974553308b4bc4c9274d447d250b11321470eea1927051c454d44c9271543fa2a012ebbaba8a9271b49b0928c657c9988fa6a1fd3d4ac2764ccb196728e95a5a5c849caaa562249c97927e8e89a828d3525e46d3d0ba24a22a9ea921f49693f23a0994549f07d01f48b5749e92708b0aa26d331764b4b107d27c13e8aa4a136264264590b113226c2c44fa5a8a87d2e449ca303e9768ea562dcc90ae85b425d1f574c91631f426aaeac2192be895a3a2840f64b93523a664ac899a569e83e895aba23e9e97203e8ea5c96524228a244be96d24e1545d4951527e548e105ca6a256a493928a5549284d12b1f44d4a38b92724fcb28570f6494a789f4f494895a3a24a4ad272762569792d23647c5498236408b1752b1b25b49e92509f474aa91f1c2284969351528c92a08b4ac4d4a193b061a5651ca49654cc2552f061a568c9622ba59c2c44d858a320faa18c314e9596526a9f84f8959330794d49196230c538b72869391b0ae93527cb91b2384648a11521523251f1195342aa464c123623e2a49988fa7a5e44d4918a716e28461a324bc27c5491f49c8da7e26a4f44f4a932427c554bc92a2ba29c305331275e51927a1521192c493995254999421551942aa2ba549161141523f8971554fc7d24e4a9929588c8448a9254e10a1a325e4b696728e4bc2fc9592728e4bd553651d0918ae8c230c554a08c31328e96224eb2858a7a2dc388891552a4708d90992ce26ca19725348f93548409a8872dc9386d0631643e8979866c82653f29c5d8af04d4bf364b389527639ca392f27c27c64919116608a103244b92a1425f8d949ca90d90c91b254a4615225e4cca382fc9f4fc4d92732450a3e8e9490608a713507d49cbc8692320ba2c93e24e6c8458bb1b42257104497e24e6c9528e82a451c584a910e0a6939920ea5f85f93e29d1d102364464a315e4a8b4942958b9242928232364649161623649793e2251d1024d43e8112aa8c94743c8d925425521058a5653c9f9211b2b093d1724952d08b0ea1f44c89a93e15549d250ee23e2ec9a89f2a412e27cbf0548691364b8930ea1dc9507b0d22a43b8750bf27c61921132a38a783aa4a1a44cd21186265274ac17e3e83e81a47d236a78548478d2618754ac79051c952e4a09330a6474b489900c6a1a8e28cb191d22c9d89f11f4cc61a4208747d2f23648c28e27c90850c6710e14f23e4bd435747392722c630954cc4c85f87d24e14c948992660672e493a6a30c550a3853147254670ae1729392f10e28e9e820ca891649ca11ce3f8938e726d2b047d3d1f4a92c44ac48c49c8313505712e95833a7a5c85c858a565f8a316e458458ee1724ac3f93d1324f84ac8e9165485f822a5612a5482dc51a4e318548ee1731524a85c97e28c50cb722c0fe958a927c4bd2308b1521524f9712ba8fa4a648e14549d))))
(br 95
(br 94
(k 9 18 0x26c2f24d9062a421d6d0831140f2bc89a1332a4c915728e13e2b84d90e12f23a438530a399231873146548e2179292c39392e24d4164a929ca7a8e3894626c5452f04caba4fd1d0a4a2a2d4938c6149454831495143253312b09b454992924a4474791153241e4648c6aa96d50c66ccd09d27c8e8e22743894e2c88b0a729e4e42916b0fa27cc927ebb91d3122c4c89295745a84e56b14a99828d490a392b5245a93a6848a8b15844a45a91b2653508108526c4844296228626c8e9460ae488a885915418c518f22564a44385a92f122bb85a92f1ec4bc39b3625618c9f0552baaa84d57751c5649ca3a146648e29e92a0f251c648d30c94d451d210950f25d45a93519234d2b15211d0f24a8b10a31c42948e9322a55516d09b1851c4548d30329e9452aaa48ca29229c18c5751d14e0ea286a495227e4d8f62aa4f40f65195256d7313259ca4a8e164488a39574ac9c87713607928c9ca3a12212b21c21d1d14629c4307518c46c771ec2568e88ea7eb989f1c41ec958a2ae24542d49ca3a11d22c6709b2653313d34ca10a093a4f49795d0a71ec2749928a1520fa1c422c539062824ca6a31e20d455cc1455444bd3d20c4f99a095a6a0ce9395720d152ee3da7e51d4f25e5aca092b2920e2ae8a50549160e2538b10712753509b2822ba25c9391629d1508aa6a1c44d932a185c45848531a256388be92b5b4a4858a729a85394a2da4c89a94927e4bd450a50c68aa6610a264d32e51f)
(br 118
(k 0 0 0x0)
(br 140
(k 10 24 0x2664fa6a0a91f44a92d09f24e6085d830cb8a56204548a327c4a93a09d4cd3511613e708d94949e84946082ac95a4a08f365830d94cc619274fc1d4aa8b724e27c999625941c5351ce3062ba50cc126630c5497126a978a18a1967143594b693b4cc50d2b04a8959166953306320cbc89f2c44aca347c9d15b1352544f9270b115d2a444a5630ca51c28e827d3504184ea664e51f0952ae8d84bd3f494a4aba11f11f5749f29249d8d11b2a42ee9f822d4f23647d3512569c4bd5712a13553c52c9aa5e2521b29f861861a7e64c9ca5e08b4a49aa662725544ea3ebb9595745c5274ac4e54505489fae2205270a4aee4ecad93524e5452b1275148da9a11b2961222044e8bb13e535710bb23652d8d4d4bf9394f41c40faab8a74fc2dc89142254176a184ec1164389d14c950d618c39a6a29c4184b93e28d1f0c39525d4338c113a594bc93323e22c4fa4e2ae1512aa2ee50c951153f04e977186a588b2862869fa5e18347c92818658a5e9face2ce4b899822a7e294a70a19332541ec4a85f22c4f94d0c324a4fca949d2b474b501653f16a8e8538a516a28c1d44d47c4ea3a23ad48690f653c7394924e46c53c97ae24a88eb366340b28eafe0a688a5244bc1329f9275dc5749990e929160b522ca492d1d407553c97aee4753514a0d9191272ae9a74fc25c8d97d2da575571674d45dc3658f0751c4bc89d336a784fc9caee14a5188333626a97a3e23a04553d332a29684e84ba3a13a998d949c95019cae94225c4954f0b24bc2856722c53d352ae29c529869582ae4a85729e1ed350954ac7397618b4fc9988714e3165fc9ca3614b56d2704789faae4d53319f23a25ca104b47b26a99b462b25f49694929a2ee66cbc94d53d8f09f94e25d5f27671cd384753349c086508938b526423c5930c70c49da328c284bb8479356cd2f4ac56c24a23ca8986958a326a4f4a49a359c2968e96d14e2e44cc8333652426a99a564e51f27ccd)
(k 10 22 0x2529aaaa17d4d54913546c23a8d92b1354bd3d2d49084aca6929236474a29164d450c8d895a5650d3f27653c61d2f4f4418a32525849502dd3d23a51c5d8a32545092b4845c89f33446c958a923a5292d13a4540d327d2b1865945489592a0958ba5483894a2564a8ae8a54d496a5e15d4cc698a6855d2b50c534252458ab8f63055d27a2ed3309f27a6196a4b53f1471825e41c535474908979472ae4d49d84889923a99873133116294c9186668e713a53d2506749f11e2e213e3ea9e1ac5ad554d428e99a4219aa1a4e0e14944944184948e8e6388472ae39e9997b17d3848d89b5cc698398ab864a3a4a423a938bb8aaafa594b5a862fa9496a9281ccc1172324c893a2bab08d30162a18fa34c9984d08f2755d24e1720b950c6493a13a4a8a32fa2d4294ae84eb1a27ebe85a8bb28c7d1a6928648b95b54909fa8e4545448aae25546482b207d0e2d4a4a29cb5182a18c928e34d1d4f4a908d9361cccd0aa8a18bb5241f53d23a5a8a319223a0f60572d43da862153f2a20511d49d8b911d0f4488854cc49ca3133384608c949411d4fca88c113a92892ada0471f44e8e22e4a513d0b92751509393a060a4a47573162384730b945403ead6a8899494274252b9a4a4749c949060ae64a53d1ccb501f493ab69293d18c28c318b93342942b66693b16a4548e9551121971545c84ed1d5d466a4a0c91c53d0cd26d730c64189e85a8a50a51748a84e8a51f58d04e8a5494408590c92e42e899182668b69494e417409d1743a87d2e421c5c9520ba4c8412d42c96d1124557113d13b2ee928b395b27a978cd4753327c4944749c99a45418c59c992d45ac9b05c96a0aa2648314a1c2a3839a2a106aa88a9924e42649c853334624106229975a43c8471c21125489db324e51d04f96a334715cc272272b599a2b6574a293914e8e827c47304324a92364540fa388cd2d4a311d0cd4e45545d8b1192334c78aa83249d19ac4a3a5ac739394fc2c51b15d15d4f51550c23a23ab095209d15f09f55ca8b322951d22a7244f4cd32419a29454a4a3058902d4c8a3a2945857d182928cd2dab485a9155242a266a722ba13e4e93d2da2948a8cd1925ca664aa6a0ae9065c93d15202e4952b6ccaee09d5dd494cc2549e94610626a192aa92a1c434c999422b22a2574ac97928452d3304cc952a4bca7a2f24f4832d41929e871142264b8822982b6a3a28626a2b8ab8c184a9469aa5e2eecd8304b95043669a818d351429993e13d2f24aa3a6683349f0318a325499a3a52825c51d432e4698284b55c42a4a533a25e4d41473255d0992e40aebb8319624e853a3aa18575434f40a750c9e94710d7311d0bb91e4e8a72ce1e4162458bb19c2869e91d1ecd5957236998268a496a5192a8aa5605ca86528e116214a32470a662721929385d93646c958928605252c2574c48d217212a349922727392f08127e5d92b50c324928711422ec49c9592a4e48da6624a0d69a8730b918c46c9b27ccd04584d254254254b11520c9133214a39164945397208b2e499052a863893a09d494a32ea385154851f))))
(br 94
(k 0 0 0x0)
(br 92
(k 10 29 0x2544f97d4bca089d29a514a393b27e9084d826c95524be9852c24849da6a29e918a3a863348d8a389f49c4852d09aa4e28e908938da0da45a4a29e27c7704d44b8bb1621825289b4cc2bc6684cc8f15e1ec631761fc4d8a553c3349905d34214a5446d04d9ce49d791b227456d7d494aa92a1f4a681329399a24e4e83aa6a52c48cb125e19a4a83d0919322e8c30fa4f83a9164b52b0ab8532ce24654418c4da9628690a4a50426ca718695a7a26a3842864d46313611e20c39c9b156c797b073a6a9f9271bc18c9a89b19a654bc96127a1351bd332ea55452a5606358cb984da662ec919be1f438449d2b09d4fc1261c4a724a2943d85d1329a860863132ae8d48712c648c3189b4f43e93e13ea48b192513a4ac539168f84f9252a41c22a49292a49c14f4d44f92a4fc54a5e13a0953843b897916ae9271352ba8f94d15295808910a25d4309523c634ac97a7a09e92a9592f24649ccd2d4266478b52ba3343594725e0a149ca196727e2d4832761dc9e89b09e96a4845896d0b5334162998c313d2d4850cd4bc16a16a3789b174458992aa1b46692a0da11e11e998fe2d44d94a25e5f47082e93e53c1c45492f2d428e4bc9d8b507aae9122860a6b98c316a9ea4a958a70528b11cc29533286286574b50b53340d29e89f162334458a71322d48312526a26c930a534d1f2464b4c707d1670b3a4a52aba26627cdf1351b25a85486354d2ba5952509f17f494950df29aa284eca6a4a5147d0ae96a9aa96046cb50c19234ad2516c1f42e895aa2388955742468f9be9781126f92a3c84a96556422c11e9592a5889183588f8ba255351232e292a7a2da13f255750ea594aa8a529a4d412b27c4aca926a26c45a5e29d250574cea4a25e9a8ba29cac94d2d40b8a6a4f8bb0d25a82ea4a26c3c8a914e9e8959624e89f92b4b45c408f48c2464794d27aa78c085ada531e8f827a9191e26c8da9e24a73afe2e6ad8a6a722363d93e1251224bc73afe4e44d92a24647cbb2869f84789da7256447d231394bca181325aa46494bb09f25eb889c92549cc70e70b51329c8abace4bc4597123650c23e9c92a13263a6a0b391624a4faa22c43a82e259d8b27649ca195712539d5129ea6850c5a95d544951b2151494b697d15d5653315d0ea50c5886cae29689981ed3316227c50ce753c6c92f4d425ed693516a1d44bd951714cc4bd8d2fa29e4d49faba29eb6ade2ba1069a8b52662551f4accd4648a8ed)
(br 83
(k 8 24 0x1892822c52310627c8ea7e39c4f55f2ae52c3b43b41ecb54f44484fcb51b2335250cd1b2b684a9351471da254299232d48aa92182738b11469586c81e44aa8e708b15541ce608b1296ad89084fd4924230c63ace2c4af93d03d96a55cb513e4b49a87b23a708d315223c588c718695873ab616a6f892a469982552b08f48c508958e226c5b8a953c4cc3349f89b2aa928768066438950671ecb50cd0f6608af0a626c5184b5dc4fd1d28230c58a5624a3352329ea18768449392529a8a89352d43b4669565243b49a8254cd26a3b53d1121da255250792ace112b2bc134668e113a9081f48e88912a4ac3c9211da7091513a1a6578b12a463a3e02d5733062bd3f47c9993a8e99a534ba8a51024944589f96a24aa584995e4b4518c31da958d913309511637d3f2c40b54ac6199a2954313d0b54fc9594b19a2ac6189faae2dc2c44e52b0f628ce74d4638a94648d927)
(k 10 34 0x1272926bcc2a9e18e23c768bb322a196715e16229419554435a3a5a857837aa21829991513e11628622c6b0fa264b108f2d55d05d8712d42c88f15e1151645d9624e8a19353347692d4ac57c5a92729e52447ab61275449983f83f895a664bcb395b29ea48ed19a4ed5d2ca46c3b5290ed484286ae9594744ad152724b5790a7a565149a92125218299816444899574359272c42accd0c11dc132a18c148c7695b5b453c1629094950c9a8d92364ad610c926a2d41435257d23a5743f96d26a29414c11e2a87d13a498448c6608ed2c609d3045a90633451a5603895e2ac60a86545231b238525029817631a865a84796226a6085a8aa1232c47f060a86578ed1c228d2b2369e81923896a29e3b5290c928c3349d0c92c4708c127226a2525649c89919228c591c22861694cd2b2ce4d4908ed1262643b4ab146384528e2da818e4acb52423892926a28c558a516224e50c9a9923b4708c10588b25a93d22a2643c9212524e4a295d1c4708a199229449cc126aec96a4ead23044c9392b6624949452424d4304a315626a588768c95fc528e12259d09e8b12529a871242334768b52863859113f2561929a8890991f4ae893a3a4a42ac63a424f5850632521e450cb12725444c8c90aa0cd5452714a1c4708c15e44ac9389ea6a1c47685599a3242c49f0e728c2f29394a3856d05453f1a4265211435649e87913f3240fa58a6a1625292b112b089a8cd13249c908a51da26a608a196a3852515e5251f05d97f31cb89492462e29a84787d0588af0afaa22251d57411c5d96726a368998fa6086093a23e669274ac768e11b22d51916e2a4aa92a0a892a958ad9211492b625441a5628ca184f8a0a5620c812c447cab04bd25294b38ab0a94f48e8970a910a4a9c206488539c3ea5646c8f87713a578255212dc2c42642055d4ac22d5b28613e3e94909f1943d8850e24942649093525422ca314a1222144f89a8ee49c4095624a524b73342c4ab85d4992ba2bca795524a4cc4092d14a958a31561469a8a914f2dd1909291210a488e116e26438495152638ed09f93e2a449466a922dc769824d821d1913649c708ab1861c427a7096a23c1fc53d27048c992a21749e9821d43e93e12f3343e87b26623cc309f2944d84c89e9825d8710bb384409150bb89993e7091904293e4083390656ca19272d52b08b08b08b20ccd16a19a27c9908b21420d3f2c4182b588c81e51908b1644c9820bb1a4b5099066aa2b4879252464528e2182294bd8a1a463f866a4e27a1f49389d2c52b00d29489d2d48ca5625ca28cd14a2ac5b9c24a89385552720ca1858827a58a661e46325449cab0691c49282e95e30c52a4216a27a2943e8bba5630d3f1562ec668b752450c4cc2c48c9562941763896a095464c113d34d1f12526c464608669161823354f24a1261fca515e2ec618a78e2027a619955fd512be49c7126624cc89251125a89b4ac7098e12f4945742d51d21c5b810ea496323636e9f96a59c2925a8b71dca79474f44b9523b4a1))))))))
(br 138
(br 118
(k 0 0 0x0)
(br 104
(k 8 17 0x9aa3a0bb594c94dd7510e6740babe82eace49cbd11e4d43b8af5d42fd9d4bc14c5088703248f59c9b92914b4d52f21427aae9492a6192a18a095353c5cca989ba6a93a3605d9062fc4bd352e64cd3724254c26c2fc9b93520d6714e16310e9791d11d1920c94bc8eaca236399534dc63a864c88d9350bd2365945da9e49c2652f58424ea48979272f48e9be9884d53714a22c2ba5353746c051a5a2bc5fa6ab897f1710812ed2905d5542baaa8aaa524d4a54bd19)
(k 10 38 0x5442a25a996162a68a88ee11e4096108b25253447a4a1964d826ccb2c24c49f0b52bc61832c9509526c5894d2ec264658b52842c4a509b24a53810658a5e8f8bf28628c8d81969188117e14a26c6589517e1b44087b14627d2f2365884a87d1024cd2926a8ca5638425470972007f2849b8cb0c91c52f15e29ce726a3848b13728c1469194f24e4bca6881494b095723650d2b31403144d927192a689d0b155ccb39c5294309191e4a8a326a46d2b17e47c5ca920a737c6591f26a10a47c5d93d0910ba49c4f51f0948c514e2c8a12864f48d23a4586f8ea06a24e9793a1b410a6593e194b105c48d11f564629432aa5249e9352c43c89d1424749492a25e5f847cc50df5245f9372aa2844c94329402552331448c9b91f2b24ece7102b88bf2c42467392f27c5d8589422949aa324c464864a4a029e468c510a458be99d174409624948ea5e9588c9723852104dc629312aa4751f2a64d49494937c13723e6fa464749893529c37d4d27a2844d834d5d27a1550df3255d262214b08629461464c8314649be2644d8e218a3e93d0c524250a3e136a99354bc15e4c8c34ac26c9184da5e4cc13a958a73144a4a994925e4f44c8d60c51ac5396228c4e9672565e523296624bd9510b22569793d1369b89584592b10e2145198a3889592a13e3144da622463e91f1424d4cb0919be32cb902c269aba484a48c526a55d1f0831ce5197e2aa4ec6591d26a525430419be1f42925544e89526226453c9f12ea3827051d4f1752103faa6b884b14d08b28e1f54f48c8e8a582c9466491f17123a4c4a59214dc9e96726a65811f2c49b9552ce5646489522c4999625c9793d26228c5f98a0519926591f2924d899a56284a18a7172938b70cb2568d97a0b147c28e4d48e8932544192f23223cdf11f1c29289916e50c918a71231c25c8a38a39be244c51270950709864b46991d12648ca123c5e8928b1314538b913250d2b31c14a2e4a3a564d4e90648e14948e95729a50c2568fa5e2dc2c51917228e4bc8e8a73a426a5291a2745a8951965484c54308512325e5c831a3615e5185d8acac610e9195f0ab8c6469270509491ec468af0d251852d432462352f2d415d48ccb05c996bc85a94f58c498de0a350cb09270919961428d98a0b2428a516224ca702fcc528c28cb514914950d1b0a18cb28d831772e412c3d863d7950d732c628e498508cb12609babe5794650d2f22c14619213a5ca5e458b108129d214ac2ee9b82bd1b2464c56b12353c46d4325e1232e55d12f1492c44dcc94f428c978ac81f424c8b236b09592e4584a308b4f55d0852042c2ae94e0a492abb865a5e2054f4ac48d214d44bc64949049a565c8519620b92bc428a316a18453a462569093e1722bc518bf1160fa4bd350de04bc8b4ac4f9492e45f8b7162ae96b14e749ae1162865e85894a49448c27ac59552f4969251924ec2645891d23223c2f624d1d2a46493b4dd1b08d94e958df25e0aa9464bcbd24a8f8a192b26c2945389525613725e1a68f8a546c4f93525608326e978bb12d47c2352b14e919320a18c72423692b07d2a4a512307f0853249528227c469329288d9252823d86493d28253426825a22d2f276528da2823e822c5494a1a43a84d9924282eca0a5e4684d9414d48f0bd0a717a4649e8650be26c264528a71ac1a85488e11a4789b92a918bf2dcb912515d4ac5745c8c90c21bcbc8b391614a2c4a724a8f82954746c5344c85c8af32458a5e7489b853a46324a08a535cdb)))
(br 140
(k 10 33 0x4852325a54c958a11a24a816d53cdb1254bc748d128ab294a1f40c139c958e95646893a09f2646d9452d49e85655d25e5c44e92d24a628cd0b904ec4dd2d234ac86914f27eb89a25545498a2e22ecaa89f1023a8234c52745549925636c26e4ad3b02846d2964bc438a318a52a4632c938e91022746ca4a0c7256495231a25a848c4fca7a766d8a72b22d41b29192f125304a50ea1a45f8993344ace753414d3144a86145c87514e31c950cb09524453996908b718e524c55c453c9f106514484bb1d29192b2aa2fc2ec48c9f26631caa890a3e7387393a18a52862aa64b40c55c450cb926e2ec4f9234844fd4d27a54ca487498e4ac52a5e2465a8cd0cd25648c8f89536cb109794a137256574908e70a6a4a9794a1c43d8b727a47c8d9722542949d19634409526eb88bf11b11b4cc41a5e4e45784191f28c47cc13446585ca5636cb505f96a588e917d29a03d8ce0faab8c714e688be98d1d490a720ab94f2ee29cd106123434459242494658891729caba0af344830da1a29e89d09c9893445488127a1b44e8978e916e16c498cb1ce48c90ae214d3a45b91f11a528512440fa9783a9534dd2b06d0af4bc15e9786d27e46ca512632c2728d8a347c958e75545898a0535234949795d2944d8af14e46c3e8e911a2544e8d119647c990d112f2362e4658b74e4748c113a27c5d9552562c46d8d9132048a3e6287525e5c44f8bb25636c4c8b72952d19a9a824a46c284b10692dc608538c11462dca5334db11a274549351b22d42dc4fc95a4a4bc608a52362645897e236294d109595512b494338912d4cb1d20aba6a4dcd499b25a5fcd109a9222c45285d2aa4957101a4d114a48a922364b55327e1be08a4585514a4d4928af2aa5492b3152905d8334db11a1b6ae895304998af1862645b9422c46c93505b99a47c999270cd364a71522741330e24e813e1125ba7e27e348e72744ac9a9529289284e85911228cb73349c9b22c49789914a3044a8db2fc16d4fc9a95727249424a9f99723c6d87b2fc998991824dc6f92f0bf47c11e28c6097e9589518e48cb507d0bf29412a2849ca8608a52a6e29c2d44e9752344dc691395344b415630d391392fcb394a14aa695713918e59cac8bb2e62351f2644fc9d89ba5a12d27e54c919352762bd370a129c52c9689b9464fd1f0da9852849e97326a4ed3355c47c4fc26e269654b432eb28db2ea8f8c291f2bc595352942bc9b9352d5430a891f2949ea72609a216202c94e16e48c589520da43854850a469e93b26614e95899a6a56449a7e0a72a450c8b1431b4ac89347c1625ba4e4dc9796a2640ee29c4d48724e5340ea24a4cc53a7e5f93d2dc5d4b114624e918aa8588ba8f9b24bc5552b27424e8f893254609960999a20ee4ec4994a654a29251629b83ba6a26a8f83b92a49c639d28e84d48d93b4fc46c30492a5629e9d98a14b49446d351254eca514513f4d52304cd3f2544692b29a48d570b29211212bc4f8a129213e9f8aba56ae8494b5065a4a6292b2aea6a5e15513e5a8bb27227255521027d254d52f4f44ec32c4bc912c21c45b91b1329a87513e5fc958bb2744cc2e44f85b9553149a93d4bca789d25655c94a5a08d96a0992d53909532d3508f2944694508b4b51f12518246c978b705b87126c2dcc50bf26453a4209ea5e4ec8f9332fc62813955c498ee4ed352dc29cc1254cd0a599a0b73345a92b14297a3a708ed)
(br 107
(br 141
(k 10 22 0xa70c508d060ada4d8b90a149c9f13728c51d630cb50d2505b8c527e54426ea08b150c810fa2e45aa922460d214aa98b69271724f8658a7a5a55cc9494b5848d3718250ca7054d4726e5b45b523484a1a922a25a8578fa4a829262862a7218a29e64a862a64d93f2da14150c5185198a1425282994e0c54b48e95e1cd3714304b54f50c4f96526e4fc29ea1aa65b5252e52122c10a91a7a2927482bc62457a92292c383199614e9692a0bdac663cb992332c22caf574a08468c7996196a987b13e051b164fa920304494a5ad0cb5dc428b89b910a5c8bb99217e15628c218bf58ca992327d570cb1464e5270af4dc4e454ccb485250c13a53505398a5ec29ea98c50c525eb1927096aa653c6292709792eb1b5e12d11a25a62aa6cd8cb0508cb26a4b49718226cb186614f25c5b16325a32c5785dc60ac62ee6592d3369e8bb98f2f65b42995b64ca3a6e2fc54d730658cb2f6c0a7a4b4d394914963c2d55b4dc4dcbf14911a32d2f13753c53d2905ed492fc938cb25aa39464580cb9165dcc50fe0a69a92e55c5faa65cc4d8631dc16a3d8cb0e92345189397e15719649c6316c4d8abae64f85f828d492e62e6938cb15e5dca78a492e4595750c4d414919645a6e25c5784586294f1a4bc9350c2142608852fca30de16322c1822bd7728cc794715d1634dc6f0b929e3149709b916cd8c601a4c524e284bf1d2518c11720a53145789a8de3244dcc118d2519b26e538292565531969a84946326e4bca7ac628425eb195317e21856425d5758c234a30472fcc509293d26e51a4e27a3369bae65a81ecbf11649c538a38a4a4a0b52fd5716f574a327e17ea78eb8c614f2fcab8dea192a95853cab9794b429c7485c95e928a512d28266811eb89212a6504ae97208b12353c632e6608871371ec3044953728c2e44594e25c0a690a298494af14153c632e4ab50c5f8528b90b90cd18c18cc10f6a188d2e6182234488a5053889594cd23a9185294111a3343304592a29ca30ab1ccb709c8ac939574b59253047494114e2ac5f87d0c112a204a5292a883f8578c195629543324db)
(br 145
(k 9 23 0x27e3345296e4d5252623a414e4093725e958314989024dc929352525449ea9e0c10a888a0913146ca529283026082c9962bc52aa62246c94e196304b11514bd351511b22c462949286308e908d24a24a9f89fa7a16d3049f8c24bc12d5b52525e50d47094a4a25a6246f53c6ca560958b153c9388ea6e658a325e4e521254042a4a2c5352724bc9f9432545184789b1251b24d44d8810af314648479622963654f0d929ccb09795d24a2845d92a334a34ac748fa0c127a658d928e29c08d28c632bc3146b16d2ec4ea560af13d18a658a5a8e9593710aa98a1a921293149892f26e494a48e210a9f9272545b951055d3113d24a4e411a9893d544cb0cb1345144c42253d292249391725784bd3d2c4428d9254129494952be60cb392f12553d2b4d4b5151057c9aa9e196518fa26c4d52f4ac27a959821821829594e1510948a126c23aab98b3022bd5130442a7e1fc23d8929232c5184a49b4ac25ea493927e18252c63551272ab8850c132c668b91b29aa4a1254fce927c086668468b28c11bca9a9e05b97225a668de5255d27228c3e8609d232412a5c9351765445389f136204388e912e28c52850c8e92a2dc9a89c8da06325a2994b27258c308a788a1723491a60850cb90a13044e4b72a266a4a6d8ed)
(k 10 25 0x4dc18a9893a14f29a4e45b89cb069896d0da4dc29d4322c28c538a1a5e66a4e196053ccb49d6125e50c8b1844bd412ba13649c15e29d6131418a27442a9e25c528b90a394624e26d4b29c29c8f50c3645c94d19aa084dc65aba29ea69414e40b9192294c51262922bd4322d2f4ac2865341ce95a8e0da9b94114d4b4cb24e378ed08f05f8c6ab93d09f038a7eb182e438a7ea58b0b0210a65cad8a35dd351771fc4fc2b84fd4b0de142c18f6172a096e08f2ca5853f16e286a59415b45dc624bb97e4f4d282553f65ca996d59c0b296e9f8a12a64e8950fa28c5d8a55447384fa5e14125ea193f13f2824e4749294d4b894953c4bca9a4213f0c960c5c89312f11e609571964f8adb4628c06493ead90624ca9854cc932c53c27d572e4c08e74d4c982ca4789f15332c9327463ccd2e4528bf16e2a6628a31530a99312145194b27eb298f04fd61296b29266484595b2fa9ca42054ccb4d4b3989254bc9391572e49f9935ac4845c8c950c3244d4a086f14a32c9d14e13a5b85089d544504b527208323c214b516e39c20cbf2a69f9b23a52709f98316e5ac518b908518732c5b8a32d652c54cc94d413a1965caa690813aa994b4849c8c12d6c9864a869382149c8b716a30527192bc9632523a4a4a8e02e53549c951271532e4ada4250cb18e94dc14b0724fca7972b68a31d26246c8c916a1c45f8a98ed2525249c9891d24d82044aa9658cb68a5a9e25a3784aaae3b42bd47153045a8e4a4a78d909f92d254a3aaebb9411554bcbf1cea18196c797204a88b24cb914e28ca1a8e31e5a86cb0639c282cd97e14727439ccd25a0b951c45b1a09d5556f1daa98498e90659722fc8b0da20455cc90b92a6b08d90812e2b489fa42a6a4e2722e422caf0cb0a32bc6c8c90952ae5c89b0a32ec1ec519822d22926052f2ce5b4b1926a585c8bb2ce4bc54d5725c2826c8c113a5f8bb94151c7384aa6e17217255c528e728229c9d17e36468ca998293a6a0a711e2fc578f60b50d2a48cb1924b44a539095484a305c8af1ec77009a4aa5a32c254a10672bca30ee205530810bf1371374b4a333625a4b86589b11a3792a3189b8a493928c2d82e4cb1bc2729b92d12d2fc97897a7eb18524a366c4b89c94f12ea1916102155252a98632c6304519162983789c9821534e4a594666c4b86088b1370ee5c84e8a725c519964998a95a4a05098514a49c5a863d43574d918251d2508f254979212623a40c129c9509f92a146ca96a2d25843b9291612522356d4941d2ae89b24e0e717e54ca3a4e6252509329c9f0498b0a8e4f87714a24ab889b286a09210d90af24e2fd4318239c9f8a1a5e3a41ce93a4a45a560a70a32d4928b6aba514a58a09291624d9214ac9fa6e8e8db)))
(br 118
(k 0 0 0x0)
(br 104
(br 116
(k 8 21 0x538ab92727e5f4c505392725298902102ac8c904c8508ea065594bb03b97629c93aaa2f49d0fa2351d0c50a14754d047c7714e5e86f48408f4dc8f93a4a8a197a5e98252ca8921046882204a311223c1824d93e9883ea5211628c28c7d0f28e89913132429cc30a723e4888d92113e474bf0a308b0bd4dca58c110a2443794e3244792a26e5d83e9529a817e30d3f0c155d1d2362ae9392f05f8c34741dd5724e4bc4ed1b0a14e44291f4dc5754f15d0a34dcbc97a13b23654c9fa6e55c9392910a4bca7939554a88272cb9671392ae9f8a715349cb1a3a3149794f53425e49cbd1869085194d524a5)
(br 143
(k 10 21 0xaa9290214a325e36cbe97a574564754e43245ea4215d4e4909552ca1f4948c92543249d05393125e36c5f9754e427d292d42f549121262524484519922349498a14646c3149fa7218a5a8c113e1be2ae574b39465cc5c494a86306919920c9574b3a621433252113f048a722e68d9314a446d211725ea7a18a50c9789e91b4c490939504528254b89be49c8d82f4df23621d5527236c27c5d89797216aa485b15718e5595b14a15746cc50df2f4738bf58c24255c9f91b0e6c0839892274528124432525a84851b25e6281ce4d8731762497a0c91914a53d17e4bc6d8fa3023029095727e1f417e3ea722724f4491212ec6d8a60ab37c4795717e39c9b8c6a182f5270c62d42d4628de242b38872ae127254c897a238a735a56c324b512114e49cbf121315870bf18a5488da6e0be5582948523c14e9c9ce51855cacaa250c55d390df4fc4f43a8a8a524c4b50b52944e44e58b2c64a4585312f462a469a855d1b25e5542aa6294a26455c2c6519234bc2522149113229d1b2f46f8ae9820851643e84698a0813149112a047aaa48885182264a50938488fa518b90792bc164a70a30a2529312f539062aaa2725f85f8468a528c9109109159c43828d274e43b83b95e0494e4a72f42aa9c95618a2ac5798e2722725184298a608ce24631c16331c4795b1223189514a2bcb91632f45f81acb905faee5e82194a67c31444b0248d430bd14c4d4629560ab90a5e89b9270821a495095294578ab11b1594dc4e5572ce4c4c51b639ca33241672f4a325e26cab91b2e62729193e09baee5e8524bd4c4c084cab250458cc08979729a9769684a85595e14a5e85297e09a0e22ac5a89f2fe7389503589e5fd431311272fd3710e17c22c9c94e59ca313926e49cb093f17606928c5289d27e5f8a718e478ac84f852af64dc27cbd27a36cb3946275570a913205aab22b29a8db5cc7334630e2b2a589e9352625192d27ec184582a2acae65746d8e64b49f9a314c55caeac61312b24d5611575049e9370a54fd230c0ab2664d18cc95926a4fd83173624b1aea1b694826eb89612ba2549a95748c2d54108b36a51848d5d2962fca54e40fa52c96aba02eab2c089e9591cd3f053aca918ac89c8fa9a89f97373c14aa888926a2a429529124294db50cc109d0c2a46438a1a9615931c5e8b52aa2e6ba8548de1575653507359c9504aa4e29ca337d1d)
(k 9 24 0x16130428413a3a8478a129436c7d11a1324a9825e5372aa020d5d304192319462ac1465face31ce70ee29c192304e72722649f91ea1a3a27a47421428c7d12a9c82953923cb5852a9a27460a5209ba868e89c83ea4e4744d9064fc578a72924ec4088529ea18b8a6e234c10c94a44ca6a48415726c4a4bf156a18b911a1434e44a9670bf28c9914e1572be2e54317f2b65cd391554fca50c127448c60a922869e84e9432665cc618518a54a5374b453c9e8c110e1ceab94614328d3714a4fd2909b14317e4dca34d41469a90a0a193f29e4dd391829493213906494659d432f24a4e709ba724c89ba7e8e894a6613528c8e84198221453a4e48428c60a5a5e8909be1352f4b39214bc12353ca72de57c979571434dc8e88e94a23d1b04f54d1374e43b95511e0c939c9c8c70ee29d434741392fca30ee53429c8f4a46f92f2364d4b512731418a12f2f45353926c2f44c85ea362d496992938a78ee2a66391d08ea72738870b51364bc6f81751d26a37c4d52f25a2fe91ace11e1366f98e15626c4193f2924a457d3939d430c90c126a8e84749aa361924b4c503aa3a2d4c156449c8ea7218e2f454417a9aa3652cc929a25aaa8bb11b2644747715120c1cca1a7213550ca69590a34b44a496ae65ac93982146474c35d41924b46093f2668e95524eb385ea5e9b84f839d631be9192924e29a1be5eaaa1be17a27e9a8a35540e6a78a35fd1b08327ea19370484c52342d68d8c4a4e5f4bd4e41322f4c127226e8d85e9be0ea4e4479ce8e94e0b5304629391671824e4a99ce17a39d2d00ba4e92d50cc110a5ac628bd2c29f94f13913d2f44e8b51395349aa4e2729084289b97a4f45a8770a726e4e53f2be2829685d444a6e4b51d0bd53d1b0508bd49c4388d96a4dd2f2fd31)))
(br 98
(k 8 24 0x2823252b083162638772aa4c496a5e0b131c26eae95b2e29791b19a4b52947ca993f03eaba5f53504494f0ea1a44f4a94ac2960ba979524d4969493244bc1f42845d15e54a5e9588da925944ac948da4fc4a4c70ee52863a3e534a0a4a064a8a37c9697118e4fcaa9432929484e48da8ab390668c46d3d57446c41af607b5749b1495c428d2b0ee31d1f2aa9794d26a5e88119615e2c4504c10931ec979c22ae47c09c22a8e2c6589370ea2523052b05ba529c92f2aa3a49d93125a2a45e92a39c4944ec4a55727231c2c4c125a958e906d0b14b492a9246c25e958c70a92924dcb69d24b48d8cb1ce47d3527e13646cbd10225441a460578c92dc9c9772be47c9b88f93f4d43249ca827089a9792c24b4bf9634bc9883d9254ac5395528e90927)
(br 141
(k 9 24 0x1524d4a510e2c49793d13a2e612a4f9371420b74a49892f26a324a92d48e8cd06094a334234528a78498a54dcb90cd4a497866a3a47850c5489d94292a3e12d4ec9782e4a52845891d254db047a3a5244487099a5544693504a4e1172508af162554575351464a92d11d2942849d23e95827e929570a9a4aa38ab85945c90aa38a4a5e1254cd1f4d43352d036952a09c228e55c968a92428e854c51ca89822e4b18b712e929b6274bf09b8b71dc11d29e4b45296e3986f13210a699632fc12f4f4bf47c919352f40bf494ae88d29a5b4b092d2624f4489c22c48e890826e8ea62494b727e304484a516266852a5603b92a22c969610e247c66a6a524335212aa12f47452a564949d1252844944f8bf2e45e936065cbd8bd96d2569489baa214f252b29772ae25262cb697761d430855044997a29eaaa7a0bd4a52d14a28e09c91aa18a7abe08508c4f42f430211a7a35b1655c53d2d2625b8588b90b92344491e0b950c5295116229a461392340f6a79372dc8f94624ccd0a905b85baae668c392327e5ea8619a624564bc8ac9622c25497750c1552f495ac622447879162518519269b81ecbd2fc6fa3a0a682294a1d4ab90a34c579722644a8a923a4a52536c9a94e23a29c5f8b29552145285fa7a035a5a4697b2544d88e96d49451d3513a334e9027a9793728e549c22444c9892b24a4254c94d49d1824fcaa8a11725248f92b16a2f4cb)
(br 142
(k 10 31 0x4d46385489527a54c9993124236c5e93f26c26a8f8af14a26c9e9250fa9184d9121364792b036c9595747d5d16a30c3587091e5844dc388ab1b234c4d8a91c29286d8fa5548f88f136234a28a513a3344aaba22c9e92f2c250c256a1a4a30c5a9333049c89916e508928a31432f45895b01b8bc9434fca912a1622243894a36447a464ac9982f46ca868f89d16a2649c8296254ae89f8f28f97a2dc638b12aa4945494337c4c45a9611124849e8b114254c959c206da462469f9252965b96105ba7e4d43daae12350ca32b64acaf93305b8bd0f228451a469b851a3e2649c99a304a70bd14259c478a749c0b526a0289524a4a09272d43491e51c6da3e4ad251c23240b683aa6a54464a4a57c939b258458a3e4e84acc929424a9a99a13519292a862545e8060c714d4429270fa50cd9071324508a91c21814c49494124e5a8a1898a6a3257d28e9292b2c22945ea3e2549904d51f364648bd24e334528952429c87b04d52719a50c5a8bd1a626c539390da2864d48b47c5489526e54c909461b64fcc115728e4dc9396e5f828d2b06314224e9587713e495710a10b54ac365ad13e6646d024649c53a4a2d42748d0b7325993644c8a135a5c4708c11622c89584ea6258454416e5f8af1322d48b050c9d4bca112b27c4d88d494708c1162ae827495894a5e51d251255b4b093712b4c49eaa604e87112b4c4b50b112b2d4a13646084c4d927c30a27c539b22344c81d4632845444e4b51b42dc274b50b716a1bcbe93226c468ee16e2d4c90368890b216e9793a24c5387d18626c468af0592d48f85b9322849e92722c9597118292a7e04e82fc5449f14e2a8a08b518c3f9120a71948f8b249d2512f2629582e91a15747c7104688947c92a7a6c8e11623043ea6a13f14692823c238890b2554d92621c42fc458a711a5087d26e1121743e8a147c70823e49cbf0ee0fa9f92b11e26c2ca4a564b093527a648b12740f44d4d488b07d5e422d3d1352252512511228c93a565849b84596307d11628e2a95d47d310750aa22ca10a6a564bc4bc5383b97e11c12cb7075284a391f24e25e958b4a7a929371629f9512d4a90549621527092a0a39b29893d4841469c89191f2aa389291922a45897a658528a089aa5a29ca2a3e57c4d426e548bd23e52a564cc1372a4588af0ee59c5e95524a47ca52869792719a274e9)
(k 9 27 0x4f49293559c738a318237ca70a753c9b8a793726c4794348c48c4c8c14ac4943e94d25a4c49e9372fc14e12d2e426e5e49b2dc26ca31be29e17550c9c9652dc50d311354dc6f89f29d232ce56c9992b2f44e84785c8e727e48d431364dc2869189b53423d2b1324e4cd13b0e71426c9411c29289512b2fd210b90b9026a11654ada26c4c831c9b4b425e4595106a174338bb2340dab2822935234c12e4db49423d5d14652803693b2e49488136c69921494708b1294a109695d2564849a9431461f4a52fc1164c94b04b9365184a53909b4bd2d04da5a538968d32fc2da14f26ca12ee2345f8b94b4a2a862860832fca19334bc918b94f421c1ce1622094e514a48bf28c3e93117209b936172a093257499a5e3049ea6a37cbd09a92950c29c265354e436c9797e5146f8c11312849e825ab284c9925c929494738e12542f4a18df1824e83e8a19164cc10a4685d8ab32452a4a14f1362349c942494a08a728c24a509822823889926a24a0558ee388630245251924ad3555c495674bcbf1c26689e89a8990991351d494a4a36c4f42048f2ba2f44c95239c3d8a32a23846097e14636c7094e5aa3e31a2e4908044b9594234c913557429e919370855045f9532764ac26c9505faca4dd6b24270c1983e8c60715ac9ba821342bd3f1891ec5da3e54d3514a28217653c95a6a48d2f2aa5e82fc9aa424dc9992b25aa689091f5149e8cd252274e909a8bba8613547d2f2da928711354ac5b88d02a89d25222c9fa6a25295a6265813d2fc65a523a47393b47d27))))))))))))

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

theorem result : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1.H2 := by
  intro c p hlo hhi w0 w1 hr hb hs h3 h16
  have h1 : 104 ≤ p := hlo
  have h2 : p ≤ 104 := hhi
  have hc : p = 103 + 1 := by omega
  subst hc
  exact one_case (by decide) closed103 (fact_or (redAt hr) (redAt w1)) (fact_or (blueAt hb) (blueAt w0)) hs h3 h16

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1.H2 :=
  OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2.result
