import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Branching certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R2.H4.R1.H4.R1.H2.R1.H2`: the innermost unequal reflection pair
is p = 107, the pairs inside p are folded, and 2 more cell(s) are fixed.

The lane-parallel unit propagation checker on `Nat` bitmasks (`step`, `advance`, `splitLanes`,
`reject3`) and its soundness proof are adapted from the merged `Green14.W_3_15` certificates by
Michael Siebert, from 218 cells and 15 blue terms to 238 cells and 16 blue terms.
The reflection step (`foldM`) reverses every lane.
-/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H2_R1_H2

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
(br 105
(br 140
(k 8 17 0x5f8989712725a96104fa4e10610e4796a31d5116628e4d4a485913e20c4e4930af47c56a2a4c820c8113e26221c564bf32a1394c58113b1362624d4b510415126d532c68e8599310e234826c8513a5282889c91d26a3095e2628d9329680fa5f8af264569150991c44d51b18622479282041aa2308710d2204ac84791308f20c3588999e2261ecb30b21665451d11327c184af4b411e4d8c719e938438cf1264ec578b350412a4bc2bc9daa20b434a722051b2a42764d88313b13a16949caba7222a20c6d2fc52891a260b28d93f11f2ccb1)
(k 8 20 0x1352843c8524a882fd15276554a88921650a127d1527652d692c452c8ea7e9889890a27a2fd2d098a2647c8e9892f25649110d2244d4454508852ba1152c4b54c49693209d12648c5a96263cab93b1222248691d23e4b539048a1a4e4a90b109b4544c53949c274488c546c22aa491f043a2a44d4103024c515564a111547ca893b0455715049d93f525472aa24e4885c49146c13e0b298a2649c918a5a3e2628a8ac8a0a3ea395113128e45d4913146c3aa5a2661425c53127e5550d026d274ec9795b13b23e28d0d28648c45d4b05a8a94b44da36296214ac91f24e2fa9793124646d330b690a0a32cea4a8a0a78b2a4a6217525e428b65642c42cc591a43a842b0215965d1f1492621645a9351522a6d49594b5154e4c1))
(br 99
(k 8 23 0x42c42c48c3397113621d393045691d12228e2b4d14549d92b10d1390ce13952c5b9a220c27260922112b88ad4549e8950f222a8e8938a5464c30b3216474474d12a44348e84e95a6484ac51a3e22c4d91d2762a421650d4727213652d2323a8aa5a021d552569891d15a4c88c966164264690f222408f94e47499946119544af16a4c8610519824581f4a322426647ca325e488ad09b20c0da988c12cc4c4599269c84182549f906598ad06b26c8e8912a41194e4529522323885690222a4493d26a4b44892523a4c54105aa328589984e8910854cc4f4af0f23044bd2315a2a49b06906b2144388d04aa5a9e8550c2514544a291d1454e4a912f304b33242dc5491915a2565544e53129e24c4bd7307948c998428a94f49b0af2722b44884e49b474ae92a2964c4833451b)
(k 8 18 0x369351394c4a31251390b912d4e44d479244a32c644caf09ca625b81469ca5a44cb313916427251a5605ba264bc408b34b458897a1614f09b4e4b1494c91a22e244c28d4b25e2964bcaaa62a0826c2c86944c9c89981294708b2fccba2653c30c8e9361869c824531102284a0a3626a919720579328982e51f11e5649885ca265182051b08744c3889b2cc52cc34642cc2b4989728586185885c43aafe61817eb88b752d132464f824499ae2a083a8438915058d03a96652c8592710b0792bca313150ca89490af14626289a6622668853ca08ea0b43c8a49a261a8e14615e24615b5c44d97e9994b0a346c9909187528c22d3311b26d5f0b88af2464fd4b2b2296a192f30c50c870bf45d39057a7247c584a084fa465982e4b344c5c4c314b34451d0b58cc14542468c89b26633c858d104da7225a51820c898b11225a8b74548e8d11ce8d84d95e49ca9)))
(br 138
(br 134
(br 137
(br 108
(k 6 16 0x15b2c22b65993312653ca1a1e2d44a44cc43d612ca5645a9532dca494317ea593f0b505589f91652c56a1e5c443d472dc62ca597e296a4a6a34c6792f)
(br 144
(k 8 18 0xa094f1523d94311e2acc31472c4498b316e126ad84f885a9629291852d570ab942578aca3e524284284b994a9189151c6cca59732ae4cca905353f5642a5612f2264ae9230932c50f1913122c4be90f18528628433d7d564c0830ca116e2a49105794929456a9aa096a0f21421422dc4f8ab15a3c83a88709b30c559525a8a38af2641accf03c96a1249897e186489462ee5242d450d2305690f535272664c448c3b85f87921c53a8250847cb515615a6185699e54854973181152618b3292949a614243ce504cac25749f8b5a821fc2644cc26c99850b1e534a79434a56114d5049895e5e42fc2e2a08b0abe2c287a52156bc90b55c282578469425482945baae67448874452a52579992f24c40914a4b995615e4190b0d2c785295242826c54a824fc999432ea57450443d895351f058d2315d31aa08a0a9623e699ad29434c0a14fc3387720c4f92748c94b2a28e988e5524c1)
(br 148
(k 7 15 0x15e01dd8f29e5c85cae6264af2c217230c585572a426a5cb0287850ae215f116508a305097e2441161464faae13e998bf505712460852fc2fc16ea089f55c938ab284918504ab9561369184397e17e48c5b8c319caf1412d61429996f24ea4a8e266504a59a60ed85c4b9a9657a8eb085ccb095e9a8b0a820ba9569a88b053ad6a685bab6505811252be07a6a4ca981534ba96d2c2aba1e6085789121e33c2c2af9692fce5)
(k 8 24 0x4c4216398a10a314e47cab92758c618a52fe2fe58c910a49a69885f9722ae2c5472d415358d3116e42ca38b318628e5c82e5312ac2b4bf2462a4af1350a3aae2ae2e54b4c4a691f0b19472ae34d31524534b89495cc918ae9892962a4604578528558870a133d631435744cd4d5248313f47c33cb915f55c1e426ca507f1a62baa58aba662aea3a921a652c605336644cc525316245485085794b16ea387723e5c93e1355c45e563171284246b197251c91504c114b14b5a4e501252bd793122949a9330791c68f8a114314d58c999572e4c107934c046af25c98254844962a09732ea5b4b295d051d233124cc92935162224b2979505612d25650f))))
(br 147
(k 8 16 0x32ce514b304304d3097a965a9470b104f99613ea4a9698832cb2a62be8244988cb52c549291a6b48182285474a4c696348c1825785597e55c719430c134c51c870e352cac8b143c4bc4a49798629655825e5082854d2b5630ad5fcb884bc5ccc315256a5229a58894982394d30c351c5ac5ad472962645592926e56d0f0b28ada925cc5585593e28e879820a1654528609465488792602bca33054704f9826189115a4d8678a686930cb98ab122122c096a15e061b1a5095a2c46097f21e6985a8c728e16ab489125265a4690898897a9a0ad29a25e4cd7f28425e4f8ab2c45249789fa9a909a619614d2b4b519e4b830c528552b432a508b12a24c4b528c65434c56ab24a58d09782b563534949a633c718ab1622bca90528b52365ac949632664c43a9a6b885893343c1426145895117229a4c4538bf18655c55a962629996a15148ca951c2b414a56a426048d9711124c42b4b131d19)
(br 152
(k 8 19 0xb1153604294136439a631c7299613248a5e162162338750cb14351c51caf2e2047a925798f3020b2408892fa9c96a29648a1613915e244ab8cb54d1702d51926e52c2c4659494e4292a394229648a16292699414cc58c658892ae1192c4d30ea2642c5390cb2442c4c71ca8d8a185a8cb4bcc32520e546ca994322e42c9980af52c1d4bf4e448a1611942ca5ad655c4e4a39574bc4f8978cf1961369ca365a9722ae4bc9991714b0a99362e455829228cbf2c22ad5f2bcc0a7229652547122858a49a616327250cd30c8a722e4524a395e244b2a164bc2851b0b355d3709914204197e8595ebe88d9991576241dd791a64a4a4933504c1)
(br 97
(k 8 17 0x8c8979264a421e49a42548a0982182c08729720a734c21e909413024dcc11814bc6050b0b8b02c7843cd312230224521172b294212948428e91a32142859390a5a52608468a121e34c559525784e551119484948a11c6504698584c71825d45f8d32965ac52c51afe91a921421a68f851c16454a824fd431394bc47d1919690897a5225e3948797238c1468c94724a4e45489c8a14845ca16ac82825c90b1ca34d3914729a29e878cb93f23e32ab285595e54897b3228e23e10e4bca39422454314b42d590d35e415a508920391a40ad1a457a4654a920af152509021a69ca4212f28e47cb510a08b21c699770b51169b94212f22c3f843a6e29250469a665486594611f2a4a702d48726e5fca11525d49c8a72bc34c99a1e8c890854a821c69c8c8a9221e578a08ba947296a4a4623e2e4448998671a65049ba9228c9796a24226e51d492ea15251887a8227c448911723321a49b8894bca130563)
(k 8 21 0x16a56c4d90b156244a10a92c42c4a398e918163484a118e2c4a3a4643d331334e44e4e314b46c1712a2859412422969b8ac9562da9989096634cc096a0ad14650829ca126eb189928e918a90c68931569198e43d191b213f0a14cd212a650c52c26631ea59732fc4fcaba6e2d45ba722842452313526ea8a16364167266a38c0a1e91a520f22ac54a8224671852d1729a122a092346cc112f14d25233c182879632ad231261412bd390ab5644a53304bca098246d4f15921e9c8b12cc2bc53cb98b752c498b30b50ee5fa16236394cb05fb0224422427c87887a525094727212921e5091b6441f4b15644e44e4ab19e609b216654413eac9335045094705791b53c9c9332162fc0c25795ab189a95132c878b1464b910b0b3013257891304ab1264646785a9212cc4cc9b48c242a38ad1ca858909a60c72cc2bcab10f22e699574a448ce353ca5)))))
(br 135
(br 104
(br 113
(k 1 0 0x0)
(br 97
(br 87
(k 8 16 0x16b16b26a1565ac2142c9355a45f8f217e63ca28af8bc92515aa796148539022c5587966d212a543054a86a98bc8a09521521165a41f4ad12524224e99952a0ad626a26ac58d20bca8214292850acab593f2a64b51905cca293326a14e43942b58bf4a42a48c95323a182464284a95044d5292ad1312729e5ac9492523e24e57c538690ea2e694a262fd2311928e089a424d5791132a45e491504306294a2a82b48a0a4624ea885e448d6950cb8a222462ad39050aae2ac8c97724e53c889374a44e4a098325299a9614b4d4a1855cbaa3250d4f07957428d2d2c229e2464d49baf212150d695441e51114326e2861ac92a424cc96952152544b0a3a2422422ac328a714320cbca9e29e5f94b4e50b)
(k 8 16 0x21ca1a2242c558538a2a2249d4b0a5a8649c549192468f8274890fa1565688516c2ac6509d165214830910de9684492d17214234891a5247c286a09454449c850c9293728a5092914112951511175222505571472228f8a092949d4b08f995246bc8850a9444cc9891454e493895a5290821c3e8448fe8f85c9522f255c50c5b1e44288312d4a434921065492a964cc55d4525a9489287d0b2a08a08f224a505991452da54942899822fc23ea58a7a1644ce5))
(br 133
(k 8 21 0xc126581284495191774e45c91113523218b26456a7244479183142ab95e1bc3045c88514e1bcb292215e52817e5f4af2c21bc2fd212ae0de888a9142a1a3a0bca861432fc4ea9e13ab68c10a32e450c8f03e91724a4dd4f284af1120b94748712223252821caf11e5b85795212d08727288a861f44898e5583980a3465350b21aca394324a4ccaf19947428c7353c042a9e244af28cb758c2be5181a4444b11825199d2322b45489d0b147428c9108c95e5285baca5cd4f25a15e23a4e8992fc8304e45b8b11912c2444b92bcb18a10af1cc4e8a950c8b)
(br 153
(k 5 15 0x5041a7504b7125143505471325842dc50a52578bf12548c2bd3915245c958c7)
(br 91
(k 7 14 0xa282e4af23a55c2caa39414645052d2560de2852906b1790fa508a08a0a324749f92d08b1229a894ac2578af96524a4b5432ac1222e89f0ce2944285c95e8f857c8c850af2578ab8a32f2949650b595e57c691292148fa420a321c5789110a15e4188b2a513)
(br 85
(k 8 19 0x6045295310e05d09127c96a5215223e4d41e4350fa10e3d93e28e504a18e61575aca3a9e5c855d292fc1722d2b59251e4508a92c41824c89a8992c429e508592be94860945122474a948413a31ea38eea984a47d1291674d4969725e45aca1464af0a792531c5c83222fd1712ed58c72ce08f12e59c6b49c2524454f088a86a293956c134938a1b0aa3809ca358c53c316a29432ceb4947272265250638c997ea18889728e95e23a0962bc5889931cb18b947c077169252a3b1e578939892d64858114e5948fa2606b0ba23caf1222e48f8c29624b4509529181325c9133052b)
(k 7 18 0xa11ec20cc114b2644f95e2a54f07914153c4595b18549cb11672d65c84798e47c2642854f47404c9190d658a8e23255c939611324948f93e578a915a2b694851c872e42f2579290a5a52919820bf1471ec8f95e53a2604d4a0ad25881e47b22e1325889f0991a5232bc9c8ad15224e21c5f8990de5c8919511174441e5412721bcaf8873041bc3d98ea1844cbf22249d2b)))))))
(br 140
(br 137
(br 80
(k 8 21 0x55c2ae64d4b0c660caf8a9ab63385794637c09a95e3592928c188451655c45492d0af56c1cc4b25637cb712b17e1ec6f92605196a4944795751c8b1c62b612721c3dad66989f93509095e5d429a93a8e4fc59535093a9a5a857a52a58b08a393552cc09a731e60d3305babe51cbb8cd66c0a54a57113548429421c668df6054113514f2dcab9530a94a57904d493b02a79290f651cbf88b2dae98302ce95e34d2516526a1412bd47242d785b4b0a6a5c4c79592829982bc9495f4d4a9b16b592d066a4a59455c9392153429d3f29628299af619a534bd96b24e4cc5853f153684a5853ae625aab8a6a4219a94a5661855d470570af1f4528b587d21c539862c45985296e0752bca312725a2cca909f2e4ab)
(k 8 19 0x15205695224a4492b55c9997326a49802834ca9134b98650fa428549020af92616c55887504a586910a4fcb98b2a6a10aa396260438c5345ad352524289326417e2d4599265c85c82acad8a3827d7552d672e4428ad14a16541045a6a2ac9485924ab09712421261734d4b91a60fa5584594e33a5f96219a1063162c9862dc2ac46972204589522ae29c9388708b14b2b65981dc8f17255a8e12754c93264af05c8814d4929570d31c41662e44c8acaf259d615352d))
(br 113
(k 1 0 0x0)
(br 133
(k 8 20 0x25aab88f2ccb18ab0791611841025e55302fd8168ca12ae14651ca5ac620c9b97326616a49851c25ca12fc5c9572cd4f0a12a453cb12bc2e426a2e4999632bca31162945996e13f2664d4a38ac90e1211a54d06f2949b9420a5a6a494968a785ba664fc5483ca4a2e296ab22969b9425d42ae9f8abae651c27e5089a98153cb9ac64949ca42578a595917e4b4b930c28e4fc9685928414b18ca10f22e42c8832bc388181585351355349b8c0a66266929422c24d52d2cc27e294b32a429e508af2c65885482cd612e4b7059057d612da9f93324a4b49b843a6a296256af88724a4dc21d2d5c4674339575345ccc095725a289426199a09f926ac84c95e23cc7)
(k 8 23 0xa9a4e0b88aca5a1469aa564dc5354b24e508bb8a5abe54cc59332e44e496a8e26ea0860496a665f85094f484266509be31cc30949420a147c142a396b26a5058b5642848108b23c518a597e57855817ea68872feada4e4ac54c579335ac49c1475ecb58a7285591275d422cbf0a32ac177564c88bf53494a56484c334c59c4dc55d4f23e4e433a164529421943a84f8fa2ee5f8438f20652e2508a32ea44a9a0a1256c393724e51ca7a666189916e2c414f16b3065dc9992d4aca124251ca098626458af656c0a123d2b2d616c5785a8af27c2bc7b04c8ce5f82b296829cd35ac9b9472844ac54b160f6bd9860a130c63d2712e9985085493530c2a4990de2d65894713e4cca316ea989989494d5c4a08bf14e47c90a962e4cd0668508b9972165564c323ea59810a5b0657ca38af53c28266ab658c45a662acb3))))
(br 146
(br 108
(k 5 10 0xcd13e1590faa084499a5b8154a915a114910b313e5285998210e698c7)
(br 136
(k 7 22 0x31c624b4a162825985f8c10bf42cbc8a91851911821cc54a8a4b42cab25782acb31822fcd315918e58c5f98b49c2452b042c2c88b156a392729e50460d43256ac86997e52c50ce50da02c9821e460c9595a25629e2bcc2a8634ca1565210a1204142858aca5648cbcb320fa0f25043295a4a5890ab18e224729711210af50ca59424a491ad202255934c578a32842862861790e568538ad47c21cb32a4c3)
(br 144
(k 8 14 0x15f16b156a396916b28e5e42bd5150c3054b2722d251cb70b497944c53450969272a19860bf2ac47cc30c35ac668186c5a26a2828a608a2ad62fcbba26a58a38c294313259cab49c34d3956451c304ab14330c22630ca7ab22c815950c638b32bcad0ee23e699524e54122e2e6514284a28bf3349c9650a2ab20a15147913215928a5e4b09422c832a7228a53cb11590ee104a90a314530cad2bc50c51450ca1564b2851454a86a693924d0b0c319a5344c8638296ac94261ae65952b)
(k 8 22 0xa318529ea1830a166ab8a15648911f0b2b881d443857d1f514890a61dca90a94b41e45495e898578a948c2cc4cc51c51d5929e142a5ae612b564a58e51524899d17e504c30ee18649854aae0a92bc03eb1a2b2bb9615c430c693042ac6095e15730c592842965785842dda35c4c28a90d22b4c32442bc9344d2915702e669ae2948813046194a0d32242e64ac55c57173161186504abae252cc10b99525989597e508548b31460ee6995e0de49a5214b18eb98af5a450c54c284c328e2bcab9814a5592166686090b04ad732466052930c284618812955109307725a10b204195332465781948113a10b2bccd6645488f84b5593344896d28a1dc8930456a721520a930cc5a262bc5fa4e2160a1304cd122294b1850a2649ca89320ab1661f5a90654e4b1))))
(br 92
(br 188
(k 8 19 0x2cc958c311753c50d1d08ea460a5a9e5352323e26a0594d43b9562cc548af943246969570a130c48c186548b32ea4d48947d13305410a7a4652cac937186a882ce2fc548df48cb995753c55cc312352c28cb31570a12bc5f82dd570a7b029a9562cc4acc313524c15656d4f4b4157304a914209a6687d03a0bf614450cd7042ca82899374a471845d3533a0268cd4e56120404095e9aa72c082aea7a72a889ba5a1c429e4b5392a256cab92326e58c95982284aca161461412cd231c612b21cc30b54b494896ab237c0f60b2558bf2164dc49a9e2cc7192927247caf02eeb59462ad232b221c48c9ca164dd1d4445041412ac3c8ad1425ba6a37c26aac9132cc5051111d4e4d9)
(br 182
(k 7 20 0x2968fa462a2858a58a182cd4f4d45d5992b68589a8cd48c2b691a3e2669b846952578a294f2b255855a562b24ac2cc8155c13f0c14ad1f2ae5455930d391422e624c9b95709b933284c30ee2bc53c5f9670a32bc66a4638d29047ca2b166197515915c9195f0a92dc4acdf09f15647caf0bf24c52cb31c618228a4e54342d1102dc2845f91f29e60843966aca6a58c4d51d19a44419a958b34a4d9)
(br 108
(k 6 15 0xb32721169a90e17e4ac284b32463a89c855d592ee2fc9c889a3e9a84ba9e226959372465585b8c11564ac4f89717e5dc9f9374a41425999a21610e2dc4b9112ac3a93723e4ad63)
(k 8 25 0x2a49a95e899370654cc152195131234cd2d13523e564c3055a5aab8e3305412164ac499510c588f42c5cc2d22d226a864b50b6d415626a56286918c30c3296514bb9471b548d1f12d022ecfa1630d8125aa791f14f59ca58958caa6633285ab232853d0b26e59c8f92b18656a722261354b4c09730c11bcab86692659828eb395316e16ec09570ee0d44985791e2fd13166474ab0b331661859a6e38c26a38d8b4ad291592ae4b421c608912b255ca582ba308ca08a5184d11a704194c144c8e8cd0772a42cd850a924d2912d4dc0b2598a31ca48c5494547c565431574ac0871be9a881194504750592d4c31c642c1669194b1526155128411f23a6196a14f14f58ca31be316598a914351461861a961be58a4638c52ca293742d11))))
(br 62
(k 2 3 0x284728d9)
(br 86
(k 8 19 0xd316a39a2617e438b718e18e588910b5514256564d31ca6184dc4589d2cc4a45a92330c718ac8a552c116619220a118655c5ba9e8595e90ac25049c814f26e5098650c9c8c75cc38c5baae1a611a2d22524690b2bc24cd330c2ae5796e13730c5998e9082964dd210a14ac4794314d44ca0ac2b281ec1a6579422d48e9415851f2a42442fc7b02448b05ad6111f62caf16a43a866182a45091f30c5b0b50438b124263a865582a4af23a294448c71625988e89085797928461a861528f8a2962698918ac9235849ca1638c2425a99b1a649c4b8b14ad11091022c90ac24fca191f2565b8d344cd9)
(br 108
(k 5 13 0xf65b90b246598970a78ce3985993e2a62ee8997e22c1ccab0ae9351523351324451cd3)
(br 136
(k 6 15 0x11d2464a49b8528ab53c5b8910b728a858e325627e48491830a31ab2144a39452463492d26e2241a444ad22464ac29e224a0ab228d3f14b65ca914f4a4c3)
(br 144
(k 8 23 0x348ac9522650b53c9b89f815f4d4698af12251c3aab245c8eb0a3482f285a7e548ce932a1929046857a521644c8a953d2314726a2d2ce8cea52898669590af614bf1c6085a7e23ca91324a419a8592961403a9fa264dc42d4514a958558b192326a85885a9655c51c2165355930c735231851a69a9370ad94b44c5491d30a94829454a5210a2d4992b2da882216216ac8b9a5226429d230c32ad2b1c62b250c5643a91d14b3344fc4752344c9926e1329584c91d5a40a351d1309e4ac48d4f23a9497e268c09650b315e2be252578d223e1a59912b2521c8c091f2ca664ab9352864fd8b44c4ac2c8a1a164dccd0590d28e80a544c348914a54716e4d49bad20a38b523a4392b1262ac918c0a525a42bcbf44c15ecc9292d20af2fc5ab024754f26465)
(k 8 25 0xce99a504ab9863d94b116246ad8618b3296578771c619a25a619231c625a5796b53c334aba56549814a41529495629ea88b70ca2d45f88984499a166135266a094729a1c62829a94725a5351f30c8589a9752666545492d1225351313326a6692b56434899019ac6952152ce84b5531732aea3ae24d5130911135c4618ca1131569a9570a94b54f30a4dd290a92664dc51c4a53f5c4a594323e53c2c9851ca12b2d6898bf2b233485a6a6656d0328e323e4ad592da10466869112265630505854cc9192b2daa28a5aa2608b1))))))))))
(br 133
(br 140
(br 86
(k 6 20 0x50a2605790e13544d81284188508c215e3c8598e2142409511a444844d212a24c8265130b462c90810e5189a95e5085094d0ea908891a41a45911e0b4c32d42a8409672e43e8a5)
(br 102
(k 8 22 0x5fc8d8b52845889911228c2c430ca129c7184c97e08912e2c43a89904e278630d627e2c8570ce6584bcbf59c5b84fcb314d2c4548a68cb13f2c4830832dc1664b43c89b0b629ca1135152578cb1810af58cac85795232c673121465890e1964b42d04c48d30c2422a4c30f64182a4c594220c3e94611a20c9b0f2106588b718e2fc31ccb1443a8a893108a5c8598288c31160b64395f284065986288998338e64395f2848302844393120c3e95e63c5395f2ae1065996233a3a8c7164146339210da16499813c9b0da2a44584d8671645c84b10e5789198e0ee6585f9064ca8e0511ac5983287d20c2bd310ea0752bc9897325a32c990992e62c42c4989960b32c55725a2c8b94e422658c9fa5a26a09732cb918629c5895f6ac4b4590a325a2a5790a394612e65843a665098f0fa142b982c46b0fa38c28cb91960a330c548991722c4a155d2b)
(k 8 20 0xa385f93f2965792d165391861325282cc2649b4e46189794a4ac498cb19c19c8909c97e25c43962988b582c95e2944bca9a2616e2c454a9e62424c57889942a684c4af46c21cc313315725eac8c4957172604589232d629a9a92f44c07553c485132e25081d5331c4589362264bca51210ea5c45908995925e4d4a11713224d54d0b92a41686147514a55d211592422c8a8956618524af9a71215342fca6a6a89833ae289a83aa5e52c730b25082d14a618ce132714c4971041224a884c92f59416e508af2be4185c4a11d42658f1722c46542648732c968ab4c5470a895e2dc6188f052c329325788910e60426ccb25a30c5ca629c8908908e316e458bf25e1165c8b103a9422e4a38a705b9424b53116b4cc38c6186755ca30b7010aca5e4989461329999116289816eb58b10cb4bd3125c264c74acb5)))
(br 145
(k 8 22 0x52a564cc5356312e0a597e4c841ad26681d454a9e2929f9352f250caf09faf24cd1d484488e50c08e528a4746385a8c32a448a422c4ad050a92018c9b96a2cc55a9232ca11525786393624461a2229e5148e89922615a39466942b68638fa1ca0b529461a9209b5245296223ab091319a448618518974ac1635249594330c558992264446694551c5256d12239417522661a9253c488cd224c10b5a9231c9b828549514d904dc979822b4b19472a20ad2d5115144ac4894753c59c59d792725a4b6a3a2c42ace51371ca53ca392b33419a4dd3915f2c64aca3a8a26e8e94f222b082cd490b0a925f89ba726c9132e415eb194718e39466815e66982149305451322a4588ad4e4514d9226928143484a7a8e057a8e4198628e48828ca74acb393727231cc10890fa2921674fc9989b264bf1492c49085f8b10d24859147452458cc3394d1)
(br 150
(br 146
(k 7 19 0x913442fc9912e564958a1152222618e50b796718e55d491311643a8a92220a593631c57a621126184d8b2345390469861c42c8cd1a22049105f9434e4a49110ea27226cc30a3ab2488d15dc31d2b30414910223c8908d30cc113129430c478912742c82ad311c44c8988592bc2fca10af4442e24e4998912ce989a214225ca958c1534c4b4959152b18e5122898d9)
(br 50
(k 7 19 0x2e40bf524c358c58c9593711d14a2ac60a92688cd2b20205432fc8891b0b2972525670b95642e2889421492e4ae97152cb51592642bcc194b18611b2aca5344222625712722040c32ce438bf09b28d71061a9659c6b4bf2b2a4851922448a592b0458e6946409332fcac9722362b2449613522655d051a7230c244b91426898217212250823a5c9990b22249997e1462cd612e25a4508c318e24481335310cd0a50b8ac2575310a3564ab982898d9)
(k 8 19 0xd11792928e814b5c4a48a5ac6448590e251c5f9825a42448e9720a494b174a38b9304d14c41829899a034982a48b944c6c8888d1020cc128ca391105849b224bf05f96a5ca6226266868a263641829c91126e36419a5a4b09725742e48115d1434aca39393053109aa72365490590585394c4bf1521e4509a21a272b6a1a8ac9492ee05958d7923a364474d10e544c19a5c8a11696b427260a92102888b09a2988524b90cd22247457ac63642fcd10c10c1142518a98a13344acb54c4292688bf16a565137344ac22295a62334728b928e04ba625c8bf2922a2524989a23651d05b9a2264598bf16a2e5136744d)))
(br 155
(k 8 17 0x508558e32a628ea493306686097e2d4af4e4ce86096628e888d953c0c199625d2b2a2a78b9854d790cd1f4152524b51622bcb306b25c48a9e9c832cd92b4729721722fc444a11352acc309c8a38b6a9255cc12a2272889852e44e525125222b88a10c5a6631d2b0b52b427ea48a12e21e48891b14a6ca8a1321430bf52ca48972744c8644344bf0cec782ca9225cb125e9c88d0a48b590e3444444fc344c72665797e29258859a5e9c9822840b95b4112b5a96a497105c4a9982a58b9444389831392c45084dace4bcb50c12e216a5c99a031d331112cc8759c3454b0a11432c4af14b4bc6684ccc106729618e448b9294bf51d31027e5582bd392c2444bf2c53115a1674c4444b109f9622e42e4af2aea485c95a2d650d6d14927e2bc4c8c89729c96a5d425c419ca08759c589852f254858949032d8f5f4889492fcd116904ba72194b93351d)
(br 165
(k 8 16 0x1420c1ab25fd211b25689114a33416626aa19494e4b912144ca38a785c95d048936b8a2232e0915c5114e453c2e4892e20592e45b8b12e259c9b0e216e50a9215e51d854c44844d5492da27e4d4344911ca14656a9e0b9524569472c2a2853d351a28b829ebc8e52b24d4b90af3451b09aa9255cb0a2615e31c1869c94f14944d430a151c30cad1b2395251711110891324882bd2551cc10b709918f2e4af0ee2153905b8a351c4442f31c3042dc8317716463868ae271cb3a929895624a3446c82ca90a4a15e988d151c65c52412118c8897d1494fcaf1f531197224668c3061a62088abe988c31d45594d22e4cc9a89a93150cb90af11103198ebe8852d25253110e18e4d8c3345391212222e42acd92b4bf)
(k 8 16 0x5a89c92b242275430ce0a12d52f0930b92844d88b982214a32e60474872d43389d1461f48b4441265192e10611d2722729fa6220c5696a1422b42d450d394c5211431069295e1594c4b49390a1494588ad0af2e42e49c9a21434c4934cc28404d15eb0932908792722241028e84d91d4c49792b2e42bd250b924ccd0b6a3a14347549136334929b215e26422549133045a72264518a1ad213f07550d391f4af14a2864cd2b0a4a722fa689610654445aa3a9889794751406550ca9a629288895a334c7))))))
(br 136
(br 152
(k 6 17 0x2dc4b4638a315e8d865a6e30c09d30c5889325e9b9172fc30c9382254b2b24b49b8d12728d94323e45cab16a2cc9584a55323652c60852a56698b9)
(k 8 20 0x2b427e5088d894a4645caf25aa7861ab21c444825eb08c3284a191f5149389185088b8ad38d270919423e85095930c0e528527272304568b51232a452ca516221c890939c648d455245fc5a56329e1965149112f23e4d9530af38c2c457a4617e2bd592561c617e95a4e16348c8f92f0a54b45f92b1a62a4c31272852500fe5fa465086995a8e85f87286197e30455a4e1433949395e142a28c723a688a386fa9e23a18b51495851aa24a54f27291851438d2f58c95858a72272bc8c315149c9491d4dc4742fc229652c2544ac8815e4a296a2361614bc8e93953c93a824b416aa286c8b3a72a792728e2da95a9612b12f2824a4b19166c937236272a5822c959b2b093f24e1562d4918bf28e4ac9c9822bd431392b2504a2a3e34438c1866f85f9462a52b16a32ca0923524b9))
(br 137
(br 150
(k 5 17 0xbf172264559493222a46c9811021b250806112294972284e52fe4acb191d58424559262304a0919)
(br 140
(k 6 15 0x16a4bcbb85a8ee21c5b834c9f1562a4688b916e16a5787d58c2ae2aea696a24c685491a295827c9594918625693a9a564bf895a4616e2624f94d504df0a693e1869592926a2ac679535c4a38ad)
(br 105
(k 7 17 0x59c4bc55ac624295ac23948e9472842e6509121429491f028a1d48725e0f66794216633c5f92b11241ac26c814e9599e4744ad251ca152484588cf1824f8729122d21669092919a2fc3648919e27c92a8e30c1dc72a46a48a08929b23e82acb517e2cc618b12b42c531)
(br 145
(k 6 16 0x5c83e8ad1022c4a192929a2a45c8b55242862f64fca5830d432fc6792b524524b995d4a4e51491c633cb18a724eb592f156688a687296928e6a4b187d14a3354928a5952517f1774ac8e96328e4946892958452541)
(br 160
(k 8 26 0x1c627ca13042c2568938c119e4bcbc8810a11e420c8958c3896a4842d4a915651c8e8910fa2c49484d49095a164548b11820605492cca28559226781565144d4c12456109a9224a5bd1495644bd63041604214a52dc5ad1d0852c42c26799a5082422b4b72b23354918219e978896442c4475496141222cc8e9424bd79021ca125e164c88cf51cc285b94b19e46c458ab2b4bc85ba3a5a854c5b8cf5244742dd612b4bf11d28e54c5985691d33c7d3643644cc3b88f95a364488c12d494828d432fc2dd1d011c8730a598cf51c051364ad09115a58c16e6ca6ab089f1294748d8244d95e4939565c8364bf0a11562b49385b9161b2548af146335633525c4163284c29b24897f13e51d250a10194a1644b094924ab187723e68931)
(k 8 18 0x989566092f23a494568186a39354c4979725ec998304a14ac2acb11310c1524bd8ad24a4ac408b113290839451cc12ac4c8a12f656c959334a456c9b0a10b904593f524a14744185585590e2c2284598ab2dcad24a2564752f3641bc4d89aab65ecd10ab1291270e54a48f9565ac2e5531494d4c10cf15a0ad5c45256123647c9f867a56256928b8aa6559b20ad1b29a830557286a4891162149565612d4186948cf2d6284a99a21822be5f93518627c688b548459c998b0ada55cce97924a34455d2953428a11694935364928bf1a2a385589289497e5788310a2348f9491424d46797b4c54b))))))
(br 140
(k 8 31 0x5785ad3300ee26cbf116164a111e584284b91020fa908ab37ca58a32ee31d2b12b0b917e28c90ac64f8891a22a4c314a05ca926f8c725a33cb59770b554c2925f92925e504518ab51c2e45893e1534ad8b12b2968f85788f8d116a618b91d4b3a4e2661c64cc504a595326630d2f2e44cd7119634c2c2484448672a2458b703a9425c87d10e959471322c4a7830c90a562e4c09512822c4b389f49d590979232841866fac6564242b194b47c5291b20c9c84bd2b12f55cc09591574a4a08af4c41429184852330c47cd317238c6589c89f56ca994b23616a03f30c9487111238d492e6294638b717223e588b592f1c63b87189b12e294678c716e2e45891b146ab89325a32d2b152668ad)
(br 104
(k 7 22 0x2753714a0a58cf4c4a688729e4bd3712e296958bd93749c2e5410a51312e4938af1869699609732ca30969722b458a36728a90a5ac62fc4b91b1462e4588cb28a474a7a462ac27223e15693a9608758c26661a5650858d4b2562e8a592b0f2ba846c54d270ab4ad4b1ac12b33c8ba4e4e4a325e718718a348c988bf3042fcc7)
(br 152
(k 7 25 0x15715e4e45a92d46ca58122968bf23e558af2fa236af85fa864dc46cab943256a5818524465a8245ce515e4ac978bf26e0e6a58518cb50ca101365ba821269694b15e8d8bf12d4ac9711a2d4b913219646cb112725652cc316614325652ca09592ca32ca49626993314b0a134c598cb2664dd21)
(br 108
(br 92
(k 8 19 0x871813629c850c959374d4a589ba5e15926ab189fa9e4e499854a3e2b5412bab084e42fcad2da57d611612821e54b2b26a43ea8a1632b2b084bc812c22aca0a72c88c8a3a0cb8d6a78a314f3348f92b48c14b4d49f23a0af9025fa7248c05fac6daa861f49f89a95a15229e9aa7215a152a7a3612e91815654a3a4d4ac93947c2464bd4f0bba9e46d1d6654114526a48c8e82fd5957d2b079139514508a297e52c66a6ebc823a9597e51c14347575306514ac94b23666cc68b394748c99a8228e9bb0a0af8c293950c3e9672fca39695649b91d28a50491a5217928658c589564fc8f95326610e33c52c9f3060cf2be3052b4a49f9532665f857d2b2a61d4514ad4dc9c85094f51c0c2ab24393751c948acac6a0855c19d1f504589912724acb4a3a2fe162a3833d473342c2a7a560fa568b1ad62d66444dd2b5142c53905992e51d1d48d49)
(k 8 19 0x95b1a1234ad4909f29248d7f0a6b22684979590a5a9a5052158cb8897937246d482b5211022844957f2e2bc8cc95929244947050c752ae1f44b93516747d410588b5966698b72ae58c1622865ba82c3823abe5fca102ac7757c9f8cf2a653c57c285774ac4d97e26a17e909572724ac5296a09f9468f94317e4e4c892b224b48484588c75ac5f89b0e691a3a1a60a1942183284d31022251d2d2a492526e52d6d2c217e132234918a08b510411a5f8b30592d48124211a3e8b15240fa0ce25e43894a6e5f93e2d44dd230535492e254cbf16ab6821cb19232fc9f883122b085aa8e17e17ea58a090648c9287b33c2d44f9252942fc5a91b28c48ca91be13727c21c4bc672465b49ba8e47428eb091d4a4b3284cd))
(br 92
(k 8 21 0x1822855928a958af24e5f9732d224448cad2c608ea3e5e449855a92918c326632c8da722d24e42721be95951514268e515abc99d30a2564e5610df19a2c5491862362451d0df2723045889592f15e508b353c5b5274dc30458422cc12fc549532462ae978b706321c48ca992e16a518a4aa22b4304a89222c60c2b09912362443b95127c49c569232bc9ca961c64dc5589115e24c658a7865ada525230a491a055b22a788d2b2488a7ac2a582fcdf19a51c558a494748ca14a40cb4a4409ca1cac08912a20a5ac2284a3a524759d0949caa48959811225a86d4534a18ca5452b33a60a5a2520aca5e5a9450ad524e323609fa3e4b5591ca4a41ca9492f53ca291d5e450d390669ca475231494cd41)
(k 8 29 0x1c52524e2bc106968aca3e11229466a922924b42c9851571c4b692923e215270c32bc49579149584c10928af12530c9398211f3044494a3e838c38cab0c34b44498248c6692204499a5845286530412292a4e4c8224969825481a47917e0e6208df13a21c4d8b18df24e528958c351412b2d5590a4a56a28524df21d850c35e45849195e2442565145291724627c72a4e2ccb085243388352c5192f30c4489912215930d790a498646caf3043e9510c112256445c3052b24ea2a52043986674a8949122b092924e54852c97a8a4a4548b194530cac82952326e26ca693522e2bc8f85f8c12ea28d2912b56454a9251c7289112929656472a4e5456d24a334a10651125891d0718c3266608a91a62c46142969591725e52472a9e56429661ac61964ad2724a5084ad49475210bfa462b2484a793308b4ac9798614252861847c909864cc8da9648c1054124a32c638d349c5894523a4a4ad)))))))))))
(br 140
(br 111
(br 137
(br 89
(k 7 18 0x1421425b8931612e252c4185b85795219c419174cc5652d0950b29889187526288819cc305734c815540fa418a72e24c8891622e4184989211212964cc96942262888509122c6274b112f2664b45b9724f8918a4a2e24c5ec6f186224548b7099ad65f8339172d42bcb94742ae2dd3b2964f4a08a093b4cd0f)
(br 97
(k 8 18 0x8f48c0b6a825247b56c55c91a7657c979420f6c28123284af16e254504a312725a484918f22047b16aa6891a220f210e48ca11234ec4d95f10614b43cc882847b12a2c8cd534a9111246b48ad93b116057a765645494d32460d2b15b23c7b12748c24c8323a9f89d82854d13b2bc3354110f28c7b25e1c449d230f21812bc8123a44412a27e668f660449d2315b26c4fd1d2a4510a48812842349195226c4a89f2e416d0c4bf857d2b164b89a132e16a4ad332843425c4a132e4091d13e4f531)
(k 8 20 0x3d8668ad857d8d25a5bc57c36a4255d3b1275ac1b52f031224c929c2241987b2dc22c27e9192f08b2842d9923168e97e0bf1ec44a1e09fab64b5552c62aa4588ead652c5ac2aaa594d45c59488a4609697a5623a8794607b1233249315e1265b8b50a68f24cc5a9232e41ed3127c254548bf1322be4993f25e45c4589f94b48c83058a4220c8892b2660224bf56d2b2422b62fc44a5a1129e844aee8b91d0ada2eb48534331129d81725bad6988a693b02c4a13248e88314d0b6b3840ad224e9891297824d4d12b3341e55b12f2fc3a91d1064c46d26c16a4ac870a129c9d8cd13b23a5887b08945c2c49f1172bc29c4f8cd15e2aa8ba461620b526643a7614e9189d88713e57917324d3)))
(br 109
(k 6 20 0x26c1a64d92f21e234449664fd3b09b1260b11122349c95145c25c932cc284a309313e20c4ecb129c4a48ba9213326ead93b2bc4ed2b0b111a5b99a2562551d0952045f851d2b30c2bc99)
(br 113
(k 7 16 0x4bc0f626cb90bf2bc5a8b751c16b28c55cbf24e5ca56050a5e2bcb393d26615e9197225e439212b22624d93e16a4185b851d2b18356d2727a12751d3112752c1565ad2b47c2a5591732962acafa7612751d331a72562965aaaa0b552c2dca3a562c6999060ce2423a92b24e9184c52b27cc3)
(br 105
(k 8 21 0x4c43591f2b22ac8b85f92f1662ac8b9361426483a8c90b319c3b9370b34cca392f2560b113a162508f645c3c8952bc2b8a70599323184d9260b11644d8991420b22cc892d44bc444b328e9883251725e43c874ec2769795910e2bc22cbf0bf4ac2bc790a320421cb511708fa2e26c11f2cc7d1263d8972629d86910e4ac5a89597e2bc1f4c18b348cb14741b42bc312e25443d89d8a226c3087111228c4f8a58570af1ec8792b12b21c5389328430a4485f1665a84281ec7d04d8fa9590f09a25d3b03b93648c3d97316627c591262bc256538449368f85389b0f25441dd211123884f890a5628eb882ca1e509620fa284428af0f61622852311e0be5a8831362721b489324cd07b25e3248789fa561022769092f0b5156648bf077156164950c917d231311462bc408648f61475dc5f89510291879144c3)
(br 97
(br 100
(k 7 15 0x13b0a13344ec6682845b12b2ad2708b1562dc5c89b2fc7b0ab5dc08f1429da7e8f90f0b94bc47c97ac614f4ac6d52752c2769388f1722dca3a6603896a478ab13a2a44842a4670b24ec408548ee0a6a8e9095e2aca117231d23)
(br 92
(k 6 11 0x3d826d2b25e338408b54c42ac548954742a50f0b72cc11e33a460b50312852b09b19c48ca91662768787a1422cc9f)
(br 64
(k 5 11 0x25657c978a2988878f621e2e62fa760a22421a43e8a309f4bd4712b1dd230548be43942067284b3)
(br 60
(k 6 13 0xb213b1ec3b88515e1d42f88f9234843889d9234449513319a53c9d8b696307d49c908a38431a466a4611625449c918a79274ac544695b40b23399a2da4189da1e3d94205948c16491a3a26c51)
(k 8 20 0x754fc1bd2325423e9190625e2aa2c92913129616ab8a760b29182c92d4843b811d4716e4843b87210e5482884844585951c4996348c978ce156312a392927c48c24652d472be53c9f8cd2c659c9792d4c42f90643ca10951524ec8f87121e8884bc3094b19c0b69d84cca123a9789d041a968788b2dc43cc704bc674cc468e211a2752313b2961c5112cc17c1ed2309194d0874ed4704ed3151c485231d4a121e3484a92327e14f254830a585255b61caba9e6bcd09850b721e9d8334abada3065b855a769f85b88758c4843d8a592f1211cc4e96e2d41ecbf06f1062ac998a31632fc5f05f33531033a7e0f6bd898a9691860ca695b15b2e663c4ea9219aa38a58ae27e52cb2911684999311ed272852b)))))
(k 8 18 0x9b17e27e2c4a885533427c730bf26428416d3b22e5c84ecb74c42e44fc638b15d44388e97e4840968e89f28c2fc9d9ad326485310bf13641a5619a1513349b1854eca796929a4fcbb88712b4c4b1851a4ea584751727220c4f8932bc1322545889f1061925095e2d4548c70b111104b52c648af1b4508bf27a15e4a8a92e413e07a2524f9171392ad1111159451c98a3e5c8751060af474b50b928413253cb926249c578a12c42645491f11f2c45099a19a6394609f99aaa85c92122298866a760a912647ccd26209925c4f9729c8508af20c19a5053f2624e425d5113b31d1d2cd23))))))
(br 105
(br 135
(br 102
(br 89
(k 7 18 0x871330be921142a38ba88a0ceab85082f65c294294cb8891fcad88f1529b84e8a52c53b11327c7b0ab8508ce3daa61ac07527c6726e8d846ca11462244ec4392a23cdb05085b2424f94e08918c19cb11b65cc3581fca389529a4e53b1472a4358f638c4ed3314632e36c5186b58d17)
(br 95
(k 7 13 0x4982bc5121c3584383da8e308b08e20e2a989093e45c99038830a7607d4ed210a545c995c4a086153b24a08a3592116913b0769a9122f6a6863444a76898ba92d2426152b16b2fe21cab80bc1e8438b23d8b54ec16d0c57130a53489146ad826662d471ec24d2b2a628c4ec1d91325628cc34fca1)
(br 97
(k 7 17 0x929352840579069995707644ca989314617ca10934ad3f02c8f627c5a91e36e49cba93f29c2a41ec5798323e29c2d91313e50819c7b54c54c5f054c5194e4e4ba89519223c894ac6da9a2ae26647c96a564ec11e508f6224a5)
(k 8 22 0xf24387f04b2362769586b2d46d8e70932b645c388a102b8872c4a38e706d2428b855cb109c224430b12854d036a9a28824cb49622428b94a0470ac1c421cb146d3f29c162369170b128e448db14a5181dc9310e3d8224930ea1bc4c91e0a0a36484a394a0f61421ed4d15756c2848d94a2ae4985d4a147cb111e4f8534a913e1265084f9620da0da588a929cc91c607386f1b48f0a21648f8a10be1ec95061030a764c8e72a636ca0827ca508d94a908db08613b2953f09350424c4c8a51a42f92a14a3c821c591ce0ada763da42504c904ec8b8b514a2768da422a46d29c24cb11c613321c738db13e10e26655c51d3f24e9d91b12d1524fd5315b36c2a4e722e15731a67cbaa7636c4ed1b13b48451d355dc56c1775c53b16151c548b22e2c292122e4d5690cb9521e4318651b627c3e88988f1972752114a2141f5355347b284af))))
(br 90
(k 8 20 0x13b0348b34ecb585f44c06d44c5f8a118e2ee2fa769f90e05f1b69f8428e317e102538da10aa68439171b6598648a795313e36cb3162475392bc0ee559122ea25644c4382b88725650a7e08718e9f95261821c9e94725a44ca09122bc10d2aa9d8ac912439530a130c1b4af5348ea4e2762fc9395b0ad90e9586f1161ac4f9530bf45c2a53d11728c54c998c5a5646cb58b5a2e53c0b12c2499424f4aa8b322e1024c8a911e9daa214e164ab0498b311e55c21d2b0592ad3b13e45c8da420bb90e9d96b13e898a68bf27623c448ab30c0b24c826a420b24084091244447c4cd172c46184788b08512d664c998124e27e62cacae24848fa762661168b93e27616215aa6116ad823d5310e44c18cc31ac24c8992146ca15d4a5)
(br 144
(br 84
(k 7 15 0x5784fd590d2a3823d4707b47c4a8a712649d3b0b08f611e4aca513b2ac8d98e15e10e639620874ec12a9da7e2768984ec10257a9a3d94229cc300364393916255d470af2ae17857a3e15e53a762ac379661572cc166b2a8e73917)
(k 8 18 0x10e5788f23e4c8ba91726a51cc68459474b4a14ec2d615e9d94223c3785f93e2b44081acb3264738ab44c15a5789687d12645c458598ab21ca13241660f65287d12621d3b31c0c74fd3b30c2bc3688d851c996543487109920445c438a532638c21c73a2646c612cc06d95e29446c6b2cc204a7264568aa1134ec498e722e4e87905fcaba765781ed3b44cbf0c9879264c70604a50791eca1192274c31cc09913a2fcaf09d30c1ec7914e15e274558a711621c4a84b162654b34ec95a7215b2724f4bb84ed5b1b65f8ba98e3d9172820ad88f2bc36a7611e95857855aae8985798ea68508b113b51cb589f1ce45ca50898a52563098625628e898a6ab62b6588c71e527))
(br 150
(k 8 18 0x17e57a3a23a899424442a8a50d203d94a509124f48518e0a3226b0951046ca32cc3589da264282944491d5c45086d2fc2bc39c8b84b0f622c23c8714a46c89966166558438a52fc952642245451d24e29c21c73a2610a5793d3242e22fc992a2254888559423242fc2ac8e942438518bf294294c72741931476053f24e294a10a1224c30b3043a7626673a2622655839d1315614e6187390e1865188ea2213b05a1649390e0ce89942ac822cc30c344d6709516656c8d8ad8ab44caf12713b44c2ccaf4f456451c4ec535271863892a2049e89ea2215b224a331c09392a284598e259435ae24e4c08368ac8f6474ad8b30d6b088d9022ee26629c9f9772cc5589f9868984389d91e15e5986b18647551092ab25453d324a9)
(br 156
(k 7 16 0xb102643c8a32fc418ad2bc4a89d9523d89e9920851523d9860db167126554518ad2fc59c9556d2714f14e2b49d97513210e648bf16244843854c9923617e9d95e5044491116722e548db1625980af1864289f8f6a89412543253d17e0950852fcb327a3248115709d0c90872cc568bf56c7b0b34f44ec43a7e0be579621623c89f8b32a51d)
(k 8 22 0xaf2cc2663d90ed2942564638990a518e58861a4e27614e2bd4d29e4fc49d1d07b30cc90c316639863d3b2a65349f92526e226b385ad3f11325228c7b11311d24a438a32cca109da2628d9112929ab88d089f9375dd590c327628d11061a264082aa2b4618a74ed1129a59cb098e3029e80da498b30f639c9e9170de49c8e92a12a6483d8c725603d92a9d961156868e314e284aa89291b2cc8709ea3a35839caf10e294790c723a51893ace08e94f4cc9e8ab4fc2949529a4ec958a730d510af16611105298e21aa692a9d8892d645c8714e324b12a451c4ad1710e30cbf8619465bcbf))))))
(br 134
(br 144
(k 8 17 0x162938af13b18649cad93726650416a50858a76142ba95b1274cd2f0ab48c2d4c68eab185085093eb8826c5a95b1662553b0ada76939314e40b64f8da1232bc588a50aa30c01901930c8d92f564a10aa186348950e20fa3c84785fcb1594348792c64f4a513b204612b418618e30c30c2d20c2882952f21c5584b9231d459ac618631c5981d44bc4bc9dac2349862cc1543495ec697f2b419e56c4984da3e2c45a8af29a30c5f51b4ec2ae9994f29a938c6a829c952043a9693834a4604130c1d4938d28ba2b4a90da06d21cb54ec16624eac855d3f46c59d234eca68276478a1104a6aee0588da1d456a762d4692bc2d4548a71660a908729d3b16a2ac24d2313e578aa0611861429193925eba850b1a21c2bcb11270f45345512a3e85889d96a9881542c29196511e55c9c8c1ab63483aab22461a54d1665493126cc9)
(br 180
(k 7 14 0x9388714a2466193112f10e2fc9f13152c27d1b043a5e4c48d906508569124e4b50ab82cc8728457a66252619110cf0519864f89514213e55848c6794260488a3a1861744a95a296578a688899e2464bcc0a3a4e4c749ca9)
(k 8 22 0x5682b699aea2951d2fe444b194d37a26642a4e2bc369570690ad30624e91959474a588331c31cb315729a20d3704d99e2bd1709d94b29e48ca093d55493a361420792bc58a7627c48d1d11b21c3029d8ad4fc17c2845893e1362851d19533c5688949c19eb8849ca1604c896129623a889860d2246d086d05287749c9f11b4fc27e444a0aaa4dcac9312c6418d4867ab25682a4b5a2e4fc0e22b4291171dc678ab49d1d54421c9f92f2b22c48d91d07126c17cc3324b502f90e46c3584bd5b13612e4fc0be29cb521c988439314cd2709b0f28d84293f0bf1ec4b95e58826cad98e2d42b455cc90439125a95349c10e6395e25e8e821d2f4cc4ec4bd331565988e9270c72b4a98b533c167584a8897a829994b30c535172a539)))
(br 156
(k 5 12 0x30c4ec850893353315a0bf26458a424449689d16a32431ca9)
(br 90
(k 7 22 0x16d2b263434828e98aca4d43493d48444d332a2226262a593d0a15d4a896d2b2294549572364d88da5a29609326c54a4255c89889a364cd3b0cf16d29a44c9b14a2ca0c22a52d2a246c6d8cf29a9589f15a4f4aaa4e13e44c4ed1b23e1b69f92725a194569172bca78cd23a30c43911)
(br 137
(k 7 24 0x1471420a10732cc3c8a3152a392b13b3242cd230bf45c45c598a927c152649270c213c399472561e4ab1472c652a422141464ccad9522762a49a9021c45592111296828ec0a422249f91b24e1e45499e0b58185692429996626ca094d246739171564ec8d94b27e49c5f95e14248c1424cce722e4eca591b25a5793f2424c4448a517e2cccd0478c22243795a444618b1)
(k 8 25 0x5348b95923e578638b326c994eca783e986057a9a9d98126a53c928658c31e41863087d5d44ed1728426c9d2620a11472bc5189f1365f8c315a9384d89f254274c90bf2c452a420a12bc4d89514a2745887946c4284ecc922e4ccb4814290850a4e6491725627c9b14a33c578ad29e474588c71865482c45092114e91890a56246284276588b59429995345c1ec5888b94629c6588b95e4ad510baa2e0f22849f0ea22e908bf9122429591f0a123e538cb52c978a688930cab8484af25632c6192f23e9f84b82c90a24c388e3090962538cb1361a44a8508f20792665898113e448598ea16228c978e70b327c658af266418a6a568d92713a2945f8c91322a4cd11112f0aaa5e4c4419661662ad172569d94f17e2ae5a451a4e0a1444a50889664ac5299e222658c713b2bc8e8c319a2652d))))))
(br 102
(br 135
(br 113
(k 1 0 0x0)
(br 109
(k 7 16 0x58ca79425889530212a9d8b184484a9835353b11f5b447c9d92103245c5049d96d6149b89b8f650966126284790a10ce16e3c9860972e22aa8d89d8a590b5c4ad91f53424a4ab021555059918d0b2b681ed715d4504cc802a76c294213b26e50a421b4af02853360414f4fc564b35cc4492a16e2bd8f059a9a8f84513323e4a43c94d1b4302b8ada16611a578a14ecb9)
(br 97
(br 100
(k 7 16 0x508ab83185928489053942288448e207f29c5a8af152a0857a422ea4fc11360d4d5eca3844d3f52c55c534af302b584853f0908fa214af1521972bc4e8235474fc999429d82853f12a2fc2852b112bb8f60ce15ea58604969475ec9c8b74ccb1824c234548e2b096d15e15e9093d2824e45c4b0aea2822bd4d016c35b2e5793710e50a7613d0fc2bc9696d2ea4e49e89f9429d8b68ea1574fc50ae214e2546342cb3)
(br 60
(k 7 14 0x1265045348315e5a423c0ce1649390e27c29a4f97e2d22d88f2242741644a97e20c3788f1ec1472663da7e0f65489f12a5782fc8910ca1055c3d92a25a4cc9b90b276499420af284830a122428827c2592a224958bf504a5)
(br 160
(k 6 12 0x1663d96b2960f69584994e9f84ecb358c2ccaf0a913b55c9994b23e26621d8115748460c4f9211522554d11317c51c1ecaf16a2143394a10e2a633852d3f2ee899332cca1)
(br 80
(k 8 18 0x15723e9f84e8af14b4fc9692b44c28ea592926a1acc7833a5a15723ed08448ab8f65c5752c22be29c4489fa3e968afa42242664cb92916a52a56a682e69f8af5ec2bca52964ad3304188f1ec1eca68832fe23c29d2109e03e2b85397e28e438e615214ea68b610a2d25641cc548a508332e2cae20a75349f8bab2e34e31ac23d9632bc5d42a58d0c69574fcaa8c6a9a27e2a52d5c451c32aa692d1ec93a422525c41cca51121125c5b107b48449ad233810a318f628e21cab92a2a42d854957225814ec25a19ca70852bc4988709a91d2aa4b42f8ce55d3f13f0fc2763389094a23eb58b489355d4d0968bf23e55d3f0d629ca342c4fc4fc2f69f94e4948fa1621655cbb91f52c19c55d0b51c5c53710e28e54d330a38a71ec4985a58f09e2be3394708e24cbb93755c4dc3f13728e42c998932fc02219d9321c554ab854a52485a714708315e3d8cb87e55d4d4ecb3)
(k 6 14 0x2349f852a5a4a8c68f63062340d2a688fa5a2bc1ed472164aa422422685289522447c2164b5612c654c612964cc6f13f11310e4ecb309a23e4194e21616641957099a5a2d816d0b47c1544b4a713a9d8e20d224cb5)))))
(br 89
(br 133
(br 88
(k 6 13 0x46c0dc2145f07d27444959096ab8a79370a72ae8d93f0ce63c9313527255caca3e32e09a9422a43d1211c53f23a4f44e43e97155432e4b9550f62aa664935d425c9d0a92953b)
(k 8 15 0x29e548871571929d88d0c62145c85c85c8e208311a25ca9071274ab8d212a152152ab8e2194930830549261a471224184448953240f6548b92bc42ac212a27414a548950ca68caf06214f2b2648a50a90fa3092627a494968e227a42827a64a7e11a13f56c5f92a1f59704192a5286504b23653c9293d1c44b49db0234a4212d06758555135276a688b93313528c5652d2763185ec44ac25280ce4752d2941f89d146dd8969213420968f6ac91f1934ec28c7313b53d614fc4fc4d44d5531ec27eb09675542f69fa9a13f24a18c7b11a4e8c093f28da708bb161122e29f8854744b42b2be05f32e4686710a5782592e2be49826e3f82294e3d8930de0c62c93aab85557114f53429c29c872be4ec9bab22a65549294d26e5656d46ca1))
(br 139
(k 3 4 0xb114b2845796d)
(br 141
(k 8 21 0x1571261724b8a726614204f942d09914d4c093908fb0a56ca69395043a99505bd2d5349cae2a9832847d87504870a68b119c5049a94e6547b07516a27c43aee2be2e60c64391324c55d531a72ee534ca9630734851f0afa429696e0af19c2a6a093e5dc5ba522662c42a4a71b72524fcc91772e49b818e4191f1625487d0c21532c44f5410c24489b8ca18e468b513f15f15e8992932425c5893715e2d4b924c2c42aea08b116a19c9318c57c13f25cbdb0a2745a9264dc2098b09720c1f8730ce4cc58caf08718ca10a08b126e498bbaae5bc178870215411422c5a727e538b6a663d84cc0829e93f26ea099227a588648b1654224968c20e630aa091a13557d210c919414a2a42d8971124e4b12824dc8304cc971c4398c28da2c4b92dd3b)
(k 8 18 0x42aae242274588850a94b42ae484a795e4fc1f89f9550a12754712117d2bd4d03894e96977085296274b71ec03f19ca10b61422586305b8539423d9925dd754ec162428de192157504b192526a508a7a5a4f806f16119c7b162bdaa605b14219c0ce5a57b57c5894e9d8adace5dc0ce219632dc930648b14ec4f82742c53f4eca592d2dc60d5f14202d4a90c91c4504892be2be5898e9d8a98388611621524e8219929d96e2b64f85ba96b085b8508f64fc5789f2e6a3853cb14e41424fd472a64b4498b749533))))
(k 8 20 0x4f15519c0f2478b12242640e63d89d284285270a711248464af226a3e8b72fc1cd5f0a71622182c47b17e57c9f04f91e2fc2fc9087129c588da0a91b42a54d06d2c41ec432bc2fc5f08907b2d21b429d2d534e704a97e2649089f14e2245494a13208947cb392a1922424b4bf29c5a8389720712e4e709517e2e4af03894e15e3e8892ce152739620795ac25c25c791ecab91b13a1cc5886716a2a4a142c2dc5f82d4af0b72fc9faae4b4508e704843ea9a18494858895504504144972e4b713227c4d4e714d15e50a3617e59c90825899899a6a3d827e9a925604b094d2fc5a89692e5085c96239c0fa5896e06b4845895215e20c739211522c4106588a91b42c48929d0b0b085c97e3094111f2c44fca14aca30584aa8498d64e42c9520f61b4318891465385849094e184c903e926484bf42ca0827e9da161f43d86f28e5885b90623cc7)))))
(br 133
(br 141
(br 100
(k 8 17 0x1724b93305acb7484ab8b50c60632bd5b26c2d49991215e1ec4b94e3069f85c85b89512e13c3da622aaad8539934fc25c6306d264509262b64e4998aba7e4c4e70739955545457530691818c5a88916e2a49b16214c2621364487b18c1acad8470991ec12c9724ca70af4cc14e49a7e2aa2bc98a46638e30ac92d0d695e14ea7aaa5d55f26a4f455ca78aaaee0c650896a6221427a90896a622a418ca12bc4c455ca1145711552ae2aa20c1d4a70860425548b15e498458ab95e1f83706d0654cc25d572dc9b86643d96e0fa1ed550674fcc709897524aaf83d0c70e21f86389763c634ecb3)
(k 8 19 0x16627a5786d1462ea448b707904ecb325c9885b8e232c2a4b51ce2a2254549720b72544d8f2aa8891d414e369621322a44cca11622c80e22d4752ae39cc68c75543c8a11122c4670166c0aaa1775ed2d030aaa5a8e72843c8578e31550da4ccb326e39d5105a8a10f2aa8e216d09e5099612a5b8891321510e716654aaa0f2c6830a6a5882c429c4b942578b530e59c718db1330da2a4e706d12a4c45496e1992c46558c8313d13f28411f26a538cb16e12a548278a72848318e55d630b71d44ca421062345a8588da03e899332419623484fc3d9623c84c89b25c66490a4615e4a8418348fa59824a4aa422425982dc598c71444d83594ea895213b1352cc3e82ca3e5888d13a2542cca9132604890bd8a311a2d4752e409b06d2546593220caf11239c5b85b96a04d95e2c4992421f45389531c598b94c539))
(br 150
(br 80
(k 8 17 0x29c6185785989f92e58c4f2ce116618548b50b25385a8b315e99aaa2ae05b16a57a762c28f9370aa8578aeab93715121c2fc2cc4d8e64b97f0954c452a662e25644dd354fd1d0b795e4fc4c857906276264439530a720d590579862fd631974c499852a3aa38a589987f06925c2cc9309726c4487755cbf8b893b1ec25ca713305f15b26d5708d1611ec429661664852508b5fcaf15f2b24ec4ca5e2f6166909332fc2fe23521266554c0a6264855c970a698655c4b8b517e5192513f2ae1eca71314cd2b)
(br 144
(k 6 13 0x4b8e20b20ea264b50548e24189897ea38418548b212e359314ac1329f8a509918e2dd2b199256418712541592549796613167438c55cb32542cd251574f57b13d2b2de81cc951344c49d93d69c5c4b52a264865)
(br 152
(k 6 15 0x4c82fc994e42084c8c24744189c8b22c235a4c9121c420d4d2542285341845792a4c82ca7223a1d4b90448b928c604c7266188638e2b882fa9cae22dcbf84e47f0a731c5b92a17d5453315e2d4c9)
(k 8 19 0x26a9f8a526420c890598c2649690610c422939025cb904e595554d68e73249510a0f22084a8c22745a8a502fcc729499544254590c70831123084b93612e5393903893628c418af0c307318620c511ac1ac6106b2565c8e315529d5104b8e65ec1841c5550714745c88d5845a9391125983088b1364e4448b204b8ce52cb387522620c6b1664e48fb225480e2a881cc71172aa86489711a6445a9391125983889f85115e224b329c2a69fa3e5484c8892729ab0226612eaa96716113f11c448aa98b1ac610bf164172a88c92cc0b928c7b26608e9f889011d3f1845a93362c2c8a88c92cc6388212a2cc5196310a265790a9a7e14e12659af6152b796315b16e2b69593f166534a398e18631c5b8b6256535250a998e24c4e87395230c718cb11d1525b85648999259aae09755c9f8591665a8de84753f2565c9a109920c4fcab87b325331c571))))
(br 146
(k 6 10 0xa50672842652b2d24e4284284a520c28c2944b95e31c20ccb272588a389706b20c4d8a12a465c24d6b32452c4cd4726a4f45354f0a119225c51c831269d8a79814e4b3)
(k 8 18 0x6d4bea72af87511f3245f59517d60c4c5710bca268b857a4616230263caf11f2a44cd73016664a26beaae38d6b06532c27e25d6b1c415ed395718e26c8f8cb1c64c84b9692a29d84ac9518e0712cc4ac9b2d40b222c4b8af12a1ec9595228c8304187d29c2bcb518e36c20cb32c4083164599621c4cb12b041a8e4ad3b2ce5f81465799d2e232c3d90614a23e4ed3f08fa7e276529232bc2bd1351c4fc28e9f99695897ae62b64ad572854d0b50b795e30217e9d8994fc2cd5729e4e46384c84ca720e617ca130648d6312e3383025cd4712e5083e85994212e3894e1622dd830b126428c9993f1ec16253a724184e9710acb0a25c22caf09a2766194227269c5c49925e2e2ab9831f41dcbf8c718629eac8459661160fab891a4a84b8ab9668b93d32535))))
(br 137
(k 6 22 0x17127653c39ca992b25e4a45799126aba8cf27a50417ea08519712845a8a3ad22c5273020fe9683dac24c4285211862cca593f)
(br 150
(k 1 0 0x0)
(br 84
(k 1 0 0x0)
(br 76
(k 1 0 0x0)
(br 100
(k 1 0 0x0)
(br 147
(k 1 0 0x0)
(br 153
(k 6 24 0x284598af4941722844b9571ce2dc638590e2aa97d112142282b89ad0b2b68c0a4a2c49085888d4f448d391294ad1b26a45c4191d)
(k 8 28 0x4ec989530e2bd8a129e5049a8928da16d50428d4f27a4dc9d9355d40a1554a689da5e2d95b29e4dc53c448da2c49ab1a2d424658afe2b2535210ac93d2aa484a78a35ec5a9755c45eca09250894f49b94f1624d49892127c2dc58a568d86d92b0908a1137276224b31726d89b0a128c2a69d8b91c6c085c9962d4738b713e8d91f0508790ea56ca994f1624844193727a27c9aa364c48f95eb184b8a15a45341e41d4b913e4ac4e9210871725185c8da2d45ba362c5510a69120da48ca69724853905095e8b8a6836c4f858966448909422dd1b2aa142a3897a6e1462d42c52148c32c29a50a429589d93728e1d44195e13b484c09312c65549ea3e2a28b9492721425c86d8b91423ca9616204984bd4b2c48d850a3e2dcdb5349e97d26a90859912162aa846c14290946234db4ac2dc7523a162485391861e45ec3c8971424acb94fc63957))))))))))
(br 99
(br 135
(br 133
(k 8 19 0x99aa2166969390558a89212a44845a8258bf0cea892622c55479294b8a7615a264810a52241669d89dad228c9ca22116688a899209981847b121194b30b69661b49314e4c91105994e4cc568730f2534a94ec1ec5f956047a42598a92961b45f84e4bf0b34847b156648a32bc484b18318549562345a8792944fd6d0a55642954d0234b7564b305489090a29c5d4612ccb199213a14a549126185bd510af11f2aa33a4594a14a14e498f614a59a76276558a32c4276bb84ca7e16160c10e4dc538812a45893359c5f9755a417f4b49b9523244c9331a25d5590814d49e85bc9d1a22a4889471614cc9eaa21692a52507b12e2cc0b2344bf10a2b40af264b6a7e25c8892aba8890951866484291f4f414e2bd3b0b347c8896223e54a7213227a5d581222544294b12d51d)
(br 97
(k 7 17 0xf604e8fa2b493a422245384493f2541776057515329ac997f4f53b0538b31ec44a9612a6144f53f13a99814e47d4b0a88d2504b32d29d92713b4742d22765781ec954fcb1a96474ac83d93f14e5a4b2a4228d6112d4ac2bd2507b07b14e197154579669d8890a88812729dadaa69521124f4a689d92a5289d84fd3304694a13a484c294b13964c7b0a52dd3b5d42bd25344344b48ba96727a9f83d9662d25442bcb31692245a97552d11)
(k 8 22 0xa91322c51d2c653caf95b23654d3302a4af1cea78871164989996e08315f24d4f2aca582ac0da8d9262c4b31323442c4e705596611b2a4ba8c9162998f608f294690b14742fc732720b514a27246ca911b222969212cc6890e1332c44c8ab20c10e8e9111a22948b08e8b14e4908d11f409921c908c22744f413230a362fc4a92611b16446c952a40b23da22242558d10952c4254b72bd3b0294d12bc2aca928e474a324e0ba9510fa4e55311f0f662cbc95516e9d8832ad2b)))
(br 150
(k 6 17 0x5353b0b332430254454d3926c598b50c92bc4c8a310e988a50c31a209915247ca54ac2ccc905989732412eb1a564d84c82c99257827664ac24f49f94b16a534a3a6290a1620c8e927)
(br 147
(k 6 15 0x1525682c41ed2113b0872c497a72242a584c91d48ccb09093928e4456314616a919562242b45aa360ab09b2b5232a4484c90648a3a76549330ad1844853914a4c43895116a2d2449868692b)
(br 144
(br 133
(k 8 19 0x1ec1631265e4990994952b0ce2041cc4312b2a4a51620e66485488f0ad29424cc90e61f429487162598528649664fc2956316231846c29c99152598598b797352c558f655c0e62fac65781a455caf2cc4fc17e2956124a33a8e5a42cc34a7227e56a6605fb8a4c9990990042a893217eb7aca5f48f94a9584c8bf16e2d4868595612bc3e8950af2fe4e9920fa1a21a26490a2545a84c86509f90a13a688b210a6485996a578c78c94353905f8c913d4e4af0a547c95962988ac82144a9813243e84fc7f0fa1bc558872b4b30ad58c2d54d256256325230e227e3c84a94a12b0ad1f448c69192b1959147256529a215610a6889d16a988988c09310fa5992314a53443879204c3)
(k 7 13 0x11b2ac2d46591b19c2bd230518ce54829c4c49927e8d92316612346c48ccb166579060ab1960ab1845893d2953b05995e5495a0ca2a44c84c823d3b2a49b0c0a4655c2a8fa15eac823c994c4c909185d5810ad4bc9ca7652c4d8a72344a85043da462ac1ed4b2725648f86053f08d19e0aa41a5e5445b8af0b319c1a43da469d8a52a4c3))
(k 7 19 0x97a1a9c829a48c6793654c9989c92615a599525a4588c94ec08526d39192988598fa2940f229a4fc538a8a4610659952294444ad0ad2641669c96a868811a22726495e14a4e84ec9b01669daa24d87d1a22c44e9920a893a2d4c914621c58a6203687916a9c9362a43e8b12b221cba8b210a2744c40c69f93116a324b110e0b24a8a30ab4f53913b1922ac919525785a89d059a765495a2950b)))))
(br 90
(br 144
(k 8 21 0xb309313b28427659a7e29c4f86d21c558e30bf0d25ba2616613b13242cb311b28d951a30b35cd8115636c52c56c2cd3b6045586d44c71852c5b96b44c12e858ab1b617d3b392b186da4e16653c1b451cb344c25c4fcb32268d84b96249c6d8e3564af02a5a505f64ca59392ea15ac0817ca14b421d0d27a9f89b8abab2234ca845b02272302aba8e09e438438672162983891e5992730c2fc4fc30d3b28428cb10a110b0c9b2a5853b2cc5b8b11b632821646c89aca1669f92b2642bc8f282146588791271134fc858ac91f2ca46d3b26e276b0942da85885988592b30c9391b1b650879226c284ecc2861a265087910209a58aea0af2e236c4588316e2ad3b29e30cb39270f22c45388991e9e82cd3b27a2bc61a5a0d646c58a1a087226598c32a4a5)
(br 186
(br 92
(k 7 19 0x27e519411b4218930ab25c89822253c3f9570fc12caf03590249a162b24f82f8a108724d3312d1268982289e9260a521ca5a3627a2593304f44d3b049a3606242d11226559664ac28c42c9321a4ac4f8a12fc0ce5989593b4e42cc730b352c5c4409812941715349d94a4352730c718db)
(k 8 20 0x1622945184ec5b816e9fa6a5acad946508c944c1132844f94a1121429d90e0e28591119259823c5985f14a8995649c718db0a11b638c2642086d96d2849c9812cc93846c5088b2cc9d82087717c9386d44c16d192a58b10f22c85f0da1341653930229a93897061434184a895a2a84c827cb344c4b8b115642d1d0810b0aae4c8b108722e44c6d9425295e141534c99770be584a88a6971192584a09112a217d592726a4ca98123a16d2142258109d9422194b26e1c44385092b17c38c569924e488a7e0ad12623a429924440934ec71aae21ca12cc2da24e89850463222226a6857a76a582253b0c64acbf1b6508ab294c3))
(br 150
(k 8 15 0xab166439570618b31c45dc2cc872e5510618e23c8218712fcc08ac93b1561865fac22a21c630c4fd2b26646c9a9725188d8b38b8a365992b24e0b321c9e98638c28c718b31122164c9b52fc810388349861522cc730b35bc428ab86b2561dc23cb72ce30ac28986189d97e59ca6816eb08c31669da262264cc4f8a70932fc599161869582cd1346c16e29a618a517eaca1638c44c958e30a394d5650b13f1868e85ba36519422be2ee27a5482a419cb330c9eb2656d3b0388b914a8e9630a930c5f8af0bf4ec2bcb38bf20411d21cb314a4ec578bf2841665c8da8584e4c34ad11)
(k 8 21 0x5785796614b3165990e2c53b46c5dc51a9e16f1269d94722e2ac478bf16e9b91d0a78b914246cb316e10229e9b95e58c2e42151b05c8b346cbf8a752c8e8579621665fa762da46d3342c4ed2b24e36c718528e32224ec4ac9d93d21417e9ba96192c082cd8513b2c29fa66172142a68e31b6939861812bc2e51113d052caf2eed1889266c085c97e5342cd7316285862cb955c12e08142c54443a7e54c18c6b156599774f45f96747427a85899a9e61861a5636c0d28d852cb303c8bf2050b2225784ca3a08916e2ac5789d52c6485f30c2acb11b69d861a4e9c913))))
(br 144
(k 8 23 0x53c55c27e64821c935ccb18c095616661a9e27a53c9694a25a4d55942c2b4508d10d109716216e54a16b18b310b08dae6c2823cb32fe0b35cd1b2ae5057708b15727e59ab62aea685693f166b18ab3245fcbf13f30a29ca6827e3d95718452d4d12d0d426e308a75a4a105092d07b302c6885184538d23024083ea72154142a593a26a52c7913f0672cc2cc7b16e1664fcad14e5aca914b2824b45493927a689869d8688d1a162ccac852986518ab852a7a938558a306888751c2ac368559929da7e33a1524796e30c1421425b8c914f4d5810ab52c52c5fa9a0a5942a698612614f534c32b6548a38b5ab6938f62764fca68a6a4e56c1565097e4f44785096e5282841848d14e6489d0c313a24c9d869214184810c5aae46c4986189e89529d3b2a421cbf043a8e27c991ce59a26272194194b196e1ec5983d9866d8e3)
(br 150
(k 8 17 0x1e4738a50c304a98634430ca929417cb4a262ea44d5b236ab86053f15913f44d5715746c6d0a11865445c8aba161728da9a0c31024f489a7e2945b8ac8a524e214899a232885827a5650b1cc4d4932665c8c917e4b8e3159097139235571922844282a49530c5f86193a59885873a26254518d113a294428bf0b3152618e329c0739465c8d146c4f4c909ea766188d8b92ac166998792fc3443449915228c23c4996e3240d15cca98e624c5993913928cb902a4b95dc528430ca16442a7a858429810ab0c21425bac215227c81053953284c30ada7626a619a22ae7392744c7b)
(br 156
(k 8 19 0xd589346cb989d9661a25f82dc14e438b30d2204a685489d3244a87930c368974ed4b059a9ead82a4302409922e4b3236544a08d116299868829aa791f26a5c8f230ca309994d2b64593f1750b952d5317e0bf13a2553b172598194ab8a74ec5492628c2ccc327a2aa07b1f4358a713d555531555cc998c309e9722765f8c92cd4f11f2a611f4f447c2c8c35d53f0932e61723e92e1465cc998c323c2e45183d97e59a3a8585c8ada6627e1eca316630cdb)
(k 8 17 0x4987b296142344928512661a236a264f4b7055a264f4998d10d142ca58460344ab1425ba264f4409115b45382ac8593328452d6116116629d13085a36688409265c8e305d12a2343c844c7b4742a82307b29a2ad590539592841ecd12229f84194a14b4441422ac4093f44d6124ab68508ad0ba1e4294951594fcb393d55cc31131265880b43445ca7a584a5a161662840a614259a7642d4b095294c3053a960935dd0b10a8d8ab91b1532c62dc478b91262968d93d4ecab0c315946c584a58ab1ec5394159c4ccb10ab88590a9f94b14e2361864cd4b13342c4cd5b1ec0d628c5591b3445394a25c2ae28c3d942598558c949c9d1b638d51)))))))))
(br 152
(br 114
(br 137
(br 97
(k 8 17 0x13e14b55cab14609f22d430a348c6f8a59253044e85c92d10a4885590609f204558c10bf2944984993620c4e849cb9157184890b928637c912d4468918244ab2d228c9b14e554224b525a2fd112420d2252242106a5ad2195231720a7274214a30a592a214af0a310a52828c894b44b4519725f9a207b09f9453341eac22ada70af2142554b0b52f65a42445a91f292a5866a6609e90b2610a25aa585f99a15e3dafe05797e668850852ac15ec5853a7627655abe6443358705f99aaa84a5c52fe564a3a96ab86082db02484a2a4e14e49c5f89699a17e4284b4bf1262444a9161265c8b550cc9)
(br 111
(k 3 3 0x16a1725f89b)
(br 103
(k 6 11 0x5194226c122558a325228a48c5a54b4445553b1112d4c105a9424981a4bf0b54b52109b12328c2852d07b52cd1)
(br 81
(k 6 9 0x214d111a2e4968b50249291cc1cca10958d29084e8a504da8a4fc734441cc958399772ac5152330429250929214bf)
(k 8 20 0x96852d570f65092909694b55c85027d570dc45cb544422221517296d58296af8ce0c68b8b603d8854b55708552c9195f0b914c1b5a74ec17b12d12c3faee63c2b9334ecb18428ab99a3d85313e13eaf893a461290b50fe91af622c95afe4984f89b11610a3984ec26d4b55caa8aa8fe1572245087f5a4c10608b29089503694d28a398302a5abe1b4a29212d255557324304a516203082b0ea4586d55c2987f2e4ab07b1772765fc9991655cc395307313b22c42a5a03e93e6dc8b57d43091abe192276588911ec1ec948a4a9657c2fc0ca929820f6688a294218247a462be49848cbf22e968919721265a8468a127c9b14508d17224455ca12d2a59210b92c41ec524b1242254528164a13045c83da525f852c91142968284bf0d62ae2085330a4f4214770a120c479450551f4284488b12e49394d3240da5c85114a4445896a5589d8c903f17b22c5753b48c2e49f02da762545c8d10560ed5f50caf)))))
(br 134
(k 8 19 0x11b08d9721792722e54b304a393f24e558b10a096e50809da36b1936252534aba9625ca99822e4508b115e9b81cc58cae93930c4b861a964dc5ca7623c244a12922bcc90b914929d431432fc324296618af1425aa660a146c3488916251837650936564298713521dcc296102d49b46c5f91724e15349c978ab936a597226e52d390b90915a43888311a25d29057cbf2e42e54b181504810bf09b1a52109e96a22c4f4939222665788d12a12ab08a104695e25cbf324cb)
(br 149
(k 5 18 0x32c09b2e42d4449a10b954c2e53308920ccb0a112e64a2e22e91893153065a2e5c956524aca5a484a5941)
(br 153
(k 6 15 0x129306af9961925742845f9729685f9395545a8284ae8cf28c96a468b92724a22e25a6493729627ca092347c16a2844d89097e2c517474498c3)
(br 97
(k 7 21 0x12913603fa462449289d12a4d9272ac53943044a462744094325a1c44a91a32c32cb517e2524b4448a729214a938a39370c64a42bccb27e2869384dcaf4ecbf08b13a2bc2bc52a6e1372fc95094a4631c5391a4fc83041a526092f3451104954b4451f2423242fcb9)
(br 101
(k 7 15 0xa295d2725a43251b0912ac528a30c92d43240e6b49a25f8518c92865c853cc91770c94b5530af50c17ea99729d85188d8c954c949255544b410e2dd4b13b4b4a111228c6385091709722e9d97e041a6ea582454b54c8b9561362749489489684e9424494127255a360a292727e50c122aaa96348a597e614b094209e40830aa29422862452d23a449412d511)
(k 8 24 0x2e40559123986d0ea0ca408853044989d16a0348ab515491125082acaf0654e4b10a11129381564493637cc288d13a25468851855a72224bf1f48e8248711021a4588a09a2164a507b11e304284a31be12a5784796a488ac83494213715d48c9d87328217c2acb70da2344193654c5189c94e6081224d8651a4b505096a588df046852c89244ab16a2c4c70a113e14624ca509b1425b8b13451b4442ae172968530ee2244d95615310a5b9a31125184d96a1292bc9d894a9a15e28d3908893963c948230c112a2e4488a107b1a4af26c2e451afe1823446689c9369284e4ab09b20c9d99e0892724a49b1563166695346d2345c0b110a4e511169484528b9236918b52824bd43)))))))
(br 111
(br 136
(k 8 17 0xc3055a9669821ce30a51a6af9531862be6d89b94b4a52f094986284b4844969142589411664dc5c8619c636c96a761562d4968bf49c1562852d0bf2be718b18a31864a42e458c9157c2842e461956718aea5ea585249793d2be5c96a16a13f2ac91272204588590bf52471aaa18a17e978588bf14752c2c49f21c69d3b1561426192d34c52cdb0939c614aa48db08926c284409862929da82958588a796352cb794706194224e51ccf9720af2e45f96255851cb14ec3a8959474a44e427c4884f9552ac1fcb52e49485c91250496a7a18a2fc588b91c6172294b318697a4617210627c958b957c2dc4ac5ca5e2b65acbb89f30c870b7a3a9d8751a70d316aaf9712aa2841ecb924513)
(k 7 17 0x6982445f8619565a44b9371662762fd232e4908d347414f17e9184ed914ac55c335232b218a334aca3e6982752328c2d45f95e36d1d06daae06992b474559324e4aca7647d212c4296959420619722649991f47529052c979a62dc9f2462e44b4c58459232c4bf0999361369d89194b27cb514b25a25a538610b94ec2e46992d55d2b1590b12644f9494844ac75058cac9a65886293216a26cb924448c8344c0b930c97a2648c5f91f26e2ad27))
(br 105
(br 150
(k 6 18 0x9d17e30c3684284493a46ca51924846685f96a22e2aa5793d14e484648cd16a31c619223144a89918247c8e913)
(br 134
(br 144
(k 8 19 0x5f9623680b51c55d0fa589910e616a4084fa4e2345907216b09295d4ed5f46c6051d1ce4dc24460a5e9c88ead212709f574608b226c1c94214f09314297820d632e29d89da26142938b25342c53956414f5a51d2f23041625f5391425952f0b517d3054913b4cc4ed1309149c20d4d0ae94250ca596302ba5096a25d1d524a68c148c1428d96311d1429793924eac8d22be574b293715b0912ca5245a842276122b28cb16a1f4594c32921d8b28aa07d244a595e9182ad5f2ca2ca1552344c5acb2a4e2be27632cab949034a92608a4b42c18439635952f0a592f24e48ab2077266ae84bad22c23995902447350cac93b27e4dcb4b065242d53d1334e51d11b1492ba2d52313916aa589553459429eca82aaca122c2a46564a68a494f47457d3f11b4dc1dc9194b44c535270628cb182489270a730d2f14f14f4ec6184bac249d331b4c9)
(br 141
(k 8 16 0x4d962444b484ec5c511244d89a5224244ab8cb22664809f226bf89b04896a1424445d5c569224c493b050899850ad64d927574c930411227660ae2694c491d214112588692222e227cc1664565510c72a25646d81564898e18e4d96f1c6a586da6614b2c4ac8ac9922deb38afa5e36cb50ad94613b31d4b2f613604394e489271664496a8884d9960314c165d115a4296cba6e19273a7210a12216c5099214d2964f4850af90abe89e9922be5ec2be609224f4551ce9c811a488b893664aba1a54e4488a1282574610539923682a85b539112214c12e22945091d0871826486d12ab4852d390b1214368a154581)
(k 8 18 0xc913927a27a48cb117e36c59d4b2d43245ac3249ea2eb49391692462fc6d93914a52d491174ecc109c9223044dd492fe0d2b494b5442be48cc10da2bc42a52142325250b14742c4534a084fa9209157d57276324c144c001062648ab97110e32c889224dcb505a9224f8b890a14d4dc99a7222209cb162bc9113e4cc9e8592d43684d54912216a578a1324a89295a405509ab48c327c5a8b490a11117f08558d69085604124770595c49f2a2a48690ab89bad2112429495c4a8a5213d52c91951117058c5d2151116a0c44386d8ee4f42aeb1844a2226c3b8d22e294ad24885742d4538d2a4852d5d28421c0d24d877524b2ad212f5254f27a648ad94d22e4f4998db25e9c9829382d452c55929245272260c149c21d2f272649511064753f)))
(br 142
(k 5 14 0x164cd302292a889d9252d6b493f2360cd46c9591f4a48889916a3249c913)
(br 143
(k 7 18 0x5c54d0996042564ecadabe4dd212f629a29a90a962ba09a39c9594b48426666afa5b4aaa7228e4cc29a90a7664ccc84c93319a55494b0248ca98894949f855858929334579411668d82bd392ba26d1116a15e136485391125248b89ca66a28888c149c64913)
(br 137
(k 5 15 0x13e48caba422ac2acc92225244285a94b24657caaa8a2bc9f8ab8af14a325330cf46c14d2844c8c9484c5)
(br 136
(k 6 16 0xa11812f209f46c6d92f17e30c4dad2524949820a149c5281a4165275a4c125e4f4304ae9b656491040922305390912c426c1644fa4e2c4aa9691824e8b5)
(br 147
(k 2 2 0x8b921)
(br 151
(k 2 2 0x8d8a5)
(br 149
(k 6 22 0x4849d8cb066a4226d5733261cbd899aa229a6196f2962929194504987710a32ca4abe52d3914a122739412aa2729f85055d27248455a3632452c6493f24654529)
(k 8 27 0x22e449592a22a2349550c1264314599415a422eae8912d2515711690286b499a19ca10971a44189f169244428cb14a2bd170b519a5a4990cd565330aead21712ae488b2ab25f4a894527a4d51b13e58445d7f29a30245d432b62ae57d6315f19aa38b4947292564a6a6629aa5a4209f2362bc52a2e22e4882451b304b19470992ba53429e66a925acb08bfa360d2b4a42515230aa826523266565210bf22436c13a919334845526c4a8850fa1626684da3622e2745887d18a2541a35f4812f66044c84089948c4a8830fa315332362145a95e30c2428b92313b3046588b91b3143e85792a48a7214f1624889d156304a08af27a2cd3f0a318a27c5786696632c5f8aa83148b8c72445289b196ae88511713b2cccd0c113ad48aeb360ab2456905099a2ac638852d22457146ca8a520b4a7638d1709d159304a893919722e5049a8c7106578a51368d8914944f4c9))))))))))
(br 102
(br 137
(k 7 18 0x28a296648a28a112a45caf0b92d42dc910b0a7e45d3305b8a58598c32848b14714e296a185956f1ec498b72bc4f4675614fc28424cb717e4a99229628e5787d1060f62fc9b14e38c994844844b48e97e17291849aaa4cc7f0b907722e5f80fa50896a561d4418652fc608914845889096a24229aa3a4651a1655c8d927)
(br 147
(k 1 0 0x0)
(br 133
(br 141
(k 8 18 0x1665089ca4a15d25d1d18e1332e44495912a294197474b925c2e49924238c136d4844b2e50a5a09e8914b4c28e329e25a50896a3a52cb91332c463aaa12e3045884f497132578578489965c84b8c115e2cca10b91974e48d18e9182a28e84f4810af166204488b238d2d2e40b250a42272264449625b4b51372aa13615f29c50917246908b92bc1452bc9b53c44855424d5d1711649b13a48426c4cc89254204b89210a11649e8830825785b89329d2d0ae8e212e1123192112211226c9329c27a969162768e84d93a1365b8b115e63832844824c9198531c9b29e5383d88b137194a1063c5d26c8f9620ca6084485122e5ba4a1362765fc1126388d26e18e21abe1d465d2d71425acb8235216145954f29c4b45397225a52c9d8434f44ec96a2e598e332428415e48d4526c244b11323041824488d2aa284a3266254224cb0c931ce7)
(br 150
(br 100
(k 8 20 0x27615f17e69cc73265384196e2d45c85b8c725c2e4b895e246a58af852c671337049fafe0a714b266bf92a2989594b1ec2e4638af2642c64fcc19332545085095ed38116578b318ec183a0ea0952cc578a157c3d88a17e31c4a8b211f60c8eaba2a65b86751d27e564b28579029d8638b727257d7106392a0752544683d902598c118627e5b8638599420a25b8b22fe57a42b082cc4ec508f612a5ba66095246bd94e04992a5389996eb184c85f8b32545ba9631231c99a4212119c266b893b1ec5b95e9289583aa7e172c086182d4774fc4fc6f04a94e268af57c14e5f84a98e4c82bc29cc757c69c63b0615e1b829cc711c2bc772de06398653ace3188e92112a49426a7639d43)
(k 8 19 0xaf26648c09528c25d8b2fe57c5aac62be585334ac60416aa596f555470b889932c5c48d24417e95a862f20cb6b412a5453325c312999712fccc96f5851d0578b23024b8bf0cf8a25a4958bf1462449516a044946328cb0f64fc4fc8ba5652c15e5a966244814e4b924a2b251c2fc20471441946328a58f64fc39ca74e42b2ae9221124fc409451724cd2b0c328a39c928b71662bc1653315f2e44cc738b315e8b94b5c4c102fc0ee5091d2bc9f8b5564488812d22c88e8c102949f92a5093d2fc2852508329c5a932908c7))
(br 145
(k 6 13 0x132514a68a305094616642aca0a5302af84cb4e5341863e8a105099250c4c89a2954715f5dc57d8304a8a111a594b08c957ca692e5782bea3a7212e2749932c0af3066494d256244658fa254c7)
(k 8 19 0x8d16e14f23e51caf26c16b126b195e38c59863ade2c64b853af62be595331f465cb488fad64a845c9b0c1a665989318629ca103eb024d49e85396b1c62cc5b9715948fa7e24a26625ca128a4f43b816320c99936c783e9862cc1dc4d9610cac095e097174c8a3e29e5ec398a12554b07129a5a4b50c088bad247cc92762964a94d030c5998e2d4c914627a304af09b20427a6496232d5f0b8aca4ed254e415e1ec52cb525e14c528b126c4b8a70af24c418a31c632c9914526a1429987f1462726399d133146c7811a3293f1864cc14ea1b5e1ecc913f6740ca30cb19333258112a5781664a818ca71694fc998fa27e3d99227e0ceaf9332843252b0e2b2857c0c65a5812ca5087518145c2849fa7616161c9992a0fa2745398e648715f42762d85786f13226d5f13364c2654315f2cc519820992846084a89d93f53c53d8113f14ebd9920c94f4a68c124a9ca9632cbf))))
(k 8 22 0x14912b58ca5846a7224428cc3059304164a4ad231c8e89196524a4d4ac8a5a5e1428f8a4923475370658a148c8f93f20c4c82e4a79370aea82af853a464aca1050912246949391724b8304588b948c9b95955415e3b92b24631c5b8b12424e42bc9489118e2dc5c92e2888b8911422c42842e54516ea08c10e34dc5b0c295d2b24a4909421424989b16612e418ca2642ae4dc538b328448c598a518e2dccb10a1128f8de04ba6eac858cae9372ca24ca28a148c4b97248448d391822649491a8d8b51ce2fc6492d))))
(br 99
(br 133
(br 144
(br 100
(k 8 20 0xe650c998b312609e25c4f41825255f5142484d88f1664289ead2058afa42a3a9c89d8998d612e236578b316318624ca757c2145997eb284b8b323a26c550126578b71564da7235e2392b09b1dc9d02bc4130413c851cc7d09b06087d57caf0ee1664985985bc9b2ba4f49f95e2c6538c30ee0a70a726c630ee166498c357c1f4bf4ec52416a2444f0fa2fcaf5a50d04703995e1d45889311a868b794b4942144ea3a04f1f4c31644f4a591d09327422c5592216624d1f25461c5f8ab0630be14e618ab12224d5f09d52c214733445245245997e0f613caf0b330c23c5996215e4884e89110409e57a1a2ca2449316509113d2149a8b5aca579a21324aa4609d09d14e488732541224a83a13a578488d149414e4a86a12a2084a89a1360e64a8b22d52d)
(k 8 17 0x169304304650c121c40a720a21462ccc119c528528934ac8e842814e4297e16448aca2ac5f4265690652acaf1690992bc0ca578ab4e42141d4bea72a48234854acc10af156498a496911a07a4899691828c13a558a29c8c314a17e29a9d83a8652bc8f855855a7647d473042944e4d12442c61a29c95e15ec0a46a5866453abe52c32821c57abe52d3925623a139244244af48c2454b2acb11232564749706703285926ca48a7166a5848a461962fca59620ea2442452b1c4b512b12b2d252450d47234132489560715244c9250c510a1a49112b11a244d130418a4cae24752d))
(k 8 20 0x26e25c3792214e26e8e96a39c0974e452d37137246b486f16309b4e49e95639c3124490d272554b52442d49b8e72aa27496a3a8884ed2d0b14dca59851ceac81531646352c999231463144fd3d1624bc09eac61ec45a96319332864bc224a316221c4e47398a266136558a35c49105a8b225cb330412258855a7a6144d84891a2d4990ae82249b95113cab14b0f4574e70c24887390a048956aea3a2be4eca99432664fc47c2988f9461f4122519ce4fc4aa964dc63d2313f4f45892f4e4d10ab14e2c62ac428a996a1b4630f62dc459430af9362ac29625d532742ac8525424447c5712a4ec998991514749fa7a0869361ed4b13a50c4995e12a4f4b104d92a1264e824c9129c428af95e13a589a209c86b1ec5a9362bcb31394bcc9))
(k 8 21 0x25458a361566085a8264830750ab30415e3049b104c903244f3044298619251cbf08d2944a8b48559924885788328c58c649629186082acc1132525231620a19566086196a64864a6626e9ca4e12317e4c893a726585a89ca422b22d4c084ca425a432c55a7226c9113905588926c08326d4b4e426412e279362945794e13645ac628c5998205a8d20d657827a4639c9b06b1561eca18831164884ed3924e2d4439262543684f53b13924657caf2ccc946d0d048ca491b2b2136648c30c2908658484a493d2d2918c312e604c92d446c46cc94fc2d432c2768d99290a661924ec978e74e40d65a8b14450d23e27468a3a14a9592d))
(br 144
(br 133
(br 145
(k 7 17 0x30c0d15bd4729a5794f25e14d51d63236146cb8b191b272bb850851cab19218c58cd89321465ad8709919c06551cb0aca14b51d3d28a57430c6717d28accabe60caf63c4cd67069c4e43f57c52c752ca534284992bc8d94e29e1462baa592b29e538aea5e4cc325671631635354752430c6494528651ca68a6a924ad2d)
(br 150
(k 7 17 0x1422bc298a31325a4132488ca06904e8b760c13444c35174c9284324284b71645382dc578974949105b922329360e224a6497e14614d2de418911924d93f286a3850850a9a28c4fd434ac9e8a388d9955a42bc9925614d1223482457f2d228c4e85b91a2ad630694ac2bc99564d10af16e2ccc5)
(br 143
(k 5 10 0xca26c584ab14b4f42acafb0e344af0649664b828ca12d42d53f)
(br 165
(k 7 13 0x9718c284b505393630cb79473243457715f28e22c518db264344538b514646c3f023a8e5585089b059344b7064a4a12e28a578a32fe2beb7ad64bc14f324a710e6146885656332a324bf5dc2fc6496e2ba15e9295608b57d6752421a4d89e96a0b514241ac65242664da722e24f444cbf2cc4e4c3139163264a485897111b2649eaee25cab11b15621a9c9221472dc2dca72361364b8539632de30cb38c60b314253d0d12e2fd3f3253b)
(k 8 16 0x8350cb297f0ce5793b1362ccc984ac8544c4ec2869c8ca12eb292b4cc1bc9c9460630998c64d8bfa7630caf09b2c406522caf2fc4ec9e9662de0c64d93f2562fc378c352409b45ca396512e2265ba662441164d98627657d1b12517e4e49e90d0851f44e49d933139214b795d15f60c5bd1326c1944f4a70f6598c32bd6932427e9e8579130af58c1ecbf0bf27a9f8975a42bc8d1465582722fcc397b434a689ea7e594388429422ca2449da660de5191b57cb5)))))
(br 150
(k 1 0 0x0)
(br 115
(k 1 0 0x0)
(br 143
(k 2 2 0x2bc2ccab)
(k 8 23 0x2664fc26d4b13b12f29e26ca10af14f46d171332fd37058caf45c5f93f2ac2fc998a34ac03289927a9c9432bc958a123c266ae94d52417d4f4a4a2e2fc4cc6bd4d26c6311b65c5942654d295230c92ae1663920bf51cbc8beae24c95d44cb18db13f30d3b17d4e4a48b18c91712c20ab192a5b1e13f51c192a59492bc8da7609b296a390a5751309b4e55f17159452c52c2dd3b23630c4b992574b2939292998c7a4e17e1a4598ab93f32444cc316b524b28db5a411a6496319e51d3708d93627230cb31462fc5945f9b69786bc53a9655c3244cc9ea764c9a90a362451d4925e4e46d8579392be55c5296546c3252753429a5843389f2bc2a2be94d4ec4edd93720a724ea697d17b2665f54729628e979430a315e2ba6d8b30fabfa9209158c584af14b5257906912f2c2a396327a16346c29d4909f5ad655a415e599130a12ba6193d05509b46c938a15942bc4b88b27a09e2853b2acc948d0d)))))
(br 103
(k 3 4 0x13644c51939)
(br 109
(k 6 12 0xa309b97254c4dc8b99727a9192b23e55848caea9e246cb8c59432aea58998ab614959421560ee9189f20c55c244a11122965792e12e224b3)
(br 115
(k 7 15 0x248ab041956448750914ac21c590a327a4f81124889f28c458b12dc28c28c4385184b8990c61cc3fac64887b2461624f44c9392b24194e2d228c588a106d26e4e491091264a28b18b25589e8b13250b04c853a72858c922e314af)
(k 8 18 0x24a29e919170a29672ac488aca4a5b868a6e27a57450cb715356425c8b8518a5172156488752dc4382d5674f5634b42be918cba5abf85784888710613c1746895e14b2bc6b099112344a34b44cc43a6eb885586b15e1392bc4d440a969292f3244b4558b505929e5c82c497936649662e2276648b91422be2bab485085893d22664ae22e4234508990c096252c52c17458ac631992162418324b744caf26c48ca30871924f4518c50a116a1b44395d14f0c926c4dcb1972488c52bc122398af20cab0428b526c628b912e2845188354415314e588872bc4492f053d6310e50d0b0b91432dcab146a59374e413d226192588899325793628c628890468972bc26ca12724dc5a97229c9f1390a11572249f25e13e8989791304d8e627a538b50fe25d3b27209929c4b93722e296439352bcc905ba8248c9e9372e4b3434aa92b))))))))))
(br 133
(br 108
(br 142
(k 8 19 0xac98e33458825c49abe1812c49b19a598329595545a4b715510e1491335655519a598b7088aaa3685094a224b504b8b30b425ca189fa220ce50cb321c4ac9b0b493f434a4b3218ebf8a48a10811422664ed252cc0fa9297525c34812e2390e24a4ea2221a2849b5542d24397f10d102aa92b1b42cc4b87709da4ab48568d20971f4a1886a7eaa86d3241425999a16e4345ac5452b25c9a94915550c4fd390da5c8b4ae61420654444345c89e4ac4aca157c892fc1725f85ca8a5742be63886aea2e41925fad646d511250cd544750911725585082385c8972fd510a893f1dc3396251c4fc5f92559c669960c7236a88b3a4a4d4a396628a284548b921a5245593528e2929fad20a321a12e5ca7e2cc928c712b51d1102cd251f44883297224a8fa7215121a3ea42918a184d51f55428e5ca9e15650cbf18e26a17e9c85fa4617ea79432229285f95908711f2cc50cbf2e44eca889127256ada878e7)
(br 134
(k 6 16 0x27216d4bd1105097e1666489c94932660937494495851511caa6846809659857577305952b2a58b1a9a445211ce56d3b26c8f92314f048a6a4e45a8cb46c5f8e72922229193309147cb9)
(k 8 20 0xa7826e2425a4bf1591615dcc91ce4d8aa9669d8b195515a43c87169244a8a4a12301f8378a25999216e9590f12221e325211129285982750f151324b1a4a5a4ad86393728a918599124fd613340a1334918ab0a951459487a4239d252944943e96d26e2da15525c25cb711a9b85a525121136c293f182558b51552fd3b44421e9081ce6695510f2c6b094f15aa68c124219a318519322ac4ac649552c29d89d922929454d425e57cb49550e709d2c618e6095f1ce2ccc92563942dd554953b26e13b28a928cb25e2d4a50631ce2fc9aa4647d490af97d2d243c8d9432aa2453b068c7394f23ea582c53b29e47c4a92132439d930338e712e28d5f2fc9b93668491a4a2aa88a7214f1822949f8b31770bf4dc4ecb74ac53c4dd6d46c52c97a8a075166aa96a2a25550f09584887532d4f48d1123e524b9)))
(br 114
(k 8 19 0x25a10687a7644c9c89c94925a9184e55929244ca297224626e96a3a26e8689684ed2d4fc9a985089a5aad95909c8b114232c8918121a4f53f1395dc3da3a086ac2524c08a1474489595a4524d108e92e4e55102928eaa2578c348cc90a48d126e25c4dc2ad2311e29caf06943c50a4a324c1052492a5a50857abe29c568c71860d20694ec898854b448c7934414a1e4869252844b9561a29c84b889a464c8509622d4284284c109ead24345244e8b116a2842acb74fd1d0c130c15e8ea4634448c6189eabe29d1311315e142918974b4c90950c92bc689590d153cb083453d085304b09861612dca11611325692b0c14950f48450c9b88792d29e32c9b90d29225a58c4dc8312692a7648c48c9b92d1968e9131391434b4899210b196e92809d936a5956929373044b49b93909298231d4548caf068a7660c438c109b12315726d2514e32c32d0d15a558ae84b4a712a9289baaa2b48e92343c224b530d11)
(br 135
(br 102
(br 144
(k 8 23 0x1390aca7e01cd35324919663069d8d192658cbc89d8ab992618bf13b5a42cc61ab208714e23a329662b25f89f8b228e648930a70a710429cbf30c2bc7750c0f65f82fcaf50c990a314d4b49fab613b324615451322944b859ab21dd1f0c306090e5489909925caba56b09421423e853c65d391920c12cc4d0498c129c630691925f8589323e8a905b95215255cc312e18c408428cba3a4ecb307b2442fc992543245e464966c0896819c955a4cc96723e624538bf29412e548e238d3d1391392cc2cd4329a294958b2935182534b489ea9626aa38aba724ac53429a5789d284608508c924d430930971525984b92a2fc2fc9a96912e51ca15cc2bc6d8eea785854d2569685083255f2ee51c9e9812cc52850a9a29e5f95907d1929ca8a17e0a1304549460bf3043295e2dc13a2444088d16e21c47d6b3045f89530c0319865089716e2c4549171a4518992944acdb58d25)
(k 8 27 0x133605250448565371465089b9662dd2528e24a4cd232864fd690e31422bc638b7169204538bf16a1c5450b8897102142a28850fa24c4e88d12a578b716a2fc791220652bcb10b312b1663322bd690da47cbca4a2fc53982264548919724ec9a92d23a32438c24cb916523e4a8aaa9e17248843995584998518a74ac57ca6a464ec2cd173022645482cd3b27a5652d0aca5a6487d01669da5a48d613026e48b94d0a213264a6a1665884089a9721430409262ccaf0935acb958448a3a1120af162af9922fc4c8a949423a9a8a326645c95855d1d276968c309691d50c719222c4031902d696692ae208739c5784b8890af1f49a99727e27a5c96616612528caf2765f847d252765b49a9861726d8e330539))
(br 96
(br 97
(k 8 17 0x47c5786d821d592c68f93d29648c55a6a2a45a45988333214f13d2a4d496d02e6a587a50ab2a891f112688c903c8fa53c146bb89a97114e2a4af03f166544ab5646da729288504ac9e8c0ab2a89a226ebb88519226e0d16ccb9a3e4f459a725152d04f4d10855e52d1792ee2849ba8e52ca884f52b4e411a2d49ca7a8f8a584e51f5656d29e2da11e2965c9394f4508e329ea284385a59952cbc81b48909d159154529a254a4a11e28c53a468889c8c0895ab253d1126627a8f8c9a969d80f292ab213b0f22092b284b48c91c60564a1105610c9143105252d214c29d3d0f238d4b0790a1324850584a785e0d2234410f2508531c64f4529520fa08f1f45f4b494e9e93b1c69c8b793514b0f25bd6913562448c2845d2ca494a917b0438d24b56556423eda87d4e436e215650b3acaa583f9435bcba8b7a6a2f29c8349914f54f34521)
(br 92
(k 8 18 0x23e4ac53d170a117e2cd6f1569a847d593441e8a912e11a39c36d1f29e9c854871ab22cc4b8ac851aa60caab29e91f2cc45859ae61469189ea862fd390d158ca2a5a27227296a760af28c04492e6253d296a289eab2598db1c61754f4a396f1452a5230a94dc1d464463d451435645a84394b5cc918db47c2cd3727653d390ac96d4e4509a516a634c289b89ba862e254c54c7916a9ca8a0b54f53f13d48c5b49ea768d84ec9714f48c3686951b5bc5493954424654d392a217e518e31b69584e428c15e165592cc5faee1bd3d1595e41bd434b511)
(br 87
(k 8 21 0x4583e96650c50a7656cc093313b4e44ec50c5993b1221a5392422852d13b56407d4ec62a7a8882cc45a763249ca2e2729182cc62a428f896a6e081059a7a29ca593211e3ca724452509da220b34946498d2220f29188d2ea2d53923eb6825a888a5a422d53d0a91212145a935296a192323e49563036d391048881e41f45923e0f262a720f210266459444c283e8851393141f43c92e908444c53325e49288d1925a4b09592a24e4a94f45848f9372e636c4b942142169285111211f40fa3da7213f50c9294e2426297e38d45052cb30a74f44e4c50b30b3314830c55ccb1a4215268812e908fa2c2508d145c5ac4853907a1848d9464dc999230a58a94843e890966a88a5921143157314539a106913259a7217e4b820cab24254831859a7264a4a27a143152b4a4a46c4f4bc8b498a5d4b6a7227a4853b18316618d3707915291a2238c28a5093314634425d7915b52c9c8e336d4f)
(k 8 19 0x5b8d22a44d42869691b2662be9e90e0b3286968be52c23c21c4089d2cc5384e94692892a9e9c817cb314e6484954529a264a51812725d4a889294f514458a294a28a9f83451f46c13947d9111a2d53d0e34dc2aca793f2c62c4929514ac27a4954548c4f52d44436d2115908126a439751694f45298b2c65446489285284685d56444a8a0f29c892ac6545111110e3514494b32a24d54f0ab344908fa2222969c82acd131c5b8b11112949e8e31b6484ac9221590a118c50c50d594442a42a52120ca507954c1ce31c5f94b34488aa24cc9a8aca722cd3b))))
(br 99
(br 136
(br 104
(k 7 15 0x46c909255a44ed8508715e29c4b46d1392244949bad203f0a514c9da7e5596d30c4fc4fcc32424e51d0ac90e4ec44aee02321c4b4a506d14a5789f88715661861ad25182869f956276474891ec25a6189e9372aa8e84493a276564a505f0852952122c2424b44ea3a2242bca90c31cc30c550d25dcb69690c329523)
(k 8 20 0x2724ec09e43a3a10e29425a4f49093f05e4eca52ac9511d23c23a24c4b9232547b15a29c2544995e27613c2942b413c8921c39cb0ab225c5a93d2428e83914e5984e8a506a4892cc27a8e9211630ce23c4994a6289e0e44947b0872b453a8a05291d2462b444a7ac192512d18a27a8e9230894944f0a51ec5392b28c15e9e89ea562569284ac872b42b4a730c4f44b4aa8791550ae9126195626eb492a23a2d252a4a1564b88e85486b2ea484a51162542d28e88928c234af3142245293b186494a704e48b2b22aca293b08b0f657a7e3066184fc44955564a52b40a92725689c842a7a4a86289548492a3a06d31430c54a7a18a90a8a9192212324c4e4ab0aa98a254928ae912246c297706b25c21d694741524389d2cc2cc2445798a2b53b090ab22d45a48904988921c60cb316a1e4a9294b1))
(br 144
(k 8 18 0x15e294b297903d830a86274c923a21c618a50a53144ed2b58423a6292215a18623a4a952302046548a709d99222c7b122194af0e23141225791f2761241e87911d4fc514b310a25c7d040879314b494a9e85788f8a91222943ea76276629592564c82f93b2e60f21ec3283e9393028e8b54f4314a52562768f96228608b50ca512d01ec5595e0f69da86ada3a0b2ad25298604e8558c2a18a92bc6196310a5ccb2a4614aac8b1852a7656d2b0614a530d1f3445143d8a28b12944c89114558c295690a925d25)
(k 8 21 0x9e89295e15a1e415a39d5f1129e93b12a8e89ea5a15e494b10ac9121565284e4a308739cac93725a27a8f83d847c7332639d3913d09d25a2244fc55a3e6dc73a725196356cc28a8aee15f1562445495e2ba8f93d48c4f49694a8e83d8a50398b156cc193d2ee8e93f2c69d81ed510bc827a56c792bc96a864cd392aa31e9b89c93a8e9161124ecc29772c6564b494b12d4f45298625a30c2a69f977474a8a6a1861395448f8a911259c7397130a5651d494d1)))
(br 144
(br 82
(k 6 16 0x9130c53d2509103494f5842487916a508a2a4a575590694f40852856125a4749e925264284c514b0611a4156ac8e626426485344106688b306730c2cc6189309355c55cab3144687b2a4af)
(br 84
(k 7 22 0x2cc2cc11ea29230c94fc0528e8f20f22cd3b1229e98a093324559591041dc5689a0a724c1ec2b8872b43c8ab956a78104b30b33251f0931660f624cc91562c84b82cc4fc7312eb0856916649420e6166a78508b3122649594942ac4987925a1163b93b0824a83d8a12dc4fcb984597748c53c919066895e38c2865782b4af0a7284b38c548c38c6d05094e21cab8b734492819caf057aae50cad0833145b9664acc3)
(br 87
(br 142
(k 7 12 0x184ada8625cc92b22549c84b939161214489690f262848c9c8972225845998abc85f5390ac8a1a72ad8f65dc2641cd470c253cbba466882b44c8919220551e45f89198a58a72062a725890a18a4b8b30d11430612b462a722c24b9922d53d)
(br 167
(k 8 22 0x1a94f49a93f08627618a4ec9a9432455d09fad24949a8bd91b325a5059a7a1c6574c51a25842c29f9796942154714d15d27a4293f50c92b2a0bcaba3c8628598ab25cae992445450ae9a24946a42d4972b63481ec79135063594b992532488a8a0971a2648fa398a696124aac8348142b097e328e314e20c598b099d286104538bf1660e84186a1869d82645a88528a5089a142bc818612664ac217e9d8c25e45a8792b450d3d0c913d5e47d0990f22442cc974942844fc7b0af96224461a46132649a20b09929f8b0a764f42847924a13f1e5791a262b021920ca5f85711148ccb88d8c52d64b8a72860aeab8b70b30c9314b0ab6a583144b91168cb9859a7a2e6bc8e313f50c25d2513f34539)
(k 8 17 0x13f1431b4a681ca465742b61a42b69e8fa5a49f9925e44a88f93d2c40ad992b094d2d2c083994b12e264692840c60f639ab620cd14ec2ae9e8ad82b53d1a43c9112f24e44c89e9623453b5dc14322d5b27e06d4fc9c89ea46619220a10e359496ac225a68ab20c89922747d0b20c88b11226491127e9e97931471860c599920d4c284d25a5644eac2056cc95854324638c3e8972842443b82dc59942b082ccc9322284c547c56c62859091102145610914f429624cb091f286ab92314e11f4ec7b324ad51424c4e4b30975644c9692c653525)))
(k 3 7 0x1112765e4c3132568a1))))
(br 87
(br 136
(br 142
(k 7 17 0x14213a30c7916a26e96830c7924412a58a7209e90e27a5196648c2045a89caea3c825cb51625854512a0f23684e491aea4892d2e45b45f4368c5244b489d0c24b4428a134a2b2ae89c8852fc18a9c9622c8ae82744f52323e07b5f48fa7e322368f224696a7213a529a203598a12e56a8a2ee2e9810790c3145390479560da5c85c926142598c35645a49693925418a499232c4a9)
(br 141
(k 7 18 0x1529daba29e2b22ee54a762869f85ca46a889dad227450c5b87526e72cdc8b134e3145a8b31372ac57457d531594f54f0b90d153d710acaaa50d3b4e40b716a9d8c54f4a18a31c6968438c49a913f2c454d390b15a45198a1b6508568f2106ac8e30812cc554b50b30b3164b889194b1711ec21cb31248f84f4a94fc64448c7925ac089c8fa2462ac598e325c244b12e545)
(k 8 20 0x9d25c599850c529e166619525e430c2754509724424543166b480e3175372e433e5ca7e0910512e53d1a22fd3b13d2142a4598bf50c14330d3d0b219430d5918a2844b8b958c50d2509f9522eeb28628b210450c5d0f2564718a317e12e50839a4aa2a5a2d227a6195957427a4b95d10a5a8488a913a2a2a196924a4b45a45aca91621e45983a8a91472acb90ab2d54516330d23028a2d6bb8eaca86315628ab68c348ca7845a6e9c85989c98627a2cc9d8a15645a89e85915a1b65c5390ad5643e8ac9420c32a4588a593f314186ac942b0a8a1435645a81749188f2a44b86d0ee2d436cad0b34e5452e42c4618b74951f)))
(br 156
(k 8 21 0x2dc6191d1522c42b29693b0aca5a28ca193b4fc9a896a3e45c99873a460a312648c7909139c27e3c83292223e919568e848d1d2d428a53d3514e664b892d5342441cc8b0bf1624992e1614b4b305652d0815153d12d25425a9e92252ca92e41722fc48a5a1723c8b10152af8b50c51e48107b644558914f40916442ad3d3143d962162ac8588bf27a2ccb9474a599217e48c0f6358968b4a8a28ab8a7a12e589590792fcc90971b459a4a11b2864ec0860f2518b150c3987d11e5cd1d56c4b49b96d18653c9d84f57929e15927a3da863151d1c69f83d91b25a9a81563da3a4ed1f26645c92825a558ca8c095657c9e92d51ccf8e70b129d1d48cd1)
(k 7 17 0x92825c5f93a3154513226a488b11724f48e8a919213a061952264a52b64fc51d232765744fd3504d55527a9f8aeab61461929e8bf48d1d10aa89a22d41611555dcbc94315956c919a22d4598a124aa88ae93227a48c9b9253244eca29752b22d46497225d2d)))
(k 7 19 0x5652d13d2f28e9729c8b10a105689721ca9162244528890a515a28c0a7225450d24ecb31b62fc1124884492b14a48ca930c276449629e8224c314a25c25c930c328c4dc4b853c1789e0de3294b23e14b5551b21c23623c8712609e548a7ace55c11d372963a96612d0734f49d9661232cd4b25647ca7017ae230c9c84f4b311e56c9688923e4ac918570ee5497909b986c295636cb94440b3474548b14f4c9))))))
(br 141
(br 102
(k 8 17 0x2bd5925c4c8b11522e45a8c11ce4d4968c909ea463260c157d23494122928894b44dc58aaa0bcae22242cc8149455491a6a24a544950894b4c90b12d458c4b53d26a4eca294f2da5c857cc916a4942e5234740a72e51f09a922aa85c89a936304c90c1494e74e42bc9194205dd3b1222bc6a49c94358c8e92a1524c87119118948ce49a91f53d2f257c5086089113b15145c4c8c70a103293b2cd8512e08d18c3789332631c9b13b5dd5f16e18296992294a6a4a2d521)
(br 96
(k 8 18 0x53ca12bc16e29468831450a4234471a5a0e31125654b2d415657a9eb1853a4627a7393720c48cb9068821a90a96344af13d2e425a5c8a121a88ae22944349293d28651450cac96717215e31490a7a56c8f89293d5152d11128a4d44ed21145564b512f24aa7ac61712e46388888317138caf05c9c6314928a55153714f48c5c4e72442e4418e30628a58a32e4314469065785c8b621431c2425b8e654c5982dc68a964193629e4f4ac8a58c51364346895e23e9da225582e53d02bd11276a591f071a96b6863ac68696a0d147c9b9430e313692a5a17927a29cab04ca962ad1f0b95641d4c5068956418999167389b8af93d25ea284b97291a7209b04da723e92d0e22964dd0d10d224508e313d27259a7621a0b24f54f2b22764d49693d4946a5450a7a1a4844580d6c893647c6502093614f26c9e8b15e47d086a76514b34e4594969352b251453d6b27e5083e850c9e93353c9f93b485512bcc9)
(k 8 19 0x5749c94b11d2a296850caf848a3e9c8750894742bd3f14a7384949501e4d1565390aa9394753d296086a969c9594ec97992044936474915140c94e45494d2d2688a8a76272ac89710e294488b528a434325252c447450c9f89ca3a23a48cc0a7a23ab18a5973564929920b313d2b4c916a4b491a8a1222bcc5056a465883244b47b474a69632b247c9294b11a68850d1d048a46548b116a52a422b216e5444a9591622a49e9454fc4d92d16a1392445892e1369d8578ad2cc23462a460954b4918ad04b95aa28d104998a5494a12e12e50cc18b34dc18c4e49b89b9434349148c1634f5230c51af2ccab98328612a919394dca925a15d50ce713f14a4b4d147511)))
(br 144
(br 102
(br 146
(k 7 16 0x16e2640f625d770b22444c8712344d8cb16614a2645797e0b217e4ac5893229a548ac966508418910b2106264a118e52d69059a769c815f26c4593d286578bf23e6089992a10247c53cb11222fc6512628a5648996903291a24c588a912a08d2bc5957c24d3b2cc22c5f8930268e6244238830ce1364587f14e25c2bc4b9330f65f9822be5ac2bc6302f17ea293b0af44c52c8b2cca1049b2e0bf13b5a4a118c255134b4c9)
(k 8 22 0x14f09d9660eea191f17715295a5a18714e969732ae58c58d1d0bf2bc5888326428e53d1d5a412296a962be15c52c2be89aae47ca18832bc29e50caf2fc3b8a70b324c1cc5386f0ce1dcc304ecaf966305132562f60f63b8672664acbf22c296a78aead24ac97325612840c6a7e14e2bcae935264a286495f53c53c2649760c25c518a94ad611470952a44c84ca5619453d85534a118e095942538c750d2316a095939046a5652c4193916eb191d2a425c911022fc38c29cc712e26c38c6b0a747c22e29c498bf44c8f89718e53c9d96634e27e4b83a98e5b9924a809d9164fcb31366486490211631cbf14625c5792a47c528c11624b46512d18e304588991062fc7116a9e826429c1ec91838c9929c4b95e4ecab91f3044a89c92212658844c57b226049f8a794b2ca11d6b0af48c47d3908bb3a2cdc10c12662c66398127e2e691a8664a7a2847d))
(br 96
(br 137
(k 8 18 0x16f49462a5a4340fc5b8570ea22c3f8a702e95924428d7b0870d1122194928c527a5b8e60832bc754b453ce309fa9629c5250d2fc52c9696ab18c38bf48c21c0b518a338472e65f8ca8b48b51e40ce5f8a72645e4b98fa2a50d52c142564548990f628d4b1362d4ab0a286159109a5585d52c9f93316a3a821454a7e61cae9632960b54f51128a5cca1a462222acab93310214b434b52454704397e28c918ae94e55c3145195d2665ba560a59365b82924345247d1a42fca152c2fd6f0a12a4284349612148b18d14b1490a491aa28fa0fa2c8a125a9289296f0ca5d49a9455841a44886547355c3e8b714e86892846869434a907d4f4284852bcc9)
(br 97
(k 8 16 0x10d0f29c8b51a2234a38559422961229993f18e4e495a461252852d09e90d29c23c4f54323e2bcab8a32ac21a2c8791c65a89185592314e5786892322cab9332565084e49b0fa48c2acd123419c638a70a3246558b50a728e5085aa3e55d5f03c86252b524a11c64f44ac14e4192b1a43c83492268a5ab181a2468929429692b27214e3e94916a4353b15714624431c2445352b0a9584a11492564943c89d8870c64684895668a5a53c2353912511a3e89292d5a452cb556457c5385796114b27e19c8d08d22ca113f08526c718535a402f2bca113411e22c29c4b4412bca112c0fa92892896514591490ab11a26d4f08d29e2084d8a3a9e0c72353b16e27e53b2a14d0d0428b7156234488af08129c7d4f4c9)
(br 87
(k 8 18 0x16611a648ab1f4b08b525a0c910452cbf27e50c9a89294d0a35852d28452ce304d85994b32450c8b94727e5f8fa2a4ae8b525a9e8558598a1524c589eaf227aad94d13d50cb0a460418ab17eb195d4f41529e8b32b647cb095951c1e5391421422ac411c66289994307b0a34e44e458c7196e60ca1957125136344912ac338a70e31662849752ca389a93f2864cc4345082a952565691332d6af8b996112528a564999470f65cd4909743452d5714b57cb332457c434a12d4122a394526a6dca19a51115bc9f85194e5dc29d4b48d4f042afe0ea08531c4348f8e351d7f14e0a75fc5585590e41820cc52dc2ac9710d16320ca12aea584fc5249ca96868752d4344328294a118a1a2bca8e24a285612b60b351d434b42ac3d9570d124a968e32442de478b49972864fc2148f284a283c9851954fd0d1491694947d1612d29e85cca1850a9253c435570b32729293d0a125c6357c5652d3253b)
(k 7 17 0x57c5f8ca24a17eaf8fa1932fd0d1a217e1fca10ab99255821a31cbf1561c55f2d412e9286498e56c4192b4b41e45a8bca1a47c07d1a50d0638e622c5387f19418ca132419c71ac632e49438c792920b25e4a48c69c84b87b03d2dc830833440e6638a716e48a96276111244268a32ac4b4830268c54b49714236c4cc4fca290618a5197e27628e2fd0d2d4a50bf48c17eaf82ae2dc539929da9628c9f8a4a462454f))))
(br 142
(k 8 18 0x264c52ac0591ec274a52acd10931331f44d82ad6318626c5f04a92d2acb33243148693d25c2566482c44b84b93d1264ac53992a49794fc18650cc956c09555c8698103095e56992192a48438c92c4b309d9321e4c50ab34412a548c91a29683c8329321565494aaf8588524b3324b50b10c1a7a434b38ab12a648b093d6040c96043252d17ea19a21523252b0c90c94fc2b47d21a2be24c1f5391565889c89cac6688afa86152b0a9216a2bc4d89113d29216a3444d967264ab12e6589c8a92c227a2a50d2d22ba2b5490a9314156bc93d2c22944e9491521d4d144523)
(k 8 21 0x1632b657c4c8ba89d25a598a48955a45a455cb34442ad4d1a206155f07524c3e9252ccb995b07d5a4488ab32421a4fc8fa9624c929431565347b13f0f20632cc2cd4b13f28e535232b42be64952494588ab0ab31545021a9db0a29650d3f0b356cb4992ac89d82be4f4a1a760f65694924a6496615a315232fc564328649a29685ad3d1234fcb494b58caf0ab0ab95a13623c3e82084588f93d57d572b44289516b4944ed692ccc90b34b44b54d2221495a4969a21a215664859895256192868ad6bc12ab18b566408d58c648a25343e94e9180fa2544358c56828956489862221a22c6494ab08e1446284c8ca1bc3c85492e0a912e9d854a22958688ce0a7244c34b45685692b1325f82c54b2d408d58c244ab30c5689948ca5))))
(k 7 18 0x5c4a739c12e4896132c4584b97e14358caf04ba56a8865ab22cc584a1a7608f92e4fc812a28e9724940b1aa2aa92a2bc2ae5449e95e52c55c9507f4fc208912e427a5c84d18ec084a84baf22bcb48414942042c24898e2cc890b1af252cad8b3286b899212e12328d432962bc8b8a18a74942c65493516e30c718af47c58c9f8971252bd8b12527a599829c8a1))))))
(br 134
(br 114
(br 137
(k 7 18 0x12732450a425545c94b0584c92aa091324c130c4d8368a498649cae9210af43c43cb92ac43c304c95dc186a58304af32444ad21612a443cc1295290c90c9304b51b205a9a1304b495b27e2854b4441469f8a509da7e9092929a28e2523d8234399552d210a55c7d4a49f842a4249cab09da228b839946608449722761569f9b21b222c908af324bf0a109397e6089da5230c5485a8ab364cf)
(br 101
(k 7 16 0x27e50cd92765043888112226449ca087b186a58364b94dc2fc9f85f9b220c25c518d92ac5a46ca5226e4c96111a9c8a69592d44dc5a85aa4e13b524a10245272854309146c4ec9ca3a23a408d94440972851d18615950448820ccf2b69b94d4ed210af05f8f6938618b092128257a9a2525c8508998f68e84f51d24e0b94742825a9214ec14d27090a765bae65845085b8932fc4eca98b714245caf25cc9)
(k 8 29 0x49c12a1526085394112f252608af29a6485391a564305510c915255949272091324be95f0ab2544697326e90823e2445593952ca72fa5cc27a53a1e2a49b8a5224255110ab2b424e559721725a9861865f8a14ec13b30c5b8832c62c45788f324504b5061a4e294bf1429980b74a46197e16b0f633c9098256ca69574dc2fc971422422228f95722e5aa7617ea09362960a909b304c314a9d8a69212bc324b90a5986889571374941214eca59862852f22e29693a9e28243ca301522bc87a76649862946787912e2845a85c8c314a5f82e4c328c25c9b13b24e5588895b27e9ba3a11613b13b47c5cd272666485aa6e2b41129497e24287848a2261a861823649c90f12e474638931922e45382720f2245415e44c8a11622a45c8d9192272908974ec4ed590b71728e8264448a14ec54893172528608a54dcab0888a55045a94d18251826cab12631c5a82dd214749b99e49d1b)))
(br 108
(br 137
(br 103
(k 6 14 0x7510616e49c55488a3a5f82ccd32ceb18aa8a31a65685fae617e4456903593b16e46c6083a9025844fc24d1b445550870a1474d311149cb513f182a38e7)
(br 89
(k 7 17 0x1920ae5582ba5e24c09e8f822c8796a07b43cc1030ad250cc91114fd4717e0ad61c278c3a7e978a4855a962524fcaf88da764bc11c8b3244bc4fd3b2fc2d4b90b943c2fd115dc25ec196f2b627e4bc9088ea764457713b43c9e88334c8705a43793f28ec390f03d9929d90e2e45f95712633826c9091122c2b4bf16d23a508459562e4112129284730aa2c4369922528784d91623cc114b14230e22c908b943ca91465b8e7)
(k 8 19 0x4d4508a7a3a192a49472c22042fd1109302da979164d4298835dc872962ae5592708dab2222284890b91b452c55a925ba7e1472224494622225e9f9a613521e5b8276a48ab2dd3f0b726c518f607324216e439421f42dcb90ab22c4848f16a2c44c82dc2aca485ba42af992106161104c95544885a8bf051c48a525b8a4a426485b90e46d4b26c2fca30bf0ee2444783252912248423d11276559a660826618294899a764d8931522e411e234888911263d8892b41e49f8c128426c26cc12d4b700f6879165b88f12630487146ad8e7)))
(br 142
(br 145
(k 8 18 0x9b0568bf1e426d5b4f57524e5ac0fa58875491051922b595a2846788d9661625c831c7b19e28c5c8cb0d362d7518b2d64ec5597e0c71ec730bf62459c5f99149415a2acc709e8f66583d9662fc9b5441325445dca115a5756b1562a45a89d93d2fe5882ccb12e42e5890e626d4909b1550c08fa2f94f2f65a4ae9270e615d22c699360725ca922452f0a783caa20b325d5b4ec519532d22a253d3f09b28e1ac54aaa0911a6bc9474bc4ed250552ea1524299128e55426cb54f511)
(br 115
(k 1 0 0x0)
(br 135
(k 7 15 0x438a117216e4195325c3586d13e12e12e2dd3b2fc2dc17c870e631cab09f8c693f25cb70b7172bb89f9561592dd6913e3d89e821ca10b75c5590b72fc890910c71ecd30872ee48420c458b751c4986b04857521c2c455cbf4e431c3d85096e27a43aa227a5ca762be4f84d444ab24f44f5392522fc615212acb3)
(br 105
(k 7 15 0xb532c4b8cf15925e0a14bc2858509b4857727a06b26d572cc26cc706596b2764389f1365f84854f15526c3c87d16a6489783ea7a0fa9095a09b13e5984392e13e3e9621422b4589220bba5e4b94324e24e2ee5990e28655846d2f049d8321c4b8575ad3f13f1ec4fd5307b56c21c284bf33d73)
(k 8 19 0x3784baee194aba2230250867ae20b36cc9b2b266461c559ab25e5aca98162439110871f48b2c69f94f0b5a86358cfa66166044a223290e2842d459859942678568b51cc5b4ab1352e53b1330a10851f4998b913f5449099e658169990975dc9b0ad13b01bda51f45598f10e679421042f25c8a30b23b2684a14fc342508ab1365982645090e1365c87d13f13b545751112d44a4a891125c510ab1b44fc25d7f16640aaa5f84985093e2ea5687b16e2c457c50a7e15f5644a5a12f22aa0ee49d815249c83b9620652cd2121c1564b8259664d9921521322a2444871562be4d97e1365c97104cc51172a884fcb5152888c95544446112725e51c51c634196bb833b1a214bf4bd4926627e30264a52089564324970f64d89f933544a15a42a4978559962c491)))))
(br 147
(br 103
(k 6 17 0x2365a89791118228ca8856942644398950b54f458c196b685a9a6438a32fc2fcab05c9424443699956555147306918328d305531a1b43d9723e8e7)
(k 8 18 0x1560c1554156a88c148c9b1621921569192f0c92a4588c12442445694623c2dab584f84b93b16aaa8ab06710e5dd3726c09f304ab2e42a24fc5594d5549b92628c29258c9b1495a4bf8a30c9484a89112d62ac56a465f8509371591922fc4392e05f90e2d45592e544ad9471472a65453f5542ac588f62920915acab1214442449e8bf1369482789f15b1eca89635352332c156488c117e29a0561825f95654ca392313eb589d9232e4ad8488791ec2e47d43c2fc4989f04ab424ec30424da113e4fcad90e2aa9787312f48c3e8820cb90e558730fa27c46d2f19648c5714f0ab31c3b89f1121f459cc116a122658bf1b44ec65a920874ec554a4886086bb9a1035a92978305950c948c5709f2c6368979222223b8aa83da465581dcc90c925c6085f8951b4254368f6a9936698e7))
(k 8 24 0x638b70ab1472664e4ca85ba4269c2dd2f12c5551b15516a4e434cad4442d4888ab64c51caaa7a5989084f4888a152c1fcb79a65988913d64c7b0c9090985252648a4b2616d51ca8a6e14b324912725b82454b08d937234c90c92ccc701f4b71564cc979926bc325931065f89c98334c5dc88894b824d499897b2625e2dd2514b25e4f492a36aa98214b272e198111e54c565555344dc304ac9213243d95556c1a64b82423d95a242648c111b10a598a91111224849531c19cbf48c739364fc67a7612e4dc3d85f9822cc67850a3617e2be9f85699e9788896a04f49f25c4886d27e51c5a49f95633d2909c9554a4bf13f16633d1b13f2365aab216a0872cc67a36b189c89b85197e889472924d499a9e39c5448887b07b2b41192914718319e56a7624523022cb70da2ac56c7b24617e6089f4a4b194f1ce2529984f5292cd0f0b30b526c6793d47cb9))))
(br 105
(br 144
(br 84
(br 142
(br 145
(k 8 14 0x28c7512a32439c512d2222678a194127e53c4f426d2f27ea4888a4e28418e498308f643c9f9271869d8978ad1114f4a7b422767383619e2842443d15a1e45789d87909b5241e98e11624c6796a09b12249992348b093f0c319e1863a8b5a26295490cf14a1d51106b14218a2851112a53cab0ab11e13d2ac7b14926caf1cec38c184bad60b31ec998a70af24c324811869d84dd7b27630d5f14f2ba5a4a195f46c524b08b12a225c1395609526c4599e14225c5588f0244f)
(k 8 20 0x162b9ad627e6a4575492729d89e99e15b5cd330cf5a44ece714f1630932bea795b5747389d8e72c656d6112704b8e716a30c88a762cc45aba55c9fae615f17f53cc3ac268457d4327e9984fc444b34ecd08a48b533c739374e45acadab227e26c9cad297855c2942fa86498bbb5614acb86b14e1390d229d3b0da4fc4ec2b47b14255c4fad6ad96905090e2ac739668784a825c5090e222528953144d84984b90e10e2ad3f4ec4444eca12ae2bcb31571bc2ba55d77050ad61e4ab16b4fc7b09b1564f8ac9571374ec9fa5e0a527e629ce18e2944e4a896926e4f48709b9264f43d89713688831c9b55ccf46c2ac2bec399721c9982b8bb88756c99a760f66189d8c329c53c2364389b08713ebb89557ccf13b39d13))
(br 135
(k 7 13 0x8716b24c8f8535231232c65647510e5782b51b0c348c9f14d28214a1ec9188f26e578578ee55861863d2323ea19372729383b8a795f2468995924e948e70e7052926192578c31661683d81795f0ee498c515b15cc704a94a4e415c2aea79269f89384998e9184995b0bc15cc1164164244c729c26e578c716629a938a715f2b27389f98630429a9e9611ce52a3e0af27a4a84994e2cc53ca52c53b)
(br 100
(br 137
(k 7 14 0x6083d83d827c4ab025659b5346098604113f5654127a558284c32be24e5642aa9a305290c327e4882842a8ee29c488ad96714e57a46061a46a19331a45349f88dabe5fc5dd9b14d2b6c889fae62eea58ad95f19c5fd572462ad3b)
(k 8 20 0x4118a15612710c4191b26629c07e1e4478691ed1f4ec9b12315c24e0363d9691235341d45f1224d84d9561b44b9261bc0f29189123e4f88dabe28207709c6d050a364b899849c8daeeb997d2964dc408f62eec78ad87e2cc12215a3485563c29e49849a36bb85693f0913021a58d1ec1a449d8118124c4887e9183d93d1562b8a7826c9312223c9f98148c5985757c15a285232c65649f2bc12656ca095f15b4dc608b314e9d8558b2a76a789d9272824a53321c1424ec4f89326d2f0910348cd8ee2bd95165245231232520d252ca1a92182b992f49c2451f15b1824fc6a52f060a6e27e8fb3a48c266ca93f2824e54f4ec5244589315e4ec31c5f26647c0554a45356b49c2553f1270d64cd4f1ec4bc2552714d29c2444fa4636b0209da4e3d8939695344fd2f564c3))
(br 177
(k 7 18 0x2b4c308f18610657ca69410c35ccb0a5e24416a258b329416660c9b9063149c9ce9d85086d27612273a96276186979692822453316915b33c3a9830c75343584f94a2ac1ce488b34ed2309194930ca093f2724dca184da662ad4f13b15627c4389f98657848951169286978ae94b444a484dab24e448cac8b9a729d84d8a12965649da9a0ba314ac8499222bcad49c13629c9f09b23e6786915e29419ed090e1564884390639d13)
(k 8 17 0x209360f6638a082963da76ac95e02d19e3d9862260f227caf03d30c55047ca115a8993f2664bc21c73a4e4ec0c54ec498c705088d18e9db02568ab24639caf5fc4bc2851315eca814207a4096912a618b36342ccaf16a3484794a24607b06931c564c32f29d89f8974a4ad1622945a92203d8b34ecad2d621c1a4209864bc5289b1ce12a4890618a5a4578c119e504ad94d09f8b32bc2cebca3623ec983da9a56c39c8f8934bc55c5999e2d4154c14ec276738cf50c61ca593b30c29a53c5a96932a46c9b13e30d3313309b33cad8b59595cc9d8e749d39)))))
(br 100
(br 97
(k 8 18 0x8f84596b06d2ac9783b94e30250a7e057a4e488ac815e19c4110e9d94f2d29394b26615e52d1318447ca59332262ce23e639274ec5251d0935ad3f0278a103e9421b41348f2bc611021242a89b12aa68f609fa7644c5f12226cb50930a191a1dc3689111e5784894e1224a89b0af27c1a42b63095e29ca104dc9114e5093b2ac11e9d89b0d65a8348a70aa24e5691d0fa2854948c09a10e47c7d29c4f80731dc5709a29c7d0978d213648927174a104d2d4c1)
(br 157
(k 8 22 0x1a423c4894b11b25caf0c726e3e8ba96b49c2c44742092225ca68ad12312e3143683694e5792604f25c6089387712e8f8b32465581e52312256c60860a3e0861225a926182599360af2ad130ad18f1621541623c956284599362ead38574c29230aa6386712e32c1740fc41882508c510204e2b210434e20b02468339260ba4b81385d284ad0c706391f2b5a715b63c2348129a3c8328c51b45895e08228256da70ba2545898f15b25c1a523182488ab87744c0ad162578568a1185810b10574a10f23a95e3485791f0da24c7d08f8a12bc5892215a24c57a3a0c726c4e4af12e3f9135dc7b0974bc15e598a785095e4f51b02847b5dd5b2962b69b82547b244998b98b98ab27e29d5b49c1d49e92e127184598a70aa1e449c2a96a2554d1270612cd2f0b526c1fc5898211b52c52c7344c87)
(k 8 15 0x910fe304ae94253ca48898ee0cb29a8d8c1057ab629c2bc8e85f53732d1b27a1dcab13923a15e2cc368c12ad0f11d2269982bcb30ab3051f57c01f9568d9292668e92630656c89a4e3022d4608509220aa2447313d0aa11b26c1b4a753c0c22095a2c453ca10c384123626c61cc5342a79225784d82854d09b15d46c9b94353caf1a40f62acaf14953c244609365047d1490930a12acaf050956658c08cb29231a3a07315b49c509651dc61c910a71a42b6534b0b0252c358a72bd1348c2c4538b51962b427250d5f13f4cc26c9fb064a4525234752f)))
(br 96
(k 7 17 0x25e4a426eb1a9212f58d3909b041936b183c92208d9224d88f12e2fc9988f96609146c929572c426c5889111a2cd2f4e40f22c2a49065290f4ec44425e4f852a22a497112f4e43490f0979111364f462b0621cb893923e4885cd3903ba728f8a48d228452a760aa1563149117e29cb4843c6928443ca529294a4e14224e0790790871cc3b93eaf93b1864881e5296543eae21221e4831112d2b189184f94a49c3e8ae99ea486913d43d13)
(br 88
(k 8 25 0xa524e116ae88d84ec43c93b1ac282509d9424752f071164a507a5d45744b8f612e13e52ab60972beae8af07aa68ad88e94a4d87d0af23a43d3f1e41e41e4712c20f44ed411b40ca314590595049104992715a474a10da36c6908309793b1262fca513b284790594fc14a9d8d25a81e84fcb52b62c98112e09b083294b881a4972b487a760a78774ed5d1514fc48c56a824f51d03d44c795e42f2898ac94a25c44caf62415e9193b043a4e0c5136528834ed8d2ea14a24eb196a1f42c64d87a24e24e5694d1243145aa2624e58c6d13f15d2b655d2715d50c4ec3683183692e2ba9393d294136285112865783c9561f5232268ea9207d1ec4b88789d91b25c2b2488be8795e430a7e8e89b04ec591eca494d0c29384896a2cd39)
(br 54
(k 4 7 0x564a51644b8791114a491)
(br 48
(br 60
(k 7 17 0x2c82b2ae8b26285658d0b42945f8ab10c4ec9196a2b227c41844cad10648cc552c10c2c89d97e2764b862a462ee5ab5214a1a40945fab20f41a45296acc8218b52462465fb120b51568e8c693e2b4cf11315e19e4f88305f94a5691d156948898a519e8f84f99650939)
(k 8 20 0x15e30c4441460a511092b495a2d42b4c512a2222464bd612ca4942ae9b887a8625ea5aba10f5754d0b522253448d0f09449c8e89d97321e5a443c8ea6e3062c8599692fe5c54b12f282bbaba19e27e49c6795d16443cad8cf16612743c5694a9d8a793f47430c314ad23a9785a55d5058d06792f1863485f94a5a84ed272ba24e9faeaac86188891d00e4a50c5164545854ec19e62a5e475590a55c4929416344fc3daea23ad289202bcbf25e49cad2262ad8d10e0c29572bd3b0b344c49d2343c22639c43852a1e5989d8b225c4ed275c44884f847d712bc4388332c4ec878afa864dc9993f12e49c2cc9da5e2ad1d05994a1064399e14a07747c9192220c2ea149230924fcc08cf025294a68c68cf574ad0c695a21c3391110633c5289125e584a68d222687861d7326e8e9869494212e2223da7205944481))
(br 156
(k 5 12 0x13d4fc658939868895a488179444970ad1eca0879244c529a33c59895)
(br 42
(k 5 11 0x48cc30790a71964b8aea4e31418e9d85a8c352c314314a549d590790f40f45a57113e94a2248949)
(br 80
(br 172
(k 8 21 0x5746589118612413c27662a4e1262445387f1162bc4ec26e50d1d15a3c98a29e61aba13b2fc618622762483c861a4e1294a09e27648aea1b62ac23cc30f458c2b44883d91d30d270a513d3f05fa3a49c3a89b13e2b4cf0a193b29433c9d89e0f427c61a9619ea688ea7e5a8488bf0871964bc1941c83cb1a6289d97e18a2489398639ca507b0db49c738be1b621e9d83107a1a4248c3534730cf2cc1271e43288a0f43a85d072124538af13b1226586797e2cc97)
(br 147
(k 8 17 0x2ba1232522b4a50a2a497117318a4bcb8922534b283c925079094979652b62863146d91d14eae88ea92534474b50488d629c678920fa15b4a49113633c53d1d0b2baad22ba252a496514b2451f14904b8b499e3c9890b51341e8ba8921d4cc8b4a9229d8700400caba19cb187552479092534474034a50b51641e8490fa5690f2ca0ae94a3c83ca3a36c3ead227823a5a48797e3c96511d524a68ad14e0875a4b504d97e0941e84933c2446d94930c69)
(k 8 16 0xf6302584a8b1a5341e41063c9230d24bc2944f6356904f2d42463c87d186a48b30418bf29a15e15e1415251d3144f04b32c1e8f2091899a3a6289e32d8904f84889b2b69d86295e3c8cb08987a43cc312f4740f4cf4a459827853c61a464ec8f88ea26a496aae86291d2c653c33c5684cd1d2fc4745695b26658cba8bf5a448c8d95e122658f22cc97046c46d4129ab493b1e44752911b0834ed0f04b8f223a0d93b07713c1e4e748c32c314b18f22ccc4a3e16a186918cb92e16a658439663485f9231562cc1e4e744c73)))
(k 6 11 0x1e4938628791ec2f2b48938cb1063c94a15d5c4b4a520f61a45a82494a15a3c8b4a52ada222762520f44f97f23a2d21e4734444452748c15e0c74ecad1273151125c91))))))))))
(br 135
(k 8 19 0xaf27ab08428b58ab634a11731812849116b55c13b44d4115e684a68c099b29a4cca78aba2659d6106191321c21caf0892464ecc52855d4a45a9525d40711422bab0a52252898b52a43c8812e215e55c4949dab2226b38aeb022b25a8186548895753d504ba99219247415917e32461585292e21e411a2d44a9922242bca9504252186b39522d42ac2547b23a30c5784385592a3029ea7e648db24411715e534c94f4938c3276254518bf1b640a7218616b15e2a6ab8a149c8e856ab24ecba8bf4a55108e81ec9fa3a9c88eab232221c57a4e2d4c9226294a896229e0415441425188727a36c5446da769389d8db27a214c30db47d290a129e4ed410284c35cc55894aae48c8f82662eaa794262c8da6a56caa94327e4f456d3b13b55d8101568f8b11f44f93b18607d284ab90a05a54844922c0a828989e91f1b621c2fd3b4e4c1)
(br 141
(br 96
(k 7 18 0x410fa27a4888909125e0b221c8b9620f621c538b529641a7219521c21d812a62ac9e9921552444bc2225449159c9e8db23e9c88f99293810e2f25054b2ba53428243a5e272a893d4ec4e57119227c9b13b59449ca153c1410a7444834eca51112e20a52da21c9f16924427c2955529d410266a090e5a49eb0213e8f92732513)
(br 156
(k 8 19 0x628952bc678429662ac6388d16a1f41449b1122b4205270cb2448e8b109d8c713e11d254a911d28262827c9727a17caf2442bc2bd790821224488e9522b47909709b15e27612e8e922bc848a4e2cc2444fd3b224b10b30c51521042887b27e488488f22f23f88e8a795eb488ea66224810910b1104104599522246109b0892444fd1d15e5a99218a18a1122ac6da4e4884fc3149749c3e8b32c412e2ac288b52442c47b19e2cd1d13f12e33c718b30592c4610b11e40be1564b9172761b631d770c722418d5b244474b516633cad09d93d2241489e95a1645885b5273144fcaf1663522b2b48a33822d51d2a511)
(k 8 20 0x3496913b15a6a4509692b22762b52732c2b4c50794751100aa474acaba16252caf29e2ba36913504575a511d2264ec589595e4c909793715d56c9d96f4749ea2216918e88aea02fa9ea3a2c45198a8888e98e18eaa88e95915a59aa2548575412264d49e91d1621372768e82bcad13624623a4ec40941294a119e15a26d131e4106244ba93f1963c9620aa95d5d51d2a249c4749f93d2baac93b332226d4821ca7142bf88ead22aa1a84d0792b4a90a924e44a221411624d8ae95e49c89975324b5)))
(br 153
(br 96
(k 8 17 0x30c4f861922918a527218e2723243d8439862ce48a7627620c4f94a4dcaba52052c978c636ca14a4549490518db1a43e83496224426ca94e412f30c21c8f1525094d0bf09b525392ca4f85a4c197113e5ac61d292724387916a29258992938648324a6897a724d8bf1a41049108d10e2043d85524e161058a72a48a91924d8d29d849c25c911062724fb02428208b314624e5085b1f4524a545c13d16236d3b34e22e979571464d89d8a4992938a547c2ce438b69555048b89124e15213e5a4685752e22c208521d7130c104aa99e2aa5d42458145ca104d89119eb3a76948146504a1554429272ae2ae4fafe22e33c4f95723eb183d89494129226c6045092f1a412961ca693f29245c4d9422d90e0a10a116a27d6921c5357519cab848a3e1362cd3b07d24e2a48f32513)
(br 88
(k 5 11 0x439525c4a7aba49c09f15e6496a2143ea92097a4e534c923a13659a7229489951)
(k 8 21 0x25e49c8e8ad048a2649c9c8c323a5a9290e21490412d4449021c4ae9290af136244ae85aa724a5610a695e27a5a9135c423e48d3b23a2bc89a820d609e21c9b2ccc9094833c639174ecba9572ca6048faaa5f422e44c610a2b4ac25243025553b2da2148f91d27258cb4a8218a4084896a07b18625c4389e95e9d89c8c353c58457a2649c574585694744f4a492915b16ab0871061a5e4744a92727aae8126638c312e21caba7644d410ad15e24c9e86112225569604c92a41049396d1865048988723a08e88b9662b42b426d1d33c4fcc54a458d4d02095aa4897897a4e2548e8c33255d2a408999254841a52252618d2042936548af0920af2b4610f28ead22943e82d4579171963144a4c95a40c54a461a5e4dc152b39372aea091f22e252898948c949d5d24a4d49128448c93828c19e5089f050aea8ea4e549390af11d284488cb2968b8bf4a551)))
(br 96
(k 8 22 0xa10508db5a44dc7927e6649daa24d4ae83ca7a07707129c1361ada114e222c59751b650aaa3141dc1dca10a138c10e2b94e1564d89d98ab8a524880ab14eb88770d22e242922234368c704890e2348f86928d2929a58c890b49251424d491164c48a929214a2d2142c095124a4f491152594a489494614a47c5c55324a4d49794d2922e289aae2d42d255d2921430a5cc1ecbf50c22d6313617e4a44da960b515452c5f94a9b8948db094a6ea595d3324949108729263cb1a5e8893e05aa7636c719360348db19cabaa638ca197323e27ca30db2764385a4a32763e82b84485925e1c6baa22314444771734ec8f8db24421c628554a1b225f45929a5a49b98e9c8ae9352aa494a696502263496a5388f07726c4bcc7142a481dd170b154c3492f55c4f4a48b10c32d448a762962c43e9131868f85889d8ee47cba92f4e4c9)
(br 90
(k 7 18 0x894e49110263c9f8a11524dc3888729a2c411d525b104d92f0791964093d0b15d4208ae8e2a49591220815244482c489245396041b5911690adae65a49e8874e571324678a51890632864bca595d27eb484389d9234742a8548daa4830d231222926a5511445a4a8ab20522ac26c9f04f95947433aa22b22d2b99225281943a94227c2a4ad33c186568692242fc5645893716f5a456cac8bf50c6d91255450ccf4e511)
(br 84
(k 8 19 0x112948c509b8c319e948619372b4b1861aaa252a6925284a481452918623539048b02644639491c44084082a8308308ba2043491d24a09aa4942b486d18e1c40954a427e9490e508254574a14a4aab024f49285a4c54e428513244c903a8aa8792b433c9da3a27d2927a5fcb182b2948c3104d49492fa9c88e98aa8821d1d246294b189f11226c948ad0e70e70de30cad08d2444bd1d2d263831c25a7638ca9a7245c30c5684e57326e544b493644ccf04f91326c518e311e1d48e9560ad09f10e11248ac6b48a88ad2925085096947428c4387a604ba9290ab0d64ec9b8874e427c9c8a52520f59131419721c7722638c5687913657a2210e244369112a2224b1)
(k 8 19 0x32456ca688727e4dcb108e96263815731aac855b224f4978276ad912554b114e64a72284528ac8a10f2167186568c515b4bc6da724944e51d444918564294c34446391d1114e44445515131427a449922aa36a524885882b63229d99254d392ba48c5089ca221962346384a99257456a5248aea0a59422e69c9220ada229c96242804b992c8922214111390a42c854cc9224215490449929486d14a2841422526293f0f232cd48628db4e48b8ab0ad29430d5d15d31c9144569))))))))
(br 135
(br 96
(br 137
(br 144
(k 7 16 0x24617e12748c55b1e1165b97352c53c4798616e14e618c50ab18a1e8a68c349d1f14b1422fcab8ab64c0bf2842443e95f55d4b13c05613cab0f25e44ca762526a45f88b0ab1325285905f94a3c9790d242827a55d951570fa1951f52cd49660c347c27a3e8c34ec4885094a5a4ab8ab8a32fd6f0c689e8aa6144a5696540af5845504d14e315a910a2854d14a504a9)
(br 148
(k 8 20 0x630f62c29195e5ac55cbf10e077053cb90bc6496e2455726a14714a4f5572fc2d6215572842e45fa4e558694b69930c25bc7d32a2e44396638c54c9189f0b755c42ae61425acc31a51224cc28c4f4579716f46f53b23e5cc3665dc6193b6c41583b89e47c509722e2ca84ec915842bda152c2ae284b918428430c2c2619429d859aaeb781465ca8e48c648a107b2ae5f88b1c60a12bcc349d750bf15e17e1c6af95355c1eca724e2d6438a58128518f2ab8bba7a5b838ca127a5ccba96f23e49cc30b495e2beb596f11619717ebf98511a5e4b8975172224a793d10aa58a5ae62d68fa6a2b622ca08a590e16e186b395e49c534a5ad69989e8558eaa7aab8872de13d52cc30c34cc2c2598ab2ae4f5754ed81)
(k 7 18 0x92848aae2da548b927e4f452d350a94cd412e65bc1c657c17952c184b346c45a760af46c5ba6a30c2ce619874cc29d2313f0af48c1568d95b2ae9d8a113b23e2856d0b74cca903c95630c548579572362cd7912242a821420892ad4b16630c5483ca3e9296160493975)))
(br 113
(k 1 0 0x0)
(br 109
(k 7 14 0x5085192314b27a0a618c61c5bb029988dac60c25195e20c112a58611064e4c30995954f0af55c8f82342669c9320bf48c792521f45095e13923c618772e620c62922224544b286110a5549e94d302528056558da234234550bf1862789c8279835349e87a2724a58d2e53b)
(k 8 21 0xa1032631c7b2fe47d4b4ec9e89493e579412c624e03b972484bf4ec24eb29730a785597ec0849d4d2e4c79734a44a53b13b25228c4b9061524ec9296150406a9d9612e64595e2a215ec089d89d89db4e25cbf88f14627c45d812bc2bd770a35b5290af58c90966918b58c0956246604b9a9615ea882ad2316529690848c2510ac0a9e0ab48d270a109a8a318e4f58153d29054ac68f86453d2f20a116629ca6854b2a9085090e2256112969428494b32192c6894a8224ec082424f561324bc889172604224584871422d6909412aa161604bab1a94a9618513d48c4392152c93aa29d82a41ac53cb952d3b2ce54c5193d24e9c89d8a78a30c69422ce4ed811725cc22527146a5a52272a093d2c69998627a09195ea5a820a360499ace156908a59732ca55c589212cc152504af2942e49c8a110e50c448c914e13d0bc1ec5549c90e57966172c1829d952729085c9222c42e4a54ed1b))))
(br 99
(k 8 23 0x12312a13b4fd3930c15e5481844eca92b431a2153f0e6184578432540f65791e294c30e21234ec52848c9514e559220ad30c8b14b0ce1562a9461524ec790af2764c8578a30ab49cb14842d5330a912315f23a0c316eb09525fca18234918c21f429c3d88d2a44295e07b09e25c4391d185750a90fa9ca762c245857ab614f0c9a76b0986a5a421524c830a6613f4845a93524a24291933132388439122425882c261a76186a1aa25985b85795613b0ea5991d13f16629ca69230d212a2cc358a709524caf2a425c7d1690592545994a0972a45289324448c598a515e58a4215e51a361330af282a58a88af139504ac87927a9d95209d9665785042c23096b3242be64a7e0faba86914a1c53b30c3ca4215208712a544359525a45298624c910a913b2ac8f93228d29)
(br 90
(k 8 21 0x16636c545594ec244af23e272b886d8af14f1b648c8989a6e4cea8215e24c8f9235d4ab8938db6040c29c9592e260438941574b902e55913723629c998b34ed4124e2b28e81354106b186b08910f22c2558e34e42cc4e459d3321c3c9231c6c08b0857ae60449229cab255d75226648a101a45651f2ae45c938912e48ea7213930cc9226284a91132c4276618508186349425286d12eac89b83784ecc321cab95227cb30439592cd1b0a09572cc3688f14627c5389714a40861a7215e3c843810e59a765093217e2cc4ecc314e918268aca3e23cab0a92440b34ec4586b15e618ab0ee05693d4eca184095e619271161dc8e91e24453857811ebb90e59852cab9661a54724e1dc2cca716e23e2bcab44c16657c9195e44c5b89146cc913b0ab17e284264a30af2951323612e5b96236d21)
(br 144
(br 109
(k 4 8 0x14d2fc17e3295716660d3b12227252cc3)
(br 97
(k 7 16 0x5049b8874ec4f86b11652c6108d3145389f92213b3241b453895166295a72d213b50c8d05922c1acb704384393f29a208832b47b2a424c3386d2fc52c2f9232c628c5dc0c23dac22442760f659ac2c2828eb08b74ed3f14748c410418a91eca08870b31745182c8a9244ad05722c0c21a47b28229cbf2842546494f17e13761c4191f284ab)
(k 8 21 0x4ec6054123a284a91022444dcbb829c872a45588b3247381845599223a0972acc52a4348910ab2642ac6491646c41a4606049fa3610d3b2c259805a2ac8f9528d98a39c4892611f12656c9fa865b81952311d246629620b12ac498a72fc17e2963c89148c368a5166518ab820956204458990a92cc3e8184932b409f55cb352c2a4a724e15224c23c3588312a3688515a2341b4810861922b4bc96925227c4a8850ca20c469661565298a24e1564997e161324529221561565f8c510a2646a46495217ebc96209d8f6548294952ac5888b2dc51c2a4ae85fa765988518a39c5b85989124e214a50c910c2cc8b0e723e2f859a4616e419421270ab51caf8e7166508b728d13)))
(k 8 18 0x2366d8991622dc2e450c39c3694624c1ecdb46c2a65c92e2645f82829f89726636d1b244244c918638c59a7217e24485029a5c93b1866da722cc719134a415ab0811a5c96640891024c419228d95629618113b4fcc32361420b443a2625cc914b54413321c5753d3244a89ea2659a822ba5884882e56929a122b0a261920a09722944aa2620cab184508919660b92cd332a210e9c82cc2cc872d244c52ac214e29647d4724e918998c095952c458ab534276a5a7261a5238ca9)))))
(br 99
(br 141
(br 136
(k 7 17 0x11d09b9235441512b42b44d89d996278518320f579052a762dc7124e3c81e5691ce18442852ab22c9221561e44749389b1790a49716633d390294cb0e22ac919221223c96a0914e42ac9b2242244885a95e156276a7a722944e52730425c5181ed3b48c5a8a513949c48c5455527233c20c5792716348c544752724d89c98a55873856537276484ab16a1a94853d0cf5451d0b51560f2938e22aa2bc8e8a52cca9)
(k 8 22 0x1362bc3ca825a44e4b502ac4b8e716a2fa055574b8939654ac98112e649369d87d01e45587d14e648f64fc2a42ba52c45887132309811529d966578a50792ae25c598598c210e24625c9b3020852cc918a184d8871929d926558294ab2bc5189b94327e739528e89d8ad1c52113b27244890826ca74ec4e4af1392542ac2ad2327e224a914a1363249919628c910a916a12e24627e25c25c54a46bc843b528e85589d9965787394a1c5212c41564d82aa5589726e484599234ec1562bcaa8b52462fea08b34ed6320c48c14e2341554126d3b0b35a46a404d26c9e93915213926c690a929d954ed2132426c034a469093916e4da761ec3b80f22149c9369d9060c60c6539164bc448a318a488a5304136488c11ce28d27))
(br 147
(k 8 22 0x11d2a464854836ad62141eca3a224d8909621923e8298af2d42764d9821525280a713d215ac2d229889252888a384a9114847b0b12422bd431115b4910891824e426c5694b2465a84d8ad0ea4e4a48892340af4448e84fd4b16a4e53b2ac4a46f11a0ab1269089094e224544950b51472ad1125e918c12a408e8f6578ab0430f6254a91162929fa422d41ed691121b40978b526d494ec5794312323cc11652764889096956425452c15edd84f4eca683ea9247d214a41829d92126e9c992618524a884689144428e889562c5231822fc9c8e728c27227622cc923c4a85795a24c192484b511a5449492314a28c9b1321920ba9361c43789516a6194b15e1e5210c94e4a89522c44b8bf4cc4fc2454314a52c9196929212e1c448c48d492b217ea58e72c44dd3948411a578c54a4cb)
(br 101
(k 6 15 0x918264ae9432828e96223aac8792964cc8f827e56c4b92226d1f009b1e52314a488b34457908352461458a5e4e44c9331234753b)
(br 81
(k 5 12 0x4d829c8d23a618a78a912e474474792444c8559620c3156a398291858d232fc30d1f)
(br 97
(k 8 21 0x2ac48d4f20c9c8a5026c4f156302a091d15e23a3da462462ad372b25489485844a94351c538ad2345a8ab2e2474ac93902358114a548ab2525649ca822829ba7615629414a9d94114114352d5915a54a3e11a11d16a9d88e9564e42ad1f2a51109c96a11a1364ecb52a40f691a9e47533029656a7e27e15a5995e9d82a854853cad0af1546123413c6553b29a126208d2918b189da7e53450d4b5648e81e81ecad5d4458ab1f40864cc13a7e4a80b0a3eb194f27e2eaa491a152498a4ad25989d94e1452f06a4a91a43e9826485589b14a0ab47c6498225e998234af846a762aca909b2d42c654ad22768e89d98212a104c948c91)
(k 7 24 0x61c888c902544d956548a18ab2c669c4789b324af15b0ab1f4b109b3042b45789314e4882a4ab1820ad4749113652a465643242c40f65483d9821511ecab26c1632965993f6ec73083244a1a4621c48c8e8c112252828660855952918931222c40f60339260baa66d393f2ee3d8c250d23061296439661e40d650cb312323c5396a0e62f848c319666089132445807952cb1b76918b726caf1ce0a9182324b19669ba760b4887324a59234cd2f))))))
(br 144
(br 137
(br 100
(k 7 15 0x2d24cc1731f48b0929225798d07d1554b2360c31a5a905a4ba9423e8af0aa28e938598bf1562bda91cc48c30d270c32456f087276548ab82856124a1a49ea9627a9382849150454ba20a157c4f9231562761669189f08b30d6f1490af292b4845a7a4a5271230da548b08919335a42847d069104948d2b7a5c49e94907d1b45aa9618615f13b52d4d09b48caf0990af29c55a7e09f51c5b93b1869991b15595)
(k 8 18 0x148558b71e452cc313219311e50c3d89f946918529911422d4be87d13231e4449fad2a582fd4b4cc07f52c52d692944953f2ba53cd4a8209b52c52c791022d415e4d88148c284490b51a421c992445bc5483485b9461164891f0c31fd4b2ae16a9992712c246528912de49cab933079132a585297e29212257841ade15e4595724e4d8b214e28c146508518b4a7e13652d2730c1423d96618667a4629610e2dc9b14633c2965189b48cbf1570a562c48c915046751c12212255a460b52ac870a719551cb30ab06751cbf12328267ac60b752c2bca50b530c2bcb3055c9b2bcab0a30a324e528ab1165f82a9236a446c4588f87921454a82055a52578509861645a8792449f))
(br 141
(k 6 18 0x27232432458c55824464a6e1424b8772729d89f09da665b936578c50b72944e4a31232c628ca719e15e6d808229a578a11a91a4c935a4fc41a7627cb3)
(k 8 18 0x4bcc910651c4f8558a5062d4929e50c4f95b2e6a38ab2fe325270b315b0f66489b0ae0674ec648a314a2454711614729a4d8b149c13cad97b0e62a4a5849d671426483b88326e25ca187d4ec5282ea939222fc4194f58cab0c51422cc5293e57a4619213f53ccd9a901229f91629d3b03d88b05ab78ab29657a8e27c51a4616f3265ac97826c8b13b2bc6748c29c3e89128c4394358c53c53c524a7a4609b53d3b19c4ec871412dc9ea6629e2bc4cd634dc4ec0a12444e4c911e272999634ecaf09d8fe9f8558e628d1f064a6614d27625299a965093914307d14264a6e1921929d8b526647852cab29c1420ce4da8e13e378a716a2ac5a4911521361f429ca113b1423489e92264a46939860bc9292bc4ed7712930ca48a6a66a398713b58c2c29d92e17728ea5a5e25e55d3714b47cdb)))
(br 137
(k 6 11 0x11129a2765582be5a4b7244b18488a91332e49f0832ae4ec3b8a995e2dc2dcb49225582bc9f16e5aa8216e14205b8fa5091f11f2cc55c5395e08d4ec556045e4a9504c9)
(k 8 19 0x559371b65795325e27a918554af0af8f29c8b125ea085793712f504a10a31232ac15e918558b74e471a962c415f4e4af59c2e49c9b629657d411414bd11137088a469e92526627a4cc5885c9732d451a720af4e5671394bc13958c9ba964cc146579112469e92f1c64893629a0a127d4113727a8894a09b5e42f2b4939504b38a13242ac2bc52d2338c5980d62dc678f20641c8692ba1657926c4484f5512642cc2cd112a41b61362dc5986d87727a55aa28894d26a0ab2bd41141164b90b701fcc693615e5c89114e558b31c6a582ac8b88726c54cb72c42dc59a5e36d3911714b0992ac508b327a5783025796643826cab2442bd5d052d950a593d505812ba0f22c49126cb707b38cc94ec27645c27d231925349a8b127a57828d5526e9c89c99e36d27))))))))
(br 135
(br 97
(br 136
(br 157
(br 145
(k 8 21 0x6094e27a0a65787f11e36c158ab1bed3869b8e14e1b82bc5f85f9a6538ae1822fc5785f1be07823ca711c18234d3d0bf53c6711f0fc3457714b0a9296584aa9a916a0f6449291a611d3d0af0af1ed4f14f15227a948ce37c2ba2d4609735e4575552a215eb0a8614334450cbf5a49ca8e14f5a49c894a7a0e515e5691f5e40ce5696611f52c9e8df11e4e4baaaa09d1522ba504951124e49ea8627a8f9632aa2424783da966885388911e6098e18252c23cdf14719cbb83f97e36cb904e97e1a2909632ea52d27)
(br 96
(k 7 14 0x8f8a908fab252ccc9a25a452d3914236c2a4c297528a5b418521d591b6688688894f42249c95927e8fa522e618e47ca59a236d27068a964e4a78a58a588921d1f1294f44f52d1b65c85bd751395652b0a29a21a2549592d24e521)
(k 8 19 0xac8a92721592728f815eb0b165cca11614ac7b11d12d23a4ac6991f2849caf21f41ca4e555254252ae92d2564486385311e096a9ebc872aaa3d87291228a4a496ac24acd105f3144dc9683948925a3154f11d554a186da4e2e690ad21a22a40792bc554a912a4acd14fc2569f9220689529fb0a15229657aee27e628b51b455cb927a30a12aaa84892127aac881095906614559a22425083444dca149c50ca90df53c056aba34a864dc3c8c52ea908628a9475690ab1420c54b4aaa6e1ca4487284eaaa31450a9e15e9e879044aee6145553d1372425683598a488a89214ac2965cd4f27a4ac44921072906688c52a52915511f1ec9589583da3e2b290b0a30645a7e15630a6f8bf2e4a508d10218a2545c821caf08b2548d1565489485c96a242254a92843145c8da1424285648f8ba8bf4a453ca916e5093a0a12dc8f9be156057ac29e8670b2418b50e26389692923a284628b9224b3)))
(br 85
(br 113
(k 1 0 0x0)
(br 145
(k 7 22 0xa793d0bf1be23ac588f5bd4711d1beb6837c47adea299729663c4fd7f2d62864f4b594b252b38ae61c3043053929c29d1f2561472ce52c5714e27a10aa78389212a49c8b23043449e9120793443517547c2423c856946395450952ccc709288f2aa4f4570b58b22ccc717228e2e4b5a3e0929584494eb185b45784598e688a18a1a96aa8948d331527)
(k 8 16 0x63a824f429c9b8c718327293854ab26086086098e44821d1f4fc4e44e53f13f0571210c4ad24a488b30448b324a15d69093ad2c982b8b34fca90439a24b49085384d0a753d251550d15649c8b39215a5471274ac49c9697206e31d531831792b24e4834f4c10358572849e88f05f90e31caba7e1522b20f6548ae1a26394a27e9c95e27a2a49c95517f24e52cb92425aa8623e4842953d1274941215a5432842252b0871533149595212b112928a3a7a609a6068952578b52564a45c8908548b48a92b25088f14e4e5431592e4c11a11852d2a195705ab0a5285b22431c59c09d273045c93923ea58628aaad21435a4c28a5494d313764c47c315211a64a434d7914b4942c68fa5624aa99474fd6b)))
(br 148
(k 6 15 0x2d614b2ee2964e5592426093d4aca38ac8a136c4e469ad21594ad3f0df0c152d451452cc938a393f0bba7a24a28d3f1a528ab594753c8f88b14b49c5b52b2f636d23)
(br 145
(k 1 0 0x0)
(br 113
(k 1 0 0x0)
(br 67
(k 8 17 0x5c93f159049d59494c12725742156717e2f222c92a7e1822d23223da4a474aea42b58248aca3e31c5385c8830c722436b0616324cd30a11722241593445c8568f8508d127a2e4430c28562a42a53f10a4f4a7304484564c1aee4f46b0b581ad4f16f5645c93f27ac1982654538f62c6554545592eec7a561822a4b31850b31ec0f69fad64ac18e3d9a732615950c50d21172b598263c2849f8c28d612722c4947b0b49824f52127e4dc9689693f1728e893a56a1b060b7ab260aee12525aac91d34d7b0b323e30624e688891721a2b896727a608c194f4fc3725e58363c26e31cc14ac27ec1aee51d4b0c1272504a28a5a3e5a4db)
(k 8 19 0x624b4a9630227ea58c7b26ac84955929e49c8e8f62b2b5a8658ca9828e3593f5ac3045a42a45c93d3046b1124fc598d4868ad25e4b58b323a4fc8b16911f5644493f0b70dec18b3151242a593918c0a22944e53f5ac5c89c92127aa582711d24e3784f54b2dc7b1212c64757b1851451253049cad65ecc988fa960fc52c31966c782d2304271663589f0de0fd5308b2d6a3a86b88224ac98249c224a5020921272172a593d3044e49e8a927ebb8c19123421829f8c627a12a5c93f0636640b954451242a785ca4e0a22c85c8f2172449892944e5595c52b12b12b5c4db)))))))
(br 148
(br 157
(br 145
(k 8 21 0xb5abe15e1fc9e84787b27e274335752a219a53d6b0b930416cd329c2bc66afed384f4544ba98211e6994e182bf8538572c257c8f88f5ad97053c1a6a7b4e4ad6105497f5acbaaaa1929e8b929c138ce0fc53cb785787b64c1ac2c2b79931ec4d16f23ca88c597532633831644c8f2f668c8fb4e0c52c24f57535a53d9357d4715d23e1a6958a399a9c830a5454717e2b8dd88e69c9c97f11f5ad7714f24224212a9e84a99ab0868a3e166224b089d5d43443c9822969c98e1726f815e5553d57527)
(br 159
(k 6 14 0xa914f0c995369caf94e1825b848a6651ca158432655c9c89695d5854f12b5b4479a2296394b909115d14b5042a4c914b4e4d10e51825c85cada0e6242688b92851f17512147cc5)
(br 96
(k 8 20 0xb693522626aaa8aa85e14c53c0bca91ca4d4b90b31522e24486394e23d3d0a114f26a4f4b0a960872856f11e1565bd570a149c5b5393440d6225610a5a261669e96d2e42848f0cd24e4ac59aaa0fa584382a794227a44854adabd9390b09575eca58a596b2245557512149c9c9a2bb855434a555130b6ab2554c6890952a7ac25091f15523c0ca5094f5cc2982c25fc548ae5d493942448a79551ca484a29751f42ac5485d4a71f4aa8870912bc5288d03491247a7a13a9c82cc5b15229416c8d11e1a44e51f26a07114e9a832af623ca12e47345d48f945554674b69550fa5fc29641aeab4841a5a14e2d852cbdac2224a11612aa3285388d11eab84291f4e421c2245b14f28416ca7a2623c9c95668b2616116d16d5846124e214549125542feaa8aaa26bd852d372da26ab091f25669ca0868a8a266bd85caaab589a94b1350b4aaa2254b5ac4296d53c504b488f0d6112598afa3e1a2aaa7a37d85)
(br 89
(k 6 18 0x338cd584c28a72ea15e4299316e908234af1162b49c89514f27a22c9c8b72146286d3242ee668b715a2949c95103f22ca90bf19a2a49d0e20a52a4104548872b43487131c334428a92246f8b9)
(k 8 21 0x2c2508ad0d32a42a464a7a152638bc93d3445c82a42caf21f4e50a931434434c9691d27a9089098e394484b68d355c5844496b6942c2298d127a0532bcab889314a92fe2424f4b6aea07f2a4b904787d2bc908791221a44993a2ea484448a890a106728d30f218a1caaa95205fa6e6894234abf81a65086d10a544baa423444885498e23e729590a9225610d10bf554698a908f2343c93a1525cb0a0c9ac260ca9a6e1a22a45096b484938b093712126e578909cac28a994b0c61f89e8a999319a9b9452a24b47296e2562564f52126edd8548e208f156688bf1124e893afe26e5848993d55daf0b598a12ab08b70e24ac6388905496e4dc214bf0b713d2ac9b8c697e5784698e68825ab9a4250872972bb822cb937ca5)))))
(br 143
(k 8 25 0x2be55c9c93727ec59530e637cc18c70c98b72ae1251935d4225853046699151c57c304af91251c534af322a08538268a351d231211972fea098124e6b4ca9892b2dc99f44c9c8ab8c9ace56459cb88c527a574aa97f2dec2824629d2518a4f58557c39412c4515e1123c8304bfb0a3f8cd2462b55305b2462ac304918b71be55d470cc55cb39556e448d9f5149b93f306a5830424e9e9251ec7293919a5654b1be55d9b0608ae316a98c72466982bc908b91421211a2358ab294728a38b91855042425494226a68982089304529752ba3947b0a748d1326e4e49fad6060aaeac8aca7e614146182d586695d2deb690ebb81bc4987928c1b8df2dc27eac8689923049e98e0c719a37d5316d534c38a6aae19abb8870d319a1cd3f5142be9e98b2ee28cba94b48d2b06154726ea5860b025b42b260ad626e335530a12bc4dcd32466d8e3)
(br 150
(k 7 22 0x1610b0a9a54cab95524e899230a7a4627e18e91aa69e829c628d154d8b2acb99371c62269982842ee508d318ea79575845c8d114f4f49c889ae649c9f8c1a6e0508c19a2a78b95853313351c49d2306084357cab93f28e5dc9193d23a458a795638d7b)
(br 171
(k 8 20 0x42a7a4dc2b2af83344e8a35ac9088927e5082095f29e608af90a1452b25089354c1922a45b99a53460aee9585352b36c1ecaf0a394229a9594f10a15e256a6a8a64cbb92752c50425616d5f0c154cc1860af622c554668afa8a5dc2c8952425742246688b2a425490a9ab58114b098208a458d112a1125494d242268528a398228ea68a6a8a698b4a3a50854a7a0f64846093d296584284d114729a1a29089d29451c52c672ccaf13d0d1304b483456918250890a9a1526290a898e3)
(br 185
(br 80
(k 8 19 0x4cc519524dc2245ad3352c4f8e3246226bd8438b714f184db05494b28c09e538865dc9ba5611e0d3a564388e1129b84393e45889a4e19144c2cc258a752c16b30666cc144cbb95334e4dc459911ec51c9baf613a48452cc136c7183d8a716b49d232bc24a52d4722629e48c4989f5ac52c11248c60a26b594e15e6d85389f4ac9381e44e8af2a4908579b615e59813d2b1b6194c121ccd0cd0998bf08eb5a8e53c1844688b27e23c8709f27e2fccb88f4ac53860a4e2d62545faa62264ad7b0af1826d8b5b2617e22444c6d92b3049f8a728cd3)
(k 7 17 0x568054951451c4a8aaa0951ec56ace11a598c52a42a489011e95a7ab096b2a2494488c532434cdb0899ca5c89294f19144c7182b11308307d122534c91791a254868aaa3043449291eb593d1ec2dc1235aca7a66062898f625462b1629e26e68b3627a021cd151c7b2c2998d31c62a68995f5ec494548999a228a91889a963042dd3d1c6458608d336caf))
(k 8 21 0x9284a88b2cc558b09911c63595223c3285998224a4f47d099890a265492527a6289f8ad29627e628a792312244d6132424ac18852ee0ac8f6549770a712724cb7a9eb581523345fa663d8b62c25582453322c1526093529e32453c608c9242919792ee2e4938c552c49c998c516715691aa638c0671461e493ad652d351355d458471916182cc8928cd5c4a28952ba48429a208c399a22c718ad2a4246494b6ad638c5acad0a92c21212a65d56129aa392752c2b57b0bf1c6bc8609612ac6295e060a8e29ab594f584628558a94945857b34d1328430429ea3844aa659c718a3a9648ca10a124cdb))))))
(br 144
(br 104
(br 96
(k 7 17 0x4f409f6149ea825d4959630ab5151f14315928aa39421394ac42aca0ea91850c791694e46d83593948c48c55851079285270830a748c48ca12a4af0a914150c9582aca912291a5a0a21d45ec44d6b12552c5ed231b6a38d22960d20d2a5ad22ac52c7907949c294538a13524281789eac2294a296b2ae24ec2850b36548a2a729d8348a59421f42489d15628224a508b213b4e42854b24e3c88507d07d5641e53951535)
(k 8 21 0x14347c324558a92721654acc294f4fc0b6568a95dc23e568a917d3b032454a46a1a5a03d8ad0e623c2b53d1169d82d95691891ac649cacad201ad5f234690952a4a505a53b1165493915621429e3d855c7b44c6113b52c258a317b4f4b183d82ad355acafa8605115f0a731e358a794351d952823a83f03d89151c1ec4794e0ea9c863ad60d293a7614117b1ec9394b51c28cc72ad230918d22f64eca596b0e627a919921b69c8860574fc0ce4f52324a5acc1a8e0a7a764948f9632e65ac9e8aeab9371b62f8a793d07f23e9f9272b2bb8b48afa8218c20d59095069244429420962acab9991422883497e5295e0c94ecb496f069294e5))
(br 146
(k 8 19 0x15229a9682aca392b14e2b4a91472ccd09932d24d42561463dae61564ad2d17347d4d0b49525649150c5649a8a902c86f23ed39b52dea68324cd2de95866966508a294f1353165ed7304694249cb79394acc10a7857967534534c750c534c105295e284bb93f12b3054128ea5814b51c9596f25aa6ab22046682b4a12d6b4851c2ad6117b4b44114714e314530ab2969e815e3da9a5692b2a43049108f94223e608930590a953c9e98117e2b25095e09f942304af52c53c9599aa083d8c11665948f8934d415e14b2bc9f9692a47b13f09514e2899a5dc2b49e8ab17e5989392b0a127a5791f25a609928983c92b272304db)
(br 98
(k 8 21 0x27e2822e64ed4f23e4ac47491ac223ace8509131a649c91b22b593d0d31c64ec95aae27a20cb08c294512b246b09a6a685593b64c0de52828561534918b49410836a414a3595623e5095ea195223417c2462cc612bc1665780ca8a22c4a8da27e246b0a3a15e3e8368959022a85f96129e428468599522149f97b2964ac1f4698a923a91a7a16b14734d23244c90af14a1a66486a45295e67453452b2254851caf2d64b5231e413b5ac95853a461232bd43095a7eab8a09665482f9231e446af20a1aae34cc914e4aca08918f215750c9183246d29ca092b2a41b4914e41525293f07948ca3)
(br 158
(k 8 24 0xc748c52b0244d432a22469f88b12334c4b5a10cd47422c50d3f1a62aca095e13b6a4b38e304160557042a3a49d3905595e34d4d2a457c96848956286958b2a961669d82cd3b4742445b8b30ab3957515f47cc92541924dc4586718e598a7146244528a920411f34c5f92a1e45288d16a38860420c48c44cb32bc5347912334d3b13b2d42769193f29a2cc24cb55ec2452b2a44ec4ecb0b0213b2bd45069ce0a764fd81256ba89d8a916a1e51d3245295a03d8b35d42cccd1ca352244a6895a7e148208afb22286578220af1a64694d1ca2142d2a1895334591451750f2579bd07a09348cd32b4c914a3e82ea538af2f220c4588d1462943c8fa4e4192082074af23e3e83caf211f1f4a1a724787115238cc1)
(br 62
(k 4 10 0xa28b34ec719231574d4ba92b1695345651f)
(br 56
(k 6 18 0x11a18234c3344689f8c2061534609234ad6106916a5f8e328406134d612b41c6508a905352b28e5e49b92323a5089325aca838c51c8eb2a3345841aa9a50860956245c10d32544689639493879)
(br 86
(k 7 18 0xa7846a6e34c9192b0a19232ba549591451260d25a9664d45284ec918578b52cca691d2a4610a90a90209523095e15e4e89596a5089d89da7e4d44d407b2ccaf4ec8992b13b34c22cb52342352323a5344fc0ce2dc53cc723a3d83309e308b51562de95b8264850830859a3a44c1e834981154c91222766383023495f50c4593712258c8e93f0a6a764fd132a56907b0af48c5294639561)
(k 8 20 0xd21e4489692722760a697e4a84d30a33a9689ba6a244608a1846a762464b44b455a9a4746542dc8d4ec334c11044ecb594b5a4a90cd12a19a4289193a14748ca5891a7e2cc48caf07b27e48d431042bc1eccd0b32464fd430742bc15ea399727e5dc5ba762766985e163614c113b1829b83d85347b2d658caf1a62769194b05796622691b1a1bc15c69a7e06b234b4982a7992b082bcbf08997e28609d2bd4d17e3347b26e15e0d40f68997e598a68d31660e8a18a1a7e276599370bc1cc2094a276296c298204887b1846084991a9d8a31a61934ec66c7314627669b06276bd83053b2ac29a578d30952a460a2618b64cc2a96a7ac2ac811e468b714e6087b24630a52865412ca758427e5494665c5b95724ea69414ac2fc9a8f2508e3))))))))
(br 156
(k 8 22 0xb924612602da3aa194b48d3b13d59436ca68a1a7634460a4e126958648912462a5250479b654ca1858417ec79a2a28ab2ce2cc19357ca98ab564a792714f50429e99a8e156505a12ee0fa345231b6608a18d34fd250afa461235ec14750d815acd10754cc5e5691668e829c64a469d95e1594940c14cc95ab264cdb06da9aa28b5a4e51c34d770608c91a2c795d26a53428e29ccd1b62ac5c94d5b5230af2ea4fc568d11829d86886896b48c5ada1055a46648d316664c9993b4751f0b3a3a0954753d21427e958c8a9a1825a54712b14349ca6aa63268e84a89fa4a314d309fa56458e306053d2aa59cab23e66c49c7519a53447d8b2ee49495a4611217e688b3152304aa8b91551a2ac8cd4ed2d)
(br 160
(br 100
(k 8 22 0x9189194257a8a2ae52c0f62cc919425799a23e48c910329422c2578a914353cc105f95e48d514940578a912a47ccd634ac891143545251c648d9d30212319a579351566053d0d31572bca18509661568f85791f48d1d2560d099a3142096d0408a90ca6695e142488548915448fa4a23e9eaca13d4746288ea4652c9594d1a2428152b584399a9293323e16b57d1d26a4ac9303351327e5b444859a6e1852cd3d2868e89fa3e49c07b31cb58ab29e8e86694e23a9396548cbb94d1824ad3b034cab53c2bcbf1232264fcd10d112a8f8368d14ac334b0912029c891eccd05992a3588b1512ac276bab0219a9584aab22bc48cd10913153d0ac88513b3341be8997e30445ac213b1122ac6093513517cb1ac2a784aa3e38c37c1344a99a2dc93a56344a105596a49c27d2b1234f4b912b14d34c1d4c10bb8c14accd0cd50c335234952d)
(br 104
(k 8 24 0x1e8bb94347d5902a92347c529529293d3045751d0a94ec42847cab0c10f221c4789517e29c5ca4e0b63995d07921418e2d8b4a862ce50c4d0b087e4ec6393f2dc2f221d3d21409ab187918e47d7f113286ab9520b611610e559273044294610a0ae938a515250a5a0565250f628c5293f27a5d42b2a248c9d93352cae91d1814b43681223caba0f2a58c10f408f4943e93b304918969255a4564a549c428a389fa4a52c1554326e2768f927041a4a254a51434cc2a69fa3a1472aca592548ca92bc4b4e5)
(k 8 25 0x1124946f91f18e2bc1c6528bf1be34c638a31252bc468c515a4f4792a22d4728ac96924a48935172214968a90113246a285909a33489256548a50ca1526057106505094b2a41812ad13286ac96b06b334891994f51f089152b483295e928852760669121029e8495c43c86d2b21460f61e49d99a24ac082aca114e4ac9d859a7aac8e314a54a5a00f4652848fa4a19a96a6a14f1524ad251c64ec9eaaa19a5a40a51b5851caac92b1254f4495552762147d016c0f226a260fca90ca1029e9350278a31346045b5bd2d040a5a938958e3284a59726091d)))
(k 8 26 0xf23352520423e9289d2249d89da6a2144943342746688118a664c4a8a6044dc95892a8a5549d91f18a44c93ae2a68918df19abc834cbc93a5c46296957427491aa22d4429612844ec9100c29aab28f8e32a229c5c4a3844a6a2e217524a4391f09ba564943f12b544558cd4d48992728eac826e32a4a44c9392b2a2515552c25093d02dd592969a9694ec4298212b24e2441e45189147c6f98f1569a81b68f9711569ab0214d4aca191355c9d9722a48e84d49d94524a8f9692ba2bc728a914247414356456599284a28e518e4f48e82a51d1431529186914b28e4fca182be34952918a59b69295ea888534409ba762769e89191d0b4a7a9d88e9231bd430ab89e8bf48cbf9594ecaf89d90ebd8458609234ec2a4ab5845652b1232d2929a22cca6aa29681332bc9d86d25a68815e559a227a52cb5a761442bc7548d511255dc123276a8935344ac91d5a4448b3182534c9))))))
(br 109
(br 102
(br 89
(k 7 17 0x2ae5141656104093a2da27651c595842682992a11a2553d4e43882096213a2c5592824a4075236579572344992923e5c8a10439175942155712916925c698ac93946c46c8d13d45d3b12926e508204a10b21b44aa4a10e2fa289771262729d85b1a623450a3e448e3)
(k 8 21 0xb103b9551622048f28d1f0519624293b08f0911213053b085224254608ee2421124a8a347cb712605323c48c9984696d2044e94f2e69c86b13934c29e4aaf2564114b101c92a514790971dc23c7d2525784f841a522662c825c3d8e60f62194528213305f4fc6534c1656318511a5cd232bc12123e48c652bca29410744989481dd21304a31330a5a4a564908b9a522363b83283a5788312652829a48c51d291ecba8a5aae46c3b8a32bc4985e24a0f2ac8a3077514908a79212b23496209f5643489714612e27d294ac0b26998511e20c5185a5411415649d962294892847185049193e13ea2871aae4ec46c2828d88f4cc19d2322e5785051f28c2724695712615e8d92b1469e89194214726e0e64388f28428ca296d2468f8718a355c27c4dc5f15e4983d8af2dc2853b4a4b9))
(br 111
(k 4 8 0xaba5224ca793726628a8b941)
(br 96
(br 92
(k 8 15 0x11f14248c0cab0a7609f5155b2c625226646c6290ea7828a7a0a11534acb192329e9a89a88fa5627827aae4440c22993316e2cd3b0ab11a9eade1754f43d16d0da0b74eca3a665342353505195e55c88a9e04d47928d1f2224ec5988d51446c5551154c2348f8bf25656cb694729a2cd234e42cc8f88b91f1674e4599232bc2cc71aae23eb682ccaf142bb828cbb8e321c2cc7195e272b6a222722da30b1615e2ac284b311655d3b111276b1845cbc93528cb199708759c2993327655c9b8e353d4b)
(k 8 16 0x27c8f838ca160462cb1aae1461424f8a9b22ac894ad25942dc4b9292365f4ab96d077256a68b2a8a9d813e3c92116d5a446991514a88992ca428ac8a79a238c5fa7a11e17e3184797b246998318fa2722722143283bada1f5230559a24886314c21823c9091a0fa4b9660ca2ae5f94211a2145583a942344284970b30f65f834834acab18e351448c18c18c972421640c632a9621425d232844d4772720630a1242235231ecb59572fc554b38a62ce296194a12aa518e353caf))
(k 8 22 0xf6a693f2a22cc2424c86d1420b30ab8d2294a1069205210598a126e4c96d2149e8ab929554bf1392ae0992cc2cd3934c25ca12744cc9196206b28229851d232c4ab9a213a4ccb712227e0a6029aee56c47d471e53948c498b32e53b05949ea422422fc990b21e44855d03196e488b94ec92ac60d60b214c5693a1f44842765352124a46c7308612e998a3246508e3157254264ae89d34c5e4ae95107b2665f9a212e344a886b1a648857450a365c8498aaa6628c7183d9a6244568499470d64ccad9722dd3953c484ac93b2c64cc4b8908692d211aac97e2b4409390ad1592524d45893322245c929552fc2c5391e425c2dca12741cc428fa38c4784a43b8b1214bc88f23e5542d87d1331e455855cb12741e4ad3442840f6509172525f856a72102429660772845696312638c699220611ec1351e4468f69c8c0a7e2ccb9514af))))
(br 113
(k 1 0 0x0)
(br 105
(br 108
(k 8 20 0xb317e8987115525529286534bc93d04a9134ec9394d286a081cd2914721d611275442820c70a098243ad61122b4a50e693843abe5592913e39c91a4a0ab49c31c8f24651c9d82aca395725656d130954ec294c70ae932938599629e8b517e2265081134d4a12cc9286d09d94721cc129a48d6111324e56a421692422c4a692331c484c116a2cc5fa7215a10e938bf44418e918a50a113d2b62ad4724a39cb3113166648ac96a14a5745d5210f23242cd1316a0fa5f8912b51d)
(br 136
(br 142
(k 7 16 0x48c6282de929422b42c48111e3c8638638f24887396615d17e2b5591551e49293d1220a51e43286b0ee20c538bf166494c718a2c83e8ad862a7a2d49113d2cd390a310e29c359250918a315621cac8a524ab089e8b2638710a1a422cc13e4843d0522940a5550a24e53d31421c1ac438b317c3d959284314b10ad2d4a9)
(br 147
(k 7 15 0x22ea193706296750cab0c516a2fc58821c8b1212b22d4ab22ea194a0ad2945f8f62860a5314294bf0da1ed690a55b53b0a91555652b09d94a59c8f89da56bb82da615692e2544aa9213324e49498a2d55b0a11851ac50ce72c64dc2c4b38aa8b108931585242146225532ac5ac3154722c5ac21c2c490ad2624aa8bf272a18b4ac6c5851ca998a39d5b0c51125d42fd392b295858821d552844487b14a9d98216d16d314c895550cba92109f2fd23)
(k 8 20 0x15b13d242284ac88b4fca913a23c3d8a314e48c2a450d212464944f52b17518418454b0210e428484a715610e2fa72608ad09e8872ac4595b2cc27a5589b818a9eb561f45696b2ad4533613d2ad7b0a913d5143c95946c0a65491628a1cca188d90e28a4dc8db1626ebb96356c15a4941cd3d514b18a28c52a5232560f21552855905595a489990bf4a43e96d1821629e8488df162184c51410a64aca94ec16a2854509118eac8c489d92b574b110213a4b5690914a472828cc524a0a190ea28438d69e84396224aac8b50b30b13153b0f2549125280814e5450d221c528b131410e2463598a24692879162548b50c52cc328bf0b11f42cd590498549390f648a8a2fcad048d2110aa29291461e45a8b117e13eac8ab28428a5584f54548d6313909b9393152105298a9e8b513d2cc16654ab22fc4f47d062a4247c5887915d2fca14ecaf)))
(br 144
(br 98
(br 84
(k 8 16 0x410ee57843a26154604a79455840be9d89da3a1bc17ce70ab44ca3a7e12239c6386f15628c50c2b8ab2b60ee60c3595e1ce898be4ac156a7850c77614a682f893584958da9185589d90e56c8d855a4645c56caf2cc4ecb289d8a11ce439820af0f247c282a28e227647c899236441c51d1232761228da52c28590a2828da9614ca971322dc94d2ca9e88fa4a1561ad61094a7a53446d251a9164b992b13b15b48c66c4f25647d614b4126919250359563c89f11f51c4949e92b504584919cec482c83595b584928928f20ab1cea386b144495415a4a5)
(k 7 19 0x49c4c85285283d0b494a398a324a3c89489208b294928c269413b25647c9294a3ca4e14a9f82aca50f24c9421b459839d3d24a0874ec9293248c56d4325660839d3f08d8a6a865098923e4949e961079264a5166c089591b15624e9d8b088e93d48c244c12c459a7207318424453caf27a44d230b0b023683086048d2bc1845523e5985952349cc9))
(br 146
(k 7 14 0x14114533414a19a608b345c3f959282a78930af2ac738a794509624cb5947141045334535451265647b11627253cab16b1561472bd4d49c284668b339d430539822cc304ab0f629a192334af23e2cc1812aea6ad62cc9f94214d2848b51c284e744c55c27ca6abe39d2b)
(br 158
(k 8 22 0x11e57828d390b491f49c45c418870ea2444f8a5334a71271e411ea3952608b50a92764745286115e3345a8b107d264329660a719a548b11663892905795204689111649c7b4ec5598e0ee5a8a512656855c5792b2c40fa58a764a4bf0c083799a1ec358931132ac9389687391f2cca523a0ab4fcaf15a2c4a9020839d5d2943e91d04b3344a4712cc294c73324e461057b023c9751ca20447c9117e4a86693f09db8291848c9d9563345cc9f95e2c47d0668fa2c4538b215e5141ec8d857a766683e91f1945a9661454e4ae9a904ecaf12648c416040f657a4e0f21272bc1853b27227e49aea8e82f88d95e5a95a23e1dc55939304c9)
(br 88
(k 5 12 0x294181132438599923084f0b52944ec51c1669d90e27c918ca1432263d8ee4accd2849c8a9)
(br 176
(br 80
(k 8 19 0x1261ed5d15d2cc08756c21c21c7f4ec21c739165989d12628c324ab07307328e8997e14a2fc21c59a3a123324438569662644a8d227644c48c898872cc64a52578c22462bc9102bcb30578a193221d690a7a8eac8598934a448a762b28e8c20870694ec8e9450d65784f3241851f04f88703da8e39c1a4872cc558c20438ca308ad14e1ac4a99219227a26c08e508703094a10622cb326427c590995e46255d2d41ce095104872cc3b92b13e24c10e898b32ac5681ec9ba7645c1182ad2301b05e47c47c571ecc92bc0b49f83da3e4885996a548a694530427c8998312318c1d84b0a3a463d891a562464983f82d22b617a6e0ee535132863d83d896578b519710e5996303b97e2d4930b3304304a708718c1c4a3a469d82bc7b39ccd)
(k 7 23 0x2348f0372b407b156548af13222cad966245430208b585795a48c7b0ae1bc438930d62ac9b95263816925a739525987315e245131132d4668668ca09f0605354e48e94508fb025155d03344c47c4e8572a47b12324c8b95e22c5599215a15a3253b29c18248c56952388bf0c71162b447c4994a334648bf2543252b))
(k 7 15 0x11f4e4459750af9520f62ad47102264218870d6a18559132ae14e2ad4f16b15647d670a927244d1b0a92cc49c9d9592824e49a8830a13344ecb350cc106084eca92cc9f9ab0d624d4312259c8d89c9753164fc4888f2368f98e15631c4eca72462552b0b3123334af))))))
(br 88
(k 7 17 0x11719a538ee9284398a2149d82a40ab22eb4912938c114544d252760ee093a46628be1ec568b09254e4368509665642725587b22e4ec5a9234f51d02cd390e24ec4948929c2149d8932565099a6481411391669e9435e51d142194958ad324c296105791d14264a4a2955111f27a4ed55)
(br 100
(br 148
(k 7 14 0x142156246628c116612b2764b45f28e1e48744c31413e59848839a5a47cab13b21d131829e84ecab8a729a3053d49c0e689889ae69285995a0a095a8993d13f244244650488a695b51496a26226ac93f1665095e09f02f84fb2e3dac221c1ec93284448a704948d8a927ca10da6083692a04dc672ae27d6110e2e68d942598276608852cc498a912a2bc304914f4cd)
(k 8 20 0xa111329c598af1561122262548d8ab1525982a5131cc44d4f28a0a90adb0659a7a2d4a699a0871ce89848a7a584c5054af2584ac8cd0f60825595e113584669451262c2515230af54ca39429689a93d49c568969231651ce54ca38c5342938599231cc48c246548f62ccaf12727ab7846c91a6a5341ec4512a2a49599a928156628448a7156704489594f444caf05983d95e48c55ac224c3349995913ca99429696d23e2b53b0b092d51c8d831d2314e2cc738c625a48c59859a4a4fc628ad2ac4f42ac568c548c9f8e707d18a2b4930669422bc4987d27a2b47b4ec0a953c5693d19a27c5a96639c49abe1b51d0569255645988918a4b4bc96116718a15e4ad2524e4ec4a90e18a255751254742ac2f29f8738872cc5584392a8e8e0a4e15e8b8c88475792a249d810af58523091224a683e9829e83041152529c4eca915e2cc2049533539))
(br 96
(br 148
(k 7 14 0x12d11324e0871224ec4323e6b445554554938ac922515351612a421c284a384f9272443493b156898a288fa4e4b49d8df0872a4b093d294c508703ba4e184428a944c3489eac24485080c2a38a915647ca1246244aba2610e3b93949447c0c2548aaa2e13b2a48bb2e09f2343b82216628c548870ac11746c958be9a8aa8a91e42943d8a9114a109693b10a47c5989d89f22e1ad712253d11f1b4cd)
(k 8 19 0x13b18915227a2c89e8e2b88a2891314508a50cd5641132a45591213b3344892314a6d4a1171204368c55852d3321f4c28790968791b4508e70b215651439c4586386f2ad2717131ac084499ab48224cd2e2bc8669132462943351f2a5250739335ac494224e74ac91844a3612721c488afa7a112a29563024b4112428c4a4e29c669ce89a6a2b22ee2b293946514ba879047a4e9e8bf0114a7166b884b54729a1e53d08b9254b5c111728e48d99049ca70f2534890d61ec4795266839c8708723c39c8f97712b49c969465d4598bf4d44f49387d0f22fc519450ab494c505390e3145f8794ed39))
(k 8 18 0x5853b22e2ac5386f12612515602ba7648ccd1262ad612844108713e3b85318e4ac9e89e821d550a74ec5788e93b31d6112d18e4ec57a82166a889691f2764889193d49c4748f913494584308b095e66821ccd2262bca12542468993b12531c504cd14249c8903c8b32bc898a122e27c4995a0e22a68e82ea760a0ace244af14111e9d92b21c5089da4e27a47424c4891f294959460932bc4893d11b24a4ac8f93b13b4f43794a27a8e92a32210a1472ad1f2464ed410912464f4aaa5a14f55cb5ae211221ca144cc5)))))))
(br 89
(br 137
(br 108
(k 7 18 0x16113b4749092521ccb85592924a37c2d86b2ce19cc595b61cbb957021c5c89551d611474f4a78890872768e89ea422b4928f61bc4ec930438bf2425082941647d5041169ea424d44a4ca93a5681522b51d504bc91f26a584890892e457ca5a4a5b8e7)
(br 144
(k 8 26 0xaf13b51c4599209e52c46ca921cad08e29c7389d1463345b979006f4b4a92361cc9f8af3344b4a30af1842dc852ea22d3d15a282388812b22fc4c92a09d96a52c1346694e1ec334c90a5829c7b56c5299a21c9506f0cd2bc3189693e24c4589196a0612d4870cd28c6504396a28cad04710e5f8ab1ceb08b72840d26682dd1b15622cc949427624c2149f246648e73140d23e8649425882648502d4872361f44f08564c5f86499a509850564a1584b49792826143e9352525f54b029e9db2a2beab85e4855d4325450a333455caf1ce3ea7a1425a4ac93f30a14296929282534a90cd1c42dc504e715627c6689e9529284ec8708524639c7d0919ce54839ca917e234af314c1)
(br 88
(k 4 5 0x1251523342a4458668b6648df)
(k 8 19 0xaba762d412a2049fa761723d8bba36668ab474a582ace730410a628892c22545a8254cd10a9e85a8cd116184334c112a5c8df2ba1921565c95205399a2545b99d152648652852d04f99a14b0af46c498a93343a88732445959156081152a5846cc9335450ab0a718239d4b5a4334508a90cd4b4738c515ec08c092d08939c468cd1b5250a09520c250824ca92e425a126548de30e4185dca39231bca6824c610a20825383d96e066468af2e40de5caaa0a292a822fc2244b4579255045c9920ab952aa9972da494328498c90672a40f6338c912632864aea12d2a44f912b08bf284cd0668932849d0e223e14b23e2dcab0ce27cb90be0892a44e8652aa1f426a9e9554eccd13d21c3485c95e26a1f4334235812360b655a3e55d2501c535324469411524b48504f06d26a1564390a1065498a2c22c211421425a5cac2339355c41256057153c2fdb906722417e33b320f608a438ab2a4a130529))))
(br 141
(br 92
(k 8 22 0x18128a17728655d2d32e52c5891f26e9d8b18ca554b98204504c12ba102aa854cc15a52d29655c504c9162284b8a9e0c15055130a5b4504a6ab22829a84e496a8216aa895913b5b4aa8668b54f44f5571428e8a094b14f0a7ab24396d08759c2bc2bca91324d53d3045449505b89f53c5791f28c6f8505970c8a82a786514155453d7308e85798254a7a051082a0ae216d504610a098118228230a9e5099a948aa81bcd093f16a56c91b7227e26eacaee68d4f05aab23284f96716750c919461be1564ecb55d42823056d12314f45c9d82f0ca4dca9aaaa58aca3e2da2540d6a2a9616a5191205930a25caeb422a46f84b849a7e4b45a89f07b17721c8b87628caf05a9774ecb89390b52762bd5316eba82cab209f2d4918b71568ea7a2c511)
(br 102
(k 7 17 0x4cd3b4b4579351414740a7baaa09525749a8650613242ca520a71264a4af10a90810221d1d4eca683095d4a44a5232b245c9c820d4f23a5e438864a7627c409174849508914d3248e86086c51f22416e3189f10e64a82282918908af45c30454a52928a0847c89089305295b40ca4988ea7a2ca47c9da725884fcc92425cc2a6b9a5216f53d172840bd952474a170c9d8a52ea6a49e853ca95041f4255294e555)
(k 8 16 0x9e896a4a37c5a862820c894f456a2226458849812e3e890a529e8a930421cad08704698a2529ea421acc90c928404e445a715327c3244fabe0c5123304631522843da422a648d771230ad2be6488113d44448c9924c59c3290e13e10e3f8c508756c18a649392222726089918cb6818c3e9823244a8c529c284928f68ba9e06494b53c9f0a94f43d887564053cc1272889352ea4b4875543e8484c114a1811526495a4453d0a92541062da25c872965486514a12e3188d031887352909921064a98a9d95e14f2a42dcad16a204908548af0e22d53d08502a53b31c870e21a4398a53144f47d0b122431c629322aa5092503e98e282484c511215e5689d96a494968a13251d)))
(br 145
(br 102
(k 7 15 0x4093d4741610c74b53b26a534c92da5554129627292815296a82296929822b62b612d19ca158419d4506714f2bc9f92d50423e1eca926a6083998b07b2bd7b0448609929e824c672842844f47b2e53b4a44eca389d23a6c8126a794e51cbd89701b2a592ab194328a474bda7a1822e64a863a861171eca58c7286a79394ed21)
(br 142
(k 7 16 0x18aa19524f4ba9391320ad18a908bf324af1561212bc6f8a313a3e85786298e528a18c92c437c5a85aa7a2845897202d46b2a4b915b12e39c3d9460b937c952422c41432ac3d88b294c707d2fc2e4a14441ec1ec55a7a5fc56d2117e37cd9)
(br 92
(k 7 20 0x27aa080df5b4578b50d211a3da7a5553b0ab16a4fca0a3e27ab382ac6854b15e9e84f4b51b237d7514b59d4f14f0b61ac3d95f116518559628886ca6a32447c2552d08fa7688a7229e25437c4ec559523653d2ce0d61eca34a4182948a92a250cb08305294e4648519414b45a84b812ec194714eaf8df4f41ad4b18a15552c1ec19c6f2a42a51f0b26085195e14627c3d93b15636851856c9db324093f13d1644f5855d51111f2c545)
(k 8 20 0x2a4485692c22d22a8c92f6306a083aa7211111250492a965ec4c8d92525289c8a093d2724a490a8aad81ecc70a1a7a738538df16a3249ca2e11131c948d924c0694f4bc8b54849c8bf0e2224568d90fa324948aa9d86f8c716a3644ed8b1922f85a8bf1920c7295451cc5841429d89d98e5e47b0fa2766296305d07b0851522e9921924946b16a2b64e4c11b29e86283d8ada9e27cb1ac2c58304314908d92221263ea7658cada7a4941ec9f5ec15a9e9171424945fce722c11e0a95ec7b4f56704cab6284a30c72542229e89ea760f64983da8612c53c6324a5f8a18a712e27c458c728e31e24a62d472ce29e1425fa2e3d97f03d9465fd770c15b422251ac6132324e71bb2429da96578548d922e284ab))))
(k 8 21 0xfe1675b459d43162439550a09392ae25cab15a15131c4b9574ec4f821cb512e5c89d8fa08b294428ad15b2c45496e9e89e8872fd1d13b11d4f4b494b29a5849a99a4dc334142b0a6e11d4ec52a7a0ba942ac91d27626e3293d15f0a94f4972e52915f27616e0ca1442b5414742549d99a2d53d48452c45821c4f4b70fa3344fa3aafa4a39c2ea534c93162a650c738ad98251cc5a5a0af97247c45a3a141324e71825345a54726a62d3905845aa3a6483329e992ad95508e99a9c896ab223aa8a7652c8b85483d9353052508e90e2b42a55514a31456c9d97259c276334b72e627d4b0a1494126a78b393e296326a78296929822a4568b92765847b51c8b95e1735642bd1d16e2c29682f6a98f652d4f0c145d374a450ca394f0a09394753b2c239c9291f36533))))
(br 85
(br 137
(br 108
(k 5 8 0xb71692942e42dd3d4fc142a08bf4946085ba5214a908e7)
(br 144
(k 8 20 0x1352642140772644694a2dc4287390e1ce4889e29639ca353c1e41a23ca961644d55907f18a29d6f1922e8264a6959252a785d49c29e5b952099282564e71524f89687d48c06516e28d610e63064ed4f079252528928be48ca107d4f4284b10b088d2843b8518ca1f49292730a4f4c10428188f21842a4514f429461ca90a912641a9e2344a4650c114a494a107929e1b4329620da48cc93142d6a6850a7e29453cc115b4f49d862a465f8ac9290164a52a4c51251b4488992462c45f92a32253c3085f0791cc324398992d22b6a596b147304738f6132ae852c4e8910c2ac8b38b0aba9494a015cc51622f8b755c2642e98214a0ee9f8da16e4884189294239c7b2a416b564ba8a3ad260860ab693851cbea862443d9a714315cbf8adad60aeb3a466895e05095e6485f982728b5)
(br 96
(k 8 17 0x3454527c918b712347c53831455cb92bcb38478c521c53ca54b4ba854cb914e2444f26a26a22c4888f8fa2f21420b4a90c20c22843eab2578c905ba3e59cb89352e5810a521423e9294727a9384292d24e4f449d252b27384f9571272246492d10a5f847c429931224485d13d29e214184b088560448c8f11f49453c4d53d31410e9a93d344af0a110a2944f055c172e40ec43846c9f2bc9192747c14f4b4b9082154abaee0a12bc850af294a92de0a2a3e5c883091344a695524a2840d647c6897220c344a127c345230ab8ee1ac55cd158455d4f056c8947cab8a795b23e5783587913c55c27ac79812bc278a7a7615e8fb2e1124596ea58aa82b9420b09725089d90e27a27aab8fa13220ca795710e57a9617214a344a113c0fa2bd4b314314ab8af2c2428146aaaae4b5272fd29)
(k 7 20 0x2ba1a213f344918a51e448a5a24a4f41dc369230750da21cad8f649cd113d5341dca52a44285c88fa7a2fc928c529a2745849e8164b923e2155b18a968b085849e8a211f56c9e94d1452841e52d1ecb91922469288314d2542f8a798a54814cc52942543a8528da15229456d5d24e4884393a24a919a29485696a0b9244e5))))
(br 141
(br 111
(k 1 0 0x0)
(br 115
(k 7 15 0x27256c1e5510ad98e54899142242588b90a195e8894d145048a22372a185c9464ec54c2bd434d44ec8314e9c92509d87d18aa192b14320c539a34841744f51160c4849d83ca6a27ab4ac60c517450cb915228a889650a988314ed18c527650d39544c1)
(br 87
(br 104
(k 8 21 0x242182152264554f49b8184246c0a4ad599713d4454f0aea42ad89d92124aac8cb95b12e564919254e44fcbba3e0550ea548a51551524e8a30c50c1a464dca923e0ee3e83ca7a28c615594841e5511531462445092322e9285458f27a2b688ad227e48c9e99212127a35997153246ad91f4e5450c127e22e9191f26e5c813e4ba4228a9f89e9832da554a0a462e53517527a12227aad8a3106a282c9724d42c6a7b2e039a7a3593729e48d3b15b5641647f0a91728fa5a05f5dc4b4ab99353c2ae48c6b0ae9d8ac93947c9284b91f12523e519211832a61d53d14f15556c92a46a2a5213559c2462429d99d1464b4ab8d653c9baee0f658c518bb8c748c2a64b9232424453d26ead8830c512a1526394a14a56d970574fc3069f9970f659c9b9171fd1d)
(k 8 23 0x18228d1114f10e94825228c5895706b4457915b284b3891aaa4b46fc7f126a789c92d50c0da51b2e47cb90a79824192101b4a3050a46665210a91924e4a092952c50488890a725888892d152aaa9e24228228228458cc1192908aba22a78a7a6e25232b0a1060a34a58547cc511f0534b94e42451113a29624c4a5671232c4a91232aa9689ca42a78a09512424dc3285c9212849a91d0a795288b0a4a8549212464e4588438284918972723581fcc51ddab12965c4a8484c524d4f0949823291d49412e48d111410488c10febb82aa46122304a3126948b126a2ae8e89d95b24688821d1126a5054312947cb92422422a45c9290308908ee4445c95207948cb115414a8883c9394849493530418cc90bca220fe91a7e62822e588510529521649a9826289120c4e4949214953d))
(k 8 18 0x25a0909554b4b28892949c8b10590439528ea22628a703592612e3e84a4c5132121314a92942c4834ec22209ea3a888b22223591f2543e94524429496a4a2222d25295a12108906b2a51115d12112a5491d4b4a506b1f48f85b34424aa9850860860942318891a22a4344a329428c28c608c958c870d10a92b26089127215a5aa861461ca8e8609a2112649391f425c4948924c222728a90ad2d4732dc52c2561794f04108ca186b1594444456328c728948e6474b9))))
(br 87
(br 145
(br 167
(k 7 15 0x286504d14b44b53d0545833453504aa5ab484a84e97e306306b083b8d6276ad92712e1351ac49d5b23ab58939435fcd105310661ca58548535ac505430c91945198a908594c912d163604b49a29282429dad612e688c094d2e42fca589da422b659c4853b4b56127a495291b214203d12e49c910352d46097227428492ad205f9a24e8c109527a6942f4a46c82989d2a42524fc519a21622fe54a7a2446c862ac212728ca148511)
(br 158
(k 7 18 0x3148889484d3444ec51c7293916cb90c758c4e44529a2a888872972518608d149c9a8950638fa28623c938aa07b154bf0a898a244a31470512762764e54309a2a82aa4e28a519a2255210b90b924e0f24e44e4913445516328c4aa5a12e15290a7e1a261525028d8113b545a70b11549f92523e28647d390d598e8882a5111724e464847b02179154d124a1a23251f5ec272888909a22e464ab63651d)
(k 8 20 0x4a464825d452ce6885041623c95f4e45189113a514c192d344baa3a0275112fca111f167474544968ad95525a5b459d51167504a9a3a23a2a51151c5f58711d07748460cad98e222a98c8a5a93815d5b0ee1ac8f96d51411ea2825a424d51734449c528bca3a24e2a585034527484574aa9452a28e91160c276649391944456d3144444445726a1dc1dd2d22e5ca8611151459cba89c99244451a3a52c94851cc39a203b9a2315474848b88ea2223a5c85c86298ea296750c28ca2ada28ab1ac228a2a214b12c8f89494b60d4512a59cd10b10479524e428ec791752d4514759c4e4955844442752925a4e44c8d92fd25)))
(k 1 0 0x0))
(br 149
(k 8 20 0xf60790a14a41469497e11e5489907949cc116a364a508918a3449c92129a4f49a92d1290a9a3e5e462afe5ac2b2345211b24e49aa8607b2863146094a4fc91a220d65ba761b214a889531229283153b1a24942423444895255464a5a4a42ea9492147d450d12524947d31c4a49395537c01e54547c0bd2d2dc1dc8f8d645c45c432761591463594b1532b621ca1a225bc1784b54329c53304399231262ae728528304bf26aac92336427a2c429c9aa46534649434ec4ed291b26f8968d914637d272e444411f50c4288952c4c8a18b609e54c53a720866382c4c991eb198214e4584792e222548908e6282326889392ba1cc8311124ce7)
(k 8 20 0x5b811e15ab4a7a11250856aea484b7474588c112a53c93814a8e8b223aa194d12a2220d69289d143316568c149c4198e14349c494c11434fc4fd3b2fc2842dd1d02ea6e9d817ec5ab24749faaa112a79270b750c0c12dc35ab249d1f2e4264968b927229e1165ca5221411668a221542865c8fa49422cd913b39422223a568568a192a2aa4f46ca3a2c87d244688c51211a21922222f2569391b24883b91129e688a19393151d2529d89e8c513d4e44e44e4913446ca3e1ca544548d11b2928a086883b83b9a2909252a40a347c9ea3a5149394f0ad554484c51691520b290a868882753b2640965492512d30442854a22a8896829839a3e1a29687b5149d853d1123eb5a52364a531c0da2b64ed3d17e50cb912949c4ec888d92542c25ca3a222509be918e7)))))
(br 81
(br 137
(k 8 21 0x1525092d0a51224d4792dc919822c41e4438bf2e45a8448489722fc2dcd11420b91523446296e16c2fc3e88f23e3b84e89a90e114a106914255c4e85097e114a73042849309a92719a1e44289313a508ada5a91a5205143e8b92ae5b49e854a5a14268a5209d284a08d125a929821ccae96e24d5912917e8e85c8b59692f24b4c10870a119aa38c507b49ca9810e4196e6886093e10e0f62aa4f49a9273047917e5ca5224c17e3444789515a3145089383c8f62fcb90d11421e4634a449a461825895e0a74949698b2b63445ac8e972738b095f08d21c3141825783d9a2315234a41ed591231233045f8d11e4378629260f22c49f16b0d156c3453f18a254af8a51351351746447912953c4f98218214a689620d2668b52dc3042845f891982b09250b10af2fcd11263149902b29a94e49cc10c113246cac95e294e70429292825348e8469425b88f15a3145a952908df)
(br 145
(br 111
(k 5 11 0xa5515292c6584a8850a9e50449c25aa792723e45cb90c522c95a221168e8cd)
(br 115
(k 6 11 0xa788ba222c4688b9316258992721cc4e45a45c85ca726082e539264a684c96214e4e4cd0609724e4318d1504af)
(br 99
(k 7 13 0x4589950c34494893a4208b252a2a220968d92b2941ec44451d43294bc96701dc935149598aa791f0d112647c7d11f29e50c2646307b18153cc12c62425881e46323620d110a6a7a50d2709924caf05116211f2bcb4846c794440d12447960c4448918c244a90a91d44b41ec588a712a579328e85cc969212a4cd)
(br 87
(k 8 19 0xbf12d56c588608b916917247c9c8d616c9f827c3987b2e4b485ca7249d5b4442fc608990b125a49c9e9724589ca4a14527249d1162c30428a9e97228650860af2139514a7a4a0d230561050cb389e88a2754f2728895f29a27ab1aa22649aa9625a22214349496a2e4f49a896a4eb4858a724742c55f1720a11ec9393217249c4445ca2e2649f3441825c94d272a084c84c8ad83d932a79424e428449ca793220c4f9a203d83e93e3583391756c2153d344478931e42846886b2545681c8318f262a420344a119a929111721211a262ab6a28ada4e096334484688f62441acc515b0f6608489721722349f126a781e4b91a28fa5213f06b14ea1a8a58cb3827aa5a2e334b394112919ac692d0d12154f1171353052515f0b126a56c418ce8e8ad8a71422e43d8ee0508d63d87f2e614c41806d4f1dc498475dd1b)
(k 6 13 0x27245d112c624231890aca13e3b84a42598222e5c94a0813049c93519a4852710a1428e85c850cd12222842ee3d972ad89591696890890a3a494529290e544493)))))
(k 8 19 0xa90a9474588272969720872ceaf8d1030a5248418d3906156c9996345c45ccd30419c2861fcc124a29c5694d0a12e42525099a5b48ea2e3d8a69260824a4304668b56a4a50c71629f95e13d2426682549099a29e60a4a14b304c5060ab6688689110d62a40d156ca695e3d83b8d118a2440c84f1526089714e225450c514522e18a948a9344668a2912528ac89687906d0791dc5ac344448cd06d5657712c5647347c4f4af0488771e42449353d290cd08f92b4a4c14d412e13cc128411f1ca4b54515e345292865644b54f057a529e9355041e4116608731b45087b1122a452897444b90509115e4b682e511554589430b94e462862a4208956c2bd3f34434449a4a8e96e08b94e908259a24e41b45b827c79304484992bc2224e4a725a08a9a94d13931c484b121c39822250c305352bc5ba7213215e8b9a222e549720b91629a94d334e7)))
(br 137
(k 8 27 0xf60e66487f24204844b284cd0f24fc29c369929d88516222c2c49d1211927289d9b24994704f8122928b9504c9334368a113a112324459525641ec62a4208b08b2a45895506129541142306928a0a560832952911d25224c5889294a258284a52b624c56a4216d0a92b4529251829489282a5292b51d045a8e15a2a53b4f44fc44a6a141494ad8934847b364b706496e7384ec2b41844b4234a923a4d4b950449c911254fc4082a4b717e49c9287d484738f624e1225391d1ce15a2a44f47398a1ceb09790f29083283e8f64c83243d92205f2a449cb950418a5e53d4852948c0f26292d0c2244ac94111a2dc2e66284846b53c3d93f324328908fa2641ad2517e554b08908c516e4a8da122584468e729447448c2b69195716e4ed3d0a91b43da42554b089f8a524692890ab223a5c962364931825780c52daa093d24cc91726f8d1)
(k 7 18 0x4955311219a4ec8308e92b4ec21c2953b0a527e928f60f66696e24a2c5270a12e42761554f45892124a2849311e5b92725c08d5549348c2769492724249421c25c6386b28604325c9fa7a4949347425d2b2961422dccd2fc0e66695717221c0e64983999a5b93e23a0bf13d07956425cbf4a4589632e49993513b0a515f276ada7a2fd1d0bca3a90899a4a5b9230b911d2fca68a511d24a4ac90abe48c4393e45824ccd17e2524acb923a6f8e7)))))))))
(br 136
(br 150
(br 98
(k 4 6 0xa111d2946197927a0a34acb9)
(br 104
(k 7 19 0x61830ce522e26c8995e2142fc890e523409b44ce524258ca792b23a49ca30518af0a114a2265185299649cbf394ac91d25430ca904d8c3394b713a2460472353b196638b91820a296e32ca515e083554c12564745c91327a8d8ab)
(br 146
(k 6 18 0x2ac5b91327e28c13c123224e50da28c90952284c30ab31c226728cb49c5987295e274528c109d8670b21d4c10a5982488a90b356422454a8a2bc61913142698d9)
(br 158
(k 6 15 0x9d8d905584f9c64acdf2e42b26f837d2b2725c93725e244638d330c2a41beaf92319e16e4f8571565c9a115e20c3a89144c37c898ac9132a4a284aa765744097112230c89)
(br 170
(k 8 23 0x5c8508579be34ce3075038cdf2e46ca9e564651371a40af13e7197234c870af1be39437cb926c12e7185b85b95e45c9192f15228c2bce528491053cdf1b25c8a5ac6146438912ee172aca560d316e4881969d8af53ce52522e42e52b0b9194a512317293812b49cdf25e28c609722449b8c71ca34cc301b4b89be6b4ae9728e82fce509d9caa784d9522b2a589123a4a44ec9181e4c31662ad3f0ea27c4889335a574b90b94bc2e439569122304948d9152a2a2609d9ca5a4a51a64a4548871822e45786518649c8ea860394914ec5b88117e274639962cc4ec6392330c959632260b7394638bf0f24fc5095e19e2dc63a365648e8b912b2262842ac564e318648cb937c6c92a2b612b22620cdf16e31c69952294348813125e49489109114a2cc3491d2b23525c94236471)
(k 7 20 0x72854859564b1844a3a14a8b92f24650c959452521a41130a14aca8ac258ca3937043a962ac8b93f27651c9b95b6749c9be304a19270911be8d8d92e428a152ac8691964bc918c31132e456c2a53f4ac28537089294295431b2b089a1be1231c645c9d9135e4549272362446c97250c95))))))
(br 95
(br 108
(br 92
(k 8 15 0x9e9392464ad5f143104ba8b8a3a0afa7ad7b2211d10c9b96161448c4fd1d24ece89e8a1a522724f52f11d5045c53724e4ad6d0c1043ada5c54329625ea79130c14dc4ec5b54129e4dd8527e48d8b16d14f4dc28695aa22b2a08ba895abe9d82ca2629e918af93927a164d68afb321021029fa8261453c91aba8eaf22762be27e9785725c4d82760c52b25cb71772524f8ab12b26e18354495a9e2baa289ba4e9184b8b716a10e2ea4b9161162c85682292e4985649f27e4a84988b2accf09b08127c3a8ab30555)
(k 7 15 0xc12aa13e918aaa8a272598891410ad0ad4fc948b31822055524a5c4870834f42cc438b10c295d50c286aeada6645b52b24a484ad0ab1124d80a221cad246a29bd1365d4428891029e89e8892565aa3a15533c12a95a7a22424aaa9ca0a08ea4a8b513a2dcb312b5c413a92a3a2d214f0faaaa7e09321c5189515650ccf0950fa2dcb30b725e09d2dcb308916e33c2d84e956a18978cf1f4732b513))
(br 114
(k 8 21 0x26e8e85194b494a194f0a387948d3b1230f28b81ecab19e24c24d3b28693849943564a103c9424a85541462889085124a2469f8ad8795547b09f17c28ccf067a4e4ec9b5245288e8aa8afa92b789daba1564954b5a424a908a4aaaac9424a5130558a30fa4a51315e22e1e4cb2b414b2921569fa2628c474519255144951713b50c6583ea6e23a22691a4e5085094a448c30a5a2664cc195313b24a8b93f1534dc9184845794a27c398890af1fc3c85290a24645827d372264a98619e06b2464e9861fc3c84b10a44c2d87b18e18645a8624e07b50ca514515f4843f85b44c44c9b28232c9301cd135149295929e282618cb28cd108d04f85e24a2d92144c5289384683e9128980047b039a4a49d132842849287d3449b11354c0ab495131a2419430af0ab2428993928cc1)
(k 7 20 0x1450af24e4f52123a2b4628a516210e0959462c41cc9597152d1312e27d211212944d8b913b2bcaa98224e42849d2325634d391214fc54c284a7a461a636d1d15512725225c6553f246294a11629586d92b45c02c96d524a14ac4184a945475130af23a14649c5549ba3a116b6825a9e25d2b12b4e4b937c4f42266f9510821a48e94503a5089191328a142938312aa1be1a86b2865c837ca134c256a4a42304408ad2d437cc7)))
(br 115
(br 105
(br 141
(k 7 24 0x245292722acc51025641424a41262aa4b8e25a4c887703a92e5081793e29c8713f09721c2d89f14aaf98a14a1d4b488514255852a2654831ca92245187913a0a10d2ac83a92b12b3144aca703d0872849f2a448847c5114649c29d550a719539054a563c829d39224c114b0c74bc5dca32b447c5293615a2245189d18a6582aa6294315a44c50922564106438a122626c569521e4af)
(k 8 26 0xd607b2ac52a264e44e44884896927c314973046d852a5e16928a558970ab4ac8f126156284a30304ab5a418a55a964bc94939149272224a333c146a185498a4acc70a526c1294bc898db244a48a59132a4ad0ad0a12a46d9391461e43e88f1365785692f32c0a913d52ca084fa86a391d2721523486d2cc52d3f26e25c2cd2f09749c4e4166474a90514e4750c69184b9230aa1f4529410da2ac468e21423148111f31c097314af08998a548a71362ac910a70da27410e6286d22648ca94ac3c8564b30d25249c89594e204cf1961520de58c1fd1f12e4f88f8ce4bc27c67a461230e628e938f2314538972440f248a962d64bc9f93712e41847c595c405923d491521023c84b9270f23e8a19470a39371e5752fa5c45754107949456565284164a498a958564a5a3e1526296716650c32a3aa462564389594349d3930521))
(br 87
(k 6 20 0x27a48c5a49187951c3054b05bc4f56328e2cd132f66094b50d210754fc8b92927256c9b82aa939212b21461ac53a722aa9e89c8a314e41982054a7a609164a427c4883593920c5c55b0a69b85552744d1b08324c4d8db)
(k 8 23 0xc983c94624a52495a4e5586912e0a18f249c4dd452aa4f4ab021c4f89749c58d372ac9e9720912e4b496e30244a3629646d2309f2cc5549094725649d3f050d6946c0910f2a899621468a7e2a24a52b02c4930e6528688a1a365b812267a5646cab11b16251a4215a23658a8a1224482951b1493144888f3045998e0539825dc9fa5647c14e13a242538a310e558538f63141225b81647912e244ab2e429c6292f20c156b38c522cc119732c4989b46c33d231662364ac918ad49c6da72023e939134ac9b95311352cc12ac5389b1464e4ad93f14312b03c9129c93d07f27c589822542866394a2724849e89f12a21c2847320c4b8a1ab62d24d84a8a508926c4693f24c24cb70c522c106558689390432b44d98e284a314525e4f51305529d1b24607522621cc12cca9)))
(br 105
(br 137
(k 8 21 0x4d8a30ae95628ca391211e38c504be9552d253892946224558fa27c23eae96a1362ac712921c614a305492425845591d252494a114116a5489e8b52c21c4a48a12c457814a50a924f44498614723a6c8751524a426d250c3985364d49692522a4b0aaa27ca48aa94259824a9087d14a5544ed1b38c2a53d1214ac468891212c45148511b19e2ac348850ab1f44088907190e51c449422c4598a713e294c123a27a554913142a44783d99e1e4224b5292204618c51422c4ad)
(br 142
(k 7 20 0x1a40da929412aa5886c8b20b2628629022d4494790d90aaa5e5a55d2e22048d8a3242564ad0c54e4a480a507a3e8850ca598a0aae61c488ab0b32b4052154ad31c5a9b22e2484409892f219e3e8c546c1f5392929e8628ad2a4394a1)
(br 147
(k 7 22 0x82488ac89b38d25165224539452ea5740de7189b14e5d56d23e608a1051cc1284528a9524aa8a496a16a36cad057142104369752922c4cb15e1825a4678ad2aa6384ac948891525cc909370690b22c42d889292634a8a4a28eb485252514e2c46d18e5144f90e214aa89115e628c3)
(k 8 26 0x15a25e51c9b977286684419294f4b08c515e52437d3f12f1be4385686fa462849486fa7e48820cad1be4d8e50d94e411252838c3baaa508ad0ad3144a491a868d84f4ad25e1c448cc52929089792115a36c50d530a54fc4d86ca6e48cb895528e395250a50a54dc9e9252868b8918a51623045493947c2cc485490b13644847113d29c5480893653d1f47294a166182aa9421361569e8db10e48823e9e93627a489550db149294549425a82ccd928a4fc72a4a0f636cad02cc569b2284a50a1304cf19614a166294678891025681e4529b215a9093f4945885998227a4383049b16221c3b88311e32ca18a708e47c91091977364712926386d92127a4e46c8a90db2b4928b119631caf0a49be2448b858a3e12b37d2f1522aa8d85d1b64e4c54ec139244c515a49444862a5e0a54ecb492313b4fc37d45112564a11822a4c3))))
(br 145
(br 85
(br 137
(k 5 16 0x9282c95a524bc986728d11623145c845d4514965c459872ce51c9f8a314e49c4e9822d4908b3)
(k 8 20 0x31c244e50ee4dc4fd51272484538909631a23149285531657830e2c49b84bace2ccd91462bc364b51822ce51c8b8a72865249492b5754f1be4e4b90a89864e48dada24a32c7186f8e530c164ad0e215a448c51a20c7364518df0ad394a5011a9e93737c9113d13d37c6091b27c3a8244df28c568792e54511b17216233c4b9b229c27a07947c1e4b1244a59392e43a8a116616a529be0da2aa4acb59472546f93f0a54849c8af0ba2c4c70af27e52ccb87718e20c569372ce618494ad15e284142a48ad0b19450fe60897162928298a912a2445699e0ad164c715546c9b0a9294e54ec504a393911e2aa152364449ca36d370284588b526c304c33954918a344a1a4e24a1c41e4592c21666c8890448a3a5627251c9392a6f8b515209737ca30b159cb90c35242c4ad242314508d11b60a92e49c91b18e4849b8a74f51d))
(br 65
(k 8 27 0xd91be1c651c5386f8d909f1a216c5688b0fe27a8da8a3a82d0a22362586c8f60eac188d8cb1663195e1be0c6314af24431c6f8db19694872a2e1c631c9b0e533c1522c46093623c508d118a294538cf19619e598e31b69d8294b314b28c718db1cc46c32c679b22bc728df1f408f95a122a1860a729d89d99e26c12a4fd3b136bd8524c991f07b6753b25e50d4b39404b276688689362245a8949827286b2ea4bc5993d514a7894a4218e6f98616a2c4638574ad2444a8a11a22a4628a715e18a6f81d432ccf3645093b2cc32c588af26c6d8729868e84ec3392911623ca193f02b545244ae8b3a922929f88916a14a6089d952618df39426c6f94b28c4a5211c62cd13)
(br 90
(k 6 14 0x568d911215a508349211b2b086f8d94f41462568e93d37c4d8cb12630c3a9171b65c89e9612aa2b4cf0579ca28549)
(k 8 22 0xe3025e959465c8e30ea24cdf0cf2fe6c8c70a0833cd913937d5511e524b91a2166568c523e3954511b1ca4d8678584cf1665cac61c61726f85694e31c26ccf1b632d3b14f1c636d2714f28a30c1864892b0e32e44f9130a357c245170b92cc3a9be0a285b146485131be608b1394a112718a32c5985686c95e524b68609ca314958c61be1bcb90df44c28e03cbb8f61be3192b53c2e4658c524c6d831c658c516638d450d926c314750aa9b237c499720d9514528df1c63186fa2636d5f0df16649c18ce319606360d4f0af2265dc728cb1d46d8a230c2a42926195a1865791b1b224a6088f1422aa6f84e4df2e45386f9c62cc628db1969d8a595509b11e2b430caf51452409130ce52b430cd14ec344568a349c508df0d92e42854f14e314598cb2da948728df1c632d172341462cc60c9d88b0a23649391b1365c8d11210f6658db25c6186c8c733d1d))))
(br 155
(k 8 23 0x1722b4b304ed2b272514b90d61ec418ad88f12115c588b31064d94f2dc678528d109493e5c89d0b92dc6289316631ccb1532bc33d27236062a36578b915f37c939c609b37cdb1851be12f2446d9592565542bcdf38c24e71a420a533ce50b79272bc4b89d1726594219637d1d09b15a12229e528892c24749e9961165c89304591b4bc6793b19647c8b88915f2b45091d2cc958db2d40ad33cb51824ac6393930c2beb48c12362dca386c8929821ec4b88d9255a415a5296e9d95b0fa37c578cf0972b6129394ad8aa8d946ca50a549c5ad3f13b24e6799627627c6f8608ea514a792715a5c82a49d88315a4e45298f19e5ad1b0b94a453d251961f4b323e45c51c3053b12137c2954f27e56c67a5613f4ac8da3a172514474df36c5ac2e48f9be718948548c127a52c47854872a4e928569492ea305290e52bd3b1274845a85698e4aca191f30cab)
(br 90
(k 8 22 0xb081ca474a149c4485094a61490a9213419e56c8d891224ab8c315e31c6095108937c90a7a5140f2509591523881ca3c8a2a922948e9420729423c8690e2ac8528395591e4348ca1be33ca92563649c93d55423a6c8a481c4b705192722624c8715620ccf25626cd92b220424e6794228a49c910479b21368d92eaa82360e29790e6c91723e284639212cc28a89912568598c6a361b2ae8af2ae4fca894527613d3651d0b33049c9272920a515d5dc478658439162cc4b0931d432cad0cb28c10c9e93e08623a5995625632c59ac26c88992f2564d84d88d886524c122e13f30c899be25637aaa0b337c4ba3e5c821cca98112229489912514aa84bd692b2194e69b53225e444941093a5624e72a921cab08a4a4250849ce523e0e5524892262aa8d92b272484638b3113364ad0df12b3653d1550d94e4b093d0439b28d8c311b4ec899490ab37c4e51f0df45c37d272e54b)
(br 160
(k 8 26 0x4fd254748d95b2960ad08b2c6634aaa4a16ed78b48ad46c4f48d972296236a7a7e6c8e52b69d9470b94e42aa638ad162304688b918a9385693d18a34521056a4e5e4728c51a2584162395271a2929210954ecad93d32ca4851ccf12149c588254cf31c2765c856a425b82dcb930412a1ad8526c6f95b4ac484e31b612737c72986033d252dc4a96323611d6153d28e6c8c10c12ba51c9fa5614719e6c8c14844fc7f0d928c18d2e4d9186938af44c49d1f0df06f93b19e61a561f4ac94515e25638c6d8d119633d2728646c9291f12b1be50c8f9253048e80d153c9b23a8d9492862ac2ad2716228c579ca12b1865a4df0df484938ad1622cc5591b15e33c1be9793b24e47c9589f28e494c144c2ba4892b2e4a1)
(k 8 27 0x8b857a3647c95853c949453641b2a29592568d83fa2e47c4acdf2e42c22a4a79b22bc7295127e6f4d793d3265249c8b91732a24f45793f46c37cdb24247c37ce34ec37c9594f30c145244578b1394ae82ae2d891157284539ca5fcb896313e51c5b9821362bd1717f1cc9f87f14619e1914a4b736455d431254f44ec9f8e546c3049f85b11628d2b23e0953652144c044986899ca3445c8c514518654ccb18250c5187295e36c9591b0e31726f86fa4231d27)))))))))
(br 137
(br 108
(br 115
(k 1 0 0x0)
(br 144
(k 8 19 0x5fcc92b43e85ba7a1e44682ccad2ac58428a30977324ae8b0b2219e28979284368c114a13b5845ac5255d4a43049d9474f49aa9613b182166af992294678a582dd4b4ecad256928438a591b2cc19e51d5f2845296a13d57c4f417f2ccc92dc679474ec2ee5fa3abe852cb728e295730a111d2ccc28ab1773042b57515d15d2b4cf1925940f25aa7a16e27a6797e0a3966568a51d52847d0b1942bc89509305696ec685fac615a67867a5692a820c114aa38284c90de1fc9e88f1622d45695610e25457ca10ab494569662fc24a598a392a2b42acb093d2d449cbf33cd3)
(br 148
(k 8 18 0x12b284930e620c4784384d89791b12f5846f0834ecc919e4f427a4580c26490e8d89d2acb30438ad27ac897b2ae1bc67845972a5864811cb31565098217224c6691a0ab1666794602cc6f32412264ac20b3324470c914ab99421924682cc26a508871226088b3254b11e1660e61742a4b309d17cc92b41362cc294c12843287d0cf2b48327a1665c84e84887303e4ac428831c4478508a595a598274732942e49592537a60828e399822b4c92acb70c124e20ca589786f48b0a115a59a665dc1784d8ae5b86f0b30c10c10ee21c735bc9395613a282928da16e4982142ccc11165b86f1262ae3b86d2de49ca9ab614b5dc2dcbbaaa1f41dd6f0b75045985990e4bc9399e5f8296575612d22c2aa92512561451d3d0cf2b4b30979665f89112b24a24a6494714a0b3324a3893b4ea4855867af6aa93d304d3)
(br 176
(k 7 18 0x16e12f27e698ab95927e54d5f145554a58b595f19e050ac65b8ad0a1514aa8c916248859cab34c19ec68d30552dca2ada2da5f8b1ab20c633ccd5052516717d2825fcb884395a5545ca7e25e59cada8a2829595d05fa4a999570514c9494a59412b64fd5927a9d947)
(br 142
(br 160
(k 8 20 0x28e08d9725593d21c478558de20c6682445ca7e1922e49e8c21365881f446c870792ac598b910a9f89b0e6508b88478a494259c55cb30cba4a9f95627a9d8508b315a649335a428455d492761165693d56c106438b30834ec69c1cc4fd47062cb91f2ac0b318597664a52dc69c224bb91b0daaf821a7e15a5588b1bb32e4f4b39572ccb51630a11774ac2e453d552ac28421c499723d93d5d412656829e55af221cb90b72cc9ea361661425ba4a6785a852826d5b166494959421425a96e0f64988d8b30ce1e4a788311e4f40c25096a1665699e518df0ab0b94fcad8a795f21c6785193b13b2565089b1162c4b72fc236678ab0772b4285252ae4ecd3)
(k 7 19 0xab8cf524af9970ad2aa2041f53d51cb30aaa9234c4fc21d690b19575240e5224ad8b334ea4b02171524b6ad2149574b4b225fd5f191292aa94224a08b5a4b32c410ebb957204bf1220b34942ccad019ab491216e3d8c8981169514b3524a13242fc4fc9a92b28e294624ac88909797e4acab88e19ed08a50cd6cc2864bc8734d49284684b927a2c4b5))
(k 8 19 0x5096e47c09134ccf0ab15921cbf0cf24c564c90bf54c57c57d592dc17e10d83183116145284930930a128a614890459265999247c5193d57c10e6082ee2bb2e60c26c932aa09124cad2dc15d2b0599264fc3f9452fcab04399210eaf95527e4acd30b714528c2848f12a33428a568439a659828d2b12b2b4bf0910e659cb18ad12a14a939566782dccf15f26c4785a49319e558a314f55426ca58cf2fd535052505b92b0bf3945655505496e554598aa97e34c95a822ee1265b8508c10c2b22acad20a496e116599261ad41325254ec2565541452cd4927e6484ec4acbf4fc16e5689d97eb484598217e3245b93616651a8218758c938598de4fc5f9a62aa2825dd3b0b74accf49449417e26d2515a24aac9924ac4954919e2d469a6a97947))))))
(br 144
(br 104
(k 7 19 0x9195e2de25a1848d0a6a46428428488c26498628458861822caf5bc5bd9313628c2f22c58114a4281f56f15e2c4590930fa13a2c8e61231cc4d8a510a5097e286939ca504a58ab1522c60fa141292a396349c49c4f8ea27a41858d1728cab2764cc33c26c42a46728244a34b424a0f2a0956564c68b19474d49993b24645849ce74ac2bcc33041562b24f89939d1b)
(br 98
(k 8 25 0x28451c14a8e95620c468f21060ab23c52a8e2844f44194721c4a9520f2958548284730fa2044384788b2bc46a8e0e711a4387d17e15239a562d65382a4d329619c2c94a08322cb330424e47cab1432ae1b4504389770b21bc969521524949e8c20a94b5a10c12042ad1f34c55d4b10a4f8166104439ce1344a83d14a5484cc4ecd319e739821e44685494e2fc27aa389f1064fc34ca923a294ab1260c12b26048e86124a5245f9a624c258850be294a126413e57d631594751b15a169304514a925222c5b92214234c8b946069a56508bf23a6f823e3c92b34c508ab29228e1943c84fac64ac488d3304b1016e9e86d37ca495f24c0a64acdf28e49c1ed3d17e15e5b88d12a2b4539862ac4eca48af34c8d8b3142494c9)
(br 86
(k 4 10 0x19e28c588b557c4c93d12230ce5)
(br 146
(k 7 23 0xab8a11271ce4b41ce93afe1ce1ce93b6e14634da51061471474eca493539c99873a4e13e5f869abe22e96b260738a108e1fc9f8a35e4cc8b394d6454752c0e764cd32de49d2b30411e9392b2c4276534a09828d8538b72ca4ec49992184304a904889f304588a919257851ca08a3304cd0c158c0608e633ca11625f92713230ce5)
(br 158
(k 8 20 0x1822fc9910246c6f8e50f2244254a904090629c9486093239448a861ce8f84c8af12b14e5484f8a92ac4a89116e30c8f0a3949304a18ca1522544c8b71c40af38cb1855891a5673821c3d8a515623cd351c4aca397e17e728244ab17d326729366084ac559825045f88d30c4a8fa28e1465582acc120c5f8d32c45a85042463d8394428ab0459d29a0410d2538af3059127e11a2bc4285593225426cb11642554308f5247d3240752a4378691022c54713e0234a92fa1854734c998b114637c4b49f16a4c91d0e2324b3)
(br 80
(br 176
(k 8 22 0x1b516904d37cc912a22e27cab92b0a915e2d4608a519aa38649561926182689522e28ea694552c4ec56460a8e4ac9f9572ba0f64894b01d64437d7d14b61c6691d67428e1bed48a51a4ba95d13e6047289119a4756934c18233db557c0d26088b84d37c4f89112a1be9591d2c691822c5789b10a2ac598c132465031a8e8c68cf076334b9a8e9d8aca6a6995713528c52caf0548a7a3ab48c12b299848cbd94f1234ec559a64d4678b7296949ce0cf5642949929a0f66492315214d604528d24a52d)
(k 8 23 0x1330a5ad22a4a29592acc109128c1475749a945304548b32b22944d9292bc51c4e88b2961335a49d92b332177574b48a3b26ac8b5a6a0e6a29822ce948a3a4e2ee48cb284511a5484c99a246166b594b14a2acaf34c1226089f25647494a362762ac538af16233c5a92d2b205f99a3d945156564af92922e48c288c116664869923296564949414ac5956319551c5ad1d52427c2921649d07a1244f8ce8da867a86ae8a3a966084ecb32a433d1d03c95d3049134c2ea5acd32862c4598c322c1824891d28e4aca30c10c152c5794910a5948e8fa4fc27cb192b23a4a458a3619e6684d16a2de4b4919ca37d790309a62a43f92715e22c5192b1262ac588b723633c95))
(k 7 25 0xa3829253ca1826b4a514a592332204f5a44a8810521d54713b234b31566989f2a49589117e2dc6785585584b06722cb326a07b08b2ac8f0d61c434c771332fc9f12d282538a393327627629cd320c51c2ac9913b29c3492208b23c4d4a088b28c20d7b09a9165385248b28e27cb309152d6305d48f24e52c4ed5734d2b30434d1b39c5a8c9)))))))
(br 148
(br 96
(k 7 20 0xb627a29c19e152579369286847d2fc1ac5547d0af59cb952c4795616f30c26c558b952c5155d0af49c156a499e15526cbf48c30c4888d10a264548af2c2554479920bf2aca339424a30c52c9e992728b933415e28ce54cc509410c52aa1dc9d8650e2244958558a15249e92534c122508c527a054a820ea9d95738c598af23eaa89f1928d92d)
(br 104
(k 6 13 0x448459726199229a29aa18a194a2d23e97e17e6785f9461321864f8ad0c92445481ed6b29a24c1b4bf2bc2fccf04ed434b45354b1162969290617e51a460935a49691f1522bc5c9367291b)
(k 8 30 0x2960969229397230c598a397e13e579812c24cc49cc9028a4d4a196e7392232459a3626646c136649222b42849189b13e29c5145a4af15b246488ab14e28cc519e0ce598c32a44e864849c9999229ca13342bcc08a517e2455d1913029683d82cc9689d28444a665756134c284b08af14a2dc39ca91862cc6489681d416d7b2ccab8ad12a1b4398a314a2ac4b4af19e37e9e856a96494618cd2a444815a5492d13a5b4929714cca10cd15a93864922574d30ad069942668ab46c61048893ae24cc538c8971324245811235846195d19e548bf166274711570e20c915a156554b948c529220aa9792ba5a54d14ab097e33ce50c90d34b43245092d2bc51851848a4e634c09451274cca484a8f22cc459725742bca912b46d41)))
(br 142
(k 5 15 0xb503d8892462d25253b1366f95d504668a10a1394b8815630ce55246f9332bab087293f1be5c91b)
(br 160
(k 8 28 0x9589993e61cd28732ae52ca28a4a8e23e51c5294530a2eab695949caa982028d2d266449792b26096112a294aa8c324425a408be912234528951229e8ad27e46cd30e71494b48d8a14945788d96a1825481224ad2d106234509450e74ccc10a11e49f91b152668df08b15e09510a26d2d048a5a668c31252bc49d3515a6982bc609a649c4989b1862fc568b72769993f1522d427e44857ca12eeb094d24664428427e56d2d4bc29d23122bc96d0875549d84494d4f4df060a4a8d8ab3241be9a9252c40914b42bcc916622c8d99a4fc548b52e420cd1)
(br 104
(k 6 17 0x9297e25a5785f93a728728af28c17272aba08d092a465e49397e324ac9533949a95d5144286192516e2aca29520831523148f8a591a5bc5095726649c55a4a39c96982a493d)
(k 8 31 0x14925693853a7669859ca3942495331492fcc111b15a6049396a48c37c7286285a8c317e2cc66a5a40840b2225456812d2b64fc9d8f66f8224df51437c969a626a72a92124a10df5641be142302348892ea9a89699a655490cd5f463426b520ca8cd2249fa92284d4a9a292ce8b4b222d2b698528a24e28555014e369a637d492ae5b49f945236bc855c4d322614b49552dab88b492d564112a48fa6085592d1421a64e8af19a92896827466a5a50850982254aa8ad12d5142752558434c610c1244c9069982127037304ad850a7e1a69193316a25e368609660b32464952d515490df3145689112a6495224a12d13325a514429a619a9293f0c12bcc916a37c4b4e55253d162005526c7b37c9f9929a8a90a11029691b123394308b1122304b9)))))))
(br 139
(br 144
(br 102
(k 7 23 0x4cc6996323a2fc538b31961962461b6608b11a41a6408e717e2d48e8b11641a66d8b326632c4ecb1a464b45f91d2843047552418248c6599b2fe2d48e8b1524b89794f44f8474919425e48d8cb14e0af29224453942274529a62dc9e8a194926e4d4bc94527a6092d1ce2345fa521a69281629e86534c6582bc8d27a918304d34945f8b54e44c84d9922a44a8e3)
(k 8 26 0x3045bd230c150c658b72bd4f11626e0a495e60a9628634cad8f2143304a6a72a29b6053d37304688a72bc9c89f15a3244da364cc0c259a3a14a15e1668e89529e698a2a364b46493a14a133304598294c11429195e0a14bc15e9191e21c658b72724b89c94725a2949d0af0559b615e688b716634c539822751b0af1a658c8d93914233846ca515e41826e284af2ae4b447d4b26622c69982314678b719648833d812d6254658b114a1e40b34dc2cc3b9a623c8f9b63444dc998d328452cab0bfa664dca793d0a134c3d8d12d652d2325a60853a364d81843c8912bcad0c51668e8494c115a46cc94ec494a90e30ab1431563b8db0b99a6348699529d8a10919c64294919639ca58af49c52457945246294a782965595e6095f1ce2fc969462d413b3242aca134c4ec9b1462cc2bc5f8c536c32462a4e6f850c6499622c4d8ab2661928f8345452764cc938919924753d09b14a8d89d91b494e5))
(br 114
(k 7 17 0x344b716a968968a12c225a9d9512ac49c122a9894a6650cb914f24e28a2dc25caf15a12e5c8579929489c9334ecd10c94d44ec9685cabe8e85792d4945a8a132c125142a282aa9495e4ed272ad2311b2461a215e918245454b5292da58c2e4a1850a464cd5111b474a3)
(br 104
(k 4 9 0x15612e579b628cab8a11ce4d453d2d)
(br 111
(k 7 22 0x514152948bf2c62d423e9e94b17e2249483592949c4292d2a228a5095691893a922524d85099a4741729ca764cc2c42249b19a474529a614523a5c891a76284588d32cc23a28a5797e23a244449a61632dc4c9392969d85298a0409666984d962284528b7334db)
(k 8 28 0x97a5a58c5793b16951459836ca51669289eae215d28a6da5224a4d86daa24d4057a52a293d26a428475331221665793a15e4f4489621229682ad2d3043049e9610b34945551b18a529a613d25a999252522bc8ea9212d304c90b491b2bc2bc08512a2242d8b12cc1325995e9989123e4ac569430fa3146492534d3b0d353c8e92d4e42ac699350409668e869a724b4a3052955142314d31222e4a905ca5a1a6508ad27a4d48e96a1672862844492d0c124a648cf0b990e4b4bf1252a45a8ad1732524b4c5162474244a52aa698cb15e9388e85a51d34c6083b889494a489908904d12a5543293d0895b4b30f227c4c8910b32c465832c9d96624634caf16e0b3644b146c3e840a4a2d45f91d4e454829d392be52c3c8a112e39c8e97214530491857aae16d23a554658af34c488b71522e53311a39c5f9514a4939351924b4cd)))))
(br 150
(k 5 16 0x2a4c50c32462566497236448848c5998a908919392551d1822843655527a46c68925)
(br 141
(br 142
(br 104
(k 1 0 0x0)
(br 108
(k 8 16 0xa14ac152ba98316a1662ac2ccad96e286334cf2e41735d5433062f226a334284a32dc6f8c74ad5550450429e438b315aaa9a612f28450ccd3241dc282568a1555230a096d0cd50cb91424485a893a4616ab39430815541945a82c8b35a44195b12748c69a8216a34c7105985990e6987913e28c48ccb19e2dc5c8fa01ad7561461581055aaeb492324e56d410e2564894f42c4a18658639569184f45895659855aaa1661666683e93f2c4568b3996648448ad1022c4948b71e454428c558ad192a085645889b1122954127e5b849c43a8227ca989f96e19aa895532c91854a525086592327e2b4c885896624ec189eaae15a3c9a6928e7)
(k 7 22 0x12e284588cb2b633cb8af22cc25cabab2162224ac9290a11be2c4518c74fc285852b633d412d20b336c5595319e4a4a0848469252b485892118a3c82c4c525e2ac348c71960b1314668cb1429f95b14a33c9134caf8275691560f2908cb48c1ec9b8e50f257c4b9232e45a8e71322a464939)))
(br 154
(k 7 20 0x2f2182509214949e8aa93d2cc9b2866c84a49b5b462cbf93f2869ca761550912842accb0e719e32c8704ed59494a09366c8aca7227a2b52949c3e94507396e24a224b30d94f45a93914e304cd15e0ac9562d4d91ce48c649412e4628d1)
(br 144
(k 8 25 0x1855140d932d451662a453a4a394a512a05b9b634ca519e19c638e312a2cc294538b312a418cb0ea4e464a7613707d48c4dca29c639ca0867284698c716a4f4284a29590ca53cb319627a4a8598d313e25c73a4a27a9c88319257827c4b8b5032ad6649664ac518919b61574a4918cf126294648b515e2cc9e8a9132254d30b14e41251a4d324639ca096327a2a44c8c9272538e312b13e6599a058d4119e28c638971a65293d2464e4408c9152a292f2b20ae0af18e25c6994a5dc588a91929e8698c716232c5b8a111a25c64a4a59c1566c8a912e3248723e9d95a0276a59564dcb189f304a08e718e34c5494a2bcc50b70ac8a52acaf28a6882bd371ce3345a8c90cd34c978a305756916a2ac548c92849c94548c2dce327a29c688cb12a2b4a09252442723245997329e2447291f4ec2cccd0a52b439cb597728a0e716eb186b1ca9d91f1823253d13b1ce33ca692925e48ca115e3449b)
(br 148
(br 115
(k 1 0 0x0)
(br 100
(k 5 17 0xa08a11223052515a2bc939431124aca797918a3449e8b9)
(br 75
(k 6 18 0xa50a10db19a28c729825446885292232c6397728a9182cc5799a31c558c515a2a4529a6095334284af0a515aa28e518224454a8226c5c927)
(k 8 22 0x13e1b2a08a09721b22a4ad0db0d91962a46888952c4ed591ca23e56459cb793f4ecab88f92b57c52c730be5c852aee1724f56d09da965e49e8d126c4ecad9432ee52cac9672ae31caf14b1a247c6295b49c4f49c8e50e5494a295b48c59d4f2ac50410e6ca8a274ae86d9822bca5959054cbb972244a89b22ee9d86d85ca76a08244d948c579272ac156a5a9eaa8578a9050a4a6c8c10a289298e6c8a929447c678c509531c9ea4e53cd30929730da274aa8a3304528991c626c658950c12cc548a7848ae25fc638b70ea3044f92b1b22a4574b92723942e555504284aaa4612a9e99a0ad3649d81125994231ccd14127648c688b398e334ac94f26c166668b394a698af20c2b4171515410ad4aca594209da965c8d31272b42553d2ac27a93a4653cbc8c524a3448d))))
(br 108
(k 7 18 0x2ac5282849b5553b15549c4ecc90c954d592461420a913d2cd2310e33c5baa26683242acc124615269a769c8e71632aa2b46388916627e1522856312a66c276a5b1a554555590da528162569394ed4f0cf02546d342639561ca60872895162658ad31693855469a76918514a59594ecc90631552842c4c916e66a82928b9)
(k 8 27 0x58d3948c4e4b12a627248c5aa9a0d34e448d6325422491a4a2642e2449422725c99a14f1810cb4e4cd0db4f4728b553497ab249c5449c80eeb994f0e325d392f25449b848a7a2d4508993344d8b94ec2b2508578668448ad4ed2513e33cd30b354c9793d1722ac5a923514738a91a227210e1729ca7626c9384ed25125171284a89551a2a28b913938c4da6e4bc15e928b929e49c5094548c1592852534c5a8578578b31721722ccab4ec2466884dcd14ec3c8a9544345592722d4699250d11a6ab91f4f47398204fd2b29e1dcb914a2dc419252462c414e5b49194f6245b8b92f24482cc4a9424ec92ab213725d390ac897040a9a588892721265c92316e6d8e31e4494438b914a33c5186d94e2bc3c8b715f4e46391a0814e42ba449711425889124a0db2544ac449423c8cb34c4ec5ca7a2d4cd13649c548c11a2a08c9))))))
(br 142
(br 104
(k 1 0 0x0)
(br 108
(br 115
(k 1 0 0x0)
(br 146
(br 160
(k 8 18 0x48cb109f2fc28cb30be1cc09f2ccc90b732c6790e23c25c2c5230810a2599361022fc5b8a30c92c4cd034d492c4cc8b711230a5588129432c649230a52cc18e648b719e4f4528fa13d2ac890b134c590b73064f4669520b38b2438d319228c5f8b126a524ad1590cf0892b25b8c92a4515910b22045a53505499e34c64b0607a3c8b1058b062dc54b1a28a28a4089b0e64d4bf09d8a926a5985f99e32c9199a087162129334bf322c685880d032c08791630f469a920f62e62a29589b2dc25c9f97e2a4918b1394a1)
(br 105
(k 6 15 0x244ad13e21c5f89f8930f64a46782389b2a2439591565084394a0912b45f98e2a40fa569920bf2a24f5570c2598b989f84b942b48ab96927e5984988713e4eca50a48932a2638a50bf1664e49748cb1)
(k 8 20 0xa112e21c22c09f5fc999424ac971f46684a4b32564e832d291775453f0cb10e4d44cc9588b5449d8ab33c0ce394a122413aa48c709d4d4ad0515ad25213a1f4c8b32a8894ad22b427c3792b1960da4d813a50aee6789786521c668bba7ea495955406726cb30b321c11d3f2c42d6c88b487d25c61ccc8f62249f82843ca92d089f9a124428440aaa12f32c548c716e2ac9992b05f16e10265a7e13f2dc2be0ba5fad22bea7a5e322a196616e2ac7b544c90c08b114a1ec970ee192b383e98e162c3863af63222ee31d4536261c8116366469c19e3e87918e11640a8a26a329995a45ada10931962946485fb422ac678cd4fc0a132cb38ca93611c9597e244548649622ac5285f99a09759cb30971ec1943d8470ea196af83e95a0f62acc931c2ac4d4cb33d510c71662fc194b106d0588a2a48fa0b1524549922762443d8a90e626c814e523)))
(br 92
(br 145
(k 7 14 0x1561164e4959792fc0e2195492f22ea9e833d4917e2f23e8d0aaa2f69eb3217e5552b0ab1ed510659562f26f9222d42fe4bc4ada11565442accb19e1ed4907b5d4a119916b2ccdc89b34e0f6518bc8b32ac0bf10cab0c66585f99e4e541)
(k 8 19 0x678658a79661e4a104bd492be508b70932b40fabb84ad4927a15927ebbaaab88555772720a24a49c93d5a59109f92f5dc195355441949b25c27c6d050821aaa4989a85dd552764992e276398bf87122c24caa8824e4b48508a26783594322424c1ac8713e32c12e369165897e27a0931166797e0cf1125f836a52af9390c22c4ab12204d4b74ac4ac6529e30aa192616eab84b93e07b56ca313627e21c8f86b13f23e5a49d88face4f44ecba99e3c89a91f28c33d43162559391992862acb50a18b519a2182ad4f4fc16c672661568f85aa7a5984fc599562943687d0ea334408b10f616e5084a4afa8e28e2d8ab12e43872aa610e3345193e10e6799605a6642ee5084eca10b42888125c368209122d6ad8cc99e049a76a792715b4f4470474e433d432fd41))
(br 86
(br 158
(k 7 12 0xaa2cc4845ad4525e91813659a461282ccd319e2dd731670cf246288650cf2463c83c92eaf83e9690588f2145450656f4bf0ab246aa8c882cb326d54103e87934cb48ab02cd212952312307b1449b1715541e4b483ea462425f85a47d07d614b30bf33d41183055ad26154121d75056cb490ea093f1a655491890afe184b5)
(br 182
(k 7 15 0x1885448718115d26a5fa9226c21c3e9925085996212e9c8a48a89925d4949395a41395a4b112f284d30c20511492c430aba528a89221462dc6787902dc87574ab0a309449cc91a6043b06644baaba1569c8529361f4b10ae84721ca792b2fc164548c92d21525a452aea2a8292b383c97e438612d541)
(br 164
(k 8 20 0xd35143285897d0f22469087132a0b70de648cf1232c4252bb84ad775c42c9210512c4bf08b11e19e4b9a61468f848d2116263a8a0c71443891f1461231ec5996219e2562d93b16e3c8a8aaa166224658cf0f619e6988f86f48ca12747d04c89e28c3f8909622463c8895742a22862a2978a31513241ed212d248c9caee47c104c71f4128918bf1a618e908aa1a6ae8e60650f2b594350448c698498378932cc658c71292dd2f28225e0ca285230918fa648790d355ca0a4218e519360f225cb50504b50aea825fad611c504938772d2648a893f13a2aa4fc678aa8b15a44f0b10b113c90b32155684bf4bc3241c4b5282154651692823d8a18ae8ae88266490a82c48649694e487)
(k 7 18 0x6592326a14f21c3e99224e06458532c638ce4fc5a88b28c545430b216e3c9355040a110ccc8fa14333243aa21c4bf06f146306438912ce19619e164ad93f2fc5989f927276574a190ea084ec872d57103ca5650c439670338bf114a34a41e569))))
(br 158
(k 7 19 0xc72cc14410a5989189b2c46787a5f89714a16256490810263966529690c211625c2a25994a289a61623c8659222dc448ab16a0ba9560515d4cf0595acc295b0ab2d6918ada8644810cb525c06e294b334c2cc4497ea085f8429620fa2c52319a2445b8ab1522d47109189b0b52ad410892642d4bf1a62c4388ca1a626555)
(br 80
(br 170
(k 8 20 0x16b2aeae95925e6944d85452353c1773349396714155c4ad2f12b53ccf04b94a6583b9461cc246a494112627c9b0cf08b32c9d89b21cb50cd0e22d49595209b5642b29789b21c4fcac87b01646513643aee55cb334c043a5e3297508a5986685493625c4d1a6274c909b03ca822eaa889d27e5192f2763242b23b89b0c94bc872dc21c5993f19610e698c924655832c93aee1bc28c9726a16e9f93b13f2d42dc4f8b52cc2ceb5a460cd4bca18e614333c32c599164ecad867aea096b58265950864b90e0de4ec1acac8861dd4f1560ab84392ea4a5e48cad84baea4d8ab82192e1bc53d3f0711cc25c9f96e2ac9189b4acbf)
(k 8 20 0x13b03da765994f196b585b85452b55c4394729e47c19243a76af84989f89499e2be2be192b690e28c66ad25f8649622a43064393b0a897eaf966978678a32b632c5b8b11632cd4312f03ea5e3249715f2ccad8ada861ec73059abe5585b52f2ae484ad92b27607921c728ca5a8978b30949572cc4e85b92e6495b0f64d8a513b2d256ca1843a7e29421c10a64a7e1ccab89d94a26cb704393b15b50cb719a3d81969f8bf1124389393655823e28d6b29e9f92126a116a196614310e1687b33d4109d99e2c4166908b112e528c8ad21662942fccf4bc24c5482cc7d27c558b517c2ac7312f2b62ac9b02cd6915651cc28120975ccce985282259272b629e25e5fa7e1dcc489fa8625e11ccf14a28633c7b21cd309709d8630de3e97e1ec548a7852ad6598731361965ac4d9a60fa4accf3122ad23))
(k 6 14 0x33459c66ad2274c90f6c084d88b27c518a515207921c28c4d96a20459cc909f136204bf04097e66a8217e5c4710ab14525e0f69c9021c523)))))))
(k 7 22 0x5f9be9f95f2aa39c5a8a10df484998a4a461622b64fc6187319a908a884e8a1962284489754845585f9331e52312337cd3034cb125248cdf4bc37d1f0698fa21c990b524654894a4e246638585232669c84bc4b9270585214ec4f89925e30d2313722c2c52b11262858aaa26c559923941910cd50c2ad6148cab96929e52417e61a5223e999be504b9)))
(br 147
(k 8 28 0x658cf504be96704da82568609920ad504608c3192508b5060a4a5f8c1ae615a5446082b54116a28e5099614232c4385a95a678918919365f8db12f246b98c352413959d232861b25a85591e3253d02954d2b22ee978918fa4e4ab97328a59cb289189194a1f4b99650d2246a2959186569755240fa9189195a38ca28a3ae69e8951852e6594b89670c13244680d5413265082956b2e659c505632e2c885ad4125ec38a0856a9a5c4b29492b230c979475f49fa4a698928b3a7a5c4365352b230a48d412d630c67a6e345212d25544dc4f49088f48ca194f07d1672461f44795a29a0cd535232e25cca297526a50890a6e19959d55524244509212544489e9725b468a5231451c1720f26395603c9569293d252658484cb2aa19e9289b2854116a36c3253316b1b6958e312906d8a551c494cf504b195b266125125254589b2a98494a697554c9c89499e4ad5534c2acae8db4dc6193b47c7394b)
(br 151
(br 92
(k 4 11 0x14b2ae2a447ccd2a25144593327e1166f8e5)
(br 97
(k 2 3 0x4dca08bf)
(br 143
(k 6 13 0x25250856869a4a9089ea6e6c8b529491a8a4e4282324a12c64d41b2324b318e25c608e51a69293d2726693b)
(br 146
(k 6 17 0xa53044c8998a757c52c9d26e28c2ee9d824215a4acaa87332ca15140cf29256867ac62a5452aa4ac609a639ca513b32417eb185fa5614437865151256918c716e0b11669193f16e648791ce668669226c8e5)
(k 8 31 0x4cc6f9b632c698c91ca1b69580d25f8e716a34c9b1063946492b09b284ceac21424386f92259cada7650c2cca681a84d2a22c2ce9372825f4b48652f22b2b295d2841a585334534a285149b9b622c4192312633c5a8b31a632ca1252276b08918d9132668a92940994dc971be39c698bf19228a13237d65284ba98529a3e81a648c4192b19e5282852b334728c912b1b632d3b51436c5cd3b2661424eccd1a660c67aca1832949daea1b650469a9a13b2465087136a3244f93928a6755d09d99251c875241773649183c99e1c434a925844092917e50412e6c8d303c8cf1961a663a922fc3b9612953b2b2244ad0508c9584599752ca2c44d8a515a4ec9509194a6886094524628cc5484aa819e9088f2865e44496d2924accd4d44d53d)))))
(br 143
(k 8 26 0x2cc998ad0292699412564f41e4698918a68f25696d27a495291126c89093a61c129364cb1622d463a7e2a4688c151428e90ac64cc6f8e529429212934ca693312929aa4895564b0a4248c9a8e70a132428a6caaa26ab18598a114548c468971ce26669a4a0d956449545504252aca722469e85754126a4fc9b8891ce48c698e52661424a9632960b7325251824f49cada6682740a619cc126e29c9b27e314a18a38772ce2c45399a69a7605589fa826c8a59be61d4513958c608b50304b093f4a4d928a5345a85845dc3653f2ac4b8ba996948df1c64cd371ce324a093d2c6ac82ccd926e37cb193d24639c4b8c9272668e52765c82660ad284668791222c4d34842cca2a7219aa09b6182344628cb2a64ecab1062d44b8c92462e4b69632bc1422449993913722426e14626c4f8ee90939304539a648cc3)
(br 144
(br 87
(k 8 33 0x264244c314250c329672b62b44a8d10534db2860d2ad89b956508e314e0fa4d8b518e32c50d610a15246884f94714637ca58d11acb38b31652ba3445909f28eb186703e9824888312a286568c953c53d3d029d3958cb0853ab631c535832ce4dc182b18ea27abb9292860a39b629d4d27aa789912a6684fc1358b5840d351d612eece860ae653c23d370791614f41e5390f632cb59752baa48d10ab0fa344538d60d169c9c87b1965acbaaf20c123c9e8591a61f4ce8cb1663296709b98234cbb93550c2646c8a91a2244ad04dca6982b993f106584689422553b18a51523)
(br 97
(k 5 11 0x2c626e99a4655c0ce58c51d4f0910512843694e4dd2309b10e2465189f3043d9a60f65f8df)
(br 153
(k 7 28 0xa799256ca494127a36cb99691ce4dc699630a79392ea5ac678972de57c9b33a614c58e718e2b418e4d8a11ceb09730ad59c5255b18a3449b93d48c29e51c9b2ce56c53d5f2e65a4738d32864dd591224ac3241b6a7aa262c495810c94ec7394104ad9f29a26c718b312b71c4adbd56433d8b2a24ec8b12b1546093f0b125269825d611ce31c9c85849c8e7574b495b18e59cb5965525230ae94748d6309bac650cb394f4f4cd)
(br 102
(k 8 22 0x33cbf065a56a59422569e822cb187d2caa495150473810ea393b16e5986d2ee56c56d434dc6d8e3051c9d2844d86b13b2c4534a734c16351c648bf18225d4904c8fa9e89d9a65144a8b389493726a32c57494ace508d31ce29c28c9491e29e4bac212a142b0a960a1584a494127ac48598c14e459d6b13b50c6f82c64192b4f4c748c1462c4d314e14f2c49da4627a4dc949662dd3f050a5612b2fc9f05b89f2ccc91b613e3f85f94616e638e70b34dc4b8d327e51d25)
(br 157
(k 8 23 0xb31424ac123634bab2a57c192569c15fc5fc552821235148d5240c9a46638ab16e5682a90615a2dca0a569e8b0ab227a4a825d8530616611e6095664c58d4d0c11ec52cd31261634f541494739362460594a696151d2314e25c9b0c153c4893f2ae50c2d2488791562844198a698df36c11e36c4b86d8ae166ad9930c134c36cc98c61822ccab12639cb48508db48c9b1231be4887b4dc6782cc166b0b263264b89e9824946d85a91e2b69c96b2fe37c9b14b5343052b2d233c9f89121c29258c6785689520cab05b95a508568b199e156639a619e10631d4b5fc11a18e2a8b70b34dcad5c45a85589285595a1f4c72ae11e2d5370af9421f45a855a6e5ba5616a13d34c31ccf57ca5a8e39c6d93f0638c993627a598a102b4a398e39c67aeaa4833d675342cca38e70cf2b57f364b09430ab4fd231be1ce488e5294718cb)
(k 6 16 0x2ac2ac2dd4b1a633cc397d4ac284b514f57c5fa8a5289127e28e2baa494d2d65bca795b1454acaf8295454f4a196748c0bb9b252459523152a28cf132528912524d537))))))
(k 8 20 0x5084d4cd504488ad1365245293b18306394a12e509670e26c42fc738810e7324678a50a531d3b34213b2664d8a15841365f8a1304a8a922923245542c6419664ac3c8bf31c3253718327c7399a0cb334569220c729431c598bf049ac6514729369d8166b198317e5556716733c739373342c452866b0633ccb052a8a5542ceaa99a51a829282ce1ecbf95b2564d95f27e51d3b4e42725843a8cf5146693b29e524a097213d2945dcaf93f28e4dcb92c23042e4a133a1365985c937334b385449509b2443e8c114233c1364aca127233c298931565acbf161282192508bf256244cd0289365444887d14233c5f95a0bf1a4dd8e708d33c6ecab1554e4b906796626c488ab18234c6f8568cd31ca54ed29))))))))))))))))))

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

theorem result : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H2_R1.H2 := by
  intro c p hlo hhi w0 w1 hr hb hs h3 h16
  have h1 : 107 ≤ p := hlo
  have h2 : p ≤ 107 := hhi
  have hc : p = 106 + 1 := by omega
  subst hc
  exact one_case (by decide) closed106 (fact_or (redAt hr) (redAt w1)) (fact_or (blueAt hb) (blueAt w0)) hs h3 h16

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H2_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H2_R1.H2 :=
  OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H2_R1_H2.result
