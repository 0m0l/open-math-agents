import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Branching certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R2.H4.R1.H2.R1.H2`: the innermost unequal reflection pair
is p = 104, the pairs inside p are folded, and 2 more cell(s) are fixed.

The lane-parallel unit propagation checker on `Nat` bitmasks (`step`, `advance`, `splitLanes`,
`reject3`) and its soundness proof are adapted from the merged `Green14.W_3_15` certificates by
Michael Siebert, from 218 cells and 15 blue terms to 238 cells and 16 blue terms.
The reflection step (`foldM`) reverses every lane.
-/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H2_R1_H2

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
(k 8 20 0xa09210c0a4208b18ca4879214a984089099268808b18c688791372ea3aa8290b2a0a1594b8af2282c2813645a423288d8d124e4dc9793f2f2aa8a098a1f4116988a71622842346292f5042dd552e25655d4f44fc5ac938a928226d21095136314b993d57468a8a23e2ba155485410855245751b27e9e9274440695742e57d0fa5c53d19a564b594129a9c82656514e16e2b24c49914e59c29ca9ab62223e8bdb0ea18539795542fca1a821530548ca2555d0a9ae65b42dcbf0debcaca5053704d8a7276ae8c7a4204350cbf5bc5cc5cc25c9b09b2765b4468a91dc2a43e96d2fd5d0ad93650d4114e49d1f1530909112140dea993a2c5410fa4fd3d15d3451d)
(br 104
(k 8 17 0x5188f84e425531324a3051a3e52a3a23aaa851ad602089ba62518c30ea685434d4628648be91f1b69ca7a23e09889cb5e5194e19c9b9650ee5554321411d28d4313947d5711d27228617d1f1b623a4a53d1395ac26c17d1f14eab98209aa8648c9d95f2aa9895b05ecae95b4c4a89555d4c893d4dcbb9570c39214d426d7726e8fa3608704c9869ba6205c906988be4e4909290ee136ad82921469ba6a9897e97863c2645949a8bab38bf16b18616559c5ca86286648519372fd2f0ee18a53a6255d15)
(br 143
(br 101
(k 8 17 0x4e4b529294a7a61c45427e58d292962ae8d9434f55d2d625213627a9498aa0852529023529292ba8ba962504c198a07155ca1a7a2e5351391652566248d8b292a9a8af9234f4c19154c44d44f4ae91b28ab197e2da5e4a48bf27a908a39290ca2c68d8b197e4dcb5a7605fa6abb83ea9219450c4d85faf25c8a10ca92a5e449c53a925044d4b94ac2fca4ada17e4d4b6a8a26a0b515c9713b51c51ca18a92c4cd8a389192e4f85493516250ca707d0e2a0a7a888255433125442a488aba14e51d3d2820952fc42850c208931529f96a28e51858ca18a94fc7d13f6a42729eb2e0935749b2826156d071192071264954d417eab9354c51d)
(k 8 21 0x2924ad2323a13f47460d211b62c426c8e9461326684d8fa29c29d3512a214514c527a9c8b91351b65245c8c527a4c48a8ae84a838a724ca3a5f83149fa724f44e51d55c2fc9e816253a6a51828c9e93b2fc7b1323345ca360aeaee50cdfa6a4548e85dc4fd1d55466af211d4d56d13b28e2745884a96a5045398303894e505430872a42549b4f40e64f8b88539432d6b98831ec50d410aa90626ab69325c85189fa3a23a9e8b113e50a2210648c49943136474c1))
(br 98
(k 8 25 0x9389d06194d2ee655752ce60c23655c3b8a74a4b8894830d6d29cae99528259c93abe60d3d09ea529d8ab8ab98649cb382aeb1a4653a2a0c9454e74ac50493ad61454a4b99672b65253911527655c26ce750c27a13a2a429ca32ba60cb39860c34a4b14acc39412d6246575150b1a52aa89ea862542e5214d4095a6a18c34893274508a9146618909161720f22a4c32d2504b5a2a28230d294bc252684c79865044a4c914e2529aa6e65818618655ca74a42e861af650d2b27214d12b4d44a53d2366596b0b38e7534b2a7205188b30c4289532c9c96550d23015ca92829589d15e0ae518252504cb4ac9c96b10a46c9b26e2fd2f4c48b8b7)
(br 101
(br 155
(k 4 7 0x12f0675295753d058d3d4bd792822ce55535)
(br 149
(br 138
(k 7 16 0xbb8952861643883d8c32844f5670bbaba0fe6197217130c5c89549c654a74449882a57955c49ce713d11129ca485caae07f30d430954d523098967654aa825c254772649e8b907f30cbbaf22520fa0fa5ca7a2ae1f4aa9775e4508b19514c55d0c939d2f)
(k 8 19 0x9395102d55f0fa5545dd411412a4b6a5250c2cea193948c55d9515d39c07d1dc5392a2aaa18a92821922e4508a92860fa4a85094e3a8a18bb8b10e25496a888948ae94e39d2103ea520a7444ab8aa14321575059c53a2255ca1aaa328750a92624a4b51294842c4e724e61a7a25227a90a8a2aa25e57465491ace31ea08c094e49c73a6212a59c504a59271515745a8a75551105caaa15122d3132e29d830c69574bc738739862860976a4b384b9923e8a7444a4a7a1550aa8e2aea7a014d5f3122555768cc7a6294a6a07d07929c14e4aace2d45d4a6a622629c93b0254a7262af8afa724bd2917513625e9883e952544a1aae1462aeafaee272739274f427e58d3d2522ce8892f48579))
(k 7 15 0xae859523524b98a0a4e07d4fd1d07d4544557913d48457c165351354749d97322a2e693aaa146ad813a5198626c3084d86112aae9270c34749f84843b86a4c86193917626c7d16aa184f49f1322d48e83243ca6a544575432b64eca4946454286518b18aeaa24d461ace1dc4ca5e26a4bca1a7e28629c9aa4216a52c4c92149d31)))
(k 8 22 0x4c40d454cb9a6a4545297e2620a329c28d1d0be45d3910a1dc4c9111554bc9bace17e2c89790650c524ad93d068ca092923a518b756c9191b286988a1927242454539352649b88a8992fc2a298a2e4d84c453ab60b2a195514320c9b84597e4a84d5390ca14c9787714326c5f87b1430b114e2b69c8bf2a24a4609364d49910a4448d9371f44c49189b9312643e91b13720c26d4314e444b90a894e2e44d92f2aa17b2a28a92928a55460935264a18bf27244451a5616b4bc2464d8a31862d4a9a862863b84694e1ec2652b09e95922e959291366093708b2e48891b16e2fca1))))))
(br 102
(br 109
(k 4 9 0x35c8c8c928e4a497a4a2dc10a5c86b96e28d41)
(br 79
(k 7 14 0x1828c83d8c1060ade1724c9792528c91b1469585385c93d25e20d19146b385c9a712111146429c5c8994d56b13528cab91b47c1ecad847cb9464b192f18246c4293626a058c830835ac554d51f25214624a888832324c52725e0a311c9384c98620c464554ac106305252d64bc47ca30f631820d6326cbf02849297e9f95b11a1fce9)
(br 74
(br 116
(k 3 3 0x13a0ee5b8b9)
(br 98
(k 7 16 0x2dc16e8c890852854c932dc50a2e929c248c98814245cc11221dc4086908121429c9b96e2fd2523e485290609232fa958b74f445c4dc609264ac268712ca12b294b29492862fc5384d8b91265b87109a928594b74ec24d1f0608a724c5292f28c5244bc8121535)
(k 8 24 0x1250fa0b28b93705921460854d1726e4d51927a56c9493620c1ed2b0bb2848f84d92523e30424ca10bb4648e92926a4c83d8b72ac518444b729426223a10a274a4aca5b8bb0633049495b23e4d92b27a28c529921652849493d23a4d48f96a2562562568ca22232ac850c4c88d4655b12b32449448c991828f84d4994dcb908891d13507924c8b96e7087514a23416a8c9561c28f8baa720864c91b14615323a524ac93d28e4445291f26a499433049192929c07b2420c9494a48319214c454d2f214514695945096f12551ce127a1469481329aa4a564a38c10515294d4938c128651c22aca4eccda3e062d2f2d64ec8da32364a39294d43499b242594b98949792b650c9ea561460b29069a8b39462b89aa561a4a199b47d1105b8ee2142648fa621828c84cade0b0a864ed1f4441d53d131484348a1474bf)))
(br 139
(k 8 20 0x3152513216ead87312e2ac1c4648910933146086294a6b862a561823e84996a16e5d8ee0971dc8909298a9b86282ec9b14a1f45a88915628d250928b7132444398a326d5b15318a9b89589ca4a0a35bc26c895246c8224b72f649d6505b926629ae408126708c14943853108a0c124cc50b235ca70e10b51762c4558a31ae408519360a714a2349310228cc50812569394209592626c5386bab63647728e4dc35c5b8d924e26c24cc526e51d252e415b2dc2de319820a726e5c8bb0469371325c9821725b850af21c253452867314930b91cc6c844853982948ee28d19)
(k 8 20 0xb907d2fd111ae03b93a5b8bf0bf0a72dd1923e0712fc994949784945f846cbf47c27e9298a24a3149f9290c5184bc95d35c14a444294b7494e92045c8a70628e91323244c49f89912535cb708d8e92fc3794228c588c32045c8a70e918a1322944887b16e54c628e90e928c619192fc28c528b135c5388897233b0e0b7204214c509b3a42dca192f23a30c9a8c51c25f8a717216e24a284629026bac617e0bb444e90b23241d25f9461252fc449352aa524328592dc26cab1622225081c4810a1262379ae17e618a71721126291927521)))))
(br 98
(br 104
(k 6 14 0x25211abe8c927248d3d13d1d21d2ae85953d4fc1d2b395d3249b91729298893923484aa8a50af1922349c851957046946a190a2fa1529e84f4af4649c92908cafa52898ada10a469821462bd2f4d44bd15)
(br 84
(br 116
(k 4 11 0xa4a9a0928fa9f86d13a614a995d50458919)
(br 101
(k 8 21 0x13550c14c49ac60971369a8e6408a30535352a22bc9f818d2b1354f49fac6928a6a323a86913113f2d41340ee49a7e306b58a34941cc7d32435c8c962232232408b109749493986978d589e83e90232436864a9a27525242454588d727647d4106b0d20bba4a9e895a9a3782b90214e3244f425c5d1bc40b4613614e51b260f21983788114c18c731190814942c495946b98408a727448464826d2f4f44f44ac9e91f2fa35caeac63484a9210f24e84942383785aa963b8d71a49a9210690d749481174930b5a3e1464fd2501bc5888b146b19372ae57c6325e66c9da560cc324530e6162b98fa24a1629e8348fa1440faa5892a5e4f43c9020d24e92130d2906b0a28a2a5e504ab8ee15c4b99228c0eab186f2ca30c58c97902192b68b94d44fc4bd974ac47c24aab8c623e3c8205251253256b4c41a42965394712e9293506b2048fa5229a58851d1f06916a0ba4599230ca0892a528a864a4235d23)
(k 8 17 0x16a1724f44889089aa5e135256a6a464f45948b84b274811171a43e84d95322e0a65389e9234ac97821d471865f81753d0c325e258a6a962365f8911811b4814a44bc3e86913548c4bca1897a922629a897a9625659d231654854d129157236594730c624c2fd2b23ebe84ad4b252b6815c5b5534a424c959434bcb2810a6a0fa48a7a26e29695a2e64a4a2c44ac35d3510a47c2685293d13d2a69a8d726e27a9592146c17728e92a92534a093527aa8845a7613d16322c538459674ac8da4a4846ba4616712612646d2b0c9215252762846ba2e10a24a35d4923258c5093b50c1369293511912526c498a128e49c43916116284bf13d46c6ba5e25e30ca08a714d46c6b8f251850c3aa6a0935944bc5f849896409732a650c51897a461022889a8b392b48c518bf1d525117097a6e48c1dc57a5627428cbf494a50af2c46b852929165091aca94892aee9e8b147cc1)))
(br 139
(br 96
(k 8 16 0x5948d2726b815e5c92a66451851a72172b9834aca9294904dd3523424ce146428a8c8d717428a8c88ca6a26e28d2503ca621a42c86d26a49424cb92566b85287926a4649489aa962c44e94ea689a89b8a71354ad4d051a5e928b892a2747d044851a6a52429a8c96245858939232494590499463692906b96e55d4b09493a4ab3a13a4bc5580ee20d2b1369792648c1065284993a51828d2b0ba1dc7d07713635c630d7252a584ac5d0ab13c811191295344c4d71e427414e3e95349495079146136464951254c4465352357d)
(k 8 15 0x26a2f212aa4a5e2ee9c84694d4c44dc9794d464a31021dc1062e619295aa6272709652544689aa9a0c61865a89307720c2a6579362842e4448c94dc55a5e2c229c274a6936908a483891a25416a11a4a92f09b2452b4a45351912b12626e4acaf22435c48c9b2ae09b2561346915ea499214a0d635c489263685344e8c94ac18c9b08b1b41c43a94e42823529097a522522355d15630cb69161d4a128d25093252464a68adaa64c4534a322a097ab64dc908aeaaea98368468772a69084dc8d2544dd2f58c2524a8c914a51a4a48c04a87724ca9a9604aab64d94b09d29c25451a6ebaa4a2c449498a9ab982bc9797328225e4956524c574a68a318c5252335cb7))
(br 144
(br 69
(k 8 23 0x15d16511230642897ade928978af4ac4ac4287719c63c4096b1c42951928a12670892a2a10aa385782e52f215352761c28d91f12f2369482244ea4a4d48c88d0c08ee234454851ae0d728ca4aca1ae49a5e4a44645f9612624dd3b2dc58d3d1ce48c39c2d6256a08a763429ce12524682c48d30c0c6468385432c42985b8a724c0be588af2761c218d4312e14c508ba1362c47312f0e72c4468b920c2c4c314528d5d03195e08d50c3196b26c508b114e2b65bce114625694858986a6824ac18b1972208b18ba0d72322349d96e25e2e8e150c5088318629c5193a2525353d04f5a71ce9593148ccb)
(k 8 20 0x8a29c6b96e16ea08c309d08ca9a5742688d4bc504958ce13ac79811654d4284578831864ac5d1491c48d85b9c247d2508c9222dc5049282098612f4945d274368928af2464d8930910da4f44f492919274214e729c30c229421ce58c29d230af50c3f82d92e274398358890ce618c91061862e8928a726c5b8a123446448848a7a589962860ae8d8a994e0da9289492332c494450b28814952f16209a95e2852504d92224a4e8928b29292bc5d2465b8b10cb29c2dc928a71c55d0a70e14948d0a74f4950a526a0a512f4d4539454955d2da4ec9493d0de48ca3))
(br 149
(br 69
(br 96
(k 6 14 0x1bc4996a39c9187094e2c45293504ea6a294a485294629a918919724e4a98bb9371ae94863cd750d4123209eae694849b4e252284a1b022242865ccc191a2044a9961295cd2329238424c528a1112102659234bd25)
(k 8 22 0x4a4d705255d35d392f230c4e5410aea929789c91f2c230c4292f4d45054d12f4c4a293b0a748c8a94614935c8a87710e69c9d91f24625cb392750c5751915305aa924e418654caf2920e22ea521265094617e448e104696728d230a36ec4a45196726a3849387e252d38508af50c26a5a8c90509ae519a71c248d2f0691a72145252f1c2338498e118f2bc2a66b93d5251b49435c2544dc1f42689e174b50f25cc9313614d24ca112f18c57ca092f26a5783b9062e6538198a70349ae318930de5184b98622a2f2649314ec2e41e53524a2cea08b38b932523064a5e1e4e709e8a739ca09232c42845184a8a324c4b812a49aea4f4a70a320c0c64694125e6ccaf0a72c41461a458b2e918c34a4cb))
(k 8 16 0xe22d44e4a72325182d4d74bc3844982b9020a54bc4e9460c9146a48660a52bc4503e89d4a41ae4986f192518a51c23486b96d0d75dc70a3614a2d4578c9235251621ae045204112464af1722848d1231d44644e491a5252a4a25e708a296260858d7d26a2e44e89319235a0ab92694aee19208d926948ee2929aa5e11b4a446494a5e5780ce25c9b91a9498f05d1821bd352320d2649465a826e4999b28660cb517248c4a46b89492e9789b07d1221a464946252091a5246b5a2ee65494a5e2ee246978ab9ae59d7d031a5248d8f1232cec195e9285e4b52c416a4992510250c5883787726a2c52329ccb))
(br 146
(k 8 16 0x1229189e8ba16d4a409b2dd23146214c92324e875123294368e1040a7a574294770af2465b85189a2464a48512924c0935cd291291c25789eaca2e4b0ada49d5313716e60ca19232a62523384a5373044a4b88249021374a4659122fa4f56958c4385b92323e2e4c90a71c41f45795328624c6b8a705147c389464684dc55cb691a082b9828ccb07764c454a45cd531933845b45182bd2932c428e131a23232454d6d057384465811512e4b09496b42da658b5a3e54c7098317e59d93034384608a32323aaee0e2172278529221961964886589e648b28cb464274b793d52427eb28575653244dd19044ad2a88a89722dea494713f2d24653d55d2f)
(k 7 14 0x8b5753714e2d4d709a044a6e6b8b51374f45389e962594cb2762723047712f0b507722c4996e29c50cb598202bae628c468b14a42d48aa5e65870a7216ab0a32236428b0864915234588448c111b2c4236ae8c15dc2c56b0b14e42944f4c127209d5d4cb595291733851f)))))))
(br 138
(br 104
(k 5 13 0x9a89d93a2ba5289e8988bb10619c50a8617c3584e91929c10a275312fca30a125e5249e8a558450d57)
(br 112
(k 1 0 0x0)
(br 139
(k 4 9 0x24e5a9351522e45b86485b9729789793215132525)
(br 109
(k 4 7 0x5fa5e4c88fa4a28c6b8b1)
(br 144
(k 8 23 0x1430c947ce902954d13223e648a28c9254e926c9b92b04445286d2c664a3e4745897e0af2765c8a5464095923264889722b2bc93d0b708d4bd251424a453850d2b28e47c47d872c49529a4742dc578a7142234e905baba464739791110c922c1928894d4bc49d651ce9286493e4d4045a9a749721743c8a31762bc8d08d1849491d0749724c828692972a0846942232256464a3916172a096212f127444b92624d41ce58a32618a7274cb020972264538a10cb2fc264494a1a2224a4685291629c574528a7474e903a43a48b57450c97a4a2223a4b2ad66583a5770bf5951f0af29c950a50cb4bd1908f99658952032c9d2e48b2824c4d7)
(br 116
(k 3 5 0x494a507b1f45894d)
(br 149
(k 8 21 0x4949791914e28c2462ae8c8b39ce2849396229cbc81749d17e9299605892f13e888c91264d4cb10a2348f9232e423e50c8b09312327a284989192764d45f91639c2fc0faa68a12524dc988b11ce4589ea6a0e26484b95e979960994bc928c92e423e4590217e4f84f47d08b2e4938549865e449c549422044f82fd7108b32d1f09124e50c5c871495112d40bb84192e39d110e72c448d575745399628c2ba889232524d42ba88a3e24e48ca3111292b08b917e5a85891150c0993242d43025ca6a0e212e5c85a952888a8a5226e588988b3a8664aba65a5e0c95448885dd112e4544a917e25228688ada29493a4a2f20b957458a5e29c73840a4a8c92a0a188d2d45f92a24e508bb14a07f444b91112c416a888c96541a4588b929cd7)
(k 7 20 0x12a035a3a4a88d1321929887913a292589961924c49795d35c27a6584f81f4918bb9164a94116a658ab47c5b9721432540b11372e52f14e4a91f32d19028c172ae91d2822942149d50c4ca3e4c49492f24a30cb197e045992a194109d4ec14e889414f48c93729a12a2868c9370fa12717757450d410b155d1f11f4dc61a7a32535097a329882d4274953245142754b1452fc48d3d15e88a4a658d72a41374bc92a3250d53))))))))
(br 142
(br 107
(k 6 19 0x65c5f8971764a4b493910a2342dc6094a1431dc2748b324304954942853727a26e4f4af8b72865a8b10b148432531)
(br 90
(br 104
(k 5 12 0x2545f88b90629c0b295ea193b2ce8c8254a314e27a91a3e28629d310834dc59450d1f26a4ecbf30429d1b)
(br 139
(k 4 10 0x4dc4e4a70b752c18650ac220c285192b22c451889)
(br 169
(k 5 12 0x15113505fa6a2a4b686cafe56cb989fa6e5b89a98228d19)
(br 154
(k 8 19 0x4448c84f8c32865945888911913a4c98902e92a264771590a327c2312f08c829916928a70e6888a323654815258d2547c1dd1926e1f84f4588956a4dc9892724288f9b25f858460cbd92a4ed3102a2b19924ed612ae13706355c88b0e48c4b9525d53d15d192505431313649c84c812f585631949b88d0ea3649884981b5631d4b387d11a4dc4dd2f224332544b0ac69e9524e41f4594893244e89b82642a48885ea893727a0aa6084dca92244889b8bacc9390234552246a4c88a32c647c448a5a22a89310bb1832362c6b38c6b09920ee2863d93a4aa4a1831753225658f2aa4bd4318f2a49e8275432da4c4ac92f2ee9f82bc22b1e3049f9773764c4548929312754b0a94dc0bd93f2555d0b126ec7a862a44999547c4f53b464cb)
(k 8 21 0x5b911132029d112b62953f16e28d192a49b89282768887b1325f95230451a3e16e50c8887b25e08fa7e888991192dcae91b2a4518a892a4589882dcbf162ae92f11904497e5b9274944653d05097e5649e8b125e1f57102784f53724c214a18c317e1b85d83d83713724d251544944994e05d24c0ee49a322ec494bf1862dc731190de2322345f85929c1f0a728e8fa7e17e16e3163b897a329f95d2c216e588a31435645dc8ca7a27e8f92726e4584f4429770c58ee2e65b8bc92a8c91f4fc63d375c410a9ea3654836850d3f2b24449389713d126444b094b2a28f92f2c646cae952bd8a8814e1dca58bb1920ee499372a4468a892a9fa4a1c493ace6584fc445192fc20c9504fd1114646cbf2a49f)))))
(br 78
(br 104
(k 6 10 0x14629d431432ae2ba518af1928f88f83e967132a18c94dc2c260a620bf56426c5f82ea3e264bb0bf294e90a115e4ed1b)
(k 8 23 0x28628422c5396e2643251f25e11b24a1b25b8a52623246097e23e9b8494bf23653a7e26c1529785b89f1325f8928b713124e5049788f9431112243e84289f6143683a942928aca7a5f9b21412a4c107502fc450ee1f4a932448ca7254708548aea32588a332c1524d8772ce20c9b93d23e464518c113230ca08a724a0550632868fa4a5749d82651f364a08c30c32c4bf08913103710a27c8f8a197617e3e8af0bb28d253244c84aa32045a32ae96230c7084fca728212608b0a62dc950fa64a4a4646185d0aea32588979c25482244c551053b0650d1f1434649e97e564978b1364cb4d41b24944d4c11468caa612a2c44d8ad99229c6c96127a2845fa420990bf05b8ba21c32c9b8ee928950de26c56d414fc48c7d16529c4fd532a40de16c8896e4844f8a722c0774948f9952f25745945d0fa54c459525081110fa2dca94fcbf13220c5394a26e609d216e2ea988830b74644c8a324a29d17))
(k 8 21 0x18224a15629cd12544d83449532403ba4a7489b26e30ca08a74fc2a42a4594e94945394147c2fd19050cbf28229d3f54c3043048c828cc92546197e36535137094a32504b093727226cc12aa232518919390c12862ac5f93228659ca347c2b25744d0bf2ba948a91127491b344a508c9310f24c8a917614623e6883451f2549b85197e1a24dc254bf14624c61a321a254868aa6608e11b22325880b723e929522544189f4fc458a7167304589d23a8125304950ea9a9960bf09baca26ce91865288b12a32c18632c5f93e2a4588954d485028c47c9b294d11961254fc529922a4538e11b227e7495d2a62c48d0594e929521064a4a4bc236ad94a4dd17))))
(br 90
(br 104
(k 5 12 0x47c29c29d431434c41dd371372fd1b0a72869c8234834bc1574f4b693714e5788516d2944689d30535)
(br 146
(br 109
(k 1 0 0x0)
(br 107
(k 7 16 0x1b24e46350c0c64588d49c1b293943252388c5a925442e427a1962a8d909d1b238916959510b1996324578c11b21960ab9029ea9207d5dcc9272364630b9192979270a9a52364710492521648d255350978c9254b294111a4fcb713516e2825444bcc1a6a3b85bada142b28b291a106938a31494ad17)
(br 101
(br 84
(k 8 19 0x13d2dc29a8894e4dc27a09e49c58d3d4bc9316e29c13c9e9460931743e8a34442568884c4c34d49492e25e4286227e27aa681eca70c325c4d4b758c58c58c9595b24ca18959370ae5d87318625d2f09ea7e30c978c793d12a31297ac69482454d1514d4b197e2a80934d4c696d16e28c1958ca88508b185ba7e5cc6b13d2ce2e8a35340aa24cb712e28cc948c0ea2642e8b187a5f92311a2ee06b4d56311a29aa0835a520ea50cbf12b5e42fc2f1650914d49512b4dc18c5dd3f05d4a4c94f429c0cd4724e5181129a9792b64a47d26e31a468a6aa20b90fa9a9771429e8a18a1a9aa48a4a4e51459c29acb92e0c958d374ac2a29e94d4fc27ab184d56330e2482ca9228cb08b727eaea5e45851c5b5294f422d3f2562fd1b)
(k 8 24 0x16e4f42fd350b293909ea3e1f4aa9314a53518b1a49503b89192e26a3d9432542e9273244d54d28239c29c09717e5349e96712715d77154a09194d41c84a96e888888472ce0e5490b704ab160c92544c89305db164e91911a3b94d4d4ad93709a82a88d324cc9792924aace97815e9a87316326e60ca18f624c24c9191a131274bc8932522349ba5e1a47392a2846305d02745b992364469390a89921bca1a4611a94899254278468ba5042dcbf1869a89ea920e450c9ba3249c222a384e96e24c57894a6e49c738a118c8b11908d5b49894604bc552522e48b2da11cc08a34d44a48d1371814bc51a3219d2ce9a94313531e8c89789a92f32494a462aa59c11c9714e888e725439ca593d49d2b))
(br 95
(k 8 19 0x25e5144e9810a927a2868f89d0c327d3f14949d1111909e91f50d812fa2745dd7326e5349396d2c64c5352a62225bc4bd79157604534a1ae22ee9384ea6a514b69534ac0c3146244a12aa14652a3229628c8f8852365486197360451d631634c418c8c92b5b428cb706b55758c8d94713f17351cbaad61529b94b2564c4619534d52903e9524a54107701c84d186b6a6a17418d2b1352a45f430c535814444fd6d0a9634a892b14746c608fa26a222a18c32a627c9591b574e1)
(k 7 21 0x88818d1712f07b4ac54a2246c4c89792b5344ad670e10e15745b927232c689594b56ca19370d09c24a48c9235b44e94228649ca69414f44f4a888d2242343b8a92ae50c3684ac469c24a89d11128614c8727a11a8c91b16e53819c9f15209f4ac9394308b1f454a5e1c21c2468a926a4a89a8af4dc2a44a93713e2e89d0ee1825389789a8a589d12a958a744449c97a9a11670a321374653d2e40a7384a1a7e2344e95d2924f4918b947c544a3)))))
(br 154
(br 107
(k 6 14 0x32d37292236578772222221412e4a994914918c989161925244f47d2722e5954ac21488a2e09d254889b20fa5255104449eb2a2252b26e948db)
(br 101
(k 8 18 0x1570b1524952722a51f2d630c2c43053d55411c2e418c518a72a422d491f459c4e81f4ce91b5dc53a7a12e1291f57714eae92a09d2ba60c9502b8a325ca3858c952ce588a71632bab28a4a829e81263d92a2fca19728fa220a898331e4ec7708e69c518978a8aba25e6194125c574950ce29c93a562bab2a6231e25e5ac52d730994ad55097256274c38b714e88825e4fca913a2ba95aaa2359d1810aeb029795929a4ec5bd4550c50c9b8c32561d425626ea1a5e4fc4a4c32a4c4a622d657ca18d199355c5893747d19055c46a56174545891860aa47c8116725e4a48f9161ac55c9513d095585654c461cb38b752523)
(k 7 20 0x4f452c254174a1a7a8c9411434bd1108fa224c8618994c46d97223e4286d8a723e09e89d464889724ac95286608b71462221f49886645dc4f972274a4a22292318832c62824f44f94607d445391112644f4c11c21a3083255110a346c555394a428d3147c4c54d11f1534bc1dc9f03d8ee46c51a9226e9d82e4a902e5431ec5b8990e24a81c55d28ca68b392b30c30c9d04f4a48831c420b46254538771724fa2236c1c4d9464bf)))
(k 7 25 0x4c45b8a32da8b84dc9796ea491b2866b9551722fc9e8cb2221411424c4524d92b611b08d236a18649824a8469161b2ca9414f4524565312b63886093909e94665a4e6b84aaa2068d3d2724a96115d524618a728253435aa493d22caaa861ae93a222222ba5f56f2925b4aa94d28a1232353d2a24c4b9051af2654a084f51122cbf1c29589893e1112462f2a1a568f84aa5236c54919))))
(br 146
(br 82
(k 8 19 0x4ea3211a6491b16e1424848b0b735c4089793e1ae4288c97e1ae5189082fcc94d51f02848f91655cb90851b4db14d12f26c9a8db23e2545248887d14347c318c32fc518d72a42825c8a311f2fc4657d0369655b49192f12a284db0db23250c1b44f943222524408a92fc53830c9f0db48c5f972a68a69ae17e47c6b93a13935c55c6b8a113a48cb915e47cb291a6086b85c9192dcd908b11f1230732145ba7e5245783e845444a90b915e4a9291927488b8b1831aba4855311715315d6d15362430446c7d27c1821525f8faa082ec65142305650951432dd2f06083997e4f836a4224226890acaa68608b9234e1)
(k 8 25 0x27d3d1d41d4d70fa1ae2920a752494a6a23e4f9392329e92a0d24689189f1192222249492a4e8464a30a135c4d85393a4dd1712936c5949c97e0b70e649ca993f27450c1ce5782a8fa07f35c0aa6ba7a5448f93a9a869073a6a2ac8884749c14c4292311132c9b09d4642469796e4a88893d27c50c254cb0e21d427cc110a504a68da09d35c16e6bab651c26d510fa22c4f91945c174db039c954d445845865855a6a2dc3492a1b8609761b615e9a89b14e47c8c8cb4fc32d4108b45c3692113a27c8d15b12a27c992e425c13f254cb2a612654d2b0a89961ec772ec4583e9512bc0ba8b9462562ed430cb30422c45c9d13f2545b86081165ca5e1f4518c112f2ac215532544bd174d4d704d4850a3444b292a5f82e816eb786e2ca9f93a9084f49f47c2e4db324284284b70228a10b7065a864597216e2885b94e6b8691023248f919274888c313e2ac4c9b23a4708a9))
(br 82
(k 8 26 0x2220a8a562a46ca224e46d26e47c4452113246c5b8e923208cace50c9b87d544408465171ae2048d937272ad9471b62a4908bf1d2a68a6aca28629c484d717e3a49d031143036a9a224588d92c25bc5fa5647c4ea223a44ad1929236c54b3a256a28518c114e46c5b8a6a725143694117e3a48fafa172286588519ae2dc74aba28a4e46d9212344ad291a225608d35ca098212a8f86b8e21ae428588d722412a608672864dc8f94e1824ad1906b89d3044287d2ba5c89494946c5f8d116e26535)
(br 78
(k 7 21 0x4ac4f88314e30c4aa2250c27c990cb09f8b248c9d93d2ce47c4c9162e48b82462c91655c8b8994ac48c4643f95b20c8f8851464f861a861964a96222e27c12a8b8458a7504545190419162552f4ac29ca112b47ca198226229cae8b12820c1142988b145c6c820c4aa4245ca98d90ee2425055b2e40ba4aa7a026865aba4fcb90ba324518c1038982539161161bc50ca72544d5174acd7152286688e9)
(br 74
(k 8 25 0x2c44c8b722c264b91d2364708a91a20d72728b8a71b22a4588c92523a44c97d1a24649091a2144e42c51b16e304948851d2674888991a25f48c8da12135c508a71c22645752915236447cb91d23449c9310994656d08894332423422ccb10a524b1182ba88889b13923ea192924e2a4a88d12324c42c57531a172b68e11f41325888c91a1926b8a71421362dc46972172256658a31f42fc5b8a71322845c8da25645d6d1d225645cc11c22a468a8a08b8d2224429622dc45cb926230555054cc116246c8894935c5b89f2422fc5481ae458648bf1725444699624653858a52959311b6484388a316e2a46caba1aec391f2323453d0b103c8fa1629e94e1828b86586ba2e6485646491932d5d08b2fc116658b718221435c8fad61b4b91c2364548a19a226535)
(k 8 25 0x2d65753509aa7a2ed2b23265829a5391660814e35d1107d204b145c24e13f175190a71963e9621dc409320ba1623e9420f613d2464f9960b12221dc608bb4ac7532432c45ca709f2846d0a18ba9082649f2424f4b903e9826884ad110da4840d95352b14d484b58608d91924c42dcb945cd713e0b7916959292621362e51713e3e8aa8b917e524a39832ca4c4959294d42c45ca3e26a4c4bc8bf26e09b35c6586c94e9585ca3e30d3d1d236c1829a9a242860810a408ad8772e49595d14d5b4d726a26458a2e1826592908b4848f85c8959168c8659b22466d8e11173244f8e91a2468a9)))))))))))
(br 139
(br 107
(br 146
(br 108
(k 5 10 0x4788b13f14f0ee9a96a26a2d48514654454cbb19214a0a6cb95b0de4d40f69fac213f1954124e48cb7)
(br 100
(k 7 15 0x6296f24e5444aca58578a593f26e56c6958c14634a5a1464ad115dc4dc4192d0913324ad634bc20c2a296841a2228d6327c23c518930a313a3b4c513e3045b88894b2bcc7b061da2224f97928e9185b4ab2922e45a8c118aa991d)
(br 92
(k 8 21 0x25a15612a20c3b982628398b8a46504b70e198f2d662c535a329653c1e9410cd5b424c3587360c58c8b2dca985b89324620c2c648cab1a324ca788b08b1ac41b2e16d1425047714cc559418d2bd412929a8418c691109d1165b8a491120d6313518d083274b2b064a830ada64ca9824d8314f14f104418274930ab106318ee29295ac62caa998ab78628b70d38488c1594772565b4931762229a858cb71822ecc9866048a9e4ac6316a60c8b1831cc4d4832a6ad8a48b18f6444b293e12b24c328b71530ab5944191612688851d652562569691127d27)
(k 7 15 0x244668493124d426c3f8b727419a5a8d226a334a512b0418b558c2743f92647855aa61649184889528c26c298932465b98a3b422228c4896a24e0ee2c9820ee2bc7f1516241949b17626a5454905aaa2248ed5a425662862892bc82dd6515d5241424aca31021c424c468771652ac8f08d2dcc50cd2fa51c5b95316a2bca51da146156668bb16e214314a51da96849ca88cd1a4284469414b4428428721c44a92b30539))))
(br 152
(k 8 17 0xa496a3346489a93909c92a274c51392ac4e54d09d29a6489c93e12f2d4811da2722accd0c529c4e4769352eca31632e4524c498309cac65cc918592b21364a935102468136a682299a3c8b5123224584b90450cc2e69c8f6b294123a16a12628563306978b5923324b708eac230629c5442123a5643a89d12d324950e7534584312b292a25aa689b13927e49d4714727c68c4a883136564ba9731534e55109b13e29a27d272722545905912b4e4594b70b512a2fe22aa23bb0a027c934e565046a72578951ce4085154d192275351631422d6b292b0af54c5e4e74bcc1)
(br 149
(k 8 15 0x31e5344b48f28e142b784dcc528c52457852476a96454a31ce978ae849a5a18f56cae8a35343d8ac94126ab7ae614d0a0ac293982a985854722a2980a356cc525e5bcc124e4546302b6a49375cc2845cc40a6eb794614ca38a08a492d16f4d5372b654d6308b11e2d86056329237a360890472d4a0853182b98b90de39d1104da229185f5b52923b49b866b1a24eb08a10b98a4a6e518a4a361b55ccc1173292c192d314314a588d25a5cc3157b0ed49c4daf248d39)
(br 155
(k 8 17 0x4fca88304ad926192142ad9462e641a9a16e9c8314ad95128c5954d10a5b55304f1262dc454af2de9781655248908f28429ae614e5ca3614212d584c10b72c20a8ade4b53928cc50608a65c82d4314c114a448578c15e43b5390c12e44b4b74bc14f2bd2d13a0634b4a116a11a5c8628b7172b28a7ae60c62824da9214621818cc114d1b58c8b054d4919a5e52f2da46c4294d1491625ec5b82d51b5b4a119205d16e2d4488930931369cac6534b984d89348c4195331415e9c979304811af0a32443d89685c862ab23244b53926ab082847b2344b49d1351623246523a608a882963d98219429d5b1392dd6123c2c6518609152bc545930e616328db70c124c16e4e844aba4756f04f2de5455b0af54d2f09b1822344e58d1da5b5231352da14626c6916d14662c28d712bc26c5190a146218968af10a2d5730a32845cc731650b690a1a54911a2852346c95)
(k 6 20 0x54458921192504cc8792d20ed19aa7a221da324c50ad8ed22251ca09591b232491a9ebc82f29794553ca393f18a4549192d5ac304ada9a2aab68ac9111b232444ac2052c715449a89b1833152f246215491722dc8d939)))))
(br 104
(k 8 18 0x52c3c89a88a89aa5e5348f53c4e44e48d92a4bc0531154bc5da6223a60b4664c9c95328ca5a6e14e23660c534aa828d1b2ce8e94e988df29629e9792156c236538d629e4bc564978bb4dc23d672ae20c315391be3b846c46d3729e0834bc19297a6e8a89ba5a474584a692f18a609394c49b0a52722d46289ca6a18a25a9ba5e8c806b4d46329e4fc9d9292621be9c8968c29be9792158c4c8c10e613b29e23aa59374e4d188eab62a22969c8c3a6a26c96896ab62acdf0c513525a5fd870b52ac2f5374bca300f29c89f304358ac9be399635cd1f)
(br 98
(br 138
(k 7 20 0x4895937c26e6f96251c564830df5d44dca0883584194a329655d1f14e53c9892b0589065e4488c89be0df3256712a2e4b086f9364ac37d370b54c4262584bd08322c4a92b28d2f2362dc4bc8f92129628cb08a729e4ad25)
(br 100
(k 7 22 0xa320c948932668f9792aa0584bd2baa296d1628fa7256ca48ed2424b411224c2c6578974e52f0ba292272978d2272a589789caee518146a4a5e9489799312f60d211331461460be91916589be5348d84d9352dc0df20c3ba5e18c918b094625e29847ca35cc58444a4225e08960c4986b56c56d2118b23ea592326c2d4954944bc5b4a325a5349291b53c11b2bc4790a10651a5617a46d31)
(br 149
(k 6 21 0x9502bd254a4b39822ba8c92d12d04d9829299a7081e557564464ab92919a1ec4b57f2c44b575048cb13056108fa7251834c518cd51492a5e28a5e897a6a3b44943d92d2b24bc768a346ca688f)
(br 156
(k 8 28 0x76846d7313618658d8532216e52d6d29a5e52d24237c51853c8b2da3b490ac223c2e21869794b19a254589771a628d2d17a5cd370a52423b428e969622f4a6a9222425e5745396d594574369621f43b8c70ea20413637d452f4468e12822ea94817c9785e9066f8710b123c698851820a797a504a5a8a5188d614594a08e117a4a5551470b12b259c259835b45f55d2ea129514ae885614a4965077252aa88929e4a814934cb125e608630da52c3b83c90228c4dcbd12a1061d4948bd37d2d0df2aa908cd1da4d51f05192d47c4097d1714dca78e11655141eccd1452344848fa6a535190a115619a5389515726e59c255530d22341a4a51535049482c99a4d8b389b0b73344784a8a147c3344f0ba92a2e86697515e35991153484538a622428a70935165254768cd52c485610668669827088f2a24dd190a094a5194f4943b531)
(k 8 24 0x5744a8a72925145c52d08525e2543b9c22babe88c860cdf47ca791b2fa4c55928225e9a84a9213344bca529a2f47683045251b2ce53cb587b4b49b8a329a4a45851f1be06311a47c952961ec3348f86b2b6498c30cd29c0ee4a8ea28cb094f4949093151c24c3c95528e4944a456ca0a5e52c26d250d651c8c95537c2aa6fa4225e112464949554949516129a5881da4a45893558d1f06f8328df58d1f2f44d8ac92a55422d252325188f20c08516e3b89b2529289284a96e20d4714b066a4a8d9551063889082552546cb285bab616e4b43da8eba9310934648f8928b7162bf8ed09a92a3344955516251d6b0692b647c4a8ed232ab89291923eb888dac216e4952f076a3e5188f1710a0a6e9289b91e51c09b1e52916213f48448d2912952492ae214aa38bd47c14947c9295948425519554df11953491)))))
(br 92
(br 138
(k 1 0 0x0)
(br 118
(k 1 0 0x0)
(br 94
(k 1 0 0x0)
(br 140
(k 8 23 0xa892a02eab24ac9c8b71712aa2dd5d254b10fa194a287509511e2ba2a299a5613e274b88912568f8a28fa13325497a7210652ca293b27227e4e5731864ad5514e8888894f28a26c53937594116589712345641b4b113713947ca792b2ca4aa5a25e0fe9596d2947088892b53425e888e1053d2f06b26c278a714d25e958a494d1044b46c92a8892129525052d6f2b629c8f94531a2c4959392668888d25a9a84cd2f0a589d23e88967272304b688d4d49b835a9a12aa284a9c229631a25e2744a94534a12ac7aba8888d1be5349ba4a2aa222b897f256515592d43324b4a889f09b272a795b099a6a5441a51149f32655d4547c47c23c4da6608f66c8f93327291976151272b985332660cb786305bab64984f8e748c2b64bd354cd710998ee29625c8f0a693e39c998b128439c6b15116291899a3e95a22234cd)
(br 152
(k 2 3 0x13a9a895)
(br 146
(k 7 20 0x444104e11925344e88d03844d9712225449394a968b50ad8d928e594b391f1755d14b16d085142529c23694d11a1f46b06b17347c4f14f0e152cb38991921512da8894a14b022a88891b2274b525408b13e1f45a87720c4682ec959065ac5b93518ca7b060a5385530e616a8f94d13a0ba498c32c69784d84aaa213e4e8b98e648ccd)
(br 156
(k 1 1 0x17d)
(k 8 26 0x1be908ad850858af21d43eaa25845492114d5244a8a697128256c4a91b24251c9d893a66b684e836a82524a68a899a5849085452b11e46c9d933242adaba2b6b2812f52d2b5444292123649ca094729a4ec3e89555449ca68a6a56a787084aa562a44196a12353d4509b1233343e92729c2c65b470a8a2c620ca289319aa88a0a4612a998b19932663852116a34c5494947d1104e95d2d42dc54ace14b53c9095931a36453d5125e60c99895ace25e5a91e09d29aa4ab609596723d112b24844186b1dc2664799a2b62c69588d19a4cca793614b19a1f4a78b144460899236538254df14f16d19ab3899b2219a9f8b3ac2889830529beac8575631be6344c8c9484584958cd4bca384e92f0fa2944a983266335552ae524254b547d3502c4529766f88f132524979451822dc8d94d2824ac5a8cd4dc14b47c4f9be23e9996528e12ab59792ae55437d2f2e65244bd5b11e534608b72364445394f2563352d))))))))
(br 83
(k 8 24 0x12a26c4e94b1527088114a4a45a8bd26a3b5571620b508c96a4749525a30ce10b53044e8ed0c10b51869586095512a4c8608b20ce09511630c6723a6096b16aa386192227c558c7334265214943851509109f099a32a894513649ccd28e162aa82444a99a232609472aa2646c8a94d4067264a489f25266827ccd2aa8c8af1b22a52509299a1f4a50929825544a8a915e3643c9352745744a8709193344e86d1625a866a5a454768bd4441825a84a8a9a321643e8608952145099a0bca329286b2c25643c91e30c335112422bc588ed0609310e21b44f99a4843051911a2ac638a114a2bc6c8b12645ea72058a6a19a4ac5aa3216248858aaa2325092528e8894b2424e54d0950225574c409151c9188d2721cc890a69293704a9261ec9b29a2928894f07b23a4cc91824c9b3461bc2c86b2aaa994d222235193345896e222244aa88c95747c9892526e51c958b72725191b)
(br 80
(br 96
(k 4 11 0x47c24aa8a5611e938ed11f5545e92d29226d11)
(br 91
(k 6 23 0x1972d4b083d93a24d1d0a648ce129e524aa94d0ed4b42749b05481dd632549796a48c96a4a2c4468918ed2944bc76a224546c8bd)
(k 8 26 0x1c21c2a592119a928ed1b22c419a47d5124e26c0c31025d8b13344a89d38417692a5a18655892a3a364548669190e102e9c2474cd2ce2549789d4945492729a5a80ba58a2247c9b8ab1762d4989252922a5151da478bd0b51362960bb2626189b0ee4748c8a891666879093254468af12f294e122a2f4768d911928a1b44a9151195745a8aeac25548e93925a2f4b1058a222229593725e204908bd1b24e54d264129494e10f24845484c99a364768bd12b1862444c84cc4fa565a89b15e20c57466939384384a51523b45ea2211630c30c8e9c21792eccd0f23b4558d9152478e213909486512f1263b9c22ca8c831ada1c24c89d08e9294d09347493893a2a5a8ed1562ec6c84c97a25a588f60494a396a244cd2521e4ac8a90cd474969c22bc979152422ac5891117a8d88f848858906474a4919176979571154949b91b2724aca3)))
(br 77
(k 8 22 0x13e9588892a28c2229596d25a2346f8aa946588554409be22a4a8589922a29286d0ee48d371230a32eccd028c8b0aa9166f96227e4686d10a1764a8588df2644f814cbb14666a3e22a1be162519224ac4191d1761b43b93a04ea4628c49a220d6ad9372944bc6698e0832c4ab1da2dc548c10c10831312925144c9524444f92a2225d852a6a04a9928e9232dc3052d0a92bc588888888990e22044288e9112444b4892dc0bb5153123a4446542dd1d11a92982095149214889232dc1dc9360c5cc2dd51091524494204bb30488af210a4444988917617632aca2468f860889274018d6f15c9788d324b2a4a1d44494a1224744e84997647d190752c4cd1da7080948af4dcbc961176979464ac4c48f93253caa88529255c8da2a444bd)
(k 8 30 0x23cdf2925e4588a34dc1514449a91e4dc4457908f5b45247b0a4a2227cb69472144ca9e292ad85e8a511517aac96511d5742f5452424b4588cd2523244a4648cd444444648bd23a9a9491c255d1f0df0df2c4bc8244692921be58a3e1be3c889132292978ae99236561047a9e6088a84e95d1763b45b4a494a2bc708939352d4304cd17a24e5251525a888991465852b08aa5e11f4bcb09352d45589d15e98939236192151234b52ca4a447d1d26a31c668608b51351829589aa3e8884749a8a547c769562bc6c8e14945b8a90668a481f4a53049d94b26a494968cd4ac5b8af0ed2464ccbb444c697123a2a4708d916a4e49ba3255495))))))))
(br 136
(br 116
(br 102
(k 8 16 0x26617226c9e90623c23a29a524a396717a57d2127a595332fc2e42fc61892a8ea184fd2525a55c17a9f94aa88ab94718e2e55f26a958958bd16e9183395705c91e6393305da6a3b89992b26c2944d96e50c51c99859d2b4d4bf05ea7a8da9e13614d2829589528a2569a9722822754308b29a31c9691d284524a313329423aa196e11e14214d544116a894f23ca54ac29986938348bf17250451c4b8b917e5053505d8bf24e2953f1250c60c6ad83192a28c5284d97e9a93e2ca4949a84e92a4589aa5626650458c27c56c9b5053516328aba84f8952ee5e44e94314aae8505355b4544450bc9322861dd3324e8e827d4523a5053d2f51f)
(br 94
(k 8 22 0x65abe5dc61a8e26c266ae9552b6a18b70c7052c9f53c539436249f8a396d03b89707129d511634fc9093e151575b50c4822d631f49f2da2b8b189f6351f029d8b09a1d46492147cb195527e2a2a787f13350c56d2b5044ac1c54f28629cab92d0c246c9f9869a89a95529248c1774ad2d51d4d0c68c6a8209f59cbaaa230e3da3e50c61899a5a2c54514710a1554fd2b09b46c4ad35053893142c2a66246a28538712ea14f4fc9084dabaa29411414d51f4f42820b987a32453a825c44aa3e282958a488fa9e29232c53a822829581f5511ed8915125661a6a095a6a6597913528ea78a728aaa84b52b26629ca2a9a50d2709587717e9f96d2b629cb089f84fd4113f5747707726a9984704aa6a4cc1dd7719c2c69a9792465049592e0714d49fa4e26a53a3e256aa830c471a317cb6841afe12726d6712b08eaf895aae2c25395b17eb784cd3f4f51d)
(br 82
(k 8 24 0x1354745d8b71725492728e53c23e4d4b09512aa50ca68b92d623aae95253d3f15b484348c329211d4ac05b943136999972464ac47ccb9331dc93a3a5446b95217629ab288b28e2bc2fcb724e172618830ee22a7e047d3f24e8e86d31a544a908fa3ab694d4d42752108b1a440829c3b84e95226c4b9722241142a4a4a3e5f929054aee5d8af27d2511f03e84d91629c1e89d2e408e8f8a724a5f8af27c3662ba4f8d712a2a4b94ac2a45751f2364d5651330b94ac2a4b6a4e6188f8bf47515049c8b31a0238ba1495d1ae254369521064e89384aa9e4fa2a4fc49c9f8b69528e8a72c4494172162a684522d2b26a594c9)
(k 8 19 0x165162264be91d0992ec5092d05751f28e49c22d4f2c4928a34ac4d4b713e25a4744b5270e26383691d48515254065a469292712547cad8950cb5d4a92aa4f42648e823e53c8b0be27d152b61155744cd2d2aa4a826693a2a4b4ad95512a47ca3b2a5884544395251cbf1334f42541d51d4952b11523e9093a13a51c3664e8952824f52b28a09529e9591f2e251d250c384d921255150faae85349d0ba5480da8a92aa4895a7e0da0fa4f92529a9a8c72e42544844e93d0a6a4e28c5891653c4b49e94d05c91626693877274518af17e958908c75249aa2a504c9))))
(br 107
(br 149
(k 8 19 0x1f491946a78e70a65cc9f8930de1232c4538a11462145285b4953040a322ca13349b09e9363645c84d99aa083645c8fe3892516a0b1081335210fa1023f8b092514f2d25852f28207b24a5090a29c1c4af0a11fc25ca522c0c6282284a4af2458a792f1b251c409293342385848b15422ca0a7a13f22cb195749422c508ee5a89e8cd26c1c48a8b90978e2ae8a3a5a07f1ec1ecb11ceb6857c5f91617e5886f15d2c25a8a39234944a4ae8c14bc738c616a4bc2be1bc63574738a74f41246489e9824d92aa1818d3d2fa25a22ab18d92524e44a4a6aaa196a4a9e286539730b528c498306a3a3627c51d2d272a085c85c93e2043693d0b9167116319731261c4518d908b25a6086c94e4a825eb19432e4b50710fa66aba17e92a6a03da8626c4f86353c4988b0c287d14a5c88931a5549694d102a08a696a16a5185f8b914750c6ca4a938ed)
(k 7 21 0x554b99832ce584498b949ca181729393f0952fc55a8624c7389fb3628219a2e53f12a324a1b061b22e52113e286a38938ed2ba0bb16a6ca7e4a4a392d5ad2513f58c2e53d027e4d55b49c94a4a4f4b19434bca4827c608b74fc589432429191b))
(br 101
(br 118
(k 1 0 0x0)
(br 94
(br 143
(br 92
(k 7 16 0x20c2844d49518c2fc7122c2c4df19c3c89901bc91a8e5048b1422645f89f24419c371362a40aa27c8305f92b1553312648c2654309d4f41f447282126548379364b80419322a82b2829a89589f4cc2392e26c388458c6136a18a915c17e53cb38df2568a9330bf1f412b5b5334d527)
(k 8 19 0x26c21c1c49b1244b8c11622445147928606526d2916308d8c63c9294d421c4b99208b13623a14c9758c2b899857324a904d8f649c4f8aa827c1249152427c791328a88a8914d42a84d5554bdbd00eaa48f68a84182aa565745708b2644f9392525455901f4baaa29a89d122264309792b2ca80f24cc9d4d56d1511491331e44ca2a4a497a8a12919225c53a6a04bc8b21c13cbb2d43389d06729c710971161bcb38a726c1ed9b0492661e4a889727d3d13509b09d4d45927a51426c9a814aaa94850d5527a9c84193258835849c4f4712d41c4ae84d8a3a4ebc8a7264c4aaa2aa584938990ea1484c8b20df165590488d6248a1a728e92a0fa14e9e95509f154b694509f04f9264b83d923146624bb94e54827a43a5e29cc494927ea1861d472c44fc46c4592e4d8aa822c710874fc990c609716aaa89d2a425d3d2728e829620d2b2ce654b594529eaa92129208eaf29594928c1e53349ca1))
(br 92
(k 8 12 0xbb86328e045a8eaa8950675dc3b8a389525c7f0b0ace15159d552b62a25884a8a18a4986504bf0912c54704c8c30a892eb1aaa524a1a5e9a81f42a4970772fd2f16212e4a8978ae0a792a3187119c2f250c508f212e9792106718625c3d8a12fc0ceb389125e588fe8a845461af214f2ee3f8a189307f30d2d0c35c5552660d5a66b3a6a2eaa0a4e2a228254425ca155410611519c8b152a393f14725d4304f8419861225889312e3e81fcb125e50ace4cd3d)
(br 80
(k 8 17 0x5a8ae9290948a8a72b793b2d44a4978791953d24e53c584ac9952729682d4a91d45856d15b03f90e25c1755e55149c4d9321865485a89c98654430d2f1794a53d1472d2624474a9252ae8bc85498628e50d27252a68c483f8ad97729651d2709926d791274e52d0a88fe49c4da9eaa8a39775242f25755532a0bcaaa93af660cb197f1795bc49d6115527651cbfa3a1764a4ae97916f29651d555dc25cbb9614bc1e56717728e5a41c43f894936aa8a8a9212e548a193328e2c4a4a4ea784b9474f515)
(k 8 16 0x3247b13e2c40de48a2a179264458a70712d493a3a23a1430d5155642ba5a4711620a5350b51329c8bb96d2be28697a520948fa8a8f216a57450caa88e8712d53f0f24cc50ca88aa9472823c9392da4d44e44e4a728eaf851da92a428e5aa523e84d4b509f2522a49c851d7926a648fa2a2a0a5e9e84f49788e23a4b48a8a70b516d5dc8a8a728e4d4324539529e9691323e8a78b549c32409f324534a914e3e9594f44c8cab082ee93af225a2c54717753c1f52f14f28e29cae8a7a4e8a84ca3a2c8b695d14f27a4549f927674a68938afa7a51d790a7947454b695d27e4bc5907955549))))
(br 90
(br 149
(br 84
(k 8 14 0x16112e53459d4f07529c9d82d894aba2c69e850d3f2cea6aee2661544bd1b15d07d4bc278bf1dc47ca729a9a8ae892aa212e8d86191b162a693f51c1464cc6c8b15344aa4e11b5345893d13d1929784b8c90ee29c2a2918b65355d12329e28c6199716247c5394d58d1514d0da22a5a44f4b18aaa5e2c59523e15f6548fa664a8d296312a448254a712e28e9e9420955552704a93d4fc4b85fa4e28c49ca3ace2c69780faa88bb51c9eac29284fd5b25e47c605334651d)
(br 74
(k 8 24 0x115544690c94942c43249d5244757909d5649c8d90bca7a12f0f68aaba2c24d41bc4c9468e8aa85e55547422abc95d4f49a9491cea1823d3349c1744093a388ae847469102238388ba047474498b124e2049d0714d51909a9911f42c5610624b92d26455d112204589591b21a49493a2843897908b46419515d5dd55352615352324cc939796b40fa5753524e4ccbc8a1674172ae8ce8288c94d49d23239d250411435443889108f93349ca18d21253244913356424c6100e84a4c84eaf20935549997924a4480a64cc691264e88f93349cbc891a5e8c8919628e8664a19295dcac8691ce0e28ea7a2a847523161097915494439392362965546ca7ebb91f016b5a1748da8e2f2494bba3aa18b194357c28e9789794329657c1dd4f07b51d77029322104b09492c447d1d4d408f19d4339c28e928a3a2a4d4ca8739261025194f49c21c49d1d46463)
(k 7 17 0x2864bc0faa195127e9e8891354742fcb91ce4582824cd3d1472e53514239d5f08b1dc0710394748b14f53425d250eebba3211c1dc5384649295d5dc1392fc5c93d5dca3a6a26ab382fc5893d4d48caa239c8b1540c31428e80cd330b130c418932b22a88c8e228c2c4c922c2394b49c1424745c85711d19d4323223a1165f95f2969388116727a08f24e458a12fca5850a5e12722d1949424e2c4224a315f15c5791621d351ce1dc63)))
(br 84
(k 8 19 0x29a0a68d25048c8aea5e2c5232aa28e122a18c916293a7e24a25e07716748c3e8d629c2e89552c3769397e2a21b293a329f96147412249d250755345d893a8aa4891a2a035a4e4cc478b669417e2d8951463e817352d272c22fcb3a3a3258f2c6534ae9194d40a748cd2a3a4ec999551be4bc2a20d25b94128e918a7a862469993b119123584bba5e4d5254f426a48a3607b0929164ba92292494a70a74744fd270498951461225894e26693851c470f428cc90b38aa46c458499924ba6a2ed1f)
(k 8 22 0x2744d44f4894752f1721f48ca4a24a9995f28e037822caf8b918c10657c9e8b957440ace1ec670ae46414750d5f11b0b11bc46cbd88ec384bc08e24a7a494630a6b182aa662be27864949272b38319a331e2ce2791920c870630b911518c948ce46422c9906e13c5197e25214438814c5121c59c59c5532413cb39024b84884891653a3e9a8b725449428e02ead28e94749453a6a2929c84d44d41f44f6bd2529247cc922a24a1cc22c8323618c912864649529a9383a8831764e417207b5c4b1a7a9a8690994740912c4a593d23a9a951554738b72545092f29216127453895021c8e95b0bf50cb1a3e29c950a71dc474b74d413a8ea3223a47d332a29281470fa12623a4ab994928629c8f919255274fc46523)))
(br 78
(br 138
(k 8 20 0x8b0ea1f44c89a93e15549d250ee23e2ec9a89f2a412e27cbf0548691364b8930ea1dc9507b0d22a43b8750bf27c61921132a38a783aa4a1a44cd21186265274ac17e3e83e81a47d236a78548478d2618754ac79051c952e4a09330a6474b489900c6a1a8e28cb191d22c9d89f11f4cc61a4208747d2f23648c28e27c90850c6710e14f23e4bd435747392722c630954cc4c85f87d24e14c948992660672e493a6a30c550a3853147254670ae1729392f10e28e9e820ca891649ca11ce3f8938e726d2b047d3d1f4a92c44ac48c49c8313505712e95833a7a5c85c858a565f8a316e458458ee1724ac3f93d1324f84ac8e9165485f822a5612a5482dc51a4e318548ee1731524a85c97e28c50cb722c0fe958a927c4bd2308b1521524f9712ba8fa4a648e1)
(br 150
(k 6 16 0x8c8d9192458588d925e4f889474409350fa044aaa3251d0f2364950954841629594f27e4846cac24f45c925)
(br 146
(k 7 23 0x4d44396e49c368318b21f44bcc33641329f94e2ec57826a5f9b259c4a93b1ce51c9793e13e3248c88b30450819225c950a12fc6ca4e5486c8648d92a5230a912f26651c17e4fa7e26c939922851f474a483045389a83ea4e5e43491905d1649f12736422c5d8da112b88224bf127364a947415228e2c25488705349cc90752fc2fc9f14e8e8811b2232518af2545a4a14ac5c921)
(k 8 22 0x22d2b1352864ec18695947292595330954bc18695a32588ae9670b11361628c83ea8630c53a565949aa7e13e2564cc1e535246588c314e2dca1a4e46c2ba4d49f2e46c8e1192284548548c947c4654d0aa9193048d88f8a926623e9e97913524629c5b8a11868c92f09f15247d272369f89a93d13d2a4c909f1552f24a8ae8a70c14cc49d794649e8548464b124e65495266508554650aa8ae952458450548fe25c5553f1f49392a64a562321122a4953842868c9792da59ca392f0bf25649ca392f554d94742462ba308c315528230c4ca3a58893aca1629e8b70e2224554a91c2364264b389b2865c94d23e4d521))))
(br 74
(br 140
(k 5 15 0x458ba958d92da4f49284fa3a5548f8e11424b49a8a9)
(br 108
(k 1 0 0x0)
(br 96
(k 6 21 0xb94d44ad49272514aa92509a2563e89a9471724e49f9650ae1ec9294f13e9e92912b47449495a4e4ec4ad2f25a46c8f8a9)
(k 8 22 0x12b2ca9086d15d1f407450d214f44ac9f28a2ba9a8a4a4e2bc8d91f14255449c9792327a2661641a426c53c7f5255d4ac4849393230661ca59730914f5350b68fa94a2a2b29684549388f9be265210fa46c1be1be26c6f47c4980e8fa0974553308b4bc4c9274d447d250b11321470eea1927051c454d44c9271543fa2a012ebbaba8a9271b49b0928c657c9988fa6a1fd3d4ac2764ccb196728e95a5a5c849caaa562249c97927e8e89a828d3525e46d3d0ba24a22a9ea921f49693f23a0994549f07d01f48b5749e92708b0aa26d331764b4b107d27c13e8aa4a136264264590b113226c2c44fa5a8a87d2e449ca303e9768ea562dcc90ae85b425d1f574c91631f426aaeac2192be895a3a2840f64b93523a664ac899a569e83e895aba23e9e97203e8ea5c96524228a244be96d24e1545d4951527e548e1))))
(k 6 26 0x25627e176958aa89f4f426827e459274ac9d92f12b48c1169592f2049691b1f424e3e8ca50c8e9623846c849c2652b1d4c107d2e48f85885f93e8c81f45193e9289588b1b450828c91a7a54921))))))
(br 95
(br 94
(br 143
(br 92
(k 7 17 0xa093a4f49795d0a71ec2749928a1520fa1c422c539062824ca6a31e20d455cc1455444bd3d20c4f99a095a6a0ce9395720d150bb83da7e51d4f25e5aca092b2920e2ae8a50549160e2538b10712753509b2822ba25c9391629d1508aa6a1c44d932a185c45848531a256388be92b5b4a4858a729a85394a2da4c89a94927e4bd450a50c68aa6610a264d3)
(br 80
(k 7 16 0x29229c18c5751d14e0ea286a495227e4d8f62aa4f40f65195256d73132167292a385912228e55d2b2721dc4d81e4a32728e84884ac87087474518a710c1d46311b1dc7b095a3a23a9fae627c7107b25628ab89150b52728e84748b19c26c994cc4f4d3)
(k 8 16 0x13617926c8315210eb684188a0795e44d099952648ab94709f15c26c8709791d21c29851cc918c398a32a4710bc94961c9c97126a0b25494e14f1471c4a31362a29782655d27e8e85251516a49c630a4a2a418a4a8a1929989581368a9325249488e8f222a6483c8c918d552daa18cd99a13a13e4747104e87129c5911614e53c9c8522d61f44f99213f5dc8e98916264494aba2d4272b58a54cc146a4851c95a922d49d34245458ac22522d48d9329a840842936242214b1143136474a30572445442c8aa0c628c7912b25221c2d4978915dc2d4978f625e1cd9b12b0c64f82a95d55426abba8e2b24e51d0a3324714f49507928e32469864a6a28e9084a8792ea2d49a8c91a6958a908e879254588518e214a47499152aa8b684d8c28e22a4698194f4a295552465)))
(k 1 0 0x0))
(br 118
(k 1 0 0x0)
(br 140
(br 102
(k 8 24 0x1653f16a8e814e2945a8a30751351f13a8e88eb521a43d94f1ce5249391b14f25eb892a23acd98d02ca3abf829a2294912f04ca7e49d7715d26643a4a4582d48b2924b47501d54f25ebb91d4d45283646449caba69d3f0972365f4b695d55c59d351770d963c1d4712f2274cda9e13f272bb85294620ccd89aa5e8f88e81154f4cca8a5a13a12e8e84ea66365272540672ba5089712553c2c92f0a159c8b14f4d4ab8a714a61a560ab92a15ca787b4d42552b1ce5d862d3f26621c538c597f2728d852d5b49c11e27eab9354cc67c8e89728412d1ec9aa66d18ac97d25a524a68bb99b2f25354f63c27e5389757c9d9c734e11d4cd2702194224e2d49908f164c31c312768ca30a12ee11e4d5b34bd2b15b09288f2a261a5628c9a93d29268d670a5a3a5b4538b913320ccd94909aa669593947c9f)
(br 90
(k 8 17 0x9f4d410613a9993947c254aba3612f4fd25292ae847c47d5d27ca492763446ca90bba7e08b53c8d91f4d4495a712f55c4a84d54f14b26a9789486ca7e1861869f99327297822d2926a9989c95513a8faee5655d17149d2b13951415227eb888149c292bb93b2b64d4939514ac49d45236a6846ca584888113a2ec4f94d5c42ec8d94b635352fe4e53d07103eaae29d3f0b72245089505da8613b04590e27453254358630e69a8a710612e4f8a347c30e549750ce3044e9652f24cc8f88b13e938ab8544aa8bb943254454fc13a5dc61a9622ca18a1a7e97860d1f24a06196297a7eb38b392e26608a9f8a529c2864cc9507b12a17c8b13e53430c9293f2a5274ad1d)
(k 7 18 0x4cc9f4d41523e89525a13e49cc10bb0619714ac408a91464f89527413a99a6a22c27ce11b29293d0928c105592b49411e6cb061b2998c324e9f83a95516e49c4f9332c4b2838a6a39c60c574a19824cc618a92e24d52f1431432ce286b296d276998a1a5609512b22cd2a660c64197913e588959468f93a2b626a4a89f24e1622ba548894ac6194a3851d)))
(br 143
(br 144
(k 7 16 0x5ca86528e116214a32470a662721929385d93646c958928605252c2574c48d217212a349922727392f08127e5d92b50c324928711422ec49c9592a4e48da6624a0d69a8730b918c46c9b27ccd04584d254254254b11520c9133214a39164945397208b2e499052a863893a09d494a32ea38515)
(br 149
(k 8 15 0x15d20cb927a2a405c92a56d995dc13abba929984a93d28c20c4d43255525438869933284564544ae9592f2508a5a6609992a549794f45e49e9065a83253d0e22844c9710453056d47450c4d45715718309528d354bc5dd9b060972a086cd35031a6a2853327c27a5e495474cd06693e0631464a933474a504b8a3a865c8d305096ab885494a6744bc9a828e64aba1325c815d770632c49d0a7475430aea869e814ea193d28e21ae623a17723c9d14e59c3c82c48b17633850d3d23a3d9ab2ae46d3304d1492d4a325515)
(br 154
(br 74
(k 8 16 0x24a23a4e4cd22a0c62ce4c96a2d64d82e4b5055132418a50e151c1cd15083554454c92721324e42999a312083114cbad21e4238e10892a44ed992728e827cb519a38ae61391395accd15b2ba5149c8a747413e239821925491b22a07d1c46696a5188e866a722aa2ec588c919a63c5541924e8cd6251d2d639c9ca7e1628d8ae8aea7a8aa8611d11d584a904e8af84faae5459914a8e91539227a669920cd14a2a525182c4816a6451d14a2c2be8c14946696d5a42d48aa921513353915d09f2749e96d14a454668c92e533)
(k 8 17 0x2aa2862ed4907d4f48e96a28c6488e83d815cb50f6a18854fca88144752762e44743d1222153312728c4cce11823252504753f2a23044ea4a24ab6811c7d13a388b92944f42e49d45424e4e81829291d5cc588e11cc2e51500fab5aa22652509d094ae69291d272524182b99294f4732d407d24eada4a4f4630a30c62e4cd0a50ad99a4ec5a91523a55444865c5517213b4757519a928324714f43349b5cc3190627a16a2942945d22a13a2947d63413a29525102164324b90ba2646099a2da5253905d02745d0ea1f4b90871725482e932104b50b25b4449155c44f44ecbba4a2ce56c9ea5e3351d4cc9f))
(k 7 16 0xe14944944184948e8e6388472ae39e9997b17d3848d89b5cc698398ab864a3a4a423a938bb8aaafa594b5a862fa9496a9281ccc1172324c893a2bab08d30162a18fa34c9984d08f2755d24e1720b950c6493a13a4a8a32fa2d4294ae84eb1a27ebe85a8bb28c7d1a6928648b95b54909fa8e4545448aae25546482b207d0e2d4a4a29cb5182a18c928e34d1d4f4a908d9361cccd))))
(k 8 22 0x4a5355542fa9aa9226a8d84751b25626a97a7a5a92109594d25246c8e94522c9a8a191b12b12b2869f93b29e30e97a7a20c519292c24a816e9e91d28e2ec5192a28495a422e44f99a2364ac5491d2949689d22a06993e958c32ca2a44ac9504ac5d2a41c4a512b25457452a6a4b52f0aea6634c5342ae95a8629a12922c55c7b182ae93d1769984f93d30cb525a9f8a38c12f20e29aa3a4844bca395726a4ec2444c91d4cc3989988b14a648c33347389d29e92833a4f88f17109f1f54f0d62d6aaa6a1474cd210cd50d27)))))
(br 94
(k 1 0 0x0)
(br 92
(br 118
(k 1 0 0x0)
(br 138
(k 1 0 0x0)
(br 140
(br 102
(k 8 19 0x171023d2309191e5349ea9e30216b694c7a3e09ea464789b236a78929cebf8b9ab629a9c88d8f64f84944892f1cebf9391364a89191f2eca1a7e11e2769c95911f48c4e52f28604c96a919252ec27c97ae22724952731c39c2d44ca722aeb392f1165c48d94308fa724a84c98e9a82ce4589293ea88b10ea0b896762c9d92728655c494e7544a7a9a14316a575512546c8545252da5f4575594cc5743a9431621b2b8a5a26607b4cc5889f14339d4f1b24bd35097b5a4d45a87512f6545c53312f634be8a793527eae8a7adab78ae841a6a2d49989547d2b)
(k 7 17 0x1f459c2ce9294aae89989f37c4d46c96a15218d534ae96549427c5fd2525437ca6a8a13b29a929451f42ba5aa6aa5811b2d430648d2b4945b07d0ba256a88e22555d091a3e6fa5e0449be4a8f212a5955908b047a564a9622460d623e2e8954d448cb8a4a9e8b684fc955d43a9652aa294a693504ac9f12b2a49a89b116978a749415d33a92897a6a2e8a72b2534b502e29a93e2ec3496a0ba9289b0f22a453a7a2565893a27e4ad2d))
(br 99
(k 7 18 0x9991e2d4ae8cd0d651c9782852728659c9f8b520c9d87727a26c27a5a9211625b42d4cd058a6630c4f4b52143352f05a85a8de26c5d116264aa86d19a4a836847847a663f8b51365289797d1c20ba4f94f0711524bcb50a392f2762d41eaba448a1829ae630c5aa7a92a5629c14a2c4730a54cca18a195d2d42d4cd034a7a27c588cd11629c4c8b520c4949a89b24c294d347c9192d)
(k 8 26 0x9513e5f52f282274a694528e4ec9fa4213609b255492fa614b09212769a8a7a4628ea18cd23628e27d271214b426a938a3a4224e36836916928a789f1dc13512e2ec5886094a26d330af19a13323c5787b18c5d87f1362954f0cd264174d08529511b4136739275e46c89d15b5f5252aa4a87d29a04ca4e6689393a0ea9a94b1232c49786692a0f42464c8ba30c3e93e0ea4592d4ac2ae14cb3891951063136a58a1a429294109b29c61a569e89a8e10a193518c4d8478830e726c55b1e5ec1ce9aa7e49c6f06326a26c669952f25849e84d46f4ccba95514a95818d632e6136998bb2466f87d0e11274ac2753f04987129c928a50f61744ca6a18218c4caba3521c4b19230c626d3d0fa4f84fa922c64944e92b14e45a3e13e494a90708a924a4a927053d3513e4a93f1529784e8254e10ee25e45aba49c4d4aea3e53454a5602244289750c2548f18d2b25e9e827a4aa564bc91927334b5)))))
(br 83
(k 8 25 0x624a08b148c4189f23a9f8e713d57cab94b0ed0ed07b2d53d11213f2d46c8cd4943346cada12a4d451c768950a648cb522aa48609ce2c451a561b207912aa39c22c5550739822c4a5ab624213f524908c318eb38b12be4f40f65a855cb513e4b49a87b23a708d315223c588c718695873ab616a6f892a469982552b08f48c508958e226c5b8a953c4cc3349f89b2aa928768066438950671ecb50cd0f6608af0a626c5184b5dc4fd1d28230c58a5624a3352329ea18768449392529a8a89352d43b4669565243b49a8254cd26a3b53d1121da255250792ace112b2bc134668e113a9081f48e88912a4ac3c9211da7091513a1a6578b12a463a3e02d5733062bd3f47c9984e88e99a534ba8a51024944589f96a24aa584995e4b4518c31da958d913309511637d3f2c40b54ac6199a2954313d0b54fc9594b19a2ac6189faae2dc2c44e52b0f628ce74d4638a94648d927)
(br 80
(k 8 26 0x874644d9271c22ac6187109e9c25a88f07f14f49c123264a885d27a608750fa4f84bccd0fa1ec9988f30c27ca513613227a609761c42ece11024542ee2664f9c246410a4f9020ce4195b28649cb54ac22c22c22c833345a86689f26422c850834fcb1060ad623207946422c591326082ec692d426419aa8ad21e49491914a388608a52f6286918fe19a9389e87d24e274b14ac034a52274b52329589728a334528ab16e7092a24e15549c8328616209e9629987918c951272ac1a47124a0ba578c314a9085a89e8a50fa2ee958c34fc558bb19a2dd491431330b1232558a505d8e25a8255193044f4d347c4949b11918219a458608cd53c9284987f294578bb18629e38809e9866557f544af9271c4998933224944496a26d2b1c26384bd2515d0b54748716e043a9258c8d8dba7e5a9670a496a2dc7729e51d3d12e548ed)
(br 77
(k 7 22 0x544954ac56c908a495b12a20d2b14650c27c5052b1064096223e55825e9294a59c55854a7a4744b854885254e10324429ce1f52b23647c3b89d2bc12a9096e162132102aea56116ad94309f1f4a484f8ca1ec4287124a1324849a92a116518a509110a27c4d47724e204ab1252925b99a16255c2ea4c95d15e53caa925266204968a54ac518ab0a34d4548a796e8c849489085244708b71321c24a8a931c7684fc9f15224a3354916e3b4c1)
(br 74
(br 170
(k 1 0 0x0)
(br 84
(k 1 0 0x0)
(br 91
(k 1 0 0x0)
(br 140
(k 6 16 0x1765fcc72e2524918b8a6a11e1f41622bc2bea88894755d04717659c9a8da2663e9821824e88f99a49d2b1da3846c8b5)
(br 143
(k 8 27 0x1923896a29e3b5290c928c3349d0c92c4708c127226a2525649c89919228c591c22861694cd2b2ce4d4908ed1262643b4ab146384528e2da818e4acb52423892926a28c558a516224e50c9a9923b4708c10588b216a4f48a8990f24849493928a574711c2286648a51273049abb216a13ab48c11324e4ad989252514909350c128c5589a9621da3257f14a3848967427a2c494a6a1c4908cd1da2d4a18e16444fc95864a6a2242647d2ba24e8e9290ab18e9093d61418c948791432c49c9511323242a83355149c528711c23057912b24e27a9a8711da156668c90b127c39ca30bca4e528e15b41514fc6909948450d5927a1e44fcc903e9629a85894a4ac44ac226a3344c9272422947689a9822865a8e149457949)
(k 8 24 0x24e524d798553c31c478ed176645432ce2bc2c452832aa886b474b50af06f5443053322a27c22c50c458d61f44c96211e5aaba0bb0e25a85911e2bc22a2c8bb2c49d14326a668ed25a958af8b524e53ca488f56c24ea893307f07f12b4cc979672b653d491da3349daba5948d876a521da90850d5d2b28e895a2a4e496af214f4aca29352424a43053302c889132ae86b24e5885599a1823b826543182918ed2b6b68a782c521292a19351b246c95ac21924d45a8286a4afa474ae87f2da4d452829823c550fa2749308918cc11da58c13a608b520c668a34ac0712bc558c150ca8a4636470a4a05302ec6350cb508f2c44d4c10b5154246588fe0c150caf1da38451a5646d3d))))))
(k 1 0 0x0)))))))))))
(br 138
(br 118
(k 1 0 0x0)
(br 104
(k 8 18 0x26a8e82ed65325375d44399d02eafa02eace49cbd11e4d43b8af5d42fd9d4bc14c5088703248f59c9b92914b4d52f21427aae9492a6192a18a095353c5cca989ba6a93a3605d9062fc4bd352e64cd3724254c26c2fc9b93520d6714e16310e9791d11d1920c94bc8eaca236399534dc63a864c88d9350bd2365945da9e49c2652f58424ea48979272f48e9be9884d53714a22c2ba5353746c051a5a2bc5fa6ab897f1710812ed2905d5542baaa8aaa524d4a54bd19)
(br 109
(k 8 18 0x458a197a1625292512309eb16554bd25a4946493b0991624748c88f0bd893474a91924ed3746c23653a5637c9782aa5192f2f492a3e2864ac9b0a514e2549584dc97869a3e2951b13e4d495820c9ba5e2ec4b51f08d4ac53a464c828631c908da4ac1f4a929448c1fc214c9254a089f11a4ca4a236494a08f61924f4a094d09a09688b4bc9d94a368a08fa08b152528690ea1366490a0bb2829791a1365053523c2f429c5e91927a1942f89b09914a29c6b06a1522384691e26e4aa462fcb72e44945752b15d1723243086f2f22ce458528b129c92a3e0a551d1b14d1321722bcc9162979d226e14e918c9282294d7)
(br 107
(k 8 17 0x98a8610a2464bcb906346c2bca30bb15958c21d232be15718c8d24e0a12923d88d15e1a4a30a5a8648c46a5e5a82ba919960b932d790b529eb18931bc146a196124e12332c2851b3141648514a2c44994e05f98a5185196a292292a1a3614319651b062ee5c82587b0c7af2a1ae658c51c930a119624c13757caf28ca1a5e45828c324274b94bc8b16210253a429585dd37057a3648c98ad6246a788da864bc2465caba25e2925889b9929e85192f15903e84991646d612b25c8b09461169eaba10a4085855d29c149255770cb4bc40a9e95891a429a8978c92920934acb90a32c4172578851462d4308a748c4ad2127c2e4578a317e22c1f497a6a1bc0979169589f2925c8bf16e2c55d2d629ce9)
(br 84
(k 5 17 0x32470a4a474ab94d28612b47d2f16e1628c8b914725e474539d21352948d13a2d44a8cb)
(br 116
(k 3 5 0x528b928e95935)
(br 99
(k 6 19 0xb147c28e4d48e8932544192f23223cdf11f1c29289916e50c918a71231c25c8a38a39be244c51270950709864b46991d12648ca123c5e8928b1314538b913250d2b)
(br 94
(k 8 33 0x26e3149895523a8f95326a4a4a49be09b91f37d2323a4c49a94e1bea693d14226c1a6ae93d0aa86f992ae93110a584314a30a326418a324df13226c710c51f49e8629212851f09b54c9aa5e0af26461a5613648c26d2f26609d4ac5398a25254ca492f27a2646b018a358a72c45189d2ce4acbca4652cc497b2a21644ad2f27a26d3712b08b25621c428a33147112b25427c6289b4c448c7d23e2849a99612337c659720584d35749094918a4d4aba3e10639ca32fc5549d8cb23a4d4a4a8608337c3e8524aa89d12a4c44c8a793e25d4704e0a3a9e2ea4207f54d7109629a11651c3ea9e9191d14b05928cc923e2e24749894b2429b93d2ce4d4cb023e589372aa59cac8c912a4589332c4b92f27a4c4518bf3140a3324cb23e5249b1334ac5094314e2e52716e1964ad1b)
(k 8 28 0x5442a25a996162a68a88ee11e4096108b25253447a4a1964d826ccb2c24c49f0b52bc61832c9509526c5894d2ec264658b52842c4a509b24a53810658a5e8f8bf28628c8d81969188117e14a26c6589517e1b44087b14627d2f2365884a87d1024cd2926a8ca5638425470972007f2849b8cb0c91c52f15e29ce726a3848b13728c1469194f24e4bca6881494b095723650d2b31403144d927192a689d0b155ccb39c5294309191e4a8a326a46d2b17e47c5ca920a737c6591f26a10a47c5d93d0910ba49c4f51f0948c514e2c8a12864f48d23a4586f8ea06a24e9793a1b410a6593e194b105c48d11f564629432aa5249e9352c43c89d1424749492a25e5f847cc50df5245f9372aa2844c94329402552331448c9b91f2b24ece7102b88bf2c42467392f27c5d8589422949aa324c464864a4a029e468c510a458be99d174409624948ea5e9588c97238521)))))))))
(br 140
(br 118
(k 1 0 0x0)
(br 112
(k 8 18 0x26a46c9da7e2361824952b14f4ecc50a5a4a2369a892a76528a289fa6a9182669f92a2349594d246ab85949089095e27c5094909f4fc55d2b57424a5a832d25314959575352f0aa89f2d45d9391392aa90813e92a6a97a7a27619625e489610e22dc8d8994d43a89f2fe4ac5d93a26617227c2dcaa98a4d49ea5e53c4e92b2ae4a52d046cb504c96a9c84a9969a84794a234a2845a5a8f8928c12364bc5b82dc3893616e6285f93229d2104f52f27647c9997e31409caae24c772769a96e14e6092a66852ccd05b99a2d4958a14bd1d)
(br 142
(br 116
(k 5 14 0x1333441dc9d893294ca94524a2c5370774d44d51f077254938c7)
(br 101
(k 7 22 0x2c405929c2dc918b12a41b4870a90a148d3d2764cc29d2b1334d4ac8934fc14e548a1916286369591268f82c4b749c9b92f2d44c81dc5389a90e49ca681d4494998a74fcbf27a5b8ba96228c49d231550b11751f364978aaa564e849d1f1264a8c1)
(k 8 23 0x2ec19a6d88d0db5744a9824cc578c31322dca11623649a82dccd23e4cc938669b2538a913a09987127409f0892dd3f13f1a47393a2564d4a94944942742c8891465b99a4e4d91624bc4c8a51822546d97e0b6a7e4d4ab93924a1254fccb91e36c3d97e4cc4c8c126e37c9785fa3e08f146304bf4ac4a8c72465a83e85f94a0951424e5430452953714e16a274ba91a26e3489ca9a25a0ab1869c89c97e59ca50a5534ab89c8c72ce5645d97311a8f93227e4ec4dd2d09693f2a648c9a93b15e9b85094e2964b44dca327e8f86d4c29424f4b993527699aae23e27e137134b2a5a1975946d97547c6148f95e2ca9a94a15e4dc9a96aa185448f94a4f539304d1)))
(br 148
(k 7 19 0x9291b0a12c41a4b718214e304518b7294cd36c4689d1524d46c8b50b713f2569292f1822948d8991625f88d8a53442565544ad250ce244b532c7482ae9a93735266c9697f34426a488b114a174aa9255c406934452922a488d92d54c9f86f8229161545293524a2bcaa9524acc5)
(br 154
(k 8 26 0x4bca509b92b2ba484738535254bca50e21ec5b93d23e46cb912a14a4e8cb1a204a9375c45f88d88da6620d2f2722bc20c8f94623e609a232c2e52b1b65a82fcb52c4748be94d01ec6707d55c638a73445f4c68ea48539055ca797714e6883091a1a22c92124a32c448b94e55d0579a24186d0d14f44e84e4c49a22a44093d0da2744bc748b70b624c658e7246485710a69d22dc8f88d2942892207d4bc1d4a9a6e95836857a5e0af4bc3693f2365289319613946c51a3e4ac73aaa2c4c5029a91a4a4bcae94a26c578a72361f47488d12a274688cb23e4c86889791b17232c5ba723a46089d13e2ecaa92b16236c6c89902451f3143a92f2e227c5d92b1b62645b94a968cd)
(k 8 29 0x12148c969532562846892a05b54f36c4952f1d2344a2aca5287d0304e72563a5591a24e827c991b6514b527a1595749797113a4b49298a3342e413b1374b48d2b21a453c9fae268955152628b88bb2aa27c408ea08d3149d155264958db09b92b4ec0a11b4a592f10e28c6294a918cb24e3a44089d1b292831c9592548c6896a12313f29e9d9b629cac8b506ca464bc494c12943a86917e264cd12b39d4d0534c512a1851721d4538c725432c09524453996908b718e524c55c453c9f106514484bb1d29192b2aa2fc2ec48c9f26631caa890a3e7387393a18a52862aa64b40c55c450cb926e2ec4f9234844fd4d27a54ca487498e4ac52a5e2465a8cd0cd25648c8f89536cb1))))))
(br 107
(br 141
(br 109
(k 7 19 0x14f2ae5e52d0a71d217257a4a2944b4a099a047ae2484a99412ba5c822c48d4f18cb998221c4dc7b0c11254dca30b911653897029a428a61252bc5054f18cb92ad4317e14a2e42e4334630633043da86234b986088d12229414e225653348ea4614a504468cd0cc1164a8a728c2ac732dc2722b24e55d2d6494c11d2504538ab17e1f43044a881294a4aa20fe15e306558a550cc9)
(br 149
(br 74
(k 7 16 0x9a829232c8b4dc4b8af08b0c529e3497926a184284c110a5f9461bc2c645830457aee5198f28e2ba2c69b8de17253c6292e13722d9b18c03498a49c5097e3a4a31822e414a628af1351bc6489b98231a4a3364dca70524acaa632d350928c64dc9794f58c5084bd632a62fc430ac84baaeb184694608e5f98a12527a4dca349c4f466d375ccb503d97e22c938a714714949416a5faae2deae9464fc2fd4f1d718c29e5f9571bd43)
(k 8 20 0x5398a5ec29ea98c50c525eb1927096aa653c6292709792eb1b5e12d11a25a62aa6cd8cb0508cb26a4b49718226cb186614f25c5b16325a32c5785dc60ac62ee6592d3369e8bb98f2f65b42995b64ca3a6e2fc54d73065832cbdb029e92d34e5245258f0b556d371372fc524468cb4bc4dd4f14f4a417b524bf24e32c96a8e51916032e459773143f829a6a4b95717ea997313618c7705a8f632c3a48d14624e5f855c6592718c5b1362aeb993e17e0a3524b98b9a4e32c5797729e2924b91655d43))
(k 8 16 0xa70c508d060ada4d8b90a149c9f13728c51d630cb50d2505b8c527e54426ea08b150c810fa2e45aa922460d214aa98b69271724f8658a7a5a55cc9494b5848d3718250ca7054d4726e5b45b523484a1a922a25a8578fa4a829262862a7218a29e64a862a64d93f2da14150c5185198a1425282994e0c54b48e95e1cd3714304b54f50c4f96526e4fc29ea1aa65b5252e52122c10a91a7a2927482bc62457a92292c383199614e9692a0bdac663cb992332c22caf574a08468c7996196a987b13e051b164fa920304494a5ad0cb5dc428b89b910a5c8bb99217e15628c218bf58ca992327d570cb1464e5270af4dc4e454ccb485250c13a535)))
(br 145
(br 118
(k 1 0 0x0)
(br 109
(k 7 17 0x43334234594608de54d4f02dcb912d3346f292ae9391461f4304e91920952e49a8bb2a229c4f89b1021c4748971462942864749516e4d44e46d03192d14ca59392c618453c450b91a48d3042865c8509822725b95133525)
(br 79
(k 6 18 0x151057c9aa9e196518fa26c4d52f4ac27a959821821829594e1510948a126c23aab98b3022bd5130442a7e1fc23d8929232c5184a49b4ac25ea493927e18252c63551272ab8850c132c668b91b29aa4a1254fce9)
(k 8 21 0x9f8cd14a5b935494988e90539024dc97a560c52624093724a4d49495127aa783042a2228244c51b294a4a0c09820b2658af14aa98891b2538658c12c45452f4d45446c8b118a524a18c23a423492892a7e27e9e85b4c127e3092f04b56d4949794351c252928969891bd4f1b29582562c54f24e23a9b99628c9793948495010a928b14d49c92f27e50c9514611e26c4946c9351362042bcc519211e588a58d953c364a732c25e574928a11764a8cd28d2b1d23e80c127a658d928e29c08d28c632bc3146b16d2ec4ea560af13d18a658a5a8e9593710aa98a1a921293149892f26e494a48e210a9f9272545b951055d3113d24a4e411a9893d544cb0cb1345144c42253d292249391725784bd3d2c4428d9254129494952be60cb392f12553d2b4d4b5))))
(br 109
(k 1 0 0x0)
(br 142
(k 7 17 0x284c28a524e2d431ea1aba6c8c128e9284792a4bc909311d206094e4a84fc950a3654b51692c21dc948b092911ab6a4a0e95744d9270738bf2a651d273129284994e4f824c5854727c3b8a51255c44d9435049086c85792717ea18c11ce4fc50d2f1d20e749d2522d2b05385196a4945b55d28a52c504948b126c90a564fd37)
(br 146
(br 149
(br 98
(k 7 15 0x14e23c5f8af1ec16a1a54919632496894a7212a909460b915e3d8ee0134954b46584a9420ce579461dc40aa610217e26e26e9694666c4b4970cb1362346f254631371492725185b05c9963784e53725a25a5f92f12f4fd630a4946cd89713929e25d4322c2042aa4a5530c658c608a322c5306f1393042a69c94b28ccd8970c111626e1dcb909d14e4b8a332c93)
(k 8 18 0xa583927e53cb95b4518e9312364648b50e22fc54c769292924e4c48e926c1022554b2c65b452d4f12d1bc255571da15ea38a9822d4725253c6c84fc9692a51d575dca08aaa5e5f8e750c0cb63cb90254459265c8a714650d4718f2d4365831ce14166cbf0a393a1ce6692d05ca8e22d8d04eaaab78ed54c24c74832cb917e4586d1022ae6485c9535846c8409715a44fd21535271391721165786585195e3646484a9572e44d8519760f628cc1169149302979672da58c9352c2e45d96725e2a6ab92e1413646089d2fc5dca0a8e39c255370b90b92ae2947394114e4e8bf1b234654cc149d35))
(br 155
(k 4 8 0x2e53549c951271532e4ada4250cb18e9)
(k 8 21 0x11e0bf18d5727a13e0714fd6305c8714fd4b161604214cb95b146bba6a2ee3f89f85709fa961bc285831ec2e5412dc11e594b0a7e2dc50d4b282b68bb8c49772fc9e9a504aa7ecb9532dab381652dd3f14254c9d12a1f4518bb14aa88e709f4bc2824bd4327e27e5049c8e92529a971292a789795348427e192c18b912625e23cc12ae32c9f15b68c5180c927d5b20c499530a9992658a784faae5c9811ce9a993059423c4f8a99964993a31e669722945f8b7153314518a9854c9890a28ca593f594c7827eb094b5949332422cad97d4e52102a665a6a59cc492a5e49c8ab9724fcc9ad62422e464a8619226a504378a51964e8a709d2dc2844eaa22825a93904191e10a5a8b71ce1065f9534fcd91d29384fcc18b72d628c5c8428c39962dc5196b2962a664a6a09d0cb2e55348409d54ca5a424e46096b64c3254349c10a4e45b8b5182938c95e4b19291d252547)))
(k 7 19 0x4dc18a9893a14f29a4e45b89cb069896d0da4dc29d4322c28c538a1a5e66a4e196053ccb49d6125e50c8b1844bd412ba13649c15e29d6131418a27442a9e25c528b90a394624e26d4b29c29c8f50c3645c94d19aa084dc65aba29ea69414e40b9192294c51262922bd4322d2f4ac2865341ce95a8e0da9b94114d4b4cb24e378ed))))))
(br 118
(k 1 0 0x0)
(br 104
(br 116
(k 8 22 0x538ab92727e5f4c505392725298902102ac8c904c8508ea065594bb03b97629c93aaa2f49d0fa2351d0c50a14754d047c7714e5e86f48408f4dc8f93a4a8a185e85e98252ca8921046882204a311223c1824d93e9883ea5211628c28c7d0f28e89913132429cc30a723e4888d92113e474bf0a308b0bd4dca58c110a2443794e3244792a26e5d83e9529a817e30d3f0c155d1d2362ae9392f05f8c34741dd5724e4bc4ed1b0a14e44291f4dc5754f15d0a34dcbc97a13b23654c9fa6e55c9392910a4bca7939554a88272cb9671392ae9f8a715349cb1a3a3149794f53425e49cbd1869085194d524a5)
(br 143
(br 142
(k 8 18 0x12a1565785297a14a5f8268388ab16a27cbf9ce2540d62797f50c4c449cbf4dc4385f08b2725396728c4e49b9272c24fc5d81a4a314a2749f97e29c6391e2b213e14abd93709f2f49e8db2ce5189d55c2a44c816aac8aca6a36d731ccd18c38aca9627a4d4989464b49fb061160a8ab2b995d1b63992d27e68c531572bab184c4ac93558455d4127a4dc2953f48c302ac9993463325649a93f60c5cd892c6ba86da5209bae2584ae89526a55d230b550422cda946123574a58bf2953903e94b25aae80baacb0227a564734fc14eb2a462b22723ea6a27e5cdcf052aa22249a8a90a54a4490a536d4330427430a9190e286a58564c717a2d4aa8b9aea15237855d594d41cd6725412a938a728cdf)
(br 150
(k 8 19 0x2ae8d92f2aa155314a51322ae16328c91a5e12910a4889914e8d97a37c574c10428b21f4234c504098a48895023d55244428c113252849c2447d28c5c83c95e0b2538518512949897a9c8315551392fc2fc2345294648848848ace21c14693a721dc1dcaf024a725397a1554e4ab0c51562bcc713913928c214c53046712318e0b198e23cad89118c4a8a515e5c8b197a2fc0d65c82fd772f410ca533e18a22581246a185e8a626a314ab055c852f44dc938410d24a84a94a2bc5588d8aca6e272ab967262628db1ce519920b397a5192f13655c8d97313948c9f04dd772f42925ea62604265592822c66044bcb94d4bb)
(k 8 20 0x55494810a5192f1b65f4bd2ba2b23aa721922f5210aea72484aa9650fa4a46492a1924e829c9892f1b62fcbaa7213e9496a17aa489093129224228cc911a4a4c50a323618a4fd390c52d46089f0df1572ba59ca32e62e24a54318348cc9064aba59d310a19929089f82453917346c98a52236908b92f53d0c52864bc4f48da624849ca8229412a5c4df24e46c17a6f91b10eaa9391b613e2ec4bcb90b55242d8ab8c72acad8a50aba366286f97a39c5fac61212ae4fc8d8736041cc4913a294092219292d42428d92f3140e726c398bb124bd0648c8a529e8bf25e36c7d181181484ab93f0fa0bf1f53913927a2489097636c530559be23cab8bf1ce4dc6350c17a9386316a16a3146f12159c43957024e4a9912f44714e6b4ad86496a24229c9397e24262b0e17e314a911b4dc17cab05290a47829d3939ca30ab959544a18aba721be9f89e8751514a49896a16a5289c89cb1658c948b0a625e8c548d35)))
(br 152
(k 8 20 0x6284bcbd14d4e49b0bd13217a8d8b525a64a4e29e3b8a998e47423a9c9ce21c2d44d92f1be05d4749a8df1354bc968bfa46b384784d9be6385589b1064fca492915f4e4e750c3243049aa3a11d26a8d86492d3140ea8e8b53055912723a9c8638bd15105ea6a8d94b324a6896aaa2ec46c9911d1dc544830732869c84d54329a56428d2d12925ab996b24e6085191d30d7506492d1824fc99a3a55493ace17a97a6e13e0e758c6fa464a4938a686f97aaa86f85e89fa6a28d55039a9e28d7f46c20c9fa864dc1213148d0b5a363129397d2f53904c8bd3049c89ba3617a6f83a93911e73a3a5382d4c118a4e459c609392a67385e8e74b402e93a4b5433044296b18a2f4b0a7e53c4e44f4bd13a2d44e54d26a9389ca4210a26e5e93d16a1dc29c9b9394fcaf8a0a5a1751129b92d4742f54f46c1422f52710e2365a9374bcbf)
(k 8 24 0x584c10a104e8ea11e284a50db1f44684c92a609794dcaa8083574c10648c6518ab05197eb38c739c3b8a70648c139c9c89927e47a868e89e91d0850a31f44aa720a54e48f2d614aa689d18294826ea1a3a2720fa9391d1361064fc578a72924ec4088529ea18b8a6e234c10c94a44ca6a48415726c4a4bf156a18b911a1434e44a9670bf28c9914e1572be2e54317f2b65cd391554fca50c127448c60a922869e84e9432665cc618518a54a5374b414f27a30443873aae51850ca34dc5293f4a426c50c5f93728d35051a6a4282864fca79374e460a524c84e41925196750cbc92939c26e9c93226e9fa3a2529984d4a323a1066088514e939210a31829697a2426f84d4bd2ce4852f048d4f29cb795f25e55c50d3723a23a5288f46c13d5344dd390ee554478324e727231c3b8a750d1d04e4bf28c3b94d0a723d291be4bc8d9352d449cc5))))
(br 98
(k 8 25 0xa08c94ac20c5898e1dcaa93125a9782c4c709baba56cb8a5e46c6692d4a51f2a64fc0faae97d4d411253c3a86913d2a52b0a582ea5e5493525a524c912f07d0a105d15e54a5e9588da925944ac948da4fc4a4c70ee52863a3e534a0a4a064a8a37c9697118e4fcaa9432929484e48d8a28b390668c46d3d57446c41af607b5749b1495c428d2b0ee31d1f2aa9794d26a5e88119615e2c4504c10931ec979c22ae47c09c22a8e2c6589370ea2523052b05ba529c92f2aa3a49d93125a2a45e92a39c4944ec4a55727231c2c4c125a958e906d0b14b492a9246c25e958c70a92924dcb69d24b48d8cb1ce47d3527e13646cbd10225441a460578c92dc9c9772be47c9b88f93f4d43249ca827089a9792c24b4bf9634bc9883d9254ac5395528e90927)
(br 141
(br 101
(k 5 24 0x9ea5e4dca395270891132624ac929095325352746093f2aa2845c94923e4ac5a8bd)
(br 116
(k 5 12 0x8e8a717e2ca5548514a17e9e80d69691a5ec9513623a5b5251474d44e8cd)
(br 83
(k 7 19 0xcb97b17b2da4ad2913754429e4a5652ee55c4a4c596d2eec3a8610aa08932f453d554f417a94a5a29451c1392354314f57c10a1189e85e8604234f46b62cab8a7a5a4c4b70b11721724688923c172a18a52a22c45348c2724681ed4f26e5b91f28c4999a1520b70b755ccd1872464fcbd50c334c48ac9791592c4584a92eea182aa5e92b58c4488f0f22c4a30a324d3703d97a5f8df47414d0452943a957214698af2e44c89515247494a4a6d935)
(k 8 21 0xa926a528871624bc9e89d17309527c9b8a105ba524c4979351925496a474668304a519a11a29453c24c52a6e5c866a524bc3351d23c2862a44eca14951f096a764bc172529422c48e92a6d823d1d292224384cd2aa2349a8252708b9284578b12aa2ba9a8a32549688e94a1424e91f4ac13f494ab854d2551c55c2ca2e48551c5252f092a668fa6a19a9681b4a9504e11472ae4b4549214742a628e544c117258c5b897494db13a5f84dc5b8ee08e94f25a294b71cc3789908534cb197e097a7a5fa3e48c9a97a05fa4a5744694d2da5849693127a244e11624744841374753124a5b93f182242528b13342952b01dc951164b4b087123e3353529219a90955097a3a2952b24a4e89294224a27c5f9722f49b))))
(br 142
(br 116
(k 6 16 0x14a28226a968a728a8f95f13509b9522f48f94a9593304dca91622bc3b96717a5549291f294a1a5e49c6689d)
(br 101
(br 94
(k 4 8 0x28d3912323e55471252324548b1)
(br 144
(k 3 4 0xa39b29893d)
(br 74
(k 3 3 0xa92c42a4e1)
(br 84
(k 7 18 0x4fc51a4a08f08e2242c955364988710bf11629c469421f49b84485d0fa2851f1c208f9272fc3b83ea7e4ac4789b0b2929592c24d49e9922c49d03d13535222c1f57908b4f44d489494494448a324e9596126e11658c1f4458a38aa5751f4c41d42a88b28429a9592f12f14e0ee5f84704b2dc1d4a128e47c93897a562d29ea4a4dc58a7e544b5)
(k 8 25 0x146958318a11274ac3b89f24ab885085aa561b2d689f33236812324e29d2516a13a4685b992cc9b2264509ad2e2384608b11644ac275312c22a20b72fc5789916a4582864ea5e5089593e26c46a4a384608b157413a4ac4a52f28e92892ada5849b895a624f553027438895a625a85889596a509b23042626c93e18513e29cd911a2640ea319422a22725a8da16e13a5a85b8b50de5f499136234770b716a6481b4448590b74bc9d12629c3e8c31362345782c96a47c2dc991424f4939164acb88c14953f027417e2a24f8a71545045a8c61fc890538ca47c5924e928979314ac1748d0aba3e38823444a3e4953d364708b11821f535)))))
(br 95
(k 7 28 0x5a9350144a92525049396a1a48f28e36d1f256928e119205b41d5352a2325252be49cd92c22c51f2742566494a1254d4cd09a8c94954312a2f4030638a6a2149387d2866c838992284548e10c0a624a4a09272d450c4c535192be9474949596114a2f51f12a4c826a8f9b23245e92719a2944a9214e43d826a938cd2862d45e8d313629c9c86d14326a45a3e2a44a9372a6484a30db27e608ab94726e49cb7)
(k 8 29 0x4d46385489527a54c9993124236c5e93f26c26a8f8af14a26c9e9250fa9184d9121364792b036c9595747d5d16a30c3587091e5844dc388ab1b234c4d8a91c29281b63e95523e23c4d88d28a2944e8cd12aae88b27a4bcb0943095a86928c316a4ccc12722645b94224a28c50cbd16256c06e2f250d3f2a44a8588890e2528d911e9192b2660bd1b2a1a3e2745a8992720a58952ba27e3ca3e5e8b718e2c4aa92515250cdf13116a5844492127a2c4509532567081b691891a7e494a596e58416e9f9350f6ab848d4328cad92b2be4cc16e2f43c8a114691a6e1468f899272668c129c2f45096711e29d27))))
(br 147
(k 4 8 0x4f4bf196948e91ce4ed1f)
(br 101
(k 5 10 0x4d45dd4309aa3e9796d4943889aa562dc4681544e9291164fd351294ad31)
(br 116
(k 7 25 0x31a2e4908044b9594234c913557429e919370855045f9532764ac26c9505f8b29375ac909c30660fa3181c56b26ea084d0af4fc6247b1768f9534d4528a085d94f2569a9234bcaa97a0bf26a909372664ac96a9a24247d4527a3349489d)
(br 143
(k 8 22 0x17217204d422ca95b44d8990639369684bc8b2a20d42e8671764681b56504526a469825c9b692847aba28ca5006d2765c9291026d8d3242928e11625294212d2ba4ac9093528628c3e94a5f822c9929609726ca3094a7213697a5a09b4b4a712d1a65f85b429e4d9425dc468bf1729694550c50c1065f943266979231729e843839c2c44129ca294917e5187d2622e413726c2e541264ae9334bc6093d4d46f97a135252a185384ca6a9c86d92f2fca28df1822625093d04b565099324b9252928e71c24a85e9431be3049d07d14322c9982148d0bb156648a549429e26c469392849294114e518494a1304504711324d44940ab1dc710c6048a4a32495a6aab892ace9797e384cd13d13513213226a3a9294946d89e84091e5745e8992a47387b146544708c12fc28c6d8e129cb5)
(k 7 22 0x4f49293559c738a318237ca70a753c9b8a793726c4794348c48c4c8c14ac4943e94d25a4c49e9372fc14e12d2e426e5e49b2dc26ca31be29e17550c9c9652dc50d311354dc6f89f29d232ce56c9992b2f44e84785c8e727e48d431364dc2869189b53423d2b1324e4cd13b0e71426c9411c29289512b2fd21))))))))))))))))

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

theorem result : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H2_R1.H2 := by
  intro c p hlo hhi w0 w1 hr hb hs h3 h16
  have h1 : 104 ≤ p := hlo
  have h2 : p ≤ 104 := hhi
  have hc : p = 103 + 1 := by omega
  subst hc
  exact one_case (by decide) closed103 (fact_or (redAt hr) (redAt w1)) (fact_or (blueAt hb) (blueAt w0)) hs h3 h16

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H2_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H2_R1.H2 :=
  OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H2_R1_H2.result
