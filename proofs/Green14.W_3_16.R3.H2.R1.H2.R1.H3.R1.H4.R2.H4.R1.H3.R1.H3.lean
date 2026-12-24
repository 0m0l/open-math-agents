import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Branching certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R2.H4.R1.H3.R1.H3`: the innermost unequal reflection pair
is p = 105, the pairs inside p are folded, and 3 more cell(s) are fixed.

The lane-parallel unit propagation checker on `Nat` bitmasks (`step`, `advance`, `splitLanes`,
`reject3`) and its soundness proof are adapted from the merged `Green14.W_3_15` certificates by
Michael Siebert, from 218 cells and 15 blue terms to 238 cells and 16 blue terms.
The reflection step (`foldM`) reverses every lane.
-/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H3_R1_H3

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
theorem closed104 : ClosedState 105 238 ((Nat.lor (Nat.shiftLeft 1 104) (Nat.shiftLeft 1 114)), (Nat.lor (Nat.lor (Nat.shiftLeft 1 133) (Nat.shiftLeft 1 118)) (Nat.shiftLeft 1 112))) :=
(br 97
(br 136
(br 140
(br 134
(br 141
(k 8 19 0x9912e0c62fc29c18e06581051a621ed39071051125695c45d06317e2a57b00f25c019604b48a25649c9660cb17eb889b51c56c418c907f25c2e9324e84c98213a196294bf33c19e5283d9063344b820ca51c43286909d1f4051065710b24682e24eaba504c904193a2fc4b999214294a089d26217e67af228219ec698219e5489a262554554c71551922b5710468c112e5ec630832b5790bf12e6780832ccc714f17e5b5335c46793a0ad33d4518420c29ca793709747c4d8ac9664c851a6217e6798a19e5c4d9)
(br 153
(br 50
(k 7 13 0x3341ec65865a96598a2a3e11a198d70470854c46694e0c1262252598d708b1ac8d1961326487b19e2d856c7b07b52c234c107b2865986484fa96b58a788f9662bc4f91611a144cb19e9b82cc2fa9e1663f859b1e32c57865a7e0be13a578f618a27494a5e14b4a4bc8870ba32cc10cb33c83)
(k 8 18 0x2fe56c5987489bafe32ccf98f6fc13c4395b27c29e598a51ae978609bf14a8f84e453829139614a5045afe0b717c51a9e32d311d25b45fd2d1631ed710a70b6514a0a7e09f0e44fc7b09f5b42cd2f23e2b6a78d7183173574a584ea2e5b5451d2c585ed4f2823362febda8658c53c4da6e54c5fcb69372a65747b0672862fea7937137154c6a9635c2fe53d4b0fe4bc608b327e538678c595345c4397d29e1315fc67ae22a65d4a296d4e414a9ca5e10e58c69ccd5055b01243709e4988b31263c2b8cf05d2741a4468609323f84e8cd21c4fcb711710e5799641859c9399329e2c6c28a2ab61061f48b2942746589c91a1f53102e87d2a462c4f88b294b33241ec2742fe658a917c17c5489b214218b718b1ec214cd05132452c50cbfae262a621652746299e19a4fc2a89f8551ec26c2aae226e17ca305515d4fc5199628a5954b1ae528b59690d75b4418b72ccbf))
(br 161
(k 8 22 0x52c939692f605d60c1fd272ceae94727219ea28b19453168f9371772b2555170cf16e26e5d94b2ce51cbb94f2e2554a08a7a5e22eb1831aba17b4c44c48d1525dca7a5a2e28f82fd8315b5146799f0a72bd2759425c594af3163341345ec1441fc5d49c9d25a418275172e264825c4d10a60833d652b58d09793f17b514939392749913104eac660c830ca2a6296ac94f24e5f45a5550cca4e53d6516c16d2d1af17f17d6355911659ca395329e2d29897117b5945ed551274b47f0cb14e58c579461a52d26354b25a2964b48d31d290bda4e47ca2829d272722f62eea29394c45153f45c12e2d22894e504ac8b30a34bc9909d17e2cccf0ac92e28a679271454b4b88b8a7216719a289454c44e4458cf2fa319414dcc5)
(k 7 15 0x93a622fe948d725a20c5ccad95524e24ea2816e6ca7e514a9afe658679532e2314a5a725043149398b2ce1bca78c917ea385ad4f16b176a29632a64c45152727e0af1972fccb1b231d4b1831965c5392829b812eacaf612e5389304d2a52f0352b4996334a2a962965397f2c653cb3a2e12732d1f))))
(br 141
(br 150
(k 8 19 0x2645e44cab65148786125c288a9a625a4598a5043d312d225c5298b2aa50c598a2b88134bb1462fc5286115d4cc4d430b422cc4cca933c27c2a62cd5922653c9909734ea295506913267846a626281c8bc91a0724b89934212e4bc9890f29e628c194a10f342b881fc9721ec18bf90f29e988c214a2a46e4c52cc2a45299e3184cc3fa9e09b0dea785994e1664b859996bb8bf2860999675dd4f17e50d1307f49c665450a7aaad085f9451ec49ca2b0a18b33229cab8bb53ca2ad22862548999e948d9)
(br 174
(br 148
(k 8 22 0x13647c22ccb43c609132923789d16648c4c82a42b87d43c15c5d8a71822cc48c5b5145247f2d223e35c898a707d3349914928c970b30a743c1665ed770ee54d4f1ae2a653c27d312921bd13246418654c2a3e2cc539920528832260b5690c25f451c9716628e6793a1a4a485983e8a51c4a90a513a91851ca521451d85131324085295313343244e8a51465f4918cd254bf051d591674cc288c2166548bf8fa0a531c998598cb14e87b2624e188ac8aa94ac28a7913316265691352922649708f87a294c10b314f62c53c41aee47c4c94912ea282dc539660c24285f8f62544b89910f2a46099a11f52c659132f6514cd889ace58cac818c87a96bb8a2a4e4cc316bb8bfa66a7841aa619697a6224e14a27d7f48c8d)
(k 8 18 0x3245d0cf21e20cad01e57110f33cad12e0ba18246931294234c90cf2545489a2b2234b69320935e44e4269690a248c498a91312948d12a2b46784a2f617464c8f97d09722c6319e0c599e3c88d0ae56864a1e30827c3089999e2dc5986795a304648ba8c60c61284a8cf15a1c818d8320c6f4995e47d03191a3a42b419e3c8d22624a81748329464820d3129e51c26a30a6646899a72bc8996d409760c3d8b3262bc9b514a0c6b889332a13e294610a2668538978f623e286878cb29429ca317612f2cc8f9430429065b45384fa2647c518cb4c44c453c83196b48564a79664bc9391f2aa1532fc29d4f13347c2fd930c18ba878898a72aa55ca5b5e29e47d2f4c45105f9330ae5f4510f617e4183f92eadae214724e5fa462862668792f14353c6351f146372658aca264c8c985657b1961bc4d9135f461c4ba6a1745282d91629650c9786f43c14f17c7116d64c32d0f0ae524be80f48b28cbf33c9d))
(br 154
(k 8 19 0x949822c64a420cc50e244c9916318a33c269132a4988c594a1525b59d08118d1131432ae31b0654d310ba294ad8b30c6a62604ad9555c425cadafa1961025f91314a678b898b5b429c4f8a31452cc20867a26294992742742624e95b12e13a3387d09d2a4630a2afa6283198218a27499089afa94843c1e5312b65389895b28c5b818c9d2d2314949662ec60b1a2f23264e9292948d0c518d4a44c48f96d64c5a4c697d2e25b462aee4bc6349914b13ead83098214b17c26440afa0de8799e5684f91f0fa31a31aad93212e948b68993045b45dd292cc134a18670fa2a4629294c4cd)
(br 162
(k 8 24 0x9908d0323649d0c093a3645903d8ca2485512912309760c67867899194aa85da524e82ed29614324555f4264690165830cf2cc5f93ab68248469b213233c329230d2b686132a1142a8c91c404c98d2cd6d0b359c9d18355433cd930a2fa328690aa3c833c518bb1324e9020631a72b24c93a4a4274810aa1946487a25260833c9d13236425c60a526549509d1765b443c4b9461e46089516e268019234b49234a49d19e16648d7d08d3142a8690f25b460b3a37e13ac581f1754a4a504c8cf0710f6c693a28c274bb16e2ce35ab68bf14a28c1299d09d0e4308b7684648c112a2522648d0b736433cc51231761462725b8bb25c35c274bf33c4a4c11290c23642646793a59afa3e85649d21e0c258cbe9913325a52905dafa678b3860a52c68a986797d2758f0918c149c5f4cf5ec264918cf314ad17f1326543c82eeb3a52252a9a3e3422cebb98526e2650f0be9634a498a9e2fccd)
(k 7 20 0x1435e55908d25ea094906c841604bc89788f92718ca193116d33c4c4a091f2d2524a394360c9d0a54a4302274cf1f40c5828b06d293ab68c56b43144a452d3113160c9d129304b6b1a14f274654cea526046856d23e5e4919490d7262c68b496324643d4309d2529384a44eae2978c52b429294afa19e614b38ad4e5550a5022ada17b2748d1696344284698a2541f4504bd93a52aaa13417119e524a0851275551745549c84e99e5a4adafaba8cd)))))
(br 99
(br 93
(k 6 14 0x6f08983593e35c418a253c97a62079106988be0f68b91f058c9b14917c2354547ca18a1a261bc6492f14320c28c4d9ae9184d89d113125092a188b0ad26c830954b42862b4832642aa2049d1bccf)
(br 165
(br 100
(k 5 7 0x26459466529294262468950a51cca70a7094917234a51842949d)
(br 148
(k 7 18 0x5645381169882292327eac90219e144712b427c690aa32a1a4850513042864ddad13a45c98893254830ad0d23042a88512a4c8a509d0852cc5140ce999454c49f92314e568ac82cd5d28a555312464fc2b56912629c5b83231a188ba8ac95a6085dc9893715d44c9a9454cc919a12948d0514ad5dc24a5a0d266411a4e8951849f899246294cd)
(k 8 23 0x1821331448b8c109f13326ccf2b42084fca713a4c85949d0498cf274990611a42144e9251749684e99a304b312d15a5b8cd82e2a79a718260c9b94a5a43d8b3594918b29374bc1ac48c6147c9f845d7726222e6087b16648c44ca1a7e27e4c8aaa3ebc8608a51666849311f0c11344c8a705689a9fb1a11313260c3194e0f625e9b86b1265989b05f27e48c92a2e21c9d2342342cd4f2fe59c9b89b8c8b06a18c1a3e06b1e44d85b0ca2664c94e87829d490825d45b8af1bc2742628987b22e43c9b95a26c9f80515c4ad13a9894e09b2b42b4a730413e43c9f95a45c9189b18353c5f0ad2261252b44ea8622c21ea1936678595431825b85943095a3342ce234214994cc9f89785687b4cc5d0cf4dc175232264e92d2cc83)))
(br 53
(k 7 17 0x25243c13116646ae659c8b93629d330bb8cd8cf16c9b28e1946486f15762c41a262e645d631ae47c4cc7b06322e18b1448b0b891645d9b18233c3043168b91a4d86688b0b321439b1a0cd136bda52a18458316b888722cb31ae29c4e5131134a553)
(br 189
(k 8 17 0xb31ec1eccf10f1331ed792521662ba22e468952664d88712608126c43c979812cc9d13e2ae1363d94a0b3274af1845e52d091966166999430ee2542662cc9d12a44ca18c115d2943f88313127c9b07f08d21e4d85713a5684da5a4284dcbf8f60a526c59a862622951314354c1bca289f2ba918a19232bccd09797d26642848cc092926a5546128a5690f2d20ae9682cd4f2861069985999e51c20c67a462624a52f11326225e2bcb32140f6a1a1e21e48c9b1aeae83d846a6627c254a512948c254af3348b)
(k 7 16 0x8793f19e998bb8cf11c4cc66a6e13a209a105f0f633c830b61062648b91f48c30467a5214f17347c9ba6620c35d7513327c45d0f1324684687f19e0f25188313e89857815c511132348f828a4656843cad2cc04ab2932051234918c9294564cf07906789a0ba9c95a2944285999a68428626b1a16c1352311723448c335430388950ce4690e0e267833d4316e418c24d851833c518f245c528b326c378c912320c27d132758b)))))
(br 148
(br 102
(k 8 18 0x3d89713a0b6468398b49270bd93a8ba8a55c2489790607f25d7d08d28a20d351454b543097127514235752a62d2968b4aba097a4a5154314549c831941064bc96a860b61fc9724e37820d4317f4944d8a484692a8f93748c4fc4b8419665ec8ba1e0921311843485f12e6585ba462b243ca28f65f8294bf2c61324e88d0ca29c5983482544e84190a5f94a17ebe8348ca0fa4c8328a72ce2d6598bf13646aba06510a22826d8b28621426eb48289522fc4d8852cc194c12352514f15a04d952aca7e5a4a285fd5d33a17ea288d2952d0b31630ad53cb394a29e4684c88d305354cc25c4181fc3b90625a52c9753c1572b4608395fc4b9af17f1949f13713a4d44c84194a578658ad15e3783d8988b32464284293a0fa5488d2fd13)
(br 150
(k 8 16 0x22ea782f2acaee5541791ad7732ca515925c5653730a29e5545d90f19ea28196a792f26e5295913333d690a78a797e9993714f32ca294b4fc26a9994550c514468ad1522863f8a51b29389b8b4af20be6784394525c25c991b214e3245798519e14a5f89210a28c5d8af051945254428a525c294ad17e2b82a49715e29c569451951301cc192342a4468d2294214468650b452c5ccb491312ea78732ba234aa899ab215920c469a92aa328fa1962b44d8a513252d2708d0af2b452957514b3)
(br 86
(k 8 24 0x3f89f90a1020cb13e4087b25e458b327e9989184fa6651827c295574ccc107316e48d27133196d08bb08b2a447c2142cc614cc5192327e0498a22049185922d691332a4608ca0e20c26648b5248d01fccb14e408679331950f05491a2ec9915e1762b89d0c98b314a45853cc592333633d135741821ec6706b2bc17c2bd25113274538b716c2264e86e262102898b3246458850cc8b60942145986e19c4dc91916274094c11942fe1dc5b117246a28e629e4c4a2a1ea5852c4592332649cb49022144e9360a52624587b13127428a308a52ba6084bc8b49ccb12313f15748c5b0613044bc372ec50c3f80b55d14f25eb29354cc2743f9236f43e860d3343c0f66591324615d952a483)
(br 70
(br 198
(k 7 18 0x22c2a531146166152988d61752a4a703d9523e9a928a26e4fc9184297e15d4cc9194315510a5fa62196b18988bf44c55527352062a28bd8e24e83286bad24c84cc65b0613a4c454943664264291991dc748e6262408ba8a93640d91953f23e43cc1)
(k 8 20 0x15504b92a2cc4ca8a1252d20c82d274208548aa12a2a4691130bb12ea28fa13a2b2d787d14a0aaa6247cb59672ee4e91324e5249f9535d412ec192709d364b484e8a51822edaf099a621544c8a529d451d2ce8286beb060862fc7b2d2398be98535a494b485d8134a51925dc3e9856746c8c1514348b4a62cc8aa88126e44ca78a28a594f2860f6bd8ba96944d9d17b16944ca535a4e85d8fade8528971793045e569163364294555790b60c8528e228e0836b54529e4cc898518cb4c41ed59062ca50f6ce833a35b16a285394f14648c89a6247c4d1991455a5252740a544c60af220c2ed631f42cc8994f23e5a4b585ba4e3643886b8c59664588982a48b565d112f0b344d7b09793f4cc899961b2226548d215427c4e91314e1324b8a31823654511314622c6b91f1f46507b1832cc9191f03291f60ccb1d21662963b859a8e17e5281ad4523e658458cb4c42cd6b66447cbb1cd5d))
(br 78
(k 8 20 0xd393743c2d8b36bc6ca9628e29c4da8648c970975f45544c4a3935204145594711464d47d24a0a39335143394f19630698b5e5655d0578a76bc338a367413cab8a38cb1230be51c3387d21e24c3fb3a26642b5e5297d2fc4189994312f28e9888fa46648ac94f1ad29ea284a81591ec830646507b2041ec598671362fc519371f57d0cb4c44cd350971961bc5f88a1575942286714627e3d9350ab97eaa85189a2fa928bf8ca0712a50f07f28a52c6c92ec685985992e4dc494cb2644fc27e41b1a2fa5f8a2aba648b98abafe52850c7b052aee2cd83021d455dccb0390cb1ed3118349c324988caceaf60418e25282f83d8a594964d5d0b61065756726a22c518fa0cb0f653ca514e28c2961eca508a32c51b3a26820d650af0bf9062bd651449ab1a12e2bc13ccf1bc204951594944d46519d0598e22145189b17c144518b322c9297e2ae28a678b314525d7d0a526251455d2332513)
(k 8 16 0x2bc89842af61fc8321e1bc5f8654bd9132ec3f90f25c6549b9135ac4dc8b0993242c6ab94929e564106ab89550c20d33192548205130a7a265f86538e0490e64aa922cc0e24b93229e44c304b320c13e10e4ba2643c8f8d716e2fd7f0bfae659ca78d705e53f2143f8b312a28cbf0b321e44da305b167146898de14b5e497294132bf94917f2fc4a9920e224614a8994920c0f83d06911c226528de0f64c8418b321e2fc1a4710b3294571231cc44c6513358c4ccc92a55d))))))
(br 155
(br 78
(k 8 22 0x993025b4988a08bb49452850c8994b5ac8f9310bd90e56d2351424a2883732c17c9b058cb34d4989236e41664c85f56509fa8a2ca44c872d2c68a21455ec4c55327ede8a508712f4c56d0a186e28a0dd134d414ea29132ea4d444c8768c10e44d6519a5f48514310f565250a98a90cb2269aa62494be8495432fa2d6b685399617e899661662145492e2ec528c6c18b18b49430c6aaead89ca8e4bca984bc8328659cad29e98816c87a9655d3513529448d490993344d5751135f4ac88792727e635255c43022ec511162fca38598832ae0a2378bf0b45ad4b0bf26c26ca507914a2f6878658b5a9619648c5992722621ea5af6133634a5b1e2822c8a20a52463789b292b883d88308348c898bf59c59c14320c512922a422d412625658d2fa1641323cb46226378a5a1e2fc32ca50756505f86e53c44c5d2da2940dccb4d448c48d5928e53c9994b26a28eb6a4a0c6a96418bf24628c5ad1327ccf)
(br 43
(k 8 19 0x13e2bc598a5514bc8918af17d1ec16cbb1662942949f05f90a4daca09f514878a54d4192998830a3106264a2a860f62a433c9b2fc33caf0831365d86283095259859898a8665831831a8633cd0899196528b894329e4d431553052ad24c45eccf59428c5284a14a21422cc50f2086214950fd134b432c1342ec8707f33c7490607708b16c391821cc548850392ec48cb88cf072268459d20b30e47b03932c79139152328418919161164f89b14a43c610458bb20c5198a5681064c95326a62887266226bc8a533422cd9)
(br 108
(k 3 5 0x528be8bf23492881)
(br 50
(k 7 15 0x68c1fc5389a26a25a3d83f8a713547c4d56c1eda104a18229c1825384b1354b0cd09f5e4134cf22c4cc53ca1b022b622d312961525f4c0816d4b44c96a6a14b26a53c93a5a11a988ad282d68c0aea34625c2889f14e12e518af5142464399a628ba9592da11a12a56a8a3340f6b89790a71664385499e968c225a0c219a5657975ccb)
(k 8 16 0x608264c5053b0626467aca0fa9aafa2940cf5944c4a2a6619e9a8f2264578c504a95e2ec4590614e2ec3f91a568938c698a92815e262418990cf49d65028a6228a3d98a19e2bca38995e54329e56452c749961430fa528b29834c4594cf0c1a6233cc504bb069f89f8c512e33d8d44c214214ac8d2aca3096919e99a5a31a5b42ec59846a5a5b41e85d05d9323e8722b412a2625688721e27c4297d594a70bb33456c15a2d8568f65389299622c48cbb0fa14627c5691a10e6689a1d203e81ab6874a5ab287b28212a1c84aafa6784b53314314b4cc59d451812ea988a2a46b284594b19664c9fa1e16d25a9994516d48cbe8a5a924d5a119a3082b48d0a79635ac146a28a70f6adafa15a5d8b2a960b2a66beaea246668b3846a8a2b4b8a4a0995149f866ac6235350ac94f5ac4fca983da8615a45ab628a5c54b0832ed2d31473)))))
(br 162
(br 57
(k 7 19 0x418458f209a60c8b91a5683c99a324184518fa0f24086792a2965289905991a1c82884c8b312e13217c950942b4690251141845687b1546484a98208b20c5f8c929412e4a8b31821c8408a517625c6085292d1f44d0870fe4cc28e5188b62c25c608c229629898976468a3856b2a2825b452cbf45d2359419625cb31761ac62cbf0a348c9d0b312e47c8784b8c621c17c20cb30f613a28c8d4cc265230919666786797e628528bf16629cd9)
(br 50
(k 7 16 0x14623420c388ad11a0b653813e2d932144b30510ec1444c8cf12c52d1f09910e48c6b2741324e8d722c25c9c828c310973348d0832b42484c8ad146288c90ad20419c56899274c50ad10f2744b84a9821c43c84b9170ce3044586296e2b48d19211a408c219a2b4518951320f62cc5a49919e4e99613a28c918cf1661f4d9)
(br 108
(k 5 10 0x5385184394f2342262b68b94648cbf12e0f65993a2dc204a5)
(br 78
(k 8 17 0x2895a1ec1ec12e24e53b064d54321e18a8f93251c0f6c185785da6a4c8b31354c51309c9324949391f0995dc989830f6a5811a988be14e5984c92e294cb0810299664c85f19628c14d310a31ec0f8a511323eab8d3976226438c623e15e0f629c6292e0af1ed311255644e45ed255a425c539774fc674a550c6fcad88f90e2f6c58ada964e53313321e20c5f94b0bf5ed530ada96a38988cb2b20b22ca989675a44c4ac85da6aad85286b26c49c9c93514aa5a268b83351f0438af45c4bafa2fe9288b93222e0be57a2614a4d8579662ae56cbf11691802d59cbe8338be13e3e87f2cc4082f9361965184c9763c85d90f25c25ca500671445b2cda70ad5fc2b54308b96750c879571ec44c9b11609217c4592511752c938aba465d85999617b2ce3894a4182d8a09460710de48c93892528388c218b2ae3888b2fa288452fccf)
(k 8 19 0xfa2552d15e67425c44c99943254ae8c799e58c4b48705f31404a3e93218a10e264308fabe84197d30460c20cc16756507a1062bc59c4e429c60a962ed170e222c0f22f88b21e47c8704390647c878de1764caca568262268990aa47d65020cad2ec5788b0af264608610b433d5d08a1065283d6d41821065d89705dafa2b4c50e28b85daba4682ed1712303911610e33c4d1463c85d91a1460c85954b17608a67982568970c10c12b45f8fa11a302568af3158d)))))
(br 169
(br 57
(k 7 15 0x8f93f1465949a8989234e45a52d24e24e24e659712d21ec8b8fe0632fc27493ab61714c52d159314565670b390a5fc458cb296b282fab8ab632d4f0872ca274262669671162e8c52fa5d4a4a3e0cb264ad94b19a9a8d74cc2fc9186f36422c53d4316d52d0f)
(br 78
(k 8 27 0x429692ae988ba1bca5857a3e2865fcc895b64c878a3ab2ae8574a723e438538a599624ea191f18c2669caea5f462c98ada52443c938a755426218c879571334bc91aba5d4a488716d5557b098aaa62862d5d2ee604144852965644385ed7f0cd4fcb3a62262b694944c0faac8a18f65942b2b88ca2caba887a821596e56d23e524990b30cd11f52c2f616ccd56c87947574575750ae8cd29ccc949133504cb066aba0be43853932ce856c93a8e44d6d15d2ec32c5b571555a7066a7e9a8988175312264e45d8998991762cc4b84c94a66852d312b2c984c82d92e45817d132664390f57444ca786f31629e5990f2ce47c6282887b29647c8789721cce899282d68a48b4a265657d0b4a724bc9384fcb34cd75133226b6844d4317e55c8f90f29614a2cd334d432c979435545eca791f139296658938aca86ad8bb18d831550aca9644c5f14b2aa5f44919d23e50489aea59c5950f19a25e29ca09135b517)
(k 7 19 0xaa83182b53521c4caba226be8518850613044c8ba22e21eae91a22615a26644c47dad0c6988458ba52caaae21f42b44cd4b22648c4b89521c48c991330635c444c8713252d2d03c9232b446b3a131214a591f45c48c45cc15f5650690bf09729d2d0fa2ec5789888b851234ad0991134b535314234d9)))
(k 8 17 0x538b319e20c87a8652450ccb08ba9e928b49175642c69a99a3264fcbb94f116978564ab95d50d5b1415b415924ab88990fa5981945d0a25645f91724a1f53f15d1362b23e99e24ab68599a730607960c8ba7e2fc0f6ac8950ca1045ec7d33c64b5e1665dc3d859aca49420ccf3153314908b20c5d8a193656c214bf099af6b689ca3e918b68aeaee45c4cd4f12e55c33ca78d39669c83f8bb94f2ce9a81f5bd56cab9494fc4d4b6a4a09f8cf4cd5d564594ad8872da33c2b2525574945953948d13))))))))
(br 161
(br 107
(k 8 18 0x2da2da5687615c4a88d0b129a0d215a1d826cad15c2ec518972c56d16d234b2a922c649ca28e60d2234c114a0fe27e8789f25e4c82b433d2d29a234d487d5e4a28ca1614b422a1743c8c115c368655343048d1611cc2642695511a3e815c398da1744694d5248912d0ad25aca82494a948ab94d057634b29290991f4634568ca24e534a29292345856d5641744682683b91aa284a8fa28a1ec4494d10a6a4588a75f44ec28c5d8711f59508b11a10a264651490ae46c208f21f4ad06926e4a44c94a8f82ae3285850f4b4b196f1272b62ed5915b246398b693b5253710f24e4dd4508d4a531)
(br 115
(br 101
(k 7 18 0x3160ce2a43f8978a924a234972742949b09c89f8fe4e8a912e5184689d0f6152c684e88d29a5281a4a51026789a2ca2365498213a13a5285111a29a549310f65f822e9995230830654a621ec4e8c107333c4d87207307a25ca307230414a4e9521523d91210f274338971332a4b310f0732de46c9d0a55841fd53166bc83d93329a0a23f8890a92cc678971361392244b9469484a4970da2948d887aca5e4b7)
(br 141
(k 7 12 0x9b04ba2629a4d8d1949182318c71bc152248b10b10cc528ee09718226a5289b0c15f57f1462dc7f0528ee2789a89896d45c5b4bf93129259c5fd5348c9991f43c0c25e4648548cd254628f62c44e84688b946274b3851294bf)
(br 77
(k 7 16 0xab8a528a28c7f2724840fe94a6e18c4a48bb5e2ce25c5bade07b0ee94a4610d45c28c528f62dc1b5291690ae234990c613a59941051a524e4448a08ae63a3e09d28a8b88b98e5244ca1e0a31ec9b88113a22e5297e0370a525c710da0471b4a31320a525c5f90a04728cc70992cccf)
(br 61
(k 8 19 0x31a27e2a537131604cc95d0cf2ce4dd5702a57d2744dd5716eb08ab87727e409391394345f44d56724a3345ba8a0a0ace679251525f41dc388c524a4c8aea9a25e6690f5ac94844c9d1690ce948950b333c44c8127e09d2cc9491310223e8b8668eec58c5898ad286848d6709d43c8f9171cc2748f8a531c9ba9618a0a92cc05e1d95e0fc2cc1d99e25c9d0b72043f8a297e31633c3f857afe16697a521452821ad2f43448c1d85f8fe33c4a48694b2aebb96744c4fc4a48697e1529785996e43c1f1af0892cc2945b84720c5f84ba524345713f15e4945f8a50951fc2394b1469b82fe9796645c4a8a314a4dcc70429462a43089312e334678a51dd7b)
(k 8 19 0x5b929182598a6a8216e5f93712525e28a9193127e4dc8b8bf03f06347c3f8a516e23e5984195e146978b897ead82645b8af18e1bc2cc6326ea591714614652c7722620d830af0c7214b187f14b5144b8cd2ba28c52d335342dc6651317e94820c1fd2f56c2b697afe4fca7857a2614a5f84bad643d7b16c31c4e4428af27e1dc274bf296ad812c338e2498578528679465bc6694b56d8b0a520c0c656c851822bc629661260e25287f0ad90a324948992bc214a319abd84c867892a9a518af0ee10a5985518ab585992f0bcab68f97b2dc6b)))))
(br 100
(br 116
(k 5 11 0x5d84ba3e1063f85316e12e5385d85392e22c4293f1bc29c9907f2cc1cc4589729425cbf)
(br 134
(br 61
(k 7 16 0x116296989632aa2ce48435807e45adea59412aa242a3a9a4bc274628891441528982a91658c990c607e60cbb85701d58c97afa0e212f1c45a49d4a42fc7f18a152288458c60ee18a9f8af18e1fc99124144b705852d236b78629372524c52f0c715eaa8b38c712e3f89c8bba8a4851f1772724c49691b1632ba97a820e6314514652fd3b)
(k 8 22 0xd60fe5388b0a707d25c832743b829ca54a429c294550ca13ab681dca72bc8902ca8a1ac458bb3140d6948891655145b4c514e294b304b96213e5998d0d2264314550468bb25c2721b4972c459a8a0834ecb38bb0fe22c2349313e0d457b0212e3e8b48a211625ca90974fc2c42c5670a709a2263086b26e5c53b035a9616c4c9455940d616ca74a4162368a7acaa094a0aa02d98e5394a0d23296d162448e24c42b65349886f1521944e93f0a22ec3994e1dc2ce14d3153b25c4593f1c4534988d6055262538cdb065cc29c5d89dada22d370a71945b46b22456c9b844a265284586b2820d65397e51825c9f8651c41c4c394b0c61fc4194e0d45f8510972cc5141fcc52642cc368fa1662641a48d06a4ec4b9525b88f8bf0fe4fc1ac3189995228c3f84c83691a5383e8a50a900e4195e4e831831851294c18538632343e8a69520a52744b932b284b8a91325985993108d0fa22ca54a4cb))
(br 137
(br 150
(k 7 18 0x16648c15e31ca6ade2649d9a74dc29d7737e18e1663066395e4edaf23619f2de638aba361dc5393e13e13e63859a365357f05794d31d4f0c74fc4ec5f4c991b15cbf04a8c38fa6759516f0a903d1f4af13e5282ec6f5140fa14a389451244488d2fd29)
(k 8 19 0x1172de5acb09310198c69351244d48b2760fabe93ab4856d695b4294082b68b094a4c49d09d262329530be93a5fa9a1350b7a6ab6a9611f52c9493b2624854d31c0bc882c08548971a4534a509f4c45f47d5a4c2a3629a0b145d6d0a6ad6a584a56930629622d4d30ac898d04689d4e45d96d296bea8a2d218e1774d4ad93a5858d30a11a23ea297916f614bb8a2966be85a57d18e2d2a2adac38c688d2961662964ed695142c29a9855b446c1ed454c42f65bd310a2b0651daf2fa13ab489959428a4ca7e36629424eb88bf23ecc98114631c5953f0b68deb484e86f37ea286a5452e20deb59b35bc1165f8af51c26628c1dad62ec9f2a61615bc8f96b2da4c446d714ed4d4dc0caa28265652746392909bada0e2a292127e1451c44e8f623e238b4952a68ab8518ca31c5d1651f42cc6389f8ee25c194bf23523))
(br 152
(k 8 17 0xa508789ab289b8e68b0ada54865274274890b2ada5752709d26e2eca598a152314b70b70951ed450c505798a1bc458a21e41e48d12d1474cc5795219646c968fe18a28c9f13713314546cbf0cb49c3f8b795e152918a29235fc4b54f0fc1cc0fc26a3631c2fc2d2dd4d04916143cd484b410a2496f64d3726646c32c25d7b0f646d0f60c53c9b92754c2eca587b23632d4d041a662548d90f0bf34e9b8999460ae1061f4a915e6583d88e2b60e6658c751c3591604d3068d8c70fa5b8c61960a768c282539575bc18c5fa1e1462de3694114f1fc5250f32d1b10f31c2928d8c748c4552f15b19b55c43d492ce54cb88cab4e26a2ae4556f13519687b1a614092ab8528c7584ad9534b43145bd1b53497a6e9d88d82724e8a28e645463adab4829d0f0975158d1535cc0bf46d3550446d4d14548d17165013537274a5b1a145236254538cb6c54d1452d21942e25a4a2b1a52c8b91a535350a345529)
(k 8 17 0xb4a8a48c265812760a70ed1b1272941320ae12a264a4b2a9485f8b346d7d1f45142344a4b35f4264468852aa49c8908d0b44dc6587a1345f45d24614b514ca9271b48a8ca0af0c75243ea7649c4ec2bc7d51423571052a7214531cbc91a1f4995742cc1461668d8d20f41529b89a1b46506512429ca5093aee1969b8ae14eb08524cd8c0a6e5cd3b2ee53d531834a44dc3284b8bb2526141ed2329636a8a08d514b193b13b5249b98ea68aa818d611f45488d1551741f44685a10f132538b199614e5f85387d53ca504c87b604c508b0fa0fa4547f0cb07f29ca50bf3141f452a9eca822ccb0cb29442a4e08793228ca717e063116ca92f2a65848b9961494ec8b91a1461ecc55149d)))))
(br 95
(br 134
(k 8 20 0xc51944e432832a9a15298a6611218a2dc692e22756916913aa284a4909062bca288b2761062a45307f494b882bcb6971214515252741a4b892128a0e44a5a532c46d8b5544cc5487f14b276c58295330fe4e8c5a423145191a23652c6289ca665a49d8cd5f44e44a45dd310b3aee45c9290622ebd94527ea593b1332f65542dc5349c22e9998a4848fae610616945d3116949490845c534ec2bc62a3e22e34a98a66a083191327e5c4938594b0a265545196927e10616e3fa4e948514939666793b1134842a51b4b42a42a4cb0cb234194852762ca969551d21710dba7e18cbd8fe379a716b27c564cf05347f242a392730e2d24fc9098d5644c52d1475542a4536c46c45192d4ec224ac8e95142b15506f27e928cd0cb23628da713e2ca678c1b262369d81f95ecb8ac93b13b4a44b49b0518b20e49991a11a628b115523654cb594b0f64ec891d22286288d9392a652d5914d4ec4eccd5f537)
(br 116
(k 5 12 0x33405b52c27d570a732d310cd2964856d4dca784a54b45ca28ab9214ec5151f)
(br 137
(br 150
(k 7 16 0x9c8cf2d20de0d2bb88913e0c69c8cf20412a3484e49394b0712144913b0cc9994a162be8cd4a44cc3e9b71064684e467902224c509702b25224c05a49a7210a2294a5f41464496925227c3c8a506f2bc951792d21a4c50b14945712913716d13715d3b0663349288a2763c95208513b25cb113e28c5e428c970c208e08c8925422412cb12a4534a28cd4a42a46599e09f1a44088da721165494531465)
(k 8 20 0x1335dc5ecb485ed2509d5c45f46689d2de9aaee948999295842245a4494b2a9a29abca525b44a56145c56cb4a8a03893aa28548cb4cccf23632632c55c5353f1575157b17b22c22c22c7b62c5342a48b46c08b09c15c970f6a685154b2c25b4ac9292ca5993916952429a998b4a8ac282499e4856b0999165949099351c49c65846a725f490aa62d21695bcc19312d654d4d4ec46c46d7909f19ab48a927e4a4a5a6a9b89d84e9162721ec1125341952922c4d8459021ec1f4571c5450a482a451274514b317d28a28d2922c56c7b07b45d5703293a16928c329160e29d82890a169534668f613a3c83c87b0ba214338629464d842862946be8920712764e93748523))
(br 146
(k 8 15 0xa308343c99ab24ecb68cb05a15e18343c9d9235a56f0791123884e94d05488d214274548cb08c08caca4615960c4fd5b2cc830c1ad22d652d590a951d331710632742a54d19a1a4af0a30a31a4ac8968ae2742248509695228e6694b24e3898a9b82a53105a26233569266565890a313a0e222425a628d20a3274629172345b4b10af0f229ad20052ae4e84e8f23355951415748c87ab249c0a232cbd93a2c462a8a069514cd131535490a30e210a524a59450d2c689504ead2152ac91529ea6829a5b87b0fe468850650fe5484a8920a24e99a28a1042a45bd4527434afa2d25345491555529)
(br 152
(br 101
(k 7 16 0x62c4ec67a5a1e4a089cb4a34aae85948114a6684b8cd0892948d0398570950fa5294111a27666a6e34a9495217f24e5bd372ba61cb994529615296a9a0bd94b1364dc5054712e46826c4690652ada0d42e8811412540f43f8631f42a4ce818c590d6b687d1e49d)
(br 91
(k 6 10 0x3288d9524a4668408510f64684b98a27212e3488d1522fe5b5792524a81cd5308d16d4b51b2fe2464cd290a434ab694d25a314a706694d46c46c7d25251549)
(k 8 16 0x2768d95313b4b45352308ba3629cb6a1e11b43d6f0b351411aa4a522765fc37e2882d1bc31487ade0261162490f0fc1bca692931a14429a528b15b457099a5a67a6e11645c9480332a5415ed1b09485b59c9d8cd1169b8968c689ba5a6fcc58fe1e4490bd8fed8893a9648c2745053b04933c408630fe08b0dc33c5c4579614ed2d1832763f8cd4dc18c5b2522524d51755c51c2f629acdafe0f223496b7e4fd372525dc8ba661490a28d86311b33c409471791712829d8a493b51ca59594dc4b4b69595848ba1e4281f49524609546d4928a4a425ab78879524fc1944a91a9b82b84a8ca1cca99455b42da1488a8ad9122a4952525282553710f12a0b622d37144529232740174b42242891a9b89692a29c26e5051b11a4b4a2a9a0952249d314a3)))
(k 8 19 0x9a92115b55429e9a82bc5193a2dc3d87109d29c07d912b652555674295650552764a4a48288c51234dc5958b2665247d13b1a57d1392c22924e53b1654a4cd18304091627422a57aa627d3b09da6ac0aba05b94aaa8c58b8a92574525214ec4eccd24652c99a9a31a093674ae88915d31aa489d8f24e83193b2523e8234ce93a25c4fd0f26e0651cd8d28c2347b08d2dc484a595d1232745984ec919464fd3709d29d7d0c8ad248d4d1390f24a4c29493344a49d8a514d18c62d172a665a8a15352431454c9da925758d129484524aaa8a2dc6344ed215044dd331375cc29a9995b52d27))))))
(br 135
(br 146
(k 8 18 0x53c9724627c0b8af622c1924626d592d6be85a55945c2cc9fac62e2988b685492e0a75657d15945c4c5230af2da59b320195648a84bca75bd8b0ac9365ac59d6f1962cccf1ad0b109d2e266b2a09b274a5afa0a42741964eb4e48c8b9711021cc8d04b93a15c25cb114b204399123125258d0b14b45bc45d4b08126cb598aa28a094b25e51cc19572aa2d2678b384dada2960c6979635a5310aaad252d450cd93a51cb58ad19a19e5894b56537044b1a11a5ec29d4b1364e8598792c451c1364e89911215c589471e51706b1bc29c13e4c93a26c275171711341c43192f2c48322a2920d63189b33cc7)
(br 143
(k 7 16 0x13326e0a2b2245460c97282234cead25e4b5932524132a589b48c30a4dd452d63188a8bc8bca9214a4549d24214a388d611a9b81826689d504388a511a538be9a30a988529ccd09f5744592e056a2a4589d2c265a761325948a9212aa0de26e1e8a28e22de26c5719613e52a762cd63)
(br 139
(k 5 10 0x18d1128d83c94e14e6396511b14e584585650c7236b693615246ccb0892da31c54a2a09d5a545)
(k 8 23 0x812555d1835b460db908d5145b5470a928e31d2d18a26e2dab2822c578974dcb784dc83137194b7b4a5145ec20c5799628c9d0cb0ec1ec5308316ed18c760c0f632c5bb06538bd96d19635856453a6ecd82bad38978af32c5bb0627c8d96626e38e32d7b51c3329b936318d784b8548ab91658c830428c120c9f2b29b8418bc93718a2556930a12e8a85c53712e28c55c9f4b4b6b4604dca925d7b14626e57841b4626e4f93a1065b46b14f32e2c29b95931c18e6248318d4dca38b4ae230eac8234c71ad490a308b1355e45c5375a42749b91a2f6a0845a5a2f246da332c6a452414c9d26ea089ba2a4d4a74ec4b4ab8288cb966b88b8ade1ac20d450855fc4da4614a574574a2965162315690cb0cb5043c8a31690c55046f0cb0f22893a0ac96928a2ba919361e8512b418cac8c519457410a295372245489d8cb114106bc8f2968658a507f4dc548c712f27c4d91b2cccf))))
(br 145
(br 65
(k 8 19 0x2520a92d25c496a766249494b5bcbf8ab865d575fcaeab20638ad4ed5709d2b23684da964b4cf27e08b3140e64fa522744484f9661365d8b113729a27c288de29a634b785ed7f0ee9495e13a1664c89495a4b41b4c118a67a8a2962e226e54c6395e65cdf8a206c16813a6944494d5c49c8a2b7851427d255a424a4f98529ad285146f13c152b495e948b784e94d15eae863a5a9d84a48d93e8b815a6393667a624840fc2423d93a052d6f1022789214a4589709b1662d82cc60a96a292127e4f86714b0528a22ec168428f61b41fade378568b11364fc5998e11626e3283784e56c4e8124c288128a378a993a2f69b82795308e1fade0f62740fc6510255c9bafe00b83f52c6b1164f8be86545c16cc72bc2ec2745a4bb10a2485524e09e4d85d8260511942b48104f2742745289b5b46d16f28a5f496a420aea763894b22e4fcb38b30ca6399e898275251452646789898e28aa9898a6e4852f)
(k 8 17 0x316898c584989d2cc8527605c4d826d133140cea584e90a26c9918e4f8b714508918228a59845a5228a4d93727c2cc3996e0ee63a4a23631c5185316e16e46c9b13e378639371329784f827c81035b024ea261465c42755709f0e6278458518e23287b51427c3b91727624a5998e2e222d2f0c1166166a299a0a2a5256cae957152265af07b314b713b0b75146f1132ae514378471452cd7747c4fc67892827c4da4a1c5452363b8548c525e26c4a49f08516e4bd3127e598cf862ade4bc9f94622a1620b31cc2baad93b19413c9b099275990ad9463da8a276bb83149b10a264cd47c1165985309f0ae0e427c6507113c4d86f14514529632a3e4fc5b0af0cf0652bc47c571023886704f2143793f1b414c1623889d18a11c5d8a51b44d8f613613e4087b0ada8a8f93f28d1309d0b7a9a4d9451661dc9b93f48497))
(br 150
(br 70
(k 8 17 0x4a4549331322f6938318a9a9a152428bc8635bc5353b1691691fdaf4c40b31fd2767c22418ca68a38fe9b9271329289b87f1314cce9129133252868c72762768d89e30e1771947f29618a4b84198b29c4a5af16f07f6bc4f0830a55bcc713218a1fd9f0a5906106d7b4e8989d983027a524ed0d24a3a453411225c519251fca5aee8984291b09e09ea2a4e09b4cc6591b51c1124184498a21a2a49894a36e4b98b1bd4f12724a15549d0d18e2a649c868c74c421a98a6616b49486a8a13718e1f81943f1bcbb8a2a1a89a7e0653344c42a474aca288749122763352913f2642243a4b33144a41ac599311a45949da1a0e24494a0ee2cc9727c37624256d255a4d28a79692cc5a5370b10d1a9e4ed296643c8b49252a52f)
(k 8 19 0x19a4844283f8a30cf264b112a294146bc8d2162978518cb224265a924a2ca2c407b15529a38962928929320b1264c526a0b156c5296126a51ca9ada9b94f2360c54ec679714c56912526221a1944dc4fa621328d8fe548b88bca7613719ecf969435391271995ec518b8a76276908cd2d29484f9370de1fc9f8b72fa0fe669d21324944ec2943e8991122a50d33c26c2a4c51bc0b53f11b27c0b46149da5227c678a92bc3f86585d8c516c4d82d96218a538314cf0532646d0b11fc1a4388679325284c89f28c8114d26e07913215e388a74ec6d1a314f4ec5b065a763f82c45b3342648b13e19a598a905398a518ca19e4fc4fc831210ec4f83f94a0f65789d94615e2385b029a763144a97613b33c2c4528a90fe16c451674fc31854a4a5f49b0a922c2941c4af1526581f49918a2c4b315d13))
(br 102
(k 7 16 0xc50692342ec9f86f144314650af2dec888a83c8de5145a4379620de268589662bc24e5789b69c1bcbb0b111a9789d98a368115635a72c26586f23e56c4d92f2763f8b483fa2aa381293e2fe2945393b1762c41664f859a8a8f8628712bc11a368cb136524628850fe27c6f0b8a8a4a49d9154bc5b)
(br 134
(k 7 16 0x1210772bc9891b1690aaa422d29c94d6c45ad7d2622629791612722c8d94725e4857b0a689922c22ce95143f8679461990e451d6d1454bc504b699e5349484c92f29c484e90cc17165d2f23e534b78978cb33ccd86296d145242ac8b114556c8fad6282c685ed2f4a4a3a4a1812822645f56329a51c58d1b564988c688951428ca91274a53b)
(br 166
(k 8 17 0x8d827ec197d1455ac3316c236b39462363f83fb262ec09f134628cf0cf1fca285b46c8a84fa4e9d827c5984a2bc8b03f93f49c749292965bcac86449d15b5654512745414e2ec2348916f2c54522ab486294651d250a293e0fc2b86f06f18c4d84e91a27646c8a93f24a3f808c9d0af0655145307f07c234bb22a128a30f44c4ac8199b124a22d2729604ca3ecca8a4544fc3a4a495547c162379455bca38cf1e4262bd93b28a3086291f1674ec8d95328e3a4899550821a446d6d125564949155a46d)
(k 8 19 0x9d08d4c452414a9d93a0fe988c19534fc2354b4d4314a302d93a5a5650b293a294349590fa36892b0a24e23e9d94730633cac8e95542762648d2aa56474a8a45449c749550fe4543283a4b491515c329931f41b4a2a620da4d4aa92728a9d89d96f2341625646d08d3148a89f28e9285888aa4a978555832ce56ca38ca89f5bd1b07f2364e4a28525832b251ca992f5a48a818c6d2762a63f85b13e2f642a6213b19e05a979535a48aa424eada28a32c2b214e9091527e07f1e40ca8a4e84c8aa13a1682cc9904193a2c8ac98a1e8ac85b545274891524a5251d209f23e4849d2528984d91b1a41134fc5151f0fc3a45993e23e524748c11bc2c6a5832a8a978aa94924a28aac9133148d0a30a489f4eca99131368f8b31760aeb388b1134a4678e91f57d)))))))))))
(br 147
(br 95
(br 101
(k 7 15 0x34a998a7a3614a33c28a98832a1a2d898898a1a21aa68cf4ccad88ba9e25254c89a922665152552c2ce5b94b2ee5c51f05b87f21a4ed7b33e5244ed1f08d17132452a8a3649084682da9692aaa1332a409c2a53b69c25ccf14e2bd3710d08915e989251523652d)
(k 8 18 0x90822454a4a4a56b2a62b633ca2a6653ca482661f92528ab5a6e0a62b63f8a6a768d89b93319c52c0a6a8aa59665cc62ae22664b439022cb319a29c62ae20e467a6e12e0b6a58a689894845a8a918998a5a262264e8195134dc44d1708b4a45c51b14a48ca4afe2526b8bf88d8b652c1fc9ba2607e4dd3314b19c1fc3284d8529670feb5a662f621ab3a3622da514b05b19c27c33a6e09f0ce2349d8af1523288da2abd83393b14914f5ec899372ce8d8fe10d17f4a4a98c914b64c22d374cc8d87eb8889839b4a9083f859c378fe152868bda2647d1b07f26c2764e90d4844546b11752c531291294c52305398a4ecd08410298b6588a936485014e94a96262a4a66266bd95b0a2a829d846aaa4b45ec5fca2a961b2ada4623e25a37e8b93b296b39231b28d89994125a45d4f081266928d78428a752cb683256d4b4928a9434b7))
(br 100
(k 8 19 0x13329e28a28aa58a5b1a4cc5b53732c52c8d83fa6e428388b309d83e94a4e8a5a8a07f2749ba666584dccb15c5b89da521660da2cc428a90de27c538538a91fd4d0fa09929c9d1455751b47c21465a5a16729c09929d6b2ce14e8d92f2e69d83892f19c29d4f12f08b4dd330c189d94eb597f13746d1f0832dc2645b95509925c968af2cc12e29cb694a1fc4584b96e2cc296529332bc28a9b92129a4a43f9320611b425c8d4b44cca932d0d0b725e5152314f07f2cc32d3f0de47c539d213e2b65791b2462ce27e26257af61962491b17609329a248a48c2d483798d176d889b8af25a1bc8b0b327ecf8c6865a1ab9857a46368b38af12e13e459311832f654c499176442bcb330e5cc13e98a5a296ad84ea7e11691a8a2d647ca78c78af16647ca7a965cc19d5b4cc4fc9188b48513)
(br 75
(br 108
(k 3 3 0x1361ae9d923)
(br 63
(k 6 13 0x16e8694926247ca089d029a7616733e56cbd95229ccb4dc13e2cd3713b25296a8a26e25865aa612d3349295b44c17b3061cd6d4dc33d3b13727626eb397f6344dc8f8cb29ea089d93122627644c658b35ed2d09f2dd1b)
(k 8 20 0x19e1bc4492927e3a41d2cc83152d44c4b51b6441c4434310a4494ad80218a0c4650898ae1cc8691b6940d2cc91a24aa095511f13f0fc278cf1e40e28991b0af27e9ba461326b84c8e924a4ec8689482991b1969b8e916e3085b8e9064185c914913b1944a44343e8c514a0c9311d29689789f235990a6a3654c2353748c24a36245a264ec4b50d2464c474b0226221a8d9231d2aa874a8226e12d2966593b2bc26e6591553c4a49ba7e1e44340e51333c1e45253755446c9da5e0ca5b45b89b1664552312d5046d06d1326baf62262fec895529253c5650d2965048f8cb1d259c928645131832468d93b13f11f46c679232644ec8f96f32c334d098216274a6e2aa5b84a5b10f212359453cb118a2bc1c44ca52cc8748c20b726444c868aa3345285891a12f264c55652d514226c988b06091a4bd3b027c8d56d2516d5544dd4129a2262de45a462dd21)))
(k 8 18 0x7f09b09f1b28da6e04fa6e26e19a361acc10b7a6e3653b08689259d4f14531a8f82493723e5d82945994f19e27d3728a54c46d0d25e4593113b0cf16f4ed372620de0c4204204e912f0da3284ca1a22446c7910d2ec54af60654dc8695b2a61129d8bd8949662944498d46c1b4811fc8d094a362480ca4c93f14a44c434691124693115e3a4185295146ca5a21a5149b94d48499841852c9f17616d27c8d44c4dcaf16e33c9784f88d8b720c6f08d16744c44cb11522dc358f211b1bc5b97f08da6e4f93f26c2bc8d8b725e13644c8d56c0852665149f0834a53127e2bc679660b34dc4f92f35d23))))
(br 154
(br 137
(br 115
(k 6 11 0x428515af1624e8a514e296514675290cb2cc528a7a2e468b88d799eae82bc5f8f6304cd1290a91695bc5fa362522a49b8ca1123585198ea684693328e33c31d4d09d334a99370bf46d6d)
(br 150
(k 8 17 0xbf91a4fcb394f2c212904fa523e8c51249f96d3245bcbf11b29a29a324534bf2ba3d83da7e176a784b93f0e45348d89e14f4dd6d13f3a45dd5b0b49291f45d8c519a3a456a8a2b85a5290a7a525489496f5149c853c5987d25c6288d0349694dd815e47485882d0fa4a45685d5841469b845c9726e21d6911b29653ca914b4e56d1941ac5984f94f167166a691a13e3c8599060d69f89f9d233cc70a78fa18a9b8b8ace29c23459c9705797e628a764425d611670d4534bb87f19e2fca783eac22389d9170894a46b0ad3a481)
(k 8 16 0x23419d4505b2f6584a6a362965159b1525bc19e8d89d96908d59c46d7d5bca994f28c2a47f0cb3069f82b8a293a09913aa9afa90828c3fa9a5145489d8a92a633498ad229a9f92125213a26e2d21949ca522d91b0c50792745993105b1ed4552cbf02953131c31c4ea5246c23427531514262a28fa2da53429aa292922456c7b4cc11228a5b4650654c4224988f24e8a911b1a42247109d2942a829cc708b1523280f698b1a28a3293a352be8e909f2fe13a5fada46831a3d97d22e19c9d13f26452d290e213e5f51b1f5690628518c71354d14d2742a45343291a0e931d4b0c71462949d6343e84e8c529e908b494d2c213a98a8a2625a56d4dcc9)))
(br 116
(k 7 16 0x2ae98846aaa514b794711b4ecbf1964fca791714547c928152988a52342e8529573343354529e4ec4eca2a9a2de11b234908e61242a45729a31c52d255b418a468cd08d2a44b8194995152d14f2b53705b48d0ee1ac8f9460e65284694e2da4c852aba11a4c44dca528aa684b8a51f4c9)
(br 141
(br 150
(k 1 1 0x14d)
(br 143
(k 8 19 0x9a4b829a9dade9b84b84b8146a492e9da6e3e825c7d16c2344b94918aaa8528c109bade1f49795325c6f05d8fa292b78cd1e40971f4ad89d15a294669572629b9522f254c0beb48bb1663e8315692a45a4a4ade1492764a4a994529a66d8d152674aea6229a1375bd312ba4ec4ec948faaa9920c189d18d8d2fa3344ca8215325c5bccd84b89f16e3e89d0a72aa528ad5a42ea5bcc1a7655cb39774c426c4a47d11260854c7d17166cb343c26e2a428d6f5344e9290fa7385244e9925d49985242d13b0fc4ec9715a29aaa9295a42749928249826ea688929229a2246913a0fe1ec7d4ec2d25553b282528cd14d35c4ed452ae16f4ecaba5214507755d4d1962de9d9534c45989da2a2e216ec196b56cbf)
(k 8 20 0x29a0c62fc29c2fda345d550bf4a40c65986594e53432d6f25e29616f60c10a8bafeab95b17950455c8b9532dab48ab8ab95b17ccf03face0feb498731e2a6ab96f0333253b2fc2f631e59d4b0cf4bc5394132c45cb694955c45cbb93b12e4bc67b46316598abb2e11214ea595716619e1528b97ebfa1e0cd4a431865a9a73a6218f10f1bc15217eab96163c11aab94b43c21ec3ade0a943cc14ec60c0ca9dade2fc5e56d152b8832d834bc73843c63cc197e2a49d33c06c679ad2b5312fa079524cd0cf08d0fe314bc97e17e548e70548e755cbab5217e262518b318e27cc928a5a54d1329b84c9490fa2b4d7)))
(br 153
(k 6 18 0x348669690d4aa62cc4e8cd18231d1f14a2d2b684ed5d5150f2b627e29267867867b22a788712953456d1f14545ce711713f09d93a5756916951431ce747c53c8f96652cc9145504968d7)
(br 157
(br 150
(k 1 1 0x14d)
(br 146
(k 5 12 0x94aae131157315372fa4a48f95d5a49f8e4a965f949)
(br 143
(k 8 18 0x6384e97d15b484a48cd149515370992b45148d0a757429d3f0575545f53904dc6289ab494503eaba2d29894933a14a5254d27451412e3e93f03d1ed6918e29ca69155f42746399d2624685f4c519657457937554c9014d63634a282c628c5b9456bc64c7b1822d2304639452a656b1a0f230ecea2aa485a5492aa4fca2afa22a4dccd09713a3345693f1c4ae8b786f376076c98a519a2de5b99b0b72b44fc52ad611a3341ec9d2a4a705543eaba4e840a9e5244fc575612aa52445a5214eb7845a6e16f5a54532d0f)
(k 8 20 0x29a055c65a6eb78af13a0a90a6428578f62dc8307b1965389ba9e648a5ac60b4ade31ca9ada52c2e87d19a8a8cf0c988a9462eaa6822c519492d2548468f616c39b1a0f6668669969b81870dc4690a5a55752cbf02d8cb4dc970cb4fcae8b48c68b693a2aa58c554b1b1a146d18234a9192ab8c619631aaa9160be26c3043b2b41552a45f96f192ab86495718228d9327c58c4f94b16955ccd4dc4a43253f57455ca38a38c5aaa65ac21926e4b095565c324b793719a5242f69b996a781469bade638524ad2c26ba1e98921))))
(k 7 17 0xa4a62a2a6e09b0b709d18b574bcaee2d2a3a5228a31a620ad4a4a291553c4a54906316f5e4a7a6e0ba2521cc8d0af204204cf49428a318aaa5229e9b8cd5c42a49943c39c13a26c6789b8c698894a2a2650f09717e92898a5e4b45b0be92949517))))))
(br 98
(br 189
(br 137
(br 115
(k 4 8 0xa78cd17e2a53312e2cc54d23)
(br 100
(k 7 14 0x13e0ec29a8d97722e181534b89312da968ae48ca585a51b54c22c2caca14d2964fc8d90a4844c8410991f41ed4512328c9d1372662da4c57133a46c52d5b09d13228d45194514a5898a6e1469992106f1620f6468a94b50d)
(k 8 20 0x24253498816d1b0990992625351b1523649707f13e204578cf20c2153304492e9f854c971b29b80652c48dad24b8d915aa284906d0a31144dc58867a362ccbb93215e54844902364570d902d9322da588d91161ec971362ec568bb9522bd0d04b912364548de96804fb02328cf15eac8e905b664548d94b42489d52c524be8a4a7e27e13e2bd574dc4fc98a4a4b427c27c8d09f25c0b24b95e0f625c5883d91a37a8a159664b487b11a4084199e9181163487d2a44a80d2328950a952d4d2b20a29286ca62484b290a0dba924ed1b13752c9096516f49471042851534989460ca22c9d8224655141449d1572052304b91252c3d89b90a21a46c90ab23648d0892b22f21a4ac8ca29a46ca904bab22a4228ae1462ca54a1a112408d94b4bf)))
(br 95
(k 8 20 0x3d99a4b4b581fa7619c38837915018d574ec9993f13e2344dd23214388504aaac25143894f45c9093a15236413b214510ce0e43342e8e21144693a1b23482883927660d334944c4146988672ae2ae9d9150e24e87b2421312752328aa989b802d4b4692141a4b70f65b4192248fa051a2ead96f2fe4685884a0c92922348543c6684293a98a3624606907e2a4a597721446c246a4aae4fc6c8a4a1e1ed5508da9a338cd22a11a968b388b1734ec55ca693a4542ce5355b2768d85dd4d2da2354928c234968cd2dd31131146a28ca13e2dc4289713a1646c9020851690854dc8928c3d8830971065b8b315911a5a445c891624d85b902146578144a32744ec9981fa6213a928518535042ee4d897112969528682824ec66a365253128a494e9)
(k 8 22 0xa90ca1128692e3644ed4b2660ad4c4a2a4603f4c4ad92329664821ca939c1124e8c91311ce13a10a45a462363f88912e43ca9098a361746684492e1c4a994b26623446c9911b26622454a1a26291846a4a58826243ca92149f12512f48c989762622a49188d2b48309ba4613e13146ca790d2342dc5192e2f87f13133c26e4690d1bc2769b8b743c4fce726c11753c8791a358548990b692128a535332744b9250ae097a6e328a683893e4e852d45264514cf48c5dc67a3611a7482424ba6e4b432533434b3)))
(br 203
(br 100
(k 8 19 0x329885253b24629c12a1a4bf29e0a617d1f46d4d2ca2ca3e83289d05254d46d1f2ca468a689d67429e3024a88314e8dafa276b6829e5190f266988e623674891854d4b2e29896514d4fc54d3b266302be873a3689846d312462368994b098a265d93b05193a15e5d8971391951f09714d2269d95b176c289dad609d4c4735141cc8d83995724246c8aa761761668d94b14b22a46d3b05989f27ea68991243eb262762762762a4a74c452c5d5132362f88d97e0be5344c44947c9d16543c52c604a2a3e2969d95b22a4bd7d4dc2429d94b03b03b4ecb3817c9726e0f6a589ba76ad94e5cc25c9da3e2ce5fcb995b1122989d899a963581ed3722e26e8d8b72fc29a4b96629e29a26ea2a3e45c4e4b4a662ca5352101f9771ed3144d0d)
(br 115
(k 6 11 0x25e2643da4629c358296d3aea5b421d6b16d45c23e4ca9a998b383fa6e44c8f8bf46c2cc4c85990a1024dca2a265049b11b09925cb7)
(br 95
(k 8 20 0xfe1523482c90a044a621c44da6e2544cc9b95729634839ac20d22a51b056c851955908d873554b48922e8269025145549d88fafa5641b25c490aaa54c8b94f5b48983a4732260e90946513707346c8553452d2511f23606544c9717122e2dd3113136425d2551425cac86928a2246c9024688f88f813698a769b96124248c4dc3ba3633c8baaa3a42356522611222e44c8d51427c811f416c4a8b315e25c27c8d136584194a9091a668d827c69514cd014b224654c48505b0891ac5348f92519a0c627c5b2145112519c8d842859039a3e4486123436481191296149144a2afa20429a364852922248d2d28988f854949534b28a291a17422e4ed4b26e8985352511aad846a363893a046a762247b0a71528d86b08d07b5049b1415cc5349f91f22e11299a9609723429c852dc0ba54ad209b44ca994127626e45d1b28d0d)
(k 8 17 0x5da2628a0bec1a3633c46d6b24a18124233251541264aa8495450a0ab690ab228aa48519523653b09919a13247ca682f99a3288993a13f16cb31361532dc5889d20425c134678989664e84f95b4dc21cbb0cd13a504aa8b724a4085d89d26c2cc7320c0ca0ca4f85993a898730898a316626c9f1b29885151317d4ec44c9b2aa59c598734fc978b485da8a2044486113b141204ab8a28ca9c8515392923349d47c8d23691811f5543b1635153b2ce53c274b314e1ac2a44c9365ac2cc18c59a3e59d1b11f4ccb28b59234950f))))
(br 182
(br 134
(k 8 16 0x34821405aa692528c692a4588be9121462762f93a1622289096b09793251c22c4c91333d1b27626e28c5487b2fc9702364ba724940e5594dc98889051a6e25c979b21a40b792e8d9594dca58692664c5410a597e265692345a41fc990469464485f88a11a2c40cab484502d1130f48d264971b226656c598871325484c88994b2a46caca968a594114b059caf44ca594729ead8898b35dd2d1215a44cca5963282a6844d5b45c0d24689993a4ec548b74c42b69d89da9e979922364bce7)
(br 141
(k 7 20 0xa9a62ad96928ea697e2cc5e53b2424cc29a5f8cf44c9794f13131e2ccb389f07d19a5f8112a697e468468a68cd44c6914d39c25c994dc2a54105194f1521fc9717e2cc6789d831e5f96f4ec4e5171b2468cf4c52d09892d2fc4b53728a7489b89895b28e524b38b3a6e262ca93b2fc598cf25e2652313126e5250f)
(br 78
(k 7 19 0x11a1ec0f69d828d3b2fc918448d908932429c16c8a89f2fcb28bb214338324a71ec5109f2cc4d8518c910a4684195a9889193253c17148cac9152662b29094b1b29b891a1e26c2d2288a92fd250bf1394dc48c389121ec2fc391b21454dc4c54b22e26e908a5a662880f5372662fc4504f8a348c990989372142152314d26428d450b4a623d9922d21172fd4b4944dc2653339d13)
(br 176
(k 5 12 0x25a9981343a47d2fc4c84ca5a1242a64852d2c5370ca0ca73898a1e1694c4c9)
(br 155
(k 8 22 0x4b822c7b12107b12d28d311732c53b2fc1ec4c4b322aa581d87b15a5ac5994e0b312e3383f27628c22c3b1dc4b43393b07e4181ec4b8b318f2b455c3b2e610a3384b57328d3113b4bc4ec6488d1662b48b0ad1928a92313208707f2344f8ad0ce43d310469462a4598ad22c678a9a2a4bc22c51a462658b0995ac03490a998510fe5bd4d133116a28a2a760d911646a62306146262aba7611ab5a5a898ca14631e3a459cb8a4a4848a97e12e598b5a4612e5384b4e93246cc8312d15a58c9c95322a4bc9981edb348c2c94b1955b1231065d816c4b94f1cead83d8ee1464844f92d2fc48d6b16b17e2d69693144c19a5f41a52d0fa5f8aba1e9d84b8af13e1dcbb15c2265f9311ce1464b8ad0a343c9b)
(k 7 18 0x5a23411a2f97e266a796529254c7489989d9452b629aa397e17e9190f4c40e705691a28d2306d325135148a94125a4bc48c4cd7f0a591a5346ca8a98844d4552415a89a9e32849489889ab6595451d2be8272898d92921cca785346529d451390e643d3b176b789b))))))
(br 210
(br 141
(k 7 19 0x27253c6682645fa6ea08a7a9a4b4a495922a5544e414eb389b96f60c8b97753418d22eb39532fc4dc9f36a68d8f1675fc8792f051a2e4bcaca9e12f4dc6308baae52c2fc8b21e53ccf4c44b49b9d214b2ae4c52d2d251ca48644ac97e1fcb38349314b4b48c9296a68e744c5342624e499a9a5f9532ee139534a9933324878e70a9a62554bb91531a5f486a824bd1f)
(br 134
(k 6 17 0x13109b8bf52cb28e72d626e52d2d11753c8f82fd3928e9092514b0d2a6a264bcb19410d904dd8b07b0852dd4b4c44c5132fc44c3d99229e2a8cd2d658d33)
(k 8 20 0x26213154cbf52c739412aa43c2fc8f85554b4c45d82a51f26c4fca592527289a460b894d2fc23e4c4aaa961fc9096629ca7899ad63a5531764947314b14e2ec59a5a0a68e954cbf24a1d24e51f17626c81044c918a91924e48f93aa494d1d2454296aca4a4b57d11f1651590a5a9a4944a8cd25a36440a623a4bf11f39c4c4c94cd6109199e13a3189908f89696626c8d033d3153408d4c54d22cbf21e26673b1619b48d631332462fc738971ec2342fd8b12319411a54d8b4b5130ab90a2b43d820c329162744cc6797e43c9792362dcb096a261361162cc4e88944c6793f246484bf0bf53cb18979ce09b13a8992525c87ad60e6234ca98b302564a784189744cbb022d3119a4953329e0bc93931a46a62969630a997e28e99969292595130da0da4b85f9b239c8792f52d37)))
(k 8 21 0x2fa46847c4ec8d5f5451554541442c44eca28632e25f94f0ee4688308d2cc538e612e166be88314e06351f0ec8d22a44d1b11f1246d14929e33c899171d22b80949c9251b22263091a4083249c8a947c4ed4930223ec682fc10abe9921c51f0d620c5984533a26c408fa28246ca2a9e0810b525149564224b488d0bf23e649450f69893a17e17e4682888d2740f6918e607b48cb492e139515410e946c2765fa2a32a46c8b97139c1a454a1e6682343490216454820c9d43c234918e65685a4531524cc2b653c9891a2a42a46913a26246d6913327e515133242a44e51b39d0d)))))
(br 91
(br 189
(br 101
(k 7 16 0x9d84ba364cca58ad1291b24689489d9326482cc1043b234368878d908d4a45f94a0a92344b99216143c5e4c90c94a4205731655543254108152c26c4a4811265f92a10f2b2409290d24545481d8ae5148695a988989d22363248786552405f8d6a5963276948d9494454878b3a36484e7)
(k 8 23 0x8dab612945496a1ea79732da2b6bf84693e9888da922621335cc38a5229e1fcaa98e15cad8a790f46cb313f0de26248cb3276b384cc5fc63a1e0ec2b96656caa9410814ec26cb3a4616673a4a16256c9484ccb991a29e5ccc927e598e743417f4a4408a2a8e2b68b894a1e988b682625148355cb394727e4cc59d8b2dabf8a680f6468b14a5315244a57d0515315fcb396d25a5049f8574a2afea6ade29aada462529d84b4810d90954a42cc4d1941291451ac65342919332352513113f4cca580a91ac834c43d94721e4fc45d335fca78a2a924ed5300ec24c3f9064693b29e02d18f45d5b29e4ed2d041ab63e8588812524aa621234a4a7858a9a13466a928d8a794b058a2e3249092916d46d3b18b2ce2daa793f0a9645330a9116162498975fd0d2fc1520fe5897e2cce9))
(br 203
(br 115
(k 5 13 0x136b3a46086a996121a31c32d0f0df96f10631cc78634c49c8cb15b21a9790f14b47d1b)
(br 116
(k 4 7 0x998548b12fc45ca516625c5051f)
(br 134
(k 6 10 0x29618b4ec2b2a629a16642a6614b2944104d8cd4cd730a5952b4899a820a72342fca912e26446cb307147c09a9d92932cc9)
(k 8 18 0x2364ed5b14b43c4b89d89d94e60c534c92b654c4ec64a962765353310f2cd4f0ca966918548b3246b3a62019cb146c309650975144d8d908311a2547d11b2c240a620f45144d13323643c9194533459c0b3234a685499a5554b21e45c52ca68a699a91820c8d0fa8d93b1692364ec3e99298a525f8aa8878d665813655cc72342ca2048d6bc948a49634eca98218a910a1392d24087b0ca1525f85998e918949452ba455c952c254a5b2a0762cc5f89b17632c8d96925c6bc19f6bc8d10218e4d8bb22a918a98b346c10c9192e32a65aaa16531c5954517e32c5351b504152ba9332922c5610594bea46a599b0b104697e5552913612968c8101e4951acc74ec22a5e44fd294ec9999614f2cd1b43c4c4ae89da9a2cc1b44a859a922fc65a360a5afe368922462fa8d8fa29a4ecbe836a360da17c5994b2342347d09332c653251f))))
(br 182
(k 8 19 0x2665fa62584969172b64845bd3b091a62aa90f0a5a6656c4c4a698321e45ca497e2ec4d8269964ec6ca8a0335672b60651648d0fa5f820d2d136c792f13b43d311672cc4c817e98ace2cccf98f28251c9790f132a4a361311929d8658a2865a625c4a693b2fc2a4468b31924f8af4cc90832cc90cb25d2f04c4bf2d228aa5ace2cca092f46c29c3f8324b14bc5789b56c73a1a0599622fd1b25e32c4b5330c221ab290f22a5254f04d10d0bf4cc9189b2c48aa4a25a098a663997e7489790f12553cc7)
(k 8 22 0x9f84d832c8d52c53a620e6296b98469965982a4cb58c2351b2a64ec5fc24a4f92f21e2b6439664ec37a460b356cb9898a9e2966592e129234334514810a58b694a622aa8d8a2afa5f8468468c71661cd2550451452c52cc88a203948cba9252345e54122a6695504697e18119a918865845254132aae89d81021cc8d10c4a5af0de91afa022e409572769184d98e21863b5e4685711546c7908da8252c4a457a464b894846c511025f8c1097294468fa06692a494aa892b1a136494812343e8da0866bcad09b0398f214e408a48d231d3b0a518c295710ad11b30a4697f1851c42347d12e49429c56996162334bf4a40a42b56108d1cca943d1f15d0a2aba20ca798e28a3981f48d5f4c911714146c998234169312c4c94343249295512e52c5051f3a452c0a923447ccd52d2930656c3182de94ace19a8f95b0cd18caea36434e7))))
(br 84
(br 189
(br 107
(k 1 0 0x0)
(br 134
(k 8 20 0x25e0968ee3286f2aa5044d98b0ae4cca315e27e418b687b059a5a22c3584b9963289d1fc53d4b09206907b0ca22e4a4a687a99b1607a0f8534268571a41ec8933a5184b43d26e1c85193b22e46c53137032a6e5053103e1362b8cb1294ec5351713f2a653cae94d44c45ca689ba665051b15511746c9d1fcbf04fd1325ab492f12d4ec0f698822d312da4b4b32964ec8994f1414bc1ecbf4cc13a5fa3627e53c9681dc654dc4684597e46ca332426e4b92f11a2628d93336452ce7)
(br 116
(k 3 5 0x53d2d11a98913)
(br 137
(k 8 20 0x17115cb78b8a6611a9883e96959448c0a494b2761b90a2b457a624fc262a6a6eab8d913f1fc3069b89b992564aea6639c9d04b8b48992346c8ca5952d020c4948c4b87f2669289885f8a308d13a9896527691898ad2123535371374cc4b8c6853c9533aa699229a0feab9ce052c99ab2c88c899a328a512a3225641a4b31f433c59b82266192b0b6a14a62c5996767414f1f58304aa9a14a9d8f6195854b52916f13b574ad94f26e276949752920bf12d1fc9996625a98a9a39d1b)
(br 146
(k 7 13 0x10a364bf05d27eb08b33164cc17e99afa1b24b85c53308d4ec2342fd335a41363f92e2d24ec3354d48c35266b721660b3274cd0cb08d4ec4b821c9993a28c5d96948d316646ca6e296066959585331715f49d13115c2756f17d48d0f0b190615511a5a5374c4ac86692e52c2743f84e8b4a669b89b07b08b4ccb308748d0f14d19a2b2334691554c41a428c4e97519698898a663348d2fd29)
(br 152
(br 141
(k 7 15 0x21e25c3c828c9729a4b460c8324606f1fc3b91a9b84dc7f2521dc6796613e648458b08fe1bc3b94d04492943c9722a22a6499605d324598d08879124546486f03f2c432d5d4b4224a51a1332564948d95341625287d5b41bc194852342ba4284f8b11361bc6c8588fede8973024e896861334bf)
(k 8 26 0xf61f49d8cd0c91331235243347b194b312368c3349505face2b8aa9362fea78d282b9926589195b17f03fa1e4fc6709b14922c5795b22e1fc9faae4ecbf10f53c174ad0b4a662765ccb184fd654cd0f0bf10f2941f4c9039235290bf1064fc9795b1b22bc4684692e3256f05fa66a99964e92d01bc8309990a648d90fe25c634998cd25e4550f13b17425c671230ab8a69d97e08d2fc4b96610f166534512b49d25a14620c123106ab9752d24b4339152a652c57842a665f87725e4584195a304234b313356c0ce9989612e11a334bf0bf4b44e85789720c1dc5688345448c3f8c921e598f63285545b58d18d52c296b6a2a4e8ad29a4b4cb09994d0cb274bf04a169164c909194d2752909f97e66820cbf266968ad18208b13e3786507f1164183f97e4cc60d6543c25a25a3da1e364b2867146534a993f2b648c9715d37))
(k 5 10 0x123097a9248cb314926648cad8fa22e17e8daaa2362364a4608af554a994b0fe4cd37)))))))
(br 196
(k 8 22 0x9985fa8245c9c88f8a4a764e49d0a5a762927389da1e9486053b11f1614ec9d11f27694aaa266b68a4ab2276276a49472b245caa9412724bc2753353c06589a4e88b97e9d839d2913a9984e93f2920cb15a604c696d5554b15529255c275631660bab091f454b28b0a668785b4ab94b54c504b689d555234c46b8c888d0b3846a961129d96308d48c4aa6253c234ad2ba17e348ae9632760f69199a9486c8ba21ea097d032ccd2745694113317e2e855585251d21ce8984e92919a19a0cd524a097110f4a55d47c18b5a49194110a524ab93a5d4998a34c422a21e21e5f9534c555166282a494f5b42ba9489daaa20cad94922e33d7d1ae2ba898e946c27217ea093111a5a47f1464bc8985854110e99846c7f1414cc5199213946ce71393650d)
(br 134
(k 7 14 0x112214570560cf25c9913909446c4d057226c696509d19225a5184e86e11a275b51a113a128a5b1a098892c694d24a4bc4e89ab489c9312b654ca080b12958d4b53b13b5749292f2c61a125a5286913228c4c4b112f39d1b1fc2347493909d0a5b16d68308720a22698d14d5944e5911312c4c914b29e504a68a696112d4c4b49411fc0b44c54d0f4534989691a459466afa09d62ca6b3a35cbf4cc4e49885fa6e51c5a53313b44c9292f05725cd9)
(br 141
(k 7 17 0x11ada89c9310988a251d691324e856cbf1845343e94613725aab9b133e0a34c49b8595a4b1045cbf19e535310b0a624e898a929994f03f93326228c9d87d2fc234238a997e3423e84c9669684c9ce89852cc19334c49d8b3a6e26ea094725a53d0f07d1660bf4c56945411a4dd2d12e748235310fa6c8d7)
(k 8 22 0x9885fafe27d8b096a62b395b4cc2625fa46246aa90f29e35c584b78c905055d2de59d3143c5a51513b5249c832a989492fd231612a645c9c8c91312a62622fca4892918999ce8994f087a624ec9992316653d2f04bace17e332a694110f2346c9334c5251495f49d1d225a2943494925e54c918d921e10e31a2899a25e16492aaa05148c8793310f264168cf16516b5351318d28e594528678992cd2d59c1b2968fa2ae28c4cc3f8a319e44c5a420d2d4ec325151ec2348b04ec3daae1b8a49992d22487f1690514cccb15a4e85f9b2112454a58654a398352cb18a5a664ea1e21e1472bc5f89f08b21ca685f99e99866865a1e9d899ab62665fca0aa6196164b086f162304428532b63f8bb14926656ca994607b4cd23133364730b38f20fe21e4f9060cf1f44e8658a213a6697e21e58c525152723649192e12e58899969324574c405309a5f87d28258c7308d106969d235d37)))))
(br 182
(br 70
(br 99
(k 7 17 0x4c4132b3887896a1a21e98898ace598a79369991712d12553d3b08da1e535231672aa48c0774bd2329627c9693308343c43c9b4c410f4c57f25e5acb310f27626496a361834b430a9689b2425653b18239d0d4dc53c26e59a5a27c309d210d14a2c474ad226e0892952d26614a4f9921695bc46c7484f9465152d4c4494ac96630431620c3b8de5ac5999f48c1c42f9ce15d2729686b28e53cb593b1823fa2608da769b9531494c497846c9f48cd7)
(br 134
(k 8 23 0x11b1929b92514b29e1392d251498a363245a5210893053724a3786c89e236bf864a6645c22425cc90c91d22141b4a353c17ca2afe4cc13917cb11764c8d94b410a9689901ea26648598a710a4e93e25a0648ee5653b2d22246089f17628c2764b94e9b896966166999650972ca658d90c913e1325393a2d26ba5e12d1125883e8b314e9b89914a0e66483797710a4e8fe272236979ce1120531645193a0b205128c9d1629c89c8520e43484b9d203d224a588b2ca2c422c610a3274c90a3364bf)
(br 57
(k 7 14 0x13a0bf4cc1fc4e8cb2cc28a5fa7613a5bc6b49448d492a646c3e84389995310f32c9d8fe56c09a4289198219c5193e26e21cad87722eb78514a310a0ce4e89f1622cc1f44f94d162215370ee5fa6209f1465f94729e29e3b8cb3a44c4d7)
(br 116
(k 3 5 0x2fd3129217e6694f)
(br 141
(k 7 19 0x590aca6e29aad82c4591665f845c7917e06f1365faf620c1e4b31590b35ec390cb2f61ec8927412e32c4dc3b09d10a5f8f26242d0ad94e224cc9691821a45c4b319451412a448ca29a45c9d962275394c42829883e89d21e11c5553b4dc13129c472fc53497966a48a493253c0dc12e44a5a26425a4ec5f8ca9b82e23183ea769687613e13a52cbf534164e744c162a4832ab212e4489935c17b4ecd702b4c4d9)
(k 8 19 0x518b314e21e4e4c125c4585689718466864869132634850890c918424a1668991216448d8d07266435c4d05f4e49709e3354512f14644c5f87f2661311324ba7613c164cd10a5884dd3136422e28a99a625245bd3b09ba6297898a462cc29a48d3109b97e48c6cae221c9d8990bf45c4c55b0b31965bd490cb4bd4712f53c90825c5a54b6bc5d9b935205929645c9d9236bd5915914b13343c5f89ba46d78f22764cc919329280a3324bf1661ec1e4cb0ae946449990bf2a632d5902f93b2fc979b29881e45996f19643d310b34bc48c5f9122654929e4842ccac8990852fc2cccb14f17e9da4abd82649f16617148c999370a65bd4b06f29c5fc9713753c4e49293339c39c7f09c94517913154d4d2422c84dc909251c4b313145cbf44c9d))))))
(k 8 19 0x48410667a4624a1666083e8438da3345925c262528a312a5f8898d74b41b4e70a31312945689943c2c42fc4b99e15a304d709725a898678a784b99e2c8891b2528ada2e2620a34c4a519a30428cb113212a8989897943c1322c9ce248518d918256433c224aca1e1122c42947d2fd310a08694c54902d06319e9ba2639c35c9915c2fce946c0968989ae52cb8941214a51165f8bb1411392c44287f17e162348e90723644492e14a73852897304668a79328680d635c2ec834c46924a44c868e714a638033ad2448614c4a09130e22c46c8392fc928790868b22c43d89b8721e49701bc890f50f15505f94a4cc9b90f0b20cf5a49c8970f21ea620b10f51324a228529372e246c3188739c9d))
(br 134
(k 6 13 0x2f90611cc78f6968cf029529214bf04dca50f632c458a32fc1c8462b21554eca58f614ab48d91124b8949ce11b4dc56d5915b45ca584ca66a08458bb0a525ce9)
(br 116
(k 3 4 0x1244c42949709744c81)
(br 107
(k 4 11 0xc70fa4c4918448ae32296af26a448cd917d52537)
(br 137
(k 6 14 0x1465f95d12d234164235310490da15caca5a0852fe5fa962642625f90659c2525f8cd11a0fa3343593e1064c8b348d570c1162234970cf26e7382044dcb10ae2749192e23425a234a516246c6697e146738ad0bf2cc7b)
(k 8 20 0x5899e1625f89b94a2cd230fe43c48ca0a2e2ae10f17e6594152cb193f22e10226e948a68f25a44dc8d14d10f26e07a94aaa22ab48ce91a196ae93a9d89495d03390a26e518cb2fd330bf157157164535334dcc58a0a8a2ae9485f83ba6e5147b48c224225612b25a46c94524696a620ce48c09f48ca5a622f296a6e21ea798e29a59c988d914d0990f443c4baaa9488d0970fe11a878e708912e5f93a13a2fc6b0a797f13e9b91710652c9f85d4574a34ecbf2b617e998e707b43c1b4275670bf0f69898b13256c35a4612e12e5f9964082c4bf26639c39c8d21e5982649ba1e53c4f87f1ce63a4a17e2fe2ba3655b0bf50422e59cbf97e3c851996282a781e5791829b8b38aea9e32c9ba1e312575691171171969d894a8a17e2828b89f5345146ca6e18c8d1990620ad2b225d171462c49d8b30c615a678f2454146588a5352448d91335a52d4c51b)))))))))))))
(br 139
(br 137
(br 115
(k 6 12 0xb38a94a457c5195726a2142149aaa2172ada4a4ec56450c4b8528f65bcab9469089488697e25c4d4a515115227852a4209728ccf32c484c1)
(br 140
(k 8 21 0x2ae92afa4e89e84ca865c85c84184c8cb2e41f49704d89727a1ec3596d1335f4cb274a509d1e56509882625286b32c9d594968652345944e46092e14b24a0f25d8be84325a4bab24c8a197e1020ca24cab8bb5648d5144944985294f5943c8aca5a2bcc70a7b024e4b2826419625c810a32649d09d2ce568cd50c608578caa285285dafa63863a5a9a85d85c9571595144857d32c4f56d15718e13abe9452ce296b684c9769c8564cb4d426265a5a3a4c91bb0834c404d8b21229894a1dcbf15729c4389895e194cb08319667855c8348c19e569321572bc20ccf17e9280bf16c6785c9226589f05b24a1f4af0fea192e27a2344c491aae2ca5d92d28c296ab846a4a33426ca58a292e9e898a6a6082153125a12e17e28ca517648d433242ca988c13a529)
(br 100
(k 7 17 0x48c4fc938af96d1454d4a89292e649d212ae24e9699619659cc18c49525cc32d6d24e3144f52110a48d390988afa4224e4cc9f921584cb2ae13f434aba5a48d7b15f56c11a4e50d3a432c30a515212a24c53925a9d823e2bd432da4eca2857a664fccb0e94b4938c52a24d54b)
(k 8 17 0x2fa3a454462a9a16718a9284b9291694e50d1d2ac8af8cb07f49c264a9086ab2469260a6aa2638ba15a4a49ca6a1460a3564428d905494618a4c91a2e525252484264ad0973a49a962102194638f21321524e44352932c419350575344e4ad2ae528639291722ae11a568679761ec57a7225c0c72649486d12657c8d28c31c949820b925c2a4628a28b95443c93228a9884e9314d426c59d4b0a197b55c5d90626225cb984197632a520e214b6a4ada3e11f2b48115912242858b1e0cac08c708f98eb9863a762be106588bb0f627647c991524e91a92825c46863a624e4be8b9494529350834a52d48c56c4e52303b0aca1a2e4852fa26228cb4847c8526d291614d5250535592ca5a50d1730a56bc55d2523e53c67a5214d2b251d2912914d4cc52d431514949fa1a15127e5145c8a94353157c1392945c9254352d08d0b91432ae4e5292952114b2524b53532cbf))))
(br 143
(br 115
(k 5 10 0x9089095b50caf9332462862829d929494a584a5431464c8a693519a52cc1)
(br 100
(k 8 22 0x5384bd154eca2890aa657ca592925a0a2a96a1848a5262429cbb15257d0d12156c58ca2a3225e4ed332460a0aaa584a7a861214ed4d11a5144553d1394d40af94e908c750ca986b2ec4ed231154c4948a189d464968b19450628a94e53b4344ed3328c27e1b54126a5a44ed5b23233612a5f84b9721acafa2a62c1acbb05ca9a4b494a961434354511527652d632620da52d33046a324a49893b0b92c62ed4d48cb710d3a427e4b9690a5a8aa688caee15b25d4f04ea32528a2a6a2be464534b9143515210a1a8a4488ca5a12e12ea28a70be29e3589310e28aa5a521462a4a893516e16e5ca2a2322a4465334c4cb)
(br 95
(k 8 21 0x1554ed4324627609aa4a9d91a11a258a08b627628648caf9354548c94a24650c9c90d15b22a434a526c949460949024d54366c5149d90d25212356c2153b4947b3162ae29a94a961430694944a93d1621752728c86d19a2c49d902282a693125aa28abaa613b1e498a2a48428624619a1946d29e92a964c52916928a232514a72668684280dd8b26c0811cc3f9435053b09b096a584b89b4a421a1d9625c96e2a6494949d22a24848684f4be94d19a4ec1e53120457d2d09ca8a8689d84b24c9091550452c494498b7125232a292e12e4845105b92e2bc7b0934c5290b92c2434b28891314648a8ba1291195143da864c49da6a2a6514515210e92329484a54326a53419353d435dd8b050d7d4658321a56c51486a9623228d33039a3252c8699a161286a0a762969688689d26a4b45c85c89d52d150a0a664ed31294cb)
(br 157
(k 5 9 0x915454d28a4b8790b713a2e4535512862b663a822869a931)
(br 75
(k 7 18 0x27291809b282ada8a4d4504b92529182d2a693f286919352725858b0428409369193512958c5389d2ec28a9494152c65a4a3a48692114509d4d4988992a612326c0b750c9b2a6a2b1617d4d55b04bd2950c6ca9609d4d4b890d17211a4c5291293344e54b32c5154146425e35662c6ac2d2a296562ccb09128aa5a868c88cab61432426595b54d4f)
(k 8 21 0x98860a8a29e50c48ca1a8a0911ec9193a28a3489e8ea9a8ab94554c53cb9031c1415454556d2325257c0b72722c4ada464db16272b984da86928cb29e0e69090d0518cb4e4c98a925e4b4272334c713a19a65a6a2e62caaf93f53c56c266a2b36a0865a528c89289d18e2ae514ba94d25e3a49995356c4cccb04ea669088ca529884f8c70870d616e18aa195b1462744984c8d6928514810da3ba464b45392112943448d532ec14a63d651250245852f2169495434a4ad89d5152314f43451456cbca465354125aa591a0bb0fa9a82a55b1452645d4515432524bd191454cc748a2a1a4689a92362c4a44e416e94a8a9190d22aa582dc8d2522bccb08cab614f464cb22a48c988bb4b465))))))
(br 101
(br 140
(br 148
(k 8 17 0x56883554abab225abc98927a19a92a965fc4bce9055d8b07317ebb8aa8aa922678c492e10633d791d2a59531824fd4f15706b1695558b32e4fca997f5144bca7a6204b5792e6acaae09d25a5f466b16978bfa4e515330ad14a0ea57818460a9e4c42b5272b2678d2afa0ee868bd89395a4940d6a795e1ec9d0a521a5b81d43889a51416c16ca528e4e84eafa28a274cd2a209fa4ed28528b716c26d5919e868a89464b84b814a5393a1f84e99e19ebc95723433a3982eaac94a0ea988cd27e4949d0a50a516e1d48505290abc8e924a16e38a7a1223347b03a93a10a52a1a151294cf05b0b499abc87126227e868cf1a4274749450a31c48d2fc2b2868850952be4cca2a622fa4e9552a255c13215e25c5190a4e90d2a2528868e91320fc8d32543)
(br 134
(k 7 16 0x21eb4981564609554bd4b25a4e41d2674b692727a4e54b17b504bf94a5149884b85ed2734a28c33498ad22aa9f95128a5294127224e4bc7150c5149798b2da3a4a08b2a6228ac48a09325f53303a5591d4302ac94a4e4a282893912e98843d4b17cc9)
(k 8 23 0x10f24228699850ca54f4605551333255904ea5e15a9e835a5a0812142c84c485274a792d2961432749f94b05d13d1324e90649c568cd12e2da4685b8a195a28666aaa2ae969215642ee164a193a4b4a7afa528564a793a13a9884ea7e14f4f56d25e0a325c8109d2342952d09d17cc954c4f49c9311021574cc9789ca9ebe84eada15556490aca2b292a821554fcb69690f633cada6a056525275410cf4d4648ca06b204604b482b6c5a96ab9332f29a825d432f25a4b6b1213550d7d03a9210ceb169992727a15a46a860cd16e25c579270af62c56893a7aa193224eaaab20cd13a26a52a862b49e9272fa3164f4abab254c969335fc274ab8ce9ab25c4693325a6494116508d27a26a648ad294669414e413a52d59495451310a5aae1275949d12e4bc9c84ea8213a182ac9065281949726417e4e9555b455452c98898a724bd3d0a54ccc909894a3252d0a52b4b9)))
(br 115
(k 8 17 0xa5274a291b23450c869452a60e2a5933504648529414d44b44690d2a611a518cd0c6988a29350a3294b082ca1a26c66aa20a51c4c10cf12e94856427642936529690950a3294730f211a1e49d252334bf04e8c92a64cc4ca5221a4684da8229a0e69a92921a5cca99334c45056d129192a894e143504979330a54846484ba521361c86088e15455486864a521412944ca42389722520934a49691b2ae2482490d4c49782fd2905f17e29d311294bd330bf0a515ca30434a51929889943ca9)
(br 116
(k 5 9 0x10a6492d4a49285f88d4342fc5393613112232424a521928694a08d434a9)
(br 134
(k 8 18 0x16125e2a49282e49754421d311414e427452d510a30b926c3a8a715e3341464693aa085b9590a65482828d9332625545925a4f4b282c945048a82548b695f24e4c496ab2272248534a9595871450a228a215412e44cca09311a449c262a697246c9c839139286249615c4a52fc49c2fc528c125e2b25349692f18248848ad2a58a589228c6753317124e98899a829484bd310a1898ad2264a55949291b29613a9989894b2ee544b794727e59c96898a4a2da8d8b0a662fea293b504494b0a528784b8a52864e4ad90f04ba5e2c2968528a94e4a6ab22b227216e8d92e272529435142e64e53b4fc5842a54314a948a582449707517159ca55dcc98a5a9a56d271412b65a4535294540b23182c89129a548d188616e22aa18916e427e43d430c60baa993b6345042a50f25a57c50d1b06d2dd610af0af2a53309997e56c9f97315e50d274c4c9)
(k 8 19 0x33416e2a51b18b50c5a56d324b282364e9929a83251b4b4046aaa8da9a2be9a8a195f02fabe4692711b26aaa8468b92dcc90c90c90972e5592ca96a42242046a765852129e08d2b24f5212c2a1a6a1452de46c6312e2a4469922c2a089da5a4cd0f1410cd15a8d85faa69488109aa9e2dca895913519e584ac8d611a4d54113550c29ca09430a748459c2869a94129c6354f4c450c9899e14126a9896e8d846ca593a06a12711a1a51b50cb386b08d51411caaac211b1024ea62a084c4448a92824e51b29e11b5a454ab611a2a46927652c4ed7d4d45344f4a32e452c45456445159534a2a860915355505b08d2a2a6a621520d64684c46315e4093a9497e28a2cea0a5a11a0b2514182a18b719eac9710d62869a84ea522ce56452d3562d0f26525)))))
(br 95
(br 116
(k 6 12 0x52852ca55949890a948b2aa65844fca69314b44b4b0850d63434c08f629e2055b026d314a4c095b0504b156ca5a4a4351b)
(br 91
(k 8 21 0xa18ac89d9310853142fe4694d48ca1a8205854d22a239314ec4692318a50cb10b3a82314b08d95f49aa4a2aa29a5a4aba862aead96702e4971524e4b10ea0b4a5a294548c9504b693926a8a8b6a8612553c535430d262d3b4c4204d946c5c4b293b54c2d21e4811b22a446c08532531157584a89022a51506d22a5c93914a5153d11b1720e64e42ca9697251411b4b55928a64839a6a17214e10a5888d0e65cd2d05caa2a985ca8aa6a621924d47d0b92362949aa7a908564a79312460bdb4a4293d11b10a668a927210aa5aae929212ca2966c92d3169482ae4a4acb1607ca98734cca58a5a4649462ca584fd4b24c5955b50d191292b2093af662d652664d925143025d6929a29a648b922aa1926a591b0a093913949c3255327e419ab14f6ec4cc9b0d629ec588da9629e9297f2e6968a7941286454a880b6a094a262589931924553927e49433e494999455054d4ed0d)
(br 81
(k 8 19 0x8d1350852629094a53440854a522424d53b1214b446d3906a53146cb989a88150c9194d4544b45c8afa865ec3d85c853cb9504468c946c46d9109dae64a43b11b1925842754325253435afe2864a44d1430c946c3d825d4d0934e48d25253a1a12129a2ce9688116d4553156c5649682be8aa86594a682e5434353110d4e49a88da52064a861929aa624e5214f41a43148515204d902b393113d22aa189c8851b22349d11b276b08a909d3141a50d504236a184e4a691512ea190229ab384e8634c439c8d09b12c136408b61ce244b38a91ec26c9c8a90d23590d4a446c1cc9d1391b22244e4448d9274811722e84089d0e72342053b03b31425d614d52507b05f26c1725289490d1ec1724a55711a48c9b03d95e1dc5c8e633c4b89350c50c919314e519)
(k 8 23 0x4ec26c314aba765fca1a821722c4a39232faa682757d4d41ac8d0a91432aa50446936948948b111a2a47b04fc9ca829d9292be43c9685354352d0d04d8c52c4398494972341a47f0972942764e4974341ce4d88d14167c4ed3321e548529222864d42244d8b6890abe334a1ab2095484c91575c456cbf8a74d4938ac8a731454a6236450c48ca924226abf92729e9494127229e1925fd410c9a6249d5b29a4d4a1898a524e515053a6250c2746c95911229a5ca5227c26d3503aa5254857c9d03fa9a1a83f8461b44e52d2da588668aa2722a48d02d94e6649c858952364c54941ceac85c89da6229ec099709d50d4122a29ea684d91229e50c96a728690a8d8918a08948949020765888d2146c8c511b2524f5390a911d251295443e842846a724a52d125272534b2929484710565292b62e4488d948d19))))
(br 83
(br 167
(k 8 20 0x2524d557494852ca10a9d88789d82649746d2504718a15b46c02a4b156d591128da4a9891a17252887a2a4d494a5a28628a5b86702d95f4851b2526485295915913652d0f1792344997129a25a1525b8bb29624c49c990ee6498f0aca5a5543250f07f07f4b414a648974bc0fe8d92d2de87854982a0896aa29d89daca4a50d12d24a748648bb0c12ca12616d4b05b0852ec970d610a1821d9360810e62740854518e4349fa9652a8614aada32182738eb)
(br 179
(k 8 24 0x70c04c54d28aac89896e5f494a3652c4c53326a9693d286af8e90eb14357c50cafa820fe948afab225a9aa322622363f86b1765cc9d9925bc67c758998eb55cb794b2be24c9d89d91b1d64d52d1924f856ca28fe4cc46cc113153456c4f13155ca58eb2765bce70eb63c10d50cab86d19a534c101cc5947b50c75a324d49385154352c9d92e28c25d2d13339c1469c99226650c9d95a57846d3315114b2bd4309093d46c94aae2b21434c4b48a1a96aba4a3ad0f)
(br 161
(k 8 20 0x13b2622d92929624a2622dd0d086a824d84349a95e5154b2362b24bca8850464ac65e4b996d27a54cb495726a545154ec2b24c452aae2344b9731354ec28cc94850f09da1a3b84c53b24c7486087b0b652c0a527ecd94b20c20c7b0661312b23d88692f30231c4e94a2d811a98aca8786390d17660856c7b2623290a1411ec4d4c11572647914b17b43c9709b1990990832949b12e54c855cc648a584898203989d2645b2424b8568d61325d83d89743c2b44c8ca27a434c92bc0af0fc4fc4f15918e97a9626c52c9f24d19)
(k 7 20 0x25e9d99252c4b9251d20af8c95651b28a49ca893b0eb3a4a69210a693e2b23245b8cd2e2504999151d6af84faae3a49f8af4c42dc1141e44490d2343a46293221d590b111b2dd4d0a68e90e25f49714d5045b81354d234505bb0eb276c78872052526a9681655542950d2142b4af14155d3312e28218eac9d215e6493528a49475a3206a02fa9a434a294b57c9e96f46c97951135132504a58eb494e7))))
(br 77
(br 161
(k 8 20 0x928af93f19e19e46a321fc33c4a47f13e1e58b0830949061e4338b908d2dc106a795f31c4f12908531c5c8a527c01d91a8c93e0f246c6389d10a67a4615a2944e852a52106678cd0f63faae0a50ad14a13c919261ec0c10e24192618e4c8a50ea28ccf07f1222745d87916c33c690c109327c6789d2342945c84fa1a2744348d296296a7863a4618e3c87b2151922ab28a082655926a928b2a322b286a1e22a11b33c98a4611a86a7609d21a58d0f13911943c919151d2b288c91b1dc970428a51fc3d8102172528b11fc971292a4a306949728ccf0a90bce7)
(k 7 18 0x14d0af8b92dc609752c21234b51b56c2244c8c505888d931234548b92769685894111aabab624e1465045ba365349193525d25096a4a87898a52056d1b25ca6a5a2a291a2a24e04c91aa0a365841463fa724a42821895053b46cb194b2525ccb2a1e4cd0d08111b262469d20b91d21dc9289756c9494b0b92be91a3211b13529531246544e7))
(k 8 19 0x32e9d8b399e2bc9882b6ab9454957f2ca2824553d2be4fc4c4928b92e624a24aa595e27a8d88d8aca625453b43c25e2150d1324548d97308da1e9d92e10a46c454b984351b4ed412a215eab9922e22964ecc91255049a9652369c813a2b4a595948cbe94f55c9e8970b7434b2a5208510f13561cad92517225d3b15748cb994d11b24d3115e55455d4148427e3d8274a51571ec48cab98112e1ec5c90d52c12d730a51ac850488c109d294919452ae57c3d93f13d0961eccf18ea59260cf1652b49f92516e498948a911a434772ec29e2ec2ca8689aa7a609022142dca594a27453c55d590811762624ea6a5ccad0294ad19e4bc86a962ed290ad26a56ca289d2829289199257a3224a19e9d8a693115943d1b0971523d8af0548f646cc139c55ce9)))))))
(br 115
(br 134
(br 101
(k 7 16 0x51c9e9321472648d14333c26e4caa621cb289f89694a4e44e52f2aa6253b09d94abe852898a764557113125e2724553b0491694e4a93244dc25e4f52150c7594b2c23248a887a5a25e98a8212f4545e53153429454814a46a423253b25a8985454727615113289a7258c9f8bd95f4bc5b84fc7f26225c5986783ba7e978548cf28ca0a862be0afa5ebd8afa262d94152d29)
(k 8 18 0x152518c91eca58a5a720f65ba5254cb595b09b0b94bc31d1f0f623e3883d9060f69b84dc9b28c23e2dcc72ee564b19312f6ada8213621e5ba8ea18ad8c511325a9c81fca72344a4a908d26c242528a92522c467a860ad91527e8fa821131724c54325aac96508fa726489ca5208d23eaf898a861165486b4bca3139146162a89472b24c54d0a696718e0852e5b715227e5381312166d1f1060a356ca693150c10653ada1725f88fa1e5ba763ac18a9c93112d24230a5353b08d4c425aaca5e1d44857d29440831456d2f14757c26d4d2de9c8a1a424ec8791f26427259ca717b4dca19130a32fc2fd4732425a535311921c44c9472c51b))
(br 135
(br 154
(k 8 16 0x2cc5b8a515223632c63549262c48389921924289693123e0c71d475a5e08e4c45a4a18c629c8991f46c3344ea4ab888985299617444c8514623650c979771962cc758c62d22d28d8ea14332c8993309d46c18ccd10292abe0af8a946c1f99624222659c8fa36236428f60eb57c57ccb28c0f6505432dc32c18ca314e2cd2f0408af91a4ea4adc89290e11b4f46699507519a4098200b84735ea190628c44c6b04732e4d85f11353c5383188da264849693f32c29d1f4ec2cc28c890518b32244087528a6584ea921963c84b8a5304cf)
(k 8 16 0x4c450c999311314ec4944d91b262918989254bc5f47591323655418e9d88d2aa5154324a4c4276a1a4617d1d646cb699697891852a764bd2d4855902dd3b50c4ed1b04d959242a191323e918abaca1164ec8da5e5884ec999234c4a7862ccb2924bca99232fe9696722647c16e9692323e2cc4ca8622632d1b3244b4b084b4a306b47c26d230b93042dcb32664c54305884d932a18eb4942cc408b918e28d2f1251362dcbf82c251ace4ec9993125e2ce928b72f62cd4332d41))
(br 137
(br 148
(k 7 15 0x10a10a235670f626a8f8b315f265250c98f61520ee4b85fa460f667a7662c9985f8b312e0f6678af5ec66455c9904ca4a3da96a183e95f0a189aa8aaf95347c64c8f8fe5fc29a47ca915f1165ec9727215255d7f15f09eb7ad20752a4a197e4551b0b315211228c538fe1521322f87111a50c5c8a353c2be548b306517c538a325c29c6f14f4542a4448a714657c59ade2865f88a8b333ccb)
(k 8 17 0x58a4a2764c9332a65949b8c912d0a6a5a31651a863049991f544495231252a2a283253b18246cb29474f44b4196a683e835a9a5189d18e1245345d312a4812e58a92b08a58cd0b31ed251372141d4c14d42369d92345429421c236adae212d56d3b08d94e5b5691662da67a6a15118a968b928ea689a88148c4b464a2a1511744098225a19e9193214b4d4919474953903f89c89cab28d88d87b1a446ccb182528c512a2722d211ad0a6a1d42893a2e446c5196226a32c58aca14a2c49b8aca4618aa391b26521))
(k 7 18 0x25254863aa257c1f4294a918226c2a44da6249491a6e064aaa9b92f18e3054b020c58ccb53cb79234bcbf89b1552fc398bdac256c6396e16e26e9798a0990c9544b493124a29a9c8a093a4849fa765840c7146a8a764c4a598d2d2484b596154d1f1d60a48bea525faaa2b6988aa82c9926584c5712fa9b8a48fa2e25351f0c90c9276a49313151b))))
(br 145
(br 137
(br 146
(br 148
(k 8 16 0x52d490b4a8a292a591550c1b466aa20e2b993b0654d427651936056a3e55d6908119425cb10ea3784d85343d13a4bafa2a22babd8a8a962ecb98aba760ee03395a24898a1e3484296209a3a8912a44ed3513b5f40b21e936418a1855c6797f50c2390629235813a52d5f0ea33d492ccb9a3213a0ca3483290a464598b12625f84f85f9221224e94911f0ee3d84383888f9664883885d8b327c27c8b6bc2443d97e328a588f92228c9d98e16623e6389d8ad17629247c6b2ce06b2ec7109b2cc9f0b118e2cc2f89f1020f4770a910a47d0f11f2622ccbf55c8d)
(k 7 16 0xa596610e2ccc727a3145782451918a032428a92742748104989b31c4b81766346509f16f2644298e18ec4aa2524be91a31455c4fc8aa924e8a953425cb90b6ae21a55653115e5346054905451f0bb5b49f91a2bc28cac8de2da3c90f31c47c2928f8e22b4334b308d4e42b53115926c5654d18aa283790f22a2fcb92c4104ad94919a2448c90f1694c44e4a490f1432728f8af0b3a864fcb790614b5251931d35))
(br 138
(k 8 17 0xb62743569f90613a4b82bc9d29a9083149d0fa3288c82d98a408b909726a485290da1066388c85f89b2943c83b9192645886b0a93243245889d3144644085f89b2942654d16209d4642aa522da4ec9e9921373241dc6497e2e4a909b43c14c5f86f12e26c5898aa19461930679361545487750c4b49cafe2761529c8d609b4a557034a522325296612226d4d096a9a629062c429490a1e56894854a6a1364e45c9295f4534510830834a5191371374d48c8f243cc1)
(k 8 21 0x146146428518c70ca20caf0de26a9f8bf0a333c19e41935132568ac89b95e5249f8991290ee19a578bb514ad9391575ac5647912e6082955d09d5245ac4b8cd4a42949485287b0c7234ad1292bc5faca2529e8a5828d455253513f2ae6486484c8f633ccc95715a9c8a897914a2a2ac866b022ae5255d27a60a8629209b15c5fa5a122a98ac9495b4ab94506f0a6638a2a6e0fa324ac89a94509da7e2324f87113642859d3f13e498a697e1465793a2b25cca696524e948a286784ca9a1324d94327a1f4265590a34d4528af08d3256d09b664c74e450c14927667a865ac265392ae1064f8af31c13655d291242342444696b0f64e5291bc2c49a858a863c89484a53550d370931624e8ab9394644d44ca1e5682344d8a5534948234c74d431d4513d4dc2924189c98e2b89492e6082ed57083534488c90c146450d392e521)))
(br 107
(k 8 16 0x948638a295a28613e33cc154c56d2f0c14a48d0c726c4d431c2fd1b26c38819e4849b46c9789887923454490aca49c15a908e2428bc94329a46c2364297e9d8d94dc1542b4a68991824a4a89364c4979434f454424cc102ec735dc9b8ad84c976524a595d514244b950c58c2e43b8b326e525435ac514574a1a525245caae2a21952f08d08d5353147c2441ec515492b41ec991653043285d97228a2a65da3e2f6182a58bb0c728c1ed3703e8ca0fa6388a92656a5e0d61823d8a595a1465d8639360b61065d89b50d5709b0752145d8a315a09959ca199725255c5752f5240692445d85d0ea25c46a92678d946d19)
(br 138
(k 8 25 0x9326424c429621665788da921732cc2ed374a4314af8b785a4aaa824b95f27230a554a4a52a189b87709f26d5b12916e534a48b12fd3b0a085f20c274bf0bf252b185f9432c57715d169322a68aaa82141574648ad29a2746393550cab9250b90b497226d4d2aebc84b864ac6b88a18b91e458c4ecc90974dc63957524264cd0a48a493e4d463a868785b9492c61ecab95326e1629297e276172a0aee14616e29ab1851a9250c5497215a9b8beaae31c66a728f83354d5b49385f89c8c11410b709d2cc85041a6e3b89315e4c8505372042cc1dc9929455c9ca3e1795046f04c8b34dc4d8a512647c54c8da6a4949708da6a0eaa097e1024e44e98d17b5744dd1b11b55cc90429252fcb29374a56328608da8619223694922a485685b5945cd210831535952f12f16e57a4e8c8eb)
(br 144
(k 4 10 0x46c9a855caca764b4a48b950c2e4c92ca16746cbf)
(br 150
(k 6 24 0xcf05bc54a8626c5f9623145cae2879950c589b17e8791b514b68eb27602c57343cb318a46c162598c719e4ed67102aca4a594528c926a534ad929)
(br 154
(k 6 15 0x12e19eac90a0af89b2d22cc56a365f4aca92a18be9292bc59c1634f4ae8ea5b51b2fa11a2ae674b38b8ac642a5203aaae2a4b4a62564b7a862bcbf15109d4c40bf26caa93f18e2cd6311694a3e9293b)
(k 8 20 0x16703a8b926c5489d236136519550811f42c65554d0fa34a5216e4e48d1625f8588a508114a2aa9488d28c4c84d9824bd3704d89d1722c49b9392b64bc972e229417e5188c96ea28928f22351f0a6a3e0854945b97e234464cf25e9888d8388b708501cc8d96ea68b91b44ea52465250f630422c9913f14b2d68f92f16c494650b71323c8a52cc0b31362f6b998b2ce28c59cc11672b5291672642fcb115930212e9884dae65b44a54114915719e5c51b2e62fe13d524a90b31225b8aeaa29497e42822c5f9514a4af09b0b194962c9e8cda8a948aba826ac141514ab8a9614b3821aba2c6a49812a21854a44e8ad2ba988990b199515a62c54a52bea962925c56b47d2517b4bd0f04e8c68ac90a3acb6a822bc3341525bd7108daaeac90a2bca289b2c52527a47c529651924ed43)))))))
(br 103
(br 148
(br 135
(k 8 18 0x11304db1616b44c5995f52d4926e92965276151232998974bcab8eb02cc691252143ea265fd1b0bf1ae4dd2d0af96728c18259ca34d452c4f1251464353f12522c11a5189b27422c899330a34fd190670812444e87f5ec4d44944654b2345fc3fa360f68984c8d25982148b0d222a9f9672fc0c1205192262b43e84ba1a59c2148b0970fa4c8b32bc4fc469671252cc1634954b10d4ec4ed571d65841f498a363782625692d1bc450ab91a1bc1bd592be2b20181382a288565671664c80eb282a3959226c692d15a46899899a265850d10d0de2357d0e444c99896177494245311d64ec495134d4a91471155849e9412ae2769b82487352ca28a388b1664dc9fa3221a2ba8ca5e58c2d68688d4cc234988970fa2fd1b294cb)
(br 134
(k 8 21 0x32996234a913a3f89f1762c41fc8518d1b422a194cb13f1964d8891ae518b19135a43046595e13b286528a1b2a2763794713b5652125c99a6e0cb0a18519969d9532a207f1ed130cb4ccad14726450c89a725041bce92340cb6648d22a5844194349c196294978468a91dc419320cb264449462267492e968bf959057ab29b89b84ba8611a9786f15920d271ae2e649c979334c519009ccb0652825187d2344cc390cb11414d1fc4283e9364cccb0a6a6e0ca259463485190228616933a99953226454cb0d61969d94a2765889b9193a4bf)
(k 8 23 0x5246ca364bc4a8cb26226250cbf2762329388325a4dc9280fa4b94d4dc59824a4e87b1965251b26e634be94d2fc5692d083153041b6651cb58c149d430cb0bda8656a6225a8d85297e3ad1909695a6ba2a15a908e904c9261a42b4af27a0fe968409191195e4a68bc84eca7949232bc9514b43894d13aa185451952c132286608a195332d154dc4dd3112d59c970a32c41372c4518a525c9d8ad3a414310a2b8991d29689d48428c4b41d8de2049c8c128e2c4598a50d9059a36568568ca28c0ee5688d8e2658a19512ba6085445989d32d6b1653a51906388512e9687b2be275212340e221c194b318e468811671664e85dca7a924193d49427c464b48d914d10a96a3614a4544088d0491f4cb0b784d9460ee6588d50d210528fa485390cb08d4c4454b14941a452846ca91ecb32fd13)))
(br 157
(k 6 17 0xb143c25c98a2a3a44d8bf023a1e56c92927043d2f5044bc5292124a46c93ab26594d2ce53c2a47486589691a3142f84b8ee54493ab29b89092d1625f846d2d26d0d14d44c31d35)
(br 151
(k 8 17 0x3b91908ca6e2c4748f220cbf8972b653c2cc0b32c4a08bb26646a5a2364b90f43425a9ba2a1ac097455370469669694904291a87843463a1e4546b0990891324b50f1d20eb2965292d4640eb3044ca1eac82ea9218215a8a88508c93122a2c4af6044c84ca923a49092d4d48350c08791a9295127259421e5994b46443d211654dc495151d24c846d0f26e2328a843d6508d4650d29a26e9694a22a4644188c94a23411a1c45192e46c8ca1a099a1a4695124a464cb8278bd8a903922c234a516451cb317d52c2056150d0f50416f5647583ad194dcbf94543c2cc274274b0a8651475846a365fd0f1152940b22250f25d311d29a99603b524d7)
(k 8 24 0x1594844988ca4e15a8a88114a44c4c810231d2d2ce8c8772965944294909686591a2144b88344cc094915e55d3724e4544e8eb4d49288a92553422a6b92550499890a8e1333a45043ad594b43a53f1414942329ba7253451c998b12b224c57a424c48a896a2649d0d0468852324b4d72be54ca184da4e4cc9c88c9432ee54ca6a424c4929470b111a2426b95b2865c44c8d94345248c9432ee49d151150449aea493124a24d35057d194b4a98a52e251d131968d8236a18b11662945648d95a9b89ba623050f))))
(br 148
(br 100
(br 134
(br 101
(br 140
(k 6 15 0x15227424431a5d49121eac8c68a901d50c51ac60b2d89320840aa4b83a9632940fe97966388a18a1ab258c97aa62ee2ee93a66122988528911153622cabaac617150d311244cce9)
(k 8 19 0x25e5ad0f13d5dcb381fd3f47c9988984c4a695225c8a8fe0a6a9689b3a0a927a9d977062c9d8925494d4c49b8a6ac626e46a5ebd8b48a596645498ae22a62dc999632e21fc2dc8d23ed2854811a97afea59972e667c8f93731629a29a8f87f26e5cd631615dc5842428792f4fc3165494a26eba890a7226698a76152534122a6b3a2cd1357c564b292d0ac952694b78c5a964848aa5e0f41bd9513f5dc29697ae216f22a979772729d8a994d27e67497a3e1529984b84bad21443d8b3057ae21394d22a2a45fa261152444e8970a22e42449986a2040923f8fa2946c54d11a98a861222960ee21c286a58a1afe2daf64ec2cd334bc5f91f1432c2c684e88a8c69664893b14c0af5c45f899a5e4893f09c0c24b87a2be9085995515550c2e53b13145450d2d1fd27))
(k 8 21 0x1fc8f93f2c25cd2f2662cc9b8a912f22d5f2320bb29c8f8bf28c29c9b94b49c4dc9c8a32623d85ed73534898234528992ee49d2d06b14e08d0da4c84c94e1c52d0991ec9ba5e03f1261fc991276449bae60e214e9c9372ee2ec2ec4583312e5185845994b14a9ca2649d1f014689b0a4dc9394a13248493a5e0995943da2a4c53b04c835a964c52f17644c17652c992b29c88a89ca269d95ea1897822d4f27259c5f9312769994d08b05989f116498bb49c988a5ab217208d4b48312d29d2f12f12f25c98a76a189c8710be2962eca747c12720c3d931276a195e5b84652d2762dce9))
(br 135
(k 8 18 0x12d1130ea5990a0762cc5158547d19038a3e2388c8a62265f830a25a8990a2dcb08992cc8fa9229c9d82351307f1534d49ea5a1665ba4217f12a428b322629cb094927698a362bc44c2a29886b0652ccd8a3224252cc193f2768f83e8a48891ac8fad61135ac0b4468a59332364ea3215f4653d2642748c8eb11f2ce33a4ead613a8d8908fa248485130a59512664fd3113f2ee358b31774f5192ce2263eaea030a322448d1194f49d896a261f47103fa76b099626e13133a2cd1925a5849b87d32d2f)
(br 144
(k 6 22 0xbe82761dc45a3e4b86b1661f42784591b0d61f45997326e428a6a2a3184c8a488dabea691a25a2355103e8a518c29c8d16613a8a996055d3d26a319650aab494d4e5130899969392f12d3a43f8b7)
(k 8 22 0x4d463585050d3d0cb46c7489a1ecbe89a966bb828c658e95fcaf8bf4c42865147494a54455d3126a1ea325a48a846c658e91349ea9a898146a1a2a4ec9e8da57428632c5185d48317e29c286248a190a1d69393532c32c2147f28d312fa0cb26a42a6e0cb18c51a9a1729ca2a0a62949927a0899965293f1594c44a8b90aba3649c10a5184297e898af27e0be14345422a45a625543597e1463f8a1a7e65aea143296214cb4bc4546c429c9132c548a1a5e4ca324e8a6a3e0092962cd4f02d264236524525792144f421423650d5f26e52b0a2361466588d838996264a50d619d234b35dc2cae4899455191350b95254d2c217254ca897126a9c82f86f3a51314547d2d0bb95f08caee2ae599452925852d2628d9391965a47d))))
(br 138
(k 4 6 0x2b4a4a324b40a52b53b4dc294c1)
(br 141
(k 6 23 0x2965746c8bb93b2862b44d4c11772cc5c89509926a2cca50b914a2b51914326a2b4ae8fe09929c56854c395fc4a86094a468bf8aea6a4d8608ad49d1f29212e3055935c9288fa264c47594d)
(br 117
(k 1 0 0x0)
(br 140
(k 7 22 0x50c53d130972264bc44d6b22c2264694728620c9793f1ac50c898f613f1465a45792d50cbb14310649ca392f5ec524292569262649795d1d2684574749592944188126a51c5b92514f44d4b08d14f44ccb09baa250cac8658d952c9685652f28e27c5795f23e599692624fc93a1a1d25f8868d726e29e609310f657c5789f2265a45993f17e9990f)
(k 8 22 0x2b49685442952726a6083289a98207f2b47b0912642b47d0a525cbe82ec65182294569461721bc598a715a9ea868f93104a8bb9321d4589472e62944b48144c20493a961cc9f92f2aa504e912d20c25e54d3b29e564a588f97f0e94b5512865ecb49412be03f9d2a897b24e50d371522dd0d12f0a326a27e4d4ad0a30ec4d4b5b66a18a515d31c47c29a408b327e2dc6693b4b41664fd2d49c0caa687631c399552827489b84ba261134dca524e504ac9314344dd2113a468d08c112f5444d8b7a6a878b1a4a0e63a44cc6b9590cb4dc2ee32c5b8a913a245331725649bb0a2cca69692628692721e44cbf))))))
(br 151
(k 8 18 0x14d16212ea095905496208125d594b45053b04e44b91a968528c794e8f8b1a3264a1a0e212d0e20e29097223413232aa28f8a4a1e1468a93d23606f15a4dca4a3610a07631d1f29427a8daa62ae10a529632ca0971f51f2a62ecb91652da286aea9624249a3249c4dc126d994950d3111918b4f49393b1125849895f4340fa525191264b45dcb794311958cad9532be8f9314d4d706489911a8682b28c94e324811661921d93124a4d4938a2a4214a248868ca2825644c9352a4cb)
(br 100
(k 7 16 0x26a0972cd2d2724ec528be1bc27646a7e1b43e846a9a47c1322451f25a1f45289d92d14129a53c2cc9da5a32d5f14d2be8991a09723489af613b09750459abe32c2824687d4b471052a3e32c4188f94e2962c51311f4cc5049da5a14e5d89b966a189685049747d1909713229c4184b9962a68c92d1665ba1a25a464c694d23e98927)
(br 154
(k 7 24 0x15a5251f051a42524568ac828d155249fa6e4f41cc1828fa6e4f4a4a32a192709ead22d245450d772a62a611f0eca1aae19c851571dc20c4b9371822cd8f1532fd192c222430422d7729a2255902dac1a6ea68b32962da2b4b5a2a2c6ad88faa6a489b91915a9081128f84896f13ea684497e25d4914a304ac9774ec4842657727696a360a4a6ea194d4c4748810ad11b14f0fe1d44f8ca8c88c9311121d4a498e14e4b48144c4e925)
(br 88
(k 7 20 0x11b07b15a28610a56a3e378504851b25446394a0ca4988d93205451f5ad432362869d8a504ba3e909466b89091f22a989250529d23649c8534e92b24b93105fa3e4dc9295914a4c48a9210afa5a174528b731e8d93b1262bd410de25a1d20973a51f2662644108f9d25294524e484ac9312350d0a314346d0f09292e89825d2d27e17e8d93124e44d47)
(br 157
(k 7 22 0x172169524ad8b92ba4549eafa5ad4314549ca88c703789e94a17eab95f28656d4115a43c1bc5296d31e0b93052745414a8d96d15a57c1e5272b643d612fa4b447d5114325a49d5907b22a25aad8990573041824546f2a21c4ad485370289322245c91b099236a08938a5564236ac95a8681951f28221a969590758c14351b24e7485689b23e4b4304638a343c2951521a18e4994716e46c40a6217e92913)
(br 160
(k 8 29 0x8fa4e0c6ad63643ea4e1b2b68a9a868d8a188fa3623651a7a4fcd726622a46d21272046d4335ca292118e8fa5a4c44082346ba3651c9c9432e61969b86ba3e24c5793122a86847d0d18a2549391b49425c27a6b95326e25c4998f13a334a29312fa2dd1f14f57c2cc23eb5893304988cb2b63f81944b8fe47d0d15910d51c5b89317c236b5a2a23655ca50a4a364f8af27e136234684ba94a524c78bbabe2bc9f8de08d90a9b9272ca524658af27e418869028c8528a311b47c74931121236968cb16e4e428d150d949c3a50d24a204bf0a4a3647d0f)
(k 8 25 0x484525592a24c450d772963a4b896b0a494d4dc9691f2724c51b04f4a68972864e4988a55651b12747c96a1a2a292860d372928c82a2a191b29e2a2a297b2da49cd72b20a546cbb9690bb4fcac88124e4b5192624e446426e4cab24e4534a526249d0d1372b255c498af1964cc9394d0b923653450c8697e4dd1f11a90aa60a79369b951454232ac92512521a96a262d60a550d3711a0a54dcad2b2544484ac95155c9e87248aa869f94b15b4c4749270ab91f2624f4a988d25a4cd4316e32c9c8814644dc90939262a692502fc65a3e5648a93126ea68eb28649d0d23626e54d1311927e3a49693121a4e49291b2264557157c2362249f84c996868aca26a385149b959262306564a296b49d431d2484529472260a393729e3acaa93d28a564e917f4b5190e9484a6826657ca6937294969d252d1f22a12e8993124e868815940bdaa65ad43136594a5a6e47c5655126257d0f)))))))))))))
(br 117
(k 1 0 0x0)
(br 106
(br 101
(br 136
(k 8 19 0x1a4c92d40c096a9d8a112a64aa616e998590c91e454c89079564254bb15a18c0274908b2498692355909d97e22c6309396a648b70b51265482dc3493522c9389d0c92d41eca94cca51270a52a63245d9262a42844ec5494a5b89d94551c14a4589d12d2a5330c91f4294cf1cc18c07124e43b4e2a5530a916e1ec831490d25b49b85b9920c252c52cb728a45553098a1e4b4a94ec284cf10f020d3b284528972b65b94709291f4ec730e2152a988a8fe1922a44c55307f19e5ad152b69a82dc87a76ac818e5b9065b42a5352a6a7b0619e1425a4968c92dc2dc952da14a9a8508832a43245489d8f64ea665785a832421d2552ca2857d3f08753c578a94b53b0af4dc52c549372daa38bd89387f2be2a4b50af4b449cbb0f26783d87d09d0e629c57ca50fe276968a9a4e498af2fd13)
(k 8 19 0x3ca2a14d2d4648b911549c930a156c67410f454a096e5cc52d5f0ad29a5488d4c42bd5512556c8314b26ea98928caa625152b14b1834552d057a1e16e2625c860cb72a44ed5f08758c4c55920c172a591525a32e9d92614b4545aaa649d0d05caa2292938c921e0eaa0a660c908329a2c6beaa29589897257ca792748443c52416aaaa66484648b6a824dd2728a242c192d0cf14d1924dcaf86489351d2144c2fd3b0af09d1cc274831835442d289a424ac535534c429214a5a5532da24d3b16d15e2445b47d0a921e56a621225043252d26e9382b4a11265242749d9924b427e3253143d1345535))
(br 93
(br 107
(k 6 20 0x4181f87725e59c9f92b24c2bccf1162464b88f12325e4c848c951ec25c5550c5a8ad1430b90b948c632364ac67a4e21c24639893112264438530c620c8d)
(br 92
(k 6 16 0x1529289289f4b4a192748c8a8870b4a2a48ca0892a629d89da1a04c52d654c287512e5941c450c938c65154d05dd4318cb19135f41c4ad48c48c48d435048d838a8e21d21)
(br 137
(k 7 16 0x1152424b441a6a2d45fabe2bc4845a8bf33c3254708a9922d53b0bf49459c4b4a29592da574b2a862ce9a84853508d4b45487d5e424c938ad13e5244e88916a2a4468c94c4262468a949474a4626e2ca6485489f93118e524c91310fa50ca296a15e92a7607b2bca188d18e9181ec7315e49cbf12728648c9683c87d1cc5485f8b50fa9883e95e15249c438549924d4a58d64f81f439a8613e938a933d11)
(k 8 22 0x2aa292484a699212e328484632fc485350974b5230f22345a825419ea19512424b4939355242c8971325787916a23545054820c5a4a092d4944b52118d8312528a25a90a9a29a28825c6916c29a418928ea0ea908ca1212744a86933c534349832fd231113245a88d4c4a7868cb99922c6bd9370d6514292097255691822b4498651a4a085904946924c1c4939312a24d52322a5f83e9320925484bd1505509d1240c6a18da33e2da2222a4c99217b2ae64a1a5783991a1d208e8896a9d81492b2989351322a49293b48c4c48693532412115a2548348ca08c91322a49da5a28e26a9d9312fc9395e9591b))))
(k 8 22 0x31c5f95929e4ec2869081c4bf544539352625645494f24e52820c1cc8b31cbd95f24e01483f2fc5686b2562bd2108b0bf484cd8af8874d495a622464c5250df29c2045f92d06b2924c45245f92b2ca4b54b48ccf0508ad15e325492428a83251514348c52491ada1fcc7095a46454a58c951c0e62a5251150a3a4aa585299248cb08df4d496a7618e74891806327c5b2a65f85093316a9389a98e2345485a8c715e29c6b10ea5848c5e48d2fc4e8ad16a08d1cc29eb698ea58514b11822b58119b0963e8870c71925789694b33c54a760852fc578f609d14b13e2d47d25a62c1a4af12d5c4bf016ca11625f8b514e2bc54a7621c8b4449344c6b8b7)))
(br 100
(br 101
(br 136
(br 137
(br 115
(k 5 11 0x21a2945988d26a11a5382f95222c5184b8a91bc22cbf)
(br 67
(k 7 17 0xb51312be25a166b68e93064b9372e61aca3aa61ec12913aa28578a62daa3aa65c45149b8d29a85a86913a2a62b87b46416a274cf13551c1190cc4993a2cc37c7354c49d0d14504e94707d4c5352a65848f95e0592bd1903aa325d89515c1cc868d2b281b48695e2844a8869662d43e9356240b9a2e4e94e2242d49712a13a4c8a2a522da518a114a2be598b68b31cc51c5708b1948d)
(br 57
(k 8 22 0x1ac7d5943489a9126242249707d18c264772bc4a9170af22c0d2998970de62493049aca5183e8a91be4ec14d2bc2f86f4ec7b1464fc49aa612e4344e87d116bb82be5493f2ee50c37a7624c8b96529c4684985f09333c5083b9161bc5386f8cf1ec1164c47b22e579760ae2544b83f0d212ec484b02baa60ae8c82f88b8aeaf8868d213a0d2294a112ab292614324d3b11915237850c24a763d84e87d0ca2541f57711215c3d99e14614249824c37942448a50f64697e21a1f4b3)
(k 8 19 0x9713a264274891ec33d8909719e06793f09e4986749c2a8631162343d94223628a8686507b2743496a26205327413c9924e224cf312262a995e0af1ec4c88d16a2764b933116548678b691a2a4a99663e84e81522b8a9a1a4b85a85d97e498fa1522d5890ee28c2d48d14e8b812aa69450fa9485387b05923428c458c612e5789994d2a49d02b8248f694a5a0571421ec9707b22c266b492630e468468278971421c43d8ea07125c938cf1849ca8a24e2da3693a0f624c24cbf11ab8a1a04633c4684f46ca5))))
(br 87
(br 134
(k 7 14 0x5b94329a504a395325a0a313a97a8a1314bc9c99e145272a1a2e26e8f82d4b70a545c1cc6f898a72678a914519e2a497ac69981984b54316d554af99e52c33c1990e19e4cc5096e29610e5396a2da9ba4e1371ec60457d5d15f4e47f0529314cca914345c33c870751332a4509792dc0d24389799e4dc54d4d49d3b)
(k 8 18 0x2251714304e9291ec6309d4bc4b8a34eca78948971bc4eca994b135276af90e26622ea196323c2b63e96e16e4a45049d49c454528a916a22420c4cc3199e54c9789a90e07d21d270a914522aa193345c9d07d14a07d52c9995250c19e4cd4b07d50c9d0b48fe44a5298843c9496f14613a9983ea8a1a4cf14b54c25c5096e2763789390e24e2a6549410c62dc34a2e3981953b18d14d26a4bccf09d95325e9a8d6818ccf274a9a86139274a95b4594a9a5a2be52c8724e98a6e15b50cc29931175dcb68555430ca5b52712d2da988a589699e5984e94625eb189681fc570d267867a5e45c1b4b709d1ec2dd314cd19))
(br 82
(br 95
(k 7 15 0x938a308a88c88311a4e8554c44cd276941460f92e131694999272a428c54a76514274275452762345cca1a1e08a248249520cf2a45387b4cc2a446d1528d7104693a12d23c4e88d0f620ca909d1529d8448aa2763888ca8a04f2742d92114e93b1621a154a1)
(k 8 19 0xae87d0e24b41841d4632ce1c50d5140e23ea6a0a721aa28e92824d48c91a0a0abe2748d0e209e9a8491d29d84587d16723c4b8238a711a499431195044bca090611e74a4e07a09d0c53501e94b12496a321430c61544bca71240058149c2964d4635a409a3491a9888d89491b02ea76c5a1a47c8c84a87d0ee16a7384a44e9155a48f12e11e2365a88a84a0931249d86e5c41f0458572c63988a92e8788a846ca992962d5d1065348688d28251a6208f09b8d211e2b99e2763d8e74c4a0a662822e221a9991f26e39c8d89e25c24c1f22a9381163984984a99e54c3d88311e39d3312925c46c9491528c4a4b54c5a52a423493893a522a41169391e28a9b854a9e28a8d84543a82492622a4795249c318a128a21c4685b1129882380ec8d1843a8da0fa0ea1f45483091a25e9691e0ea4bc8f8610a749c1d5454342665492715c33d1b2d426e11a9895246c7313910d33c3b8e728cb3))
(k 8 23 0xb512e4687f132af89491b05f5346850d2a4b6843c999522d458d5f0a953c17ca781ba364348d52c4bcad86312f52c45846d312d487894a7e53cb70970692a42a446c9712c5f8998a92cc50411a9e12e5184b8a303c5b428c4b17e53c550a91660fa498a30dd4314b21c2cc52cb508696608308e234b78631531d29d917274264b31292dcbb0fe04993aa582350d0fe5249ba764b81f4b328426e5987d12a29c8b8891be998a59312ba14152c9b8a5a624e8e911926225e9993729c3a4538cf0a74353b0678922961a5311124a84e85716613a7492e5a90e16a8d8bf13322a52ca90970492d54349c2dc22a9391b25c5f8951170fe11a9990f03aa6243c99a36454a90bf28c49c2ccbb14b2749f93722e28c870bb4ec73))))
(br 115
(br 134
(k 8 17 0x5942ea5489214a2e8c4a9a2e2535270256a29325b8bf1722941bca911312f2765495f55c276d19469c8ba85ba7259430ab225a22a8d92b5a415f46c4bd4325a49d31584286286a69892729585ba1e14a98843d612725dd5f0994549ba820690da1e4408914c449c4f4a92d457ca71321c4468b945c2348984b93255c1d425c9316a488938af9274bc25d4309144cb30b516e5c8bf12b2265388a8b528c49c598a31430f60821cd2b2a62562f8fe1462cc2cc5f26245450d4d12b45d2f0d19222964ac532d20f451849d3b1fd9d2a529)
(k 8 19 0x16f08f10228c54a5a50d5104891a11a9388d9531512fc5195229a4b88d88f5bc1d44693529c234810a3514154a88a691a2a4b54c43064cca68a3544b902d53117c0fa5485b28a14328cb525c0f44687d14e4484b8a333c4c4544a32fd2906245192d4c4aa88f2925494125209a28c529415ec5384b4938e623c23d2f1894c4a08cb92d4a4b713924eb6854c7312d4a41cd4b12b23d51085141252a596f2cd150af94a1ec1b4af894a9e294b504b8de294af9272e40fa5297e0972542865f9460e65299e0b22fd15011a67ae22a52907317c4a53914745433c4e5290a512433c6514513d3517259a2613b2d4548b30b72e445c95a6225aa3896a9205c8e22dd4328a4cca592b50462c4c451a864aca58b32669782a56128a9a8a1854a2e053a7a54a6a1b45248d2fa11296a364550f))
(br 139
(br 137
(k 8 18 0x5acb394f26a52c6794d2d25641cd5105285c9be33c438bb15c24e2b92d25c2756114ebb8e908706912e29d771d25f44c57313d4b49494b43457d2111f26252cb69272a21324a453a5a3a449d2102f8bf4fc1bcaf19e8c89c9431434a4534a8a5a17610d4b4af49c4c4af9512525484c44c4af12e5b53d0bf5141d4cf4645715f1573325b5192d2194408938a943469086a4e33c514b69312520e286ad2252968a917d1bf4f4988a14644554c1c41314649128a5344a50d2d43489513228a434434429212fca51211cc24ca108c89d0b6aa64d48f92d28a9088121a21a9497e29ca304e92e4382fc6d14514e4844b48912a43836a3223e9885192d33c2d2a28d21f4bb07312e2948c89d2a48d)
(br 92
(k 8 19 0x2729d89d827569296a192b04ec34a3e5dc2b9414f5511515b450424cb74c409298a4e8a89ca8a56428a5644996e1744887516a28c4e8a505d29a9885babe1454e4a684e53d12e1553102ea62554a593f2665158d1314554304e53357caa94b49d0d09c8aaa96868a18b7564a79452a221a9591f4a451457d3104c46354c47cb724e9d824cb74bc8da4209d27aa192d15b11f272bb92d12d4bc970a55b44e45dca095925cc992d4ac23e4bc9ca7a4ac23d6d2b629696a9e2724bc23d774cc5142eeb995352c2fc6f8af2b6a193349c50c4f4969572da4e55310e28697852a4e0d2999414fc2dc55c4b86615721455c5d15c5444ad534e4625411511a450d2f4c519)
(br 87
(k 8 20 0x28ca98a9a960488975f49d30a56d432668c91f2c20a192e14325c998ae0ee27a4083b93a67a321f4a685043293a544449690d25343ea6a09746444a3e0cf29a959334b497a8a09d53d1509d018c9d455531435143e92d266584a6a6215550c9e82954f5f46353314b4b428d1f0fa5344c48ca56948a788fa8a286988a18a68b74c4ac8a1a4ea9a4211f5043493527a09d54d3125e0e690a760a90e625ca689ea72988275894548f92914115329a50d452fa4a405746454cb729a50d4522ac48a18a1a8aac82b8455312aa46543152bb898919106978ba94d1415148a8d2958a9919306a582645499e2953314d1550832aa8ca8625eb996f095a32c48198c78965cd3311915550ca591529a34a4e25e4b451854a6222a272b98a69571451cd531314cc518aba86a09274ed0d)
(br 82
(k 8 18 0x5bd4507125d1923629e46d2121a13d28a4351925a262908b0a369384b51928a24e86a9623e4353b02b8e62764c42b91f2be0d647d4b1191bc1c49724c46424d0d20c54c9692b1533165849989ea522e68d8b54c48f88c92f4348791e10d4548f91b1532de4bc9c91511a534b091b16129a86846a769884ec8da6253446a9e5195225623254c8d2421d246427a5c51931a4544f4aaa524b44854d54cb081bd1912d584a6a1a98838863050a726b43891a2a622a8a28a262262544a2a32a9893a36348989532a24d4969154ec2ea9e91929a5144ed2115f29a4c50d063585411431522820a34e57d4644fc8cab228a9a8869454a49682350d49c50d5b050a8a4354b131232232a2a66139514a589d53c4a4e9094a624349c94d4544345d4b09455053b5dcbf)
(k 8 24 0x690de8686786d13a8c8868aa17510a2a51922a5f88ca6a19e2844e85494e28c438c622a4a446474820c854555313d4bc2154d1750a75850d0b7915114868ea14224c2e84d19e3496e16e25c8c8a910a3a48d04ea1a29c448e922a16a9884e90d4ac4289904992122a46c2fd0d04f4bca711e33c4cc870c60e24183492a26445454d1912922a968538bf43427a4c83aa1a06653a5e11e4346914d11b4c48d12f0971a4952dc1264c45f09333c369152749104f4a296e2344f49d08d46c9690d244a102453143450ce92563e8319761294649589ea3609325c195154349995205486d24c2e85f8d22346f88311e26417c6309333c4384b55325250454d1505f4344647490d2344f44c99e5b84993a488a597639a4e05485490d0e68a843d0d0baa364351525e5b8a69022749a8a891a9891f2453b)))))
(br 148
(br 134
(br 137
(k 6 12 0x1722bc0cf50c50caf18c50c248a30c20f4488e229649d5f5c45c45c4678bf50c122b8abe2d48d15228e26233d5f0f615e2e47107b0971462bccf2a449c8a87b5c453)
(br 147
(k 7 17 0xa58499222b22f6989550af098896488a550c54d5d07510e22a49ad69785c8ae2ce2284382654b1064891a29a2fe97abe0ea0978be5aa961142b8632ceb1849848824c912cd2f0bf54c4bc98a2aa389788703f9224c45cc5f94a49a6608354c3f9630e64cc2be05f12e5543bb42b9a5e25e8a811c4c9222943888a4985a8c612e5b84991a9d85781f4650654cd9909e266b28acaa6454cf)
(k 8 21 0x2644b80ea9790f2561542e83da664883d93a2353112b02a45d464244b72be98895a1e47c5f04cd5f0b950d311cc0a1a5eb29325d41fc2ea54a5e25e2e8874c47d04c54b2865b85982a5610c2a86d88d8aea02eabaa594312452d4d4c52f095aae5348799e16e9995e0a591911550d311772342bc870a5a62c58bd94358c38a5e4cc584748992721c5712942dc4ccaf95225e16e4c43187157c488ba85d15f2661cccf2a42d49722a5789989103e95e3f90e27e45425d5f0b74c4b90c592633c5787b26628c9c94a1392a44c91a16a4542f6454bb8cf4b45a98d326234b194a4845c4b907a55c9c85dc468cf4b48a91f6742822e4614cf2bc288971fc6753150d3b)))
(k 8 20 0xe912d050d2154cb28c60afaa690a4e14a388a9029a421f4528a6a8a2cc4b4ce8438a61343e99e1d24a91a5dcb8a265049782dd0f4ac44d31059a6244c438a285716613a3d88d0450f62921656359d35a468b28bb5f413ab2a6a0f650d3d19d2ea274146488874f57744ccf13d50421c67aa60a51ec19d54cbf27454ccf09d134598428488e246926029e378b354c25cbf24cc9a260a50b316a2e89544ccf27e968468b92dc1162cccf0f6504578b95741462e659a6224446d3d25a4cd2f4640aba3214a232678750e61fc43852aa2225311514ec5b83fa4eae89117414c4aa2612628e9884894f4bc17e8999e33a9d82825f8c64bc3f85289d97e67a8607f19e9889dac66542954f2265485c8a5922484a6a4e4e85289117210e49c2caa191b2948985292a0b9254994640923da760f62261eccf28e4bd374b515))
(k 8 24 0x54c51c8988d16e5449ea564fca693314d2328f84642cc8d17689a421769684dd132668794f25e143434af09d4544349c92d1762dc27207f485152bc7499e9d82cca514e2dc0b315e58487a1a05495e8795150c4294b10d46c7484589e90d1465489b8b310ab28ab87f10628c5096d27a578418a314a4ea2a15e53d2115f5342b2624d1a5646c7d02ca1a43810c4e8854549087d29a2049133d2f226988133434af9652e69084ea724b49e94f23652ca89490868a916a244a599e2dc434870a1a1a579594642ca8a91b4c52f11944d2704f40e2a18a5013a762bc9995221c5ba1a3a41fd2111521a8c8455312442624e4af236244749192a2ac94f10f16e4b48d8915144c52733d2f50402744910a43cb08e933c469210fa5353128a49d2f23e4ec29a59a269a8b9)))))
(br 93
(br 137
(br 136
(br 57
(br 182
(k 8 17 0x51c98a6e5a4ad94f0a18c698a9186293a2464694f5145150d09196f2b653ca3a725a54d038a8a8b845d45123524a9a3228a57ca78c72c233ca693121a54d3b0988a791a465454d428633d3126e1c45489893b2be1b58d17122e54ca68a9ad29184c54519754d191350b3234c752c0d65cd5308d43491863a7217333d371532e6af813e9d91a655310c726aa581ec918aa1ac254cf1664c54513b18aa1a5a2a60da9b848cdf21a50c48ca1a9a3a450ccf1664c54549c50c9c93519f14548c3f25a4dc48c48c3f49cda84989f5cc4ec0fd2331413e6288d1ad21)
(k 8 20 0x9d18a2a42644a89d14224633d2709f2a68c89198a14234833d2706b534628be2a4390391465989d86784ec67abe5fa3625a9183ea7e0693143f12d19748c5e41543f57c5153715f29a8dbb625a2b68d92109f0b6eda86050abe2fa8e29a146c085f8955145484f95b2462a47d6642be50cad93e52ca9865c9b94b5bc6141c4cf57d3b14c22c6f8cf0cf4fc4388e11a232235451231f42a4692cc7b0b304a8aa2768d8f645ca702f93f079116285450a32cc27c5310d1243696913b146538f631d3116508910a264469262541f445c4991a4c41bc552844fc5f89510e234c508719e598a284398a1f419e37d450fa1c867a360f69893a21a1f4a906f10e49cb295f29d8312712733c9f83ea6a314e9))
(br 52
(k 6 14 0x18e5148d0c75f411a464c74b45f49696d1621689a88d8ae07ccc8b685a0ec0ed451d21ed53135534514a68922bc1620af21d2308733c8d94711a2b87b27611a63833c438ae4ec6387b27d37)
(br 87
(k 7 15 0x1f52316d33c1f5312fa28aa68a383d8ee25cbd8930cf0ec48c47d3b28ea9819ea18591dc48d5312613d310b109315d1708f83326e6285f16d2629a92707d4643b89887707d1aca927c9d1314b44b4464674be8851572a49d0994b47d0e2535290a5a8e2629d89893b4a467854a2e2d290898a4e2b64c46793b4b50d)
(br 62
(k 8 17 0x4b49a83a52d54c9d8990ea1ec1ed7d05a8d88d2da09f24651c54c4aada9b87118a5f45989307b14246825ca10aa24c9912928e1dc2495231a5a4679472725242857d2ea13ea2a362b89a850c4644fb1a485351ec13e302a9a32306938c55145143a9350c8a6a3dada09f27e8c9695f44642a56925226a98815c9f33c11498a46d683d93f09733c152a992718a9886b0851494c43d8990974fc358cea520eaada4615311c5493519d2da62a8eb28b48b68952fa48494abe19e5a56516548d7727428e595450991c45b4ab87b23454833c469174b49893b56c166938b51772742cca91434a433d3161d0d)
(k 8 16 0x2085509693b23ead8b693b2c203b5b45509c2b620a9a25a90a1a1815c4464c08950d62bb5226e2481ac4f91a2da9a98e0b10991050d12d15463b2a0a92542a69cab6584a48ada6a2da8c93a26a94863863a9a0a71ec53557046a9a9c8675354fc9393a08d5352904dc5f15d2d07b30e5c50d4c415c9488c83588e2322d93a18e968938b116a8688b89f31437c3d8a30ee18e9d8b323418e46829c8d1c451849d0d262588df1d212d4ec9184649d27c7b04ea8e24cc19230674a47490d594435890fd45)))))
(br 148
(k 6 15 0x1523742a84292d08d97e4989e8612e41ec428fa236ab88715e8c85ca725841c54d05191b0fa46a42146234a59310a32e428e56498a86549274340ab8daa29594b41e82a8ba4c48689d0771f4e9)
(br 138
(k 5 9 0x4641042a88c97256c7305188c882c080e663946b684e95e2325ca72242106679191a523)
(br 116
(k 4 6 0x3794f09d1651f4cf464a690d)
(k 8 23 0x13a0bf13e3984f98a0e6a4a4247c9f95702bc991728c84653514b1194d4b88b15144849b90a2325153106d0b321c3e98eb682c49a95b28d4d16511968c26587262172b88a92b25353d1ba9c86e93d2f60e61ba68c5893d23e9c8b962416229654d1f286a29595c4c682844eae2684b496f2b254ca199526eb682e55b13954c9b94313951415447cc1a8a5a45c9435c430e54d3956434aca2ca145594813121cc256b2a6e5c45ca3218f47c9e8c5286a680a5531432e49ba4223e2f247d4533a1456455126e4f45e5592429a9be28a484a188127209f37cb918e96a4643413b1cd2108d1435146e9271890994d427caba7a8c851a5a5dc5a4968c514650c93a1a24258a7207348c48c21c9d87330a59d452fa11f514a9ad21232bcb94e420435a5a15e25a44a1a112ad85e5394d44e5611ba24e4ec1cd2d0af25a3e86933c07354d8925a17235a421575642e5892fa8c9be16914d484629514e48ca628b91b)))))
(br 141
(k 4 10 0x86895a8648c4552914357c8c97247c50911)
(br 92
(k 7 17 0xa180ee8a95f2724a4454a094525238a3e91a764c49384ec1412653b50d1502c51f4e5451154b49495906fad2909271ba27698a2e13d24e4dd2313e54ca082bd2350c9794f2524fc5993112345519028d2b1be3192f1432522529d8e2256938979174650d)
(br 87
(k 8 20 0x2929c94123c9b89d1025449e93513704c89d02f93a6058d444264552e6a28a2a2e4d51904ea2249d2925a13708323c6349d1371745342a4835240fa3d87508f274368be1291f4b74441832749485727215439a220ae8b129a8893925eab89242a6224eac898a424546e8275152da5245f9370a093711f18c1ec47c6329ca783d9062fc20c6043e9311ec4fa862624993a16e39a221372625088914327420d1725e0925488889d11245c5d083097444408891c44444bd2716e4c89ba52868989372525149693d242455231ba9d8464a9a1a4d414f2650d10d1c4a2a5e48c9084bc949328a84c8f61212329790a010e67a1a464834bc2f64192128a2652924623c55c33d452a256c6e9352622829692924628a8ca2e10624c45443531276515292462f96e10e28a28aada2e4eca78dd37d2b)
(k 6 21 0x13a11e2c44e8b9a6e25c25cb33a4ada2220c0852cc23c60d37137465a90b322d112a22dc7493b27a918a6a2a4348b8888dd2624348c91725e20c5988891f22ea994e43823e9d8df21c8ca9622e4348aa5693943)))))
(br 89
(br 137
(br 116
(k 6 17 0x10e2c44a45a89a13f21c2642b64284ca9622c9131c28c2b8d246c8d0ca0f44b45d12d12d464614a2a5251c6d0971292454d0cf4444a4a50ada7e52c9b91b2564a50d)
(br 136
(k 8 14 0x26251d4b0d60da214af24c4b4498651ec0f6948fa03f29656c4597e4fc7304ca6628a91828d1f4d44e47b21a12e9484c92949c2523687d07b132468a387b43463a96738458579ce19c2585f09747cad95f0f64fc8705287b2fd1b09b90a4a4a290d11a10a1f452a3610a3c85294621a4a4e706b21c56c9927c48c328cf886b123d84c93932649c428a956c0a14355b4c461c1a4a28f656c63a8e2ca132a28b51455f45b4c72521474dc63a9aa584cc9090a1b48694518e2d45183e93224c27ca546ccf)
(k 7 20 0x1ec9b8b918e454214a28d639ca390d1471195ed29116073a8e28a94ad64ac39d4b09956c09a739214d48c8518e70c752c07a4ca5651414295a422da0ae5186b4645ac0994856b25a4c44b863a2a2d83b05b12c28d1929606798e17c8f8af26225c5b0760c72bd2b61c5145c8d6ad890873a2a4648b0b597e21c4c851a523da469c8042a5a4f97e23212d2fc8513211a4f92628a8fa5201cc9922a1323e8891872152d13528a90a521a4c08a133d1b)))
(br 141
(k 8 22 0x2620696049e8910318a499e548b113928497a626e93525a5342a48ca4612f465294543e9451d209a92298a4244422a4a443d234c48f927123464748678e90e922a06347f2b6428a117c9b85491aaa89bb0a1b4214678fa12d15d2a4cf26a352a688d1342fc3989329e4bc5490619e638a74c453c97a3e8894a09c86798e28d1109799e9894a19e39867ab20a933c7d0cf49d0d09490a2945892f2ba23e8c94d0d224c24e5ba5a27c918375291265348ca42434b9)
(br 149
(k 8 21 0x989460a09ce49c8c932132638bf28e86890a1e2824d48c8a323c2da0992bccf43419e98a2a26246485099099464b905c87b4344390f10d33c8f16d0bd96d302624ac90f43498952524a0852c8f27247cc52a24d44d4852461324a42a8c7454e74bc25227ea6a2a43ca093525a5144388a9721392845cc1c4b914b1521fd1f4a4a292d16b3064bca68a0a8e25e94827826a62c59ce8688a99e129454a2a460dd4a48792322a122988cf48407d4a4879724e49a8cf4641ce86a4e5b8e9)
(br 145
(k 8 23 0xa985b9ba524a886ea7231c2dcb912f49c51a2a01325c8a10e65b9ba534b6939454878a32b25154326a18b454a594521e4f52926e2865349ca6225249c1ac94a9a23eae893ac64b423436ada29211e29639887234ae85b9270e23e92d51423c8f94a4dc5145b8a98cf10e52c2f916046a96c685baba948b68b6a96358ae8530a5514a98f628652407d11e3d97e2dd5356c0b133c8b4dc15e4783da6e152948870cf2969388d16ebda6211a50c22d8b0a547cb598e8884bc2b6488dd2dc4ca1e445211111114a4e90949275749b84e53718eb6831ca50fa2ba31caf18a2d431c8d5148a8911724f519)
(br 138
(k 1 0 0x0)
(br 161
(k 7 18 0xa518e4b4525291164dc4dc63812ca533ca38b74c41f5190a288f574a386d25e4a417473a9a0fa8c897ada18e26e514cf4b48f95e99a224844dc4b4a585b98e16e888988f62fc08356caf14a6785789f14f4bca34cd0d1190a2815e988f653d7b11926253c9ba9699847ab688897a1a4850f)
(k 8 21 0x11f01065256723e5789b94a99861153514c0a222624cc1354a42526795f11a2f652a6218aa28b70a52da515194cc1335148f2524dc4dc36aa617e468bf96753496a4e88816ec585792924e978418a74443da662664444cd2f24e39cb9aa604c88f14667a664bd374344bc73a3e4584a567232484978a493147c9bac608ca6653c49d3725e2323da2258c445531114843593d23e11f25e28c49d112529985b97253d0d5ac12e98824e21a3995d11e2a4a4886a6e678874445b8b926a3748f84451f39c4dc8f8b71ce8782940b50d0a54dc33c9f13521ca9a222dc5ca3299ab609892723d1118e19496854c23c3d8715141cc54d31524262a494f4a421d3709b9522343894a1165b821c8d16e6382354518e294a99370af0af31c5cd372a6b685b4af4b44e4574a94c5190c724e18e2d54526e8fa2299844444448a4e998af1ce8684349393129a4dd292e54b)))))))
(br 81
(br 137
(br 115
(k 6 11 0x408b791b4a4c085351b5244b90d22a2520bf50d3b0654d4434b691a9c821ac495b12ea188d08d22c11a53a368880ca9c94e50c1ed11246294a9)
(br 111
(k 8 23 0x3d942a994d26e2e4458a6a3e5dd3904ed6f4e447c9d88b21cbb8cf56c54d3d2be07b10e5099329ab189cab22729f83984d537135514af1622d44ac3297228647c8116d1729caa2050a56a988b172968e909d8af1cc5c97315b26e628651d21ad2148c2769c84856d4b416291a561722de19450c8faa63152354428a958b935e5ecb586b2b66645cc9d90d2b6329612b20ca90ad2242af8e91451672e51945c2b6869230a98aa9b8ad8328f64383d93a0f617c730af24635839808756d6d14e3986923e4dcb10ca2d4548584a4b3e2722a953123624af4ed11)
(br 103
(k 8 21 0x5b15e12c888889171a409f4442f1354dc874ec224508954ac0a18e227262a7626a9595e15e087234235354ec22e46ab628a4344444450d16c9593722a629620890e61c4b112c03b2bd1112e3d88696a41813127c8b8c7444a888d15211a86a7623215288a4610abd890a561424ed150a9242545611352325ed290c53a45f119119204909110655146381eca92fa2949ea524344683998a2d46b07109309f44465d3927e54c7312223410a0c6948e61a4bd8f604e8e688ab62629597e1294b45493528e604a481d12d43c234388e921a9d86900ca428b127c748e65ec63a222851b)
(br 95
(k 8 17 0x22a116a683d8b590a9089aae22d629a45a7218a958ab8a2a5612c96a2e29a5440c72342691550c50c4f93a47c04ea729093f1ccc548c48c8aa7a1430b9535214c448d2d4ec8d8499310970634ec4b4a6a2a46c458534910b22bc528531c45491708b15148c5ed1507113124d1b4654308d47d2913b2725ac2d2959290d222c8d15246c62a1a0b7aae1949f04b98a12d26a9889724c2253f14e15724c9c8a92953b0b6a6225c4ec8914e2955b049aa656caf03186293e624bb8e62bcaba460a54b40c512a9686291a39a7607450818a968e61940fd1b1314a45f12d14a348af0468e6294b28ba11a27e628934347b0c522d11)
(k 7 17 0x48d1513709f48418c8789f0b64849d88348c8682647113b2c48da2221a8ba860d613a2763b9622241347127a9a82a6c59292bc28657ab64ac8da32098a322755322a0da1c4b129c45450c7489a9192222225790a13e48d154b41cd0d15424221a7489da225ec8d888a6a2f8a714a4648d)))))
(br 141
(k 8 21 0x8f02dc96a2e8a89724429412b1114dc8c88d12a5285b18a989491262848f33c0932dc4b8c51524894926e33d3b050d3d2523151721e48ca693511a3a44e9190a9434b78234ada221434444449b92957c8791921448c8b91125c3469d9454e425d0d04dd434c48ca2a04f5312151512947ca9294bf1230bf45c45c8890d1112a458854854a222225f8852766784dc3899e47c8ca2a5285f96e3489d8e92324ac5882229492d2949085fa322c46289096e22e5384449e9292fc628b106f29c4f4b71428a848a1a988e622a2822dc29c4a4bf21a9888f07131c2dd2b45c8c816e8ba629197212a1ec3688d2724541bc0d68889ca2a8f88fa1e5b8afa6e16e4181cc4894e48c29d1514a4dca9041a22a182dc8331c4d48f06253127248c4ed294544694326a09ca2a9da1a07b1cd112fce7)
(br 134
(k 2 2 0x958cf)
(br 149
(k 6 17 0x692dd1529250494a76484878bf063a2a5242b68a9212ca5c9371395145154121e4a4af02bc4197e9d92f11533c7494a2da2e51912d5642fc418b923e2a28ca629194f)
(br 69
(k 7 21 0x1370275431522dd151154d4969292423a44192f14e9d95928a53c2e53115b26e50c48d592a651c6794f26a4bc948a522a8c933020ca511f29a5b4a1894a625742e92d2bc4b44689d0d2514bf13114a4dd3b48c17c8714e53d11)
(k 8 22 0x31c398a72c221c5b8ad837c28a8c8d63a428a358c72de98ab623e9d82e55b13916e37d4527631c2e5292fd1726e91808d5b49e95d2be9d8c514e21c6392d3a41ad192c229e5b82e52123ea192f137232b5a1e23e2b6528f608305fab647c948d623c43a4613a3a41d29b854cbf26e47d3115e9d8e713131ca508f9d2286464748d629ca7ad608f8e94ec9a91929e39c6794a50c5393710e23257a6616d0af56d232d62464794f17e29c5b03a49894a5f88708c97e578578d60af18e9185f94a09d2bd5b20c48c9d84e95b17e5785288e18e2fd3312315e3580a26f95e2dc5f0af21d1f14e3da220272ce93a4f51f18a2a4678b709f0f639c18cc70ae9492e4b7534ab85f8b7444419294ed15))))))
(br 91
(k 3 4 0x14b2624890f)
(br 111
(k 6 18 0x2bc588a94e47488f90228a2052d0b515219440a324852308f86b2bc5a8bf45c5148b9612a69a90d14517e27c43420c9d2bc2bc5f8e613525d890bf5cc13e5790d1622fc3f4451324c5c92b)
(br 69
(k 6 20 0x9d142898a70738739192fc2bc18e4296224e7383891a12e4e8a10e729c528508b115e2947b16a14e548674442e4991d2899264bc294cf)
(br 103
(k 7 22 0x41807d1c44ca229d829a562d42c452c9592e74a2602f95249a3604e4710c6434548a111a898c716a4982a49346c6b0974dc44498825a464844451b2322424448691925a5244ea1e2840348b64851111a42a265f815e1c44a88893a0ac23a260308fa8896a15e9587f11a498498ee2846284895211916a11c8a9264195b26e2c47b0a51112fc8f)
(k 8 20 0x45c17c214c5a221dc13ab286912e22298926126ac847ac610aa784283fa8a24cb591b2563983a87d15f1744290f0b690a398914eca50492846388716a14e4fc4180e25f852a3239c54a5212e46c5493b09607d0e62d91b11a4847384b15242829ce714c3584188912a2d621a3165aca594aa18578a527e3682fc53a761ac8d1c412c530a546c0c61c54b464c74440ee29c3a8b92a217c488e22a467031c5b05b29d390961ac5491b2641bce924d13042911106242444538834ec1d88f28a43451497294042a5229aa989727611a8883895e48cbf16a3a4549261524ca2631c7b)))))))))
(br 115
(br 101
(br 136
(br 137
(k 7 23 0x631521332a49309d2344381a41af4a44f0f22252724c3d87114d2a44696a16613c8b0b30e216a4692e26c26c218fe09733ca313326a4e42d4cf26e5280a557cb326a2f89b0fe434b794e11b24eaf893a8a50c4d4194591fc9b96f19e6084684696663826c1fccf29ea193926a3782a49d0a54341fc6788691a22d4d07b16428c528fa2f226a3e8cd304bf)
(br 141
(k 7 15 0x5489885f234b50a91a42a4538de14e4085388d25c14308c9396a529150ea08d17c0b2c287529445c294750a5144469295a414e52ab62621cc5185a9262f24a44a936a69270a5454bf06316a49c294a93042243a91526425c54829c8d2aa9884b96a1f42d4811312524a8369321322551504f08322c638b5294b7)
(br 165
(k 8 18 0x28a4bc9f89387325c3358d2d245c9b88914a4cc294c103e88d4cca91610e60e6b18a92668784c48b92f29494879112304c70931524e84992f09b4944093121e4dc998a50e221c24c3064d93350c24d5f10e14c8d0692525b9272d428a2d454a4e2b653c97a6612667893a7e159494678a522a4c50f0a924e09949c978c62954312f14a4cc9488795250493a6a14349c49ccf08f2349793f04e95213231a1e2389392f1b9264b712f2624a42353f434b3)
(k 8 20 0x4d41cc9a9822d42f2ae94d49c16a9394a0fe5385249d2cc2649c84e4b35b45386124e2d48d13533409891a148e65344c4b39352be11aa78a799a9484bcb3274ad859ac225e53c9c9292642fd3708d31609aa694a54818c28a93831a1e4bc3e93a5981cc6328c3885502741a5292cd3308f43c379521524dc7f19a0a913a24c3996645c5292e14a6389b1390398d2528519335e49481ec52a664e4a912124a4cc9d0a949cbf06f15d124be89b07b2341371ec8d2bab382a90215f574aa94129a52825c8d4942344ea1e15f18c3783e91e28c4b8378fe29a388a533cb512713f6342aa93a5231c909692ba25e595452722ca2a44c92524287893929127335792dd43))))
(br 134
(br 148
(k 8 18 0x5cc5b85ccb720c06e9384c52f68cdf893b6238a2c2bea7e57ca093b50c45468ca1a5ea98be9912d22347512712757ca196712716a55d8b2f25049da961521465a8b910e9b85ec9088d49c2f6485272cc5387f1462e422a5ba7659c9b93217e2e412e1c44da865845188d2d42654d0b94bd170548b524c428910f60d2468a890e0562e89880aa7e408548b71045fc398a89662044d89d25e31c2a424c8513a5c90613129a5a84d96e2cc570a925e2045bb4212e16e9f9151664c84c99e95809d204cf1432cca688d2d42357118e29a5c88a8cf2fd13)
(k 8 18 0x58427451c979329c85d131256a8869011c855451700b2a8879342429472369692f13a18e2fc5ba72594a291aac84682a52b13145c938469220cf4ac4ad3706949cb507f1d55112b5a43c8c39372b65c8c495122a14a14aaaa761e45c93d4e44ec9902153d115295394bd4d0391650c9ab22fa349391722d53b0bf1892cc4c8b724e2b25c93951ca548415129a584c493925e1726394a29c71020d2b22a4842b65ca5a5289114e2d49b0fe10612b20ca516557cb70a50a5624b49616840b72e49c95f22a16e979312947513b25612e2cc4ea86136528389461663184f4204a18ea1fd2b10f5e40e521093454b712b27626ca726541))
(br 135
(k 7 19 0xa90a92a214a5b8c71722ba3494913a5142943184c96e908538b316e92ab233c3a84b4a520409b09b035a7a96a86554a524a5c87514e304318cf1660ea262b1831c3a94aa18b308a932a596e0b9264204b71fd4104c95109d27645c85564a494512d5c4275252342341895a469294294b30f2224484639412742345299e13a46ca90b720408f2a4a530535)
(br 137
(k 8 19 0x14a29a5c93728a1a43a82c9022cd5113216aa3859a7a2a28a8a69474e426431c5a8bf2343fa4205a88d294299450fe90aca05f2a619e2724e8ea31cb313611b24ca914611a5f8348a91593044e8890c726654d39294304814d4614678a3846926488b919a11a4b8a312a0be4d49d13611a538810991bc11a4b4b32a45343d88d91a20417cb30710d2234a68a293a28ccf2d416a4b9691320ee4e85f31e2be448a307d1462544e99e16a5491514e3f8a185a8de1fcc703787f091272194a309126c3d99e1d42f9152fd29)
(k 8 18 0x4bc4ed1b26e2765555116951c9093103054925aa68b325e484990254488ea16632832afa5541ea9a0fa4c82924c4751692642443eaaa12e2622892a5b88717e6684c93a16e96a5224e0915854b2a656c56c9d9314bd4105ca4a29c16a4491a2a2348a90a194623431ea698d27a5aa621d48a92104694e09750c2341849b26213c17d2712e4996a0b52349d11b286518538ea11a29a5f84b972548a189989728c2664994349c4d99e9485183d8cf0c1204bf03a982538c74d446c4ac2da34a424d55924e25a5491508d0a9b3e544a914d30457ca896a2042dea693d25a639274c4054a9a5aa621c44191526a4848912128625650c9b1412865c527152534b929412150c1c52908f26c25d2d2e41c525a4ad412e48a94a234538a926517)))))
(br 89
(br 137
(br 136
(k 7 17 0x8689c92724a484b0a862b29989093621a09d291211574e456d3526621a29613a521572664e86d0ca4843d0c51525c43389b1cc18a29443b0e6390a18e43422c4da523481a4b893613a4cca988d56c2fc8b1525182ba4d55b2422baa499f274a694714326ab08519214e44842718b16a9482a50d1a47b0990b58d650c53c6752c1cd8914613228cad892936ae8918a32524b8ac8a3129264264c54e411a92a4ea2818cc70fa11f2644f8e62a4c1)
(k 8 17 0x8d4d405d48d5924e246a6890a8e29a3a89691a11a9aa722c41212b291932a48a9aa2066ca326ca598b06e9322c45ec69624a3a8622c95a521361574a49c8792342ae91850d4b4a49588b08d13645490af65b450c909624c82d89b25233827494856d5f286469325b4a88f6057d454a49b2e25442654353426ca1848c9b4a4a894649c09c0e65184ac274a48d09210a09c5d08d0f4122b88ce2523d8428d29aa4a0dd29a544be8a6a9226a9e8ea03d4d5711351a48a8b5a42564c1))
(br 145
(br 92
(k 5 15 0x87821e1cca5a822752524225c9393259421e5b94a53494939)
(br 135
(k 6 11 0x7354d431895143744c8a92b6132a48b74bc5042c49b0a09325b858a6a1ba4b5310a19324d48d4945cc286c593613aad9461412649e98211623ea98b381da863145ba96296a281e8b694323ea293611a26c6294556d11)
(k 8 19 0x26605358932e4c8b126c528c125e09c91e5a57f242524948312929362f6524a9aae66c9c96b59c5a45fb1629a9595b2dc5245898a2722c490ada25293a2a514a18265431492a41712fc979162964c56723e50d530a6a922fa4949d5ac0f49791f1ec4d89995324a58c1ec9b17d62c938a4a2a4e55b097a925c4cd95d2d617b2a4ae8ada865ad7d0a995d286a4a96296c5847a6211e4e51f1434945049b66413a5f4c52ba53423493ada29a9892509947c2fc315730a6afe2657b18356c9393627211a5088f9325b846826c39a4a4e94d0cf1f42744d1062b211a4e84c99e5355b50d4517b2aa2741456448d37211ad28b52aa454554a298b5f549093a926754d0b708d50c8a84d9435352517b1575cc834a511)))
(br 149
(k 8 18 0x50449849a722950d139534a4897a524b44d897a860b1139234a18b92a221e54854a5210e9aa5e47927062a5e43c9aa3e1291262952f45413518e2e4ac92165496a1e13143c9cb0614a8a88aa9a0aa92231ac3a9a5f45c8b111a4849e9454a4534214639830935343483a88f932a1850962a084caae0be29e61c2897214f1a4ab9390a6bf8a7a3e29d2913928229eac8baa5297a1a5b84388a9326082dc588a093610e9a8978a4a6a46a1e4e412f2dd0f484a394d09b4a525)
(k 8 21 0xa925e49cb68bf2ba04a5775cd492d25354b04594e5759b0a6845ada336418a58d6a7af62ba52d3108d262b38988c51ec4bca4833c97a92a5a8629e8f88f8678c51520daaf92727498ab68892d05f41ed2928a468a5b1657415e53d4b316a18a2a4e888af89895d50c9c95124e222a6888a6aad8554945249882342bca7a86a58850a3a962156d44429e8891f14654456d251162955d12f2a45052d0a5abe4bc50ccf4d50f024a6395323462892a4e47c53846a928892d5ac08511f49c8b08d23e286429275ad111114e521))))
(br 137
(br 81
(k 8 19 0x9485347329c9c897264a88c122215e9a88f8af27622c8d89b13a588154b12a43489c94a0aa2248d0810a744429d250da48c608a52865a88b8a513b0a50972ba2756d08319442a8616cb116a2f64ed2915126a494869295341624d85a95d1ad1122a14a2844ca7226a444c133c444194b110226aad8408b133c544c106b1394b4a513b454252578a522255c9b11a638272a68a112913a918ae29a3f8575432460fc26a63a724448b94a2226089ca2a29c4d41cc4da2222e52953252454276a9a726785283d87d276234cf27c20449494a3622c8a95d24cbf)
(br 73
(k 8 19 0x7750cb592b2da294508a914e14b2565798b035a862d23345c93649c9923e15e5f93511a17e4f84c94e2d40852bc63ace0ca2c8670a747cb11429284e4b907b22a2946e97e2a45a85aa4229a589491328d8286b495e2a45b4bf0390da2d26798e0d65ac230a91948d85151f17e53833c6517e236278a906d29c8516a0b526c5289713a1365384d95e1c4548a688d152668f60e233c670630ca1fc588a91165f44d8a50a246c4e4a70f22849944449c548638812921a48d8408a12fc1d4a71529a8a514745446c46c5a8a12fc2854512e27c678af0631ac3d8c7444c1)
(k 7 15 0x284294428b504f97e948cd08d102214c51728d88d8c511a45c54925264224b109c95b2922e46e92327d4313514a6384e4494dd1434b4509321323d9352bc2042bc2da9cad21e44689f0af2849918e2865f8b133c2745f8872da0b527c0dc8d14a3d8cd08694e5885345485a93e3d88b2da3382fc9f14a4284a4b11022142c4b52bc1372525789f11a2a45887b3349904f8e217e5298e16907b039264a112a0da1484a8e2578790852fc284b133d11)))
(br 141
(br 81
(k 7 19 0x10d1ccb110d25c3d854a2a26256d0f18213556cb996f1221bc4d84709943ca189f12f1ac1c44ec4c9361325384c9521529489492a4951f0d7a8665c832dc4bc5a50d2e4262428224854442765b8c14e49491531c14d2c43d8c110224c56c8d29ca1a2e0a93028b91501ca421374545ca9a5285484693611a152528948d2a68528c113e398a294345c4e83d87e888a68234a912915242a2e27a6093b4d4bf)
(br 95
(k 8 15 0x88962564b895f26a2040b4b185b91559c4444796216ed1888b1e10211e444b110a4588898e0fa4541492d27d290a684291614d444aface27c6385a4ec3691a095444a51311394ec52a1a17216e8a89f115294524b12422d28685489d09d04cbd88a81ba461d8a48a4a2a4582f98e15252a222222a414a638f69a8ea11108d4a48511e246246948c70fe3d82a4432c411a948da2b2444a512756c8a82f8930e650c888ad8760a92148314e27ada8ac92949449c8f4c517)
(k 7 18 0x11729a2c49a8a90992226687b03c91a2c44b446932628b1818ccba1e57d4312b47cb388b1320da43c4c94d21a4457307b09f56d231260994a4ad91f26a2624a511129454878949722229c90a26222a1644aa5212411a919152645c93933452429d29244b705d046a2218c4444592b4a4b703896e16e319622942525b93e0631ed172d40ea4688fa5218c063235112d440846a6a11f2dc319173144e88a93e28445ca506e906524295592e4c7)))
(k 7 16 0x4a45282fc52858ab64d99e17e5aa22304549350b3a86878b90ad88b4445dcbf13917b4a49b09b2e447d3b0a497e8a96e0d9a865f97b0a699e8a95d1822d44a4a91724d53704e953214589451722d4608a98b51820f6a28b9604b791512e25254a2e1431372861ccb392926c4784eada8891722a14324c3189b2fcaf)))))
(br 103
(br 107
(br 141
(k 8 17 0x2c451cb35245240b35254126c6c92109b0ad525595b410a4b49b2542146c8e24a45d44a49505fa8ea48a4ab21835258b1491b238a8610f2962fc4b8a352494a6a08d284504ac8c58449364d56d44425a565791435b49aa420bb0bf1a4444b326c4b424651d6d50c445452c42248d1414d4444a69410730929a94f6fc2da9aa5ea4a6e1590bb0b52cd114dc6c92949c22225a589892b20aea093655c6c88d4341ec0aea225bc3d2d45291528c4b83c9360888f65988d2841644b85193e2942349b0a314923c469425f84545289f2e65987311e444518972ae5682856d06d2ba4544b94610428d373040b311ab6818c95aae9b94209ac780dc5982f946484a1604142248ad5242cc518c107b2b5112ed19)
(k 8 16 0x6088a90f0b32b454d6d1471372bc194a11265152f1152044554d12121425e59a1a08d12a2148a90d2865d88c90210d2eca29264a4c109a97650c2ed192424bc8f4ac2c4484485370a1a56a28a4aa20a98c65d88d0c4a9a4f52f189515311311ac26256490a6e2149b145464a30bb11e1669b8a492725623cc594b0a32f6484ab86f26d430792562b2256a4a6ea6815726d6d2c64bd375f40c21e42ed190bb25c2ed4b50c50ca5937302ab859a5ea295a28a09524249d791664dcad1271c496a521192564a48a8730b65194512b4dca589b145142262ac8aba420da0ca1cc8d1022b5191191dc54c8505088954caf0af4a4bb3052302cc4f91925a4c4a293624c1cc59455d430a293f50d4925e565370369364792916d1372b45a95d1654a5192ec27c4656525e35a4643511))
(br 137
(br 136
(br 140
(br 79
(br 182
(k 6 14 0x2cc28c5d9321d42749515213a568a50ad3044dcaf0ad31c0f6a595b03d97d274bb9662f69b89b18231c8311b26e304970be93a5e45984e92a1cc608a51424b4bf)
(br 116
(k 4 7 0xbb2745485698a31c50897)
(br 204
(k 8 21 0x358358a5a8a4995b04996a3051b09d1825d81e4ad26c28a09346c3b52c46d771c10f21525f93616605c9d0752ec51c25c5d93752c575310b35dc2a49b634575251ec2b4c714a09d52c59d5d016cb32742cc7b1820d24d8a10aea284dafa10c1424d92309b52ca194714b274ad90213ab78a58df0579363d86f85309b1ed6b4dc25c4b4bf1668d8c689d0e21424d9762362ec9698e15a9289e12620c09d1d4b30391740f46308719c548438e23054b0af05c638ca14928e3d91b16b236218bb2b6294a3)
(k 8 21 0x598a304d935134be94534215ab2851d1b3145f41f55d1d428eae92d4a425c5742edbf152af93a236bb8ad8999455ec8d85b0aa16a262948bf0d22a44c4b306f966a2856a6e1668d898902a587310e13a16a2a44c8fa5d86f8bb26e21c3988615e304a28508fe4d85253515f56ca3946ed8f631c1ac2bc4e88152c9b83e88d8ea5985990e0b6528b397d0ea24c7901955d2cca10579264b825a508970f20f643a9631cbb11b26a1ec15eaf85b2462849314c1423d8284c118a2ed1b0ae16c284c72524d8388ae82f2aea364a47d1ec5289d2fdaf))))
(br 61
(br 196
(k 5 11 0xb352c7d26250c2d42d495514b6826c49a52254438970691cc3c95a14612e28cb546c46cbc9650da2b4a1)
(br 205
(k 8 17 0x9b881096a964e420c0922eca12044c82b8eaa28a296a1065757d2bc28c52cae95e2be969250a314b26e57a8ab784d881154081284498992bc690262569061a4548810b324c4d8992bc5fa521665140be949331664e84c5452860a29997d14b1674c4a18bb1369485f49d4e45bca2a7e4182ec9d2965acac8a90832045189913651d37065039204564b597d2de2de9b8aea7226e2b4518b3176b28a9274a10a5a524dcb697e3e8126a28951e4968371315bc3792509d07926d371370f24089b8ca4a47305196a2fc5d85d8ee16a0ae8fa2885d16a4e8992cd1b)
(k 8 17 0x28628e0b324c5fa9650d290a5a5256c999362de26c575472724085f8b309d5bc7327e2864e49fafa093284284a30f204f52c9b0de25d1b14713950c1f54b08109a28628ca495b3422b6a3862ad24e85696d18756caea6210616b2cc5187314b26c9d17e37d330579332d62ec2ed352743989717e2b81bc52c832bc51cb31832ec5fa72a28bfa5a28a097515af29261cae899abe1066a4b384084a8925aa9612a5fa521961962cd6b030af64cc9b1432ec2ec6356b4b4196b594752c5acaf95916b52d7509b26652d394dd65)))
(br 50
(k 4 9 0x29625c6384cc9326a1fc4089512e8d89d)
(br 52
(k 7 21 0x13c3595b102252a396f24e7144cd1b0c733298aba292be9831d211b5756d2864fc29625d1b08731c46c9b0a356c5a54327e96856a4a18e18e18e4d89e14b31c231d210616626464cad152b68419d21bc278749451e45f8e614a17626c5089713c13cc720425a2b4b51d25f45f8834a56511b0a514331d590cb2b649c56d232864fc18a4a8ad1cc5751b51446c63a620812b52503a55d1f413ca50748b31845a83089e5a4ad4a589)
(k 8 18 0xbb14332c9b8274b305b176118509960fa5fada13208ca198e4a426c2fc5987f08126c6593a0fa948c704da8a4b4548c515a1be3eb321af2b5950c715432d311490750bb274508a19962fc5aa8ac186586fccb274a504e98d2ec5f86b0bf32c2ecc713618e52ada278598ad9591af5249f89e28c24e6584e54f46d6d08d8a51062cc9d60c46cc7028d335b42da9a8998861bc2649b51420c8118e4a408c08ccb4dc2b6119374e42ed4306b17e056b595b07e19c0775bd432ec6f812e4ea861669b9961494dc9895b26a564515331452669c8c75b44f5945705d89d13708a568a914a13a50aca25ce9)))))
(br 95
(br 62
(k 8 19 0x574514b68ae8f6c486513a009b13d456253b46c9f92710d10a28a2d22d50d1ec4ea622ba1ec1fd7d0ca94abe28a2ba3db5a4d49686c8a187b4341ed291430b307b4b50d29234862d5d52c32c9d5dc57cb6a6e28a9184287b0962a4142204398790e2999362d42d4bb15f0c60d2548c528c4ec9a92718a18c4da8a4f8508a32fa5a43885488689d09714654942658508a918a4a47b04f2d228cb687b2fa3145282a9422881252913a5a81c49f15228424c691e565)
(br 57
(k 8 17 0x183054b060ba60a9a1525dc24c50c951742ccb10b15146512908dad24a42ea9a5146287a15207146c549235349b945047254791170f22cc314655b4304510a6a8631459afa09e30609eb28ae0e413c9f0ca0e25884f8278f22c25f57703c90a3a84f87a194194b15b49d0a914529ac894f2fa0f2534a29622cab484f8c993b1e4314548f62362cc164cb1365c5690c55f55f0224a366c6589309327cbb8ca868938989362942c8b2a1a2cc2ec4f8308f6176bb9522524482ca3d86510227c6907220c4b83492a4e4448453141664289714a26cb11650810792545732d2d)
(k 7 18 0x46c06ada29646c4f0712364988d89f30424ccb04fa7646ca30b10c55a49b94508dad22d20f62693153429072162174791420429022784a8c51122a47b05d5dca2842a362c52d098a5a1628dada07a25a4c495199295290588ea0790452425149c9425a47f09da424b8484854b4272629463d8af94a1332949087b28a5a4204508a93146589e1a12844492118a30439434332518cb0a1162b293a4d865)))
(br 90
(br 82
(k 4 7 0x13705993e29a3490d13c968a3)
(k 8 19 0x5993e2c46284a84fd771628685d93a3d8c70a30cb12d1ed7726e1464f8ca13a31c1ec3490d5dc595ad18a15ac482ecb327c4f05d8d91522cd650bb2c4c4b06166314548509629180babb8c54b49a81e45da6e2922e8a927cc486288912a364548cc97620c4982cc38a8a2542e8a91764fa9625a0931ec3c84f9775253509f1741442d0cc1752302489d52c4982754927c6c8ea0ba1b24dc9892d0ba2a47b306b28514a589f24e665291124084b4812625244b4989451790a94c55d46c1fc24ea5b2a514c88aea629489493148c25aac862a8a0b32964fa9225a3143aa629b8be8598394b50d1a47d09302cd654a4629591431a493a962521a4cb1463644481023e92757456b121451ac6393b1469189483d8d29b86596909528e4ec49a5228c59427d294dc5f4890948d628d231b2d68126278c7106348650890931a4418f613127494966252126a58c727c37ca31b2cd8919372c4af))
(br 145
(k 8 15 0x18a2a428d5b0ee1621d40da2b4b10f43c874a5a4d8498589364e8528af1ac2bac489d15a3324f8a917d2c5290578b582b56550cc71620ea4e86383928c7493615a1b44e98a2a41f42dacd8a2af64d8a1ad61911824d8b61369da6e5085086284b90e2bcb1126328508c5026cc518e568df27c2b42bc9f28c50ca50930b498a4d8a13045145146384f93aa5966136046938712ec1cc08c26cc75b46283987218e7485993b19427ca28569d2408328e94a429215a63ada1e4306a28724a42cce96242dab28390ca9b8d2038976285650bb26c50c9f09b31415a4f9820ba5942149f1d2518a50c6976294c49662b8a68388c515a1e863a5a284332518ad0e249c2b4a10b331418a63a5a1c81c54308c4fc4d8972f616cad8b4a9674825a63897296629270c62bc652c483)
(br 150
(br 80
(k 8 20 0x7d08684d97618e568a95dc4d09b0204af09acd8cb0f21947b1760f63f9271521769a8a52242cc13657879126194529121365d8a918e2b41fc2527c2ec2ec8104d04d9762a53713c1e454a1a07950c1286712628c5d97b1324d4c71d21763daca0ad1524e50d1765142ca1689f1762f62cc5d8548f62b89c89213e8da6e1946108d8811451023d8a310a2649b31417c3d83f90652c5d806d434971023d8bb06292e5745d94607b10249cb6ab20da2b8992b4434e926c514650c531c0f64b89f0fe3a451a360da10e568852cc0492156d294b1)
(k 7 16 0x66314548811462941651ec4c9252bc8d8a501c1cc1fc6290624a1dc5bcad1be3a43a45b0fe4849b07b0a7a4a4a49f9371d24d94612118a18c5288926d1b2c45b4144ad02895a2a43317f6b41ec56b36494cb08d87d10a254409362369a9760f608126cbb15e09b09b2b42be4d97726e3d87659c1024d886a8a4d5171763b69f8368bb1dcb10550fe4f8588af2a44fc1644488526c4f8510fa264548af3153b))
(k 8 17 0x1ec066b28c55f43363a89b2ec46d9314603312115eb28a532c1e49b146b3816c1d56f07b4849b10a2f64184d976194519620ee2a49482d21e4438a55ec3287658a7613128c5287d18a2bc3a8bb0ee4f8a484ead215e2725894911232c50c9c93b2b226415e3d93166c9395a2da2da578a1a361542f86917649c6d0b321c52a8a1363e81390c2a289926c588a92b4318b31764f86289889c8bd8b7a8a9893a17b32d271314d44c4c709d4856d10207d5b45ac26c4d1d24e84e98ac682c49b1522940fe348991520946289e274938e9127204ad59402c9362ed2127e2728dab20c626c93b36176b28a91655a428e9c88dab20b150d270a54fc5649f94f236de9a12d2a285acb89754e4af8cb2ca5a533027d3f57c5954519b51c2c65647b3069c85d9624ed31434a1))))))
(br 148
(br 70
(br 116
(k 6 13 0x13b5449395a494534b148c4c4608a8962878569264640872b4c70f624c4b89b1229682a25952d24a2a2b890f12d4649112b136ca813691a929884e94a5985290f25a26ccb)
(br 134
(k 6 16 0xb11662869b8b58176329969689689e5d40a554493a5a9c8c16bca686bd372d4928328d79651ec9697e10a32d2b0993742a25641cd312764dccb25a54d0f)
(br 140
(k 8 15 0xa38ee24cb307b2ec53ca4835b165e42cca882ccad5f54332c1512866596631c5d93207b13616665aa259cae8bb0be5185445154332cc10b34ac2443164895d29e6bc6b0b22d6b992b0910328a96bc1fc2f9224accb09a9963b834936196499660b35dc2b460856b1e49ace9289596914909b32d5d15d43c525350b34b4928658be9852d20ba2b5934b45a50f0da2eeba865b1633a5f4c6a4a0e8b0a2b54b24ea2887a624882cc5b16b0bb2b4690630fe658d905da8a166928be949574969261960690ccb5936c98659471895250f6bd1b)
(k 8 19 0x12d11d432ce10e1cc4d966ed86b1ec348a503486b50c534c716a12d50c6596624e0f6518b561c5244b46928a8d849cad12e31c418bf13224c2cd1b1fc1aca6935304910b3093162a48b52762d65145244ec4e89f2d4b98c7136a58309962922d4548cb25c0ee52c47136296599232765f8a297d177312a48beb5a15a5f573152879220721852cca1949244438bb0cb24cb99230bf4ec650b33752514d2365942365984ecad50d2d0ad1492ec2442c51b2cc9d863ca49263da4a1661668d843d49494990850934953913b0d6294438359762924d9822920b31cc5246343c908bf17626c5285f96757c439370ad16a2952d32daf0b521e29648c4949b14ab38bf0c4935494b326e374275792629587d))))
(br 110
(k 5 10 0x579430a18b12b48d85290ac481fcaf04ca764d8bf16246c7b07b2ccbb965)
(br 90
(k 7 16 0x27a13a165634568924b4a8a861268d88708c84f519114cb1062325194a29a50c54a1a15e9282d83d95e244a48770a524a2a49316624a2e93e0249665692d0ad02b4b318d50c4906b43d6b32c4b52118e03e95aa18a1aea86824e869966089089317632d4d08ca7a1f4ae92d29a8d89194b07109327654848a3227cad0a94f44655d0da0cb0912cc5d0fe1bc9886d1524390d14d2ba4342d07f5f5251a446cb1)
(br 95
(k 8 14 0x1824d895838aa60854c45725a25a3d86511909b072be92d0ca2149128c07a4d92d2324f832d4313e25a8c8a91712465248ca4a29a5a4a18c12ca4f5310519220ca429662764b45989b43446c968124be989464a30ca32c7d1a41f428c4f93a214448b312a2a45104e96625c9c8831365889682864ea3226250c9732c32d390fa0572a665a2a20c5988a84ec2ca2a4c4570d2246958164cb0cb25aa1a322324f9460fe25a42a1a17d1444c51927627c43573304a5)
(br 75
(k 8 20 0x15c3986507124c692b44081c4994e44281950f1431370931a5691532ee329272b443c5103d26c43c9d10f20432621c50d372b40d6569535742bc9d4640af1f42b455119194429325dc448911362552d32c4dc5ad0f10e5189f0710b493a2724b4af07d26e564af92507d464a324214627c57a8a23220d230af1a4991361d24845186d25421c21c9d87b10a4b49b8a31543b8369450d228c7d11926cad2ec1ac1442b43d8ca15a0a21950f2641942b49924a8c88c9266586593654824cad051014aca9a92713622abb81ccad464cb10f2a44f94a10f27a9a90d0fe336a181f50f10f43569086afaaf82945715a2043d8a493e8c8b489daa64644649aa1e2fa568ca22a27a8c8d921e1691a4ad52c524be93b1254f41a4ad48cc109b93626e22a22e4da864e4a30ad52c9585292148c8d895a4a43c544a189b14a7484191b08728c878bb194b1)
(k 8 17 0x1320516241d85d09da5a1448caca494af08a92516b4648695e3485ac3495e5283484288aaca9589b9525184b4395dccb2a60ad2325198e1d24389296203d8a9a86598389025682047d26c136a1946256638579821822bca5059a5a74852caf1362e6408b4a760af10aa593e12d26c26c4289925a518b331c26c22a5794d2b49c8a596623274aca16626c408a515c465530a31434944286515a4c4749270c60ce28cb32c426c3a49f2a65a42924fa3260a4617b296749190a5a9226d250a4a4a5ed5f0b11669aa1e2464ecbb84283488caca2049d95aa18329622be50cb2aea5841453911524aa68465434b41a4c12ec83))))))
(br 139
(br 134
(k 5 14 0x2722941622944b97319651450a725455916a0cb4b4bf0a55a44e54d)
(k 8 18 0x51428e1425142744da7614257ab29c93f29a11a514b7aa29285daca54c5649c9690a11229a82b42b4bb31c578578e64c8a284e4c74d475063a76594b7962073595531391321365693a9084ec91aa20a95341326388d1511cc6f8a8a8aaca4a162a9858aca2729a8ac9450469311cc4d9621791cc639322f29aa42968568969462fca189d98232ca50c704ed235643152d4e4b889caca29424a2bcb2a462fc96a6a3654b04d9252ca136588bf4e45294d0ad4c4dd1ad24a28a65832ca16242e84c49d1d44f8568cb13a5792d0c70bb8df5652d0a32bcb98ac8ad2a26584693a4c8234cb294296a292d54c13aa1826456a720e6468c6a860af2644d87707f284468a3850a8a4c4b79960b5a8a9c85da865193a9a8a5aa62722fc5e411446a864e41ac5f8a113a2bd7d09728a28c578ae262b799652860c5785b25a24d3531c2bcdf59519))
(br 145
(br 154
(br 88
(k 6 11 0x6f85693615e2841cc96a4225692856d2b15e4294624a4c4a6892ab24b428d1512526c6f8b616609d26cad0ce1255b4bf8b6a9a1942bd4325a0828a9464186c4bca8a6745793113115e9285522a37cbb)
(k 8 20 0x27414a56831c1249ca8a19c48921284571260ae51a320b32b53125a2960a115c9c94950d1515137c114529d217637c2bc5089688a4e4a48518bb2720a630445454a589ca564c89c82b8d64aca5053539454ac92d2624085953903ea720994e4ad0ea29448942146578b58a4a7260a321152fe9c85d9be50c3354c9282d89d93a25aa28598ee2bc50820c9b2769b8518418e6232568e92941e428c8331c3042ecdf1d20e68a86f94513a2d89b0df2d626d3724a1762647498e3a82b45da32122518c12764b4a685d9be15e928e92049f1251663049891909d50c50c9c976052946a18a19512b4304518ad4e4624a589d4946f8484c73a53b09154c1665689c9462146f8e95943040ac418e94ec305531191d2b292617d4946092726e54c1f53926253474a922864e4a48e94b48d))
(br 88
(k 8 16 0xa314c3b94510a2cc1463a5810d25b4a483a49d5f41395bc8794b274a4ab2262a684ecac942624be8b8856d5957d490bb1be5794d5140b61dc4a89f4ec5985d8c521ca88598c52a25089c95e63a4a0a325c292ac8a69d21450acada9d9462cc28cbb0bb50c5798e928a52a6968968e959409917613a5184c98eb68790b3315650568c528c176569324c54d026d3b0c7524b58af5349ca8613b1cc2cd3737d2114904d84d976348af09b1e42ec851525f5431431b118e5a56d14a254c3a720aa0c75b4968b6a92b2826c57a864e54d264525250792d23745097d48515)
(k 8 22 0x2ba2a6568a485e4dc4e8518ad484515391ba0ada725096b1262bca99732923056d04f4f42cc5d9be3a43124ec8d0508c09661dc8d31c17626cc727627449b361492962ec54b1266ca890f1a5251510c51512ccc72a63a490a5a010626cad5a426d7d0911363ca2a56431d2d28a374469324c420c6c543050cb598e2865d89316b54c625452b48d0a98e631cc10c71452da1261cc3292d0c1525b11496fc1ad6b0c72448d059d492564e48d54c2449d15e5184f85d9323a84c9be908569d212d09f26454aa24ec57827cc752427ea88d23a5255342b44954d2a64c4b2827c98a4a9684fa3224a748c0a2a4089d89089b1312d256939534b89191431521468c8851321222d64c8852fe28cb31215356509d959484c10813a4a5)))
(k 8 28 0x21a454057936af9ba4e44ec9ca8e5252524e4dc5f92d13b0dd15e5889f11a51c5a49b90f2362d45f9272628694927a0dd28443c5086f0ca20c468b312e51c3755f18e28c5d96227c5a8bf2964652505daa22ccbc8c513b2c52d04fa8e4b449496a761624b4658ad2a22bc5f8b518a49c989474344693d20490ab215e2fc3742051516a2fc87aa64642cd2d15332c25a464608c51692b4e93124944b53b0ad6048d0469191762b262a5a4944b87527c14250c5994526c26d312c44c5772929a826e32c3489aa5a8c939262748969624841d24653712651c464518991362ecc70639d23989d28a434ac91a2628a8815944644ad5923649c999312760b35952127a2329a92d22a528988970af4941269a96a52c494bf24232ca49151214b54d)))))
(br 147
(br 101
(br 136
(k 8 18 0x20c5b457d0d0b68728c85f89e3a48a8d24dc968999552be4b4126b6a320d223ca193752c8aaca25a0ea4e8950a129646c25d6311950cbb0a12642fca9081305410a10812624b8a58a162c4649d02752f053469514652cad7898919504b50a15bc08b4c40b46529ed785db3225c969152769484e8973a44644b53b0ad14220c5aa66868b59412769b90e0952ec548ad26e4b41143490e15c10e568a925c2fc7d1cc25c286418d25b49b92f2c657c26e50a664ec5b49b92f52c8a8264971792849b8b34b4266a28a1a6e262b0a820651a41a48928236459422c654a49b8418172d635e9994b26e1742858d464b52bc4342cc6ca3200d28ca1a50a8a36490b3215246541069282484bf0274831428c93b14f46c4b5431452f648499a1a282152349192fd6d12d29a2a42764cca18cea9621a9694102f93a435196bc4f26a5a8464a5827a8658c4cca1ada366afaca4ed3722a3a4a5)
(k 8 23 0x2ca8691b242454a594a22a4842368c94a234a9a822d4a693b17e4dc0ac92f554b50458872d4651534dc4686c9336648aa1a244a594108d11510d13ca50ca5044897e26e19f2f68a98d10226cac93d0452f24b841a1a4dc2bca096aa184892f52c294bf0262869751361c92f296635991225048d46416a9b84d97e9084651546c74a524d44c45cc2daa0ab22649aa4a4a44a45a899a728681bea09155cca993121a21a468ac94129a529294b41522648aa8251499953252a58408a992e2644ccb593621a274a99290ca2a6a0ab227a27456941056a5e53c9981985696e545434a44ad6f2445442784192f59453d6b1435641294f56512d5dc4e96f2a62344a4468812b4910b29454cd6d14307124c41a562a65bd39143504a546517))
(br 89
(k 8 24 0x11b1421762d42851b17e868948b1282524919ba3a42366e919494214348a125a4a424c968bb12f2850d2349a9210999834c409e8d85051b11e50d3129438810d124852945483a93a2eca1137141142a292948c928e911b1250790d28d93713e3145689907f2949b04e8f28684e8ad26e2a43f88b14a5084c93714a1362dca10be3e827a521522641a4a51cd1913707321a8c90e08b2846509b84c49d1b24a486a325292d09d284434bf1192ec83022c870b6998bb28614b21d2313e176495412365a897850d4b2d4a09551452844c53725a2ec0e2505431be4bd2306fa6626d0d2bd1109b86eae68d93d12350c868bb296494419210a507946c1e52f24a8ca2a0dd494529472964c496921232594a693522a2fd2b)
(br 93
(k 8 21 0x14510d4ec48d372bc5a85f1431f450dbb34e19c4dcdf25e21c123464968a12a652ca190d22a9b91e53c8d81d2968505432ca8ca22234465170748508a6a862c41b8e9282a285b24288a462528a89694343450c91ace0b2a329194d06352329a88883286a092514343490886a762468a93511a4a53709722e0694448a94b27e56c4196522e8c88da86a78dd26c45c30692943514bd813658a2e4649ba1a2d49a915242958117495452422e61740e2a2a460fa6085b4444444452521445448d1110d4ad7b26cbf)
(k 8 24 0x9b82b65292d266a189110e4dc4590628691852a36119244bf25614f2dc304624a094224a31e8c8214608c62449a917284b707508ca225b8ad9822b44f8f229e4348d141374504a495b2322224649f1ba1029281a51143428a98919234bf46c04ba464944e8a1152748794448b92122a2fc50cdd12d17e37492892a2e45490a6222248ca48dd56c4450d2c448c8cace0c14442f62a4a4a222465f9620c648c9d92522aa093511a9b805cd9f31a92a828d9422949a90d2924eca69652424552b2664d8af))))
(br 152
(br 82
(br 101
(br 136
(k 8 21 0x1432ce4dc2ca4dc87a862de4dd190894d5711550834649b85ba1e22e5f886b12c58b290e12d15c348ad28408c45c6c97950c2968c88b97e17e12a968460ae1a4a109dad2464ac94b43d7708b91b14b43d7726ecd88d93314246486b12b684ed2d13306943d5f12d08a10e5689d46443d3515f26a58cc18c593926626eaf8732ee28a8b822a1e58d43041a869faca2ca0bf4cc43d1750c9d8a19654d415d996b450c9f85b91b21e4ec46d5f5dd9b133057136464d69992744650d6242a44cd1926e0d25950f0a92ca5fada2782b89ba8652c5ec9b8d28a88c85a8a128aae83e89d43c43dad15d16943c5b8a10b34658326e09d4dc8cada106284ad054a1e8a90d4bc534e90b710d09b12edf89513a2d24083e03184b936349355a48a92d284284d2a320924385491936541)
(br 139
(k 7 16 0x50c695a49693913a25aac8b5097ac2604ac9150d2a866097550443ca1ae25344b4a188927253521054a1e24d351592da5449a8a9272aa8868bda1e5345a9352aa94809d26a548ba514baa8613a9596d25a0e64bcad1574cc51cb79454e519)
(k 8 25 0x868a92b2878b794111550c4349726e54c8d887a968c8565431752b252c50d654644348d28446c09e24a1a52cb51d221e1528a91b1369d8a0a9a08f08316a54c9d0e62a68d88115a234a2a3222535034815c8314b4bc52d5d0de8aa32504af8970fa2329b8e931a4f4a68a8919097a322bd2b169157465332768685692f31a4f4a693b2663a49baaa02baae8a89994b12b1d2ae8ad4644650d08aac2a08b9857a962a4b193b4bd0f02e8ce88c89b98243ca90b362443c2b19d2150d1192b4a6aae21a1c8aea82244574e931a4682b4450ad1662d9532f24544e94d02baa65fa3615743c6550d1576342a56129a014a1a4093d09a17425c690fa2449a98227a8d96a9488c943085143564a38890e68791508d4d4c693d29a9092d)))
(br 89
(k 8 23 0x1462b50f11e57caa94b26e25694816e9989b2569493946412616e5094d16a4a52f14d484a98bf46c4848d94329a4a49ca462ca465350852427483a8a129a1420b84cc9b1262849a84b0d64bc0851421f4a089313e5fabe5dc97a362f85685495b16e2fa460a10bf56c97850a6e2fa3222c2742a47f1462dc31ca10fa22c3b0c712d2828d88b15a2689992d2460be26d1b08b2850f047ab652c4a4348c65fc4dc2248f2a4b50af07305b275191331fc434b09292dc4bc2fe9489d21a4dc97b6217c8b26a41a220d20be5488d8854bc10a8da5220c4a50f454284dd)
(k 8 22 0x9b9191361d29185f85150f4649d85faaa2845a94114323c9789488b15259ca196f18e9184fa6e4b40834dd2311e1bc358b529e13708b26c338730d609b48d3b20c99a8609f25291891aca13e4e97e51a222320106ada224d8bf2a6518af25262d2345c21e48d1922e95850c50d171d24e428cbf2564649ba469090d22a13610a56c4a52b43c12d5b4444bfab64ac9b1264b84b90f4dc2c43122153b25c4f8609371bc498c71dc1d49691926624c2f92323c0b193356c56c60a462251122a4849d93515b0d24cc4493945c4986085695b04d22a60a22bf8aca564d89182c5112b4a09354dc4a9420a32464ad5b0a32222f88ca6e484b509b25a28490953054ae656c9a94f0a35fc4b5190ee08528c28c931fc5b84455b29e2e656d4137e222c484851722213aa0890a5abf8b126c5f16325413e1cc5183a915505110ee9b97e3751b)))
(br 87
(br 136
(k 8 21 0x16cb302751915f0bda6e5491911952ca108719421a8c8ba2962844489d1262be3f8df2d4b31ec2cc8b0208ea4d82b62d47b13627cb321e51a661bc9d81a44dc22cc516e2869d8a095b18e4dc9b20c50d0f28ca586b0ee2d44989487518e1369b8b52cd2312e02490d55c968834dc4983e84dc831364087301990626c9d14325c55d2948c4dd4f1192ccbb1371370972b425d2906f4b50f0974642b50d0b61192b4204950951cc830419021d425ca59334dc4384185d2662042b82e8298a23d8998b68c93a09d1ec13a037274968f61a456a869b852c815141f440850d1907b2a43f8a32752f13743443d171831194340a2b2a6e0f640a6626612496899a1e28c9aa76508448a104aa522744f2825142747518d04f4a46908c89d2522254309d4cc1fd3b146408a189ba664ec96a1a2961a41fc8916e365832d4cb)
(k 8 20 0x8a88a08ca2a5549295a2d44655d21e48c6e89d08b9024949b94b16a4541bcb1840a6648d0f1ba2e85a90f0dd2a48b848c9b2048a88a948ae90d2462148a82dc5da324bc46543040ac64cd0f2924dc918dd4a4b0921272b28608a5a5e3a8374b32424648b84952948c3a88c929129434909762ca1252d4aa8348a890d13343cad1828ca522323a996ac8434408dd4a54d11508ba862328a840a9654c94996196454b3276040a324a51721e91a6a04b50d1ba5b97637c9b90f087a864ac948b521a454a793728cb1))
(br 77
(br 136
(br 141
(k 8 18 0x7b0b31d41d4b70b327c1d48b09994b56c4a9350998f25754309511c5741624e85d1e46fcad524152304568f2b685b87532c2cc589414dc1e49682ccad13aae85b9962da1e03193a5889ba3224c548624a085655d22e4349696229e2b85498ad683da6e1680f61e543275490a90696b4a48568fa2c43149d09d0c22145487d4d44509d1412ec6282baa08bb232869522c42ec8f07b1345b87d1d41a41a5ad0ea2dccb28458c2042462684a8d2314b709196e3147556ca182b50f524304548c54dc14f1349d1461541347514950c2243a8a931443c2902d29a1fc952c41a443ca332c97032d0d1a44cc27456d6d0e9514751822540664eaba21a34886af213aa684aa5a1668a8408b4942304a685195262a820451f45bcb9a1a0d26093e276286a695d12a072968cb13a2e83a49d21a4dc9684b4693143149a90d2841ec952c4bf)
(br 101
(k 7 19 0x2843a87b4dca0a865549684e5652b2574aa96f2be51c106a1af64fc34a3226e4e4ae89ba5aad96304987b284608951be04eb125f9522b45ba6617e4dc9f82747b4654b13725c58415d4cc9d1414343497e62cb792912e0831ed374ec099883274791821fc228a112e1332863d83c8d228c8113b26e1ec6f2b4a087504cc9d25a4a4a913328cbf0ad2dd0f)
(k 8 21 0x10f20c5f92909d0bf0d20d28783a94227d2312321e5884ea7e5986f0a1a1e5849722e17b1292fc10aab8b14dc2fd8b03497ea0a4617e8793f14545ca782c4408589172ce568c50852fc5ba464fcb094321aad88785d17e1ecb328c162ae9290a31525744f8c748ca580f64e9622142147516509d4dc9690d0fa13a3a88b18e2dc5183f90a50850a325342ba878ba1620a94344e88f1623a89f11928262842a5a13e3e97e598919391be52c4f90699856d0f2de2845053718e434969170bf4cc4ba7609697e4dd3b13e2ccb996313750c12a4dc60a7616e96a8252c8c8b4937069052475182a08b78d22c5831375a45a59916917e948b19292cd5725a09313a11e3488c8509465692d5942ae28c24906232d095f0b4a683e89d1d5450285371a44f94113a1d4c748cbb)))
(br 88
(k 7 16 0x48c4cd0d12543c5352101e52d46c8688d88da764cc9585b9768b8b6092a5a2da922528a8968878de20c3a879276484236968bb45c8a846d492b25949591705b454dd12d4346908d14325c4196725208348cbb29e4dc234b313b2466e8ee28620c50c56445d2146c5f93748c99856a5a4ac25c4593343c58c7b0a1a368a8879152cc2b41e8972724549b94611b564a0939434a1)
(k 8 19 0xaa886844a5aac891a725e4a48e92be52c9b8dd08b84b45198d29211b5a4428cb2b24dd0f234690929288b96f26e46c87a321027482c29593b18a5341e4b4a364cd171668685b8c145454a821231ba4dd1b1525246581528d94913e2cc7509d15a17523494958e90604aba8a5bd174642868d93705d9129294b16618946cb494116911228446c55d0f565211175952325605da462f22754345d192923a48d13b0a946c8c8a31664ad154d4256868b301764ea1a2a44dc692aa5f83492b11a256b795d26e8c94b32c24d2312346ca485f80ae608d2274ae8429572cc8d12520495937046cb495a929190bf256518929526593b02c6aba562dccb2664950d43c12e6590f17e0970572fc812ec59a2a042a4a3482ccbf21a5488137529)))
(k 8 19 0x26623d0d12b12b4a49c8ad2343a9352cca593b22e48c02beabae2152a48b54a44e9350ea9289a9425992b46c5051505051732c152a69652fc9b92b21e46423427455d2308d32c9ba3211a4651b1331462369289d246878e90492368aa521963a821e25643d152b4830525048d8b5094a360ba8c92b1d259443d2325a4694d2425988c90f14613a8b92902fd170a0a2e6591a23c4589346c22e5192b2529186e843c94a3632c8d12f4644bd152cd352440bf087a36929370d6518ad0a34ac3b88316a2525344689695a2325bc4292d1735351732c9110e12d45c5689d1be3a48ca462ec810bd84783d93a2351b2cc3982928d8a14948691756ca593b25658911))))
(br 87
(br 157
(k 8 18 0x13512e928509069b84da2e1370e6455254b450c20c45cb728494894a6e132388a9434bb16a43c5184dc28495a5e4a525020d154a50f11125254c9996a09d16a9285aa9624a96892a7a43ca9a2e0da14a2dc63c4c943152295172844dd290a51062aaac92128250c20d2f0a922e50a1e1321423a8612f24a511088840a525b9510fe5aa1a65822a589171024dc454a1282162454286625110948d28a8b3a2e4d48311527c106a189b1ad251252d4a312e1dc16e444832de5144dd210b7a4a8b88a8ada222dc909425d8aba1e918dd)
(br 162
(br 110
(k 2 2 0x434b3)
(br 149
(k 6 18 0x43c50487a5e2c496935176196232418b11364b49a84e90d1352ed4329a28694858943494b18a5a6612e498a345c21e9296625245d230a68bb4bd21)
(k 8 20 0xcb0cb07748d431664dc9988b894a4650c588a5a66879210568918bb2748785984da1e99a8610f26ea19960691324d8ad059a4643c711b2b682cc9993696843c9b9964cc7f1290ea2c4285230cb264518d92dc4ccc544403d80f47b28c52c6902893a2b41ec61146508df2cc14a14a3496628cb54cc378a186fa6e142146419372cc286a588b12631c9f48d1112e1462650f14345c13a2949a83350c3a8a193222e27250c52942998a59332522950f0a18a1a7a9484cd2943c908d216d2854126e045c9d50d4b02753550c9492d43c50d370a11324dcb28570d20f620c3496699850a82889960a19374444c8b348c9495326a0831dc50c41935282658a1a9e59d172ed190cd95f2ee4648b90f0d94bd4329e02651150c9c95124265ac603da6e53d1156c45d5328e5345894102868c9962324e4509668894d2aa4dc928b121e4b48b8df4cd0d)))
(k 8 19 0x24a1892821669c87f264568b74ac4193514a2c48b91504da1a196a091526a4dc52c26e65a2203196618e41a2299a3201a483284cb45c22e29414b2ed172d631ca992d242a09371194d4a14ac32c2322752b2849b8de2222560d64f45995332c6912b2ec52c959029480c74bd194cc9486b09b9991331194bc652828895332c95850c6f1190cb494832a624c51a2e0c290895a1a5a816a6592d4944989b2a645413a54d170834bc4d89346422a95845d43464bb065a2a9b82c49497626c9ba1a22e4dc3588b2c24a45d89321a8892ea7827a8a95b26e4aca69592ccb293514a2c523)))
(br 82
(br 110
(k 4 10 0x4acae8a128a4e4879370ee132ab893)
(br 162
(br 116
(k 6 11 0x1334642dc1ccbf29617e2b5192ba888534bf4ac2fc8c8cb26e4b92f1591374451b11113a46c97888a6e4f44ed0d196222908598cb4a50f)
(k 8 26 0x9d16d4dc3685fa7243c8b93f25a8895311b50c13a8b90f050a2e4dc23d2b18108111413d112ba4f49693750c1b43359450d5912b51c4b4ac91a08f4ac6913562452cac92154c4e49a94726e8d85f52b222a099629604e93622cb30da28413aae8a132c2da50cb311e26c5f8ad196a5a220b513ebb89b15b4d446ad6296608888c118e0da274b311a54c5fa7207d1b21b4b35041b52b15d46d334649d865a5e05bd2b143185170e65749c9964dc9085b8348b711a658a192e1429c8a34bc25a4dc9e92b25c112265110a146446a720968d22c444a22285810b70c216e9ca5e8d8a084649b17e28c4189c8b732c5a92f4449692b11945d3309b2b24bc25c444ad22e3045f88896a5e4cb1129da1a0b588daaa6587d2f211a4796729e31c4acbf08321e1c4b30b513aa186598212e10f2a665933256a58a59368b846c1a4cb13e27a228c89da4294826c274bf16e09d444b309b45c63a324f49a92121e4b523))
(k 8 20 0x14325a5f94105aa6620c4b92115516a0ccb08b08ae8789c91a06097112d2921ea08a10a117e8d813a5a6582fc5045f9964b51b2865444b41965fada998710b6a7241860a562a287a2e1420b54a57130e25260851a5623410cc08fe9b896896aa22ba999212724dd5b0a1894a1e21e4684685a92e5485ba5a4e45093732d2f4341292822844ea1e5a4a58ad179256969962864bca0843454996608b126a445370a0a362529593726a444bf4540954552918e43d2304cd2914226e9589f2be2da8d9352d252cbf25e13d16e2a4a8a1a2a22dd292228782425fa6e46c8794b26a4688893748ce9)))
(br 140
(k 1 0 0x0)
(br 157
(br 77
(br 110
(k 4 6 0x1414954f0b118e4a5431434e450d15)
(br 134
(k 8 18 0x21e504928a91821025f82852b17e2a4b11414cc0bf20cacb461c44dc2ae27e5195a879410a316f43cc113a15a25ca90a911a5f99694850c658c14dc4dcbf1521d44c8791425d8508bf46ca682a29691a2725886bcad8b1a4a5d8a90929761e4548732fc19616ca32e6968969592562a4970b74cc0bf5b57314d09a2dd430e21822a4cb46d4117323687a2e14333627d37312584b99552ba4e4af8968a918a304c695d27248541141060a825c4b095528a45cae9a350c9682f93753c116a19968d82821469ba861cc38a361622248312d2e68b92e282998b9814327cc7a3632cb3abeb688d8cb5f45151709f5549482fa5a1764184e94118a50caaa4a07346ca285499628d372fd11)
(k 8 22 0x48c50c5150f13d19694888a6653c959d22525d8c726e2d25545349c8c10a4a522c42c45b17e1e4509469192d4545141411a42743053745422cb148c4b8459152fc9f9464d459c13aa292927e59c6393748c4dc4dd1127ea097713e2864dd2d1671114dc5193f26a2229497e5d896a6613728494897111504cb05195a2749c92d18e4dc50a560cda6e1425d8c74452111a9284a49b8b8929204ac94d1324d446a4a4451b1231430bf062a862654146c2224e4bf0b197e102274bb504a31062864e44c8549432aaa085932c2742740de4e83a9024f54125a2864d45fa425d832ea19730994f454a8252c9693546ca109d0bea724d4ac976958564b10b69434e45f8691522864c896862a8aad8b7acea08a192b4d428c5154318e2a44fa2291a4a43d17)))
(k 1 0 0x0))
(k 7 23 0x1494a4a093514224a292a19622824a53d13931c5485897e4d8605432e62fd1546c0a91431225149a8a92645152946cac8ad862448834932c09a927a17e9a99528a28a6552946c4a55927e129624878a1ab24d52b5241dc5648554410aa48126d4a524d51b4cd25050b029c93701a5250f6282a19372640d29289ca365896507d4a51504c9651412849ca56252ab915434b3)))))))))
(br 91
(br 136
(br 102
(br 101
(br 95
(k 7 17 0x8d0e615c9743c25c3a8b60a64a88b1171e443c20c5707b2349b12614a5381cc8d12a1f43c86e1361845389312408a4b92722a1ec3488115f50c7f05285726c1d43091e14a4642d9251ec4fc9314e1f44a8478a70ae1a43e8811e41cc7f4cc54c9381d25347329246432aa623294a6611e24894a1e11f23c7117b14d22a98a36434a9)
(br 135
(k 7 17 0xb312e9491514b0a5b0611abc9061068d85fd690f262ca78b8ab60a28d83991ab1831c8d2cc26c29c478f2144418b2979254529491520392342347b4a5334c42825e45e48d08d24ac68f2294348a90794554313212918e9d97b0c618e9996508d57c11aaf9668f825c34a7e28a5286d1662a4e904b88b91e398c590611713226236a8a07f235294cc52d1f0752522a44b8ad2cc2a5430990994a49a9415e519)
(k 8 20 0xf62cd4509232a418a28da11f4a4c714509f8ca94843447252a381ec7528e45cc38ada8254cafb9226a0fe948520f21c84d895252268a289513f4a4928a515f2da31ca9b4230a660a2a623a9291291451d4b346c20c4956350c2a49884cc4d91b5dc830a291a266b68a5a1a46c750721341a4ad1292658d15d15d2524690d32a2ba41af22962f23692923608d13221c4a8ea0b694894a86a28c68fe4b8a58938a993f25299894a3611a4a4a512e8c894a7614f5e5430b48a25bd6503915211a2a423446553102999651842346f07f25d3109391a748a2a4a4552d)))
(br 93
(k 8 19 0x5b4ec8d80d22654147c26ca0a6223e748a692914514553423cc708f4a52514511e2649f89f26c5a4710a213623c6f13b47c74a8691823d231d24348f8f206d05b4a449c12a50c5b0e21bc9f936a295304da4a11c9d98e18e4a4a480b6a096f0d64a49b10c498389411cc26c470254995048f47c41a4623e25aada36468a711b53c2462463aa3e0b62ae2ae11ea0a468f91a04687115ea295d48c47d7950c50c5143d96d48c8309953c1b447c4792328616d4525c2b6a992f29d19)
(br 89
(br 141
(k 8 18 0x2fc2e2ad90f4c45249884221ec6abe28abb94725e28a17e17e3ca6265541131098a524d50f52c5ec2f6cfa9a4bca2a46053ab2a69392e21452d17105f8a95b45395b57c31a1a011aad8a22fcb394f292d08c20c51442e60521f8c5184314a705f25c0fc3913646863152af8235b5031453a8a30aae91a18a42abe304750a96544c415725a468ca525b90ce26c55cc126a5152905b4512524683d8ea0c215b564752f25f94a06e49f1441694f116308a911e2945149714943c388792b519)
(br 145
(k 8 16 0x23e312588588751945ec7d04fa726289c98203cad292949272568a5514548588a69690a397b5a5451e45286d5471624b462a7225aac89988f25e57ca94c474810e4fc27ca5abe26c8d32a0c256a8a8c8ad8ad8971362f8a91af0af98aad963464514832da3a57d0b485fa4a5f4968e923e2357b07372c50dbb02f62b8731842c84d2d22b5250b61824b9362e647dab0bf28e08d2fd2525a24a8c898ace0da22ce952d29030965252314879360611a4ad045906234b1119294c7)
(k 8 17 0x2945f88d116183494162879250d218543c5fab2a297d10f09b09a29d4b25a9484a57721ea485292d31c27cc289b0872940be5289315a59cc714b5c4be826246a9624a4da528c8a590f15b4651f02d88b1265f87b0bf5040f65fb1626c20d5b0bf4b50d4cc0bf17134e8c8ac8b6ad8bd95b5fc5654f1a75242fd0d4cc4ccada4e026a665f93f25ea581acbf27e17e2da3e23287aa60a297e0634950f0bf47c18aad92f28e5f4c59714645945885f8ea868528a595f25a4da5299a8615249c97)))
(br 69
(k 5 12 0x4fa460da0da8c85051b2948a88c92315e4b9362468f8a717e4bc46c9187b17e99893)
(br 95
(k 7 16 0x125232868d83991a236099360941cc51d1b24615238a1e54c29426ad212948c11443c4293648d3129e21e8c90d24a49c8301cd1b26c13e8d8632a6418690f62d8ad8fe11e182182468950e24fc304a091929423479057d4d46c9291f2fa4a52326c1eca708f2a53308d88d86e4649296928a468490852542d8a70fe25c93)
(k 8 21 0xea1294644a8628398ea5348bab64684791925c1e4a706353c2950d46c0bc9191e49cab650c9489921a8d9254b49b046445d5b46c46c4654f1bc16225412a8d9029888d91e1d29194f18e3c93613692a1e11911927c5793f2764d80c68d9294c48c93f18e54d0f04c49f46c57a4602713e8d89727e4eca592d14e5056724a23c21e8d88d852a3228abf874a764f887896a361fc5797f29ebd846c9f0feb388f123136639531294fc4ec26d2349c3152525e04fa364da6623686a864182ce8c93b26c46d2312e49811a23c6285f26aad8e609321e21e6094d46c46479036a1e9191516722e4649726d1f))))))
(br 87
(br 81
(k 5 13 0x1190a9a621ac4ed2913143c5a91915d515430be0da145252358c51f4a6a3e9194f)
(k 8 18 0x3ea3e23e36a8a4a42b92148c092936a296156ca990643449425aa28419412de4a53117f1362a647a3291890a1a2468f8918dea1847d4124a52c47c0be0bea98ad2868f9252042868b91e0812c6ad88f23e4849b48c47d4f18f434a12ec5a90f26607d4c410e2b2988ea869150290408da2963d83d94a3484c50d50452428686a52248d92d41654c4a112a2a4a18994b45a41a44c5292d41852d12d45525092a764344eca9850a3e58d41086a5221a3652d0d91cc5094109096a8fa8623e29a8683a91f60c29a8faa63654b0a1a5a3645a856a5214286a624b8a284192e24a8a93306d29422ab48aea661a560c2047552c9d8349415e452cb89292764cd634c44c49da5a87825a2b54f1275b4a504f434296a98294acab6999432c60f65a49495aa2816a3094a1452b42b4a2a66b28a18d923c949350ea1420f6999434353102b57921a24e3896350c97464cb))
(br 82
(br 116
(k 6 14 0x3990f0b49551cc50d2317e2d5451450ea2b4d09272f236519020c7322c878bf14625c2fd4d14f2765a8ae8ad2052915507d43c56929584234949610815141e88ca4e1b448d4d0751163e91e1172fd0d)
(br 152
(br 101
(k 7 17 0x15b63450d651412ca43c695a4c09151651840c2968bf5e407b2350f4a4515391651431849c93304f06d0864bad214b2a646c971cd191191244a41894d16912e20c20c571a41b46125a12909e14e93a1a1843e840a5a2496a09a4544585087b184948508ae0691849493925a0c21491a142434751290d20da3096a638266b291b0954a48d1291f411ac5a1a21a3a95203696a2ba3e91e1cc45c6f1a14bcd9)
(k 8 21 0x4642ba5aab65b409b07347d5b48cd196d1292fc26cc721a5194b0b511a53847d2314e2fd3b029e43c8a89f17e41946284568a692aa19b511614d2551f11e22e2f20c21625a5171a416849272ad8a7a7611a4a822a3205f434750ad4a420c2355b0ea455630610b14e54d1b24d83043648d26c4346c96a22c3654d29c16f4e43488f21e5341a4bf05b13e0be478bf21e1255b0754646c93605b17e4195927222a0be5893622a5490f232364a35b51b08f2a64bc252bf88f48cb090d14505f31c5fd2916d46420c28c45a46ad8a71291621350d23463c63d4d23e4bc07e58834af2144da97b57c9481624689193eaf87f11e2be8c88ca9e232979068d88d8a793527e514a594308f60c9792915b2869190631d0f13918e51446d191191fc3494210f46cb092928a4343f857ca9a361cc939451531fd6d03990a4a4614834cc4a4a32fcb3))
(k 8 16 0x9489a0c616aa69961b418e65839a522a48d05055d29a49ccb22c534879461452524694d48c28a4a48d29a2b65f966166132658a124e5686584f2825bc8d8429335b41965aa5a2ba23c5055315f46c599b212d14e58d2908d10610210e9496a16a368730b4aca4a4c704ca9621c9494325ccb16328c2ba51a4608d0b9ada3098e29c4a48308b1fc594a31652fcb308b1962cc7504391e0d43e8afa860fa599b2a2a320bf2669381521294f0ea998bf4642b2939652722da12e52c458c7514a18ea09716449c692c49493614e4e44ca7624e04a2b212e268d623263899152b28c7a7616a2fc8c84ba4e232458c71523a849c4cc6b1344caf207110e5a88d24249caca5225e1274a4b529ccb0afa762b69691928d0d)))
(br 77
(br 152
(br 88
(k 8 20 0x1b52311e17d451162fc8789c86d2c21e43992e12e9d98b050cb4af64ec974a4998d90bb2d414147cbb0bb50c47ade25212528623eada463154516a518368a28398f2468a12cc1974fc93a9628caf9172762b65da1a05a89ca5a2fcaa94112318d5b292a685fb0604b1d44a96d14d48c8788697e4b449891b6a2ba16aa689c8b54349a8c6af8a1817ca78bf11e2d21d92e2ec5aab621e28c5a88d1764183c94e2864a93945c6c8d18b50495252904683496aa48a4a1e4b45bd6d10d2fc53cb691f6d4254a74ed1b)
(br 52
(br 141
(k 8 17 0xaca9216d2345b44a49510f32c96a761ec4a4508968bf21e1ed591335a51712318dad03a88d5255f04503eaba2d2868ea08abc88d26a29e47d8f14953423c5fb060951762857912d3143aa2e2ae29ab783a97e28687a464546ca820aaada37d3b15516d4d51716d60c5155f06d1421f4630c69422d48ca1a4a48ab1219625453c2b4cb0948cb5749521a4b48a85a56c21a246ae8a11b2ad85091532c4d4850972464a8ea18a4644589527637d6d0ad9792d4a096d252a684785f13353c255b508f21e53da31be09a598a6a3e06d22ccb18d77)
(k 8 21 0x22e5d8bf86591a176176918cc90a364ad0970a423e46a9a0998bb55c2791a6082cc8d2fc28c48cbb1965aa5208f2b4cd87511a2544083994632c48d4b1be043b469191f29e246a18a59965d8ae91616929217cbb0e637c59846916628574a34cc2b4d90e688722e5348d30415c4a94d2d5450a58b691929a9991503a8da1e45a89d91a5743da1e65855d2328632cbb10f10f48c8c9661152cd2d31c296658bf12519627e49c999252d57714629e2fc92966196af865a824ec1d5170d94b50d))
(br 70
(k 8 21 0xd0822e408b311e1e523040a46b484796316628c43a32a28a681e4b523ccb1450f23042c98b3649d815c21e929492ccc10392b422c8c97612e1eccb04b8c2748609b212e2ec590bb05732cb54a443c1e41e4b30cb4649ca6645c2853b1462ec23e2b8b328223e1b4bb48c2b48c8509962c98e0751e432c1ca322ec2c8bb94d276164d94345dc1231e5b50b316475035a254790822846b461292165790b44f85e4519230e6304795dc5dda12829d82b6a696d2ea2849a8590c235a96af2182aca2e0b895a0ad45c4d16a3c8a1232c685b51729a4ec2554931414909732c3916a2ba29c3687b26a2cc29184254d19821652908f3651b)
(k 7 21 0x8d93b26648c59941176508850924a46385713e5741712be3c8b522e8d93b17616a659292723641ec490792722ca1a1b24354d09f1423e85098a18e4a8268850ea1b46089f18a2462464b4572ca47c2849f2ec868ad14f21e0634640ea508f2ad8ad15b2545c49192d4e42fca710d1422558903aab62b44993e0832b52946c25a3685d95a1d44589532c81))))
(br 157
(k 8 18 0x6397614507d0392ed5d15a9194d52499915050469182454c49455251b02496a2fca494e27e2525a8a192e454cb08784591748d4516aad81025f839a3e15d16259cac94650d292da918ad0a191f1421424092d12e23e9489f8aea28b529e5d825a5d89f0f62b4815845049688132c32c4a51f0948bb47d2309e27cc74942da15f2825f9825dd1b14d32cad8a192706094e8d9412b61060da4994332c59c65a525a83052109f2525a9761964fc27c8b97646d2d4340d25153f0e610f5146d06d4a4e9)
(k 7 19 0x6093311e1332cc46ca59331e44a88696a50ca485a996454bf060850c4f1625aa1aaa86591b28429c57cbf1968f8c997324a23ea193350429e318871324a43644b9962cca69154b45149f8811454a4a088f0a104692e948469821664c8ad8b31d51b0bf29616660886ab666d330c12ec08f5053f11618ccb0cb45d1902045f14323c5fa8a15f234b69670bf5751b0bf1662ce50d8313e6652948c23c0daa1a5a504af83a9422868c92317b2cce9)))
(k 7 17 0x16a13b23e5a9762520b28688f14e12a2764cc434a4a965384349325c8f88f86d1252a647c971947496a0da2543e88d5045e494932454cb04ca965982b4972a62347493116543432d3315b2cca1011a9495f2b647ca295328ea5a6662c4988b07f1532d46c8b988fa9653cb796325e54c971292a69f99617352cb288d18228aa99768c923)))))
(br 139
(br 101
(br 82
(br 140
(k 8 18 0x5444c4b985ca5e332a094f24e5bd3d11a0c229cad13d282b682669eab2be85a497ab24c50d05ca665e4418aba56968039a7ebca8652d5333655c389395144bc2350d12f4c49694516913f514c28b9046b0a21aa1a4e27aa78515431d24bd3109ea8a49c968e2a9a5215712d2424bd4f4f453cad21a1ec46814e66448a7a1b256ad22568684da5a55d450b9187514979575b45fca792f49c4f420ca1a5e1ec96b0a2722ae4cd3d25e31654ca292f50c4e43991a3a421e57d4326655c978832b455c0d622a8686856a422ae96a62b2850c18cc71acb78a712d4a535)
(k 8 17 0x4cc5644856526654ca68a9aaa988508284734ec9a9450a74c44690f266a089da9629a1a4b5098a1e95823c5c846a3653453a625049e92f153454958d94b42fc5aa5217e5a412e5f85154b4b55316a43c118430bf0a5aa62352d21e2d4830a0b4a534a58a113143d43055c535432fc9c89928a5bcad92f13d23d4146c16a28446a76514938a0ac22c29893913b24ea69294cc50c214579060e2b484192e31e5a87309997312954cbf25ea68870b294163c0e69c90e1a4a11d42449681bc992b2878a297e2665a94e86846887a62434e9))
(br 148
(k 8 19 0xcd14512723226c464cd2665145f21e9f816c6921e17d1a49f921121594b909915353ca287219a2898509f90e19aa290207316c75092a8a5645aa9a0ea4d80d2a295a232669532821f45a90d25a4842d54d2bc1269294d1d24688c94f2aa2325354312f29a9e92149c9711b2661710d28695515f21a4cd4d2fc4cc8da1e12e7484888112e157244a1a1a2863a43d94125e0b6a9a7a286286bc95e2e463ccd0c98bb152ab8ab99a50c7491a25611a7492f12f2d487465310a1a6249d15)
(k 8 20 0x48446a4a12d5449c875434c293f06b0ea0e66689306d2964b443d334fc4d82863592e5ca3212e0e6205310af049902286204af25c9382049733450cad91a03491a2a58d4c525028a9d91a3352525a9f8928c73a42e4245190b09228785c848a364b8989422d433e8c90f14517b21e514a18bb56c972644fc5c8a23124649f8cd1322e82d8498994fc17c4d8ea312988e91a415e508b51ec51450cb085d2ca9882d9452641d56d0af1ec9fad2075214564bc8a94ec4c91a8684f5251d24644ec8d485410a8a622a219a5145c8a95042352d1b29293908f2427482d4aa89b234244a0a622e457a1a24a4ca9a14243c8f819a868b924aa092d4ec43d652568a850c9723651496899850ccd25d191191432761528d8c72353102349ca8a3a8f60a789b46543236262c993b29a4b4998e924e4089593145535)))
(br 93
(k 8 21 0x14112120c59c478a084094d25223d452768f8dd48caf0dd21c242a1a9e0a149418e92896a1a9d8aca321822bc4c49291e091b2e53d251069d90d1460af48cbfa86ad8a08ab91908d2624f5411314b458d2948c8a94f47c6e84192532e4b48a9670b1a4a9da964d8968dd29c25a5390d26246409b4652321a29d4349c0a2835a3e929530954a49716313555c23e479571264ec2c68f836aae57c4292d2ce0e249847c5b2fe5bc8cab64da4a4691548c8694f14e374cd0918dd2524d8a18ab94f2869884e49b49d2521a3069689199a8d84ec9c8972823745192321c8c92906f29a21a9d82788f4c425d2d08f48c48d151ba4d8a983a92323c3181b46b1cc3789308f11909291929e4c5412841ecad12a4094d021d594b44e50d15258820545262949060974644c8b1043497182a08992848a860c8323296936374af09192e2465784a5190932348a91e28223e9193b15e4549696526c538dd3352b)
(br 141
(br 77
(br 160
(k 8 19 0x13d13105f99a126a79a321e2d45094555ccb85cab6126284cbb1e928262918992f24f49992119a454a7ab696849433e5d5252da4846297e43d434ec2b22d4252988b111e20c564c52fc5b4609421422343a8519393149492e29a2ae314bf48c08f24c9d97e1bc4f95f12e2625085fa46a1a4a17290ae614d2623057314e50cb782e48521e276a1aae56c5a85c9591324e4b4898933314538b4b064552d05348150c11a2e4bf5cc5889916a49856c23d7363c1a5a51be50a1a13155c9c98f2e62524e44c8b98a12aea1a4a4ccdd0a125a4c42c2564a7a5a5a44984ba8a304a6a1a4a52b)
(k 8 20 0x969621264d4791721628a8ab8a6a5a1314b52112d5a419f2fcb7a769a85893e2e44e49949419a43d2516a25cc787b25a94858825c14d25d2d494938b52c41f4750b52942c49f4c44c53d13245426292a52348205251724f45294d1322ae949ba0b145492a5614d12d276b489902fc934c4c296912e94856455c47a524e4bf0e291896ab69282b2588a110a4d423cc51355e49ca625144c9294844952b0d6a624ecbc8b11324e4dd2341ad2b69689316a454b12d2264be89d9575350d))
(k 7 21 0x21e2765287b126a1813b14153c8313e57d4316a2849685291512e4a49189f2442f946041946a18f609128c934c49384881ac5ec4ed6d1570348d65292d2e54118a8692105d49410d2e4812424884949e9721f45292d4a42953516d0932f23643ea624848d28c9397e3346e88a8aca5a9588f))
(br 61
(k 6 15 0x5782bca306b2768f97f2864854517e11928ca511e9189302724da4a59ca99291394841acbf08d4ac47a4629c24651926988cd)
(br 81
(k 7 17 0x5789b14e14d54c6b2c24a448c9691508d58c5794d4ac86a625ac04dab64a531356918578df4ac364499222525f82bc90a46bd811f1ad1948c6390d29448d6b09b4cc53a8a0a502bc9b5646b04c4851ac4997e06b132ada3e10a2bc8f93112695a4604a4bf1ad2313220c5890f4cca797213926a56409b2bc9f858a3e2fd250c7235410928bf2e431c58a3e8a8b7a629183594a4cc31cb7a424353b)
(k 8 19 0x8f99a1420da9893617e53c8304b4cd14a2846b56c0d24d8c60e626c1b04b4cd1cc6c86304b9361ac8310a2bc2b12b09b21e39895ae658c5384da3e2565f835ab60d62c5530ec10695898a3e29c49c9b12c26d4312b0d64d426d29242998958a109b4645a8dd01829499a4d94524e2e4bf12b232374a08479362644b24c23c3592b025926514a792714a5f91f136a585854f25612e669331192424548694a090aa6ad935102584948c721a62d3109125626c9f9150cd2569883592b49c9312714aa28af16c56ca1a7615914126c98a5254c6381a45f99a52c5091e17f4c52b1062bc938b928a4ed23))))))
(br 154
(k 7 26 0xb11328a9392522fd1b29e4ac87818121ea192b1a446ca112b24cad88526ca78cd10e24493a4a47c27a23647c990a94c49992b374468a51154a48782863a9290b157c4c85bc9c951142a4a5660cdd29610f2ee34866a3e28533059da30cd50d1b129292c5887136292ad8b7a1e60d57054a6233446d95066a3ebb88d8be62c47c7313915746c4cac61322a5812da5642644a46943c55c4c8c0a1e4cc8748c37527122929664845d8af25a28c65919)
(br 145
(k 8 25 0x2c446ca0932162468694854a446d6f0de27c5793f2fe4d89301828da524d88d1722446697e928bb14626217e28d252368784d84da765042c64da6256ca58949164e426287a4a1ec498bb47c15224c15a9494d17b21e549392345bc9b1735644a41a4750790b91ac3aa3e24c994942b2928a912609322c9c8734a424ccd142588126a48851495345049904cb3211a2b4a28c22a42c6498a9292264c14a52527228424a2ea7a8d8a512924e7496614125266a5a1622aea0826424cb11410694a557142929660370b622c58a821ed1f087595150564a88a143c9e9451220d25c96647c518a294a534a09392622ec969154ac0e94a4589592828791548447d19)
(br 166
(k 7 23 0x1748d05681990a1721a499157093932a09362764085dcb30ea2d47b01fcb9214548cd16ac482a5310a2a523487b2d628a398308a4a524d830454a526691a9295346c9c9ba4bc90847d41256244948af1724c49392f02629293f4cc12eb48bf2be498b280d22352924c528429329596b09b55c2d699a3e256adae66e9272cc5d8cb12b23e49c9782e6999ba94aaa1baa591b43496915)
(br 178
(k 8 24 0xa195f17b24d291425150d2b6564a493d3745a82d632c334970cb262528b5a8a74853cb31365154b0cd54c428af4a50f06e847c53d331824fcae9ba9488714254c2954b434878994ac9c8bf90f1762562ae8684c4cb1428794a50519052a1a2c45a90f51c1592522544692e4c4cd1624652d12b49c43498a4215314123e294b994b2aa4852918e749432560e647c485412b21429583749097e2e44ba5208b294cb2628692d17649d3b0a0a1a43c5ac95a5297915)
(br 148
(br 150
(k 2 2 0x8793b)
(br 90
(k 5 15 0x2823750d23e43c4b8cb4ec08743c479d22768694a11947c9090d49c5d89da36244988af)
(k 8 23 0x19a2944b959023ea19592c24bd2b1165ac9ca1a0f65aca195f55cb19272924542862d818d4f15f50cb331e0b69d812e8f8cc9695cc95a8213357ca29392d658855cb16942341fca903faf6d2a9211f126af97317b694b5aee16219a4689911f5a454b12131134668731726154317311a624a08b127225c2fc17e95ae62c44b9662ba5bc2153314f4ac9cb1e1455cc4b8e24d8a18a78e263d3b4951b15e6e89591f2c627c5f95929e262a2a3221a4eca09462ec2fc4688692e4fca099609f84699a4b9960cd32ca0865af61acb325e196ab9330989964587b0cb0529964b8c1266134a58b326c42845aa64ac14b122598d247c3d88b13646412e4d8a923e244a58cd4c4234d9a562565449789f3125849e9572145ca9229e0b10f6599335251b05f4a523e2fc334c115d4fce923610632d0d22a4ad3b16b1932ba9d9462bd0f)))
(k 8 30 0x3aa1e929272a600b994923e25c3a89946c47ca108b26d2557c0cc50a1eb893f24e4aca99666e86e92517157c8da1a4b4b10a92728a9212322b25284c5590993349392151c13322cdd25a25a43d5922a4853b02cc54a624e49e88d11f264dd1964cc9581620ea1711525ed5f0a9144b1172598810c62860d617411c2113d152349452cc589322e2524ca83488a94f24c58932b1a366e8cb4945a803a83aafe4c99509947d2b2e257cdd17e598a31764c45791519646d0d04d8cb4950f01528699a4b94f0da2cc515314b423650c2865549ca36929672b64d8a317649c9991f1964ac9690f05d8a321e4cc8f8cb1223345c87b4fc4b93122a46d0d4ec14250d3330255c55d732c24fc9894a27626487a422628ca822562568f85455943c8a84c51546d2f))))))))
(br 88
(br 107
(br 141
(k 7 19 0x4b825d5327c3f96b11a07b28c4da760a219c0b34d4a08a69234bd491235e43f84452325a4d8f60bca9a48d351794ec978b927d3704a51f27d2729e0a28a4a2291891ae25846c891a4249ca0a6e58ca797709754c4548f8a6851851a8a2944da3e3d84faee48d3b50c27625c5252325a19c9b1232eca989ba5e37849c9f09b1ed0d0a48469494d47b2424a52b)
(br 136
(k 7 19 0x4d42054308d0992521246306313d3709ba6247c8a98e4344d849a4e5d89f4ec2522da9b8bf01ed5f2864b46f03da62bf84f1374bc214bf27e469761c44dca1887a7608d4c55b08d2eca3031894a625d89f49c4dc21c9913e1c43d8a326c19a5ed431361452864c5491434dca301dd69574249811c51f48c07b176318470bb0428bb21e989291ec8d06311a9b828a1dd4347cbd9311375b49b09313693a46434b3)
(k 8 18 0x2922cc136524938f29188fad24845c95105d94613b13b49cbb16649812ea28a89452bc49857a524849893f0a28f62e50f28c378498bf15e09a28c5f8af1ecbb48c15e5186f051a464991e11f15a28a9682b51f4ec1c45528ca589b19a4fa8611a4b4568908958c71454dc98a460c65c90d252518b5a9605c8ca918a51292b44348d12b21a2e4850469464a4a19765992703f11a29256a7697806550d1f15a43d3b05da76126978a1a8e4d49390f4ac27c544ad090aa29b8485372d29789b88d25a33425a51a3e2565685193625e2e44bd3706353450c9b2ec14697aaea489388d4a52312b43499)))
(br 87
(br 149
(k 2 2 0x4c4df)
(br 93
(k 8 17 0x930f65f41524a4570a11cc284498bf2052d0974dc2fc5086d51c26c2ae428548f65f81ec5f93524e0ee4f9422864d83da2621d3707b14d4348309b99a2744c88512926e49c6d1364ba761424bc2f94915249c45cbf0bf47c1a427d2713226c54a6ea08479892ba24a50897125098a6e2523887320c2a89911723c5488ba4e26e23c388950ba0e24b936a184c8a18e213a6f84a4a91ec1ec4c92e898388a11368f89884c489943534938ba48444d4515325296837c5f274bf48d11)
(k 8 18 0x2b2264a9887374af84da5a0de24c26d2d10615937cb52e657c28c27c9b2424348a8834dd3b28e093102968c745ca5822222e4c50d142204368f60594448f8e24549b10a14307f2761161ec8ba86af92712d26d110851361ec8691552c2628885922a494448854d4932fc87a26014d2624289d14315f47c7144c1c52724c0e29d91726cbf11e43d1113228d2925e02f844c7112d49c9d89d0965f92620c3b95b11e4dc0f68991f16b0c724a9d95b23e6288fa1e1125a94614344c8f93105d1ec9b44523)))
(br 92
(k 4 7 0x1252fc4987f0992cc8a883)
(br 102
(k 8 20 0x8b2d691899a9646849a3e28450c9b91f43c2865093105091e24a08f2357312949cb302648f2344b83993104625c8324e4ec4949b50d2329e0f603da8a49c348de28a494ad86923c9fa4611a1421c53b4bd3704d88d66448d3b08755c28450d235051f2ec2462465d8a112e1232cc478c649c628a94c448d0f08ba624da3622e07728456d374ec63a1a0771bc4b47b06f0a131c5985f24c1bd3706f26c3fa2626e48c1e4409364ec898930852cc16c9726643c9f44414244cb322e4eca7)
(br 136
(br 82
(k 8 19 0x26e4794609782fa469898e26e50c9192910e41891a262aa9396626c4f846896a263786393b0de53810a639665089716a04babe3f83fa8a0a1a7642a261541744b5131c410aaf92929e2be3d844c7b2364e4449260fe44d6d2343162d53b13a2853513b2362761cc3894f554a924e0f64dc8685aa2613a3f81fc4f3a44344e83d89f46c3f8ce0b23982851724621a7492e13744c11e968d22764e8988461122688da4e54936152234499330a948c898548e60afa26284c59431521cc91a3651c2629495b26e1cc12490a463d81fc932b651d4f21418d2714309d44c4d831a4e4f8949410b22354509ba6244cc72ccbf)
(br 77
(br 83
(k 5 8 0x1ec1ec9893e23644d1722a5f88b87b044cbf1ed3b0de4b90f)
(br 111
(k 5 15 0x5b53b5145d93316a2cc4e9412aa53c5f83da6e51c4dd1f)
(k 8 18 0x50c50847a5a11b4c48d0a1125117285270e92625a94b10e4dc28615757d1f2522da8b8e911f14222e3795a049a8aa48692b650c8f4c49fa461422d409347c6d2e64dcada4622e4b828d451450811a4970a62246f0970b524c5f14f06d29a2b44690d47c47d3721d3b2ec48c096b323b8571321c93f09760c24c5f10d09d16a234a321c4dc1bd2323e11246851942ab85a89192e74976898435132524c47f05f25a23c9f90d1422cc268ad27c11e4b8a943c11f3a4a485f0e94344353722a25d3b1330e62ec3a4890862764b86711e4543d8b349429a12694a4624a8b821a8b88b8ba8d88d1263d89689506921a5a88d126af85493716a9d82cc9d0ea1ec5488911a174499d29882c91f16621a04b96a868d216a4684b94221a21a5a8732ae4cc2489a24c7b0ce0f621a21a2496a0f6b682697622c9f0468931c4134b513a918235570b51ec1d51b21a2745d44cbf)))
(k 8 21 0x599760971065d93b2b69180c628a3888d0988f63f8d924c4185b42c8e212a429762a44e97e0ee0ee4987f2840bf1ecbb2424cc3f89327c51817ca317624c3c8710fe4d41b41bc5f2340852249314227c2f97e6385f87b29c2b64f8a108520c5387f11a31cb3047c650f6498a10a619c27cb30da28c9700bea291a518b312625c4dc7b06f0730de24e9185f0f61e48326a08115343437a5a234971232a4bb13b26a2cc1ccc524e25c3d94224e4d4af89a94621a31d2d0a65a824e5b52d2ae5d91f1521572ec8f91a314598598b6a4e31523142a58a721d130b584a8458932849b86f13a142468b52ec4b84b93e13e5385388109717c25d370ee1a42b89d03d8a71ccb089d26e508b528c2744f89717e18cb344cdf)))
(k 8 24 0x2562949d8b509f14a554a49592629191f0e626c1369897e226a184ba4e059a5616a8fa8a4bc4dd2908da1e252968b544c2564cc8f91b4eca796d2b644c9b4344dc5352329616a2264da1a2fcbb3a44b43a45691b14686a2e4d41d29894d26a075374968d22148f82350f11b12e0f64d8968be51423e8d8e65f96617e8692f08d9368b83a48f89726d3b09b27c518a710e31c4b4234c718a50c5495f0c75343153b22e04698e28ca282da9a4a48b89d15291897126399350389265f83994e17e48c9b44c44d2704b8dd28689825aac94d2521dc3794b17e8988fa1a4d92f0c62349a91724e5da4a1262cd1524204d9352ca5084d92324aab94d04d9ba9d8850e91a43a51710e8992d24247cdf))))))
(br 139
(br 93
(k 1 0 0x0)
(br 111
(k 1 1 0x9f)
(br 76
(k 4 13 0x26a4a4c70a94b44b8a715e454909190ad444498a3)
(br 87
(k 1 1 0xa5)
(br 83
(k 7 23 0x4e84549ca526a504295112620a987b2527491b2224ec95941294898332fc44cc70464a52524ec9997e4f827cbf1294649391115a3145a8c728a4ec2224b53128a4ec938cb46c5c92b2264081262364b48f9361ec295110a532c9590d4c4ac9272fca293b15a314638cd226468989460c113c87)
(k 8 25 0x8d0c502b342222ba8633163999a066aae59446d5b214b984293f2b22d511081284334ada3e52c3354326c46c889065f94524e2e49d933020cad16c4d49b17e13694a2618e03d88e18ccb13e18e4689b1025a82348d93b24e51499919226488929190cd4a4c1125284285111962542448989b2745a97e2e4548ad24c024a4991a5f88115a314549229888722226ca3032c2329e96329a948bf8a991a27c4d93a2225ed6d0cb2525fd8b16d29ab088cab646c11aa994d484bf4c4938dd25a4342b229a52d1126a2a22e2304a589725e49ccb13e134898954a44a5231112842625f9527492d23266829a4d49e89ea426591b21a748434cb4444f8a32d4638ad22a2e4a5))))))
(br 82
(br 107
(br 141
(k 8 20 0x2645989790625c4649b02fd3b2da0d68c9464bc2ba47c3f93b28c158612965a8cd15a11a4649798e23c1ac9714e1374d418ec091525247c6ca3250c444bf0fe598624a08ae246bb89489ba461fd6b17751c9b1ec2146087f0aca22504b325e2e40ae2152315d2d43f8a70852cd190215232e6224a12862cc9693b2529e83f85aa5e62c9da3e08922a2b8b512e51844416a88a32919531193044b87f07f28c5c92d04493d1a4978b94ec8312703f96654d1927628d0d08c96a2e48b27c04ba32918246508185234451925a4ec4486923e4f93622c638b92a64bc6f)
(k 7 17 0x2d49588f2962b43795712b3044f895a8626e11f0574dc4dd292cc215310b31acada222e417e42847d5117256494842a6eae82fc855344b80ae3d87a26e2e485126a184bc854ac4a44a543454a304ad53232454a32fa12a4f52928a1465c85ec9789f28c831151b24ac308754dc9898211519a09a519691262645710223c948970de2e4ad48c15b02b97e07115cc14dc6392b11f2e4a314324c988ad48d3b))
(br 138
(k 1 0 0x0)
(br 150
(k 1 0 0x0)
(br 99
(k 1 1 0x113)
(br 87
(k 1 0 0x0)
(br 92
(k 1 0 0x0)
(br 83
(k 8 21 0x28a2769089d80fe4193a2cc9a91a22c4c4970d912e2a65149b93a8c8a14444452711121e2851301fd2129a514bf2d2554a585fa3617e9b84dd11464979134344eca695926a49c8984e8974442352f32c4dc8d90f24e4c489886a3221eac9353046e9410a8a1e4dc9a82153d1822324e94326a234a6a6209b2fc88a8a49c8988990f21a5984bca9a1e434971ba94853425c47a422a68c84b8cb2328884449d49c49c49d192424bc8690f2cc4dc4dc8c9964d5133a4a0931050d2725e53c9b91b23e4f44f50f3a444d21065b168689e85f9455751900a9d243441911232d088692f1660fc318a9a2224c3747b2822344389f4cc2343d92f1b4afa525a8ad)
(br 134
(k 8 24 0x50d371532228c8a111a3349d8a921e26e53c9f90f23e32c989271534ac8d83f82d5454453b111266c484f8aaa7654ca788d28cbe88891f11a544989275c426e9d9451461ba8f91126249d4d2265f92f15a1114648d93d11a4e454d2b1ba19abe92f13d28423626ca1ab2465710b517ea691f2cc17e9b95f29611a8791106597e26d1f13e15110a9d9461532ee5fa322a4898dd15a4bc5143a52b1324844dd1323247c9393111944499966b286084ac9b9432fc438659369d89ba9e2b426cb30b528626d131ba17e4f868cbf0a22d4a323294941)
(br 144
(k 6 17 0xb2855545444939d24f4a78234e94c499888a364ac43c8894125e8f8a2a3204fa722fc8f9661665956f24e4446589744c196749292362da8c85fa4617e888a30c25a80fe59a1e4645191112e568c1)
(br 116
(br 101
(k 7 18 0x13113a44c574468166aea624e887aaa5f5190879292561a49ba322328992f51427421e2fd292be564a99372664bd192569e88ca722529388793b2a657c9791347ca6839a6a098a1e4e86f08c8a943c49cb523c47c8992e2843984a51f26e11e24c4b87d08a1a413a8795323531046aba4dc3a887ada8c97e0e61552349d20511)
(k 8 17 0x5551108da229b93d09d27a09d4449490609327d6f15353c97a3222625207120c4d8cd4449f10e4bd231191370fe2524449f2744391a0a914b2344493f03fa8a1d51919d29a5aa224783688c93a5444fca183fa8a2225151910e44c54488a52418a596a878125112840bdaa226c9da62948cd13151428407b5753311948c48d4d23615b1151f5142e8b691a09d232a2a6e04683b2a48912e174a294d075594ae8464494a409b20c56d1b276aa93701dc8d17b54c4f90613b1143b5b40ba28c4291a0c44d89f0fe2045944917c9d4c416d5154302e93a11e3a8851029884d25246c56c5159147c5099a8897e11f464c1))
(k 1 0 0x0)))))))))))
(br 67
(k 8 30 0x22649cb51324993725a1962649188b0498ca4a43fa2611e4d90d11133444489a625989f9462044a431853d131132d519054c650f6898898ae2744451925e4b93b1114c4034a262ccb51024988f26c44d0d19a5d81b41129b92944c979664683586543c2468988994229e5a88d08d4344650f1114c4c7093a3212905d91e888653a49e95f28e4bcb5898a3245486891a6e1ec4455309ba224648a866a1e49d5b2cc4448c91521e8f8b911f4ec48cc714626e43407946454a221d25a9762224085d91a1764645ad3511643c9189d9460ad4444586091a2045f0a314c2ec991366389b94e08b2464683897620c6e8a917208b1367491f1462ec4695f0bb25a918810bb4443b96a16653a5289842a964cc9f15e1726f8d7)
(br 79
(br 107
(k 1 0 0x0)
(br 111
(k 5 15 0x2e42461eca588b26a4ca724c4dd0c0965292275352d44092d44c8c911)
(br 93
(k 7 19 0x2096a435111749887d1ba4d850d1123629c2ee5048511e1ccc50c52be5449a91b1021c8a2a4e1544c84c51126c8c99a2e45784b8b296a2640f28c8888af84ca4612e88931464444771f416a3e89949c390992a4668c50a112d4648692326c25c16a4b8e23344da523743754d44c8a88d)
(br 81
(k 4 12 0x4695a4647310a10d25cb31522d51323e0d23e8bf)
(br 137
(k 8 23 0x608e91524e496874a422863a48d8b9039aa21fcad24e31e20c878388d612d16a35ad62fc3f8b58f646cb32be2462cd191520869431666084ecbf15a20d25374374b526e47ca492d0b517e31d232be4649b4a40ad182469d24648a8468b510a3044d91f4a4494bf1522362fca4825d2d19a26c5f91b4a4c091f2cc2b45f89b2053509a8ea5783345c8af48c43ca594923e51cb293b2be48431c31d2948c9b92d2324d8174910f235826a489668d84b0f615e45886a9a4c808d91a4a52d0692843c89293a514cd13225a5a8972cc8c89d96b1162141066398a2745a816662a46668972b43e8a944412626c2cd1b0de204911161cca7)
(br 87
(k 1 0 0x0)
(br 92
(k 1 0 0x0)
(br 83
(k 5 16 0x1114c49488d16a8d9450aa11b26c911165f927132334998c7)
(k 8 25 0x11b06b09346c43c7b29a16c4ea6213a2a49728a88887a524844450d23223610a3348fa222aeb1888a7e19aa1866ad6262af93728e52c5048d85252916d46c9b90d43c46d354ec8a93649c45825a16a46c3fa4e43d1128e47c9b94326c258552a652c488730fa12901fd0f12d07943c5f13617ea9894a7e9892528602d91a4d45f08d2743d94515a1fd3707f28a2752713724a50a2274894a1a47c8a919334b313508d1368690f4cc17b2624d84c49390a10a25259894893a9a4e8a1a5a24ea28b2942254274ad33425a8d89d2a42525996a889d24d45649497d28a4dc5051b11622213a94843d292fc3354d26a1cc50d1f0c546cb30cd13a22c949351229da4a1413a48892748450d1922a91826c6284ec5f0f65144484298a2744ba221c4e911b24c3348da1a4544451924e4cc4590226403d8750a615a46c9d9062544586b05f23cc5142888348731124687f1362364990d22a4649991f334c7)))))))))
(k 8 22 0xa6945152a092d1124a45d91b0c10bf4a4cd24e48c8c93126a0b309d2342ccb50af966bb88923e535270b34c4224cb14e29a21424a59a62284bf1650bf14220c3f93a07f274b312311b29e50c9d9332fc4b91f23465846a5a25426c9195a2365499a14f2865998e19619a5f8e61312ec26cbf1f511094a1a488538252334989452b226c7f17728a434692cc40a5a28c19a3f84683f8d25a98e0988fe244b30a79666386f46427463a462220c7444a10c4a324b94d0974a4bb44c19a29cad0408aa31c53823d111112849499a26c2850d0638fa29c4da325d8910a7176628a908884ba2626c335412848c90f122658488969292b216513c46a1e26a9f82b93603c2342f44c4792f2cc99)))))))))))))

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

theorem result : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H3_R1.H3 := by
  intro c p hlo hhi w0 w1 w2 hr hb hs h3 h16
  have h1 : 105 ≤ p := hlo
  have h2 : p ≤ 105 := hhi
  have hc : p = 104 + 1 := by omega
  subst hc
  exact one_case (by decide) closed104 (fact_or (redAt hr) (redAt w2)) (fact_or (fact_or (blueAt hb) (blueAt w0)) (blueAt w1)) hs h3 h16

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H3_R1_H3

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H3_R1.H3 :=
  OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H3_R1_H3.result
