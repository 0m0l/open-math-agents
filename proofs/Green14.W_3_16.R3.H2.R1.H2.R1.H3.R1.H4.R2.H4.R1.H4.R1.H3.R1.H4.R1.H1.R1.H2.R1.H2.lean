import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Branching certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R2.H4.R1.H4.R1.H3.R1.H4.R1.H1.R1.H2.R1.H2`: the innermost unequal reflection pair
is p = 111, the pairs inside p are folded, and the colouring extends one of 6 listed group(s) of fixed cells.

The lane-parallel unit propagation checker on `Nat` bitmasks (`step`, `advance`, `splitLanes`,
`reject3`) and its soundness proof are adapted from the merged `Green14.W_3_15` certificates by
Michael Siebert, from 218 cells and 15 blue terms to 238 cells and 16 blue terms.
The reflection step (`foldM`) reverses every lane.
-/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2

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
theorem closedAll :
    ClosedState 111 238 ((Nat.lor (Nat.shiftLeft 1 110) (Nat.shiftLeft 1 118)), (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.shiftLeft 1 127) (Nat.shiftLeft 1 108)) (Nat.shiftLeft 1 105)) (Nat.shiftLeft 1 129)) (Nat.shiftLeft 1 132)) (Nat.shiftLeft 1 135))) ∧
    ClosedState 111 238 ((Nat.lor (Nat.lor (Nat.shiftLeft 1 110) (Nat.shiftLeft 1 116)) (Nat.shiftLeft 1 135)), (Nat.lor (Nat.shiftLeft 1 127) (Nat.shiftLeft 1 118))) ∧
    ClosedState 111 238 ((Nat.lor (Nat.lor (Nat.shiftLeft 1 110) (Nat.shiftLeft 1 116)) (Nat.shiftLeft 1 103)), (Nat.lor (Nat.lor (Nat.shiftLeft 1 127) (Nat.shiftLeft 1 118)) (Nat.shiftLeft 1 135))) ∧
    ClosedState 111 238 ((Nat.lor (Nat.lor (Nat.shiftLeft 1 110) (Nat.shiftLeft 1 116)) (Nat.shiftLeft 1 95)), (Nat.lor (Nat.lor (Nat.lor (Nat.shiftLeft 1 127) (Nat.shiftLeft 1 118)) (Nat.shiftLeft 1 135)) (Nat.shiftLeft 1 103))) ∧
    ClosedState 111 238 ((Nat.lor (Nat.lor (Nat.lor (Nat.shiftLeft 1 110) (Nat.shiftLeft 1 116)) (Nat.shiftLeft 1 139)) (Nat.shiftLeft 1 91)), (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.shiftLeft 1 127) (Nat.shiftLeft 1 118)) (Nat.shiftLeft 1 135)) (Nat.shiftLeft 1 103)) (Nat.shiftLeft 1 95))) ∧
    ClosedState 111 238 ((Nat.lor (Nat.lor (Nat.lor (Nat.shiftLeft 1 110) (Nat.shiftLeft 1 116)) (Nat.shiftLeft 1 139)) (Nat.shiftLeft 1 107)), (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.shiftLeft 1 127) (Nat.shiftLeft 1 118)) (Nat.shiftLeft 1 135)) (Nat.shiftLeft 1 103)) (Nat.shiftLeft 1 95)) (Nat.shiftLeft 1 91))) :=
⟨(br 138
(br 99
(br 112
(k 1 0 0x0)
(br 133
(br 104
(k 8 36 0x871721320259721cc4da3a132a48c310ea89471434449293328c3a9710912ac2ac5928230450c222b389112616c738ab28c2046b0b916451cbf0aa1f4189c9028d1d5959f088946958488b90f64dc9988f28624c2e4c3182164470991cc11c750829884c90a23a264888c322435a4c8c327421c4d9772da09b2624cc398a728e369324a85b8d2122172a3a962aa17288a5e136204348950e25c43d88516e2ac4e9762e22544d85913a2ac2e8733222245cad20e65442889913f524a38baa5646c9193317526c2928eaee64421cbf2962e49292f2a45d4ad09b2c2828a489110a3049798115a4449289d2e65a52111b26624d19)
(br 136
(br 94
(k 5 27 0x2a60ea9692f30e46c6b85f94e0c438a6219ca886116e2d4428951325e4b48c1092172618489122ac568bb)
(k 8 36 0x12b4bc264bf1821562fd470ce13f2fcbb0ba132594265490826442e92328c0915bcb95b4ba84ad2f1566184c94932a5c54b12a4842444acc289714e2565c9821b45747124a1314ac498b315d244990bf2ac4ac61ae20e60e64c99125a26260871122164928470ba0c42295d2e23a82789d24a2dcd685d1565c4ae94917e5d89509148559026c911aa504a1a62494518bf2425256904acc312e26cbc98224a242a197920e4dcb69412444c9120aa9810ee23c992d4339910b9564264310be1cc5387b15128c2e4b72d216a2486b151254265750aa2623085c9122ec5588d1860a3264469591262d4910b91a42c9211aa8e857430c2ca4259c910995444ad3f0c21a4a985048948c504a32366a43888126e26ccc9492962fc2fc204872e4504a192b2365b4919373049795a14324a4c48d92326e1243492215a44861242214564d510224c4d969033922354a896a524d7))
(k 8 29 0x488958d714630cba9590555cc35c9589955c2f52d13f1d41225198729635c4b4bb50c2c2aa8bb46c415071312dc41c5ba925c85d10a0bd4c45b91b2d4928a39aa0b910a724d484c8bd26c999594c4739992da14613151caf8b309a204b689b11a5c94b5244c44ad492ea4bcb690510a618acaf2608a38499ae2fcb88992242b2828b30ba28c4c8bf13739c429552865683083ba365645ba3a25424c9192b2b22b4979332a61ec5996b27e25626cb91762fc4a89920a28ca195523a5485952b1ae51c348672e22ec5697310a564548e72925a48ea8a09317f494609522be0a209a4386935c4589d1564fc318750fa6a88e91210e4684396e5b42b22b25688920a434488d261895a6260521)))
(br 131
(k 8 26 0x139096a5e1228289510a4448e8ab2be2f4bb16e23a44868aa63045789c868a5213a3045a89b17a4dd2f2a22244e52b0ab13aac84e4338d517a5044792d24aac8a1a5e2aa60a221822d8a88d15e42544a45b8ad3451d094aaa4ac8e8ab16a244812924640c11a253c95a668294323a5c82224889c9821824e54925ea1849abe2b22d86083e9565644495f23a9484e88917a2452b12b12b2725644e52950c888bd11e434b90b9464a330c1cc5597e149474998b929e2bc266498bd4bca906899e2b2559412d657c57899a5ea58ac911264094a3a514b928c348910ba49c358cf049a3a49c23a4b4b7057956555530af51442849ae649c2728e99e519a224e2e54b13926c4e452cb713660859d534651b)
(br 130
(k 8 35 0xc303489d24625e9499112351c2ac994442e5811595c4c797915e12b4a44ca6e172244c0ac2252ab969152aa8939115444a53512951459c8888f48459d49111186544d72821ae2e51912f12655c35cc356c1ae9181d4911553049f92f282484a994b29e17a305610d7674a48bba322463e97911e618992a22bc54a720ac8c3554cc9792d2889412923449b9352b62a4579451ae4bc8ca3e2720c14ac8f9211a22729791930c4e4a9132525330ad12b2e45e911088972ac9792ce23c2e51f10651c388a91322bcb70d108d147444a08cf2e44288f11149c4e4ab17a2dc549760a4976888911561149a89aa5e1b43e84e90a0b9274b71574842ac952325445786184aa224bca995115e304bc9692922acd10489865e88f91e1063885c90213a4ca62222554ad9652d24e4549412321726b94911947c5b8bb2b24c4b3)
(k 8 27 0x444438bd11a2b408344421cad16e23cc117a4c45789c94625ea088d30c4a893136474488bb2f25a42ad291392a48c8146aa952036568b39562442c86911247c2a248a224749f9250874dc345310a9304998545552664949b9312ec4fc97a328d89c9662825dcae9492a233c2aa8d94f24e1a14e4aa8d7166282999750bd52c8fa5e1394bcc317e5c85fa860712e52914f2ac92851815e8d9292926b8c3464a2a461292a26b9aa5c424c57a4223612321c5c86b2ee525412ea28e5f8a4a52164978a2986053d4748caf2fe2dcab92f48498852454885172604b58bd50c6a92523e55cb293525e939821292b652c558b726a1d4af24e236989325650d)))))
(br 96
(br 130
(br 87
(br 92
(k 8 31 0x5988a2dc8b8ab23e36c1e53512209f4a4e90452243f92306a44470931332266142224478991220bc4cd3527e21d132c61568386da6e45c8f8ab9551575848b9333225accca620399569a95530a22694946252a78b316148c34422a22384750c295636c709310c44cc9199d1769c80ceb1a4e4a44c5610b612758cae9454cc24428a6d9612620ad13316234b587b2a6bf89b1412ecac8112b099d2c64fca29272e68993111449c50c9127e52c999732ae9a8b1a9e1b64c53716326e8f8a7845ac229c4b93708a5985da2e252156a1917136838b094548c7083d8ae8f274898a220bb41c9194f4e46513513527247cdb1d21b648c74a52444ad08d08d17c4383488723c4d8b714e1d23b889051284358610e91e4a9)
(br 85
(k 8 34 0x30d4322260cb395126a1d4a994b2c24c4839552722ec508b728e45c23c3591f28628a9c8e148c48ca913202a94551d292f22dcc196b17e3449f84ca6249c55d6318d2ae1125e9452f2a18a7899554148a285b0fe0b49f9522828f8aa9860554a5231292ed1315312222c4384b17e4fc478770ea14c318730524845192311a52c2253722e28e8f9512221229c8e12625544c44f9591c24e4991391841aca91766d82293510a50ca389b30a47cae88d1222c4988bf1422a4e9)
(br 57
(k 8 32 0x618db0aba6658caa8670ee25c438b72be2ccb986b13745c30d2304c2ed4b14e5bc52c4cc748b324609a3e2664d95313224e48468a62246b08e10c310e5f4b79612a62dc8ba9e1d2839130e11170ee25c8d10641c2b4509761d25b8bd0469122844f9521132b4618b71761763b8ae106358a294e1b615c870db2642242cd172ee2649186b26c2ec2ecdb106478b612318641c4391a4c489816c4120e1ec9f14b3a4358a717a0d62847493623c7084f8bb1d26d84689b1b64486d9323f847cdb0db49c5386b1363845b88313e2724c8a5a0e2f4a3)
(br 71
(k 7 20 0x225b51312429991330c518631234e41766196216c1a4b315225244c2d9392dc4cd4713223e166a190e2464d82729892115a5ccba91f15241c4c9234ccb091111250c93a2e2864c4224911232b45187513730ca0891a3e54c55cb0a262725d8aa9312ae94891a226d8e1)
(br 50
(k 8 28 0x14f16111f3a49b86dad652c585210f26a4b6874a622724847496526e5d89ca46545451391d47081c87487915a674b698114e4e4a98752a29a9ad1455744298530c5846d89aa262b274844a8a1d22cc4292722255c359862d6d48a388893e3a55d1614dc1a5314a44a408b2258f3029a84f14345c8f8010c60943b85b262214188a2a424dcb70a311a1432c241ca094b224c89393523a4c089aa8a45c9f18947c708412621dc5d8bf14e19c5988a25211328a449a93321dcb19b6444838971224dca785848930c1c9512622ec1d4ad0f2688225450723a4b10a31134d45384d5294cc99)
(k 8 24 0x55c5bca58a13a466d431571ac44c751664dc27d2314e2e248c59a3e155262a5889889ac244474959282b785bb7e29c8fb1a13e2264d8c310e5dc9b8a72b2cf85fd4323e49d210ad2462869b9554fc2a6508970c62cc6d85091a2f4588949862865b85088d26257c5f89b12e2c4b38b72c22cd213264fcbb0a945c252a19812e25942593518f44ca78992be54ca28b323e48c8b9993523a5330ab889a861ec4393f16e4dd291d231a599912ca2c29191112748426d4f22e47d470919331214c44c8b74dca79353025dcab93f2b230c70a7226653c919431c249c91))))))
(br 112
(k 1 0 0x0)
(br 97
(br 93
(k 8 24 0x4d82ba9493e428ad0b24d4518ab08d15a5c8a0b0a2c45049113a2569096314314103908a9a9721571a252d2715744c52d6125e12150d73256286c2a522621d4310ba5089481fd2927c248a315a2ac588912f4286959074e44e4cd9b124e504a88a12866156512b0b9090a5650aae56ca288f3225e412b4844793f284615290ca4d48385b16ea18989b6252aa850d29262a889893320e5441793f13a5d4a1a2624e1943496122620e2d93f302485410a2a824ad6505ca569cab20851b69498b1225c43229595715741ca8ab212149c5ca6e256b29411372b29c85e8912ae5c53103ca4e1ccba848a6e2149c92911ea98554b91434a4ba94127297a22143226ac92b2a23449885e8f24dc5b87f10a858252b893555c9c8b70fe29c2149b0774c4e9)
(br 81
(k 7 21 0x15514f2e5732ea19c4f94113508a2c690aae344504910150ee1cc158631570c61dd4108a344838358a124649d2922447c50b02142a884a45caae42c93a620489423a86523e0caa293111a7483aa72089244ac96d2f25543c8a093e4a44e4b914134441cad26288888868aaa58c55c88a6258447d430b623c9190b12741cdb1451352c65c8ab9d231e9c92908f4848589493a48d331112720ca74aca2f24e4a089b0fe584308ab0794a4bd)
(br 147
(k 8 21 0x13164c9481984915d2e427d2917a505110a79723a95116226a484419631432acbd89b2565689490a11e594448348b923e2b4b59072de5155926a159554a5a821a211529069214555231624585894b0751ec4da5e0f226e58d411434a450d3314114344553041a8655d3107b15a6152f12948c6849899926e5d49a94520e262aba561435fc36d6354455c5154325e4a5211cc29c469331221eca889b1062c443839942748a085ca6e4c43788326a1e4bf9512b26645645cafa262a285ca5e44c2ba88a562a2918989d211111a3f8bd2662aa5681190e2aea2a5212b2b448ca148467)
(k 8 23 0xeeae93527208a9592155c30a8f90e4dc26250a161d24e56511f48c47c378b589583a48b47c870ae2f68994f5d44dd45043aea47815c89916ab8c091f11f5ac8995b306c5844c2088722c770a7a46284ad8ad22660c8592f07f55c3b8ce0fe2225693936c06b55d2b2462c55f1210fe41a7e2464ac5651321636cbd1592ca5549c9632228384f8b920e23c2224f88347c3b96e107116508b6ad6344979212621290ea4842e9422741dc9b07723c4c5630a1215570854e4594b303b92920e39945166172b288910626cb71622b22145c8b31fc2dc2e55747c12f4e4732f447c508b13a5330baa5642ca7))))
(br 137
(br 185
(k 6 20 0x2e45e82524d93e5d41423b97220caf8508f611e858ab9b60850d2a08b117a83839935544284911513444cc348851a266c591293a4bb1792fc4391f)
(k 8 38 0x14b13309b26654ccb98555c2c93f2164ac979351574c4bb0c60d23a88598134444854d4b1fc2352715a16e2849701fc7311e18ca128c3a4832460c090b284b71ec13ea590211e4c8b10bb24e4cc4b9b612e49c8594725616c9f85f146284284838832ec4a5352460b4ab0a088155c910e92cc274948ab24e4383989487b10a5d8990a90fe1e4a305d93e478810419362b4db01cc9f2ec558811a228c4492209136ca892f11e27ca589494643821d8f09b4c4b32f425e5b83987f36c614e947c1d4a794123e26c688550ca36c97849ca589711628451a522dc548ab2b2164624a997925e6891f30a0974a4aa8ab15349c9886929e4bc2ac68a3e42cb1a82ab81dd572b45988f8bb262284599d25c836c2389d09991a2745192b1a25c8b8a623b89b13126444898ab250cbf))
(br 133
(k 6 22 0xbb0a08bb564518bd0f22c24c92f0822b49192b26e172565451122a47489894f28a2b444917246559511a2484a1)
(br 92
(k 8 28 0x1b62a65d9072e64dc08aa993f1d241c9b95d2e64bc5752926a505272660ab4ac9b92f26645c0814ac2663a9a2988ada825849c898ab2116258ac91e1331dcbf07726c41c9cafa6d89712b29c2b2be8e91375542f83ba6226c1cc8b152107574549352744c5932ecb3aae13711f2623baae1b68896e1312529583f8d1068aaa4c44915229c5186320e5cc2ac5d8874acb393349cb093950c01cd5749c504a32b26d8aea2e23c4b8b720e4bca391f2722ba4ea225845f93358c1175649b9610b60c48d26216427c8f14e2444b8a311126215cab0ab21c4c94226259828cb72662225fa9e0468db49d552563a49a96127228499a4605b8ee74852cb994111a8f90722e4dcdb2c61d2998bb28625641c53961146504a11354e4599235140ab96749d411272449585b36c5488fa6a24ea292f1574cc1228f9d21334dd292c21529c86da4653cad)
(k 8 30 0xb192109c91e08b4e4749061c41c41dc7924216cbc84c9562429c84c8bb1571e51709497655c8517126a7493625653a6215636d3f0bb095aae1fcb093926ca288f2be51c8b8b709393699a6e1312565da5e1b6544949412ce1644792f26629c52ce941c15a959331122569c94525e3a442a8609c8e92f2564bb4c48393713150c36c958811625e44497a2642f4a916729c691115cc22415749d5356449ce911e8f84dc47d452c24a49f8bd04489b07e14d2711a20cab16e04517a9890711a5185b36c3b88f2e629c8712b1331769894304d36cb98a30ee5f80e91cc8b94715aac89d10a2343c88f2a2504979371314a45494520e2dcbb10e26253979112264a10595331b6444a59365982f42451136d230b716648d4f)))))))
(br 131
(br 116
(k 8 28 0x49c5594b13a176a2821aa642c2354708728e49ca30ab45c5389a96e58c20ca5a6620449c8b9364ac9784593312258c5588d24e20413e1d5352c25dcbe87d10213e9496327e51c999652ec2852b25e5c83babe24e16cb18872aa0ee26caa96310ea49b615632a2449f4b449cab9621725f89695527253c2d8832be58c9795b15a2dc2eca716226c26d470772acb78b521654c22c49d2928c28eab92d2162152b12d1222a6518b712d14f25656c41a52508b125e51cb190b4fc2c6aa945252998a2845ade244218dda8e434555330bb49cb18a72bcc31350a293e26c54cab2bc54971102234b097b2c6286ab90b12951c4d4b0a7e2c451d2b0bb57c49cdb0af2dc4d49f94b2aa5652d0a14bd13)
(br 136
(k 8 26 0x871460452e4cc93922e22cb795315655c929552525240a32962ed492e44b82e50b176228318bf1b61a8470b91642845c8bf1b6cc86b2aa9597117aac89692b2442acb50db26c1462525c8ab15554c50c5707d26c26c6b09f0cc54c52c43aaa298558a366c56cb18c614658cb3853286c18489632ec52d7f36c2fe2ecdb2fc53a4e16f49ca18bd8a354c9c9291aa41852cb917a5c4ae8b52de55ca493f53c274ab823a86594cc8b8849cad2444d8b713e6d86d8b610e4dd0b12b09149cb10914bc2ad530beac6224ab93917a23c928bb06f36c948a18b6272559412162c62452d1431b6b782dada2562e49492f28226c6d96f1762ad271ce518554a1ade1acbe82e5274dc6a88f2ae42ca99711272acb512f14642c588872c656d4f30c28caf)
(br 104
(k 8 21 0x52444d470bb4d452d3711e554a185d9b6256b6852492a8e54c9b8619612a69595558c5245ca8a18628a6da720c35447396b1b62265d94b17a978a78db25c292a395e27229242cc34cc5445455346c5fc30d492a66a4aa96349c524a187f27259c112519b629ea589716e0ee5d94505198651493a662fc224af13946c42ca908d8b710e5192f1430a349cdb06942c5f9332e428cb18bd236186458db1762ac28abc8a95c45689fa8e10a9293344d4114f23636d170bd10a16c4593928e2fe04aa285552750c4b9b61869985195e1b68d8998ba2fc142c784cd6d0975155732a0d22ed731432e412e174bb15736c5b8bf10e112578fa2be21c618ce0b90a1584ae97115e5da5a2e256a2613e30c5c8874ad29)
(br 148
(br 137
(k 8 22 0x17609f5cd330aa82f1731fccf9412ac49d5b30e186998558d626c30cbb16e578578b746c5157b10226649cc192f2d663c4b95316f2bc4ccb70b746c28ac79b613359c9b1410d24ccdeb3a5e8558bd8872b25749a9431565e8672de27ca992f25651d5f0bd899afe2f693a5e2acb78db2e246caf8af4b4504aa95f057a8e2e6a98692ee5fcaf92b27c4e8ae85eaf2554959a50895c4a1986176c38958e60b92ec939b61762566d92e2a64acbbaf62aa0baa28b90fa50c810af2fc1765c5414b450d4f0c34cd57)
(k 8 24 0x28a04f9491e44395f5649689b16e5c93f17a5bcab86b10649ca989994614f4cc9593f0bb2664b4dd92f1062f6bb95b1565ac4cc3c9a51565bd732be09d28d2b2a6ac8bdaf22864384fc2dcbb1362f43b9464cd830bb1735549692f49c9b9860a296e51a362b60de4dc7714951c8b92f27e0a349d2d0775ac4185b023cbb16e5bc9c93f30cc588913251c558a350c4b84d8fe24e43855c774ac24e08a5d89b30c9b85b2f42ec9390a46cdb06d9722bcbf))
(br 156
(k 7 28 0x2a64cc5b9651465f4b146c9b8a2a96579752b227ca48bf10a55c9682ecb7504b695f050d451369a9372366d8e708b84fa9655d4529253c3a8bd2be264438ab2b650c968832a6a382e5454ac978cd8bb10661cbc95510e56c738ab2be2662745c97b2c654c42a861b696899a6e28e9f8998e74bc2ec9988b4acc3)
(br 92
(k 7 24 0x8985194912d13e899590a353c2ed451452269aabe1fc4b85da3628a9b92726614644ca79271024dca58770de0332ec9f2361466d8a912e1424b45a93614236c9693712e53d490db21d8304392f24e6194e14627cb71132bc31a0d8ac91351c4886190e4dcab0db07755c978a32265682ed2d15651cbf)
(k 8 30 0x2f4c30e627eaf89711326c5785eaa639c2ed0b14e28a5b8d509b52427c42ca487330c2d8811ce1f45b87f12e29ca989217a3a8bf11322c30c938522262b25da960bb4cca30ac986438859592965148995308f2265e9b618612744c968bb164ab1351561372de93a9225e2f56313553c5849150c42c898bb28626ab08d515628c6d87215eb891b0bb16e36c27e5791b0d22165d84f92736c55d2d0bd4bc5ba260faaf82ed1311a2845b9461272ed332a410b30ca30a350c9a94f28a4dc30d3f2d626c4b8af17925e4b44f8a92862dc39d631594cd13085ae251c869451134943b93326e4584b4ab1cea584197e056a7e899b60fa36d1b0b19862c6898db49c89)))))))
(br 133
(br 112
(k 1 0 0x0)
(br 137
(k 8 27 0x12d0868ce2dcb8a825f4a28a09616042dd77246142a3851d4121c2c234448a5aa58504af9764bd730448bb50428cb70f25e8518ab16636c2f4bb2e22344292e00aebcaae154288a32be5d4a9122a092b2866742f58f3024b4285592de1e44ca4a2ae748a38618511662dc2dca90bb1d44b8ab13f3a55715f28c43a4228e0d5564afaae18c5c85ca5a0e65e9811a2265330c4a5a494c78b93020ab58d4317e14695833a660f25d828cbd51c9789fab23a531092869504e7)
(br 144
(k 8 26 0x18d0a297617614e5188d0ea222caa920e42ec538f2136176538afaee348274565112ec5705dd4b282a48a32221e45252322c22d871110d25b868814223a92af855b4e31eca86a8f216cc897730e27e91892a8a5c4be94b51c51c53d3f4c4292234872ae1d4b88ab39e6d44446321422c56422cc58438ab28c5bac6888438a716ebc87508b57c4fd991112145657122451c51ca48bb2566a4a79412e2aba6612b524e90a7065549665470a58aeab8891d22357330c54897)
(br 97
(k 8 26 0x24a15951d2d34e4bc2c850a6a29255d3f07f4349984395960c27c9792521a53c5d96e146b893712b06da5a2dc539465cc918a4a96296a78568a14949b89fa5e688b18a49461fcb093725e0f248aee14952c979575b44fc544a089197151cb9ac65642ecac9414b410e51a4a2dc22c5bcad13e65c5d8b728ea58bcaae1765c537058d750a3564358591064fca5a8e1625396d0ae4dcab4442de4344e8a115629c968a3a96b19252a22ec8504b48f14b1f5492fa4344884791211e99897a6e5e811ea4ab220c3f9831b62c4328539a21472e4565414444b453d1152c2e58710a2f42ec688d211151c5395f25e4947912f0ab53d370a710e4d857d2b0b1296a389b26e458a19492b29985d8999164bc5196e172b0a620b92be55c9b9255046d8b13121643c95917a24aa492b5142969a95f146292988a48b92844fd2b0b74cce9)
(br 116
(k 5 18 0x14b1a5492622d4558a323657ca79724cc488852fa4bc958bf)
(br 162
(k 5 14 0x979761e451cb317a39c42892a92292b892b15a22454959)
(br 152
(k 8 34 0x4184d90d26a54ca31565043a91758c26c1fc9b8bf12e22ca08a327d332861368d97b27e1b615659ccb8d114b58ca792526a5444789b09736c9b9b92646a9430791364f9c90a36a48b92f162166ac93324416239c910ea2fc5903caa628c6d8b109b274869611565d82ec4fa96136969772b653c2ed3713a4346a97b22e50c9fa92085292292969362d428d112864bcc38490b22b26254b1592442453f2f6a384c84d9461365d8590d11322cc2f44ca9e124a392213634888af66c4296a4a663e84b8a31ce2dc5f87529226c3c825c9b08b2dc5f93f2f61cc558590eab194305092226c9f21c26c54cb0ab25ac5b92f10e2f4265890595f4739872869582ec958a317ea485f84689f1fc518b19b61465b85d9362be36d2b14b2cd110d14cc4ac5b8db3542cc9108106dac661d4317652cbc95126e54c599331365652d16d111594445631b65452f2c20ab2eca78a146cb9)
(k 7 23 0x2ae22c5b8bd10e2ac3e90d2e24945054726e2c64b8831611729f85d93645c0b12ec5189f97e2f5111b65c44d8972ba494b099d4ac28c9f94b1765dc4389b1aa4bc9b943222968958a7972488a08179424b5350bb46c2b25c97f15f58c4889b24a5c533))))))))
(br 136
(k 8 33 0x2967391b4e4b19552ba2364c8738f22c42ea55c479674dcb7a922ba5252111f27eac87388b15ea3861a9e504968485492f248c34879282938589530ea344508730c31623596714620c3c9474c42ac58a2e0974aca58c327c554989412a253c58d7d11e49c4b9472b24dc95a5e13946c708692b25245887910e5b85249b8d125a4c49d12e1fc2e8bd1422b442870a722363c856a4e2bc468910b12368b8a310223c979792ec1ce2923e86728e4bc439212824b4558d526e9191b2cc5f89b2522e46d943)
(br 134
(br 87
(br 139
(k 7 23 0x46c2ec4c4db4ccaa97710653c57d532fa26628ab1a961b6c197309cac2a186d90e5d4156a184ca665f81f44287f36c308873062e4b99552a620c5497529653cb304d8bf4c5290b127c6b42ae2d8bf0f621c5b8ab4a429d1b16a7488da4e29e918e1)
(br 145
(k 7 27 0xa353c2de1a461890ae6594a48b519b4cc47ac2a3890a7e5444cc7d14f554bb8a088f12519c3c8992a24d49bac624ac08591615d452caaa8613e5c8548872e22824487928652545052547484bc9653022f499a4e2aa8d8a0925132488e1)
(br 148
(k 7 26 0xaa9512c24d430d732be50449ca9a9610e52c2e620d612ba56c558b08692e6a5a8e28e5547d1332e44cd4107d2865d8b6aa22f4575810a58f653c618db1362acc38371762c2909532a25b8970d50b99335842e5410faa39510bb2cea98bf09f1765b54329eab8ab94749d132ee2ae49caf9770b315630c5858f292a385dace2265188716f50ca78bf09b09924e339b698861a6e4fc9c8e1)
(k 8 29 0xbb91f3a44dc5893915227c6aa8205d9b6a097d2e2ab89c8e959cba88dada2fc53cb39852fa5d4b6874a665549ba9623ea186d94130c46d5d1372c6b282aca917e36c4888d94f1552513951c504999752962fd3f0bbabe0c65053358453d5102aa4a16316f5cd355845d95d2a255415656ca58b32f246c2f5532a2a29a132a5b4a90f22ae5c9432668985585d8e923e5f53f0f252cb894f24a244bc80fd4136c9b8a1a724ccb6a42264312ab953236136a08899226a457cbf1064dc998c329e4e53115314747d490548caa9254c998b917aa38992ca52c9b955236938e1))))
(br 112
(k 1 0 0x0)
(br 137
(k 8 26 0x54976a08a09122642626d88b0ce5acaf8468bb51c2345d8fa24e51cab09f16e6a85c89b5dc27c694a44a4e906d95f132aa9612623a52f052d2926c558949760bb504731293a41f52f08b17603f4cc9f5842ac448e960425e9494731213eaf9630b29882cc9f2648515f10a2c4558a32443a41664cc2dc9f55c4188b0ee15753cbb4a427d730bb07d2dc5c9452a427c890b713e3181f5291d24bc3f8631161642d8911065cc512460aba524949a8a30e25d889141514b09310b223c4f95f1662444189b2ac2dc992843a4870599321332dc5185b9064bd2909b21cb99231565145142a63e97626c949a92c648c208692a2548938559766d8558b22444497a2964fcc79331462e6939211d21291d2615732de27cc492112949c3f93151c49c6716e618224618b950474851a5e48c9a8db1322cd1f)
(k 8 31 0x14702fe51c7736d57142948872869388314e2acb19231d25c42ed390c0a665b9612ca5041dc939170db2cca89232e258490a8a14245c3c9391325c4b09210d2488bd0bd04f8ee25c3288335254cb189ca5e29655c4889f14b52445d391335c49b09116c2e4bb2826d8a114b21c26cb08912aca7899a869889c88b922594bc8a9172176ab9732aa48c2e450a823a51b090a662526d9232ca504748909294bc4390a1732821f45b89916620c298652e26147492136d1f15126617a94939099a82624928bd594c089189f933282a3877286514b7939176a489796e2469b8a38b70ee54c6d890a663a51f1430b1a8655492a922f5271393025253130c1f44589727e5cc55c55d274cc51874a462144186d9362ccbf))))
(br 148
(k 8 38 0x2acaf23625ca98a3a962ae9884f9362b45f8aba566846d99b145554979433326149a849ca38b8aae61caf1c211a9a8d50af2dc6d92f04491a2ec318b311e27c9a98113a2843a92b15a49cab17e15d8f0c794b0fe579471862dc7092b2ee4bca797b1764192328214b2ae0af49cc313a234289d22ae3e86194224ec79ad1aa12e49d532462ae6d99b157634aa9770abae2614a29a510e13c4e89b2422ec568831b63544589f51cbd861a562ba9788f2822fd730ac8e12c22ac5f92352c5791b1aa36c4394325e2dcb3842aae504c69714b42aa9692128e23c438bf2051327e57c998d1152264a48bd)
(br 112
(k 1 0 0x0)
(br 145
(k 7 30 0x449ce1869c9412662f42bc8991e2646a9370ee54c22c6194e27c2bcbf0688b0a924e8739025f4a985548150439cbf08b23c579471aa51822d394ac30ca29352ba57ca194f10250444d2111e2bc6a84e54b54c4e5490e71dcbb91726e2fcad8e60a95551b136234938db1612ac5c951)
(br 153
(k 6 28 0xb34bc518890f24ac8995d28e4c4689712422a4a493713145c2ec9c93722e5c4a99311a24e91b14920425e59932354468db16e26c5c935)
(br 139
(k 1 1 0x159)
(br 155
(k 1 0 0x0)
(br 164
(k 1 1 0x153)
(br 76
(k 2 3 0x52c9c8d1)
(br 156
(k 2 2 0x46cbd)
(br 137
(br 94
(k 2 2 0xa0889)
(br 67
(k 6 34 0x27e559510ee574a788113e274e924e26cb58bf5cc3988f0a8ae6204b925a24eac874a565ec6a8b9a362a4a19252625543a52f29657c68941)
(k 8 33 0xb3025d3528428e9a95e2cc4d58f13546c49d4310a2042ae65c4295e6a43393525698808d2bc5187b2ba584488ee2a434867176a388124e11a4b8b304d4ab2343d9b62742bcb714527c39a422ae2bec79732361a555045136544418310421644487d07d4d4dc8390a22a4409752aa968b9849d212de9a87317246ca992d47ce916723e4844d53f1352dc4d54325a55c55ca192d156225270b22a492955262bc8093a8a1fcadae65f4c094729e4fcab98d2a2578b71574c48f84fabe28e9589a9425546c4c59614b4e924a485590a5a424949697f2e2554cc9615040bb27c51498aa651c6187d3a4288bf09f1862fcb78c616a5b8a89720833a4750db46c0fa8d91a0e65488916223c6a9591e4282449510f24b4a9869332584d10ab8509274b4284c328a4c44291f3a44b46311e2fc5b8d11465052f)))
(k 2 2 0x61931))))))))))))))))
(br 90
(br 112
(k 1 0 0x0)
(br 116
(br 107
(k 7 22 0x1611332844e94727e10b13a50a262c421a6d8b12bc8c87f13327e8f85651f4e42851705b91f1061a43fa7e88843a464bc21c970ab46c2368993f162604b895129e4cc86889a3e58446d3915146442d4911b45c4e49a86d13a4cc3c95e226216aca5612128523354514244bd933242254a598662c6a841a8e2c44e92f23626d2709129649c4d91929253c9591f28e6542091713a6049789726646d2d)
(br 106
(k 7 29 0x2664fc5195f2969a87523227c284b310a2ac41d170af4e48d885a5e14295923099a0e42c930c34b44d48c92f1169388394e2a24b4db1072165f8514af2c43888592f26a48cb38a722e25c499274842e450a3e15e4b459d690c3142938b3a7e5dc54d5709951c565811270612ae49caf1465f45f43913f42c919693429084984996128a0bc248ab27e9aa0e1228d82acaf2420c6509790d62244d8909862889aa3223e3885089b2c513)
(k 8 26 0x224429452421c49f92d16e42c51423ca104fa0e242559470aca163f8ad8ce514910a12dc4e4509452c25256d10710458893a3e14b2324843388b1cc690c3a66484ac91925e22c2dd1f4342969985d14227c1d92d11e47cad84488b41cbb9570732ac2b91114b49caf03a8ab9071b4a10b21463086515a1e4558958aaa4e23d1102494241c6917e5c9861722c49d2360e62cc244b917e49cb89490c24448f8b116e26c4ccaf36c2daa79320b49274d43998b2f623c41d630d62a25597d1134ac47cbea222722ac9aa42222aa855441a7e858b2a3211e22c93a5a4bcc30af2dc4e89723636c87)))
(br 131
(k 8 26 0xb0893a8255cb28ab26e57cb69530d542ca786d88f1462fcb92e2266a38939622825785c95d15654c2e55126e1a44294f24e2bc5e986216a482bd4717636c8d8ad17e30cb8a6a1861aa5c92743424420541091584c093515a5c4618af5e42442f4a92163545f84c8e65c4618b20618618b1a7e23a519260a23b90d0e26d861a6653cb915e2644b52b2e22f430cb14e4aa8a115508b1362fc9b9570cf0672c4a092f49c2e4bb2e26189713218626c4899128e55cb192f42c244bd0730fe6a85eaa623a5582e5270409725d8a19621fc1ac832a61cc4d81ac911362c4c30125652e43f95310a1c4438831361ccaa86a1aa448a305d86750c6187f13a2545188ea1654c958830e65544707325c2445c9326d89385d84310625cb193913628cdb52c25a55c4d9b651c8b8972a64bc419772c62842452717ab385f95e09799e2ac4488b12aa18d512e2f4b38992724785590b53d11)
(br 156
(k 7 26 0x21a6b93111b23252c9110a2325b88f9662b419e3551b1164fca58af10a594b88ab15a54d37132474a386aa2e5645f9210af16d2c48d8a4a8a24421a97a62131435530c32ec47d4309b45c8e8851522b49f9b63025842e4a92621d42e51711b5c42c5210b930c2c49923a565332462a68892b)
(br 133
(br 76
(k 6 37 0x23a2a24c4ac8970b24d4a789b2e4339a10b9604b19131aa4bc8697e5c4444b111e2624f9332d61365984c52f0bf24d19098a323484797a1367388e91326623c4e96e1aa39888a36232ab859922284548ab)
(br 136
(k 8 27 0xa385ca3a4ac4186712e46c3994f0932ec4f8e711d2dc4c48e9420bb36c390459b62843388310a23ca795d12a2dc408b112408c5d83996648828d1d2242457103390e0ad13a4388f05090e524d54fc5d85da6e10e2b4aa8a32922629ba9610e588b72ae618408bb122254908a72ce39c5989713646c388b72ac2a225ccc88f10626ca795d162286b4895282224204bb16e8d94719555c4c57105c976af896956176a49210bb564d7024cb91469f897043abea5843892172c183a89304b21c428711121ac5989d0ce20c564ad3543549b2e25f84489891e2dc5f92b12e2ac4d8a329254cbd)
(k 8 30 0x23c2dc142a498f2e655cb31462142e46b92b2043c85b95210e4c43b8791525cc5ba26594d525a39c4f85c95610e28ca19731ce1fc5596216235c4b852d311ae55d6b0b94fc398ad36c242286589ae5d855c5acab8ad0ca459aa2ecbf8a30921423b98910a2dc1aa10e518459365086a9261dcb893716e5fcc48f22ac5886aaca4b4c30ad0973545b890a2e186338851525444396527e28c968b99629782a4a192f12f30d211724b54105195a4bc214b70d21fc4b8a71522ac588712241465c8e729e8d8ac8870959131aea89593121a4a09951565c9710d510e2ac6196212f1765496e2828d896a62215190a1946464289a13065ccc094122e124548b12fc26235ca4962262284712f436c35cd506aa662240ee24c558750ca5fc449aa459653121fc2492d2326186d92e1b6428989621aa8d88d8b12f491)))
(br 84
(k 6 21 0x2462ae9091f35497a1a242998a09622325d88d97a54c2e4bf05fa26464a49532dc6d92b14950c2dd1d22e1744c8ad)
(br 137
(k 7 34 0x51c578bb17a6a4b08b70b09429082dc992aa4b4a58916244c5430349570692c44c4713026c4478bd28a25d0d13f4bc5d8b4aa61aac486a8f21244c93326a4b4aa92b23aac85c8bb5e425e2fcb18652422f42f49b29e5cd0d0995849695525650c9191d28c434890ba21a428989435441ae5c96146c56919)
(k 8 29 0x584b11761c48b88511e2844bcab93f2a22445e8af28645c1b62ae3b93f3545b92f1262f5310a358447824c5ea5e5d8909610e25088543430c2dc6196251497a5606ba329892d2a233c3a9452f225e5c8869221728b8892565542e88523a1ae88a3614256849c2364d8b913e988b729e868a119e5545691d2564449902bd3111951ca294910a8694317a4846195523a2b49591116e2ecab09791b2e49088ca3e544a491d15a444b30a3256244a392f25a5146191b11205e9492e25743888b464499452c46188d95e8684fa862c250c4492f15a4445e91b2a2508b948c1311222545f8db55cbc8af112262b08bd2d260455d5928a8685d2222dc15e5b8d22142c499a421aaa488d9421861242e8852922f4b895523a58434857a22515230912b446d4308949d41))))))))
(br 104
(br 156
(k 7 22 0x794749489f894a860b936d1d30c3e896a9e17c50c9f9451cc36c3ea361721b649ace1b615646d4307251c3b8bd24446caf11b0af53cc395713e51cbd89145c59c67867b2215e8ba662c65eca891125a4fc9b95f13a4a52f19d17250d2b05c84b24cbf09995ea5a0e4844d931)
(br 131
(br 137
(k 8 33 0x12b24e52c9694328a5f45a5470b930c2847520a4bc0910fa46d2d28e36c5b8b11264cc978691a9494568348a2414a90ca2046197d03e92618d1c43ea5a5c892a8a15a27c4a8b12fa674928a10921aca2b02a085c8b11024e81451b03e869505452142820da3e926c485c95e25a12a5a4bc8a389512eab8fa1d44089693a2ae10a678b6286b089987d24c4bc674ad9432ae57ca39610ea2045b90a5088e8850854b4c304e9261a43b9732e42ae54b120ba214af0a0aae2bd2509d15e56a520b4a826a45185f0a359c2497924a1749110a2c44a89d0a25c4358a159412e8d97a2ae10a9487331627e6d84999e2dc618948d60fabc96512219e2dd1b162157214491356242dcbd12d13f4d4a89472525585582ad8b59d2515a2bd19)
(br 97
(k 8 23 0x1b44a842a522b44d4791722aa88a0a2444e94729e0d2514b695b3125e43c98f2ca2449b9631721635ed112569783c894a0aa882852f28a8e83685c9111021dc4194f2e2494998f25441b4ab12a274b10a7b1624e47a320ab50c50cb929e27e9984d55f11c27455b36172474558b6252544b089d1622e492947282a28559430ce58d2705b464a3057d750ea60c5bac60c65897115608f2e51d08f25422c4a8ab11e5b4bba6e17282a162c655c5452d26a4945252b1292dc24d1d09f2d22e44e9294444a416ca71469388e92929249c7718b464db)
(k 8 24 0x4d46792d1334a482836c3b94313e52541085414508a097a1b69485ea662c52714f51c296a395e1454ccb196d2dc4ccb297724a4b4488db45c2662c296972978498a30b11dd0b00dc93a861cc2f9752e52b0cca4e524b691725e5f4b095524a4a4958831265a51109125a08f2acb696726a1944f8692a25143b83694626a3a8b39222221c4932e46743b93728a1a4588830495241749325e5481dcb91064bc2a4932b42a43a96506a5542e86b17e2c440855292445610968fa4a80e68d94f17e4bcb584fa863e92b15a24d2904a45d16e2043686925e5147d26e6c4588ad2c21e4a490b222508939292bd1d)))
(br 130
(k 8 29 0x22625628c1875e55715e898bd4a450c7912719415e2e95615ab5850ac21862c895a3212155d4903aa523485492224e4a453902252478a2949057a86604a38910f25a4b194963c4088f24254d33054a865048c9312c29b89b09896e54d0b13315a49d170248a8a262045a4912c2a1aea13158c23ca1a4e252898b095a15a4a57b051a5223d4511331e30c8c96e17a188548a8a32b2898a6e9789f85686911e1d5430f2154b9051a4e0a32e53111e0ad49d372c20ad4ad2f0db5041d442a52286b48a192b4845245587b11e5e4b48a1a5e60449cdb1b417295a2e16930c8b95e888e1)
(k 8 33 0x3d88b236156518989262824896322e4b4b913f25a60ca191b2ce4cc4896523c338a48ba214444ad0aa94915a3c8d205b26628c3d85915650d31069244ab851a92b485253125ea88889490e60e4b096515626e34a4a0f2254b704fa6245cab88112a2b423cb124a2845b8bd10a2492105ea36164478b72e652492a320fa116a185cafa4dc0f25ea222c63a89b8ad5c42744a93725a244ab15f0754c4b89690932b41e4bd07e2ac8f12d0695245189d1562fa3ca4a25e58d19065302222b896e6184f9521620b12624cd5f0f63c9710b12a418cdb11b45c36cb70a71d4524888a9154236968a1244444618912ca4d45696115f504a886316e45c1f4ab254444bf05495690a3a26219c50cb7242164348bd0ea0ab2dc3395f0b2205190a34bc2dc3a8472622f56115a2865ca263850b15e49ca2929))))
(br 112
(k 1 0 0x0)
(br 116
(br 109
(k 7 22 0xb9a5e5249a9052425549887710a4b4a98af02387d41c4d488a6225cb3885111162a48a48ca4b52712f2c254883a8e06d5851b23249416297897a0e868988a298520e2a298aae262b1894a862a25158123212e9381fcab9454c4a188515a4a4af0b2a5e8e894a42067594a909093a9288d8a2aae1c4b19215cc604ab9654fc26250d530fe46c9491d4b424e4b44b9229aa26153414b28b112724533)
(br 103
(k 8 27 0x25e1369393a262888205292b44cd61131514414a927e2861229794547453ca58ad2aa8d90d03b92d2a6a7897ac25c4c095509150c3290d1021612846916623c5954502845b0bea78772ca6045b86f12e2544993625249d4712724a4bca78a328a474b8a7e2e61f48392d1029a8244a11075942cd352b413a96893902252838e62be515312428984289b2ee15cab905116254af8770470ad1022d95f41c2a8509224fc52553093942414989214cc2454504512d16cc7856ad2434b28950fe2449882f2425151330c22293893a964344d51312e4fc44c7710d46c55d6928a20e498aba624e42e65091b0ce25c8693f2861a4a89314bc28483a660772442884521a44450aca0512843e9522c214251d0728a26c5a44d90220e4cc7511112441d7912625c49ca92724c43293f166a484a51129254c8e92f2c246c898972b4b9)
(br 141
(k 1 0 0x0)
(br 86
(k 6 28 0x5784d88b23a5457928e694c796315323cc583c9722ac50d452c2226909191474cc4850b1431722542aa6a56427e44d572864445782d8ab41c9130c42c889620c35444b9212c69789d15217244493)
(br 136
(k 7 26 0x2845c82d8da1d41f48505b69426d2d153244478a192925a1d4192621722a2a98a31361fc4b95f0f255c2f129254598711872e6b18b712625255894ac20f222d0b10725a4c51d050a4e142a78b11224b4989633761c45989716e42d3f13a48449d25)
(br 150
(k 5 19 0x810855e4a39691a554cac9330e62c2c78ab28454c910c358c5b8b30e224c9889d)
(k 8 28 0x690538ee3689f0820bca59630f622c099ac222847a162b28689aa5220eb18da1270bc4791d25e58c23c755cc1ec478a48ea0e4791730d255c3da9e0b91dc9f8790d227c5b28414222c6d26211e3c9361fc1e441c3e9421fc2d8208ea14c8c89b1221dc811731022e68692705e2e812aca12219c3f8810b21242e83d2c623c349622ac11323ca1047244af9790b61fc53931156578a48912c61ec558489623289381cd3503e8f22bca5a5220e478b0abe0ba559422049892a2924cc409812961ec5592f05792723c4d95728652c244b91562049292f2c452ca71540ee4fc20a265249992525e49c4a50d4841332c4af12f20e2164bca997b29e4349486f2ca998a314e2a64f9610a3204b90af52c24c518e651c15e41d5714619ca39532f629c4b9362929f82a9565f81131f490a5212114e3e9074345b48111e57ca10b2244284949564744a8552721c4349451264c48509b07f2bca9)))))))
(br 92
(br 131
(br 87
(k 1 0 0x0)
(br 136
(k 7 22 0xc28679292924e430c9d50c50d631222869b86155958428c4712f23c5459d0a8a8658c3a95f22e52d5b05452919125ec599911a4e559159584a08aca5a6749b85592d20a68c9487319d56c22cc335260c5248d137244a8882afe31695a4e0455649491e6d84ad591594bca4a1608e4b4958c1a4e2c4a58a32161c43f9421b62ac408b107d1e4858a315a08136c750ab4e435a6788a57c5f836d3752433d994745d4679832964bd4f)
(k 8 26 0x13f0bf5449323613a968c484eaf646c9f96d24e474b49451022b41287f36c1a48687a152a482785688133a6d8409464145507128e1dc348da29e2b44e86d30c2b4790b11452c645cb29470da1c49b886a3624456c7736c4b8948b64cc4cd2f14952c50d2b0db2665f84754328e4fc9b96113a4bc3892b22e4a4cc8590db2a4c094b0d296859cb0a665445952b0da1f4ad86da5a2868694b56430c9695b29646d4f4e42865893312246c869512822486d91309f58c9b9332ae25a6796d29e1245693911a504588268a08d26182f88f10236c9b94f02a8e22047d0712a23c89695215a4893924c4b4114c30e24dc9c8db1dc30c67a1a2262c430c7749c15689a368c826e61ac20f49581a8ea4148b87d0f246ca1)))
(br 148
(k 6 26 0x1e4988d713e20450a56585050da2224594128a5a42b58111e25e99856a26262938af0b9a5e389392a24b48b91b)
(br 84
(k 4 10 0x4990d15e15f42c9392d504559492862728d8a1)
(br 54
(k 6 24 0x28436c08f57c9f9b63324e8a312e26ca7a2244c57cb111b28436d1929225a444c311126246cab42c1424bd3145c1dc6712d2fc1eccf11b4e44e4af)
(br 130
(k 7 23 0x2628892f09b18655c5ec4456527e26c56b6e1943f828d1158c9b8a387926228cb29ae0f64889895d1311ed2f28a4d44445d4a9a925945249d2be4bc6b5572c21469a84992216222a729586d8d6a56146c29992b21649b88f15e4bc5696928a4d527091262998665112c252541051a565242495d2825644bc7724e8c898a161614c513)
(k 8 30 0x8ea6e564b195b28a4d4a393f2666d91911109123c21a444db3065047513133c4c5530db56c245334bc4c41dd1152c444c2949266a188da722ac444a394327211e2ac9c8552326b89b0ca5883b90d27232e26ca491e8b86d8812621548b8ab292b08998a49b63388d8db1ac4641d4932222845594928c36d270519b62aeaf9191569581fd2b23a4fca093325e4d4564a328a244244ab22e5681ae8c89715626c8f23612656a2604b519584a8851a2285885a86232558cf24e19c3d93930c236989472662844f8ab18633c329191570a11b64ccbaa1a4452f10d44c444959730ce23c6786550c5653915a24827e3f83b94629c4f8889562744da160ab4c4978cf52c53d1d2c645c6d9452d24cc939132ae1468c86715e4e4bf))))))
(br 88
(br 136
(k 7 21 0x36c9294941c8e921262161161525250c34bc4853f17d2c230d310ab4750b10b2f424e1fc5ea0e0634fd0b10b23c52cab1669b82f4a1a1647493aa620e8282acc310228c5851d0f254c9b8a48ab2be3e8bd26226e8283c936292938bf036a92154568b7149624be8a335c49c914ac4ac9393116654ca190545c4145dc989912825649092f28e23c6d9865b48e94f4e418f42caead21a51b)
(br 95
(k 1 1 0x107)
(br 84
(k 5 20 0x51d0725e4849b9332ea274958b32a635d1905ea260ce6ba161ae2e86b91b43423d171194e48291d)
(k 8 30 0x5b8829314accc9590525211a41ae2dc8e93f2625c499935524a0a8a29ebe84795654c9b83e86224abd84948f164cc8484a78d21e4b8892956164cc97d32254d5913e8582ae92abe414558592ca2bd130898f245c24a1a0a7abe4157322e9784d94907a50c829612264ac5586d2f41e42f54f13a2ac249132ca8d82f51b1314ac5682f45ba5653cac93528e2bcc323a9c90701aeb086955ca488f1ce4c44f8db0552f42f43d04786335d371491e444d5342c938122899264dca592b26630c3387d0aa1e406ca324e4c44fa0a25e368af039c4995a8587b11e8d82acbd2164bc99937125584a48af19d07d0f2254578912ca4787b15a6185693a83835d2b0ee2bc30d074e4236488bd0fa0f22bca4a721ae4e9590af41c938711071b50d05690b0faab96521a39c579250a341ca9873a360f26d8692dd19))))
(br 84
(br 142
(k 6 22 0x12d17e25a8d81cca32d256c07d1336d072d6226505611131a44b46d96e22656827d0749c1f52f11b26c2fcaf2424cc858910b4a166b939)
(br 133
(k 7 26 0x2a2a0aa65f49593f15611e5b889a9e5644d92113a4dc5990d4648d9432922365c452d2d1194cc2b55f12123caa84891b156a0855a86121585490ab4349b9ae2668b8b99132e22ac348911362345193f51458507089a325f905)
(k 8 33 0x36c7146cb08b32665ad2929e204a09130509674cc33d45106544559571191424b52716e56c44d770ada8227cac86720a55d5f1414fc4cc6d9ce4dcb596311352c1f52b067a5226cb1a8e24ea48af41c49c4cc4cc939512f656d572c222649cdb25653c5993f296948ad15e54cbf0ca9594a4b694543426d21094a6624217e28c5e8ad27e4cca7aae284674cf1514b49296544c66d1b2924ad4312d0284a0a5a2fc868a090d5cd131734144b5512964fd291514ac4fcdb0cf4848d9654bc05ea828d88f25a4dc558af099a2649d471668c89ba0a5f4415532565145a54321a4889591b2824343487d13658c6789125e4148ca72094a8205e94124d332b251448a5e594a4a1a24242937058d412528c8a346cb88db11b2b4af9432566b85e8db1225245b9392a633c979251ae43517)))
(br 140
(k 1 0 0x0)
(br 95
(k 1 0 0x0)
(br 134
(k 4 9 0x4952730c8592f13655c48879)
(br 148
(k 7 37 0x24218d50c1eca38b714615aa196129202d86750c5b88f2f26645593f18d5ad5928e28c738caae65c4aea0e4b40f2939575a41f4851275b5110cda0e51c9583129653d5b082a429b8bdaa66185649386f12e57c9695526e55ca994b444b6a5e286a2830d052c253c3f95d17a2bcb493724e9886747389d25e554ae951302514a598726a1fc4446d0931c41896111a644a7a5623c939ae1ae8b89392f4cc186a5a4a46c8e913)
(br 156
(k 5 14 0x1574142ad310ad4dc3896d29e95896a0e2bc8e86ba3613a8b921)
(br 180
(k 7 31 0x5849b818617a30cb989b2ba979411164b49096123a28cb194285814650c4ea163ca360d26d8a18db33c244b8927565111254cc1862f42849d2e228d0b26649ca08cf20442c20e48a228b8479561b62aca794726a4cc30d432b462c62d21266a482f50b22e49c97943292a9850c97986504a3a0a2be89945)
(k 8 25 0x8535cb08710d250430c8f0a24bcbc8acb32af9710c31d408f564c35f418c9f0692dc2dd1708d0b255a164dc678584b70ac9450d742d432b626cad25e5f49b91712b49c5793341442c2569890b13113aa9856a2e4b49287115e474a792f56430d071022169b8859ae092b0803ea5645ca589b15e1e44ea0aa4897a16216488b34dc5184847391725e3c87502a1b41ec450a342c288711262355904921647895842c6188f12b41c8b8b249d591492744ac8523a0e63e92d095a0a9b8af2ac26c4acc325ea98a09071594156108299e4dc4ac41c9d2c24b49b88130c49d791594bc4149ba2e0c6858d2508939310e2262a983997a6142163caf213e83898b52584db0db19e49c9689d46d11))))))))))))))))
(br 141
(br 99
(br 133
(br 107
(br 136
(k 7 31 0x2f5190d659c4587510e48c4d80b54bc9d9434f4aaace60ca691f2a655cb68a70f6544278bd0412a22ba9691f2ae50c3b95318a428598ad60416a5992e05992e5a8ba2464a932354468458973022ec8112d12d264ab07948415d4f4a197723e4dc50c872442448b0f225448d2f2244bc4388f15a1e44696324650cb9)
(k 8 30 0x30247c9790d14e04395210d1bc4a8870c225c238752142948105a897316549225989693b4cc4f52311f18d210a193327621c34a424485693b23c18c8d0a91e423c214ad11a274a893712229cbb916264214152504ab2424d4a698b0ae1528f9662b44c88f06b1343c8870872ba544630a510e5053706310e52cc1973282224e187911e1ac64a5e06f2ce9d95d2e64dc264634cc5442e8875b44bc5993d48c18c5b4644bc918a99563b821ca095729a5a45a84c8c654d192762c64cc6b2da296a29351414344a8792865e82544ea4250c3c84b2d254c3b88911e21c4688ea82242538488990ac2544c88728a2344e95513c4b4a518a2f42448f88b13a2649b8890862ce9182e89d50c4a8872ac474971ec23e9e94513a4744c9232424cc4b44c8d50a6a584aa6e23c6283697a21c3252f0f225e528918b32d44f5430ee9885982da322329794121a1ac4691d11e1dc5e8a92e417a8c852a421ecbb))
(br 142
(k 8 23 0x10a4b43b8610b22345b8c515a29451a8227a055af6a89431266889b0d148c41c8926e434b284aad2548690912463c87393b0c94b53109eaa226c3086915a31468a220e71314b4a3326324b497222225c2ea4c8791749a8baa821844c48525a634b496a15544427a88aa26045592d1122cea183151128c4b55b099254a090e51450c56877246344d493326a30aa09992d2122176558630ea48d3d14321a27a2a24d8539122b4a087d4ec5fd2d2466496d09713648c3486332657c86ab61430362dc50ca316626c28642a1a354a932621a5d89724618c3a94a13b50c871430774353f0a1912122b090d2d28889e8d14c521)
(br 144
(k 8 33 0xbb06a4c948c5a9752c25a4a198d12e2eccd89eae2488ab2fe4948c88926a5049794d13118211e4cc1a4b30559364985b10a2dcc90af8c126d790c150c224a51c69d833a4d899ace3044cc5d0c95a4bc85918a15f324b30c95dc5a8e308d1d4bfa762769e9232b650d731711929f82acc91a238c5194313b24c2daae14a3b82d426c324934349e93f29666cb881ecbb1925985d83650c294891c69d9232a4166649632ea3145b96d21a2d4a28c11122a51f0294892446093d44411227649ac63043487721c16a164929a708e38d3b22248cad91f286224ad)
(br 152
(k 8 23 0x8c89904d83c972b397b2f24646896516a1ac9b91f10e96896a8a132339690a50a73444d51927a4bc4a85ea22314264b503d6242d42b16516a5d8b29720b958c9a925544574d514b12d2646a91f25e44428d5d12aaa8868d104d93225a354c5ae2ae8b924a1a2a8ad213225a5293518a5541464d45a9321ec7188d1365c8889764946a92e1c6574b0a8a4882f51124a2345d8929321d4628d504f28a21ca51191766889d0f2428538b2a5a3444784d848966644a889f9564a84a97a26426c4e8e31e4274b7048aca2ac5b92528a2a24d9761230f22dc4c89d13635492ace234a28fa2e44ec38d514bc4bc5846a8b73124fc97a7abd85749d434c90628538f21f44292216a3486496612d3241d8348fa1e48897f16a4dc9b02224c946488ea16643896972222978438b3164c1)
(br 104
(k 6 23 0xd516e4f45589a8ab324c98238d50ba8ca765ecae85394a22424541049a7638c3190a1554ed2504d8994b4a685d24a12652853296548671251d48885594612a5682149122260923)
(br 96
(k 5 18 0x10727a4d8d64bc52d253160d65496b27e122c08a310e5b462875057d792d226462a7688935)
(br 58
(k 6 19 0x27a2e29684894112e2e55512a1853b29a2ba8685c97628262cbb895172648ad26a2829296d05b45c8d54453b10a5d4b389513a64452d0d10e4cc9193524aa88a3)
(k 8 32 0x9989323e2d4218632aa50c92935296222464a693521a4942d459858c9b11a54c4589918c2c6558ad2954b1761761764444b94a50c9502a6a5a5a1e49a89d1671c62542e92512639d192aa23c9b286434c94ec0558994446a8932c6a89232664d4915b4137064aca534a095111a2645b88f4645d8d51712f53b08f2241acb50f25b4245111512b44ed552464d888aba15a4384dc5d85da3226d3b15a494359232949aa7a0872a250caf97f116694a68a917613d2a2488bb464c689d26a4353b02a28c9229dad225aa08c907b04c96a4b4648c62dc718a90a650c91a965c80f2214e3176a593d14aa28969451332ecbf941132554a30888b29222ccbd93f10e0f626c5994a1264488895a30aaa8b184d95a4b49f9320f6ae8ae9c65153b2b62aa274a694547c1414b4489672f6574719c31aa5143c93f23e5553b3245342c25d43b93627444879312534b188510e5a45ca8a86864a6a28d2f))))))))
(br 131
(br 81
(k 7 22 0x12712316e204869190b74ac568bb1325c82bcb713249cc10ad95e5589388c8e311e1ac9395e4d8559532462b448919294305831270ad464cf1531292bc53c53a4655c468ab92d49cc18938bb15a16c9c935252464cf3442ea9180932bd2359c5293f282514af8a91832ac3b97534457d290c7a46a9854cd155c48d650ab214344ab8a524e48c2685b1364a4cf0a94f51d)
(br 113
(k 4 9 0x2dc9d9732ca55c5c84ec6b2e655cb28b517253ccf)
(br 162
(k 5 22 0x1522bcb493328655c9692b14a2e44ec9697658cb2a7a272488c0a3a126b09751a24d4a890d)
(k 8 30 0xae9762e20d623cae9271064349b09e9725da32634aa92b091a7a2ed632c20932051d0a688e9229e85105ca7a3895f0994ed390ad0af0932ec5549b2722a23e89d922548812544b4869252c61f4ba8b514a24424423c95126574b194f4648ea821230de2644b88f16e33c4aa5a57c9995329a1549a8932c6152254568b70822ca185394744e90d12305dace674869612ba53c8311e57c678b70c64cc4996346414457a5211d23224c911a412a8e87d2aa4a42541c4a959c9a848a4a302276a8a3213d2455d0a9184214aa88f15e1228ea7209359c9d12743424649c951631ad4b09491d21a2a69389127a2f49515ea793606b0cf0a924c9511e2f43189d15a2ec27a9d96e4d8a595e278b909495126c9289ca4e47426c811e4c905b92330615d3b24e27226c5ac948d69e893a1a1bc5c9821392bc2ec4b88e8af2a44e94b26a4649509e1e4608850d21414b4a796324a4cc3b88524624c8e9222e4d1))))
(br 158
(k 5 24 0x4841265cad654c5b92f0355391727398255456870a3a4a49888519e48c6b94f2762cc8c8991224b511)
(br 134
(br 151
(br 96
(k 5 21 0x17a1e4b19790b641a7629c918a322214e989361dcab851931244428489662e48f859)
(br 113
(k 5 16 0x5cc1925489927253c5aac224428a48a625a4ad8ada4e2be8e85baae2aa8891f)
(br 93
(k 6 23 0x4e93913b0498ea4e8a330656ca59692ae2948c9352ca5c9610932d4a281e43b8a54ecc38832965945195208e9731ae909521f49889c8c64285c9211ae1d4939315341ec5497a054a724989d32426cb7)
(k 8 30 0x2722ba1555cc6793b0d668cc693f29618c3d8d54e48f96544452c49d7329a475911315141462d4b9504276a0a6613690890b0a5844ec5151d049a769c89929a5fc8f8592ca49caa8bd2a426617251a72164529210b91224fc529268c81ec889464ec244430a62d45e9ae0b5444445212aa63cb28bd28a9183545e9265cc4b89093a14c4c87123235c988b90d513a4892729617a9189d8b629cc9013b24ca926c53a4226429a9da32276324b498d0921d45ba8249c988a29555941265a89d922354628b72425951123e4182d49a972504b0818a5c9261265a94b0fe4d49114a0ae97530e6946aa9e8894b30a20cb49912c2aa82d54f474444d70a7a769995b15516a2dc8eaae5942e44e4a689d35d1f1192825488fa8a05ca725153b1324c45b9922ae23a26c6ba762fe4cc51945244539b50b6634ad86ba3e1d488931484b3))))
(br 144
(br 112
(k 1 0 0x0)
(br 136
(k 6 21 0x972ac4d83913a1242c95d5e49b9433325341ae5399723e18a49a72544136918f20d235c5284912648cb31766245b8cf)
(br 81
(k 4 10 0x5ac33d1d1361245b9312462bc9c919)
(br 140
(k 5 15 0x549aa2d45298317647c3561dcca86aafe14a378ba91e10a5d8b71411ec1f4c92a4144794ec67931)
(k 8 25 0xc095618ca68752bcb584d8bfac22cc3288e912179584b693329a575950c51aa3098d0ea9d81051d234cc971262054af24cd3b0634b34ecaf29a9c8ab88929eb4849820a3a5b82cc5497329653ccd8ab2669d81ed452ba9193109b0d2624b48892e62ac9509b3065b8634bf95b2aebb9821562dc9d9332861d5410bb95e2a4af88d2ae928352209334ecec82911a7048e9392d216413326c8e88727e48a626a84cc55b2a7054d3242dc24c64a3a52cb985f2ec0f68e89513b2cc918a79aa23c214b70d20ab474b4936534a501ed3b13a648a50a921c4487111e112428bb2d255cd709b0ab87926e4fc9c8b70f68e93312c4ec6729a07b1392dc9b14e648710ab2ec10a1d49b224cf15f2464dc9294b27e53cb999b2fe6344594d0a52ec31823a4988d15e2dc9b31a5fccc88b4cc474892622666b9711dc06491a224af35a9d8792f25a44e4a90a61dc354d72d633d1f)))))
(br 103
(k 3 6 0x9c9191923845c8b5)
(br 165
(k 8 35 0x47c141464889452d6418c29825846b111254ad82326b8c120c93843a22b99562944589900c9272584aa9851ac33b2e61cb393729e0bc6314a1a44c8a92ee255632e61fcad8bb26c26cb71720b74c423ea09310ea4444c9632a24e42ba3d89c9822a42823593923264b2e18515248956122538358a29926b84297629426cb74ec23221c608bb14e53d3b2e42322f29ca769a9662be2625b94629e614b0a86139222438830ea2ecc19432824fc9a862a622d42e9272d6324e313b2c60a921c468a50ea3245d8a32d22d49f9452d64d4e32863c8608b92221ec21c7f1412a4cd88c9ae0fe35c570c11664ecba992132444e3048aa2354b28c11ae2a49293528a32455aaa918e1)
(k 8 27 0x1272a5395d448d3126a35c5da324742722764e931286488930a32f42aca50a35a45b9910d214f2749944447448c7b2e42a448992152475451c2123244709820ae2a4b50152b09c650c428d723a4949b93f26a438aea6223249c988a1abe53446a7210ab484e96e1ab2dc91aa21c648c4744e4952ad1105b8bd28a354628d71164389c9922a44ed191e426c276498ab0d625c93985444cd933286624718d50a52a4b5049a722f48c97208326ca18aaa4660815e8e96e2543e871172594ab8a512223a938bd23e1842444c95623a4b88e8ab2142f5631522e28c83d8b935c5554528c3245e97638567)))))
(br 162
(k 1 0 0x0)
(br 107
(k 1 0 0x0)
(br 136
(br 112
(k 1 0 0x0)
(br 74
(k 4 12 0xbb2442c88f16a47c438ab2ca53498929)
(br 76
(k 5 14 0x21d51194b08ad0f24643a851aaa5342951d0a52aa28d311313145d45d)
(k 8 40 0xb95443683c8ad04394a25e5c850c870ce1444e85d10628c6786923e568b38a525a24c7b09d1d49138c25e33c4994a5d8574e31165a43088317613a3c96e3542b4d111a14b286b68610da214b28d127e504be95d2324acaa93124e53c2754d0d14a438c5c92b29e475752a629c5d854c9b2349193b19e4b46a81a4e30fe53c8e95517266c4b92d2a65d44d8af1262ec428a72464ec678d52453909d14623c978b71a247c6a92d2825346792314e4ec4ecad09b53c94a420a3484c50479431462ed550e2694c28612ea194614ba90a47c574890914e4a68c52f44dca584e943136174b091d244a894d2622145695610e2b48e91f12e2ec52d650de24c9c88ea42554468b718a5984ecb314e54c918cf11a2e42146886929a504b486107a2e4ad1564a46a8c517a1724490213621c5596a2e22ac65c28ca1a3e9c89ca6e4bc459550d22e4c1))))
(k 7 34 0x12621c8304290e23c3d8930e7484ad95d146488738bb14a1224c88f0f64d52f19e2625b890a462762c221c918892c634432a5e6044b93113b2cc5d84da425045384da6a1225c846a961725b9253241762452f246484b5464608752722b4aa92b2a62ac8e895))))))))
(br 96
(br 134
(br 93
(br 116
(k 5 16 0x28a4d45e87b2722c4a796526642c0fa4ba5e0fa55d3b0a129c378204db2e428537)
(br 112
(k 5 17 0x5045dcb727e54c9393326218c2b84529a2824852f1213245a46518a2e44c511)
(br 92
(k 7 22 0xa10c62821dcab004a5585d1dc9ba8259c53a761e4544aa86f27e5741253b4444c51706629e85840a5e0a336c979674e44445590b0de2089b06d9574ec378a106e28ab489713f1ac4ed3125e26c4ed2721629e8b83b89b2d24bd130c527288850ace4684448d14f2ac8586a2ae4dcb79131456141f96724e4bca18a721645c36c1a8de2053504ec7736d07)
(br 136
(k 5 17 0x26e50c26d630db5cd55079534ab8491462c42f2aaa265049085798a4c4ca965)
(k 8 25 0xaf1522629294d5e4226244a6953216bc9175141f4a10af1040e65b88d1424d898b320792bc89ad22d22bd352ca15e5e95509b07d4843884293318a0b4a2957136898a309b4bcb186f216a083d86319426d07125302654be8c52aa5442086f2ca5dca994d25e42cb19175842c42bc98a260aa548a70ab0a7154910f25ac8591725e2745a40b418cbd2dc2891726c41ca10b12aaae811a9d98f0da5783292226c8592f48451427626d45286574408555043796b2ca42c9a917114c908b8f22d297a4e11e29c378578f628a554b19330f254c1f4b11451731423154144c5390b0de45ca910229e649650c9194194910c949c226548792f4838b212517a4ccb698f53c09118145cb13121ac5495e504428a0a42a296b25e16e2443c85884595629c4b88b9225786f1331ec28a5ea5e25e428578a1a8a908b7a4e9d8a30b994f2bcdb0a7afa214a696130261cb4842a9636c97a623122c2a08db31539)))))
(br 109
(br 91
(k 4 14 0x5143c9725744b961242654c093116628c3e913)
(br 131
(k 2 2 0x9d939)
(br 81
(k 5 17 0x20c9999711e25caa8628b9266274aa96111205e9c8a7a824d4a29211272bc5e8b8a3e3a491)
(k 8 32 0xa285bcaf5cca789d15d0a895e888852d24bc9a89d84398d2fa5acaf92f26e1ec3794510a2f49da9e9c8a282997258c8916f1634e52712754c26eb88ee22e9984e52710c284448e64884cd451394ece90a1a76444919332c6234a7892b5a284a6a421563a4a79332de4bcb1843ace23c8889924e8980ee0bcaf0d64881ccaf0fa10c891d21d23f90b25c3025144b8430e642cb586518a48a6226a3a44ec3a4bb92258ca294d24a222aa95e23c4c855a6e0792bcb1a622961dcd29452aa2743a45722623c591311d28b898a4e1312761cc9128a49c199131aa28a3e92ecb85c47492329a5448b81949116a9c88d24a1d24b95e1c4aa89d03b96a508992623156106916514215462a623a453d5523e4dc3e85307f2e453d7305523c3783288d12e2144784897a1cc5846b0fa1843a4a11325796613b272444b38534c42c8891a949c272a7aaa1dc25ce92e61e483))))
(br 89
(k 8 30 0x7d21caf1422044e8ab1464bc588b71321c54bcca96526a28ca8991026517276988579454e4519532825454f17115e908a5b0a0874ed731175541625c51714654cb19360b54c5232161214e4ab09d932899221327082d25e89914e4ec53c913364e41ad2522e5bc284872ba9889896228a26a5088d0da4e4ae8b11454ed410afa7244d550a112e21c3687f3541369895d1625fcaa99b2e2584a196f3024956502f53115f504329252c21fc6a9365bc2c5170515412ba54cb70fe42c9796928645d5709297a4ec910b114c5389891321d910872265782844385b2341a94514e1fc4ec9115e5fd2109b1425548b94d08a54c9a9691212bc97b0a02d96226e90a76b98b9a3e17a7099222e272226484859171562dcc94ec26ca10af5448f88518a384a909722612e0da57aae1bcc386494e2aa8b9373a40d6235110e92bc518b714247cb9)
(br 112
(k 4 13 0x1211625fc4b8a315658c9192f0ee444428c5)
(br 92
(k 5 13 0xa6559222344d49d9d248c838a306a9224c8b71121465392f)
(br 170
(k 7 24 0x97897a822d4504b14ec3c9510ee2a44c96909b444ca96d10e1644ec0f62ad393061454e47728622c2729d9335cc12cb72c460d2313932e438549d20fab89691392ce5cca5aa2282c2820c324ab2c621d4126a544a696944c2764e44c9368895e2de1fca593f29a444a19652a248ca08a108655c9b92f2761d2998a98e92824bc5594ea7853c8327229ca302b655b2228ca7a7293812228d392ee49c4385153924e4ecab2bcc196514255d07)
(br 81
(k 6 19 0x1410a75149192129a272888a192708a18c408bd0ee66c288d50fa25cab1394c42447496b44c2464893242c978a9)
(br 77
(k 8 37 0x52c5aa762a62bc4edab2dc0fa74a8a23c3f86f20e4dc858a58418e92c4259372d24c4b295745c9192f09744c16c18c3d84d48d3a45a81ec972f48383e96e3544c93724657ae21d25484894221c22e5891306304b8c6234b106aa669085786aa7660c99935132898459060ada8a899332f4b71691bc3f85891748c20c871130a997aa2a5e0b62849d1453a4408a93241fcad86b07a1b48396f26e52cbc8d516e2c4488b51422043c8510b7534122588e945cc485bad22264c8748962a43792310e4bc77020d214e4234e90b72d43a47909125e988a113a1fc5488993223c408872141124e4af44445c9ca4e0989454ccca9692222f44484b45c9390724252c3f91358c17d15ea99631d2122918a92c40914ec630e660ca09650de42cab87f17a48c7499215e48d210c916e358d4a4e2229788729c1cc0a902664a2609744d632bc2184b8c648c24e64b6e0632bc4b0a215e418871973a41fc7488745cab)
(k 8 32 0x1422764d44ec23eaf913276a0aae1564d4771321d24386313b1eca68549812c61fcc18774949983e9454e44188f84786b20c2455712e0d639847cc096329656d453a43caee15226a7495103ea6a899430974cc9294d59c9b821d392dc2869c8a9a8a1fd0715f13b3a4b29732c654c5b95b29a5bc4194326e4cd4f02c4ab15c3a44c8a12ca4dc4788b26a3f9832de1e499a2e16219283a462c61aa9ca220a2ae660ca592326e544b12269395e29615e4e44b8c5296b09970831dd3102449d95615644c9d9672de574b083511a649971412dc2e68f9972de56d3911353422625cab58c615110b753c99864a464dc4ed312bc0ab514899970c659c418912464dc324b71aa578692224c48b484114488b110e22cc193f24a5349096328648c8893129c8592f)))))))))
(br 133
(br 116
(k 1 1 0x13b)
(br 109
(k 5 22 0x4442e49b84b9631348b8490b247c508bd0bb1a43e8794c42e57f1a24d4569211122a4928b7)
(br 115
(k 6 20 0x28627a3244289113d1463c85f0e223c1745d9622d44f4ab0bb28531050c9916248c9d94b58c548b928a4d44c491192b88324548a72ed5104f53115212c2c87558cd11310633246b051a622c52511121c2acad)
(k 8 32 0x12126e6482f2f241c9a8832a21e4448a92c613d0ae2c26494f0fa58c5082cc2ed213249b25c9b89da5e06925cb10b11363ca6212f2ec7b058d3116241c5493625808d122284bb2f69d8b5484588590b61364188523e2624bc6aa5a192549071122646f04f04f26c036599621ac8f05082749b1a41a4b313247c359922243c87b16253853d2527a3145a8d51323a84d87911e29ca89a93326244e8a934424211e2be52d2d10622c8fa622ecc91622242c8a91a25581a4bb4444b44d91f1565185995a099a7a28a359661b4b1985152114568c50ea4bc9a8d51a21e4b9053c6484f0ba2e53b2ba5b44956125e56c8393727a544a996517a1ac4f49286b2b64dd2d1324d9431664445184d82c6b4906266649374ec26d5309e50c598a329a2ac494991252f43256523e10688a6266c2c8752dc0812e43a93524a2c49792115226cb31121e487))))
(br 131
(br 148
(k 8 35 0xb92dc958aa81682785ba823e8550663240491f4b7956469762045e8750bb23c274691320ab2ecb78a913a66c4192e1765452b09754c28a5d8c92ae4d8648c6136505330ab21c2d8398a096e518a297217ab587f44c284ad12b1bc8b9230b499229e5d86334e17654d3d08b21c99844cbb10e4cc44a8227a9189da721e415616d1326c63ca289caa651853c872b42ac5da2e04196e5d8d25785d85c96e5385593d3062ec6a8c913615e8989e94e15c37a4e15344c969411522f44486f0418fa2746a85b1321bc4b94212e439391532b42ec3f89713a2643a9162263488991e256514a302f13a2e4388872e23545152b2de16c519392dcdb)
(k 8 34 0x1e4054c9b4945a9234ec57ca996339cb6a961ce5c9330cd92d0bb95139cb799b2ca266b685ea462ed674d4288990be62cb192515226c469460a92960ecaf16e5bcb112d53c0bb2ad6749d39096896956939b625a26492a261714b53d0559b65ac9d8d52ba5b49e8558652e4378b511e23415236d451255a42d93d17a5945a96e29c2ec9b096a564485d8b950c2dc6daaa1723a8b115a0bb4b44d8592442dc589922261763521ccc94949e8ad2c65b44b4690a924a4d8649122c69b9431725782acdb14e26c514b727a5ac569552da9a81dcb784510e0cc57a5a2f4c19462261122344593b1226d9432c625658c870de25a518a71369393305495e36d530c908912d324b68ad26a49cab48c2dc09daa6a5971494cf95e36ca18969465b45c892a6a4cd395040b15ccaf0af1769d8db2864cd17))
(br 157
(k 4 11 0xaf11a2427392f2ee36c5989716e44513)
(br 146
(k 7 34 0x4195f0832ae13c959432665b8a1a962b43a88111f1bc3186496b1ec208bb8f226416e5e8774a415e5b8630f22044c89115a518278b72cc1b4b113d296584a2a2e22e146a0a720c615ea196b12e58c99913146122a086f16647c8d02dc54aa2ab8b117963c63d9323e52c8b8c7a72a98548469391b45688929a45c6495310ab289c921146968a29812c618c9686f15a28c42a467096914e21c6d935)
(br 112
(br 145
(k 5 10 0x24215e2acc517a23c429311714b42e24c88117a5a86f)
(br 91
(k 7 22 0x9c83145a95e2c43d94522e4bc3ba4241973256594194484c293d13a1e4b4ac61ec5a8990894ac9c8a983c9062cc90a2e1123a8b91394a52d0bb0aa28a9593913925a5a87d0eab88b185d98a45cb89312ca514598b555c48447d4522613c318b31320fa549922866145a96527a2245497a16a0f21ad6330a55c3d84f16613262855a560ea51834a2630a5e46297616a5e82b9655c511)
(k 8 28 0x12e12e09b484850f21aca696b106578c51322c4af8b5a6e1bc614949451022645886f2624b51712d17a978598ea09745ca687f27e44cb595f0d22c4978812d416a5996325616a1acab4443a425cc50bd5145893318c2b4b5a4e28a1ac3c91323c2ae4b4a79d22f49e9712661ac5a94d1324443a5531621d47715f1413a48986f12155ca587914512d3a5530d22e225a90a2e25a31a4cc9593d5146295d2825452f03eaae648998e92525e845d2d24e22c3f8ab192234568c61d215662a7208545c9ca2222e2153109713a244988aa15e2b4751625d8a28c51532aca68bd25e55c988579392e22f52d0af1d4315112563d84b53d27e4cca292b15a3249c9272ce27aa694116652cb595f0bf8e9272444bb24e2d52f594514468bd1322d40faa089127259c5888d2ca4445a8972aca3)))
(br 91
(k 6 32 0x16d3225349887d2a6594959370a352c28d3d16a9c84787b5544e5991635a44ac8b09586647c9f90627a898b14443489e9212ec28cab93f26e1ec4e9725842e5511134bc5494525a2429a8c9)
(br 139
(k 4 7 0x14d1124849b92f0f22624dd69)
(br 151
(k 6 22 0x888ad272344a68a92c25a4a094f28a49c9a89b25232425a4d4b68b915a2a4368ba5a44894f2625d88d1320e62e49891f36c9b921)
(br 166
(k 6 23 0x9885c87d2e25a4938b128ca8a224dc99888a560af5c4688850b21cc4187b2f622c3c8b54e42722c8b12aa062c09694f4214bb1aa2f4548c92c24d4a292d)
(br 154
(k 6 22 0x12917a4cc908752bc54c5e9b628c5c8154af2344089d1aa2c44c89f95b1364a49594329657c8715d0ee21c4c8c9176344a084b4e918a2648f92925c9f9272ac47d771412d41f53109123c25cb3)
(br 150
(k 7 30 0x578e73262745088b1764a451995306eb82ec55a8a484bd97f2c636c9595b27a4cca1b4e24e39dbf12963c59894ade296a786d95518a2ccb496127a50d7711f4c42825996321c5041bd2ed575145a8204e9302574ca8a91725e4b48d25546287510e4a55f1aa264b388f2e244513)
(k 8 35 0x988bb246644b382ad6d0b986d28c4592326e5c5671769c881226888519060872ac8995a614316a19314ac4c4b10bb256224548ad2dabe857ca88592ae5a4a993759c4e54b26220c44d831162f458869152aa8989a205595d2faa199530a44c9f957444a8a42324e72c24cc2bd410a315627450a520b5504a99b60a195d03aa72544a192220c3784515a286589851022a4688bd28c648589764ac18f574a8a866545496910255c98a421569b96139c9988728236d63057521504aa96f26c6154f054d573a4156ab8810be544df834b4e6043d92b5049393317a2c49888d2863554518128a5982562641712ac7514e1064582b14b484296cb90e5442fa7255c2e24c9512aeaa8bc9621021b47915723e898b54445d8c939cc28a92d2244a294f24e26c598db2824a53d)))))))))))))
(br 134
(br 144
(br 136
(k 5 18 0x5089b9d21d23e95b27e4bc4a8509360f25285a9ae52ca094d0a50559ae9c9622f2708aeb2a12662961)
(br 157
(k 8 29 0x2720a2882504af26e47416e418ca2cc16ea78fa2541f46f06529c2549711314e4dc5309311d2bc9b07d05bae6a293123c2ce53caf5fc24a2547b0c62ac379226485099e29424c679612e6bc8308ab35c136498e214135223c9c9ae4dc35ccf02396e25caba6616e318731423b85b8a916a25467a320b735c5287d23228433da105720c2a49d0390d41446797312e1d49b8ab0e618c5787d1dc1ae23c5395226c4a93123a24c810b74e43088d0933142ac379225c48511924a2849c8a710a55cdb19b14a0f6678af11352ce9)
(k 7 26 0x25cc9152125141514628950a14744d88d2626490b14a5b8a710b19c2bc770a91c429ea693936c18a509460e636c9887d1224e48514d4bc4bce904e95e7087499e0c63844888535c4c5190548e933c2acc906a274b68749220e95152f14144c36d3118331432a64889ad2a6852864a9a5888e8c942c8c85b854a6644c598a30f60f2b88910ea36cd70b719e5c4b58b329a314534c938557)))
(br 90
(k 7 22 0x294db28a44c284b715254c4c5170e24e45590b1190a536c5096224c44c36ca53a444c499311d2254508be14a8e8748498ee5c85b8ab0ce2822c4a916618c4a91311928c6d9170a32e4d708113924cc508f2261726d8951462145e99e11911e2844e8a58d61e45186d9265c867a722725883c8b11465296106726c071245392f414a589192dc244529195a44c40e4ab136294a18b714644c8e87919e24c851513a511)
(br 84
(k 7 23 0xa30d72ba1061bce14bc28cab12f45c858544bd1c23c8a299e067a5ea0a2619e2a26b9370f6534b490b4940f6a2a762264988c93b2bc2329da721c2589551192541452f4226a78951554120e49c1a8e30bd26cae82a9c2464c9089a8a254ae885284126648ab10a28c9b8a72162948b9510ee35c8e849a726286786294644cb911d28217a899671331624d8af14e244e9)
(br 78
(k 8 32 0x748ab8e90ae5944294d2c2888aa84dd572862c49c96530aa892f139574929350810af2c43a4b9514db06d9d21f45cad21624ec8894a0de1d29c9361b61c6a596132261c4789b2225a53109b13905896e54d451573a42c95e1629392f13144c2bd69062144408951426482bc555614e4c187d19e5c4a89692ca55c4084b9d22845298726e26e2e4c898719e9887490a2e62dd134cc24c4292516e4d49888899e172a58831565183d86d9874e43c8ab2ce44c71969296194838b112a4d4519611364c4b288890b22e11c329691564d4b0aae17c28ca724a08f11a6d8952bc514e904d475544a28c92841c4a5244302648a310a2949aa322264c4649453842e44789a8b70b92443ca3245caa8732d2262135464aa9331b62dc9b962254af0a2204518559c2214d7)
(br 103
(k 4 9 0x4ece9226429111924c48c8b9)
(br 140
(k 5 16 0x9a86d8a50d74e4979651923a45886d92a19498922214295692ae054d8516225551244bd)
(k 8 34 0x2bc719b6194428f220c5ccc925e4443246d07952c2e4a70e214e2f4888fa2cc1e4730578f24d898ad21b65185c9d22545584289522262a720f2898588494af2761d4ca9354c4b28a714655c888ab2d23144a9ae0711e4a52c211d36cb994228aa08810552221244690b1261643c8b903da265795d1573a48389c8ee2c4162648e90899924744d9071d2195450ee42d250979312f49514528c538939452ce29c4b83aa3a65cc2907126594ab96917a2ea719132c2194989b61d25284ecbd2142bc4989c9b629cb490b14a60cc505c86dade9c84a9621944d99b30a5845290b35c12a1d435d0b126615112ca0e25e969262514444a51361b67196124a19412e5c98a276838a98932625a48503d97274aa217229e4445e8a716223c719330ca0bd1bc9b2c241c2f4839929ca2e11126e6d88d15645c9992f0ba5849a8b0a623249288512a3a4a1244514e1)))))))
(br 131
(br 140
(k 7 19 0x29a9686795762c5c8899262265589b93f2da55ca78688fa2c5790a6a26b385cad613344c8f08f26c24ec7ac619e4b49f93926e5b4b192957c1222ac67a2619224565067952a086796a234534b114e19e2d49b13f4e459423d3916a5c8428a925a1cc4e8ab1721226794a9d89d87b2822e26796b2da2c46d9394d41a2b489da6628c585652a25042a4b51624e4b70b724e2720b75a54b07b4b447854a9a25aab8324b290a255514ecaf16519236d0b)
(br 90
(k 5 23 0xcf03895628c4e9672aa29c4b9b69c8850cf1e4244811061ac508b712d2942151312a26c5e8b1)
(br 148
(br 84
(k 8 29 0xa18ba1b6106584a511a4ecb4a9e14a4a8a08952bc4d8498558dac1836c529061acc189217329e60cdb0d61e4939430c92bc4d8e62d22f48b8cf1b624c5c8a52ba0faa284a8e62386d8a6a8aaf83f9c613d20c51411cb719e1b6b889e2ac4742dc4793d28659c4936e19eaa8c92c2534ad83e0cf4ec6708ea8a604b386766424d6f24e2be53cb9aba16e2d21397114a2f4af0b98daa8808e42ad210ace8bd0e2154bb8c52aa6242545d4b4958398c79714ec6f4db55c4b42d22b9b63fa262aa26c514db4e45a49e850a8a55cb39433165dc5789b17a73819e508fa644a693d17a11e19e558830851425b88d2ae8988993d1dc9c8409720b7306558479b633c199260db33c538b90ee226bba4e39c4d94612a39c11c32223c678b75cd3b44d33)
(k 7 21 0x39a262aea79275dc4b99b3121a44d8e70428bd44c4da8a4745289d8a52e431239c9d36c08e4e87f1e42e8345450a10528f639c7919b274a09b610a3686897a362534c50d118a294359135842145dd5732414639c4d8972825c8aa9923445d085085344d88bd14e2744d83251355c344db07f20444ca309d10ac887914a4a8505132c22dca68a099e39d334b428a5c8e726649c3494111a314428bd1362bc64a720f22153d))
(br 158
(k 6 21 0x9cab6b494316953ca59572166c45889d95730a6c4b3879544aa9332ba0cf1c14ecbc8c5324a884baae39c6d879216554b38a536245d2d29a28ca2935)
(br 156
(k 7 22 0x6d52c8e9922543244d8712a239ca90b11fc678474679172662c4c914e1dc324af15a31473893244a2858972172518498cf1562dc4b88315a1cc4685c891164234a2952172a088512a1ac1c44898a2f45895524a6d84744cd251229d94d25a1268b98f0c695e2dcd894d2d256cd293326a4a8578e60faaf83b99e2ea5189d91d49c4b4db0b114f2c66d87513a5349994b2e4d1)
(br 174
(k 6 18 0x21527069192234499332d645caf14b26c4eca512d2e43c8969465b425a26ac886930a68a2625a2dc998e72564dcaa90b22e1a29d93a2a2a7945)
(br 160
(k 8 36 0xd20288950fa234d144cd49272a45a4ab2da30a8e9552ca3145bc2ca226a7942968af92e1565e88d04299e498670cf1a41c41cca787118a5549f9570ba5342ba260f6348bd07324c339331065487f14e2d2544d395e23ac88a8ad6015267922c285727e4acaf8c52ae23441a2625c5387f1c660cb596352c18a31aba9652a267c2488d2aa4ac9293344cb705593725658c6295529a594a597917a49457aea939921a223a325512c42c50b0534a937667c538972ea2f4468930b22b44795531215292833d2d33e49d69344b285d2163145c4958c52165a54b51449428a33c4695224ca193f0924ac4795544c99846a4e42cb28c51625182a85d4b0869344a690b0b21844288ea8a1a22a92b0ca968284d1494b28c517a2c4db035a964744689316e2c4368a328a4d84894a1b633c468450c2284648c514a2c4b90a88c3956488b91b628c569252162c49996d09151535)
(k 8 29 0x344514092244d10a95e44ac508e22765696709149c52aa25944b4854742550b057d2b24e1d44289b14a5951d28c4e88ead24dc3454b04890b26e2749693b0d268a4a092a261f47390b25626d512ca2954d09294d5449b89d25a42cb28a558413b28aa89a2588a297a0ca1143496d14a594b58cf2664dca688d1ce2c4858a92e48b823a244ba9a21a4cc9bd2ca624b0a5a1a206d8f2a888f2264cc67875142969432ca5c86d24a2f5350af22e6288b85d4b392b27e6143287510a274b49a21fc8593729a12a9a9252662e44d8af1cea896514d2164d4c89692ca55d4b0af2c4c9))))))))
(br 133
(br 116
(k 5 11 0x488a5048aca2753113b2a462851491474464b51421525c911)
(br 140
(k 7 23 0x1532449e8429366497511a2b44c52f14a28c3c96915111e54898972222b689d96212a25a989a21524c4a996d29a574928a516ea782dca78a51660c49b1724e82c5311725a86884796e4c45884d8b712e59d2d16a69d2105a96e20c42810a4588f0aa549651443f89b12e2442f4810832665a4ae92d08e2445e8b52945985489e1d43187b0bd1720f613ca51362dd1115d23453cb19562420c49a9570558e25a85ba662342ac8f14f2cc244a92c4d7)
(br 136
(k 8 26 0xb515a9b850a5a6d88d16e0f25284bcdb254b4846abe25ea58a30a7972628ab0b912f1e53b05c96927e53c599b60f25b92f0b928c4da6217536c3d92d26239c9d86b9561b6348451362dc468952ba2953d0a88b735c2d4db1562485445585d11e488b909525a6d9311642940ee6b93d13623cb50b22e45596229e2ee9893a262294b69611565d4a593d15a2746290a15a53c5840d29d97f14658d4f2ea5c49691d2964fcaf8ab5a4cc93d18a90823c953022ac908490c26a4c489d0b75a4d116d1a20f6528a310a2c4bd)
(br 144
(br 100
(k 6 18 0x1311311425d4379350498c1a625ba4a2cc5487f26c284a71750c63d84703fa2e10a4b922142d38988989369e82e885085245430399364fcba9433a6474628348fa0731a5450ca0de4984a8a111a2744988e2148f)
(k 8 26 0xa78ab96a5ccc295f32a4d46289111a5d49e89893b29a4f44d81429a8a5584ce99513b2d46297101ccb52854d0b1204ba81f90a2ae4cc9894127a6d84c4a123c2849135d691560db1e4214a524c0f298a5a1314d42c49887d1e41a5890922acd1053cd71e414215a3c95f156a796a122ca89da7a5d44992d1a2314590c50c504ea76142a693d25a5044b86309d20411e5087b1e41a447922314d72e616255ca09430921643d9a213114a6b90a2be518ab5a5250d597327650a8a29e0de1dc20c538508771163996e10a4789e95a0e66288b8ab204d714624436c7b16210a468930a09062ac0d89318a28c9694a14a12a45c528ab96f2ac0b48f1222044b4db07711e508b135cb50508a7873156428b111e1dc569ae57cb9a4a30a6889291726ca9))
(k 8 28 0x474a093b27a52c5b8bd25e4dc1724786549513d296399412444d97505c82547b24531136b2868a5e26212e489462623c86896e5342ca9893a27a12a68b4e9682824c52d4f423a07f4c49994b4b46899269c2c84898a23aba92a2841e52f1b628c851510a34c52513d0d14b45b8ad0c94959111d2c4282648688428ba28c288baa5a59c589174745c8db17a59462952092aa28e88e9362842e56714652c978db29a594c08bd2623154f06892d2824bc58aa227434a6a2944743892529a1244d89525e53c5b8850f26b810a968a518a36d31131494324a130a4d4d391d25e2a4a789d5141725188f10a3142e51d2d40f219298a5a634ab8db1462c4d39352da5145a94f14a35d5d)))))
(br 136
(br 116
(k 7 22 0x9d93731e6649e9852a64fc4dcb28952324c49e89b2144c4ab23a504254b11022f423a50889b0a5449393d15e3844d81ec852f4254790a11c2ae83d8a3274314aeb6231e5958d0bd5541e414e5e9021a45089518a594558509222768e8e154d2d07329e55c4893712a081244c50a13843e89d15a2e4b691d27e3a8b294a26e2942f5270973846296a12633c2145296126e1b6ba9954744d8ab14e38521)
(br 98
(k 5 20 0x25e708932d22bc34828ce12843e8ab0ab2e42053d042a724b4348a11845389514a22e4888f2762426d87b)
(br 140
(k 5 18 0x1314bc8995327a2b4408b911a2acb28b112d36c49856a7233ca78b5)
(br 148
(k 5 18 0x708cf25629c478ab10254c568bd1a21ecab88d12a2749c955)
(k 8 36 0x13950c349572a6654c289391d544234d72c26443992f15d2a29593b08553c53d1329a5049881569caa255c9f89311a4bc1a82d08a53c8e96122645ca094d2621a5650852043e9b615a7093d0559c226c1567093b5e4598a711e1d4a086f1265a81ed4327e0f69b8e129e56cb08ae91a45c36d4d2264bc9888f2765049e85a9025c8ba870893274d10b92424f4368388b51e42a92f22e2ac9d94f1a24e4b105595d2d24fc5a93111e234a088ba724886d962048aa24dcc09690d26da3a53c9d92f0f21f44d91327a2041a4d75542dc7388130a45c5095d2422d4498d10fa2345592a16a2e4898950b22ac589210d2528508d109136c5c83aaaa4f426c95276172528ab1269681a45c91d2d45685a9572744885927215a3444dd8525652ca693f0754bd210b54f444ca533c4bc9b8972625043d8a694a49c9d85b92a1f452caf1b62aa588d72264f4bd)))))
(br 137
(br 107
(k 6 20 0x14101fca90f233d8f34a5452d13a5344b5350e21641429a8c54a44b5311634942a4679294844bc9497a24a4bcb89670e252c9393f1224c44e94d2ba4d4909295e433cb9)
(br 91
(k 7 28 0x3142f5292e25549593d26a4749284a4929c225d5f0e10bd4b4958712825a9311291cc384c912d4840d2709531561dc4689515a274548549924bc948bb8e6ab8384791922d43489d2e2234478952c22845489497a4d4928ad262b385e83095223a6486712ea287083699e4849b1512828c85482899b2425089512e6d84a442abe52c4d8830ee2f4af0db2c44b45489524a514d10a90a24ac519332624bc9a91d14a9f93b)
(br 150
(k 8 30 0xf24a41dc948bd18a428428e219e348978ce28c6f458c6495d49cb09310a0a4e595350b1a4e26a54c9b082bf8af88e30a3389aa322be54c771412d2554648f62a6c78494c2a82a78285274a48e859927282274c68af97353c58c6715361c545551275152f1355bc25d211214ece90a984d4a29952c65555349c3491d2ee6047093b3a428a614629792ca56ce92862eeaf8ab2764bccc874a6a4cc5a8915043a58f27a4acb8874a422d21dcd289d153514cc8a92f23249994331e4ac9e97161c8cb4e04eb0a214488a29264c4a593b11657415cc50c519c28c9517725e4a47f16163c3244ea421361f48c90217a544a092112225c77077284e911e2943daae10a33cd10a92a6b38b9)
(k 8 27 0x932325c89b142384a58a50a595f0a93844e99e28c770a599e4d49112904707d1bc55855942534a09652622c45c9b64f4929191461561dc8f08e8de3849e9190ee5487b296ab824c548ee55cd10db27659c7496a29e02b9c23f94b55cc515f11d07757c8c83324a23d5715a1eccd81562b89375ccd9830f669ca693d2664d4df98f0e65949d81f5cc688832bc3a4242749452b44a49d14513a3e84993b2c44d8b91571422746458112628ab292f27653cc90db34433c509c21d25a8c525c1d2ab83f874a8a92854a5236c6793d26a2d4bd1531532a42845492b2c650cdb1952964fc92a32282bb93103d97a488a0aaa1d44a46893a12ea68979c24f49a8464bd18a5a86daca1452f49a99e2ad27))))
(br 98
(k 7 27 0x949390a10630ee4ba5a1a45787327a1fc458c912224c324e90e94745c88b91a2524081fce92cc1e4a505b8572148e9352a64f4ab0972d25845c8911d25a8af8b726604b1e4930ce18c4751725e2045a8911662944a43c946909c24ec988a9)
(br 61
(k 5 19 0xa894a2c48b82c519244928b92824d4aa89d0ba50ca78519a20e6a285ea724842451d)
(br 140
(k 5 18 0x1466d88125e18c3389d1621ce9888f1662bc4d86f09b1525b8978851312dcbd0b71b6688b9)
(br 148
(k 7 36 0x45caf14a284999c22e48e92f1464c49e9391ae16e45c358b90de2045193d0d216e498a50852b44e4cf16d54c2a48ea5e0852852b26263d4502ea9e1f4388b308523cb38d728610a529392f2306b08b90b728c3a93d14e3252d05593a2846788d1464c5350a327a45c9996913a9281bc51431ac2871352674b096d15a3248515266c5152b4bc4794324a7087095e24c2a53d26224a6b8cf1412ac52d352721fcbd1d236c4a85eaaa39c9d957)
(br 154
(k 7 31 0x1c227245c5096e1392c49886d25a4942c9261d44bc6733219e24cb50e11c44887090252c24c5087d1022d4539412ca24496af21229e855c679c2568e712d2ac4e4a311a624142708a32e416e5ccb28713844993d3244a84dd692f46d858c9897a7493b)
(br 116
(k 5 21 0x10a23c4b93124a9693d1722b45a89113a4e42f53712d24caf9672422945891d)
(br 92
(k 3 7 0x2b6968ab12636c9e8a3)
(br 86
(k 6 24 0x54aae45c558a5484429c249c0ee1d4578913849295515727aa288514a2ad1d157604b28e711728445d4b1392c45193b12a12f10a8b93d2f43c8db)
(br 100
(k 7 30 0x2662cc28424c3793355cce98f25649c2bd4f26e4e43894d06f4b49e87097a8b86328226e55823d2112645cb087127a4c4928b32725cccf1512ba59c9caa625e9d897aca55423c951ce12128618c389c21d43c8730fa54c5e88d2764b44a93127a5b89091715ea58b1)
(k 8 31 0x9c8d113a2845e83994316654857a3a25a3785baa216d23c688bd24caf81acb7504152478bd25a294ab1174c421412714a549795052506b4b4408750c605e4985496a1ae4693113a1e4a312d534e127615313363c4e97353c5454b27e2a2a28b0a562ccb187111e5342a65d589352234958714f42a5790b750419e968bd4e4aa93727611d1a2515174c449a5e11a2f43695d28a28c5089113a3449d9551262947396216e4a80bb96a2e8850ea6798111a294be95f2d61ae97845c8534412f35c48a3a29573054aae1d49686528aa085043b8650ea1744e9332dc4695e0a52bc8e88111a1949e8750d24c4a28922ae19ea0a4a1c41525b8a50922aca30678d11054d0514d12bd393844a82bcd72c4738a1276908db)))))))))))))))))
(br 144
(br 96
(br 133
(br 112
(k 7 20 0xa915930c8894b21a5bc9692b1629f89b1b614e559170692c64b84593e1664343fa660e92144b9590f212e29c5486716626d490d225e4784ea2e4f410a5cca70b5a964d8b1aae5c455d2b07923c27d4f0e22cc56a8a0f223d1116f15a3a82ac850924b4c50ab13a5a4538491362a464a1a2568297604d51425d11156434a3)
(br 137
(br 93
(k 8 28 0x13130a2ae53451a8a5d41b99b0b720c2d8bf0b6aae514ab06a1252855f0d12562144705490a324670791942144698a2c29a8478a103f274690399422dc648ea2563165bd7327e4c4b690d2c25d49a85f992ce8b98a2961262434628a7af25a4478429561066196e2e6268bdabe16c5fa760ab16e2853b13e28c4687510a4b81cd5909daae59ca799d584c78792c60a5a4a4f5572c2a28b0aba4cc5ed3118a4d45654d0cd8bf1612749889f2c69293513b5d4d58229562aec7ad227aafa2e09f16eab94b0fe63c2d2ab8c90f23445690a2fd4304d8e62feb08a32ce25c584650ea2ce27c4b90229a618bf8852745588b8649229e8928ab0f24d4abad211e584bf93513165cbb847ace2963f80f9562fc4ec5588f25c1e4c51575141e4a35bd2d04789709d2dca3a4a644ae96d27a6241a49e94f32e5dc3986716ebc98521a31442a221424ece9)
(br 153
(k 7 21 0x81039aae5b88f10d25c2cdc70b0a5aac828425c8bad23555708e71cdb14b12e548a5846054a965b90d11ed584b89f16952c588fe1aa2dc830b609b29616d5763c28425c4187f5a47d09701b4c9274478a90c94341d4a12dca084949757c25c9115a16d3b0850855a4c395916e434c3061a5a13a5b9460974ec8b94713e5f88b8ad0ea52c2dc2849727c3e8830b730c9d8b090d2da244269af3165bc2d8a10e64f4c907d2fd73)
(br 159
(k 7 20 0x7f0910a58ce61a8e16c518a91b62fc11c4ed4724616c22cbf0a9214b192b0b34b4418a18532ac478619463a48714b10628e518e90a32a43496e02b9564584714616d57052ca358cc99872ae1fc14255a5648caf93b0ae0fa6485b91e5bc488ad03495a598e615a2449e92d0b722c3a48715736c5bd1121a0ce4ecbf0db284444a30db16c97)
(k 8 34 0x136a0859a762a4b795d25a56453c9d8d253425c9f27a50cbf9470274c910a45c2b87517e9d92d1564d4b891123e284b795f05b09b2849d91f1621925591125c45c4b93e08e2dd470730fa3a4a30518e65a85f8733142dc338c91422a4d552c1f48f05fa8e2ac870548c928e2c43d8e91022fcb30bf21c4795a14695855cc91d251c459220bf0ae27d4127a5bc9a9310910d251c4f87310aa192331e5cc9692b1fc13c5c4a384490a0ac3c8b88ad21c2dcc9051abe6844195608351c7f1573a428c748b713d4b1574ec5748f2566185188f8972ae16e428b111f10a2d4ad9232562b49e89f28e1ccab8b11424588fabaa285b90e2aebe895a221466a8813165bc3f90d11e2456314d13d45cdb))))
(br 81
(k 7 29 0x10d2863c8514730474ac2ba3a96f28a2b228429c4d2442344384b12251c5385d0e21fc408632b42dc9f0b195a51c358a721a27c5b14b1f4338398a2a9696843a9e17915a2a89f4448908f8a3a96444a48a116a448d55a44ad310910c71342d9471025b49888fa8a27c118398810ac11c27c7323ca784783d284790cca5627896822879284bb30c47c989d21224b8a9)
(br 97
(br 93
(k 8 21 0x10427a5689113e1024d8b113aa2868ad20de19c8294526220cb38b10ad2042049b0959922143493a10274ac215711e41423d3d1d22b95608206abe89b0855841a48f069414568791611d426d451352045841aa5a08f214968a112c9584894525a26c989354f4a704d8a286aab92b03a86aa38b983e2d29dade32a2e6b485327686814423c472eaa48479424149d87d1051cc4090d29613e2d87f2ee5cc5591a13510a22c3a9053242484e8d25347487904ec9d4945388320ab48428a112c26cb790d0a6478258b4ade96858a7a5b81f4b788f1592ac86a4a1e511)
(br 99
(k 8 24 0x11f5a44c422447a3e1f45b8b50ce2669d87a13a1a89d8b4a964d82966493a244348b693658d6f08fa961bcb687f1162dcac8961330f4ad0791a107aa5881444222a596f24aab825844a229584ec3d1021f4989790f25645651111e2ac0d58b1115bc1918d524a288d1310a291a34858d4b1aa4892b11f21c458b516e0d6234ab11f5a44b447c8d0ce2dc3e87e0ad47c64ca70c423e56ade0d229c3506a8b55643496d444444234ab16c730a713b2248297128a23419c9d25613b2444d992256324b708711e2dc79058d6d5242349ea8a3244895a428538910e61e43a9712b25bc1343c89b0b65bc4299219226cab0e20c64ac7d10e1564683244d969574b795923c2564d9631665a8478792dc4f)
(k 8 25 0x1162920f24ad3f12214c4484294f106b48e921c978459492221422b44090a3383388757451c45ab22961e421c9fab21e8c994319319c6f14723c3440ad4711c1622ad3f14219ccb8c90978fe19d4711e26c4f14910d52ca71870a594e2cc52cc92de0fe9585388d2b4508574fc3397329e65c730ab03794564c58d3d1622ac8f91626c4f84294e62c22cd51936dc5643d24a13eb7868aba4aca784755c28e4284f0e626c9e8892ba55c6486f4ec1e4749732825144693d0e63444784f2565b85bc4793f2dc2563996f27aab85ba9e2ce55c5b1022c23554b0598ad2147f0b7434262428ad2c25cc959572b22b2a594f51c5bc6a93110a1423a4a4ac21426893d15a435930c91312140b42746f1cca59474ed33)))
(br 152
(k 8 29 0x2c62b2276b7864a8e4d89da2e166a783482c651caf96929e929760c92f69296609b2cc58caf88f2eca7a0a2fc5b84890d5e462a76b0829c414339929d8c54fc18e4888516f2c253c6908f1e452d0d09b414b695d27a45c62a661361163491729e4fcb892b0b24388bb12096a680bb51d3315f32457c8f25a2d2b18c714e9285350d20c559453124ad4916f14d434a285b14545c6392b16a2856b02044596b09a13a639170fe2ac29c5b14f2146f52d3244ccb586492e4189ea9a15f4cd2b16b2449b0b21249f9aa24a29a5fc2dc4b8811662c460c4f1b651c3249117e12d58ca715631d2514b4d49b0a128a4689590e3e91f0c708294b1255ec19d8318a5d88716331ca4a7647c3f8db30e4fd2f0c91b64f44689f1565dca79472de1cc438a109b28ab092f48c324514628b51aa968b311a4cc6d94f50c4ece9)
(k 8 29 0x31c17655c4593d2fe1cc378d2244639ad11e2d4869710bb11752cab9922de5896617f2ed6306498e5388717319225cab0a497623c219752e22242595718e16f52436ac615cb700c4b331c869491762dc2d8a729ea38869471971aa23cb30ae21c3d86488d16a60cc706329c58cb719c33ab18c73169585b8468b7a1a5d82794221c18c970b73543d8ab20c20c5244794f2ec4487b12228e6385d94f0b719cb30bb4f41e4ad08913a2fc328790a12ec2d8550f612e2ec630635d416c8122e15a638a7a0a11296863889214c909720a21a638570f654a660b7514e9))))))
(br 130
(br 112
(br 136
(k 6 21 0x5444e4a89172f652ca7973106534a188b5644dc2b49c95e9d8399432762143494d4949183fa562b25192f1594fc5e48113b1235e50d)
(k 8 36 0xdb0bb8ee6197f30a9394f2962ae50454969096574be8572721ecbf94f2da59c30d432e61125f458d3712e26cab13948c86844a9a2b298855d4d282a2861a96578112619872ee29cb394d21a514b995e2744088b29e52d5f054aae2753315f09995e50d372dc2ac9c8b726e5149f0ab8c34dc4089d2b64cc5b0771311792829baae15eb98b10af29c55d0d0c356c4b86da6626e4f88113a2cc6915717618c598ab9869f82c4af26e8b842a5e2b24dd2b09291708929c5b87705e55d6f33615e50cab2da59c4d88113a15e86892a7e52c9894f26e0a195e2b25352519252d6f1362f2869572621bc9f99758c246b193f1b615e619391ac5bc558b71663245389d5fc14e93ab615a24a53d390f62acab87725c2c4cd8af24a564a092f4cc29d2b4ec24e619572e24dc4dd6313e64c30cb712552c4b8649664c45a4534c92ae2453f0db16e9589ba664bd1f))
(br 97
(br 149
(br 148
(k 6 16 0x33a2aeb68ababa6349f8889436141dd3905528c0d24e45682d27e26c538c92ed3b0fe31c52d1f10a276a7945)
(k 8 23 0x49ca129e57cb58c69ce4ed5911a0a49c9310c8a4e2c49889da722ed451591dc14e3b8cdaae1169f92309c976b585bd771451bd4308b17c55c4493e33a43850c892723f85acbea4e1ecc395744452ce72ac2de9384fc5ad272ac4fab24c43484f0ac942338b116e073284bb073514491592ae1fc2253b5840670ee1161ec735644f844aae2dc979421fc9ca6e1370ee39c4187f1362ae939392d6534a1ab247d331310568a7244338558d626c5b89891a2747394f564c709b94250c5b8831224bca693118e1424f87f0c729c5889b1e455c9293913e1565344392713627c4884916e4bcaf8ee53c4c4c70a112c22c3689d47c14549d832626d41b88716e55cc59612dea185dd5725e2ec398fe4cc2843501ac978ee5099d4dcc905658b28a19cab94f2b618547d6f2464496d1b657c9996102d159514af96109e4cca117631c515391574c4a3))
(br 145
(k 6 19 0x9d95a24444857a962529f931035053d6f1dca58a282b5ac2599319550d610fe6494d0b995e5193301a88d585630d49929392f09d894a8a286b995e65c9995b3325344da7213753c9d93f352122c68a1a7253511)
(br 143
(k 8 23 0x14b073032104ad04f2ae27d63045ac634813c8b1fc4eca292229a938b1a662662bcab857a961fc2241cc9d332535271272de156b88ea33262cb78ba03fa96569312824d4a29b734a2dc538b19712bc9997524a23dbd15b09d52c5c4db0d61b62d87f28a2ac9f07309127c5b8a72825b4d487b18b634d395728a4a55d56412c0f56f2ee2d64dca1a4e24e94893a8a1161a8ac8ee4c424ea69430f20d4b492908923c4e85b16e29c99a7629a2792f32413a4883995a15a9484f8e72ac1244f21a2de9394629a2d229aaca76262b882e9922742ad91252434c7)
(br 184
(k 1 0 0x0)
(br 151
(k 6 19 0x127050a66649691331315a4435270a2574a09512b653c3c85f4c5b8e56864a865142c5374eccc82ec41ac6276b489f21abc8569272ae51411ab69412ae514bb29656d290a729e2ed39)
(k 8 25 0x4943248681122b5c11a2a195e5ad9b1253225d4ae9a92d65344d87726e9c855d6b1396a44e89b0478af162435252ae5b53b13e998c793321aa585bcad36c2b25743b8db24acd94b352bc8868ac93950c2394b56c1331731830f65acbba6e26cbb1562755913756c9f860c9994b2b6ac9911595e49489d13622443a761252ec99a6a27650d5d2822dea6864a1acd94528450c36d3953c4e45789b14620ca694127e137142cd90d2d252d3b13e0d127228460c3496909d4a4ad15d654358892b61768689f66cb7a8653d1109da6e26e578470fe1ac2ac8314356c4f830657a76bb82b53b2742d29d9b60ad50c9d8d11c320c50d691434e51117d276a58b695130ac78928691564d8abb322720e4534a89368684354353c69c4e96f2da574ad94f26a504a18a32725acc3a662b250cb493f22252cc987f26a504ad94f13b4dccc96d14655d7311115e63ac62de2aeb69352fa4e4a295b0c953531))))))
(br 109
(br 87
(k 8 22 0xa1a46a28b33525b445d730b7a469b9690731769892521a4a44a5111bf0bb4c4a3ab226e9f8625452521cc5b8ab35a5accd8752b28f832849169092488730b32ec50c670ab2723a8549570544b843a9a18c45cb72b24a53b10d13166d330ab2724c49b9571112c24e4ac9374a4998971764f8b88a2a76a082ac312948651d458d3750c318a317f48c39850b8a142ca899b52252352a3a3e2b24dca89112d2488a1a7226e55d3101a5472864c4b193e2849c93b12218c26cbf17686847d372da5fc519632b455c9b94129e5645091f2a26a49d94751527)
(k 7 24 0x4cca588894d28222ca393924a53c5d84eaae13e4e537276276514bf11125c2fca387329e4e4d486f28a4dc4b93b4a458c234a326c2864f9392761a45f8bb4341d43187309709127c891464e4468a907321450d290970c614c9b0ee55813650a6e50c868b4a3e2fd3349c52cb31271374e45494d1464cca792b28a5852312b0b6a4e45d5710e48c2451f0a123e21c9cb1251426d794c44cd73))
(br 143
(k 4 10 0x39d2721a4a4a292f2ae2dca18af)
(br 93
(k 8 26 0xab8b695b2d24c4b08b34ec5bc9f1170b1a721cc939330f21744c50d2e65053b2da52c49c9f26c45cb71b112e52cb78bf1662dd4509c8ad2de1e450a76142b995f30a344c4a861224351109d24a73819239d392448b87316e25c62877092284468bf2f22a4ab099a4a624b99791365dcb698b2b6222a194127e2dcb094556428a28620c3186912e1d4b1a4e10d2a4c28971a2584ab08d4cc4941ed4326626cac99228a5b8b0a629d8a593e2cc9f8e72bc2762ac4127252ca29410d21bcd48a32b64bd29097af22a457961286504cc9892525649c82a4ab17e1bc348c927226d2713e16e738774dc28e4dc998772823d8b113e1564e43a877266244be9ce156468a30e71e450ca91362044c52f09b083564b718a4a52b)
(k 8 29 0x14f1924d94327e18e938770c71395dc9885b0fe28ca2956094a8a2a451d3b24e559632721774e491046a729885b4539312669d8912c652c4ed392cc1e49493966c09b4a48d2721ec692225341941274e54321a4c44e45194f2f22fd8f152558692225895e19d2ac4dc2ac93a86a286b14e2da888692b621a4d8a28ee17e9886756d2c21dcb190d26256c5489b28d8916712728e63c252b694553c2445b0d6a18a191658c9a93327258449d3717b1dc3489b26256c538bf27c1462345484ed6f296434b19664ccaf28e63c2bc6929a2de49cb086932619c4793327c2ac59a22192488a709f4c4a148cab8e712707b4ec2ad832e6106508c1a86306649292be4cd2b0af2865b82766496916e654a39431461fcb315a29c4189f10e49c8895728a4ad2f))))))
(br 99
(br 86
(k 1 0 0x0)
(br 149
(k 5 27 0x2921fca39412a26e4d499911f4e49e95625c2ac8b0ab10eac8b50d23849d87911a4a4918c517e29c4d8a3)
(k 8 33 0xe1064a5e13919225e488b5434274592ae5bd3b33651c578ab02bab1951434b68c90a75346a8792525149e8d150c999592824bc4789b0428af29658c4784699260ca88c1af22725a92f14750c94a1a21a4a5852d23449ea7610a10a888712661f46888f14e4e95749cb8828e8887334e64cad8868a299224494a861929992f2ae2dc4ec5d51129a52ca288d252565390f24484456b25251cad8c914c244b313b29c5bcc394727e0fc3994b10664c5a95f0a62dc979572663b8d127a8f84bd3312c434a3064a5e29e1aa6482b0e62cc9b9972b615c9989c95b26e2d46490a55d3b14666ca396f2e22bc6726a61830c234a388720c3282ad471645ac28d472241526a87a156136355472d41c24ec8316a164938962c228ec4ae21e40af4ed4515219429cb309259c2349d0f2648a28d51662ac519220fa30c6548d4a50d0548d520c708873149a92d27291875)))
(br 134
(br 112
(k 7 21 0x5249993f054a8a97897a4a17f4bd6b33a324c28912be5044cc535272d625c2343c9791565744b885152244cd95e192a192f29e9d819292a76b885d8b72fe26624a9799258c5c4a695128a5e53b06536d570af145535230bb4a42146ccbf93f2969791324615e9d84292224a329952e2888518b70a7a225d8af95e2663b8ab8f248c445710914ecc5)
(br 137
(br 136
(k 6 19 0x30d693725c4cc92915d35442a8e4944b8b1b52122a88489a95045453f09f94151cae8c52ea5443c85a5270e65fcbe8970faca93b74428eae9bd624224ae9692c6504d49992965e43c975276b683152924a5a4bb)
(br 143
(k 8 26 0x2e215eafa8a28ea58535415b41a5690a5a8eca8af9692e24cc9d8822825a5290a691250c9d844a8252c948ab15451cb48a2a823e8296a3912b18618a295649c32892b525a454992186282a38511d21e4b19752da2829d92228a17f505a92da2449d8b4a6658d5d02a4a587312222d4155cb596d2765d460c6a97529a62ccd85790a52cca8914fc51c7494664c3a4649862ce296adb0e282bd8a0aba27694830cc95bc25d33055d4551d2715726613cdb14758d73087252324b3)
(br 157
(k 7 20 0x15e2ae5d8418db2f633aa593f1862cc2cc3509112ca08b694518a5daf2282998b08ab8d2214a197d2a25045cd6d4a41dc9485bb1a1642dc790c636c6a86911221c731292ae4b8328a289f9472e2b089faee6845ec9fa9a53d252d62c2a5861a86316ab96d15711aa08cd8a134248cb694d5d40f6578b30731365b8a59560d6618b0a7e504d52526484e861aee2ba469950ca2d4e9)
(k 8 33 0xa39692e2584a6a9650c9995d17627e3a4c795f34e1e4b38690821ec4f8db11210a1226a9254cc36d870db5ec16228aa08a69864cd3f0d227caf86331616c3989b0f653cae85daf628c6d8af93f24a60d6f2bc2ba655335c40ab2f62c4af8974fca098b1061ec5195e1cc5f89b1b627cb895d21c2be51caf15f4cd63195282282a28972665b54b5cc53ca597349c5049f83b96ebb8a38489463143f8db5ac52c2157316d534629272a218aa18d4a826f52915f156104ba8508a91f40b4a0a9a32a9f9511335842a41d22a4b187b13e575410e928c4896151c348a0abe12eb58558bb234ca8558972c4a694f1b6a28a89410e9514998a20e92ad4301f54d51ca28910d2938d494d2862ecbe8854a46b4bbadaab857cc906a992ab8bead221d310c30b7a9a5cc315292e2296a18a29922c2488a289fae6ba95e2cd23))))
(br 97
(br 106
(k 7 18 0x1cca4a464dc3b8871562623f89b0c922c26c3380f47d10a508b5156111574574a7244a8a4e28c2626489127c1a45796f136bc8a6a3e14710a1f4a894148c9791f13e9489d8a48ee4dc9f87f09136c9996129e25e988a34e44ed71)
(br 90
(k 7 19 0x12f4ecb98525472a24c4a2a86938b1ade28ed48489470fe9f893a6e5044dca395d2de09e93a462922bd3316d2865149b89d9b622c9994d29252ccc95f2829c8a3173276748919115c424e244a09452244441b644a4e1c459a720a14ec770774cc5183b8a327d1f)
(k 8 21 0x579734ec4ec3b84b51465ca32520feb58a29b625e28d4b47c53429c452ec2bc9fb2a11a1dca58822da99851d3b176514b489b9b61632154b0774cc276b994d2d236c349372529c8a5992655272622964cc444a38b6a522aca68c92729393f1754eccaa9e2be214baac210a10a9395f2d253c998a29275cc4cc7f26e0b149cdb175444ca9311464d82d68fa9659cbd9512c228c6d96913653c9989d84494f50c99ac628e2765359b2f22764dcb997d58ca289da722724895149c112a1ae215e1dcb491107224429aa4a5e21453d392ec28e97a6292864949143114a599b26628c224a2846992b1864ae24c44ed950af244584a2af24a523)))
(br 93
(k 7 21 0x16237a8a51c2b86326e4c4d594b22221410a998832ce51cab97526e5bcb726c6d87b1563153b15e28a5345582344e8a71ec3e8a110210a10650caf2acc28d09520911ec5899b3242152f1369d8888a9314173286b6a765ac9c94725e1bc408c932a948978bf1b6444a294327d27)
(br 91
(k 5 11 0x770af36c6486d95618c518b329e15e2cc628a34cc4f931)
(br 143
(k 6 25 0x2244899522261c3b8a324e579492724dcb49434fc4f9970f223c9496b25e52c146a29972d65c4b999311e214bb851ca594d49d430e62cc51d3b1294e429643906276d489da666d8a7)
(k 8 27 0x9194d222354b492924a504bb95f2662a4af10a4c424e4c4588a90be1cc4387d28a519252ee5aca0a9255c9b93b0b69452bcb588f0fa4fc9d84fc6546a94351c4796b0d54a474a4615c8326e244989572ac978970a2821448a4627d470875dc9295e2ac5183d10664c48c9498518a494b593752c9895725e0af52461c418a393128a3124493e144792f2106318438d235a5596b25e28e9d8bc92214b27cad8bf33665c319a90fa4ec4dc9125e8886a48509f3152949c4ec4cc9da4e20cb892e6d8a693b29e52c24e9d92928216a9797318a99899a622f292893a8a1f49fa7201f4af12258c5084548c929292ac4b95725e4ccc9049cb12521a4b88c913e2145093b48c4fcab29c4c4518244348c951c3248714f4dc888a794727c28a919b62929895e4e44b95713108d4cc9f8a34bcb3)))))))
(br 153
(k 5 19 0x28e30c3988d2823546d8b70ea5fc5692929a324b8917256898bb)
(br 149
(k 7 31 0xa58a38164e10d21e45683e9425d862a52142ba8b1226888b510e16a5185d93636c4449b96e1912ec928e716a52c811591ce5b4929374fc44c6509b8b1a964593f17757c549391d20faa789b8ee48c9788d29a5bc9489b1463849d2c235414755ce92b653cb196f2b2284628bb29a36d451130db3a49708894960c6a92528a4e4a893d2de56c6289b14629cac94d186385271134ec55d310db24e8f8bf)
(br 155
(k 7 27 0x48c274928bb84f87b30622e5d89b15a888b124a16a618a94f498866cb19754449f8b529253d590731dc272888c32ee4c4a490a2d6a28b1aba2d245c5da5a22225c2c54b4ec2229c8889764ec648c34bc4442ecc5276949410b69514444295d27632454945292919c227245927)
(br 148
(k 7 32 0x514889732e232585111112629412be4b45f8ab1b62cc45d6f14247ca3850ce12ba534b093d28e2842cd1f156a5870a4628c9d8c310e55c9a86d8a69712ba28ed48225271b612c51c7707b28c49c871922ec5988109b4b42bcb70a315626cc313a2de092129570a256a8a1452bca8a8613a2ae5cc850ee534ce99526a48d6d12d23e21435145296194505a92a2214a189d1540d4a10bb2964d53b14d1d4e90bb31450d111955849ea2615a9f8d5)
(br 151
(k 5 17 0x4ec9716e5ec9387d10e39c5f8db23e5ccad9632fa8b8d5)
(br 137
(br 116
(k 8 26 0x2ecae9612464fca684d4505752ad2d2fa25a5a8a19575b45349a96724e51cbe8552da4084e8d24c425c9f93128e58c519990ea2044fcc324e2dd1f0c911220c488870db61ca385593613e5183489b0ee2a4b71730731b64f8a329693849caf18f52c968f62cc244bb09125a2cc8f9021021ec439632b64fca38579921765594315752cca8abafa23e398b331e4c456d2d14117f22d5f21455c654851362ae938b725a6189d246a28b18af2ae2ea9f92312e49c48c730454b41d4352fa1a45a94213628a5b8c31022bd3b)
(k 8 30 0x2bc13e51c1472bd2750c15e93ade12ec982b0af16cab0e6274a68c315736c5f89b2242bd451aa13e45cb895f2b24b49196d24a5044389b276534a91270af2866344095b2d250415eb7a8e11f4f5a92b25349d92d225110589470ee19c438731522344094516e448c317e26c5988313e5346a95952c2ae6d8b32b42bc504a194f23e3143a86b2962d4919562b45495b29a514a3946117286ac9761b649ccc93129e4ecb88a126a5f45f8b715a51c5794b28a3c8548569121e53f12711e26c6188b27e2fc2a4bb2b263430d471aa2bc6905b8752ecc90aca9628d61))
(k 8 37 0x2729d941292be89d91f4fca7847ce1023d3b30c318870f61d4568db25a5043852313628ca793f2bc36c9713eb784ea9651c5d92702bca193b29e419270de18c4089d14b15b514a197615e2b831aa2849336578f65cc2bc5a87b25a574ba88f0aa6b4cd8b713e3143a9252cce10bb1f4166708ab9764ec9892221c20cb11ce2fc11a9d8a2a722de9694324a28a9892716251c5d9b605ad4b514e12624f43857114556c5154f0b74ec4ed431272aec38e7083166b49732be51dc317328a27a888ab93958c23d4328e52db50b328a20cbd893ac62d266c9ea7653c2bd4317e1625d89da5a39c23d7328ed389382cd4555c8894727acc85995711e28a6d9692ba5d4ad870a5a16f55d3b14e2d6a78e717e3265bcb597b2b61ec9d97611eb985d8db49ca394362ca682cc4e89d8af09b5254509ea8a5b84eb5a13a5a8208a29764f9c239d7d0af1ce27c5f8b3296515231568b9351472726a961)))))))))))
(br 112
(k 1 0 0x0)
(br 113
(k 7 31 0x1274eca589399e9285d923136a787d10e56c9e93712515a5843e8752b62cc9492d2824f49f93730c49c58c4e9868f94308b10450c428ae25e998599924d4136244ad12e2fc5189d42c30c6496e246a288596a09d4645aa622760c6276468b72744989b1164ccad8b52bc42c9992717611c5a9371465145791f24653ca18ad2a45ac97a3a23e33d39057a2224cc5)
(br 133
(br 104
(br 136
(k 6 21 0x1492b21d43d8d524657c4382aa3a28c1583d2b4248ab1592743084a91213a184575230ab0eac48448b2664a58ad2f2528a49592ec30d69)
(br 97
(k 8 22 0x29c5186492b2ba5b4b58a1976584ad29a0d2308a5a5e0e62441dca72621845187d1362acd50612622ec478931365b9470b71464484ac6928e4b4a49311265286a8c911e2b45d9472962baac93a232144494c92924f42b5432824bc3251f09b1a42dd2d0ad4ad9117311203eaf8a330e52c3790a19252523091091214348c92922ec23e4f4b6abe414d393b13523c52c852b45a54d0ad1aa2152f06f08716cb70ad26c16cab08516e448b98232c09220cc42abe07f2246f0612ac2ad6f08925a5854b29428c9d0a51262c24688914e47c558a30b08d20c4951611549285193a13a968829220ad1842d879292274d5644075214d516b24d2358c4b4498538ad354244770b71851d)
(k 8 23 0xae8690be174998ad2962a45d9590fa1aa4d8b714614627e52c3a9790930c2234998a329247d3135428c5d91e1f4294b709b2b47328e0fa1e4a385296e23c568bb64426c5b9120912ac9f88f1264c48713512d2dc1d42dc9b06328c5f8489566443e8a535428c4895a25a448518ad5041f4bb0c28e847549055ade1d4be9932da5cca593f50d2311f1911269d94714948c2b49d2962a41cc872d2564448bb5344ec648bb15a52c2986328669c0c49115d11c4392314651d2f)))
(br 100
(br 106
(k 8 26 0xa912e23c408548e62ac5988b0ab1753b0c627a4292326c3a87d0914c40f262caf9430c64fd3b1664691f0850952ccc311f2323084d8ab25a574428a90c21dc479232745f84bd2d13f47cab89311f0732c29890d2ae5155d12e474548398fa1ec4c48b1c30931865a4a18a90baaf8470b65cc5fa762cc474ab29c1e423ea28af94b4ec4a91d0735249192b30c5595913b2a4ad0548931492b55f1634ec48c6111647c2b43112e1f45385489506c154750c31261e48f9220d248c4b8771524e85384d1662144711f1262cc630851521f43988b15a1744a9560a94eca48b3434d7)
(k 8 32 0x16e0a59361a4b092f27e0de4287706f23c4950d2dcc30c633a3995f04762c5251f13b1362544288b34e224c084294b08f8ee26cb71872be23861a4aab8632b416e2586325c9184d8ad10a48cb306196648811e48a4a6049198923e988a49310b71122b49188d27a25d451311dcc089e93147c2ba618895642b4635ac2ccb988523e24c4488b17648c7b17e12f2d24b43b98622c3d89b29c26c30dad0f648c4a98127e2b4ab08f02dc9d22c2b48f0ad29c9284e9760f24a83590a10a59830956244c30f6a183d9450e624c55895157214a909184b8ee2148f87b12f1cc31830a865689125a24c21a97849a4a54853b02126244349662be2b4919692c215a319566b82ac5b90a6543b92d1261563e8bb12e29c5496b0a218c9a8569362451d))
(br 152
(k 1 0 0x0)
(br 84
(k 8 26 0xb30434bb58c9d94723e24a3b840a560f42cc05043a4a4482ad2b17641459ab228e0d895b222c6918b50d252849933052a7695899a8e48cd50731471666a87d3422ec4eae21562cc9186909524c590a50a32445d85b12e254b88529aa478958bb2dc354156518790ce2043f8c514e234438969332cc2453b2145f85b8b60533548f14909155c770511a425aa18a1aae584869230a32243d84391e33a289261221dc3485d16a4ecbb16125651c869332464d828243a92b5a3a10d086a4a1a43512e2448f8ab13a61c959260eeb78168a54cc59899a962540d829c4d14b02ab025586f10e4ac7305b19c2c69da1a5449789506718755c3790d0a21fc4085307213ca59af3063c8a89632942cc3ca861261bc8f13a6a8529810aa4cc408a711e07c354670b350c4a8792c65a85291225e58c559413064cc8e97110e918428952ecd709187b26c8288523e1ae438a3091234ad)
(k 8 21 0x11d2946a91f18614a30cc595d58c4982ac518934f48f97d052af2618ad36a449691732a21dd0d0b1a7623e9f89fa825d4d492d56427658c8e8bb2945694b5841aa3c89d9414349b0ad143294a89b935226c6a9992761e44ba5615a36e6849e9751635a53b30e2cc4da4a2be27a2baa19472248f8b1a766646a86aad22865e4b395f1266a4b0ab212651c6187316648cc3a1a12b1e52535c28c478ad2c6584ab861b2a32aa58ac8ad1615a53b1414342be4eca54f419cb183214ab58810ad544316664ba93d34e48cb194a6547913615f276529694756d0a5ab25b4ba84a94b2de3545687b1262cd3b3524fc21a389762c2cc851d596244ec612464e808e5194310e5cc5bd230de52c1ec592945388d1662d4c5)))))
(br 142
(k 7 31 0x6796f2c65e488a76504b89aa246a193f0b35449b93128a56494848a7255c5d8b71390b19615d45286927e11158d7d4ec989292b20d22456930e48d2f0a928c176979311aa2bc7905051148c939292b251430d432b655c5b9331924486492f112514355432de28693957272444618b75250d2562b4408d1)
(br 81
(k 7 30 0x8f25e52c2a4489762bcbc96126212b344bc87d494a792311f16e2a4479592c2494c697f2e24a4a38ad0ea1e44bcbb2f25284990215a5588f9272f253c40a2235c2a4c50a94e5051232cc19e2dcac891926514a915e8684444591913656c8f9252565288d16e2b4689120b49394450d266a182ea9192523e2ed0d25a5349a839139414569451ae4c41495b166524948812664649d)
(br 106
(k 7 42 0xa9064828e5495b2be214af282308a508358c2bc7525e598972fe5c4a88870fa2d49c87112335d3b22219248959052a7650c3291947c24488a4e1221223d8970b348d4b0a524e0a9324a887d14a2d49399348c5b93626e1f5310a198628e324938bf4eca89315ac48c8b02a9812a4459a9282544a687d14a4c4b18c32222cc4e56b23e5fc5b9572ad0d15a2743c8811a22b24a52b)
(br 104
(k 7 25 0x23e16e49c14a2b498a562664fd2f11f1366483c94e256b0895b1a2625d847a4e2924bd2308b12324e20ca792f2565689b2ea888428410ad071214a50d64c43e89211f2b48c93729e4c43587d0ad2dcaf0a71192952507124a2bc4d8c915458cc68930d2584918ac9922544d8a72561f49130c292618af129444ab08312654a0a256a1830cab2744ad39)
(br 161
(k 7 36 0x16a21410a49457ae64a4a494d2da5041986b30a174b092f2ea514338a70ea449231522fd0d088a1a5d8c501129393b2be194468a728a504478b32c218697923434dc8872ea624912f24a4a52621765b861a662223c844a5635c408ad)
(br 130
(br 86
(k 7 29 0x25628a8f8be89d1a9634912c2544a49792526195f1661774ad3919e1864e55b06916647d190695044694712b2dc1e45a4914bc09d92255d1f30c979273a653cbca961574ac9c9272c25d8978578f260449d1f09d4ac4294f4cc292a692b2520d28c8a68f25dc2752f0b35143186f0c92ac6797911a9181a58525e5046792511a544b08e217e408234b32a412730d5924a214a5)
(k 8 31 0x32a5a430c27249c9d2a219c2e8a91ce4d94508b0c316e4e86309790d274349790ae49848a6250473a762c24ac998670d20c4458792621943b8f612b2dd4b1ae5d827629a274c321a4d8592dc188491521a4439271ae2443992a2341a44892e24e538bf07b2bc1474ac5d98d2f2544c19292b6429561252144a94525652813326ca90852453b0b635c7389d2cc4bc4bcc30b3274ab87914e2946b9471564ad1f03bab229e4e88f444156959612a219c5488f1662dcad93325e1e47105d9110f247c4590a2744a883067976479022563252304ed112ecc5))
(k 7 31 0x12715214a2d44286529e1ecab8cf30656ca492902d4c310e1a49149c538c526611e49ca917e9d88895e09d4ec2d88522230cb70911868c8ab0c92328f8194549110822fc5b88b2a22bd3b2621332a5192cc16b2c62bc564d72e22151128a5842543aa724886714e174a694f2322dc999128683d8ab10e5042e92f28a1e4629292322a5231022b44e52b)))))))))))
(br 113
(br 131
(k 7 23 0x4e52f2b29d841841ae63d95312312c56d8b35e4dc25e1553316a4b45396727acd85c8569362d8274408f6bd8adac60f25d820c7925c1bc5d94623a4581eca51ac2745e93527a5142745e9251164f5391921ac1bcad18a2a45a8979724dccf15e1022748886d28227a1d45796915a276a8896aca4888513b5145a98619e19e4d8af2fe2ed4b)
(k 8 24 0x8c8a51122e421cc51391761d49d11a204648488b915e8e8e713518a678c310d48c294d11436044e51f2822b4296a898316514359c9d14b176979751062ce2645285da5e4ec47d7508508d1e4528bd524a084ea9a5bd9b1652724ec978bb17a434ca97529ad8828656aa24c4a68cf25e5249c883564294274e72fc4e4869192464dcb394917e8e84e4a590d1022966794d2748e9371d44bc4882c86b2b23a8ba91e59c418a1a3a4e4a68b394330cda843aca146678519474c452d374b446426d2d12f2ec8e94f21a47c9b94929a15eac89691610ebd8a197e1858518a888478a593a11e14a5da5e4f45f8af1910a5444850bd28c678464c33449c88d1923144c91f15a4752503d90d4bcb18a390e33c6494327248c8f8ad18a54837852923464b50479224c545))
(br 131
(br 97
(br 104
(k 8 21 0x57858d3b0f248848a4627246899992091254ab17214e5d8919461395552b0538489469684a992234a29490a32e434911182a184ec4197f5cca89c326648d2f034ac6514aa92b0ea5288299f0479825140ec9481b26a57488aaa9d85b11125e9c88892f50c4bc3a92a28651816c8559c22c608562aa4e44889611a0794ec94a721a4bb1052ac4452b2b408e9d8a50de2ac5788f0ad15e294851295ac458569460ea15a2d8a32ec4a49ba6605b4a53512f15615651a4612f4cd2506f4ac9d)
(br 100
(k 7 15 0x14e3048288d13613929c4acc115648861050c572ac2c92f11e428245052865781364488511a608911e42442bd391025044a8570de48c97a660f25c8ac85508250c5c86923a2048c94112a5682545c8b6244414c12b22a2579430b9122524790820b62bc610ab1224092b2741c41f4412f22e496855a3a25aa095d0c112a415290952044cc9da320912662e45d91d1aa50ca69294ed0d12952581)
(br 96
(k 7 20 0xaf16a1f44492d2462acaa83c846aaa3069797f1162ad111462a24f4c1a562821e56f04292f29cb38571164f49b945356a1882a6a56c5645ca6629286820a56aaa2f4518ab28615c5392f21a1ac1d5a50a31f45c88913a215291111572762bc5e83794e33635a0a266518415234f428c7d25e12f4ed2d0c0a765585595b2924f4ac8bd2c654c28c9b5bc2f4358ab2224ed2b0aa92f4ed0d15b0bd4a48693350d39)
(br 162
(k 2 2 0x2d539)
(br 153
(k 4 11 0x1dc9793d2ce134a192b17a5245289d)
(k 8 37 0x2ae0b193a55cb29532d653ca693f362614b3aa220a2ac564a88b94ed3924a4749782a24aa76634be96526e53c8e97929a494cc92f30a5680d65e5514eca795523a5bc4d92529a5289c9463551115156c2b45290a0ab15e4897a29e2765c91d1aa2145285ca32968276415112aa53cad9912f24f48e9350ba1d49285797a3549110a3684e51110d1729d94d26a4f4c895b0d21e46112d52426e4e4b298327e6143e8cea324746a9252924b4b393d4ecb5a8213b4b48e9531721654453910a5acad91215d23c474b91565f4428d52aa5e49ead208882892a9d95b0ea4896a2762e41acb50fa56ca493524a2249e90222226a9ca5204e89c99e1c44090d3064ecca8791aa474969851395e4aa8bd172488a8a5e139254c894d2aa2ecb54444e54927a0f294a861115d4ad8852d62d4a892523a4d4409493065343e93d0b69222a6aa89b1062de9b8890fa474a693d26a494829495652b))))))
(br 92
(k 6 20 0x1462444595313a0fcb585711a2669d82e99e3242662c64cc8e99e14c444632d634451976276469530de1dc578bd1e45a888933146958c1)
(br 93
(k 7 27 0x6499e4b4a191d0cf25612cbbaa22861431bf2ac86992489490954a44687927e0f6538b511625c5689d06490629c5684b0ae5249493f1a4545330bf294475630662c64da761433245284a92258d6b048956318234349226882953b2d62743589d9552fa4dcb497750c198530a558c244631512045a858c91106a58aca3a2fc20d2f14626d11)
(k 8 26 0xc14149f94d07d20aa08530c15ac16f4e49104e92d2455911652c6796b1022645f85b29a88864a3a23a44496a92099244a311d0b66884892d33234454949294628a884d95517a4b45787b4e43a88101ba32a094b05d16b2541a8590ee5244c8a713625a3e8968821229a94b20a0912bc2bca59491f51912d1224e8828d53048699223a0ee4e4af34413a489053065242a8811821825f8d12964744da221391160426888d244408c5091224a29490910d12bd1d11126c464a909b2826088890d10223c5047d1d4a30af2b616f1362ee4197e0af182418c50af1f468a0a1929e8a32ad290518951024645a811444a28692924a41189b11e17a548590a33444c8c92b40f6232888773124f49d9750d22f4911120ab2452d055a3a549451360ea948b529523))))
(br 150
(k 1 0 0x0)
(br 161
(k 7 34 0x2b22e4a5925125304c1843a925d4c287528a474a685ca52618cf18523a9188e8d615d4452f0c11e4305330c114e2f45d992272324bf43425e234bb96523a2d511192304991022b251c918810c3324948991ae988608a32662449c9522b45952b1c25049e8d1)
(br 130
(br 97
(k 8 37 0x9192b21a0ab4e49f8a88ba89d23c2e88d0f22a2aa9672de1944e55d2f29d94f09d4ac3489d89c97235c9582a97a144c28610f2294710bd12a1e4a31231514646b8b930a5682b52b30a53ca58a3504b4a221f4245330b914a2749e8ad4bc5054523e2562e5311394a413a2ba9a0ee2b4c91112566143e89b26a4f4b493328a1dc8f9412522f46d023d512d247ca795b244a593327a504959312ba1544689b14e534528a31164a44e9450f21f48508c922688528af2724ed25029c9113a53c66cad48c5c935123534bf89b85924628cb1a1a29ea596904db3620c56a664bcd89571693441e41c89d2965e52515513959c558492962748897956426e9c92536252c689591d41565788532444492b0a08895a4d49e9370ea514649754ed1f11f24a5e4468850ea24a9c8bfa9653c94a8211f5049993d26a28c4e87909d534ab89d8bd4e46488528a9589c8ab2b25e494899972256538b799226ca5a62608e1)
(k 8 34 0x111099244948b93125ac9f93326a4f49883d9196045bcb588b21c2657519711117e989730994643e8889169c820c9d182a685288b1bc0f648ab608f44485131514244d11c2272678304bd2a52328c7393b04e4c112a1825f8ad102276a689b2323446b8e10573242d8418bf13635c9a8e11a2324a68988d71223847b2bc3849a8fa222c289e94f232244708a30b65486097a9183309c982384688a911419224454a468694b1ce504bf95647cab9250990e12a62aa35c5e93f27626c438bf18a8893d2b633c5ca72132a38e70f217a4442aa5586b23e1a43b8a718a488889363442b288a6223eae8e717260898a8a4cd2b086823c9115a2fc3e9331365351908d2e49e9251a29d810c3c89d2a2378a88f6294709522324455d05290d0c63452f272444a30ad1a2678e704444e92231473a721f498888972214528811a2324709471255352b12f514bb))
(k 8 36 0x95444444324918bd18a1d48e96359c444bf12e29c3048f0c32d46c464a5e106a886b0ab28c106608b52ca614a79111c4528952b246454452d112e43c80c2a8ea896f26e8c8d71234749788d1828888caca1a4544792aa5ac2329791f15e594628872e4ad9690b50ca2de4287b0ea11d3926a5142bcc924430418297946999570444439864884e4649865a4a88792962fc99982464d514928a5a49b8a714a544ac94b4941722962acc29732924a43caa22fc4695b28c4d8bd15e324314c11aa2d4990a30d54a4a904e96d244ab83c8ee26c2e48f10a2fc9994524a2a2548c92ec122544c09451aa156648d748c5d95724a4e4aca623850d0432a220d53))))))))),
(br 95
(br 90
(br 117
(k 7 21 0xb34a48c93d27249413e9f9761254449d0694bc4f492a3e22a8684f8f629c4484f49f1534649785515e46cb104ba6e2944f8b30a74948f92f40c0ce8883da5e2642748715129425c47d194a42656d11f2ec4bca891f55c1128c8b14dca39b63140d26d96e2064bc868b711b494a911b11147cbd)
(br 102
(k 8 30 0x5d9226994713645c998b9034a5285885ab21e49691503c94f21619c968932422523489713f2424b53727c8d8126949492b2bd9372cc0f2528d629e3f849a862668b80e85d2e51111203aa224f93204fa924a445d8125a535113141a61048393323e50c359372368890b2b222a2480c4791741e4b909093e4cc27d151442ba4f93211e3f8a498a2284444896630842d212062c888885a063883c8930d2484b70931662dc308da09916e9493328627d0d15922a2b28594d272184a9)
(br 157
(br 92
(k 7 26 0x41c9f4443d86915e1a649894a8e4dc99810e5d94729224d5147c13e9092927413e294db4341c45913321a24c990991b40fa4995909e244a993f1062b44c9070ce23c3d8a30d61b63a85d93e6a84f94e1a648486a062ae4dc338a310623c3d87114e2745511103893e90a8614e40d0b0af394534a9)
(br 87
(k 7 23 0x3084b06324c488a54341b8271294848184d83196228c28d53073444948a51aa2444e94e06d24251d192e646ca88a505655c4485521c51d3f08897a1469495114a8385e91923655c9486d2422449f88916429c29d0334c2c4818e21aa2c4568a51322444485f09612234c8722246c3395309b27426c49aae1362747104990e1f45e89d13639830a666d84a48709326c2a87114a2f43d966296162ae9ca126444c5)
(br 82
(k 8 25 0xe24f48c89d0ea24c4894d36c24503091104535ad2c227a0e28f8598d542c36c2cc871465d8328479664888914e2b681a421214a4a290716e29cb895927240c478995242526d8b32064e4a6a7e1952366acbf8a32164f4a28b89664fc711225256503e8625440c5713025d49c94321620e9f85529a244d686da9258890849206194a90caa4229224c652b20b42497a16e162699591460e64d90b272aa88f90317a51c598598b71a64cc539074a427abaa6e464aa8ae93d26e8da22236728588ac919242224a48992368f8cb1264cca395104f3949c84b0891ca564a914f23e428498a993e6a8ac893252bf8214bb2fe2645496620e8189997a12640c428291322243d96128d0d)
(k 8 27 0x2c5951820c23492f0e654c0ea6589e8d22c6a491906122a4cd0d1071c428a4488a16e1cd530a490d2c4d30910672c49906721cdb09113a46c2b87b0e27283887912210e8689911e4f90b0612cc24c5897628c20e0d2aea5221c5190b17627c8aa7e25a36ca909ca2a2b28c858a463149990b15d29d031710573048d9432724644789115240c2450d21421a4e49e9625f4918a31661443890b2ca5e8ad90b1ca5249e92f2a64cc91a9a0730ea9495322a5344791b13a5848c8a710e0b74a4a194d1ca86855c692a61268697725e464a69b69081944702b36cba90b32648c27cd30bb2cc5184a4339b63990313d1665749d04546418d330abaa65e85ea3650d11))))
(br 84
(k 6 27 0x15909c9625448c9612ae434434bb10a46c9082997a2324c82ec8594a15c3f9791122dc168450ba24a6d8cb2364349c9192ca2645ea3e29c308c55148a92d)
(br 162
(br 87
(k 7 21 0x103093434b123e2a25849c9575344392110d2642f56d0cb3541fca51150ba388439662867289994d23e6d881aca1b6434db91f2d656c8d892a5a24a729932ba52c9e9392422cd4709f89b09b1f4908b9544568972723043895d23652c59a520b11324e553206574565b13121e4c088a94d48448890a1a2cc72872a5228eb08869828c897824d472ae1624c95d13d4e45289d09921c48491129214db20e40c5387134c2c4c5)
(br 150
(k 1 0 0x0)
(br 134
(k 5 16 0x6552312116251d2527220e9b8a98a6a3e9991b25e528449212f45351913230430915)
(k 8 30 0x6a94d484266114b88818399262744b89b0921264644536cb117a0843c82e25ea7a26e4bd030830e24e9292929085d89d10b19cb30d32e4a50528730a521c918d316e908949621625649490b46434c5ca9214a1c436936216428bd27c23e354ad85f0e61aa4389b4842e9492b21aa56519266112c0852a8e1b4598bd2ca2084489488512121cb68b72864944309f1c44a49b0a50a40e24843d93e36c5b87f164a386d06da4229cbd17117410e4dd212cc510712524c82ec9086d90a5945982111f1c454c8926e14e5e8b8a7a5649983882f54d485250db10a46c990652525249284b32c2ec9713f604332524db2c448458a3252aa23145451503f94a13e6990b2b2464b2854d1926e42c978b324a2249f93340c6291529226c2cc8a93213e588cb24409356ca39192a25e45b89b0a22245391529240d215843088598212928e54d6f2d628c9191b26652cae86124a2c4e5))))
(br 144
(k 1 0 0x0)
(br 91
(k 1 0 0x0)
(br 109
(k 7 24 0x850a51622741c4870ce578ad12d172b08c10931728884654f2442e48c8a54342b4368552c2244888d51d42324997a2a28a83d8b90af2321fc9309d224244b10934dc8386722a4c80615449693d0ea1eca9a524cd4f23214444975093304488bd1624556302690725e5d93e25c24c8884451717215c1d49313ea788b8b90dc126948b111286886a3222215d1507521c434bd09d19c8389714a4d8c5)
(k 8 27 0x125041cbb44440d0b13220c8b97707358c45c930f64f85501ed192f4a493f2862744651722a2cc53d4b1534a4af0b934c46cc50355191125244c8a553c5e8911822064fada09325254c5c83dab223251894966a78d30d632c5d96b14a1444892313e8681c44e9792de2ec8a96508a0ae3195153c8585ea664bc9184f15929a4f84990d0932bc8da522cc21a2ccb294d2460b1435290bd4454f057a9e8a8a485605c698bb09e4fd470bd14d2c4888752464bc4f8c513a42c6720e25c4448709fa22529361621264d96d18a4644884f0ea46c4b87b17a27ce5)))))))))
(br 139
(br 102
(br 100
(k 6 15 0x56859c770af40c9d10326c730e50ee51c2d82b8d61b423d5b26649892a1a13ab583994b04da2ab6a5214a1264d9661360865c93f2665d49b8204936045b8590da2525995342c2cd1b)
(br 82
(br 134
(k 2 3 0x29240933)
(k 8 28 0x2163b842d292040c8989525244747111d5a44c43152904389f4a49d2a625272852529484314a90c51c409493a3c9a54c44c9ad30a2a4a49692b26642488f1ca64434953594450a488a2cc2ccc515222472a36055c810921643298d4a43aa625d48e89ea42288479224e41dc4c9292b651c1083b8d20a43d8b313e1d42bc4089131a62a2202ca7a266408a92ba9b892b5a54c2669bab24bc0994dd310ca8588daaa2168e99104ea6e4942044993d42d6909b126a484dcc54e4204205492a6be84ea420d60aea162dc792da1a449511274124c50c55241fcaf06b34c27485a421264c8659ca2249ca521b85953d2b224c8e8a7842cb30e63c851132082474814a427a9492f2f61cd530c52529c827c8112654c1acd30f61cc90854adaa48819314cc0ee4b89f0f61a4578650e61c4488a92924cc499962163149887f29224c99a8612532e988750f615d5b4813022ea599431a62224f8a9093474a49214dc53))
(br 76
(k 7 31 0x1d428642c9f1024e9490da0a3881274369492ca474358ee4ccd332c288910e254c0eea79112dc568b907946c3088590e15e4785b881a164d84d8fe0ea3d8409120ee2b44b87913a16eae94310a26c1d4474b717212e42891222408af24c1362b8498f2274c504d0cb45442d252a44a50d)
(br 134
(k 5 15 0x69a522745b88e94b304999470fa1843f8b32da2bc54943)
(br 91
(k 7 21 0x1210b9444269492b24e425d1d2661a45985b2ca09316c1ac730d321cc58398e5112314308b30b62744b98b26d2909312c53c4cc9d2b23044496323aa98a914b1dc48426c4e9110fa27a568894a45493124a968a4839a66314a78c12420963151d1529b8a384754f0ecd393726685827d110a58e60892754f4a48e86d152564cb)
(k 8 29 0x59a16304b29491a69484a51b14b28e266aca165684dcad44416b2e5292f6224489332ea5948e90b0b61b43f86313a4d84e933216a1823a42d551d44e97104a0d4969110ca2929b9652ba166228204b926e92a9a2222e5031292fa578949ca08da3a1749c87530651ca694308152c1b44285d27251ca1892a965784888608a26ca394d11cb197725e40c4387f2cc3b8892f65ac8598a1023e84c4b68d30d252c3d8a7a5a26c4c44da4a889632b22246092f2720cb42c53c9318a4549c9310e68e8455111f453485a4206b445230c508134c6587b0d60d32350b12e126c89c50d368425a4d83b92610a6990b1491393146591a25cc114f0d355c9c92d27426c53c659a69186290b1f41ac9689b444304274d35643023022494d12e1ccaa9024e56d09d13642c22a4210b594ad0811ca26e9086d24a44a5214b4544549b09b42c729724f88e92d21632ca9))))))
(br 142
(br 114
(k 5 17 0x9993d2ae528574644f4b19022dc214b90a52a49f92517a2c42dcc514f4b45b50d)
(br 105
(k 7 21 0x859491965842a90d25e2e44d8314a90cb4f49796326660860b261720ee588a51aa43426c9f1529c89e8b49623688589c89b1325848d8a524d7508518aab84ccb11265785786d98a24d2d0a71cc4e52108504993127e46c998b926c859550fe2dc588ad304399214a44f42923ba9e4fcd593908566c9789315e1266d93328632d15)
(k 8 25 0x272234b38ad29629c3694f24c27826c5b15c2b4db09210a4b97518155446ca909b0ee8a82c47705736c7d28613e5b89e8428530f22343e88313d10e4c43e93729e6d84894e2244f98a0ee5484996e2ea8c88a8b494b2a6464a190a4dcbaa160f69982dd1510e1d469dab1121ec5696b1b652c3e81b9623028d8a991b2a44653304d93e52c24d1511212c54a162d89b95532c8104092e1d442c852665c8b2a1a15b29eb685891554c50cb913346c868c10b921a46454b121666a84d8b12723052909c84b1522e23296629c9996b2a618c3b89b17a354a18beab61268a92d314af)))
(br 152
(br 94
(k 4 10 0x2724f4b687326657896a32444858b9)
(br 136
(k 7 22 0x40c4f4db454c493f24a2aabd9192ca16727e8a84fd155cc919432ae6985790a143454b313e0aba52698b31622e4ad94a15e6286984cca39a64eaea115274a393f5a4584ae8b924423d2d0b312927e69a362f650c8c92d1724b937)
(br 114
(k 6 19 0x8a87b28648c468b729a588a5022a23c159362149308548c3b8cb27e4cc8daf69492119214ab688d98a29e50d19)
(br 105
(k 8 32 0x13a09d04ea6ea6969574c1971316604a527248c9f9432aa24aa38a6ac255c19652a422ba4d8b0a7a0c229e3b8853542c4c115d4cca48b2848a4a9682d66a8ee4cc3d8999b65784e8d51cc4f48597209958426c4996506593a5787b09918c4fab21745b8b091a15e4fc659aa13285a2a1234946a95746c266a38b393f17355cc0933292ae88ab1604336cab9812d652485a9e1264f8408850ee1ccc094932c28e8a89f18a5f4b294f27e5349e9821965943b9494dd29)
(k 8 27 0xb897d15e2f642d2931636c3b86099609b305030e623c2445cada09d32543454149166574b6875455292142754d232016c810da5b4ae93f11e29c4f87745411a4d90a94975272232a684d992628578629152743aaca09d2868a8b92324c8818772722e46d9210a6afaa1a4a0389b6244aa94d29e5acbd925242469430db464d509491a1ec9287f2b624ca18c520636ca508a8cb2ae2dc4f939316574359190c226c5393a4848585d1021cc6093316216516e1dcbd943454ca90b14e5f4286b29325b44cd5d3025a45c94d242315612a4152304a79332465ac648c558453d1932a53492a5a25a4953705496d1824e49695e4851b)))))
(br 144
(k 1 0 0x0)
(br 96
(k 5 19 0x930e51a6a79490e52dc4f85654942c65a522c4ba92d18a59448919119324a1937)
(k 8 26 0xbd3944285e84d93a092ab6a98b91aa5844f4588cb2729487b1032ba232a58e527e1ec7722a252a48bd12d2921369c93f4341151b5252ca51c728bd2c2a189489d1aa6d85ea36a7862429654c5ca7aae8ad2d2a79470c54fc3151b17a524455432668895e2dc4444644f4444c54b4c995521a5345853f206144a589ea7250c91a9e25c4648894a13253ca69752ca2b46a87f0994b46291914a48937119252b1ada42c0ee2baa389b1261626d8854944f51515a31425246cc0aba1ec6a82d29293a1d4b109e9b662c9193945436d771155b49990b2e422a5cac65844a48a8a99364e44289152424a9ca6e13953c3194a24aa184890312936d190b10a796257a1a27c729a60e50f61cd592962345b90b2da46c919710c256ca69250d22f45650326e25c8117109c96250c6596127ea395b10a2f48c85898a2049192f26e42c998e5139294a9))))))
(br 146
(br 62
(br 117
(k 6 23 0xa88888bd98a4c4c894f1965244ba9a5f44497913215e9496f23e1b68e8524a951c3146d09929c444a1a422a286915)
(br 152
(k 8 31 0x11b2ca152a88631021d4ba9151652ba1d434975222324a891b1024e92d0a49232a54509689f2752109d242668a78b899a1b43b93325a42ca594525e51ca69512b257449a6e27e6a8a28a28c228aa88d52365e8498274610e6578691961fca48bd2221a63b98115d152514b92ea15e59ca49110ea2044fa2a17117a5fd4526c294648bd22a9086a92113a172548a88c92465c5450e669c545375dc4548d05ca3e5b85d8a93142ec970af4b48d91d36c4ccae94f1021b43a88710a5d49688d2724844c82754d22abe81c4588691021d4a586d2e2264c79a72a24545493a85885ad629a4d84e99225e31599054a165c8978b92bc2bcbd081040afaae94917a21496a2213a594a49591925ac9786122a6682ed2f1b625e6996b2964fc29d4312e2169b8d2ab626ea8885a664554516512f545050a293a5f52340c0d48c936d5d1326b43faa2204628cd09f1dc5188d16e42d290b71292e4e5)
(br 142
(k 6 21 0x47caca1a0ba19628a57962594096698ee0e4918b72a424d750992142145105b9523885b8f24a4408db2322f4126c08852665d45794f17272911)
(br 114
(k 2 2 0x40959)
(br 94
(k 6 27 0x54c5c92f2bc968512222dc4b9210d287703e24c5192d0f21245ccb594b126465212b618429836d711b46a828ab21aa19c711674bc19d432bc9b8b908c95e2943f92e2dc9190b5144fc81)
(br 102
(k 6 21 0x5d8b904090e30218ab8a6e58ca4857ace132318d2a8a8186d12e51c445291112dc6050d11132440c612722b21b4710b8a061fc628cf16e1849f9492a458d21)
(br 64
(k 5 21 0x4e97651c6d8b718a464a52364846a8c95142a9291264442ed150c211a4892d)
(k 8 29 0x52834c2b26583f1064cc829652962b64bc8297d29620d3f2c628aa48a2a3629caf23254893049a1a4fc6a9291b44343388716e1a449936106279621445142e92215e0772bc9b8612ea574968930af2ec699151325888d0a528c14a549361365384f12e13910e48ca90aa414648491aa11c2b8972ba13c468e22444bc6d40c34c5d82743b845551302464338368c21a63b864a5aa29622523888512921c2c4528a2234af26e23e5b89736c1fca18310aa18440c69232144388699432243d8850da2dc47ca90a526c2a50b07b2448aa4220a36d1117306a9031dc40d230ba51c828a534c3553907b50c578589b61a61c8354d31542646d8e22b226e6da221929089711f22a5b85b8d328c1a48d0a52a4b91750bb2e4a484692205d91f23242ca50db40d452ca414468992a42e4510bb4441765290b4840932061aca52961ec4c9295142891512e1c448ac619e4d8ac90a4b49f))))))))
(br 48
(br 140
(k 6 23 0xf6355210ba1b4a78752164bc46899252594d68214948eb1b6578c51621b42e88d0aa42c9794d0b13549bb52114514a910260472911)
(br 117
(k 5 18 0x669290da434a490315e47c5d8a70fe2149787b2a23145c899)
(br 152
(k 7 26 0x549762fa1372a42455d25a5949197b5350335a28e9f9626642d254a0a5244144097246c2c4274af0ea9482bd291b4292a689d1292bcb30579b640c34c9126e8884b48a9650af34c9c93728a6d90b286314538a31226a8629510ea684ba9052223542bd3925a5949b91b2f44449499a06596e5445c8b124659c3587b4a41a429a9656cba8aea8a46c489ca1022f45d91b0599152bcd517233521)
(k 8 25 0xe5058972a892310d10e698c521654c5b8a8a8a1452166aa06206b282bcb132428a1b5512fa3241b5692ca4e42c5531c45446a8a79725e8a895328a1895442981519e23428a9a0e4918b72a4244649663025a4810b906595ea88cf1aa1c4548b710239485a421812a46994d26e4a44e9530b940c5b8814141262a4a9903234868c915e27421690a8a11a388992ca6686484348d97d2425790b246a29393023545354f0d52ee2c4b78992665aca78a31022a2a99232168186a9a621a548a98cd24624c5b8752ee604be96f1aa4356501f394515290a94145eb22099334a496f16e4dc3352917a5451105794551c9b99110e0b12ee578579aa2744692f206534919531521726996520a28a51ca595d24654cc08a917a1d4d688d29a414b2ac629e9baa21524b8698d213a5b881222314db))))
(br 41
(br 117
(k 7 21 0x5d84093a25ca694a25e535032221b4445210bb2cc4891d0a529c5a43b8a72a44dd1904ea225b816e6d85523e58c3a891274a894325e1ec8191d10a29c5da7a06906623cb790316e65c594a9294ad822a3e2142b87525e29cc50db2e42e515)
(br 114
(k 6 28 0x10224c8d2b64cc9e83121a1c4b73345394728a23e548b925a082a488eab219aa19191493142e4bd11d1444c43151d244a882448d15257921)
(br 102
(k 8 26 0xa910b604468bb15e27440d7108188d21cb30b332440d112622162a521081aee238409721b421c2190b17624c5dc8193a4f8c392122240c26cb919c126819312421528e911192314570b312e42d290b32162924c48888d27a23c99a064fc54d4b0bb27c177204b34a41cc5d8935ec5ccb911f4846585492e34c7711f2428d8a4885a06444b591b24625c65885a3e2869f92169c5dc455431a624c48d1f43413e2a4ac91f2de4b83ba1a4a48198765c099126ac88d1922d22051129a50d0323a23e44459a7e13f58cbb99e05ca16818bb9769984f88195942d3d0b31b424cb8a1a102949214dc23a9b9530a951428aa6a4210288840936136628549720da9489687f13a5984792124c53c98a1613a24c90965434b7)
(br 105
(k 7 20 0x15e26e2bd0318714e524279722a2274544a78a26d8578914744745385d90b0da2653727c474524b94345145c96e0a713e6a9790a2454ad8cf17226c5493d4844751109b9452a4258cb0f61b44d947046952314db147244444b909f2dc2dc7f21626e5d85c94e2d64e4968b91375448889b0b92ec6284ca2a36ca2a0614a13a6a90348531)
(br 91
(k 1 0 0x0)
(br 93
(k 8 29 0x5354f1dc12e528ac9191dc318750c95442396509b0498972d22e4bd9712725287f27e26d7709f29c3252f4c40a742d4f26e4643188f1365bc968c54444c4a88814145dc5c9aa818628e603ba5e4dcb5a629085c8c51b40850fe52aee29c5c86d2bc4dca284e95315e5248d94a4644d95b0af25ca18cf34e5984e92d2ea46ca991123222211e1ec498d52365794326e33cb351c5943a9510ee0c6a79052528682a88515e1b43f88f28a28e628812326d88294524254cac8db0ae29a5c8af08a29ca90a50598935146d9372722bc86975136bb89714e4451d)
(k 8 23 0x47c2e43589113669c4f99742cbc8a798a4542e4a711a5948281b69e9532749788aab65acbd886a5213a9984c44a54f36c6591522254d1f094a96628a792646c4d84e9392a6524988ada8a2a2a58c48db45446c1ed452b2454a907f0a9a9e5992216688855531484514544db1962444e9214642a2a7a1aa3856ca79b61b45e8772e45dc3ba3a13a5148d87b23a26c5c92e18a53ca293f0a921c8194b50c172294bd11a264968d52524544e8cb0bd18c488a7a1a13117218c8697a54886a3a2428894e578598a51b648537)))))))
(br 83
(k 8 40 0x31e368450e6154b102454529e1ccae84b0d233ca389327269857a2a3548294d11a4a442ca32e43c857992484628484a688d2bc8592f246414ac97a17226c970d313c23463048a064e8b705e95e46c279372522c46a8b913a52821c771aa26c3d8632ec18a20ca50d62245888d1324a45e90527c0c6484a519e24c6489911a2dc6289493e2c43392d17a58c8102428d9592f49794d2ca414a78870b1434af11a27c1c8b724640c40c4c9224dc4e88117654853c8c8ee18c4092d1a64851109495e7281925da420b910b09b17d7d15cc792f09f58c2ec871261ccd39051672c407ca51451451b43b89f34d0306b09f2ec2eca92d62066587b096196a79634dc2a4bd09793a28aa88a91622bab295e46c9489489d11a728409aa988728729432322dcb793910e2e43a86919624cb126e4a46a82c4d31ca8685bb421a6c88b99022942a4bb0e52f459462a624451d08694a40c8e84ca224a4eb)
(br 156
(k 1 0 0x0)
(br 76
(br 94
(k 5 22 0x1470b15149790d1aa54c8191127a5788504995e4b8498be1469b88919e42c514c50d24745b8b9)
(br 117
(k 5 19 0x8882752916e528a310a2044889b19a2e4548752861b48e850d654348a903)
(br 102
(k 7 22 0x1522224f843a3e10234d0b11251c4fccf13f2dc498af0a29590725490b19e444a519233207166448ab21522296f10327c448850192345657918758c575a11921e4b493a052aca2b28891f10e8189b9022dc8a9472923245789b2461b48ea620d626d2904f93a4549494910233cb914946c29e4748d9a125a33cac90247cb28771122a50d)
(k 8 31 0xad93a262216a289b09110a1d429e698ee5c8971662625241c4b90d53144691915e26ca340c5146984c4d51722146283693a8a8b736c1226a93710a48c5b96519244451a5a0b91a65ec6d18a2143c8b70a1a6216e5c8988989462e44b977232818698872c49d10312906da52578b74c4b786d9722064d858da719653c8196f4542755316f1b6a4aa215e15ec885795316e51c5292934c65a8a15e54d2d5740712c4428771222342b94b06d0a2234489961ec5995e1ac5b8cf26e13a33ca518a2b285852a461bf40c6791525a4fc58857122524cc9810af5c5650269a62bc870b10af23c9b1035bc4b4a98a3a8a8d85791b14a3149b898aa2829521222a42f89b27c2c43f8751121a43189713a2a42c54519e4a4c88b714a1450d1490a92bc5b96729625c519912ea24c888b347426c4e9191124fc9697b28631481))))
(br 117
(k 7 21 0xa9a0652497834a8e32c8f8a68db0aa0e4868a693aa888508950c3d8449521528e88fa222ca444948a19660aa628690da2741dca319a23c8e9764f43a8544a92324f49f0db24227c9b943302514989632a228ca487121a2a48e96e454294b9)
(br 102
(k 8 25 0x15c7287715e33c5b8a691f17642c679b13222742955911f196949151262527292d20424c4cc9791d294b595908596694881ad251c4fccf16e3942cc52a3626e2d2b28af2a496894a8a1028aa6227e474b9081ab211e949651a41312750316e2bc4d9922521262945b96f0d25e4c52b254c5109d103234262a694a4dcbca4220627e6289d2525744ccb916e614a394905ca7e8a89fa5a13e3142887122a234a587b0b342c5c8c90d6a982753729259d6f10305c8625a42493aac9214440c92524094315e18cb28d35c50d)
(br 92
(k 7 21 0x13136c2ec274a29b66986d9590ea389711811b6368274db214a181d4b14342ed0b13129440c8106aa0634ca30bb2164f89896e0b126ce50852065e82f55111a204a791513a548a38a929a3544086aa1629442c69a7a27a349114842a51d)
(br 114
(k 4 13 0x2324da525bc3d89f15246c869370af51428921)
(br 91
(k 5 19 0x1b65649e8692de28c8887f10e0f48e94921a13a908930ee1b496915)
(br 87
(k 8 27 0x21c98a7e5f4a923629e224db292234b1131414948c90d21aa3c85498a2cc56423c54d1b147194b11474cc2eca98b311a4c43291b544b283d294041106235510a9564a5931146a393d1aa24cbd0b114a1e477069a3e2a44d88d22a1b65d929214868534b12ca1548d9051aa4a421d592a624c3c8850d210e81877049434648369311312a419c5488224c648850f2a888198a2245993a0f62f49894b2f24f4349151aa1766492f2f690833833a063146a89d1362348284e8932423553132e3245994717aa182743b929574a88db17a48496a221435151d)
(k 7 21 0x2622144689d2422f4ae9472a41e44e8b10a59621c465952354648510ae19ca38c3a4229a9885297aa286d8338870872c44690519654821d312741b698a8e44486813e4188f9b6444a54845151d0ee6988e826e98aa222419d0b176474a915165cae8d786d9764452118a464bd86da8ebb82049d18a8a8464a890d17a234888d32424c43389b28e3142eca9294a302eca5274c08bd16619c2943390a3492d)))))))))))))
(br 83
(br 114
(k 7 18 0xa597b0a94ec24454c1cd1d11a0789d94d2b25149d1532041ccbd0732c4474a909889662b1e1291cc18ca527c50c46849a1a2f4258cb14a2bc4e9361268d8eb09f09f2a4b90a90b914b2049308d28c4e86594a3acb717b23a54d4f)
(br 129
(br 117
(k 5 10 0x1650a554ca490d2aa5ac9c93109f17a4f49894f5342f511)
(br 92
(k 6 22 0xa888d15e4dc8f86b0871cc4bc8f9226983ba723245287909b2f44ec4d93a25c42cd393909b544a312f14a434bb04927c2168a89f3040c2455052a4444a99232aa5149789f36e29521)
(br 152
(k 7 25 0x4dd0561c3c81028c97f092524bb31625cb492f29429ab09364f44ed551872bc0bd46452a9a324c794925e5c54514d30e574cb98d2ea55442875272544b28af0488bb42ca193a55c9d98b2b2b58a28c399d2aa24d4d17a4f44696126e908a795123e2ed2314d2ca4f4a7a5a2ca4dc969612769985749d44426c4bcb286d1a61fc3188d20a2a4cc87d2aa4e82bd111364c8731620f24993312f51515)
(k 8 30 0xc6ac89321a1a43c88d192264a78870fe2745d9364445149112e1626082b9465ac3b8cb14f02e9620c6649365ec4ec2bab621a158332d60e66588aa0a2761384893a25a1324ea222769083989321c4151f14a03353c15d0d1525d95e1360969a628c4c8691762342752f26c5a521049936465330a792126c9119209d3b19647c810918a506993611c810f221a968bd09b244a6a76274658054814648f9212224f88893b52c2441769d8993061fc548a323e58c811260994ec8fa1a15221c731ac27461c4bcd3294db96b126444cb94b29e1768f8cbac2858c38a2a16414998aea5e48537))))
(br 134
(k 8 30 0x8f8948a9304a59752c64b4a891527c4749308619c6788a9621224b9591aa3244c8244bb2745447f0932dc468499461522dc3051d2b25445888d2e41025295d1365e4b288ea5233c3a88d0a55444e42451d2c453c610814842c4d50c14b42944f93a2ba5a4245390614842152907727426682929304b909d18c23a3b88519e23a2a92125a548564b90813551534c2243f8b10912346982643b88d04e8a8850aa16204e489aa41423224d153242ec5c53328e192948795843249d1b42c46498213628e589522663051d0554b11261e442a8a0981f4455451261744b8492c4608469aa1a42a5050f21544e91d18c2743c8852524cca506a86a91a46cbc8851529d91d126295212bc1844292f2e227651d212f423ea393916e4844d89f0b754447553176454eb)
(br 96
(k 5 20 0x4843a9372362743e85c90b1450aa47c4991529e31453c7d27a8e9592324088a922296649051623ac57933)
(br 144
(k 8 33 0x2746589331a5542795309a6a87522a27c810f2699190fe18c5b818c41a7629617613a25a8a1eccb0fe13e8f813e4e90219c3d8258d3236634c38550fe349510ea5253104bc439021a50b0fe2447709124c4a48512f25c2d65d9725281aa5fd3b2924b46595534c5b86312e215791910f633c3994614a4dca18b923e758528a98bb4ec2745c93e2762a89d90a4dc969554442042044894a8e85c99210b1a65c8671461ec3f897196172488c9126214758da13a5149786d0ea27c6791d12e24c488c922427c6a80d9724681a5244969892aa9893d16e4a4528550ea5e41cd1d22a444d310e25c27ceb1925685d4eb1464dc8d92314a1cc8c8b70eb26c4988d13e4bc4492d2a23549d97a2762a618d4514d5541cca504e0d26a8eb23a4bcaf14d22a2d65754510a3aca9)
(k 7 29 0xacaa63544b4a9a362a254c850731848e81cc9189b17a162ac8398ba15ea38b722a23a1228f88711d454999025493d034ccb0f625c8da3a9684090527a4546487328c4b457854a364553152446d110888e652813b34d152e25e4488a50ea4f458951524889724a4594a989914a4dc2f54910e4648a9293ac5d81361a6122c09992c252c9c92d0bb4c51d07358c1886713154415c9d9322c46588d17aa48eb1052e4a92324a44991114a4f89d))))))
(br 76
(br 117
(k 7 20 0xb711913a869672a628a9f89b2861364f8a90a52cc8d84fa220b12a48d97513652cb09552868e89b8ae9434ec47488a3e51c3aa1623a435150db4bc47ca389fa524753105649d31e1e4188ad27632c2e8db112205372621d4868b125e8188590d1625748893b165194bd)
(br 102
(k 8 36 0x26c8596b0c50455712ca42c288712ce28c8f98a32c579230cb1235c47f2a48d82e91b4c42059116b5843151106a1464dc9889b1963a8890a933c5c8934744b48395310e4dc4997b2165e5031032925d44d8af18a41c4b9470da46caa9454cc0914753f2e22a45c4274a791f25a206d699920424459091a06a496910723e5483a8e21522745ca6613e6b4b89490812a4b4a62266262549693021b4354541a68e8a95ad5909d051a7e4089b26648c9796f1114b4a291b15e2e485026a3a23e478cf1262743487b25e5285150b32412325eaca2a2949991b2ca47c8e8518c286833c98a5a2e48591f28e5849b95528a46c628a925e152a4aba01366790b0ea235812960831464298a27425c191964353f32a08aae836ac20ae6656509b1449f2aa2949985bb6210616c3183511a5945b9110f621a3a9952aa2b44987f15e314528f218529)
(br 105
(k 8 27 0x2044890509e2dcac88f0f20d62625149b11f2462f28592f17d4c4515592c21455949d95324632d6b1454cc13e47cb292f27612cc54b429ea4a2a16e28a3291b33d1d2ce23654d5d13f28e46c468872bca905796b2c50323215d4b51110315e568214874a433c819aa18a40c20aa7a3e5748c8891aa1d4498cf0814f48892929422a408a29225c82bc51d3b4fc4492314f2942049f0d627665881a221371dcb9081a22464b78b920e2dc679472a64dc99ad646c9493a12220e4e88125e1e4275290c22dc4f89b1522b22b51513b4b40654ed152c4274ae95711a4bc3393718a27c588a909d294294829222dc96a6200ee4e87a948165654544551907721446c912bc4090726e2625289f3542049882748aa62aea220979a711d151624c420e47cccaf64c45786d10e4bca293a26691898ad64dc2e8a2a9e22a338912e4db)
(br 78
(k 8 37 0xee519110fe23c4b92325e32c2cca38548b328e15282a6247c9d95323220651822a0e578598d613b2bc9304b9524188c859d1522242c9b9232f64645287f286818ae98a1d4839220d50184d522a1143ea525dc8195711a4149d94708a90511a988da5c419d1f112215510b2ada8889da5a22aa289988fa0a5485dd5153c4995e4dc838c516e6d86d896a32414658d20829521fc628b70d26d86d9264a43590b11243851c9d8912964cc42865a0a324948a52bca788711a5ac8d83496628a6d86b1060c2518b74344bc4890229e4f81c45795d1dc3589f25e46c949431b6234b9)
(br 92
(k 4 15 0x262a895d26e47c8690515e46c948db11a4745b8bd)
(br 75
(k 5 17 0x17a40c6d8770ca23c24c711521b63d88d23a126448cb2bc2bca50a528c1d481)
(br 134
(k 7 31 0x1050d21052a45993b0da234328d52445e84ed590d20d43089315940c5951f29646c4697d17a35447d0515136c1aaa3a322b2979621b64ec9986d936a982328a9622157108aaa2948a89125787514a1628e8588a22045b8cf)
(k 8 26 0x1992e24c447c910ae234a184896220a5482fe9989b2ae59cdb0ca24ca885728653d1512d12d2a49996726247c859230a914f28ab3a0a0fe40840aae1362bca314f4dc48c464a9294464968815ac2bd1140c1074ccaba2a48c96883a8e27c3b8579962dc4386b10615eb59791154449b88aa522065989792929447c4ed152964b48889f152234a98d52364a4a34fc2f454a3a23a2a28d84cc8f95e50c2bc1fd155e46790b16e315452de5844756b0b590b16e4bd054c44c4810a918a28ca511f4dc45481a2231296858a52a48515310b1131023e54a2a465892c5450911528d92910a28c598194db0b21b43487b28615c8392611e8188195a0b30da0fe6da2a514469aa206a98415452f4af08f1aa5284d90227d5d))))))))
(br 89
(k 1 0 0x0)
(br 62
(br 167
(br 114
(k 6 17 0x2ba7e2e4518934a457959152464152245a3474474bd04d93f2944985b15e28c5eace1961384e8af28e4b424c271722a44c4b722abd8a89191d617a628ee1463ac8e89115e30553)
(br 134
(k 7 20 0xb14eca591b0811622446a8572ec9b842a3223627269a3a152604a8aca1332c56111f13a2c4a88853044745b93628a2c46089117aa38a3a5a14a4146a88d16e2e52909495311a27c48a763551505d1b60ae4e8c911550c6983b8ce28c6a83d97220a468b3a0628e4eca6919266474a29521625e8448931b64e4a50c9162304294a90bb5fc5c88d12d34c1aa5da2a4395e23e758a18244c9204cd)
(br 129
(k 7 19 0x4645351f08c9628a8c3a863549c8888ce5bc2725dd152923146aa7627247c989110fe314b7b4e0874ed5108a94d276989111468283b814d314ec9696f2b626d9710513b45496a4616547c56cb58bb2965346693b48c4c49da3218a4651155c1621152c49d14a27c595451922e44550517a9888fa92858196a2aee36c5d8c125a4ecdf83b97245428c3f13623c498cd286998216ae9392a24b5311965cc6095312d3345c86d9d641537)
(k 8 29 0xa516742c6a8bd17222458843a862ae3888d1369f83b9a627ea99051961ec9f09b1221844487f20a4743d8d51922c45288719c8c9470630f615c09c931625782445294319634c2d84b0c623c9996721626c138870c29f9020cb274a88610da4e48a84b0b628c8291910e1fc498b123a294b709f25275825a629391aa5645287117252c9d89311a2dc9f216574a894528e4cc8d9052323ad3718226247ca996b27255c9b91b2462b654cac88d23e42c1629f9232c28aa3a28e308bd0b10770ce4c4d30fe5645c9374142c4b713f23a454b09120af4542950527447c5251d53416e5851d4b48c95218a30454854a5a2524d93b11a2ae888eb0b134c2668f9292c24444f8c512951d0514518a414758d323a988b285498a604a395111a5144b5111d6415370c12dc514a89112ca4a42292d276214574c513e0872a4a50c11529b8a8ae23ac21c5793326c5b8d5464db))))
(br 153
(br 114
(k 5 14 0xb28a327e5652923627e8ea624ec868a58c151416e9499a21a488bd)
(br 129
(k 7 18 0x29231e9d88a8a893b1368c94309742c91a8a5344ec91a2204daee9da5a2329b8a885491542c455111824b42c288a9a0ee9193b4c43244093b1726dccb94d30e5646096125a41d2f1492ba4b43398722a32cb389dada47ca189da3215e2b89726e2e50d111137324cd)
(k 8 32 0x5c91d27223a0cba921dcbf91f23a28d3b2a22946511a5b45c8a89392ba6989cb6e60c8d8970c14dcb39430af1fd0d11d22a9681891d46458427631a5286d0a5414a906d24c5b8c521648c414812c4434b9069a0a9c959058a1a1c46088118a2ceb0a3a3242a458a320b14352d02bd5923242cb10a228c9189312e2dc8ea2a35494a8a44420a8a8aca3a584ae91b232535310d323e5249688910a2344884748c85d27e2243888d0a648a6e11a5486711f1262eca50530fe578a48bb25c4b547039a6e58c5791d0af13a474628a919ca38a28ee1195145f59c5142bd470ea204468c918a474db87f25a4ec5b825caf56c5293613a24c948a92b626c1ec4d89359c28a4da8e1729b85492e6085796716e15ea28a923a659b61195148e9311aa1845c858a1a444bd05b965434cd)))
(br 117
(k 5 19 0x28a8c84ea421762742953f0fe4dc8c8cb4a4488551294545c8cd0b12a42a4c52722425e88aa6214d2950d)
(br 140
(k 6 25 0x9ba9a52ca8825a865b4b1a0624269829551136ac91b1034e4a38db1212a48a8a691a18a9782bd312f4868e52a61313949b95b25e534a3953176234858c54a496911)
(br 102
(k 5 15 0x274908610e25245c8c91313944892d10b242818484c90ca86855069176628a9)
(br 177
(k 7 29 0x9093f0ee1a44689f1b6204b396d16e11f484d30fe1622a52f11533c47cc917a42c6288a9362a28288a9055845149094718a69cc596f0fe5844ed5952414a698af2ce65c8f8971922f4858a4a9a28c5ba6225e47ca990528e9b8e514921a56c9b8813161b48383f9b6484a296d216315290e526242d1b0589612425353b2522f52d)
(br 152
(k 7 25 0x2ca2b20772c4af2a259434c8128a2ce55c4094311a244d509142c4b9494546494d04e9aa5452109d28c1aa908af2a213a699392b25249f96516233ca50db3145352d0db04d9b6368592922048588d1461dc2eca510a9484f86da529b85797a24236cb70a527646cb694318a4b4e50b12a2564728b926e46c8f88518a42c5b92d17a294a9)
(k 8 30 0x8685298b29226c6d8490aa1b48187910a23e908610a945447c519aa20ab68a19922f44349085d8b14bc47d1b2b65788a9212dc6285e8b142d4512f0e2a88859212f62345b96126e4341c5514a447d1111f0e27284e90d13908f2c4a911f46c21c710a91544682389f42c62862a5214a314670bb929222485491964d8a382aa42a18679050da6743088722a5b8a1aae1211b656cba94a584294589aa414948c52169b83b8d30a52a44d9462f420426d513944849b8a340c0e224c8688d47c6489b2da28ea190317a0ca8296112144462886a5e4a44a4e50db27e8d8a1aae578528db08127c5b88d1522f4818e541d3b04fcaf43427269951276818cf14642c3891518a20a5489f11a0b12169793613a9086299217234d1124412c9091b2522528396126e6752d))))))))
(br 41
(br 114
(k 5 10 0x25223229e9495e474628a91452f42f4b90c92442f4ad)
(br 94
(k 4 11 0x8d838a0e54c8e90d2bc47c7712e42c9b8b7)
(br 109
(k 7 20 0x1370bb2943887f17711924ce995e4544dc5293a26e0af4649795529265c56915262a391a1a63585d8d356c294c508c9292bc9b0af32c4dca90ce07711a0a54dcd35dc4c43f8470ce608c507e33c54a3e111274678c51524b46587323e4dcb7)
(k 8 28 0x8283151d2943d92d272464b0827433c8e99a4545489125a409654342c2678c20a54143c871232564628b925223c4e87516e4b44b886922a884dd3f2864e44d961172274bd87b28a4b4ae94d20a20a8aa6213a568a48bb21a5785c82a99a294c90a50f633c3f8cd0e22444b8ad2a60c6578c9136468d50b91761dc930309921d46290b27e33c918811724dc569591a62dc8e85499a1c4988da19207f434b727e2e45787515a6091104d9151264348f87f2a215e8c8cb29ebb84b91a10282866a6e20a41c6d08ca6e8589195215e5344549699a4c4a790b61c4549194f2b24c48c90b20a4dc88aca15e3042950719c1262325286b196bb88f14f2e4398528bb2bc9d8ee1925345487720a56465a5e09341c8688f0ce1fc358831961ccd09232b253c544a535503))))
(k 8 25 0x4148c840c9fa0a1d42c5372c2988594b11462a465a1a26e4646090d23434c2c49b2a628d110b11b6948205073244ecbd16e1294c4e501c4911452750506d3042c93d103454b0886a9a09b514db0db4b440c868ee22a9891904ea0688840c8c8572369d86d2341b6554b08ad2629d9452b6262b3a5214526245423686a0a1928c94317aa391127e40c16551cb095343454d1106d4a4adaee0d31dd4d53c0765355d122224a58bd10a7282ed652320272c46d89729a50c8f9312d682952578252b395315d5148393b047992868c52bc518bd26e6a82bc20a989a66d92f2aa51428e69a765443689899e21a648429ca20a5b9430db1c423e6795226e21aa8943354858388a90ee4dd031052f4b91150c11922e50d1293945b89495a2a4cd)))))))))
(br 103
(br 146
(br 140
(k 8 28 0x9d2bc588a32e61f42749b15d2421548d94d13a204a91535644853710e28a8a85eaee13a5cc549591022c4b3028a65a425648d95e2c4910bd24c1532c4b31272a497a5a04da9aa98bb2964dc659731226c8ac8d560426c658a536c484d32ca5c43545e8cb1a68e84e9ca1ca365290548a68e6a9858a8e624908c92fa4e41cd150a95946c8a392146c2a51d30227246d711274bc36d290b313e4e8a2896a9a4bca390217a474e50c90d9192474b324409f484af18a20c518891321cc3e9aa89911)
(br 158
(k 8 34 0x145050aa62a6a88b1242334c088d246444498a3a9259450d631632dcb310628a8f84bcbb28a4844d9b61761455453727c58c4f92e121334a30cd1592cc4186da3e5a4529371024c82e54513650c908cd34c2ce2ce545452cc8599728e2c6908a2a8629a2cc9c95115e5b8a28b74dc20cd31b6228698af0db1a62dc4f90b5644d94325a10a9087f1464582a228e9090a264968b1102a297a22a4848889d1462044f94e1622f4a889d2a64bc6987f2522869f91b36436c948bd102214cb12f21651ccb98b23e23e908c5ade21651ca697a33652cc58b32de6045ea862de828909aa29a9ba4e2527281534e46d8e21b453899214249750855a44fd9935a52454c2e46d91b4e4a10b9364524b10af2225e8599ca3551d05d8a2a36594919662222cccb12747c4092f2b60a45149f0b92649b83f9b225c22ca314534c2228e99726e28a4ca7e2a63784c99a39491)
(br 185
(br 114
(k 6 14 0x59a621664a4ac99726e28aa19622842c49908d1425645491b44c2c4c521621a5149b8c52624a51d11d2a246cbd)
(br 109
(k 8 29 0x5b813aa888729618c4b87f10a13a5292f1dcad810a38aa2599762346291d0bb2a4b192d14632c51c32cb725e5dcb189728a5fcb38d31660fa13951caf8bb274968d307f5148d92f29616e658ee17632c8d8b32a4514284428a634c891394740631f43d88d1dc4f8a514228c4592d09d2ec4484e95225cad91d2c4af0d316e2243b88d13e2644996325a25c658d62be41810ab1949142474989751265a4c995e4b4bf94d2ba4fc5483b2b607c9c8572a604c5188b10e48c9b)
(br 134
(k 8 31 0x51426c32cb12ca4b4ad8872523545e82294a2cca4aa22b254443865a2a11b5456310a15428e4555125e389971422340bb51cb288d13e4fc52aa21964b89c8ce2a6d2858d5165c978c5abe24c4195b25a2c64391b44c2e24fd4525e284b32bc1263892f28a9b82b25c91f2ec6593750c20c4b94628628a5c90204ea26a993f06b65c44d8b0a132c5195f2865ac1768993620c2bc4316614a458b926e5b84548f89b2e4308a29631361acb134c2942b2548d32c65d4a10892c51d0d3177226508348da14a4f8aca522864c8565430c251c810af23e1449496e2a4cd)
(br 94
(k 7 27 0x11315114711619ca48cb23e548a8a362dcae94321626293847d712468e8c50af295450772a29c8a2ade1a45145da5a14a9b8ae927149474d9089a8a19c8d9312c64dc81131139262174859b20e2524c0861262214408a12a414c54d395742a4428ca2b29184d96749c2a62ea8a5c829ca91761f4d506d15e48ca3)
(br 89
(k 8 23 0x9882a4b3a7e615691435641dc8ea7226e9384dc98a7229c54cd92de49c4d8a61724fc2a4455445452d0c591b3024c45d95b2bc54c9697d1749c92325e32d4512728c664979a1316604a290b3966c4594578672162dc889b15c4ac927334316a294b10a204d08b125a2e493923322594658d930244407643a628a8539451512ce26d3f12d49c49daf13f2be3b848996ae8930c4a6eb18594194a888d0b90bc54ace216bb9af2723148729627e2e4b706caee48c858c3a5e3b82625d972a38a988b27e19c6c90227e2a6a38a60d915e5456722251d2704595e204b89931464bc2bd4b2b65383158746d49)
(k 8 27 0x1512ec1dccb0bb47cb18a89b23343353711319a628d314523a0ee8993617215e4fc9b23a66cc590b0ca0a726c4eb2e5dc5b94b23e0a990ec39a72c665d1b24e15336513035a3e2264d9272ec294408650a14fc4498b13a52c8f91359c5348e94716e2745396f32c6a8ad9052a271cd995306e9b88989797d2be47c3129f86aa2622a8f97622c5c91d2161d8d938662c22d1b17d54c2dc43a6e26222c0cb5153f2622845291f2a65d8811720cb51c9195323eb598b2364749b90b5c43d89313f34c4dcc591b58c46ca294e262ac8cd1dca9))))))
(br 77
(br 194
(br 136
(k 4 8 0xcd27e36c5e866a3a49c968cb)
(br 137
(k 7 26 0x5945e8b88a52a40fa549622ca2885531e15e46cac9293643025344491d2bc5b8692523244298f14aa285498f0ee214938bb1664e836caf1764985445b89f192474b588d24e14c4497d2525796f17a25c428d932c2c45347d1929685a4d917a564810771b2204545870da1b2438b715149c6586ca520812f5451b6454968de10d594a699a17a1bce50e51051bc910468913245c8a923636521)
(k 8 23 0x9388694e1b204b29d492ca29ac085da8ea18938ca94ee38b294568c39454cb342c6d91b0a70bd2c45650d1ca2ce49cb362c2f45758127e4a4a4902172524394cd27ecb8ac89fa92292a291b2523951d1431595249497723a394b191b1b6bf88293f1ca3248d922165334474a90a53645e88e96229c524812a25740e2a88549472c54513f14e488b399527c2bc4b9b623a72ab62d62d6a28d32464fc770a6a8a3352115b12133493a5a12221a4bc5453f0d252490881121294a192321629c5e91d514515291b2394cb)))
(br 212
(k 8 26 0x1470a3a8a4e4ae89f56c36d3115b4cc1dc5f11b39491818a5b92d2ca58d7f23657cd39472ee9f84ea4e13125c8e9291724b4ac8ad9ca5bc4589f0ee49d970af43465ca991b08536c4e8a39022445988721a27c3b8a31470a298771c9489d2ba5bc49887166ad97632e4c4cd14717c6288d9ca2a6594438b10e62742b846d9725cb790d28a0c23b91d2a432ead92928a4c84a48a8db13f5447715317c4f8a8a1a314668e50e556c4c481153485551932a62a45c8a8b8e938a294729a2a2b492927231446c5b98f57c364870bb1b2938cd11b394968a9a42bc82a53f13f4c4a2856cb7aa6908e524636d7f44c2b69791b24e22c9188691b10249c919524cca7)
(br 162
(k 1 0 0x0)
(br 203
(k 7 23 0x9196b28e2b2a18deab65c8b88c628c2e4bb0b934c56d1d13f33422c5793e394948b1872a9a5244fd1d0a95944fd292ee32a9788ea4614763d590cd62c968cd8ee0c6b589f11617253a1a1ca50d6f0a388ea7e4a4728a756d1b017689a8664c918812d662cada1a394b79961522422f48b0c69381cd1327e4c4bf9552920e6ad857a4222686869b1622c5191d25a48cdb)
(k 8 24 0x4fa4e22c2e51d28e5649889388eab62dcb318f5fc11c539772fe5657117734e47493aa612714e564b92ee28698aba08b1664e5211524e85ba7e16361c859771a69488e9ca16e6d816666ab248416e508e54750d0728be65851c948974c49190d1315f41cd632de262978a9a6610e6049fb0e62c4bc5f4972168e88b1391494748694e25e4a4cb15b5dc2e4a887313a93839864a1a3025c8409660ba5e84894e3646289d1434444bc66a8e27e4352919624e10a439473169887a17211149cb8a4221c9f89093a166948db15934c6586c94e1a6868e51a56704745db165ac9f86ca5221665891afa34d6721a1523f91b1dc624b491b2d654c9696f24628e9783bab21b6948988be1b232c48d552b65fcc0897a5a2528daa22a651d391791724bd2703fb8e63cad98727e3944e96b50d13)))))
(br 68
(br 203
(k 6 28 0xbb0bb47c8591b1224b45a52f29622c1512a4aa95f13a50cb388125a25c4f976364729631a633445a7e27e948668e52a20ee46d3f4dc3946a9961ca4191117d11329a86a42252434909b610b4849b94749c46ca7)
(br 212
(k 8 29 0xa69592ca5c44889f15f31614a3543492f16227c2955f0772751311317c4b8cd0b74b42945e8fe5d8cb09f98711a57c2dca69296244fa262c49789105453f2a6899b3122434969210a2aa2192909652aa4b4c0b121b654d5b51c2a4969596bc36c5f08996ebf86591320c47ccd2ee5785b9812426c8669773144a4e51212a29b86d8a396513e364a524269866a16152314858cb1ca8e8514bd296204488c92162dc6593713e364a722209130a8f8d925a32c644aaa9a6048e8b122235527)
(k 8 33 0x1712a6234a587d4fc6a9590a2548a32ea18f2bc14d1aa5d85d92622d5110217ab492947c518899b6a2813a57aa22f8b28bd0fa3253921615313e42c458a6a184b8d60ca25e8996211641840a5a0b14fcb792925a6584f8a934c544d90b117a7281ac428e51c414aaf9292164e4428ee32c6ca3a08525a4755313a938529271b2394a1058aa24e4508d52b22746492713e4882946ca9a5a49c92d1424344186495e29a46a421a62c48694e1432ec5491b24e42c4694b16f5347295327e66911)))
(br 59
(k 8 30 0x162054aa6579632ce3549491b10a3249088116624c488970be8a562c919962963891d5146c88d11f19652c6ca1639446c5d99a2a21bcb90bd0bd2c48f8d911a6049692927219636c648b923652c428931662f42945113e5dc17a389b248472aa21520fe3e9221b641a2623a5146592914a46c859212fe2dca7066a3e2e46d848a3a698b585c93f10d5645d8e50d336c2ed1d4dc26e98a16296978a5ace25e47c8308f8d359d230d90d5244cb16310d2beb59710be71cd992f21648c5399f15ebf85551d46c2bc508b9039a7e5485c96e20c4fca899611f36d2905ba7e9c82c4af2f446d2d02b9524889499a27e6c8c493f48428e6586b2962042bd1b139354499292342bce544d97)
(k 7 21 0x2bc83434428b9116324214bd0b1364668364b92a42ec9685da3e40822635a7e488589ca2266d8578c797229442cd90d949c1c44289d64414aa8aca524348939222528e88125a172588b2891334b304e8b95445e8e525a3348e8599222c5a10b322647c63cd548451c6a86f0ea2f44288d19213a5288112613f1f49110d2dc2052910617a4b8e5091474484d932c2cc5e8db25232d11)))))))
(br 153
(br 114
(k 6 18 0x23a17f2dca28c99310615849695b2bc508bd32c4c48513b2328388e95224441ccd11950c2455311d46c31537)
(br 109
(k 8 29 0x13a13213a3e88911617da315f66cdd91d10a08522abb91138e69c8c8a623e2c2a2a4e1311dd3913d2625845d553564af11d29a96823ea295368cbf8ad18a5bcb09222e42a64747708a96e59d4512246c5c85085349c3d97613a3f85d9262eead8b3857895095514488992622048d93f47c32d3d2c224c5c86f0fe22c6728e0bb06e544448ad08eb462f88d18a4657724e56cb1a6e08d1dc21a658fa2245089123a2f4588ad25c4748c95208eace444949872b25fcaf15b464569490b74ec1452714a2b212eada622aaa38ad952204b78b926c0765893718a4b44e8a51922f449cbb0fe61c0b82728e2dcad8971525fca3)
(br 147
(k 5 17 0x54c2ed191aa2e4c88a113a244a6858a2a584988d323a444948cd)
(br 134
(k 8 27 0x9d294b895b139534bf8b8a3e1945542348523e535512be2da8c85297a14a3a85292a29a698c916d23e574a495b0d2b285b53923257cb19792fe32ca496129a324408b123e594aeb0219647d9513935415e8f9652b66544089cababa82951f15329a5bc288692ba51cb2a0e4e42ed611652925b4bc9690f6224a38932762e52f09793a48d711322f4534a8858a3e2e4cab0a27630847da92c28d89d9534644e42bc613242c49c9051b42765d8af08112f15e5e8b9236265712154505c4a693b2da9c9a1284659652c22c2aa8a69620af2c4b88d3514284284af2149b82ecb69653025a4a92e28c9234744a4ad94527e54c4c8a71962a4a380769da0e324af0c95fc5e8d523e50c9ba5a050b02b691f2c257c54859caf2c4bd9432c635469a2a1322840bb41c4a8971462645ba5234c9b2ca0c926c5b95e5141dca52be4742dcb2a862e29b88e95247ccd)
(k 8 28 0x11f1224dd3f0bd5444754302bd4547c9b99629c3085e93728454d3b1514e428a5eaba15e83915041d052449b91b27a5354913b11d14941c4b9472ba6a5450af28e29c912de2926c89f9aa28a9b8ad27a23a8d8b92c44756111d2464548d94512a6a4ae9614c42a4474af28c4546593a13117a8e8c520e544ae8a99364ed2d047ca91314546c93d25e46d052765345189525a408a983b97651c6a85894e41c6594311d4dc408d90a94c51904d97246d1104548f98b5254526242cb78992c223441ca52ca2746a95b29a4e48d93b25a16e8e9372326989883ba3a66929)))))
(br 174
(br 76
(br 94
(k 5 16 0x236394b193f2aa1b4a493d28a4c49d8611aa2e4428d9)
(br 106
(k 6 31 0x1664fc3c98f11a56cb09134ecbe96b2364dc3795509da1a2cd2d27a1669882cd3f5144349506f22c4349f07124c41c7d0b321a5c88692e28e4888694649c52881)
(br 114
(k 6 15 0x588545134a45294320e4bc9e8a2a322264a4388b107d434309911444a56102d284564cd05ba52408578cd28a204c9)
(br 100
(k 5 14 0x28a04719659a2a15c868cd2bc4549710d4b40ee6d93a2044a8c5)
(br 134
(k 6 20 0xca684b497d10a1c466951564b888d02c5732bc3888d1722151f14a46c5950726e5842dc588acaa2162be8a71512cc2748d172142428a54a48c881)
(br 102
(k 3 4 0x95444628a5)
(br 136
(k 6 20 0x2866993a15e62c659292e629ca3857a8641c93a2a1b64a8948b32fa595490a725c26cd90a128c4096f0b346c1a4a5)
(k 8 30 0x1592920d332a604509311724dc8393d2ea4b4489ad12aac91927c03893a2443f8a925a25c4a91927c4295b1425d48d95e12eaa86996e3141722749f1222a4b136c4a44549f36427c8d0a929416636d150938870ee46c3888d25a464a38db2762968996615e5b8b111527c5c88314e47c628d312e41d295ec34c2148995109d08c9272bc6d10a2042288b0d655d151061728393711a25cdb05f4ca943565150c2204499552a414e8aa92252628275292948589114636473057a8ac885644c45ba524f51513622c4a8a11312a48f9432921bc6c8ac9292c2a28598c5136254a51294642b88126e6584bc9d91f2a24a4a1894a6229c8393d1592cc3c95e214628a113d26252820e57a2aa493705ba6251c4196f14e32c899810fa2445292d28641c4f937364252514a988d0e28a89f87f16e515731a656c9e88528621c528c50be20c5388b1292cc4892d26e3648c9072741625491915d65))))))))
(br 62
(br 114
(k 5 19 0x15e41c4d93b2b650c9793f22a524868a119a20e6491b26e4b4628bd)
(br 109
(br 77
(k 6 25 0x44d1510e2dc4b88512706596254ca88912223b95b12e21c5b97f10a2049d14215e828579462f4528c508295e5485794d11a54449911192314528a34648384b)
(k 8 45 0x4449d262040b2e54cc48bd20a1fd132fe614b69512ae21c4587b13b32c5c94b29224c4f89710a2448d92f2ce234628cb9a63b83b92918a4c44a5275142364891317a294948c546444c254318791263245e8a12bc5288e25e54c9d95710a4fca39491962da58498a4e3152d1271422745288d17a315071270bd0ca2445f28c23e27634c82911232234b72c624c9787b15759c6594b2923b81dd1520a315611312524bc8993b09622c670b721c2ed0712e1764c4249052921c4629191a65293f146b988c9051625481dcbb0e6204585271165444990d13e1fca485107715e528c91722f4428898e23144688a9520f24551907734c34ca894514a2a4468c517a21ca9a0e29814d3b20e5145490529634c32d63222232988971462455b12714a5242ed312762e4428a2a0a4a42c43d89712627c9887107649c82891192314518a927465a6e13e2845282c4bb0bb414a912625c628cb1ac24483))
(br 140
(k 5 24 0x262694b695924e614ba9452c228a5888107a1242a8b898a2e2368d30c23244e49d2524448a891)
(k 8 32 0x97813aa88b14ec5dc8980f45d96e34c6aa768f82bdb751c2a22c469a768a88a8b12b2a488a91a0965489d93613a09d2c52919220465069a76b1841d39514c187f0b88ee414ca9891a66043296529255c408a746c4e46a8b122a524a9a862922ce524b127256c5ccb288144c838b6a529782946997b27444d5111a2a4a18b722ab0827297976162a485ba52292c09631071a6a2a6e8684284a51f11f44ca50d32e4152a496127257ca88b72522e45cd371a650c4a49c8544698d54ec3688d30246c7711b5242c54547d0d0a92442045ad1f2c22a29d83ba924a5154fc1295ccb69072a29d9372864e4428c508a324b089135a524a6a5a1922dc388651225344685ba8a2e4c88a918a668be92944422a172888b111a3145285d95217d444d316e4dc96a7e324a6a6225247c9693922a62c5b96f0e62e45382f0ca41ca9937226414d924e0ee46c329072b258c9d94910215ea294d2624b4bd))))
(br 102
(k 1 0 0x0)
(br 137
(k 1 0 0x0)
(br 83
(br 79
(k 5 17 0x568bd16642cac8852948a89118a2a44a50513b10a244ac91926234d1128a3544e90d)
(br 72
(k 5 22 0x22c548470d21cc8c8cb27a28c598a690226c22cc94846c9652162c4a49050b356448511)
(br 81
(k 5 16 0x2ca4e4a28c90e63c9591272842bc9d0c9434858d516220454937)
(k 8 27 0xdb8a99662745093917a242458972944a4850bd4c42ccb10855644a5651594b454893a2a03494a2b45c91925ac499b2b24c458a221728280ee3088b26c6292710a354528511652a482856cb0a1aa98434775641851f10d12920a4556124e8397115a4f4514bd127464525310ad0952f424ea997246c3245993a17a9888395212a1b44291f21a4a48393d0631a4d50c94643544591b0774ec228948d517a364458a3a724a86a95558c28894ada126428b922a32c184c92341e44988515318c4691b21a354a54842424f483894a92938950ee46c868648a52362929491f25a03b236468a5434838428f62c53b127414a10909722548c96513a8895e2362942e45150715e2f63b91b216909730b74f4b2894ab228a2dc85a62029931295215242766aa5a2428c827649ca13551514315e3649b0a913b2848509b25220e6a92a24e82885a221722944d8d52c414a54c2a4529aa2352122242c5895a314d3))))
(br 114
(k 5 19 0x14aa58c918a2a4c18872ca50d312da57c8695325a0af4a53b0a546c838bd)
(br 108
(k 6 24 0x13b14916e4443d89515e21c49a6226e9e8bd0e64e4a191f13b1312dc5e8b92ce5549ba420b91362bc49a622d29d93e276548911210a14a51508f92a9685ea0a27683919)
(br 105
(k 6 22 0xbb0d514252911162058a3e19c288d510a3b90709d49ca486d9424fc41c309272624fc3b1052a42a4508d610a41ca52e44c4830b128c20cc508327c524435430a52a4628b11461dc9b)
(br 87
(k 8 26 0x16709da429e9112ca1668a8355434b45150d0a9a8a8c827c9ca865fc8c97320acb849c874a4594370ae2622ee9d8ee0a89664445e93d2f625496a8606cb287313e36cbb90d2fe1dc1b8be24e0e61796729a5445b9652fe2769893f2521dc9b0a512a2345b95f2b2464a690518a2c4b295114518a8a9391734b49f93128614b484a189f0ae4b4939aa20a5482a4a1aae5dcb297f2ce4b50d32c2dca48bd12915154c9c96d1265c4a58bd2221dc86a42464b292d41c0ec2888397a28a8c89119228450cb905f24c988b11192a44a55909f4fc24c6da2a2a696893865a8a828418c291a17c4994312e414839290ca32c969190932e50d093a4288a3e0a60529114eca5aee252ab8ee26d1b)
(k 8 27 0x32e9d9111aa69cbb8b30ee5152133261c42d3f272262b389892146428698ab214a4348ca5210e8d84d84da624b82953b1625acb290b29a564b99292324153713b41c32c868d52b25fc9b92920e26259a5a16729a244859454842f50515217a839310bd46496890a92286888a98909369484d8b321c2a49f1b69384c4b292a2a436cb113e4345ea3e1222f430e4f4c490522213458951216939591225284d93a1363b91b21a508a884385cc7726c939492cc49890a3e1364f882a0e26e0ae2a9b62624848289d2a4b9))))))))))
(br 181
(br 76
(k 8 31 0xee5148984ea8e21c4a51911547ca195e15c44d1b1aa28483937057a5247cb289520e2349b9192dc6288109b2864548990726e204ad14e28a5288a8d509891f4fc6d8a551caa91b102564859372465482322a54544c8591b14a584aa86b11620ca58a720e50c9b94954c11a898a724650c839372e40e66d91513e47c8993728c2a48891b2aa44c8399a16e1c4b8a1a22a2a4d90a990d1aa9697a276434bd9672fe52c4e90b2a63344a52327e2b2a195b20e4dc8d8a2953464e51592a2234408bd20e28ca592d15225a51c5e8a754c9d9371b233527)
(br 137
(k 1 0 0x0)
(br 102
(k 1 0 0x0)
(br 101
(k 7 24 0x2c45493f1924b4ad91f28e50c4689d13e4146a8bb1b24649b8cfa1a2325e894a4e0a395e4a4d53124349b9111b21164e8b71452f42bcc9216908949ca08f92922c22cd526e1163788f9522dc5e96d1b242d212ca1f4242a2a7e14527d0d0a94144a4db119394a5)
(br 143
(k 7 20 0x13136c445152f64b459d2713a3548d96314d17262c949471aa29a9d8af25a4dd21050c8b1b661494937152a687510a3146c9151aa51d5313b4fc2e4a99492864e49489d21629a5493f1aaac854ca913a49c4a4db4142c50d)
(k 8 29 0x98896a2a5342f88322246426d0d25217a9d86c93e10d26c949a615e93812e42cbb21a274c197926ea185e9b25c43653b0a988d2164349696330e4dade15e8a8a68d60bb50d1111134c6a92948416227d452525a48891511115e544a29592aa4a4ab97320a4dd272325949685892922a21cc797b2e21546a8a518a234434a926e52cb491112249d3b1b283852849d372762424a4b913b524419532964b50713646c9f9b628c22a4d89ba0e7281811b2a1a4252c258534af22c6a959145414b9a4e136ad864a2a59450d23222246a490b23628a484a38812b248c888d94b411683967216948908d94dc29a514b09494848d9391925643552d222554589732ca41c9495b4ec28a5c9210a54ed0d11b24e4eca304ed2150c18d472e61dcad83552159c2f5230bd294454c92b266c5896520a4449490b4c417a54c8b1a62a44e8c527ca7))))))
(br 92
(br 93
(k 1 0 0x0)
(br 102
(k 4 8 0x1594fc5091124e46cba885)
(br 159
(k 3 6 0x6d95113a4349b8bd)
(br 137
(k 2 2 0x5e951)
(br 75
(k 5 16 0x5ea9215e26d531451dc8d8a1a5e14e1385eab617a2792913a136868868fa2049b89f)
(br 94
(k 6 20 0x2a5210421349b9590e222c408a1162604a682e2aa9311aa908db1661b24c48b08b4dca8897a1a514c28650538d95e43287518a5bc52a0ec384c8fa14e9e8c3a0a11d36511)
(k 8 27 0x25234c4591f2862a4234d515a9086a90a11a6c859d2911515e2151d0ea2528394224218850a9a166829592a215e364a88a221a6482742a95b485111621451528e9112440533548da762a41799b2d2234a49272b2534588c90a9414888429664085cd05045aa64a44bd312cc8e85488b2a649cb391125e365210b9b169b88e8a9a428d82524448ea92b99374ec32454898ad24d85348123a20a2043b9515248d9371b21b48892913a5682c5432ce514e6897aae6a45088d32e2cc8d93716e26e54a1a11d2b51f09095e4a44845884f102868b4923062204a991615e4ddb711d364c1a0e23e85b0e15e1495e5152622f2434610852041155e4af2445293229a2ccbc8a92164349f0c284584b16283911262538bcae62463588a90224434c9d0373644189313e5843285312936c7d)))))))
(br 188
(br 136
(k 4 11 0x27e4c92d10248449cd90ad3341cd1d0db46c5e8bb)
(br 83
(k 8 29 0x58856caf10e41c858a323647c508cb28e1424ec8f91927a15e458a310a6a87511b234918b74845447d05897a4f48a92d0ee5cc838911964d846d210af2c4b292d29a3249e8bd2b265c939155242dd3708f95e948cb857a524e8c094517a4bc475a111b23e32ca389d252908a296209cb1a8eafa48c414c90b12dc9b9590a28684a4af0af354b994b28e3249194d20a4640c92fa4a45895e398d554c2f55913a25234d0d2164dd67127204242214a909520a5e91b2c2274d90428d9524509290f22749083e97a4f856c94890a325149e8a11b2414b996724e5f41ec9d95112728490aa6324285591212f412549050ae68d95e4dc47491162204b3)
(k 8 33 0xb8a8a5795525227cd098d15a644c09692ea4f49b9232364b446ca116210a14552427ea29621ac5692d0d5604a908a0e24a96f16612e8d849a6e4a4509614742cc9d026d3f34ca3091334129334b09890ea5f49b93d2e232d3f1223246a90215e2ca2b23552d062184b898d2ea4a4b11922cc8e9372925a42896d102868399712f40d54fcaf085434c095525a5244891b1924dc91aa21514344d92927a5b4c09710af454b39130bd514488814644dcb88812c24b4a889d3645bc9496d0fa4dc6689d27a204a18c92362528c896922252918bd0b316e48c4dcb112d46c42d452321628688989b4a43893d474509ca22a474b08d325a3344e92949c2264fcc09ad2ca5d4969550ea2555924646c948a8a1a152589370aa9524a496999192938a11022f4db)))
(br 134
(k 7 21 0x18909b0871dd470951bcaf13e22c918a51512f426cc916e2cc2cc6a8a39922f4a88a111228c5b8a94844bca38d317a2146242a8c20c2b29232b22dc2c4a91472654520a02a9421369095e264b4a3a136288548d623e4091b)
(k 8 34 0x9090e5b90515a2a62c4d91052f42049b90a12134c9689217a34c95061242224349191322aa5e8b119257865864a429884b4554bd4751b022d532369090b2ca1653655107341442c6c9a60b4a506991125a3254922a314579221492bc968d90624dc5bca5192948578939024e45491b2cc24e4e4c596520a2626597125222c24d1d25e28e9d8772fe5cc26245448a864ec4c4cb2322c57d2b257856d4323ab384852741c4ec5e92947c484a526e1f4d514704387b32654cb7a9a1d43996d0de48c4089b16e22c4c4939b22aa9486aa2a42c8d89125a908c4a221aa568c519215eac96520a4e832c629232222954911d2f459859a522746a93e07b56c3587d2ce62c4d8bd0b3354409371492a48d90b28c15b2f482848581354485551475c48f822d21162414a525217a8395e15b252569051160e68396719658498973166a48a4a6e18a4090b23627d45))))))))
(br 109
(br 87
(br 93
(br 67
(k 7 26 0x24a938a78b311324e928ad1254542948a8890f65948e9052364eca38c11f42543ea6224aa493d0c65ac2525b91d0a20dc308c909d18c4287113e22c4889523620a608459721aa56a3e3b95b0ad93a3546491e030a9e41452a4a5481f4295251823b8a916614aae84b8c11bc88a321523f81f4d51224a4d3)
(br 137
(k 8 30 0x24962594a69212da57ca887903e8a6528851264144887b03e94a4145887b2842947108a92128e27438a4e6a84888b0772c43d8930e23289097a13a41451cb11224bc3d9671423544991e28a29a4a8bd28e4e5190a116e2f46f12705322cb914d2b422c828a52ce2c44986f2a4324a691d10d0fa08b3052915a5d45e89fab61163795508b294465512dc2a23bace2322f8a28b71525d54709c842a5a5446086f15a9494749d4f05b8bd1f4508ad25c1472a25e91e4a4b386f13e1ec4989d1aa16e5285b83e13abf92f0bd25c14a3889d3242a44989f14a28e3289d12e1b4b114f0535143505b8a52242b9051924bcb3ad20a511290a4e20a2942f9670f64bc348c912e2c4939420a65c8909191192c43f8bd1aa65c2f5270bd162c09050b747428e909295345ec565475945952f1dc0ee2dd4724e25d310a9ab225c978bda4e96a4a17a13b5454f23225cb3)
(br 75
(k 2 2 0x38927)
(br 171
(k 6 25 0x5447753cae95f0b365c1f4d316b59cbf94715215322ca79972fe584aa94927a52c9da4e16e4b48e9052be4844496121a23e9c9a723655447d3d29252c9f91525e2a4a3ae624c2b95b)
(br 173
(k 7 28 0x2c47d53c3084447d12928425a9992a0f24cc9d22a1250faa795522a484c49592a423e2995a24aa385487102f274aa9152c44844f48c9310e2998a25b8494b1354061494d51122b44e90d2b25a4b096d2764a4698bd27a4981f5193242e4b325e4787b05e8b106aa5aa3a9e2d28e82b0862323d87325ecb8632ce2944f86f)
(br 89
(k 5 17 0xa508f1fc3487b1223b93f2a6474cb853d2549c1dd6d0a54640b8b384e29e5493b)
(br 143
(br 59
(k 8 25 0x1530d30ec57c9d8b99972424cc9c96e4b46a8eb5744f8508b113a324318a52be4448e99730e2141f567266354258a38f616e4f8868b72322846f53c57c2dd3311d2624449e88ea663254f15f4e41f56704b4ec21a5b83b1a6388a9ad607d4ec7594513353c6aaa2262a3aee0fa4149987309f214608ad28e174258631532dc53c8c92d27a4e4569473545e81da3a29e5881d81622c4cd7b04b4ec5287b49c08a444b712129494834a8e34c4cc6088512261ccb8a54741f47b079182244429154641a4c91193543549f0451291a4be8908ba2428886309f4742747b1333244c4d549c29e4cc9d96b24265ca489f49c6f14c45434c3283d2743c9210792f44291120a4747584e8b13545141fd513242246491110a4148e87f17a2852717316e2845e8891bc214588a10de4583e89f0b11aa4448e9a65c8589210fe1c46a8eb29525)
(k 7 24 0x29e13e939ab2fe444a48b95ac27c648a11622943d89154c0b98b05e2245f27e1531a4b7016152b985b8bbaa64449490523a162548731aa324b385f08949c318a50f611249a4a28a0d22c48291d08e5b9162ba0d2458b11aa3245284728e18c3998712627d3b0c914222c6f03b1422a45c96d14a4ec29a360632f4244a532e324588af8461ec4986f17261cb389d23643533))
(k 7 17 0x4455328a274b712d17a2744886510a514698d21526a824aa38d264851d8b1475cc888d31ec3464c4b74744943ac9696e1f44288b2329483b8a388e4448e9291250c20ca5485d0a24ccb703ea8e4888b2c42244a8ad17a2c4699691251622e5a313a498a38a90911628c86a9a647567))))))))
(br 88
(br 101
(br 106
(k 7 21 0x12a2322649d95227caa95d2522624e91308a13213a47a4a1524590d06d13a4e49f93b1522ba38893a6622c8e91745422c911420911fc3293b2b64cc8f95f21a1c48e8fa1270b64e95f14a17c3290d2322a41943e90d2649c8a107721a488820ca45c53c412325a81149c93123e4ec998311166645751549c2755f23a4653d)
(br 139
(k 6 19 0x127524b988927a16ea79392f61366092511a1b4488479470ae4cc3e89111a4549d08f2a4af85aa32434274e1)
(k 8 27 0x92892a5e5ccbd96727e47c4553d20623e25e11e4f5250c21946493b15d49caf8b551d4514553c47d4913144428a5ed254e445849c65d3b27a2228f93a60c731272a29992d1452e26654d12f0708732a224e88a2a988a558449ca284ea624b48faae13a2a2ae93f2224c4a393d14959c13a5a86511227d2705aababc88aa660b74552503b92726227c5089b292a8b1213a2d49393127a0c82a8c496a2284a94927e1952d15116a604458890cabd82249b12a2dc4f88f0ee1fc9689212726cc102bab58b596744cb549c9992522a9c8928b53021744a8652644ecc489d12a2762841f4b50b22649e96e12a9889683a13125451182308478c092a70a522f6384938b89674a51d11518b51451d7124e5ec3885915d0655c44aa52304368a2a068c856ca8a765149c88d2964bc51d3323e0b54ec99a324750d)))
(br 91
(k 7 30 0x2544592522a27c3e82548a8593044f8a30da1c4ae92508a2b812a4d8ee328a51322342664da1a2264b831ab61363384d8761463f83b8b62742663192506e5ac9f92914a264468b99164f44491316a8f83b94203b1f4448e62e45488f)
(br 137
(k 7 19 0x2ae49c495531aa24aa285ea5e4fc9d84d97224cad886a8e0939829492516728e9c91d25a4ec24c3548b55c9fa9e1aa33860844a4a4b8608a295125a4fc988910da1948c92727664a2a0948ce4d88b2fe224398d51470fe9385eaae284b514724e234459512764c48a90d25224e8c8972ae1dd5d0a395311c8689692e4ecab8670ee2442e51525227499)
(br 75
(k 4 15 0x1125e88d0e21dc2d91b14227445899126354478c9)
(br 143
(k 7 28 0x2244589d23618ca38afaca0ee3f93d07d5cc5155d0e22944a8a108aa4e5c84687d4942445c8952e66a829e184770ca11c2493b1121c4459922448f06756c4448e92d2f449ce11472a40ca64893933304325151aa2944fa320672a48a93204ea2a514771461aa4892912617cd3035439a9e0fa328be2241b8b38ce46c5095b2e6274b501747d1a63b93914a4fc1b86727a2d65748b13e2f24c89316a56d57)
(br 138
(k 5 17 0x4983888b8c2648590fa224608515472d451c8b92aad97f0e155c4ec8f1aa49c2f877)
(br 105
(k 6 23 0x1a8e121a46c3e8890c64cd1727651426cb92a207f4a467065cb512662cb392f4a4338e621a4f4d198b2e65fcb392f2b22344887d2624448d91d22e53d5720649c3b8a9)
(k 8 27 0x612344888b2523548c88912aa78bd0e211c369271273043382341f52702e1eca893f27a5544583723a19cad98223c3989d1290ce928254c10c143464a2e24a1929696513e4ec8895525e4644a91d14530449cc089924a5749789f0e6948ee25e45c4a9310da49c8891d2a248822e18525292434ba85d0e222cc92e49b09fa8e2a6478712c25448e8478ce22c3991b22e2746a9520c15144f88d132244549530e6274ae93d17a4448d90d142254a38b914a3555702244aa52434a391b30413645cc10e63292514a2846a88f1721f445c910a5324338be11925e4ec9695322249499ab65fc2f927044a4e1fc968a39191945289924a4444f89121a1224988b07f1c2ab95d0571cc4e91b53c3848c8892224949e9752ba4cc3989d2363ad17142354b5))))))))
(br 78
(br 100
(k 8 27 0x61117444b084681885727e59c43897266478b90ca1bc8b87d15a98815d1dc5ca6246ada2a632c551170a11dc42ab20cb454208890fa4154505154712e929174842349792d2422850d07711e9d84855144c32d2906d08a6b43389715d27a23447d251dc3288f91224a65c8fa422b453d1308d2422c894ac227654d110cb2424444154f24a1bc3291f11f1f49488f88d25e5ca629382842ba4a1250deae9154443f8979262b64b8532ae2a24c5470fa24e544a98a892f49430a5244c28456c612264942ba1a2a222aada4213d4944c51545c9b0194874a45292725e4c4b8933117484e1)
(br 105
(k 8 30 0x25a9499b0f62348f0b7614bb9572ce2148d92f22240c909271aa2a44987d1471312761bc9c92d28a384b72ce61c0e22529896e234c28a11263544892d1c2a78a791120aab823d592a2534829851c22946a92d1260c84788d13e5488515940c2dca999714a18c1185349c11a478b90b7384498ad1aa2ba3e16e2228f92f11a3545492530e59c5dc3b28e24d330b945c4144cc5726c0ec8b8b70b714c9e9252d44cc0f28f85491a1f44f84787a10c2586f2dc8b8ae8ee1b88f891236484ad8a511e0b7615330fa58c4992d25e5148ba1a0892a651d1f20a4e44ed6513149ca29212c2434948d522e2d470a2a28e24c9e91522e2d487)
(br 92
(k 1 0 0x0)
(br 73
(k 1 0 0x0)
(br 67
(k 1 0 0x0)
(br 143
(k 6 23 0x494a12624b48a844a420e29d82ba524440bc9911e2ee70853c7084e15d570670dc2642b8c49af2ee57ccd9211a4b71330a79aa9291a29e1122d93b1250fac29670f64f49f091434cb0de5cc56877)
(k 8 30 0x2342524c894a4e57c5cd2f17329e8b8b991a1295ccbfb560d2ad8bd9361aa96a622844c52114b2ba57cb492d1154951129a272455050b72942653b16a1514a50d32c11a26c26c5ba2e65c448a12f24ec65c969712a2354489393325f422a9e30618822a4e2a2c289394d28a4ec94a422b62dcb532c4c4949250d548453d110da53424e65a0a10532c8d14a196599171fc378594f424e4943f89b2fa53ccb23654c488eb276514968452b211a888a90d55443e84ec7d4a44ecb505b27c27a65a0a2528686f15c2a21c45148a9bf35a49c2b8a79aa4f53125e2c24c48d0a925a5fca10d524441494a1a13d25a98925444cb4cc0d21ec529334a454842a5a25a328892a22ce2dd451295844c88d3840ee354122ae8a12a20f690a4e29ebd89093657c262a396e6585aa9a1aa528348a528e57c93b0654c5b48d0de56d13)))))))
(br 73
(br 138
(k 7 31 0x8c8ad966a39672d4a8959262144468711222b444895152172bb88f0b92648291d22222c998a393625c56c8891f22652c4c49093d1512922248d15157414d19151184368ad1224cc15a4cadaa38a291325c26c6f10d21c4599206726c3f8a955c2e48684da66608988c49668b8e1)
(k 8 27 0xc12424e44954b1475ac062a396a22c51c7f16523aa78232a896a2b44a8a32422e4989aa0572d44b46092127253cc923a35557037ab64442e45726217cd30c938423c5149889884788d1123e97a4146549113129453c952524f44b49915a1aa5a84684797a3385a91311a11cc151c23c870a391e54857d250f21bc458a90fa5145a8652e459ce10b988919cd30570ca34c44947236444828d52524f43848755d1f1470c923cac96118266c829110e6474ad870a525fc68d1f25e29e324c293d15a11cb087d12256cd523625e4748d89121a444828d523e5c8979a625e51cb54cc1553848c9751926092514a2d4385892ee232b294711a4f4b691b2be23c2d4d31522f5170bd22635497))
(br 92
(k 1 0 0x0)
(br 68
(br 138
(k 6 27 0x23254cc090d15b4cc468a3a7627a9392910d25260892aa26489f06f21c5449912a2dc7589095a1f41134a49295123e4f4cb2d42d5111521828e9171c220a5ccd3)
(k 8 32 0xa222a4a5543789f1c2c29612226b45086118255c4b831071136b8870a4221c53caa9612f658ca595314245c9993b27251c82a4e1362e292a7a0ca294b705946413e8991727a23c9284d90a368428609c24a8991551924144a8872b644cab9471322dc8b93d2b41a4898a52324944c8872d413956c9b29e2645288f2422d50d0b534c11608b4149f53c999111c223c3251b0852842548d09151c2852502d29411b22c770ce1847088d2ae2549397a12551c9d88724e5489c8709525b86493217a5a83f9290b723c485472222643796511a27c4a50532c0e13044a94710e2645b8b50f69488f1272f4ad0928ae2948e88d1d619c2446113e1f45a95710e2dca30549212f43892523a3848890d2524e4508991451545a8871cc23c5489f0f619cb391b24e414ab87734d1f))
(k 8 36 0xc909b49c1cc9911628c4688f23a1965484d92a085324468ee1965dc9f0cb1c24949e8b52225b8548c11f413f44c575312f23249293d2b619c8190d264af8389524cc8e9aa2f20ae1dc4691e354594478592664c4ac8610453242b94611e548e11651c42d86a92225a5083b9161cc234a79190ca5f44592d28a414398a5152a68a3a5224e3d86f0a514211cb51291aa2265e93d55c28a4796e17a888389314740c64b4bd0de2648294711a2145b85b22a4a49513e11d0bea791b16a51c5193308d2362f49088513e3b8e12523243782b8f66085ac15d4f51ca68a7b0628ec397f04757c8e8a7a920fabb95b1294c44653306e4fc4a55707d30aa28ab8e60ae4788c9570f62d46702287316aa788d2dc35499a7a2ae869968f86089516a354d391b23251cbb8b72fe4f487127196324609661923551714f23a17cd3)))))))
(br 91
(br 93
(br 117
(k 5 24 0x1291692ba2045295329a4c4a29390a14f4a39150a127e949190a1544a4a4a2d4548c11622b44a8bd)
(br 152
(k 6 15 0x2264848c85b17a0feb591107d47425c5e8a52d228c62a4a22656889892a3a43847a664f41f54f09992a23c51c3493a314518872422f45682747929477)
(br 137
(k 8 24 0x16216217a929212d21843b91e3142b84e8d20de508378fe1625a84e8b527c3042fa949152c46285896a2a44b89694254453c750b513454494a4a1071a5371254fc0fe588588ee1e54d096962574a38972e28c85a9154842a6a2850a5a1164b8b52f47d1612521a416a3e87f0d29093f05a8a29c894aca0ee4a55915109f48450a4a24a1f428962053494a90772ca8c94a2ca07e4f92518215250a0a0811a44b8ad152134a689094a4381e443a5a23e548c4a8a142608c52424551d)
(br 71
(k 4 8 0x494585332a44b83ea9e2b4628a1)
(br 29
(k 6 24 0x1dcc126e584888bd1522854f0b513a4e49e93f28e1d4408ad14648c2752529e5ccd98548b55148296508e43823ab612a41c329211842989f)
(k 8 30 0xa289493a5291d2ca10e2752d28e182998528c5840ae64444a8a10fe5e4a48d3092154a78fa1449c84ea664b48e829a2a0a6608514249190fe1a49c9652b24cc224a917f204388549622548e855294888c10a523a4388e95a2846b11d07925a49c5884e90e29e609151dc5683708c21c508a313a308218928874746f47c1fc21d4509f4ec308ad2220c44a96a23213a928b52662b488ab614a2929697920a484ae89d2a211d0a553d292a24548295d5ac9f91114557c9e8b9a8e60c5744585896a30454905222454968950c114f1f51d1469d85a890916474a788e10e2942d45324e2742a4570b5484cd993306276bd8a7abe14a5955d0bc2944855127a4554b12748c2244391d1152041f4c508749c508ad12e118a291d2d24f44b85a8d24445e92d2b2ad8588a10d62b453ca912e5449c9210e65744e8b518507))))))
(br 117
(k 4 13 0x4ed293045091314a57492899292444478b1)
(br 94
(k 4 11 0xa91462d49c88f27a2e4194a51131cc4b933)
(br 75
(k 6 21 0x690a4a3a2b6989372261422c4a49172fa5c4b296a5344a44d11a414708708b6608898e61425184395229447911)
(br 105
(k 8 29 0x3893a479071620d69391d0ea23e908aeaae1e4239491425286f07644447c770b09628a8ae89284949d1a45297127a4e441c752e62a23084e8f20b12748e86f20e144408795142752108d2a4274a31828f96b0a645c08f4a49d93a4943c8a920a14ca491d266a797213123c2398303649c8a8b10ae4f80fa9288d13265454949276304a29552224848e9722545a89f11208f47c9094916a1e44f8a32953704ecb911f14f41c7315a55c508570b91ac968812744a89d91210c3386323a2c451ab62ba16224e16aa29950ea4145c9312421e4a547c4551d13223c8b906098a728f88124214cb184f1424748a8611fc13e2b44a8a50fa264929624dc409451120814a48f92708a1849d16f5c45488f97748418912d5949d1421fc889494a492aba70883893a2a25a7094d26224e4487f27a4145288391a47487)
(br 67
(k 7 32 0x205290862e4899371062cc929190fe264c512a47c478ad11a384690c520a3b8a12221345bc5b04d877314a30810ee47c90b021461825a87711e134889121ccae826cc10694447096520a4744685b11e2cc56a2a081474a9)
(br 81
(k 5 18 0x25a1022427089ba3a3b90511a56c4cd1f0949c24184b0c513a384b90b92845a9821c28884d96608a398a5)
(br 96
(k 8 35 0x2b61620d221a8393d29a276b7894a3a4c441d9709d22449d330ca20e4093613a9b88e89d47c8b0408348d65244a87d16a4c4999732b65349b1bc8284e93723426c5509a0310561843ca0a1442e9491021f423a459332b651c8f9590fa434408d25c83b89b28e18cad8c52660f8468861362e43713d04582f0d64d879262525290ea4dc5c91d29a4144687713c22c2349d16c2261628f90522c8302ca4d916349152661d44485b11a2543ba2e2cc2e413a3491f0a22d48b0ce4b43b8459622544493e25a29e464b29050de27c44a3e5488e90d13a3f88f8a489c9452543c84a8fa136408894a427d371722de5ec8f93a25298957093a3e908a93841fca1)
(k 7 19 0x7304586d2c4399361144e97108b18153c4187d2e619d110e253412757469093a525752d29a184a8939132494e11290fa524b89111342544b48b4dc1c2949110e120d1f01049d09e4dc9e89388b9122749690d0e245962252434510c24841cca10de14a4c895099a4a05ea4894a3251c3a89913b4348992126c4a45354921a4843394715c52499919444cb)))))))))
(br 71
(br 117
(k 5 15 0x25c8c88e94f2a4464b109d184af8630fe2945688b13245c4689b)
(br 75
(k 2 2 0x6591d)
(br 139
(k 2 2 0x8c89b)
(br 105
(k 8 31 0x1269b83b87d11a1cc45a9e5c813a499052e48887f12a2845487311a27d5d0a605489f1428e8b907d1d453d3b2a24844e95d28e4bc5dc948ae24c206488b935426648a229b81f54f2ba399670484ad0d63d8c50ae2544993b0309725087314f27c772ec1265c8ce22a474870a98ad2be414b59724fc9793334e65c469110be4ecad894a3a15c6f047cc49110ae14c9d25e4746a9724844848d22a4b4a282ed4f14659c8f88d0e65484393e1948c8894941c44e8510aa1ac3a87f0d213a498812422845688512214ca50584bb53cb59650ba1a4509530ea2741ed1125e51c6a86b0fe2244682a4a8a9e4bc930c529507133079494308750da27c518a12424b4488a905ca0a284978a32ca4b45293a4ec1dd771164445690710724a22d1d0fa2243f93626e4148387709d20e8a9190a22041ed1109d2b44588a8ea0f44487f12227c368791424b4991392424fc5195f2aa19ca99312764bcbb93728e494e1)
(br 67
(k 7 33 0x6a9712da51c8da9e23e378b0912548691462545689d0814a41f4750a915a4f43490d0fa289210a78a92e5510d51021025d51d2622b4ae92146426292a0a29e545112ec5085c8711021ec448a312a6488e92214c528e111a18c4c89b)
(br 76
(k 3 4 0x13b18a2944dccb)
(br 93
(k 8 24 0x244c515220e9c9152424cd1d0de1aa10324441d3f2a69692125e2749ca6e29e0fa8389d22a12299ace3661b30fa408ad0e624cb084896211c90a3a5b5451332325ad5f13329ea884f8a7827cc54dc9115a4843f8a11a4444a79375745989489b8588ee8c85888b29e5484f83ea6e6288c88a8ee348af9071fd1315d14f2264896d2762ba23854a0e2bac483e98a29eb58568be29ecb8568d25ed47011d131124c4a49030d21d4948d522a4b4649111261dc518fa1451f4b113a2cc50a4a24a23aa793320a22229e6a8c92c22ba22c549212264bc6494541c5889b8a6a88325512362745888125214c4fd0551c2cc509110898e24f9330d21bc408b10a64155f15d0da4a44589109d1224148e88108e22c9f15213a2a53729212524cb307725e99824cd50ea41ca313b20a81899a2262898921133414ad0d5102107414a92220d24e84994224a588ad154b9)
(k 6 17 0xbd19c19c22d3113326e9292d2421368a8659aa27c232a7a765e4b595208b4c47710d61c5684148883b93e22a5898a5641e44297a26e4588d2e411923ea789d272629151aa5ad07))))))))
(br 79
(br 93
(br 89
(k 6 20 0xb91291272141886aa5a0dc4a8931425a93113a172488eb03c88e1ec358690b60e44989510224453c7f02e2761b89d18a5285c8870791d6314a51dc172498de10e24497)
(br 131
(k 8 22 0x5ac6a98710228444c574428a30e25288993a61c294a916224e8e9111f42a45345cd1d20a444c5142434314772444fc4e8a5254484508a925a4543a9051aa474888a28ee2545889d18214a1165498a22840843aba2a4828d509ba4e898508ee2c460af212910e5452716257c5487304dd274a449d2121a528a2ae20fab281f0caa264a88c92210e5183fa224f46296a06b49c4b9692242845a89d1824e45488b12917b44c91a4e2264ec9695f24e48c4489154428d5b0898eeb988ead223a294474a14f44a462a220b54650d53c11c11d110d25249b8a5102222909231624749c84548e8a621c9191f22c1e42982d55d292514908a30461cc1d8fa24ccf97310227460a5243411d05015c7957414c8b0cc9aa488430c5204474c10724145f1151dcb9)
(br 173
(k 5 16 0x898b4a9e5441b96b146445570c521cbd847c87464544972be34c9e967)
(br 75
(k 5 21 0x2a223a4e4544996511214a45a2640cc592f27e52cb986f0e225a25481911296225190a157cb593d)
(br 137
(k 7 24 0x1fc5143f92f20a4e4b49532764fc4e9375740e85097229e0a63e8e212917cae9152626285747726eb98ae82393728a48c9790549cb295f5844483e84998a3044497322a4ed191270714b4af89d27e4ec4355112612149ca11272e46296a0a647c414852ce16c5088929e5488c88f898a5a938170712842141f45f11c49d671121271f4771674746f13916554c97893a620c559d450d54fd25)
(k 8 26 0x6291125a14c42839242284588791251c43151d0298e25288e8968fa1e490a3207d31457496a4eb58b28792522ba489a6119474c106916228421cd194a304828494219121fc4a8d618211c53043a9e2c44991113a1fc9e8c512a5a81f48740c30459c87346bd8508871cc2846f10510e24e2246b2442d5230870a92944e8730760b82c4528fa30449cc53265ec8293d2460fa9d8470dc1f444aae116b982323592913a2456b12753d3115124a53c888b112222449ca10a11c453c4298a29e4948c8de18a15d2447d27424eaea76111091354829251f4d31823b8284608ee75808c7711648cb593705b5cc2383054f0ec358574772e61ac9c93b12665c5cd370f24fc458de0e25a86287714a1ac3148112608c35460aea24e1d93f13a9e8a92e51f))))))
(br 98
(k 8 27 0x9122a15324e40cb123e21c5c85c8e21221724949b06b49ca583f92a20c8fa2212a4e823e58a52ae844d63166274438b951408a44cb1222b2830a938ea52cc4919272574a284896244c4451f13f40c4ea9a12d0531a44d8aea0e24c51a524948f9c25a88fa0a1729891d14a2044c42d681a3220653d252ca4b4464658a5244135131054544391d2a426eae87112767c1a4730b22a4c48548a2174448992e2544594910b2a528984a4e123e20c3b9460730ca4dc2e9711225aa8a2525988d23a3544089d21422c19d291461028289487a2244a8358b2a0a488b291d2c419c9b08b4c42c448a5a2b65984da0621425a4d95210a2e48708b1292c51915508726e5152d06926c2c97112a12421c9d1072e42e4b2a7a244b508724e4a49e8771122544888d1462cc1a49d16238482a2a608a78518ee294298a92d64942948313256c55c19d5b26c49cb50b521cd3)
(br 101
(k 5 17 0x2524344887d0ea24c379251272944e8671321dc17c3b9c225cae8b3)
(k 8 34 0x2d423a609652aa4bc4852d262204a58970e628c11212608a4e8812b4be82d29a17c589653041a45892a948a1222709030470d62d4eb1511c24384a4e1574464a50874940d2385950e2204758890ea4442065a90d23a4c44581aab6444b10ee494439361261c22751f29228486881136234829030ee5c8b985c96a21c3f84514a18214a5893624e3584d9124943ba7a09d0b91148289112a17c2048523226c1dc890fe29e2e4a109b2d4c112925c47d030e6172759132ba4946f0e11a62e48295d0e22844489b24a5484189b1c23e84744ec949726095d12a224828770fa494708a28214a493b304304930fa56d2910e4fc9196927a54c398eb1522048e8890ea2345c90320a4443b95d24a4da2a1c24c8126a88a105f2c45193d13213a4189392223214293a2623e40c9694b2724f49d871454574eb15314a54822c932e44845089d2b4b511a106698890ee6a8454938b92d42d49311a22a758b1132244b3))))
(br 77
(k 8 25 0x49c9892506944c3b8589c2414474a909297a449110888d26585e8c12842f48d0c122a5186092721a54c82a060e24cca48771421e4428a30d61fca509485893a6095a0d21dc5e9660b543475056ad64cc5987d17a1ccae92514a648979d60932e425260942314ae89524a45c4c84b4c50229821c49d85d189444508934a4b28992b218a7083145ca52265132d43b883a0609d8d21d469a5240c4c87b11a4148b9251c2474409123ac41c629522522148e8a9172528c914f16a2348e8a91d6264ad0c12cc87)
(br 78
(k 8 45 0x176228ee1ec968691022246a8a52ca47cad89527611235822cd53144ba0e0ec508698a32d449d1324a45c9890e24e64825d2729e3145093122620c5a8c60fa3888d016b4850721c4194f49caf8712764c45c8c911a315030a88e26585a9c210e378eb0872a40d521c548d32268395a0e23143b91319c34c628c92762ec759310e21ec9788d0ce44c659262c41dc5d8930fa4bc3d9712ca3244886729a3ac989131962c47093322e60849c971fc298b3)
(k 8 28 0x30428e62972224a89650f62d434d111065742d4e111a518951aa09322c5a94a40c8984291d0b92a41c4c50f63043091108108e5185708b22a4a84a922224b28528529120852949d9291465c9150ea4b462857222254b50d25d81aa8a9491124849ea4e4742d53720a2941ac8110530444c932a611918d291721bc7088d2b41a61a4b9152508518498612e47092d2262b4990bb3241d65a8488bd2325146a8b115a2262f458841d2921c6a96a142089a0e3ea42494329592720dc588811225283f9193ac226439111422f44083325e2c4759665d83ea6217a4c84c47d1666485e9061666081129487d44c2b88d26240ccb03b9422263889927a40ca28c90c60f2568c11264c4398891063ac468a916245824e94ad63ac5e8a31661fc4695b1524f51d0b10fa2a46490d0e6354528eb1272d45ea2e0bb0de2342f8a94dc4c9630e60ee3e8a32b621a5aa660bd4cc9492538497)))))))
(br 105
(br 114
(k 1 0 0x0)
(br 129
(br 79
(br 102
(k 6 14 0x9e8294c522a2d51124242c2bd1f0af23460824a9b927444a191f0ea5744d8651025d8528399422ec968ad0ea5846088153c21d0d)
(br 147
(k 8 36 0x409370fa1c4428893148b93b08ea18870e62843298312a234a784e9510e6284909110bb3643294a264414a90a73045cca796216c3d8444539765ac770873542ec9e905142294314d93365ac8f1370c544482892a8a20a548c12428585390609d2448898b11158490862cbb41425a409361525145716f29a478908a52de6a85cc42c8894aac9572ee58c62a6e122609962b45cc239432bc2223653707b4f4a18af10626c6a96a10508f20a6594a2b25a8a990214e60852a324e42c52d1aa4845681944497927aa19730a653ca498721629ec59572ee32c4787716257cbb1532bd1f)
(k 8 28 0x22c2748c853a229892f10a4b48a87709b844890a6e5294e11ca784ea3e5dc414772ec1874c4a784706e5d8952e616c3d88b23e37853982284548d513214e294388651121143e8472b216c3d8bb2b6264b110621a4b4978a6a624848885d862ac214a86aba10d22ab093d2a65dc9c92f242464469822a64c88f0815cc9b03155d2a64ec9790d2465ac9094a18a47862aee14a548830ee1362ecb1132355451371050d21f44890d22a485450ea11c2b85290d2c46a88d0a74443147709d264234c132c4dc4e8570e2224478830b11dc9e8b9a2226c4dd6f13d21c869530ea234828d514292847cbb1964849e92f2b650c9d883132494af0888af4c4588c110e24c858811061264d84c53d2224844d94a1cca98d52de8b8ad10d09b2324ec29d251425287514348421c4715b15c4dd110833544c8ad15e45cb5)))
(br 83
(br 88
(k 7 19 0x49cc512a2d449a6e51c9189b09120426d531820e63048709b28a54d0508ca8a42c9888327654c8883196a26c4990515a52854d814542950d10d12f24e6595e0d90ce1b22b91656c4d887125244415450a4922858568c215914a45a722b28681dc915c41168a88a90e51c4085d15a20c6d0932bcb9)
(br 82
(k 8 24 0x22248c8c96513a1d44288590223c5785fd270b184ea285f29e04c9d82d10b28e9888d15e04eb2842c8b2ca2bc5a90e1980cc8b4341165ca2e28a21c9508721a9782449d04898aa297129248c9788d2ca4f43651111e4e4868ad15e28a659252a22d46f0b59723148592609d10256482a62102a2849cb510229a6290511a488acaa22324dd3b0c588120aa28e61965789d8af19623497a1a2765089b89ba4e888ad18c42c51c9daa6306a287f10b4c4568ae97223521)
(k 8 27 0x4e885a221324d94509b14324a9787723e4dc26c6b20e2d64544e9512ba5c44d88d2642346d10b22c4548595d2a263ca294720e4dc8f92722e4bc19b12484869721722048893720e224319192e2a981d43684450b454609392e49785c9b243447889142136579270772744a85c9521bc31ab215e4142291925a284b789526e26c4090b08f2a4cb111105314c788b2c65bc9b95321a1d4438d92b230565060a0aa6822a859261ac4589793623c8f88d2a24448c92125a2749b9172a649c378af2ca5341995a2765a8bb)))
(br 87
(k 8 24 0x7b1061153544b55922249cb50c60f6a896506d24e8f8a90839624a85893b0ae3b94d0b1414b58ac82743f8fa244448332c41f82c50724c2585722217ca18929365d88285d9aa2546f04d9252a644444932668368930b22a43489513a1bc479050c65ac8f8d51052ecc50588f61621522c4932ec3785322e0b54b4588b925e4949884705650c4987f2648290e24a0ee45c4387b4c4938a924229e6691f21a5ac8d0cd17649c8b8952765284c4991472d69393913124ea788aa5a1cc4152f29a13a464b50ce0a39aa2440e4b1131654d593a3349392f1123151708f93129a588ba1314144c5172344f49793f08e19c96882a4e4785642e9aa29aa282ea3e23cb187f31e56d251454842646f058a3e24e62890a2e2ec47c8f2941dc4c56124e2ec4b4ae96252490a22434cb)
(k 8 30 0x11653c9e8b129429a9396a234484b909ba4e88888a2a4b4444444a894502f4c4498531674649d865a8e2548390d0c526ca50a920426c8720a13624254976031a4e5289b284468ad01dc9326e26c9786d4944951528e41c14c56a424444c88b08a976408498fa09b4944c91a5c91e304444176314a6a4e06e264a50ae41c86852a8e2e44091110e4789390619c2e49315a24a8285ca7618a4d8c116203c469220690c5444ac8a9a3e13a5688d0992e45d91e4348599a12614a2a4ac84da762043b85295a18a8284d90e3549384e5272623346588129e444bb11a4795718237823cb518a2349290b11632c12a3348c92d22a184568a10ea20488a0e4c4bb1623f917))))
(br 134
(br 102
(k 6 15 0x578a50a516e5d8909122a45c8b286f24c438ac93a1821025d93311e13e578b9242948948a515e8b853cb706930490a2a172494ab88122e3083a8b914a2a4998711425a87d)
(br 142
(k 8 30 0x4a9392ec58852858a3e2345c95223e2a4850a2a3e498a2a4a1392ec45b0245c5a44dca91721e442853926162bb853a2e998498a712a948458a292a2c44388122e28c7f1791422545856504a15347cde98d09228cb10bb1d429c6f0bb22c2bd2922e4f83e82c8932c21949988108213422a8a2723888d3421242a8a48bb11a23c2a87f14e5286910e644b4971172152508750954a4b70589330c2548850f22343a9291aa2e46d0b92e2232588539421624f96510e12a284af16eba84f88f8a9272134509292aa414348552dc488610931762044a87d2660fa2684a8a923e5884a4872dca718d2521b44697214e2445c88d16e21ca789c9625251730420e538cb0cb56c4e5872ea1766094515e1f521)
(br 92
(k 8 27 0x22c564a70f656ca184dcb123e5cc3d86f1b44a499a0e2142e89491726e2ec498770ba5543a9692e21e4a68c12424cc4290223e29c4395b1764a505058a8a5288d1073545648a89d14a54824c8a92f27e514a4ab22528291b14a29c4691e16e2ec9989994a2989b85308156c1dc8f04991e50d730772dc8d8b54ec29c5248f8948b14ecb987b0b12bc48c9b0a12ec1d4ad9268a97107711e2662c4b714e4e8589392aaa683553924415e6a8a712246cc489b0d22744090a0910c2276509aa5a9450811292c421c9134256d050bb9261ec22a5b91a608454a1189544534b728a2744d9520bb0f2508b116e1648f89d2b623c544a92954f)
(br 87
(k 8 29 0x9297609b5741f85b146184488fa14c538519532d43782c4b72424944292916a29ca515d25a2b2948f630a1dc8c9961622e82c51f2ca272494a492d22a4a4d095112623c5a86953c535430c21bc50ccb5cc51465ac62522a84791a16227c65a5e1628b85d85da5e184b195924a4a50509346c04e89f27228d1f10651447d330e24643c85524223c7d20a5b85b8a62664544d95b28644837a521845755706586323e5888f0f65a863cb724c2ec870570ba21c3b91b0de2ec4694e0cb47c478b510e29ca54ec53c174a70c2234528b50a72ce4987f26625a8383b8de45cd5)
(k 8 22 0x50c1dd1508a8428b6a0a94982122ae8aeab20ee2a8752364844a4429ab2d4a7058a66a689d065aae21c428a78ee24c258612665d865ae623c5188a91a13b13b574b709d20444844ad62444289d89da322d64494e49413a514b19192362d2a894ea78574a711f4e44646b0de1ec518931651fcad85ba869984f8b559c13b2eca71212dc9513b1064cc4489d8ce196359250de58c428932ce53ca90bb10a0cb29cb526c152274b296e2150709792127c449191520a74ecb70d61fc839252669b89d8b114246c9092f09f4a42d8b724a4381cc4f88d47c2dca913621c8388512a2049491e45ca5)))))
(br 139
(br 83
(br 112
(k 6 21 0x4dd2913a284b78cb272594978a92be4c4244b124a55c182968b151c578948952d42dc5c88b1962bd110a3a5256943)
(br 142
(br 101
(k 5 18 0x2520379024d8a927250c9b98225a488d514a2526c8948e618a8592106a9625781cca52dc4a515)
(k 8 36 0x13607c8c8ad12a67c9314a1fc4c89f2ca0930988be4f98915a464a68a926c859252864f45857510b5a424cd90fa2849c8b78b146c2c48d16118a488304932aa55c22cc50ce2341e89124e214368a92e425a628d92641d43e9270de1e42c8c512242c8d8952954f0d917209c5714f126126458a131618c528d9266046858830ae264b291b2e6bf83f8428b922c4f96572c24c8d8a92ae29e24cd925e3988a8295392e4d50458d2316b887f2a6464b28951aa35827aa185ca624843f8831322549c8a509cb296f25a28462c859394a4bf822c9ca9e28496ae649c24dcb2661ac3e96e25a3042e46090e04c8a6428931dc1d8b113e4845b88618a1b22e26294f2de0d92c5395ac3549116546c508948b12625c89ca66236b08998912b45c4369752669e89ca4208762c298b712a2a424c8d85f2864cc2b07611624c7d0c52e4c10850c10e654a169b849895172264af))
(br 147
(k 8 30 0x1193048583144a93e2b43b8204c115a428a124209b27cb50e60608a52b24da9e4e426883306284b58572c46c8af4a4624ac87614a30457afa182bf85a8961b24683149f27426d431431672325a99d15a51c57a220b122c54972292564b59112ae2bc488d913a4b49913125a50cce895232116318af3542641a4b91aa5646b018962ca98b14a48593928602c8b24a5354f242464358d92225b85285352d272274315311734f497a52484294af0b11cc465430fa242488b98911315acd513d49450d1109d14a15ca68c595e26ca1a8e0961d4588d525e1aa2e8b74543549492f4cc29e9492542ccb)
(k 8 22 0x5891625205aac29484a5152c4b92ca24a6a894a32092354cb0d5232584a192326e2049953c2722c48b1aa26c5a92f0c62748d9192942640429c9aa4cc3a8791022c45292225e6084548b16b4dd110a118b1a4489ab132454978811ac4f9210d915d0d92e4589190d52448b15d4b4c98af1362322e46a92d2662bc4aa7212a1dc9789f11a1f46285703994a2449d28e1aa9c848a5a24a4a43c8a52bc1324e90a6583b9291b22551b0d51022bc4d8b90f246ca90b1afa2c6b586a90e1368895f1a54cc2e5432b22d258d8904c93ab28a793e2aa978b195a0ee5b86a8d68a82749e88b354498812c648ca18d926e4bc5689f2362dd211151332fa4bc8d9572aa3646594d4a4a19392422749b8b712260a6215328e5f5150b14cc9791b26e534b48d52ea5946595d2324843145a94a55d0b))))
(br 91
(k 8 25 0x21601f4d9594c08ee8e85cb2a1394757511d5544a85ca8e5bc9984399a2169e8b54dc8a92715e03bad62b49990b1325c8a499a4545a84e8e1254384810e11b24845a915284525270952bc126708578b64fa52294a183993123a4644492725a24c08ea1ac24f45796505e28e948772de1fc9990b20c2044587719a2245a8a110b27c334508c21163a89e92906e2543692d16a58841a4e4541211cccd2ea22c1b8b12c21b4af885a4e06c9d05e24e998a78454998cd0f2949212223b9ab09499acb94d24e4748c9492865784949d132484338a12222c43e89899a50c858a526e25241a8e2723648a9250fa4dc4eade19a44453d2926646493093384cb)
(br 53
(k 1 0 0x0)
(br 67
(k 5 24 0x3045a93648c578d92a63544e93ea794330617c3b8830ae42c3842996f0fe9b82f2362e449947)
(br 92
(k 2 3 0x3846a899)
(br 86
(k 5 26 0x1794a46693d05e1cd4f35662c4c9530ea51c8884f96a2349b0c1384488a51b24cc49d0b08120c6a91b)
(br 63
(k 6 21 0x18222a3346089e96a12c30a52274a396926c4690b53c2bc4995710251ca789d3846a84aa3614f26c5f1065fc20543)
(br 73
(k 5 13 0xb10cb2049b8a1132196528730cb274314304cb20c2bc6f16a13e26e5a9c212953d1b)
(br 69
(k 4 13 0x4a4cb5846a95313a3848887329e4dc528b5)
(br 153
(k 5 16 0x1292624649694d1124f4077275312864b49e8b507b354a494d584b184c99a474a991b)
(k 8 44 0x18a3040c550c570b151c3a8a526c2a40ee4e92903065f442ae661d31131584b6949232364328ee3169384ca22284448b3ab211a4a8b5af62723329395d2429483f2860d58f6b9833142444ac94324e1782c47b19c528b399f20c11a6a8de13a66a8e14f3541b1272864bc9f2bc9182c5292325a43e91519a3849091d0ae1bd0b0a9162408509820e123a4fd4f4dc292859390de48c8891927a20c4a4e15bc59ca18e61622bc275471522949b32c26c70841a165a853c5845846aa2a5249e8e123a564448cd18a20c6c8a509d09d60c9f0ce13e37827c4c9590c24e8c50ba0ee378a10d52542a83b89f2145284196218327c5f07715727c67058a8e31a5257806cab23b86923a385732be1f4488a111a1bc2e91114a2526a92f2bc7b06a8a519a4449f0cea180ee9894360c730a548c13a58a16162b786687d2042c53716a6583798246c43)))))))))))
(br 144
(br 112
(k 8 22 0x13a13a16ead93e28c4689d94925417632c4993b272949821824585d93616e838cd0b727624e9b9432b456c4e97215a23a514889891162bca68ada7654c4b5494a42254329c5cd7509317641c4a4a70ad4dca192f2d450c2ec4493e4ec22d5d0b51f44884f9262ba2ecad0b72e43d92f11aa8856d5323a49ca912f2a69280e654d295141dd3f2ae13e9c85299a49c9b8668668ee49c9b8934ec5149c98d2f2224a89493161eca99272362e55f0cd23455c54d454b407738a4f907514a90ea32e49c9ba4a13b22d1147c2ec56ca709794e568b524a52449c5691e093515310a7126194b90204bb514770a5252338ab8fe24e438b38cb4fd0b)
(br 106
(k 8 34 0x1964f481244349761fc4686f23e41c498790e210e479772c661cbc8d7810e3694d27614c104470364e46594e5d8550552748f9230f224a4f87b12642c47c5392323c2ec650e22164595209e94e1ec378650b61fc498af2ec13e22cbb10e41c4786b23e24c3788d2748e8790aa2a4a504884891f09d4643293e15ec69070c21d48a97911e1fcbb10e474468fa13a418a30a928422c2a44c439854a8656d3b0d623e578549761a42ce47c771842046d08141c4549e8a1a762948b06d4a4a70a2a3e2949398742c515252e426213a939a50b6544910f22a48e9b12f24a43a87b1262bc24c9d92f28e1744186d0a723c468530d22943d8478de2bcb92b423c508499962e48a84eca52a64bc2c97921656c8a94723e184378830fa2e44f94e1729484f8859164388fb4221634821c930d61ec8f88f41c3692d11f2bc3f96a11608714749c4c50b2ec8c8a92e20e4174af25227c5088d1265386f30e29495)
(br 74
(k 7 19 0x5d95b28647c6587711e1d46910223a0b54a43a91b26ca391f2162bc4e845494a3a51c858cb23e2744f96e5383e91a25226c8b1220cb2ba3648b15313e1fcb182d6c2a521f4498f21d48d89111e5394a0d923ab091b28a4549ba6212621ca187713641cda9a131a2243f89d22a5f43a88114a474cd)
(br 87
(k 5 14 0xa28bb4945f44954532c275111112d44d89da522e41f48f20e29c8e91b)
(br 79
(k 8 30 0x9295d11e5d87d0da3648a87530615d270ee15d24a939b32ee61c3f9532b659d110ce14a9b852ae221c176529b324a1b32ec50a22454b894e1962524e89126ea2849d25334b18a30871222528f87f1372948c8b8a8609156c9b13730611e5287f29c29c4a51f51414a1a4a2a3e21c9b8a72526645693a5a8658672a45844ea622ba554a293115213d11cca9b333e1fca19252622ec23ea682d366938aeaee11e29c2d8e60db88e1944ea766651113b4dc224cd294494772dc2dcd99311253344385ba6e45429d2912226c8d09b88d49c66891304524a18d911a23c39860860a2a2856b1372b65285395a1dc3289121614e98850a7a3351d)
(br 102
(k 2 2 0x1f4a9)
(br 90
(k 5 15 0x1292762a62a60ce4dd3b15321693885b666648b13b1ec2a4b910728a29c8725e46ca51291fc2dc6d)
(br 96
(k 5 14 0x5089684e88a9265c94e2a4204550ca1ec988a691a0814547d0a11fc4889b)
(br 101
(k 6 27 0xd223e4593123219d8908b1bccd93d0ae2242950b145116c384591d27a479550b72a49797922a4944c48e8a72343689b0f61fc3b893)
(br 91
(k 8 24 0x3994a0a23643649ea865149690b052a8a1d44692747c2b49322c2464685395a8a84688891d22c6d0a528c2ecb597b1434ec9b92d1264e85da7e2a651429d1d18c5ac9d90b2aa3b85294211d2041165397249c8c8890ca1c44188f0b91dc5090e0d911220c4794a23e42c8b0da2849f93925a24e8a89d8ee4dc29d1d08b2347d09f9434745d9273664649b88913a0eea286caa251c8591f1450b4a90a523e4f49f87728a2868a9374c41523643e94e06914329d1d0d666cbb94d2a251c9e95d21656c2e91f13a5c8aa9424446108e8b92165386b24e23c29d0723e14e1d93f11623e3b8de2a651449c8d0ee4dd25)
(k 7 27 0xa92aa1724580bb2164594e5756b11d21656c4d8a61ec09c8307d2a48f93f09e61c29c8f12628ca50b91168a85388e92633812754c9fad641c9e8a327224c8f94a2a423c8385d952194aa915252ae8631bc252574a71fc0fa4ecb90a75ad790a922a2ba1e4a50de1fc3d88d2b43685388d0fe3b814d2e48b29d25)))))))))))
(br 140
(k 1 0 0x0)
(br 159
(br 79
(br 91
(k 7 27 0x9289289922265cb093723a204cb2460de858730dbb7660cb197b2ae65c9297306618c53ccb11a58432d371463e83350b11c1f46c8af22a54451ad614f1bca503fa9ead82bccb20c15d6ec0765195136666cbd99753cd38a547cad8659069d8448669763642ec3690b1324e85b23c0fa8f83ea9e454a28c10e22245691612942cb50a517627543)
(k 8 29 0x4754f47d0b18248c2ed6b24a2d407724a8e95123e4f4949112ec608ad11d6cc5aa6e23e458608a124a2b46ccb51522c4e111f29e1164794a1c201e5dae626e3859f05716a3848f8cd182ad81292d4e14dc45ac60bb0d55ccb5963306264772bc0763045a88b5dd3b04c9250e123a55c9d9761bc7716723c918a511a4440d8a7aa656c5a93615b55c8313750c2ee56cb38072a64d82b0c61cc2d93711e2a42224b42e9312865a49b2ce2449e8cd0651cc1f51d14f55c0d2a791618cbb07096a2984dcc5222858b3a4624a26c9193b2ae2441b8a11463344c8531dc4745a8a510c162224e124a50c50d571463342185317c1dc528b560c0fe459822ce418af21c29e494af08e22c708cd132274274b10bb2042bc8aac64bc4dd1128648c0d93b05da3a444cf8472c6858a10af0772168e8e1036234a90e1304528b5ab647ccb))
(k 8 26 0x838528b524a5d83648f26c26c6b0a527421c770d928618a8396113a564568b51063548f93228e1026a99614a21c25951236274a9a6e20e2d48d9371252ec9188323e2b8578d523441c4186b26e5185289b9472721dc82a4a44865a16099136578838e610ea786aa661964e8a391f1062b9230d628e8d85d9074144093714622c608b52c454c29e4948aa8a53482807a9223a508c11452b655ca497b216535510455512bc459252751f28623a0fa294bb41c23e8e9252e42ec6c94311f2752311f24a9c851d1f2b62942c54f23a13a6ca620772bc225690772744748f142204469962e64948390e039a3aa2a5a29e4940eea79761ac5191f10b65c494871122b4838b54dc32d6108913a6696e1122c4e1))
(br 130
(k 7 16 0x1dc4888118a364a995d06ca3ac082e49116e315390811842bd150a51322dd2508a88d2ca4985ca9e5f4a884d97627c5289924a988a2907176102999252c414aa78bb1811768e8409728d82c4b992f14e16226c810e6a288d24a1443094732e614cb)
(br 71
(k 8 27 0x9784710e66498895474309391794949995128e5943d9072ec668ad15e5340dc5384549886b26e5d8612aa2e41f4a72ba51ca69020d646851266544398cd15e5b8708af2643848d96524a584a288aa5a48c9788e97616a4f85a94251c9981dc8d534205672a24983595110b4c4439610a641c4094a0a14541289f10a26c4dca50852ec568af12215e6589516a5449696136410b26e1bc6591f24e29c8108124e528538c28e94726614a92865a5e59c14d3932208fa6e8e86124e51c5ca62544c5)
(br 141
(k 5 27 0x4384384dd4f30214caf96f26254c9693925e48c55d5b0d6194c5106494c786f172234668e114a2ed1d)
(br 166
(k 6 20 0x2b647ca789b87d2c65bc8f927276858af17216e14aa7885aaa6c86caf2172928cd474998b52ba04097932a589551b28e9314b45c57d)
(k 8 25 0x92ab249c9d93912f21653c0ae39aa655c35829e57a8a3b88712729ca38a79022669d857ac23224552d2c42048d043aa6708708af2e449d0705ba8a989370a28872c4668bb09b2944f885ae613ec488d14516e7086c8c20c256856942304988499610ee31469cbb9974b455c5b2162a650d2710b32c2944ed8747c1bb5150b22a6847089b19a30ed695b25abc829d8736449ca78cd14a32ca2ab225a25a5da0e27616ead9552f2334be97714a55c8f8a293e41c938d948c56d2f2624085a50b28a4bcac8531421941964caca23424cc11453844a8cd0608d92724b47d0e6284708cd2dc27ca52aa2b4b78aaa0e47d3705289924a47d450e1624308a71b2578498e10e147c3b8538e10ca4c49ba16126288af0610bc6c88a9970f224c6092f234aa84924a102528c52e51d))))))))))))
(br 101
(br 91
(br 114
(k 8 33 0x4c852d294c4465331261f4a1857a3e14a4a8c516a5246913153496898a4a1162b894aa2284648545295f4325210d18ae4ec9f92129ab08a789d13126c8d13b66c4ec4d8ac94a49426d4d434252235313364b45092121a5f51712909b1b250c54a764850b17a12e61ca78af14e2c250861171364364710815f425d450a52f41c4c510d25a2cc389252fa4fca90974842851547453c53c90947294aa8a491a56c8594314f47c8c92d24a45d6f095132194a193d092164228c0ab22944a49d2fa13a4746125a5bca48572ca0309324cd1d5844cca9131454584510734342746917129a38846966668eb)
(br 134
(br 59
(k 7 31 0x58a2a584bca8e2f45290529a1e48c8530e21212bd291161475644b5650b11c48c8550a62f4828a52a42886b0ea24cb59370932049186f0a888a951515252d64ecb09190f24a429451015ca922a274649624586f19a2ba908712ec7584f8eb29c8b82bcbfa762e21e4499551c4409371293353302c5332ed1d)
(k 8 28 0x9609d12c11c6914c265152a20a62b8259232c44f82c48eac24688e90525a51c8b88d5a42bc4091d19a5a45088d22e9988f23e2fe4a42a87907d2d40d42595e2049084e8d216a498589291cc295331130968a890ad2252468589d633456c458930b22f43491711a264389212528e91f05888d494ae8510e2204378732466547588b08aa263ad7f2d24148e92d25223a9984cc5aafe24c4686917a4848e8b313e2053b0a53348bb0a328a7044cb124a4b4350f2144b09511421621b49289712c5e8812421764f88d0b13ac3ad1d1290bb474cd26c5c425a4ccaf0d24e4b10a24844089f3562344e45d9d628ab4857a3a1512d5290af346a387596645d19))
(br 139
(br 112
(k 2 3 0x1521dcaf)
(br 102
(k 8 26 0x3c8e62ea859492ae51c999ab30e50c53d3f2464b46288886e0734444b14f4544cc9b1112da554a192d0c626c548469022540dc9f2fa06e9184a8c22ca998beb422e28a90b2749c99116f4841254456f2664f4a1a4e2425784dc2989527a1528a93a26e409334c4444a79592162d42649312e0ada1651d4f4c41b84b098a1611aad94935a19cb2936222318a789311206e4c49d27c4a840b562662244a83c88927caf27229e1264e8972cc42ccca4e13d275211331028e84f93d4b529)
(k 8 26 0x4e46ca625ccc489f29648c908972922c2159222b093d2864cc3988892509e6c84f92e26c64a6228453521274088ae227a9892d2b618c30886524a38588c5254465332bc599214a422cb51025bc1732bca692328625c59826294a2a588bd51c3985fd292d42744b88f0fa1cc99ade29c24a57b121623585795213a4089eb3624a4544d8951525bc53afa06729c359ab13220c3e95530e5d4368a92f22549688b12e1948a88f1364fa4e04c529295272da594999712d2484ab9552865848c91527a4fd0b14f0954a4c586d0bfa524848b4742521bd22c730464f4b096f16a6ac388a112e5284b11d4fc604610da2523c84c93a0e68888ea424b537)))
(br 144
(k 8 31 0x8d09d222929292da4c4eb2aa11a6c8bb28a08111a2d64593124a44cd92942762525d8d24b4a286d22a3e8a29792a224caa9252f4224af12a25225212729c9d0a19764fcadad6276c3893ac65544b8b5a8a2528984ea6213a57849ca295b5349889b34e9293711923ca513d2f42f46d0d928a4a4eb0a724a444a112914e26c92a2a252454528eb2549f1450d909d2ec9194726e528a712a454a9047c9d32e1dc4448f28a4dd252aa2524a9153342a213a949112b65d8a919a708ad85847087d32e19ca927e8a9290d226c22ca527a1765e8cd4744a44e8830fe4946c8932b651c8a93f28a0ae2f49b12944c4446d19a5a856c5a94a5548c91f27a14a27c4a8a129c274cd15228a49d2507723459894a7e1452d44f8b327e5e814a539763649f93d2e22353123a8585745e95125a2bc9fa8a44c2745790b4949b9871c22ccc9)
(br 140
(k 2 3 0xe25a8a9)
(br 164
(k 8 24 0x12907f4445d95524a1b28a9512724b4a285d8d91dc1dc8f1250b116523e9b93121645450845ac28e866ade5484cc9c85851d5148294d2a45091124a25a36529129314af0a52d42c4889d62ca2949291d25a5e85e8d90ce1945886105e15c4994714e4cc9396f0e625c5a8589d62bc2f49526c2a424a6c94a23434888858a522348b1324b429d1d1251523649b94520a3245e90b1622545384a9163f87592e598598948408eb2cd2512e2bc968c916225a458610d929c398bd0b317aa289696a19a2cc991454cc334334b31d65448893316a4b53708b5853d06692d18aa296f2b2534a3961252444e1)
(br 89
(k 7 29 0x16522c9d5752914a15d2e2949433022952508d5444c55f2720234eb22cbc9613025444a89f1324e529314a694523a1431a46144f8652343688f2be4743796128a1d45288312a564cd07f48c9d892a2634ea392d09e916494b103fa3a54892a2a19a4f50b12e9f8a7)
(br 176
(k 6 21 0x25a0994c4d58792ca2352929a25aa195527204b17b44423d5b4c43088b2fe1949ca2a514a39231314f448d132662d4398eb)
(k 8 29 0xe125a4c48986911a42c2a5051d61373344d9130f22524e85291619a288af13d2c43889484c93a5b4ba9552b26ac4a9452d22ec589133ac23e948fa24a25275aa20d907d274ab96d4a48593722655442d1d12e2ec8f9692b223a4d894a8a18a4753d09b2c5310af1d64ec89866a3a4dc98a7215e4ec3590b0f26ac4693d19a28515092892969514b119a1445088121628a26eb49254744748d06ca4a75853c9d10b4dd310989b22bcae9130b147c4e93b24651c515512942fa9291511622a57a7254853d370a14a4928c94b415253d1d2164ec7597a09710b334468950c25d4c8a3a51c9193b0f25748a88f1b24b45089d2625449e89b2529989c9152d426e4940fa1d43599a0fe25cad877262578952be1b49d0af1bc1948b0928652bc991361361366691e2524dc2d8bb29620c3689911640865cad8d226c5d8a117a544588952b275829e98a2a55475a7617625d1d27c998b54453f)))))))))
(br 87
(br 106
(br 129
(k 8 24 0x32a4a2665ac548b5302244a684f5055cca38998b52728f85a8a919527099a8e8a8a399529a968a885293f4f4bc96b29661ccb96d2aa18aa78712ca51c7714727a22c9986716a2a4a692d5840cc64d330de50c1dd9f2965c45353927a2d449c8b1714951909915147c465330de2d44584ca4a2545089e9224b86284ea7a454465612665b49795545c08ba8e50cb3a4e1fcc194b2a24bc9d30e5e42e9812d647c8a88a91f1f449c8b0de90897837a4a7590d)
(br 134
(k 6 20 0x7104ca8e4eca923a47c9495126619c46851c92a2a56cbb95f2a24cc8f8fe2264745312e45c4a48e8549151dc9695924a59c8f8b12865386487725a4a43c88513e1bc528992a21c45897313b5648b89716a2ed19)
(br 139
(k 8 28 0xa92722fab897931a65cc289714f0c54b5192c2a3822a7a27aba8b5131574464549ab0c2554c49610e260521090a8e60c5cd5f55c4f56d15f3126945098524265cb6a7e4bca589e897a624652902cd3d5b4d29852726cc92831854a8e02b3154f1315ac908be96b2ca5a4908e22d64e9b35cc5b54b12565d151392321f4ba95727e2548a8574b310a164458710a513224427c9d1169e87d12a29aa78a39624953109ea62b686550c1f41660a58ee298b50b21143d9295cd210fa254508988da30e46561286a38348c62a46cc6489e84548d51c51c6d1a4484258912944f52f13d29a8c8b5a862549681ed472a4a70a394f4549794b2aa262928a3a322629e8711424c82a5390c94544a9550e22629492d3144f8458368a946465d8725e2544f9629385895b11627c4a8a915b5acc78a55dc2ee9e9194cc2a44297d2b60ba18a37a2a096969290a54851d)
(k 8 40 0x9794e15ca296523a1ec649052b260c2cc7f14b2861bc454c931e23c508912f24b462c9caf63aca295b14a4fcb395d51c34298aaa10a49c9892d29a1ec6486f2b24149791d1061e43891908a1fd3d0994a45d8c506d2c44551323e194a789f8bb27c18a3b89094a3e8a3a6614524e55498a8e5344c809d4c42a5512ce20c5088f2343e89128a13a12e298f63ac9fa8e294ae848976b985298a56ca18528a91928c8cb96222a1fcc59432b64f93323e01d9d63baca0a549c4b8ca152454bd94324e27c6291925e8985f4a285127e4b437a423acb289925e27c58a7a0fe25d1d07753c8288a8794a4aca4a05e1dc1849489d122538629524cc9509712712e4e96a143048a769e864ad65e4c18529769083f2ee14e4b83da3a2544c89f13b15c27a90a5253c2ec6f20a564b29331623148b))))
(br 134
(br 139
(k 3 6 0x19a4c85394a27c6489d)
(k 8 29 0xb512d12d454b394351c929131510e49f89da3e2329485d5649988d1734144a57d04887d1766349f9672e65c492892a262269c8a6b2a554a4a8e24a8289da664bc175291d61d61dc36ec49030cab129794b286a289289116a2554d12f4fc1dd3923e464bf92905493927e2babca8e9d8b9916ac9622b229c6f04d9426689d97d2524cd1d12509d24a8a91f05d19c458bb0cd5749f06f2b2454a394b2ca68caf94528661c5742c4bd96d14e25cae93227c4685d2be4652f1594e44bd4d0b1414908bca3a2ce99ac208f9523e83197655c2a8971ca2143c9290a60ee1bc7111626414cb513b4644cd1d09da322c48e87d2524941894e33414ea691f22663466871176475210b1284a509d9470c61bcc4a8a312ad8e514a5943948d13214526d150995cc6252d08293694894a3e25eac8488a513b484d187f1821c45899525219451d331ca5751908aa76464908a294d4cc8f9160ee92826c7744cc9))
(br 148
(br 114
(k 6 22 0x324eb9bd14e5544289d0995c4ac854499144228610615843248d12a33429ca523a2329781c44e8972ee51c8ba32214234573125843f86124a3344a89b4c4908c1)
(br 140
(k 5 16 0x628a52b6ae92d30a14a9289890a13aac83096a29a4a9ab0a524a2145a8b351c28e93a6625a8e8c1)
(br 139
(k 8 23 0x254419622349093949cb68850772ba4e8891474f42c451d313242721a4a71321c49f91612f4545a86512a364b311d09896b29c458953569387119a528b693e162929830b693e4542c93f0e6564a389525a524588c92964955b1110b1304234d909d4c45292d09894aae8b590a0f207d4443b8d2224cd1112d69385389535a274428cd2da624a5a8e24e1c4888b1324c508d0f66048e94927e29c1bc9f0a548460865112494968b1384454a588b27e5c4b589b2b24b4a69652b62ce5ec66a6222533)
(k 8 35 0xa716a01947d2942699730615c8a9552b612c3086f57449c8f96d25a4749d95b0ae1a4379c255c2748d05da9247cd927a176598b50b551c25e5291d13a4f4968b518253a4213e1bcac8cd2c24f4a38b514ebc87091127a56cbb8b514e51c7f09f53c23c1fc4e95b28e5ac978a7484c911d13e628234c516a928539320629760ee3f93e254458284528860bc8d09d0fe7081da3e3242ce70a4256c4954712523c5a84f83193a4c8734fc444629621161623e8530c20ee3792711a12c5a89728e29c3d8c91324d933))))
(br 162
(br 130
(k 6 21 0xa71731272da2ed4723e1ec9789394a8188906d4f41c4398ba1034c4b30a522c1fc6f2b229e2cc51c6d23e49cae88f27a648a494325413aa386f2b247452ac213a4f8c1)
(br 114
(k 3 3 0x1322b25291d)
(k 8 30 0x6102e8fa27c229571dc14ca511625c4cd2712529a59496a8e12e348b514e1765984945296227c9d2322d627cb89254842cca78528ca25e589331ec13a529c20a914a304bb18a51c3087f14e3785389d916114248478f624abb965162274c9058a3a4845a93328e274708ae27e16225e9094a15c3789713b324484e11cc5c426d212662544f931232187484b493926266c99a9a27eac89f94759470aba1254bc9995f2da50c2b89524e25c4fd3129e4b427e3fa3a2c253ca192d2749e91f14a22c7088913f27c6491926425ea19832d657cbb82c4909310fe624a694b4bc62ca72e625ea1897a4e9296117756c29d4713153caa94916728e4cc9394322a8f8318b89472c53d12129a9c8908b39473246f0b10775349e9a70de5ac9f147147564b595f29e294999272b647c9911528649cad91f66c264564b14b431250d155940c61ec3b9770da2a437a8e26416551ca71326489f116494a193346503)))
(br 164
(k 6 29 0x2ce45cb59512b652c40d332ca5c4a6896a3a4fc26d3b584be91e23a4b53911d4bc1a549c9e96527e334be93b2724bc9691d2f2534458b314a478ca3948f8c90a54849892520a3843789f)
(br 55
(k 2 2 0x5391d)
(br 112
(k 2 2 0x6291f)
(br 130
(k 5 21 0x18a054a9e9894b2e24bc4a9852b209f53c53ac222a8f9992f24e93d2d21472755d11649460933)
(br 142
(k 5 15 0x5891918ab093b099394a791323e50c9298f22227c1dd3f)
(br 88
(k 8 24 0x1152622c2a38988a392d4556b1a313e5493309a0fa5d8a503fb465a85d88ba2ac484c5430dc455551312fa9e88aa3e24e928eb2261110a9454ab91f25e5345a92d14345c9d08ba62495a71121942744447722ea784ca2611d3f14e22c2322b28b8c914f444c29633125c4d18452ceb0812751ca7a2e4bca893d29a57425511192295614c45ccb594b272aa8988b224e928548b2ac253ca692d2b225488a7e05b4c4a69391924584550347c7591323c51d3b)
(br 78
(br 146
(k 6 21 0x538988a1897a2e44c9f9712724f4c932a2cc4bc8b898aca528ae8da24e3e84455d2e24648f9323122cd470b887f53c6c88922622e93ab21152b68193d28e4d852959206484a95f4348e5)
(k 8 33 0x8ca2e51cba85298a44c4a93f206394535553424f4999150991154c44849e9332b6314a515d464b28954449c84c8654994c48c8951424e5591310e5294a893f26644c9d9592ca2ba88992b091f04c5432c25c48991f27611a9c89b24e465150a38a74546693b1661f4b298a06492728e2cc3e9594c449c992c25c48f889454329131142b64e45652f23e4646c9512063693b2ca9e98509395d23e4649d84fa7e8a95211145ca195123e464388a90c23ac8993b0fa33521064a62334b28b30821c4c28a9272484468a721424e2a4995544a8ac9ca2ba077325171ca4fcaa94a26218948422e10aba2eeb58aea9e30a2294a11a549590a7554308e527e4444aa9a2221329796abe88a8ac93f2ae25ca59271761fca396529a1c42a8851369893b16a4bc9998511540c2628ba424e4484c922629a2225d51710a4549e9654642c88c92a3948f8d22ca4552d))
(k 6 26 0x16500d4845094a234308570feb08c90a7ac2449132725649688ba6629a628bb23c8f93f08b8e523e50c8c95d0e64ec994544f823d6113e47c5d8c940c928364938c5176224a891e4b429519192484a189f24a47d11))))))))))))
(br 83
(br 117
(k 7 28 0x90a7a2caa1891a2a4349b89ea3a2928f8939032aaa78869322425355d18a11f43444503464151534b288512a6a427d3d149514bd2424748a89d145264aea6224227c8ea4a15f2ccc087d28a2549c93722a2443388b2d64742429e97a47cac9232da17a9385491d12249cc796b246b094f112314a884ea326a829627cb35249387d23a1ec3a89d1123544c91913623529)
(br 112
(k 7 25 0x252252448d511e5449c89d06e244b195d08104f92f26e52cada525bc8f90b2a2104c10a291222cc91262341dca517a10247a4225a484a488f2529284bc85a42524b791712a0dc478d52a426e9088929239825a8b9372c6514c15840f21dd214ec48511)
(br 82
(br 106
(k 6 27 0x5089e96928a464c188125e56c3785d86311e4bc409661dc2054723e0ce2744ba164a42042b22e908992662c44f90d23a254468c5)
(k 8 32 0x2a212540c224bd2ca5a89513e5c44d84e902292464d92724ec0c64e96f26e124a49632760b52f44589d1cc4885bc5a93a22ca896316f1ec57473292a684093e1666c85e848aea47a4226e2744ed212ba13a8c89ba9e5944da22006a3193a5d89905626d0327a03d93a62c3989112a22cb884e8d25d9370bb4bc3389313e2f49ea425244dc8f222988176ae89d2e25d4aa84fa6e909452324c46493329e4e4399592cab083994526226c9d85da9253cb088f4141545a89527a6644e85aa165ac8f893a6222492885a9e26c4c93323294822d2711909d49c9796642d171432a21768ca1a0c62c25a89b1024ec8294521a588938baa3226ca290b30e5849090d47442c8c95d2c24344e89126228a5a92929e45ce512912f3948d0a78c91b20de98a0629a8b85120a0de478baa7622e8e89b9312c2624948552164ec8e9494444c47317a2c4c5))
(br 106
(k 5 16 0x22c8f9252165449397627c27c9d1122c48688d18a53c91)
(br 77
(k 8 29 0xba17aa482a8da17a42881a5a17a908a2ac21dc458e625c288891221e43a9110733244f91703e87b2725ecb120a24c9d98213945c629490b15cc8287f0ea1b44889717a2a51d1051765141ed2d08b4749288508b18d474304b10c11164f9172fa51cb7a9228a9d9110bd1821826493d2de22c88a4218a20a608f228a4749309394523a608b124a4cc3993b12e32529103242ae90226446813240ac2554ba96522a2346288524a22c499312762d4d90ae8972f4e508b11d25e29a56ca89654cc9491503d8c6a39820ea4888eac62a2ac917133252b389314d1212f4b515d2524f86092e2648188d13b3950d0950495312768595b2664f43992d0fe409110f6454828c51165949489c8bb4342047522e2349d)
(k 8 26 0x14b2921621211169b9763b83ba8a2643f84092e15226458ac2182448a29171cc4790d0bd18272810a6c93213d23c49c812c41025887a16227d45040a92258790de124508751173044b893976274454274bb24a524478990de2c4399921020633249d0aa21454a4222a1764e8994ec4448d12124c22e609872c65e4998972ca2349c82a48122e9b89922a5143984fa428e88fa1a01d581264a595922a2542485d12e28446a3a3046490d3949114916f45cb5))))))
(br 75
(br 94
(k 7 23 0x49c478750b395d242a29312049b0812941428ea1a5d849c9895d11a1ec3a936285031191828f88195245c4c8a28a52d42949304949b16a28a348552ec52844952234485371654645750510d1d48e96b0a1152204931328984f8c10ae184509c22264f42d4a51cc1cc4dd1d14a728d50932a22a4eb)
(br 112
(k 5 16 0x42c14a45893b2e1d447c931224dc4496119a12c5088f1aa5dcbb)
(br 90
(k 6 26 0xb194a09294a1ec8f92d2a4868cd2442951922e1848184c9d61228893d1121a4132818da1663a8274a522c14252a5215d294e50488892864c8a50e54643092744c22c284e51764d895)
(k 8 35 0x24c27caf8bd89342c3888f2c25999a1ec898750c23247588b1361f409d206224c92264096f2c21944a96b0de5243a87b26e2065089f1d6226948c107133449449529192194608952cc44d3f09b43426d1d2ec12686a0a2e61bc1b8eb32e1253358523258482895226324868759172444586111e468a29272de23c889370de1ec9491d27e285330939190f64dcb589f25e1bc8e89523e4a4eb206244d50cd1151668e88b0fa49c6a905136548394468812623ac19423d611d64f4388391261bc4f8489026c8c9142274828d52525993207107d10a8186f0ea2446c83e8409750e226e0a61ad8b22251c9d40c328ee2a2a492906c87d0562852508e4f83c92a06510a2542687513a9391624a275132ec17c4d88d2c61d50d23a242494469110ea2668e83722647c6c9633869f89f99a23c7289922e52873))))
(br 112
(k 7 24 0x1210bd1424844948582aa90a16938aca924f8a6a720a8a4e4fa6226e8e896a9e1371dd11054a7ea389fac213e45976254ab91709f8a291d26e574a8a4e58c9d94f106584cb9770c13142384091613c4a8b122e4fa52126338cd)
(br 79
(br 139
(k 8 25 0x4c4c518223a5990d25213a2520854c49d0b293a6284f12922c315112944a84e93225224c8e88f2c42c43b19913a13c468889225d45893f11656c4992d26e4089394214f244a90375bc608573644a49890d11e0572c45487912223d272221d452936122444a194923a1d42453709b8c525a49c918932862348505b05321656446852a06444498864e9660ce3688e9120674a44795f2de4dcbb8f209ba7e6294325a3783395224e5080be4089d246598890b3454534a93042522743688525a304c513c4d90d1326684e8989621625492125a45449d1d1aa434468a11f440cbd)
(br 146
(k 8 31 0x12927e22ccb97614a2a53706518a13a4c92314217608f514371450b104e5d8910b13652706708c23c51137444508364a91222ecb79450de214ba88b0f24fc812941e45449e8b149c37905246144509aa1312229396f27e28449cd917c0e42ecc528a354379662342c4408b991e4d811847d4312242ca49312722ea5353713713731432949444274b349c4d88d61c1362ec229622cc6a95b11d0309b1764443c8d52625e81b2a694a19cc388d2e258c8888594d2b624c8a8d911a5c4a94848681496654d1129088d1322a2949112b21b25896304d9769f85297a17a9b90d59c4c45d92d22256c9192915c0ee1629488d1669f9450ae2f48692747424e13a628bb29211c91818a9b86d0f2a784710617c4d8914442b88f0bb0dd0323a4a4b38b394514f4dc489234fc2443c85f176524314770ae4b46f034a223e893942053294a914d4844c90d3342325d92912149d131270fa264eb)
(br 144
(k 6 26 0x12729a4a43553129227a1512224a47d2d21fc4f49149c8c8869361153553118351496aba0d5575790d5113222458de09b4a46a8ae28a28aae97a5d84d9272622351d30e3ac15c32982334338b3)
(br 89
(k 6 27 0x7729228642d672066685246f2be61cb39430e2574889191625448a84e05099a9f90330e3049192d2be544a18712326c8d553cb1866a263ac4e84717a434bb8408eb24424527)
(k 8 26 0x9b92720a0ee49c829b21fc328d51374a4204470ae162338a128a4ec8985d8d528a8e85d9d60ee49c978812624b49b893a3a3acd595213f26e88840a5a5144293913f454b38892ae2843399a2344b42eca92221372a41494fc4a5672265443688e9372a48c9111dcbb13f13c314270bb3ac2ec7f53c4445488e27a22489967122454828c111a4444a83714f152668f220a1b28e91115c3049494215224c4d9152ce4443687f2f24b4428c11aa4a4508eb19c6f042ca90f23e83e9d61a4338ae94a304bd047c47c48a4ea6860a7a819492464b44c4eb16725a88860a3a23a3ad1511123a3acd925206e0a93646722a4ec5e9031763ad3f22c2ba8a9292a24644686f1d647455cc123e3345e9694342c41b2589361528e85f17a3549487921a44c4e85e9d633499)))))
(br 102
(k 7 27 0x14f22e1f4408a10de4a422e6282b61dc8f93d1668e9752c26294a166948378f622e9389496a092a7e5290321a998498c54442d4610b32743e8a113715227e8e881a4e16a5f51713a4a45650d1ca4c84747288927a5742186d2064343c89d1424a440d112645704e8731322147296121a484a51021662287f0c21f4508d2077314bb04e8931d64543a87f2ccb08891362849987d1321cc8d23c4ccc1)
(br 89
(k 8 27 0x2942a44ec4e4710ea5a8eb11a1843486d0f22141d46c8de2ec3ac468a94942949d8c922248c388bb22c8b82a4d925213c758b122a1520868ba1609d3ac450c21b4458529ca1e45da620854c43690b1ca054545274498d9294b50f226e5d88d4f4232728529524546288d0de184928371768981b84f0961d44850b0da16a33840ca5114968790c222c2944312144c264691769386c84e93249c3786ca2e1842948b0da1e45d8be2162a4459150da4b45d8e54748f1110be3f83292f29a51c5dc1ca6293242c2ed5f1272ee3b83acb11761f86c8e54bc1522d8899caa385891d09d42d1723c16225a8b85529a2ec3f85898a2541fc729a122e548be9164785da462846109b93a44c535272e20ea888eb22e1a4b509392523c10d1710222c0783f0f633853d1d14a4988d0c51ca264c924413a5288213a3ac53)
(br 96
(k 3 5 0x4cc932a4a78a1)
(br 152
(k 8 31 0x18a5494a28a4da4a137574364b145c31451cbe84524a1a44589d26d150a50fa8283492f1bc136818f61623a81f48c96240862826ca9364918810ea254828b294a1b43c89d2642446c4a54445f4978852c659c36a3a03f9b29b95b24e51c8b91123e4554909d16294823a549b24685889b13a498d509b25e2348f8a2a165e91308295b26ca493729e0bc3a8850de31409b2a5452f4585111494744fc81881254948a79aa4642a49d2ec0ee6a90322e2345291d4845849489328a3548e8451024845ea7a1527584e9923948f)
(br 65
(k 6 25 0x4ec1f42548b96a14a458690da2048288d18a16248ca698b2a494a4e2845149f90d2f42c51d0ae3948f0ee24e758410a62242d49b)
(br 73
(k 7 21 0x2a42a4b5222226728a123c9994f1921764cc469192c46282d49b145394828670bb1ca4dc33a4a4cc2264648f53c88886af65e8d91d61522954908ca8e434998371762ee4cca78ee3acaba760fec79171491ca3ac90a3a16a45891)
(br 100
(k 5 13 0x5d89b2b25e44090d26653c4c84d92512a414888610f2434bd09b2c48b903)
(br 82
(k 8 32 0x10b2c2488a149c8895128e11c338751255244942be8592f08b45c464a6a722328f9112c2554116aea7a4dd272e22c64dc9c877524b109d22e4c89288b1b2828a287d2045149508128a5e80aa929525144693d13a1c48898a4fc6248b96d11a42c979752321bc259632ce284889274742f46ca761b28986ca5209651c8189923a1d45e9170ee868144b51222a42251d3940ceaf91300e49d2a2445030b20d52d4a91022542748b49c1b8470b54dc1ad490ee474729294842424485e93f206859052524348e8771ca2044e90a478bb)
(br 94
(k 7 33 0x2ec17615c2187f09218c3a88918a2344586d1943b88110a4847d27a444134a10be42c339172061764ec3f840c45a4a574408a149c4289290d1dc54450a0a0e2368819192242d51704f22e234b396d27a8888891942c19c8b88b21a44c2aa421452a51d03b9764148b939222629361e41cce504d9762146923c4a8eb)
(k 8 36 0x16248812f0da92854a16ac858d4d5ac3482e8ea489390720bc58d191334449185da8e819052529386f0eb4dc8986a8994fc122a4a7615f2c48ca1a1620889232ed032922649127e1bc758ee0759452ea51d0308a4ec9f9132c43ad0d1324445088512a42c82929204454898589d61d48292913a62813f21a494a92ec9b919142588751812648885f0d21627586747415202ea3a6c89d28e3149196242c508d521a48a2e23a4b49e91725e51ca894513a4a4508eb3942461bc4091712a4747b1523ac39a4216244c2c4eb2348f0a3903147081952554cc8d927a15240d495649d88bad624e91892aba594b893f0bb4342d49c9190a9454938c544c435290969764351d1273acb103ba1a40d0509992d27a8191d27e8888b85a8a949c5d94224e45c6d1171bc0bb49cc597d2e222c0eea2a3a588eb1334640ee5da1a444155051424a48b86d10a1e4810c53948f2422349b))))))))))))))))
(br 117
(br 93
(br 90
(k 5 23 0xd94fc9f0c65d43d891126254a18a712e4644fc550b327427d5309f3345b82dd252a44f4bd22a2a2868c5)
(br 146
(k 7 29 0x1370d92cc518a11722742c86d1522caa39230b312217c4486b1361845c87d23e2849b8814fc29a52a424bc484970ae1ec2dccd11e0a7294489191524c48f92f19a4f8528ea07726e50c204a94fd1d11126e4982e25495e40c9b89f12e5ac8f88909f48c27d2f0a947418a1f4af112a98a73541b2598a112e2dc4e8934a41a44393d09f26c668b71291d44986ca422e447ca95242dd0d)
(k 8 37 0x40ca79872461ec5194e15e4b890af24ec3893d12128429c432a214e8893f25e2621bc6f5215745e4a793d23a4f97a244448222474519215d43c8a7a8a194ae8951451846297a2244f9020a75951913a45429d2911e21c2f4909262c44a42750309d0af29c94a425444a53f1260a74853115327eb2840c6f4f425c498b115228c3c92313e5e829d214542bd1d35426e4a49c8af08fa229f8bd08caba908892949888885794a4a8579262523283c8ea2529e8a7852a42aa854962222485150bd2422c57911116216e538c22428e9b204fa9e44c9b92f2724c46f12614c3091d166484cd0a70b714e9491d304246a793b2aa17a9c93724254c8a91923a3350d)))
(br 91
(br 102
(k 8 33 0x6cb287728e5843799530a5d4a792323a49c528312929661b4908754a45690708104e88115a9b89f20e44ca1897222358204a528e50c9b95509d5948588727225c2e84b89f8fe4f4b09210ba27a4f93911e21c690e22e4569312cc368494b313e4851d065c8ba4a27ca19472949e9312c241c5688918cd904849d494368c52aa514611172a642c8389b2864e43c94527a13e9f8610da3147300ee47a6e26c449610c61d4368452aa4c48391328e50cd926451ca30d91664748baae222484950272a5ae625429a9b95d0772649c9855944d8b9afe8b89f2be0774a5472ae48c889452264f49313f1329d84d9592aa574368a311e1d42cc9f28a1a43647f12644454ca2923254309432724c49090727a2e456a9222e5a90d)
(br 76
(k 5 21 0x2cc85a3a194ae88593b29e1fca88a72aa9894524651c5a8751122745891922a4949490d)
(br 134
(k 2 3 0x4648e917)
(br 98
(k 8 34 0x4940f2295534a49384088729c338610da2e4478528fe4e42e931364498ab9820272aea6e6b4859952c65b44497d0f248c9396128e614b89b25293f0771269895509d047a7e51c2e2604d69890c6348550ea21c498812da9b84ea6213a368a68f26c95511215d4c55717130455c9b4a51708b4ec14553c6ca5218c3594b14d50ca393b2b62ca42c3194b0d615cad91e584308650ea4dc918872721b4398931824f498a92026d494a4478aea76458612ae2243992311729cb109d09da5245a2a0b2a5245957094a921c4ab9472b6204b09430fe598c1226262a284ed294549188ba324a845c8b0da514ab94b27e544a195b27651c3187324644c4997d0796841c9891025e85e94622e60c4994b1465149e93b28e50c8995e0d953cad91915e23cb5)
(k 8 35 0x216909132b61849b93927a46498965252204a291d2f245c2bc7f12a0ea0694dd1d27648c8c8ad11a1949e94520e48440911226498484a557414a2cc5389712a55c45d554dca48aaa8e5c442d530955749d94508b03294a1d4d948423a4dd732d69392305aca52ba6ca8614ec2842c8ea865144995b22e4d86c8de24688845a0e2a6a8829c2b555142909272a225c608af27e48c6c9314f40652ea2051712a98898a8e5c4a994314a5449e93b27241ca28a3a46a7890a265e866ca6aa65ac8b85d24651c578a112625d250932764486c892a7e224a795128e284498af2ae4ec4452724627e8b90b2264dc549592624644a8811574a4b293a0b308945ca19133048c8af20e2a48888f2ba5885251711e464928a912a5a85992120e524899311521dd15)))))
(br 87
(br 98
(k 8 31 0x35406f14e54cd5074188892922ca51c5187127254414554c338932cc4387d11e1c4adae62248b9972952513f2862c88b92a26c839130a7a9a11a2c91b14b22624a1fd4326246d6511765cc69792a20c51915d4f44653b25e47c2342d86310611a54c9e83789351c9d93f1165f4bf94f06914711a52d531a545c438710ca4e4a516a598c111226c2951323e41d290a691727658c2d8872364bc94a325889e8a7a2e21c58a2a14922e928772a641c538930ae454d083923e4ec5892f13654853d5527255c329831b2534a38831171dc2ccd528a5449d92f2862e6898a3a3e4f4bd)
(k 8 22 0x5a95d0794444c8890994751f13623c599190bd2222cc4f52115227a8e89929c27a5e9aa14d23e554a7a8e4749e95d4c417a988630e2574448b52224fc90a2e1112b2534a89312aa5386116227c3886516a5c8b894d27656429d1d1322768893d1622d40e25e8aea424751f08e97a8b91936445c4d88511e20ca28892a24646a8c127a2d52f0b94942244995d232364465172429489e925252294539112621148b92121a1dc4a87f1362345493a17248515))
(br 75
(k 7 34 0x555472369895342c12142c8d9572925f42e9652b25e9314f43189b9b228ea287115226c4f9130a3a424c4898d90f2a188e8d949c63ca38910ba5944389f2b24c5392a24348c88ea2249429c6c88d2e43549d0934a44dcab927272514349132a64348893d29250c2d4d924a6686aa2a17a434b1)
(br 79
(k 6 23 0x53a8a27e9e8bd1314744f4b11292d4c12a22445c8a52ba4449084c54f16a464948a5364252a7894a2e474cd21a17214e9ea4a1b24c84e9aa44c35515)
(k 8 46 0x13142c5293928e1bc23cd92ee594a888d21a2748c91525214e928595372924e45c91328a4ec488524a696d2a2554c49030a753c329614dc1bd45092a2eb3845b1e28aab91314946c45d2707e292bb80ee4798b1a47f2be24aa3943034a4a9f88ca7611e5253909d116a98488a9869364535030de49caf90b0cc5949d9431174648d2949e8bd085849a9a539291224ec9fa62454c50d9252ac817a9e94e888314a5052d1724c938594a43093d33423c6296a0966843895b28e464c7951272494949152ca55c568790a72742e9591422a49d8b5081a9a54c42850a5251c8994327e4943f921294318909266a823c499aa22c4d8a329a4ec818d91422b44887f0c508129ca511556445c348ba4448988d21a334870a11472f4c103b94e4f4214d931e4a44385d2fa444528cd22a4fc8692547422e22ea698a21c5189d2b251ca991b25229e6093f21a4749d8a12223645e9621aa2f499))))))
(br 93
(br 129
(br 83
(br 100
(br 82
(k 6 18 0x4441bd2526e5242292f166255430fa5bcac85114229a574a29370fe48d2103d93b28a4e81d30a3145e8952921fc158351368284884d93a8685d)
(k 8 24 0x49c910a78d242c9526212d314228c1242224919024bc445050b793a2f49c90b49423240a2a1820630ae989070c215d242988a39510de1dd2724449cc109a4e84090e2f57d12725a5845d1892764bc21654d4f274238488ba29e448bd51410e03126c9d9331d53113b5c42285959427421d4f08b2449c86d25e5443c92d22230482860859594ce87f1f414f2ba544a4a622628886290b0c4829a705f4e42e92112554c42d2f20e2242387f245370bd0c68681dc299051051153147908a21c9d1420ac2e87f16622c1b48917a22a6095e0a793a286938c607c4448691515415d310ba0ac225371821d45e84e92a11c3f90b1023d81a48b0ee51c9789392e1ac3e8204a792322cc507b28425c3908e28c2e92108126c1024345716625ca28af1164883687721cb9))
(k 8 27 0x8b27c48826e21ca788b54ca50fe2a4444528432da5a4a492f2e24e4ac97217221c4a937272244ac88b15424e88ac209f31497aa26c81b2a993d1e4bd0549b2545310bd4b46645e92125a21ca8a8a1020989111246f20a2224d8771160f4a510a1845c8a91464b49d09894a515650761222a2314b90bd2042a65e91516a284b2a5a1541bc9d15117245490879142154ac89d10e3a8969461ec5708c8bd11c8a84f8ba2a4968690915343d9712ca5644094725e51427a3143e8bd2b65149f2628290b13a0e42a87f23c2425e8a922226c4a8893124c4b28a11221843b9610c61bc438a98d20ee4e95e15122a18c2489d2b648c8f9070bd4f49f2ca262a69472d65243e93329e2bc969192426082885e98225c4789516a2744ed212c22843a86090228a3f8871222e50d))
(br 87
(br 146
(k 8 22 0x14f0970c953cb58a554c49c31454cd51dc1922f8ca0ee5090d0771aa5c8649621aa478a98972f51f11f27a5249fa0a24c10549d512ccb2847d4f2ca27d3111f1212e21ec47aa66685998714349c24e598614f43e8932ee594998b106e9785c97d2ca1ec528bd26223c4993d2b23351106293d17a54447a9e594979053565ac8684796213a4b87b1aa24c57058936ad82cd270b99722a49c92f2ca56c49c5995153c4bd430b3414d511227a668a78c61523f847a3244487)
(br 41
(k 8 23 0x27ca48450b22a43197309b23e0cc4725e1aa4cc2746a89311e2e4978be4b9110d50c90931929d94d4cc4a88b13e21a528369422f42f4c114547c4cccd12d22a888444333064bc3da4e0fa56ca3a4283822c4fa4e26ca397325e8289f824d192624f48a94331222c6498b2eea78a79650f63548a93d24250d5b13e2b820a62927172bb8459aa0faa388f2be15c978ee37625c53d2720a24c5e85725e4ec25d33222192ad893a86136239a71bc57c21a379192eea792f2b6274b3)
(br 59
(k 7 18 0x6a9270d523249c9888b0a39191421ec6f21a648a28d548424e325733764fc869a319a52a3e13f22cb31674cc62d3b25e23e23ea29312724ec97a0a4440ca2744fa9e1628888f0649892a25344fa9e8692125e4149b11928e4ec9083eaba62c9785cc632943253307d44451cb90d523c4444b1271ed07)
(k 8 32 0x17a0f60ae1311622b99f1f40d83f87e12c1988c8f6a38888c63763788888a11126d1507f5dc6ecc953c11935422aa393662d4f242b381723e0fa1383d91f22c51d430c11923544986311647c9713e2940548a153c6f2ca4ec8288e27c5291125e2e44e88f06f25cb309705e8b151c6a84b53d6b0a895b20a29e379aa334b58891824bc3551f21c29a354499160fea389d17233464821a5e8c90920fe6a88b11c4791113a2e44b8fa08aa6649c96911172274238691264d88f4ec18c30a5e0458fe2393e08b3544f54d19a3249790e10e3347b14a83811d4517222c4f98b14f2cc529050b926c4e84f86a93b22c3554f17223e3553349c2f45705744453c6693b0ae8684152728e24c9791123c2f451d211922e42e90d08b2941a5110a11ec25c9f41c5f))))
(br 79
(br 152
(k 7 22 0x13a3349088a9253164f48c89b24e5a44a92d4441166cb2a15927e50ca512a23c2892d5742229b8b924222c4795b25a454a18fa2160faad9732864f459ac20da22cb10c594a8f84da0a0a698aa7a8a30424e4d97a17a4456b)
(br 90
(k 6 24 0x494b8859a4215ca991f11e25cb696529a1724885993f22aa288588b49c1c51913720e4ecc50c51aa18c83886172868a1162079294bd09b4b449447893a5a5143292123e434cd0528fa21c9d)
(k 8 26 0xa789b91f314548a8911216938aa9b224e6a8c114f4fc335230b294a9c86c9624344f4b925e0b59aa3346ca4e908ae850d111aaa791f1668a847d271b22e50505f21a26c4792d2f414c8c90b2b650ca49a72ea0dc0629b83e8f2274b917a0fa2746299a1aa1aaac8ae1660d52e45f25c2a4298cd23c3349b17728a2cc294d514f50ccb8972be9f85141b94a378315374b44441726c83f98a2142281f2922a4444712421e4414a107d21c354a49451665892f54418a484a508a4bc348b31022c45c90b2224e8a7936091564408691422cc4d93d25e4452d1115d44444899a25a5ea4e28a1726a97112648c908a10814445887b10e09b564d917a25c8b49449c42c86aba12722d191194e45c91509b11628c3b88f0d649c9ea464bc55c9393748423d051372cd3b)))
(br 102
(k 3 5 0x53c26c8f055314938a5)
(br 75
(k 8 32 0x2ee4cca892d0d61fc4987530a1643186d12a4645288704395321a262cf8a526662c4c5572f21ad431264b48b1311f426c9990b28e9382951947c26c9088121ab08bb92510e9b82f91211512542cb925a4344d8ee3364cd07093a3e2e56b0b90fa22c99919112254244ad13a41c22c4e94a1720ee3e95916622c533541b450889015d432744093624c598ad11e378ac822cb90b94c4b594a1ec4fd5329a15c478172ac916589b224e54cbe92f0ba4b4b697129a5944d95927e2c45296a052a8a4dc8b26625e8295111e4fc49d2d22202048b50cada8a10c3c91f32e4dd251aa434bd13721a5e458848a4e21cc1)
(k 8 36 0x534ae9111462b4aa8a92421366c86aa7a48c9f893a5a24453cc10b12e4978548b145435453cc943449c5296a0b9093ab22745689525a4bc912460e42888128e4349d899a2a2a28c88cac210222d2105709153c6912724a3e9aa26c2245493908a524438931365f48292328e4648a882a76434b10b920a12554449406f4946d27a4392f49c9f853d275d429e489166a89ba7626c770b1242838494d52aa5ccad88719953c969612ea0fa9094920e1625444595f1225751921a24d4d053d251214ec91972b88454a891916a274b889ca1a6a89b14253490ada20ab288c8aca6e9884d90710b2e49389544409d24c8289ba4a2d4b9081244c50484872a25845693d1022c499893a0a24a8c92311953c4952d08745457d5b1374ec53c9da0e232254b89392424156b0929021c4ba8b124cd52625944da8a1160aa545cd2fe48c8292f2760de8692105756c1bc53d6711c13c931474c42d4b32f48f))))))
(br 134
(br 102
(k 7 30 0x2d8570ea484b7312214928b915e284b285b8952ae4dc2ba3e88984e8fa24cc492115e5b8ae22a2542f9575ec9187f27622a5152f0574942246d06f2ccc908712ea182bc4948f3246104082049d1dc9091324a1cc9184d12623c584610e216e5187f25e2caa186d1662425c83195e2da5099221c450971ec1dc3a8b73120952dc810a28e84e8228ee12aa191b15e28e5987b20e5282746096e06f2dc8388726c3e91527c564b5)
(br 106
(k 8 25 0x564208549722a21c4948b141c2a5330b917c51c8912a1223e8838479522f42e4b12e248411d130a91944a843966266b095e0b94fc5788b26652859841d4f266578c615e2a22e4a90fa1722985f0d618c2249f1bc21ca88a79072ae46c968bd2a45785f1131943589515c10a5c8b114a4942bc2425797215e9d896a0e54890ae22b29786312a1f477053c2bd3b1c4998b50ea145511465848985c9020872a54325e15eb887d11218c528aa05795921c4087b2a4528bd112538928a7857a725849998f09e4fd4725e4144489693e4dc919072523f8999432f622c584a70ee41c94a3a22a1529d8bd16a16a58899a3a20490a32172454449610c24a49c8a72664643f87925a2d497)
(br 100
(k 8 28 0x1dca111250c5e9452b62cc9082243090524a2664ec539160fa3b9360e2ac84d93a1b428a5ba3e41c598b08a123c27460926578a987720e1c49505388a4cc8105725c15c9105989d2bc8716513a5285dc5786f2ae54c26c8730e1c4bf9452e69d8b32ce4dc52859a864952f1471251755b4a2921092aa6c496e59cab8b6a6e2942bc8702b96e4b845b2e14f115430a19814b4a2aca25a97a26087232484af11524283857ab214a488470d64dc29cb311e44c7b0af07709e29e4584da2628cc111e12915e44cb722a1d44b93a4941c489ab20fa116a192215e28a4b8c232a244a69a923e564ae94522a1b49b8b312e8c84e94a5881948c9252520ee50d150aa2948295e48c978a31fc4540ee8a83b93a0c41f8478b650c4b8a517b24c24caf26c5146d0a1624b9)
(br 174
(k 1 0 0x0)
(br 92
(k 2 2 0x94905)
(br 94
(br 137
(k 7 18 0x16508512515e1dd713429c8970572764dc9791d34224a9c9520564bcb502b23a15c5113f28e5c49193b26e5d4544b512e4bc8e88215253c610b512525e578972c40b12d44bab21dc5654f0c21e491a5a25a4085b95125a608a38b5151286b89812da48c9d8a6b2a47521)
(k 8 25 0x305192461dc1988124a4849b91f1531e42144ec9b27c4145f09f1fc59847c8d94929ea99230ae30426d6524a4bc9687b09514a9085a942112ac94e05712ca98b723c05726c40a7623cbb96726e47c3f84d0f641c1dcb72a4544a98c220e1dcb112e0b12364bcaa94d2ea184829a10aa5b53908fa8e41453d3b2ae5345b8975445389d88da8e2545894323e53c5b89f09f22cd08b292f4642aaa7afa2360de26d331664998248428e428548426e4a497914f4e4be90525e2c4d096549429e3b88f20e4ecba93f0aa2cc978a7232ac8978a70c22a4594650aa48492a5a578b288c9120268fa5c4b4a8a4e4a695536a6845081c92a2cc0e49b0af16e2e2b58113420b4892466084294a14a1825a44db1a4081e4af27e554ac9492ca5d4b4af21d448c17b56ca797926cba88b0e61e49b85f1664089315e47c50871184266579624851d))
(k 8 24 0xa7a525944cc9312e4d8254948ee5145994923250cad8810b621422c5392f24650c2d85396e4d87d07d1164983e84d9269985b89a10e30894a268e82525b91313e4daf216e13312947c5d4743d8a193e5e4598a711f44c1757d09351c3287d2bc1744cd052440daa787720e534a188b0660f4aa83ba261fc2f828e2b64d94d1124fd4f2363e88b2bc2a299a0a27c4b899843a3e5c4aa8a7a9227c4ccaf2528e853c9b09a25c4ec770b712e5793705b44c82b020fa0fa4a9222ccb1)))))))
(br 144
(br 112
(k 8 34 0x4fd250a186f2de534448ca21c538b713f204a58bba4e24e4fca9a3ea284f8e60bd5ad1b26e28a4e99710b61449496a221029784292210a5c8a99371024bc488b913a614751314742044d95316e53459c652269488584ea5e54c3a92726e2dcc184da5217a44888b2e24a8f88f8655344a426c4e91e2dc6149494e28a1a911035534215751251535349390b19420492a5e27e3a8a35ccc90b710224ca195726e2225e8a90b9a8a4fca9a16094126428a92161a84d9721024dca9a4a11ecbaaa0d6096ae64c4bd0ea4a4b710a236ab88db2e2445184493a59c5dd370af29c3989b9721466488756c2ee54c9892709342cba8b715e46ca692f2f454ca6a3e216c2887252568514399121d49b91b2522e44e94a09b51426c8f24e4dccb92f2d42b45b89b08a294cd)
(br 146
(br 137
(k 8 25 0x8ca8a2e2bc95d3425a4aa97726224cb793924e50c2dd810579a1143224bd14d1ec4084b9a323e1fca18b70d249834aea1d45e4be8d52aa9f88708f24415e5e94a2e44e852966a3823ca92328a8458bd08e2945c8930af11646c9b1222748c9151666484d823cb72ee65439825d5311e4c54d2f4598d993e28ed08b78ea50d511812e6534a10324adb6e245532f262c8d96f1aa1aacb9a710e24cd9a5a25a1925b98b0f649c3f8af0da1124f99a2a646cd9)
(br 147
(k 7 20 0x112544324af0a6a8a488649671732cc8f06495e28c488e611e5b83693e1925084596a28a548a490e1023244f4648e65284e553364668348c90da1d44087d16a2f4d5064afa1c4c08391523644f84594a29a8f9752a25c818c57cd529a5d51f0e22144b89f2324bc5b8af19a26c5993a1732e4a9a2217a44537)
(k 8 28 0x5240e20fa614af13e2044f50b26213e6aa8a5ac15ea2a9a192438859728f86485e9aa4fc97b2e0b71725351f50c8c8b314228a50cada5a08729c2a42a4514a5142598bd2bc2bcb90bd1aa24ca6a1628aad8a88c95dc3549f0bd88127227c1f4d51dc9e827cd52e42048914212e388a9a868f84b4d51523585796e15e1c45b85393116e5ecbd23227c3a8812162164391eb985dcbd13e2a45b8a125a54c47cd54dc08fae68592f29a9887f0b32bc3988707f5dc1fd3d0e22d4508b895214922cb784d0ea2149b8972ee1c4548811425284b92614a14eb993e14a4491924414a1f44894322a4dcc29311722985e8a51124dc7716e4642f53d60446ca894732e5dc5dd5b2de2921bc3a88714a1dc5b89d08924c0c24297a284286a2a5a6488db024d85e9b226e204112a2a9a66911)))
(br 90
(k 7 22 0xb708989b3349f09f23cba91b08999a5994515149c44c8b15224e14522d8917914d6251317d15c188a38866841686926e5c49f84f8693123c9112365e84f92205f11225c12e4593f26c8391b14e5e883a2226e598574654a46694a13622c49897143334a2852a4e2a4b913a13e2e4949470d60fe478632161c49389714e166276479070fe11e4b8a894e28a46449a3620e9f90a252968938933a227a5c86d1b944c49da12521a51f07d2f4d5)
(br 83
(br 188
(k 7 25 0x8f474a38579aa10ab69270895f4354b311d27a51c8f9024dc8a84a9b22441a49f0489aa438464d5112604b69390fa4b4d0937246204454354af4742049b13e364a90579528d8b888d9025c85e89b1752bd110bd1725089d08130410a2749f2364b45789b4a42544b51d22a364b7)
(br 108
(k 7 20 0x12723a04bc4dabaa8a52312cc93d0815d42bcbd1374745748b2944743b11915c664ba96d1161ec4392d08e1fc2762bca51164b5bf1524dc9511923c2528ea3626e9882d64594a5c83f90723e4649793d2c249c5ac7915e4c515)
(br 174
(k 8 24 0x2944085790b1310852f6a1a762a45e8578fe6a8a993625eaa84649d2545ec579912322a4aa94d12a6358113b081354b0a2a236a289e88b10215a2f4518774ec2b86f0c926c455190a1a764bd451152a427a1bca520e4dc4a87f1524bc7b09b14a5548c94d2b6a98e626214714a9d8773543d92f10242c4d90e2a26445290b08e4f4aa88511e4dca286489d6f431a5793d0ee5bc859552a24c48393708147c1bc548ad11c4f4bd3552713107f47ca288b2362949ea721922bc508ad25a2142bc694a42a65784eaea5448d92d0c22a4429315b426c93896a8641d110d50812a44d97209d26c9c95525a514a88a52dc1aa528811721e49f)
(k 8 33 0x136b398f0e623c1d88716e5a4b092d11d54c5c985232274648a956c2b664b120693251515349c475831155f4b78aa9074a454d4d094a4e50ca59b30b94eccf9892621cc3e8912e25348c8a527c4748aa220c917a25cb894727615d4320e4c5510578a2b02674aaace63c5c8a50c624ea991d0ea2044f88b15b4b4ab85c94741c91856d154ec4b51b2de2622e4429530ee49c8c8bd20e325511474dc41d2935451ca191d24e858648488a925a29429481252262b89aa4440c2a697a4dc8d8b914942d1f))))
(br 174
(br 62
(k 8 35 0x54447943097a4e534a99812761bc4797526244c9f11f57c46d6f07f1b42946909f244308c692a1432bcc915156c275470af4641aa8fa161165084593612a5b849c9d93a6348988f1722849689113e40820e49c95142ca90b17230a214c933450ca891913649cba8b75e46f49691b192544ba85c916888a915115349c0ee26d514ec2f88111363451ca193735444c8f09a464838072bc9072bcaf95325e42ca6a8a2369882764bc348612bc969115e4252f412925e51c9c86537a26d27116464a19371022a28994a4b45e85eaea136478a917222266931364204948a12d6544b894711324c859190fe26c5b8a922225515)
(k 7 21 0x3093d0631365c48c90b14a64864864b7aa285293b2724b4aba622fa8985c9294dc4a47f1261452f4b896e07b25c8715112aa689d95729a5dcaa9672521fc48838a6e252898730c642cd50bd1364f8295290b712e5e88f08f2045c9153645148a93d2da47ca58b717a8388585296624e2dd1f2aa41d11))
(k 7 26 0x7f12955cb79892be24c4753f1362841266aa8625296894a928388e96e54c8c8a99924449d883a6e23c1ccbd08514326eb798d3065b48d89ba5259c8a9612a6464578952a26c89d94d4c44c49d89d93e2148aa3e33e47d0b))))))
(br 94
(br 169
(br 112
(k 7 31 0x26c57871332184dd91b1aa315250d25c44f8b714a20461549514544b989b2ae61c8d9472a4889690c298f12e8f95715b534c385ba6651d2d15b6a489854454a4a4ccac899a5a9f8b992d2d224a42c9b27ea18a38970f22d4aa96529a294a48c92ae5a4c7a5e10260888a6e11f0af56c4fa5aa78aa94516e544ad)
(br 87
(k 8 23 0x4cc28ea2a9e609714649f92f0a2a8653d271450c153c4b91b2b614c5452d27e8f955053cac9828c92f4f4a4823d4f24e5753b11f1843041c55127e4b44b91f0c2898314711363244b9910891e40be8f94a2cc4786284286f14a27d511f4349a11b2928609132e250ca48b36044f4214528b346447949182494a708b03c8e647c9297315a5b8a50a21bc4e51b2ae1849389714e5251d12507308f14e4487b0e20ac2b91b0aa6c87915a4144b4a192a0891cca50792cc49c854445445395b22653c4a89728e4948e9aa0ae2544492508f07d0d24cc3686312a2d87b51c8f828a2e95241447cd912a4448c8ee0fa2f89705d304b1)
(br 82
(k 7 25 0x9b88c826c811128e95d10a25482840a5e4e429d251662a22dc4da4e0d24f93f36432882a26102a285b9521122dc7114928449ca29130ca4bc59889942464b50850f2324169370aa284a893916a44c970aa95d4ec8293924a44c8e8a10e22a51b)
(k 8 31 0x5b93b0a256ca186086f077284448a4a36354a710a2764788f8a11845c45b8e20e24f84795b286588368c510a1e51112f11149c12ea1965166222539330b328692949182a88a291124aa788ca7a24aba8ad89508150c508b11824bcc38692d6194ac893b2a24ea2888a8e5dcab87714d25c29d65147494214c929215123c5a98d27a5fcb295b2cd2d1512924f4998d92b68293f1190a71b2609450a72a43993f25a1493024cc449023089f92d2ea2892527225a15a6c96227c494114b71c42a4a108b2b66749694912a888b58b110a32a3a13d4749698f1665745a9510ba2d6928a4a22324a3a364d82b28e88ea72b88204514938fa17c711661024d9751b21a52511b1b21542f86d102474b108e95128a56d5919263c40a5a16e0da8c8479621a4598952d4514610a886126cb887925c4b4ae8b50c22c5810aca4a544a11451455650507d30513))))
(br 174
(k 8 27 0x8f5448d89725a1ccc08c509b89733297a6213d4bcaf11314a624810af91e51d27079236a281362049790a2dcb8a6285844c51c4da4e5d459ade1043488b1021845bc7930213644c2087714e604a914a272be93f12723e56c9e9472b244c31599272a2870a3613e2361e49fa8a4e496a6228a4c4a896525e2c49392d1c257a4a2a244c49c18a52a621c45893d25a23d370862bcc593f12751cd927607d4dc9f8612e22045785c53946c51c40a8a828a88e12724c44089515a41c9e8853540af1362c51b4b45992728641c8f84da4a236be8d920a29511)
(br 140
(k 1 0 0x0)
(br 164
(k 8 31 0x23a18545266594be94d28e4bc3297126c4b4475453845153b1252bc568950614c464842d4523e5940af47c96a8a51cb48e1092184349754945687512a4f4b10af1e411e589314e4057a66dd90709a1369e8b32caa285796249505039a0a204a514508f384b504d92d474d913d16a508998c3a8a3645792f20a16b14a5393f2fa4cc5792331e4bc648324a7415670a71fc31e8eab623a4b852a3e23a70853a5a23a9d89da8e2d51b09b1c263c2d93d1b25344f8af0d91143a9822368880f26c92716641c408a128a304b4851ade47c56a3a51c9e9512662d44f5111c24b537)
(k 7 25 0x4951b064aa28989f2b255c5b82a54727a5a4ab9651825acad8a69892ca3051f2b22d68e8b351447c515254b425e3553129a3049e9595f44cd071130bba665cc9891328616292a3a304a88b34dc4e48ea7628a3645293d34e50c578989692862bca92362cc4751f20e44c4c4898af2f247d3925a15244cd50b74ec6497d2465454f04d8a526e27cd928649511151222708444e12265b48393d2b24ecb5)))))
(br 89
(br 164
(br 88
(k 5 20 0x4c49388b36456869222414a291508a284548950da4ec1166caba2944f8c1)
(br 50
(k 6 23 0x1150ee2e4318a520a22a6293729a2a4948d90c54749689699a15e27d6108b1042449b8a314a0de4f89515221c568d925a9884f87713d116288811224981ecc9184324c10499724b8b5)
(br 96
(k 4 11 0x12703b9022444a93e2bc458930c223a8d897)
(br 108
(k 7 23 0xac824e5649f8de1425a8af27c1b94709f21c5689509789f49c9885297223cac94e9489109f26e1023c8871522b51d0af46c2052d0b90a5475050c214a0a3a62a796114a5647512a244509152ba414409260af2944088f22c1745789b11e49c97)
(k 8 24 0xb926c628a50a23b8478949612864c41bd150c666a4e5449f08f244a39370529225385292a22c4b8610938b79314943d92254415e4787710e26c8b1271845156126e44494866c4591e0ec948950f64dc4386108a428cd0de14e508a50911274e43092915b20a1d43b8af30e24a229392461ec5645794512e93a2a2e228a949115442944a44557412292a5e08726c49c8f334b93241225386f0515443096f10225cb69310c54a429d1123a4b466a362b424e1e427c8712e8885511646c9696a2a415e2d48288123a6286112a2b45089114a11e2d4cd0870cd0ea16c184850772043145523c42d510f623a5497250c16a478fe2ce4f857aae18a9b88b0c925c93)))))
(br 73
(k 1 0 0x0)
(br 169
(br 102
(k 6 20 0x1dc284888d92ca4fc9683c8d927e51ca790246c9484083b93e4d8af93a295252ae071495370a509f50c8708892921cb504393647821d2514a2d46098a28649c61)
(br 96
(k 5 18 0x9106f2e4205050c61e4a71291244e8651624f8af22651c4d85788132430897)
(br 106
(k 7 22 0x3695117529e4089ea0a4a4184791275744e8a7a2a03795ea78e224e14a9d96a14718161d27276564aa93716a16aa291d15d4f52d0428de2045c90523a254ab93b0ad13a2945a9168982754f2fa6842d93734e29c9393932227c3a91323a594348a51022d52512513e2a4b1)
(k 8 36 0x27213e5c89382222848293924a62d27294a70b95648e85392214eba829ca53148985c95e26e9f84387613e2bc8c8c52263781bc8110e55ca389109f0dc9b03695e4b829481254569b218414e2889122c4954502e88b0ae92e244850ea14f4a46d2e429ca512724a898950859729b9190b894e5848989b27e53c5c4a1204c909f062a4e53a5a10e29c4e4a892503194e6294a26c2849723a8d8a90439164a42c86d0912946c91d0f64dc3a92d10227c6508115e27c9692509f444308b907e28c8989b12a2149d03245387b5c4910c915e5c864a5214e3682bcc52b21548589b0e20dc8290e18429c81045a324a80a65786494e22c91172122888369021ec46495226ae86292d3648e8494b91bc4e8ad15247829527049c9f1e42a8a92361ec4e86114222c429722448989728a5a8408d903d85523c438b922c5f54713a0ba5484514a27cb1))))
(k 7 24 0x4f827d3709f26c1f86112212c1a4b10c61fc8d8ee21c548170b923a6a9431152524148886113a4bc4f88f2bc4b48991b0af354971770489722c44590e2864b86c8ee222968a90a913a6aa4a0de25cab86127613ebb88b1362983350b0b93143f8a92da514af89109626c8993b2d41525786f2260d5494458b11222040f8b921c888a18408de9b85788b05c5a94a1524c42bcd514a42cb693b2b24f547))))
(br 140
(k 1 0 0x0)
(br 100
(k 1 0 0x0)
(br 84
(br 112
(k 3 5 0x1652aa574a392d)
(br 164
(k 8 29 0x23c4ec93925302a990720a144b69310b89164c4368ad1362bc968c10928110926c847936588459265851d0b7294a288a8a789b304588912fa2b41a8852ba534475052622944993324a408162a79371f49993b0f641c2888e8c214c5188512a2d44586f2621628289314a182b094529a27c65023c498a13651d46c1266c8af16a29c24a8283b94a1b43c8390ca4f9512e409b27c2444c4811465bca992708aa79250428e84fa0a122b288eac21543c91b2a22bc2045a93314e28861085304a38538c121c102928a520a4b49988b24cc5)
(k 8 28 0x4584548595b2be1948f23e4cca381dc4726e58444d1b364475230572042286caae0d52bd070d65882e9820810b14dc7d15a1b2509310fe41cb08950af5145189d2dc3546c93718c59c9b88e8fa3781448f1cc1dcb9137226214398a328a2e44d85ba0a528458a520a18c8398a05d13123a17329e3b913494b091e55c9b88b2766a87d1253642243b96e0e65294308a9aa0ee52a0e20e3586c92526c2dcc121c08f0ee8e98a624509b91312041693151d53447d0705d5644e51525a144b08409820ee23cb104949195529a2ea72454898730ca5a41c88113a5449696128a305790d957414cac85d1028285dc771164ec4390735414a2bc9d9b222cb70b911e48c4e88116e26cb092d0d650c4587303554f1dc5b95328644cb0aae2941cc89a6e3783e9050d5494a327c23c2266c96241cb5)))
(br 106
(k 6 17 0x15e29e204448488814942bc6f09d14cc50a51fc3155b15d14f5a51305f25c5a84393750caf83f8c51021c50711312941c5c9160731bce1)
(br 108
(k 8 24 0x948949490508fa66a9e21c54c88ae2122b6850aba2524a8474888870e250d4f5642dd052a23041b4b113729453c54c9b20e45817b11d074453b0444cd2ba9695f2a242caa90525e54c9e93728648d610ab86685726c8f95101ea79b327625c6f09b10723e348b129250c9293d14a1c4b509291f50ca88c52aa15726ca18c523e1228388f10e1363c83e87920e5344516221621c948472e23148b06d18a52c3ea4617441c6294aa786291514aae8488810ea42cb689733447cae8a5a2a474859554ec8288391f24650c9c92f24a09c1c8a10ba1bc9b96d0a15644b90b09b294b52e41362445887f112888950950e42e45d09515c5b8a52bc16123c2223ba6e5442152953cae83b9622f657d251372dc2e4a508750d31)
(br 130
(k 3 6 0x4e8a527a4e492931)
(br 102
(k 8 24 0x3045285292507d114ae83e98a1fc8130a57c5a89ba8609b2dc9b9591612b25347d09b48c53d9708f56c4943f0d629aae85b85ba3e9d88a9254c426c8712e1235854315b57c29e574aca5283a2231210222448895322524a28c114241c5eca4ac24c4d9a9e18acb840ada11553c5652929254c4a55d24a534b68a128a4c47d16157c8f91315350d2d1432a62222865ca4a5649893714d4b4565292be8e88f85344dd29175474528ee26c5a88fa8aa795530a23a47d3d1314544b88ea864bd0b)
(k 8 27 0x850a29827087d0771024488f12a1255449c92f13709698a44477474ac8444c54c45793b2c20524a92214f4441dc48982554b90378ee3c85a426cb398a54d4f27609c928e123e45862823cc505798a708ee564a193a284444385372d416b26c8893724a1348b0f22244a8770851f44788896a2bc2d4e108f2742155921c3844a4810a24f4988b52864b55d054c44a9e4d9252861d48895d26e23c398a116a1f44e96e2c40ee3e9110a21244d83b96e474a516514f10e8e8b51625843b93744c0c12d24b54f4742bd1112d27a48888a9a2544e8a10b92d42055d09d2942952f13d5645891341c2228383e91d2e22dc475530c5514304838af1514c52911d59454ccf8915654f088a624a8a79314942e49d1072841728896a2faae9130ea252588e145438497)))))))))))))
(br 89
(br 139
(br 102
(br 133
(k 7 24 0x1a4328ad2aa3045093d30e5b44e96525e49c3644ea62454908529871261946651d27e22a6284993a29e0ce989272b24fcc39b29481dcd954c3649489d2e459449c1b89b27ca388716e4689494f3241212744a4c12da5d54b13621c9f894856056c59712b251c979152de54d5704e921295030b387726e498b513617d1b)
(br 100
(k 5 10 0x5b25e2bc348ac989272a5834b3621a3584daa68a91b)
(br 141
(k 7 25 0x252121274a38a116a2541392d2bcb78811224dc868d9053d810dc4a87114a13124c6089509309caf3143b8a39521810dc528861263649f8170de1dca3abe1d44a411e294bb92f0561d45a89b2729e83511d2e43089131423c7711d2a43d8ce0af23a4a4409370864983b0f62348712925c4a46b)
(br 73
(k 8 28 0x5b3154f2352924626264cdf9772b20ec3d95f2ea48c9f24211e8e85357d0a391e5b5292eeb392d013a52c182da5e05313657c4898a4445282f0ca928b795213ea185786291e40cb902deed86e0e21d8a6a3a2d94303e10c159932ca2e43f96e4dc27c6b027a8892f0a22d9211423041d8632be2f8474949592045a8a52222224e93923c5687114f08ea188e9520963b865d4f2de1fc8e96e08f25e27c672e423a234b925e294948271825784f8d6a58a3a1a11e4384f54b1434743f90d2520a65b8752be1bc97)
(br 61
(k 5 18 0x19c111252a793a26c5790d2fe4dc7f0ee1c45494707124e26c4091523c4348709495e46861)
(br 165
(k 7 23 0x18349c6295b29e5249b83f15250c3147f05b07f274cf98b2a60b69396e01e12c750c507f2dc2b0a502d91e6c89d0564bc8117243453d1502f0fe2543b0b75bc0dcc592e24e3580b6348792ee62c4a4c109d2448e9210562842750d1023f8358760dc2f825288894aca4844782bd29274a696f2724bca990d16c081314358d921a2d88f47427a1ad111724356d2b22220dcb70562195f05b02285316cc594d25e304b389d4a52705f2d49f)
(k 8 29 0x40aa64dc22a5b84449e8b62ea58d3727e0ecbb89b314b495f28649ca993e09f26cb921a05b8d21e430871142484488a92864c44089b25e5645b0be49c9d0b70315113564e82dc7f2deb191d0d21ad5b2ee49c2f8a123414f1110b71e52924a4749794306e2d8632eead88514251c3585baa6434a507f62c0b69ba060ce03289b0d2ad98a454549272862e4a99031ac8690e09f19c7707f0b715240c5298711a4fc4e81e44309a45464c9d0c214cb386e6ac16e4dc3895507648c9f92f28e62ac61d43122d8fead95f2ee17c9398b10e4782dc8f12c21c21a5b9672e68a88893a4b82947f306474349470ca0b6a984b12e2143b88f0c22e44383b08d62caf)))))))
(br 108
(br 92
(k 7 26 0x8581a458b2a1263a96d2e2114444bd22c5a81590b2c65285644e9392dcb88b6a5266c9897725e27c428b557442ca5ab608b42d03049892a1624454ca722cc514b12ea6862cbb85f1ac2594f19c52caf1311ec29e6291146c5492106b21621c12e5b8298e24e4ce9710a514b24cc5052b4a9b858a4a4587b08746c46c670a524a5483387b56c24a56c9717425c9f14318a2f4af4742f45a9230ea444bf94316e2c4529030ce53d27)
(k 8 28 0x16e54cc501dc9f8412c22623298a9b9152421fc939591620ce29460a5218aa9a161625382448aa1649c970a52bc2a62bc4298a644b7929246114ac92f1621312a66293e2dc5b040a3a54c9196527258488852a6216c6b022c9f8c131413706e409224fa3a444b289b9392ea4fd4f0a52bc205291272dc2449913756458a961023d824c5788111e51cb084e531302194a53149097122242c58a362524442049f0c21c46095910a2b4508b11242364448f0761249691d0e252c2bd2111d54c309591822c453c8112e49cb797a22246c46cc12d413124e8c94a20424ea5a2222cb791b1654e44a92d2420329487b1261025b8a910a2d44b8751625649d))
(br 96
(k 8 26 0x4a5152424c481a1611525a524aa88b584a696f21621462c0fe62a4e42d292424d8818771d416c930b71264e82148129c1928a80ee8aac298922232a583295e4dc8d80b728e9e961246c08a4a620ea9395909715e5a8a4afa16aa695513a2e29c8c0a6e13690a5250cb91294342a615b524969272dc3b8b910a4d8458b12d210cc987512a5d42684392609724cb942c0692dd4912a2143bb16292484468a90baa582c49b14ed38454b74e442c5ca6e04547f26cc586f26e2e4268438ea2c45384d8f61dca59024f816227a42a924085c92f1361fc1d85b3024e49311522c10249a6e2544552d24442c18a4989129d1b11510a5082d2ad897116498a708d2be8d8a92b249c3f91912a54caf09e95e6249b90b59486a3a23a49cbd)
(br 91
(k 1 0 0x0)
(br 94
(k 6 20 0x5ca7a4344c511216538989111342d4a52f2564b291d0e21d43541851d31410a9892112e4d89091112e4dc6aa06204508b1)
(br 141
(k 5 25 0x17232410a4c4ab95317258ca789d1525e43095b25a51caf2ba3244c88125229e889373145890b)
(br 142
(k 4 14 0xad88711e3545290d1321ecac8a12ea5a49092d)
(k 8 34 0x23429ea996125a2948694e62442992579592ee2049b8750b9a223124bcc9102434a69212b24dd4b0f629eb296f28e14214f2865794e1ecbe91912a2b44c9650de2045296f26e1920b551ca78a10851fd2724612149ca52ca40c40a961d4d503147f0c929caf0ea24cac90d2de51c409372442344892f2ca564a990d2722d85c93e1110fea587b12218a4445c87b2942d89f2b24c49d0a518a3589c829e9490d232142968853249087b0a72945a89caca2648b0ea1ac4f85c93a5bc81b3606a8a793a2b45090d1322d87b2bc5c80823245b10a2d4af2965356d0af40c4b55f16550c2624e94a21c359212b2ad8143296469924449689921a1bc4090329c499471225bcb289f2fe4dc4385b3361fc4e95b25c22a52caf14a24440959132548498a39652a649c3789515202e4689f1326288b2de21c3587514a13e5a90d1025644e89726c0fcb105c90313224cb8949232454b52b24c50b))))))))
(br 146
(br 102
(br 141
(k 5 13 0x475312e22741ca4fd7b4a4295472a6324388a109325c85921)
(br 48
(k 6 19 0xa99724441e51d16a2845485793a3142745484b0f60ca4847292640c508af23432424cb721c040ab6bf8832dcd794b3164dc9384b49b1bc6487722617c4387b1ac3950b)
(br 90
(k 5 15 0x5c89fa524f94715e49c4a515031284a2888a424342944891e2a462871)
(br 41
(k 8 32 0xa913654d5b21a514af93f24250cc592d0d65b8408a91422144896525e338af0c506b294870af0d6d783592e0d69385f14f2869b87709d0b724e6295906b24e6c91514f18a94a9613664853c12961d4f152564af90d28a1a4bb84328652c6c89f204968af1222854911d2527292f24225c9b9030ee498989110da1c4488a91722843c89711a474d58e52523249089b42c52c6c9290a21c4428a11222040f82b18a2742dc9088f24c3245b86f102338a51772bc42d272062585285293a2228591507f4a44dc8d1373247b)
(k 8 22 0x51c9b91525a2d23b9312ca1b23284086ca3a5c840a8a102c895307b12740c294870b716c3148f10b1b427c8508128c1713150316e3f8cc92652424caf4448680f24991126c1e4409a513a4f8888a52b2579370d60d6a58a9a169482bcc522a3647106c94b27c4390b2862a4a39270a54dca985c91a1344e82f09f2bca105c9262528890b1426483c8a910a4344e87708f2943884304e9261366288516c6487f0a51444082949b11a204c584327c9b86b09f25c4442e4651b209d27c7712612c389471920bc4d88742c36428c9686715b1364e929444a287f09b25a3654907f4349096e0ee2064d8af2846f)))))
(br 98
(br 114
(k 4 10 0x2a25c93709b44cb485ca621624c44917d46c8c89d)
(br 129
(k 6 18 0xb92b642c444a6a6e3544dd270d6216b789bac609d42c519515145bca5a5e2324dc93b0e1b25bc5c91528626ca58d528a56c9f1271fc918364c79162742f90b24e5388896a11649d77)
(br 81
(k 5 19 0x1312e4829232221c44e8a51221d44c88d1624741dc9f26e42c5b8a9)
(br 174
(k 7 21 0x14a252349271326044e8348c929a49c2e4bd1aa274af0af644a9898ae22624a5450498c914c2bca527e26446c649531dc910912e21445b9274f45344889918454c810938b726ca398b23652d13047945136528a79aa18493931132204a90992d415e2a49693716e2645eaa65c4948813028c8b1)
(k 8 28 0x8d8930474810d22658114a2bc5e95308117224d1108716e4d9190af54419c26d4349c1814748f17254c3085c97a464389375bc59494a260912e4a89652224a49b8610b9215313644c4524910e251c4c4bd29a3554513100c51d2ca5444f88d2865796f143185492a61646a9294e446ca48914b4312445492265bca297d16e2646a88f1028a8948a19292e4308712724fca288723244c9b9651495348d96a25e54c4f9110bd15e4288596a41429c9111b24c468d51b42229393f0c215e9896513f44ca28b52742a24989f95108f2449b94a23653c8596726e184458a71aa3b9b907213114a6c9324e48c9522c402f2e45a945524cd96f08711d2e4a905b1369f91915335426c770a527426c9f17a2dc9b86b21620571)))))
(br 100
(k 6 22 0x6a88d02e89891a298a98d546414d0d4541ec488ee25a5e8a98a19222f490a7a04724c6527e2365289893f0c294828e4985d4549b0ad96527e54c45a2a4295e44c3a86b16542c588b7)
(br 72
(k 4 10 0xa491d1534449f85508f2c42048b152162898a7)
(br 106
(k 6 23 0x17221c930a888d5cca70a1274328c0a321dc6252d01ed212d5270b95f4b2903024d0325253ca99728585aa460b942c3f87507b27451ab221a4fc519030f242c5487729442c811214c4485130af2f48e8b1)
(br 84
(k 3 5 0xa8ab2144a6905)
(br 82
(k 7 31 0x32a4e4342e429e62c9193d2e44d8932de4848e91614e409190b944c1e84796a1729382787511e2048708f1721725b8ce1164644d8b610229c45a0616e5084986b21610c4785310a4649f1371fc23c0a2479164645aa366c86c83fa3657811e289b25c48c87f11a2623487917d48438a7229e26c898aca624e81a4b713627c9385d0ca2064096213e204a3)
(br 129
(k 6 24 0xb9023d592e49c94f2be1bc4e8274452621bc9b95910a2c49f0792842a8a70fe0ea5a9232326c96529a43442d4515e2342bc99)
(k 8 31 0x3c8b91272b244cb5026d112e4b799124223a2f4a78f22428985caa22169b91b0972a29482dd4f29c25c4fc9b17c3d8408972424382dc610b914e2dc9184d0ba524139165887f15310629ca892108f1d49d14f16e29c8e9190fe4dc3489d2424985389d2bc15b13a24c4ba225a49c84eab2474a48a493f604909722c48c87f10a4f88e87520a2744589315e214909421721a490849cb90ea889192d4d911a0971061fc4387b15e4344e89f28417a09e4e9721fc519624642f4851712d4908a5a8a234e5022c4286d1465c95322249c514af08f364474790af2165a97a1a42e4a126e4549490d102274439321022c44a5510ce2d48989d08113a5454d08f59c214e527e2bc908aa0ae98b2fabd9752725a4ac9992225445e87f13f57c85826c2882e90a5c9430fea48a4a4e2524bd1313f2a249c49a6e0ea4e853a420aa2865e9590fe544af15f46cd49b22644088d14651531)))))))))
(br 90
(br 106
(k 8 31 0x14e24e4643194a1c44b89d049ca72b65e49c97127e55449c7f2c25946907f1e43185147f454be89909d12e194712bc05089d2a29094e528d60fe918348ea05294e1fcb39511151e5211322f45492624eac88c9272a24fc81a9e14729c8c9514a424e284a72529b89e84f53b10e46c979372321e44c86527e40cac87112149ca542c099184529592bc454a11190d2948510e225c548754344f4a1885823c81a1648c528a101d4ecad9632ba9e8a9053a86b0849a6e9094f27e1734550d0971c429c9f0ca2bcb909d9292a65648d8a12bc5c84995229513)
(br 94
(k 6 18 0x54cb882948f11946d2105a4dc4c86109215e608a108f15e88891ab22b2514889374b423c2554526e53c4c8a10d24b4249595245154306ca424bc938a12b25344852d44c4650d)
(k 8 37 0x252a793b1ca498a310a22cb928e54c4a44a53d42c2a91b054d113348f09f18c4a49728a1b293849d112444a44293929a5644baa21c425285849d113348d871272244a28634dc5480ea245113065bc37866ab624c21863216564a792325e5949c94527d430a519a21d13026c6710e888692a249c4a44d2bc26c454cd1842228a93728e3641d8478478f6498fe09f49ca70a507127c9d08d9374452d09baa20671a44b4912161c44589d04fa5250c9389d22a5c84f9272bc5451b444a291331422249c12688888ae25c965226574c526421624e4d8a998a51c9b8d22740795246292619426c04f314a70c52bc26c6f2b22844ba9213e9b93f0e212e93865246348498a213ea897230e394a9a266082bd531ca57489945182265190578f22744284f07254c2586f2461ac458971293350d)))
(br 106
(k 8 34 0x4344343084297a0a391aae92d2aa4349892f12e52cbc94504b2149491d13b252434b92369089529c4347105094e2f4568951fc2524298a2e653c8296528a474968992624648193f0b622c3f9520c524c792bc4a51306280b693161cb291a5e49e8b94eca79922a41dd0d151314a715a0e22e4992bc4f85488d0d24642f8a310e4b8648fe1268e829c518f64c48e89f2ae1dc2f8970b621cbd8c51bc6444f89949c3151345422ca50d61d42a4b11212328589d)
(br 83
(br 188
(k 8 25 0x1422bc859712062a44289f040aa640c911266095d11a15e51494903127304c51ca24e908bd08d2a215e24494aa61fc3d864ac20d29b89da0622c4089724242c4f8b11462a47291e08b1ca2bc9198a17a888b12c21dc509292428e82c4c114656cae8a92dc3049d12718a2c44dc49caf444525231054e4549450c94a412e1d45b93713e27457822c4f8af09e49ca39555245b98a4e52903a50ca68a912740cc111110a5e8589ca16e286858e5171154ad9372c223454a422224a4304b71462bc6490302152913e4bcc142c728a95644842f42145e98a25c9389f1626c8e50e558494a3a5c832453c8d2364148e95e1d4428772fe1449088113e2c4a893716e2f4394b913a2a50d)
(br 174
(k 8 29 0xbd3144143d99254c3245e896578969321fc588a912e1924591e1dc9b88a9ca1226c9430d62dc1a4234a784686922c4c4c52bc2bca109498a9784992218aad82b0851422444b1152645889f08891a4dc1c8f611a4b8628d62a65184596e2a472972049c9892f1e4b90f61fcd907f2f4488484d90fe428428ee40c7294a19224e192484428bd2bc4391e8c852a1605794a628a10f62529893a0b90d652ca512a56c4588d0a52dc3f8871293142f5590aa18a4889393d25e54c90a2a4b44b89d23242ca28c92622a481097a924c4395451394a44c52d1314844091113a2a51b119115252a78771022c49b8b916e2550d)
(br 167
(k 8 37 0x17b05794a458b70f61726083dab62f6a38a911118a8d85ca161822f4628a520410a0f61154522a0ce2a982534a984086348b1521b4ac82a4871574543399742c378553040ee19c3a86d0960ecc10aa5b85c91e18d1d2a22844a88da5a116938182178750ee1ec5c90e5885c88e98a488608609623f83d829a164f89911a15246d050a888f3142587b25a564314c12a649caf0af1160f25c95128a2343d90b10a528408428c54746097a0b11422152912488a9206f4445793a12212d5241584b11649ca595922a304488a110e5789d1522dc304b928c1162625ca2a53418aa9a8a08d2e4550a99272bd050911243a90b1272044a8a517a64815ea39924a4a88b910227c4e8a91624dc918b723a8684585ea8e2723247b1452049685c9b21924386295220a244c10de2742a49c8b143449c5c93e15e434a540c1261d9311163244a4629721725b86495e0b70968e94326ea588c94a2f4e5)
(k 8 29 0x12712f13e5c44597227415e649220af5255313742c42ce514d40c314649322b61226288110a40c5493720a4681b2a49212e47296e18a888315032a6484a4864860af693808293a92948ad91e1212e545081a628588888588258c9692128a9b83953146d610d9045a7240c158850f65146490b14c7294a15e2e48592d2225e8438458a90c546c4684396e5c83d9292048584a54920654c468c90f65948d9852162f452a7617a3242495e3b83b8b917a8680af4ec6c94754cb79612ae4dc3597135658c98ae66eccd99728618a24498ab628a90856d532f45ece504895925e4a49b86b3250d060a764e84592759c4c51b0a542d19))))
(br 76
(k 8 27 0x2064b419d2910e274930d227c8e91927e54c4692705b91614a1e430891091474245110692f4c51272225789393140c23c9f10a11e8a89736424e574a29190de5649f15e324a30a8a524b4919150d2244b28ad0949724b54f1362c42151d1292dc528d91592325e88e942274e503089493717a5b96111d59c16c5baa62541e94b24e136c3894885574245032b22c24a422d5d294d913a4649894512e2e4649021190ea728a309a1ac4090310a5445889d4342628e8e52062049394513a414a9)
(br 167
(br 69
(k 8 42 0x3b826c3f9191025285298a0a8a925748c9530e28588e81b1849c8a5b061724e85e8fe5b89f9490a542c8c87f2c410c4fc7f44c414528b12864449b93122648c969193061fc9c85750b1948715a2545085292217a579b222a2448e8b1226464a288513a294930bd28c54d27024d152460ec3b84929a49ca98d925a5641e93709a514b2840962a48a30e2252368498ea60c3653f0ca2544fc9d2262bc1dc4ea324142047f1222f4c103b8932bca990b1725bc4799220a2322dc5789328a4b45088d4749385b9822c4a903b94915e2548c98b34e2045256f2ae48cd928a49c4e85c90e10b3655314632460ace0af24c24cc91422943a8bd2de2e44ea1a1262a65c8a921a4dc5089125a50c4d95f22628a8594d1314744e8348b114a46c858aca6e2a4a485c8a62bc898950fe174a191925a6c88e92d2f4e5028d0b24662c888693148a88d0862226c93b2ae304648932ee21d03)
(k 8 34 0x5e6093f26c5290b08603c89d304b910b1fc9f14928c898851370368a32044e96e57c1468598a13a3155d1421c42dc7928603b2dc8d09d96e4743190b10a284138a3036a996724e0bc2754700b613a968452044685e1c40d850c96a8e65d112dc3393f2162849b08896e26c19c4da9251c9389d1fccd0a993a25842d7b2ce3d84d82e50b16e518ee15b16e628ad0c20cd56cb7843274258750f609d54c8c94a14a5188d2164782dca9919364a90c123a42c2e4a10cd574b288f07f2345ed5310a2165485288d142214a321c2a51b054827c608c52e49b19c9313104dccd444c51422a482847a464e44451504991e2a5610c55143f8528b09372de5148599a408938f626e9688718281817226c8f3644686c93e5e82044787b334818c50fe6483149d09526c308a49b2067252b390324c46c4d97a115252a39034ec24c2d8862364395e04d926234a898b2f628d290a5324478b7129274818a917a46d0d))
(k 7 23 0x3142e4b715339464872a8a1b289a524b4a186c9314642e5030bd93b29226c8d9728888892d2f42c29495922682842cbd1361849b89110e1fc4e929126454a287b15e2342bcc92222a5210239533152716f1135343146493f26e9486c9434148d8a94e43950d))))))))
(br 94
(br 114
(k 7 18 0x28d3d12e2e24ec8b2e4a393f08591d53c5a8c115e136a393b15aa285c54f12e5285392522e5645793311a5954308f48c4ec8e8a14b44ec5ad4b27e50ca392316a5749997d41c28a9e9331824851911d0b94ec9295d2328f890840a3a51c628a1286142484b90fa4fc5449da5a52d53)
(br 108
(br 92
(k 7 24 0x1060aa5486727e23a1a43086f27e27caf10b45c1dd1f1552b423ca514b0e61bc8b93725c4945752115a47457a260934150707329c4fc57846a9e4d88e8528650e2314928d20d24095122224a1a55d025d252f288840a7a234859912761a45d454d114744c56920e27e91898a924e454d510528654752114c21629a0a2b28f891818a3a0a51a5210ca2a6288a90e218d474c513d23a8281351d525710a9a4a2aa8e90544c8b)
(k 8 27 0x1211812aa51c9294927e50c838a93264e417b5bd3d11730ead84ba5a29e9c8b7a4a0c22a496a3e8e82aa8eae2b5845a422425648e95b25a898a19872d65dcad94727ea8889a96a989f93342c1cc1336051d2ae574555692b2544b2818aa894d0f2204b18e68c833e8fa22604b2955292184b51492a447539045a32564a1a5a232a5aa648c0a511e26cb5296a98a68ea5ac8ea4223e9f89091944c295054ec54424a4d9512721cca49551024843c92d0c24ec1858754c8b88fa1609c3fa4e14e6083f9264c423223245a622a6908411022768890508112d54c20453d1125a2a4b793922c308b488b2a65bca5a2e1c44c4930a548460a3a07d4742d53b08c23a52a0e0fa25a47a4e2e20974851d139574a389927e415130550a70c523d1d56d37))
(br 92
(k 5 19 0x28a3148895524e51c929172664fc3b85d2a626c378990d21b44cc57)
(k 8 26 0x3148f10d28e4142b95d105232435511264451f0224548e2b88c525a1850726227624cb5a4228a24c7f08b18a54d4b2bc5390b05148b14223c5487113211e5944f8fe5a8770a743423e9087114283854c8f20e4cc4188295e2b41595b28e52c8591211e4b8c529418a13e41a8a4848691116c18a578830ae29c939112de54c548a12621cc8594616529c14aa295d42c45927146474988c512e4d84982a43496523a444a3a3e4793122e5745187518a708810152154a38b5434af12e8f91713623a5386124e2664748111d42c20c7526223a70853a7a608111294a711e264388a125a254449072d403c9163e94e4fcaa90511a27c5093d0d28e87092e51c2d88f9472164f42587328c62a6e1c254c868a50e64fc15e5148e98b2b24fc3097d2623149ba3e1d45a96524e5745ac484608b5544305590c14749d8751c228c2a5653025748c93954c8b11f12c3048291924a4c4bd93f56c4ed4729626d13))))
(br 102
(br 114
(k 7 23 0x2765ec498a48932645b0824fc918ac8934ccae85ec9b4a426254d4f45c2668387e14a4744d08d13226caf10d1443484988b91a52c3593f2a62a44b89f0ea3243498212620c9994914f4c51f0c950c1028e92913152d2509b12685823c4d93127e54c8690b25a1acc097908341d1d09532471)
(br 134
(k 7 22 0x1264d8af14629e4f87f1391c425240a3a22aa2899aba2524cd1f09713e182a78a32ba1156524a09f26c448a21121f5211252a42523b8891525545184b5291296248127223c9291f1254844f87127413e1148f9022da99917126474349652423a89487f2425282bd1320e23c5189b14a5a853d1f1ad2a694947181494b28b523aac88a92907908127428aa62bc3499915227cc896523e47499)
(br 139
(br 161
(k 5 16 0xa98950e68892104daa68a91d0309025c86488e52c8586926636454937)
(br 133
(k 5 13 0xa781dab649853cd92de54ca593d266454b193f24256c73)
(k 8 35 0x1b411a4a45489d53c579230e6484933164fc998b92a6ad91e04f06fdaf25a49af665c09323abd9753169e92529258c3a9655bc5ec3717b19c51caf0bda524fa9e1cc9f8972660b90c122a154328711721cc810fa18c5689916a0f23392651c3153327e27a968338ea25a2049531612ab2888aa625c31412a3c9261c49893f2ca2e424cc10ce4845a87318427a234c498b11e57d110ce5644996527427caf56c0e651c999262548926c0b609f44427cab8892ca5ac4e92604c1583707a3c8ad92a2d42a93f12319c4b8c489f1cc27d8b26c1f8a909a1dc348d924e35813e3594f0764447094712a479330569331322941d85b01e3043a89511276c119bb2e66cca394f5ac770873144853d4dc0931dc408891acb88dda9e1c413a35a422529f8c0ae6254318af1c230493a961534a444462c8f10e4c44a8224478e621c3286728e1b49e97318a13c4b8952b6358e14dc4b)))
(br 133
(k 6 25 0x3e8ab8a781f4c50ca1e4568752f21bc388470c22245a8e627611d58d792d667c439771ad1f08136453ca94fc8a86492649402b9a736e50d314fca3877444a98550c225c5a9451464f42d92724a24a4e89326c60933)
(k 8 29 0x13f4c4708499024c93905b1bc3e84dd3f5c4a6835a2218a5a823e384b9a9252cb895292856d254f423e9f893574524b093751c47c56470a924ed330918b51ac3f93d1d413e9b8c122426e5845c9526c88893b09f2ba2229287127a1847329e2549993a11108894f47c96a76574bd8d94fcc194b2de51c9c93d13f4cc25927111495530529b224c9b93b2aa1525a85aafa5144a8888c21267085a8ea08f14aa293716a4484091114a2a44a8e1274274a30d95c43844fa2a0a312e2549d9021f4c923a9081114c4969390f208a3a94d27a48c1f9214fc3b8909b2132338c116a514d596f12616c9f28e1972e42746c84095b2ee1dd111c29098b2ca928952664d81a42546b2d44e8a511228c4d8c90ee2e42748107d13ac488d23a09d9211acb09ab15e26c9e99704c53b1f4c187f5cc47d112f64f89da9e4944c426c8fa224ec9c8d910648408e4dc9f19d5b062a6ea5a7e15d1a4408c2126258c10b64cd29)))))
(br 100
(br 112
(k 4 7 0x93a3e09ca3e4595e51c99965)
(br 133
(k 5 16 0xa2a424cc8b95d2ca4148891924a47c3b89526249c454c1)
(br 114
(k 6 21 0x1294c49e9531494cca389727e21c8f1425149d86b0b993d2765c8a313d1ad1f12948c23d2d24214f23c949471468c8ad86b50c2c4a7)
(k 8 27 0x2bc22c898a70fe1b48296f04e92124a2243f91f1dc1c45884d982458932bc4ec4d91326e26453a8a11322c9743428a23432857266534ac87d20a5bc9b09a4dc9e91f0c24089da4e27647c5092d14311f44d0d0fe4cc54caf08b0c24cc5796524c2247310d524ac95d5ac28c8983e95ead857822c9095e574929332864dc53a1aa581f44590705893928a21c2184d4eca591f3042bc93132494a18970fe1d50d24e2d8868a48a725241c278a9a6656cb789726c3094b2b23589e8a74c429e494770b249c999612a24c49e91f28656c29e868da524454930c2314b901b51513aa799b2a64cc90826c1a44989d21a16d150ea6254f29660897034936a186b26e8b82bd3111e306a79072b25149d8b90e64dc0ee458579152425146d102254274a289998225c8993609d26c459721d50d1331ad3f))))
(br 98
(br 81
(k 5 19 0x8b2c4288b5132534e52263843089f8b910e1f44d9821155c4829291b44fc9d1074442bc7714e2549b893)
(br 114
(k 6 19 0x8126c3287f2c2264539071825945a9624ec584a593324a15e4554f11f29c358690af464204d927e162a484dab617217245a622e61325c90622a514a596f266608a28fe8e89d)
(br 57
(k 5 13 0x9d16a2c426c5714f16c3587711323c3f89d9324dc85881)
(br 139
(k 8 31 0x4d8b64c412925a50c328891c24093913e11a5c86726c3f86d1a4b284092a09f2b6248a50b9194af056c8c93325a50c812224d8439c20ca4592611611d56c4982f1c2409272861265c8650febf814748c9b53c771111c22044689914a4e80929389d1c2a789323256c92870a8611c4196a0ee2e5370ad83109a608770960948c5a2a2d48b13e08ca394316248c8c982574ba92d0c656c0812e424cb1a3a22c204b13044a4672ba4da9e10b23a534ba91528e1545894b0de19ca198293822d1d4dc3f8a504123a4dc929c2594888948459430f220485a4e234528b92624e94e0b991612c3a88d132274ad85b0af24c85a9e2944f88110629c9b91e1822941164449f9152465845294924a50c30a9e272575312e41724589f13a52c5283720423c3b047a3a2d8528c60a65795b0af20c939b22522d4388b112a4b422ce110623c4085a92656c6b)
(k 7 22 0x23e60c3f9161720da4694d08b4442e4b112a27a968652bca2857894aba4f4b50376459b24da161063b85a92508619cae95b2621fca28d60da898988b513c10260c318950e2a791f2261dc58845a721b43f8948b92ee18ca29790d644c4f30452889a961b24745c98323e4c4419452b644c8f26e1b22d49d)))))
(br 96
(br 112
(k 7 31 0x17712a4e43e9ad312908b54a4a989b22653cb094326e23e9684dada23e254a726212a14e1144d9024e43e861474515751292e447c7508f83d22e26d211772543a9712a61149d09d2c40d2a48af1214b4c09712ae4ed5528e59454933)
(br 130
(k 6 20 0x24e8f912112bc96b2bc3588113a4dc27c27246a1a5c8458ea1726c8468890ea4c45496209c9721b48b24c22c87094a3a47ca894e1292bc4d84750d4e49184da2a27426d1326249c950b91843650b)
(br 142
(br 69
(k 7 28 0x9b952464b49a13124c4ac826658a1aa292d06e22a408a79155244dc4109542c3488aa423649e84fd1527c205550b112c0fa8a8b12ca4f43b93711a254871332bc1f47502246c90b0fe908b113eb588995e47c484a710253d290d28754549f91f29e2044f93d1360a90ea1ad152d24693321a5c819c16f0f28aa9e4dc2e40f09c9389b29c53c9509559412a5388625c2e48321a2bd17)
(k 8 24 0x53c868d91425d4b28fa4a424c4190b254349550ea2e453ce513e1b24cc7292712e4d9210a90ee1fc519530f242c5c88a90b0fe2a6729021263a87287527c9689d9432964f49687f48428c454e528439453c8136417b13cb59392664d87f1a4a715b1064ec4349b2d64545c8e5242578125290a7a9224c810ee29e4c49c9872869f8418ea3082549b01a4612d211553c930ee49c4b9330da4d87f21a3648115b18125a49c952724fc228d95cc56caf026c93204b28af106a18b90af394102858ea31649d4b45c4a51313307d2524f4a313e42c1d4b922e44d37))
(br 88
(k 7 21 0x2051502543b9363e94b0b50a7a528a91616529e5ed2923248d0726e0d25388992d5145148aa3e10616a16a1f9361dc8f894a96578458458af12a204a296f23e5353b29699825a5796a4ba1a3944a4610a74c453c4993108b44ca905fcb08af454c993925a5cca1a6246422d0d12e2a4a596f2a64dd170948419024d8af09652c9d86b28a41c8f8a326e44d27)
(br 178
(k 5 24 0xaf13ecf9891b258cac8469ca5cc8f8a9ade2d49c897296948751895148b845c729454a53128629c54937)
(k 8 32 0x7523221a53c06926d4f29a58ca293723e1fc2d9022a6938751ca09ea4253a162bc11227c8593d2923649b1724dc8f877126469310e513e21c8593d29a5143b87f0ea4dca591f4fc234538c222a898aa85ac4da2a1950d09720c9e8bba4e16b24625d0d41c8f8c28951d41a545121296a48a7113113172868af16f1d48faa610e8584550d28a9f811c538d929e8a88126e2748f93e4c48b4a40a49365acb087d4544197f2b65448c92d04d92d1ca869493025bc9f8d229ca686112e52d292864dc3a96328a4c49390b4cc52c584a680d2898fa144538a695e26d212fa0d22e91609e16845a7e0d24f890a1615426ce512a5a810241d3f53cb794b24e4dc898872661f453ab22665482e6458b51ca2549989f09322a564454891164cca985c93a25c2bd270279024349e97b2721b41592d2665393614f624ac8950ba27c3a8c62e6a58539069493718150d17))))))
(br 114
(k 7 20 0x3484fcc0857ae23495323e584508a92921362848f93f4754f16b15a3585697b20c05122c4e89b53ca71310c20f44986515e25c418ad2c2524b111d0d626c9d93f266ad852a42181494208ad0a61f43593d102a189093b2c2544b694724650c3e95d26629507)
(br 139
(k 7 20 0x2b24e94323a13a4449095b0da2c4a1865494408751cc294a90ce2864193f08325c5788883e8451a45489d09d1d49084fcb189d152a789b95f2726644e9334c457d111062e214f2ae8896329d4324252827469194494a196129a5ec4390b61c8b021d9911d20d4314223cd5853a521165893f08b2bc2858714f04b10e45a162a515)
(k 8 31 0x47c5b21654882853c3497127c9197f0ca26683a7e09e2a4a52aa29e9298b27a20ea180f0b12bc4391613b16d5b092aba20a8a8e611653c9f8961529b815c8b44c226548409061e427d6127a3584953f08b23e1cca7a2a44c358550ca4ccb88da08ea92414919152a48892928e11689841a3e0f4348ee10b2d68a99335613c838a52e25ccad845a724d847c5748aa764592521611644c9b08d4c4494a908120e2943493129a4a4ce95506542c295714752103a915484589592225c48297b29e42cad88311e03bad6459111023e925136498aa88b2965c49885d152242df99b31253cac8b101cd154843ca3a0e622c8108b4142a52509b274a7)))))))))))))))),
(br 114
(br 131
(br 134
(k 6 25 0x276578a32161d44d94d116544a284e8af11e4c89c945294468998a52de588b99760952bc40b0e162af83fa5e15e549371512828c82e6bca765149b92b4742dc589792325245d9712722344acc94542042c54119a5f921)
(br 138
(k 5 16 0x142a99610a12dc4289314625e9d85e4b747421cc911d2ec2a49d11d2a2578bf12d29e58921)
(k 8 31 0x13627624628a938932da0fea4a8228a4893527a5c4ab83cad22845e4438c528a5c4564b119a24452a6e15323c1464c8a14dc498a98e62d2c4ac2276364479352d255c9e8bb52c244b09410fa3142c52707d2f423ca108f26c2b6c4a6a2bc5155727628c49a9e4851d06126a4ec4184f2464f44f9534bc26aa2a565445353313327417aa09021532f44693713e5c43b89517655ca489315e5dcb188528208b49c9b947274568911922fd6b14512f26e54c1bda513b51423c9193722cafa3a4ac4e93326a51d390bd1620a14d4959632651314b14b5149d9432462829382c54f66423c6f2de2464eca194b22c2ed372565ac648812669695d12705197a4b42f53544c5649a91659438847aa224444cc909116e8e82f54f2a2b8852a4214636428ca92421845f89513255c475370e63244996513aa088589b4cc1335049d2ae244a88594995149693517a0c21cd1d14f5c4515212bd19)))
(br 133
(br 102
(k 7 22 0x27615a4c96922a176a78912d62762dd410b496e29448a3a314548b309b1524d44889508b2949788327627c2d8c918a2b44c88e9292865b89593d28620d1555c2569492f23649c9a91531a5ec3f89112e3144f87713b44c548fa282166649131062742ec7d14a574568992842849a9292a2264488a918a51426cb74942dd33)
(br 137
(k 7 21 0x9a9763142ecb08b3474176a28c914625c3fa520de5689d84b2c41592cd372d6584309431424ac9d8aea4e2a4409550b34d43e9b215132c2cc99146454958ad29613264a32145204575511624ec5093f24e4ac3097a1b20b127450858ab29d8911324ac938cb1272565989da96166548a88fa162a684798a14237847a6a2f52504fa8a4d521)
(br 142
(k 8 32 0xb10726042c9a32f24c84c96e28c3653b0672343e8a09962ec3c88910a13d2dca112a16e628a08509323153505b86c8fa4ed410e62b2588599421622894b2be5489f93b27a57c9594b26e144c78b11425e81f4b72be4dc8c8390b70b126c6c87d17627c5089597aa08a0ae234816e4da9e27c4b8851b2144ac8871740c250a4204ca6aa786b135174428588e62249e84c9464acbe89527620c2649b1592f26587d12e1321f51b1351844f8a12442922a45096e152629290bb4dc8d9211bc4346585d8cb97a2c4519274dca5b0e1620de6c8851962f4228ac9421f49094a1412dcb885e9424845890d08f2448da6608f1b2315450994dc9496309152c4aca90b14cc3646f0a95c42dca11594344dd350b126a8d8a29352f525)
(br 147
(k 7 26 0x5b8a69362a45d8429661d4256a0b1a9298b18546c5048d2a61b29b892a6a4f429a2c49b89f4949a8ad1ccb084d8b326a20c9e8852a232c5b93715a584378990e61f47f1355ec648a489a8b72649e865a762764587d4a457d3302cc3b59c958c915a908564a288d2369288b27a624be82729a204b08a12421666487d0de2b49113727652830e90a8a46ca788da925849a94b2a64dcbd)
(k 8 35 0x102958b785f459d414ad9b129264a48435455ccd79792b65a53b2fe282c38584995ac1968ca6a2ba4d5152be0a1a8a162308cb6543a935102174468bd08e214508a32b6574628a932e92827a2b28a936524a097512b544544d92d29d845ae61469289daf618caf95353c4ec1522948a87f12e5ad9b4acaf9692924d49ea7e52c2529da664bc14a1bc8b46c5045e87b0fe28c4589712a20ca991b10e4fc9797f14117a2144ba5662c61d770bd5ac648ad266908a288519627622cbb09b2a42c45292f232484468991963246293a1528d8529451f43d87f0a520ca583e92e27c770a7933514458a91422c53713b236454ad9410fa4bc8c9591194dd6d04d95f2522a44e93f13e28c439730b654c9791b2669d94b58c22c4b8cb23c4845896609915a9d91916645491)))))
(br 134
(br 137
(k 6 28 0x9c8bb12e1fc96825946134318a10aa1d4658b31261328e88512a1324e85891a132668508fa29e264a50c687d14a3f8992a426451ca15a41525d9022e215e5296b2b25844c8a10a21d4408a293f11a8e8de25664921)
(br 102
(k 6 17 0x13616ea786495e1ac56cb30c94dc474a517626e504bf04d8af0d6a084c906224598a0952062224578b35642cc8eb66152d28a50b329e204549424dd2b03084126c4188f17e4dc5d8b314225252aa22da2cd1b)
(br 155
(k 5 12 0xaf9192942954517e4a4a89250529664c88c93a23264943)
(k 8 33 0x4cc4853b0c21c4a089f095a762943989328ca386cc5945b4ec598830ee1845093a1fc5149710a0aea5632cb995b2c22849d2fa0fa164a986310e2545088b0e65b9770aa58cb683894a4b4285590cb2568e8b312e0a54cd45133174af0a0a3a14a9d88112e54827442b125144759713b5ecb695f0b32a53f12107d29e5289d8a214a8e8612fc5d82648a96e53caf8bf12e58c2bd6d27e2ecc905b82bd5d2d64cc8b4ac5288d2724945494730e0564b820d2b2e61cd5102653b15225c9b4fcd28b9b2e5b453d5f04da765f85152b474474b32c4154ae88523c14a2244a88710a1f4498b69762343195353c3f88f1661662945897b2ae48499a3a1529597f2b63248ca361392ba5145ed6b0f22149285348313a0cc969622825f9334ac3f8a92da58c2824d94d1922c4c39452be5cca9a9e27c4b86b1662ec3993f50c29411a9d87d2ba16c3f9191664cc56d4f12e0fea295e23d2f))))
(br 153
(k 1 0 0x0)
(br 160
(k 1 0 0x0)
(br 144
(k 5 17 0x11325628a4d54d24617a8d8a2a325849b92f2a64a44a8c915a4c45291d)
(br 138
(br 142
(k 5 16 0xea3788d1222cc458af16e27a604a49322365884ca524c44a52f2462fc1bd2b)
(br 102
(k 6 16 0x46a56204a992725ea785b84693624c4f8a115e2ec59ad61322349d08d0994d51b11b1323a84e9132f2b48ac8d22521664791315e20c5f99213220525)
(k 8 23 0x929590832ae4b4c389f1462ecb88b717e1f492a5217613e2453525254420cb108b4ec57c4d54f1423f99f0599222045649d13646c26c4ba521f49924a9386584e88d18a2a4589362529d95306916248894a8e25292a622b210629e2564c89f24a4da5222cb8894992252a99351312cc25258ac209928e61c37935276a79961ccaf0b093246c9595711a59449d291762c44a53b0a11f49a857a629782ae4587f10628c398872c49a8ad17e5b4b197119246c59850c9b1664ca4611a284af95d25a554b69312c254cac93502daa62748d8aca524c84c8fa15e2b2488d218a13a588971522342688514224c264cb1761f57b0bd9623a82b5290911f44c90229e0e61469489d0b123c9914b32c5daca18a2645984c9226489692b28623c9c94716d4d426492aba2dab08a78aa4c5690b163513)))
(br 146
(k 7 32 0x51cb10bd1149d8831960ba0d22295e1bc2c59b0a217a518615143a8514bd3645985798a1f442891091a8a50c6294f24e464598a2a8e4c85eaee33426415e58ae23149d16f17a46826c51caf2c45995d1465c45d89f10a6243e8cd126204c786ca7613a8c8cb4a42be4d92927e23447a3a29a28694a6217a204a104ca529a89a8a7a7651c5c51913a4a51b1350b146c46d1d2762e64fc96a4626a1a89d31a534a9)
(br 152
(k 2 2 0x3645fd29)
(br 80
(k 4 12 0x8d976a78b12462cc548af2764ac3e937)
(k 8 31 0x604146b28d92b22545689d4a419a969025d44d56d046aa2aa9691295c4a683e951514bb89f87d19a8e825237902348514af15a234911662c40a5ad6a28a311a4652905725613ca99a12b620cb995f28e5d43287324ea89691a12c29a81fd2948c5456d0a9a9e2864d4a994b0a346493aa215e4895f25648c9da5a2322449aa6e4fc2446052946c2c4bd8912365d4b696926a28a4b46c8ca25aa893f17abc827cad1522943a9020d91629489aaa25a49b91b2ea584488812da4fd711371620d6398410a22b2a588d2321844dc9aac21668d858b2a26a38858a528e8b39190c2324468c51522c49d93f2362049d264554a68b08a519a314598b1474bba7214a252a897326e364c092d1715b42a86cab21a417a4c8d918a4098d15111928e4b46598126e1a44a89d4a4464811f49f814a264810e28ca8a15e1c45d8cd13a5153b1531291f53914724e5884cad25355d)))))))))))
(br 108
(br 128
(br 141
(br 144
(k 5 15 0x5f48e8a726e4e430d7915e2ec6689b9421ae54895ad62b49f91f)
(br 83
(k 6 21 0x515490ba23ca923a204888a50b19ae4749892f0555045997a29e47429459ac6514488a161c2a4870c651c475370bd14f54c524b32229382bc3e8a526ea49115e414553d492b42f4c30a095e8f8d3)
(k 8 26 0x14f1050d0966334828a297d6dd4149c8e93d08989923a9384e5fc2f4771474bc11c8708756c30ca797932e5fcadabe55c21ca39ae0b335c4091647c69822c5da3a02f2648e88b0ea194568b28fa2ea9697a0bd26c329611762b48a9450a553c950bb21c26c578c31ae828a2847987474469411465846193b1a64f42789124e186318ad1ae28466a6e0549892464598727a49d372b620aa08ad0c32f430c8116b26430c56d416ac1d45e8925985ea3ea491108295e23a63c5051122a2224096b11d4142641f94a2469e96647c35c4da9e1163e84d9a618953c555410ad4443497623a11a9e852a6e1ac9d86baaa2b43795b14623a89848d4f49ca384d91d216a091f16b23a5997a9f81524754f14a5792f2a61168889310212657c9c9370ea14ca893d24e1acbd0698b6a08a88cd14215e4c88b25e4dc4891d14a5982bd2714a23e4683f93628e518d330d2b)))
(br 155
(k 8 29 0x9a93919a2545988eaa62865d8972f21cca483eaba29d2d03aa3a978d309a91d4b49da3e1132f55515921453ca520a1865750713f0b74d48296b282575452162269185385397a1164b4b095532e296898a1a0e4f49595130c30cd327e575210991ae0a91f44c8850aa5e96b0d22344a89110e30c484cd2b2414a08a51942ec598cd14a5046995a27e30c28a9fa824ac9c8a2a9e29c9889fa7a256d289c93d256ae8aaa5a186909110a106b21c8987f0b65042650b0b72944b8549a628a5d85da9e29ea592b1220e65cc5384f9321125e8528bd1946ed3d09f4aca78b330d3512b0992a47d0c30fa2a6a889a94a28a5753f29e13e3c85d9660d65392b41527)
(br 71
(br 183
(k 7 21 0x2a66194f19629c839492ce27e2ec89a422428a8b716627c6990b17d27612a2148287d13f294bd0d314c30e5e8bb2165ac4195f1a625d350858bb27626ca91844f85e94e3349084c9962cc4442a827cbd19c9697b12a1e43f8d316661a4e22242ca48951865444b53514e4f4978cb2b651c9d89fa8a334a58b3272a088b)
(k 8 24 0xa4a8a4b48a9525b8670a528c4a85998616628c9f12d15d25a9a8ba8a3444538b329a4f4839492f40fa5e8a114a30c4f8a729217a8391f4e435c0fe25d6130c25d4d23a1868391f27e9084fd1f22c4744c8ad145524d305489119a17a3ea26524102a2a164444f841448ac26193113547c5991515a19a8e92111d22c5097608fa7612d2f43c89f15a4749b49c25d3f1874bc58d070308e65b86189b34c4b49792123ead8548a720e1ae1d8d352c2b429e5e94525a938f616e34c51a2a14d484cd07332c2544b430e939671bcbd22a226288a5a5e0fa30c5d13518447c9f14109b2f5050c5a269c9212ec1525d93d2cc4fc5e8c314a26c6b8b327252cc391627e2824b88314634c3b94b0fa27e5e89f16614c4fc8b42d53))
(br 156
(k 5 12 0x8292723e564b295d0aaa424b53522a242668828d22a6a0923)
(br 64
(br 169
(k 7 23 0x49c2dd15276244859131422a4a288d25a11330c4bc4bc5530e93889a7624227c54a3e0aa6b89692a4fc49c9911f524958b9ab216e2cc5d9212b2a288b06993285829ca92453512d2961a49f9450fa244a7a9a15d2ed05096ada51cab94b20a1f4ba896a3e31aac896a8a4f447d3b10b35c6990710b4ac45a820950e6a089f12e2ec859072fa484ac92f2e24f48a99a11649c49d352d2634429752b242c9f91329e4143e92b1324f4a5)
(k 8 34 0x11104b8b316e32d2727e2244f84b9524bc46853a422825d86524622c958ae8938aa50445b2a17a85a6a564a58ac845a42aa8450d21f4195154a68972ea1a4968671ae5e8791224a85d94b24e634ac92b2924fc8894f0fa264a509fa8258c9aa0a1862b2518b745410b4d40e63c9861f49692b49c27e8597d23e2ed590be12453814a54a4e5b88b13518622c5d8690aa1f4428549228a89fa7a2b28382a5272828288f92f5c4a682eca59874d49e92b1665ac938b72aa4fc9686510a5752151444430cca96311253c4b89f0fa1e4a4a4e5f49e8bb0554845b88b1452a44b4911412344fd712b2454cd12713e1764d92111a698a1))
(k 8 31 0x1f48989125e5644a825448a6a5245b97d09a5ac4395912628c4fc8b1271e41ecd32bc25a4a87722a618a0a0e42c991671443181f44495e8285494a2825c4ac8510d230cbb11d33415aa989392a12d2f4b595d2b64d96714527c17cd30a32b64f4a28af20c49c4d49932c1f4a7a960fa35c61ac228a82854d1f1dc26a58ca897f2ee5bcba91d2965143caa62a624e5ea3e132978a58fa2542ec77043a5a579710bd59d1322226a49c2b5531764bc6191119a8a84b8c310627c9e94b1365bcb08bd15e4585f51d29a41496a0e48c7312713513e504aca8a5342886914a23e5e88b20e4449194e25613523a4bcbd28a20a2f57d0a94542581c8bd20e514b71355642146919a48c888e624812730ca520e0865e88391644c2a630ca50ba65c368652f245498a3e1d447ccd08557452cad08b17a4685e8a74b4918e6908b3))))))
(br 130
(br 94
(br 141
(k 8 24 0x47c1ae2885895e184234a713d2e429c410a74d48ea921625984d48b0de408514c31c426e52cc32a288847d352724bc4d454a6e24c5ed472a2a089b94f0c3544af9192ee4753306b93642c9a8a51865dc898890e21a48ea4a08988e4d49e93351cb791d2e628e474d725e24a50444d35102938a891357c44c6bab614149c6ba3e2a24bca398124e584a509b55c2cc4594ea985285294624a498af13626e9e95711316635d651372be35c771414bc28d1f13711949449a8e1371dcaba669582ccbbae64d49194b2be19c8f93708b28251c5991f2bc35c95146282938a093744c6a445b0e2464bcaf90b26a49d7d06f2a65288997615151c9b8d70ba48c4093529229434a4a22649ca087111a2e45894f06528c578529ae55c49c9b30c5a452a3a28a11e1dd4f4cd3f)
(br 147
(k 8 24 0x18716128227c50d4552cb78670144af0f21847b3425acbe9990b9444389812c6bd83d91e2c20faa0a16166515510a0a6a5ad3707d10223a478b32ec4dc4645484495e234510c25eca790b1d11e4c09070795841c8b91252324086186f2f627c9c90729e2547154c2a63e8a28962e42e4af161444a789f246588cc9610c22e45884d5412a22545989f04218c518a70f61c4c08b10b951c258b72bc8888126c12e26cb94ac5149b8618a544c3794313744426ca89114d42ed390691c94dd2510b2e42264d9452d64ad4714f2562251f1814f4504bd9594740e45c93d23e4449295e48d3f)
(k 7 19 0x1450af1c51f1622e49b85c9630ee23cb695126a8883d88d2222c481092a9e4d89b9532e25156f0b89355244d56942c5acb29632b2838859632caa088fa5e13554ccc8a996220453d872568c8a2a4623252cb795731629ccc93730254c5887325e48c52a3a03ea26a382e54712ea995703ea2653c999351729788ca8a1168394914147422c9295126e9f84fcb91334952b0b90b726a4ad1323a4cc61135232b082c4b948d39)))
(br 89
(br 141
(k 8 26 0x3795149c49c5d1ae2c43483793a24e57c810691ae528a093928e5dcb695f52c5bd5b04da92244388a724e5c82ed27116a28d885c9529b830e4da9225438941162464c30c31391bcaf99b44c888a792615e29ea4a7a0b11454dc37a9e5e4a0a3a13a284528af1461374648b12a232499490af2a457cbd8a51264a47712726c57c10a938b7abe378952ee35c528911625ed474ac53ca291d48c494ca96d1515ec488a515f256254c30d729c4f5730c32722e90b11624a505372469a8a98b12ca5b42bc6f0d21528e8a7af61511bd411534d424abbabe1771ae5286ba6a1424389a9722bc4a98614b524a2a16282142474284711bc4889b9862c4c68812222228a93d24642c94a4e1132565fc6f2a2244529612da5dca593d2d635c29949246515474fc05b19c3f84910e464a08b12ca26c4a98648ccd8a913a24d2f)
(k 8 25 0x1162dc9189f23a54c28691866d3f28628aa58c32be9596327a4d4a9a9e28c22c810692ec4788995109fa5637834a461634fc5307f2c444cbb12216261857c8c8a929e958af282544ae94926a54c518a7a8a2ecb191d22c2ec8f4e404554c9ba4aa389f8c317657d0b023d255444191106f1529f8951350ca618bb13f2e44885acc306e4742986d1465882e461a6e1ec41a560ae2e43495125619430ca5152244af0a512a2a44fcb15145a48c9292c22c43c8831224084ac6f2ee27e889510b92c44893a256494a88bb186186b0895162245530564a9b222bc948590be378408379362ecb1892a7e52c658952f6a38c3034b0a4e48e93711e514618b90b910e2bca906f2543916b2de4dcaa89d28e5448c93d28658d5d06f6840e44096212b1bc5493712c4ad1116e12a284a28b94d54149c28c4e83d95e22ca494e1874d45052529658ca89652924fc958618fe24c2e5152464dd2f))
(br 149
(br 84
(k 7 22 0x2462dc26d2512a1a69997113e1dc448cb0de24ca48a111628a2c44d95723e0ba3e9131260ba4b8b709b49c1dc4d88e5bc0fa4949d32c0de93a0e2364895e15eac82c5454742dc2dd274dc14c4d87b11a27c4994b15e1ac5151522656c0cc26ca146c2144887a22a2828da3a28a505271154bc49ca0a4a5c826cb124a4745791b0b149c2753908b1449786f126244a5)
(br 69
(k 8 27 0xb142c489114cc8c93505b9230a630c889392e4514b10c32542b29994a172cba7e2be186a2a361572e48c9610fe2544dd3f12648c5d54b13e28c3384a49b2dc26d45077294b783b9112f624d1b05732c10a24c7712a27c518a516e6988a8caa784f89714a2bc2e5150a51946592947c2e48f99729e17c6587b26e4083b9392de2c2604b785924652ca2a7e17c2dd370f647c8d86d1962444089527428453c9f97112e294b90a55dc489412224742d91f2a629e8d94d1354dca288a9024648585296e0aea2a5c8c3146494859411362546508a9426589d35c2e41266988d10242c578b74cc3085c96215e6b899a96216a08a4a6e4e44cc9d24647507)
(k 8 25 0x27c7f1361ae4944a9131364b84e8b114213a93893a4a194af0af0af4a56b12724a6982847d0f219c4893713a8d861927222186a79351265644289126e9989383e8c30fe27c4988512e4a97526e494cb02c4c31945093907d274444b92361dc488852942844949f20413349c6b8772264e43291b2c44985b2164dcac93507d2044fd2523a2225c88550428a5891b10242ca094d26e24c6105889522a1d4328590a22047d1424cc9a8611365ac11408a4ab521449294511a2c4c328c2b2274a11261840e91126e32c26c5290b10a1ec8a93759c198810ea378b7)))
(br 78
(k 5 17 0x2261722265892f2962052523e27ca909b22c9981ba6e2264784596e35c51883)
(br 154
(k 8 27 0x24e2722265d8a32ea2c69b867284539862bc4cc731195144dc6517126e5488f8aca2a2a4b90b908b15e2eca126e54c510af1722085c4a914f27c810bb18530cd093346c49c25cc311f2bccb0a12dc2a46124a05da365a4ac9b1022a2632cd895526e1245ba4e5489396127a4655d29e1529c85d8af03d9525c9421d42e44691635c1d4c30c306f514955044bc8593918654c3a88d13927c309253622dc710731764cc208710ca952504b088319653cae9292bc3c8494a92364cca50bb24429e5794e1d46b81641e91e114389450e66185491a0732bc618bb22d51062c579864944593329511)
(br 97
(k 5 12 0x2a29388f23e22c858570e20b9284a49712c2514888ba504ad915)
(br 159
(k 8 28 0x47810e5d83e8de8985d2465aca1829a6e226448b5a9e5d4a48a08b129e8e85da6616221cb72a42ba494a928644c9e8891272dcb59332c2444a511b2d64cc9e96129e21c588a528413693a5206f1411f45b86905724a439112524f4b0853286939cd2ea152529492664089394f11a1e44893328625c32844d251221844687926c3391f27a584b913711523a2269295d0b711227cd30fe25c34c2ed1b26c4688d94a548ee0fa0fa57ca49624a8ad9061466b8b288da82534ae9112b259c8a9392aa5244a9332d60289362c43385d16e2944688723e54a9e4f4a194b106584518d725257885823a8f8b72e63b8b114f4dc40846d1d23c53d411151ac26d431594e4a910635c8b)
(k 7 23 0x25e474ae8652660dcaa9431965649b8b71761622ed4511e14f47423a50a365641c9150ca26c2297223e4750b14f1164082c4a711d18153cb919626c40a462722e52516b28aa88205712fa57cbb953122654c489f0de42c478af058a6e234a3a362728e95d151494ac8b92942ea5a44d9331622bc8fa3649541))))))))
(br 131
(br 144
(br 97
(k 8 30 0x6734ca50de09e9385726e1ec438528cd0c24b43c88d23c6b84a94704591e1ac2048928e4e44a94a11e9b866a224b44a4a109515c2047328c1061cd2912a42893840abe4449b972161664a8a26176222aa9192fa1445092d11aba895850cd34a4938510791a42055533a334a8820d2911e1c44495f22c2e91926e4b5450cd11a8a89992725e2843c93908a184968bb1d41d42eca12be4b49b8da17614a4780f86f09b11c9985b10a4e42b94610a41846a6e1165c97a2be2946985d95f3346b9131dc4a422ca526e1743b87347408b294732bc284154224472045c96b0e6a08938a30b917a4b49b0e65445794e2862e458d272825ac948ad8434dc4dd110a526ea892d0a313c11e51b0e14a3985290612d6648b0732bc9f)
(k 8 34 0x1a62bca58668bd5ac5152316b5e48593723a09b2263089313e17aa58459766149b82ec8b2e4438730d224e5685d8a628435c950de12a6981a48e895172a29552bc4e85e89d15e2e44294b12a46a8216e3345c8d30d35ac504af15a1851104a9161165789f10a1766989194126e5c88d1422826b91d22616e9383795a9486994b23a8a84683355531654c9392325e5742dc2ec8b25e48d292949689312a26e54c4e92d1ae5086509baee8885552913a578888ea13aa08c18529021ec9693705799a23c8d2a4295750cd21419a2a46f2b423254ca592312a1e4568348ca6b89325a2ec5797a2825d4c39372522a6574979372da5297212a2843a9773026548c8a91728aa6617a0458b71a45e96f514a887913660ca992f294a088d13e21c368a113a45422ca915a21414a5544f88d112284429022f454a4e254338bd8f656c5189386923a2f4af09b12a2f4a8a660b749c4f8671aca7))
(br 93
(k 5 16 0xa49592a2594aa93d29a0a2a092d2461d4308508a522a49d1d09f4445c929)
(br 94
(k 6 20 0x1332ca554428a525e48c89830eb08f2938612c62c44cc294aa94b23d111395d449c7f1614ac5d4aa8a5a561868ea5a08b474b91192c22e49c9112bc59549)
(k 8 31 0x26e58a2253c4284098629c5841274cc5187f564a388d31227c539792d64ec66a925f4b28c34542a4ad11d2bc2c4568a52ca504b08b089910a5f4529524b4a69515144cc9d0a5916514a991d2a227ca09721454acaa9372221fc52c999550fe9e8a529a23c8992f246504a88a5a5a274408ee0619334ac4c8a58e623cbe92f4544ad550b11545c8852ca44c919372a2294a6852c8b444a0ae20276529628e9512ea554968850ea30cb2a929c8284a093d2764748b2d61fcb985548b4545788a9722669b8ad2469489481fc94a565f4aa9620f2408ad14a48c4e9372222964a4ba87330e23cb395328aa68535115044f849d111862644449f1422b43988f28a4a52d12b4e42c54f14e4a812a30c528ad444454b91529592f1411445854d0c322a27c579592ca4c88d2fa23c9b95328a2664dca8a521cca788fa72ae919))))
(br 133
(br 144
(br 97
(k 8 31 0x26a598512848111e1424d89708c95d584ab89b25662c99895ade22449c7f29603c42847a220948e89f9852c24ad29014d570974fc42902a184ad2728ca504088b294598760a3284570be94b1121dc2e8531465284591e4649892a24e6986b92f1cc49c4d4519292629f9632a21cccd0b3a7e50cc599724a4c4a492f11621c2848f23255c4f97614925e6ba3628a2fa6148d94a28c25d1947c55c1044d92b25c938850ba1bca5877076116698470d716c25d2f23604750cbb14547c50c730312ccb9)
(k 8 32 0x13b26a57c2bac287713613a5997f2a22d65453f29a32c2549fa560875ec8b13f5bc47cd323627eb1844d8532e5bcb191b56c5f4a2a3a23aa4849d1f55d4113f282a196108997d38e58d3f13f4ac2cd2936657cd098f09b4442e535151654226515415e44f87308d32cb58d314a55c8d94355427e8994352c2262dc2f49714352d4135226cb092b35c51495a5e2be35ca189b4c409735c598d31764bd5722646cb5a3216115a18c4489d35c8d953143554988772be1369f84749b12a35c4084b8f64a449cd34ac274a31434bc5548f14932c27ea197616d4d5194cc4d447c9a9125342255f0a52be4cccb17d1dc47cb92b650c49cd725e1722f49b0bd4ac49cb189d26652d111452a64ac4e8cb13e52c8d96646525))
(br 138
(k 8 31 0x13f2a417249c6994523626abe889ac266c44d9130e2ee4d952444948c353c49d6913f17665852d271a62b4c389711624e4fc9b27c152b4a6626a32d5711308b4d4b493b266a189f8b912a574b587310246cab92922250d5508122649c8d95757c2366192911b2652f0c3162418152a79724443e8b112e29e9992912a2b453cc32aa4bcae95f2266b840a321452c52508b1ae0d349cc317555c978aa93329e2a42b87d12232c328ad2d65153f0d354c34c09f2c55527654c9493524a5a4a297322c97972958cc93f32e59c3b8c3916464a18b90992dca58d71610938de9f94914b5d46649f86626a5c91913f4acafa9e0fe97861d351434fc2be9fa564bc8caae16b0d722c9a979186a49112fa554af8c3a7e4bc2791946c27e329750ea27e4ac24527204478a4a36518a5a4a27e32cb99872ce146a794354c06f4d49f91d1222a4cda9e50ca595f2ba4445892f2ecb3)
(br 141
(k 8 31 0x53cb317a4c45c45e82cd110761312f4a54dc554891a35b44c56107d63ca88b2a9229e549854fc244a093117ac58a4a8a28235847aa61524d8812d62de54c21d870bd65c44a4a29e17a9b97730e24e28a544c3a9e1912cc9ba3a928890c8a92bd9115cc97849cc2a9266c928a7a5e4fcc3a520a0a7e599292f65dc97911292ad847851466d252aa2529389289e2445b531524c39662e65e8478b61669b92f2226b8b5892aa68f8ab85993b2bea7a3212914f5245e96654c448771365bc9987d23247c5492a24a2322dab594128ab29532f649cd38890e613723cbd08926c494cd13710e16c6998556c504670459669f8928bd15a5192f23e23e34c8e96f2964bc5bc54866a820e693a6e26cbb1251614dc989190ce11e8f9864cd35)
(br 153
(k 8 30 0x2e45fd3108a549410a21a43a8992ba2326b88110632c5892529230c585292221ae4fc2051123a1168c858a822a42755f19a29e4fc549352a625c8e9292825b81f4a90ee2743c83b0be2445089516225c51a6e1622a4555292925042c5110d74d430d310a949453c6d08b18c2a48107612e524a79361362f8b292920c30c6baf6022ad2204a49164a4a097b26a4444185f33e2d85d0f65c84b8a92b412e5c8ad122224238852ba59ccf8a312a294a785c9252324dc238370de15c338a330c2f96f34c4fccb4ac26e2ea9887b2ba204a9292494bb1254bc49449535102274618b915a504989611064a44ad1149c14f54c9f89bafe14ac5856ace15c618a99ae19ca188e972515312ae104a4854cab93f594a69355442e245a5626e4b88e8c223a4dd410aea62b08929622925c48113f20c5152f15149c4fc2becda9e52c465570d762c53537444bd)
(br 136
(k 7 23 0xbd06729e6bc699572e65b4af89fa8252c9d94d5842f5370c24944942aa9aa6e13cbd97d0d3204a68b397b2e43797727655cac95f282b7823d354743e85c85c89ba6a5ac298995449f8b090227e3391d1a69586145556f2048f97d16653cc38d32a266cac95f29621498925574172929552fa5b44c49927426e29ebea6a52caa98d3022aa61cc2973574cd95910a1f529)
(k 8 26 0x5c8830e2144c695d0fe28c428cd28a1f4338731321321729a89117654823d512ba5e4b49913024c4a283aa9a5f40ce9aab22aaa496613e3484b9352562cc81054ab2296a09311724e853c55ca7942166b09850b3544264b71761021cc9f88312e2dc9b0952b45ca6a604428a893f296555450aa95128453cb0a7e2629a86d0811942646115115d4fc9a84d9762883f96e2c65c84c95aa482643f9662e859a820bb14b264a084f1ae14cb354c2949f8d21f5290294c327c5b8b92341841144fa561b34ac810fa664a48d32c6256618951491069f962054ad2a0854a4a6941cd4533227e27d8108914a61848b2216e30d2b13f13f4dca79a124a2844fd912cc61459a528e8ae91d2621f410d7d0c251458c58d3561c56892b0226c524b12561544d53f1514dc58c812c21e4bd))))))
(br 164
(k 1 0 0x0)
(br 137
(br 94
(br 144
(k 7 23 0x13f494a3aa63797b2c6172a194b09b16d2ba1e4449021cc610731142e5991260ee2823225c9772d61a54746c16d2b54147c54c8c947222b7892a5a58449c46c12aa39514649fa824b4a186a5535bcae86923e5c49a96151435c5ca6e11b1849b8b923451c235270a52243c8a3a360fe6b8831472544d45995d4dc28a8d84a1022ed4308f25c25cb90d74b48f8af30c5048d89bade58d1d)
(br 141
(k 7 22 0x928928994d42a651d2508f4d4ca91f504594711755b449da531e2a28c92f1351414949c8932c2a2892a6224a5942cd115dc53c8cae226a49d7b1414b435d1d16d0fa474468a928a4e4b29312329b82d8b888e26a93844847504494b294b53c97861a6e24e9c931093a22968518889362b84dd2d5dc8e8234af35d2b)
(k 8 26 0x972dd4126a4c49d9593025c4a8a7e1c4ae94716712e2cab197928e14a50c9a97223ad28712ba2c6a89812e2a9861b162c6be92b0478b91864ad3952c12f2c52512535ca797112b1c56f14b2de8c8a794758425c5ba220974fc54d632965bc1945b2042829f9350d7444a289fa565753705845c9861865d8611611fc5785c8e6114c58a88fa88888a5654c5f5391415142fa8ca622de4c8328b90fe26444919088976b78af91128250c9893537651c4296b26c5454514b0b35049a95e15e2b2a89453022941c5352622868898f1cc25ca2a561414fc810c2aa696a4a0b30e68893f2a69b8a99452624b4bd93747d27)))
(br 89
(br 97
(k 7 31 0x204c59712761b43a87b2c45091d2ce484a98b925222a11b584a09532964fca7843284410be13f2447707f0ee4288d89e1c4284af0a292949c9c96d24254caf91b05e4a85790e0b11943b91e0d62362bc7110e20c429320af1ec3f92f28e2e5431350ee24e15c23a365dcb388726c14226d1b15e254478de08f52c4a8a0a4e8c82525291b0952c44388f1963f8b914226537)
(br 146
(k 8 23 0xa09110a31362745ac2ec9b644a785ca562f23f84d5515bd2712746402cac94727648ca783f14a50c8e97d5149482523393514111c5097716221d470a58a116253d4754c4d99b09aa8ec391d1412ca1528e97d2be9f8a99352c663cc097d2d21749696f2324c452858a5693a3614a35aa993f0c24642293515359494aba0a38af57c4c88cb0e4c4bca362364394508735ccd8832462be4d4a397d4fc5b95d2ce3b82ec9f92726a228292620dc57891135184594d68d25642e51d4e446c939294544d4508b90ba0de3a93914a908a896f27e4b52f)
(k 8 26 0x1624a44d9470ee4dc5b866a861b42886923224c4291d16528e4a48c8b728649cad11b21c214b911b26e50821d212aa474a915e13553c5045057509b4753f17126ab78a791557c4744d8fe19a5b846c9aa9e5bd291ae0755043d9872a65b466959262464a29390ba0ce4a45d9025bc8a88351c21ccd8572be26a9b96f5ac474a513f2f620c9089d5742f2a7840aa615aa89470ea27e176a99892a248c9c92126a1d4504b96144a56f152172ac8b5a2a1744aca549c51c5051125a10e2955312125a9f91509b4741a4d72bc6f25e033a4e949450ea252b395f27630e9792314f4dc9f92b14b30254c1e92d46c0ce9a89495e28ab88b10d28a80caac867302454408194a46d11e0a315e46c58a2a4dc26d2d14a4884d8409464289d0af26aa184d88a9291941957111e2828d89d4c453c605794740331949d8a51ae21d45256554918812364dc4e95125a504a90455452524dca313a23c348a52dc99)))
(br 84
(k 8 26 0x25e1651654fcac9624d4ba8510ba0a22c4af1394752511b28e294ac935126204659321622049589d2dc2dd3715a14a24e9a9a1322544b91472be53cb192f11b4754504953f2ee4bd4115f4aca892712746c4a93734296893849440aa69a84ea7e1dc1329a8ad13a5bc8f1412e49bace2f22f21f5395c449c398b918b4e4c0945574b082c457d1d132274969452ba5652526e58495a620a796247893a6a15d2d653c0a298ace9a8399222f28e92d0ce0e69d83999a28c23cb12645752b159162408b594f46c565251352e51514b12f46c9197b26a2b4a08812e22828e8a097628a93a3214a624aa81dc9389713a234810bb12e1fc5187311e329370a232c5b8928bb2244fc8da562542ed1908f87714c9f8cb2bd41179474b085c91b0ca2148e95a17521)
(br 91
(k 4 6 0x52c9d49427492a7e12e5c8a5)
(br 86
(k 5 17 0x4c8478fe8895322a50c908930d21632424d94b12b24c9f86314620c4e8312bc4848712e244588bb)
(k 8 24 0x29419949ca512e1dc4481891526e9f94b10a174c303f89b2ba48ca52521ec3888f2ec27e1462ec6730c9499a07530c61089172a085d9264b449c318429361268d8890c30aa4a4a30672344a5a90bb12e52852a561fca109394a504969962741bc4d89091a2c412b4a4af0e623c4b8c22222c53f0f61626583e8ea1744083e94a0e29a8a091b26e1749687510223c3587b1265089f84d4a5a42252445272941152d22a22a50ca10972c4464908d70ae4449498b26e23c1586d0ee2c51b10e0ca5bc1252b0ae12714d1b11b4fc5195e618194c3097204594570e623ca79590c34a4485150c32841cc6d1191ec498af10e26e1c46913514aae8528ba1f4589764a89594b095a361cc6b88aa4e4b428e4d92b13546d292825786194a1154c4379812e25048892d10a24ccb12d20411146caf11a19d3f24620c4a537137252588af857a6a24ca094223c99))))))
(br 144
(k 8 25 0x8d98626a92853a862bc50c3386930a57d1f13d2cc4dc9f19627a9183a9370af4ac296a3834a6e528ad13321451c9fa2a26e4a84f8c34d457c96a369d84ec61a6e26abe94b2de6144d4afa3658417a61a5a454aa89b5b415a2bc4b94b27661495a8232cca94d0bd26a4dd3316f26e6186193750c29c9f15b1665dcbd8d313632c4dd5f2ce5344f91e8e84ac9b26a266294b713e0a546cc312b254ae92311b29c10299a862669289aa3e16e2b4618cd4a45048f95e1164d49b85d0721ac239572762665b95b0e2266398aa95e1ec91852a365c9ae0b5a2ab094d2a24fc99895b3619cb789d28e13e9186f2be50409653895986aa91d11e0a71514ac44aaa5853708947c2b45b56f2c29a86192331266cbe8cd2564cc3795f09b5045693511e47d8509d0894dc5c85c9366642e57d49527)
(br 149
(br 141
(k 6 18 0x2bc458bd08b0de2be5e9365cc28c3db3613622c5b08b52c1bcb909b204698a392611625a8c8471a6544669865042545793a11d10a3ba6e12a1265e8d60de25a2823fabe35c619350a5a8230d2708527a52d51131464b3)
(k 8 29 0x194948810a30454a41dc96a6e106388949366185e8b127c2546b95e1624ec4f89710a5546689924a2045289691647c9b93a13e4942de4e9626148e94d26a51c59cc32660fe9b84b48133428cbd23e9389b89993a1ae5e84a8da2524c89f2b42744d4cd081294c594723e1026b91d065a665549d8d30a32944e8974dc2052715a2625896e08b27e35cc094110a24e928a54dc5795d12527a408aeb4e26ec59292cc2dc338972a224c1a4d70a51443d91f1622f4298a09025343a88ea6a49c4f95b18649416e34d334dc4746bae655419cb324614f4ccada965c84fc4d972214ce85c96626ab797128e2542c47f14626450cb98a3a965552906b94f12a2cca5a8616c9a95e2ae2cc4093508b14cb884f2de19c3f84094625c6b9472dc35d1f0969992ba51c9893558438a4e27e5685c89915e51c938ad34d15))
(br 154
(k 8 30 0x7715a2e4aa93d14e0a0a6e5e89931eb189b0bd27a6b91d46c5996711b186bd88f8f623e8c88f93d4fcae92516b4c430d150af23e2cc5c8a719a1ec4b94b22a4945d19653c4f828c27c5bd2523d3729e52c4189493747c35ca70bd26c2bccb13b18619a9691f1364a86189546c2e41fcbd1ec2e57b0c324a4748d8b90f62a2c289b2cc30c8d8b92aa5749ba629382953724c2bd431470d72f4a194f122534b78b911523eb192724a2325a4a195724e47d1d1434a4d6a661374c46b8972de5b4949191374f4a592d13e2368e95124a50c4a54f2ba45565)
(k 8 26 0x21427aa894110258cac9292f62ca988c329a4ecae8b1a6626626e5296e09b46c48d336144a5434fc2e44cd372ba5f44e9290fe92853c8b23628c4c92515e574478c32764c5150a1a464cc951a611e8c89284784d97211ea797a0fe4a98b0bb14f2ccb58994dc2865cb4a14a3989b93a14aca8afa662fa8a841a521724a4bd94725a66cc58732d22749b87b2825b4a68a534a6542cd552669888ea3614a23c92a32938528495374fcc2a3e23e14309b2645ca2a4b4c495f2a25049d8811432ce2cc9487f29632c3b93b15e35c4ba4a252698b09164f4ad8938ad17a1d44289514a534c29232a234c6595b2d2504baa3e09949c8f92927a544698a529656c458952ca5d5374fc47c73096a4a5944288b3322549d2325c49f))))))))))
(br 105
(br 134
(br 138
(br 102
(k 6 22 0x1861072eca185710e5088312e4ac5f8a916e0452043093a2bc17353d9526a4bc3e9512e425d1f15526a5657d13512a28c5f8b715247c510b95942ec949972be59c4b91f25620c4996517e2dc578ba12a3a925)
(k 8 25 0x5885cd2b236bd85714650c9093519b0b12ec9d93f0a746c4cc9da5620c2544d9460971065897947c4cc49ac65a49085188391a9a95e1625f8949490aca9e48c9c93511f2ba2c43e8a91aa3689712b286b58a792b41c48d795ec236bd88fa7653829c6d4bc2c52508126a5ac979652be252aaa6614f2843895126ab482a929484b90772be4bc959730fe1aa4289723e4b4b29352e25848089f1462bc41c9a9730965942e95f2da5648588314e4bc578bb92f4ec2051b09a9724cd2b1334fc4ac970c3a6a12e36a3e0a71741d535184a105241ec4aa5246c4b266114468a32762bc4ed7113f2166545d083b0208a349022b24391f1b4b285b2c4c304a89d92f27e3698929e0da4084daca36c5b861a0e42c5ccb90af2a25ac9c93a2b28c85ca465887912621545))
(br 144
(k 8 34 0x6d444284d525e14240829cd5254a2986145204bf272275630a7294274b70204a10a25f42e8838d2266ab89322248c858bea5e9493f10747c26e3ba8212a5784a9417142aa4dd3323642caf92325e47cb49392a24fc4eb6a12a25e4dca527ed292b0a52225f8949722822949195b1362fcda93f0a55b45cb0208b4a46511123e2e47509f94ac2822a8a23e9299a14e3c855ccd2a42dc458a6986544b595b2ae14a9b8bf11f137294a714d6146055f27e2b64dc3351f5142ec650c31d45049191925a9980aab39712365acaf94914a4693926e30c6692d28a4ccaea4a5d45443685392a1e49184acb92a4134a53544fc528a6a4a19aaf85ca6e2ea5095709b46c494650a557461a229d82929f8a756c4cc9da6e2365784a8a130c4ccc69494bc2ec29cd51869486509f92a6684a8b951456c25cdb20e4ac9f8389861345494a16e29c9991122c276958bfa6685865ca74051d)
(br 141
(br 167
(k 8 24 0x2a44e9332e4509450fe2542fca50932922844d86723e4ed2511d0929524d9624b4184cd0a123e5183b8b10509022c5410a935423830ad2136998a28f623a26cbf0fe0fa5288e93f0fe2746d91e2828f8ab8ce5d85d85ac6da4a1f4999231025149d85f2e49685299a1365ed5712d4ac8f821ca90a92344d84094a4cc368bb0f65f8670fe2985044ecbf16c2598b2b624c1d9330f61fc5d92d08291d152ab87326c3188ea5647c6d895146378282bb9392762ee469a119a26c548ee4741bd7d12d3542389307719c928a52bc0ba5091f17e4745198710223a668b114a6189c89c9861723691d1b61725f9050b9514284790852942e49d0a14044b4b10db1521b43c89d202514968b12bca7)
(k 7 18 0x3b88106f26e2da3e86111128a5449c8a52741dc26c812e4cd1514ac294a30a529c294a911f25a588a287714e354469b732e4444393f2bc294294a117e2bc829111aa234538b916261857a4a2ee3342981dd8f1112e46a91911e2953714623e588514772bc63c9b98654c5748fa7e26edd8a29369d86682c5412a424a9b89baae2bc58ae61412a59712b26c54d3913f5dc3c9610c34bc4dc9c94e1974fc254c324a514339770a929c9b8b156d1d))
(br 150
(k 8 26 0x9d05d1b629e578870654aa83236897a766049c9512caac86506d494919621545d4810c321414e2bc3782d32a618691262ec918a79626a8a789d95e24c409372a436c4d9070ba0c24946512e4dc2a87515930c428fa29e0ea6193912e29c57a6a2ee2ee958a708541cb695f2462baaba221292222765885712e41c9b2fc04392a22499962a790126a20cb712b0bb4bca79070ba5ac20e57a6622c41cc324a4dc2a92310a4d545050a664dc808a093a174a896505d1021424da222d2a28998892dc2144a4a1106518514452fc2aa5149d24a1fc3388b10a144809390c230c4b8a11a44444fc34942578085352a4cd)
(br 102
(k 7 18 0x8fa8a1766344284294a9492b204b29511411c48e8388ba1022945f8774442fc4ec5f88f24a1ecb29112749c8611a420e348a52bc154429250812941f44592a102318570c21a4518a928447c8885284dd6f17ca125626aa288886e0f6578572761023b8750a1474c30919360d28389d0ea4ac25e949392ca5444da9e32a549450a1474b9)
(k 8 27 0x2945541724bc8f95e2fca4850a765349a8a89aaa796128225c225454e423ea4969204888b114105b85f2bc5f90710622cab92f2325ac918a0a7658853d392a21a49792323229c2bca888927229c9789b232a0a0a19530261ca888d0428ee82937246a78828829485785b9622849b9690f61625d92a20a3a81a51f25e4949708b2941629d969204495112744ec1c4851aa18453ca12c244458a3a14225225ea296248c1152523213aa88511020b42e87511a162ba882ad21e48894926a3548e8da08d50482891962574a78b48a2a7640891a4a20a2469daa22c247c1455116226ca50b923a2dc1dd2b136494919425489c89c94a204c3))))))
(br 128
(br 144
(k 8 38 0x16121647c9590709a1744695527a4542a87910b20e524398a303989f5751f091604b893d0aa4545345351f1a54ec2e9a130251c8a8f2284ad3542b43541023995a4dd1f2f65ac4d94b2aa2ce50c8591f55c5c4b687f12a46a6a0e620e56a3a23e968be86d1aa0da1423c9350aa5f44694e28a518410a15b48ea520d2252a68ad89ca5614e9d853a4e6a883a3a20e4d8839264fc47c9f2bc2869393715e47c1ed350fe21c4b89f09f47444846d1d2843797606a8ee1ac1f96d11a17c55c690fe186a489889216c9f8bb2042045325a11a31840ae21022446d1261863783ba5248c4482506d114328550814543a91d2fc514db0bf2a430c9b8932464ec9584a4c31aa9393f23e1d4539160a991d284a72dc30c28415a2ec8132a102508a39072bc1461364092a2fc390be88a2884f84a28a4583486a61a5212ac28911524742e8650ea454cd)
(br 109
(k 7 40 0x9e82bc519852f654c3f8bf10a23c3d86f46c46d3f0ca1cc45a3a15e4c9550912a6ae97129a5644756904894d0654752d11d184c38850af5044746d2b24ed1f2a223a9a87907d1d44748d11d17e2444693d2a22ecac94d26a1945b95d28e4388108fa369488d85791a9c829caf2ba4e462a0a25a88851cbc95e8a84551d48c5acae94f14e55c9c8732524449b13728a5ec5f93d15a26c4dca72464a4b892b2a661d07)
(br 149
(k 8 24 0x30a6e1422224d52d0c32225195115e4152728e1028f8568f22144d4a90ad28e4c4cf97b2d64143c96f2a242c5bc9b11f2054f29627a137474a3a5a9f851428d2d32e23e9f98d0fe5eca593d145534828852054104149a94129e52545136214214cd1424b49ba4e44457aba0af27ea285313e4eca089714226cd511f4e4919290a907715e2557d0c51242fa548de1d4a8853caf1365085495a1324082bc54a826685794726e25c438a3162618b58a315a2f86697e8d8a28810af1471945695316e59c4f88114649c3148711b17c21cbf53c146408368ca6183e8c31622486189d9522b84ec8891d10625450a4e30c8b04293e16c5f8a79622b4d50831361bc5f8ad12730c4a97b08746d5d0a933515)
(br 154
(k 8 25 0x7e16e0992dd2d12652cba9572aa8e8c304a9865084891d0ee30ca897623a5f861854a3a5684b44ca3a2fc468811425aca595d2a241485a7e24e2849b1514441522ec61a4e26c49d112d651c9f89529e9d8a281763e8a12768ea3e21c49c6191d28c585230fe8a82ba5494b2d64544395749c5b8930ee4f45f89b24647531018a8fa2a1b43f94b17e55d1d1860925689b0a92842549111d48c4988aa223c8a088f8b2a0e4c8c318a5784991f1422bd3912d4a40c347d452b650c5388b07a1242a9230fe51cab86112228a9b90b17e41cd5)
(k 8 24 0x4da9e4dca292d2828d90b0a714242d2717d41c5684d97647c454919652d6574498a12aa0d4a08951025b85a51d23409b5748e92d5048a8bf3341329695d2444c5051054e44754d035482a4e8a891a3e4446682344c8de5aca692d1272dc3588da8e25a91891a7214547ca58a7a3651cb5a2a11b26d612a41cca789b272ad894848c9f22272cb58b729693a860bb1aa4a4968a31623152710b2dcb591127256c5051b4dc2c48304da3621448d1d16e4dc9491123e1a42a52d2165fa7e09d8a4a825dc2f28fa8e8d88fa0a14eb789fac215ca695250c2a439a4e56c8885f09341c418d52525789f9051aa15a28a574a949c949532b6b38c3)))))
(br 130
(br 138
(k 8 27 0x26c919590af17c2a4b70e609595e5b9232b226c7d0950af23648c979524388f9591369382888b23e5c81aca90d507d144468ee49c6f2f215a2e4c302bc9d18a28c9517e2b4ac8b960413a57ac22d65644689d15a47c918a497216c3f8d20579624a88311e314458bf1452e4349872f238852453d1f4c4bc9334d423e15e5489b2c4b08c326a116348309725655d026d452bd510a29720b926d2b24e1fc4e8a320428c08b266234b925e9886d0b91f45190724e26657952116309792ba24ea884a98642822c1aa624468de2dc358612a451a6241c53d1d2ba136a892f0b912e3e88124c2bc4092312e49c2a53515a2ec5f97907930c9f04c4b90b949c8388f26a45a2211b2bc2a52725e2a28f89f1aa23c8e90b10230c348439722748894e12b24e5c9490e621c12640a8a2b23e88d127254544a912723e6285fac60a9a560fa17c45a3e50c9388fa22998874c41165c87d2228389393f474db)
(br 141
(k 8 30 0x8f81bcaf23e4a43487b12a55c528812fa5c42ae548660925c491162a28a08c215e594a3a724f41874e46f2820faa28975242fa3e8af0b95043b8815742ee57a6629c24e2f2539b64bcab8b113a26c5f8be1d40b14e49e93f53c9589723e27493816561d6953c8e9a128e28cc6a8292911036d3332e5dcab9292464f54f2a64bc9c88712e2ec9f81c4a92443585154926c15e6da4e23c49c5398a1525f95b54424414e578a52922fc999192aa494b695b0c2314a91272e4888814d4244c3)
(br 136
(k 5 19 0x15d41cc3a4e1fc8c95b27a5ec644b283494a24e6da562f6b1971274a396d29230c9a931)
(br 153
(k 8 26 0x910b70f2224628c313628c5282344893117c588c3129124458a50ea204628b725449d5706aa4e2dc618a510a2e4989292ca1dd3924a272a4a565442624ac58947286534839410a6b495108f2562c4578892b60b12bd072861225f8578a629ca3a8a1724ac9f9aa28a979391362562ca47c858b3ad25c95125e30e47c53aa62c49a8b74945444d54548c26c5146a95e8c891ade0b947c26d2b2629382e4b72464bc4995724e29cc093911e2c51d0524b147c8e8b913a5bc9f8af294a909295e47423e4e93114f4e44e5a10c2644919412e41595c5394a426294aa22ba408144504812622ce3e8b71522944595b2862fca8a3e4a42451d27e15ea3923514db)
(k 7 19 0x5c854cdb1351b64d9432ae4ac2f8958db27e4c4bc9472544a51912b20c4949f2bc2e48115122c47827e5c952172c595111d18a2b44188d2940be5ba561524b85292a2822686908312216c5c8db2bc2446a8ad1022a49f0308be2624886b30e5e49487b24a544b102f8db2bc8508f15e2444b89f12a116a88a5162274bb0b928a2dc3485b93a544578b129c27c6a8b91624c4a092930d1f)))))
(br 131
(br 109
(k 8 26 0x22208f24456856a422ec454908c510a5487114f152518909420d2a086514f1cd1d1455ac2355d1292424088e894a8a1f49689529e2b4508a926c4ac5ad15122588a4848a3a2ba8f94a097aba8a8b129e4c88f93508eb025b92d0de4bc4a48e8655242a5410e622421c9506b3144c8850fa25a58829cb94542e49095a1ec4a49c850a424544a4c525a4d88f9491624b4a88a52ba204b589915a488508a922a2b4294b128c4d4528b12822928e9761532442d9832ce5bcb093710e5ac4d92324252d1905caa214e8a85b8e65a42c49a93633a518969512442e51f0a71629491944527)
(br 144
(br 69
(k 8 24 0x2525293708714a889452461128584a44494a5acb711f54c468a3020431294a70811290a5535272ba252a297219a4445bae214a47c5189b11a9a84095311e28c8f945136244510a5146254468ce24c1334d4bca3e5482525ca92069524a5126274d50b717224e4da821aa2945ca3a123222669351464cc3d94113635453a5a16317650869035847879664a1232528730690a53545eca12824749ca9214a4551f0c21422864757b23e1ccb90695144cc770a1136968509431ecc3)
(br 64
(k 8 25 0x5392b06a88929d0b27a9393506f16cab8bf0915144aca58ee09542c3da3e24c96849c96a524449a8d52ec2ae998bb25a19c498bf2fa2a433488a6a1cc49cb91aa21c610b91423544389550415a8f8492da1549a9571124b4668730334692b4952560791dc9b0cd16c134a30ce07a454a10d50ea4883991a29247c9e88915b28cbd88f89e4ac5d94a0e6a0858d1526e294aaa2228204758495995644ab8568ba1428f8889222665383c895a22b587b0a3224122858ad1cc23cbb49cc3)
(k 8 27 0x23d272ae13c438ad97b29c4d98628c4e8bf16e1342d844a5a24c1bc63d2722a256ad93517614149ca90ca578a288d22a5c9790b704992aa08c30bb1866a8a0a5a24e52d2b12b2e51d09497b1125d99b13a24c5b86f2164ac4a41c43c9aa1fc3287326e21c498b71220de4ea8a52c9186a88d2e47709b0a193716749c498b74a49594b152244c186aab64548592a24e5c825a549aa9a8938eab584692d23a28c288753340d52824d4508670c628ca58c31061943da4e578bb0691d48f92d0ad1dc498bf16e155246234a98a924e4a93722a1d42898526a1744d57133425e939729982bc1e4399370a22bc224bb13628cc31374cc2bd1d0de5742bc651373545492a2e44e85b12652911)))
(br 149
(k 7 25 0xb10921624a8d524e6187f1262fc1fcb707f1dc43822d1517419a9394a1154a4470c5244334af1271714ccb495d1225c830d150852bc3c9611aa5349a9511330f25accf95726e52c93972095454cd0951749e8a51224b54511150430c504ab8930ee5c4c097b514604329414b494a3a24e1c48f8a117b4cc58981127544488a515e11ac89412a42a29491248c45539)
(k 8 32 0x334538555150a71161162e94214e8f89924651411d5854f15e274a2a5a5345295225e49c8f9370ca1cca28af30c0c24553504a8d528651cab94b2f29a96f14a15c4e8b9284515533365359112d22a58853c2ed2705b2e4a28509869a8b120420458866942b38514a1a6a30ca99271625f4b29553424f56b0d50a12b225aa796d28a42d35162594aaa66061284439952da24c4c8c527229c528b715a51457a520b094f4d4aa9290a956434850ac61fcb28c345447ccd0935144893d272ae88a8d523e15e474a9464454454618910ae5dcb19532844d51d29a2945894327a55c9191926e2e5710a50c2c08710b986aa5a549372c652c3b945186204b89672ba27499929272a085cc9394b31a684512fa5c45199519a564c087d0c24bcaa8712864dc589391354b4ab89124653452941266a8911))))
(br 156
(k 1 0 0x0)
(br 136
(br 109
(k 7 24 0x26627a5f48d9410f2524a695b2421729f8aea5213a48a3e26c2fc970b921c56498aae23e48523040a629689992d4744ac49499a429b846c2bd154ec438972ce2b2ab93724a4b551099a7e5444ed2158c21422a5393510a4acb90a7314518910b7172ce8c88a759c3985ca3e2a2448bb1152b4454909290fa584438b11421ec519670ca4ac4b89f0e62449695e090933454488d25049a92510a266628732a24d84955146527)
(br 79
(k 8 31 0x4d821c3b8a518a22a619955dca889712213a9685b09122c2745f09497d2de8a8492d2654488c3232b389ea8216f49c8e8c313692a561369184d8e623c4b53709b89d49cbb12712730caf8a5a7e4c4b293d2521ec5d8af2ba26ca19154d4ad84752b186454bf04ea4e1dc8c8730fe244a595b11e61c9ba162564a4af94926a26a9b89717e19c3b97b47c2864dd27216524a095b2462fc9f9872f227e6191f55c17692827a9ba3e23e8592b30c50d5d0ad5042949d23a9084dca197325a22d271624c44289d13747ca7)
(br 144
(k 8 42 0x30ccea2a6543c8891762dc5197d2ea534528644b96ccc389111e9395b25a4f4b68bf23e17e49c95a6e2aa308aa8de6240a65d5331d44dc47d6324e9a89a861ac63b861a3622a08fa6a409691221cc2e94d2c21a49694b30c8d88f93d4cc56c3a9156242fca69332ee1d4a894927a52a7608b49cbe929093b2222cbe9511221dd2b26a4f4ad845a3e2768daba2921029391b29662cbf9632da56c9a95d27a1168fa162ce4dc0ea2b4aa9020d2528915dc3b93d0b91868f852cc362447d5b0a52fc9188fa1646ca709111646cad87311221c9b8a32aa28e49c9b8690aa6184548127a4dc398913343a8f612720430d372a21844491b276a085c8cd49426c2245284d91f2e4aa91620c4784594e1369688a95a296334bf2745784fd2b13d4dd1d)
(k 6 25 0x5c4b917b26c22a49c4989125a274528d24f459d710c42e46b0831fcc59190a613324ee4a3e1362f89393f2fe244a59672e255d7d14b4a4244890894dc26e2665c8890c426c8aa3a2668f8a11dc4ed2312908130c5d))))
(br 144
(k 8 21 0x12e0834ed330a52762b4c309528430d8f11d28aab82048349c2fca908114a49c9a93e2622946189f23c0ad49c4494130a2fc5c89d09d4c56726a4745493d14253827d2f4942562565ca4e1ac3b8a911e4645d9160692b58b0998a74ecc79352be55c4ad1d5fc2dc2e4a926a2445686697609d204528a92fc27c529861222e49285c9525384a8618a912a285356c4095514cd14ac28a085094a3389394515223c538409864649886694a57c510bb172236618ba0a5464d08b91a42e4988bc89d204348955c424e4ec135455f43d86f14d4c48c8750a115a1d4952a22ec4e86194a4f4929aa127282be877116234328950aa2742e8690be95a654528b917e668d54a51f)
(br 140
(k 5 17 0x1524888729655c5b96f2ce564a089f29e4bd350d247455d33)
(br 138
(k 7 27 0x874ec4fc8b17657c3d8ad0a925cb98810fe28c238830bf2144fca113e1729392f12a12b2fc9e9792d622c4b92524e4bc4ec833343982e53f08e5bc568bf0b949c4f92f0de4d45198730c49c5c94f0e6334618be16b18d1dd2b10a4942e98b2e64f48d94b25e1cc6b0548a48b7474618a4a6aa792f27a4944b91e046d1d13549d4930e1a54f25e30ca7)
(k 8 28 0x11f2d22ec6295d2c2334ab95b27e2b45f8772ca9a822c5b94224a5c93b0fe56c9791f4ac2ba5cca94c447469093a5642897a9613527e4c5372821cc950a8931674978950d22149f88327c4cc9d0ab93e5cc3598114e09d255334a42ae4ec54a5657c5f95b11f4dcbd9672e25749785dd1f2ce4d4439372c256c5fa7e26a9889daca1dc5752551453c64429e4d51f514285a10c2584a093d25e5442ba5154f4c527145254348790a94fc948bf1251dd4903ba561864f87310e23c538bf1725244e90216928227e9d9251352ae5d45895d24ea489da3e2841dc9299a26aa896b2a49e89d1024a51b))))))))))
(br 83
(k 1 0 0x0)
(br 102
(br 138
(br 97
(k 8 38 0x1070ee16c3395713615445847b0e21a958838ba1e42992f1662c28da6a4e40bb44d7b24a554a490700a902554a49070f2c69331464ac9ca525089a8c221aa896518a0952565091a1325f82cc612bc4d4599512ca174ad0569023a842ca123e18c6292b0fe2cc5688d05b28c4a4af2ca5449f02d8a10ee948bb0ba2bc569390ea288999572925648f84c95e98901020529226508aba0e5248f95115e435210950952ec338511165941dc7517e11f4d45f97118a26ca311a2cc5091b244146938bf2862bca593312e42cab94525646c5993f2524851d1593025cc9691f2ca524459071212ec2650d202244af8d21765c428c4d4bb4a49f94b0814ac4184097e2bc0a107a4ec670f222c811362b44a8af2cc16622c51902328a788b0fe4ec5191e15e39861d0731e4949893d15e25c9f8b4a8652c958bf4cc1225245197728ea7a3647d11)
(br 153
(k 8 29 0x5ac4fc58d3d57cb485d31651c5854908b4c496a224ec444a593d2764fc95a6a2e22549a9490ba1cd591116b41729a9ad2a441c8f0992164fc64a8a29e51d1b05b1491dc5d8af0d25149293d262604cd9551075c44b95f25a4fc95aa616141d2f0a1161444859431164fcaf86513a2e48d95524a4c42a412e52c9524a564a48af1728895326a95aca04796e2bd3526225c4e91b2be4fcaa885a56468958889724e4b495527a1ccc589595254ca2a3a12e52c11aaa8ad126908bb1494d48d83da5a4fd291452a6484c393123a25c8d84aabe8f8858b6a221744691f2ca5648e92d1322c24b49f87722258d3512646cbf09787b4a44bd35216107175551062a6af8368712bcb282beb896e2ae859431464ac8f91b26441c51d6118426427561216594bf0af1022dca90a11694d4b90aaa52594690b1a5290842c811d50d090a1a2a523)
(br 84
(k 7 35 0x26414b2e45b87715e5148b25a2964c8950f629e8e8938fe296398a2a869a84d53b11eb88a2946839471074bc9184691d47c20e1944e9162aea7a562565996512e23a9f91b1354c420e53c5192723629e46c5798a15e468469729a8b344c22c5c53f28a2bd0112d15115e25cb488b4d49793909fa5a5ac264771422cc57ac264480a1a20e90925)
(br 146
(k 7 23 0x9597727a244409312264ec5ca7e166a98b496513f5450d034a7e444bb10d1514a52f10d2c6ac859a1621a8f85991149c0a325259a2649c8d0a885952b4449896928a49d9930a2349790b52c23e86927256a488590d142444654b935a234aaa4213f44c939491324351b)
(br 167
(br 141
(k 5 15 0x1114fc0b322d1117244c5692f28e2fd2b10242c4b44589954c5ec85a1a1274447d)
(br 142
(k 6 18 0xb99310bda620a41f9690a6184244b333e2e6379721664d5451352b42a859c6f0fe166b991e1323984789f0ad252369692ae1fc59d4516e2eccd8652564a849)
(k 8 27 0x17628416c4f85092a28c812a64ac25e4095f0f6594308790e22443f9532744448697e1a421a318731261c45b85528e5142d8812565c85198a22257826d0d222524838ad26242ca589d23e24e9592310223c43426caf4fc6288696e21a498578b9a1a5183f9572fc990b90af1fc5cc989322fc8d07f12a4fcc916610d2165d9111455943d92712616649caf12213f28c5792a17e2bc9907f14641c3494527a49c5f9391262bc9892d24647ca4aae2ae4fc2ed1325a24c4c91f12a524489071dc2165989b2346f085a6a24e2229a9530ee4e449965336524b311e47ca292d1511294fd0d13d23e5189515728a958b385530e3145b92748c2cd4b09f40457855ca594512a9a8a316e11a57a0e21610b4453f24e1325787317235ca488893e2ae8f88d11e404a29534c48b)))
(k 8 33 0x9f90d10d47c648ad16e0b64343888d0d63245ba0e13e5f84f94617249c910b931428c9504acb90e6514518af2be27d3f29621a8d84a49f49c2564598a2ec1ccad09723c22c8f89fa1a2563f8b728aa184ac8b18447c6f027cb9444d70b715e46c938bb18a4a8938af11e4d48fa4223ea981274d52b2865144a9312963148b0fe46c51849d2b2b45da160ea4444fc9392d27a5248688f28a4ec312721654fc9aa460a142c868b718a23c5d13f54cb311b4044d49e92118a6043495f2464eca48af28647c8d1270fe514a59712568982bc20d351210a658cb785513a26c5784b1765c84e96e16e0b95ccaf4ac8b08e1722546f0af2b486a0e0889661492cca121a54cbb89312e27435c9396e08a2dd1f1320a12cc9d86916e24c4c91f2e413a3490b06949caf8859ae24d4322c4849489525648c9894927624c8f8b72344acb28b32721cca293513a54c4695e44c838ad32424c5c86951d6b0af12a2451d))))))
(br 141
(br 134
(br 133
(k 7 19 0xbb0be95f1bcc39665cc9292126626a978438b614a8f8a093f1722a48e92e136648ab8be17235830d2f27626cc79211665bca895f14f4fcbf9332fc5ac649352da63cbb8a0a7628a808a894a26a2951d07731a88855c7711664c9d9775cc445334dc2145c87d1122745293325e2fc4ec528ce16c2cca90e647cd7)
(br 84
(k 6 23 0xda4cd5524a0f6908af2da6640b34d5414b49c8aa194ba82bc655144e9652a25f4494a4839272204979210af4d4a506a0af0d4a092f2c21cc5184d13a5944988f102474991412e440495)
(k 8 22 0x126222598892945c85d8b30fa224aa8ea15e518590751664e49091f24a5146b9161b408e5c96b04a30c598a1063294928a08aa2be28a95a6614a518b29920aa2948115114a55c4c852acab08618af25418c5c8ea0af294479370ea204a084599214a519121411541c545146494999769a8308b31725f8205731862bcd798b2224742954f0af5dc4ed5115148c2e4ab92f126204918c330e28cad84757c5dca78474ac2e42e8a525c2cc5c85c8da5f89f94f166648bd897b0e25eab93b4d41cc1425d8b925c9694f126264598af0b68982d91307729e54cc39321025182d9860f252957099b0e5d98b0af4ac4acbf05044c8b92721ecbeab65dc9d8bf61c9a92b21c2f6c881fa9e9185089d0ee14a5d91315e2e4970239662e45d8af325470c906d26414a4596644428c9535c9b)))
(br 128
(k 8 24 0x2545f11d1dd2b15a1ac6b88f04b98624c2e8752da48cc3936186a984851d05a554d899530e5e4568731025286f09b04093647d2115a49ca0a5215f2bcc909591653d3f17e2ec314468c92521294fd6d2f6282af8a0a560c28e8888c628a978a2a8e142254490a0a222b43c86f17d2842e8a08752721bc9e88523497830a3a2452705145722ca38a094515a214a38de11a2489154c2b44d95118a06e468590f22448f12725618a69d47095444c313724e4fc318a325654ca505183090a249992be2ec2e8312aa1e45544a94518c6288b14a18a28d9b0c32448116b14730d212cc2b65992f24e2426b9371414448f89707730d0b04d88914224c9f86704522c4b82d95a2aa5188d2ca4742cc9504a2ca24a820de2e89109c916529212a42a412b51d5d28a35c37873192578910ea2ec7d)
(br 133
(k 7 28 0x2844fca896326254c30d5f2fe4cd2113311654cbfa7a28ca592723a584aa9732b627a4d81748b222484af95b0ce28c619661f4b788f95212e485250518c347cbf0c32be52c5d95b09e5543193f0f6594599730fa2652f04ec8728a5984fcb35dc889571ae47d4f08ea22514222baa6a494a8898aba4cd37)
(br 136
(k 8 21 0x10a0aa29455c5d5411794849511615ab981ecaf35c30d3d07d52c4853702aa6e96a6a12a52caf98d2e64dcaea9215a26cbb94724652cb09492e42bcc529e0c526c5751f17230ca59370c51ac22cd704a98a2e44dd351420b42b89d25a124770d718a5253d08b1864884b95a2522549a93d1b45dc619022be90a560c34ac30d355442829d97e06b8955042b96d14a0de3d93629e628a48d22ba5ecc496d2625e4948c4a9293849d4147428ebd8408922e44fca38d70f6379372ae4743c8a512217535022ca14d466c6294a23c4a89b30cb3)
(k 7 24 0x16528e6292d08ea8a578a795a2ec504c319220447c93a5223ac682bea093908f4fc9a98f27665c5696106d30d4706753c9892f24e14549d2d0c924457d1d1414dcb304a986152a094f1ae5448faf617111f30d350ad11f2a4618b31364eca8a822beaa812aa3a824d4c78c32f65b4a295109547c6b8598ee578928af1525284d9514a430d1d03aa6a4dd2d484324a79311522447d)))))
(br 144
(br 97
(br 134
(k 6 20 0x4a9550952222cc8126e544428b48ba2aab8808a94a86174a887110a5056d0955f4215852be0d24484089fa2220c5f95f42c5551d0fe5143a8b6840afa41c0775449cad2388be912494a2894aaa1a41fd3717957ca5)
(k 8 29 0x14328e4dd3f14a899292f655c4fd3312926eb184fca319c26d5116622c1369d93126647ca1a5609728c8d0a18924aca895e143226408711111a4429252624ac4687511247c47d5328a5549b93d49c47c388e605713e8992717925252a3a4bc2cc2953f2820ecaa88b056a8a44c4695b0aa1d4418a52665bc4b93126a2ae20c672562c2a18a293b2fc47d2f12925eaa95f24a1635154120419c459331761dc731295450b00ce40a4e444388bf2a211ca511e26c3685092a10c19c1448101e0eca887523e0865f94614558cad0b6a661a43a92f2be44c8e9372a227c959434b43b83b89b91626e2d97613e254cd8a12561ec3795e838295570a31992944b85092a14a3b9810bf47c56a5212961c8592b26ea58948671165d84a52f2264ac9bae20a12951d15512a968b8aa232a554528468e65785192d1d501))
(br 146
(k 8 28 0x176504a5885126284b78a90a52bc282a2943296284b7a162cc4d8b794151c2748f88912722c5799223e504b926629a9589f840a82868a38a3a765057116323e4cc9f83995e3253504ccc9434bf04353f32444d7929654499a5a2c661c8f9332aa52c4687f15224c9a89727e2bca89472a626696a5e2669b84353f28ec088fa7a282a484e93512715e24ca10fe324204b711630a8f886946244528b79470f652cc58692ec4ac9396624e9b84b97e12b4fd3d1770c896e4587f1466b44f4bb15e2fc3b95112b4349aa660b75bc868bf42d11)
(br 153
(k 8 28 0x1424b450c5b86d0ee56ca394124e544bb0bb4f45f893040b2aa482150722c5784a50708142c5f8a49ae51c93841cb71762fc9d1851ec4f5352828884b93f04290b4f48b2c24a4b914925e5041dc42d0755c498af12f4b55518b11149ca08aaade4a496a5615d08b4a4569472bc858812b6116a495f2824b4958bf54c11c1ec7725a4ac47949142504499521ae4451d17711166c969532be4f42551d2822a53716728e9d845a3e15e1464a88516d26e5d84a84acd710b59c54d072dc508bb11d4dc5051f22c474a9088b0a5c8b69852165f85f9072221025289523a1dc958a1a6e1726b8459520fe14aa189b1525784a5071774ac5d89716d4fc41d8521647cb714c44442ca517e474968abb2a9d94703897210a578bb12a2a4a88c286931)
(br 69
(k 8 27 0xc9114408a913e28a869510bb2162ae9394b2924f5411415c4d6840a9a12a4a44f9ad2e22a41762bc9515227d954042e88f91a2923a8ab93d2525284ac42a4eaa894854a1a9b8525270af1928f89c9664dd8712924e14a2e4b1a3ebc88684ab0a58ca588d2924dcaaa7e21a2165b93d4744ad231272aa2165d94b25a838b49292be4348f852a0e27c434af27a20e9697d28210a295851724fc9ba220b9574a191111e52c96841d432be52d6d30a20e4d8752762245053d0d758c4dd1d27e4c491a6a13a13a8887311e2228f8b90a519547d0d11112b4353726215f32485a8a26e4048693f23e4ac444af25a5145ca5211a514a58af2921d49e93750442ca189ea3e9a85992b554204869450421142b93503f9764dd2911e15438829652aee5b8a5aa62524690b1520af4d44d5870d2514b941d6b)
(k 8 28 0x851571132eca58856542e45791f514a89270a111f2050b0bea8a2883b885aaa3a8a184092924e4b5132b424c4fd134740b744d951552cc8d157026c9d1125450d23ea297e12d44d3509b13a1a45788531a544648bf1672b51104ed130b6554812a44ec27e568969768f88d1534d44fcb91262bc4fc9b23a54449cb30b9444918599ae23e4b54713f5545f88f888a4ea18a68518bb5143b9472a24b45f9232aaab96f0b952451d3d1512269b85444d9552ec5b84e9461464a82295e8684fc46a260aa869492a46f)))))
(br 150
(br 134
(br 84
(k 5 17 0xab8ae27c812aa4bc3d8408730fe194a299113a604a885d2b2404bf15e59492895)
(br 91
(k 7 24 0x204134929652245949550425c518b7851594594b69132760d41d57712e4941993220e3184ab424a51105b1412ae51b12112342a0aa60a32544991108a8084c87f0b6102a989310e404338ee12a28cbb0a2aee19255c44cbb116a095911e1649c955332194204518931164a9290571e404264831594114990950cc4493a12a0972548b1062240c851132124cc9392023485153f111254b301a511254af08b0ba27551)
(k 8 28 0x5785788112b2cc4a4508930f22bc3d92f09a2cc550810aa648284bb15e44a6a19492864a8a126ab8578d20b318c750812524289f0af2742049f92528235c418498ee5ac958970ca1244788513e274348a30c957c49451cbb937165494a12ae2ec4ac9512b22cb30ba1663a8c31fc0fe4e97e0fa30c5f93207710e284b31321cc28e3095e15e4489a842818541274810812244797613f20421cbb404142309792c21fc1853528a194ac8250ea2245d0a30c22825d96520225c5997e0774945f82d04a5549a8b30ba1d42bc992022244a99229e5948384589320e5cc4b95e1ec4f8888832e627c41c9930c2052f17e15e594b32269493615e0af4d4428732b648c618a30c62ae4f91312e4d9432aa0faa285909910a30c2798112e18c2649f1fc55cb30ca0fa4e8890ea2fd51)))
(br 146
(k 5 19 0x9b82053728d2b2266151114b6c453d9f1522a2a2864aa611349d4d15148ca392f15b47c99949)
(br 128
(k 6 28 0x29e16624c508850b7514ab92315e25c4496f13ea08b091651c9789fa3e174839492ca1664ad1d049d1130c9d92f2a247ca99472d62dd370e62222469fa521024a43a84096e3e849c899666482e845a7e314a9)
(k 8 27 0xc32464a4b58949373144a5272ba554595851111461844447d13222c9d9232aa4f56f2ae4bca284a48f1110954dc948ad05092a518519322ca6494b1915bc6288897e2dc57a0e2524dc448c515a0c6618b715e58c4b93f1cc5980622852915e24c9516e0811324a8fe4e42ed510992522d82649f4dc2651d09393e2bd691270fe3149114f0c349c6b9668985ad075142c261a5e9a827c990b326a4744f96f22c9389720e2c2ae89b95a2bca28ab89aa6e57c839272ba544a38af30d2b09ba6a28a27c429cb35e314bba4e4fc9593154c08148d2952441c5e4992a41350c52ca95a7e23c6b82b52b15e2ec6ba4e545110a351cab9312a65140d756d132568e8a927a4bca4a8207325630eb284a93a5045753110751c26cd717e28e52c8f27a888a926e474979452a652533055ca14d42c69a95118a49d132664ad1f))))
(br 128
(k 7 19 0x2220492cc57861030a7e6149c91f0ca4a89f89f51444a822926188e8c553c3e8a08a088e9862cc9da6e23e4087d2a25ac4dca99612d2564cc94f2925455d145324294af0814c49ca560c342c8e94f4f4514ae91314a2244d8d727a41c8f8a129e30c8f09fa825d4a89493124e45282b9425485055d2ce50c9191d26e2249e9072d653cab8a09522bd55)
(br 84
(k 5 16 0x45a3e13b4952b089234d08a511f544b08ad27255c4ec3f9452464e4529572cca4850a0e28257931)
(br 136
(k 8 23 0x23c89830cd5af213727cc51132dc5d5a115e26e5ca6a057d794d56f5744dcb0b1a26ea1862a620722e52512527435c9f8a32d24dc27cad47c4dc5bc9f24a20c2b4d715d2e48387b13650cc1923296a4847a6614a2549a92523a1fc14f22ca58832dcc509528c509370f629a5a4a48a323a504ae92527c22c4ea3e172648c691f1426848e9252ba6184a95a13a57a5611e5744ea8e14a30c27e2e9951570f22ec4da6a5b4a68c6aba30c244a314a0ea4e84e8fe1465689a8c52bc9f246a88ae83f827d732d6654c482cafa2b55d07f71c1f5372de9a8a7ada3144298d266948635612a22c2ae98b362256a18a6a525b45745ccc328662cbe96930a5d4a892b2c2505490478f62265c89f18657495a6a2b25d4c696d3621453715131a92856537474b3)
(k 8 25 0x57a3a458c927224a5089d8a10409992845a50b2ea58c3a89905286741cb787d2ae4ac4087564468525050a3e8985c85325e1fcab9293141424c88d14aa88ad27c1074a4a114a494af4d40a513223c64881284ba9692569a87128a244ce8691354dc3288513a4a8508308a314227c6194b22c4a8bb15a4e4ab8af2ba4a541094a3e5cc578cda4a4ac26a8f9852aa574a89391025cc57925504b0a7e31e05693d4d49593e2dc578bb47cab9432469882ec4597531a544a28a342c3f9572c22ae5eca294327a9493f27248c2d93115e5985e53512254549))))))))
(br 141
(br 137
(br 97
(k 6 14 0x17a1b551214b491908526c4084d84aa6a2f52d09525a2783b89c94a25c2baaf94b12e578a31722841bc4b9361128fa42047a724b4bd49c2945086d2a249ca78551620de4d92224e2c515)
(br 146
(k 7 22 0x4b89f97a36ca594530e244598a0a9e4ec338a923a1b32a4474db1921944d92112e439291211529a86da322421521215046a8a312e5e8b133aaf94f1215745753921a54c57d65119454948ae9390a95953509095258cd795312e4e494a3e15236c909451452f4948a513f5dc58953296a8a8e2de58cbc9192d220a47ca99b64c45a57322a2cc54c6da5a15248828cbd15e25c508b34d527)
(k 8 20 0xa986d88149c548b897a4ec8891d11d4342cca2a6e1b6444910a928a51ca89112be4649388ca5252c8a86d89d1452a49c84994622225d0d0a354449ca29110a925ae197a284444429151aa26c9c8a8a1ac6aba3e828e15c9d8dea991d25e5cc9fb3e192354a893f139434cd8afa3ab492115f22221a4b9312e64ec9691f30e4dc605271870fe6d890a321029a84d97a13a24e5784389b43451d1920215e9093117214236c8125a0ee5e843a7624c8e9520922bc518ad13a1fcad92113639854c8e8da28e28e548c927617cbea8a17a8c8549a123a4444b8750be24c969462a65f5390bd2ca1d46a8c917215250a6a3e8a289d15d5445752d10225a0332749b4345445994607d1922cc8526e5e893a6a46447c1dd051664c46d9192024745184d97a4b4498519422049d9520a94dc2a54729625c968569aa4652118541)))
(br 134
(k 8 26 0xdaa48a7a824e48a92d1374844cc1664e86d2d23548a93928e4ec1c5232425caa2152ad842d3b2fc2ae9d8a92b6634ba92f2d25043691525ac485987718c48499a322ae9a87f012a888d51922e45289317a4bcb99392a611d3b0b4972a3867ca88732a65cd3b25e51c9293931a5a43f8eea797704756c9093625c2ca0fa22c4b9624044bd711b6528499924941624e8812e42a51527223e9a8324829722246d895504295210a930a4943e94f0fe1c42e9010615942ca528715444a90a4b410211c9c94a1c49086b11e494184b32822c44b97aa28d49212721aaa792d0da24242ca126a5845b4a78a525e5449b1624642851530c29e4d90b19f28a504999230de4d44d4ba93355c53d2f2a44dc9fa428e81aaa38b926c909732664949a97727e4bc4399b23e25c22436d5726a474bb89725e2c47709758c1bca09774ec25cb188730caf)
(br 128
(k 8 31 0x2a491a7e2f43c92d0d654c0a62a427e828710ca354648891bc2a415d2d11248c2397a29e4543726c3d8428e61365286b49c2bc6714127a06f2cccb9364385f12d08291d14a1fd3f0a6549771dc2cd2f08525c0ee1648b0b31bc969272ba9b8438a78a7a6e284458de2f44b91512a478414b314a2546a89724429422c9112e2bc2fa3e26e908ae81dcd523a26d2130c4749b92d0939494b42f8d528aa785892225a40826c2e95223c950854542942946b0be8f8c31f41fc59847a3a2944b9b6039a3a4142f8812ba5446a92119228c5289b1bcbf)
(br 144
(k 6 18 0xad87f07f27e6190b444a494715e4bc06a92e22d6330ca386f25a5049ba3e26c4d496afe316a28a92324c454d25)
(br 130
(k 7 24 0x1723595704b8b9504b58b15142a5192c228a2cc911455541728f93949423e9393d58c57c5f0912720a95054512e4645e87f23c999491254742cd5b1860bd49c9a830cbd16649c9a8b90a95048c961272a285749aa4e6d8b29491b68ea6e12349c8c8a0a9251c56d7f1864d847d27246584aa89b27a4644b8a8a6e56c9d09508b4d449caba8a5dcb09632aa5244d8c323a8a85c4a9216152a0961162184348932225448c89b26a2ccbf)
(k 8 31 0x23cd7a4e116ae96528a47c44ae60fa6d838a664bca386d97e474a0861c5ac2144c46f514889875246d96630e3b842d154fc51577085184a09330fa4942525154924665cb28612ba57c9d9772624bc9987d2824955128e1665f91f53c2ae8592525e51c9188a9b64e8a98a2a6a8c8a897a56c26ca392723a96939021d4f61c22a6a88149c9a92f1622fc8c837a3e23a5e9521351512324cca087512e2c4771252843491142c1525297a07d5149502a5694749a96b2ba4953f25a2a26d89f93a4e5370bd11912a26d1122a54cc3))))))
(br 97
(k 8 31 0x5c88383922242c4b8690ea26a9085d10a4f82f97f2e64d43b85b11e53c8394b25a47c8115e28c11f484898190a5a22348da54c9a87d08e59427c752b225241c8985d0fa54c3a90a08393e478b94741750501a50b4a48f95308e2523692a11126a4f922509190fe29629624e23e8390221d210660b63b8a114b11c4286f2b45881624089f26a36889808294935664b2936162239422bc16cd513547c4cc9491f2421649a881254216588fe4650d02e94253caf90124e18c3a9190fe55ca188b20e1024d9510821442c8690f24148e91115e21c428911622b455)
(br 146
(k 7 23 0x2ca3022e65c94f2628895912754c1c490a8a0a32ccd513f4a450c859872ca5a43f8a7a6625c6489d96e5645c4a8a8a868858ac92f16648cbe8db58ca593f0aa2e4989212e2284a907f0909522765988125a6a8b717148c4b8930589aa8687510d324324a10b952c275650b32142e4589b60deac89f8d532a5f4408752ca5649394b2323e8a994316e27c8ca528984848b26648c8f87725e1728884449f06f3553f09f25c91)
(br 153
(k 7 28 0x4d44c5490baa628e89fa86484a911d23e888909472761f4b28c904d9212a43e94b4d494a0e1052a4cb1311052a4414cb12125288894a0e23c9502da9493642ca39394ec2e94315e5a48c9452ca1d4285351aa254548574af2c426cb294948c41c5c97e162b08aa92e4850d0b18a78bf232858b8a0e20a5792d2a462d210a935452ccb2442623e88b2c64a49d94323a4bcb093f22249cdb)
(br 142
(k 7 19 0x41c508b127eb999f2d254c379130b364422d610ad122564288b11423550104583784e480a8a2eae6584a91422e4398950a4276584a925e988b08b14445252905c8a195244458880a7eb9897a6207d4c47303f354948951664f855c6f0a911628a3e8850e22545d0ea1a4888b11424a455)
(br 69
(br 181
(k 7 24 0x29e59c4449a9191aa2021fca29572523554f49c1bd31059a4e828379272be5ccb191142c50c21a9198d0fa4b4478912024c43f94b16749c39a7e14c8cb0e5dc26cb70a120a24e8890d316524cb09114f21a4849e9728f836d2716542c9714b16621ca785c8a123e4446f12e1dcaf15f1b64a486857a8a2e507)
(k 8 23 0x8113541c4a87f09f22213e2a46aa6a13526c5488523232c969632464fca19669384d9314ec1269a9771624445510154c41d0d10d23e42c771072464446716e1522cc6491f2bc26a5c85c8d52ae9d88392212e9f88f8c62dc4154b13526c6590b2522cc3f91909b4b42745785c86928a4a4b09531aaa591912a10207cb114b16625859936172274258692921625999b1524846a8662422cc809192866485896e166404354a9a863128f86b2323786592e15e6da4e12e17d4449a92d23e938af4c55d127127246274588a91224d54f0a947c49c971261663544e92121a25ccb0cb162578918ee41c87))
(br 144
(k 1 0 0x0)
(br 72
(k 6 22 0xd51964642e95728e40432c2c5132921528f91920e20ea78408ba0312c2524968b920457a6a04e8884ec5c9022bd7910b2542c419142274388588ea1026a8971f4648b3)
(br 167
(k 8 27 0x9b17b1510814a42c4a944ca59571f4a483296605b1f449972146b283e8b95142169aa4e1629888990a2165689a8a10f22144989d136144b292941c152ac88126a2849f10d0811f45682d9623a82265895218c988870f21d49f8930a127c368851662b42052917449c9f8d21660fe8585093a6489f93b2961bc5495f23249c5693125e4d4324b32bc22654837a621cc2a4ab91f25e5c8530a89728693b15e41c5449f10d2c4d5091a1a5cc3a90729257ca59272622044f93525425e514ab8a312a9a891aca1024f8af2b21e4428ad1aa32434a022162844e88f28e1ec26c5c93e1925189515e5a511)
(k 7 32 0x20423c189572fa2fca19072c22bc658b913e54444d65135414a90f225c498850452ae0f4b298d1461fcb895128444c8293a1028c8898b14a42a428505254204690369722751111120aa483b9192c2404c694911e24c429112ae254578b92a22022bca90b11fc5193536c27c5884d86224c478691024c4a28850691e4284951442868984e94727e948b911f51417d0c4b11448ca1a1621544289b102274d5))))))))))))))),
(br 139
(br 114
(br 90
(k 5 17 0x304930712c44886315225c4f8832361d4358cb0f62dc908a5)
(br 102
(br 182
(k 3 4 0x8d4c49a941)
(br 142
(k 7 27 0x46c998710a213e368910fe2349327e224ad9530bc956628558d211e3b85ba1a18a9689707332c196989521969292b03996e24c3f8c492e8f82e8c521a1a4af13d2520ec3994b11e46c8692b29446c9889f2f21569e92515e47d35)
(k 8 35 0xab85b26a1b49c89aa625945f4c585d2ca1d44786d26254c2c8b915a1e444ad22c64549f2661261729986929e224b18490931b42184d8b606d0ae498890de52c8d98216e3987709b32c1b49725a1ec1823495e16e3f85b95a18b2664087715e15c4f9562c65c4ac82da6247c9992d4d5290a79292c6a098926a454988890ae54c604558b71cc969921923888a91b0e25dc348ad13a54c5c90d2441732c61a43b89711e3245caf62b407f55ca386f4c4b724a47ca18894a455d7733257cba90327e52cbc860ab227ebe85ed8b1126dc6295f15e4d4cc9752ba2a43988f206a7860a72156a992d2e25a448a9a14b26654cd08b723e9499707f4d43d96527a5d45787118b5e41ec99ab24e4549692be244a5)))
(br 142
(br 72
(k 6 25 0x4cc11c5b29a4849f8cb0e22969a91b1312344d89895e25c2ad15153262548a794b27a12e9aa5614a31e2051923c54c4993e29a968988529528f84091b2c4162b098a26686886a4a27e4f4a687113e5b4b9)
(k 8 27 0x5042a4262528925045caae1ec0ab2145288911a4b434aae4d89884a28239935094854956428891fc2e49304689b294549350a91cc7103594a55c3e96e0a5152ab92d0923c81521255725a144a68892ac5b8793144641fd41172584204490f2094bd04d8afaae9ea4221a46c9594b2a62e4970970a51574e496a32454a598926a5a45b8c516c4acb10b916e12623410aab93632c908752ac4b8b387712e54cad87b2961cc9f15f2c455d1f3042e427c3994b3042f4b711a2c42dc38889326454a59972321e56926a1363f8da1292e25ac44aa65649e93527e5345c56925a2c6b0898926102a5826a8225a6284d93d0c665c359612d252c9587723e23c5b97211f504bd14148423e9c8cb10252c549822c53317d27a4b4a594d2a613447854a822944b8b90e21724986917a11a314b113d4844645f0ab282868c49314a42ad350bd494af))
(br 152
(br 92
(k 6 18 0x12526c13326c4f8ab55c3989724a1b42664996e9496d1152442ae4d8852e24cca6abe2862dc4b8732944545b992136908a9)
(br 146
(k 5 20 0x50453c9346c6292d2ee48426d5f33227c5b9592725349f94728647c578cb)
(k 8 28 0x8512612456d5d27257d5727e5845890313e1ec2c40dc2c6c583f85b20c59cb10c12dc304cb4a409d24c3c9022956105b10a248a955c5853f1194e4294a08b140c9b1152323982aca55a4454948da2ba18d2b29496d36e51c9b33a63c9f93d0cb4e4c9852a065353318b0be5dccb92b2ce56cb197f29e4fcc6864ada4f4a69552e657c5889754c07b2151935a27c588ee08a14aa6935484326484ba93926a8ca3e0930e6a195f18a2cebd9351520be8c84985b0e61eca6956312478ab8fe2a6c98492061629c894a6627a54c949732d25545894a14d232a99354844a45886d584af05952928248caa9535ec305350e65b4648ad18a2a43b92120664d1b0a94b445427d5310a40c399592665d49e8a92ca0752c4ab08f4d49184d4ab464324791354fc1269e89f29a25c3a93f0f62c45494a1192ac4989f2ca17d2d0a5156cc8af8c52da4cc5493546c91)))
(k 8 31 0x20cb113e24c3e8a909484e50d03f4a4c928e4fcb483123614496a820d22e4711524d4584c50ea2dc568389252f41fc4492d32647c1fd250a91dc224548e62dc568751810e624c6491a46cb153c4a49709317a47c81053d3929a0ccb193d0925791926a1d44093f24646c0b126c468ab53c1a5350e66a48f9190fa0cc2487516e949821621574a49588123626c710fe5282e257a9e47ca694326a4fc9191b5b450d330b91562c46287510226cb192526a2344f94d2443d921)))))
(br 129
(br 102
(br 128
(k 8 24 0x2a64c42a613d5549d53460937484c49990da214324ad9372624f4b1ae215e304c0885b3255436ab246c13a5c5752d21143258550404daaa6487f27a5659508a10a4697d29aae8b891b13126e52aca1b9294c0846aca6649b91b2ea54821456a822bcd315d17d604b298a1365a85e53f2664c51514126e18a528a59a62d43024697d29634c4891b16a54891abe2c690852ab23248aa9207f5d4b49572961369994113357c1fcd327e2b6266afa6e13e10a5589d57511)
(br 138
(k 8 26 0x1311572d22bc5a8ab2665c95f2965c4bc88f13103b8813562e4b489126a0fe218bba5a558d3181266578b50810b2478409864c8b3153091274a596925a124368a99a62d4448930e64f99118b305590ab11e9084d45c8793325c4469692aa40824a42224568a98da1dc62cb317126a4bd4f2460ab4d51f10b4943052d324204565530af644b887f09aa621545c8af18a4fcab1816642a4c124232d4909b2922e66449fa6a5e51b03993613ab68712be324698c53164cc5a8af1264d48d84e89f2cc2bc3c89899216426c9f2361263b8d32e42bcc304f93a23c4ccaf16653c60493186558618af0d65ecad8b515a4fc3189b1fd11)
(br 136
(k 8 28 0x812925749293f1a650c9a85929e0618b2266a988d314438910e618a49862b1218a9a8a9a865586295e13a568b509d2ae4f8968cbaa64d4c18d35ac54c2fe999734f48392518b50c9a83f9861e4699832d627d7b04f581314b689eaea55c9a9792d2484aeafa0c527d5b0450ae4844892d28224c4f8d30fe5945a8af26c1fc2ad3709d0b2489352ba5a4908b50f22bcb30af15627ccb0c514155cbd8ad2be5249a8b515e4851b09985793a32c4396954c9087f18c13aad84087f4cc398d32fabb83a8ae8af4ccb9)
(k 8 22 0x9942c5e5594dc449850da5c447d350858a55a59909331a4b4a59b12f62ac578558fe2d4c515925a6848fa7a296a484c49126a5c51b10b262648c090b17b46d4109918d08593226e62955574a515e26eba8a1a7e4b4a58d0a8225a6053d09146c2acc92742449a8b50da4fcb900ee4694327461aaa3049698513147c5052512558c4c57d16a04dd1f1d4934d42a6b189a14a5349a91216315e8f92d296614ab9492a6604505552eebc84d9371533024e92d4f48d84e91b2f64cc8f93d06d11a928cb1122d46089a9a61265f49aa9a2624949e9331122369a88516a52898864a361b8534ab5dc2747f42d21))))
(br 107
(br 105
(k 7 20 0x11b1221fc2d85d0de2b24d8810aca2a5485aa221625688d95e15a9a8b5880a965a44951b26410216c5727c1fca514114a2c42c50124c48424d152e48f82c459cb50f22953715d494419631525844951b14b2369089e83ea42304294b51222ba9b84f95926e1b8ac8eea98b90b94550b)
(br 96
(k 6 20 0x2468aab22d4a98932c46251b0b09372ca2d97b2aa4e4af84f286b897d1330ea4b54d09d4844dca99332c246c96a8211516d3f09d0b542c4f8792aa2a44311b2bc5c82d91f2662d4578db2364dc808a913656535)
(br 90
(k 8 25 0xb11862b448a3e27cbe84b09142c294b30af1cc47ca910b26c23d3303324a42cbeaa614a9082944c9662426d94116254c354731194b43549b1594cc9d030891266485192b20fe9b92d27e17caa89d22447c909411229a89b93d1061cc5799531648c9c96d25a4fc9aa3626a1e48d9331524fc5795d2721ccb90b1242b084cc631372f51109d12213d2d2589361c44f8c323642cac83aa6a1aa5c847a222b254a2a31e09b155232d60cc578c32fa13a4f89913f13a2bd590994d426c858af0fe4883f88364c4d4a90a9132b383588f13746c5489a8ca274a513517d01)
(k 8 25 0x2c408d46d011664c49d132236528bdaca50c485352a614f275250db4644848d9354b42651f0494db2421548c93a26c9a8b125a4cc2f92623e4cc2488312246c36877162264b905049b95926ab49190aa8584093a26ec987315e4fc36d3909b849534b293540440567083092448495632364e4b11674cc2ce3289923646492858a1619892a5a549110c912536c36d6d2626a4c992310e56415e588c90cc6189f1264440cc8126a17c2c48889126a484928d51862044389f0d65c97b05b4a92f6588c922235461a36124324a588f0fa4f49a86308d46c4d4b90ba5648885b0d621c408c313ebe84ea168a875))))
(br 152
(br 105
(k 8 23 0x11b09125a4fc919432fa889391525a46082a6588c126c4c84d9110b12bd1b11b4d51508113a8c84d49b1b69082c51513d484b90b294926a2048c94d1222a57d2428f89e9531625848d91125a53c275255ac2a62429e9652d2528a92c23045891526a65827d1f2424448da6e22a304918db1624fcb5888a362ba5344c92247c454a9ace2ba9b8c326a48465a0213d2448d921040a425942485912227cba9612b246c5886d1524046093a2e4265152820b953cc31154fd0b)
(br 155
(k 5 11 0x6291912542c0dd5d05498a9689a858aba808b92222669083f92d2424e8c3)
(br 96
(k 7 22 0x54c9a8c51534643a89e8c52ae2c4c6971306324ac9332ca4fc329555844849d0aa8ea5c86295546c4284986243714e162c084993e1e4429222a6ab83ca4218a578b90911d42e62e49156417c632aa2aa24858aca4cd15046cc51362a4b14b460541)
(k 8 29 0x2928587f28250c968c50e64649f95726625a564ab96d2c25544693329a9c89c94d4042b22195327e0c492236cb14b4c797d0554d454c9aa362a6469550f28a858885a4a5049d0404b8949294b387d23e4942ba9a18453891266214b091525a46c9aa4224a4d4b29152e40baa42494a79d72344c9bd1bd4444558710a554a092d274589690a91224f41b5432e4444478991152c4c494d2825d4aa8bd0911729092d1525ec9b1652ba4848f94110a2947f0548199625a4aa921454bd84958429c2e5214d447d190b2ace2d28a84eaea2943f9a94cc47c8aa0219254cc51152d20851523f8c0a2aa79670912c42aa62a66202248b1ac222a498488a7aaa504a69613124e88f9154b44d4b9a4232e1642a462afa2f54311122a0feb98b12824b4a79012d29f88a8cb2d229a9094f2862455307710a484b92ac4442a662899454b48bd1694d45744928226a54854a5a2b6454c49354944bd2146caf))))
(br 96
(k 4 12 0x9c91507d2e45a5592a64cca692d2322749b921)
(br 84
(k 5 28 0x12528262ca996d1968f9652b22044c8b124656ca593726a4b4628578b145447d190b62d48595753c99921)
(br 97
(k 8 32 0x18b27a46c11b604a68491734044b1fcad89710e236398b114e4645e9591350ec8f8909112024d4438b11322428a8912ac59d331351aa658969152322644b95911e5985647125a4949086aada1f43484d4711744f51f0992f423cb115954c5649f84cac68588f8b34644d51b03aa6a4883547f09e1649995d29a1cc9291923e5c45889129420246c3597a45511137132628859725a84549089625c4293304d4554dcaf9192ee214be86aada53c3e87905892e2fa3f94a12e909150495848883c8ae2ee23c8716354c628ad0d51621e42d93615b2243c8b11cc14a3a9721965796a29c6312113f0f2859112024f88108122a24216153d154d4588a52221354555910b242444468772b227c4b8a74dc1ad390a7a7a4dd2d13727e45497885ac255cdd9533362d8259151cc5f440a3624227c5393f47cd3)
(br 144
(k 1 0 0x0)
(br 82
(k 6 25 0x15b047d194e49789cae656c9193727e1392bc2cc912322f5250b15d44e51b0ea15e2489b0d50c62e4d30914d446d1115aa785b2ae4cc85881)
(k 8 31 0x910698da2451510a42cab84896a554495350b15845e82c4a71490109629288ab065e45a55b10a5ec4553511527223c1a53529a80829a9ca5e494ad93a1594e4928920b14e5190199252c4a689b1924d4d4a5a578928b11aa2e42184f0b24043b8cb034c772bc3789309e56c4789b274398598fe2968c8ab10136c5a89f24424a09136c658852b23248ca722f4a496326a0d5494629632ea5249a9011b44952d32a0c91b5531392e45695e25aad880ad2196274b98ad1261fcbd95b0c68a86d8808913543a88f13e2f45696a8f85b2ae42d4f14b0af9692f22c4b689b29a46d392324d42e53d216a792d0b655c9995d504574810b913a46c598810e627c4391929a234839492862a611550cb91022c455a4a48c16a8aa6a246ab85b1191b650c9a8c52ae46c9184da662044f92234c494574b9266505771230b5a36a7ada22a4b9692024dd11)))))))))
(br 105
(br 138
(br 134
(k 7 24 0x9590b2f646cb289f53c5481dc42c931522bc4e45b2361ec2349b2c41049f0b12d4428498c21545c9ae11f2c44d8b510a27c309861e409335d290f22142a8b92042a5350b716a16c2a89b14e25c4f9820c32044f99a5a42e4d5)
(br 128
(k 7 24 0x11b2649c97d10e224c319621430cc51b62d45484751b29624c3f88e9b630cc395e1628889f1a91962bc6191126c2bca484c9b648c5b88f9024e4b291114c36cc10b10af3544ad4f2724e854cb713e24ccd08129627eb6a6a040986588cd15e264608b52724d559049ac2274d7)
(k 8 32 0x1290fa4996207f524b9840a222c4ac8550e656858a3a3144ccc12fa15a444970ad1124b439aa63541114ac8130a35c8d8d51624e83f84ea222484991129c162b48a727c26429d1113a3546b90a11113a35c429392461ae3ca665cc3992f1825c824c6693d2222169a9020fa4f8d513a908588439ae27c539362d40ee588ad09a16c908850e22046288914935c484cd16a2524e9530772e46d12b2a68f82d4399212e4db06b9295244a52d2fa10a5c4d50a712635461a3e11d2e46da420932b45b2a6594668584d719a1025c8794445a8444812750710b2c24c4439252fa174b291b19a26c4e89925a548234cd05b2646086d10a2a4538b50e626ccb0ac9b60999964fca1a622e49d0b3a628d8aca6a266948b6a424bc618d72c653c8e8b50da354af)))
(br 144
(k 8 33 0x912b4d513123a46889157047ca486d14e2e4912b4d508a1549188920429c7d10e1223a8859821224f88593a23a6589b07514742c4891f05532c5c8451366692d1390f630caf09f08110b3349c8732f64dc5c92646c4889b25a2bcd70b90b92043a8af2724a44388913635c4f8c119a2746508d28e2748fa220814d45250b1724b45795209f42c3aa4a13a5b4b503d99a032ca995527a4ea6285947574b19292ee1343a89b09d29c9182524eaba216669371aa5dc4d93e13aab88907124c12685a9622247cc310b2e42051d2721cc32ca915e5284746923e1029a8751262d447c9d0812e46a91115e8381226a9554044389895e2dc3a92d23e224928a916a504528b9252444db)
(br 79
(k 4 12 0x6597b0da9493d16229c8f84d9ae4c46a91d)
(br 141
(k 7 30 0x149048ca517251c9d30a1d4448a715d5946293518635d1129e19a8691d0da10b4746689b15a4d4b295730414a4e91d15aba823a85982b488895e21a4c44e9522226d8b6a720b127213a1ccdb0f625c448ad13224ca08a790a2a4af222122b289b1112042a50d085474474488b13042a4d70b49823a8b299a30d010a91b65a8d49bf19a3046294716a354368a929e47494a5a0a52a48695d2f251c9e9291263349c8af25a36d25)
(k 8 26 0x9d16e868970c12aa669074a49589106ba1a3345686b2ae4fc9b92913230d1f0c329c434cb0c11023344c9362528e8b29592c24dc4389b1114a4db107314136a38cd4c42149b89499a4bc8c94b2a6614a486d24a35c5a94f1aa9e886952098aba0d65293a1964dc17c4992918a8883f94a4d4cd0ad4742dcc10cd14a3047b06299a404c314958c404af05699a126608da14a1d4274cd26c4045b95523a6d83b8cd28230ca48d70ea664c29352e426e4a4cd11229c588a50da304474668a526e658c342c4dc668d723e5253916a26a3145a8db2ca1ec3e89b1962145c91915e4b452952056a225248099a2c4a0935272464b08409ae5948f8931292e457a0e0a52049c9aa0cd2ea2c44695d5b4328c12ee30c3c8a494a0ee5c85290a2d416a588da09b3345b86d25c2c53914e16a334af0af16b2dca91aa36c2e44885799a2945484896230d1d43533)))))
(br 102
(br 141
(k 8 33 0x20445413328256c9b9491cc24c910922642c8b32344390d5b43aa2257c618d709358c1532049a8504a9902264528558eab685c89e4346ba2258c9b11207716ca394b26e4fccf93342c0a08e649a222ae598bda16224afa9e0b22741d49694126694889059244ae95526a4e44451524a58c3c8c131442c529252c6224a3a421265a84c4949265eca39332e635c24d4f132224b18b52bc4f43b8711922346293515e2cc6d0912662248a9292724846287325a55c57a3a2165484b814ca52bc4e89307509b3144e8b28490b64e4af0c5294218afa4259830cb3504242598a53242ccb2a162424e4ba95d31230c3a9150aa604389651224448e8c91cc4a4b50812b4504489212aa58c2952931e604b98590771a4608712be2bc574c5192474b290b2ac18a2ad1d2a501)
(br 138
(k 8 30 0xee2221861562b47f25e408711121e460a661594449904bd331fd0701fd0d205631692529884991126ccc825a88902a9854c8121a624629654041dd7d026956598b50772663685c47f2a44f84f921186404bb95b2ca54c4b49911a2b652d2926226c6582348113e5dc3d8c30ee1864c8912662b45aa224b81dd1153c2024b865a668e8628a913230c5f46309d54cad9431361328388916a202598930da2028695e10212e888c127e2d48386d1522bcb908689e8b55dc9985f25ca784f2626044a4cb2a62ad0b)
(br 98
(k 5 18 0x41c9b87b31616c1dd331824bc9c9412924c4a996324a4744f8a9)
(k 8 30 0x23a55d63404a5126047ca54cd0126258ca086544da022cd572742fa80b0a2d44054b0773049289f0595331fc21a9b8d726253cab98b0c654d110c32aa39886a52054d752ca4a5112749b0c12245a89893e4752d05549993119247c0cb555331dc9d27e14ad28b6a962fac2a022aa608809632cc9291a09d02aa4693a2443a94b294649110b6b698925a136af91d1861ed212ca2d44488f91109f4b45a90d2dd071070892223048e92108941d2d1074f4598b94d41fc958b311256c6587b20215f2221ec929351dc8d2a62e48389b1265784449fada27c49963182524614b18c318235c5a92547ca387b1122cc6593123a2bd43057a5254c5a925172368a68b194a5dcbe82951f25a1ed070a26244d53f0ca53c989712825644fc9aa3a5d44c89096a494b295209fada808af2be4c4b88c92824749293512926a9694309aa4254a72155274ca8650ea3245a9771264749a8b92962acb1825ae64950b))))
(br 84
(k 7 32 0x1561212acb4a0e194c111d1248c85788910a1e42a8972ae51c9f9533025b4a094b2728089f16e2a66b84693a27ea788f26e0aa899a3a8087d304b69750b15749c86daae2049093546c4752d24a13530457a1a24429a399722645e8a5)
(br 133
(k 7 26 0x10a10a122a59331ae5ec448b526e274a784982ac8547424d3513a15d4541268a96921c24cc92662629a8988d24dc909021263e8599ae26262824d492c45aa3643411b24c288611fc21c752ce1245b8d716ab28998b72e4c10c127c4344099647c3b8bd)
(br 96
(k 8 37 0x13528e1742a95326e4a43a88510e08d95e9893f2c24a49b9b60db244c521a3250108aa624e42a9370ea52c6287721a4986316a29c1354c5011b411d46c18ab29b62d50114e22a3148f8f632c3986353c4e42ac434af4046297b4cc4e88e97d0c6275592864645b84c51516e564b39530b653c1268ea364d8998fa0296af91b29e8a95e624a6941252474429192f62dd0d23e4fc1dc5b2d222a5a84da421b4569ae21a24246cdb25c2ca50499abe4a49a91916e9684a44b8b136c2c97715e8388682b5151fc4549723653c628a71564c48105713a55c868b28c09312d24e51d0ea204908c913a5049493d28e35d1b07f162624a686d0b655c4e9352825a48c8b510a4a45ba9e162969592cc22a2dd0729a08aa3a58c8d9265745a86d0c21d53529e4c4b910d1012449f)
(k 7 20 0x2fe2cc09b30cbe8da35c3e8512361ae30cd50f20da104808930fa308449951961445387d1261e5351221221d4db1332dd0d0499325dc61a2214e24c9087927e46c6194f0ea5c84d48091f58c8385d1264848887d12236c388b725c30c9f))))))))
(br 131
(br 97
(br 142
(k 5 15 0x4fc908b1a0266869a2229c8683f1212149c81029693b0da47c4299a29d5718a2c4578bd)
(br 117
(k 7 21 0xaea164f4a295512e948a4945053a521d43194a9093909f4544d42051143422244a5655c09f31e59c388270d60ec9fa428586316a5e853a5a1350912949492b4850110d16e34c4892f2522948a90b2c457815e908b91324ac888bd4d5030a513e1332948125250c8a8ad25e48457a3212223cc5)
(br 129
(br 102
(k 7 25 0xea23535292584be9712ca564648991364ec54c27c81444558449212a21464c91f25658ca297d2c21f426c912ca1e44384c8632422b49f1a61464692f12b4444d4b50c52bc564ab454454ac84099247c4b52115e276b19451a61b501)
(k 8 29 0x2664798a29c588892ce08f54cb782b26e1923587d04d2e45e8a51153144549b9192141b5390a70c54554513f11e8f88a8649368694622a9781d4809464f49993729a5044051f0e2146888a510a14662a560869461c4889921f45c8ad2323149b92f14a2344797b16225808e4f93f21a4cc8a97b19229c959460c53246d10e0ea38835c6d13e468468962024d9221014d44891f0e24642f5110753145296a06b1022944888714527d5b15e14a2d49b11a9084d853a32b188c8a721a1ac8f9215ac23421c29c3a88928c9b2c64b848489097a2a588a292f29c204c515b58c28a95a0215a1ac630aca568891905390d12e40a6e256b59a61191612029a8852a24445652d4549b899a4222a978908e2202488a28a51aa2e51f2c65ac4444cd1916a1b4b591f1aa58c408a53141b4d316c1842f44f90a244ab))
(k 7 23 0x9710b1225eca499a4ac3d89b0a50d21143090b4a4558c98cd0552950108d29c335150a335c1a4b90cd4444282e42e51f1ae4ac29d451120f6529a626a648990a34ec2644a5152765a9652220893344c9472a2444a092128a2ac454b54b4324af09122a58a1a09714a2644890223e5890b15eac8528912823548a8c910e25c5c8ab22221453aae0b1455390a313f25a18c4285b3342d53918a2b28884444689b4555707e22a8086914e4f8bd))))
(br 90
(br 117
(k 7 25 0x4344a423ea88994d4a592f25626c4d50310a4f8b112912ca388f91926a534a911f1454a458d192725288f84d2528a89f8692dc42cbd15e0aea1667cca95747caf92b10b62c448a709aaa28a8a8a1a274454b728e5dca185512b52c8c90315e4cd11)
(br 114
(k 6 23 0x122909411624793f2062eca193b13b4344346909215c4e8a2a6614a9185d26e2962a49095d29248cb293727a4d52b0af4b43a8b9)
(br 102
(k 6 17 0xaf0f621d1510a4e4348970ba40440c9694b10b4542064553b26e47c9094b12e8888f8d20d26288193218a518b727c40d3310d11f42ca9)
(br 107
(k 8 31 0x5c82149f29223c869191bf21ca389b0f6144378b709f28c58a2a534a08a51322a4504244b134c2c5390db2ee52c588d24445e825d5f2c60b1a468c97d2c24e4478d60e6a99210a956ca594311912c1aa514a98d68089194616347c5b08f34c404969192ba434b39362029f869a5617223e80a6a0ea8a91140c45447d032025782728a93522214a8089aa468187b15e51c8f8674ec4550b04da462d2389532ca16ca694326a4848893b22a4a41b4b712928c2a4958a534c4a49d21630533)
(br 96
(k 5 20 0x4da064b4ae90b0b619ca5a764cc5c9352824843a8a30fe1645b8d3)
(br 84
(k 6 19 0x10314a4e4ba9511729a95d29a9d92d28214a86921085a3e4d45d87b10e29c629890ba4048a94125a2644d9a621429cbd)
(k 8 35 0x1352bca985d18a57cb291926e2eca896b2722449685d89a9aa27e13526ca987110e654a192d1b4245192c21544e86f13d5ac9b8b940c5ad41115202314a88b29d94d0579625e82bd0347ca38b711917a554a48a310e3149a8433566643f89925a9184da1620606132a524a29351468a91f4ec4cd410af1a42c8ca9222765c94d09b2f44ec5516e2e685a1a162244515012940e60f2b893715a5742450d14e5242a88729a584918c54ec2d86728e47ca888a97628a528bd28225cdb09a94a2f4294bb29a504a89472162dd210bc9512a62b4a688911e28c4e8ad8d226ca39672169090d16e2142e9651322c48a88195e1c4969412024ccd30168db16e4d42c92b28a28d3b0b927c69961282404348a50499a61a44292d15e90a520bb454ba88aaba5a42a9512964ac3388a9462f4a989d26e4349984f94a2bd11)))))))
(br 153
(br 114
(k 5 17 0x545190ea2c4429572924f49a92d17a2344654127633475921)
(br 94
(k 6 24 0x30e7596d2ca47c469432ea26a968318ea2ceac9772c63149d89d952224bd92323235c5785892d102156338c50c248c4b57513b4bc9f87914a2e49588ca3e4042151105f48425c9a9d61593ac4b46b90a3aa061113acb7)
(br 84
(k 8 20 0x14b2aa5788111547c2652d1721012dd4d086a2a5d8434d750425a5ba322325281632bca55345c8a72162ecbb94148426a268645352fe224ab9492a6534ac8b67584bccd1ae4ec4d55314a4ac2948a8ab1355151918f67c48d77011a46a6847d4529a6544d8bb1724ecba8a7202555411150a5434759411152a6ac85d95e2acb10564812c41c86f20243491941123202114a5159554968cd13b4d43f0979411d6a693517629c8aa4228256a060d71d64ad4125a404398bb18234c4649115e5c49c9211722948a90a05796214c8a8452d229cd315664c5b8991724ed05)
(br 129
(br 54
(k 7 25 0xd511913a21a5151504496918a9dada2a635559151264515012bc119454af2a254c979621265686a92e162158bb8d61924044e8b12a652cac8a335c9b86b8b615e8f8455351365c8435414ac132518588991ae4da462c22c435c2ed353249b9821154d4cd0af4842c4eb)
(br 49
(k 8 30 0x629490af46415e4ea1a085324a315a1624688aa7213a918991514d426d01139294454b94ec4b91f25626a13a294bb25648c4550d0de22440824caf0612049a9362b424c9902294a518528b12e54515315114a5750d26e5a44b92b22a8884984d9625a4aa94112e4fc5652d1154bc809230ea4ac9b9822ba08d18257871132534ac936514a98b910215e568a503b23c3a8890ae1264b48a9462561587f27e47c3046b0b61364b9ae1464ac28cc1484594a691111a2bc15c9d07f564a292f28623c52ca50992b4274b918a2ee2144494525e5d99a31e444222bb94a23e1f94d177504444572a61bc9788ca42304eb)
(k 7 26 0x1532aa1f44b89d0ab11448a2a2ec348b11712e42345895952c2e4d526e534a08a5060ab25a52f1154ac2ea60a4614126c648990379822948a9ae4dc6a8ab12e8c8464a193a294d59710d55d49f94d0cd4054504dab22640c266a6a4044b8a3282534335114b44d4a183f12e2b4378a5187182444b899a9088c9591194449a86f23e2429789928215ceb)))
(k 8 21 0x14b5b42aceb444b1865246504a6875929214ba875a6a11155c35d0b14634cb88759572ec3ad3507b47c334892942ec6b97214a2dca709590b0c4238891362ac4287324c654bb98112e504518a7256534ba8932c6968d50c90b91928a8a70c93343054513a214584992821322c4eb0d30d724c8d13b35424d0507d1192aa8a89aa762ac2e4bb093156324588c21a63786911f0d2274cd10a19a24d210558a326c69a5a14514c3346f294161252184cd5b49a92d2822244689316235d1109328a538990a529a4ac9a84d98229a5889d22a7590286959)))))
(br 160
(br 117
(k 7 23 0x711320fe5e945036a8a5955115b26c26c9f2aa4dc6992f0bb4d447c9a8b113e53821a9f9350fe34c4b94517a3045894915a29c97a3e4f50b1350c21024e9551628088096e14547c9a95210b2f44f834c7516e4e8890a720656856aaa3429a85e89d2a52111f31448529)
(br 76
(k 5 15 0x2a4429191451b615e8686d0b62ad1f2aa4f4c08b9155445032520c52051d)
(br 114
(k 7 31 0x13b2561fcb49572c657c9683e9452721fc4787b12e56c559491454b44ed7d1262f25384fd3b1261ecaf92d27255ca6a3e2bc4ecb114d4ad1d13b256a589591d564a385c8bb0f6574399392069b9512864f41cc4d8af4d458c9b85ca8a14ca58b148c15e5e91f07d1d45c94725650c4e9511929082052118447c869612a64f4ae9512be52cb19372423243089d28651d19)
(k 8 23 0x4451d1461b65388915a27425c538ad0b71b6524b917627e55825242c9e8ad20442a3a554a311f2a416e408ab35c2dc968bb1b64e8c91aa445210d75642e49f0b11525789093517242ca5905202464888971364349c86d176308bd27615b26a8f8db2d652c28c354578fa0698af4843493f2ca274bb2e423cbd514654408af56448458ac60a936c478a32b6564558bb2c64dc2c5234644341f4bb26c176a294e1823542c496a1a4dcb492f2569d8464612b24b48fa7a27a434578d31465146f0a288f9526b8af4042024849d44503))))
(br 83
(br 117
(k 7 19 0x42c3d89eaa6bd97a564b28890bd26a5750d06295d2f5391534dc4351915517a588528b12725444c90123e2f48696540c40c9e881a5a8884b50d4540e442d3527c0f627ca997f294b292d26e164369392a23045889915e55d290b123e2f4a9)
(br 142
(k 7 22 0x10a8a9352ca1ec438ab0c652c4ed2d14a5bc349765aca98c389695336c296408db4844f5230815acb29a61a661ca3129434434af17a0814ec524a2a5a4544ed5715b0b75151f0b11365c84f9762ae514a98b72d2a5896a422ace5)
(k 8 27 0x162a288a88a95d30e14a26c8109e9b65544c8632a24546290140c4848693a2154510326a4846d10d14a858588db2ae12c8288526e42c252a297251c86ad6136579a627c097a06529512ca4042b9052161b43d80d9aaa29292962b61aaa287515617281a2a21a4649091527c1a481a720912e49ab0e444bb12111a40ca91034b415624c8689f0ba1a496a8a6085297a27217a908b712626cb194d21a3248a94b1561d4468b125a4dce50bb2220934549188d28a264428b12224dc97a0624647c9d1b62f430448cb11761349c88d20a1ecae8bd23e548544caa1a4a46d8d510d5152d0819364389aa9613a26a4b48697f25e648c50b924c158bb06d2c46095723e2a45e9291aa5785cad60921764894a23e15e588a517a5349b9353953b)))
(br 76
(br 109
(k 4 11 0x2a48a86994a35c40d5d2961fc4549d0d74b4b5897)
(k 8 28 0x34d3d48ca39492a64d49585488d28658c5ad192561ec36a3e42c1ae96a0211918abc94928e42c9591f2029d9050810813351110d086a068f9052164bd3f08f8a95142752d2164446690521aca8a892d23e4bca28cd20a42d871554a45c8b08bca028e888881a3e40485929152ae8628888910a324647cb5945252628510da42ccd27c40c4d48196121624c9791e55c5192d057a0617cab91f0961844991127a28c429562746a80ea9aa065c90d11d152d588d031a765644291f2324b4869570fe24454aba4a434c579570fe24454a561713348187b21651c9d8584cd4bc8c92909699a868a293b23a684b890125243535256408274b92d255c3f89115227c5908695e36a2a25a2a48097a25a4a45294515d27e9a89faa623e3f8aea8652c9b94715e27e5e85ea5e17a9584651f2a425a8fa0617a4bc94a0215e4aca992f0ea2242e96510a4a488935454eb))
(k 7 27 0x4f8a305b8a33045589f4540d52e5150a22ac4290d20a464348c12ec20a8a9522229693919228a25a9a8d32ca668698fe1525286491511a294af115314584908811361aca993b1152743f86929a22a6b9391214344689592144424cc126e4b46485d896a226686a98a1ae8ca0618a5e89c852a327289b93923e2a2888690c2154185351033145452d0814a45445493a102315150a9434eb)))))))
(br 107
(br 129
(br 143
(br 146
(br 117
(k 4 9 0x2bc28ca9292a09631722d43a8a5)
(br 109
(k 7 21 0x1531215044688d8fe5484e8f213a414a509f2141fd5f0a916c3189304993a1e4528b4a9a2645a95d21a2142748d26246c534a92a6578162bb93a4e4289210d22e4648610de26477027cb108616c3f8bd0ba5484e90a2664687712635898a6a13e3a915)
(br 187
(k 7 19 0xa926e19c14a3589910227c5e8b109d1461745e9ad2a4282a88cd1cc25c3996333e12c3f92622a6183f90b2d55b27e282594d99a529a56cae93327227248ca093f3463545055b292a898529e2d56b0a887f282b58a316a19ca793f2be66d97083152a1866898952bd8af)
(k 8 26 0x2941b47f46c2b6274b78812f216c9b96329e8d87313e548631511aa4982a2518be952204b78d556cd989aa362a2d5882a7e65cc1849ac6152a29531ac2e54322a15e2de16c3593f2664189997a24621c6d11b1fc1dc9f0a918ca19151265889a97b2a646cb513513528c468ea2b6544c31712361523588d0ea1b4b18a8a0a48c9a83592e26a5791511b1fc4d4770b2952259a615234cae9352a62343fabe1620a906d274afb021e416ca534c16265cd35a434c6310e28a3f8a8a8614a26224c9f0fe20427ca933458caf8d3484204b59352862e4ae83f99a3083f82a8790b1604832d44d4e288d2864c47503f8b10765a8bd10223421c910ee6185a9590de5449884887f2c615c9b8a52a42d4b90b52144c49d07e2043b8b590e1222a4b193e12e4683b9261065741f98311a5acb187726e24ccd1ad0b))))
(br 102
(k 7 34 0x3ac991060fca991b0de2445c88715a24c18c9f09942c53c6d031a1a998a910221aa4832e9a89d504a9a420a19355144557428c5494f15428aa897d2ba595750c91941028692119242828d0d10b2644b47f2ae50c548af266ac88596529248c9096a2b2151434a7a6a48c6494310d4cc5794a14aa685a94d4f450531133282808a69332342462d55b1354ad15)
(br 58
(k 8 28 0x5a93527c712160e228cc10c112c1844f9264342d46d16b1cc2d51b0a52f416a4f8711022383087d1861bc5a8bd2162a8648c122a468528811fc0712e4969212fa9590d0ce46c1ac7d13e21c24d7b11b1fc378430a616c2388d09642c418ee0ad28c9f87d192264a887910a21a8a8bd14a2e428c7115f5ec1ac770930ec5884c8b527c1ac830fe234a1837a163189188593e0fa4983c8de2d44341694a26e4b89b8b92644b45049d12ca985a8931ac20c9a8b916a8d9a61262d48a87f115274309331326d89a88914a2c4eb)
(br 168
(k 8 30 0x5683246309104848918c2448d272ad8568921aa5287321a28a4e8528fa1aa15caf8ee0635ad411aca306d2c41ac28c7730426a5055b10e264b91410ad93a13a3e8b10a61bc6b27c18d9b17a163264434bd14a4c4908b123253c8a952282bd8af0548d3504a2854a6a1e44349132a27e578c11416049e8ae8319868a886a9a29a988a6a42958988a92f2152106378d3504505352c626a61a360e08892bcca8ad07911a4e96924ca99372362a4514828d50af27456c908370fe55c9b8b124c1f8e62664d45689927e48ca98a924415c468d60432bc5686f12626477135152234868b12e44e45489d2942949f0a920a2d85494f13e2942749921c23625aa0952419b613724c6092b1aa1329886310d294244c320214a908bd06f29a548c91411829a89a90527a1fd6b42c504968a0a02274eb)
(br 36
(k 8 21 0x2822665288509d564214bd08d184a78731aa0e682857c4f93a518528d52424148912b1d6a182249f34c514aea160855043693926254cac8bd10e25c5c84894a27c859861aa2be34c6490b27ec29752464b4a6a0223242c5e96a15d5f5150a6a1a28aa09692722664350111a1846a93d22a414969432c42b6a699b29e5ec9586488c986a0953236162608af0a52d42ae95a4636c2145889f16a0fe5e9520a32aea095f1a64549987d2342d4eb1410b530c4393142d93)
(k 8 30 0x15f1fc2ae8c9450a08fe2955f26258c2b93f26e2e4218d62048d8afaa622aad8770b521c2585b20a6249589594d28246c1585b0ee48cd312b0c620cb595f1b62d49f15e1324b44690132e54c4f95f28c7582942948134c649412d61dd0b09914629e2643088d27e28c9d21a2828084ead603f8d6ad92b15e46cb512115e6d858a2a05754f2746d96946428226430a32524cb9732b69893513513a8096b0578de9c8ac93f2722f43f94d2a42444ca1a1a62a5210a9454414b106a8fe36c4f87310d2c4a193d13a454b5074464274d30c620a3888d0af4542d53509128c7d0a926a294eb05293a4843545e96a2a50b0a31a621c21c9911a4549f87910a04883a908b52d61b49f84b11a45412c970d316c264bd0b5214234791fc4049f30d7d))))))
(br 167
(br 128
(k 8 30 0x16a4fd1104c8730de534c1b120aa5345454162cb5a462762d851aa65cc4fd6f08610d276274aa95129696a661364089d9231025f49f95356c2a65451114152d3d14b3542d4c31234dc444919b6514186999732ba5f4698c109fa1a4449987f2ba36c63102515351353ac9c89b93529a4ccbd95d2a64b46194527e988428548de30466826c570925a8a50af036c083f9320da204b68b528c1fc5198632eb385a8862b61fcd346c276ae9692aa5944f99f2725cc2049aa4630c0ea9aa5a2664fd1119a5141bd510b12a4988354b546c4d4d345428a8d93d21a52cb39370b530ca689f0c624c9a9330a93350b)
(br 133
(br 51
(k 6 24 0x195162564a90c215c9a9051021222c482885132599150a923c3a89893a14a9e8478a51dc2cd110a916246852a66304294c91aa14a618bd)
(br 105
(k 7 29 0x49a6e28a4e8610ea504448ad09920427d3511a30c434770464f4989730a658c24d4b1372963f83f895a1abb85888134262c4c8230ee54c4694927a4d4618630fe4c4bb96307514c8704094a1d43f8d1a4a16c8f1510c352c2c4a587e234a9ab628a28ab48b90c21d49290d4141bc499251862d4bf93d11e8a813c6186109c4388d1322c416c930ee4c4c389ab5e2dead84086e9d8504b131e4544684b07f414b295307f1dd1b)
(k 8 23 0x1824943889915d1823c88111a27ca58619220d52d51528a1362948291126e2044c8ad11e10c4f9121824285993a16ab1886aa21dc4dc868b90b94ac598309021f49309b0de5ac408c914a1dc8884f46c4d4a895d09315f2ea504469352cc5a86d13d18c1fc8122a0aa5c95309913d250a50fe16c249370fa5c4b093b52c274a889b15a998494b92be62cbe94d2a658486ac613e60859a366682b53308127c3788d09e2948d83083f8de5143046d2cca48bd07f09e4c88a96223c61a6207f32a2d4a50c25fc1b8bd0610fc46c8f26615c2746f0b11dc46c4e93206e8a8a28c62e41e48d2a627ca9)))
(br 138
(k 8 25 0xaca6a5b4afa664e42754306f35448cb51651aa2d448cb131edd854aee0b68889f1864949889aa7e0d54d4929552724c44f8c91864cca1a960de63cad95f5ec30c698c121a48c668a910511a4e83e96220a6a864a4a26a5a8d6a662a22bc5986f1122d44da2295854891ae2162a897b1a61bc5951106d3246196f46c304b489991e2444f89d2ae4444387707d2046682b8409aa1d4a891111251850d692925444093522221c4f8b90ea2988ca0a11e37858952162274b3037b16568444572d428d310b522241437a3626227c4095117246c598ad1626185bc9334d3b)
(br 136
(k 6 22 0x5299a5bc9b8b92a630c5ea6612c6d85b0923ac15f23d3310e5a8998eb19a1e49102f4b52c4519351021843c8eb2242c5570ce25a9f85dc58aba2349e8891d62cc4f989282414b98c35442d51b)
(k 8 31 0x9194127212b0a4b986d1d65746085515a46c34c8da7a246ac8a0a6e30c9d83f88d15111b2a42a8812ba928931862b8499255bc0fe918c31262189191b5e429539262589430ac85a9255c53d1252a48685497a3243e8c305c53d275412ba8c83f8911aa2949f9432565649d98915a5bc1368c9434f4619391265548904d96218cb193f26e60c69aa60b148c5855302295d26c408793962b44984b4934ed190db1fc294c313b13b48d3104ea324b4a8959186448c5a962a6758619d716ca192b4cc57c9293d11948c6996b1d650c969315342766a9254d434c16291aa25343e8c32725ec9f9532624ccae96d2762249aab62761a62320fe8d84ca469e90d27421824c6f304c181235449d4f4a09310c61f4a694928a4e44293556c16c4c88526a30c891b64ad05)))))
(br 159
(k 8 27 0x19248d3324a294b898f10e6249c9431a610d495510eb12324a21a28a1329da46294c39520daac9331d6a88c30d344448cb505aa76b68a8a862462d53d15130457c8693b2da34c54a5a0fa152929434e4b1096a7aad888a6224a2364ec54d3124628d511862250526a0a917d4e49896f1775446aa4a56428cc304ed492c4b096a1b62da9da6650c16aa1861a66296869314d457cbb8589721a66188119a28c64a2219261c30cb141515115095a46445252d65042c50504ea4a2c53d26a16248c1ad112864dc9a9412d41628a92b18228c5a8eb11a4d50d1121466193e0a926414148c99544ad851ada10d5dd33133564a69110db26e3acb58812b6af89695f2ee534ac8872a2c384355f2c6564a288110eae89a93e2da545311570c28a84c89ba4669865c9aa96574998b0a222be4f59b1235cc9b95b1d62766a56b0d546c4dd451230c14d49bab215215d6719a26a434a52d501)
(br 171
(br 128
(k 7 24 0x1aa998bd2722669a9650715644cd4b09d2a45b55310d53418290a7a51443456d3b4dc5d490aba1155d4b19860b148d7b16d19a554918912724f4a29652b24544f97354448d111334c4698be93727662c6a9532b252c5456b21a4cc619452de57d411372822a28693d2ba5149914119a28c5a8a8a6e63c50498a464ec5056f2225b51b)
(k 8 30 0x9097709e9021cc504b28bd166868d5152534a2a322bed398f10e27c1824d50d0a34f4759631525146988a162a486994526436d4304ec9326e4344c8eb1b699aba1629589093d4c4294ba96a21a2d51b0ad1bc5b4485190fe5ac8689d92127250ca683fa7a9989ea8a286ac85bd3b2ca50ca88c90e24e46d8a90fe434a68b11d69b89e9334ac4cc5953d28a9889e9411b6434958c90fa1fd1b026a824846a92b2622d4a2a4611b4f4505235549d0a6869a824e87d2564d4b296b13246d5b0990c146c9890d26a2d69192b41424428c154cd24c5a91b2621e4379554440fa6a836d3b2d4575111822664086a9922a42765a81ba66444b10b131e21cb18b315a27c6a89d15246846aaa4151505445c9461e4a59872c62c5152aa534a0931115584a29530a31628d869a224dcc3))
(br 128
(k 7 21 0x990b51a65654122254ca68bca5a1bc1b4c312d1a6c38a2a6212356d35040a36ae863d1b52c4d45e85a94a46cd58cd182274499511922a52104f96a30c8699b282af81ac91ab69984c94136c758528b51865dc6495913e304499352663350b)
(br 133
(k 8 30 0x618b50912a22a2598438450f24ec4f94d2a45dc8d0da3545e9710b51bc34c0fd5930e2e8669023252510d125515410a9aa252d3505f5592826984528a478a292516224aa0a362765b5491251410c6152a89322346a8bd1922042d4610ea13e448528b61a62a57114512516a528ad2be23cb105896a1bc648bd26a204c346451561030aea264619191452962ea6221a6081f51914513e2c4c385d3421a64886d49424499182498335251868886688898699905)
(k 8 32 0xa689d9512361c44b8c10fa61c5e8812924349888d151574494a91234ccb111912b2a47591b2624949ea8215148caf93934a4ecaa95d2da22496ab61aa908918a2a1a0db1823acb110c408c91c91bc3c8929223542c4a513d4e42a475b46282c39550b124a354a28792aaae8a0a6627a5059519519290854436d3348cb6ab60da2cc528db2d4465611332429884f486a769693a00e258889102324c48854642f99b2e628c9757c9098710e1ccad9312964ec56cd354c1824e4a2a7a8283f8b11224ec6689f16636c8d86996a8885894b1d66043c9552a62d4ad899a22485430b523661935)))))))
(br 94
(k 1 0 0x0)
(br 134
(br 117
(k 8 25 0x9592d0a0a561528d9192724dc1b45a87d28a22252aa20a5544af2c42661525a962a68a8ab24848e9350c6945266528cd0752c44d45896a5242325aab216a2a8588c25742a458a821524e8409332324d4309411623044cc9d1331bc368589523f8444a51461dca084e8889624f96523a184d347c4742a5452b246c58c8ea6a2665886915e23659c850a31d42288d99a28aae89118227455d4d11f4e44cd2d1412d4475210c2808b284c8a92224d48ea3e9282d4b116e1f447c9f2ca1bc2687710a49515)
(br 105
(br 138
(k 7 26 0x2044e9711524fc4fcb704fc9d1062bcb113627e4384d0f218c478971461364687b18124c4cd0b2423e85c8b12729486f0b131a26c4992d0b65e4b48a311a4a49f07730c4284f857897a764cc9f8612465891f26a23c4296a0978da4b4b293b1512bc9c83e9521365a962126308852421e525)
(br 141
(k 6 21 0x9193329e23c4b9372ae4bc4949d94f11e1fc4b86915243854cb142c2665894f26e4bc4d91a1625f51f09b47442861a222bc5185496a4d43782a4890a9136589250ea1fc2a49d08a2765a92122230ca5)
(k 8 28 0x16a0ea1fc468588ee2144b92b1121849a9114cc4ac968de27c3d858a5e0b14ac2c53347c5145b86f2045041461d92b0c625ca297723a4bc5b8af1629989f24c0de40840a3e4444994a14f4ec3b949222858a791f2965bc9f93725e0652965888f0d22348e88e9522bc4b85529244428c4b8489029a89b4cc2c43089d25a5446d03b93a3a88520a14b204a50999624443a8872d42c49f1f425621497a664d447d1d1332d43090113e5cc82882a529c84ec9d0ee4b44389d96e2924b49d9292d23195926e2669c896a3e4444449f282928968b511e234429391462dc528b910227cc304fa3e13a26c4986d0ee1953310b504ba84a49d2221fcb511f0a5252445332243085a8a530c25e47ca487f282a6a4a28a8e8308c340521)))
(br 102
(k 7 24 0x2660deaa90240485864a362bc5488f8b74743128e94a5441524944e94ab295909993742d1107d1529c855a6a09d0fa3b8890ca1d44895110a26d2d0a929e544a396329255c498af25a2dc519392cc1d4928af15129451a5223a1f46d14f1335948d89712226c2a294aee1b49789a966266858a945446c5996a23e4a41ad1b0208ee318b71362bc3688f9020498fe968b7274990a316e4749c891a82152968990de26c9f)
(k 8 35 0x1352aa5144294d29e414968b52526d86b09135436c870ea42c4e94103f8349221b4c10f605b4eca488a85a9b6579532224d86da8216a2385a82d8ea444970999363180a68aa661b63e8630da46836a165886d8349829081222d4db2bc3186b2161d4438d50da3783244d8328d2136589114cc2c8632dc26c1cd15252474ba8552aa23a3b9050d22aa9086f26a2148111e0af5742bc2e26d8fa544aa88a8a61624b86f29a47442a665aca086d24c13a4848e88126a1845a9821d4588af2e4558a5027437a364545a90116e2bc49891304b30b52ae4f83045c8c9133235150b5504969460b6951454b588111e25c9c95519522a2bc9c8632925544792d514c08912c45984b90e28c2a86f26a27c9094d10a29425d5923a2aca904d9624848f86109d1fc488b921621454a4a112404488b113e61899))))
(br 130
(k 5 26 0x1f4af98d27a4e453d7b25e51c48957236958610ce25c225412c65241dd3f0fe4d4518c311b2cc4c925)
(br 128
(br 97
(k 3 5 0xd32a64cc3b881)
(br 96
(k 6 21 0xb11361a49a85888d9b6468854cc3d88709d4a44989714627c5a8468c21622d4751153244cd0b0750d2908b3)
(k 8 34 0x9f4fc589d64a427d3908a1bc9691b29a2dc4695347c2928d87b0e61fc5195923e2dc558850ee2346a93313a325150d21d65784fc5b51b0e62244692d0eb4cca92d2454a79494749189684687708d89a1e44388d1351dc918d61622d8af10a2464e8554b15ec2dd1513e224a911d1bcb3847d33236a988a88516225a4d4ac96aa48691351d42d52934c2360fe4c875a5e1d6a494d2aa454378892a423e2364753b08a27c42952162a492934c918692044cc5251b10a1a4448751924549499a24c4549a9870d21dc9892d2d654c759290eb474ae83ac6f132a08932cc3244c8eb1a61a68f8931842651108da9247c4993d25e4449489d0fe27c9aa161d64ec3991b25255c968850a52364a4cd0eb25c308c914625e5784e92642c2a4d30da2d46a89a9669082a43794d27a1d4a88a526a75875a7226a3992d13624c3ac3295e354648294eb2741627591d454948528851aa32457a4225c4686122248cdb)))
(br 133
(k 8 33 0x1a61a62a45694111e26c648b715657c6185492e90850d2111e4ac4d8992d42769090a28a2e41a521296a491d06b0752151106989d12e54a2a15a4984ecb11266082a49719a5982b45293323650cb786498252c5aa4216a598fe07711e6989d26a4a43a86923e444499531151fd4f0b9a4215b47ca989333e63caa9592d614aaf86930223e9497f2ce52c27a8f8772be62c0f9692a65fcb394b5ccb096511e5bc8e88d13226aa78b10491524ad4910a69848a222cc9f08513a3343495d1264a4a992b22227d37)
(k 8 31 0x1f4b50ca6d8b710e114528d33ac929232c43c88512913e1ec758b91862b4a78b70b134c468c94543ac890b70ca2344791b1562e45689f5c42441b6589d62c82e515033a3e4cc3c89722a7588f24627e9687f18c2245c89928c22a7590204c9d625c3995d2464b49f1dca393704f88f136474998ea16a6d89126e46c55953112504ae8c30d224a30ca519290834d150b512e5b4969210ee2e48d85aa2a2048e9d651c9ba6a16a0fe4088512e324468a51324dc8d99a1592d4759660568b934d211324b4a78db1661e4930b111f0890fa588633ac5c9330ee484558c911a294a38d319a24caf)))))))
(br 143
(br 129
(br 117
(k 8 28 0x1512ea2fa928b918227c264a932a4f4ae9311652a24b4ac8b919aa285688107f36d5f0ab1b63485496aa089b98315d5dcb39570a1acabd8b2afa163495b31b627caf8810aa1c4a517d5b415a2bc5a4a514e3f97a24a628578a30635943487508e15450d6b26653ca0852937132548610b1a4a5a8c11724f42a44095613e1d4db03aa62ab84c94f1463045a8ab4042a22823f92e5e83a8990fe2f45294e14e62a6a07f504504a1aca4f4cb9872ce2a4ab85494e2d4628a52c4294b28911322ca5a83a8d21fc628c4a6e2a5190a29194dc464a097532eac97117a5f45043a9512ba53d350b988116256cc08bb4dccb9672be5dcbe96314ac989f94320c4fca79512bab58ac93552465c9f066a6a9082f5414bc48435a7a056881194be8a757409929c9b891292ad96325e53c5d9974d46293d4c461cae90d13d53ca494511e65c2baa0ace4fcaf9772ad0b)
(br 102
(br 100
(k 8 21 0xab19c5d8c30710fe2349284d54542ca789a8b620c11a378751562e42c83f93a20c5449919ca30ab21c2ecc384e946318958552a62743f88d18628c5591b2bc2046190b146274ad07129424ce50604992ac4e8558e20834945596b2822b48093542c2ad9f2660991223f8999261b4a695306e4d424c533162b42da9e0991fc8a9012a659c3689130c1c4870af9322743c8831822b4c394d17221c3895311259caf12d121514809150e29588591a26e5f442d5328a062c58bb15f53c2ed571574348a93528c77)
(br 154
(k 8 24 0x172928574bc9754949e8c4aa22a6b6a6e2c6b5843b2226e3a81fcc310e19c5caae14a5a94909baa25eca18b5342664348b93222bd5912b13e102558b91268a8b6a6611e26e8d9592fa2e4318592862ac30d571026c4d09912664c8988692baa28be89faae4ccae99728a524918a52a657d4f02ad6d3669098708e684a88af29e5944c959262a08ab9410a789961c5195326e504618a7a8a4cd5115e8684dd5d2a22bcac88729e29e5cd152626081028a8c526628d872421d458c5aa6e5152d)
(br 144
(k 5 16 0x58c5f4ab8672945cd452662d4238570b3a8a156ab86318623cc28af35a65cc38b52d6a0834d454dc2d475)
(br 166
(k 7 25 0xa9a4a5ac99a622a6b18a7ad21372ee604ba8932d662c61a62394b4aa2316b689bb32292b78929335649e89f93350458d7d0d3040a4a102624dc952224c29792be564579691ca594a5514394ac8b7a92348a294155c2924cc62aea604469652c6544c28ea2d434d2d)
(br 70
(k 6 29 0x11b1224cd2528654c4dd8f0c21f437852ad618cc3aca282a7892ace2d624c6d092aba2e4b1b42164494811416544954914f2647293d2ae5f4b6915)
(k 8 31 0x42c14a859495649193338a6b4d08a18a9a6e4f4a489b9312a615114f4c50b10d27cc094a0a22ba3890d10e514c088a0ab26624c990711145d1311b411d5f292ac82a5650a50963945caee91a4a05aa1aac8630721159504f86054529e4f449a1630ca99314949993f2ae4084e89988748d150ab26e9684dd310a509ba4ab288934a3145445d3421b4b698531a2d499836a8a4aca4ab22ba9693d10255c30c98a2a2b2caa5e04dc990da48ab23483f8e52da2044f8d325a21c5a8c52163a8868751ca5b49893d2ce524c89372d62d4ae9a12166057d04e8814946cc9f871246615451774b44348905d23608aa29521026555d0b913aba85647f1121ac4e9753025a49992d2361843889fa8ab285c89315621a4e8d223627cb51511a6ab8aca7a13ab68228a94c45457d1ca2b42647550460852824d4113e30cc794f16a654b28564a54354525a45501))))))
(br 152
(br 92
(k 8 25 0x15e2ec858caaae59cbb96b1525249997110a0a70da5e88114a5f43a92114f3244845d9712fa4ccb393f29253cb4aba9289b971152484be92b27e53cba9570c24ccb692f27417a9295d2665b4b48d326aa28b88a4aba2f4b10615049c8c11ca0a74d53d02652f2e65955113e13223449a6a0742483e9512c40669a8c215353c75151624544b2a4a26ab68699864cc54a2a1a62a4ba959126214a081d0a90923093511a1d4c385389330453c9aa2a152b1855c53982b5854a6616261899a4a8285d93528a1895444888111a4e4a9256394b59412ae30523)
(br 160
(k 6 32 0x2362a6968b3a8a1bc518c3156144a6a4a5b4348a2a0a564498494a96b456949232574428a29922f4af12520246847a6e232609352ae3943a90b)
(br 97
(k 7 24 0xa3484a88a50ad07f2f4a68f217ab290513256428a28d0b0ae25ca995913e14a8d9250ea4889b90b0962948d98a08110aa299210258852a720d64fcc3a5a23614653a2a13551424452a9a56497a5615312e8d8528e65340ee5452b12c4795926a5781d90e2360a34d52124a14c968b13765cc9595920a5349c86b5ac6584547726e2045292125e4048594d26a27c588a70ad184ab)
(br 82
(br 128
(k 5 13 0x2a21325491b2462144d58726e1d44b89d2661495345ea7215329d21)
(br 130
(k 6 17 0x9e848aa2a289710e4dcd88993825acc392535a4d45e848c6295b2b25249a9812ea9296d29a5145249f1514bcbe855867216234b48c553ca9)
(k 8 27 0x2743f8694ae9454d49e8aba9a908a889a88daa65c44ea42bd84eada53c5f45397517726e6844e95b4945154f106858485252342149904e8a715e488bd26a6285444e96b13269cbd9651674dc9094927e46c59d7132e5649a83f9215d4485870b2aa60815d5352ce634314acafa2a6589455a5252a42143392121613ea693f1322ce2645792e14ea7890b2a09d534b298b132524a788127ec384eaee4d49e95734c2a44bc588bb29e5acbd8a713aa88d348c2a6a89652ae4f4b694d30e99810234c214a3274b484c86294e4893309d2bc42ca689d0af36c409712b21ac698b113e0eaba2f436ea685ea169081994f4d41dca68872d24844696d12e4dcd897130e564b59352a43a8a293548d1912115129a9b828d4d2ae5a49e94f5145591b25e9c8b289d23648ce5)))
(br 72
(br 146
(k 7 18 0x548bb594264c50a906534c4dc550ce29a4fd450a929a4089b92d5944e96226e558628629026484dd0b15227ca3171192534870559621a46994513224c4695e10b18aa99511a6152b298726e8d82655134a324b295d2429a8478589564dc498549762046489d41448ce5)
(k 8 23 0x154628649325ac54d1515e2025ac6509923c4546293a1324545491a3943244c8af0ba1a43981d15226e46a6a11e3050504c9b610aa29151525586d89b8db1cc958c907332c5d8a311e2742a2399261bc4c8a295e26e36c409569984393311a23c2589f13218a39840946394750589672ae2b685aba404549371ca2ca96a361451625358109d5449c95d1ca46c55d1526a2ce4d4589761d76053318928a55d3f15126a1d4a98f20ee21c378d320a36c9189f26a47859c82816216bb89f10b19c918ab26a156ab88765c604828ab22a22a3c93508113a5d94e0a75348a92326a4cd0111915d5948aa5aa78595370f24fca488f14d53c979390a79568a8a6aba2b253501055a0a998aea3626e544a788f15e0ea8da6a4b472b0e04a1a44685115a27c5493d0c20a74d4812ce1d44cc9aa2a21521))
(k 8 27 0x16536c36d332c62142755906e1e45f53f036a0acb98717628c7711e1bc0ee114b1132534ae8a3242b389309d1324acb28931560dca287f30e13aa69212da43853cb286d24256d7d12136c6702c4aca4a4557d0de54c8298715648449a5e10a1e42749902293ab385590613a3e84eada0e2438439262a6469922425e8478d308332c971874d420a4c8c906e20a29a649532b21245693318a25c630c92ec518830ba2c45e89326a5383b92f1260c954c59d4f29cb593f09925e4b8498a74d51b))))))
(br 97
(br 105
(k 7 22 0x972c44c8b50d60721750b2a612e5c83b95a0974dc9f15955c1cc3c94e06356c5b0b11124845391525e2143ca3626a37842d7d0775656d03f92223cac9410c231458a0a2342c42c55b29414a29a1ac5890b0494041250d24446d2d5144855b058a8a23d6710a056a4248885664308a2a2a1d48106f17d12c085592b663c9a8b914a18c61d0b2ae27c4785b16aa7814d0b27e23c3f95f13e25c42d7732e54c9b95705612d63)
(br 64
(k 5 15 0x2f52114a1e44f46b2a64d44889aa0214f42ca70ea25aac93f1191928a88d)
(br 79
(k 6 18 0x892d61dc5592b2ae42c3a841462946494809210864545652d0c428c790ab53c4689fb2e2b24b49095b28a234488cb12e175772c60ea438a7)
(k 8 23 0x14a2643f88c8a346c3252d03a8ee1fc6312e11b1e44b15b17a35838ab225646d1509922a5b49086f14e21c4783b0c63681551b0a51c43f82b24415c5b0a30578e20a32448a8851324152b26e16c770fe23c5e8b114e62846c7710e46855c9092b5144b48aab65acc394f0ea21c929974d40969793558c2a64d4a71aa57c378a512e65821452854cc920a1bc5298729a23cb3946404588ee15e9088d26a22a4855710e2445395603156453c539370d63b9410c62ce5dcb883fa42404628911561229f864a3629c14a868de4d5450a72f50b02ca6a1394045c92e0f22249c8bd1c461d2d05d2c48a8a08b14641964babe1ac4047307110a1e444885a4a1964784c90e3f8272808c652858c8592b172504974843784784c90e5689a95e0a54dc2bd590de5184c98a244b5))))
(br 92
(br 70
(k 4 7 0x5782293a2ae4988120a13a548c1)
(br 167
(k 8 24 0x22a55c5186d0b49a6a293f17a39429ca90a928220434cb122a56472a4a18d5045896d2c655c9f9792461d4488c122a3e81143691b06d504d68bd10e4545485ea5e928ad1ca24aaeaa210b1562ec4386d4f4519570fa2a4a888aa5ec58ae8aba8a958414a922a99827e69869a7a62c318670ec518a92b64cc4552b10e39449541182a48a48abaa229c319712822a461d254d42669a89292f545390872a65149996d27a20a454244b129cc88c10b9a4aa887328255c9a89a97713e57caea722fa95a860a718c2a4731b627c5585b25612b1cd570d31ca2142149d0a31524881f962152248ee1764ac578bd1922c48d8ce2a22a45589116236c871514cc36ca88a51262442a89f0a29768592b0872ac398d30db55d430a90af34c9a9330162c48f10530442c994340ea9a8489aa294b5)
(k 8 24 0x14109a94e244728a5192bc89a8633549c96513a2c49e8698a72a28a8bc90d2641a63e8612f2275050a7124998114b289a141074918490fa4e4868bd184c495122a4d45285393a5484857d15145486849266a18a08c92ee242be93527a58c4ca1617d21c4c90d2d46c4a899f15125ccc99b2f221c2fa648ab13e2052114e192545731514dc5449bb124e442d6930219236d410632f4324588bd23656c2bd4110e176a988a9022947107112f34c528e62ee14a34d3710e29d230a51b65f4a94945445744c94910a55c48a2a2ce828a8b0e13aa085389228c1025249e97d0daa288742c504a91791d450d6b1414e44553304f9330da5880623e8912c5150e241452829d151a6228858af2645444c87514e2743690a073244579462f442c578a222a408a28855045c53907117a1f41c9152a5250929330e628c5794527222a648bd5445294115220482a6a216494ab8a726a122b8915152294b511530559)))
(br 58
(k 1 0 0x0)
(br 87
(br 167
(br 83
(k 7 20 0x2321763484525e534a18a921a3149a8979412024f4b193529a32ca990d34c2748d88727a4cc9a953234434b10ae2f41324e88d20a35a5e88694a312b584397654c5885118c2946492f0db34cb18bba9a564629352d64989695114a4e45acbea361b6a693556c2b64984994a4340d89d1cc06ca3)
(br 154
(k 4 11 0x7316a32c21d6f2bec387f26628c6a945)
(br 179
(k 8 26 0x11e2ac6d81c4a517a4142b8d51b634c3988d1bc1bc354479761cc670c914a3945e8d311a18c828a29b63e8464db192234610731b41bc5a4a894a564649334ac2022c44484a13a6986d2641511bd8b08e5ec2e8a916236c5688d0ae19c478991a64ac829222e64fca31391aa5456b0ab2a64bd1b10515267c9795328240419d8932c4649304491e0c2202398da2945888c92631ab58a9a360c636c3712b156488a28cb97b0c25491529a3268c869151324bb1832d61856d1962a616b274a98da2644891b1561f48d21c1ccb5)
(br 141
(k 1 0 0x0)
(br 101
(k 6 20 0x8f654809395449691927a234b599f0875346995f151504a98ab0be9415dc9e823c9d41438896a021bc60b122ee338a9)
(br 25
(k 5 25 0x1fc3193a2f5412324b49995d07f2c4248ad0a28ee80855077184629431a61b45d8e522a2d44895b)
(k 8 27 0x5041433544c88d1a6414398da286559652c65342ac5d919162594b189924a34c9105da5e4157b3062d4998a32bec38494a88ae8c91824e4a0af61b4488ee2826981d8ce316518a095a04d4bd0527e0734145193929a72c3185315a9983f852956244bb12650c17318cbb092534398712b21dc8c8b491a2f65bc3b2ba2b418d0507f07d234528672ac488829592324c8b496a43aee10e0772d2534a08c6bb8b9a0a2f64984388634c51b2609790517662c568fe0ee248d30e64e4499430c22f61415ed512b270c4691927214c8727ebb86da9a1bc518962de16f5dc6a9514945a8ad2324e44148cab21bc4b5012be4f447ad60db20257c698a35055b06289201d20abeaee282a1886b2616a49882b12282a88d34ac312414a918209250d411322d49993d22a2ee8c8beada156af8c512528cc98d32b610e3192f11e1bd53)))))))
(br 154
(k 4 13 0x80a1a46ccf8d511e2acb18972be4fc9992b)
(br 179
(k 8 27 0x414a50b107d2941b8992b6548a317a4ac658acb3e0fa4b8ad0a54648d8264870fa6d96d07d3243248294d07110e394908a3504610c90272ac658ad17a46c9593f2b62a2a699b1aa404ca8aca8217a504db1bc56c828db2be2ac9593324c4645291b196538bd9411064f49596933e32c809952f256cb694d0bb25c8d90527ebe89292f2ca56ca68928c92ec5389325667c9c9193144144ad4122a4848093f1aa4bc4e52557429c6291b24a32c36cb10a52ec294830ae12e2586f15b24cd311925634cb5)
(k 8 34 0x3240d4a528215c418a30e624c5898b33e6bcc195b29cc98ad17a355a720a12c3b91b030a1a4646a9410e24149091532624a504389926bcbeaa62ac959632664fc2944e9210e22a26a8d30e611c488890ae2ba338832561b47282a65297606c2e8570661cc418ee2fa2ed5b09d50418a9292b1522444b1460c921c2e97314610e828772645e85642756529c1fc538a95041cd530ee6d82a6928ee4144953f17a4ccab05da5e4acad926bb83b82823f9512a62c4488bd1ab26496aeeb993320a2eeb694915162c6982290628c4786f12615c9e94316a56c8d8cb57c0ee2b424a9093925a464308d52022b4db0875043481dcdb2c456c3b8960a521ca90a74cc5186495907f5746d9192864e40d92f126244999563945e89995d32682aee24a5a88c8438c62a45588f2426583e9434ad4d01843ea865048295d1061cc65aee2ee8c8bd0cb264224a90cb34c5a82b94e46c97))))
(k 8 29 0x29c979013363548684388c88a29a5192b59c57d210a75dc494628b11022ce3b8fa0a72ec3e8539a6322a789210b1dcc499f0772c42496f08a10b494672a42ed330a925c654b51ca040a4a4649104dc9124aae9a62ba248ac8621022286daf22321658517a2329a9490d34343e933135264204a31191e428c4884517a1e49a8871c431259d2517a4d4438914849c8388990b14cc868a78fa5489281a88caa646cb10f22749c9352fa152908990a228cb516716a242be9392d2808e50b40fe34d0d1621f454d332022ae25c628d32b24bc80953544be8bd16a26e9a8b4848a324d55d10d09136c3b8bd0c60c45188513a54480b2a26a4dcb88bd26664ce09671c41c4589ca2169e9395944641bc928532364dc4196310e2241bca7244808a889d2321f4378872ae46c9b935122405210911c42748092e24a588bd151394c9))))))))
(br 134
(br 94
(k 7 23 0xa50fa2a20c21e535264ab8ab09920c115430a510a36ca72ce0d69d8538a31d40ca4c9621525a85493e2e25f45b51112e50c29ea8a6a28aca91d0695044fd6b24285829c3a8852d64ac3e94116a4b8aa10a14a4b9350971543294513559c9d87528628a308b1204eb2322345b8c3)
(br 117
(br 109
(k 7 26 0xb48929691510ea888fe162308570a52d4b39370528fe5d85388e4ec4789f0b54642824e93b654294770a515423c4f902162444912ae0a6494ab9510fa2644dcb52ca5053504ca8e4d4b90b12760ce5288f0ee2e43d93734c4e4b593b282494a19594742d4c1)
(br 79
(k 7 20 0x858b507d27e292ae92128ab38588a513a3048125a5dc0fa3b8b52a458c9694e4e44fc5a8475ac42c3d8c12724b42793f0ce2ac5195f5cc2c62d49f87925a18d871ac1521ac5aa6a4b49c95d2225055712d15f18c8592e14e574a09a60634d4698a712e475250d2a5629ccb86327642c6f)
(br 85
(k 7 17 0xbb8a08a095215c4d5b751c1bc529112bc8e8245350b10422ca8e952346239634fc1fcb394e26a29d331410a54d46712550c50415ca908e50c58aae0750ec2babe0ee574a89391024b4a1a3229e2829f81c852a7e4c8a72422fa5495d2be50d0b0b910b15e2eca5182244304a716228e264589672a44f)
(k 8 29 0x515650c213a2b81e99a1f41681b50b2e45783c8f619a348428af5c422a9aa320c232c4189115e1a41b47b2d41fcb28b94444fc10a5489a1b49a90106a1144487547411226a998b5724a193736a0fe928752926842a58d14515e808a4aba27459d5903d952574a193324a5dcb8823a222bd5108d8ee66c3797732618cc183bac65bcaf854a9e55cb59111572ce9984dc774742653b28626a4ec51b46b2829cab8af132644b28b54d4bb8a8a2250d7b1254841ec23a7213324a8e8830532eca8861d652425249a87f16a04c2394f42c594690772e469a7e14e51ca78b9a6a55c9c83da4a1f44fc92a3a2d455c59d354cc4dc42d470f65dd3b16321618c228d215142c2283b9121e4318114444645495e2794a23a5dc578a310e26aa08beaba1848a8b54ac47432a538962744c88a9524cc309410612d429511172594b1))))
(br 114
(k 8 28 0x14a27c4b9450a089d2e4505212dc448b50b914e46c3d8bb16a5884ed435444848d05c8a316a9d94558c274276999732d255c948772f64ac105712344285894a28c478891725144b9512bc294a9024d4f2bcc796b10a2045a94514e27c4b9821492a29d8b928a4884884ba8a1d4b591b1023247f052a9e8c81c9452822924cc5e54129a144578911345ac890ea12e94857a721761fd2516d2c51d01924e89f204b709d1848e84b9822242dc7f11e102548912a2294cd)
(br 105
(br 138
(k 5 20 0xa7224919650a223c518b90772742d44e8ea4843c86190215e4684996e1729a89f0af2a4608cd)
(br 79
(k 5 20 0x29419cb514e55c368852723544687913a19a2d4cc9352724ed450a52a4245590bb53c60866aca1ec5891d)
(br 141
(k 7 23 0x26e354204a78c328a5387f11e2ec4484096219cbe88293529496882941274514b397d55c5a8a099a0a724c6695e2a22bc274a54442bc126579621724950526a15e2ec4188f44419c4e92116a5280c24194ec389cb6e50451409da14dc1ac5788e282cb8a28e60862955716728a2b9b614528c4297d2221d46a88d0b12944e8588da2bc970b286f2949a93f2a625c2b87714e504a9)
(k 8 25 0x23a2dc258850f630425642ca30132748111d2a45887311a1333345302e8ee1543c88519a578409812d25283e91d0ea214668531b44b4d503b93a2765c95914a2dcdb05ca9e33425cb12fa1025282dd3b28a42cbe8a62a22dcc584b0e64dc9d9b65655d1750b94d46a8a51774dc2c54512e564669734e459c5b897a764446696a0519723b94519a4fc548b70b7294ac86a8db474258ab8e6378668969624a49c951282564a29a726e9284e8bb2861f45b8a508d15724c428528a64144443093a4b4294bb145474c588336c2e4609021729b88e8d6276b18514a532c258730b72a4ac90b29c09129c5788f14a65c3f92d12e4dc35a661ec5a8b730c1726182bc091354a76741849d09d2dc1897222480865065294669290db14a5aa763041025298919aa282dd452a521))))
(br 142
(k 1 0 0x0)
(br 102
(k 8 41 0x564fc419a12be5242a95709f93a328890a26b49a8790ba1a461832c4524a4ac990b74044895109d25c10224a90901624a8ac65d42164090a0852656509107f264318bb2162e49d9751d44d459428d45504488b92c626a979232769984ea720b9182245353122429284ea868a8b504b8bb504ab93e05d16aa089d2ca42ca909daa2644c089116a27c54921292be88594a14a24a4e93f4440eea086127624c6086924226a274189011724ecc9222578c49351455045a8991b4514b68998a94d45592d054945156858b52aea08515416042a49d88e2822a4731112bc2a29a840952b184cafa1323685582a94a28c579860b39375150b3241252054714a4454f46c09f2d52129e202b29354a45d43287310a2ec929631224d42a5510b2893264928c90aa2893915e4048592914a44559)
(k 8 33 0xb907f0f64bc2283b9620e4158a299211c809110db1844d4812821121dc3e982122304269a10ea494b90b957c1764d4c9162194928850ea2046a8da10226a1764fca89725049287f514348752222766a8c90b92c50b0811721028ca420af464348c92be1fc4086d2741012949996b0c24945c89d8b3a6621cab9692d6828a2a825d93512e29ca913203f9b6464bb14625cbe869132444548af2d51b037a9e274338971465d43e9352345b8630274bb2bc0fe2a28c96a2244b9aa6245c5452ca0c2405350db0da4884d48c8490ea144929922a83b89f9626089d91a0632ec8116e1472ec408b516e54a2a2c64eca993f2de27653cb785d464b48b90b125c51851192286408750c94d42e4990b14045bab2122304808ab12650c318a92421a4a88a2962264ac9290929682c46089911a5c93e0825143e8309621bc908b9122464c3)))))))
(br 114
(k 6 17 0x1790b91021cc498610fe0e658a9e29e3e8a791e1922e51b0911724b43251b61c474cd11d0b753d3513149475923)
(br 94
(k 8 36 0x9715207f2644f8a728246c9f8792ae204999111012221e4b69432b255ca08812424ba6a1023081949927e27c3985d0f2b291d0a551428c2a4990da1cc8088a1021e4750a72d618c9991d28a2a83c9452144444b8554f4514b11350e2264b51011351fc4291d28a2c4af13523a12eafa5a085404c53ac3ac52a7210b09992e528af90a2ac4f93b3ac3896d2862d46295311a2dc6903ac850eb4d43ac7929e1353ad3127e5943aa161cc588af0de4ccae88111e234a6893272474b924a30c8c905)
(br 109
(br 128
(k 8 29 0x13345446c2b446c9d0ae2344a4b11452449a829cb14e42652b2b622a4a49ca8e4fc26447115162339a61a6ab88aa3a5788705148da0a1fca692f23a51c34c8f1565788726a54ca926e09f454588a926a53c9b86714f20a54ca69290b3a6664d450f22668a88d9522b646ca2aae29a9b89f34c0f68d90e05734d3f1115ac34d41115474a3a6223614c698e611b1355145592f29a2148a95e4a48e8874b40a76aca49652a42149d0ea0ce29cb10a906a4dd331411dc275291595443886126a7584cc4e81dcd52bc399a6324438751d69082bc82a362743381dc8d95e275152423ac4f9473045b84cc488488af1dc40921356758758c61d64e93f2d22140e275abe54c628949052d64843893346c3aca916e234a5)
(br 150
(k 1 0 0x0)
(br 156
(k 1 0 0x0)
(br 96
(k 6 13 0x1a6a7846c6f1cc4cd770ce51c9b84e96e236558c38b717651c9b8834ec448a281154f147504ae8ab8ca1dd1b1724a44cca09265789f)
(k 8 22 0x13314e46cbc8a288550428229c6495ea88578c631415e5493a5ac244810692942e498a3a102928408214af2744f857976176b885f49d294308928b90e22044f95214e574309252760fa16c2449d1475051b0548570f624caf1c5510af1592e5571451728a85c9150c22ce549a72ae64ca3a620ae9f85487f2dc2dc4c5154741dc8a91d262399a6133454b78932521210b6244349a60af16f4eca0848d592de4e8bb32e484d34ccb905a8492424cca732e5042d5870e68d93f13514e46c870fe1728e85e51d2ba4a490aae53c454455492d62d49494f04f96a9e92528222a4954327e13a4648723a18b2d53513510aab85a8ae93a2ec908810f621c8e8e209d29ca085716521c9f87b23a5249a8fe7588da6e05cace2ba4cd77454ab94d27e5aca094f10e4dd3105b23a19cb49512ae4c4a78612dd11)))))
(br 84
(br 130
(k 7 25 0x5287b052a8a2022c44692514e53c0b65294f5251b232236a09a60a55152b0a556429458a620a29626986f0ba48cab97926629c9a8a311a15440a2a12b12e0dca51cc4948726e15e2668d9412ac0de8a8589328e85d93e1a61845384fa2a5c84cd1d1332e4b70266a28de2745b9565dcc09632b24c45189706e14c9d8b113334c2bd1d13e29cc1)
(k 8 30 0xa707d0ba2d4b58af2d2294a0aa222a408ab4d4eb0c20a51dce08d314e574bb9ab15e184b49374cc5048d2a62dc668b924a5340a54d49787b26e5c453ac628217d2952516a29c5c93734c495770e621cab919040a167591515e4cd210a522a9c85ba5a0668bb2825153514e4dc2763b9212a60fc468a710a275312028587315e53c9c818a234a514e85855a824e4669215245249aae22628c92d22a4ad1b0a71494545a8a52465349695116e1843e91924a5889881d6a0a02205450fa48c5b93316a07729e504be9d659c5b8af19a54c46a6a53410285a421d6294b11212e40b7514cd15e2652d1214e43351524a9f84c8a713f42c3ad6b29e124a192b16e266a994d2924b44b48a99a22a304698af1d64acb584ca662024cc6996e2343aca51bc18a968959d6234a4a8227e3e9191724e492a3a0265313acb3a6a1d68e94d0fa2dca992b19a49559))
(br 87
(k 1 0 0x0)
(br 79
(br 96
(k 5 13 0x45422a48a9e50434ceb25621c8c8b106f41442cb50b72425c897)
(br 177
(k 6 29 0x15d29c484eb1861d64b85391a4f42995316e5ac54d9718b1d64ec628c346429c3ad292325a84c545264515251624150b286216a4875a7e474bb9372ae4e496915)
(k 8 29 0x9484399a149504295293ac0fa75ade234a78b10d31d69f8668a60a727e7586b2765a4ae8c516221c4e89127a54ca49321353ac6996a1a69584fceb32e2eca695f28654ca492b29e5ac53a3a19a928684cd2dc9b819a9fa2a5b42ea5c89fa425d8455b334c4d49705599aac84fd154ac11ca515d2924841f45a95d2e213a9293d22a52458ace0874d4b294927aab89a8de1a6bb89092e26a2244ea5612142ca73ac5442189a8ce1d6a79591ec334a795725627e42ceb26e29d1d0c3a7e55c2ecb91a698a2204291219a3a9370a529c6a8b90e6908c530c9c92d08599a151274eb08aa7e298a70629374fcb38a72ec3349596a1d61bca50cd1d69085682d96a16a6696b196314858ab0d629c1a6668b510e1c45396b15625c7312b2b24449114a61a0205aa6a574eb22a4ad1903e8b134d05)))
(k 8 21 0x8d1f4335331122ec335411560ab3351b0ad14a7599915d2763d84953b26a2443d88511a1fc4486689a9265349d8855b44b9751841a67594e0c39a62ba9896b0b9304468ab29c5b8bda820aa05da76a2a8266813aa28cd34ca511b17b2ed250bb2c6182a284514e448294cd21c5041885294e7582accd05d8cd34ca5182494cb42c179294d31823ad1902e5456449887527a58c8c88d1120fe2243a957266668851964b48a87330c2be528c308d34c8d84889983998625c9b9a66a89aa5226a4ccad9492ba3344e9d632501)))))))))
(br 155
(br 129
(br 117
(k 8 28 0x4955114354cca969272524bc96f3121546196d2b236c9d93507f0a988f2942ca33889274538b53141860da9a8810c21f45a93925a629220d2b788512e0974d4db0ae4f40faa689716a12ea98b32c44f41756510a1d4870a71629985a8a7265190bb4844d4a697a24226a9ea820a92ea9a9512821c4b28c525a80852819c4e94a1545a8ad0faae96d2c2514588529526841bc618b529e17c568755343687250d26669cd59022a2448528ba15a54499961102cc97127a14a5742aa6a3050b1194c44852f)
(br 102
(br 136
(br 59
(k 7 20 0x810c5164cd95f17115930c3c8b2abe958cb28213e6985c42ca9e5d83152b2344b53b0a7a7a8d84cd2b29ea4899a1a0c567cab8cb2826c4b4a6a1762a29693521a534b49335b42ca62862976988df8bfa4a146124a688121aa789a94d2b2a5829a4088d27a6b54f0f2998959871644acb49334fc4358d2da2964d44cd4d4c50b14f13e65cc499b176234ba91b2a61bc42d3127657c699414044cd21)
(k 8 28 0x10d29a32c2e88d922858732ae50ca099525a34c9a84998a0d66188f15a18a42c69957286286a097648418a928234a32d25941b848b0e5e4c68751265254b10b54452cd304f4c54948694912456d571350c342c9e8792a22a29d9414ac216a593f2d410b2a261a9a23caf8a0a7a808245512ae9189e8b498628c928b50f24352d0968812e21ac5c56f21a274a49222e4a087912d34c9f83155148c214672ae5d85aa424f8338d304e5044c9430ab42c3156d12614a4e81b9462b45d8572423f82649f0aa1c4a888d0fe2d45d9210bb50c42d6d10b2a29a83f876202a490e0a5a4a8594915a0ae4884e91e10a504ab0468e229e4098a18a42d7712d0f22ec4e89124249846a0225a4d423d3b0ea25a4f8a32425a82058724a10aba92d2360fe8087916a236468ad242618859752924d4215512425b4872cc2ea1b85598a4845c90d2da24c2ac9925a50c5681b8f227533))
(br 76
(k 8 30 0x224408618672ba4c419dad2aa204ba8b55644683f8a306e1745a9690ce224ca94a2d29a8ae9a6356a084f8f21928da1602e85657422861072654c487f28254cb193b4943a97d26a86814f544359632624bc771961469d88f07721c4493513e56c5a98113146ca0a4a1713028587f11e544c50b2515652920b2aba1b4b894b2368595311a2b2a89632829e80872e23ba4a61cad86d0f24fd0b2760ee434c91594f4be8858aaabaa0842d252b64fd5f03927c164a90a534c468a2a6a2e26291b2929582a4c513e4f43688748c96961)
(br 150
(k 2 2 0x48535)
(br 90
(k 4 10 0x10b2ca1cca191b15f49427c85a6a53462933)
(k 8 30 0x7f141234b195127634c5989f1522949a885959027aafabaac8a936e19c545750cfab2bc844ad221ccc9352e252885933174308859512342744d4bb2669189aa420b8902858b314a14f42d5106f24429e498a621c225212466482350b1b42942357111e1cc3f852a664fc5655117f514b191b3152512508d21640890a6a31417131525544b0885a665247d0bb2663a824aa091b0ea5c50b159244504c10a559428c245251450da8d99210b5a5331252661f4a0aa25244cc64a4626690a1a17521a122b893530e4bc8d96d42c325412925845692130c0931352acc48872343149d36e27cac88586f1331144f8871925c4a508d0c5266528c948c18a2ac6494536e4cca8b7646cc31351265d4610a2a16a08468da485250ea988325451022ce0a3324a7a1627d4129229e30d3109fa3663cbe89f27aaf95314148c3255912353442ca0a661331bca9061a826989998a48501)))))
(br 97
(br 105
(k 7 21 0xd50a29224043a8859012d53510a2344b45aa2228a2225a9491194d44c46d0b9434444868a74055915111b4b4b107f05aa225743c93d2324f8b114e434989012a22344b8720652c4aa8c52823543088d0da4d45c83196a25842c910e6444494ae92f262a891b05e1ac3f8b114e0c64294a08ca1646c9121a2949e941222222429022022c48d8774e42b4bb95511e25c3f95b28a2d44f92b26235521)
(br 156
(k 5 17 0x56d0529a4b4649512c65b4979412b225c539210c546c5890d)
(k 8 25 0x11b17d42c9989fab22145648f2da58414a85a3223242d1102d92e598a29222fa23c488b32663593b0911cc4ac8d873166628398de0c65683152d2c61e44b90d06b42c9f085aba07e808858975dc378732da438a993b4841991e4b090142c6286d2622324d4b6a5a4344b4444b527616a80896a628d8428fa2ba4082152d27c192858810f24d4b092d0c54453f0514b542c97096820932354b528a414648ab12d2142d4a513e204890529712361b4959495148895d26a4344b901544404868ce2342161d42c84cd970e62ac569490b282aa20358ee2243aaa21551920230e4cca79592024152b0a52224d51b06497715c2b06293e25c30875234326829531514943aa7e236968cb86d112868529024886288512d4645c90b0c918a2b44c8730760ac9111a5389e8529313325849e92d21a2d4a495530226aa289d9aa4ac559772661fcba91b4048c95f484a3)))
(br 92
(br 146
(k 8 26 0x1b4229311521d4868bd26a2a25396331a67c4f4b515157413a82a8615943498ad22869d8e513d2a22d52101c52326629ca1aa25054504e8e22d44f5750915a49889ea8a28aa189962427418c72a8658812f24430962a893509c94548d3d15b4ec2752113b4444449085d8da988e51526984e85157f14f2ee515511052a4bb09d6cc2b61846d87713e5d926286266ad85a0bb54565072a865884b8db11e69abe17a2be264a58a309924499a1a33e4f8a2b4e09d50429c8d93107e21a4993517aa8a9e1765482a5694ec13a3244c8bd146a893533e4ed6509aa964cc5296a2ee53cab42c26a4e45489353c9988122227c558972ba4842465489f0ea24c9095d4c48d)
(k 8 24 0x2d427ca72629d93930e5049985da8613b4851b13a5944cc8d1321352d49187120a59446a2227a46d4f1312a4978a795d2364e4bb9354ac09f4f4aa9314449796942c14e5050b2c25a49c85daa234ca1890aba2645a85386125e624af93927a2a45a96513291933262a28545110a942d591350c98d32fa4ed410a9524d09350bd14a274bcaa213abaa16024a828da5e10b204c10c12341462d50b444515330a09a653c4998b25614c4c8b511a91869ac650c4ed21434444444d32d2574a18e5262414b1))
(br 160
(k 1 0 0x0)
(br 136
(k 6 22 0x10b242216a88992ee2a2a987f11a2562ed8715f4944ed5b16259428cafa0229e6285dab24fc2aa5a951202434a69655a4a512e4cc3152d)
(br 150
(k 4 14 0x62454c5887f1261d499aca6643c94d2924fc80921)
(br 82
(br 114
(k 5 18 0x2c65a5310565c4408912fa46cc09751622d4af92b2762669194d)
(br 162
(k 8 27 0x91574464b542c574ad8c53625d49e97d2ee3245aa9e0a94649e92b2a253cb11594cc2a42a28c93d595230a92f46a8a894f266a685dae2266a488ca6a2329c92f09e9aa908589592f25a48d93f29a4e4a88c512f53c99a022ba56c302624b49b72c65d519382b28bd1324fca48b195d36a4fc699952e65d4b69690fa9a862a4663442d511622469997125e485310bb21657c9795d27a354b88bd14e32456c589b621429c5108117a5a4428e2152354991591aa2c439a66102144538bd266324428f209d1248d9190f20c4868bd0ee3485fcbb2325448693105da16998a9244166ae8bd29a2b2b896a29a4bc244a596325e29d5910b4c46497116234c1891b17a6283553d4849ca4a26629c9a885a3248c978979335445881695214f26a4bd0b0d24c82c5234c505)
(br 128
(k 5 11 0x10b2a24f4958bb1570634c4af95325e2c4a6a9e5a499939)
(br 144
(k 4 10 0x928d50c9574bb1521354c55b25e2ac5e933)
(br 90
(k 4 8 0x1c45492b2ba1326849aa16434a4923)
(k 8 30 0x2aaa24345388c9a6312a499f092853b62488d32928597526a4bc09d2ec13a48a32554588d3058a323f862aae1cc1464e93f2e2555330a34ec9aaba1222a24cc469b12da5f42750518a8c9594e45452f04e5592fa9296525e5244c96d34a03caa292aea5349a885b0255c9d95215b232549631321e46996526a21c538bb02eca9162274538bd5449da4a91a6224a67c8ca5615d162274abaa24bc46492a7634c2a28599f2aa4d44c88124a8693946c27255c4893b25e48c13a42d5d4653109a02fa4a54cc4858ca941428c7913e4ec9788caae13e494910bb324275230a3115312e2a887517a176a483aa1a22428c9313129c2ec4953134c1e48101a46993a324c695717a2a41462b2548bd276858c95443aa62276b895f2a652454523256ba8a8a7a4284ec2145d9b9112534c08b131ab28731b658c8c95f25e5c41775445888727e6050b29a4bcc6ab268424a8ca6a5b4959525249c90d2ba4f569))))))
(k 8 26 0x5354f0bfaa20a31b6a88bb0be99a0a0a2a32a88b12765c4a996d296535951a61e49f92f0415512ec998990b12e2628c915b34ca28cb156204a593b4941766489329a32c558b12764bca48811a6c382fa91aa29a831e54aa25c4a49350c917c5654b13a4ec4d52f27e8589a8b8a8a8d84cd192a26085448d93527e929455a42c45986d29236c408990aa6545688595329a6288ca8a18a6085da5e23c544608810aa68456a6a4fd5d0a1a4a29c6589295672899a020c24cd21)))))))))
(br 130
(k 7 26 0x14a6f54511d5c4ad8a2aea1fc9f93d18a4d4b08216a4a8a2c49e97227e4d54124a1454349d99931e59c2a501232574c102fabe9c8a093324a56c4cac613d2e54f09d97657c469392321765495b28c24a8e9660eea889aa564445e8c3)
(br 128
(br 94
(k 7 36 0xa49412d25ad0d2b65749e9d654ca685f2ee15f3ad2d2ae52c9c92f2561c49a94f2761d646cae8552664e4a32c623462951075a364d4ae9410c229c5a8ab0ce4e496952272ac8758974c43ac8ea420852425bd892664b49a88d2a258c730eb4fc88923)
(br 117
(k 7 27 0x23a554528a4a8e4ec5a88e9412a4a988ea7a564a6858a7252ca288e90d4b451496a661325655111d18c16a8d8e225a5b8c5141166264276a293f2965ad1d27a4cd0b1652369884c94916e36cb594114e58cae93f2ca4c4aba6a2162d44e8cd1a62dca69632ae4e49992d4a44d494a4223a4852f)
(k 8 27 0x11d086abe909672a64ec4388e890a6629ca916619aa083551b2d44c88695130c2cc8e9291826286313e0a891d25a24c37976574548b119251ca089946cdb09099a36c868a30cd544998d518a4680ab484cd2a29996e0b711a668db444334a291d0de4cc5493b0cd484ac8993129593506189310a4d4a70c636c518ad2ce54c3092b2664fc8893913a28a4346095d13a234a39112465449c8a908ea46908475214cca993f26a4ac4b4c324421d4105310d30ca099a16f4b42993e2622568e87516e5444e9292662249193221a2224f96a6982a42a429c888ad19a574648d51465d8de1b4275670c930428cb30a734c5153311d264294b516719a61a3654c9492b26a27d0b)))
(br 152
(k 6 29 0x992a65345393317634c1d69a9511a62ec609712a64fd6513a2a6a78850bd0758bb46ca91828e875a5e2969481dceb33446d2505d91913a28c69a363049313f32c5d5110e627c919391b63949092d)
(br 134
(br 117
(k 8 36 0x23a4d429c4c94f26618ca98b516660410a8d9464fc4789110e17a5294b2ba5150b0a90c3085474b59530c65046ad3f1665dcae94b13f51460a1650c69aca23a6d8ca96e236282a496219aac84c91253442d190a723257c698811224e4a299329a4fc438b31465649a94955c504ab93a034d592e2305192aa524a689d159079544a291e1328e8a315929a489412ba85858a8e059a3652d0b2f4aba761434cd2502a4bd4cd211471194cd2d0588fe10e9da5614e25c4789d0c612c3782f533204ac93510e65899885a324b4bb)
(br 150
(k 6 25 0x2220a98ea5553304ea22b289128a4ecc491b25e5645989f3345a8599762ca608d517a25e9a9190a718c548e5)
(br 94
(k 1 0 0x0)
(br 114
(k 6 20 0x14a0cb29c9c93307f484214c12821d432c6924a3351d08d4ec295431214a4684a6945544504ac89714e3354908d276648a4962102214a8827ca94ecb9)
(br 88
(k 6 25 0x2ae24c176184b19192ba2a4910612748e93925e8d8a48d232c888122698fa2a53b02747d34c3f8651aa575411452761cc6589323a5048894e172a38990bb2d4ac85a95130c948c1)
(br 148
(k 7 28 0x1720931b44389f14a144209510ba48c409a64e4334770cd32c468c91320b54ccde90a242d08294cd24a4e8b2a9e0d52aa3352129e4e4598ab1922344c897184a68494d316a9f84e92116a6543e93b26a194c1099a4288959)
(k 8 28 0x51c0cd4455115211d334a30da574469352321fc5a835551132324669350fe1cc52a92484474c109a976b1a360a8a92234908668d34444ca363046494d26a4648eada2224d5570cd30c51ccb1475dc5e49a9411525944e8499921fc6d8c314a4645a859451544908a3996264ab94d51451d392560cd00ab42cbb5454f4451b1654748c8631b62dca98c111a19a648b504e951216594a199aa08d529a14a4744c8b519aa288eaee2226188e860aca59c9295116a3341266d94a14a5354903732c474409aa149214c3066aea4951134d332b21921452949088113a3248888599a4d44696b2822166091d10b4944c86d9471922644095d07624c3d873146234548c12165389098119ab38669868d86aa5e4ad3b)))))))
(k 8 35 0x4fd3319a23623a9196f0de1f4968cd26a224a894708e9a66da422641225998642c42c46cdb2d4334a88c31021544695f0fe5a4aa92d2662e54f1515651128a2ca7583ac5a9412ce36c9f9662e48e9632ae34c99866a429481dceb1b44a4c10eb292ae869a4a11d4845a8ab13246c6686d26a5743f92d14630ca789691b276599451d6958a48eb13f54c2d2a48b326a2ad4f0b13045a88e996334a895d1494aca925e1d60b510a758db25e4b4b324658cab9332428c809299a628a5276544378b528288a564a4918669765b4a79191622e4ae9631524bca28c127c7281d652cb8911292494a089f29e85875112654959330d258cab83a8e546c558b10fa2e462a3a574979191261cc9192d2425e939))))))
(br 151
(br 129
(br 171
(k 8 29 0x1aa809412762cea79390b530c5485296227ab2890a6a534ac8b905ea025949e95929a4ac9a8c34c453c98a464cc6995d05c8bb2f29e87112e274b194d2821fc9a9732ca1f4618cb1524ac9c933262828b993b2422449c94d2d2234b39332b22029196513f4ac9a8d343448c9e98a1360f22e453c9b0912ce3044e89315a224d19925388d1aa2c49f8609052963e86094f43427a5caf21673049708293636c610811352e5330bb32c4345cc515054c4bc9521364c849a561591324d9210994d44b8958e23143f9552d459c2642b840a6a2aa99a9e4fc4cd791352d42d52b334334998cb0d62c42188512b25c539868a8eb)
(br 83
(br 195
(k 8 31 0x19721c2e58f2f258c5589d35a325150f22ec5e94d20a172858aca6a55459d611053044ec32e8a9721e4324bb26a304a692d156634999552c2a894127222a50485a422a25654904e95e6289090d294454a0a360a9a5a4e4439674ec5288d12254453d5929a484b08ab19642cb993540422a32d0d30c10a46c5c95d26c485151152ec2e48713a5940813243689d18a27c3986729620c49a2a4844848a9822c44689929a48846c9934c484c31212942a45d85ca2a1725888598a2ad2513518a4044849d1262f4528492bc13a4888118622a5c8ab14f304aa8a541531)
(br 203
(k 8 31 0x649722ec4385d2e2584aa881564584731822d49a85c94b1024154f0af4b4a49412720af4149a92d1928d86d8fe2ac2f25946595e3045a8811595bc5d9492c234c3f94143420a434911025288696f18252c8d9412924145a93948c59c8aa4209c92d1224ccac95ea78ad10254cb79671064d4558cb2e680852a1626a4b82045496d2e24d51517a0812c48d93d2025845e8ab18229e8596d26ab48a51152e29c85c92e2362ec9a9510ab5ecc193d2162145e8a52aa4e460aba17640425d0b48434c2e4455534942f54b2364d49e901272b9892a461152450511b50531115236294409332423249a8ac9962acc3)
(br 187
(k 7 21 0xa290d04c92e5c8449761363c8698c91324e89d8792445580cc559023f86990e1494942ed511922f434d0511a3145885da765948094a2425a84ed212466092d0c90724049087309924c2e8648d221c53cbd04ca2a234cb12153453ca528208aa1a21c968c909ae19622425d86498a28a4cd052bc454578ab08a9a6869860ab50c286a2a2a314808c32465656f)
(k 8 22 0x632de0e18c64d51516220c8d8c52021cc2195e0636b47f0578c64b89888ab5a42c4093a20a6084c53511a15ea78490ea4ec618bd1e41b41b66494f1e48590523630c9b0bd2d40b21dcc929e2a4408b921618c3a93d10527c559762464ec619310bb494a78d311b2d465892a42216272a7a1a27a42d432940bb4051b11b27250cb19312029e88295220a4b8c128211b4155115d5bc434491514cc2045e91b0de62c9d88312621c6184b9523050b16a14a30c234c92f254430d412669082344999221c5587509b2644b90b10218c244c11a62a45a8b14542645286495e2ac868a91694cc2448a8a92aaa2898ac2216a688aade136608b510d216588bd1ad5049c9015644c4a7858a2a4345a92148d67))))
(br 75
(br 117
(k 3 4 0x50cbca4228659d33)
(br 153
(k 5 17 0x28657cdf88d19252caa8b3b2e4349a92d30e1d5150bb1862e4a885a94a524a98b8a1a61ccb90549460921)
(k 8 35 0x2e5252425546497f10e5846d8cb25659cd99350b92643fa2a22a3084c5251322f4544d529a4e577316018cbb19660cd387f3325349a8db49495a624d94914a1628d92d0a94144e50d1735b422a69986504484b50af0648db102929761fca68bd152594c194925a4141750d3164ac494b532619622a5d83ca562f4588aeaca126868a916ab38bca365041fcc314aa285289902945315f0528a654896bb85c8b4a8a28aa88cb2b24d85f0a921c515a313223c1f56709934c95a4a2ba8284c525152484b69612564fcbc83ea8a6ccc59351328a84d86989d1525c9150fa264bc96d2ba30890858ac65a89089f01f0c2524b526a2e454515262256c398b30c484c116721a8d89892104eaee2d5252364359742c34c308bd1020c2049a8ab39312bc468ac9868a93926a15e5d9551825042bab390b26a14c6092541496a7a15e4d442cc32b22ec61d3132e30501)))
(br 67
(br 158
(k 6 20 0x2ec28a928ce504b097d2aa4150b1265bc5052318229e988af2721a62ec66a363ac5a86a9590b51a553cac90b2aa498aea4a48c3a84c9022ac4685a96233515)
(br 195
(k 8 26 0x8a89293f2a2534454cd2c2354b6939242b392d0b562c2624ec6497b2a69284c8ae93b564648614542a5210bb35419a8a96a0d34945891aa186689da422acc59652724c4968c91aa585410cd22a8d898915236434c78c91312c49aa5621a4ec2c45d8d315a3042198311a1849a85d99a1bc648d545463c589352d4236988c119a5040f96129a1aa304a694116a4d59524d4f0be8419aa858cd192594494ab26a434c591b2a64e4a52920b126a0389261d93263430a2a1f42494116a5ec454cb07d2acaf03e9362ec928ae95e3049c9492821629590d2368285a8a916d504a68aaa16264ac88aaa22629a9214041cc6992d24246c1b46f0ee2049885a922234428b31562b46495109106d2644d4ad156668af30c2c633426a85aa25dc3986715e928b520a2a29f88598621a8d95d2721aa1322bd351562ec2d475272434355250af1765888d2aa2aa8292119225661a2a5c8eb)
(br 179
(br 84
(k 6 17 0x4945651512522a8294923629e4943094937e2349c90559415cb48c11d63344693f534565a324248c2b2988ad34263c8d892a461728a9a30c24e490aa221609a529213062345a8de2c65449190d242a08a68b528248501)
(k 8 31 0x4853b0de063484a52b2172308cd1d65444c8aea625949c84c825853c9316a60cb78da0ac3e8cb176484af15613f1821b936132df88d0c115a2d46f0c115a2e8910b1172408409512b22449c8ab5e4134cd0711022c4609213251510d10b4544ad511d648477095a8a2345a8b12a24fcac9791aa594305052722bc64a821aa414b28631922645788930c5bc86a4613b2c444842d592465d8792422145bcb511a3242eccd15610213a5d8b10ea5284c5b713229e4e84db4632c668c914a1cc55ac610d29464883156218a2882a76498aeaca2a29f84098627e3b8484631320ec958913065245f4429552423697b2824145590d11a5bcb295e3ad2511511a68cbc8b110248c5d8991d64844fcb512b505011252823249c89915e2428d830a46242a18184c9454305050af1dc10c8d0bb2c4b3))
(k 8 29 0x4c88284c972324aa8615444884c99a2aabc8b5115105544aa8cb35665c3c95d15110b664659552e6a783389b14c5a85299a92842d5168c42d4d1055242e53914f4b4a084154f48c24a535432829085aa02286758928cd3163ac6992130c29e8a8a197b14a57833ac61ac809ab4ec155534b292d0534546494150c829592ba30c809235bc2ec42ccd15d4543b8319721cc53caf11a216454a90af1366988aa768685e5432ba2daa0a7e2162e24c48296124620a4ea9e5549d9ab11514a4ed6f069a16618c115d14a3249194313a9f88a9252c456461a025052b))))
(br 90
(k 1 0 0x0)
(br 59
(br 117
(k 1 1 0x10b)
(br 179
(k 8 30 0x2a4a50dc259565d86d1322742f8790bb10b2740d8750bb4cc258893342ac710999564ad3f0c60375dc830294a920c6a8b10832e43ea7627e658db0bb15c20c5d88614a264b308d99a2949306d0a94848d0cd172162468e60a95144298a0528e22b4bb1962664eca90a91760388d1b620c398670c3932599220de2a43e8b918a608a884c89108a196494628da24a9987d4541bd21099a42528b68a94342441bcbb1924cca08a5256ac8b69b607d2ed1b2bc10c8d862a662c4c3)
(k 8 31 0x12513e61c9c892a9e5d87315a404628b107d2244186d0b92342a51513324c246529212662ec4fd7f2024e892a7614aae8cb14f0ce1cc49892aa24ec6d92319668ccb98b1311f44e9012444fd2b086931276a297d22a584808b12642e44188513a2244c8c24b426465cbd93b2faa88cb0cb4345447d1155e4544db14a24a53d3308d314a48929514149585452529228a9896117222a868a93664b4b1b063125cd012bc2bc99a822b222a4344b18a1cc9d8ab08518a32ca530c0a88fe1843c86d26448a2a0fe86864a66192b08b0a5a22ab689f02e86a548a52921761f4bea422422668a91a2422954d09111a4cd01085a2a62854933504cd07d0cd434c1)))
(k 8 32 0x1410b18b193a1d4448b311a5ec4085491e20c4885daba11e698c342c514d51723ac57a4a2169f892aca19a4c4618c51b6a888583114a24a448bd2f211d2102ed0b2ca53c5ca4a414c59612823ac608b14cc544730a927a53c6692b2628d83ea7219a304908831021bc468d31b6292324b889929e334ac88f294618928e6186559390ab176b48af172868668bb24227a98a461322bc5f4c485d9b609b2bd731694ccb10579aa3086d91a045494c9159266918589022fa20505036cc9156578b315242c40875176378629611662ec308c12a248446862a4a668b8892859a9eb28312d21524288d0c90de829214c5151831326accb9212de0c66188aa6626291861a162cc41895a823ad01)))))))
(br 94
(k 7 36 0x1353aca68612825b4ac87d13e52c5c93f12123a59c9d8671721f4309521e43ad310eb5744c5510eb514a7875a8611b3ac9fa561d69c92d0eb0eb1fcaf0af2ba9e87596a1b6574a89452fa50c95959262588c511224c5392324a4648290d)
(br 128
(br 117
(k 5 18 0x264998b127e2942651d18622aa894918a1b6474618a65349490b16726a4a45789b4844a46113b2d446d41)
(br 96
(k 6 18 0x2a4af0a929c6da9e4fc1521268d95e2422743b89729a6da6656411b36c828a91bc4b89d8c25643ab2a06736c3b9221b62528d8a91221d5790db4c41b45499a21a588454a727c5a8b3)
(k 8 33 0xaf28e30c489292d44c89fa822ae0992d44295927e57c2c46a95e1e42cc911351d42c89d0aa325152ce23485a1a2044851d0ee0ee10a598c529414f0ee4cca525a5dc4d8ab962184a09765484544c92120a1a464a8a4a43b90b2824749688125c53c9fa6226629a51c19cc31264ec8d93127a514918bb052a428592d121324958ad204ac89687f504369652a2314514b28972a446c5d88d216a7833852a1a1125492b4742a430d0d4545a85285548d12210c2d89d17624d1b0a52d411a8d92e5642ed2322a25a8e966668ab835a6625ca097736c13118a528c915a2d4bb2a642c468731362745e4a88b548436caf0db4d4658931154b412d244a887315a2d44487b10e5d90b2422353b0af18c548c329c4d48e8db2525249590d0b5484b793f28242c528990cd30c9f)))
(br 130
(k 7 28 0x28a51cb3a364f44352524646410b1522163ba8a2bd1b2ae56ca38c527a504bb923252a488d90d1328e84648d9a648c9f92927a9c8a791b4d415e5dac228a16242c9d93f28258c4e95b286494d35444d51513f27c264a089324a27c9da5616528e1dc29cb108daceab89da1627c2e5294348a8cb2e656c4fd4327a22a959821392bcb305889f34c9f8774c427cc3)
(br 134
(br 138
(br 102
(k 6 19 0x13625c4e863172102266559821b4304b30bb4ec5482054f27c484b509730c4b4548c92764c89a97346c24c4f9a62c22649293b2d22cc9497159428e4c95e0ea27ccb)
(k 8 32 0x1b44945a93f236624bd95f232244b284919642cb111a144598c1026cbb13223c6096227255c6095e1b64888d08d2cc2d4874ec0da9d93e1474ac7f11907d304928992163b8c892e0da564928b532a624a18b2962a282b23e95e29c289230de5e44f8b9182264a908905b10e4d84d0f62769487913a23c5149715932c429230b124c3785893e2763a85891a4d4d304d8792865646984d94e19ca291b4ec4891926a2648108514f1722a44695eb48588be893112624b292926a1bc4c8550f21ec558db17c598a298218246ac217206d95e5f44788d2ca51c3fa522cc3b9622a44c894ac24d44ec468b31026a8579921544896912e514610b51b6204a28750ee234324c128e4cc3f8971529085845154717229c4688513e36965196204648771222ccc3))
(br 105
(k 8 22 0x9493e25c9185c95520413e25c4ea52204cd23a9082e481292a289a98214a54849ad221430caf306292b78db1621765145742154523a53858982274525210835fc10aae92652c5249715d292a185385792959ccb02755d53d5713b1866684b952998a093528a5348e89319a1ac618cb12e1865cd294e446c589572d258c9f854a761628e95919a30c4392959409b6557734665c30d4f09d162224af1651f42c5591522444a4cd2d25fca28a292e4d52d)
(k 8 31 0xc94ec13510a57c85a66b385793532496853aca2166a82ecaf5fc26c9d08119c438608af0ea35477090a76474a289b294598272b690b2ec9695d3125f4308970a54d4539520915c4474c10bb4845897229e4cd41145165242c3ae64ad1b02cc5d95e15e528d52fa1824286aa924acaba365dc3aa8e4944c8528549722bcb510b05d93a46c9d85bc9992625d0b204368af10b2cc5a88593226652852aca2e69a864a7218c15624c598632ec2ec7715e055902a09652744d49916a9684b93e2428e84f952668909861760c22646094f0790da5a93f14a5949299a4743340cd5b49b216aa8771214eca594f33236c8ea6615e474538992ba2d4a78a5186c6866a72234589194a42ed59)))
(k 8 28 0x11505ca566996d29e1dc3f96317665c5f43fa8657c0bb4fd151a698866ad2186b994b126182a49412322b2bb81dd2b51c53823c65a2a2d4528b925634c9fa6a19a9984ccd349425c4f84b94e28a252aea924fc5a8a49660cd27c4685a94a2cc9f8c391946c16a4f98219a8a8c94ec684698598669024994931e9289d89f2324ac9f8b30fe29c1a5491dc5253314514b4ecc78c926a51c4291530c34c19a4fa82548948668a292e699150bb304998539521fc558529aa4fc648c316a65a42094a92464a0a424d4eb))))))
(br 159
(br 129
(br 171
(k 8 27 0x106292584aa96d19a2e65246097636cbfa465745a85444ca1a574a684da82515010b14149995f11b31448d351861512da2c49a8c128a8d9334c4334cb27250c21a99a5611126a6694326658c6a97d2724ad5b15520a4045d94f1ca5a4608b52fa5b46a9452f24e4b195f29a256aca7a2560e25c88d31258c9e9392ee29e4ecb2a6222299826282afe50cbe8cb2c6515530991724ccb99392c252523015c752e49996118a58c2e95328a2c43f96a1721368893d272bc88d92b14f4ec9898910d4d42643f96a2b2bc99a17205b26ca30fe274378610b92d4d50a7a0a514b1895a765dcc19492b254cbc9871620fe60ccd0c55f4415332be61a2a266434eb)
(br 179
(br 67
(k 7 20 0xa7aa24e4ad915244ac84ca761f4495451514c4619411232d446c91a022020da98a162825356910b0c94545a541043583504b48c92faa295b23615153c9da4a2a29c892a7a2b25053105888913656d452823049c8af23645491925356828989693564f45a8cd21a2bcb99392a2494c394d50d2b10b10b2b25a96920248c19a95aa2256c686d95146c14a4e9150ea1144d87d28230d3144442ceb)
(br 90
(k 5 17 0x859114ac6d8c519a3acb694f0de4049c96322a46c9d923)
(br 51
(k 8 27 0x2a242c82842d115c46a97910b434588ada02222a08ad9b618aac82643720a42d151762b64044e51568c635231151054ec20453d514442d2988bd27a354a494d20a85888af220aa0885a8a68c444c31314047587593b2166946a9151763250d1154e44c53312522a29e8294d50c4ec548cd2e2324a2a362a22a2aca4621a48d6d15c2568a8bea16534a894914948ca088898316106145452a16514809414c421a91af222a43539051a2a5d899b46256618629511aa3aca2899a2a2a2918c34957708d9454ec56499a564e45e5230c50d528a8a96531a60c998c327a544a6a4a3ad5f161222414529492a24f4a68691764e48092512b5bc4449290129a668a4915272544a198d2d28696d082a624ed4512b504262a790527257ca895b24a4f44ecbb17a36d1b08d0ab4442350d2765b46286924a256c4882a36266ad8b29762bacd8b4a82578548bd14a91885862a0a6a82150b30c6f)
(k 8 30 0x15e22a2653321a294d384354527ab59012365e49c96324a1252b24b96d2c63246d939202a0885a9a22a9d886a9e12b434450de21a6685ca223ac2c4c308297208aa1612282a9e17d42d5d16267c42cab4c4445691694cc5dd5f2da58c53cb59334ec6189ea9a19945549082a563149d8a529a30cafa8a0a54ad010a8a2a5ac828c314a4450d10b22a6a8999762769c8a48a78830858aecb9734c4b68bb2a251430d390fa28a95a3621a2bc548cd2725246a90117634d411d613d65c519511921bcb58a5051a9ec1886a6621a6189d99a3545d89ea9a58c455451d6505251dc1844ed330fa3146986d0de24a4d96313263523))))
(br 141
(k 6 20 0x3349d90e30c8290d0ee4448592326a19ab997f2565444d434c929322baa08c3976176b593b0a330c4946f0975b42a54f0872d25ac61a1626a5755114f15225c77256989451114f46295f)
(br 145
(k 6 30 0x7721a24a2c4a52de5f4b0aee24ad394d32e3348893926a2b437905132a8819aa296d32eb986f2968a9591254ec5a88a95f29e95866996276628584cd4049e933069a925848890116a3157f)
(br 187
(k 8 34 0x5641f4b9a5a61ca4905346312959792d622a5a89dabe0994550107710ea094d08aa564c4a7a2215f4553304c4c329e68cbc92b2665146d89b454355012d6534b796516a6284c57f29ea882e54509130c3c820a13c5f54530c54a5626c4195330e6ed1507d2745d8c114a28a66895afe3acbc96d1652aa2caa28bf8b298d53c1dca328a8a854d054cd311312aa6583baa219aa684e898a2a3acb4979196cb88893328a2984ad4f2aa868a894d4041224b96a8580ab42d2b2a6438b108719ccb98717610e969512f23145ac97266a189d8bb2be534b2979069a566195d2825ac968eb1b62942d5014e403b9d627d111b628a5893354498854d511514c51525628aaf854a762668284e4be8ee4cca88d51364ac54d452de3ac6d94331525)
(br 149
(k 7 28 0x48a221fc5199f2d6334858b51112025c46a95d50460cd598d1aa5454d1115244ed3925a2a244452a4a09da1a2749290e4543b87f34c16a53cd996b192294b490e404a8b0234ea193d0a54144b9330c699f0fe28d15266664a08b48a34449e9014c42c5591d65146295f)
(k 8 29 0x22a9284152517629e3787d17d42c3f8a32d698843a1a57ca096d29a10e265590b130cb193d05442c515494619591969896121668cbc96d29a5ac2fa24aae9712ea5ad313023044e8b52e65b4b48a309d545872822c66a90d25c2b68a88a96a1dc6294b2be504495052c228d3b09da1a50c25caca625249e94d282968176cf9221249d94916a1254552d0fe5046293d1465345299a26a1922769a8bd4b46d95f2c6564b594d14a42d01092a5a544bc94121a27412521643922122969512be315870c31fc2924394f2d410e3346195111215121d2521a405870fe4f462a6a28d11026a4bb2e2646358716a414a494f24a8a96b2d22b28694d2020914c5110a1aa6534c396d26a434b194f4b46690b0de4ed7f1513ac352494889431aa434974cc4ed45)))))))
(br 133
(br 94
(k 6 21 0x7d3ac2b8ab19628ca929e50c9e9210eb14c3ad771435143386118644495826ceb28e58c3c97711227c5187f2425a897)
(br 117
(k 7 21 0x988aa85b88e9328085b8c3484ad95d09d13298886aee51d3b27a2cea484e88510294813251480a3a584a68b14eca495911d294949351411bc2156b2ba2d49f094a92a189489a93e4354f0a1a9a544ac9552ba2869a95b1354f494894a9e1624f49f14126aa3855521524474bb10d2d511)
(br 138
(k 7 21 0x2564c40fe438b397663c2984d87d2dc16e9d8c210abb8a591b524b0a9e1525e49908da9e66827ccd30c4c44c53b0a95249e92b1864a49a9614cc17628e2c4b39351822450d05b2a53b27a334b517d23a0cd4ecc34841b421ca930e484408c950c2d494881152414588c926a474668b71825984093125657cae8bc92e24434cc330e1362d8c3a361862d47f0b551c27cbb14923a909772668885490d09f0bb53ccd0a92d4565330ab304cb)
(k 8 25 0xcb4acb38868a90a511128c438610c32769a99a55456d4b0810ee28c568a913e3246a87525c4cc959431963e89d1820a30ee51d2b0c252c8895512e4d5410c32764743b96f152354a2a921861fc304cb152324ba9551aa27ca490a19a25c4389f0a64442aca29112ee869432ed210b753c16e86aba0ae4c83542a4a54849a86727a25c429012222ecb513b0cd2d4b305b8eeb2827698843a825158701d97626c4c931052a766686910d304618b5192b38a492e4f4948b094916a9088695d4d429490ab61014ec2d5492821626089123a25c184c3132598b3866a422d4ae95128e29e5d9314451b))))
(br 141
(br 94
(k 5 17 0x11d55c9b3ac389470eb4443c87f28a4d44788d11228c82897)
(br 134
(k 7 27 0x2ac5f4bb0549414cc469512fe4943a86f1469d9352221452e4444af2de25cd31920ee4ac2286f2944c8998a928e5a85299a13b1369986499a2649594f20421cc3023afe444eb0a49655142ed4f276b985d9511d6598a79491563040ee9195d2f261d6518625ca396119a51464a2a2825a488a3a06f2a44e8c12ba2ce55947282324588990eb0bb354b52220af2a44b86916a324cd0812ba2d4a08c91542c4439a623501)
(k 8 26 0x6985149283b9765053b1674acad8529452b654c5c8ab26c28a6990255c2a54f0b1266608a79474f42ecb34144ecb51860de4f4cd09490e55c609152664f44552b0c33351d15527a7584ed45252474a08b30db28242843a9e30c6095b5b4334a09332d25ec69843aba9882648e95e2e4618cd2622ec9706109994a3782144f5670ae4cc6f0c91524744083591a1d441aae51c184eb162294db13123a53c8292927a524a291514615c16715d3b0af4ac9494f1d648c48d1d06e1d4d30eb19c990af1324b8379872828882ec578eb23a4ac58897504b38c12cc0a528e59d3b2a4668599d63548896a07f0872be53caf30e15ea08a518a4744b9b611a668d213208e9329d90529e14ab388d0532c42499319a548370991144b8758c2354774043ac455314d44446a8af26251c6493528230ca293b1354a521)))
(br 149
(br 130
(k 5 20 0x1a66d90d2922945ba662923e82bd152641dc6928222a8882a4d34ec9185ba4a1a64f869a7230c598bd)
(br 128
(k 6 19 0x8e8b50d24f44b54513b434a68aca8216a888a2a62192668969564a49c8a509910d564628a516a7589d91d13e3ac599821a651c9c89699a9184553326251521)
(br 98
(k 5 14 0xab11118634d152661366d8af1522f4528d51d65144451d)
(k 8 34 0x72a9e5c4ac8992be2cc53cb52662bc6da2a2524c44cc5aa2a22aa79391154943acb327427c669120b32628a98609f11534d110d2594648a518651ca69614eca087582d53b55c5587f12e1dc658c394a2ae57861d575dc57499b025043ac872d61573ad4f13b4b49c83ea62222928c31661b4b89621492722aca8a4a294b594148c252888eb4842fa88a3a354a289d826d411b4a29751d62bc4c8a88eb28a998728eb15c1ca5b885166252a795925a25c3f9451d6265890812224a4d30529ca4cc8d13b1128e89098627c918871aa16513b2e4529ca2640fea893b28e75888a3a0da579621473ac3ad3357c09b395650b132c32c7f25a1564285895e2b2af89493e2b26a86191a29ea18b793b28a4cc5b9a648d154342ae8697a22a5042d41f4eb28a114a494110d4945596221a9197104ca1a8e921262548988cd266186758c914a1d6a68d52522a2928bd1294844551d2465153d))))
(br 153
(br 114
(k 4 7 0x948b3a3a494a7864a5a57c53543)
(br 94
(k 5 24 0xeb2a4a8875292314a79430fa4b49e87918625c888b911e2349292311228c57905)
(br 134
(k 7 27 0xaa85b9010b744465941040a2a9a8b528e25c488a39762c46a88a95e96891ace26aaf95109aa5a504af9512aa2c4a492520a534b3a8a2525c88aa8622a0bb5554128653488a42222528668a0a52618298b3915122214d18972865c88885f14a668af18628a4d835b2e16230d6317f2ec204d505316ea79a606f5fca79291628e8594ab829aee4e9352821565d85289b4744b4b294123a4c896a861b4204b114730ceb)
(k 8 26 0x22a16e16e8a94720a202578a524225a5d9572a44556729248c2dc4eca395225c2949b2b248ca793d2ee594658bb186b78a9a4a14a5c8d50294cd18290ac2057a025845c8ab242304a90a92ed3515750c9489285da3a8888a96a14928650492a4255c4942987d2ae32ca28995dcb38c51621b45a96518653ceb0970d3454a18c9a3a22a50ca90672ae34cb09292825a4bb89b09d445672a22ae91855c9d9a61f4648ab14a50d210595672ae58498a2a48c47469161484a492d0fa6082e5112dc5a81d45a88126a8893114a23cbf951276524909d60bb9d62ac98a2234c5294915e224b19212462c45d91d22a354a2a4a2a212d18a5643e88d2de2b49891d4449496e554578c124634c82a9e1a6136808530d22945a8829823ac9692551c0c2608b732cdb))))
(k 7 24 0x27c969612525ac6d94108e84f99a8a94112d34d111154d4474a90fa0b553d4305851520230aa08692222caa399a474bc9512ce1dd0d10d1564d49e947152334299722a2a286693b21a1294446986d26a2a44d11558c3487728a475250cd1014745c88d1922c4bb85c8fa51c335413045e8699492aa59c4351509b404a193d23a90890a72294828e5))))))
(br 144
(k 7 33 0x99a821845a4a712e5cca492d252624bd84e51d46ca395b2aa4949e9450b72ae5844896d14e2949995b2aa4f49d10d3243885051d1925549e95b28e4947f13b544504a98b314a29cb696350c5689d96a4644f8bd26a3ac98923)
(br 145
(k 7 26 0x8a274b11525c8bd40c4cc98ace1fca68504a4aee6ac4895907e534399732629d89d98a2764699913b0e61f43f87b102314b794146c5b94726a928a502d4a52ce1843792b2c627c92a0650519159172454a292d2ca5345b9570ea3245293333426c669194a4a191d)
(br 129
(k 8 31 0x2bc4b48c8ab0b14ac5697353c478812362ba0cb2b6754e19633025a54f594a188114f4d4498a1a2a122b088d9360fa958b093e0c2bb854c912aa9d8998c54b426c60a822a658a62126668b503345e8ab46c9898353cda9a72b65ac9a97d2fe544a58913322bc3352b13e5dcac94322a4cd25050d534c4b89612a22d41449a89d2c2998a997a24c2049b1654ac2f5410a51142949f1354b4588cd276a282a49b1251922ac8d8811528a97253429a4088d31e244ac93308d1bc5a89d84e86d0fa21457a82524b48b50de2345489d92213a998a6aa29284ec9b0de5b43f8b51d44ec9f1254540964ec358811762cd432da648a0a5a0a34ecab97d3165fcb394b256514c796b0de1fc64a36266a985049d136494b48b312b2acac9492da23c4489f25a54c548912a26685a52b29467c205454650d)
(br 79
(k 1 0 0x0)
(br 94
(k 1 0 0x0)
(br 140
(k 6 25 0x5044cd1d0d224420448a8a28a4e95911d2a48a84cd4529e65886a720579414ac478cb53cb197110a544ac871115244408a73249e846a6a0492bca8a5a14a5a92516e03795e26d4f0f69889495325a8d8eb)
(br 138
(k 6 17 0x18f11a2f29a88eafa51c9595d12b18453cbb82ac7d0de3348d23a948538f60af1f5430b904ba523e96e2a2928b484d8af4ec6cca72c40c54ac9a8612a24a54f06614cc49770f62c4bc8cd12b2e4c9)
(k 8 31 0x544408588cb276224428b5266332ac95725a2443f89994511225c4d95e19ab488d27228a335530a2b1ea88eb15d2a65944683919252864b4a959972e22a22f6276409472a62ad4f2ee1f40fa1a4c126630a2c55109752d2b13b5cc968c497b302a08ae9891fc1d43d95314b272959511515644488f12e294c499a2ce554a7ac694892abe5b416a958a52a41735152b2fa5545155930232cb28a8aae5e4b89691924a41454ad771522eccb9710de50caba8214c5396f2921554cd4f2be5b4b1895a723ad4d0998b112616c2296129ab38ab96e604b28ba9812de58c58a762c6bf95916751429d4b15f53c65c5312b69418d290cd4944b97314f624a4a3a1470b15ccab93332e62c3d82c58f4743041ecb12ae184be97b59c9b2a61dc2d4a504d94157cbd8b528e23826d6728ab283051d15463cab9471fcbf87584090a294a90eb4b45ec46a563251b))))))))))))))),
(br 87
(br 134
(k 8 34 0x2a653c53c418318368d221c2e8891dc47cc312e0ba9c8ac86a24c999a60ba2d4ab93912c5248a8aa29e4696929a0d34a5350f2266454a91332e432c9914a4746485646484ca5a294713343243f9332c250c959591422c43251f09b47441838996728555151323248e8c34041266695714230c4c8b108a5a4959334441ca9c90126a1368a92d1121ca558db1161dc3954b27e41c6186499a2e422a2e4a997b11aa79ae33e9998213a13238a26126758bd)
(br 128
(k 8 29 0x28222c3b81964691e5ccaf88308a1bc288692ca30c258930c629a4d4a096515ab08b0a566c830c459b21bc498833142345494d2826988a8771a61fc9883e8e624cad95527c384478c52fa4a830c588cb4545292b1c2314668709a65a85bd412f412a3244689d5bc196b789f56c49d6117a26c5a8d34844ccdb18219a11f29e50d3927a34cd92b23244c9112c22424c41e9754d44d5890894749583b8474c095d5f44c9612b26c9110d25541dd6907f36c9c89511d48464a2a15f454474c4a4250ca78c4ad234c899314fc35c2d24fca68c52aab791f4744a8b0aba51c35c8e9a619ac59314cc11d27a2349894d19a274d94cd411390bd504b52ac4ac1544688b2926143293d23a3043f93549c3043246515a32c1844499a2745aa421964acb11393142b46288912a5289a8a518a2d53f1b659529)
(br 136
(br 117
(k 5 16 0x4d49491312127e25a3654713e4548c9490fe6b85591e56c4d84d96229e6d82b458a0e618bd)
(br 109
(k 4 10 0x38425d3125a49ca789b22623c658d7)
(br 108
(br 94
(k 5 13 0x54c990972acc49211352345c92725611a4985a88a2942e49f)
(br 147
(k 5 17 0x52d132525f4cb1a61cc5685b1ae27c5c94f3063b8529350e69587f)
(k 8 24 0x47c8986689914a559210cd0a530c20c8d0c31ae4c89aa261325752d1532b44d48a98a2c48b1292965f4569412a66bcaf899a3e24c398c611547c4512b23e0e69093e13e135454588d70de1dc8b08b2b43c849a2618a559720e635c35cab08b31451cb90969162794116225a498a5045a2a4f88a89311416cc353c2ac5ed1f2262c411e899312de4f4ac95d22a53c20d4b22c1fd4310713c4f896a5220e5ec2793d226d584f88a29647c634fc1728a92156c10c22ccb8794cca784c88b4544b97d15347cad8ac94f5bc262468992ac2652d0a518c0c4b11331144f99611e2b422c4495b2562aca51262c6b78630392e44a49f25a092194b1090a2692844a9e2c6628b21352641cc6917d4944689496208f32ca187f1262d44487d10612e588589ae13e56a2a0ee2484698a22a3141c8d310e0ec909720b6ad8da14b1dc0c4cd27e2e469865a4a44c335211262d49d)))
(k 8 27 0x2ba2b66b94330261c6996a0cb4a4c32ae235152da3849093112b2963b9130d318b29644c4797b11a26d292824c5630950b530d3312d0254cb11a8a91f136294909572665ec479314a53f08909f1b449035c894544e8591922943f91326231446956055a2a4fcaa9072c652c3289f34c22d4f2b629430c950c3314908909c2324898d754c1154a4b511e2749692526246432c7722608a8ee4e8954ad270b12e44ac24a908958949968a96f27e4e8a9a5a2424a852c8f23e2969491327a498568650ee3684549d49c27c9b14b0d724c529412a64582747712427429e55c692524a8e10b22d4288a51366284c8d312622a459720e213a4d453d6511a47c898492be3497d2d212a9084996a22a2745a8fe08d2554108b2e41dcc914a13a69956668bd))))
(br 131
(br 117
(k 7 22 0x6bd732daa9a5246454d4f29211a4d5150c522aa589a9212b252ca995d112584899554fc22a9498308a164a087f2641950fea796129252c694b40a53647718a25c4798612a22c6302992a498ca969172234a694111e25cb10931861dc9f13618a24d5b1352a41dcbd)
(k 8 28 0x4a93a2d43c86d14a2a4d31922f44f8c310654cad88b136384a58c104d99a4f422c5595b13e2844189b282948932c214a34c4189b28224cd71922f44e4399820cd2251d09b51c22cc32269086994f13a4751908b16a1142a95b1422524c89f13f23252899a962824e8a917a6c890822c5e88929496941364308452aa116484b50452745949312a26c5591e11d22c3652d2c4484998bd0da5c82343b92b4e4448630de324618b51c22c4528bd13a2549a89b1564ccc505586691e1fd1d25a4a45c89d1291292566c9421532fa6c99f1360ee55895152608668c12522e535050ab22ca30d294cc53c4c8cd2d41b28e96933635656cb8a9647cc086c9812244e85126a30c4da4201dd2b5a4d92522529694f2b64cc5a89d1365884d99238515))
(br 138
(k 6 19 0x13155c9498d09d5a49e85a4c92844a499064a8647cb112958416c0dc9b30449c60a423ac7088915a36c6b877)
(br 137
(k 8 31 0xa9a4232c25424c4a84a9822845a8498fe1125583b9b690899089295291534fc3044d1292e42e5251473144a56516208e9251625854b2ae53c8f88314a14a908908ee32c8b14b5e45484a53923c55c73045a5296824c909164949a94360c2e53f08f51c1dc55c90a3e51c3345c8972ba9f96508d24c14a9297a272548991294b411a90ac2558468a928665cc28c516a5c4ac96514253cab92923a2955b028249a722f4a396123aa5a562ca62cb58ab12552c468990434a450c9f9713022a51f23a4acadaa611e939b225249c49468d6536432c9f0862524848f8c62564986d1212541cc4992d2c4648c513636c5a93a11e152182468c90fa264528b52ac4e8a99624a432d2713e2546d89b4642544fc8b08608d52c4c54724c3146f17224a484a912e27c18a969212f4274db0c526ceb)
(br 159
(k 1 0 0x0)
(br 107
(k 1 0 0x0)
(br 149
(k 7 24 0x5590632c5a8991165645843051d3644a49d12613a2a5251612a69383e89d142528419621574a4c915a04587f2ac8d3145e849c6113a1fc6089315a1c4cd04b8a117a3e8c90832c4568a913a264a797205591a274568bd1322c55716f20c5a96914225c398b928249493813a664b49b3943b8d3)
(br 92
(k 5 20 0x58931364ab89b18a5a4668490cd18a1e46c9552868e88eab623e99872a42304558db1a63ac3b935)
(br 142
(k 7 32 0x53c4e5532de30c3989b0d94b49886cac65846087099a18c698eb1310ab5ad570e52a6938264cb4cc364390f2554196284b796119a3049e9ca268a50612ae1966c8791d6284ad9334a45682624791f3946c9331a6498b08a11b65bca58d31d64cc7f0ee1ca2952116f2c444943)
(k 8 41 0x38413e708db112504b51365a4ab88f1b22348c88c88b32423c7302acb084114a2b49e94323ea79ca5e8b29191524e44681f49d0349ca478a92321325a98b2c260cb69572d247c9c8ab2b64d5411414b4125504e55644644d8790fa4b45a8a512a5849498a2244f8b11a66584e4e5106284628890fe47ca58db11656c968d92ae2acc10ae9ca0d925272a7255ca59832b65248f89b1a649553266065aa66243287d15a4d446a52594c19972b647cb18b118a24c3f8730c6252324568b14cc4a4459820b13946d12727cb48791b62a49c92525a2f46997d4c44a4770988c249ca98430f21cc268a507d274ad91f1250daa5872a722ae9696916a1ca3f8a912927c6293315a1dc448d90e26682749e8a524a56ce129a4d46496f28e3644686bc8c96f2be1f49896326a728a515227c3f94b11254c3b8db1a6938bd09d33454c7313158449d331532ad211d60d327cc3))))))))))))
(br 105
(br 143
(br 114
(k 1 0 0x0)
(br 138
(k 7 24 0x4d41b20d266956114b484fc9195928e5945a95657cd71472de54cc9a568894f13e0d22de6b96225650c35d5f2c667c3fa3a04d2a6a4898a9e51cc886bafa574909350d748cac8992722c44e93f4044ac12e95972618558950cd54ccb135162968458a1a564cc6696915686899883a3a6d8e1)
(k 8 32 0x2725249e94727e2048393526e2ac274cd1325352d2c625a204ac937302524b19570da0dca189527e54d1d0f2294988b92222ba1561160e225b1603c1186b86e25c4d4c114217d0d16221a6193d292116ac96309705c9166686693a1e4368b50cd4351105aa225349a9492729584dca54c426a86a5a14a17c9c93512a4b44ad1d11265a661411565944f8d94b49b90d24654cbd91d0ab3343168395326e234a3aba21a65865a7e50cab911256294988b94a4384db09fa5a9289a8668a092a32c3c96d13a4446c8b50cd4345493909557435c86a6a2ea98a661cc948db1c2595012162222165ecd713a1ae5c89cae26cc334275112e26543c939302cc866cd736657c5c8b550454ce10e117d4d5a717d1635349fa62216294c3027a359d334e5c4cb98f31a68cc09a530659ca9ada614bc883292858b6af64e4335411635747092d4a4524ae9312ea5a4a9a0215625d3710b10b2944d5310ca254cb13136d21)))
(br 79
(k 8 27 0x4040be8a8e51b255c908a78c359cb793f42c96853a2209310b20c8116a4dc9c9294ac2926193725a444650c316c25c14a5492949ca58932024b48a9390da4dccb06c9962628893a2568684049491532ca594925a4443994321a2d44547f0cb4dc4599a0e6292b084f481182224a11214d44e85293529e6c8938ca5942622aa3699359cb19af12752c3b94f4a44f4930fe16f42cbe894a6a2929e963454316458a9a4288880a4620249d431110caaf81cd532be2dea7a562969f839a5a129216a594126a204a68a511a4446593f2d24048ea1a053ae6c59bb34660c9194320261cb193f2d64aca5a6e26a45486a726b86b92922a4fc9c9310fe53c4c4b9a162324e5a33ac13a58cb098312e24c50b3e304a497f29e2c4b29531295bc1944188923a554229212ca4d44097f24a1f52d2022a4e1)
(br 159
(br 131
(k 8 23 0x8e9552824e4a585884aa52a4894aca142a78a4ad24dc5a9352e611d4552d08717223a8589d16a6c84b5634cc4cc242a593326a5551525a22a6685b5b40d63b84e9b25ec4188b26a12a5a835952264274ab0ab28452c4f35c23a4a4d92924cc6694f21a528584529635f4a09552ca5bc4594726a4344353326e4e4a994325a5ccc30b1a5a8888e92136c26e949111625244a4a5112504ba92112d222aa896a1a2525344a5492da3642243b0755050b12d4d4eb)
(k 8 37 0x254999292e62b4d18a12624f41ac4750d50ca386b9b20ee5585589d25251c4f0d706b1566c8a12624445cccd07e1b293a02222364b586ba029b852c459aea79571410868ee22a4e49692126a21c308be4a43c8b50da20c4a8a113222cd706ba028e8be9611940fc5089923aa49251611aea18409121ae8882829992123a48c2f88712e2541163b86529250c4b8874357f13c444a51014c42925a56f49c12751d011275bc9692523a65c5289699712e4f46c9210ca88872a1a2ad730b7a2265d3710153ccb0808d915222c3b97311253c4a8cf89721ccb24e378a4850a1a758db0b5a4e6145a89711265c9988a8e54f41acd98ab17225c4e95d0fe4cc9499f0fa0e6619351124f4608cd14a2d53713d20cab85292748432d010eb4350b))
(br 167
(br 39
(k 8 32 0x1964545c89d27a5ccae893a5250ca3893a4a2a6152274a98a48862b45384092a305271255cc55836a52216338ee04e98d49caaa162b4528a72ea474559432f6348454454cb42d9f10b58c9199323214e3043483c89d3644a96328e3025592940442c7f035c5ca169488914a274584d92aa18c8c87352c12a809154e49b81ad252459b28a8a52aa254919351b629285a0e1722528390113132c4e8e159419a364b2a2a3844e4b924c20461a1a3943649394b2727581fc758d916a2a4448cd41c3e8650e635c4e8930b64f4a581dcd7434a38869560ee4dd5310748c6d86ca5615a1b4ba8711321f49a9c232d2d)
(br 47
(k 7 30 0xa10a72c654c5697b4742528a93727a2754b03fa5a668b50c34e42d931172252296859d629620e7585b1566c85250b1153ac41cd926ed183f86e20ea18db2ae1b21dd01129384528438368eb0e6294ae9392862d46c92d0c636ca749c13a3b90138619c3981b05e54cc99372ca2ac9497b21a6dccb94b25a23a3347094b10e55c7f16a1311dc6ca720dc6d96f14a9584081b42d93a46450a4e18c1b94b16a658e5)
(k 8 30 0x22a558950d24b472853a4e053a1640425919182255272a618c3285393a2162199f1b65ecc990d15632c968ee21a4046c87711542c8b1273ac29d230890eb29c8089d08b364c1877216838c494b2ba58cc08a5075b2ab28950ab1291c2b294330248c9292b21a8a87088a4c41ae86a8221a6184351514b1dc3997f2625881a90d1563aca497f5bc384558d71d64c4618c20eb4a48d10d5a41d6838a711ab985cd291d69c8948873021f49b87913952c4e4a516a48cd908a9d6a384652d22a9e8285350eb22aa494729a5048e92527a4c4b18cd256858709b622a1568e8cd1c280896aae3947f)))
(br 175
(k 8 25 0x23a04b41ccd0919872ba50c2596f08651d8b2660ecbd84e90d52cd707720e5583b8ab16a5ec728a512a1189b85292a4749988b2461374cd0d262758759b61ae444869012724dc998a52629586b9060eb1a4c31c21274041b91128641c49ca50889562f69092d21a20254c8ea6615698927053a2a5c89d35c0ee939c213941ceb1bc29c385152aa5246d8c116a3ac4cd2109d4949c92d13132ca09371864744b4888a5941604a491d2ae2669c899aca36d0d04e99a454b28b51c22e46d92527230c8e9274f4604998969ae194669372922acb19571d649c9892114a4a819a8e98162c5650d1155244acc316925c908b298121a36c91b3e0a765caa87914a8889cac63ad071271072741dcb926e2ac759b213332c9592714220c538d70d71fc3384e8f224e9c96111d4dc6c8c309d4344acc116a36c70a023945f)
(br 183
(k 8 26 0xa90c14ac9194712d264ab86b888956438970d71cc4acb58a91b642d27085902394a5149474444b9093a224e84a4999ae11d4aca691927a49443a4e4b49c8e536432c868409563943692314a49c6d94e1b228e968b5266011a66474d70d74556d0692e4204a512d3342e452a222569189caa61cd071071532825948e8952aa2ad3321649c919570b67588e9c20b622c2846b2222ac538731061ae619570c123a1cd2b1592ca4742853d2c6494a487310752c8086ba221f441894986112558a72468a84b4b090122a48d6d11a5ccab8a109347488a1a17d25a6b8a5a3a6c86b8950e62ac618b4a561b280a72116204a50535072844351126a4648e84cd074dc9c8932e613941d4724a0a71128891620e6c9233ac7084752b36c7f)
(k 7 22 0x10283896ad62428589710b2d658c6691d2468a883afa2c6454858e60b0a0e50461902254d184b05090222a758930e6859111ca118b0af6096a0e75ae636c4b461d3726655826e358932e6b5a1a26e2ac45a8623a3944dd3321a5cc61a5619a30c3b9731b2394aa97d24258d570d723a418e1)))))))
(br 117
(br 131
(br 150
(k 7 34 0x9f8b126a53ca494b1422b4a3845102654292ca8c52422526682c54f2921c43c88928e204bd8452ea5cca5955604b0b1209d3154d1320b115661ca48934a4a59ae19a88866b362f4315330cd2663045fc4e98a4d45fd895642c56d0b118a334ad93517a2a8264cd30c3043a9352caa084792e26a22c6689d18614eca897222af8ad84da9e4f833444499594168711861545888111229c5085649d37a534668610ea30cc52da6c86b88b0d727515)
(k 8 28 0xea35c53c6094214261850a9628e8a95f0d72e4294a7a6a26623ca78330fe2e4a38ab14e52cafa221ae4d4a912925c27458ae60a1304619494e44e460a3229a554a590d26e4d48593933406b93a1b465c65102478a10591e4da85532a1c45a8a74a41dc99a321cc29e94a2a14d4e57512652c548b93642c6a69530da1c43c9592821dc9f88906b2745595503655d30a5e5292da75c2e9912ce584449390fe70c5599b2aa9994b22a25422d351362c4c508b2ea2d46085a9354fc379632ba11a9c95f13e184628d92f4282a38d909d21629c6c8791395d56f0d944c63caaac630c554a493e1b2af85e8114a536494a7e2528a822d114d521))
(br 134
(k 7 23 0x22c2742a8972b296957133444a48a11331dc61861a162e41dcbd1612cc4b49ca320d74ccaf8771662e456cbd11e22c4b9360d726e25c3ba8e23d7310b44c56423d4b29a2248891913a48c929572724b54f10b141274b39252724dc8997329e668b293e11630d15)
(br 133
(k 8 25 0x2ad2905b13e11a3789d29a61c3fa6225c61853c9b5cc4a4a113129c49894aae07f4554b04a53515221c4a85b1262e4a68a1524c108b13f365210cda9e56cab94b26a304b794759c52c364b34645bd1d2660f222ca48bd18a14a9984591d296568a591223a4a8a11522d44b89494b2744989f97227e60830d4b4645fc5094e9b81669f83787f4a4b98972820bc2785f13f4ccaa8954dccd02a55514a5e8951315943789713a2626688f25253c49d5718a2d4508c112646513)
(br 153
(k 4 12 0x1262345e8c333e63c4b88913a4545395f)
(br 136
(k 7 33 0x1752752d13f04094a1cc369471261724e89f8d74a44b86b9352e64c8b5364908aea5a28493a4a2b25689293614ab68a7ace5845bd490969b25385aaaa36c4484d4d745424a53ca394a4b45c95516a61c5089715a16a8a9861b651c4b9620cd4944e96d2b2584568b10d92e4ae949136a0852c5a9868c8bd)
(k 8 27 0x11a35625a9b8b594b63ccb8a0a9e49cc18a797b1bc5289716a9495309d17f53ca993156c53d9f0b112a24cc1093ae656ca594f1824c4528b527c0ee4f89355c10296abe126a3853c4785529a9496511a4744c88115225c5292124a50862a7e0c5574d5983246584ad9530bdaca9f8a5a3224a4e51d2be0eeab927242141132b29754b44e496ab22a4588928b495928210444961232184288791422b44fca52725c42caca0a522c4086d1d45948d0a50ea204919272b654ca093915a5888c96a2fe949ae0fe49d4736429e6c97209c92d126b289930656c22ca5364a689724e484a38c116a27cbd))))))
(br 114
(br 85
(k 7 28 0x8f1b21a42d8a506f3049085299625c4e8b50a791eb18538a51fc0611fc4e8c153c23c8733408b1fc6c8b5182a78872c62e4af86e16356c6b0a51721946686b1cc1968e90602d99a4d4c483714a4080f2ca1f49091d0cd1d41788315a0b64988d11e29c5c8a118a30453cbd16a4d83f8cd15726c2f41ccbd99664c6ca9e2d44594b11d4cd2b)
(br 102
(k 7 22 0x434958ae94f08f07f62c9991648cb595f2c68f817d4152c858a78ad56c23c16d4f2564d826d4f5c421c13294a9e52c2748f27e094b788e86e0b63995f0811b40e24e86b12e1b44117162c275270a209d116949150e62a46115f30e998a0ada25229e4691d2be989960b617cc1)
(k 8 29 0x11e06923c459191526bccf89e9675bc1424798b49423d5b08f1f43784dabe554cb0cb50c2f52b08f58c16a4a5272be23449c8103ea3a5e8ad1425c4498b10a510e4aca953c29e16c99921294cf93f0be24c294972be26ca0a6211e4f8478fe102474438d91621969892512a24a5a98a13613653c93106194509530a7364c10c132402b49c584a99591270994a4b0a9e55c5b09925c2941f127131324a68c52b29f93312761c25d5f0c9454a599624c9d09f1524fc5887f25653d0d03997b2d62a432895a1a22c25c869962de478a997a57c2a43f8a11625f49a9392de52a3a48432d2913a58c64a3e0ad092a96539432661bc9095f30e48c8b2b615b3646b1421264b84b8be11f4a4b686ca3a21c858931424849390617a12514d1d2a43141626ca3e4e89493132422c22d1f45428251c918932665e94326c53d0d053a1626cc108b04d8de5656f05f53c9994b4acb9)))
(br 108
(br 147
(k 8 25 0x1531831250c52cc60ca51fc39935292a58a999626a35c659252a65ec9894928653d4709f2e41cca708f4cc9e84b89f5bc44cb504b99657cb78d729e2e51503f84b93a888888e61549e889a5a54c8ea56296608a392b0876ac9e9830b529c419331111935bc5396326630c9e91d57c2746f1111fc2e5150e63382c2618d70e69a9592825f45e9ab23a11eb589faa60e6b18c106598a2949d4044941e43f92e504cd89f9672565048312913ec383c93f6aca9827c973049983f88f0764fd630278ce27c4b93f2662d49d0598811044485f2de2b42992b3565ec3286b15254c3b9330b6274478de2c253c8e8c529a2748a92552c1069593f13a23cb913525612b35c6f11e274d798f2c625c3f91308f52c52c52d130b6a78cb1cd0b)
(br 153
(br 57
(k 8 22 0x56454d1109758c8091d29612e85880b6e1ae26a4550125611e8383346f4445b4a50d72e4608c30b12522f68888118211e5c8a915b4d44456356408cac90107e4acbd0a713723c9e9194756f10116f4dc1dcb1a1663c5bd076fca18594d72b64549e8a7202988858a723a40491b3e29a5d49b82ad975043b9572924e42eaa088d0ee444b1b0a16a918a0af64844c53d1694545bd0713d50c444b911123a9a89aa3238696a3e18214a5ad1f0811e44e85599a13c13a558ee30c0deb7a0e18c5f)
(k 8 27 0x8e96310b30c23e618ab4ac4746b05f4c442c8389624c40485996316318b19522d40a532ca5986135172524a19bb504ac888a6e4a49691920e26eb58559654e49594b35c52c3f0c5202202528b94c42c6a086ba6e0868892d2522e425d072962fe279230c522298b1626a5b4b18931822243e8ad1522c4cd89723e2ac4686190252c41cb92468a86b97f07e4dcc796725650ccf8279868582340c2b6a2223e8390b262454d724625cab98f27e3788086ba624649589d2de50c9b8b909e58cac8b157c30c5bc294c34045586f1012b226a564a535c948294d713c1d46d17252c9c89ea2a4b51d22c09894a202af94b25a5945b53708f2d45c93535c35d151013162ac370b79961ac9f94b30ca1861a564589308f17c9482348b13f4dc959232b652d0713742ccd))
(br 159
(br 69
(k 8 27 0x2c4948fe1ac6b8479960fe438550fa5b4cb9314b4548a5131162204658c147444d25047a2219aa596d1821f44f8a9272c18988668812ba8893a0fe44d0113912d41d1f08ea0e294478815ac5bcbe943226294469612a64a444d1d3125590b0a1a164048f86bade2de83866aae30c1b442d135845355310726a5a8838d74a42d49d0b526a4a52d0b7a0252cc186123e3349aa7a29a5044d4cd3024f44a58544442d310a6ac692a4210b23e4c4ab9792be534b69232b25a53529e0a648d2520e4f41ad650ab314ae9720b941c43896b364949884c9661bc50d8714320c444949ae23a20eb1abe216558b099648c3344788319630d1f0d740515)
(k 8 30 0xb9861ab65b4b78cd4d492a424a40be948875642ac8985f58c2fa8a85eae69883351316d4c52d059a2aa489a890a262b4a490b23a9b8898a0a4a5a4ae94d16227c948ad222264a495923a4551f05599a20c8989099642d010b30a932c4f8bd2d64553911122a47c8ea7a11122621c8f94f186454468993345a88a9822162acad14213d2ac598a923c2262262ccab444c50c318c1dc4b0b610230c3b86313ebd88aa0211e418438a94e43e8bd15b23a26e8990b1135842cc9d101314ae92929427c598651422222d8ad2525ec4e9ae14d216584b89592ca35c4b94b2ba2c49294a4a48e855a2a4b56b1fc204172909063562792d08598635c5b15b4dc16c630760fe3594f18a27507))
(br 128
(k 4 9 0x3c93d2b64d49889ea42584a090b)
(br 156
(k 6 15 0x11613e6b89d0ac91e5c93708b13a4b48c8d71cc4b54f0588fe53c5092128e898475415d427c5f14f1ae2cc9a8ab30461a960ca8f931)
(k 8 34 0x58d4f0fa9487f0d2574a99a91325a4af92325a4f46694d26a5b4cf98114a4948c9411432c25bc11e5294141c8a8b325a29c659372ae11ec7a421ae2428595712c50ca796f30c4758b16f12910723c618b88fa55c25a9e26e12d6d0b699a3999f0cb13c23d5f17a2da5c866a4218c2e4a512629cc0a222224b42c294a1611544447a4a67c5bd3714aac82523fa222b45e8a914a5043349089914abc83f9622528e92515f29e5846b8732acb488d07f5f42ad972a62e485a2612d0f2a593d3021f4a69411112964dd291595244b49ea4a15352d130b14648f847c59a524dc8c98111e20c4b51327a5244d57524a9089096322a3344b56f21c52c52d132944842e54b2f427ca695f2f24f48a92b23e4dc2928aade2f296a3a16f116669af0c65049595f12620c2591312d2265e8b941c971151134b531))))))
(br 102
(br 147
(k 8 22 0x29615f1fc3794b115252888872165989b09b25c99899aa624a9f84d91e2e653cc293d256a484d9495bc25cb903b8fe4cc2751116a5349e9351114844851324a42c2cc2cca58fe5ac53d0b2de4cc6b93f10123c9ca522564483589b0fe4ac4456f2662226b90b45426a8a94f2aa494959591154c49c9692824cc6091d27a42cb922c2ba888a186b2424ad1527a2248e80be4aca7aae10d6f28e4849f9690c523c294b52222928a91d40413e94a2608889f0bd6f2be2e64794b2264c4a3aa613a2de18a948951322a48a925242474369352a64f93f42c54c102808a912a4b93125252c85943256999962824442d89b2d25bc959251694549894923a4f52d)
(br 138
(k 8 28 0x1ad290ee2748088884454f52c4693123a2a49089d1111c24c4d8a5a4582cd4b30c4d888845a523391f14f07f29e47c2cd7d25a35d3f07f16c4d83f8e62d4ab11129647d5311f2d64b59f17d5a413f22d11136ab852d4f1366589302546941cbf9672862b48f8b325655c4849a8aba6236667d3d0fe20e948a9a568885b51132c4f49f92b27232d0111111a12a6593613655cc31071074b4890ad13e52c949264b80fe88859986474608e152c2792308f2ac2f9530de47c5550162c13e27a9f95912e8891d2aa594248909265a4b915716f25c9fa162222d24b4a598b54c25a50d115944044b48122261846839a023f8445653362b4d70c3aa64b43f9554c454823c9e89b33647c9f95f445351352ca0a58be4a89095322c58c814445495618b32c8fa3a2de85888845abe41cb94cc0ee24cab902292a585108b53cb28c11494050d)
(br 150
(k 8 25 0x9d18a1c54b0c2384a488122c08f4a4b783f0be54c2d49f2ea4ad4b28257d1111356c4444911151c98844cc524a4e48e87312e51c869492824c4aba7e2565244b93123a2d867c9f83fa9e4e8ae9326145a8e1262304449494f406913e474448512b6204c5091a969e8fe2d416a9bac60fea389b1865250709aa521128e95f484b48c09290d230ca494d18a58cac84984091658c204c516d614274790812b41023a8e64d422cb5045a0e0cc9e8ad30a2649a8b525c5fcad92b30d112424753303fa7e4a41869f89f969504958cb43432c930974c4434b50b638429a9f9494842b6a0a6614f504a69494944f4999131262d4339253151f)
(k 8 24 0x930b99268990126256ca38bf88e95f32c3f89b26e10b4753f11e4b825c9f30457c70ade08b44cdf95758c11e55d291b432c9488f26e54c928b92961854906d13a495111290da44c989412a6524ae89a90b2a62ad3f14a1a1202ab88911e4a49e949222a689d24a8f812ebe8b928e54cbd95b30e57ca59371566953f035d1f534aeae65547091323a26c88a0e055a3e35c4d93128257c89955129524a58cb163444a9a7e23ea39251263b85553f2c641c6b8a6a6208b32d1d1491962922de6590755441cc90ca1d4988e6196c28b50afade8f93509d4444749313750415332d3f42d33))))
(br 84
(k 6 22 0x730aa8e8d710e2029388993a23c44c8112e09d454b9060a2a8f91911524e6d8409134b44d4bd24a2644cccb1c22943050d)
(br 96
(k 8 29 0x1fd1d266554a48952528084daae20253849a962744745e9532ba1946b89aa522750b1392fa4dd310399ae274b509727a8f89f93723e23e9489509489f2fea093142c4fd391372c29a894a968989f93312e274b916f3842fe9493f0aba264049d1021c2a481cca142c2249a96a13f54cbd1492e52712b23a20e558a4a6223a9a89f12635c12e55a9627e948949022028f89f91f24e53c3287f2ae57ca59863844fc9997214249ca7856c9fa9649cc313d21c50d871361426b86b8b524c49d2b15d6049893342d1505652928e5044d8b12669f92b27a204559532ae25c1cc9595314e1fcab9860ba92e89a3e08a8fe4cd3f2ae29c9c953474988c51c2226a588aabe20e4fd4f0d70ad92127a47ca7a529f8ca95626a999372d254cabade49d2d0d72268c8b29350aa67ca389b2f630d0d)
(k 8 26 0x16352d2925a1c4448b123e2841626b87143435c478948d24a84f91f2664c89faae29658d5310d11617cab8a753c2526b92b1254b5270b12741a4ab09912927cc512609d22c86888845a66434d70461161f861aae42c43442d2927c5089326c13a4592718a20c5586ba3e23c8704cc8b4fc4a4c30e655ca591f159434858ab0be1bc35ca5a9e658c48cb9432b69f86b8fe55c8f96d296162868948ab2da6589936c21a49c254a11326184f0c62ac4e92111f58c4f87103e98680832c691561d5111b64b8e1))))))))),
(br 129
(br 138
(br 106
(k 8 24 0x184a10cb2c42bc3f91b28e1ac3787508e30c16c13c8724258c5786d9624d8588b209b4846d1010f61d4b30a19951fc4849193510a1d4b687d26c9f2d406d2d469063244ad07709a2461dca786f2be4d88b11e15e6597b10227c9d0a7992654a484d4c92be8096127a2c45517f24238836c8d8fe1449e87115a1968091a27a4950b14926647c9285249132c599792422041553911a5485a81bc9b0589925792222c4683f9210f64d45a94216a4487510216a4385a89b58c154ad0751625ac9f0379012bc5a9662fa61ad21621d4b9)
(br 136
(k 6 20 0x5b48d0358b30b61fc9697b27d3514e62c4d85a98646c57cb113f1721622d51b34c2d4cb0589725785ac6995b2e54302c4af2e4db08313546cc9)
(br 100
(k 6 18 0x752420964e898a3616246c9199b2864d8a1982182bd85796f32c15a19c8d8cb0ba4cc378891361cc2349d2bc4087f246538a496f42c53cc3)
(k 8 32 0x16107d524578830de21c5a87519a29caf87f11642c3497d2c62b41826c8a595f11e4949e9312fa1e4338af1065549092651c0183904e48cac87b0498ad8860e6918c4a7e4c433a6a00c4c4cd09356414b22c9f0f219c9f8a116a57c4704e1821c85514b2be4cd0b28e3a8b3096242699721332c4989252c622c5697d12642d7106c86089f08f0e49f94b14e4e4b94d42d45688d1fc2d8458a734c1384789626cc30c323e08b08d24a4f4d92e4278710b66041acc31a6214aa87927c27c53ae21bc4c47f08b1861fc92966116478242698a909e1fc4893f1669a8792aa23cad0d91124c42d87f0f624c608d3334126609364085789327e59c9298111e1d4468b0a8e27a918911662e44087f2742e42e4479621d42e86f0d22b44389b16a2046087f36c52c1fd352ee53cb986092d5ac34d2324a17caa8db0de23c2d49e95524a274a78d31525c861afa3351b))))
(br 128
(br 154
(k 8 31 0x2f413d484a10d5342528710961422555d0459129c8354c317a308a7861654224a7a6e2baac8ac8908a2488484912b229c4a81bc8f2f49bac20bd4dc418714442b258c8889f266cc8912c24c96a1370fe16c2483d0e2184ae86d10e1cc07c4f5372d4c30951ec30c670ee26eb08831224e4116a593729c4985293e4fcd913f2aa6085a92127249cb189b15e1dc6596d2cc0fa15452931141364bd15e2cc609392a411f2f43f8b09666c83d0bd61c2cd5d27e2444d89f1963548108b32413e2348b18224ce187b27e16a8599b2725ecb589b1962bcd3)
(br 158
(k 7 20 0x5649196a32c4893109b57c23c8d91a17a6098907f4dc294810d91824e81fd3717a5b498a1615948c8595d0b34c4998c133430c5642c4c14dc4c891ada10a988af1026985a933246246af93714f42cd506a8af5b4a795350c4c4284bd484484a38b30de46c4c850857448d956046542cd4748424248a7231257d69354275592d40aa5e95911a2654117d3645ccaf88f30c504d30b1204504cd08d30527)
(br 174
(k 7 23 0x1592366544e5373125c4579550c92744e5492de584162ac88384d962a388d1b624c3486593a0ee649315043c827c9f97a29c5989d3644c45ad5313a32c598c90f2a684289d14e2c4aa9810f22bc990bd20427449c9c96a53c3687929a1a4c09aa16a354304db126488658af16a1664691b3344c4579612362c4aa826d492aa5aa221274ccbb94b06aa4ea18a9a7210a9891b0d54dd21)
(k 8 31 0x66aa6564a78c12fa4e49196534a1b652d3717d4c448c648b13164cca593f26e5bc335410b14e46993a2426a84e45293112a264a90b326e52ca991b2666686d19230c1aa4cca195f13a5b4368952829c85299115e624ac95f266104b79812161c4b49431aa5e9710a95242a99519a4dc4c96a0939928d89c94929aa994726650caf9372de6089ca0e15351c28ebf97510230c4f9aa52cb197711241c9185aa725c454d312364dd210a091a69aaa14d2da909752b25f4b28d9272b082f4b50bd3645996115e46c4896510a34d11))))
(br 136
(k 8 35 0x478b10d61d5532fa2945691b00d66594e4793f15e1a437823cbd1ec54c631222a64c89e90e594ad87f14a5f48d89e9a62864a8db0af22c5349096127cb50af2cc4f49a89514a4fca389114f27e57c9a8d313e659632362b4908b34dc11e5a89b11656c909863242bc5a94f27e57c3888d0ea5c8a78d324c408eb12333417a8d8cd17227c27d5f19627a9f8b6a9e58c2f52311b27e9881fcad9431725389b8b927c51cd30a72444fccd13f2365a8eb19926ea78529969a84f9432be0bc2f99730a2b4378a1a421dcac9231594f4b088da6232c5c9660a716330c8b2f63ac65a321354c4a1a4e04f67c359470fe32cc396f2325847596b0f20cb50d2720e29ead89aa7e2d66844c8cb14f584ca9754c430c53a66ae8b59650ca4642c4cb1a630c32d3709ba9e57d5b07f2b624e5c96629e4fd3d494d9)
(br 140
(br 108
(k 7 32 0x14d32c34d652c427a4c42f99124a604d08755942954d3121ccbe986246a08a6ac214a594429412345bc598770be54c4398916a4ccaf91f0fe484b894714e22cc09612fa1e42948f2821bc4693a18632c988912fa234a09610a55bd3509f36258c459312c22149a97d0fe234438b32a4498ad0b11024dc3c98116a6082243e86905a124358458de2d4b0847a6a48c5293e1ec328a990226e296908b12821026086729c4c4584812ccbd)
(br 133
(k 6 24 0x32c9d0e65ac4d9432fa24c988b317a1266088d192ae869a4227a534811252a40734dcb52fa58c90865262b48ae8c14ccb084f93735a5ad3514f2da282b18cb2625844289113a478909330b558cd5)
(k 8 29 0x11e2824594e17c3788d0c22644e8872be1222c44788927c4089e9aa0e611e578492c20da4e85793e1624488d06d354908528d50e24c46996117c2957d116204354a908914a27cbd32c11a4f8b115e60816498a7a08a6088124214e5e8658de17a478d51d4152588810b53547589d15927c6988b15a35840892962102608bd26c4f44d89b94e5acb097d1b63ac2248b15a2a4408fe1a9326578b10ea59c4589b0de2de56416a479625fcaf8812f42c4a39aa0b11aa5a8fe9985e853aca4944e9261214f4969372c23543f94106e24c5e8811625984789b11627c699862ba534928d532410227a909632c23aca713d4c4928d54d413a5a93710e1d4498c125a14a9a86091a1966d8274b52642bc9a95a0813044487f2424d4bd141242204758cb3542a45946a97a1d4758d35f40ea4dc4e9594b4565330db5749c8a5126588579920b50b525a3296326653d8b1821ec3b97d0e63545388730d1f)))
(br 88
(k 7 28 0x13f05b34c2a86113a21c3191b11e16a29ccb17227a21cc309f14c648db1022cc4984e9370e22d43f89b98661453cd30c318c4dcbd14146cd90538b5236a789d16636c498bd1aa3685649195310e2cc4e9954f434c5388f0e46d8c9126968658c91aa2e434c9d1dc36c47c6999624c3554b17246cad95e17a29e4fc9c92332c3f8931b620c5791f1aa2cc969520d32d46a8c92462bc8d88108f2a49b494a3933)
(br 68
(k 7 24 0x41c99aa614a5053d0c92aab886513d58442c999615dcc285ea5a1470c92c6d6a6e2bd3501ecd94d4568af07f2f44f8cd30254c4cca9136274a390b23c27a364528cd5b4b19471922bc9695546c75a4227a2f49a8c32665ac8596327e2344c91b19254d271aa594a7959)
(br 100
(k 5 19 0x23e4946a95e26c3581fc4da66264438931962544088b2745988d15f3049a8598ea30c274498c142c27579)
(br 76
(k 7 24 0x1310d91220b534c29cbd0de1846584f96617a8fa9e2a6968d514f27442c77126334274538930be23c65c772e45a4378a727e5785954f0d92f4cd89d16a3f8699271261fc4dcd915929c6a8a097a23e968af0b324e1049d1592053d11b1d648c6989317a2cc5792d1524da4a584a3933)
(br 153
(k 6 24 0xd91822d4a18b90c34d48595f0a747c5b4cb28e48c30ca98cd17a2e49b94a14d29475ae22da1fcaf0a527432c5e9b61b632c618bd25a4d4758b915e47cd50bd4c52127e594ac88d)
(br 144
(br 108
(k 7 23 0x10246ca988328223c30c9f126274284c10c129c3048d9a6214334a19374945484791f08114a1423687313a1e49f0c10fa1e43a986214b914326e4e4a394914e4f4c4887186504929812ee49c4e96a0811669a95313e15a3a8b90fa1c45489a8531535343c94a14a32e49d35104254a090a27a5a84f4a5194839252f413d204a394d2b65bc3f8cd0ca24627cb31d64c5350fa1e46095313a2b45a8855c44d4a08c11522d4cb)
(k 8 28 0x28636c57829d352c64c45e8afb2e6051f1362da8d923296554cd840aa649c14e13d1f14b2bc36d7151c575770a70a74f4a50538af0f2204bd15257cbb89114a66c2b88719a1772829b96113652c578b327cb88669263f85a95323e1026085e9263354d05288f9965bc4d8a70b324cb0a9a2a4568c128e36c5c93a13729cc30a512712326c4287d0ee2544188711e2cc4f8712b62045483faee4e8c31726a8b186115a172669850ee4f4cc87512214a11e5e96a13e4d898aea32c5985e8f219c5049a9a61fc5e5610d311e8d82de599024e89a8bd29a618a0ae21754f4c797b13a46cc59672de204a997124a58449d352b652c8f94335426c535315dc0beb2e1ba6a292a089d3050b))
(k 8 31 0x2e43a8ad29a0a52cc4dc7f0cd49c53d4d0989664e84f95207127cb515b23c65c2cccd2ca5c4489352ea24e3787f2ba1662a43086f0feb48c08ea534294b509aa9e47a1614a49ca704d4a088b27c9f9728f8504b9236194d30eb2bc29e858af16a6585c9b626a1b234ca507f27c5386c8ca1a69382454f0f2214b888f94214c6991b2620fe3b8a742c4698609890b364c08790fa2343895d14a14a40845ab22bc4c51f53c9c9791425e8a685e8cd604a085ea364fc684d315e1815751f0b5236b885991a0b5604a593f0ea4e85649d2362e45ea729e89e8618bd16649d392d26a8a98d526a282a194f1a613ab191b12648c9f93926d251590aca4a598b9196594618d52e2524b094127e2bc609395542442d45ea3e584988ad1a6334608c34b436547)))))))))))
(br 128
(br 108
(br 141
(k 6 24 0x5296d0aa1b4489470c2a4e2349b8a926651c9197d0854c4bd0bd484b09392ea5c447541127216669110992d44a893a2a12a698c1)
(k 8 30 0x4e4614b2aba5593d0fe1f41947b2b62722a97a2d40aa5e94a16f27e5599a02448d2accb4544c5112bc598c326e24227e5588d2824f48891d1350a90fe909115bc98852d2127a57d3708ea426688e93114e24d150ab2cc52ccb22c8581d44a88e893234429565049c8910d2444d313206194a2ac858a12c6244469112b253c8b12a1866992f2822646690211657c6998212f4849d1211a6a980d255854a3a1165397a5644484692a15e8a8790ab2142347512223a15e5e93213d22cc30559865082348f08b474a508b038a6a559410c65a81dcab334214528cb16aa984bcab08b23d0b066a9a4e8c124608b6a5370448c323a2bc1bccb1351dc4a95620c4fd3712626e609a69985789a9962f61e4c30952cc58c69a161d4428c103291e32c448412865249e96a15e8e84f56152c2164f94b25e4fc4796d1662955308f45527))
(br 105
(k 8 27 0xb515d2429489d0ca4e4b291f0b132c444cd0c12349985895e03aa4294926162548caa2a25224ca796f21c32c266334bd9962749897d2b20f43344911d185151332144cc9525212a2a52111f2d41845aa2226648888916558475211529b89a82a4cb03b9965591116a9993711253c4d5730f621c4fa1a11d252579110a11b51b03790a4a48893524253c3f92712a46c8a90211547c1d4b51152c4284c10a15ec4d50b0c093ea582d4ab5940ee3fa360b542d2730c2825a8a915532c555112ca46c8e8af0ab4d499)
(br 102
(k 7 32 0xa494a908852a62745585d32a5eca788911a254c293911e26e4f91f12732c2ac930e62929984a457d212944e54312718c3683288b0fa2848893e26c4a8479262aa3984e90a2acaf0a994aba84e859a521cc3289095e614c112715e4e4469372a42229496a434b28548b78c90da578911662243f85793a30426d0d09d49c5a89893e8a85ec6113a4a41853318215e2acc90d649c3688896a13a548468c12251b)
(br 84
(k 6 21 0x242114328bd2a62bc939651621670cc304a711d5f445849122284908871668d94d13a23c658ab2822044c8a5)
(k 8 33 0x4494230cac826e458a71062ccb8887136908a4a4e564a683aa5236c868b111a608508c1594354a988d24e9c85393732423e9a933192584868b109f2f4b288d1a42cc5889b1dc8889084da664980de4f822c8d272554349825648ea2a2cc4789914a324988bd1564a4af02bc8d304610be885927254254c91625c442d650ca24e8a85896a15e949820fab6860922264478ab2222951b08d91d09397a4a97129a50c3388d95e1948589496a5d48a89112657c9a859d3532642c5e94d25229d0d15347c4d537304478a51162a88e89311a2bc9991b18647c305652720a20e4d529a4442bc609222044a48da16264528f20fa434a98598649363551b0d52444c8a512623c4093715642826c6d8b516227cc115e24c9d08a93a54ca18bd10a5945793507d4a422c6188715e434558b11322942a8bd2d449c8d2be42ccb)))))
(br 133
(br 105
(br 138
(k 7 24 0x24c52c57d492b4b488527c9982057308530c7f09e102378a5afa1941fd1b21a26a14f1bc409265c8a793a23a5481348b12a2a49098114f4a42849f13a5589293d14f4d4c099a13e1d45596a2521562756f14f474cb0d929649c4693527a9785a49f1b21263f84f0934bc5a82052727a16ab485d14952d5912f4ccb10b10b11fc498498de32d47)
(k 8 29 0x16a13cd90a129d4920e13e95898b3e4dc3353d0c313ebf9650b919a2745a9561753045f28e0b517230c6697549d351222523f83fa660fe0fe8e9260c149c539472ba21c4e93715665832d1d63c2e42acd929230c538a929e2d24f94b2caaf86585a93e30c3f8930d92ad2506d1272d4558cb10a5ec488931074ccb493515297855842a5e8c91f04f9422922aa97926186c08d91292a68f84e9535d413e9496a13e6588e897a522d4989471294d44749494b27cab24a27a46cbf91d10e2b43295313d4a4558379722528f84e99a19a4984f95216a17c4186710e49c4f99652a4223a5b44ccb907f2c4b18872b253c32cb511616a6197323e27d0d))
(br 143
(k 1 0 0x0)
(br 108
(br 101
(k 4 10 0x1bc8c91d22a17ca78e62cc4389f)
(br 140
(k 5 20 0xaf9165e9872ea5f45a96b26a2ccbf98f1622746089f28e1bc9794f)
(br 73
(k 5 21 0xb793e17253d43112194af8772b641c8992513a2acc783f26ea584e8de4bc47867)
(k 8 38 0x4cc4cc8f0b613c9a86dcab63c6089d30e14a4f86f0b0a52a785fca7916bd8a69410ee4cc4a54f28e54cad9072264c5630ce4bc4cc8989d26e594ae94729e0b6ae630d492ba53cc38cd2fa57cad8b12564bca3a2a1bc33ade29e57c609411422a4568bd16a334c596f0be13e52c730aa11523c6709f61c1fc7b09f474a988a9534ac4a49d2269388702823fac240849d4b31e2c4cd94129a64c4196730e4c4ad92b28648437a525a48e8958ce4bc2043792f16225660ade2645e9531722ac9b9752cc27ca792b0de1fc438b32524dc8a8ab0ce928a397313a4cc8a8b116a5849488915a16f22cb90d48b924a4c4c7a3a9b95333e24a1843c8230b61cc2f4529731dc3e8712da5c4b08891222545089d08f2c43d8ad25224a2942e8472e40b9205a12fa438a58fe14a5a91514151c1f96b24ea784945a8fe598cd03fa2a608a49254844845cc989ab26e5f4c79562649393328e16c4788d0fe3046f1154bd1b))))
(k 8 26 0x8a8354691651210a7474851311725bca192b1214a45a9352668a982242978348d61023246a95524a4345294b12a5888a952a487713a33424e0f66a88713329246859902584204b913530c558b1454a694109f1923349a88109f292a586ab0221c528c31569081fccd1aa4dc6194917c2d4949332d2554a08c32422ac9b89e99a8d88d8939824cd2f0ab2a4252909151022cc4c8d51562e48d8609522c51d1491629288d84bd1b30c5589914ab29422922be4f97f29e434c796530226c41937045a2a5bc5cd0d2264ac9293138e11cdc99d31e14b13e509736049b89b07e668668de4bc9305ad1d26a535692ba44cc0890a5e464499752a657c4f97a12f182399932e65d44f95f30e1bccb0d50fa32c8f))))
(br 131
(br 117
(k 6 32 0x1564d4a692b09e56ca99471521dc4c92f29e4fc4789f2e44849d15e2c4449552521fc4d8b5049a522524f824d492ca285332f66086693352c3049a9114b42c41c53510e4b4aa87f1362049488d45426c9a9aa1824d519)
(br 105
(k 8 31 0x13a4a43a91d121272594ac88d26a4a4b78b4a668a86d1152d4a784f0932bc22d3f03ba6658854a5a1624a89994a2641334a45291f2745c86d16a2144892d1326684e84887510a5a88b1ac2548f89919a2948c82bcb5434278630da444468771022c48904a96a3f85790616a2241dcb107e13c3f8cd21c2824b4b52fe5a4a9858a922449091923a444868a510a2841f93d1522343b88115a24c9b0948b11fcaf91f25e53c9a89a8b10ea1242d9891521b4978b92a6244b49415648c99b2f6266a5849a3a3169088312121c26c86a5a4fcc111512b11522c2a89d0da5c8851224648894108b4cca68872425d4528a912a54c9693f1322d4359b216f2ac488992f629490929326286b19832fe59ca9827a9e2c417c4aa5e51c13c29eb79472544c90e2e69f813228644a3e2948b1615ec948671624bd3313320c1249b0b10fcc3)
(k 8 29 0x274b08b525a3026484554313f4d5290a9434c10f61926d89904e89f26c5491f1b216c4384748b52c8687b3343246704fcad3348f09b29422c5b4b193326cd504f8fe5886c97a0835ec24c6ca964a4b900ba6a94b23a4d5151124f95922223a234a599a51c998610cd32422ca51321434a4909262f450cb90cd2a4354648a52741ed7b0c12c42c4a596f2f62748e93f24212c3793311e046a2a5c96f11e2743f92613a528a91324b45e9b2047a961163d8630de2444989f2522a44e9b28c95e04790615c8994f13e1acb995f22c9589b30c2b45a8668c92744488d0d62c48c8bd12630cab)))
(br 134
(br 117
(k 6 17 0x47d3913a294a584488b11e9984a96214e8d89b16a266274cd1654b42e45896629226aa38890fe604ae95526626c4e9792c25c49292d45434d19)
(br 105
(k 8 33 0xa58a719630c4e8ab4a4bc9414b44a5390ee1f41625a9711262bcac8cb1826949511f4943c885195244bd86188513eb297529a18247d3511f3345496917220446817cb126a1244585882f9965588f9721623a8af0b530c25a4d8812da23449a2209d2ac5791116a66a66252564af88fa7e0f63f849ac653c1fc9f1860b1524810a94d4578cd1292e413e9184b26a304be86f1725a96945416a99881135334535390cd58c4ccc31721525895929e528658335333045c92929e1265787513e4fc47cb12e65251d)
(k 8 25 0x9947caf2362244d8cb4b45a89f23a222948a51025c45c8b30a91624d44f8932be4748f929304192354c0891272564b0a5a2c494a960c24d4292ca982214184b693f2ca20491048ada6589519226a5dc604c90e646c770999823544b1391613057b08fa6a27c428931965557f0cb1821dc408911c413648ad22d2ac840972192192af96d1724e89a89c9621744987d15e564b28b92a42ccb891b13a2bc2ad8116a3043052915266a2a06057d454bb95d152624ad95e6c4bd88514f47cb2899a922f4a694125244c8e86d2d246919)))
(br 136
(br 117
(k 6 22 0x11547ca79471322ba4692314927e65cafa6624a598998af2825345289f4ac29d1b0d909f455270af2c449d132e4969290fe11f34c5987111a4a49a8a69352e427e9aa4a46c27d270552d4cd0d326c44919)
(br 108
(br 105
(k 8 27 0x2242c95620c4cc4294e0ea9686d1960de4d49896d2c61f45393207d14a4590e156af85a87a1842d44fa2a22a4fcba86b10e1bc3e8830c2224228790c61b44c91a24445458d330da1e4bb87d11220c4393f13e244810ab2c42c5271331dc0a517224433916998990e614e96819cab4544cc6b0da1323d8908ee1332ac96a562c4939862523f82e450d1557c930b5073234428791122443692d24e1fc2ac9914a2c4ad1291721fc4192111249c4949f15a294af0ab0b91dd1b)
(br 141
(k 5 22 0x53ca087512a4a48d19a51c29c7f1622cd6d22a2bcb18710854c49f92b13149c215531272624f52d)
(k 8 26 0x7347c8d534bd88fa6a246b18792ca10a5bc9486716224cb49672c251cb2a3211a2de8c91e27a9fa6653c3f89594f232968a1a4a2320e2234cd96922c9693f1265f4c39730b91bc1c82e48b18c3f8b313e53d5d0ac89a95630cc59632565a49689314e458cb1625b4599470b11fd150908be54c3788f2d6504bd98b1314ac3584593e56c3d899996156968b108b2cc2f51957c4542be4688f93127a1b4379590f21f456a2a6688a96a49422a4aa864a4334630b193357c234ab15f1dc1e8b509e494bd846a7e2662a86d1152c43997215358c38a4222a5989a89a91a5e846855a6a27c5997d1724954108aa523f82f5354b41354ccbd17729e58c9a8ad2522943486113e5aa325781064785b2bc9f857ade11e618ad14e1ac1ac9f0af172958b30670f24fc4f90211e3f8196cd95e29c408b315a2e46187f4a527)))
(br 105
(k 8 34 0x4982e56530a1e4278590c65d5330f64a42149914a21c5ec9f136669552a62d427c5c8731425a42c86310e24c4686f132184b587f102244a704d49e97524a5544389162cbd933172908da24226cc312151c2f61d4249721e4418871362145a86693e1b43f8b7840a864cd29055972468458b526661837a8e8a84d4b504f9868a83990264c8909f19a30c4ac40a2a9389485a93e2526689ea2a51d2d04a4ad1564c49f0b52a630c47d7b1294cc8b1222344386b132294b59371729f844893256578578949166582568a96a5ec3f96d2ca48caf94d2324c4969412ea2a69e96926e51c8f8550c22e49985907f30cb10b911530d1b0558890da8a84cccd0e64992913246c9692713e15a3f83f9362bc0af2acb132c77)
(k 7 33 0x4b4ab4cc1724aca191f102458ad0ee2cc3885b0ce28427ca70c2254448b12660969624cca3a4e658870671726186688b2ac2e4930872142a84789f03693e668b11b657c538fe25264a2a0ab2422948f87713e13e5c9270bea2a3245dc934a49f99a122589610b120c538892a6578b79270ea4ccba8599565a4a092526e54ca695d14a46830c1fd350d61bc6d89914a5a85a9723244688914e2bc5e92126e8d919))))
(br 117
(k 4 11 0x2a4af858a5228249c948b52f62bc589593646a919)
(br 140
(k 6 18 0x9c8659621fcb18932bc495272421625042bd210af1cc428b33061ac3f92712711230442afa15e4988126e5e8939866c89f)
(k 8 32 0x1270a5a4e4b46489314b50c598224af32c618db1565fcc0a4218f2e6578ab3225c4c09a5182c68b14a42bc6689f1625a931049a6aad8c691a19a8e9652d2244bd95f24a2a49f84753f10226452c2b95654c438b919609c9722f456916479290de4bc14a5580e29a9564c4bd0bd5f44e5430a532c5989a96a3040ba8e97208f474390a92c42a5610cd1fc4e899090a6a5945889928254c475394a4af055a7e2e49592913f32c67055890a6e5853516f56c2ac672862e4a99471024a49798615e2e4948c318c4fc55823d35262574af23428e6598309d15c3f8a92422046086f1062e42e4449312d64b44097a1ac32c6707f30c95a4e07f07b2a64bc989652b25e834a8218c2a45e96224e4c8a191a26a1dcbc9212b64bc959414745bc6f2bc73364274139494af14114322d210c66c87f0af2b44384e93e282498559861212c6459822864e5291632351f)))))))))⟩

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

theorem result : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1.H2 := by
  intro c p hlo hhi hc hr hb hs h3 h16
  have h1 : 111 ≤ p := hlo
  have h2 : p ≤ 111 := hhi
  have hp : p = 110 + 1 := by omega
  subst hp
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl | rfl | rfl
  · exact one_case (by decide) closedAll.1 (fact_or (redAt hr) (redAt (p := 118) (hq (119, 0) (by decide)))) (fact_or (fact_or (fact_or (fact_or (fact_or (blueAt hb) (blueAt (p := 108) (hq (109, 1) (by decide)))) (blueAt (p := 105) (hq (106, 1) (by decide)))) (blueAt (p := 129) (hq (130, 1) (by decide)))) (blueAt (p := 132) (hq (133, 1) (by decide)))) (blueAt (p := 135) (hq (136, 1) (by decide)))) hs h3 h16
  · exact one_case (by decide) closedAll.2.1 (fact_or (fact_or (redAt hr) (redAt (p := 116) (hq (117, 0) (by decide)))) (redAt (p := 135) (hq (136, 0) (by decide)))) (fact_or (blueAt hb) (blueAt (p := 118) (hq (119, 1) (by decide)))) hs h3 h16
  · exact one_case (by decide) closedAll.2.2.1 (fact_or (fact_or (redAt hr) (redAt (p := 116) (hq (117, 0) (by decide)))) (redAt (p := 103) (hq (104, 0) (by decide)))) (fact_or (fact_or (blueAt hb) (blueAt (p := 118) (hq (119, 1) (by decide)))) (blueAt (p := 135) (hq (136, 1) (by decide)))) hs h3 h16
  · exact one_case (by decide) closedAll.2.2.2.1 (fact_or (fact_or (redAt hr) (redAt (p := 116) (hq (117, 0) (by decide)))) (redAt (p := 95) (hq (96, 0) (by decide)))) (fact_or (fact_or (fact_or (blueAt hb) (blueAt (p := 118) (hq (119, 1) (by decide)))) (blueAt (p := 135) (hq (136, 1) (by decide)))) (blueAt (p := 103) (hq (104, 1) (by decide)))) hs h3 h16
  · exact one_case (by decide) closedAll.2.2.2.2.1 (fact_or (fact_or (fact_or (redAt hr) (redAt (p := 116) (hq (117, 0) (by decide)))) (redAt (p := 139) (hq (140, 0) (by decide)))) (redAt (p := 91) (hq (92, 0) (by decide)))) (fact_or (fact_or (fact_or (fact_or (blueAt hb) (blueAt (p := 118) (hq (119, 1) (by decide)))) (blueAt (p := 135) (hq (136, 1) (by decide)))) (blueAt (p := 103) (hq (104, 1) (by decide)))) (blueAt (p := 95) (hq (96, 1) (by decide)))) hs h3 h16
  · exact one_case (by decide) closedAll.2.2.2.2.2 (fact_or (fact_or (fact_or (redAt hr) (redAt (p := 116) (hq (117, 0) (by decide)))) (redAt (p := 139) (hq (140, 0) (by decide)))) (redAt (p := 107) (hq (108, 0) (by decide)))) (fact_or (fact_or (fact_or (fact_or (fact_or (blueAt hb) (blueAt (p := 118) (hq (119, 1) (by decide)))) (blueAt (p := 135) (hq (136, 1) (by decide)))) (blueAt (p := 103) (hq (104, 1) (by decide)))) (blueAt (p := 95) (hq (96, 1) (by decide)))) (blueAt (p := 91) (hq (92, 1) (by decide)))) hs h3 h16

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1.H2 :=
  OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2.result
