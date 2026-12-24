import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Branching certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R2.H4.R1.H4.R1.H3.R1.H4.R1.H1.R1.H3.R1.H2`: the innermost unequal reflection pair
is p = 111, the pairs inside p are folded, and the colouring extends one of 2 listed group(s) of fixed cells.

The lane-parallel unit propagation checker on `Nat` bitmasks (`step`, `advance`, `splitLanes`,
`reject3`) and its soundness proof are adapted from the merged `Green14.W_3_15` certificates by
Michael Siebert, from 218 cells and 15 blue terms to 238 cells and 16 blue terms.
The reflection step (`foldM`) reverses every lane.
-/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2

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
    ClosedState 111 238 ((Nat.lor (Nat.shiftLeft 1 110) (Nat.shiftLeft 1 106)), (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.shiftLeft 1 127) (Nat.shiftLeft 1 118)) (Nat.shiftLeft 1 116)) (Nat.shiftLeft 1 112)) (Nat.shiftLeft 1 130))) ∧
    ClosedState 111 238 ((Nat.lor (Nat.lor (Nat.lor (Nat.shiftLeft 1 110) (Nat.shiftLeft 1 136)) (Nat.shiftLeft 1 117)) (Nat.shiftLeft 1 109)), (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.shiftLeft 1 127) (Nat.shiftLeft 1 118)) (Nat.shiftLeft 1 116)) (Nat.shiftLeft 1 112)) (Nat.shiftLeft 1 130)) (Nat.shiftLeft 1 106))) :=
⟨(br 117
(br 131
(br 133
(br 93
(br 99
(k 8 23 0x224952c6102969734cc2189092d37c5e85594b07e8b845d2d25c2664a8bd4f4294c30ab0950e64089086607ca70950a750c6195a0624cc5689334413c688610fa25c3493504f294539690538d24a91524414aa88672d40a6255511be45c5a9152a424c315330a550c3e8c326e3445514309992a9491f0fa37c1f4b51112442d4569a22522529e952111224c30c527a50d151151a230c4a96327e4b4a1ace0432a43e93316e09a062cf9562944d824a961864b8408ce908ba08c95a45c8f08f1ec3f89317a2662a2689520a64fd1113311e6283b8fa2fe1f49b12d14a8f8f203aa5249826d3325e59d2d2421f45fc47ae637c225171292f44fcae97944513)
(br 104
(k 8 24 0x14e6194f0fe4cc1188111a2248a88304737c4b44cd4914920c29cc323c1dc948b21330ab1a48f11a8c8318df1341e44683b8631524a458d4921d790b51f41a43e9590c2a18408690439569f84393a2d4564ad0811344d57d18f45423c418ee51c6fa760a1a5a4844b54b1cc21c6314b4fca4831ac64bca3a3e25a4d4b29150b210e9487f2f41225688903b90e558790fa0e63262391f1224bc1888d27447c4f07737c11c9796a10e3192612613a2b52d26e53c999292862f513)
(br 94
(k 6 15 0x12212a2f88104da665b89695a15a3c91f1622221629496a10e2d425cb71063148f8771261623c859186278499332262dc7f050d4922a47c8125a4a4a709116e29ca9)
(k 8 20 0x13f2ce27eae947047ace26c23c810f612a49a4211e3f84a4952dc484630790310b713c9525c37c24439a42438318df09abd8488a18731561a5210ab224948c113f21c4194e232484254a72c64a43c8711123b8b506648f12916cb513d47c3f92114308747c999370665384a4b51dc4bc909332ae4eca1aba2928a8478af93329d8f09a90e17420c1f59c31855c4337ca909f9bd1be9988929e4dc979652ae2d51306310e20c2d8930e6174c30770b3a6a4548f9551352f21d4a58a732a9692913f2524b521032a5aa390629ec589092925a2982c48f02d8ad23c9525237c224a90e62425382549727e31a660974cc5bc3991e21c4b47f29e10c3b96e1454cc25a99a9651cab9bb10e60c2051f0eec985a8a516e0ab1dc8f13a2925393728e25ea789d8b214e9991525218cab8df30c0b723c97a3214a949792d25f4a38a944d17))))
(br 86
(br 136
(k 7 24 0xf22f44fc4fd3d2e65bcaf9892a2554a19532921551e52124e112538390c225a4fd191210d6618bc8479869798e159156254c495b2de51ca995529e2664f4aea424594910e49c8c92f08218e618a72dc2251f162119154b5)
(br 88
(k 4 8 0x2dd1723e244ac8539162645f4ab)
(br 138
(k 6 18 0x4cc22c4bcb706d1845e8595c42dd891492ac4c9191a229c29c871191952864f4a389313a6652f30c34496a2611e44c4c81dc8b2a62e94325e1e44389329eac85653325e4f5210a922e29cb5)
(k 8 24 0x794849e83c8915245756513a53cc483911211631d1712d2f445c4b429d5931ca39892ca24c5e95d29ea285385ba7a31ca90c6a5a524d1145184514438524c70c729d2d1594f4b28931222b2548a2a9e0c66888903f98114a245212361844857b1715944984094e3445494f112458ab5e434c4599d3222748d89313645c488ab22621c4493217924e185212764dc21d7f07225a10259449a9297890ae22b24c83ca7a2e24491b30c1e42ce63932224c49332f2574a3887236a88b50890b70a534d2d13a2a44c93b1563441dca712e55c1a29784b5595c4c68b1a8a4f41ad3314e5bcaf98e0d35344a93d159484538551a222e27e618d11321845398ebf8484b724c266a296a25e5ccb894f2864fc418872764f449a3e8c8ac8991212b2268a50a28f2308a712214ab28638993126889693a24c1c8529120729e8a3952242274208a71524f4b708f9a2514b891b30621c9eaa22d555))))
(br 72
(k 8 36 0xd101563a92a3486b12627a2c81cc753441d45d0fa2223085585d454165790a130cc70d10e41426191e053a5a18c2091507e24c509130aa30c4798e46c3387f09e34c358772243444aac61a243824c9a9172ac9b13a12f2aa44c9b91723e29c4092727e164c709b22ca696a1112d41a44191312a5594f08730cbd055a2a4c8524c71e42962226188122ea48ab22611e484d108f2544c8790fe21ca51710875642aa52a4230c8a8539366284386998e22a2a9632a430c47c751592425385e92610e448ac98a2643f879152a385a8c52c418a548548de1d4308890f211e3e855a2a07534ca383f29e2aca707512629c5598617a4c85093618a2aa6387f10e264548612942aa1e44c915136444bd2c44548d96a4b8538d112130cdf)
(br 163
(k 8 31 0x459065b4498ab14912c972f45289793a2d4628c11150ee1c4378490a22c4628812dc4ed892a217a2dcc58c523e29440a7e5141863a84ba2e1752d11514e5548f8c10b248535024a425b5790458c12664d452a928884b8b713a1fcb694514a314428c12541811861f4b692e5e8c116e314468a513a2549a8591e41794b48f87f45c890c30a72f49916729e1744999513f25434cab23e29425cc52beac8419be027a9e61858a5e47c1a4851324fc4e85e90e25a608588ba1420ea264588c134c3789513a3c853c7914e4b4c50c35642f4498fe22430cdf1112d4670df2a425a559590c34842acdf0f22a4d1)
(br 84
(k 4 8 0x872d46887f12e29cb18df)
(br 74
(k 7 28 0x6384796e4bc3782dc55a42ac84ca7e18e0c99901a14229c4f0c755c2dcbd04b96e29c378930e61fc4c8590ce314b105598e2747d5548c93503792114e264a98b118a1dc8f94f0b745c2c53712d4fc2dcbd08913a47c478730fe31c4c8a718a1bc40aba1f4752a24f49a91934c25d450c737cb68a505098e688c1)
(k 8 27 0x1424bc49853a7e1bc4688512147c29c6b0bd18c4788c9292d43684c91616a449590873443449093a2425889b1be03e92f31cb527e4b444cc50fe14225cbd11e222438a70f21111265ac3788f14e3a94f18a9085e8c73444e93506388b4841f4bd16b2d42f5110831e4c308b16aa282c88b1321fc4e9621a26f8948638d23144e89496b18e4bc4b063a42c0894a7a0ea37858a2217a9a9a60a10b122c3988518e2f4628525a91e44b53d0b12245a9111a4bc96e11621c2acd11beb680b710a114a114b29c2846f12d4f44d87b1166389d22237ca78ea1b42dcb10c73444c93528aacaaa08f3444087916a37ca5)))))))
(br 139
(br 138
(br 144
(k 7 20 0x5144195215a6995f26e244a395326626eb98b8869a8ec08b4839a6688834b3207365434937524584bc94923e35c4199113e1cc88b121360aa2bca91861525b8c528a4cc514d35044dca489f09b5042ec791624cc628fa28e29e4187d33234c619814d42b6e095309f5e4a08a7b3a62c478a797629e9a85e8bb314314d71692be9784fa6615b51c9a9494dd29)
(br 88
(k 7 24 0xa2a5e46c5253b0d751c5595f296106a09610834acbf831aa616e39831a6e2c68f85b8fe2c69681f4bb4d42da1025d8349aea49412524b4274a113247c548a71be4dc5ea6617a2a57311113a2f42aca115e2a44d8830b21f48f9a612928a2b4488792f44c85e95e2dc61033a8a35c968b726a184c5)
(k 8 28 0xcdac61452822dc628c711e3197b52c2395f1561bca79470204bb2a4d189597a26c558c70fe418a5aea16e8d8a588315e27c538ab1163446389917a51c3f8734b41522dc6294f2bc6b8ab18e1cc3f8a618e21c2bcb718a4ac3794f34c34c34c5d90e9a867c50ac651c9a8a718a0d651cd318e9b8b78d314926a3c94125a6bc8fa6618a1522f4d32be2b46888929e27c4785596a37c6b8538e64cc5e4c75cc948c31671ae17647cafac62bc5585b986296699c136665c445531694ec47c52d2d31434c7d0b74cc4cc9d8a9097296b18bdaa620c5949b0bd34c2f6b28d31fc34d5f040ae234d1f5142dc58cd35045a49591128253c234a94d52f)))
(br 143
(br 105
(k 6 15 0x1651124fcab88c814e3598ebc8a08e251d4b0ee28e628549621bc4e83d894875152628ad0ad2244e84a94eb18528a91422749a929222524418ad17a17a58a562aa4acc1)
(br 129
(k 8 27 0x3b97b35253cbb2c6634488ad2fe25caf9472665742ac294a3976204688c111921c59c770954d45d49f17a969830629762bc9aa5e28a17a96a9626aa08465491195e5211492121dc5089913a2d4608891093155515d2e262448535234928448b10d63145684852f2b659cb6947292504ab93f2664244a9191625d95219528a9793326a184ab94111952c5ed251213142fe9695713263c999252823a98e1352ec4851924a2645089a93e2966083b9522426289291a2d4d7)
(k 8 23 0x5d87758d4b2fa14946455a7617158ca4a56232c18b8a4a1bc88947252296a085b4a2a3229cbf9624d455428a176969091dcb58d718e234afac62c4379472fe4449aaea12929cb1947232066a285da922c6588bd4840c52ed5d1625542d86f10e23c9d9452329782ae232b68578872a4479761c5630fe07f4d4bd0c16bc27d7307b37c2a4579561764b86094e2422429a941212514ab92b27663884858a8a212c196a2324d52f10907b5149585d8a54b488852aaa4954b20c2968c97d13267caa86f1be35cc184654b4246392f2ba18a2e230a6a2322cea2af22a452c8d12d5044d4525194842ec5252129c2ecb68d744533)))
(br 148
(br 137
(k 8 26 0xb10284c551d8109518ab28d315b22451c695142d84f90a1522255526e3023a87725615234c5784a98a18a63aae14234c9d14d5cc18a5787711a0e42595d0ea31c5b97a13e1fcc08a792a2244d98714a4dcb289d11e5d89b87d13623c15eaa8c753c5e47f0bd314b58a3981644a985db3a294554aeae633a614b98d329a554afa8217651c770bd4cc3144f90a908b193344425e19351c4592b4455d18e534698790d72a4a096315d2f49985ea8a11a2f45295517b5ccc50bd2143155714559416aa2b2226468851cb71a622c4c8d116a2a43b89b18e314479652824bca2937225090caa9a2ec2a883029579222594ca95f312a7957266604b585db3aae85ba825c48c8ae94f5b411e14a4a97631c698670de9b8af9ae2ae4bcad94f5152d)
(br 144
(k 8 23 0xa72a618a34cb59692f62f41a6615470732dc751a231c318c316b51430c4d93ea78538c720c1aea796315327c6752d22258862857a8ab8847a6a0c65ec3e9852e2504b48b1a9a282a29350e65fcbb05b93e998a68d4a823529a830d814b44b57119958c505451712be5a4a98d751c13ece9692f4284478651ae18ca9999306186b8969106c88b19832e25a4c29492ba29cafaf2ad851c69b0263cb885d2e64fca099d26a524a9a6e0a99ae62820da52c451c618c5116214750c52741d4bb1a20ea29e6b86910626caf89f176444710c52a427ca08d317b26e27d4f18a2a6a294707530c57c6197613e9996e29e46c999694d555)
(k 7 19 0x4185e92a17c4585318a2846f8b489b8d616495995222314d30aa8ea5b8549ae2664f8508c52ac58c9686b26a12ead84b9064ac2ed4518a4dc998c60bb60c60c9f1cc35c15e5b93e28a629471a63045e92b222a989f8aeabe5549b86b0e65245748315f534d7829e44abaa98c19092924b85d97a266a294105d89d2dc439112aa16e628bd30c554998c318e2dc629092f654c2549d34c17b295454ad2f)))
(br 153
(br 88
(k 7 28 0x4ec4bd4b28e2c2cb88b14e2ac51cd32aa504505490b7604488c117a0c2464c54b4314309112326147056d16d5945fd0326e2f45ab4a2fe554a08aa8c2908350d729211e35c9d4d4122969322a4554c589a9ae6e4d097133a634d28a3a06654a0889119594b197926e2856914954c294a496d26a2a44ca9a1195949f97128229ca692f26e51c698899412dc9a94b5142ecdf)
(k 8 29 0xb74244c9411525249a88316a4642dd4b1a225c5b4ab1862322a46b8971563449a9414841529084fa322444c86928a424ab91117a5b4b28c116a224a71450b698f514bb9472c28995712d55444d691196b42dd3b0975244b44b88d60cae884a9a2064b5411672a45059f13b52c5fca48d734a4fc8ca2213f05b27d970fa2452111927e524c783096923d352ec2325b8889762a4688ad2ae40c508a597a2ac444c70be13a908c30a14fc444b514d2328986f5bc254549ab27e6644b8a1186176899be2c225a2b55b1715242ed4102ecb765d4d2a6292ae85baaa2a413a9a8b748452491197514b1a5e07f25e174b296e6984bc5cc5ba2655d710726145fd9908b5041e4812962f4204a10d716e348a71452a456ca29570de4fc255950ba54d190849ae2ec538a12562557d147574a68a5a6a0bcaaa5749a94129a2f5a7484c5))
(br 76
(k 2 2 0x304b1)
(br 140
(k 7 28 0x4956305ad5b11318a37c3992f38a624b588352d6516d584a484094f2925c4c396b27652cb19575352d2d213b204ba97d2c2444439692ae5250309515756c4b503186a2892ade1862c5352ec1628191335c699530daac23169a9531865cc568cda8a1d4a4a7e18a44cb99630fa54c4e8d316b5b5370c19672fa534bb29254c9b945484314a7)
(br 163
(k 8 23 0x28a69a6e594b694d1494fc418a48d316e27c6b9992b65b4a798b0f29a93b25603ca065d93512a1626994b4b42aa418a116e664b197928a46c9b8698b729627c59cbca0616eb18b38c21dc68a5a2064fc8d93728ab484a93a4482353527e62cb68a0a8a58cab8a10bb4dc6991b1124ec959521a610e484698b72a5250a915d4dc525252da51495aa61a612a959412ce4b4b194f13e57c6b93f0f24ec4b50323684853ca708e5b43888d1214d46f98b212224c3054955484468852e62844e95d256444698892ae534b28c4a4a898b981bc5ea26244698539425485d8d25942ac89145424ab85d8d34ac242a2a0631212e8187910252c5b8348a721c1e4b1242534a0a5a15e9d8484af16e5349d8a725637c3494121261834ca94d4c5)
(k 8 29 0x5bd4b16e0a92f692a7e282a296b0a940c4b896aae1125585953f65c9d841a5e03fa0696820513444c496957c1dc4189f0832a47304fabe25ac184b2d62aca28973122a49d94942425e31a6e22229e5bcb72d65149f8492fa4ec469691525344aada2420ba5b98628225a29e5d88730a5b4aa93b12a52c9ba12234a99252fa65416e1ae2dc2dcbb26e848b10d70de2ec7938a186d99a11135ac2ec58902968aaa9654ca781e55b495710c0a5aa68b885daba56c9b8810b25545892551417658cb888d1422f49b8b11091d448aca0ea378b292516259d8f12d204be94d282c48968b8922908484c795e5cc8195717a4ec5ccab21254816b4fd212e61d49b8cca0630c97ab625e84ade6282a5212128d8a59132be5244246f1624b42b8df11327c61a560978b128aad8a4a5a494b384ea9621cbb0baa06604a291b256b79212e634c18ac18b12da54a6a1a630ca7))))))))
(br 136
(br 99
(br 138
(k 7 21 0x15f30630c9d8930978b25e8b70812ec5582c8ba093164164a483188f106508449ae13e9088115430d2b0552ed950a11592562b4b08aa174a8935312de82e8ad17a468ac949256494a19bd05524e4b49d9572ca545a912b29e644411ae2ed290ad0d6168538d21165a8b387f11e2343789325220c5d85baba2f4958691568484f4348b2225810bca7a29d6d1210892b429c4909e2ec1bc558a71866252d16a2bc1ac690ab42491)
(br 93
(k 7 23 0x27d2f0fe4fca589109f26c969252b223484879053097912998979ae50ca524244c14ca895524252cb693b11a4649a96527a184a192a13e22452d2510650c631490f252c4a95a29c27e50c1c4d72f29992d2aa2429281c49525a8483713e1225a8a714344cab04a55d1262acb9aa21e49f92d0caaba2ac9690927e11d3306148458c94a4a0ad1ccb68ab089294498bd1092553b0472428996e102224234978a52b44f8a70ad23cc3)
(br 177
(k 7 19 0x2a64ed51266584ab8a79674b48193f093524a084aa325b42d44b55f2760965b8af13f4a427e9489130c25e498c618656857d2d14e47ca79032f650c9797a9e88faea11927d4b14329e54d131530a757c568c331247ca794316e9082dc224a52125ed2f1711e44cc5d15a29c3053d30223e48899a2648525)
(k 8 20 0x1422d64f447d5527e25ab9845a4240ca591324c2d48112f2522a68984a49f4f43391218652857c4d9192ee2244186b27c5749eaa612aa194e13e29c848a8897a764f4225432264d5294ac1bc2324fc9aae226a485a50e249c5b98f04f4bc9f05e8a4a76498ab2ca63c24d292422768f98309344c5b4c08691a61c48ca7abfa6609f1560c22c88929c8493b2264bc9587b15e156388b50f22f41a65e9132764945795523e2944489b26a2d4932442ac4a9752ce564898450f21ac5788488492a244529410974cc899261565a855b1e156909ae1674248c9790d6484618908a71fc509130f22dcad))))
(br 129
(br 93
(k 8 29 0x9295926a0f24ec438952da4d4b79650fa66d191336fc1569996217907f2124f4b090e1c4cc895544b28590d2524225690ab4cc5a5352b226d2f13510921cac991162c789e90f3125a4ab91927e55462d352b2ba8589590ce9434bd0913635c5a9334ac2a2aa88d19b23c1ad332ca63c3f87d1792b242455a5e2c45a89b27c66c438d72ae50c87973256bb857549095aba848b126a5a4a18b523256496abe2be424b49892da464bba261869089589e93516a53c479792669d9591794643f90f24a4848994356c5d45a41f4848935e52f12d48424c5327621213eafa562bea493d16a2564bcaa92129e276a487127a9a8a892126a4f48d06b30d47)
(k 7 24 0xc30632324246184f9564d43c93a2423e9432b2254528bd028e2c91659ca492f0fa3169a84593610e4e86932ca193b12625c5a9192c41564e98205aa7a4e87f2be4786186190e1d44f99512a5045586f0a79825889596a26aa382c49f1fc464932d22f48495e28e0b509132c939332765893e22cae92535c56555))
(br 94
(br 132
(k 6 20 0xae89694f043af653c912a6296a4a2a4fc2442447f47c204468d351cb682bc872a64fcaf88b16e2c24b8c229c26ca498218b6849512d44c2684ed490fe2dc9f97d2da54c7909696e254be96d4cc57529)
(k 8 25 0x27e4ac34d330b14bc8f8c315950c4cd270a08a75649999512f2dcbd8a09a61842ce4bd4330c4cc5545da5e29c468b712ab4860a4e2c8d494332a34c4d8fa27ac085394f2f6644d49272ce5552d043cc30d61bc9111a24c5089f19634c938b70b7286304ba93f2d64ac266459a62be968af18606b12e61976ac8a192b1f450ca394b3025e496b121a52c461aaa1a68f8f20618538fa8a94b266a4a6a0c3a7a2669690f5644cc959475244cd270c2b681e463424ca1156164698c34555912a29c3083c98214e8f83c8322665d849a2603c8de22c538650411b4bc92b12a5b5592c45a88a8deaaa51c998bca861e4b68fa18629c5889b1a650c5aa7a0a11a6ae91f2862c53f13316e20c51cd32aa6a46192710a50d2d18335227cb49712ba16cc887127a25a4aa6a27a4b49a95d16a30a4547d60529))
(br 144
(br 101
(k 7 25 0x4a4ac98312a069a8eacabe04394951d6b1a44a54f0932823182449f1ae3c89a9364cc5d96208722c8f98324a34d7b12e49c4681fd470b125216c99897106104ac88d24a29c9f27434caf034abe1422754f14e4cc35c9994754c2ec872dc4a41bd5f24a2dca09590b74cc69a5e0b72749a98608722c9291f2a6574978611861168a93d266568154b71592b44a4bb5c412a5d83c96e1dc568a710223451)
(k 8 36 0x9282c64f9990fe4fcb891525a4f4a18874a45b88124a0fa14d492f2504ac976214488528911842746f09f09d2dca709d102254538ee14a0b253aa61761f4ab0948ab2549294131a5e49e9152922143c88135c294a4855a4e2dc3b9861251592524e8ac93e1025396e2ac4887d23e35c5294204096e4e91616322624c5b9412b25d8c322a22caf03c9022446b89715e1fc3a8ab0b72e24589313657c8f89514e2943095a09721e2924f84f93a0a65d84795e29418d6108b5e422cad09d13e5096e244116a4a825ac18c7d04a96e22c9309521c504ab14e5881e418cc35643b99127a6541c89114a2ac538588d21249491f0ba2bcd3))
(br 97
(k 7 21 0x3885d9094fc5596525a5655104e8874fd3d1595b423d490bb2dc4bc4a46b4d44ed6724e051156285712ce49c4e897a5229d330b515a2849385da562e8a894915626a9f8a52125644652d2aa2845b9275d41f51508712b4f44993516e2bc528ab22c2ec2ed2b14e1ac8a96d1a649c4a45da6a59c77)
(br 105
(k 2 2 0x3793f)
(br 79
(k 8 29 0x10911f2321265d8a5a669a843a4a14b47d9108f9768a845a5226a3188cab226a32a4ea7a15f24cad93323eb18a897b15a2742e8ab10e49c9a9591621334fd2d23e0ca564af93b35253d3d28224e524912aa4552f14b2660fa978c113b2dc8784993b2beb98830bb2d443858a52c98a7856a668989e89516257c6253522a47c5a85ba5e2c6254a79090fa4bd2913d144438ab07d2525648496320c44d33135266424ac93d2c621d492f62ea59d6d51c4a4999472aa4f44d43ea324244f52508126a53cac93d292978b3a2a27a89aa626a25e16e9992a1764d4871491f44589495f2a2848c48d62525a8cb89eabe89aba16a0b1ba25a4999730a2584a4aa22749e8b533a0e24cc7912244c0e29491a26cbb08493a4a51513530432ca107535c14a8489b08a4cc468832a61bc458d7224454b68af2aa2948f8452b426cca8b99764ccb11332269384ccbb29d2b)
(k 8 29 0x8d24c09315e849350f22449e9761bc608a113a464a49270fe53c5389b25429c4996a13b09d21c458af4aca487f1362d47b0a18cb1065244b88913a2a2569132a64f4478a112b3043f9335752f094a7e29cab021d3508f4cc4b8a731e58c950aa5885881121c4c18912b625e6baba5d9272da4b49a895a7a252a994f1624cc9507d2ac2b2a19330ee4b8498fe23c6304386f4ac5a8a396229c4bcab1b452c53cc3a1e4bc9395114a25a4a5332dc0a515a244ad86f26a4a89b2f244d5d25a1fc479412ca54c5b81229a9769992512b4f48a8a112b29e5885b94e2d481))))))))
(br 148
(br 144
(br 104
(k 7 22 0x1522be4e8af26a30cbb0956a44d443caf2f26a4968e2176468551350932a4469960b23e813e579522486591611a3a8850ab2845245da8613a938558a71932a4958af0ab50cca8c324e6385d8c98a72548791f0ea22c25d150695644d49f14321450ca109f49c0e4932f414e6389d09f234958ab2862a4a5)
(br 84
(k 8 28 0x35c5b86588a94743c4e88d0f62144f89529223c4d8a10cb141314af0934ac16423c35a1e5885784993e1a45b97a34c8b1062ec208194932361cc9a89d09f11a23c509432dc4d86d0931a423cbb1620a24a81ccbb21c698af10653821c2e9162ec4f9561ae97827c9316329c588589ae27443c24cd730e2744789b2d61ec9794f31427d1f11f2ac32c831a61812dc2c4cb2924dc4392f23e4ac35d4312634c4184197a5784bca10a727c5585f16e6381acbd10635c5882fa3e2144e9495046f04398a6f8459332925ec399350b76444f8bb10637ca5)
(br 60
(k 8 31 0x8789f22c3f854c284b723e4f86b28615e4786518a5888d25620c26a3e8af07d14253cc507617c4191f0d650cbd08d16219c9588311e1f44d8a61165285e8da1163b815e499161949591f13e4a818a4596e6b8378cb4bc1fc498c20ea22cd30348de4e85b98e16e4ac5888d09692e4f89b11e29424c951ae2741265e92d2e64d4314b731d330b714a2b62dcb122a47c32c930b21266986725635c1bc9d0d731d5f09f25e50c3a87b1372dc9e8612ec2945089f21c4d44acc509f09f674c093d0412849687510a5e850a865244e84ea4e0ea24c2c88326a1bc3589d14a698554bd1b41424f96e23c27c5e8af14a6398628e30cdf)
(br 56
(k 8 23 0x552dc498d310a4ac33883025c8b314698ea18415eac90f3021a44188510f2dcbd0af47c47c574871f42bc12a5e8fa1b44b88511a1161f4439330e6338832ac2bc2f49688f10655a822661f49b057a1e35c2bcbd18e8a822cbd1352bc284b712e4f8df0c506b18a5e86910e2acc30ae9631f4a699527a26aa295f3325641f53f1362dc315412660d2968df2ec31c2849f0c72ac6983796e1be3b84f98652822c1ec6f13e08c34c6b22a50422c5504130cb70c32bc8f8610fa26a14cbb0722949d)
(br 82
(k 6 27 0x50a561743288511a49c3f94323e2bc6b88f10643c3189b0ee254438ab0690721dc4296e049284c513a2ec9a819)
(br 93
(k 3 5 0x4d5332544f8df)
(br 48
(k 6 12 0x24c4e86919635c4185912716e2f4b493d23e4b4951451241f52f0da1731ae5583e9452f41a65e9620c3515430ab162ca834d6b49c32caf0538cb274578c72dca1)
(br 40
(k 6 17 0x19504a8524e8750da124698a48550fe50c418630da4cc07b22ca18af27e4d4a68632dc9d1a64bc6f8d2514628ab)
(br 80
(k 8 26 0x628498959862be49c9f0d724e6ccc79712862544cc932aa34c618832acc70c3126458629731965248f87b05a20c499430752543b87d0fe34d47031c551f4a38d30338971d4a2ab25e84f8cb2c42bc5e89509f31ca28a72dc13c8f8bd196104c893d28a1748d04f90a514090628750a46193a60437c0e44684b1a653829cc7214454b707f1ac6b86398a04e12c950df0f42dc5d16224857822cc51ae558539861866587b08d1164f834c5504a1749308b0b431cb70af1165882ac9527431cdf16429c58c9591531c458cb05515637c930ba1165885396e16e4a85b8a727469)
(k 7 26 0x32c5793d22a63499862504478d70ea275a90ca1487f0da0d724c24caf15650c478b20fa27c9397b28620c5e94f0932ac3986d29c514970591470a46589d0ca1b46b86593eac8658af1ae61ca78d20ab2545383490e20c1646d34c0926286510623c4b92f1361365e9455e424c25a4cc36aaa50cbc8c512626c4f9160eaa08cb09f5142bc531ae5b8df))))))))))
(br 137
(br 71
(k 3 3 0x26e25e5d86f)
(br 149
(k 7 24 0x3145485088d32c419871624cc2a6378c135c27d7714a3445a8548c52f431432ca927a4dcc397755c20cd593d60c35d0f09e952af835d1528a4cc879760bb27c9b06589f0ea2c44e95f093505536745a44f8515092823445a9969789798f5ec18aad96f28e5ccab8772ee57c5288b34c2845289b2825dcb994d13e4bcc7)
(k 8 28 0x304932e22645087725e55424ccb14712a284b703893e1dcbb0bb5ec9394305555d04995d2aea988d0b24bd0f212578a117632c4d98a28e1364f92721e588a39a62a649c1fd770ab1794545094d25a4cc9f2de2ba9788a93d29a2957b1370c54bc5597624ea198e0c72d253c3f87b132a2857a824dc97887a8e2ac8d817a6588b27c52aba1123b8449362c44e831ccb2ec4389513305d22cc5286548aa8ce09318e548a3ada12c2f4d314a41851cc115e2d42a4cb0a931c32c514af26e20c3aac615e878b685eabe5949699d18e5d852a5e25e57d7b055c9f54c96a322e2a192734455c2ae1266295b1164bc3faa650424d6d514c197728649c5d91525a4ccd7)))
(br 151
(br 104
(k 7 22 0x60abe4543a8b52aa4b44e94710e65c578499560a13041fc1c49313a578609561125aaa216a99824c9f23e27455a322a69382ad5f2f40d637947156a18a991911a57c938a917a5646088f10e878275192aa2242954309d234509270933044b88717a28e8a8ab30c23e2549315b1fc4185505517447d470d64cc4fcb8a321591757b1472b2a184684f30cbb)
(br 99
(k 8 27 0x10917f28aa8991185153454a298a594bc97b14558c212a9a9e5349e8ad8bb0934aca0a4a1764ac9298619669858d5d63ca18ce93b2821594ad5129e4f4b594320c4eca8aaa155545330a112567c6195929a6143c9452f250c9ea7e2a24ed191432ba1ac8aa5a13e93863c57d63574699b32324f4bd98325a53cb59431568f85445b26624a3a87d18650c16d270fe286bc92b1255349ba92199494a09652764b4609191192bc294892be1265744192d47c24c752862d4504c195623e2ac929191362d4a19761125fd27143454d7)
(k 8 32 0x32d5d15e12b24cc888f2f24f4aa8a1109454a781f4cb4944c8b51621fc5585a90624a4d8732661962bd191195249f24e50c2bc4984f86b125314ae93363c5759d1332842bc7f14a2125d88f049aa2464a292752435c2bd4733a26c588531324384996a15e13f22a4f59f2ba5d95918226427ccb0874253b12b18a04999627ca48994ac5a9ae4b8998508d72c6a994312651c5d865a1e4248a96e27e14aa09092aca90aa89f28e2546595b2be56458c84aba4f52b24a2acc1a3e0578a9314369491623052b34c4f429525594234608991122743e87128e49c274cb2aa1ac439860de4252d1531631764993f08730c558ae90f2822d44c89f136578831151154acd31412dc4554311f4b454d3314319d23e6454515656c9987f26e53ca09792ca27c2643f8c55745756b14351c27cb712b2869f89fa9a27e96a1206290f5655349c24e378b7524bd)))
(br 88
(br 94
(k 7 17 0x4fc5a5590af54c4cc9f09943c54d3d04f9521043494126626c9399627a29ac89532669a8579414ac20c1d4ab34c28aaa88aa8e68c87841af227c9590e2665d8a28612f25049993f1165249395327ab687d04f8ea4ec3089524e106878992662a653c4d89f24e57ca187529c5085499606f2acd318729a5652b0932ed83)
(k 8 28 0x4992b1be53cb28ab09f29a2dcb496560c8d86124e256a9845aaa1852925c4b289d0d626c9393e4b4368d712a20c4b9431a63145d8df28e2acaab2245427c878b515314e4994309f4cc32d271a62d24184a95613e29c6987d196458a789911f286314a294d64499a8e1555a4bb0b52666449b8872b222d2b0ab266514538b518427cdf4d45aca796d0c255c9392d31a2d4a28959471a6ca9791be5053d043ca7a6aaa88791e454c594309f16a5044d5331322acd709b19627d2710f10e62850d3513d58c318931a68f85a8350354ccbb05ba6a176a28a993527a8786f1452ac4189ea8e2fe51d1f24e27a43c51d1f0e61544d92711e4f8a18cb18a5445b9275353f10f13e1268d8af23e2946f9594aca9))
(br 158
(br 99
(k 5 14 0x27d1f12624e9d88b0de34c8c83592730cbb89396e14ea98a29a14944fd2b)
(br 32
(k 7 22 0x14e14e9a92a494358a2a564ec2c62f58128a50c2a9270c21bc3890e26a16e928f226ade8ae8a783d4d451ca993a34ca19270ba214c685753f24e34ca1977514aa85397a0e2af88da7614e95952152a088791f2862ac2e94f16327c5b85389d18261c4f8d64ec3cada1766f82dc6b0bd28446d432aa6188791923e1865548fac627ea193b0bd1aea9861a5637d59)
(br 94
(k 7 23 0x20c4b49d87512e1e450896b0257ca797951c1e4c30a755424c7f14f1429f89f93e18629c498a90ba6350f12d2ec1a4b50a3926524bd9bf3622acc394f3466cc6995308730ca196b51405522c3ca1e1bc24cb53064b46986b292504a18bb2dc30c8f95518a34ca185d30e1e4ad9a32d6186a792d56427d27)
(br 42
(k 8 23 0xa72924f827d6d11628446c8793f23e5ad972324984993f57c4acd32861765584f8ab8d6618958a49265acac854a765744ed0f54c2249586f2b230c6988d8d723243c930a11d4a189f98a1fc5391f0cc50434c49cb7524ae87b1761846f8ab1863185652b27e3668f88334216e3369fa8e49c4acd315624e618ee29235c5d8b5061284ae89591b1ac698af0a930424cc31471bc32da10ea6a424c6fab21425387f11f3144f15d2da6a4a290f24e50c5153b34221eac8504a947c16a2299613e618a496e43827ca38d32a6534ad84f0a946cd193f2d653d6d0ba11a1c495ab2152a18448f29a92d)
(k 8 19 0x21e314658b523e28aa391b0310c324a3145909f22c57c4514e13eae8ab16a2d613ea390e50c8da7e087a76458d21864948d92752427c2bc9524a29c254b73aa2bade84481a1841285d0f20f42dc6588912a29c2dc871ae0d2608619764e8a99562d5350df23e4ec564c08c12560ba4f85a2ac4ec51d5351450cbb0bb2d424c8789f0d66581ac2dd5d10e4986317616e9289b23250c8dac605a12aa291b10a2d4938ab142a4857d3f03892532a58caf9268786b90e0c63d84997650c46d2b24e28621c958df5142eca18392ac6903484a92656446c7b286a38b5a8a2ac8315334ca9)))))
(br 67
(k 7 28 0x2a46989b11e5e49b8d723e594a692d14220c8c90f22a08a0dc5397632655c8f98125a4ec4194d2c650c5ba8e1525584f99614e31429cb74d429c8f9795241965793212b22cc30c8a565b4ae95f13f23ea196929a1768792d084af29b85bd53256aa88a85b89b5fd492f443d270a937c2542a88489d8b24e8cb12e2863042a88b2bc24c7109f2a412a2d254a764d43f9772be0fea394317a2764681393e43c61976294d1)
(k 8 30 0x17a464a39491534548785acb72a69f8a693a0c724c4e9321269a83b89991a5d8549be14718a5e86d26a15c5b8a513a2ecc303150917631c9f8af106499492be26c5097f0c715e274c326a5352b09d1494fc32ca91790d65e8619332844acd70508a5136a991649c284990c330426cc709947c1dcbb0c337c9f0a508491e5b4931822f4424659552922f45293e052a7852a6a50c6287f0a6212a39331ae1524c86591613e3789b09329c31c31cd714250c9aaa60d12ec1dc9f1963151910913e5245091921e1fc538d117a1bc970c734c47c24cab91f2d64ecb98cb2f659496a124dcd48a994e28447cd129223eb18b9a3253c4248312e34ca195e1a231ca986f136212629a92925949689f15d2a63893511618a54d191a62f45086294e2ba4c95626a13e5389d2fe43c9fa4e25a14e27687a6a6546389baba2ec5550916b4fc425472dc95)))))))
(br 154
(br 140
(br 107
(k 7 19 0xab07711f20ca988f92f2be3054915e32ca902d48711a2bc4c8c118e32c359529d8358f623e4cd2113b10eb989e8b10c64b49f94514a5649987d40c2ac8b09d8d62a64bc55a6614a4c94d11624a43845abe4985a89da66292a18ccae61ec3085aa4a2bc969652dc4bc1f53b27a1ac4ed1f24221c3994d08318c2c4ab2be13f18e9da062664943e8b554c9f)
(k 8 29 0x659162bc5a92f1152649287d11f40c688a718629415e9d9731564dc4cc53046ab2294c593d2de314ab87d16a4849b94b16e13e3192524c23e9d90e5345386298618a4cd031330b75cc6194d5ac4cc9e88d14a1564bcb5079314c08308d656431c4f8b509f204c313d21c3149e92d0a64a8618ab29c2945aa4a0c20d2549a2b8863d3b23e4cca6a8a5d88a8b88b5a061594dcc325a5a440d3f25e52cbb18760c55c184a5302a1abe54c14e5b85298622a4f881a9e27620c35967286c18539031522944a8772ec62ca196a26433a9d8fa10630cd106894f4ed1f1652b297853ade12647c619961810c340d3d4950f))
(br 138
(br 76
(k 6 19 0x17a27c8751caf93b12643c478df0a717a618890932965a8ab05e90e274328a926622ca192b12e29c4d88916a23c6f8ab2c4224c7)
(br 84
(k 7 17 0xb393e0c52f4504872be53d471a619650cb71472ac2c46584511e31c539062665d89997328649c6595334450447cd12a64cca589d332266ac8a9b3a34ca188fa5643d2f1670af314998cf93e16eaf86894318a31c8f23e1164cd4f2a29d84584f8b721eb3834a7a52c978bb1225a8a18b513a22c5b8959261169d92711b4ccd7)
(k 8 28 0xbd05b9212041bc711ae2acb88df564308ac8bd13a4584098e2423e89995314e51c29c7d09d0fac48ac9ae4ac6f9410825884081156724e54c4b849a3e4ac4d95f2c44ac5d93a17aa18d30bd2ac59cb718623c1b4d713d31d4912117a1593146b92b1a41a4930c2504149490fa23c2049d0a70fa30c9f05e95e1c86298e25c4d8ab0cb17429c5d8921e426ea488713a484ac93311e0fa5d88121e35c5392b1be184b10538c322c15e6197a47c4789f18e52c3087d1be17aa0b124886b8b396e134a58a711e234438d310230c6287717631c5591224e22c4989b16e1164f811d271642752f1511c4b505d93e24c908a497a25e618a718f24255850cb58930964b43989f2ec448a70af32c3e8b52a21561fc9d18607f2bd2f0bd4842bc7921cd1)))
(br 144
(k 8 31 0x21ca70bb0bb27a5b8791a61bc4893a5bc53455a664b404897631da90de54a3e14e47d8913330c29c878a934428e3481be5ad812861cca910264cc58d30aa27caf9b91869e9272065641964ea6615268ad20e23e94508b16e528555a923e5e8ac872169048aa65a52f3122acaf9272a42a48b0ab21ca28a716e30c26648854c8b35cc195d14e2dc438aa98647c4cc8d061922b8ab243c2ad3d0698af2f621e32c6baa629c5594517650c8194f2a49984916e30d470fa6289982758312213aa082910235c5555f0d229c6a51f1930e435c4d56443896ae24f44f50f17a2b6c494766451c554bd0fa2ec49c4ccb714e57cb790f564564c515b6246f85da8247c196c38b097a3143154f14a5149396f15f27a8f82cab216e29a658a54cc5d8df2a4b104cc935cc818bd14e2eebd881b2249c61)
(br 180
(k 7 25 0x2ec6b9532442252f04790e35ca9827468887256c5a5e3489ea4e0874bc5b94b2a649ca6ace19f4f53b12f2642ec4493d1562344c8c110e2dc2d14b29c09118c692e20b44688918625c5388b1562dc6385492f1124398a929511251f4b694528e5644a8b1)
(k 8 25 0x8f83b8a8846a662aa35c4f8bb295250a5514c58bd4bc52589063a3e2ec6108f90e9584caa61554bd2723629c1822ec5597d13359c6588d27657c5ea3e2dca99272c24a81ac978af1569288708d2ec5e8952e24b54b06ba4e15e32c418631a624caf93b47c49d031761841a9a92a65884ca1e282628674a98a9881a5e59c5853323e529b914b1a459d3b167605250bb23ea4821d2525e938629472b6524939332da514af93b23e95892a365d44a8b12a452c879512865346a53315753c1a45512547c54d032be24a9d89d86b9531564ad332ea545490d49229784bd2518643d271622ba4a816a9285a922548952a2224628b116e30d1b17a5b53d040d1f2a22063f88197a18a979831520e6538979a6939711062eca18932de4cc30c8d05da3e9e8b72a643d59)))))
(br 132
(br 166
(k 6 15 0xa8811ae244c27c558936645b95927e40ca38c39691862ac3294b1a251496a661765e8494bb2444644fa1e2b6a08d3)
(br 138
(k 8 29 0xc624c1bd1912b4ecc710a126af8912861ae234c50cb18e6994711f11327c4890215258c8993312e2b4a39430a21d4bb0710cb2a49d96a11e244658b530c314549530fe1264c85493e5e82c6bd97a50d2d1710b527c6b94759413e24c469a12c257c4d96525a2f4c72b20bd336569021a4428af0468d62b45e8472a4b19430f251c628d72dc63c2e9562a22d42f55915634c619530e6224b494309b5e463d611962564f8bca5a4642a5252ca4384ec8f8992a45689b28630c21d95274574a383587f23e58c3887d0b193b5c48913b2041e49d54458cb8abe16ab28ae92215a618bd25a50cd11590b89372765fd5118f50cc70ee51d41)
(br 143
(k 7 28 0xad04ca56594a795d29618a9d895ae25e41ca8a714af89109d4b4328ab33213e5e8a8899156244644bd0bd57c674892f232e6dcce95110e2641aae2274a912d60c2ba2350308d19d2a460b265945e8c550415257d0308d564a0892aa256c7f02752d2fe27c499752de4941fd5140ca28b8b2612d4909f2c635ca086297f59d3306128a4ec2ad5912b5446ac5e86f5046b8c7292a183f94914531c2f5411634b424cad2ca18e9288f34c59519)
(k 8 29 0xcb05ba9259463a661dc25c6896315631d3b11918f5453f0931822a47f03197658ca78ad66415a1ac3b89b342654438b760c9d2f62bc286b2a5a5645651315f1672665c5191522beac95156c2862a4a49764888caea2a2a28569a624aae825d254ac24ac199318650c688c195e4ec48a1e12b524a894325aa38574a293b27e524ac92d28651c5448f2ecafa062bea0831824cbb0af0932ec40d2b196b885d8ea34c6b94749424c6d30a2b65c447a1e28a2a4951832ac2ac9598630aa08b70c198e8c98a28e4b49982bc4a8b7156898488f2628a2a56524bd))))
(br 138
(br 104
(k 6 14 0x2242665d9521a44ad4307d6642452d0348912ec569962a21f519063849952a886916a578b497a0d2464c30cb1522bc8c86917a2ac991432ce2ad27)
(k 8 23 0x1591529088f8cb1266b95321e378a296a59c21d2b019657b1e47c5b9521d4558ad16a1269d92d2ca928419453524aca086d13a23c2c8c212b2f22b4bd15e2dc5a8ab13a23cc305c4b75ec4d8bb2961865e8ac92565ca085ea6659c2f5272565442f4b511e4f818a658de30c504658c32f4b3854a56196d085888f1764f8958a7941286c791f56453d2d0bd2764949e9672ba4b5330a92d42f4612ca488a394519647cd08b5256494a095d2a23e89d9252240d354c1fd790d35c4409412c230c44a8a4b42f424cd31862244eaba49430d511452d4478ab2645741a4a1849912358b52a618a578899a62a6a88699321f427c568b51332a62bca18d3264545450b52ec3e85d8d235c4f15d10408a448bb1ae2e85d9131864dd2b14323e2f469a421455445749295e1a4ac89915a4ac5d9331a65498e19617626630ccb03ea9e57a424ec6553d25a59519))
(br 140
(k 8 23 0x5345245914d0fa4fc0e47910e2c44b46914d4841a4cb0d15bd832ece285945253f60c659a918e02dd71294234b427cb14cc31cc50cb1950e51f1331a218e4cc932a613315e4fa7e14a8f8968d23142c296a422785c4348969494fc60cc516e5ac438b16553d12d2423449512527a2661965a88518f49460cc516e2644fc69182345950bb2bc5691f2a42eca785d98627a99ab213d5644c925133714545830bc8721763589996229aa4831b8a1022d45653311a2142a46919635d3d0a51842b47565424da10b194ab285d92a0b2ab22d4bb0fa688a89332ca4b45291218e628c19330bb5252114927a544aca3e32830cad11f31cd3)
(br 144
(k 8 24 0x930698cb2c4534b70792bc638de2865d899aba0ad2ecc31531861dc4389f099a9a5ed470de2bcaf93a33a2dc1225e93f0cb1e45888713a23c6b83c96e378ab14f2bc2aa578b713a2aca09952d2574c331424c1566285495e2b5551332c430cbb0af65cbd95d2be81830d792ba58ca782f4bd89316265dd71a6ac9c1063a6606acbb2a0b2a09432be9680de5ead256c610a913315f5ed5915d6a45652d14d49cca9a22f60af29a488692a43152737a40c968548f29285c55529a162938d32be24c9285898a3e8998bb28654c5094f2c613a698932be25a57c6181930a5d41c995092574a6947314938998bc98a57d030a08bab78378bb18a28e1dd2d2be21c68ab25285e45e8f253c494a91a25054502ec9d0feac87915d5fc588771411435e5451434b4564c51431cc32c830c22b252493159286998bd97d4940de549490962b41bccb17b1fc558c70c54944786134d1f)
(br 88
(k 5 13 0x15e182a48d31ae2945b8ac92a206348891330a495e2ed0314c30849ace12647c99)
(br 147
(k 4 10 0x30c1ae4f854a6634c9d15a0f24c9450d118ab490f)
(br 94
(k 5 13 0x53c5c51f1a251c5d8611360391fc9918618a9984ca861765b877)
(br 74
(k 5 13 0xd11324cc448a3a92584a18ab15926c2653f16e60c1bcd3)
(br 146
(br 105
(k 4 11 0x30447c4883c98a524c715a2dca38870832742a52b)
(k 8 32 0x1451032a41e45a4a59510fe23c8189595e5e45d96b2a4618ab3142a54706925acc854a92594169314693a2544dc9a12ca5e49d0690a918a234818d11862b42893b16a5144f4cc4c8a89451712a455a3e062952ca89f028455655512762ac2e834b722643c8a88c54acd09650e465462862a565acc19bd1a26643c8690b42a42e2629510fe344448c712b27c3a89d15a30da937a6b411839156664b294d10432c5d85798a2d4468fa13a0de628ab15a27c314bb1322925a44c8a115e3e93604ed4505a5d89e2a2d089d8f21042885d8d20bb654d08692ca1e43913a314b70a90d20d24987d1942a43082eca94ac534c706f08c4f8650816841c86904389f2ec5488f13a1bc891560b1af2a886f156284578510d251d990a89525a857932132618bd8c30a94ccb70af344a5032c694932a42947910e1843e98a2b45a8409862aca399929247c4e89f1a2264911452f20ab2ec40d1f2a44c87d04a4f541))
(k 6 16 0x2a28f8608ad2242be899562bc44d4f1511dc21c8107f52447c9f0a88e223e5642ecab1822bc2454314a3f9a20fe32cac9471ae15e3893f1564c82ed3326c15e8f9a60de5b8c3)))))))))))))))
(br 129
(br 107
(br 98
(k 8 28 0xd69d83589513a284529252762b299892ace4d41528c89b2ea2bc9a87512a284b09592e65753d09b87542460c55d3b494a348c276929092ba2ba8f96f2b64cd2b09ea664d4ca96229e47c9c94926a27a3a94326e54c92a5a037a7a8ca4e5c414f4f4aca462c4939392ba5bcad93353409ea9a1d5234950f22614d2ea1ecb395d2765c4a19692729e92531e43c2bd7914a5bcad91f48424c4f51922c4b49c93514f614c8890ac25544854d1095e448d332ae5ac4593d24e50c89a8e03c94d2ec9ca425ac899732c223cb391926a214a589289094d26a4949b96114b5249113a0f24a84ea325785791a13a44c9994526a5cca588b2043885d91215e6085788b0af255091330c713a2bc99a422244a96b2965848495215e4dc4d5211822ec4e5332c25d49b12527251c1ed1f11244ca10792a626cca97f2c517)
(br 93
(br 109
(k 8 33 0x1bc23c52a66b89672c254cab8452421c4a383790e8e94d0ea57447c90a2e57c9d90f13d48c4fcab8714444ec8ba9e0fe4e48f9512764d52d1212864d54908f89da7e4494929e1bcaf93312e2444e96a2664ec525431f424454943222848a189ea6a534ab8892a24e489a6e15247c8d11d08712e1fc4e93729e54ca6aa212ea1843a2213a3e89fa761822a53509aa464dc4d53b2861f44687f23c2863887f1d41fc468ee0a923cc197915a8ba4a13d48c9f899a6a494518a8a86266a9853d334ec49437a6e29eb583aa1e2764cc7d10e2daa68998894742bc56a3e03ba7aba8a307260c5887b0fa1c4b29332d42daa8a1211e5149d93f2c61943894f16a5343e8770f620c5288745d19)
(br 139
(k 6 22 0x1221064687707f15e1dcaa91d2a44d88f2fa4d420490a322c2b38a792a4ec212ad96f0ee20c1f93f18c4d4889475242424b53726a3d96b10e43c254968afa2613957d211522428c84a8ea8f8b593523226d25)
(k 8 28 0x54a7a2563789e89344c3d8a312a23c57a3a43c9c88e8fe1f4ae90913b2a29289b11a524212564a18ad162a38a311e44c44c7f2d60fea985aa1e52442525136888226a392524c9e82754721d21049a1e3189092553c484a3a6e02fabe9d9372b22c490892a9e1f42745698f2fa2a4529212b2594b589343c379132564244dd334642be2829a8a0a7a72c9f83fa728e8a0b2a524ae94f2e248446a3e0ae8a48ea849570de2752b0c259c47d2d26a27e5ac9ca3a29e5893303096126a4e5334f405153c3da7a5649a89327e59c2c4612ae28c4cc7d4641624f5835042544647d4ec2329ea9a0a8abe2a2a6a1251c46499a725049d9351754f53711f0711d44647b1465a82a42a50f146574a49394f4ab93f23e9283e8a90c65649693927624c9589ea8227a4dd3348523)))
(br 143
(k 8 23 0x992a431c7f2ba1d43888d21215a5e4ae90908931c46849d1d46457d4f1094cc2bcb59335dc22457d09304304b30a31f4284b527c57c55c424a33042d4c70772942c4af15a6d84f49a98e2bc3e9951462c4998750994644f88d0db18cbf95d15a4988c93a09f32d210b518292857865933474ae94128a232654b50c14d4424ae8b515f0e24cd1d11a2446307f0fa2845a8772ae638ae9090c64985aca7abe96831c754944186089d11d2c4969250ea23414c7f0cb15e5684a8db31c28c4a9264ca460c22725d41ec8d35644cc70ee0f65a84fafe2ea90815e2946131cba84b1422343b8ce1664e8a592149517)
(br 63
(k 5 23 0x2bca388f1462749f9511324b52328250c89856a3a21c3e962494638a50c72cc6d917)
(br 73
(k 6 21 0x2c44f51d222424c10a589298222ccf8a39668e9210b144427c630358b12be5744a941304a3a462ae31c9fa7618e9b8754cc2662a4c122221c9d8b12844dc9713d28c1bca513d2bc878ad)
(br 99
(k 1 0 0x0)
(br 89
(k 3 6 0x9f1362328b962608b5)
(br 86
(k 5 10 0x791524e490a7a9191123a45c11327c9086712e26c5891727533)
(k 8 34 0x13e13327d1922645c8489f8b526c3c89525a4840592d48f0ce246418690da5445484d8632049c854a6a23a2d49911945c264544834b43040fd511f406f26c9b91321e60aa62564f49503a93e23c911a916a59c3e88caa243c9d0632a25183a813e20d192d53d286624ae92d0f245c488951324dca892b0fa19d3b2425885889f11a2648b8a92842c41424ecb10d24dc6d96a45c870b50db4f48b07d16a3085888e8552c650c2f8772121c44596a4dc46a8e1b623c970378154358532a43087d26e9184f9461ec4748c8a32d427c51aa6132b7895ab6226a384c8a927443962658548a492327e43c1bd210954749b91308e9234f51928e1065496245caf0cb02823589f18cb882d1231453d2a213e6083f09f8c616c4a88f1422a4879130a21e4489b623a4c86d9061828b93b04f8fa5188b90e1061bd472c42a48b0b125c8491224a13a18c4649b2c4a5)))))))))
(br 99
(br 133
(br 143
(k 8 23 0x4f427a93943544b89872de156b194b12e51491a3a45c28e68971099544c496d22e4dc45d451594f4344598ab5241242fa32132a1a5a26e2329e8c21f4624598ad28a1843e9192b2908478a889523a6244988d2ae2ae549192862ccd128a1f452976232475350b38aa3044649195b0ea51c48d591328e9551174d49392f2d41562ccd11762b42cc992a21848b9352ae2d4a2aba05d97111ea48c18bd28ea2a5e604ad96d12f564c48594b3a5a5bca28b3a6e57cad9572b25f42b6a49591265945a8991d446aea176b58b396b5544bcdb19350c0f623d453125acbe96d2ca36cac8752baa8848cbb464654bf88f2de55ca8896a8a8e8ac9672cd09)
(k 7 28 0x25a2ec46436d7f21225c48c438a52122f49d8b52b25d92f2ba0d625ebfa2e1192b42f96625e378438bb2763b8568a69594645e92f5c448c968ea1522b4919222329aa6e48452c9d951266304968752fa48cb59352869e85aa2227a938a2856a4e24cab91118a2f49a8a91562ecb98b32de50c90aaa25eb182cd3d4740fe49c9b9572224cc8b89926a63cb796642547))
(br 136
(k 6 26 0x2562122d45048d06f1964b8a512627ca49652da27a3f87713611c50c8f12b4d49281ad2f1434acaa88f08ea885552b2541564194916a23c5299713614314a97aa24d4b698f2424ad330b52ccbb2ce45c8c927)
(br 98
(k 8 26 0x2ec4ec8f1474ac4d96523e2ac228610ab4b455d8310959c4847d1095aca69351474f52309ea3e4acab94d2ee1bd25092a46a586b12349c47c3e850a4a204488a50a61e450c8f13d25c2a5370a932c494af1231492ad851095842952b057a9e4dc4797923e9089590912b2944a8bb3064ec998bd12b2a4af935083484424ab24c176918b2a1225c9b1512664f4658d60de93a5e0a7afe54d2d27a14a2f6498bb15e5344da4a25aac9272722bac292b28e89823e9186b22626cbb0ce2ac26e91a5620c48d254640ca224831021e42acb315229448854c55a265d8598d623e4b82ca3794d44c8f06326c23c35a6e0be23c5586b14a26c7b1131562242ed19292304af89526a28a8fa662262bcb98752b647c9d8a11361ed8319526e46447d3928e54c9695752c53cb094912d4dc908a115615e2ad1f4bd17)
(br 93
(br 157
(k 5 17 0x232568a516a4b42d5352129b92b1a348c23d1712550c51d1d07e27c97933)
(br 139
(k 7 15 0x16144c9c9352422ca17b57c898afac69c92316b4ccaba3e2fe0f64d4b088f64ca6a6e08eabe8f88fa424d547030ac661c4399f3225943389ba3244d2509b2423a8898b34b426a8f8be955292af92d0ea54ca79132c226d2f)
(br 173
(k 5 22 0x23a5e8632ee5fcb79332be59c9092b3061bca4913232494a695329e1269b8c3)
(br 151
(k 8 26 0x1962d5431254242c87d2721c44753513e1522461f85123c48d4f1514b4425652fe09113c3b8a5196654258530ce12a156548a532a12c872be0b62d450cad11d2a46b14926a2041c9390fe424970919524784890912a4749c92d2aa25c4f53514a344af92627a1ac9f47c24a3889508fa3a549434ac4e424c528659521ac5447113e8f88fa6aa382a45e9591a224c5589f0fa53c5055f3324e495a3e614b084243eaa22a44fa4632ca6891a7a4d48d050d3d25623c918934749b04f92d15a524498a915620d1f2464e44688ea6a25aa78388a1af29283792532c4749b12529ea6a6615a32cb18a92c2106a387725626c9aa4227a23e9289b26627ccd93727251d13)
(k 8 30 0x569b616a0548aa5a87547c3087d2d24e43383f8f22a2998688c610e8ca3a14a2a468a425fc48491a9e26c23a6d91e2ea4d463d872a29b89a89b4b436d130872d650ca788f13536c3a8de24244c3788fa4626c9f13727a4755303b86d9752c68e9212268f828269d1d24251ca495d27227291a3e544bf89aa9e4cc4f86f4f447d2d2ac48c9098623a2ce9c96b2d2504968b399628ab294908d0feae95514525aa78b32fe584a994d09514a24d3713623ea19832268480d6438931662444ba3e26a10e9e95626a4781e4db67c2b89f0de4aca78c32ee54ca69212fe44d25)))))
(br 157
(k 1 0 0x0)
(br 151
(k 8 37 0xa194118436d252ca4e4ac94925a1dc5546d85508e1442b8630a650caf8791090f25643e9493324188111e15a5789507721c329571822f421c6b256a881568e9455e4578438f21a42ad590d14e4608bd4f418c544871322120e44b17a45c5595223a06120c891224b45e8b52569a84f43e899544a58651124d4b292b2be4f8ac9513666943097d2ca5c414c3889e2b21126d8cb10225d430d62f43298322e09f1ad5f256bf8474a0aa24f48488924a0ab21211243aa211235835a2e27a4f82ad5127a8e95a1a2acb2a07d0992b2508af17a3444093712e45c14c3990e1b6af84c93e3f8c116a3a82d85c5092866445c54129e1f4891a26149a89128e4acac93927a4684191d1a212a2985e8d627c928910af294608b504b24a424284911324accf84491a344544a4a8e256a095224a5244c9590c21f53511d44c930ca95e2b4b195909620c5589c91a4ac4aca90ee4d52147c4d927)
(br 143
(br 63
(k 7 22 0x1352ac4193915f27c23a6d95207d474bd0972cc44cad0871b6a586d909156c793711d12a1ac4f4968a8af2524ac9732961f4ca88d21c1f49f16b4248995d11d36c9094f51c34ab585454715a2a5791565d4178afa6e28e3885786332c2558f07927d230ba93911a908991124d41946d921464b686d844a7284830a3a2724cd1316b52c15e54a4a8b8568a8a8e4dca59272ea5fcaf94915f4644652125a42543)
(k 8 27 0x1ec132479b627a5598f2d651c2ac7112e27c266418b51224b44fa6a0b524a5ac259492e221c4a8ab95626448d092a49c92d1c109f4f51913d24a9a91311911d1529a89f2ba4243e899139494db24c57c36ca392627c9296b5fc26422523654204528672c656cb59470e244c30a2e03745c6d86114226a9287916d44c3e8a8a9659cac93d0933448d08e95651c8c91329223c4892d49c23464d3d2a252c2ad7f1422642b55f24ea189395f12a574b292d28e2f4579492b2424469171d45ad21))
(k 2 3 0x2568e923))))))))
(br 87
(br 143
(br 139
(k 8 24 0x3145997948416623d5f38220c4b8a116a3044d4651c1242284b898a494318c22642eca90d58afa8a524a09251fcd11392b41842b4a92da4b4b289f16a4e8af830a9e524b689d2ca1d49693f2968c848c4853523214c4947b2725d8beada1843a95d0a925e2549193f0790722cc348954e44d4b9a5a12a84897a96464c50a926a608a096a3b89a9c11394649696214925a9795b0b351c2596328a48c5152526e5d44247727e2aa8e8d79db33227c5a8c127e8c8af9a92ca554baada505950590c5484164792ca4d42da3c98d27e52d190790fe59c5692327e4bca5ad6304388a10ae98a176c6a4a2644949d0771d48d)
(br 145
(k 7 24 0x1820ee5497f2da1d4af93917a2be13f20cbd1a22ec478ab11c51c9d0c6057424284388ee6284e91a58c2ad1906515a4f4688771494bca085daca9b89ba6a29e58c9e94b0488eeb3879152265251372ce1a4229632ca524a095d11d1c44e93d1392a2968a107d2c44dc99109344234c10b2a6e475190bb494304771374d46708323232c32c710be2356b)
(br 98
(k 6 19 0x7d0a38a94849b8ab2ca5444dc3e85595f2e25949aa9ea48af8ab33652c9b92b2fa595390558ee968908ab1262a93d4bcc483e8f6212b39730212379a12452f3326249c9730f692919)
(br 142
(k 8 28 0xad1765dc3799f26a5b4c490e2c4b989f818428551344504ad27e27c7f0994bc589852562fe548aca7a15225a64cb198927e514c893934e5fcd10ea0fa5898725ec182656b4d45e4b5b2a2d5470b992f2fe2cc5895530a4f49593507b4b4ad96308725a5fc7116aa39711475dcd983350c176a38499524b85045087d0f2438931622a44f8b524a2a89e812c8728a2a22a49a88f0ba4b92d2720c2bb843b2a52d2f14631825423cd12ec3f87d10a2945e8a11062645a8b12ac2ec4390946411c4fd191524d421d430ab28e3f89c93f43c21d2516a2825886f2965dcdb07b0bb4bc5186b0c61d4b89191660feca9831322d477)
(k 8 27 0xdea78588fa61c504930bb5dc608771872d451cdb2a210e38230a5a16a9b89693212e36d250a195f26a2c4b286127a282a299513e5d9832960ad13e9095d162658aa8fa0a357c6897127a4d4caa920348fe2c43a89f57ca794712e4945685d8d150c3ba5a0ad1a20fe65abe9c8a78548ee4f41a21f4bb1a49c9832ac1bc2ed251561f43891a1a22844687128a28a549632561f5510688fe24c3b8ad2564c8564d1132484a18348fa25c418a911a4f49a97a24a608265432d41412ec8714a0e2568ab2fa594b388d13e36c4ac9312b514a3835843a8653c9594712e226468a19065e84884697a548548ee152608b54252f)))))
(br 135
(k 7 24 0xa9272554ac947544a68b8919514499211661374945a92b2b250d35058a6a1bc3f89b98659c9c861a8e16a918bb2a61866d8919a226a97848cbb1235e44bd69272928b39472cc4acb38bb24d3d06185295253c3b92311a4e43a9534944dd470c3464c511125624d5b08f2d25ac4953f2ba4e49a9452da4445e98328e24a484b30f64bd170bb24a2cc4386894750c8b97f1268e85d85da8e4e4318672562749095b2ca2349b8c523289899)
(br 136
(k 6 19 0x564438928f24e46189ea8e19c3b93508494907150ca089b2ec589471474e5510b126a3f860947286bb9174bc28e97a262cc8c89a95f13652d5b11309b2ec93)
(br 145
(k 6 20 0x28a495511562a2a08a39521412c65fcac8c52565da9a1253156512b4e43152d03394929e5152517a4e53d0b3a568e89916229e2a52113718a514c389f2fe58cbb96523a4b55f1374d41473153745c2ed19)
(br 168
(k 5 26 0x95826d0913e32c3f9252d255460a3a24a54976574bb88f3324e4a789593a2c4a493526e264a092d)
(k 8 31 0x26c51c6f075484a089f10e0b344c51cb884949685f30a29a2625a32829966584a498a07b1470f69b9251661c451ca9314a089f36628ebd96f2be908848a91424782356526c18a525652be5b4a68b328251c90afa1392ba4249296f27e4bcb0892aca524c55ac4dc1528993712a628cca425f519020ca998a4b4b0a2656c4c941152524315951362d444cbb2d24bcb145c51c22e3b94f1662545183d8ba60c5e8ab3144656d15b20c5895f4ec59490ab209691345cd798b11959c4646b2ba5548487f2922b69f92508e17cbb36c3154314724c2b25da7a0a69492c2554c19bd0d629a658bd2fa514c510e504a189927aa389f27226cafa560a18d119651c5a9a91865a49ca7a978929091869589b166176ad9890bb5b48c8934741768c92527251c4392f1475cc4dcb12b228e4944f8b10f65645e883136908a319650c8e89327a4ad35))))))
(br 135
(br 79
(k 7 22 0x15f2ee594a294d28e2a23e9352d613a1f51f0bb4742723e91d4ec25c0ee5aa7621cb595124e8c85d93d494a9816a5e4bb62d2f059a324c849cb122c55c3a85ccbb21cb29232a657ca692112e51c8892f276264459b61194fcb594f116232929392562749088d24e8989a89913d224509651262cc6586311a1fcbb89724e51c9091d30c49517)
(br 109
(k 7 29 0x14d08723c9195922e56cb695f2765d8a898642c17654a3a08f484b1079444938224c30b6856a6e09c2b973137674ac85885b25c3b8a323a4787d11720c4ddaf12561c23c8714a5d845c8e91e60c88ace0a6498ad9532c619c3e89513224c608d623a8fa321352eca9951246474889250d64bc3397724e21c7f16a44c5e947)
(br 101
(k 6 19 0x9289c9861d44a8a12be2cc5a8928c325ca38bd0b4a7a9085da222425889915747c23e478f616a2645695123a8c95b)
(br 137
(k 1 1 0x125)
(br 93
(k 8 27 0xba92123a344a992b0b1544928c325e24230cb58d11e44751708b9664bc959252a2628978b524a4dca99171869c8438aca6a60c889870ea4744a9392be26a628d12425542868e8ab96a4449a92111d26e9d89b93523a444c32729e89d9265745456b1114bc2d6979114943228589aa425749c91d22255492a2e27a9191e0ee1f44dc9296a242689732ce1fc618b32463588e8a18f2a38495171474dd5b0b2821d574f4b592326a166afa1617921c5149a96b312554a892142c972ba4951f)
(br 149
(k 1 1 0xc3)
(br 142
(k 5 20 0x18bc8971464849a87924e1345e9170ee1fca88d109730d0b1621d444925)
(k 8 36 0x9d88b05e58cc195f2aa59819c58a3258c4586353ca88572b61ac9387727208ca6a49cb69792c6594b489929a4e44396622cae88314a555172221869288bafe5ac3d88582cc31461a6e2b452a1625c4f5952b657c59d211a261d1924e0ab93a2c5352425842557d14b5b452d3f2ce56cbc89105d53526e5b435a324fd4524e02cd3542c9b8731061d4568b524e8c9650c615c3589925c55d692ba55517061a328889aa720d645d2511915a4e4892d61ec8f11905a93b13a65ca894534657c9f95b17a5fc459872aa4450b26a2c4b313d5749296b24c42c12c4392ea185d48f0f21ac144c530e544aa8d12ba1fc5ea3e54c2425e4b315a1ac4e9591524dc8f8891321ecab96b1a22d43ba8e11e0b31a22d50b4dc59d21031a163584ba862a41bd1f24e21c4c8908ea2ce4493913d4440f290a8e21625cb109910e41862a4a0de3b8930f654ca31254bc48523))))))))
(br 161
(k 1 0 0x0)
(br 97
(k 5 16 0x2421652953716a27c971661664e84ba665bc53d4709e08923c508bd16a51c2f9b621c3594b)
(br 147
(k 5 21 0x21d1d17a57c4c87f0bd1626588e8fa45c4588f96a1628988fa421628893e4ec979230b33149b90b)
(br 139
(br 63
(k 7 30 0x588912322243393f2264dc494294888770ae1ec1f92e20c4d81249288947d6b17519cc1818c559332a64b96b0f660c4d8674645d57d2122124e44d92d24a0fd1327e07e27c750588ea1543592523c2324dc8f91e2aca386359c27c4d90e085af25244391d2aa2fe9988f47c6292513726c3393f22697976264428358a112e5483c8a114a2a44a96711e4bcd110b36c4e88b)
(br 67
(k 6 20 0x8584644a8a109a2943783b106344308ad17a2ccab16242c1ac464830616544689f32e11a568d11521a22587711e44cbb47c4d8db)
(br 79
(k 7 22 0x44c26a08f44d335f4c992f0772328f8a92ec26cb10bb29e9d85891628447caa89d29e424b09492b623c8888b23217c508ad22448426c9692f27217c3b96b44c918830b547c4e8a115a3a84186b12a26a90a8e09d1525d9191664d44a94b242264458a115a4688c91f13ab985d8a923e5545694f26a5e8484275192ecb285f10626c2e84f1131ac458991422b42a4b514f2aa5145a8992ba2b4a4a5e52d25)
(k 8 27 0x1569092f3145892513223a548a114a244568859192d40ab23c7110215c2587b04892ad183311f09223c531110de4484783b1e459cb113b23e594830bda3e35823459c7715655d1f2c2a3847d673064bcb08834cc23c9bab606f464d10b685297d53ca09332b68f84e51f5545885888e1061ac998f669c88830ad6318468b108d2542a8908a611a2397f2cc17f1ac1ac8d47c15c3596642c9995333e53c53d8315b23e1d43dad6166b39570632163152f03b2ad5f0a491953c9aa4a5d88584e51f1375e4a69572825991d0ab4d4889691322a4bd013c3ba9e18c4696b0de1acaa8ab14a4bc3d9572665d8a10be2a45e8b528e6d814a859212b61dcab9b33424d4a98532220fcbe890a4a3069997616a6d85f0b32ac9b))))
(k 8 26 0x2ac07f424489572564f4bb0bb494508a930624a2a4849562125e832d092b44243fabe9786596206f0fa2f45698527a4d465a5e4685e8c12124c89796a08a304294a92da57c568b128e4245a9b60961dc929662be1629a89ab0e2cc6d9254841bc21c518db2d4658c12ee8c86085d9352323b95f122284528b50c624c3f8a915a2f40d65da8e28e2b89aa5a26a5888c9964f52302a4bb28cca87507f2c4cb9732661769e97f18b2b44f42c96626a1a84493217692825c890fe2b45988f162558848498de2c43a9391326085fcc114632c28d094642ec2125da8e2647703b8832ac4d4b32d41525d91926a52c568b12824942c4c127a2645a8cb48c2ee449730d6284a387d16a4f4418390a92c43a8930fe1768c8ad36d1d)))))))))
(br 132
(br 143
(br 99
(br 109
(br 133
(k 6 15 0x698528c2234889121dc988918a1a8ab982f4a74b417329c548b551c990b512a4a48e9491124fc478bd25e304439971d447519)
(br 56
(k 7 19 0x1ac4388315e1f4544950531763a92b18215e4f88d03f1561a4ca8952aa19c3a8911324644f91215e3084689524c5749291525a59c6088f256244b68bb1a63b8025504bb5744f82112223cba92d232528558831222640486529e4c48c9590ea2bc4f87d0991dcb51512ea1fc698812da286ae8af11a49511)
(br 188
(k 7 20 0x2442241acbb294608b52ae03ea186091e106266bf8892a44548b93912251cb98ab15e0ee3f8892344f8469932ae1fcb59260ea23457ca92b2112408bd126244a71392a22a58504780f94abf88c91a17a3b89113e23225a5e09614e3ba520792bc4649315612c418d722a0f25d85294e12a29c8107714a488c20d32bc4686994e16a31a222222945a8912aa29c2248d28e27d4f)
(k 8 27 0x44899114ab326194b58530d635c2644996a55c2ad430ab2f4488449520772947b0a920c0bb1149195220c488990ea1844a8932221dc8f07f27c24c4f9150ea578528a94ac5388d0a70932648b8b515660c234a92e618c8c847a7611729d7f2d628e89835846a8ea1823444c4b2a4558b516717f4fc4994e2e650cc4ad6c78464a18c234c5309514a2565386307d12a2947f32e2ac5a8c10d43042bc9544434c3f8ab2fe14c8995725e4647712315150d6d10614a34ca18a7156156608bf94322a4ec29c8d27e548ae84491ab584487732a4455506707f2ec4188893e25253894a8e18c4ec4b07f654b38750a92ad510a91061d43e8771265ab4a2d82ec8d0730a920d7f2264a44c88c8960bb234610731fc1fc530891d44987709f44420c6311912b4ed5f21c48c1dc55cab11e2289f14e2354f))))
(br 137
(k 8 28 0xd31432ac1060d34bca095632d5d0965ec4799514355c2349f48c2345d09f2044e455c97820a825cc9baba5fccaad61063142254321c5ec21d3911e254b389f44417b15aae9590ab2b25054f0ee97ae2554272454a29375744f8c525e504988772e634d470a90ea498498318ab2ae4dcbc88f2ca2ec499152fa91ada13750cd10c524a0eaa199b13e4b4989412fe5c4aa8874fc4fc55ca393f59cbf89112f4c4aa9431431d4b591142c2ae27255c8925e28eb591126e21c5ad97055ad6b98929262e668959574a190b4a42bc59816c5d9121fcb58b515e5956d08914a2ccc50d34c45ac4788713eaa82acc51d41fc6296b4b451c2245f52f51494a162ea504ab9552a40c2468bb44517)
(br 146
(k 6 19 0xca81964495a3449f15d09f22448d1526ea886592e2ec6286b84c8ee55835cab50c5446b15d1a24b4be8732f61fca293122a55cb296716754487054aa248cb593327634cca84486523457511149314934bc9f87b)
(br 151
(br 138
(k 7 20 0x932764c496941306564b294f12b28e26456a4615a2ec545232fe51c95aba386ad8b38bb27c326d49231aeb5864d5119650cd109316727d3303aa864cc4393b2d655899a2e1262a270c6334c1a22b49f14f48c4ed5d09f1ac43843a8645c8f)
(br 136
(k 6 22 0x1c4569990a7882254bc8ab2241d4912524e4c8856a922f4608a18fe2bc112a196360c6149303595a304d357411e698713525957509195a858b5)
(k 8 28 0xa484c4972f218c9b96503a53c558332923b8acafe18ac18a7a66356918259a60874ac3503557c0e2a88c225652447a86256246256b1899544999172be256988d318a4688b8918775447f14911285812b1dc4685d97a4c4d1926a88ad2764ccc18d113757c3f8a3a16099234258831966994f59c2945786b1022644494f0932ec57cad07748c658ad9832ac5444f8ab20c12e4989906b12e468c515e2ac4f88709360cbf8cb01ad6330646abe074919522463f814abf90e64c2b8a4a8e18ca792350c2ec5c4ad14558c55951252858958959763444780cd2351429e6282354f4c457d4558c18a91a9213158d3b18529e1ac5247550c1d4a0a5215653c4f91710e24cc186b1fc2ec48a162789c85795a252959ab10653c8b84992b27cbf8ab34d5d07f2462461cd0b1a61766289318229e5e89195e2ca4f9434b409b9268cb824ac4f9331526aca395f32a0a924c91a8a13ebf84652b50c558a2a2e34d1d)))
(br 139
(k 6 18 0x1a2185514c526e1744eca517f5e45146b0c54b43f812d231d40a662ad6096aa89ca3a2460b62e912112408628bb2ca5e911)
(br 172
(k 8 26 0xa1a522ea50d4526628a5d53b272252698918fe1291dcc50aba525d4c296d23a3143ba56246276948ae94e23ab68b5af21ac27c7f6ac17c8e8932861fc474afaa2438ae862a52174359430fe54449091a3a8c862a925044dc5c54327e5ac4757f11d4a50b10b23a09310e27c4096b2beae89491a1fca189da16544950ba5047515705394955dbf2761fcaf80beababa858a8ad6464999416545cca78ad23a05f51c9fa164ac6891928257d2d0859372cc498831a64cc958cb34e13e91891a725fcaf947282b383fafa06d15121616495282294538bd272ae8bc9825f44748114352452469072134545650a192ac885d4444b4a29672d62f28e93912b4a55506b1491d4958930c55f42f567077544a79650859236253f2aa26e48d6b11d27c2ec43afe4cc48d3908750c13748d452869d95f1231764686152b29e5acaa9394a448caf94f2765b4959390b2634ba929163524b288d0e2888f208d4ed15)
(k 8 30 0x1370b351c9f9832be4ec6584b5472a24c42cc7330a2be8c8499a22d6445490931eca784455d28a9d885b064fc9508d2ce0e42385529e5f4b899127e60c8aa562762ae09359c952be4450b0f68e807c3b89716653c9baea11a88ac62164b49891114c07f2551d20c44458c8eace9c828ea491913269ca282594759cadaea09c9895f25660c9c9a64cc1634b42353911e2baa78cb292ba8b3ad628e5d49994f5949f8b29475142a4294a715ec18a395f11eab84990b0e22b51148c42c498c605e8ea2443d87129226425a4620c2e86b0f24ccaa91d0c611a6982952360cbf92d22a2a48c93e2460910fa91aba1266896b222474ab1472e64ed4110b246a1929)))))))
(br 107
(br 109
(k 8 23 0xa183f18c3f88d28c2d8949661663c81cc4188b92921c5f4258de1023f85da1e4488d06a2cc1940da4396a5385592a5483d89291a2d4308790fe2246906315221c3888121428c770449522349292627c2862a49589591a494bb14e21c6749313e28c5992d0fe4e84988d3061a4af9192e22aca486b1521ec3e87f14e28c4f8852bc28c27ca18ae94523a5b43b8871664a8fe24c4e84490f0952ec4989d24654857a2e10e1528b91a11a1dc498b513e2052530421c3f8439522343b922051912a188d0fe2445489315e29c99)
(k 8 27 0x6309489d2bc15e49a5e4b4aa91b26650c4b848cbb1965486b0f61764384c8a929d2b14b5ac51c9f89795e5fc9f0871962bc5d848cc51d4a0a920ee1acb50ae8aeada644c294931e594a2955254a08b52fe27c8eabe18a0c6978af0ea0d4ca8610fa2344b88512225e5a854a3a2645695612f15e5d9493063044289714e2ac5a87f44428e9f8a39261e4a486323227cb3163133254314398ad10264c3c89510e2bca90950ab5ad232e6246c18990c53042ec3994e18a3f8bf96a27c52cb31452922a42f97d27e53d1915f4451718315505da463195208a8e9950a20a24389d14e3042343c9812aa1f43f93e246b5827d2b5042a49912b18148d471551572a48d9430bb18c43a5218a3d83195e176504ab0890632049291d0fa1ec6089914e274b50c116a888b328c2fa3144e97657c318235171fc4c8c11172a41568bae627e5a92f12628c6588b93e50d13))
(br 87
(br 109
(k 8 24 0x3f951126254af8791226882443584bd4725a474d129e5dc8b8a896629c7f2561a43b97a1664683f8b32642f4a904f895122688e22be0d624c479772561bc559170f6338b513216c5484991121c3b8b314f2e64649591a11e17d432ae6084f8b52864e81949592a2945e87b1222a4a185491321c17c9304714c19d770d129ca7889b562262a51722222e50c4991323410e358c6071544235192e62f4538910fe14c438ee0a51c41fc9517a5b44448c9252340dcbf95229ca19665d8254b30ba694548a51561ec2648511a23c3889493e4543a89106b24cd3)
(br 139
(k 8 27 0x14715d5ac2e2b582f4b352c9597d0e22443d82e8c60e429ea3a266284a8b32ca515190b596655c4e8a713227c6894a18a0c55ac8729616d4e48a91a132174630bb27c52c77075232275571a2c4814cc51bc1c45cca79470bd55cc523229c8aa462ae358474a3ad6554959190c62d4c196713e2ec3593957c2b62ecb38a70ea554c189115620cb98468ce0c64798a12a23d6d0f624635851c8d44c2ec464b315a2d44c89f23a3457d0c511a4b56b0c5454afaea16b60c2d8631a227c8e88f15a57c2986b16a14a5da5e12334e2947f04a94a25c44c7517a2ac3d84aa5e628a734c4a4468af8e22cc5389d2ca2d48aa220773145d8d11822f45589f0de1ec2952f1ab176174918a75f44380e85f44ca9)
(br 137
(k 6 16 0x52d7b0d128e1dc4397a1a24f846aae2ce3a8568875046151113a10ea18a389932a5c4558874fc244d30bd3144a4b3)
(br 104
(k 7 19 0x6109f2ce5d8ab06125e438a18bd2e625c55887454464a305293e286319471fc51c9195707132c5588712eca81ed571460e2a39370fe2eab989717c54428d2f1822f4770a194a2a24f9661525384bd1911d25a574a295528e4941e4b30fe5ccabb2a25eba98311956423ca314e2a493)
(br 148
(k 7 16 0xc10c52f43887f0cb1265485d8a90fe4f85e8a914e698a5897a8aa1857495ae69f81529d893564d4851c95ae6a584693e34c5657712b18c4ac438de614b305e8ee558ac851aba5cc574d329655c598a753c2f228ca8931352444b5aba29ea58790790e2c293732249523)
(k 8 27 0x3b8ad4bc4993b0a2854aba9784bd3705e114a289507b1e424c872b41dc69045146a797a15a28c9f1434442a41e47f18a16c539a632c5a859cbd11e29c4992330448c990d32cc3891d09d9232e22f4d1945132a88a889510e8e891b062825148d0a750c1fcab18a9f8a582b4a90770bd2b55d342978ae97d282a78b331225e4c9110e2475a913f2e25043d887296b989f89ba762ac4ca321824641dcbb96713e184338469265ccbb19624651c4692d1261dc4393a0ea6984f96a12a08e19c4b91909192a2f4774bc4bc9319627ea096d1834b4af9550f662823421d432ecc18a316a2f41764a92230432cd344447451c932cc48c2a49329d2b))))))
(br 83
(br 101
(k 5 13 0x930a4aea0de9583b28c4f849a9612a2d88789f1ec27c9d48c438b3)
(br 109
(k 8 29 0xea8e88913f48c9484486d0ca1449195f10a1644985f2a44f96a152152519952721dcbd129096a081d48745c252858772944a85a93a12a1065491b29e4e48c88f2aa1d44489f14a3f85e87f2323089190b234224ab10b24425a91868943262858aaafe18444891a7e0ea9292b0a904350d290874e46553328245c2944a88d14618442c8b952598a18949524e8a19932464e44e9410fe1f48b933244bb08d17a11c8584e9124a49c85ea3a0feaa8ab09d1a49289310a27e5aa2219548c2165a90614a948a1a362ac0a65a92d23642d1906713e2349505aa3a4fcca9552b2504a1911236998a18cea1645c8d93a0a920d571292464644f82b24a4cd830890a92ec3e9331222ac4e88d10c498b30b321448c9994325a22e489831a91d4438ab08646c4289d1fc5b11714a4acd31150fa4e45e8ab2321d44f8890fe2444e9230bd42c99)
(k 8 30 0x30a8597f23227ca887f272494889430f623c2b29f8a51a22ac2586118a1fca0859a524acae89ca2e23488842c9b92925a5048897315a2f455d2b29658c3d8ab56449849a720d8464ab11c2ec89054a7e4a4989252725045d97728624c8d92b1cc5642b25d9023145289311b51d670b327c8726616721ca1abe28616c88a460572ccd30a39192924ac2d86f304548892a21d44f89d122294af9231a228e1392342394948c50d291432a42351103b89621c8b8d10f6858b385614a4ac4457514c204234872ccbb0a924c4ac12cb31551bca88931566984452317a2949589915260c2ed670ae27c4995a0de0fe3d8570b321c4988d27e2f45598a4a8a48204bd26e5649485f2aa474b30bd1bc4489110b1d44c850d0b1432b2474b312d60c9293915d4a426457149504870871ec1fc85a221664743b17134c1225d87b10eaf85d8b31231ed2b12b24ca3)))
(br 79
(br 136
(k 7 23 0x5692f32c1754ad5530a4bc919332ee5d96d2f25c4a4822a274772ecdb14612e55aa20ad1e4898db1564a4d303fa925e8a78652441a6448ab16a2545d89d29e608a89792722446091517a2566986093911e5ac919132962443054f0fa2f4b2933252b6829539644559a90b32b48d15115136d25)
(br 90
(k 5 17 0xee204489762c63892b27e20c999131192cc1235447136c2ed6d2be2145e81dcbb28e4a48993f12236c93)
(br 70
(k 6 17 0x117224559630ea1dc21c6b2a2294388b59661825049d0b34944ad150d1068a562f5512660924a9131235b40dc5b48f4e428a244d157c1ac3b8fa1029284e96612625c8bad65d86884092f1564489d4641d4ad)
(k 8 30 0x30a4493323254459c0fc59a322444cca9163166d59132ec51c931475ec2cc6311353c4288b9a61fc25c979960d336c65a56176464a501e52b1a24fc8987f0c66588722e2acad0cb2ae24cbd04395212f2b4cb0de20c4645492925cab8b1956147304188911322944a87d13a1fc419b62141fc6588715615c8a86315a58c9d92b1261d42f97a2325982b85ea2a1fc488a511e2ac55c5e95236c599a651845c3912225424d290ea2242d87124a264224ab1a221c2f51511d2a49783c97910e3445993f2321c46d8895442f46b14a22a4e8ad8a391925221cbf8a312225e4eca90e669c379774ac58c7d11e2a221c388b3a321ecbf8913126888ca920763f8bd27e4e44ac5491912e1fc94b460a959c518872521f46da4a23a48d6d12345c204bf92924a2f4b312925e8997624645c4e92f2b477))))
(k 8 28 0x4a8a388104aa2e599762641c8998ba504948aea222943455916715c10e878de22e3d885b062165152f09525ea48a912f2ac1666d8858328912321523890e12256976286888898f60a336d2312e45c5584753f286444948630f648c4c8ab5b443d572822829794923c2ed1511506d95523c9d94324a48c8c94743c9d08c9b62249d89115255c9b8a5059a7e4945196a2b4af9471372f49192605da2e274558bd1222a4999430e624c5192e44ca5859a7e5649198a1192da4cca495f58cbf9732822cc5185da22554949830f624c2cd4723a2a4a89432b2958558bd222264358ad0812ccd312b22248ccb))))))
(br 107
(br 139
(k 8 26 0x1362ac4198a51c598a3a46102d48530ca584568baa562568a8790772566d8a4a6612b0ee53c918892da214ae9155248e8795cc246a3a6e292a58a4a3229a8983d84e513254ba8990b736c598ad17526c44c8715f52c3147713327c077254569990e226531296a789b8db5244dd150c522a9792b05b8ee2cc898bb1b68ca5a1132244c89b32236ca792f4a412a4a5471b618a9596f2b607b2dc4785aa523140a662ae631eb0894a5a89894a5e246a48a5889a4656c8d92f28e514aa856d1358444c4a47754ca4862a9e18a4daca09556c4ad1329212a44c5daca36c63059ca92ec3a8b518e2266289b0f21ac3d89f20c1523583d9b653826d2b454256304a918e2d4a486b22619c4f9661528c95e2be0fe2d446a524cc2dd3f1364bc2ed4f2f659c4a4a722a52511)
(br 145
(br 109
(k 7 24 0x8628e5784aaa250c9593a28c26cb52ca16e3c8811522a24543e89b5242ecc70af29c4542bcbb14e3f89487144445494a5a25a2d4990bb0772bc349490de23c5a88111a5844c89f13655cc115715629c55d1528e4481029289f2fe234b9b2e5448895f4cc4ac3a90a2ca45519)
(k 8 37 0x5a8a30ad32c4a4b714916e2344295713e14557c28d4d24c1e49d14913328a3189d29a266a9a322325354b04f146558990a329c4dc146af95711a9594145414b55d2b4a4292584a395322a224a789d4bc4bd4d0ba2f2518992ea57cac941252515652a432cb28a4aa22349492b13229d4313f0bb12921e2bc3598f544348851221265497323a55ca488114e2741dc3d8af14e628c10c29764a4750be1bc23a3aa8e0ea288994ac4a49f16e5e4968ab2ca4cc951511022561a44297913e6255f28e1d457d2d24a25e5594d1324a499a6202fa5249895952274378629960fc5a87b15a2dcbc86295659c4c47509f4544c92d29a2051306f09b29258c9593f312564ab94712ac184d88909b314244952ac3f8558f618a0ee2ec8ab124984d91e2ea59c9792b22aaf86293723a4947914707b2ecb294e23244c9f027a8ea68990a1a264dc2bd2b30a53ca6895a7e4b492a5213e5241e5192be444969314ccc7))
(br 164
(k 5 17 0x9795f12f2bea19652825545594716e2a48c94525a4c49b8379372ea504ac96528a4b4af8b71566294d)
(br 136
(k 8 38 0xbb12f12f2b48996714636cb695729e3042ec6f0932bc05da5e164ab87b14632c37b0a1b43c92a204a3885282304459a911a3a97d07b182ba89116a1122b44d89329e8a88a8b527d2b0bb59453c51c4d8ab4a4428912822b4b393f23aaa851d2b4b42cc558ad16a53c4696522a9985d8a1a5e6549f93309726c9488315692836c45a562cd0f0952661124f96e2265b44d94123a54451d3318e3f89482da662ec608ab16e51ca71151462bc3f8ab27e26c488ad1962cd1b)
(br 142
(k 7 23 0x2a29f88f13625c51899116254495291b622aab95f15651c4288d94e50c9992d13e31c24c224b98c72be548a31662b45a85495e1d457cbb09f32c5652f0bb13627d7b14708b32c6389f96628e4f89794b26629c4f96a17632c5a95ea882bcdb10e4544c93311229665a8622a9685d8db4652b)
(br 150
(k 5 16 0x948772b62b44f96512f4549b8a70fe26c44cc529e22c59947)
(br 151
(k 8 27 0xc511301f8973146d89929a2ac43c8c91518ab29524985496a2b42248a95f0a65fc5689b2ce584a791926e3145d96e09b95209924d1315aab98e2262a22dd2927ca184688992b24c3b9571564642ac2a5452ba1d48c9790ee594c50c51254acc70c5454254ad1650a93149d0c7264164b50db136254b705b93a3151b08aa564f95e0c52a416f28a5d4be8a093f0be57c632a40dca312963c8c88724c544810ea1444c8b514b18e53c288b52861d51515f12a56a5618eb283a95e2f620caf8a327c43cb72366582d4db13243c9c8c129a54c498cb12a4fc850b0a7e1b6b899728626ca891929e54d33)
(k 8 29 0x4943157315215e36c1c55111e2d292862a1e2265198316d11e43c9cab221ea594f282ab85db3a0ce9554ac87aae64cad94f28aaf852c899152f260c538b555c4ad4f176314296abaa6988515574fc2bc87afe12b24a49a6e0a595289b02226194a789b18e5649b94753410f2bcdb15351c4d8b516627d6b08986f2a4cb8992b22245a8c518e53c4daca13a2d44ca8615324c24d5932c2ccb99560db43c4c53f10f0934fcb795711a5ac9ba4a2242bd4713e26ca196e06d9132b25455716a50d2b4cc0b70c6579b63043f88d1362a42dcb318a4fd1b))))))))
(br 135
(br 133
(k 7 26 0x4ec2dc618bb2f4b696b29a2cea3853973514b88792964fcab9530b747417a255170604471192d4b30ba53c448c512a5448b96b2baa98a5a7e23a6888d8b30d625c5198622e47a6e23aac829cb995752caa93b28a5944494f12e644c191b1375ad2916748c23d2f04ed1d236a98bd2464bcae853a6210a68a8608d97a1acada626d911)
(br 140
(k 5 12 0x12f12604f25c50d6713f4dc4dd170db25e958c52ec4288baae28636c599172dc564a7)
(br 98
(k 7 32 0x2ba1430a924d2f24a1374a44bd3b17a494a79430a660c1bc972ee12eaf835aa61254a4be8a3286438918919524183bada32caf12322d2b15d1fc1dc4e92514a54cb3ade11b54d5512359406521caf2cc4ac5192f30c126919672b650cb295526e294618b329c166a9a8e10e25e8988b2ee57cb58cb2a64dc618b328e4ecaaa7e14e4949193f2dc44c9191e2d62462cc9516e52c948891394ac30c419654bd17)
(br 148
(k 8 21 0xae89b9312aa4a88b1b608f574c30531b4b885d9372241866d8cb12a4c45d9a21a2518688af2d42cc6d8b52564c8689912f55113129c21d1312b0b595e898aca76594928989865ec51d4b098a56af88f16b2269b8a9a9a2624dc61a7e45c544619134bc8d12325e0d44695f2a651c8b88726e1252bcc109f2d425c499b62564483b97a112518254978db2464ecaf13e2eeb29172d626e344cb0832f4bb0cb12b2a64989f2be45c8d94e54825455c8913a6d92f27e24c4fc2a5734dc51d1105493714a5988f2be48cb294e4ec13a6d8b50d628c978a3a2621453a621732cc9897a12a1869786b2aa44ccb0b345cb7)
(k 8 25 0x5e8b70bb28a15250c5e4bd0bb45d1d0af5444193f51c2f52f09ba5e658a191255c4e865aca0a890e4bd3f44456d4f11136c9d91b06591117a30c6d9732da2cd511714ec16652c3ba22564a996d57450d550b391a9c9372ee15e548a708d45d2b13957c0cb1b64fc6188707761c47a5e4dca38a72ec598b695f2d61b6a392f45c51c4996e98829c2344f85e8ee4ec3185395e28e3888f0fe5dd511612dc51cdb2ec8ba460499b64fc988d126e21caa8b351d13)))))
(br 139
(br 137
(br 99
(k 8 24 0x56c5045e8558a5594b78b332a6280d24d84594a5b44f84d17a9687d16a265290c216554c4e52914a23ca28671060ca3092b15b1c4af2d21365b4958a532e1c4c499d15e2d45e8b32668885796527e5fcb09732ae2b44c89f266444314bb51c4a41e4a38bd2ca629111a22f64491a18a2bc1225e8be548614a78ab16626c448a914a4bcc50965fc4592d12f4cc568b72d227c889a612f2c29685da728c8a397b1522cc8c9555342ec2fe9787f4c429ab096b1a74cc628a6aaa56c4fd570a522412d450ab27e315534b42ed2914551d0b)
(br 98
(k 7 26 0x1649503c8c11d422c9154c4484a94a4ac6989d0ce20c2a65797610a368b29662724a42729490b2669693f7042bc30b2a0de21ca9aae2d6548b591e27228e594be9410f6308be92234c558bb171294368ab95223c55d950d42cc4789612a21453cb313a51c2eca55fc29e256a982996e152ca9292bcbd0530de55c328599362943f96515b2442bc8711e274368852322248d026cb72544e84b14a20c318d315623c54ca90da4ad2f)
(k 8 31 0xa391908c8de12915caa8a557c57cdb28e2ac234a38bd5b428e468f60feb38af85749b09b4a52f07f13605ca78470951dc6708d23c3d899a324f859caf2a4bb0bb2d42bca289c92f04714a274a09452ec4445929a25a1fc8f07e1344689c90a2aa0be4aa8e2225a8ae98528a26ca69822a451c35aae272182da93715253496ae607b30a5d8752e25cccb88b14a27c9c8b5182578ab8af4c5290af2b4408134a689f8d22e2a5845a822152d04d5cc27d5725251c9c82255f5542ec3493913e5b4a3931515330af16a11c948ab152167634ad2f4b7027cb089b5b4348991064ac688c12b62ec9d09f464458a917a5985d8448479765b89b0be4bc2dc5d8fe4fc2ed6f0afa222049f0bb2a45991921c27c1ac5934c1d44fc1e4ad12a13c2f85d8de176d78b308f204cf84ea5e1166985d94a3052d29e2a4312568a92f44289893f51d0b)))
(br 140
(k 8 27 0x14b0358d1594be88115a58cb595b29e55c9f84a9334c49193b1334dc2bd2b1832ae59d1d5144e831e12a8e9a517f5953359c57859aea4fc3b94f0b5aca55c9996323a4fcbf89d31e2fe57ca48a72ae30c30cc52a6b3ab60b595e5fc9fab62dd950de17429c6ad4f36d2d08f5342cc870a2a9234257c34d8f18a2ccb58478f258cad86f0b74fc2cc974b4b284794f4ec53c8314b27e6d834d372de4fcad89d18a25c548ab1662d4a49652764c4a790a15a36cc742c5246289910e304548b538a534579991b62ac6188527634cab85da162745b93115b23c9c8a6a9e4ad2f)
(br 149
(k 8 24 0x14b08714f52c2e98a2da55d6714760c8893913612a8d95e1764f84f94b13634c890629614b42bd4526257c5157f27625c8d91115f5245f54f18e8a830d572222348d88716a27c9d05aaaa15555c6895f17a5a4493262a4c2a52166254948be14b34c5d9830f630c628c74cc2243a8d10c64e42f91123a18aaa8de176314d69612e2684ab8b3a3a5048893929218a5295f0b4a2a1a6c7a5297831c418912aa538af96a304598a50949664cc619112925fc468a50f22445e8c122a698378e216a2145e9292a49d88a93a0d34a49d91115f26c4692d53c5fc5148d2ec29c5d8b51492a49d88d95e1a63a89e4bcdb)
(br 155
(k 8 31 0xa70c52cc0b30ee5b8c72e646cb59635fc6254f14f3144d96f05b8fe9983b8de4fc4785395e4a89993a2ea224bd89d2d60fe258432c61ec4385998a5d91516312a318b191b30c2544796b11253c8aa760ee29d5b2520a907b0a61d4ad96f1dc2ecb713618c4e96b22a2d4af0cf85d136254af10a2a49f8810c31392bcbd2d63f94f2c64cc3521dc4d95e2dc1f96602a59351c5b96b2bc9f8471362d44491521c2bc5d93f2c64cc5bca729e2788a84b4b730c9991e11e53c9c93f2a62d2b7a9228e5345bd0b2c654ca7a76a58a99290d34cc9d8c714e05ba724a88129e598318ee16e298b51864b83584b4b718e618af0c34a43796b1362f44b498aa652421cd34bc16151c9f95310a67d952e64ed23)
(k 8 30 0x2eca72aa6544083398a48c15e5b88102144b2bd6b0ad46cab963276312a78469a228e3b8539061022549f08757c2ed230c556d670578bb2ae4a8c32fa4e4a084aa764fc9186b23c34456a66133254408254b742cad8391231bc8a93610b29d4d25213614727e5549690664c3d88f08614ca096f2da55c2f52906193f2f45d5490eead95f29c5b8ad95e14e6984b4a748c0bb59c8d94e998ad8af18620d1527614e51c2a4bb27e23c2ecaf0772dc4d96613329c4894f1329c9b618a2eaad93315a0941c84d0c229e6d92927251c8a8ba10654ca484d95663c6d8a996e4ec578d327230d2f)))))
(br 99
(br 137
(br 151
(k 8 28 0x2ce5957b17b55c959252625fc5055908f5ac5ad8f2a6282a785eb4a2ac53ca089f4b413e498ad15655c5eab626e4c4558490ea54c9293f2725356f09f92653d330bd106254528990b61564389993623d4308f13e1f43a89b1224cc569430b648c2f65d939594a69961760cb17a5489b08f20ca18a508327c345315ec95a52030ace568bd12a244528a90d26984554351c32c4d87711e254418c10f22a4689532e255c50d191252449c89baf64fc9595e1561362a49323226e2a4cb0931bc2ec2f4ab2dc28a9c892a524548c94326257857a8e15b24c59d6506b2bc9985528e23ca5314224a38ad2c253c4cc949764acb3a220bd16e5d89318a2862c85d9b612c29a5d8ea136ad896ab216a6885d8772624653f12d19c5c44b4592b425a569451ac4b44704ca5a454378d31226a4c997d28a2863a91e2ca0cea2a8e112314498ab0ea34c4892927e28a28aae2ce2baa18914450b)
(k 8 29 0x16e15d4e4a192316d534a29331310ba2d4449592aa23d0b10b4fd3712310b4a4a788355c58c9c92559448c42d6510b1d4449252864e44dc269655fc2256b09ba165adaf13f67c4fcb392363c958d092354c4fcbf98a14a37847a52252a789b96632a5c4599572528aa5a0bb126244569672565149f9154dd410bb09117c5e94f0ee5cc6d4ad0fa20c598b2a624644c4c52de4949c9412ac54c4895535e216cd88f2ee53c379232e64944196f2565049ca222161d4919252624e4958832826d8aa8ad56c0d124d29129314bf85ba9e252958ad10615c558db2b660caf13918f17aae95715a2ccb08771b6152314931293444a489262112b38b385f2ec9985e94542c42c988c54fc25224657aae9582ec528ad2c2ae93f2824ac699332ce2bc5990b4454705786b106a38445474cc9f))
(br 133
(k 8 25 0x1231674b49d8bd2ae574a98478b8856a2a2aea68bd4bcc485d92a266cd85352f26c2541dca68934bc670950c28e88a827a5e1e4a685d1d447423c9796aac88a91d4a42f457c8a94327e564bb3124a4a9957159475234dc25e4d8b885aab29b92956c4b44d93129a544b28610d62f4ab8932e61d49492358c16723c23cad16a57c4749b27e574989494dd5503b8951522d49995d26226ca49154dcb28bd3065ccad891a5e48818a9b975464969652fe1348a9310fe5549486b2cc0a6a5e9192d12f4549d95f4dd470bb2aa6d825aba8d316623d3715660c2ceaf95b136224aa91d0ee55cdb25226eac89b8d62ae4645583f22a5344892926222cb992653911)
(br 149
(br 151
(k 8 28 0x25224c2a45144397a59c2865d8b526d9d0ea28a9d89da4a2b44a4a50910bd24caf125126574c59612be61467454976684b38d628abe8ceaea3425f4359612724c4a095f14a564619751b62529dab64642f4b38949968e8252a893f314ae8811b65dc6195912934ca79393224c4be9853165d4919192be4755708ca762621269d8c32ec4c89d8d11d4464af09911a9498b057a76244a792317a6282bd6716a26cc2991316d683454527653c6182bc932be30c8755c2ec24d2316a2b4618b89029b84ec9335a36c2d94f0bb48c619371dc2f4ac865a76a1a2a28a36643a9222a3141c4948ee2ed4717f14a4a42ec9b29e1dc62d470b22bc26c8d13e24cb39751a647511)
(k 7 27 0x13922223a9995715e3146195b04e49f92a674c289f18653c5397f0f264529147514a494125a4742be8eac246428aab94723a4b4c59112c29184a88713b53d4356408e9f91212318a53cbf95f2aa1ac444792822cc8ea8e464adaea25227e418a728648c1c54f11a4644d9112c64cc4cd5f0b51dcdb0948539b616c4a49f26ea384fa22344378b318a53d15))
(k 8 27 0xa68af8ad2662b2a28911322b25e96d1594745793b4dcc8865b062baa792d11126653c4ca4a17d4bd31023d631564ecbb13e584c491129a50cd199731659cab89309798a6246185d32e235392e666d650590834bc4dc9551c18a9b93325a644c189f156464a70c526e28e224a794331214eb28a8a8a54c8e92a1e4315190ba4457509f84954723aa1892b265388f13f55c53c7730a4bc2ed1911226cdb0bb14117459d192a236ca391d29229d151391b65ec4198328e50d29))))
(br 75
(k 7 35 0x26e1671c48882310a1f43c94328e32c27c831262be6185d9b62442ec8d0b526c69a5657a5e1864c86889f5243f8890793144088b06589112cb19550fe2244d8a31562b48e8d11b62d44f9520454549431432ec468c529e36d2b2bc4f83152b1dc1e5112ca5e4a692d0c55252f0fe32cbd0cb4cc47897a162a6598a7)
(br 146
(k 7 29 0x9f8db5449693b2ec699570bb344ad8911294ac32c6888d10258c488ab1862ec464590fe4ecbc93111e50d151152764a4890d116e2eca492d51c1b6898cb1529989d8ab3142765c4a18c30fa2345b88f2bca6a6e0bb4ac9f85f2521dccd94b35e16e988c31a6122659372f21f44489596731427d490da26c4788121d2f23622c538b3)
(br 91
(br 140
(k 6 21 0x54a9a4544fca79231962925995f2c628c2a53312a19c9687525e9b89fa2609f952859633361d49d94554c4dd1b2722a28e8c5)
(k 8 30 0x11348d0b09b15d44ca8a6e2143c8cb2f43888f112063c55a5e8994919626cbd0e222447a2a2464e82f52329c48c8b18a14e2265ea6618a1d48988f15a21651c629333129892a0a3ab29198929a504b297126654d3b044d372eca19711162d49d8852661d44dd0b2ae94829c949454dc4d93b4e425242d1326615e5693129251c53a5a25242d1112322a8e955042cbb1674749d8cb5e42ac752220ee1331e5372961d52314a226458568c229c1366084095a2a49511229a4e8a794310a1334dcbd276444a492d29ab1898889952b2891aa217aa39392aa3153f0a795a474499572de23c4753f29232c9c9661494bc9f8a3272254b28c52aa4448e93325254c98a361614cc2b51523a4a4a893e13a25a454359512761044497626c9c84b51150c10a4494d51c8d85da92474db))
(br 138
(k 7 23 0xa795328e1a2464a2a56114ae85aaa22263b8a315623c0e23aa461a22ec2d51927c36c8d1322ca21c51d132a421c8c8fe2a28d8d318a10e2264987f15229e5d85da4651c44c4d9a613655c4397919c59c830831522643f9311a25e55107f2623b8b894731e50c5588310e1142ec488f26297a09d28613e418c54acc312d09d0fa0c44c8b511ea89431a6314cb)
(k 8 28 0x26c31e315292ea57cb0a565e4b385e49caba51d1311e30a59c89a7e252a18948ab9772462c29ba56256ba9676742266299d56c3449d09ba461bcb589928656cb391310e658d997f31e5dca1a762ce1511825e59529e5049c98a615490a4a56504a99a72466449f9131962b4b88d12725e498a360d34ac5d9770ee6d8a88c52be23c4d95b14746d7d09b97651c50d512be176ce9491a64fc9d957236a6821cc525246d6501855121cb395728e888246b39291262444797632c50d472ae34cbc87f2368e85444e8c5292594bb46417a9b91928e3152d))))))))))
(br 133
(br 111
(k 8 26 0x53d492a630c5b8a4a8626c3a88a9762644852d24614e498a1a7612f455630a94a453c949232aa4fc9089724e56c2ecb10b122c5b8c30bb31c4554714d1562866385485a18e3a854869292564b89a215220c8708b4a4a74f48b85a85a89929c444892ce2744b8a50914d424549242314419290f20a713a1e44b906549170a92c42ba4d4a492a20c3e9712f2234344911023143b8b513b2942c89da2e18e2ad2904aab25241f88325231e6394e0c722e4a4c996709217448ac6548a39622b29097612a1122643c9a22a43a9468f8418978b8953312554c18c511e2dc2489b29e295591692224488fa422c4af97618e54ca793324e214af86314259c9088b2a44b5170c71e44c4911324fd13)
(br 99
(br 142
(br 143
(k 8 22 0x36c4fc398ab0575ecd312658c59854455ca3ab26449d95f5e49497110e224a59321ecc98919670db22444cad166b581562ec31a7e6dc3595f69ca388750c4f4449b10fa9a8bc89e8695645e48906a18456511276276d48aca8a1124ed5109e9529a8899321b65c59516b1129489493d1b652cca89726a29c2ea3213d2a49b9593062cc8993b26a4a4a18d65a8225132764d45994b252112308a5a32195171550a14f4284948ab132a194714b4ec19449a7e122988a192a2a29a89fb0611e4fd2315117c2acba94332a184449472524f5131472a24fcba943151224949354b450c9194e15f5449a9470ba93b2aeb894752c24d9508e27a898d645c564a39952be4ec9493d0875c4a88b5a6a45c5ad7b246b19a207f5ac309952521ec6d87522222527)
(br 159
(br 157
(k 2 2 0x52c93)
(br 137
(k 6 19 0x2243b921262514a68932b254cb489894d0995643c91911e63c2aca51572a44b47f07f0e4134b35e41d49984d22e5d85e5571125a8a29570812153d1593062ac4497510e554b4a222ae4ccb485aa7a344909311842a4bd)
(k 8 30 0x1590bb048a863f89094e30d1115226494969143514c488caea15228e5397a5b42a4b48994c4a683f92627a50d5b0bd232ce88c83fafe444b58754b450c4a91930a22452d1112665d8f1430392cc699972dc5345388cab63b844890b02464968de0d30de26d3d2be6243c97b2462864a8b38a2ab85a48c8a92522f433a7a48450d311431366d85ea9a2dc2555709526296830d431322a45e8a11e45ec870a71dc5f0ad8af86350d3d24645c538ad92a6742558f1594b450c9199514a1f49998f22e26c889b62326989487952c284ada420a150c870954c48f1433325a4c7957312286888bd5542f2969692324a41bc4cc8f0be2cc69aae1dc392969315d4ac85383baae214b51950a68b5204564c315a4d5812be514dc9754f414d284a9ab21dc3098f32a2644aa4616e48c4f4b52f537)))
(br 171
(k 6 28 0x4dc63c63d672de12cd699f0b650c5ed2d0c336c378973065d49195913716a67ca186f35e5649192944ccc9631a64448f2a22ce4cc96a4e54c5655f1674f444d47)
(k 8 31 0x57d370b39472a657d2d0de1554dd330bda6ea6afe18459d692c628e8a8c0a8a1374b55b13748ca88a9a522fe0a3afe3face1bc8988f4c4584968bd2524644d9b62629093502621cd133223f899aee60ca991507f56d7f26a26ea29630a152c54d19119242cf8a5937266afa2e08981a91e5658124651ca11662ecb38898899292f4b48b318226e4784d90a3f8612a25d48cade2622aa56cba9632f256451d1524226eb39515fc9a8b89452964855f07f1845fd1950c11e969592a660c398479a64d4949512c648c9086d9352a2485311371373451306f2d44b48996629c7708f01f57c699632a21664a4528ab13611e5395116156ca69311b64852d0775bc9a89b97a49823d37242544a99334f422e22ab39352de514c196324256c2d89727a57ca88d3266478b3a8e9d8478ac93d2f62a46994b2ea534b486f25254c6da6e1129da4e2665e511))))
(br 93
(br 143
(k 8 22 0x2244a53d25e2b29a8ad05989325e438534c46d89512922e50cb885aa7e898448a526a2447d04393523c5589718a23452843a7e1f44a82ae4396aa2a322522f89b93517a2b2464950954a4489312c645c558b329c3c8ac93f0f224cb1a42246224908448911cc5592f22625c3188712614e598710f29682ea2792a15440859166234286a89522a2568498722a2328790654fc715350791435449f8654644fd5704f4ab254d49430951e52d09522417c3b8ab2ae2a49117312d50c4696306645c5983f29cd1)
(br 137
(k 7 20 0x3442d4930be27e9799f0d163c1e56f0c20be378a5856a5a5149eaae12d24c7515712f4b5150d12ae535470d14840de969550ab4f4ab95316621ca3a222c62ba9987f4a4534948fa1752ae9b9212c644468ae60932a42a4b52f42dc5e88c95a2d4378b31522ad17)
(k 8 23 0x28e4c429c6294712e10e4d92f08924452a5a0694f4b3090a621643c8a92f446448d2d59425e5fd4308e1ec3f95f0de17c4b48f14e9483489797a46447a2a11e9d83f93f24c0a750c488bd2769e96d13f294a496f28e8884a4b318648c8c88f0de4bc7708ca8657cc597f296454b79472e6ab91708f0950aa25e5d4b526614c266a88ba36c554790774b44a53f24c0c64ecd12ba18499a8608f4cc5f07d03b8fe55ca195f3445a8db54c25c9687930e5bc9f8d10b61fc23c8d17a2449489305d294c30791594a45a9151b6918298a50f621c4a8633262f4a9a2e12d1b652ca69170961fc2a8c31a43b8bd29c4f4438db09b4bc4b8a50c6252a187f0f217ca986da661a2969170db29c4f08f08b91e548a508e17c538de10e57c455312fe4cc545290531a29688ca7e29c1a5172cd37)))
(br 86
(br 136
(k 6 20 0x1121b68f86b1369e89ea262b2908998f223eaa89e8998f222496a86112ab93b0a749c29c610a1a7e61899a5e05325ea496a0db47d8913311f2b29f8b54641fd15)
(br 140
(k 7 21 0x1434dc899332de654559212fa5b57f1374ec3b8988448db2a69692324251457d8d5d459d630b8a5a57c3093b4fc2dc4097d0ee594ac8aca764cd3d09ea7e2763589faa644c4f4d129248c99aae15312a44d6511225a6d9210c25c51715718d27e968db27a25ab892124658c3093b53430c30c1dc8f1ac4b8ac96a2b223c408ab1342949b0d115c2246126626415944d2d31a30c16868a924cc7f11f4c52f)
(br 144
(k 6 17 0x5648b89988f8febc80d1330a44cc45159574564d129a30c48ca713d5241352f0a927a0eaaca62292c485391345447c61)
(br 84
(k 6 15 0x4c847cd329c5a9532864cc2d4538ac8fe5c499a2a23e9f834c6b44c47c97ac60fe9182cc6b23e29d1707727644879)
(br 158
(k 7 19 0x8106b564bc9312c2534a1869a461575651f115262978358358f24545394d23c454988968792a28fb421371ac3c94d44c4b4290c215728660438a5a4c45391f1a23a82c8998f222c5a8a72622cc2343c8651025444a89123c4b51f0c21081ac34d1f28625c99a5a32a8a846a261845a87212d524b297d34249c2855f23e29c89)
(k 8 23 0x2aa16b5546d87347c1fc8fa2e2f2a68699634bc094a6812a3e156ac88bb4207f544870c34bd7f14748c2642844dc7916e3f8ac8d6664b8821c6d0f2a888b95128e47c3192f2660d6b187204b1b65345588124e53a461325249787915c1e44c8952e2246a884c97a08a5a081155125491321049185d1491e4264989492fa5942093322e294a6b3226812c9922e21c619332a61dc4589b24e2aa23e4c84c8e2534508bd09912347c358bd29d311d41a6538c211e23e3b91223e21c35a8624e14e10e28a6da926f45a8b705d48723c3f91248d3707f51c4b49dab208923c919331a26652f4541fc25a4c8285370b24cc7f28e15c4bd1f0a12d408b4fca5947594c69a22ea35898a860eaa6ab212d5948ab122b22344794d122295610990ea3c8988c21022dc52923266604a392f224262c49155141323452d55c6644544b2f513))))))
(br 140
(k 1 0 0x0)
(br 72
(k 8 28 0x254449b615c7507253437844892164468909262260b2174b996729256c4a94248ca38611161214f4a724e2ba8f844a2e55855a6a28e8a84dc3b91f11e21c97a5a4c88988f8fe08e26c930c20e623e4993328651c1bd2329c25a53a6a27ab888b853a424bc439131642ac891474542548f26e688af82488b26a4a823a2e454c503a92322a2ac8b83aae622e1acd10ee2e23f899112444a70ba21c9798608f4c468840a4e48c8b83aa3e6240e57929a0a707226d6326e5349798d28ea48ac93d2669a85e51f5c423c97a2a1024c96a1420918d2509361fcbc9472c647c898992f41fc3a9330ba1f47909929223e1c832ea4a3e5848929a48430855a261e447c8998a5284d89309eaca45ca69732ae898909172ae4ec93ab614e698484aca7a49cab9171328f848d6327e1fca3aba0de26c1cca731445c8fa6a454154aaa6e12f4f5710a7224a9)
(br 58
(k 8 32 0x2042fe5ac3d94e59c9791124244c484d10a750c32853ad227a9b85ea2a2c87d09f94230c3887b28647c439111165a83b92e03594e1f51f0be5cc3f92f11f614328ac9a214247d211a444c688f210e44cb487d0b54dc5391222a0ee9692f11544c449850f24c89793f22250c968970d65bcb703e88f27e54cb99432224849689526cac87b1a613c2f86f0fe22c308c323e314498498c328658c3588b2a22144d94e0f22d4970b20ee4bc4f48f2665cc4fd2122e0a64f51314907f29d1f13d50c2d42d52926c4fc2795134419c399332a226c969171a22141a4b555c1a49f89b17a484939511a625c9687f0de2151113d13647c792841b64d89892d1dc8992f1a21e49905f16a0921a49b1a2053344618ee1425388993227a142898de444ab0188a72262d444d113023496908b1f42ae9491154451c88a862524b53d22555)
(k 7 21 0xb2853a62254aa93b25a22ac893d2b20d21752116a26e918908ee2464c53f13327e0fe90a260ab4552f1131e42d48913f4d448c4f5132924d461933444524594a4aea5c455d5d0d14bc2cd6b18a1844b5170fa2aa5a84fd4944426498a8a25e525350a522231489145156898a493d4842f42cd171e51f)))))))
(br 91
(br 155
(br 135
(k 8 23 0x14f29a166544508a928a49d3d17346c8a82cc3594e1d4a793b2e2ab94304e966294a191b10a51854ad62ae4555d13f053aa66149da3223a1869da6a26a8a96b2ba225750932d44a44a8ad29e1742cd571465ac8d9430f24c4bd05cd290874744494e174544950f21ac54d1918649ca785389fad630cab9434d54b0b31424ecb1061a6a2eaae96b36664c53d5713f50c5091e13b464448baaaa5745ad290a94d4588a5a2a4c5170378ee97861861a5228c9891926a454ab8a79291524c45195326a464ae8bd2ccdb)
(br 142
(k 8 23 0x1dcc302b58f29a25c8f18634c4da2e11e50c51895116b783f95212d18123d171572a6136aa9452c24f5712b25353308f48c45cbd12306dafe4794e11e5a814e6d93d4a4898ad09b5648c8a90fe0c455c5d1122ae534ad94317a554bd889262564a9a5a1429189695730c2f206d7b0ba598ac850b0258a7e13d23c28647a5a49ca291b1595bcab8bd16a48d73054d3f4b53502f4b54fc4fca71790fc0fd870be15291845ade0b52a53311230c30d3524c5d53b)
(br 93
(k 8 31 0x27e524a72aa45c2e84129e2943397b14d17a9189f8ee0fe2344eaa604c14c3308625c438a309515a2745e8a31528988b8a710e1dc9b05189b2e221ca98bd26627e1994eab82925395227e2a44b9b621c21cbd0bd44c5f1335bc2f4932760a927e478a529e454a18690ce36c4b89d1462f44d96a0552a48ba5e11545c9a95712e0d24e82694e22e4385b14624c2f9861521fc3c889a2e1d45a95925e1c423c8711a28c4b8b114a09d1a4548a52242049b1133146f)
(k 8 21 0x12f0f24f40fe8a9732f21bc9681fd491b63385243a9332268a94d312514bca9e292b7a8e22e47898a7e12d1d55909693f11e26ca292f45c8915246445493845c8f28436c97a5a22e232898c31fc5255312f226a38bf92a0a511e3b8a12cc23d5707f1174546d88a942a789685aa320ee44d174fc25a45c8f12e2d44b5190b54bc6194708f2962c4548fe29cab8b611753c34c5991e9d84392314916630c99a324bc3a92608d45c4389315229c4b48b14f44c2a53f1365e8989491310e4a29711621e4bc93d14a24eacaaa5684785e91650c979872a21bc29d591a694935))))
(br 137
(k 8 21 0x1122aa4c4909111d45d85552f4b4498a907924e5e8a7aa612f4cc5a95a47425a63d1d28e2c2b48aaaca2a452c4653f29a51cad2520969a654c7f5ac4cc9399f29a6bc10d4b5cc6049fa9e2664b4988bf92a63c2394529626c6293f2f44a52f08c979296ba8bca9a474b38b0a664c4cf89691963c948409194bca3897a9e5a4549761894b49492718930a34c8ca8a23a4086995a54ca597312f53c4bc6b28eaba2e22e55c28d2d0ad5944b48b0ad4445e9292ba24cb3)
(br 140
(k 8 31 0x5bcb989a9172425ac29d3f13528a9da1e296bf88eb160fe444ad24611129d4313f2863a81731e4498870ba878470853044b8a52cc2ccad14636ca48890ea5fcad98614650d631172d455d3316f17c474a59492424d49d8bfaae58d670b316d2624fca28a743c2785f11e474518599170be4ecbf88f2424fca495262c4d5671121d4b192316a3b88793d11150c3a8db26248c999212924b46f00f63493f4ec298ad0ee254d1829a9f96927a9d822c9a8d29089093545c55c6f09093a5447712129c3f9660ee5184ec589161fc5386f0f6515530de94323c518c313425222cb48a72ccca9510a54fcac8754444a4429b68785f292a786190f0be5cc53d112665d82046914a4b498a5e29e4b43b8851314fca18b322224c9b)
(br 158
(br 93
(k 5 23 0x979b628c4b94353c5693310254ca489522a3148e9312764b423d2117a59c4d947)
(br 77
(k 4 11 0x59c4c52f10250c3c95316623a9f94908f25e56935)
(k 8 37 0x53c4d42babca42090ab6539270551821e45353514648d4f262116479454a44d48a96d28a284abad2252222908931825e4518a13165fcc308a966ac88943c29e59a9204a48f30c359531462c42ccc112a878672b64b4a48a936c25223cb48c32ae1166da9eb180b34a54f14648c1f9590ea21c48462b025d4a888928a4c453d6924e4d45354743c53d4908f2a443cb895d292b2850ad614eb18ae9350ea19cb59792c621c5595929251d5725a37898823c5082592a4c4618ab93a9493514d4842249310e8792d28e5253f13f2d499967055a9211e50855a664b42cd3b126444ad1494bc0b4a768a92f43caa9732360791869da4255c44887a224b4948569b6a18a994316a59c558ad9672d6ab93512622c8893b1211b66193347404395215242a1e19c21c9507e538810e23142cc48ca90ce2544b8d223a2f8518691d499853a920732a4ad056a1e3c8538d64bcbd)))
(k 8 23 0x24245c6991515649ca126a2ec4553b1264b4305490d621c8e80d6879652a45594310e286518db0531d436c6704787545d671431525d8999272b42a49325a14726a52c51a9e2a4aa88f27e2eca1a9221e25aa68ab564a709aa1e21e6d93f0a745c43d1d10e2eca1a5229a1274854f0a1117164ad14612eb08a79820b2b78a3af22e627853d691bc478198d32a48d94317518336cac84e8590d61fc5395548456c930c52f50f05e5172a4498a8ad28e86d92722e9496622e2ec3392311658c9995914e24c5984095a474a19361762a42f4a108f2b44a90f28e45d2f)))))
(br 137
(k 1 0 0x0)
(br 83
(br 135
(br 97
(k 6 21 0x8706b23655c693444c4b305a1444c5170d12645946d26a242498b284b8871a4bd11526224821caca6e9488905089ea7817a14c9e91b1269889e484a313d2424d46091727e16c44a320a12cd11)
(br 61
(k 3 4 0xbd15328c8b921)
(br 139
(k 5 16 0x11926251c8527e10e5e96617a55d5b0b353c55ca10874844846f16215cb1953)
(k 8 23 0x24612a11e4e8a510657c23c8707728d1f09d44410e1120ec9187d2751f0ee54c2b83e10e146188952f413448cbd0d26084d4731522a81a28fa52294a38852ea1314d49b95746ca194d0949a22951d0d127a55d1508f95290851c588c11a4418772fe55c484490b16242c8a3050cc102e348b521c8f97a0592e25453d14d4c4ba8bd1452c4b091d2424989b88da524c4338b123e30423aa39a205128e54a7e252c78bd5e45cc47c5ecc127eab993312554ad9752c253c21c8fa62262a398f0baa3e4f55f137262a191506890e90ab20de21c28c438854c49f94f12a24cb089a89a9a2584c11292c4a994322a4c84a53d1273051117d29a604ad9731730870eeab89d2969a89eaca30e8884453f6544fc294874a4a789a94627eaf84582a48710a4a4b506f274628950954457104990e4c8c194d25209955d372b628c55c6f29e4448e94354c126609621322ca288d10ee2d449b1e18a34521464b3))))
(br 139
(br 143
(k 7 20 0x59ca599515721c555731b612d55465469a8a4fc8311d6ec34c5311a23abf841ac64842a4a4a8e1212ac7b0c524424459b262322c4ad0a790618225d1d083484469930ea2b4489635ac4b4554a287b11e2944893509e9084790e55c4b43995d15a2444689726e4c5930b34a43a88908d254bb)
(br 144
(k 6 19 0x1062eca285d95514245455853d49314568c334e2f49a91d2f69882f4a499531e1cc8c93f2a653d312ba554a69355a4464a395517abc8b10c517a1ec3f88f1a22b4274bb24e2c4999352f654929)
(k 8 31 0x4fc4c4458be20cb18bb16a1662fe3face2bea983f819c1f9332c65ac2387b4c44fda736c448b551c4fc998d3175454b197b63c528a49152c62948f0bd13727e4389e16559c698b29660a62788f1671cc5288925430c5988149c2644384a9129686d88f11b57c59d2727ec889fa6a2fe23cba96323a4fca9b060ea474448b50ee5149391b2c620c3fa5217f22a20d7514a5ac9a91d08f2843995325a4a4b394d24e46c55ab611e34ccf82149688d2925cc8f2d64cc699b6a586d8b32c411b20433aaa8ad33e60c478bb2c25d4a4861a8a1ecdb17533ea6848a6a1b69386da8e16642a622c48a94b53cab8b38458a5132254a997f0953046289f9669685daae2e6b1861ab612d30c598b51ac52c63d672ca5246d90a27e3b85d9352aea78968c52c5190bb1664b42d9931190be1d4850db4dc20ca109e55c20cb10d621c6f)))
(br 143
(br 109
(k 8 23 0x948948872ba49c0ea8ea7e1bc1d45110a2624a555146129554312d419d5f0fe171222204348a914a5a91946c57d2d07507d4a49092d27424624c4388513a46cae88e9295545196a6880ce8e96a27e8885111d48ca79272424b4518d324409307c9392303f19c2ba2a8ea27451828a360aa2442088107256493a225a95a2fa1064646884854325ab88ea2ea20c90902286ac89f95264c2965ecab84648498abe1a22e6af9710cc0ce4491912248c4186f0892745a8489a22a4a309d09d2a4b3055106274224690de0f43f85f25a0d24a8b31529489494a1520fe5180f9661062a85d43f11e1bc2f84b0561fcc99432249084488e4397628e3449902a8832a4a18d127e0f614894a3619ca48948ee176909951232864749fa8e07b2a48d9212b42ed111294b42b42a547264bd)
(k 8 26 0x2f4344c112a28611e438a30890b6379931735ec5cc3311a096d185186f1dc1bca1ac629450c3f04624255816a574399292a48884721c5cd2114a2ac830a31ec1d4b98baa864449485594a09eaf83988307e5e87b14c11a51caf92d0ee55cd10952f41f87b1020cc548830de9197624250c5494924624c5185d9231262145197a1064853f314358568b52c424257d750a94649889925246c55894aaa654bc91115a27e8e9a611a0e64389d0d62144a95932a24caa8a514f2c4188408ce28407e5d89310eaf85da5207321c5f48d10a284498a50d6554189a260c24c53ca3a925e8b288318221c689562e63448c9320c121c4b4bd0da25c4692112a4a4118a506c1a4508344c106c9f89510a2c45288315625c51cd30259a22944aafa0e64fcbb13f44430268a8624c28c3449a8971561a4732f51d13f1764a44755528e1645e86913f0bb154c18a8a5219442859236548ab2d4b3))
(k 8 25 0x36c8d96b57c459610ee2f45ec2f4a5aaa2aa2a52122aa7843ae6149534b328a4d44d4a4ace0ea14f51c489231a61fc608ce2f8b591b1a69f8688af92319d2d13f16b0ab2ca57c690c52a430d7328451c548b32a25845192333271cdc9ab2be594bd11d2249a95714f18a57c9f9592aea48a39494b4474262ad93f36d294f40e65e8a307f30c5a91d2ae34cad0db25a254ab96112d3445e86193f55436ca32e64cc1d4d3246162568948c353c4fc4a4b31fc17d151b94d5370c31461ac6994f18a2d4588ad12d2cc4f52115247911))))
(br 135
(br 53
(k 6 29 0x458a91372528d89d11b5749d93526245cb186daea23c9725e4442cd1f0e250c4888111222e24cc3242166628b10fe254688c1)
(br 139
(k 7 27 0x14d26a598892ba56caa87b1164bc9d262244274b515221c4a8ad1621d42c4c104ed351165fcb58c12b68c8b3a624a412e59a424bc5888914262860cab97f4645896b0f65748a91d25e4a4d99550de21cc99372ec2cc7f0b32525e89492154c28563)
(br 71
(br 97
(k 7 22 0x24c28cd124e57424c6d27625c4c84f0762b42649d84f12e305730932044654327e22c5148e93f25e20c8a9232ce5cc9394314a5089d834942908b509b9b613a8c91523a4c42788715d2d45694f2863145288b06925c4d5270ba1fc9096612e4d41f8bb2862d42cc87112244508a324215c5292325e49d11)
(k 8 29 0x10e0ee21c36cc124e29e3453728c6fc5b0770ec1d55b13710c3d85d9065ec318ab9610f230453c0ee9b9a20ad5d49493d0de1845889509a439762f2594529372e6574308fe0faa68a7a22598344b322c53c2ae3b9a24c868885222b58ae92613a088aa2439750b32043a8549265d92f16219c609271165a88e92915a0872ee59a3e20c6086714a2c44a8b39162769084a932252ae84a4a69612be5991d68c4f49089556c9785b4b34c42b8ab8d14dc4ddc30bb0ce15c5091111653cdb2d69f8344ab976919630b113222c4a92e1291351f4348912c648c4ea9e294b58930b32a42148b142224c51a70b3059a3eab90e53c2cc971164bc5188524259c2cd110ae28543))
(k 8 26 0x1f468d5b36c214509110ca1dc8c8872f20db28e574c32365e45492611b30c2f2a656c2042366d93b24c5d48da7a2b68c81789d54cb50c524236c8da9e254518618b52224d54312113229e28c4a95109250d3d2f42f47f04996a56827a9497a588a785a93a544d192931e2baca8aeaf22c4bb2cc46c1a4c32b22c4528ad1522b6ab8ad93214c4489e9761ec2cca30a79662d45d95b1b68c861a5e418a88b117a2748d99506287d17a59a4213a4c8a8af214f2ec951122a4b1a3e22247d6b))))
(k 8 20 0xa39b65987b09b1fc3b84a91e2ac618479061a62f436c831762d45893b0694546187953cab80d2594bb2cca78a4ac6214b995b1372d4698c34642cc166358ce14c5893b2ae1ec2790e26a08f4ed3129a5ac5089d9a61669685997a1ec2cd1b2529082ac8c91e22ab88ad0db0c64d9b32ae186c19930e61ac998d34bc19348444919132274948a114a2c46552f147184d315b2ae1dcb294f2aa5988f16a179332979291676243a87b09614c9d99306303e70c3d9935d4d19bb11e5d815a5e830a329694f0e62d56b0b193b2eca38752351f)))))))
(br 135
(br 148
(br 91
(br 137
(k 8 27 0x9b8348a78aa35c3b91b137246ae99613c8a9532622944f82a49322a5e8a7aca4948b0c513723c518952621049e98f1ae1ac2c44a93929e1ec478a35743b8a513a27caf182284ab84e8a12da60cc78508c2604608a514f2c423d5728e05e4a8bd13e1945983a90a6d8514989662bd190af2ec55c8904e94f36c4592114a1b4c08cb12a242628658af2c42cc410a122a5e865ad6146274530ca13a4486d976242162658a128a2ec574890ee4bc988bd2a436d191bc0ea498671821c45d8af1961965482855d2946b89d0da6144589f11e2c4b5)
(br 155
(k 8 38 0x5ccb28970de22cd488929e2d45e96d14a2bc4aa6a18c5198f33a64cac9b33462c4bf95b27255c5b44f4929bd14b10a5e4b98a559452d4d2cc4f4b116a24a44892a9e2a29c8d69572f429c8c9350f214caa88b29eacaa62961aeb98b9996b585349e9792f424d252c6cf829cb338a2f4b69632ae25498842ab227aad8575532e622c3c95b63c1ae4988f26232cab96d29e0a6b1ad69f854811649a6ab5a760b232e548aea9a5c43693512a5ac58cbd0772d45da2e14b2ae29c528c122e4ecb330c11754c7727a4ecab8c319635d2f0a11862bc2b8362adac631851b5614aa38adaa60f265c619150af23c5308f15349458cc312a4e4ab8d611554cbb0a32c42744293b2cc5e9b630224c24ccb0a75cc5ad170db30c5987725e4f521)
(br 140
(k 7 18 0xaf0c656c2bc6b92f45c4f89503584358ccb11b1625384787313e1ae9d88512a6d80ee449ae5188b8358cbae64c48b8d727429e8b96246c8a89f84b22a6593b1b65981965993529c29cd70972369286596a26a54d3b0a75fc9784a93e49826a0f22c8932cc0f22191e21c9893a654528c114e5fc5192f1b66188d91711b28a55c6194d22e598891ae4bcc5)
(br 139
(k 6 25 0xa983ca9e2465d95e2cc32e67c9d14a2d4d489f12e104c284f0ba2343c9420ee628c49123526543c8a128e888a590e2b65388517a4bc908b1)
(br 146
(k 7 24 0x1940fe6d93a12e1664e8b514a358a5b1e166c08a38ea29e5786d9761262089e89e16625ca78db0ea2945d22a0a66285091216636ca30a11121532a49329c27e598db22c1664e8c12ba1044699514a284518a7444654a28b50891422cd3d2626583b85385492636cb322a1944490e1664d46d88916a29c5193e1b627d2f)
(br 158
(k 8 29 0xbd95327e6c4d19572964e4b88c9859aae4c43888957447ab65fcbb92327649c6d9352f20e61943b88508212c9394d17a2222a6608891524fc1ed1b29c5742cd1b24e215650a75fc29d3919748c0fc8f1cb5cc5353128a14e2a88896a0b336c5a91b55c9d8af53c4d44ec5cc93034962888732cc2c5391121112cc93873246478a28f20855954d1232bc53cb502928a574388c51451e4bd22c1fc609390971821cc3f9391165986d91213abf8af17621c5186b09f24c538b530c30c46d4f2b624622c5796336252c6195f3265fd5d0a71ab53d2114f1869d84586f15e2ec4f8a70ca4d42bca109a0f43a85511a26a574b11215e4c68893025b4284bd4442843c8894e41acb532c2f52f08da6a34ecb854a9a52c9c853aae29e09d53cab93157c9a9662be5a82a4588932ae9aa7615b284478b30b1254142ae94b2e24e58527e0de908888b52462cca6a6a6d8aba4e4bcd7)
(k 6 14 0x4a94b1460a124ea78d70ee22cdb08f2d426a5994f29c2ae4ecb5a9ead8254a726a5e86d8b514e8d8458b1a9e6592f)))))))
(br 107
(br 109
(k 8 23 0x8908b10c2251513a25c418448d626a5284baae04e95e5a8e20892222bc3c89d28c898ae15ead821c225192d4379232ae44c9287147c0f68f9111fc4a8448830e22744a9260fe5084491923c24c4a85a932598438a31261744e95d14a454448972a430459a2e12e2242c49d0b318c1dc449192421f4a50fe1a4224a98732be4449788f4fc2c4af08924a498379251e426a929820e253c9515d08f2bc9197305d47c4491312a4eca922e5d8a984496a5ac8a85ad351521e49793a22c9091711125d27)
(k 8 23 0x1762324d44955d15d32cb324c448ab8b32225a8958891421266597924e3052f032c7d0deae8972624f44492710e3045487f25431e25c5193114a4989526a4ec589a12f26284c8f61662565194e2ba13b2fe628b324c9f9590b332c3789c96a4584e55d1764bd2108a8c6a783187b3061dc88863d630bb594cb89910e49c398a14bc9088b45c29c658bb24a57c3e8b532e1524489d9161bca789ba2e232979135ac1823152b10632254d8f2d623c29d3f2f21521426093215e314770c127a4ac468990ba9284a93d0de2c4bb0b1aba8985196a26a24e608f62968b89591348523))
(br 87
(br 140
(k 8 24 0xa92da09f474898a9a7aab8390f62a69589f8c511e4c4ac93d4bc665650b6849a4a95a2a18253c3b8b51372ec529b616a30c5d91f18a21c98854a7a2c497054926304a705a52552c6da2e162264ac85985d9b645c27a2c98a5485993e13e658ab95930c5a8a55345e4a792f22e4a855c9588f26247cb59264fc8b8db1962d49d989186a2827c43862aee63c8f95f2cc9584f84f8eea588b14f2c453ca923613eb584f92a30e30c9294e1862cc959312e2514b694d2d6255170872d61764b917236454db4d430c21c9295b0fe17cbf96d2744287d22a13eb591b25e22a37853a7a10e3a89511544c2e8b5a3e0fe6d85389f1062cc6187d2ecd1)
(br 98
(k 8 27 0x2ae11e07e10e25cb691314c44d1b146a99262ae2b8770a71525e82b65157332e4fc8f937262498958ae1dd950875ac2f44787711a294898b319405390e4997754cc88cb11e25c44d6b09357c509310ae1dc8b1370fa4943b997262bc89a86510e48424a9eaba1dc2cc28d3712656ca711f48c65a8e22621cb58c625655cad8d3a6e46cb599f24615c3799126227290a2e17a2548b89726e2cc8992128ea78ae88b15d4ac9ea760a912a5749c8c7a6e6152b22a644988472ae276cb85f2ca14c518ae97a2568989baf251c478cb2d64f52f09e83c8822ae95892a2e1a41c5372cc9883590e23c518a114716b4dc4388d03a45c8b14e4bcc3)
(br 154
(k 8 28 0x9ba961744a8aba461fcb186b28e54cd389309d07b4dd250338b52ae9b8771a2514989970b558c0d2ab89527419d4f0a59b647898a2e26e9d96616a2ba2d4609554f5110b34e41262e8835ac8d8358b328c10ea58a308e166689832726445a89327a1a22a85995253c10d2329c2cc4dc630de13a1accb93e29c4589532c23c6a53d1962a5210c89b626ea59850d1484b69592228a8499230b523c53d9122e5883e87729e67c9b85da9617c9e95912a2ae2ae29eac93d2ec30d4b37e22c07eab93a5986d8771a23d8b105daae48c8315f31e494bb91765c48c618ae2aa4c43bb0613724c671571628d81a4d11821625494e18660c5399619629c3b9469584e8d128a2f453d210d129c4f4c113b2ec58cab89356408327c9fad63f83b84984a93aaba4613e27a9d8a390628c9196230a5cc55d2b0a948ca796b07f28c5ad3736d1f)
(br 84
(k 7 21 0x12b16214e8f87711e11e6d8b30d62742628b9762d69089891d46c10e608db1624c8b5898a5665848c14c4688f2365749095f24c6599729ca78a693e29e6d93b4f422c4c8ab9968988ba5e08f0d69185d9b610e4ac4590610e20c3b89911a89851d3d2cc10e11c3b966a989709329c2ec9799714a8ba4a14e484275130c64dc9d9171b624a27cbb2a625c4a81a43891f11e5d8830de2844b8991161344289d14e14c8707f14e5986da36294d1)
(k 8 33 0x15d157344218c136c5148a94b48c3c88b10621c25468a5e13a5744388b08a6185991f2f42ba5993123e2ba928c10992544796b24c12e6d86daba5644194553c4bc908ae8899a253c3448991d25e194a698131e1ac9189d22a4f45d88b36c48d250b34fc4185994e24a61860c9e9553261eca697327c898b3132454458a725e4946199624a98a8e2e69b827ca3aa2a984f9231dc4944fd3725e54c3b92127abb8fe03891e1ac418a32a648c1fc8d966a888714b47c4ac930978872d6a88d1246989212264f46309f06592a3e85b47d2f4608599860fa3b83f9320f227c3b93a26e0795b4c324c5742ecae97a21c3b8ae8992555105098653851a4a2262cc618c122c8d0194cb51c8a8bd2a62844c89194e20c2097711e4dcb108d2b64ad17)))))
(br 79
(br 101
(k 7 22 0x4fc1dc7913f34428d5110658c1e4670d114613a3c96624c256519861461e44a86f464465250bd1664c83e8c32144548b0bd0fe24c4c8ac87f12a4bc9d1163449711912a448a894224a344a58a30d62142a88906e44c9089911658c4b89d2a415c4e93d2c644c8c88b0c62f49f8372425e4239622461125d8b10a124c274b329c3449e92109947c4ecb125e46527)
(br 109
(k 7 22 0x13a8f868848cd147c9794d2622d44e899116454a914a0a147cb108908644c3e95325e28c499112ec49d1912e2ae1dc418991420ee6092f2be4644385d94644c24c5f1572c52b0bb0f65ac4b92725e3f84e84e95b1c4608a30fe254428a8932464938a1162598888239261fc509860d103893aa88378d12a45295f0fa29e5889914f30d5723222c8f)
(br 147
(k 4 13 0x2f4538b52322a66892326a22c3d96b2624bc46517)
(k 8 26 0xab94647c2d91111e23228c670aa4844a96607d11a5991112a4840e4852d61eca70a715c28c7514201f8d65ac3d83d2742b84f0ba21c4a8c11423884ac359864848f8a72d61ec4a8a324c12e49a5e12e086519120ea234bd0aba32898a78990fa58890847d4711f57c8b8c98ee20c45d5b52c57d132a6182588972465ac3d92f1fc458a909292f242478aba7a57c26a0ee5eaae4bc51a560c12a24c41f92f0d669cafa562346307756c222ab92e2a2a387f0791572223b8aba8e2969284388f2cc2f56b13d2425acac92e8f85e9110fe4bd170771824844494e1a22ae8f86b29a5aca39172a629ca90688b12cc1ec92a4630c5b0bd23e8984484388a2f43e8950c64e43f983226454469111532562a44a93f2f215c3d88f10e5ac7922eb6855ca794b1dca686f36e56cd395f18645c166ab96d25e59429d3d11e8891f05b5ac4ad134640e244c7716a5e42f89512b15cb594724224a598c324cbb))))
(br 137
(k 2 3 0x5ac97937)
(br 83
(k 8 31 0x918a995f12a48421c9194b0da484c523e2f4939591232964f5572a44e82d41888513a4fc3391b2b64c4928cb2cc0534d4a9859b26498bd14627427eada3654890a4653d470a22463a849cb31845285e8f622451c4a8959164dc3f92710e28ea98972325882c5232a64c810e258a52ae20ca795b51c8c8952362a6379a22a62a6549351a20bcaf9272224643787f29e16a419821264aca79712f64dcad94b13a484468bd0e62b84987324ab582565488d26e4643f8f6246378918d128c5293f0a52cc889761421572ccb188f52cb59210b34dc4dca792b0ce22c8d95b12c918608f62422b93145c52c90868a7a13c3691b17a5449892b11b1fc528bb1713040fa5ea6a2564c8358d10ae928438d119628cb5a3214662868a7e03da564392714a1a23597f2366449189726253d17087224c3)
(br 71
(k 8 27 0x5d8712748c98329e234b18850fe23e1dc499524bc4b84e89308619c3f8970d60ecb184f0c6214c30d1294274990a928428c8b05298690822d372c422d270851628b89b8a312f344b511731430c3f8b512e49ca79170c198626e499211a228c5a895274588c5043a2e5d88c8c30c660c4b8ab9b665cbf93f2ee484af92713d5cc45868ab64e53b0b51774e4929372ae1bc4ba3e5982b8772f64fc9e87f0c624c4584aa2e48493a4616a48c5892518a4dc18da30d130c1e4b313524656c8c96b24c5452f0929264bc619214fccb)
(br 143
(k 4 11 0xc51572365e49317656c9599529e2766896b)
(br 78
(k 6 24 0x4d52124c4685730c628630ee1b68b86b0ea1ec9786191713536cbb1120db2cc990b328430c6294a2424585d90e1664a84c8c52a42d4b1)
(k 8 25 0x2cc20c5985092614a25479544166294930fe4dcc30792b628c3a8bd10a4848b87d1a253c938950ae294468ce16a20c5091213d2ccb10db0fe224588ae8b51a25d9171ac2fe498c33061ac9d87114a45c6889525e15c448499461d4a387f2b6162a7a361621869e8bb25e28ca8937142628284b30ce2649b854c61a7a49c8a92129ebf8d114a2548b85e8a12c4418751125ac3d8db22c15227a5086114a2143896a4842ccbd0fa56c4a91729e2764acad86b12a1f49893724a186388a114a6296b0f61265192f05a9662c4458a129e45c9b8790e21666189536c3a8d1112b184982565098a4d4c30c21a4359190e22343d87f1121dc5a825e4952b24c359210fe53c468359321eca912a3445d89083c8a11320bcc30ba2b28a95b0c21aca88bb1a228c4a87f2cccb))))))))))
(br 138
(br 140
(k 8 31 0x13108b17b2d559077131157162604ac88b2a64ac9f0ce2de5a8baa6e5cd3b18a0af26e4e87f1122ec5657706b2d4c398659c30e9d9830fe438d70b7a7653c2c5571464dcb38a79ae1bca9a862ee54cc194326eb082cd3b0ee1525788913e0ee518458a213e2cc65969146588872dc1dca70b503da9e9da3e1625645b8b9a7652c9305198626e5a8d71525648f9b62f611630c5a88932c4c845abe1f4408479a22bc50c61906106498870af47cb389b89936c36c5a9ae186539535ad351871434ecd88b6a9e0d155c98afa2b2a99992ce0894d46e4d12a660462aea18a274be8b12ce5dca59a92b654c438d128a908751a95c4bc9952fe9e86197116235c3e8589322d55124a2d61862d5312c24f4275351262344486d90233a30c9f0db1a415a5793232a5889ea2615eac8c516e15e6b85c4d12562d4bc99613e344408710d265458a421b627cab8990fa9282a85d8d250c5a85d8b54c4628b72a52f)
(br 84
(br 172
(k 6 19 0x6d8b32c253ca195309e99613a9d87712657cab8992e20ee8f8a70a716a5da6a44c574ab891b2a9586da8e1322ed2f1511635ac29d432261dc438970a72bc4f54725e15a6d97a15e2d45ac8b1322cc4c5130f236d1d)
(br 180
(k 7 27 0x1312ae4ec3f88945c4192b14624c5897317a51c2bcc52a22562ccb18a33442f4991270af264cb0af0bd58c5894e2ca345430b153c5ac9294522c4c53d049ad654c9d95d2ce176958cb1312645ac891174bc27c538890ca1ec4c89d1466884c4d114e4aca98b750c4c5d1043a6e2f4a192f2c260cafb0a15761c9d8d14f4166688b727a276458a322eb6a6a1174dc418b327a15e5d8539962651d12f15e3444bcdb28e53d13)
(br 188
(k 7 20 0x131059b1220d450b2a622253b1655ecaf8ae8db5445189baa608336d6d0c544c1e54f0bd0dea1892a7a47c3449b9432a644c2248b0af2649e8b51430e620c4c95b2a247c5194e8e8378a99b645ca7862a761164092524432c8991f14e2645a9260bd4f49789924a45d23)
(br 196
(k 7 22 0x22e59cc3853ad6a38a31452c628c908cb17a16aab8a5aa29b89094b1465451f098a3a52d7f14757c166b09712a255d530909915ac32cd10ee23aad97f16635c5a95313745d3b11f2ae9389d9bb33e60c5e8b526e28aa994b24232d2b0db0db34513060d454ad230348d72bcc8877306244b38b1a626acdc99d1734845191324e5449591f196928908585ab4d4a989d25648c4eda312123aaf84597a2464c8b52a249543)
(k 8 26 0x12f32cbf9252be5ac3997312520c519170b354c1968ea260cb4bc5ad3524c2bca109f47c5449797a2dab284f53553c4f48e91f17a91829d5328e32c4bc8b89319695895a4e2a2bf88b95148c4d5992b62c2a78459515942bc518cb069314498b315136cd6a4a28a89851d574f43449ea3a24a8f8ab8412f45b53b093a4a51cab93b29e47c8e953342644898bd5ac1b6b58499634bc55d7f22625e5b8a312f4949e85b85b8d25eca794b27a2d465899584574ccb2a28e0c68b98a14b2cd2712f0bd26468aa226a4f51d4c44bc45c5e8d26b4dc89324654c8e8210af21c6553b087634588aeb426448998525647c31465a4a4f52112f176166688aba9e24cbf8b728e54c4d56b135474ad8a79734844dc2cd172fe27cc895b29e28ca712f54429e1dc958d14d49da3e2d44742dd6b2ca6b4c88db2a24593d0af0af45c9093d2e636ca78b323e928a2a26b8b522fa594ae802a6a1a22dd3124a28543)))))
(br 172
(k 8 28 0xb31424ac4784d4cc8772c65d4a39115743c88f24e4745752f0b724e6d8574b52866b85748729c2f455c888a194e9e8d72ce0e26db0e25ead84ad5d28a49cca8772a659ca391d16e2c4ad92f222908284b31162d5610db24250d1f1a452c4f93b05e8d254d3d0bd4c45a8a753c1163492325e5b4a989f15a5856b2f215713d30c1acb528635c53a6a18688895a8a246a385aa3a23a2045892348430c90a5e24e2ae5a96b36c51cb38ad28610e478d714e5d8b22622d61acc391f0ee2f436c7f12b53c58a6a514bc9470a1aba97898a3a54c9909389d296b594732a1dcbc93d0b728cb389f10e24c989712ba35c5d85ea5e1b65a891a562cd13)
(br 136
(k 7 27 0xa88d715e29c9195f62454c6916645c112a8a761a92745091a664909954ac8e97927a26a2c4590fe2dc4bd2516951c54c958a716a594ae9351621a430d6950c5e82da30691890a763c85914e55cb394b0fa5a4b29172ba545791714ad4f)
(br 180
(br 137
(k 3 4 0x10e2645b92b)
(br 52
(k 8 23 0x16325e54c689732ae57461c4c51714b34444897957614ae84caa62ba589914d414eab92f4f46b868d374ec28a9dafe1b651cc191d2a626a8bace13745cb88892762f49e94513232c5d8d156c3449eabe1350af2f4588a1644448cb0c315e32c4994e5ec45cd74ac1861ac4c94525e21c58a6a09d2ce4bc5e87f11210e538994d4588d70a72dd8750c17a539652ae2745089311256c9d92f11e10e8b84c9b613a6b8cb162b584c52153c36c908cb122264598d10cb50d250bd1312cc2458128a54cca96b29e494c5)
(k 8 29 0x2ea9a82cc65a6a0fe6d89328a2b4bf8619024c89ab0a14e5e8c399551c27457aba2f2d084c83d17a14e468551763145b9471aeab8689373226145395313b21d6b018c4487f126604b59534d4990cb4dcca8a15844d44bc4d45799752cbf8db14759c95857a76684a999d2ba0315d56d2644d45e95d2a6bd895abe25eca8c51641329795326e574a291756c4acbd927142544539472a622c5d96718a15e5e8b316ea184485da565881a2129329294f2422e628a9da7a28a4d4498bd1665eca992b2ba644af88d28e4ecad94f2424f4928c55c42ec5092117a4c4578b309932d1d)))
(br 188
(k 7 24 0x16b28613a5b85ba42574b2868a4625ead88d1372f4af89f2a629c4dc9e92344c6549da9e1b65c51f048a5e928898631b629c4695309baa24ecbd2644dcb68b22f659caf93b4c450c27a8eaa2574b286da624945b96613d1e4c51651232bc9d92f092164ab9a52f629c4c96d26257d17)
(k 8 29 0x26211f14c958b119661c4c4691755c4a9898a869a89a94324e51c4fa4656c4ac5c4499b6314af91715a2a22a24c45a9ad4d4b58a714b1fc2a2a59964c88bab61654dc6b8cb2be56ca393b67c2651f06dad65444c8390921a438857957584c295b5742564ca4604ca6a49c6291f2a6a5a8a28a58cad8c52a2c882256b04ca6ab0b0630e5448b9610894ac59962157544b896113145d7f1832ce48d430af0994d4598b70892d44c4bd22e8e8262618bd30e56cbd92b22e27645cdb264cc9230f2574c88b12a66144ac9b9513022f4af9532b64ecb295d5c5756242628ea260beaba9895322e5c4d58a1a6a474479654bc574256a8b122dcb29714949e921)))))))
(br 143
(br 145
(k 7 29 0x9a82742645e8a929c339960e25a87713535c2bcc109a93a2a4db0c16244ad4528e1a2544a58cc9b6514caa4a9884ca7e1323c9430a28cb495391253145884f91205eabeae8b5312304c28d72f64fc495512862c57905b0e2274929352864fc3c8892ec5753b13924a9e84c89f97a26a5a93d16b4e4ca854a4a1526d8538bd0ea2a22249293b2625d93d27218cd113513f565434744945394313f0fa0e25d88957429ca7a562d511)
(br 109
(k 8 31 0x574544ab88d09d664c79852f652c4653f24e16aaead616a9e9712f2514bf82643048d2f22b4b39272742ed1927aba86b91946c514bc91b2240beb5a8e11953ca3a720a32ec578b3494464750b314f35c4f8fe28a26a5a96244c2b61269da323063f97f15215b344a5aae12635d6b0a90fe28c5895e1122e2a899549459d2713b1571a25655127a9aa3a1324e456c7f2265e8af859a6a2a42a5252329082249d125304568b132a26aaf89d8e249c5ccb52b211e494c495d0fa5e5830b52f427c59c930fa5b43f88d12a4d45788f46511)
(br 157
(k 7 23 0x474bb92b14f2325642f4cb0d610e4785d9022246284c8b5162598a79594f53502749f4d4950872622346289957423253cb3059aba53d3923a6b8a193d2321628eaf21191464c43b93d24e9a97f2a45cc2753129e1acaa98327a13aa197728e604a295124e1848d9391121752ec2ed714744654b0ea688564bb18a2c4bc89328a4f521)
(k 8 28 0x9e9191121961fc13a659a22253513524c232225351f40af34452cb32225cd672e22f43a8b14742223e8b50e252c3588f15b17321cb32ec464a281464ea6a9894b1024c86093516a2ec448911525aca70b117619c5a86b2e626acd8a72ae0ccb58931cc4f513024d5d11a5e95132a61c29d3f0e24dcb295516a4943c89924e2a4a2854a626a40cb27c4995214c2a4b306524a14d392ba15e4847718724ac2869c92b5253ca1a7a0a9194928b32e24f43b97613e44a6a2224fca7ab209f9392ce474b597a8889e943484608b51124c44c843952bc832aa58fe2a4ab9352362f22a4b88712ba29cbd93f5ac5ac8d24e23aa1921345470830a328e4f97736e63c27c448991a24747722624c278631634ac51c898832866588891e3d8d7))))
(br 98
(br 168
(k 6 22 0x4d4b595d1664eca79690922dcbc87d25e30ca99710f22249c812e4082052f15e438abad62cc539522dc61828a8e06f60c4912f5e4d085949a94a5143e93d3025cca78b7186b888927210e534b891916e458754944a8b1)
(br 139
(k 8 24 0x4942e62dcb311e5fcad89525e10c29c9c9061e4106b295335c595231dc6183c85d9520f2598a6614242928d71214e54f0a518629c2789cada4d49d8bd4dc5882a53119420c2c45995e4e49782ccb74ec2b8598c615e55c4392f2e69a84186335c2bcc305b8af1ae58d6510630cc29732765c49f9392424bc851310aba4aadaf208718653a6e08f2cc9796b1164dc26e4d4909392625996e35c215632e64956f46421c6193722452ca993b1622f4408953325b4ae8d72aa4c52b)
(k 8 28 0xb0a8e4fca9137246ae9250f22d2b58b2b921d4a6824628e9295235c589754d4899216646ad2b3722ca318989472dc1524f53516e5c5531652464f5391391f41ae2ae95921296d49472d62dc4a8bd272978116349992425cc429952ca534a98a14f44e5470bd48cc30604618c11764dca38d22a42ca6a1e4ca897ad69d848c6f2c24acb88c3272a78098aca499571961bca19972765498524630ca7a6a44c95895a72c4821c898793122dc618b129e22c4a93b4fc1863c9692d654c6b87d2864dcae955226494b8a422cd7912f2240b34ec254cb09730c438a70cb5ac2cc6192524c10e6195e5344c5210a29265484a9314bd352f21f495a322420c1996196579525943aa4a2dd5b)))
(br 139
(k 8 29 0x25415e2425ea6e52cbb13f27c43aa636c9888f0c60b9a4a4842e8ad32ea58952621e48893b1b627611e29caba624449f8bd29614a9b890aa6242644a58db51c1525d8bd13a23c5b8671fc4cab6312bf91b2cc2cc4389523223c1e4db20c2b627c9b97621c8d96b2a615c31ace16e6b88894b2ae9586d890a8e4ec49455c5b9652ea1192be5da62ad87f0ce598afafe14b51d5311135c5ac5dace2a659d6f0c64ad830830a92ccb295713259c88ac61552be5d9392625cc938990f24ac418ea16e4dd2f09b9764ac9a88f22411e29caaab64ac5b91127249c9a96209ba42474a7127494a793b2221746d87930c4c523)
(br 93
(br 158
(br 136
(k 6 15 0x56d1d08f48c9a95519650c23a8c9352cc3c854d192b650d2514f2f427c5ea5e2724d4c3092a862d52b0b10711e521)
(br 142
(k 8 24 0x2a4ab83884a8a25782dc929572a456a7e1025389f9222c42be5d4cb22415e929132f2b485494d0cb0ea18cb5242254449261661b66892328e2dc5892126a2453b07f1b6484b99451622dcbca7215710e548549a225cba8549224ec2a4499430a916e6584f9661266d8a8979564345392d41062b4489710c26895e0625885794e2a8548d12f41b62dc4086f21ca68b50af24c3a97512e15e5645a92215e538b10a72f44fc8924224ab4857a764e46907722613e5986912f0c625c3d89f0de5785316e24c6b8f225e28c5b8a932a13e2dc3d8610de1341892508f1a45895e0aa499a903a8a716628cc084d495692762f49c98212e29c6d8b714627c498b50af23cc3)
(k 8 34 0x4c427c5a9452b255432d2b15e25432c21d653442d4db15730c4ac464d14ed2f0db2769b88c96635ea7854a4229c1572a650cd14645889109d6a4578610de276549510b5574cc8b724258432ca728e2ea4ac4ed8719650cb08630db484379772ba2dca3ad22869782753b256a689086893a29c518b513e6188c868ab23c88c82dc9093a254588a91822bca89554ecbb890aa60b52ae565196a4a389153c30c979262ea604890af05513a0a921c44aca32c6897329a2d4608d21572442d49535098868996464152988b72a2514b3aae30c9da5e52c25e8c96d28a52c4899319651c89a6e5cc5998124229d79031a4213a48457ca795e4bc5a831a4a548929261525656502cab23a84a9214ec44a4613e2626894f24a24a6d8b32e256d390234af20c2c91312b2cc548cb182544a793716e0aa484a7068a625653b1791e4bd)))
(br 173
(k 7 19 0x589250d70754948c9b627c4a89c92530e5983184085993e9d8753443455f0b750c12a988a92ca5145b8db2f416e2f457caf4744996528a13f55cb29454651306d92e35c478474db494a396b5344dc9296b11d32c5e8d71262dcb894d48425e50c588bd1252dca90fa4e4449892da5155d059a4a36d111391313444ed192aa226929454ac232256ae9b6484af91328aa78144b31462f4a7)
(k 8 23 0x5789325e474b4a622e225eb3897a8615a5994f0a2aae52d2b0579ae4ac978632ca15e9194f36c1e4754949d8a298923a15e5989aa7629cd08813444ac8909a85a92b4bc688a5a76274a912a4e449489166658b109a94f13529e1d52323a29c498c34c559036cb9a762aea19531268e8aba5629c474c306ba3aa285988e9a223a658db256928a2aca53d190bd9b635c4a8b32ee32c4494f2ce4fcaa95d2724d4a9861977494a18a74dc1c45a85494e1e44e4d12f41a29b92f196126b5891a762ca9a89a9060c326a8e95931e59425d2f24655c9da861430b2bc9662621529a8db166c38274a192f32a688b744c0ee5795111a30c4f9352d63c88993b57454ca293553c3444f8b30ee55c6d97925e2868994f2460d12bc7509f95265a4a22610e92912a381ae24a8ca7e4bc619232721eca39352da57431227ca59122a68ca5613e5389599650c4649192a5655117a48511)))
(br 88
(k 8 25 0x44c5ba8e1b632c9b89f28a54d190db444485551512cc464a191b29a554a717948c1695ad372429a84e537574116448791322a42bd4d18251491a5626a464a19532462dc898a1a9a514ada9e2422242f42f5231111211d4b711230e31a5144995d29a908872a4a70a949c958604b999922c8e8ea97a444ac9750c2535350449522ea9a9672725749592755c2a62dca765444cdb1810f217a9088932a544599132365c4b495729a4dc5492726aa78b49a91b6152a7854a4651456927112474aca760cb28655c538932e69a8af15f4744d49ca2251459c9094529ebca3209317a2cd8735236c4e94532a48c2f4889615649c891af249c9d92b3049789a8db03193b28e54953474288751422748889127220c35c9a92e21c2849f0a929c5786597a49c5652b2d53d09194f28e57cca94d2764dca18a91194bc489274f4a28cb2260a18d229c288872d28ca6a2f565)
(br 173
(k 6 19 0x13e05ea7a5b8910aa344590d22b23592b0aca7a46868aa20ea8c85b9522b24654d1111994bc8c86d89f3125e4519194944ad1313b4849d1591e428c990a723224c89)
(br 136
(k 7 23 0xa989d02ca3a0aa465395e42f55d1221c49d822ca74ac14e958d223a1a495b0e12329d4f08eaa660c9595d1225dc9193b46c21cdb12b1e44652f0488bd4e52112b17a5a8bc8a722453cb38b53164fc4784394e604a191d4d42cc48a4a9e969)
(br 94
(k 7 24 0x9896b1a2272b38611535a4ab91b1794fcbe9712da2344c54d28a574a789082dca90a94dc598cb0a1a7eac9391862b268a3a9e848d3d49c2d2147186554a98b51a48712a9e9b52d653c519393125643ea6a12a1529888e90e4dd51028d311fc15a3f90e574a792324e26a46932195564b4a5614734565)
(br 83
(br 178
(k 6 18 0x5449c96123235ca194f1960d496751d255c44a96b28a27a98898abe564938af8b50fe2dca293537254cca9512969194d)
(k 8 27 0x54a3a0610d28e8852cc870ea6545a51b11a2a693852a42224a7a8e16328628c2b8a50de2248ca3a49c8d8732a635ca792b57c3056b1471ec6589093f19657c16628a6a0471794fc909710e62b44488b13e2d49aa3a1193022253532d3d2dc4d49c89c93551c5b8508812cc3689f1961223492b11a15e8c9862a64e4a29590c0ae218439939112464c18ab9ae8e88ea6227a9085bb1e26a618751355ac08728e4d4b5ae646d1d57c4f92b196234931a126a53c9298d2d2564c088e93151cae88e8a14844e89cb1e67459c4d48d9272fe4dca795d1466195355c0b427a9a8a12ba4dcb49792b2a39964ac304755342ce9891b12a53cb495f27a30c449590a390e50c1664399529a5644498724e1bca196b2be4fc3daa627c284a396b0b428cc31a2232578cb47446475256a881d52101d4cb3443f9533024fc5b82a4cb29a90a7a29a9a99d12163cab89aa4a27a44a4615e2cc4d42bc6b30c498988c348c99))
(k 8 22 0x30c598b516d2b25eca89714ec548518af0f618c3a86f0a2204429132fa594659a227ebc86655904ecc316a2546929e9a89193e51c2d51309532c55cd127e0d250c4b89516e35cc18cb4bc0e21ac684d12fa9a84f90e0b31654d0d75b51916715d5657914f06d96e9d89aabe26aab8afa8e16e4394d25e54a620b315506b8f6d49993565b8af4d41c9791a265453d2325624437a421592da50ca89612364bc93a6a5e49599528e48c488f20b24482ae30da924259ca1871112152578b528e2cc690ea2e2ca94d2f22ae508a8a465cd25))))))))))))
(br 141
(br 98
(k 1 0 0x0)
(br 155
(k 1 0 0x0)
(br 152
(k 1 0 0x0)
(br 146
(k 1 0 0x0)
(br 136
(br 111
(k 1 0 0x0)
(br 107
(k 7 30 0x8986d83f8fa8f92b0b351c448850a31b6a093325e4844d89709b244528ad027a4cc97654aa91323e474a1844a6a23251811ca72141122a89721c474ad12728429c9115e2ccdb28e1c43b89b2d40de9491609136d2308108914226c4a85391626a8e88e946162979214f4898af2dc36c9791f16648c4d88d1421e43f89196e8a811f2d4938852243886f26644c0c650c892444b83ea3223e5388d12a6d8a5166284579212ac49cb18b32f65cd17)
(k 8 32 0x17315e14e4887105513d12a24caf94e36c4698214e24e608d20a12f49705397a568790552251f0bd26c2865a85ea7229c6094107151c5987930e224a986d88949d2b1392ce50d130c124e8c8518631222d44b87125e2743c9691121ec8c965163524a9895a4e0a736d3f25a4ec4bd15246a7827a8c9b6998a188d3222843896926625c4da4211f36c8105e8712d24f4949192d6162a095e49c60879102224d30a395e48cc394116a1dc3692727624c598971024cccb0db0954bca38a51552cc9a91d22a484b7093232618504b722c1152c56313a36c938949a60d32c4b31355d434d470db30cb385892a18644849da930517)))
(k 1 0 0x0))))))
(br 136
(br 143
(br 99
(br 111
(k 6 21 0xb69424843583f8d218c899812b22ec408479661ec468c096d2b22cc951292421fc5088727e2cc5594725652897093942224a7097a9221c9e97111a4842948126a2324a93f1551c4ac87512e0e4598a70b2ba879)
(br 83
(k 8 21 0x1221244a86d9271144683aab22d40fe698a527e112a888d2460b2ba94305963ca10a12425e8699822462426d93d1a42549a95924e48445ca11261ac9e8b60ea2448b8ac8ba9424f85724e2d42249094a2f42f43a92614a3d816c95305390bd13315524d5f08d5ac448510d345c3d844a4650d6306dabe45c4987746436c48c4692b2424f8930ae4d45a860a321b669869a4e12a5288c8db45d291192cc484918d309750c9988309558c4f46713915a488284418930ce6d9292b20c81ccd323249c5307f1a6598238f6304ab)
(br 90
(k 7 20 0x8927e04494a438a8956389491334d4508a185d48c8b89f16710e1769d88f26a11e9189f15e4fc2e9171828c85444d48114a8c96b12f48c42840ab227ca38a5a521d45089124c2849a89a9266d822436a3a24c36c43a6a304578752b29c838a2a1b652d270c2a724f44f92f28e59c8b8bd352664ac8712522ed13)
(br 139
(k 7 17 0x3f8af17a2cc4393f07f4d44d4ab17d16626ad49761a627e55444d4729e52c7f0712529a8be9a9086154598972ec4d479184296b6a761822bc568ea14a30412e4495a5545793f0894d4370484d35249aa2a1292923f88922a9282bc5986515a3f8750d31a41fd351352ec8a88a1825d519)
(k 8 28 0x1055d3322143a8932422448e8bd0e21b60e25592310a1a45749510211211a509210d227e4a85111e1ec3a87918435834cab2f44ac2992607b1fd5902ad79184c787b30457c524532940a66d8d48712325644b94924263cab0db1143c8b1a465d81566daa22e258c5ea7a504909274ec122308c14d53312f28e23c5d9872a24f46097955413b12a8c8a131e272b592b15a2ecac9494ccb30ae989224871792bc14c2ac890821c4d48973022bc3d8bb0479276548e8970ae51c4082990e2acad14910218c55875176488509264d45988d14b1a61ec5588127648c9a8aea5e6a4a4921295250a112259c3894f08a4d45588d12625c34d4915e5d434d594541a65687f12649c9a8af2522ec9f)))))
(br 111
(k 6 22 0xea2ac4984388c88945c3488ba7210e259731734d45186f1262ac9e9132b215e90929139292599762849f879)
(br 107
(br 101
(k 6 19 0x4a8a30e23e84fa8249c3f84987f24e1c44389719453d3d1124642cc8d15a2569988e92749424ca712f13e12a485350e249c4692212627c38919146918b5)
(br 96
(k 6 19 0x508852862243d84e54128c4a8af0b54649384cc7f2324f83f89aa8e4cc2393f29c2ec504a312629c92a461b69788e8d288e9593b06f0811f48c89f24e2769992514246827ca106b29c4487d1762a8d48a11354cd17)
(k 8 26 0x15e53c1266d8fe07d36c9115610e56836d334642c43f8430c221c339192244642247f45c1625992e0fe538518972423b88c939087224164910da468ac91d0de4843f9350d21123e86d14e51c4b89114a238449511664a49091912e1b6489351c44aca789aa2e1a4ab95115d27e998792b24745e53d07b29c4a4b693512f0821a5330fa2bcac91a039a9e48cb99132f21dc449432da9491d2b23892a0b111928255cad87924a1fc9315e23a538770911c44388d36c4196310229457d1312e2a8244db0a4a862869c9172c6319591422144b8ba9431462148993f49c50c4f90213527a5380c4b127c529650db1a45789746428c5789f2322a25d8ee08127c448a30ce5f4ba897142504a395b2ca57caa96315e2449295d22a5257909f1c421c6d89f2ccb5)))
(br 87
(br 86
(k 5 21 0x2765541849127e0a5173021c45293d286474929512321141fca119629cac8b5)
(br 140
(k 5 14 0x5516d27d392f2274ac95116614e6d858a561b6148712961b65c51d)
(br 56
(k 6 26 0x234958b1aa236c328ac97a55c9f8772866449aaba6345456d2fa5d42753d14312f544485351264f49faaa4742752507734c484615512b24949a91d27a0de6586b1263c853d3d454a08b5)
(k 8 24 0x7d27c22e21d492f4478ae9b64841e49d13d1253507d22e4a85e96609f18ccb041234272475353044d4928cb08d0aa5254f1352d4ae8a71493052919116a29d5907d09e8ae982294929412b25d91a194498a70952c4a4af20db2442909c8cb4d4ac91516654460b520530439224182f0d61dc2297a2866d9250d223c53845c469764a8469252cc12a589960fa608b212a234539421820f2a48550412348a83ca720f253c9c9622144e83d94a4741245549ca9e1dc4288d24a274590a72a2ac848c5da9e2ba6091d24a4fc2352914f50d790235390f2a791d0ee2a2ca8a794a3082954f1a420c4f892982d482ed172ce27c4388f14e1043b92214e45ca10a7a6a2849094b0a64fca18870aa44c9199630a21c6d91715148ca58d60a3122538a108730436d410d21e4525251214d53d1fc0b145c8e95110a2345997a23a1dc7f07f124499290d232c9288f27a274ac84f87516250858a8229cd3))))
(br 79
(br 90
(k 6 17 0x24847899a6a1dc21cab02ad1d29c439b659436cc122e8c891119106318274a749c56836c811464545688714a1449389d2cc4d452a5228452c9789f9172524d51911956471)
(br 55
(k 8 31 0x14625cbd11a464979230f611c428830ee23c608609261441e47515736c25c929171ac304810bd1542c44a9960753044a94e0a71d45e8950fa5583f8e205f34c979130c61c44686b1021f44b8558971fc890c11b649ca11192942822543885929e454bd2ae1dc938a51b645c559220b20fa5881d10a1dc408710f225c4888927457c9a8479660eea88a31172d611c630ce2c445c4487b1fc1dc8ba321660d64492e26a2443f93d2b25e8608db29c1463b88f1664cc8c87f24c1f43888932cbb)
(br 83
(k 7 20 0x1122ec12a5da4620c21cb31260e61fc3b89324223cd30b31949381c8fa12a6584388c97636c6993a0832c4698930b2194438b312a1f4659214a42464a96724a1ac9089d102528294d31965084e8872b44642465d8870fa448a123434c4e88912a4286989327223491095176214bd)
(br 172
(k 1 0 0x0)
(br 94
(k 7 32 0x176139256ae8553120ceaa8292e66d4d085112e2842c4a4a9e256c69791562921fcbb0791dc544699354544ada910a1a617c3592715632c9103f9422c47508a92715615ca09350ea3b8cb0bb4ac328921c47d0b68b22ec410d49511f42a88d0ab1c45754b27e214938d3142305291414745693d)
(k 8 28 0x328c12cc1dc608630e25e48c8870aa4e9150b323c4b93d29e1ac1489312a1d44484a89ca2e1fc57c8b9652949289fa9212a1483b8a511a1fc9788b92a14a2d88aada2924091d4d445cc127a09d2523ea325d83b81a62a88a4e49e92b0e62144a88d304a10b307d11e4945993d2ed4111914703c97f34c9c8951191fd1711e28cb311315444c3e88e0b64384192e02a9a6ae9353044ad1d1262846d92727a58853c1a69a84724255434d2b07f1e4bc92908949c998bb2c44b8224b11664089a8e2234509251f49e844a3a464cb0890a52328b95a0699274aca799618cab8570ee25c929792e236c468711421448b9221662542b88722623c9387f1062343b885122284ab))))))
(k 8 29 0xa116216620caa85894925248499a6a0525ed1924a5d8558329820fe24ccb0ee22448c558b12422144b89113a1bc6587314624c9505e9569382ac7f2cc2ad190468b32ec554b19572664fcc12322325a92145c0a896a448691b4af94929e5642a22b29f96a5245885122e4088eada59411c2aa4e0aa4782390a48411c9d12209991220c5ac5d92223c5531228c8c9214d407c950b52cc49cbd0bd1122c47f0b52842da4e41f15113cba86f17a4645988f0be24c428a1234db29c252909191c42564ec978590ee2b8598de4f43888514a2844e4db0a72743a8af9460a711a598790e21d49d8a325e9489cab23048c8630f623c9189311232cd3))))))
(br 137
(br 93
(br 111
(k 4 9 0x54c5949c8b4a828b8909262be4388ba5e48c224c7)
(br 107
(k 7 22 0x21c892b24e415a484a3a661568b8ae90e304518931025b83a8fa0c14cc8d0ada5a5647114125a4e5550aaa7250d2925612f1853d1332564bc25a5297d0ea20c5992b45c478de12f23a4f4b72d44a52509ea7e2cca98a525645c2ad251464a519)
(k 8 26 0x3588f23209695923c358b54bca5923096ab2594b4929232998a594a28245d39079484b711904d9852328ba524acaf0a995d45cbb9973124e495aea27e296594b88812ba4848f14a4ac4b497a9e4cca0a4a11749452d292725dcba9331f44cd1d04952915a52c16ea58790e25f49292b13e2449f981624a0a2eaa88c9391b65cc8706d8a091923c5e96e27eaa8952569e84f46b2be6248e87d1175542dd21256a38929692ea484999472824e44695d2aa598254db50c0de9980cd330de11c4983092a9f84796a29421c9b09b1ac4cd2913f554598aa83488f24a5ba2e09f286625632ea0ee8e9872aa4fc59a8e6389c93301dca0a5a5b88d15e5bca996928e4ac2492325225a48ccb8832de23c4d87d15a4ac8c94b1224cd3945c2f91d27a5f56d)))
(br 111
(k 4 10 0x359622d42665b93924e45c3e883256598c7)
(br 148
(k 8 27 0x2664e9210cea794b0b151c5988325613e30417f5541ad732be5c44792f1a4b29bd1394b44f85889d0b322ca501e4af09522cb113a57cad9535b4112a3a66185574bcb025ba2e1f42dccb0aa9471824ac4691945c3e9ae15e4bca59392866a4ac97a2424bc931430c145c4588f0ab1bc2ac7f053d5d154aa99924e4844a94225eac899860a2e1dc9592f2b222c8d06712a27ca18452424aca51472f4598af31c0daaa8b315e20c4d97b1261552945987d17a17ad48934e4a58ae89d2f22bc508c7166b2857a5617aa19192d40969b697a9e1ae45a7a296112a395327a2ba5b9431b635d25)
(k 8 29 0x24299834c9096e2bc1465889d1ae2d46f0ab22d59045962448a395545c51c24cb716a554a595329e34c579170554db22e5b8cb1172cc5e88b9a628ed296216eb4822492869a662f4b70e222c3e84cc8945ca78998c10b332c2ccd32962bca78fe24ab487727c2dc5a848a2e0f25788b8d7694495e44f44cc9d23416e1a53315e4d8699592564fcc895b12223c6b897a7a5d48e92d2aa70446a7216e54c05a4892dc5e9874ccbca8255c2dd232de5c49588d1ae584b294b2a68b95529eb684e45e9622cca59210d713634c2b87f24a9faf625e1ae9992129e22c5e89d50c22e9c92162451c2acb731c05bae28b95929e24d33024c8b93e20d330ee5bc43822d3335cba9692729f899aca162a9896a561ae6585998e2bd1908b9413122d48c88f2c527))))
(br 149
(br 111
(k 8 23 0x18e2c42c52913a1c42c8790d212931c8909f15e2c43c92111628c59a2a13e13e448a727a20c5984ed3d28e5a45995b2a24649518b1541ae448c713e2cc3894a14a2c628c978872721a47d1224f4b518914a1469493316612a8c8912aaca82cd1732e1ec518af06358c2f94f10e51cb12465d88c91549c2929995b2a221cc891525222c2ed3d14615f28e5da7659c3c8a1246b6813a59c7d27c4b88d14a15c268612aa4f43491514728c488a124231c4593907d1dcc3)
(br 107
(br 93
(k 7 26 0x9127e2bc3e8a70d61e4ba8c11620fa5185f14a15e4a86daa64d455c25c918672be4554f27a03f57c874ec08d544db1ec2cc46a8e2ea4d89f88c93355c931470a74fc999255bc25c4994727a2c43189b1bc5b49a92d10e26c8ca2e0e22b4998b1115266318934844a4246a7959282a888d32a1391f49b15d3048e93d0db4545a4ad0a49b62449c8a527e21cb51211822d52519518e53d1916345d2f)
(br 99
(k 6 19 0xa72543589a96a49c235470a7122578710db45424c50a4208d1d41f8aba7e568578930d625c91a762668b856529242aa8484a722e5287915f14a2344f90e14e4cc9099328649ca79172cc24c8a9412462b52f)
(k 8 33 0x2544d4db25e48c3c89494932a1620b11f42f2464ec2296d0538fa609a52b2a78ca93555c4e4b495950425c7923a495510a192326d3f14f4b426c9f844a5e1dc6594112a9e863cb509f3052709b29e4a51903185b2deb199324e1cc4a9770ccabe32c5084724e66cbb99327c29da5306295331161164cd1705512727d4701f49f2c52111a26a38855d5f27a4fca18a72762845187111a2144589728e14e4f89496a2bc529662ae4643c9550c61369f86091a654a08609414bc928a111922c26c910e225c5292612e0db55ca792f27a0dc3893621493899a864844384490225ed685a94e22e36c9397525a164910588c65189e9162b24bc3e89a1123c8b3126235150910cb4cc47465a2a4f43c8af16655429d39162294ad)))
(br 99
(k 8 31 0x34ca727a909570b60d351d690d358c34d893425ecb6869aa20a734c8915526c2f43aa8628e288aea724ec4392f090a5e2425389eabe2ba9f87926614a2d52515915934d512865b529097a52a782255d2664b49e92512e1a45789b0894bc5694329e2d47112908e9a82292149c09314e6996d1291a5470a750c1d4ad0712249a89b13d25e5a8ce8508d2938914544fc51d5f136144439150be53ca48d324e5984fcdb25e8c8a484d95d13e2bc1c435a964552925a49c4893306da2ac58a592951c8c8b345c2d44183886b14f234ad0a18d627c9992129e4fca512625416ca711911c57c5a96614e0e2439361664544a55545cbb)
(br 73
(k 5 11 0x1470471e4348239825042f43192111a36c5908321c2525e9411c4274ad12a0bd20cbb)
(br 161
(k 5 18 0x2d46194124e4944544ba9e2743d86d035a5e504c19b617a408892ae4f45985e8b34fc9988b)
(br 139
(k 8 26 0x14b24aab82cc50a5236c4589164cb68ab8d312254c3195f11660c6daaa5789713969c36c6f2fe5d42cd2725a2be0c626caf35e34c61858a9e2844b8af8af14e1622f96629e0914d4dd87111a5792d10e57d7508d1a630c894540f255c5087b09b1492cc489621e8a71123049693927c224a3ace24a8c8cf8ae853ae24b460a9620c2788b2fe17c4b98f1b62aeaf8530b7b3a1e44588325a3d85bcdb60d330bb13532e53cc196f1425d4b6a9659c6d9190be1bc4a4a715d4cc6f4c10bd49c4cd2d25415526d5f1a6304a084da4a464619354bc0632cd4b1864bcb695f059a962929795e0c152ca08912da2748d0a4a6a554c495f2f661cdd9a716649cbfb06162292d796f2fe234af96d2baba830d2f22428497057a2a6d82f6979274549a8c112a504a39572aa29e2bcb31bc8c84fa5a1154d4aa94125ab38a494b4cd5b)
(k 8 24 0x1492be21c9786d89a66465c590c613ec493f0438c119534ca798329c9d9230f6234524c326659c38a8e15516634cae89b27618cb1266ac8a88aaa725d84a88b0c61c4468b312e2249c89b1763485085da923c89393318b2ed1909b1552ae51c5a9590b22855d24a34d290b50e29e89486d976294468d32464cc3687b1860fc2f8389551194d45689a9625b44d55d25a4f44bd672662249f1821864088b1664e827c5e84d8d630c2c9351a65795935e2ccb384f902224c4826a9222d15)))))))
(br 158
(k 8 24 0x16a50c0a74e48ea7e25e14e2f49c99f0812551d5e44e5730a109b29d632762868a98e1264557f0db29259c6997b2da4645593b13f57cbf89316e57825e5d89514e4794353c16ea79621962c6a7a520cb57c29d1d2869089088915d4a429d1529625265cbf9732f654c5b8b116a9c850a920a732d3f0a11dc2c4470d6a385a8a712a184378a30d62764a466c2f23a1bc59da913f4b49c91536c60c8a85d9b6524ca8951269784bcbb14e92818e4fcb50ce4b427cad15e1fcdb0f213e5884985a2ba9488e92a4ec4503d0be9254653f0db2dcb69a915f4b4bd93922a2cea881e9a92544fc8d15f0b1464cf95d27214c3797b2da455750b113f4cc5d89318e97ac62ce2c416e6d8a198e2ba948811221225d8464b52bab1a7e13e2ac488634ccb693b16c4b4b194902d93e9fa8e14f13628c558ad0bb29c2ecb723aaf9430a74e4bda4213313e4482cab2a09ae0db2dc9d04f8c729cdf)
(br 163
(k 5 22 0x14e5b8d31062b4bd96b0f2908892764d4a894326624c6592f063a5e1aca1a4616650cbb12128c2cd29)
(br 170
(k 5 24 0xb71dca08c311227c9489494e2cc569610b35cc4d54f1a649d1711631c9d8a319659ca1893)
(br 146
(k 8 39 0x4bc52c16aa4971302584b287b2ba55c9d94125a25c5286b2ec1e435a2a2b6454d712920c27e504969b6454a71228b82ba6d96e29d330a5a32b988b119176454488d731c25e102b4a9e29ea586b0d74ec56d651295cc4589498e504a4af618222427e58cbc976978a725252c4589d2e6a88d311513a2bca587901121a453b2ab19232a65ba2eb388b82b51509f274db2764fd2718d25245449c9f91d31cb197150c50c5ecd721c2964bcc72526581ac97a2e704d7829d1736c639731ae21c659432ce5448ea6a1492ca22c949ae56c508a51222bca31270bb0b54a54b1824ec1a636d291362dcc893a59c639512864cc5691d146598a084ed330c7244de93549cae98927e5c4c089a9492ec5257905d8d21e4a548431c93)
(k 8 39 0x27e3022525a4358599625d4d797111223cce840af229eb9a965bc3a8b4a7e0a5a6a5d96f2e6b698d2fe0c312e1acd7ab65fd2f24e29e6b8adaa68b89aac213f24e588a325e52c3aa761a92da2c4ca93b27e8ba921665686bab259c9c91d12d1752d4c696527253c6198518e5255102ec4b4a756cc18b1ae61a625ccd8811161d4c68ad1765e49496125a588b395b4ec4bd3f2fe2c6a989c9b62e66b82dcb130a5fc5d8d71b64bc6993f0f25f43a8ad182634caa928b853863cc5aa2a9a3a1854755929e99826a4a82ecb311e29c9da9616e2245a96335e2ac3a8c1136b3897afe8b88714616e2b622c3498d2cc254df16359c45d2f15e1d4b12b22b4a893a2a61628e9960a7475430ac9ae684cc99531a62cbf9611122b2a980bb60d3f2d630d1d0d29592be5ac388da5593b2f6286da86bb2a162ba98b13f1b6b98a19a554c31ccb30aa888eada2748b9492ca4a4a7a4619635c93))))))))
(br 139
(br 137
(k 7 23 0x4e4c731445891176272594b107f1dc42896a3223e5789c89154c18a4b5391221dc68a9a29a514578b51422448f9552ba62452ab6112c084e53323e9084ccbb5842254113e2824ccab857a8a548c0896ada554a093a13a4c969)
(br 140
(k 7 27 0x14b08f204204870969452ca5f56315e2ac9c9768f8c32f226c37aa5a6615f2ecb10b10e44ad371451bc5fc55d2b26e9194d0588ae0e65d96326659c258c356c6a4a49691864dca68a6b2a978548af15621c4b8c31162cc2ecb14a42524ccbb2dc2149493e29220c2ec99a962ccd71490fa47d21)
(k 8 32 0x26e15d4dc3f9972ee4fcaf96b2a6979912fe2eaab95b302272b09831ae2cc4ad4b0ada6a5049c94b4ec30257a4232260cbaada272b9818d532424e4b98b32b620c61ace2b6aa8a592b4cc224909612b626499a5a18620cb18b32e65d4b395b2ca2662569495b52c439155242ec99899a924a89592d2f24a4a49632724844cd5351c4d4175210b19769c87308d5ccc1890a662c63083b94915660c4b8d10632cca397359c2c65d84491a4cd4b0bb0d61dc9a947242948a582e93918e2a42388911e418ab0e64844b9ab21c09e21c772e65a8549292721e42592b16a58cc18870b359d7f0b311e2bcb19732c41e4448a2a5e2044a9332e6344aa915242ca84e4bb48d1f)))
(br 137
(k 7 29 0x1522724f454a5e5355d14616a5c4a78992d6534c795e1e44f55324e22c47c988b54fc5347b0c74b44f89f93a2b28c831d1f59c25e9eabe2722ec409192625b82ecd118aa085a85da625643c88b1ae314244629715045ba2a0b72bd21062a42588a293d4ac594ab9711573143153f1322c48f967256ad8cd8a91a2998b3)
(k 8 37 0x9781bd8f18f51c664c1a462d22c45a9bd082664c88cea52154344691229a9610871322cc9487b12f30cc8a622d29084dc58932225734ac624932ca0c73064cca1879242cc8b32768f88f9212da22c4f8791364a4a9961246ac847c68a6a9e89188f9a2bc835d2b16e2cc3286d1021f42e86889f28c6388518a284449332ce25690a9217526e484a59834ac29d7d06f50cac89198e2cc544d11062429f93d2ee5acad8246638f62cc6893d2b25ac9f93712e5dc37a3e2569989f95635cb889590e49cb296709097635c4856729e4dca689b13e4fc544409a929656ca789db2a2fa51921306534919572529589da4e11f59d654bc2a49388f88910e9796b10257c47c955241029585d8a348c908b330c2bc4849d9ae5b85a9232522469f89b171344588b31162dc6195f29a27c934642046392727e26c41893a529685e53d25ea08b685192f47ca693d2ce4b4b29492e29c955))))))))))
(br 142
(br 132
(k 1 0 0x0)
(br 138
(k 1 0 0x0)
(br 105
(k 1 0 0x0)
(br 90
(k 1 0 0x0)
(br 162
(k 1 0 0x0)
(br 134
(k 1 0 0x0)
(br 129
(k 1 0 0x0)
(br 115
(br 99
(br 135
(k 7 24 0x10b14317724c1d5252e24fc4589f11f224c10b3a3e4888ca9e2ce9c8cf1331665d8770cf4ec15930459a166885d9061222eccb01f8c909318ca688925e9993b10e5c442cd12a446467a2e1468d824ca6a66344284cf1964b43a93d44c2a46888f1821f48d865a2e24d21)
(br 140
(k 1 1 0x101)
(br 141
(k 7 24 0x2a45d8a125e4ec9593f29655cad94d2aa5c4858888a92b6296a192b54461c2bca14a4544428bb2d2226549394b427e24e5f8af25e20c4b93d272688bb52425a644911292a49ca621511a25ad114844b517057d111111d485a661dc8b949304143484ab94d2562249f91712e57c5d9314cc7d0a897117a2b49397e5fc9f8af22e4a525)
(k 8 32 0xa195619e9c94f2d614f564b895526251ca0a962ae45ca78ab1963053d27e099a7232d434dc4045513d5a41a4b716957c4cd272920a122e2dc9c91124e909b62925649c9134bcad93b14929a5549894116933ca191726a5652b14942c42c95912061404449922028f842c658959822fc55cb091152442cb325e4f44ad1f0c13246d8a4a4221667a4e5e4ac88fa7224d510a8a1633c448c94b453c9c91723e23e24cd12a4061133404a115657c978cb27645c54a424fc56868a5a3244491f0da54495a520238b4a6693aa220c658b71362cc3e9312721368b84a8ad36c9493b15242c9697610b4d49f9431964ec9593d1b645d25))))
(br 135
(br 137
(k 4 10 0x9a91f1723243a92111632c448b7)
(br 93
(k 8 31 0x4d4a187d2b62446454f2629c89513327249cc69792cc38821d6b2ea184c494d054a769c99904cca73249ca365ec4fcb9059a663782151b42c4e4bd0c9272a1aa20a74c49a87d0ea6349e989342604ac87110635c449550f22f44d44494f059992a8982614bd9075a42e44d4a89825349ea4a0aa4ed611432629684ed3f216b8814730430a7e564950d21c4568a50c1135254891352a25c864a6215905150c34a7e55c4cd5b2da1594fd692765496115125ab889f93b4e519020d192aa244c113d2a44c54317252d1704aa665c427d592f25a4aa93919627a2e4d2a6a2aa9191b44429e9e9072aa24c519a115e3045c91b11750c919591a124417a21c22c9a92d13e289525ac215430a91b41ae458f21d429c910a945cacaf227a88835c0a44884713e46ca394e1bcb394b2a43c90708b0f25994311b68452d59222a883a8fa33d21)
(k 8 31 0x16609542c688c6ab24ec344b78551164c434535544578a696e1c4184990fa2f414f5441c9662f4268993428c8688a8a322f4b78ea2a2938aca4609aa6659a7210b4d428cd115e4e47f0184d1232858b717a35c8913e6086899e049a1648c9c868a6a599071ae4ec448f208ca16444679791464e4b32140ea8592214e27a21c3c96627c3f88928652c6789145c27a1466888529a4b4265390a720c3b9553044994722e41ca1a3618253c8d94348428c262859794fc1894310b24c3989f0a72249c84ed3948c42cb717a09d94b28c9c88b08921cc10f24bcbc8858fe24d350a30c635ca688117a264b4961126b8853d3d484266224858d12864844c97b28e2bc839828d885a2e548cb)))
(br 156
(k 5 22 0x26622c4f51329a4fc4c92517a8d8cb1b64ec919792a226c9492719e47c96919)
(br 137
(k 5 23 0x5c91113e9993510e534930fa53cc09712b21846489924a50426a459331463450122e4644491f)
(k 8 35 0xa919250caf8bd0fa2e448c8d8b91924c45492d2b650c1bd0b12b0a30de25449a36284548973441a28d8b925a254428a926e61c3b88f1ae2bc5d92313e3f8858c21a2448a892144448ca18ab26a4f49da9e20259982242bc85f9325041769186082aaa88c1244485874449293d17a15f42cd10aaa9224d070db21442ca904ed3f0b1aa260567304919370db4b4b795710a4ac90a62106304af46ca0841c694045994e05ea4291a5e0c10db4ac4dd2125e48cbc925262888990c126a36ca92c2564969414cc2422cc479430fa4fc9a96d2aa204a6891a92242525110fe342a083c8b92be5349d8bd1422ac3f88128223c85aa218464889302609251324b42ccd11529384fd3324a41c3ea522762424d4af89912256c9689e9922045097313f13d13d524c117225a948a1286858859a28d860a4e2cca0a2e33c8f919)))))
(k 1 0 0x0)))))))))
(br 115
(br 111
(br 93
(br 145
(k 7 27 0x12b1211664a91f25a0fa9a94b27a0d2464909070951d43d83f45c4649304ea324189094e22eae89090a28c4ad0f0a34242a417d2954c15e9091a27a4c4a50a34e414a59a821624484850928a28c9c9352564c4910b31215644191911229c9c90944445cac91924220c538a310a1ec468a52ba4e445d090da5f8548578a348435890911244448bf0892c4b9)
(br 157
(k 7 20 0x49c242a1a2e4cc2551f12129c879191672dc2a555039ad62dc6b10f136ac8908fa109484b30a92922dcac93d23298854a5220e2a535058c69262b488fa32242ac96d122224a092909f22e839620ba146529211625649e92926a41cb9019a4e41d47)
(k 8 30 0x2e51122e2b28c88b9525341ad290a920c9894126e244a384a9471225f88f94e14e25451cb92e62fc3593d117554a69410aa58c4e90f41c242a491f21e27c505190c25449c92940421c095505190550d64cc1f4b311927454c773125744aa2e0fa1c95114d43c45d070922a4b110a282908a711a24452ca88595242a4a510f4e445c58ca88af15627d1128e252839190912c4b94ac1624a9171221cc9c8551210b1444358a728e47c9c8b1a321b4a18c70b12a429c4304a9529984a92120d2b0a92e469095867172888932862668c84325a41c4e88b2722a2564a09392ce154aa94325221e4446387d23e544aa959274458b4a0e266545494042c4a914644909)))
(br 131
(k 1 1 0xa7)
(br 77
(k 5 24 0x12a939665a4ce88710650c9493911a4c49e88b9422a4908b1122264578b909d51ca88a7)
(br 95
(k 3 6 0x48c5894712613280891)
(br 73
(k 4 13 0x3c86b26a48523222404448b128652455891)
(k 8 42 0x4a84e41669798b2be639752964f4b489c8f22043b87b2844388d28e8084ea9216e504a2a3223e3889494e29445c891192a44f854a4695909132244041a3e8884b9022a4969174ac439530f250c4d4a328e5c87f005f2043b92e255190d2164528a126a4a48b95313e48c4a47d15222443a56404af89928e1fc488a32c406b14b27a59a022c490a56554a38b913228c50c871221664f84ea521fd2713910928c3f9352422544886b172444cf04c52b2dc8b8852f25a4a58a517221c4a9590d21c43c90911f2a44c89899e2443f88901f4b70972e4b328617c448870fe2445396713254c8b9012c4a3a1e0b108799e2a484a461e4b314224444880956162a8863ace51c8b03ba5233c8fa6e16245c4e4b928e1ec4191e27a1724acb329250c9a845a2e544a390111e5788b80f667a2243c3085c9025149684acb1464a4857a72162508a90ea1624e9552cca088ca622aa4ad2112a40533))))))
(br 132
(br 99
(br 133
(br 109
(k 6 25 0xa50521ccb886f0c61dc4b86112610e4a87d1164884893623e4483097a28c929290ea0ea5b89884e96e24c5187940467c3187b0a51dc5f82fa865d84988f1761764ccbf0e61d4c9)
(br 137
(k 7 21 0xad13a2e244965192304309930cf4cc4b581099ac2948671810915bc750458b35bc3996b2ca80899a8e0fe0c2478a913b26c52852956166cf8cf0cf13c5f8598a547d1712912264cd104495a0ea2ac47cad08e634c88a51125fc1d5892c6489012ca51d5d12d15a24499a4e2ce54c9ba2211249c6889d852a3e50c9696903095ab397f24e488a3b0228e4ec671474cc2945189b3240ab5c4912ce6045b8b32665bc938a51cd25)
(br 95
(k 8 29 0x4a9a7294254a30de23c2a86d0fa22c2948d0bb18c3244595a32c438949260932ec711272745e8ab18316545c4796f10e22cde85713a5ec3095d2e24fc1856733e1764d89d8b2a4e12cb58c92f6294184bd0ae17a46852a9a4fc5586f28c2344ecbb69c1764ec409170d2a48b28590943092d1742c6999271fc0f6a197b2e259c3b86112a2ca2ac5293b28c288cb17a5bc57c9d8470d2144469332de51c3793a23c3f89da2e2aa9389e0bd594a68a50a221caf94722e8089292d2c651c4d855abe534999751922049324416346c9691712622c4389b07a4cc92922146939810a512664929063404d10c92765145692d0bb1a2318bd13a236494b98870bb514b796b27e1442185317a4891709134256cb191925a5ac8b9590a2444b986352413d4764412251c3287d0e245cab09a204308c93041022b494a0214a648870fa0c96043691a1a22944f06b0c4164bb12922e4b49389d0c24a851901304b3)
(br 81
(br 186
(k 7 22 0x8943c6789d8b2ab658c449592a62c69689daaa176a1a3e2ce6589b14d2a2938a9a6e25aab84051f5ec50c5e52d1bc4ec5d8b2a6232c8095726ea28b3a66165205491372628882eccb0a915d2451f1a23248895329226d1b)
(k 8 24 0x574aa92d0ad8118eeb3859d5d4ec43853489236548478cf0d61d42b8e613b23d4347c495491674cc43c9f8a62cecf82950f25246c57d6333e54cab88711e4ec378ab32c1d4809292ee67c9993b2925546888f93b1ac344cf15a2a4b30649662445484891255caf85309d892a8a8f8d621e46ccb1711bc224cf12523c2454964425c46c911524049b033d7b5745485d1369b8166b3a3e4cc21c6f2924dc59d3f0ae26c678532225d92710113a184449552ca1dca496b29a27e8884ed3f46c27e6589767c2cd8f12d55c56c1cd0f57c236878d627e9b89b90f49c166408912b25c4bf8bb2665544490f22267832c2cd4343caf89e0de9488d8ad9315749b8a6a7e5fcc997b1520d6d0896a4e5ac1ad5f14d58c5551147d83))
(k 8 32 0x1521bc4b85f1160e654d1f0fa14a25c3d9312e25b95b08b23c21c930c12325ec4694d15255ca395122254c9394911e29a4992d2cc1cca18931664d854847cc91021bc479110c21c4951a233c3f9371222240e24387324c2548791132c0f66487711c0ea2ec489630ee21c3f88926e4a8be0a5324408d11224588088b1965b8648369664d84a8ba17b47c8d9431961fcaf93711e2244889b1ac2446303a887292404928732ccc117a266152318810b3324309632b56708f23e4448d92526e22443c5999658c21c9311626c9d06885baa68f8b31265589b83fa8627e4a51f3125545c53b11f4b49984491e12a1765490f12e4b42387d2aa658568b71ac59824d0f15a404810bb0ba9762ae8094d2248708fa5aae85582a4954a4d113b152a48568714942dc5d93727e5d4aa9490894cc408b344421c5b8a930559)))))
(br 137
(br 128
(br 147
(k 8 35 0x33ab594723e5548b9630a388b5745047d0e264cc69812de58c5056114a282aa8cf18b654dc8574bd15a25452955624349852ca45c689562aa60c439692e65b4c5aae282324b696512a5985045056b1a2614b295d2ad4f1414a45759b15356c0feae9732aa4848b8b314a23c878bf2de53ccb09514a324b29472da2743c8c12d256d1915d0b72aab592914a9c85596b1925f4bd9471a228cad93930a53c94a6616b136ae93315e2824596f15d58c5756115d55c6549d29e554528791923048c99b1a24853717d14a2ac878b71465aca395b2723452f)
(k 7 24 0x25e658b793950c4598b2aa16e6d84a96f5145589b31216561cbe90f2aa53c56871102154a096d312a989c94347c2869796f29e625710b3a52a384bd394dc5bca095528e53455a6611255ca397d1292a6a695560414ac9a2e08147d5d12926645d2115928a2046089f1162cc4d8b1967266514d28e60da28eb283d31a514c48690f2274a6a722ce9b89ba4260519))
(br 103
(k 7 21 0x13610628e488329662f22ce4d8710e61ad6d34428c4689d2241d58910223c222244c48690ce274ab0de2bc438772e259c3f88316626cad27614a8c8978a0a4e5c49285915a5644188d0de204949210c21a43c83b0b6464bd)
(br 140
(k 4 7 0x22e28c6d8bd09d2a455947)
(br 143
(k 8 30 0x2245b827c51aa61f4be9590952dc5e89393a4e451c1a54309d2dc4aaba29451c29892a86294911430acab18724e4a4339392362baa399b15c2fd7b02f8b70e65595929a5c49785d5271c4bdad614628e93ab625e30e5596f0ab1cc8d0a38be56ca9139143274224b72de9d81f47513a53cb59754845553315d3128b814cab10f2dc4085b0961ac469173124846484f8fe4185b87311eb3836891089254409211062f43c88b8811124844e53b13a5484e97e25a3a8c936c2a453cc111e20cb311b16b25e4dc4e46b2dc969410b661c9996f06b59c50d5b07536c51c9c8914942dd7d12143c93)
(k 8 25 0xb392245c908b8a521430b313621c26caf09e245390c24e8c9344324730c928e2449531222e484a39111464944790f25254d2714322e5283096e2f45686d8445271411250fe888cb54c254db0fa16e47827af21a126656ace12a4d8a308893a51cd14a44985592228e3087314a2f48909d15a408889472722f4a691b276184c11671a25344a49327225230868a76624c092716136c2524e94d45c46d6524209350c93894ace54cc596b2365d424d4d2725943084ea762f54713b56c67cc48ad4b42b41cd670b724cad92d22e6a47f13b2046089121e5495d)))))
(br 141
(br 96
(k 5 23 0x2dc9792747ca691110e18c3888fab624ea18bd13b2a4908998fe2542985f22e51c15649c9d2fc5788b)
(br 93
(k 8 29 0x26c9d85199623e43c9f95551c254ad26e1544e8a3ace1f42c84dc99a3e27628e939372fc11a5f95515150c2fc3126e15aba87d26617e3f9534e45c4a3a8a4944e4544a55344ec5fa622a247c93b2217e4d82fca528a28cae8a293a18c9b89b48421c5447117e5943f95329a49ccb14759c910518470ba224a192243c3f89b1962dc3797a1968b8488499332fc8787923ead84a84a9b6154cc8bd4a40610bc23a3e0870f60bca49552c65dcd784736c9089e14c5b8b288909c9b6c898317c569270ee26c034a764848315a5cc3195312649c4842947c999495d44cc3b89359c4a55b21e16e658438de2ce9b8ada2e548518b294a20cc29992725c43083a8951270e245ca52445d45d0611142c836c5f14a24c8b9552ce27e4d9521223e8418bf03126c4c4a523451c8f96e4dcc9)
(k 8 36 0x11f10e41843a7213a15147c929490a6164499550832ac9391258c3b92f0962943e9b61269988b05b9062949799623e3c88fab659c4e53715e11a574458552a2184388a524e5f88f931047ca54e4d124216e1545fa221e45789528c272418a925e4d88f89d1d44c4bd047ca326e524a193f0554cc5291207c3785f15e13a3f93111651cc897517e26cad0a894622c5e8af2b65348b94710e4bd0f143055a72156ae9270c28f8448a62f459caf09c93a1f4ae8a312e2f4db11f2a411220cab17c4ec7709d22c65917136488528a91b622ca38cb17e1fc5e91713640894854a3e28cc9)))
(br 109
(br 77
(k 3 5 0x404404970c949cb3893)
(br 64
(k 5 12 0x4f84f897a0245c2253b2661d41eca986310628c910a91125e8c947c498cb)
(br 143
(k 8 29 0x2b650cbb2660e602907a19c3f8e2489561a43a8448bf1ec368ae88e1542ec8d02987f2664a93e1223e84897a122318448bf12a53c9d0bf23c5749f89f2722744a96e1252244789d1dc2545d8710911564e90603a956489260832ec8c88f28c0bb484a50bf27c519011e42ec11a2557306a244a985d8a65ac9692f030aa25b9060be3d84193e2f63f82254313e5bc8f09d922c185e89128c5b43893a12251cc387b25e1fd210bb27e28c4792f4c42253308324ca909502ed51224a527229a3d88d17e2f44e87d0c61d414c0d64e8a550c549930a918c910bf56c50c79121276998488ee13b56ca349c14c2191725219cb98a90fe2864193325e23c3b8a7926176888184a540420c549461d4c9)
(k 7 26 0x17609117625429a8611c98a4e196b185d8fa0462f8752e618c4187725213a20c468b714a2f45d8472ba464929470ee4488f14326623c5787f17e808999252765cc978970c61d43b92915220cc91271cc4a4a312954cb3893))))
(br 161
(k 8 29 0x22e4bc204484a88a30de534cb4042047f16e25e5d4c18a51a24d864d114a46493702fd413062cc8b92949cc988b9922dcbb04048c92d29a27caa911176938a33064e4999964484ea4a25e4cca888d2f6254ad880a7e25eb887531224ea695d11213a888534cb28c4395343c32c9313f0bb45d1f092a66ac832d2f59c43c55a8e1271474841221f52116654ce2890ad6242d6a3e1512445d16e3242a65651f29e2b24e92d2b6a089b087a42b08544939522444d97b19254cc395529a5949c9412b61528c92d26ec194903889b2c260c9115a174d69592925f890a6214d47ca496130643ca792745cbb1211d42ed292ce4bd3b)
(br 77
(k 4 12 0xbb0cf28c4e8831664a4479592ce2aca392f)
(br 151
(k 6 30 0x3164889749c4a88311e43ca29392b25350109d304204a90a92349288912153cb389c93b47c2b47f1274a464a66242499470ab33c2d937)
(br 67
(k 5 14 0x10f02e90614a518b347ca484897e4dc658ada2e5d85da5210667881)
(k 8 31 0x4c4ac8aa9223249688924a59c16658c319c55d4a298b2a65f4158a08939220ee2445588d2a41ac2b0911e4a3106106a38388a9564564c947c24211c2e895192488630911c48c9832ce524bf028d412b21cc549312de1a43892132658c2fa3e1525e85ea1e13cc196e11214128a4651f16e53cac8cb1924c4a32925bca3a6e2422fd172ec45c59815645cde98d32c808cf2c254d27484ad94f14147c8788fab22621669392144446539065a429285d9415342ec2322426593129a5b50115e555171464e4a793b0809962a68f98d2aa0d62ed1714114154c9c94d2b49d88f166324608d149c524908d12344c48b952088a3e6352115a5ecb093923256ca78cb2924044093111e2cc688c954420c939390de554a497317a32c890bb564544930bd22e5cd0f0bb33d75044a762fc5788f13b1765988b126584ab87f222b389d94d17a166a48ab26e29e9095751d330b327647d29)))))))))
(br 93
(br 109
(br 100
(br 84
(k 7 29 0x2f22760834ed1f0ca59c9c96307a24c1a94325a0cc458c20aa3485f0f20ca288450438c2528850b20a70e4950952622443282207328c0dca70fe17c4995525a1a44f885332268278911c42624a8711462bc4589f14e948a891b09a18507)
(k 8 26 0x1722a2488752160a1a3e46c9d9232442944f8552fc1d46909f21403a3f8d60c68380e88eae87903894a28c450a501d01d29431901574830a309342cb31712224c4590610a8abaa18690ea28c2e4b32c21662fd112524942453116117ed68710a50ca3c88b12e9382022c9850921fca5464544ba9390e20ea9888f89248c0e8b8a8a49c998791224684cc5930a10a2d88b0f21244b8a71225747d0a70ea1e45293b2e25b41fd4d2c25ecc6959079514a08a325a03fa624b4a503fa3e53885a4e25c838538d61f491087151294538a32824b4471312229489891a24642c8b98d23e3884893125a48c469432524f8b29452828c8a187d12242c3186b10e25c419191292cc3490a2464cc47ca720e4a457d0b12e5a44c49495f45c528a340495))
(br 92
(br 143
(k 8 27 0x8914a3f91727616c318b301221c3a8830a524c3c8491564cca28a89652aa5742e87528a504cf9220ad946938711141fca71271461842a2a094e2a2598b88b3072a389f22e1e4504aaa5290857d4128a1149c96d29a634b288946429cb88a513e144558908ea2248d0610fe20c558750a20444e49128e17c28cae9230c6538ae88a2464f87114a4a49983a1654444490b0e22942882aae21848c8450f2d681fca18be5bc338a8a3652c50d2712941cbe9170674ec6643b14e48c998309290f2294a30512cc2143297d484a9)
(k 8 24 0xde166246518ab11224c56c8703f11d4f05387e3f8ad9734fc48c252a885124a379170e2444558aa246ae8bfa8e28648450d512221651b090abe3589f8ce16648caf0379663b85493e2165a4bd9332425bc579470d610e4fa4e1564849294f27e59c3794124618c3d9270910e6578268e21e42921c8852825282bc8518449c870af24c15ea1a5212311aa19672f24a44993e14a8597e1431fc918afa4a444a089f1472a29089087f5a41fc4691112418455a8a28250ca892229d07))
(br 84
(br 68
(k 5 15 0xa78a3a4e4a4d714714714a21c7f12235c9d8a317d29c5ed0b2668f917094afe83923)
(br 89
(k 6 15 0x26247c464a2a7605545d3306f56c42c332720a72628faa209ea388f93b17c19c3788749c484a69610a242c999172629489895e14a2ce4697d042918288952e20fc8b93b0ce1bcac86910a4a431)
(br 148
(k 6 20 0x308a7041882908591ae2f4144551474c43282d8e20b215c58c7b10e1e4419530d21bc5589306522c9089f17a3f83087126259c2f8ab16e1fc29c8b17a1a85394f4cc35d2709310e214a3)
(k 8 27 0x988d7296858650e2564af92d11b59c8b854c54d4515664ca19065649689f12d5ec4c5232968f8a191f08348d5b12311646ca885f11c9093909513a0fe468bd0f610c338af13e22c20c931312ad471312a293821657c55a3e4188c8cf94717a5f44f8ab47c2d9833aa524e19b12869892d2b62868b8a324249ca58a60f61461c9594cc0c24fc274672aa0fc4844506e48cb094925a28a60d1908753c50d5b20c8b9472ce22c9393313e9d8c897122e2544e981292246908908e2276a889f41c0dea984c50b20cb0898a4628c28c9114f21c23e41a760c264c4393f11f4eca887f56c5ec9695929258c4e93f1ae5852111b0f64849d8bfa9e47d170328f65941ec612a611a5e86f146244ac93b13e9988f86141ca7))))
(br 89
(k 1 0 0x0)
(br 72
(k 8 30 0x50c09f47c2b8692548395512620c9084f92150c2551b0de21c20d1712e13a578a384a87724e4854122e0ee4191b2944cc2864aa82b692d1c449c5796f09e4fc9d88b13e1cc4191f48c5182f8af09e1bc06c9723e08750c9f90624c518530531dc6314e0a3a365281ec4595b15e27c5324ebf83d9ae25a838ada4623e27d4310e15129c63126116558591fc23e4c4b991b10e4b48b92a23e1cc9d2c623ea18388861dc8389310628cae9495ac1d40629893311659c3992329414d2d1ae1f410e6b93a13aa282755d4441fc43a8609d4b5710a51641ec930a725c50c3a8a528d0b00e97e072908a18731461466b9232743282c8c20aa18c3f86b0b247c859312464183b8ea2021887d2342b6a191b28e5aca88972761545186b88747c858378ee41cbd)
(k 8 27 0xa194d20e464a793f2ba5a45182f83596e1566ba0224c4f88723649c2028c84993324ea09295443a8692542548d02ac7f2664e4aea0226619c3994f28641c308a220c56ca0829c7f5449d9070d620ca186747c2089f96f16c3c97a2922928086910a49c2ba2463f830a4e4cd1f06b45c2143920e5254113a494a513b20e42c8b84a98d464948a09292724296913a494a4ae23522864e89f8a3574ac86a4952baa08a0aea2343e955272495110aa07e2e65284aa6624ab4845a360b683899a8e24a2a86b8fe2f4591710ab2548892913e0f2c684911a4944e89984911a4644987f35c2ac4e89f2465544988d14a495070aa20c71))))))
(br 144
(br 96
(k 8 25 0x2e85b859a8e1c4a48bf26e28c318bca325f53b2661063f85ec87a765ac9f9372dea185c53b0ab10eac96b09d1a553034a4a93812a2443887517f274a5a3e46c2dc5d2d24c53b24e58496b1225a51d4111b6d446da1054a66504439712be625071272828884dd471432f43b88517228c5f8a712727cc4853a761063884989a2cc1669d95218c60ca3a32918b59230a25048d9892e2514ae91145c45c554ae93117552459d5927629d2310e24c1f4429672ba5f4a993b2aa2ac8f93f2dc2dd5f11746447d451435c501)
(br 141
(k 7 23 0x1332445e4bf820ca916e398b1ad6152b383126e5244d8bf0b732c2e93f2669d85497a27eaa84995317a59c9b9332865242f4a48a95d43a95d51c2764885e9524c52315f45c07347ca18970fa69c3b86f12aa28310ba32c0e654ace2aa9199515545c5548b31a5a52903a97a27525)
(br 131
(k 7 35 0x1292aa58c359752ba5248089b0ea9183a9014dc2585d14324c52891ad628626cc19752d2524ae96b2023c97d2e22aa50d590a945c8890f17252c9293f0a9094952aa8aca5a495331755042f4cf0a947c2e42754710a22cb9895136404be8a93124a48796f2c65c4ac9452ba1dc4fca0a96a881f853a8e574a496b21e4fca591f2a25b95f)
(br 147
(k 8 24 0x13310154c6fd4327e202aa94f09a57c1854718d2e44cd410a1aba3a832d550ee26ca79a126e60caf83ba8e266a08b30f24e8275372ee57ca393f16654ca794133c0d299a9614924440543166504549334ec2462029d8cf5743c84d0ea6142457d2821c4599316245b8ba9472965551f17326e4c4808af05f9694ec65aea2fa1084894757cc284e8c22a62e8b92aa1754ec99a822823785c8cb2661a847c4ea766143797d1662e48c87f1ae3c8b71336855109109128e1a45e9611669da4a09d17232c67a662543a89b0cf48cc1848a2e35c2e47716688929)
(k 8 26 0x50d172fa4644e89315f5545494729e56417aa192d2822f63a8989524cc8c8b928a1726795948c234b70998612a49f94513733c48d192be1792a45b975282134a593f2662348c8750e215267c4b93f2965742e9412b22454547c575014ec22e549a1136246808b732c25a1472a4c4a869193320225c8fa5212214324459a468885497123250cae8b70fe18cb38772de2eaac850d3b2ce5c4bf87f2de5645993e16e5e89dac60915fc4e9a92ba2dc6ba82554988a1a8e4fca5901252a883162dc3187517a57d5d2fa24428e5f4912ba5645baea4645f531048a3e5756b25a33d3b27e684aa8a1a4640432d170914450f11f1314ed25)))))
(br 139
(br 135
(k 6 23 0x232968b58baa662eaad93b4c4a592a33c266a696d196224b09532768086f0989615d42a88d0e23045c88908a624be879332614a996d1749f8b38a929612a649012fa1bd4509692a42c5493f0de262b390e10eaa911)
(br 95
(k 8 25 0x4e84cc32d492443f891afe2b43192949c8c84f8f257c2145299211a4184693606b524b913b03d8cb156939930f22b48b5743051b0569223250b0c11145244ed270b9464af87f1922528d84899613f244294c942c770c18ee4ec29e419164457112311f4ed431651364043d88315a2bc1ed270fe0f6888871432ac2ac50d112744050b0c24a41248d08327649c245430fa59c9194a4a810a9986b27c2496d2161843e86f15e2e24689b0951a43c8a194a2b4b3)
(br 55
(k 2 2 0x18d1b)
(br 165
(k 7 30 0x248730d615e53c5386789526ca184f48c23e50d0133e6a4b29812f266c4b92d2362e84ab1233eb18a0ad2286b88404915ac26e48afa3041acae9925544b4871232e44b4b3123171524a195234a4b4ca8c90c22f44494d2ca64479165202196b594326e6445253b282a28999271924dcaa97b2e24fc8fa2229e50c3385d0f62f48d88922240529)
(k 8 27 0x16b1190af26c9393128a64c59d432be15eb594f27e23223280a3e24629450d1f17b53c9393127e9d826c9122c47c56d231614cc9893f2a428a9194307e5bc9f891a6621c4b95f24e608299330c6464c795f0c22a49f99617a2944e8c11235ad1b07f14326660c91312514b88c107e4fd0b2524a84897204d95f286b388d27ca792723642c2788094a1a48f93f10e14a21c598af13e2448b332276b88528b30ee2bc3c8b213412925459ace4fc5789f2a4309920af254a188d232524af9330955ac2550b15d2468d8584911e4304b30955a45c8ea0af54d7d14124e47d11)))))
(br 94
(br 96
(k 7 21 0x910b30de0e45b9530e648c5ec1f53b13f42c8d8b30724193707f1dca312722c2cd470d212e4489f10b2322169f94129218c15d2bc7f1014fc4fd1929e56c20d1f1460fe998912960a22dd0b48c52499a0e2464645b94746c6e49193328e684b8a1e1755048c9a549c9511923614e2cd0b21c224a9)
(k 8 29 0x9189193625cb592a0825683995621c948174951840ee05b48c9293f21e46ccb0a62acb888d03920c5ac9b28ca38418b394350449c391416445053b1754c449d3307728c6e51b3125c4a88b191b26649d1f0af0a35d4a989f1964eca39335ac51c51a1e246584c89712a2246a3a8a4a8a1895050c7f09e2bd0136a224afa8254443891a3e4dc9282eb122829990f15346c28d0b07b2c6a38a3ae2a592214b06b48c8591b29e43c5751f1674fc52cab10e489291a403b93e51892b124ec4394b0a22bc50d47244349810c24a47907f0f2112246a58a712ca3952049d5b28a1fd230921849291b23254432c4d95127e4cd433121e4949463781063085b21e4fc278492342881fc492d220c950ea1a43e96e0a4a468091929a1f49c89fa522341e94524a5c4b08a30d21e559))
(br 89
(k 8 26 0x792a251c12a918930b66093b0a906f59ca5a165644cca32020632024a8650d25f849cc10f25444e93e33c29a8c830a5a24e928a3a3e266405230a510aac852a824441064a9270c227424c7d15252c1f8691466084a8c92964948891f28249ca889b0d2154468850f22b47519e15242c9393128e4948f9590a96652905294608588a428ea3044f89311a2a4b915921e49c9291119640464854a3e2bc874fc53428d292b23042d93924a2868f8af292216ae88fa8e1828886b282b8843c9992a42c8f856cba91a2941dc792222b49d8752962743e89513635c1e49f19e51811a5185192a1f4c924627c4e94e202ac9410b3a1612aba89fa8647c2553b1235641f45515252c3498212a3063787d2923042f88b19e2bc2a56b0d632d27044485104548a519e17ca48af13613c6089f0a520c4997214a24c59ca492750cac91125212a808c92825ac658af21d53)
(br 53
(k 1 0 0x0)
(br 60
(k 7 20 0x1230a68ada8e9f90b2b21bc9d8872a6b38b391b24e42d9110b47ce29751292765149991f38aa58a894608fa6632cc19272c61543e8971232fc5b55d2a62baa185656724e574a90912864a4a34fc9f15f286888888511062fc388809922b45c888922184d094b16450c7b)
(br 69
(k 6 18 0x244112918cb0e61bc512764cc4f86912d11946c2550f09542c938b0a4620d3f059ca58a24ec4f95952553149554a90c92fc48c5f8730922446b93321620caa98217e2e87d)
(br 81
(k 7 21 0x8592d2b25949c95b0615343048918b47c4fc3091f2a627d3310a2aca913340421e47c999312a635ca90ea544d089531213f2a5431364892515b0c22e45fa522ce2fd410bf296152918a4a16216d09332ea938a8827e98ace50c5588342c6b95b1314a48f97546c64511)
(k 8 25 0x2bc50c29a60a462ce658fe4c48d832d4924421658caca7e2cea39912a6a285650b43c0c24aa0e4e42cec597b2da48d1f08313f2625cc952460dca795321e50d3b24e0e228a28a4688514e24452ace47ca993b1062ac9387b4cc2923f9592d65349c92d06e56ca79430b6252918cb20e51c62d1f08f9229d94526643d4b09f88589346d6715e53cc693920e2966343793b4a4bd92d2ba232998a18d748c48c43a3e29641ca992343c4182947111a4e49194920eac89d86ba6623e9188351c4f03f9510f624ea7887144108c10aa134349595d4145524c5891a661470b21f488a668388f991306ad88396e57c939431529f90f2a60954cca489b24a4449188f92324a608648fa15265ab25d49f))))))))))
(br 96
(br 133
(br 89
(k 8 27 0x28c64a7e2a423eb297b43cc0830ade262b488fb2255c232879310e650d2d0455744fc54c51867265230a99164984c55325aa588784c50f28c50d332f422c5186712e52c6b0a334417c5186b52427e47cab8ab296b286b44460453d4b1ae2652514914635cab94f0be1bc4b50f49c23253d332224b4988a4a4e1268f843ca33457510f09752454d3129a8b8296a993f26245c4c51143c2a56b1255642053b24e438458c922e405130810239164e8d12ce2ac2dc9313f20c35d452e21166483da2e28cbf)
(k 8 26 0x7d29c4e85e90264ca59270c613a0d28085f22c338b892213a404ba9261465c85bab22024c84892e12251c2c6519013442f9561253448712528a20c28d710d158c408951324cd1308f90655c2c9432e24dc9396729644ca906894e14554c9693128c4ec6b12650c4ba1e03e946444a72b20b717a59c88a3eb18670a32445254b09351c9b88c8b726280841a869f88788145c1a23d822c809a224cac9110c65593f16e1343e8670d109a408998a30c64044a8b71264fc9193a264bf0b707545cc913726624c9286b24e5644c88312e2fcd7))
(br 128
(k 8 25 0x12f14749c18c18c8b2d61d4a588919256c4648795328e5aca593315d0c65b4aa88f21e5f52709322c5ecb69552721c828c7521e214b72cc464b689129621e59887a86a685243d88b14928e59cac94d11eae893a1e2fc18c5b2cc43c9314e4c8484ac96d22c8ca7e9184652347c32649c428a69594e49896f12250c4fd5714f4849990f2969192f28a9d85e88b2da6e4208750c249cc48892b63244c8fe23e5590705f8f622c2745f86517a1f44889511c1bcaf14d0c21c8a725e25c6484b8aa224278870ba5ec3fa2e1c4276246a19464cc8c94b24e26409d485272964ccaa9712ac4652f0919a2a6893a2e049a42a188b1892ba47c4e8b74e45f53312752c9d92f11910f2dd450bd0934654d2cd130bd0c994b276a39174855f)
(br 143
(k 8 22 0x12109317a25e35ca32725351b28216e9d853ade1221251fc4896712a4ec225430de0a34e4428952a65ba3629cd109119c4f88983f87313e4e4519564ecb29b10a324a4b45496d192594a3af635d2712f1523246b94728a4eca192e17a4850f09da2654d3313b4fc14e9d89d97a1ec3585b9a2918a985bd3f4ec2754b0b71ac9788c97e27ea19211212ac3d8872260e643c9292d2725949f93b2329385595b2f41524e9a224e4b89187b10e2ac54d1324cb308c8972cd17)
(k 8 30 0x464bd85515653c839372422045f849cac85526252c9d95529e0a30470d622d272754908cab629e9da1e21e56d3f2cc25a91a4214643c6b95225e4854313b44c13a5993b3443882a4a71fc28e1112cd270fe4bd210ba4e4b29532ac48d4d0d721e50c938d12248389f8d10be5bc8386b15e2fc8992146c0a9485132320908ea59a4612a878a39234fc4fca9a9a4982465190643c9094726e35c4f907296254558890c25e8578bf13e4fc494969552969092757c04eac64b455a3250cc79112cc878aaa463243887f2be5ec8d8890ba8ba6621e204b7))))
(br 84
(br 133
(br 109
(k 8 30 0xa5867c948fe51d1b11f1969f8b0a4613f2dc236989232ae6b94e1ae9689885349c35c658532be51cad87b29649c318730ca21c4a88f22625c4d8ce27e5185389b11e2a25197216e4a44491f0ca4c43d89b1c420cd108b11223cc69452962e4438a316432c5387b11e4e8a38939ae5982be658a792e5bc9689510a274d72265543787127e164518b91a29989892310e5548f9271462465391325a344910b913625c658671164c49307f16f4cc29c8f14315cad94717124c4cd4f2960be2ccb895b29e26d3f13f2be5ad1f04d48c8983286d1311c4d488111a4c95708faa25558d11b11b1224c91303f94644c630e40e455ca74b4262bca2e32247ca884cd6523e4fd1922e2a2be84991329eb88c208faa29893349c46c4cd730be25c50cb09554c4a28554a4c9)
(k 8 31 0x47c4992727639825249992144338110b225c2b86125414624d3f43ca49471221465681f8990a22443d89326c2554b07f22c184b302dc734c448d4f29a12d325290c925a4a56709f9922dc4ca32126479371360399a22cd310c91444d8850d21849516723632cad93723e5344690f5544a43095a11f24618c204379711321849694b0e653cba9234c44794653491098922a494e0a312e23c499963c83d94b0715646893a0950be51ca587714e47c9b9672922b44796e448a392d24e16ea4859a621c4489ae12251c8d87f23e2ccab04a4c90cb3445989d2d64aa2e30623e8788f296102ad87f0d217c4d96707a4dca186719614e568512d6164558d728e2444497a21e1364090e0e62921668c90f11f46c93853a5a4a420cd114a23e4494623e5b859a861644d87915651cb90b31220e232468a5220ca39190ab4cd13))
(br 143
(k 8 28 0x4997d344b383f89c9212ac4b96707728c5996d2dc9985baa62365389f0a348c6b89191b43c1a2918972365ac3c94310644ca3848926648252919462e499a7e0259461463d9072ea0f44192f29c2f88f0ce25ca99270a89922e53310e2ac2dd210f227c89a761511194eca328e4bc2785b26620c3c8510e2244438ab22435c544b32b40962dca321e48c338ad11e51c448911211ec4f8d70f244cbd08945c20c5b88706e19c06d3249797d242214a70632043c87b12a1cc2c86717d1ae5544892132656ca192325a4a4830338c25b9460b65589f0ab146938244892f427228c4ca5204aa520f45293946c3c95b20c4396714e24449c9f0a313e648bdb5214ebe8519134bc4fd230b94cc29d171fc44c2525199227cb788328e2dc5e91e23651c5386894644c9992610e4ec408b924e19c2c8b724251c419661ae254478830ce1c490933274db)
(br 94
(k 6 27 0x2620afa626d87311225ea886d8c2116a388c906116a788da6e56cd70972b42429194628e45c9b10e43c4f90729c489430f216455913)
(br 148
(k 8 23 0x14e324b334435c9f89d2dca892f0d7106086518670b21dd1b0db49ca193708f41c36cab12744c27c710a726c28cad0db0b21ae9188309d41c648ad0539ae4a89f83f9b68d850d1b5c40c2538ab45c2b51311b2726884a92f246988568f228ccb05f23644c36c3684194619c4f88d9ae07f36c7103713a23c9191313e25c2a9965b8ad0ab45c4d8872242366489910a2545693720e274898b71565786d8939232261568d88e25c3384691e0d45985915a5c84d8b72461b65785784ba0e08e5381dd1b20e5bca792313e4fc4b95514e5b89b3440592dd132ac41c8f08da26564a58db2a24fc9692f15541c918a74842aa8d9070b212a5b88d90623c9192113e65836ccb35c196a88712b41966d88729e23c4593714e35c4f8ad15e1842aa8d96e988899212a24fc3448b2cc93)
(k 8 33 0x12f13109f94d584aa9592722da46cd126e4c446d5f0c91345694e51c2cc9d87f236534464b2a7e9789f8b78850f6598f213b2cd4909545c90a660a5344af1330918c643c0d88328cb9136123099a62514ac94d2be45c9d89892227c1cace2464cd2f1313442ae9986127620c4b8a356c59d490a32765bcbd93f27252cab89753c9089d830a466581bd2312e5994e50cdb036c5194e5c9120c611b51c32d3b26e564a794e1e49088929226636c4d972a88ab0648b94cd0710e0b359d1324e0b306128a4b4aaac22ac2ccdb0ab48427cac9a121e14419c79236254d113b51c2b5134cc578871364e848cdb20e52cb7)))))
(br 109
(br 91
(k 4 14 0x4d86129e14cb785f11a544a994b24e46c47871)
(br 168
(k 5 17 0x27449a3614c244d70e25cc4a95b28653c5e94113623c808b3)
(k 8 34 0xaa97e51cae92617e2748d12153c519532960c924a498b897b2aa2449c89d22259cab9932ba8994125e2554309f0fe2546b02f91b2ba484989492aa27493282254a593f18c14759d5f29c2869995709357ca395d56c11aaa89d45c286af9ae049a668988d2cc0ea4ea4603e9662e4988971ae1e5291323249b11314e45c1d52113e255190610ea5e8654bd09b09a2fc4280935627c3e84291a10a2c8d10ae06a234750d617a654b686d26627cd588d12c5fc46b1228d232be122a283a8a34a45282c93a0fe50c610248852665f44a86113f59d2314a2fc46966046a465f8f21234a4529922ae98834497a46908948bf09911a4849b1c40fe3455f29e29c5289d0f25244295512e5744d85e89629e6484e91a192a28be95d4841fd310991923183449b19259a2e0954cc529491234e45e8a3046a2e2f4a2a7e25cb49214650106ba66344898751366d44b91b2ba27d27)))
(br 137
(k 8 29 0xbd2644295549cbf83515a28e4e88322259c308318a3901266624ae86110611c439a2294909662341b348cbd24451c711721222cc2140a61c9361ecd110e166528ad1321665e48b83d242244af8610f221c4697a132998358e2091444b6ae209f1f43c9211721ec2c8ad0c613e358fe2725b43989914717aae9550b24044f9212be4cd6703e93641893a1e678378a51a21e4358b30bd2648b033ca0a4e52c4a8a52f2ae95528a4b49295f252444b8848a4225233c3f9411562544c93a13a5f91b0b34cc468b928c27c4e4a194d2e25149696724a13a948a58fe2869985f3442e51b0cf294468ad12a2648788b24c0979329399e244418ab08d5b4499110e217aaf895067a7221eaf894a8e68868a8646c45aa609d19e4c8932364843c871464146ab94b17248451d5d11e5545690f2a61728d96e0ad1325c50111a43c519392ca51c28d332a6244c9)
(br 85
(k 3 5 0x4e8b73446b8bd)
(br 141
(k 4 13 0x48464829c6485126c3e8a51266892716e1c43c899)
(br 131
(k 1 0 0x0)
(br 139
(k 5 16 0x2664c94b11e53c52d4312e27c3248b1011a24d92110e2541ec1d49b12a33c9d1232e4464a7)
(k 8 45 0x5e8cf0c601646b2324bd010564e4b89612621cd4925a1949289711e234428612a64fc3a80fa24a022b43384e8ea4b49286110a1eccf13f43c0f64e92d2625349288f12e294d1052435845056535010c62341b4750f69194521e53c969252862f4a98679013125344b925344790cf44449d510bd99e404b895125e949660c64180a317e809450c2919590991e48796618c8895122c5b81d44cca30ca9f8ad0f623c4189b2ba5c4c90e211a5c82f4bf19e20c468d711e4cc4e9221461323248898948caf87b2ba26c6889129c43826d0111a2749489903586148c878852cc3c87116e4a819e1e49948c4294725226c4191113a4fc286519a2144388b91224dc4588727c26c5c88b1fc1e42dea19491434fc3d95d11126c4649f8d721e53ccf06122d232be5444a9371221924f87f0e22dc9302752919e2345288097a19e5c8a70fe2dc8ca461c521)))))))))))
(br 135
(br 93
(br 128
(br 96
(k 7 19 0x4649512312641c9388395e274bc895ae635c8b0bd12e3784ea3e28c22c9f16613b48c465211212cc2550b10e1664185b94627642c25c89246154bd29c17a5189d15e444a889f24e4c48392350c1469a88b1352541663187f26a8888ca7603dabe88a4e0a74ac9aa7a2224f595085a56988959695345e4c193b21691a661894d4bc9110914c425cc90b112a4f84a94e1353254b08926a324999430f29e89d91948517)
(k 8 22 0x123276544368c70a61849983f935294858a1a2e3c8b30aa2344a82dc8b0d226a8c8490952244d53307d4444cc6f27215d2a24e4658a7a420fc3d89511a4f8f242c47c4598e19f574b302cd192c43d832d215a446a2e1160da4d48b98e254612745e845c32ca5484a690b20e27291863a3e29648c9d9171629589ca620c74e5111692722945916b26645c9c91127c31c890a30d25e89c8bd2961a4578b122ec4848d1118e4848b94506b95f4e44aa6a2764d43c8e21128593a48821c9d2422320b70e65e49d5743e86b0a64c4a2921254518b317a538a888b13a5748b81d11a4c4438b30da5149084892a428ac93d19647cc9))
(br 136
(br 96
(k 8 23 0x2662be29c3ca5651c18c2752b09514cb30b361c2543f029d512543e8a20a2274998de059a9e5e58328e1ac83883266458958958a725435953146b882c4b31dc1664381e4b318d2509530a464bc92716228ca995510e4d418d2550c11921ca1a56b58274b30a593f27a598895444ad31151554615391d418c9aa3617247d210594b323e52cad8912ae5ac3b87f16e46caa9254fd950a7ad24f49aa2e2e22b2998a327a4844851f11629c154b720e1fc5c53527c0eac09311334e523)
(k 7 29 0x4492a58551312296459791ae26a5186f0a8a969287d2442c9550d214b16e24e6598e9c9312322cc26ab482252b166a89622361e59115d0a52448509f9221929594324a4d49f042aba1fc4692514e4d44a9714f457434ab20a71274cd3923246c929722b22e4378590c25bc4f46926a286a385c93d54c22d2308b4e45751b0b929c2347d04f97233cbc8c724a8fa4212126656d5d14e1c43f88d2325d4438d729e4c4428c91722ae2e4448c94f517))
(br 140
(br 88
(k 8 20 0x54d834cd452d626a1c86513b3126548d9714ac0a960d3313f5e4c89710a953c42c9aaceb48d89331f44d59902b88322d4d13323649c599612cac68ac93b166ba84c48b2f422c5d533021a5635c534ba96685859a8e2ea42ca3a3e608a786f2564d52114326627c3052b09d4d49f86097a928ca86f13f22c4cc9da56116ba83a94d2be4ec43a161954cca7b32196b884ad3b4844cd254b432425a5494a59c56cc493b5142aec8a6a33c4d49d14526ab28595314cc255750a548517)
(br 139
(k 5 14 0x13a03355ca18772b65bc9696b14354c9986b59c908cf)
(br 100
(k 6 20 0x4a8998b33040da4387f0be1dca18cb25624ca905f0c11b4529392e2ba85998e214388438a91bc3e84a8c10ea4582553b10ea689f8a7acea3925)
(k 8 23 0xa78b31264ac2cd1f2ca534ad90b0c250c37843ace4cc1f460d330c21a151c7516e24c53cb589328627c8715e4a82a88728c2541089f0a20e41f4a30de2569097a12b1bc6591b0ac90e57c5e92d42c9d89889a82110a27d6729c29cb89592762943885325421c528b6a7e534ad8930a7255831330532554704a8b35644389d12b1848b071095a9e4e4611a428e9a99516b2f65845299529e4b420c53a8e9da4226a51cc69452da6b4d09950f2594a6853a1656c1cd1b1472e618cad90b22c2dc85b0615aa1933144a908d94528e85885a5a584939390d64cc28d3b13b48410e485674d4b912b2161f4388ad18e2945e88b49421c9287d28e22c9f93b1720b94cc35ca191f304439250fa0425389a8d61522543c93aac8928c262424a609461a42888f98e15222c289255c489))))
(br 144
(br 103
(k 4 14 0x4f46589120e2349a95f2b251c32c8b2a24ac8f939)
(br 149
(k 4 11 0x14f23e0665449c91f2d2ae9272861bc3e925)
(k 8 33 0xb122c2c5170c12cc1434c5170822bcaf8c4aa65ecb989f1462dc499471355741354b0d71dc13145d3d2de5ccae91b11735c3d8bd2ae9188b94f1822bc9a9530d746d9f14f614a911b0d728625c35a2e1165888d11749caf845c832be9a862ca78831ae1b4a924e57c3f9963c8a78752444f4ae96941c01e9d95f0ea46d6b03c8935a4469271663e8a38a3a9e9c81f53b11a2ba54ab217a32c5b95f28e49c46a4a13a2cc4f8952be2e6166658d713e027af29e9850d745d2313953c838871465aca90309524894e22e14e9d89ea365c85384d4a3a3657c4ed4b25a2364e4a31262cca91351fc389430fa2c42b25887f11a2e4548f249c92a3e14e10e166a795d2d62dc21c8308314e6b8b91312c4a986b4ecaa91f2ea2763c9071260e628c3886b28a47c988b109a94e4c4b58712ea174528b14ec29d95126152c195f15551c11cb946c22c5c8de33aa18c88cb49551)))
(br 78
(k 4 8 0x871164cc5992316e51c17c6b)
(br 152
(br 156
(k 3 4 0x13f1964ac57523)
(k 8 33 0xa783049a93b14a56ca397925a2dcac8b31a4369b527a5956913e0d2429511590ca4f42a88517a27c34817d2dd2b22c498af28a0f45189f0fe1341446f2be50c2464197a1160a4488631462a8378ca0911bd1f13327e6b84984187722cb3049a6a1b96229e0771bd0b27627c8709514c5695231c2d650c6594f2ce5759531e5c4468752fa4d45993d0c486ba4658858a661fca184d15a2cc2c48713e234a90da21435a2e2b23e88b82c9829284a91b13e4cc9185d0d62445194e09ea564fd2d0721bc5397909a594a58a30921543a8b126a23442cb988b89993e4d4368770be6586f10e24c5194324422e968ada56b8825a3d92a27c2548b07313d45c870b31dc25493286069255330b113446c29d3f25a5195222e4f43a9650de28c3285f1221c44f87731c21648ca72364cd1f11718e9284881a9623e84a88709510e9588b96610e4284a96228a1643a8fa24c276598be25645c9a96b24659543304c9))
(k 7 22 0xc915214629e1332f4a6ab29a8c8a961d4c10bd4f44d56119e296208a58a2146b8847d2b21c26a3044cca957caa96b11629e43899a361d46795b0a32f459c93a9a256a983cb065d4a193d5442ce585352b26388f9431832a53b)))))))
(br 99
(br 101
(k 7 22 0x10a22ca511a4445b85ba421520f244c242549394f41ed01222204d106128c2a5191174944050b0612b4464449162dc18c598fa4e83450b25413a688ea166498568a50fa4b49293b0ea34490856a164889c92112a514929592321e4bd)
(br 139
(k 5 20 0x790c11924642549ea8a52c575352ca2950113313a888468e628a6792d2cc48889152484a791b)
(br 89
(k 8 25 0x4e419e3187b0a3234368b74444989398224e19e9a8872aa4f501068a56988959275144e52d1012f225667a5e1a249d5b13d4844842dd2b29e4cc3a91f093a72ada2609aa024c53324a53d4d1392964ccc5846af6a38bd818d333051910104a98218c9a89aa7299899a5a64844c9796327e304938752b651c9e8591211e4d125a2dc409511164642726891929a4f43aa66242988c94ec13d4ac1ed674ccbf8a32b61f49a94327621c8f8a289d494222b493111a2946483caba6888f9255e45452d05f2e2534404952de21c9da3218b4cca588726a534478970c2444928d10cf2947342c13d4e44cd2f22642c9d262484a9)
(k 8 29 0x4cc4e8438809272f64f42aa9a2a421d5d2328985111f57c5ea6a14624a988732324042a46096b0ba11e928b701e11c2a47317a0dd430be858aeab60c1286405334bc2dc3048ca9a294afa8e0fa3053b13b53c4e45490b25a544aa9312424bc88897a7a50c8d91f4ac09ca268086324e49496a6a54421d312e24f43a843a4246c44c9d14f51c44d1911323c46489ab62269d8568af27248431a2217c4648317a4584eca31060834d4b385f0ee2bc4588f25627cc115253c7b025a4d48891215c358b742c989332422668992f28c28c4389f14a4cd0108b53c9585115e20ca387534425e484a5881096224a693b14a898bd0be544989332324443d87725624ccf))))
(br 101
(k 1 0 0x0)
(br 87
(br 89
(k 8 26 0x2420f6808919452e254c9aa72544328c60632749aa4e21c528bd11a2e445c9995b25a1110834d47b07b28c378bd10e294d109522e8084e8b62642748d33c6481ac8884329a5149891718c909470bd4d4c109899e4048ba3217a33c33d33192304969160604a311e6095d28a274c5a664f43254b11a21c4e52129c2464cca8917344608c92324c44a88b10e5485489795d11e50ca586b0c94d498a664844384c99e2663d89d24c13a3184cc6309c93a9a89caa222c529a256c4d4888a510e2b5251394b4285310632645e8c111124c53888a3226a464b913d2341e48c8888da6489e9194844e4a594d25e45c4b88711629c498ad14a0e45e89a8d114e6089892f264305510918cf14ec592f36a4e48509922e2f51903c93a3988d0850d6649214044cc9a8c923248445c792a52b)
(k 7 28 0x11e2ba1a22024594d17a464192808b132eb58499062023d89ea364b5351395951309354c48cd70871325350711b44435d3f0998954d4a70d11061ec9c8992741012468991929a4444297b27a35c8389914e4b46b0d11ec4599e26a0c14d5014ac0a30d6a18d7222918a72be4b4a6919256ad85e9215442725e8cf24e25c4286b13a444a88498d12548094b2f617a50d3f0e648495a5e1224f4a90a5a02a3917))
(br 89
(br 133
(br 128
(k 6 20 0x23205d4cd170c592e95895a2248ca5899aa62322624657913c4c56f09ea2e654bd92327651cb69652c2444519512a661c47a4e0be4c4958a9a4e4ec9191632660459c6129649d35091932544d1)
(k 8 24 0x588451262641548125c1146b17254c5d4ac91f25a5bc8516508e174a790e2b209eb38b212a2b2438da28a21c92b3215321d810b11021d4bd0b39595a4cc84ba8a605350b116153c2141b14f50c29c8b93a548514c09250c95d4969620c42388516f17a28430aa248c2a56517525645c9a96709750c2a57f151214950b122e3a8928871ac2c49a8a7a5693a6224e12a0ea938a945c6f5354f413553c2a4a717a1d43593b13226a98830a6613354d754641328c9570d626a9992525c9e818a5a48c938c928c5645188f14e184174b90f22ae5489d34447c9295729a45ca2868ab2a58988a792e1ac2e4a714627e5893d1a554c1f4438792622a28cb021725a54b1313441d5230d14944ad270a59bd21c9989d4d511))
(br 73
(k 7 20 0x4bc9e9351525d58707553c4cc6324a9588f0391334acaf86b50ca383389ca9a5c42dc7552c46408c751ec64c9286728653c870535334d44287d16e1d49f850c9a89d18cba8a72322e44387d4449083b2de51cad92e27a404ad94b2428985487b07b4ac990990992a48b)
(br 128
(k 7 18 0x53a6a2143d94b24e959430ce2565a55b32a28c22e25d2711e5446049c92f4d418d5315b2ce4c4a693928c56d3f11726a1aca3a869984289a86f35c3d89aa965444e45f0d248443af22624584eca692f28699a261111e44c8692b21f4a883926a29cd104ac6929c479131423245889523225cb7)
(k 8 24 0x2961329e84d454c9a92f28d1927a444c088509749c25c6b92a2724652b05524ea5851a62232458794cc1468c9390a725e9591713d2669884d28e1e4a905b1192744b88b2dc2222a51f4845d4a394d17a1e43a8b93025b429d390a718c4c898a6627293a4622228cba82da2e484a3895a7658c97868ab6a185483d9394cc4f88b1321524088f96e56d1311f1354c4c094b2a612b57c56c45a4e65443a2251c27e8c9592e24f4a59531162dd3b13148c25d2112b06929cad94b2621dc4388b13b48c4e95228e57c939320b625e8c935133444a595f2428b84453325a544b09532de47c2664ba3251c9192115153c9d84ba9628e4788750c54c20d2144cb1))))
(k 8 28 0xaa1124384392a12a3d917055324a184c4a735c3c9521ac254548b12be26499a9614b45c95a0211e8882a43594e604d10a91322628b8430c6444688a11062e4478792142c449ade49c29c4cc630e24443c95b25615c4c8871260d722c8313114e5487b17224a5b91f2864b880a264849c89f05945953d0ba54c448b92328d95912f494969010d148c10e68a222469c94e0d129c9c8d649c0d11dcb70ea21c42cbd09e63c4c96710b15254c2a5c932653cc089dade52c1a28da7a2d6ac98d1354b4345010bd5d45152313b0fa9c94e21692842cd14451f11f13d16248c11d512b2444a729e4bc939014842dc20d0b10e265430858b9192464a694e1dc3a8bd2864789d89d16207d4e50144c2269193b27c42c5e9552e656c9c91f11b4eca698525e1ac4791111b1ae42c968d122257d3528649c4f9134cca3))))))
(br 99
(br 147
(br 128
(br 133
(k 7 24 0x1845186f16628e4589991e6745096b10a5842924f4c11162045d8ad14a3c91f1335542f43055d0c23488f8b359452535135226175445490c247c910184b33051715d2ea5854514b1f4266888609751a5310899822dc2543e86090a204568a51a24d4b313664929)
(br 137
(k 8 29 0x4cc5ac5d5a45284f4b996d2b653c94a2e3c8b726e4aca285d5892da244c295525257547129316244be95d0f2a98c491228cb29411534bc575111810fa344949454d417a08913aaa95621c678610f25ec47a6a50c5ad110b71bc4cd2f1a216b2ad691331fc22d4726e11615e22c3b8bf30a58cab1a26bc3f91f50422c578d106d54c1f48f26c2dc1654126a54c554c124223cb31430d12ac459960cf2fee08b34ad391022c22869c8485170b315aa08b719e2ad4517a4a4b2a320a3304c9)
(k 8 28 0x16e13a4cc645212cc4cd4b176594a081752113e1cc9b1124d42ecc90ee53c9b852c8913309d2cc1c9730fe18c5ba9253c2cd4310e3244d955444978c791e1822acbf12128c18264a3e1769489791f12b48539028a48575204ad89715a18c558872cc608771364e4a78892da2ec5194717e4a49796546445c524a8a9667cc887d0e20d24092f2b62145254508b4649e92b04e8861cc428552a21449f87911e26ca58a30c622c4fcb310e266af8bb16e27e9593926a908aa94322e2dc9e88f22434490a520691024e5212f4cb)))
(br 140
(k 5 14 0x2221132ac9d8db15e2f4528791962b4678bb4cc204a9)
(br 152
(k 7 33 0x133324092aca3a9921642894d10e2acbf13369c359110e65145e8ad14248816eb28ea45ca68bd1422ac39855ac65d42b8870d64acc10c11349e89590a27a1acd08ad2922ec690d123e5485d4969330d251549152658548c21a25852942c4cd3911133c97921)
(br 133
(k 7 30 0x888b18c91a33165fcb593f28e554b1a22a888894223e2fc359821cc304649660b34446f1554cc19248aea1372458325622218222248a925ac47d2b29a4a89590a2aa2045b94723e2cc2cc3a992968aa93336c4b4c491f12b27444a7a146324a909aa66948928fa0d14b42aa96992285170c9087305131731734cc6591323e51c9596b2ba28545)
(br 141
(k 4 5 0x4e94711f444a889694517654529)
(br 157
(k 1 0 0x0)
(br 100
(k 5 22 0xa5146a88ad4442a86da7e22c3e8a111e26c5b8af2ea2cc9e8c122e5145492d)
(br 143
(k 6 26 0xbd4e412525a9a8bf09d1f44388d4e4ab0c152cbd95315a51c4e4791472cc94827c5ad33274d08733121544087918254cc5a421462da261562552b092891444db09d1332ac7f1332525483f8f60f2494bb)
(k 8 31 0x116a3851811e4ea262fc444a34e42cd472a6555330235134e565089a6697822d1126e59440936534a282b4cf2fe554a081669993a5fc95a729a828479089a2222c4ea72c483445593329623ccf1fc0ab28e4ea269282cd1132c1554e43c87b12a21c519250ee23ccc98916e26c9d27e3048918956c32c95865ad2a8848455533282b494d24a0d2609452b68b8598cb1822b44496f28e1cc3f9510a622c4787717e5545189b524067942305215a49a8892829e89a9522829686588909d2824cc2d2a38b72b64ccbd9113449a854912898898d152c444ad27e5240a944c59a424b5174a4022637a8699a2253c444771462fc9d28a2a4ad845a8e4943e98b25a6d817e9989b0ee5552103a95f14c438ab0fea884595532c4cd3922e33cbb)))))))))
(br 93
(k 7 31 0x26c9a85913e574532ca1d44e861045a2e27c2c8614c44846f29e4e49127a534a384d84ccbf2a213346d430ee2428f8a383aa666589ba164893d26253c5990144423e489952fa22cb884d0c2584988b70ea5943487129a51c7d09b50409b46c659229293b0648552964f4ae8b710e26d1b22e95826d1b10a4eca691728e4f4a78ad2822749c933514ac847cbf99f31621c4d93f444929172245485f88b0e24dd2d08da2e53c929414a446d19)
(br 140
(k 6 23 0x22651c9f91f4044accb25e36c9d91b2a249454a421fc9691119222212f2226095657c5e8ad1920d63050b135404226ba8c12764c4968a945d3307d4a444c5489b22467941)
(br 141
(br 139
(k 5 10 0x6897e3246d842c648a64d86315d20c958548c14f428521)
(br 84
(k 6 23 0x27220c2247f1364ac20caf2aa244ab44c4b86f10221c3d8db12928c4e4c11921824844cc5ba5257c9f8af13621c930519223255115f192a4931)
(k 8 32 0x3a860860a6a4bc5f84cc913444b54d1b65b51f2ca54c9d86f1169c850a520c1284c90d12944cd6915a1a24d89495e26617115e2444a49b4e4d115a304a59811395744e4b88892fa4ecbb9932ce6049b87916d11f244978790c226c9b942304344bfad20c29e94b2562b5350c12dc9d07f0a189c9364f44593512a5249d11225c3084494620410651c4d93a174189493325a4149753022243489712a1848d0af1e415e3a9312142ad1f11f2dc1a4498892941a43a8833042722fca594927e2dd2932cd111f324568910498c92bc4b8a51820978a6498a512a2fc4687f13a5a44b89784e95e54cab93d2562549894912e6895606b47c5785797e5182265092b1929c9214a44bcaf977262658649811c533444112688610d24fc3c85e4a887d13a6049f9332764f492a925f8851514c4a280d6a486f12d28a9893f126444528970c628444946648bd06b0552fc5589d11251c88982192948368912b50b)))
(br 168
(k 2 2 0x404b3)
(br 143
(k 7 18 0x5b8959a21f4b3182222388790ab4d44885592911a17a489b6222678998fe0aa4a4c588d182344b19464948b8a909ba864cc9a8ac8db2c659c518a3ad62dd390b764c1b69c96b5bc504a3b1614a2cc790b71a29484e8b73121b68b95203e96e2a5b71394cc80a968989c98726a51d3b)
(br 149
(k 2 3 0x15294901)
(br 151
(k 4 10 0x94a021662f4ae89511aa48c10cb4d49d8a9)
(br 155
(k 6 28 0x1472ba998872ae1fcb888b2a652c3c89b22e4446594f2762aa94894a6a26a5053d0c12f42f49494b2aec488b94b27626c6897513a678809022224d4405891164ec3094129e4884e82fa664d4a944c27d5f)
(br 159
(k 3 4 0x489b6296658a9)
(k 8 31 0xa7ad22663ca0213a2cc274db4a44cc7f19e1964d93b15220206608522e1a49ea6621c3987d2acb589d1262945994b2ae204a127632c15e244658e24a8bf1012f440424c3ea8632c9d98924a444a588b2dc2cc5bc9d141222a596b27614b2545296e688998a79012de51cab09d4f42f5891164ec8b9a50f260856405aa393a2bd430fa1cc3445b8af17a3088b1021e48d0949011291f5431160e6244429411834f4809170d255cd11024d8b38998610de4e86734a194c48bd122548d282665e94f0ba122328d128a295391731e5012d24ec28c4d8b31566783c8aa4b40fe4cd39332494b893b29e33ca084a0f21229c8a797a5c5a109a2d29e8404bd18966496a521b62cc33c8345c3443882ac9112494822c3ea721844986f11e28c13cb316e5086888b52c40468a2e272ac85793b1663c867a820f24081ac6911e62c5194110627cac9824e84e8db22e624bf9612d626ca593b17a194a94d513)))))))))))
(br 96
(br 144
(br 137
(br 128
(k 7 20 0xf62cc9588c84986b1662f5350ee558392ba0fa2a9532ae2320d61164ea729384647548c2cc126a39165b85789c9334d4a995716949c5b9a224e1568ca2e0349a24f42729a97113e13c58916124ab14b5a422d190a65ec8b9572463f86ad332329d84d53316e122284ab32a1a22c4bd08b5c4a3)
(k 8 25 0x28e2a448817e5885d51c3a89310a2e4489392ac29e558fa1ec24e589661068b8d111709f14b1fcaa88f28e111504ab89109d1a48b27a4ac1a49c8a10fe4f4a0a4e2e451ca909d1528b95615628e4fb061521fcbd05987f49c2229589111e1d4730ba2f44a8810bf24ca597b57c1172cc9d1221f4388570fe2e45f85311e20c7b1471629d857c5f9568d88d8ab12a22c5492b0f645c5e8b324e57a6611e11646c579623444196e156274408792f646cb589c8ea494459272322a40a94e459a664dc4fa6a21c58cbd2a626a9d858afe162b892328c27c4e4a317a2a49384e4d12ea54c4d4912825c4ac95526623c418bd13e1262985e8fa55827c9d28e9d82dd3928e27c408390f61a4548931625985ca2e8f89993924e27427c578932cc27859a3e15e4788f8fe0fe2c4498b70921a45e83ea324f4428532ac6b))
(br 128
(k 8 27 0x7d0bf22c6893348c2fc790b10d69a89c94e1a4a889d87d13522c938870ea214a2a321352f49daa657c29651a5e0d6a389722e2668f84cd3b0af1f45e8870531ec1f46b1334bc1ac6f0790692141c9a257ca886896e29245ca70632ac2764e4be95348ca19492a251ca2a3212727e3e95914e5152b0b726a2b28ca3e23212349cb72b224e9d9352962ac439171421e48b2cc5647108b1fcb885f5490a709faea2fc5986d124a18910bd4e49991709528645c7f0a70e450c3f8f2918a1a3e0deb588babe54427215e6b96f27e2fca793548cb58ab10e47caf83905ba9250c9a91f4ed271492762cc3c9332be54448d4323e9582f5351c463c4ed2716eb482c53508b2745588712e26e4d44f8872d28b9451452ea8f85b90a34a0f4bd2568c9760f61c45d94b12e1fc9995128e4d4af971156498cb92b2865e4a296912e4fca889328e176999352a64bd07)
(br 140
(k 1 0 0x0)
(br 157
(k 1 0 0x0)
(br 136
(k 8 29 0x952cc8d8439252aa57c8b8ab0fa1492864953310a3f9762a21fcaf9251a2d2822d472e25f4a096b1a245c8393731a5e4b7b122d2544a70794d40f23f87213349d391270b30fe1bd332f2116a89350d25c44388320e45c5393a23613e3ca7a0d11fcb907518b2ac932b20b8a360ea9e88725e3f94622e1172d25d8a31564949b8a729e49c208d11426a42ecb91269989a93a0b349c9295527a57d490274b32924dc9ea669c88da5e2a650c459550b95049c98d1264bc9e97114e958a092b26a838a1ab23182e41725da6628cac97110e2047f47c17e53ca994b2d65fcc494326e5bd272aa6341e53d27256453a460b1a7a9195532e50c5892f24e1762362ec3457b25650d3d25e28e8392760c125a526a0e42ed692e214eaf82bd1b2ac46c5da3e28eac88d97214e2e4a79712d20e4ac8ab544b709d14e4d49e9752e22c44985b935204a89a933e236bb94f2d256495855a4e45c55)
(k 7 24 0x7f2564f4a78b728256446d1f25e236538548871229a89985d25627c3c8655331ae5e87518960c4acb709f34ea1887151266398caa9e29e4cc7d14757c50d6313347c4cc2664a8b2a085497211b33e2c4bf9934d4a596f18b5ec4cc83292654a294f2c65048f97131260cafa2e16e1525387d22e27a9a94348cbb))))))
(br 131
(k 5 14 0x6893305fa921dcab1161568f8a927e2f44393d22e2c41b4bb)
(br 94
(k 6 17 0x2e247cbb1562625757f0d723eb78a5aa21562dc9a94957c4c8a89313444656b06ba6a514af8812d652d171452625a4a88d122e4f49591f4949782ad354e4378af)
(br 159
(k 7 31 0x1062549189ba661cc4b967172284a189910228c498d10d151c3458d2aa53444468aa222e3b8888d12dc34499a3e1624cd2b1315141ccad9531a24cca193711248cbd952064a6a534a710b2fcb699530626497a322862dc368932a229c9a8d12bc4ac518a110212a589ae1769c925)
(br 133
(k 8 25 0xbd8a745c3c8b92862642eca31562744984b49134412268aa21a2a384c90e5f85f88b94e25c5594d2a252c5b8a324e1226894705e53131650cb29332465f8c5ab625c3988b90e0b29ea9222e5c5251314dc7f05d97e28d5f0a74641fc21ca72a420c648bf16e25c3d9251021168c9ae10635c5d99526628e3a8ab14757d1115f1472fc6b8d613322c22c8309124c938a49761a25b84aa861766b85f8d14445ad1912e2be4dc558b70de344a917c12d2e49112a20c9e83b28a324988d71761928c8a3a4a2651f)
(k 8 30 0x5da564dd5b25e8893328628e1a2898bb1ae9a85a5172be1c45b98d2866655514922ec091f0688fe1e4939692929e89905f97664888946534a292525a2a424e2dc1271551fd1f1134cc57857906888b92aca289113248c9693b147494d1152594a682447715f59c3786d25625c418bf05f92f2ac4195329a664d09551924ec4b92b4cc4394b15e595351ae07547c9997715e3246b8912ca21c9e94e0892acafa922ed390959528c89eaa20b744c8105183fa2e4dc4dd3d24651c978932d622e4d4b392f4cc89a2222645c79117256938710bb4644d49993b47c28cd131a534a28a925a26495))))))
(br 140
(k 7 21 0x4cc29a53a621629a91f2a459571111524594a297a0730e22c44391142c42ca30d62fc6f022d3322229c4ea1644835ca18bd1361dc5f9910d647cb11e4428b902a436d7929cab9372861e45886ba662f48889f9728589d10b5255125611f36d390fa1b692921)
(br 152
(k 8 31 0x9109127a12a8b8590e22c47f106649430b10631625494b12e298d713517c4384cc2f95128a24c439623786493f36c54c770bf94e1624d8ad0ee20c6d88722c0c945c2c4db24612a32cc88932a248d2d2442c8771465f85493f25a8f8a294b2465cc9395f28647ca8a5206b91629c5b96b2a4bd08308333e514a885f2be2b4a92d64dc254cb0b11dc2a48b12d2fc5391f18429c8b90a4450b06d9352c4af8ab0f647cb28690da4a45e8a71f41dc9b9232f24eca6943266594a58a325247ca89351b69292b0469929c921)
(br 156
(k 4 11 0x23e5385797e1bc6b93f0bf1fc4cc8b24e2dcdb)
(br 146
(k 5 22 0x9f94b26e4b4a293d0b151cb288b29a4ec4d8b721628c91894a2e50c36cc908b244448bd)
(br 136
(k 8 23 0x15d2421b6568a516508e1c4519232e41926d8b929c2e5711431144dc694db4d422c5508b1644cc9091f2862dc29cab12628c6b8cb2921725689b1b41e42e4db1dc2464cc8597250cb48a52142e445a7a2863e8a193d45c1e414e35d4908219238aa20ea348299621228b89093550c1d4591891f42c46110a4f4950c9a2e9484d5330a3a564cc8583ca6a50d5d090a929e83c8a754445d2916526a4f41e4911c41e51f27409a93767ca495d13612a3f9552be11ca186f24427e14e8f922ba84dc9152c36c85172a89172524f489)
(k 8 31 0x14b26a17c5b9712562fc9f9572d224c55cae95550cb181dc9086148c9585f17e17ea193f07212c2e866d212864acb493f2e69a84b93511a26c2f96757c14e5488d1365cc6584b5c45b8934a450d652762d635c358a73062fcb695f286a389116b12650c94aa22528f850d2923e594ad8528e225c489472a224cb90a18752a629d710cb0e65885d10a2dc9189314617c8fa161351c41ae3f96228c8f9120a9a5a5891f1bc2c45384584886a0952449f90727a23a1613638838a862a250c6b10a47cc90558594555694d4a1a5254cae8c92c45188511a1b44d4be96b14a524a392329a4ec568a716f42c0ca58992594a91075b40e6325291225f4b59472ca32c5397527a4eca68bf13542d51058a526d85bc839521226491208e4ac9e9450de56c9b8a32aa1ac5f8b10bf324b90b1286af91f0a32425ea662861214a4cf94927660c2a88d4cca69752be594ad91f16e5744d50b09228c5386d10a2247d)))))))))))
(br 111
(br 133
(br 132
(br 128
(br 152
(k 7 25 0x18e2644888b08a34ccc86d2e2574294c31561164d8bf07e25e4984ca7e134484c50b8a9e0b74ac5f840aaa8f89b3120a792216e9da42314b492717e554638caa8a13249ae623e9f92a32a08f94f12e2154d295212e234c5b8cf17e26c498c70da2764c8489164fc628d21324847106197b31c9d3022564841025289b0914ac358bf5f4628b896b14a4c85d12153c9f8bead252d49)
(br 144
(k 8 22 0x4a9565f93b11624c1732ac912aa5d8cf18e1065b84893614d0e65c4951e410652ca32042ad7d30210aab8519921922764ac9f92f2525e4b89852c25d4c096928cc50554c311f2dc9509a214498c717e4b8979432524fc4fd550812149585d94653c6784a8a32dc324830932fc1029d9a6039244c529c12a3165d89b2a22dc23c5b18a9d8564a8ae614e23c5f8ab19245d7d24e4ec62a3e16e4289327e6049494a29a040a3e52afa12f255692aa126b98244bf56c1025395318e3988f8ba0955553f13b314254d713614a95834ca9a9a4fca5a9e50d49)
(br 147
(k 6 15 0xee3996318627e4a88ba8e3143445d9222b29d8a3aa62fa958b28c31464ac995244eca394f2964fcba9651a23144c89a12f27e51c558b75244592b13a2646289522632485)
(k 8 33 0x35c8f8628979062652b1a658d49312040a924e8ab18ab8845d49156ad86d12b51ca78a49160f247d43095a3e50c45aa210f05b524c728c1863ba961462651311708b524850850c5525610995745842041dc8fa5e28c5f8ab0de51cce9952c2634ae8710f2b898925447c0e6a497b2ca2642057145ca7a9a13a5245d44487513a5b95f132292628519565743c91354c0c32fd2b0b744cb48a3296574c91491692265c4518ab17d4bc4bd510c31462445395d14a59c4486d132409ad0a5146b295f4ac52447a96624a6a760a4ae26556914931cc494d29644c8fa7e0ee47c6793b09592f1365cd7d08f45cbb27e2dc4bd4d34429255d2f5642c66395119235c4888329e3445f8c30812ed5502fd0f286a293f25e14a51842abe5642954b3021469da522a24fcc889528a5ccaf90f2a622c8994f2964ec93))))
(br 113
(k 8 32 0x2420a347c2897222caf9230c64a4888d31222644a94508f847ca3244b909a34d4913a3440872a4830ee1f4c193f2a22042dcaf8a711a18cab8b38a921c1ac9714a47c2bea8a625c85c8b21469485189d9a64c8af91f262a48528f210e4e820c872544848b4ac478439261064d84445393b08a1223188707e2dcb914a2644e88b12a344ab16712b2a49889d0e652c67090946524949832ce0fc5592325a1344d94b50c60c88ab20775242e53106711252c41a5a4fc12298a4e514a692112b48c94821c912aa5c40fe5188714a5c84e8f213a288630912ac2ac6747c24e5c9291562943192312a22ca2891a564c88f94950c2622949116e484932fc52c5f84d1262143b9672b21742549594a1224384390226c1225593a2622c89596e09d4ac7911f17e59c3b92728e2dc3484b90212c4984d2521e52108119cc31510988ab2224ec2585925a5ca3e4a43389d0f25641acb714667875)
(br 137
(br 144
(k 7 19 0x2225653b27e55c5652d0a90ea6885197e2c218a8897227e1d57d0952dc4b45495729661465462aaa308be8c529431531159286bc896931256d08b094329657c4189b24e4fc45caaa5a0ea989575341469d99d13b6d48889f98a176c0862a62152d08c697d5cc2a55713f2fabc8518c915296ae2117174d7)
(k 8 31 0x18a2ca16eab9730b72545946923eb8959165584644890a95e447c931572962a4af9436844bc9588718628c458b713a584378bf14a264c713f48d4530249c68857ca1843a9a5d93b2562642053f16720c344499111d44ac4fd1130c4ec4196e27e1a28f972068a9a8f91118a515a112b35d310891720d6548592b213a8f97928622e6b85499e1c4698c309d2fc5848f0b96c41022a517684204c704f2c21dc5f9710f62e46996d286c083089d2b26043a8c317e31c44b2217e31d1108324c0a3274831122225c88f3424d84485853f2a428cb90a950cca9890a95e4a68b0b422e2c891114d6059912b2222a4a512b4c42ec55cc92620892eca90bb2741cd1f2861926386497e1368b84e8bb4acd10c722e4c45498a0bcb1a274a90b72244d8d31312fc1855513135c2dc7518a30c950c51924fc4e8bf14a35c3a8892652d))
(br 143
(br 104
(br 84
(k 6 21 0x24c12a234908c2134a18a791e45c9d94d2465d8890ab1b42b84ac51d531465d943524246224299730e25d8b733c3589894917125a5249188f29a2245594650cb90892741a4c9)
(k 8 29 0x9518c2d9730a65243e8b908e45c9d87707e1bc2f88f0661ec52434926029c955ccbb1cc359830bb48c5255306f2562a287820840a921bc9085d90e488791492245249d24624c18c4997e0722748d04897e1ac2f85d94e24c950bf0b943c2987f2861bc4988d2462545714931c649460a7a621bc499465548895d2b2172a492111a4ec4a89d0ce45c3a83a98e36831ca333c10e52c6794929a14ca30a32545d9570e65b85386f2b249c9788717e58c21ca31a751c564be9122c68885f92631c0f45382fa2224c2b86b0de1b4950499475f5650b91761782ec3486d254439652fa52c468cf11223c750bb48c2549193f10e544a58bf3525f43f8ce17624c5187f2dc51c1ea5a2a628cc297929658ca19232ca4b4c90c90c924449873274ab))
(br 99
(k 7 24 0x28c549970692ec2a52f4c4a484e8979524085d0d6256439830a9252ac84ab0a146c085191228a2ecb9895262525510a92a23c83088912635c3886710e2925d97e25e175544c09292924b4b893213a5f8a9306564ab12f0a52fca987b30659c51992292314be96313b564c19672464fc5f92f2524c51105494a24c55a421321dcc3)
(br 73
(k 6 22 0x53a9e1464b8489124b43785c4b729aa586b8bb1949190f2a412e489792aa4b43999916e55d732a24a43a85d9561764e8a493234c2345cca9324618bf)
(br 139
(k 6 15 0x3244fc958cf1525c8959562565d83bb02102254b68ca25a4854d12b2965f5490c96141764894d25a2ac890911452945597e24253529)
(br 76
(k 6 26 0x12b3221fce092a1644e8712ca524a6929096564b886f2a62442625386f12e274398a494a35c5f88f1865649498a1b4678813022245c8c9)
(br 105
(k 6 25 0x409552b23194d29c398690de1ec3a8c30c52946784bc952ed2112b2ac5b9851121226245b88d2a6a28618b915636890a5a2425f929)
(br 149
(k 8 24 0xc307b1029d8aa9926842885190613430e519473365cd670c5654097314a321c20ca51ae1524ecb7043afa48448cb71213245f51132a5cd2f0a327428a574a8ae65f4969490a9a7650ca78c348420ca304aa9e2fa3283327643852b2a14e238549671bc5ac888c91861bc5ba1e48cbb0810c34849192d0e22928885193ac185297e15114e184438bf0ba1bc918b89864a84a8d21b4969a916e324be8b92ac515651752922fc4096725a514be999172594890618489761ec4b86924221c4e9832541bd9115620c3c8b725a5f4b28c91d42ad29)
(k 7 27 0x1222fc2fc0c6b994e21c339762762e63095527e33c1284d0ce1d4948c51dc5cc5cca55f417c3a94d2a6554a495614a348488ab1c4294790911566b85196e3066485ca5a1562fc6d052c41a9e5cd7131249cac92d10f4eca683113a2a6b288797364c948cf091292c189694f58c12a5d92f106448ce95532421c339562e643d430812d619c488cf14f314a3a7e48ca90548712e65d95515648cbc94d2ca54c4e9452522245f8c322254585))))))))
(br 149
(br 136
(br 148
(k 3 6 0x22c2255d276484c696d)
(br 104
(k 6 14 0x5c8b7224438a4aca25e4e85398e0f621cbf08912d274518b907a558274a317e2dc3e8692bac6831c9d23421ca98ea13f1d4b384d484274c9)
(k 8 28 0xba85252f2ec26cbf09528c3a84e8b22a23b84aace0692fc54451d550ea61c879230deaea9d9571864a8628d62922fcd70bf4fc146618da12a3b8ae8c318a5cd2f095186b39221752443148b2942ec528bf16d274710952762446b8d31863c81f4951ae4fc4b8471a61644bcb70b71ac52967204544545830bb49cb38d72ae5c8238ba89d2fcc906d0792e4449ad2ae54c2545c9551929d84a90262c6ba5a07525414c7710e1123585da5e5742ed5107335c5f9231866382ae53a9233a2352f13630cca8a3ae2102438359562dc51c558c21a454471087294544790a73240952ad51306644c297d6d4314458c90ee644c697d1d46745c9672fa3253b17d5a454c3a8c3192ae82e464883554a48bf2d212a628c314a9f85ca5a292255a114731d2105fb3e1632442949d92a5bc5f8a7a7e13a3892d2d26285ed476844092f2ba64531)))
(br 150
(k 7 28 0x10e4195f28e5b4649b759c2a43135a152ba83697eb28b2b42116294472d214a3992309d0e2295910a70e24c8518993121646b9233223145f98e1524a85c89198a9083092136a48c9d99128a674528c913a624d085165418e2464e8a9264a98d31752dc5d4bb09a0c311629454932628b92429889d98322431a5d4648bf152b88b9072134448238b38a31aca3aca2ea9892134431549)
(br 66
(k 7 25 0x13218a17159d5109d1c42c84e9022a2cf9a122c4a844a9215f254910cf97e49c5b9a212a554524d14c41365c8791062946896955c2c2b295f33e2aca48d10f248c949572a459c49d9f14a20454957276b982745c8632ba22454a9258c399231a62944c8c9149314a28952ae1226198516513a1a2a4a2e131545950a94a52f12309b204ae89713b324528952922a2d08a48c931448ca90c29235754f1534a521)
(k 8 27 0x12a25e988224a38bb544be84487d4bc5556933a58428d8909a2a4b380d5611611a4c50896442a49d17d1715444e8a552416cd10a70992545d8c71a2204618b715218aa783e89a1a25c8a8b222753117d1911a7524a7a5e314b09552ceb2a762ca418979ae0b72e6254638a9186169624b88a90d35f434c750731a4a736e26c3685d551524545850d157d3b1693146b9551069084c8890913449097e1512422d95f31e4c454a520abae257d491165546994f2464840c61252122e48cb28891921d4a79b55f4242a4aa6624ca8a894f1715544495d2d2624b09652a61d56709510e1d44595517d484b1a7e10e4bd2904c858d0f2beba8c3b263249396528c4bcc32ce2ea4bd7319154c204d30c3146a48a89314a41f4b38c509631c5b863aa62fa584b99921223a864a5217269a422fa2dc2056731a1e4b28c9292aaa7616b244908b72fc77))))
(k 7 21 0x20424ca9484484a697b2a252cb185489d59ca99a2122ae8489362423b8b3a4e1729f868a5e054ae29098953c2e65a5210c552cb38b90911b5344c48a95d4a993f13a5f44852d1325553b00c317c9316e2e5215ccb195321e49c2dd2f0bf5fc5354f13a91826814a5f859484b38690da35c408a913a314a7afa264969432e2a4854a5217315d2fa6d54f2b64fc5b9232a616eb385198e0c256cab09b2e4d12521c46b8c514a24511))))))
(br 107
(br 128
(br 129
(k 7 25 0x2fc31830d1f294a395712a4cc3987b4d44d88b12e2843c93b1354f407f524a51164f49d8494844f56913322448422e5fa6a1eca389b2761cc368810ea2244289d0d66486193d1921ac5f8790f6224c709b112a18295332d262911)
(br 99
(k 8 24 0x1760c3294498ce17c3a8490f214a5f44087526c264970339322d44291124252cab04994a6284a48910230c4993a2960e69795724e51ca186329c05f136b19430ea4495708924c24873226062ba8c318a4844a4610a51e4bc8aa10d1864bc991124443c94327a4855105d0f24d4b28932221ac438812262269892122c1324a8a517e30c6283113a22c5d84909b2d42d86910a112409692421e4888e20b22944a8458390fa214189512da558978ae5242549d0b520e3c8a49360f23f84392f1021e4890888f2274931292426282544c8894f42e82e8a612c4e94e14a24d1328417ea881b4430ce25cab14225e2e92712917e458538aa1264e890a861e44f41fd4923e2848689928a13c889350ea2744098613a358ab89344cc9)
(br 134
(k 7 19 0x14a132458492444b97513615444cc904c916116428c912e1fc2a97e13322249cc5252264a7147224225510f21361124c48b23e2ac97840aaa4a4b714910a54c6289719245c8f9571124a41125297e5d447d510f2186978ee1222a2224529872624a8a48aa262458ab0c21c4949761124a41dc990b62145389b0c361c4c5510f22acb5)
(k 8 36 0x8b12214a24c389761764283c93625c244ab0a527621ca587d09a1c4398970d61843a8a708661cb491f0ce1fc428a116e1e4690bb2fc664254a489712445819c9513a544499225e450a6a2be0ba5583f0fe2dc358bf0ea6481e4c94a41365b8ab27a0648c2559070ca1dc428790ea1ac4089b16e5248b09996e294c192a192c885b8fe1868f8a497613a2ac30ca50b66449d8a137a5ec429222921e494aca2ca294bf45c116294979310e214e48852aea2fc22cbb09125e2eccc8ee30e50845a52909453140a5163205492522fc55a2e5a82acc917625413c6486b10e58c2ec95524484c502d94a23c4985298a1cc3f885164164b504589718a555212ca574791214a45f8c60950ea1544b8812443c8a70c21c4a288d0522141c8492d24a4484c5192368488b52621351dc9b18a5444e86d156087292618c517e4588b90224c4b8a72640a558c5ba922845a94710247c9d9332241a48f848afa4c511))))
(br 136
(br 100
(k 7 27 0x24cab10a256a987f24e142908590c620c434c329e24427a30cc39674acb18af8c6112948b1aa24b42da9eaa6604bb94f12b4d449d0d0c351c498909064582946318a2e45b8a494e104978449269d8868639212ac6d0bf04998e9792147c23e6188b2be1d4368b91e425e55a662be8989589090624d03)
(k 8 26 0x5249d85d26a4c4a89226189b2d231c3c887112122292618832d2294af8872d420c750a547c30c4d93326a4c43489524c30d291750c54348f963256544969352d24a41d4c7112538af97e12a12a484a888921a5284a9362d4bb13d1424ec638b544c08531c979211225084f2a61ac10a0e91220c998970c61b42a248419a7a4bcbb2b22aa8684597e2d4ab0952dc15695849c8b21a908619531025282044f4bc2084391209e21c7f087156358b192d1744d4989292b620cbf031a7a8988996a0c34843f81052118c1b45d27a2fc9707f1862ec4088696a1ac248911dc0e610e244c50fe458410ba4bca110d2264ec959330e61b44789116a1ac791212be1ec5f8631061065a86b40cb9))
(br 100
(k 8 25 0x17e4349784308b1424e8930a147c284c097123e20ca193325e2e85fa2a1129689798e16e2a44ac4993d0d6274ab09798e618388bf29245838a1a9489e89d10731c9aab221a45c184a925a5c45c91516e3c847cbf2ea59c9693310a4544a52f0931dc508910514f55113324e4ac3c8b9204898a989312e5643597b0e653c41863a1a4ec3a8b718a0ba53c60c670ae4ac25cc511e214308c72f62dca903c95225c978c3142664a192b26a1f48109988226ca712d152294ab05b8691564988f22645c4092b0fa4543a8730f61545f8c314e368998a92262149d91723e1ec408a508130c5092203b98a2a4a50a64ac398ab14e27a41850a8627a1dd3b10a1ac2a4930c344c1a4b70ea2fc8b0a114a08e284c754411713c5f95130c868b712e1b45586b0a129c3c9729082455f3062849d89d92d2da58ca88894ac3a89d22e51417e8fa6a45503)
(br 68
(k 5 17 0x1452843b92f2ce18cae850a5643436917116152ac8bf13221ad4875)
(br 144
(br 92
(k 8 32 0x20423c5084596e2441c57b08a1bc3483f10e61850aa210226861a1a0fe318410c31842e82943c9864286d1521162ae30c3286d21c998410ba20ca892e1571dcb50a91ac284730a92ac294bf14f0e64b45b88323e4349994e043863226628bf156458a71ec2a410a5452d2941b4a70c61f4cc8528429561cc5392909e1dc8b05490e408459225d8a785288e20c3f90d0e61745a85505d152a48548da0d23e84f46916a5643112214a2a4792a208b176528ee68430c3f0369562951f5d415f294632ae51c30c870f64ac5089ea7645d03)
(k 8 30 0x25214e6394a154a991524cb88511021344a89b0de1ec41808121c618931e457425d4f29a4cc41a524b42894a0b4c50c71f4535310ea252398249560ab24c156538e60e63a97b0ee53c3c8d218a4280c4c32443f85587f2dc09b4f57523e0e43089714e1ac488851422ac1dc9309313681820c4789b102349870fe27654c4d86b292314770771342ed4314e25c1745b0b743414e6282e92e2dc8692628e508aca060934f4509564589e91331c18a458b74a42ec43422d7755c55cb70290d6898b9b222ae6292b13d4ec4cd81095976988289352e24a4308c529a3284994e968ac896849ab218c0848b23e44c294830ca6285713d1a43082e8fe15724c2995935e60c9996e1572dd7b12d4ac1a46b1e4a9035b0625c3d85d85d95955c618392561945587b4b4188294a92260e43292b23e4ec398630ae2143d86111e3c9150fa154cc8639291d42945904d9528185094e152489511025a8bf))
(k 8 28 0x152b390e5644985d25a47c4c85ec1765c88516e4cc419529e95913624d3113123eae89ea2e1165f8b3a921312929490752c4ad1312b204296438949730ab2fc8b8a722a4acb295723e5c913102868a596110d4c45388d31c4ec4a4458b728e2ac5388511a4cc40a1aa881dc8b24415d58d312a297841d5923e5242dcb91e408b174628b51869e899ace4c41fc4f2c209716e9e96722a49c8b95d0fa1545287b2e61cc618b51dc408116619729582a4b929c3a8624ab1164e85c95d2ce45c5a9330e630c9a8814bc899512844a903))))))
(br 97
(br 128
(br 100
(k 8 25 0x2223e84597e4344b85d08b484898930aa1dc4088d06b1361d49492721a31c0ea458ee1cc5148104712e4689a91e1362852128c28c458ca142339570811164a42b90f0c21cc1bc7d12647c4b87f1492fc284771060fa6296e09b2744b87d0ee22c628959323c86388889d09d22c9b1262ac6297602e84521a51ca59431849491626c4785245d1fc47d030822a25f84598a1751dc8693d0ae27a459491511fc9712f0772fc50ac62521065d8b211e1dc4b89928c5d460c94a425f4b69650b218a9583fa7a4447908b24c22c9d08f0fe2ec2649305d1f44e84d93527a41c7910d10423ca331ca5)
(br 76
(k 8 21 0x47c1023a88d2845585192a2fc3482453125247cc096510252826c4784b12e21c4095523e63aae12a26c5aa762565ad0304a5452ca529132aa20517051a524c4930a797e1425a90f28625e2acc71362e6524c893d21e605170a52049d8aaa2613644cac8a1312a5847d5128c1028ba662a258c6989d29618e87a6214a4584a86b13a45d27069206284518774ac17ea58770da53c9d91f0c228d294d42d4558a328644c958a10864a48f8a191f18499895a06142248af9595450d)
(br 72
(k 8 34 0x8183b9110a233234cba893a6a4ac50a92142b684aa7a0a35246287558c4d5131e418c4a93a18a2746d0954c45d8484294592862b621d2b17e5154910243c5d91322c2848f95f286868ab111121286434a68871564aca3890a0e242af84848190d2957d0d612a5f84a93625c4acd30932854913561c878d20ab20ea489d2062849589596a4348985597e2482940d21e49520e678390fe0fc4386b0ea314499554843e82920657431449c9508f2aa44d3b26221ca30752fcb288196a124254ab098a9e50c9d8bb1a62fc248a793617e559632caa485449551449d3d05914a1a4a895f0ea2ad0d11f2068786294944423e8193aac89a8a28bb2be2be9395529669c5f88f8bf43426d2152517)
(br 64
(k 7 21 0xc716e4ac274254b726a22c6922e0d22c91314912626d2114940c5243903f94a47c4e9550aa314478f212a2950d0972d4524aa86b21a514988b50fa51822c3c94a2dc4389309b1d4a2863a222f6a48528b72348686d0aa051a4240c8f12651cab8c710e50c4b9732d42ec490793141d440d4f11144c6288327429252a0eac84389d29e44c574c507724c518485491265a90714a1d4a1)
(k 8 31 0xa512e9083924e574699490b7274b281d062226c08528b22d2249552a22262ac7d1494442945514928c4bd790a50611a45593b302274b79274d4605990a7a9245c9395529656c8994323e4ccbcada13a302a491f226544cc83951452413ae99b907a184950626644d83491616489951146988908c727a4d4c08a50a24c4b509598e2749a8a4a0e4f44594f11e52c8f8256308d22aca89351265286396a262bc8a3226c482ac610aa28c5a95133286850d4b14922c4f4573164cc256528ab57c434d308b16a4184992141c1e51f11f43d29)))))
(br 100
(br 136
(k 7 22 0x4fd29043ca31369d9231214a44a45707920c24cbf22c4a58b05921ac089792b0d6554878792ae51c9eac628e4348792325e4cc4794b5b426c95a4e0832aa1ad212e22fc6309da561a43f88512625c6d04eae24b49a95712629419d3b2464cc9392f44c2344d88f30218c4b8a51261fcc70c727e25c4e89d90a2443c8c50771b51f05fa5627655ca39352961e4978c70da4b9630fe24d030c71362fcab)
(br 144
(k 8 28 0x2a20ea4ac9e9224b42f8b70da1e44698128c1e43a85096e4d84eca122c2847d0a12be0ec3186d09123c3e88b20e4b85184111a18c368791021f44b8c214214f154ac94625c839261222852709720c07722c2385312617ca310d26c4ad7514f20c9688130250c4790727a44c4fc410fa628458c712e34828d1f25245c8997324e25257d4925a5f8518fe1361024349e86f3145095711a45c3e89e847a2e48ca790d0fa2fd1313b51c53c408c20c6838378ae1163483b8da0c63f84086349c18a8b86b146434ac96e5c8468911261b48f8c725a5d81dd2907f4b4348931422b2ab89118a44c31c44c8b4ec4ed4713b1422444185325e47c428c73421a4bea5627631ca388b14429e9e8613063148984f25631845aa22a20ee95a06528428aca0622c9e907176294ab)
(k 7 23 0x458d64bc4ecc72844ad6108b20c53d0d29624c9698109598e142459610c64d83583593625d430711b413c132b198e2743186d47c132388f229eac82ce3b98e52d5112b0fa22c4ac9da065cca79590a310227e97a1a21a4188691e1694ad1509d2569e89788f92b2445d88a902274b087345c142869510f24544ed2b50d4904588693527a4ac77156488590c64b4948610e22dcbf03e98e83913)))
(br 58
(k 7 32 0x4998e21c5b8830a123c818852521fc4b8d300d2699032852b1dc31871484b188d0da2ac4583c92a0f24e95904086321a4cc9796a58cb293d2264acb09172061b4459150ab2749118a1564c89092d2fc1e55112928c878bb)
(br 136
(k 8 26 0xb738c3e8954acbc90f11e26c258cf0c62d49486289d1021c6438cf0c62d4831292925187108b2ac5d81fd1f090a9e58d491165b41dce322a48c989270670718de9392f10e25cb398721e48d2b0ab146869221c62ac5192f1024ec21c5a89d18a22c528a308b4a4318ab2ea958bb5a4146488919565f82447944c20622cb289d27a1e428d0d1c648c4f55122a4c49110343c94ab21554849d9632ae26252826c5da4249d2b14f4f4484e31211c620c6b0aaa423c83b97e276898b192b2ae4ec358ab136244b512b0a2434948ab28427ab88a513b204c1886a5225c5584b0fe51818c9b2564bc8f848a7e1e44ad2d1062fc22cab0a319e5a87192e438b885090e20c9496e1361028f93f0bb314a78b991e2fc7192325a12c10e5087f15622c42906a38718bb0fe23c8fa1e12212e9596310e1fc558bf19e8197206b06b524918974ac4d913156294c7)
(br 135
(k 5 25 0x718284718830fe51c5d89d12e2942e9162fc9794b0c65649498111e24c8f95d12a31d31)
(br 92
(k 8 25 0x2846b07d25c1ac5f92226c4088709a10c52461c9492713d38cb2a560d64194f20e44c9f85098a4b428c4b22c1ac9f99e0b758c7f03f9061065084292212b2e24fc911dc4ac590958ee49c5b8971469484399e25e25c519272b28f9551635950d08525614a28c770d25cc9d8a8a3e55c8393d0ba44cbb1072562ec978b745c20ca492b10e27a5087d0d22042683907718422c970812561a42c93d1065a84096e1b49484889b1292849d90724e7189390713b0c6719562aa2ce9594f2764a45589710e4b4a30458d628c368e312e2ad4714a08f28c2049592d26c2149d83f32a0e4489422e24b4a495943420ca50a545c9498a2a212d1dd0d11e1cc2c8490c214a458278da1f44348d0b39022263b92728c41c6917310623d1f08b244698459565da420ee4f45f90d27627621c55a5645d03)
(k 8 28 0x15617e1dcaf9551361b44a8871162aa558a8a1a488a894f2b2918508b519c2d4810631e448cb715555c2fc91a8628ea288f8a54ec27aaa96310e564a594524e4ed3507910e2545f94328a48c9d9274b42145aa520792dc5ecbf0a112ab186708351c9384e90e10c4584a8bf2ac1cc5f8fa0f240a561062ac3c89325249c9e98d09626ca38b70b222c3885a88122a544262408d627aaa830a1a2448b90312b0f26384b92a2926288b0a48513144897929431cab0b72469494216aac8bf48411a488932265a455929102518bb)))))))
(br 137
(br 128
(k 8 27 0x8b0b5085594990a32c433d3b2ae44413f4c4868a32d4a10991426289a9332dc4d49f91f48422ec091f27634c888932864cc9794517e4485f84ad0d27a604ba87f2aa31c938a525e4c42849b09322c285111a22625896e18e678534c70fa18cc095f13a50ca59272224ec678d317e5549098a0f24848894622e225451212ca5aad209e8c3a76276989111a4aa89ea8ab48913325e48f90d26a5d8aa97318e0b73140ee699071354fc5b9332c4254bf0b12d44d42d49aa762fc4994a37a63a4205ba764fd2110a27ea68c717e274d11732640992d53f43455c99a5e18b5cd3d13549c43493aca0cf2769aa8a07733ca692f27e57c9d93d13618e4ca6227a4cc9791211234452a22ac849d1727e27a9590d23e4cc368d10fa1544086391114b4ec2c4630a1276518994d4314588a329623c5285297631caf85297e5d52113509b31cac8630b6314a193b2be52c4c88f106222458a31acc9)
(br 136
(br 100
(k 7 21 0x1212dc284d12ce47cb49272664bc2ce3b88f96e4cd3b050a5a28c4992f29e624550d15941f42e4d10aa9f81dd2d2e28682c52d1b427422c4f4d11d48f95f12d49c52d670b74ec95b3e14f4f49d98921aaa84ac9fa769a8588bf0c3962938c621a2be484a323e2e29a85baaa18c958671ac2942ea2fc4126cc7)
(k 8 32 0xbb4344fc4fd2d24e958b8a620c522c5912b4f421c8d11e09d9365daae14620ca10b110e33c5f8b5142489721623145f96d26212b2dc629711312ec2b90d22d6902952b29657cb888d17e274478932aa20d6919c2dc5c85ca1a604b49792242aa244b289b2e426c8f09d9169a89eae219c41851942172bc89d12609d22cb712b2fc5a8418bb2d28685899e1d4434891dc5e416253d2b21a5c46788314655444ad24a816253c5f8c54fd550bb4ec2c53311258c9785da622749eab21720bb20cb70b257c2e4b495d2b24c49a99b31a1bc2b9710872ec2f86b0ee0b29385b94227a9d946176338630b72fc2ec8d0bb33c2ec930b51d424eac87d27410e5ca420d22ec2082507a5c41c8610fe2745187917e4a84ed2d0470e62624a87d29e274bb0934844b44117226cd0935266589a216a28c2ec50936554c7))
(br 144
(br 100
(k 6 15 0x8d1261dc751522945f8c70bf18c1d51f0be97249c5289116e5185b93f1162e2639420c62c53509b09128c4b54b051ac24f4ab92d57c198338b6176b98ba98e9d82a4348390c22c48f96e1164b4bb14a2fd17)
(k 8 29 0xa104385196e49c8397317155cd088d08326d2b2e44a83152b2765491f2f2136ac810e47c9e8572aa214509725188b12a2a45292214626c588fe1622dc5499e1521622e4a32d41e46713b1a645c458b511a1ec5286708526c8f0a32fc1522dcc531c13657c2b88d10a20c488a14ac2c4d31525e4ac88f0fe31c678d21224989e93b3320c22b25c8b09892e6588528a93149e852af214a98a5a2ce5189885490249818a5c9352f24f4529732629688d2fa0b657d3b12d0c44ec6722a1721c8c4896a625744095918a0fc2697d22a2c89890d2dc51816926ba8a5896a9a4d49394f3322c4a19172768f82fc930ee488a193b2aa5cc490af86d27a45c9989112d41c5f96220c4788d34cbb02dc690961743793d10241cbb17e1a68f88511a2d4498a310612a958c71d458421cbb0bb25a4fc3aaae6344d4ac8b74ec4c49312d47c28ca10bb244d1))
(k 7 22 0x2dc4ecbb29a2442dcb90b928c69cbf16a27e2c44e95248c19549d2d5cd2b0b15644189fa1a25ac08b9a6a1a62e52f13517634d1f1260b38691dc274872ec248488cf0ca4cc3589d1625489d9152e647c978cf17e2c4b913b26c5c53f09b2dc1cc5c9691369385f89397225a5da561362fc990b52d23a89693f25641826cb7284d1027ab21365493f0ea264c7))))
(br 92
(br 100
(br 104
(k 7 21 0xa89354ec4d52711f44447c9aac61123f8489322425896d151454316a78979364ac4c88d22e49c5452110629e49c8b27e1465882e94e27655a7a2a229e90967206214525472aea182ac539351325953b286204a491f4b459423e48d514f4aa9430794d4908b110626d5912125a8682fd4913f48507)
(br 158
(k 5 17 0x26c14e4ac4da422228789da8e49c4ec8f0b125c194a197e2e29f8b9ac62928b85fa8a25622e9d8d645959)
(br 162
(k 5 13 0x1152a20814acaf93b2c659c8ba06a48459625d4a5959)
(k 8 30 0x4ac99831a4251c5549f96549c8a84fca3a4e4bcbb895a4254c3b981132256b8845a5221a5c455a66a483e851942a885252b22a2c4a889940c29e18cb9a4217ea496d2664a435ac203097e458938f240c40cb127e204359214d44d4949490a49464a50d2ee55c8187928e4bc378869562565f8b758c15c2590d50c10318c4c91116ea78bb09aa9e948ab47c444869811022652d15510d4fcb698511f53cb997922a684c094726650cc88892ca264484949832e626c999433426444c971524484ab10a02aa5e4b444a1a4fc99a062429a871162584a8ab20b11221f4a396529e264468890ba21429ca30a71dc16cb723e1ac2dcaf8f243c67d291030da4fc3c8b3890b0e264a323e54c5b92e13525c2d86b0c25b4c496530e58caa8284a323ea892d21e2248109b4bd2b11f13661c8794b25e2ac239352ec47a762921e4af8992762c455a0e17e4a517))))
(br 135
(k 8 35 0x1271122eaa79450ba2d42b9232864cc4c4731111222344486d0be2999f3060b12463b8f611122c812e60a94f4588b1a2260ca888911a1464098f2e648c9989929c1469890647c5c55704453128ca8899266b389d92e10e5d8a697e4bd2b11e5644c49589114300685b1165190e10e29839ae60b40c49111a4cc9194e122ab8889062622c4ac87e06b4445113d162234cf03688929e454a98470fa4d4a32642469897e0acaa20915c53d26a49ca310e26a3c8ac92726a54d2d19e48d1f0184a34b4a93444b49792313d47c4ad3b2ee55ca293540c0989466ac1124585358d3b32e59c418b3aae47c978bb12e9593317e4b52901ccab81dc872c44c54f1021e435a56262b99831322fc4c48313114e4444484759c4c5231312e655d4513b222a99164cc979472b223c8f9a62568b8e3)
(br 93
(br 104
(k 8 24 0x458a494721a4285b0ee2c4918ab020d2b14e45a224cc979170a755c296b1a7625622c61d572664bc9191721aa184d55924e58d0701888911aa8a3e10e1364687d1022c45a8a32a247c9783b87aa785449d90726645c93815c5386520ea8a424541094928e214b189b0c49102d88313b47c239461dc1dc9b0a31bc1685119e23c348a891123448c989110732468fa7a11220c3793105b2442b82d91e5588f90d26a48c9991122a1569397e11249cb10b103797e11cab22c2fd0722e2a8b984688722ca908b0ba163214870a91c4288392464d456481159594564892922568891713149c2625499e1121c4b114922241c5a87310e2c4a188f8e2484988832ad2d)
(k 8 21 0xcf8c392713d12b28ca694b18a56491a5a23c53a6218a4089111116248c5f8af927127444a485fa8e48d3114f50c1dc5708e2222c5572b252c4188f22c2a43b94941c25293894949266a78610e2204b38315711234a42448895633ca6a6250c22c3bae6256ab9070a5a222523ba3e25254a1a05253153d0d37e64c9e888a3e2fca1896a5259c5893b2a29782fc9392b0a713c988869311dc1a4572861564285f90e26a8391647c25626c2761896723e538c5abe23d5110610c53d5719e33a22c8f9972ee59c5392f0fe438919332568392720414617d31162294d48acaa228e458bf043a8e86891a0e29a4f45888b20e4d83ba7623e9789190d55d2d09d8fa2c45291115947c2ac8f03483d29c868770b624429d1f11a23c8108110e5a9a69089694915248517))
(br 149
(br 37
(br 152
(k 7 24 0x4b49e99551ca797d17d4bc3149e95116e1dcca8990b738d1f12d142315690a788b0ba2dc6889b484b12521a624228e589164bc8f8770ba56caa93d0f62dc29c26c8b28c29c5b9a22a4a98a89c658c4fd2d4ec434434d3199344628e34441dc8689916e25c888d115226c7192927635896843a3e444948b12fc14ea691111f26523)
(k 8 23 0xa8869853d510d355c6896329c3589d9364cc21ca499b1164bc830b10b634cb7444a68a8a2a13f1a69dad21154ecb297121a25ea88b0a6a07eb18710d69489d94925e554be96151420651483b121ac8b94714525ca48d14f45345843998716a4f53b29229aaa8aa91f206b882053b644204a693b14a319a113f444544a4850ac2be84f4974a463ca78b738c5446a4b122a184551031ad211291bc2aa47ca2a9e40c9e83192e48461d690875b4a394910d534b18990d641c8b9292fc4eca39112c25441a62f87916eab888ac61bc418bf292434838d123e2648ba5a12127a0c6c18990a347c9694e1bc3599f20e51d23))
(br 68
(k 5 20 0x21a10e48aa231499991286084d099924e58449ca791f13245c548d1286a4848a7a53448d2928a5a45892d)
(br 44
(k 8 37 0x15518d434a48911912229e827a309c6484489272925a499a620a348428c718c22d452899106408a490d454444554912c429e8688d1224546d28a45c2145a8550d21b43887d131244978bf16e20ca7843a2a4845888d34428a3d8432a47449d850962234418f20b1246204a385728c4186b27a1942a8851231225f9730948d6a48968d22342dca52ae2a45085c4989a6524468b894227ecd89fb665543d81e8be0732ea15c8387d2aa1b44681b02666c3d85307643ab60a7a624f4d30bec39a309d8e6c985b0630c4358a78439a6519831c60aea190d16349c20e51d3b5cc4184c4d326a38c8388311a5f92329c25a9897324653cab97122e60c9d9295148b02054f0c64f496a422529d89e90d2528889914f6c44445197d252264979715248b851952162a298a0a527a5b44c85f06e58c69ace51503)
(br 88
(k 5 18 0x54410ea78ab584155710ee2c2a696d1214c48199114f48c22d3d13226215535121174a2917)
(br 162
(k 5 14 0x1511295a5652925f4988caaaa2628f97327628e818db9832ca5849aa5a11640917)
(k 8 25 0x2761462644098a1529e8444459a60e65189710a16c4d97d0ba2628682e952264a70a92ac5444f5312fa53ce30e32625f8a7aca0de13134c8115629eab94721a0de509352ca3082346b24e2ac9a87b1325b4b189b17e45c548792064bd7307b26238d230a30a3116684444ab1325387908b2fc5958922e40c91a2a0c6131544e30da2628a9632ca2ce628539364a4484629311311842b97315127e15caaa22868988a89312aa86ada2a40ca434a716e264c8a5a1521cc889732d226c4c8b54f426c53916242524548f21220da4b87910a2645189b1165f828cc517e60c8393d1162a44308b2ac28434cb712e4f45f8ab0aa25a5488b1ac8b8518bf40c83012253946a884321a4544687927a2a4908bf136122438429161c6ab842a5a1343490309d90324651c1f92217e468b510e10c4584d0d24b4549632ac2a4b7131444d1))))))
(br 72
(br 131
(k 5 26 0x11f15251d350f2654ba98d2ca3444296d2c65249d93f13b4f45c50d2be26c9991717e45493945)
(br 60
(k 5 13 0x10229e8f88a93651886a4e45c4f48a9a21fc2664d99e1032c4bf16a28426d63)
(br 177
(k 7 21 0x24e02aa4e9e90a22a4ed3113d07738c86a3e0da5589387e2c44387191651427e8f93b1622ad3511527a5084c5511429189383910e4ec6793d22a2c44f5514440a347d311c64cc91952262698918d140c34454903116a1917)
(br 134
(k 6 23 0x9191125e2644bc4853f22260caf8c50f618c4c88717334c3b9715644846122e1754851513f22c445810bf23e2465394d266938b894f5b4565350551a61848a93f2a228531)
(k 8 31 0x47ca394d25e50c1568f862154315811475cc5556d0e35c421d4f2ae59434490a764cc38c1dc71973292146aa8998e61ec62a622424188719e4082154748c16c9b1421c64c4a911f028ca747c3b887344548a12ae072a488f9629a838c98a7e225270e327645871a8a055a3e2f96b14652cd889fab257ca28a2a464cc22c2f9420d117ca393b2144fd970a8a3e9789faca116ab94915524659c3986326611698a4e9e8c497d24650caca2a0aaa9e5ccac95f2fa9093f22a23eb69332465150309712317ca49b132e5b48a858a5e47c9986d0e3204989274444ecb99030539035cc1985d15651c5f93d1468f898abe4bc4851111224271871a46276ab898ada07714228ca728e2644393d20648c22c8f17e214a4a9e514999a61214f517)))))
(br 139
(k 1 1 0xa1)
(br 177
(k 7 24 0x4a44a497a1a23e2182ca7a48c8a93311f4b40765b89795f29e3b91518a33c478979362ac154a74c44c48694f4fc0443096123e1c44088911e3683b8c619e3c85f916142a18988719490c64bd1f0814343c8ab1315643895214e21c549230d62fca188111e51c2be3b9470d650c8894f28c718ab3444d42152927e38cb09152a2a28948a91a283826d0d10238c548429560ba5b88b10d1a25f8790a70022dc6888f10e888d214734503)
(k 8 30 0x2424bc819692fa1a6aca9e5946294d316624968892c2081a9e8692f18a2acc592d44416ea79c60894b49b1214cc1212a44ca9e22c438d117348c25c9b3164cc97888a5a9e89e91f1ac4f452d110d1545811515b468438c811322149992327a4b45488b2223453110d262a4838c10e98a5a51843aa2154a78790439026983697e0a321ca69a20b70fc8b0439c65356d12d1164449b02fd3118acc9152ae34c5105091121c9997329e1442a51f22a48c22d5f43417e688a713634c9909993638d030a90fe1365385f2a240c45956a384292d027a4255c5596d22a544ac88aa9215681a8e1568fa861c617e29e53a42838719472d226ca1959292a2929))))))))
(br 82
(br 147
(br 113
(k 3 4 0x3d97e1465a8ab)
(br 81
(k 7 18 0x11f101214324bf1321529892112210a4584290211e4a8b114b14b1628088b16e1bcbe94d10124461d3b09157c9682a46498e8789d8a91922c490976222162b48909522be648994ac2fc88a463b831c891320f2314c917623e4092d16223e2ec489520894048b1490812a4648bf0c52645ac57101222449334ac5b)
(k 8 28 0x7722e09aa92b18484ab08f57c62aa64bc9d8b1a7a27a3148b2ba14e588808a498e485170bf51cc902148b21a2ac14839405592622c64852910d1769186384293638847c6907a4a8558bb13b162324a68ab10e434a716a45c5f91f10a10e254478bf1dc9104593631c5f9231923c85f84349488f1166393d08b164a391f4042a621cc72561c4524a6a1a5747710d24431495062a5658863a464482625fa022543b9231224c82ed5909d0912ec6390725651d4929a4b422d3108b15326c9f88f23e51d210912d44444a85aa5645cb110d18e4484d93220e9190211f4c455895a4219218a5da5248ca9073023cc92ad2118a264314871674bc2ac7b0f245c408629361632acb70ab25422cb114b2d4a10a48348a4a224a91719c2188111e1225384d8aa1924289893a28533)))
(br 157
(br 113
(k 1 1 0x12b)
(br 128
(k 7 22 0x59c50caf89723e5cc0f262b0e90828cb1ad257cb295923e9f845a8a2928882c4c54a49988891f2522853515b12a4784a92619e818509562642922c52b055abe314a38bb484bb9352664bc8f99213f484b512923e838909731655a517)
(k 8 34 0x12a162262153146b4973484c505894654858aa20c518e9485713a88854a061425586292934c1644e96a0a32c45f4ac47854a3e22e156549112a22dd4711112151d590444c54ac8f8ab3221e4be94b2ca2d4498cf13aa489e82a5312425893505657cb29290ae4cc1a49698a5444854914e5d81363992909e539872a6242629630e2564a588525a14e8f8908ee51c1cd2f12124c9989d0ab28c4ad3f12b4d44846295205b314498f227a2a42d97714250c9788f1264d48f9332c426c63a061628b9921032d28896129252c389472a24bc8f8a110e56424c1e4c91111dcc71532062eca392f23ea78b989795661ca794b26c22c8111f23ca68574818b1325452864b44a93322e2a489045a5254499029d110a7484518791512c48b12e2049992f13556425662a622642eca912123c6786495943c5a895a061128b92212932507)))
(br 163
(k 7 27 0xb109b534afa62126a78ccac6152388a68d2594ab854a9258455890942156a8858a222621a488ad21e44488f932132534a7ada26a14e47c2646397e43c5a5110993145b8b14c43ca02116648214a4a42404638890d21e431c99222325592062420b2808c51014442a4bb2061a44487916240917)
(br 64
(k 6 20 0x11f12b1620a72ec693020d2248969011845485893a2022a4908620b5404852a212a34c58841952628808a2285310679212ec9589890e1ec4584920e639170c726444879)
(br 174
(k 6 25 0x176584a489102a5292b2604b68d314e8f949222292488cf17e2844a50d2a223e628a891f1269085584795263a622c6524488c7256448878e329e224538cf17e34cb495912a644a88a1264c684acb127e64879)
(k 8 23 0x3898e25c55808a2e8a325cc91a618a1dccf09722e5b81366392e5f83244d4bf1424b42fd4925c458591a633c404c540c52429cc92ec324a90b1254918a88649222844acb16241423b90f2423144448b0632544a4ca95f11e24c6290f2a40412a4832ac388cf17e14624c8898e2921529085889b4b44ad112862665f90d18e29cbb0c51621085252b21a184b48cf18a43c4589525a31c5093221e5f4cc88b162524445690c760428521404484116808bf5244c92318a2d4498850b6a928690f08b2a4524a12453105242ec594c54d1562d45b8c7080956508244631c42acc18a224224812b5250125e48ca293321e98abe21e5a51113133c12b23e5da6238c838b511e31c6795219e524890f2103404398cf1a622c6290d2464b43c8a92642029591f32a57c9192d116174c9095a6226a809110b755c9993645d73))))))
(br 147
(br 72
(br 113
(k 5 20 0x156be94f0ba4bca59652e65749093d246254bf0ab56428d471a233ca28a1)
(k 8 24 0xbb1562845644902fc9d0bb3154916a20e53c9599912a2fcd11429985f8b50eac485d9122640da4f5330f61dcc9152043a925f9164fc3c85d99e0a647c649621560472545a91721a0c49985d0871544d8c4a0e26697976156358b11492a44c8589921e4631111023145a8b115257c9d88893b54c6795523e2143b8a105597e4585f97652c445871474fd210bb2222ac86899242344648b10b99624344a88d08e2743783495654c5cc9b13533c2ecd10bb1dc4c91615622e4ea661565085589d2d419e2acb116a9f8791cc1a22fc86965136ac86784e9a2a485fa4222415c57ca497e45857ca697e9f85d8434358d1524a694522a4f49087504e5f8872621764795604ea3e1ecbf264256888751e43244583245391647d2b2c41a22a90a13d3249891f1a25485494251817656d0d27e6249aa42131445590c92a48388913259523))
(br 145
(k 1 0 0x0)
(br 113
(k 5 21 0x17e2ac508410a95a42ba5618c4d90e344a58732e657c3a87f116264678b5)
(br 77
(br 81
(k 7 21 0x5b4b4a5a4ccaea224549a98129a0bb1f5490794f42243687d162948950b12644b4a9129514242648b15644f41f52b2aac385d8b110d66c5384597e10a9097d26a61c61d3b077284a28ad98e0fa5152b4040ea58921302444949010d12ed31)
(k 8 27 0x3240ea95a224b4258bb252222a79871012142ed2112b4ec62ca110152c202a496725a202988c91522ce2545585ccaa9295249697e22e588949520ab524c913161c37ac60bf3244442546910a6886b1322925a8791492a42048896207e539214ac2fc5888f1922045489590d2ec638cf16c444a592d14d29c7711108e29d3b18c29c88864a5609d12a564d399511e51462ab61429d89908089d2424b53d12a5590d07533c1d5315cc2ad5308e12a3146f05b19e2644446f14211c274ab2c41d44c83d2d45cc5584719c2dc378b119e4a49797610d33c4ca9e3981cc31a0248431ca125a83851c98898a02a48c52fa11a45cc92aa434214991622625482fa405495d5211074ec2d4559424a533))
(k 8 27 0x4092b04492a564b125213a5385b10a0a7274b50a664c468cf18c628c70b12dc358790a724231c5b9470d65485f956264508879591420a62ac22cb716a156254c70a72ec37ac61e44c9292423985d8c519e31c5f94f23c05390f344b511e31c89262484948908d128429e224d11424a4b108111f43c7907726462c878792a44582848b16a4342d4a490f29c484c70a72a40f45f17611643427101514224ab4ac4844850d11f31c7528c4d44ac809a248507)))))
(br 152
(br 72
(br 80
(k 4 13 0x5482d4a92924996711e144378a312e26c55875)
(br 98
(k 6 20 0x10e45a92888a904b26c6794e1ec3a86f07248c08248ca72222fca992647c1a4549761165183493a0d258899)
(k 8 32 0x20413f4eca91a643ca189b22a5447189d0ea4987f0de1a64387b0e206894ea784b0e626ca993f256454b388720c47843854a762142489e94e14e91833962454ab12113aa485391f4045cd0d2d419734cb131e58cc09332e643ca18832920de7189b22a48c38cd133c16a69a220b251834c558909621a24e8852460fa4988b152545590d320c4d9151511a2a190d25625609268959296644b995f14643421c4d92f12634451a422a48aa922ee435112ec0e313b2a4a9a4223c29d1f0e333c4cc9b21e5248690122a5a9110da21c4a8d31464b82d4b11a64c820c8793313680899843a1a455110f64844b82c9461111dcb510d13a4982c6aaa3e48ca789312e21c5383909613cac93521a26c8a8852640ab5442f88f13620c8a9430fe4cc17c930ea14eb9865264bc88f8d20be26c258aa08e458428ce22a26487344484698932c4bf)))
(br 163
(k 7 21 0x12a284bb8a72dc1e8671764545187117e31c524b509dad2144a693334e588ab12b26410e5d44bd492d45188b12a1b4409510c72741a4bf06d2c4485590a7a564c9a20b54ac2048312b14e5d89915629297862b4e25a1889d2a4102348991a21a25f8951152d45d8558c52a4a6a1a0ac8d29d88b1592c4628c70b526437868a1a4042b2348b12668884c90217475)
(k 8 27 0x809112044934e5d49e8a316a2ac5f8711a22c4254242809624ac2c4c516a202868808b169c4fca11a4276959522764cd2d0808d26389589694b2fa4d4a9959126284628674fc5d883302c38174a795263cbc90d2b2604a59491065cc88ace27e4ac4a8c520217e589590a1434639812a22fa53c5d94d2e64b4358bf2b22c44912b2a4c397758c27e27e9595240555058a562564185b1262148692d169284808c718a104288712aa2047509693b18e4d52b2641944448312e31c5390109aa7eb4a5213b53ca48c0a1a5644c8c72e68a8a18e32c61c458853c419012568889fa4220250d4912b284718d25544ac5893213a4fca48bb2a438c869494a52f)))
(k 8 32 0x56d2d16912d5b4688ae8fa61c4897d29a2a42224f575524524b692d15655ca9aaa0dab1a561614f57316127a52543132051a925bcab84135e2ec5092d4ac4fca49772d250cabb062c44c88ab0e484b9aa2514264b39492e650c90a6a25a998b484894253c629871322a45f5210fa4ccb18bb13d292b989eace256525432ca2d2ca8bea9a2e64f5551714b4a2a5e192ac8b992125a8b814662a565c45b8932a258c3893513248496a522b24b45d97d2aa2444089522e8382d22dc94a422ec5a8931a22ac8195161c9789d2c65249f96d2ca5145251112925e9e8979875f461d171594d44c93317d41c50c97aaa808948a7a425244a501206674aa880a2ea58e3)))))))))
(br 139
(br 137
(br 128
(br 97
(br 140
(k 6 23 0x2552128252c9e94525e4ccada7640c6387f03496e3c84cb2213eb982a93d4445f82224f93a579650ba3325a939)
(br 100
(k 6 21 0x14b0d21344795f2aa534a292105d94a3b83b94216c1065088b27a1764689d0f20c44795e2ae26a889331424d8508a531c23d1f121136275030bb0af27c6d05b93a27c81052a7628499099103274bf)
(k 8 25 0x52ca985d13611f52c4a8628b54ec9586986992a5d89a93614a458750a515e27c9d4e42d4bf0b9a7631c4585793b11665c7726652c4f4b31360ee254a50690c52662bca994b4e4528912b6958ae83121a4849e85914a5a83ca0e50827c5086d09127a5789e99e12a3a84ac91314314b709154c468598c29c9756241222fd3528a4f4a08e22725049d8af0a523c6286d0a527cb28bf31226c4ea1204da129092b2ca49ca08a09211dc8890323e664998b521a4d48112b2662b69a89aa7626a258331062e68f8d317e0d24e8c396a26aaf89cb02116c48b98bf5541668190912a1b49392b09a34d41052a6a2d43913b18940d3d0a516a2748104594a1ac4687516a50852a1a1024f810e2da6a1a65bc4695b26655ca29092824f53b2be27c9588f17e22c3a9a72bc99)))
(br 105
(br 64
(k 6 23 0x2425889092a514cc93f16e2342e2a693a26e448b50795745095516526ea08b4a1a1428890923e0732cc4d93213626490a6628a9a891)
(br 88
(k 7 27 0x2ec2fcbcaaa4fd352da55ca686f1354ac4ad5f2862bea2850d350daa08b994b5acca88893f27626aa2869282678889354f42cc3ca6603caf21a5354dc26c2447d23e284b886d1745044f56b5a42ce1643c8394e4ca9690cf1a52109b0da50c3e8888b20deb8857a420e44ca3215e2be458872dc4d44cd3b0de26a8f8b72d22764f51901ac9d1229c9191362644649f2bc9511f17627c4d8b714226489)
(k 8 23 0x1f44cc958c0a422742ca7234e4c86909f2243186d04ac6b0f65049f93b0820acb72542645990310e4fc9093316e3783d8b347c0fa4c92b0fe2dc438b528a5e4348598f29a82e8b722c264bf05aa761c44297324247c468950ba1a45b99e21a2842649f2442d62565ccd4a6a5f49e93220620c5996a2dc4d43a9070b615c4d8b312209ca10b72ae57c3689b1a44cd1904c89533c958b316e5b48c9951e42cd0906b5a42447112b2fcaf01f46f2cc5798a0b54e4a095f2aa274578410ca2724ac4e9351dcb0848a7a1c42848909d2fc678b4af23148ca220ee3142e86d05b8d6448b3135254bb)))
(br 129
(k 8 29 0x6893218c678870991366384da22154428910b51e44682864d9221ec1acb995b3446788d2765785791e15e4a8598ba1062cca509127c16a4f87b12a3129e8530ee15ca1079222264c514120426c2d416a26c5786f3449d0ba254b31ae21c4785a93e2b6639210993151906795e348508b8a42232408695a418a4d89d93e6244682b0ae21c4084b0b652cc904f8912b6628649212bc8b09b2241664d83912a23c458a52ba1a44389109f2326289b95e2824089926a2242bc2bd353242824585796ab48cf2c415e4d4b10a587f23c629362cc325bf10665c10e9a93356c8f8598ae13652c3c9691662c444993294bf)
(br 93
(br 64
(k 6 22 0x27630e4dc4dd65514c789da96664b19752ae141214baa4e212ae8b2aaa14a55d5f0851bc998575374844185d4a547c29484a1a09224426d9944452d35)
(br 174
(k 5 17 0x58c5782451116e27c1dc9d91f2ca254e89450d24dd391414d4b10a095723e5e4af97d245992ea1c4848c5)
(br 196
(k 7 17 0x1b4689122342bc410d247c26c27d1115e4d43483d09247cb118a0d24d42dcb12543081129391f26e222a585d2c44d88d13e0aa688b52ea488224468952563593705212ade995282b489a8aba7a4ec9b94b4842bc534d12422cd09)
(br 207
(k 8 20 0x448d710620e35caf1571576bc6f19b5940cdab0ee13a0cd4b0a5aae5f44e51154c0de0d295aa633d871654241ec1ec832a68f8a588f89e16e2e8960661cc3b8848ce9d84588d0f612c4299326a15c1bcc912a12a5289aa3e2be8483da965f826c4713e28a9b8458de20c444731ae12a344418a2a6e5783d8af0890b23b8270721744284b276488c18af10a2450909f1392445b9192e24348488d18ab28bc84a89d4e464a3e3584e51f13944455d4b11220c2744493d2e22fc4e4691ec59d371876044d57514160c444850c0866222534bea724f4a195e2ae504b798128612c9e83da22cc95f1570b144426c850f6224c0a3229a514b694327a4dc8f9992be214a0aa62fa4dd0903488e4dc4451916623e3b8af4ec55)
(k 8 25 0x282ab99249c4293523e1a42251112217d15e4893511a1845b87d14a0ee448a09624dcc08578d211688a72192ba8449396644bca094d32a8c89ca121129e89d93524250ca59812ae1414bcaba2213a6382a8d15f44d488888aae13a3b85d2ea58c2589ab32214910b742425eab84fa662c4b19951351f4849213242446893528655464a3e13a0aa2c49b09a27c20888b021f49094529a2225b89d89dafa3b8589372225784e85ba224285a51124255c7113b4d426a4e93713655c348c512c27c19cd15944d45789c98755c4f48326e57c42922048a72c28d147c106448a69228488884eaae4849d8c71162764d94b13e29a9b84fabe47cc972c6b)))))
(br 77
(br 136
(k 7 19 0x50850999154105552ba282b481b4b11a225539020a32574508812cc27228459ada5547915d4d426ade85bada65462862aaa3e867961332154ae86d2b64d44e93d179624468810522849103fa72464b50a126a5e46494113a4f4478b310233c6294a2da2d6b98c923256cb093727654c9e94b13933c69)
(k 8 28 0x13a4e4b71392d42dc9505096a4c84c9220fe528284999193125b9121422dc458912665885ba122322dc5898a0ab98a428990f24d46384d4628410f25b8870c64e840a661424496f29616c5899204f8b710c4886b2de628b518341c99a760fa23452895162224b290d18e214a188f20e26431cc51394ec274870f62769986d085344b78910fe3482153b16e6784f8b116e1949a94302f1ec1acd107b2743685892a16e1392dc9d9351ac4d464945274c390706b0ee9b8178b64cc7d1062440cc4e91a15d2aa5147727a56c9092f24e1b41d468afa23466c271554ec428278912545f5431061324f99e0de0f6678a12cc4785b53907a4841399d141242ad85ba325a8378b7314af0138c50f65788909623c9a86896a2942bcb31621fcbf))
(k 8 23 0x3e8508508fa9c85a99e106264d10a11fc6645a8820d60d61e44297d11a379110aa2fc4189511623c5095e1322143c88d0fe22c2a9021326284c8af0790fa1042591f2966893b0aa15e27e49ca592b16a1f49c97d2825144444b3451916e16e5093a2720844651117e2d4909a907d6544642d27a5c4a08274d12ba57cca9a91115b49d8bf1cc4658904e9a2c0ad20a14e42d8311164843c87f2c25a44a8a69025284fd5f11e1554449a85d276204b288f2423e85b07d0f25295d31213a1f4951320765096217e1324585b2761fcb4850a721e42a86b0a12dc4856135c2044f85b27630a4c94b0994ac4789511631c1f4c50a52fd09))))))
(br 143
(br 132
(k 7 18 0x176529863246285d92a2724ec4a8af264264810bb274638b706b9325985d95212a5cc5ca5a2ca2722a49092d16e2042049d2ecb99a214a31c308b713a254598992d6344bf09910212a5d85f94a2dc264b334c4b4488d122226489)
(br 136
(k 7 25 0x274b3162664bc9370ea2453d17e0b7aaa52cab88f13a3b9530b1254ad9752c65d86189c9623180ee5d8b70c64fcb18b12769c8a60952cc4693b0b11dd85048aae52c508a50914ec57597077434b181f4b1614d307f12a368254a50c52857304885d90e20c9f8b71423b99209d30c3f8bb31c40830d3d1a6328274b326a324d10699762ca5286d10231c4789d1a22e4c496b2b628489)
(k 8 21 0x5493b26a1bcd10aaa6a15e3443a86d48c18a4898f5f45b8952ec1ac52c9d0521946b96d5ac65d5d09d28412a2ae4e8992d66888f16e5f89e9065cc0ee4c87f27a52c868b711a284d30b129452c19e5cad621c5286f40c1a25793d1120312ec9d0ae2dc478c72e65ac588990c6284c90b10bb0bb35c4897231c4a82ed3d4e42e49c8d206b555990579a6b98810a5194176aa95b2ae52ca697327e548b9afa26a166a687110221d8514d27a55cad9852d629a52d391025f5890b92d62cc5b84b0b12bcbf08d0af23cc917d1425d4d14841769e85330a2fcad89519e1d45789d0478ee27438881324c3)))
(br 103
(br 93
(k 8 22 0x529190ba2c49e8c6b1e2dc5d5232aa2fa48d65047a46839351214e41a24e8d31b42a41bc3b8b30d64343e848a125c8750751725a4548b126a688244b920c5b8689351521549d14a2462726892a1361f45f495464af0579a22a41bcb92c62748c8814cc5944e9371375144a8a0a1a50c3452f091a76554698a51725953d0b94cc85048cd16d4424589024349088f08490d0f623c2cb1e48c5b9772a42dc6b12327c344b50812544e49089f2e42744f8b12bc2e5350af1363a84098616252a5a13a0752c5190fa2945e49113d2e49096926e26e9a88cafa1728489e91926e4349392f2c69c80e9090ea2c55504dab624652c6997726e31d611095749a8952823164487d27213d225554ec27a3457909b554869092dd11)
(br 156
(k 8 27 0x2764f42e41d4830b930c9d8c716650484a2213ab085307946420c8906b07d13a2547714a4cc3f84647d1721545296613e2985b07722447962282294a903e93b27a5044184ea965997b11a2a4b988912a244639a213a5b85980aa889624f82495e4844a9450d31a49a85893a2344c84ca122aa352644aa962424a188f1320ea688254b1174448c52441dc49c9f2e44b50d099121352264689220b1244b925a1e85c98631c0f4579520489722a43e89d5944b03aa222a4689450d492d2c46f1729e84490d26a484a088d09a50c3e89918e274434c50ea41820d11294344234af2dc9b)
(k 8 28 0x12d03f92d2664f8a510a4fc578d32e42c93b332574b489a8b92c4a083c8ea29634a2209b27c9d93209d09b27627cb2972888b514a5c43489929a5146292213e244a09862a410a2ccb9091314a089d98e2e26184b4b955412d58c4890648c9d8a924ead84c9551d4554b716525a246a095b2bc294554b915e2744895d4450905856f0ba2bca19452cab597d22248d1905c955162464ada22254a28691552245fc991525a427d4109b1623142c857a0630ca188f0d22645a8a9244528b74f426c849790ee1ac1224d8b79724244a93e1a427ca509b1cc5a8c717d0f259859a061662c84b0b91222a4672b6122424c316e13e254244c520c12464c9d9712e4638950be0de549190d22dd3d058922214468b716620c8c8ea34521)))
(br 98
(br 153
(k 8 23 0x14d1553245b87b0da6e44a8bf26e52c0f2818b58b8b0629a3299d2bc40d432764fc9b94b4845349c8509726186189f4b45e4534c96b4a285484f485152136378b116e13631841a721d4c913263c48481112255411035942bc4f9a62722145d8bf25663cb2899282242549660c33245092735a654598852ca86843541172be8ba84a95e12a2e521042a82408b71451f42c4691451772e52d145172bea320af4e46991914b504b289c8af2c427cb917358c9b8b6a761924655b1414fc3255f057a7256c9f8c940c9086b9391924845c8b5ae25949f95b4f42e4b30b920511)
(br 100
(k 7 21 0x52c3c88312216c48d2d11128a222a08b91194843889092216c8b1110d65889913b0bb4b4a9040a5a86822cc32846249d8b7045b120fc9d97311e4d8c32bc1862252d13b0fc428a10a92bc26c5f12d55c9f8790a94bc9b854a4e27ec2945030621aa655caa89122ca6a720cb9226545086194a4592d09f214c4848952105214f44844486916e4444085792130c588da25a46503)
(br 173
(k 7 20 0x14a10a4b4918c3102a0896b022e45b93d12d2aa2fc8c8b74842a4d71193022dc6907b2821f44a97d12b2943c8572c635c348751862dcaf0b9136508505091191714f44b555242434b94444ac4588ca225889691927a26444a06282444938a114a30a908690f2264a693d16215226cb90a519c4848896f5ac4f50321a20491)
(br 80
(k 5 21 0x5495d04d93e27217ccb8d31ae48c5287548434c950911a49787916e31d3d0b29726188105926444941)
(br 76
(k 4 10 0x25a429091522445f8a50d240c2e4b1)
(br 64
(k 5 18 0x604bb1112e40b926d1915250c9f9455c43e8751062746b90d122294ae955)
(br 158
(k 8 29 0x2bc1e430c5289b13e194cb9652448b065162598528491844444f8e21623489f890a96554a295f0d2b8848957286514b294d2ba5546b8713522f82c4a54b4091444ca94d2e235c6185f10e20c4792d0721c4598594847510a2e24e84891112f5e4a689d64c27c6ba3231c1362ec34835ae648cb694b4446995d1862225988525a1c48c92a08189115eb58bb4845886924610a8c95209f484358c730235cb28751624449595525e1a43ca7603f94a9c91910a1e46389d1765b8bc8910fe4b4b696516e4454102fc5d92a2762c45916e2e4a5a224646388c95257489)
(k 7 23 0x5c88ca22554a692d112cc87910a1c49d8244aea824ec3c8692324b42e511424392222588410f24ed3929ac288893a15e5282c488a7223c618bf13a2949d857aaa1c4c894d25a665033822122c44892b6b41b45749b2cc444162294b912250d392aa5341b47912d1c4245412bab88c70369722942bd410f25350d0574bb246848b10bb294a9))))))))
(br 93
(br 158
(br 136
(k 7 21 0x21c2e9726241625c93e13e8c8612720920b3294b89195e43586123423c6908f1d411e648c327427c529120b94ec1687508923d5504fa665d441858aaa12c4ccc326c64c459ae0ae46495037a465049b864c4913a2259708f15e6486ba765542ba45b6215e4d45c8c32ea1644f83327634d2f2442aa4d89f14a6384a8bc93631c3b8d726a20cb703590e1cc4d89f1726243493916e254d1)
(k 8 26 0x152208950d2224ab93912f2725c4a09431665884b0c91dc55c91119214a98ab84da5a5149c98f09654c599a203aa324b4d109654c2e88d122224550599a2465230b719f0af1ac96869344489535942dcaa94b26e23c598d30aa244918d74ec4646482bc6b2725946b96e5c4389415a42464893b3262a4b91391393256102143f67ca50b9059504c30915742a53504789694a4587516e14a588618c210e4d43d92a2d4294b304a9624f8c48820952bcd10a55d4254d30a0b2e488ba98e2464d43395d1222945b8969750564cd3b0916f456c48d3b28654c6483794a35c4ecb72be36a969572bc4b4c72a521))
(br 173
(br 136
(k 7 20 0x5e45b4959572ee624be8912d25744b5550554d54b15e1d42aa448c92e2614c48912ba2cc5c891a423442bd191369d8a596d1924d5330bf4bc4ad5308f0871acaa8b72564d49090d06b16e20c5f93b26cae84ead2242c484e9861364344a95e3125a82a8414645282b96635d41)
(br 174
(k 5 14 0x589232f25145041caca52c514890b95f42c4b70b12824cca2b021062bd0d1ab55c9a8b5)
(br 132
(k 7 20 0x27415291a76102429710812e4345a107b17422c9d8b90e6438b29223424d84b4a90c3274bc9a112264848d3b5f419c21c892940b2968618d13245c8a51541a12044d8c90ba548a50ea2746f1230b9296224d095518754c54d4d09d1552d2fa25a37891a8625a93b022c6282166b38c30b326c504a54b49089125e1244b4752fa4edcb13b28ac484a83aa462445ed2124e36a97943186294af)
(k 8 32 0x12094579530c25c42093a648b50812a45988f12a35c2ca342408552da2d52d32212c57858a465f4979331614ec27696ae2246a59810711122049195228aa189183b95ea084d8409924281882cd2d1cc504af2f21021acc906b1f4548b50b348c48d3b09b50cd146432444a1a2943249102a9164b4648af2fa5c8a094524e54ca596516a2245c8a9122c49550771223453509995e29a9d93528252c408b89351922ae5c8414b418d48d3b282c48ba94a2864b57948413a13a919552d26493514a174868910b90ea908b52ca254c3))))
(k 8 24 0x59c248552ba50c4688509b2dc2c8d716323c9d8670ae1ec2ae8880b288b5e8c9072821622249693625a4085c9862da34d3b07e0b126c5b12d11a9088527c192589452ca63c9d9750c22741bc418bf31e4eca5a6a282448408b62143492212f296534c910a0eab8a1a0594645c96a10d27cb393b1ae4843e8b917e20c5794a1372bc8c9631a64b4468852540829c8a51722145797d0b94ec4444b2cc2da8894b29a07ca284b19b2965349aa4e04e8aac085912a5348d0c21f419d21122242444b9057a229c84d8d2141444969126888c87b2865fc5286111a3444892710a2e450496ac6081465990af4e4a9)))
(br 132
(k 1 0 0x0)
(br 104
(k 8 28 0x13d09911a0b11ad392c25e4ca96915259869172162266578bf0465112743593b1720961cc9a8b94f4b306b0863783e96ecf89eab60552c563088850a7a58c2224e93e2dcb372c1dc1a4a10b11f4ad96321ab98578831351f45c8ae2669085888d1841364f87d1525cc3485997215c3788718e2fc5b84b10656c7f1220b12bcc909f05aa669c89908ca7a4e4469666544384e8fa0734f44d90613a2145b8c7324142444b11fc34857922136908ea13b4444d8b910e3245785d0de162b996f18e56cb189140c504888750b14f4b49211334e4648912061488c9112062e48104da564e44ab121111021bc158c92b61b4b117e20c89)
(br 88
(k 8 25 0x4d8a5972264b311e2bc1122bc5b8992862544fa726982069c9722757b07b16c2e53b2821121dc4aa5613e0fe12b2744d89527e8885b2cc1ec4a95e0c23484f9022244789909e93e52cb889911e4ec0b31bc7f0ae1745b89927623ca12562bcb914b40d330b31431332cc254594e4479632fc0b30aa0b49588734c264bf13e9c82289f0d641c3484d16e2bc2bc9b232264b922c2e48cab61392e4b895d2c24844c9410b90b92bd3310256c3a89d554548818a29030c42c881027c8b17926c239431549192b2aa9e8870fa13622c26d5b0ee5f844a822645492213308f4641c93e124b4869075224554448ee56c4c859152204b50a90ee2942a8a10fa2244586d07311607a3e9190ee1c4448a508910caf89d0da4f8812b621c554bc96e15cc9)
(k 7 24 0x254c3047a224f8bf16a2dc4e4a10c91dc26cc70631ec26c5089122c0ee22c4f9194445b9a62da598488e21924d45093308a276284458c740c4a8b30e2a0889181614284528af1126144a97916a2cd5b061a2234c6d04cd3924565119204166618bf1920e29e93209b3245b95219250569)))))))))
(br 97
(br 128
(br 100
(k 8 22 0xd74ec274a50fe1b4284c70d7204234bb052936ab85090628a4bcaf2222423b89da0e13a2949dac60692945d9572b620c888529432854b13b15e4351f08d07725c4d8811561066386d06b22c2dc8489f27426c26c9f29631c3697515631427c9d1024385053b4f426c50a4e95826d3b0c54ac5091f21a21ca5932099204838d711e52c5086ba42998458af0972944e87f2fc18a529331021f4b09552322642385d0d641c438ab15e47c2ac4da5e27d03)
(br 80
(br 107
(k 6 17 0xb52664ec2c89f20e1742ac61166204888b714a13a48843879136174888a522c4ec9a92925e3b84888b28614cc5)
(br 177
(k 7 19 0x2ac9d83ba960ee3d88b17349c1ec4592765c439292660552ccbe91108b294558c71695d41dd4907b0832d4b706b0ee57835877116244308552be26421949296438528af1394bcba8993145349c8811d44e4a097130699a5623c16aa587528e4cc23c9d26c2d507)
(k 8 25 0xaba72204ce84c8af18a9d99913d5252b0f22764d90313916aa585253b2ea1c14ad690ee664cb9732b640d2f09e92f2cea29434cc26d811874842ad7705523c0b51254905a6f44b8390f215c5786113905d155451391d45b49913b294b30244a28c509d25457a5621c9da9218726d2f1495fc1e5671652824d53d06b6642bc5a8a51161844ad992642fa434d39492a626d2b4e4704ba8a60958d622c408a532e51c998c5524578a4a422a8398b2a564f4438ab14a2bd4305293647a4e27269c2a6bea920c22bc4ac6b0ea3b857b12296c089daee276aa84ad3922a64cb7933296b9a3e2b6bc84a89aa7a5e49097341c0b75153d25e4cca59a720e47c5287922248529)))
(br 76
(k 8 25 0x6d13503f2cc9d18e16c1cc7707227c1ac670c7254458294772665548c8a4a063c847d331032c65948fa962543c9532324a4d711f0eeb68998a48ee9388f88b50c2fcd309508b1dc879414241dc5f9bd20e34ca188f30215c4589514a42467899a06578a290324e4ad3d057a7215c5a96508b52cc889106113cc0945079274534410b243cb88525071664ac488b5136274254d74d48a8359491a650c3a9912aa1853d0955048ca7610d1b443449d3909a2fc8b1390952fcaf11f2066385286b11c22c9d05b15e4f8b551c25440d2f24e4ec2949b21a34c4589f09f1ac2689d20417e6f49e9a90b56042d8418ce1e46994311626c27d4b0ae1fd3531a20487)
(br 148
(k 1 0 0x0)
(br 64
(k 8 24 0x9da121ccbb10908492e4349a8c72544583ca921043f94a14a598baa662426981dc9f149294b50b5052a923ca2214a27c6b94512a26a34a061364aca191f242cc84a8a4976c484ac4aa921a6a688d116514254bb09547c5b45503e96a8884d8d28c8528791a662835c978ee2ce8885d0b521c4d89d86991f5243c92a0bb5244b8c51a4c885ab320d727d0305aa92c492208c9115a46926a2962ce34a922328188193e47c5a9993124248388310e4e8a49992425a42746921221c4d)
(k 8 22 0x163052a562969d92f24259c27d4320e2fc2d42949f1562ecd71552fa27c4b06909f2943c8bf15e4584a85b50712e4449f2c6a3849d1110335c9d94122a1b565034a4e35c2c87717e8680e634a6aa289588f20e26c5f86b0ce2ea921561dc5cc9d2064841dcb507727c4ec6994320649caf1034f42541dcaf0ea2ac4e86b0954344593d0ba27d2b1352224ec9384ba5e4848193604e25c4d89595e2ac3690f1165fa7229628690841a5e43c198410d621c254970a52fc12a3495607725541077286258908da2564f890b1215e698a18b626c2545d0a527509))))))
(br 100
(br 98
(k 8 28 0x13b09f25a13c9c8978b29e8412921434f43e8ba13d10e4e96108213c5c92f0ba122106459361c422ca109b29422c9707707720c2689d0625784e85d90a2bc4c85792225ca393e9582949d9555c48a92932250c4289595e2745b85d0b23c8ab9472962b6938912de1e45092d20458cd39830564f425812c5b8eea58bb30215e1424395527ac894347c28244427440ab64548fa5650c2f8489ae23c6d11f1722824444089f2444b89914a8689794b0d7136444b7272294368b1a1a47c578794cc4244f48a8794ecb193341c22c55c888af1ac3f91f0f291897a0628204b22c4887515e2943f9330ee9e9092462128388323e40d211850d648c4e89e90d28e47c4287529625c3f89d2442224e96e1344c90314316c1b53308b26cbf)
(k 8 27 0x1410b71352fc0629e98e1561f4a194b5245251911111410e958c60fa2c84d42b8910ce23c8b48c3c85593e2941ac5b95b17e52d2f0bf1b45793a25a3f84bca111e8f83f92b12e5144f8b90e2424889612ce554a49192962947702c655a724651f40c4ac478b9136174948a12b62fc1d51f4cc4bc4f88722a4085f85c51f2223f89b1424ad0d0368c727447d671028384eca1a2a674c29672c2554a59492064cc408b920e1f44f8a523242521129276524889331634bc3390925a0ee86820d2b2964cc4cd490e62228699b2be50c91ab61362ce56ca18830c246a3214a27cab08713d1dcaf04f8278c251c489152664f4a0a562bc9d04ea861dc50c9122213c8f055a1a1dc9e8b71022e4174a547c4acb19152ea2949a92d26648d070af2323364d907484bb))
(br 92
(k 8 28 0x27222458698d62041dc2353d27c56d2109f48c1f442a8609e174a508509e94a4ac4b8852844257d2320e45b8630ba24213b4f4a51dc26c6d12228625c4f92d20e2445296f14240859c21ca108726c6b8a516d4f52b2428884f8991194f4839210fe9198a16d4e44e51920e8183f9291114ac3889713d484b3090a7649cb68d325627648c699494443c96328a4a440a2a13d2aa888a51024fc9691913b10235e4f9762229484fa8634c3f9032429789d92d1ae664698a2a564a4938bb13958c83a6627234c9194329a0e29491920e35c4b90905f5114ac479232865245a89f12b41c444a52ec8aa1a08321418a8492e23c4888d16a10e4c84b87f294214bb06d2ac204818d68f81e53d24e0ee8492f136464338464b327c878831190a54f54506b58c4cca1a1a0f28399e23e2945594313622cbf)
(br 103
(k 5 15 0x4bc4a8ee1024251928214c4d92920e49c2453d0b5174b089e9094844bd0d)
(br 140
(k 4 7 0x1022ac5f92f15e0f22548496612a43523)
(br 131
(k 5 23 0x51c8f89f3149d9790bb21c9f8bf21a17eb28309021e49991516a4b49e96913a4a44c935)
(br 148
(k 5 15 0x16d14b314c09772849190d17e1fc9394528624647d091760a54853d)
(k 8 38 0x3081716152b246664254a694117e5546b9432fa9c86b266212a39890da21c9111626c8189f0a494a50d3d2f22ccc516e2041dc7f16a15e4e814920c9c8731ae21c4b89b1562ed2b0d640c4ad230ba20442461244c09790fe4cc9e8d24b49a88fa2a2aa14b524c52ba4b49a939165176978a48b194227662909246194b9a3e2562f8b196612a4780af5252b2549699927623c979614cc3149b0914842120d64591f16a5749aa565f8ab9632928a84d95d3222cca0a7a1332457904f52b17e5e49991f2448193f0bb4242ec6b16a4b4d71392923f8ae8951c42749e8b191537a4f52b14a654bc90917e3ca221414ac3e88511a1643c8b316a1fc4e88117e2dc9992d22a5e44e53d1d428648c4094d3145251f0e24fc26d2b0d35e49a85d94b4cc969890b1a660ee848754e48aa1a222b482fc3c922274209410ea1acc088113651c438af13e2ac99))))))))
(br 129
(br 107
(k 8 31 0x6b0ea1c49d87b4444098a2a5370a14b45dd430a5224b19452821474842944f936224a59920ee5a88aa0e31c3988326a2cc20c9d12147c47c9093d4642328f8a118a4c82fcc529626454825a5cca395526cad94b3152123e2c24ecb694128e57c5a94b4642a45993a998464b48a526c4594515e23e0c63584d94a1362641996b12212cb50e615cbf0b51222052112116a9d8a28bf59c2d44d4af3325d49f8592725ac3989518e22d3d06d1922724f91f0f620447cc7276b68508a589eada4ec790d66542856330214a5f835a8a0d6584952cd0111504598a889190c221c40935192166a588f97e04f93d2aa56c5298a458b3484b9)
(br 157
(br 131
(k 6 23 0x16b20263c9184097151c50891292554a09350a59362bc489152b66485c90e192528808af2b615c4392d13a33c4487331e5043b97d2d648c528591022e4b50c90ea688c7)
(k 8 28 0x1010808f626651d190c64d88094a08e8789e922166bf8c913e21c1569096127a58c6985299e5d44e90f18a554a08b90c932a33c5c87d28a8c864a5ea189c9121392cc8088719248c4f8a51dc1112c43a88908b27a5bc54953286574be93527c8f2823445a8d31921a930a5bc9e9451a258ca4a2a18a8887b26a5848c827cc92da5149e890972224548a1a32254a689929202f0d64f98a19268a8e27aaa9360c54656504d88d1322d5472aa3255b09f04449093526c6b05e594af28e1b440826caf1423d85891615e4442c86d1022447512a0b12bcd10c22241dcd30b12226284dab61a22ba02232454c705495e324325150c960c2a4c718a56c6985713e22c9d0750d1274628b12461624c8908ae2a45c84fa1e5982d5012422e4dc9652b627ab489121e18a6494129537))
(br 92
(k 7 30 0x32255457b52284978a52ce5f40a589255a465f45299e23e6297f16550c5956b4e447d331361422ca588a4b026f469caf17d324e0a6e27a51c8b1635a4ca95b20e1852c44e48fb121c43448117e4cc6297d3028c86149b97d29250c5096b4e4ad8872d24bc838814545553f02a48146447cd14b456d3514b27a57c879072aa5a44d93f25a22c9a9335c41629b94919e2a49693f122554a188722a4d452d392e24f561)
(k 8 28 0xa3862a0226a1321624049c99228e8ca6e2b6a185fa0e286689330772742fc730a54f44695315b48c3245f85710e1cc4b2bc4656b10106b1920e42e92314a254b7947119314af2fe41c8306495b2325fa3e08b404cf03246b12a20c4788097e12c528a113a2444f54909d54c4684bcd1232174838b133caf0870af2fc67a8252cab0af15b3449791f07255c2bc9129620c449521233449691f13e16b2c51929220c174cf11252c4a8871ec2acc711920e26c9688312227c9a88ca6e504438bf1424bc4088911652cd30d114226c8791f13517e1f49799b31627c9f85512e26c68a020d6548810cf22c5594b0ba2c4b3))))
(br 105
(br 132
(k 8 19 0xc512a2043684a92210e3b8444bb25e5c85c8f21161dc4f92e176358358952ac12a8f965246444948772bc4a42551f0ea2bc4f8772dc2ec1749d84096e51c3c9913064e4951564a50109109f3149905d9363148383b96e2bc8085c932678b59012c25bc3f8bb2822548f825459c734048116e48c1ad1105c92b15e3c94a598308870b918a3b86d09922c5985796b1761ecb1a0212e2e4b72fc12a8f95728633c4f8a50912766297904f98a5348c8b71022fc4191f51c4dd410bb4bc4ed2d2464a521)
(br 72
(k 7 23 0x26cb90ae2d45d8a493e2bc4384f8b10794844a85790e5047710150d3b132664359791062fc0a3a424ac879414053b10e20c9b8bf25e52c9193d0628cf26e60c4694925e1231dd3d10e225451424849985d28e50cb911f4453921a2ca838a5)
(br 64
(k 7 26 0x9081625d85899e292628b92ca4cd3b1891d49b21a1668f89590114a2f80f439967172434b19432661d43f93616228a5c97613e3e84394321a1fc9787d13e4cc970bb10a4a88913a2dc4ad1f16a8c85d8d60954649910641c2641364653b2c541)
(br 82
(k 5 19 0x272524348b92ca4cca2845a5243c2c863067a224e48f89d0fe214949662bc419071322fc4a90d)
(k 8 25 0xee808bf0ba51c4587f18a48ca58b72c210126650c9195e1fc254b31160c52e539284978bb0bb27c1014ac458312d22ac3f8c527a4c9430ba2dc9194b2c28c80aa958b792e3b9432a62e43f82aa2844aa561ec9f94b1dc871660d24589b83b95e4d8948b94b42850f09b2524f962162448a584a826d192963b8a29812ccae8888b325c9e94704da32a19372c41dc4d820a7a4649193228e3888cac216e4e54111f11f4652110111103695e5742c9351f4c08952c433cb727a232a28bb09b16a454888d2265690599324d42965093a4445d9215241e4388a10ae14c1e8b70b20f25989b10a50c9b93d11a43c5d9472e416627c3b9750f618c2b923132588b71562744a92b142458624a1132254554509431695d4a48990b9176628950da4d88cb0615e2ec5707717c9f90e11128a1f44596219e348272825742688d1561ec4293313a524258b90ee264508b52253b)))))
(br 93
(br 157
(br 107
(k 6 16 0x1dc484b9232404b18b325e0ba2a8598d628625423d2110e2028785b2a64082e53d25e8882e89a8a51534841885b08e43c1f8551023185710e2749113d22216e8c90121e154598b92c64b533)
(br 42
(k 7 20 0x7727a10ea49112324241dc9c89b4bc9b89ea9627a2bd1f06623e2ac7314323c4bc52c8705589f14a319534dd6313727a4b459c7341c4bc1ad074cc13a424d12cc52c4bd532864cc5986112f59c2864f99225e4f4d113d22c50d0913d5844097208c95b26cc926620443ca51662725c4b911e13950d471332dc50c9ba6a266888c49112824e459aa65884f4af0c22449c89ca864cc6297524e272a08a51662eaa5852a0e42523)
(br 198
(br 53
(k 8 26 0x598a18b5112244225012c6524a0861cb915e245110b18c664a6e51c9c9b30688b91524842788d1120864789d18ea186725a55818cab49c18c18caf12150c9cb060fa5b8688911cc2e44d88e1522048384716649c4da6613e1f43b8670461cc2192d16c4cd0f08f137244ce9432661044f51f07d41c598892969185d55b14d50cae949272504808a1a5e2dc5256312331448ccf2aa2ea30690a8e14148d0714359487a1229236a22a6494109628eb1857afa2742388b08b43c40a8630e4d82391f18cb792d2960cc87)
(k 8 23 0x68b0e4db122aca592312b2949b89ca3e2cea182c5892cc2448f0fa0c5292c49392e42b61fa1215b2924883f28652c624b314a4b45ca42031a5641c4db1243887a6621e978a189e9232865253711261cd492b0af26e50d2f0ce58ca584dd43256404a583327223d672662a64f49991125650cc38c72468f84a9662a60b64dcb195e48c2b82b9664ccb120eae8a592d2ca56c404a59912e247d2f22a23e1f4a58b620287880a4223c47d4326624227c5a96628647d231191722949090126650cb120456c424a498723e3068c99f1214f487884a46a18a4a0e292b192d22212a9992b29659d47))
(br 68
(k 7 23 0x4f84727a26e6286b04731c9b0f62ac4550719e09526c6715321c1ad9311e56c3985b88f20e8f81cc9511f4bc0ba3596321c6788f16227a45a861094dc9584245354c5885b25a22c58c8713741c5950f19e13a8a95b11e1cc9e8ee2eaa385544aa1256ca18c931212a8c9391a21b42e43596249d2310714b26d33)
(br 71
(k 1 0 0x0)
(br 211
(k 8 22 0x4dc19cb384fa6e12a3d9660525015945a5154dcb78ab58c1dd230b3042ad8ba8e616214b16e1cc3255318c9b2464e82e435ac6275070339669989e9231074cc90a5a25608e56cb18c38b65992d2461cd270c51532743488b0fa464c990724618a41c969272562a49c87b24656c4f8ab58cba9216242944ea3e2c648c15c8b2444844bc7312a12a59a1208092a4bcc28d101656c9e9214dc1ac8f8b094124222c4a8c62328390913d2ccd193948c5758b2a627a48c20e55a3e0fc46a660b1404ad91527a4d8978e620e2d95e0af47c959552d2424a49212ce11d47)
(k 7 21 0x9b88c9622424f45889d50c4dc9e94954c2152d0cf16654caf09b0cc2c4ae8b7292192b3ac62c68f9330e60b34849e8c923e4249ca4616350ca08772923148f8b921259d071492224640f833172424810488d61f42a48d1a20d640858a5a41c9e8b630e26c16c4e88b0ae2bc1187350c8390e2464f4628b32662550f09589cb6aa19332c61721d49c88713a4f4638a52128f9531165584849aa865248a93923e5949e90f18a23e9192b2c659d47)))))))
(br 145
(k 8 25 0xd10ab2e42e4a0a7a24eb1868a962045057504909a95e938a90fe27c44845a822045996227a4a858d2915e204b09272945149590d2440b70968f97d21e22cbb92730623d4513d2cc4f53708b1a2314a58b3252254938a521e4f48c8c932e6ac4e97f0ea5f867caf172a1a722fe434839412962044a92b272968be8a1a7a244528b732e9088ca2209113a13a2149495656c22c9515b18e528b32fcb790f01225788b5553731e0eca08832a62cc51d1929a5fc2154316e64d2114514551ca093728654cb78454ac1168392b2729688394352c65c2acbf2fe5344798123251ccf8515913024a4408d147c52d830bf23e839750c0a3e2ccaa90d20e2a52d0bf4dc27cb958c28a57c9097e4e4a994d2864b4ba89ca22154408cf1cc56c5954349d09)
(br 153
(k 8 25 0x1490910914442ea5f85b2ba4345b95b15216ecd89f2c633c3793622259a4e17e2c4b919728a24231e808b2a56524d28a286f4656711e2be0aa8c8ea19f24e5f86607549d9b21a15f59ca492116634447880aba2e49aa86256464adb26286a382ea0e27a434a19072e228aa09210b34055509f12a51c528831662a46885f97224e2545491e172909075f4514b70b13029b95e2c625ebe94b2328f8ba89113e154428a52c613a4a84f2422c48114913d242464398b3136404a385ca222025295e1d45d481036a024484049490f0fc4894b08147ca38bf2742bc889410d251c4294b27a2d45289d16e09e408aa6b8504a5a8e2241acb91474a4bb894b6a5244bc811292948890f0ea4852d)
(br 132
(k 8 39 0x32651c8932269c86a5a574a194920c1985310a43cbd9ab2de16721caf33e62c6b92713ec186325e4e4c78b5809e6245b9524188124e35d8359422251c3492d31618c4f96f33e49c6bb06a58a48b892f2ce43d431928088884f95e9485249c94312f5958325263c888e61dc4a4aaa3e1472aada8c53221cc3191f1451dcd593737250c489611ae1028095d1455949c9290adae29784d857b3e51c4595b5245746dc871472548fa22a985c4c496b2be344aaa5a1cca284e8a0a96b29530d125447d291412b663cb39194bc5056115d2aa888aa8c2aca9c937041a9631e8f9531915ac4a97133ea4863c5296b2145948b1025a4b3a860d1594204be91947c4e4c51292925045b92f274514c94056304da5e1cc968af13e3143a87b12a2fcb3)
(br 147
(k 7 21 0x5f94912a55c4da022caa5855a221ec3b9550b3a7244440549282534aaaa635c202a189531459c5155356c0e6a99390b6214a08c513e59c5494b1621988a96314114b524a1aea1a25793914b324548b91012c459ca197e35c630ab95e9e85c8951414f49c852a022ae404b11392fc2c5152cc56c5995328a294c49352224e4a093d4b4524c192d2960cc888c1a3235d47)
(k 8 34 0x1222ca2a56312a2042fc2fa464a09bd16e5ecaf03f63c4e99d12a15e5245ad8f0fa52833aca18a254a0b122924094720c588a49010a49a22c48c94167c2445794131452c81149674525530af624aa84718c1985885d19141c40889296254530488bf27a2c6a485946f60ca093712a578d61412bcd70c52022941dd3d28251d755144046244f98b112234409a251ca08d71342861c4808949065042691926e1d4af0ce2d83148a94725218aa085fa022546ba8a4282029c97527a2a45c95317d52494a8a20235cb594712a8c89caaa8f82c5452a6294464649392e52d0125491550c9524388951a251caf28210a528a0a5a18a50d190af1062dca9a0212923250c830a54055712d0cc6ba8a4d8548949392820ba5783894aa28810b14645f8950af404b30588b91a22242e48512a15e52852a3e14aa48254ab1ac2bc5893a15e2c4ab91f5d45a4a4a5a1844890f1192046ba8a398a98294b958d11))))))
(br 89
(br 145
(k 7 23 0xa10b122c22d5710a2b69693f2e45781729e89f4a4579572c65542bd730fa1d52714b3444088fa760c52729d93723e8885889f27a50c9b95b0ea63495a3222249c8ca821624a8aa93929620cad87d26e9084caea09d344bf0791723442f8750e62645794109d1ac555210c52fd09)
(br 153
(k 8 26 0x1114e49d2925fc87a765d4909992522a49691f0b533c9585a82e8a2a6a689110de4ac5c95e1fc2763593920213a8898a28a3144e9292942729e85249b10a1026299915b2dc2424d87f28a6884d8ba8092902bc5b0de80a320821bca9088a9623280a562222bc9493b1425c84e8a52ae68c8688f2fe4441ed5b256af84e885252264528b92ac6650f49c2ac28a2f9362bc4f90f2be20d630a113b0fa27439a022bc9504e93d28416e3f88d2762ac2e85a902a49390ca4ac359191192a4294991726b82722d501264308710f2314275272c24a496835a3225c2e855a222dc3f9212fc0a528539232554a185b2ea5e49b89923e2e42724ea762765493f13b4b4b1)
(k 8 28 0x24e05a4ec57861404274b114b15e2c411126c4ecb714c1c85916a5c44c8ab25e3588094156c4aada202ca8589521324bc4082fd6d1622552732e8c88a82e8a496e4d501152b789d83c9a22fc570b113234426c5f8951624e86109b2a496a8a2022bc5486f057458a0250c9b49c8885727a62852d491325bc27680a720dea292d09d214578550b518e5095d1525285f84c95e5549693d1622a4689952968f84ca5205f86b2ca52c2bd0d4041889713e1f4404c70e64c854d0111a1cc3c89f25418a4c8bf1c42fc611011d42fd912c2202408254baa024a46296e0af4bc4687516e689114244445844b4b12221625290d13e2a4c504fa1294858a3e12e578939292840972c5392522bc5a88510249ca492f454689720a94a48887d2122944a8b9129264d7)))
(br 145
(k 8 22 0x1165093b1222141229ea4e4642e4d113a5d4a08c88c8a5247cd68850ea2344192713a0b913e588a29a228a4e8a2a3e28a8a9354f4868418b12a40d15159127627c8688358c51c489155d4af0b11a2464ba93f1165dc4793b11f2fc8389d282a585094a02bc9ca869393f0e69e95707f4649489d99e2949688320e90828a5799e5749388311228e5f8b718e4a8a597527a4a44dcb91164845f87f106435110b91212a42fc8b2ea27c638c90ea1524e8af09125509)
(br 128
(k 7 22 0x23258864a8a264af2122345088505792a5b8a2a0e1291a4c71432e69e94b04e93619cb18af2ce0b11ac7349c184a51220632bcad94710a434a58a518e13aa996a0e65f89d91615e214508508d61166493d28631c888b520c49c5b4a494b11a25c349a215e4f893b1e47d33)
(k 8 26 0x579a231c458991529d94912f2e4a58bf14a1121128f8a92e26b868ac2292a385c90646434488a125042224bc5f9412241126b9422bc8fa52111424950a506b2bca092912a4245a8b70d121222ca09292fc1cc5f90912a6b8a18d14644ec9e8bf44415e26c36947252648d71162944f4978d10e25484390931c4a8a64e88f8a08911114552f06b27427d3d09d2a4344bf11617e4a88f8bf10664c4594b2522b8c61922fc5091114a1529e89516a58c688b197299851c9697e18e359150c918e8885b92a2a48c84388d52c5c90949c12a9e88b13b17327a2ba9995e2768888b25a9c8a9a8e24e3449c888a66a08938a3a82276a2957116a185153312759d1914541c274338911528f82bc9f4a4b1)))))))))
(br 129
(br 136
(br 137
(k 8 38 0x688ab89ba6621c5f861a5a27a95868aee4e96913d464408999123245c89589f17f34c5985712626e998d12b65dc5f89e9534e46496225e4ed670c335c4ec5098e08caae484338c929e5c4be97727e2beac93e60c565672d256c122ac96d2962ea5648ca7a9d890844a5aaa8192c1a5a2aa6b93d2d6b284b49d9aea989584da6e9789f94f27a2caab9374e46398a05890e48457d712fe16d8713b4fcb29770b95544f85c8b12c6b78aa8911ac61cb89612b257cb7a321a24eca09732f22769e93f29e978b8a6631ccf095a82204ce98d30a57430e28c598770f69ca7666c419732ca5dcba86f29627c3f8931ae5bcb09952e25649e89da6604ecd727cb3a662fd5f18e2ea2b29da6e2ba9a9630aea769f95509b16b1dc9b8b1b3662c9d8a327e59c9584d89589b2d45f90e18361cba87f2e25bc5f9862566484fa66978b3860caca729d99718e56c3d94b26a574cf0c754d01)
(br 107
(br 128
(k 4 13 0xaf24440a66224468871661465086497e2944a953)
(br 67
(k 3 5 0x1390fe4d4498bf)
(br 140
(k 5 19 0x4ecb89722248694656422c490da164308690de1d4498af17e204c5)
(k 8 30 0x4dd3b1723da2a15e07e9e89b2e22d4ac93312a4f8c721a4d43f95314a2cc968bf07502b8931924fc5094611628434959272244af15b126208578d612b454969391123689b18e2041ec952669d890a1a2421124f4c89712720f43e84915e484478730fe22cb909e276ac8711022144a851828d210e69e99f2b25acb193f26654c4d90d09e488289421d49f1590ea3784597e6288782945c82b1022549c895a9224c4d86b06616cc54ec3c8bf2b22769987f21a4d4c3027e95946604a09632ee54cac92d26a2049098657c9b8649261e41229593525a2349097710a59c8788113660c6b12d2564486192a1923a84f4484c92ea1a43895e2423129b88112e10cb911524c1ad6727e43c4ac3309730cac89ea5a4d443d330c91d427861852a562e85bcb190f27e53cb49672724844da5624cc19331863c89592a9d8c712b0ea4f49b95f1121bcbf07f2d463))))
(br 99
(k 6 24 0x32a3252b26c8095521a2548c89311e1429b89d966142529810fe08094261895204274d111522430ccf2b220c5f8c5)
(br 157
(br 113
(k 7 32 0xc289ea6e4f92d0f61b44284d0a321c4b897aee59c69d4713d242c889b8972de19cbb95328e11cae9672b252d7b05189f4ac7309694652c890a356c4dc5fd3d166a784bdb108a575490594d4998ab8b32568c97224c27c5999e0f24a8610911d41d4d104899e4e939)
(br 149
(k 8 27 0xa1051d5111cb695d0da1161424d9724e41dc87137344b10c225427ca489b224454d3858a8e2044489511627c9d04d9422e4971a61472bcb502e5514dc4a9661622e44b9191124e44a92f12256d5705844893f30a34c2fa8eca9b93525b4c8971232274a0857d5b4e567051aa22cca52aa0599673064b4a78a10ce9b95e0a356c878ee13ea38732ae15e4b8484918d62443986914a53cb382e8ee2548b1514bc69855c9b93e28c9b31421c51cc512f1dc4d9860974bc4bc9b14a30c2bc872b632aa39912ae2b6b386486b2c42724892a2ce51cababa1224e53540426c4585905587b13e21c9a972588a493a1d40ab524b5404284a50b913e698ab96655408910a06c4a89b4dc2389706a2746b0e255c5287309f1dc6985c966112b38750d26283b86b22a2344a8870e21843c90130d3d)
(br 155
(k 8 29 0xaa67c4088f09622c1f4b3ab6519552fe58cc1851a8e19c1dc971a21d41151eca3356254688572ce564c193d2fe58ca395e2d42aa3d9a62aa23c9d06296721eb798318c1ec5f10f08d27cb316f4bc172488b32ac18a3b8b316a43ca48812aa3445094722a2449312f14a4650108a91925a52c3693e34cb395928e274a48951492ee2c6ba86913a5649696d314464648ea13e5283d9a20b1454b509f17758d2f049a2a2545a92f71451c489351722d44e9462a259896890aa22ccab062a8e19cbfa7a12f02d55058d2f049a5ebbb564d5011670b94849e8d30d12d41ad0109e93e4bc80863314325351192cc5449eaaa1f85c9012349b)
(k 7 22 0x13d2461ecb90ea274344c92024bca30a309e9724d88709b2744f986186bf8931bf1726988084b90126cb509c962404cf09b09e93628d3326a5541a2a7a5a172908c3b161863b97f2464bc6995e17226c5792f2ee59c648770619364b8be09b484919692723243e92f2945583e95512f1868088789e93e5c84094a13ebf96617226c6195713e2444394711e43c6b))))
(k 8 30 0xea51d232ba5ac6488313724c318adaee25cb38909412aa564a493926a4646892d3465dcc99633165ecc193d12656c8708754c1224997e38c51c4f936106256518e316669cac93312697853d2f12b38c5990d26e4cc628b788b2662c452ce311e14f51c9b08762ccd895ad618c598a3aee2562563da6e10ea993e2b64ac57c6329620ca3933062abe52c3f8a2116588bf2ae919720969232948c8af1c65c847a8e1668788708f2442cc5b2024bc48c6b33c0bb8a2b88772465644a95758c136275631724393312612f08f19cb933c51c3183f25613a4b84d90e25e3b89304fa66678628cf2cc22d2353c1369995b2ae0ec3c91509e1649e95911618a488b312a24cbf30c2ae4e89b826ca49532e49f23220ca088727e24c8a93313a2543a89ba7226e688a50d151c86901564ab)))))
(br 145
(br 99
(k 4 9 0x2a4a519e47c5f88311234447cc9)
(br 92
(k 8 25 0x2ae4dc46959514454af0518ab06306b27a559332f6c582acbf1fc22d9b28e142ad850a2a9b8cf1552f25b45dc6996b296c099114555c15e3d8831dc879511428f85449e8ee27c458a128e6183b858ac6544c395f4ad391772724f4619614b40d6678af0c257caa93330a5e4b0a6a27a9d847a0e43451c2a29d9392b617e559471664ad370ab41c314c327a20e67a420a3a424cc4494522a4d5372aa30c598cf10609f18623d2141c8785195532451c979354344dcb292d2fa4d4c4a561328fa9e1522b231668d3b27e4cc23cab0d64f95b1472ae958c909d94618a146ac9923b8839a60fe256589662fc51cab9062562c69b93347c1e4358b323e2fc558a330c27ca3a7a12b4ed3905899d4dcab9652b64cc4688123e6646788f10652c9e840a0e1a2a38519520da204c551519)
(k 8 40 0x22a1a2a893525a1a2a0895b222a29e8464a08ea478959065544acb325e5786488c8c926a4553b1464bc9e8b332e3989993b244162ac8671a62acc892b051856c4ed2b0fa2549a9463b88f15654d371525349e9792b234cbf95525e0a91926290d2aa276689790de604bba8e19c5a8629061628389b9661060ea83926579330fe28e67a4212641d1f12b2fc4f4a09151021f4a595d0649a246444aa225aaa90f068a7647c62a8e115344915b447c2fc67a324bc3b96b27627c23d071073145985d5194ac544912961474653d21e55434483a5a4d5450509471a25649791f0d12b25045fa8a09c47d7711923e4f50710726e6295e282282648b124467ac6256ab82b662c34445b3e1dca996b276a28cf35a4fc4dd2f2aa23eac8830d12cc22d3d2bc2c52b0e661c2fd572429c84c97723e41c2c838ab21074648121e19c3492f1191e45f89112b2321514ad571210ea8387f13928e4bca58ab2ae8f867324c3)))
(br 151
(br 137
(br 128
(k 8 21 0x5544d94321cb7b0e9d8c714d0baa9ec39574ac0c32bc4f8a34ad970bf0ee18687aee14113b5a49591f0fe15d9f0c69b861d3912b31c6885a93226c9a8618c721c2fa9ca6e1a42c4891922d2324af1ac4dc5553d0aa19ca29432a63249594d27e2d88a9351451220de61a824dc6283c966408a18618be31c5b47718a66c6149daaa276a791f19b65c5f8a0a6eac826cb50c74ac5891f18a2fc9987f09b2bcb193f0c71863384d90615e2b86399eb981b47713727c578bf32e61cb8824c9b29e2fc2d98e26e5bcc393323e65d7b2be15e2b84d8ce136418b59952d254c25aae2ae2664d98633c2724d90e23ec5af21734e4ba9691464dcaf94326658c9f95329e09d10e3583595e224b193f51428235b6a282aa8c1a9a29421c4e4c34ed67)
(k 7 22 0xc719e0b89632666895513eb595e34c5acc318a2cc166b59572c41bc878c32e24d4a695f1a6bb8d66ec3444996f18acd84e48a88aa8a314af94d27a5bc6b26647d7b034d6b1322846b0ab8d64f4879735eccd835b4e344b90b49414e4282b299e57c34464a9e50c969552665bc9ea760d10813249693529a4ec9b0fe28cc59552b23146996f23e9b89c86ad391ac26d8304da726388aace1152ae9c85e0d6318649865bd2b))
(br 97
(k 8 29 0x1214548696729a256a39452aa594a493525a02bd2b12cc52c65645c94718e21c2d8ab9470ea2d4518fe28a5243b0be052c992e47f142358909568f83b94f0c52fc9305fa3e4e8204b92cc4ec4d8bf4cc455410b333c4ac12b4854f2aa5b4348990a311ca58bf21a24c9b0bf27418a4d89d0ec4ad6b15e16cb38908d62ac55c61c6b14a2aca997929a52cb98c705e5dcb38cf12651cac95558c59cb30a30d61dc5fa8a12b1632da9cafa1bc40812d4f0fa484579925e45f4ab32a256256438bf1971dc63975514bb84ac972ee54ca394f16315e51c558d6b9851c9c94b5f4a7881192484a49735ac5aca599528a5e4a494f5545540ee25a962aca394f5642eaa59470ca2da3e115115324aba565053b404272958c72ee5b4969670994342d880ab21944053b28e17e64a1e22a28e958b896521e9c94f2825253d)
(br 92
(k 8 28 0x6888f85799e1fc518a12a29c83229a8c947cb48a12422051515712e418559661212ad430ee0a8a725595f19e20c8713e1a6a785f443a3e23ec59472c6514bb89f26aa58359361391a2ac8a2aca5bcaa9832f6204ca8a8a8e1dc9a95f136342345150d14aca7a6e1a22424dca19572da594454d128a958c3ae2256a79592aa9d857897121545330162b3ae6ac8872d257caa89f1424acb594f1632aa294b889f26aa8a7a0a8ab28f96d14258c9b9431364eca289f4b42764f94317e34ca393319e8789093710e2cc4d89f276514242a3a567186489ba42564a39332ca4b49e90f23e628ac8bca425949a8892da2cc6293929e4ac4f93b136a484d8688892ac57cc52da4cc224cf2ca6450d)
(k 8 30 0x8a83243249b22a34d214dcb19712ce534484871015149c8b795d0b110e648891154e4a29494ac998a91c633d3b10613a53cae97311216c2cd2b47c404bf1014d4aa84853732e38c419732562a4a393319e2fcbc96d2aa525410aca029e8b6a5a4344dca096709f0ab3441bcc50c95e43c8a2a7221d151a628e4188a96a2a41ad4909b28e5cd592aa10e1924da9e1751a222a64a6e26ea48b504e15c5495510e65c4b926159344bb9972aa524a78c51425984da661451454049c8792428a87518a52499897126564bd96b2fc678439c60bb9462cc549555144695312e2723b814664a563447186b21c2ad5906b33c90a3e28e47cb594f0d14ed3d11f28a96824225c9b4dc2b877152284438d107633d0d2bc18a32467a8a59c5492d27a38d0f))))
(br 143
(br 165
(k 2 2 0x21cab)
(br 140
(k 1 1 0x83)
(br 166
(k 7 27 0x2f22845e55104798618c3b99b2ee3062949535617730d6b30258c3d8b30a354c28cc39372aa41cab14f484514a78871264dc87ab28093d1c60952bc4086195621c598912422745a93d33c324a909095e588a78651a6186b98bf26e4f5134d4c58d1)
(k 8 27 0x3590e49883484a38510a933c5589d13258ca292b05585f9866495926e51cba89527a33d490a9a260319865dca334e20c6786795e1ae1ad135aca28564d494f1e450821d132ae35c5094f12a69cc1932132a3851a922c65655507732430c5198e4dd5b0c31510d64c97e13251cae8772ae58c28c871a620c60d7334e9583b92b2f6144908a313f44cb30a89862c695865095a8a4dc2492120ebe956808548d306b24c559629a83d8ab04d55533cbe9430e32ac9ba42242a48a7ab628eb698b18610e1fcc904490eb190f12135c899452565c82e614c2f88f1660bccd8f61ac5c4770898ee5c4c18a793f2ae0ee5c922274528a91460ee9085333c44c652562ac7181562d4498b315e28c1fc7712eb593f2b6619212f638cd397e28a44c53cb917e4ac499629a85ccad9632a220c69a9e224cd96727a5b4ac8ab28aa3a721722acd1))))
(br 135
(k 7 29 0x2fc958518a517e4ec3594b0c30b544c5fa5627654ca58a535d011732cc2768aa865541865193b16625450ac21152662ccbca2625ca88bf2c444cb90a98b944c7f0a1a569e85889335251469ad22a471a6a04ec454c32d44ecb30b68085a8e22764595112a31c64a6a534528bf17210144cb13161aea58a92b6ac82722649e8a318e8989513a5544b8a92ae5445288b2769a99e2769b9471134b468919)
(br 154
(br 164
(k 6 17 0xaf8a18a34049e899a8227aa39690959ae9b85197513d57cb4a761862647f14316a678839372c24ac9d93d2e5151c6254a58a9)
(br 144
(k 8 30 0xd720e604968af1662c4b58116649ae2c5470c921c325432d22a430d3d0af33c13e52c5e47b3365fc998bf18616d071363249c86b2aa5c83195f17252c4388b13320267ab2286172a39c617b18d37047a6e50c0284b13245535e624b4858b8223c5d5511469b86d2724d826d0129423c870c935c35c5655b30c35ca19512cc63830d3929667858a7a16a5482c29b9592aebf95b0f630c438afae24e46b9472e41922bd014cc27ce34ec2faad95515f07b53ca699b06b5ec57d4b1a62bc598afa863069c85e4248f24e4cf40441cbf86189b16a2e48718e2f2b885127233d1515b2969d8bd8ae9612d29d8808d6504aa87f2969b89c95214b19e5c8a92761a4639014f457c24caf16a2849e8b32722e4549ae276276618cf29e2c53344c13e4d95916620c9989ba7a4e41a5011c6554ab)
(k 8 35 0xad85f9861f43593744caa95728641c4d85fa1a141324b59071365785f98e1aea88a5296226454839454ac5588a8a14ec4549ca8e2cc5a87f27a33c2441735acbe95b11653c9da0e514599a718e504a194b2c64e4c38d70c70fa439370c92b2afa260865586ba7e55ca994719e1362725653b09dab2618c70af276648579ae28628e9d9462864f4a78c2a769f8bd95b2fc2c49e8b316a624af8911322fd2b14715116a9d87d4dc30c5785aabe1ac2d4cf0d2624458579924cc3252b15f4ec2d4d70af16a9b867a721365f84dcc928c2fcc715f2cc57c9da7e89a2a13b4ac26c3088b126838972ae21c3f94715633ca540427e8997115652caa9472a215f454599551ae30ca390d4ac9e93720e5c88995209d44d2d)))
(k 7 23 0x2564dc3196728e9d89d90e5c88f0a3972678590ea1bc4989d833d4f14727c4653b1874ac5184fa6e5c86f13b24c27d5712a9084f49b9721d4418952f2b685c8d110e24ca0895152a28a388333a5e4b392b0b934d6313725625c4996713b26e9096604f8d62589304b26e41d2112a58c439550de5588c97e1369c8a5)))))))
(br 113
(br 131
(br 90
(k 4 14 0x14e2a44f8774843586f1262ac5796d2c62942953b)
(br 97
(k 7 22 0x12303b93e23d3b14747c9491924e21a4648fac614249c8714f14227c9192748421c4645d2e4294908790c63d85093614a07e9193a13e254ab12120423e4a89ea464d48c92d13e4849484d04a0c44d8550da2142ac610a5087204b90579224e97614248c285210952123c86d1211f42550d0c226c40aaa13d2ac3c89e850a46579271022e499)
(k 8 26 0x19e15e4f972a387959c3e833d672964c8951191acb188f2861725cc910915542647513a1322e4d1142242464ab0954342ac579550b94243f8a911e274b1a3e23e52831a460f693847c579090ee18cc196b136504a7a5a49c9a84a89e935136514a090e29c2795128e554578a593d26a969730aca962e48fa3224e2b89e89690e55a762ee1ed3309394759c8c9352d647ca8a5212d2e4a594f122174529350954cc9f057a8e344bb9191224d49992713e86827ca7a8e2bc3a88d12255cbe9352ee47c3b8630f64cc9384385ca664d4a1927565210a793b13e5944691f4245444887714a51c2589f2bc50d2712124e2947b0af4a412a5794311e484229274f4174b948cbb)))
(br 145
(br 132
(k 8 24 0x558bb254255270f22565787d12723e60ca28a92cc15cd314b34427cb911f2ea3b88f8ce2b25382bd2b14b4fc9396e1972ec57c9f96e2e493a9e0c1a8247ca395f2ea1224492a3443c8994342e41e5514a42dd3709525a2acab8af05730c9397d16e5e49495d0b74dc2aa5843b8a94ac5d95b09a5fca39b511626ebc92925a5ca4233a2ccbc88f156574499592aa5149494121a0af14452932256348958b310638828a3ea565c84497650c4a419c992ea56496857b068f894a422f24e4a08bcaaa2e4528a712615ecd92711e2aea194f0d24848691f244bf0644af21a4b4ae975077294538b316e18c2e5552f22ecbf24213c2fca891f13e52c5b8bb24e6a4949792ac2e93b1211d531)
(k 8 21 0x1022848f95528e53c4484f9a2276488508d61a24a85d95615e0d65096e16e9089897e12b2aaa897f13d4ccae94b15155c2acb7045276a38449554b42ec9da3e2ba4acc09333364dcaba625c82acbf08f344698811122cc5087d1d42e42acbf49c4f49589f07e72cdc99513b262ab8238ee2dcc30c316a12117e52cb2aae958ab0274c34ecc19291562657f09d2ec9b8a716e2fe2ec979a21374aca597f514116254c58b32bd2711a2241065b8b313e548a29512da5642fd6511a484264979212a29e88908b13e4bc9e8a90ba109728c8958488752a25d85117e1026185f93215e5585fa5225e28e5f9352ba6e4ac8ab32a15e1325fa56988958bf1e50d))
(br 132
(k 8 24 0xb185b8c32865d861ad64dc2ecb315e2c65c85da421069485199e2aa2924c4a89212ec5cc5da8e25c4c4ab14750c2453f2521129baa616e3c85b97728e59c2ec8725262c9085b956358578aa8af30c1d4d10a32e4338ba8a315e2acd798b2ec24ca3a4249c2bc59a6e9d82c6a6ad64fc9697330629a55929242444bf0b5aa260c3a92125a53ca193f0b283e93a55444857aa24387514617661a8e2d628c52a722622a2baa764a52b05d9561062a6959272dc268771474ec2b85d8c60c44c94f0b74e45984cad608d2e4cf0bb1d40ea5d8448bb2ac4e9222e22ac548971a233c4c8911a42ac55ca914a2449304ca8e20cc58932c613c598770c653cbf0b72c649cc193917e53cb38b31fc2ac8884894a1764e85290212a5b85ca4228e2dc4b8f22564e4b330d4b)
(br 134
(k 6 22 0x2042854730e5cc3a88f1562cd272e2264b589105090e2224a855922204528544955642bcbb30c284b508734424e558731762dc5a8a510e2249697e16e2bc548f21220552ec3c8af2724394629e58c9308733c2ed2f)
(br 140
(k 7 32 0x4c8b71522cc4687905190e59c3f8bf33663cc193f0de5ac9789496e5643185d8ee2d459828d6311254854aae2762ac9926e242176558bf0ee4dc5b8ce0ce2cc5589595e4b97207b28e5d9432ae2642e4b39214acca8b530610e5f8b31212ac94a4e13b49c591265dc4ec9399e09325e4ecaf1323a8a5840a8e21c908958b325c4ec8f05d25420cb91562ecc3)
(k 8 21 0x449470caa96988972e65c4244ab02708752d3b09d1f42446714b544254af14b2763c85799e102598989a21563455517d12e1ecc39472e652c308790ea16e93891276508319472b215e438a384ea9625c4985b2e61ecb732a5dc5c418caf5ac2bd3b09513d2bcbb12b1760c64894a15e6784b9566189c85f8592453708925e09a438bd96e1224bd2b12f60c2c655ad6176bb84885530c2ac4b96725629493a762961ec378a592e20c5f99b14b2a228a8e2e24ec3383188916e2ccab5cc5549d9474dc25c2792f0d230cc78810ee2cc438b733cb9))))))
(br 131
(br 145
(br 105
(k 6 24 0x63254af2be33c42981424968909024cc8f843495224a293d0b94a447ca58b92ac5a93513a0a3a42458af2c42268493212b484a109309543519)
(br 97
(k 6 19 0x13e8489689f1161165c85c9022529584f8ea908529562264c8958792429e91f0912761e49694d126434950c92fc27cb510913e4e86492107920c4098e15e4845f8b94644ec458990d658c939451561268989d23e254a1)
(br 93
(br 144
(k 8 19 0x2e419e588b92bc5a84a8714b4294850b92266488989557c1724faee12d2e44a8c606d1925795615b29e57a5211607e8992625644c6790225a2565c83d92907733c2f8832bc17c9304a94b53c3f8812521ac6311364c5597d2a456c22c3187713e344af33a25417d2d0a93144b439b2615e67857aa21162941d88d2e42e54b10284850caa90d13e1528c99d0fa3146495e13e688b91022aa2acabae642428657a52938ab84995e1442a46315627a9389e9721524245c98a65c55cc092727a2e4cb88f33c29e2fa6612a24cab8ab13e65c853260af55c2e66895663c2789554491)
(k 7 21 0x948a52c48f88d2962fcaa82bc5c962958579220c94d5411021414d4a90a9172ae868a4e1926385ca1a26a4a895857857a1a4ac4ad1f3064b4af97e13a3b8539022a46789f27614a274428548e22fc8f89590227c3e8af0af0a089f28e625754ac9392225653d4b0bf2ba6892a25a23e63a528483152b1a25e4c09592de2c49e93544c15e29cbf24e25519))
(k 8 25 0x18a33c5881d55b424252504bf23e21249cab875192908931212842fd4512b4ec0fa579620c7424952ac27c0911921d42e92d47c4dccf4249a96d26650450857a4e4ec13224ca395e2a44e92d2c4ab3441a228e4ed2b21a2a4ba94b1220b12bd210ea254528aaa4e4f46395618e6296321e4582bc2448f28231c8691f21211653895048a565282f8fe0bf4ac9994b2a64843fb1a15eaa8848ea25229c84a4e5586893a27a628f6084a8e3252112647c6393b2c68c86790205797e6893b1425049e9351522044a84996215e9492713521a678b508546427c648934840ac771163146b0cf10d2423445484f99e17e4a93d296284ab0a731c5a825a9e58c83))))
(br 154
(br 105
(k 5 19 0x6195e19e5c9472f21622e51311628449a422ac47d451332644854121e52447c3ca561429490d)
(br 97
(k 8 29 0x1291132ec959410c64ec8f9151562525788b14f2d450549132174678ac8454792665085281f98e2bcc913b49c2746319e1222bc4589b12656c529321215643b8af4a48f8ae96f266544ba9bd28647c5d9450973252b06b14255a021562d43249d21e4b45d8cf23e24c870cf1424842e88716a40887896976524509722fc12215e33c0d6579324f4a095f49ca38431892668f87708b15c565512a615e958528c223e498899425d44e84e8ac8b9a765785d1164f4b79572a224ca7a9215e4cc95a86142878bf09d20424499a428092a0bb3250d)
(k 8 28 0x22a2e6a99692aa4dc9f94125a4f41a432480a56525272522a6a194b21a5584a99e1732e409149c969565788f29620521101176af85da8e2022a45d89f2be51cc18549924a4358a70c66a4cf90e05faa657c639472ac5c91619ea788080d6a48c926e57cd5987404a893d1522e65c94b2ec3c88709e8a2a925da8615ea985d8c71724cc5488b2942950f25a28607d2c4439a72a21dc6397694a761452b25c8a51164186385f9a24848794b21a4989b9270e62fc418950b495620ca5955282156999474ac9685da1a4849b12b1014cc3f94b2824844ec931322844f9531926b80f24f8d712a9d84c8d12826a43c8d72c28a8833325e4b486889d1625bca29532ce5ecad94b2aa5a49389b33c4ed2b0d215e508b517309316a284b98792bd210bb31c1362ecaf2e64ac4195b2a44ec8b13b19e35c9f85da4226434927256af82b64cc4086128a2748795267a5a2fc2e221c4595e4b4af9732e513)))
(k 8 28 0x8485597660c2acd723e4ec4f8a10832a52b2c6058cc726e43c80a7651c419769e8c7957484ac8cf035d0d26e49c359992324aca29632a22744493b2ec879011322853308724c3c8b882ed0923e958499271194ec5c51f4f4143324c71565245c88756453c3c95327e29e54d572f6684b586b156564a48cf1762bc24ca799210a848b4a4e2868091f0ee90864862ab25b46b843a4e184324ab0bb4245a85094a1424989099e58c3246b0932650d05087923233c4e89717243c9d8bb1324fa6604ca8e458c92fcc31270645434ec378a526658c8fa565885c850c8694527e58c59d2b27a28e5f972174448b122c8f8618ee21e4985d95e4ccd3)))
(br 135
(br 145
(br 134
(k 7 22 0x931612629684b5312643c94b12d4a42540f259972ab812aa892b25a84a3e13268869050d652ecc093316a4549a95713134491047d291525188f1164543a8c713e224b089312a294689422c225a988b316e1225c8c7142618af94b24e1a43b92b13225a949570a3284c913125a284b29a617353450935266454aa8c925a978a194d05ba9a52d3126a45513)
(br 149
(br 99
(k 6 16 0x1762cc4a89d22252c9793d11f16e648c314244c0f6ad95134422251a2a12f2eca593d1022cc5f913142628948b0a123445089f10629ca9)
(br 137
(k 6 24 0xd25ba621c4449611422044a85895263456d831864d4488992de344b29150c33241729899d18a5d85cd3d2ca33909)
(k 8 38 0x9497630c408991521166492f1a228c08509928c4187710215ca71753064589111214ea58371863d8c38bb1122c44888b146358a90f20fc55cbf25e5c8528a28a2a7653c4a99f2ec418a598628c9f1450b14c4548c61292224bcb194f1425388914613e4c8b934c04d11650c428bf2961dc3a9462224a92d29c61d6532e17e698aba5e04ab0e53ab617261a120b52cc1acb917e338598c31bc0a79092948b2cc3a8b525e214294429750e60854eca599d25e88863025245b6e71c9e98b1296acb196f2e4ce94b25e65c418ee0f2b28b507d2748492d0ea5184291a1724f88105386b0ce08cb911a2d44e94b14a20c978370e64484188547c0b12e420d292cca107d2125d85c8d2172172519861725f82fcc327a4ec314a314e2c44484595b14e5c93510247c5099229e4a89889d972142598691924bca908f8b111a5c94b25e2fc419310c62d44a8a91421d45d869344b7)))
(br 154
(k 7 24 0x13d11f1625c85c9522fc689552c25cc2ec910b10a513e2a4bb1161765186888f8532ae2c4b94ec5443396b15222c5b0a3254978afa962523483d8b713e2d4b588f25e2546889d14a508bd847a765ac979a61225f8548b312a29c678b724d3118e04f9632c25952953cb98d149c55c275454e42a49e99223e0775dd3d0b12725b8b0a2a2969383b92623e64868aca4b51313d2264c4c309da7a52cb292d28a30c6495723e22a89863ab258543)
(k 8 33 0x2769889d84253b1f4a894f09ca765c81dd1f13258c3c88311633ca19130ce488c2aca16e9994725e1a4939a205489117e2ec999a11324c51f34458867116604b08c55144c54d017253aa29d93928e49c529654f41a22ed1f3244c4898391124cc3a9451225dca38c524e2ec2fd09048a12b289e992294a690a1794c45294d0f251cb295127a4e49313d45426284a521464c4a109322a44cc311f0cf2cc154b12ea1f45d8952a224c14e6895125227c5292f4242e4bf0d149c4bcc31228889891f55c69813931cac8b12ca5dd2d27a212498c544ca894b26658c5f94729e226a286994214618131cbb87736a644bc98529684a3e4543245c847cb35744f94b17e4b4368a928e585290b32521dd5711f0ee4888f93d1062fc4a8912ae2e4c30619592be18ca587512251c4a8d14f51114f0a14e4a591549d53))))
(br 136
(br 105
(k 7 23 0x4f4b32c43d854c1169da565b8571121444f4ad90e5c8630979723150911e1664e8588a51bcb389d99e51c49809e14e588710f228ccb8834acb3933294989472a623caa9012325643b93e13127c5a88498a2045c86b1062fc8f9592444ccc3)
(br 132
(k 7 28 0x538871532dc5294b2f223c93843a6209514a2e44e9912964c53b47c47d6515520c3786b98617e9497614e4bc4ac3c9465645f8952cc2a62ccaa84a8d6644a5a56112b28a5a9e5e4b787f14e31c479271a24b4ac93127cb3809f28ca589cace09f30d2f0bb1c45d4a50b393e64aa21865f8590da08b30d2925a4c48f89dab625c53827cc320c214519662e6638a7b329598a1a2a3860cd133c4dc93)
(br 104
(k 6 25 0x16209688728c98a7614c37825a518854ec9f12714e4dd330a318c0fc2888d2cc235710ea5d84f8891163e8670f2162b18a993a20c2eccf12e254348a1)
(br 179
(k 6 24 0x26a4ad3314e18c8f9830ea2522626395324e58cb49190da3245c85c902256318b588711e58c9f14f2ba55caa84a90ebd85b15352c52c7f30c10e5ac6b22c314d72b633cac947)
(br 149
(k 8 31 0x1e44694a2144b8550d208b0872ec1c9621e44b88d16a3145f96d1f44091900fc25cb111659a7625e2894b0b749c3c82ccb112e1e4b88f606289f26e5986d4ec2f86f0ae65c9385babe1e4539461164e42d26610a166a887926652d2910e2fcb909d04f8fa47ca52242e42e5291766b83149f09f21c9991f16e6482e4989972ae4e4a58aaa4e4f9333062fc6b92f2441535d49f2964cc28c22c4688515b2745396e34ea59270b735c288752cc28c570518b332217c5397647cc18c62a229c8717ea7829eba9552ca4a49f0774bc8f84f8d64cc2f9831ae2fd6b07b14614a4f8710de24e448bf10258c3c8d7232284950948bb2e483131166324c70a51664c4518630b322c28c7d0c75743686498a18a2749f1392624bc9e9332541acbb0952324cc288a32040874e4a58a11463592212a52d270518c923e4d499b06644388812324bc3c8b518e2ccd70c92fc3143596f17e47c4bc9f2e4c3)
(k 7 24 0x998a70bb25e1461e45d94b25e4b493a6627a9c899a025a430c99a52252ac966176988a88b92c222c4f9312d24b4349021724bc4ed5312627a5195b13349c3b8872c449c9794b27a4c429cb924423cc91120c95d45d98e2fc2e42ea172598b125e274205592d21a46488912a9d9470de2dcbb0ea4c46399519e9b919))))))
(br 151
(br 93
(k 8 31 0x1312745941390965cc770854649d126ab93512b4c4aea2626a55cd71532e49482cc808d126ea2947272534988b998e84842a9625616744d1950c1ae49a6628e424ae9772b24c55109330c214d301626889d14a1a2a98ee4dd132aa60c178c52e614c21254cb89392aa6893e1cc998ba89d1392124649493e2544f5272cc244631752125b84dcb354421d430870c62dc3993324e294a718626e11332444c84a0216a16cdb86d1125d4b11092a4aa855c9f26e5acb99220e65c8ee1460b6688be13e2145a8712aa2a44886494a4c45c8d105e1cc2f8a610ea1828c544630ee14c5bb0e4a4639370e655ca70a510914e554a28d10da16c812cc61a561622a49317535c21cd34ec0891668492655c5a955252464548b91a286813933d1313754cd10c7534a28bf14e35c629551132f29e88c97150c10e9ca1a26ea893325251c698a8a6a30d2d)
(br 105
(k 6 16 0xa116251cb58872b24344a8c31222049a89a8b9106214408410a619450d0d17e9885b8b30c54c44086b21a4b4a3a1221a49829c992762e45c50d16224d19)
(br 97
(k 7 22 0x99850d534ec9a91909d9ae358a9a2627a2f889aae59c1429d82044a89912221cc7851a7655ca132e25d012324245c8948b919242a561423241acc712b63c9885310d18e8c8911720a12d6b293319e16cac8b90fe4c48ca262582849c8d61fc678a5126544ac9330935acc79290509321a4ac8852a61b49495d21a4f5650994242dc3b1222962d867972418868359265f88c93b1424f52d)
(br 89
(k 8 27 0x27c21216e5c85f1ac404a13662cad08cea6a0e62198f0432943362125b8d66fcc793514a544d996355c0854ecb90b9162528990ea1623185f29d2b15d2126786793d0434ad5324e08d29c848408d6404d70899732842b052a562a4589271ae2e44c4a150c3f86155324c3453306b2524f4ac8b931e6749b973089a721529891925218e25652ac649cac8809ae5b825aa60b11bc3f8a72522d88c92650c5948ca660de2725c9a213144ca99732ae226cc99e09da5628cb92ee35c8c899342564a186f126a8826e3798a33d0956c424ab8ab8d12762c4b704b50c498cf52c0bf16c58ab6276688a715b55c2f9352e652c44c949721d8899191133452d)
(k 7 26 0x68868a022c42f8950d235c488a512b2d4998c519e1a24f8a90a6939404c39152a634424d654344049584e9a22a4850c54b43146897205196e295012624189d92b1122dc6889da02848bf0959622fc5b1310515011422e499939306194439435ac9e8d62fd35068915266b893926e4f43998f29a29a9597b4644dd57)))))
(br 148
(br 105
(k 6 20 0x5c99e59aa62ec988932d651c3588910e2769584f98612b2e44989f2c28681b4c340454cbf0b921a9984acb946419e2946286b17e1a45088722c4494712627cb1)
(k 8 30 0x5d8a89662c48c963029c5d972664b289713a9e8c909d9422642f8a512e20cc307963c077294b316a2844e89912e5896b09d81ac53a76274b70de5985990a52c619461722dcb58891926b835d6559c2ccbf4aca38ad99e1669982e4999012cd810619332cc930a11574ad0d0629661fc6799913a16680947126324448b147c20c1892953b12b35c4b9664cc1ac7921a54835c99897132284b32321768689e98647d2d13b18628cb285f0f256c4ac8b2c61a46b8a71060d74aca130251c8f84e95249c9689321c54c2d4284b704b99251851ad61929d89f18a958a717663cc086191924c448a90bb186404509672942852d0b35644ad3116149c5f98e04f8b360c5485d91f59c2e8518de2965f86185da3e5b844ac24c452d574aca389325a56509))
(br 128
(k 8 30 0x24e33a2cc6ba7647cbb28658cba8830294b747c64a662664985894215949d1516f4c4204790a5264a38cf2f234c59405f2643f8531222051f192518790a555c28d9b0d22ec14d5913e0d64585b11f24c50cd711e5ec23e564954ec4ec2652b4f412a9d89ca569389d89392b2649c9792cc312959393024ed4b0868b50ce5eca593222c348d32fcc3049af654c11631c9317eb585b8ee2ec12a9995f26e9d854c9962418e9c8b72ea58ca59530f24cccc8bb2be5849b8c94ac18c53d3b10e2caba96326e52c69ab209924ccf0a598693850832a963129d89da562dc5fa621591324ec4889d1a65185a92623c534bf0b613a1e4c30678f613a6896613a34c598bf09d4e4bb19216e24cc747d13)
(k 8 26 0x538d113322a2e46986d4ec2568a92713a2ed5f0b755c4cd6525a52c13e2ee2ecc29154ecb91332844ed6907f2942e49913b34c3c94b5442e4999521392ed4715130c2a630c458a71332ec4cd512be2844ca724dc9e9920b3176514cc89d28e54c868832665445385d94a55c6988b2969c9371866786784f8d126e644678b72b231cb184c9150da16cb313a0d14f5131ae2553b09e99e2b21a64c89714e0b69584d2d21dd3b2be5882cd3b14620ca905c4b313b34c6ba565dc418952ce2fc6795955c18e9da9611634d4303d89512231d3b2d612b2ccb10fe274a10d304a8d116a29cbb0bb2e44b8c71322a53b1a434d470cf30d3113111f262162338991315a42c49eab2266b29632ea898548f254c6992d19e54493))))))
(br 143
(br 136
(br 89
(br 104
(k 6 22 0x790ea4e87318e15c979271232041649ca2623c3f8a708f14e5c84ed3916a498b709c93a5889590925c4248d07d15e5081f8b92ac4e45795512e23501)
(br 92
(k 7 25 0x9794f24615c398b518a9584f4a710d48cbb12f07f48c8306d1443c8af13b0b24782144694e558978b70f21ac578ab19c2564ec5786f21429cb507a1e4a108f2c433e4a4a594f1625aca997f2665c49c8771421e44b1021bcbb8af0959562045b8ce4b8478359062ed130ab05d25cc302dc8527210a3b94a2c4cf12f2761dc2b86d1462bc948972ee5649b88304296e2bc2888112e9987922654c378c314f1fcd7)
(k 8 28 0x15112b524508d31062ec91981149294309131620c30b144c6b97d4ed390b11391253104e9424c4919130c21682629c91317e605011443064f5131624c47503d89d4ec3795e1595ccaa87d2924ac28ae20b160d791016542ec3a88514a1623c89315e20ccf13d0d307d1392953f26a4acb12921426181fd392e66a4ca82d30254caa87d2b2b881eca135c08130d010fe654bc8b10fa35c790512bc590d702549d0ba2c4a10fe1d44988f12e2d41488d14a9c8d30ca2fcac9560792c4618af1ae4ac508e2061a9625cbb87727650852b6e6843a95926e1b4578bb24e35c62a52069d332564dcb293f4044183f1a62ec918cf0ea604989028c909)))
(br 104
(br 93
(k 8 22 0x24e51d3b053a7a2c4a385594653c21d310de0ee918aa25451c9d25e19c6789303e95917e4f49793a2764a8a991e2144ec870872e448c7714e5789d8ab087154b704e4af2545549d21a52c8c89c8c94ac5388111a2d4448ea04a26621caf08d4ec5a88112a1a430ae22762dcd093724e12a978beac624c5f81565e549154308932e2594ac87511aba8959395cc28d531532bc4e52307548462cc94245cc13d3b29e0735ccab8af4f44f5532964dc86857a424d513)
(k 8 25 0x13107d2c610e3598311a61c8c82594613a848672e613b2bc5b91927a234518c711259439a46246a584a88729c4248f0974ccab0af272c09590a113a2fc638811122345913d09f96e21c3998308d16cab8c717e4dc62d4b4e513024c67a2661c4394b2ca4cc939374e46491532a5548c9494045c4808b51625e46496529e4d49e9591a40c65186f29e4c4408850f62dc27e2bc58a7649c438792126483d0b244cb88cf0ce1fcb90a3163172274aa8932f25946395325e55c5f93148ca794b15d089524b39212b21fcba8cf42428d7113b2624648712329d47))
(br 99
(k 8 30 0xc305b42434828d271060c49a8672421fc4693d2ac3286190a192424ba9212b249821d0925430c771232fc4e420ca344c156848e61024b93106484ab065d4429312425649e8bf11a5587f1862048088335c03a9564a441a1224c89102214b58cf26252c8094e109254710c31e432409d4ec892ec9188110e254478bf2b25d42250926219e8987910130ca513b25662828c4385108e46448c530ca60c9786b224294730fe1124196727a4843c884a26214498971022268094b26212a6196e1125a8404418b3946324cda561564e52711223c15643a760a352d131292721e49d8692d46287f14e0e60fe5394a0c319235d3b13544c9309d25ca1)
(br 145
(k 6 28 0x342624c89830f214a5ba122fc9516a2766191527a54cbc9192b23245c8a5a520c52a24a9752f2464648b92ca3229495927a9f8618bb0e22dc8ca62176588aa926129564d310920467913)
(br 140
(k 5 19 0x95897844a665c9953064fcbb94719e1869489d1624ec9893d2b234c49901)
(br 134
(k 8 29 0xbb2947717210e2eca898a1fcc193311e14a4a8ba92e1d421c2ec89a5e5449b95e2d45f4a70530a8a72959561464fca494b29e594a88772b244c89031976bb83b9632e23143a95d29618a9093f112092a895954c555950b91122ec348a516a19c578a72ee6545596e2aaa385ca521132e4cf16b19e3c88989a9222249f9490c62aca59292a24985c8a98ee4ac899a62a22269c93726a1e430c951565244492928453c60c628a716e51cb9112256c48a4a4e1e4ca95913544c564750b933c81)
(br 100
(k 1 0 0x0)
(br 148
(k 1 0 0x0)
(br 137
(k 6 23 0x2445d85d8c30b12ba56c5196714a9a94b0cf1e44ec519574f4988908bb1c4485530c34fc2448116e276484932542ecb91552424c49e9790ea508489a626e84889)
(k 8 35 0x5c8c514e0a310ea897d31a614629910ce2dc6789311a5d8a50ea1a6588a785d90e1d4678932b2aa821cb928420c6517d2ba284a493109c97e60c629950a12a260c9d8c55cca58488438a124e25cba93a4f41eca88bf314528579762a2a59862964085d8a8986848de96d14a214848bb14652cb71731c44f44044ed092aca48c512e21c41912038a12b9a8e1425245296d2123ca5616d12b274849224cc579013321e49faa61312a222457a56589792b21092a2b98a4afa186c38a49461e49c8bba7a4d4c889faf2908a4869d511270bf2925bc4e98329654c60cc32ce8493f0ce488438b213a308b18e2156578a10ab1869793d26a292212448a10fa5b4988c2a9e4d5391531865b85d96221229c810a11e52b084a924e43ca42292679792b2aa84e53524c950614ad95926a1e45c8a128e59d3b2664e52117e4fd37))))))))))
(br 145
(br 132
(br 104
(k 7 25 0x3489329a4ac288632fca587306915e5389515209128d3b0911120e628c51c472ac579721923b85387a31c5b8b30b913a24c648b20a7244a58b70af2e4cf0478a72ac4a85796e2fc2fc730f62246709519252c428c70f23a82cc5c8ae94652d3925a43424cc92a68985e55d33a2ba9798f2aa644a18c9a5a2a6c28ae94615625e57a5615d104a8a1a21a2bc4aa3234e33c5b89d4e451d4b1474ecbb)
(k 8 29 0x434978ab89b8a925e86a9a2545442eca931c2a47115129a52c98a8e262c884649684b1866395621ac188698d13a60cbfa521769d8a38f20c705198e3d9065fca58a3a1a1ac9d932041a1a40833d31112265530a34a43593b1641444ca720c531c4e8590d20f63c86f11a1c43586315e2dc698851122eca58264ab90d252a884c8da1642a24e8a32fc17c7109d1e4468b7176598a894715e30c4e8b70f24a8348af252548255514ec17220c5494e146638b71761bc2e489186409834ac53c31c6197d2c6594d69890fe214a994b2b25349489d5443489595e14b4c5550896044c53912b0815f4b29892b2534a392921a2343c8515745b8bb1d428c5485749daa254cc18bb0815648998e6485d49794b0ee55486b2a54cb58753062646785930a2044c55d2f23069c8672fa146549652ee4dcac84aa9a4882dcab15116ea58a88b6564648a398e14d52c811514ecc185195244d3f))
(br 82
(k 3 3 0x27217658929)
(br 137
(k 7 21 0x5d8aa8d32ea61c5645653718a62cc795b30e5dca6ac6ae92d2961a32ee2641ed7b30650cd10d14ec1769b89e276c78d30a913a2ecd08c530a2bcb32969c852c5da72638c317726e9f8989061322bc5f87510630c5b4c73240af4e4d1306514418c329634c8a93f2a6ab90d)
(br 72
(k 6 21 0x2c619c4fc51991256578a70ab55c4e433c5d95d2e52f4544545d13b1e4d110252c17268893564698b112a2a461931)
(k 8 27 0x8c8689322a469a562569e9851394d451d5d2b254c868c52aa1392626897623441828c5584288f2765d82114733cd10f23143f8345191842c8289065545153905d9a234c3f8e21329897221a1766892a10d2329588317644854442a8a1d44ed4f29a60cb694b2b21f409d514d113f4ecc0a321a45499231c12a434cc9325fc9c9552765dc5b8bb3025749a85199254c2c86d04183aa56664369532ba4d4993024ec2c97f2aa2dcb330c2b26882c60634ad511865dc5b9724c44687f0ea5184f052ca74ac9d88f0b95646b0f2224c0a3231c1e49313a2564a8a92045149d9832da1a4c488118e5d44a94b1724c4a10a58a917e224368b32e4c193d18e0da57a520648fa1465c8751426043c889051a2a5d9550b95741328c93f16ea78950c924c2ac692b2688d305b142164b32f227aa985d89d4c4284812522a4b1)))))
(br 151
(br 137
(k 8 24 0x33c16b1bc7728c6b2a61469d8649092fa1cc2650118a6388097328a5745c8a925a424588d12a61bcb70ad9455f45c8a914213b4e4a99452861d4849a24c4aa93d29e598689532864d4c997e1591dc15e3b8b51ac9d884a620eed48ad8a6284cb84b1722d65993d29e2fcc313b21a5cc9e8bf16254c6887f4dc698534564b99532ba8497716e19458d0d3445c5570d11314dcb314526e2dcb699219e9a9330d14549e8b890d2a69689d93113110e6890d27a4d48a957186638488a68de28cae886a6a2dc5286892a21a12ca908729a33c930469a25986889890e63859c9130c1dd3b4e40cf5cd311154dc5c8439353244c4d325a588255355544242bc12a86a724cca2935162a689c93533c1449b8cf1266885f85119e598ab9152121869c90e15954c63a620d116d3b404bb)
(br 105
(k 7 22 0x12a2944097d4ac9b86b0fe2cc538cf4245884ca5221233c619472ee4ec949192aa4e45a8b329e9089316e45422a908468849564544c8c30de9585996207e488539760de30c5d83695633c9ca1a2f2aa9472e4434890988b3454a113128e4ac9c9491262745289112a28535)
(br 97
(br 74
(k 7 28 0x17329e5e4b695d292212a59312ae1945f94527a4e44051909910663886ac61ae2189095e10109912e52c3c86f0d63b94620c558870972125793d4ac2e64652b1764e8b706b93b404b3051a565cc5f5392b29a8a7aaa2129682389916e998908615390995f49094b2ba5d43a95109d524b69554ac2d893286242bc92d2664f4a1)
(k 8 25 0x2d62566395946450c958534a3a564ec992f225664a022764a46d27a0c914a95a7216d544ac94313b40452d4515e54c9ea925741ae0852cd2b15e2fca38870fe4c8c9146202544238812750912212b16a5cca583a8f219235871166202629021b4558af0c931d211392924ecca859ab25e494840b2e2fc0732cd2b16e28c628bf252535090c746457a621920a52e2638ab2a25d4a49211452045253b1222bd010b893b15e809a129a654bc9292ba9888098a4f4a102654504ca72b197907d3245f8d729e2ecbb921404489594d453d551094b452c4645d9552f24e4368bf14a908c94cc0834acb31761765289126a2645585999e284b914b0b95f45c52b1a16a4bb884ada2646a4a1121664535912ca29eaa96f10958c9a9791214cc0a1324b99832d65bd2b296424aa95b2ee2dc638b924251c58cd72b29c8808af34a4e4c89872aa425491930c728eb18b72b294890890a12565190a496d50c4cd4f4b50d))
(br 93
(br 103
(k 6 28 0x29829477077194b98b72da455370864cd3b17228c3581f0c616639849a860cc5593513319cab94710e31c86883)
(br 149
(k 8 26 0x63244848c90de204a39b33262ce3b8688bd898ac6849450a56cc28cb90b92ac9d86550950c9a90e11918c869092bc2ce8493b54c424a294710d2ac9a855a023441ccc70b88de6489d8988ee514b95cc55c2e4671465982ad091af1bc5993b1024d45287517e224465512526b84248c9724d42e2868d11524848d3564c458d5315328c6b93b53c04aa12232a19b31625349490d0319462350121c3ab0e0cc649972e651ca98232ae31c286849ae2cd4b0a521a262544a49b32a66dc31d3b29e4a5090848c668854d0952c212549312326b89090d1cc52cb12dc48555)
(k 7 30 0x2045d46488c952212488b30aea76a592d484448328a731c4ecb10af4545c96309b8c92d6564a79b32e656cb3a122dc2e46b17e1fc24caf0b919c638b33442c4408de1ae2cc548b91a29a8524ab1523445b96743458c870b7032891424a29672da3b91527a53c398af17265c4ecd71061fc5f86f2aa1569a9570d74344345999710655c5c84f0fea592d18e21ca3aa62761332a4d706321c9a95318e1ae8a831c409b71669d8d643434486aba51d43)))
(k 8 29 0x509ae2e410a90a32202868809022a45885c9a2202a288093b28a2e4a50a90ab1324d43188d0d61ae5f879152598891020963b8d10d73245883192221c0852ad0928a4d4a597d0f2204548a10d72942acb50ab18c5c4438972425f8849222c54318a1a216326a50ca294e2d431871296294549092cc1ae53a1a54c408790ee2fc6297221209d2024c92112a1326896651c298a5152147654a996210e648b918a29caf08c921276514a714a424378950a1276808790a11d44e8bf18a2c4254910b92bc3b85c9023984488719259c5086f15e244284950c62e43445f16a3425485ca1a2cc2cc549621dc628a728c1122e45a90d19231c549560ee628558c64194f04e9521525587310e12a688c90b314a21c688970f25c84298a2c4214a10d70d753d0d09d8ab2e515068863404549152bcb70ab5552b)))))
(br 148
(k 7 25 0x2fc464792a20d6848a5b4e1bc2ccb92ce2dca38a310e2762a26498e2869093d2624d4509862c4484a910110d05a9862ed19262638af17218c528434871dc3798f26a2ce5b85c90126a5985598320251d6b0ab232548b3a762765893d15128e90a5627258cae9530ca1dc9693f26a224848a921a678a785c9394243a9312322a695935186274498959422328088916251cd3)
(br 128
(br 185
(k 8 27 0x30c2764cc811ae274578bf0c30771a229c9b8a515e15cd3a76276a88bf2544ec998d12ea6645786996260cab96e0b412a9d99e4355918e12a3441465d84a98624c9b8d735212a5b84ccd13065a85a8922ee54c4e8d21a2868bf5645643b8b18cf14a2ec2498928a1a45f96e4fc939532c40d63c98e285130408792a6ac8d314259947059cd31dc9b8671225ec6b88303592a4ec338831ae8983b96a26644cbf12e29c4ccb30931274ecd118e4c85153b142344cca8618634434c9921a2ccab15117e1e4589831455c4b1a5615650c4cc908a10ca4356b16b3441aeb5a26156678999a629e3b93f05b8ee29a508ab306ad97b0c331c5152b1510a12cc2a24a86725624c599762643b8cf22619e44c4889934c6b8254b11b413212e3b89d254274d7226544698b730d3b0c351d390bb15e294a19471562c650cc32564ec2bcd10bb2c4284528af484c9)
(br 155
(k 6 20 0x2bc2749d8688cf5642bcc918e15e5d840b062943289d8f22762cc6b44cad94914513b2bcd30bb2ac6b94714d2fc2ed43)
(k 8 29 0x15953c4c430c1ec9319e2bc53c9c976899491596449535213a5d4579452f6cb82dc6793f44ca89570cf49d0d0c315b2d64fcaca9a5c434d834cc34634d131765ec678d612aa385d8b192717e594a895700d524d498928e4c41dc4e932324c34ac2fc24e2bcad9531623024c9315f4388a494233c5b92a324ac9560a3a9e514bb8d719e4857d50c12a958bb2861065185454525cac8958bb53c4acbf31c16b4aca29271ae53c589775f45c51314317d56ccf0870a794509549ccd95b3266acc097914f68caaafa44c2d98629c9f97b2ee34c588cf60c44c5acbb24c2aa3599728e2fd2161c17b30e2aa6058527e58cad95d15618695a72484989712a213253d59067a9e58ca8a924a8b51926a53b095a7609d2fcc312b2ac5c4b70d333c298564992424085296214a2842fc6782d2643e8f25982742444e8c394657975292be9592664ac5f897057aaa55889aa651cd1)))
(br 164
(k 4 12 0xa1048a7631cc189914235d1525a2545492b)
(br 168
(k 6 30 0x598539762fca38b70af21c4097126e35c6185da426842490d19e8a879332564bc8831a6055a6259ca295328e6444194f0ee20469a5630c9918e5549682c53b4e499895)
(k 8 31 0x2d46993329a5c46797221c4988d1425949e94314a274204b118e1e46489089329a33c4e9861214ec68b0e2642cc909591622fc438c896e51c368b998622a63a722545486893b15b15d4e58713f2dca78589a620c254c316b2fc4fc9d8489a298812a9d85daee4f5211921761269d9522fc18cc324e1921429c89d31c2ed0d0c32640b69d9a217215e6890d27e18cc196b10628c498c718667ae62b215e4ec6495917e5d8b993a0f6b1aa689833c578489312a65883db062842756b0ad99e60c358a121c5f8678b724c2e4c312118e648868c7265130cf2b65aca9a6630a53c9fa7651c558d155455412a679a713a294b5976284244a293f142274a90bb534c189913b32434c6496e3066b864a8e56c2ecab13b50cb290d4dc10e2d6272ad99e35c1ecc944ca1858aa62426184c9a659430c9d28e2ad2d04caea664d098f17e4f4ab943306594a28d329a312a98791922624357118651c4a8a925a5552b))))))))
(br 136
(br 128
(br 140
(k 6 20 0x18104fa765052b12a2cea794b09533c638812ea6549f95f2e22761029f94f2965044dd272ca1243457356459cb8ac22e231d3d0c530c344c9)
(br 152
(k 6 19 0x21cb39732ba4ac0d25089f21a5cc2c4751712045bcbea762fd691756a49e88699e21aaf856d3b2cc434ae95f2e2bc9990589532762c86393b4e4af9712e66a456d670a51228684897eac935)
(br 154
(k 7 26 0x48812a97a722d4589631264fc3494b2e21266490e122288c71661224f84cc7d3a25b869abe2e65c49b8a112f21caf89108b043a5e3caf22be5b94a5741a914a938831a652d3933c1923e96716633caf9a22965c4b095d27a54caab022be34cc39532aa52cae98926e9d881)
(k 8 29 0x12b0912844782facca4e254ac8612d24dc9e92f12212a9f94b1595742884fabe4cc4fc5a46496d4bca596b2a6144af8ac92286a820c94f49f9594ec324184552b249cc087d2ce688ae93f5542fc68966133564790c30950af2844d8a3112574588359a24fc1ac254688c760c3f96e1863c90e186cd84dae612f60c628af0fe244518ea1462bc448d116254c3dad652c6981d52f4dc5b4c08a518625e689661360fcad8bb0c630c930ab92f2ee35d6d27e5546984995d27e554618b652d3b13b25e4f82850d1124f4aa9812ca2ccae8d114453cac92f4cd391335c42242b2ae97d344278d3035a4e1dcbc8a518a2cc9f88f13f435412c2106a7868a6e1a2a589f8791a652c9b14116252d5512f2443d8b6a764f4b899e0c295b4e4b3b526243e8a52a60aba7652d3925e31d6d27e5d44e5650c318eae8b2b0221abc886a66584ca8c91395642ecd12e2256af89c99e20469))))
(br 103
(br 104
(k 7 22 0x9f2761d4b887d082154791714644a88910e1125186918e0f25b9090891061064e90d1261ac0be5193715e5a826d3727c1ec6702d95e434c58b51123b84ccb149c63853c9d1265049e83a9361cc31c832cd3913713d136204368832cc4388527e4ecb89832b62dcb91772325041485998e2c4918b72660e4938490d21669088512d2d42548926e4d48689387b2e4bb)
(k 8 33 0x9da725fc4bd632e256c26c950ea28c1e48304d93e48826cb32c21c4308a313a1d4b48950b32c42e4bb3524c4ac99b31a505270a7a724ecb78871222ed8709d05b29634c9f1655c45955d0ea27e48859a822724a82e4aa9a95bc939614c42c5595dc26c49cb34cc4d42ec3d8b310a4ecb931a60c3a8952669b81629a88510e6346188f2fe5649697114a2ec6297256c4a96920434834d6f46427462a1217206b26cb124657c48d8527649c9985ca6a29eae9410695a4b88579272b61e4c898d14a30c5a85d9629c84dd792cecb821cb931414a3b857a4e5983c8b910426e4f9270f2254418a619413f5dcb12f22aab38b309f4cc9397158431448a129082cd391762d46982c946184349190f221441893212594b70d32965948905d9361120925d93e2dc57a1a26e0aa1acaf873276584c899f07e30ca095b2ba5c5210950951a61725d89213e9d85f0d2bb85c96e5648c8894f42ecc7))
(br 153
(k 8 27 0xad89d4fd710c54ac4bd6b0c94d418c952ba1665084d8c92c42cc4bc6496e4acb58ea13e4484bd710ea3244fa1a0d716eb892b2ec2742dcb8aee5acd107319255c5089fa6e2bc4bc9f14a2c41425bb2a2442b96b1860ea6b92603993e1f5192f2192868a7a425c49a85b9260d24a8b39021e42ed570b74c42ce55d192ccae853d2b56c49c5e4b71754654b04f88913a6896b2b65ec319672c635d5912d26218c5882d2b62962ec6b1425c8ac9a61a24d52f05b8f213e9b8d71a61722c4b312a2f2449192b29e85ba7eaf86b8909594fc4e8ac890ac224c5651913a4c44494157c484952da1712dc908a111259c649730be688b38d757427cd3272162296649394d53b)
(br 158
(br 93
(k 7 26 0xbb89b8d757c989632de1d4ab9991261fcbc8b71214e41fc9f18615f22ca59310fe438a998e2aa254389792ba2e46cc9f12148c44a9e10e3252f2b22ba4c44e83aa46324c692d2761391ad211574ac9b9a229e2944a9592624ac638d725eb8855d3b2e21d44e8950c22c4498d709d972ac8c726e59896a322564844f96313a2546389316e4bd35)
(k 8 24 0x59a720ea2ccb10873242e55f1864ecc295d043a72584aea4227648848959172aa824d3b2424e44591913b26c9f09f16b4bc4aa6a30e1164c55b0c64dc3a825a7260c4a83c8c32cd2b0950b13442744d91926a4f98710e30c418d32ae172598ae92112230c648830ea464931ac1a29783aa6e4d4a588313e0d6244498692b2464ad88357c7f05752b0870e6688bf2aa26cb111e25424cb522413e4e5370b12dc57ca12321a44484dd2116e648908ea2424e430c9512157c98941121324b2a5603f2e4ac8630af1d43487119224461b320c30852e452a425643488909f3069584f8aa4bc8c93121cc503f9464dc3a95927255c4398312124c509ae13e2744884ea7256cb593b12a0e2c09592621a4ae87725e15f3152b26a2cc8c87909f34450ae20c64c4c08a51a22d49d9890d1464ac8689122ccc7))
(br 78
(k 7 27 0x2e612b2ee4ecaf897a121a44d4c911252c488472ec21c670958ee91843a4e24e61ab606d4bb186959310fe24cc69164bc3c96e1572ecaa97716e5c49a8c325421c5bace4dc324aa9314fc164a105891924e30d2b2b220c1cd712aa2449b96727e2849a9021a225ea98c312248c9b96727ebc8408c927c224c7)
(br 98
(k 8 24 0x12b5544fcaaa62246a58644c950421c349312fc8b25e2822c49505297259864a9e1414ac64a3235a448c1b0a2425046b8b10d25f49891911259d5909530a48c3a8c31854bc22d7129e665390b194b2464b493871382605d530a5e4d69992e255442531102324504214b71ad30a5c4508914ecb189322cacada18624cc092f2e24c4428b90a51724485090256430d391391675049889b2444e4bc889254598514342be4f84f86d3025645d864a820c94fc914345045113f21a2847515f52c9c89c8315c421a5c8c916248c9bb5a0612da9699154c4fd5509f10ec2813642972598624cc9721f452861122408a586946443595594284c7)
(k 8 26 0x3164c454c358b8a621f88f2aa1bcbd90d0ba9551023244ed5f48455d312122248c88c8de12a968688b512a2c45184a876978ea2be294a09652e226c5c8d12725bc378648b92725bd233064bc4894f091434a9a562462a6afa4e0294ec57cb74d448cab8930b149cb314f12128c9a8a5a4e1461924d9551024348c96e0de5285c96628848857a76424d713b192434c314129e2ae9c82c52b4b44ec8f075272988959550d64c4aea6a1a224d4b09535c2565ba1a2765d4969091ae54c69a5e29e54c4ad5f49c2e44089312a1248489130c2543457146487)))))))
(br 145
(br 138
(k 8 24 0x5795d264418b71021262dc7516a30c116a098e1262d46b09f272244ab9592c469860d390f6598689834ac344510772e4434688b30d21f45895d2ec3445c877352284c597733a604505732b250c9e93729e4d53b139584af82dcb913f2bcab9411422be352724ad8abab22c53b3242886a42bd59324564791416643e8b32fa574b08b51623a8588b9ab257c9e8b52fa584aeb120c6bc85c9614ac55d394842c24fc64abe5b4a088913a2e45649b97d1625bcb693d4eca28b32c628a9589fa7205b8fa498b31764ac93b06276638a293d0d21f4358c3342564c089f9624c8a28a2a76b2a321192425d8b71394ec464b1127264cf)
(br 103
(k 8 33 0x12113127a464938892ec4e9634dca281dcaf31a1a45187d0e6244338792c612c2d9990d6689091355945bc49cb2aba3144c9b726a9c8b2aa662c2a42bcd156c1452bd3d2ded385cc9365c1d52d1732ca4b4ada1a173137484b292d1ac4853b2a6b593f12d27aa58989352c6424478d3049976598688344af2cc61a4e19c1ad2115d4ec5050d27e52d871060d12743c8c511e28c54828d092944f89912d2764fc5b2962428c95509ca126198e2120af2764e4a59554f4254b106b56c41909165434bb0b134c598688b10bb4249d9550ec2bd191724fcb7)
(br 158
(k 8 20 0xaf3021774e42bd270af1732ed5d296688ae90a0912c4428892e42624e5734ac5049b992256324bb94f30630668a5a1394acc79772b249cc50b31a2564b79612569f8c28d131c5042dd354ec16e314508794ec4f8c91371dc181504b09521e4c299917258858a7e2ee2dd550c93024ec699995342ec2ed4d0af3246286349c26ebf879137554c3af20b1324628951d44ecc716b30663d394842a4264a69a2654969352960ea938c50b14fca78a0ac24ecafaca1312b6b99872ee16e9d9373025046389d2b259519)
(br 175
(k 6 21 0x15517f4d46498728690862a5a1cb4854b31e262958938c5464509651355144d4ac93a2ee54d091314355b13e16eb1937)
(br 183
(k 6 28 0x2ae04e4d131a224c08b11925148490d1a6ab863a5a19c4e99729e4d54d2ee17d232604bf8bfa42ab95926a9d8639531864c83594218ec3ab64dcc193f)
(br 78
(k 5 15 0x8c93b14d131152424ac848a4e2ae9c9765dc31c9956c2053f12b60c4e53714d4d44d579)
(k 8 27 0x1270b72bc2dd4f12769cb988312116549c9885a1271bc3f09130c9da9a07753c9331e5dc52d7d07761c16295858966324bb9a730e53cbc9812c25f4c19410d597b2c4469612f269c5c9772fa0fd21058a629383b83b9525f4468b30b91442765792a0eeb19a221acaaae1390af3259f0d24b40c9972b2424449272ee0694849585b2a64b44796224e1984d09519c598b51d40c21d4c90b12dc116648a32842c531040a424883a83a96e8489d90d5dc24c4f9661262325d9522329b84ac988a114646461890a9e5654d27e4bc4f9772e40b956caa94155cc789f25e60cc69732ee53c449591374249f8a30ada725baba2622ba9b89ba1a4c8ad9371212dd7918326215e908b29669385055b2624849f95710924d533145dc504aea6e31807314a5da9a424598b5152ad8a68c955c5346290960c24c990c51922249fa7618c2949f14230cc7)))))))
(br 154
(br 128
(br 157
(k 7 19 0x498d715e30e4fc59d4f27a908af9a226c2bc870d31dc345770c1ac21a6aca6e26650827d371ae1dc498872444cc9b93d2cc11c6049f0b616f27aafab26249ba2a2be30e9b8a512a35c4dcc9264574b88a6b124fd311454ac16e9988b0ee50cad9451ae4ac688b317d2aac394b16116d39)
(br 87
(k 8 26 0x454514c933256459d392de4f4aa94327e25e4f49f94f2b6142cc867aaa1a45f9892be3245da4e12709f4cc5f96357c6990d1a26ac5eccf32e24e9598709928c4d85ad2729e20c868d12562fc4db062664996f27e1a227ca69832e22843c8a309c8a2b593f0c661c4c49393613e58d2b12b1363450d0b38ee2fc2b9872564c8934bd73093ad60d69796f09f5543255f1591e49f98921c51429e53468ae6b595f0cf2ec5cd7b15f2b29092b4dc266af92703da665e44993d29a19290899ae21a6349632de4c4cb8a2ace50d7b17b4e42dc33c244d1127124508bf262a284c92a2de138618d224e9cad629e19eb5835a6ed58c192718353c9b60432e59c99a9e4c457d2b0f216c4d84d8c1ad657c5d99b0b6938b3847abe4c89594f0c32eccd88b61c26c5d967312574988cf56c455432de1629f820cad90e16ea69a70c649c4c8bf4bc11a5d8679361ec45926c785b92f1662ecd7)
(k 8 23 0xc611650852ca157c5cc510c7264ce9310c935c2d65b90e0d6b392b0991929381acb998624cb3b122e6b7845499296132c194d2562ed3714b14d2dd3f14d16a28a5e4988591021e4aa8a50c32544894216a318b11a22fc5d849abe978a985a9422cc6187b09949c698b627214a4c8c91220c34543d8bb0992cc264b190e166b890d2be22ca5848aaa498499836241864c8c92a695aca03f05ac933245292b2725b85b29618d732ca12613a689622d4438991661925d89e9a64f8688be932678af8b5aee21cad95d2424ccbf9433020d3a66454ae96ea78459ae2429b94b08b4fd59)))
(br 144
(k 8 21 0x4cca78870ae35c4986918e1265a415e4b4bb1362cc6789f2c44ccb92dc326968af18e0e44b48709a59c770a599e57d6f0cf25a9f85a4af1ae1e4c08b918721c63a7a1524f4a999b0f235c5c94b2e69b8c305b95217227c5d8c731235ea78b34f4ac8af8bb59c2453f1674cc4cd9b06b35c5bd394ec266b38611464b44f493186704d794333a61c638d726e6489e84ed391392e4a095b1925888728457c2a49e92a16c1e9870d21dc3f8c30c256c6b95333a9384d8c0a722729d86a4b118e15e679312f2b884fb3a13615f33ac08af2845c9921a21865b8d316a348678b720c24c7f0931926b8af84f8b316254cc49692725c4ac8a34ec4ecd718e07e938b70af21c678b52ed15)
(br 152
(k 7 19 0x4fc455370b4a2a34c4549f989302589ab2de52c2ec45571352554a596f1266788a9692b6bb8c70bb19e9b8d74ec2e40b64f9625e4b18831ae4c85b97d4bc938af834834a4e176aca7a2bea2845a7e0d28a8acb3a24e3364f8b72e42e4589322e233cb986b37250caa93f59c21c8a93d13619eb9ade1ab49d811154dc2445b867ace0b3454aa95d56c549a726e9d8d72bc2c4688598af27c698c70832dc4ed551ae244498b195230ca1)
(k 8 31 0xb88cf3455b4b4ae94b26e4fc9598124e01f9922a55f09f30c3f8bb09333c28a660b333c638bf16a2c46988b25654c6193217613a1765a4d12bc478d30c92fc6b8c318e1625b8cf16a12459a2a12652856c4da2a132688d32aa1324f92b087244dc9892d21fc168a50a25088a8bc96224c5cc0b133d730915644992b17e2e666cb795b35e2545f9892ba4ad4f12f4345995e0a250854c1710e4c9a222a2e65098e05b99e5c4438a92b69796112b25ec7834b021843f97235c29e8aaee50ca580de2bd6712622a2744996e2e6a6a5e2ecbb94b30213624ccf1a69982dc9b18f1bd5cd1514a564a595d4fc0a108724c5c9928a87f0c65346798622a13359ce09615cc958d72d252caa95b1735953b0649a1181345331411853445086d342264aeaca2fc618a68c230a3487749c2a4588791262544e98117915b564d1186504d08a14b53915d256126344b495d1668a85dd812b22cc678bb2aa35d2715d1553d))))
(br 149
(br 128
(k 8 28 0x136b296e6389baae24414a675533162443593106660c4f9763062b86389f3142ed5f09b2642724d969077464b516218e5f85d8bf1922c42b8b610d26c4689113218e528bf1623486308516236886967344262ab93927a5348c93f2824a8ce8a284316215ca128c2ec6189e8c29864a89cad611a8486d06f2648c88a861a8a4fc2853d32428cc19a20b726ca7b3613728c5b8c6578264b2a722d69e8da99f1364f58f10d204ce84c8b295e57d4113718c2145096e2ae989663064dca094f29a29ab993f0c50cc8c95b2be4c435ac38d14e42ae4396529a56cb993716d3b)
(k 8 25 0x2ba16726e55c638b9594c52de5545353127215210e55d5b0c930c4c96f2bc504579a22125c463026ca93153b0c91526344e8a527e4245c96e21a16e628772242e655c57d3b1462cd5b0ee588575411621229c8812aa4f85c90d057324a109f2a65a4508b916220454a8a1a228c578d30873246195f17617e5c85c9ae2e6638262ab9623b8ae8d09929b86290a2ba19c6189113a6e46994d4ec1dc890d15053d0b88691423145a9a14e42b6b68ababe4dca786930a314419752d28c88c90a2da5f47911a1a24486e4d1244342688b517e26257843b1e34c9907530c264b58a2b2a5d4af9b935a684409720872c4caa7a17317626466cc3a766845c89d96e9c8c71865d49e95f1026484646197d26e2a6b98a14e5650af16255c5b8c71733442e4bb57515))
(br 93
(br 134
(k 8 25 0x29a5c424c5795932a10d411335942bc67141294ba8b794d4244a84996a26621ca90a234c2b26890a14d4e5551090ea4e4b8a5a1523244494d2666285c4d1212214409430930ce2bc8485290aa096f2aa34c3452d6442bcdc99513e2944a8c51529884b4d131a4c4418b522a34c4a9552e24e4cf05a54d1a25795516a25430871102224b288487718e61c9b8b72aa42927165454ce8498408504870d62a97358c4f97514161c2455526eab8ab81ca72988649392e22884499e808b4868931534a79592ae1229c915266554b9)
(br 104
(k 8 21 0x13b22a29aada6253c6482fd532b69c89da02202455572661694c53d15719b4ec6b10150c8c89e889504272a9963139424b6823352464ceaca2725e4a19591574048cb0a2ae272ae99b30633c54c63a762122b8b28ce598c18cf2a60cc9b95f0378eeb982bc6f21428cb72ba15ead8418cf2e62a642ac62724553108484395e9d89d2be0cc518b70fe1bcc78830cecd8ae95b12c15f4ec7708713b1dcaf31e21455cb327c20d3313909f60c21c678c716e4dcbaa762045189c93a12ca9840966212ae943595670330b316e21c274c760c272bc89b16e2a43487d2ba498498b362c4659d0934f4a18a194128a5bc9e9cb1729884b15716ea981dcb995e2741023babe31c998b74ec276b99532865d4b79632ba4e49895b18e675090b31532bc3257310212c2dc930c94ec575435957113b04daf25b85f36a2724cc5640f8c18de2dc54c8309b0cd5b59c27c678932cd2d)
(k 6 23 0x13b404ab92d05c4abab64dc9d88499e2728a841986102b788ab42b393113124c5f93d05b821c9d59c9c8a9912ab8cf2ca19c84a026389daba34c1c4af13b2e4102144770b658891)))
(br 157
(k 8 21 0x22a16c6ec534ab8b7464648c52ca9f826d3154c9e88ca661395bc648d72aa314b29332b654cab8b70a361c33ca92e4282594cf13e325090679660a359c33c9f1423244995712a2d8c3404115504ac8472b65944895528a4b4ae93d2121d8549920ad5f1012129b86385796e3244884d8b602990e17ccf0cf2dca30679151dc969a718e4f818e3b86b21cc9ab613933c9d1672ae56cbb99b1922dd5f10105b33c3315f13e4c45992d2122dc2586918e26c579390be33c9313d09f33d73067ad25049895d27a9b85ba666882ccb117215cd3)
(br 105
(k 4 6 0x91434244aa9392e450919)
(br 77
(br 205
(k 7 27 0x9313f4cc1322c41ac7529a54c5c89d1dc3395b10a2b69f82f0fe0ee678b392a294bb8bf07724c126454a696a14a6298e0810774fc588648a6a7249ca11a28096e19e5484fc9f4cd731331922e42795513e4643456f4b4272554cf2022dcb3)
(br 189
(k 8 28 0x55c43407cd12dc3688108161c518a51865bc435330b559c5c8688932c42625b8a330e4a85ba6e13d2c499aba07555c4fc9f54c61c9b91206f26e5793a1272bcad86b3142e41dcd114a30ccf0adaae33c9b95235e24c61c772de56cb308302b19e09c278672de56d730361014dc6b15759c1ac471731522d98e16621a2ccb724e19c648c70d118e18c1384710e4cc338365f8618b8a321a2358b12ba54c50c31d5b1062fc9b96f4042ba5999e10a18e49a1216654833d5d2bc31c4098a2e6998848ab9734048a9334356505cca696e29e63887232264930932c4404770ae8812dc2f90d08e49c438c70ee465651732bd8f)
(k 8 27 0x688202c18c91d4449530c650d0d1520fe654a195331c9e95d1532c465c9d2ce16e404b98831522e44f4b15c45ccc384398e4f45998a27ab785b97e14f2aa4e55728a1dcae86897e2c42655327a18e13943498b56574849191522c57310d27a3183a8e6498358932bc21ac1868ae29685b9410b7344b79954cc2dea993f14211ccb97724e2043b86290e0b7344ae9092662643f89d14a2ba5a8b920c5cc4fcb72ca424a692d0473149985b4344882dcd117e378868c513f23255cae8bf454c30d159c21ca9037a4e12c4298f2ae1dc6389696e598b985b90657ab615d2c660caa8672643188a93d6548c94113911554d650c959c24ca995e4b537068a124c45c91916d5c49996f0ca153595010934543445c8b11522cd5b16b26e27c468931322a4aa8b32bc2bc910774fccf)))
(k 8 31 0x514b9ace58c4255d2be1941465a4d1152424aea8217b344af959202988892de2e6262aba324b4224c51572e613ea097b4ccaa8b395d50c5ccc31674dc32e4cc68aae21c265651395744cca319e19e968b9aaa25a6282dc5a8c51924991225aa1a1a1393442bc6bae24049b8c34f44645c99d2622541f5570e62a43495d282244bd8a11125542cd3d16730cc288705b966cb9730b19a23b84995e16632493abe1526b82bc0ec3b926bd8a3266282af9b70c359c57cb3286868a090126220cd79572ba4f447051ae659c59c8095d3441988c88e6159b05a8a30a127a59859a7e8084299234435c6195e15e59d9b1721664045289112a534999532ca30cbf0b5146448a90b98de1424996226696830d67326674be8851224044e480893594cf16d5b))))))))))))))))
(br 138
(k 1 0 0x0)
(br 96
(k 1 0 0x0)
(br 99
(k 1 0 0x0)
(br 107
(k 1 0 0x0)
(br 135
(k 1 0 0x0)
(br 113
(br 105
(br 131
(br 128
(k 8 29 0xb512353c488a799e4fc818a728219e8c91113311625c538579561428589114b156678484912d52704e96e1eca588b2ae4cc678b52042dc5a91216b2464ccaf26416a514a132c49c51cb512e32c8595f22e48c9985ed3326e24c938cf10a524a888910250c4c8b5296a785aa8216e5da36156142678cb10245c4393605746b12a1749f96b28e48955252534859170fe21c5ba425e8ae807e13c7d0ee9098f27a4a4a08938d20fa39942204378bb2ca444ab9030a11232664447f45c21ccb14710e4885091626c0fa57889282678659322461226783c891a4e5795727e42c8b93309d1214a4558412da2bcb705096e51c9989b46cb509b14256cab94f28e4fcb298129646411e4587d08f2d42dd3327e9085aa362824c8852f513)
(br 93
(br 91
(k 7 28 0xaf2523c88717a2ac529411274b41e43987113320c3184793a1ec4948714f32c4947714f2829684ea36266a8889086a4a4cd27055a66529522142664b5452428b88996a1524448112729c5ec21a1649192d31e594a49470764a8770e6514af11a50c0ee5491e29c4b852848c8f10e5489713c5ac4685b246408295332245455f053902b482944392a10e448fe0fe1961dc952268b8899212d509)
(k 8 33 0x12d17f0b391e53c35891184425832a426c424af2e44e91927a4d450ca703c8963b858d7b0969288b054a262e47b24629e2e49e8810d61ec4595f14159c6308b18d1852709094e2f45f07b4cc14524a444ab90e24499a8e2041785311617caf8a729422617244ca7a4a14a49447a4e24ea188894e56c8729614c99a5e29e25eb383b09e08a3b96328a57c29d7b11650c4d87b20644c478fe2ee4bcb390913650c8188b31e57c479475ac244b527e08749ca1852a5e0e41844b27e27e57844a224cc1ad6b16a29c244888b922612c438b548412aaf91311123d090771722124448f1129195610e156479210821744d8810f213c10e308a74bcb584392f51c3193f15c15e205472665ac3b86327e4349387f11e4b897852a0650c8d89512e25a84884a261034bc4ba4225e9992322251c4bc969210f225c21cb916a15ca194926624214a968fe28e5e9232222781fcab12118d3f1091dd17))
(br 163
(br 82
(k 5 13 0x44c8310e23c5a92f0b940c254488932bc4248b89b11648c539752b252c5aa6616a4c8c5)
(br 132
(k 7 24 0x5384984996a13c3e95e15c8b87b10e57c4494312e0470592bc4c8972362429193329ab395f11633a59c7d04087d65ca488b0af2262c9220fa5385385392222c4bb162d6a19721320832bcb51ac0fa6788b28625c448f215221c2789323c2a424d1b2dc2422e493226214a1937096164378498a906b21c8183b0961dc9b8592bc8896526648cc50514c52a4af91124612c408590ea2455905b95e1d44089114e1bc95)
(br 137
(k 7 25 0x24253c21c8d90623cb59572661521bc4294f26652c3d89b2ca1f45e99e11b33c4096a0ee5b92308345c46d3f0cf12a48c9f8909363a854a1610a4844b0af10e4443888111a1b43c86f0fa224284951322c82bcb518a2dc48c9b274254919170f64cc4c92f27e2f45b8a932c40c9e96324a26c4c93325e48c9f90b22e4888b)
(k 8 24 0x930a28378a79266049293f246909112443087708da9e4a8419525e853c8732c244990908a753ca10a79222144e8a123248d5904da9e494948772a65b434919222184a092327e2748d8a931448d330a929e40c2d47913228494853c5a89b484a58930d68d8c50fa4cc2a51914f266c5852d1b5b451490ab21424946287d58c40c5911b1d48899e0fa4945a9110de184b701286e1b43e8c50a94a43092f0a91340da16c888ce5644890a28a9e88dad62065a85390b2ce52c3d89b2064bc928578fa1368b8136a789e458539572062bcb50cf1263b85796e0c24a46f09315e1bc538579061dc1e86511a1f4a183e8da4b8628395652115309493d4842e906314c59034fc2bc858a110a40c46cb50f616a458991363a83d89711645cc08b72365aca5a665c84849b10e40c8f))))
(br 170
(br 98
(k 4 13 0x1532462ac9793d2c65b43491117a56450889)
(br 65
(k 7 32 0x2dc12f44cc790325a359252ae1d44689129e56c07aa595b0de6789986f2824f49aaa65789910e45c1bcae93622c5382bcb5082528508a50a521c8691732c53c9722216e4084b43b85b2b221ca894528229e6596e57c8991124a2444c8cf42454c97a7e09b0912f4af2d61ac5cccf12e2244c8a11021ec888cb14a498a087714a45cad97f3062b6bb95f2a232c4b89914e2044d85ba12244a5a3607d2dd0b)
(k 8 34 0x5a889892a8a53c3b84aa364889b0cf2842642264894f32c3987909e514bda4603a92a1dd6b2522845d2bc24209533c4d8b5244132378ab1dc2aca10cf174af0f6c780b25a95e4982ac3b89094f126b596d28a57c4855321645c53d233225248688994546c912c22645097a12226c8909b0ee5488b0af17a09e97a898a99092acc4835a9a488b5a1615e4991e05797a264478a91424890e5f49a82bc679228885a8991122ac27911152284a70a899e29c8105785e5092da6344388b2ca3588927a4880de3592f216624919228988487e29c40ab20ab25e44c5927a18c458810fe2a48d81ac4b48724a658790fe23c5491b1265794a0af24224d092da58ca893d1024d49692929e46c888a12164b8b7)))
(br 177
(k 8 35 0x484a893d2bd2f116224408a9a6e264548899422969f89714e1ecaf89f8cb25e5b85ba1629e8b890a222ce8c889a5211320ca789910219c5387b1131bc459174ccc584b91716942c45850a96102c5850ab246488848a4a2664bca59192b22148890327e5944484d1f428457a265c8508b515e24233c9291712a2043d8a712e19e899224d84889084b2be45c4848b97a2049f88744c85897085a424982e521564750509962b214520c5926645c4487b12e2dc2854f1165c8418d61424a85091726c45d8b4b41525b8b922640c4a4af2942bc33c9b12e2e4444a114a93822cb927a19eb586b0f257c4b91714aa18938cf4340fe33c4c90625c21ca70ea24ca18cb12a848c5)
(k 7 20 0x17233c2baac9090d625e8995e15e4989712142c5ad170b912a5e48591728621c3785c8ba538499322265281f4b925a1e44d8971961aca284694a9289689ea425b4a49510fa50c4246b4441745785ca3632c4a86b2b215e929132a42bd0d11e10933cb290d2ba4fca79252be45c8582c9724bcb512106121c3e87911e1749e86b112594a496d28a2642e489881a8a1849691b49444cb9a22222858a796a434bd))))))
(br 139
(br 95
(br 132
(br 79
(k 6 21 0x2060f60de29c329964894a4842449728e1dc3684893214a9481c8fa14a278988aa22c294730772d420440c99134444c5)
(br 93
(k 7 35 0x4a821c910d214c2582102211c1f8550620ec228b909e23410e889122041c86314e18429d27294254918ee08d1bc438fe10245820c590f22042d87f0c62b8488951724b85ca420f25982242d9311964b416d0d0895144458d2943b84d1724847b02c88914e4886309a4845988b2d414a2d98a13129529)
(k 8 32 0xe62564e43094728a4c44c8b28810591c4790fe5284c8ee4842646d0b522c1844b52b2e44a44c91a0731643c87f1064a8528b9252434970a728e0692ba29c50d0328e16c3b8b214a328bf8ba48c9387d5943083119e1fc468b912e10e4dc8592328e29cae9271725343294534225c4687d2642ea309020a72646d0aaaca44c8192d26e1f4869313422248b04394a20c8588b0fe1dc818970fa4a92101c4b290e0c4a50761fc2a8970722343b87d116889221131242625293728e184a68ae83728e9683787648c3f88d12e4843e8770a5254911611542e4b71031b49488b5e420cc504e4994ac8884a9021c4469210fe25cb3)))
(br 92
(k 6 14 0x9396a21c398bb11a2dc968488488b2083245210990d42383689a0ee3e84896a50ca70754445e84949940c264a5)
(br 137
(k 7 21 0x4845a82ecbcaae4bc51c1ba7632c13a14d2125e9f85707d11c0dc871124f89087d2da48c9b92b2ca11c9c82b444274b715749c27627d570f622c888cb4c413e3c840c352da4ac5a87b25e2549c82b0c220c3f927244bd0aa92216c3d98f0c21043f9472461a4554b50fa4c84e9113141114e44faba154cf947102464948b516e1fcb087b2625290d)
(br 60
(k 6 17 0x2d48882c29e8b549c1fd254e44455513b18a8689390d53c24451252464294710a511b5c4b093d5144f4810b74042dd21)
(br 129
(k 6 24 0x4f44f92d0fa20c928bd0ee4885123263c4596b0e22cc21c49c91274b08811394444948884b4912c24445a93a1dc4b8b31324e53b24210e8086d)
(br 82
(k 8 25 0x1312e2958bb2724943f94500e4979451652d0fe30a9c85d0760448de2c89d2161846912e0de21c4187f12e4a82c8ae4944b41646912e18922306087164958834b41653d2ca0ec128ae8811064e8970911021887f16611427840ad218d1104084d0de1844a8874b47104093a4c8408912be4942b9310ca18c4182f26e0b618c408920d44ad0b0ba1125b87f2522645996a25e1349f11109d13e9d8532565c49c89528a53c2745d8d21f84b41c922012a624f49164c209110621544bc9f3024e42d84d25213950cbc92927e4948c85526e1f4389120989229686f04e61c9f83b2324949492b0624f45b8c225c22824429a5a4648109e18ccb)
(k 8 31 0x13b26488898a5a1549090d0438b894e2229787f0d60b234897a5a2249d09d53c1212723b85d0460c42d92708129c5d92f4c4a7834a864343a96a29208b2644385b0aa4b4a39570bb235310ba4ed45040a1a1762d92a2764e496aaa06a3d84c9964883592e1c40204534b4be9232ec659870ca3b83925650c4587b202434118991714440889725e4f8c509094527a174458c50d61fc8d8610ca1c4469290d29897a2ae4ac9096e24e0a61ec3f89928a0f6938ee2243891116e1a4a78cb17a3e8b3)))))))
(br 103
(br 89
(k 5 16 0x1d44f52b0fe22c4c89b2e4399012722741fc7906f0fe4a8978fa27c2a509)
(br 60
(k 4 8 0x869092d44b88b24e26c2d44a89d11642491)
(br 137
(k 7 28 0x27d330561a4a903749c818850b9424318450c21222d83f0a619c3785c9031fcc58819271f425e5c96f0b24043e9392061ac449270ee14c3393f3262547313a0c6174b52160fa95853437a061728884e89e2ca4a8a912b1dc2d462a76122509561721724c85b2164ac358951421843389d07d2d48312b0ab4cc469472125d4254832021ccb7)
(k 8 32 0x2ad2124e4888306b40c14e488830c26049490a27a95839ad228a49c41aba242a397228e26c3487311a5489e8a913651c8089e24e1748b2721724b488a121f428a2ac84a420b2358a90752843d96a1722d43b932093a42404278991425a89b5d44e84bc849362424893d2064449f02a49b04f8730dd210360a42284d9162e9113265bcae83d11a40c428611120912622149b23619c3f8610d242c4692b4bc17d27045a622784dace172418488de27a4c8b509b1f4bd09d9721372e5630a10dc938489361cc378ab13a14f2ee4c4889490734ec1e88b09e5c88313249c5589d4f4959752724043a89f0fa4b8408309424c42588527a62c4ac5f17a2249387d16a4049c89d2dc2f495))))
(br 91
(br 132
(k 7 19 0xde16c368b314e0610490d68994a65837a5a25cb7842861102256968832725045d85b2542947f0950fe3b8419132661fcb912d08132d2105c49892d1c44094a4f83f89f2341124aa9204f27c5c96f25a4cca1921444214b5)
(k 8 21 0x12a24214f284b51761dc3682423eaba4e89f8e62a42848744c20c254a94b4294a7a56133284538a910a25c2f86f2da2244fd3129257c1fd2d4e45149e9335bc07f12e20c2fa9e27437a8a5048896f16a4fd1b11122653c5489c9561022a48711b67c20450ada14ab182848c94922229d3320c4e46725a4852f09e8812225249693a0b24a84395215244c5393317a3385596a0f22045494a48421d2f05587b0ee1acb189e16c859472ae484999422029f88984a88921c3b93f12e0fcbb49c25a37846c834bc5ec95a7a1fc9f9470539061cc5583691125d2107f1214bc9f9652de57ca494758c4fcc5a6629e4bc9fa260a114f19d2b49cb907d0cb15225c80a8a6040fa89a7258c5a92b13d4b44a81ec734849f))
(br 83
(k 8 27 0x1bc2140da8889e92b0fa42972438aa8be0fe508990bb142264659520bb4b53f08d90e9c8b193e1572e5330a28a921c9d85b2722844f8990fa46c9996610a2a49392a0a5136244599764e8bf8952864fc4c4cb2d648c999562d420c4095722253c4687f2565141744119621c10e939221764f86d1360912ec9e85aa36988409312fa5484c4bb16a55899127254089294b51223e8438810ea19c548b52cc4444653312250c8594508149c4b51b13d4c49597297813e408912542ec3b8fe2649b93112d2e4254a92221762365c88da2232c4f8de12e5585f16a8482ec9ea761dc2f8750fa1fc08327aa79424bc2f89d87d11a106508d2075184488870be3b97209e4e84889b28a274b512d26217d0912526e5548493928e4f44ea220b94b4848b51bc1225a9092862845993e24e4249692a1761bc4e87d09e2545a8b32ac26c9e92f0e64a48085f0de1f4438b532d21)
(br 75
(k 8 26 0xde1069e8359221e49593913a5d43a83c9661664a837a0227c658a285c86125a4049d95710632c888c513e2124090e1a43693904f94a1dc9111214a13e488630ee2144d9010da1a49392a13e2623793a5d84249398a2e49995216618a548b90872448d83aa1232c5f0529762643989d27627a4d8cb2361f4548a289527262a7e1721422062c6494a1972a385ca5a49c2a5390fa4043a89e17c3185cad62cc488969091bc3b84d8bb10926227450939202598fe2624257d0a927c2e51119690843848a4227c9c9751961964a85d94a0de4e8991662a4ab)
(br 132
(k 7 21 0xa50ba449812c25349892105d922604418418a28ee2149b0e627643841aae549490372429683152140c244950711964c843ad20ee0964a9030ea484810c5206468b39212cc624ae9130fa434c095527219690937292244818f222663458d652864c45994925a4a4b50790a52ed11)
(br 74
(k 5 18 0x176164a188751c868730bd0fc3f881166266428a5090922968898da3145589d)
(br 89
(k 4 6 0x4e8530812644cc7d0752d444521)
(br 137
(k 8 30 0x5ecc58b2ad64bc8c85087a4ac5d96a2749d93d0ee242408ab8e62343882849b2644482d61e4670f64d86534217c468712ae1cc4089d13220c9f853112548870de1366589081eaae13c3799f10a28e242be9732621dd391331fcaf844ade07d4853f0a10a95aca388526c26d191414bc5f43e94f1ccbd0554b99252624ecb788525e21cbd5743995f2d22ba44a22032c4b2de4fc9789926c409526285f4b593b25e5a94124a5bcc696513a1c45491927a5e44491119628e66cc58bb1364fca093b0b21cc4f52513d29e4ed6b07d4642ed2f15d33e284b69750e61644288925e21c3896f28257d112f42ec9b92f1964084844095262a061420ce2241d4a12443f84cd393144584493a1225d83b96a0665493f09e55822c6597a1fc9d8ab0ae0e64d8bb13a14262a461122666289b1061f4509371032d440c9d22221ca5)
(k 7 23 0x9082ba29a420f4b287f2f45580910de4a43faba5e88b1962ec36a420979761cc279192f43b90310a1b4468ba12113925e4653d2f44bc4897640c949521422a4ab1122049b09086d1764bc3ea622244084bd312a487132274043922658730fe2d4bb04f2249b89d27220c3e8a129405d0da2253b0e222c438832da5484f13a1fc4281ec6d10a1524093910e55c298710fa27531132628404b50bb29479))))))))))
(br 103
(br 129
(br 147
(k 7 23 0x2d44c87b0b92a44aca790b0e61f45a89913a5985c9562425785fa364bc2449584d4244242692f12225610a8e15f4ac630911434847910b4fc18c3ca7a0de0de21c3995e4bca38bf44c17ea18c52922cc4c86b24a1f45584e8a110e504c58bf1521ad131474248591e28e44c889812ea6c4d19951021e4b483a96a4b42c93d11e61d191130af28444c9a87323c4088b27a2422bcb30ab22448446d41254264971672fd01)
(br 132
(k 7 23 0x59a42554315132be13cb68bf2169592511328a2fca0a7624aae89092520c2a49f1572ac11e1dd1324a2fc8595f2d4a985f89da4aa685a9472a29c824555444126b389f15625c5f9832de594bc88f11257c859114b453d49)
(k 8 29 0x9d96a12e8d824c9aa9e1bcd38a3acea0987232054547184b093528a2acb295f4acb917e58c53c8cab252426a4389750c2d55713529e45814734230a8261c5597d3064d4a2a4255d2f020caf2ae5a88b5744048ca7e14f2bc5a9a71452c25d4aa94929e4049ca8e244c395717e4fcb395d28658c9904bcaf16a61cab89d29a574a18bf26a8d8fa2324850b14f2169e8c382424f4911325c87d11e314598bf16a2754f1211d425d7f0b957c25d2b13e4e43b93f4942443c86f1168884d5412224f4a79b734e4eccb9391474843192f11e3141bcbd0a083b0d6a399b13216c318b90964184795261c1dc7b0fe15c0f61ac2d8b90962444ea8e4397712b0f64f85c97e15e928ac86f256594b794b27a57c5a93f2324949a8b92ad13)))
(br 133
(k 8 24 0x5f92f04853f4acb90bf25628c4b89d0de438458a71d41229f89518a2cc5b95d16a3985e93b53c808a7a262641328085f9212c6488958b52e4284bd22222623c5b93a1222e4a90459223985a9254b527096913146224869192524d4b508b1524b4872f25ac9289593209149d3b25e29eaa8ce04894b4853123244c9588724a0b94fd3b2be2429789920c1522ca5c8bd14621c969114c49393b26a2dcc78b30ea8d820cb92224bc96937113554b78852ba4044c91b5fc4acb498d0ea55c86935276404439192222e4bf8244bf554418fa25e53c2fa5486d0755ac4294f2962425a88b2e44c85c8de12d4c4928b546c26e52cae921245111311f44acb7226405710a4a9e5642cd3b25a204888a2ace44c64d2924258c18a4852b1492fc8994b2ba9385c92b08553d310c520d09)
(br 141
(br 128
(k 7 27 0x1ec5b9112ae524ba8690e62f44689912625c5385a8bd2ae4a44993b0f2234388a293214e44d8b1135d42d52732a0de29d4f0a295516e504ba9274e4950916742457914d434af13928229c8712712728ca284f0ee2044483b96a2dd511391475d4a08812cc2f4bf0a30de4e49389722229a5b8a71115d4a789c84c96a5f8711272045ad514c457426e9c8428ee1cc4b9272bc438a710213c1f4b30da4d850c9116a1c4c78bd10244c44c6f13b4c521)
(br 149
(k 7 26 0x44c5ea8e29c2bcb7095214146578b710a2fc44d3f29e29c4b10224a4247705195e2f412d1310a4c49c93f5ac15e1f46294f12ca18bf2de2cc4248512ec78898a3a12198b28b2a263182aa84a4263ca789510a32228e9089d35663cbf96f2a2a585c54749452cbd1414dc51d4d2864c49c93f24c12c5949996e50884844d6912a5449c98f2bd5f0439424c53505fa8e52d4925e2422749c8b2a268888c9274b411a21c4b8852bc215392124b50d)
(k 8 32 0x122121244988a318a2dc5f859a729b8122909572ea57c5b879146aaa225950925215d111504a29732ca56c2453b1dc5196f2624cc9497b16b4e4318b705b8c6a7a2614b2229b92912a515491374b49a85248993724438848a821749c93129e0ea598a31262dc1d44f26a92853a862262bd1903e83b98a204a895712607d4653b0b95544288992218f44d5b0908ee264a11135dc4397b25a53d47109444514b32924e444c631394c4670889669788c9a325a29c5a99529e424a893126e24492a4e05995ea789b13944c28d272ae12cc78774340ba4849492528a28c9394926212caf1472e4434929495fc1bc570e618ca78bf0fe55c9b89714e1425b88126a5ac499191525453f)))
(br 132
(k 6 26 0x1222ce5ac9909e18c4f8a910e2aa9b95e32693819c4f95e1c84c87e12c4482149f31426c7b0af28c478c797e15e55851c469390ee244a95641724884c90a2245f88f1465a8999212e64085496e2aa51d11)
(k 8 27 0x13e4d82595613c3385595e28a27cd58ab2729597b1470ae5d433b1e16a2bd730ab0aeaf85d56753c4e51127e05595e56d674bc4fc9595d1722a4578479565b816e2bcc494f4ad6524a2f42dc632e66045f911272574398439010d22e4488b515e16a5746b0e615e928bf222a592f30629660c8f05c92b21451480929272234af25e23c9a895a22558888a12c651c5e8f608f4fc4e4cdace4da4e03393928ca789b17a2a45ca8e15eb597f30e17c4452f06e4fc2b95f2f69d87705185f11e27cbd15521c4095913614649c6f0e64d466c5586326e4e44ad6b02aa82a782db0626caf06f17a2e45b86b1023483994d2723b853c3b88726e174614ec4d456caaaba8885786f2762453d09ca82a281dc9f9224444ed2b13e2dd25047a8e1bc3f86924a4fca689d27613e5acaf26a2a44085f0e64dc244b916e2ac5f8a387526e49ca32d521)))))
(br 95
(br 147
(k 8 24 0x11148c9112328e2484e94616e5a86d12516cbb891a1a5141a4495114bc9095317a28a4844bcb5464b1848c5e87b14616c91232254c394f0d24d4a290d16e8085a89d0874446290d14a28c9f92f44c4249092d1094e463097848a0218c6f1722341f9773065cc8983ca9614d2443197623c4b81ac598ee18c872c6096958a7aa6578a389c92126e51c7b0c6274808b91324f48c89194e16748d4125e4949f9632a64ad3b0bb0af212176379251661f4424991112129c8494bb54c4854f0bb57c46c6b21c4b8438c62d48088b40c2645389d16e28c4acb513b29419d0314f40413151c4a9530b523cb387b5244b4a510d4ec21a5149ea9280852a2212d28c88a5625681922147244bd0bd13a2d51311116721253c819225c823d251322428093721a4ac23c8689d2d42d5131d50b)
(br 151
(k 8 33 0x8727426e6bc4f953166c19672c256ca894927a9c818a89a72a788196a51c5b88189da7295881a7e26a8584897229e968a709ca26b18a092b2724fcab8b728e29d591374a4a1821c88aae16a9b8b714e51d250b394a2224fc9486316654ca595e27c959772c65645ba1a14a8c84b51148c46c5e4b92ae19c478952722d4ad92914651c5b88114e50c8c88ca4642c4fa4205c8bd4850b14a5bcab87328e2ec9c84ea262bc9185aa1a444318b32a627d31)
(br 159
(k 7 26 0x26a0b946446c9127a4dc53c7528a4ac274630de256b789daba8587313b2164d5030b917a5b895a522ec2365ad0b4041728ca4a0a72e4ae8792022452310327c9c82f4928928f21a42623b93a908950c661ca79372ba1462d4b71722645288ca06898544a713e4e4b087716e404b186d08d92298a1a0808912724ac869262543ba364c4b1937099276a791312e57ca98b925a40caf)
(br 129
(k 6 29 0x10b15710946ca69430fa4886d1091fc9287712e2f421cb30ce18cb1814d3b0da22c5a89927c9a89da320932445a9722aabb84c93a18a90890aa61d44ac46c872bc46d0105c8b50ee9d86715e1fc6288b44c27d39)
(k 8 30 0x5c421285aaa4f4a095115d55ca1891ad648852b0213c3c94b16a0c513261d3b2ae5345e8848c652c438ce1224e93904ad0914e2743e8c542c5c89727288891a522629080c62c89117a4a44ea72578908ea58c51c18c5ba424ac4ad6f0cb2222445ba7209128c579652522743193b16e98a261722244c96f14a4ad1903da468082e43e8c54ec9895f13a29449821d130a38c28481ea222220c8498562024b85f1470bda8e9d9b331e67c3ea1653c911131132d4858ea2265b8bd9134e41269d890aba67c4e8a509e918444a48ce598c98b304f24caf024d0951c9294122653cb5a568d8484af8a72824c44c88b13b244bd8c548ca587511313413d6d2ca5349e93503d21c44d2913a122928bd0a54449691920225c9f)))))
(br 91
(br 128
(k 7 24 0xb632c958ab2824340d6254af10e53c53caf81f44295f4dcad9332bca10a11cc6588312717c2848f13e0a349d3f07d2051312b1bc5388c9292222ce272504af99f30648ca48552229b8c192728c51469087644a10871bcba821d27204266a3a4216a398a746c16a21d132f40b52849995711a2f40fa8d8fe27e5183c93e1bc4aa2644813a538a317a9392127e1fd0b)
(br 147
(k 8 23 0x1bd950bd4fc2f41bd0b1111124c44286912a1c45c90e60c09e9794214e44d471a72042852916412a448439522842ccbd0c6272398b3aee16618cb90ee338a68ab54c4e444c6f28a226a7abe29e12c28d5f17a1ec9992915f2aca188db06146a992f17c0a52ac3d91b4e5230518951e43983b0d62ac5484b07d2742551921a1231460eea3a264344394f0965083196725caf091ab621c8f11312a2124395309562c234772421cc9f8849332bc1e4494af26622484838a1a17c4088722254c8f13f50c44c579094c410e4a90929cbb)
(br 150
(k 3 4 0x10646ca7931)
(br 133
(k 4 10 0xa392f1061bc9f87f23623c4e8a5)
(br 144
(k 6 26 0x424951dc44c8726a1f42592516a578a092e12b2bc930a12663f889a622f42bc9493e08744d1925e9b8811094443989794f044d8f2bc4093d25e4452b2e44c448d134fc418bb)
(k 8 31 0x53d0d07d0afac29588f3424349293527a644a08bb2621cc0ee9589f11e494bb9520b52665949e9312ee57cba89f4aca102bd0927d4b0af605132a62565049996723246c9795d1564a49e8731729183d91b0fa1bc23cb52c653cac9250a2a8284850a4610e2928490211325663ca596529256c9292f17a9b88726ab0884a622265d93d51c10913ea394b4dcac8aca561ccb194f27aa884649f0af23227c919494ac9d06104094a5a9472d258ca5846d1316a58cac949262434a586f2bc1d93d24a54c4f95120c14924695a12888bb851d092bc4e943050450a5e274ad91146c519b709e58ca5894a565ec3b88f13e6045754727a594bf850888b4662c8689bace2febd8a689e13ea389d0af2a49590926299a2654c4349babe14d4bcb293d0f65ecbf87728e60d5724a03c95e84888a6662c598948be4f439a469c8989332325244c50d14a2acb19372b21964f951051a5e9c92924653d3f))))))
(br 75
(k 5 13 0x10e2cc2ed3b0be0d621c52d1b2e4a18a32a62169f88f0873149987b)
(br 71
(k 7 33 0x49d1324a4cc918631965489396a444244a5015cab06e494298872448c8711765e8439271d448c90862a4e50891a7e2264185a8ee27649d970635dc1569187126a2ed010cb1272ac4e8752324249912f246ab86594e12740c528a70fa14c4c93b17a1ad471271e4af09d95e598810a516a8585d8de24c3d89f)
(br 147
(k 8 22 0x8c925262236a393d0874845748ca461662ed0d0872642629193742428cb38b3a5e4e42729797a25446d8b21a2844bcc514752d1311b21253d2b08492a2465c89b0379392568990d14a4249d85e936488a30c52844c9562821f40de918ab15d504598692f5010991191bc8497331e4c4518b3ac609e2cd012ae2129594727699840455c8525e9196317227246c2852f0794ec2c8b90ba294912124641dc8d90951c958a3a065a89c8bb54c0de23243976274a995f09e28c2ec8da2229aa3851a1222c19c9fa162662453d09158c21d01123216404b510b27627697a421722ecab0a7a162e41f98f16a4fc57d3d2a628c9096f15e50c5da565387b)
(br 152
(k 4 13 0x2d444d71256464b19392a24f4a984ea222ac4f947)
(k 8 30 0x910e22a466c8da8e32c59c13d3921c2452b07143451d111112ad131395644d5630932669d84e54f152bb8b3b0e28e2d48d8b32a64d4a289355c29ea0a9628e9f89da922222752527a54491844d612228c8a28a294f59d2d0899112a24ec3a92d46cb595d2c6564a792516a48c5589f4dc46d2102baa3a72654468b933e898b594f2a22ec9c97528e1751422acc3a562369baaa694be94d48444c43a6a4b42843c89da6e2e4a892b4442ba4ec659b334664c95a6e1accf9733065d4a697d26a5acb784ad1b51c4dd630debb84849da6e14ca59612ea5b4aa8bb1663142e5252564d49688512d44421c9d2d60bd244aa92d50454ab21531372e45d8a1484598790b93144284ca722742452525aa2813659c4ed1b196909132569b8ca93a4d44ad251212acb5167222a484ed111324953d40c53c9691116a5349a89d27a5449498f2a64fc9292b28e58c9095928a24c5c9192e6264a7))))))))))
(br 129
(br 87
(br 103
(br 131
(k 8 31 0x1ac6340ad4849125a4444c9966045c5590fa2a42a8ab2e61ad511690e2534a488d27ab690128a1528988fb124944584254146c2843e84bcb5404aa96d23e2a44c88b28246d350b5212236a88a924a9d82a5090fa274378793144044e97918a47c8da320a15145a92115a938a88a2a4247c20d2d14b2a452c93a4a2aa888b998ab18514b09010fa505672f22649e88ca6a1195e450a361c470d2f10a09d09e2549e9812843a8931455ecc18bd0d258caca4224484846490ace2648daa21422123e91a2364d5551135cc53c9a90947c5b424d3b23e42490b3613e1bc424753142428489919653c998532a547)
(br 147
(k 7 22 0x1422395f28ca793f06b24213a2846887f1325190117b0ac4f49aa5e2e44bc712ac4bc378870beb1853166146ad82b6518de1acae94f37661cb98332a669c97a8e1cc242809191214ac4fd252124d53b02f9564584a8a128a58c4899b0fe28c5d43320251c5988b06313528e8988b01b66c6f11f14728ccd8964ec97a360a123eba8b52660c6b393d15651ca993b24222c97)
(br 163
(k 8 37 0x8dada01843ca422b4afa565d44c95d2da2546591a52cbb8d130258cac92f54458d3f10914689884a7621299890a9a5944ac3593b2d2544aa88b09d1e44851f4d4184404792d409f44ca14e44d54916d4f4968a282e88d9790c24992f21c3c83f10a2342f87709125447d7329e284599872be32c9993d1165483e8908e28889084d5552fa5ccaf91b53cc393f2762741061bca5a4213c4e97d0e2604b29793222aab09992da5749fa122a29c92f0378b899689a662668889ca921169e98a0f22a44a93f0de1f468d2b11a22c4c94113b14d0468991722a42eaceb5a5613e968cb0d14cd4515916444490a6a2b29e8d19412d6164c393327a32c59d2144c4845498a47d19)
(k 8 25 0x8896527624a4bc5655103066292e5bd4f4845aa5656c998a7b4e2eea493f1592421bcad9511dc12257cad94916a8d9352564fc90a0223696892b0e1974ac88890a361dc3f9512de524d39871468482b4cf96930e5f4a593b0d6624969532f21dc998b5484ae95b2924fd670548aca82544ae85691a46c3889c93f266a6a1258c08d504af95325eaa93f1211229c9651414941cc84a5a2ce99a9e2664853516a28d1f13328222cac92d2025a43b92b27623e928a30fe4d4a28969254453d1392664ec9f9652821aca98772be04719c309a72be1dccb93f0a65490127a29e9289c8c54bc8891b26a8984ad4514661c9e88f93e2e43591310e48519))))
(br 131
(br 85
(k 7 15 0x9ea4a24a4d45d837a32898b8aee28a4385da5a202244a88bd25a5b52f05ca6a2843a9530bb565270bb2aa4251f0bb15113a4890144432c5a92f17221253cbb14226aa285da2649c5450148424e464d126a2345542ec612a42ed0118a2844c92a07d2e46584896a2a23789098a132508a917622c9f)
(k 8 28 0xbd1722852d2ba50488854aea54c4ca8e29e9a8a3a7e0d69989ab0618a9e859c8d9713062e547266b58a3a1229e03c93e4b53711617a5494d14f4cc53d510b9093544870cb12c2a53d16a1262ed4114127a8c82854d4d5474846bc27c9e85c8a94d44c8a0ae226ac48912daa3849a7e04ec398305ea8e424424ae8b528226c8c9354844888cada18a9997b4dd130c518c20213e9a96a2a42f4990a9232a09092220974ccbb09554416a5e8971322844a85d14a2e4ba95915a2ecaa95d122424889330254934652d3444ccc54ec1323444b56d096ae2a88a10b54d462a8e226848de2321362d468a762345d888aaa23c4ecc50de4d52514f26a2d451d090f258c4c8a3a7e49451d3d0e62a23186b2668f85da4e02954f23e4887532c4e8a115213a898b91262642e4d10752d45e89b8a925a484a59511ac5445aa7616a2b5270b91964eca28834944cc5486f3152f))
(br 143
(br 132
(k 7 27 0x18321d2125a4e4a697f2d615c2e49f0932ac628a68b954c2ac8d8931b4998559461465986f0c51e4544990872fc244549962d413e658a9ad652c2988f0ce2ec8d8fe2a2688a68a68aca724845295646d27048a4e1d44f95528e48451c49d5d2e41c4cb26628c4b4b514b07712a122504bf19652d3913e54c9093325a3f89095528e5348d13f494db)
(br 140
(k 3 6 0x9e94d28e5ac9a91b)
(br 137
(k 7 19 0xc514734e9a86d9525945d5590fe5c4a689114f1224f4aa94b26e18c3f8a906f36d390db4cc4cd2f0bb19652cb398927e5fc9b92f54c49c9a9321474e44189f2d64bcb512749436c9b9533444dc568bb0f25b45e9990e24f4c68852e22455f)
(k 8 29 0x29e4cc5189d04855153c96a5e60c2aca92ca2b2b18991594f46726a494a695f13509ea7258ce19770fa3445652124a4d4468b6b3e978a321c0faa789916a4f84d417b2a43e9354843a8d12f2535552ca242aea9e4fca493d2be5b45181a2a7972969391322d54712f14753c6592554c1ac32c199210c608d4856b172a7855aa62d6bf85c92612a478b52364b8484914dc32cca8b92fe54c9e85727e4bc5188d26a484345470ee4cc5a85aa6e6d81acdb13231a3195911b1a25d88f0fa4d45184e4910fe5597f1394cc075302264a08528fe9c8b90fa2acdb12e23cb50488db17aafa4a17690851aa624a4e4598bd0872eca98b52b4282484bb97e344508a316623628c528972d46297317a242a39531bcb189691b36214cbf87d1322d4bb843a7218c999214ad27))))
(br 147
(k 8 24 0x10102b58d494244a52324249aa761bc46ccd93604ba424394910146cb293327a44c8c9092ec21c9e91922626d4703389c8762eca391b11b4653b0c664ca7af61092ec9b8990de53c3e8530e628c5b45f8760a34ec4b046ad89e8bb22c1ac4592f1af2ce51c8c976a9857c5c9664dcb38a50c62ec5f98b4ac2e4959422820ea4d9252d40b39222d43ba5e1c5132a612c9d9091092fc25e378b548407d2448c88b5648f02f55d29216491212544b288511a2545749d12e888848a512e19c478951a24c835a6a1354944c88b122294a90912224ac9a8472e45095626a4849f8c1a7254c60d2513966c46d4f26656ca492d30e25c2d53704cd392425a92f05aa36b194922250951023a262853d0d146446c8c97e226a38a39191f4db08892f2ac5487d2764648491b28e1e4c5)
(br 159
(k 6 16 0x26e2026d87728e25e958851524e4504b393526e899090a92ac9e93325a12e36ca091927a44c548d111e9289f)
(br 140
(k 4 8 0xb3a562e4bc8c52a213aa0953)
(br 75
(k 4 8 0x5fc92a76358c52724ac484b3)
(br 132
(k 3 3 0x2a2156af91b)
(br 151
(br 98
(k 5 20 0x29e494a889f0ce1bc931562843094d26a9083792504e4e850ada29e8883c8ee2a48d933)
(k 8 33 0x5440915543fa364cc4e9492daa78b902966595f2ea254399391662ed011262f45ca82071172a0a42344b0949266a28b530e26cae92d08088d2f28d8b69365bc4e54716d2e495815d0fe3e8a31365c8236aa8fa236a28c38ba2ccbd07d36cbe8cb2a62b52113a5344c94914a5b496832d2d344b39395453709ba9e1425a95f14a5744c96d1414ac999494d49e815128e4b5375a4d89752cea795d2c25242453d0d12749584e91a6345185553b25a5a4ae9471a2a08b926a04d8fa4e4c389d25a5043a9752cea795d48499a220a79725ccaf96d2764e45288f1665345689d5046589f1764b49e9332a404ed512a6404a5922134599394dc658a52d6694b08751422747d2662bab69492565342454526a2d457cd1152ac84aca3a6a26e548b6b2217e468548e228e489711a21364d46d871050a6a9b88511e4f5010aaa72c398b15f59c2ce9ca228984455d13d4d525))
(k 5 12 0x4b4276a89221fc5595928a13a8993916a2764d4bc92516a4e495967166908c5))))))))))
(br 93
(br 131
(br 67
(k 8 27 0x19c5f0fe2c2aa9432a447822649445a8aa093a20436d0122214522c8caa21131855d10a13a1164bd470fe908164a51162745c96728629e9088f2442e457d1323650c2ad4f11eb788c85ca424949f08f116464b39511722143f92123650c4f94726c14aa2897a7650c8c92511e28a51c9d9412325a51315f46c23c969454841112e54f25c44c9f45c53c488a52ea25c8c88515a4844689f47c47c12f634ab85934e25c2382f1025a44892117236d4112f0d6254ad8fe17cbd8c224a4796504791f11f36c61136a788b08b25ea1a4e0a4a222442e9591922b4a194505f36d2710a24e8c86da3e45ca38928ad10251c8891912e5c95534450ca2921055a4e29ea394514f4ed411672865f4aa9451fc49d1113b12757d2501da428b8558939b650c9291111f0fe53d210db6c436d69147514c18644a945c20caf93628ead89385b4ec57c9f4b509)
(k 8 25 0x15c27a40888a2651464849c7b5640d6969b61b68d893a42489772d64d426d4723e0ab49450caa9252ce44c910812b48d8244db2ce4cc3da3e09115255a42122254568810ba1543c84718a318488961b64ec672ee1b6a38242349b62ac4193a0914ec1a4db1dc23c9396a24217b484912261549fa2e0ae4da120ab11718d212e40b9494a922245c8f8b510a2742d4911191091094fcb689d28e55d5f44c08e848f225406c84a4227a2d42f92e06d93f2e4479561ac999470a907c1987912ab993e1522ac469271364d49081f0b52e449d730ce18c41a5e27627c25c952e60c66d84aa3661c8f84e9562e44ed2722609f2762acb3941514848a907f36c1b84faae22e488a0896a124648b9351524a84585344d5f25e11f27cb511f20ca5))
(br 95
(br 92
(k 7 17 0x11b24225c4b49f8a28a1a424891b45c9d848a5e13e242488a6156a885588a06eb38488c229445c45c50d3b29e5f4c19772be44d2724a84845ca5097484424912265648c92711a8f84f88126a1226d8ad2d41129388326a464a3)
(br 132
(k 7 30 0x5196916a5843194d49c88abe4b4b3821ca694f2ba57cdb2ce2cc568b51464b5432b64ac2b86728a24e29a6da7e24e4b8b486da5a5dcb097529a65cad98d16a234519792a2484a28a1a4a20c2b8c52aa222af94f2269d88fb1e24e1b628d2560c47c4fc771254ec9f09f8ee23e4bad62aa16a9c9692760b1a86ae95b49c66d1b1435144ed7925a60d17)
(br 90
(k 5 15 0x910de23c4594d0a25843489388b11e25c6d89d93e534b088ca02144812420810a2488fe11c49c75)
(k 8 31 0x4844048c9392424d49d0979492ae23c3688127411b1a4888770620ec6f11a1d423481081174ac8db0908de56421cdb2be1b6358690ee4588b99215a9d92219213a1dc9147c224a29210e222c4509d14c3240fc890a61743a8670ca10e2f92509147c274550821c44084e9160be47c3589110222cb48d21224787f18421c222274912563791919247c2293b0a6184790308ab06e1143387128a4bc870a610e8b85f1021fc26a57c8f2b445a2631424445cad2552706d95150c3193519259c338531023148f88f25c15620464a4e518b312127c13a928444ab28c464a0a8a1b6ab8a2a36117444ba8920d6a8855c4953c4447f13d1271bc5149d18a4953906293a8982054147c1fc1ac2c92b29e06c9d8a306f2ac4b8db49c4ed7907754427d2511755421d1f072272898a091124a47c8d2441dc10e8da4e0dea891f0dca5))))
(k 8 24 0x12e5a947043abe1dc4686b0f22044a84a92e24a1485ca4244c558b5424235330ab11e378a088717a5349c8ce08eab84cd132720874e52709f27427d3b16a1114f44eca793e1bc1a8594b42824f939222644c195d27653c969492368489c9430d258cb3a3e022a12a19892fa4049c93d0f22f68992d32e1728c827d432329d8a7a4e0d654a4220218344c2596b15661cba93b1131bc9f4fc09b10ea188f8d28488f9564448c9272024f44f53f10612c8992a1364244b83489b484b58c692a20c8f45c12e0f2ba86132e10eb38b3aee12eb1849545106a789d1522d4515090971663146f04aace8f89e9728b821d09122ac88f8572ae4ed130631024fc80a4e28c6d94a2da0b5294898ab0de09d5f2722a46285f04b26c53d1126a564c39732424ec338872a251d2f)))
(br 90
(br 103
(br 75
(k 6 18 0x8584897e24220c958aa88e2424f89a8d6242a38ad10b424b909117213e909522564d47d07328c485270bf274484518932862fc3f8ea2428c901)
(br 132
(k 7 22 0x2a507054a828984b17e49c54c49d5f1bc44c93840a9628854892a4eb088f8a0a4eac8838ae08f49d1712713c24e4094625a5144194f2be1f4a488b51c44ca39450fa18c5fa560722a42693928a5845d08fa822fd71048a3e4acc08a342c2448f8a2aaa58479085a5a4ec9982509a534a092b11727417ea6a4e9088981cd2728c44d4b28a24cd1)
(k 8 31 0x1124049f91b0e61743c84f89093a4ac5595514213a488938c605349d3f09f58c4d424435956bb880a3208f25e93b0e0f23324797523e4fc3198720c0de4e49785d0d6285272c65551712112254848919080a0e9a92b23e4989a8a946d131662b2458342a189391e57c8f835a164896b0ba5549695928a1f49a86316620c3b89f12659c9d9192fc06b2ad270ee41c9687327642caa8a914322c508931664646908f15c2361e56355c2569a8a293b0d64ad2d07725a624a1a4a04193e9088626a1dd1b0772cc27c630ab45c28448a1622e4ad1911322e42d3f08949c49c8b1190832641028b91659c938932fcb90ae88511e1fc7d2422b62ac3d8991529c8ad28c25629a9394b0ee27cac94f11b41c4d444a3224e9c91704f92744d1f1f4b3921152554968b30912564fc8d8ad13220c8c87511920e499272e424e4bc659171548c9750d64845492d23c24c6912124e4589d92750d47)))
(br 95
(k 8 29 0x8ba260911548f81228b92112e5bc96a8623cac852a3e3f9370fa5848082951b4bc36c8b90114689863256938a18ae22e44d191432329d85349f97528a25c8f92d4648089127c1dc9b897102484a791f25e49850c8f896a564894f0c25e49b8ad342514289210ea4642949ba021f4b8a160fe11f2449392526e17ca29a10348de4e93215442d3b09a22e1c85d2b20fc264939b60a542c9392d0aa1742b93b2b20e4478f218cc08418912044dd6109d29a9088f885a6e55c1f92627d0910111b5041642047d0e636c4c88f44c9388092742c289214d426e95849aaa45c4d44b51927c204ad12b0632b43113514445c9112b0fe8483a83b8752448c94503f25c30a1615a2324f93509718495a4228645c398772c628c4b89149cb9)
(k 8 26 0x23e2264884da4228c4b83f9022849b88994a4ec8093e4ac8d80fa26c9691f152838a513a4049f1124acaca3218c15f2264cc8c90107d4ec9b41c5286d91213a58ca182b25a0dc90a5e13c518690c2344ab04bcdb10947cac841ca3a3e9688fa6e18c505351362268c96112d2841d41d48ca3e908969194ec9f0c2224b902e56b2024fa2e0ab14a52c4e88b1ac8f93f0fa08b2725586f44c1ac9329e07d41d3509f05c4095909e1743987928e47828c9094f25e4044289d1321e45293b12126c9f15259855a1608491e0ea2044c87d212294db41c59a4e10936c9095925e44ccb)))
(br 77
(k 7 28 0x36c45c11d09107212a387327c325270cb29485864a7624c27c8b8832ac3149915121c5195222e27c4886b2ce284770972743145585e2cc13e839210da554428c910719c3a8771220dc178991565c81164f86d92e46c658992a43a90127224c41cad0205073241784b0ce4e480875142264459131262286592212e4e80196642c7f09e13e45c5593925a49c808751222745991e13e9788397a3443e86f)
(br 81
(br 103
(k 8 32 0x5041221553907d1e41e4b312a23c1f48b1324cc9297a1fc46888a16286405451451424cc929752be23d130488871bc3d92512a1148588d1122042995a9393523204898b2849a92549c4a95725e52c418814844e81848713225444952122272439960b313922c2452b0d622647c9a94346c4ad0b49cb397e0a69112b2214ad8954e485896a5617a908459522252729632c5f8ae27206f49c9695928a27c4a88b11a24c911a2284428a92ac50451c3e92528615c9789689131e514909252b22641988d1264397a52c9a9190912a4125444409352669395a1520f88313a4fc5584ad2724a24cb591926a5fa760e611a282564909612b64ecd99a106e4442752549c2f8932fc2743e9a223e256938932644e45710e10ea38a909f95a658938fe09d2fc4c8a944d0905fa121024d46d1a2284a395912a4b851492a1224ab08a112f484c5)
(br 84
(k 4 13 0x528a092d2e45588f1124d49793d18a264658bd)
(br 66
(k 2 2 0x648c5)
(br 150
(k 6 20 0x42450c26e2ba7611c8f98b0479112ac1bca6a160fc1568587907e52a4e48447d5107525c1d4931271fc49d3512f1cc4f895a3224e2e48c96b0ce27c8b2fc43947)
(k 8 33 0xc919623e24a8591113b1370ce25ccf9652ba5dc5551f42c3991314949c49d41127216a682249598114a25cb295542c4191f494122858959a10be4c88899250447d1b0e644c9309f92542d6b08927d090890da9c832456a121cc528fe5f84949ca4e5e9352322ae122286858939724ec4989d8ab4dc47c9f2725f89b92e26e6587314236d2109f82ba488de4945284e4a1a7e4d4528952ad271270fc89833aae24c24e4950b1094ec5594511226e9c8ee095a4e858a52728f84693527c4ec732fc508d12744245c90e22620244c29489a8a226bc9252862a249d3b0771228584ea3e286908938912e4bf4bc2160ae5286f23e4844597e59846a8e0424ab24422c9f0ab0fa2f43a83f42c44c9309115cbf28e21c508d112e4788481dc9d10b12527c8d91f0de164444c94243989312f4844c97e284c5)))))
(br 103
(k 8 23 0x21c2b4932f44ac15a8f92b52cb987f0d6848424a392f2864f48c9172cc8988e166af8ab0898ce6284599613a4249f0a38932f484845d135acac88b2762049112125c57c8493f23e5cc4948483588f90b554a28a78c5495211335649710a2ce4484683593e4cc2d9510fe4f54b25e0f6898a589628444c1ed1f244214ab0910a11749a88925e44c258c2175067485093422428388498728e6289089298a62c4b14220e488229561091a1554968820b68383385d0ac515191434946124c16c52c4384727a1cc2b85d2661fc672cc21c4f90722c11c4f4b193323e4649f89ea5a5a48492e12c9783595622c5991345cb9)
(k 8 28 0x18a23e528371324cc9b84708b1b644c44956284958670ee14a1452945587f2ca648730731dc9e9471170fe2251309f22e62890a1618a459960db20c8706b03148b2125049683da866d91b26659c8fa0e12c8b8438a10d22049b86b10a2248388b0dc3b8450c211645c42877244184932565c85284c9b64aca890b236484294ab4bc47cad0a7a422e42e95f2cc45c5c89511212c5691f18a4ac97a4e084a0e1fc2d8470d259c4988712e6d8ab16647822c5c8791261cc4393b27cbd)))))))
(br 158
(k 1 0 0x0)
(br 132
(br 93
(br 131
(br 144
(br 150
(k 7 17 0x22e23c36c5fd470ee2bcb583da460ee4f83b95654815294aaa1646189f2545ac409232d42a4c90a69525c813c871552d65c4b3ade2aa9187307130c4d89f0fe24625c3b1a752c13e4b94b1b6b1894a7ea1823ca90972b4558ce90a0b24a8b50579520a42ca525042b4c68a92225059109d324b7)
(k 8 29 0xa185c54722ed78ab3324941ed3313f60c538544628ab0ee1d5750a20c42c83d5045a88b94132d5524e0b72a453832c8fb1a54410969704a097516a2b44cda924e274479430ea13a2c8c31b6a682a5412521d4568a193a5e43c9255744fc949412e61d42e88d15a254710548b794b51c6595e12e8b88515650d4508514723e468752e41064e97924a6243b85351f5444d8bba4e408ad85ca8e2acc197d2ea64cd598111e564b7899a9e52c32c5c9675049394348c27c6d88712e51c555172f62ba5788f91a1dcc486da4e48c5054524a26c659220ab3065fc57a4645c439692c6634ba83a94b24e314a889d504999252e25f511))
(br 109
(k 8 21 0x10d27e27ea495528e2865ecc696f48c57d410772864a4478c515211e2da762768983b8d14944945494324e348948344694ec4ec4d0d144c29c610ee286b09992da50492a8a29e286a092311e27c9f92512757c2741857b2dca2892ae22865052907f07f49c244ab12910a5b84d13a68a5a28624e2be3fa5a0fe9188f2920a71fc5b1272dc48c9d18a44c1252544429649d7b2525345ec2e55111a52c9f95929a34493a862a288843a761dc4f94109d90e4b45289d93e5043b93f2462a491021c914ec4f8b763452448a3605b09e20c2688521c1f86713b23c3b89f2741125b8772d51f)
(br 137
(k 7 21 0x18314730cbb82c2bd8e29d8b4a2e2768d894a4611e665550612445c55f15f16e48ca58510b7514c496718a675b10912c2564a5891a8a55565161266d089285b8af514d116927e48ca58c50fe2dc2d5476445848104385b4943289b18a1fd8114713b57d410b7246b68a0a4e2be60cb196f0fe2dca094714149d11)
(br 90
(k 4 11 0x224348a88f225c9d8399a22ac5c84f9220d62b93f)
(br 74
(br 186
(k 7 21 0x6b46c11e38a462468688d06316c16d7b14316e21cbd8612be1c4b68a947c22e9991f1fc554515730cb5042d8525332443f9892da5ecafa9a08f0a947d3b1dc2369dad22461fca69411412be5ec6896e9382251f30656ca393b28607147d331170c2ca89997b48c4cc7506b0ce3b8449360feb48c195b23e5352705bb62b282dd7111220493839152868ce955292345454b4152918185414cc939652d23248698a11e25a314b4aaa50511)
(k 8 28 0x9688f89b2445b85b8fe51c5559f0579655eccf85111627c3447131e625230630fec08488d14cc4b41d5812042156104fd8d24e47ca1ab221ad8a8212d224a38712c2122869415345345ed2d184296a494718d5b491896b3a266b099f3224e8c51bd29227447d5530a246c696d54449ca394d296b484ec8716e8d84ed231592ac689552a216cb198f10e534b893f5148b92909d9234a4b193f2962f68689110247c48d490cc96e9989498a23656c6bd332de58ca59491334fc8f8915444a44ed1b246184b6a8615e21c4b848ae6276b495f49c2764cd45504504a293a0912a45bd4527e204c08d116e47c91826d7b4cc26694a861862052707b1862dc8b8a3a7e2048f9332862863f8b696ace0915543f9430926c46299f2925441fd1f22e4cd11))
(k 8 22 0x50414d2d306246a196923612d5ed2717b15e47c370578b72ad3315f1274b4b18af2d24cd6714551c12e348ea08fabe51d2d17b2dd7114d1455248889b2d2122928c525a46c9386914559d3b09f28e4584fc3f97718c18c4b94327eaf94709f0f69d8122bda76618145490fc27c5b94928e444a18ada4e5448dad22961514ed23514494565231164fc5a44693e2768887f16e9983d89b13e314751e48b92909119d0a92e229ace90d2445656914f6dc13d8f2b62ac2a49f4ec52c488c32be22c4fa5a05ed27244ad89b0b62b2aa90d4ec4917146c2dc7f0acaf6a18b194929e46ca092d1a2a29172521995141fd5113b50c649592c22044892715f524be8aea825bc50c86a962d22f6a28409222964f91f1431fd2d59c87))))))
(br 139
(br 95
(k 8 23 0x11f14516a59494a621c49093b0b63420e2959291124c49c852aaa28a32d232be13132d1b17b1fc57d6311b23e51498a9213a4c4a29b5282574948892345ca860fe11a8f92b2d24846593b2ca3b89c9310fe484505452360d23b9493145b43f89c98a898504c50911fc8d8772d22d50d15f07a5a40311c57b2d2ae89c98a2862d85c89d2ea90a2217f58d2d10d0912824c52d29e5344791327613aa18ad8fe48433ea196932223cba91309a2249098d07b4ad111492625849d92123650c53452aca348ae98a4a527)
(br 137
(k 8 23 0x14106f514b4865ac223c505330989962546196f122242628259362aa3b8b9053234ad8469564f89195310a6acb19470eec385b933122888659232729f8445212624cc2dd452a64a49f84f8a912226c9188f282115391fc28227d1f15f4acc39471614a48701a51f0b1a3e3d96d28230cb709f6cc47d4719216c5c8cb0852444d8664d596928232cb71dc262ba95f21d4d16913e14a5597b1361125a85b12221d0d165266282b48b549c314bd9552d24cd3b)
(k 8 29 0x1fc8904ba665ec4cca50e68f84b93e29eb4825d0d69c0fe4cc970c22a49392210e558cf89148c1fc0ed2329c48c5ed1f14e348b4a222920fe8f8ee0fe23e4485b8762d88f0611222563884cd412921e4bd84b9228f8a7ac21a447cd16340911bd4f06f5ec3f88308358c478515312723154904baea8f93b10d2564f8b4a8613149d5f0cf94f4c450c972d219694865a56434548772768d85394112e5841d94f1a2152489692be112a18afa8a23e514549614ac13c070bd84b32c9f2556727e152262534b7282584b48970a0aba68499a8617b50d231632d659cbe95327e23cbb88729e504539231364a42b98b28e1dc48d111754b498aaa13a5e4274b710e2465398d15232c9db2e08f8f6504b720c30c919612b61c4558cb0792545489d276628419291522466293b31a50545056d5d2eaa18b749d21)))
(br 143
(br 95
(k 8 28 0x13b24e6ec3886f0870ee23ccf9712f65b411e6d895544bb82b0a62763d82795648846b2632c1dc3788f1061cc3c8812ce254a309110e4b8d88a32f64f82d85ecdb1569389729a2ccaf99709e4fc4fa8603094a564a590e2bc418ad1561bc631432f62ba9387722646ca592b07b58c575672fa55496a4211a50ccf859d3b0f6908289462acbdad60732565d4aa92d0f2908a893e0e2558ad11211a5c8399461462a89d95e1b6b68ce2a20872bc528c25b4a183f09110e8884385210e3485ec71077166468f60f62281dc3d98a2d8bd8aa1225c84ac870b63786d844498af64848717d46c52d9f14d57c94a4e09127ca351c1a71463d95f0c69396a12750caf91323608746c9515f2b4b18a316a25c7f0b508d2be3b8cb18a50d23)
(br 91
(br 149
(k 7 21 0x2be524c896319d564224999a252ca994f242624d484cd5122252c3252118a28c5a8a18a32249faaa13a988ce8a32f6b28a0a1a12a28c6d96b296b685193321a2bea19216dc51c9897f27e6dca5a521469c843929112294b696529657c25cb513a28d1b)
(br 182
(k 7 20 0x2a4519530c625c2a48718a27c248ab0a90832d4468ee0c25797b0a34442d457996102152989110923484388f0d24e84a47f19619c9683f8c22a4bd8af15f1c41fc5f1565343489d2541fc619921531863f92903f95e5ccdb1632ac49d8d12e274a38b524628c5b)
(k 8 27 0x5041cc2ba4698f15a0fe388af81e95d1042690e0e221c8f1021541c4a51294c5411791a44f9520d21dc4384d13e266528923142344092d2466bc9286f12e2ac2a4770d221c9d05288d504a30ab0989525544e92918aa09957144845490a13e2943489d2d416a2344f86313a27e29631a6625c114a30a911a28c228c52521544f85d1441c40fd4d21a2a4468452224a8888a3106524a786f2aa2d4ab04d5ec294cb032c6d9132fe44411b1a3f99328e50c3b97b21d4110a1a4890a912a2824e84b15f27c558a30aa214349920712543088f15627c4686f0ee224648b50e628cd10f20fe12a5cc0f85f2f62244191b18c4842d121144485290851521245289d35eaf8138f22425a8a0a262423b852a8e28c2a44286912a2949485484a94a3f8af88e0fe43847a4212a4183f89528c2045a88d1bcdb1292865d4ac86712953ccf9470ee91857c690ee28cab0a527c7b)))
(br 79
(k 8 23 0xa589736214a998b90961722443993f28c22425cc931428c6f11110e23c2586f146558b588f27e314558409463b85196a2860aaa7651ac611c2e5332f64fd770871461fcb593327e0c6a5b4e1122e43b8ce18d2662d4a192e1224398609730c504c5050d4d5053b2f64b52114b146484a908744c2443263baee2d45dca32666d81fd4b25624433848a765bc9f9630474cc46821d5f252689210a52d43149518630e146af96f0914ccbb96325c4a4a69632be37ace152314a188d0468ce3fa460c528c268552da2bc688b90f21c4a180e2a596354451838a8648821c97204484519521461c45c8530aa2a4672462d547)
(k 8 25 0x558478fe0db1fc468ab2544289d03090e46cbe8558a924e46c57c750666d8cb2d648c4692214b2a25ec158532444195f04e064268332d63149186711aa38488951661dc3191b27e5ac214db3324ac54c9494d2624fc3196b2a236d550a3a96b38a3a5a1223aa4210632c2d83b8a6528b68c687f24e53449d470a567c5e4ad19f31a14caeada24e1583893a0ee909222426285b30c09cbb86b19646c1b8a51869982449508a19c3b98909a4a45689d0ea1a43c85b2da48430c8d88d13a534a38872422b4a9a4e3145992e07710e2944b93318a619230912ac5b4db196378a896b07f234c38970972acb9))))
(br 79
(k 2 3 0x32ca492d)
(br 101
(k 2 2 0x224a7)
(br 149
(k 6 17 0x51c88a4a63ca095327615536c5589707e2ce319431461ec4385b06343422d112fc2be18c4b9212869296e2624292d)
(br 153
(k 5 17 0x1232bc3d92128e21a262919b654cac94127257c9d8a322225ca1925)
(br 157
(k 5 18 0x11b2fc29c91a1a0d6af95b2c25042457b14316c494a31434b52712355498913242236a294f)
(br 152
(k 7 22 0x46c13a889b110a4a45a8cda5a4941dd4d07b286619530af2363249f8b544c21c2d51318a4a44e8c92465b8888cda4644d4b0a489d28656cbe951296a695327e5cc948ab222b185aa8e1b644c5b0489b64b88d91128c51d2149c46d45)
(k 8 27 0x898a889c9b650416cb710d2acaf292226628b349ca29550b750c09b15ea494143410d18a5d4bc94b33e56caf2deaea265545a92528a51d230bf226122a08a3a4a54c3d9431131562cc329432145190e0a3a9221aa697b1662fa9c88697e50492a4e50c5a95528aa785049c95e5249295528a5346d8a4a8e28cb885790e47829229a86a8e939392e6504aa96b2e25149492e21a0d15351b14713a184bf2e6246aa8535274945255328251428d2929c49cb389fa4a5d4b595528a46ca8a421b62fcb48971466844395311e246a798d2c651c50d391232dea49753162bc928b318a88812a0b6a088150c488bd8ea444d895949cc68af28a4852d1712260a0b16ae9610d2564b795b29e52c9294707728ca893929225c5f9231253145a8a749c96891a862155f))))))))))
(br 87
(br 131
(br 170
(k 8 25 0x20906594a982896a33c9d95910e2524c8590951a45284aa2211a2144c8c331232c5a8ea222079544948752da2d41e882164ad0888f2a499914e13f26e072e0aa2322b798d29a2461e9a904296a3a8970c230c2c92211a13e33c8895926d790255210c219c5a8631e4c38830fe1a48991116e66453ac223612a908c316e314ac84ca26a0831a3595127e1fc9993e20ca98a891b2a64fca59332b24ec91839132568690ad2345049091b35252cb704cc3693e29d2106a044a693b2a606a5b8a511a44c1e8ad5e45043106a4b0a825b88b11e1745289907e0a45393b10e33c628c20611042b40e89f5e443895244a90a58832f21844396e16eba842ab229cab8670ea244d1)
(br 163
(k 8 26 0x30613aa588707946c3e8850a92342dc4b1221d41648d89f0ee5ec418488d63449999e1529d854ab60469224fcad84b10a368770ce48c3a89f21a25c4793610e528949212f6524a791f14e55cc18872824dc9185b0d146c8695b0ea4ec4892a15a458a592524644c991290ea4ec27c9119e164a68279a20f44b8992d433c538b392616e5454b12126c2a55b1161d44a56d085164b905c8b22743b838916434528499520a922c4393e2543485c8c2444c5)
(k 8 24 0x9193b069242a695d1495445388f86b26e524ad8490b2a0854a4a25a544929212da4dca08b94444c85b82ca9a2944b493a5222c5a8b915d30c5049915321c4b53b08d0b267826c9d2a2888358d12429282743595152c9495b276152544b394922255c91a6616e928359364f8615fc2462baaca4e4b4929790fa13e4d88f1063a8368909526288989fabab284a83fab231452d4110e868909232da4b4ad9291215442a54126630c4b8595141364ec9189929624cad1272ce4fc9193321a5145fd215444848891b25a48c4d8a910a30c938720cb5449517f13689848454afe22293b5212eb28610ea4888d9331491495349084a23e5244d0aea4244d3704d4b421c908952f617452852a2630c969a11844b5110a89228683084d4944dc8fada1215349b8a8a82254898912965b44855d2f2444ad15d16d2429691b24a4352904b9364ec2e4cf1a230c378ea0da494618b72b21529d91131571)))
(br 143
(br 84
(br 103
(k 7 22 0x44c2a28d8aba96438790720d64f83893a2d6c68a091a0b61884fa6656843a7204395aaa92d0e295885016c6724c958632661ccc501eaa2488598ee0ee15a1741849121c52cb71661cc4288d2e4214489560a61a455899071244cb)
(br 89
(k 3 4 0x14706b24c6d88d)
(k 8 30 0x14d2dd390d22144c88d1046287711e4941069c8cb4c49084cc9882329615cbf9594844c8872be0b69192529a020906a094b27e4cca696546c9d93708d88d92e2088514a23c988991269c83388332c4acdb0830d61e4468db31a2ca5bb52aa8174988820441887909932c9f0950ee23c2904b1962dc958352a618493832c4d24e4dcae9292629691b0cb5347112104e455d832f641ae261ca883152c20d3f24e48c8981c48346c1b55f11b24227c6b29a08352c8f0a088216e388512546d93b132a381c451d21262418db10e07132c9f5e41c44c455c658e227d291291e4d08b8af249c99852c2996e908a085214b2dc8d92b2a64c42285d24623c49aa21961c83893a0a6468318624ec4c95a0c212608725cad256388388e61dc185130fe0e24f92307f21427cdb0712ac1348d2e42ac09354c872761268d8832d648c4f94d1565c8951322145284f8722ee29830a8e23c0dc7724e23491)))
(br 104
(k 8 25 0x4cc618db1391dc2b89d823d3b2525691b0de684a98db49c49c710ce0a336c4891b51c1c4535570db0de24c6798d27649c869532465c4a385d146488938f224ea4aa205cabe444258ad09132c619773063f92327c49c4398d26636c6793912648ca3a5a17f4b4389294ac57c9b89f2b255c4394b5545442b45344292d1b654d572ea564349651594ac4ac4b2225249505449505ab88a32be51c678871e41e44d0ad0e427e4a86f09a544919371964ac4b93e23c24c590a3126544959270d225c478bc95a5a82c88f10e12c5694a1561fc4f9491260fe429252e4b7)
(br 91
(k 8 27 0x12b10e4dc5689f25a296949272fa09724e0f557574495112ea134252aa8c212a1043895d2be0f45687209a868889290726845a9812b255443aca11a4456d09d5242b53904ad47382256889732962d452923266aa8aa8fe1843890d5440da0b2428731570f5552ba0c29682b55d1c41b56d08709c24c7f0851dc6d81b63e94925a28c6d27c2ac8d2e451ca8a9a28e29a90892a22cc84845592e52c8982e8fe0da468251461844992d5041f42352b12618c4f9211b649ca3a6224218469)
(br 150
(k 5 15 0x4ac3c88f2522ac2e4a319e2b4c085c8af8cb26e4fc309530b64e4912aa24c7f0734cc91921)
(br 92
(k 8 26 0x2a217eaf91324221cbfaaa2b452c93336214309531fc4b8a58e211a9d825d511265b435855c6b2a23f8b5aa6c681ea8e14719ea888d1321d51b09f0ba2b49291128e0ac1b46708d25c498850c2031a3654cab95527e4c4b687f222ae9252961263a9132444854d5c413eaf9461b65cc9987f19e0ce36d8749c12357cdb2a64dc90833957266bb91306f21c27c9702b0ce24cb6a9a2aa519272ac25c55cab4ac52c55c5ad4b2264fc999292a62d69d8438deaa95d06324c91851a8e07a2582ac850ac25c6109346cc5)
(br 60
(k 7 28 0x4fd5d3360d652c5a8a599621c6791315f46d392660c69d8938bfa229283585b2daa38aeae21552b44891a4a46442c8a3a4a908399212222152b1111517046117129248446b521271fc46a1a157326624c0975094a8e8d96f0de4fc99820ab257c9d9255544ad4924620cbe89d129276ae8a4ada292b28a521a4e4c504453b1964dcc8815a4ea769097f18a24a9495757451d650fe2429f8a893e2a2ba8abada4cc4950d12a4ac71)
(br 98
(k 1 0 0x0)
(br 52
(k 6 16 0x4c4b88db57c4ed2713111aa38390b2932234c68b512a13c1caaa27249d0d1712aa88898a424ac234cf1312cc21ccb)
(br 72
(k 8 26 0x4390d1844f80e261aa24292b28e2fc558990712945349715a2de5a92717125651c5a8a8aaa088938ea33c1fc9d07f4942664a86d8be87746c8989f14a24c5349fad6444545231fc928cf1469c8b884fa1a4e432c611272947549d1712fc544cf15a51c57d252565554b1252824ec4f9392420369964c5512464e4ad19f4fc2361fd3949c6349b985352644bf95529a4949c85fa4e4fc67b1233e3a8cf8720bf18659c4f8fe5549f8cf28eab83889f2461f46796f06132ca583909d55c32c755b451aba08f0770772945597e6193f24624c49ccf06332c2ce484a59470b23889d17e494b588f0fe2a29f8a30ba568a9aaa4ac1fc9f11c36c9c96b2a655c9b9252aa1d45a92308717e4dc938fe1b62944a9731272d49595624c4f9470b587d1465555d22632ccf5ec0cf20c9593a5bc2f87510a25c938a895a1f48d)
(k 6 15 0x17e0ce6d8254a39414e5270cb16a4f8658a399e3883892707a4e45a9491254c44a95511e274ad07f2d65c4358cf0b62745984b12651c274711d45052b0bf0bf4ac8d))))))))))
(br 137
(br 103
(k 8 21 0x18a13953c24d2b13a32c3596e13a1b8770ab15c2dc5693616e518339320ce3a8339221964ac8706727e4f8b38c51264444d92526246cb595f5bc4c49d94b09b0b713d2525216e3452b14548409e4da660d21e4b513e0851b42c871314136af93212611c9f87916e2344f9330ee54a8e0a39361c4a08de13627e1b8a324cac92b0470de1f45685710e4682e454a8a2e8554ad2dc4e44ad4b09f505290b94442e48889d0d24e43896d2ba1e4c54dc1ac958870e61fc5589893624a6289285b95954c959114e4b38988d143527)
(k 8 30 0xc22743b96557436d47077030ad65649194722254c9d8d14ac2fd6d3024c4a695f2825743f825529256444a095a2e2444a0921342274911472aa52c994dc398888949a29c8318ad24657cae8ab27e4cca09361d454c9c89c8abaa65a5831b64cc4e495a224849b89b9394a4a08ab98f2be1c428cb75342a66192910e17e6d8ad2642acb90b70f2534618a08872643a8950618ce4884591e08e5c82d91a28c36ca088f26d47094937574a089d12269c9f94b32a2ba4c95f26209d4e56515616e5aa4618351cc549c2ac8306b12913ca096d3060ec958a6a724f89389385b262568cb28a11c1ac9f12226c6288f21a20ca9))
(br 84
(k 7 23 0x9b99e49d1b13751c3c8bd9664cc4a80b746d551475142dd254dc9694d14d4c4c68ab4842369b9251569f816e9188725a9bace16b4dd5911e1266285f4a094b2f64e4b696516657ccf171494b39531565649d92d4ac48caf95327e26c4593b1322445299616e48d0d0b936c4f883)
(br 79
(k 3 6 0x3c86b256444928b9)
(br 145
(k 7 29 0x1312762ac8d88f09d0910489314e4991262acac88d0612e4908235555142ac4f11b51c2b47113927693a6e1cc4184ec3991a55caf9292729597e5d4b283f8714b42ac9b12b31422228e908d11e45c94124e1c448545156594ba9311b64b44196e16a2fcaa941175564958b74341222b4888712565fca795928e20c3aabe3144da4a0aba1a5646289d266544ae87f12a4449d8ab27e594a096749c9094f2924ac9c95524a5154b)
(k 8 28 0x12b10eaa88d0e22e2a28c52be534a0856835871166314ada8e2d4b914f2642a256a7627630c914dc948a09371a2314aaa6216e264319292763453912b59418f51cae8a72ae294988991224ed372be36c9c8ad49418c289361268687515f09d4c45f451c38931434b489b1462e49117f52c4c4ad2e615a9b8a696e2be889412564a527121090a761fc2c84d8ea28c4e8b5132524555412be9b89096e19c222aaa724a42a29b8b728e1bc9fa9a16e2452505c8ea4e4c50aaa524e4c29510794443489d1325f4489412da1c52b0a0a62b284fc32c673269594f31a56c3797326612252d37276524cf862a4a26e9c95f07aa2853d452224ecae89b2ca534af85b946ba8baa1a2562644893b0de5049491149ccf07906f24483)))))))
(br 84
(br 103
(br 86
(k 8 26 0x48421c4081a5212ea1b8470525ec9f88d09d14c14f21c3992e1ecbd93f11a204b947c51d3b03492e8b907187049aa20941c52924a26c4e8c5a769083106b1a4baa3610224c9111f44c13c49ca89729983484d2c246c9c8891e408f2052104d224948792d428224e9293f0f25449c96e23c4d8910b548483ab225a204438310e21e41ad312263f816c8d13223c4d94f25610e4984713b4dc4cc7f2cc24c21d1f28c11b5552121649426ca325644c26e8d8d612e8b883912026a424989114b2248988113217c5189f47ccb)
(br 60
(k 5 14 0x22424c448ce194358308e618a3b92d08f966478959020d25a825d2b32c4f89b)
(br 46
(k 7 24 0x932e41dc4f92e17c448a711e0fe4d8a3a5a23e1228d90b20e44c2988f1ac495270d20ce1268d89f21c45841c9d91707b51cd09274848988b31a1dc9496509a1a44096a22647c38ab216a27c4492d2b29c81b4b92161fcb709701b9724988111a2164484096a14c2f8690c522c42ca713e45c89a5626244d0d08990e46c9690b11a204308910672dca3113039244cb)
(k 8 30 0x9b1ac2424884849311a5c85f0d28f91309627e3f8a3a2e0968584593f4e451d2703886124c6586d0d22351b11f08f8cb5446290b24e909134ac244a304986b12ca788d0d21c48590724e1fc3989712243842c8d81ea3e41c9297223c58ccb0c259444830a261729584290e122ac89d0d228c810a31124cc9396e2cc52c25c16c52c8724c8391746c2e4498f604752c4b0b949c16d3f11f18c4c85c9162764ac5f0894e449c3709729c3488f1272ac42c11d212cc658082a3a4244c839590be23c4c9390665a8555212962244792d2729988b8fe11f12641c899721724593327c27c8b91b20e49c46d132663981cd1b12e22c4f8ab0c21c4168498ca1a40ca224b532c25ca713221c3688d24423e3989128c67))))
(br 131
(k 8 25 0x2099236c418852261569396312524245ca725214e9186d88f24c2448b0db21c1dcbf93e0b52442aca509e1743c89510e58d1f0a704093e21cdb31a5fc899672e41726d93b51c1929389b23e2465c8e604f94e1ad212b225425c8f89f3249d9272ce1e489a662422e44a95a03529ca395f0a79b69d87f0ee59c3590d23e8d83488d8f20e646c4fca594f60c5382d8850ee584c948446c9515623e6d89694a0e64f824c94a424cca58ab09e5c91312911b5049b87710a4b4870a8a3e2a26490d2c24a46d885236485272dc0ab871325412ac16d332a2484268b90e61a48d88b10a12e4992928a58ca398a0b725c26c7315721a254a786b23e6484b95a0c23251b09096e4dcae94525a504a8899112bf86494a27c1ec498770fe18c9191323636c9111612e12e9091b07a1a44598a0b61a8bc8ad09136c4b89f29ccb)
(br 69
(k 5 14 0x2d4648429465389f1565944b4db18a19227ccb2b252c89893)
(br 98
(k 6 18 0x1463f93355ca39170ce4dd1f0872ac2685192632c28c3985594a2cc6d8399264b8438690c247843a4e2429191b)
(br 139
(k 7 16 0x10e57c4f2dc4787f15604f28621465ace2dcc907f2e49b816e96a621dc324cb2aa29e9b98d25290850521099a422f2a6890b024c49c9411224ba3e1065a84b8b727c0fe49c5684d21651c9596e324a289b1964ec2da2609f44c5e52d26e50c44ca199612e27c65a3e23644c9c95528627d830899962244f96d2722ae969292ca2e8a38912721cc3f8c92542865b8f24353f)
(br 143
(br 101
(k 6 21 0x20d2125a12e988908961063084ba3612e4a898a564e4a09511122565289f2dc2b24b88e12e9b8bf8ce244244a3)
(br 72
(k 2 2 0x3b889)
(br 100
(k 5 12 0x518a592108315a23c870871744853f04190e8d83892a24e8983b9465b8a5)
(br 85
(k 5 20 0xbc4494d11a4dc9c8530ca518692662744b89506749c5288f166264144b5)
(br 67
(k 7 24 0x2a65fc2888d5c4ce8771b416cdb0d24a41ec5311b57c224a89312425ec468770d2434b29290e641801f16d7b0e6418b329e3081a41cc6146c250ce8b308305e8592e1b8308730be2e2148370a60bcc689625a50ca097b23614c4488d16653c7f18d14d49c36c7f2969c8a58368930ba2cc428775c43f94627c4c88f)
(k 8 26 0x1ccdb1265c92303589d0f20d6235292b4205472720ce6d846a2610d54c0fc0d28da52468551b64183f90a10d54c5986324c25c18c258e25280f2398510c24186728c2822342990651c4092712e07e5687b12619c89028c4293352c8324618c4e86b2fe1ec499370ce11a4b88927c4fc2b42094b2bea988106a12c8d92716614433861272544a089f0f410a8d8368a525c998db1122341fc3d93e49c0fc908939134a44088d2b41fca32e424225c69254b705310b2d4af9270c624c9583f97251c3d83d0411a44a83396613e5292312e3b82dc9881112a2f2349912824a41488955420d3913f51c1ccad0ce24c3b92716628c8f08f1729d899))))))
(k 7 28 0x1332362be5189685dd392a64a4a09232e651c9f86b11228c2147314a12a9696e2e42e49108594eaf89895a938d092622648c5992913226ca38ab12228c8f0a716f4b45589910636c519332fe57c9f92e10b57d3b0ad0a715a36c5592b49c9d9132be2444188f2d41fc1a51b32c44c9f)))))))
(br 147
(br 134
(k 6 14 0x8f9130d12264492322e41c5b89597e3226d42883c94b2c26887215929c488bf2924c42502a8d221436c890f2144a48991346d54d09c9a247d2911f05fa764892325641d51)
(k 8 23 0x594102ba8a5a8250c52898a7215648a3e26251d2313928e2b4a709d45c1441864ecad5044282b4731565b4539a25841f54706726c03d2748114951c69051c4d932129c90ad5453104c88128e678a71d451c98a422862761468f95a5fc8b85fa2636cb911b10a1dc524970f618c6888fa26296b298f0852ac1dcdb0989324589b0db29c51c9c95b4ec5646da5a242362989491a49153436c618ab16e4848988f41c19e4885f8d229c5943f16e31a594539131591592fc538513422644b8cf274b49020e42ac8987914a36c5b9a22161224fcc795351c5b8ab1dc44c2451f4e444c16ca311e1dc3c8db1d42242fccf13458c4c57d2b61e49b93b322684538b92e6134b4a425842dc6d91341d250cf0972dca591b27212e5f8771494c4899170cf16ea09212c25452b))
(br 133
(k 8 27 0x45c8985192d50c2fc265310bf87e264989432ae4b4af95305328c319022623984ba2e8f85111f3445b446cab8d12b48ba6e061a3e58c479651964ec96827a7e1bc4483f94a1ec0ac9309925c8b97e26c559570e648844d1726e42875056a360cb0ce23c8da3e1ec2a24ed1f13a908b731a5c43592915a4b89f8e623653cab9172424589091f1d41024b8a88754843b86904a2dc2688b2523445d08b28a13c7908544c51444c9b8fa5199e1550a8a625d44497e4b44788ba864b92924626e928a3aae08325d5916e10650c851b653855c9489911250c6d93b0a32fc9728e49453c8b1574dc28cd10e645d2b)
(br 91
(k 8 27 0x11711f2fc1cc3ba0e2149c85d1b62668981fd4b2723c9290970c41123f8a251c24a294b687710a838ab25a564a193127247c479170b229c5689b26e1e4d10afa664a44d8ab0a24dc54d392621dc6894748c52c9087715629c5293909e21425c6b1b61e49294526e48c89a560cf534aa94724657c8b8d12ca1f4082399125143c8339361a245c8309d2724dca389b0b636ca70a7214344949170f22741894a15a2249746c266428811b60fe3c89b23e4f827c9307f2144b8671061542084929254433c810854b410a3e8933025444b8be12947ca09510a246c9084117e4ac7714e2721cca094b25a1b4278428a212c188932c254447c4e9374ac24c8112e126339122720a23988514a204678f226ca3)
(k 8 32 0x11727204e48b48cbf0b63f9674fca587b0d603569c89ba9661891a2e15a4b97e53c3c8fe2caba9212e655c42a362429595315617e4f93b26603e07f25c8d95f2f619c959392fc9189984b8771fc9f27654d1f0bf09914e1ec4987908145c948511a2077274a88a7244338751fc29d2b2a62ac22c9f5b427c3984f92e24653a0e51c24627e4597e2ad590a994b0ab2365fc65a86236af883a4a524868aaa464c424427d3f47c47d391163f82da564ec9994736c27e6d84794330252c4b94d0754c4b991b17b4ec928771261a429d514849c95926c46c5f90d1574c4c09492ca54cb395925a45c9299e19e41c998670c62b49594727226641c8f93e898b194b1062b4bb97b15636ca993b28e4ac8d8a711b33ca3)))))))
(br 131
(br 87
(k 7 19 0x1210b7504514d109e0dc4884aa6614c538a59160a54ed2705ea9e2963b8a2a7623453894a422fe1384f12122c4847507928a9394748c20c1999b29e3449988b44c3442788b63c10e4a8771130a54645695516e2f4a090614a628a715d344c30c328e4d49389127618653c9d92e12ca5a7e2ce10ea59272261d4b9)
(k 8 23 0xd25a4a91861a2494910911dc998548fe0be10e8f8869861fc5e885254244468a90da4ccb48528a9254c1a8e09730c938d159c254a58db2664d43b8ab8db0d2244298d12668f93a232294b501193a2342e8570fe32ca591f14a2b53f09d48428a254a590e0dc5a87726c0ee2943488b21c228ad04526c4886d90a14cb39331a212e618b527e5c8438318350418fe2c88d12d2a49390d36c9094e14a07f152b39291a2404a0a9e1dc538b5266494c193f143485170db1452e49387318626c8682793a4852303ba7627490a2612a27421c274b389521a22493986968cb13347ca587f12d2a4504a889d0924cc409012941046885129a4b4a596a1332151311f08232d210a92f4b7))
(br 95
(br 109
(k 7 19 0x44c9d30e2949493924a2d41312750124253890a8e4d45c94308f96a8c848a5a0a8922978792264e490a222764b85a81dd0d2224893b048a224349a925112468489921ec4eca50649229686913b2e4a2847d414642e52949c4d4ae8971721fc22c8995e2cc52852a1a25a9288694e4048c8a8a8a48487)
(k 8 30 0x1bd2714e053853a824890e4643252123e2e49a92d1314446dd5d09d2cd2f1411ec5ac79080a4e464a292948c274489162322453f07914f2bc459312464fca696b43408712230a8259c6493528e4fcb594f0ae48c3c8b34ec27448a4a09695a2941984b12a1b47f14927430a204910f211424427467c7721ca68b214a468c913b29c2947f048a6245848a4a091324408da0f64b8809112b44a84e96610e0fc36a1a9381bc988eec4850421c9d49c4d069048a8a9384d2825744087150c1a4468ad2e450ccb0438fe5145393b312234570b9484484888573151702247f02b49134a48d2714a114268b31ec1f85745c28d2f14d4ec9083daa225e8c8379962329a85d490a3211c9f8b32ae49c5694313a53c3fa3e24e1ecb893b29e4a41c8472328096a15e2729793f0874ed13))
(br 91
(br 147
(k 7 19 0x1f0a525c23452ca51fc5383f9411041e59f0af24a294a09171a2198209695cc07e6189b1a25348b8bd0ee29d6d1011a234886a46282204a926212e30c4b4b394f47c3b8309522bc1dcd114e12e2faae0f220444d1128221468886aa213a6d9311bc2bc359411a22f43452d14e25aa88c905390a988359672a445c9ca86a281e4a19410de4d91315223e44c8090d22e1a49894a0ba538972d40cc224b509b344928770de29ca3)
(k 8 23 0xa28b39362887712e25425c514d12bc225410a295e2245194f2a4928a715d222618978d10f2524429012a25c4b48971461964d96a0452625048ca5e4348894a12a2265284a93a28c548690fc5344448c91f14461a8e15f144a292514e08355c999392961fc518972ca4d5311312941f8a6a9e30d3f0852722822d46890108e1bca59810f64e51314e08d44d3123230ca893f4a428c4d89792a29c1cd312f40da9c95117a514428ae9862bc55c539522be9290e0439331464bd1f28e5bc928a713636d191514352d1111023245a92511f2b450444caf2a4a28a314e4044da420314971fcaf8224538fe4384aa7e6186f25e2721fc888852f24fc6295d286434929411024c4a50c306b224b50988c32ba50c3886b10ab38528de484919652222549d12f2a517))
(br 61
(k 6 22 0x25421448d2d20210e8b8772e61728893117a1b6ab84289530ca705f51c358790379b6518439224ec2e44f088a864ec628bd4848991f)
(br 87
(k 8 27 0x12218c4d8a711a55c9894d4344b4889a24d44e86b09150412e6190e49425a86aba10d245391112764a4a0a0220234545048d114b4b90a5a821fcad95d0f253cb38912a452c4e96715f4c51312521ab989890d0914449a9290b31e45e8a51721b6a284ea4651c6f0404a294d29c9d82ca82202358a2a4e2ce9992220295850493a023889caba1392761d49113a26d1321a3149a841a5a03592252d5126a5152110d0a620c9195219643496a322a221a554a8a9e4ac8c94b1064ec3b8f20af8de3a8691721c4999572324d49694512a48ca89a2978ae893a1a5ac9d84352722653cb592b2624e54b2aa4a497888abe28e9688d18a4d430d5704b8d15442452711a55c9493118a4d496a821229283fa3225e998b90be922465210a092f18452cdb2a51f)
(k 8 30 0x4e98616653cae9252ce32a8684b51953453c6917f4a421d5736c57ca78b32522e8bd27623210a6da7e1b6a389da021214446353b19612e968a912148c5e8c50ce0c90ba13c972d61b45a8a910d44423888a422f44445ea463f831b3e15f5142385ea6258ccf90d24ac1826b0e0c990e234bface4846290621a3b88092328a0b950d214fc49c1fc9696930655495896ada4944689d27e4b8b515257d6f03b83f8bd66c659b733e5bc4689b1061964b8333664393f12b12e484b916a37a2e0d22cc1fd2112a3581861192a2741fd670ae314568aa8c5294358b30de3c810ea2a4e10e418af91a4a48888b96a09eae8db09b16a48d0d2562625492d242262a89352329780d8db08711c4b94652c8991f))))))))))
(k 1 0 0x0))))))))))),
(br 143
(br 99
(br 86
(br 137
(k 6 17 0x224aa88b24a558448ea4f44391d11a2723c90b02c916ac8bd08d45c334990b8a4a4e4ce93310b4f448917242112468bb10a2f4b9)
(br 93
(k 6 13 0x38843a161849c8910712341c4508b510e474aaab2286a487908d4941c4858b52e4204558870f28c8998792aa4fd17)
(br 142
(k 6 16 0x8b2244ccbc9552824acc291550c5e84491a2aa3c8e8a4a306595192b234c5e48582ac8950c41941266102698859224ac2244517a464a7)
(k 8 26 0x115122458952244551711a0dc1c55908a2d48c8938a08b2859250911150891d4858650ab2444a91608922c4511923442c370892d58104a9123c85551526442c9382e922114c28392da1e4215331714942824589506e27d1509295527621c509160dc2295d16ab482cab211646844a2e32a8c83a97a2a8928494318da194579324848586b0f22144184c86e52442cb510b0d32e209c9922e27c224830751062188a91a11e3584f8ae3048c9162445e97208b08d4f4b295132a4fc228812248c8a130a104a786512a2d41c89927249449d0b0f23080c8488892ca2084885a2d44c855aaa1a63c8a495549c9284688913e1143d8bd1541ac9c94927a5545a8850da1dca087b0ea2f42289ea1649cb905311a2e242c5a8653062143d87509c9383c92a35c8b8770412ac5b048aca2165a879464a701d53d42ccd))))
(br 96
(k 8 23 0x2822ba06c6998905e4f84f8520fc26432a3247424a4d55d2bc358871091a619c4287310645c298610d22a83482291a5084c92a2d42fc27d8949c27c4c8d311a1a4810b996a11e5048b90916caf8849061dca5892af22842353305b0a11d4429a62f25e83b9322324383ba264982a92711324c4c86708b27cc7894a322fc4e439075234ab07505b2bc3d94110209563c4189f1024c85797e1425e84185f0ee55850d0922e434a0a561554e55f24e0a624c2845b1562fc870812ba6244694112a27c8e92b15e24c298438c2a582289f4cc0ee4682288b284418468aa2248c8530ca15d2bc950b90a4254bf0d61425e88105513e55af23f89e844cb51a6264b994b0861fc3992327c8c8650a62f50b)
(br 102
(k 6 23 0x9a88d2326249789510e0871dc3f8a72ac4648508527c32838a7a14e1164f91e0e22a8428d72840ee4c8710d7215250a0a7a21c38a56126408498d611924cb513311a252928a716a5d84ca1610a2ad1d)
(br 94
(k 7 18 0x12b0ee13222c8497e5786508524c4184592a2045a84a89917526a4681910253848a1608529c9d92b27a5a48482f25e21c9a94116a2451d0b524224c2c8712ec45c4c90914e22c4391d09942ca10244bb4bc8b9892da22c8e90914e504ab)
(br 90
(k 8 24 0x3e4cc9d9432aa21c8a894a6a0bc2324088e95910a112348f64d4a727210b1ec4993e2163a83d84aa162e842c8149c225090bb26a4549388b2d6604269332260641793f12629c910a19231064cc7b24e60c2e90927e19c8c9172765c89a95e2ac318a10a193518c4182e4458af224488610ea5e4acaba1228592b22a49c4f9321220e65448990b24618c3a97635c5c85da2a122a1885a821550d75fc8b13e4c822d4312a578898990892443388b13e1d4ab0891162442e86b10e27c5d90613e5084889918471)
(br 93
(k 6 19 0x8481f90b29c8b85d1262aa2869296523a0e48588d27645c958a72da5081c48d0fe474858a722e4a84f8ab11a29c910a719c2e44884510e1acb28790aa454338c646424c3189128620d35)
(br 142
(k 3 4 0x9290b08f1124aca7)
(k 8 22 0x2242ac7f5749088721a24422caf14f18c9383ab122aa2a85391e08529d3d1712aa8584c8852161a48108493e4f42094310a49c6ba4a15614c1b8451161b44684d0c22047108d1ac5546b89f12222429c532564985586990b5548686b24a23c5d03a8d644c45c4ccc787f28648c750752349090b29c45c830a712524c8f10b08d20c9f8d311219c6d08d0e24881fc7b1222ba3890b2928485388f2aa50824c9987f0e644c23c8b24e2347508b11a3889aa760514d43a8da14f04a524a595d2761247507a284369270fe9284d43f8ea49c3da2a06c9f03483c8ea42c7b0e21128a92513f212494338790a26b86307b08a4ac154af234488ca08a2124f93510a20c8b87f1222e84bd5d2e61b48a835c7f27cb6886abe0ea4bc8aaf20751ec4d01ea2a1b44503f2149386994e46416c69a6a1a64949a915194174a09512320eeb282d90a498449390ca4aca08712ea4649a8912345cd0b264b9))))))))
(br 107
(br 102
(k 8 26 0x1512ccb284724a2564d4948652863f88330445c4f97218c0fe6094208514253cb31c42149123608524c9a91b2ae358468429725384285188a46c4086b14e4c85984294e1a81884caca4349a9210e26143c91d10e204750a708d14e214b913d494409560de284558a71545ac4f8772ae4bc8d8471161d41fca30aa2ac388a7254494ad07506124c3783513e204558791225d4538b29352648e93d094946328a11432b42a9622822c4488711324d43196a02928c338ad0aa4fc348810b12824983892259450ca11292543c84aa2e16a378a71170ee4ec538ad4942a29a879095304588a7142244a19191192d53307114647492a1e484bb)
(br 96
(k 8 29 0x6941141d48b92a50492851234148d28b2214d482f29220493844946165234598bb12645ca088532a494255555e40ee469720a32c4b50468ea45cad0999261f45a8890936943a85a95a8c84985691a458468929765085985791a4c89988b2fc1025a8998ea1444d4459132e620c1f926264928379660ea8493e23a1545d89514628453c4c8b30a245ca084aa1a2148d11655492b1e1172b4458b50aa27ca18a121c1423a8950950ea272948ba8468ea9e92b2825184f90605e1149592613e25446c991261283a8b6282264b122e2be44c918930fa27e8b851132504149250a30944946b2bc1b457a6a0fa20c8b8a11541420fcb5946438424a3126284998998720b69a8a1a4a11a278afa8221cbb0af0d616c850bc97215d264b110e5f89589a91a4244284a8ca494a088493e11a278a12cc7f)
(br 92
(br 56
(k 7 22 0x4ed150752769287f0b24cc8b8ab92b4fcac941141434544aaaea286908928ca4e450c8508522a664aeada1562b4358b317e9383aa321161f45783e9461142349f1172644bd331669a8a79430b21b4ca96d2821749c88d07522a4cccc9170931f43f8b30da2ed35075214849220239462ba57912434ac8bb05195ebb87d1352fc2659b0ad15c2659910a1324884c8d62cc2e8a10da27cb5)
(k 8 24 0xfe2885789313e4fc7524e0f6318488a723424c53a2e4ec2341784511645c9c8850d25088c88d24e086a192f27e44c4883d94218c1793b17ec784988d16a5581907524a0bcb688524e2e25a83fa3224c990a70992bcb302d94e0c6458bb0b32bc0c8d285e2ac9992f4d411a5994927a5442a9150f26945d84caf216cb10af122264508ab0912cc1fc5990a2d45d0bf22e2ec9988b14e24c5989f27628655a420538451642462c8b663c4c81943122aae81d23436949022d651d44c88d12224c428654642d42f11549c49d5509f484ad14913d13250d7908b1149d8af87f4e4ab91b26a4640cc2c4992cc1323f90609920d2707b1625ac9d84531e878a19192ac50c8c95a08319c8d88b14e9081748905e2ec558932ba14e5891911ca3))
(br 89
(k 5 24 0x1250f24243e8831152444a8389424a4bb0d215c5885d8d61623f9190ca4d4938a715627c42899)
(k 8 37 0x18f0b5464a32ea0ea109284810ba1a49986f1c44547f1511541ec5094e212498518b14d428c0c8712342a2509251e41543a93322a4d4539221269f8bf09a93b0ce0f611c3c93f27620d430ea2c4bb0ae07b0ea1dcbb1fc3086f12345c99844c712865583f8348e24985091a26a5392725444c9f058a260952ed432bc1a43b91908e1344089f22c15d50c9395f1021acb99512661844896a1fc3293524a4c8a19510a620c2fc9a9231ec8c88e946176b298903f5041191c4b52ac358a727e46c4c87913e22c4987f11a4385789921400b4b5224a49392b216422a4f4aa91253cae8372ca5b4229592921d4950320e4bb544428912361225787924a45c1c4224ab22c1c4a11191ac224a713e2824985196228229c9f98f12213c9d88722e4948791a13e938992b457c388a314e61c8d89f10a4fc458550ad49d21)))))
(br 95
(br 147
(k 8 24 0x3d82e4ab1592b56b2ee69c69cb10ad2641c5571821624e8ac95b4ac3f89593904595621c3d85e94e21a4c858a521acabaaa2aaa78b5aca272505831770452b5250458b54fc5887b1824eca092b475430670671c4ab8e657c4f88a88a9324ecb598d0a72d442863156282568bb91621a244531395942e52505396a2c45689f47460a6626a4acaaa360de42c8d881099454558c12724742747f17a10b0e4b12320d64545887f18c2645690e5985a97514f27e0ab0b52f4b2ad69c89fa8227e55d95554282aaa4a16a6155f1394a44093344c14c568274992c45049f1555e49088121a2768e86089d4cc4ed251552565c8998991ec13a4554124a4a4b30992f4d3)
(br 83
(k 8 24 0x1fc5e89913a2ac1f89f102256ae822c7b1022245c8b513a03e258910432ee4c8ab176a182445346c2d4ad18726ae3864c488b11d42185130616a4392915626519092a860f62c4532b64644c8ad1562168d822b06db82449910b2ee3d86b17646c4f8ad156b98298b11162f44384b2424a4aa91510b4d4559250691623f88ea562325db4e09f42c2d4569191022ac550852f45887f12209d2ee2e47f0d221c8c89f2722b43d9324185450b1332368c84711910c27535177156aface1724cc58aae059554654b109214c4898d0ce0b69c892ae20b64f85123a22c408588990a6244409192b456c3e91909919c349250aa1323a8792e21244288b2e42564c89f4a4d3)
(br 171
(k 8 28 0x15c019c7d4d49d12a4f91d17323c4898328616a448e215f2ba4e98325e23c8e9022bc224338831ec282419320ce50c4ca2613a2ec9491d25e57d790254731c4870872142da5583793e2bc4a98223a2742749913e244b695a13a26a2b44f8992b61069592508f4cc7125e8a819c692125643c89105a1ac428ad08a4542e94b10250c5786127216a4391d2cc5e85589d2c40d24e84e89f264594ad05a11c2b41a49d212564a093914415c811094a42742b95e13227c568ce13eaf84c9bb13a11c579292c4194429250ce5989a97a474d3)
(br 93
(k 6 18 0x8904eaee9a85d0f22cc42c9f1022bc568448c604a8ce1cc1f86f0c21e42688f15e438e226a5587f05aa868c84197213e998b1)
(br 179
(br 68
(k 7 21 0x6984c95a1723a84b16a0fc4a8470ae1a6588430e61625049f94f0ea5ec69906244264af0698ce23cb593e266558154c121c2ba5456b1a669c34c8f16546c5058906752cbd94f5cc19c458731622bc55abe26a26a4c8b10ae68ca495128227ca592f06734d0b)
(k 8 26 0x13f14f4d4599412764ac9c83b8bd08f2648e96b1fc13f4d45588b24a4e48e9412b25b4a795b1a6c188610e0e28d8e60ad1dc63173236c984fa66099a6a478d3282474c9a2a13a978b10b517a4d44083893e6242649a9621714242cc99116858858262164383f93523a55838a7626a1fc7513507f2cc85909116b68b98460e210642c9d18c52c2ba9aad64e49591b0ea21823669c831355ac5dd894fc929392e65b42cd3b3264ac99b0616a978608950e22045e8ad10a2447307f0c22cc5e8911552c4859090b14e42764ca3615a2f45895e698ce095a6a5242c4479a62828584ea1233869a722bc0ce4cd3922a0ce95897a362ba2cd55133424398feaf84ccb107f2acaa92b15e0ee4545893e2f44388e16227cb28b3132122ae98d2ea2bc244d318f2e4388594b12b44cc8529e0992c44f88716611c9796a10b1663f8ab1dd19))
(k 8 35 0x5530456cd3276bb84f8ae1724895f12a2f4309430a18fe34caf0bd2cc23cab16a27621c428950e62449a8254870832444f96a2f4308b30b328634c999731722248d8811fc478ab1c41a406f15a1dc952d4a796b0a656c27aee0fc138370ae2e4979330f223c5787f10a1325e88b1562cc630430e620c3184893227cb28d60892b42a92927e4ccd499b2e21bc958910664bc3881e44c95a4ac99aa209921d350d210e8784093e11e6981fc898ee34c948791d45593a2662669a94f25e44db702544c90e448d30992e44f9331568c818cb51163049a8730ce4cc698b90892bc5e8a18fe2765586b11c0c122495087274a7856a8228243c990872869a85697a1fc478d30992ccdb84fc8765c90850cb54a45c89f25e858b1))))))
(br 87
(br 105
(k 8 26 0x15a0848ea2568b83495b29c11c7d03aab6c1857122498b306718c10a538de2563b8498b32aa9d824ac699714e1a432aba214489391095549a93215744c3b8f60775544253d2acb90610b91552b49315619424ca32ae4d49e9091325e8598a746445c3a8890fe1f453b0a0a71122743c95a14c3b9290914d429d3d13d4e4c283aa321462652b1774545981f49d17a29c4c90ab889583ba2e2245692f08e172539421722b65393522e4844e97f30a464b10934742749f)
(k 8 24 0xee91aae45c4889e9262b461426a5992545c3a8599262eea886712a28429eab96d2828991a246a188b87b1fc4bd1912b2861dc9a8911661fc9494e2ae45c6b08d1172b48708995545c319620a09264bc710b32144ac7b0b307f26a3b83ba365184bc7f48c24d1d07b0fe2153d0a353c45c3b83b9661548d14f1575451301c89924c3b95a15f1c43f93523a4244d47b2ec28c4888b25e5dc2f8b529e2e44ca860fe2644848d08d1dc264b329c07f29ca31325897a2ce25455819c5588f59c5184c8ee4943d85511314c22d432363f83f8b608d48c1dc3f91ebb828cc390e9a84ac23c8759c5697724c43c5452b0774f41fd9723653c9d9291322b4b312326a166439130ce24cbb1132c423c5749e94115d4e450d3513e6341bda523a214958b323421cad0871ad5713529e44c9293b0ee4ac9fa2e12a05a4c87d2d653cd183ba2e6142c90d26a2f25184696613e254bb06b50c4d51d464c1))
(br 79
(br 102
(k 8 26 0x5dd351a625e8583aa322328684a83bacab38ae89c8bb1dc9f82cd5d4ac2baea0a31bc4723a2729e85986a29e2656b0aa1322553311919b21e9a91d2ca2769e84f12234c8f077156a083a90e17f3044c92914626a5d90f4940fa3b89524a3283b86715628c4390a11e21c5891610e146858992d41662c519122284264b924a1043b858a5627a0fc8e90a2d4a704394e26450853a4a2e45a93b01c96a8c95a0d61325690f29e1a6539392562548e87516a14e4190b0ad2c45049c89928c9481dd894d527)
(br 86
(k 5 17 0x5c8494d316a9d88d0e242c1a633ae232aab84f449d552ee55cc157c5584690b21c2d4b322a2c453899)
(br 105
(k 6 19 0x55c17c8907e19419c7509d5dc9788b0f616617ca312626a214a70852442145087520429c3e91d2764acaa88b13a284448750f620c238572c4204928a749c49c47a2a06e2c455)
(br 88
(k 5 12 0x479331132245d88995720c19c991422765989110b1f45c8a7)
(k 8 29 0x23cd183b04988f08e4fc948794d424c671560cc552be2ae9183ba2610e5985f0d602308e0ec8981106a0748f08955c2c869151124af86b0ba2ac4089112a4687f1422121dc11a4d44949a8b38fe3b8350ca5b43d9721a4848812be4c82846b0ca17ca088326a28c55820966438af84511c0874d4468a12e24ed251062acb695f154123234751664ec2892915628c3f8de1671442e47514b4ec5588715c458338952aa4a4b494910e474b50ab95f10f564b9850aba2e53d29222448c3725e5c4228afa825443789926a2ec868ca9a74744d54f116858408a10836d44e83396642c564a31136252730416a474c292f2ba1a4c493508e5ec4894155ca782e46f0ce13a848b51594a42248107e21c770671f4b681cc899091dc2f9561fc2ac8d0871720bc449090be53d5f157284710b324e2244c84988b24615c5f0e220cbb88f0c11dc49c6f05d96a438910fa8c8ab8b52162cca7)))))
(br 83
(br 105
(k 7 22 0x4d4245390ee4f4bf8891422744d42643aa7245c1a97226a5598d07523c2a84f49597242828c4c9221a4c2846899166429295c426515019aae86122a5c4751152356524222aa090b082154488669626143c95a019972b288d0f29282724f4752be1fc56c4c9125c86922e1912645888ba8228c23a560990fa2e2428792e416c9d09957c594a15cc264568458552c49089d2ac2158509d4a40f24989923d551021562b51d)
(br 71
(k 7 27 0x1f44d45510e2841fc4a85108e16c418b30de21c3e9410f64d4bb0755c41ed0b24a4544288907b2743348d0912644d48a8ab122106c6841a4a22c5889914624c3353910a5c8928811222e48a8851262645895a08d2c4650b307f1ed55)
(br 102
(k 6 20 0xb126a13516d2b0a3274c6895afe2cc438ca88d2141fc650794744a9250912d42c4471651162542393523a55821c472b42645a8b931a434599212524d451a162ea4741d4b515428cbb)
(br 89
(k 5 15 0x1391762148e93f2aa454bd2ca1765a89d1224642d8ab)
(br 153
(k 6 21 0x15f22e8c844a6a4fc5e81913a5d85d9422445581989d12214c5091a1424592708b10c4984d4bd30e5643491b1422449fa4221458899)
(k 8 30 0x14209513d42cbd28c28c671121765688590619448d1513d2723b86910b2c442c9924a0ad1421d4418792ec8d93f13217c3e8b10d24680f8248f62a842c7921417a2c4349650b62147f27e4942a8af91a5c89c955286424508b922a45828842955022a468a83f8aa2ecbd08515a5944490e0ca1c85b10c2ec4e48e94621c448690aa162298994d428c4a8550871351942a88512b57c7f22a9384d43a972095102518519722563e8568d60ea204830329461ecb10532ecbd0d208d2b4890bd23a4fc9392b172594348811124943a9422384689e8ad2e6459260b9b2a10c8b8a31ec22467102302568953364e816c9289510e2845887f13a4693513249cab143053053146448b90ee4fc5682b126859272d428c9109513d12a524b294325245c9c93f1225a8ab11a1e42d42d9724d519))))))
(k 5 16 0x10e166176859823348c94f0772342e8910771464ecb912910e2b84988728442c9915a1325888b)))))))
(br 107
(br 138
(k 8 30 0x2ec519124f52b574ac93b16627c2864ecab917242959490fe2424284f96622e50cb10aeaa24f4a49431bcb911e2ac45c9515a5e4b58478ad25e1fc91a6626c4cd2712e2dc25e2e4949551ec4ec870ae8c61023896523a5ec9a96707121cc195b50c8d9330b92ac43d4913e0412248496e13d43cc796217293893a2e5a826a5ca562dc9389b08e5944f8b529c4d48b05789713e48c5698312629c2a93322e4852b29217e4bc468811264849b0c61fc9388b11e638c194910e48d4109d93d282918970b729c95853891976a189da4e24e4bcbf0fe2924a44588d43c4ac9306926d25)
(br 93
(br 158
(k 8 31 0x25a4844cc23c4844f10e29d2516224d3f0f608d4fc5b91d0f6204a48ab2fe42443aa20a74fc9092d2725acad8b1212ba811e53a461fc9504986b4fcaf17e1632fe2bcbb94329cac9093363045886f57c4cd6f14f24a4b49c94907e0c1494b28a30f68c9290b74242895f12a97823c7524628c912822829d83094155c0ea2248994d0e61dcb796e4ec558b310e20c4b89128228cab96a25e55ca1a5628616a50d2f2d656c5f856a7e5044b86b2764b43046f2de48428d09266318959570b72d55514f12a424928a7282554b7858a7e1464385196a2a22ae3a8870ce554318de8182dd330ab29d6d15d2522565c93f09712a2453325e9a88c8a7835a4a279292be1ec849210468a64ed2f17329e918284b71bc234a797355c14656cb755448c95119244234afa56256b6825c54d2553c9592f4d50f)
(br 168
(br 135
(k 6 19 0x8e949464928af1420e29f8929260b54acb91252344d49d8de1354948e91e24a4fc4389591a24cc1021c8d494ad0b12544acc1a122329c8569191534acaa9354bc1725a90907f55451)
(br 154
(k 5 16 0xa79331562c4949492ee4ecb58af94619f58c4ba5e23c53d2512b4745b93f)
(br 137
(k 7 21 0x5cc448bf15e2cc4b8cd2ee57c4cc969232b24e44495f2b45889caaa2544fd2b1251ecb68aa94d5044ac4b87b2824245c8872d41ec95ade12f1425a92b1665b4af87d29a4b4928791231235e48d2b224aa0844939172aa88e88728653492ad22a694aae172224568b12de21cba8ca96a4e4a695f2565b519)
(k 8 31 0x928ae9434bc5389311e2ac43895a7e1569985a96257c4955712f5d4474ac96326653c9d93f17229cbe8871268c96d12553424aa79772f654caf97315e63c9f94d10e55c4aaca4b429e524c395f17e1bd2b1a54fcb590903224c4649493f28624d252ea2ba9d89594f63c5cc9d95f29ebc85a8a72e64fc4952316c48c8712b5341c49509291e9984952b55c2e52d1d429e508a78954ac5c8932823f853d2517b0751564249594329a1acbca4a5844aa4657c4948712b4ec8d0a304496a4b49289514f2bc3fa46266608bf2fe5bd0d01ed4f143234ab8a34949d90d0a32c4a093925a57c4a96f40c5b49794120653ca48a48b5434a192d14450c53d292ae5dcb291d2be4ec4793910e5e4b594114e4249f8389265244ad251562dd55))))
(k 8 36 0x9982355f0aba661d44b92d4d453a5640c9184fc9544c44d7b0ab16256d4331a0ee5d5790dd9634fc978b346444c5342c48d12e29c59a662844cc4710e18c4cc9192ab2823c50d332e42e4c11065e4538970cd204508874941dc4e52b1431fd5505590925c4a92322e2449a8872d415624c9d8a11122c42e48d2c22d4b79591434744894d1135dca08a7a569991711957c266a1aae4849c8a1a5a11ac497b12a5b4aa8872b457c9a92f24a5187b133133494aa94923224a608b10fe2bc9c892a461ec494a7075224ba85096a4d44e49517353c2550d10d5bc518872dc16a554c08cd35a2c4be96529a48caba86484539491434cc4953f05ba7e4e45a5552663f8afa2e24a224b2a32162968a789592a55d6d0b10ea1f49098727e2ca99a6a9482e649a522544b8949465e428d6f119594848a11222e45a87115a14223cb70952350f)))
(br 88
(br 158
(k 8 28 0x2fc2a9631064bc2d85d2764786111a0a64d41fca7142668b30da19aba8b721e16e1020ce3a92229c3347b0fe4ac878de1422dc450485352b22349150413e328bf2b417e998a7256504909032ea43c5992e26a14229c6f12e5781d44852325257c3385f1664aca728c1024d89f2762663a88912628cc106086088220c3987517ea782c91d4cc5989105a2ac248450d225c9503a84d83a93e3d8a76545080512e53427c81072136ac8a31062b2209433021120c91d031a3a9c805e31ac616e448bf2761cc4f88312e26c690bf17926c5389719a8c86691b24426c26cb712925420467256246538cd1229f8ab2d414f26c8d96a29ca189ca7e16a979810bda1eac96b2ba244299130895042b45b8af2e555)
(br 153
(k 7 26 0x11a44c5096e2542a91b0ba4b416a4d982182498670950b71cc5391e19a3c86688694e3f88683f893465a50b52ac1365a9132fc0aa2d847ac64886690d182a683045aa9a6ec5096f08a2542d8a713e95827c3f88111959445c9332a4fcc12fe2ac5f86689546ca4895a860ca8988c8f20ca4896612213f33459879135265192b622eb09432261045f8931122c62a8652565c82325f8a753c12a47a5e55c368b3136284970b907924e668b298256921)
(k 8 27 0x29eae9854640b558d4918553c538993025a4a6a6a56c18287aaa182ab844a721193056d1194bc91843c4b8a71a56513950c5348ba264842324d82b99a2dc3f88c97e1e45789aa8656caba7e2926144e5552869389a93912f53ca19572aa2852d0b18c14e43050f25a5e49f92716625c950a703f92f334335a50f62bc9485b0518b31f4c123a2c62a84c92e2ac5f83ea9a19a5ba6a464a18ad0ae9354ac5350d29214e2d9a51235e45681ed2325e5b85192b21e5a49493f29220d551192fca1829251a324bcaa95726a4fd651351842644ac7d3044ac8688c94e43c819432aa184971d40af1f494897132aaa2605e6549a9633024eca192b15e0765f8812725644f8a69061062289494e17e2d83ea262ac224a112e0726688681d2ca1149a8292b619a169325a8448b513528694844a72252308578b22ac5989310d2642643d90f34a654b597922649c478b71fc5389725551)))
(br 147
(k 6 28 0x8b4ccab89525648c2b58716a5049a85685aa4aa8899a86172ad85c8ce20c5187b1660b2aa2524ac9212521569291d2b62cd332724d4a08a9a8628c5096e5391b2ea4b49f95517e30448513)
(br 135
(k 7 24 0x8495324656cb72724ecc492f0aa52416a5bb525443e92b32a564b694d0fe09512654c9197926c4196d0ea1fca889a884a7a518bf13d0aa2dcbc95e5341f42a92b2d24eca493f29a2045a9512b24bd19304668b31191462bd25)
(br 83
(k 8 28 0x1192dd230f64848d8af2da23c3f9572aa4b49c93510d1232f216c8b8a4aca11ea78499668c83caae18e2d466936094a32a7a3616e3f82dc8f16a2453511916140c8d917102244a091a19a4aa6630654cc795f2464954309fa3212913692a4625c4cd1b10e2cc518af2aa4c8c491728418e9984c9362b4334b315f45c53c972ea554508b524618e3d8af146958a4859a562bc4b95329e50c5188356c2845a88528618469c3f916224948871261725189508708d12a2b45a90a0672d43f9332824488b2dc4b88d95e1462144a8b52442348c98e0a2b685693f1a95955f027c4a853142224b511e50c488572822343f88348c5189311b286999212042dd352b619a2249b0379562dcb308c82b49f1d44fd352e41ed832f20b63f89b2ce69c378a115e484b68c728621ca688140c2345b9432fe2bc4f94f136494ac93925a4a4ad95f13331d5715713557c4d8ad4ad3d)
(k 8 37 0x2aa5a98126a958aa93530455d6d13e5945591305caae5ac9d97f27e44c3d8752de23c5588698e266a492f206284254ad0a1554ba84ac4d4868ad55cc188b0ca5241bc9b4cc4297b4945183353f1825e4b99672d654cb689112e524ac93b2de4e4a689b1664d4af85c989276564a68ad45c8187b2ea28d19037a1a5242266391e554ab9512061724f9531134fd6512523257926136182ae8ab051a569aa9e31e2043185989593e44c338711252b444cab0c12142e49112e22c518af24c4d54f56c54c9992f2ca554b68ab13e20c899092fc25453cb51174d4b7084aaa3124bd4f26627e8ca860c11369991926a25c4fcb315628c458af21214314346c2a68dae25249fa524ac2d49b23a48450cc72f62368c9510b54d44888d2062e45691206b2d5234f409aa1a4fc932de5244588f13628492a660bf92699a2627c4ad511134f43d8af28654c8d850a9e28c819230952265b8970af2fc7f)))))))
(br 135
(br 149
(br 138
(k 7 18 0x3e9170ee1572d4bf32e1fc22e3e92e22e1c55505fa6a1e42c8ad2b2bb85face14624c5e9722a22465d8891262c42a87f1462145693e1762e4a889b15a1756d05997e4c8448992342a65fa4e0ab8f6578aa92e27c5449915a11c598630b32345198611752525)
(k 8 27 0x424aa93509b17e1acaf9190fe49cb38b31592645696216253d5b061caf2c4c10b11352aa5f8a3182b789aa4a17e5c80d24944886f2be424b693a3053d13249c9f0bf2da3b89a8b524a668a68b78a125c5c5a71512bcc58570c613525ea8aaa1fcc197707f11a62cbb9251494d53d17757c8c97624a8b8848a99091512d44b8359865d9b70b35dc50861ace2648b92721c0ce35843982204b795b0c124caf88512a53c2f8a308926c225190c32c40d661a2e1665e84999a0d608755c9f1465d8830af17613e388bd1263b83b8af2841824fca595b29e17c588bd1261dc4d95e28c668fe0e20e25d8264c31fc27c6b19a0f64d91925c274b689b17a18c588aba6a16a8c87f2fd29))
(br 140
(k 8 26 0x3054f0d64bc30c42c59c4b9664f53530a2543344b93e5888589523aad8588b72d492819a9496646ca993927615c488ad16a0a29e88b14625c93094ab657823d291821ac750949264385b8949364492714f16a18294aa20c342cb908da1625c7701f49729616e61830d2945c9791e2e45a8870d65d8a683d85aa16304428b912a2dc56b0610e298588732523f83e8c6162478264b529a594a594f2a621c9d8b724e2149498618625e85927106c989394f29656c5796d1221dc9f88710a2d42c53d40c236254b12cc9285892f2ecbf)
(br 147
(k 1 0 0x0)
(br 158
(br 95
(k 8 24 0x15316546ca58b9a7653cad84d8c34845dc2e25c90323d2515122ac0890838a364bc9113b4741a4b312f186ac8a88b74e413a13a5887b0895544f8274b51c4578952b6304690a7aa64d8d7a4a9483065b8952364e92f0f63044189b1222f5090b90631864e8bd212474a889b5b412f2d4bcaa22bc598b11252b48496d18223c3087f2ec13a9487517a26c4a8c10b34245d8910952d43195b1061295fca990e64c4fc84a3a2f28a85ba3634e2ee5b92e15a2244e8bd2922e44b95d2a653c4251b59c25d03159212224cd95d2f65dc5c8572521dcad8b74bd0b)
(k 8 34 0x19a1829495f09f0cd15b2c62c4ac84e87511a2b4ae89519a6143b8891762c5232124e430d2111b554b7146212ab818c618cd1733724e8dc9761dcb70b72c656c4da4a42451a5240c8f0be12923c46951246484928893162843f906a78aa97a05519a1d4b713e40c2f95117624c5191b12a186418ad116176848772a64bc5a82454f2f497060c8f08f3049c95b2a628c30d571224248d85d92ea78b508f2e42ec770be4542c4bd1265783f92519c3346b026cc12748e85355b17a858c32364d49191559c18c289831222c4ab860a124ecaf95927225416e1c49d0d624cb989521216e204c14a457892892a524b91d0c346c24a9a93923a57d6709f9a32e627ca595b2aea78632a25d4909550ce0c1425672ba14f4a53517212e3b95f42c16e8597a0ee4d4bb0a591b42c26a4b9762f45795f2d4495152cc4d49492124a4ec5d95f27e45487))
(k 7 28 0x13f0a893f554ce98b0fe2064b8992ca9a89490e29a6045d96e2a250869d292ccb18598c585fa9e94aa61760c32aa20d291fd7f07f26c2fc6b0a5966604b59630bf2ed791352524985b85b8cb8bb2a254d3f4a44bab60c117630c8f061a6a598b99265e45ca2e04e91e1dca69631061f52948c5445991a1822fc46a5e2928a967)))))
(br 139
(br 138
(k 6 18 0x1e54912326a136136a497a2d4af0af30c4b8c70af2beaa8afa5a07f52d2f15f4cd2b12f0b325e579734ec56d41057a6a57caa9761665b88f)
(br 146
(k 7 32 0x68c898898898a12ac3b9b30775ec3f9a3326226c195730e4b4a5819c8f30c3e90356c5c85796615e11e5387b1022d51911924c4397614b2ec608a110e30d2b12920c2e4ad04bcbb56c3348d1062b44c8b52564b89b0bb2aa604c70af27e69927)
(br 148
(k 8 28 0x564b125eaa95f232898aaa9a5b4499732660fe5d95b10e52c9f9491864d412e6185e9a626a17a979361366089d19a2fe1dcbb12f1865fc3d98132a53c3596d26a3344d4b529a4ccc70af1862c4b318b4652b0aa98f29a15c3b8349364652b04622cad93f12b2aa3349924e34c5994e1761362ecaf23234c438cd1864d4638a74b42722251314d334a593f26a53c618c12922ec53aca2322325789b0bb3344e97314e31c8f0ab0fe57c2842ed5511204bb0a5d8732ae2048f31626d4f2de29ead92115b49c8d889a461126989c9235cc5549d0754cc594b32964fca493514e30cb7)
(k 8 30 0x2cc4fc4a8710de154818968952065bd4f047a5e4b96d3122e4b49092ae2cd1311223440d350c32968688304648f4d4a7282206a48b5071212959211650f6095a9a525851622968c93916711e19c4595b12b30d3529c4a84d4972f4595130a72d41ec479652b62563f8c32325244d9130ea498538d32be448c10b9166504a48c110a5948988f27417a539790fe22c5589112a5944489d2321a65c88999a304478de11923c464a72b42324784ec8f2cc2e8711822fe1bd2b16544c1c4b52ec44d2f1594fc61452c5d9570bb535652821545a8a69194e44285da1a21a9a96e998569212921fc57d2b5542ae14e5055f2b252d2b1365e4b98ad31e4fc9788f14b2548c88caca524c7))))
(br 147
(br 148
(k 6 18 0x29ea195112d5341592c4bf19a31d392668982265893e5986702fd5532a4bd13346664c7858b0a1f44e4b51864193f22a4d4a48a7)
(br 133
(k 7 27 0x13e4fd6711353c4d8791791d4b688312230d4d027d892b2a08a097f0e664c699031462cc4babe1d44fd4d2d230d550aaabec685693f4b44a91514e29a265351694744d54b02151310d1d49f12e29c4489529624490953069474a095922a4d5330ad27e4d4a7ab6155504af94f4bc55549)
(br 138
(k 7 24 0x958b912a28c558b113a1f44f95b25e2aa2aa5053b0872b4ca8a4b0624a2549d9550d65645e8b916269434a04e438d62543d99b1624d4a59772be10a3e9bf1434cd872ae07d6fd5b4ac494a18fe62cbf15926a254469652a62d44898d2825545e96b31e524af8ab10e1a45c96632a0d61a63e8c32b22cd2b28215aa195517a5385f9692b22cc3f8a314e1a51d)
(br 153
(k 8 28 0x2ca0f22b413e5f87d2e4b48990de53d2514250c3f85254d0a260ca18568b52de1a4a587f242284b09410a25351d0b919a2d4b49493362ac59cad2a66bcc798328629a3f8a6a9e9288cabe16b29a54c2c84d494869412b24c8bd29c027ca68f2929410fe50c9d5fc8c96608517a19a298d315a264a71821fc534a78b4afe1815dcb497e29a6391d35a18c449674952b0a6842a1a539220b51322f4af86529c2d4868bd2b65f89d29e5b4599212925044754d0aa23a959620b72f2334868892763051d2924a85f82ae4c96917a18cbf1990afa1a1e4a78f6538d309f3052b34e5ac978b72929a8588264a694e3c97915a2844a87516a30a8c85397f2325445a8ad5ac5e4c116b17a524b49412b253d4313516a4ac632ca9c829a4f85950d0bf5349797d2c21b427d0316a6b44896d2748c9215fc2c54328256424a4ea562545353917a31d13)
(k 8 20 0x26a272a69552ca14f4d42dc4caaa59429cb50a75fd0d05594e20c918a32aa4f89d0a72cc22c950b544c0fcc112b16a464c31552b40c1554a48b513e3e84b8f62562a87910d2fe13a959722aa1329595a13e4ac59a322565945aab21132864ed552dc2542c8610321e4a693516b2b23aa725f88692d2262aa1fca99031565b4a69590754e4ca95b2325f85aa56256569411864bd8d06694e12a2ae5a88694e2f2595432fc2fcbd2565549a8b31865051d)))))
(br 151
(br 99
(br 133
(k 7 29 0x286a889e97e2f423c2c69e9a930a55cce9615c450da70916544f4950a22f4909290508ad14d2d11327d330ad09f2262f4b559c44d7513f2c625cb38bb17a5c444c91050b0aa19614244cca1a2a17e9a85fa962665c49493552444c2ecbf5040b944c545432d5551860aa8b52124a47519a8989103991e2fc618b527c4994b22a4d499)
(k 8 29 0x15522a0e2498cd33a1425ea521dc5f83bade126c583888aa52a188aa422349aa56142df94f2f213e0e22a24b8ab1722448a8933360ea2489520c20c672be16a5f82847114c20c4b91a27a9a816a494c594f112234558e21ad511dc1dc12a4b89f1c44988d2f21fc7b14314f494aa87b0ce1fc4995f2de1dc6316e5d89e93b286b3811a56a86b28388934cc53c5f8ad13659c318990a247894a322a204f8ea4a44492d1c461cb717e29e4b85c89f1fc16e509562442f4950ab2b4bb1294644c94104c9190e2498478530d65bc9f847ac62b4d98bf2ed3304b9424d85c8ab59c1390c3aba0e292aa25097624c46895a7e256c596f2c224a8e94123259d890a134c0e22dc278c127234d512b21a45c93d1292f44d85dade244a089955412e2ac1c4349090fe254508512524185091e2fcbb1722bc4d89950d130a18898bd53cb09495448c95f15129e29e4787717a57c61a7a2642385334662c9992b13659d23))
(br 95
(br 91
(k 6 17 0x2e21a63a82a95a5045e82f485951554154ad44c4f58d11316a4a4a18322aa208698ad46413e2b49d18634cb905a95a8d894a4a1a92c4aca722268488da3a23a5c515)
(br 75
(k 7 17 0x57cbb2d44ac9d0b54cc3f85547542c4ecaf9620e2618928b516242c99095a8653cbf97924a56ccb88f2724cc8da5210a2ce5a92b2521f49291d4644545a9332125249097926a26c8587b2521f4bd09e9022164f89d9622f44ca0615f0c25885a9334a4388574b12742384a93e17623c8107b1874a47d0caaba4cc84a1609f15a4cae209f1d48e9711324a5970810ad2643f91d1552c4590612f513)
(k 8 24 0xaa86bd4f1dcce98b27657c6991b2b615126a62cc996f13615cac94f5543187f33a57d2b2a650c2b462c9f1362ac9295b29e1fc9a91d272216aa89d96250c3e89909b26a2c4162698ae50d2b10b15a40c5887d13247826656ccd9932f65750b2a29e95f2a634c9c9352ae554a1a92b382443ba6664c6084c9861fc5d9531a62fe588ab2724ec8e92b24a8c895a522aa1a6274a899730e46c4889515a20434c948e22ac318ae2a2858bd0d32c42aa4e8b11224745d8632162647d03e8991723045694108a23cae8591621ec3190b5444acd319caf9190fe50d13)))
(br 65
(k 1 0 0x0)
(br 91
(br 138
(k 3 6 0xa189923a46c3b8b5)
(br 146
(k 6 26 0x2865d81ec9d0a12324a4c12821941ac8d1b52bcd1856d9b6242749710a2125a85d86f16a4f82ad1d11e568630a215a698468513342b4990ad2e5130ae976aa82b51359c4d93b)
(k 8 29 0x42c3c87f25a58c1ccbb16aa79430ce11948c5d95a0298950ee3a8cc8de2ac66837aae12a289760ea578999a61a64c8668390c62bc69962133334652821121ac8591912a286949410c62ac4d9671325a84f9720992be4f85da1250ca08d31566085a80c225d092ec3c86f0fe4a86528226c4c8b92f41121bc4c8bd0fe3a90a8988997914f5d4b79652b6176e08bbb3a226c588514f4b4b39194e44e44e51346c2ec9ca6a0b512e5d9a92a646cb385a98223c4c8949a628ca185697230d550d31764d4a18850812d45e91b21230d1d0952aa4249496509a037aca5d8891654242ec84a7a3045c8d30532b4544990bb5d4a084f90a2822655544c5e4509552d42b49b2424d49d031647a4664c5195318646c5a86528255c9a967272a78bd28655549)))
(k 7 23 0x2852b1dc319a72065d82f8cea88b12fe206a185d8ae12e4983bab60a11122449c9411562f42d246aae50c569762645a8c107d2c5130b54643f8b184ba2652c819232861fc9087713a4d84f52b5dc08e5889d34c2744f48c8c325648c6990924a338970eeb38424bd1324a4bc96b24a25c4e85e9620ee5d94109b2d41dcc324623d15)))))
(br 87
(k 7 25 0x14e30c2552909d2d49a88d11b4644a56312b18c10a53aa617e63d2509497e4d965053a5291830cc72366083a95a1624a48f1294ec2c44f4a740c286484948d32a69eab615a5d859d2b2cc182588850c64644c88d2de22c3f84e90e27cd3858b3e6241f8ad0d646cb3a2627a498b7)
(br 95
(br 133
(k 8 28 0x2aa424a097f232224a896523a5ac554488b12a2614ac8891064754311956c5d8ba94e25ab38ba95b4845549995d2a21fc2b8832ca2444e8bb2cea780d69996b0ce2444a881232286ac8bb0b70b729d1d1d44b55d1862aa4645114d424046c18c6102638ac8224a7474870a72f416b22c4888f2e4af8810d22ec4e85c98e56c43a429e89991d02895a428ca23215a23a4a89b16227c21cb72be2e53d13d2ec2555530a2f44c9411432ceae881ab6286a78b30fa5a85b96716250c3892d05bab654d1d17a264aaa6a2425c54912129a2f2aa89d26a63caf88e85ca4223a9995f31eb88489328d8478ac96e31d29)
(k 8 30 0x15c4d9892f62641032b45a51d13e15a9c8591a68c95b2be16a21d2b0fa26c5e8699322864e869aaa53834d5744c21c63033a5638899a6a24a18c898ab0ea21cbb8952a613a81838a364ec9a895aaa4e48e8819432568c8bd54413e29c9d23626d650b913254cc285715640c9a96512a2cc5e861aaa23c6093923a44c7f1391672324d48d8ce0ae898ab95a4ec3189905a8ce2ae4ca5611927a8d94e16a5e96212550cc704f8ab1222541897b2be1a48c8e217431cad07121c254631825943f815427cb955d3514e2c4bb02b887186674a184294e9597911e65c63a5222624a5c9092ce5645885b0d208b29c1d49d13e204ac8c116a49484a7a12a29d1d2924d48c9292762f4b7))
(br 133
(k 7 24 0x15a0b727c5e8c1034c8b5942995a898449325d457c9b09f11250c998c32824752308946450c7f099aca5a4a091913650cb39872ea52d7f03789944ca0aaa11d08e14d1ac919551bd132d416a9e96123226c5e92604290234caea7a26c668b905a2b41d49f186554b088d0852f42889929c2863a8bd2c24644f85b92a504ba8b52ec55489a421329a82869194e614b2955242a4929)
(k 8 27 0x11308e5fcaf91905c8a115a2564a889b0618cbb18634ca588318259d512d62561fc4188b182215431322265e4358d3132594930928ea4789b056a3227c5d9a933614c5b85094344c23415a92976478b9ac613e4d8a1a5691822466cbb94224c8c98311e06b60c4744cb384893629ca48aba46256af84789334c1ac53a869988c823c9f08f13e2ac6192111a534319420c65694114e5d8a8b1627ab389b0bb4ac5ac479436244957b53c14e5d8d327255c1c430d434ac57c934a41fc898b724224c4c8631a626d55035aa29d935))))))))))⟩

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

theorem result : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1.H2 := by
  intro c p hlo hhi hc hr hb hs h3 h16
  have h1 : 111 ≤ p := hlo
  have h2 : p ≤ 111 := hhi
  have hp : p = 110 + 1 := by omega
  subst hp
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl
  · exact one_case (by decide) closedAll.1 (fact_or (redAt hr) (redAt (p := 106) (hq (107, 0) (by decide)))) (fact_or (fact_or (fact_or (fact_or (blueAt hb) (blueAt (p := 118) (hq (119, 1) (by decide)))) (blueAt (p := 116) (hq (117, 1) (by decide)))) (blueAt (p := 112) (hq (113, 1) (by decide)))) (blueAt (p := 130) (hq (131, 1) (by decide)))) hs h3 h16
  · exact one_case (by decide) closedAll.2 (fact_or (fact_or (fact_or (redAt hr) (redAt (p := 136) (hq (137, 0) (by decide)))) (redAt (p := 117) (hq (118, 0) (by decide)))) (redAt (p := 109) (hq (110, 0) (by decide)))) (fact_or (fact_or (fact_or (fact_or (fact_or (blueAt hb) (blueAt (p := 118) (hq (119, 1) (by decide)))) (blueAt (p := 116) (hq (117, 1) (by decide)))) (blueAt (p := 112) (hq (113, 1) (by decide)))) (blueAt (p := 130) (hq (131, 1) (by decide)))) (blueAt (p := 106) (hq (107, 1) (by decide)))) hs h3 h16

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1.H2 :=
  OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2.result
