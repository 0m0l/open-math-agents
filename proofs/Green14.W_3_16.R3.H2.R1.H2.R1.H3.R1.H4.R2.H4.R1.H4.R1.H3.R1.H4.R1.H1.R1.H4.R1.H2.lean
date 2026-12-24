import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Branching certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R2.H4.R1.H4.R1.H3.R1.H4.R1.H1.R1.H4.R1.H2`: the innermost unequal reflection pair
is p = 111, the pairs inside p are folded, and the colouring extends one of 1 listed group(s) of fixed cells.

The lane-parallel unit propagation checker on `Nat` bitmasks (`step`, `advance`, `splitLanes`,
`reject3`) and its soundness proof are adapted from the merged `Green14.W_3_15` certificates by
Michael Siebert, from 218 cells and 15 blue terms to 238 cells and 16 blue terms.
The reflection step (`foldM`) reverses every lane.
-/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1_H2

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
    ClosedState 111 238 ((Nat.lor (Nat.shiftLeft 1 110) (Nat.shiftLeft 1 113)), (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.shiftLeft 1 127) (Nat.shiftLeft 1 118)) (Nat.shiftLeft 1 116)) (Nat.shiftLeft 1 112)) (Nat.shiftLeft 1 130)) (Nat.shiftLeft 1 106)) (Nat.shiftLeft 1 136)) (Nat.shiftLeft 1 100)) (Nat.shiftLeft 1 115)) (Nat.shiftLeft 1 117)) (Nat.shiftLeft 1 97))) :=
(br 132
(br 109
(br 131
(br 99
(br 92
(k 8 27 0x6f25a20c4ec494832422ae898590b7184a482dc5b49c1f9732be1062643da06b182829690622650b3615257d4303893e2643d94309a5cc2d8ea28a8d824c3787306644c9f2ca2769283f09a5f4b994904f86f58c9d92519e9691b19c17c678ee5bc15b58c830ee46ca2850965574b7841a06314b8afe09357481a3e0a916f50c4dae21dc268810aa2849e95f06f58c2655312144c1ecafa4e4884891f48c2940a2a18f64b44887715f29c1ec7524a2be5191314325a94851a762b63388fa7e2be4f89d89da3e2682693b0ee918388a50c2274548b528a50976246524a193b2d21029284096a5341e8493224846252d0a7284204509228e8e5)
(br 82
(k 8 23 0xb50c626c265270190910bca911d16c6284509f2dc7283192927625c3587725a3145b9764e40ba4f91b24e2529f88d11d18c4747f27655c3a83f93247c1748f055504538e508f244a10911ca28c4793a24649caf95311f4a42855d0bb2be8681d8964ec196538ea4f45749194514558c990b791f13a4f4bb21a2654113b2c6408a18992445147d13f49423c930a093b2ec4c9252c20bca91ca3084e4bb15f2b246cbc855252252868930c244827d5d2ae5085d89611e2c81e4b74b42ec4fa7a0892ec810bb22646c27d392521f49195217157c9e89ea520bc25927102165250632444e49905dac20c2b88ea39471)
(br 90
(k 8 26 0x48c4f1760b4458971022745383f09117c3a93b27e2d24f86f05b33c3b84991f13625ccb13212246c46d4d07e1d46789327e122408990ee1cc2451309b1ac1dc4d8ce47c264830cb1f47f0a913e1a44094109926c9084c8a733c32c7509b50c411571521a44894213625c4f8690bb54433ca91324e45d446c8e9434e44d9212849298a0fa0f6132a09220fc20921129474264cf0974ec4747509b2852704b881284284830a1264a4894af209e26841aa250c1e4c50732423b8908452864489693a272a984f8fa26c7284b4a147427e5094528244c909712e65442a4b7925102394cb0cb54c4852d15347ca189d534b7)
(k 8 31 0x2dc1451a49385957c4f8710555344a42466297647449d4d1cc1f4398c60d29d9421121c84fada19c1dc0fa5093924e5b94613e13e6288326c4746299e55c2dc7b0a28bb0ce5449093d3149694d06a28c2a89b1064e8508ea24c3144f88326427c9109d1940a68fa2a86927650c478a313a55c938712ca5088d2c25442f89b122264810488a11765c56523a0feaa84e91a26ca29510be538e512109d1324d873176194499570c52352504892e57c3e8a688e0fa948a6a3e16c1f4831512c61a84f8ca122918a6b622c6ce8a288a28a4c890ac21c446c32a722f2b89270b893e23427c6713a0c23e95525a60420c5509f0f4c8839a4249d2511f08e19c2d83989b24c55d250f650c505130c228490894ae646ca99272466284791f0d224424493a5a1c420418473112244418a70c61fcb09390e25081cc9f3144e49d2eca9))))
(br 114
(k 1 0 0x0)
(br 93
(br 67
(br 143
(k 8 22 0x17250450c9d11e51c3c93b2462241c434527244286cf83f07b16c4194a08f2449f16d2825b81e47f3141a452d9f125184a90a914a4a59308509524407b224a512a308548851c4408c89561231ed811711940a49f0911a42e44f8b7344254a593b5a411e13c5b09a0f43493abd83152309649cb4b1a07705b07cab1060dcb39472be64c1948528c296a69412ba18aaa9254842764892118a0eec683493a242b48a346c57c5bca19560b6cd8bd88e17b2ad8d2ce2e6418a0b2608e8d8a1b3e17719ccfa8e1462ad690a948503)
(k 8 33 0x12229c5b81a8b714a2441b94b15625c1c8670c62343090a1540a51724294e1e40d52d0ce28c4f8971fc24e4b4a92541656708d0f28685188e0488fea19270aa1e42390d12a328428d604f152a193916e2343581f8912949289f12e4347109124e13c4b8370ce29c2da760e253c5184d13e25c338afade07e4a8b714e164869120710d4690339524184a49094f05d46c91b3e08a2789d91a06e428968ce242b791e13e554478ee0b92be5249c88927c418772a216ca29550f625c2f89686329c57ca3226286948a792a25a5b85b965276224a489f20628c8f24a68808a4856127a5444854125a3448f1022442449f0791021ac5c90a2423289692a1d428ca52ca18c9393a19f24e11e2da766284886892a29e5489d9121c44189d17259c2782d87f31427cc28ee1276fca48d64857f))
(br 91
(k 8 28 0x2c6c18fe0841a9422d44189d11a2a4408b08e22ac0e4538832142f89c93d0e2634a28ee0631c5711292e28f83d82323a4f4184a70c6306bd98d15251427aa203fa4e5099713a4f4a488d0b547ca887b0c650c40a8210a28e3b946052ca14b53f0f65cc8d959152494a286118a13e5188f13a2244680e43f21457ca594548c48c93a922aa10a5a88d13a14c46d4509394227c7708f5c44f4c51442944f8921520fe508c607f4e45194b36e484919252f614b1fd2713a14c535490a32d6274a69274b49e8a5a7e8f8e612d0c229692af24f49c85a93a18a288afa362c2a28a2a822d216c4296124a46c688e21123457115f63c5152108509257c4496916a48ca28a4ac22829e93924a5585589516a8e84b4c2abe484b295524a47563143195141614bca5a286aa896a7a1dc57d1f0852c26756b0d12c6248c795f46c4e52311f494344a0a8a10a9096d4a4690a52be2e69493d12727e51ca694159513)
(br 79
(k 7 20 0x13b09a11a388a308d1dc40d5113a5c8690732144e48f07f16a234951430e62342a92111e5085090d23e2869187708512c538b50e60e2af8918b92342d45107127454438a42142899221a22f8428b181c4a157ca89711fc469451220911c475125274a509111f11f40cb905d2844f45c8e6156358690899224789e92529ca91650ab40c5a51f27617c2e44907328c285130b0972928b194748440c5094a25cc5)
(br 82
(k 6 22 0x25a5385a94263c819471eca897b11a24425c4e8910be318418a60c22245083f1745593b08108129c48889214254a303f8e228ca884b0e64ec9185f13c29c4889d0b663c6282f09e33e4eca385b1223887b1dc5491f)
(k 8 38 0xd25489d0a091e2546881fd1d12e14c2a51f22648c9106949c4e9561cc23648c308972260e4268584a12e21a9210921423c91e11c418811124941a4650aa1524e83fac62be5345f097524244d110a49c7b014247c690be5342690310a244a908e25c8f3065c49d88910612cbf8d10ea49c5d0a127e09e4e8c611f244a303a91e0409525bc8f1422d8199461242be4948f1fc1a56d12249c8d04691e3b81ec7f2d4156494278250925a4938d10ea11e4a8d21ec3b82a96a1fc518ce2e40d20891647f1ec479030ee2541fca107b1d49d84a8a118c1521fc8119c12e2847f2ac278408a128e5049082f0c208cc79730f24ec2a48f13a254104492345185c89d15223c23cab24423d0d29c1031ec952761dcaa92908f2044284895618c1fc2149129c25c548772d5510508ab1735149289d20625c8f11a11e9d85588d5c4248b508f28c23c6709d91ea886308f1d423c8508f484c5)))))
(br 91
(k 8 29 0x3440b227c4d96a5853f29218438921142142a088e99e19e5388d89720c09ca365aa822ac3c84a872474528770a095f0a94a48d95920c46d3925c4d8870678e61444b11d08c5384191d214898afa4627a4f96f32c106a788ea8657c4b8871ec2be27c15332d2925d3f0c621c679232362782243c8950f629c409212a650c5923a13e3e88319e26c4394614d14648c9091b13253c8f82799e5a94913621d4714d2d2564ae96d24a1a229c8d96d0f64944d8ab1322156508323a4b84191d28c345610ee544c793d1515249094111d16525a9c98f2922344389b27a678314a596a8fa4e19e4e8b9)
(br 90
(k 8 24 0x58ca18690f21a24e44da3a23a409411324ec14425d1d31427ca904fa7e1a43b87f1524b4538672829082049095f32c25c7f20c4b49da1a2be3452508193e18a90a260a927c4096f29e40c5292d14ea39230c50e620cc794f0d25bc24c3987d102294cb05f50d1b1131364344c94b2be1328d94724627ca192215253d1f0948a11025249f15648c8f88325a5341cd1d136244b791b10a40cb90a7053a5a8e853a72174908a91362643d94149c2444e428d1d1229381f4549468d83da8a24e8985487d07d11c4e8a11961dd3b0c495223e9c91d24c2e54707b1465385485492140c9f05911b4ec378ab2a61f4949270931428e8939721d490925314cf)
(k 8 27 0x61242204a694125a18a6587313651c03f9961ac9f02d1f4469430b62544788711625cab28e11f40c10e498732065182299626c47c7f2de44c9f8970cb04c90a9484b92928452caea3e0cb28d3b07f44c47d0317d20632ca295514b4ed2527c40c51490a964a427cab07d16c27c438fe25c3d31428c174b94b4a9019e5554d32a2344595621c478952a4910cb48c14623e2e443a8e32cb295f246234c52e2204258910ea2851b0a319e4184b8b94740fe5c9a212e18a67a4e1220cb2069d83f11648c9f2aa4b49391d13612c3a883102284438d12940a11f49186f2ca2943a91d27e26c3f8592e4a7))))))
(br 143
(br 101
(br 114
(k 1 0 0x0)
(br 99
(k 7 23 0x9e88594a4f89313d21c4488b18a18a2949913b28c5084f95e2aa2bc751692be5a8628b60af2a4670a12be4ed7f05f94a308314a51cc57c4f8690aa284458a30ae1d4694c510e0c24f4bf20c1cc4f82b15e5345a8670a9aaa5496e096ab238849a760bca0824441afe438b518716c1859b1511229e85aa9a27a5f9234e429413ca112228d1d)
(k 8 31 0x3f8ce2362d21064c85095254c9e83f92a6cd5531644c5345f1121525283e9565fc1848da722be67c358a52465353312b1ec1fc6713e5b8751572444941524f8ce2944c846c46cc48fe4a86d2ae5e41854d09f2243999f2420950a45582107267c4489914a1a41e83589646c8509f5749884fa4a2d25a96e0fe488752bc2724a84f0e62143c8891222362bd570b72842a8650ba2049986f0f624c4c85b94a3143a89f23c152ab8bb93e8184f8af22c0e23155728c1cc2d5030ab8a33365ecb58370f62dca58ce4ec2f8732a44ec931a22844c8aba3616a19c8b1674ac2a43986b14622c3a89924a5799e13e15e6244096e22d1d05091b08d86b214368891552541469ca5a2c93b2420710d69c9a24f42854d0a512a48c9f050a72da810a148b2cf8c48ce0d62723f9220912943e94d0da19c228d116eae835a3a085164368950fa22c3c8ea2722ae5ba6216e4c56d0d1494af21650c87)))
(br 141
(br 99
(k 8 22 0x548aa9031424c4489325c45549495113a574c6a9a1032e4490990be5a8af0aea7651ca5094aba5c4a684c95e2d4478ea05a8ceaa95f2e240c999490ea2523d8ba1a5242a38c217e5345aa4e1520a6a389d11a2d4528af147484628a3a164ec819274942e29294d266654c296d2a2284ba94114a40c06919452a824956515f4c471020d4707e284349412a44c8aa98a2d4938a315e274998a52865b82449da8e5550d0a10a90be62c348af16e53c938b55042baa08e20e2b88528ca16a3a862a6215e2fc3f82f1061945a9220bf2d44186109628c3888f0f621c49c7553451c94a4a9c84384387e10357ca51021d44954d0a526623c7f16a22c1983d8872742825288e09d134830ce14a14c4687f17220cb59331dc0fc3b96e2723484794214157ca694727e2849393328c244518694ecbb)
(br 103
(k 7 23 0x66c4ec9286890a5b4aa86b11621c50a722442725a96613a244379852fe284aa8991f44e4750af2342849311e11624cbf0578b7264498bf0f661cb905f96a858439270852d4518a384285a94151c578b755499842ae616a206aaa72272928a0a4e33824248a8e3295f2a410e544a0aaa43449c5ba722842a4a312112c1155d2066285b8a909e57c2a4bf1552bc3a89113a1525194b36649d2b)
(br 58
(k 2 2 0xaf8d1)
(br 104
(k 5 21 0x51c12a16c398ce2045087f0d215e5d92b2dc458930af2cc2dcb90af23c24c9111a2748593b)
(br 81
(k 6 29 0x870449762342be398850de5093307317ca189513a264528fe55c5052b21651c21c6715e5b8930fa2e49d9870a640c4888f)
(br 93
(k 7 27 0x15f0a15a421d5508116a285471954344a52507b2cc2d4a905b4a111a61cb38470ee22c4786109219cb89510e221c598e616a54a9a06f2dc9d0a110a50c4392b18a10ea3929166908a68398f61a53303f2e42949101e4a11522942496e51c3385090a4c423c9124229a378bf24a5785c84897e2953b)
(k 8 29 0x6acb715e11a959332a44589114d24a1ccc687f49c2bc9d32a5a43787702e92512b26449caf2fc535550991cc5496a06920cc69330be164ca9690e61bc468770fe2447100b76ac830e2548912fc22481116654b487731a1648f02529593b0ce5f88d08d51ca921a24aa689109122cb2892a4e654b48771251022449d0ca4385d5550831742bc9924e18438816ca951c6052515d2742d45908f4344594a21a508234af24c234d589d24a594af9952d21dc508b524e5743da065fc0612a4528b70512d4c384195f49c535311470aa53429a9396a5549d8950a923c912fc1dca11264ccbfa7203da4e21c3888d2ba31415c478478ce4aca91214945b97e1222bc330671bc5096616e152418af12161c4688b05a93248851cbf2564e84c92640c508b32e448485)))))))
(br 146
(br 104
(k 6 20 0x2742d4b72f613a27c8910e0b528c429724741c8750872cc10e5799e2ec28c650b71ec33c8ea0623c2dd431261468588d)
(br 144
(k 7 20 0x9d9030c703398e2d88b18a214a90b92d42dd270c71fc1068594d27a1ec9d8e60cf2d4638ea13e16e4199910a1fc458a32961526793b0ea4784f9661a427c679560b751c4f95e16a16e49c8193316a3d84e8c652c3a97715628632850c8731c2e6519724ec2066389e2bcbb051c8f29a194a90872ec534730a942c31c7b2762e45a92715e5f8e5)
(br 152
(k 8 25 0x4c90b19918a264c18518fa5b84f96624c2642d48b14a2aa3f995126234b893b1765f857c558bf2ec3b845aae28c5288723c4e50304196e554968bf1472722aa4e45b17e6549987723c4689c8fe22c498a50a929a4fc9993b32a3384693e1d427cb508307f23cbb0cfae224c998772164eca31272168198e15716e2ae4f8bf2066392717660c5995e15f2d45784395718e548a396e296938832062aa8599e27e14619c1e8991026384f05b93e578858ea0a95c46115727e2929199b1fc31463a6616ea59270c72ec55c4fa065c8e5)
(k 8 24 0x1761fc998a30ee172ab850c548bb51c21d390ba2949d89d8a527c28c5d88313cc70bb0b90b91ccc70ee11e4391d1940c4750a3aaeaf86389f17265cd29033124743a8bb2bc7285b89f2142665499e2866258313318e40c3a88323a3948d0a927e53c3a85b976474428cf0be98e4f8a79132f65dccf86d31a22c5cd3f10aa3881b0616eb48ac95319e4a48e8732724cca3276394c5027d4331d0b0b516e4ccd98518b55542645f2962341f5030ea1cc674819721fc2dcab0c716e5d85a8d213e28e2dcbb1064a4a50672cc264594652fc2dd1d077176428234a90c22ec428ab1661dc5b8cf0fe4743a91e39481))))
(br 91
(br 114
(k 1 0 0x0)
(br 156
(k 8 30 0x142254312574b89b32bca892715644c478bb0af284d118e4c54d0851ec918552864ac2562d4cf1312ec9d17e1121c469063923274c50c518e4cc9e8990c755c5f8d123a4a4aa8b51425289485b33e2663189494613a638af96a18e1c45a8851a4294ab0b898ec183989eaa260c559522fc678548b528e2889193d4c4214aaa9a0fe23c49ca53442662d4624a31561dc3c99f15925252947344ae8a8952274344cf1592844785aada142639312bda5039a9a104da86d11e1843883f92a5746282ecbe92921a3894a0c2284695040a5474939650e644c1e483152638a30ce2ac9594b05287f224bb2aa1b42ec518aa214678428892bc0e25047f25419cbf0a50bb114509272860942a8790da6890e05f19cb3)
(k 8 39 0x51c5491d02d92a0388b6bd8c72be528baad2151294c517127451c1eca528457c4f493a82999212ec10e1f9460ba5a81a4bb14a28c9994b27e2ac2a59921431c338fa09397520494971312312628309125d8672421764384a9462cca387d4ac31c9905a91d1fcbf09696a47494834956624388a310e6886391d2e409391217c118d106a5a4a887713e4085d2fe474b99471565c43e8392d45988f0732343886117319c438938184af2ec2a92a0f660c8505a92d2865b4a59691425d816c872543e93a26410a5d8af0e22e616c951661f4a9046a3a678a397e23a5ca9a1022844a89faaa2645c4cf17e1ec5c9061462d42a45a8d119c2d47311e16a4f84e98a06618a2d4228870b2af8b30b623c5589913a3f84aca915429649caf29e2745985b0aa264438ab0964a82143095e1565a83d13a264a50d11565c853ccf20c48c1065a8870899060fec48aaaa83985618aa38af24e1845298e29a16a4ad272fd57)))
(br 147
(k 6 27 0x11328e57cbf14616a509b534a2ac44ccf0a31d45448512a129282be95f31428d331661469d9434e45c8ba9a218e968564a0a7295899976394b494b)
(k 8 33 0xa08bb1042065742686d0b65484f9761bc710a918a288930c22065f872a9a0da3185d91a24421c2a45b33e1520a627a4c91d31428ca534a23a21c5da0613e20d550bb1d472a720b63e85293d1a41dcbf0995340a312632952474728332465544f86d13a0e43e8750aa0e25d922234c70c5176908549022060e22fc8194d264488550c667813e629465583b83998a204338e521428c729660cf28c2ecc728414616616cc50c531ca189d4e45d8bf0c64844087d2d414d1324a44893f2663948e98eb888193e5dc5594b0de214b909905249f12617c348850c223c574c74e4c504493e274552421565089116a18e44c8192d26652c959532b247448885176cf89e97e29628d4d0d62045984f9723f82fc18e2ccbf8a308e224a514c990565b48e89f0ce17e5a84c83897e4a4a69991564743396d23c5084510a33c72875176578a18a51722d4ab85a85995e3f9a205b31d0b))))))
(br 147
(br 91
(br 114
(k 1 0 0x0)
(br 133
(k 4 10 0x1571a219e928a497e1a2bf95d27a2e4628c7)
(br 137
(k 7 23 0x4a89d27ea684494a264594b5136282418c28a20d1534a394146c16a125650da2749999f29e144348994e43e89286054d27a9c9471061422599e14207f2bca50da484284a696a1bc4d89906f2743e8ee14202f97658c43a9a49495abe61c3692112e1f4989521064e557172176628bf0ab90614720cc50a15a4528bb24a2bcc71570b914733caf18a2fca08a919c2ec6395f29e4fd23)
(k 8 27 0x5d86394d0d24a44e4b523a0f44a81a549176a3a3607f46d4b25a25aa99332fe10e262529630ab17c9494d0a78a548c4687b0be26cc7050a466285d89626448c672922922848eafe25a0c52ad1d2425a44d94d2c69f89fb1e2e41368e8972d251cd117ea183451d4ac0d22143e96a9284ac949412862944aa362842d4959292ce53d0d09e5fcae92d272ab82843b92b1fc4c87d19e21c5c85b18e09ca30968a12ecaf98d2fe58c2582f0ce13cb08b92ae33c958bf29a494a912324a1f419e8d925474b388daae12546d4b05d94b4354d1254fcac9292a64cc9692128228e5345da625793d))))
(br 145
(k 5 19 0x46ca18a918a0d28691d2fe2cc338951560c7574338952bc57c4c96a2be5d8851ca2e4968d1)
(br 141
(k 8 25 0x24a8e9572ba19cb78a91322c249440c4948133d470d12c29f86398a0cf51ca58a395e5082d5475442064197e17e488a395f2c261cc0867a3a40c488a9276344b2a7217e24aa3857a3a3885796927e52c9d8c717e57cbb2521651632d4598af36a634ca925534a58a69769885d54d17e4ecc796f27e4e48ea8625216a9c8911062fc10a2ed4743457d3130e898579472be2a211d2d45490a678991a2314a18bf2624e52b04c49931c31cc531e4fc2d4cf0a35b4578af97653cbf947256a082fa2150d18e1fc4a8b95242d5250a547452442a9a4a4129176af8ee4e5310c724a8184343ba922e43890b25229a8e90324ab4840ccf28c5254314920653c2d4cf0d2a089590d0b52ec4887314a2546287709e21ca112b14231c4e5252a47b)
(k 8 34 0x4e8cf12e234408a531628d250f62444a8a92ae428b50fa59c628b314e31c5f93112b02c97e5788512254c948b318a5a45193242c3452d0bc9312c285a92063a262bd7d25a5093b0c713110a254c39130cf314928638912a5391391d472850a3a23ab48578a72ec29c4c5631ca5c82bcbb18a3382eca334428c0a11222a53928ccf1021c45c89298e474b194f4b44e49897e81855d6529a53c5d93b1664b5410bf52c0a6ad24e48e8c518e92a0627e5193b2962fd43))))
(br 103
(br 81
(k 7 23 0x236a391d2aa27caf86f1a2578b51031fc2a873141242284a498a1251f4478212b64b49093914719ca92162162aa8d975272534aba6225640c5792125a5cc4193117c46c959221452dc4789598a27c3a88323a344a69292725cc2bd3b1664b4ad93121c51d3d0b7256b389b)
(br 167
(k 8 27 0xa88a118a2fc970cb2a44e8930af8c525c8508e14c1523f84192e2344e8b91362bcb710e1392dcc713929a9d8c392548458cb78cb2e64856b0434a8a3a2bca096a2e44e95f2621c4b688e9471d45449114e16d1d48d0329322143d95216a1420961ec9c96a18cb717e2cc438b90cb3142bc9d11a1965485a9222ca53894b0223aa48164972825542d56f0976bc2bd812bea38754ad1b0a28cdaaa959410c51d55708b13f2924c4970ea5348991b0972561ec4189b13e2e42b8712ba2cc4588713a52c898992450b1732761d4b78a8a66494a49312964b48e9574f446c9289d91316546ca9113544b684392542c52c62967282a2892a66262a484b9254f444c3a9310af494438c74841ec46c9951c4c43d94727e41854a5a475030912364e4428c508e2066394714e2cc2c8b71061d48e8d10831221d4558cb2848f)
(br 171
(k 6 29 0x2d8aab5ea3a565349d85aa1a5042453106612e3b8af8ea23c51d0314731c4958712b18916d4b1252fc24573147296494b993308b57c57d492f6256a887f1225057f08f1ccb1a3627c4948325a42c9e939)
(br 137
(k 7 23 0x3d2d432ca91424b89b0cb1643a8c513e23c5c89595658418a5491b09713227cb50712bc5c88d10a338958c7494858571252562725596e24a1425b90616e2568d925106af84c4971252a4468c513a2ac5c92b13e5f85b51b12126654828a548890ea4c86318e4b84b142244265390429525a817254a363d81ac9727c1ec9b01dd3318e4fcaf14d284258531365b85a89f96e4185cc4b9522728193b1361d44195f122478628a92fd47)
(k 8 32 0x1694ac2caa5897189494af17e57c468958b228a488c092529a4a42a94128a2455505a9334ad4902d4a2a564cc538770965b9490b516c5995d17e868908a93142d5870c515257d3b16d1d4494a48f61521323a98e40d1b0a923c968929494e44d95b27a0aa91d2bc538bf4ac3a84ba0612546da710361c57d7912516e628389222364e8458928e22366294917212c4f8a70a961ca684b96e20c5f92d2725ccb1a8e1554ad3318e18e4795b27a26d3f09742c2162caaa92511b1c44189f2c656d3f2a62169089fa5a50457d3321a4a45b8b5a561eca6a620cb4a567)))))
(br 104
(k 1 0 0x0)
(br 66
(k 1 0 0x0)
(br 159
(br 99
(k 8 33 0x1471292aa484a39534c4554a49812425744c52942c574aa87f28a2d4408a91422e44686910627cc58bb09659cab94f3521ccc68af28e395231432aa5a4729492b6564a98cb11b4849292612e2aa8d8a926651cae8bb0e64e457a9a24606148ccb2525a45793347413a2a4aea8656c398659226a4c68832722729294729253c8e8bb266968b08aa92355c99846caaae29892129208f46c8d1651a41c52d1215148e94d13656ca8a762c2534579491065cc96875312574b78bb1324e4a391d2be4953d1250930674e4a9326504264af16a2e44e4b703aa72508a99220cabf858cb748499851c348a15541957127218a5a8b914a272244af1552dc1fc7546c3142a9252724f8488a88a8a724f4928a118a27a3aaee142078af1362721f8a68de242858999312c246ca29250b23158f15519c1525f8af1233149f14d09727cb732c11e8d9832ed13)
(k 8 31 0x45081845264ca8a70721442b8630a29032646912b2044f55509f1543984891a256578478cb254264ab07106588a46d2b27251c4f96e54828e4892b46cb488d27a12e8586313a2aca489325a48c3f88d95f0ae4b5030b229c40d4313e474a504e41a54716e8d88b0e62bcb1840a5650c9689f13b40ca923a9284e4cb05b9964c49924a484495291294742dd1305b99642c6311b226a689588b4b432c932762bc265032d4276818b511a4849e94316e42c9192b0315248e893314bf05a97e5c84846927a254a192b2061043a8551025349c87f2664b42f87316a2945c8912ec508a3))
(k 8 36 0x18a2a49d9a50e228c992a23828689f1575fc5fd4f2c634a9997b2be50c3d9491ca13e9e9032aa1312525ec40ae61ecc39692aa57d4d11a2668e881a424b48582bcab9972929195f0991dc5f89b13e204a187b2c6484498628579268984fa1614f48d2d05b28d2505489dafe11ac78bf23c11a548aa5a43d85298a11e5d8b5172129132478ee1262949d8e20bf294cd94316a2ec5c8a957c23416ca913b3148987117c24c9d95f28c2a49295f1222948e8751722d4af08f1220d25d8712262e4244a90a924c5a846a8a1f451942292272bf8a0a4247457a0624a85a3615e23a2bc5a9832524b53919f494c797f0bb1caaf89692553c53c8312e58ca6819d6914620ca28b924a0ee2887d2ae24a578a946c264b194d12e20c9f27a13311e4f4b29312365094f17614c9185f2e263c55caf44c27d0b2dcc751c958cb))))))))
(br 103
(br 137
(br 105
(br 131
(k 7 18 0x5ac3c9292be20ca385541f539284b710e11e628750a131e1d4488c528c3157113628e5c82e8c7a6616c5ad7d14766c51d653062d64cd3d14716a3154124e03ba36a3a52236518198632f666d390832dc28c51d3315249d592bc2728183795e5945c92916e49c5195607716a2e4a126e494c78a32064e42e4488b22064388195216a338c509b1d563)
(br 141
(k 7 24 0x9b89c9422aac08810915941dd3b08740c4e5a114126e5152b12b29a20494b1e276b78c1a4e085594489032763144789d89493b23c9298e16e9c8548990d25a828a5098e5184295124216c48851b1e494265034ac4d8508ea0530fa6294d24a1a45c83b16e1ac4b8429322aa0ac1d85b24a9586f0a32d40ba4a4ae8870b24eca11dc214a90a91324883793612240c632bc15292ade2fd47)
(k 8 32 0x1c420cb91221326282147b1332622e54b1521b45188f07d31c909272b642c2c8c513e1d44d8ab1222d4a10a91562d8508296a394f0e29c88f12e2341eca921649cb71361d4558c51222fc691270a59395ac6b15653c27c9b2425782625b8912a2505650b61c4a58a34ac29e51459caea8e4ca7663caf81f5611322aa30848848a564e44f8511651c43b84fb1616ebc85b8d6b8842a1a1ec5188f0a32fc23c9d96a29e594c5051922d085187510ac082d65788d10e16cc69451462fc47a8e2dc63899a76434aea621524ed214942d4b58c714716a2fc559412be49c9d9322e490917102818aa8b589f2bc958911022fc5c94531e4ed37)))
(br 99
(br 133
(k 3 5 0x47c9f98726e09153527)
(br 141
(k 8 22 0xa128c911022642989d0af26c2d8c50992e424415251a8e3383588f1463a89d8de2d40b29c8971465b82a8652061030ca359525744a5251271d45445aa7626cad04391e2d45c89127e1fca88b71361bc2daa393327e2445b85925c2dcaf0975cc938438770fe5c4a2a6e2aa11c9b94524e194adb06142838ae93f206206a3850aca49c5553720e16a3b86524abb84d8af1d463091067314314af11a1ac244a30991fc438314a31f4244b907526c1b42a88d0ea152488988ca4942c8e215210e545390fe2343286f0fa26c3a91e0c54dc4b8811a2584a89650c22a419d4d2e25149093124a15451d3f2dc93)
(k 8 20 0x2a2a389b95a4fc8b827298a9a9d82d5390eab089f8fe2769083a91a0769985d44093b5343b89318a5149b13d25258cb7933272306c094115b54454477206266b2854854d29314af12917b2bc4dada0ad63c818818d62852141c5542a22d448a721543147111a9da3e17228e1229d82bd3b4fca78b9a0e1222784c97326c41d9713e5497d494494a69390af15a4d90312e15a4784796a1ac9b91f49c20e4e4939475041c8628a2a8260c9b92707a1dc2c90716ab98a2aca2c68f88fb1623e9282309e19cb7)))
(br 90
(br 146
(k 8 32 0x204858d153c9c9212624ec5794725c58d1f056c9fafab193334216356c689cb0d2704d690d242274ce9b729a68cc786b0aa47c8d83951c1ac99ab213154c4c9474e451c3e90d27248481a5626285a4e10b2047712741c4982bc971961dc1a4930a24ac9485d1461cc478958fa514b2894a6215e2525692b0ee68939131264b7055aaa5649393111e17c5b8565212bc3e9390d241c4f98a09120424c970ee09a224629292e66054708f09728c3d94f27c27c4893941c266988811321b4205071610e449cc519c112a58c5484a9)
(br 133
(k 6 22 0x12e2a26359d12215a5595b0fe1dc47ccb0a128c4c5b314b5ac2b53714b1d4555591175fca28b1aca2aab985193e4ed4d)
(br 134
(k 7 24 0xbda9a2acce8511c529a4a4a888a29ac08754e4ad84e98a16c408555811fc4785b9464ec5485785851b5349493127220c0b69cab615e9da8e05b0a29c8d126245cac92924e4ec7309314646c3fac62c62a52b08f8b75446293125212e8b95f32c2649f)
(br 166
(k 8 22 0x11b11b11e5485489993e0fe9f95a13c57c4cd3732c4fd530cb63c4dc214a913e47c3d94711e20c77046c5b575196bb95253c418ce0659524bace11b4dd7b17345c27c49a0e1964dcb598f0ce0ce41c9c8992a4a38a128c2ca24c204ac97b224a928e5e42c8830ea2750309bafa41cb590331e53c4995e0b1a82818a115e5642ac818acb023453911751c392a3a9627258d072ca93818d4b0bd8d232c12e448723384f0970ce9a2142a0850a629c824ca117451d4b069214590be0890ee9c85d1cc23620c970fe4088f08928a47c2994607d344348812ac2bc9d1271062848d92913a0c4a3932196284ba8ab242548999271a228c28c932362584cc1ad1b24e4c425d1f2b2174838af2841fc730722364e88d93324e51c9f8af11e27498a42242a8832c7f17c5444eb3a2ac112508448b24c4548830692142e8a89021391a439855262174a3ada1411a4390972ac4104ba5220c9f8ab0724e4d12b4b7)
(br 147
(k 1 0 0x0)
(br 175
(k 5 14 0x94aaa53ca59035ac959a516328ac78aa8b72528d94709f41cbc89d)
(k 8 29 0x2fa29eb296f3020ba132256c7aca2ca998b09020e46cd510b599646d291292caa38a085d272838658a98ba9085686965424c518a58735ac5ed1b0720e6448b6a8e20ea888a548018a0840a36296949592669b801aca282258178ce45c2b54708120c112a089faf6282a794b2d241c999890998e68b95128e228568998972a212e5791b32c5188f33a51c428834842d69993f1465b58f2dc46c4f8bda425457917d02dcd28a34e4592842896d15227c2e98912e5445ec4f8e62723c8b189f0f645c9487917c478a08fa21426531022a722362644294227c8b88da0e5e467172236505470851721152109f2824198a152272a59370915cc4a4af14640c3b96f0b75649d9070671228b88b89da6e4f88d8734fc15e8d93951c4e43186293e45c9f8cb26e1f883883ac64fc835145ac06324d3912e5083131e51c42842a424c44f85113162475)))))))
(br 84
(br 86
(k 8 28 0x8a234a8aaa1a4409370454a4389851361b40f4911461e426c5b0aaa424488f10312107a21c4488d082136508910b630e5caaa2aaad8a315410450ada16e5f86505f89719628c3995955432c8115e29a3888f0412dc1056d0872845313a11b1422bc851211543889e8da29a4893f12e28e5198d5740578d62e8da32c2753123e31a4884894613d62c4e9270ba4c4c6a429283f8a59372043898508559c4784294216e604988715ec4f4a8aea11e3286588f16c2845f9466844cc55498a6eb5892ab25059503892949499)
(br 79
(k 7 24 0xc48c527249418aa5a8e5043d8530af57c5648f0731543149713110e42c3f94128c24aa3896234534348af11a55862b4213628c990a30f65f852d892624e41753310715e9295d0990a595e83a8e09140c550629962bc9711712e5f8658f219611f32ca39213143c88d08d2aca35ac1331f4cb1324081024b8a30ba659450f6214478c52ce45c0e42ea0e51c650af24a25c508371962044888d24c1ecb9)
(br 51
(k 8 24 0x92b322069e9952ca1ecb68a5a562728684e54122e4fc2bd475142bc9581aa824685194129e24aa293957428218a51a8e634ca9712ba4ac51c92acac882dd2b3325044cd4d17e1cc559721251072e5470e63285781b921494214b92165041561b8ca17e5049924418c579830a315e4987b22e28e1ed3b0c55ec51d4d10a0ee5590b15932c4cc6590b24a41d6b1032d65f8bda3628a31251d251262649105fa8e328a39022362ac49d0712e5c84cd172d64949f96d025a96a39832820d4b75cc4a46344493d2666449095112140c2bd2951c46d652f60a351d6d13b4e42dd6716b12669cc387332c16e9c9475044944fd3956440c1fd3345c4ccbda9a2662d68d9211028390b1672ee17c8b9471262bc8389924555)
(k 7 26 0x12e29a494bf09a5943f871055174938a2a8e264498204a3ac63288b90a2340518bf9425b967196b285b22e4dcca8810ab1dc4b0c540c2dc8191b2fc9d83f89120628c9311a0ca4ba5616e4e4c39370b61a4a687711e5cc9d89717e40c8f90e0664d85b8488b717e49c4d89746cb908710224c4c94d10a39846c3e93249c6595e10e1fc938810a124c4c8534ab1266588f0e628d07))))
(br 64
(k 1 1 0xad)
(br 95
(k 2 2 0x4f8c5)
(br 87
(br 98
(k 8 24 0x2c89707616c399450fa2ac838358f210a24a469072da388469461563089b15520c659390d22ea2aa929290a2242659b126e1149c8928e2448174cb05d41c0e5390a324c3487d27c0d21d44e55d3624346593d0a26746d5041454ac8f92726e57c9da360e29c8a2a421124f84f8894949d03a92b13e32c4e8c64e53109c8690a22359b0ea0ce25c5d2760b2ac96f05d3061fc9da0e2d65bc6f12b2722d84acb72ac4d8a78872362729b8b5abe0eaba93f05d41c1656f32c27ac19072be514469536c42724e89705b1b44287a28e2dc8305d27ca1)
(br 146
(k 6 15 0xba28d2713e25c4682703195f46c959292aa26cad1961332b43e8830cb4acb49450fe2ac5196e24e838278d10ad65c9309f09f4ac594912642ac20d2b28e60c41c5ba361062449b2965ac4ad3b12627c9d)
(k 8 22 0xf221449c49c8390a5b42144492911a569420ea2b55f2a2112c288d88d12b5644d8750e42449309b514284288ab1261f44d8832dc4cc8d8912da41c7700ce5b8c623406c6d2762ac2d89b1552724182886728e5b45b94d28c0ecad284499851142a695850ada25693871136092a081d46b10aa38932a22449902dc49a3641c4da8e5ec4c85591f2664c49e95504da364992229a5688d8b211b1b5290b75043a8a09451061065babe10a9388198f4acb90a127c594518ab0e241ca882362ac672dcafa8a2564989b036a8ab699513e29a5685b93912628c3e88961449c391390ba4f4569226880f53705d0de42828aa22a2ba91f06f41c122a893f2aa0d4228ab14226c6307f0d2594b728a15a2dc9932c1411d53928a28aa3883ada28eaf88d1321565b82ca8da8e2642e49330a4f4a68a32b22725585b2762344190719c28c9108527c4ad9511f2b49d)))
(k 4 14 0x1326293b0ba24c2a88d282534b394710e0f23f8d1))))))))
(br 131
(br 144
(br 98
(k 7 23 0x4cc624a39330e2579512da5146255715758c2ae928ce0ea4950305790310a1ec4789b146a38624a793751ca918e13eb19331569e85155546c1612bc4dd452a2a38730c095ebb9712b22e455a3a2664744995316a1bccb04fa7a8f85ca2e0b634c998732da61c55d3713632cc08ab11b474a99454a42844f4af2dc675270698a95d541)
(br 71
(k 6 17 0x16a2345083482e922548998c71a629ca98a128a5dcb711b28c8e92708521c2a434cb551c18e9693616a5589d)
(br 90
(k 7 30 0x2ce2aa224045504931724b4d08c724a29cad13e5e4494a2aa613408a568b90ba948489565483d9a620c34d1d0a31d429c4cca094d04a1dc268d3082548d21462586f0488ad2a25489f146a3851cd32bc0d29484b0fe4743a86f15e5089d04294b0e646c891562de52c8d8a118e204930891265482793a5b8ad94b26e47527)
(k 8 30 0xea518448ce1a4c49852bc9388b10e1ec4f86f0aa0209271d44d8a39422da3895e54412c55155174ad0850adab24f4b589b0f61bca111627c910ad24c1a65088a15a40842b2a24e51d250ad1be65846a8a0a11a6aa8af15d5144296e08116e624ad2da4946f88b24e8f85794524a5582b4af24a2dc9d04984998e2a85690a0a59461dc508af554a088b47c29c3913d14e21c938d3252504a39020af2b4518a118e1ec5388b0bc31c3d08565411a2a8a711621c938af5d40a71a4850fe5b88d82bd892a64ccbea3e0f4aa8a596e49c554d30cb0d4244a749426cab05519623e4289d08559c214ad0932845393e54837c4f5252b4538ab13a51c6516d1672148d92732a54c8b856a525049b8ab2962b65ac55893a3e9285796723623e9388faa628ea093722e4a44113e15e28e81a8a0ea4a44e8a088a2143792728463cb38568b74b41d4d3474b9))))
(br 81
(br 87
(k 8 28 0x18a24e23aac9551164cc40d1f06d46c0788d1360da128b70fa508c2aa224c54463cb50a15541e4c50854f4a288b1441841851f5c424e46cb52062344e861155272509455041644749c98a23a458e218a24c4689d28a20cc70a59032664ec8f86f0fe508b70852ae56d272e29681c489127284ad12d18a4f84ea4a18e22ca284d8d3284910ab16724c9d86f0b720c9289f1272b4308510932742d5471451c42855911d244d113b0a12cea391f24e4744f973266494568d116e46d29)
(k 8 27 0x24c4a4b523a0c4a091b14e4b4152568b525a564a5894a4a474cb056a4e3145388f0ce20c8e85f2b251c388439962d856aa624a4748d96e22c10246c38889132658b726c3084945b24e4743085328a2645389289b2a4459332366384a45b93b2b2398cb0e246c4e88d18e51cd104586d2a66293b18e4cc658830ea2d4a1099845a4e2a2a59251252a259c931534a48d8434814ecb511b29c469591320a1474c714523a628509520fe16a6299610224c9f1f4494494ad27a5943a87d0b6514b388f1322745094724e4749106f0551cc408932b229c244a08d0a3654893aa222ca588e9271fc27c498e20e26288d99621ca3a060cb2042a49108149c868a996e2b49495613919c4084947d27c3a92723a20c428910c21c4438d10832dc468df0a90a66385b8ab10a4e85a9422e21d44092711a31cad05aa7216a568a998e24c5ec8d2b251c1ccc540d1f))
(br 67
(k 8 32 0x27a15d51c8d96530211624aa38d24b4a483fb0657c515531795c45c51f0359422a44089d5ec23e62854a4a4fa9627a3d84742bd1b1a25c4a4a8e544d9851d3d5f45ed830de204c795f2a623a19c3f9632922755928227a9687b21aad8a591f23a46d3b0234548b752caf2b42825788b15a58cb291f1022dd2912d25247c4ed572de58c3d87f59c2b44888b21a1f42444187b1165083a93a154328508b73143145b9522048d96349c28aa587b06f1069d95523e2728d893a4a24e4e8812be2ce4e446d1f24e57ca08552b254a060ce46c8f11b23a4d8554911322a43d96313623caf8d329627cdf13d15b37c698650f626c2a49297246ca70df12218a4eca10de5bcb191b13229c8189b10224ccb)
(br 60
(k 8 24 0x9108e90a1d4af4f4a288107546c5a8be8711be31c4f89d2be2b4b38bea3e554d99274e4474b70814b431e5445087b0af2451d0af4b4204a92c6272698b8a3637d4711b0508e22b45b8c74745499d4dc23eaa94528e4b493a66434244214b09528b8614c709331424c4f4285393143497111a2a44f8ad0712d2ba8910ad34447d5511f4cc2152d2bc274204852dc35e62951152a281a4c545c2a227a5698e22c488df154314655643444e8639422a4658b72362d4a704f2da2344f8d314e28a548ad1be19529)
(k 8 32 0x4eca593725a45c3493324e15ec48c485531c2bc910b747ca1024cd32848f8c711e2dc329250fe1272844298a124998cb0c522d9111f16e4943f891116408818911611c4a584f91632c5793324e2043152516e5486583a94256893862a3e5555119137c4dc3d9030de20c114ad0912ac328578ea2342843790a1566583496e15e2a551081a4a49c990a922c2a44ec9137c40c8116b12731c5b9a61522b44f88311e6044596910a2825a8d11425c4af8b89222acbd9510568692a4929472e257d1f0aa95e5149e96e054a8edb84b3061ccaf96f28a4ed2d0af26c468495472824f4969a62c25c5371612e22146586723640c4789f0e65b4af88d2a215e6288b01f47534c284c52d42d4d14744748d9591fc18c698578ba20454a4e24a6fa963589d)))))
(br 129
(br 146
(br 98
(k 7 19 0x1746990b0d64b82727a13c5183597331c25d3f09d9a64ace79c13666948591d58428c9087707d24c8e9590e21a439133276258a5ade04c9522e45584b0d62bc5191f1c55f11f2425542aaa591b2664ad6b159594be84f0d6216519532be2fa9faae11e4844c93f30218498a4e27a2fc6f)
(k 8 30 0x1a65645f8cb2566243fa422b44c8d113a1c44388d09685fa9e1eca691b28a4e49727623663c8714e2ee958b595934ca9054d31272cb8d615a1acbb9790ea1fcaf0b5a8a54c21d2b276af84ec5f90b21c698962762e43f8d115a2744086991f42ca9aae23e42cc726605f8cb2b652cd08812455f063b228585355729e52cae95b2d22bc99a421669d8489a629c959614f40972d50b1a6378bf93325a31a4b86f15921cbb9972624749c9461572fc4c91d1a22b4d085496a2bc34d6b27a1bc63953266b78b582fc913324ac5f44b2a45683b91a55c57cbe9711a24c58318f29c2fcb90a94f41acaf0de9f829a5693b4f4c19a118f4ac584b930213a5a8d6ac617d2044893f2fc2b5310810810c66b4cb88517255c95afa908569534e421c9e8bf0fa6044689d1521a2b0859a56204909792c6aca4e11f2b2c487711e5bc538c72ae08f624ac8990a952c598b553c3f8a323a2fc93))
(br 101
(k 8 22 0x20442d2118a28c5785fa3a2ee4747716357c59c871555245855916b52c5655710b574a98bea9a4e442d2d14d4cc4fcaf8a313f2bc43a7a0ab8e619caf87128c3183c9312821221cca32a425caf0af03f097314399410ca548811a29e8558174972d4518630971c4378af12b315211651022d42a55f0e62b4558710c61bcbf0ad12e152628579561525f8578a959468aa215a684c790e8f89f94125a4749c85f8650ba1e43984c4bf159484ad9412664f8b512131416a2e84b2b4a90bf52517)
(br 141
(k 8 27 0xaf0af24233e2c2a586f13253d4551c51d6f0b5296a0814662851ada54425db329ea385490216aa08a38de59428d6b5541d95144392128255459a96698aaabe306a48aa94928251453a7e4c45550b276242ae8c6a9a15a8b852d834e411e488ad2721bc498b913a5240a6ad665c3ca2e4fca28a711e25c959794c4b513b28cae8c523a57cbf0628bf2cabe94710e63caea4e2ea4c45794b0a09525a88590a2ee9f85a8a92fc2624895d2fe5c56508d4ac15261ca58a12fe5e44e98918e2d4a6a42a385188d5245255f0b528e2a231cae8bf24d391473062fc5aa4e2ee57c9c8792ca5cc5f94b3151f)
(k 8 26 0x3a88d12e2a449d3115642d75122085a429e98910e5e4b691d554a888913a2d44c54b1275242d4bf27e12e55c9887b31e24c599471412621ecb4ada4cc638c69334840a31d5754f41d46517521c4e85a90a1c4c485aa4e14b2d4ab0735451f15f2a22349395e0851313143f8ae9411a25355928c5f84c9522b4ad8b28b317e614c58932fa2aca593f09d146629332a69e84e8ad0a9314551592824c4cd8630de3444caaa514264a3927191474569490fe56ca296a0b515e52c5587f2aa524a3126968518a68bba8e504a909929a5aad64ec1323589304f9526287b0bf5b4a489d27627a9384c98e5651713d29a2b2534534a930a31ca0a3e18a8e8bf2aaa88b297d2e62aca09512b657c4292729651c3a9a69c84b4598b549caa97712655cb58d318a2be9d94f28a2b52b))))
(br 133
(br 149
(k 7 24 0x2ac4089384fa6e929522344fc3f9272fc5086f00faa2aae47c9683d1024c4a084392e5488324a10a938428b2314b7026e53d572de5d49396e4ecd317e5c8d10671324e8494a793b142ab8cb14e5049895f0ca2cc5f8a32b42ac4092524e284378d11721d44e9222c61e42a42dc5192e0fac0aae2ae24855c692b425d6f12149c32d7513216e4fc4b97e0a355c909a624e5c96a1521a22b29b90a1dc8b)
(br 86
(br 111
(k 6 13 0x24a5545c92715931c54c9e96e0de32865afa14626c4fad62629494112725a4849889929610e408ea11f5653f)
(br 143
(k 8 25 0x61c5a89284496a4f44185aa4e5b8790b524a5f8548b52441a48112527a5fc6510a0b731c25c3996a2443d0bf12e094ae8b30a91cc4848709727ea5a3624a13e3493f63c3a88b8de1710b61e4c70ab9252d44886f25c5358d2fe2ae1349e9412a2214a95641ac5d4495a129e2ccae88526220d212362ae59c9b8b352c52d3f054a363c89f97eb582a97529a26432825ca5885534c788124a2cc4f8b1a4e242ac81ec692dc46c792d41cc5498e338928850484b70de4b96a1d42f88732c31c5a84397e20c3987527432c5a94616a2824fc1bd8710649c9893b4842d4bf08713e0e4468b317e1bca313757415155ca0953276aa9db34a2ae504c5b265ecca93f13a49d3d0519272d49e98f1d40e65a8c70de63d1b0c717c1cc4b91b1122646886307328c1a4b30a349c1a4bf4945305192e2dcab)
(k 7 15 0x15546c5184c8a352c2cd2714b4fc4dca582654d25a5253f14f4942962fd4d49c49d5909da623c96a1662fc5a84f53f32ca092d4841a226e51a4a2847501429e93b102265550fe194988b52a4c2a2e0b5534ae87527a242928a327426e11e2da4a24255d5513746c2dd3f1212d4c7)))
(br 170
(k 8 25 0x2fc9293b0aba4a60427d8f29a31450951282524525314dc32d211371bcb3865a5a09da628d98f13e55cb3a2e2964855911b31c296929be2764188b96e27e45cb99651424ec9889f4f445c49557276948b182fd4b2a632c58ca316659c8b84fa6e2aebb8a5906b58494a32ce9d81632d4a318a2cc5c84b3666349094f4958f05fab29f88715731c2524089f0f22aca794b0b517e5049e93f07328c429522362588d10e236598a11a224a628b90a331d7d11b11b28c6f09092e694a596e25a2446387537d1f)
(k 8 31 0x24a2146f91711b262484ac8a30a34b4948be9be13746cab8df10e65965091296a488d89925a1bcab96513a31ca4a2eb884ec5c557494908c729245cc504fa4a37c831422dc3160b71a65d4b2a9a1e4439211326844598f4c43a9610a5a4a5c95d27a2a5272361526f8770834fc4c4a799624e628c714518e52c5f92d16a5245653b27c484a6a2eb1849c2148b16e2c65f88f17146d25157634b68d191b1562cc6389f054a3652c4188523c20d7f0de27e4c4558992dd4d08f0912fcab87b1a2314508b71565fc1cc8310e658790b507d18e4dc9388719620d250de2dc8d94624e0ca27d650aa13f29646c9713222c5184b96e27e938792d41a4a11273442445191b2744384852523621c4e90a122598a59692925ccc518e3384b56326e32c6397f17224a8d87910e3a82442524096b26e52cbfa4a5488308b2143a86f16eae80cb146c39522cc418ab1a29286f16e9e825cb937d1f))))
(br 139
(br 101
(k 7 25 0x5546c25c5488fa4217e4896a17e17e8d8ca0e625c7913b4f41cc4fd1b11c2b45aade09329c4c86f21a4ac4791d5ec244568e20ad2a48513b2364ada513b59c4ac908e1a76ac84a47313c46c9e8ce2623185552165c15a538991062845589f4cc4f43c9361d4628244bf2365bc509532661e4908a70de26c8b)
(br 141
(k 7 35 0xc516613929223c4487d08a1c43c9571a44886d0ca29c5c9322725684f0c20aaa6e5a9311ccc0848aba22c2dc9d11a23a939212fc4d8604bf29a5cc9f88f21a53c9c93715a548c09422aa5d44e96516a1229c89ca1a2343389b15a49d3b0c52ae638ba8c71d42a485)
(k 8 24 0x13306f1271d49c87931cad2ca34ca284d92b3142a4ab0ad60c24e53c3986f28e24c9d95b14e25d3d59c23e549722d447c13b2449f96a17c39927062a624dc2fa8e18447a721c4328aa87f15434c6293727a1b42fa8a0fe3e8b915656c4697e23e29a51c2fc484732d44290d2ceb593705f4f45ed330ad2ac2ad1d09e9a624e5aa562ae27a95a8a2562ac4c8a91f41412d4bf0bf25c998a4a4e4fca98ab18e9c89e93609b4f4c52dc242534b52664ac3888b1552f215a4495226c4b5270a113653ca48c759455d4509ca56698650c73144e4638d34345348691e1524887514510a1d46288129a4ecad8d10e65053d5645648695d116194a28a2a7a3144f88305497e4c87511a2e44b89113631ca682d54d32a2a4629454849d)))
(br 143
(br 95
(k 8 22 0x10220c10220c972dc4e89314b2760ad2dc9d95f46c3d8e613c3b8b318a0e6144a307d14c2e25b86d0ee13c484c50d23c82b53f2be5ec9587b1064743c99627c16e338971464c8b90812563146305b8e612c62839a7e0ce1d9670b518c95829847a362447b07e13216c5b88f10e4ac7707b13c65819c990a2154488cb0ba23c4683e902518398b18a64f89f85555709116e348a31541f42089109a224b509e8d29581a4b506714c3190213e0d2489390b52dc9588713ab284884896a0e4408a305d09f204cb0cb4ac650b508116c0fa5a9251ec2649f04f8fa298928c61e84f873314972a413e19c4795224a0d28d9510ee488939461523989b89732c378930c61312d49285524225c3888f0e628cc50259321bc318931224e82451b21c27aba91a0f65c9160659462e4670ae4dc4e48b0ee2dcab)
(br 81
(br 86
(k 6 21 0x928388a885d24e1d44f8816144ecc386fa6e27c999412be4fcab89718e08e5a96b56449c6725a2984984285d11e11c4b8a60a64385f2a42148d1561be15491)
(k 8 23 0x9d37c344cb01cc298b25b8c514d2ac1454105123a4c85ba4212614c2f8b311613c909271563384192519624c428ab20408214c730ab49c752d44387113e07b23622c9da72132c395523a27c4189131c16a2dc5587118a299421be46829824a4e5470455748d98a0e65a91218a14c9289f0e2274309260a6378299320c5242b88611d413a4387526e2dd2704494b196b886f1734cc1c49924ec385b91a27246c6592b09650822419d393145a89f2ac125224b70e228e939a20d61c4508239560b25b8a38b720c3151d0ab2d4164d10872cc55c9f21413a558a1244af0428fa163244810408fa594388890be1cc12c39a4a0850e4c505351c9f1420a62883e88a21c12c2998e18e4fca694b1962d44f8910852ac21ca124c468498471741222d937102598298ab2dc0672dc7d1961c4328912361568685d16a2345993d4aca9))
(br 111
(k 7 21 0xb309110e4841bc49887122194ad4ec24d8b15322c24d4b09123c4183a92e0e627a488750a91a25784fd3b08754c2e9290762049729a1a2b288b11e6584ec7510622c498b331c2bc569321664e83d81dc6952cb715503d52c0f425d4b21c9e8553665c82ce9d90e4859d17712e2dc1984b9591ac554af24e157245631515949c8568ea274ab)
(br 99
(k 7 23 0x15aac90e54c299332ae62c5b96b0aa95a1c42dca8955236604d28aaaa6b583492d3165049b88d1ec999891254ec2b4650ea16e628418c516a2cc5b91e15a93a420b55657b0a90872dc8d9254e42d6a697b27231421c56a4a544a9a7a2365349285d08715a9d9321374848b)
(br 90
(br 172
(k 7 26 0xaf07a908771424e4a09650733442ac359021343e8578f25b8908f606896ea5a3a1d45989d07323c4583c9390af494c513e376488349510f227c998244730d2315212a40d29382d293a4a5d496a421e44855512747427d6d07357c1cd5107914d484658c613a5441c84f16627c9d8912bcad)
(k 8 25 0xb692729218c25c2665fca92aa1754d0a951d210f20ce458a395e1b7554a59830a6a42ba86924e2642e2a696b3422bcba8992625244e92928eb687546c504a6a5a14d46d6521a474534989550d25ecc3a721bc5f48da4a2c62a4988410af4b43c92b15719b0690e64b8772624dd1b2c623c204832a6aa8a8a662749382bcad28e62ca79630aa49c2365c46b0f24cc939651562746914d5042a2aaa56a590d05e46b08290a4a236504988a113a4cca796312e4ad390830f23e895a3a5b81acb28ad3420e4449791a43a95130e12e2243aa5a1a25584f1022755f0ce8cb2a6236928732ce2655502e492aaa4c5215d4a495f2ca4e49d91d282434c5))
(br 87
(k 8 23 0x4eca993312e16c9587108a51c4cc9584512c52c10a4f855c5d5549289e9526591d15751c4e98a18a498438932b41743148e891215511932ae9388d12731214c8e93b2fe5c4b5832cad54457d552da27646a9a2662443a8344854942a41bc3689f2626292532c21d3b4e412c2d2484832be0855c54b55c5ec630854cc4ad530349422148e8a932c24265a9a2a652d252dc214152568cb16e9081104e4342b5250ad2442dcb888b2561e9390ea8d80de5990e0764988b0b610a298cb0ea4c86284fa4a2445c87513a49cab05495a0b4688b90fa24c2a4b701b95a2a28d8aca4e4f424c458891a4308548a60d26890a2aa1a4ab0b90fa288a105592552c3c8428ab4f49914b1252ac2a4929270ad2dc95a420a94946912b2964c80e2b890a5042aca10b6b28b886959c451591d46b)
(k 7 18 0xa596e16e2724b92523610a2dd2112b4ec51d4d12b27624c370694cc4cc7319c4aca680d2aaa5654db32e212118d1b045674ad06b2ac48829e90a361cc62835a4a0d6259671335642964590e11b52cb712507b2b45b8872364ad271252acb30851324cc9f05684990a5d4458c50f45588da561cc2a659cba95a1389f2e40e6296928850dbaaa29a5b85f2ea1952107b16cad18a23c1a49f13b2ac19c8b14b1f4cb)))))))
(br 144
(k 8 33 0xa5ac22562445c96915a2143999f2de62ca59632665c424c2b45ba8e1bc3a8d32966acc697d2bc94aaa5b432cb514716163d4f04dc62b025dd553622fc4e8a929e31cb0a7e31ea8849870d6113a31cc698327e5ecbe8910ce25ca89712da62cbc9872c623d8f51428a578752965bca398150415e4758131eba8aaad602bc5485b554514d351c545331775bcb494b26e9594f147624ca9852daab8628ab95aae94d095824c69aae2965f453cd34ac34d9b0de61c5f88f65c4d8998ea18a515a50b08b34ad3710211e48862b12a38cb1792aa56a4a3422f29b86f31a28a495612f64a41729298557456856aa22bac8892ad25d4a694127e9d852d4f26e988df)
(br 95
(k 8 24 0xcb28204c94151ca924e4fc670b21cc5691d07f14e4fc5ec9fa624ac378b92444dc21cad1721dc450698ee23cc50a75242b4938b709115a3142484f51c9b88d0e61fc37966028871196ab8ee19cbd88f0fe4fca7927272234409160910732044587f0911ec468872a41b4691471149c91d0b20ba5692716e5246292e0ce4e851d25099262504568aaa5652c5ca9229a6585254d14950406ccb24a49d3707b13f32d290a39225449b89d14e24a5690d0b34e46584954749c62a7628e49ca09292564dc2b53b1bc24a13269937244628b7474b500d22ca820b71cc8112251c3c8a79a60d234c6d12b4a44596a4ec1a49898a18a2444c8fa2a28e82b4892762644892529c438184990ad26e5a8b71165c85b8e208e5984b91a4980734e53f15a5a854851ca92443791d15a2d43983f11a57d3b11618f4fc4c9960b524d2b14749ca3)
(br 165
(k 8 22 0x5544dc5ba9a5e4a398f2ba2e2ab82c28e95e19c16e9b96aa282d4b79b130e58d1d2625c54911d137514448a3a7255cbc94934ca894125257c6f88ea4e23a5149d93f0ea2b49396d2ae574bf9632d6204af9752aa5054f2ca0af1acaa8b318f53c49c3f92e56cab8870af5142dc499570b3514d317f28c4e8b2955322694519812c2544af95231e9b84986bccbaaea28b334e5a45a99113f474688ad0abac25958f0a3604a8a8e18129259465afa2e45dc932e22eea29392622745b8a960c30ac7a822052b1370c21722bc568b551c55d3b1372dc1e9c91831fc2046b094b1e98830a720af2e51d13b64467c2bc549462b4358b1a621dcb48b0aae2ca4093b1c4684be96529a16aa392223a0af584a68ce53c9495f16a0f448a8a0c64eca384fc6b24cd1068a8e2be9f94f5ad25)
(k 8 25 0x5a8504959370ba12c3a8b53143983393a5ac568a3932578494af2446884895205a93f54438b06314688751222b45490a2823062987f252408288a918319c4e87d0852644881515b1d42bc8d1371ec22ca70c72b4264b504b07d14d3f13725640830a578c52ee21c4b91d24ec18fe2cca105048123ac199614719c468d310a32caf8de2561395141415ac69b063f850b5a28acf95e0fe428a0b224a48e96e14707f2dd2b1a223c4e8cb18e1f4ae9650a94949f892a761cca686392213a3a862a3a1554fcad1371550da525411391fc409911a615a548a111655cb513f10e25d0d2524982346995118a5945056b13f3425dd3b2ae152c795f2c6c18a6a4e67c598508de26e5b89fa564a531))))))))))
(br 91
(br 104
(br 74
(br 111
(k 5 18 0x15e8f88d0ab4f4ab93f11f49c56896b2a57c2bd4d0fa20c4f891a6e26c2b43489b0fa85945)
(br 105
(k 8 21 0x8da724a415eaaa6e54c52d6f13948caf9430674acb292d0674f44dca19552f228e969292664ac9193d47419d0b15312d1968e9231bc27a3f89986112c2f8930ee1a45a88515f2726048307f21c1a48e93912e3385d4612ca0e4838a527ab7a2e12d2bc48d130be5d4a594922e47413351caf29e9c8232a60d21fd4303590e95853a7a5d8a48a110a4e49985797655ca392325a45c85896a56252898428b495e9ea4e28652c52d272d2554969492b213c50d5f2a611b252839530f6594aca8e25249d2327a55c8591e0b1a8625295a2e1eca495107d44ca58890be4f44f50b15e23c9f)
(br 93
(br 147
(k 6 18 0x272899072861a4ca92323e474cf8918bba0e226a68b6ad2bd83f9694ac5ec8e92325a2843c92b14d6356514326c092a6a662265183588505e26c5088f25623e5e45f2d408f48d431461dca7)
(k 8 29 0x16f1fca89292f63369689f15622e9f9472d620cc388f91d2525ec9594757c57823e3f90e51c9c8af54c58d7303516b2be8f84f306a585794f48c1dc6751f2d458c5bc5255550c96894a9a286b394711f27c2588fa7e2528383489e8790c25cc5585511a12c9fa3e358af296b48919532c64d8a307b11d25612c2a93d12b50c2ac7b04b45c9ca3e5445389b25220e91a6602d90e2bc1296907a2d43ca3e584309512925b42788514e60c948a327a4ac4d8be04b51f4cc54c3d28e25aa295935e0aa8b8792921c8c6ada0d29e81a47b5a450c8b9390be52c658af13c47c21d7b48c5b47f16a21410a1e5172721fca723c41c4f51f27e4e42796d25648c514af44c2c6948610f2624518251655349587f10a2568f93928429c5787b23e48c5a89b0fe20c2f99130652ca4883a722be45d3f11f2da8988fa5628d1b))
(br 139
(k 4 9 0x2144b89b0ce2ce44d2706716c1a42506d46c1a575)
(br 133
(k 4 7 0x1291f43483ea3620c1e84f)
(br 75
(k 7 20 0x42889a5207d20c392a226c1e8411420d21bc1c87911f27c9e86314721c47c8f06721432d5309f41c49c958a113e4f4832bc20e2d51d24e19c95895a3627c3d89b4e404547c6b1072d419d1b13650c3f95a0491c4a509f2045188d)
(k 8 23 0xa20fe48c83a4e554a282887224e41c8fa3624e4484ac258a241c8e8831272045082511251829a8e8a593e25699969664b088fb0623a8d84f2da51414247d1d15628c23a8f8969b88f94d2c2524b28cb28aac832d3744c14b27c9391d26667cb9a3e5b53d13755c18c958892ca4b44f86b27a0b44acc494b14f48c1ac9f12351cba8b5a9a28e8da3e28e3491d11d2465d4ac9651124b49e94d5b40dea389f08da8a9b9232568981428da6e28ca488715610cba86b2b214249d1327a6444489e338a392320c15652d2b12b48cb983f2665848d88da9a29a46d1d28a11b23abb894a469b95312b57c48d1313d20d3f0b29a125a4fc9992729a1440ac8909fa7248c9b9474a4b78722140f44f89e1064a4ac9132ad0706905a5543681b2a21e423c1e46b2464b4aa9070fe318545070fc1b4839510fe4e4872b4af)))))))
(br 90
(br 137
(k 8 20 0x41c5153916518ca595109ca8a5591b1452ae9592712b2bec797923e31e515290ba23e20c4a5394948583f84198151c1dca2a7254cbf84f07b28ca585acaf0fa57c4b8428d22d29383fa963584987332c20d0b0a79274e44b13f24e4dc988832ac214214690ba4da9a2725a49f9230f62844291714b12c0f65356b13445c9b1654ac5d50b14728a4e49194b2564dc85a524f8508812ea6846c86d0f2564a89392b417c57cc3aca52c919732564fc1a54516d49c284ad1453645351f1794345188b8a124a3c85d4691364ac939250428d23f85f21a47c519122acbb)
(br 166
(k 7 22 0x8d87b08913e398350922842283f902564298ac92e10247cbb28a35a20cab08d8bb0f62bc7f28e27c852160491f4204a314223c5688511255c1fc4f88f142214a888947c63cab04994627c1645d0d223e5094715a128ab95f5648594552c28e2ac9c8bb266518c713c2bc2e835902ba89b9361022ce26c52c8d89b1063983707d12c47d0d07349447d0b03e87336527156518428be0725782884a13441c6915a20917)
(k 8 22 0x31847c83a5abc8930a2514c79630b642c1cc2bc42abe17c538498d214428aa192d2624949193915e2e29b90727c45c4f91f31a46c6306326e60caa94510a29c22853926a8824d3714e4485946c939034a864e56324eac95111259c8d9075d47917925c28624e45d2314b0aa3493124a4cc8d89b9632e2b687b15942c7926c23a4949ca3e26ca2a5215e1f44d95609ca0e1c8319a64942d96325255c9590b2944e46c88924a1876b4810fe02447ca110a2e22be4c496a564942784e41ca3e4f82704a51b4e50711b2ca5644b12b49c42c671762881fd1f24e14ca990b10623e5d87e10207e4488529424c3b8a989727e4ac5291220c8584f1765588d92b07e4a54512726ca3)))
(br 82
(br 108
(k 8 21 0x15710623e1564a52b28ca78c711b4dc1e8630418c683895841946b383f8a309e1a485ab21022960fc6b10a4f83591d2562ac51a7a23652d47034a0e91841841a7a4dc6154544c44c8e92b05923620c83896a5251ae205948c9393127a5d46382ca3e4dcb091328e214ab90b21c13e2ae958899966c53d23a23a439072368b82be9296328e14cc397123a2ac2c82511a4dd4b0850a198e22650ca794726e4b8d2256a5889a4e2bd3d0620852855d00d64ad171a44191d4f4168ab3124a4c09512ba5244908520e55c8d90b27eaa83f88521cad)
(br 46
(k 7 19 0x9e98e22e27a638c20c41fc4903646c1fd9d1290c251843ab218e2bc52d0723e48c3f12903f4f48b88b89e348518c725607e5792522e5641ac4d8cb096164a383d1464e4698af4f430b0621648c8f90722e21cce90a0612bc214d311f0f4929595c423c5785a13d296698710c24ac31c7324e26c6594324646c6303f89252c6993d2e234a4f48507a10a2bd2515a18513)
(br 105
(k 7 21 0x1644b51714541c2d9370aa31c45c7f0438b21294904b474ac88e8af4f41ac2a85b1391fc8590612e1888388322e47432c6b1b748c8d90b14f2a250cb793d2922bc358a2ab255ca5a5615e1844791d49c730ab90628a1648712b0fe27835a8e1a459452c8341c2d889a4e4288993d2524dc3d91709e8b914e429471422bc9babe0faa785b18e1063f8898c22044a48b912296478a5a3a1e8968439131644190b28c18c65899a2e42c9f)
(k 8 20 0x23a10e8988f8ab88f84c45921d2b52c52d0709ba9625c1e8ab13c10eaea2657889863ad21cc9f0c707650c1e8ab2aa23c2d94b2b42b4a290d156494958620a144c5514545c44c57861c4754531c9724a52c5585798347c08fabe50d6b29e4dc2d98e13c258ab1fc4752707f42c2de43a569e850c6b06595a439072ea5543194711210e92ab228a12e4a443a561fc8381ad3d25241cad13e4288388717307d55d1312748c57d5915f4f42d83120c1ec47411d20e438b2308312bc8d89b12e2044689f15720c4a43f90a50cac84f8aa42ca3))))
(br 178
(k 8 39 0x2c90700a4e44793f13924e57822a3e37c1443197610e4a44499127a5648585924652cb998509a364338e608a0a82113609ca262889b15f49ca592314614d2bd1f1bec485d12b1be5c83f8d324642c0e8971b237c109871364f951214139251171c4088530a304186728c890c645c4d897145284214212723689c85790a42c6f92723e1cc790971462481be2e48522e10e838fe1241092304e14c3caaa10e2e42d10722e47c939752b24f46c8bb2aa4e4ab06d0774943902ec4f9511be1b42d8710d629c3188f12625c852b20bc4398d0be3f8270ce4743e8830a61243c8890ba40869)
(br 186
(br 85
(k 5 19 0x3651f4f4acaaa284a5861112112839130e22049c927046a3e34c519071121766fa4a5344d8af)
(br 28
(k 5 21 0x469b24e4578931468f8df2a215a858234d941c475270ad5e4308568e2204a282a9125c4a6917)
(k 8 39 0x8708fa7a23e0999632a6349474f4929b252c8591b2b249ca49072ba4e4968af09a4285d94204297631c6f8af4f4ae91d0fe24aac93925a3c95a10ace84294d22e5643d08b842a3e4b46986d1b242c518c74f41391d2041e44382212b494839871be42c1e80502a60cce84d06a5e4a691717437c85b1a1611664c4a39590429285914212824a4747f4f4b90d308d1728f9075440c68f8c71be42c838a617245d7113312e34ca588ba565645198d0ac91747c4b93913652c9581a495a3e52cbb1022bcad0a137c4b499a0e53411f2ec959614f4578d3146524ac90d2724948392d0ba4299d11729a8597123618715483881272a8847d3d2e55504291d2e405d21c4d92523652c3183d0fe0855510242c899950e22cc4b8851546114b18721cac8152e26548594d22e084349131252348905c8d90f21844b9711be5348d11721545)))
(br 68
(k 8 25 0x494a2812a9608a494be91f29a544b690d44c3e98515525253428c85174174590854e48e89f05d2ec1810944294513e5c91d22e4e5c91451e4215910b09422523f850b664e41e85d9561e41fc850d25142851322e474550b088528e48c8eaaa1551fcb911b514ce822a9a28a8b97108d44c34ace0c0a4a214509466744ac4f8429422047f0d229aa28af8f217255851c9c87f1762e85921c8e82a91ad282a8a111a5149b92722e6143c8876545f41f4578591144686c8c62ac1684284221c4086908517559)
(br 92
(k 7 21 0xee0a347cdf0a734c1a8aa81ca4a474a6a5a0fa268930a71be084a382e9465142289b19125c5690a1022b447c7744c4f44991f246474128492aa184518958ba0d4108511362ac1689f0725781e96322e5c428842a520e426887092184a28428fa47585)
(br 81
(k 6 21 0x37a0e2ec8e93927a4ac859271be47c4dc57c534852349c92730a1642b8af0ce4742bc4507314d4a50d0df1ec4984ac85216474369023f89485a0fa558948ba23e214958df24e17487)
(br 162
(k 6 16 0x2289ba728985bd1724653ca393f4aca18b08288af2664288d18eac845c855342344a46589b21a428a39b220c8713746ca5820c5d90a1e49c83514e8380d45d8aa348df)
(br 62
(k 4 8 0x2e88d1020d43484288aaa913)
(br 137
(k 6 33 0x9703587b0c63489307f2bc850691b41a44f05a0e41ac5d11f1241a4ab0710943c8928aa0d44f93133a15e6389b2ce284ad2ba20431c8d2565b4868d3)
(br 70
(k 7 20 0x4f40bb48cad0ee10e60caba3e20e5248b93d0d3176508b312627c850d946c4f4df04390a4b84b8be14210e4288a0d92b46f93623e34c4d98d20e0e4a48310c21b4a691b1be24ca887917492aaa0f22b22ae8b9490a222e2ec8586d246184875544999d29a5c4c7)
(br 26
(k 5 16 0x6917611e2ec4d9422cc57cd908f1ac284850a137c1a44508729c5589315e49555)
(br 64
(k 5 18 0x2eca989e95a24c5389713e26c8504e06388561d551740aa2e8ee2b2ce86f8a627a928ab09ea4a36861)
(br 60
(k 7 27 0x870d22bc93a7a684268ba36407322e2141a48f9760c62e9515549391b0e498e574a593f2724c49b92b20e46c9392d0da54497154128df15e1871360f40289f07e4ac4f5833644b8ac93d1664fc9591b2162bc8531a92860c438aa46c479172a22bc7f33a5684391d33a1fc57995114b8851)
(k 8 31 0xfc6933a4e46f8970feaa8af12504b8fe29a1832ed3d14e46c9994b1a44a55706913c5090a08b90e3498e1760882290b37c21425021c5511e13c9ca7a52c8d9271261fc578ba5680bb25c45c55c871be4dc8d90b24649c6915723c5389f136428a10ba2bc2142504b8d61be4989f1421744f5870692ac1c44311b26c128429760d65796d52cad36404515a58d3d2665249281d33a1043889b2e2084850ad4b4ae98d2520140a8310921544d0438711145d8a713e23c638af136a884944784d2a26f43395d1be2bc6c95a1689e8830e42e21a4558a70720c888a4392e9285522e1360ae3498e0d21744908737c1aca105a368438551444f431c21c691b22bcce8ba1b461))))))))))))))))
(br 105
(br 92
(k 8 32 0x17e4f5171130f61dcc29532665d55714a494a585b23631c57885a4e0c71372920e29292946caf2ea1ec9e86f28610a8b92d0aa5bc46d4b06f57c938a491761c525230932fc45c9192714c5290b12537d471562aa2be12e9b94f0a52fc62cbb91b2a6b798109351c9094b55cba92713749445c5fa8628e48cca8632e24dcaf92915e6fa562f615e8da0e1255245788393d52c2852117e48c96a3a14323a9e88ea9644c2154714b0c449d6312d6046388da0e10aa8895a8a20c514578c74c457c490a290a4c45486718e518419be2fc9297128222e11d1bc44c7f2144188395e15e338990ba1065482e98e2fc7105484a288284af12615642827a2e27a378b594630ea5849a0e27a8e8df0772fc4509ea2e474c092d2864cc9182ca160c4898451465c4a88bf28231c92aaab28e5)
(br 90
(br 87
(k 6 17 0x25a29646c2da8e019ca12249495125a9b88998e26ea68839069c89c8a3a269384c5512ac26ea09712be4846c9290965948692d10649498a5623625283a3a12148c9f)
(br 52
(k 8 25 0xa581089f12618c1a86b22652c728bb204929390a7214484ab13214b27c42841a4e102448bb0c4224550851022ac4c86b11252824c671761644289f1ca4a8988a5a6e204898392422ec938ab09c94e4944c86b1562148908152441024c354c44f84f12a252408412a40e424ca91342543f94f362674ac97502ed5353c1cc771741a8992960fe53c9593123644d391076344a43196d34a3948691d216265a1094a0ebc81fca5a525149091d2b29b85b4969075957f09527252cac9373425e56f1132720963595322442d27284254254670d622e494bf09917e1e86d10a27c514790891640944494b10a5d97908931c2852115214f28427ca392a5149694b24a1e4908854a45b5071ca13451)
(br 152
(k 6 22 0x3983b9c124e8989314e24e5194f242126264bf15f29e54ca38a34dc1134ad17296544a686727223c528a310653c638a9102394938fa2525585f94f12d49c728222be534a590b1134dc294451325bc4d)
(br 168
(k 6 17 0x498a32e257c0e62892151418d1d2ca0832254d15613e23a3e8da0ee4a88592b1562549390a11444c2893229420c398839274745d92b13e2422164fa6e1764ac9b912156bc8e50229b2869020a549c9b9452664e549)
(k 8 31 0x1cc205611061249294d0ba2645592d1261b4428770064791fc25250a96358a590b23c4a4b095f28a49cc094d21a49455a2611e1fc2f86214d0ba508fa1592045584ca2620841d4b1ca2c253492947322898a228c4a852c939531ca4cc49cd9216a78bb28e44c9b92b24a684bf8a312a2ad21099242226528a312a3783eae210726e1bc6b09ca2e63c9593724e8992d07f28c49844d2924e48c9b889a5650c8685f2b252c2d94925a24d4f0d91762ac518894843956f12aa082083985d09e11223c2d94a1b4a10f22685292325628c3c8991172049090d29629644c4a895a2e9b826e395892465094928e17c418d925a23c3b899134264c724a4f84f89c94d2425947d12b13e4e5170f20fa5488b90625a938a511e2544c97e0811566c86321a46c899450622545356115209418c8909b8e694845129142142898950722e889b2215617e94a42176484510448fab882247d49579)))))
(br 82
(br 80
(br 111
(k 4 8 0x1292de1f4a48ab12a48d0b)
(br 87
(k 6 17 0x3650752c1651b2be55ca789ca4e0ec0fe319060b2ac88e9292544a53d12b14720d1313d0c24a4bb11d31c4dc9f)
(br 147
(k 4 9 0x23c4751b2722ce638e521655c418bb)
(br 71
(k 4 9 0x13d25246c9c87a06e1cc5941c41913)
(br 66
(k 7 26 0x20c7f196256a793321a2248992d3060feb59292ee52c9185d8e541c1fc998872264ad5f21623a8d872aae51c41c8b8408631ca3f8890ba1b24f82047f11222e6c94b4ac1e50b23613e898a7a8e1e81acbda3a4ac27a8b89660427d6730609e2c90b23610ea59134dc28a2e84a33a4e4ae92d1124a48698724652c32d130e522629c9485941cb495728ec884397322667c9696b07f55cd39472165bca591b09f4dd31)
(k 8 32 0x6e16c4694b21644c5582500c21c4bb45c1a94b0c61f49588714f48c9511a0c4448b3063204859131323f8154358631fc970bb0b26c85388d92b2263fa6e07f13d04a2c8690fa2241f8971322354f0c23984f51d31c6255709e8f22542728b9571b23f8c729642c9193e0ab89f1e42d91b4e45d87310e1748305507314b46ccf883a460c43495d12e42c898d91020c65d9571123f89c8b206b18c8303ca726385984210e2e88587f1764aca5865a2631c9193e12a224408691061e4990f445c4b9432461b248c898632364ac8589f0d6278c7132a38e5))))))
(br 48
(k 7 24 0x5787910727a50c8b87d474408a5a5a146449130af55c8589697e02f8bf15e658791644f51d040aae448a5a664942bca34ac4748998e23a4ad271be15d46c918bf11e37c63857a0e11e8e9172161ec40a8e0b213c3c88121423447941226254448811a44b4a91131252822c8c711e41c1e9b20be5a4988850b612a3f89e87f1123784cd4f44c224af24a089365270891c42aca91be5d8e5)
(k 8 29 0xc615e3883c84b5270cb2fc710fe41845c8342c1171c48358c2244f0af2542bd3716624a2ba1968b885a5a22ea39251c49f10b13d45cc705791a918df08d95e8384f92b55414559c9684f2f64aca9835a8e1bc514969412b21bca9a1a0791bd170cb27c45d6908d16c10e658af4c43f8e25246c8df14e5d83d057015c792bc8b8bb1c44e44302523ca2e4dc219793222a2868e2554cb0794949e8a7072134c09492820f42a8929b20e23492d1122c8e519d0854349b97928645c5988f17e3942a84d0d232c96a3a08393350cd910a2466584748712a49d1705d88941c6589554485865a2623a25465a3618141d2d0cb4c424eac88baea52c898a7a1a10a3f8d927a4b52b2ae28c1a4378988f244c359470e22645183d20c2528e8d90a946c9895721644c6591e10625a4752711a28cbf03d31c2c23651d4dc4a4349be11755c3d8cb2962924c4a3a1644c6f93e39481)))
(br 114
(k 1 0 0x0)
(br 80
(br 79
(k 7 20 0x36829aae8984b92a3641547903629c4c8a28a192b29e9e90a12a1b89487951c44c23440897224a193125a474c28fa2522268598e08927a42c5d1551961a44aa26ac855513266a589e9be14b152349751b24f4398df48411242d172b22564f4c39491025fc9892d26648d4f28e254a582d06e31c34aca123214af)
(br 66
(k 8 27 0x1b4558339a12625149695927a9b83f8a20ee2e88d11b28c4a44b2bc8596307145c2722529191b2629b8812c65e4b28d924e51c8709c95521c6c84d252234408aa25a10e55457a7213945d45087234ba9651021e4a39270ba0ab21c5385507f1f44f53c0512263f9650ba2c87904204b4ad4f0fa28a3389b94b1b41fd0b24e3985649eb424a4af94f07e7042259109e1749987141c1fc8f053c4f11e839470fa5a433883a4e12c9583087d45c2bd331460fa20e4f4ac90e0ec5789b9463f86c87f3424a51b47404541caf07f1f41d91706c8fa1e839ac60fa2a893a561ec8590624e18ca993d26250c8d9472be53c1d8d910744c95889a2e06c5385b11e154bb0870e648cdf)
(br 111
(k 5 15 0x8912a60c5d95f2f22a82aa7a5243990d2522bcb2937)
(br 74
(k 8 30 0x14f53465953292c683b0aa1e46128a434a182ea5219c41d6313221cab9371271592265789921a4b4af92310e24633a721271768389c92d27a57caf29255c6590d1321fcb190626e51c519592ea49c32d3d13d5bc99a3a24e2ae204a5981554a291d2de51ca1a5623a2c693af20a0aaa9498314644ca59571554dcb789ba8e20eba96d2565244cd1d11d5e4a290d46c41c44d292464aca38938790943faca0aaa9a4742e8c25147d0278ce8583c82288d087474bc8990f21b47f0672a4418bb07959517)
(k 7 28 0x3f83f8bb0ee1a8ab0b21848d08a0849c85d8ba08e95e44cae9b25543d9631124acaf8832721fc20c8397916651c2791d1f45d88383e95e548234af1064f43f92b04545c5d91d2c22685d8288fe3983fa52a2820473654095aaa44c4f2341dcbb18e55c419475d40ba14c268832725154f06a1f4578791a421c20c5d8212720baa285b1962ac5505516444d5715e42c8f0478aa1fc3888395e2645147d1b4342a3841a2e2729591d176b2927)))))
(br 64
(k 5 19 0x4f8448fa31c4788320e11e1a847976aa841926674559650851144c8950b24741262ecb295247487)
(br 68
(k 7 18 0x1f44184297619c2bc9f0712fc1f517121154a98a30730faa083e8c209624c9507d264121494a90e2524578952340d64ac2550d11a1dc1acbf2a419d430671f4478235452ec2c90e0be0952a49287d137094af0bb13e2654f05da0e26437a8e1325f8838aa0ba1524698e2ae27c4182109e4b4b28cb45c6f88555421469)
(br 131
(k 7 24 0x1140e21849e85d88a5c45591e2344f55113228c539410aa1762520c21dd332a64349392325a4dc52d3d2bc3e92a29e49827893296b185d94524e60c919172a6094638551264f451a720832365649692327a44c9b86d0ba4944c95e65863abe548928961645c51d)
(k 8 26 0x1272260dc17e3e8965448b87308563c5457f09f22eaf84995153c215550851844f43513713e3f89b84b2bc45c8711e05fa2e98906296a088d89f196638b8a3a12b10d1dc9e94f262ab94309a059aae5fa4a2ae9b85f92d4e42fc4952b2c66584383121420c9312d17e49c4f04191a24c732de11320caf0a392327a9592d0cb2568b8a3a864e42464a8b61c151d1b13d0e68582bc1e5472544699549c4a44c83690e5f8b092126248d2506e28c6702fccb1841066592e26e929311460ce46885041a2e498aa05524a4198e15546c8f09490b0f6ab89329607d1552112924a6583eaa210ab2847a7a113214af1464f84a93311324257976548df)))))))))
(br 99
(br 162
(br 80
(k 8 22 0x2268b827c8baae5cccb28e14760c51c8322e8d851abe26220d531361372ea46c4393926258d1729aa18b1a5a02ed4315e90846264b595f10e20c8d93948c4c445c518cda265d96926e2264849893e18aaa8a388a4b42265d93126e524b295f2ae21ca3a4626245d3912311744cb3906b68e523a4cc14746c671172ecac85da424b42ed3313d27c4f51d09ba36918bf95f2665bcb394f14629e9ea8627a4849197325222e899332ce58c8d9960ce27d571ca2785649e91327ca692923628c43a161464c45d9210cb1174e458caba8e28e60c94a368985a96b0aa3649692327c46c8b97f2deba8bd93f59c46d5f09b94d27d0b1caa08859be27a24658c899392a62869991d45c41889ad6282485291322828d82794639507)
(br 144
(k 7 22 0xa90af24626c9695516a418971b21363996f08d0552a49f04693e534b98a942c45c5751b2de63c858a38b61263d82522e8aa968969365c84688d9233565bcaf20e4e86c8b54747285484b9b2274bb00ba44a2e629b93061545788313e5f458ca927a0d2ca8e505d11436529171494a683489b15e394438e242ccb)
(k 8 32 0xce26e38a2648cac8df51c8386297632cb796513760c48d430bb6c4aa86c93e0c544c5294313e948c7883a52b39490c1a6ed0851c9b93e4a46fa162522ae46d132465644a4bb10e5bc6f97554472850c9b8e521a26e44d2514746c713422d4a4a720711b2315712865d4ca89fab214d364632be54c1ed293425445652313252533051a0e9689185349c89f44c712ae57c675590b8ab221d4314f5948694925a8b88693922e53c9490b1172a629e91891a7e22e358c79394cc5ad470d92724cc5da3626e48d0b44c54c44d3333660cbb9572be5644390b59c28d2d504584a39174f40cea38898af11e5249f89b21632cc39432724f9530a389b44c830b52865d8872de226495332be22e968a1a9e1468d84f9be28e918e54c42bd1d)))
(br 114
(k 1 0 0x0)
(br 98
(br 184
(k 7 21 0x2ea0ba11aae87715e0b927d574845752316159455d6703f9761a827c85aae899491430a327c9909924221ca48b532c44c32d2120c60cc88a9a6250cb69612ea9c848d3911a1071e5550d25255912107e44c3b8932664fc9b94915e2266589b15941c55d2909e10e85889a46265250448e22944692313e15950ca0913196524999761a45a8449b228e4c9314341841e8791b247d1d)
(br 195
(k 7 26 0x284c194126614427a9f8a084b27e57ca3981366525332ae19626d210cb574c18c5aea2aeb1a2e27eb38839572ba1172ec7915e6042895126620e90a522ba22e4392148c2ec2ed4713e5544f5332c653c9b9292ce9884391743457d2512914721caf98346c2ec2725d96345c8d84ba8e1422bc4390628eab898a4a8984f95f23651845c9e87327d0b)
(br 63
(k 7 17 0x9b8b5a5256492a262ae2be20ccb47c20c8da4641c2851d0949069082642291d0ba23ccb2421185291b45c44d270b513913a2c89e0b219c7b0ac93d2261c42851f294225211961123b84385d1cc288508d220c44c3c91e1125a9762721eca1889a0e4942e91f0fa224284cb23a48c17446a422649f)
(br 206
(k 8 30 0x28e26eb3a36286ac84381e9769190b10610e4e4c49630e206d21c5d0f28f85da0e10e5548f8835941061cc9393323e4a43896516a42c5d88d0fa3644ea822da9085b5911e4d89a1051d412166555560442c9944c50451ca12b22d44c8505131a50d0a12422641f53929257c9f1472be4fc9995932a47c8396b11b45c3d87d1591a4948250872e44689916a8e95114626626658d212925ec86845ca12a218c5ca262aa918991172b2438a309f25248d0b14c5cd25)
(k 8 25 0x4b9330c248d3924e1769887b13242ca19490bb175604438e48e62ea4f929099594938ab836a824c4529490a168444d81089594248359532d42849d0e29c8b591b24e868a088f9332461dd3924e4f424851564690504b594242c69139564c08516c451ca99432be48c938aaaeaa888997b21651ca19232de58cb4b1209ca464cc9bab2b085d841a52518919594942523e8af10e9084fd132425a4cd95f15548c9388f8f642c4caba117155485b324628c4391b24a2651d)))))
(br 146
(k 8 21 0xab813ab5aae2b4528b50c649c5d8c090eac90708732c4d80e2b890e69c9f93310b534839290ad644318996642bea38812168d9311711392c25dd571574c491843976624948b0a0e11b55c21cbb51c1bcc49471761184f24e26c51d0b44c0f21b2438b5302ac8f60611372a45a8d913a8f84f15e16b47cc394329e37c9baae10627c5109d6542aeb5a262a6938899360bb65c9393f41c55d770872ea5350b48411ea695710e2cca192723e51c4850b13257d3d)
(br 184
(k 7 24 0xbb0310cb2ed130468790f65d8990ee2bca30bb13632c3d93e195674bc96130a435591312b459d1d294a6860c4a49893f28e55d132943d9410b6364b69551265248e94d2368b8aa88f8d20eea697904f2a42a4a6a5a4c44ea4206285858521104246164711132ec5c94925a21c2ec3129a14aaa83521619c4191d5941129090b236624b090d26226451)
(br 90
(br 134
(k 5 16 0x9f0268ee9c9172b25e45ad29196136a892326249d130f61125d91d)
(br 32
(k 6 17 0x8b85053923608cab90b44c4085d2924746d5215544e426444d17224b09952924c4d085d5b42255f07222626d51)
(br 152
(k 5 19 0x14254aaa58c1dcbb12e4e43e84f8a251c47d2719f13c2ed7910212359d5114d27ea983e93a32a9092d)
(br 137
(k 8 23 0x31e2525b45fcbd9534e48d94251c2c2bdb4a18d4e5892f22821f55102e9474a4810a396b4a55709912945ca3a160895044e42825856b33a359422641883590207f2a51b0a98d607cc485f0fa27ca885d25c2728b89e28e9380d63f8772b251c4cc4f2844e89f11e2a40d84b0be0c4289512ec1cc1cd290a21dca887d12627d0b0419392844f936a6854c54d172369c9332da264408732163c8938449272aa4fcb0906282ba8449554cc9b83934229aa897911f27447c418fa2bd21)
(k 7 28 0x1124dc4e9572a212e2744789b0fa564a888902e996a989309b27c5547915e55c3194703595a5d4a095114d0c61dc8d8bb1744a47315e8f8a3a4624627841d5532a62491a6e15347d270a129a46cbb93315e5bc939470c648d1d14d24e8585bc691521fc47854d2920426c5f0722a63e85d8f225ad09690960bb2849d24e04b5accd95719642c7345d2104d0a5224a8abe09f11226c3e8b68a912627c6915e9094927228899)))))
(br 82
(br 195
(k 7 18 0x11d25a4dc1ec50cbb0790e6205170a14740fe2cd174cd3d2a222ea083c93211a9185bd1717626cb18af1be53cb383fa6e438918874340f24cce3a2e9884c93108f45ca385d9364a51314f15251cba9431be45ca495f46c1fc6f96f13e5641584f2368588391b216264a3)
(br 81
(k 2 3 0x6cc858bb)
(br 137
(k 6 17 0x6582ca3615d32c508611029493d05793e3f9591570a932d1713124e4dc94a161b24d89f90723e5d848cad21c2b4a992727e4c4555172ca48c8693d21651c5487f0f226c99)
(k 8 24 0x7d10e2a48ba725048589f27a05321c1cc3c9292b49e89f2040438b68f889204258b913209a4f8d911e3028e91b2c21f43b8af1fc13e0d640a7a0244493913260469046c551fc0378e23f87710e204a38211ad3d23a4e415a12c3186b2363f91d0fa2649c818c3fa7a348c188a1647909ea5a37c9c93324e15a21d1f236ba81c44391b2464345566456413e3f9474f43e89906a4e541096834a7a4e47913e32ca084f9121f48e8aba360a64c87a1891b25244696b26642c38ab246ccc9410d2ce94215a0b345c1768b8fe26c0ad0b15f21c4ca7a23ed99372361769199d4c43641fca12160e29686213d2ec2ec9e8fe2cec188fb6655c4c848c8d95302209ca893122e2ec871648589e91d13642caba8e308ac84fa7a13e1414f444967246234939392b48e8bb0bb1848d94228227c7f09e9762b55112d0c45d))))
(br 30
(k 7 24 0x11e224438830de3487b302524298110ad1170e62240d83f0c620c298279292264391b1be508ba06e2684486217c252508fa05d61c4105d1444a42ae8d86b0f642d212922cc408c2094b1a5840885b0de1ecc3a9a21c208210c3aea44cc298117306214234959302c6821ca11845d0fa5254111315a6c842c32c21c891140a87d0ce5743c8532ea37ca123a104308810ba3f84f88123620cb9)
(br 46
(k 8 25 0x278ab84f1a41a4bb04f21c13c730de1f4176348a30c61f443825b0e24cb59230bb1ac12d0b106299423666f821cad10225213e0d25d89e096ab84482993ec191b2842f87d0ce0a6208348625485102797620c8e95723e52461027827c4f224438bcaae1e4b39130438d2c694211254b022522b5510532e41841365687d0c22245ca42564288a311a3d814c3489f2841a4830f623e5d84387e1421881cca124c1a51b0a20df27c47cbb1264081425d8d2308a38ee3025c84392352447d515042ec7f)
(br 40
(k 4 11 0x1cca388717628ca88b90f20843e849)
(k 8 29 0x17521622e4a44187726ca484faae1368d843b121761fc6cac21ec1be474949131fc338b312625c4d8d61062087909211a16b1ac919132360cb45c4f2160ac3394206f08a3647309e46c41050a263648e91b246604a492d0f617c43976112a885089ea2e1ecab92d236988af9be10e4d81b95210e087224a385b1365ad212a242c234411b222e5d84848990b2846587b2ae4b53d1be04f1a4a9292c384d86b03720c3d9310623642109e97d2843f9573024748f9490974b42858d1b2224a88df1e4ad0068a92ec4191d1842b406e3c84da260b41a47323a508da0df1fc7d027c290de1dc969490c23f97212907311321c1ac8f1060943b9420c413eb092614f484890cb2ec6c9071a42083390217c3084f8fa15a3f856972298568cb0ee1f4b089b3224f449949021c8988ba7a2790b23e5b41fc39a42569422421f4a484550417621ca10d237cd90311ed5909f0a62eca3)))))))))))
(br 101
(br 131
(br 93
(k 7 24 0x29a4b4a894f12d2549e831a822829c94521a5ccc18b0a4a24a8d87917b21c57d2914b15f47d7715f27a898db9410fe27c59c952262d49494f48c4b48f8a118a4945354527a23e48d4122646cc788748450459d292f69988d93f13f4cc5bd2323e8b84a8448ee1424086b0f620c1787f07f2142f84294f2a43149f11b26644c918452da5744d93f2ca364634ae98a5784d90e39451)
(br 114
(k 1 0 0x0)
(br 108
(k 7 19 0x4a4afa7e27e9e9872f62a6565332465bc5042d43952c3088f8e613c4391713f46c898b887f15e2944c84293329a348711214f45ad251251212d4412a20daa095a07d26ea5850a5a2969091b24a13f54d290a5b329e89f94e1ed1d)
(k 8 29 0x2540e4228fe08a2f83995a106026634912a09132a25a49721a174410a92643c85b07f20425c2b441932398898a25a8408568972a52509528a25220c2c83483e4cc3d8732d25a91b14e5089f8971422529b91f25a48caf88da2e2651d0a08a99422c8510f26284848314b2260ad4fc3e91723648d2114b4e42896a1ec2a445c974cc428aa3021f44c85107f4e48e87912a16c4b0568e625c9b0951132d4a50a510a4f88713d04194147d552725cc8688726e63cbb8d5a2646c929290a8a96236a08c516a2849ba4625ab789195308c0b221d39152278cd95912c52c5a93f14a494bc9492ee554898a12724dc9685a94148c8d89ea52568b589491f2964f5530ee14a4f8a0b1e0e2265a50ab5ec50423153314545234cc0710e54b2365dc9e8a1474af))))
(br 139
(br 114
(k 1 0 0x0)
(br 67
(k 6 27 0x5ec8d93d29a4e43e88553c2595f0e619cc388302be8d9390d294e3cb265291d35e48cac91310626c908671562544b8de13d2942ec8f90a0b64a9390d925cad0be1b42955713223c508bf)
(br 93
(k 8 27 0x8f29e2b4538731a4b28490a91442c84d1b21843b86309520c448569022264c41cc25d4f0964e431a7e23cb5023cb51642d4810c25e4b28711061dc9e8de11e57c2be3494267c4189e94e2b4918970972de20c66d7b09657c9691b53c2d46f1122e84488f0e22041cc409424d85386f2140794849994111e1a45088526c9587b13312c3885922625cc508327e25c3792326623c25d130899691a43185310a4e43d94231425a3e112204428299523649f0afa86584948a1a625ac4f52b19f47c256bdace1022552313d12c1cc12d3d4cc3589987b15f5ec8fa260e228a249411122a444c3113d2046c93e46ca5)
(k 7 19 0x794ccab84bb3628abf85f8ad5c42785d24214526499830a361ec0fc5f94114e2644495a1742144f55425c9509713712a8d84ba6210623644a425a80e62d25a8892a64b95a898d984cc39a7a2043096925c62890a363389981c8a746d1d055c97266568810ce15323656a421e446ca118a44cae8a53645144dcb51524cc1f8538bf0ee20c6f01bc7357d3d1575fc5a4671332b28f96f0830ce4aa56086132428951692949f090a3625c9b))))
(br 93
(k 8 27 0xb581ec410ad2049c8612621c428841952348448be49472898895214254c516712c096549251ca214378971b22d48f0972622a84a88907615a4b8d921c12129a548550e212c952be0f640840ad2394928c50de3642f8b518c2245493e0f210a438958b61026c9231414c44c4250610dc448a90892d454d3329425442879079106214631ca2960fe2b42e98d23a524ba93d0b52a4988555343c91b15e48c5b55f096252958c51ca348a18b5294a108103b27e548590f62be5c48da5618c18431912102438e68f983)
(br 114
(k 1 0 0x0)
(br 143
(br 108
(k 7 21 0xa116a0bf2d45085506a1845907f31425c730961065285292917e9582ca361421fc3d8c60da574b89630c212c9e87d18a2944292b2642145291e27a1d83882e9428e8529b31132843484b95649444c3996a4085fc579254848993d0c6314ac91d10e48c408ce10a4843c85514a2fc9f)
(br 142
(k 4 7 0xaf2564f45f8a99022564287b)
(br 90
(k 7 22 0xad05592e23c104992b22828989513f1e4a8aa6152164350aaa429591b0e6256b484fc2a4acaa6568852ca4349587926646c25c39ad22364a92d0fa5084194a2562964a4ad0761cc9882852b18c368959560252b4992bc15e46ca126625c4cc8907f2a4558ce113285390a12a65fc51046c9312a1a87b1422ac478a515216cbf88912b25c81)
(k 8 28 0x25c25c1fc4a8bf262ab8550955b4319410f64181493309525d2b07312eba88586146c2ae1cc710c22568d94a02d0c64cc3f8951323495a2624e4bc93d2ca174448a51292b5250284694f44293e1524acaa8990410a90a244899054a7a4a4d29690da2149090d2e2654b292325a3888d8ad1e4a489cb224a854a621641c49c85344521a13d11444a562569090a0b46444e421c3ca5642aca2562644d0592aa1a8428fa0c2348aa8ba25620c6d09736aa084c52b0d2282aa8891565b57515a5082562b5570de1b82ce2c923184ac83b16c2561c4590d224850906226188b487918c20ca929419c4b8aa91221a312aa8318f24a44294212a0f44787f0da2ba4494926e19d712662569889c955266258ba9132428d98a2ae928284952d2294a08892662824c854a9a159284c51214949193e5782a88314a46c81))))
(br 142
(k 5 15 0x336535371324e4949652a2644499750308812c22fd3726621ca79652a291891a962ee3993d)
(br 79
(k 5 15 0x16b2462461ac9894a14a3b89e98a578999315342592d24a2f68584d9b258c57cbf)
(br 44
(k 7 24 0x56810a721cc5286113f15e5449089c95a5746c9432624a49292d29a2644b82b59d094aae326604bfa6616a9caaa29a98894aba5e5131212724ad1b0951331392d65795312b57c534670f624d1315f6044ac89a3626646c3d9572a64b828a42272ae856a160af55c871552563644b9492864cca294d5bc96ace1552ae46d132a64b4ae92558c4a4ae8bc8775ac96925306a580c2afa3616a4b90b28a2944395d25a5fa6e12a29483)
(k 8 33 0x2a51b27248c2783d0c64843888112623c5584c9b211b2c6554a91125a4498d91f41324952b44c2a88d92a054a161b46c9064e48992e226398aa8631565749692518357c898d92461c4ad11b13252827257cbf97b504a2979554a4833a7a236a695d26225c96929242494a18acad65bc314b5a162be22685aae2165289b24654c438aa853d8948c988b5a424948d95d25a5349e89914a57ca995e09c8d5a9a155832b23644b96930a4cca993d44c90899ad615e9495d04395e46d2309195e4a8318d92949692507f2ae26c5292527a2828da165682bd4d03195e1cca78bf2ee50ca496f2f24f49995a4b4a295924a60d4b0a08afa364c490887252aa844cb5aaa59cb794f2a69989fa8a5749692558d37)))))))))
(br 108
(br 98
(br 131
(k 7 18 0x23606121452d8913c1c85191b674b58278630a11dc51a425b49289915f1210c6a59231291fc28d3f22e0f64fc5292e4f8515215041cc8d9362a2504b0843a4e4cc5847912360c18d2509b14321c5a88d13eb891314610e2bd2106309f484899411461dd290771420e22bc9f0d25044d8a227e4cc11a428b52664fca3a5245c1c9410d214252925164bb06b09d2bc8b87d0d2368e5)
(br 141
(k 6 19 0x57c9b9610d24c4c191f24642c369411412961329b90b24613c47d3f554474b311d256594918c62564fd0d0b387a5449294b282234908a351c2928ea2e14b51c8ba8a2aa474165470a545cbb)
(br 142
(k 6 19 0x99a862ec5452700e51717652c4495150d6b3025b45a8a507b2844c92b08d1324f4b4955352524e09911566c4d098109f2845283915e1a51f)
(k 8 24 0x2beb5aae4ba2e26caa94b21628e2269593729e23cce8a3a860e686a4e095a6e4349e87b1562945f8772624cc43aae51ca30b1a8e5049b9310d24cc1a53d0b593e3f841a4e16c21cab1590d25a4504c1a8652c93a5614955d0d47c25658c909452aa52c9baae4cc51ac209595510a1aca310b45c7d26618c3f81f50b1328985b1561a44d9274fc51c624ce9492e24fc90a561ac9b88728a584aa95e06712c2c84190e0e24f86913610e4c50b0ab2bc25cbf2c2ba855489aae2fc47d4b2ca574ba96110e45ca385b24e918438a494311f52c49d474c45797f09f28e1a5551294fc2bc632662aa2c885a6e24eb088589e24295898a46928e50a128a4a49093129e23c4d967296242928a1a4628c938294514a10d21ac1c93f2ce60c99a8645c5911f1dc279412c244cbb))))
(br 85
(k 7 36 0x4492ea6a4220c9e88f0aa294bb1a453c4f02121c288610e223421ca69021172ec288710c219ca78815ac18c5287111a5556114611f2ec9084f2c24ad250ad44c49c771172849b8af2ae2cc368569be42c1a49d09d2647289b)
(br 93
(br 90
(k 7 16 0x8f9024842049896125c2784b8c650c0c64084928244845d212825689193e3364789f82084d1fc3784b15f13c1749f12128631842889ac2228ad2841171cc318ad12e908895c406b1fc8129e2b434823e34a424485093e1122585089f15447a9a10a28c2e89f27e23c3c8490a317c0d29094d12728c9f94e2884f84f91b1a49b)
(k 8 23 0x29c838452a20712143c8fe0c42a96109e23c4d94103f90a508284852340f25082247f252409470ad5041fc5d11b4c4d986ed832c6c383c881127584a884f24a084999314f4224839461850815647f30e8981ac8121ca50408fe2b4129470610f41e49fa2607f20456a3e1043885290a4842941bb49c96ab2af8a328415544ca51a59d050ca5226948a60a320e4285d1442624283f94219d41c3b9411142789f2a647c1a4550ad61c214a30ad14c52d65534534aa95d0a4ac25285113e5957112b24614cb886913e26cac8ad37c252a09a12da60ca99712c252441d232664349e9512624948992b5141232849887113323a154388734f44789489e93f18cad07927c29c69242a19130610448c244d413226044785109e94a44c9189e8b6508c88e20eeb88b087110e34822a428389088753517))
(k 8 28 0x1f407f49cb50da37c4b83d2a21c430851d3116a9293223c4946f94e0d21e47309713c19cb30b5166518534289891f4ba8b2003a1f48325c2987711e938a707d28cb50691142d4a3a360b525c34aaa1fc8103890d08a45c9693d2e2544a093128a958928a38ce52cc595f1449093a24213a5a9752aa2ccbe85d29a23c338aa17110b25c4c91728e4fca785f0965a8890e248c1293e04b8992ee5a92b0be409230aa684c894524245cb8a3a21627425d450f61cc3f85521c12112653425844a825a89f11e1254c4991a4b493d121154c2844aa22744c43f9292422644f8e20c625c5989d21c2644baea24a6f95a0aa468e5))))
(br 95
(br 114
(k 1 0 0x0)
(br 111
(k 7 24 0xb6a392311a0c24c88914d15423ea8a1655447c9509a514654690a513a12c20ca926eab96503108748ca6a5a262208af89949c1dd610254a947ca692948447c2a95f2522645295a0ee294295492aaa082952328a584929414e422493)
(br 84
(k 8 26 0x8b9292469587b08652c48c19d2b2165344a8812422d449d254b44c48b943216aa896ae62461f8938b52b41fc4ac85a5a5dc8694b2864945b020d2b55c8592525c1341fd23272a789694610d55495a36093a364acaa93955c8b88d90e5dcb194f2624f45350b15a07e4b94306744d47095a2e4f8858af923236aba6e1571fc5186d2e24842e42e40eeb8951282574a38aea363882d9020f4204390f6528aa91a15411a128551251146d07d5345d49386d4840b64c8810ae154a887b11e10c4491314a1ccb507b07e167294770aa51906031a4a3e86908d146228448ba27409a5a93213a388275710fe4acb90b52621e44484b0da48c9493d24a1443087115627443a72338338c887116c3483714d4841dcb50710ee3f83094a1065192a0b50e2348b310e45ca092b2aa0d24a89291a2e4ad05c46b0fcbd96f27e18c9584d07a1ec3481ec531542d46727d1f)
(k 8 23 0x1cc4a51b2921e47709a4e429c5125a0fe4982891b48c47c3f28e2523d88d8b61122e60514e51b1cc0a639a2624a9892d0620771cc8109317c5285b13951ca307307a31851849a462785354b25229a51a161370fe4ac732624a4a383d2424b48f98121613d170134410a20f4b79692a220451a364c84c85394725616c4aca312a29a4e823e3493a2548d92923a4c4b095111e5683f9324085351b21652c929311022644352b1442649c9250f2216539310b6134629510fa28c4110b485270504692c29397f2a2294519310fa16c3d92d11b21645cca95511f1128e88bafe5a4a889913a27c8109924c97))))
(br 114
(k 1 0 0x0)
(br 93
(br 80
(k 8 26 0x890c0a2e0ee3c86115913c9e89711e28a4e9234e48d94b08991f0f623ca5a722343096b06a5589383cab22ac91ac228c4ac0b61185513d4cc5a8370968b8ab0690a54aca091b2528f88f82da2e478504c089d4e45595f44c9524214420c3b88b8fe1bc3c8890d64fc908c623e236948631cc18c2890a2362721fd1f0b6484af14b2422869e9132824d8348710692243988d12e214282b28fe2e613a4789710a49c558270ee1fc7b11727e0d29ca3e0791fc9981fc4b28a0dc9507952c8994a28e24ea095e8389e82e90a23e8984a96a52c1fc630854849f)
(k 8 27 0x870872725d42e95e54c348578c4ae254ca392722646c349254ac5455f0a2883ae663caf60c4a4af85114a1a58104294541c9f9332864ad61047c515454917124a18d3103fac22d41882589b12e4cc5a959062104632421c51704e94a25caf86f0e623c268691ec4f411a9095e4c45a89e2666041c40fc959290a321c118af4e4468b594716a4cd1b47c908511070a207e0fe43a3e28c4d8ba2e65b54513913c4843886212b2a690a4a27c15e1c8732361ec850a094a3182eaa88c22145452b52412a1d8850c641c279832ce27ca589b50c484b88ab25258ca9851d0710e9186328629295ac210a5043ba2e0615148e8710c64a49594314145c5a92508747c690ae93947c2897530221c4e94104386ea288388da6654c5186927250ca492b584294a2a2e0a25a92559489))
(br 139
(k 5 12 0x3f8d249c1dc3f96b13646c0fe9ca265545549387a2144b94224e1f521)
(br 87
(br 131
(k 6 16 0x6123a5ac5c89f13627a60c508c62e2b682c8f223618c6b12315d5ac1651b142948ac8165635532f61c53928a4494b1724cc909992d65b4ab)
(k 8 32 0x15f2de0f4498a50f252cb398928a8d9730c1a8ea49952e22ac94965127272ae89caea26e9889ca1a28eac82c93754c5aca28a7a7251c9faae12b2aaab85148991b2aa5d4a394b2ca2c9492629ca4614731e5b491a3626eaf9a732a4fc559712a64a4a495d2ea564b288da1ab08a996b4f428c9092927a20c4c51349404f4dc9fa364ac26e48c8752c51d211564a4ac93d47417248c1594b27aab84b23a4949f129054d5768455d4713960455c3b96f4c4a10790794a521091aaa54d5109c956ae8948baa96b889b93e0355754109c8870ba51c1752112b25c24aaa448a385655f2662a2a39412265753912927ca4a1a0934ac1753d26e484d899d13e44cb91310a32424ac2555f26e1a4b589d2261c4a589cabaa085c8a095527248446927254288a0aba6cc51a8e8d89482ad312a6565552e29282d56d4751f))
(k 8 24 0x47c1329c8ce52cba90b09548d41252524428312c21e41cc47c398a244d2b24e11f4ac19d474c444c9f11f2261b4319232a6928ab90611f554a289f24e0b52104c92647c939252521450707b4742463584b06b0f60d49885d1551cd1313f23647ca305d0d22a89b13e2264ac9ca8a2d6132a5a0e22626c3996118c24618c995d423a8d94520e27c9513914655d590e291d1cd2110714b46ca3895106236899270962720c6a389f4344d89713723e5144a94724e434a360ca1)))))))))))
(br 85
(br 111
(br 101
(br 131
(k 6 18 0xfa434911232a49f89c94a2b49492127a2e227e21d550e220c2b53d2424a4969392ae48d1f09dad64fca092924248c6b1ca1215541aca912a4f8aa9230fa29472a6e12154cba9652924f49d92923e0d25694514a394a1)
(k 8 29 0x2425d5552faa98832728f9652b62c626cd198f2ee50d4b021c528815ecb58dab1e2c61d843aee8f88fade2f6d19392ae9d83fa5a11f61c529831025ac2b99707e4949ba5614a5350d28223e9486311f4fc4f8a72be0910a5214db89f14e2fc8703f8a72b46d0439392442292a14257886841a9612c8f8a10c21b4969310ae688438d64fc2fd3701695a4dd2148c4944195f0c627c9592d25248c9088517d087564209312824b49592324218cad09f1ac5643717e4fc284951210ea4f4a293f17e1224a8d21f44d828c8715a528508a314a2ba16048d3b29669ccba3e34cad90e29c48d3f17b4dc524578830be26d6b13727c6709f1375dcc593d17747cb185f13642ca90a506d2b428c4b4950a990e2a6bb9292b45284a9022a454caf47c4a5391ca15a4f89b11f4dc97))
(br 131
(k 5 22 0xa114b47c5798f2ea5241a55f29a29627d3b172689410872949b8a327a4a490850aa64fc37893)
(k 8 34 0x394508850d14ac812d65c83383948734c4e93f09e29c9b92748c2e4a52b22464a86895e1a410e4b49d94957c5649193147ca694105b28c8692908fa5a434b286f2724c45185ca4a57d272d65d81271bd1f2b2689532ae4fca59370d14b45295f2824a53d0b49273165dcb195b14213147ca19712aa6dc1b93b3165fcc385754cbb11f1ac5389f14b57c29d6f09d95347d751592bc2aa634b89512824ecbb60c4ed3d1274acab96b12e4fc9b90b36425c9302f8872a222ca19410872b4bd8b326e5bc9f98b2ee2ee47c670d929c5d9271ca9183944a95e1846c97114e21c9e92210e554a19250993643957714e4b450d275945048f857a4a21c938b8a5a3955929a13121c9686126e49c494912c6534a0abe1271bc4586c92748c3183127e63c538a542c49c42d592a24aca098f25a2e4ab84b26e2bc4dd6b5244fc49d1f16c48c2ae9195a29c729265f847c1c92a1d45c8851ca49521)))
(br 131
(br 101
(br 86
(k 4 13 0x5549491724629421895136af86313e0fe358e5)
(br 114
(k 1 0 0x0)
(br 105
(k 7 24 0x8712544c4e52924256ca581a28b92291848af604ba9e8b96b30e56ca5a3a18c25c771464dc4741c42d97926e69cd18d190e10e1399f31e9183b25a4f45192915d4844e5130a55ec8195e3761224392129c28443891a3a1f8a58911023449692933e0d63191d090aa6a78670875bc4a4750774f44cca32be44c5ad7b16b40c7f)
(k 8 26 0x625231233143a95e4f42a8a30a31224085493212c314258a3252388244af284498d10971221ec3a88310a528a08de15923e53c9f92d29a4dc929290962528995e1bcaf8c60a128d1d09994b27a389532aa524555790a95342d84aa4613b4ccaaa262463147726e0992bc3449147428d2954413e2aa4092308a54895146285210509552bc4b8770ae24c2f87523a1bc8684289912e1d4c526c4e44d867106344488489525a854cb5136082244c487506f2844c8d12bc2d55f03593e25c5184844093e54c48ab224ca90579422044991d4f47f0124a53444296d0ea1b42a8952aa27c204a103091262917136438a7))))
(br 98
(k 8 28 0x15110e2941271a6ac8961bc3682528210a1bd6f13929427cac87d126164aa9410a22841fc368771162422c90a21c12c612244e58915713e1bc672bc1463f86707e254c785f1365cc9d93f23e1bc550850ce3485283793e5c8aa95112a6244f8692d41fc4f8f6059214a885514610a3e89b1721ec3386111a294970b5123144508d326425c18c898a515e48c308ea19c4c83b90e16a2585791623a1c4b095107e484458552e21244289716a4a89f23c13b28c9f12e4f4438a10ce2d49d0999132524949e8a32d64f9211265483888511e12a3b8458824fc3f9130f60691ac9f1332829084e8448712bc390458e2c480ad2112344d5d0af09195e5cd4b5f40e42244b1542bd3d0a08390ee1d43395e2f8485232e4254271812764384792e0611c4188370aa22c3f8972942e4549465d8e5)
(br 104
(k 8 27 0x11e5a82c8fe5188706134c1a64389629c09ca4e574a354cb58610d248c3895e0f42d49106b1d448c8b8ce1ec25c48a2615e28c9f1231221d44086f13e44c128410d22e43d87110e2a8a109c8fe4e85ac3aa964e4aa8a124644c4e8a52b4ac8328a315e1d440cc78b50ce22c3b8a715e1fd272fa15a1024889d21c21cd325227e4ed1307f22650d170af2a2194a28d314b23c5695516a9197623e24e17669a462b2aa98329a122ba8489020ee2bc6704583895e1dcbb0af5ac5389f2aa258ad09391f0ea2d4aa9764742a8aca462b4948d244c1eca10fa176518579231bc4a49314a4a81a65788b12e114710aa1fc338a12fa1b43e89d10229c5686f12623c528c623e40c5093b2d64fc3b83f91e27c4086d2260aa2049708f9225189d1262948d)
(k 7 29 0x21d1d09089507752d23076244a797b14a40c4094311614c3d8528a957cbb0439724b82152315224643aaa31a485530871bc4c88e9461325548196a0872e4508b52268b8484b907f2ec21c8529c2ec929332524843b9712461c4ac8408d21025489914b2942d45295e22c2bca327a21c3191e0af694ab93329e54c9b82d4af52c3895d27a2844b88707f45c1ac6f1469c8e5))))
(br 101
(br 139
(k 8 27 0x2068984b4972568584b2765ec2f889a7e1262384ba420d64f85a8810d65ac258370c21d4528850ee31890a6612e388bb8b52521d4378d10c224c538ad1423382a51331429c5687510623c3383308186725cb484b1062b55913e4d825d5921612e9091314a4cc628a73642444f955256474688831422b43a88518a1222a49509112c9086f14e26d3d10321c03794a1ac950fa4e41984111224c4c89c8d24b8628a12143b8429362a42f86886291224425c992aa48c278259420ae0e44a861122548aa9020be5282646f1ac2a47744c53c4f86d0ee2646c8c50be24c214a1474286529592ba5bc96852a7227cbd8c50a53641b24b89144c2d84f89510a315570955342446d081284870910a52543e9570da2642789709f2842f94e2aa534948d909225421cc54842044296a6985281c4419520d6aa8a710c3186f1021dc1dc7d13e0de2046d09e44c4391d15a5f8e5)
(br 77
(k 1 0 0x0)
(br 83
(k 1 1 0xe5)
(br 169
(k 6 24 0x25c43a3e1c44cd0d2424b49492524620c3a81d51f3142ae8f9512be48c1f86322664ca786f24a4dd2b1652aa9f82456b24a8e95e2b4b09391a650c85877)
(br 143
(k 8 27 0x3896f0fe5ed372960408389a2ac8578de4f92e18c5f4226548af564568389b20fe68a0615e4786c8a963c2bcbf09101d4c5364544d115a4b8550c615e548338af2562b46c8612ba40c9489615f2bc26225952348314af03493e2591e15236468a860fa2243a89912a364688ad20415e3153329650cb18579b21523649704a92213889b1e18cbd8aa9029b82544793f0a327c15c990fa2be6caae5fad608193f26e12c5f8a31c44495e11c4188110a26e5489b8aa152318a891e152a185b1b2528930ab92b35657a460c51b22244889f1a257881ac6146a18ac95a2be408930488850b69c94a15e5f90e1520af152c394b36e65c5446ca6e12c9c86290e48c9f0549469584f8549469f848a8623c5f8bd8c69d8ab8830d65a8204448870921fc4c87512a3445096927c568569b21b22ae54897244918a51262d50b)
(k 7 27 0xa92461c43498f0de5f8a6b0e3b89f1a2284568914fc1232a4bf04e52cbd89f092a7e81aae42c2b94310e16b2564b49294312524244d0306748c1fcd913b10b15e3652b1dc4389f9032b48e8e52fc688a14dc428b518a34c99897))))))
(br 139
(k 8 41 0xa083f94a5348e82c8e248d4325a2869c8448c65b490929116254244d92fc294970a51d4234852ec2fc9d2b4b7809e94a5d94923aa192925a5344597e1d43b88521a5952710342c999570fa28462847c10681a624a4c895d12a5f9270831dc9d881aea4cc42867126548a786296b2fa1bcac8874e43d8671262846c885216898e507f34c0c50fa4c88f4e44b87512a42c468510aa17ca18911a6484508d9072564408871764f89b86f26c2062b44e8c50fe2844f95910e9c96609550c3647513655c5289f344159254d10a22a44088f0fa294488d318a5a8528b51ca214b9)
(br 105
(k 6 22 0x63c2bc6887e48421d430ce4c429d5349cab937146928629131522846884b16654d3921648c408932d61ec3f89f)
(br 146
(br 66
(k 6 26 0x5486915e4f96516b5c51f057a3e1f48923a23e5c855d6b60447c9727e0af47c6f11a0e220c931324acc50a31842bc98a4e0712bd6114a244408a7)
(k 8 26 0x264276242ac8961bca30c52d51f0c548cb089110216a1461dcbb3449f14a24c2424c44988314a25c8e9391762ae478671528f9612562446895e23e5986895a26c1212bcc526224463cd11762cc1c87b2162b440a4e17653853452a0647411e81b02684314af2624840af23c6c93155c939290af4ec5ad1d17227a4e8489762ae908439272b449a3e2769582b55748c106364771223123391d2560cebd84ca862ec568a6a4e9f82ec45a3e3d82b25696349d0b056a4649ca702453f0ce9196328642c53527085a524ed4b0d915a8184e5034f4ac9210f69b8e50670b61521324889d23e2e50302b527204b192923a47ca50674fc42cac86f13e2b881a262ae40d6b0afa06584989132ec7282ec3894a27427c7d18a1bc728ee23e394939592bc47c9390b36442c9328cbf))
(br 66
(k 5 18 0x6c9468f88f95e0e4c524e2b44d893172484b089114a204a68a7)
(br 83
(k 4 11 0x24612a2465289d2fcad1ca1a25a89b0a52e45990b)
(br 93
(k 6 31 0xdea1a760810be4853b13b1bc8987f28c548818e258428cb92fa22c5654d31e938570ce24e9185691e2846c96b0711dc4ec529232721fc5c87713a2a46290e25c3649f077344a98af)
(k 8 35 0xaf2ae21c10e4fab22e41bc7713329449a3e54c5650b28c5696109c83e94a19cc787b21648cc549c5988112253413914a1bc3f8c50ad22d1f5ac9d80a54e51f5ac4695f2569f88724e15d27a51498932d089c84a4a6a3e44c579215aca291d5f45ac56a8610e498628ad24e0e449c3398f25a4848ea061bc4391e42c255590f62044f44f49691d50c474812f227ac194d1275f49086712665cc79772e25144f8572aa4c4b589da6e0af4dc4dc578ce4742bc771394ec2760fc8188e25441867172204ab94d49d1f1030ee4a4ad92b2c649c2953f44c24ea18672b440d0b1270472b4d928c152132388b34e44f85791e2045c84c9221ec2788714515e45a46394bf021d1f1b25844992711e2bcc525c1469c96a20647c338771262043288f12e154508952162444388d0a32b4d1))))))))))
(br 82
(br 139
(br 131
(br 137
(k 7 25 0xc883a8d297651c79314478990c72b42488d10a2f254842972274694d913d1845a86390227618e6597310e3645cac228aaf86592212e1615144e47f2462a54f12217c998c70de2d4d30d92ca40cdb9872a64fcab8c712223cad93b2464cc54a820cb18a56cb187f2ca364a3883514438d317618e9499165c34cd1)
(k 8 30 0x11d0cb01b9424a4bd83890e6289c8438fe504a491d25aba8a08b64cc1c42103092ea197624c21c9b059d452823641c4bb0bb184aba9e1162ec7f0be69834d592144c89d0a28e25482726287f23a5098e23c196ac94e07131c310b0ab20d44386c8d313a31ca70e223c4c90212a20c3789313e0c2214698770426c41a9b229c388cb11e26491091163286638cb11a1c45649b0d9254ad0a791f2ecb914f048823d1f23aa198e0b6be9b364405b5ecc713e5f44bb4220c9b855ca29751414b49c91d1414dcc70cb13e25c9f90219653abe2744a48f93325a4dcd90ad2540ae5d8a70a732cd314332232c4d957152284871391652fa272aa8f24ecba93328211a6c85091e2744dca931426650d412f651c8e9391411761c44e8a91b2628c20d321cb908518a2645c89d0ee32c6c8a938e2729494910e4dcc784fa7651c2ec8313b475614f4688b5))
(br 101
(br 133
(k 7 22 0x143244c70b097e9896f1423440e25f8832eabf8aaa5a1a6538af88faaaab8988c22b23a8184ab8ea20cc519d2c218a249572864b52b13f0ea55c2a4c516c2fcbaa360ea3984b9b22144ac2fd432ea46c9696a1572c2554bd9132b216c1584b8e6206378a715d4fc4d88189727cc715d46cb789510a4acad)
(br 105
(br 95
(k 8 26 0x1ec1cc2645b13e31c8e90e17563c0deaf8299022724c8c712a10d594989570aa195490aaaca4491d0995c48724412c226d590d244ca96b6ec16c3109c9222041a96932a1081908111416444a6e11d244c0af21225d45d85b0aa1e48691d1520a45d5912b2224bc98125a0845d11b4a41320e44f95d12e2a4816741cc4a56913225c5495d08112a9e94527207d611ca0f22ec4c4910552245749909102692250539256434592f2394224a9184262a28bb06b0aba06989374f44f57f17f1f446d711750e40864c8419522684a84a92230848848a8abc8e51312565c44a9370fa9682e2a19221ad1d09720455c5b0bb22471)
(k 8 27 0x3c93907913e57c3088b1021753d0205131c4318731160dc418890792d2438439222d2286a2af2122538439613641bc5b0a289ec784fad609f4c4aa88b14511c508811bb5ac4d8270ca14c4181ec710ae14c5144714e20c3292e9e9760a7a7a22c4888913d4dc4193e5481c453d1313c51567266050afe0f93e0deb5889a6210e4cc4587913620c2d8492823644c8378c21953d314314bf9691162a43caae10d122224388831bd1b063abe358c78870ba0c2628314794e4408d105493e3892b10a2f82481c49132e4dc4087927c27c831361143e84394e1843585b1161cc378d11262645492a29e394689292824749690d26244cb5))
(br 98
(k 7 26 0x4b84f9b20ac8bb136278350d25086b0fa2643d81e4bb27e1f4448e206a0c41e85509649850a3a2064f98e13d31c20cd92ae47c4f86b0be45831c872a6c0863ae21423654112b07920c45903176548474971524784fcbb021c790875c43ea722724b89b1162724489fa822a412c9f139264c711e262af8d915f55d1306c89f4ccb79572f616c43ace46c1425d89f2ae1bc4388f14536495)
(br 161
(k 8 30 0x4b89e93327c1b8a11125d89912326cab8ad12613e2a44497f079284408991260f42c8308930b25949994925226456ae21d421cbf8aa0934f49893643426d5513d474c717b0a92fc25c9b26e1768185b2ae2b5670378a927c8507915218e4391625268831cbf31e59c3a8872aa2148f09e86127e4748d88512e21ca48ad1025d85fc2fd3915d5042fc9ea8a3893721a5544391d31c6888b24417646c9726e21c688930ad10e184911161764d86f27e55c4792a1371e44394e3946c82fda52724348e93718f564b505f8790f629c57c07cbf21c21c450bf16c9197613e4588f1391035745f9712b62d21e835a7e5cc53cafa62276a284c91d2be9492331c514b489f10e2443788f1164a8bf92b3365cc9188f27e2c24c57936421cb485fa7a1bc53cafa6222c539451794741e52b246ba8bd8790c74fc81a6e23a06e81ace39447c9b8bf11e5a82ec9546c63)
(k 8 25 0x5f84f4bf27c9c8851b218e5a91d15a114a985b10e29c378c3856c7b2fc5386f10e474bb04097695818e3888e63ceb86b12a07c2d8a74cc5ad030e518eb982d627c9f97e254999523948304f9529b84dcc717647c9992b1225acab91614527e5f85fa065a4ab9790d65bc428491b24cc4584d8910bb4f4ab98e17e44c4d8e51764b87295a0972a5370e51bc1dc18c224c72822443b8258d64343e84326e18e56ca789e4ac4b85da2622ca90922b44a8d927c29e9c90e27a56c868972462d46894eaf82d44388515a2446cabe31d1b)))))
(br 104
(k 5 23 0x4e42865ec4d8ba94940cab93b31c9689c94e1364ec95a4e2e4859134f48d95a184b388513a34c5a895)
(br 66
(k 3 3 0x599761a613d1b)
(br 108
(k 6 30 0x2ec974f4d284dc914744f93f053142a489311e29d43149112b09290c74c428631ace15f4f55708e8bb50c47966276858951ca4b4ad0c244c408b51a62364c8c5)
(br 156
(br 79
(k 4 9 0x1122263069e8bf0ca1caab92b16629c79)
(br 90
(k 5 18 0x995fcd334a1d44e8b309e1e4508c72a629c9124e47496959)
(br 114
(k 1 0 0x0)
(br 78
(k 4 10 0xe25049910617e488a725a5644d8bb)
(br 137
(k 5 13 0x9d89d9a617e959270c722c2b49b06123c2fc7b054af68f82fc99206254448a1116488770bf24c49cbb)
(k 8 30 0x9a20c5993f1454ad652641c821c9128a29c6109e10e3989da8e12b2ca4c92e132448a29762063f84495a2064c53d25212296854a3e04c4914f43c85b2643f92614946c7714320658c4992d0aa0ec278b330a4fc5952755c2449e87725a2769391e5f86942b48fa629e93b0fa5c4c0838ac21224c494a365042869391204ca864f43597e3088b13d24c14349caa94525a4a48693727a5f88b34c0712449690323a1cc378632fc8f1271430bb40d3d1a646c2d90e0f21434ec915645249890326c2aa4f4ae8730c62ec968932b2224912a4c70b294726e2a43e90d2ae4a49e8549325f87f25a12e8f87714140c4d88f2540712b42b44f3320968e221d3d1661849d965244a294114e15a4c8d331c09b564c7074b38950f6154a104797e1425d88b18e03184ed2b0874f4712a49b91d0c20ec2497e2c26381c4328251121dc611640f2508ea2064d85f91d2cc2a4952640f6388aa564c5))))))
(br 80
(k 7 30 0x1275fc53c3710e4ed3d2c634aaa89da3a342a485d9125682b54f2cc13b23e9e89f2b4d28b31125249884a08b0b6266359310792ec3995a554b18b32921d48e87a14724e1cd3d34a0a69896311e3890d28aa1965252394308b916a29c6291331c59cd3)
(br 150
(k 1 0 0x0)
(br 59
(k 5 15 0x4fc2a491256434ab9492be164398a4a4e474524bb2fc4d8a7)
(br 71
(k 6 31 0x3224ec4c9490912242d9812c21d4b290d2524c4b89450acaaa8ea862065a8930c222c38850cbf2a44a89b03127c4e8a70a9314898e5)
(k 8 31 0x95097282102419310958699224c4bd90b09512250494a4e3d8308ae132388d21222644687325642c418b31fc13b2ec8e9812c24a43988912a2cc5a88d13a348de1a62a48709b932ae97e0a90d323a4388317222c4d8b3264ce9470ea2ec6284caea8181065f92b34c348632be22c4e84b96a5bc598bb09e1764a93f29c08f8e29e9493425e54306264455d310ba5c48e8e099124e6844ed1d2ba524919372e24c4c68892449491315d0ada061a424e51caa9593425ccae8994ed3d0bb47c4fc93a3a0892457150c2828da1627a46d312525f8e52b427a594949452de574549810c240c9891331c629571311034742449896518a2a44c53b07b2c23087121a8d95d11d604948b4a3e0d2ab97eb581c4639810c25248692b0c7174184990fe5843197e26c4a83c8c70f68193f2de47c458b313a5648993d1ca1225a8c515227c93)))))))))))
(br 133
(br 111
(k 8 27 0x3c92d2b4a298e53c92892ab2604a89230970c61bc4789347ca08519521466c8830a34ac16c4b415c8114259ccb0fe102918930792245382da8e20c6c89928a2a48707113c5c853c53a5669826242972364ac8751741725193d18410e5389710248851897254a585245924663c4198124e4943e92d11e08332c568afa9263cc08b90b6989731735944a49309151c4aca38622924ac9903fac617d4a52b12a48cac89313151c3498114f28e1898347cbf)
(br 99
(br 86
(k 8 31 0x30e0874f4a08388f22e4a484b97e28cc195325228ecf89497930260ca99591b2525932ee4dcb393150c6457f2f618d614ac95b0fe27ab19490974b450d7f11e4eca3aae2b2b7865ac210e1bc5f93b2c24a5131430ac61c2fd312c247cc08d1068ac64c4aa8e612e4dd6f11f44c3443995956d2503991314651d1f276584af9312529f88987319651d230bf2fe4a4929512822345c85d1468d8494a19551369e99113d60c2fd3b15f23e51837a6227aa384dd5d28e26ca996b0961ec399852de55ca093d25a32d6740c56447d5125a24a9891327a24a2aeac9232a24a4899a2504b089695d27e4a44c9672a2504d91421a527)
(k 8 28 0x5fa460c1a36489571555fd372b25bc48c8f27a4b455c14130648a768d84ecbf146a18b2afe71ccf8711554f42443886317e57d2d3168f83fac230e4dd130a327a17e4b43229d86111a17ed38d951c5195b28a4f4ca9b126e14644cd111f40c9116f5844c4564812de1fcc88d160525046cbf2b247ca395727aaa96b2c22ae898714fc5549295f22629ca088fa7a27e4f412e0f52526223eb587f0d256cb38a8a364fc27865a06514bf13f55c265132823445087514e48892a5ab18519254a44c432d4318a4dccf8a125225a389612de17d2a25bc94ac64ed5f0a323ebf8c691f4fc17e8f91e27e918494bfa3e4dd130968931b292a8e4f8264912824c43f89d9312825f95130659c8993f26e1229e8acac24a527))
(k 8 27 0xee518d110a1244e93e2443f9030c61d44384ecb50fe59c3187912a5744392d364b08d30b51a6598b91320a31272f2408525274c4a1a4a206a796b091037946146819434951f03b93265832c9912e9f816aa193249c5904b58452c8193f2864f858c4986124e5192509f52d2905b18c438a59272ce29cb093f26e3f89592528e1964c49f12b49cb185925220cd312524e34c9489f23cbf010e4888f29650c9f9372a45549708f1fcd899f1515a44ec5931a51c29e2829d96324a4a55524e5a85a93a5f815d032cc2064894b2ea494b087125258d451a236436e51cbf9852fa514ba9610e2494b29292fcd30ea8d855cd914258cb794f28e52c9f89723616c478910fe0365f88b172264ad)))
(br 145
(br 111
(k 8 22 0xf22bc51c1374ac4b0f6154711123945d834887244bf0e527c2fcbc8913024a8224af08f90e254868bf2441c4350b29223b82fc915e42a23c8620f2949810af122989960bf2b220c2bcad1c45dac20cb544b987b1264c41969587f077244728489765f85f8bb584610cb2ea47c598852be494254ad2621963c89d2522643e90212d5d42cd4b28408910603550c952449684a90210e8f97624c188988f2284584ac95e4a43e8b31326c85783d87107721cbb8af1965f9371262447288113e5481bc8f8ee2964287b27616c508b313e5c83c8b311e24c1e4398a90fe1a44789cb1651c4e8932fc8389f1161d450481142264c7)
(br 131
(br 83
(k 5 17 0x871ec638d304885321c53c379571261f49b88113e2b49532c4e8d113223c5a8b9)
(br 99
(k 6 19 0x1fc71564a88284632444d9810715840d856902122658488ea184790ad27c4792913227219f4e55b12255cbb837a6e5049d86989626c5bc9394563c49c570931164f8e517b2ed13)
(k 8 33 0xe615e499330ee5044f86107a1544e9271162a414253c4595f514bd84cc7127c1a63889f29222c951065d89108718a1dcd90710ee27c938d91162a4531362142446c937226214272514a08550be628b7922438b095153c508570c527c4ec3195210ecb87b09f57c1b22ec1887725227cc512a5648b0af4cc4983154f26c1422ec2ed451220d49c848abe67c2bd5721c59c7b08b15c22c9b1262a4d332c09106134c9b8a289e27caf0d344c9493b1294cccb14218a45883126234af94313649c398e513a1ec6f0950c62bc4f8e51522147f08723e5ecaf96f1220eca192713a1fc549321a65a84f869996264810658a992263c1f92912a1963a8a5a3a51c4f95e20c4997b1161cc4e87b2be50c469a217625a50cab9331360d49b92708a264a98930de6c8e52b434c8f89d16a344498e52e415e6289f102244568d10e524c8f)))
(br 101
(k 8 33 0xb793912a6289106315e02d95e0b69c90e6540d24884f1021549297e474c723e2b5370be10e359330638872bca291b2561394dc911bc11f4e45698e3d83890615e4780f454d3905657cc725620c4888f12a4582ba6287b31ca888315a4749591b12a6c89c96a0638f2245370ea3645685b25654c4595929ea18851390bf50cbb048aba3142a9252662146c8b51164ac8e8ee0bb31ca905790e3654b0c70c72c2a888b10a3645a92523655c2fc639520772fc950bf50ca5a7e0bf34c459912a61dcba9590b65381e45d94314e63c478ad4fc9b0698c71c41e925042344508ad10218e47ca79670fc9984914e2446c86b04b2bc2a43b91f29e36499a762543a85d90e5bc6ac8fa72214a588b27c2bc15eaba3e4fc4786994e16c9991b1361dd7f)
(br 141
(k 7 26 0xf69b8a91062ec20d5f14949c4e89b95e594ae849a1a53c4dc31c49c9bb3e488a915a20c9911d23c2653f1554a424caa94515eba97e18d15b51c8698e5c4ab95504995e26c549872de5fc4aa6e29c688184ae8a921c418731760fcba8b523a1763d88f2ca122a393b11d50c9494f171434bf0c716a2e45683f0ea0930e62ecbf1bc948634fd670872624fd4b0578d30ee0fe3d8831525f8b91362ec6284891e29c6c8d149421c85)
(k 8 31 0x4481c447a760bf1fcaf26440811e6393220ca909295e21d2b0a950c1d49b09298e458548bf27c99828e9597e22c4789b0ea2049686f13e1132645b34c226638bf1364ed2708f9221511a6a39370d621c2fd270e616c991363143a92b10627c4a88b2662747b0bf2561ec4685b11626c40959166538e51760922a249c1888d2bc2a89888d04a5252a65449dabe8f84684897e2a23c9251271c45e52d2524c5431252bc8998e24c7295a0fe31c2fc52c8f1ab34ca9a4a17ea886995e2863789f28229c4d9271765a844c1544e49d8f222c4d95a3941e4bb0c55acc716a1eca100f2ac84692721ca096f1592ec498a750c8998e254a58611022d4698c53640712b49897e274628611425c89290a2a211a6394328a4cc494d910624c3d87714323c50c9f1362745a8d314e254d1)))))
(br 157
(br 67
(br 111
(k 5 23 0x25c5184b1812e251c3087b5a51f28257c59d2d0ee26c538a4a561f44793111f49c4c8b90a131c548d3)
(br 131
(k 6 20 0x151314278992ae2b41b26295e15e938e515227c314728a914513e244bb25a38830a06146408628ad0b6234a192d20637824cc528432ca70bb2e4478d1)
(br 143
(k 8 29 0x2722549123a0bf32c5d42442647109c2b42507e1541e85b0318bb61c8e90219650838a72638b492a17131d1b50c292139a22144e8488bb1421842e91d10a23c8d8b33641c447296394236ae8e535e214959692bc0e625cbf12621a5987b1762e49e83f1ca4ac4f8852a415e659592aa4c49288308e524c094b1b23448e94617f0cb2ec3a82a93e4745098e52c32caf12536495892946254c504e98e244628a908f184508851464682ec5697e2bc428a349c4e49390d0469225f8a112e27c8e8811a24f49282fd1b1662149395250c53)
(k 8 30 0xb084885da4a1d4c398322626461d1d15a286818a4ad28d93d15f6444f4a131c4948191d1c4b994b51c51d3114e146262af8a70a791d0715ec4e8892645697e262628b913e4a413a574c094b2b227cbf15a9293d4dc4952d0a398e46c8693113e2fcab94b2aa504538b325a9c92b10a0ad11e5f8d328257c24a81a722845797f2c231418eb98852ae5a4af8af11d4dc6c8a309552c31ca58914951b49c262819432fe53c4d87b10627c4286396634c958a73440712fd1b2fe29cb092910627c5696523a26e4d863a924f4ba851a8617e9595921a4b49293910a2eccb))))
(br 79
(br 111
(k 5 18 0x20e30e509452e253c9294b4a43e94912a34c478b31724c495891)
(br 131
(k 7 26 0x7104b8e28f92923a112968590548850ea3649492523a6592d03626c472ec5094311a1bc4e93711f1962749988f21a2a44d85c4294948e8474ad21a50854a2623e4a48eaa213a53853922638519131f461c548428911061d43186f28212c518a132c6c95e15a2bcd113d07128c899722d41cc578519330fa1acab96128a494949370934741dd711c4c5)
(k 8 30 0xc518e5042fc4a8771c4728929762e40c8b547c8e8b30bf18aa8862a6e0c728c568e521a474a28b518a2cc5d93150c31caf1433645389b2c255c14627e5497b16650ca787b1b223c5389b27a2bd2540c2fc57a5a18e24a27e629610ee2bc639462b4a089b09d5445a81926e89827251a3e55c8194f0a34dc5a8a715e958d30c72722bc18e3145795d0960647102997e634bd93f0865bc998bb0a331c5782c6388c7176b5a7a548027aac97638b0e1f42b977544578890d218c1e9375ac4915a06f2441c4a90a320425a861469c8bf94b2c625c4a9952d2205671433651f13318aab89f8ee29ccb11f1ca2ec698c514e2e45a8b32842724951f2866888f85449732c85)))
(br 73
(k 8 34 0x9c806c9b89946ca49572524343197e11a8e8d12b25844e50727a27a538519721226588316a26c728d954408f9224a4ab89ca365f98e12c5048f0ea2b45395910341c4a89b16a394394568b336498a8620e96827a4e54331cac8a31062b431d0316a52c9f8af20e9288193715e9585f94728a434ab93d2aa17e4696120e284688751062e4958cb1ca364928b544c47c599520a331c13931d132061dca38a312a3a91d16627423e2c97e2bc418a925662847825c51cc72fc5486f19617c2796f11e18c9c8830ea2551b10a4b4869a612a41cdf)
(br 111
(k 4 15 0x176638a71224949593126e1f44d88f1662e4728d3)
(br 131
(k 7 24 0xe50ac95f1e44886f132638c528218415a2443798e18447cc51365842ec5f1ca2a53d0fa1dc0ad122505031b247d5f2c256c4085b10a5186283b9764a8659421760be51972196418638611ca2ec6594e1032b4d10a32d425ca7a260a931c8f)
(k 8 35 0x1464b8b4a8e8f8991412869383b24a18c468b325a1463b8a3a9e1ca9b83991e34c1a4574b392730667d1f0a90a95445b0ae5142ba54a6e12215c2c8ad09abd8c09312f65149485b34d1b167083494a193929e4ac56ac208346d572fc4d8a710a284818d90494a08912aa568611320c249d392ca24e8e84087a272868771254c42b53725a5f88f8ba1bc35933146584ab9450a39370691224dca0a4e122549312a21224689c891514bf1b28d8364518a947c479612ae51496ab256c13717ca340c50c4780ae568bb23a51caf83d50c2fd911468f9372629e98e2be132302077224bb46c9888d11f20c8e9572fc3593326e1a43788f27a3648188fab227a4a92b14262847c8195a214958b511e6880af92e5da3e5f8478ae8e215f61c4783f4f41524dc92a3e98838a9e12e949490ae11e99838a1a0f48e8a098a56ca292d31c378d31361dcab8a732c46cbd89d13634cb39570bf4dd13))))))
(br 163
(br 67
(br 111
(k 5 20 0x5f8950bf244b094110254ca18530e22bca289b2b623e4b4388a915a50457a0e15a4289315331c868a1)
(br 149
(k 5 16 0x18a34c3da3655c298a310a15e495272622849689f12750c818d1)
(br 131
(k 6 26 0x5181d4c52ae236b89030aa4b4728e21462d8490a33644289911f0c25c89b0c51b23784d9420d92eca48851264b4818be1b24083091e1764f8309221425384695a08534cd1)
(k 8 28 0x5f81345d89913d22d1f1022843786b31c688a192e27ca58d30a32bc47d5328a0ad05b2ecc71721bcb785193e146408a106f2cc3588b1393449b8af1a68188fa260e250caa8d91a63149b8b917ead85791f21415a3147b2962fc31d1323c31c0cc5f92266cc08971a62861c4bb10a13152c8995e1754c55b0c734452c9ea6e515250afa0625c5c97f15220c6290d13e4dc94913176494a586f26c24a27d5b17e314a491d2864dd6114e08f927244bf1460e26287528a1ec56847c9128a5d8852061266c8b90bb20447c5f949286574479752262825d86ca5211a574ad2ca33a5f45051326e59d39151282514b2957434176aeb022868e84891349423c2fc7b1b244c5489915ab085487d0bb2fc56902638a1913172314a10bf29d1b))))
(k 8 32 0xa305487b58cc747c3a8910c65245093f1a22bcad92b1364cc4942a4a344c28d03103364838838989462fc26cc731442846c711ca2b42a945050c7b26e554a28af27e0ac989324a48691d22622c46c8d2b64b4c716a26c31cd10d123628cb794b27e29c5792b226928519b241c1391e48395e0f627c2788f23a6387507a0ea6c8a13141c4638af2362144888320e264a924c4cc518c714e254488a10c51d45f8d916626c4297611e2d44f89925a25c8d8b914e2cc5d93109ba366392b09ba365dcb188127a4c44792d24a5f95f26644cd30bb18e6f927))
(br 147
(k 1 0 0x0)
(br 141
(k 1 0 0x0)
(br 149
(k 7 28 0x1290f62bc6293e6589d1ca2341464b87b0fe16c3089115e5484b9b23445a8b916613128cbf025c9f23a1ec448a110250ccb16a1fc468b3172364851591223b84f8c68f96109f44c5393f0578e511a8f8bf1662ec9f95a264928df)
(br 111
(k 5 15 0x2ec65a0e2e28f8952b21ec27ca90c7434578d31322e4598bf)
(br 169
(k 6 22 0x62827255c7544ccb11e1c44e8d9296214314a30a719626ca583f96a12932cab94b10e2745198a4348992541c2d4910892a4418e50e52b4598395512622b4aa91d23e2a4af04e54314b2bd072de474419a611f50d2d)
(br 131
(k 7 23 0x531c4bb146364428a705e13d4a4ad94f206474cb14552c2965d9431ca4fc4688f10a364538a32442449d13d4dc52cac96113d4dd250a32d431cd1032d1f097474c7116364a093713d2ba36442a52254a58a71ca344ad14321c252638a32e431d0d02ec5183d996548a2942474b29031c46c83d9160f44e8493144a513)
(k 8 34 0x204cb02ec4b5711c45c9792c6644c090d2aa146468e5292475430a31371c525094a4a2a8a08c62d46c850c4398e6884f4579415ac2789d1ca52c494b5206364548a19763f81dca3314504abaa21755648691d2ca22c5d86330619d5d5412aa176928388ee3143489d0cb27a548b51ca9c8b1a6211611632ca587b2b4a1087029996638d92621dc5f87f16a3449147cb093f04a4cb0f62744394f16a244bf0712821dc7289d11a22c3f8b51722ec1d49115717698a3e34450a260872bc948bb1a64fc8503a92955c8e9990549965843da8253c31c9110a22c508ad1b23445a89b1a629c8f))))))))))))
(br 76
(br 99
(br 137
(br 133
(k 7 26 0x4c49d945136929692a25045096129a27c28e91aae16a94865ace1222b53709f45c27cc50b51d45c85692509f63c63cb50de2e2d095b2463988f82855d4c4a896313145cbf8a2aaeb78379610ea2b53f09d84fa8e92946147122929292462849b8c228e2b527)
(br 139
(k 7 25 0x2062725953b06332c4f95217e698810de2246c8a10ea0630be106548731a69c89493e1bcb50c527418a284bdafe2046c8933565a49e95d0e221c4e8611361cc8b08193e3f95b0752ba4f43895a3940ca568e52341522b53949c34cb9)
(br 145
(k 7 25 0x931255bca889f94128eaa8dda3e2041d4cb29e55c15d0717724451d8f1250be1365788b196164468751c42f69293a1965f8418af326194458cb21c24c1dc6720e5082a69c96a378aaa1a20e34c9b91f27e5446299507532c9caba26226c6297227241c2a5252b4494508929964e49f1390de938e5)
(k 8 27 0x155137314194892c264440cb50ea5d4569272ca4342a53f27a4cc9884399b0ca2452511b62c5349f51c1263149288912e2fc4e85048720c2c8498af28c3a8e51532d4508ad14127d472aa9c82f63489ca3e4dc3985f9224988d1421265c85495e2d43a88111f27a3152513912217cbf8a31064d8e50e52b428e5693e1262a45f87314620424d4724a55c51d370a39264d88d15ab58628b8a4a684b48b51464f49893327224ab594126e69a76049aa2235471ca2d4928a38b5314bd87f1021cc2fd271a6458252a7a7663c24d2526649d070912761d4568af17e15c27c5d10e394cb11b2722d4839530b65b41946292615a6592508b1726987f24e3781468d8b911b24c49c9b18a13e5a89295aa39071963957d))))
(br 90
(k 7 21 0x11d16d10451c8b89da6e24a2396f10b47c4e92214724444a4e24e2923f8be13a4083493e24e07b2b50b11b45c3384b0771bc4f9720b324a24c4e87f2163ba462364749398a03504a104268d2096328c50655443685d1025497e1234e49395e26c398a1)
(br 114
(k 1 0 0x0)
(br 95
(br 98
(k 6 24 0xa2a3656c3e93d2624390634c0a820c5b1ec19d6b28628e46cad88f0ee598a30ba2ca1750b0de40c46d17092a160f69c9032fa45c9188b2824f89308713e1f42884916449d1d)
(k 8 27 0x9193751c24458c5ac9fa76b29230df13b50c918690ee4f49b93151c6584889d9529c847d3927c2caa386fa4e6c8ca2ae20d550834a42a28da3a1652d632c6540c5682a443a8e234d690312307b21c378a72061fc469060652a49f07d2241449d09f5d44985495e4741942626c8af0b63883111217c8189f14e274858812b410e274379031261065394316642d9f15e1a84e8b315e308aba7a2c6534a496f2ba28ca190b1263221911dcd59528f88db5a09a9b88d02518447c309b211f2a43f86f1024749189311aba84092e2164ed0312313e9f89d898a169386c87b29a5c44e88104b48cb495a0de51c9f90b2d21fd3d0c893a1fc8f81513128a40c4f87f2fe6cb42488af8970c246c4dd0310649c8e89f16b24627cd08890c65a48e8ad2c25140955511aba93d2e52502442688d0ba534b916628a6c83095227c8f8bf9964f43651d194b08812aa2b517))
(br 145
(k 3 5 0x315392aa2b449d1b)
(br 81
(k 7 29 0x1528f83151f21c2768f92656ca989f8a942c07e5493e13e99854a7a1226589da0e23e57c508d932a4cc4f9a5206634c29072aa21c9b93d13aa680fa54aba204c686d4a427e8d93d12641d4511b0be5385389b8ea3784f91f43457c8f843a068e8259660ca6f8438d32bc18a4743a87d51c40d3b15e9380fc174a90fa684468b8a062cc2e2554a90fa4ed9113a8f8a70de2bc5d43ca4e4dc94862a0e4fd25)
(k 8 26 0x32c6fa3e0d311e25c4892951c3151f11f4c43f8df46c5692708b9331074945090b5842c8ad13e14e1cc578b915a2743887b24a3a81663cac24748389f17221c858cb31418a2e84787f13e0541293324e0f2568b915e50850afa1424392505c98a818418a12162b48e9550ea22b222163151f0c554431465030e8f9274945c91d15a40c839692fa23c8bb2211f494839171947054506a554911470ea2b4ad9632526d4ca955107315410930b30cb14e49a2e50c8594d11f37c5c83a95a22e4f9270315030a15948f88b4e49d929216534aa8df51c0aa629e85c80e6508ea11e929270d2282439452a24c4284794f427a329661165789298a3783c8368aa8f21c4a690707a49cad2a215ac2867126114598911b22e437c870fa2745488590349481)))))))
(br 101
(k 8 29 0x4b8244932825692b26640d530c21449887128616a2543189b45c4944393e13e918771a628c1310d61fc9193b27ca90f628c0a327ca90e2258730c21bc49845c9f0c21bc971426284b91e08748c0129524f8b514254c2446f12e246a893b47c48da12820e29587757c1fc4f8a88a94dca7877096318a0a0646cc78d31362d623a2545a84b366284c489f10a5b45485495a91854afa152bda0e13e2d683a7e578728a313e4083e8ad22e2d491a1615a41ca70418d345c3d9230fe25c9b8ad1162444086f1263648e8b593b09142c29ab591d40c40ca6afa18c5dd2313f52c0fe40c4b0821b41383f0b622c1446323615c9d8972a4216b4a3e1261fc5f1025a84994612228c17491952538208971a622c204a323a48c379551b24c49f08110b0f655d1f0de18c6997d10b23e4989d9132ee2b46ca4617c4dc48848a469fa4a23a0ca5683512a43815a2d5370c22a52304a90e8f9032bcbf)
(br 105
(br 111
(k 5 19 0x42c9e8bf29a0d6a4891aaa19c285312e4a186915e4e49b8e512a1ec83893)
(br 131
(k 6 24 0x2724a9131648e95e11c4085710650c1fc3790e1263e88b13d29c26d5f15536421ca10af28c214928e525c1cc8192722657c2b89112351c8f09b172628498f61232d4a9)
(br 139
(k 8 31 0x4b11a5f455c359474aca926e50c2c97b2d247455c9f0a919c5a4610da1734e49110326c4e5490e6214498898b2827258d5522651565244d089ca6e27227cc514d50cb49271574a44491d2fc338732d43149894d12646c368534c797e42c2d88524416d132ba184398871bc2365492e152408489b227624c1655ac318ca2d49110a5c8898c528409c96ab2a624dc9992b2522243a9230e22046c96f2ba184428950e644c438a112e27c7f0b90691b25f94e0872fd3d)
(k 8 28 0x4ec7b12618c1b84b1125dc2448714e2ce5c89ca620c6578339b22728182453b0965196314927c524a5a560c548c2a51b2d225c48d5d0859b255d4b0b524c27d812721225796310b24695849a0692867d2312658c9c8a329a59ca5a522968e93d2fc2bc4d8971424f45c8a329a57c8588112b51d132a69b82262ba1466ca1692a8e2542e48511b474a98a112b2bc2a53905ca4a194a1b1e1d4255231ca05497ea38a32720fc4b90310a15c3989b1422e4c798a0bf2364389191e40c519535f4236859391462bcb5046c9197e598b90e628c549570bf2369d88d90225c428a120663ca989b1ed27))))
(br 169
(k 3 6 0x8b8a910626c728d9)
(br 95
(br 111
(k 6 18 0x254143254d90e2918b929a4f498851860caf26e52cb387b114b19391221bc48c9327a15e4aa8a12a93893a920b942c5785915a24459523091246ba9952aa4c51f)
(br 141
(br 139
(k 7 33 0xee2628189c8ad95729e5fcb093f0be48c9d94712e5a45c854a56515651124349391d1025a82695a0ca38849a521844685a898a9a49cae90d28e604b0941306234388812742445a9b2152194870a9206152958592ba4744b98a1521065a8c7a061648e881254152418590a92447d)
(k 8 28 0xd91370952cca495514e25c2343f898a4e5786521c51c3f90614e9f8579370ee29c4b93924c2bc54a8a24a5c84e4932d42a48e98a2ce51c549575ac0ce5485b0b524409cd91371fc2d4971271bc408b91263d81c40c24a88d0ee2cc4b89d09204a488d90ca3148751c2cc81126126b58b91272d43fa3e28e244378d915e518174a893f282a383b9022e458d490de48c63c53c972de4985a98a126598a708b28e25c9b95a18f2445393a08b2a4a30489664fc5181595a6c829d2549c4fca2892922aea1623e09521caf0ca28ca28a59b22d52b10b0b388729a859651672de224ad96523e1dcd08832d660cab95114e49ae223eb18a90ad2046297f0b515e234549672ae57c9faaa49c9593923a5f503))
(br 146
(k 8 26 0x10310e21623e9187b2922e44e86f276488b895e1224b8a192627e628a70af13f15e28c9128631447c4892e2244994951c48c21c912d22e43d8a70de24ca3a9e2166c81745789705d364138a5a4628e9f86f1268f89da0650c53a622e240c56b4210e5ec3787b14640c25d0b1b224c47d4308731440da125630827ca90a921c13e629b256c364a30de24c1950b08740c3d94314ec089193114e226308935842bc8f8578c61ec27ca309152c5c9a10de24c314d92162242ae91ac24f418a9586ca622e44396317d5c4578a927281a6e086949296438549224ac2453b14e28caf8adafa04e4b89d8dea38b91312bc3f90349c4ec8f9a13020545986f14e1ec498650a91f40ce859461fc9193f13a27c0ba549224089d9632be0910751f28e44c5192b0f6122ab848b223142f8349910891ec818c50fe4e42fa4e23e4ed3f07f58427e45a462bcb5)
(k 8 27 0x13a85842c5b0458a308185d47c9b97d04ba7e8b9751949f0f62769386314721c276938a325422c9fa469c84395a204a905494622949172216498174a928e314499510a595aa192913149c3d91d0a183593e49ca387b27616c4ba2e24c9104728c52414b2b54126249d4d2528582aa4894122619c9da72918a182c893a7228c34a9a3149492323a1084886229a28cab91711f49c4e85c8be2a43b90214318a4742a49391724451a728696a16a4746295d0c227693840c6945c8992308b21c28c6536409755c499372b650cb99492964ed392525446c93f21647491a8a0a21c4a293d0955348182506a1bc19c612622445189b9272d4af))))
(k 7 31 0x4988383792e26c99a8e1429f92b24a23e388438b95f4308b32d65183f2625bca790b2461fc20613a3647110a0eea094643451d252d64ac85931025a822cc6c88720e27240c8389727a4ad4714716650d570b922c52d0b0a34941251746c937092274468750ca1c45987f172519030de4f53104e8f9231424f88f24e6291715a37c538af))))))
(br 111
(k 8 32 0x3a95a204cb0a224cb489284b1a421d2d2ce1969085d0e63943b83491a1654949d9632a2524a69392621bcb39762be31c9089e8ea50883840a4a595290cb08742ca3092996242328a31ca27a489521b218e8587f122344929361961ecb594528e52c518639369b82965d8731429190b14626c95052d2326231cd10ee1b44193d29255c9f89326e42c568691b24e8908fa0871dca69471424a490972054a0e5ac3b93928253494873196524b386f2ec4da1a09511a4890d34c1d4b59452822344e8a91424dc34495123484a38b92ce34c5650d2924f49894d0ad1a62e52912657859ccb27a2344e8731221745d4bb28e1f4549370d64841dcd317d1a2578659469586988d06b344b3)
(br 131
(br 99
(br 139
(k 8 28 0x2b215a408ea1f44489d1595142449305515a2584e96a102548208bb2e42062243e9632761e4a911629c688b90ea2664743c97127e4e4b193b3664dcaca860ea388548154a94f46c8aaa862e453971282a285c96a12c1521ac9c84d25229c408522063a8bb1722244896510622c3e85c96a4d8ba00faaa58cca8652ea4cc9c8830725044a4671025488b1a22745d8b52d212c2a4ad11e1bd130a909b4f44b8b08b5a425c89c86612e5d81c94157c2d46f31444c2a52148c4dc508810de24ca186b0920926288f15a48c5155f05d0de204629131261f44b8911a2aa8568f20ea538514672a48d)
(k 8 28 0x2aa5d8291361f4550725942049ea4a23e49491096274458a6a3a24c378a704d97627475050c3188d5642f9761a499929142688a084686f0a31d4928711cc1549e8410e23484d9022823295a2a2625130752bc2ec23426d25564508a92729189f8a325251489889a4a0ba2263a88b0fa5956b13d5f4545232e45143a9574842be458af26640c9b86d1261429d93912344c4b83d8932e457c9d0af172518518af14c27644c92a7a5644e8892421a4519522be0d85497d2d644c12d2323a3e81ec711bc4941755f246484485031892ec484a12826742ec4913b584378a2628e50b8a462465d9692fe1e47293912e57cb5))
(br 101
(k 8 22 0xad4ec1c4314d90448a29197b0f22422b4a685d10e18c3f90a141314a1123266484a924a5784b8a315a1464386f0961444dabe0d21ec438752d21442b523266458910d914b27e3f9a20fa4950300948b12e07c4847d2ae48c489528b85490215914b61c52c6909228c2a4911366844398f1a29d97d2da2043f89e9412762844e53f22612292848a5a2a2409170c526c2441481b25228c0f952af826ca918a2843144b2da24523133067c6ca7aaf9231743a8a12d22048b0811220521dc8b8ba1a4972ec284a7)
(br 86
(k 1 1 0xd1)
(br 98
(br 55
(k 4 11 0x2e4504278d90d60e2b68a31720e24e95e26691917)
(br 93
(k 8 26 0x47427a8e82ea722a47130214b0fe8e94223a4e53f13d66c2762ea521474750d17d44c3023f8d945c4ed33159494206a393f2524ec99ac22b214b5651d2664a48b96b06c5c41c411c5d092af91613a05e2e96a13a05e5084e266174b0917252a0823a67ca08ba0ba92ab2052b58b504745d8714127a495210871121244a855172214214531422d49713b0e50aa40c890d928257c948a314c12e29a422824ec9096b2e43644392145c484a916a1c82748523e15443809e17d4b1c413d330d203492941364c38b51331ec47c8f1ca0d23b8a901c41f26628423d8765c579614ec4cc909252e523)
(k 8 26 0xad84991f049a8254a7622c439211b22343a80ec49844d4712a224248b91743a8459422b24392e214564a32f62a2ad88189626c4f4928a1242564bb94f27226c8e85558324a8193f1554cd372bc47c9288d0ea4749088b0962760d64ec3a99510e6844f57d13f564b69652e2434285392a2c189da8244c4ed330b91b28e85c56922caf52c23e4750310a364a0abe12151c5789b2d61244753b0d20ea4a48e9724e41cca124a5a824c4ed591c439844a4a4e4a08459521265c85c94b2669080c9362d41742594291917)))
(k 8 34 0x5a88b0f621c5096b5f44b9331265647f0e2234d10364b389530e47cb493950cba8ca92d0ee5a5592c62469993f14644c929a22463a86c866504948319425343f9171232d44b407f0e251d2d27229e9189625ab487711a688a696a2b2929291634f42349d16544c2f88f97224a4a48991f16a1dc5c9462c2a089caa2af81d44a8b5474a090d15e2869188d27a09557d2922640c9091f172b68488468b486b0f2174518e20f2508b511f2e421d130be2bcd111c61c5a891a424d8143255af0d92345a450d5f24a4cc5a4a595514348d5118745c9f881244544b9123714579a214334491b0611a5394116a28611a688af226394998b52844da760a310a688670519222e48988d28a4942a8e510a22c710d12bc21c9d2422842e92e5d8a9)))))
(br 101
(br 59
(k 6 26 0x4983692226ca910318a3e95d29628c484810f227e9281ecbf27e28c948790ba44c378710d24b89090a12122634cb68892564fcaf9490d62043c85345c2f86f12e5d89194e1d46c89510e1a6246869313443f8af)
(br 139
(br 95
(k 6 17 0x488a08d21c44c4550a20e44c5550912041952105d2721c4b28da04256952071594288390ad555951b221cb4895)
(br 62
(k 6 29 0x2065488527206986392e194be91f1061a4a94842c8491225943c8314899332564354504a388855fc378930a22041122e94259c3a8d91a221c4a969)
(k 8 26 0xca1b43888f27e1a49b12124c0a48910627a44c4f11348c4089e893102458458d60ca3c9522664b8752d224404f2a43589323a4e53d1554a4514a1141594081194aa95223c50a261bc4583480dca1262548510de0e4408712e24e4b28f2102539690ad0d23a8aa912142244d109b27a6298e1232065696528a3148704290b2b4d908195a4a8c386f0629360e22442849b1a62c2a69410922e9210ca0d229c314712422049586527244c359521226ca7a2729182e9210ca3c889ad210a43826c8992d3124e41ac89aea654912461e44388928a102329a20d648c32e699422826287908125c4d92a1422564b49c96123e9e8651123145486b0b08ba3151310227e4b49b0910e426c50ad20723c8328a913690816b245792c244c6288b0f22049c85ed0889a4603934407cd92d20ccb088b1025344d90e07b34c3587909519c4cc4a93631c8193f0de10a19cc50d321c4b5fcbb)))
(br 143
(br 180
(k 6 22 0xb5aee69c9094b09561cbd8672da5d9672ae096638a30fa2bc2b55106924a628578690ea124489430aa10e3f90318e494908bb0fa1e43921624a5f893)
(br 62
(k 6 24 0x548628910da1e458c810aa09714c3ca761fc3789328c288638c62163157f2461c428c8514221c3a8d91a2254244af)
(k 8 32 0x5645d8af98e4845f8204c716329e1e49d9b30ad2bc9294d040942154488fe3642bc950c761c31d3104595e68abe2c64984dc458d2c78a68ce13131cbf15f0d23149c97615f25655c34ad6b3a7a2b2152504568d10af44d3d12a4acb394b0c74ec4982b97e27a33b0615a2a4224c518e5185489b93b25659caf176bb8638ac8acaae59cb586718e57855544122638bb2422144a8c50de5dc9b868946a18579570792a4628470af31c4fd1348c31c568750c7314499230de344bb92117c0c72fd3d32a5fc4188905328ca787f0be36440c6395a254b78850ea31468a160ad5542a4a10de544b285f15e2146c8579a210a3f835a4a15a31c6515f2863a85f94631497015a12cd157ca58890ad28d592060fe5d83f90220c1b22e98a15e2ec950b18972de0f42486d15a55c9dabe2ae28c578c5364c79035dc50cbf05d07540c4296f12a3150b0d915e5082ecc748c87)))
(k 7 28 0x698a321a474a597524a1652a5130919372a5550a70945d844ca940c438d91370aaa7e85862a622fc2a4910da29c4a4ad0ad57cb790d25a226328bb27207d0ba2a8ad2e23149ca464741294dc62a46a7824468a6e5bca7a4a1463a868ad20929524e462a46998afa06638b28911214941529b8aa2ec6c8874ac4a885))))
(br 105
(k 5 19 0x27a1620c4587329e6391e054a4a9b8c728c899031023445d8951422bc8b89690310a45d39)
(br 86
(br 99
(br 114
(k 1 0 0x0)
(br 146
(k 6 17 0x21c14d3d1162e51f2c24c4ad81acbf40c1729d946484898aa93104d1b240c908471212fa4b9310d12621ca3e1bc0e646a46858898268d9096438312c234440933246152ad88d51c1528fa7e1b208e819360a955caf)
(k 8 26 0xaf850a8211f5ac58c9b8d11364f50b23a4ec57d7d2a25855513b0751ec4589093636e2423aa160ea9889da5220c50cbf51c42c8112128607e4096a24214d0eaaf97b2ce4851f2529982a8831463445f89d0e220455c5aa6e258b68a0a162049489b0ae20cbd9332a28984dd3d13d0504b92d6aa8d10e221c4084b8ea2b29ba862e89eb2a27ab4815454aaa25c8d09744c1d48305d0d621cac8d10e220420d133265744b0949021c4bf45c1d410228e5c8ea18cbca863442a86d0e22343489d0962a4a88ca13350cb38a310b16a27a358a30962a4a8a3e1025f93126e4a440d130e45d4142398791a253c5508b8d25a8a1a8e28c2d4650b544ca88aa9b21c4578de02850b4848ea9a2ae8b9292760b521628d4d47c6c8af0730a7554752ba9f8aa8abab21c4949672b64ec5f84d95144c51a7201a52150d551550aa5f95d0ac8b90f607cc28b550cae8ea44d23)))
(k 7 24 0x364a34dc2392328e21c9f8692de22c2795d3444b91704096a154388468730b925d0308924a1c44089a172498328b51a41c49d071254286254631031c425d0b14648cd90290ca2964a8409164397e1b23a85188d2142be818a328e48c8b9331421fc59a720b52fc40d0b12a3444387510a1fc4794e39416a2e4a09211425b454a3e5789b))
(br 139
(k 1 0 0x0)
(br 66
(k 7 36 0x43851494a30e2054ae8932469897f1ca54943092434a485923a4f44a838838b2a908a3aa22344c469112628791020b30fa15c5d94707f4e443843a7625c4488d28cd103894b5c42a5312565444b8b50f22345d9212bc176174d10ee4ac3a91d15e2d4858892ae4e4908510fa254910a189309619c2395112e17c4689d96651c488630ea44c439a240c579210b51a4448832722a54d47c508a7)
(br 81
(br 146
(k 8 27 0x25240c0441c5032b22d29085c8eab88908de1fd1f11a5842161592441f8b94ec4097d29623c5d9652d6474a6a065248981685110325c4ecb5aae4b4a392126e22c94a7e07d13b176298550e2244a917222ca59872065ec15214d630a26ccbda168f83885a97142c4694d24cbf028ac655c3b90e1521524cca693d40c05358c899522162047315f4ec4688747c3a88f825c9342c57c9ba065c840c4697e3149d0730512e44882d10e3888b14d15f28e11c2a9452b65dc9989d27e1f97663813a3e9550f655cbb93f25225c2e8790e609118a1cc9d02a3948e8970ba4a4710812d4bf1766c817631d5f2761c51f07f3644981ccb518e8593f3442e28f8c70f22d49d8911a25784ed0310b2aa3153721a50d2b)
(k 8 27 0x714dc1540aa4488d3144887f12a27440c711ca8f8728ea26eb084a9752ce55ca2a5a12e43807e299030f21c51f2ba055555212624744689110d27496847d5f2a2524c195527a23a9d9292625856509ba063a9451ca638242629472522ec18a8f8e6394bf36427a1d4a598711a2e43f8d92aa2aa40c5547c4a9451caa682a50b054926364c709667c9b93325612d42d0323a2ecbba7e05c43898a1fd1f13b40c5d9522443c85111309d829ac65488906553451c510de8f8932fc728950bb18a3949d0ea475390314a5a3e4dd430fe2343648110e23e5c96602a45c92d175430922744a87910253498a3e0548fa2745c87912a40c57c8147c23e4b93742c8985f09c95242d472fc286628fe5a81d44a8e21745a87f2bc09726e1ec9d88957c438b31222e4248c728e8f87114b2ba4c495a16514d1))
(k 7 20 0x4848b12207347c9689090e5d97e4cc4d848ca9047d3b2a44587b134ad91304d3144d98e17e49847c710a2484ab89b0ea3946909d97e6c816aaf9224844993140c1dc47cc712626c818751ca3648108709127a8f8d909655c2f8691361cc2d5231161dc4194f2968589e8c73443445d9660fa394a7)))))))))))))))
(br 137
(br 129
(br 101
(br 103
(br 90
(k 8 33 0x6f1022143d85d1423444c99b1354ac178ad13f24447c4093f2a44fc3ea0213523a0fcac95f0deb194d3125849597d15a4cc9894508a1744c975242a392e0a951cc38c513f1fc8f0be16325c25caa94723e4bd5f2425d48d8631a41024ac9c92120261c4c89125cbf023c399525f42786f0ee65c2a4974fd1706c4914fd1908f1171cc790629971521142e9211324b85f0f25d4a30a341c1fc6285508e17498825cc506b154a0942344284b107f26441c808a159c23a839190ea57ca30972b44849107718caf)
(br 95
(k 6 26 0x1692be1e49791b2025b48c9312f62d2b283ea6a5444a8a311e202ba89fa8a1632a4ab0911fc19c3f87765cae825c91484244bd06d92e56887)
(br 94
(k 6 20 0x3e88610a5748f93324a4e44e4c50992a43f83ca0e272ba892a4230e9f8af8ae518838d21ec1e45491e28a8b873)
(br 84
(k 8 25 0x13527e5b434987256184a987d2b22042724949a94f20229e2592f30e0ce838fa264ab28e24a2443154f0c61fc2b832a8210c3b83e9624cc1fd2f0808fa839750f22b42ac5f2424f82542b44550419ca994d2364bc9e90753c5155909917441d250992442ad211251fc25c55a6624a4e4a38c60fa19c731ab184284a39b611f36ca385d59c28233925202c395e18a27e244ab15a1749097545c28e19d912be25c1f4ab27a4649094130e494494610e61914e42c499a7e484a297545c27ca391a47827d4109c88a65c6714123c41c7f07d17c51c612324f49085309f95692818aa60fa8085715a1cca3)
(k 7 29 0x12521c35e4e427231a8e47cd393f0ad2dab39c313961c6f145504cd94b14128c4d5250ee3444c95e10a348a593e08514227ca58d14e48e94124a16c468fa18aaf826630e378a657890a4a1841e4750f624a4383c932272688810d21fc971474644788382bd07214bb8971023445695614512a484b29551325055123211a588a2a4a23c4f85145591a50838a7248917)))))
(br 109
(k 8 25 0x13f28e53caf92526a51423e9c8b511a266548872be1ed3705927e1f44799725c24a54aee1a23f846d374644e47713615626e26cb50915443882390a57c2b91f11e15e5487b2ee1fd2f0970ae5444a8b114a1dc5587510eab82a54f2324f4a895f20219c2d4ad31e1529f91d2de4bc58a0e0af4bc339770a910a5aca788d0fe5d4ae89baa25dc90a3e266ab8bf14a20e57d251391bc3b88713f15a1648e86f0f64cc988a128e4b93e11f26e4f91d2721e4528733140e2529190bf4e49a8810fa08916c264bf1364dc16c970974cc468ad24a19c0d9521331325287d32a4655d09797e25c5293e2661f8655511441f4929334842646f09b93e2144b9210452344085517e28a928a28c221c37a9a08f2a44089110a1e4528871325083f8ea0a51325489b3142144c8489521224d8c52d4c7)
(br 139
(br 82
(k 8 23 0xd30c524a0f29c95d25c5156f09755c34d3723e18a9884da5e1314e4379752d654c318ab2fc234770bb4640f24b9521165a85f843922474b596f28e26c5688d0973148f8bb0aa2d46c8a92326384e45489123a5051f2de65c3b91910157d330459525743a845a322c44388d18a2446c91e15f09b2d4244d30912a48f94725c23c630970fc25cbb26606cc18478969f82d8bf0de25ca29972be26c2ac37a664e4e50c72ea2b42347118a5048e92509157c8c84e4bb2144389c84b957112a297932a234b58428791761ed2f06f0bc474912324942444b8bb2ea439a627e1526988e9335e42a57513721456ad20a290a699330b126e548ad22c9f)
(br 94
(k 8 28 0x1f4055244508752722544c84890a0be3e8acb2a0de4682f8ae4f8b10d6698ab0e609f23209c9890725e1bc27d2134c8730e09f1e48f0bf95f32a6ac6288d0be26cb99472ae4cc9b93e60d3f034c9f18a2347b2a609c569160912ac3c85f15a494e505f2ea51c9b95f30e47c3c93f0b622c5598f0e618e22c8f1ca54826c6f20e1ccb509f079564a995f27e23c7298f0b6184568a90e62c44584796a5f84884841f4d5a725bc332ab939142989192be2729793e2d4359a6122c386988f13d0de4f9161ccba823c913956b)
(br 57
(k 5 15 0x11e204cd95515a2d45087b1363943384b08731c4b97d)
(br 88
(k 7 20 0x5d17e4846288d12a5495d0912041f85715618a234ae94723c4fc6f0a395727c51d4510266caf99109f102ae84fa3213e3168e91927a484359675a4d3057c39564a388121c2a421cd33643564f9731561bc6c8379a6838574d3152314a389b61c23cb5)
(k 8 26 0x14d18a484338711a20b50446985a98a4b87911612226cc787911650817c913641a60f619c4b8b556434c6c9752044789514f394ab11607d2425ac4593e29a7298a102c784884e54825cd30b53949084c94222c3c84c9b24657d04d83e8be5592f1a23b805f204970de558b531e09c2588b41c18a728911a6364688a107ea38b595918a3445085489928e1bcba89b1164f91a0950d622c910f225c379760be1e49b81eca90bb26d450de394688771b22d45d08f0ba9392a4be8b4ad62649983e8f22041f446881266214cca425743793e63829e5592f2426989f0f222c2e94718e438728b509f2a45595a09093e13e929451326842445d2ea254564bb16b404c78e52a411cb52fa2b4bf)))))
(br 85
(br 151
(k 7 24 0x2729b84fca308d09c9226989b0fe27c5094118a578628da15e928579528385285490a3b80fa4fa0e9a8db98727e2585490213727d1f07d55c55c8f03f89f0c24949c88f202244579525f89b880a0e20e404b192b15a4c535096294408a92ee55c8f96a055244d9)
(k 8 27 0x1bc5bd4f1072bc9ea4a2aa9588c98a0fe50857d35136244c39550fa8089291e29e9c84893915a3029a94114223ca890154cb383949926a1794d53f0fa16941d250af0b525caaa960e54f58716b364494b5a721ca53c570e519c27e4045896a3b8a78929ca4385a96b23c58d6716b34453d2b47407f15e2294d15a19c1fc4891941c9c9572de50447ad626d3314f0af54c1bc9110e67c2b56f2ce4ccaba420972723f92512255ca693f0e54cca592b0ee5042faee29e15e9991d27e26c4384b2ee244a095727a4649c9250de4f85094d4c41fc4d4ae919262728af0ce4844397e0a55acab85786d31408d2ae114908952be2156b24a59cc38a52c63e93d132184a92a60a919cbf15121c244d90552d49fa3e17e27a2d4a28ad3942d53909ca62ac94d1195dc4e54f2562324f8d126647d37))
(br 79
(br 146
(k 5 16 0x12f15f09131c9594b13d2fca09831074fd4512e14440831aee47c9c921)
(br 95
(k 6 17 0xfa5489a89c98e2944a96f0c71542a58d09928c9f84caae5d414a9c93f5752f09a8fa1bc9f86710e0de9c9b707d65c4ba8a2ec45921)
(k 8 26 0x4dc9a80bd244c71bc9a9832be47cb18548852642153f09134c34c34ca926c43a8e26a10a1229c8a69452da5543195f2a54710e4dc9589aa622a29f8a3aba262698fa1352bcaf91f12a34c3796329e4fc9b95d2564c49c8755042e29996309ca6a4c51f232654a79071e41bc47423a428a9514b7875306638b98ae2822387733657c23a63aee23aba91f26e55c98887141574544b18b4aba50451834c6f1364d47904298e15c62935152266239412bc1f5571331dc28eb993d0c54ccc593530683863a3e21d3906987f2a4508ad1465d45893f058952578548a21228089ba3e102af83c83293531c2149120241caf8ad54417a48a3a4ca5e0fa2bc151215336645e89714b47c53d630d22aa488a790e26aba9890bd4644f4d318317aa0a422424cca0857a6a13c3f89088725c5ad5714763c57d4f0af47451855cb4a8e15e9083a9220fa3386f17621cc7a3e23e9b8519375dc1e4afa7e0c54e43fb0634c8b)))
(br 84
(k 1 0 0x0)
(br 181
(k 7 30 0x2624e49287516331411a5746f272315470af1fc15e528ee2a2ca93504c98e6c84c96a09117a3441b87b0da6e46c8de2145a88111d654db99719559c4488d0965dc4a8a134c28c264af11e18c5705a95e588c3a3e60caf8dc9450ea83957)
(k 8 29 0x34c31c2a24c57111a528a108e2ec3987710228a5545e8ad086194990752c4929222a21f4388750e61dc5d88112a2848506397a3f8244af26eaf84298a4d44e49b0a332a6c813331c912f48f0a50af2be314991768f87b1bc5e48f94f0e54dcaf88d0794d42d22948daf255cb08bb26a8c88f96131e234458e511e55c5d8bd4c44f49ca8217a958528d30d117a5043eaa22041e42f9252be4c89513947c5084a81c4910bb2344294a2843687f2bc15a4293610a2bc8f26a9784c8699a5244c795928a1543e8951872bc369250fe2049a97e08b132132a095d08b344ad11e2ec3e9250a534c3f9b20a2a0e254afa5e1b28e86ca4a23c2351f0d92de9a89b2325890e14f2f48c93512e23c4588395e9084dcaf20265cb397714612cb69591022945d88f06991e2f4b193315a2ec5798e1352bc4d9621626295706f1362b48083318a1fc5d88130612caf8bd41cb5))))))))
(br 131
(br 98
(br 144
(k 7 19 0x7d15626c56cb51461522d5472de54c13e6d91b22e13e458ea36445cd309b0fa6385889f2f40fa4b8c72de2c84f8ab22e214b79532e424c478a30b649c8c99b30e1bc8b8ab28e54ccf1350ab34ca38c18d34e48b8a31b28e84f8db2ec24c678a5a6e5acb185ca7a28e8e91b1a62d64ccab033d355acb19592b64dd6d0931641f58324e09f33d250aea8e53d3909ca4a1365a87d2b622cb599913d5b4a3aa62ecaf)
(br 88
(k 7 22 0x7d19e16a33caf15627227c9708b5c4a8851caf07d36cab8558929b62bc4989c8a66841a93e06d27c57a3227a0fa3387a0fa5a9520de36c679630af1e43384c92e5451d12511e2d4468990929391124641e8710ce5447d28a1ec3989927c4e4751360e64b9460672bcd309b15e7282e97215e28ca5)
(br 80
(k 7 25 0x1326c81e45d94a29e8e89f1671462a8c88d219c548b513b1ccad81e4a55cca5a7225e6457918d57c2648b8b50d25ec5ed3310a5e4b895f5544e4548692d65e4ca97516a5154d0a303f9564d8a69522ed6904f8991562746da72c08a29721361764f8a31a6266558a54d46789984f1162d4af)
(k 8 28 0x1021025c93327a152a28732a64e4c885494a9293723649c27c558bb4bc2044bd3913a2ec72a9a07928c4099e14a4f45c96f2be4bc67812e8b85f29a9292f2ec6113351c1f55507d0b52e472a6a16a494728bb46425c638bb1562e4428cf1ca8e86383d96a634349451b2288bc8a39354cc8d92725e1024bc3c9474745b46f1b22326988d09f24c638559b613e5d84f8bb2941c49992f0fe36c5da720650f64f8c70b213cb695d0962143791d1a667aa214a0e63944f88114a554a391922e548610a54745e8750cf2d45d91e09f2a46c95d11623a5c8e50de2945e8a30ea2ec928b522e4d83384e52528e4d47123649c9e827a664643a91d08e8f22e43a89f1565181bd5139424a8e9511ca1d44f89b17646c939330ba464850ab13e45899b022d4af))))
(br 99
(br 109
(k 7 27 0x2749e86103e2242f9872ea2949c96719e46c3f8ad1390c213e9091d13b4648f24e1455045281f26c1f49713913e2b43e8992aa59452a4a23a13e3e972139184a11250c21f452aba14a5d84c8bc9524d449c852425b44e8552325a88d9731022949b8428a527c5cd8717515453c971762b5510b51224646f)
(br 93
(k 2 2 0xe189f)
(br 103
(k 7 20 0xad2443e9511a215e5c8992722145e49d03b2d41ac499420d64792708c92524c408b50fe66c4c95b05dc8924d1b17223c0f85195a5484653b1524f4aa8a12f610c318af0e620ca888f61c16b52c6b1720ec8b89913a1fc2a52f34c52c2d53b27c1a2a891b23209e4e8a8ada172509730a613e3186f0a11ac5189297a49c6989604991e494a90b219c3a91b1a220c5e8a10338fa5184c97207323c4c96a2745b)
(br 70
(k 5 10 0x22e4948c85e9262a25c8a913b26e2a49f26a2742bc4791d0de4cc5689f26a46d21)
(k 8 26 0x498ea1c42c68c8a913b25e3896b14249c6997a17ac189713717f0969d81b10a2765a85327c2f44653b0ec29623c930964bc3a9271365189d89b19c0de26d2f2b42a24d8a916abd827caea764cca89270fe07c1f97329634cb593514a1bd5b13324a5cc9b94b2024742586f15146424cd90ea48469ae217a1061369d93e0ec3784f85089da724048e9553169795b29609c1ac4d87e124478532bc5ac4f95a0de6889d8ce3183c84f9522e4218670ea5cc378d315c0f20f25a9510ce2749316c4dc5e89ca9e8d819c47a7654c4d8ad0c640849826c932324d44fa761671e454847aa210c5683195e49cbdaa612627ca318705792612d3b24e5cc6994b236ad8a591b5ac4644ed2f29625c5185f0ec24ca12645d425c9313209323c5c8a115a5ec4b82593217d8713a0931e49d8330a625c9f1192fe494b79872e625c978a958c2942b1550ec4ec6b13d24ab589d8de34d17)))))
(br 103
(br 90
(k 8 28 0xb4a4a4841a2204b090110146d3b14d494ae92128249d1911b4e4aa8554a68b10de296bc9121463c87f1020fe4783f9322e6ad82a9420f23e82b47916c6d827c731ec4e45688f142514b791d0f62b6b9899025a963fa3609f1f451c810f2264568a12741643e97227228d274d449c36d3961cb183d81f47b122ad88528a5bcbb9170d6272485471063360d87f2ce58ca58aa9252ce2148b96328eb58b1a5e204259a62f24bc8093b28e0e6474ba9694d42744f0488e628d27056a4ec384e87d34c348b907d58d5f15f1274044f91d1b624c1bc2bc590f6474408d34d423a4489d0b64c81991e2e4568498b95d4ab01ec8f17a2650114258c5b4930d251c5049c927276488db07f2424f8b90d32aca9)
(br 174
(k 7 21 0x8d850a8e36d392f2554a593d13e45c9992f1012ac15e93a4a2e4af8b2a321429a89d851c49a369a92510212c4f87b1252ac56855ace57c51d191b64e85191e1412f44789295a28250892a4e2043c8ab0af2742bd4f26627d21)
(br 87
(k 8 26 0x25e12f2ac49a7217424d470a94f44e455a3a2e693824cab494568688552965ac22469a4a24a8c9271ac3a8404a918b4e45154b0ea474a988328e1e42e93b13b5ec1e4a32ea2f2b482b1720d65695b4d455434c2e64e9564f4aaa72464590a9b1249ca78590762745c9670ab6d4cf94715a14c9997b2b69080ce0e4550d6282519892acad89aa7626aa38d10a62b42e8992845643786b1a22969290a06f037a42a3a822423986b2324742e8a310a10a4c89aafe0d353d391452326897314f276928c1ade49d1b)
(k 8 29 0x9111b2a43c9630ce82313a1e4468710a618cb38770f6322478ce57c27ca59251cc2363e84e8de1ac408710f22f40311f55127a1e45e9012a42ac8f13961c1ed2128c5e41f4a321c24a3895159459c478ea11e4a9620fa3f849c9d0ce17c428550e62acaa87f28241849d393441624744f885156a289d26a484a10bd0a34e4a89351561ccad0a90550fe4888524c5149a9251565c85585587b28246caa94715221c428812444a89d0ee1fc4d4b90e620cd3))))
(br 109
(k 7 31 0x23c0fe228a54944889530e5bc1e4479164fc3387707925c14f4944891e4fc9d08f2c411e549270ee25c5886e0fe5e4d10d159c2a52f0a527c2a4a10830fe2981f89f28e4fc9793b06a5545084726a5bc5496a12527cb92ec378990e61f44989b)
(br 105
(k 8 38 0x53c53c21c590fa5446889383895e5449c84b2ac409350870fa5c8a79552ea51437ace9789a93222c17c970970970d6578d123659d6b14b2424e48e93515ec585d88e8fe46c9c92112e5085d8ee1391324dca58852ac5c9352324843196b5dc13924255c488a12be16c2597a1ec978a521c2a4bb05d90e688a792e22c9f835a961dcb5a8e18b12e0fc6cab22741425d85e8fe4dc5591927e2e46889d2942e4991521562f8670b91dc2ec810972c42f44d8de51c4f56b45c4f4468d9152394808830f214c5d8b58ba51c9a88b102274508611324782455523a404b39392c64849393727e55cc597b1a752c4087708656c1d91b0b614c5d89292f28a344a09632024dc42abe1565c8730af2c44188b14217423c2e9362d6a397709645cb5)
(br 154
(k 1 0 0x0)
(br 104
(k 7 21 0x9385d82c5372bc939750852d42c5254642445d88c96a495410514912ac588af5a44642e4972342ac2acaf25e25e43aa212f0f65a95124a8e8978bb17a494d90b10ab2b24dcb49a7366494a689916256cbb8bb49c4997b22e4eca3a721594e4a1)
(br 168
(k 1 1 0x7b)
(br 90
(k 6 21 0x16b0e52ba5149c87926e1845094a09f294a317b5f428d470a924c2acaf04792132a57890946504485011ca2ed19024c9da32579321ca156be97714a9397a2e43b897)
(br 75
(k 2 2 0x1ed17)
(br 71
(k 7 28 0x438be81bd27152ac88d28e1569086913618c3d8872ea27621cd922e0a628e4e5172425d49285f0531a45597d32a6ac4692708a21cbb0d92322844389f1525282ed3b46c4cce50a95ac1223e88b0a52a4af2f445c3789f1161f45284495e1e43f092a32394589411b245c509262643989d)
(br 59
(k 1 1 0x5f)
(k 8 28 0xd608e132b584b27e474ad93b0911211caa28a92ad1925e4e4152a089b0f212f2424748d95e3943c857a9e2a47115a0fa45ada18b28a232ae86107e3941f499090a8a3949d90a2b4af12515a4849c89525e519260930632ac9787f152c58a29462ceba89515a2148d0489462da5491d24aaa82783e9ca46d5f1b20454bc299761562aa2ac9f1763d84f8928e527a27a4a8832e28c9012722c8394ab28423215e394b1955494809392d62849093ebd8a7810a558de4049088b15a2642e95e9397a08557c54a2e19c45c9d82ac569521bc3e85694511a5544295e156af83587d3941f49f1192642948b96f31e24aafaf625e4047287b12f27253cbb1321752708526c1ac1552f364bd09394a24c8c9690a54e47289913e22c409211645089d08091b23a464bd15e4ec504ab07f1764bd5f0d91163944489d15a2bc9c921102928aa83f8fa4f9460a288ea4a5788b0aa1944f8bb12a394bd142204529172c487)))))))))))))
(br 141
(br 61
(k 8 33 0x2845892224e122af89ca02474909192d449cb19552764749a8e627612e4895a24a278938ae24e0e64b93a0db1221ccb524215c4283f0e21dc4e9732de13c5e91d65c11e2d8c29222b427a5e25e15d28d4719c06f24451a4e3f85886115a25c4d48f21c2441b8a126a204208550b52a4278570ee21c2586734e65c5887f34c1f4aa92b28e2841d48f3141a506e9396a2b46985309e05c3f8672e21dc438be23212e548ad0a92f4338871a43144b89129e284398a915a1fc339260ad0992442b4b52be16a9581c93a26a8e92e4bcb933c5293711626c21cbb)
(br 103
(br 81
(k 8 26 0x2b96b2764bcbd15a274a38c2895a325784eaea17e4c83a858a8a284ba8994042755f1771fc468c52aa27e4bc12d274c42451d13928e31c438ad4d457c9f8afa3e9284c8b692b09a95ea08910ea23c5f93a3444a8bd1452146295508d47426a9c93b336474b59454946d12f24e28aa387f09111e8c8a2abe2724ad35091474790a088731cc388524a23e5895f12e15c3f89304723e4484c8be322478b58e625424a3398a13549cbf1392b4a905e8c24952115b2be474aa89309312e4743f89c96949c408b10ea272ae8a3a5e3e83ea3e07623c9786b5ac1cc9898a1271521d47d17c49c8e89515a1d43987f2bcb5)
(br 86
(k 7 19 0x1322148e83198e15e9886881bc9526229e4288f5445f95f1522642d9221a424e9c8bf0ea2c449a4a1525c853c548972be438690fe28447c5095e1252bc5088f2449d19f08f95e554b6ad20dc4886f1cc65c488af0c71fc2f8810d212e5c97b0750578de1e43496f0be23c630fe2e44c901152205272d42a231c6f30e2fca58a91352d521)
(br 76
(k 8 22 0xfe3590a0f2588c70b618e51cb912f24c4951926a0db08e17ca087712a1943987f1f44e4a394f24a4ac4049706714c6395e24c488bd2a434c3991d17a31cc50489392022d873126504ba8bd0b21d48e91e0872a49591d18a5542f8692be4fc3b91f12e2026d87f1725f84c4850ea57c8c88f24a4d462aba08534ca10d30ea5141ad1d20217c2bd270972023984b12224c2451912a0b65f84ba3e24e4d4a695523a1dc6394723c254a908e8e66296a28a0b2345390f22fc3292b1621a6bd85c96a15124c9109116a2e44e4751cc9d)
(k 8 34 0xa38531bc928d12bc3369c9792a25cc9793149c9090a0ec218812324d410a938fe23449c9c8710d25049a8bd0ea11e2350124250831c8f2a41fc46b2e056c397706da4e464a891f26a234408a929e0ec9705a8d62584089716c2d41d4af2746286d85d0b612c408a92e406b2425789d2146d88926a2042183b09616ca080db1f50123ca90812e4870910938d65a96227234c4b9632aa69ccb9771722a4578e60b923a1ccb511e1f4515512da4649a94108f2746885e8de1dc4a8a107d21c9308924e2e44b88d2aa5b4699011274948e9212324d4214c52822c449406da5ea094f31c3988d23c61cb112e548ce1262449d9250ce5ac4086f2e21d48e8929b634cbf))))
(br 109
(k 8 30 0x27225cbf0a112217e5483f0c62952728e1692a53728a1843e8d125e1762343f9571223a88116229a1392a210c8088921c1f92f0de1fc3c94d34a194ab8989392d653caa8b90b2a283708e1dc16c9394f2aa0fc970a92721f4ab8751224e97e574990aa852a6247c1f86f0ea644b08810ee2bc2bc472321f4398b12fca391d1765a89b98725e21c2b8772ee19ca38b123e55c9309910e4749a93912e2bc8c8852ce4784c98a1372ae51d1f16a908a695d29e4e4574a7a8e132979572da654c3897ad628e4789b92f55413229a938c50d25ecb6a721f51f08f06526535027535264aa87d1222d4528551771fcc794f07f07f265010bb55c4dc9ca4e2a24085691a4ec4dc9da3229a2b52150424c8f9270e269c9c96b2ee28a2d4d386f31a4049b9414bd310b547417b53d41494c7)
(br 151
(br 104
(k 5 15 0xae8b1048932a29952ea5343a83795a1625a95e1372d2579872e62b433877202204468b92be428bb)
(br 88
(k 4 10 0x698698b523a5f89b13547c21cbb14631453cd9)
(br 99
(k 8 22 0x42850a9e2d4a28c52022722d4544c18bd2bc4d8a90bd15e1a4ab9263145c93220428c164711225ccb48d91525144e4a11022aa8099530e2ec404b52f25289396126a5c45198732a2e4b68a9202568554554a52729a8529224042024c9351424ecb896d176a285a9720bb294d90870ba294a90548b54d481030854946aa8c1a8a2e4bd0d32a2a6a8215a5745d91a2fa2342fcba88f2f210e69a9e4d4244b508761c2d447ada16a62a3a0bd24c2a247cbc97114a4e451926b58479a670cc18474a0926554b88ad0ae49cbf183282c38871774ec5e5a706f2c6b985449329aab8314b54dd31)
(k 7 22 0x11d05e9a618c4a90e0b6548731420872bcb495a1063388e9b226e4e5350d317e5a87717224e17d28e21c358a523a5ac6f2be47cbd1521fc5c84b28c2342bca511d1fc5a91f0874e4264d915219c930bd26c2bcbb09c8b52f45c89315153cb597913a2a48089b0162ecaf85f2142645784996a364698bb23c2fcc5))))
(k 8 32 0x14f0c48548264a794124d514e45698e2e44585496a04ca6e28c4195b3065b4a69a330e67cc72fe8c8a8a3a093264c1a6a4ac61d270af5bc5ac9388f25c2f8a58ae84988f1462b53529e29e9388d31c908529162823789c9b28f8a094f2ec15e9c9211022949a85f12e4acc50a30932bcb10b4a9e2e456c26583336554478832bc4d96f16225c5d9a608716d63cc7232132bf96b08f2d44d5550be1264b99f18a6bc9b8b12de2ed3b0c72326893f51c0a330e34c994dc4b8c731655463d5733e6bcbf89a96a20c928c50d92722e45789d26a1bc568774fc4fd4f0992c4b588f1765f85d88e8d951d5f)))))
(br 146
(br 71
(br 99
(k 7 23 0x3121c45f88d0ca13e4e8810aa50443845ca95ec314a30cf23a4ecaaa6a2ea5a82a4db2ec2d4549361364884da4e0933149397a13a4d44d88baaa61c2c9890b6474a58ad29417e978932bc49c53d3b34c2446f49f23a2bc9a93329636d19)
(k 8 27 0x25e2be6786b16a1fc4589b15e5ec8c8c526a4fc3145d8731361749a8a517e4b85f99b0ab4bcc589c98a34c1624088b18a34caf85d316c689715f33c2b55b31e5ec4d8e549c1a621ccf17a3d82bcab19eb585792619e9d80e51f4ab2fc8c8bb1a6244439270f625d5712f15f21c9c93b019d3b316ab8bb23e9f89b24233c9f07293f04e5e81998a2744c8ad84b04f9064089f956156458728d232257cbdad60fe2e86318a1163949f9270e56ac4397b2b62d44e8fa0fa22c3f2fc49c590ab1221ac4589d0b20fc5685f0c64b89385f0d22f4569752fa3145548133c2b25d8e523456c9793f2be3944e97b04e1fc358993421ecbe88ea32116938e617e13f342474bf2c42c94107e2b44c8710f627e4f85f0c63143e89711933c468395191cc6f0c519e2323992612e1e42ece513a63c979362762ac5689b171464a545c25cab97b2be2be6789b26a1dc8c91d0872ecdb))
(br 86
(k 8 31 0x1710cf17c4bc4bccf1af45c45cab29618eab84faf624eaf84b92718e5782f8e52346b17e12764c4fca30b54bc56d331415ec2a53b05ca4e27c5e8bb1ec49c3d8bb17a2ac2f8a534227c49a2e25eb5831ca955ca5a620be25c9b05495527224c4f8db3424d4b08638970e2274d09af2e25c86394a18e4d893a422c431cd11ac5fafe53c504a995f0e613a5c43a88d2664fc3c88529aab83395e1bc49cb51623443d92f17a28c4b82ae638bd0f64f81ac9734e5dcc399e18e97ad61692a49a9712661bcc79532fe1ecb591d16257c25c9f1b2458938a926a28c4b8b10f65d8978fe19e48833c9724c12eafa9624227c4c8631a22346c89106733cab06f1020bf5c4a69a11562c4908d15ac49a2e2951f)
(br 66
(k 8 23 0x23e2d68ba6257ca992f0a910e294b49a617a514729690ce20c9116a0fa3b86292e2625c84ba4e05aa2e25d315844c44b8c22764bcb5867176274528c50bb27c3b86292e5789384fa2e908359021762f4d90bd1266882ecaf36c26c438909b64e4998bb0be4ec4b862aee1b64bd4f06d97693890ab665c49d7b16f1a6154bd89329e18755d3b13a2aead84f8a61a62e46709f5ac8fa2e2764846897123a63cbb9331b62bd192966389392f2be2a40ba5793f2d44bc690af19c25c55a2e1563b8b08931841c4308c52d249c7d12136c5849d0b5264438485631a62ee49d2b0d3474b9054895972388992aa14421c498ab11a184378a324434cbd0a94857109713b0a9314ada2e2bc9f98f0ee21c4985a94524234c8e97227293a6224e5848106b344cf)
(br 81
(k 8 28 0x18a18a4c45c8afa7e5f88c8c51263785c96213e5a8a50932bc0672d65597e23832a6a18a3d8b58fe18a9789b13f25ca987290e17d2d4cf15b2be5d42f9b30e62bc57cb79731725fcab8bd2ac439792621ec978df93f2b6a9a4e25e2acaa8e50a52a44f8ee0a5314238ab0c21bc2452729a2c44d87b17a21cbb0cf4844bc93935136294588bb10e6c84ad2734428a4f91d26654c3789d19e56ca589b15e2449093931c5ac534ab2822fcc49350de6ec5d95315e1563b93f15f52cc783b9264bc438d91a22964bcc73562ee18a558ba89115e4d4c733c57c40921122294c794130e3643b8d112621ca998919e3d83788715e31d7b0bb49d1f)
(k 8 26 0x18e49ca786394f12b2bc2bd3914a204358579562626895727431c4f86392e8b84e4d318e22c9397a1a64acc506895e29418e9c97a162628db1e43149a92714534c9c89dab62bc458ab2962729582599e0d35f44093512652c558db4fc5e4315395a4bf0638914e555135052a726387b47c504418274c727e22c4b88d27a2ac1286911723e6287727c1ec9b0c72440fa4f87726a26cd307d10624cbd027d7325e3e8691162826d81b63ea8a988a29225f80b64191f0ae1dcb593b2962acbf18e5285888318a9583392b12627c5295e0fa1b4812a427c1cccf0bf5dc6d84f97a24c8f8488c61a663863af61352fc3d8ab29457853ccf09f2fc9704bd354c42bcb10d6225a51794644ac4e4a687b19e6d91725e938638732a45e49b01e8c725c4f91717e6296a15645c3591f0ba49cbe9350e61ec498c50c52944d8d10d318e0f4498c52562a43d97a2d4d907f15f2bce5)))))
(br 151
(br 86
(k 8 27 0xa916a36449c5ac6d96a24c3d92b1762ac2a4671620c719e2fc3c969654aa947132a882d4c74dc4384c9b29a85090a2764cca50b4a7a5b4911a22024dc1365a8731a24e85ab1a2445288d063932a884e8ce214548378b51326ca6216a26caf85a9b2294b4a2e16b26a638d122e4fc578cf13e26a5aa3a0549b62d4b68cf13e6385b12628c4393b2560db18c4d52b2fc33c638fe1ec5584d4bf0e628c5287b3642fcb132e15119ed98ab2d651cbd0c726a5b45a9360bd4cc5a94f0872fc3d8b12ec5442ecc73442a45f97d45c31c9a8a79332946d8d116a2c43d8ab18516a5f8cf49d39)
(br 76
(br 103
(k 7 18 0x7d0ab2564ec3b95e1561ec409350e6698830d30ee5a83b8bd23c2a4bf06705d34ca091d1028b851ca922e2141f49d14224c5c8b53144749aabe25651c4990e13d36c698870f623ca390149c0ce629890fe17c4987317a2bc438bf2be4d49388116a5185ad391b616aa097323a49cc7)
(br 149
(k 5 13 0x9c9452822740de579a64f42ce57a022045445a8d14c44c4a3a6a2aa4c4a29523141dcd9)
(br 108
(k 5 20 0x28c3144d87f0ce16c8098e284b5869a2e136548b12be4d4938ab16a47c3587b)
(k 8 26 0xa94e49a91d16a51c518b902389127453c9c96b1224ec2aca52a426e518f21a48b84889323e57c6288f13e404b58a32d42449a98724e2185197222e698518d3474bf13b16a2a4488570ce2c45088f1461cc499671724744f96b28e578555392d24744795f15e63c4a885152438429a227263c4045b2f434c5a9b734e65cd593515262c4392726e27c628344af2ac9d9171ac31434d1716a3d82d43a89f0bd34caf0ce4ec2d4c51022949a84f9721dc5188f10e36c9b0db17a10e338bf2761f45c88914a1d4c389d89ca622c6a298a1362a4af1392148e859c4b2762768e9a615255cca89ca761a68ead60db5145f8a31a22845e8b54043426d93b20221c4092227223ac48aaa6228a9d8489025a4515410519369aaa20af1b69c88313e4d4244bf09b2f45c85b09b26a15e6d96aae828e4f5414d455cc51224ec9d13509b4c43788749cc7))))
(br 71
(k 8 24 0x24e0528932bcab05651cb593b2f43585b0c21ec314b50de36c8b85e8870de2742588106136cbb1b227219c628505394ecaf8aca4e14a8086c93a1b2378afb362bc2ac57cb12ec0fa55ad64740c69d96a2826d97e0bf49d350bb05b2fcd30bf0c51522d4398d62bc4384c4d314a4d820d3b16c294a8a0249c0a64f85b0de21d350ac8de11c419b932a55cd394d0fa62cc38af3062fca788722e16d9309f10e0fc0f8690c245cc388d0b62fcbb0a92662e25b5412761bcdb31c5b429aac8c545cae89d2fa28c4c48d0b1544af8d308d05b2a4c710121c5d48114d202938245174f44e463a6a16a1f45885f0d212cba8a30cea388b93b4740c22023e9523144195f0ee574508bf36ccf)
(k 8 25 0x4d4ab13e3265e8a10772a45888d16f314574544c52be4d4c585aa562c4b59570dc1dd1f02fc9d11a2447d19c5345795f15c4e48091d59c2f495a8e15f5046295d49c1221bca3a825d851caf4cc091152234bd26e3589329a0ec27c4b0b6272272aa9792de5a4a293d4ec5451d3121769a85ea4e6385545891d0fe15cbd26c1bc2ecc71524389a94126e5749391f2be1fc5a8ab25626cd90254ab16a5789386726cb59472562ec2ac8717d4742bd1f2be234d10f605d234575350d1214af84298a2a44ec20d474cc56499a4e13b2bc54933282638c392712b2bcb507d2fccf))))
(br 156
(br 86
(k 8 24 0x4c82649f17b45cb687531c498a30f622c3f8439762a255847cc70a098ea893b2a64fcb69b61365880c62454d2a65ecdb262474ae8931ca1263f93b09f45c3a8a52fc1544384295e31cb687533c28e0b38e25799e3946c8a398e18e9b88f5446f09f14d33c3c87f27e4dc5189d1b20f25f8af1764745595d2d4146a38cb977037a4247c4c98e1cc3f88f9521ec9599e14f33c8fa6617e588ab0792944d8d90c72ec45833a7e9a823e51c9d9532621fcaf16255c9baa22d4639a21b633660cc72ee54c5287f1b228c4b89b25622c5d9170f626a588529563941ec4c88b1524d46d8d90db31c4d8bb2d428c638a7a2e33cbd05295626418c8b16a4ac6d8a0a3e11e6786da6a5f86d8af4dd27)
(br 77
(k 6 24 0x22e23cb38a3264ada8e4c4cf8af26a5645295308f15e4993f1b61b6938870672ac31cd10cf93e61ca094f2f656c6c9530ee21c689271ec4b8bb)
(br 76
(br 98
(k 8 26 0x71296294ad852aa24ec6f4528b129a6d49ea6626a294a288226695852b821ca2c51d14514a3484ac9d13e33c9e83d1261d43d88b0924742088516429489191604d49550a30f619ca68cf0c75ac5351f07d4742953b15727c29ab58a351c152678671562b64f88b4cc1e4b14c40e23e86992b5c4728851b217c3482d98e4dc45d5729a14a449812aa6a54f16a17e2ac610a6a3e61c8e92b2625dc33d3f24e55c9b8a51cc2944f93f24e22cae8851562fc5886796a6d83648b88531ca1)
(k 8 23 0x15729e2c4c1aa22d4a98a7a3a4ac99838a8e34415e3e88f2ce2844a8852aa6245f8b50a34ac9899e28e394aa8cf2f40af53ccf5ec47c47c9896731224c47a8e21c31ca52a611e5ec9a8cf0d60ecdb0832d44c53f07d2ac404950c73642ac9888f9b65f8a096b4aca907d0db544a9a6e17e2ac33c9318e8b855c9897e284678678ce1f4478a308f1462d4a38872f631d531b2156688578d619ead85a9352fe28cad88f10a1ac398a114a4584597a17e8b85e8b50ee21ce093123e25c6d97f1b23d84d5414ad2715b11627c5585148ba625a4abad629421cc711d11d33d3b2aa50424e678c74d49b85789724e9583e91726221c33893aae23c579372fcd3))
(k 8 29 0x2969996d32e8f9352eeb595b2562944595704d44b4ccd9852cb10cf2f4498d914224445867a3e624574a5ada5042da2447d2665045288097a5784194526a25c2663e98733ca95ac4cca8a7627643a8e0b115e1dd1f25621c6c8a517a558504cf28e9f8379675ec5fc678d90e621c7f0ab26656cb998712e5fc478af14a22c3da4e4dc18e9381f467a4e5042ac7b0962944389318e5ecb593b28e55d5d0cf2a4bf91d54c12e23e51c5e85f0f21fc5524e6792b11619e49c49c550ea4ac3f95e1ec49c5795628eab8a3a6e1dc6c8a52d421c8f97619b49c51ccf2565ecab93711f5ac9d89717631cd11350245272f656cc4955574908d918a2a44c4a554c8e92b2d60912ad1f15d19e4f89f8b54ecbf))))
(k 7 20 0x2a5752a20655449396d595310a95a46255509faa245c4da3a1315444d9172d249cd111d2621d4ca97529e45caa90e12722eae8931362c44f88b99e176428439521a4af89527445c98a7a0a11bca587b091234548ba90207b33c9f11721c4585a97616a4984e9560b55b5550c726c554bd16290816aa795e22c1cd1f27e15e5553310e0bf545950d24dc655690499312743d91f574558b107b2ec31c9b4d427c4c8b5131244e5)))))))
(br 114
(br 101
(br 85
(br 95
(k 4 10 0x14a0fa0fa258951464d4529521bc6c8ad)
(br 139
(k 6 22 0xb51312da2d9c315259d732d64ec959532ae4cc46855d3f0d24f4b592b2a6495191395bc2c28cb260b64cc5f404c97464910c50c51bc114a91f40b66288d13643899b2e0c513d5f)
(br 67
(k 5 18 0xc7aba2944845e8ad083a72509252ee52cab95111a26d4f27624a4899312528c47877)
(k 8 23 0x448b64b86b13523c3d87f0af63c2d4294970e41ec8107f2442c255c7709e2ba3f898a4a2844881fc9b2042bc3f8c62a63dabe2be28c9c8852ba13c28c8f24a19c4b08f14d1fc9307d09a88a5784f135494c394f4ec514af963058ca554d3f062aa6a68ae8af142244c399b64c4fc3ba4a29e958a7a720ee9d8de27e4748c907098aa6ab94b14f4e44fd252762a6958675dc52c3d83ba761bc4d89dace3148c94f2fe4e43392b2ee23d3315331e4d4579a330e23c2b9391392aebb92b3b670c3129091d2a255ced9c353c63d930ce2c63b89fa4a4ed830549511fc909452ae4ec9c94b0ae0dc5b41dc390119b2958b52bc4ad6f058d775fd5307f19c1bc544b512b1fc970afa662ae578a9a325bd5d13b2ee52cafa4a1222c63e8a50262a46289b0ce15cafa9e2ba0fa4b8a5296184315190a10642848d0fc5dc1dd6723c26ea58c98ee53490890a5624c3783718d6b))))
(k 8 28 0xa2a2e22e20226212e8ba3224425c2f163544af96a16c4293915a4dc3894a1352fc7d0632841bc2947711e4643a88126c22c45c7b2ec2b4a30a317e1324b9330bf23c56867176548af8568bf45c3187d0990fa548ae2bc05288ea38a12bc95856a9e1323e818ca52aa4c43e8791022444a94f22c1c4a31191541c89b037a9e5d85289124c08e52a2e4948711b0e645c3084b0c65ac3b8c727e0ac4789315d15e28c2497e4cc428a91172eca685d8bf11e2843e8a912626c7b24a4685498a2a215d0de6387917623e518770f69d863ad62ba9f88f11611e8c84883788f07a5292b2421e44656b0a32345684d9424fd4711911a5f856a4a2765a84948f2a414f2ec4590eaf89d8a3232494b58a93149984ec9b2ae28aa392b11d5b4c3850a7a2329988ea7214a26d3f08f2a421c45abe10e8f8488a52fc47c9094d24a57c8c98a8b97a17a21c7f))
(br 131
(br 99
(k 6 31 0x30e0de2849a83b13a2b41994b06f0fc2bc8f16a20c4989b0962ed2329a31e9d87f0ae2e659c2153b2964f857afe246ab85a53b4fc54cab8bb26e9c91b06110a4e52111918a55c9c93513e4fd2518f4cc4954f)
(k 8 23 0x22c4c88f0e251c4990124228c57817692a8e264809672ca57ca9a325b413c308d90f22e4508a312357c5da7a055a4a57d3b27e284a913b46c2968e88ca024845347111a28c549554dc4ec8094d27a53c5087f11e5dc908ab4cc2a5391392c253cac85aa424f4a69772be49448cbb2669397a5449a855823c42ad690857aa215e5884293225c2153b09f51c2e82a49f142544ae9572d20d69998329e16c711571565184649f57c2d4929760bb48c998991cc28c4f82fa7626c1c55f0b12ac5d858a9e29ea88d9142264870ab29e17c2e8710d2364a381bcab1621c45195e26428c970ab2d49daa628e4ec918672de13c4786f2a225c1f84d09b2845a8428fa16c348730872ec6c8f60852ac8c9570fa51c2ad3b24a0e69083e96a2346c8b1204c5))
(br 141
(k 7 25 0x1ec7d12e364bb88515a23c6384d46396a21c930bf1468c94d0a92329283e98a14647c5493249c17a2d44292715217c6293712e2c43d93b51cb59360bd21cbb059cbd18a1cc4da7613c1ecbb57c24c8b05a97a31933090ada23cbd95f16a49c4b8c517ea78628bb18e5c87f)
(br 146
(br 94
(k 8 21 0x27e548afae22be2b4b107b11e4d84798a66447c5c933574958aca7a2be3f827e9d9235c4589a1157664a587d1c45ecc0a5206f1562eca5a7e1f4b59590f64ac94b120f208f1cc5d9621a43e89109ea28bf85592293834a4791f15a65cb10fa14493a7213d2be55c912564fc13545252314d095d46451c428aca320ac1e94d09e1cccb857a4e24c23c9c93d07b1764d8b91625551715a136bd851a769085e45e4714642fd170c71fc5596b1622962e4c099729a49c3d8ab126564a92760e2bd83e8a22f6aa851abeb08638bb15608d484c524e2a461)
(k 7 23 0x732761621f4a928a5ec1dc7b0fe16c6c97e15a48827cad0f62acab9452342b49308f4641625f95e07d27c8c8b92d44389b1320930992bd192d63645d9172761324d98e1b29386390a15e1a14acab11e0988e24f921102234204990a32c421c5791eab85d8429562788f89893e26c390a31762c4558f615626cb59472561ec3e8730e22fc518af364c5))
(k 8 31 0x1f4528578fe27cbd264ab86710625424d351370c71c460d3513a4583f8aa25c2f49b08713f0992a25ad4729620c2987d2a61fc3598e15c3789713e4785789b2143d84748f9372f49f89f26a51854ca32c44ec51d352b211c6c94f1361fd331472ae4ac9d8a32661eca998929e554a90a10ce8b9270a513b2f44e83888b89f2a49a95a29e938612fc31c4395d26a28c1334ecb393e53c0a55523e116a99311625684cb2a0499165697e18e3084c8f613eaf9790b6a721ec4b97b13b2e44388524e26d1753409993e484a9a764dc9594648ca791716b2bc4d98a13226c508530a219c9886113a25c628a915e1f458804587d5aca8931314af4e44393f14a2345f897132464af9462042fc911272e4ab0730d24c49a8a32be48c4093b156654c38970ee2bc5c85694a11a28cc718a5e43089f2ec26cb5)))))
(br 108
(br 141
(br 181
(br 151
(k 8 27 0x638d116a2aa8689d2dc2dc931362b49d91f26e2e2356a8857a8e56ca096918728aaa9631b92aa6ad371310fa5c51f0c19552dca391f16a1cc48963434262344af4ad390d317311d34caf16761c8693527647c4796257c2722bcd326edb85b5371a62aa5e89b0c72449a89515a1a64782f4b757c5881796a05e2f45689111e5189ca3e5484dc98a72504c790d26a34c5498a0751844d44745696932a204468851a60dc544bc8fecd9832520ee1fc6705e5b88f0731ec625010569012dd5f06f2446949b97913727251c6995f202a285ba1a0de0bc2157926e2ceaf87111a3151d037aaa8f8fa0d315a4a4af92b17a5b9520af0672dd3910a2b45490126d931375bc27211e1f4a91325b85052b24c578a3849a723784e53531cbf)
(br 131
(k 7 20 0x13b18e19c3992622c5897b16a3443b8d32be0a5a3aa295510a2a4b095124a23a4dd4f15a0fe2bd4118f4cc3185787751c51492abe5b82a4b718a1a29b8a52962c46986328e22c498be0418a1122a292126e4286711626e399332763796f)
(k 8 30 0x18e26a11e28c3d98a23431c6115217c2bc830579323185f91626cd192b51c428730ce2c4b78771a61fcaf91f1390af59c484404404af504258a2a6a1dca58ad37e47c514698ce28a5544997e9b8a3aea2ce1b88f94725634480ada6dcc384cb3e2f61c5292ca4340ced195f15a928a08ad28eab8928468831331a29489d139264b895e05e88a2a41a95e314b290d1a41f48f07d2944dc90a022f64348531c2be5e46396723e2f4988852ae52d3715ac78aa963356634c79652961812bd4711e4a45f9252ee5451d0184af9672aa52d37252d79770ee63c1b9b709609ccf9872b62144788326c2f29b8c7302242a396524a08531c929ab0e2948b4a1a18e8e841b6e282a589bb1e28eb399553cb7)))
(br 91
(br 151
(k 8 25 0x17d2aa069acec199736247ca8a7256c2f53312753c544ad95724e31c49caaa02a08959415dc2cea2895a82af85057913a5a4be8bb17a5b4b18716540a5145265015049c84c90a314871312f24e53f163137584a78d33125a499b1e2821410c66ad010b21c4a882ed012c6ba9895144cd395c42147145daaa2663894124e2aa9c85d90e2aa4e5714a424c4a4672e2544b0957256404bc894aaa4dc1f4bf18aa38ca96925256818d3925658c378bf0bb854ae6a099517e4c8a0a3e256af8438711525d82ed954cc33643af218334c5f9332eea3a6a29e2642a469aaa174be8bca6a2721395cd453444e45f8591a6314871276542fc378c51a64d52b0872ec5144e4d12f45142fd014c424e5a94f26a5e55f43434c5142d55113256c9597310e42842a6e2a25e5310bc8c69f83d8d353c4dd3514729e9c84c9392b64fc5e95124c5f817a37a024c4588a10c24a4bb17d2e218c4c9373451d)
(br 95
(k 6 31 0xa0925322584b996d30661c9b88d0c252cad9792ae1dcc688f28a939011321f4c7893a9e2f6948bda3e4744753f060d3f0ee4183b0a932c198438f610c28c4f12b53c28cb50871a4478ad13aa3893)
(br 187
(k 7 23 0x9aabe28eaa8d329655cb29871414ac4aca391f4fc282aa97a24c2721ccd79275046294723e24e958afada61c4acd12669b8939672569489ba9e41c4944948093924e6754115567c26d3525263883ab62425a5710478ad27e9292b17658ccd9012e24dc8fb1e15f2aa5b4c7a6e58c4395b0bd51c9495112126e4954f17641c615391371cc95a3a08e93210e63d472ae638732e210e8f8c3b0657d0d)
(br 163
(br 173
(k 6 14 0x18ea79250761dc5a8b286989e53caa87750418c6f25649c4349294157c4aca309959c4d49c8b51462ec5e84d89ca4e28cbaa4a2ce688639265c53f)
(br 52
(k 7 20 0x13f2be47c939bf15f26c60c6711a20c5d84186e0c6c3863a9e09b31c8f0959763784186f1522ec658370862741bc670c718c958960c24cc639370961f4688670bb1bc3b89e11e077274af19613c2194f0de12c529210c22349b8bb10e69831c8326e4984e85d94a26c7b)
(k 8 24 0x7d136c78cb2ce29e5d8773061ec49863a020eeaf857cbb41c176638830f624c5484f19c31d3712728c9586309cb722a4184bd0772ec58d2910149cab892abe60caf069983264b488e97a57c57cc19692fa938bb4fc0fa428b514a49c58d250d124ae2842aea1634949593752c59c59d8521a52cb298b24a1dcc1a7215e294bb165450c70de1063b85794621c51527183252478308a91764e460d2734c49c20d2523a554b392b2c64ccc1971252af8af92b2aa4745693f38a4954b0578930fd371252aa4dc57849a56a7849c49a52c38528af0fa2241a6529870be23c6390616a218ce96214a3d93713f24a4e89c8938f65189288f26a53c9315a2c8aa9712a257c1f54129e6a4b496d155435910f426a1e89a94a4951f)))
(k 7 21 0x21d3524a93894b1a5d893af6262544ad2662828f8632e213547cb3aaa14558c7d1554dc868c098f0ee6dcc39b12ea634b49252522ec5a4b8a8a56ca894b47417c6885aace4dc5093121a1f4a59872e256c9994f252474aa9574ac4ac64d373622a4869354fc05f49ca797510aa295515228299899a626dc5d96725643501)))))
(br 61
(k 6 26 0x47821c0c222c8716c62a8e1e4264a3126116af8bb15a53c4bd2b2f613cbf0af9765282792f34c398a79364cc49cb518f4ec3f8d1)
(br 187
(k 7 23 0x2f4772ce18cbf87f0bb27256c9f9b328214abc93331e25e2b4a5a6a26a53d650bd26a8688b0ad34492854a0e0712665e88095a1dc4682b087184c093f0a534a434bc8d126a4989d0ad2842441329294f14211e5e880a1a4385727e4cca9176a398e25e494b792949c09cb513729e5ec939332c4af91f)
(br 151
(k 8 27 0x8089319617a32ca3a7228232d950bd4344e51d0c55e49a88e8295674e4d292714618c2949b88f17a32cba8d30b219c3287518a4e54113911d24d311871452f498a1a0ce9a98e12731cad26628e17324e57a8227eaa9370d359caf89b8e66542645e99523a5d48699309618e5689d126a789c93523c5558707d1264296f135126bc8de1a65ccaf92718a23c568672ae3269b96a0a08a10eecd84b2e66c49a95f0ce5bc6f2ae49c998a306f23cc38b51a65d8938a327e4ac2b8c506992b1bcbd31e2b4314a292632a4ac5a8ad4d4548bb0871cc8e97e12621c10e5f8cb1762f41dca32bc998ad2c428ea093506f2b458843af22d45f8bb2668f81265283796264c24c6317a6544a4771515042445e93549c24c612ae23a9b893abe5788517647cd1)
(br 63
(k 1 0 0x0)
(br 154
(k 6 23 0x1392bc5293b3561dcb39373021645488d2de1cc568b11370c710608e2c4bf11e3145d83a8bb1022c48f94a2b42c45951cb390e28e9499513b344264b392757c5a933)
(k 8 29 0x4089c925136214278bb1524042f85e91e57cc394a5bc0a5b0e52aaa57ca89371628f8bf08f1012f44597914114111e404bd11a2544e85791d20e4c88e93610ab48fa14a272639960cb294a11512b459cbb028a82514578a10e228aa89213142a25a4aba521a55fd2511652cbcaaa14a2724c8ad14f474b3a6e12541d6f0ab96f41c8093b26e5c4aa96757c264928b6a828f89289298e29e5a46288b2350d1411415548682588d24e5bc4aa9e1524789d15a03149931caa93921abf96f2be4848f861196928bb2fc32c8f83ba4e5949c9372c5470c71465e49890d23a20e928a115a14753cbf14f2821cccb0af3445a8474af2940712f53907a262528a10bd14a458bca6e63c285830ce1412bc4f10a256548b50e66282543c84f11a63c419252bcbd8732de0ce5489d142314c39830ee21c2a48f0a532c2f86f15a2c45a8d126c93))))))))
(br 144
(br 91
(br 131
(k 8 24 0x7f2964388b8ad142a793728e10e10ea08c21bc21c8333e4cc6c53f0932d45ac858b517a23c3d89b0a32c4658c513a3e817a26d3f554b89171395b4d28652fa5149396b0a927e9b89ca4632a4e8ad30a2aaba88ba7a80853cc516a10e6995b2962f43d85e9462ed1d0aa8aa9255049b90113d2b44e8d5a7210ea5927266a78770c6398504106b5a4a4dc299391ac8e95b00d52511a5e8cb11e2c4509360aa808b5a662729481264d82111e1748097a5a88e98a14114120d452aa1b4ba8ad266b88999252ecaf)
(br 146
(k 7 21 0x21623e5daa65842b54b2d645c52d5b025d7f3025545a8af5055715522e1a4bd0bb15a9e85798d1f455c5d8a313a5aca58af5149985785a976274ab17724e4f42fd530bd52c9a9332b69c82b242d4145c6984395d2c234c3989c8fa939552d661c58d4b10b27425c932665dd4f0b184397e47c9711e12e698af26618c4e82c8bb52c49857946a3854caf0c518ea79361562aa50426caf1a62b41e97a1968b8bb4fc49d2b)
(br 101
(k 7 24 0x13928a4d4a386f2c2a7a6e17c2f633a3e0fa498638c60de5688f27e2c455831d992464fc69a2e22e5d85d9360fa2b4318ab04223c4b8a929616a1bc478b24fc178a7a022ecaf0a28af2525a8c511a1749e837a6a2aa5b4ae9b12961241e8351f495a8215e0d2a38b52ea28e8e93f26a2ad330b527e45cbf)
(k 8 29 0xd314f17a12c5195b176127574c88852e2274aa96b146a9b5e35eb6869a6a5dc0ee5156326a07d4ac559350de1ec419a62ed7f0c523c49c5da8e2fa2f49a97e24e2fd9f0b552c48c2ad354fcba8a293f47449d3d14104514160c5ea8a4f452d351472ecba95510a4fcc701fd6313a9383e9a631ccf83fad61cc478bf27e8b8b58b58fa45c5ed7527e2bca5a3e0b21472c612e5f906a296d12717e339010d32ec48dc515a22e398a385daa62b4b596d2bc51458d172da52d95041a82544b0885252564ca96d15e31cbb96b32261ca592353c6551f02d53947d550174bb28ea08ad2da404aaaea4ac23e2f4a5ad654c2d480a562b53714729e4e4ba84ba165045da7e12e5053d55c27a674348ab47c4d9612fe51c8e8a3a9e4fcca8abaaa4d533))))
(br 94
(k 8 27 0x578a315a9295528253c8e9510c515a18a1e48e8a2ada49847a160deb597b0af0fe5acd310123a53c348ad28263a0e11e5a92b2660c728a4f49592618e928ad0ad1bc8e9770d234d3f028c5a86f54d074dc51c23c9c9870d21fc5793f25692a4e1451c4bc8530ba4ac8e8932a25ac69877282554314c710a4fc5aa4615a494518af11e5d81f5254ec10b51c5897d4945a87f0de2344a96b47c08f42c498499464ac9fa4a4dc0d5232fc2ec4793b2d64cc2b4c745c0b11d4808bb29e1b45488d1125790b24645c4284e4af23a42c4292322e389561762b44d93b26624c5591f1463d822c8ba4a49c8e89326e48c73)
(k 7 29 0xbb1161cc9195526e204bf0fa41c9d9751352a4a893311a4fc1765895e28427648c9f8ab24a589172661564787f12e65832cbf2d421c2bccb3144286589742c22c9b0cb24a42c6287f0ce1ec5488513645c41c9724c1393144d56b276404a888d1964742e8ad2bc548811765dc4d9470fa1ec8589720e5182bcbf10e2ac6288914227448c9b11e20e9387f146698c7)))
(br 147
(br 131
(k 8 23 0x2649c8bb92f1a516e14a918644a566d39352266ca8c295a2a25853d16f27ec585dabe2aebd8a0b0210eacaba15130a9496f14f56c2ed7f27e63c5055f11a4f44c8675140de2f46296516a2ba68a72505531451324885ea1614f4f448cafab2176a084d92a25e50463a8a136a982dd4510e5fc3a8ad0ba53caf8a542c2dc9c885a8a5aa022da57c9f9532465884f52352c2c418e5b97b0635dca98d62442ec8f2722824bcc50488bd11ea0a1610631c9c8c51f525)
(br 146
(br 91
(k 8 27 0x51869817e8b92e23e1d86f42c5185f8ee2f6a588b94f12c4790622e278630672ac358688fe25e4d817eb185193634c834fc28aa598e1364e82f49b0bd2ac4789d1324bcaf09f90631c58c9b09b51c2ac4d95e1563389fa2e34c4ea7207757c9c917216514578bf25e18c3d8e60358d130e1ec3f959504b08bd18aaf86289d19d13a25c7d0f21122746895e6157f07d1dc3154f0a3b1653c689454fc2f42bcd118a868399021025046297e21a57cb10c521a18a4351719d2b03d94b58c4198709e18c0ec3c94a0861e4732b626c4c48f15618e4e8c5a7e27e3384d9532724cc979472b647caf0d14acad0af09b0acac62d4a52f4478971a64fc0bc4b8c52628b8670cd9812245188f2a458c29517204504418ad27e6044b8d30ce3444088f2ac2944b86114623c3149b16361453d171311e45fcc08651411544d88f10a574ac9612043385e9a62622f4d121c0ce53c8711e2bc8f93f2c4bb)
(br 66
(k 5 22 0x998519a61120aa489391a61f4a52d23443688331c9589b10247c3389d0a92642ecc50f614a558b5)
(k 8 27 0x10e20c4b91e2743f94111215e2fc3395658c264c50c61f418c2acaf52c28e4c8f603187f264bf0961643a8550f26350b0b11cc03390e1d457d5b2ae52cbf316a393f25e63cac8bb156698398ab2d42bca510b0994c45d87315e17e4786b09e14a2c98b04397e13cc79592ac5a95a1225043c95915a2d423c18d2f2bc3a9390e610e5d8ab2f42c451d2f34434c584bf15e9585587d18a2ec4793628210b2642a4ab0e65f8ab91229442cd30bf31456cd10bd2c413285b4610654d8f15a5ec4344886b07e19ccd84b0f21ec399770fa51c9f8810d12652b0bf1a267c8f88125e2b59507125e2241c85d29666c2588714a1f44087b2163f89b06295e478bb12e5189797f0c53022b434db30b215a69d5b173244ae856cad5f5471415ec4bc6b0449a751c9e96526a504a9a9625eca9450b7b2ac688589f95a8b816d4b2821bc4d90623e28ca594509b12f2b4bd2ec23e56ad213245c3a8bb20423c5789b4e4c7)))
(br 151
(br 95
(k 6 21 0x4a90e4c92928a4f4868d327253c8b89114620226a4c8ad2ac204bb04ca8a53cb10992dc1d45d86727e28cc51171cc4e47d0992722ecb5)
(br 99
(k 7 25 0x3c9322dc9185b8da11c4885289495317a4c486b2a142a29231a25d8c5a7e2744d4af06f06f28c4c8a12626284c45289b1465684713148c2c8910a31d4948a915d2f42da80af22723e880a1a2dc4293317617662ab619f2944e8ad45c26cd315128a634be96f2ba23c2da5f4b9a6a569592ae1229f8a28fa132a384ca1a16e2c8850ea2f42b51718a4a50b)
(k 8 20 0x48c3784a8ea224358a50fe234c58592020b21d4bd05297a4885e95a3162b8294559452f43590e10e19c9898a0ba2d48f0bd0c25d816a6895623c998272558761445915214a4f42589e97a808558ce1f4a38578ab2464f43289d10a5149b0e615d294b494528e85813aa089b4e4c505294527e1565aa7242cd313927e654655310d217c2d49b1674a45788f16708145ca98b531453c57cb52721529493303309c28517098aa6918479a61129fa8a15f1522841b8b3b36a08568a251c9c88f0a514ca78a8aa60ee9985596a9a826c5797a16a9a9172523150d2ecb7)))
(br 156
(k 8 28 0x15a54c2ed2312326c10e5f9560ada46319632ae4fcd597b2665dca787f1763144b88f19c2642d4bb45c45d2b11728e34c7b12304c92e34d172140d10872f45897b0d156c4c87d25231caf54c4d8bb12e1ec5f93328c8f82fc62af623c2a62fe3e8c52bc518972521ec428770be21c4793647c54d3f1a618e4e843aee1362bc8f8d62c656d8b09615e2a44fc4fcc1ac6d583fa2e1632bcbd17f66c2ce5794627e699330af23ccf8b1a3e282a78439012742bc2fe57a464ccb194f56c314bf2ac2bc318a333e48ca886727e23c4b91f17e4a48b98b1a6a38284772c60a52bc548a111e1c49a9510ee214b29a516aa98b1aee29e8b88b8af21a1445197b2b623c5e89b4fc4fc39b3e26a4fc6894f2828f97604e14a2f49896d17e34cab28a9b858c514a7ad2a997727a5449f90d4acb7)
(k 7 18 0xa38d30428438f228257a8a624389332ec45cab080a8a859370578e20d12ec8721a42c9ba521a64e8529292b42a25150d4ac2b611e5d92b0ce8b8d126e5044acd32a22b65794b1652ad3d07310e2943e95d29e5fc409411474a442c9593326ece98a1a22ad63)))))
(br 156
(br 91
(br 67
(k 8 26 0xa517a5143b95e1ec4d95b18e52c28e6897b474474670b12ec4dc53cc75dc4e86ad4f34c344a0865a6e52c63a4609195e9baae1a6478a397711e21aa7a4a24a9a851d374c41bc53c94967132699752621a691869a8e1dca983ea6e1a64e834ccb31c47a2e22e15425c6734e60c52caf2aa15e918579ab55c52d512ee28c4ea3e11d2ec658528a2a3a23c449a628aab869aaa11e8389d0da0610a2474389691622b4bb06d32c9e90d1a254caf0cb0a52ecc5037ac62465da6a14a1563287b0e22144e9460578b26590116245c5e82f0262a44e86732628c7d045d1d32c9909b98e1bc9b4bc0f6699532b632cbf)
(br 155
(k 8 29 0x54cb527a174319291461012d4991365784c97a0695144d8c5274588a90c51c40f45506719419c9990a16a224ad0c727e25834c9593345caa99b30a544579010d20fe638bd1961642f84b93628c328688ee274628b11520b25b4b28aa95e1428e93f13a544ae9610ab2b45489b12314218c569570964ac51a024494a0bd18a5793113a2145f87122e1dc9303589ea5618c4c9310af3142246f13ab595137e5dc2c6628ad0ce2743184c98e9789592e1a24283592f34c4ac4b16745c2d65e89b1dc4bd9f26615a8f82b4990b512c264890851dc4991732c34cbf04c95e4cc4e95117e4ad4b1cc60c12c9925223aa795727e29eaa8c51292d426c9492f23e69cb89072a6a08510592a234cbd11d1ac184428b12c25b45089913a19cc18a29a652c9f8d14ac15e5556b4cc26cac96d26254c4985117a132358a55742ba4ac9893329eb58ae92f26c68a022564bc8f8bf29e54c25d3f45c7d)
(br 177
(br 139
(k 6 15 0x2ce0ee528a78fa4c42951f0ce9a63152f0892fc3829293123e5a4b99891565b49792b55c0d6558d328e624bd9834fc4bd3305ad7f1acc7)
(k 8 26 0xd1947296296b389d06f06f2bc658bb23e0ded785e86655c1ecd30d360c176d7a520aa0a51648091d2bc294c50991a44988513a18a338309a626cab0af09c2822a2228a535653d554ac4a49e9830ee126578339325c48e9530852ed690b3b1253c699412dab9832c688d32a6558692e671c1bcbb28e156bb89b0e61ed350bd2ce5c4628d30852e655c5097118a274398d31ed334bc5cc4d4528a0a0247c42981262474ab10625c4f4d32565949299729653d3f0abad65c45daf635e0a326cb587f0bd1ac41b3625cc19291a609910a378971a65c4cb2ae262494a789b28219697a7e0debd820c9b56c15ea39772625ad4b05ea5e264498832ae56c4d94b5fc2ec5ad4b07325e65a3e63827e2944b13625c4bcaf2a612ec199620c3d868d292ec16a5d97a1a6ad8a9a9628e504688c54944742f5295ec09663a6625e66c698bb296bba0e13f1621cc3397b13a3e82f52f3069592923e0ec658a092e2acbf))
(br 56
(k 7 26 0x26c25655ca392334c31c6998b2661ec658bb17a224428ab4bc4789d09d17a2a45085d5d54527e04e9a6b09070e65ec68a4a0ca494bf11720e274a7b0a0551cd1f09797a47455aa211e194a394b24a4fd6512f27e2745f8ab4d431c8389907a4ac60c9282e9760f4ab8cb256d28ab0da2b45ed1f03ea4a2a97514b4d44e86392f1325c4ba9654fcaf0ab8d617aa58a899613a3d825912112558bb099284c5)
(k 8 31 0x1a60fa978970da51c8386715a07f55c4ac47455c279332ce528a90ce067694a309d1a52f2f648c3b897a0e2cea39a64fc4515308917a202554b987a2b52f2f603e4c4918b124a2a43693d2a61dc4989915a4e9470d318a5049493f2662246705e25cd78832bc17a3b99b2b65d4c39172a632c9194735659c4b9072f64fd9f0d323c24c55a9e2fe1a65443391730e4d44ca5e1a64e88311e53c9f95b31c2e22f4a793328e23d071564fc9592952c294a88b114619c638512ec15e274418a10a22a43389728260c3487d16b3363d8991148b8c72f62e2274aa8bd0d2358449962ecba93f47c4c46982a8d115e2c44986707e20c26424ca327a34c5112e2744bd171141962ed2f25220d0729e23c7309712b0e62597e18e28e1a24cc4ea5e28cbf97b29625c5d9071061ec4515617a4c88f29e4a49b)))))
(br 131
(br 94
(k 7 21 0x1fc2ec8087127654c514528850aa548579a24393308b31c9f84f45491d29622caf24a48c3b92615210e478af2664fc6394604f4931a69793335654c9b0fc51c4b09315c2464d8ad10a12c09b4bc8e92526e5dc1b09623ca327662c26d7b2a64cc6388b1bc1a255ca7ace22c9993b0de54c498a31ec5b44a8b11268b85d95d059504c5)
(k 8 36 0xea2c43984f0b24a4d332cb68550d125409ca10ba56c5d95e4cc2bc8b13a04b2c4a31512b426d3b12f1ec265530688a32661ecb15ec9f83a8851fc0f65892e1768b8a3869a461f4c193b17612c8b96a23c2ec438cb2a434cbe95b11626ca88a3276214c704d932494508ad16a1626592610e1f4c5028e4389e0f6459a648ca994b26628c53c508de4ec21d511224042ecb109790e4d8630c52a42ba514b694f2f64ec8e9511224f4cb087494589330cb22c4985d1064045d8a92bc52c770c54fc1ec1ec459763f818ccb26445c8509b2b44e8b50bd90e2742e8850f656c459450ee4fc9295313245c9d89315a2d4d115b06f32c2b8a89261a62643b9161162589b8931ac1bca309326c16c3aa7618a4e88509b2b45d98e18e45c284c523ca5))
(br 99
(br 94
(k 7 14 0x5284395223c544ad056b263f88511f5ac16c214ad11e97869a2e03992f2a47131420c5ad2326c244a889b14a1328087724c29648c991262bc4bc5d936308358bd89d9310966990e085314930854cc5ad3717612645845a3e26ca3)
(br 82
(k 8 35 0x4bc10e4593f32c6953b13a13224a4dca094f27e112979961a49493b0e617c3593d02c8891f4998210be1ac3489d3145048b11d4d407532c870fa50831ab257862aa213a4b87712f1fc28c9b02c8a108b32c9e89d314989510c226c9313f0fe808439520a88d328d2f23e2743b93f1164044b11d1425049f95115225e8086f2660ea8f88b23c0b60be5bc8b15213ccb2021ccd292f2c61fc2e89d11e8b82585799628c459222aa28e4bd3513645cad062a2e116439760872445d86f1162b485)
(k 7 28 0x2bd3517e4dc3a892935504428498ca2624f4ad056a6a2a4a289108f26c4290e2a225e9a93a2a252d5709b0fa5549491d15e1d4a891f5b447c26d3528c1d415a9a88b2bc6f0a90918ea494988270ba5f4b588f2bc21d4b11626c48c252ae53c1d5370ca214d3037887067514af2ae094b689310a5084bca911e1d44286f0fe24c458a145c27626c9995726e47c1894b12e2749f8a325ea388910a1fc9196b06724c378cb1161ccbe8258ea474c5)))
(br 95
(k 8 23 0x15711721c978551761fc1bccb16a0992a49295e1d42c93509a9324ec9f96b25e2ec378911968f8979171cc34c22d1723c2c6264b111734c7b12f28c2ec5787f1352645191d2fa1d42649d15a1bcab09a9322bcc50990fe2469f9252f645c34c8311e1ec3989f92e2d46288b07728c7d12f15645c9b8870ee13c3d8cb0c528c3f8910e6498ba89faca55455cb50b5154475351231163984a96512b4dc388fa13262aa20ee1843a93b0ae26e0e26295e1a425491045a466989195211634c7b0a31cc2c48705715d21cad0cea3e1fc5587712692848cb5932564be8ad1262d45587345cbd)
(br 88
(k 6 29 0x1a2978344a79550da2645a8752564fc39a5e26c3b97b0ce6586586892a4cc9589b27e2d44ea6a22c4189797625e548bd0b523c2a49309b12234c2b88f2a62944388b0d34d43449328c55d250d325c3d8ad)
(br 93
(k 5 19 0x8b93f1a620c448912021dc3f8851565449a818a378ab2952f0af23c1bcbd0ab2a44d8a3)
(br 86
(k 5 19 0x5290e2144988b2461fc33852a6e28ca584ad2f2f42649b2660ce9f84991e1ec5a8ab)
(k 8 31 0x1a61464389b013c8727a474d306f26ccb1374aca98404559363b91f2f60870aa1cc9d96b26626ca7ace54c9f84d8ee22d3513519c2648f24a0391325589d90e1b4458772f628c5095328e5449a92e04c97a5795205482b6b390e2acc99a626c9fa5e25caf0ce1a29a84ba4a132998c615e26c479261ec4e821c2b2978ac942578578e20b25195132c32d1d2622ba3187311722c2a2a0a4626c4e8a908b10e5e81f4a31424c4931331744184b0af07528c671413022a44e9174941842bc9795647834ca51ec0ea699326280cb1bcb29450ee5644595e344329560e49a8a312a2742bca90961744bca508712220c3a8c50ae55c4589b15654cbd09513728cbd84b26a19c4589b1964983891e2d6a588ba4a1ec7f03784d8990ab34c9a8c509912a55ccb4bc4193b0cb0ea3384c93f18a2f44d9bb0fa20c4e8671263192512f23c4b95e1ecb50629962d485))))))))
(br 91
(br 131
(k 6 25 0x4a49799710a52c2c24bca593732aa089d0e22145e86f0af34d452b25d4b283891e17692897a9e3144bca7aee28a67cbfaf62829e8928834fc4a517)
(br 155
(k 5 20 0x5ecae9452f24f44295917a2f6988d32c24056b0cb27a4755f14753c3199b15f45cbb93f)
(br 149
(k 2 3 0x51cab941)
(br 163
(k 6 16 0x9b2e255c698992d609634cae8bb32c66c2ecc714c8b85dabe27e4b86390606f45c7b16b10625c6995f15e5182595752c4bc63)
(k 8 28 0x2b21a6a28bb31e5dc9486715a58c579352a2504aa8a0aae56c2e60e21522293528258caaabe1bc7315628c57c4489e9672a22851d1515849490d0ab4d41785595710a45c712ec4745795a0ab2ecad8592ae45c86aba0d62ac67042a022a47d13a22e474b38a313a2642ec8534d2f02752c2bc9786715a92834d011762f4949352b623ea089d2a2554a586714666cbb8af5ec45c2b44ea4a23a4b90118c1a619104515a4495634caf9bb11e5d854996434aea5e25c8f9572f6156d982052f49428c318e22743ea7e2ee49459d5f20c2ce979351324a43e84bdab32caf9612965ec92a9e06b474808bb26a4fc94894ae625ca797b24a12e8f847a2e1575ac8313a282a585dab6638404a888566caf8ae8c65ac9492530a1f431caf8630f62f44b12f59c4bcafa9e19c10a4052f11ca589715620c9b)))))
(k 7 21 0xd313f2ae3143188b1a220c3b8bd17606f12941cd32022b4478772a257c59c55a6a0c25495706f2ec39a5e5782c48f1ec3157726e0ab05d90731434cbc9562b43194a1f4398b51624b8bd45c04c95e5e9351762052f13a0c515e0ea9aa5e2749b9072624049294a26a5695715226cc7))))))
(br 105
(br 141
(br 103
(br 94
(k 8 25 0xde18e24a838a3296272b2851a565456b10e25641c8696f16ac78a7a4e29a63c95a7e29a2b62eb0628263c4dd2b57c165290a6ad663c41c37aba49c9f92121a808aa8912d6978b5a7620e8e85484a9251452649d9330763142d95e07931c1794115205c1389508e0ec2792b28c244404a926c5048c90163c4ac1f4910472a4254630a926c2c8771c4634a2a0e146315210a31523d81f4a32fc1bc0de4889931c8f04394623a6388f1325084285491e2c4508a6aaa0964c86909511423d2120e1ec9b96aa381f4992ba23c3984c8b216a1f50117e4842642bcb52424342a54512a448548f62342723e8af0954042c8b50761eca308728e4a49091d0b5404a10a92e4b7)
(br 87
(br 91
(k 7 20 0x988b25a91d16b4e46b0870c60d8b906b2d65485a87648451c9d12b28c1bc5946392b0de53c5185f32e4c56b0760ccbd97324e338b58e60cf8cea39372bec182fa5e0d64643c97110a4cc9492526a4840cd1d0e63169590d29e2758f)
(k 8 28 0x31e04e90a4e43081e8613023584f1bc504264958de5183793609e0ee5a8a918e19c270b518c48418d2510a474948ad98a284aa93941d4717904ca72112308de2145490d18a2844d83187257c6752b0fe52c39a9e14507d13a929390c5a76bc921152505470ae9f883ae61326058307310a4b813223a8e434989292e64e451a4e4bc2d5370aa99d21a428b120e151594d0a3a24a2d441d392442ca41d1d1e42f2a39274a429ab5ae627e9784bd6b28c15c2d8a38ee1cc8697b4ec12a5a9610b21d48694d63c514710850e24c419c3993254831ca314b63c3989726e4fca7a422e8224469310fa26c439322b6638950da5cca587312131e20e3bad61464e851c772a441c5901d5070de3389e3464b97b07516a9b827abe49c9784e9372aa504989810ba544a292115223a9ca7e11a3182a4994ad35))
(k 8 28 0x19d472d626c0fa2d84890a26c2650131c21c869290f626c8094207d285352565489d03a94241c3f89913a26c18ea3885244245730a1474958bf2e4276258928f663cbd92f29e28c4dc570be49c3389c90e41c138630a34ac5f9621362fc3f92720e4e45188f18e378808710da1fc478970a24cc4091d0574404632143c8b9a3a12a9989706b28c475350970ee3389f84398e0d85187617b12ea291d1ec7d0b22ba368429725088e939544588a68a12ea514ae98f2e628c9d0c089ca6a1b47d1355a48e98f1323083e8e61529286f2425b8214b71120b41c92108a1465883b8aa0fa4085098e16e4e85b8fe1342d8752760d60f65482e94228c8f0851cc1cc9916512a274690a316e2f83997e2e4b5)))
(br 157
(k 6 28 0x63c2949c89ba9e1220fa9c89d2d62e52f2420bd23ca90af1022e4670be6385e96a2ec51c2d92115214c5d89511e274518572fe28ee59370e65acb795f35e55cbf0760bd31c7704f1ecbd8b11554fc21c97)
(br 91
(br 151
(k 8 26 0x9f821caf04cca7ace49c59cc72bc1793716921c0ec7b09615e51a720fa28454a7e142bc81bcaf2ec0de57b1eb98b38bb0bb4fcd19333665ad571352ae26a8c93f0c64e54704f06325257a3a25228aab8632ea4e4cda561734e44c4b88c255cc793728e5043445fa521b42d49c8b90fa434509752a42ed1907d474bd13f0b52143d8ae92917d5342a54126e5e85aa322e28e9355442ec8e8258761f4ae8bf0429322d4508b115e4fc999474e42ec4391d1b43448d15265863c5903795e5d8c70c61ec9d)
(br 187
(k 8 23 0xb504b8c62d451d2723c49d5f2624d44d4428fe4ac4049d0c74e429e4e4a894b2ba68c3996712c5193505a942214b39310b2104358a326a60c3b0ee63d3715f26ecf80fe9b8fa07d18c8097a1bc12cc712e20c1f4a31761012f4c79211cc23a908bb1b44e42d51d2e2464a398f2144ac9d01f51d2625a83e91d4e44dc3bb06b289b85096a2645d88f2ea07d2d4a79814e46912b2e463ca94fc22426e3e92b0ce4cd390de025a6e3f8893563987932a14221cc728e16a41c771622944689711e2ec5499607d4dc46865a0e1dc4a8d11622742d5272422f84cd3f15f49d57)
(br 181
(k 8 29 0xc78272720ac8f0ee26656c494ae8d116a26ab28345811ac8093313aa39312824dc2ce474a08d652d8f0a38d65188084e31e958970950a398e2d2319060cc4e89726ea789b9654e459c18d3718f4ac73167256af95e0c63d80994748506b2d4908734dcad94b106544b289711e61c9c94f1fc2f4958670f628c419b730e59c20cc72a2484549392e651c4b064d4f14f2aa5a547514a894126a2749893330e282c79392be1cc958de028c2f51cad95e1fc2f92b55c55cbf)
(br 163
(k 8 24 0x1af0764e4929551af66caf0a68c717213ddb30e49d3f06c06ccb08f1766046f33e036af9571675949587705798e4cc5d88729659c3795b2be4741dd071724ac27866031d272c25e58f2becd96720e31e278cb53c0de40472c834fc178a90ce1064ad4f2ae2583b89f8a320253c6597a5f8c184b4dc28a48581266266cf8cb23a15e2144c9652521323799f1a24cc9298e20247495965106c585c97a11ec3841abe03e9329f82f4a91024788905a8fa4e83b9422e43399f49c2724fd81256474338c725c196b496524a2f4a095536e66cd195f2562ce83a9e05932cb28b925612ca50af95e063846a792b5a42bd2138e0923b8cb21c53ccf95f4dc6301854f10a4949387916a62cb385e8dec79a30bd14a2748f0c655c7b)
(k 7 19 0x26228a15ea08a1404db86d24a24a9590d01bd9b2bd350a128caba4e5549985ecb99652ce63c95a0260cc994f26a9b84044ea6eb88284589352521cc6892530e53d4532652c5d99b47430a949252022025485489f96a508554b54d44d49d11d54507)))))
(br 175
(k 5 17 0x25e2fc870cb1dc8385f84b06618c9996b2f42fa9789d302594c787730e5ac6893326eb385f92e2d4bd93f)
(br 181
(k 4 10 0x2ce18e18e3897a5e44e98f1524dc50957)
(br 37
(k 6 31 0x29e55c1792aa2e42d83f0791f44290e1a43b9210ce1ac518b513a55cc70762c449d2b51c5084bc6588331c9089d0ee278132a78cb51ca587718c4d85f1764fc3f907)
(br 43
(k 6 22 0x12712f2644189b010aae90e9c94b2ae4045f883102106548439226383191e10e5883faee4845187b0bf4fc4b907)
(br 67
(br 88
(k 5 14 0x244838a3892a726593714a5789b1460fc4085f1372fc3d977)
(k 8 28 0xba5495e0c74941754f05d19b31caf3461dcb392b26e15e318951422421c45c8a31422455d1361524c806c8f14659c9c9511364dc1284e5e86586627440823ca90c72145c8830bd41c5d89b1462840f23e99609131d5729441c4cade13a0cc4a8772de17a318b90c712a4282bd3932c908a09462024789b176378a789595e4b81982a49c9322049089712210c10123c990ca25c1988114c244b92ae02c3b81e4a532c468670e26392b1765f8478851390bd31c8e88114626d7318332c06cbf176196958aeaae2c2c782ae4ca8e4d4184a52a423aa7b2a1062bcb4881063035922638830fa314a517228c4d8a117613c36a8218a1f45f84c9522145d96f24ec38638a311e4e81ac504a50992a4af142bca5e03e86b106504bd4bc519691725ec9587712f26c4bd8f14149c2f92115210114226c8397a32c8f12e5bc5daee0bd11e2fc5192f51c7b))
(k 7 23 0x428a898e25408e338c711e544419ab2646f0992745d87f0c798e4d49396f2e65fb36204528b38c71761fc3389d27e56c31c5797e4ac3302f57d09a4a4d087526a17caf1962246281f4658792562245c8de5bc398830fe528950118ce5889d102318a93064dc50957)))))))))
(br 144
(br 101
(br 95
(k 7 21 0x1dc4489505da3a1023684b0c65ac9a88ea462a4858570a92dcb108b4fc3f88f18e28c2aa49447848a625482448ea2e5888b90e2aa0c863a6a22e4a84589e1525d82a446af24c4a889511d5549493d2824d53727c1945b94111e2549492525c48caf)
(br 131
(k 7 26 0xaf0af1164d4368792964cc5a8772d65883d0e6142ae8559522ec5190b0af1fc4b84f27e31c53c5787714d25c1123e9520bc4683e8964941ccbb0a121c2c46f13327225c4a9831764fc928fe5b8164af1161b43c8b509e28c2587f0e631c858bb31425429e4d90e2ac9f8b5a1651cbd)
(k 8 37 0x24a15213c9f8710ca1a480929101234448a2a7224a5d97a25c0be3e9562049f31e07d1564f98f2b251cba88153c2c86b08b21c2287301e8670e24f81f4a926a2a88911a0a6408451161dc3587312e184c708912226c2f85508a1844092910e5184b88b93317a1849286b1564747d10e5b84f87e24a3f83f92a18b2664747d1161fc3686107f13e4b853c551cc27c3f90e1524889988b15227c95146152558bb28432e26cab93d07d31c458a127c31d3f07a4ac2c8bb12a25c12e3e95623451c870f228c1783f0e61fcc508d1222244a84f97621c3f88112e2ac6f04945483b9222b219c9b1254fc4fd3308b3149f091254c7a2e588408771371fc45d0b28e4ec5588b12226cb50a91554cc5b88718a25c3991e0ce0b51564c4ac92319cae9450c64d42dd1d10e0a12465b8a916a3e86394716218c8d4dc2d5010c74fc2a431c5512e4f93b12228e9286f18a2ecaf)))
(br 131
(br 94
(k 8 24 0x29e21c152b991d0ea2344395e24422c6f0ab45c20d0b07b48c1ec7f19e11e10e5b9422e65c83d96207e0c26793615e33c9994615620285a7e0a320c679010ea2442dcab1160fe5d812ccf26c26cc70612bc9f842d3f29e33c9191d23d8109b2022545d8710b910e2bd4509524411c65030aea4fcac86d2aa1e4751160711846f13d29a4fc2556349c33c518bb0fa22e438f60872ec5198a07d1165855524e5145746f0ca3144a85b976478a381a9224fc4fcb715518ab18ab15d1d493a4a14f2ed1d63c0ee918cf1561fc638af0a30832843c96e0b72846914f45cb50ab0872ec4197333e5aca38770b51232ac8f27e15c5190b10b31d57)
(k 8 36 0x7f0b733cba839ad625c4d82a9565143ab020c26292307f2ec2449991e19e6384514d11e5a87111a2c4080b024dc2c8671221cc58ad660cdb9a52ba18c3a84f12e4e4438d60ce2d94f18149cc582dc92875282b594f36e68d4b0b748c2448085a96e28c388a914549c9283b23a2469c95616e5cc33c9b5ec2ac4d88f2022dc8e89728e52c3191a12551c999765782788f27a1d44885a99e2ad0b17f22c33c2aca69332dc4e46705b8bb0ea314a0b022e9472462345893d0e28b84589c84e1744085daaa4f4a685f24a0fc2b8970765ec2851714642c6394755c52cad8c71610ba8589b14624431d5715e1bd3f))
(br 91
(br 94
(k 7 24 0x25233e33c612a4558af2025449e871041a4a5c9370c72841c43e8874e427a9293f15628c5d927246564388a126e634ae9510f24059523a0419425d45581a4ad88728e2a8af19e5491d176aa9512ba49c38a9a13e0e6478a30fa08a508af2822ac5055125615637837976474a6a8a25627c27e35857ace5341ac23aaa5490109f23c5091213e1f41cc8f2724043089c91213e928a30792bc5596a22e2aa9c92728a4f4ba8bb0bb2bc95)
(k 8 29 0x2d64fc7d14d31c5352726e2e41cd2909f9171f4ab035810c9f24e1fc832664743d8419762ad171175d40f62ed1715615c99a7217652c55973216278a291e2565c82ae8ba7e23c4513f4d416a49d4b31c4ccaba6e2aa4d4cf2843781f49f17e4fd250a919e474ae8b928a4d4588790da1bc3e92513a2fc8714f15d2f261ca79c7372674a095b51cc1895a4a0ce55867a6e25256ca3a4604cd4724a2743692336e5c4959631acbd98731e574ac95b29ec086795626e8e8a7b56b58a68ab31e23499a0235e4dcd99c336e63c929bb33625cae83b35660cc39272c667c9f8732f656ca7ae61330ae1dcb3959282254a7ad64ac938a3b1e56cbd93f55c4f89192b2ecaf))
(k 7 27 0x16c4586b31c5f81f46295509113e92854936254bd16a5182666797ab389708728431d4f12519c5c81224fa8e85818d251ec0a349423c9c90e5e9ab1475cc51d5711a1a49a89749c26c6796712a2344e8bb1722844949f1dc09d89f31c2387728c2b89d90e25c5492706618d470cf4fcab94f3062ec5f95e09f95ea397715226c2f88713e2e43e88b2161dc4b9572c42fea3a6e0a333cb59372e62f4ab95620491917))))
(br 153
(br 156
(br 87
(k 8 28 0x4f52f27c331562b6b398b0ee4c44b94b26e06593e28c47a8e01964cace9b81b13e2f42f91d26a56c67afe5b85b95609b19e1ac3195b2aa2ad734bc4bc5593755d6b06b0ab5acdd94d2b669c4f8bb2fa1dcb298131652c4b93772c06732cce95711ea38a3156d786adb353c27c3785198e17c29863906146ab8a512f2ac33d2517618e6588f12f18c4b8774ec53cc594b1760be5593768c4bc53c4da8e75c9e8b5b8e61ccb98b12f56c33c7711e52c2d8ab26225c5db3625e1bc658c5b6655cad84f18e83856cab19e4dcdd9812ca62cd98c749c14a18d6b5ec2dd2b)
(br 82
(k 8 23 0x13e6584fab666ca39bb1369793707f5942f56b122274614aa8c521a494dc965252504d393135e5fca388b55cb782ecab81ad7f5ac989372dccb897ae66ac2d92b11626cd796f01ec2584a09e2f93e18427d2f07117f125970ab93e0985b20e2445a99606f2ae22c4dafe4ca2e2e64bc458458de56c4d827cbd16e4f4839370be45c4d88b32ca785ac9f55c2dc9d31c13cd58215a513a244d98951528b92b1464dca79071165584bc8b9312dc4594717626c9b96512e9386585496e2d42d89d26247828c3144e93e53c3193131c5d9ab15616d3b)
(br 62
(br 103
(k 7 25 0x12c8e8612dc3c8892a22742c89f0a14acc29251221d416e16e3d94227c9288f2a25a863a761561d89b0c705d23a5f44487b0c24294116a628478c516c2ac518de0339423d89f13b2645196209f12c4d99d0ae6cc3b86391e08c1750d1075ec51c5b2821bc938ac85b56c28d2b11729e564379251469d8428a928e4acb72f4162274bd8c71324ac4f94220e2d8c514754535)
(k 8 27 0x5fccb27c0c519c5e8632fa4ac27afe22c32cab0ee25828cc70ce504c396913a5cc6f00e49893e8b88b12a2749b8be13245c5d12f53c5fd2505e93e4c47f26a41c22e5492e49c5a822cc726225c8f04c8b22d4a68a91064744bca111e22eab92b0ee1ab4bc9f0bd0e22c6508a916a1452154d0cb54451d575fc2e622ece9775fca89574dc54450ab208527c268da8fe554a892526a41c938bba9ec0832cab96b5fc45cbd16a564bba0215d1fc3d86f13e4bc27d710b22644793a0cea2ea294d19d6149a9412ae554929072b649d652625b82592f09f56431c5ea8e17a3d86595608931cb489b0aa3785185d1321d48f0c217a3c88b8ee1142d86393a2d45454f24a4d42a45192e9d85a8951321dc45c6f13a16c32c910d616a4d865956184458a318a4d49392520e4c4b1))
(k 8 30 0x678a926a56445819ca91565ecac8b145c2c47924e25c6886dcb787927c5188b2621fca793532c2c49d019c2b9325498e13e5d85d8de06731c4796a10729e4dc318610de1fc979270d64acbd0a611e4948396a2ce284ab116344ab8cb05899612c5542c90d12a1acbd0ba1964588313d3442f4a113a13e3f8b545c1a26592e08b0e21fc258831361dc3092720e1649b9452621ac5497a28427c17ca912e26c3090a13e3184f93220e1064286f33c4c4651a224a32c3b9070d618cb513a6381bca387f25e8b976488b7))))
(br 90
(br 131
(k 6 20 0xd99b20223c18e3e8418a894528255c5894b04e8095e2e44bc9113622d6b10118e258ab8f607d1ec558b9232678c58bfad652c67a8e20246467a2e17a4a41fd952d219c3b94d17226cbb)
(k 8 25 0xb712b2bc52811e92a4e5585b17622c4d833c5b98e4f85eaee59c27d1707f04b33cad88f13e4fc5d942067ad62545594f534ad88b176544ba87f14a2e44d96724e3d816e6787b136295252d616e26d472ee2848b93214b22e1065d95b2dc638a3ad616e4c8b595e244a78b955c05f49cb711e5cc2fe5b94111ec787b2b65dcbd88b27e1dcb59672ae2e44d94629a33c528b10b62ec5587b1469d82f49f1521845784b17216c9d8b399e13e558b3ade4fc4885ba2e47427d4709f26c51d2708322e55cbb1171361329d95b09b23c4ed1926a2aea892731d2f0c722e52c5492b17653c338b10961122044a84b2ee57c3d8a908f1f43f94f25e4aca58179765b996052c3088563c98ad6584585011192a4b705b996bb8578c614d2dca7a8e1968b92704b33d37))
(br 84
(br 180
(k 7 22 0x1252d62d6678928a28af19e9d8b91622dc358284b71ed2f0b12ac51c31a4e15616e67a5611e033336579470f65dcb72ec535371162ae5349da2e25e33c5b067a4a20c5089b12215655cb917631c5193b1dc2d619c2dc8d122578cf2ae8382acaf0b5aae8b94712231c5193b40425c18e9d92927c2ed0727e22c2ea4f859d4540457d650b727eaa8b11454f48ca2e2324bc9909b22e1f48393d09e2453706723ccb)
(br 174
(k 8 24 0x18e2f97a51ca585b09b33c86892aca16e478678ce25c20ca111619e4bd3b09132c2dc4f02796e5d823c630ae2ec2a85b1364ec0d49118a294af02f96e25e278972ac57ca389930a5d457841caf09631c458a32deb586510226c9da0207d2fe594a695728252cc715e2ec5086399625c3d9370ee1312022945884f27a2024095526e51c9484ca326583945c2f451ccb15e0e4370810f62ac8f0af14d2ca0e25288f32c5082b90a27a9294b07d1966385e9321769f96e0c7494488cb12e23c338ab0ee5183148122c9f08395e49458829a579552522e452857aea1a8991731dc2ad252dc23ccf12f28c9d96503393e4bc3d833a0e2ec9288b32d35)
(k 8 24 0xa58bd13117a9b827d5f28246451c9f86b0ee63852a6e53c2dcaf32c18e2528b99620c4a86b18a2949912929ad588f06733c04f99e4c5a532e4643da8e61c33cb72be53c4b8ab3569285d9252ca43480a4e22e15eb58b59562d66594f19e8385c4b71470195715e46299d25259cb08a512926450ae6d288697653c2c5b30b1684584b1a82252af9271734f428427c5d9629aa5e25e06732cc720e19610632c4b15f2ac9a8ada5e2569f82598e13e4ac630bb25ecd82f52f29a2ac959010beb583588327a2e4bba0e5b84f8990ee26c2f47d10a16c7b10725e67897a7622d51)))
(br 78
(k 7 32 0x1071565793b1252e44087b18a4dc5088f14a24a638a3a4e27c20c156b19735742bc9f0c75c44ed0d4bc27d570ab2ec51d170cf25ea883882647d15e4f8611022c4508b90d61dcb709aabe45c9f85092513e244cf4ac55c8b96b11a2ac3485f2c2264ba86f11e5444f80aea6a5a4ba8792828394713e4c4b75ac959af29e4fcad84f12e57cb79271621d4a58d10b65789b2762ed01)
(br 92
(k 7 24 0x1190cf097922684b08d12822c4c08a32765793506b2dc98842af61ec528578b72f633c2dd3129e2f61ec590912ac2151d2f54508525e8b85b97f2de4fca792b2be4a4a095527a4749a93b24ab281f48e96e5645293d2764d49794225e30957)
(k 8 28 0x19d574854bc5d92718f13f494a599f2de61caf8792ce4ec4fc6382ba29517276244b78448688864f4bd2149f0b74944794b0fe6585b94624a2acc502149f32c3595e53c2dc95a4e0449225e91d0c75bcb4842a7a4a45c49b05b9171364ec8534427cab18a16e5342d8cb1562e234431a8e579a126a544939414bc45c939622624bcb096711a2f42b94f0ce61c14a9796e16e9285b8fe10a478b12ed4505cc2dd3131e6044490129e4f41fd1921427d6f09f31417d4b0b728c588428bd14a2acaf24ea2a6e01f0bb32c4786d0bb1e43b8a31362bc0de489562c4939250993154525c09591d2dc479590a62446285197a4298112e0c72452503b93258a8a6789792755c4643448c94b27a5442dc6889b30232c4a86f18e2ac5947d14717626c4689915657867171244852aa5045884299e17662894a0215e24452941285452ae4d507))))))
(br 94
(br 156
(k 7 24 0x2ae24605aa8a53d730b5504a894d24616eaba5e26455d5b59c928d1a8e12f56d3f1160af48c97883136494e596329a13622cd19632fe4fdbb0ae5042586b2fa136518b731c574b28a32ce58cab92929a504534b79562469f9252e6c589f8c70c762d170770f622c8b97e04f5f418e31ab66ac3798728245c5b98b33c14255d170c6244458a32822ec558af4ac28d37)
(k 8 21 0x1252f25446890a4f4a796525248c2dc6889b1622841b9411165d89897e12283a8a232b18122638af51c5288b0a88c751cbf1560d642cb71454a414a5b9296344943097608e244a30bb24a8385d92948c1312fca796e16e57a565484bc8b95f5146792929a22c6388f43421483a021d420c4c8b11422ac17c978bf2944d8af0bb23c4bc2bc8f2ae48c558bb24411ea38ab2522ec75083136284458bb41c2dc2652326e5f4ad94f2962141cc57aae808a289b2022acba85595e294a314d10b494488bf11628451a561452ecb192b1a14950d08c96e14a5d8859224ac86901544b5))
(br 87
(k 8 26 0x9e8ab0ab19e27e33c66d4129e6049e9312649ba72156518ac86f63c1bcc78c79566042ad6558c69c2ac6f27e5ccb198f62c5744fd2f23c20e2ad392c633c5186b21c4e455aae2320de9c9355342cec786320c41c1d8772ec4e497a4a0a12022344198e5341d8cf39668cc78850d626d4710752c16a9295114a55d2b0574ab14692885176514678a2a8e55c479012a248d5f06b1522ec10654854976368958de24a4d4610548d60da4a4bb1e43449591921a4d4339412c614a308b11321a23c8921412ec378990fa4e84ac49404282a28c5ad21566892b4e412b2559b08318c3c9252620c2529570664e4c18224ab48c224224672644ac13a9c956808959422563989c91e0d64fd2f2d41574ac56d392aca306331cb7)
(br 80
(k 7 22 0x1561060d69c82b93f4ac3d80fd4d53c1f58f09921c20d5f1722942ad7314d2ecb713f27226c528bb25c2ec6286913622c8f0b61b40c65a8a916e6383990b28e2ac918a090eab8911390b51066789a809e85a8a57cb71562c50129a1729e85292255c2dcbb14110b4d49ca7e838548ab8b736e68c639174e44d8910cf2d4c790b08f2ed2f)
(k 8 30 0x1172162ac17cbb20e16e2748b8d10a68b910e274b725223ca316929440895aae1d420cc712241c2e64acb740462845d6529e9c85c9162024d89c8cf0672a433c911362565c89c98a5582a4b724a172558d122e26cbb2140fa07d1a222c3d8b21d45594a2244d90a2446783598e31441c9f8cf26a5c8a925c0c720e34445aca2943b90a53c918bb05590a15c3488318a2ec8f22e2d89597e17e17e959672a2184458d114a16c488a318e3148391a17e4ac5591721659cb111729641c858ab25631c244b50b513914d4fc3382f15753c5a96e2ae4acb90b72a44e4c50b50d12c23155d152515252149906396e42c4889928e23d2f)))))))
(br 99
(br 141
(br 109
(br 72
(k 8 25 0x1022324c952232169551831329884295a2842048c8a20c6678a68de27423251c14d392d44785711616a5f8bb1072e4204ad139275510af28e2848c84c90a33d2705510a4389b94711e25c2bc8717e528126a68a6a8e54847a321a42a4872fa5c44dccf0de90847cb52664c4478535192642a46915a2ec464811192944e5550de9d82a432c4794a1ac1a8851722855d19e4041c8371191bc458550d21743e9211c4132938a54342ec5ca3a26e41c750a914a2b4938710ad2144c86513a1d48d)
(br 92
(k 7 20 0x5488f85e11f554388510ca27455d2f1fc58c6f09e4188fa6e28e5f8458a3a4e4d4b88ea0872a4bb0bb29420c5b8930ea4d46793727619d0709a9252ae49c45a8e2fcaf09d26a1a4428712ce5544088d13220c264b512516a5495a2765951d)
(br 64
(k 6 23 0x16c12c8311f134a9202152468791161dc499270a92845681e8ad2742a4a50a91964dcb190124e1bc468b711625c3b93b17c3f87507714a5d85b96a24a24a9090a16a3491d)
(br 82
(k 7 30 0x13923e4fca793b32621c2d87524a22c9a91911a49cae8239761474fc970cb24c614c50ca16e478508891323884dcb712e4649a9250e249cae8751f41843e901274132389011965f85d9392029883884ca024c49485511a464929352aa57459527176a084c88b2b407a3f87d26e25c49880a3254410ea08421962586588724e9891f16a494ae9352761c4a9)
(br 93
(k 3 4 0x4d4943b885)
(br 86
(k 6 17 0x26a26a3492523a4c465d710796743283490a10a809870cf1169083796a0aa2145b8438d21c45494211e9784c8ea06f21c8d)
(k 8 30 0x1f421d010fe194358891260870fe2244289327e549352bc2a4b70990894053704288f25e579af21a24c3282d8fe2dd4f09b8fa99847823c9d404ba86521a4d4610af18751d2502ae808fa1843886926a194239330d632c3f93924a5489649c21c8d04ca0232c46893242194bf09b90e494989632ae2dc5f93f25e4cc3f88d31407d10e5b93a1fc2d88d1262fcaa8b20852dc6f1011264b84ec0c28f931082594bb96714755c9390e0d2264931311c41f4550692dc329632025484392e2248386f0ee214831162ca4cc4c85542290d2724189081ac31a9a1741f4835144a498aca5d4674ba89d1a5010a290a4c96e22c53c41a4e0729a84198a24ca103785090612c4e9312dc2893b19e2a4264ab883116214548ce24cb50851322d47505a8af28a5086517e5444689307d3151d)))))))
(br 103
(br 49
(k 8 23 0x17228224c438d10670b20ee1bc439420b25ea722344b8b90b726d730af14d24c4394b0de6844089d12e284a09222e641c75042a6ea389ca6a2e6272928a926626c6889716a568568404bd0c2548a594210e3789d12e4783e8910b8a965ecb996e0ba478928338fa4385c92e1a221cad08511e3a84ba6a8f8535510964a46288112e0ce5083396e5b4838489390a6235410ca0a608e5b95220e9a8338ea0752841bd5513625c8f95a13321492907282434629291421642147516e14cbd04887d2a44b87515a4785b868868a9e4290715a1943aa02c084cd8125e24c23cb529653c4b96d0bd3149a9831a28e83e8a395e332428504ad29e1948713960c2851d1452f428425d312821c43792612e3a83e87515a4d8214a11361d42a45797a0fac189715a8084284b92609d51c3a91d1bc8c922122274a298323a4950706f0ea1744d8690fa102404988912ea474a28a121cc185323d65)
(br 53
(k 7 26 0x498912022044d8972ca47c244a30912142982dc438fa19c2e881242314a107d2343145923a1d42446f04487510a1744388f2024891d16e484bd0b723a244a09722e21bc2995a08d244d104685e90a204baaba0fa6293513b514214b90b24746889a95a28a90aa21523144685917a4743a8ad1223c81123399d0d21bc3c82f0b22449326a4642e87f24e2a43a8531021dc0fa12cb70d25088f1011224b8489272b4284314932e4b5)
(br 81
(k 8 25 0xbd0ce2649295228abe8339424cc2056b12e1d4336938de0a94044b9332f65ac3a91d24e4d8d11411525689d16d4841f44c9412b65144bca292227468aa217a8c85491d31427656a6a2822a43a91d0b219447862a4a274448d124c2d6548d12fa5dcbd93308e4646290711a4d4379270ad1229d8be10a09e4bc4e94512c408d111219c4b89b0ae17c21ca92420ce8f96e2da20e1bc9d92f202cd8931321d4234ad0792f40fa1bc688aa4943a9392442721dad60da16c9b13749caf)
(k 8 21 0x8080a8869292624c90a4945797d1022dc5c85b8b94749a83c98a274264d79312b41849c89d0fa3a83e9a216e4b812c7d1522f4478ad132508298a90e24dc4d84889295e4287907f3442246f10e1dc2147d08096a4d423e42aa21845449b0f215e2453909121c3685c8e2091404aa8770a647ca926410a5c81596a4b82d5512da4d48c85798a21c3b89b24a25d210a90c52d4a10a90ce1549087d23a1d4429250de2d48f0750e22722446709129e5c84896a1225093a04044b0fe1dc870cc265370d211c4dc808fa0ac5c89093624a4e51d0851726882e8af2d413c972dc93))))
(br 91
(br 187
(k 8 23 0x8388e85355d1472147d0bb504568139364653f1392625c4808712f22042d5692d6344c08d214a4e4a893728e5c4b488d53c28c4d8da27e16a5ea4210124c9d09090652c9395129eab84fc808bd1f44182f15a106478971265488e88091d24a4e465a9e0dc1f87724e438b98309525c85e94f26a50429a5e96a16a478671062b49088d1462e44e8de10a2821763c9312d43888d15a204688428b52a432d350b531420d7501dc892d4408a911a2b45d88510e26c5194a26e3f8b983e8b520d5715715a4e8ae9722aea8a5e27e51c93965052a82ae83ea9a146594a088d10149d3114d4a413680aea2724385aa9e13ac084e5290b5504a698113610e2944c88323d6909fada1bc5b469262908c78bd0ba594908a330221c2f47910a8e8555832525353514f13a5c81064bc632522f4568bb0a23f8872a4a1)
(br 151
(k 8 26 0xa2955214b896d14f1910a953c852da948a28ca28a528c52ea2ba988554b4a52a893715d4642a53314532c9a865a3a2b4214bb01bc4c90a10aae9350358fa404c18bd1e424d631315349bae62baa8851d4f202544cb1514cd3913909aaaa1329c8fa2e4528a78b24342a4ad1764cd1f02285520c575371454e4ba8651732945b58708324e2948c9372f4658419762b54103783797313cab91f26e429412325b48e9353445cc5a44d9271122b44c88f20c4081f57310a4c48e89330e2f4a10fe15e6583e88f08f63c658de0bd2523794a54424e24c8c8ad694c3aae1061069ca3e0b20bd214af4dc5548094f11d5442f48eb262b4a09372324d5ab05790628e318c391f25258d390bd1bc4e4511274c4654ad1022955d101106548bb2d40d628442a6e2944d8378790631ac0d8331464fcaf0a355c4e49f92628e4658706f2ec9d)
(br 156
(k 7 21 0x17147c0655a460d412d68f9450cb1bc605872b62d2278a783ead24782d28f906cf89b2961715b4c598323e534b3a7e2d28ea8e1835a47f16517a6bca78adb3a41c252b693524a2f51f13731447c9a88320e67c9f92528c76c1314dd1f5ad8314f196264b28de03ba9a28c9293547c99bae33656d272bc5a41f53f1462ec259832d64a4838b88691768f8a924e53c4394a0c24dc379331415c48095130626ca29872b64a573)
(br 93
(k 4 10 0x12c2c6a092530e4cc5ab36344c193f)
(br 163
(k 8 26 0x14d11f17a5549a96d0991a42a47708f5146283e94224c6890623e198908991bc53d5116a0871721ac5188d2665485911f1352e46295730e4644694526623d210f22d46586f25c19c9d12110a24a549331a25445a95a26c1dc2a4378770be418cb06f28c4d820c7d1363444c83f24c1984992e2b53f0b528a5284fc5083f11e4293509e242a596d13f25d1d0c50da264a79191964753707d0871840fa428a094223c4389285e9652a2a785e88a10e9a8852a455c5e8f22422f43720c528ad07d27453c2848315a37853c834cc0ce4e8852644a4d10c1a821524c8d11264cca78bd4dc15463d411575548c96d21a49c658bd11959426ea28a92950103094f514499251a22645096d474284ae89b8892ca14468872504808d995b4a412641aae1065ad832d4af)
(k 7 20 0x418a12a4c096523e25c3385a95528aa593313a0d15049989914a1bcad05058f2aa808a518a594505314dc101296a087953c8f0b693341ca89812ca60c3293121a2664dd1f59c0b295e428974dca59292a28e98708356c26625cd989321a604a593747cb697b1372aaa08a0a522625c5510aea82a285791e2955713714147d35))))))
(br 151
(br 93
(k 6 19 0x1965293b2ae47d5130e5cc21ca795717aa28939423149a85193a2e4548b51a226c66c4387918a4642b98315226c83)
(br 70
(k 5 14 0x452a45288513624c8c8c514526217e37852b2669493aa24d44d49d0c54743a8ad)
(br 78
(k 6 16 0xa524d5d28a4d45746327626a20cad8851351bd390a5314265931361325484ca4e1324089d8a5146204809571350de478a10a8932314408a10ea5144891924c3589b21c21cad)
(br 154
(k 5 19 0x750a92d24e4518792f208ca88650fa2e42a44190e282658a08de6ac5685fa4e4c91d)
(br 98
(k 5 14 0x47c498cb0ca5ac518a391d0a924cbd1721325085c96a1323a83a9020b252933)
(k 8 24 0x7d17e5ac066264a909308f2bc9d95d16c32cbf294294a11a22e4418ad26627613b544868a1172514911bc0fa5488524e10a15249d39122ae933133434688f210e10e428bf17228456843a4ea681522956d0fa26ea88a124c938b915a4d82a4aeae655c9d86929a20c5c8419222bc5f81bc9c91f0aa498fe2b4265272d4284555390de244388ea10124c2a48724e408528a696a1472646f2024ec43a32093544a387534a2b4869010a794534a6245187524c4282457f0b6b3a49aba4ec2fe5aae616ac3a7210a2a22a28096a1945c84a4932944a44c9b317e5cc9b85d14aa289ca1a16a448a38fa2b4a919b2c2262a090149c5045a87f11e20c509872b61d4be973127282949ab31e40459d551454349d8de0a92d42ba4c8870d21b49d88917228c3c8de8c817e28ad2aa24985a8650aa2945c8a328e548ad0ea2ea80854a1a14a2a2b19473261d456a82152c7854a6eb588c87f4ccbd05f56d26d1d))))))
(br 70
(k 7 24 0x4292524c8e8bb15a08724437885294409352663444c82bc41a8a26c21cb93022845691908723c62848a7e122c68548a2a4a2844949126e1128c8c52f40a224d451361d4418a10ce2b48b15123231430a424cc6883083a9263e8378ad0a92649a8c51461269097e132314a8890a8212293935266345750529222b46294126a10d21ca9242b4a8e0a32649d)
(br 73
(k 8 27 0x4f23e26426c6710e1bc5f85c49923ea8810e389225289f8ea15241d8f0694d45553704da965444389130225c378a31072bc5fa3a4640e22d8bd02953920221c909771c45087729e9b98109e0b547c5085b2021a41789905b0ce4784c95e54852c990e21985289d10a17a388b515416d264b295131e2945489bad6a58cb29e4d82f5890b21f4a28990b51324948f23ac38548214479525e8551361dc8307125c6bc9b8a10528e25194f11e14a5a84f145214c389730263c6f09a84894a4943e9211c4bf06705497aa889a9325c84889930e25c63d372760de9296509132c4fc8307d2fc2d44c91e4d4164674654709893223e2a45a93726256d510594e4544af0988672a42a8b55042d4a105c9069083894a16a2f4368ea6287f)
(k 8 25 0x31e27224423ca910a1d45691d0de26ca294a4640fa1047115215c458548ad15e554244548ad2aa318a11122e499151534244391751548e8750d3a4e2b4ad9712ae1e52514f13256cc388f23a24e9290a14a0ce5486d314314146308b915a1dc348af1224c8812021bc5093a48470c624b690d11f4948e95152c1f5370c561c1e4651421394dd4f0af16c1f41f48323c2a43147d23a2b52108518f1c46f0910a528254a02091504be88f15e4ec2d9372aa6cc244a509122cbf2f44840b64795211e528b6b060fc4589d26c2f42756531a314c085e8891465c4b39372765492902ea8a429a7125644535691275445749299618a2fd214654705328a56c3488f8da1bc928a10992bc65851c9911232c928f21fc90a6a020c8f28228c50952132568bb17212923cc791d0c25044897a0fc31437a4211923cb8aa2a3890a6e1fd77)))))))
(br 144
(br 91
(br 101
(k 8 21 0x2e25145487f15e4a424c5d8f2136438548a615e26d3907a1643785d91d25c5e85e88f15e5144389312e808998a297a28aae83ead25049288d27a3144089b27c2244f8971365689498728a4fc1c93d18a2663c8a292926a4e42291d04fa6e61d9518741c18cc51534fc214510855354f0875d42a46297a50414151c5e929514988a7a7a0e6c4855129474515012660deaa90b184a109f8fa26c548bb09b19c4a58f15a2bc19c9981ea8e2ec2591d15a0c68086d9021474a4a68fa5085089b20e574408511261fc4792532a4fc790399420d24d97a0bb1cc284af47cb503ea7e2eab99b72d66844fd570673148f8ad07d27c4fd1d2a60e65d84793f4cd17)
(br 171
(k 8 33 0x24a9c95527a504a88c528a2744f86931eb583ea6e24a5d4a088f0fe4646297f386998d62d6299870a125cbb92727e21ca783149d15a2f43995513126628aa08464af3565552531e5dc6b08361ca78bb24ea582ec4e93d0d22b54b26e2e49f8af306dd9230c3a961cc5793329e4fcb592356c2bc9992529a25c4187707d145404ba8bb061314a136c2e4a392729a0faa28554db56c1f51f1762b49ea520d22c64dca89755acc791928a49cbb93f17661c49d232a606b58d470c38f2a586dab62d60fa6d8ad11e1046293f17a2886d82b44f8c52a2514a7ad654d4d11e56c808bd1265796a1991ac27ab5a3e4ccb19d73861fcc39232fe53cdd88727e56d17045c62a3e4b839a9649c9f88f2ea12e8088f9170ee5749e9750ce23c3988e27e6d9870b548d0b)
(br 131
(k 7 26 0x2bc63d372a60ac2599f2a2274a792727e61cad92312e52c2aa3588593e0e61ad010a12746284f902c0842c928e6568a590b0ec214569722b69c835a3a09f0e620ca101f9122848511a10638850b3a13e3c83e98a5444b89d1812b40508aa418c22d6284b518a2e49285ca462745695e2049b0972964fcbb099a824d4d799f30e5149393729e4fcad85444e94d27e4f8a895a58d4b1530d69c923176b984d87d16a29e4f93f2e211e53ca6ae633cdb)
(br 146
(k 8 21 0xc52968f9c52ba234579810a389d2161cc4b91227d410af19747c27c9b14b12c6d90b2e447c328f21062bc2bc9f10a45ca913f216aa8a38a3a962786da4e06620c7706b0af36c4d8b88fa45d3909d2722bc5489f0931e4b505a94b2bc9e83293a56cad0830af07918152c4f5635ac6b19e61ca7844936296bb91714b49c2bc4fab610613e4f54b2720d6549ab4fc52d0b0b9262554ad0de5e83c83ca3e0c44f93f1751cc989332b636c1e5770ce274bb)
(br 166
(k 8 22 0x57a66a39530b54fcc186f05a46f604db09b2ec36d0b13f5dc26d672d609e8b8b18b5a966ac478a595e24e2195133a1bc5d8a5a7e42cbd0568db15ea088528e18a2bcaa96b5a54f04b1512d6a59260c52d4429022ea0bd51cadac62824cd3f18315e56cb595d0ee6d90b13352d7308302f9362ec479191465e95113f2bc1368bab642ca58a58ee3364985eace238568bb27e16a6043f93336c5c8b9a96302b5893a165449705b58532a544ba8b927a554629355ac2aaa5aa64fc939830b551c3150b29e0b91ad170c52ec14cb887f36d1f)
(k 8 25 0xbd0b552ca086713a1292d4605332aa4d458d832ba26ea78b9876046dc8872462666795e17a224568e20612f5171414fc5152715526a6cc1d99b10e3149ea3e306ce83c88ba3e5d88f89d36c4f49489d1b614151d8124e24e554ae947326c18a397616a5e860cb54fc504cf1812c661c9f92927a27426d7345c2d49493d18a4d51f0479361bca592719e47c8728415e5a87917a30ea79551414fc4e93d0a14d4ae86d88349c28d6b266ad82d44287958c1f4b588a10e5d4919372f49395b14b4fc1cc8f9b61b619c9991761c4e8514452bca9))))))
(br 109
(k 8 31 0x1720a90c4b0e56a3e0a622c7309d1e4235410560fd2512e2849986114f1bc28447d252d419c5f0b51354953b08fa4a21c21692aae22c8f02fd4d2b41cc852c64e43789728eb58479572763e85c8ee17223c930871a427d3705a95a4d82048524427c5fc870722444687f0e210e2343aada23c312929524dc15b21cad49c53492aae46455c932bc4e4ae857957494b585c92553c9bac20ce0e610a509391122742d4a927c2147f0a11bc4b85491e10b27c378972b4274770be16a16a4986315a4882149f13a1dc214b918a19c7d0ad26c2d4cf41c5b40bf8ba2349f1f4408632725486f10b26a114a08a92b4152a6a4a0e62449313923a14d24c4b9792445696a09b47458c9f3141161943486b282568910612848714515a244408bf18a5fc8e88e96a12ea38874eccb)
(br 103
(k 8 22 0xc2a08731222a415e9a8870e61a48f93b11a5445493313b45c518bd2b4282519362ea2d43795528a3143090a3024ec45d7d26e63c8c94b0c2515610a6ab62d4530bd13547d0b05b2822963591909f16a3153b08f232488a593b42c26d270a590a184c4847a320869390b2f41aca5851ca926620c9a8c54ecb18b9205250b52d627c2b65796b5b4508beb124cc4952715b1bc8c95126a24ec58bea1652c28c5a89b11e0ea1cc5ca2e18a24c6708527c24c530732b42bc6f050a8285b0220507)
(br 79
(br 131
(k 7 22 0x1255049f91742c42c518859424b8333361364182f56b4dc336c497353c52d3516d5dc33e3e93526e4e49ea460bd1429f9371bc1e45d95126a5044fca93362feb588ba4a28c378ad30658ccb06ad5523227422d7148c5c8a933620cbb94f1465ccb193529a4945db1e18152c6595e16b31533)
(k 8 29 0x5c82795e24d474d44d854a2e1fc2d48511a152628428b55445d919054aea2150b06294610a5e91f13d0c528ca922e1525d85e9752b645c358731162ec8f0fe1523144291a18a1225e8a926c152ba8a5ac622d6b0a917a5c89e95a14624c569412769a8a5852ca313a1124286291ea384ba2e11c378b7a7685a4a18a5b5370ae98a52c5f87907a5142fd4f10e464a08a10d226c2e64fd7513f4cd170912a2464af0bf15252c3ea4a28e458208bf23a5d41049110e5f44586f08d0964f4bd15e3188c91714226cb58c524c494ba83e98a26c3491715e5b59b06f0c51f44593763c53443a6a11722cb5845ac6c189a95a06f70c1f4bf2ae0fa6299b29621c4fc3795e4dc1f4a2aa227e5d8ad4ec0fa4b8530b79525f8ad0de26d0b32c1351042b86f04124422caf23a1172a4859192f42a4c517628ea593932d23))
(k 8 28 0x23e1462e8a917620cac94f0fe17e3151708715261c4491e116318518de1468ca4a4dc23c8b84388f2a53908f26c21d3b0852aa2a82e45490b0a62ed174fc0ea569422ba53ca089291e4dcaf0628b58a65dc5189b4942a48f26e11e8b96d14211e8591d20249824d192165a82bc3087911645cb594f24cb68a109b15e548ad24e08f5045f53f42c24c428ad1bc5d84749326e15ca341c0b608324ca912212c3c9930ad12626c5091615eb5862a960fecb91914142c5da0e9195113f054a7e8594b0fe58c519392820aa2186515a18c2b88b8f209321654a4a20213c2f8bf0fe0fc9c8792d43785691610e5d8a083f94507e5a9010de21c2b84295a4dd5126609326c5355147416a2ec91b1615c8093734241d19087314cb)))))
(br 156
(br 109
(k 7 18 0x9f87f19e2a44c856ade50850453d472ba4c4990ea2145a88b47c1325a8ee145214d186909d5045a83f34e54c3b8de26227a568b28de26eae8c0b4e22ca995713651caf04c94f66c459570b71dca391f4cc66c5796149423e2b54f2ba494b095b2624dcbf97e157262ae9a706f5bd230af0fe2dd2f)
(br 143
(k 4 8 0x8b0c65b4ae8bd29ac58cf)
(br 93
(k 6 16 0x1e4a107125e19b4bcb703ca9e6055315b59458d412f429ed9aae2faa685a94160c2a6b29812ae336b194145c23c8b12f48c45c9d14d09b2dc4594f24a16e4bcc5a2e9f8bf)
(br 171
(k 5 20 0x20c9917e4bca69592fa54c358b721cc59a32822d49293329e17e8b937)
(k 8 32 0x20e2464c8cf0a12a214257a9e59423d6909d34421c478a916a1fca6967169594ad0b9a6a51ca31472b2c084c89897a928ae8b52664942dc9928e5fcbb87707e28c4789d0ea504e59c30a316c23c56cb748c58d370831fc16c9189997a9785e83c942438b995317b48dbb12326e274a517325c25cb9a2e0979424dcb72a256c3f86904f604329250af2f45488f0b72b42bc910af1d450432a6a17a28234450a5e4d4df9812ca12c3f99f15d5bd231011525943f8ad2944bc53cb711e8b8082508831e458cbd21c0d24bcad96e20c4881c8ea2949d0b710a544c566c9b15320e4949994129e5349b9630af14c2b95b13a12ca3856d7f21c56c9b1464583c84d92e5444e81f0ee2bc2384591715eb294d0a29361d53710116c23c4b0ae116438830de358b2845ca50ea20c9287717e2441c45697a4d45787f08f48c56d0722c518b719e4bd8b)))))
(br 90
(k 8 24 0x26c2dc52ca11322e49189b0bf4bc5790623c2829292929422e4c92f1b6488318358509365b82592248c3797a09b29636c8314a2ea48852a4ac68b185311e4bc2dcaf216678978db24651436d2921a4d48f88b216a88a685358d2dc33c4b89b2fe3a9571171329289890a2ba2ba978db2629485b842a9a245510af09e214a088b11e194488de1222e4812b413658c4e8abaea5452f17316c26d8f3021d4b08bd0de2e6569652f62046795d29622d0101dd4d05e17c284850bd26c9284d92e2a44e96e2fc1cca689b23c4951f08f1d41425b95a5d84d88525e48c4b8a51762bc4fc1e45052558ca693513a54448caf2dc33c9108b0a1122858de1764d4db0db55d07)
(br 84
(k 8 21 0x228830bb0bb27e5b9752a25e8528c216e23c97932087264478ee10e298438928a89324193721633d630831321065b94605512f58cbd19e14cb288caa236c9112f08f25e5d8d206b51c678db1321b69795e17a8385e88522e52c4c96f27e2fc678a31364d441caf0aba8a97a020fe16e808bb0cf28c4685b9b624441cbd18a5085752f092a965b96712e28c9193720e24a2655708514c3488b942568264ad21a2ec92a3e07d14147cb713618c494ad0ad2bc2dca31355442ed2f14521a266478a32841426da0e1b64888f8b72944948f99e25e8583e93312f514678ad4042140852ec8312e5b92545d69)
(k 8 22 0x97826c60d575748b8cf20e15e8084794225e5b85b8a517e23cbb07f125262428af12524449569142b2869274674bd0550b72ec3e8871752444bd3f15717a5282f4914942f48b05d96e2f42dca321621c468d11e455c5293a06322e5ba0229e2749faca0832dc51c6b1165784bc3785b12ea392513a24a4897b2166789288336c2ae4fca885951c2d92f15e1b4458a69225ec4bc80a1616e6d8a126412e4dc8599b2fe5044c94b2dc928c5172234919571b65345ea0ea2862c4888510259c584a12465055d22e4042fca892322e2a22dc8528e4053108719e45c92a5e23416c991012944c4bd0d24a4ad0262928a3ac6ae83596e10e5d8692751f))))))
(br 91
(k 8 26 0x66c57a9a5cca59352826c45e9770ee0c514536d4d29e0eea385ea824d46152b57c36c6711e1655349aa7e17a4e5010afa9a4e4a38af05e4d42bc47a821dcb985f2a409b1bca08bd32c0d83795e6dcc792b1521ec2d4c513309e2669f92b0cc17ac294104488131e5aa023145494a0c2ab8508af29e2a49989b20c13c61d8333612c468a30f66880cc68ae623c145410a12d415eb98de6da5e25e1fc4b8a313625456854a4a314408628f22c46583721c1bc10a3795e1b692892aca10126a4e4db13628caba7e0e65a8772e24e9211a30bd0f657d67266106494294534a12d420c8715e11e4e8b887f48453c9999b11c20c238ce6d84e86d96a4943700a2508850f24cc32985162399b61425785095a51c21c4b0ce1ec478a319b2944b8cd996378b98a515e9f8cd93912e254c09a28f8af83b852a7e5a8afa6a4e457d252ee0a9284db0b50dc57cd113f4cd07)
(k 8 25 0x4385488b0872fe9296f06e2e45084583488e8f883a7e10a4b84b93927e47c4087b06e2752709292e3f8838a524e2b49c87b14c2764785695e2143a9224cc57d2f0ad1bc20d210a12d4db0b52c423e09c7b1162bc2b93f12e49c08d51d2534e65c938494af0e65ccc793b47c1cc6905720424e5697215e9782ae488971ec8c8a90fe11c3396a15a379b615255c2552927e1144b83f15e274a50db92b1eca31a32e61bc484a886d9523149a84894a2543fa3e162db8c3b1e24a3145c9310ee2bcab92113a25c8e9451a49792b21cbf0978bf1bc6289711649449507142214548b532c2ce3787b25622c47857a4a2d4bd0a395e234d1)))))))
(br 142
(br 114
(br 129
(br 101
(k 8 33 0x48abe624968fe1dc478a72a64645796d2562348d91f13325647c8d8b52944653110e1ec4fd4702bca11223f98f3422542e94711e36c988a54bc4c44f4a54d42944688b09129c98aa20a157c5e8a218514f2f52f18336c4d87b1c44cc5a87b23e22c5185f23651c9892f0fe1c439887136494b08a129a4083e8ab14a17aa88578a24645a9322322845a855a4a1c49785091a47d1702a87f122264c295629a4689b0ce51c8b87d0e26c81fc928a32ac3e8af2365f82948914228c538b524a5d85787d2a216a1f4998c21028b8690ab4c42aca328e1ec458d909b26436c5f09b2f41f4710e62ecc5)
(br 98
(k 7 33 0x57c4fc4c9252c6365070615c42152f0612d42f8690851bc3c84cb0220e508530ba13d2ac7b2724c40bcb10b91cca68bd0e22a21c45886d972262284ab0b15342ad3928c0fa4f8ab172598204ab25e27c9c8d914228c3c8710be1441e4bd1665c44c94d0e624a5886923c27c558b52ec28cbf055a0e1062d644946184268bb0d24c45089791e08f2c4630fa1565c95e1b68d82049b27651c9991b2722fd17)
(k 8 23 0x17b2d2244999172be1fc4d8ab15e2cc478991465292513110a51ca88910fa54c4995f0fe46c9793322e26c4c97224e272af88d29e2b29285290e31e8b823c51ab2978529536844b49c883a7657c8bada0fe8f81bc7114a2c4489730d6b58a79872d64cc8b92f24ea3883a361361c49292611a9588b85584da0e45ca38a394648a321324e49997328e1329595b29e5e48caa25e857cbd23641c49d2f12e29c598588721742f4932962564685593627aa384894a2d4409311425f4d90a325e41c36ca514226c998d913246d35)))
(br 131
(br 146
(k 8 26 0x6104898e4c86c89116149c6585b8c212228893b3a2762b29194716e32d7b15909151c9184116e4395f14e5e85ba3e1b24085d95f1b65888f9722c22644d8cb0e66c48f8d909a90e588690a22d64ecad9832bc36c588cb0e247c6c87352c47c6c90216e2c51b1834fc5cc3888116f2bc8f8b12e417a578510d232c429991b2ac98a0bd1564bcb79952760c4209ad0b9614be9350af49c2885e8e25a4604990af635611272441c5390bd4fc6c8a5ab247c7d)
(br 167
(k 8 25 0x9906325e4fc8d94b276658b907213c2949118e1564989d9b213258852cab2a64ecbd0ab22c156264972be31c3f94d2d457c31d511374d4a716b5bc3065793b0852f44d96716a5bc4789351c2f24d45c9562949b92d29a63c4d963236364a595f49c2d4bb04f4509321f4bd12e2e217a50996254214a71612d4365510b514a09e509020de29646c9697a5c8b091f5342f4ab14714b4bc8d91f1612f45453f16f284c50658bd0f2b98af13631c6c91b15b4b5210b52c42d4bb2dc2e4528a130624c32c478a12ac5bca70a72ec314711222c42dca68a70fe64c2983509249cb78c70a22e43c8bb2d4db)
(br 90
(k 8 30 0x1361a44088f11651c918930f22844884994a5d42e84993212247cb79b628c28cb914d27c5384989f26a2944d98e15e32c4f1493645ac8c8578c22641e97a15604a4c8bd25a534b70baa7e12e48c8f92d5ac8d92f09e3f85e84c96e48c6d8d9102245270a51361ec47c4f89511e1e45e8b11421ec9a92719cbb13f2761f44fc545352049b89da364b4315270d235a5089db42142125910cb3645344c95e0a1264b0ae21320fe558192464642788f13e2e41c96f24453449c990921f45d9611b25e89d93725a2dc2e883102244529622c22ad215e418a9382ca4636c4f89691e29a40893aa211e5252f00f2ea144a10c72e42dc930ab17a2e46c8971022449192d0ea2a2248fa2968f89389f1323153b1452e25444f8932da5a4a692d48587)
(k 8 25 0x13f2b64dc9d857a8a2843d8b10b727e644b483d232284af8b10fa5e83021f4af2c22843d97a9386715618e18e9d8528a12145e96f15e2dc4ed2f03ea429385e91e142484a494d2a254c1f4d911e21c558af1222559516234a2ac4d8a12e4a70b796e204938429562c4c5048d372be196a39752d213c96af24848f85ea4e4584786daf224c9187d2b651c5e47f1168d82bc5b4b725a4844884d32c588629562e46d92e0bd1f46d8b112e4dc8d8c71369c94b08f17a27c3589b32659c8f94724613e6294b0e225429ca116208f48c4f84da5a1ccc194d26a4ec6394725e5783f8a736c27e5e95614e14e3e8a12ce47c6294b32c2ac3992e18126a2943d98e142a5857d452f455855a3215e388c50bd2c44b85e94b27610a4d87123229cb913b46c9904098a0ca639491422c45e84bc9913648c3d8bd36432caf0b94848d92d2dd6b12f11e3143143594b27cb3891a3e14c2f89195e21cbb))))
(br 139
(k 8 21 0x2f40bd4955f31c5889cafa25c5d85ca6213696862a565cc17a4789925a2e4ab13947c26c711692be2ac495272fc2f4242a69395cc5a8b298e60457d1f11f11f31d7d09997ab482f56349431c930c52e68d85e531236968989254ac2ac5e91f13156cb59252364ac589b21b20fa5852b24a2f4558a6a3e5f96e25e12f25a26c538bb28e2dd912ca684c09452f51908f0991af284b71252d42d48912a1424689691b1cc388498b51322ac9998114f3152b0b52668f84ccc5464214284d912e2d44d91929c458bf09e942584458b530247c968aca5e4c42151b09b4e45f87129429e9593d0a54fc9c94d2765141248d09b314bb09e9761ac8d8851695cc2887d16a2be9292d23e234c09192f417927a5096e2d4468bf1122f5210c097a1849891b18e2fc2789729a26c6c92114d12e5a8a1244cb)
(br 152
(k 4 8 0x25e4cc5789b2d45c89112f27e4cca7)
(br 188
(k 5 15 0x28a4f44b86126a0ab2a29987116e4948f8991266245d88732c2b6a395958420527)
(k 8 29 0x47c17a4c8cb29649cac92d176978558658a597a978b524e2a2308c54cc4bc5c99509a2d444b8a25e5c5890979025b84f45592b32c5d8bf112674b39731662dcb293509799649c4b8ab2ca5cc4bcbb544a2aea2ea25a998bf18a1d45e87938a6c4c4b4218b2458114908f32c628bd5841cc9987b11e174c494b25a31c65981176122428a20598d64fc64ca325a49c6585e90a1852f1b659c5d8bf1c419c47936122458871331335845454b26e4fc968b59332449a8fa10a1c42898b28a18a4c88f14624c6589f27e2fc4f4585692f4ce88d0a59332ea56c3da7a604da88b0bd2644b8bf07332c2f52728a634309221321266596a0712e4628fa2e631481494584c1897891264af8bb0c51d4314b914947c11415e32d2f2655108f23e9486289921c2ec928a22fc4bc08f4954714a47cb896b1461cc23ccb244148b72f41f44942bc6589f176978a5ae224ec497a3896761c23cb38cb1662f4a7))))))
(br 129
(br 108
(br 131
(br 82
(k 8 22 0x28e1e423c5e86994e2ed2f0bd28c4189712f1d44f8b10c71761f4588a3163184d284f96a46ca386308a34426d53132af84c8a311ab9857d3f1962c6698af9631a62be92a8a068a5e22c58a8ad28b2ae627a2c53908d17624cb395b12e58c9f8b62e211e9798a46d170bb49c102638408b54bc5e8bb1a212e31ca70bb2c48da7616208a4985b52c2fa3f88d11e24c4194b2a225c4d8a71a212e6586592f1252ecd311746c9388da7622e2f44089b14649c8f8a10fa264589251e487)
(k 8 22 0x12f06893b24a438d30699224fc4793b11653843a4e1d447c971365887f06715a45c5395127caa88515515a1f4c704f23e2764792525e27c27d6b1121165089b14e214aa85f0d25d828c9d8a12aa234d10fe1142a87509b1f4930d32d429c136a3846d4750c4c90e1464f85196a28e319250c797b13e518de1a24947f0a715a2d44c86f0fa5cd1707d0de4949d98e14e2d45894529628c93054d6923637a4e1a22645a9a60c7244568a75acbd0b509f2f4c5))
(br 99
(br 82
(k 8 21 0x4e4c386f266b389c92722e4ec518792a29e89e91b4c4ac84f4658ad45c9988f23628cbaa4a28645c9a95524a8f86581ec8d1bc999251460de9a850a4e31432c6b1272a29d88b88724a10e6887d13223c1fcb316349c5ac9397a2a29d8c557c2a245c8d2663145193961c244259430f21323d86b0fe21cd306590e49421cd117629c9b044898a9e3f8a3136234629351964e46998746c276264d309914f4ec298891e42e8a305d46c934bc3449290111a166a1897b0e54cb58570c624a5e84c98a4f41fd1f266a586983791e0cb1bcad14625e9289715f47c1554b1694e49f)
(k 8 30 0x236979472b6166a591f14349c9a84711a17c3987f0c620c3d83a92526c5093222465823c3f91f11a1bc5090e2fc398351121d44f96b22e5695902cc8713e4c90203a89f1124c8fa2b4a305993226c9087b11a1cc688a124c55434c6f22e5a4ac92111228c4687b15a49c6894e02a2298de5f93249c3585714612c3191f1362b43d84d96628aa394b0b321c46829c99214ac81fcbf16649855142488539760de2644e4a305147d1324f8870912b52f13146c5642455f45c28c9309b2421e4b58bf22e1bca70a326251493981494bd))
(br 77
(k 3 3 0x8e2c421c7d)
(br 95
(k 8 28 0x122b589786f0ce0cb0949587527cd320213e408450912b42cc930ad18ca880da4889898113e11431a4a404409a65393213e8f83e8fe065264ac8811751d4ab0ab12246855891154398a2824d1708212cac8810ee4fd252da1544684f9962ec4b824c2c68b8b34945f48713b14c4bd6f0cb0ee8d8970aa698978ce5b447922096116478e633a5955117547c21cad2c414e2652f23625d3511713e6289d81f4774bcac9531024d4458a70fe1542587315a2aca309f2d410e2446f2b210e458630552b21bc9f0ad2ac2a2439262b2538b50a728cbd09291b5f44952f08113253c2b5170ea114870ab29c3e84cab61fc3192b12e34229d3b17d1cc21c8d2b2132518c516a2f527)
(k 8 26 0x4bcbd25653851ad654c92893966176a19350bb34c2945d8d32d434d7d147554a585d97757c56cd108714711ccb09f0fa9f8285473141225386991f1a219c5190e2d4628cb2ac2ac28cc5162344a993b1a64844392e0a70ba1563589f9692c44fc6324265853c4f4b794e47cb392f0ee529211432c4bb0cb0be22c3987b10634490a3616732c990a711b06f264d32cc2ec5387316612e6891e1542c459837956388428ad0ce564478539a61c444899142166688732423f8588379a61e42a86b2be264b509d8cb29c53cb12be59c9085511e18c3888d23e3447d0b316b2640ee92852aea4bc3693328a29cbe96910a25ccb2420fa2145993b2c61e4978912842cc8f0872ac2ec7f0632b42943e91a1a65a93e13e08527cac83891e929470aa5b49088d0a72b45a5272365e84f4cb3125343888110a1fc5a8bd24a6049085291e46c5598a8b827c5e96a31493)))))
(br 90
(br 144
(k 8 25 0x31c31c3f8cd8a724c9c97312e52c408659b63154315e22e558a197527c32d7b08093656856d4325a58c39977306404b784b8fe59cb093327607a978a395a6785793332a4ec8d8ab27250d350cf0568a733c9d96b17645c2ac7f18aa18af13e5c86789798a25ca194628627267a4e14331c658af27256c4b8c514649c8b97e0b93142de25ca3a8606b12e639366d86d95a18abd86291e30631d3509f2bc3362e47f11e51c4bcc533c31c478af2e629a67a4e26a46c23caf24e25c5392d22e28e678912c436c2ad351353149c9811766582bd2d09328e1e45796d4bc50c7f12f5ac9c97a838a38cf17e56c998a38c527627cb6a9e28693a5619e095142564cf27229c9117927c23d311962ac2c2559023141225f94b2b64ec499270ee33c4f962162578559724acd3)
(br 150
(br 131
(k 8 23 0x2be07957c50c9b22e49cc708f2ac24c5589f08e3024d88136c6448088925423cb107b0a691e559a21765689c863c8f2f4a38db12627c3994606f49c4995e0a14bc5582d9b612e939720910551226da4e5c45795f28e678c48812f633c8b8509b6658b38b29b12e21f43a8890cb14923cb153436d8918929457d750392e42ac9d9492bc5b4b38b9306524ad95f09f2ea5794629a51cb5a9614d36c2d94b1fc17a589011964d8450cb17a0d45c8af29631d630a59225243a9790c22e4658db22e5148546419615eb5895176978a7172204254ab3026445d4cf2ca40433c47a9614262c9388b29657cad98f28624c67962698518bb07d33c558cb1121964083e8b62b44d8b92964e535)
(br 101
(k 7 19 0x18e2bc47c638a399e8c94f0fa09133ca38bb10657c8f89a95e143294c712b1dc6305788918c4513925e534a1ac625e47c578fe0a717e54c5196319ea197a1a20fa5398b10261cab0bd12e4d8559a631647c4d8a68cf4c517)
(k 8 35 0x2fca316b09326c9386d8bb17226cac85889b525351354e447d634bcad9312564642e427c5e94731c36cc784527212ab193533c174b109395a5f8af9711f40be678b31312fc4d84528c49cb894b1624fc9c89713629ca38db15652a862f200e4cf5e44a8690c7344b887f2d652c4991f0ea27c4095a2c4244bd0ad2fc2b47316f1f5432d25642b55f1654ac17c9789b2b25a40098913e2b4a491f28c4acaf19d2929c9310678628ca9a02e4b196f2b65cd43162678af5e49c9692ca60ca59672d62944d8bd17624e978a1abe07b126979270a790a294af88f50c5e9390812b4c710119e1fcbf0a799e958afae231e9893546c24e808bf15627c9f93925625e5c4a695f27e51c5e8bf13e4e45c94b0bf33d432b22c4d30ada364bd17)))
(br 186
(br 87
(k 8 27 0x41c5f84cccf23624c41ca12aa224a28a51a2bc867a7614a3789917a0b15e4d31252024f859c191a6584a295628e638809074bc05e66d7902f4045fa4e14a33c6d8ab179254448990f22fc9894b1fc9c8978928bf1dc1120195f31c24ca70a125c494aca4e59c33d1f12734426432d4712f49cb11614644bc404d341d6305e84995a32c4c88f23228c838064d85893113215a31cd125633caf9190db47c5a5271192fd4d0a394f12549ccf14a25c4d88093e47c2544f95a1325e8679a22fc4784d926464b3)
(k 8 26 0x1320d324c5386301ca5e508d11b667867a3e49c4f91912e28a4d469a0e1a251850ab209f24e4ac98a5e24e34c988932022f48512f5b44bc551071b634c9891b50c9a91907b25c4bc3d85523e20c3587712e57c458ab32c0c734ccb56413124cc752c2cc990b48658aa46c9c81913f29c5e4ab13e156598991129791923c45c29ccb1a65886888126a1e4448991965194a534344568b908e1ac5089f17a52c6d89889895a4048d8bd196344c703a9965881e49298e4c865a3217651818e5091b1622ad2f27e18e938a30f24784bcc70a72c4284db12f32c214d31762e41852505b1e49aa0e092a5e6395917a28c4a9664d81261968b98f0ba29c4b96208f2028bb021a45c8809323023f8c09a60c6b88808f217298869898926b189f0992cc49c25c9f28c6d94a24eb089395a534bf))
(br 156
(br 89
(k 5 9 0x7914619e8f91712a2ca5f8afa5e19e2963095924a47c3b8a34c4264c5)
(br 177
(k 7 18 0x107286b289db0e46c41cd12ce5644952714b57cb5898a2e53c9784b89f15e25e488db14a3824d8c72ca49cac8afa925a445d4526aa38838bd90a19e659672da1ecac9172d21b6938a597e13f52d5b1312b44955f12514731483a9227e9ab0618a2946896d15a15458862a8611665852a4e4d51f)
(k 8 20 0x838c719e4c418a8b8cf0c551c4fc9b09b41c28d2f16c4c54d0a689da8ec38d128a584b58bf24a5f4af10753c314495170c62fcb094f5a449450d171834bca78fe2e62d25292f2fa51cd582d8b99692c48391b05b2846892f28e6ac5f4456945794f49c49c8392f28e5acb094f4d451c2fc989452eec194b169114b696b097a62ac86892556c5f56115950ca780e62db06514ad96b29a4d4a389524e41cac94f0bf50c5354b5ccd30ab2d652c6587f14219e36c9114a65cbd8a7a8626222848b560a5a9a629732d636c5689917a244bd8d12bc664a78af4d51f04fa3e23e629712922ac6995b12718a5248d8d32b63789b29e594a188394a514b097d26a4955f)))
(br 180
(br 128
(k 5 13 0x7f0b38de678ab1262f426cb11070f6698658d32045855512756455497b1218e49d19)
(br 88
(k 8 26 0xa79330e667869a5e24c24c9912e27c4782652f2fcd29172f224e14d2bcc52c64d44b8a709a8fa5bc8b8c529a6788ca922ec698578972641f4a69968385592f29e5244989709245c4c8b609f19633d1917e5fc249972b21dc9592f26649c4b93547c11e28c6d92f534659332b24d41785b26c528678af1732f48f8bb17e32c4b84b92218a296478af0c62326589b02b1ec8d96b12e136a488d8a324c5657b534528c19272360e5350f224e10723c938494fcc38530cf46c8b88117e25c5d8a519624e4887b1274ac4d89f8a513649d2f0bc0fa539a617e2d64f8970f21b46791f2fa1965793526432c4d8c7a5e2648b862a3e14e9389709b46c5d85f94a5656308f25e204ac8db0f25ec8b89307914a5646d89312e14cc9a3231446c7b0cf18a519630cb34c4c89b16d25)
(k 8 26 0x4d4514a59634bc3e8b911636c59d1b23e2362bc2149a8992845ca761361f53f0cf1e48ba0e15e18a838a504a1424cb220cf26653c658a7584938a5322958aa94526652495ae20a141cad05e92726a5e426a3a86790a5084909b2b44f86d9020c22ec3b15625e8b862b226042157141c99b4220e4d453481464315650314412e45e82093229438245ab226c978979a65e4049c90db2bc264408f218ac89714944fc46c45d2534c6394723e31a34d0711918c534550d30e44657915a13f2325f8fe18e4d9330d30ea5b4c4a5e29624a69b423229385e52f25652caa9810f24656709faca2e5590bd12f0e4ac92a514684604d0a96308535071265643c91f15a5089793f0854ec9991f36c91)))
(k 8 25 0x60ccb0af98960d1737624c558464928612444d89526445c7b0bf2bc196678912765bc3b9b62142869293f2c62bc80935256ac88d92b59c45c9d98e07d236494cf1562e44d9462363060d28d88523259ccf2762fa494db15f5844654d26a146ac8579569388c97d2be27cb593b22ea384ad4724a4ed4b05f52729210c2c4d322e31cc4b62162d084c8f252c265350c722e16231cd35c4578b8abe0f22bcbb831d7950cc51430af585330a715e34c639a21251dd2b16151c5e41fc992c20fe5796314e13e4d8550cf28ca3857a4e808528cf2565545ad5f46d2f0a1a5e49c4989798a17aa58a51726643d8a717625e16f4bd4324e4644b91b31c31d3516332c52449d6129632cd109fabe25e5bcc549450c9d867a6a18e4d89da4e26ab98b88b93144fcb79566d8978379622f26796523245cc090134d07))))))
(br 144
(br 139
(k 7 25 0x10719b5b45597d0bb0aa1568397510213e244b11261262ac379161963985e8f21dc2f47f09346cd31660448de204cb27246c598931561fc3897e2725f4cf0832141472d62fc3f8bb2b22243a89311e41d5514e4e43292d10a5e8b331c2c48392e0d341cb90ab06f2fa5a49698e18e4086792e5ac498b92b42b4638cf49c31c5d8cf1621f4c5)
(br 105
(k 7 21 0x438af1561ec478b92ee15b32c0c614eb591b136589550bd1e44b8539420e25c8bb53c3d85391e8393b0bf27c13e2fc53a9e2e44998e20e11e53cb198f25e54c4393b0b64aca718a1eccf0ab0970ab33c4d8bb0fe2cc32ca711e4c54f13e4ac5f91614f4bd27)
(br 99
(k 7 20 0x15a0db244a715e4d450c9b0891bca287d08d14e204c69420db2b62ec6593925e5690e1362149304883794753c67861236aa94b2724ec2a2aa8794c4329452f425e508b499e2cc5383d8fa2aa408a307b26c23c519268083e86da6662829ea195a4eca58931969e8a39432025e52702b4a72444d89797a2bc5c89ca3666c1f4972963150704282a922508870378aa987296a78654bca28c527a5e93b1062625189717e07953cad19e2e49f)
(k 8 28 0x4a8a297a32c21d551261628389b15624e4d49d84aca3a9e29e9a8a314f4ec998a8a9a49c2853933c5585e84c48091a51c6d8a13125cd4f28a5e42f49b26a49c52d071562cc99a5e57814e0de5885b54f41c3b95e1ec6d8b3286979335ac1f44d92707d41c9a93d1b64cca196b2e419e2aa4bd3320e20e5e88f26a4ec41c932bc8d94309726615e9e9392621cc3d9431b623c3e89b22c4bd2731415132c9a8370a65ecad93d2962cc5c9332561e46da9e4ec4b8cf28623c41c5e9161dc51c6790e29c9f03795a28c3b88f0912c4629270ad36c4b89f19e5f85ccad15e0de10a1bc3d94e1fcbd3361222bcab1274d4518979554cc2bc9712a08b2ac4888d12f2c4a694512a46cbf0a70ab2bc5894207549c598a128e2bc9e9450e22c430850a0e28c2bc8526625cb90bf32c41cc50bd26c156bb9470ab29c4796f2564ec518bf27cbb))))
(br 150
(br 54
(br 105
(k 6 20 0x40aea0f6169302ba98b142244ec9c52921f42ac388cf6c5072c4c484990a27c6382c5070871c43e9710ba214a491718e33c4fa5e20e17a6891e14e5d4bf)
(br 139
(k 4 8 0x589192ec5f855a5e25449927)
(k 8 25 0x688b159433c890ea554428a10852443e89526a0a7a6a8395f17914229e58a361964d4711351fc2b49b0d1464a98979b64e49895e07f32c8103f8bd2bc538979624d493053897262a38d11621a26d9352e42e443832d3526224c8c92b2bc539562869984647124e25432ca38ba9a24ac4bcdb1265793347c41c67833c9995f2bc45a8e1dc4e49723229ca193e11f2721d4659352be08b1566587727c2c4db0bd46caf0bd2e42bc97286b58a78a70af122568972fc12f1565ea4e47c2e87b17225c4088b0ad2024c44791f36c588a394509108717b194539a251429cb91422c4db15e10e5e9550af1fd070a396229ca19961b62545c8a325e4f8658a115e9a89a94513e1c4518b92fc20e5e93615a29d332ec1fc36c29c2bd2f20cc395f1262f4358970912fc518895e44cc550cf06f27c4989158c284450b9344345190bd13e4d86d8b628a3449c87510a4d44091913627c5c90e0912f49c8a11f4c7)))
(br 60
(k 8 22 0x5792f20e12f04992a8397a20428e4bd070ba25459891194d108b29428e5e9532764d54f11f1ec4d88393e36c4b85d45e9a24e442893a9e1b61fc254c395e554ad08518c2bc9726a6788f91b14657c28d2f10233c4f8b10fa5f917053a4e4d4239190e21fc10e839a21a2a285a5075ac36d1f14522c22c5397e14a4c51709114a2bcb11071b64f85889f0aa2445e94626cbb147143145244578439391425a4a49012948f93153c2b48507f45c8c8a192f26c2fc3f95f30e26c8b88bad64d51b047aa22942a8bf16624441ca11f4114d11871a25198e18e07f31c319354bc6886394e2c463ccf0b61c42f54727645d33)
(br 72
(br 105
(k 7 22 0x21d312024aca18cf24e08117a344344bb4bc2547d11625e0fe53a2e1162e84392625c284cf0872e420c2c86b2c50716b28e2145c98528a554508d114a20ec1a361a221c8393931c5ac9798f32a46c3b9532767145993918e51c5c98916227c458cf10aa589889caa619cad9012964aca193b24e24e978cf1262e4bf)
(k 8 32 0x51c21c11f4bc7127224caf93123636caf0aa554d115a27c5154f08da5e3f8a110750c22cb111f2cc344c79191462c4cf15128e1dc67a660ab41c4f8b126633c9708c99e5381c8a7a0e4d8678528a729e2768d9590872acaf13615a2bc8f0bd22c4b828ccf1562b4b30f62046d8299629385190714e5c82b49d893146578a70fa25ca188f2325f917018d430ab46450cbd0a62944f89f94314a4e42e86b23663c2394722c464b141ca98538558ad3452f08b0db29cbf11f4cc5645296b45c45c998d128e2bc2ce564d141d5f0a194514a2845189707f29cdb17e23c41cbd1621ec8ba4e10727c9b2ec2b436c4394b18c53c438ad2725e91f14a4645f86d8a65ac8b850c1bc7b13e2cc4391713624d2f11741c6784d9b60a136ca71fc232204a70db14a60c5e8bf16657c3e88f2b626c3d95922ea78a349c0aa4e432c4796b20e2243d8a70ee46c6322e5294d07b24c4d945344c7))
(k 7 25 0x14a52cc70fa0fa4d89e184558710c70a2184559962cc5da5e0e25185d0a536c31c8705e95e4a89991624e67820455a4e33c4acaf1361462043127250850840a0e404d31271a621d170a1146988538bb12e564a591f3226c4568811160db29ca318e2f25c4a11434cc2851711b4c4b9))))
(br 92
(br 48
(k 6 21 0xa309314324a4d48c98e12f18e59c9133d451511224d48da4e18e5083fa3e2c68b833ca595f12e3143d917156a28a31024d45296b41c5ed311a228a5d8929620ab10e2bc688cf5149a8c50e26d8d3)
(k 8 28 0x27a1ac51c4091f17327645c9fa0e1ac912621a64b8488bf2ce4bc529351554c46d96146c12f24e52d071322c5452623881221ac8d9a614438a8a2c46d89f14e3d8a291606d9228393123e2cc4d86712e2fc528b113e28a3897608731cad06395a9984292715a41cb087f35a6149a95523631429cbb30e294a30d318e464a19990925945e8892a233d751511326885182a2be94b2be45c244959735c45188bac229628d6b16146445cbb214998b15142651f1a24c43ab1a04bc91106498ab0911f45090a22ca59612ea114c3897ad609792233c8ca8a4c428a48a36144b087106a5d46289f1745155917e36c2644389f28c515330932b4588d10ea4d4af12f16b4f4638bca0e5845d91b29622e5f8a30933142442450717e31c4f8960d665c2e9552362fc518c50822ec4fb4217e20e57959146588488921126884394a36d25))
(br 156
(br 60
(br 99
(k 7 21 0x2bea79172fa30edd88716610e45d472d61221f51f2ca17a9984d8528489768b9610f634cad848ad61326285394610e1ecad96115e37867a6615f53d4b4f42449d94b1b627c678bd0b621c3e84529e1b49a8c510aa88a4961144136568c894a27c6da4a27a22e27c979532b236d7d19e2f43b86287a23c8d826d7d28c368a18ea495310910915acd9859a8e1f43286f14649ca88890a1564d1)
(k 8 23 0x28e4ec68899a4e4d44987712e36cb58ad0bd2fc5284fa4a19e2d82c4d128e2b46d95112e29462a0e13b28e61c6d9a24385e87f29c4d828cc508b0d6678871a22b63f8a708b41c29d3514f49c60d1b11b2fc4d53b061cc523e4992713e92849468a4e2945396326a6d8978cf4c427a9790713e4d95e45c2d215e6d90e28c1066da3e4fca9829d274bc57c7f0a514623ca18de25eb5897a662a228c9f14349441d351074ec2c452827d5f21cbea2e0b121c25ca50a529ca889514627cbf0970f628c478bf3143449b2ec2c42eaa3a0e544489830be1fc5789f0b133c9888b90709933c5784397627cb5a7a28e4ec6793f35a64441d691221fd1b04397a2846290a27a33c5392523c46c9d89728ea585d89319e23c4d85e9a25ac538af27e49c5989f262ac83450726213e5d95127646d2f13b13e1894f4515252c2315170ce33c979312fcd3))
(br 72
(br 105
(k 8 29 0xbf16b08713d0972ac5e8a727e524cba86494cb0ce27a3d893b062ec294b345c9d82f49f214a58a111e24e9789e95e0bd4f4c19510fa2bc4989f14249c4c8a729e624ad94b276344c712f33c14332ca508f5144f56512a604a894b162a38c892f2968d8af8bd0fa52c378a708f06b1a2ac9562bca8868aca1564c85e94361c2e85799e17a63833d172c41ac930cb18e2ec8d95b29e52c9f8a715e23d2541c27e658d115e51c6c52f18e2cc5094b2362f42a8b10af494bd94f12533d31)
(k 8 30 0x12f24e0d12544282a8714946d89333c5449f0cb41c2c452ad229c35614abd95b0d136c8d93b49c2fc5e8cf5445949289525e264538db30a5245097d21498825eaca4e285070a50fe53c8398532caf05f97d2b2316cc8db2d22b68da4e0bf49d4328e5ac8b96351425e5e9311961428391726c27aa19492b253c3098d28e514978af2d228c99852a4a2243a87b13e57c1632954332c159494b891b2caaf9813425aca38611424c4bd1070a513e5fae617e156a193b14646c5294712e32c6d96b2664c44f8af2c436c2b28397a68812a688da4bc36c5e90a154a7aa20de1dcad8a311649c6884ba0e29c9b2ec47cb294319e514a49310c623e3f86da0e136a798514313692a962fa2360f646cadac60bc45cad2623f852ada12758c9b16530aa68678931b650c8394752c53498883a361d4a192518c19456d4319c2bc5284729ac38b28568a54cc4bcd1544c7))
(k 7 18 0x20e4946d95e2cc5196b08929469867a2e17a5385190e0993149708705990e3153131c2bcad1870b59a6659430a32c64ecbb29a1a65985992710722e6987d1174c48f8278a750cc71271a650c750d328628c998612c21f55f17d08ba7a47c93b420d32ec9b1170e4438be96633c3eb4a28a4485794d314a10d315a5aca1869a8a24c5989918e724d293124a594224bd1442cab58b596653c439a50bd1c45690717329d51)))
(br 72
(br 162
(br 105
(k 7 23 0x11b0d151c1ac6891b32e264c712e2ac32c358c72b22f45982c53d3426ec495832b2624bf0cb4bc4bc8512f2844bd4d27651c5a51b11b4051708ba5e52ca39195dc51c688772864ec5592512e9588b98325e1a292a4e0b1154284971471966391b1ec52c479250379624c99e1534f44c97713d57c2f4951594646781f5252c4544588a10e629ca7a5e0a52d623c508bb4bd7314352c8d8a789eaf2a385452f0d66889793d49d07)
(k 8 25 0x12749427c679332f43b8870678952f4448773442865892e09533cc485d06a1946d89714a3c89285546cb586594e26c57c678bd0d64cc27a32c3faf257c4059d25620e8c94b126688a785d5542f42f54f21446457c8c99625c3c8b119e4c89e893b0652c97a4a1961565e91e5782569795e5ac528a70a741ca122e08b41c2d8830554944946f2e61dcb38792a2107494af09e93e47857a3622e4b85787911699883a4e1072acd10a129c41c479b60aa2f4a32ec4bc9391b29e4949d821caf294b589312e45c559661271c42a9192865ac5e897171494458bb14e0ce67838a2e13223c8c9621fcbf06b12521415e50a9e5445f8a68939422a850a2e25c598a7132236264a69a224a10e4946f2d64cc53847af225c46d170970bc51d4b20e2f21e4508552f423c990af90e598439172fca502cd1b2944f8931b65a4238830ce52c5f86893258c4d885194c7))
(br 82
(k 8 26 0x1435e421da50c25fcb5907132638931562cc5891910727c10ca71070f4388b588f0128876941ad2f32c1e8b31621965d95e20e50c5187129e2ec4cca190ab289d92f15618e6d8b129e93851851cc70e25acad24e344b288b0c732cbd032c992762ac5995e0f4aa88d17631c4791f29e154bf09986393232d2f29e2968388b0c215441cd11071fd8d068a5e1c4bc93b11a41c93a360c70c751c1a24387117a2acb5a6214e42a5e038a5e51da541c32d6511628e93831d2f24e6d54f12f46cd3)
(k 8 33 0x678a3a0e5798d0cf1a26383f8f65642148129a69431c57a6623251831ca18bb0839a25a4579332be14cc4881654ec8aa1844586d0ee4687d0db2fc4d8b3053c4d87b2de1f4af93f23ec78b3236aa96514721c6888b13d08d4bccf14753427aa191f2a660ca5b4215e5f9592f45940fe28cbd2ce25c59aaa41d6b04bc852f44592617e19e688bd2ac2bc4bd4727c214558af13e24c2348c99e5382bca32642d610a31c492f45390726212aaa856966044168458aa25c04695a29c5589333a26431aaa679a210a2ad7d17e12818e28c5395a6941662b45504699e2ac5ea5e1f4499a22b699aaa0723459d3621c43445faca634a68996d415a19e6393b2d6b289311a32c5d82ecbf132558ca10a2545f88b14e32c839a63820b32643d8cb594bc93315a19e5192f0ad154b1)))
(k 8 24 0xfa15e0bd264614bc4ac19e959791851b12e15e184bb14f21c22431d1b29418a97a4a24e18a33d2b11e15e9e89723250c710bd1320e2528bb32c2f4638a545c18e57c49cbb2d2234a38832e652d2f12627c9e93f2564ec5587112f36d010af06292f13e21cbd92719624a3795e388970872ec5587b2a20e2528a7a021062ac990a51562f5170ab1940f28089d9b6264558cf12a28cb094e83822c528e227c4c90107145c6592514e69841caf15f2eca69430871e450cdb0bb4ec2bccf1bb2cc53c8ba3615e958678c74cc25434d2f20e224b987b2662ec558579b69384fccf1962ec5ad5f28c29e4ccaf314a1))))))))
(br 108
(br 131
(br 141
(br 88
(k 7 21 0x48caf2f45189b93929e28eb794b03b28c4953f2d66984387d29659c9f8b5276af83893954421c730b797a4685386994a1c4d10872ec2ed430d10bb2bc4d91e09f94e2d4d317623d170b51a29382f4a711e3d85a8439a61f4294bb07d16a5784ca460d353c5da422aa9b89b8b5a429f85e48726e534948990fa525250af49c264d193f2be50d4b05a95e13c5d92310e2642ed1759c24c5286893226c438bb28cb7)
(k 8 24 0x19649c4989b21d4f176b398318a34c5181264890e48c62a4a61c15e499a224a28e5196a2aa5345d8a34840bd17724ca3a96578bb10ab58518bd2ceaf8908a31ec29e9188713253848c7931e4fc479390d649c5d95f14e28c28c7b31c25a24eb39770d14e49b9a352c5ad3f25263c26c2f4af4841a24fca485f3221cc4d84b26e518de139344af94d5d428d4706f0fa09ea593914a2649395f53c0f64dc90946bc84d8a32ee264a705e8a152c568578c6654469751361bc5389c93291857d4f0b389ea384b14f17a5bcd88b3b2a68c9b93928a918632ea1dc5190e2d25349c929494b70a50bd28a9093f1323146889094234c58c5e96a10ec186592231d17))
(br 147
(br 91
(k 8 25 0x1a25448f8850a59510795642952f3444954d0d12043885ea022964bc9e88d246ca8850811324bc92af212f34ca12422d92908724a214d1abe1230a52f4948a593263c4b8b657d4f0a7a966284949494a3d816cac92f24a2045884b0873455b29c0fa4045e8b61ec16c3f07615e908690d326463c7312e15e6296a145344c7868aa6264a192310a3144940dd952525a92f2f21bc6b0484b52f4a789912113d404c724a2c49b07f12f50c918d10874343446b12f4946285a91e17a2c51f1252bcbb)
(k 8 29 0x514b989799515a29c92810e5297a5786d0ce1cc2f46327a9d84959b5645157b09797aa582945b136654d306f1ec4b8494872ec4bc438ba14a2a229a4892d1ec909372966385285520429c1dd255f425e2ed251d415a3d8c3a7625e5e90a13d2956504c9a22440ba578791a65287b0a717a3287514b2ce204a887f0f626c9eaca28aca83cb0e48417a5390a12f242ad89b53c1325792d28414a26d651225885097929e59c4d85e95e5da4629e2849298a09187b14a4d8de07b2f4a714234411e5e8a51a21dc3f8731322bca197b28c4b8bb18a52cb5))
(br 144
(k 8 25 0x2a829c5910211e1a64096e1eca1840a5226cb524628a4385a8da27e4285a97616e29c8d0c610e458588a696a16a9188d0de28c5393e08532c5a95a16e214c70b510a5b4ba88b0b532c2d4b12de2ec56a2e22e1392c4d30e25d44788717622c448ad18e328698579163a86582d453caf32c4dd1714656c5549b2465bca58632dce284f94216ac18918f6296438d30b522c2d48b976628538498870f61f43a84b28e2c44bc9f0bda465da8613e6285d94f52c3156d0b187f0fa5396e14f31c6f0bb0f22dcd31460bb11e458b70ce29c3798114f4e45183a95a5782ec5b96f2a61dc478930de1ec3e9361263f8a30892bc3a96d0211764fd3906934c6a4b10f25a8538c745cbd)
(br 156
(br 104
(k 8 24 0x5282b44c8fe2955f22e4dce28b128e48c0b648d4b0ad8ad13ec4a5e57c2965e91f29e4dc2d92f12c4ddc514b31c4bd511af32c2963592e29628c730cb0ca54cad96212f31c438cb0e653cc39172463d8438ad1422f4bb08729cb70528bd1fc91039ab645c56d4527e1265a8acaca29eba8a991e162458bb15b52c35e5294522e9b8a791762c56c770438fa284a394b28a614a30d6162a48bf94f2c64dc8ba4a15353c4bd5b296869a60b71634fcb38713065dc34d471471d4d5ab6614ba94912f61c2b652ca497f4bcd896530a5ec7f29e45c16e3e9472b245c388990e66144888743445c6b26eb693b14b0af94666ca994f0f65b85195322c5d84f9224ec9194708745d43)
(k 8 22 0x2852f09f17a4ed1728634c58db107d1174bd932f622c5ec458a7976ac85b44f0d329d870872649f845c5b94261caf9750a71320e28b8af122286499592b6b886e4c54dc4bd234f44ec4f8bd30a2ecbaa961592a63f99d11e4344da4a0bd15e2b44d8b718a43b020ee45ca18c512e22c5783593e5a822c579230c24d95325e0bb26c8712615e3b87b1321cc22c8f12e29a25c5b4af2dc50d1714e14a17c37891132284979870cb0ca53848a7e22e2dc970b71165a85090d2bcd32c451c57c5b93f10d4bc4796723e5893b0fe50c6284889b28454c8b09131c4f94634a2d425e4ec3185534256491b0e6d4b118e114438712ea31551))
(k 8 28 0xa325c2c425cd317b28c57cc758c2c5232b64ec978bd04fa4623c4d98325e25e388b50711dc21ca30fa2a2a6897b122465ad5f2761a2a38644a69a2ac82589dafea78528529a22d4a2a9216e5346992327651c6152c5384b87b0c25d4a694729e29cb393b1162d45e8cb2b64bd170a8a5e0770c658ca18b659c9193f0a327ec598315b5ecd12be2c63d824caf11e56433ad62ce2947316b0f658852cd12ce4dc5685b25c25e698af14625cc18b12be5aca70918a72f44389726c24c538750a55fcc708753c52ca796351c162699ab14528c8b0b717132a62cd345cb4ade0ba9a226cb88895141a8a11692b4408aa96e5942e8588ea16528c488ca1a68b84894e13e5a82e88b25e1621fd171175644048706986a0c2a188129c27ca3294bb)))))
(br 139
(br 67
(br 141
(k 8 26 0x17e34c51c790ce1cc3f8a510a4bc2fcb331e204096a18a724c29c2fcd332c5081bc5e94e2deaf8711a651c4798725a63cbb07f2ea53c2f54529a684a397b28624c294d331c51469a421762fcc51312ea5ccb492925a4e4388b326e24c4c94f1452b653cba9390e224c4c49932a4349ba5e51c4085db022ea29a9897a0772f4568cb5945149397e04b264c50628fe19c398869a61bca10ad17a29a62a4214314a69927176434b10c89452c42c55b494b7)
(br 147
(k 7 20 0xac8c092150cb692920216e868b1a9225eb482aa721769e855ae615a9d8214b70b72ecd314517e18ebd9320974948689907f2f6a193b19c4f4b192f18715aa1ab6143644689212f65645695b0afa4ab1a9a33219c2e63ca861ac9d8c51425349c8a51564792d)
(k 8 27 0x23d7d10a53450c2dd631161962cc2ccbb17e2f45892134c50d1f0910a134c5985f8fe4842fcbb17a63869a5e0d361c54c3f9169b85981fca5284688771164843a89f1622445d8ad17e13e659569c84dc5f55950cb394f0b75a49794d2a6b68a19372345ec2fccb15654c53892993332654ba9c131265cd29812da5a4b29870be58cb731e67c1a56f0cb4bd730162d09a62e6b79ab2c623c568bb4e53b0528b1aca5d4b716347c9d94d0ea9682dc14aa98529a22cc5e85e97658c17cb12de4dcc1865a5e6984f4d356454c978bf31c196a18ac95a2f64c9161420a114e698b11165289911e2185b9372ca9685b94327aa3a7263c46abe1561965282ad392ec4853b33224ab194d2ce4bc5f88f0b1a725ccb70f26284bcc725a5345289924a5a55b)))
(br 82
(br 151
(k 8 24 0x658d346c1bc1745d8e658c2d8ab11b1fc0a72151b2c64cc46c8134cb70b72644cc26269a361dcb30bb50c20250c850fa2245987f2e64ec5589106f46d2709c8892564c42797634c2f85d8e62646b0449761768d95a11b2dcb109c88d1125b89134449c1a28096946c8f16924e4cc9f9391662acc8945099344214bb1a624c4897a26613958cbb0bb32c4793727c16e9c98a1762c5251a51634e4808989764fcad9592de4f43995326614f46c9c8c51a69393b13947c32cada861a29298e18e1225d848a6e34d2d)
(k 8 33 0x939750b74fd4300be69a665bc399792a61dc5d98b57c54d1f2566642cc57cc71a62e82dcd31fcad8a2825c6b50c3b9532de2ecad87f4fc4cc458d329c32659a4a2664fd6918353c9d85cd432564ed2712511f5c4989691e44cd374f44e5670d30d31ecad93b0ee16e5d88d116244498b314e29e2dccb2c417422d3304b29e4ed3f24a49cb391e1832eab98cb176262bc98728a494af8b326e22d1b1750d34e42f22f25b9631a6998bc91e0f66592526ea18c50fe4f8284b70aa22c4791f13e6c4569370f249d2d))
(br 72
(k 8 26 0x4f832c3a8552fc3896f1762ca2ec9f34c29d270a18e24785391a1fc5144bc753440a72642fcb31a29c92d1764b80f2a28cb0f60b334cbf13e4f4990a723c3f85391a5645d92d31c12620c5d0c647c5587f2ce4286988d2c620ca38770de1cc4592d0fe49c4b87912646c5989794e508a1858a365e84b8bb16229c8f8c711e49cb498506a1fc9694d25e154468d10bb2f4ad0a70bf2721622986b0f25bc3084c92e0f42646907b2cc26493a7a2acd30b11965d88517d2b409f97e1e5912646351b2b65147111b11e22cbe99f28a32c9897512619c4293d0e22a89c92711b2cc6309f15a3f8264a29a61ac5d8392b6154568630fe638c7a5e27a4e44f9a20712fc408d113e24c638cb56525)
(k 8 26 0x1e463880a366144b8a109f02724f9265a98b34c6585ea3623c28a8d9631a21ad3f06d13325a20458d2112f46cd31211fc16845139344a1069942598484d361414214232d3721a20c808d10ca1ed4510223cc706393e6284792b18a2cc68a4e0a1a424e5530cb1842f98b2ce1ccb49272564b82d44094e1964b97e27e5b49593306a1cc8d8d32d24c422897a9a3445e8650972fc5391a5b820227c388bf4bc399392ce2f4c08939a2a292912e1d4628810da17e9893204e51b4c4c895925a2d44497e49c408a113334465aca1a54c44c97929a5bcb4927112214309450f29284e40c20c23985b8b69c96911b4949696a22c298398ba20c930cb57c2dc6891f1062cca10734cc22c408ce2de4e49f09f1c4174928f204a1dc3c9320b72d45e8bf0e2154599450ca9382dc930b229c3885513e19c8f11a1d4b1))))
(br 155
(k 7 35 0x1230bd31e57c5984f28a5e4a78c72dc468969a28d9812a618e48c5f95329a214b594559c46d432764d4bd88b0a760c6993f2665649e82e24cd1b30622ca7aaa4f49a94527690821d1b11b29c3597b1364846893329e4f4a98a349c2de8d85ba5e4d493a5625e558a193e25e2362b4b729e5a49597b29a1c44694530610e9393f2664846995927a2fc9a95e18ea5897)
(br 128
(br 149
(k 5 12 0xa72420c62642d4b497a2fc558d12dc469452864d52f)
(br 95
(k 6 20 0xa28b511a5542ba362aca59872d616a4988d8e614ea689f16e0e623653ca28b31561d52721c5d85b99625c48c8b)
(br 75
(k 1 0 0x0)
(br 163
(k 7 24 0x12364c12346cc39592d221cb72d658c9e8214c39892f56f28a5cca194b26a978a5abe0aa94e3445787529e64c4c9454bca5a9a12148d8127614615b46cb4a5e4d4a2868a964849e95f29e4cd2716f27c52c9096b2be32ca795927a27cd3)
(br 141
(k 8 21 0xcaa46525432be29ea29ad3223445a93f2969382f5234849896b0a708515129ca686f09b264b683f8872ecc7073132a28579a214a5f4b69692c61d4408bb2966d44394f32a938578991765a83a8e224e2f48d0ad16a658a7853c8729431c990a549c0bb2946310263cb185929e28c3e8af2d4264d113f29249cd196d2c656cb98a493f57c3e9331462344cade0d60c24d84c95e13c13c99b0e344348428fa15513d4f14f21c5449194f2d221d270494b4568712f421a31c851960fac982f49b2ecb688715a3454d2dd2f0294a294e34d4925a4c4c296529a50caa92129615e4392312653d3b)
(k 7 29 0xa79591994f4358b31162d4a59552ea57c4f8bc8528528aa3443689313e4b4a588d15611a578910ad1665daa24fc9889aab25c41ec5d96a15a3a8c4aaa24e2d4bd0b56342a616d3330e4f4d29430bb5442b53f0ad63c2654b0a721d751751763885d8ca8bd24e0faa893d14e9989110e10e1e4990fe52c854bc26a29c4d45595a9797b11652c4392730a0892f4a5883102284458932d469a420d12ec4585da420a515697a6616e428d3326604cb))))))
(br 141
(br 95
(k 6 18 0x5b89314f234b10ce13c478b30fe31c4588914614e5441ecb10d22245997a10e2dc5190218e29caf0a30fe21c588a896e4bc4685b88a4c44c4a8a962aab88b5264204c5)
(k 8 25 0xb71322f45e4d10ea5345185896951c2bc43b061ec32ca29272aa1cc2648505896a5d98317921c4c4688af2d2554518b8b1251ca48b12f414d2dc3c8499462cc3d8990fe29c409691765a88711ab68688ea2e615ea59472d648ca49552d29a8958318851665ac4088d16f554a486528a5e49a96e26cd305e93262a5e2de53c1d8a32f2494c182bcd113316a10eb79792dc3aa5e2464bc599363364bcc50a2296c2862a8e2665e4cb286af82649a92512563c4094d1424e43da4e24cb595529e51d3b021ca324a5e8a713224c5087b1964884e4d129e4c42f86924a54421c21c5b47d4bca8897b2625e2e83e8a74fc15932166309811221a228c4bd7924a3143da4e2e2132688a8a6a4c49287504a19c629812bc284bb09125e2964bd3110e604939712f4c7))
(k 8 35 0x3e82dd250578b70da154a99693021fd2521caa83496a2844088d0b524a628b18f61a26389291616e49c9287111a3e92305b96ab58629252142721a292a8e63c5a862afa20457cb72a65ac918ab264284688f28f847cb718e05c4bd2bce2a3e6bc638651a64c4ada9624ea787b2ce50c4947928e9984394e16e3022d4289652d2234a695149cb597114e28c9897e14717a4c44989f4944693f162154a885d4be893ab26649894d49427d332a2a186390a05897e8f8ca554b28a114e4882ad2726c26a1d44e4911394fcb49712a25544088d1391f44284394b2846284ccb72d491a3e0bf2dc7313629ccb1595140bb2da58c3e9592bc488cb2868f8999462ce3f9471331432444998e0284af47cb718a24ca193552c5c49b0d121c1f4a71a62aa9f81f57115632d4509916f285271272fc98a5e2862e232cba9430a35549a9292625b8932b22fc5394524a4bd2b))))))
(br 105
(br 131
(br 144
(br 90
(k 7 22 0x1acc714e4fc519730fa126478bc9012dc1845b0911a42c5270bd1e42f5610308fa52ca78692025e4948c532c0da5b9230ea1ec6387f11e33c73097962136498cf2361232a64d449962558338d20c52aca694725a1a448a962965b83c91e5784897613f15e5e467b020f69394f11646c1756b10145c408258cf122a589c8ea15e3485b8af1cc6285ba521392f4a592726c5d9421425ccb9)
(k 8 24 0x272061286bc93924649cb129c478ab1232f4a589709131c29cbb05894e4084d8cb314116588539563145e9720bd53c4885e9623c83c8bd11663c2787f2f633aa395330228c3b93f0a75e46388f0f625c2f46589718a558fa04a8fa554a6a9e2c439858a720fac08bd2962ecb705583697a22d732fa48c2bd8f2aa4b41723154f1564b867b0227225ccb1bc03796e58848cb1314478588b72846394d53cd28a7065962c084597a14e5dad60bd21c6584bc5092a9c82ab021dc2dca70a11141cc650871d4244ab053b022ec7f173314604c702546127a234b70f231c538ab1761626292e0c54e43999e2e517))
(br 141
(k 8 22 0x9698e0b727e6896b2f250c2dc4394257c2d5230b51a248c9122e1cc28c9b11aba8c51022e428c5d8c51722145a8b718e528a89320874e4968aa96a61cb58afa2e4fc17c9317649c45c970bcab625ca790d17950c9f82d57949418d270bc96a5b8bcac224ab885a8f254449d4d08b90e9c8b292d1c57514716a244a794322e57ca496127e0e69292909153433d270b51e415e5a8a39229c8438e2c88489790cb1a2968af96a50c4b58f26e53d232c45fc6392d1a25ccbb85b8871dc4989299e24a5a95f24e524a193513509b4e43194716249c2dda324a21cb592d69416a6387629e5344f13928e9f868d4714f33ca19770b729e5acc74dd4b)
(br 150
(br 90
(k 8 21 0xa50948bb2943aa5e5ec3b88b19e19e5180ee6794232c808512a229c498a52bc3441054d15e4044297a17a0d622cc587b0ee499222de8b8938bb2969186782854b2f65b86f0f616e91867b2231a979172a24a44087325450c9383b2a209cd182453f56c458773160b69194f22e5584985098e2ac5395122e4d8578578a52864dc5585b92a1d4408914fc15ea394e48c50c3bb1e2ec3d88b22e0f652c4899e36a284a59432be2ac9191726cb10a30a51743b88b1762445794d22e2acb9)
(k 8 23 0xa50de24c29cb728620429e9797210a3d88b0a72ec18cd11271552865e49faea1dc978cf12e2dc5c95604890e428cf45c21453caaab210abc8b70d14bc4d868ad61223e84f17245cbd0919a24bc25d1719e2dc6b06594d092a794307d5ac2e4a714f4e4b1057d4f1362d648cd11a351c4285d25e1023e8cf2445c8679622dd4b08106b22e25c8511663828638917254348a726a55422c4a9432aa4d434aea15e3a88113612a508388b12446382e8af33c52c7d0438ca5c855848a5ec485c8ab2964284587d1424bc15e28447891514710af214bd1b422c1a94d12e0955d42e49115925e5585d29a6885099e214a3))
(k 8 23 0xa112f1225c8c51622dc2b24f4e5a8a558244ab2ec0538f2ad8ab2840ee5398b27a5449f89b12e4288b0a12c429cbb169314518c72469c8302428b151595048ab65145d8ab344564588c48ac923345390919a2c08acad21841a22649ea725b86d2f42c42c42c49127a314244cf4e4b1a4a1562caa792f2924954b0a50408d11ac808570ce1dc50c3b11ea58b91221ec918a59162ec4d8a58528b928c538cf0d219e9b89b9625342948b04594a5e95611e2bc509b30d12d2584ba95110250c5249b54c919632960b75243d84b1062443e8450d652cb198e2eca698f4bcb5))))
(br 139
(br 144
(k 7 24 0x1762cc12e658308a79392543d8ab28a5b8bb136508a2895114408650bd1763a80dc9109e1769f8a10e214e3e89b0ba19c67830a7226e9789f12e12e1cc4f96e1d4b10cb12e9885097311626c678a717619c228751221c49d89513e3c85b9721960b727e58a721cc3026591b0fe33c488ba27ea692f05d53f0ba2043d9a13264bccb19ec18750bf2ec948b92d432c678c713e62927)
(br 150
(k 7 21 0x2c42fc950ea31e5a9492b20ea18439a9a19e0e61845e4bf32cb79272444eca9963256122ac96f4dc17e4ec67a365d446d472e65bca489f24e58c9f95329e565830ba9962dc2a9a5292614b186116325494a7212e13f32cbf24e5bcc18b34642b2a691b27242846c46cb9ae26c42fc9115f60c33c9b1564a4a993b1969b85bb222526893324e2ed2f)
(br 95
(k 8 33 0x1430b51490d6234a794a272589252d65a428e4c966434aaa364642c493af22be49c7127a24e959221224583eac22dc2444c84a8939732643f96921a4dcbe95927a9c89f03b962498c59554fc53d7107b25c4344c92527a4ad2f0bd2dc7904393b524b094d16e554a79292f22353111b13c122529760c726218ec19294e45d84f32c162096528bb24e0c4244b30ba104288692c21c42c4792621dc6788d09125c1dca70794a42d4b746c46d2b0b15e49e9631cc16a2643487116e8da0207503712e3065a96231431cb32f28d9630934fc46c710b52dc4f8aa0fa2646589f09e6048101ec93922a284f2c227c4b8b7262204388da093244529310e225cb9)
(br 54
(k 5 13 0x1ac2ca4899e1c44a8539962ec1c49f0588b92449708512549d3d09911b25c790ab0cb2c4871451492e4b7)
(br 90
(k 7 22 0xb70d124e60c598c71f40d64bd332f65dc9593b0b72ec5994f0b133c39942162488930a486b2ea5342e84999e29a5b8952522529f8c529e97880a8a2d207d0e6b994328e594a49752dcb146c4584285ea36928419271161d4628771622cc558cf264052a369c9292de1cc93a5e2c4558770de1624a8bb26c2ec978b127c49cb9)
(k 8 22 0x12e19e25e939221712449b90128e9f89f12f2dc94895a7a2ca24427a5b8d61224b91b09949ca386592a2c4214bd4cc26697ade11b2c5810b10cb11b244b7a5e53c9e89f60c1ec4c8af89709e4fc9b98332c32c4fa5e097a364887315667848851c9127cbd12f0d66389789524c4c449ca4a7a5b8309a12624a42dcb126e60c3b8930b133c2cc9b0b1344638528b116e2453d0b70be1bca38952762ec4998112f27c6887716233cbd0a5306254a28fa3c85281fca513d33c4f52f2644a89f19662857cb195311b5bd2f28e14a4dcc185f0ce1ec6596225c4f93d21d390c18514912644384894e294658550e24bcb116e2146389f0fe4f52507907527a9c94d25e5dc628d116213912a4f92f18e4882ecafa8a9385e97221c9285ba9224d59))))))
(br 150
(k 6 31 0xa38ba96e5a92310221c5eca746c29cb32a628ed185394619eca8579262ac53c578b12f41f52b0b7242a688b11b3444f933093a3663857ad628e242a7a9609396a8d8690e253cbf40446ccb0bf4fc9c92f)
(br 149
(k 6 26 0x808ca8514cf4349895526a5794730e6046896b12729c5fa360cf2dd4d11b19e10133c9885aabe54ca3aea5ac6893d2b2b28a2a6e102285210a3a36a488099623692867a664bc9d919)
(br 155
(k 5 17 0x2640fa264589212d45399e48c2645a96e8d85ba4e10aa689097a22c2d4d111b4cd01)
(br 95
(k 6 19 0x2021ec588cb27228c2d4b70e213b49c4b9320af2d54746c29c5ba4227c1322c4b514e1c49092533c514ba88718e23c518bd2d2236489712625ac6288da9e49494a5e1228c8b9)
(k 8 28 0x52d23061c588d11752ee60cc38d12f51b0874950d2d24e4ac93d29a54ca38991569385e840849d0d18e5a847a92285230cb1ec31c931890d11628d89318aa285085a8f2b480de24c5aa9e528c526a4fc688519625ac5f47b4e4232a495628e4fa5e25c13324a28c9f9594347d0d229c63897a725e4949311621b4408990c223226646d511424e45188d89390632c4c89f126588988c2594b19292d41c42849c90a2c42a9791324a4988d10c21b48714551c5c93d2dc4e42845ba9e61c21cb113659416aa7aa226aa28588da2625a5950b560cbc92533c90843842a4e0b52bc538870c78b70b52bd273224a453d4b181484484b333c4853114b09b24e5a98e16eb5863a4624e31c5996b1962dc518990d21c45097a09192a9394b27616a2f25999e1f44b83c94e16ab594d10e0732d5210e2205511753451b09194b24e639454cd01)))))))
(br 99
(br 141
(br 128
(br 90
(k 7 23 0x1362dc29449a5a45c52c5b86f22e09916e52d2f05e174a397926e58d270b69614bc93524292978979261bccf12f16e0b34bc968344a79754bca510208a3da4e51d6712359424c2dc6b32c2dc9696129649cbd0428f61365b93f22e16e6588f2ca2ce5e85f2ec0f25b8bb16d2844094b4841ac970891222964c8cb1262b45797e09b2dc3c96728e524af8cf15a2644b96512249d43)
(k 8 26 0x3e85da6614a694c996d2d62844994b2f52f17e28c2fc8b096a4651c5189329c4b851a8615a1365399e19519e14a53a866d80de528891460fc3290a5346784290e2da508bd2dc05e87b4bc21d7932a5f42958f1bc4b8448a12dc1bc5b8f226c9b87d2960911425249f9610ea4a5675944585297ea78cf1469385b4214afa8a5ac9994a1b4518cb136284678b717a4c80b357c5f9752ee58c4998f2945ba5e8b85b8751462bcb682f4bcaaa2cc969892d653c538af08a52c429422aa21cbb1432da122bc95a10ac28a194f5142046504d90a60ca688731e36c678af12e52c9687928a2055148424e2652f0f2122678bb0ea2dcd1))
(br 131
(k 8 31 0x2f4a784947919e308910604a10de20c3496d11a1e4b497d45ca893516a13967445891302578d2a5a306a58bb12e16e6583c85ea9e9183f92315e53a4206126c810930f24d53b0cf1392962052528c2dc2dca30c65ac3a87b10248c4691734429c8b94f14664c45c9716a2ecb912516b29e494791a245c408519224c857cb50b54eca78a714b494688910f65e43791729418c4b83f86729c6589395a252b58931452342452113f4d42b4cf0a727e0fcbf96b1264d4678cb284244a313f0a51424e54f2dc2d4c50a70fa4789d965494db)
(br 150
(k 3 4 0x12112125c42927)
(br 147
(k 6 22 0x5294b11e2a2a48cf2ea1444bca697a0a2b28b71a12849d99112f344264489693222dd9514f2be9c89cb02292514a69471a25d4c096516e2f5174342946d8c522e5945f886b222dc5c8d149440937)
(k 8 25 0x30e5ac9294f050a72d089c8b718a6d98f2ca0a110e9c8db6dc295931452ec4ed4b2f218a2665d54512650d5151c9885ad3928a494a79790de48d3f05192268851c912fc26c3129ca9e654b584e55f4cc4689c96e684695312f23449aa5e1261e4a185096e2866d85b98a14a15e6daa22fc1f44885b97a3d83089d8854bc4b8b72f23144493225e6796a15f5c4c88932da2f46896126215a2845da422920c22f4b5abe5ecb189927e2dca694f28e17aa18d12ea0cf485334e44dc97a7627e4ec970b51025f89c92512e234ba85ba8a5e4438da16ab285089f96e16e678b309b29c409692be3444c8a50dac084693921a1911fcc097513b2f24c45f94d17653c408b5485431392625d465abe26e2929c98f3425e4908cf1269797b24517)))))
(br 147
(br 131
(k 8 26 0x5382043d8ad4b4b08a793b544db0db0db5445799e0ad29c29ca513c62867945142468c0a4214e5145286d25a5e82142f5211f4568bb14a4f4b70d61022e4a6852aa21041ec75175184b08a692213628896a4616e36c4b54d0de54c918510ea142489614bc2951f12d09736d3b06b2f436c4599e142584489510a21d44593b24640467a961421ac4b8ad172544408c099e52d2104d96e5796a1222e45a4812b24f5250409b65444791f2be1d45792117a2dc679460832d425c9126436c9e858d2d5a4405492b22f42922aac20db4b4971891442d525053a5a4044c90216ac084bd6354458c9285a99e36c5192217a908f22921b6969812a23225855b2864849193b4e42dc9d88b12e52c5c8750792642d48114b48c4bca511a2ecd1)
(k 8 23 0x2929794b5144bd192762c6b48689492c260445a9a59c584bf10d2be9c84cd3931e4ed3d045cb54bd2d26e2724b42dd430f62fd1f12d28c25e2f4b527628c868cf0a35fcc48bca9a25e2f451aea29c6293528a1a29c94f5442869c95a0874b45b8990d6056a5a2665e85e92263c438a489a96730a5d52d10d2bc99a9e1225385a9a20792d4990969a2a5a46978a4ad233c4bd451468085f84090a47c9e84893b514688a326e52c57a4a04cd2329e5e92926a584a2a020a2a02508bb10abe9371164e49e94d29628c9da4214f47c9289714e5849792115a4b4db))
(br 157
(k 2 2 0x9b92d)
(br 131
(k 8 23 0x10a4f85b86d8919711894bc9b16e2252d2d42d46dcb71424bcbb9534a43189481cad6144918751222843195e0af2d53505090a0ad1464d84d9726d95315e53856cb51226788d0cf1724bc3e92312e2045b98a06f0cf32a614ac9452aaa58b790a3565a4bb29a2dc20d290b925d2d11a3154f04a44092e4bc36c9b26a5a85117628c5786293e48c3185a95a15a2849106116a5399605a9424d8b72da136568b911a16e6595345c3124d82841093610452cb71761e41ad392d4468a593953c45d590b72141f5230b719612c4888d0f60c2b592310a142ba8bb67c184c508d18a1225089b22c244ad08b2d62723e8851bc0c24d88d29c45c5697228cbd)
(k 8 30 0x554bd04f88f16e42a860604bd2844489717e245551662a829ccb5f43285ead21d413608926c852dc142498b312e398bf0ba1ec538911161e43a8810bd27c3f85b8bd23c6796a0a78cb11e4fcc1a86684b485da5e224b52b24c42496f18116aa689491a1d49eada19d21426ccb16a5683129b96e9684d9330f2204c487d04c43ca5e4285d2d43a85e95a2de43856a6e25eb0a4612f5b4af02dc65a8e5e88710217a56aa216a196508a297a4f5390ad16e9a832d3713e1e45982f427b024cc659832841365ea5e6289e92f08550c4b8bb16a5c8a3)))))
(br 131
(k 8 26 0x9092d29291969272284bd53cb593b12129c5b96705b95e16e3c87b3440832f4538972422789c9968b85e8af2145185888b17c5c81e4870a65a44593b0f62e4409511466284948b97a17c538b12a228a658a32942dc17ca52d429e21cb594b16e114bd1174942986114e1cc578579a228c4691e14e45cc185e94b484518b12762e4578d14fc10a2b450a9e1465a81fd4f12e5dcb592929a67c9a96328e4ec41846a7e538770872dc29c29ca105c94e268c50ee27829c9127e6888f14f494db)
(k 8 30 0x14f0951b62c4b50852449485eabe2469685a95a16e478b9a7214e9d84284b4a887128a524348d625a284d12dc4088d12216a5684045296e658808af2c41bcb305296e2d44ed2726a6d82025a96e478344b729e2cc478af0bd1e46d8912664d5391510855152b09b0a75449ca6297824e8096e4ec6888f1ec5bc2bd2f0da23c214538a324a5e8b121c1462c50d16e4b8938b73141bc9a93903b8b32944b8951162343492514e2b45794325693848a7e16a2b49294310e4b4db0e2314bf0a110e16e5e8610cb5142dcb511625c589434845c82441a416a2cc4a90d272939431eca51965f86114224e368630bf234234bd13617a4285fa420bf25a5888d23c23cd118a090aea514c0895674c797d06cd2128e4cc9c95f26c4b89532c2f463d2f21c214409912aa2d56505392b4bc5ea920a6996484b52c42143c858a42b4826c43a624852d2dc4842c52d2e517)))))))
(br 147
(br 82
(br 133
(br 111
(k 7 25 0xafac6064a397e2ac504b70bf74cb29bd0cf97e969072ae26c9d8d908717e2244589112a568850ad262b080831dd312fc9d88508222c4d9726142820ea9895a1a4869850fa13c3b8b70762a4558951224ac810d90f222c4a8ab1224aca10b91225880ea4c8892ca5f88f10a2045889113655c948ab276284b5)
(br 108
(k 8 36 0x9786f2b4ad89b26e5849a863a364c4a784bcc74943e91715224a26423c4392d3444c4790839a24d43c856a4a4181cd2545cb728a09941c21c4b4d134e274514a912d57d2f30e2824bc68a3625e9893b29e2825e88522e1e50112520e46c3e91713a24a968831d428a1532b4a289d4948b88d917404c729e23615a92863a026892209696d2624d52f28a6e43c95d2be638518be40c3793b23e53c8ba8e20e12d2c62044d91711e274a99491172b6a3856a76929233365449f93731a1368388b96e1f4c71172a4a2863a6a26a34501106ac89290115a2742795625423eb18d10de2ccac91725e26a8096a16e58812f0be40c910821f5251251d4870ae13c379172a24fc5a8b128a4a49a94f1252dc285312362ac9b9a6099159494a287d31c5488ba0220c588951564b8564b71461468d97f12531c9793720e6286284947f28c9893f12a47d2b)
(br 149
(k 5 13 0xac8b134c5f90d0a297e5186998a9287f27e47c3d8ad)
(br 129
(k 7 29 0x1774d44bc989172ee0fe132988de282388ad96625a9a8a789918c26a97afe15f1324b4b19529e8979773222249a92d2d2438c895625d0108f27ac482d5754941fd5d0912b4bf10a55c6888b9312d2564a28a48a894514527aaf87d2c697897a2e56501131594a993b1454dcad848a3e18d27a488d149423ca291f0ea57456aae1414045aa6a6389288d98e5145889917e2b44b94e1512b4b918a09917e9293525a5d4ab9a623634eb995f2b647d47)
(br 99
(br 128
(k 8 33 0x14513a2f45149e8a15041528da5a21a5f88b0f221a244b98a12b28b8a706b252344ca87917a45c4c96f27e4349a9592d40a48ba479510fa4fc5f87909b29d2d0b51eca39592624d45b8712c22525488713526455c2dd492b20c62ae4c8712b221cb0b2aa28688992c221c5b90d1344d4688d21351325a9420910ba2245f94b2be2752d161515410869491421c443a5a29cbd16917e56cb98bd2ea4a498a2e14e2dc8b8a91512643ca7a0d14b45e89928d2f0b52b65442154b28a4d4274991a229cac853a7a1e50702688b2443a9611322f45093126a45c10e96aae504ad)
(br 91
(k 2 2 0x21cd1)
(br 176
(k 1 1 0x75)
(br 150
(k 8 24 0x1ec911634c4292c095f2ca5144c4db49451d171635a42b56725217f11e0e4911721e43a86657f2046dab232a13122cad5442fc8b847a4a2feacb424f405351cc597323e488b50f22a4a598d2c6c88544569229783a8af86f22e574538ad05f94b25ea3a3606946ca8ac648a822c614b2b48b92f46c4bd4728415a5445391717a43451cb510a4889e9424dd5708b0af90a2446453b1525152506f4a45e87d28c1222844786925e634ad14e2e4d094108a14c3e89d16a2a50708513114146c9134227447836c5e8892ba6452551c148452a24dc8387d1c40fe928710de0b3244ab9692f222ca890a2842c8b913629c9f858d3d4bc4482b52f23c18d0712f2d44bd290b5274d1)
(k 7 22 0x2625f8f621428a868a283b96a2f43c8590b6214244d393b52c5243aa5e1026da4a292b4a8e10a28a46c4695d51c2b8db163264b490d2a49b82c6929229e828a5f8b306113254922262428d10b6518504b496a9a84bd315444bcad12515a83929)))))
(k 7 19 0x968b194612d28a45d2f2444b85baae16e1064bd1716223c628ab16628c51c22e9692229cbf49414e2fc308a11062152d25253c750a34349b85e8b72ae8384bcb708e13c5388b14641c478838ea18c2fc989470e622cbd08f4ec55897a5228eab883a1a4dcb5))))))
(br 139
(br 114
(k 7 28 0x14113217e548892f44e89727656c458539360592f4ab05ba725048198d5b4364610851162244b92b322568a0a8a2045081bcb72ec488b104c96146cce9592d40ab23ca1a7a1f4d09911622d494a5e1a12f55d13d4b42065f86b2de214978ab4c450cb908525e184409312065ecba8bb28a24519)
(br 99
(br 95
(k 7 16 0x21d4346c913221cc81846c5e52525e40c8c92256c8f07516c33e8d90317225ab1a620d2236a39020870e23dac21391d4630319391a45487110e13223cb082f232604bc9310e24fcba95b2f5010692ec09ca764387b2441c561103404ad)
(br 151
(k 8 30 0xbd4053930a5e4ab9610b094914f2dc428b3404489851a15d4ca8bd17f434c79770afa72b48b4af2202a0835aaea284897f5745b47515758c96827e2653d404ba83dabe5749692556ca98ad868a5a568214808b6514af8808b19334349ea722a49b04e93f2c646d7312d2c692848a862720f9194ec5bc569d714237a5989b14e06e8d837a760f65c82e81a8de4345983c94e4642852d21410a5bcad07f284628371721429d8628e215a598b50b726c26246c6f2324b4a088116e3d88214906f57c505252de4fc5251b276bf93121a1cc4d8d65d85853926254c8c92535650cd3)
(k 8 22 0xbb49481b464ccb9881a9e6ac2dd490635fc2ec9b1535142dd191634340febf94750c1762844890a68c5c96f09b5cc2392331a58d5b1254ec50c5ba7e15f4b48f068a4a24a34c508ad50c50c750d1262514548d313a819330ad1435d4928b714f4c440d732de23c50c9d0634fc688d30d14b539050cbb1329c98b2de6dcc797311e1454e54710e6aca799b23256d2301e4ad12251ca2a4a9da7a07950c26653c85132a282841e4854f44fd490bb2445994f09921c478d94e42cca913d13640c9d15f141514b28bd2e648d610bd22cb18a193f56c5a891a1a8091b)))
(br 108
(k 8 28 0x2cc418ab28a25e9682b0bd0e43d9472024ac4b53d0834fc3189d0aa234548b50d617a4a818d2f12e20cab8978a91fc4bc4b8f6184808351022844a8a292f46c214b302c95a359760b310e2744a9a22d43591e09f95a3186b0aa2a44e92f0f61cc8d8b32c41cc214b30ca4fca08a11a2234408890fa1d49588316a14eac86b12a1ec278a91564b45e8b134c6282144395653ca99430d3174bd89d2b625a3c88f27e24ab1869a8e08d2566895a2628d829ea2841a566988f0f6588558d3236978ab84c55949458d290438c29c92d1430d64e4a1092a5a4e4a193f5041bd1b092ac66ac4c59907f4fc9e8810b52ac999390b50de6991b25a9783788d13f20c4bc811251dc549625d84f49f97d2925d91b13d61c4c843a7220cb992315627a4fc5b2f22cc2d443a8258c4e8bd404b7)
(br 86
(k 5 15 0xde8d97e2c4c89612024a42cd250924cc458b719120255c2987b07e5845e9331163c8a1)
(br 71
(k 5 19 0x23627660c8094f2622ac9e8a1266214538d14e4ad9470f622c6289b)
(br 141
(k 8 38 0x134154389791663b8812622a49110e152248b933e0239672cc910de4a4398610fe194b08b9102224d28832d42297e29c1c43f2065d89509115213c2f86f31e1c4438f222c2d8851ec4d8a10952dc4bc29c818a14c4a09430ea1765a90128e4ac4a925116244bd09684d2ec2787306e2d44d88b17216c508a72c44e8248b282858317e9c898a520e24e83d9625054525a16e2fd2505f8a74e44d8b32d42fd571251622dd470851d410eb38b12ae17ca09b312a67d2b05983090e3062f90313a2147b0961412fc5987921a59c712de4fc978630ae29c5092b244d30a38b54942f87f2c626c538a12d205957534c34d4933e4bc5055f2c65b4a79612fc9589b14229cb7a7216e028a69b7e67cb69855f4958b32ae53cb993b2feb28812b65e49197e58d6712a4a48090d2642dcd1)
(br 63
(k 4 13 0x4195d0ea2543c87b11626c5c8bd14e4c8d1)
(br 83
(k 6 22 0x25a10a4096e17e3482c89696e2fd2f14f344588a12062869d89514f09ca765f8b1a5e2549912f256998a285aa725584c936699010b3102344968ab0be0b25d8b509e254318b12442ec9711616a5e87b)
(k 8 41 0x4ecbf0a1a4a25c9884b4a28a393125a5ea56204cf96e5bc818a104f21404d4acbf96314240d6957c4953f0874bc0e2256a097e204688a118a2f4588bb0e62ccb793f21a13c9685f4ec2648b1366982769c94f0be2ec04d54cbc9292824f44b906524cf98f2de5fc4355f2c65cca194f13112cc1923142214b70ea698b30bf1cc4584f2b6ab85b842a562a45d901106558265255ec2ac2a45f4cc0b31062043c97e4fc4e85f2b62143988b1a24c9220bf34ca192f16622cb50b51762b820c2ec28a42a564b44a88113d20cb734c274b104388d34c2fc9912a2244d8751165ec5a8b616e4bc5da6628410e699a240425c910993146f04bc911422a44090309e67cc792d2de57ca789b156698b708716a25cbb0b72742fcc50be404958f609d8972fcad8b32ba1cca387b11626c5c8d126477)))))))))
(br 131
(br 114
(k 6 23 0x2c225ac083115a2844ec508bb3024b423c97a8a48c185414e4296578852762a45588914215a48853916282bc8ba96a54c5da020892bc9788f1763897a644409511624d42c22acb5143514db)
(br 128
(k 8 25 0x12d1392ec0ee9e83d98e2f45788f29c25eca8fa1bc16e5daf60f24c8a188751425abc93d2062ed5b1b916e11e2bcbd2529981ec4b48910207e4289d2a21e43a8af31c6c9612f6264b296a2b218e979a212d31cc09192ea4ccac85712e5145a8a3176a589e91617a57cab1390bb25a264b096d3642f5950bb206b297b27e25a40d450ee1329188193625c55a761b229659c429872f22743c9290be2d4bb14631d1b05b98e264558b513b40d530a493329628c9d1522b43a9652ae28431c5495e09e174b089715e29c5d9371465a851a5221c5593b4d44ecb1)
(br 156
(br 111
(k 4 7 0x2c216248c3789d27e54cd9)
(br 105
(k 8 30 0x1b2514c092516a50c5185b9a225ca08b22bec585184bc1d8730f61743c8a12c62c96a292438b98c625ca7ace2ce9e89515206f0be23c358b612c3d84796a2a4bd0d28d92fe57cb196e1bc830af12f15929e4bc5a9372ac4185f2f462c6327a25c539220b2628629621a2574a78b514613ca0a3603c8de28c5bab662c9e88f0ae57c56c7b12225c2586b2826385588722c21c478c712e4d8d18308af59cbb0bd3364f45d8c52a258c458b118326cc594323656d030ab17562c3649527a1a22aca997d28261c81a5e4dd3f)
(br 129
(k 7 20 0x1464ec68854a5e2743c95108f23e1bcb998e25428a979b217a2ad3d12f2c49a86398a4dc31c970bb152514b295b27a22c1525d96a29ca18ae8b547c9b98718a494588d136c2acac97b1162ec2ce5ea764ccad9372a247c3e8a11623149e97d26a31caf)
(k 8 24 0x2d4a0812e949b64d4452464fc3886d9524ec4e8910a93142f44595f06f53c9a9830fa0f25385b8c217aa993b16a50423c488a11761fc2b43f94e2e69a93d2fa26c918b19a50f62a44e95116324438a5a0f25ea5e2a2264488a88990bd4cc8f8f65844594632227a5ba4a0428fe5089ba8226456ca7aae524504afa7615f574b194f4bc574a085096e8f89795f48c1c4a0a4a6d98e0fe29c519670428fe2f90e276244c097b2c2544be897a466bc9b93d1162a48d83192a21caf0630fe58c4bca33442dcb105d95e4f4c389b0f657c9684394525ea0857b0218e5085d84c95e918264915445885896a2b69b89d12307d33e5445094310a2744791f25e9d87f12331c9289716a6893f12346c58c2ec610593443452509690e5085da8a0aa9e8b3a3617626cb10594dc4e96e6c8ab))))
(br 111
(k 4 10 0xb38af18e1e45886f2a62d4558b9)
(br 93
(br 191
(k 7 24 0x16331cdb98f1062745093315e06396a9693321a4d4078434c72a431c5052d4941848718a5b847d2516a20c1785330e4cc4948715e9d863ade0614b5230c715e2dca701dd2521c53a3618a25e2dc4947f31c5785ba3e59c91ab218e2f44bd5f40c14e3189296e698a5a7e1a62148b18509aa3e548a290a1524ec9113a4f44d50314e4fc24450ab22b2868a08b12369289d8afa06979b61a625c4387716e1fc8f8a30a736cab)
(br 198
(k 8 28 0x1292a48181414bc6b1720d4c08c2bc94f08e2968f95116259c9185498a2529988b14e244508a29291611422c52f43418e9295112e2bc869231833642993f14e46d3b046cb54a4a093f07b25e928a71226d821c5ba4a2c2ae8bd29e36d6f05e4851b216ec494e5d4a083f95a28c3882762c86ca5ebca4a12f57c494db15e48ca892921a4ec6b01428d9b6a0a3e24a589670410ea1e4518911412842dcbd2762c44bd292d52d141246494a58b514636c1853b092a0659c3b8b51b628c94a5e47c3f9560ad0c722c6ca5a504b087126657559)
(k 8 23 0x96a9653c48c590638be2366d92326640c56a8217957c910db50c4b5670db07f48c7121a1b62524292328436ca78a0a52c78698d915a40c5388b2bc1b68187f2ac23640d4118e18ec09672862853b10d15e36cb107f14b684504b713628c9493b0b72f44183f8f62ac6285f10e0a74b42452510a6c850d0334c4ccb11032bd2f09d0d90d94b46295923217a9289d2dc18e9794e07931c970ea2a281856453abe61cd798f14250c8196712e9d89695e0d94b4574a89194bc4e92921c29c5787f46c45831d412864f4818508ea0feac862a4a5dc4a58f0a74bc18a29c5f04e5dcc79af10e9d81f93a6d8a792f43424a439a6b18638d92925649285a88c94e34d5f29e22c81853a76434578bd4fc4ec46c2824a52d31cd2b364cc61d5d02754117a4a49d87b66cb514327abb8b108b5442d50312d2ad1f)))
(k 8 35 0x29c9131c1062b45387f31697ac604898e1fd2f246bf89b2960f24589705188f0fa638f62468d861044a7643859cb72464bc9f8568c70c74bc4789b06146b344348770ea1fc3c8c716e1f4d08611365ea5a0a3106244a5a825853d03b12f4b447d592c21222b5790fa92831cad0a32447b3642bc244ac94114148cad11617a8d8615d4048d3b1bc4591b2ca52c948d12b44a88714696aa227a4e82dcbd2a431c6896a2ac252494a08712fe264ad15620c5b8a936c25ab19621024bc9291f206344b904c98e34519097a96674508972ae4cc948a70de24420c9f8b610e4d88b3166984ed2f1b61325aa1a4d462945))))))
(br 111
(k 2 2 0x2bd23)
(br 108
(k 7 32 0x4889b053941514bb0a614e47a021d45053b0fa27253d6512d2d4a38a094609797648d452c65953113225e654a193b3121d4428992c225ea094f26268848d433945885da961ca9b92b1a647c6280ba5152f1832be5245154b504515310f28093b10150c5153723e63a36051a36638d12c254c4b8af16e48d352ba2ac94925)
(br 129
(br 141
(k 8 38 0x2020bd53cab97d0bb12d524cf8ad2c61f49c96731e5f55f13216ac188d2ee5944bd4731cad92b2ba50c51d1919512f2f4a723e25e4a8504c71524eca29672861f4c38a71062829b92f36c27e1f4db1524044a8af25c59c9692f2e42e6809390db3065cd5d19b28c8c92d2ca61c9b8974c45885d92f39451c33625cbb0fa264db2764ac9ba6a06394f4e4870a72ec25547162698c50b113927660cb795728e58c5695d4bc4b54112a688ae9690ea2ecaf92d097891574c39372be2a4bc92d12d504871015944e4b509946421d350978c7264549190fa1cc5d92d36c1cca31ca5f80832654123e6d82bcdb28c4788515a0bf60c9113b5fc1ecb11a24ad25)
(k 7 33 0xab8751412a24fc389764051926a24aa988706255851a7218c3c8e529e5f8971a62d46885d16331c2985589e9414e4af15a0a097e122568b51723145d97f47c4e4852a60e22b45d885494b193b12e394db09c9b6a3821c5c8a328e1f42ed3312a284588b50ee61cb98b32568f93b0de0ea6288b13620c50c970db53c3f8d31563d84294e05797f2aeafa3e4d44e8d318a31c7288fa8e4792f))
(br 105
(k 8 36 0xaead2a3a36514b28953222c4b39590bb2dc2bc41a1a4dc9e9330b75d42bd53016657a8e1cd1926653c1d8832feab94311626c1d42dc215230ba4ccab88d90e2651929c46c7b0af28c1bc21c8f31c51d2b0bd14526a2f4c094325ac19514e451c9706f15e9284e4a299b2fe594a8a3656c9a92913622cc89332b2494a595357c02ccbd21cca8a712e60c398b51464a42ccb39231bd1946c17a598c730e2dca08f62ecc6863052d472becd87b27e4184bc7b4e4bf00f65f8712ae244478c726a5fcb297932a86843a8e0c751d251252646894146c9b93d2569d8868952acb18e5)
(br 85
(k 3 4 0x12d3948090d)
(br 86
(k 5 17 0x2f425e29cc728e394948b70ea18e3c85e87b14e52c5190a1ac9d8b34b43946391629668899)
(br 114
(k 6 22 0x2f2404a896d29e4ac9b9750a1a32a08a891b11b29e57d4128a5649f93717e54d650bdac2438af1454f414e3125f92f2825751b10a9685ea3e2be9885ea760e25c83fa7225a6d935)
(br 95
(k 8 32 0x16720229c4395d2820a71ed7526e2023893513a4e44785d94f1526dccd97f28a18e8687d14e232ae93913a918809322f459ca48992822f4949352a25749c90158c9580712ec91a3253c80834932cf8a319f2f44ba8e11ea58132439224d4228489764b42f26396a1f49f92b14e0f63c89d04654731c8687913a18e5a8991ac2d4830a2a765749a88f2be4b8a089e1763f87307728c21d2560c2ec504638992d45487113a4ecdb1312022da3654c2ec1d4202b0a1a4a4989512ba58c51c988a72828c9351014e40a65a86f14e53c4344d2ec9fa36132a585194125a5d44c95d1061629c87311e16d3b0aea324349c94528654c9d93d2961ccbd07b1761f4399b64952f05e90d1764c496a3628c929772a68f81344487f46c5184c91e4944651f0fa29c36cb51064acaf119132318b7)
(br 98
(k 5 15 0xaf10d1844351f25e48c509292ec4588c8de24a4187d1322623a88f)
(br 92
(k 5 19 0x2131c948604c72144b94b0ba23e5195111f274388b70ea2c51b1323445e92b)
(br 71
(k 7 32 0x9c90e0acc887b0afa1a21a919434bcba9592a61a25b8a88b616a4d85142154b21c1741d4c18a894534a4e4b087105d284ba8b357c4a45b0b72bca5894b1e0f6ab85786f21c4c85a89910a5ea3650d2f14128cac897a6a4cca9a0222c28c9ca76296928a591947c4053d)
(br 75
(k 5 24 0xbb0a389f87f15e4c4a085d1621c44c89546421a5d96e1f4db23e1bc43a3628c958d12020fa54953)
(br 99
(br 72
(k 6 17 0x978518f607746c8688ca3e43967043a5e968a1ab24f4b303f8f6358db05a9b618c438d122446c9c90127a538439420871761e43446b14e4ec518730711eca1a5e4f46f14121a56525)
(br 58
(k 6 21 0x404214b52ba968c19012ea4a4b2a728d86d97628ca99591474d4a088da6228ea188da76146284a08d121c9b8a3a4a2368f93d)
(k 8 27 0x214db29648c2ea3653c389330de2840b2a3a7204f2da34523146246ab97514e4cca087b2c25a48c94516a4e4359352a68095927a03da325444d8870ba53c508710a12151b2721329881ec1ec5d86f0e209e4da9e2cc5145783c96a4c8319a21a251a3629e174bc9191a25cc4d95329c4c45794914258d412668082ed0d36c46d352864f52f0284b50c24ccbb0fa5041e8811a217a4c93712d04da9e50421c579121325086b0f28d91908da5e6882744287b2462644d81f02e53c2e8508771fd1b2d453c9c8b559448d4312d4d4a99332b28097f04bd4f4b4ae8449012d563028d1b08d8fa12c3598526a979752f62ed010852ccae93316a5646d94b2a49e96e0b52dca999b28e2f49893d27616a8688b0298b258c999732769c93747c14b5845e9352625051b3225d46893d25e26525)))
(k 7 24 0x2dc791312d40851fc9788329c45853919204928a129e4fc9c9b65043884a8bd2a410a448a940443498925202254509412bc21a5b86f47c2bc9d10d16a2f49107b2c42f494887282404a30969192524d49c89b0c617c408952025392515250ca091f0e228d3b)))))))))))))))))
(br 92
(br 114
(k 8 33 0x4287117e5e9212561ac4d85d28646ca388c86b2dc58883a7613b5849e9592da59ca6933252122a192b232514b292d1625051708b4c44e85692e15a4eca39432362dc4e89726237c53a922641321645b9512c265c958ad1161aca69532f4a393b1624c49495e286598a105ea328f88d95940c40cbb10728a2d45394d28646c3785f27e284589b60ab14341ca894b206504bd0992dc2c8b10992cc4191b1424c44ea5e20e47c388a112245c998970fe2965b8df1362648108105aa8227e839174945884297a22e9e89f8b729a2045a9971624bc4ba4228454c1b93b28e4bc8ba0620e8f8464b746c5785747d16a4cca7917121514a192f1422c4a689a1b63885b92517a22c439511621c45793d29a54c97997246598a684e8ab0ce839761432364bc4e99727a4cca28b51521dc458bb162495174c4c5)
(br 111
(k 8 26 0x12519e2dc0b707e5843d8ab2153d26225e9481ad0b2a6928328a716e2ac871315f42dca358c4c5470912c40d22649d8458a347c54a161dc598af1429a89ea4631a90813a3f89b13566cb995f20e50c9884f10629c458a32b49792328e284c7047cd1594c28b12ea2dc838b518e8c82bd195145949a92527a23e289432962cc57a562562bc10e838b728a4d4cf19c2464d49286523e174429a22d4bb0265351564dc48a624b4af98511a644b284951f2c4a29211312d44b52f0ce5845d8af24655cbf)
(br 129
(br 131
(k 7 25 0x36ca73062bc4b8a306d87b2be6790e15a978c528a047d2557c5a95128a28421da718a50cc393f25e6d8a712e2bcbb0a30874bc588af18a4fc46a761452be6dafe159174bd0db26414e264a993b36c59c8fabe4fc578bd19e8c84ec4b445ab229c97943142314bb19e2bcab0ab97f47c36ca12764fc5786d98a34ca987d13233d35)
(br 141
(k 7 28 0x135264274538830ce1c44384198e13a9682b4c71ec468a118d2442b4a913b0ad4d57f0c7322284850b50ae98e9aa8e18e2fc9d92d46415a9a9412ae344488c5544db056a5ab38579620109b6af8990fe2bca305a99e9586d88312b4d54503dabe15a578af9022ba4682d4db17411a9297e29ea289734263c292928b14d4b3847cc728c9897624a8b85da5e1464bcbd)
(k 8 34 0x26a9885785a92f2ba4c8485810c663c9682fcb499f31ebc95f25a53c4853123e4bcbf88511a1323d84c94e26c2344c95e6d92b1562f45895a17e8c82b4db3440dc4acd15644ac36cd128c1b68f8cf4fd2513d131265470274ad30657d571362442995914e25a5193b0ae46431855a5e2c4958558c525ebf8225252344648f8f623e5789728e5d84bc5f97d2ca5b49e8871252a48113a4b45895928a51d17055819ea095a2829d855aa66d9174842e8c50c728c5a56505fa42314b28cf2a2588a9a3e51496854d254645e836d2526417e45cbb5646842b4cf4ac33c2b49713234c6292f51d43)))
(br 149
(k 7 26 0x42aca2a44ea2e614999252dc33d4b1ad4f44659716514146c9914d5d416e928991424c44893d42c10a5b94b2765d4859a2236a885f96a16e46ca30b74849f8629252bc29ca3836ca0a3231477142564a993b2422bcbb1254d48f8ad)
(br 105
(k 8 22 0x12229c4bd4716a53d0b12f2a25745a9322cc21c9b07b464a182648545c264a388525c45c670a32ac4bc4287b2ec16229c5094341d230bb0ab48caf86b13251c4d85727628c20c6f2bc244c59652c64ec968672ae4845d94312545cbf04a4830ce4bc629490832149b94327e4c4a391758c5645786710a45c31a4a083216b188128a2a49095911725e5649086328a4893763458d352326780771a285a4a24a9e8a10588fa28490a0e4184950b0854f4a487b1324cc299371ac41c9294926657457a6a22ea29432462b68c89d1565b8232338910ea232968b2a92296428628a72da6752f06329628c5392d2d45d97551ca790b0990bf4b45d91910a28cb4817e8c8cf51d4b4949b93126a41d1b)
(br 139
(k 7 25 0x5688b0851254f52d1434fc2864293a27aa289689d121116678b20852f4968ea2422f496853244494215631661064da5e2845d91b31c16e4ec348772461bc4095911624a9e88720c4e8b315250c3a8673141acb513259c28a6385e8ca1d44e9210ee2dc5a97e2ac514b1)
(br 87
(k 5 18 0x16c16d2541c5f86b11651c4c88728a28e28c568b746c46cc511b16e919350bf2d42645a92536c588ab)
(br 99
(br 131
(k 7 23 0x2b214e264ad12222c4b84e9461321fac62ec9a8a885a8ad07b08528c4d8488ea59c20ca14b44a53d58c2b57f18111f2b5211572340f65aa323149a8484590ee1f46289b49427457c4ea3e25e5692908b2845183d94e24a29c8d0b38f6204a1b061069d9761422444949d264db04292158c858911165e8a7a460fa1b6234ad15226c5093518a264b70af8f648d45)
(k 8 27 0x4b4db2b4c29a31a221462a362a412d47c3b93b26e858752fe284428d12c25a836c51d311414a4bf93d2d258c97a16132464d15349994f097a8e23e6daba1192648d11b2325e8b693d262a286d8ad25e1fc5e9a1232584b495d11b51442c8d1a216a15a5652d27a344ae94523e6793f4942a425d252dc216928cf0a61f4378a716a4a4a289288f95aa68a116e5749994f48409d23ea393f17e29c4952d25e13218cb546c4bd5b2a624a2f49492f4ec51c690b73446793320c28e428bf19e1344e93d27e5149794150c28c8f89894e5444689125e1a4909332ec14b1452fca88a12f25951b0b25d43a94f15a4b49ea8e4d523))
(k 6 22 0x870a759c1b68c96350cbb858a7610a379250d6234164770b52cc48ca10db4c4c78cda6a06f234d118a11924a4fc989292ee4ecae8452fe4d4db1a21bc5aa3e03494e514629b62cd470969b697897)))))))))
(br 87
(br 131
(br 103
(br 157
(k 7 20 0x15a81892ab25249e87912d4348c8639525944a83c92d2b6434b09254e4565010852725d4a593d25a6249290d2e61754512d4a459c1f449461d454e49bab262cdf0c731440c568df2d437c559031065d4639c327a4dca5a6a20637d1b)
(k 8 26 0x24a2b612d5659b1a25044c93505d1ac9e83155b40c5658718b6ac0d15d5532ee5f45893730e4857b00e5835649a94f27a5589ea529c94b18b2962acb504488d1425689b2dc4b49ca3617b5741fc9b24a534d990d25a136c194114b084688969cf56c22ca696a27a9489ca36b18266b997d0adace674ab92d564a092110e4f42ca7258c1f48b17b47c3598b37c26c58d4b0bd4843e92521a1363589518a51456d3926a61c55a5e2b256c56c9983c83a8b7604ae92954c56d350ab1364d43194124ac18a995b0ba61d770ab12c2ac6b4e42ac48b1625aa58bea0629e8d9a60c712a4d92518a544b98b50d637c8191b08b62ca2935156c7869825ab669cd986f1352dc5595912f2b2818cd8a7a065cd7b1773365ed290c728218c9b1592cec783795958c58c8b14146d01))
(br 91
(br 114
(k 5 15 0x6f11a23ca592f09663c52d5312e2c45087310611e558bb)
(br 108
(k 7 21 0x4194b09b16312552c258c253c68d331253441d97b0c625cbb1252728d828cbd07613c3c94b27e0fcb513926658c8d8634a418a5db1e24a0a320c4392f0d69caa612917aa289496a9189914125e808478b514b18c9789293646c5d96d25248cad)
(k 8 26 0x2eead9410850952ed1b2d21764044a51b51448c8daf647c4058f1232ac9f848cd597326e20cd30a3156ad94f12e47cbda660d148d4b14b28a1762faad9730f260c9b94b15b344428adab24a42963b9b748d771b74b49f97b5fc2543c8ad93a5ec58aa61562ec8da4a2726284fc5d8ac8b3976ad94b34c8092518a97859ca986b0772ecc59a62028dac6153694a299b246644a097513a4b4b68254588bd26e48c7732213c9fa02534b192f04b52c52cc718a5a82f44788d16c44816a4a441aa69c8979534ccb194d13f25ea59230bb2f45fc91a02698d599b16ac797b23e315210990853441acb52521329e89297a252908970de21c4a95a1420c24c86f21a1f4ac889146142418951623149b)))
(br 85
(k 8 25 0x16a0fa519a610a5e8a11522443385aa020ad9a69c8a92fe36e3389110a90880a7a5ec2d54b08f63c21cbb03ba4618f48d8b0bb56cb98a327e40cbd94b60c59c9f83792540c34c750d36345e94925a63c4892320252d2f04e98b24619c48a725eca59a109d2ec4c9a225c34c25e264d308f1323a93725a2a44e4870d319cc7881aee1c53520255ca589c97a2459b020281b3656c9f9232a652c62a5e2a456c2bacdaa65049293f15b4cc81a725ec2988b5641332f4bd89d5649a90617f12a5d8670c21b4508a916a25a4953918a4d4564851329d843957282514418a31222ec4a9be0b795d2324f49c98a2a48f0c517645925276284a087d0722441386f1be264e5)
(br 98
(k 5 12 0xbd2462ec5653b31e22c639031213941bc850bb23439535)
(br 154
(k 6 18 0x37c6987d146284979a257418cc72a62d418c48cdf0b507d3449908757448d1b2429c89703798e569030bb234418e5)
(br 114
(k 5 23 0x15d28252ca49372761dc378c612c448ad1765e98f05ea8237c8748c4ec4ca5e12f2f58b2ce47c508b5)
(k 8 27 0x3642c40e46982e93b2f4a7875344ae94105d2a4428df89ba7653c9113914c2f4a712514e56ab2096808a58bb4840965e91a37c4c91b11610116d1c53b0ce214488ad0b631c9e97d24237c69840c9288192510a35a762024e4359365944bd7513b5145152118f2d41392524db36214d30a0b1e638ac90d12c2b26cb425e82c65e8ad564ba9451bebd91b1163786c84b44ed452ecd684e4bb1d4d134e1768089113931c4048532a5d41391f4448710f21d4d90a28891f4d30852a421c59c428c612a4dc16487292464d12421763a92228a26ca49572ea52c8d99d1065e42e94117619c2143bb7e3581ac8707d4048d91e14e0c668a1a2cea984391610121418c7521a594c706ca7a4c97a1391065e86b18e2648688b1be5a8514d91a6544a987d13a2845888b18e4681d4bd025a4a97a2eca8921142235673646f8b52b523)))))))
(br 129
(br 141
(k 8 28 0x26a3c813a4cabe1bc2657512225c548b305f22c5399e53c2c49d8b318e9289d90a02387f1bca332e2444b96a19e268b998a34c28e404989461d49297312e688bb04e868a5a2a42a4991663145a97d11a4643caea2ec2a4b11754ec95056899276ba93517a3184e451c968c0a722d42b56d2c6af87f33c264c70ce1f457c9128a24a468a3a320cf344970c712e53c8c8a911a544a2a6210a10e548912ec28c548912c44c44c53912a5fc9a8b54dcdb0b493518e2541a4990ad2d4488468ea2c4a287d36c5197e28e1ac8f0988a7a5a514be95f2326d8d118a2f56710115d2b49c95f2d24b44a8c526a51d2f)
(k 8 28 0x2d41b62cac997d34e22cad0952d4638c508b2fc2a4bd534bd9632b22ac728b105f9b626e0c099e2384392b1bd5f1061d49f9731663143e8bf18e0cca305fb065eca78b318a338ac97a0951592d43a8853165ccd097d28c28cc526a2f45499b17e55828c3383336620c4b9632e653ccd99ea3a721b65d8a392523c1a25592518a23c9a99b28e18e46afe010e5fb262d428ccf2b4d08bd2b2c68e517651d5313d29e54c9d9310db1354c45d96329ea68ab0be94653c42a024aca286788f9b654c588505a72ac2aca325692829e9c956b988085e8ad4941bc9b1b64ed2f06d9561bc468b126a28c1bcad2ce56c4bd0128e4ac8fafe15636d374844ec564a319e156478db2a68c81b64c436cb52a21f4b1b264ac36c9134e3451f2ba56c14d28ec19412a24ccb19b62cc5e92b2b626c6706895aa98e528a584082a699b31e54ca382ad391a254ca38fa584a290128c1f88f2764bc99))
(br 86
(k 6 23 0x1470d118e5e86390e22d1b2662645a97d043b2a254be96d087594a08992dc46a02564485352564f47294d2a636c9291f)
(br 103
(k 7 28 0x9c84b42b663a9647ca788090ea38671476cc52d2b17525452d7d04e93258831c599a69c813f51ca312aba89594763d0d10118c0c74e4868c512a47d4724a344a092b60c404274b12822568c8a0b063449496e0b121a4643198309fa9a5b92934c1a6a3a961222e96a3365cc2e91918a1ac3a8a3296132698470be9784acd34d416c9c9b68d95914b0c70c725a4c47514740494a1a1465b89795225e4893f0ce4ad6324220c244df)
(br 111
(k 5 20 0x2465f9470bf1471b128e918ea2464a8a9147265190bb4bc9b8851662d4284b71194ac92891a423949c89b)
(br 128
(br 144
(k 5 25 0x55d5d28e61c4aa7262cbd8bb31e58c9595127e52c3a88527a18ea78bf11629ca293b0365234d52f)
(k 8 27 0x25a1892d5492625049ca5e254468b117e1ac2f4d91162ec272978bd04287953c5aa5a5041d55d0bd2b66983caca05ea46274850a4aca5b9850aa22ca08a721c11e5a8a7272504d902aea7847a826385a9392b64dc69b065749496e51cb294b5140f223c638754bcd102dc3ea5a5149b82dc6f0c22757516652c4387514e2be51c9934c9792a1b210a6888f0f251434529112284b294b30627428e698ae16abe8b98a08b2a325b97d26e52c990b51d4a30ae8b52824a4988690fe2a4c193208aa28515952f253d2f25a28a4797e08724628cc887534c3650d234095272364d12622844696d21a594b713a13a3795d2962fcbb0264951190b74a4b534c5757521a16e51d2d12d2522a85a8ea28aca84c97a23c97848cd311e1d4a39a258a364f40d94bcc71764b4588d32a2604bd88b4d417628c2fc8746c4694523228a236869392649e95926a9d84bd612ac264e5))
(br 88
(k 7 31 0xea2f49294b2ae28c358831a622ca98bb25614d07d01f942419a21b22e89d12e23428ea2a4a246a784e90e2724a8959528d9332520ce4c96e56448c1a6959312664bcb72be54caca3224416a8d91e17ab184bc990bb21cbf0d31233649795b27a4dc959594ec61c364952662d48ca3e0990d128c9887d12a51497a1a5584a9b6314908e5)
(br 140
(k 8 28 0x68a36a2a462442dd2d2565d93b17e2746285d24a1d45a8c71320c094104c90e2dcc711a1d45e4bb34e5a494a364c4a8a96564378638ae831d5d2d51b3165ccad89524a5a4949314bc714c4a5a4f5470bb4842446392536c21c2cc990de4ac4589b176274ba8bf1b67288d842892a3631cbd27624a4c82ed1b36cac9211a654d6312b25e28e31cbd28c57c9787297a1c4698d10ce4acab8a316e5585b85a98e28c6da3e03445496e4ecbb0d117a6b46289d3225445e56d12a2343a8910c2a5e4c93b14610e5fa8e16e9582a4bb36d1b2422ad4d)
(br 85
(k 5 16 0xc09122a4469b223e5089112a24a5f851a562649896110a152978db)
(k 8 24 0x18c8f0ab91b1354bc4286b0792d48311b10e2a44e8852ec4a96e4ec51c98a4a18403696e5da3647c48d5910e2366389d3445f846d2511e4881832dcbb14e21caf8bf16a8d8951226d89285f8ce2846885916e1ac2d4db2642d418e4c8db18a3451b1314944951f1d42dc5e8585251a21bcac88d30e5749d9b223c6d9292a64cc989460d234653cae8bb1b628a4389717e1764a8c50a11d45446c91f3562dc4b895264245250c529e515730db4ec2ec628bf2761d46da6a8d98726654d3901466d8bd24410e6da720de5a8c546c21c8311b4949488da6a564a9810e428c524a234ad96d16a8d8519b256498a8eb184bcbd0de1a24e429a53c364d10c2274258c512a4d4488754e52f24a4ec5388d46c4d96334c0de6d8d902ee47cd92dc69a9a61c4588d29e4cd4b0b7262345650d910a28c3486f262a389104b2643a8bf0b71b660c5f8a321c4b5532b24ed2b))))))))))
(br 67
(br 111
(k 8 31 0x14742c2fd411a22844d8a30ad14703b2b4d12822a44e9872be2fcb085f8ad322344a095730e57c9698d32a9883d8ad16459523085254b71472468c82b48f97e5586885ba3e5d8504bf0ad254910951322744889695a09d4c462d412fca595f2764652b08c9762b47502d8bc93d2b24c5352ae2443ba166145b8951313645d89aa46284b29620a6a62a38a11a24f4bf93b2861629584e97518e8c8589192aca4a8a4e47281d84595631cc68632fe1642fc752864b43e88f1060c65387710a2044d8a30ac8752d25043b89142c639a213116219cb7156244408852a49d9391ca4ac244bb2329282b4a393b1462851f4840c74949e88326a16e8f89527628c3a8968b62c50b18d10a63c9d8ce29c458912424e48c99e12305653b2721c4c688559c5385d2f60ec319992462be459762464789caa619cd11321b25187912542c2c56315226c4b4cf10639507)
(br 114
(k 8 26 0x6b1211122c43592316e57c3789904d96e6c9410712a43f8358c21522089c94220e4586c8850f222ca89030b72847d2f498823cd91424ac2848b12526c4687d0bb224494970814643887913229a6048396527a2f49789911e0d945ca98b2a6220d5b13548c1e4bb29628295919145524b70d911e2f49a95224a2144b89912a1422649b2924dc9593527641c3b88b1528d8a7853ca09c32465e4a596e56c9e88b2762a4a124a524db0b72c4c506d9210a12f50725640c9d89daf62b45888b11e8f8479190c245c3d88b2464888d90315618a6d8b72cc1b20ab3659709a284a091927a4a44481f45096e51ca912f20e4884c91e2ecbd0ab1761f49889d1b45892126a51501)
(br 108
(br 91
(br 128
(k 8 29 0xa188682be86a625a49b99521434c8d8bb514515411394f56728e12346c4b88304a17ca395f55c5744d8bb41c344595172ae26d5902651b5145597e07f41ca3098a1a2ca5f9612fe3448394142c4348588f0ca0ca5f88d286284838d14bc4f434c45cbf27a5645850b0f21065d8b313628c68a8a2a84e56728254c8699127a50c979494b425a4dca78d32b22fc4b8a307a514b089d42c379b904a2a41a28588f264d387b15620caf95d14e2ec9ca6a1171044793d14f20d21)
(br 134
(k 7 22 0x10628a51cc387f56c25e45d3929e3151b14747c20c9b1560b145c45d4f15247c538d114341cbb0c51734bd0b039af628e8d85931a5146296910b204bf97e08324a28c978a126a544629292ba9c881136344838adaa6564bf8ab57c28c5d91f15675c3587f25e34c428d117741ca7a96176176a782ed2f1bc3f93518a52caf8bf0b227523)
(br 133
(k 8 31 0x5ec418bf1469285f94b46c565570b356c0ec2641a6548770ba1cc4d1171a63c86fd1717c8358c17c850b113c1062fd471563782365f85915626c4e8a335e9294b10a4d4ab8b32a659c2786e17b17a929175bc20c8f8bf5fc20cd10fe24a9790702641e4bf136988591665fcac89d31a9299508a25e4286909d154505851622844bcac9490b259c5085523e689512da0b2132638a11520b2298a09a2115351174844952d0d141cad03598e1cc3b8b30e2224408b1136284308a910a1f44c8c515613c6990723c2fc47cad20e4bcc6a5229226441d254dc3144943397e28c6395725e62d45)
(k 8 27 0x1392b21f4a38ae8f254c18a3ca6226207f4c4bb25eb1825cc527a9086299515419c1fc3ca86a28ad8ab274176988b1242614c197314f50cb186d28e2fc4c9a602ab062f454899346584b69632e6314a796f1671525d8ad4c51b0ad272564a084d0fa19c448a91026145149e9292d2504ca94f2e658cce9892fe134ac88130a56ca4abe2849794d4b41e4224569762a44b896aa623669856d5d58c2a4468bf1545157f20c1e49694530250c4c4d11661f4408c39620f242820c252a46981e4a18b30fe194bf46c29c9691b162478344968299524787f1544bc558ce0f62acc50b108318a23ca18971a64e4bf2a62149e93205123c90833a724ea4a0de0b21ec5ea7247c3f8ad0929392b44e563344494550973143144285497b14e1e4db92d4943155b29e23c5883face5d89195314c54459cad8b29788d94b2b6344db94312d5ec2ed2f18a63ca9a8a83935))))
(br 94
(k 8 31 0x2b4950fa12a194569322ac5485684c4809632a22b496ace2024a9410a92fc2593b46c6888f0bb51c2b4b112d4f49094e1855958f09095a19d59131139514c794727a48503145202434308791661ec548aa2ca4bc751470699321523e90615a2ec46c7f0bf51c9d92d1a2538589211a2478ab08512d2b55913613219c69922206c787549411723654a8e6288b8a2811a4a4c8552b22ec378591252144685691e1d446cc508d4841fc9b0a943424a3144d96746c3286f0f21d4428c21328084c9011f4c7047a16404a1847a42344378ab2721fc25e5390b46ca316318e6544286398a50c9c89296228c5586f1762b251d031a28f85d84349da4a11a6887d5644c85912f1bc5648306f24434d010c514e9185393b12c4a469aa61596649688fac648c628f20de0f24955913259458d7d2b459d1b0a342d07)
(br 131
(k 5 26 0xee0632ec4e52f1226889d2a61fc508d30fa5944685d2fa53c85923136404ae94110a2a4628a7)
(br 98
(k 5 26 0xba48c258c707d246434358811661744a94345ca90f24f4978730fe4c89d2422844d88d0ea214518bb)
(br 93
(k 6 30 0x29a55ccc9431a65897d03758ca2a2e15ab28bea36156389350ce47c2e855a1a48c3d85888a25c0f65891a404bf1a210d344a70a7214518c7)
(br 141
(k 7 22 0xa58569661fcc184ca5e15246863a2e1d44a96f23e0ad31c8f03d88345cd090d045d0d286a39620b15f4a08ce2c68187f05d1ac398338d3152254818730fe0e4b30ea15a274238890e657c9784ca7243535059932408505352524688b89921a918434a94044044187b1022349187f0e6254a72fc194599250ce1d44188d26c31ca3)
(k 8 35 0x16650c4792f45c8187f29642c058a064d46f0c62a44c9592fe2545395a15a2e8810c8a825e49d94f2ba524af95129a58c9688f51cab93d2861629c84ec970ba5142184b9328b94b04aa2e3d84c8911fc14e5689122e5148d0912c61e4c392d29e45c90a020f22c49e94525a4e48ba460671664c89743445c732fc4d84c5011630ca598268650144bf4c49d10b10c42d4d1654f4195672b445c831171f42748f15143458ca131c4f4141264a588f0aa4b43a8869621cc42d8d4949c855a0655cbf13b32aa188d14b5fc494d147c10b0598650da4ecc683f08a604ae9572fd47494478a114e40c9493d10250c9927248c80875136484868ab34c3444ecc72965649087512a47c4688f15a2748505492931ca3)))))))
(br 105
(br 91
(br 128
(k 8 25 0x33c2e82285f0ba2641e48f2ae33c6390a216518688ee13242c2a8de10aa88811122d2468bf10d2c45749894121a0ee0c6429472822ce23ca117e11a589755143e81dc8f2642ec2511b31c5193a1472545149889d0fa31c5190a20ca0a5a1a21049887d2da30855c4788329c1489685392a5b41489208a308838fa11e1b845c4f28456cc70508fa2a8228822642ae50496a1646ca391933c45cb110728c1dcbf2a42645497a08f20ea2a4215b07942ca114f4b4b096317648c638968a4a82ab92b1a243535)
(br 93
(k 6 14 0x5390d29e20e4bca92561528c83b89d27254c9593111aa0854a2e06e23cbd05f4842745386d1bc254429a213a2a4b1)
(k 8 25 0x9a92b04e92d2c43889511a2044aca10f64a41e48318e8b84e8710c0a563ba321394b4388812961423ca0e059274839320839422d87b1561f44b8c728e464928990921843c8d210625a8b9a21420b11254ac6d1429688f42c34467041ca111e45c7912f264a08610a34943595123252c858ab12a5e88395b25620e25447a161dd2104aa5a12d45ca191b23274c350bd55c3c929027a2e5088f0951424944792913213d4c4d69812c24a4029632825eaca12535a418630942850d096a564346050b17a23c5513102ab0228ce189692a48417a56284b784f11e3b842ca12521b492886a5a23caf8994d44945941dc8325e2ac4a8558ce8b88f26a4853905f04923d072a40a113cc08d12ae594164cf0de9c94b08b886aca1843695b2a242ca5a9e33c3452514655d2b12b15229c6894b20e2f85150723c19d1921451411b514ab8d11653918e42d23)))
(br 103
(k 8 28 0xde29d072ba264a094d25e494a389127620e8c89d296102101132a294907d4b42c46518e1d5470991e41d58d0de17e4e93726241c86857c63a8e4bc86a7216663ca695f2625048390349441cc50c74d51b0a320c20eae8ada4a4eca594148428c20e9095b2f45652d2760ba3d8839021068694726ab182c50725e53c4784893206f5151b42c2fc51463d254649d92d2a618c9094f11642c86a5610150c3a88b24a21a9c96315941c3789d18a29629c9292951c85)
(br 94
(k 8 31 0xa91231532ad070de28cb18b31764ac2365497912a53c9e94d2864e49097e20212a5fa160c50ba1f450a0e2149092b132464a38bf22c10619c8c8b12862144d8b30dea3863b42164558752564e45da4a07d48d0d096a46484a99191062649794d21a52c8d9452764949584597651d8f0c78c71bc5d92b0f6152a388540c59c49446d1925658c329012064c8b312a4845d8a11362ac22d071071bc2788514625824a26cae9411529c87d1062843c94b12f2ec2ac8b41c8c93b28e4ac2ba83a022fd590564912ec4197f202284b190b0ba264428a33442a42fa20c489032321149485884e4bcbf0912ccb48650b24c9010ea26c2785f0de4b45d8a11562543395924221517)
(k 8 35 0xa392f2762049a923032a469c97e41c9913614e6885f25a24a5d857cbb0a94bc859672a655845c83a064ec3d92e13b12b4e4bf12a24a4e94f1364bc4686d1562ec4b98a04a8ee2062544092909ca8ea492f2164049d8a2a464d49907709a96827499202254628712345d97e41d1b1034842923792f28c29ca106886f20228c8692d236254629662ec5485da0e4280ee5f8b307ea393926a4045086f31c1a2839472562142c4a713c0a798ea3881a722743b86b29226c538d11424c87525a2149090d0912ec4e42a4be90d31a4e4c195b31eaf85d23616cbb81ba462340d89b1421cc3c88534614c3e86f14e20c4e84f0c654c85a0e28c8f))))
(br 129
(br 99
(k 8 27 0x6d13a2d24695223cae92d24233c2a84482a4db1472649ca62282b68378aa1a4ad06f2362fc91018d3128220436c9107233c908550fe234ad1941b6244a951428ca09512ea53c1bc53c6146c48837aca514bb0479222a5170a2a824848b96529e28a8d8590d650c5da021120f2679390e22445d8ea2421226d89921446ca794d06a574928550ca50c8c8a305e4b49089722e20c4e88911a2ec3a93613d1214945d517136568610fa5144c88d83991e2b48095211751d2d092952ac83c8a92f22144e52528cbd0810ad4d4a38770fa2142a92d11a484ac8751761bcb315b11b1f4a992127626c8588da2e29e6d83c8ad264a109928a20c4d8bb272564d1)
(br 93
(k 8 32 0x12d2b4db0db1bc0754843f93136c348771362cc2724d4a798d2e64c466cb131e569632561a43b8b347c8b1351849794512f096962928952024784aa320ea4949a87f1121744a8b3136234a286111e8d85f85f84796248497a4a63d3b02c4454949d8612f408e6d8792a25949689510218c4d84894d2a46345d31e4bc8387f17d2f48c95928a53847c20c9136c9d8cfa5e5143088d1621e4244bd02a2489562742ea0e0f25e91e54c379a22e624247a8e2624945684b2fa0912b4ad88d2c629d430e21522e9450ab344a385ea3619d170839b61bc2ac6d87511a5144e8270de51cd125c0bd0be1fcd15646d8839021123a88ca8e11eb293512e2868f88c8de5182a51f2865cc4a8a707f234a988f0a74bc4894722e2c4558971ec5349d883a9e5f40188f25e11e2e8b98962741e46f0a722ca988da2e2ac1744b89d2041bc8f88f51c85)
(br 75
(k 6 30 0x2160821c4db0c22c42ea4a5f8a30722042fd2b2b22442fd450ad2cca920e284688678ca1a28094709945c4d8950ea1ec428ab)
(br 139
(k 5 16 0xa293b2161f4494bd13a4b4338830aa234588ab0bf564a3885)
(br 143
(k 7 24 0x1126d92d31e56963494428752562845893511e3440bf2b43d90714623c50a6a4842b4810791bc428d114163c2563797a256ac89c9b620ccf1071a2558a689ca4a54cb190b17e2ac9110b18d2b4b187b2b228c6888520e2ac9d059b0220c3c84d0c63444594f11b23ccd8db51c36c0692fccf26495)
(k 8 28 0xcf28a589250cf4ac17a53a7219e4952107924261cca92b15a244ba9423020b63e8ce24a2a8379161251026785e8c2a084290b10b494569a20b113b3446f1391e410acc9752a226d591028383c858a429a842853a422248d07f2160f2244bd1473444093236c25e2568d892a7250c16c6712224a1b8b49392b42b4630db4b42a97e2363d8a30bca6a5895914551c11229c3ca4a5cc9b92f1064049595928e1743e87b28a2c5210cf17e14e9297a0bf46c9512124a46c8511b2161022729a97e214494bd2b210aa38a30a297a2b44894e478a18811b628a2a85f88f495190b125e5e4a088d12a214c68db101174b18ad41c40423ca326ca909c8832568d92d0c6484479190db154ac8959461944e4d10a341c205010a351c344a109295a538518f62543a8851364e82f4345592fa6aca889d2022046da0e2fcab))))))
(br 95
(k 8 38 0x12222e4795121a4d4a79621e42387f145234a0a3622e4e83092e1163385d0b11c49785b0d25d8bd00c24c4bd4949790b0831ac5994351c2f5391b62ec8f88d8992b25445da1a24a588026a8e5a4a887d11e4c92f08114c574712b22ec8309d94145ca889d0ee104aca721744498e36c3989713147c3f88b2162c4c512525e2c5350b125436d2b0db19ca90db09298e548bd09d1944886d8aa21634863ad21d49c8b112a5685e8950bb5249da0211f2b52114e33c558b7)
(br 88
(k 1 0 0x0)
(br 85
(k 1 0 0x0)
(br 89
(k 7 28 0xa925a08f1428086f2149a94129e22c2b69c9a21949288d854a1622cad08b236504214d129e4949d9392c6194cf05e4a0a8a2a440a021423e951276194928d11842b43b92215216e42a321321dc5b91a2023a8bb31c25a674679192c64345d98e4ac3aa3e16e90895147176628a71b611a4c4bd)
(br 99
(br 91
(k 8 29 0x2a4504524478479c331642d2d4c44c56115b21625c349a210a3458113224ab488912d4a49a9510a12f4ad0a19369c84198a28e16545097a164e51b0830aba2e5694929e36ca596726a5449791b26e91856c5687f0de25c4e8f222e85a421dc5fc4bd1b46423c4d49924246ca394314253c3087d10a3449c8c547c2842362a4358fa1946288922e1bc8313150c9184e51b22e48c4d94b2642888b8da22ebf89c9a229a4e90b43415b4b4b988baa622ea1865272524a591e0feb185f12d1bc4d93518a1024b8a303091e2a43593518a1944485f2743b86291746c2a44c4794341bd5105ea2e26c4b8ad48410a989433448f9760de2722ae26414f1754522e1151b0aa4288b95a20ca11022724495112321623628517085264a91454846544293a1495146515d29e9a84bd1b13a525410652f41324292d34501)
(br 151
(k 6 17 0x45c910a322e3c8851362ec0ba8b9252a2214858a12024d417a808c52642ed3b2a42f4929174b448c8d917122468d108b8cd8f25e92d28e204a894b24614c6888ba164d44c95a1762b49d)
(k 8 29 0xa30a3a969294529e20c809390244bd2f25041e4754044680a9215654049d8a129a4c8bfa720a290a4c4ca9492fa808450de194458910ea4e50d14b0a397a86a4a15a4ea3645c0bd2a51703a88545c9695a5453d0bea1626481101069202494ad4d42921e49b9610d2284ad0852f4a890127248d590a32ce58cac8851421bc4587512545c8598a0ada4a655170fe514679512023144b89d146908569590bd132ce86929620c4688698a1fd1f02a49686cd2d494488bc90a484ad0ee26c3487d0fe51462a166d82028d8690ee24a4c95214746d7d0725d43f91f09158c428810bd48c3281528f92322ea39312b2174c50de23e6d8d14640de478890ca484469452324d45644d9211029286121a3142f8af94624a8f8971a2274bb)))
(k 7 24 0x14147c4646926228c468a890a4343b9b626c0c51851f27417cad07f2f436d670a74bc2a50103f97a14329ca91022751704e9b62b45385397a1b84c4569b64888392d2921344e877262434628a597a4044d91722c13a5b8538891225e89b1bc1c48092f15a254518910de29c4091e08531497)))))))))))
(br 72
(br 109
(br 114
(k 1 0 0x0)
(br 129
(k 8 27 0xca921156564bfa860b2063214972ec1ed4511a19e588670d11c44d8bf13d26426d3705aaca4e4da9512a65644d8ab27a694a38d128a98833cb528e8580aa5a8a92fd1f0428d141c4ca321562ec398751621dc3f89897e19c9e9452162344d8710f64e8594bb107514a311b10b2b43793d06a1943b87d13628c998a704f4ad4b44290207b5958106f5445745a9324844b4430c88ad27633cd0a5a6049093111b262308892a24f4998711462a88d1211d451c5d8a711a264909375143425a8992421c479013c3a8c626c5187f29c8f83b9761c49d1390ca5f8214b5284c7)
(k 7 34 0x548b50f62b404b9325a9061ec9094319e48c8588d0ea10a2a47d2764bc2864349c8632d42e97f27e33c468810ca4c49d85a90a48ca392126c214a707b2ec13c678839472649890b2424e81eca92668f87107b1430c633cb51074f441d6712d4c49d89911a20e9091f2b42b44c93321a1d4a30750de29ca131c1d4d1081254598ab1620990990771d40ca324dc4e85d2465a8b314e2a42a50b19e2ac9d8ad0ce1c4328950b6484bf)))
(br 103
(br 111
(k 5 14 0x6958c978850ba1e45389895a28c909470b54644d8b3)
(br 105
(k 8 28 0x858518b10b1879564bd0852d4564ab41c9791b11b5f414685a560f24bd170075574bd13a29c55a0e2544b9310d22d4ab847ae66ad5910740c9598b2924ec41c85097a2e8d813d2f507565014e420e968a312a236429172421469891913a4f4a698d1034bc9590224a2722568b93d23223680afa1d44089ea762724296729628c4c50b1173422148093d146b188ba5e1028393209584ba365f9411175149912d28c1d4a111e22e23c952b652c494968b11460b346cbd0751c42759d12a2364b54d4642364a93124a4295912b4f446d0325e48547)
(br 131
(k 7 17 0x614b29450a328257468a7229c4044096a102d595108527210129c4d94b0fa968bd1511e41d48b1394944cc6887d1162a4928aa2b2a289796a638808589028d83a85895a4e88184e83c97aac85192120428d672964bc9e84089a34429c5e89b2b42f51b16225563)
(br 99
(k 7 22 0x58d210409634945086917a0fa3d92f0ad2d44ca16040ac6be86f46c4854311b1463a842d1b6840bd58d251162649687925e6848da2e24216a4e885912544c288f2062169e8a5aca16a3aab210b25e28c4c9311422f4be87546cb393d24254c8b95940442c8da8a15945c908a320646c9d95b4e446d191212065448d88da5a464a288ba4a24a40d73059a2e5a95f1032365d492a3e1452f49e8852422b54b11b4bd47)
(k 8 26 0x24a4e55913208b5f45d14359446cac94710a10a4c88d859a8e1669588551428c2c48f2ac3684e57d25a6848d88f2fca90ea2362c44292a146514a11253442cc12d65106162928bf1a22ac5393a24a264ad08b95a0652c4309570f251898a36264195511475742c5a514734423c550a94bc2fc970bf4044e8750bf254810929334ac1542c91b4e44098f0994042b48da8e0be3a88c92a1e4688a110a3784a8cca4224a8f90b0b128e8d851b1a2722fcaf8b124a46ca38b329e1fd2b11b4bc564c797d404b18549211325697a0bf058a725751b13949450c815f44e52f0ad4ac4acb19452f2909190aea364e5010ad236508202be902ab8262694bc96716264446d01106494a089caae25c9591f2fc97afa42c8c9322026249282c51b4e48f895242d08594b108f485470a3a36428979672722fd2d0ad93f31a1e4a495f2f64645090b29a47947564b5)))))
(br 94
(br 131
(k 7 23 0x5a9761bc34ca3028c2549f86b34c58a72ac8a98a0a46284e508f12c404519251a254cb9b1e04a83316c5889ca42534ab91e5a891afe25a48cb49430be5749c94112a40c6895a0d65d8aca3e558728bb1dc2ed1b125364136518bb17423c978ad2fe3642ad8f23e4648692512d2ec548632362d4918611329d84d85506f2d44c8792362b4358571461591ec5a8a0a469d98e16a5146c8638fe2550b)
(k 8 28 0x12506a07b4951b22e1fc46c5988d84ca163d92d0c393d51ca08550e22a497a720de9583312528c2c50d34c33a5a93948c15b46c8c9328086c86c8f63a847a420ba2ce80a0611740c5492323eac88195a20648c8b90b1622cc23cb52544840fa4787727e52c9e83d932a38392465643182585d24642c85202042ca91332062791e1cc1ec470ee45d2f10612c2083997e15c1ec23d0b4944bd630f223628e85885a964c96a17e1ec3595922c2d43084b13618c9e94b0f222cbb10108f27e4049e91f24250c9c91925e40c99897906265472b25182b846d3b28c4493d2423780b5246484bb27211c3188b1bcb291f09625e48d1b2164794228e10a4848d88d87940c2a9371bc8591f132286459232b4c712512540cba95128a2568c86721a4843083a9162a4859230f65589788da2e22e5688c93224a379030ae07f46425e3783e8ce48d1707f1ec50856a025593b15f08f2465593647ce5))
(br 85
(k 8 35 0xfe0da20459a4a2343893b2ea1ec5495125a1d4a2815a92a2e22e9c87d0e21ec5397513aac90108126433856a4211e8c84645da4a0ca908750996844a8a995a4bc809460ce28d0d11748c24a40c98923202569ca5f8a11a22fa1a2ac92337c1251be378569024bcbf2461be4a811c2b55937cd089916628cab92325aba8570ad45ca290106f92f1012548b8b32b48f14e8585d85d9bec78850ad23e4845992e1172ecd301a2a691e544a29250ae18c4197622c4684b0d30d63887b1234843e86894e2744c8ad1522466f8671591fc428e50de8386f8698479764e4568e50f647c534df2540ce394a72ba45c2084f23e4c49c9590fe4946faca1be3a89903362d91e4e4af90b101214a586fa768384f0ce11e8f84d0d21a6a6885ab21be3f9171ac27281a4211ebe88392e2c4b5)
(br 80
(k 1 0 0x0)
(br 133
(k 8 28 0x51d2511e22d1b20624a5697e202ba84789747c34c7531e48c539570b537c4d8a320e09886c8a496a928494d92a44fd4d0a347c5393d12e5f957296a398f0d948c81810328aae97e52c9793b1b28d8a2a1a2149e9574042b851817e34c4b2cc5189714e24a4bc6f0751a481854a022154710d2624941ec6f0e625c4291f0fe5a8549250f22d43f8ae1990f6164989634942bea3aba15c46c4587310a8f8750a363c2e93727a131595012040eea486926e2a44295727a51421aa494527a3ca4663869a561a65948b9a211e2d44188b0ce1fc08ec7a0625c5d42d8de29c9195a092ac6404c741c1453645a859116134bf1464344795720e47c809032c448c5a96515a26c9e88537c9904b15a5d4ab9071beac85944bd4723e45c568972064f4a69070d62c49912a4849582cc9925e6997d2b237c63)
(br 49
(k 6 31 0x14527a5d45d1522743392b2961fc4585b0d21dc28a6391e18e27438853a061fc790d64c848cd92322343b92d08616c338919a613c3f9661544285892e1ec908951ca07931c8189b12a4849689714e344b51be47cac8bb)
(br 43
(k 6 27 0xde22e16c8c92528e2b49d9234bc458772961ac5893213c2a47f09798e8384c92e0b3264b511e47c1466392b0aa2143f8a91ec4a8e51070a25d8df)
(br 104
(k 3 4 0x792769788b)
(br 90
(k 7 32 0x3d84e9470d620c2685b0ce47c8c92315b23224a2a224680a363d8a4a5e22e8192b34cbf1361028394b08b8a697d36e59cbd88b2561e43993705e22e1d46f07517c1b85d0ce2651b11b394bf13611b2fd0314747c8396218e5682045488b23e41c47a06394a584d0ee3f8358e51321f43f86f2fa2b4c789b16641c97092a2e3955910a2466f8a7)
(k 8 29 0xf631c538d32420ad10248cad97529626c994bc428e512a176548214c72cc6f845c3888d0fe50c978919660fe569b237c45ca92321322ec23cd924a1b22b43e84f0ba1b44a88311634c4682a80ea2a88b11a5644489a614698a928a928154d92045152318521a4a9190bb4bc7b09c92534c4b95b25e464549328b92107b26254c9194329e1066c94909629ce51be58831ca71a42c51f00552ed172422648c91e394b115a28c4aa065f84783b8d91024049089511a34d171be41c22e31c3f9430ce16c8188bace10329d2f27a1252fc791bc4083795a1cc3584d11623c838df23e4c846cbf07234cb29532b21549088f1be41c8f89515a2eca31ca26c146638bb2cc9d)))))))))))
(br 114
(k 8 30 0x2149c9428b95f26a5349289716218c948db25a5b847a061c49d82dc9995619c3f85590a2a4478790c617a2788b41c2f483a420589566283f9b62049d8a127a4e4948851164c89c8a929640ca794125245ca394327648445a0222e2dc4c94e202464b3098942204429012521d42b86327641c818b12ec2ec3d8ab16e5683e8bd1172ec3f85e9622642dd4f0b718c2657f07f29c9da362024ec5592524217706f57cb741cd91230d91328391b0e22b4589212024b4948631252325e898a2e1b69d88b94e2f8df)
(br 109
(k 7 25 0x13116a14e41c504b524a48c4593111a56825d034843e85a94251441c7f05a9328685684689e1fc9193128e418568508851125a9330c21dc3e94521a5b98e2ac588b30b504c8ea6398a054a0e1bc3a93116e2344a8ab16241a3219c264d1)
(br 111
(k 6 22 0x5698e1ecbf8b504c4ad2ca5b9450f61d44c8b51b22ac4a8ba93128e2dcb10c741c3448342c15685a1a19e9c867a422cc8c8bb)
(br 99
(br 103
(k 7 23 0x22e13a4184197a25e5b8a921613145c228d115263c3a89892d24aac937163594a19071320da2b2928ba2b29c95a0a922e2dc8117d4bc9d9a146c16e4198a27620c4ed6326230290a6a27a242ad94b1464bd4704ea72a291905b8a2a2e63c2dc990fe34c850f61b4538650852ba548bd11b15b52c8691925ea385b8bd5f41a49787f1d4214a2ab220e2b53512f48501)
(br 94
(k 7 21 0x11242c2142250114524a2148f0fa1fc468508ea978308a91ec1fc4b1451529e82a52327645c2593f05e2845b85f20c40c3490b14252c4595a0404612dc6b15a48c53897a4a6c84fd2307545c9d82791e20e8188195a15a8585aa0290820d2f0be1fc548b52640fc4c8a92de54cd098f20e5148193b2fa57c4183a8be2b45d82f2b223ca3)
(br 70
(k 5 21 0x12924a29c519632a251cc08772e64348c87b2160c52dcd90b720c9d9030ad17c27875)
(br 76
(k 7 26 0xa496a6a42d4a12061523e9810a909791e25e9894304a4dcad1421141b2328c215aa582e881166428568fe14e2849d8d90455b46985e25e6052518a123236809330ba53c9b9192c241c9d94327211e3d91704e08f4042f96e314699252d44c442d35272b3816a85a5e2cc9d88129634c4f51714e344508ea3c829c3a95f42c5b94610d22e5b9030fa284698a70f61fc83)
(k 8 29 0x308ba359310e24785707e1a49b9421942149713a03f274509021dc3d87d0a591e448569b201b4bb23c4487d12e16a35a2e434998650ee07e3185aa3208a62894a0e27a284b194f15a1f49b90724a4355f0f63c85a87d21653caf897a2e208c19250f60f89285d96a214524612161ec2e91717c0f22f8869421ec4081f11236483906062a2e16a839424dc9287d0ee17c8c8179069081f9461a22043d99b12e4dca894b09ca2e5088ba464848d8d913c4f46c8aea2e5148c84e823d2f284ae91927aaf897886939232574b526a504998d11021a46ca922b211b1e45a91945d651391452d52909a8688570f61dca296a07c41a5e1292d48395d1e4ba85f07e96883883a524cd2108528d01)))))
(br 108
(k 8 32 0x10d24241c04f2d4a71bc1eca324a15cbd2a614e698c516612329a236a3851abe1accd901434348a28990f21392f45195f434cd89d2fe17aa3851a9a1325885aa86314949254bc57d5927a06b0bd434628be56ca788094654c37a0e1762c42ec6b23c4cc46d0120e3144f0628be2023786705e54d630bb2022a2a68b30ce274a38838c69085a89797a344ad2dc3a825a4fd072c6544bd18a494408ad26a51c68891a3634c599214ec2d43d8d1102314259351662ec41a060632dc9709086b2dc21a344b72428085e89917c3c82d98a09751c6f08da7e41c8305a96e20c3287b206514b12be17a19c6291e1d44aa1613228c858fe12f18a4f42588310d344b70ea23cab)
(br 129
(k 6 26 0x40451ca320e58c569372be1fc28c9b95f1063d8a1041d2f22e538630d21c44488b1bcbd11a09c3b8c51024d44e8971a612c14e6983398a42cb188109745c688ad2ac26a5493215a598568c523212c9a88120e214bb)
(k 8 32 0x85119202214b524a5b8712ec8388b1464ed1b2b22a49097a2644089d1661ec41ca78b327650409d4721a10299842a2e10a4c89a91e1325392f24a6784043890727a1ecbd1524dc4088d0f2274599211329186795610733c5989d276254558672462d45d85d94e1a6408588ee166508991d43f88b90716e2d49702d491847a2e4945e88b46c4b86f2761d4bb1320da4087b1564845888b90733c5487f3142dcad023c9195d21a51c5385d24a28ac0891ae625e508928f221a254e285d34263ca383f24a25ca5a5a0ee518868be4d4408752ec05b96a8b9690be28c809190e25d9250ae2049a87d12a1d45685b17a58858a768d85191a2740790b527658a36494bb0ea1c43e91910222c9e8a313a254468de2ac3f8cf1326890b))))))))))))
(br 92
(br 157
(br 111
(br 93
(k 5 18 0x839231072c4929a21aca985896631c98929256484aa92f10a0ba528a1)
(br 145
(k 5 15 0xd128e2bd1908a18e438ad1a64ac908b526a394aa8a5)
(br 82
(k 5 18 0x2e89f2062c47289788707e574a39872e64dc4b8b129c31ca31252b43b84f8f647c598ab)
(k 8 27 0x59c9896d2c25249e95911a57c2052527e4849684c4d10ce484ab40c27d3512129659c9e8b32622349a9632564945696b4dc2ca3441e88d10227d1926a5884ad034bc999550de4a44c426429c51cb10594f4d324a2ad2b2e61a6a585595a4fc4952d0ab48412d2914726c2745a8a327c2624f82252510a51c812422a29a93f2aa63a1613e4945a88518e5ac3392915a4d42c8a12164f507021c91464589550ab1624a49097312e858aa91a2bc7286747c14f0b141d2527cb592923e23ea384510b2d421648a4221627a9290a12252463967262aa84d8a993f494328b514b484b59472b44a49087728a9a85c51929226c599312aa2b447d3d4cc495370a28b1a4aac95510b5dc5655726e19cb5a5e1572e22cc9893e5aca389796a09f4952112f214494ad04524a5ac59a8a2869a8a194958c4bd550a715659d0740ccf))))
(br 114
(k 7 22 0x53831d252622ec958a945c578639251362be9189295e5249e93327e4bd0704989145cbf099a0e8f82ac9191f04f8a360c578b09562ae4c83897a2c23e8408a232e1b6c08a92d2a08c0ab214658a0e4c5251174ac4948fa3613ea198a15a15a63a4220ea8929)
(br 129
(br 131
(k 7 18 0x18b2860fa50c5911b2ec15e68ace14e5085194f2a44f88c8a32d436cc504ea3253c244b52648b8465174f42326d9175041764fd1915e28e678b514253c56a660cf27e8d94f16a2bca089f2925649993d574978464488b19195047d2ba5844d93517608127c5e8af3144b4b115a34525)
(br 141
(k 8 26 0x2644c4d317a19cb688d2fc318db2a24d49692115257c29c4189308619c4b89b09e18c588a314a5684e84c96a5d45492d2422aa518bd2ce55c6896b0db2a2a783a94a20cc7053d3721c6d92114e28cb78832145d8908555312b4968b10712fc4b50b13121c3149912d45c2b5411672baa48699761b6a2a5e0c74c49094524a5bcaf9350c72f47b0a318109a4b4b196f0c6344ad117554bb83f17657d4309897e554bb9672a22c4a595f10a0fc85862a5e18d3f053cdb31cc49612a260cba8d112e52c518908f64d42bc992de4fc5894951c31e51cc74645442b41f5252fca185492536c2a57f09d45c4952109958ca28aa8a795a58d2d0c50da3d93509689a5b44c9652a25248b8d12aa57d4707b132274b1048aa25d52f16b464cf)
(k 8 28 0x2d4968908ae92d2b4b096318a2c5172ce12510242c5295a9b8242a195d2b4b794555c14b2a4ad5d4a88679a628c5d84e8318554dca7856a5a294a290b0a95d43e8d32a25f93312d17e9585d521169143484628d30755544854515d07d1a242cc7162274914941525393e1252a4498a50aa244bf08595a98842c969794942ea56a42106a29492622864e8c52d412d55468a1651819c9697e27c6997624228d2b067a42a8a5e2f628c494ad2bc0ba2624990b14a5d452cb593a1a63392b4944f88b95a204519511b62bc9912502695a18ca78610fa4cc5da429a831d5915563ca49432c225ea28ad2ae53ca8abe12d19e5aca49692ce57cb69751464ad2f2b236c57935155574a8a7e0e219cc684d15e18cb096327e50449499266344b592b31616a678b326259c2fd171768c861433d35146568632b24c45895117615c6d937216594529490c21f4628d11a6554af89925646547)))
(br 87
(k 6 26 0x5c49296f2665ac9188716624216a488cf1a25ad4726a1d42449297e296978b12623151b0495230a65aca08d117e21cbd19e418bb20e2b45595513e4ac1b65043a8c51622f4989210de494ae95546d1f)
(br 79
(k 5 16 0x8596a2749a937232244ae94524a26a5384d1422ec99923)
(br 76
(k 7 35 0x688a3ac22c4a0a322325f9172baa2892a0e47c978698c54c436cba87329647c979410855c4b78a52ba555511074a445c7526a13a5681264885b142134448752861ecb785fa5e699512524d4338a3a3258c2f86b1b63144284c51933c318a5a3e2cc8387315a25c4d96a8d92b)
(br 141
(k 8 27 0x10a4387725a1a4ab87536c468c50d65bc908670de4bc5f8969250a71464dc3391f31e4d45989d13623e3449346441c90a462fc2525f95d09a5ac3a89b1ec17ea393320e26c5383d27e52c6d89290e16449937294244a09350de5e4688b542c17a429b71a221cb687b2162952f0bb53cc70bf0bf2a45092f14a2eca788d14e698494c70b51d55505a94f2ec97052a4a12f31c2ec4393f29448a6217e58d2120e8b80ee24cd31422f462a2e57c9b83d23226e9793f23e36c598a7146588a28b488c89113326a698b51ec369630d33149493f48431d0b0a925aaa8184912c45548caea1265f82454721ca58db20e678a88a50d22f49a8cf15119e8585292e22e4e833d0b48417a638a52661bd1f12522e33c5297e14c1ecb516224cad)
(k 7 33 0xa714a8b97116a25c4f4cf15636c852aa544a58bf034c0a6344538a3214378bf2452d4949fa1614d42c9a95a04bc6789d1b625c598bf14634cc74945a9352ea4b45389686342c2692929e9097b05ea16b786051755c42d51033a2ea295550c45d2b0d32ec1a663a4623299907))))))))
(br 152
(br 111
(br 82
(k 6 18 0x17e17d2be10e96a562562651f24a246256a488116250c548854a427a4392928418cad136092638419568588193e5c4728bb)
(br 166
(k 6 24 0x2aa284a495f42c4b52b2ba53cab885a5e0ba908524a7a163286990a11f12285947292678116aa89142cb10cf19ca189f0baa162143395f29e638bb28a4dc998e5)
(k 8 32 0x26a54c9794f2e62929293726648c0b5174d69952ba4f4458b712b4d459932204264d11372ac7292547c42d5f11f18e2685f8a5a924d49e9231ca51c4da520b728a494d12142152109689f932859a62424949e8a5aaa56c9494526a54cb794f286524af885a5e4dc9994733c22c524650ba34c1752d12d654978671554ac554990ab16e2a4679214d453c978cf5147290e09299e8f93528a19c729622ec2529593516a47c589420694949792910b4fc50868a46216959372662ec9f0e51a22d4678852bc214264b513a4f45892f13e33c728bb55c47c56921162214a293510b25a13e55c5395b31e4cc4b93f04d564a985390eaa8aaaea2b24e82d08a19412c4096a1625683b8a758ca28ab9554d4cf0ad0392164f93731c1ac2c47b10e344519a70b622cad89b17b31c8594551c1ec2146b0ba2445a8b11a24c8a291f10b25e2745889f26a5f4994ac2aa8f8d39774d490855a4a5f8514cf46503)))
(br 114
(k 8 34 0x2158157cb78730c252cba9330ae544c72a651c0971428d8ad90663c5352b05612c3984e97e4fd170a150424d4b0a14cc25cb309d2362851f0bf10e284a509d4942841428b98e48c3793609746c2d86b2b24fca395324656ca594326655c438b314249424c9b4b44cca09460fe548a72dc314af1232964bc6292516a1dc9b91f14e22c9f12f15e46cdb0508af2dc978a32ac28255d1924a5d88d89d2c4a48438c52b254c3194711f27c5f91715681846c4d88b25625c538b113f24d171222ac8f94b176604548db252544ad)
(br 129
(br 140
(k 4 10 0x1372457125658c5051f2ae45ca3885)
(br 141
(k 8 21 0x31cdb126282a59871a620c428a30914dc33d632ce2c495819c5187515a5786d94516a1acc704193229c871454ac47c2d4831222c44392b1ec18a4ac4896a15e34d51053951244bb8c717153d4533c10e578c717136c29ccf1a690a5e26a4b82d4cf15a09131c3996d2c62b45388d19e1326da5e2f42b4870cf2a42e256a424b4bf034d4133c554a90db4b45196710ab28a88544cf16b17ea28c72442f5410a7a8a56d6518a16b515251255d4528484a0a5e53c9b9651d42b49b98b13629ca089b90e968258cf4fc30e5396327e25c830c71324fca28b54d50b0db23e26c3f8d327e21c2c4bf0e25dc2fca32ca2bc4b92d10a5d8488cf30e5ccc896512e60434ca297e05f9224993a14a548ad0a28bf55456ad617e5d85fa5a25a4082e8cf05497a25cb88bb215210d32c517)
(br 162
(k 7 20 0x10b0851528b9372ca4d417e6995519e31c28d211512a413a1845593742c269172d428c5a8551ed2f0559462fcaf0bd0c65ecb187b29e33c41897a2e4fc969652823382645aa5e2144f8af0c733c33cb198f16242cabaa65cca594125a1461264c84986145c5788b93e17e9fa4a033d712aa42a4a2749e8b12821c9650bf4ac6d92222e5d947)
(br 168
(k 5 17 0x14603f9228f89b2bc8517e27c47c29d214d4214bb0a331469a5e23e528859212a496965)
(k 8 29 0xad22e908ba8084408ea1754d4a7162314338aa8fa909413620ab554610e22ba428d109d264574a1a2e16a9f8d34bc12565067a429e84e93d2ca5488b8568184db0d60c742cbf5d44bd170ba5a8c683146d8625a93e2c431c71036c992d47b15d34c4d48594622e5d833c5d95a2bc4d8392aa2f430842856a866382acbf18e5188b962216c682d4cf0932bc388bb31469a4216a1c4569529285189e8cf50c69862a3e5b4c68992164fcb293322ea3858ca9054a4a6384eb2a22c5793f12547c26d8d1a6594c48698d29264c8908af31a5945f8d32d45556d1434f4a392209086d96a8f8a718e61cc69712b6242a194b49447d411224cc4853709d45c5d4a92a634ea3b0217b1372aa524a0a161465f8a72b653c5652112117e8b863a66242a18b1494b68af11734c214bb1174fca3a5a05f95510a3446294723e5a8d342ca595716221cb085590b4852b)))))
(br 86
(k 6 23 0x11f2a24d4528b12ae24a2145189b34a29ca795d2f65449a9432ae13e5a8ab1629088baca0bd1b64845a9752ae27ca39432a22165293d31c4854f27e4ad2d12122e344b71214cc498af)
(br 143
(k 6 24 0xdb14b0c216a08b16a4851b1a22649ea164892328e55c1b68d8ce09d4949f29e2364184c96e16e8b846d0b29e55cc3aa225e5d98e2369f852cc74cc2fd2b)
(br 87
(k 4 12 0x34d1b4bc5b93f27a4d45352b0ea4b45d947)
(br 153
(k 5 16 0x8d94748445c5bcb72be58ca39a62d45d89f2ea52c558db0c748ca7925)
(br 149
(k 6 26 0x14f2be524aa81c4652de554bf282294ada5a6992f1174a4b09472ea5442fd0b10b484a588da7e2365a8978f622e4c89f12d29291943)
(br 79
(k 3 6 0x5188b16a2848b923)
(br 133
(k 7 21 0x17e12a8a28a9796f2964f44e97508ba362362424997525e2844293d0935949111b2dc4e8b998127a5d49a8c5326b196f0a3302494b194f16ea59a626e25e6394d286a88236524c714545c5092250c5196a25ea381629b88746c5594b1b628c5292309151c33cb72ea50d2d11b06da36aa85faca1c45256b26a4f4b096328e4b45b9434fc4948d890a5e4dc9f97b2ca1cc75)
(k 8 26 0x18e8b8bb2b254c9194f1424fc5548c8a113a2ac5192316a4293d0bd2aa25e25e4c963050cc72f5212ce2c42fd19090a2e2c4811552949a83b88527e21cbb09092253cc896725e918489b68d86d946ae85e824c53d550da1624e8851574bd170851762e85f89495b53c398588ba5956b04392f244428bd1525388b92f33c22e6994d2e6909350b288317619cbf25e918488bb2d51b1b64f451a8a11731c494bc94526a3142846d27a2152129228c9196e04b8bf2b68b96e22c48d430d32849a8b517636c97a8e0b9a5e8d93f176a5818e33d1b126634b293d156514a18b755cb9aea25ea882148d88d9622cea382dcd34846793d45ca5824c8d94b1164dc919a62445d8ab14a1d44e97e0d32dc5595b1764f53f0c6a2e5a97528628d2d)))))))))))
(br 167
(br 111
(k 8 30 0xba5542449f94326e41c2441ec41aaa5389b1ca083a5a67a8e2dd2129215a41c5894724a94850c594ac2c45b8fa09b4849792b2bc33c4d9a22524c821c5a925152678991624bc949352c661c3f94713a22c15a264970af51cb192f40c278e525619e83a3e206494a512101da524852b1ca26c3d8512de19c9693326e50c4894212133cb311f2ec23e2bcb115a244a58991065549f8b725614297921166918206908b533c928a597b2d65cc40d8b306534db8992be4cc8392950c42ca189728a5542a8b52664dc908fa242578908662cc278a51422ec95896a464f815a8f90726e8195f2a64a45d85da4656c4c8a527e22c5b98e2b210b4d45287b47c3496106d4840fe8f86d2dc40c43aca48c9b811690a3ea395715e4b4bf)
(br 114
(k 8 28 0x56c4f4ab45cbd2a224a58d570b728422e4caee17aaf883aa61422f45495112ea385ea6e286b2824d212bc24ac09531562149e95d27e4dc5b2922862bc949372a631d2d0bd4ac274bf09f97a4a4ab92b25a56ca495126e5694b13d19324250d25296524a88b34bc495331170c749455cbf1668f845cc70932fc9984ba564dc4945b94e14d12e949452ca2849093323e4b5430b707d31ca593712e4388bada22e2fca912517a22e4298a2cc97a3617e41cbb12518a56c999530214ab4944b91f2868b8ad2562ec8d8bf2a28189294d0852062b45a945116c194b25e57c9e94907f20621ca98911268f8839324dc4849b0c526e4b4ab166242538af8a710a5342ed2d1324dc5992f46c579332564a4db)
(br 129
(br 146
(k 8 26 0x6383a99e2c22f420c8d8a925a6385395626e3193f27a21c36c9d14a34414e689a62423886392e18e45c102548ab2ba4fc6987d33c2d497244851622fc34c1f45aac616aaa88d26a16aba93d18a19c5985a8ba26c558a716308746cc710b4ac2366390a25e6d8679624c89f8db12e2749f09799e4f4588bf15627c9f9351711b650462a3e57810a8f9b62ac5793517e2c44f97622e05496b27a18ca992b156a08b8a5e678d127e2428ba8617a31d7b0bf62413a67a6a02e99e45cb296a8588b9760931b629442917114968ab1171764598113211b1766396a1524d50b1a214a0ba908871762ac6893525d1f04592112e8f867a6a57855d4314a36c9a9625686d8c094112e52caca3e4842c65d92f314588af1452a65649689d6244b4628b115e484750c507d26e5ad214d42c49b0bb34c13c6986992f1744398912626c9112f2425045d9352b507)
(br 76
(k 3 3 0xb547c47d43)
(br 133
(k 5 18 0x1d4ad33c8ba862369789d17a1c49e94718a9093f2924dc69945)
(br 171
(k 5 14 0x17720e2f4b894510a2aa97817a8f9371b6aa97f46c41d171334f5211354acb2959)
(br 176
(k 6 27 0x5aca3851d552d25dcb591711625ca989d2da515430aa95a9a8d31472ee4bca59952da33cb5a3620c4d4bb0a599e95a424fcbe95f2b2594a4941)
(br 196
(k 5 15 0x11b22e4d52d09aa3e2d28b8388ba14a548ad18a5150711b2145a88fa56684b88d1)
(br 144
(k 8 23 0x14e2aa9b8428b31762d44d8c512f2bc4b84298733c5f8b10a8aaa2c42d4a92b51b1452822fc998e20c52d442af626e51d1711f54c17e8fa6a18e6993d0b50cf29c31c539b621c4d92b11614736d1b162654558bd22e16a31c2d40f65a8db33c4589997a5685390e6542b49ea2e52c52d350552ad551352ea3882ac8b95a2c44f8850db31cbb1b734c6294550cac89789a8998d6aea70d2f27c5fd5904fa8a8b8a095912f5149a93316a45cbb0ab1064295302a4671364bc388af0fa2744b8ba92f2c4d313519e6286790a10a5a84f97612f29c679b6a3810a6795358c4f9592e210a5d8a9a7a34cb69220db50c4d49988333c5596722e22c588bd2b507)
(k 7 26 0x20e14a13d6448f95f1564287511b2d4a297508b90e688a29622d6d88c2b0610eca94b17e1a207f3451f22e2845888db22236699434bc544699c51076c5650ba831d750cf5951b17a45c5aa8e14ab48dcb8a5249b98332a6c4a58bf6045955911f54c2d53511b4ad2d023643a0e13621c449a70ea6393f2a62f4c188f88da8e9788394e25c55831d0727c5456716d2ce8b88fab223e20ea3a7a9688f97e4dcb8856a5655541))))))))
(br 154
(k 6 18 0x28e17616e6982ecd32bc19c6d9420ce27c308ba52c31d2517f13a2bc308e20b751c9314706293e284c72d52121647d072aa2b44c92b)
(br 66
(k 7 28 0x2360bb4b48f8ab0c71291425384f1261c4488d111a31421d470de2dcdb30656421d4b0db495070db33c52d370a8a0e9e892a7e4cc48c2aa69a2e584b893315a36ca891f4bc52c2c653458c5489b36cbf91741c5e8a8a8a15a91997123554a38a191f30a5d4b70b721c17a9b94329636ca889731455c3a9766386795e0c511b50cb793d1766395b1972a4ac9332964bc6d8af4945597b48424a25e8d9630715144889912e33c5a9a69590b)
(br 131
(br 86
(k 5 23 0x26c6d93729646c2d95326648cae89912133cb511b494b298e21ca48d11262f4528b1)
(br 76
(k 1 1 0xb5)
(br 91
(k 5 14 0xb3854832a5a6983094248c49490a521a6ba9331635948f89f13a126628a5)
(br 90
(k 6 24 0x1fd1b2465d8c724a24c678f61744b8af26624413e1525c44984b92216c418f62845786d93618abf894aa219e1ed6131cbd90b05d34c42d2548425a1ed211b6a393f14a2ac48d4b)
(k 8 25 0x50c5497a5ecc48c52a257ca593d31d6303d8a711a14e638538fe2942d8a12ecbf94909124c4d9b6143484cf1212a636d3f0a695305b4bd212bc57ca496715ea3833d214cc4b8ab16223622e51c710925842c5752b24f4176a2a460c6a585d43891b2f6115470a12ad210bd176176968ba15e46d251210a2a2e24292a8e2ce978909474a44b4bb063a2e5295129610685ac61762ad3f0c58cf51c4b5512f699812ea292f51c4853314542ca593f14745c1c52503d46c58d651562ec9103664d97a50c284972a242c679531269096527a2745d93f314d30ae92f4945894b06d85d46534d451815749e8350652ec1ec33a4a0549362ec4b90b15624c9194b30e55cd32da628b6a3e90824a698c51b652caca429fae216b10247ca88f6122258972962ec4584e9b64949f)))))
(k 7 28 0x978a182a41552a5251364189f13a908ab0b14ac5695f2dd170d311742d3f097020d2127e5b90b2b64ac5589f45cba9650ea3146d1162444c9492a22d45d82aa4947b2e20f65542c50b16a9099125202f98e5485492d33c2f4910c72fc5289d07b2c44583d92e17e5aa8e25a5689ba924acb789592d59c4bc509762524ca2e0eaba8db46c08b484ad16e294b29752a22651f13f52c57933)))))))
(br 172
(br 111
(br 91
(k 6 24 0x47c9e94b0b15d44f83513a524ab95f28e614b295b043a6a9189b15e14942c4f8ad26a4f4af8af13a2c52510b51448d3314a4dc338e5)
(br 129
(k 7 24 0x9f0351a29293331a47c9082a89f55427d711191a25a85590604a4384fa6a11427d4710a2425744388b0962babe9692be56c27c97a962ae9993f11f27e969511715145c50711f51c494544554645553514328e42c245712c42864bd2515629cb388fa0e1074952d27eb199e14e0ee488592fc47ca5)
(k 8 31 0x21629c4b9372ac24a8f95d2965bcad93f0ad13629c4393531a9088fa5e57ca28aa8ee25ea48350b51a447d630ce4cc9b94733c24a1dc68a1612f4955527e2ae9a8b32ce50c9b93327c48c9e95b14e28c5489713a26c4488711a58caf11f2ec2ac679a6067a429293d13559c519231192ce0af33c688bb4949a892aca2b4b129217631d1f1250aa2ec16ca31365249e88724234cc695623ea1a0e15742c2ad0724651c451ca09124215a9292f15e5243388133c5c54528e0ab47c69a5a24a9b890a661066891924639441cbb2141568588715e4dc47c57a4a3945a9492fc10a698a383b90e859711ca27ca5)))
(br 114
(k 8 25 0xc0a4a5044897128a2c45092105ea4228440d2f2da4fcba95f2ba48ca59450b755ca093d14a36cb2a86544a493714607d2c2a08a91120c4428429810c52dc812d25c413351c4d94309a4288119d544c69852ea16ea289713a5b52107312509e2ac418a72144e96510225cba8db2442ac544a096e4845797e25a13e2ad2528248c8b9768c86d93314126e2dd2525e0c4494c72da2c2a28932922c29e89192f2664dd2d05953450cbd2e224a40c398851b648828cc516e50cb113314725e36c4989996e5ed250bd50cb68ab9760fa9696707d25aa0a4228507)
(br 90
(k 7 30 0x1170c719e4b42e89b14a4d42ac9f28a14cb084f94926a1445088115224428d2d4bca08909712fc2569ba321168b94740ca884d88b92f13a24ca28c509626c528c728e819372a25048c92b26a27c5fa1613e24867a9a04b89698e3152114a144a08429a251c2a91913a9292b13e2fc7b1434fc3382164f88b29636d1f10a244408af2b413e4651f2ec22e528ab286464b08812a25049a8af17e4fc9992134c2b523)
(br 129
(br 133
(k 5 20 0x25a29c2e2488850c645c5c4cf31c5298105f2fc2949d2562c5250bf50428cd128e0cf244d30bf4d44d551)
(br 149
(k 4 7 0x25e5444651f27e4b43d8cf)
(br 131
(k 8 25 0xfa23245a8e29cbd8a38871ec1ed2513f62c1ed6b1361465593511f08551cc509f25c2a49d0b58a7122bf8852ba6d89f8cf34c25ea58979b64dc4d98e29656cbc9412864dc9789d34451c6389b45c24234cbd18a25ca18a513e13e6391f08fa426793f1452c216c68868a96978639b612f0baa08871621225ad2112125a52d812921628f8d149422c505254f56311f1354844292d0854fc5185312e2bc2e92f18e0c547cc195b4942ad3309698e8b8a292514e214910a513a69847cdb3442bc688db2c4bb09100e4a91f4af89b5e4508bb2da15228a4f98a28ab3854a3e23e9f8c28bb50c21416525524485690a2a42268a2842a5ac684b96226650c628ea12d25c4955d30a59cda9b32da50c2445491f14259cda9852c25b4a18e29e8ba8a928a344b693d51c61496aa218a2ea9692546571)
(k 7 27 0xc710634cb09192f42a49088f92229c47d372ba242a19192ea584ab9461228b8a19173123446988d2ca5846299e08550c5388b23e55cae8a1ac65b4bd92d2924f48b8d317e5049a9191d44bc29c224cf11a56ca59192446d93315e4dc519655142448b93a2321624e8bf9454b42056128217a5ac8b0db232298af27c45c45c31cdb47c5f8b113e5d8489454fc286908a1a3e25cba96128a22c9f8af51c294489651435149e98926a55d51))))
(br 93
(k 6 23 0x911524fc12327c31ca724a5042e8ad41c438972a651c9988389f4bc379172569082995e0d65284e9622fc27ca3)
(br 105
(k 8 22 0x2ac4b4cf30222e538a349442d4b2c22045090a2bc9a95127e4845f833c9b8af2be4cd2d12b26617e21c3d90b2d6b495d0bf58ca4892b0228e9f84914d55458a2e58422e96854a161ccbb8af4bc42d3506795245c5e9352664dc9185915e9096e256a18428cf24a04b1f41f45b0a32144596b13652c9e84294241859c850ba93a10a2952d51c398ea11642c9e95108712521452caf51c59054a3225a8b92124a5d42959d1622857107b12d2158b06f0e617a2ac4e8b20ab28c7d04d8ba28d331214fc2bc1bc972c413aa294248812290aea2c4af9372da524a891714a4f42ad452ca48d430679522749f98a4d507)
(k 8 20 0x968a123e66c5156b29636c568c5a6a25a51425a33c4e95a112488c506327c3b89349450858c8b2a24fc9a9450de2845354725e29ca342c25e16eb59a52245798d2da28ca88752964fcba88b98a5e851c5696d1422749f92d0b727d1726a9b8b5a6628613a4f897119574419512da2a25b89293729650c419191462dcada8a09a628a5a6a12224a429b606524ab89670fa2842a84d13a10ac68451713149a8af2a416e8594314333cc68c093a11434e4890a112135191251060babc97a28aa885498a17a5185343f0cf55cdb0910aeaeaa18ea0b247c5e9672a256ac68384290b18a6f4598970bd1b647c8914225a5184496e5b44f935042a2e244498bd0ce20c628a12a447c4d15eaa8c28c52aa25ea390b25a4d523)))))))
(br 131
(br 114
(k 7 22 0x116c581c52310351cc508b1bc3145b2924fc4985ea8605eb0252ca894916cb70c536c51d3d1434b436d2f12525a5d80ce16eb798a3123e8bb4944896d2a254c21c314bd48448d2d17150d790c52422444c95613231ca992159c22c9709b16e50855cc71192f45090312e24c5d92126637d1b)
(br 111
(k 6 22 0xb3819e258aa5a49b9624f434d2935e294ce95326a5d4b88a59755e448d430d328c704a121627a92828c5093e54cc7)
(br 129
(k 8 28 0x1ec7d2f52113622c688b512e57d471322ac48420d2d45c1628ca7e0af34d37316314998909174f45ac6d89b27a2a44395f1a2928b384b42ca8e1ecaf87f2f458868a5e05b59c9799e2ac19e0934851b2bc3d95f22e1324b8a71162ad6b1212326d92228e2d42d52d27e4bc3993318a50821c979a65285093316a28c979214d445c629512821460fa548a3a2e165210c52d416a8b9420fa4853507d25e2f4509224f827d6350c4bc24a9eabe144518ab10e36cad9512f6282ab86da865949988ba3218a485350db46c46c6d91751cbb)
(br 153
(k 5 15 0x2e248ca396716e31c3d89e8fe2ac67894a5e25aa586396a05c57b2462257916a314d31a29289f)
(br 141
(k 7 19 0x48458c29c3d84392513aa48a111a5d863a5a1bc678489266d8484912f45b8b38cf2bc2ec2452134c2dc2bd671655e4dd85b9a22945944ca9614e678296698a32ce4fc6731434cb52c617c6da8e09fa4a45c538b718a33cd32c636cb1067862abe6d85ed472be6984297a5c42d5670bb50d75)
(k 8 27 0x8b93f58c0fa4497a0d42c9350b70652c4a598b15607d224bd26a1125283eab61120ba418368e60aa33c910832a45c4a5b164d4244678ca908a38b3a2eb28b286a1174b42a93505d51ca134c28e167142418911564b467a424d4ba9a628e9b890a7a0d34b57114752c6daf6242122a3a462e224225cd322e5946891950c5fca683f3020a6548a199e0aa5e8a126a4a49f0cf0cf13e19e27c2b62e88b15e5bd6b3021a46727e4a4428a68d35741f53512e1142bd47156908511a228c4c8a52d431c5784bcab14a57c3f8db4b425ca588d27c2ad3f1465d85e89f16a19e578a30b236c36c9d14728431c8d10a2ac5b83890e2c4c5))))))
(br 111
(k 7 24 0x55ca387d48c72963292554b88a114a534a989f25e31c1a6604c39572ca5f42c452a5a9594b15725a20cb9a460bf0e25a4a49294ac52a4a17e4889b15650c4f8a892331d0b0b713e6881622e87d2ce4fc9e96b2ca5849695142c5b86733c2845992933a5e46797f1a2525351234cc51c8189f4dc48cbb)
(br 114
(k 7 22 0x23216e28c5e9493149e9511251c4465291422a2908518b750c968db12316622e5b824c7f46caa943061244a493d2e254450892a42296968399466389597e23624a8b88b13621c559372922645092e1565d845d2514746d0305b98e978a18b72ca4ac5f8971764b54d)
(br 129
(k 8 30 0x1214dc4dd5d2d63444dd172824fc679331634644c88327a17e0b509b244449322e94b15e2e69089084b2345acb10af21c2bcab05899e3d84889d27c04b5ac53a5e518308b14dc2d6638a716a4fcb088913a25c469371a25043d8b115606e4f87209927c689b611a5d8ad93f15e52c5188726e8d88592f0a320ca50710b1034c85a2e9797b17eb885524419d210cf2a457841a3226e52c6d88b97e8d84c94b25ea082bd2f28c4f926928b590b067d2117e929cb236294c48265414d49e8d14bc2ac7b4ac09095e2c48c92d1a217c5aa6e29409931caf36c5d95b1064ad1b12e55c58c3399e26e19e574698db484bd957554264638af10a294968d121cb7852d1957c4ad3f0bd27c8593327a45d47)
(br 87
(k 6 24 0x8909a2fca897a8d93511a10629a909512dc94890a5a29c5a89916661c6886da664f5470a933c05ba8e2fd67035674598c546c998b114733cba95327a4845596334c4f8bb)
(br 93
(k 5 20 0x45ca485b0fe36c4294d2e65949a93d2865bc2153f0589412a648d252869689f2664bc508ab)
(br 153
(k 3 6 0x3f96313e57c8b92f)
(k 8 32 0x1523587b484c589120c62a4a50c5584f0bca4220ccf048a420911372152146c91858c4baf25b8a531c4856f2ca24aa489090e0f65f813c7b2c44dd671554f460c991214a42ca69a328b94b04a49694b46cbd067a3626c9696e3442824645996b0de2fd211214b4c1a2e17a33d550675ec5bcafa6e14eb38a52ea14e6d9731422322dd650b237a9e8419212aa21cb396126e26c31c4fd2526e5d4bb94b12d33d1b24610a2fc9134c214a588d9b65a82ccaaaae23252cd326a4dc5e8b51424c92f51c16f2dd670e65dca394312d24a264a08912fc5a85dd4152cba8baa7e48c46d2125e9585f8ab90624c2dca714a344b58730fe2d49594612e28c5f88d27e36c14e51c25c5493f45cb72be5bc9194b09593d2dd2f12f244214c70afa4a9b9a619ea186996a2642d457c2fcc72ea36d2513733cb1855ccf4849493516726e8c89ba8628e5553f0a74bc5ba3685824a5ba161068b84d1422449f))))))))))))
(br 87
(br 152
(br 129
(br 143
(br 160
(k 4 10 0x39446cb512b4d44d4711a251c9293325a28e394a9)
(br 151
(k 8 27 0x19631ca6939132244554db07d13237d511352ac5549aa5626a59ca494f2a62844194727a28c4789f1b65ccb107f2aa688689762e628e5a99e19e5b4ae8bb07d5cc5753713260c488e20cf13e488a13061c4850a52aaa586785557d2b21ac9315666ca984895318c5894d1a251cbd052a9e2429a85290a52c9b91a04f4d4688db2962ec5e8c749431c284534b12d44e8bb24a6284293513537c5d8c50912a2529250df162314a8935484b69520cb36ce5)
(k 8 32 0x266214a926a1a49b8b114a2643a95d1ca6581196a2ec2b4bf1a204caa2958d11bc4ad1909b96a1b6548a51ca488568a923243856867a6a278a897a1621966792118e26a549511ca2ec5f8a50ce2f443ada11a2445e86d932478488d124c0cf1325495d2144cca51a21d4728b54e428c998a39551424f95d26a54c4798a0b553433ca909f28cb6841aa6272438688ee4649a95617718a118548c54dc314c71ca2ec27c5587d132394910db13d2505596b32c2aa658930fa1c441825ccb2d45492513a12e5599e2d69a89aa5619e4c8b30a99562645a92b2fc51ca50ab13cdf09b9255c45d8ae96b5549c8bd29e25cb18831834ad1b)))
(br 140
(k 7 28 0x16a0ea6794b4fc548d11465f49588d17a23c4accb10a4f46295310e2946d96509f92b5051b26a534266514cb27626c4c82d4df1964f93d26e16ab289d1522144693511e2cc628db14a2f44ec9351c17146c628bd4dc5293b31c5d8e5)
(br 150
(k 6 20 0x51c9d8a39be1963a9451ca276b2899aa64e40a96254f1a65ecaca4a2fc146499471be9b8a50a78d32ca1d4419391962ecb887714666cc18bf46c870cb23637d2b0df2aca093f)
(br 141
(br 111
(k 1 0 0x0)
(br 151
(k 8 32 0x4384b0d62ec244bf11e32c6885e8f217a65421cb787d1064accb8ca93a23c5994a10ee09a6122588529461dc28a28aa894a38831cd33122c6aa99e14a14a4045ea9e33c4c87d2341bd210a28ba29e52853979106498b12a4234518870fab681fd5136c514809c115a28d4109c8cf33e28c908a8a025b5551510c75f4658bf2965cca09792024dd4510136c214ad11410a9c8574d3514514d109d654295751391b45e5210a72a5a50991451a2429412da5cc9b0d129e2f22dea890a2446da9a0871a231cb08691391e4d09a5202aa98f1b6534345892da284404b10e218e4d85e8cf5d4544688712da5bcc189d11e28c3b94a2a4a08aa11a3a81845ad8d34cbc87713a19e4c8a30ea58c959011b62b4b51551552b42c5211834ac5d9794d424cc5)
(k 6 17 0x1a611e5ec9b8ad146a088516d534c481a69fa769c84996a2da908a78fe0ba26e4998a17a4d833c5185f98f2de9b8bb2429d8baaf22c44ecd111626e538c52ce515510b50ad48535)))
(k 8 31 0x19ea899618a29c678db1562ecb985ab125e4a68690c61c450a5e28a4889b8cf53c29c3152f18e548a78c526c5542f52f2b44bc5a8631222ec438db11a29ca789b1524cd970b783c926554c19a50de36d2f26628d250a8aaa28cb79af27a6545594b095a9a53d332babd84dd452ba59c9c85aaea16a9585aa9a2a43147115a4f4ad88b5b44942a8b525621cd30cb1b62ac9e94d2ea22c2ad2516a314bf087126179494c899b2964e49b9a52aa57424cc4b0651ca8a5e4cc9e897a9a28e69aa613716a6392518a2c44d95b1562fc4bc7111625e25e4394d12e22c5a8cf32c4bc639a62ed3505492610e928439562b4458a589324a2ec5f98312225c5588736c8f062a4a4cc5389295a40453d5d2f6544958bb1a64e4a39352ea4f53b0cf28e24ca993d0cf2ac2ad3326e4ecdf)))))
(br 98
(k 5 12 0x9083ea362aa4788c9464e45a808346cc71e4b71393644ccb126e19672925)
(br 146
(k 5 27 0x25a28e97828eb991b48c979972fca593b11a36c51899162364b193327e868cf15a5547293724247c43539)
(br 141
(br 111
(k 1 0 0x0)
(br 154
(k 5 16 0x2ea2966c8a29765752f18e48c9d8b799e6049095123e4dc56955)
(br 108
(k 7 24 0x50429e535550b764ca887d2722a25394b0b70fa5482749929ab69a507d16653ca587727e654a286d0922844e8ad2d52f06f1363a83452f101296534419392d42e88d12f1d4458a712f2faa793343434618cb52f24cc548831222ecb1052c5287121a808ad272694b68d310129d2f17e22c3a90e4a416b2a2979a532a235012422fc388b11a65eca28ad48c2468094d5949691f)
(br 143
(k 5 17 0x912faae8932c655cb58972ceb893f2ee66c504b72764ac2ed4d)
(br 155
(k 7 27 0x5b85533e21ca79232662cc2a4d682a5455949187931c5a8a51232fca5921404b18a4939162274bc8d2a8a5b4aea5e18325ea2a821329d8d115506384d8b310e5e93316a23501142344851011bc3885d05555f5144e8d12da574a533619e52d631655c428d2d0a51464bc99a7212d4653b1621426d9220a531ca29961363a85192125a294ad)
(k 8 30 0x18e379750ba55c548b19265944bd2b0bb2dc24cdb063aba25e25eaf88b26628cdb8b52ba6bccd97d34a1cc4b94b162a293b0852ed010429a52525949988729a638bb55457ca28b515a55454a4610131d8114d0be93f1322f4b69a66d4b895f28a5ed5d1735ac57d4b14536c2928694d4ec2cca6aaa48cb29334e424c2a4db13a17458851465a0262434c63af233c14a868809769c880b9e4a52f1894fc5145a88509e1743c8a510e59cc8af6a7853c9196b404518439765e499897a7618e33cc08971462f454a8a344b295d1624a4a6aa20bd4bc4bcc729e5e4245232ca544132978752ca5145695d404404a90c724638897962027435a5e1549c87731d011161bc568930e221c5888d16a6d97e05d55b2ae36cb19225bc9d9290a52eca8a5e1544bd2b0d333cc08752ca515190152a8a0233c9d9790ea16eb694d15a2c469869aba97a421b62c52d))))))
(br 156
(k 4 10 0x404a783aaaa4b49f92b19e3446f965)
(br 86
(k 2 2 0x9992f)
(br 166
(k 5 21 0x16b25a4844b13e1f4509d10cf264df2a656ca596526a53c9b95528a4cc5bd01)
(br 181
(k 6 28 0x2e225655ca095d356919631462666792d1764dca39be09f37d3d35a2a4468bd2fa8c8a526a1966395528a594554d9)
(k 8 41 0xb52661f4bd87729651cb38a0a5618ce52c222c5386f0e521c69897a9e24c3c92d13a2cc4bcd912f2664644887531c51d0d08c87934cdf097a1a1e4549760a52821be3e88d0e222ca787929632caa96714e51c5a86725a918c7242404bf0df2322cc978d914219680865a5a4a437d2b1212d49f15d26651c5554f17e434969b61be2ecaf96326651c5b9531b234c9490d2c41769792b28e4d4b28a52aa31ca592d3442329797a15726a32d1921a4bd3b19e4fc39433ca39be2fc17e7294a16e4f84f9762eac48db0919be2ba5a92b0df654969352c42ea6f8bb25a6896517a8f814a5c49d93327a214df16a51c8f89b1b65952317a31c6594b27e5844bc63a8a58caa90126417e394678a71a2514b08bd1a68c88f98e404a312128e4d4b08b0a8a364152658df3944657d0e55945c58925a55537)))))))))
(br 157
(br 129
(br 140
(br 109
(k 5 12 0x9128e484505370392d45887510126e5198b14127c688bb)
(k 8 36 0x8381ac63a965644197527e2745b4b114e344122688a72022ac9f8a92942c47512abc921092901122345792b24849b8c72d4296a394d2cc14a6389f2026bcaf88728e5d4908ab27e4288386041a2a39894b4538b10aa50451c8097116a9985646b14a29c96858b221652541c28cc712abc8515074f490858a362cca897a063c6b4b41a2359562a4a098128a5d41f95106b33c27cc70891a256c638cf2a2504591012741f59b0cf46c2c49741c4958724221c2d6a68a5a8a4d490aee5bcaf883166c5819e344b08a697a8395f514ac8ab0438b119e25d072da1d4af93f16620e5a9890ce9693d2ea1269b8a72824856704393f26e48441a366986888715228e5a93d13250435ea59652ea8d8a712e61c9296f26a5fc699210ae2ccaf91e20e2d44798a04994623c5aae258459d011521dc338c72be18c46c872fc5949fa5610e16733c910874ac59c670cf0d64f8af96624a5484991e6f8254d10d121cbb))
(br 141
(k 8 31 0x24c4b8ae8d113617e264aa8854045885fa422d4928599a628462a6e28253cbd8a32be2845998f10e0e42585d2c666c3b8d318a5bc9799e1322aa5345d8c54bc92aee1014bc4cace27e28a979672be4b56b14119ea48485371329a85a8d351c21c484264ad1a651426c91171294428d12824bc28c4985f4b42a2bb9672f53729220cc70851a64945696529269cb38bf28a51c245511555ecb69351463144d8c74e459c29d2f23c2a44945387d28217a4d8951464995126a2d41d4c509b1bc4b8d11511524946293530666c58896a8e63ccf176838df)
(k 8 40 0x4f56918e56411e839590e65bca799130e214538c719e164468b49661f45a8970de0bd15283af64fc5d85a5070890f23896f1074bc3b8830bd1bc9f84991e25cc517e2d269a4a29aa388394b28e4ad3514736c4ad9b29225e2ec5fa020c517b107314378a31665ea4a2f2b68a2aa215a5f85f9b64d46984f9be51c80a6e19118924cae88d0ea6845a8bb2d64897518a1bc9aaaa57c5444dc92a5e4fc728b52f62a4af8d31551a66f86792e5748093350428c17a242499522745e4cf1662d4378db146505251a62ce6f9472024acaf89b97e2425d9354b4504c48c52942c4d1038b122ac4f94116a2346886f19e4d499)))
(br 131
(br 114
(k 7 24 0x4b46f88312a2b5232722344e96116265cc492f16a0632f42349f0de21c4e8b51625052514223e9a848aa217a504b689527a5444693530a16c508a31365641c4b10a1214c508d26a0b68f94a24a314a097626a494cb1250a92f4ab)
(br 85
(k 6 20 0x9286d2d61a28c8a91262944e5350752d45d89995514221c9a93e24a968488cb2ba55cc788f16a285230a14a4df0464cb09f48c498a524a6f8872ae1dc478832022ed3d25e52c628bd)
(br 111
(k 8 26 0x46427c378a72ae918891221764383b08747cb111a2469e8a50b64a4a989b03c89511a4b49a9b735e5b4c183caae61c53a461f44392923208927c4cc48c9ba4a2944a9224a45389b0e621c8c9622f661c4ba3e65832c8759c48cb508f96221c3993309b0d63787912a5accd8b8a3259c94835a8e23e60d35096a4a9b99e09a814ccf2e2acaaa62c4393d4942d56725223c06f30e2792913a6793f0968f85691a28432cd9087294a301988724625c5493d4948f86793e13e8c85b13618c6c8a524c1229c88fa664dc529351b248c99)
(br 159
(k 6 21 0x29611b17a344c395d12e52c93364b59332b22ec978272ac96b096234d947c80849a5a5ec27252cb58a53645ed2d16a69446a4a1469a919)
(br 153
(k 6 22 0x919622745694114e264228c72a60a949416c1c4a593d31e31c5687926c4e95117691af613e6885e96a0ad27ca525e6c8694d924a0c21b29197a2aea88b516262831a6a1768c8cf)
(k 8 33 0x5b432d890ee1320a92ec68d252d2574a7a360ec279631464f45146c8a12524f4a78b13141b2264a91962c446ace0c6ac90e2822649b029cbb28a28d1b27a13c94aa20d946ca395114e495570a925a4f4ac9252a231453b1e25a97852aa6236494d59231bc2345451b31c9a85d8db90e1f4b58a32ce26519037a46c38b68a58494d92a45189511b3144293d0c548cbd0c529480862aa22ce588c4aa6162c385391a4d48f91924c0fa628434c5494a889b246151434655233824f4b48a34b4494991762349f06393523251c808ad46c4a8cb2b21dc1c4bb2a64bc5e88713e6889691926a28cc789aa722b4cf04c8c72364dc5da46274478851461745140614941a9b2154639692025e8792a64f4428952a4a886c94a25a1c4cb05e9472b22ed3927a5445898a2366888d23233c9aaf62363148c8a325e13c3b8a513e4d4b5))))))
(br 103
(k 7 33 0x2ce2a2a39be26437ca31524bc9987321a504629352968c8c718309918e21ca084ca02a58b0aba2f2a48a68c7484358a118a14b6053514736caa97510128e86863a5e53c4d51f1011cc4b8df46c1014349492118a8d8df2142aa3a90158c13225a4898f21a09146454ae258c8f94f46c6f8db27a56497a4a236236a38b318a4d49492525a514ba86998e23e9793324254cc39672ae36caca722662d4cb15a27c4192b)
(br 141
(br 111
(k 1 0 0x0)
(br 143
(k 6 22 0x29e1b65a9552524e43a9332d61b6ae8b8a4a284244d10ae8c24e4549752d22d4aa92924a4d4a52422825d9770bd3642ecb112e29a9b85048ca1a25c9b89316a378ad)
(br 99
(k 8 26 0x4dc26eb892925a504ab9bf2be4954b0de2c6c09332d64d4919a52ba1d4a78a5aaa4e42e213224a544a5044af25a9b746437955266524b594f09957426d39244b084c84c91a1b64295526e32c55c6d86b2ba5a8a31b2314670a5ae21a47508c926688234db28424521059437a322fd2514e2c29c8752a25acae94f2f41210c249a4a4ccae94f10d21c8351c36c2aaae93317957cb18db2944d9a50a52a4628a0a3221ac783790629aa8896a6e2f2909292d6978ad)
(k 8 29 0x6981c421d3934c688bd31e2a4b195f16a26c62852d5714a808439069784345495d252978b51224c8404c7a5e0d34bd67196314670ee0244a72021ac47895136284548c532c68a5e53cbb12e0994bd370a6a5e126968c52ca5144bd372c68c89ca6a0a74bc9989736c1768c94f14b36cae85e8b89912965d9011a226c8ca1a1f44983196a3144c9372140a2a7e28c932aa4b4ae93915213c3b8b334c868bb37e68ca78cb51c25ea695a1194fc6589915a36c5da4a2524e49094525a4943e86c8d343435886a6a1cc628a906b2f43889f8ce21a48496925152314af8b328ea795705da024645487315c574871b623d23))))
(k 8 39 0x27e2d44a9751ac1be559532ce5044fa3e584ab8d30df4ac37cb306fa3e4c94b0cb28e515210b39be5d86f94636c528bd18a4351911931c4653502e26f86faae4fd190c21be5494130216ac68831764ac438db29691a4a2465f86fa5e554ae94f0954b44b4d91ca1234849992f21a8089795a2322ce6f94131e12eb58a72f21be9e9612b6524aa8b5a564d49294f15a604ae95725a4cc809455342fe2d45192506893547caea8e23e494992d6504998a51266c88fa5653c979692a61dc539571362145692d1ca37c90a7203e9be8c8d125a31d37)))))
(br 167
(br 131
(br 145
(br 111
(k 7 22 0x19b0b13441f44a8a50872844d45fc9a8fa514b113332aaa831a3e6583c8874f42c427ccb14a47c1395724263c2ecd934eb584380a2244cb2824588d2d612c9f26663c4787362c2ec2948b56c18c5b08b14aa985888e14a09e5d9a62d449899)
(k 8 26 0xc7863d3316b64c4ccc488533e5c4a3981133282b7ace26663896bae61c5b4c4a9610eab9a61b2468a385e97118c5b8c51065b54506992a5a8589162ae4f829499ace22c4c8b10b72b44a49f19d5044f4c72ea2d4b88c51292344053521a51c5bd4554416d68c378ad13e4a42a5b31562dd2d26abf8808b76ac2962d49f2664042661f45a89d27c488930ea638bd049936698364548d326c73101266c089e86991a588638b52b4a3826cb75bc5b4a287512251c4a8873124d4999570c734cc78c516c2e2a5887087314c084f95251c3096f11e2f48b063063574ab0cb2de0c651c489a6bf8b893d11a4283a8b717a5b49a8ab0c659cbb4841620c65db46314688a292d1a6494999b709e214ae9372f49482355136417524a514658a534c488ad08b2ec4f08ec78319321a2498698d11bc2f492b562dc5a82b45e93309151496989484c713325a2664348d296b3a361a626a17ab7a4221c4199318961d53))
(br 141
(k 8 26 0x15132662cbe93331216918d7b0d368c8697524a4dc030a5a2d4d34044b92526e0ed6b094a02b282c56b63c18d412c62b4106544cf99b1421e46116227e68890b124ccb297613c16a9488524a072b598929a638a685ed6921c5e8628ae96e1bc5548d096282555450ad245210b70de07c2588d6442f42f4632a218a6596d17512d7f0bb076b582f4659a637c5dbae26e4589085e8d10fac78c524c0635a4d32c612134ca888d24c62834c934dc4ba062724b4a512926427267c196544d3292434468df176c98d12e21d56918a0c534c1d848ada294184cb1be2ec30ab48a29b2294628b52ca47c869a12f2584a49211325bb3672c12a574d313647c8199318a484a89262aac5869a665ad6751c484282554d306f484b599f18a495032521550671321f49981706c3a89134c1596b33e11c659735ec4d8508b602643f8910cc3b16e5cc62af65a8a3a6e22c6f84e52929a6399e16d33d4b)
(br 144
(br 103
(k 7 30 0xa5a6a2449b8b72a227c6398f08a1a4a294d25254cac8698b65045696d16b1bc16ca70c714b16c8f837a064cc4296a16a314c195914ed98538c7a66bd8418330d3142ad89f12662ccda8e13552ca09370de21c5a95311f32cbd94722c31c184b715a29c4a8b10de51c9b15311a21c12cad1265ac4f88b20656c5a9be2660551bc2252508a5044589c8e2818b711f27c5a9012ba4dcab)
(br 91
(k 8 28 0x832960ae94b58d833124d4a89a62f45596f27a08334c5da665ec58daf17b4dc2ec18d3351c58c3069f87d34c9e869a66106a388f26e5bc5eaa60d32845d9332522d45e8ab10abc8a5a3e06332c9f0891424d85dcd32d68080c2a38c28b54e41d9a626cc38a3af24dca58b593e4f45e44b15612a4ccbb0d310e80ab60f2234448a910a52cad1533140da508c18d32a4569412da274ad8224cb2d44d81754d2b626cc714b20227c06a278ad26cb591f2f42243089288a5d8928bb0c221c9c93d29a554a08aca7e51c2eecda6654cc50ae8c51762885da52a89b21412844d86cab62ac5d9330c52c4e5)
(br 99
(k 6 20 0x2aa17f1749f13a28427cc52e62aa6983307623c428ad0c51bc258468c19969a86289b9522745695954456ca58b69788b)
(k 8 33 0x1621b23789c8a5a5e122314174a12662144a84f0f25044392504394b4bc258612725c4c39691354dc9e89aa3e28e9984bd7327a534c396954c4bd2518a58a064a421427d5512a6f8e506f11a13e9794b3645b4ad32c0ce4d9260de3a93f0df11e2026589f2961d43496a16d0498ce6996b11e13e548cd8c25bcc58b5a9625e51c630d34fc9993621440d7b23e21cbd05bd5b23c2a64da5e394a589794b5544fc610d318c6293316c13e6293f2da2b49995116a2d6818a39ca37c478cb296458a386114e5b4a899b1be22c51d1f26618a4b93509f2c4b594b27e5d84892f1262729a84891e52c2a50115516a1d44989d16b2f4508712a23144bcb6a72272bd82d5012aa22d4b12f2b234c8f08f4cd0305cd2f1bc5453311a4f432c5f10e22c9f1350962066289723e4fcbb06f21426ea992f394ab))))
(br 159
(k 5 19 0x69c6993516e4cc55a4a5b5530b1434494b5b1e2a64a9672962ec4f8535254b4a88df)
(br 146
(k 8 22 0x16222c37ccf21a1ca9a95523e1168184da6619e28e9a8d30cf56c4c8c532c55c4d5336ac54cab09a99e4f8bb0ab2a6364b71375ac28e5895717a2aa4893d2ee31c628710688b712ea38030364d4999761624d899ac225a458c18df27c54cab1575ac54d035ec56c9a92d21a3148f98b0b6394558adaba978999411caa58c18df16e5bc9e98d12f394b884b52f58c52d4926a34427a4d4cf4e49489c8df54c39561097a7aa28b58645531cabda8e0b15ccdc9872d2514628d12c2574478ab29640cc592f56d89)
(k 8 31 0x4d52f2c65ec58965195284999511166042d2544498e558ca58c49471ca2d43787529a5652d1162e2bd88d12f12f66d3d2ca116868b8a66266bb8394b7116b58b59831a222ca3a6a8f83a936162254b39872de58c9e87f2664bc4f88b2ae2444d88197316211c6995b37c6394b33c28e9aaa63124d54518b0aa92d1a29c95d27a6344999e6ac5297f2e221ccd84e51f52ca295b1032ec5b8e511663c4b96b2a65589c8df1ca2b42a5032d63149e85694b4d44b87296e364a9a824044cc24cbe8bb16e4cc9b1396acc58872a25eca391f15b31c458cb26a2c69e95709b33c54cdf12f2ac4bd6b28a94937))))))
(br 158
(k 8 34 0x31a3e1874bcdb11624a5358318324cc78db92154c1ca544a69332424d51f13e5d88f95618e5445593333c338c38a6abe4b89092d2665446288b26a58c5db4e25eb38a728e5fc6ac5493312f5442f4e52f625e628a717b51c57d251a654d390b34dc2aa6798b37c4d89994d56ca585b4968a551c3f89129a20cd78470ce23c47cc712f2fc598c51a24945e95b0b3a5e5d82b9be14718a2f4d396718e20d1f24c4954b12127222c6895f17633ce394d36e69c528bd26a52c9295634c53ad62962b255a7e818b728a4a431d23)
(br 129
(br 143
(br 111
(k 5 10 0x2b220c9a9771161330c6678bf25c20d5308b5acb9893)
(br 146
(k 6 17 0x162439212a631417a9098e46c2c43892e0a92d2af85498e4bc4844ea6a2d21fc90a5a12e5a8e55042a41fc548e50ab54c8719e4844991b2442426397b342314bb9552b2604b88e527225c54d3f26ac48d1)
(k 8 28 0xa6854aa2574a58ad28e4ccc497b0ea2d42b2b3846d85152a38b5151282ca88d86dad22b4b28afa9a504a38d131c2d651d511523085492e2be46ca892f75c544af8ad0ea2d463ada1b6728af95d15f5355308506732ccf4b44c8b184bb2e2d6a388b1324ac728bb17e25e5cc558bf2ee54c5d8e5175484b793f50458a6a09f32c4292b0cb4cca489d0cb46c9f8e53140cf51cc515627c528db10e264152438fe2d22aaafbae2b22b24bca918ad58aa80a1254cb534c52ba344318a517e2c4438931324b82c4489855a44e8d116a968d58459523445a95a0ad2a46298e12f5545546292d33c638aeab275d5109099e19c959d71265ac5295918a2ac22c5a97725cd397313212ccf92f2661fc2b4c71762fc47a6a3064cce54e40852f45885e92f4ad210c531aa689d18e0f24794b17519646c3a8bd2965a456a8210a4889aa66394a484e9324fc8d)))
(br 159
(k 2 2 0x4ac33d25)
(br 146
(k 6 12 0x3122664ac60cc54bc6d8a6a3611b36c8f08f2ac4857b097a422ac638972ca5bcd3121282264b28ab29a54cbd9355ac33d5f)
(br 85
(k 5 24 0xa14dc5d8bd18a34cd997b3124ac6797516a60ca093529a4e4b595312e22c49977)
(br 111
(k 5 20 0xa6aaa4d43a88f2f259cd19731364bd472b65dcac89317e54cb58cf)
(k 8 32 0x2aaa88459526787534e4d46d86d81fcc730659c588b994e33ccb2969789796a18e4d8b30aaa8e61cc506316d2a22aa6297b25a4d4ad8d7b064e44b9961d459a6e112498b99761374bcd30db23c5044a87d2b26544d88b0ea3145a9452f459c2642142024c98e5a496aaa27256896ace2825094d0855e41a29696626e5a84dcbd5b4214bb0ae94a4b4cb02f5692aa505512da2d45d8cb3ae68d4715f5ac2724ca9227269880a5628a468c5085042a6ea8a420cb26c5295125a2a4498c52ba19cb14bc1a6a69650fa50448453a5612a4b92f18e5cc2154b0a590a2354904a94725e9c88d2ca5749916225a404cb33c32c294c723c2b43884848d14a6585692627259c9b89711a2849912f04718c8f1011cc29c8b0cf2c427250501524544d116a2ecdb46c18e65aa62aa10123405299624d514dc539491b623c26459ccb16280a362d423c4c95211e699834bc23d352a6314bf))))))
(br 134
(br 103
(k 6 23 0x13905a95b23e9c8c528e979330d328e3a86f24a25c2cc9505b8970f25449698f5d52b46ca98df11b4fc2a4b130659cac8ab)
(br 141
(k 8 33 0x66d3917e29c3098e5c46d89926648ceb9250db5fc4d8b551ca08c51a21b6a58d312a4ac588a49b328e2be34d4d28252c1b334c6887520251ce58955a5390876dc31da318963c958a39661a62dca28a94b46cdd70912b6cb8294d32d42945e9632024ac3aada2921d45e8a52562448091a06896e34d690c22d4eb88d0aab12b885296665c959262f258826c69a7252c234c716617a549b22be2f4b69492024b4688a72563642cd970a951c17a264c724c5885e96abf88094d2ea52c6c96113a524a28aa96a2beb88549623443456306328a95831c915759515f10a4044e4b71266d8438991265f8a098a9782952f1b61a221c26cbd14a2ee928952dc29ca918a25aa888f97e5d8554a09772ce2ec5ba469f8df)
(k 7 21 0x5d8b705f8b712f2ec9485d9a29189593214ab397b1266f88b1362665589695752c1a26fa723144bcc704f04396e2651f2c60b752cbf95b25a2e897aa625e95855d1f2544cd4d28a11ea38931254fc544bf12f16e6f9b20991392dca29b22d447d4718a588db)))
(br 143
(k 1 0 0x0)
(br 146
(k 1 0 0x0)
(br 98
(k 1 0 0x0)
(br 89
(k 1 0 0x0)
(br 169
(k 1 0 0x0)
(br 149
(k 6 18 0x50494a365f4ab9872964dc5ea8a14127e808b499e214c38c2abe236d78b526ea69230a39234052d2920b726e80aca4d4ce955)
(br 128
(br 153
(k 6 21 0x48c968969812ba63c9b8d957cb89572b25346588d2f62642be4bc46a36948d316717129a2d4ae8a6a5a28ebc8990bb26eaf8ae91a25ea28af9471a694a362a2c5863a7226ebd8e52dc5449f1232ac48d35)
(br 71
(k 7 26 0x14714a1d43f88505557c4d8d317a2dc2dd671471e4d59951512be21d2331c294b512a564588bb05892316e18e4289913936413c7304e25a3182a8bd246364658b117e264a946cc1846cc756c4e4b530e9781514bd1b32e5ec569452be3643a98e2d44d8972ca2345d8d32baa5836cc74d4728ab)
(br 156
(k 7 26 0x5ba5e2942a4bd16a68cae851cb715a29cbb95d34636c8712a4844597b3024fc25e63a6e2c42d41d49328e6bcc08d3242254588a492d2d624caaaf60ea6d8ad19622ccf0cb2fc35e678bf75c4bcb594516a25c9b94729217a254588bf2821c456a5abf830a4396e5ac4c88b17e52c9093f3645dc6d92f6ac0b2378a89b6504bf8bd12e344459768d935)
(k 8 29 0x9f9750b709d0bb5044888708555c538b485b89312a2c45914216ed585b91ab38470bd16e5480d4850b75143086f1261d47d0c498ea58a695a9788b2f605452131d5528a9fa360cf46cd32b209f91b485232822ac4b96a01f4a08d12dc3aa5e2b4b28b52de8d94b2b2254559b20c74bc9900de2dc5290a08e5e8d10a52b51b0a51642365b99634cc716216e4a8368852ec4fc678973022942496a14b2ce4bd450ea2f4468b11a2254990d32fd290ad98e514388b117e5444a92316a5acb08aaa5e12631d7b11b36431cad30e1524c8638bf246c98af9891a622c678992a22b45a95912a152979872f64283192e236b7897a821b246a8e06c95546c55a4252cbd95f12a60c58959282155242e49b713e36c5a8ab296978a59a21792f64fcb295f2828d9a62fc4c9294dc2dce50c70cb52c9b8d314b56ca396319e53535))))
(k 1 0 0x0))))))))))))
(br 131
(br 145
(br 114
(k 5 13 0x389412a25749691926a16a4d4509252644949aa722e25d84c9211425585e89911e488df)
(br 111
(k 5 13 0x5886314a1624399610e2c4d10aa962288b88451626c89293d0c421d350d94a449899)
(br 148
(k 5 20 0x55c6397127a1b25a94725a6044a84293d2eca88d8a822365885d93934c6889923252492933)
(k 8 33 0x2da1415c4625952d65dcab965126a5a362eabd95117b5641fd6f0bd63c6385ea322369a8b29754e49b8caa5e54c2453d0488bd88a254bd27a2c420c8b13a314314a08b72ed210c71652f49902ec631224dc2ec7723616c658a718e0fc4d85e89605ea7246ca48995948688925446c244851bc2f46889e1391bcb131e698214d32342dc9d0699761bc63b2a0b146ca91713144b5511061768c9354cc3149f05905b9390b21e4bd14a5045098a43468d2d0a532a48883043976338124bd26c1a65e9522c20d28c6345a334caa88312231c4586f1268d89293914431c489321162aa494c0a720fe968869a24cc12a5eb3a2428d8a5932bd890aa214a484b583ea722dc6890d24a265893640592dc2588b0d90ce69890a325e89f12f24227c4bd252a23144953309925431d2d26a122ca8a206734c8d88f1064d4458c51965896a1532ba6d4588358688a918c46922998bb10e2729085ab1263cab))))
(br 141
(br 103
(k 6 19 0x16529a25a2c2a092531e22c34c6f0a916c494c521a34547069a8e8086fc69a829c8aa9a34cc1328194d2723145b98f1164d49996a1229b8a597724226a434489254e424537139554c71be1a640529)
(k 8 29 0x5d9254fc378852ba29a2d4ae9712425556714658c4b81796333a9993914d24a4b57529666c5353526e0c61a65e88690e284296499222e2dc90112514e63c6f9761763b82143097a908b28b52724343e8a11bc34c3648728c4949b97b12e34cb295d14a4d49f9792d64cc818b53142c4909960d117a498630931849f9b918a5ecb2877176288494872064d49904997a9485a92917a21c24d030874e45fc4c9293025949aad63146f8bb266b382f45d91218c658851522745082248720c534910bd0c4244470ba4344dca51252648091a1765b41dc4a89710a2a49a9210fa4948337e17a0ee9699d121364658c22cea69650832d4ae84b49a89d242574770772d4a092537e1f45489334c2e29c93326a4b4b2ad21a6bd84ccbb13c28c870b52664dc9285d84b1dd8f0345672ec4998924a4e4b4a521061dc8d0d30fa16920daf2ca28d3f13229a2c44c8b52ca5049c9370d3485012dd47))
(br 140
(k 8 32 0x167282809650f2634bf8bd5ad330d34b44882ec2ec5b9a632c2e8795ad5910127c34d4b18e0e67285b13337c5047294b58c37c5ea7a2b2928a09262029081ac6f8e5132b58b5b3a58d3705b8bb2acb39bf36666cc79652a21745196324256d4d2ae24229a81aa6296404cf10e09940c20cb72a64f432cdf26629c4681ac90a6a4cc1744847129a265671334b4484cb14b34459d592b662c9e8999be2f29b899a4a678e502996e27cbb1b91a24849e899ace2c8206658d6528909412662dc5a8e53143144c8e527a234a98a5266478ce88514b494bd95b0a59a22c4449a1242494548a74b42d83e9162424cd8b10323c40c4797624a62896b6e242244e50e526448481a7e2423953d0ae8e552c24d5b09168c53933133504588499a63443442d8b25ac678b74dcbd21aa38b18bb28e684c0941167404628b518e54d29)
(br 144
(br 83
(k 5 11 0x33c3e8a125e2142c8678819392ba2a4638e54bccb0854fc478bb)
(br 151
(k 8 28 0x67831c479292aa5b46295d5e48093f28e214a893916d5bc7284954b14b1f4d30b52d62a40fe6984b4948095140c6b0819512da35a822a234d670548d952c5cd4130ec581c5032de3783e89d162162378d912a2142963388528e28cb526a2d6a8827c508790964e4aaac634c478a32a62c4c51391b25b89696d4a46790126c52c4e4bd0b251c488e510e1bca8854a4a34c5b0870b12ba818e1a9a33ca886996a1631f529202394cb03b96727e30892a065449a9292ec574aa98729a2149c9252de4045d92927e394ab)
(k 8 31 0xa5834cb713e2595116b1ac34d9d0b71a65d86984f87d6757b0bd1a63796f049b127283e9964054712517b15b6042a4d32f4489010bd27c16eb59010e6638cb4fc49416ea58279a663cbd93f0b72a4b788507d31c51ce51765e89b8850e65ec6596f2ba3945d9015aca8ab209f06b1222145d97a394a8a8e4393501a65cc96ab65bd2530a164b094b2a21ca34cc514259c2d53527e4054718e4e4b69412a661d4d028241aa69f9012ee4d44385b96aca8ad9471524e443869aba5549e8bb4a415d24a744b596f2a6628b551c9f84f95226c4187f202244b69351ca45816a698961bc4d9392de62c458c50e61ac4f8a39392965b5632a62965b8a890a5ec6599e13518a4f46bc302ae98a5ac6589127ca88a928211e698a590e13e5da8e65492a0613f5ac4594d25220c4f953176394ab)))
(br 148
(k 3 6 0x1761c4d3156978df)
(br 128
(k 1 0 0x0)
(br 154
(k 1 1 0xdf)
(br 168
(k 1 1 0x157)
(br 159
(k 6 21 0x54d332065f45e4488b11323456b1556cd2f0d115651897881aa6ba98134c5d4979b216f40d4113309340c6893e928df12a59cac937)
(br 166
(k 6 23 0x34c1a24f8699769988b3121a6c79770d931463c871262ac6386285e96e6c4c09ca1a627c4bd7926656cbda0616b34c8692f33c5c5530e5505252ea5b4b3939)
(br 178
(k 2 2 0xb68d3)
(br 182
(k 2 2 0x5e971)
(br 196
(k 7 23 0xe525e2a4605392f437872ac604c9cab096e72c58ccf12f6541ca58b622d24b5710e52ac37cd10df54c1761a621c9bae29786294a2c2a594927227c5d4cf2d25f42c654cb15641b154d2f2d63956f16b4f44bda1302344ada0692957)
(k 8 23 0x2e234c17737ccf17634cbd8999b302f53712d5b196176318ceaf6a38bd8d36e422c628d324c4cca38cf5ac5ac23d4719e3153d0e526420d9505bab23944dcdf27c3944895612d51cba9950fe2649e89cb426c4c08d155c33d030cf1321591a639447957122cb8962ac629493625848199514714734c488ab206b5a961122666c98f2f2274548cf04f1b233cb110e2e2639031712e6344df14b6ec2c4c50b14f5530d312631c5a89b2ee5ac4f89b96e52c4e9950df19652ccf15631481a8292828221a4898e51c2c4b8aa62a655865ace69899a7a31e5d89b95329658c58c5d93736652caa8cb90e122a0af22e29e848aba176b08d12668182a4bd27c2065e9ca4e52f))))))))))))))
(br 129
(br 169
(k 5 16 0x679225545d8ab2ee4d4ad8990cf4fcaf8e52725346f949)
(br 158
(k 4 10 0x6f8c72c260c9c92b25e59cb5829d4725e37ccf)
(br 164
(k 6 25 0x95a5e174b89631162649c8af93930634cb994b12e0bcb19795ac464b388d2d6658872de5dc4f8ab2ca574ac95b2664fc6f925)
(br 85
(k 6 24 0x18a5b4c1a5e256b595128270cc08bb29a22c4dd191254fc66c90a5a19eaf89fa6a32e80865a6623c4bd3913737c5dc870cf26e25caf8d11324cc9f8df14a36d67)
(br 140
(k 6 21 0x33e21c4f8a517a23c4b52118a564b0a8e0ac99629c3e99e9a863a6659c344999be0498db2be484cfa364cca58c551ca68b108727d3706393e928659012961f4928b52fc5d8528c539419eb593f10a2fc9b8b31be59d2b)
(k 8 31 0x2724849a92d1a21c4c99592d64ac10a265011362569a96d2be5cc5ad2d2ce202aa9bf2f2146638ad94a2726d85197a31431cd12ba10115252d1b2f214a9693529a314458d116264c95a6e2ed4713e2a2162628bf14a31c46d7914719e554b39322d64289b9a217a2c4728714b410e5296b2a233cb69354041391068d9264d8808c727c09946cb1a8e4d4af96f1caae8a08a3312534ae890a6a4b45a89b1a26d8bb4bc14e5045a89b1a657cae899272a396726e2fc688a509b242282528a131657436d792aa2a24c84c8fe2345496b18a2be234cf4bc4bc9b92115256421d2d2d626c6288311a6384e51b19e405350c72824f99612f504b995f26e9f833c27c4189b97a5cc5d8972d6628439a6386a691b2b6909412f6264af93f49436caf8d116a34c242978791221744188d31cb79591212c4ad897a7e3149a8bd23c998df))))))
(br 111
(k 6 19 0x21a2565285155c53824d0d51c2fd2f27a2c42fe4f90d1ca2ed5f0ab2324c83ea6e13e1a64c9661a2434b70d92852329a162948cf)
(br 155
(k 8 35 0x31e464aa86788086da72af8b517a272b59791012542fa80a96272589710bd67c295830b720228d21121504485252aa296464d118a23259c99a560b309334d192d65c4c19411b6484ce95518a5fa8e12265a364f44f8ab0a38db4644b92b26648caa8a1162574a59ca2464047293d27236d5708c8a310e2d4a598924a2f44f96f31c38a809a62fc65a5a0e56545194b2e233c9c95f256ac82dd1b28e11272a6a0b5a9618c9c9512e28d8a13864fc16b28e5b99f0de29ccd96531e2445fa32b39810b74b44b583119344a0846d2b4d418e2fd1b19eaf95904e49d0932a44d89511a4d5011622ccad92b17e344db14732c5e52515627c99a9a09316e9c92d29a4cc559b216b2ce6ad3925a6c4589b732a242a899711a2fc6d92b2de346548ab2964d52f)
(br 156
(k 7 29 0x5e89994636c9082f46294d1772ceafa662ceb18434d12bec1890a520c6a8286a8e10d3123149a8a710e24c5f9b2d585f85d8be96eb9ad633a18ab9aba9788099e2d62ed4b302282b284d90d0452dc2d88731a5c45e98926a31499a922d213359dab32631cbf899a6a10ea094b16651c3b8cf1325acd310133a59cc096b0ba5d45949517e2c4908bb56c2dd2b1ca55c9289f15654c9e923)
(br 166
(k 7 27 0x31c59c62989362654af9732820c7435012561ccae9514bc544809a65ac4bd3325225257c95ab60b1404b09411474ad191194842325dcbe8db091152908b12be60cc0a8e5c5251332b62329a9411b632e928971292fcaf96b256b185b81a25b8bf4bc6995118a2a45ea1a21cb593514e4a490919116594ad9252ed1b2a60cf464909952a661c9994124a4fd2d)
(br 159
(k 7 30 0x4bcbca1a65ca8897aea306b38aaa6625e3795f2d65946d9210318d91262d52f1af31cb597b14110a554aeabe5248c8d32ca808505014a44352526a25d1b0a356c1064045e92f2465941bd0d12e8d8ae9b218e2fcac95b1b6318519012de4bcb712525e4a46ca422ed470d34b44bcab0908d32ba8099e2fe554ab92d27c10a6792f1464ccac8909b24b52b13354c9e963)
(br 103
(k 6 21 0x40425e52ca90588d119c808c524266c1f4db46452c4f08c8ce30897a1aa38ba8de152b986996157c2549292f244274970e621a52cc09612f25749492129225c9992b24a428cb)
(br 108
(k 6 24 0x32c92933018cbb0bb5044054b0bd2825485da460bb2dcb394925a2f46285d0e252c8746c4349109128d2f12f5642dd5312f2662644595b25655ca893e1471694acae95128229443a5e27c2895b4d44ccab1ca4f494921)
(k 8 33 0x1552e226453863aae2d45b49332e488b10d319cc48c526a36c2666994117a5ba36019d2f10d2fcb48a310a674af9af32e5fcad96b3022321812f44196b2f2a5a4a2e2ba8c7ace11a464db2ca232282438bd3025fd2d0db25e48d3331c4653546d470a384f494398a31b625c9a92d18a544659ca0a92a24b4c4a8e5ac52d570f234458a5225228cab93e011e92a36a392d2f4caa42025e548871465292915f214c0852af61612a59504bc85122528a930222c378870a29695d31c0b70de56c5f88757c309410e26c4505610a552cae98e228951191a6654998a30b757c4a87312e5a897a422e2b288d1628d95926a27c4ccab40431e0d1435672661445e85391e0de6988696621a57cdb10d4d4a989f15614746c969592de54c559872ae91a5e1969492111656c929192ec3953d1010892f4518a910a3446990d2361411a22ccaa9592de6246295127a4a4699212929794734661c9688b2664948c9762fd2b)))))))))))))
(br 152
(br 82
(br 114
(br 101
(br 139
(k 8 26 0x7112e57c2d4a901c463b3e5e55f12e23c408b515368c67c6b2dc25eaf91a15668c9b157236c7850d652baa085b95b4b40e6adade1331148d9773025d44894f5544e46c95716a4cc5b04b8e25bc4789125a2ac5f8370d65e5450bf4ec2d44697531e56c36454a062364d93919f4acbc89f8372f274543276b685d88b10a2344e56f34625cd285daa651c53d5b2764ac8191f1572044789121c1522f85f8a78be5b85a86e0be4396d0a967c9991f08d40c2353b14f06a2664793616e54c3889b276378a99472b2a1af618b4fc5a81c48d116cf85b05f0e64089b03a13d55c8513f0964ad1f06b2da29c4db6e27ec18638638e2af85f89324428aceb4627a51cba92b23e5ecb989b266c788f90e2beb7824463a7e5b4958b54bd19)
(k 7 28 0x99855cc19752569f95621c9b82d44936c215471372440912153357c23c8b0ab2fc8f82a55d2524f448a5e2ba5d49e9c50426c43091f2064cc2ea4089112cc09455042a44589792221c5d06f15238a324043e93b29e25e624b68b2945504a592d16f25e286afa322f28f937061202514aa9571422449b88709753c978c736c2d50305394f36c7512f11a26c9a88724c9d85b97e8d8a390117e1ec1f89496e2acad099a029c8df))
(br 111
(k 1 0 0x0)
(br 81
(k 4 12 0x26cb72364ec5692f1564e454d0308b36c6c8b1)
(k 8 35 0xbb12308d0e28b86310e17e5b88f46c9989b10a30248c2ba8d8c58b2a9e4b4aa9592a651c9e90a08562cd19731421c4ad85b29e2d5570d629e5d82dd2327c2ed3f0a724c56c568e62fcb7a2e52c2fd3b26e6389db120fe2dc599b60d909b2149688d8b6136438638e20c750ca793f1fc2fdbb2a655c2fd3b35666c558b104598e27cbb45c45d332564dd3913918e8f86c49e87727e50d1717b47c558931164cc6c9525449a84ac8d95b13626642847d5745cb714e11f1e4ab88b28e23ca097516a27cb30b72ec25a639b609ac486d92217e3b8ab1268c823236429ca12822d45d9592a2af837a7e5bc4f85687b29e55d3306622e2d94b0ee638b32762a4588ab2562fc46c9308c98e4a42b89327202a5094b1522cc41887156478db26eb08808ae8a7a2e5149a86b252544a19232de1cc45cbb23e36ca593b31c548b115697811a2a5172326244b89b0c6214bb88716636d1b2724bd03))))
(br 111
(br 93
(k 2 2 0x658bf)
(br 156
(k 4 14 0x69468d2f256564b78d313e4945b9532be4eca2923)
(br 148
(k 6 20 0x958b542c31c55ace4bc588b316e12e698126188611562657d28a5743a885a962c4a097e23e32d252ae5c407927d0d2a22b5232664dc52d47)
(k 8 33 0x14e21d2b30e214509770cb2444584896653c2acd348c6389593e17e5b8a3a4a2466343b92d2a2ac93327e4dcba9670aba464ad2f1462c49e96315a14b17e4385f9562cc5a89792628e63a3e1626c93b15f246284c694f0ba4344b41e55f0ee5f96727e15a8f8a38a3a3e58c9908f97e5149fa5e2be494b50bf2a427a32cad0c727d3b12d2de4fcb09992822fc92b2a14e4f41964381e4874b481848a8a30e4fc9914747cbf34621453c9f056a5a9d88b32e9583b8cb12557c9d8a10af843a5a18c9185b0861ec3987d2c62fc5394f16a4fc549964d49790328a2844589d12e9596205690e8f89329e57c328af91e1f44189f0ad4ac3b84fa5e18e9189b1322a4d90a717e5584882445193d28a1cccb16a1a49f85393221450843a761032fc3fb0e0bf21cafade10e4f85f92e65d2b0a749421cab1166989686927a5cc9793f15647c5487708731c6c89f2dd0b))))
(br 129
(br 139
(br 95
(br 86
(k 4 7 0x25a2764e4bc98e40458957)
(br 90
(k 6 23 0x23c23c2e9372a625c4e96309789313a8586126501162244c083aa4a55c58d432762aa5c42aaba196968aa93e2f650cd589f0aa47c3ba720fe27c2748334c5d919)
(k 8 32 0x9c853839922438810a91060cb27a2cc4989d4e43f81e5655ac0882130227227a6593704246545082314d30835d4409320a94e52d02c49c952a988118e928658ea2ca1229e93e16b19642cd32c66744f92518a1d4589750aa27227c929752b61547925a2e8ae899139274588c52da5d44f821c978a928655ccb1563148595b2325049da7a2c69282c53928a968751c44f40aa5494126ea289d2768082724942988109669922464318690ea4fcba8438f229cbb16b0992721cca912e4944e93b1dc164659010991dcb187512e2ed1b0859525d48095d6544f48d0306264cb4e4d3216464b187f0699323885d20231410e25c5587d0fe1cd452a434c9d2763084b41c4438314e41cc9127646c8595223427e1c42e85713a234488b15149da02152274a995727e0fc9d8c511a4943a92d184122549570ea5049d86393aa19191195748f)))
(br 99
(k 7 19 0x2ec27d0b092ae2404a39332d6659431014e4468285451b246ca989914321626434d552da488a28a7a86808379762aa54d394bc1761ac4f8a916a404cb25c34c1a6a788087529c5d9960c553cc792e0f2d7941232196c389ca3e10a2a84f85b2a421c9d0a94b447c6b4f42aa2d8978871bc8f0a792d25e2e66ca7a4948591b12d154ad)
(k 8 33 0x56834c0f25d8ad11a4f98f216a79370c24cc4dc4b90b3648f8164bb59c2b45f0458f26283c8710d6234a904387927c7732c2eab992d0b65144893718a494a988d0c2588439561592144696615a34c7f13a1522444b91e1966886596a06998a2b53d26432d1b0459431762049995703e164508391223644b99627c4fca782de4397658c4da5e0b25896d1061764f9a616a3b84d8269a69e83094314c19643956196162699a21a25687b08d89b13e58caeafa25e4f54126e2ac279552b23445892523421434cbb1fc286429661b25e88f05a89b29e67ccb2c63443f87b11e22c4b8bd15a8589917128e8c82d4d1274a7)))
(br 156
(k 6 24 0x8f82449d96d14e55cbf15234c6c8b514f2ba1c12651f2da2d4698a731c47cd11369789712f1524f854a8a5941bc68a8e2769f86d9474b44ed2506f13255953)
(br 159
(k 6 25 0x1962ae0e63b895897aaa858bd0c632cb18aaaee2eca98db13e2ac27c95a322324ad4304c93d2a6698bb13e2aca71430d329d2d08599646d3711b47c2765aa4a14e5697e2146c947)
(br 143
(k 8 28 0x4b4265630d90bd11e28c998991b2488632da4d43888d18a16a5484c93a6384c9b62ae418554bf0ee69cca9355d45b446d2d1b2b880394952d27a53c9995725e639352b45cc5f976216958ae85a8a32f21c49989d5d4b18bd10a2b49689689696329e235250de27495a164f8a792f08f2d54702449934e1f44f98e4d45499b13a4ac9696512f32a69cbb96526e18cba86595a22c6892b42cac8ab88f336a9947176a88554a889f0992d50b2ea364588c5256344b88bb2ae51c970a929e28cab)
(br 163
(k 2 3 0x25a67d43)
(br 169
(k 2 3 0x2aa9b957)
(br 171
(k 6 30 0x25ea28cb02f4a90ea34d2f27628cbf1a222c34cb50d31064644794e10eb696508d1065955d46c46d350872ec568698ad3644ec9712f2c62345d96f1962b4518f64cc4ed4314549428d2b27a5645589f)
(k 8 36 0x1b226e2762ba5a88d32a6394f14e2a5550bf5144589d0a320c5152b2025444ed2d0c72b431c8f03194f31c5e8c391e5c4bd831ada28a4385e94e25e6c95b02a4991fc13232c31871146234698a490121cd396d4bc4bcb59b626eb898e4885aade4949685bd0b33eb2818e2a4912fc928b50bf4b46c97518a9d82d45f88f554b788714e66cb18d91d429e66cbc96b1262149688b1a25bcbbaa25685aa6a16a4181bcbf0ba21cbb0a74ad1b0a2951032c2793b30e1f58d202214baaaa28cbe9c314f2a44e9b11b25c4b785d0e602d4996550129e4ac5d89b2c62f4428710bd17439842b8a19627971514d3a3610ea0a5e17eb28a8a7a17e9695959c59c6399f2965dc9a9010b198e85a860912fc5a9351a63446592513a3643a92d0fe214568b118a1bc971372ac4ec85a320530c5aaa58d2f13a4050b12e202a1846a9e22ca89332ee4ac9f))))))))
(br 108
(br 153
(k 7 23 0x568cb0cb1523143989904ea564e48091f1432ecb70cf91a18c6994e4ed3d09ea725d45d9621bb4f44f48b13a4781542e8792ae399631564ed670cb1232be2f89ea7e31ec594126e1432dcbb9372724f9635140e634d5732e4ec3184895296813a4ed3d5c49c9a506b514a39652c64b44789931c176afa368b8a3252554a5925)
(br 165
(k 5 20 0x9789298d2aa23eba89b11e4ec699010c746c27663a5e584a788da7e3150b1964e49e92b)
(br 81
(k 6 22 0x25e6384c87510625c4f84f9374943f8ab08da6ea299b13740423d2f0d169431cac9670c24fcb5a8e8593511f57431d291764ac9c93d)
(br 88
(k 6 24 0x2dc26e46c9696124a53865a9e51c8f96327e1d4568551662ec0de4b9952b632c4f4731764fc568792365b85b91e17620c7708f2a42b49c87727c46d0b0bb23517)
(br 46
(k 7 30 0x1761a60852ec6982c8a79392ec6988327a55cb70d35bc2dd410b748d452ca2b42dc284bb2362a449a5a20215a5ba6e06596e34cc09432dea28f228a6291f12d15a1e49f12d4fc4589699f10eac8438bd23c67434d391524fc478990ee2344fcc525c2dc9688313223cb288b12e25e6996a8b896a160915646285516a25a3c90b31a184a293f13e92935)
(k 8 28 0x10b0b2a024c8cb16a314558d311a2b4b588b06f2ec18ca72c24fca99472b225ca1831d2d4944bd392524ac42c16d0cb2d4a785e84f0f239a022a43f88d0872ed2f23e32a5692d2ca20d1b1a625c959352ba54c949252dc9e85b82683155325e59d5d15d34d3912d1dc2dd950ad6e4b588d0cb0c715322c6991f28e5cc67d430d327ca792b09f5ad3913923c4e823c6b2645d52f4f40850852ec872466ec10eb1b3e33e458b312b2644e84c92f31d3915f58416e9c8995ac4e48f09796d4e44b88f2ea56ca09432ceaba8a09d25e2dc6b2769f8176ab96e3c8b596525a9b8ba8404b72b65dcb19292ae4b42faaf97515f59cbc84cada124c3957175504b0937035a0234d39256978af88d2c220cab88f0ee16ecfb7229eb58afa7ea2837aca2b51b06b1760f23f88b0cb34ca18972ca574b509c95325a25c328b70fa124870b226425cae8f2184a293f49517))))))
(br 150
(br 128
(k 1 1 0x87)
(br 161
(k 1 1 0xd3)
(br 143
(k 5 16 0xa5946b18b512623c5b9a732a634cd94f1064e495971)
(k 8 32 0x1bc9b96b2a21d4c18db2445693d0fe59c2be8daaa6398f14727c558b72325d49f8832e22ecab92326653c95858809f2a45882e92e185752a6699b115a658770fe13d10e4eca795b1564643b8750fa25c4d9961fcce87b29c59c790569621c45e87f18e928302489672f22c42e87131a2d4958bb2c61a6438488ee8d816b34ccc8b52f22c4308810924fc8c9221d43baea09134d250916c43c8ad32c2ec6383d95254c972fc4e895810e2c8bb4ad7507120c3b89b18e2f46586593e3445085d8ba1763c8ad2dc0be10e9e96e51c4893f0ea27c0be9e835ad646c3c9962364e85bb3a6c40e52515a2d48517123d1705b85da364cc9590b2c652cd30ee54c1622fcd30f24fc428db29659ca885dad66c48596332c478a331251d0d0308439370b12dc2785d0d61bc2847f07f274d2854cb14944ed3f0cb2fc1755bc6146c4d827491276524ba89b13e639a60588f6698ab10a5a87745c478ad2a228d39))))
(br 141
(br 143
(k 5 19 0x152df9a510e5450b048a326d82ea132ae88711a4cc458aea4a488bb29e1f4c758c5b88326a2b495939)
(br 99
(br 86
(k 2 2 0x40551)
(br 140
(k 4 8 0x388ae9229793b3024dcb2945)
(br 139
(k 7 18 0xc220208f13680952a28405452fc9d9251650995555d12f2eac6832d010924388092e04b152a296110212265b020615742d47915d214bd9430e2314cf84f10e604751b51b5515630c5286514b0880abe9c8a78bf14232cbb0bb30225c244cb11e2a48d)
(br 177
(k 7 27 0x28210b2f4404a916e518a11a22d40fc9b08529c629354bc2f8978fe38229cbb12f1d417a63caf8874bc998971766e44359d065ae6ba885a764949a949302594ae880a72216404b58d124a1f49c897266604c78bb292594a310b1d42f87f1dc2ec9b91a0c3a5e5e46896b5146288d0be25cb29253025d43a935276ab94f)
(k 8 24 0x17109ca5e9d85f8872824cd0111a189184bb830952284b28851371455ac388a726650432c1ac8517a5a84f4042a25150127e4ed4b13a3b25d5710b5b829c852c9c88509e1f4518c510eaa8ea4949a84890132a4946290b2465949a9411522722be488afa165949a9232b62f545266604a8a1a25806e808992824d4aea5e2aa4e4752862a425e9d92215d3565c4a8a5e4056711a122258548b7099404a312f63c5545150127222c9290e2766d8aa8aab16274cf9712025f85f6dc07f065a5e548964cc2a4db36e5950112e6049b85f2765755705152f4049496527e36c4b880b024944bd752765744693953c1015049492327229ca188b5145a9652aa2ccae92526a234bb)))))
(k 8 30 0x8342c948750ee464b890127236c2e652459aaa4ecab8712e228c54428c5389b2d4bb145216428ae93a2ae34d350bb28a404514a71a22444ca1a29e0c61c45993b404508a92ba1f4628991a29ca5e16742d3715a0870b70bb2d4b289b34c2dc770b71fc790811ac4981dcbb2842dc9918a2f2688ad03088734c9101394dc5a99f2161c495896d589c87118462929176114599a61325b84f0912043b8ad2fc4a429c5f976468498870a61d44087d10629cca9250921744d8d118a05a9a6ba9391026587115a1dcb109c84897e20c4d88710210a5d9a61dc628b11a21ec9d1162ba0832145e8610ee4dc4ca8a1324893316a0389251a6204a19764dcbf18a2342fc5b10a3d82dccb0ee2d4998991cc0ee9d9665bc20c4f0fe22c4d8932a5170871552dc8f02fcbb16b2451726e0f2588a308342c244a916a36c97)))
(k 6 22 0xcb05f0cb2bea29390b35bc4e47f0b727467cb7aae13a5153f2769e82dd5d2d42dcb145c948c8a1a28aa394b11e28c9294f)))))))
(br 72
(br 114
(k 6 29 0x4682d5172a240c8086d17e2342051b28e2322e925242658d90db2062c4ad11712646c8c9361569187113a2146f86594622e8f880966232638a115120647c8c89d1b22c45991721c45c4d8df1662c44ec558db2749f)
(br 111
(br 129
(k 8 28 0x494cb28227c9d89f87911624ab189094e5444e8339521942c6a5966504cf0972422756d09d51c0ead2a32276d688ca9a2da5c4484cf0b14645254d0b52cc274651a2284d30b31a642c8c90a1262d4ad08f96a1d434d6d26e5742a885282464a894d6549e88ca8a1962424f8d127a9583452536423e4bc53d0b4945482896a534a092b0b55ac2e9192fc0ee1d54d27654c2fd2f2162b447d9510e28c9e92b1a23649906796629c5185a95a21ca094727619e8589f11f4fc534338a315a4c832cab28419c599520cb2b28f9b22429585591613d0ea558b52fc2845592134d55)
(br 144
(k 6 24 0x5ccd309d8550ac53d4d32c28887012ca790e4ec4095d4946d2c4188751061fc26c9d9562fa568650ab21429e2b51f0b54fca58be90a23e9799e0aca3e5a8bf28e8c9370d313347d570b52cc508bb)
(k 8 31 0x47c58a3250ca793f26628c6795f27625c4d8a728e09da3e2cc47d2f2a257c24d570964dc5b54725629c4d8bb09714e4dcab464b519534ca48a11b211f16a19c9f9624dca390d0873445087d15a53ccb123067947464b51b234c5683a97621ca98a327a3288c8cf0674679675c41887f1a626d1908b1625584e97615632aea29c9b94727229a2a886a5605896a2fd19174508ad0d41dc9e90d27c2657d10d1755f54511f21a4284f89d494aa81bcac93f2e65f96b0992ee21c678b39564945ad4b47c5653b0872044aca31362765c43f86528a1a4a48bf21a4ac9714b2144f83b9a20b12d4a713b34c5081444394f0b20c45384f21a5f9260439b2ae99714f52ca2853ae64ac428a113e34d23058a9e1628f92b12527c1fcab13f19eb38428b116aa88b594d51453cc389323e27d2332c2fc29ebb8a715327e5a962194535451422144f8ad059494a18d151d0b)))
(br 129
(br 103
(br 90
(br 133
(k 7 21 0x17124246cd283f89087525ccb0cb28446c570bf06f5c4809a70d359c3c8514571744191e15d25e53c9fad66242e92b23e6945048123225c5894b2644bc4b9b604097e1e45092f24a5542685d45cad11b0f227c4783309e25c379591b66383984b91e4ac5753b1212b458cdb1211715154f13f2844294e24a46c9594b10236cb394319647d2d)
(k 8 32 0x45d8962c6257129a2fa46c638932645c5472ce36c46c2ba4848d99162cb394528e2c51750cab8ae8db50411646d3931e5bc9695b32e59c4287b15654c49881242504ac92528eaa890a9622e4944ca6622e55ca39214ec59455d434ac51453415d452a49d9412ba22e968831b652c95ada058aba495432ae554998db2964ec95b4a2fa36ca99592ce52ca094710a4ac96a7e196494a68c5aca8f8ae94d2ae29a9094512151c4f93b46407b2a49fada13946cb7854ac6c48c4b1a1d456854a9a2c6ae92528e47c3c89d4bc22e5f4a095329a53cd29432ba59c3d82cd174bc638b1264478b190229c95959030a5e429472324b4d3))
(br 140
(k 3 6 0x1965354522e47c4b51b)
(br 146
(k 7 24 0x51842d2f0b345c53897266be8ab27e32c22ebe8970ea5f83784cafa5646588f0ea58c5696247c2b54b0bd50445c42cc74b428c5512d3442b4a58c618e2b47f1211a66949993f23eaa82c5172425dc6895b15a4cc8f8a34e42c4c684bc2fd175f45154b17456834d172769c94116b59434a9cab231a4084ed714b45e4932665482e8a90be9629089334227e5e89f0ea31c6885193a2b48d)
(k 8 28 0x2662c42b406a1a54f23e484b18ad46ca90c73442ae31c4b94f0de54cb395927a535512425eca384b8a592131d1f1560cb5545595929e4bc9e92d2425489596511a63c4b83926629c9694f09e21c2f45d2a624ca3a8a15648543214126484e69651966c4999532b251ca927e2f4568632ba1843787f1a250d3906da8a4e4cb95111620cd28a2b8a484ae89094629e47d8914d1945748511b50c9988d8bf1bc56819ccd9470faa89450924e4d11542364e432cbf2661c4a91323445885f44b86597e264a91062aca08930dea281942a952204ac86f12e51c5897350cae8654a92b51712f1012563294d25a4e4534abaca51c5e5210a6aaa234ae949065196524688b12c65044994751441a2eb68a289785392f46ca30c61fc569172724e8a1896a163a82aa8b9514bcbe853d4527e4bcda89d32a05e8ba42aaa8d95d10b2362588b0991bc4995928e236909410854b4d3))))
(br 99
(br 109
(k 6 24 0x46c4bc4f90b11e28ca987f1364b462547514469a504d5549e8490b547c1328d8ea13a2d4a10e211f2d4ad14f2de55ca28cb26626cb195d59429a4c86546427551)
(br 73
(k 7 29 0x34d172d6554a29ad306544a585aa3e464538a926445d6f05fa364ec8c92d28a53d670ce26c3588d09e4842d49f0f60aaac93d03ea3e26e24a5e9392fc439452d6464549571a25182cd250c629c5084c96a0e28d8a915510627d4d155404495891555b427d510a34e49e85a92510a18c9c81f4a324a4f434aaa17a4f4790852344e56729aa28539a297947)
(k 8 27 0x4ec8d85545a951484554bd1b2102ae84f9a60de3080d49f5143b93d4bc264264bf0bf13a5193d25a1ecbe9211660e4508a90a35644f4ad13721c5ea162168c85f82f49f0ca4e53d24a102a984fb0629a54d590991022f46c89b15255c9c95913a0deb1a5e46c16a4c8c28b813e65ad623e23cb388526e1fc5acb51022a4b189d8a5a4a196b193e2d696a16242ab82aaa214647c65ada0cb1171ec3186f5acb39330f252c5193711f42cbd1172424dc3a96d4e417e6587b29659c9d8772a61324186b26e6984090e26c8c8b590b32e2148f95710b23c3d897aa22ec264872da1329b87523226c554a89028d832ca589b26e554bd2da42c979330de1945989d142344494b52a24643aab22584f4cb16513e25c598a71423444090a13e518ad1322aa3a89c96a1dd4703d93a216259471b24f4a891923e2da2165154d0a3214928992f4ac812d551d42f49285193a2145089b14e2ec8f890a8e4649f0a92048d)))
(br 104
(k 4 13 0x2ac234bb23e24c5a94b28e42c8d8851172cc6d8bd)
(br 109
(k 7 27 0x8da5e8588fa6e4849d8ab27255c4687b2a215c338870e226c5088f0ab1326543887b16223cb285717621ca928e16a1543888d1765444d8ab2864b465a7e1325549705fae2144a693b1561b44687d13615c338710f61944788728e2ec53a3209c96a5f8ea1764e8a3)
(br 95
(br 162
(k 8 26 0x14f46cc49631565dc9284986f04ca9e0992d57710e8588f1762ad2f272216a689793e55c969530a68de28c54a4227e8c84e82aa5358b42c9c89d2ae50c2496a2165984c91e4f43896d0d32a4468551761964942649d17a2d4ab93e13a558b125a4651700ce6993d27e5bcae98b2c650ca59514bca989f26424d570a72ac4b94d0ab93e13e478570e229c4689727e58c8d89318328658c4989f25e594ad869a024f48589d2645f49289d2ac4f52d1632c5171174656b)
(br 81
(k 6 16 0x15513e13a27c2e94d1775ac5e9590bd2a4568552a285856437a4a2045686514e5344198b48415c5e83b8d94945389715a1549309b8aa92506e339415dc9699f1872a24fc90a7655919)
(br 73
(k 7 30 0xb5a2e4bc2024c89b9572d647ca9aca4e422e69afa2f55d0164350d24bc4085d34c2f89715a2cc5389f1564ac8faaa1d403a8583b80ea1650c39a2e25c34c5d25647c2987d0ea21c328b31563f93d04dc97a161fc5e89f49495869a36004d907206cad61643b94134a65d170f255c8d8bd25627c8f8e22362c4552da1a6a892d24216a8c88d)
(br 86
(k 5 13 0x2ac21c4c86515625d7d14e2d4117264a88bd1fc6c86d1bc2868b9212aa0e4810871769e8329621b21948d)
(k 8 30 0x55c8f09f86990b364c795745cca91b08713a598ab91a5543f8929562f4991175644952d2a24ac908258d91548c8aaa3e24a4b8bb1022720991f43692d17a2585eab21961c84c85ea4a5444b87723629d7d05d4dc45caca761252ac698990ca29c8d9514bc07f1743693224a5e85e8724b4691252340942a90e25e1329285d23615c810cb03e8da26446a4a1024bd3d1251c49f2a426412563cd92da4e46f17a5644b91b14e4b4908812323a86984f84c8de2ac47858d7329625c9b88f42c40a4a1a69693d0a923423c469761d48c9620ee10b1064c84e4a6b16694d30ba2cc5da2e1172648f2ae25c5392107527c5489ba320ab95d196535172649587523247c5dd0b2422ae5e8a712e13e40832c97abaca84fc978a92c68b8a729655ca792154d6b0bd564968bb86591945c1bd2f15350c4fca712d23625825aae0969b8970d315c34c5514f17411e9695225a2a5392c4b5)))))
(k 8 33 0x42ca30a6174379470f61c43a83593250ca28d327a055517154a393e1a69280ba12c3592d1028b8a71464f9472a456c770ea13c3f99613e438830548aa47ca105395628caa94712523e589510b134c4d92b1266c843851443843a5e4acab91928e504909250d629c11c770a9594b993e52445cb12a61fccb14620c5597603aaaa6594514626409e8b92f0f21c5250fe19628d0b145146594b108524252c53a3234c8f13a28a1d45d84c90a2844e8a915624a698811265991b15a0a7952264ab176214508d31661765889325c1b25d8ca02c41bd7112e4cca732ca3855142116d29571524643b87f0962cc5d89345c1623785f0fe24c4f92d0d64848d9a652cb5))))))
(br 108
(br 139
(k 7 25 0x17432a3685d09f0ab4e4b12c6928751a22844e8650f21fc5986592e4cc9e82ac872140fe1bcbb16242cad0cb2344944f53331c23c2fc4fc8f4e4bd0328388d30b295230e69a4a1169e8ab2fc2fcabace17a47c850851fc2cc7506b4cd390f24c813e4c92b2766995715a4fd2f1251951451765884b04b176548265251c442c750a929a4689d2fc5683a8fe2d62c48f16d1521c44787b1666544e8ad25e2ecc70c72151b)
(k 8 34 0x21a1626582fca33065643794b0bd14758cdb98316234c1f54b16322cca8d116626c9f0fe2ac28c870a38bd31c8f4941d49742c17e9295a21a808858ca53cab9394b44b5231324bc5385d463a5e59c9f85052f2ca0d49fa0224a868639163440c21cc688ea1fc4788728a5941d53f2644fc4345149b8512a25f4b688f2de4ec3a90d25a59423d0142cbf1a22b45d8ca2aa63c9282a98e8f89f92f29d1b029ca32b251c8f88fa4a63853926216688a109932c494ad17624a3585d2564f44b8ab21443533))
(br 105
(br 141
(br 50
(k 7 24 0xc70de4ac1464c92621ca8826ccf2c416a28ccf0b52c43fa0218e4b858a7225e9189d92316253c979571022344fc164aea2e434cd81e4b140428d2f1174ac45ccf1021cc469260c4404538d21322e8530ce2023883b91e0cf4eca925a5f8bb)
(k 8 30 0x26e0fa1bd0b04fc9903ba16534830e613f24cb12725f89b0be0c59325f8630ce2cc7f2d425e5f91e21c21c4652f2142c4969750fe484ab86f11e4e5252560ca89929aae92b2ca5142585aa7227212c3485f0e63b8b891a16a2485305a87d102aa88d2f22c4a906b0b220c5d04b1fc0ee5a8611021a49d08717a16cbe89d2ccbf0ce24a3896f14226c42a2e10a06145cb511e28cb284ec5d10e8588b8874942cc518870b524ca88392fc5d416a4055726e31ca59210720ee478871365f5552ca28c810de17e1665a93a03b96a53c9996f14219c2147f18e1425992145c478a310e9c85989b1321028b8b510e16c3797d2c42d442a5627e4ad1933c27e8b976045d7132c2585f27e5889d0b14e40948d0fe2766388b99e4bc59842d2f2148c88f067a1621ca30b516240865a1a13280890a562eca70b117e32c438c7166126549b33422042c4498aa28497))
(k 8 37 0x5fa8e23cb895531a1463084d4944586f27e5044bd4f147594494970a9194598a117521468a1655c2fca717612509f0184bf2a5550de1ccbd1a229cb28852e217e5d9962cc3289d45c24285890a2e29c4089d2d411751cb1a42a18658972a642cb588f29e50c5f94b43406d32c45c9f8690fe2eca697a1c4ce9892769090d10a274539370ca808214a28b50d629d174cc5c4249232860ae86125e8b9892e258c438929232eccb0e6034108a70a712412636a6e9084849288d45c9b92f174ce94d043a422aa2fcc99592324b51729a2cc2fd370bf5bc39a1615545c5aa0222e8694b1014cc328972c417a439212c62ec598650fe55829e21485a2e6745654d0fe9694b2a2484978654ac42c4848ba4a678990534be87b13e2642c4bd17d494cb0c20f29e89713a1942e8850d613d2ca2c52d21c514c389da025c4389832ca1744e8652fc3fa2e10a6792f11e28d39))
(br 81
(k 7 24 0x9785ad4d08128a21c4bc9304b264378309162ca6da1610a688a2a8212633d3b12f09342c42c771b63445d8ca13228a2f4b68754bc96a1a8d8ae8990ea4fc9e92d16522c568d10725646da3e08528a50c4591f1a25951b2aa9c89ba662161b68f92f2b233d1910b51c26e31e49a3e2b44094513650c3792f176564ab94727e4e499a4a092a162024f48c8825ccac97a2ec9d9371b61bc9993e6392b)
(br 139
(k 8 29 0x16a5e89b28a808872f20ea1365a926494408b990128a22c3a9232ba13e8585726e2848d85088f236aa8a684989f0debe885a4a15524c9b04b28e27c3a97e236919372f427c0d4b528a6842b95311b33c0688d2f21242ec7107528432ada18b32d190928612025e84e49d94d2f56d12e29c8348421d6505a97a594bc8cb0ea29c2a48726411e2784997e4e81428d99e1325e8f20992fcaa8409a52aa90995072234ad0214a90bf2d44e84eada90867aa65ecaf91915a4e4b2a5a06112617a4f8cf1424296d13a1d4aaa7a16a2b53331c48c6589b17a588d1)
(br 149
(k 2 2 0x6d91f)
(br 146
(k 6 22 0xa682ba969095f05a97e4c86f42c2f5450cb51c2fd3729e6384f91b25a5942e8791322744b93726c24d7b1472ba25ca094b29e5249696513257c9ba862acab8b127e4e499923)
(br 99
(br 153
(k 3 5 0x9b92127a4fc46d1f)
(br 159
(k 6 22 0x5542d417cbb82a4cb36c50a1626c3c92117d1b627432c5ea8a9786d99f5941025a89d11a5543295a53c6cd3b17628a8ca3613b2aa2ec90a368f865a7a18b2ee28438a162144692f43442c9f10d4e450d2d)
(k 8 27 0xb509d0bd29626c47c8f2d57512e16a1bc8542cab832a9787f14d03555415c8519e40432d471954b50b1956244bd572d446c6594e23645a42179534428b30fa29ca086513a4f5190859b6b280db46d0b17a5752f25aa284052f2aa46490947124594a088b1c401e4c391eb89632029788b2ae90a860bd13e97a722c626c3788714e868a59a20810d229d0b2ca4b44586f0722345e9572724f4a395a04392f28248c569510e25144286516a8d89f2b251c86a022a29c95327a234b293b23ea788596311a5542f83a858cae97e20c5684d0c65dcb51369785f8a92328698113b25c4355719e53c23e328b51e460d39145085a5e2a4b52ba8088710a4c812c2f50109e1ac9684c8f6132428a799e07729c659b62ca2f4508b54e41ac1a45a9b62f49c95a202216568b51e4544a291a25eb182fd711714b5190db2aa90a3627d37)))
(k 5 23 0x16a36c4e86f28648c4694114e5f93f062174268710d22b4508d110a2f4a7897)))))))))))
(br 139
(br 114
(k 7 28 0x2b45a825c5749c91e5143e93327e508bb0ba494a686591a01a4a150ccb1bc11a4096560460c3144093311a65827942194419232be1ec850ad9424f85d8408bc94263a5a2b650c919332c627c23ca112e5a8ae8214c0a86b988d23248c5cd390de1cc9294d274214568be17350cb19230be2045688524cb70fe1020af90a2d44f32cab0bb05b2d4418970fe2ac4e94e099996629520972dc1a8490ba5345489f24a40cb1)
(br 129
(k 8 33 0xc532c14e33877174438419765486284294e264a982734c214b314704f8729e9250c21e4c70d11325a84c8339962cc3c9632ba4b499824aac8c527c3586d0c21d4cb9af166638638be13c68865a7e13e5d8b50bb1dc4f47f15a63c4b0a11bc13e9091a09293e4b4a396331c4f4c52861965d8772a61842b48d166344810bd15a1e41fc5a93234459926054ab24289915a5589d04f9964bc1d559139494564871a2204494bb13a24c569621215bc9f8589565143f8b51162ec3146f06393e49837a8e63c6882d47916c4e91e14e12c2a45d8c7184c788116223c2c48d0ee8d8628bb0ab34c97)
(br 105
(k 7 32 0x10697a364cc9693f2e20fc4e88111a2cc12127a4b4289292ca654aa8812a44c88d1a2659250d2145484969710e61dc59942306978b527c3786b09913e438484c729c242a28810ca2d432c5a94e4bc8d8658e21cca988d0c2274b109f58c54c27d3d11a16a5e95913a2cc2d49940432c9089311a1543086b13a4bc438852ac27c7f0b125c1844291b33c27a102908a72922c4438b532c3f92f23625cbb)
(k 8 31 0x4845e9790d65949c96e2345688713a0cb3024e4b296e628408e21fc54854856867a722026ac9d9321263a8f20f22cc5a8a92842729b8d62aa5146289e0c2284bd0832ec20c8111a0419331e45f57512f10a6285a8d2194214810e25b8a705bd3332ca90b56ac285630b54ec3a862a4a25e27c20cbb0d21d49d89316629c8d1160852464cc5b93e1543293708a1d4a995516a5689284f996968514a125a4e810a5695224c5d8baa4628ea19390394bcb188d04f2dc2a48725a22c3a83a96a2aa9297a1555cc20c809521c4509630b7234408ad0ea0a124dab2728d84b98124a27427c5697a2763884b90123ccf484c7156142314315872be1c44b8a90feb38d092913a68832c5515a60c9f92f2ba1d4549390ca4845e84796a234b1))))
(br 133
(br 129
(k 6 26 0x790b50ca93e16a568df49452d5113a3652f16616c8092d17a16aa386f12e2ac588d10df16a1ccb28cb0ba2343789718a23cb78bd46c31d6723220c9f94f)
(k 8 28 0x5a8db0cb4bc5b86da4a2969d91b14325e1f44592533c27c458ad364c712f10a21c518d926428e638b513e598ab162049a36639a220ca789a92512553c9682098d4842dc4fa8e26432c8304fa8e1629793d2ce2844c9511564fcd137c0338d911e4a43693d2a4388a14bc4582b4a94fc2a52d1471844c98e33c5588329e5e808e908d909e1749d8992b2504a58970de20c6d8b115651d3f2ee48c28a364658472465f44098e2345689d1625bca8850a424ec1b25a8a116220c9097a4d49ea5e25e18eb188f296604b795d12ea6897a5253d010aa85694b29a5f4a28a299e978870ba1bd1b24a146a38971b62ac5888329eaf819e54468873326c18932de67ca792528a2cc5a8404c728a97856a9625c4e818d5bca59b2544aea5e25cb746c589472b236c4fa6e0a314713e5d44c94113a9785f0b64fc4b8cf31caf94f26e20cc5))
(br 111
(k 5 19 0x13b46431d472a21962645992f2c49c89d15a4cc929531a2364b58bb16e33c9490d)
(br 146
(k 5 21 0x5c44198d2b653c519534845d9391b64cc5889727e2acaf9470c748c728cf)
(br 129
(k 7 33 0x9785e9965d4a293509f1b63194d2ce5dd210db13e3a85149aaa6a38810ee4f4468599262ba9d88731c31d2d2822325188b09f2646885d4a29350ad2d49d94d4844e854a7213e6c8d31763444389313253825e40493272594518ad0be6393517625cb7a360bd4bc9c92119668c1b88b1a229c9992d1b62cc5d8a312e3f86f1434fc558b1)
(br 134
(k 7 34 0x1390b72d62ccbc86109928c659411a22024e86398a174408a90d90c74e4932ba23452cb98d111a57d6326a97831cb548c2462d52f29c6544696513a4d47505a89d10a3143a8a94bcb29351025d85d96234c2721d52f33d1b05ea5e8c89725227ca392d)
(k 8 28 0x852dce525a0e2584499b64ec58897853c404b52ea234458a715291853cb727c3a98e4cc5593b27e9096b2720ab4cc979b219656863a9a2c2534a313207b1b221443939404ae83aa7e2b44088d26a59c5187281e4e54641bcad14259c31d230ee5ac538990809761962ecd911a1c4598810c72842788093a1b29c95d15a4d52f0cb52c142639465b828a9796d2ba2043a9ab32a4b416e80b062349093f31cb28972ce4d472a6e1762649b93f31432cb12768d816d2961a4c78832d44e4538a331c2d5410b753c328ad1551d462a5e4ed1b13716e1c4ba8d95742dd2d27a51416e908b551c3649c9452769f8b12f41765b9a211925e4e5232366982b41022f41e49331c31ca7137594459521d42e86f12f4844b8cb4041324294b2664b46896e152588c526a274cf)))))))))
(br 157
(br 77
(br 111
(k 8 36 0x14b28a5045592d4950b026e58996524c889d0e25844385b28252c2b4c70b12943589f065922a28974942b5670d22542c4b185b0ce12c3789710e2545189d0ea23c6597128e8c84cccf6bc18e9296a13ea182b2aa8e54949688512e2645289d15a6bc9e967232254a188f0d6558519428385893f2724cc63a422c6574d104945a93e638b11564cc9c89115a2849a92114a42d030564c72b45a8639b219ca58910c74849c9372329780ac8c88ca6e2643395514a4a49992f2d4d30cb187364688a11a61bc909761a6464b3)
(br 114
(k 8 35 0x17a09f1b228c5588d1120c2b08791322b44ea4a1ac245330912c24cca92ce15f2f44a8a914a968c7ada0fa389430a30be63c3b89706131d1b063a4a40825a4f98e53ca10af93f0dea08a12362049994f3141c5510928a72f4a884f28658a0e0beb7817c378990f62745689f1022b6638b10c750c38a4a8b8504c51465453d0a907d0e21a5252a25bca78a32360bc41c6f4d415225d1b27e48c5a8d914636c9aa0210129410a1c42790e5e89f26a22e63976196948b789f0b517631cdd9390e227c3d8b10bb2b48d94345c4f5231464dd21)
(br 99
(br 109
(k 6 26 0x13714e4d4a78cb15a15a0fa838891323142b4b514a206a2a4a16d41c5382f29e59c8309ba8228c4c95d2d6514b98970ea20ca196729ec182d440a06264a78ad2444b555053a0e9c89bade51c998cf27e4a486923)
(br 129
(k 8 23 0xea26e25e438478ad29e8b96f0ad42c42c56abe20e45c5713924ca512f19c4888308729e5d88d94b27aa38a395f4d42644f5474642b44c91a48450c4bc90a4a544b1820ca1a5e52d0710e2645d90b10729456890a8e4641eca30859074955f14b24229cc18a325e4948591946cbd0830ad48431411d8715a52c528b5096a965a48f12123429d3d12115a3c85a8a70f2ba84290626e5554f4945655f08f29629d191254e40d4a08c511a14e314bd8794941e5192a24f50708f34c465350812a24cc9c94f18128a4e433a0e45c9912151c9f)
(br 141
(k 8 25 0x10d09b8c545c33d4314353ca593927e90896a0e2428c851c8c99e10b244949390ee4c90728c2b4a510b10b2949093926e5aca7ace21a4e41a659d0d17a694bc94b29eb58ad09e484c79512524652f1291460d290896a5e19e8c90215a9a84892148c1f45694105f45c9a94523243851c4f0a317c830478630d2a585f17f21c23d2111a53c1f9392d64dc8391725e25e2b8978f63381d49ca1a1a4c39372864642649106b41c2445399e15219e2743e9222d52116729e13c9187b28e2d492907242419260a54bcaf94f20e23cbb)
(k 8 32 0xa29950d35fc448b52525493500fa2e99653c9f9690d64d43995262828a659c329e56cae87511a5a51751ca89ab2969093e24a85829c6593327d632aa0494478b52a4b288945cb3850aaa4d45045094a3440f86b2964f8750a742c485434b45988c92527e23c309512864a4a5821d6311725e1cc308b524a6586b296574a784788b87d2d24f8b51421ac2794f0c2a39714844bc9f88f42cbd11928658ca589790e5d808f4bd25252274508b31a24fc9b8974b4d913717626eb19350b625c4195f13a544949232f62949994b27e344ad133302544a59672862844784b5251f491a0e2fe24292a72083a5e3449a85d27c9f86117648c3b94710e1ac9c896a2e86842c52a5a0fc6888d2664fca305b27e25a09a2749f95a29c478792f68b8872964cc45d191464a49a8d121a41c3e99e20e4f499))))
(br 133
(k 4 9 0xa528cbd0e634425cb302f97a2444c94e13e658cf)
(br 145
(k 7 35 0x4842865741aa4243451caa9611a29e96f27218492886861272968176bc9192925756b24a3443084f0f21142a43e98a1c4558ee242a784aa362dec785d90e6999610d24a4f91915250c9090a2cc4e846c908b334cb513926450cad0b641c21d5f0c7a3652c9989f36414e838e60bd45c8f0d32ba2d4808992321dc5686f2a25bd37)
(br 103
(k 6 25 0x4bd25232404a19210588e6264438245474e4a587102e962484489524bc4b84389725e554a3080952478a39172744bc8c90210109e4e4b112c12e4047528421c9790a2d60d4a71014344e4c50a724c4653546c55883)
(br 131
(k 8 31 0x364588731461dc1625d92d40c3e8990b536c8088304f85b0ca1c421d1922e434a925a2d48d84f1063386c8de1625689114e15d0c258c9b92f2321549491b08345c2a4a51424383a8fa264998338f62d4c382f8d929c9f8194a71062d42a92921a52c5293e236b586c8b524c2361b29692914a2645a95d2024645094627c6f09f2440b619ca910e1bcab08f1dcbd0db22e1b65a84f1424044189115a29c8692925a46c214568b5294970b397645c3b93f15627c379330d925ccb)
(k 8 33 0x6f09f0bb23c9f87b05e9554944193920258c50956152408950e221c3c94731e29c8d8a509fa4a68a064cc6581a24f4598c52369288112e42827c6890a0dc6284b49793e28e53c3487d25e0c52664b43727a29d7f2d213c408954844cd0107b2acb79532a45a8278c213f28a4b4c78712324dcb788521a254a909f1e4308b509e3b8588e613e0b10ba2824b4868fa5543492505d2243893e20c1784f10a1143c82709f24c4a9522d4670998908c2464b111a294688bd18a378514a187912125a588c514227e5493e20c3985714d61c27c4f09f0fcc78a52ec2924f8a6a1a495390d112d29c870558be4b8242a793f10e4bc8084b11a53852976284c78c517a15d1b32cd305891b286214818671252024e49f14a699321761a24fc5894e484ad08317629c9089318a2ac9d))))))))
(br 111
(k 8 33 0xa38142639812ea29cac93f2825444795a17428ca296218e548588a91b2a389542c1f57105698e5ec3b8610b62544789d152918508a918e9c837a663942c69292214321c48959152674388530be2741398b0ee1ec638a32ec10e5d89712628c2b50b14b1461ec4b87326623c378a932c24d491074d448d292d28f8858639474949193328239429cbb2d4272a0a0612220e4a8e520648cab1254dc4948f8e51525c4489371562c52f06c8ad32c5a9392824942a25848f8b4a6a25c4894927e2a50b16a5049c8afa4a0fc4c92928c3645a8f616c32c28d2d28a4fc9c92924a2d4ab25e4dc91a560b495f2c4979413161969289312a2449e8b19568589729219647937286698b3)
(br 114
(k 7 19 0xde2344a4bf07b2d446c5488d16a53c9588525a4f51712318c4c899a3e1526c9350a90a92724cca2a2e2849686951750c9f8bda0e4d445d1f26e6585f8a1a2e5888f8bb5440bb41c518e21768f95516a22e318bf11a53c41ca708d4dc5053d10e4a4c7)
(br 129
(br 149
(k 4 12 0x4644948ca8a4d4b594f25a33eab851a7e2b45d939)
(br 139
(k 8 25 0x18e83817e8d84ca1618c409591a21e5552b621499937404a485889f464468c514f34c46d430a918e2ea978c52ae34ca1a7a2b44e4d91395745642d467c2655d11a464ac9220990751043c9592456925a09924454a7227c6285a8ba89f2a48109f2c4bf0bd214564d1047ab26c8588ab132162a78f62ec1e458a0e18e29c4789697e55c5e8d918a176589411a29e82e2214d3244ba90b13f504214d114123c16642a5a2c66c84892d2ec838b118a97850cc72b525)
(br 86
(k 6 15 0x1b60de8393710b4945d892a7e2866c828c34525272969694bc4f88594e17942c9ba7a216808494c74d446933)
(br 151
(k 6 29 0x24a9689f13259ca48968ea5bcc193329e4f4b697113341cc714254418e9294e234282929a620c558b11412c64f49b8b12e2544bf04caaa8085497631461d39)
(br 167
(k 5 23 0x12518a6ccb69652865e49b883aa22cc53896a8e26eb49491a64fc4dcbf11a27e80863a6a42c9e933)
(k 8 35 0x1012ba4b43e95524c5a88d26a8d8c5272204418b128e57ca30a32ec17e4053f26e12c3192d28e1dc5e8bb2a46c8d10d11ec698b311925a1c4141122234408bf4949e947232518b50bf25c688a112523634c0f9350ea59abe638b288916a558378a90c62f4698710fa2844b90a0bd112838464912fc2784ca8e0c751c5f8de20e6890e048a3617ea18c526a51d375bc2e24fc42941494808b12ea544628a18b518a272a09012a22c5070a936441c5a86f2ec41d4714234c9f13f10a1074649f1255bc588b329c09f41c910b52a4308951b625c9f8c514220c808b109f2365f841d192ac27cd911928e4e46389fa364f46d9a22cc0b66394e27a6991e0ea1012828d80a6274bf6049e9414953711b23c9f8a72c620d0b0388c714e364a093d12a344b38a119f14e3644e88d26a2548f1622aa62a0e36c809392de57d33))))))
(br 128
(k 6 22 0x22e5485f85f94e14e6d85f96a24c588b30fa4cc4c9470d916b2fc4c8ad10a2d4bda2e1b25e8d111e16d1b0bf28c9588da1620e9b935)
(br 108
(k 8 40 0x24a11b41c379532d25445095b0ad4a42d492a6e184d2a5a50cc089790a1a2b794911b2c431d4515325ca7863a3e8592327a4e45d896846d410614e44e82f92214c4986397a4f5070ca2c441c8312a0c741c8f1320fa4b84f96a54815292a0e52ca482ca8a20e9492f11b48c379512ba2044f89d12e20c9e98a2ea59415c8d9292a2968a90c7504ae94928a2646294f16a2f4b314512d42c27d251071bc31d4f2922ec91a7e2ac24a9689f34c48ca725620e31c4c89ca5e13e2ec9283e90e5c45093923e1e4c793732c4951b16312534c31a86095504ae97326e1e44093d31427218c8727a4bc8515a2de574a38d125655c419671a62ac4b89528a26442981142584a493f16285a2e23e25e9289713a1e49f854a522baa894927a13a918ab092a0e968ad2362cc5395f1a69988594523446d35)
(br 141
(br 86
(k 5 15 0x4942450708a14cb793326a96863a7220e5392f12d2fcb486395d25e8b88d)
(br 99
(br 139
(k 6 19 0x9d147216a18795d44092d11e24a574d28e24dcb08309394344948d08d67c5fcae96129e2749996313223c85a5e34a4289c98a07b2fcbb0bf196204b885b10a24c8393725a584a9)
(k 8 29 0x4bc21c6294f2a207152c54885054a3e9c95725a29c91034c99a7258d2f1d50d0bf232a18389a523237923097a722a4ba9652e25153f14525a17cab88f848932674ba961286aaa164a49a8a288584e4652515f151554a08d9ac65246291f29e4d53704b9522d41f93918f23c9f86f29e48c53a0e20e2c68c84b98a2343e84894e10a2a48f0a912c408a18a911a4bc40aaa10d2722151f21c25e3a8b617e3883a9466d883862a7217120e92859a5a23c2a4b8a3e53c9f8a12724888584996a1bcd11194bc4e5610f4674539a531a4dcc398118114e5c499a8a50c8f84ba925a461d891715aca795d1814944092926a2a21794954b2ce4d50b1714e42a2b89191c45c45a9421464e4d110d5842a49696926a4fcb0aeaa3836d1f02f9b647cba941464ab823e5fa3260c539751ec25c53a0e28441d4f05f8b690e868db102284a894b4bc5048c9351024944955f1425d46f1234fcbb))
(k 8 28 0x3e90e1761254e4524869252444088d0229a621ca19520926297e21a3ba2e15217a36c9141c41d3306125e10e9c8932de2d84945b21a4e4b310727451c2724944e9a65bc9fa2e41c6d8632d41255e4b7869a72272d2848a5a8b95f0cb0b545c278834bca89352c641c6d8d117a16c5989d29c41c9784f0e22a4850bf1221524b96f27e67cb392f0a920c9913920e4fca312f0991251ecbf4dc2ec519752ce2cc4e8990e22a46d92d0f666cb18af8872ce2c44e93324a2a43da0e25a97a320915549c91e22e4948c854b3e30245c388a1362344a08ea28e32c4f05faaa1c49a8a35d428d4b11e11e9788542c2a45f8c50de23441c929464649798d2d24cd1f)))
(k 8 33 0x1572b203897e4b88710d4bcb99471622a421a5f8a72d254c438bb67425d394b427286ac225a674ba9692824e55512d57455d4f1455242ce2392f12f13e509190f2314b0a7a2d51731e58c479964d4948574cb0cb674c48a11a2544d887310a604a589d12e858ce92f36221ccf963252464a59574dc5542469e94b2ba544b396126a4a4ad9550bf4345a87908a0a95fd0b0d0a1ab188ba9253c57d3709121c5fd3932cc705045fa162c4b892b3164cc5d8830cb0a72c44e8a91372fc4bcd10fa12ea0a2e1a238885a961228c93d15f2cc282978d123253ca98610ae25c9f97126620c8f4b43c886a72928928a08d11226394622e4c943))))))))
(br 111
(k 8 30 0x10d14712610d21ccb2be4f5231072849f851d2331c2ad3326e156978af9662dc27a6587714e57c5086316e5042fc971525ccae89f28e31d0b032c868830ee4b5232ec5993f25631c9789d17e2a45bae216e48c24495a1a4c831c55a1648c729471662ec5fa521670a38b252caf9391524fd250e66593d11e24aa18e50b6196958a39765949983f26e4bc42ca112b2fc5996213e2e24b49297610ebf8311460b2a08932a64e4b189d27e28e8593718e4d4c19331322ac949671662dc9792b3642569293525a17e9789928e2cd03)
(br 114
(br 139
(k 7 25 0x319b226d392521dc818970b709cada2a646c4dabe5bd012d640cad8bca86658ab0cb2fc16932d014ac50c5b8a12b622c4d89325625c818ab1fc112ce91a3025a85f96224412b2ce5544d99617c4f93f2b64ccab87f2dc5b48f122234bc9231014a45fa822562aaa1880a7a40caf881a6658491af62c250c4897a16b2d2594b69592be56cae96f2ea244cb20658495a3227a5c52d)
(k 8 36 0x5d80de13cc793325e29c3c9962521ecc711e55c5189d2dc57d4312d1fc4bc892468d83f8ee0f2498a188096e5a85b966142584538cb2ce27c9f92f25a2465d8b330653c94a6a20218e53a6e08098331c94a364b45a9b225e51d031560b51765b9232de27cac9531964fc978a30824a4bd05da362865ba5611a48896aa216e588809291465f899a7a12623626e8396a37eaf849a461225e8488c721c244a309127c06f11e9fad613c6d95f0fa21c959230fe558a08cb2ec5445d9411c41228d8bd2cc2d4a08559965f82ba3c83c92e6595709a48c5d8bd2dd19))
(br 129
(br 139
(br 146
(k 8 21 0x2f24f427cc51b256cc08bd16213e418b504f93f2f24645a92d2c45d89732c50cbc86910e2863c97e2cc1969c87118e4782eccb18a31cbf88f0f658d1b0a90bf504990b31764288d8bd8c2aa89e95525e2cc639193442f24484bcd332c112bc97e2ee6895b18b4f427c6395d23c23cb108f2828c8a70d306b1075e44187712e6595b2362144c83da7a1c4478b22aa1dc9b9190f658c8d89d0e229c688bf23410e65843af267c4785516a2f434d8113d22c6c89d0c73443c8aaab62f2b191b50c34c458bb2b61e4a49811b23448c8b1236598ac84397e31c6c99f27a2c65752f42c91)
(br 128
(k 8 29 0xdeaf9961762862be5498e29c9f96306f26ccb8ba93933a58caaada9788315651c1566589f25c16307cbc93f11e9786f0b665c5384da8651c688ab12e136bda0e2aa6c4ec8d12da524478b11664685b50729e51c4b9572b65ed4113d1522c459859a5e3644595b4dc11e2352f2fc30a2a4ab9713061c4a482793632cb39790b620ccba5e41c6889712a2bea197b16216b2a42a4992fc26cb390a2349fa360a7a82da89b9492a63585fac622c3c88d93a67c4dcd9156132539570c750c4294712e858838bb16a4dd19)
(k 8 24 0x9c98e3642845e90b15627a5f93311a31426e9c9522d2c08548c218a30656c9993f4dcb10979a66c84896a0a14e44386b2ec25cd1147464cb0c1a72a082c4bb2e231c2c45b5712a62746c8c74f451d6709b2329982ecb12fa554508ab17a41834d2d5042f4589a23140d34f458a6e9c8638bd2824dc699b515623c6c95d2a631499a5e8384e4d320eab84192f1375c44dc4b94f4e410e2598e2725f897a8223c9fa3605f96920e9c975302b28851a223c509552f256cac82b29c8d1156659674cc0bb68468a669e94f0cb4fc97a86171244838612c65d44e54112f2d65ed3d1162928d848aaa4fc4f5330c73445089ea8e25499)))
(br 131
(k 8 30 0x5545e8589a652c689192f66046d95b494ab94f18a5943448c9794dca18afa361194b54715f5442de9293215f4953d09b9734bc698831325d42c697a7a344bd96d2ae53c6296729650ca89652822bea3ae21762be8ca6a2365049789f4e42aa345792725dc4d96d292604a094f2b659cb293d2a2314a194726aa989794f296634bf8aaa7e274b29512863149c8bb26a5583b88d2845d4ac85aa6a2c46c8bb27a4bc51d714044bc3450128e1cca78b12725c533)
(k 8 30 0x26e15618e5dcb1a16345251062b2bf935266404b8832d0b4ac4f48c97f2e25546d95326657d6717326e22cbb96b26a0fcbf9531064fcb88db2562ad57135216634c19752d6344b89672ae122aa8f6232478998d1214554a195112e4fc9e90153c5d93928e29e1229c87d1762fc508b11a25ac8586395529e4b5412ae23c4181b65493242c51857d3710a1772eaa0995554b28555415acb695b0afa72a398f1415ecb39812922ea6e4bd95b296bc85a8b38c653d2d0eaa5e2742d52d2dab884c90b29cc708f1462fc4dd0b25c17ea0a3214e464a79a280880a7e4d44dd431351834e52b14b4951b)))
(br 108
(br 154
(k 1 1 0x12b)
(br 131
(br 141
(k 6 20 0x24aaf8b3a9e4384cd672dc28cc70a3a725fc6394b404c78a709ca9e61cb995529650c4e52314f4944957915f42ca88afa820874e5010bb31c2822d4b394330e3455f28c99aea08753cb197f2d631c4c90b4a44953f)
(k 8 32 0x68a4a24453c9b9492da2445487d3161fc478d115f16f3452516d6e4b28978ada2e594b59731425b4a7a8222e5eca08d34cc34c68a4650c554b2ae22925e58908ba8248cc496d26e50ca4955162858b8aa24a52d04395129658caa94f266969292a651c478afa2e28c628bd0929e894951214b08929322de1410d3125282baade2846890e67cc389eb4a55d2312e31c4f8a315751c34d3709f4cc45c3795f12a2c5630519a24e82145ba4a4dca0947266a584e88723c5d49ea9e0c7122698bb2ea58d2f0549224c9294e4344b0894a8226ca789513228c8593727a9f85eca395b4b42c69c9474a49e8931292b658ca399627c25d331335844c854d3926627c6f11e26ca58a318e4fd6704ea5e1e49e899a6e21cab93f2da42d01))
(br 148
(k 6 18 0x4bc46cb118533a699a911b10e4bcd112b58d390d123692a2e1a6a3857d392aa51c92b4225e9988ba8222e9f8a32a23129694b)
(br 75
(k 6 16 0x4f8b729e1fc4783486108532d3d043922928b89251e4284479624fc18a95a8226e4e4a095712a42d011391a63149945ca58a3)
(br 81
(k 5 19 0x9c899296604ad92d5045e85f1164cca198e4fc9295f46c9e8b1)
(k 8 33 0x4b42722644e44e56138a5242c8852666386393f29c4e43796710a6949997932a5443f26e18e9683187f2d50104da72688d318a978969392be2ed4b0bb1e42652b17a50d1b0914949188312a2c49e89f0b72f21960b727d6f0fe2448d81425b92f684bb0a49a22488f34a34254863a1625ea0a5a16ea184388f6042ed6113229e11b2dcb1a666944c87f1662545a8d10f221c9b88d873216639812de8095d05d96e31c978afab258ca788721434c55cb11761764ccb193e31c46c95853a029783e9522c232c5892f4f432c57d1b1162c43b9671ac2ec5509f2366281aca79632d65fc558b32f6345012a65bcb2947080a5e9b9572464944052b0732a62ecc710125eac93305acd1256698c50d29e83f9062564f48093e0419764389f2c42365893a5b8202978d12dc34c8708731c459320b146c29263a5e3144bc7f28213e9285891655c5591e04f13e55c458a90ba264d30fe23c954e517))))))
(br 105
(br 141
(br 131
(k 6 19 0x418bb2ae52d4f0d122e3f85f08b976d194711a12a4885baf611a2c4970b129c244c70c717617d8f0c72ea51859c831794953f0bd0916548f)
(k 8 28 0xcf97e4fc50820a822543894f12d2822549194f2dcb38afa664ac1965fa5210b27e928a152460c99099214096a784a5672fc1fd3318e9c82dd3f0bf8972562c5252fca790b142214b296712a4e499aea8b88694652c09c88d2245185a96210abc83e9525b8b31222722a42798e10e4784893a14e1f8c50b105db66c197e2665e92b4342a428485272948c4a165444da5e12257c99965292584508b121625ca08b38c197e9c84890a1714e462941356654a895d4bc45c8d16725625c5497733e234b714652c9aa6e22e4ac67cb392953cc59771364d42fc5ea4a29e4694b14623c9f92f51c09629e1645d8b387f0de488b386a2e2595750bf2c53927e15f59d0d12967cb099511a2ce99979179183165251a28b92d14652c9aa863721769f9751624dc688b71674ad19))
(br 153
(k 8 27 0x31ccf8952b21962865fcaea725046888c96215f32d0d15f4a44e89c90a4b41623143d8ab16e86a5e2b225e6598e8b84a93210a1c4a199f2be25e5e8a9122584a88b131e4b44b86cc7113957cb78d12c22729798f04b67c8c96332c232659434fc1965bd394acb9a7a09b122264b895545cb19670cb4ac96a6e21a9286391e16ea585ad372564bd470a753c5185d8929232f4538971324d45dcd289d2c62c45190d29e9c8968b10b7344a88a12824d4bb9060830fe5e88f46412e4a88b16a3142853d1622c69783d98e29c4bccb0c75dd1717712a2d4378a314e23c23d3929e558214d114261c968a311e5cca095128659d290bb26d07)
(k 8 26 0x16e282858b4a8e2ac9493d14e27e4b94f2561571960832565b9621049495224a2a8590b52a64f56f34a6c44acaf93a16e688a112b15231cd884b93e17485068a7a2fc214a70e6284a08b12c64882a8e590b1ac4fa5e24a214488a112a24ab48972a6c0a2e25642c42d2f1a2544ab865a329b84389293e28e5b9463024645450d1a2478b8a8603f90e2149108b31c4b8a72521225a845cb11423444396e24a5584988722e23cc58ab252555712860872f4378c714e1fd230832750709106b12e8b83494e4fc3783f8bd2dc22e5b95210a174b511727c45c4fcb146451c4b95728295825d172fcbb)))
(br 93
(br 131
(k 7 25 0x4942a2949350c62344889d2826d83dafe2f41848731e14c0d636c50a464593305f0fe4a8a094b25c36d6719f19612267c928b518e2147f45c17c5e8cb2aea383f94629e2dc1dcdb2c42866d894a0245d3f14f2ea20c9194128e10a2f93f2f2274489171962f4a7)
(k 8 31 0x31ca092d21a26d1716e284a588b88707b06f16a6398f21a69457d9710a4e4b09170c716e65c5893311aa4a0217e538a4a56978afa7e48c2a41012846f12b2c45495709e17cc784d98e22ec193f282254b712e52ca39230a72e22c42f821d2f12a52c5496e25d0d0872fccb0438b32fd2507114e53d8909693f31e584a486390a9792b2462c494aa20a131d3510d1174bc5f8a33140c29792324a1bc4a88ba5628c4897f0c54fc948a72a257cbd01e5672aa60d1712a17c3f8a118a2525f8a904897e21c5894f1ec5d4bd13a2724292d14652c9aa862524e45f89983f94e53d5f11a22c5190d1664aca192510e6d821c184bf2ce5d4998a394640412d57d472025b98e29c5e87f1621bd19))
(br 128
(br 37
(k 7 24 0x15225a4784c8630ca11c1b8216e49a532ca48a123d2f10b6044b45308f1ac132478f632616e9c83f26c6882145dc7f27218c479b626c6889129c2144892d1bc4b54b1160fe07e23c9924c25a25a319292725cc658a708f1bd2f0be5a8264a928c3024e485937264bf15f26e152a090d0cb4e4184930852845050b25a22c870ccb3a10a2fcc1a9225e9f96328e56c4bd371a555cc789bb0229e604a395b27e5e5752ca4cd17)
(k 8 24 0x4294142c282439522dd2f2ca65c2f98116717e29c5188b9229c9a5051cdb4e57b1832ae2a56d0979752b641cc9a825ccb29493022155128617e8c93f0a39b652457d2f4cc21c979a52965fc5186308753c83a5a4a406353cdb3164fc51d770de06e2724b4a589353d2f15f2fc1fc3f0db46458d4312909958d0b0a960c36c2dd392665d4a09571754b45988597e2f85b842a5e2fca30a5893224968b314228eb293917e50c6590e2924bc4e4852168b87a0a725a2cc688b52662f94f0e22525f88713f5042654b0db216ba89ba2e17742c5ba5e25e16ea794114629c4894b17e9c8b22be2be8b83290e4fc5a89f94617c9b))
(k 7 23 0x12311e1b620e20e2f937266af89b91a59c9c8930db53c91086a72bf85b87e272378838fe19d2723628589b16e62462a1a0fcb083d4bc2149c8a91395049693345c14686a7e2ba0a967d1725e3024e49287f4344e4790e2122b882a52523462886aa2584bf1751b618345d392164b4b3a864d457d290992a24fc319772962149992518323c3f9951812ba4ccbbabe5d4d88a392327ea0885a0e34519))))))))))))))))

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

theorem result : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1.H2 := by
  intro c p hlo hhi hc hr hb hs h3 h16
  have h1 : 111 ≤ p := hlo
  have h2 : p ≤ 111 := hhi
  have hp : p = 110 + 1 := by omega
  subst hp
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  subst hF
  · exact one_case (by decide) closedAll (fact_or (redAt hr) (redAt (p := 113) (hq (114, 0) (by decide)))) (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (blueAt hb) (blueAt (p := 118) (hq (119, 1) (by decide)))) (blueAt (p := 116) (hq (117, 1) (by decide)))) (blueAt (p := 112) (hq (113, 1) (by decide)))) (blueAt (p := 130) (hq (131, 1) (by decide)))) (blueAt (p := 106) (hq (107, 1) (by decide)))) (blueAt (p := 136) (hq (137, 1) (by decide)))) (blueAt (p := 100) (hq (101, 1) (by decide)))) (blueAt (p := 115) (hq (116, 1) (by decide)))) (blueAt (p := 117) (hq (118, 1) (by decide)))) (blueAt (p := 97) (hq (98, 1) (by decide)))) hs h3 h16

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1.H2 :=
  OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1_H2.result
