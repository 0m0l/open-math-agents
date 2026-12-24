import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Branching certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R2.H4.R1.H4.R1.H3.R1.H4.R1.H1.R1.H2.R1.H3`: the innermost unequal reflection pair
is p = 111, the pairs inside p are folded, and the colouring extends one of 6 listed group(s) of fixed cells.

The lane-parallel unit propagation checker on `Nat` bitmasks (`step`, `advance`, `splitLanes`,
`reject3`) and its soundness proof are adapted from the merged `Green14.W_3_15` certificates by
Michael Siebert, from 218 cells and 15 blue terms to 238 cells and 16 blue terms.
The reflection step (`foldM`) reverses every lane.
-/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1_H3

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
    ClosedState 111 238 ((Nat.lor (Nat.lor (Nat.shiftLeft 1 110) (Nat.shiftLeft 1 116)) (Nat.shiftLeft 1 139)), (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.shiftLeft 1 127) (Nat.shiftLeft 1 118)) (Nat.shiftLeft 1 135)) (Nat.shiftLeft 1 103)) (Nat.shiftLeft 1 95)) (Nat.shiftLeft 1 91)) (Nat.shiftLeft 1 107))) ∧
    ClosedState 111 238 ((Nat.lor (Nat.shiftLeft 1 110) (Nat.shiftLeft 1 116)), (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.shiftLeft 1 127) (Nat.shiftLeft 1 118)) (Nat.shiftLeft 1 135)) (Nat.shiftLeft 1 103)) (Nat.shiftLeft 1 95)) (Nat.shiftLeft 1 139))) ∧
    ClosedState 111 238 ((Nat.lor (Nat.lor (Nat.lor (Nat.shiftLeft 1 110) (Nat.shiftLeft 1 112)) (Nat.shiftLeft 1 135)) (Nat.shiftLeft 1 133)), (Nat.lor (Nat.lor (Nat.shiftLeft 1 127) (Nat.shiftLeft 1 118)) (Nat.shiftLeft 1 116))) ∧
    ClosedState 111 238 ((Nat.lor (Nat.lor (Nat.lor (Nat.shiftLeft 1 110) (Nat.shiftLeft 1 112)) (Nat.shiftLeft 1 135)) (Nat.shiftLeft 1 139)), (Nat.lor (Nat.lor (Nat.lor (Nat.shiftLeft 1 127) (Nat.shiftLeft 1 118)) (Nat.shiftLeft 1 116)) (Nat.shiftLeft 1 133))) ∧
    ClosedState 111 238 ((Nat.lor (Nat.lor (Nat.lor (Nat.shiftLeft 1 110) (Nat.shiftLeft 1 112)) (Nat.shiftLeft 1 135)) (Nat.shiftLeft 1 136)), (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.shiftLeft 1 127) (Nat.shiftLeft 1 118)) (Nat.shiftLeft 1 116)) (Nat.shiftLeft 1 133)) (Nat.shiftLeft 1 139))) ∧
    ClosedState 111 238 ((Nat.lor (Nat.lor (Nat.lor (Nat.shiftLeft 1 110) (Nat.shiftLeft 1 112)) (Nat.shiftLeft 1 135)) (Nat.shiftLeft 1 142)), (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.shiftLeft 1 127) (Nat.shiftLeft 1 118)) (Nat.shiftLeft 1 116)) (Nat.shiftLeft 1 133)) (Nat.shiftLeft 1 139)) (Nat.shiftLeft 1 136))) :=
⟨(br 87
(br 109
(br 117
(k 6 25 0x53829e8992157c9a85b1134351f2b618c47cd511f4ac47c890a7162548b51664948c8d322223e8a9290d326c4e88f)
(br 129
(k 8 26 0xb94548c92525a1224787312d172428790da2024b4bd11534c32c588928fe14cad86d1a629c51d6122a5489689ca4a1fca38264cb4549d0a5a5a4444f5155bc274564c94cc32c5c8872c64545388893a5a84e49d49c08d47c9e9471352445492d24e34c4da9e25a23d192662e48a9aa28e143234c90de2a48c99727a47c998ad25e14e938bd0e60199929889b2825c88916a28269911143354262a38ab1aa1dd632de9085a4a795614c3b96f2b25044c4b117a2628c92d24256c9398225a27248453d2529c8a8771aa3051b)
(k 8 42 0x182224b0a4213a29e499352da55cb194d2b225a9c92f23259ca18a72561bc439411125a85ca3a44cad93f11d2ac2248d13229458853911172305270b92424b498a66156658b3026c6588b0b61dc4895726a57c21a22938732da58c5987f26624cad96f23e4c42ca3849f93d0a6326989a61a6d497d06d494438a91564bc46888a42184444b12725a4ab8911165c91d45449cc912951c6a829d4f13a5648c9690ba4444c8a511a4d49c88929a594a59430a61dc598c919656ca391d1824cd0d12b21a8d88f97a18213326a4fc9884911659c8f8bd2264a4c11422144c89514a558c91661668d8e129e434538d513a8088f)))
(br 117
(br 131
(k 8 30 0xd52aa23e9a92f2f429cb525a26ab286311223e6091912d2729489d22a3644d4449672322f4ad92b206454318b114226a4598609f26a1dd2926c2523542e935256254a593f1b23b89b0de2ac0d99721a47c3196f14a1fc4989d1622a4d300b6458378925293513621496a72144295590a54bc2945d1655c4ad84d43b92f226564aaaba9f89c9261162e69697d0c2174958913545884d9c12f4b085754f14f4d451cb14540fe4ac8b30e1169f863126584b892f2b62f54d06108b4a54111f15d5949796b2b256c6a9294644649a83ba5aa58a395b1b226cc097923e594529592722f4a094d59c56c2c25e9472b22245894f4b5031552a4c5)
(br 105
(k 5 23 0xd915a3b94d0be16cd58872de2748fa5629c6289b15653c6a8a51262c44a8a9)
(br 129
(k 8 31 0x7709a91a5344d8534ad8a9a7e156b197a24c2145d16351cd28a9a5a62a6211f166254b689f1269a94d0e2244d098d15254c428ad16a56496a32232bc88f9121313149d11f2644e44d4a588918659c4f9792b22a43ba9e274a994a27e51c2ac9b0ee2b44794113aaa88fa92136464b10a0a3e90911022c46889122284549568f8b30b346452ca713a17314e629065344b9530d50fe20cc297912e5549894d1bc2cca58630c25a4a986512e4b49888913ead86a93624c5c94122226525)
(k 8 31 0x14a5e8484969392f44b49314a534aa9250c625647c9298a23c364770bd26c2945e9472cc4fa262de1728f87f2da5243e89b12a295350a79aa4e88e9822242aa3f88d1824e447d1d282354478c515258824a9f96d222898bd29a2243549d12655ca085ea5e52c8d8564c54b411a5853157c444b1125296504af91151c47d1d2924d460aca0e2314b504e54d12a2743b89f222898d5132474ac862a5a18a979311524d490a3224a5388f8474c14d4c695f2a617a95844cbd4b45c95d0bd46c17aa79660652f4b12962d48c92511e26c4ea1a16a0ab2949789c895234ac89c8c6604ca98a50424d4714e47c4f845a5a11ab687726246c9f9492424d52909aa228a88c827c6c90d1322228c92b0c61c4be94a1665a88b066354364bd11916c558c14d44d55f08d454b9931162314c3))))
(br 105
(br 129
(k 8 24 0x1621626a853aa6c592f27e51c41c6291f09b3545889a899404b081ecc54c4354589212e453af630c2842641b93f2a6404cd13131488866a861474849516224c2c44c91f2d4528911522e4ab0cd22251c455352f64e44891920259c9292116a30d4b08f8d52e48318b49c41c51cab29eb58809250b14c41b87926a1624885722245447c6d1013349092708896220228e8896a2de8a84ca3e27c454ab15d2949084699a4e85342449094a4049d22a4d57d0529226285a93523e10e0ae4ea4a24a9689a92d2d28a815d01484bb9aa14a464809112fa0fc4d86f2c215c9a88d0994c454d211225399614e1aa2c4b51864c4528a39723344191126a4851b)
(br 134
(k 6 17 0x1a42844893311547c4cd7b14b29e95986162498618b127c454b923a29e8d8a909d12947c9590122a46c4d88da3a66861911126474be91a09d334cb13315227ca5)
(br 128
(k 8 28 0x8523a22413a1e51527c4884f8a1364484554629152424ea4e1b24546d15a13a0ee5593215d4a4989274cc10e62a3611227caa88aa9e4848e88aa6a2f68383bab250c3648a9110f22b44895731650c5386d26620d1f30c30c8a8c510a32c4e91f09d27c6308a8ee3643f8ad0de4fc4288e99a2228d8e60a25a830c55a2a474b28b52c461c9a91b384306242196938a7a36a387f09129c3e9631390e44549920e47c22a6298614e2f91d0c54d4184a112b2b47717b2c44549c8cb1324fc8d9211bc1bcb52666a88a92620e4ac2ad1b29e5641dd4111227c938498909565643f92726c3348508d4541e56126a0853148f88fa426a81e4c520c52c6294e18648846d2119a1fc8a91d2d627cac942122334ad0cd3844c8b119526a2ac7096a1566c8a08e11aa27c6c92122a0925893a4a84d46684751553c4a95658c9889b16220c938a71c211a8d88d98a24ca9)
(br 74
(k 6 23 0x8f8b54a44996d122314ab16258c16a47c7313a708709364ac2aca5a32296b08668c34743347082d4ab30c8e86698a29e3849d4546c82b4b526a8d92712132c988d5)
(br 141
(k 5 19 0x538b111530ca38a92721869685593614eb68558893349f92124a3b97314a53c8e893)
(br 147
(k 6 28 0x11513328e1746bcb110a26d530a663cbe98314e524628c344430c98a520e65c839a3227c771734fc0da9492b22a4d49eade2a44454312953c978d5)
(k 8 31 0x12105889314e24244a522444e82752132ce10c64cc1ed070772ac27c3844c88d14a4e492921274368709125f4b789333427c4d893111234488a53142749987327e31452935272222929214c42643989d18a27cd90cd1625544388d272494949720cd1623144f8b5296234528b925632c5386312694a9e13e41c948cb4642646196d04f9b22524c8ad1332964f49f95524a47c5695d28620c9d24228430c8f88328e4fcb69432de1ec7f11227eb189892b0ee4d86187f41c264a744452cb506d14e5c88f8c326aa7893098a664fcc694b28636461d0711a2969487f0ba136a797112b30c5a8932c470a2a22a2acb485b2421fcd50838d91368a8c51221729c853a424fc318570fe2ac4a46299a5bc5289326632d1d0cd1c25946c8b10b9474628d5232494a9)))))))
(br 101
(br 106
(k 7 35 0x6103683787115250480a3e15c93a9e5a415c8f96a48406693ade56c49d8912e18a6182aa5996132659c2c97d2825c4489490e2574b294d404618c5152454a589551c2be908b146424438a6a23e24a62851cb146461941242968aa9014cc2c41dc9d18a20d7740c5392921a47498913)
(br 114
(br 100
(k 7 27 0xa74c4a68830fa252388a11194842a894892194464b68e6232ac839ade57c18d6117d2ac234978a12de9a84889e935464c51192621f45095d26aa08a98c54b44f454c9ea422423696112f262948a5a6614d54c912be14f464949215bc4cd2b49c4a4d491f32e67c488710ca564bd9612d253cab94b15350c9593504ba522a98925a11a4a5192be11e628ab44c57d0d)
(k 8 21 0x2142a4a78418a93643083b98a1522c91a131234951710974a42892d12a1049096d2b24484493a2d4182469332525643792d33425d3d0894945344694712a4f49691510e484988c113a488a1051d194a412260a6a4745a8cd14209d11e9488a34857d531352969484a52149c4841bd3146422690ade0a236593094912be88cac22625484e8371352fa8e890a4e4c49119a161242268489121048b0891225386c855284a5050a2614a1851d43426a2448f1531c48689293a26a948225712065749292d2c24cc93a32122558948c224e49424e2096d5f4ab9330de3341b2a7a525a496899a1a2b28e93550499))
(br 134
(k 1 1 0x101)
(br 129
(k 8 28 0x24e4bc929431364549a8571922649729c54cb104796241847b36047906588ca1532c58714347c20cc514722aa7862a020ba1192722a4a1ac2aca960b10b130c3488d584be92157c23ccd0a78538890e26044595930c3145394a2e630cb109e8a75cd2715913553c9699b30e4644392124e888da8e6242444831364789f192b785f4132be86618ab0a9e2e6648a7a7e5bccd9870b152c808649061a32de4b44d99f23e27c914542549708d1364652109e91f232494a793f0929894a16245452a662325bcaa9312722aa3148c94d14ebe8b0852a429e8889732f253cb78c5232a9858a4a24a5344fa5a938b9911052a429394f10e4c4cd2744cc528de1192c49a9150ee18299859cc52d22449a9430be988a7ade47cbe8a10911332c4a911f4942545494f26a134aa92f0c24c48f9252d26689a849404274244b127c23466861484ab)
(br 108
(br 79
(k 6 21 0x132534a08a507222a19a104ac956494318911622748c8274c5286938a511927ad5a220ee2552111147cab855a721434fc938574c48e983)
(br 128
(k 6 17 0x16d2344c852a9a08651c538ee504ac93113d55c3693309d49c504479660be9563b98627a4582ac99a6a534b788a9168891d)
(br 78
(k 6 22 0x9512d5bc4c89710e29d272da1ec9e97d1568884b2ca0d28c8c511a1254440ee939315749f9572965bca50cd94a90818ca54e4494a9)
(k 8 29 0x484ab51c14a2a4ab2a65a45bd650ba4aca192f24e22c3791a12a51cb11215ec988a394f1824acbd8b52b254c2952725e4c4a083798a464a19252ca11a464b14a429ea388604e4c494aae1862c4a195f2f610d831392ae8f89a9214fc47c94a3a0a59622e9412724fc629354b426a504a1a524c4c191f15251c49d2527e4c8909410c125a948a3a7e25a4c965584294458ad9132ca5648f852a6211a9e97524aa984aa6a26a5994305b12726aa593d24a1bd2914f028a4e5b54b08d5bc449431221296244d56f25452c5545423c30d332321bcaf852a4e6284f59723e5ecb49412be50c899334fc12a939312564f499845ade21cad919122584378c54b42c25283b8a50de56caf99a9083b862ab218a9894f0be91a154b486914a224a693d2829f82fabe494908b7a262da96899a32244ab092a4e1c49989ea2a22ab098314e0c49f86d11529a4a49f8a9848a329692a11eaf89991522c625432c511))))
(br 176
(k 6 20 0x9093512a18c8c96516294969122314454a79561b42a64a4b49214544885511129c9c92d2da464529132d42429495b0da4cc539010ee22c8c8a911a244b693123a3246111123c4449d)
(k 8 40 0x22a1c227cac96526a18c5989526647d291153248c92d12754c6284a4628ab4543696d226294b509727447847c52847c9a9852be18c54943484ae87727c9f96944c2aeaa9272ce57ca994f31a614c09752b25a4a195d29a525790b7a26c1931090986a389912b4444a4612ca56c44c4e89b296928555214f449c94a5a26a3684796a2222ae949832b667cc693f16a47c3685a91e6284e8994cc2264e9562221c2909652b21743798d25218a999351522d4ab88945444c62a3a03b846b2a1c45988b152528ab0510e4d29851364c442a4215c1546118a5d451d5d2821bc5a96508930a1b4a095d56488855a2a24e4551d16f385013344a4a711112247ca48ae93d10e54c8b2e23249c9690da5b49891d11a55c3b8a920227cb1)))))))
(br 114
(k 1 0 0x0)
(br 97
(br 108
(br 128
(k 7 23 0x4e43b93d20e4c44692f23e4cc58c4e45e8a533e5a4a0a3e64cc39730fe20c23a95a9610662c0e8370ee5853314b0514cd4314714a584a596f4841355bd3944cab020c8d0fe559212262c25994f20e16d5b14f20e44c9883ba562642ad112860bd5bc62a3abd95711d2da4bc389211125849c847a7a8d8b791b11b29527)
(br 131
(k 5 13 0x4b45b11654c998831434fcab8adade4542e650c8b2b6c58aba56049444c5)
(br 83
(k 5 14 0x8323258cb79af11949c4945e84b07c20d9b12e0f69889507b50c8f833)
(br 136
(k 8 22 0x9f8a792d12a25a9a92152c8d88aa624cc20d271331274b44d5692822644f94d4ac44c95895a96c3826a89a962968d91a0a7a2647894906b6818a4793552c1583b0c64c43143f9664cc9389f0cc24ea599f27a4c4c39532da256b795b1cc1065844a83b2ce4792b1164f4ad9332fa8c849d4b11e12c12d5b25c4ac4b92947c26a51d132c6494a69312824f449d3f22a47c998a5a362d8d78a587f2cca3839ab64ac8f889226a188a8c529a11e9a94f08f52c9287f1154a423ca50a1a2a56c5e96929a5eca0a7e1c427abea422c261513062a264a49e93113e2452d08f23e44d1912b46cab)
(k 7 21 0x32662cbd9412324bca189489c95d24a9096112949c57d6f52cb293123e0ab295570b09569f8bc84d5395bc2191f0c63148c95f4742ca4a5394ac1564aab624212a50ca782344ca6aa59564c41dc7b3062de8f8a596f56c4a5651394fc4d51d1294ac39092a9647559049d594a4c792b2d24948ca5a24a46449d4b1254fc9691d2b647d5301c4bd071484ab252334608911422525889912949c57)))))
(br 129
(k 8 33 0x3148093308c8c21dc086b98fe0fe2b9a704c4bd222478a52aacc9cb08f5bc9f8af96d2aa444beb362b29988face2621c48898a2c6dd8b1aa65585316622aa58202a591e4c4a9ac218a31622c7f20e59cd509a831a2a6249e91904f496a32559310c24542ad35076404b79af0c62d22f98347c405610a6c58b308f2c24048a8324acb1a8f91116a67cc50710c52cc7b11f41c46462aa651d4f08095616f4044e5a313941c52c532e62c28c95353d7b045847c5d28e4c4ab0c263cb0855a0e316888a516325c5cd4b09568c8f0a611e469620b983ea58b3816484838a523e4c49994e1192c2a78484b493d0e2304428b51225045894720222432890966a593323e25c57d531ec989070360ed5b0a725a4e4909252624bc9f99b30e4cc589530be1dcb38b0a322a68f8ac956316839a3076398a791125a56c53c97a2a4f4928b6a6a25c4f59b13d4c455a3614746d27)
(br 88
(k 6 21 0x1434448f855a022342d51b24a31e86a2a324384a70c12228384547087120cb394f23e41c6291d11a14c3b8a71223246d17a44c8c8a5)
(k 8 26 0x1111fc4796d2be3545087745446c3f94e09123ecf9692f64cc8d27a41c305211152428e9310e217a055ac6468d54548388f2224744455912b1c44552114e808539c228e25625646d012d49996728654d2723220222d1305d11627c9c87931414e1a42a91502aa02de91f11341cbb853a9e4acc09820831fc53ab2474988e10ab5b48c81a5113143846096d46d2914a04a87356c8913552c1c43f86311a54c8b0ca2ac8892b1c226a938b3047a522ac235072a649c3195f45416916a285354b4529114348d84788994352c8a95f1152acad9331134ac4ac6495b2664451b1290ee838468888fe25c529662227090d40411e2ad112721fcac94d02d92a96888a2a1e42362ac9691551c9a93112d44529041cab23621c47a225a91d11b0b6528439c222428294a26096a2245529272174b89311164049f314cd))))
(br 137
(k 6 22 0x2962521114052726a594968c51212ae4fc46ab62963155315351c484c29692ae54c3b92727e6c99a21c24cc1080a7249c60a565842966c8872ae4ac9387727e22cb904a8a52b64acd92f44c866992136868d5)
(br 129
(k 7 20 0x5745c98d1925a454822cb2a9e24a6aa2a304b688a9113344f464899222968565154bc27aa198325e4fc4e9652b61fd31098861314b48c91828c81aaad8f64b5471151823552113113a8081aa458c94042e4c513e51c4ea4e2be1393244d5113145484e9aa192808274d52824444984c97a5a86498208d24c5299a4851b08a8cd336378a79312744895911e2e49b)
(br 106
(k 2 2 0x2841e527)
(br 94
(k 5 13 0x4c51123a29e9388096516a484a092b29e194969353045c90d)
(br 76
(k 1 0 0x0)
(br 112
(k 6 25 0x294304c512e2a44e8aaa421dc24c870a510c314609210c54749f88f25e4c49295526a564571214a4b48910c51fc33422d294b440452a4e23ab08484cd1942364997227c648a7)
(k 8 30 0xd213e2228d9b20935945a93913d53c308a115249cb487f0a7a524e8889b21264ac27d312b25549c92f1428a894a9a0ae49c24d1b2d25f5350a524e1fcac9772da1c45088530218a46d7d28e57cb49411744ad253344a48a89b11b3656f0a7888a4e4f43088d2ba4e46958415c45529236a984c43648da4e62a7e252161274388a7a3623c438612a6214c51429689c880a2a64864901434274454469610aa1b2388612d2244ac94d25e5042e8c91364993f1524e49397205b44999516a8093f4a49695f0e25f4929411524d4a98929b22e4cd1163244d8a709d2524e4b9a2a46c98a4225226a66caf92d0ee5a4a998919a4fc252a78c92724bc2492d1fc549772028694129a4848c95907b49c6c98224e484434454692da4f45292726a8d94f25a4e4a985d0ca2e51d)))))))))))))
(br 83
(br 117
(br 131
(k 8 38 0x1354b48c8a51471868195329623c9b83f8c34a48586191f2d656c5696d23254ca59372529089493617a47c5a86f2964dd3309708623d6315f26a8a8c08f2085a9e6192214d12e529b20fe2348c93a16523e304ab13a5044d51509688f11a51c9c956254b10d51bc498850f2364488b514f0813045049d16a0de9989992a3643c9634a43684597a1229b98a13e4d43791f13a22c1c89b17a314b91521350a3a5a2042a87d2c25240b90b066464c12aca9896a964dc4a53915f1b44a54d085454304a986d0f25348a96d1444b4d510e22a468968c12924e4aa9622324885594229e5289a952264524b913344453c2951f22a1b4aa87f25a2050d1552b4094a5a2f93553c9c98608f8814a4b58a50f254cc510a21c8691529236442c93152234314b11322b45092a12a47c3b881484d3)
(br 129
(k 8 44 0x2c605997a1fd312e2564509692ae52c9393727251ca08d91392954f10a25c2f4531311bc2f43dac22a44949d0bd4b44d8ad1411366085cd4f1e42948f10e18a2f4b792617a9085e9322c4495111120774d46c88512e2443c8a92b64dc4989d14f2ae4e4489530ea1aca52662b4888994643148896a14130447cbd27c234244a49312045687709e09a89e488ae8fe2c4939592824e4a3848a221ed4f1375fc4d492a5a1121784dcd90fc5e848844a6a3685e8a108a3145f0528f22445593e1b24947307b0a64b86290a29e6098625a17a988c309d4945489f1324455508b12d47cdb)
(k 8 30 0x3fa9e09730c894344f82f50d47c15f4351f36c2cc3b89f24430c88a322741628f8b926e1fcb08ad13e53ca397334c34c4353545453ca3a4e13926a56cac96324248c9398b2ae4b4bf97329a53ca4abe4d85995213530c918ad242454ac94717a504a788536428e34ca791f44451d272f62c68c89d1274546d91d1362a5250b3136364b511929e2cd29262354628a784d43b8b92baa785295d34cb495312751c9b8c12aa46d4929a127524a3afe4cca09211262f4cf859a3a1654dd5f15911523a409350b290aa38af9532c29086a8c51bc46c9306727c1aa2f4c0a9e1cc5697b1369385e8ab4cd310b2a9e5844d91513e2be23d33434252214a089d1822f48da9eab89a8628ee4cd1915d47d0b)))
(br 114
(k 7 23 0x54cc53165949a90b1322d491121474474b097a2be11aa792f16a5589e9191812ad7d1531568a8a99411f49283d8c95bc2ac242939224e8a786329662c2f89928642c938c14a422c4e94f14f266558732de4d898894860a3a8c8a12164944e89b2de264468c524e22c5a90e1824bd0d0c914a2f51f)
(br 105
(br 112
(k 7 30 0x9ea4216329690a6e126204438409861dc3c8892ba1549aa520ee47c8508155c4a56111a23e4a840942264528484c12744a4cb021cb54a52712d2a42b2608930ee30c979372c28584d4c335425e9e90b15232c949270ee9284b4c1222a3861a020b51829689ba4a2a44a8a52ae25a6a96224247cb9)
(br 97
(br 133
(k 7 19 0x4291506d2e6484182b3a4e474a10429271b5591572928385656920e3b9651691014c4939250814850308126a9b84546d51c25eb394926e9982c54f17d24aa48992ae20c359331fc4846a9012ca4949e96d28253cac91d21a1e49b8852528f8908d50b11fc9a92225247c9991927a4c4838d523a1fca5)
(k 8 32 0x83883915232494be96513e25a3fa524c49e89118a51cbf9011654ccb98a509a49ca189290125a5f49799326651d4914f14f454908570e68189790d4dc25e9b9b214f17c809570f22446c92124e5bcb990313e5088692159c2de3f9212ce8891f1152024944548123a55c4b50711f286888428d920e998aaa7220e40c438890ce2852125e266868555212664d4128d921a214a392a0fe2064290d23a4e41fd552424f83648e858a2a5f4812ca2069a8c0a0229ea3881a626089a93314753c808b1a424c5291111252422690d272404969221031b221569266444979570c12669488a8fe26640c4aa024344cc9156410229a90a064a49995f23a4bc8393924a434a52ac26e51c948a114f20481a0259c9389394123a4a49692526627898a424bc1028aa1a206529351064451b))
(br 134
(k 6 22 0x2c232c4d8792524bc8f8a90e62e4838870b953c1b51506d5644a4ac8c129a5055d13a22a5a9111332944f92d)
(br 92
(k 8 32 0x3b82ad1f2ca4d4a59390de9987310e53cbd86b0c226cb483643789b1024cd072aa1e45cc43a628a82493a222488998d52725a8999393040b14e4a493126a5ac378a5364359332969492514922247c3c957122364359710de2d4608da19f0de4d4b2a2a29e1b5690f2274498b526e244ab91f42c47494a5e18d57c4e95d2825545a8730772be6a92906f4544386ca5e1b488a4205353c888672de2169b89b46c06f26aa49312668a96927a2449795d097a16908d92de304a1a4e047d332868a94d2c65c4488c09562364e90726e485111154bca79b6052a9e47c8aa4a1d4b08978368eaac898a6a1b24292713a14a5a8c12ae162488a78a523455485a4226a53c811355c42d54104e89e4c91140c2ca2be53d4916a859573025749c8d918225e9091f20636ca9)
(br 86
(k 5 12 0x4d9153049988ea1627cb792709387910a1d4499824a50114a47c1cd11)
(br 142
(k 7 21 0x1cc1cc21c8122a608c516f3649784bd211b28391f08a84398a55a5a1073653710b27a20e90860a6e1626592205f32c4049123e5bc979654cc23e42d152424b4d50731212ac31a72107454939331321d4968d51333149b0a103b90e7049b9631622652d14f3646589f24e48453d0b29647c99a5229e29e608ab07d42c548d50921822928596229e5088a9364d46d92f46c52925)
(br 131
(k 1 0 0x0)
(br 133
(k 6 18 0x32c8a86a96a2022d49d49c455610b555c4f54b1154a45cc949412d252caf982048a9e93a364cc8c812949cc127d210c51829b881a3e0d52444e8c52ac2047f)
(k 8 30 0x13a2ae2524cd1526e29a9c888a5a629210cb10a254d9099a025487308b206364245010e64a4b104d07c222b28731034f49988525227a9c94a13e17c9c86f25a4844291926a454a09822423049704e81cc874444d465a524f87252933a2344487d1b22844e876062a584b0d618232c2d4b11521626282924d9215555322a12c3e840a6a16248865a222424685a8912744a58f07913abf86b29680819c2798a4c82fa360872c4244c5354494db09d2224e46a898a9e5282d51129a091404a39964b49089524a4f432c9693d24a54cb10753055f04898a21c5a84b13235440cdb0d637a4e1124f48aa5e09d11a819472be354b4862a724b440cb126645450d1125e4847f0d906926620455855a6e628db1532a42c52d17b1cc3b8a7a024846a8c12524551f)))))))))
(br 142
(k 8 30 0x254bf92f12755452a42216488859165d45d5610935bc9b8d51564cc6294f21a042cc33023f95f1624ccb58930de364c118a5bcba92f46c4791f0236409862c44983f9432ca4d4988c32440fe5993e1243b8d93041168598a1bc6a8859964ccb792f11e47d1507f1822361561063d9372961cca19b25644544088f11a2943c8e121626c2a91b25c45493a6a1824a5570c12f4c31272aeba84b92647c2443b93723e26c8aa6614a4286088722c6a84b82f4c111e53c73116434cb40442c8fa0e20e9c883a5a24e2a63844888f2c2659992c646c9c92d1aa41c869250fe548db)
(br 108
(br 131
(k 4 14 0x3149e92f56c5092d23217ca189f09e55ca795f)
(br 96
(k 5 15 0x32d1915646c30c48a6a57ca188b1725649689aa2a3143f929)
(br 97
(k 8 26 0x16752c6584b8a68d4a324f49a8a124a6acaf92f2a6a58671635ed271114dc25cb904b96f52d5b097014d1f31e5bca194b4449689f58cac94f18a154ab13703fa6eb68632664a44f55b242202b1894a5a59c9a92f1424943992746c5d48d824a888b1282534154a50a54d47f076464658b091b09f4dc790c52444d498aae0f232d7353c4945cc929412d24e4ab9152f62f6244a698b26a17c39956a786b14f4bccd8ce1a331656c9a84c996a7811d752363386b0c627824a558fe455591332965bc9ab560b91e49716114f1222144480b10e23e8c87b3561dc2f91b14f0ecab0da236398c58d618c4d47905984d46b2729b8a78f61668d9610b9a9e4689ba323f8732cea58464ab1664b816f494a69152ee27ca398f1fd4b03fa6a9b89756c0431fcab23218c3987912e03fae6a79a32424642f91b1eca999b2fe56d7b58c4d44b87b49d03)
(k 8 29 0x11131448c4452740c3793710a2a4ba84b29648424e19c13a9394a1bccb1271fcb187b07b56c4d51b1274842954b11b24c5884091b2f42585e916598938b34a446c8710315208340cc52e40fe0ce2965c9112360ceb196f0fe6284f1625ec32d270c62c654865a3224e43a06225250b30b349c9710305e8b92944e96608094a21503069172154b784f0c28898a12c4893310e558488339969683b92712e2447d0871192ac7305648140c938a9202284082989222542e8b112e32c4684f0fe1cc3e88915a8a8938971262ac568891521fc3987d17a2c4b5))))
(br 82
(k 3 3 0xde16254ccb)
(br 85
(k 6 20 0x25c42c4a41fd0d14f4551b14247cc323231446d2d2b241c6589f1010b948462890a6a2d41349140c1365644bd1530c489810de464af8c50fe25e8da6621ab5982096458db)
(k 8 28 0x244479372522225c98a12723ccb014d2448d8b540c9a98a13ca08bd2a4a59572664a52d10321c0b31362f4468550f652c3485f40c8f90726e628fe1964b86587f25a4dc439292369090d14b1cc2e4d5040d2736c4c93a324708c308a92d0c656cac84b2329794f21a4a43d8488fe20240cb109b2362442368089892a12a948a7a2a50d2f03aa2a3f88d88aa6a3b810294a164288097b2862048584db02134bd12f4b440d1912125a4d4a788110b4555f11b26e4544295b25a4856f0a9abe2b28193741c59415546c99ac6a48a117a08426899a522663396f434c30b91624582450310e4049692921a1b45a9261bc4a4938bd31e42cbf95f38413540c52d371362be1d8bd1061023f9862c43d8e121a22c9f03fa16324a790d2523851f0c913142c8f848a9e2c42054b1275bc30c4da0224e564968c54d412e4e94f45427c8aa522524f4e10c32424f4ac94b2d6554b79291c29b90d32cc1))))))))
(br 109
(k 8 38 0x968fe5584fcc127a59cbf90d24655c9b9a62644894715a2946a89d2063240751fcb792b1061ac498951222a51513a2649b9472664c42b4e12224348d8d514a24e2868196a2626492e22a59893a2604ea7e44cad9365c88f1d62f44fc1425589b9a66048aa4222a978d50ab2f4af890996274ae9392da1a698869ab2157484b30c152c2ac699412be3249b86b4cc1fc97a0646c4785e94a3850102629f9364dc8884d8b33ac3ad1d09b34c2d4a512d41c479131c24b8b91965882ac69a2a264899111622f4528e129640c5a98a05092f474658b31aa3245e92e4b434d1b13a2fe8994b206314938e114a2e4478eb1dc4a54f13f11e24d1f)
(br 79
(br 105
(br 112
(k 6 30 0x1062044287106095a3985aa3e1f423856a7e58c298498be1263b88d13221c488b798642c4a84194a25a4d86191209b4b5390b549c1fca10a51825884d952404294cb)
(br 101
(k 7 26 0x8c89103652910a528912329392d0874441f51f125222328570a9404a585299a252464c110128449866a2a02ba4e45449a024449b1013540ca4545099a19ab483716222442c808fa26c6c8572ae55825c49cc127e85983136244a591f1aa14a669371264b51d1311032c4474ab4e42ac93889152294355314844550d)
(br 77
(k 7 33 0xc5404618cd2562023f87712613f08a8c30ea5c49e94d35e5552920262d9714a224628b10aea19ab2ae244a98a1a4e3ad1125e159554354210f22948e8931d6b7893888a864bc548eb1864e490ace16a868568c514a2c4488eb08524e5aa9e2de202a48852ce314499822225549394d29e3548e9294b426219aa79353565bc469532ac179610e52c44482f8ae3041fc9f98624c454d514a10150c9098349d03)
(br 117
(k 4 13 0x1112ba3645886529a4d46a9252aa29494915)
(br 65
(k 6 15 0x2165284ac8fa22484b39391973069398614a9886293a2a6608529621022224e90325a4846c8c32525ecb6885a6260c87061a3a6a90d)
(br 67
(k 3 6 0x4ac8093922a6293f)
(br 147
(k 2 2 0x85961)
(br 177
(k 7 31 0xcd04595a2544490d1222c41b9a318a1423d8a902fa42858859322162ac2a4ab99a3ea3e18a528668ab222a181164499714a0e4949a318a1cc179870c613c9f85b3365cc3f84709a9564a50b2864451f22a5bcbd9861a12b222a8892314a2224594f05f40c2ad0d0f62451f0ab0bc244b1077216454b782f2865f4919821fc530a508b30c6c96a5ac3154b)
(k 8 25 0x1214043145686c95619a6097b0ea16d032524546a8509221ca5a86ca3a18230d0d0b51864b52b0c32428882946192912118655b164fc5ecb78c527e299a32a64ac8ea161422947b0912c42ac11f1fc455692222029595622414c5712b2d28582b8da216908bb82b306cf90d3342568881f26a6ac8690107626e8586712e1b43c98615a3181188606f2b49301cac5a164acad08a92d2a64349c99aa78958761f4284d91cc23e434c325a2049f93126e1b49088fa0660821a95a2a40c908c32da1754adbb11f27eb98b6216488488ad1ec23a4dcc52c477)))))))))
(br 101
(br 129
(br 106
(k 1 0 0x0)
(br 102
(k 8 32 0x48a161562d84725a18c5488913613a2a42a45b1112029397713654c4298a27e5bc2b9752da57c4c8a108e5ec3a91f15649c469152a626c8590103e224c31112164042b95322a21444ad210eab8598da05b30c4e9771362247909f8574a593f26e4093a6288708d2ac2448913624a428790951b442d6914224a54854a5a55c2ad15111061d3726245455a224942395f0f2489410ae214ab86324e4b44d8890ea404c319c4444dc2d8852ae5289b1121b43c89e2be17c438c325a26c54a420891b2194c52ba49c4d86d2ae11c4392113a4b48a8571325045091622a484c1)
(k 8 29 0x13f4d44e837244ab10a1e4458244ab23c2b84789149c2648f95b1424b84e82b29449c21ca506e23c2e86f11a1b49e91510a5d46085f1421e4464c3116a982224c4a994a13c9a9611326c82449d11a598370911248a86d0c322c4285725a2c4c505293a3e89a9271944f48886f12a264589192865049a9611163044449a860a7a1b2468938461662f9432b6464911534843044e90e47c49c970971f4234a11194c42326095624e969023025e84789d0c510b2025549a94a4b52711a2f460921156454509521622b24c4c33066acad861a3e0ea60856d4f4fcb788ca7a27a4d5110ac98aa592d2429b89a8a92224dc8c88531a18621493aea11e2a5692aa1164455d0c328430d2110e101534b117a15c364ab0911528a92d5b41214052714260cad8c10f21d49b)))
(k 8 31 0xe127424e4047091f232474489024b85d1861bc9a82cc4a92719a4b88f13a1bc91a2a2646a8a1021655a2a4e4a786522648c4d8cd12a1147089d26e204c12240ea6194b30654cad93723e528609160296909664b99a5ec4794f13649880880a4e0b6858890c63584c4970b349d11020224a404672942448f0ae304cd49cb09531aa4dc5598a246588bd05bcc53348a8b11c25484589717a2c46d045897334334a94b444442d29094ac222a448cd0ee27e9888aa5647c929191274445492e2ee0c5585274042ac88a9617912e5bc42921182614548a0a4a4f43150149ca58ab27448c49c974b429493a722229b86183723c3148c8a922cd90264cd4550d))
(br 117
(k 8 32 0x668294d911a1424c46c89d42c28485a9213a44d1108994a4d4af95b12a35897132244444b92cc42c7507f0ea36442cb947c23e2f50b43442cb505ca162044193925a4a456a0e2a4364930b313136561050a3e26a2543a91d42c919611261dcc1052a16364b1066a262f44292d1324d4488b921a2d4889251944e459a320a510b49c5886311a6c90d1524648391e0c1156264528b12061d50b12203440c792421ac5c93925a22c4993615a4484d494919444868b11822e52b0b145416a8f9aa11a4a436436447a62534a09571072045294b0a7a2a4fc97852852a0e948bd182a488a9291fc4fca495b26290a164e48e92d14f24e4b49ca322164d441d192249281b259a62294465252be5e45cd2725e1669c96f14b4844650708f22496a0607723c16aa7a3227e839152928889391914a5bcc19290ce22c6095f1129585e915434c3)
(br 114
(k 1 0 0x0)
(br 84
(k 1 0 0x0)
(br 97
(br 108
(br 150
(k 5 21 0x14b0ada6e494d588b2ee5649897b20e9f9392a6256b788f135454399191ab49cc191f)
(br 129
(k 8 30 0xf24784c4b88a10e262c809212329a8bd11e5983c8d650488977137564a996d1370b989b8ee524af90b2dea58d622442d192fe4c56302b8970e29f87713f42c399560ab2642e63f8b3314174bd0b7b16888730fa2242cca13562e467018a3b9012048c8492629b873088a6e07c8f29458d7b0314a516a9b88a88f1121c48c9212225044f44780b1125253f0e62348117a0d614cb913f54d5b0b3102504ac8a11121663893f0c6234c110110b1c43389e8c611c8b0ab9121165653d2022c62c61acab4642ad5308f56c58c530ee0ee494ad9724fc0d69a88b29e1fd1547c4dc4591f41c53d27)
(k 8 28 0x90a225bc60893890a869f94f0314948633562342f83f9069f9074444a5272de222a997b1422e41d87318220e4591d45424a4f4559754444b8c129a95894825d595844a4b096f19a574a593548448483ae61ac4482f956106988b0840a0e2948b16749c9291913124a4643f87314a3b8949732ea58cb78b927e16c398ab53c5249384b8c12e52b0a6a7e8fa16127204a694f28256c49d4b12719c55a0221653c809271664788889a8ab4fcae95f2324c537022d4b22a8093513f55d39)))
(br 75
(k 7 24 0x10a8590155c1d466a924dc3050d0cd2542b866a5a5983f8fa0ee4183aa3e2a64dca11323542acbd17214242c49c5e85d3049b8e1226252668aba0e0e22f9192d40c125a3aa6e2042ad312c61dc3e90717214c9388b40c17521643494a6a5f48a92b1c2334c1060a165085090649c6a9121291563f90144449ca5)
(br 102
(k 8 24 0x44c26d5320e56c858670359973064543b8889664e497889adea589396322a8588597b4fc66c9f98b35e42c3384726c21693b0e56c8392b4a48f82cc858a552d3709695b4fd0d10b2865fc4c87d2724dc4291325a22c1fd1f2020d2144a09010b50c44a885272628a10b65585984d88122a56c5bc4895b08d62c2ac9e95b2de9b9662ae8398a1562b4508c147c4d475055a2a908314b51822b4319212bea9927098a2249d0106b137405410ad2240ca5bc8084089223c428b54dc979352fa18c9083baa61e422d1f13649cbd94a1414dc9a9631554849f8bea2a1122844a98727e4d4a542d0301ad3f25a8f9012ae5ec3188a87f1d447885a964ac73)
(k 8 25 0x35a2a4743887311a4643050b02e4c11611ac3f88aa6281847d6308f29685a423848991d21a9a88a90a0c140d2d026c8598b28241c9ba6a11526c990e24c444860a328190d1c24755911521a948384948d53021dd1520659ca191325a2252709fa16528206938f223e49c9c8651061564492b13655c8a90d23a4a4c14043848098a0ab166818598ce20ca992707d23c508b921a1cc1c23fa521c23c9691274048f9214441c28a82150b20eab89aa3e1214c48a95524e2344da0622a5c90222a484b091918241c8e931226434ae92d1aa2064d44dc4548589b40c40cab2265a88aa3a4346a88d17422a9a98a25a4aca791f24244c8ca220fe53d2911125623c81967226225271150ea4088087f2948b))))
(br 106
(k 2 2 0x45527)
(br 129
(k 8 27 0x5c8ac821c419829888f24a5d43c86f10a274a089914a18233a162163d83395b5dc305630b91ac043122b9a1619d270524c156c5b0811fc25cbd0c50b93048c87b14a2f42d96a0ab3045c9360b907f4548583f93f18a2de9295618a3649387f0ea4c45b4d4528a793a18a0ee8586532e4f43a8ad4dc3648582e57349c485371364c54125a27e1564f4c498129250c628ad29a9b9232ae49c9091511e80856c5b2864fc1dcab15a2b624c6511e26e468a10b54543c90107f274314438d61565c8628812024d927444cd)
(br 94
(k 2 2 0x2942e527)
(br 75
(k 7 28 0x2e85305f156040a4e6c8a6102a589326e2e43a9821bc4ad110531ac1d4b513a10b1821582224a527242174498561acad8a60d656d3f0535dc9b88595606b10c871112d44dc7513f1bc142275272565fcb795b10b55c9f9371014459333424e66a7224e18c608b61531ac234ab2c2465630ab99a8684052121659443a2626a21c9393127a2c43891923a19a89a5a2644b4e1)
(k 8 29 0x9091512142c4887724614ca589baee22a9486f13a58c3354f04395626d110b626e9680ba404209390dc28895182244cd0de16c8e89b31424255ccd44c0a14443c99a4dc404d90b6274b52c222a2348891343444c6290b294708858304cd4a44e9630b648c8c89489d182285012264b44a4b091910e57d1113606b0868a8d92e4304334d916a48c2d9110d64644da42122274222488872561bcb78850d20ec2486c93a194c5136494898e10cba020d64bd2929a50c9182f14f11c0d83b2be08e57c8093124a85835b162aebf8af8f64b44b51306525a1a45087731611c37256256b786c92d2223782d936668388690c126c6c935256244708a52d47f0cd1023648f2a693893)))))))))))
(br 75
(br 105
(br 101
(k 6 27 0x19a2668e95510e52c1d53f10a4946a854a2a1224a8d911f27e4f4a52720cd4cd0d25a0ee8882f8a540c2a44a936224729560808a66683e94a1d46a88b1320dcb791109914a35443a7e0ee0dc5f07e3649d1c21b4938a1)
(br 92
(br 114
(k 1 0 0x0)
(br 55
(k 6 22 0x2f81a49892122c858230a6c591b0ba2ac4c82745f1dc43835a4e354574e104ca562942992f21675807e498be59c83823122a183b90213a3689b)
(br 143
(k 8 26 0x384b12ca22a7593f29a1ac9884f51508b24ca09372de204a68912ae5944acc0a6613a9fa220da8e87589d1e44550d25213a3aca510722a4c49f86b1c25484c4a5111264308e12924fc558c3252474408910921b48511d1154c4359490e6504ab94d0a54849f9290ba4d49c8eb3644fca69412562744c8b12b24a47091d21a214b2a161654544c48a93f26e9aa060ba4848a88b19a444118818e64744556508e17c7090d18b1561dc2f91d4e475a4a1152c4d5)
(k 8 27 0x77099a7e858d514a4e486a6e1c23064ccb12fe266528d526a8383bb565ccb3813324249cb38831a42393720e26466a224d46082c48326e6c9162ac21a8616215f454aea0e384988c119a49c4d91b2040fc40a8e17323a4e53f24e4d4aa9250d627e9b9675bc27e9ba060a14548688193a0bd2f11d06d1152743985d1223049c8eb0c24d4408be4a4a388a86b156186998731d649c17ca528e6ca5604748b0ad0ee4693d57c8183b85a20ea18390c20770caaf962174948a517c118e113211c1dc830aa883a2a2f8cd2de04c23879122264428609064092602f42c0dc2e88d24c4d933107364a9))))
(br 97
(k 8 25 0x750cd13312b42cd929488915156184809471070ab42c809150ab1f4968204ab232194c10c20be9b8d547c30423e8594b15649ca50b227e889250c2298508ae0ea8684846c8be244b9a0612a20c178591824347f055a024d8102564839561fc2c87910a2f96d1d649c7091112220c6686322420c8f93207f1420ab26a2f87f23649c70912156428653048589f92a256278809aa4441846693220c3049b08d1326c89107e3b86d12b10b1d623a958be10c2b9192624049481ec9487710242c6d15f3ac2184098b256405331154e42544f07730448885857d1517cb99672ca4944cd2f2866cab204352d0ca2fab224489077050a5622c8309c2524dcae9b25283b92d1332042790126c5cd4707726e0d2a18fe0fe8189f8aca0e27e4da22000d1524a59448ab22242b8ba20c604810ca0e422d0d09a4fc455112521165290b47cb1)
(k 8 46 0x7d47445426a454458912b43c88525e499530731bc15c750921948d871101224728a914a4344a87d3343347b0ad234408d502423e9572de4f499963474ac81d04e0c42c86f29a50494841c2f99a50c398ea13c40899a166089d2220fa2986b1322423889fa1a3644892f2063945488914a1224a95620c15a60860a3e4042f9c20be0dc51ce12c41b22144c8a51428e8e10b14c4870949c235454a4e10a01fcb1474c12c659c3d8ee0fc22d311c22a45090324e4446a8a526c444eb))))
(br 101
(br 112
(k 4 9 0x6093f2743086b12647c5e961)
(br 102
(k 8 26 0x8f0911d41d4b50a61dca985511a2842cc930d626422a59a1a13f30c10b30d3f0f222cd90d64347289329422c8917313254847493093434a998211e4d82265987d09e1d44c9262949d094a7e2264944c53f0ca4745a891484ba8b3a2a27ea1840ae62422184688a8be59844cb993123a23d2111f17344d3f19c2148a98210244c3791111e47c2344d48124c3a8b51541dc2350109e47cbd95f2669c90d12127e454a59752664a84e9154ac444365134b4244e512f22a0e6a587d2424cc9f86c93f1bc3588f2a40ee8a82f88f0de408e526cab)
(br 114
(k 7 24 0x6c45a9cb086a7e4c92b27252d130f22348a92f09149ca08a116f24c6084888f1822842ac5b11650c3888d24e64864a3e0de0ea528912a609ebf92507e25e4796712622c8f9271428e814289a4247c5a97a0732d25e84094a24c4385aa522340e49d21a4c45f08e90d2be1cc458c12524b427a2656ca192b0a549c9884593a2445493611323a57c9791f03a1c4488c92846d)
(br 108
(k 8 22 0x990ab07b294458952a5131212d444c870a945422a8ea160f68884b51d26247c8888f4644f4598c12e68181774fcab182859032220e43888b1429982548994a21c6085293a4448191512257c4c87907e1bc4786d116468244858be0fc278590ee54c8c8951521ec3389d2663044684c8e69385a8fa12511c8c85296a5241584491917c60859a5e50c4b51f1132841c51d22a0c11c50109523a4644c8a52ac4a4cc97513f1644fc77122474929150da24e598891613042649fa0612a3884088f2844bcb511d4dc1b51f42c2944a8790a50be3b88b08f4045d5111224544c86d234c3)
(k 7 24 0x8a94111949c908812224a48684c80aa224b50f22cd2710e2749795b40c8f8691568089393721a4cc4d9211aa47c278591524886f23a44c2f42fa8e956464af9591132744088a8475212269fa164dc55d1f0c24b48688591526a2344d88113a818558de6082448a85725a5591923e22c5e9291523544c95f11e444325134c4264818549223585a83546b42c4e94a24244c4896f1524b49b91114a43493)))))
(br 97
(br 117
(k 6 19 0x46d3742c7f16a1d4838a126613c5288390b2321b25991e0ee94883a2a10742c830d915b0f28591524e1fc8191b4bc51c464b122446483a5616655ca99630a656cb685f21a59c448ada0e46511)
(br 108
(br 133
(k 7 21 0x898ee29657c5993f29ab08ae8ca1cc5a88902951d4fd0710726a574c5a66266958a5aca29a4a5190aea26464328772ce5cc9792b2ac2cd2508b29629656cb308157c398890a18be4c4ad956166978929491dc4bd730b124e47a2a0b94fc89a3e2869b83f9311850ee8f93324e4fc2c29890124a58c3988956c584aea6e46503)
(k 8 29 0x17d11356235430cd0a516a909292da6acbd91d2b24c4a1859a2a9a88e9252a65ec5b5374e452c8b1314f53f266222112ad8b6a2a4cc3189aa726ec50d8b0f24b49ea3e26647d1913f08fa864642183f05e44c4185722cb092d26e23d07083a3e3d816d132fe59ca1a4e22649c99a562da09c89fa5a5588b4d4a9a2623eb189a8f655c8384448f4cc41d1509fa26418c29664ac93ade13323456d4323e2cc9693524e1fcab89695652d2f0a596f1fca19533064bc98844ab62e452d250ca26a8c83da4e25e958b79165948f90726e58c9c915266af84855f0c61e4529630fa20c329072ae1568a87318b47c50846aa6266478a5a6e29654d2740418c9987f0afa6e0c6449472824bc1793f17216c3f83fac22964bc27e495bf4dcbf88ca3e22d7311959d6304623e62c3192f28e17a3f84702317c2da6223ed189f8a60b34d49895f11aad8b18f623283897af649d03))
(br 96
(k 8 23 0x25221a61464857cb3162aa88590a21a5a8a391d2662d4709295942253546c8c82850b2662243b87307326e5e98f2e624e5a81123a88516a4ccbd10727a4fc8ea925588585e966554429029086693517a2cc869192be49c2c51b4b411641c99855a164044aa422851f0ab5642165588588395649c8119a29222cad9632fe54c2d90125e5983ba361669681fccd23e8688090b21a4b4434b36a4be84347f21427e9490d08926c15cb323e5081163aa522c48f8e12d5150af9122349a9550c616c5087b16652c9992f0a62629f95b2f623e4fd0b0ab26c4051b24e818b9)
(br 92
(k 1 0 0x0)
(br 80
(k 7 23 0x20642cb096a354b693925641c9f9111024a48694308f034a864ac3e90317c3350b0ee47c4085545422a4446a93d252254b516615c408a54842b64d8cd30214c418772568d89aa26474708478cd49c16619a258e120e44cb524e4841c9110c22546487717a2943f)
(br 68
(k 6 21 0x20eb194309690326ab19430ce2c6889362b245485a3e33441c2f48f2fa335210669368d84da5621a41881a4e44cb50ba32440877)
(k 8 31 0x4b41d5352564948696a202bf8692224fc4b48c93123a20441a7a2029c8770f2214b7866a4e02c4b51aa9f8790ee2046493652c8e88d1c24c49594324e1628585655b2aa4949e94b25650c4691d1aa5f4649711024c4c190b2069788522216a1dd014542224049c96a1352d52d0ee42c42a5227e2140b51d5154b4888772ce4dc26d032324ac419274cc58c9390b2f42162c4b992527a4fc9490d1034e4999112265a9892de214959070a61dc4182a8e14543ca3e08089fa161044a4b310b26c9e85289a23e2d8b533433485047916819191d4ba8bd2221e496a420ad99aa485a90a4dc5292d162444b08bd11521681866a5613d1b11520612d2c62c2888d5236385150d51549b8b18d5404b310d47c40c7d12b07d2ac4d8ee12921a26ccd2544a47911123e44c9587d10646ca508f16a4c84d97a09b23c17c952c47f)))))))
(br 68
(k 1 1 0xa9)
(br 89
(br 117
(k 6 21 0x206858ab2322ea2548d86910221c468ab08d97a428fe2569a8859321bc4e86c8b119a444b924a2225a83fa5223c4c4589033542e515)
(br 106
(k 5 15 0x10110e22ab386111e2a44c89d25a464958e12522e4b5)
(br 102
(k 8 31 0x10b29a17246c86a3a1d45a92913d1bc0c5a824c52142c9a9732924ac9b92d13527eb793d0814049c98f10143423a9fa520752d56310b46cab14309e9561268da164ac4d90e24224c86889a5a2528a89aa7ebf88a852d1d4049e85595929a52d0b15721646d294bc4a44f41fcaf8d2558b91025dc3194121a54c8d82b93623680a220b50a622cd922a1541d49b07f2a49491e22a17c1bc752ba4dc26d1b11e4bca692526a0ad2564a48d9356449305d1fc4d4a491b27e0a6b197728244c88a1a21a24d2d1774f417286a7264827a2f9261bc3047f13623c2ac4549307746c1546b10e26c4aa0225e1fd631154e410aaba261d48d08593d23659d572924fc508b928623c8991149c46c4992125a7088a90b2362044d8a091a0feb194d22625e9088090b384205271b223c9d)
(k 8 26 0x17a45442d270872c4365651325c858a72152b188d0ea2ca4e91925a1fc8d9011363242029389396258c4a4772ca2924043a9562425e8809260b112685ab227449cd92324b427e808d913a57c8ca0615f2ac9696f26a46c949194e427424d032e4c11011825a88d90b12a708116388ab0b91bc564b51321fc319b28890d12125610222a0874549aaae26a8d8a90ee55849a9606e21c4a9621565c91910b12cc112f58c2049b0c12f45a50d11e0d942c9a86f2422a5271324e4254e125a8e80fe43a422165c88d16249c49cbd1522569789d1361622f501090982968991c232513))))
(k 6 19 0x13625e858979b21bcbd09b3343892924a2225a91b22a2a42f4d525a2742b44d89124a294949151b242c2c48faea1bc4c87115223c4e8fe0fa25e4d88f2524545c8d91aa9a919))))))
(br 89
(k 1 0 0x0)
(br 105
(k 8 35 0x8e8914b43586509a22c4a84a88e947314919621e4474a9045a5a668a38930da244278b11dc25a3ac499564e822cab06659c4e8cd11506b334810921b44890a0eb304448911061a4868498ee2544e83f09e1b4750eb2341569f8b0a2a6a8234cd44422a254ab07f24c6a8911022a4a10b12646c87594a097a2a2ac4892611c298832561ec3693f09226cb90b912612a3fa421568188889509e58c4e8d51622643688312226c5296a136708808d90e12d44c84a89e0ae4d88585f0ae2169f95612d1b4b1103444a38508c13564445586b28e1594fc2787e3b8364b909530455891204c341c8715a57c8f8cb)
(br 141
(k 1 0 0x0)
(br 63
(k 7 49 0xeb25a52488885122264448a1206354998531061dc0eb53c999232aa4bca393f2fa5bcb091327a2349495b09922a669252025248898a484568731222846c9371aa42c8f23a27449821ceb18a444228d51164d94b0c61b44a8a917a58cab9311c249c648b5)
(br 69
(k 8 32 0x13544c9493d24e52c3a89512224e2f4b526648c4189d15d17a1ac858831364a48694a55c9588d0ee136244c523e4c44c4d90cb334af8c92862b4588b9099ab22ac4cc9f82064798a53d370b657c1589faa613c3188d33423899a1620c8e94322629e57c4685b08e50c9fac60314675cc8c84723ca996330e62c4fc830b650d7b10b18f4cc772561352825ec2998b226479370d60b1232998c50c353c549392422356f14f58ccf97f06b2164855f08d0419868589d0a5314898a94fca992b17a7589f8eb30410b0c523ceb2a64aca195613f54c58d5f2d614ca1a06282c38af8ce1569988323a48c70a3e0beab85ad3f29e5045495314942c8a933106378bd9332064d94b41c32c93)
(br 77
(k 7 35 0x478be8a92c244cab0ea284438b50b549c44d6f09f96a948475572d24a4cd09396a368528f20a92aca18a111a2044489324453c628910f21c43286d0a62a4318570ce1ec499871060dc938a10ea2345a93a27e55c5a92b28631e9985aab2868214548439024e45e96f14240c908b5122234999566084186f18a4c4668911822f9962b4588b909510b30423ccd41c2665ec2f99640c3696316a4bc1babe17a2acb78e611e6183f)
(br 131
(k 8 29 0x5cc9790b03395b464b785291a0f6bd85aabe1d61b89a8da3841b275a1607594a2549a8e12023348a8ad2448123c11e81a3e27e334204eb0b51ccab0338b523c08f2d4338f64ac858489d6294ab86b11c1989e1d62065a8b6618574ab25a5346a86b26a16a8184f0c6364588990b52447091d0f215d364a50da6284887591e2d4830274873144b4cd1bc40c2d49a92b0f619ca18e110608323c731d43c8c5162354378cd13a11e40972324156314eb172474a798219aa588a8c12a42d43654f2b2404bd02f9825a43088d16a2e4378bd1521dc93)
(k 8 39 0xea3242168993a20c1984386f244928b518a59c9384649913927a4d4aa9472964fcb797113a224be89929a5291521a24a9385aa525044c4930559226487323c23c559252841dc14a6c8a90c2156a090a4344bd610e24844aca124e1b41562febb91323c338a124e21ccf88d1261cc8692263d1d0c524a274468a913d4c49592908f4342ad6d08767c1dc730ab44c474a124e6685589f88d21cb78b524e6088989896719a4cc868912955f021499092584498892621324a49d1b22268c8a103ea1660839a6a26a4685ed1d0c53348f2ac3683b9222325a8c904091d4649a96d0552443187129424452a4e14b262504899561566689d06c95615c4e927282294ab93211e468278e62ae608b52a44c55f53c2ac3989e91e504348a0aa6494b789924e284294b52f42525a92521a4c446893192314668c10fc142548b547c2844c89110a1cc4091d216234648c513a24e4190d19a4c4af8c117ccb15a2c45c943))))))))))))),
(br 107
(br 102
(br 129
(br 100
(k 8 27 0x46d150af2822a249c8b26654caf9434044356108b1ac4894508b1d42bc930fe08b26c2349395e11a8f8930b21fca193a4dc47c8a90213647c1f86f254266a08932c24dc9894f09d54c3d95a2028881fd0d26422c47ca7845a2a499530f6222468a789e4fc4e88a8d62642bd0d24e5c84cd0d296047d4f24c8b25652c3d97246c9b86b1024552510d13a48c4a86b0ea4dc4c91124a24ca513115514a908570ce13c9391b2224048692542c0ca53c1949b9a12964ec57931292544a693f25a9591649c42d4110d44491842d5d4840de4849393f1d480880a8214c584af26a8d853cafa164dd250a092524e19c5f1462bc9f9472e4b3)
(br 82
(k 8 29 0x498868d92922a44444c5372420ca434a2821c2b5450b16546c4c488a7e9296623c9981d95e2242ee99a0247c1d44344f45bc43a1692892a364041ad2710d484b31a60f65188f040a164f840a662242028895e15e8f91624a3643648128e54c9991f112404479960932bc8588926442c42d011752ba888a11535c4aa885a6a23e9094d08593632c518888fe0f6478908b22a44f9b25a89082420d2ac9a132252d0b2762bcb308a2b253c8110b32cbc9312e21529193f10b46ca9a4a51c83933022ab2624a991b24651cb89210de86898a3e26680890afa2649d)
(br 76
(k 8 34 0x27e4ac26e9289112524e1f54105a41c4952327c269471461e4a494523e1368689f8c219c42d1b2a22166989291e24a9688695e20447c919112ae28c3d8d92164dc4088687929620c918d32864dc508d92164a92611b11e48c4fa2221647d3708f24c969451022353d08696a3648f88f1a65545188d1d44d49f92b24e23c8d98d2a24b42b88136a5d4aa94510a5648f8a324a988434af27415113a5186110a46ca1a3e262494af1111a428c6b09d4f4a992727e13c15c750f62344f89a84f4959371acc28814948685f29e1412224f8ea46c4e86110a8588f2e426648d0d2244948d89516a24a858811b2548136928af2464b4b511e1dc5489f1024c44e88fa1a42ccb)
(br 87
(k 5 25 0xa385c9332d250469883444a692d27e41c939210f62d42686121a1bca98892025148d89d)
(br 153
(k 5 20 0x4341d4b926e534928791421b42b9430ba14c4e88b152060946a0879286408a08fe42c37869)
(br 73
(k 8 27 0xea434448a10951631665d4a58d320498a8223ea788f1212748092d05c9028a85983f91627c69050a6a18c968d308128d5901cc9f0fe4c49094113a3644491640422c6511e5482b48a9024049683f1669d853c8148c504428859350ca59c909152b259a4a26a30259a8e1160fec08791224b43b9231062144a81fc56b024b48a93530e3024f883085a6ecd96626e55c428951065d4b192d0f2b7855056a6e698309361725185c8c659ca388f4444dc5152514651cab90125a4848f88f5342cc2b486a22378a68379372ae4d4548d30e68586712522a33e60ca596726a18d4f13a222a68d322c6c845a3e2243ac9b20228c8d03a8a5a2a1bc8b10d53c2e5592ca2fa4dc90a624b44854d202608518488370e6174919210c647c47ca328e0fc5746caa2214388c113515447cd32e4378951361e44794d0fe2747d)
(br 128
(k 5 28 0xf29694312225a9b95729616a9390711628ca890b2ba1a44e95528a454a68892424c48f8cb1523042a48d)
(k 8 27 0x4c4b18909161f4928888c60d22d54112228424e4d4472624ac459721510d9494b495727a554a59721352e422c8148414f444b92ea1e4508952aab087f15f5144d4c094b2ae5745349a96149c445310725553742c2d45c83aa6a9184092134c1572a2174b942c1c8d310a32ca68a10de28c9187f23412292949286504458a110a2545687f08b4dc4094511e23498a7e2861f4a895917224a5643e8751728593a1250ba1e49f8b52a25c8ad2a44445c9452b22a5071210cb96a1f48387707534cae93f29e49495a6a594468791968f84090b30447d2d0a88a886b444908b342c4e93f24626c3c92d14630454a1a095204891310484630a23a848a164c4508458d92041897232c2e4bc982182448b31611bc2e50d0811fc36545051ac22344ec1d44586b2569a8afa924c4909232e45846f1661fd1124a27515))))))))
(br 134
(br 128
(k 8 24 0x254948ab8eb1361148593f2dc4497118216e42c9325e2bc548759214742ac2544d9770a60ea5a8890652a41e45d28e114b70b71a4488af09b0d26088ea5e9988f83c96a4549094527252c5492f23a42c9f12904fd33554b715216ec29453125f4b2899ad6544a7857a364e48894a1d6ac85b85b92a2cc3f89990252cb289b2da4e49f896a222a4a28b55742747591b0552a496896a225945a9290ba30a348af5042fa3a88892a694a28452ca454428949122525785d1822a4ac8fa07d2e24a4a0822a4225c9d0ab1c43194b11f42c4cc4a9821568d8579121b426c8a87b28c2aca51412ccc9)
(br 133
(k 8 25 0x2aca29592762a41bc929651224742055d25ca88c10fe2dc9b9352d6126a78a50a90be26a274a0869aca4aca891d04f53cab16e2565ec6583b0c657c4d8fe16e2a4c10934ed331151410b74cc5c94529eab8a79215cc29e34c771fc2953720e458475211121fca895929e594850a592112134d3b07532cb50d315f0fe9995922616ea392526a53c9ba222264eca895336a694b196f24a51464a3e28e514090916ab9471fd4b2764dcb30a09663243583f0c08812ad1f0b35842ac8f8c214a3b85995247447c5f1820a64745997214a44a3608b2d4b085f1522824484f16f2e499)
(br 138
(k 7 23 0x4cc075244b08c15944488112e1a4585891334bd35049a524e83245589d4ccaf16a08134c9f05589511223d331162cc5a8af26c24c3789995e544488b51fc054a912912b23e5842a5352420ee358a7a66458b50b948ca384f8de09d4a565051544324712dc2e45ac2b8b50d227c998389225c535094972408948b93044a52f0ba2a4578fa2a216648853c9f20453cc928e62413e488893025c4a396a4bd590b8a421843e9810ba27c698a92a224525)
(br 143
(k 8 32 0x5b84c88b254438349212949789709727c4885b9822425491d09926a6480ea518af1920e64a9631a6968a88c25dc978790d2604428c11021b4488a89522828e894a7227c5291109592a5145788514a27c978a94841065791d25c484ba9392b23249489915e1544f8a926a252929721322048e8a513e32ceb24c1212dd4124a5a49194725e25c4f8cb312184488eb2364b4484c91412bc2665b8aa4e43895917226416e294228611723ad652423042aaa20821a65bcc3963485291524e89084e911102192578992b6a084e8d215e2d8204a3132358970992d4484a504cd514b42644acaf0caa095b10a25c4b47514a24488aca102264cb08114a1065a87926a264485511223049f0a09464a5390c14742644a91d24a2d4529523ac7f)
(br 84
(k 5 25 0xbca3a5a42b8cb272524288250d65141a87f5544a9250a54d42bc892ca5449684993254c5a91b)
(br 90
(k 3 3 0xa22bc144a5)
(k 8 44 0x4589989484798f0a09374cc95ade56cbdb2a4e4af96e4fcda9a530a5d4115450b204525a5b99225ac483e8451fc1294ccb484528a5baca5649d07f51c4a4970c112927422c591565189986592623c3f8c21561bc3088f25e25c4e8e22529284e8f226a0ee1144584e9d65b93209d0994a4a28550ca5b83ac992ba13c9f8592a622921182a884c9392423ac4d89725e318519511b42546089b2724d44c92527c1bc4c90a2ee4882dd331921fca5025452a52204ac8932dc6487b0ea18c8e85b9461c41a4528fe4d4295512b651c2dc7d0c21d64c89b25e25c4284c93e4491b1210224254b68d2694c493f0fe5ba4259424c611369495928a4944a5350f2214252a39321122e8648e230412a4488525e34d1d1210c2888499292944849f02755725e4e43f92a2951312914a1b469939182a891b2bc256998531332749a8af011e49a66698ee13aa895b0b751c838991d646c3689f2e45441169096e4d4b3)))))))
(br 128
(br 144
(k 8 35 0x1a495015444a3a0fe3a851065a3a47cb695d2042044534a6b45757727a5b89105b96114224c448452624dc9d93d2368e94d0bda9aca9512da38a49d8508f1021fc2d95113a47cad8af2a49194718520e47cab11b5dca50a39a12bd2f09d96e8584a8ab93f23e694c292722cc94cc2541148b3042ac4ccaf2141144aa8a1332dc6989704da66558a310a4fc978cb15e2a47d08111d2dd1505cc9b94925a574148570421144385d15645b2a514b50b727c574b3)
(k 8 37 0x9891b08b49d1d2725349695d16509f11e1523ad6b2ba23ea089726e28c6c84ea5a1528a84549396e4b49b94b12e63d1310a2842a4af2221b22bcab23645a7e2921564589b2b21443a84594a20494911254444969952fa6249497110a46c2c8a312e2224885b15e59c6584f9b20f228959129284978952161ec559410e21844495d2d46489f8a312e254c282f91611b3244dcab54c08b46d3f26c2dd1d13f5ac2ac32426d2750489ade23a0ee8993912a214438fe0aa578a494a2224a4b51291025249f06f0938a527e8d9162d48895f16e50c3f89f4f40a365ca397b2b65c4b393927aa08949372722747f48c4b4648b54bc2365aa2a1610ee5fcb589b28e4f46f42cb30b725a214d68af08a694be9952e25749c92929a0512543a9512c652c468d322a46d651823240954fc815147d11d0b4a3a504c594726e54c9188aa3e5b8a695e2823e81ca5a1bcae90714146c454c124e42c5aa6622247c93))
(br 131
(br 144
(k 8 23 0x7f25a17252c7510b144364a588e5144796a26c2b48107f30444463246115216998d913e1f40b256c1d47f4a4b50751c4204c11332e4b70a696a448aa89f27426c23c4fd291724f8c110a28443945174224488a11292bc4a8750ee0b45695526a12427e6c91e2049784a4939512862bcd921648c9791f4cc2d4858490a2284488310725449f87511e2249f047d3310e51c918712f22bcb7274a504e93311e528a125a454a904b8eb28a4bc4093f1729488f96a23e8a85aa222224f83e95e5c4ab0968de1f425a999564fc3086d16e2e4518a515e6491d)
(br 78
(k 4 10 0x27c9987d4a44c8a525a48c378c9)
(br 149
(k 6 20 0x4e4b52465ac13e759771a62349a8b715e49c858b92ca4b5111922245582dc8b16a3643589fa521845785b91213e3f827c55ad652c3d89520447d4525e3251509f2a41028a96117212e39845aa64b4948459a62ad1d)
(k 8 25 0x1023044d4559530ca23ca29491024a95d2a223e4450b2dc9e88a9b20fa648548eb2940d2448a115247ca48c922225c5c8ab2a24f4990568c12044a8a114a5441f52d1220f65c88f1561cc2e45588f1421ac399452d40ea45a9616a5184089108b3044a88aa9644816a5448b2f625d271725a49e91d11e2ac4887314652c9907f4e41ccaf1d624e0fe4b51f15a25c8a86c8af86b4548992d14252c4291616e4b48908a96e1fc530eb15a5284587f2bc2043a9820d90fe1951108223c214eb1424e49784794a22a9a945172244b50b9182604b893908b53c4a52d1154451d1569f83e88591f142244a89162645595d16a294a927c42c24e4548888f2dca28859322949191f0568ea5584a50b25aae97725e252a98d925533))))
(br 133
(br 144
(br 141
(k 6 17 0x28212a16a459562a4b39612621b49989b1665549285b5532ae59cc09771125849993b1362cca39555bca591d)
(k 8 29 0x1432664d4949672c2554c7857d972ce1ac8e9bd2825cd3d1432cc4d91629627c8895b13616c338fa296c392b55ccc95109e1bcb18574998a0a262d4cc845aa64ec1f86f31647d5709e4c57f28e4942d4999475bc9784f897a662262525046928a0c122c8108b1d44f51d060a82af8949133242d42a47d51c2d4a2a561162b46494a2be2044e9634cc3043b8b94bd5713314b51d2525c2dc27c4e88e95a3248b08b1823d8cb16f116599310811663252512926a514409251524b84e8b719c4c420d2527a584bc8b19525f4c58c92224a45691d2944ac989532be9989e85b89494a57ca392b24a444652d40ea9a92b28e514aa93d0ee1845493b10a2446c8a113a4c42e840a4a3249997212e2952f49c04f96a948ab0735744e8b9152204c28a0a8a8f96709f52c5143e8b716a938574a093d47c55a8e26a4a52f12b554204aaabe15a2d43a893156274a5095ac2998ae9354c427525157474d3))
(br 141
(k 4 9 0xdea793d2960fca382ad1f4d48a92f)
(br 149
(k 8 30 0xa282224f8568ea1a43b8c91422a48b09e2d45983f24a09f4445989b96e26e9285999624a6489b96a3f8c149c27c88893093222224a894727a4945a8fe16e658c110e698598c10b719c2d49f10e24827c8b27a494508871961ec6c8b31365cd530545372cc6493a14f266504a292516a0cc0986149c6489316634cb90b71a65585c8c116a4945489282b49f1668888e94a3252728e0b91821242a94512a51c3a8c949c52a6a2745592e136122558951cc5d49e93523a98861cc08cb0be2799f12e50453d774a44a45c82aeb593e1fd2707e27429e34c8896e9982d55713a0fc2793325c0b7554c79811225f4509110ce5449a8932be1f54f2ac266ab89f17c445471474942de4582848b4ccb993b325150990458ea4f8b5142574548d91123243f8a512a5144e8cb47c53d2f)
(k 8 29 0x24a3793b28e4c4948a916e222a7853ca89310be1bc2047f2765bc889165e4b489d96a34cb091328e0d31d43d86b0b62524a89b12e12e598949921162cc6494a0815d4ad0b32444a4b50a52a42ccd90b31123046486713654c489691a62a5511295144dc2b45b9114a4608cb2822a53113d1314a51509f0268408b64f83ea3e5043484c92e53c8b1a607e468770c222a548c9142364b949c255331574bc13d27ccf93349c3f8c29b25bc4d893252928998d30d62962849f26e44c8f9252ac2f2a59331435a4a89552224bca09312264dc8f9251cd350b08ab1725bc92a6a44caf93722255d71))))
(br 136
(br 108
(br 89
(k 6 27 0x294eb2c21d449c6f28e594328570671ec4195312a0ea4b94110e2b4388b912b2ac48c9104094a2d4389461563089292625249caf0b546c2a2958a32821eca993b2364dc1fcb70de2bc2b88718326c8b)
(br 144
(k 7 26 0x15a9a9565dc8e9250fe2941bcb90da5441069f85f1d61bc4789b0da1fcb711d16a6cca886d0e215c438472821f428228cb70b554cb910a16e4d4ad0b71fc294930711024b89a8c21264a8af93732c2dc9b22c11e5284792626c388b92bc2d47b24e12b0ee544a0aba116494ab9370ee5c96d23a454969350fe2564a85e4a54f4428ab03491f2d4ad13648c9f)
(k 8 28 0x11f15e0b926a7585c94129e9384daa622c4a89395a1965795b2c20f29894304fc51a3e56cc29670f61f4b924a48d151294b44b5370af1cc4793e1368d8378cb0b65cc4187b26e25c5a87344c54d3304b4a791f2bcb98b524a2449ba6a1042993d1722b415e999365445b9232ac49427e4fa4e3ac998ab22646c8118703895326a4a43a941254ab0559165dca096a1565b92303b8e24b88d8fa12a428910990c6568b791b2523ac4b94716c2dc4aa6e11a3ac7f0eb1ec28c4d89915e2dc5a9372944dd2708d15a214348310da0ac2287d0f217c488970f618cb907d07b2e48d9270fe40857d330f62944087d3324dca89290fe3ac93a9a0952525a8b92862345284916e1724088a8e624e5792d0811729b8ab27d2b09f04d5152e4af2fa1fc9486f11e44c17295a6e22ab192312b3ac93)))
(br 169
(k 1 0 0x0)
(br 73
(k 8 27 0x9585688f9a6504759470ea214c285594a2524a8ae92926eab87b23a909151151514acac94d0fe23cb09312c656c9489b28634cb39252ba51c9bad6264968579670959212c62b49547c4b8b905587114a324b08af4acb386f05f23e908cb11f2425c87922c2e4631571b42d25acafa3e59c770ab2421b4bb8b951c2045b8fe24a47895a5223a4f4a696d0da2dc96a6e9982ac5c97d2e658c2bc954543786d0fe4f4ae88aa524dc47a9e13e254758b948c4ec579412c24c4919671a351c9b92d1324ad1309ba5253cb3)
(k 8 32 0x26a9b80c61fc658832d22445193e24e5b8a112a1cc47855d1f2ac4ac8f9690e632c478951ac53c9393d0be4ecb312e459234544ac4f95e0ea698eb0ab0b353d1b12b27e9682dc2e453ca31d4204ab236285151f49089b8a6a4e53c0fe2b42e8512fa2bc968958f226c59a5228c508711221162e4658731a620cad87b16625c5187110e48c6b27a24e4784595651c2921b4318ea8f91b4543089492a2944c96a2462cc9ba4a08b3ac625275742dc568af1922054103885588f1365245196e0ea4689116a2845784897211e254c92522929191b4544c8a526e50533))))
(br 138
(k 6 15 0x4848b11e57c4a8909922428f8299522424092f12928a55caa9430f6484a384f96a48c97a4e1569f89f9215c457d1d)
(br 108
(k 8 26 0xa9048857a824c4a912b2dc4992f4944496111d4843d8928d213236826a0caa297d14a5b91d10a285212365844b90208f23a1168d95255d6b135131132549254b4242a28fa23a1325495a09331257c3e9270908ca1a44992b15e5b89d10a50d41141574b493915a594a89612625c82dc52a4294890890a525f4a086d0f65a89c86f3124bcbe97126265c96892a3a13a2a449a8224a4c4969355744d45b8af4a40ba4bd1d12b2046103b95250c4086514a4a45b8eb2ac1264595d0d25689494158414a9496a59826aa09472f29092b0a3204a186324e1fc3d86d0f22144b8931121024e89107f2525ac978910ee4c4a50b72643e8ea2520a95044c8712868e91a24e4ac3789314a57ca18911661c49f845a425e44087d12924e2344ca822a495)
(k 8 27 0x22c810e62dc65a824ec7591b15e2e4558205572f25bc9d8af12a49a424c4484a52ca2348e84f88912610212a5b8cba822ac204b30653045789a9721442e88f82dd2714a2ac49896ada4e935135584691574741a45785d1423043e91224e6484a9271d40eaa0aa232aa1a42948759213365346589728e48c3e84f92a106648af30e2e4484ab14a9f80578a30f644916908b313e9496a1125345285d25a694bb91d2ea254b288d16a5488e9272a228249c8d8b52ba5453f2642bc93951122634b49612e64eca294b1d646cad97130a5ecb394726257cab8a913ab582423b8c29922e428d651320ee3f84fa3a4a51f25e4d45a8b34942245bc97aa23ad2b)))))))))
(br 129
(br 143
(br 101
(br 140
(k 8 23 0x3553306b2d4408db0ea0fe4c4608752f41fcc90813640c25791514a2d4408488ea5886c98614122c6d8590be19ca88d511a2043c85a9863ac609231924394f09089d2bc6185f06d2d4528399b620412e6097a2a23045795214a2644dcbd15e414408c113a324309164485a8d50aa2144086911607322cbd18617a6090522a22a3a8c911a3645ac549620612d49103c95e22c5a84b1024e84e89f12e5284c87914a438e20f617a4489110e2641125a96245434d4510d27c514791024142d4469b26042d4a98d32942bc9d03797a21c4f8a9897204a39230970f2869373022444e98213a54c4388928a2f4588752462049b9920735643048130ca7)
(br 68
(k 7 28 0x31e36c54a424d46189513a304c284e95e4ac514c927e5ac2046187365c2f53929e1d44c88d2b22c4b2891a2a22a6a82649d1921829b94514a26e5e8b11aa8285484b8c31b63995913f5145157f30213e4e8a50bd4844d44d52d2821cc61ab61522c4811651e40734d5530992759714519b4b4c388315325c909c150c4d4a68d30e661c4b92d0d21844689d4e425cd522a48d01)
(br 158
(k 7 25 0x2746c962929711021b2a683f88321c3c88506d2d430d350c325c30c6c8a722c22cdb11a0ca1b43995e24a9c82749a94a908c114f4c414e304572d618c186508e613a588418ca2625284e9b60f240a0a2d24151509a9050aa5088714a1ac8587510220a3acb11866a8354b524e5f4b487529e514ac8909164b45892311a4c45289f137414bd)
(k 8 28 0x34c4b9212023548a858ad207c2590511a13a13a4f8570b151c2a47f04736c8a93520a57858a660b134c750972543782b87f20a234b291513a458a994112a4548288d13a6c8828419626085147f04c9a620a2e96b13127c9a86991a4cc34c6104e8fe27ca994536c32a3f8651523795e09d2bca507322c2c49506f61c0e2589151aa2a4859350ea2be9383f9b25a8699821522d45b246a780c65a83294a4146ab0a0d425861246544468a11d6304870630a62d4378af29c1bc116508454329532bc6f066a78a52160ca4049891525a41430941142589230ea1ac4a88712e204539920b512e494434a912a2843547f614308b107f162a293114e24a409052425e85882543e85f2642d8b11fc2bc7b14a2042741f4b127c918c1216182274d910e26a3246c92e25a414a10970472bc829aa13e2d2588ea1522c4bd4ac1328094d22a494908a51aa1d4a88b10d6234408589822de5089f14e61937))))
(br 97
(br 108
(k 8 24 0x7309f1ac2052b0b521c988bd1624644847714215c4f490895ab24e4989472e453d250a354c5145185724a4c4908829721724087f11a4644644f8b90ba204bd27e2321942550120a529160a5464a088ca8a14a8292b2624945347710e284608608a8a824aca293126e51cb91592de4149b96214a2e52142c538cd83292125c539191163d84d443a0a24a54c9730e4e49891929a29c25c6f2021fd6b0959391829a8650fa2245389516a174379472e21fc8c96b1472c51515b216514204609391329a8b5a4a2d458858a322325e83b90b29424ec39461422f44a9451722c4b593516a2944c88905612c318771461ec45aa6242a38ab92b27e34c9894f0fe2d451a2a4051b)
(br 105
(k 7 30 0x10d2320bc2f89510a1f4144ad26215ca08811321dc3086d24a0fe4b8b113530480856a2a0e6508528b146c4343687907920446895132214508ad11b4e446d1529c4aca0856a6a968295351822b4c09710f24340ea48a9a9082649593e1fc5291b1625a84d47507d29c3c88114a4e45a83ea425c8a38a991b56c7b)
(br 96
(k 7 21 0x564c596f2822169092d2a60e25045892154451d6d2be11616a858b14643248d07919451c58b2e2a646cac90245446d350a393525612ec594946c4097313e57d6b08922a9f88a8952325444f88294e2a29a84f91613542cb54341dc29c989590e24349085b16b42c9b8974d4b9)
(br 81
(k 8 39 0x1215140a516a3f89502a0dcab83f0962b57309e56c3305117c5087715f08c1c89f864a1a2c47101706c22d6f14e2be0583a876102514588d621a2c42d47f11c1fc7b0b123428e3c88d2d6244ac96d26a042992af8a114a2045508aabe4948c9211429698b07612c8093f3541014d4a0839262484828792fa29c22d1911c58b0e12b3547309aabea98af8a708e5c89a9511952424048291912251c890892c4468a712128e244ad07f4fc9ea6e1731150631d55b2422d45ac6b4d44687915b09e1ac2f8c211a5889988b4641e47b16c2e42395f25a1cc3f8811191aa4d44096f242958a726e54d270bb95f4ac9889116a294588a111a49c388770f64041e53707f06ca98b914e4b82ae16c2f96f68d832d62563d8a2ab62b6b68c3a0a28ee188b15b2aec58464970ee17cb694f14ed788c82324e4fc9e89a95a9b81dd871621d84483b8fe2c48294a54d1b)
(k 7 20 0x1414d48692e1bc890971fc6549393e242a98449212543548717112e1d49e89f264264ad0752e425ca10529161fc1949709706142c890f646c4d44590e1124c8448652550112713714f2e50b4942b4508951728a84389527e5882542f0891fc5c89a8a112e16c6a90e2fa3584b8a11d40b64b8be1422f46f07f29547)))))
(br 100
(br 87
(k 8 26 0x23418c9287720c428a32020b120d4112166c9983e8a50ee404509160fe4c8ad10d15a4951508b05708b1fcad9471061dc168660663d93313244811946cb58450f249483124a70568660f63b97203da3611a6dae615c9992527422c5383e037232a393f26662cb5b0e08d116c391b11c36c9310d4ac0bd11a2648b4345c8428b918c528a290d08e51882896172568a10b911a4ac808318ee4542b8913543040f96254c1948912b2744183b8f6af83f84694e51cad93514a2b4318831c32a63283d84887670c3288b14a1e4958774341e45291224e282a79475ac24c21ad69b6168488a71424144907f14549c3c93324a0fe499c3232256b584694a1649d1210932b44887114a1dc36c3693a126ac83da56236419aa37814e3da3657c62d2b0a72c44484e47b27413a3d8ee236b59252662ee1eca99012321bc4490d22c97)
(k 8 36 0x1820828da1022ba9b94d3044150d4645cd3529c3885392a0bc959071aa12a328608ee10628c29cb11261ec9c95d2a21b46a92e232a2849845aa25c8388951e42e648ca709616c9582391614e4983c92a07e19c3d927162af943216a78b2a820b12448aa4a119216828870f61241c93512e298154a30da1828a88b12a4943c8970ee3545c91a15328229c44946604a6a420da414498772824947f11910d5acbd0b924a22ca991b2022245894311a42c29829a6e1fc5e94209321a829352ca1dc3287111a22c4a8de13128a8a8518934844b94325a2426a8458a61aa5144386911a1d49694329a6b4b59852ca2549f9315043795a26a14e8c8fa08d28c24cb920242c2986f0fa2f48516520a2c4be8a10be2543b82a95a0ee9289ba1614c2348b0c121c1844689524c3e88a8de216a184183925c2c44695f1fc5bcb90f24e84e88b2944d499))
(br 96
(br 94
(k 7 24 0x1630e605d14e2347d2de1062b83e8de1a454caf1194156b24636c25c7b07d1634342823ea362a44d05492e1d4349022322344b9271e42bc1cc4686f1022c465c7b0f24148092e2a8538cb8be49822d6d06b1bc9589312329c9f1412725a4a89232369f8968a9202485311650a7414918b52665349a9412da36cada6e2d63644a8b114e6b49f95b0d65ec6d88125624d59)
(br 88
(k 7 21 0x51899a1a21c9e95d0aa1b440891a2a2546990512e2ea454204a3a0a5c4b28a929c1523e9271a64153f0a190212a1991907d1dc438af152a088287514e4544903a8da5a85948c88129e51875266244569431525444a9b616a4348c88122a41429cd30a748c5493e1b64dc93)
(br 90
(k 4 10 0x5643489127c9087d14e4dc5c915)
(br 172
(k 6 21 0x5187122c5c8d30ba544858971521028a90126e274348af142134c094d09307527c4489515e216c08530de27a2e4a6915284a882554126a4c4a796b54c604b5a321024e83909f34c36c871374fd05)
(br 153
(k 5 16 0x468869355349188514e046ad6869211b229c3a92d2624dcc093f5042bc538de1268a953)
(br 62
(k 6 19 0x10e2bcc095d0d6274404694858690da29c2a95d25a48d0d26e4544e9260932549aa9a282268498f21029f885)
(k 8 27 0x2d285898a3282842d0510e6547591b09a902214b28950af0934d45c8952355d22c46428c13e4094e25c858465572de67c5095125a49cb1aa69a89d0db172828459392a6524ad947352604bb95d2464ac96a1a04991a4595e1468dad62624b4414a72be4342b99309648c2d91b02f2e4548469421b63b8670a721c36c9a8f621a2e55110d1812e45392609d2a64f90523612c5c8950988b927c3489522c338770a721c4157709a93e3d8920f62341bc932bc4349a8c212657c6d86128e48ca353c28c22c2a8d312e2bc36c4941413e2ae49a0a5c9391054c44348290e1a6538d91051d411a49851a0a2bc5388713e3651925a4845d4224db2924d44b8a90aa2de498a9a624dc8691b0bbaea9089092a40a820291356bc5692d0ba49c3b89a90611a36c8712a28436ca908293e9b9162bc4b8d328e48d3f)))))))
(br 94
(br 87
(k 8 32 0x14521a2349986d24c2a9733562943493133640421aa286607f1322543687911a08e3894d57c2b987262404db0499012d6af83312c1fc8318756c4489aa361b68288daa630e07f5e55f2e6a388d8908af88e49905262958194449161168693e2365ac9287d11a54c8683f8a9a36418d68ae1266a8988f228a5ad5b11b4041f4499211122b4db1bc24c3f82a92124e37837a8a4c4ac8892a64145c837a363983f88310a1b40594132e16a198990e615c4985524a1f45c86311a3d8be947095504a799b2e6594ac90526a5ac2e4a98418e64149aaf2242434a51475345cd012c6538318b51261ec5348320a58845857d4107b54c4d51b0729084b1434042424990128e0193f0a756c1794d04594eb58a9a6629a9585396a1164ac891792c497)
(br 108
(k 8 27 0x5c8544510e2204b5882ae24592b1194c405d2fac58472621fc4a91629ca68c5b5a5445146f0ca15225813e45b1629c3f94a908a9839972ad8ad87651c6b424aad9972e47b09f12125c4087f2b612e5283fa4a172418418760fe3284b2d6bd84d4a297125c54d4108b2e446531097264a784ba4a106b7a16081282574ac9050e24c4928b922ca893f05251cada6e07942c65d352b212c3d85cad62d64093f25651c5709b8a713e9a9ad2ba4fcb5a0234a4849294126e34ad696b20a4051b)
(k 8 28 0x391122148313e2362181fc971b6236418fa2b24c89088922c2a88588591b25a80937246124ac9251b60e64596b07615ca10731c41424046325422458a8a09f5ac2e88b12a5c43e8b59422a64dd25089236429210f60c61cc8591b24a2142490112d43491b5a116a294e13e56c5092328e5146d880a364ad3f06513e514249191421c4a508093e28a13e3545a912404b693110aa08318ce0d64c84f8de092224ac86d06e2b8225974cc3894f08314122c27c9916a0e69994f1023f846c832c42241bc4592e184930610e65141d09321623440861112568a08459265c88d94f15a2828c8b110256c85931172102a28a2a425389087d13e2e4a116b35a6d81bca72461ac1ac830a525c409211429295216a29429e5493d0a95c42d54d25a494b589514a5389092e204495310b51845f47512509f5345092612e54cd509894f11a4e4b4898aae5c49287f1122945c87d16a548715944f492a4641479)))
(br 92
(br 130
(k 6 18 0x970c2234214a736456869a2a12427c5392222a498929530d949ca30b128a3888a88b11a1846a8a716236c4994214229c3648b126a08a285892257849ca3264282698a31b26648a9250699324893a08b51531)
(br 134
(k 7 23 0xa527469851d51071162a08919a6a782354f27c46c3b9521a69a8b505188b53d1505493e858a092e1d628c6b0570f654c3493f266504409150e212e468b51322bc1acb108b34c4850b346cb8a09450aa4e451453d154d45a8469524841745aa1612653c579a69584e9650912341c49a93211a5884e8ea4841d5150932a45aa0e0e21229a8a926e5cc5a8b12166a8a7)
(br 138
(k 6 20 0x1260aa2a45785194e11a698490da1a424c610931d45752116b4cccb93f4d4354519620711f49d24a08a654c497d0aa19c428a30f225c6991b0c24cc3e947364354b5)
(k 8 41 0x2b46c96d20e1dc988610da204af87122c2a8ea2447591b0ce54451a425ac9f83ac750753652528a9a8850a2a6a54853aca4e40db4d4eb2344e8d313525c2a429c494d907b0ce4ac3b86b3224e4568a922ca886c9d634cb28909461b29893311a1c43ea6a1464e94a0eb2745389f35a51c30875122664368812ba4d49905385a8d918c4d440a161c442d4f0ce14a42c9d05aa16698364a52a5251314e4b9907256ac85e54126a20caf0a301d455152a09312c6515350751744f8312ba53cb59650811a625c528a94942a48d1632bc15440a46282428cb92526426492ab214514a9290b242574508612742bc908751512343d88589a2ba4f89290a514c092228226252a720a2a829096b29ea389c8f24984ac569372b24f448830a6a53c3c92311a42c930ea1454944288714a1ac450af2649986d13e24a5a9aa1234945186124e1d4d699929220453825d252a66c86ca1621654c911aa51cb1))))
(br 74
(k 4 8 0x14111222d0125a454868a7)
(br 86
(k 4 10 0xa14848a8439226a89909f1a413e18cd52bc5388b)
(br 68
(k 6 22 0x1b45388712226a4b94d04e2840c26aa2a1bc3d81e51936c454a90a20a09466aa5a1b6264690b6959464a08711225a49a9011d428c8094a0ea2c43f83aa461ec09c870de294b489694d64c6da1a2bc9088b)
(br 69
(k 3 5 0x3a8a51421942949d)
(br 83
(k 5 16 0x20cb10d64b4919350d250446d730fa4645749f2b62a44289d)
(br 53
(k 6 17 0x9d27d191b624415f27c8311936ca09352364ac3d8fe13e9384e90e2e24f4a0a1636432a4b89113a21c6d8d207f27c7592b14646ca38872161740e84924e36c9f96212d354a9)
(k 8 33 0x1ccd928e5348a82b6278990c248ca391b20c2a9621625181f4db24646c2a90b28e2845193a1462f80551f49d2bc4c8851bc1272d242d5d26e5249593924616c3c8591ec9e87533e51c8d8d914615480863132153216ae92320251c4043f236154519065283a8b110648c4c9220f60f607d27a5ac9f574cf85507613e3187507b2942e92328e0a120c9f89d10a18ca335408328c3995d10a1a4d50f62c81a8a194736cb48a31c44649926e14285850a561aa8d8fe13a13e0f62c49d3540ae6aa46106348510ba1bc2f86a8ea42c428a11323684f87304e1743782e8c61c48703eaf62da8d90b24a20e5081d07b52418c3106907b20c4f07d28c46c8591523217c32a7a22a958eb25c0aa6a83d8990d527c6d8518fa1c4368fe1d46ca6a0ae27c3787d2324ac8081d09f284a9)))))))))))))
(br 159
(br 128
(br 138
(k 6 16 0x2fe162565332f204b4ec46aba25c1f4a315953c5148693e065a4652c46ada0fe9a95f2a26a8354752cc354610d522c4085189d9824ccc90d926620511)
(br 141
(k 6 20 0x1b62544889d1462c4528d516a26c2b6ae95551c918b6a7a264a283e9922aa5ac988c914a63c60859a8a4f5270b6969504989792d65c451949166514a90d944428ea097126e4c4aa8692461d44b88111a444d3)
(k 8 37 0x10d1272665a4369ad0ea2544295d2a26249e9712ca534888a12f44e89a82543e89f37a5049a82c2a997f4d4b4ada5e8a110e26422c91111132286939a6968a1a7a26a9c88893b29e9989d05e936839710cb594b51461270a2889070bd2646984452d27c4e8938d25784c858ada598838a096aac8a090224e6082f5072342bcdb0af18249ca68812b2544c91114dc2f412d2c5612d4a88570f21cc4a8851662fe32d0d10d30428e3e91a18423c5986727a1e4399510fa4c85a9421621965a88512a54450911166488d905896a4e85e9b616a43826d0d10d32cd30d920449ca30c13243053748c2465bcbd12e28c5789d266234588cb2940c932c21a4ca6a524a1a5a4f49b8db2e2564a688114aa2827a91891aaa6d4ae9692a6514b793310e5a9432a22bcad93721a25c15c8b35436531)))
(br 108
(br 131
(k 5 17 0x49ca79851422a4568b506d23c5c9512ca25699949182274a2939)
(br 136
(k 8 27 0x4942cc928c332ca389b1252a630c8109ba4e4d49f0ae13730cd312b28c1a695827a9aa6e9296a07d04c98652a4a1fca08570d21dc4888d092abe588a328e5844a95923c4dc598b550c1f4928b511a15c51a4616a30c9d9374cc23d150939864d4b995b24620c9d89b2568d8564b313b2c450c8113d46c9a853d3512e4ec419592465dcaf94324e52822d3727cbd059a6e46cac89f162186699274c42f4ad053d255444193506d2bead8959233ac494470c34ec4d51b22a2a211558d354f430c2d53515412e9aa6211653c56cb350c25c458b534cb9)
(k 7 25 0x9c923282204b79432be54c3524f51b29e9a9792ba2d4a68658810cb12e28c4788105e4eca99521964d8572de17a9384d98618632cd32861d658d3514956c54415157c9c93b2a66194a284919411020d29a89397211ea485e936274a184889196269a0a1a6545314942828da8e2a29995908d0fe26c0692e5351026193b2924ac52d1b0a134ca28a915a262588ae8c31f430c95a8e32c2365896a29e9193316f49515)))
(br 138
(br 88
(k 7 28 0x4b45656d061ab24e4b796d614c397f2e25ccb385d1b6204a296117728a58d4929e2fa1494ed652e68d86aa7a292928bea620b532c69869a9e27ca88869822e459a4613b46caf87310625c388d529e2e49189d2da2bcc912329228e96a661465446183f87d34c5a92d444256619310c334d050d328a2d543)
(k 8 33 0x1942449996329e9a95f2b24344787108f284bb85d10d1a46d8cb0ada7a52410e9a8a12d46492b0e26a8262524c930c4192b2041225a93e16a2349994912a27c9881d551262514ad4ec1aab0a8616a888324d521a46ca28b50c94449d95e26a2d44086910e36c4f98722220c8d8971963588889a91b2d45794534c32c2b49f0e234cc89712a22346491148c244389512622044f9431a64e86193d2be48cc395d2560b6698810b09866a94313a8282d4285233541fcc91860ea9d851a0a444358812cc16a91a4a13516a51c568519864cc28d5f13a3a9430a22223484fa0a2046a89711a2bc699721020cfa0e619650d258cab93b11a4c41d4612866c45795d16a13e6da6a4e427c9d1924b49184e8c346c2250d1591f430d3330413e5a87d24a544359311822e4a9))
(br 154
(k 1 0 0x0)
(br 152
(k 2 2 0x46c4dd11)
(br 68
(k 6 18 0xaf9052a254c4694313749ca0907102354a28c127220a8d9622a41745e82f5474b49b88114a46c8294d0a348c25a5a9aa22cb48a8a72444294d30b13250d)
(br 131
(k 5 18 0x282534545452864cc9e9390ad96d51c51945186584a78afa562846993d13e50d2d24e58953)
(br 161
(k 4 7 0x915451126626e9688892d16a3f945)
(br 182
(k 5 15 0x5242bc51499891a8214548d512ba2829693913956c9b8488a52b25ccc30b79392b2a895b53cb14349e88b)
(k 8 34 0x4b4929712b24346485ca822a45055109ba222f45c8a318646c5d4d313724a5247596915d2445194d19230d2d125514a78a48fa1a6a089d13d13d27461a0a1c4444494b54cc4948d057d2520a9e97729a564a094f1869c85753305dd611d64ad5f28a564bf9894b4b9899a9a72cd897d2c626691822b4a5249c93724a53c8da1a0731362566186191a1362bcd30fe48941024a518b9444914cc15e92996092a224894d2824149f1b607f34d230c92cc50432c51a4663c2a8972c254cb593328e46c6d8159666644355d2724dc9e865ae21146a891992534be8ad24e1928293a2f5511472ee58ca792323634c8292713e4f4c112b14712548cab9810aa4dca493b1d628c599531b6294a684554424a54ca693b544d529e2d4434a4a662a28d9690953044953910d34c938a29592d24e4a68b329e4dcb08d324e3052d2a4b1))))))))))
(br 167
(br 55
(br 108
(k 8 24 0x8b0919192cca98a726a404c11a62025a850a4a13247832cb5294132659522a64686095a46c6c42025a82b9528d88c95a134b58a508b1e41993708f060a569b93e15a46c8d0850f223c4cc7329c0e2a88b30b3264528950661244688b13e3d89b83fa8a15c5386087622c599261520d24784d1941e426c7f1165644685528a1f4504a91824148111b1251256642b4c12ea4daa65e865a2a095a366095924a4d43487511b254839312324048a91109524e4544d9192d446c46ca126a1fd6b0a12040fe5b4a888d46c255372be4644f9072f41a6b58ca2b21f4698552621a48288111a2443381c94e4783e8b52e25249893512a4544890130aa283c8ae8fe4cc46c5a93634c1e5450451024055f04090b46d49069a324944d88d2224784d91b0ac46507294c3)
(br 128
(k 8 34 0x29c46c5784f1321f43c8632764d83192a14e9b96a236529511022344cc6a9920f63249d91511b354918710c656c852d621c46c3c91e1422d84392205a95e5e88d1024c49d88522a136648579121dc4558311e1d4489162366d84b5232866584d89d86a8da5ac3885912a2944f94d2bc9d10d22a3549301f51b21a969572725a4998770cb2342fa8da4e5348394513a2048a9523ac2d48d9a611b2d46589f2224c469a161152361cc219372222f69388892a57c1d47f0f22224388d94a11610ccc86110e18c5089542c6996a234a885a90722a4f93114e6182d45ea462fa8d8939922744354d0c34cc46d3913323659c2488b12230ca98c915e275310c91e44d55915341c2744cd3545446c9a96b42cc1)
(br 133
(k 8 30 0x8d829c9884f96f49c8d96b4144ad4112b454998a0a1a02b29c87119234c10fe294414204915143d88c93128656c469492824548687b13a4acc924a0d22448f119186614a196f0f61f43b8650fe254a288f256494cb0ae94a30c8d9152d43244089d13e57c959270e616c458ad06e554479250fe1d4468a526c5049392b266294479251022743f94208622c4a91516a182539352d619c4e95506e494a287f14a5988a8a52a42d499095931414aa9352661dc46860a2a2843289914a23ca29251524986651512521a605691964146651930e2d23a95d0ce1364e8612ea24c648812c2544d507921a2245391b22a23d11)
(k 8 38 0x574465472bd651352b4509712b2204a493114a535330af46c51d4326e0ae958a3a4e2324ed0508c95111621c3a92d30499a7a0304a8a8e57a1a46c8291a0f6275230a2a8e18c1b92311616d4111e3ac08d35a8c83308a4ac91927236624a097a294a90a51262a49190d116324b30c917a3048299615e24ca88a120a6243a8b32365052509d26e4f821a6093623c9293d2822cc2949f1b64d44588709e8e636ccb1325a82d5332364d45490d2a22f4828cb3542329988d93649cc305a8529252326194e264968a915e24c868cb34c18213a64a328385a44f8a99651224d464a5a49cb688d286544a71023ac6188b4444348d83b9451ad12b2324d547434508a295a1cc8291b15730cc909d1d429c8104e9824f89aa46182ac8988c134c478cb0c32d44646589f23658423648c7f11e1b44589f2d449865aa22568288c986204d50871261824695244515))))
(br 39
(br 105
(k 8 27 0x3047510a194388890b61ec3f9250fa264514858c120a54c6587f096123102538c613418c6512313686848c4d274b110d16a455550ee09f3044c95a26a2d4659162a61625a95e0409822d49f15e3c821cb50fe2549a93110229c828af29426c538a509b3054704d46c42c4f8a515a41c8d90d10a1e48a95126218434905102478458b122a274b90b91324685a8ac8872c429ca50f215a195470b114e808589022161365a4829622d4c10a71351b42587b15a2d42d92b0ee2644597228a262529530a546c2c48128e22a808b9364c3)
(br 145
(k 8 29 0xfa0370348fa464630ee134939621e4aa8ad20a6089f26a14c5989914a10c3f92507f4cc1fc56cd923619c0bcc10674eca58db07f06c219332f451c9393308619c3c9150c21d4a58969462b44e91b1b6234a891e1624542cc478816fc5e85aa665444f8eb135304cb04b4a324a3093520214c5e8cb1321f4c90c68a309b49c26cd92ae21c5849f26a4dc21c3b304155144c12b43c8850fe26413e6097a13b324b311b5145284d96a11946d4b11e07d4dc5a88c91e6586482049b3049d05e96a6d88d0733aca7)
(br 155
(k 8 37 0xbd0958a522c464a72da4c493895292264d911914a2a885ab21192f4858ce116a896316f2b4504545114f45f49889531e2b42cd1146c46d3909f2243d8db1461462d4b111b2164e85ca8e1125852d09d3541728596311a2248d92d17d2f50d10b1b22c45ca6624a4446c8939621668287f11a4b48c8a524429c518b11222748692d236808eb0be97a302588488f228c46c9e858a324085991a54428d4711920a6d93509f554c1060846962274c594b2b6254aa93324e5389924a1f4298929661c43d88b20228a9a822d8142c4047f0a71e4528853244647583ca164c440853a664e4a884c9b236c6481ec910f25285e90a0bd24e5a8d51925444c8b322c3648592a16a2cc9d111414464448d9162608478c127ccb)
(br 165
(k 7 22 0x2725c5191b22768089da4a4b48a8a883722a29447ada2361195dca72e21c5051195641ed7b0c0a823f8cb1194ac50543053a3223c3f029da7182324599432562b8c328241c80a6a0b111e8289a87f2561e447a3211e8690120e4f88dab62762aa9a90d2b21fc3889aa564043d85b236c789a88111a122528a29324f4494a1a6225486901112172589610d92742d5190c3354538c918224a4ec53a364cd0b)
(br 185
(k 7 23 0x5c89d09d1b293885a0228c838889012e28d842d4156c4b50d05c97b50d1514530c42c5149b11e50c598eb1b6a382f449cd9464b29bf1864b449d3d292404bb893a8e1968a8c5a722a68d88d94719332d3116f22a5188d9b623275885a1a28e49d0715156c33)
(k 8 29 0x1624ac234364c32e43e89aa720fa5186ca4e22a9688587b0fa52449c22d192162b8db46c3645889d4941b68d89d4041228896a2162d45e8c32c640442c28d512922cc9a955202454ab97b4ec9285e88746c3ca1a0a322a404c30fa32c9288b1dc46c304459432a2bb8539722042e5151771d430c53ade0a74644d95128649c9a9532166c84304da1a1d48a943172a385896a1724540da18c2321a2e41d4690f61f44594330426c5b0d913422c85922214324790b92644ac588861122c4b521c404d508736c3648089d8d521a54c4d8732c49288b1b63b80c951c45a1a318772c25bc939431121cc95953172578588302a19b22c43197b0b329cb920243429c9b0b51941e55b25a36c51858a563545793e2381785a89b42c8086ca360c327d5b20e36ca50578b143436cb911642c16cb50c92742bd530af3545e8cb0b50c92bca707e9984ec9f17232c8f))))))
(br 87
(br 105
(k 6 21 0x12a244ac94d1524c4a88a2996588ac8a528e1149d0d22ba5c4928b94145bd2b105234ad83189f2362e44688f45449d3508d8fe49c338770e623c9894d0d24d44f88d4041ed071154342c493)
(br 165
(k 7 19 0x24a574aa95f28a14a4e53d2620b5455350c119680892a5a17a3247597b29223296864a6a11a8083ac534c45184e9152cc4d5254ec46c5e8a51624149aa1a2765bd071d332e4d4bba561625dd8315156c2ba6a84ed5d33e8a89aa4a4c533)
(br 185
(k 5 15 0x143139054a8e938eb1164d432cb7a2a07b5bd1b1152e449c8da622a2ad98308b22a5389695b43433)
(br 141
(k 1 0 0x0)
(br 147
(k 5 14 0x58851d5f2a68c93317219636ca8891256888891332321987b1165bc53907)
(k 8 30 0x5390510a494a885452b304325150732e44cc8b10d264598b50b12f42f5010b11050e46d9aa0ee4f89a8a8a4a5ec888db25a464399011554cc9306a94507145488a66162368a109254c488868472a6514bd13e19c3b8888b123c4545144ad1515a54d330ce1dcb902c49a9724988d1365e4968d52321363094d28c0c951ca68a91222845688b2b610a88a6641451d152863f824d1520a51c969191425343ba7a09b4cc325150c250c4793d2743d84e87f28e50cb300d518c9b1f43f9451d64f4a186a9b6588b326a22c3d8b913a5a8868b109984d53325a5a4be95b51cac94d0b128c930951dca094307c5698913e2d49e9530f6414c10b12664444799622a1114cd0d2ce67ca187b1968083f88d11936c829351164045982c5432b64ecbd19660c330471262d44599f15a4148a93d31654c4787b28608ea289d19644abe2764cd07))))))
(br 79
(br 133
(br 105
(k 7 23 0x1222b44ea3226e6086d16256caf9490b51195a48aa561dc4548d0812a42749916f41430d27137186515311410b52c461a0216a4f45689a9822343ba960f611e29846a1a0ba588a90b12963983d98b49c23c8cb4616a958650ee9289b8aea4a2849a88f14e65893)
(br 108
(k 8 27 0xc12de514a988d26216640811c294928690ae244408a114c3e92b0e209c8b0162cc2a47703aade3d97208e93813507cb92c24dc6055b52c2e45e8c162c5448ca561164695315b44414d2709508c3b82187e26c7309b83e49c8f05483c9632f41e88d1cc568890e20ac60809c3995311a9b9161262389389a953256458f62cc4d8a58ee3162cc3b84770c4dc60ae61b84988f17311e4589b0ee49ca593b57c2e45a93a17a2225a8fe0a630c5887732c30c342c08490ae23ca284797a928ad0a12d44149d29a04e9729296226c4c5730bd09323d190ada4aa485a98240426a5bc928772e4399451364ac3f9190b930d1513732c5b)
(k 7 26 0x5eb1234261a4a584589011022b4b98b4b0e2963689290a55cae90516344428a389752222c440a3217a9883f85e8ea2b4828891622cc2d4b949c4342e49315aa88619452e6204829192ba404498892622c4a898724426a1fc869451625aa2a2742e48289d08e57ca690d14b24ca98bd26e1668c96916922455d411693025452716224e26a35e8289b1264589522a5389b90d2d44d50130410c9287b14e0f23f89d10e444cb)))
(br 108
(k 8 34 0x544bd0b90714d44c89514a2b45a941286116234ba94116c598390bd972264568a70913ac470fe4f44da222c42e47593b16a2184d8a932c444086205114ac9393d11a26ca493b30ca28a8a720b9286c39250fe28c3d89b0e62b4598b115f1e4a28cb45426a8a9812d623c528b316a2c43c8bd152544a0937276a589ba0226e1525c9432a298811a9a8a715a5c9820b549d7313a13a22a9d9a6182204588b30b1494294b511e1f4618a58a591e5e81f4bd14a34c2a4cb13a23c498b2a964ec604c106908e1e43e87f29d374644f48ca0e1a610c518932762d45c8494b916208a6592716c1fca71271ec29cc117a1824d8518a73ad23)
(k 8 31 0x4953d0575192724b44e8492ae4d4c12a223c3f945166494a72b61194f44593b24a75875a561825487d21a28c03f2c51914e232608a126a2b4ae96a1312f4434c124c1d69e8b515222c9590d2e42d4ad95326a4345ca0e14e3ad1118626a2a426a6a88b2d44486a93a41453845845a965ccaf8b5246274589821824d84e8fe162698ae9960a1354b30919aa9285a8ab8b51465cc4ad4b14e0ea2da6a32cc30b50fe24c589231965444da2230e83a2a04b486a465a9a6544a98771465a493813047a46304bd11617a6193928a1868388d2ba1868a8a51230b5454d5091a5a2f4cb06aa2aa18810bd4c40f65a8850bd22ca188126232ca891544501)))
(br 63
(br 100
(k 5 12 0x16248cb98564a8a465142851b08b5cd1508d94e2c53714a0d54cc850868b14b48aa020ce1e49d)
(br 94
(k 8 21 0x132202508a511b29c34865125202548538c20caa885a8e62022a48501fa4614d2d5611161523287308e4d8a690214e5449290b51424a444b52723c88d96623242c9320a1261545692723230c4689b94a2a44ac990a5126a88234c314a8d8730c329c11c929361862d89288d9625149a9652824dc32a46246839b215207525a4943496a4e4a893622c8d83329624a6187912a2b4599051266a829c1988b2d44b56914a4dca288524a4ac4948c94522285899a72544498b30f22350d)
(br 73
(k 1 0 0x0)
(br 109
(k 4 8 0x10d23229c8d96a4448088f)
(br 136
(k 6 27 0x364319275d422d010da2142c8b32a223423ca72da9b89b9226195d0474b4af84b45289530a57492b126f4b784720e2ccb105b14a57ca190226e42d0d0b548c508ad0cb4542cceb)
(k 8 29 0x1511252a49c92b0eb4b4494b30929629886aa021234951509b2844dca70911ec6999622c5193514a21c2741254dcac91e5889687b1230ba51c4d86d13a5f48f1321a43a885937404d5058a4a1d4590554d412c3a91616252846ca321c14a4d91b34c27421ccb29c08e6a8a30d311e58a1a1964a83a8308a514e364968511ec488872825996a11e274529012364349a8a31aa22c8d0599152c43187910a5649a85d116244528a341419c6c8d321a404959150f246c998a314a2744589920422a18c5394d0c25a95a2820752d50b27211a23c3b84792a34c4d96215a2687904591b2d4a510b2141a422ca50a52c44687715a488b3058a1a23c659731665384294d2b24082e823d0b2365c48c94a1b4494ac90224e4a852a6a2b2265310b12d4a38aca02454d9099a2a24e808770a346c59895354c3))))))
(br 97
(k 7 18 0x9b96a16a588ada2a146a583306716a4484544342c22a5a95d162b781d51526c14680a4e1722c45a81f0aa10246ca315d0da2988584b52c19c8b0f62b64d810ca500e1b43f3642e61794b0ee14c3d85c8ad2148d0938aa28c1990b11a53823685a6e2e45bc712a2234c78c7a4e2b45388890a19c4dca30670cc69c8b1cc22c21846ca70c622c364750ec3d9472722d44a81a50b28442c8da021025688da5a0ee4d88d93b454d3)
(br 81
(k 5 13 0x184711aa2823a8d913a49c0ec758db2c424696831a2a1c4809350b63645391b2225a88d)
(k 8 31 0x10b2d4a72949c87910a4b48a90107b2741f8eb0ce1dc2d84b2661cc3648a91124c29ca909315c1413649387b22c5945b07b24c52d330851a429c939112ba514989252a21a46c84320a858a593730e3997a03d86e538d932e04ca394913a41cad9870a510c29c992de4cc0f87354c266494a290d1b24148896b2f61368c83eaa242cc59372962642ea138e641cbd1265880bcd30ce2e48a8b157c20e698910da0cc33937132438528bd23446c759b613348cd50610fa4d45288c91520254c8586e354b4858902264132588e61b42a4249251234042a51527254c1cc9d2d44541cca929c2f4790b514e1525290a0b621c408a513229c9388aa32404349532a21e43389d2164882c430a3219c98879202454d920a16a2f4808938c62d23650b13616aaf89ba461368a88d0ce5451105396a49c549311023548289d22a4589388111a2a498896a6e494eb039a164041f94b2724b48a95f2466985892336ccb))))))))
(br 131
(br 87
(k 8 29 0xa49330b29621ecc795917128a5a8c1145504b19431334f44cd6f1475345f47f46451d5310d2744ed3511922c4cd5b1894ac325510b116a888369a6135434b904b86f13a498a50933249595131e51cb194513e2d5210b5064a76555332424f4ac9392562e42e6a3a862a4a8830a6a26a458a38fe192888890b11353249095916a608589a68a88c88b27623299899a429385e84547f05aa824ed273543989f141274b2864ab2276498892721925894d25a1626985ea2230501)
(br 100
(k 3 5 0x28d15266202378b1)
(br 79
(k 7 19 0x364454b9115136909391321169a92d21a356444968972b64550123252c4e856d0132e454c192b142544498a51726a84d4b92a416a454d52c409e5a91121a4b4448932029184348c95d4eccf94325a48493880aa648c4e846a821726c98222a4049a8fe1622b2459190479166c8c10f2434bd)
(br 71
(k 8 34 0x2a61554d4a293d29a4ed8f37e21c6b10115c2187f0758b51aa5ac9d85725a20c8885a86659c21a4e65c5745aa321866988089710634c758db2855f2ca24ea885e95a0eb1524446c9972a29396f106588a30d92e43549d21a56c2d4588834544982e47b3461724644e83696a28c5486b0bd4d4970ad8c325c9b0b51fcd784d86f10657d6f119264a08618975ac13a96ab222a6d93b51c25c1063d98b0d51acb533615cc38432e616c2f4c78a12b22342d8a956c1a44090d10e234548a534c26c93ade03e5188b13a24c31ead9352e59f0b517a918484404bd2b256c8693522a5bc9da8e2765c98711648d4b049c8b2b68097b2b24b48890d2322b430d1514624eb594713a24c5c8b11d652d33)
(k 8 27 0x15212e30ca52ca4d4498912722d45c4ac9412022d430d6f10e24c3f8ca1cc2f426d270ce16a5296306f224c785f2962a48c93b2a26a89995a0c3404d30af97a9188098228a9582f4934b45fc1ecdb10e34c22ca5126264ac8a911a4e8939722de86812e5c8c30fe6c92d20288809b1d4d50e64cc808a12d46c9110ce24c6992b0c65444389d2c40f26a8a91164acac8931022e42b51104f52c9c83556f1262e446a661869d8b14541863645f2a62a44388d1822048093316213ca3)))))
(br 147
(br 87
(br 128
(k 6 23 0x1954711a1672fe8d8c94ec3988f13e58c588a50cb92125cb393b354a19330b0a362949894344427c88b0e236b589883f88914e4c44fa429a88d9a626a51d730971164cca38a3ae6264b59412ceaf8a08a0a8ea2959)
(k 8 27 0x1f97305985e8f636c971411528d8d51121723b8a351c51d6f0a766c1ec51cbd11a27a5288b04e224d39060bd484958c91aa54ca499b1125658313e02f51b11a9e89d192538de04e91b4f57315c5348d92b0b9883275471fc192a08a52d64eca98d7a8e4c4aca663125542de5fcb4aaa2e446a6656450d5d20ac38908c9132234a99492669a8485471728888894d1924d4a289d4b44f48d853972324c395313e15c324d549441428e36cd511e5e499a4254c465411724b55f02d49094d4645ca7a6982669294d28a2d4be8a68d551c4ec2b15f58c51496a7a17d5144689724a4e8a99221412d4d346425ca3931286544488d34444a8be8d513a4c42287f14e46ca517223249505082a4a03a2ba36a321648894928264846465304b1))
(br 79
(br 133
(k 8 24 0x534a48a085ca6a4ec62d452a634c5fc9596a2a23c86c902928beae624a242cba6228a34d3d2c22de3644acd34dc1a416a6996d162494a89734dc488a896625c2f5531961413646652b2e426a5c9534841ac568b312e57c58951196a486648f574565310792051104dcd9564484b52822549888115a5849d0a294136434d2b27a4c44589e8b92750509e8b1a6a8289d17a2c4a689e90229aae89aade54c5a96b2625245498217530c5e8a528a4c4b084315236410c61aa232c444b11661814dcc10a92044c4790a527501)
(br 128
(k 7 21 0x1169d9532b25a8b7aa22ba698cb07948c5989b89aaa6574c10fe2044e8b109196a574d509aa4630ca18b117a1aaaea7a1352a65a8b32d6274ac8c11624dd830b11b21acc18970fe28c9e8b32722a44e888aa2a089b888ac24e454d432a24c4a4888a821fc9e89d4b435545)
(br 68
(k 5 14 0xf24786598625c698ad09ba7a60882a5650c20a364a72042f48b0ca3544149d)
(br 108
(k 8 22 0x2563593d20a26c1ac4789b1026194107b2d63f8b513d32c4dca18ae1521fc92abe27a4ac4d96b60ccf8d30b53042d49d0444bd544a993b1522b45995f13a204534a899634c4f4c1054aa2c689bb3e2d44454146461c5456b16a918274b11572a60b41599f0925e8b918633e2b8bf86594e698a9b0658c1f4618992fe4d492abe2866094904cb562325381d05e2b4a49834dd791110eb0c31061ec56a7626cb58c38ba3c8b12820e66985899611134d5906b58c544a50c3204494829722b210634d192742b45c8bd1525145aa6a0811a45c8913056f)
(k 7 19 0xd51964945c88c813265a32a8875a222466988c8eb1a621841982588359254c42829289696a22c98b3e09d1192d4459694f42f26a24a34c5a8b926ac186aa4216a1d64c4928a313a589352223f85a8c11d61f4a19611522b4514bd262564244698a911e494528588a532c304bd46429553054d594652d090a6a564b9222538504aea7a4942e4a341434cc3)))))
(br 71
(br 191
(k 8 29 0xa3a365a99b2ce62c9995f2d622c9d8a91d60a7464349060b527a4644c93110a5e99b30617a999251b22bea88790b146c4596f15a274349360a95ccaf89d06685813b16d472e657c859362b8c487716a5345490134e15c4d9a617a3ac6991a1472665488c9b24049086ca161e4428971a622c584202909aa4dca28992b22c4535111474b43265899b1163651909b524b509d234cb07917246482946216274888811b21ec7585e8eb25c828830d22346f09b9874046c888ae627627ab79a65849883b97220a5685a962396b587306f5ec57ccb0b526e4b84ed37464415450d321625ca711926e5189e9014b426c26c6f46cc3)
(br 152
(k 4 8 0x8c84b8c342ca692327a51c51501)
(br 183
(k 7 23 0x12142ca925a1eccb1420a91544c8888a94b48d96a17a4287306122c2a46c87314222c910b53ac2c49d05e96a4046f04597a1fc548730a6538199372e417a6a84e08b2d4a68a39524144688134c1ec9507b16a5685c9462162d403ccb0160ec9691b086102298730811bc07c9b15a24419c39ace65c1ac9284da022b4d392d2d657c5293d282564a694520a698808d92542b48b0458734dcaf94651cc3)
(br 175
(k 8 21 0x246c593d02c58b12542cb525c20c430ce0d5b1642cbd2926c8368951aa19c9d05309b2f5af0b52b44f48b1753324b4b09862c2202589731854942d54715a30da30b53ac14a65890986698618d5132624ac93527622c484b52223ac365050ea2749197228e2e63f9464cc34c2f4d91614045c880a221463b86c95a0d54849d15113a588ac8d517a2a4b98a31362b4a69122029c8ba84d98622d190b548c1b46c92316282ace20a1968893d26a4b49c8a910b494445212461862c5190ad2e63d8a32763ad37)
(k 8 26 0x1b92e0bcd793b33648cbd90113a14cb5b2e59c5188c83d96a2c43783d90614ca708c9326986c8d32b414e9297228e36434ca714661858c6b14ed18698a91463647596b2ce22caa88c93a46c889355cc3649e85315a3545c8d318628c1d89509616c28d670f614e808539163ac8da6e153159494618d605e8d6c5a025cca68eb2f611120acba8e68c1ed6706b4dd8306d0928da4dcb51722b42e45ea7a2c406503c971a62e4448a71862b44d93227ab9801e4c9b24f5051251964f45c8a72aa4ec8309aa025854742c1b29b92d16256485911019a8e8c9a318b40465451d192c262c85af60da928bca4616ca688d9065ac7f)))))
(br 133
(k 8 39 0x125045a22112b494d26e05a4c8ad142618d90c3574a9861a8a0fe4a84d8e60fc15497073504b50f612e4084daa21164e83548b06f0d5294308a110a2444b88926c3d9532c21164e9112822052111a4c48288298226a648254b52c42f8649061363541fc971021cc26cad1825e84b8ae837aea61cb50792042d4851734449896107f1324f49888328a25d1b1012742be13a378370ae2e6279aa4d4c388312e204b08bd2225049da420ca4888d192202608608be5982e89915a4f4b90c312e254278672a21dc4084c96104e5ccc385705e5fc278c326e2d4b311a3245e81b96254c6099614a354a493711a0ce6589d1622cc5c8c12a42944189734c4dca7)
(br 145
(k 6 20 0xa31922f46087d136364218d31962c42d4404bd1012a44048915a0a52d4809311022a44c8b127426cd90bd20c9b96b17929c2d4b30b3324468fe1aac3941)
(br 108
(k 7 24 0xfe2c2af89910a4cc928a92041fc4da364e425d372f41eca509b1825144b96a182a9846cbd23454425d3730e1424dca290258c204c1015c3fafe3793746c46c4d95d266484a292b16a304af84333661d3b0a754cc3054c46c1084d1862d4a71bc4685b2d6b78b10bd0fc2f8e613b2a659ca295f18250c1f99707f5fc408790be25cbd11a0c6589061371fc8d88128c4e85bcc334c30c444b1166294a9996312234b9)
(k 8 30 0x304808c929c528991a614aaf9592661366a88ca9a2342fa80a36182404a288b11a464af8909923545c8cb1a6a085e9374e44052d26227a9286489e853992404b59252625644c864a3234c6f0a7294468a917224223246c9d9511022346f17229cb32743248086b0f60de8c85717234c6587e192354a305041e53b4056f0d64e4998972d64ac9892525a464c30b7869a362046f1d628c648b91962cd111620eb54457c6aa8e20c5984d99622c26879075996908589511162b4928c317a9985e94e4c4312b99974042d651c408db5048c9973021e49689d1222951b08d9550f25acaf92529ab78b312e28c75a222022c4c91472a229c8d9371162cc99901137444908eb0534be92528628d21116624b98ad0de5ac808991024dc969511525648d9aa2345893a162404c95fc2d4a29372924ac988a915a15a6492d24a2f48da6a3f813a6095526e63c1f9312224944b8a31724e4a72be2c505)))))))
(br 155
(br 79
(br 108
(k 8 31 0x4d4af8a1494274cb1724ec494d311a9e9a330e5748596913d514415572960b91454945655112a6ad0b1612ae88977296958929514e45048894b2720a6bcae603e34c8f11122458cad111082988c11234041169a8d31821f4a08b318611e2a44087930252cafac21a94d456d112822cc61961554658ad94b1a644465953246604d2977262b9869a5626a57ca089aafea28348b514a2148089d1725153d09e8a22e43e8712862a49897727692a4203890a5844847d20a2d41a95308b1bc95898a225e92326a1d42a48d08628c2f4a506d2b4ba85682ba2269881122544544b108f0ae658529661964e8a18a716a342c093130519)
(k 8 27 0x11903a9822e4508db222ac87f1124e46a92b0a228a26a5a8ad1422045989d196304468b927a414119294c310530440895132274304b3142584548b9564204658b49a627450854aa216a5c96111a2b26094927a2ba82a5617a30c60a6208caea5aa2216a244609432aab6a1609e96a9288d2ae58cb69432be25654895aa22246090515a5849c931222ad88c8574b490d6049a8858c6554c12b6494699450fe2cc3e91124c3052d06308696a2b29284495216a8889ea5a698928d62b49888f10236c49897049aa25e8a89aa2cc604c1172414b10c117a26a24cd34840b12d45c8bd2da2349a95124224c67d791825053d0fa2a52313529a48c9d8968d328ab089da7a12d2d5112b2504988db2168089a95f11a464498ad1662a4484c113a2e4a3))
(br 71
(br 199
(k 8 25 0x3648591b21a48c889051022744688706a96a46c8290d2464944e8870a92948c8659620c64687f5d412e5e8b90bd4644e84e96a4ec991452c24e4a39532b64b49a9050ce2e4889212a20aeada459453649193b57c2c4db1d6222494ac88921a4b48c94d10e2ea264b534c4ecaca0211925a484858b129c2a52524c1fc9a9461a61012253b2b24343f9252362348c8b50d096a8589e90551434c6650b57c42cba96206128a3385327a67cc186d2a651c2248dade61c3f9731751752ba9095319661cad9735b4ac9b22163648c8ac96a22c5187925c3648c8ad4c4c3)
(br 191
(k 8 21 0xa98538c61c4bd22c6d95f1d628c2d4549621d66a85c93a26a8083547596a2746c8ca23628c7f0bd16a858888b534c22cb787f37628c8290d26266c9d87b25a31685858c8b15152c51d3b1714d4989610d94cc5696f28a2be968d51114046b13d0961ec45a361164b88593128a414869632de25c3d92d16228d7330c1a65c8890a31a65691924c34c6c90b0b10b12f46a8a913251485854aa20cc4589d0a95f4698eb464515310d930c82858cbd484cb)
(k 8 37 0x7d14a9a86528e20434891272254a0abe90861a2236c758a92e61865243c96132c868758c31b2584b111a4c40766ca3648c57cb099f296434c392d2365186590512e6a814a16a588a957c2b99652c398d50f6196a38989321b46d91b27616a758619468c84b86c8fe29828a4c96a294d307f1621bca888d0612a46d9012741869e8811b63545e89912e4148d9510e64e4468b121a1c4549312465c85c8d92b42be8882d4d89622b4c599b29630d190d94848084095114a2b45c9d64c5330b511916d2d4c312a2da4b8ba9621964e8b91520b54655926285842cb924c05d4b4448952ca4cd1124a234658b12322d454875ca89476cc3d8732665149697a146828a888ca8e869210d30663f82d4bd1bca7)))
(br 63
(k 8 28 0xf2354484a525a14a4e8811225985995224a5885991a264889330bd1122646c88b066234568b112221c4e94e3ac2c4d30a528c364ae885aee166a894728a256868ad0572c434d0112b4cc4d52d13528c27a6c90d2e658499ada15a26a52a42618294b324c1050ae6188912a6c899142444908ad13912a224568a11962c4bd25a4049193321a3543d83c9631121a49989914a342618cb1a11868596d1625a8484b310b6542c90512a2045488d1624e88692112d2c4d308b1524981425896a518eb57c5945bc958b14cc8099212a27a232458812942d48910128c42c5a9621a31461cc86933166494c32341b26192d16a1cc990a89864649714216a5685aa8620248c589aa24c2b43c90d2426481e45993d3544993a06515a3591b09616c398570f62844e94312e24cd308597a548998434a71165a95d0b1364364c308121a699963ad7f)
(k 8 34 0xd30859115949ca56166919610d34342cd2125a15d24c4ea321423e8891214041ecb508121634c22d0125a1b28c8ad30ca382e4389262943d95311a5188c8ac90d4ac2994328a48c809114cc2e4609d636c30409659a321165a8d30d94445192d10b1724949ca6613a8684ad4122254ca38c3484485011b61727592e0c113d11a594a394929a204d930c8892125a2368094515a50c8c85090135442cc91010d92ccbd0404b52cc4494a36c42c7b2662322d46d94e26a23242c888732426c92616a1c46093a1827583995216a3644650b20a20a958b698244451d2d0a73accb022d0b0858ae32cd90c127422c7b11a598659524cc0b542c42ca51aa4587521a40422d2d15a6182954515214a6c8bd1262b26085991a1e48092e196354eb57c30c20a619b236c2246197a4b4648c1276404758c6378b1))))
(br 146
(k 1 0 0x0)
(br 179
(br 183
(k 7 32 0x2f6998c320a5345249094d28ab688c8be9825a4a6915172324ac94512135458965186524ad9011452f65649e98b186999050835753b09d94b20cc48c4af25346191b1c42929991a65c1192aad7a662763052142ca88514b6a324148096350470c52b3628ab982ae3552115e4199732a16ceb94b2c65348290b50c2d4859152322a4a190515721650d5d26606f6bca1a8252d2b04e8c12a650ca89412aa3794521624c478b12025348691534669987)
(br 163
(br 145
(k 5 22 0x6d354be96a5e498961132478c917a2e449879236304b195110e2cca08a7)
(k 8 33 0x179106272368bcada56452d3b12629caa9a306d10642d0d1b6264119274a89412c2ac94513928a1aa8a8cb0c128c355cf1155d4515514cca484552b4f4808aca2210125d210bea56698959d64ed5f0972aa5442bea293b4646090529a4f4699212863acbb9595fc5fc5e88c986264a0a620afaa2245452e2584a993111e2a4b48d316a58ca189ca9a2cc609112925542e228a5a8a7464ad95529258c9891145415d4645aa664c82c4b54f428a275331522cc9e94312a524aa9635044ac4544e84e4a2a326492b4cc4cd112c68689d92b22a125050514bd4cd7913113257c5a9411a65cd010a09330fa404d51a63044345a8bba664ac989452f42aa21a31a66404c9484152464a8853901624575154849593163c4e4122a58710832c51911a25c4655d31244429d212aa52429ca913d404bd9510c7a724844c9a62964f52b46caf))
(k 1 0 0x0)))
(br 163
(br 87
(br 141
(k 7 24 0x28a1fc909394045a9191820d23049691120a15c6d86f132234bc8909512f6648a095235eb794e09b11e2353b29256c4b8cba722845bcc91522fea887707b0a720c7d0b50cc4c89c94b504b105e8a12fa5445fd3b28a53a6a28220cbf8c92d65e46d8a322a4485ad774ac2568c8a91365b4464b32742c44d45b5491b6538a916a5c84e8c789504f18c5489d2c4d3)
(br 149
(k 6 22 0x5c8aca1a5149a93109329a8c8b5057c632c4a30589923b8af8b10c665803ea5a663f8afa0a0feb988c8f609b2c49714b34c598bba4229a444908de2429e83d87d11a1332e4931922a459a2a0c632a1d88a93a4858f)
(k 8 27 0x9b20229650c699352aa1fc2f47d0b53541aa9d93a069354538c117224c69a7a27637a421872d4a58cb2aa224869610914f42885d2e25649ca2a2764b45e93927ab29530648d5296544a18d328a9d9622ba4685885391ab58a196b136988a893214e8288a89e9aa1aa9c9212a64c44f5451662720f65389327a2cc9d0d55cc4ecd319730467c2f95932caea321d64d4969612da56480905262355410bd2ee2e44696528254cbd8b1262454758cb4445b45fd2d09d1b6564b79611772c4a8865a8a28c4989a9361593553b16530426cbd46458496a0226a54549153554a685fd3b0bdafe4da4216146488a622425149d8de15f20c4989b50c5b4b095328a594a68b92aa1264d4a09752ca534dd9452aa2a296a1a56498820d3b4541d8a152d33)))
(br 71
(br 183
(k 6 12 0x11530c17a379360a72d46d87b20c858b910d133464889512924849e99626a1068d9a6242b985ed7f56448563)
(k 8 27 0xbd58d3d0930ae995152859454d4cf89d29a5444850163c42d8116d2fa9c84ea6626a57d2d12d282aa83f807ca5b2e514bd91b2d45194117234d2310b0970fe4e45c8c32428691b68c30c34c8313227a918db12357c30ca715f5e4b594156c12d4f4a093957c99ab22464b4a0a924ec1869d821890a665f44353b13a68d5f1a61a6a489197254c58d1b2e612e20c29b5ec384f4ae9a32724b49d9752d4a891b13230a404d32b22161b5191b628c4f06c986988988852b24ec9198724214e548bd0bd25c4850107b4b42e4889221526a8538b92642a4618a72c425a999232024848a87912225c9e95d1866584853115d23630a4d4c3464a495922a1865c93d3642e42e4990be95228c4b91b2764f4b12742329688ca1a25a6191b11929c6988cb0242c4b55914526c568ac92d4f446d490699862a5151750aca329692e23621a1fca69814b51106ab1261d212d57f))
(br 141
(k 6 22 0x26a10d2321aab2a5a204a490511a2946d85e88c82330cae95b4d434c4d4b526430d811193247f1af2ca524829692d69d8444b548d7f1554ac5b4c08873065aca998d2c2554909a361ca0963)
(br 63
(k 8 27 0x99ada0d548c9090b26c759451215bc498bcab605749e9352aa4b499a4220cacabe6a9513864154314321c15f4854326a1aa8084f59548c50d6b20a2de8687711a24c589661662f5110b328c5cca709693d0b21dc378b32724d4b590b1524ccba9aa544408931b28a85a9a62de56c888d32a24b46c8a330c9886a90d26a5bcae82f51916a5d4c094d1262c29190122a44448d2110d524aa93107920475a6616a1025ea7a12d3548ca8634c32c8a96b23234c3b90d20a204468932622a45893a0ac92d11550cd52d4a893118659afe14b4cc4b4868bda2a4845987b2b2bf8db3245ac3c9af302274469491465742d55f2ee16a698c90810b14346c98130c565331d64c52b)
(br 39
(k 5 15 0x6a89090d26aa28751065a8c114e2764b57f2da16a9994313516a5e8eb)
(br 199
(k 6 17 0x1aa2d93620c6f1260de758c300e2565197f095b2a2041f9353022e4908991d6514b192e0d928c2d82f30e2382d90e1a6a98a7)
(br 215
(k 7 33 0x1571264cc2990b0f62cd3b32620c198db19660ccf94504ac9b09b16a9d8831525acd185b49b10621ccb5bc6f19f1dca994b02765183eab90d0a636c3d90b1962cd970cb0b31bceb0030b6a3220cd196114226c1f29a4448597d3265249e92105f3ac9592e27624cd30958be9186184e90d4ed8706b2a66acb589b1d65381d89709707c3f12b26a444509392324b4918752fe5e4539875cc48ca2ab65dcb1931)
(k 8 26 0x2324549e92d0c14ac9993b2be1ec41ade10b075182868861328084c902598930b31924e9530a916a5384c89d3643544ad0b2924f46c9012224d44352d2424b8909d61966985a8bfabe0870b626cb593925ab997f12e598a71262f45fd3b192a28969871d630eb694556c56ca29211865bca99bb21a4642b2408648c1274c3a5624275869afecf84da464c401f493186364a30ee1bc8083e1261b85310636c8594319620a45408107cc146432cd5202202968a6a8a16a889212c64b87b0d51b232ceb0469462b89590b18610cb3061b3e1d86c8eb086b7abe29c5f))))))))
(br 79
(br 145
(k 6 17 0x6081e5151725246c96a274534b11614c44ec991315445ad4508c9012d4ad98f4e44ecb5b860af8d68a86f262584a49a13a624c4555b2a29588c8a733e276808995e465d41)
(k 8 32 0x4f44652122a56c5c9612aa0b48d9204c109b2f42d51107356c484b914b16a5a43f97b2b64451516616c08b58c4d8912e262ca295916646460a6a5844987f2a226a53941132858db09a982658b191928a24c699512724c4528caa18989620c317a9091528a808b592111930cbc95b142264548b517a13d42cb90b928a329652a21b2989052722c48095509892130e30c3e972404aa8b12328aa7627211a608b120a4045c9152744ec4e8932aa1fca08b1132414d50d52a6444a08770f24f4d78b12a25bc61d315240c12aa9d96b2b626ab69111665650b1732e44c94913a4e43045ea0232c58a1a1315ac304c316a2944e8bd242242a68544459728888a9622224c84c8b54341952d54524209e534d91452e434c5c9554ec13a534a4ab2af85eaa228a548c116561d0b0d299f262458459465349098f0b92746a8ae9a652c588b324d2b))
(br 175
(k 8 32 0x6b2de614568b5454b489d2f2584a28a8a7a9d9331322945e86a8712fa5743b8cb1063244e89348450d411155644354d30654c504a99450d92f45050d1aa2944ca161b22b44aca3414182498b31b22745283049d32c24cc911530c5658313b2824cd0b4644cc45499a6a3050110d2422d4659612a6514419012865049a9a62662cd2310b06aa32ac96527221ab69351b2216a286ca0a2669186190b282808585354542c299aa219630cd30b5286505631fc14a6c8eb27648c599191124544aca32a6404588408b92de404a88b124654cbd1b626c64a2226a4cca69411333549c89d86b18619250d3326a24cb59734644f56118b276534a090b0f2585012aa5244d5052222fe1928a9af3461fca48cb2e625d0d0cb1aa3245e8d91d61263ac8d12130d2b17307f2cd2317360c6f)
(k 8 21 0xb59654f4be8b6aa62768c8d513b2745484ecc3196698be96121aac8ada9a524584c898b21a4544e95b3864ad33069a7a414868d52a670c9a9012c2524d1a825544cceb1210d5464829552a6505450ac9514ac9e96d5cc42c6a94111a4ccb295320a2b48c92b12b5cd430d3242514bb94922a364b58a31435044cd4d20a26a5f46c94548c9c899a620de464079211a69591115113a5145985dc888991629996a4ac648d328258c9ca1a16244482959192354a69412da43817a9a96a29c4e8a910e2c4648d30295355b4c30f2604bc96b2ee4aca093146c7f))))))))))))
(br 108
(br 94
(br 128
(br 141
(k 8 21 0x5585b5411329f98f26e116858a88de08126cb3055a1623c4d8c154c22c22cab59c4447d1372a642c9c9a54cc2cca0a4e0fe53cc313d12a5a82044fc7f26c598ab18659c8588b29429ea485293122c3e8af0732645ec6528e5842a6baa825445a9392fa548a08c796554c88a5a23a554939050834f423454aa21163f82949c92d2c62ac409472a6a49365b4dd84c966224a713d28e1ec9c91f0b8ada979a126e6949d94b0a948c13699a3a2da2d4be9372624e47117d254c488ea164b521)
(br 85
(k 7 21 0x4b44e44d496ade2144ba3e22639823caf4bc51c6f0a94744b54b08b1129089093630c5393d24611f08b4fd1d1852a6af84aa5a14a9796108b484a392314f4dc4b4a792310a4dd3d13f23e564a39372c2484970af07564c139230761dca395126d3320a0b526a2941c89b12625c9895d12a9988511a44d111372424bd0b)
(br 155
(k 5 12 0x5852727a44d4b049a96458b5a6653c4cd5b1330c127c4988b1668589988911e53cad8974fc30d3b)
(br 69
(k 6 21 0x27e2a62fe4795d08f53c54d0711a444a4852a3e102a094310742d3322608f4742b89515e48473047a66a88abafa040a0e90890aaea58aaa6222653c3f90731629c4f86f2965aca195709747c49a5a0ae41d39)
(k 8 34 0x13b16e1d49b28e2643781b3066acbf9073160ecbd87314e59c3d81bd1d2421ecb395127220d5b0fe0534848887358c29e524af2b61cc37ad627651c9f96b44c49c9d9862c625c998d617b49d0b11d242a589f05b08f25e0ac2b86509e5f4b49730c250cab95d26c3f86b2d64ec9c95929e5044d52d12d1868984bd3527a4b4ac89f2ce55c7308391e3d9050528b318227d210fe8594915912f27e9094127626a8889d86f316204671212963982956342c4fc90aa20fe52c8290b27e14e5487d16a544551114b41cc23c9715e4849fa263052712748d6123e0a88e611e5a9592fa41c9b0c352c8281d53f2a25289393e13f23c831210ec1ad130730aa13c21907226888b7ad647c20c2649f42c2d48f9652ea5fcad96329e5b8b309b12f20e4448e84711a47c9692e12e4094f1ec2224f91f0de1ac47d6b25a13c9c91314a2cc9faae4ed53)))))
(br 130
(br 141
(k 8 23 0x1491250d6a8939151594858378e647c5c85994e0765241c5511411869a8c1b0215e95852a7e15e588952ca2928582d85391659b361122944c84ca962344a88f1512ca4582d86f1cc294c317226a55c9394e14a0e257a3ec2851caf127296a8919112234ad88b0af23c5acc32c621454c8894a4dc8f90b1022e416222841112538fa2ac2164092313f54488838a72136c3842d495042bd1f25646447d270a715e56cb393b1169a8ce14929c8894716b4d45c8b114a1ac4189a8939325444d48b2cc22c4acb346422c1991e0b21a44a88d13518420c811624943891d2ac156a08a514f2650b07f1352ac538b30821352ac71046a6a8592b095304504b130d6f)
(k 8 22 0xa0a563988f16218429647a0e2329b8ab172524928929410fe3049a97d26e9f9612a228e54c4a8a526e2ba4793525e16e30852a3a26a544288de28217258a4a899230710f22045296324a2344c832a6e1364784094e1065b89f93e28a1431ec6090226e618408fa2f65393911e2244f92e0d62f62390b2e423c1ac9ea7e26c9587913b3044f84b94e086204378b642895852a7e2c24d8aa12e0fe528a70b615c4f95324615925cb30f659cc593b54410b61c7b0794ac41853982216b19510a712e9b89596e1869f89a91e11e4d8ce12e13226c3898f2c6234528ca09e2648f0992cc5eca72bc27c27d410a21c412cb12222d6a889b94e16e1825390214e2545512f58c1c43e97213627c850b91e40de9789f23e1ac9b8a5aa2296b584fa1630ea792b09593e5eca88a72d6b7aa61624d4ac9412c24448f1cd27))
(br 131
(br 92
(k 5 17 0x548c327e9094115a2c42949f1212dc2a4c496d11e4fc9395e1d430d6b0a544491845a9e24699965)
(br 71
(k 7 24 0x4748c837aa61eca382d458a329c95b0a523aa589303795f12e4fd530e2458ae8fe2a6a48b193342c5748ea5e23249d130ae91d1f4ac87528a5244aa5a0ad15e459830ea2149794528e62c4b8579cd26c2d8950af1ec4cd2712f42c4984cc9b12642c6713f15e2a55b11d0692bc7f14b27c29642c2dd3d2ba4595b1360f44fc7f0af49c4287509b1ec4a85487d25e4b86f127216618935bd21)
(k 8 28 0x25cc34845889f90b18652c9396b0ce4ec2042d45783f9365552112130cb49490b54fd7d11f4cc2954d0c159496959040a825ac61a3a26630d8112726459ca796b25644ca192323e42c1d8992764cd71085831a72329332824fcb592d2b24588e92d15e58a8a014aae92e9087f24626481182184579392ca4b4ac941162b0854c3c94a1fd1105147f26c2048b15c0a55145795529a9091d246524b593313253c4d92d22215c9309993f22c484b196f2ca2045a9230f25ac3794f2720af22c9f94a42c2bd3315aa289909b49c46899a225b89f)))
(br 133
(br 149
(k 6 22 0x1271669b9210aa10c27cb92a64c41e51d09f5ec17d4711d47c4dc8112712e2d4c115626eba88e91623e49cb48c111661c3f93526e2645456b0694ccb2aae0ce544ab8b926e3044997515622d4f034a668c92f)
(br 141
(k 7 28 0x8c83691e1fc309272b64dd351322324dd2511f25e485311272cca7852c559652c64cc9a9474941a96b0a789b494ad96b3161fc9896368452d2709b65ca296d2c220c569732ae4dc97a920fe53c97aaa11922c5a8c35c428aa793724e29e558b32ee1369aa3a2621fc4649b166214a7a22125262558b326a0ee8f94b28e55d53)
(k 8 28 0xae9490c30672ac9d8ae9490f22544786716d4f08f12a1f893040b364d88314f57c5745f242999ab1822a6c389f05145f2a627c5153522d570ae94930e4853358c2ad2f0fe51c8f89084cd211214941e549132978b193e2864585aa3e0b94bcab91f504c084f92f514464b112f304654308fe24a8984791f44428a9988caae2f28f892a2223ea994957c4cd3112113e514b494b2d62648c8792624944794947459d3725c1cc4794f12118f1cca79355441fc810970e6204568991e444c5518717d4946726e11e2429295d29e26424261a925a49b8b16644851d07d0c20e65a9373045256107d1511721894f0c22d44284b8f212e408928b61362a84d8ce4cc9d8a9a6e8883c81c8ce58419d3717228acd8998aa24aa88c14c527)))
(br 164
(k 1 0 0x0)
(br 136
(br 147
(k 8 31 0x20418caf28e4c442827c988850aa0dc998a70aea98b70be2ccaf86f08613c408d60e69089bb160d62584da7e16c4944fc9b1fc204204a3af63d83d9250850974942b8550de13cc59610e64d88312144c4fcb59412622d93723c27c29c9715e2b4b909b1723381fc4f8af5bc2186b16f2dc2bd3314a15e1f4528852e4af85ca3e4fca389f9020fe598409369580f629c8f2bca89232da2b4449732c25549593728647c4fa76256504a38b323e29c8c88fa6e25a3c8851354fc989231354751b)
(br 141
(k 7 16 0x2cc8512b19c9f8428a20ce8e9b126210a6046114f26e4c41c48d5b412839a321f453c4da5a4d41fc55d3512b51c4fd1307f4dc1f4b50459563985452b26ea789a89b92b5451f1352828c89f94723e11abb8ab838a9e56c8f8de29eb9823b1e58cc3aa62c626a9083795e23ca787f29d6f)
(br 145
(k 1 0 0x0)
(br 63
(k 4 11 0x56d3f2ae11a55d2b28647ca798b08f2043d89b)
(br 153
(k 8 24 0xe22f825d3f2324088f34a26aa395d16f1754fd910811611854f04f12e9284097f24a53cbdb4e1623684590a1165c8a09592b64ec3b92b0c61c4c99a52c64643695109757d1f047956c584588c8ba9b84b84b91930c5896a1561568f88c8a391e4dcad89b9564acac92e26e4a88f8ab16a2b8559590fc53cb7262a9822c810ab224339611722ea9b89a8ba1165a83891e3784b8a194e2044dcb72b64ac2b45b15f2e4338931e45bcb08928b526cc584b84f1622d4379632ac4843899516a494b18c212a6049312514a25d931352e4af09595611a2685a95e1bc5b9412422d69a85796b584bb8790c60830ecb788c956644214510fa2eaa09251415641e48ea5a0c65ec41b0e4c45453754c22c2ac8ca3e1e49b8b120412e4951f29e5c84d96b23c73)
(k 7 26 0x2de08918455c44d1d29a4f4ae93124a1f43c8632c63994719313c5bd1f1352e444d812bc15f55c9f8b94acb191325c1569f91e12e47c8113f0af28e8995f3262044d9630ce4ac30a7612e47d3704756f2bd190711364288d))))))
(k 8 26 0x15e28a24ea3aa225c9787911624e9f826aa5aa28da4a27222d7107718424e5f4afb2e50c4989511e5153126e1164c5730b113f25e48c4988f4952d139224608810b5a8a52ccb97d26a24a8d9631970e613c468950de23cad91f25a2cd53246224b88bcaae24e988abae64dcaea8225a2969892f27e5696116f2fe1dc4699528e48c97851caf5744d451caf2d42bd5f08b5c423c61a3a2f258c3598326e24c9797f504236a3a4a28246c95a4e8c8c485bc4b8a92e24dd1f27e2de9d89f8d615ead84ba56a98ab93f52c12e55a8e26a4652508f15c4dc7f12648c14716e58c6089551458c815cc1945c9262cc2e4ad13f23c47c4d4af2ac51451caf4642bc9fa5611647c7313f4dd4108b11e25c7b13f32e8e8654a50ee2ac4b92b12d464c31190a9a6a30d6f0fa2824d5511472a44d445a4a2b68ea362961cc52c378b72a24dc7f256256a392349d21)))))))
(br 89
(br 128
(k 7 22 0x48c3ac9e96112e5742483f8ae08125cae92d0f6a089513f2752715d44c12e2749914a15c32ceb2d63b83f89730c4b42ac772624548e86f2e64f48b07514a518af04ca4e2449c9150aa2144a89d1522945cc4f27a16c49c674bc42c4e96a0c349c9b09f1862d4c103f9572e251c2f9671374bc5a941222264c30c34851b)
(br 130
(br 141
(k 6 20 0x29e4d49c92b13a51c928c113f49c3183f05b4bc5195123226c3f8b78b7916182ad813c8b42c538528fe0714fcb1149254a99862de49c2393725e4c8af)
(k 8 31 0x16e19d4117f4d4a38792724a48893f0991864a43c83fa7e54d6f13f16c505512b611d49ca385b50c4ad4b1274bc4fc9ca7a15f5049d9432a21329a9530ee2045592923a12930c8e9934bc57d4b44c30d19129222464af2460c149c4ad1d13a574949712a20fe3053527a52c49d1925e2ac9195353c0fe53d3f2261624fc4dcb714a14a6184ac7f1721ec4189b19c505350b1545270972642e44c95e9281321fc4da4e21cb7182294a30af09910b27d2b2e254c4ad472fe57c9492f1364f42bd190c34fc5192311953d4502e52714626c3f8b74944949911126e4fc4a8c14d44fd2315624e54c4ba265156305892e48c558af29c57ca894f26a4dc8e9161162ac4ac24e3f88725e27d3f12e1a45585590a1425885c922256889861164094714e24e578a34544fc4086f28e29c97951282494b18992164dd49))
(br 133
(k 8 28 0x26a4844bc4a4494911362542c5410ae3f8418de2b45482044f8c31fc3296e1864c89488125c1fca08990ce4e8619372d430c428952ce20c4886196215a4b8b3a5626c4748ab261865f489af609b30d2109f0ec186948ca13e5b89093a60a4e14f5bc8b1562524749b92b1625943a8a522226a4f84f94b2fe59497a4a2d4a79721494aca19372be15d0f26199513a9389387f4d457d4b0c113a186949192925d430c792764f82ba3f986bf833825d4926a4549593723261a5e2564d49497f61c4857909724e44ca291926aa084548109222c4889b12621c3b9672765448892b04319c9797530e2aca191913a2e54f14926a4caae13e252ac8651022641d85128624eaf97f1275bc3d85728e0fc438ab14a2dd53009ea4a3a454aa92724a5c4179412fa464b58b51020fc609370cea781021754926e618a507a21421453ca119c5252115249c6f28e2825884da5e2651b)
(br 164
(k 1 0 0x0)
(br 96
(k 6 24 0xb14fcab87523249c90890a822b45088ca3a54c5c89092627430d291352d41264b92b4bc30c870c31161fd1b03aa5e278a30811862e45089d2dc4a4af)
(br 87
(k 5 23 0x968444994ac9e9252862529091d08b2a41849112e20c4f8a3a5e226ad8a713a23a4989b2324543f91b)
(br 137
(k 8 27 0x4586f01bc870229024a49d2aec289f87f14b5848b1425b87b11b1165581bd255bc2a4938b712a25c2f06f24c1fcb106f1845bc3fad613f13f1fc5096e5bc444850f62544889715126a55875926958458eb14a11b1bcb924ecb92f1530d25044b9290f621cb50a08fe49c588a524a8c84186f156284b08790c24ac498be2b627e7586730624ccb82f0824a4990b79350a52547f1622e44388892214a3b8ab1422641f84d4aea22236504b123a09e5c84594214a5b8459329f888855a3637833a5e25e4fcb795b16116c458ab25c1024b88b4644bc9faa66183f89b89124a588a51262ac4c83887f1524749707f16c16e9f9110be4583f89d2522ac4f0c316a1f82c5852c2264eb0de24a16a7589aade55c9084f0eb1bc1951d22a2ac545294ac484888b126a3ad1913f2569785853f2be464cb88125660c9392916f3acb194713f0fc97aa6658a08458a51fcad)
(k 7 17 0x15112545490824d2b2e45386f0b92d4558a89570ea2b44a89b1624b88a92d30c4b5350eb54c2429fa6e27eb1853cb71362145889f09932c5a85c92e14a3f84a47f30c454988b907f50c9283b09754c2563fa6e256c18a314148d3f49c12e544929862e47592115a24e5b93d2ae4eca988b5fc14a29ca095323a28d2715626c49c4d9620feb68339324651b))))))))
(br 144
(br 136
(br 92
(k 8 27 0xf21549283d03a46c4284ba1615704d34c970a62ba519150a5214574ad07b23c25ca70ae4586990e0fa1c8750e212e11f2566991516f22a47475216458518e223e4fc8508123c0ca408bd89a0945685516a188388ad1023b95610a23c42c9749c10722c57c9726e12e938830972d49f8a190a1ac50d0b2941c87507d1dc2d48718c28c1571bd6f10723c5dd1f0d229c9b9161a64396e08f95a5542f8712ac4087d12e29c7308b14a1bc9b87324c4d45d08710a4fc4799116a2b46d0930fa57849a4613f2764f5b726e5d4ce89314e5043a8eb2aa33a27adba4a276ab85388b27a9a8db92742c9f)
(br 73
(k 4 15 0x1cc578710de23c518970f251c9287d1562144a881)
(br 59
(k 6 22 0x27e494a8933246194ae8ad0ea1f48f8892fe57c266758c30ce1c43086d0fa2248a96e1562b49505296e5783a9a625aa08458e62a64291b)
(k 8 30 0x2de3ac5386712e2c23f85b8b213e9b83e8a72564f44d830c9f575290c35ec1fc4d86f0fa4ec9293723c3a8478ca2de30c9a98321629c4b91f2be4dc8b08b17427d230c314634c8904b89b112574c324634ccb0448a722c659563324289590726a1944088914e4a89395e14e5694a1162551b052a7a534919352ba116494bb8611565d44babe1cc5791525a42c42a6608e2b45587312e28c42923112254618a721c4cc6d02aaaa574438655041cc5385692b0458aebb87b10626cbc89baa6302a095d1a94ec4293e25c25c890838e247813b27cb71864cca393d4a4428896541a4398a71543291b0448c30761ac4785d15a11e38ac65584d8c332c3082d03993513628c479861fcaf845a161869386585a18649c9b95f64cbe861896a3653432a764a80564cc69112494aa83b0fe27c5794d3024595d11e57c8d84790a48c1e927294b5))))
(br 128
(br 174
(k 1 1 0xb7)
(br 74
(k 4 8 0x3a8a30a523c8392d236618c1)
(br 78
(k 3 6 0x1d61564591f0fe2bcb7)
(br 52
(k 5 15 0x13f04d9860f49714326a7593913e52c4fd271351fc5791b2948a885)
(k 8 35 0x52c42c9a8a99525449f87f26e46ca5153194be8478204aa94a25c5194b11e4b48aa66514be98923615c3d9370e62848b09a9862a4a70c321c29485871142558930a506194a4b93f1d6102938730fe658329a61861e43987f14646c96855d3310e29c8b0ca5fc9f893075a6649c5191324624c5593720e1cc4cc939550ee4f4a287325a30c3c9a10c24496e08b2949f8ab0fe2a4a113365430c539a626646c49a5e8e8528529154cc61879135152524528c31165349c83925a5088e8ca1d45d07d1b45d49a8a92625143e8ab8204a312e4e5871525293f0da4f885030d3510a5d4999554dc4d4733042a4af0a10ab224b08610e227e208550652a42b8b68e630e9b828a8a5c43696a26a1272c652cc309b4cc919391961749b91b156134a522a2665488f8ca24e54c9691526acb83b89703b9021164d94a24c3e97d1a6194969511d42a42993e0a51956112f41c428af16a30579)))))
(br 131
(br 74
(k 5 24 0x7506090213e0f242c478aa9a6949712de4cc2a88b294379392f62242e8570e6618b513a2b4578a9)
(br 142
(k 7 17 0x1fd3f2043792356c28c30c8b13e25c285954ac0d6958ee172c585c86994a24e5087f22656ca1a1614124e858d32464fc3f8a355c102618a513e1fc9b12727e548699262b63045ca9616f1d42a9bd2524b4549450d2568af)
(br 87
(k 3 3 0x9393e12922ca5)
(br 86
(k 4 10 0x3aa525046045c8a522a3aca588528a4f979)
(br 148
(k 7 24 0x12703130c2745b96a14a42cb925a16ea2845825986318458b71dc30c550b51b422d410b719449c698c31723a84fcb545430c3f93f13e4b4a088a09396e5a8a212e24e3a98211e2a69fa6614a2dc870a524c4ad2328e14513e1f45191530c4d8731824f4575550b91b43f8930c313e1cc4596e1543285346f1724fd330b7172a08a283e94a4e92320414a4f89996e24e34c9e8a15045d)
(k 8 27 0x22a8a256ca94b14b23c4d89f27a284b73661a61163ac3792727e28c1f48f99154c4484e96a5b85a93325c34d890b51164f8348811523f94a24e34c408f62aa6544298216f0fe23cd291f2562d42d54b17249d4d12e3048a92d1d416a4cca54bc0a52164f4b78892662ea509024e44e48b0a5154aa99d0e6a68c122a13e4286d08b2d42f612e458550f22245a8b72721cd4d12cc30bba660fa619bd0ca28ad391510a2823a8a08a925a2148a897266448a59821b49c8b551c0fe52a4605a96e10c6986714215c2dca95343c86510a1cc4b84f9724f48a92d1822e85349f8d325e48c378612043687716a2b627c4591516a26ca91413ac3490e09f2e45b8610de4cc93))))))
(br 137
(k 8 29 0x5049f91f31249407525221541186558a10af9862729a8890c32ac4fd1f15a52893052a7e6585293a2f2548348753042ae5b93f2bc14a3ba4a458948da11617211f22d3f1121fc4fc8f0da1465091524e1cc378eb2dc4284587f0de474429961e48d88e92e232116ae94a58446d290558339434d53f1271bc8f8a18fe0ba3c89587f4a48c91b30c1255143788b35a0b45057d14a5b93a11f30c3987f0a632c4285f13a6083f8eb15623c932044fc57c6194a65c378af0af55c2747f2b608da6aa98ad47ccd85baee26a3d83aa82252368a5a1648ca39272d40a12523b91b0d26192b0ca274498b51522b495)
(br 74
(k 5 23 0x948811965fc9a87b0ee23ca58671161948d94a5c4a08932a61845689a96a15a608a9)
(br 64
(k 7 28 0x28215527c9294251cb792f2be5d42a4a19250ca4184b0f6184448871264cc4d84bcd32ac23a9389392f26a4648f8ce2248a9750f21b432943126184a992e14a474939295fc2ac8512b0d325c5141f4975248f9350a49a64d48f85b2941e49f1352829297208ea4e618850c250c498cb15225c7f11f17226c2e4c32662faaf87f11e4948b0890ab2e48fa362aa28a9388b2be4bca188512e46c495332744a44d85b972274c1)
(k 8 31 0x2864ec9589a86992e3044d4b710a8f96711e030d270ba505492b61a4499434a49593b25e0fa08f294b534c0692d4b92ba1cc8c88913a4c4498ab15a34c659411824b82e44e94a2325a88a21424ca4a2a5c452c619270a5a865c95d11223ca29314d429493af24f83e8a288f296524b52a40b949ca51262ac8c847ca534ca0a4a26a2a46988f9868d86852f14d49cc38c11865c4a09294cc2dc2e58f33e4d44994314a5e449d7f1352564591b26623c98a3a09f16a4cc684a9534294752f25743f8ad047c8b534448a10962d49986d0ce1fcc3282304b898f57c2ac8d8650fa1fd47)))))))
(br 149
(br 84
(k 7 27 0xa788a86f14a4942dcb9136275272961a6af92f1461625788b0b091653452aae12e8f8454b72ba838474b712a25c5189b2c25245690726449d191452a62e4b51252829f88a91d4c42bc8e8b93ac63c5a92512527e4bc9d0a54d49b8b913e53c8f93129a9c89f91d12532c9b9350b1464a394f13e47c8a94d4b43021dcaa82944689d2e48c8991bc1f89b1352a2156294218992a23791511a6584d96216e5685896a8593f23e4b457a6614a2351b)
(br 79
(br 130
(k 8 29 0x2bc658a524e09715e5085792215f53d111155d41f4a31434fcb905b9452bc6596227e4d4991452526982c26543b89927a4a4b71261ecb117132c4a9232742de1ac8587f0a22242392911a2943c85b14232c4989b24a5b87b12a244428970432e481046a222449b91d08e18c928c30fe464858851a626c65852d291964e4a114a2648b032d272745c9532524749a9110b7a4e928a126e5348589513f30c458855042925c89d15e30cab03994b2329b9532ca56c8f945126454518b115e15e186a59390c625c9e893a8224ea28a32e46984593a0270ba5ca7e29e41c8c8b123e62c4091d0da274a0a5248cc1)
(k 8 34 0x49c2a25c8e6294498810fe584ba8ab07914f2bc5a9751462144488114a4fc4c89506f2b453cb10b51fc4d8ab0b534d1114f4a449c9f87b12a2b44c9153ac1d626a50c71122214528ad075a7e214488ab12655d5133a42cb4a22264238a11121fc4d9371a64588a8c351410b2e4228b11d62bcb89491365144a8d32ba8a8a54c42ac56895262224488a315e2c449a5a1a63ad231271353ac5595728a24a8a8970de22c508c310a294cb0cb2741429392911512e5c88b3041cc132398771261fc9895734cbd9752c247c5c95128222c1cc302cca4e2949f85c95e1462bc8599d2d24b43f8d31122d458927455110a50ba2654513b2741a688a525b94b2720675153051d0b6244b887f14a2c45795d2821274745c8e62d449d11115584a89391154a44e92325a52c75a0e24e2dc24d3722a51494881112234488cb14a3ac9c94b13a30519))
(br 69
(br 131
(k 7 19 0x4a47593d29a55ca995128230e3ac8aa665144e88a8b74e43acaba2616f5150b0eb22aaf94b09b0b92725b88a94244c55d0b22252c4094d2a6274528992828292d093172284bd99f1364fc8f8508aba52618a5222534a994b1325051d)
(br 130
(k 7 30 0x3e869a3e6acc186b0e225c53c891261bc3f891023449a9e1543e91f0b718261c4b9575ad150da174bd87f232224929412bc4d88a8af2842ba8a8d310230ccc91f2a626d5f05b9722850b0a132ca689293a0710d363c3fa2a1024489b2be1564884b9425353f14326a42c6995f13a4a8a5a6e1728d826d1b2944d499)
(br 143
(k 5 20 0xab855a665449d8af27e26432ceb2a62a2a6855a825244448aa6222254d190eb4a44551b2724b4a289d)
(br 63
(k 5 13 0x30c408a50ad2dc13cb51822529c86182f28a57c408a14542dc5b2825344e90b)
(br 87
(k 6 23 0x5a42e429e5caae1ec4d889454a08eb1334b49c94b28a2545084c8b795626c928630861ecb51114642e89994a22a2ac948a54fc15c9991532c8d8c1)
(k 8 35 0xa78aba924ec9e9451bc2b9772be14a2b45a9512aa534a9857caaa3a494489511bc1bc889a62aa11155d5f17c0a7a3a379a742c5b8ababe6185354f2aa988aeac25241bd3d11150411d55d6f2c29a8af9960de57cc113a15516e5346082b0e624c8e8cb53ca1842d3755cc893128294853c294c318225c498711bc2b95f2a25044753724a29e4e89b9968c84a4b912e2444a94316a304a48379694451516b2b2a28464b71a659c2dca49565145c96f38e6ac498971822169b85ab3e32ca0aee998949570d6c7838815cab16e8a8afa6e26ec189b2522a2a6a7e0a996e16e55a661ac4d9ab0c325c574d322a2deaf8934b41715bd3f2ae09e9b94d2d64ec219a731e25a3595330624caf94609b4fceb27252c25a9f86f10b45475a262262a2a79973061ac6097727e15d1b))))))
(k 8 36 0x618eb1624fd4f2ee50c26a534cb59cb9a2220426657a8e1ec3ac7f27255ca584da4e5149791f0af4a407349c4d8850fe6593f23e204949154149b84550526626c30c5ed3f4449711115644c98939296454264eb57c454d311327434d231112268d82c49f97522a4b43d98657c469a50b627457a0e2524d43f8a10971a68f87511a48c8a8698be2221f81fa261865595f13a2bca315a057c3aa0a5188a962534c315a2265a8af1151f43793313a46c9698211519c9487911534c30d050f61a63f8ad08a9864c49992930434caf93115a1dc3d89b29e97882a3e8583785f282264978a515e44c969111563ac93))))
(br 137
(br 96
(k 5 19 0xc32722d4a99464b48d9271961024b85d2162344392f15e2b4a08a1)
(br 169
(k 6 21 0x8e8c2896a3a9f857a4e58432c93a0214a5a88f9461bc4fc8708ea724684c8a90de5d43c89d0fa4b4458a10cb2d449d012544151b20e25a8c88e95a0a5494475392e423a8d8c320432cb10b70b71dc5c8b516221ceb)
(br 54
(k 3 6 0x264a916e4948d8c3)
(br 189
(k 7 28 0x658ca11c20c8f2dca92461bcb389c8b61524b89f9462b428a9f98612732c730f64ec2349d2960f6ad897a3624a474b90929525045a9670e65f4c591b2b65743d8c365c414809110ea2341d8a123e1cc478ad1521bd6f0b91d648c2d94b2b64ec378690f65bc9791b12e30c8107596e584b11152c685893)
(br 39
(k 7 27 0x11d2224153f0f625c348790ea104418851462446189385045452f11a9a84512a564a912d20c2a4810ab1048d9321162dc8910523654498861a5212930c452222bc2991d08222449cb70cb2d4a508b46422d0708d2b42dc458a30ea2143c85f15e2345692f23e5bc8d89112e146618c211b2546f0991f42349d09aa3a5c8294b923a23c9395923e2d48587722a4bd25)
(k 8 27 0x8f2dd1511a4048e93506725a27e3ad1d1622149926246c23a4cb2a24eb591904bd1b0c34fc8a85292258c0ca5aa4e1cc3385291b0761cc5088f1fc54a6a0ab14a9a95e1f4498b120e2b4950b70b54d4498b216e11b30c4693914a57c8a89311d2dc19654ac64653515a3ac2dc9d91d2d646c829292221ec498b52bcab90722c1cc458cb1bc2d49a92725e5644fc9892713a46c8c9591dd250eb22a414889192521bc6191b24a4089893f1354745a972047a4e47c8e9372a4be8758b08eb0b123c1fcaf0ea234cb10e10ead93b0b61d6558ad05b9d655c5099339665c9d94b22c4284c92e5f53f12d28c474b908d0a94fc8286f4e44748c86f5c432c93025a9a9321bc9c9524942d90b13a4dc8c8690ea444948b92d449cc30a946d41))))))
(br 154
(br 141
(k 5 20 0x2d43292d2525148a94925e4144d881137304568af23a4c44c4b927a4642e525)
(br 145
(k 6 19 0x5b93709993f2ea8e89b0da584a912220a608a7a5251426e548a720a5288a96a24e28c8096527e4cc468692625044c8a515247c951724948c8ad)
(br 79
(br 155
(k 6 25 0xe610cb185b22228c5288ea966198b10b4942dccb0219964c86594e10b10ca905d25a5148f96a1631cc8e8a3316216b99052e416c538cb0c142c5a9251729d89886f11a224a091d27e28cad49c4153d15622c8c92f)
(br 150
(k 5 20 0x14f0eb47c449730c32ac6593f32e2de8a9552c252c9d88891e50c4fd2f1822b494919)
(br 156
(k 2 3 0x22a808a5)
(br 117
(k 5 19 0x24e2343b96122a2044d88912a514989292962648e9191962025b92f)
(br 140
(k 3 4 0x1024a45a91f)
(br 146
(k 5 15 0x10b16f22228c5485d102414730fe25c9f85c86d1521fc771114745793d)
(k 8 36 0xa7af628c56845ad656c3b88912a284578531111bc5a8a91968f9611a629c4790125223e1a60fe5b89516a1ec3b8ad14e2e451a525a434d1505a8950ee224d312229c548a3186a99451360c316a39a025ec29c88a761868e80e60863f98707f47c4ba525144c56b1534043188942cb489b27628caf9412aa29cc104da5253c8e97b2d2454548c112e5153f09b202578508970e658c30c6b0f6264518a72f62bc9f88913659cb0955414124578811222a48084096e6580531d4b714922a5a9a628c2dd05196478828658b54553d49c12e4f4b950c051a224f4b947cb38951422bc658a705ca3e619561590988812fa5b4488a90532d65c9165e4b487712e2b2938b5454305052ba2ac4c5752e2292a895313126449d451128585aa025045386c44797124e858a52828e8af27a57c9fa9627a2e4a08992921729891d15a2bc8f8b52a254d2f)))))))
(k 8 45 0x22c0afa028e8132555012be2354f2965a49c9512b250436949055a2aab880a8e18c404772ca29ea996e54a6630c5a896a222de51430a658892da5452d0a9284d286d0d21d43d88d10e29c4887f1460ee578a994a574c3844ae62762545287b2b25a8c30a928a4b97d1d61d6888a2a72045956244408691865145a87b405152168f8859494a42a485a621d69b83b8a51d65449f8af23a23a3ac8a88714e24c6188127e4b46999697869831247453d7f15516ac29572725b96112a54885a62564154659372b228ca10d229e2d45394a52c4d89112e23a5787b0ea1b5010a730c9485a93f15e8882be5a4449a647c339592965b8970d24b43a8b52524fc888af2622451549c9e8454a92b44bc98927312564a28b09024dc5291f2825c45a9512e41592655123a4c44d88712222c5088149428a9994b23a1fc4b89124a504988b546424e85894a2a60825c4589112728c9c86914a618af0a544505))))
(br 140
(k 1 0 0x0)
(br 74
(k 5 19 0x1860fa888b50ca2b428c6087d1324148894b1d62bc69a0e4c43088b2661a68091b4fc4550b)
(br 54
(k 7 29 0x75820a2449f23a4b4b69592929f8c31824c49494727a2752729624e9c8889164bc9985ba162922d49297119647c979330ca1cc8588b1028a89390525254c458c30ca214568b513a51c9b93925a4bc9990b182ae816a4596e1543288512255c4a4c129627422d050eb0ca414990ce1cc22caf12e34c4993305789d2d44989720a30c409628388393d0ba554ae86f10221c4b93923a4bc4694b29e34c3987b14e30c5893311542cb923622230501)
(br 159
(br 141
(k 1 0 0x0)
(br 153
(k 5 26 0xa796b2d258ce2915514aa907404b09512924c44048d25e20ea088517251c568b116a59492959)
(br 146
(k 6 22 0x34d4b1233acb589b1962bc618888eb5bc4f4a89530fe5bca29291023ac65b060fe8a861a766aca395b16a22c1727592d2722fa8a8a11961951f1114dc97949)
(br 90
(k 7 23 0x8a0ba939692965042dceb2aa2743ad450712ac8083e9012da5142ea5a0b74a4939431a61fc4293d2be2e4a094d1322ad490ab172ac88f9152a44b4808c3156454590b925a1944791518c444444a325a60ca39490ce1fc4e9450b29188a8a920249cb58ab0c656491a724dc30d2f)
(k 8 32 0x991140a79411951f276a284550149c568a12ea8e8511152c4b726e4e45588d0cb2be52c839692ea4dcc89712fa51cb08912a234cac95d16252852a6220eaa8a0a5e2aa9185baca2145c8888a322a1161054549ea3e252b295514f5142e8a52e430d5b1152a430d410af26c2e4ab13a23e568939623ac27a8e92913a47c58979152574b28ab2aa20e584bca2a5ad3907f081514758971522ac4293224e23e8889b2726988a99620e9788a8452ba244588a913a5bc8f8d31962ac97a5a25a9893709d1521151d65b92d2ca4c54511a25c489050b72845184594a13a57855a222b69b92f10a8082dd270b08b922caa94529654c93a0e2c4a092d2624bc5690110a23e9b83913a608554a58a522a5b8b915a514428ab1829193e1020aa9025b9812728e8ab0b75f4a39372ba4c44c92f2465941028e92f32c61)))))
(k 7 23 0x54c52cac91553c8091f42ca09371272824c4c393b25e4dc58a3a14a5788592f162454a0ae624a4d88a90a14a28a2ac309624dcb50b75844744553b28e214ae94d2864bca0a0e2ca47539080a3a9688a8992b423a454b748c20ea79252a2584919412e42d51b)))))))))))
(br 105
(br 134
(br 96
(br 130
(k 2 2 0x2c42c4a7)
(br 88
(k 8 31 0x245652da4744e88c8ca04aa5a4656523a5f57516524625c75a9a42c4fc48aa225a544a6aba29a4084d0654a41f446d955046044084aad61a42680a2ca2dc9584a8b648c5191909e4749c95125e1349482514923a5849684f23248c858812a2ba8410d20a88d91f25630cbe90136a1048c95125e4a4d28910d24e44091d2ea1a89186e1332923e869095302ca8a3112204a88519864e42088a2664a46d11f29c2a58512f14eaa848ca096518629e4a96f2d65348eb0208e3f8650a78fa30c6596718c4b49191f57c24c4e8cb1520da5387b1062444b96b23a2692f1651025aca89334fc40429d335554511f25a5943b9550c22982ca24d3b2ce20c7731221c6189b2aa18c30c951332c21cd3f12e2ca3f89194f4a453d0714f42c30d7d11f29c5549497d4bc574539332a51509b0651120c43983f04b26c950f6134538a30822d63494d1225a8859231461dc9f)
(k 8 26 0x1522545c87d0be1149494f24c4d93f0fe8e83493e2243291512214e5a89993a28c274a696513e0d4bf8b91264d43e853ca904a20c3c87d1721349686522a2245d0951142896e1ec29c1741b85b0fe22c4d8a324c454c309a2e45ac7d03d1b44a49d0932a42dc54a7e1294849f13f26614e4ec9f86d2ae32d35514484650a92142828f9d61461f51b12212a554619850b7514438999d64fc8d93513e8e9021d62aa54849a2a17223e4986525e1f53507d2548e86107721c4889c84485f16e194808574cc4e88327e2d68a9290460fa2689128c3ac9f10107f4ccc30410fa6582a4a89770ca2553325c4748513646c8d)))
(br 92
(br 131
(k 6 30 0x2ca26695861186534b5899a6a524a994f09e56c4794b28a4fc3681463aaa28a88a96242c9791d2462929484a49aa2a408a2a422663aca51051625784993512142c8a8610a61f48e84e96e5482751f2222a4b5)
(k 8 28 0x13f14d1d64542d53515e0a65386192248c2a2948da5048291d23622a5144990213a494918631562949c93312629c48962a7813ac593f20a2045196e23e3583a8b12ac2748f8871bc4549d91e007d4f1d60590512e42c2c6cb92122a9292947c4796b2964ecc296724c5fc2306f13347c7593b29617c9f85711e3165b8558a629e8586b0ec4cc831390934549096b23ab983a8830de23c43847a168d83a8b130c133274b72bc7710b085216a789323e9b84e84e91553c908a94bc16f28ca097b1d651454a7e2d44888d21624c618972661263782be3791d4cc17cb116aab8abae627642c9fa6e07d24d2f13524213a528b1165514828ac935454858b50b130d1f0b5a6642c8a90a2663ac8da2208a91a5b8932bd2b))
(br 90
(br 141
(k 5 13 0x53a220fe4a92f10a47c544af11e12a5586f26a1d44eca5)
(br 138
(k 7 23 0x5385ba3e26c3587b15630c859073124fc978a90a324642c8f92f09d01f65439139405590d69624a828cbf9625cc6590110ab582762bc4a8cb2a24e4a4ab24fc1b4a32c44cd6b09541c918549564044b0b748448c611951bc1a53507524245969)
(k 8 26 0x99a224bc444ab0a90b165488a8213e6184fb12266266b09351522746d08b26ab897d08b112a689aad21624450b05ba66a28348af11e1ec5594d27e27c45a962669c88394d1334ac489892165f4950a99622a445ab21072c22ac18863282969a10c222c26696ad65f42c5230a24d41a49aa720d2575710552968083493e25e1c44598127e4d48f8a35644b45753f2ce42c9593723e888794a40ac549111625281862dd111562c4a6858952999352b22bc4f88fa5625a9d89ba960b150499a9e0a22a53f0444b14b452a5215222d390a551551034aba1fc4487525a4fc9c937296111574ab93907a4dc9f92f0ea9992308889f0de274ae9530af12c6903891127c3394a2a61e85285a06d12d6d09f4e5290c233623e5b92a0cb42ca905b8d24442a49f5046e49ca8a40521)))
(br 101
(k 8 25 0x14a64c81095266309012fa1d4a892d22a27cab0de14a9282049d24a5045386f0fa1247586312a4687f1160948a522c418670a2514294814cc4f8932022ae8587312147c0774cc9d4e43ac295211e44844154125496899a2a5b86d13314127416e8e9612464850113627c06b2ad4d2ca4d4ac94a14429493133184404af25a4545395210b2564fc3a94a274458872022348889f24429426c2551f4cc4cc3707d2dc4387593e22a3990b12d26697827d2b2329b83f88a16e21c4995511a4142a461504102308920ababa2a5330c25bc9b91f25e2ba4f852d452045290501f8b710e9f89f25e1943f82f2549d11f28a45455c4aa662948295e12b1f48a92f1154b49193f232444469552a25f43a91d20a368468a58834cc2485492218c564ae92b4b426c6115d222228ae93e07e3b847d2d6244cc958524e42a43b91d1ac4cd3720a9281d52d15227c1a91524a4145289529cb1)
(br 66
(k 2 2 0x44533)
(br 79
(k 6 26 0x2744487524a3ac96892a2a27602529a3e86d0b69595724667c9c973102224858491d65882d8369624a88f96125a1d69199f29c4b48fa6e4146196e2ac97891)
(br 72
(k 6 26 0x9996252c3d9370ea4b4ac94f0ba0ee518870e229c979351120d2564951162224d88fa0223e5588f0de1629c921)
(br 69
(k 6 19 0x8fa422663f88fade0d23994b09d29453c4f037a663c89991e5947586d2dc29c269290ee23549099a3e4984a44691f1861fcb745423e1c48aa5296911)
(br 55
(k 6 22 0xf22044cca91334ec2746922207d20a49447875274418871124e4468ee48c39854d333ac4e4838c632a1142e92b26a9688f8750ee1a5151351332746d2dc97893)
(br 160
(k 7 26 0x9f93a544ab94f2be4844da7624c5392f29216e4851f125162578808d21452a446a3a07d24a544ae8692dc632221454cd350b11d482823a2043a8930fe9996929e2245396e4a81143484911224c7d05a1741a8752421549aa5a10294861)
(k 8 30 0x1b4102a79072164cc2793f2528a9652aa1943b9051152a292829c6d1644684489214c2a214c4086049fa8a2ca42d5907f544d68fa266469292c4448998aa0498732c4772160c4208350aa404408b20fa494ab9552ca1642a88d0d21b4398931d42343a959126514b28e20ee3ad4d12929c8293a2521c48291e13b2748f9154e4494948f215914e4449491d0ea4146d151106928490a64e43b8c64840a67594a2661331548d028d652c4ac89d25a2249a8fa1123883587d47428ca50890dc45483851a664188e89d0fa4788f94e24ca90b114e21c388511021d41f47f0f24d4839050d21141f4a51464a44549095329a4cc8595511e1e49493a20c3288909d24c9509484bc99a5a2968584555947c525712762662d91b2fa4148e8da134529624449093930c0a9252474338a52dc47a662bc518730f621c1128f8551f40fa4e8d208d0ea5b9294944b89b0a913a4a84e94e4b4499110c22c4ab)))))))))))
(br 144
(br 136
(k 8 28 0x690470d65c89313628c3d86f0b90fa28cb70791444383c817ca70b923c3e8a32dc4b84f0a715a6184b8de26c4385b8ca17255824ca7554a084d8931841745687d29a194a095f0c213c4b9124083aa4a1564549386f10e2fe35847abe5a8ab92926e46c9591f0ca16e8e8550ba2845a8fe0ba24c8f8b510b172284c32441cc23c58cab102458a6a8226c43897172474489254fc0f21fc8b27a2d42d48f10e2ac3d89b08b30c518859222ba0f4918b20bf9169390b0b529c891910ea4b844a7e0f24994a26a11e5a82d52721625c4994a2ac3b99622a23e4d493a5242c1f5530b528c098890b52944b849aba2c2554a188926e57c9e822d3b2168f894a2a23ead9231363aca710b23e3d81d4b52ac1b49f941122194cb27c1fcaf)
(br 128
(k 7 29 0x2acae8a714610221649c839371265cc4f92d2ae1cc558a30fe47c9fa6a1e4b71864a4348205350791d43084f4a709f1e45198626a1848d89b1a41d4aa93314e6084d4b732c41c61916116559422661a49fa2a03b9828e8ab07728c1f4812c21944489b1521bc5392a142488109292d41425b85092d2924f42c9470aa68c9986d2d46591d2362ac9888a9865141b481144154349332742dcaf)
(br 133
(br 142
(k 6 25 0x186c799f1725fc559450d654caa97b0a4a82a58a099629649865b162bed195b2ee282839870fe46c282afa562fe99931)
(br 148
(k 7 23 0x24e2ba53427d5747c63d492c25dc8d8289854ac2e68f9261454ac4fb3e15747d410b956c295530c7a4eb3863d2728256c60a962564d55505296e2d4a091e0a531eab8932963f814a618a22cec289341c1428f8ab196304aa94b0ee30c6726620e24e59c99b461cc4e98f29627cca915156172958999962d52f)
(k 8 24 0x4595f0f225c50432ca92368f85b93a1948a85cb1e408911351a4438951490cb16e8f84991e2babc895095244a509d1fc0732e4a586712e09cae91524e282279022543193b0da9784e9310f21a44a86585b2944893e1350da4548112a294a105389111625d3513e094288a11355044ec9995f25e524508910ca5495a05b92b2a44894a5c4a0a4a26a1724d4a587913a3a91b30414a284bd87f1822b43b88f4d44d4ab9162aaa495f052a3e4bca0a9a1825049f09da6a47c22ae2282289860ea19620c3d887142448630c21a4538c30ae1fc398b913a034aba54c9d22a15c558731524f84fa825243691b2e2254b5)))
(k 8 27 0xb70b509d1a415b47c9586f2665b87b18230c952aa2b6478410ba949450b512218c9789715a30ca522a0d214a4594211ea482dc892bc274b908b09d2947f0529290a2174a587f0ae4589496e2bc9302f92615a4486b13628c5b85ca8216e609730569123788f83e13c30c8f09522aa48508fe126a68a50a29730d2554a6a824f4529572461ec979151294cc9d2042dc204892ae5249688712622a5c8b52a44fc3e86f31e5fc9787915a3043495725a2bc548a50fe1ad1d))))
(br 92
(k 8 30 0x1494cc0de9a92f0c26243e8b52b2495152a61163595726e49c2e88a89d47c9193f08588a9263793f1070ad167266b297316a0931bc850ad2169d93f0be8a899a4a29eaf883a722843585a51d55c9b89f88e8de4c5111153ac5048e93b12228c9f85aa224f4838a149c8b09d15d26a48c3587514230d1516a5c4a8898a22216a093d08b3ac322af9312d2999392528f88587e4bc57a5603b85f06f30d0b07e13c4394b27e41c948a325e2bd2b1b42664994e14a8d8b1)
(br 149
(br 130
(k 8 32 0x8f8be82749f09d5049d94723aa296e25c3489b22224e2e23048e95d12a29e5755926225c4d86922c22d490fa4451504f9824388d11513b1151dc304932b651cb7282b084e95e15d454b109f54c574ab03e9152d64e8972d22824597d2a61bc3c8ab18265829e60a2a4289111f0772c45586922227c3a87f08954cc309da9e31ea498d0c141ca392f15667c578cb2222c5291070b114f3048396e55ca488507d2bc8c8912a62ac9193d2ba5053909d49442ca98692221e4618659312224d4d089b112584a99ab08630ccb90b27c3087510a51c4a93218647d1b04ea3e196858750fe24c5595b28e4a4a5)
(br 141
(k 1 0 0x0)
(br 101
(k 7 30 0x9d08aa161fc398ab10e22a4e95727e51c9894b252588eb2724b4454950de0a924d3311525c1bca513615657899a8209f0fe63cc497335e8585f26e55ca386f23e2bcaf94b27e4e49696e26660842c9f1524084396a2662948b)
(k 8 40 0x2244cc8aa3e51c9b89396224c09d45498873127474c696e54cb285b942244274b52a20c14ed452322c294892a6e2145589486b0d21dca89671224dcc31494cc49d9f12755c45499abe1824b8af8ab93e2f830c8522a3045084493e4ec8b09115616a4fa2228a29e5b89b96a16e4e8429823f858894986978a989d16253c5aa3e094916514cfa2a57ca691d25e13a37860aae4dc4b885282494454a92222444c8a515647c9342c2fa5cc9b95112e4f4a689924a29498a520b2558771225a4588814fc7594b2721622ad2d02dca2a5225c4d8a91621f45595f4543b8852ae63c9f894a3e1569694d14a25a8e89f855a5a12a949655042a4991292d44b455a2223a0de8589914a22a589472a2574a095711549c28a8ea7e34a9994d12d4444455327223a4e48fa526185889b1263ad2f41c4b416e24d294544691d09d2a4af))))
(br 154
(br 79
(k 8 32 0x2d50b0cb5144c41dc1eca1304348609964443e8af0a12449289914a10b29e574b491f54c9e94522a5a8445731326d444852b124a4ae9251024c45687723a5142d9051461422e63a98632c8f49c47c7f1272022845aa46216202939520fa2968591115e49882a722ac49c1d4c13ac2525a8b9a2225c498c128a2028e8a915a4652d069111244408971464c48e8c10911128084448e94b49c56a5a2a45595b0939160f4ad94b23a2a4408509512aa608ab29c4055d1965143f893246465370a127232d2f)
(br 136
(k 1 0 0x0)
(br 101
(k 7 32 0x47d2712a1b4bd88d2d2244988931d64dc9792316a4e44b89b14a46427e525012de4bc4889714a53c53d1f28625e8c8932ce23a4589b0da998a0a4a15250811ea295725a5449b952494b785f24647c4d91925e21c9c89114a2aca715e4f494885854880a664696928a47c9787b0d221c5a92945422c8f9821fc3a905)
(k 8 32 0x2029390b0ad0892dc5183aa4e23cb98a727e4ec2850145427e42c4ba2a4c4ab0ab2bc08ea661028a8c2144b70b293b454ac95726e4484795a0932dc6b0b729c2ad312a422c690548c115a574bca2a514a89410a128a55cc78590ca1fc3a8691861441d4c11124a5010954dc57a5a09395255c5793f276544b18870ea4dc5087f0da5b94727a4c49488912742c99054861a5a83a5e18282823a9993b2ca5ecab98f27e29c979522c29b9452622b49490527a91899a4a18215d22a1bc9696e4bc9b98710150427e5588311628c9689715e9995229c928c308b18629d2906d1a4304ad09fa02204d696326e1fc988a124a4a4619322ae8585b91515629c31a0a8f85690546c216478af23e4b497a32182488464a910b4a45796a0b52a4a5))))
(br 97
(k 3 3 0x88a2a20a4551f)
(br 74
(k 6 24 0x13709fa3a2b4328892344996e46cac89d05b8fa589521bc26ca70a732c0b1404b70c21e45387f1124dc5690b0e62844291b2643487510221652849c13e58a5a9f87b25e5343490b2d494905)
(br 130
(k 4 7 0xab15a23e4949e8b129e26d27)
(br 140
(k 1 0 0x0)
(br 141
(k 5 17 0x47c4289724650427a7e29d010de2045088f15a2bc92899)
(br 169
(k 7 30 0x2d45889d49c25a24ea295747cba9ad11f24e21c4e8652ae8384753f5aca888e91a28e428a4b1e23ad082094e65441d8927223e9888fafa20ea692515511d5149b96115a2aca893129a85858aca132ac9521525288fa522bc4b4cb95b1d68892f)
(k 8 33 0xab252214368670f626ca294f0e621c4b88f0ae1ac4486112629c3b8810de22c99827c474a709f4544987f0eaa495f2ae544a391f15650c2aa85a6e4f49192915d4b4b7272274454c11291565788f84f829aa29628f9390525155c4811562143795222c479372fa49c2c42c44cc8f93732e5ccb72fa1bc4388a93e23e5396510a5489313748c49d6103796e16e9989f0ea29cab47416e47ca38552469f9395042668a94506514747c4895524e5889310a1a4af11d132ac82c44503296e4f88d2aa4e85253324eb38b2a521968889b9452a265ca58732fa594a68ab2c285a024bc49c1f53f25e48c0e52d0a08fa5888a8a0a3e48d3315557423c4e9321152dc6504596e24c4c92f246b388514a838589070bf9234448f95b12d514584a92724dc47d33087224258cb2961840cc6b14111e8388f91623e4447f13a9f92f216294b5))))))))))))
(br 117
(br 101
(br 128
(k 7 36 0x16e49c899312462353f2a4ab86d1360de2a879122226a38a725a152598970ea0ea2c49d1132145084f90d2266089895e226ae8a08892d4948264a90ea2845388108927c224c147c226a389f23e498a0a7a13f2a54f0a893326219c3c93d2343489d142474aca2a16a4d457a5e1232c425a58a1a47d4908ea6629d21)
(k 8 34 0x4fc8e9292d657413e57a2214c2a46f058a2aa48888da1dc44c8b07f494445210ea0fa40858a7a0a92c4b512913e5b8959820b12643795f29a4fc9c921262494459612224749e892a2a4ec5a9660b1292598b7152498959372fe23c9d92325e2a4af8b729e2ca5891f27a4851908891947c47ca8a5626c5a8a6a724844651d1661d44588c845a562d49d0b34dc5b827c8f8ca1142a8952561dc608850de2d44da464942d5154340ca4795b29226c459552ae4dca993d27213a9292d2864c48c91d1821bc9394f25e1268f92912e224909151aa2853308fa1a5ecb39492e64f4599532c22248a92710d27ca794e1522645a8811124a44a44c8a92543a9152424745992f27a35535))
(br 96
(k 8 27 0x28251c26a504a48a0a8a2750d1192045a93f0d28f84f89526a1bc348b34a409f47d451294e4aa89aaa2458898694bc4353311327e544aa8852822d55912926a9384d5291294cd2d097a2616e9a9191d46042c51311a594a786f26a4cd4d11f29c51447d4129a5949786f11a2545153525a11a4f9390ea56494a4612a4a45a91926a1d45c86946c2be45a621b60a74cc635392964fd0d11f6845b91b10d2c43a92947427e4f92d4f405512a5ba6627c3a8b111b29cbe94917153c4684688b2662668e83a94e5243e8af4d44357913526246c348b8962ae85ad1d29a2c56508e9b64d5590a2a660ea9a92714e5e4ae92322646d29058a4e5980fc752d501)
(br 92
(k 8 38 0x8b24c5745397f322524918852da5e4ab8b524e50ca796524a5648d8578b50f61b653907091286ae86d956484928ae8ee256a7a2a54ca684684689324a1bc8388f0ea4592b4cc494a78af09f29cb744426a8f92b50450cb30932664dca595325e554a292313e46c990a751c308a927e4e4484959372864e45995327e184a689944c4949d08d1462dc1f53f14a25c5989d28a41c9c9621352662a2a29492721ac9f94f0551252754105d2a51f1072dc9093714f46c53d850930774cc59a5612653c5313518414ca708d16a27c53a2a08d1d4b14344542364548d16a0aea3e24cdb29217947c5511e1e4aa9672a646ca691618c4d52109f41c11aae9254ac29cb128e888589664fc4e9274f453531)
(br 143
(k 3 5 0x1072564d48c925)
(k 8 35 0x4645093506b09d8ee242809152745884e932184434b52be29c4981dc49a024e49092527c24c7f10d22c9e9430a915a22c9e92514e2c537262242938a113f1264c4a189b15a152938a12e656c3f93d1628e8264aca1a4849a91d4b42d44844ea6694821a58a4627caa8b9a4e4b449c16c8b0e6a1853a4a24627d3d08751c49a220db4440b52d2ba524444952a616a9a88b15211cb793b03ba1a4f83f9422ac9892123a52c49880a6e51816a88a664dc1d49322a4f44349f15a50c53c7724e4b490a322bc36c5047528a2244a8808b129436cb515a2465485593f284474589262829091524a898968909451215cd292765945291114615244535080a6a5a8969652769e82949aa02a4849c54a7e4a4b1232266294a49391022a4a6935242868a29292222c51541cb72362324544b93d26a978949132464e49a9252329583b8a12764848c92529e52428d1121a2145789305396e8a93d2364acb3)))))
(br 96
(br 138
(br 130
(br 92
(k 7 24 0x274348a11222142385b8910922842691b24e4fc3589a92e47c8d0ad1d48b18613a188458b218c23e518972042dd0b03c9610ee2849e8911d428d790de51428c6b2ba1022688f8ae08b2053127229e578ae9072741d44d4c34fc4d4971b64f8498af0926343a8a3122598a7)
(k 8 28 0x5389a92b27626c4b9792d636c6588504a91627caf0618ee2e25788395a192488810831cc428971fc30cb3028cc32542e8711224bc5983290a8089d8cb42c2d6408b324c1ccb114ea281dca30de26c4b8518770fe25cad09a0c42b44a95e42c234cb04f8fe5082b44f8fe28c50ae2116b38254af1421dc9794727e4ed5d07736c22c93049a9e40828caf27615e6484596e1a427ca108b11d0ae4bcc328e3b8930c30b430c7306936c53c81224588a706593b25e2c4b192353c9f8db14e59a5223e30c9588513611a5786d9026545ad7908b5743254f0c92842550109113f24e3f8a328a1ac408db20251cb30b329c4acb146c12b29e47c5196e1c4509235940e8310b2204488518ae1ec8586915a4bc5885692b27c658379661168d85992e29c9d))
(br 100
(k 8 25 0x8981fd352465149d88523e8d8898ca28a9588da7e2bc57ca312727a28d2112129e4fc958e61623b824e46d4525e2849514e2cc91a021366d8a28db25699829e45859a4e46d0b07f48499899a5e28ca392d0ee36c5793f4a432c28d1f0e61964b844a5a0955147708208130c4b9296041fc588d211a26828c9529e5244885312e55c6589b0d259c978aa27685857ca585b30c3488716632c399571944a45190b22c1dc4d89d91f2464b44484d28cb708d92a2dc6f0a79662c42f9261961a45984d08b24ca70770411164686525e4d41dc5516613624ccf8890ba6341fc792422dcc48d20caa28a78978458ee4fd332445395e8684ad2928a28a17ca390b06f1fc539231621168f92f0a725d0d11f62422c9ca7e2429385b8b112e28c4682d0ea4fd0108b46c57d591592526d842c8b5f48993a09998625d0d1422744346f13b14c1fd4b12949c5b44ea42186be84495e36d07)
(br 88
(br 79
(k 5 17 0x4fc8f923276404a78a32162a45992b0a712a8691d19624c3b881)
(br 89
(k 6 17 0x13b27255caf92f22648c9387723a276524812520fe32c5689511a5143292f2768589d02da364fc4e959404498a3)
(br 83
(k 5 14 0x4b94f1512bc9894327647c918409461528093d24e1528d887)
(br 84
(k 7 35 0x1335c44cd1b25a50c8c838a622beae8a293a5449382764045b97b0e686957196514b88830d62747d0a5a76ae95f0a2a66b089da3236c1f52d23a50c9c9315940c6a39234ac4b5891334bc4357d10256427e99a0e2b24055519544c4cd0b)
(k 8 24 0x2529987715f44ca79232360a79868d8499492464ec6586196e0c24d8a5a160fe59d5f4cc2366189e09e25d1f09709323e998a612d46c9db1211a091866b29512be4d86704a8fe5b8a892e0fa348811229f827e3b891a3e1fc4983b8b218c2f8fa13a16c30a6616e2048d8590c62529987e2e2469460b728c65873123196ab89312e2057d0ae8dd96e5cca4945236136a395123212ad2849b1e1647d2bc4a45142d2d50d1b12d64cc85ab20ca126149654af4342bd1f0931cc95848a262fe9f91b27a147654ac92b1334ec4093f28c16c971ad0fa9388993318455cb895f2262e87514b0fa4681f5810b712657c4189744c9885a897564ea90133abe84695f15d14b464a89291f44b95516a4fcacaca09d4a50709f8fe4a48984f10605b434b725e919b601798621d2b29e15c8d83714614d1d)))))
(br 128
(k 7 26 0x23a2dc57caf2425dcb0a662845981229a8692c2469712ee594508af166b588509119426a4cc5e4af1352a438951272468a12423e89a90e1ec4f85b9470a21a4af92f2422ccc32ba2d45382a48dae257c448490a229d452b211a3a89d)
(br 142
(k 7 24 0x1fc46859a165142e89b10b03aa4e25cb90b94fc578a30c344c1bc890754849193e25213e55c338610fa284a78ea0ea5195f0be1168f8a928a11a3783b8a125a47c9a8571662a47f15e5b844cc314622c1fd0b14f1862542e4a34ec1fc8514547c8109a93e2dc9089730e4c4a70a923e5ecaa855d2b2e24d44a87f09f20451ad62cc9192f13544c28c7324229c931652969984fcb089b2561f4379270fe2cc518af23eb59b62924d51b)
(br 148
(br 87
(k 6 24 0xaa20e328ad041c8b24c7d14216a3d886a6611343444c9989512b1554cca599f2268684f86e2925cc631136341f44587b1fc930631944645728e2ae9791b24e13c41d3f1121163b897966468a7)
(br 81
(k 6 21 0x53cb5841cc30ee4b49f1131842dd5d14f24c918a787e0b62e4b51424cc2aea59471362dc3d92116a30c8d92727e2cc6d8831020ea3b92d2463f8a7)
(k 8 33 0x690b54d413e2dc1d41cc7f28453d8d0f22969087d126a4853d4916cad85984f92ea189a87d5f426a25d4361c53c630972541fccb2624650b03a93e6d8575134aca281755704594f1362240a9872fa4648998b42c419261f43792b0ee40842c4b9651065dcb1aae30c3789a96a32cc096d25a8684f96314b15a26cc592b29eaba76127126205131b64b49d94914e53d4707f48c36c8688d25653d2f1494fc1fc29e458468fe1369f9470c61165392f12a2d50d06936c93a660b996a2244e8d207f0ca1c4ac89d27c3e88921a9689528a2169988103e8d2524448c38a21744a84f8ee42c95963102484a297d2325b853c8588124e4596338666c439732564bc4a87728a2b53b09595a2748d03993e5c85c9331364982dc7f172274ad8772764ac2d84492e22c498aaa6650a0e13b36d1b)))
(k 8 24 0x40840a0e2245185ca2665c5cc44c44cb71360fa3364584f166518af07f65c52d0b234c4a1a08695e2048988b24c6310b29c4cd2f1570fea287b10b21c5153f0b716625c538ea2d45145186306e44c5a82d5131492761dc51a4e41cb90691492045191333e2545aa1a0d2378ab8810ea4b8a795e08d22c328b55749f0b58ee5144cd0d2960d685886a261572345a8b315a25447d4512742d3b14b0ee2e442c9b16a4344b86217228c3a87e097204a70a5a1a6583a9424b4c3029a8e47ccb9072625649393f2265743d94516a6d81bc3f9864b48f94926626c57857a1a23e4086b15229d1b)))))))
(br 141
(br 128
(br 109
(k 5 19 0x9e91d16523a10c8f94753cc397928a2a464846a662f44a8a88a925c4149d07d2c4948b3)
(k 8 26 0xb685ed0d2a429d3916a13685853a624f41dc968af474b10c30ee2bcb30d21d44fd2711618647c3b86127a2344593f0ba82857882a8e5f48f8b59534c45f4458fe2ba548ae84f12e5bc4a91f42c6341fd3943451d2d12d21a9182bc539332162cd6b24e30c1c93712e54c97a3a5e8448a716a1d4284a98ae8ae942828850c4a4e4a84ccaf2728689c92d27a5a8ae89b2a65384b9652a4bd06942c438de1361714bc9688527a55c9891d226554bd26e4fc4e91f14723a3f8a39521a4c287510e51521048c379364cc26ca707b0c63f84347d2244584295216a4cc3192e5e828455112594829890e422c6197d2464343e965292468968ea2445553128a21d5106f24226c4694f23e2bd2914917a2144689b885ade4585e931254a9890a3e292bc8908fa28a2bd0d15321a9789e9490a12544294553c414949312429f8a890b07a1843a8854ccc9))
(br 130
(k 8 25 0x7f0af1928f9392ce54cae9470ea0a147c5191613514247cbd12e24447cc317223e868508ea2142b44d92a48c3365e85e8a21d43490217aa38428c921ca705797a2cc8d11f0c92cd290490ca4484483fa4e184ad8750d625c5989b4ac47c4a43b27415e106288870ea2e4568852ba8f81d93a1ac4b94736c12222c2f47f31e21c3a8c31469e87127e4ac4689515736c4345743495e1462a8124891464885697a1ac538810ea2562449512e2e51f05e94e2544088d51c47430cbd15a85825cdb1661a45c90b14e4eade08323e5388698625c4d85396648cb1)
(br 134
(br 142
(k 5 13 0x61a164d44593f2ae2a44d8b593531e48cbd1461dc578db)
(br 88
(k 7 24 0x9da823089518652c18d19514209a502a5335155d1475c4192a2a3e5bc2ba4d8aeaa22245442685f0e24e836d655bca58ca91a0fe4bc2e8210272bc3989d1022344391f146548fa2d62f50b0b592a538a888ca8a136a48972de4884b43ea8e1369189114136cb51232922549598d25e25c48afa36a192a2a722da2662bc36d5112e2a5456041524e4a4a8a5455514909b50469)
(k 8 27 0x17a23e51c5a9232fa2442f53529cbc8b30ee2e45183d92a0fe3885e8d20920fe9993b08b2bc4197918759453d230da4d825cbd1340763091f12e244268a317240826cc921c192519b607f4d48d06f16529c208970662342a9521352ae524b094f29ca0854afa134b288d066ad89a89711f5144d93f30218646861ad614e52c451535f4438469b648d510a8897a8a53c25cb316d5bcc097a1664689107f16c5c83196a17c378870d20fa224468912761946189793616c349920ba51c5a9452d61a44386f11a42a160c947c9d)))
(k 8 28 0x12a94a9225253889a8a4e4a392d095129514b5890a6a2d443840a261dc93a3e5549b94f0974fc9584b9b60694a4af0811925185152126c2165e95216a42c9d1352344d45492d13a988a4a6628ab288f96f27214e2d43e9331862043097927a21d5d0de4ec42c14e858634d49d89b1525152108b53c135262594a39452f4a70de4cc2f88d10e2cc978c354c5189d2521dc9692b15e36d190979132f4918c92921526d88992a1d42f53d2722a69697127e594b10b304a97a1f4bb88d14248c3788590e28c7f16217a549332a64ac6d8af25e4fd1d))))
(br 128
(br 188
(k 6 14 0xae97530a5549a8aa8bd26e5f432834a1a63442b2a1294d52d10d2522523a84915221a429a92eab68ae85527448945)
(k 8 28 0x24c5b8a98938931371cc1bd534744746da5e42c9d9474cc3d88713e21ad29890bd0e66182f4c30a21757d1751950555550d5341f49989724e4fc9e8552aa5a842b0a24e52c2662d49e93710ea98b713e30c5189baae27a3b98520e2a68f8e626e41c3b0ab93719644c9f8911cd6115e2963f8934d40fe508a332a47c978af27e13c13e5f49ea4e1425383ea9636c4906d8ea4b93903519628c5789b0fa23a4a85513536c7309543427cb54a426e9a97d10a2bc5494d2522443d8a31b621c4f8691942dc9b9330fe47c0da9aa5257c4c44507d5f42f54d1462bc86aba0d229c9d0b310aa286194b08f9874a4575373129389483210e328a59354cc47d0d07a1272dc5e8cb1262cc6190d1bc5148505093a2545e8b31464b812a3fa4e2ba1a4b197726e2f4aa8c30f24c4a28a722648d5729628c1f8e61862dc5e8a314e2245f1892bc24eaa94526a2152f1774fcc9))
(br 133
(k 8 23 0x11d0c6a824f5450ea2549885149f4a427d3519231e30a474d699519254c359511121924e90a194a685e89d1d44a8630caa822aeaf95315750cb792b44c2a64aa520d21d4b50b694514e54d292de324252ab86f65c5e94725e4749884fa269a92e342134a994d25e254a38c90950ea3c8b526a18c282499354a451cb72622be9da6623a10754c64b2e27a318ae8f228a5b8514a92de1f4658a10ea898aeac21411a4b904090a29c3e87961423e408b311611629d354a44a4af8c94cc2844a4cb23a22c4283e97a1924e89f25447c538a5a5214147c899124bcaf8408de12aa485e90a2823a8655352be214a3a7a2be99af213e2f4338cb13625c3e8910692e422ca114123a4283a8ad2562249530c1cc1e51f2564f43486f0a58a596e348ad0ce2241cc9b0f625c3e8cb28a5f5290652cc2841cc69166618910892540ea949720de4e9472d527)
(br 131
(k 7 20 0x1532baa08c2a1a2e2aa95103793a5c429a7a2e2b097d1412e41f43793511f22c574b714136c9589a9335e45ca520de2821169f97725e57ca196315e5ec95a3e5449e94b51428c3b97b24e2145089b2562f4c304b81a4db2dc0fe4d46927c51a522bc998949861422886da1a1744a8bd1222e4195452965a824c969435051d)
(k 8 32 0x36c6189f17a12a3f8b70b70525332be66c3d95b2fa36d2f10a2dd6d12f52c45894aee5ed550a38fe27d230954fc4bd3b12f157555a514d17a4fcbcaea2669b842894aaa30d2b0c2abe8f86509d11f29c27c2f53328e5a49b0a757c47d7b1462445c85eac65f4b511f16aa8838a5ea7e274c78db1925549194b2e2475450b513b30c1f41f4448932f4cb8690bd30c116a0b5211230cad14515b26aa095f2a2435850939864a84486930a4285e8ad09397a4496a0d2434508910e65bc9b89316a28a3e26a55cc684348930c5a9850d213e948391742d4408971372524ec6da6a24c5c94b10a554a38ea16e14b2d432c7b0b527c4089312a5152927e4e824c49c8b47c3996f2ea554428630b7274a599206196e584b696f55d1d44c29a514a8a1a4dc4e97d2ea1d4318869028c93d))))))
(br 106
(br 134
(k 8 24 0x1c4970a71625782bcb895d2c51b202ca9352a24fc1d43e98127618125c579b612e6590b1846185909092e59826d9524436c258890470b23095615e4783784fdab12c8b02d075244c0ad22d22bc9f0b10c26549093b0a732c8f95215127ca784b0ea46c8c88b0d621c658a888f86309e8c89f1164d44892e13e618658691165384b90116247c9d8911b6448329662b28584b89f27622c2693313f32ca95fc5448f95905b2c41fd8113f26cb084d95e1b61848511f4842b22d9525188f845a7628c9a9070d22bcb9)
(br 128
(k 7 17 0x1231452ccb390729e47c99959091ab251cc49212e221c458ab4fc52c28427c9149c9f9232660628f84b06b1b451a6a27e1429a93d2762bc598b4ada0b451d450b21c8358918fe47c368af0e229ca793318c654d09472da5943695926653c9c96927a4d52f0c225e58889)
(k 8 28 0xe28993d28a9a8579252ee4ec9f8569424cc3a91f25e226a3923484b3827c8ca26494a793d1361bc8f93a2425384597209f1fc3a87115a21c8d93536c36c458ad07f4848587527a53c910ab22442c4a5211b652c4f91f27e4cd2b04f8a11fc0e50b14e548549611162bc36c9f0ea1643689b0e213e36c3a89b152908a727a2889a8aba5629e45ae210e2cccc92b242a489292b1b612927caf0af1a45093d2e2196a49621874ac1bca395925e938b6a364ecb194b12b27a2ad355440fe26cb897d2d263cbf95f0e2464db2961646194f11e27c27ca123e1b649d2f09d2bc2445084b0c21a48988f10e36d350b113e2849795227e2ac948db22417427cdb28e19c54a7611612eab94f2764bca394b42c2ac30c8b4cd07)))
(br 92
(k 7 18 0x48836c8b29c368889460e44b88f1421292ac7110b0c34443893f10a284478af15c1b68d90b18618c5389721c1165183a97b11158411e3a86927e28d3522693891a960e61c83a8a31c45789727c0c66d8c22a24d49991b11e29c4889711b47c57a1a13e4e8a9)
(br 101
(k 8 27 0x5795127e48cbfa1a4644450b14725e549621363d86f10e0732668691318642c4e8868d21bca58ab2dc3a82c4495132764bc3795e1d44353310e6d89592e09d36c2750b2921444b8c30ea93823c952264045087f0b218c3694515209686a6a0e6908559112cc4448b055a564b42c9190c65cca59212765fc9191312e4bcca84aa4e22c1a46f0f61d4438958ab891a8e898195274441fc88a662263784644aa1a49d2f36c2c455a160951a43a94b21a2c4c30af51529)
(br 162
(k 5 14 0x8f8579954349596e2266057d33a25636d650b741c27d292924bc9190b)
(br 84
(k 3 4 0x10d0822d873)
(br 72
(k 5 15 0x8889520222428a360fe4588fab227c27c8f0b2574444559614845890d)
(br 182
(k 7 23 0x12922617d05b4ecd68db2360db2dc8d9894b45f4af13f184b12d22b24a430b2a868519135940ea5ba42096a0e48c939134a48d94914623c5390b27647c4a5214d42545d20213a0ea388919624bc8593b23e5a42493d0b128c4b85915623c9f08593e1a4a10484b093d2dc8f8d22848b06114259885)
(k 8 28 0x9aa1a12e9995727649c6d1462b43c83a812c518fa0712bc48c9b20c4483189f47c28c872c45685194e0af0c56503f82d2fa594ae8872e2588452744350b11318427d350869628096e2142bc42d272840db11327cc09231a52948414b2924fcb98971a45452d4a4808851424585085b15e4848f07d46c27c27c2c4509230510da4d49f2aa5b88f13342c36ca70b70d229c999472ba524aa9811b690820cb10b427c454a422cab94329e57c918291072ca6d86d8a729e22c7f1292b422ca323e4ac999471d42091b4444a4b88592924849a90b14e4044b9590a122c888ba1b60b12dc2dc6d88b1a42464cd43564518444db49c85a5223c4a54908f11423c6d8ba16239894857ab222cb48a34344a52104b49188712e1ec4f8a71a5a91424043fa6a1594342e92126ade858a364a8061254af1a48589d09d22c3590108b1d42bd0d1461141a4c305f2c44f9560ea46c4b8ab1422144a90111b174b3))))))))))))))
(br 131
(br 109
(br 129
(br 92
(k 8 26 0x4d41614d4ab132274c08a30a732458a2a1a6b189aa9e1464d8a289148ca088a96a13a34d1111529e504588bd2464ed3902765d92f1c5152722945894f2822749191113229ca293e1224684f8b52b260826cd52a448c11e919472d2304ae9431524e4bb4dc18c2ec8f13529c4d85da2a4f429cbd13a90862c5f25e52ca389d0e626c4c816d1513a12c399a65dc9c96315d4ec5a9231524dc6094f31423e2f45194e22caf93f13e53c6a8c113d10e47c47ca725e5d89b1626249c95913231527)
(k 8 30 0x1aa1464793f2ba434a088315a11e5e92f0bb05da8a15324434cb511a53a324fc47d2f14d4844844e90d18a6a89792e1524789aad611907913a9095327a6049d89b0bb2ac9f8855145189e8a6a4225cb515a23c388a12a2ae8b88204bb29c508a918a5e823cc526414e5ac29cab106554a593727a2654512e8094a04d52127aa28951522ac484d52ecac8710c2284484ad14f40448c810d21d44c88d2824fc9690e28a1625aa2a25e274c90b52ba504c110d1928886993d11f12e27c539351511f4ac8951421594f4a889d25e1aa9a8a1294484539922429c97627a13a8f98213d204468d5192628b08914b44f4bd0608974f49b048976275110888a5544a093f25e26c8f89d2c527))
(br 105
(br 147
(br 151
(k 4 7 0x9914e53c484a5a9254c9185b)
(br 91
(k 7 22 0x11f0d25383b93a67c888a7a3a2d427428c8883e916539552d6b78b5afe13a4753f11f4f42e44393f2844fc3e93d0ee358a093d22447c53cb92c410e2f97614270870870a2a414a78891762d55f11f16a242508811462a42d89d2942de5386b13f17ca793d13c1a41149d23a15c3994b2be5dc5893d23e5452d)
(k 8 29 0x13f584a48911325a8a31121192d51108633a6cc4689113228ca49452e44b4a90ee29416a968530fa1dc549051122e54f1194f45085bc9d55c26c4f1910a508fa0ac89612aa4dc9c8a130e225532965fc54cad27a23e9a891887252a483489c98aaf870a2a089455110ae98a18a6aa5a1aa1d4215511421f45283aa3e384488952965fcaf9112d4204a99371aa8c847d532465048e88fa7a44494887484a705aa3e22aa484098a222af96210a2844487729253c274bb304204af88faba2928a88918a2864d8afa421dcb19371464d462d4b2ce4ac608ce27e2c43b91114a2443e97f0a557c538a913245497)))
(br 75
(k 4 14 0x610faa08a714a8e89115a1bc4d8b10bb5744c8e1)
(br 150
(k 7 23 0x908910b71764ac2f84921c284750f624c328629460b729d4509b94eb285484798a8f8c102ea023143a84098218a2a84394214f2146914f12c2dd1f0be2029092f0952444844a94e5588f95a1562dc508478fa3985b8950ca314559620ab3042a4a726c23e2a4459224843b8ad162284d514314e1f51508a90e1764a8b723e4bc1dcc515a2c529)
(k 8 26 0x1720b923c2ee5386f08f61c3e8b51568f88951429c2f8bb0b5524db8a4a9661c548732949f88f9772225b82ec8f58c2ecae861296ab8252a289d1261eca50ee2347f0a39724d84791121c2e4c120212f16517c9c8e10b912cbc85b0d216e3982e51121c06d2e51126c28d495644445b8770fa26c9c95529657c9e969232b192116a1492e42e4a4902102829292ca2c4b597309358c27499029d1f1765c896126384b50931c22d824c479724385a8e126d450fe8a82d46a95310651c9e87b1462249f88f5143e86f2021dc4d8c10d52e49117b15928c558ad1765a4b18b511f1aa1ec4487d12a4e4548ad2e22d4a8851136594808c55146092f2321fc8514209aa92214bb99f2225fc26c8f296284ab8772464dc8b1623149791f27206d23e5c8b10fe28c23d37246214488c392f2ec4854b2ae5389fa828e94f))))
(br 167
(k 1 0 0x0)
(br 156
(k 6 24 0x54438425d13304ac90511a47412e2ec27d2725e9488d16e384c09012921c22e51f484384a0a961829687091f0ee4745c96227e384468b123a1fcc51211c25188a8bb2a4478474c5152384a70c1324528bd)
(br 82
(k 1 0 0x0)
(br 142
(k 7 25 0x5bcc10851212ec5ccab24e4ec88a7e08727d7f0ee17650893b3e1bc8984490126c8b054cc122cc592747c47c8f04891625c5d91123e2ac478c52c44fcd50bb0888ab22620cbf89b16e5a48b4545895b23e1dc47972b585d92706f4fd4109515a2a42a4b90875245ed8f24225ca704593f25a6091f28c2ecbd)
(br 83
(k 6 28 0x3549f09f144308950ba1e4444813143a86323216a3f84291f2a43149b1262644685d9562763788306a9224b8939622dc24e489650ba4843687b0d2464448970fe4b44a99211e214499460de438e1)
(br 71
(k 4 12 0x47c27e13e9d9632964bc909723255d0ab21c4b92d)
(br 138
(k 8 31 0x17221c4b83308e2acbb20224c3f8950c515613e5c95120a49c5ba262345482e44b4c50f217c4683e88e172cb8a91aa2b44187306284728a1cca492d2ed6b10a4f8239262e6438b58951aa274418b116e4b87704185b21a1cc9f2e621c4ea3e2264a4a989fad65dca589312e55855ade12a2c42c4c11263f91610509f444b92ca1fc468971065184f89709f1452dc6912628c9b022d5d2e45589312e3165185152920a28c9b25e378990590870712e43e91f0d5214176938fe4f85d93a04393e2395a176548439122542265d89124c2269f89492e524bb91f23252cab043a522eccd95f28e2ac548ad12a5dca59652dc2443e8d529247cb10c11626284f86aa4e4a45b96512e24c990b91325189d86a89f1622dd2724255444919195252594851320872a29498a2e45189326c4fd710458c50bb2743a8931465ccb910626a4b8b70de33e4d8948fe2ad112d4648e1)
(k 6 23 0x55d2949c49ce115610e51855a6a52cb18948b92844b85d8b95245548d0b95cc6492d17a1c24994703f8fa17c3a8b913e0691f45ca5224e5aa2626a2ec648972440a149c70a523245e94926c2ed01))))))))))
(br 105
(br 114
(k 1 0 0x0)
(br 129
(br 87
(k 8 21 0x5d88c98625e868a2a2a4b45c89d119264184cd05ca8aa083fa221864348c8b113a248498d515d186a2a421624ad270b918a234514b112244445409d3528249c8c9011124c84d4a38852ec559110bb4fc9586a9322c4c31dc244568a513a2ac4c855ad65bc30d5b10626ca081b1261fc6f0a529c5a85a880a3e4649a89798a334468a524218a6a823cc34341741752121a1865291514e334bb0a28a547c8a899142434434cd4ac4d44e94d25e54c9689914a4652725429aa786f2d6334969272b24d4958b92422346a8b4a8229ca904652714713a8a8a5aa65886f05d9868889791f16a5c8958c310a554a589b23203a978b50de172bea1a162498618b94d417630c5a8a88f626c30d2b4545454107b124aa861a5a1262f89aa3216a939aa2220cc8089d11f49c9a85f27a544b68a91422e5210b908f30c8d13521a2243495512a514444993346d)
(br 63
(k 6 25 0x2ec5a812f484a7272564b89510e22545684b0f633545222528459111361643686913a2544c8a121c444528a73142ac57121354468931620fa4b941)
(br 83
(k 8 29 0x15610d594509590b521a59535294544908ea2a6628a2a2a1362b85a8a3a2a5890125a23e4bc9a98b25a15c80a4e17649c90a8216522a5c91a0c549c9906294a378bd8a295911a294a68b109e3648117b4040d86d2820acab96324e1733064bd352b2584ab96b08f49c51d412025d849c8f25e092bdade25ebf897a1a2c68f8294a98b10be176b78990da54493a8a60c5344396558c282939190be5fca2ad61763bb5624e54d9b0b988f27a54d1f1354542ed632f6c582f94712f1628a91921a4d83585894147c46848848ab255d350be9410ae25c46a3e1f82e4bb29e19c630a2a3e9089b05e23e37ab66185d88b15b1b25ad592ee10eb1893156454ab97f1361634b49aa8e48ca18b516252d11)
(br 67
(k 8 25 0xd513a2a412a454c3202284b59191522d4a0854a4e3644e856c9b2649191e16a49893982294588968a92725049b8b911122a9595d15928a55cb489129a5049c937151434bb1411324e8a52021352a68094d11a294668c11864e49ea4e3653f2ee09b30c1765884452d30c869454fc4c8a51212e4918b7926b185d9352ca5b4ac92b16226432a6684097218c364a113a2a42e5630b9264468619972c4aaa2a68c434a52462a293830d2115650c3d96f2ca2344c9bb2b24ac9e8b15052f0ab13629426a8a8c30c22d4bb1125a44c8932aa5044553905da5e5895727e4dc2e49ea462a65352712729a2a49f86f18254cac8992824bc2c4c336451c22cab1aa284a6941152264a292313a24d2d09b15b30d0101725daf6554c69652d22851516a2a44e92314a534939013354f)
(br 55
(k 6 27 0x20223e14510251d1529a16d3525e43433521232202a092314744419a62ab2234548889321523149f92f11a33490911294514909b20568d66184596a1ec2191f49c4b91e18a25c9d15930441893)
(br 76
(k 6 19 0x1862b68f9350fa31422cab1528a8d913a25e4b88092216a9b8444c312e1ecac92f13a334588b949c1dc9304f4ac23ca50cd48c2d4528a92fe5bc4e8930ee2c519)
(br 71
(k 8 28 0x628892ac5a85051f0e652c978751224dc9186b112274d509a9729090125a2a68c88f89d2a61768095910236462848a324bca792d2d693893a2214f4d48a91114f5ac4d8b52c61cc9399a0fa468b684dd214044dd3518a2e45ad4f075464528909b25040974d58f2de5041f94d22215caf8c554c5148b0c55645b49aa7e434404448558b9354628b513f29451d630a5234404a7a822826ca3e15a2d4ac8d518a2ac5291f4bc0d64456b15a4bc1d8430f647c5ca4e12120428a909192b4b294d1b22144d49112133480866a22564869391154fc4bc4bccfac661cb793f47c222b48911aa5588f8b9a6e4584884d59f4849509aa8a58c9c8d91121d49709e8da1843c8852c64e4488d93026aca111129e5144d4d51b247c4056325e4e52717d10215a6a85520253c8c95928a36455911272a086a8569162545589b19a514b52ecc314f28a18493)
(k 7 25 0x44422d212948c92d22a10a26cab0d64bc354952021d44489111a24244423e4bc178a10aa5649a94a4fc42852a1a444255150712acbb0ab24415c89095404c30a69412a6458ab0ea2349d08d2a41769395a2b24048a9273042222c62c697a2a29447c910ce1474550110d304c31835ac445270d9122295192c458c30c86a7e26a8f8930b135461))))))))
(br 134
(br 142
(k 5 14 0x508a09b52d62dc6687f42c6085da529f8a716b282bf92f0a0a7e5e4af)
(br 117
(k 7 31 0x26a51440959122254508a532a1fc4e94d2c65e4a994b11f4fcb592d2ba14e9c8909451525ac9a8951024fc4487f29e2829695321616e58852a9a9989699a26627e859864dc2942752d46428253829d412a65897d3044649690e0a525c58a5623e5781dd3510e464578a92b227490840a564b515)
(br 138
(br 162
(k 5 13 0x5886088f962618871592bc16a58926256a88578e248430c5113623e66885)
(k 8 26 0xa1051a7e4089f9732e44b5330c31365787f08b2d5290c33541331dd2d32a61cbe91913f5ccb487f5ac4a5210ac9864cd0b15952c4b485a5618f53c95ae21aa4ad1f153256af81fc519334a43e94b0c34ac5651f14f4b565030cb11725543f8a91365a4b29392baac8408af0fe949211822ac5aa5e051aa226cbea52564b88c10852042bd1f1bc1592c4908c130c5d0be95f30cb992f2721743792b23e3048d0e49392d22c2308b4b226182b26194225c5587d116a885191a0dab8861a660c25a4b895114e254369361e42ec538693045489995e1fc5c4538511521f4b50a115e2e4d502d45398642c54a9e354524b90d61fc3aada9a823c1564393314696830cbb2845489696e409650c096e284619491723482052d25c2842052917428c4dac618657840a3e0a14a4be8a92d4cd0589552a25249c90b10215d2bd290d50eeb9a9e4ac93))
(br 144
(k 7 24 0xa693f25e11a5c97914d25a284b88a5204354488a51422d47558c4487f13a2ac3782ac5da5e5dc3b98f116174b5866a7e1bc5b49d0a51fc5382eccd2bc30cb91aa9482251f29642cb9a8a48c5449316318619a5548f14e2745795f17224d1104485da3e274cd25652c8597d2d61f4498a72e248caf88d29a5b830563195284578b52ae444378ab2462dc4991f13a2a541)
(br 153
(k 8 24 0x20a14eb5896a524e48c92f09a9422ac30c3a8d52544689d14b2c4214c10b722c35460a0a16e23c5086d2a2694429852ea4d4488d516a29ab492f2965c8cfa46a782f89698254c45861a3e2dc1f84f11e52c4b87f13a4084884a8852ca444c3055986a894b25648ca5025c63d81304114b913a8f87929626c1625b95e5ac24c2451f29426ab4a5e0a52c41a4912c2305390a5524162274a8972918464a52d42d64acc324624c48ca090b256544b912a2743f85295e2d48505b9862d49aa5aa285d8284c32043484da224ac4a4a511114a8f8479714bc5b5530a506914a5b92f1024e823d292222745d92358c26e9491f0d22bc95850a2215e5287f25c25d0b051102a299a082a9a28a979392d28f957216284469ad32a5ac2e457a6a334334579362466a83793524626d412564b4a9)
(k 7 23 0xaf176071334b71225444a51128225e58963056c40a6a5d8b11355ecc6858af21dc9588fac619a215652221022ac5642056332a508cd09e16a3789705b0f6578aca3e23e2d4168cd28c2d52f4a45bc56d372c6116a197b256a898605a8a329e2f84f2a2142478a896222cc31521bc3b9232561fc4e8a795e4d8618578971022a4bb35418c278af13a52c5a8c11625aca091126e1dc918b715622ca70b10b70c326aa0a3e54491a8a14e4bc93))))))
(br 84
(br 144
(k 8 27 0x24e0a123e5d49a96e4689d3164dca28d912226c5d8579b72664d42682bd33334a51493ac1025ac3b88d1422bc30a9a1025597226a538aa93528a47c5695715e2ec16e4097226d4125a0ee14e7592601762e87311a1b285a829f86522a57c1424794e5b8911262b44d8538932825c8558a22826085d94a1566689f95e4bd1d0ab26a26c998bb10e3066c9372ae5245c96a23a0a147c4988d24626c4594e4b412a234a72ce2848f95e1ac5285da660bb23c4d92d2d44e8eb35416e24ea08771821ec4096b09a17249a8a234438b50b75544bd5d23a4dce1)
(br 149
(k 7 31 0x16e2468fa8a4dcb085b9561328aa3a2344489d1265740a149c918a3112535012b251c8a9052ae26c4990e4e46a9331332945689106c8a527245443a0a24c9a86ca3a5c85044396e4e44d93314a5884048ea5a6289a91d33422a5b811458a4e5249a8912fa54d051412e45051d1052946682e5052022ac8d191354af1411150ba4e42e54113693893aeeaf8498b72d42e52f0993ac47ce1)
(br 159
(k 8 34 0x2dd4111a28cc78812c6294418970d6564022a826c9632fa584528a0aba4d4a19532dc4294b18a304508a796293882a921274053912714a4585ba6e16296851505162214568ab26a4cc579321766a84d52d26c4d4eb19a3841aa5d82498a49c5150b172334b885581f97663ca188d13242c4d95319a2166294b4044057b0870952dcc10af18d08b1362ec608c515e2c44896d4052d21655c4bad6143176a28af12226c4588d2a6214528c51725ec509713641626c92d4e51d08f2d45052f0cd09c9711b2a796b4748592d25e16e10e6c92e16eae89b0b72e42ecd50871325a8a791f1b258866a6615941453cb11333542ecd913652c0d9084b7264a895e38515)
(br 164
(k 8 31 0x22a27a9e49c468ab23e25c2ed2f2722b4998af16715e6a86f0b388515e47c9393945450855976244a886126e4bc918d92ba534a09723ac53ca51c226417664d1f16221cbe91d20254491846a7282823c5c8858a28950d9234b786353ca1a3a0b942c313221ac5da4e11cbd82b68f97324e534b594b2865051d4b449d3312d26649c264d91765784c8a222a8288291f24e9c823e3e87329aa79052662bcb112711e9181b91f24e0ee5d8b11321ad5f1391452aa9394720a50cb593325a2ac358af1bc2d68e94a24e758e12dc4049693925e2ec538b10a224c5594d14a3545c96a14f474cd)
(k 8 23 0x3152d26659c414890af4bc4b8a728625ead8968b71d625a5da3223a59c9312728417629d1d14f2e4514af1463ac2044c9011822852714f4143ac8d12d2dc334c7a663851508e8e113255caf07b41449d0129628a9694d1264647704c827a028e8930ee3ac4b9532ae9b8a782d6a297b1364b51521c2dceb16a334a594d26e5e4a08a51c225e9995751c202bd8b528a1dca89331aa55c93a4629e29e2dc8291e474ab9330e6858498a797f2665d8c12a626622d2716a142244a69712821f4938b52e43546b12725c2dc891712947085b99a1722949685da4e334c50b70bb47411a8a97254c528b519a385a50c514a264a08c115e758474b72f65444c8bb1aa244758af1c2538528b924e16e8e8c119a202a88b542d1f)))))
(br 144
(br 64
(br 91
(k 8 25 0x6b0a519a5145d84b9b247828cd907e21c4587314d1a425d7119a28a49c66ae654c254eb0fa5e430c58d152aa3ad114fc554ba9454b44dca19531822e49f83085da7e939454d4129266294a5a7eb18889d62345189d2fe1fca10ad025c518a5364398bb22210c28c771694b53f30c58c7f14e52c29d7f08e48d1d0a11b25749695528a4f4948a728627475a8211e708709260be1b2284a496730c4d4619d61d61bd411272965752b2f60c34dc8a9450de1f46690113a2e4a592b1563ad3f17b1fc28a4486c9112ba235150d9174bd90112645852ca72c6918e157c60c4a4bb28628aad87d13a216a98a197217256d9b0a6986958ab08b14ebd87f13d2524d4529c230a112a2a821763345150b1912949583e9722745597b4fc504709634cd1f)
(br 71
(k 8 28 0x7f129335771454b48f93f0a2a3ecf88e92a1769382acb90f611c970b62663b8a49462a6888669361765086690e364448858a723a5286691a3ac2e4e10a119a0a3284168eb20247d1512e0da4685d8f21f42845506929c08a668972ee144338eb2c66043e94902a654ba91518414923e369750fa5d8612e42e466a8a24423e474ad0ee19c2a88d0f226c29c971426a85c8ea0f2174359270aa28c2ec6a8ad0c44884ba2a3223351f25422c468bb14e6c8518d90451161e44a95a0ad1d4b91012442e4d511c444e101d4970c49b8a125222ca391f27a1b2c185091214e488cd0d65298617238493)
(br 83
(k 8 27 0x30d27142444968931564f4e98bb34e58c3112d2243648892d126278aba3a1b228a44a6e56c2e5472960be918a28a4a1624c8e8ab29615637a5e0be25225a8e8a1ac625aa490b4bcc08124bb2ba5fc4594b2c6b986c8ee28e0f89eaae28650af626a7584bcc13842825c8e10c983592a55d450ea1766a86a8c214526a4a4ab94368cc7a4e0fa70870aa6618709261c24585d88b13a244a50bb122558a284aa5235460af6126384558911821f8eb47c34e6c86122a1b43a92d10e4445085d266504448c10ee3547f)
(k 8 31 0x1d61560bb58c3044a8751d64bcab1b24b87b17c1f81fa66222378570c21ac91825cab22412a6692220c2ac10e5c8ab0e69f927025cbb0ae1ac458be0f85d8ee186288eb0761f4378910c34049b11a2224e823a4b8be284759261861b24046f1162749188911a24ca317b018982519a711a1762e8732462244e89e0911725d9aa0be10b28e4b86191d0e45751f2d61d69981881b4fcd91222ac17c8f8ea1761f8618e623e2845746707620c2399a05325c6f13a1ac9188929425c7f0c1172708ad))))
(br 69
(br 143
(k 7 27 0x6196e348b92fa12e4d44e97f19a2d45ec8f2942942ecc317414a668b515a3045c89d2225fc750c32c60bb30c971ec12e618a5234295870b71fc54d330c11721fc5089d50430c5c9220b92c650d452e24442b99911a184a092929c4d4a693d29217c9487331667cc387f2f625c9993f2ae58ca98750ce42c4687b38429ca29432c62942e67092e1fc9309518619a528ad142304444b51222165388d172504ab0b922a4d4eb)
(br 112
(k 3 6 0x4fd1111e5fc99893)
(br 73
(k 5 16 0x14b0a529c3584711248c9589116a5dc378eb16e4cc39887)
(br 159
(k 8 26 0x23ca11291aa224a50a115ca9861826c438730ea5d94a2448a8772e44449d0bb2b42ecc1146136274529531465a8b985d986524508b516b444ab0c361c5145ad291aaa08be8184c32eca994530e358558c323421c1aa6194acb842c8f1272566cc4689d19a2e56b1822ac968871bc4e4668a51fc0fc554cd26a2e4d29152821fc37a6619923c5c89b15a1fceb0b522a49c6188a8c12829494908a4d41dd6d07e4742c2528f213a4688589d2e665cb928a17442c444b50ee454468b92e6254a284a88f12e1bc759411822e42b87f156a4899a023482b8bb1d60ae5c8cb93a1d6569550c32aa998b5364b7)
(k 8 24 0x13326a26c364a509d1a44cd2d23c4689718215c0c24748f0a691e6c93503a91e5eca592b24650c5aa22234a0894888a4e7596e1d64382b5490ae2342d89d10e67c5a9aa0eb23c439672a652c9594312e1cc4751118655858c6a94d2f654c8e92d23c23c33494a662ac1f9535dc4b85711a16c4392b28652c9387717c2022244e853136254918b50d228c8f1761865285a94e1d65588d10e15ca10d5176ab8474888ab3162244e8eb23c918d925a4ac439432ae37827a23cbb4742788913a4b423ccd0d21563a85d91112b27a85a4e2864ad151271bc335010ab3ac17cc11370972166a92b1121d41a549096294c30ab13a404608c323449c969151d665cb709b9763045a9113561dc3d92321629c2948d16e1bcd913508a94e8e87b2962d49590b2824444d8d51fd5f)))))
(br 108
(k 6 27 0x9480f250853a8a6c4cd8614a4af8711461dc49c8f0ea4b46085d30c438508a52344a54126e2b4328930732d44e8eb)
(br 150
(k 7 22 0x11d26616b14d0a14d48f2ec518398b623e3d83a91226c9598627ea08650a391f2ec378af2826a83996a07d2661eca68a71862442e98d2822846a9472ec8092b1125589f93a24c0ee4fc378369123543f89313a29d291822444a51d0fa504ad97f146a28eb)
(br 143
(k 7 26 0xaf1352ecad9aa2349c83491226a2e8a308d2dc3a893aa66189309487312228caf88f30ca51354cc2a64a4c332a5043e9335b42dce114530432842c379410f630d292d4252224289861843a844aa657cb486f0fe1945a9331c2668384ada9a084a395f2325a4ae97d33642c3a9530b524c9992f1221ec6a93a14a3544045a86114e6184b8ea4cc469561868a8eb)
(br 90
(k 5 16 0xaf0a48ab26a6048719a55c56c2dce119a49c619012bc3d97d14e1fc478708ba28529)
(k 8 26 0x1423544bc478ab8a728e354bb09a942558af9366183c91a142518e1079122528858b626a4048e8eb0fa2344396e0c08ea574b888d30c99a2a13c28c6f0539423f8474a15fc4487592613f2ae354a286f4a47093a11a30cc10c31822445285b19a4bc478b72b451c294790529864e4a70d52449186f0a11848a8870a52dc5584fd295043f8eb1390e646830d3f25e294454b71225fcaf87f2fa6685688d2461865b87f28a0de6a83a94a5fc978cd474124c111d24c4cce152452c51450d2915618c9f9390d54cca591d2eca992f0b6a6a2347594556c1aa3095308e3aca2a8e1865289993523a1f4a28ba1354a49988d454378438948a51cc5584522a1bc328eb22416e3552926a21c44a8216e2947f1332742dc930398910be0ee508792fa224c30bb2944e9530de2344994b1365384a4439412741997d0fe4742e93527e2949788d0e623c618a7384af)))))))
(br 149
(br 112
(k 1 1 0x127)
(br 117
(k 5 15 0x1112e49a92927e4bc408c51820de619410ee28c3f8af)
(br 92
(k 7 27 0x10b23e4fc2742749f88d1865249a8612dd5d2461869c887139222a086ccb120a214ab9451aa264528871362acdf9351492dc919975ac5a84b85b9b228c438b513c47c931d717727e5b9394cc0b73649a95d13326d6518a184c599f1265dd2909311a5acaf8d52825fc0d93527e42c2689fb662d49191109730c25d1d05e13a438750c20ec2dd2718a20c6f)
(br 69
(br 59
(k 6 18 0x939325b87f18212a5585f0b72521fc559621bc2ac870892746a89b92913a354518ab0fe5081fd8b2b41f4930c326c488c5)
(k 8 27 0x6691f2ba294628b50cd4cc4883985b92e4a4266528ad1aa28c558c51bcc39570b72a6a685704ba668595f26e2be534858a52f605c998be0d6439860bed98bd91f1062646a89d18a5745694526628c4892316a29439b3e0de4d8a2847c88986334298952dc2dc9d11d2225284e86f28c20d611450ae2389106b21c2f8c51364dc6aa4e13925c529330892dc4d9372960c32c45ba4e278b589714626c0fc5a8ad1463141d89b30c2c4618d618699855a3e03e19a10e4e85b132186568a316a939331b22ac448472dc30c2f8ad1363786356b16b49c6297b2725046c8991562d40fc4f2ae4b45653308715a3784b93623ab9b660d64889992711f0d54ccc3146cf899843a22474488c52953f0514c347c5288fa3a444949cf33e61cab84f136bb88e8c319a0dc2d8911325149989b0de24c518c516a3382b42593f0951f46c85dd33294b708e23a558930a517c4759f12226c7f))
(k 8 24 0x49c10658a8a1d44688126e42c2c4871aa1cc504ad1362442bc5598a2949185683f99a2945889147418a8e8913042be2b501055a2a26c528c129a588528de22a404368430de4388091510a8581b5151ac0ee558ea10a4546689120406d454b119a2843c817c811ac3a82f8c25b82c5451323345289110228c4d98a4dc514579aa6185b88718f2c44e8c519a13f4ccc108d4e4ca87f25e2949191f28255d2908a84501ccaf49d052822528588130c9b92d2021fc5689d1266c8608c508118426d1525e18a4545689903a2845b8d52bc1a45299315a264d91414b41a49d1261223f88599aae825251d1526a074249612bc2c47f0b121c6094125a5348589a88a962938cd246244b5)))))
(br 138
(k 7 20 0xc32522ac31e6182645b2dc4499a16e2ed0128a202628c78e63ac3144994b176156808eb1325789b02d97340496893136568264af0fa26c5096a23a30c54c9487315e228a99d62d45689b29c2843e8cd25c64cbe88b0a298625cb715a2844687f19a24c5a98205b0febd8a19d65a4a28348a12d42847590154c2f6a792923a41475a92438b991d0a2133285272da514568c118a3347588e926858e1)
(k 8 33 0x47c9b96f30626cbd857ad650c499532ca51c51529161464a5896a7e29a49cb0a665c4a084749395b2de52c9c87f25e22c8f94e25cc111d2d25ec3f88f0b61a4a593926628c5796e092146304bd88b1612525d95d30c409421273048d080a5a558404ad2641862bc913425c4a08a12664a48c9aa0a68d54cc912940999aa809050c21d49495d0b62345194116e265272d25948c8a50732850b0458a51563495727e4bc2d849cc50f24788912d2044387f12226c24ca312e524114af13214e609d61824dca28792722ac94933136264244a548c4a4e102651d252b088914a0a35848112231e8f83f9825c449ca128e0974a450a16384cd02ac690f64bc499455848591f1014cc1a4249425c4a08c1122384b5))))))))
(br 117
(br 97
(br 129
(k 8 34 0x551011e5272f660449d6f2d255cae941272594a2880a7a10116a93aea4ec2428096f10e56c99a5613517a9388e08f49c2f92b13527c4696510e4584698258c15549ca6a029688088094e628a293517223c628992c64b46a9412b6388b58458ab16a9a95b1aa5946291251c27cbb27e25e5785388f28a2145a8b91425344c8a52be22495a1a159292285272822e45697129a11c9e88d28e2bcb28bb1aa3155108f08f4b4538938a753c9f8a525651c579622da1b29393f16a4f49d96515e26a9689396224e95a22052a722c69b98f0f22145a9ab30625c938d51324cc2c51108d4d48f0c517c3b84ed5f2ec53cab2fe26e29e938a7b1e5386c89d94a4f88715b2bd19)
(br 134
(k 7 26 0x11c4cc5095b4dd4f0b62ac4186f24254ca18971415bc0c247a7e27ebf8a892157c4b49fa8e2324388c92111e164a70bb1452c44450b1b442c4b5112a24f81dc4c92d1429d858ae213b2c5590aa2344292145429c5d8b12bc27c968bb2f457c5651526a1552b)
(br 94
(k 8 31 0x294d92ba4d4519370ae5b4a994311610c9581ac6084f50b11c484d927c3da4e0974bca1935116a284f8909b23783d8aa1014bc611274444f488afe24e42d6f13553c3641696516a4f53f0b6a425782bc13c8d24e2843ba4227c609372ca53ca71112c429c2c4631830c693a5a07725c3c8992224ac9f88b182998859350d628c459590f62045289915625a508809110de15c418ce5bc284469371021ec558a34f42184d28e1dc5c93307d184710af885a5e4b8af2ec49cc5)
(br 87
(k 5 19 0xbb25656c979190bb0864bc958911324f48a8b54d42694305ba6ab789a8c213250d01162314a38a7)
(k 8 31 0x21c097a164794a4fc23c8d05191e8892d0a54d48a84448f25e364891432ec23c4b8889165b82dc51942368364a52e44444492d0814fcad08d08f1161ac388b928e2ec5b94a2b48a8890da5c44292d57c2e5410a51766a85189111636487484a786c80f22ed0b1824d43b8b996e35442a7e2d6938508b54f41ad450cc91105a9a91227aa99554a42dc594b9454454335294b41b2888bb22ad98938b922222c4385b12e2ac419af11c56ca296729e4ec4b9632a657c969274bc4d53911126a4fc4553d29a574a09391154b494a5612706b1dc6092d2ca2642ba6a56c5d8a122a808468cc84a5992e262c9588d0e25ccb595d5344a44712b56c5d889294a09111990ea429150a13549a92d4849f1623144b411e99947286354368b926e13e50877484a709d9452be4dca1a6a15c308752a24f4a991516a2b45393318a2c42691110a36519)))))
(br 93
(br 90
(k 6 19 0x10e9f827d294d48189b11f4bc9b88fa6621657ca593725e4048f0bd4342f4a713f2dc222b1a322326a89a91f1722dc8689f2a4898544d54544e8c5)
(br 83
(k 7 26 0x354279472964dc368792a22e4528c14d49e94929a14a2549b8871564e44486d0f22bc5090348427258c998af2be21618a42594a78af9364dcbd1592665444d485a42808909522ca17a9096e2422f5410ab1aa8a85043d97a42ca48732ca8884b85b9412865444889d1369692110e23e5296f15e4648a88f4342f4198d9232354a689b27c1562dc4f8a3254888550c21e42944fa422844495113a30529)
(br 62
(k 8 25 0x53c9082322c91e4bc8fa06524318a914a2bc4d49f20215e364518931622846089d2c6544bc8998b123d2904d49f2be4bca384b75cd58b94fc26a5154f2f4898999752f25c45451f29226a9491924224c528974444d49693926e4ec139472e224c3d91929a2c42ac8f43443824d1f2424342589711e10d2f45489f2044389aa2222425a439822e44e89a9aa17a6292950429e27d35292434578d945442c25c5e8af04b97a3041384f1363487f5ec49888a822f64d4948932765448991535423c570c60d55ec5e8af23224c318f60695eca50af1aa9f852890a6a28c948b94e42742046a92a2948a8a117228d4f1111aa24c870a52a4216484a09452964bc968a11365e89da2225e4d44da5214abc95113a44c4a4d51214645c91527c3346a8e64355d)
(k 7 23 0x12d2422822da9088f141204628c22825b84b9032ca4a86a94a12a2c452a7212a554a2a52030a429991f44425e4a46153c4849788f44c445190774542f419a9089709096e05523c6106125c3d92a23eb38b38a519c3343d94127e29503061354a8a66136608b91469a84a89713a2945c89111224c3d8b11825448c98f2fe4544cd1f12123d0d103282354909521aa2c49090e13a5789f))))
(br 91
(br 138
(k 5 19 0x4d4468450ba654be9593021fc5096525a1d48889913e43490881)
(br 140
(k 5 25 0x24c4f9392a650ca58a32762d4578972542350d1525445689d27a534888991b2484588a5)
(br 94
(k 8 33 0xb590b27e4597929a1b49e94b2ba0c206912a1fc8b404b884f94e0e49e8ad08b2e4508468da90822c9e94d2666343693949d4f099916b1851a5a11649885896a9e1269986f1e4ad890a8e10b4d49d9332e251cae87910224cc11332d61e44985f0fe4b8aa9522425789993f0fe6244989f29e51cac93b2164f422d1325a234d910126427caa880a6a2a49c8c115e4b54102a9b20aa538a91324cc5293912a4d5451415944842995928a4e4a593b26a17c5095f29e56ca386f1820e4518a915e1344ca1a13525a938939b26284049a89522cb5)
(k 7 32 0x4ccae88f26e564aa94527256cb292d1211552748584b48b13a5349c96328aa786450b30e4da525442554704ea229e845a0213ea484ec99a4e134c1096a668682249f504434b115f24c514ae82253f27c22c9091e184d91111823648696a24e484ad14226a42ca715e121444a38a12762bca78a096b29e2aca395d4fc484a72721844986d2b22c44c96526a5c833494a428989d92716a628a9))))
(br 85
(br 148
(k 6 28 0x8fa6a4448a88f25e21446853ca19471a4529111262142a89d1024a83345797d2da28c3aa6a1c4a69152a22143f89d1123047d28233e9983fa921842d44488d14a538a1132116588a389f3544b921)
(br 138
(k 3 3 0x25a126314d5)
(br 102
(k 4 11 0x2424349788d26a2d46093925a27262901)
(br 76
(k 1 1 0x135)
(br 98
(k 6 24 0x8184382951f0e254ca193f18b0b65c438a065442950122c464a90a742c2943d15d28c234c116a9a89796213f4b4bd2aa2329e896a9a17a4b541022cbd4fd13)
(k 8 44 0x4089f13914a1cc2c86f2b61dcab89307251c4b8408aa27c4691129c234951361365544a9114b451d530bd1c447cb129614e304a994d272554a389b216a7889052916204888b113650896aa20fa42d3f08b28c4889d1212a41022424b4a388fa66164a992e1bc4989c94253c4d87109b304bd13e2249f8a31221825486089f8ea5889d2a25750d08fa1a2344f8b12024389a84f88b2a2594438970aa2441f48d1472545084a9268f88f9125645294d2a64444e95e0bd47c909510e626c5188713a2445293f12e5689082951f2bc9f94f1629788589d15a22453945296544998a91365a8a092d29e2949c86f2a62744395116a27297a2611f4d497a321522d4858af1622444489d23217a998872a26a86b42356b2f43099706e2943889b15217a5792f27e44c589512e44f48f))))))
(k 8 30 0x1512862e42349f13644c548d28874d4434b50f65344ad1124229451ca08a0a3e28a5753929e2c447d592ca23e9d846a5e2ca968b692d14a8888f9212a627c97a6a07b13e4fc4d48b12a90959162594a08852aa44c5052b27625a97a020e25a89a88092a5e4485450615045889596a12ab289714e2148693624226c235352562d4978b14f4bd22a16a4a51912b1434b49788fa0254c47d0d11a4d4a89152324a499038a4226c5491312b2d48c9aa0875cc0a1aca544d785d30e234b189327a8c84722c9da065044ecbd08f926979470334a440c9d94710e518b9a7e2864d85752d44c1268f8d52c6534a99792b655ca894116a51c9f9131361ec5b1391264d4438a50ba4a45748b1122d458a562322f4a907b25629d4b12b16a25629cd5454c5)))))
(br 97
(br 129
(br 140
(br 87
(k 8 26 0xb58224588c11921f49717d2ac176bd96b11217c9e8ad3a64547751c2b25594f4cc2ecb192116a2b4ad8951844542c4ab1ec0e2999392c24549088729a5144682b0c658c2389722c51c5e8a51161e49a89123e324ad9633144cc238a2a8e2f63d823a9e14cad96354c5cc8fa4e156398b993366c08e9991f61c0892ac2388b24e8f9151bc0b125c8f0e653886837ab621ce99a331614c0597d0660bc0d93d0561eca296132e51ce18bb4ec12a2ad472ee5b4b896129e32445890a66564a99270715043793b1322d4d5)
(br 79
(k 7 21 0x47c2d52d08b2a22a28892d1026285153713b49c2d496a7a4281c4b50bb2444f09690a5041f0810bb544888f21412ed390bd276504518ce26a2449ba421122d449c9522254c9711109e8d69d84797614aa28458478fa8f8888790ea5d442895282409b20ce354aca2a05292d4dcbb0390c65e94111a26c3784f0e62b44c94e0894d44087315a1dc909390de1745589ba7a54c538aca3e144a88d924e234c1)
(br 71
(k 8 34 0x1bc9684887b2e21cc5d51132e17ca09b115a21c3a86f0924d4254990b11845ac590b5962cd82c94a1472f43788712e15c9993514a17c7d1270bd4b4891aa5a8088ce5742441bc4d96a25c30a2a122594a69412724444692d544224851452c69084c8c517a3c84089113611c4f52719f18a26e6a848b9e0ea5a85e8ce5444b49b88b2a25c4ac9152d65f4b113b49d5f0674442a2a2937316559330938ae2d49a9412e657ca69af37ec385145a8d525c4d55910e69ccf9b72824cca79870b549d1f0ad10e1d4558611021472d4b12b231411c9a87118a4883084b10a1e45a92a2d6938b5aa216225c4b4911565451163cbb0565350792f488976544468632761bca717932a26eae88117a2ba939b11474849989da8214a2226296b32a504a38b524e9e8cd94f59451d1514726e28ea096b26649ca889094aa289c888a764cca0b0a1335149c99b24e2345296b47cd9)
(k 8 28 0x5ad450b111258c6496b2ec3993305da3e1d49994e135156a289b0fc0b1146224378a551c468992d68f94126a26a9989b0ce146a788b43458cb515f2ae4cca788f859d7b2825ac3593351ca7a8a2f89a9333042be518d90f217cc389b2720f6a788b16a58ccdaa613623e4ba4e33e1393049688d1322c4568304ab1322c4be8b8a2acf9450f2484488370a713c16d630ab66c2c4b547c47cd908fa9e5146f0bb49c8708709998753ca38deb089e92d17a56ca09271561845a95322a22c998c515a53cd5053a2a1e45e8852d670ca39611164f4a889915a294628b10b63545a8bb2be3653b0c1b161ec9d9530d62ae538538de2b66293316266d37))))
(br 134
(br 154
(k 8 24 0x3f244a882ac911c42445099a16c1c5410872726084383f1bcbe8adabe13f5649708b27c284076489765046347c514a726e14532eb98d52a660caf92f14529e5596b0ce5bcbd93351c9d89b0cd1420e21ec3b8b510e29e22cac9332ac2d93713e5d84f91f15e3188881f8eaa8866c5b26c3625d92e176a289d9472d25448f8bd13211e1b44b9462aca294e968a28cd4ac254284bb2da0bb28421c91082668990cd184176668410c22645d0d20b64b8d504bae26482ec813045a82a97113f544d884d9821765a93353c1a4af0c11361544c8ab29c2254545429caa93725e4cca088f11625c579692564448d)
(k 7 19 0x15e25e4acb12422d44e411c56c5da8e4bd2d15625a5a84ba6627e88831e5da8e4cd2109792e9585d8d605b2ec5a91127c379362722442e6a294d24258c9691517226458aa22d51f088976294cd0325150bdac6a39512661bc23ca31564d92b0d547c4555f12133426c4a86d2562848f8b1122334518731024384f91a3a83046f0379468a9110be66c4f88f15e2c6908330d65ac5d8ab23e4dca7))
(br 136
(br 147
(k 7 19 0x26e2d65fc6692d1160a65d8471364f84ad374fc54d4f14916d2a2555372ce2d6b09530cd1bc1b2a9a7629e5bccd9461764fc9709726c2025d96f5ec8f09713c26e4ed2d28255ca98d294132a6c8669224848115126a5c8b09352822d62ecbd92b5bd3308f0bb68caf)
(k 8 33 0x538910ab334378b52ee2b64f8af0815344dca6ac612a2c44c84f0c64fcb595b1021bc3b8a751d2d2fa6294109ba5aa8826e5b4a88b130a9699f2ae6293f16a65cbd85b15e5f53b08f54c5c84dc2398a20455a5621c4b8a7827c628cd0aa234ae97b2ae4cc9f95328cbea7612c28c7b17a22cb5853cbd87707e21cbfa5a1242d8632ae26e4f93f2665f4bb14a0e6578176a3a9e5a4ab86b266558664bb2e41754eccf97b2e65bcc196b2ca2acb691514f2da325334b453d5714f2e41bcaf0bea76a989d91ac583152d1322f4808872d44dc809614ac4ba6a1375441464f8610b6264378910be11e5a85e8f21dc4dc870ca2de55832ac626a57a5a0da4085bc9b8993025dcb195927a9696d02f9566285b0de2045299a16a588972fa2345c9531c46bc5386b18a224588b90812ec428b52a251c4b92b0cd2ac9b04593e5b4a99732fa5bc438a728258ca78959726c89b84789f58d21))
(br 138
(br 154
(k 8 25 0x26c27caf85092e292b986f204b785d83199a478a98c111c182ac8ba0aa2be4d8732423483195a18225cc90334a1564489010c227c609561724c84f88f23428c2eccd31408b26c913545a8324c5112264af081182be8668b98154ab23ca32d622c23cb08519565d8c508f24423c6312f61c5ecb096b2b64f8b9aae2b626c96a7e0de5784d96a16123d3353c0c65d85d98a067205690625f4204a30891723085da4219f6650104d9763546909f18a4fcb506a9364b83195e176204555140665857330e1ec2ecab02acbb0d65b4adb1664855aa627cb797d0ab1bc25c9b18a242a289911a2bca706f0509722b480abe354c38af82d9224fcbe8951425d84c96a172608b486f2bc6489f94f21c2bca71b54b53b)
(k 7 21 0x25c4bc9696f13e29c438589023249b28a1621826495666c26c558de17b1594f52f29256d892e61594bca38c912eaf84fd5347c21d2b0b916a4ccac8568aa284a88870ae1844484f8c654c9591f15e6a8578b514616a57cb133608b2bc40895132558214489aa1a49c92b11a1149f0ab324324a70469aa3786a8b6628979452724cd21))
(br 144
(br 147
(k 8 22 0x9aa3e36454d4114608b19a478c114619d6f14e09a88e47840b3218cb18a51825445397626a03b2ed1f1465ec5a9332a63645e972266578b585791e5044591a15f4d4a095309e21c1bd0113e06c5bca70d64d85d9a30d619ca083c98710e27c6094120423c539362e4a8a5e1352eca88668bb22c54c5455f26c570a09761bcc90ddaf63984cc814ac2a29a8a514e5dc504bd11a4cc649534dc51406d51266202b59530ea266a484fa6e2cea68348af13e13c378854f42c65ccbb266504a9a3e4acd5)
(k 8 34 0x14a3340c6a28ab0bc8af95129a4bc712ba5ac12238972a28318c22a2b0955097156578adaae6843a89ba7a5d8a2b2a3362aa6a27a3543a8c12a22bead8a53163241f9412ae27cc19360a55155305284a9aa2acb58890d51c45a86a936335450ea2f464a0209f26d77052a024685ec9e96d13ea291f26e544d917b60429a354b79492c25cca8a8e244608cd05546095d25a524b08b52724f40a6a7aafa8ebd9364b85b2de5cc2399b0f65acbb12f54c5b48711655cad846a6e04da5e5d93e11a4e51f0d51725ac3587b2b62b45295319a4e4399373240f64695eb1812e4093d1b25454504d92e304a08af30e5ccb783329247ca8a5e2e451c8f86b2aa4689aa6e15c398ab29c2bc23cbb4cc26d2b))
(br 102
(k 1 1 0x13d)
(br 108
(k 5 18 0x4497a4dc2953d2de654c48872d624e54ca897526ea0893a9213d554811414ac4f54528e5c4b294d)
(br 96
(k 5 15 0x57c5e88d2662d4b498125a4e4588af4ec9589b16f2d24ccba8b529254cab)
(k 8 34 0x2a63545d0de57cb51225249b88117d26cc7971192594a88a511a12d0e610c2d4b791621cab99949c1a88d0ee132308cd9460da5384591f25c28c670915445448f95e2820c55152d56c514245272f629d5308b4dc60c3551f1974dcc595b2be25d2b1532c24b5394d4272a2a9a15e4ac9688d272a385acb515e514a68c911a4dca3ac62721454d4a4a4e29c4d53710226cb49475642bca092d1024e4a29592fa9e82b8354a292d14c3d88b0ee26ccf8354a88a5102af94526e359760ee5184f89e13e538870b51bc57a7626a30ea093b08a5c4649472b219c2d94d0ee29ca89370974b53312715e09149c21caf025d1f2046493b0b69681f2a25d85aa5654c9ba5e24e0b549c23e40a8a336518a294a0691953915b2bc5e4a7b161795152f13951c515331614ecaa8cd93b4dc47c999394aca8a6a32447d632e226a9e8f20755e4b893928e234af97314e11c3592b2d65dcac9812d25d42ed51147314ab)))))))))
(br 108
(br 94
(br 71
(k 8 27 0x15361c4a87b2764e42ed1f49c2989fac22c23495b2ca4f449d4504ba7e2bcb69375c48094711f46451409e5649baa69e95529a4e4808bb4cc474828bb4bc27e9ca2618a5052d1111270ce4bd4111622296899896a4e8c85d89725e2053711944c1c45bca993722680a7209f49c9ca7e1025289c9412e42c68c9272c256440a8aae88e93928a2c44052f27a22c99893a5a4154911111d2c24444194725e47cb2a7e404b89492ea22c8ca1627a0ae29c35b3224e238518860720989f86b56c3a81f4a325444c29442a16404ae93926e4589c9274641a45385d11127c8e84a8ea5d8458f617649caf02947558c889714cd21)
(k 8 30 0xae9210484bb276408c520a464969495142043394f29258d6113b20c2b8a2aa64e408129c969a109b5ac3a8a34842550105f46420496a3e03c5a9050a291325e25e939492aa4f48e95323206c2391f16a9090120a528409052021d44596b0be3285896711617c80ab20ae888a28a2a165249591f0ea54c8989f9722c6a184091a404b695951c194608a7202294889210fc2e4608bea429c828c5393622c195190ba1365c88d16a3792e0652ec8584ba4e5fc4c85d93b116204a329e4bd370938952161b43a8b90ce464aea6e2244682b8de54cbd8a52c626c4185c90b14a4b85c90b22c9f0aa919256b3897a8a0fc8f8978ea6fc4588c8ae4ec49c49ca728a2d49d8de146a789fa6e9985ad272fa5645651f07151c8e92d18a294af))
(br 144
(br 64
(br 102
(k 7 19 0xbb22a574c294d08a16e5c45089b1161a42a84513e5349791a1d4a284293f0d61452ec23b3228c39819d1d2246648f0670b458c458aa1eca507d14a2ed1104696328c2d87b106224a18731360bb222219372aa214af96f2862944d92e4a85188f13e57c8e8b74b451487)
(br 74
(k 6 19 0x49c2952912929ca085510a05529cc107d23e51826ca725a4fc468890f62143a84729a2946f14144c8882ba9394a2849b99525a54c3054114e119294a32224f85d90e23c29501)
(br 75
(k 8 31 0x1671f4ad87911654c958a716e51c4d94310aa2849d45654469371825844fd3d0471d450d5523e04b2bea18a28fa4a4b989f9430ce5282157d2849b8a98ca896aa8a99291d40ce515794045145c9492b658c3d8a711e0b69b92f61d1d0b989f1f55d08b0ea1e4c397526614a9f85d04d234aa861112a683a8db94a5544688511d60c654a12ea0beb1856d1d54c474ce937112b89010c122ca6ade252174448a524e8989e83529a2948988926e574aaa2210a5d49e8610f623c5394d2ba234a28b95046552d)
(k 8 23 0x852520752e49f08e1cc4193725a21610e9f87925a5083049f19c2ec4d94e51c07d27c4dca12ec3d8a750c8c85d93708e22a3985da8a174af91f11e5b88a8a32242845c84488f23e5191a25a4dd3304f90a05a6084725a5d447c1847510a51a8216e11228a5c93e47c2848d19923c6cd410691849987b22c116a289f0c25d49695d2662ec6cc5c8eaa68b088509b29c51a220cc96e02f6653f2ec4687311211a3388309b29c29c850a36cc4dd3315711c2148f13315409f1ad9928a067664a723e17919c4703d4442a85191e5752704f9765bc8f92923257423d0110a458538bb1eca5))))
(br 79
(k 8 26 0x1cc9588b12728c5d893a6e15c8582346090b6645d94d2724b4509cd08f11d1d08b2bc24e0e65343117626ca533a3348a8951122142b8c10e2a282ec5193f23a2e62d92b27a528730a7176aa9451271bc12a5d8a342c49c9b25a0bb041a162495b27a1442bc5191a4fc4d88f1160fa4294a4457d11145438842982047294b51110e22b85349f94a3a82bc5d94a22ca992b17d4fc6dc3d08d0d43886d26e4b42e65286d05a3495533a454294cd18211c3a96e9485a8b728a17488a820670ee26c4787530eb188d2566949b861d2911a5cc9b91d2221d5270a5654069294bb16a4ad751991cc5185291616ace8a48bea528a80fa5289b6dd4508d504b9)
(k 8 32 0x1ac4794a1248c88707308592e1743795311e1542bc392944a46110e1c49689390b2d4af9191364a8174b508a1dc3c8da0d20621366692a1b45a8ea0e6254850528578e64645d8491461c44d95f2161743a9161b49388712e4484d849c23d7d1164fc378752543889b27a51d2925a1b4438b72840d24aa821426081ec478870da26c389410f222c6092a174448b188894a2ee5188f1cc9e829410caf254af9712845b91a047a4e4b4a8a525145b88728e1744495f15c2862ed2928249c9fa2611e11e42c5d94a0e646a3a11d23c50c9514212a9495f25e9b85d8af8570f61bc3891d16b14aa292e21c55c8d0a5284519332e40f22bcaf89b294a7)))
(br 140
(k 1 0 0x0)
(br 83
(k 1 0 0x0)
(br 149
(br 79
(k 8 25 0x11a0a51823985712a11c5aa4e28428a224c1a4e5441ad3f2be314a305aca51822552716a554b297512754465d572ba1461cd0528a0d6ada6e20a4553913962c47c8a90b28a204664a2a3a444a897224e0e65aca0a3e1828a8b92b65d5531360b94544fc8114a444cb98b2a6504a899f29a1c45152d26e45861d2718a50ccb983332454179af3165849695e0970b74fd154a42c22b22454542ca194d27a12ead87125a102808a52a22168899715e16e9493931626d7b)
(k 8 30 0x49c2225352727647c229012f61bc730634a4a395e31425c378e242c2b8810f626c41442d291294453f12920a1dc6697f05c85ba529fa2a2de9c8898d61052dca893928242c94a3e2de2664b8cd2f644c8588e16eb9858850d45414949132825789995711a1dc62857b0e26c2b8b91025ec859135dc4553b12927a554b99412a244d1122c0d637a6e0e61bc11c8b28251c8589b0ae2aa4085c46f2dc0c4b904d8de3597326e518378af0ee1ac8fa3a101282459112c24ec8984ba4e4552d10b19c0b925c8b20a4dc529472a619c8097729a5049d9272a222a96abe17242c2294d0ee1450ae85894a2244c4693b23a4e4968451295353f08b1cc1d750c9747c9b86705292e5155108d23a4044c8b514aaf84a45292e5143b92d27247c5c9512be518b717c42d2f))
(br 87
(k 4 8 0x11a294a294d18a4145d877)
(br 138
(k 7 27 0xa9ab2408a14743a860972244469610458a312e1743c88911a3345a8990b24ecae9555f455553444b988f8b710e114348992221750511d0b42d49519923e524859615c4b28aca5e16e9c888a5a095444b58750f222c668b50fa2344449b0975645f4519722725082f96e29e2e45b89716a5b4c99452ae5ac4586b0b950cadb0e11a478b588f0a61acad9491bc2dc8310b12a234a49431362dc348850954145a97330529)
(k 8 31 0x15d12a234409692925e44a4a549c4195f26e2c28585aa3e30a4295916914d0b712240a5a47c5cd81169544b88c0a8257c4298a4bc1024a89396a2346086710a26e52ada23e6153d04a5273151d09d96a458478a6902475550c54e4ba84c95d0ba1d4508c12825849caca2160972dc8899d29e1bc2b89916328c4189b10e94885a6e22c6644893b2925c51d2b68285846a425440ac2176c09833229484aa3e2baa08a0ada5e4664c2aa212aa4816a7230ace9b30815545745d9821829ea4e5c433294a3a2c2524a19652aa4f468d7b076978b291656d7d01768e9023044186f16a2165186949c2145d129294305050bb4dcad88b51461493aa620a222634ae92916a5d4675450be23cbb17f2165189eb665945ac4d8de176514b286f4bc28a93a6e20c4748b11d56cb9))))))))
(br 102
(br 144
(br 93
(k 8 30 0x1c45b85110a21c2ad110c90970238961dc6486126621c9c91e5b8711564bc252348474442891d08b4dc5a88925423c252324954fc5704716a2ac38a8a27e23c9b11116e23c730971730b655497947266304b488b25a15c952be3184594a0be23c19c5babe1dc1363e84da5a2944285283e96e26d4311e49c3381d4951c41d45d25c12a4a42b48f6444d92f28a0f8224b74dc444439561cc8108f88b0a64b951115192578a30ee23c4fc0f8472a223c9b11f2aa2d4a388894a5b82d4b74dcbb8ab28a868514432664f4519572a21564596913615c3390d097081444998a10ab21c2850d4fc2855504a956af87342c094ac64fc579111124a88b2dc2bca510a27e5a8911421cc868ab25e55c1164fc4fcab2a23057d25e19919c3bae65a415688ac227e2b84fc491220788eabe27e398b708e28686a1616e478a884486914215c9788b10a0d252a521cc3587d2be318af8852224a48683326c9f)
(br 128
(k 7 22 0x1cc69254af1422b4268c90ea2d44cc4b94a4dc2552f0af2ac2044cc8b23c2251d10b11e544468449425c48e8af28c16e458ae11f2e255c9b947216545331acaf85bcc78c92ee0d64da9257c9b95707715c9790b25614a8fa4e24e1ac858cca3e26c5795125a2dc9f)
(k 8 23 0x8f84aa521824a48b25e4741568f9021923388f8e64347084592f1571352bc22d3f24e26c42839a8a1271a4b507315e52a5214a2d48f0b714532a5183994a554810a523e2bd510b74dc23e5ba1a13728a44d2951c05723e93a5256ca392d2864344d84d9921cc468aa8a312e4b51d28426a8f94716a50c27d2911f0d64fca38c92b621d5711a2dc399810c92bc2dd0d1363851522412a5589488708f9124f9460eeb98559164bc25c4f9420c91d4850b518418f5149a95b12a5446093e11628d3f16a1cca188fade24e3488515651c6b05f53f12a4f8a528e5cd1111f28a28cb08c12d25cc349552dc2aa9f9114350b16d096aae4bcc08ab11a295292ee29ab486495e5244351f08949c61c93a2a169225712224dd33)))
(br 138
(br 134
(k 7 21 0x146205350a10c625e21c9b2ec418608a329e2d848a3e0b491f28c8162410226cbb50c2869fabe11e308478d60a1182184a2a6a244ab0d254426c9916a03b83f11623c9f92a5d8608772243489916a544b70970875f4285732be514a88990ea8582e8990a12042ec9b2d24f81822aa6a2dcaf)
(br 149
(k 7 18 0x4fd612dc998671424bc578578e12ac2bc1904540427c8909384527c57a8a15e948a29291465bc979331568585b90b16a2bc5089120210c2b9112524b8b589711615c8592716f314339ab1460ea20462b2a12d27c50af61ac9790e25e2acc9)
(k 8 24 0x88902174b9855a3a04a358508da5e45685191a112628b50d22e60a3314ab2641dc4091f16a3a8a29221494755f1595542dc5a8c51369681324598a1563a88915a25209b5843990247ca2879216092be83ca3a57c6c4c911122c2dc451611d4bb08f12e2244c82128c25a2d91f12712e5197305b2b4c111108f2dc5a8a30b716c611c211e0aa40942089584b8828d614fca889116a2845cc28c8906931447a52252398ab0859021022f65a52d0492e63c97d272514488632ea2d8318e623c2388993f1112d4ab0ab5440b64a98212a3143481916a54448840942af9760471432dc4d9730c6235612fa4ec1a44b557102244c123e1047507512716c5148f15660cbd8972b61cd5327c11a30862a22264708c92bd35)))
(br 164
(k 6 26 0x4a49f04a4c10c28692707558427c912be23ea68bca3a2529f8d08724f52d12d1594345d10d192c09712a224e3489ba22145254b78ad26652852a72404bb11a13e54cac9112662d4b2873272534978af1564a52b)
(br 150
(br 128
(k 3 4 0x11111d23e938c9)
(br 149
(k 3 3 0x111133204c5)
(br 174
(k 6 26 0x434408ca8c115a44c459550ca2bc4295727e5945a8438d249d292f226a4445092f2864e4479692f21f43288527e2225a89127c4a51f27a57c4d4c52a20910fa23c26861434c92ec4fc99)
(k 8 30 0x518bb1226146ac2443c8391365d8632f26151104585a85a93e1ec319690ee26cbb0ba28c27c9911e888ad8e2244a28628a3474444ad00a35849f25e2d95906e5144749109a5d8992f222c811290ba1f45686911649cc10b993e508508b528a8f89483382f9461ccc111e3145a8518c21c4488a12253509487323e304a28ad11e4744c8c94d44495e0724a55112927e55c3a9692722846093b26e5144483495ea384ed3f027651ca353c978ab5ec1b8a105f25c4883f04523c4fd1f04b94711e5bc9b2e647c9bac622c4449f93e222a8976112a284a9112d44d49914516a254a88992bd0d27a29e4a4b48af2765544c87528a16a2dc4bc2f85b1565bc8893b09553c9b8408b723cbb0971bc2251f14f5442246495e1424ca1a31e628489292ea5a4aa8970ea224a2a9a56533))))
(k 8 31 0x4fc458793143495d28a25c9c9a102d4a795715eae85d8c2b0a525644e4c11c20bb11e21d292844747503c95729a5645186b3626649794331a0fa50c578970d25aa522442a2c39634dc5344dc815d4af850d375a45a4a8ada2baaa8205614744dc94aa62c26349b9295142844895115e144890bb23e5a4b084688942c489513041734d4a29374a53908126e0d2948ea060a3a9a8af2a2614aea7a4f90109b91f0aca3ea2851ac23149fa3a54415132e4fa6e4cca98832ba25d112722bd2b)))))
(br 138
(br 96
(br 134
(k 7 26 0x10e5d8a312210c4292f1561bc5089d8bb2bc4fc572be1624584d0c211a0ee5785196e22c4fc370ce4485b88542c4cc438d627657c3b8af29c29c57aee25c21c18c1dcb125c2545395e22c5cc4b8a720425d5f58c21c2c49715e4ac53ade15e2328f939256484978851195ccaaa8a13f28c9f)
(br 92
(k 6 20 0x176908939570de5f4b18a107217c40877039033204bb16a0ea5193e0814849708d1221f44292920a25c4d1990bb27cb294e18470933)
(br 144
(k 6 19 0x1561420ea27caf92a12a9a91911a2ac27c4088e0b55713f045902af86928ea4820553324998a488b0b71ac538ab26ab792f08d14e578ad92b2ee1d44696b25e51cb89631568f8e1)
(br 83
(k 5 11 0xa9897025c77204488872665d8398491021a52909f42c418ab)
(br 75
(k 7 17 0x1920b125485a8a2ac2786310a2ec1564488d1c22549f09f8e127c5709f0e147c8109f8ab4d4a89472c63252d07528428455c0d250a6a2349f0a34ac225711631dc5147092b2bc2552f1629484a97d10a2d4b29051c23244687315654c95aba0ea4ccb896511a51c21c58a522e6a989b11d2ecaf85daf242c22cab2c632549)
(k 8 28 0x26a0a2438a28c20e62e8514af584a48438c954c3e92a474708691292344ac9116a12b1cca10951d41cca28ae16e4a43984495e518958258a324e0cc1893315a244399732ec8f88d21619c348851124084695608902448f9763286f106585354140b61dd352045148508954c4d4671422b45a89a8810de51894840a7e58c8f88514249c8288caae1045a8911d428c8d094a7e58cab891040a7e4d88d0b718d1d03bb0e08b4fc831cc464ab1652e6514518a28a30d64bcb0a7e142938948755240e56342c28cab8671422144483988a2a25848f88d3069f8859222d428d294ac22493832a7e4ac3194923a1ccaf1c24f80e6578a363c858ab08b21cb1))))))
(br 90
(k 8 33 0x49c28a16e4a8411424c96d1221f5350735c4254c50af2ac5d855855a224e4a486d1765e53f0950e6b284d54542c2648f1722664d50d0479163a96302389542c5b90d4842bc22486a166a858890a6a8c84a90d0d225c5e4af28a16e21aa798712e514b99794fcb18b0a4e21a2de348d525e909194a42221aa449164bc4a89a8ea13c5b84a89a92b25e348a11aa4652913528c2543a88f26421a859624d84d5190474a42c50b0de1166a8c51641d4142349765c4af9692aa4e49e834b2a1642849912954426a34a920fabe894a422e62896d1221351763a8912225c88995615680894a8a10a26a9d8a13541d519088a7e1b43e8445351a44285d202628289012c64442e64ed3525e4644da4e354c195b54c23e6a92d12e1aa9f9132b65ec2190b1274452b1110c5132289460b71362e451a7e8684895e4f8e1)
(br 134
(k 7 18 0x4d92e12f244c92e62665b90b2421342448109b16c0ee58a5215e2441f4b725227c2e83e9025080c8ac89f992489454d42a28f89f11e4fc4d9652922fa3b9330c95a4b913b25a5cc579aa1922665b8979361021748f8af2869f8b8a6a1228c8b1891146b99451812e40ea5084758447c5caa22a8204a11813242850b242514589560b61424b96928a2442e8ab23248485)
(br 88
(k 1 0 0x0)
(br 100
(k 5 20 0x14210247c979732ee2249c8730d523caa96d226464a88b72529084715e0aa484ab)
(br 144
(k 7 19 0x27c972e44786a9350baaf92f23e0ea5185c8a316c354910b911e1c85c95609f3544716e2bc448145112be31624ecc9021029791f1731724787b15e0f226a34911254488731565091905ba3a4d49495714e5cc8f8af2222acad)
(k 8 27 0x42a5247c3c850a3a28c474b9204564910c64e42e9052a20da0da5c97305b2145189116123d1102d9111b4b708f98a5149c92d2c228c6a8b92ac1463684082b89f16cb988291e23e51840abe5a40cd8b0368fabe8204672e45784f8e65084a98a1022843c91211e29cab09509f314910c50d225cb28af0815854503a9422455101b44a9020da2548f12221d61316514a88ba04b4916d4b284d0626643eab26848c9292e25841c85d0f26a80daafac255c3b8af08e25c43879172514254690691542e4ab0ea3548b1331565146aa029a89489a853d35584d39050ca1cc9d850cb99c327642ca113f414579b131a555291464f88590a13e5594723e2c2998a8a8a2a26aa9213f4148089f9024a4ad)))))))
(br 93
(k 8 21 0x559022fa1d49531e5bcaf97133212e6644049510b09b27c4dc772044f44b49f51425c55ade0ab1743f12d13c5f52f474464a2a3e2521d54707523e2842d0812161746905ad5f55c999412de47c8688e10a578a291d0a712a4088595612e1687109f11c2acaf2f40bd25c4d9012664dc5f13f25a5244fd412e64cc632a246493840a3e27e43869042902b888f83927c57aea2521292e65853f2e257c1f88923e4a90d15e1a4b707512f27e5d48691f2264a9551562bc3499212a10227c8e85f1dc4583f25e5bc4742028e96d1160fc8f9292552d22607226e25d292260945587517211c6909126e5bc8f8b915a1f41d4952841a4af11f32427eb089f05f4dc978af05a47ca297a4cd35)
(k 8 22 0x4faae13e9a84712712942c709452ba8f94709710a408c921a1422d4950a112a2d54903986f1024dd270b619c64947156358458ee0774d47091d2aa19c9e87516a142859460951d41a44f9120b65089b08928caf8772dc27e1165189f25e94a5a11d23e434892c61dc2248126e28cbd16f25224ecf94725a58c1cd1f1922f4af92f28a2ad011490974fc2b86b26a25e8f84b8de5dd331290e62be4f8b5a3e0d6a992d0a326c42c51a8e1429783794325e19cbd16b2de9b8cc83993e5c88f96f4cc4cd0d0752665594e26a1c22ac4f9352924b4318b74a49e846a020d24585597a324af))))))
(br 91
(br 114
(br 142
(br 134
(k 4 7 0x498b12ca56427e6094f47c90939)
(br 160
(k 8 29 0x3e89914601849b2ec184af04a28d4511e4e4bd0815a4c6828c810e61888f8bd1024e44194912e20851b420e452d3d05d94623c128ea2d246854c6111658c9d92a11658845840946248478ab1fc2045c9422de09a9f94b2a417a9f95328a3144a8a28a32044fdc914e28aa583fb420c25893d24e6081d4bd2fa1fc3054b2722344c94512a2c46d07d14928a10c514ab08f4b49197a5f41c8954842045193f08b2641f42e48125c2e8908991d44785c87318a28c41811042578a991a1722964095228422cb10bd1fc2464ad6f23e2bc2e87f17a2c4468c293e10e5393f304d9)
(k 8 23 0xa711f09717617c2d8792f4468951262a43f8a327e408ac96108b2f4498a314e1a45793223e2bc9f8652c418aac8650e62e41889e9235c48c92d0c25249c9b213b61c498bd30422c5e857ac25e4ab0cd14b1b21fc938a912e254358a51813349f8a29363024549f8de2ed6b0c21f4609391c43045d8af1364ac398d928427eb8838a8a5f447cad89b14a2849e89d90249cb90fa0549029393b22a5949c99f5845c49699a145204499190da4f49f9391b267c610c5296264b105189b2e49a94524e61c3f88d12a24c5d96123257c1f54b30427a6088b2ad4f01b29592726a234a9ad65c44a91630521)))
(br 145
(k 5 14 0x2322b25e8a51425944994906f2e49991f276334968ab)
(br 134
(k 6 21 0x2665c99213b324999690e61ad1f2a25144586499a19a408a8941162968999410f21fc4b88b16a204969612a23a82c4c123447d4d08b2ec4cc9b23226652921)
(k 8 42 0x59d532b615e8f94327a1e44aa8a5a4b08a0aaa2748a8a0ada1d42ac3aa6a9086dc8151c4d42c24da4e57c8f88713a5a9511435c44695d18a594668bea9e22a968525270d24c8a792d07d49c8586b32456c5591528e9c82aa1f54113a585212a651cc49712ba5944c94f19a47d630af52c9985a89393d5049c92d2ba4cc4c96519a4d52b0a191a0bd5154113a282314498ad12a20c388d227c52c9e9392422048a9891825145e98b25a9380e25e8ab13e21c398ad1522743095e5a4518b52ec3655f2168c89a8a313a49c4d88b2e29d85949a92d2c28a8af0b92843348b14e4cc5d8d90cd304a089397a1729cab2145127504b915a2bc9a8ab0e64ccb68b531a5444a89d10e2342ecc925aa684c8c92c417a14e938b5266908a125653cac93511a594a88b1276334a5))))
(br 108
(br 94
(br 92
(k 7 23 0x53c4689fa0a60485858d0549c4ad61127444918931412464e54911132253c9c8932265955d09706522c8f88f0de4fc1a8551132e25bc4d99106a27c229232862343695d27a25c8e8a291f2ba4f4578caa0891a4e29499a4227213c5152124e1b4a7)
(br 71
(k 8 24 0x2220974b445a3a2962949e94704711d25c1f4bb29617c46a7e0d23685b4842aa88ab209b2ed4f14f13752d19088ac2514a99194ec13611d52d2122c5513f47c44425ca54cc28a4d8690de2b44c8a926629c52a4e10c25c7911d24c2d46290528e1548c96f23e53c3888d0f229c28a9f94a26423a1dc2a871132294318fa9386b1263f83e8458349764cd2118a18a8096512618a46845901474315110a526426ca2939414112348e20665a95e14a1d42a96127229cae93316a594a08404af53c5853b11f41549)
(k 8 35 0x4fc06126cb087f1524493d4842bd19126314a79052925743b8ca2b43c8a7132a288e88988e84dd212b6564a592b2c259cb29230b242caea8223a9c94f132328715141a9111130ca3a88cb0a0af514b511d0ca628a791d4147d14927e9d8145452160628e9052ca5649d91129e264a508989b4e49088e8ea1c43c8af1062a4528991452425a8a728c0bca828290b1821a43892d23252415ea093f484c281f44c96125aa296a20a8087518a2948883fa9e2346549c4fc1163162c629a82264a79395143a8a298a2d626c349952940b5485454f4ac89f89095e47c4c94f18a5649dae25845750111952cb29111955314503e8c10f242c9ba8a4ecc096d342414b8a325249f91f2464b480911242998938555272be48ca48b1a0a4d8aaaa617c256a086ac96936314349612324f43ca4ea2853d274cc49c2a90b2945041945d94b5143784594a234498a9146554938a72669089185fc8b2951f1271fc81)))
(br 144
(br 102
(k 8 28 0xb525213a27e9493708954c568b91952348b0812a46544508d25257c9b90b1bc2d58909b15a96822454b2ac08b69955c425252a3a11e47426d6128e2e58504cd552fa61c9b87713e4b52915a69436871172114c294b1522d55d04091a4745c95d0ca308948b544c47c5aa4e2aabc84fc4d8b595e528b913a27e8591f1462ec568b50a91c54505a83a93e18c368550ee26c4e88d4a47d0998b522c4d86f0c21b43892d1631f45684591a49c4e8b923a8884589988124e57c4745ca7e27ea588914b2a45dad61f4889471292d515)
(k 8 32 0xe64dc4a48124642cb795f28e4745c8a330e1944793f294568aa84b84729647caf89f26e15c4089b0c21c4478528af2e4204895145158722c2946f09f90b2949d08b11d204c11291022a85391a1821f457d271292bc4789f9292565849c927146574b914251d15045aba8989f85d0ca224aa832844cbb204ad88f2a6529390de4b450af214a2e49b91d4441f40ca5c9165488e8c129a2744d8ea0aa2b44e91f0a22a4938548ca0b90654fc154c15143782a94e27e4d8154918311f5270da27e1fc5d94d12e4b4751422748115e28a27e3e88f0da2845689d2525d49f075172469115041452ed2913a54c93826cbb27c5796a11e30533))
(br 149
(k 7 19 0x1360994052d16a3344dc578a52265bc49ccd444505391374145c4a905149f504a495122226c2bd3928e56c4994b2e4216939130fa4b4a996f2026089da5214b20a224408c5514a388d22227e8e90b13f44c4a4aaa760fa938a91292642e439929335150b290b0731bc5a45944da0a52caa9375648092d22c564a99372164a4cd0acb3661ca390125a504a689d2162049b9115dc08a8894a0af41480a4e17d33)
(br 169
(k 6 16 0x2c28a90108111517927a52cc399a24e9c94622a5786696a14547ca596b2164a49e93722d3f11d2826084a4bd96122c9b1011cc99919)
(k 8 34 0x28a828468968fa2768a9391328e88a9722724cc9392d2aa2d4a12a220aa08a0ac202a47d28a2b5412ec3793b11f145474832c24f414a5d8af27650cb2a5212c20c5288929e21c2e4a32aa858528bb4442ecc5021952358474b926e12c4397922c5849b08122266823aa095f11a5493b0d2624a3971106564a69650ea5844d8a51424f4568938de24e62852a22808415272c260cad8832e251c3793b1728988f8b920a1162fa9495d15a2c449c451294e420c4d8a3152284b915b2bc5f51f27c2346145427c948628a92261b4a08a51368e8af0ca4c80ba2a9894044b8af136574128352b22643a91511531444d3711d4a44a4a12ca0ea2249ba2223a26c4dc752c4282a28ad106264654b426c2ed2908f0514a4c09712721c4cd2de2528f8668a52c2a2852a0221c578652265a84554520299a7e2161025742086d1065645885d0ea4eca288922c5a9010af4b49b9820518fa4f8b916a30427d392264cc9d)))))
(br 102
(br 138
(br 134
(k 6 17 0x458cfa9e5144ec60947272a592b1512d453c5a8b6146b78a5ae22c24e4b48754cc4fd1f0b09024e4208b92a62d4a8b022664a46252d3240fa6087516a544a986952408a4c8c12bc4a521)
(br 144
(k 6 16 0x22c711494a45251d1293044e88895a252c084597211a448a90b515e5ad35101222408348b586927258ca495f28a45a3e222648e1)
(k 8 21 0x9f83f84ba520af584a31292e44a56b08f634b484ca8a1324a5530b630ab2888a3e4e40fa9493d27247ca296a216b893e25a136578469821a40ea264568c253c4091614b0694fc8127c858b49495c48f84cd4f12e28c4096914b49c4fc94af221c0f2bea162e5110a792a5e44399b18a2b42224a94542cc48892ec52c42c95093a224cc89ac25c4444ab23e104a28891522bcb51450b6939226564a292a558732a62e4710a58c154c5a94507d4a49688f1562ed514d42ac4cc6f29e2ecc91c21611c25485793e1243694b0a907f4d49d9532d244c9490b0e147c4a4b496149c2bd8d5ac1325494616111e444558b918a26a4a90226c1fc4d527156568af53c4d4559768e81c22656f16a578630ee11a4b8b59452225245aa4e57c2785f0c127c2bd4703f91f2a652c3b9492229390212d5acaf947216444649552969f84b4b528c54c3f84e95e594bf93f177514948a911a324858e14cd2b)))
(br 134
(k 7 27 0x25247c579892be51c0ae0d229e2f699aca4e985444c49212aa17428888a6a5448f94504aaca554a2812a6a6089989d2641a44a90223e5a8a908125247c608831364fa5a23e24222d292a22645289b2962ec8912d4e4654be949296444b8aa62528591d)
(br 144
(k 8 30 0x8d1722b4a589d0ca4b45d985015ebbb2a4dc3f8e10de4d49c84e93e0facd88faa628a85885a960fac2aba474950ea5549f889051455a3e11a94a6a1725246513a02ba938d24ac9b94327e94889246b98450bb4749509513a4dc9194b2162a85788961c5444d4951d411f5ac952966d48593d34a5e42e881604286a28b0a6a57c5854d16f4ac918a32965449ea5a12d28ab588123e4f5850b58fe08f15ab59012a2204bb13a42d55129112b8852d0b0fe8884e9353848b0550a6a222aa2249190b4a4950512a42bd7127a2229a89aa3e26e968aa9c29984045788921628a28abe9492c657d1f1c210b5751122ca887093a1c4554a984527e4dc5d94b13a3848890b23e9994a02b93e9495f25652cb788710628c4d8ab28e0d24a86127a5449995315e2944a50b0b623c09f22c3a8ab4a45188f14a57cb497d0c24451f08591638901152384b5)
(k 8 29 0x8e8c5088ac25d48f9591128594503c87f0ea2ea9b88f28626c5d95911f2741766547d36294a222228085da92222c6880ad61015ad450991354a4b527c314711c213e4a44e95d0c2554b79011690694d4a48de1f4c104ca2250c328c12762bc4e89a94d28ca48519725a4aa88fa8aa8829e2d49f4a53909ba3a58480a7a222998a482549d5744dd351062bc5c95528a1169e84051f4749ca561450bb2d4ab12e51c229690f228c1a45791e15c3f8c913f264409271272246091f0c126a224a789b1112ecb5822c3e8d616c254bb1fc2741fd4f124564408992c652c9ea8a1022ba80a9212a0d21e53512e5a4808a324e4f44055d2c61649191f28a524b5111176a893e5dc2642d280a4e24eae88096a9580d29a8791463244c97b08a4fcae9692b258c9d94526e2248f8c13024a9774cd2d0968b594522c1c87d2fa8095b2e25644c939053d274051f1c223e9a95d16a52ca894713a4cca9))))
(br 82
(k 1 0 0x0)
(br 134
(k 7 28 0x1531454549b9232564b48596b04eca79052d25044b9366094522247c968a917a17a4749492d29e4ec5889d2bd3f1155ec13553caf192a58a71352e44c811aa788b36a574a98b92bc3a94d2822d48890516226440858a8a1b44e84f0c13241294fc578b912a8a88b31e5bc465451561b4918bd26c4b8a911e99959)
(br 164
(k 8 29 0x23e53a42504649592d21267084da6623eba83a93e22a468af01f52949cb50af2c44850114217b1368e95528e52c4b88090e454ac95d16a384998af23e1c22bc9f2724a8455272024dcb288a9230faa28ca04fa8a9fa760a74844f95f162564bc92328e504398652662d4648af4b45145ad1d14b2bd35047c81474709562d62d69095d0aa1b499890a52384a08652e41724f92d2baa780811f441a3a2c41f4a74543686512a4dc998409332e4ae9411c2548408752f4c1)
(br 144
(k 8 31 0x9b89fa1626c4e92d31e5aca889f0e65551315e4048a8579734a42e6405132de4f43995113a454514af05d93f2021fcaf22a1ac2d89d0ee4ac8585112a23440a521122de3e9264582bc8b17a3785d84b48b2a61565e9635ac508932962044fd0b08163c4047302597642d5b1354f48aa3a1560ca2aca595327a5048a95e2ec2b89d0e61564d92d07f2055d0558fe28c4e87312627c4394e2525c857a6628a14e5c92d2ba252bb89508d2bc8a85796a0af4fd7101ab504894fd451265e8579762a63a82bd4558c4d53347c29c898af1364b4c90caa3e4f4499332a652caf894a3a48ce1304c0911)
(k 8 30 0x45962053cb59364aa7e2d43495f2665bc4b87f1424b45491f1452c4b194b0a991a11a828548952c4af0a9a962d44b8b124e58c3f98144cc10872642551104f4af24e52cb199f5acb39532721024fd4f07d28cca8952528e85583053510e25c5592a51c828a1266574859292ee594888ad1452c41a4b513a5d83984a4b50fe29657845a8a12a588a73042bc970c128c368588fa08a8e82d9020e2478948b10b625c50858a9e2d4bb1132745493e11647c3b93315e1164989a8621164084e95229cb91c20de5a43c86d0fe604898990d2384c9))))))))
(br 90
(br 114
(k 5 21 0x654d51314a908a129a594a897108f5045394f25e47c4e93b17221c5890d)
(br 102
(k 8 40 0x11d211214dc968d25242e5512061fc4d8411221224785ca8a2428690102e56149cb994b33262cc097717353cb18952b61acb28d92065d49b9691352521b25ca9a22a9e85453544c3651f2461221b21e4474b41d44543c8a112a5352723c4fc9a93610b4eca595129a4dd7104da7e5ccad93d28640c4794b216ae826a2391f2ba5cc8089520693a921421a47f09b8954b4731352521d50d0859350e621ca49725742f8510d64b442c5727a0fa2853712a26c2450d11e90a220a1434328908e65293e09707d2a29391529240c9193e1ac5190d15a2543f855112104308711222c84850b0871734543f86b0be4f855013e4a87553c18a225443f98a0d2308314952164841892f2263883a88a0ea47885929164bb83fa8a294ab)
(br 137
(k 6 19 0x242276484a395712a8a9232721b29386cace2024853f29a27ea0890a521a4364b11212941414849491525a6c8b12224b8c5)
(br 94
(k 6 20 0x589712c28c87927e4bc8f92140c8896f03494527e4b4295192de3649987b23e818790ce0fa88a4e0a52022848887940c7f14714a8684fa6e14a538ab)
(br 134
(k 4 11 0x1720b92a45587f14e5845894b4544b921)
(br 74
(k 5 20 0x9b2769f8932464649c8a11a4488510861e4a493e2a44e82451140c908ab)
(br 98
(k 5 14 0x12904d8b90349724a515156214b889d27d112ba514a08a9)
(br 164
(k 6 19 0x18913509147c999032428a8a508b1a4b894d2821845084d9620365450fe4bd272d61a44993527d2927200f29aa4e81921246504d52162ac948a940496911)
(k 8 26 0x2a46c84fa4e574509512962e429a5284a4a89992e24f9725d49b9410861944782e49e89309e29c348f225cb694140c3544d4b922c4ea421b24ed4f05c93d27c9d9190fe47c9487309e2c5111210b9354499352529989094f0ca1cc5487513b3549a8da24228a40c0b22da90973296c286d2ba252509551294f5270939b20fabd9652aa5744d945142504711032729d86c8fe4f94726a2a53f0472c62a49104d4ab9632d2554a189d25e1aa918aea829389e95d26a5c453a9e594498909270864fcb192f13a136a08a72caa2a064449c929152808ae8a92061ec9189326a4852d15612d23e28a206a79726245453b13b404949aa1aa5387f2e2594888544510ba6848c93936a26a949992c6604355610b940c5089aa425c43490b093a7e26c90a222ac4e89a91f17260481961232484b886aa5227485a8a4f8498d92c515)))))))))
(br 83
(br 114
(k 6 15 0x102282909721ec9a88595701023b8853048727c4b921474464af121294518908a284092f0be304492428e8af0ab094b486d1461028f97a06625c9b)
(br 129
(k 7 25 0x3144ec2229e9724bc4850115d2e2214aca32529652822a49c8548b94d42052d0a51d4091a42a287d14215ca0897276444812c24b49c8a913e5e811110a62a4e2a49f23c4643c93a2422f48f96f2ca404c11354544ec4f9114340d24b95e09d25e9091124613a2a8c518226a9c92d091a5eb79150b90b90cd592324ec1224ba1a1824b4889194dc2049b8fe6486088898a464ab)
(br 108
(k 8 35 0x2c64b41e97126625e0b596f474339952ba4642ea8a4544a891a9a23a888aea5224e5092d085304811791cc24eb9a3e0f243933282908d18ae12a17a429012ba4148885fc8f93d01aa46a68bd4849795f2ca444829710bc9274844a5372228e8214d297511690b6268cca826e948871163f89b33656ca193d2ca41488aba0fea5839a7261ca50bd15c2c290a324b46284da2a5649f07f0f6314349712824444f88b2724b44da9e29247814549043a3a584a395125a255212a426ea493325a21d3b11d2445744a8a8a5221c5495e05d48426ca51165949c8850aa4548285126625cb9)
(k 8 32 0x11e2449686d0c65443e89d1121a43a88713b22c11d484a089d2324a44391f25a6089a8a93543549b0724449f0b94dc4049497948c244a10409724b8c9266026c9f26a474a595f12e274489825bc3ea4213e4488f0a293e8f84da764b48884f9421025684f847cd52049185d0724148888f0aa5c826d1510e18c9b9232764b45689714209b23e4ec969826491111e1a44592a2423d80f84f9221e4c502449f07726c3e8870c68a90523e1ec5095293821c47c9092d12a8a9111421dcc38d52de8e86113a5742a9192665584ecc910a1aa8f8c10fe554a292125221c8c9372460ee8e91125a8685585f27a5e4a395d26647c4f97a0a917a90850a1a578a5))))
(br 62
(br 174
(br 114
(k 5 14 0x182584348613420e44e95118a23e649270a88b6978a891328296915)
(br 129
(k 7 22 0x9b86497b29a0b90e49f49c4d559081314b294f27218a50519023a42a3847d454bc3550d0579926082bc86992968938d54ec294d910d135484cd04a95657c27d271261545285290e25c6c9412328880e25c838922274d51352b2409492424cc969191b28a8579272022ac9b8c910214a6c95918215e968a12224ecbd)
(br 108
(k 7 34 0x17240894816c4bafa1a43187723252c40a4e2a4a395f26e1945c97122652975202444444cd25a4eca78c52b25948282945cc81105444c4852abe1722b84a91e4bca594126e194294c529e5bc4a545145405271291429688b2ca12ca39134fc485330828c1242a28629052721fd612d618c4a8930932bc44c3d9462725289f0a54dc2951f16f444bd04fcb94a4a49131822a515)
(k 8 33 0x19a204ab2722844da420139211a53513a544489011350c392a4fc1a8a31721c5292044544d10a4f84049a94f0e6274950fe23cc90c9216a49190c92424642694d28a2150d055a523140a24f9aa5244d50109f4348c95e1454a442c952ca564938558b92761cca79392ca9a98215f296564b885caa221c3f85b12e1542086d2025245189b0a22746089545410e609024e4a68a119249864a820348811464a8852a257c4d8ba9566149990d09f5942149104d90d25c57992154cd09f29644ca193b28e4fc99977282594b91268883149f41422a409522025e8a5))))
(br 160
(br 114
(k 5 18 0x26c12c408ab4749d89511d27c438931422e42e4408ab18a60823d1d15696951192274515650af1364750d)
(k 8 36 0x1132964bc5c9b728628a549ad30a1d4a88b130491830440a428c88f2b227ca793b048cd522652c9d91d252a290b49c26c90a9a2069988f92923a96857aca1368088591f2862a4ad947246544ba88f29e4ec4f9192ca4cc8094d5c42d68e92f24e47c4e8b113e4cca88592024e4a39c50e64a4a69652b29f88e90329aa4911123126534c293f0ba1d4b08810f617a5187325221c5c84d93e28a2264a96212aa489faca14549d0309f2ea40ca104f95928e44d4513f2c4579611725245090112a549b2040a8a26c8f9332ae5bc398951aa9086124e0f45088f13e1b42a94f2b2142808369722ea8e9114d42ea5e873142544a289f25224d050a295e444518772a221c474484af3049d85e91e17a4f89d4342bc4751115241497893ab251c5f5392523049998a09093a584808c12b2434b288525a2ad0309d2e45e93b11e44cc9))
(br 75
(k 7 23 0x22c7113e0e447ad6244474812a22743a89799a19a2a90509a9712025243b8895144890d1024744a9aa1425e80a6458c106e1dd6b1ca12cc592f23e23c5e8d542c4d83687720642cc90d9266394a50c917a3f822cd519a26c4787f25e36464899a0623a5e9491ca93913)
(br 53
(k 6 33 0x19a22a5091f0d21fc439030ca1244e88898a1b25291d0e23944dcbd03a99a8693e21460ad609221c3890d03e1cc4a95f10a3044e8be1b221cb10913543b9161ec648ab0ce44c9784f)
(br 130
(k 3 6 0xa52a45e9274cc27d35)
(br 144
(k 6 21 0x2bc3644d8bd2e61363f89d12627e3348c9351521dcb990e296578bb83893e478a583342c23c471452ac21c3b8bd3041732e51535421c55a3e4cc8b22651c51cc9)
(br 167
(br 114
(k 5 12 0x1161564a8579362a455d8113a102478a31391c4474a10a12944d551)
(br 129
(k 7 20 0x12a558b21fc5089d1362945dcc91523144d4c10874643046c9452c46fd2717a0b2454d5051115364558d50b95dc868bd0b28d92768891524623c239453342049b27c11c6c8550be51c204ab50c2b2544bfae6060a5a55a321b4be93f33e4e45c8354ab33e8a855b5e28e9981dc4e97f5cd010bd44467d8724e4ecaf)
(k 8 31 0x48a2a2724bcc50aa9a9012324a8852921fc448a10d52e44e95626c8e9270172098ab14624447a22b984d8a31350da6287120411c3fa92122868a28911741354b48a8ab2324888a8772e4388691423a82053553404898a4089b2c68a8af172594a694921a48c8c95112423c248f210d444850ab0ea9c842961474204d51110712048686d0f24e49193a4f8869131362745084724c5cc5595221a5885888b0475152ac8712a07f1dd390475fc348b90ea4cc939822942f68688f3241732164b5292a2404a29432ce52c9780cd3f4744755f1294dc918732324f9331610948b92ca26c9f09f5ccba94514a13e408c10ca12d3f0a921c4453713757c919192c4499b212d23cbd)))
(k 8 30 0x9a815951c9499a4a8811122753309f21a4dc9188f0fe464a29330ee1ec9114618a4d89310335408127d6b2525089996209d15e8682ac4784722ca58a5a762c4af93925e51d152e45286688f3241929998213e8e91304d41fd292323541fd1523a26a4d8470ee458950aab58b114a4e4648c12929385288105d2c4a90819155ac549491032c48c92923a6c8409ca1114b4508a523e204a592313311d4b4a28c1156142728d521ab59132f423a48cc11b233448c9f1652465fcb894921a9b8e50d926c87))))))))
(br 69
(br 174
(k 8 29 0x13e24c3144892129224c4e8949425345685c93613e6c86ca824084049f2328184d49f0b918c8187f0d611cb287711e1544e95515a24d111112bc4846290b2825149d86323226c939151b24a8818d909ba524d45583d09249c21c910f22e481a424644e84f98a5284d4409850f6949452025943b8ad25a2aca493313540c19a4f85592a49c4da42464a084092130413e5c8ad12a8a85c8c124c478a20873144d8851421dc5794929a364a09522327284a48593e21ca087f28a2544d8af1264644794d22a8685496f29a5048c92914225c9b94513a04898a9a97728260933096254b2939292444868a541418a4846c93327e47c9ea8a06912c6c91e2be409370a129444d052761568897a17109f2444d8514d4438629561723689d10a090a4e4cc4b8ab1590a25c92d4d44049510a2750313522a1fc8989d1a440c4e8ad13625c811015245e85ca825348584aa1a41448529127294d5)
(br 160
(k 8 32 0x474859492964fc50885a8a594a889d15247c8090511d4b4479391622f447489936232a79331194ec48d5914f4442bc4fc4a8af22625c9b0a296513e5f53f23e4dc9097a50c859330af0fe57ca79262268c85ca066c84f85ca0644ca7a6a0af4842bc3497a46491834a521048e87322626a5c85c9131422f481151272ac90522220296a4e0b9a4225c4387715a53c999590fe28482982354ab0af2ee27c438b90b9242a891116228410a9493329e4ec969822750d09f3140ab2bcbd0bd514e5)
(br 181
(br 102
(br 82
(k 6 16 0x4493527c5088110e2b44a8ab0a293e819651211421dc4aa16142868348a121a2bc2a8470ee1acb295913e1e44e92e2ca998e5)
(k 8 28 0x9d2421fc4d93e18ca484549394566cb38628d2156a88632de2b48fa6a48c808478ab09f2040c69a8ea59c438ad40c2224d8550e221cb793743426e889571b247ca284742c444772660691022ac4e8d927cb28650d62b43b88f0aa1c44d92e0ab27caf0b2a223140fe4f90213e2385508126c8683684fa421dc868ad1d4214d90b992e859334a4222868a2911484ac83f9565bc85aee26a2ac4e9772023142a865266554a289a8c528a364bb8ad2669487715e18427d6510ea689b8b39224f4809491362bc2e50b1b22141025c93715e594969012848f8908814a451523042a421dc5085cae65242a95643456a3a0c61ac3f8612ce1e44d94529a1942e4509020da348d90b940c2a8298ea21a4487109f21c9984486b0fe1824093329a194204850ea1c443a421dc568a20e22449985524621c9492a1511b4e5))
(br 114
(k 4 9 0x23ca782f4558a14749095e47c8a90d)
(br 108
(k 6 19 0x57a7e4f8bd2324444749b09f21c1124f92e48c12e42c8a94b06a53439937252a28b912a9084b8bd10e49852c5155f2e64dc21c7f24628a578a92669095923e2548c8bd29e4eca51110b929503)
(br 92
(k 7 27 0x818931422bc5f5291362745495129a564b294f11e4349d835449a3a5ccb495129e56427e57a6a26a868a12ca0be9493b1730d22749f090a8a4ed0302849f0ee9aa4e8a88196215e4853326e28a91890a3e4140cc34905266534b892926e48c3a98a44425ca5)
(k 8 27 0x1554a4b494d2a258c889232be2952150c3149188f2022845791120a474948bd49c27c9b15742c2ac5e9732be5a4b090b2a2594588d529a414ac8a522253d3f10347c25d4b07f4dc1aa204b698729625c82a4e4648891d32e2ae3053d2ca1568f9370af4a44a49b14b42d350af4cc1235fca89552ee6dc888772ae21c9f8d670cd796926650cc396515e9d830494a3a1544389715a0d226a1dcaf3541a415657a3a57c9991f11e9089394b2e647c478961aa2bc5113a13e4848109f10a1dc5793623e3a89fa0a1568885592a12e2ad030af09b3048f89322258a2a15f2de8e8af06915e2c4d508a9aa53caf9264dc9191123e23a55857a66242528bd5244550d)))))
(br 75
(k 4 8 0x59d032424440fccd21621a5c9a7)
(br 144
(k 2 2 0x23c204ab)
(br 94
(k 5 14 0x2222762ad0312757c8984d9ca48d4f14a0fe4093720a13e868c1)
(br 114
(k 2 2 0x8e8c5)
(br 67
(k 5 10 0x17c818cd26a19a2e4ab2461453649b13b35440d0d0ab9562b515)
(br 167
(k 8 35 0xa90d20622a9f98926e2069c83353509f22a26d1104b075445034b425a514a593e2ad2312367c2a28a95207f15e40d731732844d8ba18a40c1229a87f13652440d231154648689da3e3549484927c810814cc40c52c3342443f88f0ca1c4a288923e298794d41d8408be59ca487313626a54888a062526a866a4611c9f09d15414caf09d0812841b811ccd222488a962440c7712a9382e44741b4c517c174a10ab4a42e47513526c9f0ab1fc918470ee6082e44d9022bc1aa40c530ee4dc50ae61aa9191133e5882324550325248cd519a5684f8354af40c2bd730e619c27d132be48c9b87724c18a42ca59671265243f91925a4f89b2be48c3d8ad13f2a427e2049f13657c918a923244c569621944a9b20b9a4e2748896527657cb89231724f9351aa464bb89d8af24e6ed0321a1dca5)
(k 6 19 0x1031111aa11caf18b67c2e5052c64ec40c751034dc9186b10349c4d84796230411c5699f20a5242f926294444d9))))))))))
(br 79
(k 1 0 0x0)
(br 153
(k 8 27 0x8184a90318a2743b28a464a090b286558931622a423261caf2026a86b0e63169d963057a0693866936162608578b92526c84090326e51ca090b2ee58c9f8ab4840f624c5ca064d4969472165948291109e2c49f9291824345596325c5146c97a23e15209b2a4931621243a89d14225c8f19252c3989794a2ac20481a4230425c6499a0b29b24b9630aa4b48a8c10ae2744848f9921aa4884fccd2ac3554f1271d4398a296224e9d8931524a85284ba4e164628a918224c294771fc316558c90ea4643f8a11262c4a784b93f26c6a86d27612e818a91828684d4ab152434454b10a91b412e3b9922424989f9aa14725ca28450a207c2f89314a0cc4a94f27633454a06578578cd27e4148f93518a304544978890fe52cd514b4344646c8890fe4b42f9152c43a93b29e12e6484d9524dc6309daba4fc8191f2424dc558a12f453)
(k 7 19 0x2a44648085884b5212a4d50b13643251140c10e81a7609d4046a90b2524853f15629e3550d0429aa274a78ad15216c2a44e8892ac2ac952964ecaf08110d1562149d9271aa1dcaf1425e8908e631421a9d8af0ea1fc4b90525a4a4348bd28a60815f48493364578439623544a93521a8e821d1d27e15e5f49792325a4d5452324844e8c511e172649ca26e2042a9191822745c8870bd2a493911246314588d51924d513))))))))))))
(br 143
(br 91
(br 114
(k 8 33 0x2fa95865a9e5cc6054511e25c2c52d11548420d290692ec28c594a088316254ca6929292958a70ba194b91b211e6296327a49c5e8579694d492829d0d0c55f44b99b25a0b15a4949410d6959731b22f4929334740348cb504ae9321943c8952da8688d11e21a494ab93f2c649c9992d286574468a299223a9486f26a5348101c48f0a6868a93221454f0c24f420c99982668192578a71461ccad831176484608b515229e508648821942e89f066a8a176a79025444ec6491a129544a495f0f22a4518651424c895895a76658524c12be194b9a3a868bd1534d4938fa13a4545d91d0ea144308a0aca4b49e9211023646292725258c5e93546457419a9da9e98856cb948c5c45093b29e528ad)
(br 108
(br 94
(br 137
(k 7 23 0x14aa984b4a295e0e6314a2aae20a9f85a8fa2824c85789ca7e474a522454d5d0a92e4242928a9a6a234b896d20a474ac95704ba8a2e45589f9452a4af9013624dc8595913955d412d613155ca08c520a234ac91126a4949d88f2a24fcb1aba2642645a92515d0faa0a5ab984845286b3462255321651c9d9230ea564ca93f23a242a095a11a514ab9536142ae96a9e2a61068584484792e5d8d9b0a0e656851972172a78228732bd27)
(k 8 27 0x5149b8b90b920a53ca28612822ec988528b926e26e6950507a282a2a3a4846082d2a994a414a492126a5046088d2ba808a993728234a661314451904789702290520ca09164842f645abe2ceb595b4cc158a307628a5d84ba025ccaf0b488ea7e2e462d2b2924dc5049f94927a49559242998a08a0a7e1e88e97663453d5d16a544a2812e1dc9095e9995d15c514a7a3212e2ec2a98d2ba464a88a916a5155315326e504ae8d22661d46292528a465312ac2ec9f92b2824650b0a7857a0a20a222a79721d40b4a3a888e64dc9f8bb3225248c8a92ba1a4a51634c4908529534053316a5142d50b55c5141468594f06611439847ac612e4f93d29495852aa628a5c84051d1a453c5db321062a2a295e26e2a2a2a7629a574419212d64aca2a3220260a4e11e4dca78a92ba49c9a8ab4b411a5592726e27d39))
(br 84
(br 140
(k 4 10 0x23a9994524e8293925a54c98887)
(br 130
(k 7 25 0x2e853cae8cb2f2604a08fa5cc4488f21629d450958af514b19ad32e294858cb24a5458b19d28a9a89596f040933114a4a8a454b90d31332e4448ac94a5cca8ab615e3f8579452e65d895822a4e4e84588d12e0712bcae92508a524458810e6194d313a256658bb14a55857858ad2564a4afa0bb49d3713526e898448770fe29c2989710645487)
(k 8 28 0x5157127e898a713f504274bc8a131659cc09372fa574aca4a234b78d317210613f1a69a89d42d272a211a9c8b513523a528156668bb1a655c4f93b24e4dc5f5410772e45d45cade2dec2a6a4b422622541514634a28fa0425a8ad22a29d2112524e2e6668a12864c4bc9712b25045c93f2d253c9b8ad1414754d11d28a5449f8971564dccb8ad524242a0a564cc4746a429e9f95f1561ccbb10e29cb89312faa295d0224bb4b4d297d2ea624329332ba544b89314d427e9995e2662bc8993f0fa4c8ad13326a4684688e9491f4d30d325a5d4ae93b0a549c54d354ac26652a42133534524a39c529a1062287d2ba0d4988ad2fa48545334505390a729e514999212724ec9889915e624a399107d256af84cafa26a4acc896910e4fd71047932174a395615eae88ea2648d150b894a5aa0222a14f49ccb9732b64e499915494b1)))
(br 79
(br 156
(k 3 5 0xac87328211a9a937)
(br 144
(k 7 22 0x13d0b52be668b8afa304659990ad9726182b4a5514294a0a5221630cae94d14a4ec1694114e24ebf88f5cc574a091134c135204a528a2846093d2ec176a6a6226a1026185a91e8084d4618c113a6057915a574989411253343e8b92924a4b59454dc5045c97d11a1dc5d8892e64c42e94514a5781dc959714444d55328a8a92d0be94a5bd19)
(br 140
(k 5 14 0x93a3a24ea68972e220aa096b16a4d4459294ac8a937)
(br 148
(k 6 23 0x831dcd79864dc24e4fcc319a4c45c87d2b65ac5791d28254d7332e13256842d85524414a711602d42cb513f4f49292b)
(k 8 25 0x4d49fa0a0c1204528991051a63e8cd2a21028088095a21662a8a172538a293529e9e8b50bb0b91cc3691e28a404690cd15a2e4658af2864ec95a2228a42c6685798a284588b9182294a08b554c1723053513551531060a022bc7f0c31052e41f4ae8bb2bea293f09a93d54c8296b16a284515015f42645ca6215d414d49712c665cbc8a716a5acc2889262404beb221162ecaf91e0b9444b58b529223ccd095aa62bc5a8ad2922c45095717214280ad22d691a2a1274fc21693aa62b28e8b114211e5295b2921fc578b928a9289a9790fa4c4a089a96a304568af4b422226434c30c8112e58c8893f25a1f4404cd1015ad730c332c22460aa626a9ea4e1465c87332e14a569710b95253708292527657c4b4a29a693865afa4dc3350b0b63145c8ad069a4e3b8928cb54c4fc6b05ca0a314918e62225a88f14e22c9d)))))
(br 140
(k 5 15 0x22c61a4220a8e852851a423b85287a11e5d839aa24e4438630da45496927)
(br 144
(br 138
(k 5 13 0xad8ab08b5f4bb84ad112e44458924a4c49c94917d5c4c8945)
(k 8 25 0x1530a7514ae8a28bb33a1fc3a9712e68584fc5d9734d51301a53544d371733041cc859862664e8b990b2e429454d352564f4a693f24a66c998b52ee1466195e29a13f44d3514e30c9593327acc88986691a3089995f15d44c5ccc32fa1d44fcb19374942d4b9a9a4ac0e6b8a7615a30a2210b6c4ab89d0fa40442cc325629c9993d4c42a6899431134dc4457713a4f46192b2ae34c9993b0754a5410888b8aa60a222cc32944f4970cd5045047d0cb5bca485c5535344948f1632261cc5d8d32ea5dc44956156c28668ea14aa285292729c53465855a7a614a293a26a2ecc10a518544ca2a5228250c2e5252842943b8ae8ca514294891822ac5cd4116b2744d4751492ea9289a8a528425ca19728585284ea82284a493d2ae57c99a5626a5ac295332564dc4d49d94249c899492ba2750120409732e6a49b95d2c6335131734a4998a72049283496a08b26a89b0a4f4334ad15e51ca692b2625bd2d))
(k 7 24 0xa0905262234a78515052bc568b114520a5284baa6145414771452a6ab8998af153295110972223582bd530c35149d9460fe28c569932ae534308ab34c1dc558a491a25c1cc6b15a2942ac52a625c8a7969544304414ab11531255c98973246534a0951514888cb4fc474668af29e32d2d05ca626649d09d4e49490b))))))
(br 105
(br 138
(br 112
(k 1 0 0x0)
(br 144
(k 5 24 0x9d8cd24a4cc5a87d0d22e2af92b24e2a46089532aa98af972174c882e51112a3a8ab2324c4a290d)
(br 134
(k 6 22 0x28a4ccb123223c4487f25a2d43c86f0ba0a42a831e5891916a228254b116c1763682da6a1dc4f8972ca5097930c2c4618e60b157cb91492025743889dab22748115f266bd861ad2162918cd)
(k 8 25 0xc0a8a0ee9f962256515311452ec478db1312ac308a7aa2578a72f22de568959861312de57a6a13e2c4c10b120436c4c4a914e2928e95d26a30c589722d21b6266ae8a119629c9d1165245a53520a2042243b88123c4cd1d0cd48c334ab13320a5f43e8ae8559169588114e4949e97214e2ec5c9868888e8ad05895e15e4fc9908362c1756f09995e4788d0bb5ec53c370735a4248a7946548588d229c5a89c88f30c28a6194924e4fc888b107d1cc3496722c50cb79932ce15e30c4494f1469d847a7e304c197b13f56c9193e0fa266569b60bea8a618a90c34b43893f1b65a5530548a791e29c6d8992b2614b48794744a86192b284569020ab474a288f2f211aa4947246624be9652ce2243e8c316a6682765796916a4cca8a561a42c4db0ea2342d49fa222769c92d24622c4095327501))))
(br 144
(br 140
(k 4 12 0x26a25cae90d2821843689d26649c578c1)
(br 128
(k 6 15 0x7d19a614ba8a70a115a1841429aafa65cc292b19a5c42a84498532a2842052b08d2bcb89331824dc950a295aba90d30c4a4b5)
(k 8 28 0x18649c66b0a26aae8aea9a51ca9867262b984b91a71c548931451f43989d1732accd8949530c22a44e8ab12a1ccb50c2a5254cb687d15629cba8a913a1422d42d47311623c5e44b953116248ab0cb334574a915d274a509d4c57d09a92653452972145294618b94942041f48d2a62d44e8a95c42040d24aa522ac4e894972102d09490b95d455c9493b2344ed3d05d08f1d4b508d4954109d8d9a4e1443a93e2742d454c9f26a4a4c297d3345589e8ab0ab494b91250fa67c9994717258c3353713749c6192915652830ccd1354ec9997724e19a4a54d0fa0e44495d0cd1845d49d0cd194c290211215e5689d36c2ec4e8ad0bb2d46193b172334e144465457416a34a825443a98524a57c1cc528752a2469752929d86682994a29c4486698625d1109d27ea684449486b5ccb90ae94a33545145145574a097511aab82d4cd4cd0d)))
(br 150
(k 8 33 0x998c11350ea4ace29a50e226a4499a1cc3289a8cd2d430450b6a1413347d13554414661b0a266588bcaea12a2c4a495116a5649ba8a14534a5895e252918949455940952caa08af2be668a10b1574369852ea48c2bd3316a29c9d43453c61a4a21a334a90732ba2eca386b14e22c4186115a304548751026d94d2c62649892723a29e0ca1cc9b839837a1a22c810fa1642546106122427c510ba0359022744483521a255452925499a574508af02bc7d514348a324e204a98730924dc3a96223ab28a711d0d6274309511161a43a93213e12a4ea5223a574c1040a562c4c30534b12821fc288a7112184ae8c31f4ca84099a4a43a8aa0bca8a55cd89952664e4a895d2a65043092b0a21a4448fa4349487512930d35061a4e53cb18a919a5a88e83e88126e144a38695149a95d0be29c56875252264609b626a0caa28690e20fa4c9751422c43f87516a27c2b94d01ba564e92938501)
(br 153
(br 134
(k 7 21 0x2a457cc8951574ca86914f4942eca51824d4a48a6a720cb41461a8220a2bea79721769193709ca9a494a89712a6b48970658971726149191932a5885d09d2944e4790a52d49a8a090230427e608464952ec5388f172294c30448c36a537514404618b1272494bc8bc9652ea464b49012a41525d95e162328588da1525287547411d4ad4129e5d49a92516a194b295114a444614658bb322254cba7612a52523040a824488e9414dccd)
(k 8 36 0xa097249c36879023d3f24e2e46d95f2bc4993114e264264504549751628293a2b257d430b122c40a8a1452a4418b962c3a84053117620a589272b2a484e88d4e4151414a928a264458751029a84a8d230c9183a96a28a708a08b554c05f2e52b2821b45a87526a204558a7142614349492721f4a988292a6081bca929412b5145aa822827099a0514cd4fc3e9571861d4aca0262c1564a8558548d6a2849a0a5946d87f1422952b0da30454d310c127e5b4b194336e48cab9594d4304b92728e8708db4dc1826d8bb15d2bc368792a25249a8c34f4292c596f49424e6d8ab11e18c20a4949e941274a49712e42a66690225c9a92317613a9ba2225650458895a3a3042f86918654c9c9371114d519))
(br 140
(k 5 20 0x95152294a8953186958831821ac9b92911e1d45d8a727a4e48e8b5)
(br 109
(k 5 26 0x5145ca566149e88b12a29c448bb30650c348b11021d4948e126a2948e93727254c5a925)
(k 8 28 0x12950444951334508a52622528887d09f4dc4accb0e62565a88f1728585a96229c4445752b274a389f9111454d43e8651c22bc3988f1422e4538b113a3b9390cd0991164e4468a727c4acb526e5244e4c31c21e4889291390e1515350708cd2a66348888d2744093f1a42d4750a2a524fc4e8733043042a640a5657cb195726a8e89a8b55b5011372529e84a805661982a2889132172ae85314e32c2f87d04aaba578958c213e2544c8f22b428a9faa22048e8a7951112264bc9292625288f41427485a4a0994fc708b12ae4d4a69490e14e412b4149a95e29ca49634c426a4c44d5410ba5793929267cc68fa2344089a9491624acac9394744fd3709da7e13a9599a12b1f4539893022c4a48732a24c5531820cd5144a89d2ba4c48287342c2c48294615d14e82857a8a5c85750526e54c9c89d26a5286345326a475251012d4a9)))))))
(br 102
(br 144
(br 134
(k 7 24 0x1570348a09972a651d5726eca9392a2524608b94a425c40a22222928ab8a561414155cb59372de30ca39496549d98515e64915069192224b78c32a61dc8ab2611316a51ca894927256d5736a6142ed2522a24a5294613a176578890ba2e45489538a2d452a8a18128217c3596925a5ad6f4ac5445a8a52722242d529192454505452929f888957286694a88a524a61533)
(br 128
(k 7 26 0x60822ca48bb30c15e15ca4a5220495182186af8ab13aa695104592a6497b24e12a09522c5788d324a88c10e2274548a290230ac485557429429aa29862a464ada14ab48529511d49f8a9a6615d14a5ad735e4515370ca8a2a524a8a295e12a3293f1526a49593315a6152d061afa8a8b5)
(br 153
(k 5 15 0x27a6147084aa821462887313d2de55845a8627a9b92b1721412a288926224968a9)
(br 137
(br 86
(k 5 13 0x25a286a08a2aae2742753f13e286675271354c42e4af1431125282049d15d254cc87561454915)
(k 8 27 0x4dc58c4192a1c28a8a524a4a428a204498a92725a4b69a56a4618550ea254b59631410a1aa69fa6a27e9b84e97d1169383a96a102515151450e15052522455824a3254d5140812744a95d106a286f31a22ca88a90ba4d457a8229a3a8afad62facc8b505d902618dcad23724689c9c2445851252e41dc2bc4091129a294bc8a925a15c92857a7617655a7e27e9b8a2abe68415e9d90615654c4e97712669c9b883342cf83b9720da9484a4bb0fe14ad389d0532bccb8a29b72ba4a4b18ee2e4518835ec27c6541854515658c530af4b4b38459061dcaf858c9742c889472622725eca28bb16a13ead91128c2a2a296d34a56d3f12927257c88b320d614c4a8832d642c4685a8ea28a3b93108151c528a954c1b5371291025caae0952d6a997b153544b192927251cab89b9352a22d452aba27442cb930a0d88d2948a52be3245c8be93a0d2318a310b1ad450e12a4204225451822a45788f1724fc8349d73))
(k 8 31 0x305271ab5f4504bb14a1543384baa20ea14d5bccba821dc225850754f4514a913523452a7e15a68563045a5204925cc30ee24c5d86524a6484185db42558224c699532e4949e9812da545411163243a9631862d4514a52d6cd84f93529a4f4a19451020972f64c49d84a5275dc218a522c309060d62d43092512715c6708124c22c770515292ba93925262534ad94328e604499511fc204bb156b984a9270a918654492935176a28b5083294b1845877224a31731122d452963196544649851261dc4d4aeafa4f5691411274944fd452e44fc9d42c9b92d2be52457822c1965d902359b734226a2b89298613a478af0cb1b4204c288d1dc8a8529c23243882ac7f10241827477176664559372924a4be96d30a4d43f8c91f4274b91252822ec5792b0ca498a08ea12e2bc5585d95a204a49410722823a8651356949f84ed732744dca52562f2c291525458c938a4a6e2ac308e12d511)))))
(br 138
(k 8 28 0x98851a7e14622cab2de5b49e8b524a54436855a9207e23455a6a2be33a4f9722a62ac730952bc2662052b13a1b4a487924c22c7f08e85f49554ca889727a9a9760ab2be4a86524e5bc929592a220c5c89d0e61fc4b93d15a478a792b48d111825142d22ea22c8113a5945f4658a3186a78458e61165593f0fa958b511e48c70a020a489f54c4749527e48c5a9471325649aa5696826615e49c9d93f5acba94312727ebc840a8a326be9891c28e9230fa51c5a89d404a90c30ab2f2262938894d45c99516a4944d54f13a3851313f05159453d770995a42649f02b2ec579251866849c9910d23126494908130422c5954f2fa8089a9394cd0d)
(br 150
(br 158
(k 1 0 0x0)
(br 86
(k 6 33 0x6b4fc0a9272d65d4810ca1d4288693326e4ca88e9864c4b684fb12574b2a026844ac24e40a8a12a6495d292595412b2256c09511453845589916a4a45d935)
(br 128
(k 7 35 0x32c4f95b4fcc89313027446095f474dc92335a5acd09890fa30c4e99528e5742d2a28710ba5b45484e90d2da6c49c8c36143084e912534a88512ba5245bca2992a082508928e504b194d1521a5651450d44345505199249c998c11d423a2546195d2057504ccab1260c216c499460f24592a30414120c4a87d514a90c95948688e95e2a6aba5607f146204b6a1a5152904093e6284e9653841c4b5)
(k 8 32 0x4a4952665649c8618ea9a965065d3f1974cc5d8190626142542493a08a5783aaca1446b5390652d494a1a1691d4449531764e45d1b11a40fa2288697620c998510ba614579752ca1a46298249d4129a08126aa08ab2c64e49b96b2ca4a51d04c9654341544a8b52729f9520ee305491450754fcba8b52ae4e52b094a1a0a0a8a314ba9232ca8994729e524b595d27256494a7e4cc958b52c6c08408a913a1945a95d1840990e28684eaa6314a6a825252513507d26632c6188b0452bcae89596a21a2989f11225c62932282928bb29a304a496324ea881464cc9515e0923042687915e9a81548109f8de0969992ab489f8bb2662bc448fa27e2bc53d3330c255a102bc894d53908949428a1a09588a0e23a95304a57430a822749914f52426a594579a113230d5727e184a2a52544c91c215349531))))
(k 8 27 0xcd898ae62bc6093316a614568e111e11d1468584fd2930c42d4f0b64ec504cb1512643e8b9a622d4af93e29eb49390aeae62ea0ee4ec629690c52041e4b1a16b98af2a29a89a90626ad486283aa6ac284095a2a64a46505d8ad16a4a91e29e658a797215a4ea221762d49491123a8088989a8810ce1f4b483b42c6442044fd2928a474578ac95a4fae632c4a47708eae65e4ae9290d61d4d49512b22ec5691e14142ca891215a5c84b93a4e45cc2c8a34045145bc6094506256535095504a8888a9a202ae93913ac291610629e9a8ad52432a888e1132294b7845880aea29a2949d27e3048116a13f504a39572925744e8c90c94c4a78b5132534608cc9c2545450e14e43053510b2e52b08e93f2624fa7a12a03297d5043e8954fc25d49266144c495926aa28991492945c89d2261c29896d0cb534a893916a574a90cb040aa6282a293123a16c5c9592be4f90b26a2e64fca9a6e4f525))))
(br 82
(k 1 0 0x0)
(br 138
(br 96
(k 8 34 0x5884ccc30de6d49a86b33e29c3f8bb0c925cc488725a51cab97b0c34fd0d2c6186899311132ac4cc5398947451495ab212e3a9270a11135643a92113e594434af10130cb893b28a234730618ab1435ad1329e4ac9e86f26629ca491920449c9d055c7d44c6d89f2f62d4539330895bc95a4615f2664f59714e4acb90ab0359165c855a6a2c45bc9f0fe17c1563b85c9521fc5889f2bc4a84cc5d8573022acaf23a1ac8989d1b62e54514e065106a28970b60ca3b89a97629c588730ea28446986828e1)
(k 8 25 0x132619190619392ae514a795e4cc519628684cd0d57c4e9651b62a6275112462265588894731430c254254af4ac32d0d15f58c22c5d25a1963a93f2468082ae809860e6888971421d48692313a1c46d8899624f80e2a28a30e627d3535e15a8888896a2e25084cc8f2c42c49d0b525c8c88ea460af27ccb0afa02648514db1864cc9aa0a0aa314828a113a5581b4c316a19630cb115628a5789a95355c8c89a8ab4cd0d2ec43417d43457d453243e8ab0af274568b52ec16a889b617d3248688315630ccb0af4c48c88d4840cb414a9882a262841f4810892324395f09f27490823caf2c4bb2de4344c88d2a4708b9))
(br 140
(k 3 4 0x8109d8c92bd0d)
(br 112
(k 2 3 0x26e96929)
(br 92
(k 4 11 0x9e89394521ab992914e574579330ee09742d13)
(br 158
(k 3 5 0x173116514a9969)
(br 137
(k 8 27 0x9508b0228ee0fc4f8191421125e87515365cb697620c54c5d86b25c2eccb8be28a5ed390971544d4a988b28a39817a5d89d25220c7d192518224bb3262749c81f4bb1dc4189f1421cc695041560775cd45504af15358c2a44a97510658c9a93913e28454cbd09d1cc57825c952355d1350971762bc9530a28a869862d608a4dcd599b0d6284418a2a165ad4111a2f4544c902ecc32821945186192e20d7314542cb18a2aba1cd351b65352705048922c4689d2d6285a90b98351465e8b985f54cae89d0691b69489f1860bd25c9c9270b256c368a318636c4f8a10ba4ec2f95e254b5)
(k 7 21 0x10d044a1a12a435291572049988d10158cc313a28a328a097a216ba8858ea20228a448b68ea234648af0e657cb4894a6e2025144e8816ec2bc6526615e27c9b8810e6ae8bd1455352706187924ea289d2d65a4969334ac0ca448c92522824dc4f8a91421dc468bd29a4ac9fa4e5ac5044692920261963266d4886857a5242c0d29498629cb5093a022bd31))))))))))))
(br 87
(br 109
(br 83
(br 101
(k 1 1 0xd5)
(br 117
(k 6 20 0x8a0f21a4bd1261dc5689a9722642546f11d2340ee5ea1a23a4a4a08932222e49e88d0648c8568a521c8a8b113a34c5a8d5)
(k 8 28 0x4e8de2f486a0a15c2ed01173142294708915e45cc404378bb8514948c8a29594341bd3917359d031c22329d94706f55c41527324282274469922f493b0e25a2e68291e474275291733541415144ea0aaf8b995f11a26a198e12524741dd392e408f5cc286a29350334c48c9922325d8a290a24ed78a521a819291c290890a2220a4d49891908706222421c5d05513a649390a91013541fc8f116254470b99928188ca1a5d89311923470a2a1512621442289520a1742b96f2324d57314f24e5146f17a2a54d0912c4236378872d42348684448287d2e4a289506e1b48c88911b1e49490d14a15a6a9261fc4848695323a354949052ec19c1bc8d12c5145a91d2524548090522215c368690b519c5308d0f21f45d91e172414a30869252224545196a224c092924e4b42d46711a1b45496227424c3e93228a2c42495724212c9686d2521fc4489510a14c264a31dcd3)))
(br 147
(k 8 23 0x8981ccb11aa4748288b1c22a45181f4652564f45688927c51451505304468990c1325152522845e81a43049128a08ecd8379521168aa0a2c42451104749444c9d1322265a8870b68d84e93b26650c528b530e5144443b90514c518a90bb2b42ec950ce15c254d50b52c44689934c4ac6a93523a1054ad1527a141415452722a42752113d11c46d4f0bb44c274ad16a5c844846982444829961160f62665147704611cbb1320de11c3b9922d4224bd0471cc22cb90369aac38378ae05d9314146f0c94845c895274172af962112a184e905176176a18470912c4d303d8ce18c2b85f11621c399962be3242d4658b110e0de649aa0f65e8570cb274399431fd03)
(br 163
(br 90
(k 5 15 0x65a062f4949512ae4549f8eb0b107f2d28a8eb44c355730eb18c08e818630f62b49d8cb4645c8d3)
(k 8 25 0x890b644c1b43f85b24c3d8be17a3b881a42404988eb0852e457c648d50f6234988b113a16c8091323c2249889d2020cc219930c62c43d85b21a44cab98732c40c5d8af8898773ac3464987740c5487590e54c3aca311c14a2447f0913243048d2422743892b0611228c8959131463ac38943214549561560ee758a916c5042425591911a61c948a7a1a4ec899571353ac5e8ee0fe9fae61623048ca2a17a324488a927613aa7a0a08e26a3b97217a4149f84994622a2a4468533565ec519560cc5289113a2065c9012264ec64844cbb27662d1b0b64788182ba9e658fa03e88f40ca797628c3f8b11424ec1f49311a4a45290134c0af99344cb593b2ed1b27e28c9697b20a14a4d42f9151aa7593d1969280fa3f95b30e0fe808891262c45e8a90e250c32457c470ce2f847a6220a69a0616c438bc94f32c9d9572263ac99))
(br 171
(k 8 23 0x10a3acbd8bb14a57c54541132514234bc8b991b4042ecb110d57c4c933222274a68c90ae913304988ad13e2344e911266908ee116a185d8eb03091a899111922743f89921c4a49e93f2663542ed351263244ea0a12f26a474888459922b4770775444e8eb2863544ca2a1d6304a29050ab4d45897208d4842c5150c161c5695f29e1bc4c89d1d6548a68c929e474828b132c32c8a96a38425a4849a8e11dc948890fe4742ed1b0ce2026a88d13229446d051262d4d3)
(br 179
(br 90
(k 5 16 0x24c898910f21c45f0fa2264488729a274671965cc56903)
(k 8 36 0x1030a945440cd51032c4318731a61762f86f13e2340b11848a91e4a89914624451423cbb2f423ceb0bb274508ad0439aa4a48e9152221bc4f89911a3ac5e8c916234c8997208912a27c4386f28244c948eb1723398209d40c2f8eb15c4581629293327a1c4428ad1ec508a327613a1b4990f22445594d04fa32609352724a4528d503894110a21d03232414988c110d2628a838a5e13e9d88da6a076435331032949497626646ca690310e4a45288b1511a6388994044cc5ca564740fa589351154ec9c89924a2148e8d3234304bd13517a3544c8b90d540c8a96d23234ceb15116246c7596912a4d48c8894442ec354b48e23ac46a262322329892511a5ec9588ca0a4a44e846a024449d91326a648e11dc4144c5030ab53ccb0610ca1329594d13a1bc2ec8717a0ce4a83391253c3e88d99210e818184759132061bc6730423cad05b0ec34c758ae22c93))
(br 141
(k 6 22 0x15610353c4e8d526217680a8226495860a665ac9e898aa628a8282355f4ec4348a84c9aa0ab2ed4109d4149088d34c1ecd188711a4ac9093d444771052064cc9885f22a2944c91112619c6a8c91a68c8b507717a758a9)
(k 8 35 0x5149d97b29e21a9c91d3165acb9886a5a2b4454d514a4d48c85d9823242822be2e6a08fe5344689122abb8a7b4e2bec196b20a4f45689ea324d4a98afb2e25a6982c4d34c41b4198912d65649795f1312acc105148695953cbfba65aca09314cd031dc1243f84728a658a29775bc9480fe234978a92b650d0322a40450987276bb93326a4a4888d32de32d2113522a4b453cd50a64a4609312564849e97315a4ec8e9052229f822a5cc9086327621c7714a5ec9288b132234708a92325acad8930ae5bc588cb27ebb91e1762565cc4844ca1a0eea28ad29e28a9983b88e10a2f94d27a08d13a28c909452862a5032224f52510d475771261a640c649430be24d051825c8bd1032d420a47515132494649410de2e44e94f2f62ec304cb44c4ec304a189d15a294ac92b1324945a90e3545e8331a656c3795f26217ceb)))))))
(br 117
(br 129
(k 7 22 0x2c44a8a091a2244b9960f64c8ab06f1aa2ac449521aa4f8930ee125354c502ad2510625d2f21a4844c94a162538a098222c4346a8a52d45c82d48308b12a498a517628e6287f14f15c51cb194e2a451c504831162d4ae8ab2be25ca1a8a5e9190cbac629ce88a38932be6148c9251769088f09932c1c4b51121142945398a1dc2ec870a730535)
(br 140
(k 5 15 0x10d152454568772ce24c528c10aea1a588d32d635462921)
(br 98
(k 6 22 0x16353d3510e5dc5892f4044d56b30a13551ca715d5044d5150cb34a27452a560a940495a8a0834ad2903e8a725e4555d1524fc6a85d2522949aa362264d42d89d10e564bf92922a3552d16a2249e925)
(k 8 32 0xee0ad4455d25e504b28a90a95146a8aea622ce4d42a4d94943549a90e2fa57d3d1215dc1729a8a50aa1fc439431525649d92f28e5146a929262a885e9214e42829a888aba4e4a28cb1524c55713f4b43645d8cb47417a9e92529c1164444d53d2f51b12d2225883f9435242542f53510a4752b09f17a29c4a8931aa4e4a29252d4484a893515229c3b9471112ac4ad590b1524b292f1264746aa2a27e474c10498fa4d46588d093214b291511607d51c4b9622945a89593a1165080c695aba4d44e92a0fa5d8469124942f43f97711351c4e8a153c1470de5e8a65388f15111e244348991062344b8a724a5745091513a224770b12e50d12916227c4d4a524243451c1bc3b8834d44989730a564b28a50b1a6a458ad12129c4348507d4bcbd0a7474214b2a820c617a3896a23c51c2346f32c1ec4552b08b4d4594b114a2544d4a316a2ac994041968686f07f4d4a39210f62ac6a89314a254d3))))
(br 105
(br 129
(br 163
(k 8 26 0x11a4c4828b10a620c4c80f22d4479631b49f8951065e4318470ce1bc52996335450992a69386a8b10f656c404ab126274a98b508ea787707707b156294498cd1f4418b53142c44c84ca0a504b909916a49c2948f19a40462a3630611a9593125a5648a94116a214508970c258c3d95311218c58c990775e4528b10da12ead98623624249c6190120a2a579262564b194d07f11b2949d29c1628285d25a56c8a8c31964844845c8850962444e94f1622c6938a935430c8284e163484988cd112285350a294f0ce11c939aa2ac4491b2b63783e94a50c2749a94e24cbb)
(br 147
(k 8 29 0x14d14e30c4689929e2c5050ac976af830c5cc4f976a29690465345094926250c4689905f236529a1106a98a69790ae1845084b2d227429ea694a29c5889962c9c8355592f2534418ad1424c49c8a711a26458a8218a958494bb256574b906a9225153519a06a976aca5a26a3350102ea825a8176379a70ae1943992511e62c5cafa3344186911229c5a85388930e5e43988318623c5a94a9089a9052c624ac68dfaa62a6b4919089264255211211845dca71251452944f8538da29a9093a15d10a5044c8c62542e9352d469c53d6323ccb)
(k 8 27 0x3b897ab229e097174c3414418611961423383556749430d4d0c30fa4ac1b94f1121fc6284b996528224c3061905142ac8ee19c308cb12c1862844eab2a083b830c4b9aa2242f86703b9052a64648aafa1aa4e8852b632c4498a0ee9888306718a54c6189d10652ace27c6f0c50cb2948d01b49d25c990831324e4978912822565ec9793129e5042be61a1a3544c95b156ac89d196294b10bb2629a85d90513a13a454b11511844692126a5c811447ace2643e92610d0b113a3193d32c908529862b2236228c52c65349083625e0baac85614a32c908de2429a883031890a362744294a5d84c91b15c5a45896f61c13a4c52f06354ca195b0ae434b19212345c8a294f24ca709109321a20cb126a224568b90da5a82424692b25a2754d28254c3689f0fe30c5a8471324d4cd)))
(br 134
(k 8 22 0x909330cd252b38d50a92e48a88d0bb2c4378ce30c1fc9a834a221869088d13a1865889da2a1625dd591dc12130c7723a354a293505f294ac91506aa424f8a619a4acab9960ab9451dc95ab2334cb86726624c928cb4b44645888f0fa0ee5146697311e5d830d592424d45487d266334469112245652b1354742a51b0d52e420c931332424b48d86f1522344e8891264ac658c24b84f8339aa13e32c4896223c558c314a26a4a96a16a2c4042b0a23c3b28a53cc30a65ec37959126272454444b128a564379052253b0960c65d89094a12a658a9172274a7)
(br 92
(k 4 13 0x20c3e935414928772a24fc24cab1b249c9c921)
(br 140
(k 6 18 0x2561b24a898a2a0fa588932222665d86191e1868d8a7099a562448d8b112b1f4a08c32ba29c4556328a6295116a4e496921)
(br 84
(k 8 25 0x53ca48a7112534cb11e5045045da6a2ac1bc95a3620a498a1062a365148aa4a093415330988b12e25257d28251c8d88f0772ac9988d13225d3f062afa8e93919a1052645589d23a26a9f94d12622a62849a664e48d88d9c228e668a396280895882a6a2449f8d923a2626284fa824942c51b1054ccd08cd54c1aa8293309d1f44789895624c5386c9322828e855a4a176a48a119a2c49cab211b1221c5051622ec9582c5055141b89719a4749c94a1014d52d08d1aa454979530cd29521)
(br 83
(k 5 23 0x9d8ee2b42591d11e50c2998668c5d9592f62647089316a2c4528cb2a62828289d)
(br 101
(k 6 22 0x8281c44a85d19a244589320f66c93e19c30849d111014d427cd90ba3e92516a11a25c6f095a0a0cd571151b29c89aa664b427494901484274275052942c547)
(br 71
(k 5 21 0x5686c8b51262029d85b2a650470882a622029492d0b54842ec9725e335351a7474cb882ae62944851b)
(br 163
(k 6 26 0x1270959aa284569652f646c7710a4fc968ab22a3644489d08d3344ec8d91553c4ec9920a808931622945d8b5)
(br 79
(k 8 36 0xbb30c508892b61a501484588908d912744452a564f42c455c9d54c4442698a24292858c9da4265cd39773064bca19932de5eca792530256ca992b0ce5444c8b118a504428d94a4674a28d52021ec5688916215d1dc9d2528285d8928e148497050a422244c99a1014d44c8b147425c4142824e91112b3544293d24a2d49489da8a6286c96225c077415bb29e4f429963276364bb101474264cd49c4457b2b655d3f11124a5581ccbb92754c1dc335692741b8b388e1564b89aa8a1c22ad211261c226458837a0a524138932424450105a8b11261ec5f18a1532d43e8c324a56c978a302e1ec239062ad6f0b1132222668ce1422b44e9250ad1bc4c8933551500972ecd54d49f883256808890d2234354c51563344852916a3649285d1622948ea7224e65cbb89d156354a985d2425652d)
(k 7 22 0x20a186808b101bcc34145080c295a4e6a84493246cd385da423844d4cd09d2c477048a0a5285a84720a4982ec9f8c529a1fc399a74d42e88aa0a4a4ab89d101484588a5126c383646f0ab20a2346692b15a9a8a516211c9709385f482915564774ac4987099a2429d83190519c96895a5256c4151d08098127e45482afa8d879176295770ac9864ec528d922a484ad85b1c219c498a115326a668b513a2c48308da0a4552f)))))))))))
(br 101
(br 114
(k 6 17 0xc92650d10d294b5862a6a26a969291292fa8993111321a28448a4a12e44c8914514a9e832852a2690823c5394f33655c3f9926bc9d86f0e627686a2a0a54648a8551b2224948b524a4c4831451224cc609312824551d)
(br 129
(br 147
(k 8 28 0x478828c60fa22cc094f3b66acc588d0f25ac4a8570288850da244630f627a2b823a5a0bc2941f4b10cc2952115940413ab5a8e2029a91e0cd8f6138c929e5d86049a88b1ed2b05722453c4488b31230c574a995914a2746527c5ac2388f1fc1aa24a3183e93e534331921fcb192b19d5f05149092d272524a694107b66c9a889316139d7186af84e8ce1fca39bb6bc5384acc90b114c870828723982888910a4846486492114a4e89f14128a0e4a38c526619c3e86111928e1857d26a234968b524210e2a8c9194225011054f46244688b13e57c99a560952944589599227c23ade1fc8305493a07228e548aca024c86911a1126194d09e1124a88b26a2b24f8999761742665489524a5284c94e13a9e84acd532497)
(k 8 32 0x2b9522344298d1455e4a68c0af6304185211222d42c456d452425ec8cabe09515cc51692b2c381fc956bc514868c62ec356af93a30e465630239561bd3111920c2441bc1f4c18c913a20c7f21aa38a3b0e29e248a09194845653303ea8e23c6d08d4946714506f19cb191222c4f84a82393161c59c9a9562244e8559932ce23c45a8a28a50c9a828a8e4190e11920c4488d2c654ca78571760ce11ca297f2a658c199aa1fc4586e34e4345298711e5382a4ab0de2241fc4393227c21ca533421ca394f121514538ab1aa27d3d0494a92622d4489210f24fd450de4045388712a30c4f94329a1863484a8a92342022454509d4c4a50a74d42ac44b0e2865d8275453243464e92b11920c9285f0fa5b4db963122284b398726a2343289527a6a858c8965c97))
(br 108
(k 8 32 0x9908c8b194a5c4a395954c43931111264a097d2422ec9530e57c9f84ad1127c4fc9084a99a564ab8ac89a294a0888a66544ab00dea98e64a89f18c4ac5d97151430c4452b2424646d09389f444a394514e22cb12724b44d49090528a9482486710e29c8c93925a49c318650da1cca2a3a12920a55c54d1527e57c3054525a4c4414a5254d48b113a898908618618ca0a453c9929a25c3395914e889311222843087d1162c48f06511e53c4ea0213e13e9589592aa489a8ac9471332ac524a514e8288294f256af89591228a98893a4a22a24aa9a26202234a4a7226a454ac94d2a696880a7e2e21f4929410c22c4a98b5a5629ca4a3a1051629593a15690849d350a54e4908a724a2749f8b15f42c51910527ca9)
(k 8 23 0xa28a09694d4a390d10d13e304112434bb2a42ed4f14f12e6a8832de2ad1511525421a8aa6622a4048992728a4a44c8d51929684a5014ac8885884a89aa1a9588891221a96858a262aca68691aa4a4529412be5a8a684f8909864545494710e4493125a1134d51d093a266249888753c4549d12d574999490e10d21129092d4048689490d13a24e9aa2211a504998972a62749a9312725349086289f27e8892714a28e449294accd08a8b518625c5391114a2748ea1a8c888845a429e844c9587314e6086195623cb48633165f4369491aa27505))))
(br 93
(br 114
(k 6 25 0x13950ca293b2a228a939492624f49694d0d21411c493a524d4434c113e192588a92be4946284791314e5e89aa3a27649c9aa4213b06f54c9087b11623cae93532515)
(br 129
(br 83
(k 8 26 0x2f48691920a1a44883793a21ac381b491314274628720de288248ba30e4145e93124e07c34a6a0c51dc288a12425283d95225419230c3e9220de2494308a504348671522b45e8950f61fc63029a4e17a10a2943e8922824e97351c485770c34bc2754309d4144355909d4c49717722c03fa365e91904e144249590ba294890aa3144898713a1dc46cc31522541fc6490d08a504c38690a51dc3387d1522f44a8c622c3b02489d0ba1ecc921c0d26185d33620ad39870c22844889d1162a44391e2821dcb9)
(br 59
(br 185
(k 8 29 0x951721aa4344e8cd2942ce8c9921aa9a84bb2e28e69d870c95dc06f5149f9776ec9891927257c9e93549c30ca39254bc25c355191422b4478950951c40fa821222a24e4cb9872f6114369352324b4bb9273546088901aa3794d27e5dd4f08ab392711251c3e93a2548d8b911e62849cd519222c8689d11243818a489aa5483543e92e2e49f10d18a3248d8b95a425a368c9119454488c11525885449129a5046092f2c64545c96928a2ce314c332e51cbba0a1862c47f14526a26a90829458ace0c24e8c12d28c8094528765485144918211e6a98a0b10962a4af8d55dc4f8fe2420fa2a49a8c55144bc7f07f12c6709f95328e57cbd8961ed9718b61cab)
(br 197
(k 8 25 0x156bd91b2fa45486aa21a44f8479aa4f4828ad0a792d5ec8d89f3144151929a24a414b492113eb5825eac9052ca5f46a99b30e27c0b2f65ad972c60b391b57d1911965c4c50536e5dc9712114f30abb91933618c0ed5f0b3abe03cc313e65c4649754c4bc4855f1fc4cc414274c914a2845688923625c458651bc118a082e12c57c9997714d2940b0632c5271632be5ec5c89f2ba5ac9883792705c278ab19a514d394f4d4242389af2321b44884595218c87)
(k 8 29 0x17b0a3af61f44599b0875ac909561522d6628de0de29b4628251c529210da244cda3607129ad194f4cc3181bd6729e2e4b194728a46cd78172669392f2a61aa386434b593f0f623c5c9932c607c99b0e24ecd96710e22c5586a88098a192969052664c461d4f2822eed78459521aa438b595d0379aac3a4e0c12acb10edbb0a5014cd508e18c5c86514746c80933116dda4e4b82149f88f21a3346a93d23665c4f85d6ec6ecc51fc29e09207d355212361fcab08e2c42982992e414cb89f11666c29acda4e1aac3837a66d195346414f282404dfaf61aab58a391e2e4db88b24a4144f8a3a7e4cccd837a4e46da304f5fccb92f2a69a8bd8167242615195149e90506f49ccc8b3a6623c494a90fe20a62935182bd96319a0a6618bbbae27c1bc6184b5ac324589050f65cb4635697827aa646d5f)))
(k 8 27 0xd513e0cc3f9771560a613c978930c2338c31162661aa0d527d2714c514be8390fa1843788b28224d430ad4bc64897a6a232868294c31922b45e93101624c1f46183e245470892ac2ee49c63156118b925c49c4f94f15a464158230aa11249d7718a1ec3f82e0af85503a494459332ee1c58b0d251c979530ba11c9718a18d6704989d51c4a87f0a29262448296f33662c5089d23654c5c97757c2993324a2940388b09114a938c325e1d8244528ae84727c4583189d46c56a4e0764984e8ce2848684f97228e558c309c224498d50f61bc5683548dabe4bc1382b2a60cc3d89114218ca3ace5dc238b918a2ce19c3b0fe1b85889324e19c55821d730964bc1b443a8e24c55867336156a08494ab2a42b636b0e24e9988c86d1564b9aa334076938c328e04b1a4970971ec2249e94f28a564b3a4a262c38238e224c588a90259525597a0484bd5cccb98717253c668ab0762c55f22c8f)))
(br 108
(br 140
(k 5 19 0x9992a30ca791d0f616757c5e5451562be8d97a26ad289aa5e17a378710b65344389f2724b48a921)
(k 8 34 0x55d1129e49c3389714e61c47a6a5343297325e564a294125454890844c47a4258c9f94d2fa56446c9535e3b888b365a49997715328a4849f8632861cd2704491e53853b0e04948f2b22944a83307d5f1212ac378535cc2ac6712725c9797a08b1351dccd8972625ea72152254b1047a4e25c3187f1422444597310e59c3297d28a0ee9ca3a26a49d2d1211521bc5386528a4751507712e4f84f8ab15a29c3497252429c1dcae8b188e29c4b86f11b114bd1351cc0fe9a9562ee9f8a28b6534514870bd08e5349f9410772ac8e8871425484cca928a58858c8db0aa48549491821a42887b1492c51514124e2c53d1531524f89e84fae65ca0a2424446093f1420c34d4a091b414414b915a2c4a4a5212151424e5dc9f941514951392f42546707125c1a4870a529c0771a430a6a16c4b8cd0f21f4488a115a2a42892110e478295454742ad112360a62b44b8c311e135295450a24854909727d01))
(br 138
(k 8 25 0x13e11127c30d052662444584f92e55861c9f09f2ac73061a228d8339722224e84b8f615a2444e8690de4388284cc898ba3b9520ab10e16c3f8710a22a44e8cd2548f24a13e17c9306915690854c4732470820a9f947304619132c4152b996b30e5441f5350654841f54925a25c8289091e4cc9e91915a30cd50950d23843248b29c1b44981dc6d3242e49988535422c388d523c2846a88f1162a8a39511fc1b43b8cd14218c5c87d13e2542ea6a133354a90b4a6a4645c8c12a222c3d8a929d0d)
(br 84
(k 7 31 0xa28e10654d40a6938670c64642c61411ed0d2f41ec2f2ca404258528e21444bce10da5e43f81f4ab0ca294b107b2b4318b914225448852851314494d513a3b8628c121c26a51cbd07143451cb10bd49cb59011c224c4391e21a414a746c8e85b)
(k 8 27 0x32e1535cc6928e156648514bd4344a8ad27a0ca8c8938a712ab58b91c212a214232868a510a9086a9131e4355250954a425cb1038916254c110d2e63f8619452765ccae9491351b431a0a12aaf886a02116255111c22229386098a10d1fc9a93b25e18c1986f12e57c4b4e118a4c451d1907149c1fca712d192435010a28693048990128223ca4a0a4442ac4b89311e2a6b38144e130c5046f25e1c2b6852a621f44a9472324ec23242a1a1fc6089a8a38fe8988694e0e280a425ea3608b32412e868d525a2b42886922222c829731262e4434c11562c44d4458ab2be64844a4e40470a3610e6289f2444349d08d92a2e429449d3530a46ca28650c3224274951114a41fd7348427c15a4f51124a9088730e514b49731272365f4559652b24a4a54fc143535212824450105155146ca19330908ba88a1a03f8d29091e2429684785088524e44c97a422748d99211270849d0121a44443535474cd))))))
(br 129
(br 83
(k 6 23 0x25c3984d4989670c949c4d5a520a2f45055112e37852ada15cbb92f135484439630730f618c968c933615c9e90106d1b18a5ccc3833)
(br 147
(k 6 18 0xd54ac1aa9598a0cc4b92511e2c42824d4439492624e4be94725a3b83b8914045051917a20a588c946c0de2026a92524206c7716a53c4f9a72a60ccb78895cc4ac7f)
(br 59
(k 8 29 0x12d4649a88d19a09686f4d44396708d294891472c42ba36076ac8389351922944691613228a58afa0c64646508b0a546c328fe06f11a65cc3a56236bb98a15f62c6ec5354c25e4b91b1cc5140964ba3647812e57d4719a5dc9890146c629590fe61cb9ad612b0de6287f26a15f5154727e5aca999712b076a798b06661c4396312e6a818a4484d1bc4388f14525c989632a63d81f41c41449094a504829124284912a0a9aee59c10933544b18710ba4bc4f88f0d25349a90514a2544698a24a3148a99a18ac38bb94211a4550110e1124b84149a9122c6469820ba3043897d0fe25c455470a128a648492c4ab)
(k 7 30 0x1b423c1e52b32e1ccc28ad14a809190c52f415928a1e48d88d0c2404972f417c6d1922945191218c076a392b1ec4f817c3791b27e58ca984b224989160cb89917c9782f8e21bc8905c1124b84e0909450c6958be3f84044592e12e9586e08e25d5b15f69c3158704b8c520a53cad8aeb984b82c6afa8e4c452a3618c3983b0f63143146f3365ccc389f34e2985591b03996a4b96223643827c9723622c468630fe0eca78ad18a1ed77))))
(br 108
(br 148
(k 5 18 0x24e889733224948e953095414a092d3764f4156899734848c882a56242a684149558c4d549)
(br 94
(k 7 21 0xde1ecad83b8a746ca295d0730831453041bc4189f544254b12829388d8a8a4eab93f12758d0512b61c4157325a4e42c6af96f30e1ecae9492b622ca69331114849693927e276b991e28a46d4711b4044fcb794d0e658cd291b266202ae899a224644cd052ac23c2724691320a558398c656496895a4e51497)
(k 8 28 0x2562646287d099ad24e4b698725a464a28388454145dd972e620aaf93f0a15f4445132c63b8558732322349711323c4381dc4baa651ca19452b20ee938514b188da4e2a6a7a6a1f4a1a0a28a2b29aa662364ac2d89a8beb78a791e56c51c99880a8a26aac9562c41dd4d04453546d41026a828762959b12e1f4a18b129a4bc9892746418520c3b0b622c9885f29e464958a2a8e9d8514b392b2a646ca38c12625a5352fa534939415244d4564454e44d52d02d28da4e9a93322a564a19451695cc4cd4d2924e49892d4fc50ca2895a229082ac3b98b2d64ecb3812a8e27e44438b2e49c182695850e256c439452624849c92d46d3544c9514d0e24841113144cafa55890a76156c595b1164049693915724e0e6829632424fd4527c2764049094312e5ccada6a444a7)))
(k 8 27 0x8c8ca26a8082349f0fa5583fa1a51c58cb105088d4348092732470827682a6a12e5e9450d24fca49391054549887d25a51c1f45e88292e12eb783b14745496a1a28e4150104b13f51c8a9132c4708af84190d22c809928d8969194a446c5e836a1a5388d8872ce1c47095724e4642562b258a2a226938150a22ac378bd1c24a83f86f22c3849f11317a4645d14a5a826a3f844a521124348d09e202398a390a2769393d2324542344550d324434a71c2608612fa23c528d54845a45888f0be3851108f1c2628a28bba1a54c9f886a26077434535210da3884348946c1b4a188b12e318e1096a364748a9310c24845596714a2342a21929091215c9891d25250cc391525a5bc55a2618caba6a12921a3fa220b191b4d4a88994344790111a2367090e0b658c3195b27622ca18970ae4f83b88092d22a384952262224f98a23614510e8092a44c4052111b2024786308b12944c438491fc4449f49ccd))))))))
(br 83
(br 117
(br 129
(k 8 34 0x2f451c9a84712e4dc3e89115623c9194113a5d97f1460bb4d4a892510a2446289d4f40aa5e96a1024f85e95249c12e2091a1562944e94116a24454aca21c1765e9820c54f4b110b2c60aa529570e612a5d97913e4844387f0f24dc938971462144889d0451766c86d1528c826a6090b2ac529120b148ccd97b2862a49398909146448c8c96313a63cbb96924e66d5935e23243839123504c388c91211a3784693d27c4b84f46912221c47a6a65828e5290b13a6285710e27ca0855982284548ee16b2f42f4bb14a5685a8c526a2248c89511a22c4b88f1224984d4a39572ca54491956294a7890b4a63cbc9372162b4938a92b24c48689d1822c4b90d92641149a93d1022349089aa824644388913d49c2f4ad1352e4428a788910a254b28b924a548990952c44885e96a274db)
(br 128
(k 7 26 0x25a574bd07f2ec3c82283b98a9a8910774342549ca6e0fe5086290e2744c85e9622c636c4101dcbb26aa793e156608a885da8a8588e95a17a42d2103394a2744c94111a2b4908b11b2449270db0bb2f4a91291826a4e194115a2c4c08db242434479a61765a8548b10bb2f4cb)
(k 8 35 0x4f40162ec5189917288a6a1149b97a14a5689a9b629242c4f92a1512ed310ab2141025d9aa17ab284844097a4d4a88792ae265452722229486da4a4b42169aa3a1768a82f53d32c2ba5e96210b1962b5112d41048d91d3049385d85d97a50c4193724e6284389f2a4484858db1322348d8b11aa4489186da7a1a44c8d508b29436c410ad2c4c88732725ec9498529e1aa4a8530d52a46589f13d3044491d34c0d329e3543a95f26e50c3f8852544f8a913a4450b1b22348e8c11322b49193319649c9693d272544589151b68c80f2064bd2a2304b18304774d54f2424dc4d48710623c2948910a17a5188592e2444e89a9721564985591a1256045283cb0a698990a2912588a795217a2ecb51962a25149c95726a59c3b87929e2ac594a512e46cae90b13a1764d4c10b134c9089925a8c82f442cbb624658811354649c95d27d0d)))
(br 105
(br 114
(k 1 0 0x0)
(br 112
(k 6 19 0x4b8a526e30c304ad1112042b49513d2745c87d4844847710a4744948e8b520254856a5a2a69984cd1136c36d39)
(br 97
(br 129
(k 8 26 0xad08120a6c8c5a2a0de23c2f8c51421fc950479564282655b0de1d88c92e09a0d66c82310a0ec7706b0a08eac089526a6088a86e122524a98a117215c208c61023c8928da1122043649692712e494a884893e4e444937006454204c14d4494809420912050d0912e41bc190a115a2149c8c1114204412ec4dc3646b20a62c428ab21a5281bc9f0e60bac09470da0dc359370c60630d69a8ea1e45888d132158a0893a6e076a988d1455b4d286f16511497886a6a29ec589a9534c42c422a0a8d81bc9107d4d44bc1d90d294369411822323048117f51c30486b8e29a4bcb48772fa594a0a4a28a314988b11022844dcc10812e427aa28c11023690d0c12faa7ab2145414ad12520ac289a8c14050b0939ab18f62c858b98d64649ea6a0faa0846b0a26a928a3a2a26ab895b1350fa9889a94a26a2948a9191b215c9ea8a434174b90a546d21)
(br 134
(k 7 19 0xb9122236204b10b1514205851014d49089f1a126a1b42248c8de27c298692521029095127246c8a8b130442c5cab2232888a78811624a46852d26a2764853709a9228891d1a95644844f84b87e4cc888c161ca109d9492162149109546ca5)
(br 164
(k 6 21 0x938c104f8808e690969121544ad24a4744851112728a5bd3d094a42475bd11b15f40515101594428d90814cc42c8ab222429c89a8ad4b459cab9272164ec9995b53c46d05)
(k 8 31 0x5cc55895085a02a28948859aa1020da6a85d04f9aa4885724a504888ee142468470791cc3555b1292941021e43994228c4b861224244ab1111aa8a8b94842442eca29570f223c9b9294853901029493e9a9820d54846091546c144948519aa2764882e87e544889532ca454cd840a865bcac81124089f1353545f4730ab1d45748d48427c3f2ca5a430e90a2a5443551b28244501091474ad111142242514979432ee4dc6a9592a64ecb791d2724549f4f41012ed4528250c3f8a312262cad8ab2765354f05189942c5886292a26a60959286544a99272724551904527a53cc1973236236858b922a8285745bc9f404ba96928222a9895713b5445c9252522948e89da22176a689389662c4455b27a1ac30452a42182202939291722c45295b27aa2890a364649c9b22142ec2aca6925272544988a528262d2128656c9b93d232415330ab96329e49c9986b08251c2ac774d52d))))
(br 92
(k 8 33 0x22c858d51261bc8d881881a824d49989aa2a1bc238818ac93b1824e4988991414146cb0218c938a3a361e4504db13928aa683c8db1563544ca6a24636cb1b461324e842a163b83790b56c4d46a976302a1a9e1271dc9ca3a28a9489893b24e9088d89da428883394a23c2d22ac48b022744694103aa6a122a884ca8a2c4ab84953513a6c86c90210510515093a0aa3a064ec40d3114128a90824d05276514939330de534a491530422c2c51b1b6484379331822d46d09d2429491d08e9b688890a729e88582091523a2342363b9aa20a6d8bb13aa788f2a44cc3044cc85090902548791b25454513a28a988b289d1b25454d0d558c5a95d0ea2944c8b11352422c5151212de50c5aa22182116908b549c2e68192722a274a19632a25749a8a529a4cd4f09da429485751118258c528d92525148588124eac899915474ad)
(br 82
(br 101
(k 7 28 0x1694849294f10a3645a88b156102127244988750911e4248d920a5c497848a6a6284885349449d85145224908a116a18a0d65d8ac93520a5c4811421569084596a0dc4113d524544a2aca8181769da428884fa3a116998a2a1a0923648696229e4649991d2524ed39)
(br 142
(k 2 2 0x4445150d)
(br 88
(k 5 19 0x5c4869491034943a88d1122fe458a6a4e4cc4a93114d2046a9292222b44b905)
(k 8 29 0x176bf85145dafe8c89940cb893b090afe9985a92146c43493a9e52413e818a64e42665d9356cc14c5a41a8852725a88e1124649394908e4cc9dab2234244449aa1451128688d2724956509792328e464a7879132a288d26a2053d1192a60a692a6208f26a2752126e434b289929e3548d95910a27a262484c28372922088f2362249b92f2fe1cc939350d096a535252ca2424190d13281a160852725957d2365cd290909b6568092bfa422b49888d2ca524ac8ab27a46511036c27d0b102a29352a22ed031aa2ac2ca2168caba5c4b48d92740912161555d2de354d09872e28c951156288574204a9922818471aa2089a95111a114c29271023646a94946c9c93b2664a48898a21a0d95d5191911b2684c093b266629710909769c8931424a49501b90222c4a87f09d1451735344e976488a8a9e20656ca492923627445933364515310999123148d88d29e558a695a44505))))
(k 8 40 0x4042a440875126234268991823b8808f2176c088f21a145435190a1614315050974e4434b122236423c40827c8597654862a324ec9991b027c3b9792b24ec8e985515012324946c8a11271743a93d2a212a82880a5a4e49991b4d43c88d8810ea214931812344d48e93b30a63c54d1b1034dc9e9272322d217462893aa282880af2284db03193e4d449d3b23615d2364ea0a4c8ac9352c65e44e94525a4e4a491d26646cc104e9763544c50521655842c6050318136c4151b2326296223626e1b6969192362749e90242c405030f224c468991625686d8d52d454c4ea2229e2c4a6a1a48808116715a98989404bc95130a604549471b6ae91b24a4b4508753549e9190ad4448190d12623460a420be2748d8db0de3545a91215227a404398589352644689d15624c9d91d26624e29ea29375244f5211121126a9112448a90521a65929))))))
(br 112
(k 2 2 0x30c20545)
(br 109
(br 128
(k 6 23 0x14a484829292224d48e92d1925d8991422b42451511550c46d3b0913544e88d14f05295d13146c559415ccbb1524b446d8523a214c50a92c45e8cb)
(k 8 32 0x48a7a5451523a6287d28a2f4a08a126a27a2628da220e42388d90a122c288d95a23a3f89891b2a44484494317b2b42b54529a5045ed3106609157d3d0891f451537042a2a54854a4a4a41bd1d49c46c5587d0fe3144496a27aa7820a61d1b28e5ecaf94d2529391d29e2d519115484284a527214a2329b97729e2749087f2f656491943434bb25a1520a9a362724e89698a93973141122a7824a6a0fe0f8a988e48cbb0649272f24549088713a488ae1353148d0a9264324a108913e2449a9152b421c8f21a2f431e072569524e411cc527a3244889b8bb48449c9d1b343448d151390631924382454526250c9c8ad53c4f51511ab985493d20cb90910fe2744295616b4644790d24a1a45e9621225a890846c631210ee21cab0632e44852712561c2852305331449c9d11b13a8285c94f15148c4ea1a5d88311a5284e88f32d03))
(br 101
(br 140
(k 8 29 0x9f162325310e617c199452de5342346f0c5176514ac8939224cc4d44896a2344c85a9ca52941049ca53064f4589794dca196f052a6ea288d13243824e4d4ad9222d4999412865e5370811a424899a8a5bc2f8438de25c470728b5294548c107f27ca086d0c52642d47327428a52a9e08128a48a461822b8414d918255a061ca40d0d0d94ec1922749793b162489052468a8314295051276c4429391626c8534c52444dcbd0914b44b4a2a424eca186c8812b254440cbd286998818fe2ae40d1510342c6a92921a61911)
(k 8 32 0x398515032940352865a430c5316a504589b223c448bd1828186311a20a8584c50322cafa9e44422d2110325c9d829e4c503272414889210e6528d525a5d827c24503116274438c12162f4588d5252449490912d48881f22a11c52a4e26a2d4459330ba88b2c619c58c7f28a9b9210a52eca793112e12f2a65c5372fa5149096516253c9892208d4dc9d0619b24c490956142484b50a548d032724b41566c8b52468a86ca7626e30d114f445430c8924e3045a90b2be4a8938a28ab25a4cc3389712a4ec628b104fa062548292325aa78969764a448493a222be459b210330d0b1032d415625d35162324909231163045d8d513a8a88297ac289388d24254849c549b24145e90b2723051d11523a7290d))
(br 93
(br 97
(br 129
(br 154
(k 8 23 0x24a4842450b2624b46091b2b62ae2f5450aba3627c5084714ca988f0772e4414ad17318c12a4148919246c3b93114a2e44f8c103bae68583a90514a9e94915a595370472ea51c5e8c914a4e44141d1821052251b1011dc1dcb92922b496a4e25e53d33047ae62ac49d3d20a4b48d94730a62826e6497d336504b59051722f452939156d49492666148aa1a26218a5588f1722b442d4f0564a12d65244a8b92da3689794f3665bcb593762cba9334344052761c0ec9889f29e2ea3a9471211f4c293312e56519)
(k 8 21 0xa509f3148d8ba9822b48088da42408acaa21212043c8ea10e968428ab5948a85256529a8682a91e24a2665c4465314dcbc845242085545410a88fe9783c8102628952ea4847923ca08ab534314551212842ac61047156858504d94042243094f4342668c86d2ea232359825e893886a165c84dc5598a42ca090111948431585133544464c106f1e431449c62a363684652d0c54549c86292a18a368a51421026095107eb98a79722924649686d434c91451420ad1272848f156a89310c6454244c504490a21c390a2a366481d93330451427d271925c84654543505))
(br 144
(k 7 22 0xab2251b2e612e3194313e1822053d11b4ed0b1430fe6c83b9aa0c69996f1512163552725a1274d44d5450da50c4890b25228a6088d9921046aa022a618c46d012b42e68887f1aa324998c12d28a8319151851fd0d0b9a2a0fe3993927a11c96a622be58c4f97328643446c412ae4b4999151b249d19)
(k 8 32 0x2950d02a97120225cac8449825e86c91e2a2c787f2922b43194d10e2e4649314145094318a2ba24a8686342c1b49108686342c6c90223296886a7214543462882a4e2849895929a4b4a48ad252474c288294d2864748690b15a4dca286d0f2245012e64a8324d51428a82c693aa646c4b8ab09e50c3f90d22a5251111511506322a4eca12b25148c90112a8684b50d354464a523a3145c8792824c45f480a9e21a3088d8813644141b482a1a4dc348d93041568088f0ea2043e91d24a504988a128a1e48c90d2f44044092d5cc5cc0d953c8140405880b5293846c1cd531124a88a8ee2329b95121a8886298535285857c55a2a59c8595125a5689990b4f53509391e2043f8d525222a4f48c9372e21fc94a222142e4c10c52ac20293a8a1b296893ade1b29c81dd0122a58c5584110a304ad9432724dd4921a42c9f)))
(br 92
(k 7 25 0x4c4a893315627a2d4a79452a2324c51354e4a6881a822065286290516a4ec9c9272b650c98a9209298a10e5c493a7a5050315253c9d96309f2c64ec9994f302304a8b525349c9313644d4828819564ec28664a9e4e4415312a21563a92745451464a161528e929077444294888a19929084c4c92824a428c63394324858ab434294ad17320a10d1dc8288f2a4d5)
(br 134
(k 5 19 0x9d97a27440c9110227c6a943242684ac91d294858a925a3948a8c1)
(br 114
(k 3 7 0x2948a91d29a4a4398bd)
(br 142
(k 5 16 0x2a4d91424cc568549822944b4349352f42f511232152829291aa4e485895)
(br 84
(k 5 14 0x2750527ca48c52166bc8a86f12724227c1250324449d0109d1f43d8bd)
(br 82
(k 8 26 0x4442f4812a225d5307250c3f88703497a9b8ab25e6c89aa8a32424eaf8ab4849485e89101f2145aa162ca36488891252324a186ca6aa485e84aa222ac9490b28a629391532424d45590b10a5944cc938ab18a5dcb290b16a215452528089d12f05518a1222895603a4e84512a082b88938622a28082acc506e25c439270aa9a88c94d2ba51c649712b24d5390d9059244491311390b24e9351b22ac44a4a2d449cbe91b34a644b493728e46446da10bd5d49aa4208553cc29430c649c9b8ad18aa48be90526a508a784954d1634648d971514145312160c442891a0a4840f29092306253cbd0852b40de46cd926a4148591221c8140c3643c83b0c642c249512622840de4e9222023988516a13a9c8a6a424a49d8bd12744461d5f08e4f8d5)
(k 8 32 0x6d0791041ed0524211c4789f2924545697516a3141871210c51a5271bc9c85d2ee1fc4bc9724611d031314dc224a3127524625651353044793b11502049d0fe81a0a48ca79450f22d45089a88e4ec3185d2724b49093e0814d4d903788740ca494f0825944498527a4ed1b24409512566cae8939454144392211c508ad12e05f08e25c4594f10e48982214a088f40c5a92130a19ca1a16119244464c107f22447818d03314828d922a3e88194129a4d4c285315a23c6c84898a808939211cc26e6091b4a44544848a89f244829aa24245446503292364ab09d049c950ee9a8c513e4f44e8b52448c8ad2b2888bd))))))))
(br 108
(k 8 24 0x939120de55d1926e4c4359732ba564a182144488f146889451822a60c8464734dcab8828cda6e8d84dd1b58c28d492f461451a422361ac7f25a4e41829d8449461dc8da0210a1fc48939242558408732324f861d352ae1fc464a32368a841460a324049705451911a224b795610a0f86d0ab1452fa4dc468358a2218558ee1568c85583e1f42ad6f0a63f86288e18c2ac5d5192b23142ad510c60dc2ac730da2a82ad3561c5187909aab2504c287306f18711c7b18722426e2444297318a66d190a61d8b956c5bca39772d64041bd8525e27aa09531622828284158753c55a360bd08915535159414c098214f17d16f4d5bb1461d93113706c4d42b0fa23655c9c95d2924c4b396368c358d7a8e4049094d2b20cc4b97349d03)
(br 79
(k 5 18 0x6f15620ca19393164a48095b23a2e4a288506f2b649c1fc4f42c42d0d1034541d93b)
(br 63
(k 6 32 0x2820f256d4529a53cac92723a4148091511b18cb1881b160ac27881a1661caf9c32e63544792922251851ad624425883121085a069b88f0963543051563c484ab)
(k 8 25 0x478b58de4dc23659c47b0e55cd796f3565aca899368c5ad591b11452b21f41929baa2455192de07b5648956c61d8515b0cc59c6b498ab623cb592e2162360ed370f60cc7705158515a104d7931056859152724b4468408d60ec62b161354dcd7a7a08c8c6234628551122055b5cc12d61cab96b11e21448ab642d4f0d090519235a4dca19452625bc3ea6a2e47902aa6a8a83c9154b4a491d058d352da50493a06908a69354042150d05182a81da322c4731068d84b1371ac17a8c9562e44d42ad192043168192e0aa25ca786d2de2328191d43446ca7963083464808a326e47440d0d42ca1ad61052022361bc1d90b2e6818b923a4ec791462ac8689e0950eaa0915272514b89652b22aca888310521a454a28aa57c9d90116253426220d0528a534b288542c8e943292c08b992d2324144090d4a4c1))))))))))
(br 163
(k 1 0 0x0)
(br 105
(br 92
(k 1 0 0x0)
(br 79
(br 112
(k 7 41 0x2625cc199762a5270e65dcb798326e53cb195b2f65c49793b282564498852923544c895142594485252a64b49a852a2236c9589390b1b625449893a425a89390126a444528972b428a9498213549cbd8db12e8e8ac9621aa51539)
(br 101
(k 8 27 0x8198a2c49488f2224ec8a8b3a421252226288884448b2948f0bb1f44a88d14214a274b10a9222408588ae94a494670a28fab785bd2b0e22844a88327a4642c45d91623892840aa68e89092520a6a92949c31449d192764444490d1629b8818489624c89b8a7a625582aca950429e22490a02454468a524a14a8890d1572ac4dc993342946a90d25a45455cc5222234668de24a2ac588ae1413343353d111294bb9191322a49592e252202459190ae4348e93724e4545890530416253c948851aa2548ca560ce8692126a4c49e92512e1bceb)
(br 47
(br 117
(k 2 2 0x22cc1)
(br 97
(k 7 28 0x12a434812ea909312ca4943049b95f26254ca193b29e4acb78ad27e9a84b91a11a9c8b51973646282252112e4e4b79791b24aca794121a8085d9aa25a8e8b193f56426a86a3226e0ee14c2ac5d92e0ac0f228ac1aae859970bb354a784f2dec58a988b5dc118558974ac54c6f12b11c3045740c5dc25c6aab251505097216464518b50b60eca1885a564e49d9290974348e9052940ee2ac478b52ed1112b0c12564b93b0b64d515)
(br 86
(k 5 16 0x12b2421169497b16a4b42751115d2948e83a956454cd1b61ec9d8b1)
(br 96
(k 5 12 0xa78939462022424099a4548e866942434558508e62c45a883)
(k 8 31 0x2742946519a1dc8a90115d444575050cd4f49483b90d3546c8710a5093a0aa7812514c8ca4e3549125a3948f10a3340de32a02454888928ee16424a528811c433435482a4e1c44285d9b24b48a8e511a4447d31424a6c91125233405d4946a9792ee334459572443648126e5d91209d8db245271b2454868e52c42941228193f1ca4e4969010da4549090d2ec20a489b629e2281d05e5e43288919a4a86688920c14a444589764a42b8d508143449cd91124544194219d26a25437a4e5192b1270ce4dc2751125a30a19c4292925a34893a3214a4186aa02254628969620e66c9152d40fa254811123144851111a28c95a8211520406f504629024446a9761d42b8b520a464958891b22c4ab10b0bb4fcab97b276494889770ae2ac9b91912d36c49d152723948692b47405758b1b224c7d1aa2c49e976494489771dc3348908922c12a5d94a464518731064ac97)))))
(br 117
(k 4 10 0x59c2648e93521a1f4928a511e444cd)
(br 71
(br 97
(k 8 43 0x2162c654c04e2049c86f2825344291d28a42c3c97f116dd862ace524af94f0c554c3982335616314caf8a28de54c8c8d516a1ba4e2228683980e1036dd8b2ec0b86310b15c41810c42c2749d3b02b93d2d4c3b2626a2784048295929253c9e976bb881858c332e65da7e0760a64449f976ad8445270954849695b0de518b390b08090b2224548288549c4541186edd82e9b22340e69a85322a5dc9688531426e42c372ee4e58b06a9769f82443b21617690a76264770370938ea8595a21627a10309c328712622849e8ad1124850b49c519770891228883aa1a242ad93919a214a50cda7e08940c8c90521a4840391509e1bc8896715cab)
(k 8 38 0x9d09d0a515d4442545d29248a4e24c53c819b22229487922a404b50a52e65ecad8a11264a49691922a434d50d541449531112234408a28d212a8e80ba889312ba53cbb1022422d441a524744699a2426d84c49ba3a354414890ce15c4989d1ca234529520d2224819b52025742c85127a4648587120a4c46c8811aa2342ec8288d0ae24c44952275410cd2640929310e25284513a4f4c086d10a85951102152274b485d0da21440916152474488fa4e49491949c534cd10b504bd95b1252164749d9414dcbb92d0cd23a8091122a3946d822ca78dda069397726e10549d0b19a4b48c8671774748a92922219aa09760e61c41dc9d92d244ad91911636c9909919a4448a85d252364b53140a2628d90e214a8e8571b61e4408889221dca30a799a4dcb78672ac0753344e8192ba4589933606c8a89bab64c4bd82d0ee1a48e91920a36c3d94f15642cad))
(br 157
(k 8 27 0x16742c948b50b50b54a46c8c5404314238d928c6da4e19a888729212748c9051621524845188098a57430c9129e49482809162c8159c8293f2ec2ec908e64645c456a224e4728a28cd4544ac2b5411462a42097112a414334c50fa4644694f2742448896222a49cc11dc2ec2b41d8bb2422848c88526e6197b1524945a9aa28206192523a9393f2ec9c8db1dc609770cd454204672464dc30d1108e53c445190c54142d4238762c4690c110a242186809113343d88b29e4941dc7d1775ec2a4911b20ee588489762d45303052126e3b91d15213cb78671162c45a94f1ca8683556729e504608c326e4a4588e51b2988575271b211c408c50b9a1654c3a98628a928a92ee4c48e919145414589391aa434a5)
(br 59
(br 109
(k 4 13 0x1f40ea3ea0629e8291124a454a090d2522ac56899)
(br 88
(k 5 16 0x7d21614c889152821272446c97b25a45441a7e1cc24e444914ac9490d1ca114608ab)
(br 61
(k 6 25 0x44415340c9aa4e0ec338e50ea444c521a3023949693922a0ed1d11211420495282242348a114624e608991064a4568ab)
(br 97
(k 8 28 0x15659c9f9631aa314939372ae64c1570eca32c64fd530c162cd591911541431511135222508518b60b68184fcab42c58c0c549c54dab26e56466ae658c1d4c121a524e99193169a88539620a3045087325220a8098b1154e48e89ba1a1aa908245032423048684ba2a58caf881921354816ec4849b87d0ba24240c811224148e95942c4153f0d504882a3548e90252462881a0a0b84090522a42c3291d1aa0d54d40b8a9a06628de1bb4dc9486d1563643f97727e55c42a225d883051a162ac3f8851324748c9052224546a92d2b458c40d7717d28a3349c8d50f25045192d23a4a48091155c2ad670ab2844d5371056ac1b85b24e64c330508a33649a93925a45442ccd10a43493855a7e244368430fe2b42ac40d3f15a2d82d9061e583)
(k 8 28 0x102548750a90a4a4e10b2a64d426a9e24d2b09ca9e4748297624e3a85da6e4449111a25a4e929314274a78d209d314891115e42a5410752542047292120645488869252574a110624e4048e98327224cbd90322a284095484889352ec3185723a4a450837a1aa0963111252928408e60e52064848a9252224341b8951bc5b0530bb1411f4c99832c64445095307e4085d8ceae88d1062649599a19a5188a92110218a47447515246444908971f459c6f0424a4ab0908990fe0050b062284bd92d2ee58c3991d22a4ac888932b41122accd10d474c1)))))
(k 8 24 0x108c355c2d4809052621f4414c50a9474434c112e2a625c3291921a2948898645863d3529a50413a93a224a49c839a2a0ba8c8a90b540c609051aa4341424592e1868e88889d1522d46a90d2952b01d52718a1fc4989f9214a44fc90911274cd1b206ca4e9487f18a05cad84f2be4bc9f9861123144588514610c4b8ae95204e5a86195a5284ba1a08149caba0685812e668b523abb90b5ec06549c4094a5047b04c4568472952736c10b2d4568e508e4148e94a204988d521a2642b897182504b1))))))))
(k 1 0 0x0)))
(br 86
(k 8 37 0xa31fc858454959192d48592108644d270ac84c87f1461e5352324a42f8e12d488883102438859370ea2ac9f8b9157454771152244849493f15638455d0b3421dc25242d3527a594a68ab23a16c70ad604ab191925a2a62029b8b911520a1e45d1022250313f5641dc9b9270471ac3f881226519821274044548583f9460e4c12ee1c29b88087f4ac448ae0e13042b9152324748288294a2d48890a0ea28d6708125a22626a4083590b28d211324748894314545421c6311e106b3888865040a524742052142c969492064048a841a560caa988f49c5144848123a27e1c86325a44c48515098ab29a8ae6682e53f2ba53ca28a525a49c5a8e136c4e85c890a2653c478a316a384a91410b5334eb10324c7293e0e136cb12361166c88192e1825d86188586195646c2a9453041cc6922241430d130c353c8e8a517214c478931b22a43089912e2ec708db2f4998c9)
(br 158
(br 63
(k 7 29 0x156444908b52164e496855a06394444a316205da06444588b53645e883252194a50d94c44e8eb0b514a6d8186489122f43989d16a20cd509f976464a086f1324a43387b1164444e8ab25a36c608e516a6286190e0939764dd0310330c4191d222182758bd2166593e14d3021cc988cb1424f9410bb4a4558751772349989925a06530ca315131449c9709b99688885a3a1568a8a793a3ac2ac5d98232420cb5334478e1)
(br 94
(k 6 26 0x908a288b035a4e5d9310d924228d5716a284224c12560ae55a06182194529312b24b8414d92e41ad1d0b94445bca29062a6968a6a721b23b98639422ceb0909862d47599646c708db)
(br 149
(k 6 31 0x6189a9725f49196518a818e129a2944990b19a24e8e93927c22a284af89327c5c93119a3255d0b9504a989d08b2c45a845a2222a6a92d2520b92ba28c818b513a4f8d5126454649111c29088a9b63ac8d933)
(br 144
(k 8 27 0x2ac05649c948b942c11d1110b22238865a623aca2893a2a1168c8a510b2d44945a9aa5d86591a1d61c85182889388d5bd0312765cb38078a50a26053716354c3052922a21688860a7e2162e497060a1669c938892de454a9a865dc11d3b151146234d528a1aa515191354c49698612e2ba3544e91909d535272ee4c44689319a4fc9d92913712e23450d3f4444a432d0342ca28eb18c3549897b14a50c658ab16a464b995327e5dc9d9451d66d85a9c24f8c9)
(br 114
(k 4 13 0xa2827c4e99a2e5152324cc5a8a5122264948eb)
(br 109
(k 6 25 0x8a97622a2d4a288128220a5d98a11c2ec8a89d21c2a293a9e23408b49c5a8532da234a68b12d653c8c87740cc10a7a0a989670b9ababb9290914b49d82e4bb4448e8939773ac658e1)
(br 129
(k 8 31 0x459621764e458c8c9655149a8aba6220c4794a28428a22d632e4032aba68423d6949cab976514a793141404749ccb29e2849193526255c468d510643893a5a1762e5410b914224e8c88311a4b449cb13041bc49c9125a4c46c8c128c27e6a96a1721169b9561728a88291913a4c4608cb0d52d4858a30722345588325c4c8730464a8a6e55c4b9222049c85aae250450805caa2928e22058b08e6ac298a528249c4686b2d6464d90812326581bc9aa0a0b43482bada1e4a79271720e42893f2d6204c10c11422d466d35454464d5049d51146ac94f2ea574ab86928a2d26c8510ca4649c88514a20a464d510b5c4284970a50f22e4458e250435481035a0a608aba2a5d8409591594546086c92e988a9a5a6182652514a216c08630ea14646848aca302969a11824c411a61aae66855cb51312eceb)
(k 7 29 0x2ec30c55cb7a224ecb48d5454669410a10d26350b1154942ac9913a177454b50bb105305510451bb1bc8a8d52a22d455cab2eebd82eca09b225cc58b114a1c44689d07727e8588590628c4c8b5222b382ec829571065acb4a2aa4860ae221615642c988b11aa5dc9391d4fc8a9d622a4a4b790516218a4a44c86719a2c45a89d1166c8d50712acb894914c30c3151119a4ecb397154c36413a85a4e3aca99961869788a8eb51470855cc34649c92d))))))))
(br 79
(br 109
(k 8 25 0xb989f86089397621c4c8ca8a88a9121062b93744c305011c21768e8a5045a265c80fe92a262447088d1422945590d2ae3144c8ee22a5194f0629724c44686294a24e2e6294214711dca18938d60ee3f9762a43145094111e11c418ab614202629321bc2944c93712d354b50bb18a1dcab93711a298938b93043544c89394a2acb987f11a3148940c4052b1770fa2a41f4871162c440d270c12d49589a8c1282204af8b1434304b90b92344c9d62a62de29a93a6e5ecc388d29e504bb92910623c4c85888f26a11e5298a14a6a848a2a59c9d91d1030ce75a320eb2ee1728a8c511614cbb0ae59c9ba2201fc9892220c4ea4e818459152e440d4504898a4c8a79561761f53b0a2aba49c2ed852622251323a176528544a94950510309296220c9a8c52524148889949c348ab29e4ac2f9672764542b91d1c221ccb)
(br 117
(k 8 28 0xbd0499961fc589161ac478951220b132c4895224e378a78a936453cd50958fa438892e64643b8a314a49403b88a5289d49453c21c53cd91dc448b113a3e83baae282142379520fa8c9761351dcb392b2ae22c9399a22a2225d97219649c418871722ec32d570bb1dc5191312a6083595710e5cc8c8950873642f4d511e19c448771463345c9321132ec5e8cd18220c2b92b24e5a81f475ce19af2c65cc19a339510fe224ab1731121e4b192e2428983eb2e4ec771514644797622c2ec872d63045a85c93249d0b)
(br 101
(br 129
(k 8 33 0x26e1160ca9287f2164e48092d11e0e440892a0a1129aa4e11c989232ec95858843976a785d94209a9aa02047b29e5ec98b769394a2842447d06a20d252324ac918572a44dca785708e16c4198715d3655709d25c18a0ca458b61f42444712e15c494449aa4aca792321ab584848f0bb514bd0811064d45092b232a08528de09295253c912644dcab0ab17a4682453113a6084b8a118510e1022f55929e1f44a8a12ac9590d11e5146a84294f26425ca50c624e6287f30c2165d95f06e20c918470ae4ac548c51822424943795624e968750ab4542050d0a5242235370ab264cd)
(k 8 22 0xe10e13048291111a30c38425cc324a4489509f9114549d0c15248692b13222a5088697a132384a914a24e2248989398a25c44cab1215243153502ec81252295212624750b0a515695895a1a25688845a2a1524c84b497065294c30549161125d8c3304cd0c31111013053f26a22a1bcaf9760ce455130ae42c828bd53c2ec82a3213a0fe588c30c308925cab092a4e5d88f2524644848b05d9022ac91a5a12e2ad393641163645d9252224488591351444c6689324a2ed2d1214e45886197a5742950529243537))
(br 93
(br 114
(k 5 17 0x26a4752510e18ca996b232274948b92822d426a8999a454868c1)
(br 129
(br 59
(k 8 25 0x1012048a8244814941310e4811f43191908e48c54824a30d73204c52ca15218624eae98a24c918a14141734d4a6a4e524c592d12e1f4bbad613554caf92353c1d452a1a26a20a618828792949288508e2a4918ca1b2102669561274d43494526233433a820952ac14cc50d625c3a93a159464389820868ea0c4328c595131455a6a2a449c9d08155c3485d0f224e1f44fc0fa9393a928c30c51948694a2824b84e98212224c40885152294bd90d1272748a92f28a304a09234146f029a21a4e19c9688920a454c50f21ac4283e8409012449513521c514a884ea4221c2748912a2149c890a02434a504294a8c85286f2a430c5cd272a608caf97705311d4f0c3504d50910a1294b103a8794d4505051212943384b8d62c44989d18235413754d2711c1029287d3141f44948116248531082ae64d5150472a4b9)
(br 92
(k 4 5 0x17314f104870a929e93897)
(k 8 33 0x1251aa04786f072114429410e22943ea4a548b129e105354310a51e42c50116b11e25c3ca5a1aa8c83eaba2324b4b50a911e4e8464528fa4aa4e22c19cbd0bd11e988a118220a0a69289d16a48cc51250920d4988531562745086706e11c6094f06b244628d21690dc8c87f06b28c18a22c2f47f182dd9770e26ac318b98a618758c8c8791161aca29412ee238b1abe42c5ccc395f06eb58b9a7e28d27035aa603840aae05c4140d6489aa5243048121c21d4f14a25cc3023c8106e938473340c66a89d0239225c4c290131424a938ca24e5a829a9398a2ac478529aa8c844a820d923221d271aa82845982112254508c52f425c25c1c48c98514d532920c6b684f27e68cb78ac88f42c54d6b1195fc4dd4504612e5188c84e0fa1a8c590e1ac4dc470875dc58cc529e6184348915605a328a106a28c4dca50d623c4d4c50c6668364a520a2f46696b35e30c919252ee25c464ab4c45f)))
(br 108
(br 156
(k 2 2 0x29449c8f)
(br 130
(k 6 20 0x2e4a293b2325dcb386715247423c504368378c34d46cd510f212ac2837b1627e504a8a523044d5451dc30c5095315221c3387f12a514608a50fa1e4890629865e861a322a639a4e22c30d49)
(k 8 30 0x11c11e2988b2ea9aa2257c9184786e2acb384153cbb88aaae2f44b9370fe4842046b0c614126a25d2725e4c4a69510102a988f08f1029b8b990e938673143ca221863980ecb91622a6298a511c4fc6b0c562c444631111fc4fcab1354a44dca092f1825d49891526a295212460f2304bd1dc29e9f8a551422a8e89a922294a914526a2941dd275240dea793f15f25e2a41d45c8495445e8a48c2a529f89fa3a06f2045e96351451461aea24e23c928ce1cc55854494ae69b8ee24e29e5c8950fa4fc2556908e26ac395f17a2e69b8b51e4609431168589a89b8c312e1f51d1352f4918b54b42c615227e6289524293862a2240852aea202359511821e45e824a888bd23a4043c8a149c6691e22c9684fd4519a4b49289298a8a9122ba42d19)))
(br 140
(k 3 3 0x21618643515)
(br 138
(k 8 34 0x8e8618172be88908a8895911648c928888ba5b49c9492ba62888a860e2d3847455ab225c518a12da574a490224e3a87f1524b4315130b90b910262a0a18aa2a7e24e0298b64888997255cc515322454ca10ce08e549231572ac2e4790870c349ca299a11e53c514c51272243f8ab1521c46f1111730bcb50b51021fc5592e20a5c454d0116a5445087559d3505f5115649d07f09d18c388a948430d0d1c22c419c9f8e132e5dc449632ae2a41c29f89fa4e4045887913a2b2b18b3a7255d130a943423d2108f157434a49212e406f53c3fa2627e524a88b1494808e10e12ba628c31dc2d48692e06f30d0535433461861a0a1ccb589d24229e5c8e121a2c4c1)
(br 130
(k 1 0 0x0)
(br 71
(k 5 18 0x2020ee0c3444c50692e43c8892ba11222c4a9022844e94525a22294834a0210232a4e2529090d)
(k 8 25 0x950ee2022164090d224c3075244988b90ca28a7084941a47712a51408a254772045047562c5a84494a0de0ee88890a52544198ab4d41dc4707d19414a20a024fc1049fa720690de174a28470ea3b86330a0ea5c881049224328da081444239390ea5345c82e44ea162946193108e1949c94d1dca29015d42541564d5112b2294618ee50c4483c8951fc1f46509094aa2901272af85c88912a194949014744fc49d112864a549044a6a544a19272a627ea489d4b41d44a48593b08116aca9250c6908a5292514b29752725648e83fa6a8699a0a29291822e45152513f30c7707710229823866274a495f49ca19772ae4e449c3b8fe0fe86a9e252564928a9a22254608b923a11ceb93935e21c5cd8719b42cbb9570cba4e494dd9432b622c5a8472269b8939122ac918968b924619c575371314a4a294130a2246095108e4e4398ab4d4c5))))))))
(br 129
(br 173
(k 5 21 0x2165194519a58c1ba6e1fc6c98504e21c298c509ba1655c5085b18a5a8465372f45c8c3a5653c52897)
(br 53
(k 8 20 0x5592d0e20ac319af14a4ac8c95f0ab2322944383ca8a1c41587f2de08e218328a32e46aaae2ae2acb50a122c22c42c5185b272ac88f10b1e4514cd2624b49f86315c1c44f16b0ab1125ad570b94ac3c8a50c65dc8c88f1aac38958d514530e518a107123c828d90792e415d5312d1aa2e45b1454642e4c149c22c608218b98ee574a49410da194869191813044d486b2e1734d4508a52d50b07f5dc2253f03f8ee11cab92724266849cd925a5dc669574c41dd6319754d37)
(br 41
(k 5 15 0x4dc3faa21942b90d27e11c5acc110e8584796a354a992d)
(k 8 30 0x57d730b654cb18390c66accd80709e4fc3f81b0460bcbb95712e3040a31dc3547f17228431031334488871193044689b88622cab05607f1dc0acae62345eaa24d5372c661cab9410b948455d851214ac2ac47a02163515192de6c94f12133455d3f07721c458c142c2a24549092521a3b93f2de0eec387925a1b2bb84fc9688f29a294774c42ad631772ae6683baa612e4b46090b2c61782b116b58465372d454c44825d6b2343658118113c5288f2de12e9f92d04e15c3c812e608b52ac138771c41b8294469411022845e8b92422a266b165accb8c126253c204159562a2dd825d5758c2793f16f68d0b13727e1bcbb8c60ae25c1c446a56458518390da2040986311631621895866438458b508b2acc508aad62d8be01dcb95cc1e4a32ea4acb18cd27e2d445a16354158c12a69385585152b1dc868970d4a6e434c117a18c17c431422ae458d516a2e4479932a658c47))))
(br 108
(k 8 23 0x4849482d84ba160eca995b4fc4786b2761120ee35847a2a518c294120a3988a91627e4852b07f53c485190772be2e4959190fe12e5bca322a242d38c3b1e564bba8a28a4fc5198215f485011252ae9b835851a562764ad510a613caf8889062563f9ab0a894f5ad291114741fd150908d6b18cd9292824dd1915125c1ccc113b08e20c3f8974141063f92b4fc28c3b91916c30e30e3594625cb785ca6e0ec53ca294126e1bc732760e60e65c84704728d2b0810862985ac730fe0564b98208128c8907f0e6b183986f23d0b49c4dd3915313728ca295b1565352d)
(k 8 27 0x8a84d51323a4148095614694890a1a2023984b85b20c544709195644fc518bd22c50817a2bad64b4a690b0a653c9591d232414a298f2b2195271151151c21b48e9124083a9052e440408e18c3a91656c558c11461fc1042886b0f24b45c8751aa28460a7e08e908e145424e88ac622a8689aa161828c96726e5a8a502169492a5189096a18c1dc8d132116528a111e14a234b193712e564a18358a51fc9c8a12244844853f4944dd1d09fa1a8a84fd2d31422a9f8458a51325dc419571fc508794444446282d244a7e4ecb183b0895ccc292518a8587910b3044192d0a322c5089696a13f4a48e8c125a50c45a8a454a994908ea8a9588991e938484a325a1e4508531822d454d1526e23c5590d404cd)))))))
(k 8 31 0x12719a29e4349094a504294b9a8626a818458b528249d190a52a44347f12b206514c11292826c83b9621525c81c5192a21843c9432d65a43688110a274a08b925a4846689126a1fc60933132284c90c92265188d0cb23a4648d88d1721dc5198a1970ca2c45495d13224d1328a28c48d8512146cb994f2765a4a4941145474958a2a322e4bd05887d12323c8c8c50b8a624e97629e6081bcbb1262d84095231a4b9211220fa5185da3a2344c87f24a8a8eb)))))))))
(br 147
(br 91
(br 128
(br 144
(br 159
(k 5 11 0x13d4742d4bf875a6e9a8ba9922de8a82d53523aa290b13551ca4955)
(br 142
(k 8 22 0x3488f26e5149d9690fa1761d65e8548bd29c608a28cd1829d833b12b08538539a630432aae09f29d531872de2ed490ba8892f465b5e10616c4a8ad2922844b9371b214e69822cbb1f434c6f0a75bc2244d897106364ab93d29258c3e88f1965e8c163c2ae668d30f25bcc39491422d66087d4a455ca48bb0a10eb6647915a334699630a114a4793b08f1844ec8b0cd32c284664773040fe28c9f12e22c4d8b311e4a98626a14e32c7587d1815156b137524a983653712a2b4b09152a634cbd96712e3ac4589b07f32cc318214e5249db0eaf830e3390222c399751a65fc5e8c14ac4dcb388f14226c1bd2b0c136455d771614eca18658eb1823f89eb4219620c6089b4d4555294cc1169484698623caf)
(k 8 24 0x28430ccd14e23c398478b632c13eaa83ad6f2843047594e5fc13ea491611e1926199613e30e304509a530a58cb09235bc9b97f4ec55427cc11a61663f91315532c254bb0cd23d5d089a8a3ea52252615890a15d4196304770d2285151552461943a8aaa924ec56a6615d4a4b495514a274bb93328e2a4af92b2bc294b515516a3ac478690fa4f4998af2f40f21026c8c930c5e88b22a5d45489e85e94e75815cc12f642c2f8608d2194648609662a45eaae12930c2953728429c73064ace4dc858bb0ee22cba90e14e30c7d0bd14a324cb0a52d436452afe2525786597f4cc1d6658a726c18251caf1961d45288117a1022f4d944d35)))
(br 94
(k 8 30 0x4dcaa8a52d215a304999352922a4a7a3a4f43ac9aa5a2242a48e9021d654c9710611d3aca49330c216c4193f2ce5189f8de4e44dcb50eb282205131c21f427a4589b9825445498d2624e4968c516a554a4a464acae9052222bc5d88f10b08f1fc53853c8f1a44fc5515d1143083f96a5f43329b96725616a89aa60d27588e8758fe9680c55d1064c44092d2ce5bca482a88320a8e9531363e8408450452ba398408d88d2a98388451662a45387d0a34b455039a6a5686707f26ebe89ba9226eb188e85a93647b0e2de2ecaf083304d9)
(br 89
(k 8 24 0x4fc4ac4b4692041fc772ce226c188aa8e5748585ec1e49f2051104f87720553061d4913e4fc814ec658b78cb0ee63cb393f30651c9c92316715c8895d216948a2889a5a124aa8cb12b1fc2d92327a4549d16f27e256309491962f99a2645393502649f1e4518530d22b45484c92e13a4d84c8be1964385accd1861847f1820a14d4438572a6539b2116116b391513229c5483b9963844389b23c2feb993f1414dc1dd671522044a93127a26a315490cd2b44d91513f50c5ac65a264e4eb)
(br 149
(br 108
(k 7 20 0x50809cc31fcae81107a2165a8398d20e6298971824cc6985f09b93e53cca92d2d25dca39411812168286198525a644b4987102504a793347545030d352b2858c125a4fca395f19a22a8894115e1956110b2de184608a554c2d48893a2be8989b)
(k 8 30 0xfe53c254888ae1162d8cb334514691424ec3793f312266608609621155248d09b1865acc18b527c4c8a51c208118a4e94906316ca293316aa08b7a6e2764c49b898a228584fa7a16a9a845a0a08b0ad0d21ac4f8891944d81dca512a25c3088893640826d4f54c2049f8c111a294a304593e9d99a284204cb47427c730608ca254529471320e14549a96a274af05854513e524a7a3a6844a88d10e274898a115e1ccc48b126a23a60899145384829520872a455ccd1822842f865ade2d4888b396f0be4184ec4f51c2042050b13a4a84b43f14217c888991c230cd59532ae0bc6b09d149335330708ee4b42051d1861cc888971bc0a92c488a2a1bc4f8c30a9264468e126a184a091d2bcd3))
(br 136
(k 6 17 0xb513f15d08114a9f8d991e6c89fa9228c26a9b8fe0a6a9861a6227e276619a60cd2049509ba5a4e85d90b44c32caf1574a49f)
(br 154
(k 8 28 0x3ac2921f51d03ba164fc8a86b0eb22a52496821cd953c8f10617642c8a996698658fe548758d211e32ca10cb2bc514e114f1d6528514e12b4454c30e109542c6596a4f42ec7593623a60808742d452a446a0a0991c2548af2fa4dc5689b1163144686925230d1309b0e61c42986b0fe20c4588912e28cbf8bb26e28442ca515a14253c53ca28890d619c2487f11628cbaa162e64d88319625c29ceb0bfa16b398622a4a83f8b511642c5198a0e6548a98eb26e6082d4d31f44b5131c223a44caf27c2ecc9)
(k 8 29 0x1731572824dc7598353cc488d2ea2e6aa8b9a8615e454b116120c364a528e48c6093316a137292a08cb2e64e4af8af14a4ec9492d10b3561a69b8d599a1d44dcc503e99617c9694154c42c952523048a875834cbb2da2248a95514a5491e2d654c2169b953182a78952925ec2b86b6fc19ab986b2be4d854a8614f33427cd91462bca48eb2ce5ec628c12e62d6a193b5bc59c834744ec314992d4a3823d1d0c14dcc194725291a7e06ca8a20c3c98511a284aa85315a8e8951822c45a94e19a254e119213650421cd341409732c5d97518a4dc51905504508af0cb3645a8c1141254588a51925648aa261294744588311d32c828994f419a09b3649d8c127c699051434553f342384ca97d2523255d)))))))
(br 130
(br 108
(br 148
(k 6 21 0x858608b927a50cb317652c4dc4ec4b9665ecc28bb1365149e85991e454c310b5544dccb09744c23a9b94f282514418fa2865786115129c99919)
(br 94
(k 7 19 0x574a089f16f13e504a28b942c6657b0a72cc338c3a7614a5d84fa562568c8478aa4745149b15d2565848895e03e8ca9b83e9022e4a285ca4628a9e8518bb42c0faa091314726ca19111853f0a2a824cc8e8450de1e44696f13e4dcc1)
(k 8 25 0x61ca295d2824dc5fc5fd3b42c6354f0b92bc9f0c1972474b484f94f13658441a165ac9c91116150442d1324a9f85d92b194bc84f92514a21c5785f2465ac9d94313620d5105c9151422952b51c18261c6994127e6bc6b10e5ecb388315e15d4fc4483e8b92a4a88c151413e95a8626ea78958d31822f826e9593e368bb5bc1525d89715e4ec4d853226478504bb1725f40da4c9966848a8a792b0a122214aa8a6e172a09231322bab691505d5149f0a1176308619821829ea6a25615ea29374cc2942a24fa4a4f4a702bc9e8a327c3b8c54ac4646d142234314810b91bc60832c5f34c32d1310e4cc478a71364e8304810ae1946649913620c1745089286f2043a92e12e368379520438a153c929511bc4c91906f314a30959025147f12529c13e32ca52264e4a28c128229c4b8b92744d43f8b923cb3)))
(k 8 34 0x6593318621c9e93b116254c08b906b204aca56504ab8790ea584a892915729c47842d1527a494a096f2ec9c85c95736c21c058a2a549a62249c94f24a544a089f2bc5bc5f0de48c152658b942c3591313629c4787f2f64e86993509d4aca394f444222958a3a76324628a0a1628eb99292a24e4bd87f13644ca7a7e0af13e4fc9d86b34c45483147444b98c32525444ad3918a3248994614e5080ae30c9a89b5151514325617cafaae13e2bcb913a2042669592313636d4f12b4eca083b94e5ccc10a12cc9b8bd))
(br 136
(br 108
(br 94
(k 7 24 0xb7813ea5a321849895f54c2a84b48caa6408c3a7e1021364798703e91e224b693114a18d192425d88eb6624abe8670a516126cbe91d09c2947f052a9e59c9095f27e27c3193b1792ecb786b16a5044b48e8fa2cc294a712b4644753303b8e62cc3692d49537089a7e7584cc3793529625c9f93b26210ca194711944d532bc0de1e87d07d25ca78ad11e24a4d88d26a29cb9)
(br 89
(k 7 18 0x14c13e30ca52044189f90e1843ac3ac4b82f25620cc393730c9915506525c9b91e0ee27c4b8b911e2649d0189861b4b10349d65383789d14e1624182e46f25a4fc949151626cc53902264a312d46428c4e88f0a3264c509a93f294538529d627e6288712e48c6589293a4644dd2b0c23f8ad)
(br 79
(k 8 33 0x9aa16135216455632be37ebf92314a68c9d98b0675cc66567035a6a224928af2ceb799626abd9851255745c8ad13126c5a86589aa6ea98949060cb5bc9892323a564a98b950c1969f8c32ba54dab1436cc8c8c981863994f0de4fc770b6858858a62e63595f13f1514d48c97727650cab95f2ba2245685c8be59ca78535bc0fa28cb920c0e66189b98a2743a8530bed59551372d42e5151511155854b14f0c55bd5315d22a9889b0cb1121065c95e958628b919a20c8c89b1961ac4e8eb23c34c5a8a58fe3aca703b94a0cd4dcac92d0ea42ca09610fe1f4cb1365448a8970da2d42952906923c588ccaba6cc5784ba6209b205430e6464bb0c3151494478bb12529c4d8892da474714aea2a1961b4b691d1064547f1152342759d09d4dc2e4750958fe14a53aaa1a65683a87313a2942896a13a13ab787516aa0832cc30a529c5c8ad4d521)
(k 6 16 0x44ca32da5044b93713f494504ae93a172ce8bfaaa2be3ac618fe2264786686914a4d82953729c4ac4da2a27e29d43))))
(br 94
(k 5 16 0x14942ceb0eb28c28d1d26e1d64b9252ba4b44791915e224628bb)
(br 117
(k 6 17 0x8f065a2a598658ee24a448aa93e2b432d4f12514c4d8b519a24a4fd131492864fc8594725434c5c8cd4d46d919)
(br 140
(k 2 2 0x2752b)
(br 102
(br 89
(k 6 11 0x9495d186186a892512e2b21863383f93722c908baa7e11628cc50a994a9283c97215d2d289b0a8586584a89b13ea792512d1841fcad0cb1ac11a4fd4f27515)
(k 8 29 0xfe89976362102bd9571294c50b1060fa47894b22454b484dd0b32c9d86b1372d432d6f15712928cac94114a6ac5a84dc9483aa9a8595716a194a085aa5a898a99615a45689bb1a26c27e9496925a988ba93a1029284a5375bc4785a832c47a6a2d4c2883136574899322ec528655444a44da861354c4a184e99642d1509b14644cb927c5a440a8e29e2864a4bc8b92de5342955d2d214f4d4529532baa88a8a6e4f88ab06196a3a920d609d26a11628cc50d22543a93e2a2aba1627e5742056f53c0bea7b0657c57824a85a6e25c2049b99618c13ea895d25a495130be20c7f14d18aa38b08b929e2744d8631968a88596a9585289508615c2686308592a0d64e8fe17c418af2522ec3792317223d3310b05297b6549d10b2e44185da2a4d4a884093325624a8598526a454a89961764548f0aeac22b4a19674a40a66591d11a4943f8b92ce4ad4926e26e918859372d521))
(k 8 24 0xa7862a6a13e658a72aa4944381d43996d23a2554348418a9a8b10f298865b16242b38629214ac09532ca595f12e9585aa422349893a29e4d4908b131615481054ccb1872bca586f2be27cb50998d6628659061dc2d5250870a6264418c50fe27c3b8e623456931102474db0c52ce5184d8a1a42648b9028cb914a9f830c47a2a4f8a72ae51c9984545dabe4a44393f13730c45485a921292fe3494e26e4785289b93e2e5250538d2a1a420bb16261a5a0b127c9990b28e45496890a4a14e9a9a930a1b45688709f4ac6596a13132c9595e2562565c91d2624945d93336657c3b93713e112579b6698b3))))))
(br 133
(br 159
(k 8 25 0xe5604485492c2a0850986356478a8b0e5e45a8a4b1e17aa795d053cb9524b39872ee29ebe96b454a988a8c10b31d65094530e9485085e9d69b89ba6a2524ac9087596661c3ad6b4c413e525151d64d430d210eb2f44e8c919a3b8a08bd28a898a682f44ea82454cc8c9514ae97f2c22824c96326a2824788aa6254c5f4bfa5219ab48184b54f44acb39860a93353711544ccb025cc32cc8a8be95928a1362cd352d24dd4f09f2b453c9b9691026589b89b1f452c8ab0a13e28a94a822628983e95222aaa88915526a584a99152d629498a422fe15d314a594532294a9a13227cb517f3942d44d97a1b7484a795d3325a49ba5613e3265a54114d294b697d2ee52cb19530a2a56b58958c8a92a78b4a6a2de72895a2a1cd5ac6a57f1361a95ad695e40615154148452458d4f4a51d3641415144c8c91a66c5672a25b4b19592aa242d19152f2312ae95329623c948a2ac24d53b)
(br 167
(br 138
(k 6 21 0x2a44f88f12b5648e92911613561caa92b0be544ba89d2b23244a88b09d6bc5388f1bc364d31352522344c8cb25654c6491d5245643c9552c22929491d0b659cae9252fa5ac2cc299b244d4b1551d67286589f2922cd81)
(br 148
(k 7 26 0x14915a2c4a084d47f4c4b3364365450b6284a981723785098629c4a9662c4468892661f4c10e64f44d8514c10a13644f4cd3ac4784dcb312a16c9995332c23c6697613eb18b514527436416ccb39414d1a4eb22c26214a6c8e50953acc38c11729a93d34c32c5087d2821cc6089d1762d4b989f1d658c4594d30255d13)
(k 8 30 0xbe8a283954516d412b24d40e55245289f0fe5749aae6b78c32d21dc9b8b999a54c13227c519d61d6a995d1624ac4e8bb4c4394a10cb095a4a32d490be204729a60b5524728de06bd492a41bce50e55cc26c518bb2f427c7293a54c26c5e95314d2de51caea56c38ac9412de21c5d96b2e65f447a6e2ba54ca48bdae6394c396611e4ac348750be394d3494468574be8b9494b596328e5bcc296d3124cc1522f45a9132ce574ac91e24a62495983226555372faa8979125524a08812c2234a28e54d4d91822545740da758b519a292544d92f24cd351ca2744cd452265854b14526e3346989f4f46495706712b34c5a46c99a58c26a6991e1b228cc10cd26c2a4a70b326a524b19611631fc9e9960ee458658d311e2cc9505093e1a61dca932229c6093327a22cbb09b2f44ac3649ea8232c32d452661fc32d613951d)))
(br 79
(br 191
(k 7 27 0x24a28214126a52551102928b9a522b42cd61364ba96312522c554929a626c2ae5ca2a0fa34ca904ca526586991e25223c3993d1163048a89b17a5d81396a0d9534a093a1a6274a72262ce758a58a73941f492895ade2264596109d57444d2916134c478b514e32d21)
(br 199
(k 8 27 0x14b3024c4b98cd136928509a6234c593d1ca24a5e89291e44c608950cd2268a84953525690834ccb4a42843152b2d417ab391625634cb79632965745296713128a92840a4226c899861312c26683689918a2b4b69452c2574d91765f46094917a9b84d8d32522e4758e52c44ac7586652b364a485193734c3ad5312517c4547d0d323c5e8419364a4b18e50d34840fe618d332c45a3a29622a3ac4599b30e252698b3136b38698b3494418529964dca7)
(k 8 29 0x32c52c5086f44cac8d30cd4942ccd90bd68c3658b0bd1663655703056719623cb33162c45489517a9d8485674741b2928cb0569b259a6e047a6e9aa523943942b53525223ab094933a3045145316a1fc3e88913726a2645d8c11d64a4668494ab9952f664cb196b352614d930c729611372f4ae88b29acc8b39376cc475411611cd4ad2105ad99364b189d1163145e8e52a64844191e0d34ac5e8eb2544ac2d99926c137495990ca27419d3b28a23c664d30fa2c2d9892a821764d89532d6f0a10eb1765e8d30a532c9b94e2ce2562d44ad255bc5392923a8a877)))
(br 183
(k 8 23 0x1bc8a8c328434c514c11ca5745a51513a6c85cafe1669b8285692829a83987f26ea886c8d316c2d4cb4ac5e96d29a23c09d1460acb33645487312b1461cd370b32565e8544bd2d44ac5a8674ec4d86597622c485151a61661bc17cd93952505987f22a958a12b41b29a91d26e22c5e8cb27623ca6ac21ca2561764948f504395590eb1fc132aca2a1ca4542d8ad256588a50729365e826ccb2c2a68395252829a8a09210c13951d08a8d6394d305d4dd4901fc72a9214caa99626cbd8a9861ace1fcb30608cd2cc4d9913526149087316a0fc8b15a22529)
(k 8 24 0x4e84b9b21d6618950b63245d8d30e62245a84d4d30fe2545893316a5747295229c474bd22a1523ad211252841a69b8fa1a618434d21133394648951664c48a9961d60fa494e526c0f26c8bd16620cba9371163ad131290d916a0fe3e933116908a5aae4ec21c61a922ae448e512126c058419964ac22a4a47f17230cb388b16c0fe598a513616c9989916a2967299b2569e82a4ab93b2cccd93330e26c2d92b4742e620c7f2664ecb392b1bc2544e9a618228c398d31122b44d8b90be1bcb3839916538668658891b23ad1d13a1cc5aa6e151166554418d326651cb197b1ca484c29b259c348b92765244d9134957f)))))
(br 153
(k 1 0 0x0)
(br 137
(br 163
(k 8 25 0xaf2820fa504528c90ce908b32545c84a4cb2045fcc795f55c3345798a0c1454b50bb50c5882bd154ac1573052b5644842ec4694110265952123304579294645cc32d154941829593f6045e8338cd16611a58c579520cb2a4990608a929ea988d02723ea42a294f2da2ccb0931504bd00fa90a825e82ecbd29ea98672c221c618b322a8c892854a8a1f4a50959525894304da7e54c54cbd56426ca79720994948c88f15e4c4468b92722d4588a52741fc90a526c84a470a2a0ac2194f17a282494bb36c4941991529a48c4b95f125484eb)
(br 94
(k 7 25 0xaf2a6025caf514bb16628c4189282bd7d28615d451064d85d9251fc60d6b1451514e55d15115e2be5d8a9a4a2e6608ad30a53cb0a6a2a64dd2b141264d91352344f8232a09b227d231511325dc4686914a154b69550f26849c98327e4d4918b93145dd590d9159495311453ac5e475a5a047a42a297516a53c968891764c45055d0eb564648e16345fc4793f24a2e54d)
(br 138
(k 7 26 0x2a41b211627c4a87d2045aac210250840a424c4a8890a8a102be8988a11524c8a79729a84d44794f2564c49932c36475b0219636577183234234af15355c4d422c4b4b527c6c8af04b49f30e3488f2a250c3a97618912e2b42f8d26bc4a88111e3f82bd432a2d6848c9f53c27c544cd2641169091a5dc4d4a798613230c32c75a9e5986d9354c5290b31b61614fd2d1292bc508c30af32c959621574846096b2462649494f256648e1)
(k 8 27 0xbb1ab0a30a9265411861a4958752726345d9372fa5844684fc3f90226aa88692ba1f428d451762be5289a95e2d5213641a43146590236cae8951764e8b9a6226a5145289925a9181fd251862546d98d2464fd5929a384648649353044845da321d60b32a6a08c115e59cae9312462ec8c92b364b106ca4223c2545989929e0bb27c598c5196234349312421666ca6a668458a08b304a8fa4f98b10660c528419866686f286364ac89918a4b5570479b25089096a36c36c909d6026a4a94d11a1fc2a8832862b46908b2944d99a908c51922645a94f08911a26c648b53046d8b12bd29))))
(k 7 28 0x9494315323d7b1929684d15123a324cb054996cf8a8afa57c5456f1312741f4a10a10da5c82694e4ec3252124a3ac708ae9312d64b49298109a6a4b08ad16a30c4491925653c658a727c0de484589792ba1f43f88324a7289f26a4fc5489d1b65a45a8a32bca28772ae36515)))))))
(br 87
(br 101
(br 106
(k 8 33 0x5649589b29e5bd011921dc4885d11a524588a91a68a8c50aca2a2646193e0a914a5444b96f2ec3883909a1a46494716615c468a11862649e8b54d4a69412664644ac5889f4144a8db1332b203093a2c461899414274710b22d4b79690bb1a62d45f4b15142a5610a96645149514753519142244504928af9194ccb780e56f5cd21049533485550258c913e4e97d10e174528470a8962a38914ac514248b54b457410ea38bb2665052108e4bc96a7a2824cd490c94d42d49993d1164d4b48c30c33125149e95f1764cc3188b185011191622449694528e62a060b3454898db11a27c5489513a26c9888a96253c3b8c50908a945497976534a08a48c357c08eaf98725e52d19097a9e65cbf88728666c89987296828fe0912425da3a0b54846d9192aa5049e93f2924744b8952029489a8b51b6484a7)
(br 148
(k 8 29 0x951762d52127e0b5a4225469202574a493f27c308a71353144e84e83496a888e11322c452859830ca2a6a05d4545bc45912909410c22d51313a2864384ea7e4f41a45a95d2222742b92d0fa53ca0959266186a3a0220231453d1525a5149a9410c2a484a93266813e66a025651d046a6a82889830cb987b37e21c1454b44c528c292d2baa38bb14e9a93328209530d210c350c1dc19471286164b987b11a0a50ae8992f0ba1ec539332829089b25c2cd3f0a9a865cca093f27c222a18b520c5891d27a524d90ae89f3651904c9512624e49d87f2e65249e9455742356b25e3364c54f2f2304538832665048e9213940fe25c31244a223044d92f4542194f2624cca38c914229ca089f14a474829b620a444d3)
(br 78
(k 8 32 0x4cc4cc9e96f04146d264628910594cc9282948554c51c2c55d624164a70a52d4544a3a9a0da2829991a166b7a328184c9b20b21c84c8a544c668a09313945352d22a09909729c5892b2ae4949993b4648993d22a6488a9192fa4a8325134fc45501018ca5064a8eb993d04b25c419012668196f145202369131662d45489522a9088c8d90ae1fc468452822648091524244c9f12520a4f4cd94f2564b4588bfabe52c899b605aaba4c45750112225cb697d29a5545d92540cb485bc44a4a6c85bd2548451c8094e2a627c5295f35a16c2646d1064843f8bb2cc1b29299a0a528ecc8c920a6285d8cd166244a793128e1845387d16a8a84b92114a54d3307d28e1068189f1663349089714e4a8aa94b0b14ac4f93b2825344690522653c9885933257c909b6888e1)
(br 71
(k 8 29 0x9090308b224194a90d92542954f11518629ca493d282b98819362ec29e819622226986c89e8952c48a9134646486484ba2a294e51251524048c969414294818a893524a888b510334c508829524fca489899a1327292123a23226288a2a119394a499220a5d89b092a06264729121734645a95529616c9f91d22a29e889620c52cc364a509a15c50921176186285151110721ca5993224244853c9919257c7713622a484829522c51354c1fc4c42a5013644d8d314e4948c93d26640ca689a9012944494910148444cc5045a028e8bb0b332424a898aca327285491320a58a8a0a21842aa3487d2661e44585296a265110d95042950127a2840ee9aa4226c4484042e95308a4cc3e92111614450a6a504a91134646991d17623272861a9a1862d462a062722d4a495528a4f42d94b23a5cc8a9132c427a598bb2068288c992b08e1)
(k 8 27 0xfa04b9b24c8528b11f4a91821849e94d23230c5f46189127e564a692d176474950b127ea08b508a8a5414b30bb20245860a92162414db06c9329286099214a6684c9ca2b22666494720a2d4c487d08a4bc619411b6264294a89412c24e4629b10224cc978452c42c52d2924f49f935202818544899764549e90123a36c5a8d94847086c881a3234c4cc6c83914e1749e9624b44ad1501f4d910e959032541252de2b93223452a261b23f85893d2d4294ac9034046482c553304494bb13552454d3f081992728284539ca40c9d93d20250521022d2b4542de6caa62068098626a30c528454a94148c88292a8e89585bd9312e09c439312261dc21d4f364bc8a129629ca49032a22069093f05896a53c8b17634d111c205aa264151522240c3f8a536c73)))))
(br 109
(br 129
(k 6 21 0x3789708e4b4608bd09d2661ec34d2111a264a48a50bb25ca2890a7a4b4588b517a29e8d850c4751ca70c9222af8538d31aa8c8648b51822f4219330ca1cc6a95f0fe51c5f)
(br 158
(k 5 14 0x34c4ed1b29e1a6929191053242ec8a96626c5e8b12924b45a921)
(br 94
(k 4 12 0x8985d96644454a36474a192b1362e45a933)
(k 8 33 0x58445a2a4b41fc454a097694a2620a4f94d26a1051628aa624847088d14a47400d23ea2650cb48ad574b5981454bb2824844694d23a4ec52a3223644ca092d26a176cc83ea42648324469670de51c4fad6226ae9362644152509d4cc4143ea565243245451344413e29d150ba544a38239624cc2ec8711350c4552111a2646489b2565c85d92524246c265111361943987b25620a4948893a2944f80a6889312524e48e97226ca29622242e59d12a4bc8c92d34c15528a2344cb36294a58d328e8d8952924c43f8a924a564a69352864ac4d91d20a4cc34cb153c13a2444a91512e21d1b13e4845292511a264b31130898e6544508891364eca694924a589530de15c9982ea222e44e8a716f1c21fca390e1364c8b314a5a8488489a61471364a45d84c86f584569570ee898971a60b5484b314e24a415312964d51519b1629680da14ca91225daa21a649495a7622664853a66524d5))))
(br 105
(k 8 30 0x1360d52544ccb115a2944e89913e4f52b0b115aa285f1252ed0525223c2364c45d89f4146a93d2524b48e9471369a88294e524668b502c44ea8e28e82861ab29586f3064a4218a28e116247426c2b9aa4a49f09f33446ca911d1529984a8b120a59cbb06aa6a478708a929d0104ec57cbb19ab385b0f68089b2562d4a385d14a46454a42026c270fa1e4bbade25c4385f13a10c668894ac4fc770574851114302ec9f26d1907612c8d9470c61a43b9670b11ec4388d2d60c652899073276618cd1472d49a853a221aa18688a020b54ec5390617644521062a360b146c829972825544694d26c6a8889190de414488691aa27c2b88d29e2649d1bb1dc5144319a13a908528be07661a56030d3b2a2ddace57cb195335660ccb9472fe14cb998b19a354b58b50a72ec4189b23d030a9222152929352664748a8d9252484b9)
(br 97
(br 129
(k 7 19 0x6aa564ec2451920a4949e9971dcb7880853c7f2de202a396757cc39112cc54480b36256588464b329e40573065d474ac9788911e90812d0ed1b28e54c88b5e2362cc7b24223cc397f29c28e8d9211125ac8292523254c54ca725c5ac95a660bd91e54ca295f53c53d732661944b9051aa484bb)
(br 106
(k 4 8 0x264509668a9051211dc4f8bd)
(br 141
(k 8 29 0x4b8628ee28e11a8a955142304365052724c49d91d057ca13646286c8925f44886c9461bc5a89710e28e60851c4385e418608491fc1148b4ac65caa9055e415cbcace161365290708c14042d9632f259c949155241f41d8c532e2b48f2540ee6c8c104c9b23282be6ca26444aa9572762b86c99a202988b0aa60fe929190c114a2645088b08d1c24e5510d9404364510509b2668850419b2aaa5622a9e84ad470fe22c668770f61b25288d11e628899474a418280a9222254c37880adeb38972cc44412482982324b38d92c43644153529c4a4365490b35ac4a5130b354ca088f25e57c4a488a8e24a53a9e1661741fc57d6f26260c95852a021bc23c529065248c895a7a6c859856a02444ae94e25644c419252024f49d8a72c6a389d8628835448e96f11e5249893d09528e598a894e25c709391e42245991927a5149294f1825a8852f437644ca58b192e294bd10e18c538538de14cbb)
(br 148
(k 8 30 0x4442d501485431622de6c9470ae414a787711e29e5387b02146688d2ee3f96725e54cc2a965144586caf61b2218a7a8e484b78a70a74ec5697327a30415a4f5af25e4e43f92d1325fc528a726a8091d052d4314a6c97b11e214ae935262404458458fe829660c945405723c8b0921ecae8c52226683f8ca0bfa96598533365ac1d88f364978b144c07715a225350ca454ac97d06951c2ae2494a8994914e4fc9e85389f50c1b29aa0a3848e8c91625d8899052d622d19)
(k 8 25 0x1c21614acbe87b2a24ec9e933099454989b251c9685ea4a20a16ca19411c2809490b30ee4584a962314384cd08b4740cd44c3da2a1120f6a7919072414cb9ab2d65e93307b29c27a539054ec2021d8a590522244ca997b03e20c7b06698a222404d9036258809160cd22c7f11351c4048894e5991e26616f286888a192b11123a418a9a965e97f14553c28515292404d90b61ec17a889014849f8a29162224cc8096a03b3648f1cc14a12a07b44c1d91e4f48e88884b0b619c53a9e404378a52f42994924228453c378e66c882a2a18c22647916121444cd15312a4046685327e44d432ec1763845989919a2d4454c514aa2854c833649f)))))
(br 89
(br 106
(k 8 31 0x80a8a9083fa6a46ca494d1354e4529252d4454691155440512d41fc394848d85b12e0a23785a8d2564a5a7a28ea085a91610c548909922e41724e49d8bd152254429012b261ca3a0620251c56a8244c4e88093e2268a9760bb46c8998a116988989034b42061bd4127a1e4348c925a2f49583150322c9795316a24a8aa320c096a584b49552262545494125a494610d22945e8b926210c8c93228e2a2264459732b24bc9a8a111927aa08b540c9894b53c2d4a094f27e5252923a2322822a51b2f64acb09692024c48a85b1462844ca0a0a52ec309212823245c89914253ca7)
(br 100
(k 8 23 0xc50b92325d8a79672824d51b25681890a221212e5431195644452d105304445290e14542428185ca224a4cd05da0a29c66a7a24a2de8c98b282524a18cd24226495aa60da2526689124a484504c122a234b592b13289819aa08a528a2ed1b0f2264828a71823228a8e126a18290a0208c83d9164944e4652442445d08a334bb0692142c9490cd4842ed412022f43183095a202468a5132478b585f4a392b2451529a29423c8d0fe5dc9795d206504e5)
(k 8 26 0x1bc5a89b4444ad7725e0ca0b53352944c1bd1d27a24a828a7a325048190104449f10e948b524a62819a378d222220a18a888bb494a507229e948b90c52d49d06ca264a44950514f44480a3612a122818438c546c7292110a2d4a71111131bc334a50a746c8a8a91ca468888829b229c8088507710e194809132443891e1844048184893919a8d92110a284728b522c06929c4ed392c22e4ac94d26a819130512626c86ca8223220642a5a1768e8610d914f0f25389f28622c9286110a8888193923227c23c650c254c9585ca264752106d09b222584968572326c93d2d45aca393111e44c2551114a5649a88da3a12a2b88dafa1b2b088d24227d01052a2629c5a945394bd02d4d90b520a2551b23a1845ad012f4628b922a2264052909f2344398214a23c10e8099a70841454513286604064712924b446d3d2c24c423c89a0247423cc189f23a29d1123222c428b91533944697a2445491525227499)))
(br 137
(k 8 28 0x13513518a2e44e88511226c9693112e50452a5223ca399a46c6c83e82246f0e21e49a8ad12e6c9110f62ba4789aa9e12e529010a8a822944b9672ae2a2ae90146c4f97a20a8a82b458cc512a604ab92d20a2749c869574b799530e51ca084d97a6a86c81f4d906f4849697a4044f9150da96723255c8292f28e8a9aa284a90a0a42202545050721746a94d25a464365111722744792919a3085e88b08897a3545286913a2844592d0f63047d2ce404a69592524542e9621622f4908a539428208f1743792126a1e43084792e5e8a51226c852a2222c5082e9ca2e44e8cd13e45451cd54942944f8611ca3144581bc773544b90e162097464829012f4ab87919a2842f4a38874848a85ea4a1ca2d89d2d2244c9)
(k 8 34 0x888d55a4ab92d12259ca29252325749795328e11e0de0d26a8c50c28c93312a13680892a2225c508c120a2e44e8910a61dd032521aa23c4051b222588589530de24a828b925214cd9057c9b2f46a8b913a4a43b94923a46c3d94b17c3653519a28a7286a90124a5ac8e911484395150d521c0ca908d50af97a8d88da7e4a41bc9d11e09d40ccd101304589150f621c4950502665154340c589552923146693d2524d91b22a4056708516440c770da4d47299229413a0b3a4a2868c9112742e88908e46c2e646d470fe22c505012a21ec97a9e648c112a23d031b247454846d110d9414bd88da8a12e1bc99852a4a44419a06222a686ca3a23a445492862229097a2061bc548c121c53c8d8809212f492a6a13a728634e5454286809aa538809c222227e5c8e52062c48283949b2f42a41c85b0ce1dcb5931162254429290ba404d509b20a364438e52963996714a2749f)))))))
(br 105
(br 149
(k 1 0 0x0)
(br 159
(k 1 0 0x0)
(br 83
(br 114
(k 1 0 0x0)
(br 129
(br 167
(k 7 21 0x364aea9a232ac9512724c4a392d23652432c3793262c2d4608c51868092f0488be8588d16b2164e4a28c11869a82c51936c23c4e95306f4648d8c596b2366094515a2a66188da8e162304a293d42c1224e9b6828928a9016204a099310546cb588b246564588bb0be36cb9)
(br 161
(k 6 17 0x1b20b99229ba2226c544b7aa62d2a286c93a1254153d27c978171112d22d42753d28a30446a4225ea388c86d89b27c9909f16a5fc9b88d2b22c4a393d28a808b9)
(br 163
(k 2 2 0x5292f)
(br 101
(k 6 20 0x2941b25291113d21c9284091131434846aa20a62b86c8fa54c14a4e8c60be244c9a164f88889d4044f4808b12ce4148c9252a24d8991211cc4645d91e31e4bcb5)
(k 8 27 0x14d2de08922c2d4532e61222fe9a94d2321a49e941246102529762fe6193e0ae1d8458d613d0e596a30c628bb31622c9f63c989cf2825349d85710e6fcbb95742c32661a362322366189908f1450992253d276828979821225a8c7a7225e9885aa42186485410b54445044152f48c30c30c8f4044bcdb1052c45257759c1194f485b1e4949c94910b4c42ba9e91a2169091113d222b788b0908de4d9371111234bc873160832429796f3160ccb9afe20a588db2ee0fc809356bc27630c889015bcb591b2165fc608b516218c458db2ee4c422c2982f2c58165cc404bc8864f8365115dc1d8b98d62021f92d13b5bc60ca993b4648d8db4dc4f49b02983f63c5a8872e497b3e08b08914a081294ae8a61cc62cc510e5049f2369b83b20a2e427a52a5e2344f46b09f2b442cc113613620a4c49288f10e5d911202504118c11bc5f)))))
(br 167
(k 8 27 0x28a8a84f90b474b6a92554a695d25a48c529930be4bc9c92920a4f40cb455af16a304ae9510161862648a8ad25202c6096b0862d45d8cb404c98549d60a90e642c9c93d4746a929081454758a2b262d49f0910c118a2b4548b535e808b90ea3ac8b09f2ae918608a2996828548a12c259ca9826cb18a33145093d2623051515a23448ccb1223ac5a9291726c88e94a36d3501dd7d2a4a895d326294979050ea1a46c8a10be23c94a3614942c5a91d13a46c8a8eb1362ec528c30d23644f92d494a1919)
(br 161
(k 7 19 0x20a23a1228284a5211a44c8ad18a4f8b11722026592d08c8c218a242349192024f899b5e242bf88d0812644dcb115a32c618919728880ba94a0248cc10174bb2463046288d16a2c44e94d2b2354928db2324f844a0a5492f)
(br 109
(k 6 22 0x2d4262889490a622459d3d2de5455f242474445192ae51c13a8887727c4ecbb1112841f92d09e0bb27c9991d27a9b92f)
(br 140
(k 1 0 0x0)
(br 183
(k 6 26 0x2b51d0a908b4dc4d8d51724a456881151524a393322a304a293d2464741864ec2b5114dc8288d1321ac278a31d626c444cb16a4cca285aa2a1426a9632a61bd01105255351234bc2a51b)
(br 144
(k 8 29 0x408889862020ad4049e94929a2e44591159c9193957c444870954743b81cc408ee2343a90b2c2494224a51732b40ec831b23ac4a51111122c9e84d45287524a544a293d2ec568a62164e89b27c13e858ad30a1bc5c91d30e5157f1372a413e3494d27a5144a84fa165a894a2a09d1dce109f089444a4931149262b091523a4f44d822a020a527c5330e2542788d32c0d21cc9487d1362a46c8cb4044e8b91024c47098208f2b44e97f10111e50437873186494ab91d26e21c529760952ec9f14227a5c880a2a2a427cb535459c9a9772824a4b194b2761b4ab8952fa2b4d092328e2c2c78d92a64948e8531292252f)
(br 55
(k 5 17 0x6a8e10949111b24546a8eb2464748093e21d350a616730c6089b16a4a8a4a5e2ce9e92d)
(k 8 32 0x11e0488c7a5a1f454a6e4c4af8d51d626c9f06959ca28c135e5fc999471494543053d0c3495350384a942c4d9392664a4c29154749181a49f24a4450523613e304a384b49c8a92fa0d257d1d05f14c3054520a4544552312d4a47593e13e30c4f0752d41a48d1aa3853513680892931292978202548a124a0d2889290eb3049ba6a07097614c9f112354468b12522745288742c5a9961022224a4989af24a5fcaf8c513d2d48a89b15a4b43b8889962164f5412460532444d9731d62944391515a1dc929112668e852a0a18a46a6a2e427cd50893845891613e51410142c2ec4310b444a88a2a52414aa882abe33e8a885a622a2928eb27d3535e4bd5301764fa0257c548c14d4989852a62749c89aa462c4ae93316a2249491b28e2146c85095f2765b4aa95d2665349c8851b248d671354546589b25e2621cc8d92f41495))))))))))
(k 1 0 0x0))))
(br 83
(br 109
(k 8 32 0x4f4a391926629448a9e1bc4182e4a989d53c4699b2ce122379472ee20c408a53150316627c2ba6286714aa189709b1022e45a92d2925044391d17a5485ea4257c464b395311109190e27c4a85f272285052fe2a2628b906f3244ba060fed784fa4a67c9494714913540c918244c94649ea9e09d2453307710a2ba54d1112e6bd1504fa221fc948b348453c8aabe2f40fe8188ca9e5289b943474bb0b3a3627cd51231152d4a994b27a4a44f9372be6585551127a4945995f13e4a48d91922a474eb04d8a516a819352c64e4a292d29e3549491d23246d2f)
(br 101
(br 114
(k 6 19 0xa289d244224c929a5045e8a50a54a44747b10b4844743f09d5bc1cd191d626c1b24c8a526e4386489b14a25c5bd3725a5349aa06102564908c92a65255f)
(br 117
(k 7 30 0x5053d28e968b52ce5bc8889ea02274438991aa50d23296554132918c527a21cb394726652d352522ccbd8a694528e4d452cbd1aa20291a421324d525080a6a2a430d2145427c9094b54c0965e92e1352823552157c2024589e9822c4bc8d909f454968212861349488f24a8e83fa6e14f30e52c5497b26e588992523548e84b2be45519)
(br 175
(k 7 29 0x4d48092125a1b424852a221f44b81791e2244682cd2f284608991626c81634048293709e528c1364618b11323244689092e3b8204608850be5445087d1626c8fe25aa48628b323a51c95040a022cc709372a44849d17a29213a58470a7a85888a3222c5a8d5)
(br 108
(k 8 28 0x790790fe628550fa13e9488912a4544695114230c27c3f8c34142b84149f11e4844285722a1fc414a119c3144f040a0a454909822d44e85288f22a41473052a024b88281e47f4449906092d16a2748a87354d1908f13e232232529050469028888531418a4e8fe13a3e8628f618c2749b0ae21c1e4b1840922534a392f1425ecb58852424cc4444d88e464265452a66185285991e4b86186291e4bc730c5246284a08970ae5d8b504089d1221a4989011364f9213050311d16626ca904892340c3f846a221825a8a92964b49491d22a58854d2d32258c60951262534a088d24a584398a0a422c49b9292de45549)
(k 8 28 0x85a625244585e8810a61dc4495527a6095328653cb794b2464b42cc908a928225c6188d1322c45a8a51022f50117f1010649414049d0795242ed4327a0ac1b87f4bc2a291a9e13a2784052327c3985e96a1022d44709194a47826a404a49369095216a96a060b52cc5489f3542064f88197a2a53707089194b404618b10e64cc4a88116a6088f29e4dc96a5215214a0cc4b92d13e5444e8c940c137294a08c92664bd0317a26c4b45e8a525c3984b9aa5bc708472eca591d49409729e26e9198250c9284f952818458fe35448d2911e22a6189d14a828534294b10ba5043f88117a0fe6488d08e26423ca90471022446293328e2f4649820f227c2754f26c24497186819290c1454a592f4640a55d4368bb13e254ae8432a22069686923c40c2f93a176338998e62044dc5aa4211c2f47f15352c2ed290bd25d11)))))
(br 97
(br 117
(k 7 20 0x26a0fe8e8af89f42c928b3a222025e8598a6a22a7888aa24b417a9a98206b27d5315f1bc524ba91124a6644b92d2a228c999534542cca78ad11252c6096750c44485afe14f42d1b07717a53d3723214f2224649e99b1372c25154d2fe51cbb96b111216b98f226651c30e489472ea8597719cd589b925232534a999b544444a7ace2ce4b8809824b503)
(br 108
(br 164
(k 5 15 0x294339632360fe25cb30bd3045cd1508f14a1e49509b27a5149b9613129084ba8240d0114f494a6929)
(br 129
(k 8 26 0x14f0bb03b21c68c0b2660bd3737e176a382b1615dc23c3f1372cc53d7b0f613cb589b11b122254a8862af64dc508a694a30e4c4a8a8e5649a90518220a23664d37166254494c5182236809473564843769b98724a9dade5ac4d59b13b1994cc4654f182166b79ab2f649453c39aa25ac4649b63c46c7f1bc26690880b0e9783d9372d64ec1996737e5dcc792f65c2ce464448de53cb586311e66c218379761cd7f09b25c14126a4784dc8f1128897728e1422296b14159c318872ec0de5d8330ec4d8b3b5658c4c8a79371fc278c11055ec9783d92f14223452947222515215cc20a2985e86310c528810fe26c0532a6a892f6ecc5356232bd96b2761cc4c8b327c0e607727614d1111a11a90862a324f9392669b9af0fe1ecd596b25e26c6b)
(k 8 25 0x9a82ec812c626e3988f4844d55114f4b42055d09f45458c5ea8613e23c3f9662ba4d5591355040534d4468b90ce2ec4494f10a4f89b97a17a2589ab0a29e0d63c92d2764a84f8bd12e19c96a861215f496925276ae87b16125254ca78972cc2143dace888528bd0fe244509472fe50cae92f29e264ac9411454553d09b976176444bd1515acbd9291872e4a78b307f12c2cca89674ec2a89b9822224dc9541417a0de88a9e20c9e89720a50c2f4b90bb4849b05d8a516726e475110bb4cc2953915353ca28358ba2d608f54d1112c54c7b1675eca3854d4f2049e97a26c949152428c857d67053202479912f6494a792f2324551b)))
(br 161
(k 5 23 0x708d5027c31a02534a094709e908bb1362fa8e87f31e134bf8b91024b44294f23260905)
(br 138
(k 6 20 0x28a13e428952cc968a12ba2ec5187323654c8298214b1424449989b0fe23c6aa022024893d0b34148d859a162145183353c8c925)
(br 167
(k 7 30 0x1825145c88f2220b4a2251c85b764bca994126653460840992202a28408d7992bd84894a2225c9764e421660a0a1891229696d366574a297d262444588a510a4e49e8c3a3264c9790524a1828595146c54d6b40ccd85188114a214888202d789b3465d899af62666090540cb589ba1617619851cbb27a404828b92f642d732f45ecb59352ea12c3d9512de55ca29532924b4a388123a4a44f9661824748c905166af94b)
(k 8 30 0x81801da0660ade4051b2f65d8630ee42c4f93113763c2ed7303493509a18c8114b40430447811ec79762544288d1924045293926667d3740c6aa42236bf8106908e12b254c8297f040a36254a297f266b79823984a90309b27c4f08193e5988d859982182b792e10340427d211aa23c2ed0511b2cc7f011a060448bb1821ec998c940d214dc40d731364743b95f2362de8294610120a474c123603b46c8e93512a4c4b98b92422042a68091b1724cc70881a0a5644853512126a4f482a3a6088088197312a484bb0fc25cd517323c2049f59d2f11b4b4166254cf84d1025fc428b0840b3e4c49ba16414c092d3052917307f18a46c8594b2f6524a992f11b1215cd672be26c999764742ed3928e2cc96a4a17f12d27c6095323a254999212ec9494725e57c59a3216f027c6d17a28c1ed8f08a5fc248a51725249085933ea88630ee1a43f88112a12d2aa81a024cc399292ec59a6e59d11))))))
(br 89
(br 112
(k 1 1 0xbd)
(br 117
(k 7 34 0x9e80665e90223425a165649c8871424b4a891d25218222c2588728a4dcb0a02244514b115227453c9907f294484d912a2d44051b0a60be2d4d511e2521165e8afa0240c4186f16a1fcc512113246cb924a0c542d150b90824943ba2218a36519)
(br 106
(k 5 22 0xbb04548114a2149491d25ea493b12a4045a93742c1a44f9424e45bcaf91d13e9092d13a464828bd)
(br 92
(k 7 25 0x2045a88899228ca288526e2f49082942984fa0a214479762869084f1052f44e8a312e2c4d906730472818a888774541c8552de294a292f17a36490a9224626a8a8b52ae4a4a49214f4494314bb89d1328893d07222ca3888b121b2a0872962276278918aa46c1b292a5e20a314428b52940bc8718220a648648bd4850304899211522c528e510a5d8971461caa88b996a20660898860a062649ba6a1ca5e92142c468a9)
(br 78
(k 5 25 0x9f2044892f40ca89570c22068090b10a4b48892922a234458a9314518e52422d460941)
(br 72
(k 8 30 0x125151325031054c440d0b069464468649621b219c9f25a1b2478544a487911651c8d88710657458a0628c524c90c6234b390b2be8888da3a0ee0c5364532162344c841146222b3a6a20623a28c9a98a23c2488d1622850112f3224b842c58a928a84f88899220c033324bb5cc3b847a0250c5085da6e2345889914613d5304d4d9414454c925a1928c8490279374140a640840a322149f25a1250310b1fc2ba4fa026086486496f205210b12a41426484b394304b5)
(k 8 30 0x145204850575192421764289f08513e809025442551b04fa3a46c9ea920f60f229e8d976818830ae949206339321292063c911236629b208e1244f08ca365a8889010a653ca59030f65445889923c4845aa16272648819162427281ecbb2321d40a87710a484a984f1924b41025293e42c3251507b15c4146c92d28a54ca491d0812169090109f4548d821a9e2923f98225e4188d9ca1b22148891d2821a43b84b0a64b48a90b09e314608de0ae1823f962162214269161924781d445982508284c90a1204a30a5234304a90bb0d2304b50c526487)))))))
(br 112
(k 1 1 0x149)
(br 179
(k 8 32 0xbe84789f25e54490a6a4f4b08ad16a2745c92928603908e1543e8751a44d982534a0925042cc10fa50d154745048504fa024bcab94f35457c9895526e494a789a202242405492a427ca107d2f422a40494a162f51b02f5574d505105294332908a92a223a5e84dd23414245252c62928d827c1dc2a91b294a0a0217a5693127a50c48c9b12e4952f1452e420a489632c246c568b923c29446cbd53c9484d479454d904094a48c9b91d1822468da3214d0be8584e848460a16534438670f650c999922f42951b0c940421664a822e6aca5e13d1bca6a32312504ac87b2fa2e44f5052fe9186488e13121637837901324238b907c2a65148d8de4bcaa8b915350c25e52a7a524808648bd122544458430661ec5c8a948423ade17a9b84845e94f09d4952f12546c3d93d33e4644382f9235bc3250126e2b88f40c0ee0be5e8909920fc4792910a8591b16a40ce5)
(br 106
(k 5 17 0x26c49454d152724854927663cb792f11e5ecab92d23227ca1905)
(br 155
(br 114
(k 3 7 0x42c6091925a484948c9)
(k 8 27 0x1023792140c319511165280f0e65049485705e87f364bf9412c65d49688b0f62742b9494440d91fca541447817940c8094a4d426a52a220f25e88f079244d903c8fe9e9750d94b42448b14908f3148c95d0b21e4908bd282225511354a45a8a893a4f862a1629207f40ca546c2a64851d1632365bc9e98f24a4143d93323254cba88b2ba4e4a88b52944e90b57c10249482a061543187b262524999292162b48e91b2425c81e4828584792948c8890a553c408a311e314568950de1549691b3648716b17a3143d95d2f25449994d252274a08751020afa6a55ca095d27d0510542c40c8594d2821fcaf9332924a49690123a1cc3d8de206a78246828bd27d190fa46cc1042d252464648888da5a2e49c84e95d26a514378929224b49c953545031395dc40d2111e57c40d0517a6484845d11e5049c89d2060a8a6a5bc9890117a4f9532be5742a8732ea1e44e8ad1828288297217a8593314946ca9))
(br 130
(k 4 11 0x15309f1924e87f0d94bc8e8a925248c8a94b)
(br 72
(k 6 23 0x648c514d0a39892162e4979924f4808d90c510c9a89aa468195f2962a627d150c92324382664f46f1b25444950b0fe4bc80a061cca553c54827d3547411d27c8ca9e608818c113e27521)
(br 142
(k 6 17 0x284c10a292127cd92162529e827cd915a2546094b12e4a45caa61d427d1124a46c11e54cc797529a4cc9c96128a42d4f2f48c8e5)
(k 8 33 0xaa95d25a4ecac93513e28250c928a110a5445a8c911614f3644b5351164cca88c954ca4a2227472809994a51cb798f2f23255353c2941b24094317a3249885e912a982954f1f49d9416bc5847f1bc2945ea460e55049190e153294330a1851cc91149e9310d25acac8330861fc1924e8b7a8e4f43f94a379230875849aae61362757f04e8bd066a78ae13a2666484097a5fc2b8f666cbb83649ea9e4d4908bd08e66c9f12e8182f48d8c525a0cc5b43f8c11ca4e49699217a9187d2b24d5032329784e8236d79611bca896b30e52caf99b13ea792f0c948c608e50e617aa093517d48545111024a22528c518246c8ca522060be48ca59290dea78c11ca57cb9026cc51bc4a9490e62e45494b13e4d44384d9824a4af8e542c2226c8c12162a4144c923627413e8890e09f4449794b0ea565430a799272a2a13e2165c8750d940c8c91b17a3948f))))))))))))
(br 117
(k 1 0 0x0)
(br 141
(k 6 24 0x59962858a39323043f89726a3343e853d4126a4d859ac22949c92b02ccbd504609534644651326217a3789194132444c92a5a1b232529059a169782cca79925f48e89b0a12c2464990fa67c959251824ed15)
(br 101
(br 138
(k 4 10 0x19221c5487f1424c8bb23a47929)
(k 8 36 0x16647933474a396f13a1fc4d8a296a554be9131421c4a888ea82204608bb153464216b597d29650c9d98f28e5b4aa95d27a524a89191195641c4a52f41428595314a5848c88b15f4744a8b31224dc4ea4226e1329e9552ba2eca396f13a5145a91912e22d7f11d2344653908f24a53c9b9792a2564a088d0a65249e9395343641f97b12269ca99452422162657f12109b1328599163caa84c91a20ca595f09991e57ca54d498892a5a09b265291511224c44087d282274508515290a661c1f9191161a43a94d2d43f92110625c608bb21c11eb593d28e4d4a894d2aa5f4a996f2c2274274b509b93294913099254ae85ea4a52c9892d4fc25a8c88c94a574a087f13a2265d99209b1222ec50a4a5dc2f97f29262ca384c8875bc505612a617a4088d1922a6529550a51922f4b0848aa61f45aafa2a6969391414c4a693527e818859292a63249694326246414a8591e4852f))
(k 8 32 0x4ca0627c44cbd141204568730c527417a3251354d191723344f4c12622065288c9b2234364b11422a6172598c1484978908ac9211725d89d2a62b45ad6125661cae88d29e48c9b93327a5049c931182334648d95340b511253c568c11525643f8d914a5e89911a4c496a269a86ca525249d85a8898aca8a4bc9aa4a26a3e859a6e4cc5654f0a79622f43e87315a5744d94526654d490de24a4089a8bd264468a505e9729e889ac2062897142929661725e8812c24f49f86f0fe1f44f88d26aa08928874ac295290136a4966948611224ac9987d11a6088999a2824ac5889d12261c899372f22649995d29e564c92768585982e4910da4c88d03691e574a113527c92823c64a925f4508810e62744b89b13e5887f2423049d87d4540d904b302488a12c24850b12a4bc9492d2cc9188d0fe2042ccbd0de1523e85c94a276668c12664651d))))))))
(br 91
(br 155
(br 117
(br 133
(k 7 29 0x9f98616b365351262f42651317f6544fd872a60775149da8227e37a3a2de23d1914513f594a593d276284d38c35744fc3b961296465571190d951486a9e26a5a82b53f2a6654479472d65dc555652c2564a093d33e5bc9894512653c4fcd92ce62ca195d4cc2cc4fd135442cc5094e52410e6c94116a23c4593b0b55241dc9aaa2166498a12264cd29)
(k 8 39 0x27e9984d5232ca30c539211b63b8b5292574a893928a53c11e48c5311659cc99a32d663cb28225571acc583b8c4a9e5383baa652c1dc9d0bb4941dc93040a9ea494309356c23c652762fe6584988f2c418280ae612353d470a713a494a295b13f2ed2143407748d3f16a53ca88a72ba524a98db2b42f48eac23144cc90a7a2c26a49e8ad13251cb294f18a654ac9254b4554a293529e98836d331a66249aa521961964cd2326a4b51916625a05e9329f8894749884c53f1024e44789d28a294a0aba59c364b10ae8d66d83f9261964048ea1a0de5d8808bb1965545993915d5354f0b33141bd1916a262a38a9a5223a63ccf89d2c61accb9531795049f94748513))
(br 108
(br 133
(k 7 25 0x474772f41162785f1a60b92a45d91e24c928a61ac54c3596f1ccb385c91d0ce304a296f62c669431964a42ac2a407533462a9e278cb0b934cc59cb04e2f4c985f13f19c17ca51dc0f85185e25c5146b2de9582e439a9e10c668a312e1ac2f98b1bc29453d45524334c3)
(br 79
(k 6 22 0x135474a30a799a2d4d19414446992314e5744ecbb2522eab1931272414445252322d2a288897225a29eac93516a604948a51724e4a29192baa588f)
(br 137
(k 8 24 0x9596b53c18f4acbb96b2ba96850a3a4c48292909691659a96256d189592e2bab898302cd354b56328e59c11d2ed2d29ea98a992b57c5e4a5971088a5ab2854a6a152d58bb12d2f4d193116a574919410aeb2e315051055453f07f045a6ab19672be4fca3a8a2ea0beb19450fa15f5049f84fc8b2d43e92d3564ec4d55d5e409a94a28d792569f93b0da27e599861452aa4b4a99ab1569f93b2d6574b1b0e17f31e5c452aea256af96b30e68496b1a27e5ad0115727e72cdd9532766acd093131a4e455d430c36944fcb1a8a5545692b47423c518c34a4a38ae8b5186474a297952d21)
(k 8 33 0xd61869098112e574a095117252c9280d620a3b9a512c37823c96a0211666a9e59c52c5f1862563984793f34a9089094e2b2b683a9a6594a1a3a5744ad25292998cb26a25a5989087314a2e44fd4f09f862a9e2b45584b17112b4fc5d8ee23c8b2c657c2f94311d19ab684ad4f28657cb68528c508f53c5da3a4fc5a97a998928bb242538ac845a9e2947f14f2cc30d3544406b44482aae9d83351d17a51ca094d25a1f46291124a30cae96529232d310958c3444b69632624ecb891d14e17c3f88f2924d490a5211d266234698cb222528b329e26653c59a7e2e44cccd48c4fc888b50ee504404d31724ec87099a2230cb696310e48c478b32624849a95d4642a4619590de17cbe8a5286544a393b2ca5049a95f20a23c59887172574a593124a2568ca8a1494149292b31e23ca79332ba2566192d0a5464988cd2a648539))))
(br 130
(k 1 0 0x0)
(br 105
(br 144
(k 7 23 0x186708708b50e12b49f0fa284438b90e6334a0a222229194526217629c549454742ed7f27e11e30c334868be50cad89eb1e2244453f1112744fd2915a4c4958e14cc23d4716b03b93f4742b4c3262525331751cc4748709f2e64f4568c329cae88ea765145a935404474528e126665919)
(k 8 34 0x4348e929060a3a4450128e2ec5383352d2ae284ae94926224c859293165bc4741653351d2963b8b52a24b425a8ea8a27e5c94914a23a08e43477112888e14ac10d3345ca5257cac9472ea3464a4b290b47422d510e113c435452a621aa48a527a21a9293116a0ee968db2b6a79231450a9a3a608b529c12923a86aee53ccb0a51112d45c89d23c385634cc12b384448a12462550121a13f4ccac8a7292504ae95124632c6690d1f45a886a4a25a4953110d2e44ad3b0b11cc52952182256969712ce54c6d8a92c621aa789d0e632c9d93114f295190e112b1fd350bb2523044e8cd27c474ae931116514b296127a5cc4f93f23255c2852b24632d39))
(br 133
(k 1 0 0x0)
(br 140
(k 4 13 0x3eabe56c5992d2de4f45a9350de21c3f8a7)
(k 8 28 0x2ae58c29893504b592927657c2ecc344cb786f0aba0230ca2a562265a861ab62fea385d94e2ea20261a661860bb27e2d4c3116948a727c30cb31352665c8949c24f40c367cc7a52129182584b4a2613ea89452ae9a97509f404af8325014fc27d1d08b0c54a4b32de56ca38102a78c32722c2d2a02544ae8e11592a24c93528e95895a7a252051435652de30c8e8ba91d404224a791e5141ccc51297045955d10155533081040a2299a4a12b2662545a95d4045990d1325488692b52444494830c2769a94116ae692d14a5552927e51c1923055157d130ab91223ab08ad4cc0cf8ee8693f11a999632262b49293128e514b993b2464e8949130b527c9292d1c2274afa560a8a1a5da921d325a48ca395d11a1aca89432b65dca4847a52998b313e44c4ccc316b5cc5688ea5608e916529512aad2889a8a2d5010ca8a9a4ab196d1c22228e9352aa5153d484cd)))))))
(br 152
(k 5 9 0x7f196584bd93513623211a65851a6a2c4b4859992a7894a7e1963252d)
(br 145
(k 5 14 0x991655448e83f09a1a4c88a891618a58971242284608eb)
(br 133
(br 117
(k 1 0 0x0)
(br 140
(k 6 15 0x53c4d4a552cbd19651c53d2b11d2ccac8a78bd14f294998bb11e4d84cd4114a4846916150c2563e93324c1965289321c4749f)
(br 142
(k 8 27 0x23c09e668cb3120f2a487d0de276548bb13b26652c47a1a4554f33e25c4aca788f2d24d4505291592da2f4ab94f2d232c668bb11e58c9b169264a985053b2422c50d086a82bc84ca7a1af196a08a0a8a26ab48bea7a196358b32a65fd6b07d282a5853d0d4cd3f02accd15228c459b51b21bc358832d66044b9214ad8709488f53d730cb04c8a953d4b4944a49d91515222ca99572c21b24fc279772ae494a786098726a4a4a29732c24949b4aca58284909293648f02798249814c8f27e5e8a794a2925d90d13b3356f1251664f8a589985054b2c2a785f2f43f95b21a32ca7)
(br 63
(k 6 27 0x12b1020bc2f8a50de51c8693f0814d4459330cb494568bf8d62fe5b4833345889f1823246c8a117a29c47921)
(br 71
(k 6 28 0x2825e92914a534b29165c89d1521ccae8ad53c3289993654c1165ea7a2844393f1921729090d1764549a8cb)
(k 8 31 0x162609712ca24cac8182c38348d9146378ad10650d3b2aa9495b1162645e8c918a0bb1bc53c5845854f4a4a5152658b313b29c1bd252fe0fc286608c527e56c928bd15254c568971664f94b09d8a08813644995113e58d2928e284282378a11265dcb698f2fe51cb195b4843e89594f17c5883794f4945494b0791422a4a385f12e20c868c1256484b309b0a09b2959432962c44b8a94fc4a4a51320b6364c507d29e5e85e8c129cb9173053a525c92112e20c52cc514a51c9f8628de29e6489d99627e4392b4f453c94a66064c9b1af32d292d29d9254d4192a78629352424945b0d227c65a2a16753c4589903e0bca097307e494b795b2d252c4a42569493305e0fc368591522554f11a25c2f894a7e132a88379061365cd7f0994544ac7132c1f44b8ad116268408929412c2a19511824f8178bf9963589581f44c96f03e4cc658474a416d0d1161369285f12e1ac4f2964989293f2cccd))))))
(br 79
(k 1 0 0x0)
(br 144
(k 5 19 0x5452b16a25c5289d04e95e6584acc12f222d1d22a272b68a72be4646c8bb17a23cb18eb)
(br 140
(k 5 14 0x3054f14a5641264ccc1474478692c63ac20cc918a2ec6c8bd)
(k 8 37 0xa28951452bd2b292234a693909d4a432d6f0cd4ec4ac668be53c5285cc5799a2349b09d89d0ea4d97229eaf82b24eca2961272534468a30d6a096b312544d9a563ac4a49b172524a7a7e29e4783a82565cd410d26693256475a5a23a4ac4e8b909d53c6f095a3a5083f9662c42844fd4528e4ec4e9332e25249c85c93b1ac2cd292c228a6596d2be23ca799209d2643a852a525a8a703e899a8a51c4753b07d5fc408cd0d62e52b0de2b69f95f049a562d54f11d2845994914e608ab94f13b2d4999590fe6fcbf96d28a16a5882c49995e0f4a78cd324358a516667c9f8eb14e57d430992525444ec2a2a087935a4fccd9492764c8a905a57c47971129474cd1452d4c488e9422a2468b314e2c52517611626cbf8949961fc2bd1d07f33432c59465a5219a9a8459920de8e894aaa2ca276658b123a298658bea784596619a4b8aea96276264649061625a525454264ad0408a1264a894b1824953d))))))))
(br 136
(k 1 0 0x0)
(br 151
(br 105
(br 133
(k 1 0 0x0)
(br 155
(k 1 0 0x0)
(br 145
(k 1 0 0x0)
(br 64
(k 1 0 0x0)
(br 87
(br 129
(k 8 24 0x236184508910e253428a8d93a2365d829d1b2a652c6d93b2ee20c5c92b28ea8892a6a58c545432b22a2988cd16a28e4d46688316a9089094727a65890a5a13a2844489b1720fe4a825c2aa8a274b10cd1bc136a288f0b929c9309287f176a29560fe4f85c9b61624683f853d454c5351250fe094a389912e184509aa03e962b39770a61964c84994e1bc4684ca0a14e3f8db095a9ea384ba6a11a4d41889914214e58c4e88d2e45d879071414a8aba36818ca392b1422c54f30c25458823a8e1aa478478b217c4d89f1b61429a8a72d4196a28a2a565b46695511e29c61931485151450b14e43f96911a1bc284612424d50d)
(br 109
(k 7 29 0xad9152324d85882ce5a8a14353322a0ec435452a61bc4e89911a5392123a2cec4886ae62b4988b2a362429580a74ed150fe5a88923246c568eb262474468ae22a29ca78b10f62b49889123a1f44c8bb2365c88f12e5449e947)
(br 67
(k 7 20 0x232454a91054ac4153f0d9474a894319656c9e8592520cb1b24fd0527c9285388aa5658c298bb09523c2487f2f62449f8cb28255ca28a94342d28691929e19a499570de5249a91b132474a3a5a3ac0fe8688d0a62a4434a71aa27e8a91d23623c9a9511b251d21)
(k 8 28 0xd926630c9d8b910a274a59512528289a92e13ea288aaee22a51c668b51722742b99d1b2504ac93b252368eb27e20a8e8959450ae5742292927e1b557082a5656c9888f46c4152504ac95415490b229c96853c9293912e2b40c8b929a32cac91d524b095b28627c9888da563ac29e95a2a24a4553f12b464968cd2a452c8d9330a72d44985b0f62ac5289d11b3345c8a90a72ec23d730ae162184a08a11224d49c899ab64145c85895926a4145d8589aa5387b11a2aca985d92e3349b026d3b19a4753355c1592c4974fc2c4254a532c1261792c55915b5dccb97f28a5394314525c55ccb26a9682c5152ae32c9f0ac94f28ab38c32c210c489410fe95a1a0c797d14232ca6a76334a28b943422a9d89112e6a8508b9474354a292522a5d85d8cb28a2d44e9252942d519066a1a21a8e9152a49a9511b251d21))))
(k 1 0 0x0))))))
(br 153
(br 117
(k 1 0 0x0)
(br 101
(k 8 29 0x23a29440ca39771b65146195916d12540c9aa2a1b69d854ab64a47289520a091324b895b29a1a46d8d514a2c492866a2a0cd26d3b252414454c30c11ca468538e54750d2bc40c8e8548b6a061dc62895454a98811aa4a48291212d5ec619852a210d2bc8192d5b4828c52b65654916d23a544408bd28257c82a7a12137e202509592bc818a50ea54425ccd20a21a6185eccd30e6bc9290514e65d4750c26a8091d24a354a995d27a57c40481a0a524408bd25236d4f0a8a4a8589d89d99224c4093513653c528bd1b61d4929511b256485905464918e1)
(k 8 32 0x45440c30c4e5152ba2e4aca6a4f4928c52be5dca8881a92a79a312537617686941292b393f1670bb0d1a6a5a52d2b62945c8d529a5050d1c2544db0454bb2722e4c88c32828697b2a25249290118a9488aa3a1862ec80a3613f404a0935272176869030be21a3c95d24a5e88a84d9b6354254c32824751908a9365a88d9b20bb474ac9412ba51cad90d232494435151b2334a908a8a94346c853976494708cd28e40d210c931e4fc8a94b21a1769a90333625c499470a668c55a0a0588db0d5515032028a84da5a384b894125247430470a4222a61886a920a74549096a22a8c951115414514949b2335430b699a46c9088aa3a4fcac8ab27623c3b906394af)))
(br 87
(br 109
(br 117
(k 5 18 0x1151452525748a91916a0ce6a95f09b4b463d9b11925c2f49917217692a264848e903)
(k 8 41 0xee13b2d48d8b292d13a224b995f06665c8d8970de55c1d84491b11c2986099616259d8705f4ec2ba26226304b311e1dc9888d4540b524c4c8772622c5152e44a4c90b14945e822a8d92d0a661cab93944caf8a914750c4c5252de56cbb1451765388a84c996514a68a5192274a79410aea2a4ed292622ce928d517a13544d3931e5243045e8d511e5143f94924a51d2d2ee29d512f628e2ec949432b2494549492325049894f2a2a585a88d24a11cb486096115aa89432ee22a4b85c9325345652d2921769a9392824a53f14725229d2123a4f406494e44c3ba3659cad89726a50cbb28e61c6591513280829c3f83b86494e658b9454a38cb91e52428632d1524a2350d30e5049683251514a564cb88d30e808a29214ec5a84e8b14f451cd511530428e304c953c0850f24952d24259c9da1a5e850d0d0ee53cbb0648bb2ce2d45c90d2424d4a746d03))
(br 117
(k 7 23 0x4f850501095126262be98f2f428a9895227e2e8a2a8e12d26553151454454b514a12a948a6a3217a504a19192ce57d4f44c6185482354f2ce2ac4d8bb1dd3502f44398680a3a1526144689b2562e4658992524544b8b525a92854a920ee90903)
(br 101
(br 114
(k 6 23 0x1591fcaba822ac9c8544a92c2334308691821c462a2a1923785590e192469350a74c423d4529a4742728a9574a4094aa24c9350d25a54f092494a091d4644ed2110d232528b5)
(br 129
(k 8 26 0x1450c9405212ca62caf99730e5dcb69590cd4b44695115d4c45b45395129219444886a8a65cbb92b2b24c4c320a4946289aa9e4f453c11c2966196351c7f14f0cca18c6ae621ccd8831731bc2a6a8b0e1471fca11515e42eea793149423ca199b2e62341989d21a5384346d4d429ea387f38658ca59310be494bb90d14e14e4e99b1062ac9106f21a35453c9115620d670a11312345489d25c4944c4c348425ca18a71562c4b50ab0a7aa2a39b320a14f2e6a3ada18ae188333650c50c8714e10529cc194752c2546492e077356be98f2de2ec264a70ab51ca912b1b729ebea6aa2832eac8b52f250c9910e27cc38c1202184629671862745d92133515)
(k 8 27 0x59889939474949b252ca48218a51aa2ec2b8c910e9083252156cbb82491311215ca19492a64ac3e89d16a354588992ba53c5d8ab51c3649514e1921a45288d26a2c44ea1a4f422696a4a0b524a504d914e4a5190a18255470ba2b23696252c4684ea324950d0ab314a883350d099364a78c54d424410c992cc30d1d0c31666a85a94e1252ba434308c515d2a228462a6a898c11252c44483ba9e2746a8a72a421a6088913a2c46c93e0a93549484950d2c4bb06f4842ec29c494bb434c9058cab87d264619b229c4d4c116a4844e90d10d13a5455917616a4d46189f35411abca7e28e5885999280a2a0d9095262544648a118a1ccb48b34d51523228a294988972a48e8a7aa61824a48e94e1f422a5397626aa094924a43505)))
(br 93
(br 114
(k 4 7 0x11929c59886a822ac588bd)
(br 129
(k 7 25 0x1fcc38a91bc4b86314f3141928aa6a0d5454909972025dc9a89727a51c3183392650c484988c118a534a493d20234936242514bd1621252be90a8230e53cb991510d33458a5a28a4950511e17329ca789f145314330929aa55826c6f06f57c4b8b9a822ad1b047a9e434c3)
(br 138
(k 6 22 0x4142ae6197730e4f88f28e5549e901152226a79290a92c464826cb115218664a1a05f1f44b8c350c12e6aa4a52c0369923794b1822550d0fe18c34905152474a705387924a6490127e10e4f9660c943521)
(k 8 23 0x2a622682949139474a59433646a89d21a2820bd44c8e93b162524539432ba6ca8a21a668808908772326c8d528e434c311d4f444c5c98f2ca55ca589d292354a2aa20d54352905753920211e559453649897f1824a49e9430cd4353f0b321a474708d526a2f453861941484ae837a32968668c52820de4d49da924a43187d14953c53c6493f2a64d4bd10130c44c9a92a4644645e94527a4fc6494934eae8174b35dc2a2504cb97919217c59a2630d0509726a46412eb397a538ab8b3a6a574bb89310a294619611aa5543e89517329c8ca420aea0a30c5c9451dc52c8f3160fa4d95525229cad8cd25a4849e94929ea38b68a526a51c2f851d3544c53c772a659c6195d23212e5399b13514f1dc909192ad0d46c4847086314e2a48c90517a47525))))
(br 89
(br 129
(k 7 20 0x12104b4049d86525626cac94f18a4f428a6a81eca712e5144d93f18a404c914b29e9a8b399b1425b4aa96126229c3d93b1bc3549d0fe1721fcb519a30425caa88f30d150c118625c53ca71351435150114f2344ad3b15226c454cd13b4944ea1a2624ac6189ea0a274628538922f2a386296a28e3f8cd10150486857d1553c968958a74851b)
(k 8 25 0x11a808e126a19426446c60860936498a90d51fc15c8d23a3251512b2f4404770c13140fe2aa46986534405130ae22a4f93523a18aa795d24a2d4404e11012945244a50d26a314b395d0308d25a92666844c6f0c226c8e8e11323545e8c325c23694886a2a538186869530d229c98a2a4945488f1322a26a8c52422f48e8a546454c8d921129434709191133544c8a727430c669312525e4a78b918a29c5e92d2a65248e8c12ba4948ca7a28221a2f46494e315051152521528d8a38b524c46c8f11b5044f88d9322e615c1bd4f30e25ca194e14e14e8d89928ea592509713f55d2d1951864d446cb998a61c6092b4044044951d3342d5210cd1264e8a09572964fc2a4a724a2f4908b52e4d90668c94341eca723a364628a508aa9e5645093515218c429250f64749917a2d4e5))
(k 8 23 0x7d1fc9d94f2ee869192c655c10d0511e8a8a19154842d46689a87f0ee3043888d4349491d2ce5241dca3a428093d0b1a1a284a893b19219c4ac772c42026698a22a5384552b08aa269a8a70de3846a91d2a24f4949210afa1a808c90952944350546c14e8089091928a53ca193151c9e9052b25e8514aa94d13252c4d5154049e9192ba29c4d446cbd4144151d0aba269684e49597aa484d482a264753f24a22694847a42242a189f364514388c52da5ec969252a6053a1a3b93d2a254cb98d553c52c8f27608655862c4b96d52c47853ace4d455a362d429d6f055a56494a896d0c60cc1586f0f621c2ac8f1fc1563f91b2ceaf8449152825b49a97348503))))))
(br 117
(k 1 0 0x0)
(br 140
(k 4 14 0x3253125a3644e8ad2a22f44f8ab16a574a0925)
(br 90
(k 5 21 0x4ba522e49f95d2e24f48687f2821a44f92d26a2c49191b1823145e903)
(br 101
(k 7 34 0x499290439514a4bb8972c64fc478a129252cb48911524e496885a4a14f4a51512d57c62896ada55892a6a4ec4a4bb1354744d44894e1512ba94935294434949511821e43188f112244389392864745d92d26a4ec538a55142822b292875112594a699a644b096d12253ca19492a22349a93d2724b4608b31254544b8bb14e818869924841734743088d0fa57c9f87f2ac4b92113a0c5324a728a4dca6929102574a08a54c4294bd)
(k 8 24 0x9499223c8e92527e18c5489313e0ee608bd26a252324918630e24b48a9492be474499353342f63ba620cd1dc5e94a0cd4348aa0624a295431411ac18a53ab648411e25c4f99530e21d0b15d3346c89118a2f44685885ea9e2a4ae8cd0364b142d5910e12e4c93f2c62352527214e10b53cc91821fc46a2a4d40b920664925455310b1a062f49a8992565dc5cd8729650cad91b095a4a3146495b23643a460615052d10d29450498a42048a2a2ec5e8a5126a78cd474b3))))))))
(br 117
(k 1 0 0x0)
(br 101
(br 129
(k 7 27 0x25a29e4d498a5621c4d85584c9452a609d29ea288d25a28aa395326265c2444d32432454d974cc5d95e1d41d49b46453c8f1351329f8044c94dc28a9593327e5b4b88752c64e49ba1a26a5050b11910b10d28aa09564c52504d50b1324fca392d12e54c649563045d8a72324082449a85796327255ca589991e514cd9892ee17c9594328e988998ea132a88a8a165f4116a7ae28c8cd1424fca508d26aa68bd)
(br 152
(k 6 23 0x256584a78959164b444d192be1844091d1134fc58457d1324a3794d12951ca2892a860af53cc915322a9d93724229ca0933)
(br 137
(br 146
(k 7 25 0x1214d4ab040a8a5449f840a6a1e44293b2b24d8872ee2cc5449923a15626a4c94523a484910bd04597a478972861e44c8b35c4474cd08f08f5bc8d048ade5485e95f08591eb793b28450c9d94729a8688e88d2e24b49c9432761565092121a578a6842d4d272284ab27423aa294317354529)
(br 90
(k 7 17 0xa28c12c29a94d1950ab12e9aa420af1a4a782a92e1fc8c89b05295e388611821d52904caa2bb843438929264308a12425352d12b29e50ca593f2a64ec9b977132294bd03e8e208f1ec912761322992b1261143484113a5343093f17a28565)
(br 76
(k 8 23 0x2862848c87d156564564b68a530e2ae8a87f2323241443b9572ad5117147453d450af11e09e5592217353cac8d923a2b248b021711423896919257cac8ab23a4641c4a565428ea883faba274508c207f244ae99513a5142cc668c22848691d5845ecab86b0c21166c93b21a274474712a42ba378668fe25c9d88b14217c2b88721a408ac84e922204c51512f40912cc8f10e1565486c9510c22e2ab854c715a45c54508d2444a53b091274af0af28aaf88e843aa21bc388a12163f85587f20454c558459666285487f2f44a44a47f4356b143296474c895d1531374654514f2966052d11d2844dcb0a7e25aa889d13551c4753b0c24343344093514a15e38a52142184a29512f579)
(k 8 28 0x11e252578408a125a45408754c1a5292bc19452a862529d8948e24dc4082a88f2f426ab3a3a18c4d89d0bd2a42f4c55ac0a55acaf55c5444f08117c25c930d95dc8b08f2ac4a4458530de4d48e8fe09d26e47452916af93f14527615c8e9533024ac628b309d2bc2a44895618a3252d0ab4fc9c845aa21164681bcaf14c474544ab1f42526488b1c44a45587d24c2a44d98206f26c308c111d22c548ab1665e82248f1661f41bcab0ab2bca10af09caae559470c91b45849126a8a8558bd0559820914d49f9425c4af8cd2f622c6288f06f5144a8af11a8e89d055982948b31fd4f))))
(br 133
(br 183
(k 5 20 0x13725625c5ea8a284a528258c8a89b99a63cb3866a4a2cc4a49da7e232478294874844855f1152522a43f)
(k 8 34 0x11ca71590a8a9e9493f2c22524cc478854845094a2be14a9fa1a2a4242464c39333265286115253c9107e5fc3f84f5332924dc9d8b314221c3087d054a9e5a48c9952e661c8695331e5ac5995f3044cca717a2940fec9ac217a5d85db2214ea282a53f25c26e9f92b126644b997d2c2534d19952c6514af84ca7661d8114948423c56cab8b31765ac4c94929a54cb19354fc9d89316b57c7254f17d29ea2a828e89d84091d29c558a915f1fc438972ba5452512b2768a8095a66498fe4fc9b81f47f2ee5b4b195d2e25a42b9672a65544993d2a2be94713f28e8683eab20fa9a894894a66c785314124a4a423451d3f0fa16c812a23b829e9f97b24a8e93313663c9490d2ce1dc6f03ba4aaf892a2a5585f0a18c251c9a9152cc504af92e2865d89e90d2a252851c1dc6f2a60de2797712215c8a8212acaf8a512e2842f887264cd))
(k 8 26 0x2664a4438c52ac57850537494a688d09b83b98b57cab10e63c1dca51760de578af92626c4498918a8e863c9995d0be2d496a1a2bc4d95128251d191332f6534949472a24652126a232648999211364d4499251334744497310e9d93d066a66465432de53c5ac564aea9e0c153d2912e2cc53c9b0ea252868aca7e4cc2ad4114b4645a945102294282514cd24c2954d115152252a093326a4dc8c8c529e8e85781524c8de1d44094d13a4dc6093f43452a762765444889312e1f4999452822cc9a8c527e6485284695e47499a42958bd)))))
(br 153
(k 1 0 0x0)
(br 89
(br 137
(k 8 30 0x1161fcac93955c43a9e23c26448848a6a254568a914a1fc9c89d1725784898a252428594245533244d4cd21a48ca69294b4184bb05ac1ad1926451d4f14f194c90fe2d64a4cd12943551053c51544bd054c8b434a10328b0942459192b24e414f3349c916308bb2525bc5c85095e3144385d89123d1d0c911e0fe5e96218a2f53f2620995442c5152524c55d08f172908308b10b92449a92d1392f448d191422169087f26209b4a55d27e6c82c4b92420b95443c91b2b213622c4b9620f29097a162184870d94c42f4a10bd11e5d86c9220af234cd06c96296a4a17a21c4e8b90af614909610ba0fc4984c93625c508bb14a334988ad27c1565e8a50a22a44889a98a14a5d8a121a5a82ac6913f1d4c1)
(br 94
(k 6 24 0x1321e4428a114625cb28a78854f453d3714a5b49a84993514b13c52a3a4ac5049aa7e14a3f85292146426c9f42cb19590b948c968af)
(br 96
(k 7 23 0xa72e408321c3b92625caf80be1d43f93542d4f2d64343d94e8e93120657421c8d02b8d9474b10752d49186699221a324a39451b21dc9a9032b217c489312464848a8b14fc17c5a90327c02da3a498c24d4a39432b23344690323248c9091526227c9b029e959454348a8c229caf)
(br 90
(k 5 28 0x258a512651c8d9431764f48189b14e4ac4b972858610822449a96d2c648c8c9611424b486921)
(br 108
(k 6 32 0xb99610ab126274494588692a21c43a88d8a903c4f0be12625947146a78c50b126c4dd3f28627e51d2b2421364f8a794a8595d17110e4c830a6a4b4539192621fc57923)
(br 102
(k 7 29 0xfe25619224c7722c0fe8e9421575044ad451924f4a994710643850951252274a511d63c43449ade25c22c6495e26eaf88ea7209321a4592b19257c9ca361515048d11e0c94353f03492611a2368e94b42c9fa4a0a64f88ea92282495030b59651fcdc9ab2ce63cb795b2a620ca590328e46ca189713e2bc9f94911e2aea0a6a1561152310d25247448a5a29e98892824d1d25242ca18458fe2bc8193533e2b4a3a9e23c22d2327e27d15)
(k 8 35 0x1228e9413154952cb195d2ae27c42c5d2a65444d82ad7313691892a7e4e44753514516ca394305caae23a489552ca54cb195d13a5449c94328e48c8505151d26a52cae9392a2a49652ae26c4e8970be48d2b042a3a8d88e90b24651c9a83244f8ee4c42e864a6a50c48c8593540c9111d0ea1a4ae89b1164289891d1c41328e8b11923089183ba62b2898a4a8a838a5210b2468a88f28a4982f94208da3a5e49e95d13e51c9f9432528a88aa4a96853a420854dc9894b28a16ca394324624c3251b14f40c5689d25249519022c7f4645088727223c4292127e4c4a508b17254ca694911e4a49092d08f25c4388d4340a3a164d4428a153c9092d2466488aa6226c3253f24a4744f9760c533e284548ad29a1164a54327a4d4a3a9e252988a70f623c4e843503172a28a524226c5d92523a27caf)))))))
(br 90
(k 5 26 0xbd1510a288f2e65b4aa96123662595156495210a2284ac8b11215345296513a8990310e4a4868b9)
(br 137
(k 8 30 0x18a4dc9f93b272184a696913525a0c89020fd612ca46cb9852a6e55cbba3a1429f9692762ee9c8408af4554f1192ba4d5510a92c4868a995716242cbba522a24f93111d10b3249f9530d250c629310f62ac4f8bd8ad4d40b62bd4f294cd0cd25c1268e88593a4645492d2a2284a38751625f4ac8a28811622a22487510a1f43c9391521848d8a12f447457b1a4d52503e8479422b4498508f2136428379021ec1f83e93e5e83e92e29e529292620e6648b916251851caf93515e4ed6f12626a4ecbb8712a246c7d25a29aa1a421262f42bd1d146484338ab3043243d95311626a3794d23a1ac4d88e93e182ae8b114a48487)
(k 8 36 0x4fc4d86d2d26244a53d1024ec8a93953cbd96d2be5240cd1dc498714a4c903348e8ee65cc49472f65b49c84da3645458a9e4384dccd4d454866a5a11546cc110b25c3582764a43e93542cc910a4b4a70a748498847ab62169284dd0b4641821c4a894710217d4f2324e49293125a4ec4d98a07612518a504af9191dc4792125a1ad3713656c988b114a4f829c928c522a5fcaf94b0f62949b94f192859192622c43593f13725d4309f14a1d4af9492c24fca892d2ae594a693118a30446cc91314643244da2a2c5030a2811e8d88113552c9ba9e8e8a28b197b2ce5ad1d30ec5847b3e2a223c9d9575cc1f56f15f50c0eeafa4225cbf89b8a527c53d3f42c2955b07e1acac86f25a5e840ca08bd2322948e9369188a91926a21c4d92511e2f4af)))))))))))))),
(br 105
(br 107
(k 8 27 0x4dd250bd32c4c8c314a2b432c951722742129795b3044a52712b4ccc194f12f4ec564564872764cd53097a125654d0872221dc3d89313a2645c8c115a30d2d08498235888aea17a9891d0a92c4173514cb25a62c4ad7d17221c3d89791e182b18568c34ec172304a716a1fc3a8871621ec3b8bd56c4ec4ecb94c44bc5ea4a2760f6a4a2214d19c659261822a44acad54c1a11265cca9a9aa2949276a7a420ee25e5694910a2649593b29e5ac9b96145c2a45a95312a51501)
(br 103
(k 7 39 0x888a72d43b8832c254c4e9451aa428910c2234448888e21bc214a52de1745d9570a722c354a909f04293e2749d9774ac8f85aa6255ca28a72a62a479019c873264f9321ec2ecb93061764bd7512f1ac568b119a45c3351d12f1aa4a8b393712a274a98892c24bc3394514a2a419c5495a17c8090936c27c514bc909117276949532622129284a95225e5d83b8fe14a888548bb2e4ad11621c2b47b1c652521)
(br 79
(br 136
(k 7 24 0x8516714e4dc20d8112604e338498f62b24796a2cab084794622421c5cc852744ac388508b594e428a32a65844496964c4dc36c339865684095d294694569821b608f1cd370be4eca9ade2c2a385a8968b5214cc84e929574b48730f210e529810b5404554750db474449a215d21c21c51a6e51ccc98112f1cc59d012a624c9897a1934fca493b48415aae9960a70c1564a68f25244bc4b49f9ab2a267cbda6e6dcd390e196a3853129484bb)
(br 128
(k 4 14 0x1964295909e2ec4a4b10ea1e48487310e2d44a8c3)
(br 66
(k 6 19 0x26e3042a51d14630a23a6195d15aa393f1a2146146a397a16a3b8448db1493049594d28a9385252f29c4bcbb0bb2e653c5393f0a14ac6890e17a146a493f32c304568bd11e24c9522e4c47189d)
(k 8 33 0xa4a3a584438a513a4a46d8ad0ad1cc51cbb12a574b395925e25e09d30429c4589111e1dc408a52a42b8658f213c6d87f1265d48f8b518612a24cba93b2e228c2b97aa28a2860a5e96894b0209f92f08d49c989964b48f92b514aa84f1622d4bb23a17611228a94a4e4ec30ca29312b636d2f0cb28c515815342ec4987b17a47cc396722e2c46898b0ee398a68c103b89132c32d5523a938a922ebe83490e15aa985389391215c388771591264792b0fa244304c310e36c2f4a508f2d46349897911e568a30ea2c5251c69082ed210a4a5e5e8db1a21a25186095a28a548a52aa12617a4a8279522d6908a694e1a2b099618229a938a92aa5a8aa856a5e5845492b1a22ec730a90932d428cbd0a921c5747f14e17a5d8ae99628a59c39a4214656a4a38d09))))
(br 71
(k 8 31 0x4dc2f5491325845d8a71722eaa88ad13a4a43c88b27653caa91f27e4c430c55c2f53f08e1dcd18932ec2b45c86716a1dc5e9460d128c8b14e47d1105752f4246595225e32c8f92715a4c5450ba97a2b2688a94044fc88aa615a30c6a93125454cc104bd092f48f9832225654d0a38bda9254d094941a2518ad17649ca397b10e29d1d0a72b61722ec618672b4a296b1524bc4bc54a922a630c51aba0bd4bc71a621526085d996176a78979534942ec3a83194e0ee6589d1862e4ac8e329e93a420339864283712a2644dc7312d21c4e94526264c21d5d28e4245284753728e9288e95210a13a88a0218697843a421dcdb)
(k 8 32 0xad5145286193b2564a9811453349894912f10e274b51622ae525172a615a9288b1c6908991aa0c7a4e909611aa8e85144e9312b2a694722e5acb09372ea5b46a9650ea4b4588990b624c92890a3a54c6698212a354ba9611324b4928cb1163048b90a013a5692ac994916228cc09172a638d2109e4c45a88b1825846a89910a5753f0849aa5d4aa9490cb45d01129090b02458c12d64bcb093719a32c61a220ba494608931422746a89910a10a48511121474b90790a49822b49892d14530cba9252222d452a422142347708b21c45cd508d334bb14519a51c9996126e28c5153b24e20c4589391a4aca989d098902608719321e44ec9b9620e62345892a182b283990a0de564ae93f3540e6908c12ec2ec6a90e11d494908e32d410e909721452924b4aaa42102518c12ca2129296b0e6146438849aa4cc304991212c4425474bca9)))))
(br 113
(k 1 0 0x0)
(br 93
(br 128
(k 8 29 0x65850d6716d2b43286885b4a333a5c4caa922a44794d0d75ac9ba5e25e93a5a12f27e194a94c42529698a0911bc498c914a58445896a7e544a991715aba8cb88f16113e4c4ba946292619732ba196c1894a56292ab865a9a19e56953116a284a52f52c4ac6891756455ccc8bd2b224428ca52c422ed08428710a31744bc8f5ac25897aae5d4588a52fa24ca99592ba5a832d172e647c498912ea564a695109322c5e9aa286574d99a31865ccc193316a4ac5697d2a657ca795104b9462b4548518713065cc5697529e5744b996a2896a4e47c4bd29068946ac894949554a5850c4a53f3665e91f2de584a997d28a22cac8ba996a684bc4b5432aa4dca5a7e5d4b991f2a622c790bd2566aa1205653f4a55d2a22a2a692d0b525a4fd2f44445ccd)
(br 132
(br 102
(k 3 3 0x1a212e4e925)
(br 144
(k 8 27 0x11e2b42991118605692657ca492515323c494712e21bcac98550cd712b62c2b54f14f65ca5847a5e25654d771114fc13f5dd111aebe82cea9a4a3142e9820a550ccb0cb28c0ee4b43887f204204cb18625c628c914a1963c8318cb27c1dc35cad18a524278c124c2044919714e4b48b060a5a4ac1ae60a924e822cad21c26c3289f0ee2a45392f09121c204ad14a324bd0b9ace1432f4ad1671525bc4199625e3f8770a65dc6796b0e214e4f8e62ce32c4b8a933a5dc6747328c22ca98d70ee2745489f29e4784948f32e4fc9596747d4508f49c11628d4d2a6694ca87516a314439692ba474aa8d72fe4bc9f88fa5a49d29)
(br 69
(k 5 16 0x35c4ac256a19aa43853a7e1ae8881f95a1c43f85319e23c50c9493327e49ca4a9608750cc193e0f2688c1)
(br 104
(k 7 22 0x949832da1745a933149594a7896a561944fd7723e26e51c750a313a52d5514332c4bc99a4e0e20854bc23312124618632ea1d4329531361cd670871374bccf17511123cad1832aa564998ad28e5cca984fa864ac8f87916aa88a592f14653ca192b24e4ccd508893e4a4658d515a54d1d)
(br 103
(k 4 9 0x439372ee35c4b84315326635c4b8c622261883)
(br 94
(k 8 27 0xae89725260ca794649c99896a561464f85687a15a3486486613c4ad7f1491742e2b5aa60d50fcd7087053a56518891aa3c82b4a314c2525192b4444a452ca9a6e1dcb892725a5248f0630328a994e244548a32ba438890f22e64dace29688896b1e1462794f05194e63c8895f292958958a32224f8a591e4ccb7a8630424eb394932c2224389694657c9992b4fc37619652a8a28c6143264daba5ece9a6e26ed48ae9aa33a568a498f70c62c770d560c65d331491aab984dc8897327e5b55d4a40f228d450a7354295374ad2f)
(k 7 25 0x9b86192f28c3c91d23e494938305371654bd2b27c5685d0979822344f828d4932c41895986538a78aaa221334ac8f94f59c568a69965dcd985d24e9484b8c115214e88829c9f32c2e8ad6444ac979aa0e225e628a19aa4380ac871334bc569ae04fa5a47c6aa7ed1829c354934ac608cb29e51d730d512b1aa43aa612213e18a94a7ea585394f24e4dcc797315a3046a8628d524e968d7222c1827d3734647cb995324a4744185d24e47975)))))))
(br 136
(k 8 25 0x15d12f0d50a8a5e9497523e4dc4fc94a925a85915a2246497a2a295853cb55644bc27d2b30412f544bd5a48e8ac8c292b61cb79511292f4b99431434bc34a5a16913ea192d16f2f48b055d2b56421cbd54c25e4dca3957182544aa93329a5dca1a7e60ca993a09d2ea31a5a89b9722a694a5a5cca195f29e0ad21c9493357425a9bb062b226e97aae0d510a4dccc94316a969532c253c8fa8e10e2754b1770a3aba595752d256549175474d100194e2744b8929721166091f2d653ca5845a7e15950c319892f247ca794b27e1dc3485d2b46584fcbd23c51814cbd25a1dc6ba5223a57c9f16f0a72e59712913e4fc5ca5e0428a626c3a92e09e628870970da4789f14e2b4554968d212e528968fe15550cd703c90a608969774bc4bc5c8a5a86314c69810cca9a96a4a177544a792b14aae8a492914e67cc584f36a53c3a87916a4e91d20423ca593f2864744f9a2908cd)
(br 144
(br 101
(k 6 20 0x12f2e6a28a6a921cc968a294e4c4d199322e0a70de2344e8ae90633cab85692ea288f31e27c45d4f1a2a18195435f48f8a182a59f1cc55d4f4fc28a5389f14f25e9494613a4bc5ec8f13e20d27)
(br 96
(k 8 27 0x29a262a884bc4f93f52415ca32a615718659c478a3524569972622ceb98ab92632ece8d9a5aa18a495753c29d1f5145884584293e13c3688114514e2288f16228c9d098a8625d1d0834ac0852564094d0caa28bd15222c3188349c08f24d450ca126c99572fe4bc2a49692f2925e85eaea2c4d702e93652c938a308527c468a4a5e4ac6b84094e6282b4a1a5a4bc5e8ea28a11e4984995211234845a4e18624c5193e24e204514c91264bc54d4929a5e86188509754c6b8b924e28d8b15929a6a45ca5a25a23c4986497a28c588a90bd49c22d2b5dc2e628cbd24e2c45692d4c414c418969868fa4a28a29aa489315a4ac3297f1ae1b424c8b23a45c518a68934b45489597a1d529)
(br 86
(k 7 25 0x33a0a92f48b31e4a49786917247c47d3f0a191652810e40b3224ca988b1ae2f43491d1532a44bd8b0a74a4b78d491e11e8f85e92e1868b8b5a6229a9fa5a0d122c564ae9314b49f94d5d422c968a90549ae675591122a2c18cd12d45ca7845a4e0869f82a52d1a430c7f29624a2aa21a5eab81026b88d19e16428c6d12e2c4b90ee3445e85c94a1885c8229126a4989550816643a8a6a5247c9d)
(br 169
(k 6 16 0x29867d732565644b593366a18a8b1645c8f94d1732562e4be9591925e4a8aee03298d524ca8714b5a937a22ecc94b)
(k 8 28 0x55c4b92d1265244485316753c14f2048518a4c4369752e46899d14f27c25c0da2a49b23c2249693e19228cbd1491944b423d5d34423c6893f2a23b85ed5127e98855cbd4ad2f12d5cc4582f4791261a4e29b314a534ac94b2920976ec47a5a151214b916b11e534ac8a5172218312a2ad65641a88f1922948106966424c8b09f12b25a5d4299171260f24fa8a11e4b48b0ee126b982f4478cd18a32422d1726cd398314e0c55145a9865cc588b98ee2945d1310c323d8b0791972f59914908522cb998b3325cb4210213e4783c97a22ca592b1c413e498d7186278478cf0e221c248570de1dca592b0e622c528c33321165c88120c19a9684d97a2e4ba81893e24ca583b8bd4aca349424c478c347c081494b9b565d44953124e66422c50d1735230c6887712649cb991e1723891f23a5ac94868a7ebe827c8ba5a29c1925194d10218c528a92e650c850d233c6b89729e47c9d)))))
(k 7 31 0x153252b3aa2664449a930a5ec5c9712c21c45ad1721d25182060a8a22c6496715a928a2a8655ca397152cb482ca60a2e9b88ba5a1a928e50c4a54b2e25a4c294f26e585533546585e9851515846094f28c4946a88b29a51c3c96b322938299572a24b4b589492d21ca18a360c998a69254c42c44c4bca2eba85252d0ea13e488ab99e15a28cb534445ccd)))))
(br 102
(k 8 27 0x24229c528b125a1e429cc319202941cca929c408830fe658b518631464a424c4b486da02a286d94d23ab084cca18950fe1e51d192565371324ac27e6d86d29a2548e9251362045a92b09730d0912515aa984e84d9b64386d8b52a61e4648a5256888102b09b61b6112408c54844e8c91324ac5a453a22030d61204b595d0c62943b8ad18a0e43d8a712a4b89d2568494604492a3244e8b5484b496120224a84890a2212a628990909012225688898a274db0992c4194909430ad4748f9010812d458952678d1)
(br 96
(br 107
(br 142
(k 7 25 0x408ad0a48a70852e53b2da5ecb399529e31430cb529618693849a5290856a622868b93306b49445c5cac22ce10cdd9830a61745c86b2c22b45144a92545c99a6e11e2d4b10bd12a5ec9992529659c9393726245cb0aea13625ca99730814cc6588318a1025a8568cb15c2044792a19d1523387f1162c4931726d854ca72c21e4d5)
(br 178
(k 6 20 0x25497a8a50cd698114b54c36c5713a24a4785152b4a452d4f24e25e5254d0a692b1aa1d4478a72d44aa2224a5689592f24a2f4a18a74b44b53108b1b63c917)
(k 8 26 0x26426cad112254db17a1861b6a992e5a45356d2922565386d97215320c4a429c18c5d0f2564815145c8948d21bc49cc50b510c18c6b0fe2741fc524a723c204751592c42f52d0bd25a4c4949112564bcdb0a90a92f45a84b8f62e43a8a615229c4e9293241bc1fc4d84294e2244e90216c15a4092a1d4588691452f4292a692b4a455d2d30d2112b08b13a11e25c4085d2b46d8bd097256548548c6908908b92561e85485494e25c6aa5a1728b888a522c43092606329c549311b629aba92d0a72524b4c797b32a6144197a276524a7a2e2c43a93318a11723c999491b692856a6e584cb02f4958aba5ecb81c52b5ac47a8a1432969298154c4acd50bd4dc4ad272d2256b08908c52c2355751214a425429c5152924a2d5215342f497a5a10a4b48888111e49cad8a686925c4485b14f32c49854a5625e2d4bd36d09)))
(br 109
(br 79
(k 8 20 0x28e2523384ea66152938a388928c2d4a2a9e0ce9588f0b38ce52c2a44086595a18a96a4e06e2d8418d216715c9318323c2a57114d2e416d5316b10a2a49384f51c15c12a9494629a5689125d1d065a4e4dc33a3e25a494ac9471374c44b93f29227432aea051996494328b92964acb1a4e1968f88f1264fca992d2e6908224a31069784d86506525c4dc7b3165f4ba84b93a0f64289125618ab68baa3a2b6564418a34b428c4f09354c30c8f0a31865c853d3761d11)
(k 8 19 0x30cad09b28c4452d24211d0c34dc4a95312247cad94f2b4850b624a1d44184488893616ca794654c3289e136224bd132149474458651465885184d9165486186516228ccb14b17a4a44c885152848a282b826d1d30d370ad5cc15a31a4210c4184489095a26c928a5a2253458a520d64a5330ad24c20d530b11464b4629752a621449ac212620c58876033a8a244929461a4494931322d4a992d10a314811290834844c8c51122c4b08ca186186888cb274484a983594f18a24c65849946a2893ab6152b98a789b58430c9291e1214b49d42497))
(br 69
(k 1 0 0x0)
(br 169
(k 1 0 0x0)
(br 97
(k 8 24 0x23c49826c44a42408a29250752f4a31211b44c86a92a08f28d090ca5844849d1212b425c6f032c8111e1d442a4218c424bd14d4a40f226cbd4dc5ac47a3e2529889089097a968279174942965e8810c25688b8970d54949b84f49c28a9f8ca292c096129c0974845192625e4b49094e14e378538d62746a96544425429c29d270ce25e474525591264c4b992d0c64942992e24e3682555724a8ba421847f12122e254519274ac5149482f54922227e9492a4acc08af8d61494456f13f28c9882152b494254958f22929391d1612868b85389504b45729c4ba8a12eba84eb2a12e5a84094329e52d170891461ac490ea0e215d2511712e5c84d8a323c13a4892b129724568bd32a475274849f)
(k 7 17 0x2b45184252f2f4358a4a3e49c614a29524c44bd250409528e894a2e1e4c18479752c429a94884a5e4c4929270f22c55914308ba8a28a4e9270fe419930ae10c51493054ac69482749f25a2f43292724a2444095a24a58823d2709309527c468bd25c49d8718f55ca308893e628535290a35141e89718a2142249329d21))))))
(br 81
(k 8 32 0x9f09f1215b4ad2ae1b64b8a117a6188318a09215c4389d2ae4dc771aa22c53809712a49c4a4d513e5694f1b6659551214941dd4916a848871622e4a90949962d4889314040ad484cb1b622c18a6d8bd24a6146593e3551d1210889b64cc938a1276a78912ae23c4c433236cb535e5b4a293715aa79011224cd3f31e2ae97890a4a1865e8d51163243b84f9962981240fe949b61dc4887915a4b8c50d622c588b9102274648a726c36d6109f22427c29e5a8772624dca391d2c2404ab9b668804c8794445c88530ca28a929242493861a4a5a88309ba22688930be4f89ba762228083f0b6284588772c250c5e9571923552b)
(br 79
(br 71
(k 5 20 0xc30734449797324e274a796110922e568a504f2e43b8d11123242d8a70c932c5888b)
(br 72
(k 5 19 0x2564c9862c44a9331261dc52c9b09ba226d825cdb54c4ac7b0852f44754f1a25a8a299629c32d61)
(br 69
(k 5 17 0x3449589922e1e4cb83994e36c4993b24e53c4d8ad1622f4b5)
(k 8 26 0x12e12e0832144b2761062783726e678671260b38ce49c49d4f08726c4849722e94895a6e2223284bc98a224e856a020fe1b69289f836d4d2aa949712a24844e93b25e51d1112e84884911296a189586790a3c89290952442426d372965bc8b91d26409e2424ba2224c959272e4c306da226884184f10e34433841a2e2c43f9932664dc938931ec24cbd09096a12718ccb29621c6d88909716a4988309d3445e8b91625489087f10a49c4e953296254438b118a2e44189b186444a709284c929444444ad0a649c4948888bb32264b6810e8884e4fcd785722e9584c9110fe2144b9af5bcc30651114ac67877266418b3861a8aa184c83b99e5b5530568cf36c8b92b2669b859d212922844dd2b24e45c49d1f23a1e4b90b5ace13a9b84f2866883392607933c12123e58d1133c548a521ccb8678ce0a69589724e45c2b49914224c978f618a484979360ca254484ad29cb50cf2c4494bd09332473))))
(br 107
(k 8 28 0x328a909790e53c7511d14ea58890a724c0c6538931e4174ad18632cbd12945cac808b424419525394f11221ca68750f60f28897d18a25e14e8887b2e416a4448b1966785e85e8830de33ca926c20423cad22e26cc30a297a4983a94a14944497840986294648c512632d294844a4889332924dc4c890aa62a45089314a354658c917a4a85e8d526e254a792f14a5885e825d25125264a791126219e30d290f606730cc28cf2669b8949372f4b50bd24c478328a7a8a658a51620fe5c9b61b625a4a450945157424b7843a5e50c939861dc8b8a517a22c2b4a7014e5ea2262c3684f1b62444a8ad132398f614e678a29330ce29c4a94f2aa4b4a494316a2245c95209914e929261864cca693125e24cd5162958568b916245c6a8930b936c4cca49964e88895d28a33cb089d18a5348b8d519232d01)
(br 109
(k 7 25 0x4a48e957292424618a11361d4a78205112749726612e6286793211130cbf85325e1ed370cf54c266678628e647c9592728e53c9b95314a2b4298871dc0f6679162225e84c92634412e1fc438b5424448cf092584a395325e45c4c89d20249c9b8ad2a4588b9)
(k 8 31 0x9f94312649c9285e91e5244186792e5545a95260cba94b15d274a982da563150913622c4ac9f98645c9880c6b795532c1574eca494f32c55ca1ab219eb592f11ea28b1a5212e4192711654c06323c338fe45c14c6b19e1ec18656a4a0f63292b09529c2aeb18ee1863a8c28b194e458b988899e62892aa60d62549311729412e22c7b2a425cbd2d412a619369085a8a491713630c29d312569785e9aa11e8889693a535010a78bd2d449c6595a1964a4629372c22e44d93310630ca72ea24a8b8d512112aa988891619e3ca3a09296713a4086199e13c30cb90ad45c6a81797a15a33c7314f19e2084a517194a984aa561ec4587709515a4aca70971165489b2d48712b17a264b10ae8ad26654c4e87b1364445e88b424d1)))))))))),
(br 113
(k 1 0 0x0)
(br 128
(br 134
(k 8 24 0x1a54bd492a4c28c51c5554488caaea1c4c08992b24d41592845295315246cb725e35c618ba957274b3854992126a5897922186628618a713560cad8d30831dccb91b1264c42785d32c0ba978d2943594698c31262a634c618932864387136632413150d2f4d408360ccb14224c64b2a25e32d711831a630d590214a914a9788b0a917450c9d0cb27c698c31265b9761964bcdb51429e0db514a7936a4850926236ae8710af714d88a3834d431865b89314e23c214a11622a56509b63c49d731431534bd571490f22845491b14e24cc2996065aea97a7e068a86a28388852e64fd2f122314d295d30255c588a94ec49c6d8548754bc2e93b302c482ca24a921652bc498572ee23c8d89d0652c47936a6942d2b28cb25e68461a8a2ea648a28ba162165891529882954538a2a4c49650b75cca795755454c515590ba16453999186124488c5162284349a91922a52b3344fc52ca925e948d5)
(br 154
(br 156
(br 106
(k 7 26 0xcb15734c7710e01ba9e29e939432da62c53c971ae2d6aa9765cca387b132302698bd98631467a064ac34c5d90344415a60cbb20635d4b02d4b114e69869a864bc2994229e1dc6589927e2c4b99a2029aea5b92a07916a1b46288f12ec18c314b40d3b)
(k 8 28 0xdb11e6189f14e35c6286196a2ec0d74ecce8532e661c4392760cba869a0632e5d4c318a29e5d8a719d2d4b6815e3b88331626c5a89f0c625c688c32c42e8a50b721c40cad0c336c40cc19bd4eca391e29e524a194733630e43aceb0824c2ec40cce93a61d8315a67c39ac2196b38cf16a594a909f15e36c81a960d332e5ac6918a35c688b525415f5657b1575ccbc8cf15760c95a5e09d10e5a8bb2964bc4bcd705ab066145089b29224c2bd030fe51ca784fa5634c538b397625e5b8d730c30c5b98a292678524c32062c2b289329e13ccd8d332c1e453c9598640c6b88b14a32c628cf36c35c35d2f1b61a6678a396e54a8a29e6fc196a7b5a4fc09216e3c96227c36ab215aa58b2a2266c2dc4a82dd592bc699bd16213a658bb30c34c6f58128a5649f94736d29))
(k 8 34 0x40c4e861a922dcb28c509501869b99e4c8a191e0843b98318a2b22a97327e978a708f2dc2649d1593445e8b98b735cb5352206bc844aba28a21cc9057a5e21c2e8b51a22f45895216e4c4b0afa0ad40cdb0bc8ab9525b9a60a2aea32b0225e14310625c618a18ad52c9894f5146d9730ae0db515971435f426252d4515736c2a4c9352c195e13c2e8549620ba408931a62c22b55932c2c2152b2893206a295d0bd0ee2bcbd8ad16e25e57557192ac8a1ace13ec081ad610c60f2a19312ce2c2b294f2ba564398a592634ccb0689575d4274cb0d22242e92b2962b4a496210ebe97632e684a387b12e5e44896525e264574d31122ecc08b29994dd111450a58d72aa16c628a7664992761a6658bd0ae94b1424e8ad30229c6912a224d50b529e52c52c664c396a8885a8c24fca28589523065157f161222c08b7322057a224ac5b86b0fe61c679372be5fcb599b27e51cc096528aae9b656529))
(br 162
(br 148
(k 7 25 0x181095a5e15ea58871865d8a98e618a6a9ab046c98a5e6449f88b594aa95b29610eb385d0872b4344731476ac594d53765a8628b711e324ac8c324c236419393564fcb6873262272a78c332c25e59cbb1a235cac8cb1861245aa9258c1491accb2a63544a87927416a438a71363444e8a91862b45b9a61a64bcdb)
(br 184
(k 4 8 0x13265cb48cb9522ea658ba8c91c4958d5)
(br 156
(br 208
(k 8 21 0x9d99a18636cb72ea6fc49d672961869789797609d2dcc519e0a94bc989961866b8aeab208a2bccd96b1762b4978a94dc4bc61a362d610eb38d712b15aa588f17612e52d1b14718a378ccab2296658a18c5292584b7067a06978628699526d821d2b12b2b431543335650ac88b11b34d2b29e614a3aa62960cb40d2f37e2b4cd8679b621c628cd0c52544bcd707911b35c67aa6528698bc8d754c34c5b2064dc254c312f4ec388ba1161dc6b8b713e25e6589b99e30c4a85a8b734cd5)
(br 190
(k 7 23 0xd302b89b0f60d26799ab288d1834ecac8c511e26424ccb0b29a62ca5d9476fc2bc9f16512a4184ca060ad3354b14335c57c819b62b22aea396516546c5b8b2a922569d8cb1bd314c30b390e5d4d511b157594af95520635d53)
(k 8 26 0xa512b2c22a4212a614a6888f15a25e5b8678b71aa6985b8698424985bbb632c6183142151c69c1cc329a640cdb0af16a438a58aeb4a2566d97511b1e4a18a50874c45d46894b1c436cc50b76bd8d05b9a615c3d847986284468a919e2946d8c528e5e41c4cc97928e8d8cb33418657d752ba5b4a492b33e5843c8c50cd33c4c54719352cb38cb13734a6d82556b1b63358d0cd0af5ad2f0db15e438468b58ee1b4bb0ec2bc2a4db0db34c6a8bb0a51b643834c77334335470953146f0db26e4bca98d31865a4ae8952626b82dcc330e57cb59572fe554b395d19337a61cba88b20635c698bb2fe21451d5d16e05dace5793b0ee40cd10b096e2b4618d72ba9385d88b2fe47aca6142b45d07923430c95a5e3324bcbaaa60e637693996ac89d)))
(k 6 23 0x25e5a4e092b11a12a50866a922944e8590d22b43346995217630c69aae0774bc9912f6644bcc928e152be85252f13a1e44395737635c5d8c31368186990336c53c4e8732ea1526689318634cbe861a92658d5))))
(br 174
(br 148
(k 7 19 0xb388da965944a8d516e0af53d390cb33c2dd5914b2b2888ac84b8ac96e27c5389318a3542c55b1dc35423c771fc3149515333c21cad0569aaa582dd3929646cc18d54ac16e6b91b26cb50b702552b2d4aaa223242bcbd0ea16a4785b96213eb089c94b28e4c45e961162568c5095354659860aa95e5953917332ca38c917a314db)
(k 8 29 0x8d84acbaade04aaea4e84d19e35c5dafa624b096709d21455c4289523cb68234b3a928d86688532c53c54d7511e4ec4fa2259454d590b719e34c6b99f236274549492069b8959b69c99507729e4ecb687312659c6d953222aa88101a57d274648648692bc5d8b89620cb222668bb1e4554a916f1cc9589ca762c6b286690a1625a93f13916aa1824d4316e654649712ee4ec26d492aa2f5370cb0ba8a129e9c949162668588b28f26a42496a274b897714910a348bd0b52a42a5912d219a648bab2a8d8594bb13a36c6189f14e6543a8bd1522d48117b3065cc4593f2c634c5787319617aa18c95653104a95326e4e8792c22444287516a36c5896518346cc505085a8c18ee46c9f95326e53cb114f6249597d10a16b2ed67167444b693b4e4c88893545954b))
(k 8 25 0x4784bd3104452f5249b29e49c27557091615750a632cbc8a92765a4688891474a4b09431110d35cc488d59762d4a19532ea57c4c93f19a55c8181e4bb1371371cccf1b615e2d4c30d134c1cc479620bb4bccb0b10b5164490a1a6e66ab22a69d9490a9ae64eca919718619a6988f29225e81897853ac24c8b9a76152a1a4e1294bd6d14f26e0b1275972e612a4dcc31732f62f641ade1522e83b858ae639a629c8b484bca4ad2549020b71372d4468c30992c4be84c9223145d8cd2922a452d6f1969cb020c1a6e106a78588bb49c3065da5e16e618698c51a22944b8624c45d4954e4b888117a224d5)))))
(br 148
(br 136
(br 150
(k 8 25 0x618bd2aa5ac5653f4dc564db0d15b4674e487f25c59cbb93a34a9a91b2e622cae862897172344df8aa86d8b71fcb5112186ce857ab20b530d6732e0d2b78309aea789b8db116ad84e8ad955322b196d2ce2aa6199e17b4dcb7a5e0579b63454f2d64bc9f8b71162946a8aa98a54c564d719e9c86199612626ea998133a6144195d0aa861a6e624ad8b6aa6326b49594841e53953c60d912360d11aa2d44d8c52aa634c396f54cd996b106224ca95d2ee978b28d110a68c5396932a614658d526a4e46295d3529f8ac8d126a25ebb981584bb0cf10ea381fc909551934bc484298cb19e6057b1551ac2f6aab6e3029c96f0cf36d372e65749a91b27e236a39a629e061b4212ee098936e6a5372e6aa8aaa720b4a427049c9814dcd6b3a51cc1)
(br 146
(k 7 24 0xeb06796a2ec5e4c119656c27d5515aa58c08eb204595910ee2ba459470ba5846049f9b62969b858c6d98b0ca2e46296a2ec60a92392988a59812aab7833cbb8a752ca38389865fc6b9372a632cb792f59c03d30cd697712e294439932c25cd810b298295987262524979552a6ac85755925e5bcd3)
(br 154
(k 7 31 0x6195d58c29ea596d26e29cd595f0c358cd396b2c2594af0b54ac2bc930618c52ca6ad4f2c24ad8134619633d9330e46c604b0ae615d674399d939a704da9a92fe644b998526e5b59914f0b530caaa721ab52cb599314e6046a8c0b325946752b15f4e46b987236584bb05d963554c292b2da66c6a9653025ccb095f1554e5691552566445a9872d657c4a85d97a758ae9612d257c53a7e25653d310b726e4e4c09a62cea3949)
(br 174
(k 8 25 0x9897304f8eb5545289517732c648759aa22c5ea960ee9c84fca595b19e6144995e2f4db06da963246595b14f4e56712f54c3ad470b2857cd321c368db4e44a98727e224c796332a52ca39792622f5590eb06134cb38cb1423245e8b915512a618698da564b098552415e27cc31265844398312e2565b88f1312965681a4c32ec6a8a98b722c0e2ac8ee2c65384b9362b65e84a9d614e2ecd71492aa6985b99313630ca587730654c9c8eb4bc22c618930732bc6989b09b25c6b93917a6d96a25e5ccbd9970ee2b4b38c2a9e60ca9846d4f30e34c53d854e452d6314f56d21)
(k 8 28 0xc11d62562d23acc10bb5dc678b512f6ac316ca93a24c564a9a9222c6296152c345870a5a42b1895b122deaf852cb4a5ed280e6b19a54841bb52c3459534a61d21176614568bd30c13ab4aa65842752b36e9b830cb1a6eb682f4c33064acb59b111630ab18832ce5cd4f0b796d36e9b9a62da2d4b295b1a95bcdd9791765acc38cf1a65fcb38c5312584959b11b65ccb198d2b2bd82e585185344a582b485242c38bd92e0796146d94b62c5ac9d0490d11c4d697930a29c4989f11652cd19530f2b4895049b065b4be95f2de5aca59c316954d4f2e62de564699691212e41dca71aa6089098309d1824ab420ac88a254b7b0a1c4615212d4294909d61215ec5398713a6f4c54e45bca7a6212a52d47)))))
(br 134
(k 8 29 0x5845ac2e64fca39bd196695612c62f4588d51061b66199912aa59892fe4c4a498208527e51c4a9493046d19714b5846498957434c2aa52ccb5849a93a1a6438a795d2b654c176a795359cc485dd615245253f28e968699615641530d54fd6d4b4c1869ade6ac5b56916925ace89faee63c34ccb23a49c2f4bba9610a419310d308f54d4912d12d2b6555610f26c4cc9311a662438832caf31e9f854b3a355730b98c930c41961332634628d327e4c4ad9493052f0c12a615e0b71020932c4c317a0db30d4919660b0219636d730e654caca9627e305991495542bd3126a51d25)
(br 142
(br 151
(k 8 36 0x9689696e1450ee5e4538c5af620ccf96f1865d83bb1a1829082ed375a4a5825ab0986186c290a1614b4a496a0f250aa60d53125dcce95f2ecd594b1825945495b24a1ed930b72f457c30cad9bb17a17c3d96754c5395e2da29da31531532de4dcad8a9a962a4b709b15e29ca598d0f65b56b35c2f6514bb3722f46b8af296674929ab60c2c2a499228a30c6a8bd15225c730d51867584dd2d09692154d4933c30c968c932c186a995f2f2594b69610c34b4ad8a919e1ccb59255cc17a3ad4b1962dc5792d26e26c64b1e15520c6f12d14b5cc909b64c41762a46148554c6a8cb0e62d4c796d1b69c8539891826344d9613065e4bb95530e2344a927065ac2b4896ae61bc5944da8a28aaf853a4a30e9c8cf1b64c4d3)
(br 141
(k 8 27 0x15e079182254658a9514a99630bb59453cd731e5cc15e4aa92a58a596a2960498b52f42b4c309e6654509b2a4bb12a5ecb1857b061ecb98eb21c35ea58bb10e1c46a8d115a6c4329990f260cc894f16a5e4b4962292b096d0af162514b28cb182968a98932ca2d4478a79ae1ec758d116e30c969732da2553914b24a16a9c99e292698658c516a33c6185d8a49866084ab5e126c19a314958c53c688b554c304d317d1c41a69695a1a6b9834d451621c4569b52a65e829e5d90a6756d0b71929c89cad290931)
(br 146
(k 7 22 0x167514cc8af2f62c21962c260b0a26c2bc61865106664588b526e1821e4509ab3321c42c88b4e58152c2c5790a15bc2be9cae617a21d532c60c3306194615610e654cc48ad52c0e26a54b13e6f42bd890db6ac305c10ee61c5cc8b4e4afaca28aaa93114b0db6143b9613525cc63cb128ea48a395334c2a62b48516a5fcc78cb30e5bc3c97915351cbd96b2e64c4b29611a62c591)
(k 8 28 0xc19621529b851c658579a65884b8c114e2bcc79812e62c4afa423ac304d71552dc51460a92b58a4b5a16951c699652da5859103058329256c419932e649ca398d0ca5b56128a1cc699b628a51c499530854dcc396f0f258c368b525428a2c236c368bd0965dc4d8b911e5cc5854924cc116e302a98cf1d658c5a8284c1ad658cd504f9262d4b19452bc39827c659ad1a29b98618245a961b611665afe16b614b69a50db176664688a90936d43c85492a196628c153c634b49622a6106b39aa1612bcd48953565bc6899918a2c2a7a96196af85da8a16b304a996d1a6b2a7219658531))))
(br 176
(k 1 0 0x0)
(br 144
(br 141
(k 8 37 0x4bc5246198132e6a4ceb121dc524493622b43026192f4b45257912a68c17696aa6294da93f030c6095f6844797665c5a96b2b61925685d9520832ec6195e1bc16b624478772ec649b112e2745a9c53322b46087b24c2bca50bd58c56ca999e0568d72ba2e43f89d2f231464aa670cd98c153c6898530e58c2f4693466ac6799714a6fc3452f1865b8bc9672fe65a8a16b126ce8a537e4bc5a98f35a2c475868aa6c182d42e8ad14935cbda9e614c793f14532c3a8a525e176608cf34c5146196715a294bb8bd30634d7d1491a63acda97d27eb9832d454e4b4935)
(br 177
(k 1 0 0x0)
(br 173
(k 5 18 0x19d2e6714c28cb2be63c609592ee979833125fca494f28a1a562493)
(br 151
(k 7 26 0x5645246a4c48b7a5a4d9871a10b7524548a53444b4ad1d6a99852ee5a454d5f09696930a2b454ab25dcb6ae61864b5930855741764794508f30c7331e0af30c678a91766585249399b326a29693126985dcc11272de64d4559c5745ac54d552ee96856a9625a609ab0af63c6596f4dc63c274628439a6b99a332614ea98eb28a9c93f00baaa95d674d586310a67c5a8c15acb48eb24e5dcaf9732a61b334a65cae9a92d25ccbbaaa968c960c5dd7b)
(k 8 37 0x13e2bcd3306254aaa9e59cc78732d2564ae9731621866741fc31ac18a91d6684afaaa314b599b2ba61ccb96f14e3057316b63c4d4c78c615532c830af1cc4d45a45a96f5647596b2be59c4198f52cc4830632d550f66190a196be8ac95f51430cc49592de2d4b4b0216e5acc0aa62f65ccae9452de5556d0d095316a3acb6985326604468a75cc574cb34665cc38a7ade2b215e3ad5552cb3830c75176608a9ad65f4c48a5a8a63c934e432cb59455fc0832de315451625554f2f40e2c4a5a0c4a9e49a920bb272a797d2ee1cca59592d230ca9a7e0c132c3065accb1d6aa9352fe296ac9a32ee54d37)))))
(k 7 23 0x514428304b75244593f11e116578a7356604274408509126184d97a1aac78928a715e1dc5e97f58c27c578432c66446a88b136254bf96b5cc30c731352aa4c4b695d28a2d44286b32225ca488713a2bc4587712a5fc5e92617629c398c35644bd1b))))))
(br 149
(k 8 34 0x1111554e41b61a2aaa721834e45cab219a9d89da1a2224a95333caf8b492f3322d46098150c2ed4b16514b2862f464a229294f03346994b33caca22a4806da923351123622c5d89312f16c64ade2c6bf8af0e22b46a83769c949186b78c92e6ab8a912f50ca993733c5bc869551764dca79494b427267b06272b3887139564a58444cf4955d04c557061883132679534bc5ea1a304928ad1aa4e5450679811761cc40969112668b51114b4c889ca5e0c65696705d99e6a9612ba514548a28994c42dd5924a9a888813a1dc6b96b2de6149b99e9c99110a62469833d395545a8b795d4c45495f24a3056516f4b49d88896910d5942e5392962c6a1ab21692b24ecb39631815bcc694b18286a8a53d970ac931286494a794b2aa4d448a1a304b1)
(br 103
(br 134
(br 106
(k 3 4 0x14316534c4a947)
(br 102
(k 8 26 0x4b45dc5645da4a2dc9d98112555d6f16350c2653f16d2ca4fc97a360aca4a979752ca324bc8952c6d089294365c46caba6a4744bd4505ccd4ade4fc5b91d2f23252f28665c5bd456344bc515252a64fcab9bb1c416e55d6528ac18565250c32b29693523a515470612ce58c525252762ec3895d28a51cd88792cab8836caf19723a5ccb728e5e5690baa3658c1dd5727e4ec524215254b4475690e265c50d4519416e0ee5793b27eb9892a86ad84bc9f96224c4286993b2dc2c5430b708d87b594499575cc5387724a36caf1636ec26cbb058a86a38c34c45944282c94251d85)
(k 8 29 0x65832c992369696219c2c4ae8ae9a65b85b89e1c42c45d061a5ab389690a0a9595690d351432cb4af2162b7826a58ab228624ccb13a5d850c2dca9883514618c52149a8b0945494345750bb1652dc4f8c50ce30cc18af4b46485286996e50c338831864e85d84196ead82244b84f2dc25cb117256c7b09714a2a499052ad25ac408c92f255c46843142314589a316e27c3197525a20cae85db0629c6196f32d2f1731451a6152ac91d15d524abaca186b79bb3524a8659b32f6604c192528a4dc5b96312d24a274d336c2c547)))
(br 136
(br 183
(k 7 27 0x6d9a64b4909a314930cc18652b22769b8c52ce0bb1722dcb698134ccf8d731624c5ad572ce2b2c18c3242aa8aa9375ec2d434d550b55656313718655c4c88b0ca564951752c69284b4aca764bc9bab6262524c096d2d259c698499b6255030b926ea384dd3b15d55c16e9b95d2e6a399a1a62ba2553935458cb995b2064ec9794919aa589795729651d1b)
(k 8 23 0x1690b52869b896ac22faccab62624dccd15560c5758918612d5845aa5e2ba58490b1626e9a8da98b28669448496aaa31662896a6228e484a5b32242be9352e44d5390908c912d0a493e90972ad86d92120450d891594bc2e5730b55d4618cd4944dcaa8d133240c669470cd244d29950af3141cd7512a2b6b686509bab64bccb89b2e630cd399934a65462961274989355e428e969352964bd1b0cd15730cd315d25a6a89a83c9aa2d452c69a6e2048d99931a5a4ca96309f92a4bcab94728659ca5aba2242929895b2aa5e49baee0b55558106b96318651d371aa9684dd2d292b081cc664814b450d39292574448655640b52645d8894dd2511b2ba1329b9571354fc5cca1a5e29650d3905a49b3025b49c8490ee575352cecb8ad13707b5cc5913156c3489ba5a2daac8968db4941e46533565))
(br 105
(k 6 22 0x17d494379352da4ec979314e4aa824d531654dd491530ca55d4712f1634c4d51472ea4bd4513713946cb18d52d25144296f58455451d2536c2aab78793222ecc18b12e490a3a5644e889)
(br 154
(k 6 28 0xa59472da29d651123244886527659cb19572d25543354911b4c490a3a1426a8b9206564ae8bc9212c22cac189119a6145c8d5262a288d9614b44089d)
(br 144
(k 8 28 0xb1aaa9b8832ce63cbd89ba922369788d9252c65dcbe88da3a5142ed810e259c56aa62c625e8da9604da36a98ad4e42b29b9574ec60c9b99604ea8a4ec65a5e818c196308e97713a5d85da5a13a514468b12ee4ec8e9692aa15cc585b9721815151b25a524af2ae28a2e4830734bc8913b2d446c9692f2de2c49b84f8a62e46d89510224a122658b11cc1949d32628ac59771434ec1265d8ee12636ccd04196eb182dcb924a334488b112a3d858d5725e50c5c96ac28aa89b93f276a29932c61768d92d2ee4bc3188d96a688978979a2495530245432bc345571762944755518f4945889f09f5dc2bd5905d98f13a4ec7332c23a49a5a0f697825e52a5a55492aa63064bca18c636c2bc4b4b920c1b65c8b70c66a4c491b152274b52b41792ea2d45d8b92b4629712d2524ac9992aa2154340d5b)
(k 8 29 0x26e2ca9787916a2a65145c9472aa58c5a96e16515b5854550c58ccd09787118a32c4589128e55c568af13214c498ee3443c98315252c619752862caa289546c12f5854516a50d2514909925a254a4a6e5e455d69172988514a928e2d4d505a89db1e3984dc2d90331a5e4618e60f2578bb18a49866b062362485d9620763354706f26e2b8578732ae648a59472e45cd2f13736c2bc6d90332c2e40ec632f26b49d8db25e29cab8832de5b89b8b135539))))))
(br 163
(br 136
(k 8 25 0x19a428ad19231421c4e96e2f4ad94e254a58971750993343349515a3445e8792d2574ac8ab9a6618698cd2ba3544ba0612a4782f2334a59862e4a489892a22c6a94e19a6989893a53cc10b0a6a75834d252c246cae89d2924d44a8eb2240cd23c54c30ccd5945289d0d22245c8c513155c6aa5a11e2986699626234d6b0a99854b53f12d11259460aaa584565430b906d54c9b8ac8894b46a8eb2c2325250cd2a6a4856466a4aa58a7a3625a4c45e49c8a71121dd811d653c8189f4d4bb)
(br 172
(k 6 24 0x57414554c2989133265cbb0b730ca19732c6929691d624a224a29030ce58c9d93f2625481a25d8cb434a293f24e4ec2ed432c640c61aae2864c8659b621ab08c12722d4568d3)
(br 78
(k 5 17 0x5b9766686699619a4a85daba514524a91353ac2c475ac2182a58b095736d0d15a34c6a939)
(br 134
(k 7 26 0x92826e5d92526a47454a3658c9d95b2e65acb48aea86a487918355c20cd512a1822c4a706532c2a6588c318a5a5611315142ed4b0a996e2ca538b914f2845956b3662f49d9570b75cc298832c626e60cbb3ac2ae24c938d12c4494968930aa14c339865744289110e2f4508a519216e658b928a5a4db)
(br 142
(br 88
(k 8 31 0xa912a26e659571aa6086aaf21763049106a93753c2f89b1dc3047f09121c5b823d391525a86505488b0e29c8c52e6594aa93b26224c4d8990d527c164c116e2f4790c362cb18988c34b41065d9031323066a9675bc1966094e31e4dcb996312215c9298328616a4c89698367c355790872a41526a99612a60d570c309c5859134c354968b096a2444e4c10d325444835e9c976548a7ad22f4ad95554c30c6996929e11e65869a5a2f4ada361860b65d9031a62d5490bb0bb24c2ec8f1960ee524d320666853939186758609370cd2dcb58cb2062d4699b60974b4b9)
(k 8 21 0x14909c8cd29cc32c222c4e4b09b62f45c8d50b723c25c870cd40c26e6d91b15a3545c88f13e56cb5043969594a495717a4b452424a524ab8a728a9c9a554ccd19624a2988d8318c32d656cb71aa32c6b161272418a5a4e1273354312d0f25246092726a27c65a065d85244189b20653cb49272ec668db2a424c928832e658c4c94316e32c5c8d5065255310c12722f4334439992ea5d93112a46ceb060953153334a71b626e2b94910246c4f8b92c2644d3))
(k 4 9 0x186b08498a15c4a496726246c4a8b1))))))
(br 98
(br 173
(k 8 23 0x3ad2514935c6594f2762f2276a4a3a28a4352714b11d5854314323a9785d9925b42a6b0897a925cca78db574286a48c928a8d8a29795541634745892f2ce5d54933232c525032ca968b884bc9b943494a292d434710c11d66a813c6d9ae19a6590316a4c8ae89d82148d514afb125dc50c62cbb93b62432599172cb9b91896b42361269b95e4bc388b5474524bc91b172608c2ada1435e4a4aaa306d48a1ac61964dd0318154c26e60d6b236a789fae61492a68e8cb155494ae9993061e49b93f2ea4ec20d2f2da968674979124b4ba943192194a7ae2908658bb1826544e8cd06b902b29492ee46c97896a765b42e46529e32511)
(k 8 26 0x15324a2c2a2851493a3a2c5991491615143887927e295711375d44e8bb93f2864944bcc49251262c5610af3ac30d3b0eb4dc2e6a48c147428a609631864dc5151b35c182a49328684bd0d36c16a51458d255249f94f2ae9a829d4923a53c1e4a4a8a1266185da6a40ccb09299a2655510d29eae86089ba5e32c6d9254b4182869aa09526a62cb69a33264bc9f95346c9b81c55328a3b86d0b527c6189b9b611d5244ab5240c50c32ae6574aa832a5a3544ea720c2a729b89c8772c653cc0a6a26eb082ed4f16129e5e53725e55c42989182ba92504f8c12644b4c08412c227cb714e5546b89525e2ec349892f2408969120bb4d4a1a3635511))
(br 129
(k 7 28 0x1974b4c298911a25a6695329259c93945019627d275ad452be6fcd68b52aa5b45c9712a64dc5d5111825244452d11112d54d4f2ee908a196214949cb493147432ca1aae12d444444b2ab29f8b294329249cae8ad28ab08d5)
(br 161
(k 8 28 0x224939792a65a4cd0790d121cbc93f19aa289d04eaea5153116a57411223caf2626cc93849c5acaf0bd57d8918927c324871856fc24eb595910e5b84f8b70af4dd1d2aea28c0aba18f2bd2f09792ea98979729085d4ca95e5c4b29692da43498a3623a15d4858535c28a674a493717246cc795f2f655cb8955484c693f25e54cb290d081334525811595a4989823541755645a93124a47493835c2dd2732d4517246d211555a4a98a12ca55cad0649694c4ac8aca922b2a2ac215a2a6604b6aaa274ab9992ca334ae8d52366545554926258511)
(br 169
(k 7 27 0xedaaaac89d3262b2b289695a9f8eb1825bcb38b132a2dc8e91b1930a524a25ac291112d5d5491d697896ada574bb8b49255146150d1aa25a111564bc8c91d646d3f5844744b5212f25c4b29832b25845951153c4b435e90a225dc49995312242ac844a4a13a5e5cd30a2226154f12d5945551d06aa5a3028eac21814855d15943537)
(k 8 26 0x12d2be53c5dd2731e294ca97d35a59c8e8d52da59486840a5e1792cea2ab25c4b48295452e2354c796521a474b49594c42dca591b2d25748e96225e4c5550a792d55c6b95526e59c4393f2b232e8694b1592ae4c4658909ae5944dd932de30a21d0d0cd3ad250c9a42242a7b6611d2ba5a54f11228ac283354f4344b5772ae242a58988968af64c5895d2e2595371214fd1b14529e2628689fab252464ac24981574c4c09673364b48e8cd5143189f1aa434b296960cb884fa6e126b08a59622aea486ba7ed183b844896a6e4fc8f13f4c44084795a2bc47457a3615eab89f1cc1262ca9ba9e2429f84996a68ca584dd4b49453c631aa30252d5509f1cc4952f1a252511))))))))))),
(br 109
(br 128
(br 94
(k 4 13 0x448d312f4b44095d2fa54cb78a11ae40c648b7)
(br 98
(k 2 2 0x204b7)
(br 170
(k 6 23 0x26e15e53c4b9752ae4fc9b89b2e64bcb7857a061dcb095114f47c9d0812142bc8d1372441226589c95d34c688852064fd2d04ea5aa98cf)
(br 87
(k 8 30 0x4e429a4294f4a4a59892b2634b894912d5444b5951126042b4910a126453d7509699e3a86184493a264951ae2726588d09d097a6a1b4619492646799511a2249594b30ab0894834b0ab484b46d252584af94f196564a5856a9a5c44a9491122356507f0cf4a44a49d2be52cac9491121d44a9a232409b29e6142c9610ee1ec81a6e21479292186508ad0bb92a9992d31616961469137324b69993344b429a53c998d14d46589306a1543a9892ee4fcab95b27413a618a11a6344c28751b4a486990a256678a7992256a884ba62244468cd2eaae866c32415cae9862cea597726232cba93712e40d353122bab493a2342543499a5957d)
(k 7 34 0x2620a692a624be9a508a5b4409490d26693a54c9d96e27c48856a3e2244c8d12c2272c292f023c1c99a22c9989f1361fc5196e124ba8c30b21e44e8914b42a69ca6a10a275290ad0da1cc468915442ba5b88d11617c4986f0b727cca87f10e59c4e5371020b71e5290cd07f4b445aca25c4a94215a6484c44d52d30d031ae05726a2b4d333c2b4cb)))))
(br 103
(br 98
(k 7 29 0x712645c85f1422543e8510732142e8398ea0e22b8328d22e64382649f1acc282b8c6276418b2b0625e8183492613e2984f9552a260cb79612ae4949b90925e58d070670864cc3187f4acb51960d24cc6585b0a62664b8951162244c84090615c5c96e1728e89b)
(br 90
(br 92
(k 7 25 0x26e41c24c2788b20658c418f612641c3d90e1322291d04986e50847c3fa6a4c49693327e56c9c93b25613cb186b16320c47c870a640cb793727c1ec8e85310658c2293755c41c698832669781cd7326e55cc187b10a34c27d0315c1ecd7)
(k 8 23 0x3909792e4e8571ae0f243881a0e03b8c63443ca125b85d16f17d2624e8e203c93a4f8e61a24289515a2065785544e85448126a96ac21941cc4892d2b44d4af12a4c8424a48ea5343cab207b4244b8ad10a5e44c88724c62c568a6a769c825e4cc95a924fc8f87115a4b49d09693a849391392124b46b8d110639865242264928d24742144089709710e9c8a49222642849f1332544ccd707324c1a43c8fa27e1a43189308a1324a9391a26149a98924256a6e3020cab38a109742483832a7614c9b92b0970ee4ec9b8692bc98883b162726b84f93126e4ac24c6921c0e63d8d713e1dc9d88b0d641cd792b142b1858d6b25666c198571164bc631631331ec3593527622caf96e2c64c42f8d723e5ac34832a764bc830ad2b647c9f8b1a6e1cc3489ba762764189da5e66c3385692613a8388b34d29))
(br 79
(k 6 21 0x9794b0ce09b4cc7325606715c1449d34c5849baee0e6328b912b26e498bd8931122844297d2c64b869a122969095e15e438449225cc4182bc771962e42f96f40c40907)
(br 100
(k 6 16 0x9927226e90993206284c595e5744e5292c25bc16719c43957126578b28d25bc3e8a11164e84992a26e48909)
(br 64
(k 5 15 0x26e59410a4b4b73349082baaa1a62a85ba4a2542544d8d240c2e49316522c488cb)
(br 87
(k 8 24 0xaaa5a1362ee24a3995a0d24a8cb9810f28e8b3a5e13ac48968ca0ee2c890ab227e21c999429b89986952415c97867336c590909d22415c4e95d12e2544dd332441cc2b49d12a1a69a98b2aa19c498668951a4991371392925accc98b326604929a62484fc9d2aa34c4c95930a16526a5549d2b4c486524a2d28e84eac2be89b81455d4ccd10498b2a664e98930a34c448651651a62c60d2b28891392a2aa90a484ad09cb0a2545652d2624ec4b56329625c348552842624ea6a4952916125a4e50315704c8ea4291f0d15541c94d19b4a42a8ad103484448aa93a13a2289694d19471c969832524e481844a3a9a8c6921494b9)
(k 7 30 0xa4aca6142147913619c214551062ea4392905ba5a368839162ea4982625c96f1264eaaa0f62ee22cb74d426c9a8e613a32826cc297219c148591265685ca4a0fa3081e49a93a524398592b2284928832fa668154b726a1948906684395a4e99b1162849913513a15c970b726e4749515b252544aa8851165bc4ba4210a48899a12172818cb)))))))
(br 98
(br 94
(k 1 0 0x0)
(br 96
(k 7 18 0x4c89d25c4e4b90518b913c2e599272172b6883a5626e9489cace12d19d331072ce3289c92913a224770a320c20c3290a0724a42c805112424b692e4f84ac4293e244329570fe54c475072ca32c1ac9d0ee25c8d0990c612f28cc99735542998124a08114d5312b242256b194d2664e84c89d2aa4dc31a5a08b1351f0a489a18c908ca0b94cc3709910a2544b86309a4181c8a990625a2989992a1b49784e94d18c4b4a316f29aa49894a4b7)
(br 132
(k 6 19 0xb0856c6d1c52d1292f24a8912425f4a495114b0e69289689f12d2dca494229e30a9494b12a544a492124a55cbe92e292274990851323296a5d4b691d)
(br 64
(k 7 32 0x12b5449791f2ca2344a8932760e42c92909f12424a5a91f11a2542a86d2664a59929e12b27c4a88d2fa594aab021324e88b0e20094a44a8cd09d99a4c8b92dc0295341ca524dcc693b25e0fe9285909223521092aa22dc4e94f2844896d0d212e16e4f88b3722744c92b2da55c13f25c3186916f4a4c28cd2d5991292aa60c9596d2aec48930c22452d06329ab48909514743350304d32c4d889)
(br 50
(k 6 27 0xb592f2de55cadac24a4338853125a9392e26152d13f47c648890935e44d51d1350c42c88fa4216ea49692da2e216aa488fa6a4748186b89f4842c9792d2234648891634a54d)
(k 8 25 0x11d544c325e1862784f812ac0a7254537107264c18aa89da7225cb79892f22729693a06224c4dd492f21b5611b106953c9295125e15c1498123a1847f0c30c315cd70754843324fc9d9511b49a89504912a0e44b49d4e4a485d1511446649d8e63323a83492616e90a5212b08393a5bc9c9330eacc8991164f86b12b0fe40d6714220c2649b10a60cab9725a84d4908730a24cc9d24a4742c8830ea24ca98a120e2b65a85b8ae47c468690852d64bc928610da4844a859272474c084d27e2344989b1422d47f3342649c91d25a59cab8730ee544b58d73024844b86187332e47cad9332aa1a44c8b94dc45953252b681369b89ca0e5a95710756c4484b8671161d4770de13e3f81ccc3116234d719a4884e4398990ce4841c89493a5241a48faee1324a56309ca6e8e81449f06741c3887d10a26cb92d44840c69a99a214a896d1066048e8972dc87))))))
(br 143
(br 78
(k 8 23 0x1ec4e4224cb9825b88319a29253c544512e21a6ba95e1a6102254c3192334418fa1372bc930b71a68383b949186478578ad11e488b897548424c5b8c30c11fc1f4d31071cc27cd102196e1269b95e1a63264f89eaa8255551020c32bc930fa2e454cb98773446490e13b5346488b0fe21cab90711e60cb28b70c6334418ce19a2bc5b87d29e2a6908438e63369493b2621449b88905799a5cc9988b3444cca99922d24e4a107d2e42dc9f05799a33830c9d8672ca2dd3926e4c4b50b7545350af26641c9a94f1552dccb)
(br 68
(k 8 30 0x21427c9d89327e61c2b50710e94933029a298ae19c3b86196e296a886d2bc604484852e29286190e0c2658a6a6627c304d31a21825ea6e0c2264810578a484992a27d3720e1dc3098234c2dc990fe21c3d06094f4a44397d2eac982dc52c8130468a1218253c84869986b785794206d0952f42495e1d48483298241c6596f13e324959331424889b860d4b0ca5ccc9ad255cc597d2de18c418a12a249499a3a2521dc3f89e26624a4f8d31864744397218624264a6a10a3445e90911632cb789513224473)
(k 8 42 0x3e8619064ccc10c134c2bc4c89593327e4d55305e1024585f2d42e44f93365c2384a8ce13e438699292965088d09f10655c40ace03d90e55caf1cc30c184af61c4249496f0c61352dcc30e661c3391e10e1cca78d341c1065a97315330469a42172648479221332dc23caf1226689499608f3340304532d2494572425449a8b51a60ae648cd1321d452d2907b0b49d8bfaee5ad370952664a46713e2e44595e20439883069caf1595dc1f86f4dc988b90af4e434c4f0b627c334732764795a2ae3f833ae60ce9594f1291722d44289141c34c14f694851372cea595e4245a9351225e823cd328415a3344c8732bc9084f0c61643c85791e0e25e82143695a64c3f99226e4897310220c3e85e9722844590e0ae1824f90716ab781251b49487913e4787120e698bd12a22c3f8c910e53c7709f32c93)))
(br 148
(br 68
(k 8 31 0x58c60c3e8bd2b6908d115a2542783d31a6dcc9890a564bc9d95d17b0428ce2193aaa96112126e54caa94b5344ac0c360c3595b55460d634dc9f93306092e4853b2fab482765b87b26652c8512a2566094d424095274c316e2926149787d109534c109e0c152c4ad5d1923aaca0c34249b9071ae23c4386096e28c9d9211a63084e857a121dc658c914225c56884aca28c7310919429a26e60b0a5f4c89672c2c08b185e94d2c255459d332a22050917209f3045b93710e1cc4b8ad2c2c085b90930a674c39612aa2e4978cb0b2c6825cc128c4fd5d14b284649494940caa9871cc319c498d330a0da5187d09e25cb28574af0a125c9593366d3505a5372922f4c48b4af226e1a95554f6143297d304c09332761b4509091555756f)
(br 78
(br 105
(k 6 19 0x1374b48395f15529ab68ad907316a992116326ea49b10a264c9c896a6a2aa4989b93921c41d3f04796e2d53b0931829899b)
(k 8 25 0x266a48a989730ea792b2b6ae8ada5a2ba5b825d5d25ace82bcc35840fa908ad25e0642bc1f4d11c5550aab52584ceaa212629e9699b5a4306b388f0ee186838b5a6e2dcb79332b69c80f696aca2aa41cc342428cb19095340a224c3387f2bc4ad0925e3c83982c261b0627c978af2565a88f0b09863284f8ea1dd3b09511e1fc308969654ccaa8a30e6658238831264bc998af14f41ca687510a23c9d8b72e412f4849c8d205b92abc86533a20c568b52a22f2b198d0e40c93b0921b44854914d2e42d52d30425c5a8a31962e44382ba5fd83276194c329256c9b8b926632cb74c4254228408695e43e9912925849886d0c22aa38857996126ae8609211d40c8cd8f22aa968d10d1153212618ca3064ecaf9531365a43994d2924c44a92b33624c9ba6a03d4d41a4950ea2dc4d8771a2508215212e56d04e54f2bcb19a532a13c3996f10a10eae93b2622ba8492f20e254c9))
(k 8 33 0x5bd3703888f0aa92525a0ecb295a4ec1e90a6195b0ea1e45c89b1372aa4943389516a16a9589b2f4af1160ad34cb09592b65b4a793b0b622d0708f0532ca2d42f8750b52544ec8f2bcad9460d2af86989520e2f46f08f20e3f81ccad13620c4787f1a61c42d4952b622c3c93e13627c5183392a22c3e87142434c7708325c2544789693e4c4a485cb4a0c6bc86113727e54caa9492a292817a30d3715c408b92424c4a487d53419c7f08f08f555071212124b89d94d57cc10bd0b512e6194204d87114634cad1bc5c94b10254cc38951422d43b8278d32be4243888b1424e45787312e1949f11e41c7b15d1722f49a87724a4244a87d14241cc909f0812b4cb0530da26c519a51860f24a9252121f44089710e284d7)))
(k 8 26 0xe1a721ec9524a1d496a6e1822149c9722844890903694925628d372d40c123a5792d142525370af2e45a9092de5e97309516a424488ca2a24256101d89f4dc5e95d0de6982a65c9ae3f828c9f1722445e8612042047705e9464b81e57f13f11c4b8d30fa2845184d2de1fc3b96133435c669960492d4424670fe40c6482880ca425612a65a56526a9692b12a1464989f9353244dc6709ca62be89689f2d4af0b51a24d4ae9a62924dcb909725a6084c4a695326e2bc658645654b4978675a41a6aea92292a884d0ad2d45bc34af2175335390968fa60896a122e4b72742de3049d26e5643a89717a5d48e9250ca2045c84ea0642489))))))
(br 129
(br 103
(br 74
(k 5 19 0x5aa924c4690f22724ec9a94d1062446895b2bc148c92d25642c8991125445291d)
(k 8 27 0x668a68b525a4e95b2aa292b38aeada5e4574c915d62c192aea6a18ab481772744c87315e4ed2f58462aa219a55429d6f26ab184bb022c24d4d38792f2334b9907192664c59632b6535750b28990bb2ea6493a4b4c49552d25253112d09693a66866a5e32852466ac2132ba8c93025444496914a4d54b02f90e14929a4d49d334b3afa25a5555916d4e4224668b54848e84ac8e9312d4978262978b792b12e9094b10e4e4b527e2255d15916f4849fa5a2ea56cbb12d1494bca58a5a3a69462a6614b4bcafa6a2722729a9552da5642d55d12f4b4c0a8e1262ec3d8579162aa4b85da3a26a9684eb3210a6296f102a88a395b12f484959310c34d49c91d34cb904f84bd2d294bb0bb5449996327613e8e84392625e4b85698652c08156487087554c59810d22b49d93334a1c4a59630b94749a8aaaf25a89c89323ab38c503aab25844e51d0b94b4269512d2224658c52842f25a8a89392ecad8c5274d5))
(br 61
(k 7 31 0x9788f1225a4a68cd0a34b4334a71495845952b13134c23caf30d0114a1866892111209daba59497986648538952ca1b43289711e25e57aa216a08f30ca58d10ba164448a7116578cd2425686197a57c25e6188f1ae4ed5304049d25a4c4459592bc6997d26e6586993727c4055b1823545c8eb)
(br 144
(k 7 32 0x27464b06234c48794dc9594650c314c105e4bb4dca190a524ae9630d747410ac191e1ae568aeab22922eccb09aaee564ae87f2ce52ccc84e8cb2c65b4a48792b22b4479865794d09a8c115e9b8b94ec30c43ad62dead9a72be3ac4dcd32fa26e0c531a294a6a5a4e46b95534e55cbb2de52c9d9a518626e979351d6a98524c196b2e6194838ad11e56c4486ba8652c2753b2c62bcac94d12aa88619963ac6995d0c54d4a7)
(br 128
(k 8 29 0x26a09a93a9794d30cb28bd25aa88554a4986b484bc6893a25e4b4c18bb0ee3445e8c94dcaf2b218a324ac90a26a5a85a45dac2ae8a6a7225a12a5794327e4bccd12d4cc0795d4b485199a12aae92d26a61a6209f4ac9695526a6984e52f57c4d466981102574a889b9691a6102628cd4b430cd10a33245456114a2f499a8e2de19a0a327ca58815dcc58a74bcaf9592624e4cb0b526a1834acae89712a59c9d28613b4d537135594aa89a9752aa594ac8d112a9c8cb26657d7d1311832769b9ae18626a9789514f4e49d95d1264cc6baa6095a6a9c94f2c6674d09952c26a4b889cb325f4b29911395d4c69812ce5a4348893125644995d1ae34cd5)
(br 98
(k 8 32 0x15525a334ca99f2ae4cd373325bcc598129e32c32826d2f2049594d23a2543997d0518de6a93b1723066b95f09554c2fa5845e95e1aa2ce4882da31aa24e94723a2e45e9466444e57509d29ab788e96a06ba6e2f43f92b0de1cca32a65bc5385193a2045aa5a23a4ac9694f26e669860a32c22aa5a93b4bc2da97867122194c10a311c5bccca9e23abc897a660bb4bc7712f16a8385d94e17225e6595e2729582dabb8af1af30c594b68554dc2bd3b4bc30c9529e1868385acaf194cc85c97a2da9589794ea894d27c1511125cca987f4bcb094f30c14728d2f4e44bc852c63345451d1160a730d4d04bd5117a26cbca6e59c8396b2be4eca996112e50c8e8b92bc6093352c35c4a89f19659d5b)
(br 149
(k 6 27 0xaa9571aa5852f1352725a4bd9731322244997f2b253cb188b60ccd8eb2bea88b533e6444a967296334bb93b)
(br 157
(k 6 28 0x11d08e98654ca18af2b2294c28b529ca59552b65742de5443487923a2d44e94e6249f9633265dcb597f28653cc59532c2354ad8af272968478b934c7592f)
(br 175
(k 5 25 0x23aa896916a2749997624cae94d2de254a98cd2964fca484bcbb5dc51ceb0bb50c69899ab641cb38d7)
(br 93
(br 151
(k 8 22 0x5399b30a4fcaba9254c61d4312d1122e49c9491925653705186f5dca98aa8ee9a8224b099923abc9692b2186609851726a8bb85ca6e56825c9b112324528570ad21c5a9511512aabb8409720b7ad6a48cd1994d4cbaba2ea28c5a9953322942b9aa3ac555592721a2554b29593666544196b06f50c4e8b6a722245b4cbaee9689689694e112292d48570d2478b912d2d42d2439aa2a69c89c9512a666cc1985286d786ab2e3251d0609376ec6a52d0d9ae65dd5519f5ac26ecc8a62cad784dd6565c4d56109d3244b4d785323aa189b96126a9893ea38408d509b2ee4fa662b221c27c6192e2a25e9551a226e2a24e88f1dc544a7262294af)
(k 8 24 0x2b63345393913e27eb59c93426346594313a28d2d0564b51595557526a21c668baac22ca408669921a44d4b90bd0ad2245a8a11361aa224478519021ac9705e986b7843aa632c554224a313662421c519356d42996b1024f860c4d0f234cb909f2741865194e14e668b68d250d2d15b29a26cbc96504d564b595d2a64d49995728652539051a5a69c564cd1964fcab844aea50c4b53326a274bc949192534b0b2216155466b3ea38554568c113a2e44f8751064cca30bd2b22e4d52b650d5113913517a2845a9572a23444d89f2c2534cf9790b92d23045e8814c4348ada724cca984989713e534244872c256c4d53317a19a4097b2a632d4f28626aa48c951d1d))
(k 8 29 0x4e85bc214668bd09d20e1949509b99a2a95d27e2a69c89ba6a13ab09862d44188b034a42898a6a6186186e55c5085714a2d52f0b509920e4e8590ee2048708f16a2b46099a32cd3041cc32ae26e989813048e887126584528911162d43b8be087186409724cca7099a5e1728e9352c244826226cc129ca588d09e54cae93523a2e4508a515a3443588713e5849704a93726623a609310915844b4932722ea428c91161dc4d86189792a4e49688b1321dc4493311a1549d0c92f4a71721d4528b52ee27ca79463554715e12a6b8eb))))))))))
(br 104
(br 93
(br 154
(k 7 27 0x1694b4af8c926650ca591f29e4c4949490d64e863d6d25a9c835447b065a89c95a13f13a16a4093119253d47266518272c196a4a44496e16d4e496a5627212f30c9d2bc292272969331375d49d23e4a4524b50792844493e0792f25ab0217351c9b9a62ea4b4bd03a8b51122757713e4dc4387930247427d6d32e0feab8cf25e50d21043822986478b5256164658ad15e2dc47ca1a724cccd)
(br 170
(k 8 21 0x10a618958274cf20223cc31a650ca9a5e474a385b5532e29684fc9c92b0d6224a793a6a867a1209d25e4fc770c64ac469460a3aba4e52f14752c448550b94acc090927c4bcb718d1125e828d2f00d54ccb89b9a6224112428792f42a628d29306b785684f90a8f8a98e610a5c896857a5e4fcc316b55c30c25d2908550ccf4844848482dc9718623c2b4d308133c4f90a51c6a85e8448b913e0946790a26c214ad2ca5c495a5a405591372b64bc4bd472960d327d291292925e85e8c224252d431060612f4949461a68083b8bd60c23cad12117a4745c94914928c4593f25c3063b93a12e6784e58316e1cca78cf55cb5)
(br 142
(k 6 21 0x2ea1a625e25e52539296a387323e25e998b0a5a60c4e4438494c46796a15a4685a97a3242723a94925a5c8891711394b4d505c8d54e4c68891464b58505d55b2d521)
(br 144
(k 5 10 0x149286272c189f27e2ba2ba5252927e4e4b514f292ba8b6a6e19e2291f)
(br 174
(k 8 25 0x5249d4bca192b0da53c4bc7915a4c414f4a4bd202234999312722e44e8ba81a5942e45698534c95856d2f29eab82b643a5e578ba9471535943789f25c25c594284d32dc958a31ac8505d5610d212cca8a329e62cbeab654c5952d2022843985ba364ac9999a1394b453d292564c4c30c32521cc9994333c1655249d0cf424a194752c2144bc9c8e2584a488125a2925658f09f2e404f4a5772744e47904796e4bc4fa622a6184969390752741256109d2e4873025a851851a8656428caca52252a989ca024cc2526189596ea782dcbd8cf11654ca191b266c197519f2865dcb0a5ea3812e97a5a3882f53116e404a79432565b4d39572ea1e4a395952cd5)
(k 7 19 0xb69372ae2dccaab611226e27c398b090eb2931564212564b5286b884497a2e21aa27d4726626ca78b728c5c456cb8a5e3789f9372e261842883286678a99396140590c25a5652e21bc8f1021e4508732361544e99a0ba224b91332a628d2b09d16a80897818642aa64393935a654a78a994f2724ccce8a356529))))))
(br 142
(k 7 25 0x32c5255301d4b92d4509090a1a5e6a85aa3603a96a908e607b15a604648d55e49512132c2d48b13226c1724e4b51425842a8cb1362b44c90926aa5822caf094b284d11216a19620d3921232461186678a999a15e59490a5a16e698a3)
(br 105
(k 8 24 0x15525255ca18652de594808578f623e6689a866a0214a448a12dc58cbb93b1161ec5a9012924e4ad861a5a5549488954c33447c94986a38808cd59c2de224429312765749d2a62dc30d1f33e4249f0a3a5a2642dc9c9812aa214b790147caeaea08117a2344587b47c4f8f213a2eaa383d99a41cb391f4cc294969392a61cc5c8652924c43a85196a4844e4b7a3e335590ae8c310264c468890bd16a2dc850fe5644dd094a4b69752621e44ed2113b4e4669354bc2342144bcb54a42b2948ea0af4047f112264508b714a1125e84e9724c487)
(br 81
(k 6 25 0xa113223c9c8cd0648448950f652d2919a21460c870ee264af08713e1fc4095a129196aa879132234649092ca2152f2742755f2de56c4d5331012dca38bd1722946a8b5)
(br 97
(k 7 28 0x9512d4dc0512744ad0917a4b55d08a1549a84493b2965643992f1a54dc3593f2562f4a4a429484e91e2baba81d95347c10c25c6c44393a94847d355942249f0b21a46550909d12b254c19852864bc2752d0b21242247b11e55c850895842b45d1322525e859496979092154478bd4dc2e9611e5550cf1122751b09d334af0a794316e4e48499d2ea4c4c28bd4b4a58ca51cb784486692a5544d42b48732a25447947274468bd4046a8b9)
(br 169
(k 1 0 0x0)
(br 185
(k 6 25 0x6a89f1022e44e9090b74a455d1f2424bc648ad0d50349aa46c4cd290b6ae84d4b51fcaa84b93a1cc46899139252568a51920d65c867a1216e968aaa3e4847b17a2244789b)
(k 8 26 0x4fa5a1722965544290613a4b8610926a4cc96531228e5d4aa92d4e44cc4283da5a55c7312d26ac18839555242e43a8d22722aa0e6b2a6e0ba1d4b908310c275331551ac8d9012bc25e6a9592422544489904b96a9b8b92dc2ca9689aa664d89986313913a52c9094920c4da1214246c4f89b1122649088113a3242d4969724cc4a91667896813eaa895a124ccb2ac64b4b68953325a49c99e60c26665a5e9482aa398aa8c6b18cb47c47c8099a05327c3988f2361bc5b879242272102272ac8f22660f241972256908e49210fe6cc2c6a592e14cc392f27e94850c6b2568d84b92f11650c4bc492721dc998792744a43096f236274999592422565c95729450c9984f9063981cd290c2204274832ca60c3c92a1611434855b07b25ea593f18b4cc4cd2b2ae0872758320209d21c3caca13a4a8998ae1331ed1b2bc2e44e9922366584bd1b2525949b33c4a50919a2f55d))))))))
(br 94
(br 93
(br 151
(br 97
(k 7 21 0x8481eaba256ac89596a4fcb48a4a3a63c3888491d5d42eaa8ada30a26d43036abab993103ea564fc3c97905d224b98712a6aa89289491b1364298a10e22463c4292b27e2bca70e223cad1591bb30a9493f4b4124538555734a4ce8299aa1360ba4b8a309e20c9b91e65c18cad13746d4712d4041e4a88ad2624ad35)
(br 153
(k 5 12 0xbea39875cc6b8af16e2924d8a4ade15ec1856aa624a46c9f8af1365bd97)
(br 91
(k 7 30 0x21208726c2983b89e1544a52d0b21c46484d98212926c428c114250c479061351b48488522420caf09b3ad5313706c544331531e48d813c44a86b793115326e50cbb93160c212438851122529087726a46c9895a1535744a5834ac25aa994964c2845794715a6984d8d328635d7315118352c9a9572e6236a383b81e08c4b84f2de27ccd8eb28c21c2083314e2944f8c915e5244289b8ad2929084f8f226ecb8b52e626e518eb56c52501)
(k 8 29 0x22452d295548d8c12de2aa37844a864c45657521208521c5a969192484ba8d32da2a64dc5a98b5243c8a11125dc5549f236565510544d550c354d32ae46cca895ada2864d84953f09f50cba8b52aa4acabaa64c55d04dd5311e2bc1d90e10c29894ab20a754c730a716a278792de20c4f85b50950c8da5a11b0dea499726e1536ed43153614648792628e813642aa623aa195b196354c5053a6e0ad4dc928e64ac4954912e5748d91d073c870c69b8b514260c1f84323620c538972ee55ccb95d292ad8532de4c4378ee27e50c6297523a4244a52525a5b57311d2aa46c959494d408521d6916a174ce93519646c6a98315a10c4786f0b51091124a49f34c36a18c8713e5384f8a610e13c5687911235498a8612e75a8e1061375a4cea522963194328e4d451c4a48490ec18539433366cc5087326a5dc9f94913625626c9a9490ee31aa20de8d89496d33660c4191e15a759462a24b501))))
(br 144
(br 142
(k 4 8 0x56a6e5345a9492bead979)
(br 97
(k 6 12 0x16a106494c10e210a478871552526b83695d6740ae928a3212b889b88da3eba82524d89f15e29c850e2628298aa9ae29cab97115a50d35)
(br 181
(k 5 14 0x25c0fc4a4d993e2044b84798246d7754cb884baae28c5386f)
(br 187
(k 8 27 0x8f826aa791f33a9486b90e494b895921232423cc09934dc932de46c53d5b2aea989b88a1bc0574a4d99a32b22257b04f0f2574bc94b26a304b8aa612d4a443ae634caf95705746c5356f056a6ead8449731929284fa3e2a62d29688a5b8ce9375242e65e4aa91f24a2524f957236a986f2929f85554b2de55c8d9252ba4b49fa562fe035d2954c9b99b356a796e544928d9a96252a48a5b1a65c225790b75bc35da71554ac1ae5bb061cc2dcd300bd292dc870eb28c5fd3f23e3180ea49929041314aeaa621c8d)
(k 7 31 0x2dc4791b2ae35c184136314b74d4ba925112304128750d72144948b0be08935c6091e0a65285b992192b884585727e524a1ab62125a89115f16e15c24c712bc4ac9b8499ae3b8478a4a6e4b8969371145cc19855537256494a19352a25b8f213f24d571730af2dc5a89131618ca789747c4dca791a25256c608a8a860fc6988707725c3993e15a2566b8890922344287311e1742dcc129d53)))))
(br 81
(k 7 21 0x4f8d514c4d46a8ee46c418730770fa4dca194b21c5649b0a8aee495490a39269f8ad080aee1bc3985f1423463188308a00d2b0355832b252c6094908a14ca789f33650d471364783b9751928e8d198315a4fcab84f926198a383bb064fc3989b2b24ad6b09b14753c958c12344d46a93f2562345694e0631024a49b15a1c43c88712953c5ac2a8c510a9583884891e4f89592d404c3)
(k 8 26 0x6a8a98eb29e0f49f0932bc14c25c8928e0ae5098613e37841a5612b27d5f0c329c102968acaa26741124fa1225c4d8a50a9b0e5681390a2a64b4bf8a996b4fc8e9312ae46d5b21c4b42949492615e959012664c4af9ae2ba052d255653718a46c8091f266a9892a860f229e4b4a1aa6a38a992b53423c1e93e4c42b696aaa2124aca995b2aa5d49886d57c8e96e25212b13735c7928e4fca585b8a6142228911310cc6a8850791c453c848821422a6a794313c4c45d202ac83b8872860cc2785d2aa20c4b94f29635c53af206b8a63c92b30c1c49b23a5a8449291929a8a892920250c2295b2ba51c699752361364288f524534aa8570a6256578b709292d2ea2569b93f29a448cb06d29a268830fa11253ab2474c1))))
(br 117
(k 6 22 0xa58a596f12ea98a4a7e51c9d8771962424ac9f050a764d49096e29a2429d94b56d292ea59ca794314746c5c8aa8a747c8e92f)
(br 101
(k 6 19 0x1371494a45b869a5e1b44bc8f93b16e29430a42474484aaaba1a6968a4853ade2dc369812baa38910914cc398849aa1268d8a8a020e69a8c5)
(br 143
(k 7 27 0x5544784a49715e27c24832847aa64a4a39492562b44ed210895bd4d236608aab2a1b40492144188f2565784f102488a590e2a26a88d890a525a85a88912239829c9527e60ca39591594a490854d3720e9d89b9295bd0909f9852ce27c1e88314e1c42248516a2b4af09e51c484c12629286a89b94f28e54575172494988a9ace8e82bc974d44dc8d98a16a8084f92134c214b7)
(br 105
(k 8 28 0x8f1e5474249587b15e4cc9b93f15b4b4be89d8d72c64dca892b0ba22c528af554a494d4a443935224ba89112d28c4b4b50ae88725a535291225d58124213b12d2dc3b8831869489b182544b7947266354ba8b51221d42dca31844b426e555210a10c25a9251aa30e428aab3a9488d92209b21c4a52d4042b628d5d1254aca199325a474909752928489495312b2d430ade266424564792422e5710613049304989a9ae22c5a89f2022b647896ade15b2bc874a473)
(br 128
(k 5 14 0x35c1c4538ae9462dc3a8a125e94861aea5a8850c3164448c9)
(br 165
(k 6 20 0x304305251462e4b79432ba4d49593124253820c568b529e4acae8a31672bd550894d42ce5ab9216ad790909333a27e54cc109e92854cc151c27e609aa31424c714a446c91)
(k 8 30 0x2c6a988f13e4fc338a49460ae2549a8b90e256c529250a3564af8a11aa51c478578418aa9351aa6192e186ae84a8af28ca70c10f42bc6d0951260955544853503d294369250a542454c5d2bc8904b9122544692121c23c5789710e23438823c4b949276204a38a7554931555749285792d086694909474244d8b912d28c6a90a12a1124b89095e4bc478a30e24d49688727d29030c92aa624cb18a326e50ca71125c44a5492ea484ad87513c2aa5244faa66ccc992525e2429a8a50931d4b18a31cc0531844baa658c9290913613c418731aa45813c4f85d14a26c458a309325c4a82b0e61421e8499821260c85643c86524c290139263044d82b1162941e89a09730c518c20871e4af13f2b246cb195f27653c959514241952f4a426c750731244bd5b0e25a83089312b29c4396e32a25a305750934946a89726a2d427a6624441c30e254c325e28c54c9494d5e45390a2e4ad84a96e4ccc5))))))))
(br 144
(br 64
(br 143
(k 8 29 0x53c2ecc994b1070aba925da9a958ad0872942aa60d2b33c53c9714d34c314cd2766d42aa292618b59769496d0da62c6691b15ac2854460aa652cb587308f21c458c50214c532e3054d0ea1b4be8ad2ec5288d95533c34d7915333416a3043388b1a623c668a515a41d4d61454d3b4fc75827d5f30633c9d99609a0a40da4fd2913a1bc2895a33c5e479179254208498e20ee41c390922942c85b45da525c85d8ea172da856aa20d214c838670ee5a45b8411222944a87925c1763898a13a2b46291232c244cd1d69a8c097916b0d316aa98870c533cbb8bb5545656d09d3349d8654dc15a27c838a715526e6088930c628a5163106314ac99e19eaf8ac96e26e658cd2923ad25)
(br 148
(br 154
(k 7 21 0x1772da35ce697f32e2dc629850c35cc31430cb70ee3325d88b13e2a6b69af0ca1ec51a9e18634d6709d32c16aaa99e2ee61c4a8b698a29c67abe46c5349ba7e1772daa99511165ccaf8972ce28c13ac1a9e32d0715d4ec574eb)
(br 150
(k 6 21 0xa79812ba1ac209692b226c449860b553c4f8a52b234cbb146544b68a70c316a54c5ba6e2aa6785d9961a63144498d34a32cb489d2da2953b09f16e32c6198214d2953f)
(br 166
(k 7 22 0xc32d2958a711a294bf98f12e714af82955f16a19eb18c2b5a6942ddbf11a14e4ac5d8cf13a574b697b38a634c30b52c66296f524614a7b6a16b30cb98a516e8d85a8cf182b398314954c5ed5505a861ae64fcbfa5628c33d6739a6044b9092be32c608eb52c57d5b)
(k 8 31 0x1a62d45d89b4dc3d8771265644588d13e7145aca731e575552e61763049b89d2123acc18c54bc5ecb48305695bc5dd5d0b753c468a4b366646158930254469c97b066452b06785a8cf13a3152f0ca53c5ba92af84bc29cc114635cae94f322aa82555527c5255f15532c27cd3097aaaa885d99e6156d05a8bb1495dd5556c4ad1b0a7112254619772d23aca78932da32c5b89d11a05ad6a761492ec1cc4ad5d34ca78c51d65285a53714f1d43048d12a12e2e8aa94a1766995116d4ec75aa60551d62744bc5d95d2c659cbf8d3555492a2654328ad634176a495515a274da9952ce2d65ed373022f6b18aa97b2eead82d53b26ea88c9ada5a43291b5f4306aa89714e754ca9631462545a96710e1ecbe859cc12b26244988915a5f4b5853aa61ad2d42d11a16a6298657c9d897b8a1774accf1d6a593f))))
(br 169
(k 7 29 0xbb92b2b2928d72fa53c5dd2d3225b46951d2ec568628ad1265a88daba1ec52cbb93f31a29cd49632765a42d4a4a125f48e94d25a59cb68628921e44490730c4a8a519a2f26989793729250c83aaa1552ec6989519a5249d06b9769a8eb)
(br 103
(k 7 30 0x2a22b42698d2f21d49d96d2e44d85c92e2944dc79092254488693125a45544acb52742145a86912a314bca36292668b79512ba124528950f24b5591120d226e5d943302134528c529225c30859092244668894943344e82bebc95a5246b87125a5a8a54241e4544b915a424268a71962943a98d11226c4eac60392d43a89d18a25448895afa25c4b50919a5349d9060c32c65a89b20e4ed350b90b95441249d0f66042d496a3641c3382e8e2334d3)
(k 8 30 0x18abb9764d4a18286544a48c52ec4188f366564d189bb266b8c199a17c28c9d0bb12c1466b8e6176564cc98b0e620c5691b2124d97313f26e6989b8b718a658eb4bc2b65d92b14e4d49313f1374946295d2364749694d26a25a535590c52244757d0b534c4a986176256618c78da1543c8314c326c3153f0c524c698a5035cad2e63146987514e41c32aa22943492b2d42565dabe186b38b71165c829c6098662c2386710e61cb387720e57c478a1ab633430cd32fa32c9b8691d6b587b13504bcc326a5d96b2e641c56a9618a958651a60c34bcaf98d16e1d4528c513a1a48489a9a6cc862c628674bcbe88b2c624caf8ad10623ca712a11c3d8eb27c2e53b)))))
(br 79
(br 143
(k 8 28 0x3c95519325c33ca71724ac4294f20e5a96d1071a6578c998a2ecb788f1822dc4fc479a72764dc958ad0f659c8386b54cc485dae60c6648c98cc8af4fcb68388c92da2ec2486b1062248716752c5553915a5bc41cb90bb23c182a68c529c5dca696e18a2bd3b1a64dcc31d60a730c9d9961735344ecd3296af84ec34c732d4a78cb0772ec249370b254416a618b70ea5443d8652a61cc970cb294614cf05a9865c81c4c31961245288b0a26042c8bb31429c890bb2e66482787311e4e4911d69a82e4c311e14e8495918211e1dc4b8532ec2e55f2de2dc658eb1a652525)
(br 148
(br 154
(k 6 16 0x16d2ec5dcb515d16b0af5b45c88938a619af0f6a789bb1e15e6595f13729e838b6a762aa2ec4d8952761dc4995f3ac554d3)
(k 8 29 0x5ac17d4acc31a6aa89bb1e2d69c85d91a192b98750d356ccd8aa8cf1a656d5f0c32d6194cc9c51956bc9c95f52c9f814eaa98614a69852cc15cc75a5e13a9d82e4cf06915c6980aa574cf27e4bcb99391a46193b2745d8a311e1f45e47916e15a3a8a50979772be5cca5aaa56c3a99127e4ec710ca53c34cc12d41a629d552f62542d4c354c4acb99512927144a96327225c608cb10930cc515d0c52ec57cc109552441ca70cf2b4274b90bb2dc6482749532c3284ab0a15e528eb03c94a69834c62aaa4e4750eb4ed6d04506188a54caf1a60ea3d81f53727eca8b916a66434c5d94f2952d02dcc314f54d4932e41c41d3f0bb21c30ca316f58c30ca7060a56a5884ace292ad8609962c659caa8731165b484897296272524af2b667830d4f196968619d616a4fc2d49f92d15a56ca534d4d))
(k 8 42 0x89012d1a4aa9512b2ad96a568630b22544184b8f21723388b1362442748509d2242e45a8e21725d58d34e26ec584298612620c3c8412a2274458911864ac2b4775bc4e4c094b0b926eb19a73164d4c9a0e2c630c30d792a22450906729456c5c8b52eccf04285a8e2678bb31433c545371766485dae614f0c3224ad96316a1cc959872ce41c41aa21dcaf87b15a4eca301a45c85f1ecb78e615a41859112124b989119230c2248529c13a6195f30426e9d8832fa30caf8418bb33ccb1d62ce0e21865da6e698bb95b1861869b91e0c11124d4a69732566194317257c658eb1062866989bafa1ec2eca732658c9d8652dc11e27ebb8225a92725a4a48970ea5544e9354dc6654f0b71b713d6f14a21429e5bada1125cc712ec3285d8c129c959a730e59c8387b15a3ad53)))
(br 74
(br 117
(k 1 0 0x0)
(br 96
(k 6 27 0xc318507921263c449632eeaa93f11a1868d8b54a429d2b28618615e54c5ba52235370530ee29ca991e57c30d2f1161d424cd72ea11b35c3785ba5e6291d06b8ae4a43d96b27e3244e91f56c9d865)
(br 98
(k 7 19 0x10615316e579ae1551c44288f844842a524ec489435341c5072bc8e9860ae33c9b0a69864e8274af29c15ca507115516e46c3a8a513a5793b0b54744694611246c9499612b13628c5297746c4e5372a66685b86113a29449829033a5224c7119a15e6592f23a9a8c9)
(k 8 24 0x5740e294aee2924b89490615ccf25e5cc535430fe23c4d95312908712e678679265d448847c6927435c792b22ae33cb38690ad2dc6b85651f25c47d755e44d5511292a25d42ea126186794e19e24c478a728654c4682980ec4988f12959c610a7a364dc4190a29c2ae2ba9650cad20e0468e25695d16d1a4225592862ae1c8791cc46c0da949392a616a3895a122ca89494e9589708909355447838a0e20c336948892f22d4849b52b4545750cf25c2964bc39896ca89c94e244a193a6186789356c2a65694335caf0bc96a5a4a4a3a19e32ca51920c92de4bcbcb2a19247c57a3616d30cbc94f4d44d53714a2d45bda109d212524acaa66682bc24c8930c468c914a32ca3))))
(k 8 27 0x2520af15c2ec3f87730e59c83a5256c53aa634c4e84ba3e14e5a92623c24c184c50761e4608970ca23c5dc24c4d88d95e4955315a4486b94e15e50c328a71a4136348971265446096a23a5185dd530ca6981a4bb0aaa524b4ba9792ba4d5772b64e4c49631464e8a983698a5c8ae8d31294d4a684523a2753b0bb15b24a9692b2764e469b3625604b4d49d9a6314439251724e4c4a3e5b86293b09a88913629cbb1722b4b70a19764d4338650e64944893b14a2b4478c62925191d32413a9d8bb10618c518931bc474cb053c959490ee59c158b91464e48f94b12e304af10a2d52913a13a16e8f9a629c439432363d8eb09d0f218c5d94320e1cc9496312b34c2758909d9121dc3c89d25c274a706926c2bc1dd1b1a62d51d0a7244474a198a0ee41ca533c2565d87f20e3ac8d))))
(br 149
(br 79
(br 150
(k 5 14 0x17707f2a21a4299431725bc8099e4cc6085d96e266a993b)
(br 151
(k 7 25 0x2ec16a5d89b96f34ca1a129293b13a5dc4a8caada5a49882d4c315e59c538b73664ecb785b0a4a522bc56853aa22dcb39a6252c98619920bb33cb90c3907545432a6ae86a9291862bc4e95326e9c86a8355512ec3d89515e4889f85daa2554c114305f0ce21caf84720e65cb38b50bb1fd293361ec9d8c915e15c274d3132518369551026144a85daca2d4b98c12724ecc51292a65bc2b9d62ba9a901)
(br 172
(k 7 26 0x1765baee244b59530ce12529a19442982284771322b42ecb509baa61cc7f0d51ac24d3b14359c5c8bb9392a658cc793b212244c309341c2d4bb90e16e54c6a96720e8f82dd71182538a9933133304a890723e57d4b0c13ac1122d4608772be9492a08495e9484f10229cb78b90a68f6272aa85ad29574539432d421c9491614b4956112216a10e929aa0f2524af94b2e624c99951286354bb33c2d65a9530b5254ca96d2c25446a97113229501)
(k 8 27 0xb38838664b559c4a4b92c25accf30e29c4589116e2ec2d4d50bb324cd8d32deae867819e9494910e5b4b896f5dc33d6352c8f93333653ca195f1a6848ae8c2b02404a494d0bdace314cb9070ee4cc33c952de29c6aada4c4a78b71769c816a58c8712a5bc398a597209d21ca68d30ce61ace324c385ac43ace34cbe95e4dccd8bb16ea88539372ba34e18a64d372ba6bc4289523e5b8770f641d531550b998618aa98950f641c8fa9666caf8d32d66084a4c32d664ca18b92de3143054b07d2ecc887f0f666c999461767593b))))
(br 105
(k 6 19 0x1091325dccf0d5131102948710b52844c8730aa8f25c89988a22446ab216ecd8c117728c5bd3b0a72ce1a44689d4048f8ad)
(br 117
(k 1 1 0x14d)
(br 74
(br 106
(k 2 2 0x35d29)
(br 57
(k 7 26 0x535690b2a9ab388fb3e4fc59549169644448d730c9883d94352cac816b5953930d550af1ae5655115132e978578d74240768f9011121ac84a365bc54d5d04e51f14d564a595d0ea234af0f657c9d96f14e9488b136294998c9)
(br 132
(k 6 23 0xc50b3a52574508910694a595e5755508a4e943336524319810855bc4084e9820714a44f30c9791b266194648cd)
(br 107
(k 5 15 0x13f4a4c52d43d8911024cc648750b518650ccf11224c4e51b1a529a4e4c1)
(br 170
(k 6 19 0xa34e4c31b11265ac30cc50ce4ecaf8b72922529793a5dc4c830661a5259c6a49893b2924bd3914e252ac8992d44689caa62942dc949822b24e581)
(k 8 24 0x13905dc9d2b45749c9492dc524811422940ecaf09d194cd25220ca888b1772442925955d2864ecc89832de3344c9390cd66cb504987b0c64ed4d2c619a27a6e14d2ee3dab228697813a1fc572d41b89b84289119a5ac8fb022ee26e2ba5a8a5aa25ad8309fa6e6683ca76a682dd3927ecd815d3759ca189ba5e16d2baa893919aa98a189311f54cacaae5784eade0610511fcaf061574448948628a596e9c9264bc1465b8c523e324a48948c52daa586299a4e96f0868d82147f2040ae204a496a46c4f1392ba524274cd985292604274932bcac88f99a5bd0709c9292b44a43343f9394dc26e66891112544ac92925e10ab38b18864385d2bc46c990b51321e47b01a4b54a48313614313a5791b0f650827ade67851852ca192f2b2428a30fe26e4887911a2244c85d2bc27857aa60ae28c2149d5448f96f102539860a32dc408b50b763cc1))))))
(k 8 27 0x1592ca3549c87715a53ca19765448091f14e58c4c88315e41c2585d9261ec60c20c2f85297626c7912609316e5a8498ce16a3c8610da1c42ec850932642d4910a64b42b89b21c2e49495e0f20ce4989915eb385785790e15e498f62ce50cb193a678a69291365cc84961132244b79250e63059b1432029d86289c8c116a9489990216ec899f23621cb39461aa468ac85fc870d66bc448ad18257c9996f2ae26c4a4998992fe524a595756409d1f016252604ae8d529e4b45653326abb8832dca185d8ba41c3d93b2ce40553)))))
(br 154
(br 74
(br 117
(k 3 3 0xb74a44a4d5)
(br 106
(k 1 0 0x0)
(br 169
(k 6 24 0xab82d57315e2b4c28b9af2524a799a59c2b56347c6644b949306a89430794044752f049a3aa5889272272292a8a52574c30c523e334ae8c946c2d533)
(br 107
(k 4 8 0x4dd670693148e92f13246cb5)
(br 71
(k 6 22 0x391322bc2651f19a1fc5387112941cc328660c296334ab975122619464749784f96e19a5cc978b746c16a9491d2365cc8389123ebd88f99229445877)
(k 8 31 0x612724ecb587b4a44e4650c525c489572c607212e2baba1cc18aa58d2252a48992ea46c8e89ca5e14713e948b747cb511229c11f2aa15abb9312c69495d23a644c189923630a2649caea1069796a1644499e13730d6914a09f4e4cb14303492e5d44387f2ae52453c8094916b4a44e4532a25794323629c5748925e618328ad0e222c4b9432621dc47c8d9312ea14ca48830ee578890ce29c50ccb25e6788091f2ea13e948a70f626c3188b09e5b89485787257c978630ea2044887728e13c3d91b2662dca30971392d4a891b10221c538350ce2dcc527430c15a618d226498861a361ec12646c3e87b13926c9d907264a389d33c1266784c9864089b88fa365b8568b220e2c646cb710626e6194f1e40e49f8a72d21e434a6666829cc31424cc398a512628cc9))))))
(br 151
(k 7 21 0x16a13a578a19370a332456b322664185a8ca0a4896aeecc9761765782ed5152cc30b9a96d785a9331ec186bb96e12d2eccb13725ac985d92d29c0eea3ada26e3764495314e28c568992666982ec2668399e5557715e13aa18619960f2698b69921fc41c8914754c5396557430c5ad51296224649432a68085d880aaa2d53905c96a988eb)
(k 8 31 0x67a960792ce2963d8694a44c9750cf4c4b514a25251813d253144a5691015b43143149924430c5b5674e419e5a8d547410e28e66452c6530cc893115e083a96a3aea2863d96a5b4b92662e25389c8c59072864dd4b32c16a539d60c630d1f052ccb19e4e4a195323e4e82b1226483ac519472f24949b8531362e4508ad30222c4ba521d65a8af2d23249c943262474274c52664048f96e08e2dc4a47912e53c1c487266274988cb13f1375449c99120227494946112539762c628e40424457ace23cc31962dc53933048a9e5a4b09764eca99434b407a16a439931294e56723e2ecd3)))
(br 117
(k 5 20 0x6b16b5cc5788f494bb97129253caf95320e56d4b0d5186978952ce4e49d91f)
(br 105
(k 6 18 0x272438bb19629a3c830a67ab229c5d8690acaba3c96a2524e4ad15924456c9d13115e32c4b4a35d4535510b525a9285a8bb28633ca9a661968f8a69311466085855b276524584cca622ee27460856a62948aea4a28d2f)
(br 93
(k 7 21 0x4d93732e1462b82f89b1421ac5a4848c90b526c628e23046584391e47c3144d88e10e3047704e9721dc648c514229428c1c96a304c0aeacc84dca884e8ee30450c23936cc8462a614627a9e09789e1462b94f0dacc88518226cb98518ee298a389b224aa8a994b177274238971010cca5e849aa4e454c9b12d6044b5592fa1469b94f1492b28f9221aa1aa314159752e2525611731dc4789b09e0f26086b26632ca7)
(br 215
(k 6 21 0x14b2252912529c5a98626c9d8aca5a50c459310424988c54954b11649829d254bc52c9793a13a14d5ac30d4734e56cc594926253c83a9629253d5927622d1f01e84f30d5d12f25a518a1a724044bd33)
(k 8 25 0x54d1f25e6144b4ba8a528654c6a8b9564a49310448cb2a65dc989612b6524af8c50b513c97a9621496a4a1471ad552024cc2e25a8618b51e4428d513a27226d2f2aa67804f30d4b0451021fc5c8751e44a46318a50cc112922c9987312f33ca704a49b90730c478cb0730ee2146088931e4046295e57c9da9a182489430baa9aa984ba661864d93125e3549509484a4c30c351ca19530932e4b50af4cc4790121229445b3229c33cd519225e65aba0670628a88928ce6796a13ca788f8da1e43549d2bacc856495244a381944ea3e8386acaf4bc0ca4bcc517c1944e9126188f12d25e5649895b202a183293629c870534c14a49685a8a79374a4928c130c9d85749d4bc9889bab6276998b9112404a3)))))))))))),
(br 103
(br 105
(br 109
(k 7 16 0x6709ca6e5145c89b1371942e54d1454942e5470af0de284418671269495a21c5349b8872c22849c87d24a55c0ca549725b8ab84682286d2149488316a568948ad2dc458b112227c438ae2a216e66a1a26e0ae26c4990d6049088b2ca40c4954526a60c4a5730b917f54cbb9472ae8f85249b4bd07)
(br 154
(k 7 20 0xf6ba81cc791c69c9252aa0f64892d11b2a44b49c84a95224c619aa13e3186a8ce16a568b91392dc40cb295128a1d44187f145244398b52ea64c9ca5e15a27c5b9761422ec9c8548bb46c869030a92e51303b0e628ea49132aa4dcb090d2622a68f8b0a0621a2b8e33344ed21)
(k 8 34 0xcd12a604498991362e46184a9625f4aa8bb116a482a5552921576d4a69450aba8a838276b69452d59705528a2c45c949176c2855c97a6e50ca6aaa1432dc498e2ad8c28ea28641d5102769c4d894b1a12a5146f0979523188391638d211452624ec9688b16e264b08d524a594a891f266214b792f176c889082c49892a5793b10721c618bb1162144c9251aa4bd83015a9092a5a4b09553265155b2a24ec279252625cc318a125a47c9996534a4bc4296f19a22c5daea05d41c3345496e4eca6845a4a2344187d0b130c3345b90a2ec5c84a8a94bc152428b1284424d54340ee3789096e898494aa8bb1166454912aa3814eab8630ee47c8395a19a4c8255432c260ca3a72172979311c64346a91312f2ed030a3a8638c3b9930f644c578bb0e6424549712524dc9290d2924849f)))
(br 102
(k 8 30 0x9501d95e9b9b640c15e5b94358c12a9a8db1cc988a98670b74dd2109b4b42a66d9332aa30c90824d3710e20c4d49708a164618b19361263183194e15e58c951cc32890a6256826c24a5792f16a3995a4b4514b705d0e6a48a112a0935e4588670ba2dc2498d24a2a9310ad4e440c792a410604a548aa9390f22b4951cc4d5130a94c4269320a916a20c62897186398ad42426a31858463089524a91491dc56ca486e06e16ea995e12a485ad1351343c8a59532c28982a54951c51d330ad30d1b1762a63244c80f6448a62124cc8d96528a1c44c87724a26c9309b10c265132dc44c7505519231854a6206b1ed030452844184c90a097ac23b8a120e46c2c88915e50cc50b736c5d44c4750c2262428c511241cc095528a4a85398615e5d4605491474d4554988ea284b11450855548d93148425c58976868e3)
(br 87
(br 113
(k 1 0 0x0)
(br 109
(k 8 30 0x92892a6e4cc4483b15221c3b8f60e4b689106560c2e6584aa95a56c5325a2fecd8c09371515157701371ed3954c9095a5cc6c555056a4aa294969c0532b4b9a4a24d1f0c195a3386ba7626e0e62a63d89ca662663389507325c4695a2452f0c19532b4b9856a3e23e33aae0f628a99ac60652b40ad24c852e4468c9332424a48a12665c4588951221e54d08906f1162543a9090ae2d44d8a610c5094b10a25c1d9630ce5b8604588790769c891212272948b71c4868d884956323e544554b89352f6545331734e4a9336152968b28b155cc18998862e25cd091454845149121a6582ce998e62e49a95325a4ec98898a5e43503)
(br 144
(k 8 24 0x30a428c912a2b51b27613b50c50cb92dc46c2a61d95a9c84a8a94bc14e2d4628c925e1ec554a90ed370459532625b9794340f65f4b49512aa55d5b29a4bd670a1a764bc9c94b23614c9b99626e4f8979372363b83992d26eb1815350c65ab6569a72fa344989490ee43454d2f40c46d350a98a198f1529c90d3365dca894d56c978cb11b524a59a308620cb190315b5145553541c236a996914e27c419671964e454c9ca0e434aa89c94931252c65a6e2f29d864a5e9489484aa3641cc3)
(br 129
(k 7 17 0x17d4e42a69ca962ca9d839a5e25e6592d1610b525a399394d4296a492f644c189c8a29391e496951142344beaea2763244c856a6a2724997217216a2a46189141cb10b5172214be8ae16a9889a8de133262544a91352c4a697d1265d50d)
(k 8 30 0xa90ad172615392d20f2585512da1729285715155421ca8a5a244296a88c32c655c969692c28d83ca6206b08d98d52c5b8420dc299521d4988a118a2d4968b914b2c42144d1515e43b93b0bb4bcb285c94325a4bc5baaa122c8a920ee25424ca98c35244d44a8ca4cc969311532c4494428de3245b89a99615ca6a3e28a25e2a49289315a5d44894b4d4ad93321226a989394dc5f452c9325e14d290b50b10b6a0e5447325e1722a4ad0ad4b41accb2629a84a8de0de368979222924cca194b17556c97a3626a5149983b8de9b82e41391b0462d44383b086a982196222c46d9129620cb706f16e8481ed2f296174998732ce2cebe909186948a287311222c2a9332ea10c438910794e42e9926882ca3d97b18a55cad9252aa524585351094a4234cb0b72ec25c430975d45954310630c50c854bc4584c945254988b1092ace5d4a18855450d)))))
(br 90
(br 113
(k 1 0 0x0)
(br 109
(k 8 23 0xca2e40f6428870ea20ca68910872e44e4928a68ca0eca392629ab18a12b44a48b093153495570930ad194770f20ae1ccd109c86513b4a49a87f24c2292107b1292b48707312154c5315310c24d830850ad1ed030794dc0fe39ac612a1724f9060e65882f94210a2ba0e0a5a0e40c998b90764c43d8832de4843e93e12e568e20850a91cc458ad12e19c9f2ae212524911622484b4ab833a8a328a10ae10a9983ea0e1162985087612922d1f0651dcb7)
(br 154
(k 7 25 0x1131391611452541f51b21c5c93713e4985489c9269d82a249a269689c9622266892f0930a91aa5c4a4854a961c84f9722ec5b89909f1b452c8b0e213e264b10d11d422c58a3e5944a8bca6e314a11070632a4499130f619c568b70d116241d1b1322364a89ca920c20f24aa8a2ea9b8ee33251c6a93b2922e48fa620d54e41161e47359451ca28a74cc8f8952e252cb195510752498a061725e521)
(k 8 27 0xa48f647c97097354419250278a9153292484970d147c6908b2423b96e15222c3551f272494399492361dc2590e1aa48807350ca92520da55d1b29222d210f225a4394b172634b99252ce354b0926065584978951061d46a8ad2144842a29092651cc197525e1d458a0e0baa722ec2dc8daa61aa9b98925242415d4920e2a618c4a4830f22444908359c459a22e4499420ee4c835850c33926214a68b715341d213061e42b5292c618c928b1ae64cc9788390610a24d6128e354a709330c0aa56890a0e254b996110e1e45887125e3542866a93b0ce5244b4ad0c62ecd11075c44c93e2c241c0d26888512a41d470d12e4b789ca665c427245afa5944e54d1792b451d63175554286a3a5a27625a49a420f658d491634c503))))
(br 93
(br 106
(k 8 29 0x54427c44844c9f32c2988b0e220c9ba8e15c544631352728f8aa9614b412d27d4723e5c847cb10ee18c4d4d125c4b4c31031a4554968ea08910e46ca92721cc3887d10622c618ba2664b49b8710fa20c44c872ea53420c4ba722e4a28de25a949310d11512a41a248a7244c988b95f421c2c4979130d21c421a065d410e488b9344619312521d4ad0cb4240652a52d26267cc89752965149c88b2120e43a8710fa5b4ab8831392b48f96e22640ca594d0e24dc989292ea4244b89f24c27c8508d9572a4b38cb10a5349892f2ea25d0d)
(k 8 32 0x2154528412690832d2112d44c851610fa9a8649362ae4d49983128e47c989612ca2144851321256864a5e1263c8498772361f49998b2c20891951325e284b71794e41cc8714311f1cc898690ad5945089b1964cc9488a54890aea08d126244ba996424a68710f2aa89709310d11b4848523e5c85b9621721a846caa9521992a4b731a3244887f106234388851164a4ba94b16225c5510d1d44b43e9572922842dc848ea32c2c48b1452241e53519212e5c85691a2a644c5c8732aa23446cad1365483291306a1d497887244d1021a44c3b2dc24952234458b10b12442dd392ea2e44b89b0e21652624a50d2fa4244894b12f3243697527225c8515a928548449722c43888b0ae1e450a0613544c499032a64244dd211094344587912e30c4d87317221c9f))
(k 8 26 0x429262a229650c89ac23444a87712d226569aa2ce8383c92d0aa254a70d52649086f023135354459961454ec96939266849292361aa4ccb724a03d4d52f099a8a524b293126a254a889ab0644cb489890a4950d16709aa06a5865a7226aab9530d550c299132625248692525e18c9b9292362dd470b915124c2e4ad12e1544c49526e4a4928b736c4d8a292f2c65a43f8492624a45149790909a47c9d931135484948932266584d50341c196818d12920e6459212269c8a2a6e28a4d84a4db20e2b5250838f23446584d22626c929372644851b1212dcc9))))))
(br 113
(k 1 0 0x0)
(br 93
(br 97
(br 148
(k 7 23 0x2d60d72045ac8f2ca1b42a8b52b4578524319872f48995f2628d84989e27c59ca890926e92811290890a8a23642ad610292857d4d24a4998229216a9684f16246c214c115e5b8499aa4e4b08b5965212554408a2a4227cd11215f45244d8a71422bcc90c116216221d531022b459d1f1262142e6979252364e4a69312c26acc0a961ac8986056728c5ba8e182102508b988494644cbd15e3443686aa62212b28b112f4846044bd215250d)
(br 143
(k 5 14 0x5c8d513e3042729aa265149b86aa62424a4892a9615a59cd10d52dc344cd)
(br 168
(k 8 24 0x127284214898814946a8b918217298a1a4e444d2d25e2d4ab85c8a312f0534b49f0c64352112121a53827c8690a2844353509096e1145093527228c5c98a26a278b526c5884349a9125789a8d516a2c46509890a16c448b71ae5685149794b242a99a931e554938a282252532e5b5094344346f2d253c2252d12f0a66a49382998253c96a922d216aa4a6a4c4bd1490979aa84955192174b09572422b45b89795e286b287d0b94b48d8448c94d49886a89895e9c9a224214723c52458ac22b4214b92a628e898654bc122568c14e422644a9a0b92b5450ad1d61953518a11e6a85d5470974bc4997d12d63c53d3515a29c908c10754c4a6844a1a1aa9c8628b2ade434a292752449ca7abe1473043e89111a154a688518a2f44b93e18266c238d113e8986bd4f35ca314532503)
(k 8 26 0x212428a484f84f983284489130da2c446ccd049992ba8d50933045ca1a2925a5310a11469c8ad17315a1443e9431462dc8d9a20d14e4a296910230484b0214227259c9f4b427ca714955d47050c8d9971aa136608a99a224a5689f4245894f0d511e44a8e0a2a8e5a5531463c9351ae5c4989132f418323cb584d8538975849c8a496a244628bd1a25142e4688814b4509314bc24c5399a2c42d21b45a54f17a3c8d119a6049889a8298f229c68a722c227c539124b420443a925182e53116217aaa9132b44e4c951c6ba0610a57921))))
(br 91
(br 144
(br 154
(k 2 3 0x46cab953)
(br 148
(k 8 31 0x5cd4d0fa4b4549af2da22cbc96f11b2e6a98bcb8e54454da72d2a7853cb796b644bc97d2f6304c29692da29cc4ab61a73aea78a71466cc8311b52c3146b92d2d229d8f16f68c2d44f9a603288b16b4b51b3463454530a0e2699a92fa52ca48ccaf23326096d0ea5a57709b1ae28a2d55314e20d2f17307714cc99a32f657c4bca312630aa78d32a2515550a497a53cbd8af49c5cd391850c15550d05a88930a5546996d534a595f44c4bc4bd534dc29e15e6997b31e5a4b690d26e3284f90a44ccb)
(k 8 26 0xc50a19a35ad452ea2d6ab8cb16f5cc50d8f096aa68d96914555454d77093286a78a1ae228aaf847a96212a683189f5f454d1318f43435c54c9ca9e34c28654b1e5a4bc9892e228c53ca998f4dc5ad7d14f55c53577139292649132960ee0d355ca68a328632da31165eca4a4e18a49ca288157c554ba99730a27c6985e96a55c54d732961ae50c6883328c29cc94bd5b06b8d133220438aae3342d8ad17a4b4578cb2923041c8490b521446cba8d25341e56916b2929c8b793755450d0d0bd32531)))
(br 134
(br 151
(k 7 23 0x4a410a949821b466ad25c49a89a9134c4215490c13245345a55b46c5889484299a6294315328627caf1472c29984792926e534a19571a22c4d30c15d42f6b48972ea658429422c227c42a8a0c15349b92528a6bc10a53aa666432c4f1a222421c41893a86136998a69465e8549332bc54c6296f18d50d4913334d09)
(k 8 24 0x1134a4b08d12f261cad97329e2a4a894923650c9286a9624d44dccd17534cab843860893aae595690a8a265e99f3221515a498aea1d42a4abaf22a2628d10c1112668334932c4508ad99619aa489a898982534508c5324354c296f14e67c58925152948499432da4dc948a694f2f4a4a12a38b0933153424a193726a5c4a89495142a2a597b0a351ca79571474dc68d5b1250a39463b88f12eb98a893e1094dcc8aa6262304b10cd4d44c49a9252a45949bb2614f2f49b965196194a496d1276052912934d6b09b9135a4b78b12e246cab8cd24a584a4889a6a49c6985e94b24a9984d56918259531054a4a2f48d98f2d65341268998254c305910875244d4d32aea88a9a8a29a494aa94924e1ac2f4872c266469a1228a17a9993526e4c46889f0ea284588438c91a6285095d577))
(br 104
(k 8 31 0x28a1514bcb795f24e51d43524bc8c9252292d18b08f22b4388bda7224e4bdb312f64c11b5252f35a67c8fae62369984a4cc8d32d4bc88926632456b221512d4969372aa0eea38bd4244e45aaea0d315ea499a14725222ca1a924b484b0a29666c40a2616a09b4e4a48a8a6a8d9852aa5944bcb991e16a4085189b102524cd0b5424a28b5a3e2f5710b89130cb4cca39522ea4c4bd15155c51d8514747c569293540d54a4a889b4b49c91333e5bcc099130a5d425a9caca5e4848751435144a54b26a26a51484a92272648a106913644c4784dc39284589752d451c57937286ab82047729e99884913296524bd0508ad13e55ca39330c61c4588b50fa204d784b05e979a60974e44493528a424409570b151c25cad3344dca492947d53)
(br 102
(k 1 0 0x0)
(br 154
(k 7 33 0x2f4588a496a4e44e45ea262b42a2495791516045898f0b649c518871732f45792d14e11325ab08af17aaa96d0a3a5e22c57a625acab94f2862a2a48a8a720d52624948daa2a58a5a6e2a2a28979d6272c99522268f89c9792621845683c87115a5aaea02aaa2514a59390fe2264586310e1dc498a7146548a11361c4ba8893242d4c5)
(br 153
(k 1 1 0x12f)
(br 88
(k 3 4 0x931945a8d3)
(br 143
(k 5 15 0xa89452ee1dcb794f2e24b4ba856a125e4ab94954cbd)
(k 8 34 0x32a5e514870e23048d95724a4d88915e25e4b84d86314c3788f26253c21d5b04da9237654d5132e53cc2a8602141f21d532622bc478ee1494b484b260cb063224284518ee194a7a92052d2f18c9c92d0ca55ca294f5255b15e0d6112518d514c52451b2608c17aa98662a64795208754ca68cb2ae49c9c9312b62bcaf97b286d184e55322c08f4bcaa94921ca789b182284518a98ee22cd985d20c23c41822c3196d29e5cc871534dcad9432f4609312720942e9260294bc388931421946491b2f630a9b96d2f225ea3957155494c0897aa2424a194f1e411e5e9a62a24b4adaea15b25e2b42a99d093194509794a43a9a32aa354929571524dca5892a8e50c6497544c16a978524ada5e5e8931465149896129e22c585392ea44c9bae204bc96a2629c9b8a8ae250cb490929218cbd29e5849c86b54cb585e9a628c9f04d90e1e415e42a9653c4f84fa260f2508429465c4c5)))))))))
(br 151
(br 55
(br 181
(k 8 29 0x1370baacea889f24a5ec6a826d212d24e4b098a434524c1a8e34a554969312d24e4a89a932e2b43baca26e515290424bd28c4f99126e1343485194219d49d431555948d8439272f620d2d09732c259492ee26c579a20eb544bb96915e14e2b4a38a328a23c832924e5350c289b4a41452929492eb38ad11e67c3f80f0963ac0b83710e56c1d95f2f62bccb9351ae2b6abb2618a51cd29212e24c4a48cd2be28ac999701b6345253910d424ba91b31e56c578d72ae0ed730ada865dc8d88f047aa25dd2124e1464f8a4a52286869573264d4730a709b27cd30cb1462b424e12eb0aaa3ac8f149194554852da2aac29752e62a25846ed272e26a829d5559c292b09455942c29399f50c49c485553143046298d2425d50d1672bd03)
(br 49
(k 7 23 0x145584949370c143449cd327221a668155452a45147110d5d42b651a421826b840c9712211a518408c21cc63cd73141464f8910e62046b90a0bd152538ca14217a21a51a8e32ca88d34942664b8509061fd1b0a7102438ba9032b41121dcb08ad25a4e4a1b1e2c2a89aa26217a92858573554a293728648451d491213141e4711674e5350d5252424968890fe5ec3285d10e14256856a061c48d8cb10634cd1)
(br 193
(k 8 27 0xb084d49f1dc20c9aa4e23690821c6aac25dcb38c140c286939a22ee2144799626a68421c9391e568518ad03c27cbb8d111e10a9395b2ca2069685197a03c40c6890e0beb886988348429c938874d462c4f26e28e8984dd7b2b4330c910327c7f06a95a32c2993732614e3bb1e22640ca28cd182424948a3103484970328067583b8ad21a3143880198221c948199a20664f89490d2149b95b2bc226c78579214d4509b735c10349c9f1332bc9b94310e1465e8a390929c47815a40aaa49440c9f5444d4939a216540cb999726e5bca1a624e451ca883ba063443f8cd10655c5688744c7589a88f12e284d70a30af20c6991b26257c969392a25149b9134a46849a91b21a4dc81893ae6908361963542066a93e22668864a8613e5c865952152438245754345d49690a35c848a70cb206578dba360431dc2782f0fe29ca1897143104c114348417c5399334c4b)
(k 8 24 0x28d470a4a06938ad09626c398af26617b29c47a5235caf9510cc12cd309c93e5ed132361dc7586b90364c5cd4309f07959c5884f14e44c9719f2263143993724e36e3b8292584a2993316478962bcaf8c92de818519131a6948818a195e99810e2fa06324330a286aaa2818b926e62c8d96f3262a43992922655d6704390215a2184341b1dca71291330ee5494935c1cc515432ae4d45191b206908a384ba8635c899331922781dd291ae0cc578030a64dcaf9572a209e69864a262e6818a8a862129997acd869899ae6173286d98432264dcab899ace258a497a28c5ec479a2584484ad1131dd5b))))
(br 79
(br 100
(k 7 20 0x8240c40c17c689469384f09605c9986b0fe17a3989b1831463144289b2422062846b0e652477089b0628d371470dc304429030e659d530792bc2a251885242524579093621f40b93708f54c28cc1286b586145197a5248190e2124cca7)
(k 8 25 0x2e35503242292ad8b926e34459d290660d62988f0c51cc4dcd30988a30a750cbd97124a59d51051ad6a48949a24343154b3263325e4b79b35cc28c75ab6182998628e60968989991309121cd309b06644c3988724a242b3aa60c1484628b51422a44292508528c664d51093442e6818f2d09020f24dcad9752a23ac11ea4a86304258304bd25a6cc628272862e4408eb06623c688d510ea9832d6744c344259434cc59423c51943306848d51422d2658cc8c11aa2e465aea44d0d0c14c4182b48850854e4354a491339a5eca986529aa894516a08f30565151314ba8d79434b40cc5441521c0e460a622a25e817cc11960dc2788729c17a479368181042864789e1e4488720ec318b11961fc4084b226354298d134c5a4849292725454b51c2723c8a925a2aa44d511615242664b4b12d42c5650551a2508ba8d5494089495512924ccbd1511a214cbc86316232c999a61394b4c51332bc206a390d26d35))
(br 100
(k 5 13 0x578a32861042a8890af194c796702a8bd28ca48af2a6194a703540c628d1)
(k 8 25 0x4b4ab8ad2429a97311b2ca2f549054a124b4909510b926c388485832e61fca319a2b6568899252921a6b0a6a1464b9021521ae1944492515a23cd08b9204898479a63552904789b0e229cd71aa25c66847a4225828a40b32184b289b3524d426cd340c2a440cad1296142f4c287929c4d9731034e41dd610d54c411e54a1a02aa5886aca08f4350915346c50d4910d1c4226518ad29640c3190a0f24b4cd02d90326cd351c2f4af0bd24225c8d94716a4d4388af14717a5198a14718434877103584a29370ca20686850d51262424d517a1c42d4a293721a1c43a8651aa1345e97b6645ed2904f59c25251b1e17aa58136a996a1d4b3937066194949835945ecb398f08f09d5b0cd0b5584224d50e20cc25d5b25254c8108d18c28e9c9a131e56cb392126a52c5e869172204595292125682a45aa0644c3889b12c50cad90d2522c4c796728a5944b84b2bcd1))))
(br 79
(br 163
(br 81
(k 8 23 0x2ea06f2c535152324b28850c6534b385894d2861044688522661c2157532c6283b97a1024dd4916d0872443188d2662d43549497a44cd10cc9751924dc5ca6a9282247d172324a48c51a232c545454341549c92d152614b294524a59c244bd18a18aa48893044e4a19494241721aa3e88f0ae4986097a3444f10311e30a584449431024dc4b5351995444d53153c2da658c162c18c6654f2e6614ad9375dc40c4490e2d225a5493959c25a6a9a21a510e8194d30263c4095121a5e4649252863452710d2623143895b26e61460903192344bd02f99621a5ea520f2304eb07d25a4e50960c14f2f267c9c8c92625dd8340c5d53524a4dc4d56516252c49c2b99625ab38819d61124b4872122cea484884d34433)
(k 8 38 0x1551374d44592d25251422655498962122ba9291721d4458792a629c3e84d51323ca28b502da72a192d26e6a8c513532416a9c88a5342d22d4ad9aa4c4948c9312514bd089a6a4a45c9451133552513611e1526a92914c84847894a264e45d56121226cb28a8a4a322b58cb28a314c114313732c8489b252b38608d51351dc9b8b520423c548412aa314a89312ca2244b92525259c9b90a11330493933206284b484999624a2a26593331e50c9388b2ce4dca91723146485aca9169304d528a4250d044ccb4e45a96b28a424479a21b344cb291f0c91521a4c492728a4a4cb21212c4d5530cb4e423da71352e69988f8d630631832c9726e354758a724e60d6b1133454b05a450d5116a51407723cb12a25b53940c409313544596519226c8494b1a218c2c4d321c21a6092d16a214689090a634d49))
(k 8 28 0x29225265a4e47ca9abe494499770b09832a6af94f4d447d3115f292a68d31351e496853d5110a47c9688f8b92c4c489321223ea692508fa6a9c83bade2ce9489aa626a8262a69626085892e29c47d3712712915f2aa14c578d3162434cb88f12e3b8872de4dcbb92d206a797514d27252496ab62d4989354840a2a52bb91f54c3053714e32c5192752c40c28ccb1822be6a9310a31ac538974cc2d652cd38cb4948194f1a24c4cb92d26a4cc938544873549b8a3242a184c54d0cb2b652ca690d584b394310e4e451843a4a25d13))
(br 163
(br 75
(k 7 31 0x1621aa2246097a2d43485ea1217a428b914e28421d49136286304630c11c4112518853141464989b14e2c46099a21a30429af612644c5c8c122c424949570d203c138c10a61bc998a32264c4ad1530b950cb09493449c8204514b921c06e588a310200cb49a70961625c9830b15ac60d570fa1625a8438ae1bc24c4088b17c28c770d66a89a90d0f22c45d0d51c42f4850c6172628519821462b51311317a29a0621a6588f)
(br 49
(k 4 11 0x524569610ca1749c90318a334458d3)
(br 69
(k 2 2 0x40c87)
(br 63
(k 5 15 0x3b91326620cd38a331e59c3783b90d2622246486f1a6818cb08722659ca90b15248d8d1)
(br 37
(k 6 24 0x2f44d41dc498b90e28190d2c44d86928a42426c8698217aa485314212640ccd14e4788989b1a646c6f011cc10a655cb093923d4b1961b468967)
(br 43
(k 6 21 0x10ea99730260ec3b93531e524998d30d6182669030a61626883b8de32c1dc4e44991e2e4a498f2860cc2085315a2060cca19a24ccd994b0de5182c4c11464d4328ad122594658a10de21a66a2628640d67)
(k 8 28 0x6915228a4995b1a64798f04197ab38498de0a925a1d41884529a2f4d50899525d47917234ca28c510a324b3a062063881528989331e5ec872ce56c819272044a4848c91722a4c10b13441dccb05cc8725a4e48d93328644c1f9b30de138c387a2e4a280532ae9c9350e2534408f24b4658bd053d8321c6594d54421d3113544c44cc114e26c8f40ca5881ace4a4849462060b121c409132ea1042987126e5eca58519a259cd5236534928c119619849487182a4868881902668478589262c224c948b121261c8d9133665949994928c2c4c131e17ab38544d518a3245c94529a4cca48c11624c50310916238844ca328a52cb38cd18a2e4a18932142085304dcc110aa99332ce28c819361aa6885494232d0d)))))))
(k 8 31 0x43816d2aa5d48522d2110623c2ea9692526e304bd2665849c83885d2b4af0871042f5130bd2d423ca113602a95a26c9287916a5e8872fa3248689e0ad46c608c615a23c7f09095a21c648792ce22ca490d0c3a528d96126617a9290215a9a846c568610ca5e85d1a61fc9986311609c609521828189a85ea9a5249b93923e304929870c159c648c52663b8a889716a6a8089534bd152968b90c1524a590d08f4dc354a8a72484172a8a6a4cc699620b150c494a91024dc23d292924344344a4bd30622d4b1435b4434818ba14c50d130c9ab64a52112134c4e496aae1aa9a8484c1314999ae26e4349a8c526625ccd))))))
(br 98
(br 109
(br 94
(k 1 0 0x0)
(br 67
(k 6 16 0x204b51ae1a4839510b61463b88d0a324c8f89505a90a58ca88730b6224970791724b45b9421464944e5294244e491)
(br 102
(k 6 19 0x24a304ab8cb434999532121944d92d15727632c3042246721413d091372c49991f1374b4b71372d45248494204492e26cb7142408690a2ac2204508f2109194508c11461dc3fa7216a2c473)
(br 101
(k 5 22 0x5883a8b120644c572ae434308690b11fcb684f9221f44698230c428651022845b873)
(br 96
(k 8 23 0x1251371124a4b11221122065891f2c2146a48a78b24f85889f26c24294a5a292c682454951427c28c89234126a48d212640c3b8910ea1fc978791361f496b1209127c25c934241d44888d28a9c8850519030f225c572ae24441c932d4306a38348b51262791f2e61460689c8de13e418339361121c86111f1fc5552d0f21f4ab8852e424e10a8393e1dc469570975244896912a0bc3c88913640844d0d2520b43785b28a58c248419720d22986326617213ca30570c23b8a996a2ae58855c776641343494b24e19c3f85b0aa2d44290212e2148982989e28c5888927c2151f10d0b61064cc8390a2269c82d03947c55c7d254b7)
(k 7 23 0x13710920e3984a99909da4266449946584bd8a14a41dc9a89212928ca7a921621863a9ae12a3c84f8bda0e4844889525a4084b47f11625c5196131a6045089bae21143c8951375145157913728ab183588311628c4d86112a1e420499ada0eebc84528a0eecc939544515350611022c40e49f12928d2115309e8496e21a1465892d27281861885049c8393e5a8890c226c429461bcb9))))))
(br 107
(k 8 38 0xa993610d4eca310d29c349332262844c8b114b0999432bcabaa663cc996f0954e44d8991420aa5199b0ab87326e28d4b5dc52d9116244c14d831210a595e55c9b8d507e26c89899214c78070af064daa761394846a9832262c41d8735ec931211264e4c908b226378a584a89b3066245391b0e69097a16e1844e51b35a242cf8c90de49c998bd0e660c770518af2aa2f45087316a3ba5e11322c28c7717a60c4f10d19626c648b9116284538a316ab3841c2268698228c9325c324898a312a2c57d14b22628c5a93b14b1465bad627232c50844cc1214498971aa194398bd18c1365b8a117a4089093325a24c5ea6a12a4384a98621a2e441caf28a50c9386090d242524a292d1162e45b4af14e2f432a7610d24cc90c22049a8b50c11bd03)
(br 97
(k 8 31 0x12a4343c95f27652c979252ae10a20e0e2594af1aa4f84492e58c2bc7913755ca310746c13e908795ec1e41264a90aa984991f21c20e579421945446a89e12929228c4a48da425797a083aa246c9c95e1946a95309e5bc8f8c228e3182245e95e54c50863236968399321465889b0612e42724296e2042548f87915e05753c4e5070821265ca4227281937094a9e51d4910318c5452512146c41c818a3132178838830fe21c5887926e46c9488519424c819362722ca8185d10e5bc588792525c5612d41261465e9392bc2087925e10a3585d19230a3f8b7042a6e41ca293b11b50cab8911072d4a4a425bc8f84f0c626ca3a120ba206584a3093424a596725a1944089f136538255491074d45396123e194196a4a06484cd)
(k 7 26 0x8186a92a0b11469484b8af2662c4a18654348f8d527c12928c6a8390fa50c278652264f8b125a20c570b11741bc8b0b494510a86a8e21a5084344a89f4bca710d3341dc9790214727c21a53a063189b84f83b94e868652363544087f29e1ccbb8a124c52420c8d95e47c949092665b85785793e3544091b13b4b4254b72429a8bd))))
(br 143
(br 117
(k 5 16 0xb4a8e4c49b9452964e43b9732e2494ab8b519a21c32d3b)
(br 109
(br 67
(k 6 21 0xc31122149c96d04619c9b88f2dc5e8b91222b4498334c2a4a424a7892a724b49885b93912694839ace49c4b4495392621dc68a6e5786310610289883a061863449f)
(br 87
(k 7 23 0x29a5b82dc9da92544c31a640c9983aa7211e4985bb2e1a2988b9b0e16a27c9dafa59c112609722ce2a65ba5215313155c8185ca6a59c9d9262dc3b95a2064ec999390fe2b5270931672e49b87526a4c481aee0ce1dc5e8e615726e2d6cd89130c33977266658bb8c31a61d4588931732a2ab933296112c18a8ad62b69c9311532ce949270ab86f2665149a94d2aac18b72ee54c479294dd25)
(k 8 33 0x14f15341c6193e16c13e609624dc468a90ee284649571a62f44a4898610c152c4793310249c2543f9521272c47d09f1392c4309572123a823c54d291fc4098612734ca117a0fe5c9372dc152424a586125a4785c84f9521c49b8bd2ae608c916249816e3f86732e41c3896a59cc285aa4a2a42184d0c21ac3a8490e62342dca117223c9b8c917a22c8508393927d030548930ee5d4b496f16213c0ad8311e0b6839490f655cc110a194508514a92f4618732064d46491213e304911452a62246488d1421d4398a492224c8499a1865dc0485706098652c818a92b6a993519222c34c25283939153494939822728185c8b51d49893e272668910b593e588b72b426e59c3d94510249cab97114f24e4cca911641ca487f3043285497a30cbe873122334508b726a40ccb)))
(br 179
(k 6 23 0x21a525ac93853a921aa969371964cc54d1302d54510e264569752ae51cc326e3549992a28a9c8658fe18c3b83046587330c5a93e18525a61953344458514c32a6668c195316215e9b92517a2e46a88b4d4524a9)
(k 8 30 0x448a59472ae4b455d5113253c8399f1296446aaa6618a98a6b22325490c31fc14709e608baa0e324329730f621c3387326a5e8af29c63c8109caea5b84f9524cc09554c588a5a5216c3f986204b893315213e9cb061623184e5353344dd7b14922c3b86696f2a6186369711724a4a884faea15e3c827c5090730c318ad2f62f5090c31ec458319523545a9333443049c97144c14b30c608a58f23245ca725bc2d52711216a9a84c4c144c9992d0c12c45145699a5dc52553152818619251254d4689392760668b5254b78d12e24b460a065dc9d98f2f605b4e466a6a54c84aea26e8989a913212304d51724a4544819311162bcb48732de5242dd531a20e66185b9724a4b115305baa65a4568c120632c348af24a2e575226344839492f4d3))))
(br 148
(br 68
(br 117
(k 1 1 0xb7)
(br 104
(k 4 10 0x32caf06595eaa8c4986594968750da25ab08d5)
(br 106
(k 5 15 0x24c5e82f48993e18c3d8b916e618a725e16e379824b4508cb)
(br 96
(br 109
(k 8 22 0x6181143e8aa6595115b5241d56f09724c8496124aaa8409496345a49509528e54d811554ec1d4a48951026043092734a2b5650578460e4a799312a5a4b792720e4bc9d9211b424c1144a9966042796527625ea481ca0e5bc9286d5141895354520e0345343d08f1b4254931961f458841d81494bd06d0fa174a487b35e2dc4989297a17a54c20d7b35e8389d9722f6b2822ac2254a909b8970ea1a4318832265bca384796e41c6597a16e20c618c908a4d87f13e07f0ec7b13b2e425c4f81d88f12a32c908a6b0a4ecb595e2e4a396f20ec184b8fa0c620c6589f2a485)
(k 8 24 0x25413e428952762f52112130aa9830c9f14e47830d55204555b50a726c29d0d23658425e5f4a48c930c1284f08a4b435aca18625cb117230e1d44184f28c2c4518cb49412e8696e0b382ba6e4986f30c9685d19221a5b8771165788686d242204b59b523609425484aaa21a3e8228ea2aa9686349522cd70a987641cb787716f35c4595b2765f43389304992a1142789f1961e4978c928e5e85789f17228c4584a13e35e61953276624b78aa1865b83ca4aa28408538f64cc4994715e54c5c90d16e254a9))
(k 8 25 0x2a9ae1072b66052117a4b4329332f6594929372c2554cb0ad0ad10e57ca493331e2d69793b2f44583396e1743b84a99658432ca99332a430c5493e2844850d0851966484290921a9286584ba4a21c3b84312a53421ca9a8a2d2c28a11620e66496115335c242c198617a23c5b85129e142658952aa2e63999b424212a68a924cdb0b708d1266b8c91454948689f14e5c95e0a494f2bc8d90728e18c2792d14e68c4fa8a242658752c22845896524a0cb1265791b12e21c5c8d71624b44094759c15a2c44a8b736cc30af434a3)))))
(br 117
(k 5 13 0x30a9b98324e4c4a392f2364ecbd0bd2c461824d2114651c9d92f0fe2bc77)
(br 73
(br 109
(k 8 24 0x4e4a499229e4943a8950f22d4bd2bc35d8f13e16a52c4f9971ae61816a61a722c4d296f2d22845e8c924215e4b490946525370af08f3024b4b2a722844a8a32a44950927611ea38770b525c13e1bc23d4714c4844795a13eb38a3ae61622089285791e10cc99451722d49b09516a51c2a9451374942b4bd05695e3d9730bfaf64859709b95eb387f08208f1532bd370864d99315c23c770830722b4970ad0aa0ee26c952aa2e4b08928ea21a4b84a9525b4d730419451cad0c126e4f87b31e0aa23dbb0ad2bc4e4770c128c869210fe1bc1dc87326698608a8a9235c25c429021ec4ec21c50a8a5e8929921825485a8ca10a5c83f82da9247823c4da8e10ea49a61cc42434d475bc1829ca6e1622e45089f12e868a48b99a635c649832a25a45898f0851525e9814850708f0b117a1ae848ad12e2a414c850ea0ee47982284cb)
(br 134
(k 7 22 0xc932c9b8d310e5a4a69474241aa52c6493735c5e86ba9a524b38a713659452ca9a4a41ca389f14b26e5ecc096905320e5ecb38b151cb298d32c27c8530424aa988b13e21c4a8752f6214b494d2bc2548396715e25c0e4bd07f354398a89092142c842972284438b130c254b49512aa4ed21)
(k 8 27 0xcb2360f44595b31e2a4928a6abe5e84e54f2765fc838608cb30e4e43288f15e2de4dd070c11bd6b1671495ecb787322632ea5abe30e41d1b13b56c4ed8f0c62763b89d91627654a425dc6a82bd3b35c1495ac9c94509f2d52114f6448d83052120e5853b13b18657890aee5b8a28b92d22b44ec9c94932c4dd0729a5846a92518f46c4e46a92512a605ad181664459a30c086528a5245cad65943a84f29a6b4cf9611aa4948db0a0a90b54e43a89b14e90af6196398908736444e4c32de214d32661131621869b86a9ae1628397a2dc12a618ad20e554c08a79552e659c69a8a2a446cc0ab644c538b4a6e0ca6b97f2769085e8609aea585497313721c6998d226928278af10e24a5499258414f5e4c696e30cbd9a92264dc649691829caa614d1a65e816cbd20e18c3b9671164c45c98f312534519823245b96127232d47)))
(br 88
(k 8 31 0x1bd2125a22c658a924a15e5b8a313e14615e5e85798632cb489f12a674494a936c30c968cb5841526d93b20e27c92afa24230c8394f13620c538b511621c5bca1236196968a313e9c890a1a17aa38aa9722b416b1e4bd31e5f43b81e43b94b23cd28af14626c5a94d272584419b61d42548b0db15e3485193e17a8d8478690c22345e88314622c8d92d2721d4cb15530a5844592d0625244842bd6911a22c4b9512364c4b08ea24854ca489536c188a4ace27cbeaca16a1e46d05e86da92c09394940db5249b08327c4b8952dc6944a8792762bcc28a724e5544b83d24286817a929b627c1e93325a1b441952608362969510b096e28d392921d43e8bd2d45486d87b17a5245092a21c8d8c315a6881bcc135436c54c9f24e1655843a98129a1826da9223453841c6516a548aa92a1523056905792d36d390db16e3c8b28a9a4a868a489387915253c5e8b5554a88c2a762aa968c2a729085450d354d3)
(k 8 22 0xde8681950d34ca98838652e65148493325a26cb74bc35d4b12f1965e84cc458b717a6588314654c7b0838651aa9794b2ce27c5e8af21c4bcb28c92ce2f45089711a1045786486097a4a879146524a292d30c2f48396a084a661ec6a88b11a18c698b732c770c316e5693912d13b254a488d1452e41bcbd0698ca2e4478a315e5a85e8978d20925490216e524770d30a297a60a0e16ebe8578c33242b433a2b4a496e698c92962f44b87d063304468af07328c20e409866585248111a1649d8b592a22c439090c35f4c78b713e2d4518650ee20c1cca921521)))))
(br 88
(br 153
(k 8 29 0x10d0329525bc3e89b146284b70b71e44344d8ad2ce29c932760ca4f854d0d58c34c5792226a9685b96a0a92dc2a4a72a6284388b5262344449aa25c5e4434d32726b86a98209f2a4498d505496f2dc5389f1833549d98f1254e4d312e13e34cc116a21a6bb521963994d15321a9b82a57926e5e85e9535a40ee51c53996304688cd16a25c9893b2de54d0306996e5c815e668c11a635c255691520af1cccb0af194194b717a2c296a6e4bca8896972434db)
(br 168
(br 109
(k 6 17 0x4e4791a61354e4af1614b4a48a992213b4850d12d594584cb29a1124a85248f304524b09790aa2e469aaa27249c5ca4a2a6494609552c2548b5)
(k 8 29 0x11216a2366a5252ea1e4a689aaf25e88d8ee41c5692716e1264c857a7210e24246cc12a42dd610b70c327658cc124251cba8609221d50d08698612a5d4c140c2bc2a51b0c320e5a8e61030c623cc309b2f49c8771521525b94622c4f86092511e2bca78ad1124e42b8618ca46c40d2f16e24c40d2d0c111e12f23d0315a2d8585031cc524bd29a15e4352132c2f417a6b8ad1224d44f92f29e41d030c1434538b735421a40ccb1031e4b786d2a62b41a87513e3545a9a207540cb90184b71ae3044882bcb72a4498ba90e5351b17a22c819270d15bc30654a1a15a2a4a70752e44bc9d9272925f449cb925a5345a85ca1a908968a95542f42dd0d15a15a61a4a0c1143494ba94d434688ad27c4349c95320e5a44a8c114716a4bca90cb40c4bcbd15a2e4d534c224b190d23625ca18c796e5d42650310e112bc9392a6534224c11433545a89b15a2f4eb))
(k 8 27 0x26e1274d45e4d129a6698d0cd52415c36c8f4b41526993e22c4a830c548d116ab08cb40c344344d316a634a69751162551b0818f2244538b72966a82a89524a46c5a86db0259c36d5325a1c4698d502b9810f232c369632962a4929b64b46189914e255372ea6080c6898d13064bca695b24a41c9b94934c334c32ce16e6d86d8cd25c36c4995b0c325c3485b0ee32c308a923609e5189114e2546a89f23c2d48b0389b653416a2b8990de49465a6e29c8d9820c130c698a186092d32c4b89b20e5245393e36d034e456caa85f16a0bca69672a64dc4389719a30c2dca93ac13611e164c33041259d15227c438b7a4a34c6890326a1c4568d52f25d43c97a0f226ea488b13e04a91ebd89b8955244dd7d24a2d4db06da6e5484bd4934c2a53510308b36c5a92527263c60ac234a6aa621b625c9684996e5c81d4928770f21bc4399a161334db13e2dc5d51b116254758d51722a50d)))
(br 144
(k 1 0 0x0)
(br 104
(k 1 0 0x0)
(br 129
(k 8 31 0x868224b09861043192d2664c4c108f2b4a18770c9194a286097210e41861a7222c5485096a1824e4eb0eb2f4584869492ae58c4393b26a21a668b09422a434c650cd5145684296a25e5c843906272a18bd11652d0751c3d857826261a8e6094925a21c2a47592e23ca290726a2669c8479a650c9310d1021822aa2b8a951c25dc310d6b43058114b5ac3044117a22c186488c628e3ac9f09e1864349507b1cc30c5799a0c322496931272479961a623c7588729e224a88db0a725caf90756c0ad1122e4c328a292a88792721dc4589f0f65395b12e2846490716a2a4578eb2be36c7f1aa1aa5dcbc85ca720fc3184a8de28a36cc90af14e2b4bc945272a6829d512f4d38cb2862d4d7)
(br 83
(k 8 28 0x659632a64eca693126e59c08717223c2f95262c6a9452124cc618970ee979750f233454c5c96110e4e466ace3ac31e12a26d2f3021dc6188b1395d4525271811524f84ab2269827ccb3ac3ad6706191e4b44487733423cc94d5470a38449d62d53521250c8396131a22ca4a96083897aa652cba939262584c10ee244458b91922d466a8e34d6f0d32864dcb394b5c40d320e2244988b2fa2549da9258cc89832ea52cb3a8e3ad5b1352bc24c2d5350de4dcd70d30cb109324b38792ae1a62bc4a9532d655c771ae1844d952354508bd1122e461884a9215e34d5109795e489850a4a12838578cb25e594134134770a924a44ac21615a4aba621366983b8cb18666832ca3ac2ad8c48b915b24a448d319649c3baa2196c28619611922e4aba0e2124bc2a96b0ee634a8957524c10c119a32e3b8bd3ad0d)
(k 8 25 0x1e435c0a32dc31a966084f0be2a63f98f0de1dc4885b93e146c1854a8e869390a914f2dd350a359c0d31532f4b725a4ecb893535c4f8a327246cb38732bc2dcb501dc9896e8699a07f32c9b89b2ce51c6349f44c304cc8d526e2843c9792722d45c8af2122dca992e035cc12629b95a29e102b89461828493b31e54c4d87f142196548548e634c2f46096a28a09a4c4b0a6e0e64b8c08735c4af0429ae1d42787b1022f46983396a4e489947054a724f97216a1922f48525a4c4b48cb0af34c5849887f28e1dccd2e23282e5254d4584bc8304af0ca26d0912a51c5c937262284658cd434db))))))))))))⟩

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

theorem result : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1.H3 := by
  intro c p hlo hhi hc hr hb hs h3 h16
  have h1 : 111 ≤ p := hlo
  have h2 : p ≤ 111 := hhi
  have hp : p = 110 + 1 := by omega
  subst hp
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl | rfl | rfl
  · exact one_case (by decide) closedAll.1 (fact_or (fact_or (redAt hr) (redAt (p := 116) (hq (117, 0) (by decide)))) (redAt (p := 139) (hq (140, 0) (by decide)))) (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (blueAt hb) (blueAt (p := 118) (hq (119, 1) (by decide)))) (blueAt (p := 135) (hq (136, 1) (by decide)))) (blueAt (p := 103) (hq (104, 1) (by decide)))) (blueAt (p := 95) (hq (96, 1) (by decide)))) (blueAt (p := 91) (hq (92, 1) (by decide)))) (blueAt (p := 107) (hq (108, 1) (by decide)))) hs h3 h16
  · exact one_case (by decide) closedAll.2.1 (fact_or (redAt hr) (redAt (p := 116) (hq (117, 0) (by decide)))) (fact_or (fact_or (fact_or (fact_or (fact_or (blueAt hb) (blueAt (p := 118) (hq (119, 1) (by decide)))) (blueAt (p := 135) (hq (136, 1) (by decide)))) (blueAt (p := 103) (hq (104, 1) (by decide)))) (blueAt (p := 95) (hq (96, 1) (by decide)))) (blueAt (p := 139) (hq (140, 1) (by decide)))) hs h3 h16
  · exact one_case (by decide) closedAll.2.2.1 (fact_or (fact_or (fact_or (redAt hr) (redAt (p := 112) (hq (113, 0) (by decide)))) (redAt (p := 135) (hq (136, 0) (by decide)))) (redAt (p := 133) (hq (134, 0) (by decide)))) (fact_or (fact_or (blueAt hb) (blueAt (p := 118) (hq (119, 1) (by decide)))) (blueAt (p := 116) (hq (117, 1) (by decide)))) hs h3 h16
  · exact one_case (by decide) closedAll.2.2.2.1 (fact_or (fact_or (fact_or (redAt hr) (redAt (p := 112) (hq (113, 0) (by decide)))) (redAt (p := 135) (hq (136, 0) (by decide)))) (redAt (p := 139) (hq (140, 0) (by decide)))) (fact_or (fact_or (fact_or (blueAt hb) (blueAt (p := 118) (hq (119, 1) (by decide)))) (blueAt (p := 116) (hq (117, 1) (by decide)))) (blueAt (p := 133) (hq (134, 1) (by decide)))) hs h3 h16
  · exact one_case (by decide) closedAll.2.2.2.2.1 (fact_or (fact_or (fact_or (redAt hr) (redAt (p := 112) (hq (113, 0) (by decide)))) (redAt (p := 135) (hq (136, 0) (by decide)))) (redAt (p := 136) (hq (137, 0) (by decide)))) (fact_or (fact_or (fact_or (fact_or (blueAt hb) (blueAt (p := 118) (hq (119, 1) (by decide)))) (blueAt (p := 116) (hq (117, 1) (by decide)))) (blueAt (p := 133) (hq (134, 1) (by decide)))) (blueAt (p := 139) (hq (140, 1) (by decide)))) hs h3 h16
  · exact one_case (by decide) closedAll.2.2.2.2.2 (fact_or (fact_or (fact_or (redAt hr) (redAt (p := 112) (hq (113, 0) (by decide)))) (redAt (p := 135) (hq (136, 0) (by decide)))) (redAt (p := 142) (hq (143, 0) (by decide)))) (fact_or (fact_or (fact_or (fact_or (fact_or (blueAt hb) (blueAt (p := 118) (hq (119, 1) (by decide)))) (blueAt (p := 116) (hq (117, 1) (by decide)))) (blueAt (p := 133) (hq (134, 1) (by decide)))) (blueAt (p := 139) (hq (140, 1) (by decide)))) (blueAt (p := 136) (hq (137, 1) (by decide)))) hs h3 h16

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1_H3

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1.H3 :=
  OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1_H3.result
