import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Branching certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R2.H4.R1.H4.R1.H3.R1.H4.R1.H1.R1.H3.R1.H3`: the innermost unequal reflection pair
is p = 111, the pairs inside p are folded, and the colouring extends one of 2 listed group(s) of fixed cells.

The lane-parallel unit propagation checker on `Nat` bitmasks (`step`, `advance`, `splitLanes`,
`reject3`) and its soundness proof are adapted from the merged `Green14.W_3_15` certificates by
Michael Siebert, from 218 cells and 15 blue terms to 238 cells and 16 blue terms.
The reflection step (`foldM`) reverses every lane.
-/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1_H3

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
    ClosedState 111 238 ((Nat.lor (Nat.lor (Nat.shiftLeft 1 110) (Nat.shiftLeft 1 136)) (Nat.shiftLeft 1 117)), (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.shiftLeft 1 127) (Nat.shiftLeft 1 118)) (Nat.shiftLeft 1 116)) (Nat.shiftLeft 1 112)) (Nat.shiftLeft 1 130)) (Nat.shiftLeft 1 106)) (Nat.shiftLeft 1 109))) ∧
    ClosedState 111 238 ((Nat.lor (Nat.shiftLeft 1 110) (Nat.shiftLeft 1 136)), (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.shiftLeft 1 127) (Nat.shiftLeft 1 118)) (Nat.shiftLeft 1 116)) (Nat.shiftLeft 1 112)) (Nat.shiftLeft 1 130)) (Nat.shiftLeft 1 106)) (Nat.shiftLeft 1 117))) :=
⟨(br 97
(br 131
(br 134
(br 133
(k 8 30 0x27e5fc554df9653065dcb793509d59cbf13f5ac295330d9266594b5b1a14c6095b1352c4244a349ca78cd2e250cb195d1352eca094705f8b58bea385f8995542648c877116564a514728c5546f0d893e488b115523c27d5b12631c14a28c5c8bd1b24fac626a5d8225551822f46684c85faf24285f9552948c8529622aa9a8ac97617e5c8aa9b29f856555162364a88b92d64d5274b427e2246c8b113eaa92d13f16253cccab25dcb585296b2c65d4428632b650c58cbd2ee53d470a0a86c6862d4729a53da506928e9981a5591b2c2850850aaab8830a4e2ed2104f8bf4fcc59771674ec4fd6b31a56ca78a32a250c99971119334ae96328251cb5)
(br 108
(k 7 28 0x14f093a7260c969712d62255527610aa18aaa8e17aba8aa96e0bd614b909f204a884186713e24ca38bb2ea5a85d0a3172468958390ba1c4a892d10e4c84889396a6682e45aa56484ae92d4cc214ac95115e329170b54644cc2752d59416a21caaa4e29cad8a697253c4eccd22e2642fc632c62bc1dcd315b2dc5d8a30348cd2dd47494286b28b711a164458bd1764eca69212565549c89595549cb1)
(br 153
(k 8 26 0x11e1425b4b79511a653cc1ac62fc3b8c716e29c2fc46a8e214b88349394ac2944786316a4ac9c97117a4f8b48991a69284897611e49c45d630e209f18e5f41c94f58d1916a2325d83e8a728e9a8408690a2265710b14e424aa384916a4e42c97e27e9599a32e1652fcb10be1545a96b24a6044945a9bb06613a2084f2b659d7f30626a16ea39654fca788f2e258c5d9721222de9c94718234c958ab17631c3b89f10a2fc928ba1222c4a38589561744656325645cb88bb22423c9a85bade4985294d0aa2ac4e869a4a29a4e5270a49392945d8a22f521)
(k 8 28 0x4ac18760c408fa25c5588b19aa88911a62dcb10cd2ed350c19622e4a387111a1a45452b18e2dc4c89f14e52818cb12aaac84b5475d41069685297629d650b10b11a623c5c9634b458d3945c15b45cb3a6a4ac699270d42ec5509394f27e27c2a87119a5a55128e2743489917224c8b96a0ca9852ba5d4439592ca45d2d2eca19a931a5c4a99270c18b12ed3946426a65c632de594418bd13e25a2a8d3232244bf10a2a20d2264cd2ce34c93a4a17614d2ecb72da29a589751a649d21))))
(br 129
(br 80
(k 5 16 0xa69765545186313aa88af10e2245383352527a4844e887234274350972c45a885)
(br 140
(k 7 22 0x5fc5f85da5a62cc295d14e54454414d58c57a4a9e89297e56c9da7e17f4fc9d92d16a654ba9852e2b39590d921e528c197114e6753516b26ac789a9625dc24a5e4b3a7a564a49512b629cb8aa616a4fd2713d5945646ca2e17e60ca48ab15d334544568bcaba5949e8c68d65385591e0b2494d913f24c1a4408972ca1e4529761262ed350a556418e56ace33658a6627a16a294d905529cce92d1764d539)
(k 8 26 0x9985289585d8479569295532a9784e90e276a684c99a2fc539592ce1942e4849852da564b89952ea3046693b4f55118b2ce4282748d51c49499aca2c45a81762a82fc5523c518872a2176978a48d60aa9589593a0fa544b88c6ce8ceaca11e8787110f2561724e49594d2ecb99571254fc4985894e334bb95b2a61624ac6388f17e2742c49919a54c8b92f4cd8b05394a2d45eaaa24229e51a8e2929ea6a13e4acb888728e2445d8bd2720d48b8a713d484c48b12f6194ca965047b22528b08714bc234552aa2d4d90c2a4a204558bd2b22aa9084ea9229211cad15510ea88aaa1e5b49c97505313b55cb3829aaa6944386ca722ac878388ab24256a9a266266319620ad2952d09291e4689590f4d527)))
(br 99
(br 102
(k 6 24 0xa123442c8c91735e4b4c596d29242846a860ce3587b15a0f22a846a565388b12e11c1bc8f09120c9783c89091a2b4508a18472944fd0b0be0a753d350d608d2849f2ec16d67)
(br 144
(k 8 25 0x2344a45384bcbb1e42ed5d2722aab888f15614e2528593f29e5bcd08d252814269a5e5bc5d8592722bcb68b724c418390a52e42165292b0a527cb78591062ecca8caa665f48908908917627cb8a160e4578ba1534a45c852a7259c85a6a1722ad750a72169e8509551768a85089f0de204c499522a25c558af29e234249392865b49397526a0ce5387b07b2e4bd0911151155c4890e22043c97d30a4b4a68bd1152ac2f42ea7a2921a8450a729429cb90a52ec9c95a22a29ab893d17629525)
(k 8 23 0x133133294b8a9a2aa634bb232176b78a6b6a2aa85853a5a12727252aca2aa268858ca1021c885aea035a162864e52916a9f94f1252ec278968ba4d421492a661254fc6092907953c99a321765584fa2a22a23c5c8b510613e948ab1423825d9434ec544a18d326a958304931222b450ca715657a7a0b54ec11c2b48513b2d49a860c630ba4d4a542c3d82b41bcb729ec38b926a34d152724ac28442c9f2f42f43305092641869869a2a4d4a494f2568b82722453321614c932640a52849322a2d45b90b017926554529492562244c8bd24e4649f4a422427c699262d816a2f469a664549a90b24c5b94315a27829448919224af0a517a22a5c94311e42c9705a91508f245431265945448d13b42c3c92523212e5b935014ca125ca513e5d84b89f0532ec2ec832ad2f)))
(br 94
(br 133
(k 8 21 0x1e4338389763642ad3f0b22e625d7b0a10fa588458b11ac20c5d86212e10e4188e29c22a29c9485713d5c4970a3a5e2c4d918f14607725c5311a0fc9e8b10ba3644897b0e2304bb24e4fd4f06ca9e5c8908d90ae16c1e44285920c485730d925c4c84b92128c11cbb0912ac4d4a48a11325c86094e4f89392117224427d2f13259cae8a52b413e15d1f445881365150672d44184b96222a2d4992da13e25c5508709f3644c8e216a3289086b2145c8ab09f04d20ca514913e10a4595a29cbf)
(br 105
(k 7 20 0x2fca30be2ac22c4b962284568244d92522ac5188d1322b4af2ba25e1424b82b295a5e63ca30d60fa5f8850932e42e4310ee2ac21c4c8932bc2fda715a8a842a7e0991224e43c89302e97e2a962304558771464a535133252364650bc92e534aa9350e24a45086c9062b4a5)
(br 73
(k 5 17 0x10e9f82a95e07d4a50f0554544f8a4a5e28c0aa588ca29410e948e24f44c8b94d4bc8a1)
(br 147
(k 6 24 0x179047554b49672826cb0e1c4b685529a286538651552fe4ac9c8a72921b43590a2565a84f87a21c214264b51722b4508a514e9f89489faaa9685f9160b1454969562aa6085589f25eba81547d16259d35)
(k 8 35 0xd92444acbd9492a663c2f8b58469768789911615643d6f0bb132ad8a9a9e8a83c88325c1623643097321222cc3a2a2293f01b2e42bc6f0b915c1164c8612124e49f8af1465f82c4bf4cc1462bd15057a2ac39732724fc6b043c8315a5d94a29d4332a5d410617cb12664a44089707d29c5c819d2109c8fa20ca48b9097174b150c122a188d4f40ab1f4539625f85f88d22c0922a86311621c6b0a730429ccb0a1a2a4c8418bb10e0fa244bf1961dc358c111c21c0a94614e52a6a0a190f25d35182234518471351acac92f32a5d4bc88b1b23280ce25cb117e26a4c86b1962b45195d51cc69791354f42283594a26a9987759c172484a68570d622c4189110e2b4608ab50c978a525a5543e8bf21425e4246093d1564a49c84707a294338c656c3793f05e1ac5394226a36437877102264568a12ea4cc468a5252214711292124cc6c8991424544b96a11a2444c8a32b22fcb38d91424bc9f)))))
(br 79
(br 139
(k 7 20 0xa795b22a4a44bc16d9b1395cc4197509d29cbd8b5182264958c599a4544793b4d45ec4544ba421794858915b5b4485af05b0f4242cfb0e29ec593506ca42b38c115b0d6978ad8ad0ee1945a8c113a22c408bb12e6688f2dc21456d3515b4bcb38a12a65585d8ab2ce438978cd2f653cad9532ba4ec438c29b22b620c498bca5a9289daea25e5d8b515329e5245a88759c2ed3512f5941b2999654e44d4ae92522519)
(br 144
(k 8 24 0x5282923e8d9172a692b25e4540d48724e2adb31292dc45459102234234ad19a2162dca688d14a4a4668bb2561ac4994223c534a98a12ce524ba93d10e55427485a4e14aa38948696bc56c390874bc53c9989132a49c2e8d91462e456a2a216112554d79154d450ae2266a082a98d127216aa9391765582ec9ea6a3648aa4a14f4549a84eada3345c82794a534a096e11a9588e0d2274578259b25c4668930b22344792916e4284691524a33a9398b05911a316b48912729a84995a1b24f4bc97225a256a694a14a23c5c89ea4a1f4ce89315a455710bb284454a392f382674c597527e2e296852a9a28e9a92742c42c479251254f43e8a11251ac42d2759d99)
(br 80
(k 7 22 0x4589792621660843156264438af12e2144489114e3342522440f87d2b661c958334fc2e9731563344b8470c65d8558cd14e2644496529a5644396711642c4893d10a4684f49312259c668632aa5ec5aaa610a5949d8b510227e5652d2ce5d492a4e13b554a69292ea4f492897976216498cd5242ed15)
(br 149
(k 7 24 0x1c427a4e8c113224c2952f2b23352936613d4d4bb09d0d40a24e8b230ebf83e8bb23425e51c7d10a304568b96640de4694e25224c5d93f2c65ccbb8cd2b29981f4ba91ace828e5d88e66425a9a9991352944d53d1354941f533274428c629a5c45289959c28e928b694a214bb85925a4ecaa9b21332aa6c92d1125249a86c94931e644a897514656444967276ce8c110e4fd2705fa4e55515)
(br 138
(k 3 4 0xb88b593a51c2e4bb)
(br 87
(k 6 20 0x4188915613a9a8bb1162143c84290e2343b85d0d92644d4c108929425e5b8ab10e2aa9a85d16aa4842ab22b42d44bc9d14a3e8a3)
(br 154
(k 7 19 0x9dae20bb23cd994d18229c5d49d336ce88799a4f4a38244992524643b8ab1722663e8a39120fa4bca38330d65ccbb096a8e54c4b55715161c471294e4334a88bf13254d0f14d24c24a43d9915b4a44a5332ea2244a53d29e53b1609fae28594721e49c4e8d7aee5ac499535942aeb68a71224e4274b51760ee518c11264f55514908e5a49282c97249cbb9531334eca68aaa7a2aacd896ae24645349321e4e567)
(br 204
(k 8 27 0x8c86ca525a8d632e538bb0a74e429c6691906696e29c4bd191ac5585d05b8d66c853ad6232438bb17e9289286ca32174498c121449442485a5224a348cd2825644648715954421d751562442ac150ab26442c8c8ba16e504b38872a261c559731765ac87aca12642d4d12f21e3293923c51c4cd251712152d1792a651c6c8b0ab224c3643652913a978a6ace2eca504a4a696b334c495110e11e559750a89193357112627a4584e98253c56a4a11e4283592236427a42a1610aac84292529a4e56706b4241e4858bb2948d09284697658d6b14a624cb97b1262f654d292722a25f4ae9412924e4175954bc5a5470d95d4968fa2fe53527)
(br 71
(k 5 19 0x2ca2945a841a5e16e32837a4a61c5585511a2ec38885a4e4e48c98b16b43cb993b)
(k 8 25 0x15b0968d6154378ab29a29458d5534653cc58528fa25a8ca163029288caa24ec9c89791a0ca94854c302a98d6b291925a14e534858b929e32c6f05aaca29444aaa0ca99885ab617eb994127662cb704097e388359552161f52705da160f213a5f8cd10e1743b8174ab29a21c670cd10a1b4328d930a4c81b4511bc675731963e8ae96e106ac8465250a8aaa49422a5e216968274b54a42d4651591bc1956514e2ec0a72fc6719a0fc5694a0ca29c2fc792ca5d4388929b21dc2946c8c1132ac92f12f24aa095506f2244986d1760ccb70d9af6938aaae63582d44a4b7153464335710911744a547125544155551ac55a7a27a15a29c830de1b419d731562148d15b04390a858a72724ec20d631765cc2ae8c951216615330495195e4a8aa612524e66a522ce2345f89917232c7d06f15629cac88719a66c428ba97e42d8b1657f))))))))))
(br 139
(k 8 25 0x12e25e11e4b9670be12ca38592dcaa93f2e612e4885b8474e495812d2c4a792f58cb893913a24c5d91e418a69252ba334a7845a7e338284972aa4fcb99390963342c8da2ac2669c9152aa08f25cbb16751c224b72569a85685d96e2e25586307e1764ac4792e4684ad4d22a4b49293516e538498164972c43595e1194fc9691526a5b4c59252c259c3e88312e2441f95515e4e4959a612e5cc4796d1564544695515e4ac20c8a83f15e6993521c4a466cb70af252698909264cc1f5350b726a478908832562445a8478d66c84544ba6a4cd2f12f0972ec418d92728c821cab2e62645a84713525c5e5471222944fc6b1a624a568a12566685b857896a668c9352aa2ac6988759c77)
(br 144
(br 64
(k 8 23 0x5b83494209d2568a84549d5241f4bb2164f4871491632ce4b49e88aaa64396214223d590a310e2e84393524425c8d0b3a4aa6885ae21421a4958a7214274d90d916e42c588911766682dd1510a1dc5f88f2e22882c49724a2246c85d96e1dc36418d0b23c494a726a5284d44b57125c294a70a5316878538de26ad488790e21ecd83390f2fc49c5d91e0de2dc978b791e0a55250f10e29c2dcb68ee54c5353f27ab182851521466d9d0369a6234388cd14a5349f93d21e95a521121225f8a705f2ec479560559121751514a29ada92d0320a4228b38cd494ad)
(k 8 21 0x4682953328e216aa96224c0c621c50a9a55485842c8f294368d213a9297905f93a2c45788f0ba1ac42d492aa5e53d00f94a5d441825aaa674929b20a32745f8ad19a2bc510691428a88909d087aa6938af16b50c3592b11a26a4986588551c4ac9c86d14249d5b0e234c43cb715542c2c4cd4a408d364698b72949586b12b28c5f89a95e4942e49327a21c508ad12216e8a82f2aa93330a21ca795a3350b5c449c2154129e22a9e87712e2345782a9474fc245351154cc0aa4ea4a0aab89290bf20c28e58a72294ab))
(k 7 23 0x10a1620552c54d4d48a83e8a34a49d9090d922ab88aa97156cbf16f13518caf2fe0c65dd0f17758c4989993d21e5bc4c851a521332525faa2146379090da2844989a95e3885f93b49c2bc771151821a44d5290e24f41a5472e24383e8a117220c3387726621e4b91a09493a534a38aaab66948485cae221cbf09d25c4985f14a2843b9a60b151d3f))))))))
(br 134
(br 111
(k 5 19 0x1464d4b192729e54c3288514a9592121629e5f85f96613a9f83f90e48c65893)
(br 139
(k 8 26 0x13e2ce2ec274599474accd03f2b6c7850ac22242dc5d92327659c9cab22565545f0cd1742987b2362ce5883f90612b2c4af052cb751c2c57f2f658c8c8ac97620c5791b4fc2b693893a46504c196725a58cae89191a4642ed3927e52d4f1332ce0d64cc9393952c2e9552b22965991e24e4d45b8b321c27e63c2dd7f4cc4b89f90e31cac8bfa5620ca7ae625a13215b4fccd11953c95a6a5b4b08cf8cd4e44ad4d0478d62a8890cd2563285b88208cab6534b091b0f660c5d96f28e59c9588d1122f45ca6a2e8830b194e34c3195331a5fc5b93f28e2ec3f831a56574b112b2bc28e5389f27e2d4bf90e29e2fe4f98d0c613e1744687b2ce53c43a8e5c45d94d59416e5aab219a27252d3f14f23cb083390e14eac883214d9)
(br 87
(k 5 22 0x1b20cb28653d351fc2a88f232484608d310a1c4468a113a24cad8bb2462dd3f)
(br 75
(k 8 24 0x42c2342acb10852f45bccd0d34cc56d0b14f4842c425642d1b25a0d233a8e40c286df9530fc5e44b54726615440c532de0fe51d5117342c69aee1024388b2fc2c426469d4f1725243886f42c8d98f2b65fc3f88b2cc3646693b10e544468a132c14a4c82ccbf0eeaa91d0da2842b98f0de2ac8f09914e2c43688b146284890819b232c5191927c0ca2e44481c827d4718c990855243648711e256aa8a72fc468b10fe1ec378ab2743348598e9385392601a4650392243f8532fc1648f0bf32c2642c99a28c18c8749cb88932dc29cbb)
(br 147
(br 99
(k 5 12 0x1dc958d653c0a623ca7256669190a7256ac97308217443889)
(br 95
(br 108
(k 8 23 0x2161fc598b704c8c61324f8770c2244288411021645c8a8a32484390850f61fcbd03f93213adf94e09d147214275252e61c9562561ec4ca9a10213a5fcaa8992062d49f23234c3f84e96e16a59859a8613a5585a9622ce28627c349323184f83f83f0c64c8a72f48704397f4945554309147451cb126a2e4a7aca28c10a46c6997a264244cd24a1229695104393e2443292b0de544419350a24e84e9621325440153524a4ac81023187194958bd07340c2a87b2d42445a91206351c51d6b2a611ea793b28626aa68a6b624644d57d1474b44b5912da3229c8eb85117aaa832aca4841f12526a4849c92d0b093a4897d0bd34ca884890216a8c872d285b89d1461324884c9621022c9391393345c83396a0912048308f18c53)
(k 8 22 0xbf92b0a52047f0222f416a4e89926a294b11790f4264ab0a55cd472320bd2c4b90518ab51c890cb27c6945a85a8cd10aa389d859a8e1fcb492b09f2648c84c95609f6946327427c18d2b11e458959a61162d469a3a9982dcb514a28c4e8b309d27c559035542944e82049120629c698ab2c45314717328e5a9211471034ec3f8ab0851a752c9096f236c38bfb625ac51d4f1462b25ad675542925a8a4912ca8224b5614276aa95928e968bf84ea9a554a589face60cb9aca13253c358a709d5446683396e11e5885a97228c2aa9dace224a5027da536e6b4c29832ce13e558bd0b52657f4cc59cb591b14619c6254f37e9a84399115514ebc8ac8b10a62c85291207209a66ac20b12656d1468ea162a2116a38d319a28e428a30a52663f9550a622539))
(br 83
(br 144
(k 5 10 0x1422745352b0b953c214a306933451ca50d34cc588bd)
(k 8 27 0x12d08ca7e8e9392924cca38bf8a49652ce9f846d6721c27d6b1355449989fa721ec4fd4365c1fc364a39354fcb59591475843655b266b78ad9651bc5954f0cd08528e438bd0c12c45b81617a29ea58870842152b14f26a5188e83793f4d4288ab0a38d94fc9690a156304348891b22e44fd351463f8bd13426a4388529a0ca4f8ab2665f58114b0a310e27cbc96b29e428b12a22255504e84f8ca4c9391a6132608b9142204468438a209421d5929e0fe518ac9392ca4cca490a04f4d4b11836045e8654875545946f08523253c9594730654499935162a688a10e0cb21c9f0d92f4a19831350fc21c5e89e0d6ad86c9552f21455105e90a859330de53c334ab15407b3644ac659432ce5dcb48a12d60a2cb88d26427d3315b5e4534b9292a585bb3622451d4f1461bc698429562b6baa4a2c227ca7829aaa2ac1b48914623a4088ea32478429191121ec4ac992de53c09a3f99a2aca5))
(k 5 11 0x11e1ac23c22cb32c43f81fd7f274275190650d932c9f021c99172234d91dc2644fa9e13e448a3))))
(br 173
(k 1 0 0x0)
(br 91
(k 6 25 0x19104c8464995fc29949116554a19a714721c9097e23a59a1632cc19530c611959c6593330634d3b1994e4a797317648d3f)
(br 67
(k 7 30 0x5891926a50c2ea1608b2fc7f0aa2aa818d30e23044685f91e17e55893147274b18a105fcbf1068e93927c46cb30a190a9085e460a1623c6c91928658c9c8cb4b4b99251434ac08342d6716665ca194923a5cc6c96311a495654fc5d923)
(k 8 34 0x850f62aca72861bc3350b0a38d9062d67244214d916a28e4e83393e2361d99701193ed18998770fe59853116858b3ae6232958d32fc17e859592c65549c86f112a187118213a464cb0a502b88b19c9916a1bc4f8711820fc65853166358a104c85fa8e1aca494342cb191b0cd4749c8528894ac2fd550991941fcd9095aa29289299613219a859632723641f94d0d640d350ab14a334509252a24d4550bf34c6088d17a5384accd24d3f0a194e9183644e88b59cb99390a74ac4fcc713e5ec4696d1a61ec928714842369a8b3a16464698a52c415109d1622d4cb88b2862950b19cc38532fcb193916632c8d97324629c8f12126a12113b364c197e52c5a87111a5948c90326a4949692b12b4ccb19234fd4f05452b51c498ab2324d4b292311e42c5384799a5d8a3)))))))))
(br 140
(br 89
(br 111
(k 2 2 0x2e44ccb5)
(br 135
(br 149
(k 5 18 0x19a33a5225c364a70de2523f8a899649c2e9752ce26a5889490e2b25783397e2528d943)
(br 133
(k 7 20 0x59ca59a330e5dc4b8bf3165845b959286614a795d0458d207e1224c92e1ac3f87118223a304b70692e42746099a3260fd0303f5941acb50bf0b707e21cb119a2e4d909901b2dca501f96e1184394e17352c934d453c2dccd17e5b4a895915d27e528caaee6145a9a72f664c4b8872364ed29)
(br 108
(k 8 27 0x5283289d14e5882947f3342c49324e12633828ace21c3e85d0e227a29eb29272449d8b28a52144f49a97211e5a8a985baae65c2f9a72ce49cc993b0ba19c29d3d10e2d4578d624e59cbf0a510a4d45a99711ea182753532c2944092727222c3386253529a614b093f13514a9492723a5e4b104093a9e8274b72ae22d4305b99a288338d61f45949e8ba24a5f866ace1023884e8a52142c48708513a4b8c29351625c8b509face64c1f9a332e294238cb05152c19cb724d83)
(k 8 35 0x16e644c29a332a604b297b1265cca5b4e5dc4b95702454d14e5ec9d4d42e8319622ce2c487035e6688b2fa214b494d3a68ba9e564b693d0b1b5e6746a4b19c736e66c9eae69f8a7b0e296126c1aee2c6bd8ac96d29ea98589356e453c3884e88f09a93aa596d294578852f625d9730a94854c7f2ce5f834eb196e1ac2e8ad122564c398f12e6589f853a9e818bb866a5232cba8a69222fc4c997162564a7af20af30622c6593d17e94812960c10d4b2c22e45293a27c27a9e23c4d46113532cab8ad13206cb186b2dcc79772ce27a43b162a64d51b0ab93f54d1d1654e493821cb727a25c428e9aea2bcc68bf23a5e53b171296604658ad1162bc4b95724e21c5f91d14a59413a52962a88538488a711d2c47f27649cc78a994a264a4a8609d4a4b5))))
(k 8 35 0xcd29c4fc4fc4fd5b2ca25c939332761fc9c9b25242e83355d5651710e027e4e96d3766144c8712562d443ac64f8959b225c999ad3061fcac98d35e8ba5214ea889c85b94a5884a458a5624a2765a9b2594bf09124a2145295a2964e42044fd3310653c569432565294913f564364b51034944386c92d2864ecb69654a4a88aea36b88528b12662fc2c53b2e28e814e479630d91821c41dc8f12e06a2f8f20722e8478ae184418a599729a5249f8d621c2ce4b9622da23c7f1492ae53d3945ca9899a5664cb58cb28646c8ea6a25219a2dd4b162244d38ad24c1068b8528b52ce11c4b9af33e1bd2b13349c5698e2362c53d02744c8b12fcdb84889f6a4c3858b5e11e2c4ab2ee17ecd83f09eb3848a86266568b38ca46c5d4b70c7294ab8a742c364958ad1321742c64fc659432d64ed291173654b10e40caf)))
(br 99
(k 7 27 0x59c2940f2b386b1125392f17627d0b316266b98a19061dca993b0bb25e4ecbb9674ac2862949a9764cd4f17111c10e4293b15617442ca193b16e6692b0c22bc2ed2f1122645901652315142d3f31621c216a894923ca59a131a22429d3d26aab84cc5da86b283354f0a74ad2912b11e4990306692929d271be11e29d17)
(br 161
(k 2 2 0x49d3f)
(br 129
(k 8 34 0x53449c1f49f1271fc9c92b29e5d42e4d908e2662c848925674b28b51565f87b17f24eac833a962765184fcb29512fc8718524a9e849d2532c9a85392d09d24e42c438532462acb98cb2c69f91e24c2fc2c86f11e21c9a96214b13f4cca716214eb189ab3a5644393945c0912ae0ce4e8ad2724aca88891625f8cb4fc5189362c56cbb09da4e2ce9993d11e2c49703397e1f4dd87910e4f4c98b111e1ec51893996234499162722168e93313f36456c9f07753cb18911512669598f17631859d3d12653c4e9531b214d53d732924e4c58b110b22c2e69e93913e62c5a90e2640ceb390b18c53d1727616211e8586319a21c9ea6a0a713f494528a307e5744c98f59ca493527227c8b8631ac23c4c98b32c22d2708f2ec29d2b43c59c43d3d0ee45caf)
(br 101
(k 4 9 0x4f53543cc5923256594588b5)
(br 139
(k 8 33 0x3349f8b715e0fa4cc9a94d14b364112b393529c6f93e14ea7821ea5a9e2ec8f0670c5a96294bb2fe634568911b21345a9d330a704dd9ad25613eb384fa66ad8c5819d4b29a4ac9f2ceba8bf94f25223d8305aa9e59cba894a56ac85284fd331760baa7ead86694a5349f0a553ca75e41b23c90607d27c4198f14e5e4bf93f14b23c4490f17953c4ad750b72f223cd920423c2664081b2b38d6564dd9632ee376ab93e08f4d54f0ac8f29485395e37d4b16ab283348f2662e837d572fe48cb9975306564a99492ca4ec9c93f15a23c870494968b7272c59492ba6bcce89d53c2c6478c594f24e5e4969491f49fa5259c99a5e06c88116ea594a634558990ba21c5685d99a56415e37d2b27459d832f2594998c615b23c999590834a48b06f8b758c674a72f22f2b38488c6106ad8479764e45685388f4ccb1)
(k 8 32 0x4a425d0f09e86b15a5749692b0672953f14623c92859d0b4d49c897aae5dca981064d54f316478872f206310e9a8a5126634bc95124a4e414e4793d364c79771325244fd2f2a6b38b398b4ad0f0bf25e4b89f8c125e25cc597602da7eb383f14623c9a94f24a5349c9532ee55c9dab605293529e5dc9295b2769f8ce25caba6612b12b5456710e4a5270c5a9e4cc559295944d4668a734628ca99330be56c35811e22c6b13a2142c92f11215a699254fcbb9572a65f9272dc1b253a464f82ec9494d26a4ec5886306b1f4a797715a25c4195b14e9595e0539b228c9797516a25c47a4e14e216364948b511e24e529394fc3f91b2fcb285ba7a2b65789f92b4d45d8931dc2ecba95d0fe24c5895b17e4f4df)))))))
(br 149
(br 111
(k 7 24 0x5881144591728e28c5f96262443a6a5a49c858932194408ce8b127a948a10285872c4b799726655c4ec25d572c25cc4186b17e5989aa4e1668b85caaa172a48a3a7a13a4f84fa5e8a8409691324a4509a51226148508b13a2fc3f9231464bcb789728e25e4194a0a32749e86b09f1a45c9392d41f413ea5a2e4f4588a314a4842994f0be5d822a50a2e2e49993d10a1e45f8a324e25c5992114a59c458991dc11a1dcaa942294c7)
(br 147
(br 99
(k 4 9 0x7f4545647929e1c450d2117759c9f8cd)
(br 95
(k 8 25 0x2b4bd13a28c274990b3155115524a89592724387d13a286df8b514a58851cb31dc46c1fc5e8b150c4c93f14a408a492116613ab4b3a0b107c8e93509d1668a88a8f61626595314a9982c48b224484928a510e116aa8d20bd13259ab608113221c6689d1fca70cb14e69c358712722e40f4890d228c32d3327c0e229d5b55c60c5e93b18721d670cb2ae29c1c8bd33628cd38872aa4ed03051cbd0a397ad294d1a545587135005534908d20a359c5980fb3adf851cb32de59c28aae16f61c9097f2ae9d8a70b317a544ac9672a6744d889d03e2ee54d4d1bf1965fcc0a7610a9091527e18cceab628e454a896719a4943789d1fc5bc4d4aa86327eada0622a34aa692d0994944e93560c08a5980fa861e44d45922a2ae3e93f204d9)
(k 8 27 0x24a654ba93926a13e66859d3322a2ce6754b0a646c3da2e2b29d95311760c14e4e4a499ab782ccb38fe364534cb23655d8f11b2a61ecabaa20fa519210a31664385397f51c27c2de454c793e28ca72ce5444593b55451c8a9420aaade5396222a5bca3a866bc63cc199b0e1a8e3351726674c40c8bace50cd78a995114266c6698313228ca5b0ea7829c9a8b32868a967135364aa851a761623648311528659ca58a494e674818c1272ac827cd95345bd770b7a7652c588a732d0f1472962f441859b0650d3f05441644197551c3597a5bc9f89d0a21463b84e98221c40d9111210a4f8589665382c43c95b31a539512de2442987716a1ac4589f10e6444e853b062246c9332ae69d530c64ec6f)))
(br 135
(br 154
(k 7 19 0x1722ce5882fd570bf59cce92f36417eb3b1627a4385f8fa17a3164f9762a227ca78c1ade1ac4c903103364a709ea36598b3a2e0f253c608bb10228c668b115529c3f8bf11222c60c6088b0fedd8c588316645c538c127d290a73061ac5d8c113221c59a8610e2645c94f08a1b44489d07b22c4f8a311729c234b345412e0c6b388d3323053d0b228c5e8b39622aa4ed291550a61b47d13d50c25d150994bccb)
(k 8 23 0x518bd16622c2044f48522a55c614bd1164693b35e4bc14e568b514a304428cb1464f8508b327a21cc196f176388570b30fe4b8494b33161428aaf61463045693b1625645e92f14221c455871162345ab3a32e28ca598f0bd55ca4aaa12e30e3f9152fc2344b8c627a14d2b2c183fae22aa5e89293224a3289794a2ba1fcb15444945a88521d6702442c5512fc8714a25cb694d24a12e1fcd905189d59c5086b2425548aa7a12e1962943589d2463fb2e0fe46825cd91c42346d0972ec244a70928fe2944386c8d62c460d1527659835aaea184b8cb5dc53517))
(br 139
(k 8 22 0x19c67c10e19d4b07d334d30d95649f0a60cec791b0f60e2a784956708726a538852b24548d17f1a6bd8538aaab24b8538a7a6a5889a8bb4bc06094e2243893e1342991b0c2274439a62ec589420a58c155c5a9394d44d51514215a15aab9a65644e81fc7d2c44bd1b1b225e20d671165782849f1bf4bc3d8712661fca78bb1294d4c7092a5e3644e89f09984fa5256cb1a969a87703655727c498d3264458870fe5fc265151352ec27da70bb2b422a9789d1425647b19a2c4099a9a46afe55c8a85f25a14c928af26a284aa89a8f6538d608d52c565291354546c84299a46c52d97129624234b10af18cb3)
(br 99
(k 8 24 0x2b53d0668bb0ca91aa2246ca89e84190a699750bb55427cb51514ec29a2a25d92127ac588904895a294504a750c8a93b1320de1fc6082f0a62644b90e14e295290831212245394206b544aa8ee28628646ace0a191a539660fe1424693d14e334b38bd966484930bf8ce13d6944c92617429853a862869084290e10e8a9a6a3849892850a521e44f906264578c10ca21414a27ccea5221c8e94f1224f44b8a1182264890831fc5c8ad13d62c2e456a2a0d611c8d05905e11c6087f17262c438af22a264358ad1dcb3a5e12f1c452d292c64cc6694d12629c59897a9e11d35)
(br 182
(k 1 0 0x0)
(br 83
(k 4 6 0xaf0591a6408d3a0655c5549f)
(br 89
(k 5 13 0x28e1fc81859d772aa2bc4592931e1bd432b64ec8d887)
(br 80
(k 3 5 0x3182ec6986b5449f)
(k 8 26 0x162aa93509715516a1bc9f13a12e3985c90a1ec4ec6b3641a6438ad14a6944e90902f5dd9d069aaa59c890631624084e8438bd5445292962c1c58315710e818214bd13512e4c87115a3349285e8a7a2a1548495919aa889d14a316948fe06a164489150712f42f47f10a2e43e8ad14a3b84e82d4d91a64ec9486cb1632caa93e252438b14fc2ce5191b0fa908aa8a583397a0fa2c8388771292249e93b10e2d48a88a9323041dc60a6a4f85e8bb13a214589062065684e92e13e26a5e8ad13a4682349d2063045a8b132c4e425c2c5035445a88524a1468a8892fc2c48a8d9112274569a61b228d214bcaf05aa8e554658852ee45815e4384395525228c9a9620fa20c970e22345289d4bc63c8b0b165c17e5893559c4ec4391215527e5f9850814549a8a506e65cd92660a52f45714714c21c4b97615a25e0fe4d46fd152765bca68871165e97e15c998bb17c0b122c6c84ba2a5f9350ae4cccb0da55d43))))))))))
(br 158
(br 111
(k 4 8 0x17e48c9c95728e4bc5d8cb)
(br 135
(br 89
(br 133
(k 6 21 0x4fd4f2e61c44b95d2ae9488da7651cb385353530a90842aaa1261acb5165244a1859d352425c84ed4930e5e5150b28851625554f5648485a8bd2425542ce60d3f28655c2e93b17a2ce81973296428b126a4551d)
(k 8 23 0x1425386317a5956d13a4693b0e23645895516a07f454538429b223c5089d16a4ec4684e8e2a186593f09d14e45437a8655cbd8a992e27c4845ca8e5252512124abb84e9214a418c28e6c8611161fc7109d2bc4884f97a2ce498b10a792e4786588f23423c468bd21c1fc8da9225255cc11212e4196a495745451c6096328654ca74d429c53cb297314e32ec195128e2e2ba9552da2aea191b0b92525b5212744a53b053cb8949274a385caee9288730a5549c88a1494851523a0814a427492a4218c4393b2a210a8d84d30a17236894aba24a22915272474d91532525dcb09572c625c3495d11653ca491b182114a88b92765542e5212c43342ba4e8ca2926082508a46c3354301049d4a48d8cd286b689da2a102388928cd1824691d12114f454b94d4b7))
(br 129
(k 7 20 0x10b69c17106f42c5f90a2888597a53869cb996f1b24e43d94e4395319654432a4e95317e18c5da4a2d4bd9351792b24e45655155c9d85554f34e4749716710b214aa88715e284bd95716aa3815962d0b59cae95713e5bca993b1964d52f)
(br 164
(k 6 14 0x48c4a54f2a64ec8a8919352f459ca7a42216978c38bc97a29813ebcae618c9a88b0bd59c7f1572a62fc4d44f85ea16b38b3a4217e458b762c09d59c9f27e4848305c49493e5b91517a5449d8a132c4557f)
(br 54
(k 7 22 0x4785b8a32422b54f0a62c4a38972a610e2f421c8aada65459d5109f23c5088aa1613e50d5505a29eb2823cd94d427c479551429494e17914290a7611e284630a18874848586326a4bc948d626a20c71059d2123c5e8b722a2c48b043846b524d4a70ce25c50c858a12f6a383d1164bc23d3b0971c4318be2a64fd7f19522a2e26c93b2ca2d42c53513925c18c692b2424cb)
(k 8 23 0x5e4b72ce14e4291514623c214a105fa6a588ad1572c65dc5952f2721969a94f22a1965c52313554c2e2bc8691224e4668b94844853b1420a210a9085fa4a5b49a8871964ecab85ba2a14e8e92f12310ec591e4f8c394f22a0b92c43c8890515c42e88d2161620ad2dd151429d89706593a2fc4885d11a3493948425c5f9350632c4a888d0d6418c187b12224c4f8af1464e48e85d15a594929232a62428a8651fc2725890e13a609162ee58c9d92328e1622ee29cb69834d44b99613e418b509f0b524a1fc8d9812da5353525e2c4bf029c9d1824fa1610b0fe55c9788927c928c12da55458af229e10a9094227e4d5532fe9484b87117100b248a862a89f554948b52165f8c114624c65815a3c9391549492329c16442d431b242850c9a94e32c8d03fa860631fcbf21620c25d7b0ad22c4d571051a869789a99627d150a7284bd)))))
(br 141
(k 6 23 0x17a2c41fcb34fc949851494d45b8450b923cb287705e8cd4fc4e8b72ca4e44fc85364518a711209d2142dca725e23c458b1146224810389665a8274b3194bf22a2842c497)
(k 8 34 0x1b22062b2085564a8a5eb384296617abb95d1715245c5211672e49489095517a53827cad34e21cb59852ea2f444a3a2c4224a488b29650c598b92522c4b508b16a0ad252b890a194bfa9e05fd2927ccd95525a474c1a7e5ba164e4bf13f05397e818b72769a814e5faa29284cd0323a5dc9c92e05389109f274459091625245c86696a5f8531829f9352da5cca794311a2dcb79632422849c92924a32c9da8e0349660b350c8190a27c2ac69a66524214bd2e68593516a4e45d92927612e978af24a5bc4194f31c51c9aa2a0852da54421429d430ba2dca487728e8593b10e27e948bb0d309f976a1a4a0ba8a89f96a11e9789331c50d7f0d616e65a4617e42c598bb2da50c9c84bcbf23a50c712b62dc8a92927652c699471062bd57))))
(br 139
(k 8 29 0x2256329a4842ac418af12e31626a5d8e26bcbf845a1e6c83c93a18c4845d8fe0ee2248d15a2968a8654792844d55510f49c5bd671671820ee668bb2423643347b0cd07f2fe54c5095703c949172334bc84e9556254b2429f94f11ead8a58bb25254ca698d2ae6bcc794f2fe51cd90cd2b4238364a0a96b386ca5a29691894a1e242d296e2fe2962fe6bcc796f5cc3d95721ea3a4e16e24ea5a2a17f23c3d9671768189398e5389390e0a6a7e55d732c211c9085b8a5b12334ab8851062442dc7136451da505cca716a69cab8c712e2e64fa8e9389a8c48eeb38a595e14b4d48f04f94749d7f04d4b2a7e54cbb9932ae694bfae69489a87724e24e26aa398918258c55d2914266851ccd1744a5712aa1b21dd210911293342e92124e51c9d848ab614eaa8a63063182dca993b2c2555476944a48d53c49cbf87729e8a8ad2cc5fc48451cb727cd3)
(br 148
(k 7 25 0x328b989a8cd53c38a96614674bf2e2142ae8a7aa60b72ae19460a6a2925397114736e0fea79574fc4b85f866a9e29e2999354c2dc53c7932cc29660cb51c5a8a114a1c4469a72ae54c55ca98c12ca2bc239a730a598d629617e5b88d14e438479462a2182c1afe16e45a1e19aa193b2664bcad8d3)
(br 135
(k 8 26 0x292438a584c93e65c178264a732c5689f8a614e93866a8653c59cbf13f22451817e5396721d2151c13a598c60b71663f91626a498b5b3a40c2c2392a692331a54c2dd6f22a69c690b70b34d59d08761421c5906910e2e4668da24e4084d4691541a42dcb318c0d2a3a8610e17e21c50c9a99a5d48a9663f850cbf12e24cb78a517220c478cb246224a791610204f51d4d11690859c5fca997e59843ac61663196b08b10e2fc9aa8610e448598dac185385aa6a32c66927049aee5992108e18c5ca066c8358af14a2e4a19633526545b94930a2b44198b2fe24d2f0a717e54cbd8a312150c918cd0c622c8192f5c453cbb)
(br 87
(k 1 1 0x12f)
(br 93
(k 4 12 0x14325e5d43b8632762dcbf86b2424d4c7)
(br 73
(k 2 2 0x51cc7)
(br 145
(k 4 13 0x669430e25ec6987751c6c91527621c5188b)
(k 8 34 0x99554a697e5c44bc8e8a7316284aaaa2624365672c613a5686327656cbd88d0b7059890a6621c3e899274c785faa617e9a8a151c4787713b40c2655527e4742644789f0810b305aa6a3897f09f334428a309f2dc6987f2641f54315617951c9d1725f84c89a99a488a3a9e11d2fccb09da7e5445b8d30ee4bd5509d16425e4f8cd3062d46d09d88717ea38d3484d904e84e9032425f91d1829993f2b419a2d68186b28e2249f14b2cc51c9a9552fc09917352c29af26bc3495532265c9a98915621d3f03f9665349a9b24cc5450311219aa78a393509d554bf6542fc9a9975d4a185553f1021b28e89a8ee6345686551d40d6713f0872cd4908eae651ca194f0b729a1eca19492fc2a28ea662b55302651d10e1b50328ec18a30ab29e1022ccbc88d14a2b450c89172a387b2069082acbf454a702fd211425fc3c8691128a90327e4d48e9161432661a6909031821ac9f94e4bc4393b31d27)))))))))))))
(br 91
(br 134
(br 133
(br 111
(k 5 13 0x2665543989f126284ad8b92462ec9087713f2aa2e513)
(br 131
(k 7 21 0x4fd4714623c5f8238bf12d52c22c932b64ecaa8c59464f8a39772aa5bcbd95b1bc27d4f34660c2829faa62e224ca0a6a0751262144aae22945198d29a8c8276668bd18223c5889f4cc6c9592aa5d8aa83a8b9296664c3a5a4649fa862e24d4b515134c2da2f45388b16a4f88f27e0cc54c530ab34d27)
(br 184
(k 3 7 0x2ca9992325a4d45a889)
(br 93
(k 3 3 0x6f0b51794cd13)
(br 159
(k 8 27 0x9f0394cca69210ea242a79492ce0a52fc2cd4f49c1d49b055a265a84f94e24e1985f87517929e5349094b14a5044e86d2ba2d4ad8b3554668a62aa39854ca699b2663a86147549cd305a9672fc2fd214ec296aa8c119a364cb98329e4cd3507546c68d1912629e44c208890a62ac4da460458b313e17d470d630a3a85aaaa0ea9685ab2e8989b292464c712150c2cc5383326659c1514cc5997e2189b0e624c9182a24495559c509532ae5a4b28c119a14c378b11b28985f96550c615270aa97e698c395356d1d)
(br 160
(k 2 3 0x2ac5c875)
(br 174
(k 2 2 0x4f875)
(br 161
(k 1 0 0x0)
(br 51
(k 7 23 0x3496653cd196714660c438751a624c1595e43d8d334656c439835451314748c8d9190a748429d1d09b17e60c8c95922648cb509391329ea394b24248c8e919136a68a38a75240b349c51893292224ad9675e45aa7611d2fe938604bf5949085e92a2d42a99705993a22c698bd2942fc6f14f63c3a85f8b32ce22c5a9970d65cc9f05349923a63cb38891564846ca8e8989b4cc29a51c9d9231564657f14f5542cd1d13661d57)
(k 8 31 0xa7a2665444d5918e1730d2294bf27c54cb511353463c6b173524264b315516663d1d09f56d470b559d270bf26c5cc8f05323a1cc6996711e5383789f01324fa8e1d4bf2f656cab9af11e29acd8b0b2223abe98308eaa227cca95b5cc2e6a78b556453c53cb55542d499a9613ea488e8e617e69a4e14d13e2cd33306554a72a6bf9192361675fc449192da584a4829d7f23a4f96f13691828cbf1362cc8988f4b40b32665f8b514617f554b09162252732e17eb384c8b255cada7605549f23a52c0f93b3065cc2acb994f4cc4397e1954749b14f1ccad8a791e14d53c8e96614e69a4e16a8d853a5a46535))))))))))
(br 108
(br 131
(k 7 21 0x2da4cc6684e5530cb24c5189d87b22c4b490a863064089c92519453cbd16524a998aa9a611e8b8ea13a2725185c936264409650668ea368b10f42e42e4930229264e8b113253c5a89d8e60e69385a8a395b27692839a4e23cb89192da4e5330bf1714eca327c2c44649296a234bb13b0ca2eecc95b0f619a26d8332a5ccb684f8aa2345c89315e24e518a8a8e56427ebaa420ea56d2d13334cd7)
(br 107
(br 90
(k 7 22 0x2662aa9c85126a624bb8898d24944791929e2a628d270a311e5587b0772bc4cca711b1464ccac95f26c10e264ac9134fc9d8af48c2049f0668ee5c49d91910e5849a95929a29d1711315e48c4583197e26c46c9391328c4e5170da4484c89f11e1ecb1)
(br 42
(k 4 11 0xf229c22cab2262bc9a88d10e26c40917)
(k 8 28 0x14610a458908da2644d88713b132d48479621751d41905d41d5e4389171722145d53b14eac848c9f12632c3b8b315626c4388217244d390a31324084b5132420cc3d99510227c3c89b14e28c439125b40bf0bf6ac990454ec3793904294d2724ca6613e0889f936bc83a8e216239889b221042c9191512240a89286a2da4585194e8e80ee26c12c790fe22d1d29e0b49922e0cc2084c9251a446c870aa9320d48f08508a4481d4992364e4a79460ea3d84c96229c4d04ca7e22c44c518872149d93316246845c8d9622fc929334d429c4f88d26a28c5884a27e1662643aa5a4649983aa3a4ec9c858a6a0d2564bf1122661d48b1392141e45fa4a4842660f234959246144990e6224b69270fe23a428a311d2349ca261046503793621c5389308b0bf146358ab1261cc494cb13317c4381b53546c918a7136644478a88ea24a1b49c9170d21147126411e3c891939214b90b909429c24d17194cd)))
(br 93
(k 2 2 0x53c234a7)
(br 184
(k 5 22 0xa7049a6a4e8550f62244788111a614699232726b4a99130cd214ac896aea21c4c8b5)
(br 139
(k 6 21 0x4fca787109e104b993904949d11e4e44299a564b30d64f8b12c221c2c5190a619416653ccd2b24e4334710851543589a9021946988d1322f4438ce19a4e5130a72d423453c8f1d44e489)
(br 69
(k 4 12 0x12124a474559331362c51327627cb78a7)
(br 147
(k 8 25 0x5c8438ee4e82fc9d12e4282991e2344d85194e0ea5e83aa6603a97242a720ea34c8903b97e32c438971363183a9393342145e88f0691b44496a14e0f25f902272172a388f2c42aa6588524a584a796528e194448204752fc5888d14e5b45e93210a2643987f14e28c4d8870ca2f421cb12cc10aaf8cd1321ac658b28865649694b2764d410d471365549f829d551964e49f89b54c1a43348517a2a69a9661814ccb507b266318ad94728c13a5392534c232538cb48c9f0bf0a31dc4789b0da17e1d4af99524623c9999a1548d83293f0a36bc4d89f2ae5a82154d125544ac95526a1647907910a598494bf27e54c919551bc0ce4c85f93e53859cbf0f64e42ad330aa28ccc91b19927e23c5999a10a564aaa8619691b0a07f59c554538b52fcac9212f416a998a7146334c287910a8c85391a0ce4fca5879286484b99122be23c5f88534d1d)
(k 6 18 0x1d51351c1d44948519a0ea4e95d2b24b4990a38ee50c58896164a78a7a722e446cb511b1365e82c94e1669d89f))))))))
(br 153
(br 111
(k 1 1 0xbb)
(br 93
(k 7 22 0xfe15b5241c51929a2969d88902d9626b9611492f5170a75dca18cb19f53c29266a4a1ae29d530b9aee5a52105289535c90a461250a6464c196f27e45d0728663852a7225a2c21564fc892e653c4e94a23c29eb6aca1569283d96a50d1314311355d1d)
(br 88
(k 8 26 0xbf2725b4528a899a22434a6543193b2a24f9230bf2a618c4489314259c5991724248c1d4cd2baa3a9222e4b451cbf13622416939182bc857cca92d18216d7f053afe274b0a2e46c91a3211e13ab68b2083ada44cb089b1121d433a2e0ca2948b9810da335272a226441d191494d56504d4bf51c46d3914a234b90751274d42d53924646c8986705a604cb13913a1274d54722e2d4c092a16a5344ecbf2a246caf93510732ca19192469f85cd172ca0be4489397e2e4a18cb0961649a90734c4ec9c89ca6a334a58b2a322249089cb0a654919410b55345e5134740ea1946685b5949c93b01662e4838891e49f1fca51132345e4a485299a2f23a88d226408349a52645754d09f0ea1cc448990ce1b4b5066a6a4981d47f4845948e9a5254d7)
(br 83
(k 8 25 0x6995b0de23c5985342fc4a88b27cc10ea29460cd31661162585c83917a90851cbf27413e4e8a132d27096a2e65ca09492725fc4e48b92125a495b518551c2943aa9e2cc1e44e99650c3063c9392425f88ba4611751cb894f72ccd17f57432c22c2fc9d282bf88ca3a5c49c94f17a11d49c8c8b32864e4c294f32e608ce4fc2964f92d03349f1ac2987314a4c82d32a1ec908458cd1d4c38a395613aa6866c9f45c4989c84ea966583ab062425e8d341c50c9ca3613630a5949691724a4d4b485909921427d232821a4a4939092982598ab05990a5c99a534408668d3484468459126b85284d24623cb88ab20e45c6688c9822f49c85f91235cb5)
(k 8 30 0x15619a4a8b30ca5844791924619a2e44593e182a592512e2845a4b50cd26c26cbd1a61326581721a451c751125a57f44c9188f31c57c5b5134e41368b93912a31c92ade172604349391a635c52d6d41c20e92a4246c276ab83041e4bf49444cb951c5847b2824b41d5070cb48403489927d952d2928850ce104650690bf2e5810855b42ca9392a28e41c93893a4a524cd09f2da3160f2b98cd49d3504fa2641ca18a113623c1a4cb2d48c89094748c8d8448b30c12548c96111a26ca693545c1a49291927e6993a06b28224a4f95320e1d4bf0f634c4784b06693e8b92313652824a275131475349325a2945a93528652cc193b2a65249c9190bc8b92325249f09db3e4e8d713653407727c9d32a6144d96944c57c8f2728b89c95f5bc41d21089a2e41c9c8d714a4481dca59264d48c89b11234cb794311357c9c8ea2263785c91711252c908c72de9191b31e2fca7ae216d44c9f8898c135d1d)))))
(br 93
(k 8 29 0x112a896113e5b4bf92519a22e96a4614c498bd07732c5194b0a3a4a8389198e2a2b78a79072e657416283b2e5e4c49510922d4abab650c4b428e9195b504224a08cd25a928ac92a07949452d2d2a2535650a52d456d4f15950d130895a429c83a7209ca7e1e4b695915e48cad98f2a689965296584659432765bc53a3a2b6494378a729250ca991d4d4474ae98531e2344f8952724b45394b28656c639652a68c829c928409aea386d13a3345889517554c9da4224645cdf)
(br 88
(br 163
(k 8 24 0x16429ead94b0b35e44393b2a626a9ca4e4fc255210aa9163a9412ba32a2a64e4cd142224aa8b90ea8b8669262420a693996121254659412ba8982cccd0a99668b94a0cb4e419d432824ecca8a31263348396a19628644cbf1668e817ebc94f166102668c149c4989722e8d829e6694e2242d4cb48c3341e4918a30a31d4a6832932b293508946c209070b68cd194c12260eaaa8a786a23a4a80b65987b0ea6688129428c3047f14c32c3d90714a2248989f2d411244d171325343a84b26a1e45187b24216c5c94f0c6234658b50a641caf0b52fcd7)
(k 7 19 0xb54e4bf8a7a5a19cab91d2360434e42d459ca71362ccad961474a198525a5949a8518d32ceaa84e4cd53d2715523a24ea7a2620ea084a8578cd2643794914a12a9c907226087474668a523216ca496a27229d4d16529e59852a5a09954c9c97723a4ec8da6a16a47446a820672d4398792764d45194f20e30466913204d704c89d1825043788b34a584aa89194a1ae8d98119a5953f31a5fd5d))
(k 7 22 0x9692706932c2544392730449c609ae2a690859a4a05ca2e2accb9664846594b2c221c2c87513241ccd0b347454c498df46c0f28bace0ce474669ad2ce65c6f8d70ea2dea584728c17a939651124945a8b68b923a60ca59825049f8608d62ce5283c86b1726683c8cd09a4b4ae94124a59ccb8b5102284cb1be91849c49d3954cb38df27e27c1991d2365f8554a7916574554b2aa64d45bd2519629e5995f28259d43))))))
(br 131
(br 99
(br 93
(k 8 22 0x18302bb064b8ad3162ee3d862c6b0cc2d8ab0335cc2550b2be4ec0f65a8cd15a6349c84bb060463c8ab2762348aa8609496a8996d22e56484aaa04757c2985f09642c1999b0ee27c42d731562184bc9b13e112998c60348c64d93b2e6234199130ee2ac50c7b1430d63f84d93e28627c978334cca506b07923c848b506657c295730891fc1e49f1561647301989722a294af8d616cb984699a2ac27c5912922e4a86153316a5ec4e53f156a189d890abe22a8b90b07711a9f88e2aa50d3504096a0b62186923c7108f2aa4989f8949494bca5834a722aa9080aa5a88d2961b424aba164d493d2ca5349caa22c6ba81854d1e46648b84d2a22663a93d35e224c1a5a14913c8b93b4944cd151630b194a2f44688f13e63c9f83930699899a2aac82ba0935749758d2f1494cc4f5431565cc60ca191731e17c4797344c57c4cd172aa4ec2f88f13e2553f424a1)
(br 133
(k 7 26 0x94a265a8234458865040583b2e625c5c94b0e61ec16c9b1330e64793e142224230660be23c5304f8ea2c814cb55bc1e4611a613e3343c93213e23c998fe03a87f22c558894ccae8998ca524a589514d49c8c93b25e2842ba4ec612941e44a9320d68a8ae9590895e44d8a10f2aa84bc6b2d4ad08b06b4a4285550b54642344b0fe23c308bd0f22642c9592da2e493)
(k 8 27 0x35a97a1227ac0890ada2123484bcad5642345aa960d65e84902d2642849508f2e515181071099284408999122e41d823b468a8bfa7e0d64793e11e27d3905e93e52c558b213eb98aa8aaaa615a979770c20d22b896b2e4d49995f50c1874bc9f13226c9f8951a6b18bf89727252d130c112e2845e9351a60fc4c97311e5bc9f8f20a10990aaaa650d090b6568690a9aaa4f8569728a850a722722c8478f24fc4e5131fc5281594e4575092929792729e4fc25d3b0b50e44a85091a1423f8ea6643d84981fd3d4249f92129e49c9d93e126c096d04f8d34bd150a122a13e53d5526a5e827c6b1a65283585e94226c9ca660be276658570d61dc2844aa721265a82998230e899bf0934cc1fc8991e2944b01d490912aa9812da4ccaca86948cd)))
(br 139
(br 107
(k 8 22 0x27c6f08944c335730b11d42987301e54d09e1ecb12ba424b990225251c7f0ee08d504929260cd4a41f1562f656caf8952da1ec9d96309e53cbb0ab12a3343f8c12521ec3b93b13e2d43986f35e5cc5b0932524243792f2ba2ca3b925226554d310a0794bcaf94f17228e5bc7f10a1bc58cb513e8a82254725e4fc9d8bb1261dcbd91901661c0f8530448ee559351a6578999290ad1729084991a1ec4544328214a298948e634c4cd531322d42d49694d2821bc478b927e2b5130933044397519a45824d3f13f5349c88516a2b68a866d5b51cb68459534ec4ed670930cc4ed7329e1cc2325288522a2329fa662c64b49f89349411c5791510e2c4499730b6298294a993f66c5698735e24c478a988d1622145a92f57d130969254fc4995322a21c2043f8af484978b134cd9)
(br 93
(k 7 23 0x2c627c11e58d5b14e51cc10cd11e2ac2c8c12ca4d446452b1614ab6847ac215a8aa660ea112358c62f2294bd0bd2522bc9c95f11e3044992a2b62725e88d0d64843d86929e2c45287324a50829b5e197252b192526a5ecb693b2ca424a78afa8e4545a8a555417a4bc9f96916a51d5b24a224849af0f660c2f458d2f4a44a5211895044a53914161c52cb6a6625a0f2ad92959417aa382852953cb29750e225ead9332824b8588bd36513)
(br 86
(k 8 25 0xcd0898a793e9693b12650452c969a6234d90229b25894921213f2ce54d6534a1e4589494e40c234ca08870b21c43688d3645388913a14a34c6697224d210451131dd2f0a520444c5c83f9a64fc30a1acd912f34c3b8a7294464b688f0822c866b2e998908b389d93333489a9a0d34954709d1c4478890590e2968928da24c5348121423c2823588b34d150712d427495069a663648a896af62269094f11511cbd042ab22948492f27212e5e94f15e2d4929422262f555)
(k 8 26 0x30a2662b610a29533132524b393e6686d10230a6086c8204cd2122bc4b87f2955d0595d4534b506093e4a86089f4d42c4112589530f64f85c9b214c558608cd14a4d4a751c24c898c14942a617354c7328e11ce1890abe19a51c6335e44c11c9312e4f8894a44a4164a71b25e84a89288927ca105397a19f29d47554234448b28d92e44b4851426984a4699161ac4cccd0fe11a2c454d5513e1bc5589911e52c5a94e22634c7714759c388cf8c1226484388b127414e699212840f6cf92a16734c538ab2044d44a469aaa13e8c92124a13eb38b52264989c93616711e11ca4a6626c23c8524a2945097211624c3989b0a727d5b18b12d29c8996708e53c21249a524d452854ca714aaa97a185266458c28ee67c4988516a1c4ba866a9a28e928579a60d435847912204294bd364750b29a65045c84729e1169d85c93225c5a897a66142318891472745885e86b364285710e623d15))))
(br 94
(br 53
(k 7 21 0x3a99622abd96d0ca254ba9351322664a5391155e4d49950990694d92aa5d424af25249487114251d392941c42482d11c29cbb099139365410a114a116538991363049f0a52d411524cad11a26c5f9a92b21bc1d4a712e0e2529490a71e4bd85389732c272ac94208b22a365331763048993e176284b515417b4f55d16a5a44597112659c504a72a630a5744552f4a44a5732da22ab094d089a7a4a49f13f2ce4e46996d27a99850d4752509)
(br 80
(k 8 25 0x968a38424a1a52a7a2a24cad89990f2724bd4912d52c1c4a4a7a44c45427d3365413d22a9795b13eae95314eba856d1515a6994d0ba94eaa84542b4269494bc46a123048994d2725556711322a13e2a96a22a2b29494b22625eaa99525ad48518b51a6938538752e42e50b0949335743890b2e259caa95310e1bc3c8990bb2d42eca72945645d89b0a54cc654971a69089c93308e1b4a68cb13621c424b510927cba9551321bc42ca708496aa984a91a09529e5d89f10918cb988d2ea13e498ab10e54c7f17234d3f)
(k 8 31 0x5ec388c214c4f9b23046542826c94f17e28c26846a7a4ec8b0969168a885a6a0eaa486ca1e25424d2907114c608810720a63c88e1823f826cd91bc1134bd3f21e4e49a89524e454b506ca822c80d4ad22a32c5a94126a27c5c8a327224c990a48b9614299354cc4bc4085c8b243c4ca12146163555290b62ac9f89b1962b44f8409262d44582c9b24549094e06a14e2c97613922c22c0c29088e4bc4395a1725386c90227a4bc2393f43c08e1c4d95546084e4a722a5245fa6a01350f15a4594e2f65f8af0c625c238f20ea11c6f15514e9486993213611cb50a495d4550904b9021fc3d87114e11c5b48d10e5d8848a51764a82e44d8ad454528612aa28e14a4bcad2aa4fc3888d36412e4d9762922ed091820bf22c4d93204d9b23045da9e21c4c94e0a7424b50d42548484394e252a98a4a162e4554d916543)))
(br 144
(br 69
(br 107
(k 8 27 0x57cb91d4408692e626c14c9994a13e498a7a1e2529f84cc5293e1ec8789b12950c558a315c53c3789b17e43c438ab2be4949e93f10a66ca089318457c6b24e14a4cc2295524a5049e94d10e1d423cad1263f894a262aaa98cd1251712261843593f0ca43c449390f654caa9412ba2c6ca95f1b91472becf92530a1944088a528ae827d333124e4a9ae24fc499bf0f61c4a09252b457d1513322a4285683d93e368929554f428c4d90e0796443b95d4a4d909329e45495)
(k 8 26 0x8788797221c588bc9024942c55515f1b414e4cc5d54722a5f9252c61b4504870795c44f4bcaaa21443c811554a455828e31a822ac9488114e1ec8a93a24c7503f27e5748d06924a49c9988d22a4d49c9960ea4e4951470755345586d0f25c49488f2aa21c67d5d10a13a408a711a58c3994f12a858be93d02a274228ac8b24cc328950cb0b45347111a2ac4082a91222a5545393329e234410552141941b51525a5c4b908d494ad1392665b423d5d2a60534cc878a76949294a06b294478651ad454858ab04715a1a4234d9179294378a18fe08e5c83589a97247835aa615a40823a4a3a85c8aa8ad0b9494a188712e2ac9486f11e3a8651641d4294a09331725d49a8cb112494b1b3e28c4386f11e4e9a607510a5849e9253649f90b13e1a4469692b227414e365852e42b4711474d44d4b10a510a9c8a4a52254cd))
(k 8 28 0x1ae13a998cd0589ae334bb04a97613f4d4b10f21768a90f2f25d4428a71b20b229cb18d933a32c8793a1aeb384ea4a05326c3087f26a254bc95d25a1c43986b16227435c8909713a5c4bf11e1768785d94e5286b925146274a10a48b135c5388d0a7284d312514a14a6984e99a5a4ad20417653aaa1962ec6b8cd4e41b20de6b8bf11e59ca522a24c14e18d9f19a4e822445136064468cd2b22043c92f22a568928cd0a418c33533126274518971762fcb10a39632665b59527a4d4ad953196a08bc94142c274668d717659d5f0cb1131bca127c23c538d71851bc4d8a1125334b9))
(br 138
(k 5 10 0x35c35c9f0692d4878878d750c1166b9721ae478c0ae212a5d8d3)
(br 154
(k 8 23 0x32c17e348ea2940865399a19a858998632ec19a2ec388872162bcaa95d164330cd2d451c2a666a7a5450f09d1762d49792714343c2095127a5545296707742c579462da32c9c8bb24c02649d1ac8594d62d3327a252b8842d71162478478e6051d534cc85b164f4a70bf43c4f5af0a716a22460aaa16219a9989993a6586092f24a18cbb10f14e5541a4b115e2ec464b524c2d459ccd0e6504578bb162294a327c42c08e4587327224d6709329c3790f2e4162a183588a0c65d899a9a5042643f93d1622e4a694128c928c791614c3989310e6b8d3)
(k 8 29 0x5f863162226264b98b52662524ccbf0b52c4528b905caba2d4cd07f0cc4ccad91e182398218731132fc47a160b1264459ae3286b89e95d1aed79260c66c8a392f2ec44d0908f0399322e44d88115e6146b84c962328378aa1326c84e90a24c5d84a45913245845aea1324a89294a132af8266a6925714b53520ca9c8928ca96a265711330d6848a98358c60cc8794b34658c42487926216b38a39535cc305130b52be5d839893226424588bb164494a1045aa66b89ecc8968af91653c9c96103aa162c432951264a49532762925a94d11349c54497aea25e42d55093494304bb1334254102d9260931ac335512b6296af8a55e44958917612c4cc66a326cc54c4942a635a52bc9b30bf4cc5d92d1cc3043994225a1bd0b1332e647865aaa49ca7)))))))
(br 137
(br 139
(br 108
(br 93
(k 6 29 0x6b25a1cc3c84d0aa4a4ac94728253c15648ca09650929f8aea4208a9c929266604ac8528ea51ca588c88e53c4fc3396a5b4770e206b2948d0b216a294cd0ad11a1149195f0b25b4bc8af24c2d4568da25c588bd)
(br 64
(k 5 26 0x15d51c91963614d49730b2274468b14fc112a0a421c4979331215b4ac88f2e24a454d1929e52c5e92d)
(br 54
(k 6 25 0xe623c978930e21e48c87b35c598494a0932c084108f214ca8551122e44b8558b21322248d1620ea34c9d0b2aba0a25c8b10aa2325a95a2f45956d)
(br 90
(k 4 10 0x1191dc928a095a23c999592522755d)
(k 8 30 0xa506695729653ca08ca4bc3d89310e1c44689d14f4943c95a1164484711e2722c8568469a6b88334ad15434c11eb289d2524849291619c238ea19aba8348af9231a649c9988a2465787b11a23c498710452822243895a10e153114d288d5e4b38cbab623caf9292da49c505331664c89f899a82908568b227e5889ca5e6b8908592142e257c5909ca5a4cca799528252c3884593aae85752548424aae859aca2744949c94b282bc8c62ba54da50890458d21dca512e2c43c87117914a4684e56516411611a114d729435c9312e328a9ae2c286b88b214b90d713f15a52cb9aca0b2a089ca5e2e6999210aa5b41792e69f8d64cc928b2a8265ca594a27e4289ca5253c53c9f94b2524bc37ab6b1816449cd731225c1ed21494b99671252245054f34a57cb495909913a294d99a52e653caf95724e56490a464cc5752915d2a61ecac94f312ba8b29854e4585711335b5470ad25a5d4bd)))))
(br 146
(k 5 16 0x3489498e27e6089d13f55c3287b09f8c12ecb894d0e22b4598993342254114113a9084ba5a34c938b9)
(br 148
(k 8 22 0x5956d2422da26c9f0ee254918af29e49caa8aab1207751d57155155624be88f2ca448ae92754c57d4b15d30a2ae54d552da2da182b9b7e16a27c32b5a49c0956a428509554599972e66f58909335c2bc3794f29625cb10af34c6d4cd4e45343a8b299a4e8af9471766a4c496331e6bc52d9529e54c2f55556c53c6695f2b6142848d315555cca96524e9785c53346424c13e608a52ecb995f19a2aea687f14b56c4e463b32182335190c114a335831212726a4c6985112564a58ca2326985545097656ca69732f4534b192335c62427c57c668c11625da9e3324e8bfa3265c6755b1a635c358932e2978ab94f5b4534bf9832b263c4497112a56c5e96d2ae4bc52cbb4cd2d)
(br 170
(k 5 22 0x8927c5d8b513a23c2988b1825c4ae8951411dc4989b29e4bc5e834a5a4249c8c7)
(k 8 22 0xa51669c95b2c257ca7957296334b2891a7e654608bc89694a23c4b5650aca5a9f9091794e4918a3ac214d51d6d12f27e5a4849232ba4e4952ec0ea2ba4a99a8c848cd31212bc3c86d2ae52cca94112e204608cd19451cb50cd2ae2da6993f2963052710a04f8ca698c127e164504752962b434d6512a28237cac9265f427eaea3219a5944a93a14a52c3c95b2fa4fc4ea4227e51c5086fada5d8614b113ab08850b517f5945956d0668d32da3046514258832b1e1425e44256524e31c3b8d31d43345693a0f24244c8770e22845c94b2c25cc0f6bf8d734c258ab18e2f4a50d71362b44e8c10b223c3a97637d4d02eca5306ae9670f611eb68a58d499ab28588d30d35954d15f4242b4608bd13e53559075382584638bb14a3045e8b096d34d410b317223c594cd2742ca9f9610b11a6528bd16112e5d96d2ced28a09650bd25435cad14a284854b533)))))
(br 144
(k 8 31 0x518a086b85f9669289b13e5a49c9591335342fd1d4fc2149292613a40847422d334fcb694d13e5288d1422f452cc709f09694d17a654ad96113e5289995a3644ea7e5b44fd3d13f5d50b0a08a6a1660c919634fc92a9e1471b2929410a542cac8891ae57c5e9392da93828e9390b5343a98710e224bc8d910253c2fc30a3a5889e832a3a1ec5e8638bd1965a49c94f5e45296d2ea2749392a21609f505732ce54cbd8a39b217914f1fcbf12a9f8cb2e224e51c8e97a356a69631472165054305335c286a3a4a2ce51c6b296216968bc92631c1b29fa7a2dab4831d3f2be2f44e89b2d253d8318329a24d390bd2e2284b696927249c9e90b56d55022c5893327a1b4d712a1b2928bf17a53c4ea8e13e85aba29e4fc1ae5295b534b684aa7a11292885a5a266af8a3aaa2bc4e97617642c5085d9ae6f84e845aaa46c5796330e2545d94b2fa29e61c578cd31c29e554afa8eae863a7a4b529)
(br 107
(k 7 33 0x24a9f8730de4f4ba95510217cb88ab0bf0e21642f93d214668b91621fc6f88d13e5988f142036abe61c968872ba2649c885212304ba9550ab4943a8a14fc478af1be4bc919261544952904b4939b22343c919119574998a315627cb30d94a4928af0e2284478bf0a648c978df0ea52821451a3a5c4ae92d266334499270be1acaa93d0fe2e4468c11422948486f25237c4f92325e1d4770a12d40c21fcb316a37c9508b0fe448bb)
(br 111
(k 5 19 0x42cb49590f22ccb398e4fcaa88593e2642ecb51712e48c95f24e56c4e933)
(br 99
(br 87
(k 5 14 0x4a96917a6154729a6742a2a396d17a55c4d9395544c88f29e48ca1859)
(br 133
(k 8 26 0x156bf8bb15d60cc59953525d42ec568baa82655632d249c6a48492d27a565551415342bab18bb5ec13297aee1674bd5715d5c48c97314152c2ce176558559a611d2f2da30ea19732965353305a835a829798f34e2ba5e95729648c4cc5f2e22e45994d24ea3884a5217949d5309f47448c0fe52a9a15a9e82b5332148c8529761764cc9513311e5a84c90911e97814d2f11e3784caea2121fc4495d28e1bc358a3a5e4f82cc4ccad574d4979176a085a8a3932aa8545552c22aa4ca4e10a15a4cd5713d2f40fc470ad23c2ec6f12327c214849750e4a584c8ca13222c608bd1721bcd30b3b0aa0a5a05096a224c2af24f42d59514d4cc5c44711608ea084493d0b22ccab13d52c132bc9a61325e9554753f)
(br 147
(k 1 0 0x0)
(br 145
(k 7 18 0x2853f05e14c2f8991165048494b2ae15d27a5344fd972da5d85351cce85e43b8510a127c17d430a126cbb17914a14a849290bb2544c93d2ea22d715440955e4bb23a5044588e62c53c4bc66aba304569411721a48e8504bb4f44589914a47967)
(br 93
(k 8 30 0x294ac89f53d2d12621c468cd15a2544d86b28e286614142a98bd2865cc4d89f4a50929a24acb9191250969424954f27a27a4a97312f30625ea993923a5dd43052a5eaa94d54406f4bca1aba4b48c91d29ac794b1792322a2a39434cc2944b9775ec0de4cca59435749eada08e2a2aa9535040de4cc28a5e2943a8ad13619c398771090ee5089313e29eb994d0232ac2394b2d44f43c85aaa20fcb98472fe17ca589f29a50ca093355c336ca94d13952c4bcbd14f4b414297b0629a8c85094313e99852819942254469569f85d52509292d544a396d0cda4a358bd2946684b95a2864a84b8510d65b4a68b4a8e9984fd471564a573097aa24f45e96d5545345e88e52d71037a5e27c2889b12a0369488715a5cc4994b15711c8f)
(k 6 24 0x1972caa384485ed3d132464a89250fe2aa498448d351d2f0be044af2a389b27cce897a8653459a5212d4bd670a51264783349f4fc464cb96d2824fc4d88f2962cd1d1531532964fb1e1331d44789f0b2a78ad))))))
(br 146
(k 6 25 0x11e2665f93a17911e2fc458932964e92335e5048e8c61c43f86b2a669ca69271420adae236427c99a8e21c2747f2fc8e8b92c6599551769f929)
(br 132
(k 6 32 0x24632c5f8574a382c86b31e5049c89c8f24fc469470ee2865696115f2ea5f42f93d284b8976282b3842d7524c4f44f53f65429485a52978851532d48d85aa665e85293a176b288b09d2ccb682664293aa6955)
(br 159
(k 8 29 0x3642c44fa5a23ab294723625aaa8588de8a534a0de4297515614c30b0a22442c6d18556c5d49d0ad61c4085941e57910e60cc38ab2aabfa5a2aa5e8569470ea6c885866a9a2244e95b116a7a4e13e14a9c95557413e2c52d2364e4ab8cb2a22bc4e92a1471a6304a995912a8595127260c6c94348c0bd42c4493214ab083a8bf2b4a184c8bd5541a5190c22143b85315661c9c91d1553644aa5e161594336b2863286504bf17228460827c5897e55d850ae93e22c298b9132529831560b926455959232294ad14f2f41324fac617e57cb9a8e17e6ca660754b49c8b125e13e4a86117a48c0bd574bf29e48c8ea16216299474f44cc6c9261261dc4e88710222c4a9650b13345f9430695545684ca7232c4744c88b10251c9e9b2224b509f0bd2d46685aa46254bb)
(k 7 30 0x2860bb2854f3525045c9271262ccca85752f112274498b10ea4c97d2da05693217256c4c8de5e897a865c4a5aaa1764a4858b33021a46694b2da4a81b2ae852a725e9332daa385d93312a4f80a12ecc794753c4386b17297865236464a58aea822fcb888512a59c85889126275751472a24e48b1795942c485a9a2aa1853d0a51594a41d4d91263044a50b352654c084b132534b505f96a50d1d)))))))))
(br 140
(br 139
(br 108
(k 8 29 0x468b5077052a4a668af16a5684684690a0642087b2da1c469819a5988a234692ea0d41e4b11531664fca584f27653cab83515a2e42386312e2143d8d32941acb51124f8358b10f216a5691e15a4385755b2c22c4b79292e25b45a859a6a4e4458872ca878529021d414a5397604524a48ccd16a29a428668855d4b69332c259454c92ace14a9689994f16a9a8a694f2de9d88902294a5689a8a510a494b935c584ae839a9e4ec54d3312559c6995729656d2f)
(k 8 29 0x9b0d60b327c6b44e4b32a64bc9f99a2725685cc9f1664fcd306996325eb28cd10ac68a4afe1a6448204449792da24c598448fe5893918216aa982ccd30d69688d1be14a4d44699a19a3b88b0a51e429c850b14ecd70b397127c234408a7294478670ea5fc9789b16a4e832a9699a4d458d6d332ad89785649a9ae4089711e27c4e8950711624e49a99a5da66182a68ac82949f19509f4d55b16a13e4c8a9916668d3092858aba3065a88d4fc4950f15d604be9652da07711e22c44971166a49792da234a997d4cc4fd271334b42c6a495d29a9a9ae02ccb10b624c3b88b182604d698911a3353f35c2c93529649cab92321c10426c27cb314a5b49195316a6687b1625e4951491262ca4945294912e4d8590c11ae998d312a97a520599532c42de588af1166b88910219a60971059a6a3c858aca10f35cbb06b99a19a59a4a25abc88792a0d73345912d4bd2915a4e4b3a9e08f2ecc7))
(br 111
(k 1 1 0xc7)
(br 99
(k 5 14 0x8f0be2acab86f11661c1365d85d8ad23cc5967216918930d62cc26685a3a27e9c927)
(br 151
(k 5 10 0xba84796a48c9685a90f4d4a1862c9f24646d3303aa466b835c6c8bb48c8793b49427d4f)
(br 145
(k 6 26 0x29e079075264238330fe2344996107916aa88812f25385a96224a334a88b53045d45a8b6224294469790ee224408751626c89992927a494d30e26b84c95e52c19a929962ec85895)
(br 159
(k 8 29 0x15f0858b89432c2a78934d4ca853ab654450c19a3653514e59aba252478654a757c615790d94e50f15a1792ce4e4a74745fd2d017e1329a9663054f0e624d0f2fe59c539435dc10a30e8595f2ccb9060d0f272544a48ad2ce46d4f25a9d85dcb194327653c690a7a1e2c4a892d11629e9d99a2b4ac853a3a54ccb0ad98250c658859533061d4a695f2762b4358732fc6c96a14e13eae9a60b12cc1a6a8a3a9385f8cb05c4b09573345697918232c408a513287887aa215c43ca70d629e5c55b0a758c4380e469981274bf23a59967276928528a793e5d859810a8795923a2ac5d52725aa996332a5dca72761d416629d532ea5c43a88727634c559352ce9296f1322d45d9ae03a93e524b08b307213e698ab286858ad1ae1a669cbfaee4a4ac98311d4ecaf9252c62ed33)
(br 153
(k 5 26 0x2361b224eaf92511632c3f98b32e5bca79492c64f49697f54c949712ba2d43a8891262745d90b)
(k 8 32 0x4a49693b0d611d286a99a92b625454c4ca722869294b276635272ba274499352cc5a90b12514a5b45390b31e2fca191b1720858e986f3343199353cb19665bc58ccb12646cdb80f46c96518259a862cac7842ccd0ee2644998f2e615742ca198f29d87157132594db98f10227c2b96f12632c8daee316196a191612623d250b30a750c31873196494ab97e9a84a55f1266b91d0b34e4938a19a33025645f88b13e52c2cd2919656cb49392de5446b86b91b2869ea765e423a1e54317224c6c9250b18ae99a5b4c0a9e5a4ba8a5029051a9e55c5f8811ae2baa187f2d25d44315742c49a6a29e4a4992a21434955b2b22ae8e8c7a9629a3352714f1329c89aa7623a5348595d16d4a49d8a1a4abc829d3523a494ae893276b0966129236204ac8b2a96474a8852a762b45f8992b649c18d392cc4a97f1ae3b89389a97553cb090b29650c5284a535334aca92a98605431265aa1e14f27cbb))))))))
(br 158
(br 111
(k 2 2 0x4850b)
(br 135
(br 144
(k 8 24 0x23c598852f229c654116bc9725b49288f0a72c4bf1250b129cd702a8d722c389a9079364288811665b49295a15a2924e8c20531ae26c85a9e68cad96d1462046f11a0a635c578a30de4e4b692a16610a1266c829aaa5c82d0ea254388598955741c4bf06a11a408af14f26c3082389b2b6254b98aa5e85c9420b697a6c86c8dc99f1551d45986713623c8b2e4508598a72c44a93901d54f0da5b4b1972c283c8c22a6378589ae08b604b1863112554e490b276284408951a492a8612327cc099b2762bc4b81a4b116d29c4f8d722c5e52532c2f42b55516627c2c8b10b11d49a88d12a28c448a10d24e465a3a1ae50c9488e8bd5e4ae9351b22c44e97624a50cbc8b923a42cc289291a13e5382895a35c3a8a492a2c4cd)
(br 94
(k 8 34 0x2a604249caa61c43f8bb615430e618c498d90a10e258c6c893176d28a1a2a5d4ca85aaf627c4fd5b474ae8b9014c4d8bb50c4a8c129cd29392e627c518712f6654ae97516a91812a5da726584a8ee1af50cb19a332a42c5f8cb23623a5aaaa2a61a85fa761531969189b2b6564af97727621c8490b5243648482ed0950d2f08596d11a1d43c85aa92574389552846c88b3022145fa520b923aa1a6a07329c2582592610a6c9392ea654aa8aaab227e5e46ca3a26c5c88ea2a5982e449a122a60c1142555534743657f33657cb1851a16524a595b29e1425552911b4fc1cc9f149146918ad9432ea5d94e4bc59)
(br 161
(k 5 14 0x2cc2ca59aa657c8589d8d946c3651d1122a69c9592122d49192f)
(br 159
(k 8 31 0x56c62c8b0963649f126164aa9533062844a4a688d1624e4ac95323621caa91d2be284bc8ad2cc4286595e29aab9af0b309d5ec4795f2aa2544d9353042e4589351826b8658d72d42caa9afe42c48cbb0b985c494ae6929661bc2cd5b12535c4a92f16a46c29d0b12548c4957f3344d44d4d72ca5ecac99712956c5655f11e32c27d1d25e0752b253a46166858b52fec384f8ad8e609d4948d8b12ccbf022ae613a658d70ea2bc5a8bb2be4bd0900de40a162b4b99632122f64d4388d92ea424568b954ca696619a918479760bb48ccb08d09f32ca10a8a4654c568b91b24582a6929662545a8752ae29cbf17b4e42ccd709d32a18c6c99b2ae2e4a8a365554f)
(k 8 26 0xa483485949d54c3f88d21624c58a524ec23d752a20a7a925b49524aae88daaa29e2c5811492e44a453cafaa6544858a9af25d4274d92aa2e4a714f0cd2cc3526585756329635285a9e2bac0842d4f162304b996f0b3574478bf335290cd4ec19653a3617e53c8919914d53c5f9721162cc5d9251b224c5c9ae9a853c6b91b2ae949472e62ec858a717e1aea984124a364398932d42baa49550cb615590d715353d0912914e65cb69572be234a5a721352cc6ba2a17e4d4318751ae56c9d8b547497923)))))
(br 146
(k 6 24 0x2ec29c65c36599534328d305245111a6bb66172d281ac5a9ae3a8890e22745d86f18e0608a127d974a4558872e65ecc19434fc458a3)
(br 83
(k 8 33 0x9489f54c4288b1024245a951175246574a89775244387523a23cbf95f0b2a4613eba8c3a3a21c9488d92a08c46d5125a60cad9431560895e42b95b34caa9350a12d42144a8871422cc558ad16a4084f8b51022c44392d252194aa93536413c9a9164253f2de6b915135081284568d90da4e44f8cd2aa2e417e51c9487b1025b44689d16224c9197526a8d88f22c3b89f8ab2cc28d154842e4bd0b0a86564ad95d28e1ac428b52ca224cd96731660c8d92926a27d0b08e8a6a582582d42c24f92a234589652a234d3f05a2ac5c94148c2bec28b554c35d3517a13e4d50b22a4e5330166a98ab35c5e96721658c5688f2de8daae27e5d4bb)
(br 132
(k 5 19 0x474858d34bc5d97711e5549c88b13e4ec599732be2caa389d0558bd4fcaf929276634aa9152725f8d7)
(k 8 23 0x8f32c254d71bcb382ec2ecc74bc4e8b128614d3309318e51c850952cc51c5246b89d17226c6f2be59c2865ea6618e4795b1668a84ccb30d71bcbf1492a6ab82ec6c86f2a234c65a662f4589432364e41bcbf05d97a9797513e51d3f0448de4fc8a9572ce574bcaaa27e51c9d9712c65544e95d1722f42f52f15e9a89c84d8d225e448af0bb2b4524cd0af51c23c9f1461ac8d8d71822c42860e658a7e224ada522744bc9f9434d4254bf12f13e51c3d8bb15e2ac4b8932ba32c588ad13a22447935364b514f044a9e204b29ae4a43a85892a25235c998d92d42acbd13e24c35d1513a57c8b0c70bf4cc9194316656431d152964b48e95324222c22c4f8cca6660c10a5c97a0de60862d3334c2862ccbf26c2f469a3a292334612c651c5d84f8bd2d42cc9998e9f829e4da5eab85c93b17a484a4a8223652c4fcbf4a50b))))))
(br 139
(br 107
(k 8 22 0xa4852a424545c8b513203bb2eb1849ab6102c58b50da4eca79b214ac084c89b1264f84094e1762d52905a956b385c91510e3989087734c2765c85caa6654c088103199b13e56d212941dd75136304b288d16a2649491610e1263c8a115a26c469651323049496629e16319731229ca6a1e9f8b1a5a4bc9a87313f60454d4f0b92cc2cc9fa4e6c8569a60d911a2d4a48a514ecba5213e9d85a8a515a5d89f8bb2f660c9092725a504cd936668968b931a23c579832765245d94f25226c879612f245523)
(k 8 33 0x49d0f3221cc4c9673640cd1023492114a1fcb08ee2849f11a09314a23cd92b434c1666989327c6148f11a2645095508b1a6568b50a50d21732e42e42e44e9663b9910d92954706911c5a84f8e614c1ccad11e0b249c2988f264cd12d48c0f269a2a28e3a88129c0d234cb316365caa8894a4234b390e16710e264d48b929c4e8b384a5732ba5988d11e204cd0ea224c10b31530f6669360932a64d9760cd2b53b03aa4210a09f54ccd94b2c6538599831644b88d0592042cc8b09f23c4c96f1652a69493b0a52ac66c530b32b43d8598c61b29199a28e2086c91226c5d9151425554f0668aaac659c9b4bc13c3c9212f262c4386b28e24cc7))
(br 93
(k 5 19 0x1730790ad33423c4f9954bc3489d0cb43cbf86b48c205211432946c86694e3045184fa6a27e6b93b)
(br 148
(k 7 28 0x181534a882c8274a503093a4287f2124544d4a704b234a889a9325989a91e224508a38408a3a9659996142102668b524c5dca985993e22424d353042fc4d4c128c33435a462a64383353f1426ba1e0bf43cad9162c69992f14f31c9d943)
(br 99
(k 5 15 0x2862865552f0425154bcc088132cb187928e1123593f14a474668b3)
(br 138
(k 5 21 0xc181d4a49725544399516611e288698d215a658559b2908a9942938909022d44c97108757484923)
(br 95
(k 7 20 0x14a598b518228e5ca9a1534841666693a2945194943c133274b30f63045cb2a2242b4a487b14e559090d92ba4c856aa21021a51d04c8692cc5c9ae312b8845a761661332ce595352fe53c4d55b1532aaa38378a72aa908908729395d0998b349d490d32b61cd3f2125c49f13504ca1e4e8572825546b93b2e2524608a560c24e264a195d3652f)
(br 108
(k 8 27 0x10f2cc1bca52662245182b653cb32968783b96129ea38b191e13e51890aaa13e24213acca1e28ccb9851641662e50f60c555670b34cc8e85985293e6b85c890a4e56a9a052ae659c4b86f08e35c698cb0d25990e0909ae4f8ea0b927d2f02b4d753497a4619a5a84bc6ba7e24655439aa623c3350f0d734c51851cb094f102a59661664cc918d33065d58514a4c8a193313528656d4d22c1666b8ad1325bc3a92f15e28c479560b32b4b093512114c27c8932e50ca788b4ec052a9a2049d3166f4c092f43c569550ea35c5c86b91631648c6b11225e438b50cd264998ab1464ed5d)
(k 7 33 0x7922d212aa21c5191d21e26c51c172294349553025d450951102424a589943c5597f0cd4ccb395d24228e6994e09d19a9386310e6589b15a59827d331d42429991218249814d2cca71535c43187515629a6997b16a22426456d272962d4579961664386088e2a62f8adafe59d474fc2cd3b12126613451c750995d4b39632ee21c5193b35c9782a2264a7334ba87711252c4d85b0e21a64e94f2e64ed23)))))))))))))
(br 146
(k 1 0 0x0)
(br 94
(br 131
(br 133
(br 99
(k 7 18 0xba83089927a568a714145422c3a8a727cae89503c93e1745393325e4542997b5242550d26a10a13eba9352924557109f2c6b48525412764bc4a94b26a6d45058d0b24b414ca71214549eaaa29247cc092722624cb509f14e60450a520f20fe2922c697a66529951296048988a922504bb)
(br 76
(k 7 29 0x22a3587916d4b4c890d09f214328951872d45682994a5f89a9721dc364bc8b1142214a08b921a50c899292de5a48f856a6626a8a8319221dc4d55312f49c4d94f13e3f8c112d24e47c458d30952c427d350bf2e43b9294fc1fc9305f29c19d63)
(br 95
(k 8 29 0x9fa924b49a8204a329a4fcc0891292ae85913b24e4b49a93f5041ec699812f216a48a660672d4998722da2448501ed5522616497857302518910ba5fc4391f2a649cb593f266534710a0aaa558418b5a921c4aa9932a6071554a308b18c8993e04711627ca316a2ad7106129408b574938a55544284596a5c49f9331a6205290588a6538588752aa36427c712e2106538a31e41fc588570b60f42c85d27e1622aca1883146488489a626c4b88697136422c791471940baa390a0dc4544514a2a627ca72e42144a8d92ba4542c81d4b9504978aea662ba14eaa8590ca2549f14a174ad)
(k 8 26 0x1061dc969810aa2941f89b0be2525882794e1fc12d25c3185904e2523bac61fcc384328421d3f07f1421444693327c0fa4f887244568c38b52664fc7103f92f6acca98729e2aa44c9f0672ec4d8a1a7e2044fc94ae22523b827d2920c4bc9f93d14a50d2d09f0a6538aa8bb08b524a113b17553d4709711526a25a5189b27e4f97214e184ad2ac2f62829f9761564f9820975049995d2522b4d3018cc787728cb38710aa214338fa4fc5c8b115a26cb589f96a6442d53309b53c2d50d03b31626c4b9732662949f11654cd903e8338a71821fc4f2f64fc44c529930ea4d4b996b14224c9993e21cbb17222c79))))
(br 139
(br 105
(k 8 27 0x9589a9414bc2c42b2aaa5e5b4969492ae4d5290831bc3e9a71722444d44d52f4cc14225d291061ec6087917269c4888517c69cc89392b4504998a515655d7f095a5254c979612ce52d7b0589262843d9130d609c1e95f0bc8fe298a50532acc7a8e28e9f85082c52f58c9993547c2b40ea5689910a2444181d2942e4b109722cd909092e47c77058a3e4cd0d0359b211f22a9787917225e909265ec44c2f0760d63f90d0832c45f42447514c3b83a90e162175470d9124364588b915a2148996b2a60ba8a8be07751cab05d26c2945f5554a4af04987520c25e8a9212b4948bc89126c5548a88b12e17c29a498fe12cbb88d2f6508a5a1a44cc7)
(k 8 28 0xbb44c53812927c30494a8e8991515a31c7f0c758c459730ba92f24d530be22a37864c9321c6c8a393911617c378ada7e55ca994b2de4bd0315329cb390d57c176978b120c1132724395b07627c5285697629c2449b2064355f1065583d96d12659c869032bc2ec4552902ea89aba5d94d57c26d670ca156428b694e31c8691a0c7176af88322a4fca49552f68f84d89498e9984b83c93911647c9fa6628e27d7310e1622543c9772821ec4f9260f60b22e4930921e4218532bc2ec47051d212e49785b10e1ac5d8950b9124b48750c22044f8578f24682c5393044e49b14b24256c3c915136254978b51c447c1251531c485b507d1835549c92b1824cd2914740c51c9488726535))
(br 151
(br 138
(k 8 23 0x1b234cac8ad1532fc3b97b13526449c9f0f21744d44f9634cc1536f4c788308e4845c9672ba5797b5ac2fc30b2229651c9a87f53c2663c8a09324d4cb09f0ea2c4ac9712aa5583652126a958a993313e34c908ad09f1d49a92b0c26385757b13e5042c9690ee6a42a8c726a4acac9761692aaa794715350c4993315d34c1f52b25a948aa95d2824d44896a256156af8bb276252ac82fcb1a86674bc95b29e5f56905b09f58c5f8cb14321c94aba6249981fc49a562b4558992d24cca99a6286176aea8e52c2bca38ab1764cc4f5430f2264b086f07f27c574934b450c59cd350434cb08795c509)
(br 108
(k 7 23 0x179554bea72057d751f5395744e59734a2542aabc93214a255912d617403aaf2ba991574b09a55ec1f44ca86286a79331412725a8a09334f450c5193d15f654d48910ee564a78af15a4ccbb03e8a52826996b12a4f49985d16a4984ec7d23458ca79a32a640c9989917e4f82fd3f0bf48527)
(k 8 28 0x1a69c89117227c8495b28e11c65aba4f4a09951672149a97515e12b5dca194b3460fec98ac9062729e96309c9670a524c5657524258c5552932a6d41ecbf5745dc84a8221458d3d34c4f88492129658ca191a286a7831d3d4cc424af94b07d2fc4c9331564a8485b54d51f0c70a14249b133129294ba8af2aa9685549b27a5a85553927e4ec8990329626a9688d13650c2aa9e9470b92729aa9e0f63c84fd5523eac89c8791144fc1f4652642645792a2b299826c408991243e96a15f5545aa5258855543089aba9493305295d50caa9392b29699502ba125e49c94915e5053d11a212ba8504872864d858c8490e5a84a47d16a24c2f8770d676c8981b30e47ca393327c1542c54932a16c388a536a9a97614f55527)))
(br 85
(br 169
(k 7 22 0x282a394f1ecab96216b292564aaa8e0af1f44d8a12ba34c5fa525c5150b127c4554b0914ec5a85f8868f6998389334fc27c4a8970b22d43088114226c4294e0fa6082fd2113e534508951824fc9d9852aa4e45395a11616214e65cad8775cc5f894b122d4b394b15aaa90d29a3049f9390c14cd270458af4a51318511a45509)
(br 181
(k 7 26 0x13d45422cc49414845a97114e2523f9132ae5d46089f27e40c499330a71432da94921234454a1a5a1626985552926c1265254710625aaa82494a336b883908b234524c112229e744b4a2a505350a72b412d50c818d332e4cd4705524c1d4710b163447c8511f29451c5885929626c3a94e242bf89095a13d51c999494548997217610e8a94929a10e234818fe4cc899291a68488f92926a45527)
(k 8 22 0xb52864d45f94d2c438847c949334d49e8a1a9214c5797616250d410751764684589996240c9f92d2ea2955913522a5c8579262ea16229eaa896a2a0fa8f85f8a64cc538c29492521629985c8ae4e4428a508329c4a48d22c554c116aa189f27e172172a78dd88727ea08531761623088a94e16249903045a7a29c5287d312554b0a422d417caea525a4a48484b921a52494a669a85897b27a22c9f87123e44c948a112e2b4999a6a3851d4316a28e8a93318e282a493f13e8489b1210c4896a82a38a0aaa5c5150698bf4559b12622a50caa94b27e9e88fa1208718ea08a112a4f44fa722869491314727217e44c8f8be1b44549f8fa22627a8193e17e408c1142172568c792a2869496212a1f44fd4117227c2990923426c2c5270e25a8304a31621fca098327e0fe8983716a5cc2990308712aa184698e212568389425d8a087f27e1ec9399b13e08b50c9389f0fe1d4b129d5f)))
(br 79
(br 175
(k 7 26 0x1352c44a51f071504cb17226ad1865af207912a6588a0fea78a0a4e26c2c5130b12648484b85512242463aa62122544ca2a2d44d4589132fc13663ac62f22fc5c8a124e2d50304d92a2948a88a97914f4a42350914230ab189b075242818a789b26a5889595b44c7d0a32525a8c12ec0a32ecb1aba534b390d27a4b4aa87908d13652d4f0bb154b988516a22ca9927079264528ad17224cd903c91a2c4608b90c726ca7)
(k 8 25 0x256ad881a4e4b420d732c62828986ca661b22b8a312932c28d1f14a25624e65c51aa647c418a9ad658cb88af4542da6c91a25211a658fe1b2a383647d14a4cc4592623e24e9998e0b92920bc388872062bc454a31f49e8a51475541f529045996164608711ac4cd0d09da9e8f8588c0a2a16c4547114a3054102bcb94555d0b927e2944a87929a1471f5291624cc609262ce15e588b932215c5f9320aa5a88f8b8a2a63a6a27e0d69984990314a564bc9090b22645ca8e256c492d22a47c509271b220ca717501c49990f4e4535491f494a6a58c2290918211a5391314226cbb))
(br 73
(k 8 28 0xf62ec4588d23e43c212b39352c60d32c6b3aba3048992b12a14c4c8a70be6443d8b39355b42348b13540caf1420bb4ac8f88b27e59cc586f57c1a6a091f14e2529a90e2ce4e43b94b2265ac9f89520657c9986f14e17c570a095e868b5069ad652cae95f0755044b90f2662b2538538ee14b21c4693315a25d6d1354fc1fc950872d4cb0af12b45425ccb2662ce2de4f4285291d45884b0b1244bf85ca6607f1c4998cb4845bca093317cd30af2b426a1fc909092aa95ada18e1a63a8a110e4d8948ad2669f8948a305f29cb385a96252c869351bd4555f1392528989a92b28e87aa626a31c81812a4549e95e64465a6aae8a11634248688faf22bea089496a4cc1bcd7a5a2bebf8439294fd3b)
(br 77
(k 1 0 0x0)
(br 55
(k 7 22 0x29d471162544ca8620c8704392a28c539331062e4b11b214a22cd317515d28256c9e94f0ee1c53526622c8a8950d62e48d13b0fe56c8f90f2124545c94f11a2d453abe1a64b8a113504688a946254872ba43c2c4a10ee25d4721253c57ca716a4cccb08749c2b8c7)
(br 157
(k 8 25 0xb150c2c450c9720c2f8a1a3e26abb8318ae52c254254b12fc1c57307117653c418b128c4ac2b2c4895574d905708b51c470bf0fa29a9a9415b403e578579464683890926a22cb988d2c6af8588bf0ec1c446a6625a28e4d4af40c2bc998a354c4d4389961b222c818a349c12a5d8af1152b45c98e17631c7715d0a34e426a458ae8b52bc2b8bb50c6599512b25aa086c91549c22c6c92924e434574cb282468bb9151421aca98a52ba234a08b51464c88a88d42487)
(k 8 26 0xbc85692b4b4848a52fc468bb22640c1d4830af28c4e4a716a4a54329628414347c8d43c9f84e48b0a64fcb190307f28cbd85191a4345a8a114eaf83e9550af22c5886ca824e450453aea176caa4209115d454bf2ae28c4850f2064e4b1975182424a593f54c2064f4b187117650453abe54c5f8b5106658658791462ec5393915362cb681c529102ae90303d8fe21e5884591a294b08390e24c89c9292d42648ab2a9a8af85bca317e6589592e2145285f9b213c2123a8b89b25784ca7e304d3))))))))))
(br 143
(br 95
(br 133
(br 142
(k 6 17 0x5542d4aa9410fe286358ab1a69f84d4d90724fca085e5772824ca1a1b22f24c96712444c471792d6c883584a8fa2c84c91331c28ca70a74f454509)
(br 132
(k 5 10 0xa4a8e50c458a727650429c42a7a1224f4a09132fa9f8b5)
(br 170
(k 8 24 0x4a9290d90e222c3c8fa6345686c8ea2145286c96a14f3645a8aa13e2ac528832da29c5194f08715469ad207d2643a98914a2140504f8ad3645a94f14a2084ca8210f16a6c8a30f609543c4b07d20c3585515a2ac2d4750948b5264a509931c50c5194e29834c518ab1f42c84b15a1d44c8550e41f43c9a91a615a296b689714c1f4412ea2d4b109915d3642656924436453858a52d281543ea421643589a97925ea882a88a1745287107a264429412e42eeb58b31a649ca08b515d2f24fca59270f22d49152427e25c5391b18e4ec979712ce4d4a597227e5ec309b32764d4a59511e53d)
(k 7 22 0x22cc2aba5249483f8f22043586c86ca1e308b114729443c9a8b8a925a8588d90795b45d5792262949102d62d5472e2ba95d22c589294f45d44a8a527e27c2994e1162d59b0550a329c850a3ada5442d57118e4fc5c89110a5e4990a50a7172ca8991b256829caea7a2d4264a50fac6861d4732a2a2b68a73225f449d5f17153c29c5ab1a5bcb488528628ea592127e868c296d2ba2d4bc8850922d62453d13536541))))
(br 151
(k 8 28 0x7d0d290907b0e246ca596b28d471221ccbc92109121c418fe2d416a2f663c99122a196209590e474c6971212a1b460ea5443b07f0c651d132660634ac9089107b5ec244471410c64b93334c18cab0d31351a68a93e2264d5570a18ea34aa89351a555c27c6b07d25c55c7315623a438a189910a21cb505c8c68984ba666c8132a89b2214418872265c44b86b0fe4eca49211dc2c422a3e8e232c428d313221c84ace099266424959130871cc8e88a95659c9a8831a63f8b916a27cc7)
(br 85
(k 7 20 0x21c715047f1550de16715a458fe5c8531411841c8b38a3164504a50714ec4082ca3a4a44750912a1472aa2b52129c1d49d86327c4745e49f8b95043b9512ea2663793512a0a38f6459331c42144a94e0914d49f36412221c5388305e4cc7b0a71fc22c56a760aa1842c8fa0e62985d1662bcb1)
(k 8 31 0x2cc254b10a19621c4990990fa3f8a887b44c10aa08b521e254910cb2e2b382d4911d42cd0903c95e2864c89724e0f644c3e9625c459916155264455092424e4428752b40872e6474950f21f42c823922504b10720c63584895e29e569090b14cc4243e9a62e45988505790e2145a97315a4cc598192b20b4489bf2122e4309320a6254698631723a83641d48761c1473644888b5dc3d92a674a08e20d9254a307915d0af34cd49351725644885527e6c9670ee31d712b69d8598cb08a20c2cc41a7656c3991307b23a424218770ae1d45792a4cc2c4d3146378a09091661848987529411620c1e4489a61943989509525c1ecb52c41ecb903d1c4b889a8518de18c2549a8b910a2443787a10e3e8470a312a2b2ad8a58fa48437a4e2ba698c5a822b655c4aa6622c0ae5989727e1ac458d316b4f4270d30774cd713648493e0735cc949412924fc8d8cb30650c4cc438830a625c3395b0069a8991461fca7))))
(br 99
(br 133
(k 7 27 0x9192a50c8994b2420609430651cc4b94e44c5583c9164a84a8ee0792424fca70ee2044b8ab2145d4913529e84253d2d44f4a10408a1424a50a716b4f55514950427a4583d95529cb907b12a9a84a8a75a427a5d8c14a45043c8b51c451caa9971724a49a8911512b4990a712a65d0d0c38d34fca08ab12e5b4af9692ce2f2a894b26a49d1d)
(br 93
(k 6 23 0x1c45925207b2421c4a8a8662446a2a1148b846ada1849f90d141554ba89c94912625cb50cb0492453504a8f653c498772944e450a3a11729445ca111a3c81c4951964f83d827c909431063c8fe0fe0642a8cb204a7)
(br 83
(k 6 21 0x951145e51d27c4b99b31220c51c8689308a1dc8b84f0fe1ac5c8832964542e52123424c908ae08308d2e5214d44849991d49c5e5431212ac1e419)
(k 8 23 0xd612f234a88d32e470d0912a21c20d35034c2f22a8b97923a0794f53304f9063d82caa25ac52425635972a089912f14a4a44b9891721eca088d1dc50422885116318308991941324bc7144c4f42848b32c23a659730f244c578b90ee1ec4c86512a21c52a120c65a84c91312f4cc4591d212504658a649845a4e09313e13e4c84fb1e4848310e13e35847441a46458998631a62155f08e0c24247b12312651c3894f2820c63d821c8b27c21a4aabe13eaa827c9509721c9902990e398474951949a99628e11648ca59210ca254ad10a4d4418af17c126419720f61a62e46b12f20c4f88d0ca4fc5553505f5ac4bd4f07948c15c46a268b824c5292726a2349911d3042945712e53c428ad31e2bc7708495a5d4898aa9821c4948a510a25e48c468ee4d42b5172ac7f))))
(br 87
(br 105
(k 7 22 0xad08a87f4ac7d2521e42b41269594b554a09290ee4342b51327e0fa1ed7545c2868a9320fe20ca507107711a4749f951252454518992463f8ab2ae25c531172cc1463e81dd21454455411171543c8992da2ba5e4a523a434d915d132474a48770791d45c8ca106154ac96d21a474dd95712e694bc87b17258826459a564fd350a4af64544f91d15a56448cd94f44548b8b32ba2f25c8aea26194948a523a26509)
(br 154
(k 8 19 0x21c21c8d14a1e4364b525e146146498410ca2c43c9151f41f451a9211619c5187d05e2c68b8a786b27e45c652825c80ce2f8bb58c4985912e21c359172924a820c711b25245191d2821ac28cb916a1463e87f1dc5248b8b534a6548e8a4a7a53c518770fe608254711621fc4b8b926422e4f45189321ca71410a31fc458911262643641f09f0cc27638a1e2345d85194e27e50441a2e22e2342098225cb304993b322a39290ca57cb492f13e4e4ad9630fa0fe2ea8a8389b24a4bb83b8f625c59a9e29c53c5992f45c45cb58c1a8e22ab8849aaa19c4f4a71e521)
(br 161
(k 8 23 0x10d06f1493125548e94b21a4848a846a564389194157c454264b52aa57c908b92c58712b6dc4f4538b530abb85888d15c5ec848b515552c8e83ca2a4852f29e08e70c6445884915f1745a86527230a8690e2d6a79b722617c8784545d8c11ed3b04e55d614848b92da5dc8a95f48c2ec6c93b0ae5991d12b21246c9c9214f547046aba45448d2b2b65c48694955c58c97867242454899a30aaaf62b851d4125e47484a7a5249f84190e5585554114a22c4c8b90ca2d44a87d0be1bc5988515629c97)
(br 90
(k 4 8 0x3e91d0572549793d3644c8a5)
(br 70
(k 8 29 0x12b1f45ac830c24244c88b1561ec19c5324608520c630ae25c5d4870932cc264a70ac951212af99d2da4e47910914e8e8af824c6caba22c598a715129e3c9ad15f4557569445453976176244598c110a1e4908ee0d914e4753d2125692911d2ee46ca38934fc1d43e851d5d254b689714f59d1312b2da071254588ad0714543b86511510429c550953045444a99127a504d9574d489e9222144fd1d6142daa782da94abac288345c2da2da2cc5c8b6ac62454f10a484ac8bca7eba853a3a5050d)
(k 8 28 0x12b1670d627a8e89f48c21d2f15d18c2f8b385724c29d2108b21e27cb315613964c91a2e1662d68b897a46a789093d1724345991d2368984754712f23a4f4750951145582c9820f24387b282089a9e24c4a4871f48693f2d65041f48b12f5645997723a4f4328771552e47108b07f254ad056a7eab81144388e92b29e1f471254c68b92642544c91d0875549587b2c42e42e44c84c926ae91d12b1f4309092920594ac8e8990e23c8bb16255d1507907904f8fe25449106389091b2474a494a15a2c4a793d27e2643b96717220c256918b32ce5194e25d51))))))
(br 79
(br 105
(k 8 23 0x3c84889324e4cc8b8771172b41e50b1d41263c8c11224288ba520faa88658424a14ac8e838882484aa87d2ba0e28b83cae649c45c459212aa474939412b40763c8571dd1507d19424465a6a26a31e958ad2644849e8650e6598378ad27a22c3c9331322ba84a2608a95a8b90d2a2474a093327a22c249291174d445cb31352644fc3a87915a3296222e1f4484569062cc2828a89128c4c83b837a7a4283ea5e0aa9a9b222e22c239412ba4241489107d364a5)
(br 101
(k 7 18 0x12b0a0a561fcbb8c1071075511490a32de95a6a27a2b83f83fa8ea789194e2561643c8450aa2649491a28e1d48494f0bc21e4ad4727693808e5886f28cac85527a4cc848a7132234608ca1822ec304a724e0bc4c817a124a8284489090bc49c9a8820723289925c2c648c790b228c4b94126625432850a12264ad)
(br 93
(k 7 23 0x11707d2cc4b91d2f25ac1f54126609a8f21c47753c4ad090772d40fa3891a0e20e2948d91041dd130388fa2ae5a8be0e20f29a922052244a49410da24c4b8590ea1fc469090291e53d0972c411c8b86f1261cc1e4910fe4247b06b07151c4b95716a234a10552126081fcc129c4f46c90907d0b210c338930c61cc558912545883d94214e1d8339661225a853c8996a17ca093d1c50b)
(k 8 31 0x2b69a83fa2a3e8a50ae1dc9e9630793641f49528c9f89107f214568938850ca1629a9320fa2646b07f5fc25d3313512244c509631622644ba2e146468389261172d63896a11a4550913516a28c4890f07a58c8995b21225ca59270862be24c848971acb88b155c2c48b9821b21223889706f07a1dc2197128c5cd17212304bf8934ec1fca70410ee1ac508790d90ae53c991262c46093d0b529c4f44f55d14a5450913d23a56a1615a14215a4594e45c599332121821fc4b8a309225422cd923a4288d0a34d4474458a14540ea22cb91f40ba6c8970c617c2887d12a4545396a08b3643f8b5244454a493322e0e42c8104ac94e3a86f0fa2845a8951220fe178b32c4ab))))
(br 56
(k 1 0 0x0)
(br 147
(k 5 14 0x4a84b8b308728c2e4569162d41566c8a313225c7f087135194999820ee3d83d8de5392b0a332c9d8d3)
(br 83
(k 8 27 0x2ac4193312145c5d8958218588e625c3593310628c4a87b0b14849595a10ebb8958de14c48c451830450b123a1ac8748c114430e64cc9089732c21d351661062465d8b145c1d425523032484228670860cc398d917225c4188514a45c650ee3f86587724c2ac438ae0b3116246c89964d424665ada3648e8850cb25c3b91708310a2b48e87d2ac1843787910e4d41d47d2ec2ec26a45c42a522526c879164bc87522ae088e89922e0b28a89f90ad484acbb1662644292927e84832c3c88328253c8b93f51c5d9232ea2b43b8ab079424428820b328c9493f09522c3b8990aa5089f8991622b4b92340822cc3e90e10e4a48e9024d43b87b12e13f16620cc12ec5246b2aa25225caa87b2c44d50d03da529085991d2842aa4fc9a8651049190d29613c3597229e2ec7907312e4c8a893d2c65a4908a107d4a43c87723a434a089917248c458ad28d0b)
(k 8 41 0x5884ac4caaa654ab97d195574c297b2665d4574a52521949aa5e1a54aca38fe1395551312b1bcd32b62540d6364d31421bc8a88a8be4ac3e89310e25453058d5525235865142254a489587d0f64cc9a8b912a5ad390e611c2b49793344d5f09c8be5589a9662d434c34cab16a2943c8951763b82aa9e1132ac454ad1792e48d0bb43c2cd510b350c2cc631670f6858558bb16a52459a1a053554559151552cc2cc872422d44a86328642c8507f2129e85985da122c4a308d32c5ad1d))))))))
(br 137
(br 99
(k 8 24 0x528aa83897647424c24ca50be2fd33544254529571722fc568c107e2ac9f11a0deba8a88a52d44284f90d2ae4cc5552915622c5c96d2864d8978a1a822b4608851162652310916ab38b097b18c584b989b15e4f4ab8852f6b58d324e25a14a05321a5297227d3313d4242455d0810f24bc428c2266504590855d45055505f916938848ad3044749692f2ba244ba95517227c42865264264b51214a50b032c228fe4fc258ad16a508970ae2864a96d2122344f89b53c24c17f14d291555ac9f94125e2e44c90d26d17)
(br 95
(k 8 27 0x2e497851c9585d22c4bc9f88715a4742292d42c49da9554ae865272162474950752145753d10b15c255330aa916ac84847b2824cc6f0b1264132979472161dc518851021c4b514712a1643c9891464cc428810e21224c8c212a8489384c94f286244c693313f504b697151cac86f2564e49695d2ae4f44ac55ca184a8e254c9398f15140c9f8519a629e4285187b5055517b3224ccb094f3522145ca1616a25d1d09126456a5e2a20ee3e90b16a40c8e93f10626c4bc8721a28e598995d442c21c5322c25440c2b9222825185055515a28c8e8ea12a1b8518ee21c49cb3116146869566c86a53f17b0ea9794a1b215d5552f2122945750b2da1169097115f4ac4cd4d0754f529)
(k 8 33 0x1361362eca3aaa28eca8a3a824fc154d309b12a0e4ca8698bb1d45689927c598a38ca14d28e56ca093f27255cbb2942bc504d336426ca38d91324e42ccd35d457ca093f13634c5b52923411a4e44b93e2722a226c752ce1e48491712e18c0fa365551063f86c91a1b2228aa9824a42523894a5783f89b08a284b108b9b26982b68b94a2c4ad0969b25443b89b26415c3b8471060ae589460165751326c86b2bca192919426c4acb39592aa1e44885da9e2b4ab89922e2f2af9430992c4af11725c950954752f084aae212439712564fca38a3b169e886827cbb2944585f2ce2cd3300ca5788b27a49a524cc851390d907126c8495e5a84f8b51b293820c7122e2a26c88114222c3656d0c6176a18d306f26c1f59526625c1368b9470fe4cc4696215e5a83b89f3041c4a509749c28eaa95a1b25184689b24c2bc852ac6590b)))
(br 134
(br 139
(k 7 18 0x1c4608af859a6a2c43b8ad8469625395e28ec68ad8b1182938ba93525c0f66c94913516221ca0959234bb053d2716259af2096a56a5a6614727c3b94b10e634268612f260c60858a66b983f88359c2143d95609f2cc5d93614a564d30afa66254c7)
(br 87
(k 4 13 0x21c4686f29c4984727618c388b351c5d8b1)
(br 99
(k 7 29 0x27e2722e44c9494cc378832e625613e5c94951c1514cc969852ea2d49a9672aa11629d270c6859390e64ac41885a065f8a489332c296998aaa5aa1893ab22ac242a490e07542d3b1432565d84981e4a189916a50460a8e26ca710e13e5d8b92569182465d47b2ee6249c92d26a69cbf97b2e658cb585328615c319332cea394b12e504558bf2be4ed4f)
(br 93
(k 1 0 0x0)
(br 73
(k 1 0 0x0)
(br 145
(k 4 7 0x18253c5c94330a2d41dcd9)
(br 105
(k 3 4 0x58893a1699941)
(br 157
(k 6 24 0x2fe5ccc98b320c24e4c8722aca981ed274cc39824ebf9322d50312e132b588b25646c1b24288e32c18d4305a89549ca18aa1325182aaae50442d4f)
(k 8 26 0xab06087927ccb0ab2145c89912e15f2ac2c89913e6c8af9460f22642649f42c2f214a3652723a4849a94928627e998a71465c50b01e52724210a3392d26a1ac398bf94e54cd91871ec5188b31a4f8264d929256451d39099244b50d9059cd949ca487d14a4d48594e55849cd90f25242e4a726a28c42c538b527c28c28d0b40c658ea0a31553643a8bf94e50c5584f8ab4cc65a4e0a311611429a1626a3d9430a346c5593316a32d1d54429285a820911724e4b693218c3989399616a4d49ca662ac0ab5549c8b926693a8616d49c1e45aaaa5851d02d48326445851d0b18ca19530e62ad671331324b86593540cb11270d91270c69989b1465049f4ac27e2648d9b22662ac4c8f628d570a18b309f2a66c96f15f0f29995749c5185ad471564cca09775448d8166a388b37e57c53983146939031474d451d3329646ca19410a68597153cbf)))))))))
(br 158
(br 135
(k 8 28 0x23a08713e5f88304392a27c029810824744b8b12d4429b21d450cb909b5242c4a30b124627c7f09f2aa25ccb027cbf11c7904b8fe5085905a93e1b245966142364aaa522521666c8ae99649850c5983f34e26c1b89f2fc4b8672464742b8871262845a8b6a528582fc2cc9725e858b52be2bd090b51230b32d49f08592a32c8ea122ae2525a93616a3085a9b21665784d4b31642d48708716aa19762422ec9495b2a24ac658af81bcbb284458578bb50c2865d90e11532c9f075146b38b3865942caa4628622ca795b25625c2a883252428b388726c21cb51432a2aa857a6a0c3ace5748488e10656c590ee27c4d823a6a498a381fc8710614c7b2fc2a650d47256102424932aa1dcca95d2a21cc3394f1964d45a9660ba94b51c7b1766a42594911a4a45983d90e5744a50907b1cc4985d93e1475e4a496a28e17e518ce0b3af28e8b92b423a5996225219c8d91d126508a391b30450d2342ca7)
(br 99
(br 151
(k 6 21 0x1720c897b1425689f3164ad151062fe42cbb4249a899a921763784ac9510a5549a86f1e42d523272206176a18d326a11c5f9672924cc919962124982b2aa895272818b5136424b38772922e49a8bf53c42d29)
(k 8 24 0x1964987b17613c42c5f12b59c438a1a6614e5d460a4613f4ac771351594a45d90926c29cab09194e14e4687107932c4ad2912926c5d9090f613c1569f9771961bd432544ac50c7b2161c465a2a12a4ac29c23ace5045589fa161eca1894aaa4d429d15147216358858ee3f85384d49314258c39951136958d326614eb38ab282ab89a90b0ee9d8918a18bb4ad0304f8b19434fd0b09327e50c4da562564a4b50a750451ccb0cb4ec42d335fc26ab395525250caf0470b25b494943055a865d4bdaa65049c9552424ecaf935266a782468a9031231fd431034d4a88d31362126593320c11622a8495a4d43794b1094cc578b505c8a640ca70a72ac485492765649c9292ae53c16a29d474acbf))
(k 8 30 0x5face0af0e26c8792722e52b1560774ac5faaa2aa6989c9964a52f11b156458bb15329c29c5aa1617316a5fad625e11d4bc8314e55c4bc530b528c2fcab2e658c498bb1a6d78a996729628cb992916abc80f2859291b24e4ac9152ae4ac5a97ea18564d92cc035ace1729fa1625e9597e4e44fcb507932c4f83c8ea4a4244931822ec59a1221627c4acb38d699842494a8655c3b9492f227cb38a4a169d814651d0b179252aa97e1bc4f8b31962ec28e5f9351b254cb18b311632c5392d242b3a9e256504a7a4615a2544888594e3644bd550bf5d4ab8b526a2cc0d950d3f2fe4cc4fc858ce4d44689b1821ec9d89f1462ccab9732b625d1d2424ac16a9796248c4d54712626a21cbb196818a1)))
(br 139
(br 99
(k 6 12 0x11a509472124b4ba8af837887284a78a745412635a6a19d1ad27093115554a688a97f21c2393625e4d4498499361063d97614b28533)
(k 8 27 0x5fc3d8948509764d84a91a162b38338994d426a5b4bb5d42cc3d9b21591fc3d8552c64d42cc9b27611a4ca2a0d92ec9c8991722c626d5925222c7104d47125a4e4a48a716226a29c568fe43c849762644281f53516a6085dada0f66c8508a6a584184192697824c9f246bd8c19af16659c4b81ac710bb1b260c539661363d84d98222a97a6a09b24c430599263f8aa835a5e5d4a584318362cac9671b251d530b90f24e4948b51b22c4831471931621dcac92f4a46c96716357d7b09b48c4a42e4aca2a4bc1e47507b3641ec539621664d91a5788d9a72fe14cab84d0ca3641e4a50ac8f2159554b126422a4f9411c427c8508509b264b78a50ea4382aa35a2a9785288111a2144c86b1622cc1dc5892e4d52912f304d3054d2d2824e4a687733a29cc397511621c588c111a5988304753c3a84f8fe5bc3043f11543c2cd1b0f626d27))
(br 135
(k 8 23 0x5a829ccaaaa564a6897ab6484d90f24e45c9230a70b52fd290a496a1969a89b296234a192f454454488b90fe4c894ada26a0b14d4598cea2a5353b2be26ca18598fe59c5352714e0815252353c25c2525aa6a498276a19290995444d97e13ead8a32ae0aecb98b18359c1ed5f16748c2fc3b8fe28419cb30af12e2d42bc991464982a22196d48cb39a70ae5bcad8bf32a27ca709ca465dc9488a92e658579572ea61c4089719629c6c865962136908ad1465daba14e0cb6144c9c14a509)
(br 99
(k 8 25 0x48d292664ecc59632ea2aa438c5b6a0ea908d317e0ceb3824c24c7f5448e941292534379c114113e48d8b0932ec1fc7b16a10329d551852aa9485d90e2be29e42419d671224a8b90b552c99a2a1065f81ad152aa90814c84933454d30b90b9554b3a6aa382b2ae94916a2ec8e84a55942453a8e504b394b266a184a40de949551fcb088497624490a2a142ca8b914a1ac61c8a96a21249829424d094a4ca891322584a4850d091431c4bb12953c5c894a42ae83f90913e2d4bf0612862d567151504134424bb4742ed354bc22a5353328260c9f94329e4ed27)
(br 153
(k 5 14 0x1671472ce54c1e44c94e5f8a11660ce3188d07b1fc59c9712734ca18bb)
(br 132
(k 6 24 0x3c8578a32fc4083397215e4888d16a55c1ac931368a84397604c95ea88ee32c17e24d1525c0fe2ed51272504a48931824a49f4bc539631422ccb692d)
(br 145
(k 4 10 0xa8941162b3aba50c8e83ca9e2944e4bb)
(br 75
(k 6 23 0x871845a82e4528792422c52f08ea5e43869a822b29490311559cad97e17e22c9487f27c3647d05a94129a3d9460ea3785697632c27cb308324c538a1)
(k 8 27 0x4687f10a22c418731b24f9830f603649907f0631ecd295d24251a8e57c6989b028d1d2d4aeaae9788b14a2769f8b32ce10a0c62aa49c3188522a4b4a3364a088b0632c44d88315140c2957314f37ead881a7e0714fc23857136454b30a52826993e1474bc598d3116534aa9352da2952905254116a2cc4d86726a4541c8ad0fa1a60ca5a932588a510a2ba455292721e48712712751ca72fc5d8930a78a3aba2ba0ce55c498d32a64e555167644d905fa8ea08a8b3a17e438a386990e4183e8909635547716f07b10ea889b2fa4d5431470a9aa23b86b286564af89b2ae5d85455514a29e3f9772fa674bd88d0bb50c69a5207d53cb493b13658c498d9122564bb85f98750c358a1aba6741f56706757c5748715513621cd48a1aa22e4499320fa69a2a2860e26ca3a978b311629caf)))))))))))))
(br 88
(br 89
(br 111
(k 3 3 0x9f4ac2fd1f)
(br 107
(br 85
(k 4 9 0x9510621c4093d22633439915)
(k 8 26 0x5d87f0e61e4668a112e2442393d1a64644d8a388d24c298a32820c21324ac7d15d04724d4717554c2644f54746c4648692b63c51d031472fc2650f24e9a84a95a27625643a2a1132864f45051f236535472324a48a92721eb2821ca992d252b295529a16b1fc8d8b94d48a93320643c9391929ca788f8911021f43046525664c2397f0de1824a81b51f1221b24a89ca5a26a9991915f4fc2823fa4e23eb283e93216c4347906f40ccb09592929253c418812d64ec5d56521a465352aa4f42394619612b1f4d314e8a8658d344c5693e09f2326994f0f250c2485323619c9f90f0a3334488bf0872ec948a7266528af832a3e2b69a8595534645753f21e2262954d11f1325954f05913224c60afe23e4b49514f29a604a096d2b65e4b09591b21e4488a52ca868a38a7a3eaa82be56a3e14a8c97626a434698792aaa4847c6721e4b4a38bb37627cafa5626a0de6997227e2651b0bb13621c4689f45517))
(br 95
(k 8 29 0x1272761f4992921cc3789d27a44cc68bb2fe4ac4ad550631321946727c23c950fe22c0fc9d87f09a22c2e87d3040631e43ea6a2040c69a88b2aa2546090e2728d87f51c28e9a89f29ea986091d0ba0671369a922182a38730fe22c1744a88e182439132ac0c627c9510e568a78192821048e93d12254c23d332ae46c0fa8f8fe26d1509f2322a6938a9a8e878868b5a6a06743c4a98b27ab3811d265754d49989f2ba4b44e92e0fa43c298ca21a1fd7f11d1bc25c6997f0fe22c6090e63453c9f821c3c932484ac94947c2391327aa38a39760de50449c7d132aa84a88b2b44ed1542c49c4f8bb07e21ca5)
(br 135
(k 7 19 0x464304930958fa19a5389e98226a24e8c8af8fe2324c92b12b5dcaba9e26c2655327c4f44a54f2f25543e88b24226a8c91d09f574488d942c21cbb0a325c25419c4792b2aa59d3528e8b8668a32e425247847a3e474aa95328e2ec958a329429e8f8a710e45d15)
(br 93
(k 5 28 0x8f4643688109a63cafab624c9993908f47cc282528e21ccd2562546ca2e4544690b15a184658a5)
(br 101
(k 7 21 0xb594126656c8a95527c9494f0265352ca4cc0ca4a4d3296af8a11294f418c9506321c9f15a8f84391a12b1824faa650c47c9a86f2524aca794327622d190ad44c8d90306300b14eaf90323644ca187f11a4784d4a394d27ca795f09f54c29c6f2864f48d9032264cd3f)
(br 74
(k 4 14 0x4989f1362042589923a2343e90b0c623c9d887)
(br 138
(k 6 21 0x6f0ad2649496b34c5588d0fe55c8d9532925844d89329e50c8588715f034c7d0d211c9488113a2446727c8d87f28655c498a329e9588f)
(k 8 28 0x1e50d2524e49e94322626c499192c62644691d05383f91945c328990c62ac51982069292334c121c4d84109a07f3047d0ab22c4688f9190f24f43793a9a89106f25c16728e1328fa6a8b86327a47451c338cd80fc65264319612924342089b2d6465350995fc9e9132a64f81951f28c23e53a1613247d3b0992acd30b1a6a1170454644888127c8191b14e23407e13e3c8a711a134498ab04d2453513561429d751369c88331a5fccd28613945d130a74f41951d2164781a80fe668a70da104a392b0d4b0a2e23e328329461f4d9047c27c4e89145c5199a50c9ea6a24ca990b28e34c47c8c932634bf84ca565c844c8f23e14c499430a71721f43c8814644690b2a651c9587f1a65286680b234d1f11a5344591b1b24b443a2e3048caca56845ca78831144b85315621c07d1fc5289112e9a86a58485813247d174ac5590b135434bf93f34c42d4305323c4d93d15a44d55)))))))))
(br 79
(br 101
(br 154
(br 111
(k 2 2 0x9c929)
(br 135
(k 6 29 0x18c4a88b3226ccae83eace5543597b106a385729a29e9d9a324e264b08bf2e626ca592b13b2d6838afa064bc8c8a7)
(br 143
(k 7 24 0x2669d8274632c61fc839911064cc5a4550d62c62fc99836a76ae8fa29ec4853d3b69c20c69a4e07b484a70d72ba978b18a713f1763e8aea660bc4e8ea0c61d4d909cb1665424ca095d1126742a8af0f45389ca6669cb48d904e304348998fe29257c9996927269cd322c2c63785b13a34c338a746420e5741b9a7066238551b24f4449190b62fc5390e14614e6988704aca351c7f0da2248c8b18d314eae9331b24c81aeb195b19a9091913264529)
(k 8 27 0x62d2751c4ccd731223cb59550afa8e9c89390e10d5aca7a7621ab2899aba58c4e45552b2c64ecae8b1a9e24ea58a392b4cc57d4914b21a57caab02a88a395e2aa6fc51d8f47454449d394fc59caf853d0721a4fcaf8bf12654c435391a658d472ba32299a5a17541cbb01fa4e40c434991166c86b83ea0e36435c5395334e13aa791d2c62fd674542aaa3a4210e256a4a7a2424cc4988310e4f4668d335e29c4c9512de4fc5f86b29258cd694b11e4acaea521ae454998c5949206a393d27227a6c857c7d20653c669335752f06ba664ac41d3f2b62fc9d883a1a23d19))))
(br 138
(k 7 24 0x11f28235d3b2b258cae86f2c25543f96b23a29ca992321e4bca789b252252069b2a112a88fa2d2458698d25644896d14929648c6c86f2a64f4ac9290ce22aba2fc47ca721e49c53c919be47499a560a9a4e90a0e11f1fc538979a64cc9490f20e26c99)
(br 144
(k 7 26 0x12a12a2a6254a7116be94f0af93d25a6242c8ad53c5d05d37c5f41a68f9272264e49fabe0baa792f1be1f94126624e175ad07d04f48f9a624c6b9072962546c90f0c6116a783e95e29e9786f15555266504254df19a228439274741a6b59632a63646fa9a4ec11465)
(br 74
(k 6 15 0x4384c93628e264364a72063f8a7929266b68538994341d44ca4e10e3483647f1f465437818c2f57c9109b2ec4ac5552727453d3b053aa24f4df)
(br 170
(k 7 18 0x5249f81ae9593d13b47d3f12b4b4339392d654cd30978aa4755107f4341531d4d729a4748686726c22627e8fa8e5449788313a4ec2fd0d10d364519ad2529383fa1e272226ae9be09f9515042a8ea4ecd69491535acb68a725253d07)
(k 8 23 0xa68a695127a21c5da565e4a08534d7164b589eaa627e9d835d3f20697897a0e27241c4c8814b422d1d13f15d4ac83a1a1a64bcbf0b3a1a21aad843a569384b5532464ec8792f14f4aca495b1768c86144fc3fa562255d29e1328c88720e2329e84399529c93a3e24e1d44c86312726c378bb2c60fe22832a3a1ae8995d14722c49d1f0a4a4e698869330991ae8994f04ca8e9384ca5220e2269693317e29c26c9ea4620e37883a522464f52f1d458c83a1e24e22656ca094f2663aa3e9f89694946426435c8c9231d41d54709186d1d52703aa4e4f48c9510b65b5330568fe128a090e0870ea8690f2b653c9e899a32264a71190d949c464a71073344e5892f619ab688a81aca2564f4df))))))
(br 111
(k 1 0 0x0)
(br 95
(br 129
(k 8 20 0xaba6652ca989395341cb5886afe296ad819d5f2b6898b68a728252c4b8b52268e899a9227e5d84d53325a2d53d16b1075fcae91d12e264a795709b44d2f12f43c4e4a490d21e3645d92127a4749794f4ec4ec9e8bb25e1763393314e9588395a1ae2da839270951541cc5583e87e26c35c6311611d4cd2710e4789709529c4cc53c9997721a3786b14e22629c7d10e2beae8ce26a5350f12b2be0e4990952b42443394a8c80720ad0d14abf95b15a14e9e8bb25e21d0b)
(br 105
(k 7 26 0x6c1ae9aa562663192d23212b49c8f94952c4d43304ca56a993b11f04c22c4712f4fc51d0b2d6256bf88f92f1ec16c4394d2a62756508b4842d65045389d4d50d06f11f1ec5507b12f4fc6b9210ca11494a7a1471ec9f88f932898398959165683d94a0394acd293d2164a515)
(br 137
(k 8 24 0x5a89593f2529389484615549c40a9a24251c608651324cccc93d1021f84da5e4744fd5d06965c49c8fb1213249c90aa60692d44a95d2824b50d08fa4e51c438ad07e5285548f28e4a44c8952a62423d95d15a2821885a9824744fcbb0b525d0b14d12a4e49e86f2ba47ca390d5b40c45290d1ae25c1182d43f25e3052712aa88ab89fa8e12a43496a4e12a559290954841ec254991823a84aada16a528d716c54ca79332be09b2650d2ba5ec94aca1320994fc6b96a4a45597d12b654b590b11659519)
(br 65
(k 7 29 0x9389a8f22753328e0692d44cc26443a3e41c8a94d25a1d455a6a1bc1e4a709925c948a38c64650b1474bc25a868a51561f44eb260ab47d5d0e622c4d4979550e664cae9362669e885a1e13a908ad1070c6464ab87311626c4390f24e9f92b)
(br 153
(k 8 23 0x2ac09d4d51f28e2a8d727e0a394d4d45541c0f68381f9824d847c9695d1164846b93d1553b0d70e69489a84a8471ae49c458bc9366089d0f68c88681cc3587912e2ec5513a51d3522a11c2d49b2ca4ac3907b27e25a90a5e24e0ca868a6a0e1ecae92923c0e4ad1072524c90b1470c116a474655152b2294465351075350b14755c9495b14753c1552b04da1a42c8cabe08f304d712b1ae9e84c92114a4f49689d29e57c6b93510d26c6095d15a20e9faa620e484939194bc4312710721653c4348388ecf883a8e4fc9795d18b47c0ce93a5620e3653d0d92ba1c84586e1ac2b88392f23247c9e8ab274484ad1ae13a28e9593d07211e5a8a3a165745685512a6083587b15a154528950e62d49e92125c19ca392b2be4fc2d83f2ba53c8f86b13a3045a8972ec63)
(k 8 25 0xea2c895122538b51ae0fc5d95b2964a42d53b08b1ac2e8ad21a43c3e895864cb58c641c378a71ecd297914742c1cd2107927422d3d12b1325681ac978f6248459362320631ecb797f4acad83f28e2ac18c5691916a8384913642c5510714f28e3d893a162445d89d2fe8684ac7b12e6fc5d831a7a6944081fa1a116568ba25e2d48c93d14e5cca797f4fc2d5570b50f6132224238d20e64d90d10f16c2d55721612b18c4d90b0821545a87e25653982a982568f99705529c8a9650864a4ada4e5748783e91f11629c87a6a434670458aa2d48f))))))
(br 105
(k 8 31 0x8314e4a40d4d704a23e14e23e41a565ac8592708326c114250ce4c8412c223e9e87b11f0a73348c96127a4ac2089d23a2443e8ca031a6a6694625e19489008b19d3529c52c991228f96b03f35c1a4890d71ec4d4338be1ae97827e8f8b9a6626a8c866a52609791228b829c4193d23a2451f159465650cd28c2565ad351023e82d92b26c9088fa1a3a89fa26146528a10d7035d1714e52455c8ba3eb295b07224ccd112284a98b2a324849595a0539122644e88323a95819c538831a4ac8ad12b474750454344daaa0339120a38ea42c918b60ec2184b1561cc4386b9022565681729c17c7b0ca9129788ca4e10237829d1f2569e84487f44c29c6512713545cba9412f248c899366088b12b2943e8a115457915)
(br 107
(br 102
(br 86
(k 4 12 0x24e47d175949e89913d26ca88550794ac90919)
(k 8 30 0x21c14e3c88f4348f9070c614d40c558731063049493b25e47c899070c64cc2e93f0a725a4ec979071b21751909394e8b83f9320aa5249b15d0d23e8811170c614e3995b20e5944190d226478ea0fe5444ac792ca4bc45d071471748e92d1470b62450d23e4fc998972942ac4184718223c8194609918c3f8a10fa4ac9e8551144345343a8971511546c8691231ec9486d464a389f86d2ea93893aca10d4651d23e0750a46c8390d21b4488814f426c4c88110e49c4b85b14295816c43127154491190da2e8a32d41fc4da4209b0558fa4c96127a2e5630de15440896a661cc4985b14e3044a48f03f11e838971071024184cc8349c45c7f13f0ab4cc909630b64ac3d82d92651c9e91f24e25c4183f946b981cd5114623c9f91725a58c25a99a3248429c479214f414e3a982818ae90320e0e42a87f2ca1644985a8d64f4a084d8de0de5c8b1a6625c538c154d35))
(br 75
(k 2 3 0x15e4b499)
(br 86
(k 5 14 0x12704145cc10aa16ca893b1364648a89907f364528ab)
(br 96
(k 8 23 0x4d4a70d61cc318aa5649d83d06648c4186f0890730f61a49583529c20c6f0a9a324ac898632668e8a30a71ac228ea0a40ea4494d1740ea419321020924d4832d403d154518890f220c7523c07349d692f24e44c96d16a5444d5192b228c650af0fe1b44387b04729c1a9270ba0a42283f8ca28c2d893072154411031354cc5552935264c5a82d8b55442d52326c136114410b64d41153910222e4749491325e1148916a31e5e49d887014b688b9072564ec9186f1171641bd3910e4745502f26495)
(k 7 25 0x24e19722a2bca4abea3820617b1e4853522658c4d51f23225e1cc41a7e2ae454368f204728c8c83d09231e9397912619926a3e9550924543d8750da3f89a9635040c4730f2a88918189324fc8188ca4e44c8a86d0dc9e8519153641b2b28911674d497857a0e2428a8a545c2e63e9132564f4398aa16c2948a849a6a0f6938631bc0726c9150d91548f119011d5127a4543a94128d3527e45c2a8d91144d49395114a2653305b06d364a7)))))
(br 102
(br 50
(k 1 0 0x0)
(br 82
(k 1 1 0x107)
(k 8 36 0x4d44d493858c8f08f53c6090d0b2634c285f14e26a3d9752725e46ca328b853cbb132474a890d40cb090b28e11e878868822b64cd2f14211e9e86b10609c8aa2ec4390321e9a899a4e42c2ac7f07b11e3182aaa620616a07d23d352ec2acb90de29c23c8b24e1fc4cc630b554c750672ea54c9b1032663581b47b20c29cc11470fe28e3a89b2fe25c990b558c50a0e0a6a328b90d24e4f51307302a855a461223196d21e4786b11724c4ba3247423d3d2261824182d5192645086085529c25c264a742c13a9a8fe1069385388248426451c5da6a28447a0e8f8ad03fa3e074b688f24e5842e45693510629cb186b072838238bb24617621c208a70da4a4b3a2e1ac3c9362841d50f5941630734cc5cd034d4919412265948f14222844c6710f21a2e46c93d2a216c3c89310225c3f8a11ed2b08f91e2ec85897a961b28692d2a611e9092311940c40c5597223e3585aa1e10e959132ca08a3f88fa4e2b4a3)))
(br 83
(k 6 22 0x8ea3e2aa8391702d8838871541294d06a6082a96a54c4d90b5cc26c26cb52a2554a390b2a6b180468c9472722b4b688923a4b49e89b3052314218223c56a064842050d0fa2548a891)
(k 8 26 0x830470be3a83a9124742a88388a6091514a1945685597209313518d1f2461949e86ca062aa838871325448f0ad1825184b91743c508478519170fe43c471f417c3ea561720b918c338ea22420c650b91548a8a51172544c87d176284af02a8952ae1042d8970da2949588b91f20e3ea321745182a98220c4c8630ca2bc5096a0ea0c64a88926628c3e91717208704aa328b8972e651c8387f2ec448f61824c8a115a1b2478d622e20e5594d2da4342ed550d289808f48422899a1a839762b41568384591f51c2a8450ca2b44a98226a4c86c86e05f2ec41c3191e3386084756c265130d943c4b86b42c40c0aa44d5523a5049989916a204554ab21a608a109983f0ba48c899172ec8f15a0de5c88726c10e5e4a698245cb091923a0be2a89108123a5549a90b1124842d8910ba4789a93a1325689a91326c5087d12a45527))))))))
(br 129
(br 74
(k 8 26 0x2d44d53d0f6544878d91321962b48f14741c1f54f0994644646ca4612f0f66583e90e3f844c9590727a6586923216cab87313a1ec6c8de0f62646c86f20e6549b2b604b48751ccb22c2bc8384c91327a6b87f24c23c4da662469389703196d1221fca88ad21e35c5d8ab92b1f48724e16a8c94f26656c4597e13f3048395729e2d44748ca1e654464608ea2fc9394e09b176439270d226443c9725e1bcab8d92c651c4987b42c0ce2eca9a7e2ce8589d2424bc539130a721c468b520e26c4c8af0f658c4b9472ac0f66b85b4abab64cc5a89d1162850721e3644b8a724e2ad17)
(br 49
(k 8 33 0xde6b88f0cb0a885d8b9434bd98927a18457d4934a43c93a4629e2651922650cd732a41c15e6589b19a36493a5e3a85791615e334ab0b39272ca26c4651d1b23a86b0ae4ec4e90f1764ac6b97e28e8b84847524ead8930838de35c35c9917e43c8703397e8584e4ab23a2466b86b97651c498450f699835c752662ac3792e21e0af41d3912258c8e849caeaa29591928610e9e8959963342fcd92b630e8586588692f2bd470870bf364970bb45c2763e86f15e2e44191711e4645053d0a33643053309325c24ccd1172664d85d9962fcd74d441c24c0f648c7d0ad4cc1fc5088389e8b8a095e5d8a8a1e6b849a262fc42c8f1071bc1bc99850a2e43c979133344594a12f15e9e94f13f15e5dcb383721a6249597b2de43d2310f42c4649c93529253cb292b49c4bd3322656c2bd471260aa1ecbb05fa164b8ab0bb45cb5)
(br 82
(k 5 14 0x9d87d35cad93311e25c21cbf04ba328585d8d928e25d1714e24c5c8af)
(br 54
(k 7 19 0x6095621a6694725613d1474b4870aa4ec8b893087096a1aa3a6a10e6c94f1728384ca1e266304569572564fc438b293f45c32c9906f1541ec3f07f11aa388b8cb17253c8c8839369a85a8cb2568784393528c2429a8a11324fc264874ec26621e60a6a26a5389924cd713522e1bc97)
(br 139
(k 6 16 0x484d710e3649c92f41c21d2d2ba49c5c89714e14f2ecad93915a59c8788719a2e4538608d913653cab46457865)
(k 8 26 0xd718211e26c25d4f2169a88b2044d4650d70d71369a99a4cc4d4a724e05535c5189d12626c938a71825a89911919a5598509a91621a9394313f2d44b84d5192b256ca494f24249d0f0ab21ea984788b2a24ccad93d29e9d8538ab5fc55c8797611e4cd3906b1364c92b1ae2b4bf06093529e9e94715a28c669274bc8985d89e88b0814d42ad3309e5f8ad0b528cc286512e29c24cd70f617621c5592f14ea386bab625e22cd908f11635ccd41c1d423a0ad4746c94f22c7513a2ecab04a2d4b184528e16341c9799a14e3d85d92e48c2ed0f0bf1826b85d92624624e668cab284649a92707e15c3d90b12e51cab11a0ad1d4cd2c64ac4d8a308a24c879720832344d95e0bb1fc458830ce2344798516a4fc518a72866545793520e08b1fc4d92714b30e48c6b94e2ec35c4f09b4bc35c8f0b52fc51c9792120e49cd915e4383292f1231d47b10f264cb))))))
(br 74
(br 101
(br 149
(k 8 30 0x2b8312a38c668c908b51369190f08e93d1bc5b42c89094707d6ec6f31e1ec1bd870d193661c8e96a9184db2a2464c9ae0219ae5799513a59c9a8994ec15c7314720c2ec4c89d2fc0af4bc4e9530ae48ca38c617e9f82b8e62ec8985914213f25e4748cb0e59c9484f50c1546f0a493914254494aba4fc918992263e85d9360bb3024eca98610ea154ca96d28e1cc4886f5749a9ae2c252444919136564488731fc4690e28e15e059246224af2524d41983f8a6274b3963232ae8ad0e6276339951068f94f21e23e3d95322c21c449192726f816f2325a97e52c9f87f13257cb999522643a4e1870c296d35a4e4229b513250c5aa3e43d5d23a4b44a51513937d230e654c9393532a554a702ec538d921e19cd727622d5d23e2345a91913a21eb192627658c5788322649c6b9470ea18c3f88d13283933)
(k 8 41 0xbf27a4fc6b8a704780d23e8292fc298912ce4746b96311522c9e9a90a891b47cc1a9223c47d3f04f2243994b2c2438c623449824c8729d35017e45a86438fe53c9986ba4611248c9d9be10e16a4ccb184f11a498a741c21c9b08712648c6faa610e10e838d713937c4d8ea09c95e1cc6c9bb0da3185326658c2bd0713653c9911f14750d270c189aa7649cca9792ba438531ae276a988d2c624c49c5aa0e20e9991b0938feb980a6d399530647caf9432661d54729c27eb093316a50d2309324e5bcad94b2864d4b18bb2aa4e45f87b20e4da1a15124641d1f236246939952ba4cc56823a4d4ad9514349e92d30646c9988f4ed6313b24e41cae8f613a4994f1be43d1909097e17e9f96711a4646b93313623c838d292148ca78df44c4d43988302bd634d49d8732a6318a88bf50c8d93324e26c47883a7a17e4f567126292878939332f2574a49434fc4cd1924644d2f))
(br 95
(br 134
(k 7 21 0x14314708b0b549c63063266a995714e0ac47d2b0b535c8d8f62668384b4998b62e82d93222641c9b13a1140c62ec8c8732563d8972362745790714e0c60d23388f1365a90e08644c22c991fc2764fd4317341c19c655474cc18c3d92e2f659c9fa4e1272444e83a8fe25c5daa603a8910ce29983554528bb0c64389388f8f650c9fa3a27e49d1304d5275544b9072661334651d23d0b02ed0b21c118570e657c21c7b27618c464af30226cc1)
(br 149
(k 7 25 0x44c44d2f0ba91f2a246c9f88b06351c5787f21c30aba1162285d07b1bc26c93a0e10f22cad09783da8e4388b23e20cb995330401bd471ec4d96716c4b9574bcaf92715a22d4f02863491531e2041186f12e364a38c65cc899272d42387f15a53d8711310e4e83e88b4842a65552f37c53933)
(br 154
(k 8 24 0xfe08743d4308f0f6554a48b392f2aaa1a16286ab8878e6272998df07313b21c61caa8af18c20d3f3364bc4ed331432ec5591d2a256c21c5750b22a66c5a50f04664c39ace106aba3e16b4cca709909950c2a93335c2922769ca3e55ca78319ae2ec6f93f57c4cc55a4e2760735ac9d89d90e2aea190b47c3a87f2522642185588727235c3d93f11641949136b9860d1f2c25248d8608609871322bc528c655c4e92d08b46cb3a860fe938df266a3843d430fa29c3795b27e4ccb388d9ae57c4c8ab0a649c6faa6133316a395516a21c2d6a392f10e26c5d96727ea18aa91e4644cc630e60631ed0f14354c1eca70692426b8af06325e608a39324e507)
(k 7 20 0x2869e92925a1bc898d714341c9c8a70e610742d3310f54c2868f90b15f51c998a3a2a9383d93624e0fa85a760a191642c7b2a669c41873136184378a720e2bc4490e19544cdf0448188b20f4969161d43291529e4ec4082ed5f2ee35c2b8970fe54c9da662fa3089114a5684553329e54d2f))))
(br 111
(k 1 0 0x0)
(br 147
(k 1 1 0x117)
(br 133
(k 5 22 0x2f6839772ba5249793523cb39530c626c4894710e1bc4b88b23a2b44c90f)
(br 85
(k 5 12 0xf620e99883a2e44c2f86b91e4f44483990713a54c4988324644cb523214c23caf)
(k 8 23 0x4ac2465a912264b59790894342493322e29e2aa6255d0aa60446889a3210eb692d04389947c458b53028690721e1362b28c91b07d4351714716a9e895a3a0831f445d812da1ac23c20c7d16a6043f89b3a24988f963474155a511723a24a6a5782bc9a84988723223c8696b29e56459092224c11b212b4cd0704d4c135cab8912da3643591311915c8a86b8af2961822384688f364364898fe2750707526c23ca145c26c23c239ae5a8a7856d173050f2ec15f35d1728e50c9f83f91e43c4d4531224ad21047a2e4b81b23f88718216ca493b2ec2c86b91a43ca195113a46411e8b92e22c4c95a016c2f11a5d9ae1a46c91323225e83829e5d98723ea18831b202f2ec2d91b1b246483a6a176868932d4998970a61fc37835c35c7f17910e8c88391a2848786b9825d89b0de46d17132274458f610f06b24d3524614721ca192335c16735c87a6a22c8ca2e2462b28b936112464339072668681f49b264a7)))))))
(br 69
(br 111
(k 5 21 0x47c48cce8a331659c1f4448c61acaa9391231bc4d8994ac4989721608f0fa59cb19391d5132322e452917)
(br 82
(k 6 23 0x34c8b94329c22e5685310642caa91d47c9492727618c8985d0de07b14e54ca195523a4ecb786b34c5692e26c4394f14643c478b5)
(br 139
(k 7 26 0x13925cb92428f9750fa4fc948a10ba244438ad0fe14e14e23c47c25d074d414e47922284cd2b619a5683a90e20cab11f5542668388f047c9994d25a69819d63464ab1072a61f91b0f61bc938ea18c4692b3041323042e89134c3d8ad24c1d48388fa32224af066a6a24c3e8872ea0f6539b21a633460a26156232538552d414e9995516a4d82566982acd347c3f89d2e43795b29e49c4d85d1071ec478874543050f)
(br 134
(k 8 25 0x20e13a5d4bf2de56c6c8cd2c64ac07f132938a722641cbf2c620e6984792e20e6c88d1d40ce1ec4b9560f63c81e4750be9385f9b210e6088d22658d471462aa2289b1472aa23a0d36fc31a6a04c8ea23d271362744749714e0751ec4d8d326623d0714c49ca39532264649984557c3783387b21c474c12fc474cd10758c50a1605ca8e4cc8f91d20e1748c97e334468d92c628c4d8d359407a8f89a93b2fc4d95e2164985386c8870c61366093904712c42d1908726418c3986b0be0e84d8de5f8931460f651caf0a7334b503f9191320bf23a58d3518c6990e2341f4af10728c4ac931612562fc3394e2844d88311e6585a832c958ea34c6094e36523)
(br 145
(k 5 16 0x5a81fc8e89922a4390f32c4d9410ce3352b17244cb28d3)
(br 159
(k 7 27 0x14734c23c8e821647ca09471543792b48421651d4127a69496a2634cc18a78472d24e43986111234d531414d5552ea574bf0ba04e4874d44d4671064744d94324e44c95a4223c3a996216878484cb2bc14741c8e89b4d46989333434cc11322d42565f88d21641c5593511e9d965)
(br 135
(k 5 23 0x990e625c509071269d88f2b61fc2fd472be58c5388d0cb2bc50cc10de42c2fcb910626c21ca3)
(br 167
(k 6 30 0x1d42ac2aa2b25695625c4e891155654a48ea03da8ea1a2a4cd1f2a65349d89daea14742d7f2fc6686f15e28c9589b484335072ca2d4608cb)
(k 8 33 0x364a730a21d350af95b28e9a97e8f869a922b48e91303a95628651c2b43a96d0fa5dc4b8a72ce56c0af94750c552ac531060a61ec5388310e8583d9a68f8286858ea2297e26c5188f99615657865926aa8a380924ec448672be1cc53a861e4999a933623d1f2fc498d323a26c85a2a27a6680c6658568b50865f97312e2aa8987321c498b91b23344d85391534c99a5626a8c8a381ec538cb2be454874ac9991954c03997b564249611432248994d27a4a427a449a71062b50b0ad2f61a851c1ed7b15e1a4ca87d06aaa90e0a75553925690850444a424f4a8895a8ea482b5211142ad330a3855a720d48aa421144849d2669a9650ba2d4bf1462642425e4d32725444c8b50ea658438bf4ec4ac568892662be5390b2762ac5792615307b2f6a388f0da58c958ad11a26c51a4214e2be56995146699651324ecb9095a8e6683189330507)))))))))
(br 87
(k 1 0 0x0)
(br 111
(k 1 0 0x0)
(br 138
(k 7 23 0x20e1872ea58d0713649c8d95128648cd72a61269584e8de03389311e8b92d2a25d9672a64aca19232161845d06317e2244685512626c3289d0bf23c7b0ad34c45d0f07b29c41c42d6d0d21753d02c94f45c5393d1a626cc89b21ae518b5)
(br 144
(k 7 23 0x4523c2aa522442fcd91361e4448a311d19a17641cd912212e44cbf0594cc1225d8ba20e958ea1a92ec668f617e6985fa920f25086b85d8bf1ec35c8f06134c3e841cbb0aa1142991212e4d88390e0f69183ea1e1765184d8225072ed1715d364a507b29c2fcad0a50d94d4a49170bf34c5385395a2249185d12628c6506bace20ead8a70f6112a190f29e14e9e8790a7364cb204aa8b9)
(br 158
(k 1 0 0x0)
(br 135
(k 4 9 0x4a4959ae26a4d92324e59ca38a7)
(br 170
(k 5 13 0xc121c2aca71222844d816a438a74d493048a6a26d170ab14e3a828c992e44d49708b94e6990b)
(br 134
(br 64
(k 8 32 0x3184b91e5a92d0e6224538bb27e1fc2fc87136284918931561b44689d1491742fc25620ca72d4c10c111458d170650ba4ec4689d1562444b9a617eb285f8b51d42accd0938bb14347cb996322628e3a8d314248c48d6521c4689b0bf1ec4789332c48c959191362d44494f0f642ca994623e25a465350224b52ed7514729c21d652a645c21c8b99a1966985d8bf2ac938564754ad070858d3232534ae88d0fe2747b1421d49f88711e26c919171460ce1ac4799a528938938a4a2e182538c0abe9a95d16515626aa488714e5b551053a92c88524489331123aaf226a694609813b26e4a8832af2a683a86f1b23c88b92b08a1a43e8baa6a8c89a8998ea8e8a792322e29ca50d925649c5f8cd27645d590528fe544468590cd4d54112b09726649c8d8a50cb28d190cd11c3488c94e22419cbf13345c28cc12d4d7)
(k 8 30 0xa302d5192161ac3391304a448630f21fc35ca311734cc10ba1ec29c9913a234488538670f6114898790ba18c4689d0d424c6b84396a1ec4d46b94e244d29961ae2ac3184111a27442c5a946224751420c12d435d1b0d6364518919961ae8b8d326c29c43961232146558a3a0e0ea8b89d0ab304104931422256513913251c958a31ae114898831122849709a9322344489b1b21fc8587913a156518959a61a635d072e410c4d89322e1fc43821a6a10e3c8a7a5a10e9f8519070a62ac4988baca114a185f11a1bc3f8a119c3350b13a1ae6097609dada6b89d1b25648e89112606311a2745aa8e10e29c6992610e41891a4e1264d843a7665849a2e25c124244791b24ac8c9412724ec8e99a42c65))
(k 7 28 0x499ae14e4192b29a604b295924e18c4d88d19a44c1266ba0e1e426c3d91b1563f8a113a15648815683a6a27450847aba0ea8989b25655c3d94b2ec5642eccd4b42ec5a92e2262d48389724e17c358a7364304651632665cca992328e44c9595729646c968972ba49c3989b0bb1eca51070ce10621c4992b29c29c7f0920be4d8608ba2343d89d1221ae244ab2262845289734c2ec4481e4bb12641c968ab11a34c35c65594ad))))))))))))))
(br 111
(k 5 21 0x10d2fc298830ce4d43e94a1c44d86d1024f431c99093284aa95b11e27c5a8b9)
(br 131
(br 99
(k 8 23 0x26a0592861ec3688d23e454aaae22544094e294294bc91219a224b51710a512a4f4a70c61c45f8992a622c2e8b5091334750753040baaa9a60a522c2549909f334c68c116a89844c8caca0ca92ab892114244825a3a89b112284b6919122b29321a609ca50a50592544b4856144640b2ac8eac684495f13e4bca189693229d1512d312564a993d24e4bcca89b0ba44d551192d4ad1490751132b49e86f13e2d48912113e2924849d93d55446856ab217e5390d5fcc68525552b2349691550ea27c990bfa2618cc150428444c2e9222aa4c8b512a3049305aa861026682a92214e9683d8448a750ca506714e508b68862664842b4bf2762a2a083fa2610c5a89f5cc2d4930955d4bb)
(br 105
(k 2 2 0x29cb9)
(br 102
(k 8 22 0x9a8fa284bb1163221cc9785d1821dcb3a660952849a98708b59c8f93e11f51c428a50c21dc4596d12213e5393213324254c239430fa3a8a55e448427c952a25d4b284aa264a49391f05f51c9784f8de20429c7714aa782449f08b1329f96a24e1729092e13e14e4d4c114a1025f8911fc17e4cd472e21c4a79791350912ec4ba322842a29a97f27e2a2b28712e41435952d2ea53c9d91f2fa42927242132528a38bb102608bf96a86890b1a0b2116b2871122264308a112a294ad)
(k 8 27 0x2661f48684e92a1fc308a712110a2543483a9124584355517644c268852442e825491176528a489213a8c84e84a9769484e848b2e4c8ba9825f8a10869152661745696510a5f8bb14a5c86d133038ad227c4a9290ba4643d88a89126422cb90a35d4625871825c4bf12618227caa94e26628e5bc3f97b18cbb4d4504c184357f1531064ed4715a1064584aae20fa8991f113554255830ad50cbf2ae045a665f95910d50c939830da2845c89f0e624ca74fc13e2ec8aae215a90955122284528951264782e93f53c21c518a72d44b877))))
(br 99
(br 143
(k 8 23 0x2245648c9291123883a8bf2b2464488cd0a1a8e4a8b30be4c89f0930a8a8e4a499284334438910aa1fc0ac574535544282994a28222d1315705c5042e8990fc4fca095d19c594390994645995a17e1744a91d14a3d82f8b317e4d4c105f94a2344b8cd2ec15d2b43b973334448aea8215a90856a7a12a3d9290952041324292912a524a109924227866a6a19a9385697e304a70bb01f8ad1549a93b10a12a9f8ee07e4586308b24c4f4910bb1263384c9661666084492926a5248c8ad50c21c7b13e1025396a2e21d4529af16352c62d6715155c9a8431a63044f89124297824d5909501d50428456aaa27a4ed295745756523a2cc538438f61220a550c59aba5f84bc7b1665b43393d5244ecb191d5d429cc113f09318344c59a7a5d49796a0ad5448e8c15c509)
(br 137
(k 8 27 0x15d1430ad58cba89ea8e5552f0be27c2cc4889f1bc504a1b1e28e25ea186f2524f4baae225a4297309f52c2950d2a648427a3b91618f4cc4597330652c9492d2a62a643444a825f8ae9212964a4a8ade29a50c3a9852ea5c45995542425e99897a122cca9aae10a434c11411820d43a86119a464ae84d94107551c334912642346095d1422a8b39192861647107527c4b490aaa05f1645088914a0d4599192b42b2aa9652e230509025aaa9322cc2246f55c4288b122334954fc4342555509b474a38b315a27c9496a1095549197532a1434fc5095a27c1b8528de2326683b96a2aab885653f4842250d2ec4cc14a4caaa0994bc9f10d2d527)
(k 8 29 0x12a15550d3f1664645692909f8fe25c378952aa2853d13d2324a4aa89a96645821aa38ad50c5085322419c931412ec0de51d7f04109933419a9e95a27a26547206a1824c8517e48c2a88d292464408bb252484aa9150fc4649e8992cc4a4909a71325082c8530ea6086092364c2fc2953319a3d94e2ce4f8a18a1a66b785c42fcad1761dd8b2ea2949a9152ba4ecb18a128e17ea09554bc053a32668ad4fc50d3d1121324d85d13d50429c4f0ee21c4f9292965bc97aae0de1664d92925e5a8c291d2521dcbd9532ae17e2843ba7e52459a12099a8ebfa4e045a1a2b4264938fe4545e55f2460bf2954151cb185f9765742fd092ae24e4f89b16a5bd73)))
(br 75
(k 4 12 0x14e2eccd22617c295211a614a5694911e4251f)
(br 93
(k 6 20 0x47c9085c83893a54c9684fa7e2825684f8aa13e6085f9b2a388683e93e2b48709a9823683b8a755c28e8f8d92ae4a93321229e5fc9795f2e681821cd92d447915)
(br 95
(br 138
(k 1 0 0x0)
(br 140
(k 6 16 0x15a29c47c4fc53ace2ccad9532965bd1d11d1dcae809ca75fc9788f8489032a644c56a7e4f8ae96721c47d8d)
(br 143
(k 8 25 0x1220ae1dcd9913296a390d2ce6344848d8a3b0223c52a822420ad22ca79650ba5a4a889a2949a89530a264cb821d414342556f07d52d551732de4f8a8a3a28e1dc4a8438a6484a791d08e44c4fa7e24229497887056a824bc9ea8e2aa60d4913f4749485989fa1a4c85998123a292a89294d44844587d13f264948a3a922e28684f97121c4844cb1aae8ce2b60a5505731554d48e89f90d2ced989fa36524319830b3292c68a349c524434609061ec5689f29c2cd09)
(k 8 27 0x20613318261cd894b2ea654264b49911123a851d8b182bc8a3a92072ac84aa762da2446c8c114c4748b1472a646ca719f4d422c6c93513553d5501f4991823649daf259d2d434978ad2829394316721c0ea43453d4d2fa52c9492f49ca493d2661272749510d2948d92d2ba28e538478612b42749e90e59cb891d26a50d2112714f22c4c9092ba68c28e53c852cc5388984e8c12a6938a743449d8313d59c948a391b2269989693d29e4ccb894115a4250309f2aa2e2999295244344354711d60dbb13d14149c4c89523c2265554734659ca49832069784e88512221a4090311e2b4274b30855245c92925e424a502e5212a259c668a52664a48e8ad29d4315530659c9792929250c6693d206424424b314a4384cd672aa2cc8195b2a621aa195d2524bc2e4714d53f))))
(k 8 29 0x13e06994e598890599354f48c87d12658c4487511916650444a3a608d38a6166a18669b246c38a7e13229c3b85d14a2446c89523c5449f90914e5c44591310a294b90b30ba53c6355d1422e43b92714a2444aa921a6aa84fa428f953066a8e47427c4d4c10ba2844c8b913f53c9089528e28c53d130c15cc2e44d07565c318a51128f8598b936412d214a70a758ca09a6182b889b0a310e3048f0a32baaaa1a05a8a71651d4224550ba14e4a8d911e5545c85323650d3f2422951f2a6568668c14bc53d03)))))))))))),
(br 94
(br 132
(k 1 0 0x0)
(br 96
(k 1 0 0x0)
(br 90
(k 1 0 0x0)
(br 138
(k 1 0 0x0)
(br 154
(k 1 0 0x0)
(br 135
(k 1 0 0x0)
(br 109
(k 1 0 0x0)
(br 107
(k 1 0 0x0)
(br 113
(br 108
(br 147
(br 98
(k 6 18 0x99604ac82dc9786e5188d03790a5d8518468992dca087d44c31cd31812cc41c4d91e10e8b85197e1364a85191712a558c3030cbb254519812824945b84491e234c69310fa578a89332d25649294a2621f46d)
(br 146
(br 144
(k 5 15 0xb715e1fc3c83d0ea31c5f8a394e0fa4784d84111e568c92562b29b941)
(br 150
(k 6 21 0x1ac47a0e5a4a98b30a716e6a4a99a532a2ac9b8b329a64917256122588aea8e22e654bf1075042ecb1847a2e4dca992b166ac81cd3b0fe26ca78aca5e52ca990b34a6150d28622e2fd31)
(k 8 26 0xd290e0e6434d314e14657828c251322146b10b15921c89051d5969420e57b0645c3e82194e2e8a58a367c52c6981a53c28c8186228e2244d89110a3385194b58407aac91721630c3f99510a23c4c87d2b62b68e8a51e4474488ac95e5f85284cd872064dc9d84284a2ac4d8bf564565796f44cc8395b2f245ca3a5e2b22bc839622f25846744887d51cd8a2616333a604bc891664a38a5a9a988b1858b023684bca1ac6674c29a129623c688c92d258410e44c63ac61e44888f17e3882beac8e2bf8b987930e50da50b71923e98114a0f250c1e5530fa605890872965a54d0bf18741d3b15f03c98eb1a8e26651cd689b0fe56c8994b2d24bc9895e0bb2dca385298e4c4598731132bc588a30892fcd35745a541)))
(br 152
(k 3 4 0x2b2574538af)
(br 144
(k 1 1 0x17d)
(br 194
(k 8 26 0x29430e9ca3ab387909b5444888e93315421c5d28226e29c418bb1224ac48d074b45351708f12d06f5748731c294ae94153c30c574a50b71f4575332062ac474a7085344a08a8ada10e8bab203c946529171a23a81f56710e4a80fa8faba5f4d69370aa2d257ca793759c91851c874748089b052a46544a78b32be51ca99374b45352b04a9865f48e9472828d95e08f2564dcaf14e5884e4870a34744c9612665446184395624463a1a0c625a478793025645394322e264bf15f0af1465ecb796329e1943f95b2ae59c565391237243c8528ea22e4785292214a5048ba662c55d0a541c4a92b17e4dd13)
(br 66
(k 4 8 0x14a5848b9c13525f48694d)
(br 54
(k 1 0 0x0)
(br 218
(k 7 28 0x13b0bf94f5b457559256256398472465dc405792f6034899bd0bb26653d9d6548f89596d4745e48eb1a4dc5650d1596a4296969432a245c3a95b2a6345891956040e25e430d0126e25a30cbb93b544951016a44ed7b2a652cbf99d31a57569151584be94d)
(k 8 34 0xadb524ac8b9a1332764e094b2a651c9b943169534c095104a634639392825748e809952ca192a41c479012e66195f25e51c9b9810ca1d46898d2720f28e8a737a50429c286838398bb254294a7654959472a632a8586197e2ad2d04a94e8b82254f2264dc8f98e0a759c8b9130fa2bca588f1a226451abab68a78a08aeab254c4c8c341ca391f26623e8e82952d2ba47cea9172822fd4316f44c9b8b4a1a0aaa6af21433449b95928e5445391725644c8f9330aa2825b45691323e54495933176ca83e8f25b8968564a52d24e48f871352604bc90d29ab6b8a057a9a2ec8394f2e66195f2f254c9192f28e344999590ea45ca08b714e31c3c8a79075741298d26eb0823ea88aea6611f21d3915d4bc5653722e5845dc97917192624ad87929e48d9502ca3ae289ca362820689529457429eaea5e56c959377545051317e434a6b3a15e2fd7d)))))))))
(br 129
(k 8 26 0xaa9372b43389b94622c8b89f2fc45c9b9562ec598d3113494a1834cbf1131a646a622142c66994a23a628aaace2ba858a713608f0fe27d432da1543793309957c11b0b647a5e17cd30af8de5d88e97e1a68b88991d0ca224ba861126468898e220c24c4f88f3141325285295a57c2f89d8f624a2793313e4d8998a528254caf92523624a4d9462ea1844dc992ce28c2a9512a65348d8bf2425b4aba1609b50c26d3724a2342f94e6384f4a191b26e11e898592422aa988aa8aa131155411314cc4747514f10e2454d15f45c4ccc531c44c97aba1f5471630874ec3e8631321bca98b198e28c4ec8ea7255c4bd4b11614b47445869a72a385192614a6284ed1d29651c9f12f30255ca0969272a189ca6e18a998b5a4218a34ca187d16227c46a2e23a0f24292529d07)
(br 141
(br 99
(k 7 19 0x1468688695e9c95115a4849688e94a266484a892d29e9b85fa8629e988ab94744c2149094e28ea082bd4d47c8b85398614a22ca09212962964c8bf0308bb504a318611e0aaa78c32825785286723a1644c48d10a6284d8af0c228c750a529d55)
(k 8 28 0x53c9993104cd1d16e345751336942548f10e1f42dc990af2666297d09ca661f4c396b1a286a5e10e2cd1f2c215ea085ba9a0890c226459caf9232945d49c94656cb711f3444d90b1221d44a96b05b95e15a26c478b326255c2dd1f21651d4f0791ec488d309528c6346988d16e1b4688c526444d8717316643864d2b15153c278b312251cab88711e26d414bc10e55d2f4ec45aaa0fe314c30439375543b88f8ea12a579570ad48c3289d93121657c4692313228cc513744c5b85bd4f14d30d470992825bd2f0978c353d0d0d2a960fa61c588d315a5445b9431229ca3a23e2aa568710c33145183296e2d6868e629e4dc3d8b128642c618b714622c32a5a5f897855496a5e484b71362cc5189792a23c458c32ec2aa4c45d8af4bc4a90d29a26c2bd3b2861b46194e18a295170a891d2ea2ec51ca894e484c78770c61135553711d4cc4e4d10a547c8b96e5344a89127630c85))
(br 144
(br 137
(k 7 20 0x5648e84d8c92da4e411a4d8d328e52d5523a838aa8f22aa494648c747c4753d0b71861463e90a1469b8aa8610af494a886f08922c619260d647c478852b428c5692a0af12a8f8ad10a26c4996f24a34cab0c51462b42bcab1371f48587b16e34c6197e1568b8ca93724a45cb1)
(k 8 27 0x14727a5b4498b114e2bc9b88d0c341c4b52f0ea0c3554979360c25b81862ed5541ccb86198e62454c61ada1434b59514e54429d2f1464cd1d10734c3282a6a7a0e55c998ab2da47ca0827cbb26e07147caf10748c5653330c51848d1d31c0fa2143391f53cb712323a978c93144cc41c4d95e2b4518931472dc5592f1a6928494186578c70fe8396d2a234c9f0f654c468ad14624c538b711f0fa52c554b72a250c99a9e1865588385794b5dc3d88714e10a639831a624c8e8b76542dc6292523a978a397317347c30d3312f47469aeab18554568a316e8f91d1a64f4969254ac65423c618930f628cc528617e9588f87d51c6989b14e55c9792d23a9d83f8504bb3149ca2e11e4ed0b))
(br 153
(br 131
(k 6 20 0x1632e214a51cac84fa96ba8a70892dc2bc23cc34e4b486989b5742dc4a84d986c085b8d318a3e89da1a5042554d0c34b412a9d8479861645292f23e4888991a23ea1844cc316e4b44dd472464bd4f)
(k 8 32 0x29e226089aa28e8ad8b32fa5e4b095d2b29e86295e54c63cbb2c6504b715b52c59c55aae2a252d4711d28e54c9297729655c479671664e54f11d139176474d989915a26d1331c2dc6711d4b444d0d4bc9885b9134dc18a63a7630ca18314a5aa250c529672c61ec07a474ce8992c66cd6b2f657cc714654c1dd2f12f19c55862a9e29627a629372f648caf91d2ba294af175122468578c51862953108518a235130730a88c5224bb0aa1b44188d0af28c2ed4b132226428564a79132ec4689918a978ac96f2ac2bc314bb1441e5430ce25e3e96e13e23c31caf1865dd3b47c5d45a49e87d30254ca88674744890d29a5ac4a8c315f55c9692528e9585b83c9751a6898710ea2248692d116234599432763144894d18615b1743c92f11a4f8b10c5255170529762bc4d92b1464dca7))
(br 168
(k 7 24 0x4ec48c5796344c5757513b28ca995f11f21aa3863a024b46985b44f90128e5348692d4e447d632f25d55714e2ae5b823cc328251caf9010e24b4a19772f25745ba9611f4e52b057caf07d4ed3907d51c5d54b36aa7891b0208531c9b8254712bc5384497e2eaa58a5202104bc9b556429e5b5392820b685a12252a72104bc97d2c2aa8a736a97831c5d4a50fa9c9792aa6d495a3a2aeca90b)
(br 156
(br 98
(k 7 24 0x18e116116579130f631c22d230fa8f92b09195e1760fa0b24a9671561b4aa95e4ac2ac8547c5989b14a1ec4c9861765b834a5d54b2264584788e8fa4ac989552bc3d8b72fc1324f94608715e8f8ce2aa1f452c994bc13e558b30fa8b83e889a2e6982244c83d31a1b5552b245c184898c31922640893738251cc29175b541)
(k 8 26 0x4bc3451d2d220e4bd5d0a527c5394111d53c34d3b17e19c5748e95e5f49588ea9a434276564a5a0e4f4959374b44dc8392d15e6188e8d157c2bc47d8529a4a9311410af5744c89f2464045f93d116614a9891af634453d3125629c41d5f21a47ca188391f30c1f48984514e2244c84c88985a1562ed4f0aa528c70d152c504a317e2269e844ab229e868670af26c53d2d2dd55053ab25a41955d20e068b4a8e8c314e57452d1f2944f4af02223e168698b727a4dca7a5a25a2e8b11432545f88fa5e5342dd0d262a381a6528916145989511e19c3e90d29a4b4a79430c730c98a2e06541c23c4d89115e528a30a526441cb125625e31d13083abe428bf22e0651062ecb78b32941463288915e8e86725a4ac918a70994c43886d11d2261545294b2148b96e0b32dc8e88ea0e23c4349f15e2fca0883aaa69841c9b14644c9512330d75))
(k 7 22 0x9d92f26c5387d0bb2962b49b94a1cc29447a1613661d311232dc8b845cc725e41c7f11709f4c45b9a6086a0e5d92a26e45c3f8ab14e2b45b86512a4bcbf0638870e21845b8d141c554a70fa1a2698bf1861cc98a3a0a586128231d0b106474a50e22764d8b1122254538731762fc2fd3128c1762462954f13628c3596e1d4b58ab12f4ec4bc9526254cab85293b34c5f87314f57c6195e1a62fd2b))))))))
(br 105
(br 144
(k 8 27 0x8ba2633c1acc717e56c9792b1720b911727681af25349e88b9764acad93328e42c23d130b91222ed074940ea928af1e44ecac88a22e28e234838cf13646cac9672c64dc45ccb18e2dcad94b15e4ac4792544d5504782fd1726eaa86d20e1ac23ca12168988199e4582bc3c8bb0af41c8b85c98e2fc468b714723c51a4a226918552a24e4b6a4e1131e4b687308215428cb919431c9992f26e8e86785c87d494a888ba9a4cc4781b5252bc284c71172da31d3d08b1428e8bf2b262862818a4fa2e6c45187d26e898aa9470fa59ca1957112ac88f16e047aaa315132fc0da3a88f0fa57845c629b111e5643e85b94719eaa8b944d0715d49c9789da5a28e45c58ca3a4e12297839b6a0942ea0eab20b923427c8927a6d41b43504a2484f8fa4b42ed3b49541)
(br 98
(k 4 6 0xc213e4484da6221c388af)
(br 150
(br 54
(k 6 14 0x18e12733c4f8d15d41fc92a2e24a5784957917627cb38a14bca881bcc715d2bc6889f2a2aa819e8b8ea50c3e927262b68ba96e0a15050708b25e3451d)
(k 8 34 0x28c4988d9232dc4045d95527a5ad070b931c1466391620e9984bcb916649d170a31a23f82252718e22c8f03096e988cf08927c0c21f44fa5e12f27cd126c2465c445c7f294ad8bb15615b4c4b11471d4428af25e28245cb912f52c2e5631190fe6784f8af4cc2949ba5623c24c3f88b0ea2ec4297f28e33c1f45293e23c4192f2be26c5c8ab1252bc27cb140c48c1fc9f18e434479711174ec558af13d136978b95d45182953128e22c97a1607f2ae5bc4da2e22e978ab92f5742ed3346c10692a0e1034ec5191b216684da9590ae14ad287710614a599952ea48ca595b20e2e45d88b11726c3e8850a333c10667962272404ab098a8220e929391620425185d11e46c8695e9392219e0c7295310d622c4792713d0a6978b90fa24e8394219e20e48a3a1a22248e89b13e2ac65))
(br 146
(k 1 0 0x0)
(br 54
(k 3 6 0x8e93d20627c9b999)
(br 202
(k 4 11 0xb194a9391d2ae5549991b31224e9b88b)
(br 156
(br 66
(k 7 22 0x44c52a2e48c2455d2b24f44cc46d2f15e295311991314f54709b25e68826d3157c624a394d2b25755708b8d1555371171374cc80a0e2925449591b24650c9b95b10d4048b8992fa6a43e84ca6240ca6a4e11641c20eb998d2a656c579a12925a49d8895744c94702455d236b987f256524b4a2e20ea693703eab225ea89a91a21557d024a5e22e8daaa1a235297a7ac285b8cf18e49ca18992a24f49894920e40d1d)
(k 8 28 0xaf022cb98992ba89b065448088993722e8d9235542cd331c949c5b5c515d6646342255d1324dc250a8943166284ad9076142a92b21a7144587d26e4055912702515e8993719e2fc4cd172060e43a9016942857d02aa36a68b110d13644c579410751acc48bba8e21a398592b20344c8998544a50aa51cad9232da535131624044cd590bf4ecbd949166ae9555d405a33d1704a51c9393321a988979312564dc694aa96f19e57d172fa48cbaa7a26631ca48b110e4dc679274744f416f5cc8da2615f10e4496d1429398d1661549889b8d2a5e5bc578b330a57c91a7a1d4a50550442497d09396d294b59592628683093126422e4f40a449294ac855116aa8918832d216e41cab86713e28c599515544c8fa0921d42a88f10e33c839270fa22d1d0b713e688f208b294638931322669e8550ee1035547f2621668e8528fa1a2264af11e33c451172666045889313e27a98899a3a3444c87d11e43465))
(k 7 18 0x18e4bc4cd131014749e94321a21a31ca189310621c2648f2945d45d4c750457457aaa24e858555411a737a224af08923d0309b0c70dea393e24e2baa0844d5d51cd295921a474bf099a264f40ba30a5e67844d2725e4747d031a9a18d46d554dc1348b))))))))
(br 99
(br 144
(br 98
(k 6 17 0xa311d21c21cb711d19c93942214610871c4215810675644bc3f8b711a1bcb90979369288f0b924c14c4488b2725044688f2bc45c9f)
(k 8 25 0x12328e4e49692f23a2844293322e22e5b8a89860ce50c3d85d8ba91611e5783ca263a8899921164484d27a29e4291708b14f5b43797208b11b1164291f0c2a78a31365055111728e4b441d432724bda50a1a3a534a591f2d6504ae907272cb826c9b9a91162ec8388f302428a129c23e30a1610615a104851260d42289b15e15e308a706128444c4282aaa23c96d30c0a144c579431844496eaa84882448b11229c61c8527230c0896309a2bc9694714f2dd553125455909b23e4e48e8c32e251ca892f4ec0869d90709b09122c47c4d91753c8585648b30c40d6350c10a22cb917623c2884d312224ac91a2165b8448f20f222ca7989276504aaa261223083095e92822c5792218428c308a115a3a84507f2142a85e49128629ca78b911e1545096d2ce97892ac20fe224b19755349c897a3a23ac695149c50c8592723e1c49c8a315a27c2698122623c2a89e8f2474b69510891d465))
(br 150
(br 97
(k 5 17 0x2142aa4651b246434ba92552cac93114245cbc86b0874048393d)
(br 69
(k 5 11 0xa5852a4e46449c85946494ac93312745c1fc85a0e26eb893d)
(br 129
(br 66
(k 7 19 0x26c174a70b214e528510531c44f8b9a6214e8e8568f21365789399204729ca305321c49446c9d95e0e25291d12513e2485299229c328de1221761ac6f4042769785b15a49c5c91b17642c4d82d8930f62eca690b0ba464a72244bd4b0a895e22445)
(k 8 32 0x24a075495271bc51c531275448e857c7f55449cc28391314f4518aa4883a91204453c2bc6f1374c41fccf1b54ec1b91711749c1d4891e40b391e9d8c90a211c4181b06e52c5f92215e3c8bb146284176a7947202938cf22e2aa9891d0b42869291b2764c45092714a5c845c3d8cb0fe20c5199935e33ca18932ce4746f0da27cda8b92628c90b02b9224d828449c6f1e575023c6f27a06c1494b0b614ca50892bc15e358632fc17e5294f1541bccb13328c1c4c91552e48586d13624825e5cc8093d2ba2b4da8cb23651c294af1bc5c9312448589b2665d5410750f22844ec8c90b20e1d4d091727a49c4994a5382ce3d8a308e154aa8390ce23c419310ea3c852a3a2bc4d8ad1142244386f1362e465))
(k 7 23 0x2ce29c574998a116e2e48c89ba3a978a78a3aba5f8baa8229e554bb0b92768b85f9171430a88de5e451c8514e54ca1a9e5752f3664dc14a8ba320a71e4a08ca10e368539469389797949427653837a8655ca683dace8394b0b7a0e26c8e94f28e54c2844657b45c4948b93123226cbb296545590b913e284aa9872d624424a939310aa50448aba8593d))))
(br 146
(k 1 0 0x0)
(br 54
(k 6 20 0x404c48892061fcaa84918d47426d3d2da1123284d8321c4474b72860b4132489332da1e41bc5518649d511555a4228c5)
(br 166
(k 6 20 0x4ec8199502bc45d1b18642af65441e95d14b22eaf8245036945448e8c5614244afab25b41fcb74e4474550264578c2a3642cb494f22e4890a3242a8a7296938939422ea5c8bf)
(br 98
(k 2 2 0x4c416c89)
(br 156
(k 8 25 0xc29550e223aa18b705b94914248c3b12626e8e8c311d50c8b93b11f1860f2898e208551c978bf22e8684d064a5e4dcc694722e4ec2ea8f93722e57c7138a4894a31a3a81fc9108990a6252f22e4d85cc2fcb992248d5126e45c1e8751422dc4dada22e50c8f9334c41464789b22e29c434a11432e657c6154123e4dc6189907115d624518c22bab68d2a1a15d5ccaf852489aba21c5f899342d28afa3a5b45251728631ab49371e49894a0f24dc9789b276a8818886973292979a92626844590a9389385185693321453c2da9389b1d47130e2a229826c854c4a186950d2949b9220a2236488253025b4389322ea16844d7b5645544511b30d0104dd1d11b6843895d214116938c31962dc3888715a27c4c94a0ea9897d2da4046527a03f94a4ccc39592fa4dca58cf11b1c4ba8652a651c8eaa21d4508b5880a9eaf91709b20e9d852a861321c4b68794c4574574912864c49d8af2d25f4a093749d03)
(k 8 23 0x1552ba55ca098514b02652f5751b1169389f15533c4bd3b14b4dc49c99a1a0a7a5e5295521a4cc679192862ec22d2726e2e48e92313e8f8a592730c23250c4da460f261ab22ba2ba939190a68588c801a8255c4bcb3a3633cbe84cca393b214a0a9e61c8f891ae610eaa93711b52c58d1d44c9e85784c82ca662aa5791d11e1ac8514f1c45f89ea322769383086a226a08809375b45545554130e5ccaf830a3a226554a19372e624c3321652c2b49904bc6b11e3794b12642cab8612329e81986f0551c4bf29503))))))))
(br 143
(k 5 19 0x528a891326252cab94d0872b49091909149c2b55518a10e4a86896e57820caf23c2dc5284a15e33943)
(br 129
(br 93
(k 8 24 0x1071660a149c49c7f29cab842856841a0e4888b2a629c3c8b304bd2d41c58a864384394325e10e1b4aa95127a50c5512247857c36a86a380b69684592254d272ae10e9594727a10e2449e9571fc23c7b0872cc50843a86388928a72a655c3793d15e8c84593e25a8b88c897a4e98861c4bd275451311a3141474750724a4ac9e96b2a64eca891310727a4944948f1665782089127a8b88398a9082c48ba0e0e23789109da5a19c1c5210c621c5390727c2c5510855cc9b)
(br 139
(k 1 0 0x0)
(br 87
(br 85
(k 7 21 0x712541a87524a0bd9070a5574afb0a0c47106e358472622345055524428c4e4c513e53c2452f2aa908529121271551f49123c5b462ad624a4e449c15caea5e24e15d3b1510dc4788d2444bcae9314cc4596b0a9a0e08e9392b2c64ec898572d6908872142ba0de93a7621cc8893a72272a78214479071411ac99927262489250852e462a5e338d1)
(k 8 26 0x9f0a7a5e33d390ae8e24f45ed5526e54c59c9e9872565dc122a78fe51cd28b38a79225ad9512d1b4ba9b104890a634991474cd2f5440ec9694e4c42544885352b214b086791b53c4789ca2619e368488a30fe5284b4cf4c4a988992d4bc2153749c0c65554f23456cbd94129e25e9c87f27a554a585ecc191321c478792c24cca992f3165d46b41c25aaa84cc4b5690ea488499323448989eaba2be44ca3a72126538aaa0e23d2f0990deba93124e4d84cd2727a41c504a509127c14e839264c42453717e1b51905544ac7f15aa88b10ea979532765ec33d1324e53433d5d11e24e8393d09f1074bc938b926d2102450719e8c92b2aa474569312ba53c4ac8389099e9384f93606b57c988bf2e2474aa93d29618c959374bc49c8d4940cf08528e44a961bc09b4bc359390894948527a28d5504b59c534511374cc1f455484588378c20c2b48bf12149cc5))
(k 8 24 0x1411a2c2849ccf474254a71275d4ab83e85fa3a8084895957432a67a324f42569695d4941224e4978bf49d3110b5546282725584b0e64891d0fa494ab94a10a4d84bca72e418a15d4e4bc96d2829399e2acab849d41484214d124a22d1305fa5e4749292d14a2e49f08984aaa249c911252e453899272344998c51361b4428874dc2ba34527232314a688d27a1fc929551275d44d8991162723c8429721725384b55524a464628791b433d130912264f825442a5a54c5593d13e2449292f47425e2ad2725a5544d91d48507))))
(k 6 17 0x6d08b2449c95e23c5053b0f612a6185792329c3789ca2645c29d5505992b28218428e37941244af1a210e4785992d29c2dd172ba44c555314bc2bcc51552c455521))))))
(k 1 0 0x0))))))))))
(br 115
(br 111
(br 99
(k 8 35 0x2960ab1174a4a147c45d0f30a2725a42c91929243c3d94b40447c5593f29e2d4b70419864b89f047cab404950871e4284558a60fe3085c94a1af08e5fc2984326e534b595d10654cb187945cb395526260ca39362024e5150a113a26c8b0a114a2e44a8ee083284a889d0923a8cb4ac4044e94b0c64fc3c92949c1062045254b0e626cd588f97265c9e8970b92342945d09d0f23a855a4e13a2849513945490a5659827a8f93f0f21dc358b70ce27c4a89e93a51c5a94f13623e939674ac3185921e23c8919e0a9a2e2942889e972202a893130a19c1ac9ea3e2cca394f4ac52d3724e58c08913ab493528e4f4a48b32329592a24e909592ec45c9317e24e51909)
(br 145
(k 8 32 0x2d456c8f94f2a61bc438b50ee4e95d2de5844a8bd91e1fc282599390e24c4d4989232254a388714a958af26e1d41224e438ae21a4229850f25743f94714a5f85f9172ec5384a4990f643c4094612b0bf22ca38a72749b8b52dc22c6595d2de166528a710e2bc518c326e2eccf0cb1162dca992b14a4f852a420914accd0cb09f1221d4398a3902908b714e13e6693129a27e54cb32aa1962ccc30cb56c2cc9923e16632d2b0a9a4230c5646921e4ac9517f25633cad95711e2dc5d8c346460c948990ea5f830d531963324e91910213e948a0a5626658c4088f23e9ba2e5884fcb31761061ac9c8bb0fe5549d10e29653c8f0bb64c2ccb715e29c9b8a313e2665f8cd2e416227ccb0a54ac32c8f9762bc4c8b722423e13a1165893d22e5d44ca5613a4192f30c4ac41972252908848b32542ed6f2c223c518a726e27ca1)
(br 149
(k 8 37 0x4082eca1136116408458da5b48aa522bc428970971fc4046514d2940731361c434a022f86f0b2272368a512e2dc5787f17622c4389a9412a25544c9624e89a88f88154ca49331531fc2746d1768788b87f28e47c8309d1174a4ae9512926249c8790ce554878b14f422e164a495505f55cba97b29a574a79392a220c5c50f27e15cc289f8ba598b51761fc0ec8110e5c82044b9190fe21c4d962116338b710643c5786533422c4087f2722d4528b94842d227457aa65442a9a915352429280a321949f92a6189114e27c9393708711620c4d852cab93a2144b88c96233420c6d0aa544348664b4a2e50834883092458408fe162909391726184092222e938750b12ec5785a9190aa5244c83d0ce2443a9272549b826c939624f84594e2425b956224292254275190b14a4b32722242c55527a162908aaa6e3344dc94ace1562d49f96727a51c538a54c4cb)
(br 144
(k 5 22 0x998cf14624c4189b66cc693d11e59c9f88125e1725997f0b151caa899a2e28461971)
(br 102
(k 2 2 0x32d17)
(br 79
(k 5 18 0x2924d42b265962196ae88b94a22ea984e9064e4448a494e264524b513d2e432d3715e4fca88a1)
(br 135
(k 7 28 0x101059a96a4848ab651c9c93d29e23c9d0b6224528a11172c4b796b00a2679011865654929e1d4a8a66534aa9312de424a393d08ca2e52cb11124e4cb03d8cf0b629cc195f0a6674a79665c8b09162dc2b25245ca6610c44909116284a39392625d91f0bb54c4d49b)
(k 8 35 0x4a45245252714e294369534d4255632d256454d311764dcba93d2a251c45c8f8b10baa2e2ac4a8292ad8f21a4558b112a4d4af8245495049e93a17d504c29292ba8c89e8b3a922ac9894a23eb185faa22bc518a726e53c2fc2c519075234204a50fe2144791f07528c244952c64dca78af49d0115914a184b995d29e1a48c845c9d524389312a22a68f97651d33013a25c579662c452a02594ae91f27a5bd170a5986a983c8c34d453a5e4e4266408752c62bc890bb42447c2024a4b523229c588a482fd7d23e5b49e9532ca33c418b145c9d2cc092598da1d45193928e1664a9321531e49493928417caa96324e5c4989472724a4d793715e2dc5397f29e59c4c8a125e47c5186592726e4bcb38a32a647ca88b7142ada7e059a4e8b8752ce544c586d27a1029488ba6e2249c94722c19e1acb329249c33cbb14e4dc5193f17e51cb9))))))))
(br 132
(br 99
(br 133
(br 143
(k 8 31 0x54d6326264c878aea9a21c5998336266c5f9591255c45d4a99912e28d8a1ad22a65c547049aa65a59f1436cc4f51309eaa69482ad5d3365f4b98c91765548795f32258ccf9752b222cb6ade31651cae9752be245510932be51d7b13d28e2f6a99b350454ca0a4e2ba24aac9412c660d851710bdb0aa89830766c4339472625349e99b17e50cac96f2369b89b8b8aa2564b18a9a7a26ea085ed3744c5c5470ad17cae8970b915d15a334a312e17d5f0668a364c9e97325218ce398333e5bc4597e2cd67031ae20d6a69433062d2b185115d504678ae95927a3343249e94715a368499220e6c1835b3e2fc2f851ac66044b85fa4e146d284f9761224583691ae69554fc21c4785aae25fc3b8bb0932fc2f8c933e1434a51315f05096a334af8c914c4a99b3062fd2707728cdb)
(br 137
(k 6 28 0x16f31261c9989734a204aca8658cdf8ad31e66cc897d2e65ec9e8bf8cd133324be861316244ba93d4dc59d552822664f54709baa65c4b194128ecf84958f2fe938b399e2fc55c939672aa4f55d)
(br 101
(k 7 28 0x5a84a95f29a5745b8750632b45f82ac7528cbaa624cc245630a32ec3c85245d9532ba8d93a22a4485a91b2c2574a89412fe1d4518b736cac85d82c95a94824d1b15a50c9495d102aa858cc14f40ea98a1e15d27c56851a1e36c9e85d176928cd1310872fc9989521e58c3a8b39465649e821c9146c168ab29414a2cc60aea4fcc88db0ea33444a4e0cd10e2249f2522fc5585f8a32741d525236156998790ab294878439662d4d1)
(br 95
(k 7 23 0x46d37137494a08a22ad9334619c1f8ad27a4a42f6a3ae618cc189495f176998b791e26651d270d1abe6cc4898724a2ac555273062ee59d332ba51856afe166438a38aaa7e59c46d4d2825b4ac89fa7a13c4fd5d08713692864a662ee3042e91b17d43)
(k 8 34 0x499810c911e1b49e8a329a286568cf26c5bc4f0ad1844898703991e2de6693d43c12926d4317c55d750a199aa38b3ac6554a084d866ad258cc897d27a554ba85f30e988b79532c62b5330932a63b86784391e5c57b0b29992b25f49b1314f43288b266304a08912aa9f82a6af99a51c3787f09e15a478912aa2a699a361433344dd592665cc4c53d24a1ec489752f65d850c518874c49991b5240f623c9b2523344f85326624c9e8a327e2ac970a98a6a66879832e221ca08c19814fc558c0a522ce679662620a50b359d0f28e15f26d6f2da55ca88891572caac8afa7a2beb18c7b0e136a0847a36a18772aaae84dd6716728c9295d2ea5bccb88f0bb15ab9851a362cea0866d374f427cb7a8e1922b4a389f2de66c2ec734cc0a2a9afe10eaca2a11e4fc59cb936c27e9b9b133628d27)))))
(br 113
(br 137
(k 6 22 0x4e46ccad46cc58db2aa32a478692d623446c9b0b948421ca314713747c9096e61c26ccf08d8754e42454d5c44dd1715108f1fc5b8a34f445ccb24a1b62bd33)
(k 8 33 0x1832be61d434e45ed5911a12750d5131a5e457d3d2c2272a4827d1f494b38a186192715a28d1f4cc30ea697533e59cb795727a266c6949282c582dd1f17ed4854d27286988a783faa6458438db24e1d45797729e6eccf97d322286c18cf2ea57cab86d97e22cb3afe09c9250f49e9872924c4a6a8628cb388b2a655ca8ae626236ca8aaa14d50ca783a8a316e8f8af8a22b40a2af8a316eac89399e59d6317f24e6a4c699b19e5f4bb9672ae58c47d5348423e5d8bf2f654c9992151c0f6a196307111e3a8ac95a28c679535ac0aaa861c4a7a7a8f84f5434cc485272622b51715916b2fc51a6e14324e909362ba4e49b8a31165acba9672b2234b094d136554a894729255c98828cb72a259cac89b58d7113332c2e22ceafa72272a69792ca5a4ab83f8bf57447c9718358c5d857cbf26e50d270a314d2dc49c9d17e2bc5c9b6292c882be93a72ba857d2751c47c57a664851b))
(br 137
(br 103
(k 7 23 0x26ea88b33225f4b49591672724dcb086928ea095529a4f420c2b93d48449d252524d98b05a8a10ea2cc41a424bcab0908b514d4f0b38c30b20ac2995a23ca693d2aa4849298b24e3f89e87134449c9e92f45c0e293a661332ac67)
(br 77
(k 6 21 0x4185cb061b62f636c752d612ca38aaa362fc4185593eab80e5396641d54119216e274309470ce58c399550a620c2e827d291c4344648a15b45055d24c65ca311703427ccb0a12b432891)
(br 143
(br 89
(k 2 2 0x49cb7)
(br 63
(k 7 22 0x4b8ae8c122e5d49996f15d28e144b783b49c978b71a262cab08b0752dc8313e0ee2825b92612629854492a865f8a18c326645cb388b1ac22d7b12f16e2864f93912f59c5f93336c3445085595a4684a89714224c5288b2822448f)
(k 8 32 0x224ae8c11531433441c448456860aba9398715d14a2549e9372421c51b0a114a3993912e5c44e83696a3445ad332241c52f07145c2724e91a1270910e225c3289514a298d111a22cb89390e64494655860995252bd835972041b5e5597e0cd2722b49d2ba1cc670448865344691e10e3085ad531161dc508a50ce254298d122e5b420c4b956282479392ce5745a8c124c20c2ac3895a3442248f047a36504b916d22c608389926182ac9d0c21ccae8c304eade4e43a8732ba5c8cd0812d41c4530498e21cc3392712a2d45d1926d84a89c95a294338a1172112a08611a2484b38c911e27c3a8358830a623c932f62364e44f94623620c3448b6642245597112a20c3a8b936cb7)))
(br 148
(k 8 28 0x50c1a44847127428ca106b45c32d551273343443891a5597b2ce23c0c654c5bcab2aa449c50b6a868b85591a5683897e2d411715e22c8949c1214cc3395616c2591b17e22cb388715e20c712f628447b5e11e112a38a791b65c4f88b2dc14227c56956cc8b393311a5e4aa8830ab3444586f0e61e4668af0732845a8bf60c46c458790d220447851c8f0ab50c33912236979860ad50c908a193e674bc84eace1124684eaf614c2e8bf0ea19c4a8558b70826588f0f2334274a11fc284b309c88308950cc286729a65cb71961744a8bf16a334db1550c289f36d3902e9b61d45790620436ca119a51c39897166234568a32e46489c8594b988112e2549097d2d2584b729a554a197728e8d98117e17e45855ade27c284c18b50c23344b99909e6d8204d132c93)
(k 7 19 0x1792b25946597b055ac646cca97b5b49284faa245c28ca8aaa1b632a46c6d8ea32c25c9f075224504545472ac5684f54345d331511cc059ada2b5674cc46d532aa9c85549283f8eaa196557450c338979471d4ca89f2dc4e48ba4e0d2234870c9272a6971)))))
(br 141
(br 143
(k 8 23 0x2ac66866a4e4e41fc4f5435742a255a2a2c62b458ca318c0525591a32411e518c117e4986093162c2aca1864a4e6885185190649c8a89d0fe106c583711e5b84e4ab24249d9f053127304b8a7e1461465b8710a1234d98d0b3e1ac2b48718b09babe2d4a99472ea27a9999958cae88748462d150cd2ba938419922fc45490a7e2aa4c49c9271435749f8ad2444fca198b16e58c988ad192b897617e2e4608b759c106938255931272846695116ea189f92767c21c4eae22a6988519922aa9e86155312c5c58b25e4ccdb0630db1ec2e88b1a24545b48f14324c4847f0389764e49f95d0da12c2c8cd1022946889314c4cca30a3324c585d8ab0fe2542747b192418c10892ce2344e8bb2b424cd887f11e2b47709722a53459c2250f254518cd2dcc3)
(br 101
(k 6 17 0x26624c9392f0fe27249c97a2a25e3a8aa95622a988999a2204121225432ce2ec478bf24e4bc8a931126948aa98216d2ec609634f412a949150bf2ec518a515a4d83189396a114668751362544088315a294b7)
(k 8 24 0x28e27249ca691728e5d93115e57c14c5d88f30a55426d2115530cc38479461369ea5224230c1450f4cc22e4c4ae9270d2554299ad2421769f90f0954f49b1ac4e44e49b1212ecae9271fc4849e95613a0af57c931226d88b93f09d2665785dabe21c17c7b1821765689085ba7a4a49f87f1720ea2f84710e1ecab85dabe304204ad60c4a42bccd2ac1c48f0c30f64f44f50f18223c234618febf814c558e25185d8a311e1125b8c1abe24cdb13f07f60c66a4e4189f8cd2d64845588a88f57cbf96322e2d69e8afa9a13957d330c32662ac2a249b065781368aaa223c8b921151524b18912629781862bc479268a8ab17653499a8e07f2ed430a32d65d5274dc334a88a18bb15a419312ce23c2446894615613a51a2a09128c8109b12728c6d99214a28c6d8871562988a864a5220c489472e62ec1223d9361153248f07121c9314d28e126648ad1769989993d304bf)))
(br 138
(k 6 28 0x1b614115911a334649b68f89305da66418af2de1fc978c318223e478cb54cab8a0a6e4e4a385d9292fc1b6649652524c49f95d2b2504b895519657d170715fc4cd6712753c5b89b)
(br 91
(k 7 30 0x2eca094927e3345a89d0ea5c44796325e4e4658282274db1832d43987b1028f841a1e2b46688f94657c9786695623c49c6d96532c2eca50bb26c36c750a0a4e11241972252688c111f3254305123e4985d91f51c30cb316959c47d37)
(br 153
(br 147
(k 7 23 0xa0a421225f9762b4b289ba9a0d65cd7b1023246885acb798b29e334c19472625daa655c8b85047126e1765f8ad1ad5ec408c91a243c8ba8612a324559661432ccb9a5e1b61061568fa4243ca386d102344a499122e2b4979120c66088f14932a1569095f13145ca68db32c1acb982a6cd97b2ed1f21e23e418d1102324988a693132c32cb322e30447aea166484cf)
(k 8 31 0x3d8cd30e1844b8ad1921d4146618b90f63245f88f15a468b1a2e2a26d85d8b191a23cd38e639eb78b9b0a4fcb38a8846ac6324ca96727ebd855a9e29ac185d9662da3f94147c3244f8931860f664c9295147c5796f29e176564668359b69f89f94619a568649a20f65ccb306556d159494b1a3e60d21163524a096750c12950cac949282b686daa29785d8b18a892e1fcc68bf1a2324bd9173661ac40a3e30445cad06b4dc2e48f15e59d5f0aface9c9471432da5ec18319a5b44885f50c29906524bb1171ec5dc7514d53c3b9670c597b234b314f57d0f04fa2e6586196726e4c46894922e2cccf))
(br 103
(k 1 0 0x0)
(br 161
(k 8 31 0x2ba9e93f30c609512e251c4f49515e524af94127260c0d68f94622e284a886d15e57d2915922e4d85da6213d08910e8f98651c5285d8a2504a485d90f45caf826cc34a44f8af1223052114d05693d13a2044a93111a19c3d88f30c832e24a447d170da524af8af172669670619472c69e8c915a2ba8fa5e23e5bcb39292f655ca3a6e14d47cb79552fe58c0238e24e87b0e615d1f20c2245f1174dc4d95718253c498912be27c579562fc26c8f89311a5986092f1d43349088949c0bb2245c8cd0ce618af12226c648c12ae2fc3a8a12ce49c7f02e52719a3244ba522a227c5593d16a5d894a7219c9284a8a10952746489f03587b2ece18b89922989307f07f09e5d89f0be2045589520c1c42343d972574648ab2fc27417cb519d1f12909f49c9b11f4bc2ba498892725bc4b95713e2442d91e0509568f8632c64bc618931362bca312932cdb)
(k 5 14 0x2824f44687f2fe5cca486cd272b24f4afa7e4e4ab8a7a5e59c6588f))))))))))
(br 102
(br 109
(br 100
(k 7 25 0x226478a30951768f95711f4544f8a881d8625384c89223644c948a10fe27c8384192a47d5f11526c2528fa4e14650d0b05791b24e42c4d89f0e6468ca2a6176a187715319b28c3996341c1fd2f0bb45c9183fb3e176358518ea24ab89571714a42ed1b13d146544b087728285885853a4ac293322623c4d85387f2bc42c999265c8e3)
(br 107
(k 6 23 0x4cc1532d53f2668f84091626c50d1b09929c29d6107f1e41fc538870b64cc8d8730f21c44910b25c2d4cb11a15c5782548d2525d85d92619415f29caf2865444091e1761c44d86b0ea2042349328655915)
(br 90
(k 5 12 0x1292ec21442c3991313f47c9f0792ec7f0ae17625247c9f24c6585c8bb29c29d1b)
(br 93
(k 7 26 0x46a4227c2147f0f62bc20c1194608f91a48d2104a6b42a89d29e56c275992ba28ca110723647c6108d1f42349507f0f634850a16236998a9830c9ca3e3894112a1f4989492e258c8b9330d242c3d8ee2a6214418ab12a19c5787517c2548585c91a1a4b89492365385391f2d24c4948951e45b8e3)
(br 97
(k 5 23 0x11f106344ca97d24a574908792664e84d0ae184499152a226c2bc6714e38c4a881)
(k 8 29 0xa18478b188f20c368592d255ca79432265b89315e106338811c64c90b11b16e45c8592723e22c518510ca41c1b8771962ac5389b0fa1849093a0f42584c81fc1fcb725e8f953236544ab88f16d4a44d94930a9c8519412921ccb793d2ae52c8d956156b888f9260da578a48a74cc408e314342cb909d0a72e415e23c50ccb1d44d94d14e136468b726216e8f8a34e4234450af24e1c44d8ab1743488115f45450d0b0fa68823cb712e4a88f89f91f17f49c9c94924219cb926623c4fc358812924cc9d10b25449c8391f14623cd109922c16e85ae22164b849c9932c0d647c409712ae5fc7f20e5581fc4096e23c998d216e47c99a2a1464984e95e38c22cb190b29c9f08f15e044caf5bca891525254d391021f44a8774cc7190b13929cb48cb1e423e4f9331464e48d88f0ae1064e88b12e13e53814e9ca3e44c8391711626cab126184a1))))))
(br 104
(k 8 26 0x5c8a10948752bc9d22a22aa497514341c4555f050c592beb39494cc4545c96e15653843a4e11b30c5b94f10b14e9985392e41c42d2705d28c46c9f93d22a5f89191b26622c518b722a579061862dc558a747c2e285849c42d5d2e24f51326e41c9791b11e236498b52922168a88da8655889a6629623c9994e0ce2365ba7e1560ce8d9862262dc594c31422d45392e0ab2743886d22a2d44a47f07f4cc46c9185d16450d070ab49c5395ea3858c2669c8fe5c43688712e4c4479562d42ac9508128c5399614647c2c65188542c9e8750899569984e8f623c524930a32dc47c2fca34fc4ccaf8790ea45c8391f1421fd1507f26c2ac2ac9492522e48c3193a13a5f92112626c3c88b16e65824e659072ae2e4469564b81fc45a165384d8a31565793e0479961cca996e28c8b94714214616e5398641cad85b96a1868f86190e1362dc8b9332e416e618a32bd0f)
(br 139
(k 8 22 0x57c2664f95622c9e89b27e4542b4265430e62ac9e8af12e618a70539152b51b1330ee8788799e2366b820e508d70d719d4314e1724d842a361dc242429072e22665c9490d21843c91a12a15e50986046abe504908b50ea4a83fa862fc4b89b13a2428d8b91c4136509070fe4584d95a5d84594314343ccb1130918fe9996f2fa5d42ed3d0bb30c8d85599622c5391530450c2ed1b1ae176999231361765c87f0bb33c50450d3331a8990f0949762e46794f26644c47992938e3)
(br 144
(k 8 25 0x1165d823e5d9429ea661d424c5189b09b27c4e8a39161023aa26156bf9711ae16a8784dcbb10221c878b50ba6542ed7d17e35c3a9852e2524af8b746c2844dc2851f0951c42e89b17e35c439764bc8390f0b92043a9132e2b683a84993e5c4878d71712be4cc559071721f4bb0558fee288fb5a2f6564a093f26e53ca589ea264cd470751744cd7d087986928a39162da156aea4e608458a30c2174a889b11a30c28c8d92f1ae21c4990f0ba30ce2942538409270b51271364f8c31468990f13a678618c111a1d45f8b52e2504a48712fa2045b85d97229c1365099e1769998548c13aaf855a86658e3)
(k 7 31 0x1271ae59c8f8c90e643cab8a72b614132c678b527a4dc4ccbf0a0a3e3994d14d27a5c86596329a5f49e97f1261a5290952525d84c8f217264a1608142d5118b0fa494879671ae32c989360a314d13c9b8bb0e6859692f6196879511ae17e2dce289d32a35c419292b68f89b12332442d5704f4cc93a8622a2864e9312de47c4b87310a2fc42c8b16a5444692919e26c498791722bc650c11762e4a14fc2ed0711e4f94b15630c8d913)))))
(br 93
(br 109
(br 100
(k 8 27 0x11f20cbd9852e252c1428d876494999610ae29c3b8af0852fc4f8b32b653c50d230535852d6a184fabe19cb195124a25c2843da4e04f1d4b189f0e621ca308d2aa5444a89715f50d1b14e718a187314660c2ba1645c83893842a4a5449e86713e1e4c29710850fe0f41e4552e2126998af0b31061acc69552444fa861428584291a27a122518488ea2bc7116f07546c59a721461dc4187122e29c4f8510f21885083794619c3c89f11a2bc2d88a5c89191b20e5949e8230ce1e41e91714210a5c84f0f607b1fc9388715e12a4989f5ec1ac8f82494220c998bf1c40e22e97b12e858a722a6344fc4393913e52c3b93126629c550851842542f88b0732843788f89e25c8b8af22a29c7509f1261844589715e1c450ca120e1422e4a31856f454c2787b14c5398d22ad69711bd1f529)
(br 92
(k 8 29 0x16d13924a4ccb19270a6a8979252084a78710ea2a25f90a2242482309e17c47c1ac468f25047193e1330838ea0344195d0ee3f90a2ac4987913e50824241ae20340d99d1865241c4b888538c234bf0bf56c16d071710e22893a09d27c175072d446c8b82885d06a1649c91b12645c468f616a5584fa7e0fe41c439391124284fa161511c43f8772ca584a687b2ba4e4a48351d409f48543272504274510b2509220ba38ca493d1264a450d170be224a783f2ba0e2288450ea27c5095e266186a18c2a3620c27c5587512216c3993318615ca784566c3781fd1f24c1742ac750f233849c7518c53c93a46286859462be17e2668f9172345194f13e1468392317142ca704895e1bc468a727a4fc244871262d4998438a71711ed1f13e28c1f83a8ce2662349f92742cb3)
(br 46
(k 7 20 0x7b47c392464a95514e41c9c9310418d746c5789f0f648c2487704f90a2bc388b508a25c3788f88d9ae3d8558aa9382449f1861d44285522e48c3d8e613e4fc2497b42c1c50714e27a718558a3122242a98591c64694217ea4867)
(br 40
(k 8 29 0x12126610a0fa5593116a38ca484193a13a4388d13e2fd2716d0e32448a89314e4a44e829c9d2d632aa087f1411cc5a97511a49c54c42a6610a71a420c42755d0851142f624d4326656c538f613ab8a3e16a2424e93127a574b09494fc57c498911865c424250a86154224508a722a4e931062574a4a2e0ea0f6274a142c5745a8912e252420c9d26635c9e88f84695658c3e9612ba2743794b24638ca4a421064984e95e23e484a70939ae8b82452127a20c498af0b2454a495d4fc5fa36246057484a096d2e2524ae8bf10e27d430a12ac4e4918e60fead8910890fe4e4b891a8384389f29256c1887715e24c6b9071c6338a18b511a1f4429311e41292a6d496a5845988312621c4f8af1561424287d0e21296148a95d0f4338ca93a282308690f238c0fe428b216a6a42c8b70fe2d85a8ab5c42847508f85f3162cca085729e27c7b1561fc7192223495)
(br 34
(k 6 18 0x1861c64685f0d20f65794f22e16a4b87d20e2fc5989988916e1d48a92a03a8a32665643e8b51eca112a9483892621c4f873)
(br 90
(k 6 16 0x2dc09e1eca08cda66625212b653c989495f44f42689d282454989332b6525950a112627c5f8b30ce2143893d2922454321622a4a879)
(br 60
(k 5 17 0x1ec3983a9392a64fc2c9490722249d146234234938a338c41c670751261f4518a61540e31ec751fc23471)
(k 8 24 0x7b10712728633e5b8490ce0e451951106286b8a42448090710ee5049983a66419d5d091254282448ae86f50c9993d38c29c750a19223e88d83f2fc1ec3a96616d2dc2d90a23e1c61ec6141daba45c838ab13a15620c4287b13aa184e9263a81d4715ac1a50b02990a13c214d713e56c484691222ac1e8429c6054590ae922248998418e311f24649c4893f28c7528229c8383aaba122429ad0922a8518b709f1ec2756d2ea5342a8852541cc47c378af25256cb290b2744849110a1547d1611212746654d0e34c49c84eaca2242acb711b42c5b53d0d72d66e4484ab10b2dc8b90710a29c1916b2548d09988d60c5386b89e16e2ac46a3e11a4882447124ca0824c751ec4a4488ab14e50492a0e09f254aea16242acaa203a8b2c297507a4f428d5d1d15340756505a2dc1a45b93a1243e88d084a1))))))))
(br 139
(k 8 24 0x2d65bcb197948c5090f2a64fc6b95f2621928d93d26c1ed3315606b246cc89997e07b5b49521e26c4e843d6d46ca7845aaa21e98899a9217222cba8a11924c44e922266ac848a422248d13111b43c5793f17247cc312127a234e305f926608254ab12158c8793f0e32e42558311f54c438ada4612347c9997e0bf5854b12117e38c9196511a58caaa3624252c9b09ea3638d3107527e5fcc6931292554aca6e12135cb698d2aa664b88bf1962b44e8b919294a8617e286648530ce25c35d21262266948a5b12192658c12cc56c4fc5287b12e2cccb10627c52d33262236ba89099e2ac2e45245251b13aad8ab2865f84c491a7e2acaf963286484a0afe17e6b89087b0ad4c4c69532c619c4293338d27)
(br 144
(k 8 27 0x1868f8a720ea88bf2461a49d13614c428b710e1fc3c82884286554330c30d5d29e48ca130a1e44389117e0c2ba89b25447c5f93e2a65989189e89e9165745d5232dc50c9f0954cc46c872fa11f4cc9f8870fa41c3497d21eaf8ba92349c49cb314330cc1029d1b2662a25857565424644b5a1f449d7d175244af94307227c5f4bf0912cc3c84fa4a5a8458c119e26e9392924613d50c3b9ae28649c3914e24627c618712a233c3c9291fc30c9b1740e25f89513e5d48d08719e27433c892a617e5594a09f48c6795f2a647c5b42e92311a9390f29630c8d97217e3065c8752e27185b54b14643c4993d02957122cbe90f2be4a51b15f41c294cf08b27e919330cf2524f41c90f14e4f83196638ccb)
(k 8 26 0x2244687f192284af89b15f2b65390704f50c5a8a30cf2e44892703047523e306679461463049509121c324b912909133c438b915e24e9984398254c8fa96216216325532522d45c860a929e8a98b910a4d854c429922e48d2cc10a28c99aa619c3d8cb32a5c467aea0554f53708513f172172859072b650c9493e0349332753f15a1f44a8491461ec6487f304bf18646c27a519713622445f83d8bf57ca493130623ecf85fb1a56ca3828cc92c65bcad8af16c544bda9e26cb481ecc915a166ba8891420c921c912a621426cb715f1d42fca349c24e9c8a30a54c44d96d16e18ca1a3612a61828c9128229c3d96313e2342a94715f6345689d2ea46c91a6627248c99ab231e4cc919967184a8a112249cab))))
(br 87
(br 113
(k 7 24 0xa519e2b433d7917223c5095505b4cc3f96b13915a4c4a093d0ea4cd6714b1b444c8d8d624e4ccab13722c18c44cad30ca985f8632cc11a24e3197e91844d392824f4929211064c4b705fa364cc938671726d85596b26c4cc9f)
(br 109
(k 8 30 0x2151b1224982865549ea365ecb69510e2b395b29e2cc4e45f92529e2cc53b0a0da4949e971122898214990ba1b43c87d16622c5189711522e468b226cae99227c0c61d410845136428712ba27cd112a12227cb509549c46c938ab286254d7046a365088a92748c0ab13e4d9a244c479120cba864f4c494b12e4949892f29e44c4fa525b8649432b64a43f8b712a5445a98627a07511ea18ab1434cc1d49b25e544a793d2ba9c859a2e29c8a89113312330c8d08da7259c4d88d2be0ceb895124a484ae89544c23cb707527c9d)
(br 137
(k 7 27 0x13ea385a87f09319e20c9b13e2729982423597221c5a84b9563889ca4e28cd117115652844aaa156488ad09b2aa3451712726407f51cd12fc57c5589f1122d55305592716667aa22342844f8b92dc07124a57443a8618c9d2a233caa8b511a2b44c91730c16e2d45fa8e23c5189915a2cc8b89125451cc102dc750cea39851322d46097b17e574489552e22b51b0508b54a48b13308514a689272a22dcc9)
(k 8 29 0x22e324c32ba5aca4a861d4468d706b1a2304324a195912a21c6b8bf18c6182352324c1269197259806334464a862b48a88b30d072be54452cb714b07549cbd8b72de524449361a230cb594b14a45c3a89118235d211170b750d3d12108b30c7f0c9030d2f11a51cae9552a24e492a8649c5b8b929e4844f93a2248396b1ae24e9188b1368784dc9189d2a257c4d91a5386891712a55821e18c358b50fe688ad132a185fabe286608910ea1a28a89ba4e23424c9b0bf21e2744c8751222b4a30d11865385b51514e458a695526e30c468ad1422644e88b2dc26c1d4ab16e43c4e97214629c50c458b70da498c32a2648538c135d1b051c94a4e598c30fe22cb784d9724dc539072be2accf))))
(br 70
(k 1 0 0x0)
(br 96
(br 133
(k 7 19 0x26e9888aa46284a191f08b17e4cc8a87f1064294d08b5bc4b85b8e649c21e358a312a21ca69132864c4a391f0bea9243d2712314650c9f85f5834f46154d2e22869882f847a1e4986490f49c49cab54c5245592e5984b84282895352c4b9272cc8985d17e5c85b8938b92fcbf96714d4fc2e47504a93e39899ab22fec695713344c22427c8128c24a44c9f5c419ca9a962e28785d57121e4dc8a93d21cd105f90643d1b)
(br 91
(k 7 30 0x166116156518b317262c4ca3e41cab89721e4fc25c28c1d51319235c9b96717e4bd3d24e2ba9c9ad2d22dab8855a6218c9f8c31212544ca360d11d54d2fa059aa6a588b48c2aa908c317e41c9392328eb782ad1b26e65c9789920e43cbe94d2be4fc52cc329c28e62c4196717e8d94b2862cd4909d14d30c9397d236b285184a93a30cb78b50fe46d150b30b928c9f)
(k 8 26 0x344ab0cb12f2acb89532924fc8389913345c4f8bf2743444cc6589c95529a5944393d46c204a3133524ab0cb41c2749511b55c4cd3f1471562045697e43c6b88f8d115a524bd89929a4f443c632ce61843cb1a6621e9e8c913e35d171fc2ac9ca2a48c1469990f2cc45851cbf12f1172744b97517e28d1511250cb78359724dc28e8a89521e6884cc359310ea8a93e2da9084e4aa9232ba2b49f99627c7f22609983fa8e664b793724a908a3a9a2b4989392f65596522a35c4c93f47c51c9c8631961ec488ad1ae4bc9f89514b21d1b1153252708311b32ca7)))
(br 104
(k 8 23 0x5586da3e53c8b90708fa8e8993f2462368588596614a5f84593d16e4543f99614a51832d2733c23e2264992736c5085f0c64dc478bf24633c23c23d571634cc93a16266156939392865985f9331471ac898ab20e45828c938fe55c4996e0fe4b845c710aa0f45941fd071443d828cbf0e44b87714a17c294b30a523c9d27c50c858db1710725b9121160fe9994e11b1261fc5c8ce0b746c93a7213e2d815c67296114248b913a948338d21b6448274671cc1ac5289d3321fc2e9830d24589714629c9b047a8616e8589e90b26c18ca313d27c32cb310b0fe1025c8658e241ccf0b312329c9889724e5bc4796121d0f)
(br 109
(k 8 31 0x8f9651362862144a44fc1cc8928223e9e9492643e857085a4e4a96e2863c894a6621c0e65b9331460f42b88732c10b2042e87b4a49716605b9124fd290ba214438bf26c0e65f9226b85f87112a26cb891f2742042fc9d27a57c54c9513625c3c9332c62245b8a32528a85f85f91b2044284d96e52c998792c628c4b1532462444287b0ba274c4865a162aa5f94e11f03695f2e244a525448a93335c0e84b0f224449cbf0ba9c81cc3f93254c1e87d10a25c538951662244d8a32524984b81028d8b70b7454544732244d9173125ecd71262ca4e98615349c9f8791272745189714e24c9f06b97112626c59a2a2aa4e8a307f29c4549f2864f4948b7186b0842c5bc9c9274a48b85b87b12213d1f29a14e4a88588a5842e93311625cd728416ea984f14e25e9991513314e2f89d0fe0be29c910ba24c4f95609913e26c2593d2525f83f8ce13e28c9093a224b9)
(br 91
(k 5 19 0x2251b2f66192314a29c43c9d12932c4d8ab13e9089906ba4248c952264545f90b)
(br 139
(k 7 25 0x24e3989b4a43f88512e43c57d3d2241328792613649d1509524411e5689d44c2744897e1365086197217e30d1f0cb29c21e2b4cb1ae6785593e10f09088222621ea58f248ccf1729389510e0730ce6594d2424c4a992913e2e4918a12e229c6b8d626c4591f27a24e5f89718624cb3)
(k 8 28 0x9342c518ad2721ec09f19d272ae56ca593915a5c4b390f29248c42c8b146678d703899e6589b0530d20cf2745ca4e50c18c8597e25e18c8f0671b44bcab056a169484fc94a16b88859262166b80409229999e47d2711628c4b93d25224d210810a5245130d726cb305988749c4f88f0e61543d8712be50c4d8932265089085c96653827c931965c48a8a723e48c878659164e4568a31ae2644d90b1fc10721e57ca599651ccf14a24c4d9131724481565985d2449e8a10d72644f92a1961966b9471361ae55a3604a9122444294b142494a389f4844e91321624c45850ccb11643c4d966a9899828652c6712626d470b91428f84489728232c559972a61dc3584f31248cbd8b3136214d748435ca1a921369c82a24489d136909712ca5349515a454c3)))))))))))
(br 135
(br 113
(k 1 0 0x0)
(br 99
(br 133
(br 101
(k 5 12 0x28c9389d16a60c4a85194a2dc2dd1511a11a1bc5292226624ccd)
(br 143
(k 7 24 0x60aa22ecae805e6089116e1ecaf8632ba49821d591432e4529665a8304875ac5444f49896b2ba4d43d8910ea4391e11921c610b310e6882ccc15a424c9d14b0d127410e599821cca18be27a2a64596912c51d270d10871accd13127a4fc5a54310a1926689a8d61cca30b88c122c308cf13a16e3984f28628cb48cd58c0ee9e93528e50d8b)
(br 149
(k 7 18 0x398432d42d55326cc181cc9522c1cca1a7a1764884d85a972344cd06b274122448c90752842d4b924c26c564532b415aa68cf17627cc59434cc274a889ea2a176998d117c24c2ce3d8a15dca19270be608b885a8d2674c389712a22a5087511a464524910853244556913d2925549f95334e0f6a183f12e49c9d15916a56850c9ea4a29a998d124e6084a8732dcb3)
(k 8 36 0xae95105c4ae9b51925f5312b2404b69652f61754b27a182c59870a311d2153f131534a395313149c59d510695845655515d1a24ccb4a861511761d4a4927474b92cc4ccaea3616a22a9888b24e54c519362be8c89390123259c4991b2aa079182598610722343a8bb13e1264d8592323253113345422ca32d61bc91099a2a1a4770679272ccb895510e4e83a899aba182689512d6645350b29823323044e959167654c38a5a6aa18608b353452cb29592ba9e85a843982575710c0a86574a8abe04b4f4a689119e1cca59b34cc2d2ac9a933e5349a977266a98988a35d48a8b08a8b16a385194b1dc93a4a09d494cd))))
(br 141
(k 8 31 0x2d45c822e9e98b2848c93109b13d136534c310e61c4a9790f657c568cd50c254b70289863797609519a418b525e9988109999a6483a82fa66151284998f2464408979121ec8baca18329a508752be1ac648b551c30c2e53323c0e25089322c5dc4d88328e4bc4788724452c20c9d28c50c50cc33441469988b16a24456ace27a0a6a88ee13315a50cb192267c4d88116e4f4cb05199612f20cc33044cc534608608bb2622dc3694228c4e44393a618b888714665448933126464c18b718c2865c9792d42d4998ee0872d46b0b557c18cd10bb1d51f)
(br 101
(k 7 22 0x1125a9672421bca687512a28c5444642ec712ce4882b12a484a50753044d53d07120429420224d192722d4b38c12449094727a5982e8532321bc2ccc109d204518890f63184d8b513a668ae89d0c64949791712a2b2608b519a56826c934542862cc6093a68857c8b9761229994d0ea59cb192b0ba1e445ccd2b21229783a8e22965688112a2249e91a12b404b7)
(br 97
(br 138
(k 5 16 0x62c5d89d2621364491f14210654cb719e15a2925b885204998a30953042ec5b8a353c47863)
(br 149
(k 8 22 0xbb12a2662029c89b176069305750c152cae85d8b92d54d02d27a0fc5b8d13343344a93a13a9092f10106b2744d86108b13a2b490976296338cd0c913a19c408531424288086b24c4f4c11012cc87099919274cf98729a554a994f2fe4bc26c66a7a176388428a1304334b545c2a23885d29a5942e4b52d25743384a95a52450ca892f3625753904b9362b45a84493a3d85085a972274550931762b4a48b51022381c5394044e4cd097a729a85c8b5202be8388cd2724cc6909d464cf)
(br 139
(k 5 17 0x2b420d0111e214528c930216c6ad2112116a4ccbb50c14a9997f24a4c446ad25bc26d532ea11e6688b)
(br 169
(k 5 19 0x1510a315a2425d90e1763c85115e3044788f8ca27a8084da8e2cea685089e4cc5998314d22c3054b)
(k 8 33 0x29a1763345787b0ad23e4bc4a8530ce1842546b126154449650b91c4518af21c2841c5210ce2f64e95d2921ec4f53515e1cc518b52326782e4cf2941363344199e4088c841a6a99866969535430bb13617cc909d16b4cc8f08e84d93a6dca48af1924cd4329e12c2d98b29ab3833d4323e2da509661424582da679362242889525e47c2d93309b1942358309b1ec2ec5308f87233ab684f0ca0d23d8a304e14c4cc9525e358439922dc4788fa9a51d4b0bb0a10ce0f24189d1462d44782f86b27e8f843883102274338b711ecc84f09d27223c278812322243c8e22bc2da861944587b18c25e4744a94926c5993311e53c1d94d3063342d88b58c4d426c204a315e21c52851a3e23c4f48f93f30e5983da6608127438ae2a185199a2dcd10632665340a2a5a3e6084389b26a5c44ccb3a5e5344e4cf13347d01)))))
(br 71
(k 4 8 0x4e9a22446087516a13a93915)
(br 139
(k 6 21 0x8b16a26c4397f09d2864193f12705354352cac8931360f69eaba4d454d1517f23450d190a659852c9b4bc45426c7b19c26c11c7b27e6684cc6b10e2d4bf88b09f26c9f8e20472cd4f1330c660921)
(br 177
(k 5 12 0x23223225e319a71164f53311a52c9088096e27a4045b9530864d8a3)
(br 96
(k 4 8 0x4b8b729e2040a22dd2b035a6a319264545a887)
(br 138
(k 6 16 0xaf8b507b4cc1d48d15a16aa58b712516e4e4a391f29e2d44696618c2cc3390e136b382cc8d08b2dc4486f15e2d4930bb1251d45745129e4e499856ad64bd530c928c284d1)
(k 8 25 0x2662960b52545254b4ac470ea53c4995910e51c9e91f0771922843788312e24c6309d122469210532ca4049c93611a19e4d91922c2966794629e5b80a3296ae94919e298a48c24d479093154418c3a7a56450cba99a14612266a7e1bb1e46f048ad6458318cf0ea254508b9116214254ad27429653ca98cd14a9396a11f614335353324e4988b51c41269f9750551ec1c49b2424f416a3c9332d627c4985c97116a9089299216a9e84d90e16a2aaa20c24682d53f085154468d20b514a18441921136488324710ea234a12541e4469271224d46f02a99a2d5870a78de2d49288d0ea4e8488489422549083d94a10e4e9162b233c9983c9272942e4cd139234ad0910913345c9394652b02a9012d44e8cd2dcbb09d10133c318a308d47c21d2716e484d1))))))))))
(br 102
(br 104
(k 8 29 0x2e457c29c5ca1649d5b28612e1f440962594328358a71ccc188f29e14e3f90700e69ea164c4909352dcaf92347c49cc109b20e53c83058a3657885a8e2168a83391b4ac60c4693a14e1fc4f88d4cc1725190e45c2465b858a36624998a985f4832745196f15346c29846c9923c4e5470715ad430af1463d84c94e12b2464e82d96229c870b145c11eb4a6a0992729e8b75c42744f4b126c26d1530c0e4958af0f227462c56d3129c3e969242286a488f2ca27c3f85789f59c8a8ea14912442c4f9330e6204518c126442c8a8c10a4274590478b729c608d21e41e4c382748f14e2d88113e13ead8b707926c4cc329460f2338a4a2a22ace846d5b102858c38991cc27a256a4abe14ec189922a3f81cc8f106264692c4204329231864cc3d84ab0646c9c89714e3054708f2d4cb)
(br 79
(k 8 27 0x1e51f24616224c518b5204264a70ce3045790715348403fa663e8cf2a62dcb108ca6a2049ea162b42de6094e2864c8af11f1969187b05118249832d234849d15326c32c5d87b1324e46489b16a1cc1764e96e13a609311422bc67a560a78a722a54c9d2ec9893d2560ee608530ba19c4289916f2b4328811922d45789b14233d17123053a6648c4cd1f07f41c50860a1613a5197620c4686715a2dc4c85d99e03aa1649ace24a5e4b794723249c58d350ce2bca495d2724848b9365c85893322e01194722ab7996608a11922b45a91f17254c8f)
(k 8 26 0x11935d335bc35c9997620491899a36186a18a994e17630c32d1526c578cf09b15915349448d3d14f4548f84e8b70ea5c44695f24e53cb68911429589596a1628d9022ecb4a420998730f625c4d89132c6b8a72c62ba618af19e8b8a32c254d352160a732c16e4651b26a619592d248446ca10fe454678618289493049d0ca12e28430c9920450c6593523c2341d4b712633c4c9461864649394328e4d89a8b52328589aac21610f25d84e90e32c4791b2449527208f1361d4b09430c30bb051aca5388e27a4d95304d8b72d6574a187d132b28ea1765c44d9473322649e86252415ac8a2e27a399752f68d88b91b48c6780facaa6a85847a2a4a84a8ca2bc589920731dc4997919e674b197320e53cb388f23e20ca192316e28c4c8af28e42cb9)))
(br 96
(br 141
(k 8 25 0x26a5390e5343e96b28e2425a8990951dc9c95b26628628cd108757c5344c91626a14e5b8ea26a29d1704593329a24d3510a2645a917272344af92b2b650c6304d4a726647c5c9865a44c95f16e1d48b95b2742d426a52ca394d50c5b8a894713c8f8990954ac4d48b8c2106459861ac2d430d3529caf8772c44d40a7186a5a6a50c5249d4f45695f12151cad8992560fe5a83f92e2563084ba664e457cd132c23e26a9992a2c5190cb0911fc10e618851491445886199261ca683f8ea3063253325429c9d1331dcaf84cd3534a274c69492d257d170b10c32546496e2564cd390b15ac12ac1a322e4bb068a962c49193d2864ccc195f29a2d44c88531a6050b)
(br 92
(k 7 26 0x14613930d4326a534af8752d656c8c9270a742c5795112648429c4f4a193f10251c4186b11e1bc4f83596e48d0b2424e461852d0b1864849d10b4d442d1909ca32998a88b70de3445a9471864cc4789d25c13299a4e5984acb724e24e9985512e1fc7707509f29c08e5993f4943f9350b314c2860ba2986b1664f83f8ee9e83fa4230cbb0bb08f4d4908b323227517)
(br 169
(k 8 29 0x9316e14e10e5d92748c97907106256618a32661864c8619a20691325b8c330650c53d392664645d8a59211462b44fa4e5989095110e46420ebdb4e27c49c2dda72a22b44aa925885b8b328628c484ba95b2965248aa4649c2653312b0a34cd1908b2b220cb19830fa4cc3189929612226453895aae4649986f2cc0fa599465bc9394309914b1d4b71332925bcd742c8106190208142ca715e35c5708cb025bc909692722bc5da6a16628c1625da665fc838d708124c4854316e1762b8af0feaf8464b328648c4ccc345ca68166858850fe5446494b23e998589465c443859a7a2969c8a388b27c979071ae50c358930d1286464c32d629a9a82925994342d5f0b71dc27a91a4245c8f)
(k 8 24 0x50cce8a889117649c519690390de30cb12cc2a26190e0fa0b14ac1c95549c5393d0fe2dc7703ab065a459916292b38216ca9191d4538cb10e50c618394d44649f0755c46891705984288e5656927a10eb888113d27c8b92f1a42c49e95922e90859c59a564bc90a2a0a730caf8b7176242a188f1061865185ba16344488772242dc5888590e45ca187548c49c2025b8a4a4e5985908745ca18a4ad22866893200a21ea86478a593229ca696b30c11e9084ea0e534b591f2ce918d723245c5c44a91704a91e2a95927222ea489f0c33444d5331390dc45cd711749c50d4d0d126428647abe1354cd1912729a919961a21623444c95f2a2564a699685848d1756d6f))))
(br 93
(br 141
(k 6 16 0x1864ac8f95f4845186590b286624989352f252c4cc932445a429a9593515b45caf9961ae1e4c309d2b45196211235c428b51462dc568da3068c851cc31214f45691916e1d443a720aeaa2a58a327a648b9)
(br 92
(k 5 16 0x22e2a22ccb510626c3585a9223244f5071620b54ad21095a7a4849a94b2a69c8a712328c568c3)
(k 8 29 0x45c9f8ee48cb79621b4b8858a6a544858a30b72542f94314e25c4544d82c45aa921dcaa8932b226c5186f09545c9e96641c1cd1f0cb22cb78464790a29a8851171c4cf034a8e50c50d6f2a24d448d3d19d12a3c97123e908254cf22e619390cb10e30c5b88d22416612a5194b23e3990b26a45c2b8b516256c2c4d70c309135c7116e22e56aa622e12a3c813a9193527a909171a4448c927207b0d22b5611925984989d24252c678ad0f62dcad86bac23b88a89d42ca108a8b32962c43e99229c4989116e1626b82c425c484b31266787d2020d261afa4f44848911a294288c487932a0dc9086b20e24cb88870f629428ab203ba96488b110e1ec61a2e0c31122357d23e464b710a4e49d05d1661fc6b8931626bc3b82b15a2dca14ac03b92a8b8b71461e422a588592423e86f14e54c9d0da214244c90a72249c829e999210e621c429512a64e94323e26d6f0b128417cb09072d49f)))
(br 90
(br 101
(k 8 30 0x4e8d126219e16622c632e25343f89b27a2dc5395f2a2091892ae9472a20249664089312e22c3f83e8733445299e21629469067a4e9986891714e23c4d8b728657c392e24e88ba2aa486884eaea2dca8ab209d0d6599312c61b4b88972ce4f45189516224c9199927e286319591362dc3f90b2642e2a498322e8d825c8b97929a5451b24e448ac93d12a644ce91509d5544897129a35c599a93024c45655124e19e2cc998b7216404a68aaaea4f4544979ae4c48aa921752b1331832c653cbd89b24e4c4b889990b5242258122a2668b9a226445c49d4922c48c912a2b782dd6f19e534348991464ad3913f28e1a23c9272561125bd3d22a27a8b84093d24650c8a947524b88589431a26785b95f1669c8af93d0be9223c8a71232dc5749293d14aa885ba2a27a4797158521)
(k 8 27 0x53854c359311324550b2865192115315313f47421d2524e4c50b0b96041ed610d10a5a4e56d3350c42d15091172919212721a2081175275493024f490857a2a1a2afac229c21c67a162649c8c62164588587b10b2b250c9088734e214c09151164e44c99e959661c4345070a32dc28cad87125650c28a361012dc999ae10b13a584ac8a527e2b4508a30aa1fc3888b2022c4cf2725bca99210d72255108595f3445985b93e4543289d0b945c28c8729a2649b08596646c57d3312216e4488597222c344858b313e544488955c48b94d1324782b21428fa86908ad20e124459012a208d9629084aa0233c8904494247850a7204e916b893620233d4915953422c9917b0b0a864e95319e4548da2e2861322848a89711623c9d272102a996604399e1fc2a83f1462752122e5c98609b20e9583f91e16e908b317229c518910ee57c4f8598c642c93))
(k 8 28 0x2649c8574a396b26a57c90859a4e4e8958fe688574b324ead8a99122a6a88264439012b62c49d45c3445892329c4848b059aa65acbf97d0e259c8395b4540c30752cd1520e56c3e94354cc909c986224930c189950c3a94d10e57c8c88d2ca5446489314345cada36146264454c911a4043689326c34423d152dc2cc2dc9ca365444997210e22c8b9221622965ac8d9491a249c5393a2243687910a16e8a86193256c2c49b16624495028c939212748a8732cc9f0b335c30c13326ab082b06630c518872cc3f9071ae4ac2b23444f8599464d4aa88724241c9d0aa1fc4a890a463257d5748a86b0398a30761b428c95274448c91622644f9361222e48a96b20e35c3592b136a884ca7222ccf)))))))
(br 138
(br 102
(br 133
(br 109
(k 7 24 0x959331221371bca89075bc6385899225253864976146146658c716430e4cd292b228c4e96f2a6584b59512824f42b5370b112a64856af2164638bb0ad9924884c93d0d661d074fc4a446cc935c07f48c49ace49c9889ba662c65185aaf235c194a70938d722cad179244244bb19231c9f)
(k 8 29 0x53c5f9323042fc4095928c5d8cb15f26e54464a0e1325c4608591224e85d94212a35a9884dc9899f2ea494b5b5a1fc609c115f54c4e8810fa61453d594cc1a571131664ad85da8e0b7162948949926144a4810b7274c596b2ea9f824d3f54412a99894a6226240985126324cc96b3065cc929472a24b89f854d594cc2acbb4f42041e55149d2b1290ad1372e24a8509765cc4b89f0bf26c1c456a562565b99215aac85693a15a408b496a17e488cb31c1329f89d16a1a44c418a5255c6393314f24e1329f8bf20e4184f8a9a66b4860a4a18e2ae2ad330d21654fc9916949c4dd752da4f52b09913158d41163624a5813e989712561e56951cd1))
(br 147
(k 8 29 0x6b84f820cab2a631c338a99631063444b89b13e2047d524a897d0531e44959d4ac1ae51828cd74a4348791329181820d64c89f0b194f5a5530a2558791995f52b27e504b08a34c412231cbb2fc525890bf33248cc90c7182bc82a6558c91a22044e9214ad1f14f23c4c4b084d96f2be2ac56d530912fc54d8728e20c20c959a222e9f84798ea491f26e28d1b08b051c3391e588419562d45b887344e099d16356ca58559224dc304bb15a1a24f8274bb45c45c68af254462c56a4a14729e99a622666b8918a39a28d84f91b1ae9582454b08b4ccbf89f2561c4c732c4ac4ac9fa925048f97f1495848d8c68baa565f4a597f2c250446ccb4c4122959762922824fc3c97d25e5ac9196255cc49510bb5e42c47f35c5a4c70832d22746592326652c5da5227e50427d492561466b9231531ae9492505193e68a6e0572b48d9232d620c9591f2a2494a089f12223420c4d92523e588bb324db)
(br 91
(k 8 22 0x4c8a72ae54c4d8af1265b52b22c8d819c22cad2643e89f9062369584791b25c2c5311ae2461d4af36c1326d94616336c5194f2ac2561b49f9b64851f15323e0af2652311e24c6593e2922564589913e5e4c1095932132458812f25044e8958fe27c36ca311b1a4388972424a89585386d8d69184c9465a452ccb1233045589191e2ce20ca3a360ce48c4f8a30e2144b511b5e427a95a621324dc9589591b0961446d8a359c1d43e8491469183a98253c2653135a9c854d1b2ca494908b507a2c4a093f14612c9189f31230c34a3e688242348ad14626c6b88d2620d24f9852c42486d12a144bb049a360bb4ad2311e28ca099225224c4a4c91b6274c7)
(br 104
(k 7 29 0xaf8b5024cab2625784b10e4fc4b84c96222c2bc7f2f6958c711e2fc46d230498ce61895847ada658a309926257c5f87f14e4185593e4d89c86da568386d8d209ba9248c97941242494948afa562849b0b532c48d9d26227cb490751c4ac5912b47c36d33)
(br 96
(k 5 16 0x8b92b12b41c408970f64fc4e8c312622cb788f14625665923)
(br 77
(k 8 23 0x1b61b63e8919ae5ac6788394e5e45f8c30db26e3581fd2317e6489791e2bc5589792b25c48cbb2621862043f94212a1f4af8912f68d8388499926385a9232f223c988a11764f84ac5f8ad0db2bc4b8c713e2ec6585bd1b35c245250c74c54914909f2653d08f18e2daa59532366486754b30c46c4dd291223246194207146d3f28227e25c5d9752da1329e8c723613e648a5ad22442ec6da82bda2e25625645c5ec9fa46255493225e4509390e254521)
(br 70
(k 8 24 0x9d45c15e25c63951324db5b44f823c6b9b6518bf0a12ac4dc639312f2494bdb1220430a8f92526248822e25c5591e47ca89295b4ad8bb0e22445194f16d22ca39622a24bc15136d492c42449928e156a99291062728f88b97e56c98a362964e49485198627c50a0e0a130c164de8972c46d8911921426385792611b23e41ca10f22445389f2ec2668f87b2363594911726622e9b91b35c9887d4ac30c1c52b26e1b6928bf14e53d3f02ed1715e9597923611e1c44a9392ac4e8610aba364aca703da2ea7838a6616223c81098949324ac8a4a0e4e45089525253ca313327c41c292589b64c88d97eaf82ac28c478a72c56d12227c348c717e23e2fc538c30ce1f49289f2925e45197611e4f5170bb62420c478a736c2d64a4a78a74ad5148429c09146cdb2ac3f94f1165444f8999464fc2a24897e2542c4c30b12a21b44a9232565d8c70fa4c4cb)
(k 7 23 0x22ca10f224c6d89f9470f24bca78930c21bc5a9625043a8579920e62ac999371ae14c4a89315a20c5f84fa3e31c45c5587b0388e68388f98e5d85584189536c3254114e4dc9797954454c2ed1f22c7f05886491f1fc488589322bcdb18e5185ac909160bb45ca48afa0e17636d730ab54c2ec50af21769088318e07b20e25c9c88357c5389911e31c530de22c518feb686d8711534accb13925632c5f95f26e704c288146c61923))))))))
(br 99
(br 133
(br 100
(k 7 23 0x11a5f8b31d454d470fe2dc4fa4a26e37845b0617e9f84da364744dc0eaaf9252fd270a11362cc931770c118b2cc2ccbf1d44fa6627e1824797f2e617c4f87f2ba1269e86b0c1171234bf18c2fc99892966948518b33444a49e89eabe27e6da5624a18c378930a14cc398b71a22884ad850ce4dccf)
(k 8 19 0xa4a661963b848aa666454d890a11964989293711b59d2913f2665182453315328c8f12b2dc2d44952924e4ccc488f067524b30492665f8274caa92292569591026654111b24e55cb98a327a4cc2fcb989b196569595e42be35865a7e17c8d97928249c2b224c6924e57cb311e2e612665a6e15699847a961962669b9461262cc23c8b2ba4ac1bccb62457c15a438a3156474af92516aa49712fcc10b50b51a4448bb292236a58284cf2ccba8959b612a5b89b9461224785a9960ea5fad208951c5cc598cf16e958958b354c2565a8ab32c51cbf0b51564f44a4bf27c4ac9e8bf316998499491668e84a48128cd1))
(br 141
(k 8 23 0x146618932ba2d4348c11791461d4b71892042348f08752416a3f922049aa2b58891c424d2911f4cc47c50846a66af89b86929223c5ad2b49c4ac93863186292418c127a8b8478a318645cc49791025244a92912b59c9b0ad18259ca387f0938931449496a2dc9999609d49c8e89511e47c988498531fc609511361c49489496a5f826c2525787711e4749510225c4e8a118209d2bcab0b2499270951965fc4797320c8f824d392fc26cc326627224ca33442b45f85792745ca487b11e22e6d86f1174dc4dc4d93122e6185d8c659c18656a3e3044ac3591f25e5b830cb70a10d6579a224e3446189b2522eca30bb4ccc9)
(br 139
(k 8 22 0x5b4c94cc9f93d2f622424c9e9291129b8498b326c5b4810bb0c94cd011333442964bc4bd0132cb78af13e20464aa61b63f8a123e1774cc938af57cbf849a9e08d19c2987f25e25e808c38832622844a98324457c5a9661425257516907b525271551666589989323e174348951962145084d9666885a93315a6d86d84d95e64853d6d24e33c9891f0af1ac8b4ac202a59492de53ca991f11e4cc5d8591122d45789992b29e47c5d9924fcc312b1965bcac8c323e24cc1)
(br 104
(k 6 21 0x25647cab2aa4c4479791429393f02889d2025591d0ce4e4678632dea5813a93a025993d17e24e9b893a5e16e4986594630c948c9)
(k 8 27 0x9d17e25c49ca10c652c0691924a45f9766ad2727e9985d8ce12a36ca308705307549c9c9290c64cc3486f07b2444cd2b36c3f8a12b42841764383493e488cf2525a88f12b202274479252de0ec418a317e4d8af8db24c3242fd332bc24e284b89292344d89306918cb305684896a9592914604e98724a24d6908d2d257c9e89327261c892b2b58a30a394127a5756b24aa8a3e1b65f89392b2cc0a6958b326cab0ba95633c3198916a23c28cdb20261812a64a562844acc326e484948a32dc2dc6d9332f2214cc8bf1661162c82291a57c9286112216615a4896f33223c5b8a149c2922252b1862fc6d9792d4949021b618747ca59332f2554b3859404508a311e4dc61cc917e4fc5788f8b72cc9489b4bc14b2564fd531664893325265852c2aa9593313e1565996f0ab57c4ac8116ea4a4e5644992f1511561a4c31335e428c5b9925acc1)))))
(br 93
(br 109
(k 8 26 0x34822c630ba1469b87f0a60f23a91b0afad23485b47115c35c3fa9224a1d44848929213a8389387f1a428c572b233835d0b0a349ca8917125256554b1a0e30d29133244b11170fa1e47b0b126225c1c49f2f220c2482b94e26e51851a3e252598358c341cc907322e22e47c9d40407f1271c41c8890ba24e4a8312ba45c550a3234b10a20a6349391221b45395612b13e1244b93123e588d727220c538ab11a1b42896e19214c809250734a42445722e30cb091b0fa29c5b8ab2144fc449210de06a4b89d11624c2421ec859492244a87d2442549f02dd7d1a49f97947c8e84dcd723e24c2b88a0d2168388720711f44a8871261ec338851742c46b8f21621ae858c341c9c83f844a7e1744f844a3e0e4bc855ab24e55114e2cc0921fc839625f88d8a25a82ac4588fa2e30c378571548584fc571e45a4a4899a721a44490b13a48846a022dc4fc928c34a4ad)
(br 89
(k 7 20 0x16a1969394b10b4cc5f92322e08b33c3a93d20256454c3c88b1171641f55f2b227e4cc909235f4b11264e8214c91624d824436921216399492b2584588d707332c3d8ad2349c86781ccbf0ae52c3399210a4d8cb0d224e5884595a5c42c442ccb14e5c44287b11a28c9d0a31429083d84927225c9887311a1ac4289f0a33246d0cf0cf49cb54a44ac49c488922fc9e9632b652c49c6d2c25a45191d2422166586494e2d49caa213a2351f)
(br 139
(k 8 30 0x4dc26e6b92952462d3d24215a9988daf247c1626491f0f22546191b19e508a584fc9b4dc0ad530f65744b93315abd81cca116d1921ac9f87915e65cc493112e46c4891a3689196a3041368d87b2d65fc839212522fa958d729e47c32660c999632ba28453a364a4ab87b20e21c9594f1374f49089491b52c8f9590c92344acd725492abe23e57cab91b0da2bc488950e229e5f8cf16a55848c9b9330ce6496116a33c2acc11121ec9f17b0589365f8c109b30c9d1330a9a962d28d93316a13c6097e4fccb094b061b4196988c1a4616294a92252999251535044a4a9a420bf32c9193352c554a4abe0c946caf19e2525a4ad86b9535244b9312c62854f1492ac2d6bf95b24a2849896327c0ee558afa361b44f857d1b1421a4448c913e5f4954ad27)
(br 54
(k 7 29 0x14e8d92a26e0fcb29232165c49f91b2be1d41ec07b33d69254690d65e422cc911224231633c6487f27e2569b92a4e42083e89e1ac491595744f846d990922ac3aaa628ca10571e41ad49028e1498732a5e4aa92508a4c49cab21a426c67a421e46494229e93861aa621c49d4b0a1224a491b4a41865093a236224cb0950920ae2e8732ba54c8d8cb14621ca48ab2d4284ad08d2361c45187d2021bc91)
(br 100
(k 6 17 0x4c41ac46c4cc6b2ba4a9391334f427a50aa611698850a522362849313127d2b2f2186244a08a72961255513d47c518bf)
(br 72
(k 8 23 0x559494cc9185591f0e25c44d9691012545246d43e89b49d2111a29e6583499e958608ae11621c79060a5646d3f0ab5e4518a48cf20e24c3e88d2465846589b27c30451a720a252c388930514849c89b06b2342c88707d28c58895a024e84a85599e32c32c58a42524256a498228c2849f0514fc2d29b91b5842fa9592326647c9f85754c20e48d215e45444fa720a35243c8892721d44691b2024e8c61011a4448608ae5e41f49d09d0fe679390b12347709b04a8922a63c95f15647d2121646cbf)
(br 148
(k 7 16 0x21641c989372544d80cf53d594ac619162b2c192714613e26c2287734a0a2a895f0ba52c2d5270ea90890aa646c236a39071834dca78958c314f49c285231ae9088daa610751c9baaa21622caba6208a9284f8cf17e35c6191b1e456c99883ab21f42c95f2a652c98895a1649c8da7e20e48c928bf24e52c4595505ba4e908ad0f246c51931524b1)
(k 8 26 0xb724e26e85885858861b1635c67857c491560e46792aa485b8c10de1ec2e87d1362b42d87f1a415a2c87f2340d2a496a1164288d830cab2162349b95f0d65889b1961626b89d2242546095f27e1566785906e29249d331550951f53710a1622d84b8c10a22ac569591fc7715927a12a559314045648f93e0a79824fc8f91618c2d8a70fe27c348b7136234b48b506b92a6586098639822ccf0fa5544f9252362145a8d71c418245a7205507f1a55915130c6b83498212aae86b83a2d49b93908a2a23051b15d224a14ac33c32c46cc112a2b42b861942142679594ac2d43793a3c858ac2116156588bf048d370895f4b72be4cc55854d492461565557949cc10a15842841e458a4e524cf05ba4616e609860a1234388d7266304524b70609334ac5ba9657c26e9596327cb0a0e07d22c4a9590ba41c6787111a4e4448b713f60cb893332d21))))))))
(br 70
(k 1 0 0x0)
(br 139
(k 8 25 0x2651b0ce25c539331562b4678398928a0a924c4948459ae938359b6344538971ab4cc22c4332c33d2b12758c2fc930992364fcc30618ab12e36d7b26612c40861a02344488cf1fc0965784f12e4ccbe90123e292aa84d8d22041b6b495512b624a488d8f264c928b11fcac88f13235c508ad09b2455f0d127c4cc2be3f862ca5abe27c9794f12754d2b06332cab16f0c646c8b093abe53d6312b24c54c44a462663c84799230c5f55926e6085789992b196306292265332b60ae5f46730452d690d136c22cc906b25c2649b0c12bc33d2949cb30689272f6564ab0b61ec4a89f0f248c24e4bc3b93d0ea55a56292658c91262a96d)
(br 96
(br 133
(k 8 26 0x57c4cc919534fc5585f445ab21e43a84f12221cb308b1665b4558911334ac990aca6644854d2b58c2aca99371aeab84dcc949c4ad8902fc598ad20e4ccad98d2ee32d3f19249d535e427a2649fa563389993f2ba0cb2629b95d3325dd930b31f454d7b2f255c504ab0ce58c6ba9204897e4fc37a4e4dca987f2c616c49b162924783f9375bc13a4dc4393324e10664a7e16656883ac62aca30892de1665592e13f54c39a9646c2a613e458590a119c418b313a5753f11d49c3185392358c146939561162dc5596314426e2fd3f16654c558ea2c627c27c3e855292559374cc075264448cb2b64cc5a8a10fa8ea3609b9124c4ba89f24e4f45f8410721e459a3a5fc4f57108916427451624262999494ac2fc2ce2545f16e27c7f1422ccab8b50b20fa44a8e14e2d4a38812ae19c4f89e9165bc4748d89f2ac598b7352624938d2093524c487f1492fc2645911d58c5244b0ce704ce89d1422cca997952cd1)
(k 8 27 0x11b11b4bc588bf11e4045686710655c6184bc41a3647c5ec46d2f0ea09946c9b95e494bf94f06b57c8f85b4ac1fcb117e5b89111b10630c5f88f10e518525230c625cafa4207f2ac2bcd141c48c9f12b26e46ccb1791464fd3302fd492ac53c992fe1e49785588354c488970f62b45889f14b0ab524c18a11552bc28465a6e35c4b8794ac2657d16325e4dc459215bc1acb71494fc27cdcaf20cb344908b10d126e27c3988121c3d8688d760d230a4a4255ca393357c344b793316221ca984ea564a852cabaa65acb197925e48c9f8950831565183e90e1565895146c4acc949c2aca089914f2b62389f2aa4fc4cd7d04721c5252b14b62423c5f4cb1e42a64c8999164849f94730619c3ca462026480ea45aa62acb7064a565255f12747c2749714b2bcb3))
(br 133
(k 8 32 0x4384384592719641c22d370920bc9e9250ce58c992b21a494849c8b27c8e85f9ae4ccdb19e23c558498a71560fe6b84fa4e54d2b054c9922cb30a996626c8d89311e2644585993e3988d8b31624b85f94723a25c558732565b80fe6b84992211cdb2a657ca78ab11e1b44085b84f2548909928c2522ccb788f33c5194219e2ac4cca9a562a6bf827c33aca5a4c18bf4a42566da4e28c2ac1f5374746a4474672245a44484223a22434899a564fcc095d0f4474b18ab2ba5a4b789f5c412cb8a961892e24fc5ba922fd1b08b0fe54c9f91b12b5c43ca8e23a4fc23a2488d8d22ac5889d524b497d25654c9489f554d1)
(br 89
(k 6 20 0x4a46333cbe8d730e54c5f88b0cf17e4e95127e17d33d2b101045a024c99618558c9192b30e274a986b12e22c6909136c2649b49c53893)
(br 147
(k 8 25 0x1629186788088932c5b95f11b2acb49290a4a3652d47048c6323a5acbc87914665937142494ae969484d108b2021ecbc931142204ad93723a99855aa619e2ac9123e2b41e49f0b11565ac4595b2366b89988ea6e27448c519332c64bccb17e4a44a44495f13e14c398971165ac8d85d0f22143d8511564cc4fc919966b84e95a6d84882047f2fc4b8af11247c4d8ab12a1cc518cf266284479320fe33c6d8a4a66266658870cb1b621c3596b27e4dc998e62c64c8a4865ad2544c189954d2b)
(k 8 31 0x4d8b136c252589161a4544890cb2641e48114223c26c5f8a710e204809a21364f83449b2a231857c1ec73344ab95315a4044889929e27c9095604d9a223cab13e264970839b623c538cb1422c45f94609c9b68d9ae0e22644f8ad0f62849596311e28d2312b33c2461554fc254c28932a68d8ab20211691a5636c9b30c1222a28d86912e5644c96324627c5452b1fd1f01ed2b11e36c53a36404568711532fc4888b1ae4844f8cf13248caf0892de22cac836c6914630d71061af6624624d295711e5a45f97b057a56a38a4a7e2929195346c36ca32a20e446c519429485888a1125e51f11b2ac1569595113a55c5793f2525645fabe0b112e204509554aca39532962ad0708915626cb48a30ab124658bf2b230d1d1ad1072ac6d8452a62fcac8c314419cb28a117e30c5191d4e428e6193208b36cc49512be23c4b8d715632cad0ab1868084b8391ae4f96e15346c9f9592c651c808ad1ae27d33))))))))))
(br 141
(br 102
(br 133
(k 8 28 0x2fca31362dc558a128632c0952321f57157408b4f48c98910e5455d2866844eb2a13a5594d06492a3c82ce324248c72555d28647c2c8bd8f21a579046595574a6a662ba4cd814d4464458ee2eeaf84996a17626cb90b920426663a522c44c89a8538832ec64853b1618e3587324e57cab8992e227a4d4a186b27eb396314335c346b58732865446ba6e2ce14e2145b8a347c29cc9252264b18d722c2ec49d532ce5c46b9631dc59d3308f9762ba9f8b72f64d4ab88f8c928ca58b5a6e1ae50d330831ad6f08c92215a5889f94e35c9e9966d822c63a8e264d1)
(br 113
(k 1 0 0x0)
(br 93
(br 109
(k 7 20 0x2bc9a8b0abe27e3883ea325fc2c450a522dc9389583595e4fd5105f20cbc811cc30ba4e45c89116a57c9989995e49c8b93750c1c4518a712a2149e89f94211a578870be1ec5b8ab35c1ae1223ba6608e5383c88b17426ab9a7211a32a38aca2d69b8a68fa1462ee99abe2be254b297527ec3853a9614622d5d1330e2a182854d1626189a9431722b52909114693824c631622443896a2dd1f)
(k 8 28 0x58a2e4d549272304509271174a41246309aa2e9f8c38ad9164f4999374c42f89495d47c4ccc92864640912ac498c109d46424d3f0f22d43d89b13330c24d4911a2dc464b111f3241f5571354a48b916484a1a561372fd5f1190b71d40c6539792de45c5755f32455829cc919648c48c87244106649460f62dc8d06489146451a3e122274690bf23e17c8ba520f6146648bf5d45a848a420b214e648692ea48c8b9424a85e4bf2e41164d8648cb2669f92b14324c32c8709e17c45cab0c91332ad1f11f266568b704392224cb509523e6184a44847147c3588f8832341a4792ae4dc5c8389922529389b05357c5a86f22e5098e1622566086094e2425f8a891932422c5f9561424e4d713a0ea2488ca862e4af))
(br 88
(br 109
(k 8 26 0x3026342b45953414631aba2046887d0a126429c9886b93218c8c92712641865d310d748c64b0625e95814e9e9ae4acab05b45c35c8b92b484af82dc6b906286264ad19244c28ca71512f69a85b9020aa8b85b9a227a35d210d126a95a521ae1c4524992d428c4592223226a654409ae5dcb2953252604908b3aa22326593722e55ca681ae1aec686b17263c49ada4fc9a87d242a491a2323895f08d0c95453d18d1ae98828d8f1864fc0f5350d72bc8c87150c2b49a84b9228988c8912a22e44b9211964d416a35921102af8398ee2b52b4cc5fc949432be14664853933091132518935742b46bb362669588d1331c427acc8b2256ba88115d2dc618b51a24851f)
(k 8 24 0x25e9593d1ae1ae196958a122649c5c88b9361c48112f29c5b8c3106544a38959192ce4c4938d72be50c5b9354fc1ae9e96d26a11e45850a56266978b6abe1828b8711172e52113309145c4dcc322624c9f8a71bc2ac0e855a422e46ba3e1211d44ac832bc2dc25c5ec9b91e16e3a92348451c7105d0dcad851c9b92b2625593f25e44d330711e4286a383708b4cc1e5272522dc499322565b4999960e09324dc5ba564cc65895a5e23c5b0658ce5a8338b516e44d1f34411a6883b92f4a4a99670ea4dc5388b0b947c4cc9a91f35c499191325186199219645c4d98111755c4ad3516e28cad))
(br 83
(br 109
(k 8 25 0xb91461846187d12a2ac3a8cb15a1460c64e44689b88e9a9230ba1f42347b0a3624c69922922e46909b95e15e5c97515632ca4abe10635c325750c24c89593548428c45856a4620c6b96e0c926a22d3323e1ae3a8c319620c4c4ad1423c85c8b72e25d49f9572be22c47d2b15e28cd116a1462344d4b9244264524a68490fa5c49f9350a22543084626a64899aa210635d5d09c932ba8ba94d21454c690568d770c418f226659caea4617215a2ac23244244578c312a1a4558b710a1e4571331224b82bcc90f2458998ad32d19)
(k 7 23 0x25632c45c244954d4468b71061ae5784c98617e2bc9188311e4cc9f9170c61b4af8b731a264489920c12ac5ba3e2d416e60a420af27261942024c75324d48bf2e21f43b9292922449528c2fcb916713256c5093126e47c22c8d16e32c3985b09915623c8f89d12112e468cb2ea5349a85f91f2be4c457a66285392ae11a6185c89b1962dc9088b0c14d462d5706b20c4d4a14ac57cb508d28cd1))
(br 90
(k 6 15 0x2dc958bf09926c3e8954a42dc81094a9a254409752ba5954712b08b2dd1f090a864898905ca3e4cd510c728428455)
(br 78
(k 8 28 0x14726a4dcae85c826c389562464e4b91465f4d110211a32c9f8792b64184c96e30419551cb94d48ba7a0d11b65f43c8952ba524af10230497a562925685f92226aaf92715f26a8c82bd2b1f44859d09905f8af4e4169952be5f49b9270b94d451cabb1268891133055a7a688c626aa48ad0d23044f4569024ac2b495a2e0634cc9515d4654304098221ca395f0a262436cb90c74643053954418626a57a72272af8911822b48b881172508b384086182c97e584d1172468308a115e2e49b14b45c08d344438774e48babe11615e8bb02102254ad1131865b85e58d49c8c83088d1562542bc510d20b2658790a32045b8ad22e464d2a6a0a1235514a415a156619420c34e4569461d430c4692726457cb69651022543c9212a22b4711822f25b84aa321b631cb90468750721c5391322548c87d2451f)
(k 8 26 0x22e3442ac458b715e57d7b29a3246d82da321b65193518e0c21a48b89c9562bc8d17922e2346397217222c7911725431c619421611064e4509492fa272959a21f440917484a8850caf08123c57d6f1221bccf93f2b62bea88771791722645088b1221bc5197727a31d130b6a6a97844d352fc5245fb2218ea384c55f071345390c5894a86534b295b27a12e95a6a264bc98d2925d5871511172529a9862722caa1a6e48c4d44c9961130af28cc90d617c908831392e4b186928e4ac22cab1021dc4b89514215e2fcc30b91466884088332c8d09508992b156ae94936c305350991a43888d0a35d45f87912217e6383a95126a1bcc593f1062fc3b9724a5194cc2724686392a15a508c113546431c911021e44ac990244a32b4db12905b8be4c8345394cc2dcc10994640e4948912322dcc7091256284418fa17322c872ac28c19cab0de5c84acb717e36c4a8c31cd1f))))))))
(br 99
(br 90
(k 8 25 0x9d045c934a4671161266d8ab17d2a29983399610a3c8631512ba568689024c426c338931b65081fd3330424c2554324419c6582ac7f4cc4793717e2b4438949b6266a8847a8e2955f09e9a2534479652ea2beb49511825745296e2261221125589c95a0f62acdb1fc2e4a509c8db50cc311615a5ba3e015a725949d2622142ac2ac9147c224b71312b44cc8f9421863084892e3881a42ac912724c4948b912e8f8b70964dc978a522e23c5f89b196938a695f1568e842850a8e2a251c55a8658c1e55d2a632c4dd3d15f4cc21c9701a44da92ae95a2d258d1f048aa69385ca528584cca989d1861864b98b2628f86f0711dc4583d92a23e8584397e0a630c5686308e4c49b1210d61fc8f86925218c368db12a508b195632c32c5f8b924c2143d92912a0a65593f1962864391749c26c4fd2b2dcbb)
(br 96
(k 8 30 0xab05594d154c32ca5e468a6a4dc4294b29212650d3d2721431568f87512203c97845076144498a10c21424f4d11fc4d42b5332624ac9e86b076459170de0c230c5691e13a9f847c8b1265f8318950fe26e9c95e1834cc308c92ae4fc378870ab4bd190bf0418fe618ad0de45c409722861fc43abe0b924c2746498657c5786f0514acb70631434640611549307730c18c8b4cc3784997e2dc47cd128c3442ad3322e2b4cb0d10d21162883708a57c299191721e44a8610f621c408c949c4cc5f8ab0693445c88f96e21d0b)
(br 144
(k 8 28 0x17605f30c112a1a2e11e37899ae611eae8a1afe59c9787709b4ac4cd131912fc10617c9d47cb909c9292ce5e4b094927a20c9a95d296554b913621ca38c30c25785d9161161c4ab09d13628c4696e15e0532ec2ed1f2660f4499861a4408752be1fc22622ccf8870d652c468af2442bc9993a26c3f95625e0a30e24e9862443f847abe5c8518af1761bc28cc3574274498a19768b817c9d10a2bc8e96e5084a4ab0912ec3788f0fe234578bf16e0c49502725094927e2e44e9761260ea3f90a2fc578ab11623c5188d4cc5b89b05130c4385da2e5288f89d05792647c7517e04295e4d8a111625e6185794636e8fa5228651ca493723eaf84d91f29420d1707b13d4e4518a12ac1e51d34450c23e574ab9865088d26a4cc8b9c61172ec558550c61fc4388105daba4e92927a2dccb)
(br 156
(br 104
(k 7 23 0xf26fd3d1164d432838a6622426c7b01c9561ec4d8610922245110a266618a308a17457c94992106474af9751124cc214a523413c2749b13d44c275352be0ba5189994a266249722520ea4683a95628c8e8450ba112648cb1b45b52711311a5b83d8b90c930c9e8b72ea4ac57c5f47c2745287516e2aca1)
(k 8 27 0x2261743aa3e4fc2ec8d13613a438438f224c378488fe1465288f11f15a6493d12b2145ac4d9c62dc5792909106f2e42e45594a13a5f8cb12f2321422fc5311322c4a4452a657c309b30da12c9308f95657c6d8be524534e313d2ec1469489d176bb84aca994926a51cb389d1064986f11a294d389ba9a22c44829a324f414cab15a2be9484e94238c9795e998b894903f8bb17c5d11f10cbd8a309b0cda3e5c8ee286bb89315610a2ac830771bc2b4528ab4bc4a48f8a529628c2852f2741e49ea8e09d13f2eda31561bc47d471261fd3712f0ee23e5ca6627a5784cd3733e5342b43685293a1fc988b747c8f1430a14cc5594d1922a251c4bd87296948328aaaba8f88fb321332864d4aea3e13a5792b25eb6a262a20d19423193311658cb58971268f89b8fe26c9a88f992534aa8a538cc3))
(k 8 25 0x1192560ab24c28c6108f17e85a6615ea58858ab2329388f92e29224c9b8c928628c10e4589b146294bf2ec25c2fcbb2e449c57d3338c12a488a10f24643f92f07525c4fc3f9732324bc4b8752e422c9995657c93828caa97110e1465592212222cbb03395621cad0f22e42e49593327e1a4578a51462acc313510252445b220ab176618a30ea50843913050aca3a8e32561ec4ad711bc25e99a2e22e1723aa7a22638c9592f2dd5d0c0895a9661a524e815650c5793f26e508612742794913538c64815a36839192294c59224f424d4d0ad2847187912e30c55a6627a5c92912b49c4f51708abd83d844956156858a33442ce2be4e94d0db60c898bf2f6216558648751422545585d2bc228469865c443aa25541d4d10d122c1d51713d644949312144fc49cbf0fe4bc2749995a11442c530911c4559870ab3445253d09d126448b725245ccb)))))
(br 96
(br 104
(k 8 30 0x30c1fd352865346cc5083925e51c6b0f22661d5130ab04f2244588511c5a89508b1131162545a96e16e5b49a83b1121ac2e89516a4bc4b8ee1123193f0de2265784c9860d6a183a91e49855493133264478b52fc2be4485110a1ec2e88f0f22d45f89515425c22d1f0c223c2a8b71025183a99607312e2d4ab1021b4ab89aab60731553313233e22c5b8731fc1d58b2ee2bc45cc31465381b4539564fcab8970b730c458cb14641851d33186524272558a317e5241d4b950c20ca711f0fe624b395b2962fc4a91317228c4094957c9d051a7293849c751961cc518b90a72ac474831272fc0da8eb32858498a133255cb68a715e4acaa92705b9270fe256349551328f8898994cc1fc9397e1125a8832ac164a313305947cc315f2925b4418a3186224be9351394cc9d0bf2961cc5193142d69)
(br 139
(k 7 20 0x26a24660c9a93326e26aa586d0a99835a4c08b518c58ca718350d5b33e286b38989025ec9782c47f26650c4289d0959122ac811322845c9a908b1562145089966435cb52929e85953363427eaa84a963312a1937172525211312b65fc9594b2865c4d298d135524368b3aba176909550ab2055f)
(br 144
(k 8 23 0x6549b84aa863c89a8999562ec4e92f2be21c429a90fa44860c9587b11e448a730c51caf91d5241f435c951dc2743496a13d63c8e84acc327a1768e895abaa8830c8947c07929d791d40ba44a6a256b886195d2861d46914316222d8715d1f42055f12b28e4749a95f4cc5543491d1262fc458792d44282acb68875e4654952562a2999870c350c5247309d25caf8b510a0f222d5d5a47f0a703f94e5583f9865c86189d04bcc30fa3196227a5589f83e9124ac5a4c30d22fca704aaba1b4618559028f851d5d57c8e860c752be2ad870a323a5a85f9725b868ca994750ca58b7143156c385cae215561d5f040a668f84e8b90fa4ccafa6a312b58408c31721f4228b6a922d457d7d1ad2465f5332d2ae84487f2d65a45a93306b90263c731b45513d23a61c26a3492b26e558510b716429c5d13d5744396b2661e539)
(br 90
(k 5 13 0x3f9962b4224c31561a48f8a8a722642c4d70ab49c538b9)
(k 8 25 0x48aba274498390bd99243853912216a99432260a71fca314915e5b85242ec8929c9b9432263183f8324a718c1845d1620fc2495730c113325692a2998538b3a3e2b6a491357c20c318811265ec998d717e44c3089d15e2dc5109108128c5685395e1bc458a10fa30c7917716e2665d87315e60442ca335a58c4ccb1b3e4bc28c45a2630d190c914351cdb9631515e4a5a9a0ad142464a187d16e6e4c2aba2e45fc2ba8f9432ecb10b12046b84a8a1a9a2329f83f8c627a9988c8a261830c4596230a5d8de08b2c4b89430c6186568b71721ac6bace0c32aa21c488932c452c6b2bc30d2f099976af8464c315e4c813257d332aa2e4979262664ea260998feb38b127a1f49a8bf91610c398831262b6578b70c327a4cc52cb72ec24d5f15d4bca712f2be4e44393d0c31cc3793f09547c1f49709535c254bb5ad2b07f1624f43194913249c8984195e2dcab)))))
(br 144
(br 101
(k 6 17 0x54c9e8890a75443e8d72ba2ba45c9ba6a2d4af85f92a2be29c4f15d26638c4b87d0dea183796e27e2f89985896a5c44b8a71fc22c6d)
(br 109
(k 8 27 0xb6ae257cb09231534d4379292c62bc57d3312935c2dc5a95f55c57d3f22e26a4e45ba6e508e301d8bb96a6e42beb6a5258c9b91d28471a86051284439350ea25c5796912619c284a306d23438aa2151284948318ea1424895f07724c4388d1e45f94913900f51f5c445c690e238c4294223e4182708716a1063891714e48848a7e1225f8509564e8186948615f4bc98313d4fc2e88b26e1e4bb9752da252a984b9294cc4f461a6a2669182dd1f574b589b93d45c22c184711d44d4519560a628c5b91a244b10579332fc3f83ba5647c1422e96a28641850986126274b10c328c30ce316f26a47c20cbf29cb9)
(k 8 29 0x9aa5258860d692924f49a830a521d4398ab2dcc488d09526a4e84a4b15442556d27211f16e6191208f962126508670fe21c2e8d730c4687515645cbc96b2ba2d45391623e12a9485f26e48c9c88916a26c5ac5b95e1424e86f22e1fca487510e36818ca10a1a2e2d4b10fa1444a8932d623479079294286508952522ac4689d12621c3a8a50d24284589524406330c5a86f0952dca12ee2743c87512621c4693714a16a489172ae2bc7b01c5171cc9194727a26c45d293221169c9792ba29c50cb529214a3d97e129254a891f57c4ac2fc71a2e57c5a97211a38ca3)))
(br 90
(k 8 19 0xb115114b50c3c858a4e5fd6927a524c49390de12a488b92be23e4c49e9490ab06915f14347cb74ac2ac391261e447ca32c450c4589313a2acafa7211f0fe24c558d22149c951244284b78c2a3e24c558911275243f90b1992c45d15d23e2e44894e27e12b1dca11ae274498ae83d8931b44889592a256254450952dd1f0b729c284948b90f229c7f144db15f0b14fccb0950ab1623f84908732c3698917222c3793d45c2162e44e87f36c2549308a29c36cb11462524d97e0cb22caf8a317e2e4a5)
(br 156
(k 8 34 0xf21b14ad1f31e6145b95d2925bca388717e464a192727e4d4a98b92be23e077214578d74cc4b8ab14e4d44cd1911f2fc10d3f13f2ba23e9a8e317e465690539424d48b0b894229cc915d1ae2fc0e24d5331068f8afa862325448f9712869b8a89c6488b989892b232a693d2aa5249194b2a650cc197125221c498970ba2e4bf8671062fc9f8ab08529c618fe07f284b70348a7266266afa3e2bc5593f2c64e86b91f49cdb0999432c6554ad93d2964fd1f13f0ad47ca724e26629d350e313624c6593a294c795317e5187d)
(k 8 23 0xad15635c144a10a12e4589b6162438cb0ad0a52fcba8a10d72c4951355bc4dc468c914a284a392b2ea4d4a713525647c4accb1c64dd4b14612b4fcab91d0da28c659471aea182b5330e25c43983f10e29c518cb1bc14261850a6a0c6588a32662a23a8589561c636caf14357c15aa497e0c35444884895a48ca709111228c22ca72f2aa84a8891162dc7d02fa56658959431354cc71a2e26650ca997527e18695a3226a28c959174f4284b895f1122968f8bf11a9484d4a494326e0f4719b62445f8770c39b699871a2e5c93a02442c8d74cc9e8791424a4b88c3544b48c908a286369912466d815a48aa24a88b0fa45c85)))))))
(br 144
(br 102
(br 113
(k 1 0 0x0)
(br 92
(br 109
(k 8 17 0x1b528614e9a850d7f47cc68b193f282564d122e2d412358c8f94b5cd330a704eada8f92317144c5a9494e450c588a7142c2821cbb0aa1732ec3f494142a892723e9584dd3915e2d466d2516d4ac4d4a70a745c4788bae22e2898d60e22dc4287b10623c638a194624c8b97120428216a48d732ec8388117111e26ca31b328653c3d8814cc2055707531c2664fa2618e2ec9594306f20563038962214af22e9e8378578a32c45652b10e24c8b8a720e2662dc51a3e0ea58c4e84514206347c692ed5d)
(k 8 27 0x49c3d87110a1dc0b22843592b2a617e0d695a4e4f8c710a52c1fc9399e21c5884291a24e338998e210745c4f8430ce8f97624e4cc810d118e1bc4e9061172ec9311e1a25b8298b526c1a29c81ec9f15e244ab0ab51c24cb72a213eb88998de0f6bd83d8ab18e47c678531024186886896213e8b95126c1369e96a16a26c33cab16e958a58ab0cf4ac15e589366646091f13a45c205714951303791727a20c9f93314e59cb788f27c5b8ae9a29183785a9024944d94b14e22663971087344a3))
(br 148
(br 104
(k 7 33 0x1270db196234b118e13e5788517e2d41d4b70cb26c13e9194e52c2c44f5134ac44c838d61074acc30b108d20ca3029c4dada6d4ce98d2be54c4f95e52c9f89711631cb488f14632c6187d2b26b413a9a9690511432264f4ac92f2565588f116b684bc9d2844d91a2dc0c85d16a0a53903d858a0e4fc9ea6a48c53a8e2964ac919370af5b44e4a309f4cc9f84689d15629c478ea2664192f22e4986d8bba7214e9596924e5651f)
(k 8 25 0x30c850ba23e5d85da461566d85da561764ac99a0e0c61164f461a9e1f4308a30d657c2ec4908d2749789f08b1fc4d8971263d84285da0e156898c70672744d85d9b61165195e1074cc959231865386191e28e28e6190211e49c3392330e4fc9785d11a47c958c70bb25648d072263489188b2c25f46d8998af1261b64b86b0a12ec19c658ee11a28c8b0d715448c5d91f2262664f8831fc35c29136b686594e08f23eb189d1365f4a58d71765b889a8e16d20c26cbb22e29cc30fa0c341cb79531174cca386da3e58c4cd2729615620c99a269a820c8b14e35c9987d1362852b2c40691462157d284b5))
(br 154
(k 7 22 0x1a257cd3865858c658af12f30452d135bca984ea0e55a6621cb8841c31d1f4cc8997101ed4744c44d1720e54c9b8b186da4e2fc1829997632a9f863a8e8f8898c118e6889c96e1532ec4193722651c5f98621cb888f91729d690afa663045397117645c43996045a725f4c58d14cc619431b645c58a963486399e2049e951)
(br 52
(k 8 31 0xc34e423c27c2ec9c97e6083f99636c3e895186139274a10a1186678608aa0ea388b5045aba58c839622c6b0a664fccc98910204fa2e254679872c220c9c94f1864ac9f8b511648d335643044ea4a29c19c5088f2c620436c3a8c3162ae844d27256608b49532c65ac8b27e2a649c4089129644caea4a8f89f83f9434ac419a2023cb12ac2a98724636c658c312e2fc6389512717e32c9d12633c5a893a4a4fd331a229cafa921832c4af8c11865b8998aca565c489832d690b4a4eb78a1a0e47c9592314923ec48558c162cb88a98b75645bca48cb57d5d0a11229c8af93f1754709d18245c9591326631c368b50e22145088391710a1c4639332262855f12a9e8af92733a6143a97d23e1221c43a8cca7247c4f4675b422d4716d0e224c5f91730c5b88109d5648d)
(br 146
(k 7 21 0x24e658a38a9a665ac978cf0bb2ae5bca492f196ac95d11f30c9b93d16418d544592be8382c93d5fc24e176ac8b21446888125e30c5251752c2ed710a888b15e3046b97b5644187d1a22b25b8971225744d854cb119e26c6895d49c498a727a95913)
(br 44
(k 8 31 0x12758ca8a6633d492d244c9596247c638bb2722745f8af18614423c751a21b422e51c524ab23e30c959621449c824ea4ade228589761d55d10a2541860944acb10baac9270c25089582ad071072ed3311e32c9f893a725c452d4714345c4cd232262b2654c69852de8f83f9232e25a4aca6e1492ac574bb196544beabe6082661428f8cb2be9597f0d14dc9796f30e634b89171ae4e5590a26243688524e254488751c4274256419622fc4f89c83924428c5f9791ac18c6f0b157c8b89992713e23e9c83f92232c918952ec088ac9a21d4b891a2e22de54c3451350c4e55f11f1c45c52322e654be89519e20457cb10bf5453d0caa464aca88db18e30cbe82c51f28e2baafab244cb7)
(k 8 29 0x3da661f4468ea26c5b8c316d2eca393d35a18e49ca105a1146782bc9e86f10e5a4b88771462fc5b93a2f22662e263ada5a48d02a0b4d68b682d2ec1866d8c71a24fc388b747c2844519e1c80e457ade30c689370e22e88b16a2be32c578a316e1a21745393e23cc10c16145742c44a832d332044cca994336c1d47d1861065389199e3449c86786ba7a9581a23aaba4dd47125491230b1574be8750ee52c5d8c71b6b085b4d10b69622491730aac951))))))))
(br 96
(br 91
(k 7 28 0x1070a5834a72b193708a4d444c4e47528651c4b833a96114408512f61ec5f93713e2552727e8f844d530ea58858afa166a48458a9a8e47c4a9761251d44f91d28c13aa98b193f2729b88f17d2cc93a4608b5ec4188f296b788f83a9a25c85d9372562aca88b916255c9791f29c116168a58bb18cc3)
(br 63
(k 8 32 0x13e558c71020a395349c9f95712a1949e90645849d1f24a344ac93a9582ac5d30c174a892617622855a3a0ce13e5d8ea35c5f88f08f9769a89385d9562044789d65418e95a5e1332d4cb0b90a25e4aa88f17e52c14d1f102274438a19561f41f49327a23e68abe11618e55ae22a21e49f95326e2e4a70af96223e5587528c21c4acc18d710655c579330ab2ec2ac9f54426a5d8ea196b889e95357c2ed6311e0bb2849a9720ab266a8a3e15627d4313328d070b198d2ee59cac8d72be1372ecb91029988f13a31cb985daa649d1708905592634811e449562fc4a8930675643989714658822d3327c2044f8a21563a97116f2ae8b84589331c5548713711e31c278f225661819c8912b25d3d14b12e27c958c71861ec5786b24e224b905bc9b9565dd332e221ca9a7208b1a2559591062245186393e286998790ab26a9c841986126bda3e898a393709d1025245c93750d23)
(br 83
(k 3 3 0x1171471394cd07)
(br 49
(k 8 25 0x32c50c2c49c831e9ca6a998b92b2474ab2e221cc184888313e5544cd5157c1629a831d434cd471391394f57b05992631c4f88b2bc50c28d631ec2c4cb44c4cd3f0afa6624cc196f2e2554a494f2a64fc6594b45c51d2b1072965a4aa89526e54461963045cb90de60c3d8af4cc41cab10e52c6196f0fa13341d3724aa185c96654c959762864cc6393928e1ed2f0bb1512cc5a8d111665c2ad1311e15cb792f27228c8b85f85f97628c57863d4929e26eaf85dade194a885d9121665193e0a6a9851cab13e22c8f09f31c16d2cd490de408524ab4bc2c4790559172ecb94cc3764bd331ae60ca58811462cc478c708a44c5a9171ec4ac4590e0a312a2ecb10e631c4e8558fa22c6891727265a4e1622bc2de378952ec8b89e91e4dc4596d0b11724e44094b4cd23)
(br 158
(k 3 4 0x22e2c46594b)
(br 145
(k 3 5 0xd726e44caa8cb)
(k 8 31 0x2743a8b147c5795632c4a881063a2632c5893924c344510b7a3e439b915f1e4b883993345c09d5a458a2630c3e895102cc81d533156224b91330505631475a5330d1154aa91d2ac1ac390ab2243c93906713a3a8a590e2e48f847c928a30ae5442e8752fa2c4ab01d51f30a5d4be95124a2d4348b1102558aa2c63c8af13921ca584e8d616aaa8a98b4abea38448b12de2bc3586717e32cdc87922c27c0d263a3e21c9288f87d28c2bd47654598558b32e51304e4892a620c33a3e1f49b8348b127432c9709d44c4a8810f2286a4855b726accb85258b51c6b8af13322c1564e9532cc5ca562a615e4acab0ab51c4cd5f0d211f2ac5f8792c6254518870ee2cc6586f27c1562986f2e4bb0471161a21c87b0de2ec44c8710213aa88438921e45106396f2be54ca1a3e5444b88114249468979045962a386388b2de4bca88972745c858a922cc8e8d709c95e1bc5c87b10e5d8a360c2ec598cb45d27)))))))
(br 101
(k 6 26 0x12608d1b12b22f859a8e4bc3d8931366898b0390514cc2795525e21c9297e1845189c94a5c42253d0f21a49d00e49149c8e96a2aa8b83669994a21cbb05289d49d5109d2045b8e3)
(br 137
(br 113
(k 5 16 0x2145c9411864942d89b0b718627a4e4418910ea5044d93524e5793a24a5193317e0a245917)
(br 104
(k 6 19 0xa18732ea27cbf9632665b56b11f22c9384d9661365189a94752c55d2912711a95813a2fcb188350c9597513624c9389c92747cc58e25583ca3a1594acb7)
(br 81
(k 6 23 0x33d331262995508a21c598b7172142619250c222c4d81d4ab4a44f83aae21263282843d2522ac5c88911630c9d05093a4684f91d25447c3088b13630ca5)
(br 85
(k 7 30 0xe2116124b7864c8d24e45c3989f14a1d44aca589b07e64c4e9630e61dc8e91211a4590a1fc49891284224b508b0ce50c418b31362846909d13928494a6a00d64488b154ac8870be15c3b8a630c2482b0b21a49c87328426630c2a85b2d66793d0921ccaf0624d44a8810ce2343f89316a2e8b7)
(k 8 22 0x224930cf27424c7113603392b30ccf11a47c23c930e622c4886189b2d45984da4e1363f82e8af36c11a948750de494a596e14b2dc478928ea0ce254af06f1fc23c8b274a106196e33cba87111e62cb58790db12c2d89491626c5284d9122fc8108b8c32144f8a093633ca592509f2d424d1d0c194126d4714b24413a6d98b28e25cb195113e8f88e8c312e27c4194722e4a53303aa6645c4d8679861365a83a917274abad62e210645c20c6f1224e9292341a42785326651c9c8970b626c2e24e91e13a94a6a07f47c9998b28e52c478cf49c2a2a58751224cca099d26a61cb309393333cbf96707e55c46861a524f459a560db12930c9d2dcb9)))))
(br 139
(k 8 24 0x13630c2ac8d2ea204c68e20f6449490a11e4bf82ec2ec35a66508810d21e4c697f0be428468c338c554b504e9225f88f0912bc244244a10a12ecb30bb0c32849502446b166999631361eca509301c54336cb193a244b78b19c62aac3820cc31e438c970c32d45289495e2c6598418530d630c2cd490be1869b8af07b2fcb98db1c699830d5523cb901865d9554a458d1f16638c5558750c5ac5592213a2ec4884888b12e8f8cf166a58950cf2d452ae227e54ca09492ae5c4bf97329e5544d87198727e16c578ab1422d44da8649c4188f27c52cd1)
(br 147
(br 104
(k 5 15 0x15e66c2a93f1166c44388517e28cc296f0f226c256999372525bccf)
(br 95
(k 5 15 0xe23c89d09d2e45788d09d4a53311615e4388113638c5588f)
(br 69
(k 6 16 0x3f8cf1565085a8912743a89b1c61b65187b0a3294478129662044a4718ab2d616a2e844a561843d8449221e44a8a511e288b7)
(k 8 24 0x1510f69997623c4d8a316e12b33cb3614a59531c616638c488c615e0ea7193a20438c9589f0fe2246d814a508910e23c8431494945ad3f2a65d8b709b2bc5ac4a8692925dc3f96d0b54bc54cb9a8e5549d02eccf24a4bc4d87f274254a511e2142a85095e0de4f87196ea0a861b620c4d8a31662bc7188f21c36c4d85db3694827ca115e11238cb70f623c5988105d89b284cf02e9129585994a254a49296c450c57c3b12b33c4ac8315e19e4d92f0cf0c65988f16e286518e30e30b547c871331432ed292e413e28699a3e20c60ce31290e32e45796b25e254b990e0f2528cf11eb787192b1221c64388d2661c65785d99e13a2bc8309d16a3889c93e2042447912a2944cc71966166a48aaa522d6478a226633c3d8971465e43b84496a2bca489d13616a5980c4b52ec20c371024a4ab))))
(k 8 27 0x319722ec288428d21463d87711e0e24a894a6a0c6598a194a618912be0f218c488690f60c24e89f0cf0ea5288f0912fc4ad830bb2cc5cc3591a9985d850ae218c349161422e4810a18a50ea1744986712a25cbb14214c4f88b071186234a311e4485d4c31220cf2be25495a869985d9162fc478811262665996a1332562c88b26a27c3886734410a958aa0ee0c2528a113a27c458d110624c3388f17e3f8a8850ca8a565a9251164d4408a11061a22049a986186468770bb1af274528930d21fc448b52145f848966176519560c3684418bb116274ba95f33e5bc518ab2dc0d64f93329e24c3189d10a5b44188d08330c9a87504cc7127c6189d0fe1ec1fc770a124c574832ec13e5a8ce0532ec6194613930c8f0b51725f85d89d10623c30c8d09f4a43a88b1465b82982994220cab36c30c52c9997628c5f85d8b7172a08b311a1765c52513e19e5444898322ce3)))))))
(br 99
(br 102
(k 8 32 0x2ac1790ea948a1a3e5589110a36c9294923212e3484694623c3c89f9352922445687922e5f86f0c223e4393a0ea5787b16a2dc13a6d9172562fc479472e42549b11f11f0f64584597e1843b88d27e49451c999422d41446f13610a26c3d93e12b1ec418f211a0c64f97211a22ccb0659222d44590e2568b8299170c220c378ea17e47d2916e5d82ad3314247c959020a88e247cbb11f28c2e4bf09f2543a8a1936266a391716e2b45788f2266482ed1708713e5c814cab0ea52d3313a2443084d8833242ad2f1171563d83596a3063789988322c2e48f1132ba464c294913a244a30b54fccf0532665cc4cd6315f19e5184ea2612a1a4b530a2262fc8115d2dc13e2dd5306326e6d8750f617e998a313a47c1e86909b5d4b916932c0eab48b93445d4689561a222699a52858e3)
(br 96
(k 8 29 0x2b44f933404b18971462544099657c28c8ba964ac3d92f166146a69830b522e1ac1d4d106329e5549b93111350c4392f16a5245f8318a332c4dd190fe0ea26e448a33450110202f91228c22c910d21fc4d49d24a2d51347c2d22992523a45ca48aa29e40499853d3344c8ca565582849c92b1a2494ab2325245c95f11e5944a8b30f62bea596f2dc27c6544386588b2ac89844a6a1468f8b488a10e3c8610de08f524d14044cc518f626a19627cba8b52ac9f93158c52481051a025b832d493128e83449986b5244751f24a28c659132cc204898c59129588e972858464659332de5ac6e50b0696544b86115e23d1308952c3785b9022e442d490cb1ec44d2f29a4fc22d2b0f2254654494ab18b18b654aa88315e2dd1318b47ca192b27c2aca58bf0f2254ca966316afa8e11226e306518ea26a8995f0bf166a083a91349441889a5653c2544d5131168f8a5a2e1fc4394d2864bcc9)
(br 90
(br 128
(k 7 30 0x112be93f05992a097966a4933052674a793711e4091f142ba82254b5544bd3115d2eabc80c57d0e4624a53024e412a8597e0ad272584488a25e459a2604a96e1bc478b303d892678730ca27c528a10c2288710da14a6884a90211642c8727e272bc82497e4bc22ccb59414c5083f94a33c4f82892a6e49c865a5e2f2898f21125245f98d3024cd1d068a262ba4088a29244d690458f212a678bb27227c528ab1745a529)
(k 8 23 0x8f84f8b72721b6a4abe0f65288b14932ca18ce96644c5242924895a1144f89b2724745980e9761b4870a12d24e4a48bf5342243f8a145c1a440a5207b52c544578a11361c44292909f1741ed390bb21c8f9b60fe4086d8408e247c43aea23c10e6d89488127d131172ccb906b1c933a5985311e6789485699e32c8ea5e0cb19e4bd492725580d65a49f8cf16642cc493114234867aca1cc2747908921626c2cc791961bc4f8a69b62f2568bca26214348a20622bc388a13021544587f23e2e922282142b49652c2286a48b34749492a136216ab83888516e9591d1124bcd1))
(br 156
(k 8 23 0x458a89762be5fa6617e9b845ade256b58978bf5049485d92f4d42fd5312b3444d8870b597b2ae50ca7a022a222cab94f0ae50da716b5bc9b8bdaa61a2a688089d2ac19e42b360b79568093514f28c9b97b11e5342accf4cc5ac68a8e1369481bd2aca6a6a6149b97b5ac3c8c9172344a399d0fe66d1f0b31bd1327e0c22660f6568a116e1d447c692865d85b8fe2bc4cc8f93a23e438a895611f1569993f15e5fc5b8a32c620c4cc9d22c2fc4187f2fe47c9aa5226c2745c84e9421143c88d16e16e30894992899b62f61b61222948b0f6a09731696ec53d9b16e29e4289b9410fe37843a862f6af86495f4cc26d2f17b33ce31012ba21c275292aa2269a9492864fc958db09122ccb)
(br 78
(br 148
(k 1 1 0xa1)
(br 170
(k 5 12 0x8995615644c285695745047525e33c6744bd49184af89a880a928b88592b34445cb9)
(br 80
(k 5 13 0x379171b61a44a88b9662ec146459560de21c8592b1b61a4611720695748f90b12a494558b92dc468d1)
(k 8 24 0xcf1bc2ec8b843946214479c62dc2b48115f51c8f8ab14f22c4f8899a215665842a16296958408d10811a221c428a315e1a4c095612a5b9350bb1e47185599522e184c094f0f25e513404232898579c62e45186f16612a5d8750f236c658a4a16202af880ad625e5d4c18ab4cc67aa214a36c36d332fa2545183d8de19e1c87f13e22c18c810b32ac2cca18db1c68b83088b0de6fc8f93f1a452433c5f11206f2055105f2ac1bce30ae9022248b2b43888088997e1169988f1662fa559472161e4cb0cc8d21e48c82fd191161663487f0b3255490a55d56914f1171491842acb308b60c9789994644d5d1722923791f06126622c8f88f0de53c4f9652f26045ca820f63c8711d4292458b32864683793308922c8b94925e22e598b94d4910e319e51c1c68cabe28e6892f12f6542cd2b0d10bf52cc88db25e1c4ab12f45d25))))
(br 92
(k 6 18 0x1fc4dc6b2e64fc958a13665545989b9552864aca58b310e5d859a322667188596f2d626c57cbb0534948911927e2deaf86e050b06298892aa23c89a9e4bc8f8cf)
(k 8 21 0x128390a209caf94f11233c8c86118328c146ae87b196232598e308b146858998e204ac688d119214a515f36c4642b4892ac19e8c8ab1b42ac3c9421012821b42a95d136308db15649426ccf1429782b48925632cb48b30cb2fc266448594a5464378a140444c998750f64ac9f8811662fd1f14f15e50c5f9130da47c790a51fc4f82e844a166d808514455abaa59190791b65f85508949417e32ca51d437842c658b352c3187b23236d9f0da27cbb0a495332d2f08738c530224459561fc21c7129423c6f0f2234232808bf29242c3f0c612a464a492f0f623ccf072112092a492b2260e43c8db0f628aea17e17e4cca7abe534184a6aea0b342cceb061b42fc59a864d49f8e30954644384f89b2161e48ca5623e27cdb2261669782ed8319e27c6f12f2bcc9)))))))
(br 113
(k 1 0 0x0)
(br 109
(br 133
(k 7 23 0x29e1251f49991f1464c44a4bb08b4dd690495e415cd70a2083176b48790ec26e5d99214f274ad0572d42757530a0c24ac4d8972be6245189d162252a89021942844e94b27e6642782516e16cb794f26e1768f8a32e45a44c96325248c35d3310625c4dccb14d44c27cd10b2a7e9885ca562ca4949d63424a4c499256282b49351766242b86529a3255d)
(br 93
(k 7 22 0x14315e15e27c2f94f09d675332629585bac60ee2196f13128c2e4378a1ab6418a193732454c5a9334a421c1bcb91432ac10a3b9434cc4f8d68ce0b11dca30a332453d2916e8f81ac3189d0fe4fd2b1465fc60c8315c9188f93915154c519432ae584bf96f11a53c1794915e1e43d86f0458f69493f0fe2dcd7)
(k 8 33 0x4e40be9c88d26e57c9a9131024ac256c39561e4a894f29654c92a3e25427c8f8a312a998a1ac61323e93109f1465a84f8992b45e43e92925c47c658b50d6458518ab13a5082493603fa728f8cb26e4ac4d8950c22b42752530e53c5a8d107f22cb184e8e20b947c8111f5444b96e0994a4d707732426458cc3a8652ca9937163284568d713f53c9a8b5157135125524a308b19cae89297224a3f85ca822d5510a115135c5708b2824884b8508a88ae27c4b84911a519922d229a688fa102988a88d72a61f46b14f07f35c9b9132a222c358971721aea18a188b2b46488992926a2cac384c8f22e49bade09158c9d4cc19c19cbfa861f52b09995655cae8810e22745098b2962e46892b24626c4197f192ba82ac949ae2b41a52b10213e4acb90f22264589a9928f8558d745cb104e8992c42747d0a34a44a8d115d0fa3444c9235fc35d6309f624252a89922664b81e5294c44a53906b2b4af)))
(br 104
(k 8 30 0x1390a4b160e4ab9832be54cc691724a4d4634a39354a426a65afe2264d4a9a7214647862cab47ca58792744e4b71420d651ca58832e45a88b95d2bc1fc32c5788d1724dd3312e2d45ba561724d8610bf48c0fe56c278b50b653c264a310e141574b48a362c21d2332c50c671364dc5c93f3321332464dc4d9172ae60c9795b58c9aa5213750d7f12e28e22e132ae9562e43084f8f266432c9b09f1ac634b7142898559470f228e388b711e578b6a9628e5bc51aea316284578b912e6644da5628e0ce9592947cb102c4cb182558274cb2561535048f93304faba9883fa56494ab09f4dc990cb2d42de53d5327e9483385b16a28c1fc692fc1945f84c9363c8558a32e50b)
(br 139
(k 7 23 0x1430a612906d635430ab4d45a5410d60ab2648c98331a95855aea898bf11631a6589584e9960f63f9431134bc2ac8f0ab2d45c89595e2c6678bf4cc648a18af2526b89493348c15b14c9891928254ccb89d4cc2fc333065fca796309d50c4d84314332c635232de1969485589135cbb)
(br 149
(k 8 27 0x4dc2d4ab21628419c579321e46583a9823242860f22443a88d2ecb910a254304ad0a11f42accf0992bc5b8579ae1564d8999960cb1fc339472a642c9f95110e2b45b8c112e2d45d8792c416216b2bc858774cc67c5b2aca98cb12e2dd1314333a2b48f8cf15e2545b8659763045c93a4f813a1641889509e54c9f8790f616c5b93e4c887196544368af0b914c3383e9761143090613e3042c4cb27247c858c91942e45890b23e1e465813eb2b327243094913a1f41d467264419020672c41648318221c658811321940ea608990832c41f4be8d22d2508b4aca266a884199e13a075491191326b857a7219e2c5372ac2ec9b0b144c1252ad690f22742899b0fa4d45a5910ca4c4409512268588589b3248b)
(k 8 29 0x5341561561f42748b27c3c85d8aeb494f14626c42cc904f942948898ab2e45a444d7952c505314d41162743e8b731254ca79631469a8b91361942269a92a17e649192622655d10b1924643c8c11321945195d1626b85c93763427c2e4a31364782ac9988999e28c3ea6a2cac694b1ae1464c9021822e44ea9201f4998d235d3509d494988811764a4cc9492325449f16a63428c9932c176ae8a133e42d230a9af23245d8509725a57509d0fa2ec948c91721bca99191324dc98867a922d432a7204ca52658b523e33d43)))))))))))))
(br 96
(k 1 0 0x0)
(br 111
(br 133
(br 134
(br 97
(br 147
(br 150
(k 6 19 0x438a5a261325f8278b92ee5acb0827a02aa8a593e2aa27d5913f32c718bb1ae16b14a228c72e62ad2b16d0ab6ad4709faaa51db910117635cb68c1ac2948a596115951cdca621634fccf)
(br 159
(k 7 20 0x23e26aa799958c379853225a40b958d4f20ca382789132c32d8714f1222acae9210d61952309d324324ac92f0de574265232ee5ecc396935e56cc698344c292a38339325f8274628a5534c295b2ba2eaa38b5b1a6e4c496112232490a562b20c22d49909965453ca112b5a464921554136b397f13260cc28b90a353c2451f1922aa5b9131292fc959b22c627ccf)
(br 78
(k 7 19 0x458ad8ada023246393626a5551315561c5594718715665889a3e4cc2b64c51306b2aa2e4b2ace95889a4629e19eaaae629e44d2f14b38c3248092b0875541c845a462ac565cb1475dc22c4187f256b99292ce5ac2993332e4bcbf0d906965440471942202564979990fa488450a2262918b4aaa33c95)
(k 8 27 0x17509f14a6286284acc514d4d56316e5c8bc8e25a4524a105aaeac6862a6209117e2a8c21c611a3f8a50a117e628bb19c5643145aa92808a485c8cd18a4ccaa886678a393326a334314338914c45f8b73642ac5185117e1dca78c511a648ad92b03393616311d2b1633244316323c23d130638866b8558b60ee26c509060ce918339c62aa61c2197e4c85f85598317e1dc9594f11e27c439672d25f44689517633d7514290827c13d6726c9197f19635c8f8bf4a45e417228c3684d90e628bf4c45a5650a15842155d24210e2845c97d296a495506b18c19ad79692da948ab30614a2ac1dcb917e3353514f2c2678a387d19a19a9492112264821d351923f82e5131423249097638c584ad95d2025cca797d2aa5952b05f98a28c528cd1942caa78bf48c8b))))
(br 143
(k 8 30 0xc3ace9a8c92de524335731355f4c996b1695344ad6d32a62c59d810875544d4d70c397353cb7995316604c997e28ebb9913062e2898b39a62564a4c999f32a62cc08b9ac6554c89832ce0d94d4a3ad25b55b24229e2ac4288d18a29450987192264899652525a44e9352c6978a488b29a275591510b2aa22e44e99b2e6624b195553cb5979322604bb9131921dcb7959252918b396318ea58b1949242544d39830c61945585585c8bf156aa9061b2258970772b62acc90952525b8b38b1a5248466a561726386694951d3f)
(br 151
(k 8 29 0xb49295742c63b85c9332c612e3392916e4da9e17326d5b03254f282819332744a4aaa4202acb398b14a274d99634c5691694a52b24652cd49651725e4aa92126a524bba7e29e57456c4ea964fd591552d2698b1a5a16a0b730e3b9323245c8aca7e2562544893a34c20d2d2fc5b4a08b511a1642a8c926a0e6ad881172244c197d256554a795d183484504d32620c62945594f262564b28430ce4044c9692baa492935c2de2fcac99f26626d2d2ea2aa1925f92b4fc5955d04ca7e35cb89354c513)
(br 163
(k 8 25 0x1720249964cd67292172128bf33e52dab1c6055b564a92d10e2e4d716d3346481295110221db900b292504511631312c6969552925044892303e2749f94b19a4c8b18251232aa324b488b32a95a9e13158c4c84da5a334c28b918b2fcad94f1c652ca8ab22ea1ae335512624fc439552b227e335631314d44c54b15138c59165256534ac94914f5a55d02a2baa5659c52a9e17eac8c92924d448cb1a664682f2a59332aa2625fb2a53cb095d12d544a48b9a9a2629f8cb13138d77062a9e29e535594842545c89d29e284a4801695aa22e448cbf1925244d8cb2c617e4ad2d09529e58c5c84c97e6b898a96d58658a59634c45a4aa8d72e64c52b26a2c85f8b917661c719692c2554a489129e2ce334b496329616a489354c4a6aee2da0e440895062524c29750b22444b45d296545590b92ce29e9991a1514accc9591922ad2115157571)
(br 107
(k 3 7 0x12a99955282564b9921)
(br 167
(k 8 29 0x3ba964a41dd5110ebb8ba9135f44f92b09094d2fecb8cf2b260ca5a7e5544ad410b2a66275731c620c09598a4cad25f4c48b297233c808bb2e21329a97912b36464898aba56433cb8a4217e24241a5227ebb973052a62a58e361c12b2fc529732d25647195d296c3921177244a484b99219c61d2919e27c5d916146b1825d2b2960b552c9b094a965a4830832565c89497e2624fc9116329661c4a5353247189595144c5445a53f2b25246494b19e4d541163282274a8ae60a5325210948c52d4544a527e61c6c85f93a2964fc71ac62026784190e3389f8991c644cae9752d2564679012963655559c5c41065052b21c5dd3119e38d230528518c517226c770995752b0da0d94fcc91734cc314812b22564a84accd19267c278b92b25cc9f1554841069f94210c55425d3f24c1325f93a1425d85f9210ca48d4b04ea66808a694b10e306b99552460d248d411875645d9210993251312b38cb7)
(k 7 28 0x9695d38a694baa5636413e9699928256c338710d2544a48592626144b9972524855915d31c04596e284368a32624b4990b748c21cb912327c17e348ce9582e49d554555790bf564264770c51724b84acb931c264628c224c246959b209927ccf44c5542e52b2c2184a48931b252c9192215614920c364a48992ac284a512b2e56708356426ca30691726989592223ca592358c44c44d4b2aa2fcc59612924845599224232577)))))))
(br 103
(br 137
(k 7 32 0x16731ead9af2ba5ecb69832ee5ccaa94f13a48cbf9710ce4849996e0892dca789d2c623cc90b7534554649720993149f04197227c688cd132254ae9312b231427d4d28261c7b09b25aa884fcb747caf84fcaa91209c3c87b0c66644b89513e23c6696a2aa658a689a901172a78b198e36427893a3e5d85189f14a2ecd3)
(br 113
(k 1 1 0x9b)
(br 101
(k 4 10 0x2d43c97312a9395118a60c908c9)
(br 143
(k 5 16 0x59d292b25343b84c8c94d4909712aa156a48649212e46889a976192b9851a5e0bb224d3)
(k 8 29 0x2c69692129c04294eb197240429cc912f31c5b85385b26a21c5592122c32429c64ab6518294a365d270b494e484cd12d40c294d301a2554a74fd591dc18329d275b4a88b1a824cc4046ed5b1a25c53105289f59cae92112a1f4b48a3266544a09492aa33433875131404b50a50b9554b89512c6af8538b39212e44a8a323c2424a4a499730e2644a9030ce1d4bb9011925849a9334fcb695f13f4c57f13148c1729186496e5249a93325e1ec58c6490314d48c4e8d1132242aa96928225458d310ce17243849c9b2665b84da02136ae8c19b24182546886d2dc3e8a510e5c43195113a58caa98720627ca30b92aa4cc970b957c2aaac9211463248f09097233429d272d54f0870ee61c919760999350fa5bcac9412baa78972022ec2788b2aa4b4192a793131a18cb18bb09e4b52718e4d94d2a248c698b51561ad73)))))
(br 100
(br 137
(k 8 23 0xa324e5f88d2ea55c509550772ec368d113e0fc6386297214a3145d8c713e554ad8b952c50428d5f17656c4f983584294a09320abaca5547530211a2a87d17248418aa7ada61409b1d53f5d45544c8bb29e9391f12d1329983aa5e25a4cdb90b2b2a6e4a9ac25b8264b73124845f8ca1756544789f25e57c4c8c5176274489b917e194a796114415f142ab8c714648c688bf0c65a4a791f0ca2344889952d710a58752f65acad9611225bc5285bc772fc459872c6a795505db2a5d4bc899165294b098913e938605273062952d0c08bb2c652c7554c4cd410c4a8213c1c86512227c52a7e2e231c6314f2a60c6aa8bb2e535)
(br 107
(k 7 17 0x24ca70732ac29ca099a53c1ccb708f1b43e8c091a4cc2fd0305b99a1e4c388f12e40c658c72c63b84a4c727c4d49397729e1e40671b4ab4bc91073116334b90a525e5244498a2922a63145298520624c96a8e18aa0848ae21472e4499330bf1e4979710da27c668b70a2a784cd534a521)
(br 102
(k 7 25 0x58c31c5b8a0ada53c5049494e1647513e1c4509320ea369610ab1540a349d3512b58c5cc770aa25cb698d1354a44f94a1564a41a9331354fc2c8792be5c43698d2fa17455d6d6945a4beb0a29e284b905b9322ac5f8555d41d4594b91f40da47cab09b18c4f8972ee1dc22d4f0f22e4910992826244586b0b2144269a50a51e4264450aa27c3486d16e1c4488a10fa614baaba1632dea087116e1e43e9852ea328ca94729e69521)
(k 8 24 0x26a18c274c3a5240ca9963132554c494704ca5eb99231554fc4cd5f0a59720f22e4a71351462a97511a2525b85d0a31761a4398c71d431c6511f2ac1d4558a518e2ecb98514bc22c958770da6289a89917613255aaa1b128cc096114e5741452f24416e34439a5e3384d8bb1163e8af8a532c17213a558d917729e299474d4ae85caaa25a60cae87d6545d4592661724c8770992941d55f1354a46745c89594a638a492914a62897a465fa4e1ac29618d5d4469a116129547175524c183a98a14a948575754cc654949a52fa5553f1552e52725a90941))))
(br 91
(br 107
(k 7 25 0x3644c49784d93124e4cc3686f30e29ccd11219443820ccd24c204ab0a091624cbf2641cc9089f0a63149787914e4ccb90b90b92148d08b1360cc5585b1511e43695525426c2243289522c2d89f0f621c2989784c8f21542d8674045394a13222c93a260419163a8cd0752943d8650652244285c8da0d64085292a4cc398a71fc09526c4387f0628ee27c83264c387b2265a84389992d24e2acc3975126809762b25dcb68a526224cd3)
(br 137
(br 93
(k 4 7 0x5642965347522434c870b49426891f)
(k 8 25 0xf21329f93e1366c8aaa6a21c3d99b0a14840f25089f34c22c4d8ce1a23149a8a5136a084da664c42465545c91660c3d8d91424cd2712d2821b29f95d2664c52f0bf13226c508d118a3345286990e5182e5711b2c68a784c8cd14a274628b494218a5c9314fc6c84e8d92a29a8504b9932998b494d55c31448c5f9162845ccc70b5132688628cd55c7514d29e364bf95326259d711ab08928caa8d917253caba5e12e172638c50ce1d44a8519421062fc4d86b2648702d4a08d24c53f1414bc998a50a24d4d306290e0a3224751511e4c287d13f19c3148b0c52fc2849f0a1294504504b28b94fcd393534c2e4d912ac4a562821ecab83993e314998cd10e4986c85f0f2224ab8639a126cc58572660de3986b0f614a4186396a18eb889f0c724c4089f8d8a8212b4fc99a9a628988550d2124295692842824c93511a534d11351f42046c99a27e2745a9592624d4998d134d01))
(br 113
(k 4 11 0x4ac5289b25a564a88d32e22acaa89f)
(br 93
(k 3 3 0x1271a21214a4a1)
(br 105
(k 3 3 0x23e17295901)
(br 102
(k 7 27 0xa3826698a8e504ab9064849f97f2a21fc22d2308b1ac298732b60f25389aa3e1b247c4f8873062accd8a709f93222c8f8550a23a94612727e5fc3995d282989332a248cad92123ec68a9a52048da92654f32a56c978792fa4cc544b92a66041e5352ba5cce099119149cb08b48d92a64fd311731534c4be95d2465b442961344908c196d5052b13f11653ca892110227c22d5b23e498a891f09b14a948bf14e36501)
(k 8 27 0x28e05e9598a344538a513a4d826d2b284bf8590bf14d3449a91f14d5b4438a50854c44e847ca313a6292912312910e5c4c587f3025192f2a64d4908d12da55c53d331474b4b9a565c8688b512a22c529561753444a9230e60bf26c978a112a52cc898a136558a72fe3a80d94cc9b51c958ce18a2b6689260999365f84ca7e29c3995d0fa2850104b5312b6a387714e48cb387323e555770830ea1f4508628d10951d49f860ca69993443b8954ac9b0fe2743d82fc991464584d8629465c85f8c511252c28c532e610e418951649481725f89b20cab0a315526c9493e15626d3304597e314398951422744f93f48c5cc5593313e5548f88124633851d232ce64cc187923e27c958732521d44e8b512a28499afe2562ac254a32942d4688a513e1a227c4a89d3329a84398a4a4314810891f426ca1404262ac95509b4ac5592f0851462ac3d8c513a5f9b29381725186f49c4994b10e55cbf9772b25ccc7)))))))
(br 98
(k 1 0 0x0)
(br 137
(k 1 0 0x0)
(br 102
(k 8 30 0x14e9aab64bc638b9a3e19471ac628e244cd9032ca55ca58c7584ac98d2be48cae8a393e1474fc9785f0e626d2109a9322e4ac9ae0b958d330b91654a58b17326648c94aa22ae4cc718bf2a64a5712021c626c808d13621845093515b264b48d72a248499a8215d1294fc4d5672ae2e455d511b2266a997516947c32c5cb6249d6317e1b2a38b0a429581069aaa256ca092160417c99897969246a085ca42694ba8d924e2ca94ada12a15f4fc750bf52c2548b1473442544cb4a122328812a64a45c8d30aa284264a50d94cc4289484993526432971296344a39592d4a0a625594f)
(br 77
(k 7 35 0x6b81cc990fe4fc214a71474052f2525444995625ca59490b521c35cbf31c04c4bf654d92ac9d09520c2064c8da1124895b029c9d17e21c3e95125a1744692914a559961dc4088b0f20cb2aca10b51b22949f0a14845182455b2e416a0d23a9331b2264ab242594aa85d09d2fc4088d1422e432c6d0e61e4458a30989562245085516a484518b931c228853445d94f)
(br 177
(k 7 24 0x5cb32604a896912f47ca48c712a27414a6b88d11634435c952621a44792b40414a254c72a222c4e87d10623c358d126431c9794211f49ca892f52c2e4948a516a5189385c9ae112544c713a194439b212b20c6b86714e28452875116ad835c3e97219c348652c22744c8a524428435c979722aab991f2c252c6886734c4d4969732625046887d252252509512922d4c183494a658e32ac3c94f)
(br 187
(k 1 1 0xbf)
(br 79
(k 6 23 0x24e5c8d71125b4ac8a11291b2659651321143284e89111252c9092f1321cc7510a1a21424a43a9011543b95111222c2286510a2645d0f21b24a832c9134c2acc717612ca78a5)
(k 8 35 0x5a85d9ae2842044844292d49c52842aca4fc9a868a625445a9720a535d291212924bd1f12b176518990b926222c438d12a21943a88d13a6c8284949492aa438d732c2b6938d952c32c348b514a4a897891a4e0aa9b24a9515cc225810a752c9086b1a2638e32aca7803f4d491322504c69892d25444d5810995b42452b08a4a43c8a30fa224b288529e4e86385513504ea4e959c6214659511a640c488592944d5712aa26654cd70a52ec10a4597214a18e6b89d29e47c931711dc0a22e52734415622c4c8919724842e49108b35c998a30f24a5272345a97e0429ae21c2ce1f4a88a725435c89091294c282897214a8197e112ad8489a62042fc294d70ea364bb0489a635c4c89d1b414a49d95292554969511275d4c28d732c1a640c892d47195609949cb88732aa25a5a84b0b219c5d9310993643c8b931c2e451cb510a2ecb89012ca504499a253d59))))))))))))
(br 128
(br 99
(br 97
(k 8 27 0x24e2d29598b2b24a46497309504714219d130da4c85d8e62562c9490a15544e9470a5167284a595728e095294cd2b214693823a262dc4e83147c21c9f04aa5621c208771ac2842652b2529e889ac226a25e55c3f85d10e1ac2a92708a51d2b26c14258ca516e1044398119a28cac86b2aab284a88f92b1b227c2987f05a09f254cf0c6528350b21ac4e8c92ca328226a5a4e58c8791e15725a47c938570e23c8730fe22c4786b09944c5255913d154368b992a40cae97113e5344395535c2c64a8a312e2949484a9162649e92f12b26c6488f93a14a3f94b2ac0f24a8a512644c1e4a10a512a23ca389d2b24c8a4a522265653d0631324a45586511e6b84bca392b05b1fc9913a25c5594b26cb5)
(br 103
(k 6 20 0x2c62ec28d1f2e6314bf9670ee12a3587b2be55c4784791614a3189f0cd2ac62c669310d61ec4d94e1565a903)
(br 137
(k 7 21 0x5853f0b75ccb69592ba5444d51f1274c44b53d25e132136b992f2a247cc397117621d6309b5ac4fd6f08910e5843588f0a31cc4585b2625cc62ace0cd59c4385b12e62c628b52de2fd2b12718c4b54d1612ce5cc2dd2b27a316a689fa3e1929385b89b2645a85b91f12e4985b55c2dcb985b92e4f94b)
(k 8 33 0x10247c6c8528692a652c9e959163344429292acaa85193a35c1acb50951dc47c6b8970d725489047c532a252c9f866a5627a449561e44bca58cd0ea4d87716a50810f12e66a5617c328e628c2c8a1314256af94e04bc96ac654ca888b2be344ab27a29c1d90f2ae4fc49d2b12e28c3c8e61363b8872964c849cd719a3181aca308906694e54429c6b18b2c225c458a135c732960cd1cd531a20d725613c5288b58c8706b252264a32ac1bc7759c478364cd0a528c146938d90d25449d32c32c6b8af86f12e43c9793f1cc528a329623c9f08713623e5284d93225a6b97e25217e47d3125e5cca88891ae16d1465ccab4b48795711f52c4f92617e25a275532ce58c14e96a7a24e948558d64fc2fd1f0d722c54d4b2560c666814a8f97e2143595528c5b88f9766484a95929629414ab395d4c49e9352a64b46288f2ae35d03))))
(br 129
(k 8 31 0x26c59c958b195665c59d770e6574ab94d09b4d4275332b651c658570ee4f49698623c30c2c4558a4a564f48714f256a38156338a15bca50911165f4831591dc03298611c2b8d90f616c4186197eb7a9e4fc4989f27a2ac6991e16230c9b028ea791e1ec418815bc4d98a0b127419cab13651d9708798659c6997313210e5faee1b22ac9704bc65b165594e988d49892f252c999471472626c99a19a32ca799e15629c2744d94b2aa4b4c30a5334658bf3241b2344951926744296512d3149e895a664d4bc95517e23c679595841569f92d2a24cca590f2be3249d95754c2d4a78bf2c229cd7)
(br 104
(k 8 26 0x4a84ad3f08d49c4596d2964bc9993d3349d8bb0aa4d44285596a2922d4b292d0ea47c4f88d1264d47d13209516a558590f25544799923e4d4b129e2f226a9d85889523e53cae9791322daa49411410b15b45b97312a4acab94b26c5044dab23352754c23e254cd5f427e4ec5895f30aa994b2fa574bc95925e4cc8f8bf27a1b29aa262f24d4ac94d2921149d92d30a1944e83587d1560f26692a12a42895aca2824b55509690e47ac21551cc469a932a0d42c4aa92f0d6664b797d3164e96710a1a48f84287523c3299205d8ab26a52527584cf)
(br 149
(br 69
(k 7 24 0xfa294629b21641f46288d14a574669921564a81f4c92c4488274c92844d51f0812242ad310be95f49cab8892762945093d5243c89902c46698a5343c95d2dc5d95126a4f4294c293d26a26a3e91f28e64891112524504898953640fa20c9d28c334ab0a516221c4a88517c698558b72fc2925b95d14257c58a62a985195d10654cab8ab1765242ce629620d69e8bf0bf27a4d89dabe2ae6684d9654fd29)
(k 8 25 0x8993e55ca385f1361566588116a21c2949d0f22446983584e8cd1766c96518a0a4274a30ab5f41c8628921b23c85d83184aa765c4358791352ed6109510651c4d88d2ba134659565948109d14a6485289b4a413a2ec950f2324948c52841e42ac1e54710e25c9391327cb530c2544888129e58c5187918a5384e8469b25f82ce9492d2a25246493d23e4bcc313b2525281ccbb54c488a713a2fc7709f1922fc890149254519861e481274b393d08144c3a897a5218a5d4c9113192a986494949c28cd908118a18a4d8950922d4538610d2324cd17e27e334d31132245596e186204628156b792930c9395327c69913113324990a30c529a614aea522ec4e84fd29294294c91564d44c5330d326a898891220d24c89516930cb1))
(k 8 27 0x679331292d429cc91132dc0ca558cf052a3e35c5d98329665c678c925e34cb986b956b784793632c52d3d09544c59c3c91358404b91e2c28989b34e47c95294be8c93640a12ac3c92a5b85a97e9a81a4408ab19634c948990ab3253517626a2553d11f1044487702551327cb718a2fc30c6c9364e849c988b7252365350b72ac6785597647c274bf18a4584d444ccd09932487973112274a495b10e47c5d8d32dc488bf0bf14a2dc508b50fa5a44492930234c4c4cb1925b4ac8cd2be55aa626227e18a3496717634c2d2349962a61a54f09161c4fc950fe24e4ec5a94f26a1fc4c895274534cd0c95f44d4ab25e19659c6988f4a419a9986999624cb994e4f8bf2b647cb1)))))
(br 137
(br 99
(br 107
(k 5 15 0x25e4853b2a225e4ed5715107f1dd6732e58425a3646486b55c5084b93e9588f0511329398654c658bf)
(br 98
(k 6 18 0x4f84249f2843289d1720d24085c9161026c81123a8694b46c8510ce61c9192f4ac2f82f8ab93611cbb2dc254b50849122e49d86313625c3888711e16c1cca119624ca504d96e4c8bf)
(br 100
(k 7 19 0x9d854cbb0d630c4b93d60c26c5084ed872955715318c49c90a9616e30c4793228249ccf1795442e5550850ab8aa4d979121284478770ea3449e8c497e27a328aaa462ec9aae22ae5c449d6329633cb78a62a62aa3684f43d26435921151684594bb15714c4eca9b168f8b6842afa5944fd2d24658cb984d5515045f89f88d17e2ec6146d27a4d4a08935552f)
(k 8 28 0xf22d42085927a5549587f11a0bb30c1b0618811761f8194c31444688f022c5106d0ae6193e0f42c98b10a3581596a5c8204b90d259460c3f97530a5c44b8cd13a594c342416e5d8ce10aac83282c94626c284bb09b2d4d10bb09f284930bb0b71352e4510fe5285549d0369425d88f2ca1949a85d96a1842e5790b91a44d4469712aab482c8f216e35852ac616a688509265643385a25613a1365d89a8d612c5a9724244a85c94a24c26cd121c4ecaa8bb1962544788712619cd90989995fc6309793f27c6887708747c0e48f0ce1366c8688b225c344a30b9554cf0a505b9769d9670d61bc47897116534274d113e1365a86797208b2dc570c632c2ec9322408913f22c9a96e27d2b25e47c5a89317329633c1989326c479321b21461b2ba8970b29424d86b1b739a4e8365570f249c8f916246499592dc2548f8a134424ccd0a112629435b1623c2745089711e294b5051a5626c991963a8bf))))
(br 104
(k 8 26 0x1acb917927c22c990c954c264648ea1352e53115324cc591f0812841ac958a134cb70b88b93244097610a099214ac8510fe5c8810ba12b2e43093b33454ca10812344985c93e1925d8a9aea21ca3042946b78428428f65b4a087d0ea28c5d99e2a66586497e24e59c49c67a6a204468671421764992b13e55c3f85d90e4e8424b723e2844c8bf2a64a82542c9334d41e9b534a24cbb89a97655c1a86713520462d9508112a3a8408b92dcc68c92c41323244481c89d89a352448419b20d42392126247c1e859135324b92dc324930ce5bc4acbf0b92743a89519e32c650bb1620ce9314b42dc7927eb497f0bb5e4595590891944eaa62e4b5)
(br 144
(br 50
(k 5 26 0x4087518a2144985f0ae21c338770fe5f44698b2de192668970b728c6986499e136488cb11e2fc5a895)
(k 8 27 0x628658c51712dcba8cd26a26a348d720435cc90b107d12625c324b129a57c3b85710e1924f8cd212a983c9a628c6b9160d7204b517e17627c528b112e2048f08b2ea334628790a14241fca516a6189f86496266c338bf1861860ea649350b22948f16a488d49550c5962b09090b10e62d46555118a5092a0bb08723cb10bb654618d70ae424b8af21552c45d8c516a2dccf0950aa95f106544ba93b2aeb791e2dc2b8851ae16e2c4a518a5042dc6baa65c55907f01fd3d4d54d04b96e26d8307f21c9d85b9551064f4850d72aa5d84f9122e226a9d9921852245d8c90890bb35d3b26a4f44fd8d10e5e4a509f14aaf84b8a695f17e26c4faaa2ec6684ec9f3244ecb709f21cb114b176316aa861a5a13e4ecb71ae1624481ae5c4d08896154d2a64ed2b08b3242e29694d3169e98a1552442aa4d93e214348bb09f2941292d1a62dc6493d33c18a4b84394f27e1cc3d93e28c4d84f94a49caf8892d4b9))
(br 149
(br 79
(k 8 23 0xcb0b72766488d12a5f4c483ea123344189b135284628116629622be6485ba12a98274c924454cb50c913a212618811942c4648d305196e2c4c51864c81324096e32c97865122424649121166b81ac618ca25c2dca997d2de3249795f0c34c4c50349162dc8915f49c2aa618fe2a249d3509721c25c28cc91dc29a2dc5198a9184587f2c435c0faab92d29e4ccb79313144fca31314bc22d5f12d18c9a8afa4e2982d88716e4d8a69ab2a228c4e96a18a2745187f26a21c5894a2ecb9)
(br 76
(k 6 28 0x32416e5c98a4c458c6b0a25749a8d90fe1d44a85c94a34c5083f9460b248cc31531064e89a8952c424e545532fc2c4790bf17c339162d41ac54c831ae28c288890ea284488a98852946c99b0ce1f45a89d204c596f)
(br 50
(k 6 18 0x4b4d91725b8d31962765049a98618c294d70b914a244870b997254c448cb534274bf09f972988988b2972544338d7336be98b0815bcaf8b5)
(br 190
(k 6 19 0x9711217e49c9d0b7334ce9310ea254172aa9352c4628d722c2c4ab89710235c9116a284274670358bf18a504988d72ba2548b0952443396908b2845a8b130c1364eb362621e56f)
(k 8 27 0xd90b909d2ec51992254698cd1ae0da509161463189110e5bc17e4a9571922e457c9a895554585332c45bc590c2972164c50d30b73646596919200c998bf18a5bca52ba15f2b62542c41f1672945082dcb93242fd691ae5bd612340c52e4aa9270ea3246b92f1425b8b08812ec488871962fcb78ae2d42c58b09f93a27e5c95726a53c35a4e9355a453cb792736435c9d99213a3245c94f26ab889a9410b94ec770114d8972164ae8950be45a9a08120d8b13b4bcc30b709d93f2dc6694f0c61164088726657d6132e49c2ae49c6c9165d8c51ae2d45198b2de24e658e618a1572462d2a79161d4848bb1425b84b99216e2885b9b22aa5f855cb71424c43c8871b22c4a78b517216ed888d0c52944093a17eb78968bb1225bc5a8bf35c65aa606497628c8b0d7036481314648d714f2e55327e21c9796e34c658bf0812745a8a13165bc89)))))
(k 8 22 0x6d12a5886515530c4c898aa617f5846194a0b154cb514f17154c9e93b1361369889eb164ccc5091ae20b748caa92712e4ecaf96708b4b4c514a0a6448459621994b59d062a7a2953119d2d4136cc99e5c82c69698512e244b2ace14b2e5712ba32ebe8b2a6657ca994f192554a89235bc2a2cc9232aa5a4ae97d2824c4b187312634c4f4890b526d2f0bb09f94f5bc53d990bb172b093e3644b814b2e4beace4f96934e2ed7105291ebb8b096f2ee2ec6996917e24e5a8d95542ec6689916a1765c8e60b949c4b93d1326485849f22c2fa93893ac23241925fcc32aa2d4508b11a6b385daee1049e8811362fc122589b24e81624893ac3827e52c6b0fa2c4b91765a4274a123e3644c96e0cb554c08cd0cb58c4c89397229464aa69a85b89d92f30cd7)))))
(br 143
(br 99
(br 97
(k 7 18 0x26a25e5357312f52ca8894a7660cb389d8c91942963b8975241dc9aa7e3321954705a8b713a28ca494b1950f0a11472e6c28b525248cba93f2961e4ac88793221e5c84c84b9422e4d713b5553d04e88b2845a8a510e0be5d87f1b225e918d70d70ee4b99b03b27a4c42e88114a144a492a12117c5189707a21c3f8cd16a274649560772e4554509490a24f45a9230b24a932958e3)
(br 113
(k 1 1 0x147)
(br 103
(k 5 12 0x1231a22925c8b743c5a8b192309528c5a9762466489f93b2e6cd85293b19c2ec4ecc92ac1dccd)
(br 100
(k 7 23 0x4f44843c909099334bd935019ca7294b89350c49308660c4f553054c9335cbf05f94a428d3884956aa82acbf49c1dc5388f2ec1265293a00a4eca116e08b2fc9e97224e4bc5c9091355c4559460572949492f12752caa89e9295242945f90a2dc5d8a30a54d44e854ca542435d7114c33458d3d10967d23)
(br 76
(k 7 32 0x2549f8890a23443287117324ca38a3b0e49c35ca50d717c14e6b8c61261d9561124b85b1631ae238558732e29194b019ca135c4bd6f0c648c2288513aaa90f18a2aa3b8458f20a529651caa84b2dc24c5928c1d4b503d21c28cb90339ae5f88f)
(k 8 28 0x4489f84c454d2125e9594d17e8494b0460e6939712aa524ab0b231425825e558e61ec258b19530952dc2594a234438cb11e2745f9762d413a5598500ce4a8e648cab0ca614b289d25e2fd093441163ba1e1122a64bc4089eac6524448508a225c7311a5d4a395917e294d70d90a69635ccc784727e4bc69d5316e0ec3b8a7424424cb18a5f4478b5035a4e4389721e9d85082dca992f27e61c919b21643487714e0ce5093d0f203394255a522d45fa5652c1d4528a114ea38c521e6683b9720bb224aa8c527a4c421ca10ca0be6889dade2048783597233a19495909246172b89812ce2547711a0d61dccd0971126588f14e2fca309d1b21ac6686726a5545a84689d1122ecd118c15615684a8e5245cc449ae12c2c89714628e4e88516a1ae528bf2521e435cbb21e31493))))))
(br 113
(k 8 25 0xb9244254529326549a8848a517d2e49e9212629585952760c2dd711272acbf0851621a42987f0861e4244550912546c88f05912a20c9d1261624d4a109512e1dc588bf13b1326dc4995915ca516527ab884ad35262564b992315958c20d3d29651cb70ae922106b1956618c58ab1724c4b193b162172be94b28c2c4558ce24e21c458ea24e2ac4e88f1262aa519a2186214938488ea254b295730a4d4978a316e678618ab14a5c45f92b12a14aa8852a1215c3f85f92e344cb)
(br 104
(k 8 26 0x5512717d4acb10d92d25649e949274cc98b0bb5bc5090930a039aa661ca596f14648cab97d26a5592a594328850a72461dc508d32d44ac5ca1e2de43ccd0b926412a3344789d0b121c424be99628e2ec512de48c5a95610932c4488b2e62b8849a61164c85597e3a82d42645099a2758b29643caa866afa22c5f8ce14e196a38b113215c3b84b0b24984082e49921426451a6a10a8484c9422d45d89512624e284ab10924e51c4a8ce0ab334aa8bb0ee1e4588bf0d62d45945a89329c176a9a4e1263288b0cd5f4752dc2fa2ecb933c146939572964bcb493f155214359732ba2969e89aa7614c499852461d4c9)
(br 144
(k 8 27 0x588b72121942957312224ebe94b05b9a6424ab87710e53c938a32ec424488ea2149a9711271592e4b7aaa1721a6224544b50ea5592914f4d42accd35c1426b92619a2e4489272965c46b8832922ecaa98a185162948b526a52cb995512251c6b81425a98a1fc5d82a9623321ad350bb28c5cca514f4a4b90a8976244ac95614755494a12618aa84d42acb954cd719a6643a8669552c45cc1f4b91465dca793b149294c90a99922c45d8670ea20c8f05599234c6689308d29c234b111e1d4a497e14634c5f8bb14e244508a991e1532e4b13140764f4528c529e5c8bf30c17f314a9ad219444979352634b88751ae5644195717e574a682c5854d4a48b90a552c55d3d4a48b05faa62942de618a49ae32cbe8938d719628c499590ea1945fad22121c9561565a8398b52aa24c588651464486198a1565b88499a1e4950bb16a2949e8a73061d4338951552ac1dd85146324cf)
(br 165
(k 1 0 0x0)
(br 103
(k 1 1 0x67)
(br 74
(k 8 33 0x30d6f29254c518a71472a62d2658b514e48caa8bf2ac2855127a10e1863322ea2fc959470ee619732c4a99271026c857106176508a314e2d42aeba96717e28cb499330654c2622ad7d2d258cdea4e4f5491b50c32847d4d42848d06924c2745a8f21624485f9322ae30c4593f0f24f44c949162156658bf11e52959033956156b78a71321565fa1217e4245d96e0d917e62c9185f95116a4c9892f2424488958674f4ab2fa43cac99a1862446c8a717d49c2285d19a1d49e8891322945898a0b52ac5286c99622c4c4bf06caea664bc90f2aa1dc5f93d2ecbe9590be956a48792120e6538a996e24c6285a4ab18622c668c516a1e4a7877284d7)
(k 8 26 0x2465f93f04ed91334b890f12e34c2dc5ca9a0fa9888705ba626285b8ab35c21cbb0c95243342ecb92fc4c52354c4d4b998603b2c451d7366c4c4b48813621743a9892ba4fc8484d4b91544489a85c97e3349d99217226a2aa9a09897e21c58aaa228588871b42e4648ca214172c1aca05597e544c32a64ec438971ae55c50a921862c45c98a1922fc44909162c2afa16e2e4544ae9472ae29ca495661caa89d27e9e86693f14a276848871722ba4fd310992c45b48798a276d385953f55ca48a796d2624ecb188110e2a25c8a1336169314ae962186abafa18a43cd70be97e10e2dd6719a2889f95d2ae5b4a8a462c64fc528b92125249d8d72ce54caba7a9483625b8b1112274a48bb14f2fd291222944a48727a5cc67))))))))
(br 149
(br 97
(br 113
(k 7 19 0xba92a49c4f931142294419711752ac4d49697d2aa5448494104a9062852728eb382c93513e1fc4197206b254650450aa1dc328b71221564a8a507e2e2d597e12759d650954842ac5089d14a264851511565a42ce5fa825245d52d316c189685c8ab55d3d)
(br 99
(k 8 24 0xde509572ec49ca388d10e27c21d0f1564d83f8b22542848493f28e5241e94d0b21e43887712a27c2344a84a84a334b716a0ec43821c9d10f27c4281d94227ac58209362ea2b8878662de3694913b25eb98c3b36136909721493244695635822ca12525a4848b512a0ec968790ca1c42ec771470fe5acba87913e4a4438ae26c6499b21e172359ae0a527c258bb192164254d713a246554b90bb19235c5ca5a6c82384554714a13a9f94243c2ecb51ae1dc3792319c08619c2f88d0f21dc4388b1464d8b909609b51c979ae0ee4b85713a4fc2c92321e28499)
(br 129
(k 8 24 0x9889b0b294726c2c87918a294458ce53c2945897e276ab826d611561644890e276a48b482fa8e5846c8810fe22ca78ae1565257d13b1362fcc9043ac25243f86518a2945192d2ca53c5a8bf25c0ae9d833ace3987709717d21c4f89927a65c0fe25cbf13e314c08d917160c90aaa5cc4fd2309e89f12e14c8743c5549887715c25a4ba765244f44f4918ee4cc2b92129225ea797312e66d570772761aca493326265d6d06b2ac165471a70b121c2589113e5cca39365c8365312c614a11aa38ce53c2b97d0ee21c508a3a92324cb09e8b50c64ccb794713e584b697d14f5949a93b0f22945083b97e5c8d929a26cd7)
(br 95
(k 8 26 0x2748493125221c554b909735cae84899a0854c4aa9320710fa2ad350621749f923252588365612542644fd2931432449cb91320ce948d713d51c9988a1852b62649e9732aa43c9a96922c96858aba49c5594705c91a4a4b495d25a604b9927306252558a514626269ac24cd6709d62c1729a8a322a162aa8c50ca1bc3382489d1272e4518992dc4a8249ae4cc59d4717d2524c4ba9550ba32c9195d28251d093162945907d1a1554358872621646b88303f10e4c8c521e14694933061c938a369c4a9161e4588b5266be83b3163184e8ae2129786c8d70ab2456f0ab1623142b9294844a4ba92719a5f4908831ae0b92e64596e2926298b16a2949992f2de15c77)
(br 79
(br 93
(k 4 8 0x5c8ee146b092728e27455895)
(br 78
(k 6 19 0x7d4bc4b9571b2324089610b22ce5c9270e25fc3645a92a2941223646b24e15c998b3a1e2643646493f25e558d324621ca30c953c2d65c895116294830bf97220c554b8a5a2553d)
(br 108
(k 6 15 0x51c4c561316554554850593143886692a25259ca50948ab5849709528c32462a4e16e6b8334810ba244ba8951dc2aa4d494a5e20cb9)
(k 8 29 0x5a93528e55433a5e4848482f0e614c4d85d24e2ac6688508e04f0ba49cab2aa1e44587316e1645c9321563349110224e25c239ae0e22ac3e90e2541f42642a94235cb688d0870ab0fe6b92d27e48c878572e427e5c8b5454285690b9132244790b949c555090d727a20c469290ee6489a84c8b528e4fc1089b27642450a7a5b8bd88d2aa1fc9988aa4e19c3990916e16a94a422124a8399312ce5b4648cba8e1dcb190912249ccd09121219a6489094908a1e42a9724f5611150ce1f4668470aa27a9488722c6b07d1222c64c45a96726a49c0f8ab21e53c438972e4a31671ae1f4a51670879232ce51ca79294bc4b9722525b961048972908359213242e443c9128c20ca51212e24c4a68492c60c42182a8d626c5d0a1129204cd12a1725cc96923282554a396110a2dc518cd12a9e98a19a284cb))))
(br 59
(k 8 27 0xaba522522b9a724e5d40ed7310e28c6685a4338d3484b98b9146264810812aa289b102b893ae69089510e5544c8fa0fa32822a90a52594a89812da4252328202526a594b94b434c425232ce29e5c84caea102668a3081554484d712938628c9712d2aa5a4409971ae28d63266504665730409064ed271cc146484ae95127e25ca796d2d242499949051214328b505132462b0a1212e4519270b91446b8c8a9ecd84083f19c314cd03b2557d04a93b1a658d872fe3645d87f14a26cc785c92955c6b83f16e5cc4cb1613f2aa364339751724248125a4d4a082e48148c999312ce34cb99630ca6544cade2e64a4b08674f4574be8950fa1aeaa9412465cc989630ca2652f)
(k 8 29 0x15106720ca10d61e44d84b9621fc5183389b0fa488488a20d684884a5a16219c23835c489724382096e1025d8b094a09113a5ca7a1942e4970870c917218c3496218a908438ca1749b04d92e2842e8910f2176274c92d2364a4ae210a21c968b126453c2890912e18c2643ca7a418428b73340d6b38264629628782c49b55c25cab9a117c26c7916535c3146ba4215c6c4cd05299a41866a4652443c4e89b2c2524b39092d625cad9212ae9ea5206b0ded7851c9d11c49c8725217c2e967246519160fe18a5086b16228c4dade13327615c3098728e49c2388d0a14242a89127e59c2146b0a13352116a0fe648989b22645189d0672c44b89993655818c5d9b21ac4381b4979761a421c6b12d4f435c710872044d8be8de25cab08128c5b8b51610bb364b106c92228c5b8510914245d8972740a5364810b5244790511641162f9324a8418589b21fc878b08b14846b859252324cb)))))))
(br 100
(br 99
(k 8 27 0x13627e07a5553b0ee1552e4273022344482e45389d2129d9420aa224b281e90a67c3ab0e1724252f14754ca310f21261c9d84d892b18554a310c29ca509b15f4ecbb051a125544b96f14c2e4d709b09aa5e26a6688b14e5249e89ea5ab189d0a99ae299561420cd57c9693b0ab4244d4a487929426d0f16e1444f49d9554bc554285092ec735cc0d62245386f4eca08750a513b334ab1ae8184d84ecb914e2ecc19651561d435d4121296881a5e172669495b4136518cd49c13659d3b0b222caf94724e1763b86b0a70f21dc5c89f12e1ac458b73346b93f0ec2da294a310a2744486910925257cb927e6cc9a9272a65241a9731ae5f84fc3ba1251d23)
(br 129
(k 7 19 0x15519a19a6143e93517d284aa865146538571961dc6294f1ae1472aa20c5f5514849a835ca7334cc866b163164c83b8a229e29ca3a5e12e29cc58a524266cb68c50ee51851ade03b1dc9b1212aa5597228e35c4fd614b44fcaa9693025849a95d26667c4d8470d64b4a094918a35cbf)
(br 104
(k 7 21 0x4e90926c1f49d8b727a28c4c972058972aa93d27649cb495d2821769a87d11232c5905b90a4246b08325e4240fa2a8fe1b45d8a31162645c86b2ac29c8484e84d956938a996e26446b3a1552c49095f13229c9e91528408d1643e86b2e45b899156284ce93d15c13aa087308d4d4288792c65f4b786b0b14ec4c92f14e15c9e8ea14642465)
(br 79
(k 8 27 0x14715327a3349a9ae0b15d46b9631164b5270a12aa849562743b826cb124215ca78d70f26592308928c32c4d94a0ee28c978ab1965d85d8b12e232c3589b1ae264c50ab1091aec287d2466643344e96527ab08bb18a2645292d29c35c4189b0d62c40481b07e5b8518cd1562ec59d930a354c6144d9622a69082c53b4d4a48a99ae1ae2953d13f0cd58c87a6621291a520b12761e4aaa6a20cd08a3a42264a486686bade145151554bc2e8aa8508fa4689aa520fa35c8908b1940ca4d4cd5944e8c29233145cc2b93324654ca389686b35d3d06b0b73146bd3b2c6334939461461163c85d1232c49794a2be4a49d92713225c770a70ba25229c552ec0d21e45115529c5084596e4cca389aa5a49c194ab26cb9)
(k 8 27 0x3b89d10f32a554b294129260cb894727e53c938570ca5f44c9212dc668b99ae29c49c6645853b5cc5856317d14a335531534f42aab09625586b92718a2dc5d9092fc294588ab10919a5f85728c2fc51ccd48c2dc484a71ae09e5593f19b49c3596316316e25c9696b2424fca994712d49cb108522a0256149fafa26ccd0ab27a288128591561aca992d28c4c8318ab1ae67ca99272120fab98992fc67c9ea460e64d4318971362445285f93a15c0c4a314226a538539562ec2acb11c148c264c5664b9053d6760cb18539422e4a98b1b3e31414ab39b22be58c879ae0ab54cc993f1931f4971530c52c55710948d29)))))
(br 91
(br 113
(k 6 17 0x592e52d12e12e5282693a24e33951073172a785f9624f45552113d55c08726428a8e1949a995156534d30d327c978d9)
(br 99
(k 7 25 0xbb27e398973060908b3a5eb98bb0f64f47312e12c238a9a1e51c9f9360cd25e55cb386f1763993f30eb1859c8489b2de71cc085366cb18a099a21e22c55444a7602c9f82647716c5085301e12c43b0e2ce43d2704ab0e334939312cea98cba8e18743c1f0878ee198164b90d62546f0969362de9f92e1760ded78be5184d83588799a13d730ec22c98a4625e3384bcab8872e64d94724e2e69089505e08c198bb14648cab)
(br 104
(k 8 23 0xa1022c752642eca154c9e92125e0ea424950750ce34cc488b1b24d4aa89f90926c34ca129219a3f84a9765585089509b2ac26c9917634d3b0ab0e634c5d8592aa5242aca110a1e45189b29c2044a92f15644887893941266534698671124b49a9022544c9621561424a88513628c588a7132438338a30f23343341a52721cb50b5169254a4899194264428a38960b2aa85193e224594aa8a653c28c4b44b26c4685c50f1f41f44290e06693648c6b14615c28c7d132194438590fe1326994f112288258a69a62f84d9150b88a24f44c94621c194a706b212b288920c1fc358d9112094ab2e449c4d85580c4b9264a312321c2f6989a62aa848b112a2d4bf)
(br 95
(k 6 26 0x29e17248c326459321d5a708707c4fc3b0b954c5a89499a5bcb985c9a629e10e848c52e62d43d8cd1465bc978ee10e2544c96f16a2747910922448cb10589729085f08b49cc585714a172364ab0b935c66533)
(br 79
(k 8 31 0x12106c8fa22c368972761ac4485c9320fa3f87528c4d88d10a14a3c8458762d41326286288b1ac5a8a50731d4b112a2a621218a1d4831092e42e4a8afa2a6a09461af20d7312a2e61634bd0f0c51351ac3a8979622144c90219c4a9366689084184f0b1674338b510a1e458d2f12a4d8920830d61e43348128c43d333661f4b989515c32e08120cba99a61ca327a48453d2f112254588528ee0d611866aae9184184d83ea526694e2842526c92f0c51dc5397608b31425a5c9461e44693510a2d45287f14e1d44a8ca19728c3b8bb274252424a719a5bc55d2f14610f4a49903e8a7334770ca274d30990ee2a6509331b23364d8a98f625e3286b172254d7)
(br 80
(k 5 27 0xa714912a51c939913064cc9792925a6b96329e2643c92312e20c4d8b92621ac5884d98a4f44e8a3)
(br 68
(k 7 26 0xb90699ae5290912a4587b08b1cc5a89d05184728e1944e88122cc518b1d41165c9562425d85889d164254990d317c4b822cb91ae62c5a8d612a998a7a461622645589713a2ec6d0950d62ecc592f16a2ac409061a64381532c4429491ae2528489522c5d98a1944c87916a28c4e8ab2664d8d9)
(k 8 30 0x2123342e4c50cd2760ee53cc89290a2a98948fa4844a5610cd28cbe86694e1943c8589a625a6b94906692720c96921162584a381194625c5389690e4ec0c44b29e2f648c4c96d3225c49a9490c54f4a795143c1dc4188d132aa854462b0a2357d0878fa5f469a5219a246418a218a0f4259362425ec14e4a55724e53c732a66b97210e66c588510ce204529091364e80e620ca724628cb90ea558b3929099146628419552e414cb105188153d230a32744fcab1413362745c95513b156ab90f1cc2acd73648b08318ab7848c20ca30824cca48a52a61fc538b118a4c89d0f6164458790a6194be961254364bb))))))))
(br 170
(br 92
(k 8 29 0x6895622ca692d10e02a9a2588771429d89f05738c4e896a6a2141c64bcd313a22c849320e66b86b96a1562fa6b85f4a72c4a4ac60b16149792121228c3e92d16a27c970d10ab4bc38c871422743b8a219b2c49b0a71ae5d868855a7e484468d72fc1633449d8a362c5fa4e18b614c5055a6235c588b526a3156f0b110640cd907708538c628d92065c46ba9e04897e2647d1c61744b86d1152044e89b08327c53c9393b1dc22c4f947364508438b109d49c909092921a9710d9214344b518a081484d754c4d4b18a694726a4fc81ace1a29d829d6734c455751352748484d88a14e34c5f84f88a5188a97d09626c9694d32a162439711422052101eb0e5bc4d92d2766285f9ae2144b53d306b08c7)
(k 8 34 0x13f25e2a61a235cb48411061ac5f9492de34c6386b8d11514849793d284ab11a314890489124e89fa9e25e988590810ba9965887d32260c688c7176314d90989b229ca492316a40c418a313e1f44e8d11a63144893206894622c53a4e25cbe96f17e3c828e1969384511a6c92a60cc588b2061749e86b25e484438988988892c44588511a688b494253c6b8658895242c4a71492d43648306d28c2a65c4b69472ac9f9511025245a88b27a21cc08631061f45189126420c818a329e5f82accb2064bc4c4c7292484a78d71062d49e93e1025d8408f22a66293638c1462c29e94931654c4f43069e973284a49af32e54c5198713a638c39a65bc4d853a8e13a5f89e89d24458ca99ae25c282909472d265cb28352c62545da4e3642fc9915f10e1f4be8d7122ba891aae558450b0b0627c852ce31509))
(br 85
(br 107
(k 8 28 0x16a0668aa24458cb692f544909871124f88709f54c5d90910a4b4b90ca9150d2534be93530e49cba9570e24b4b494710e224bb0c64a8244a11126582249516a27c750bb17232ca509f14a5a49a86d1424f44288d19a698204b52640e6b789f0be4a4528bb10a1ac334b93642be4a8508410a554c4aa422a64d4ba88728e2e843ace33428e5c8c61d454cd91324586c8a52424cc488cd2fc2c62343692f19a224534a084a19a429750ca191504b09a52ca614d90a1454288e62be5289798525a9a8afb020cd26a3984f29a2149686b10e4a4a48a522a9893b0692425d4528cd49c2854716a2fcc7)
(br 152
(k 8 30 0x15d334848b92c620621c40c971161964a84cac64a53f133534254570ca54c57ca51a62144a4af8d12d45d84392929a5f949065abe27eb48b52523365c8bb14d2fca494e0a52ea848d913228ca492317e40ca989b16a4545d98e4d409b5d4b697b32e294af8bf5049f98922a15c9e853b165f44392921225c5c8bb1032be34e4d8d917e63884a462baa48b3884ab6b48ae8c70a720c5f98b61d2f0254b119631d9931257c5c8b396a56cb085a899292b484549b2b62e4af9b22e69a8699034ec4cca509514e84843a4622aa9a8e2ce2a6282b1a6a2a65287d25a1c6ba95b2fa62465ca0ad21635d50917d2e4266baa9218e4284e9754545053f0585730fc5c8c72a65ec52a8e167344a48b92d527)
(br 80
(k 7 25 0x4550326c4547f14e28c698998aba6a6649f89a89a94eb19273341326692a127454b18a327a4bd650a721431c659351d458c4e9060c7654595af10a8480e64ecc729c4d92711233448c852a64cc718831a652804aa5e639212f611c730ea214c3953146849152de51c1185f2ae4d4938d12ec2428492719a488409351734eca389aa4e14eaf92308b2148492d14a2ecb9)
(br 82
(k 5 16 0x1d4c706a32c31cd907d18c488d32922d48492120622c5d8b9)
(br 93
(k 4 7 0x17258cb792f25234c61509)
(br 62
(k 7 23 0x8a98913622a2fc4195f2424bca384096109251cd1112b489a96a2c6b28908b55742e6c5ada26a4fcd795f2762d444aa227658c4cd2732c4fc4493313a58cb295f12219a4c9356742ea2fc4188b344a8a9215f4ec368894a416a224d12da4844c89510a1d45fa5a1720e32422e56716a674c488925a589a628e9185c8d10ea27509)
(k 8 29 0x32c3386585f27e25e2c25d49aa8261cab97d58c4b99a22c58d9313f1964f86689f49c2c44ca5257c4fc4e97d4cc27d531461166986c8e22d226c87033a4e5f86c82f96f584be8d316a48840cc722421ce30242c593349c208a3132688688a71b232a4fc950d20ec2c58524e144136b48a72d436529334454af9650ae25cd79490cd2d4a885aa5a364b90991b214e5c8553624f493949112274910939a25f8689a63585d4d12824fc4c89d12234ca388517e84833430ab1972358891220d4a882a8a23644fcbf1960d658c3a895196b681d9360cb2da4cc3794725e4f44288759c5f929132338518cb4b41ac9d0b90e611c3485f06a2744885510a19c4aa1222c83)))))))
(br 99
(k 1 0 0x0)
(br 107
(k 1 0 0x0)
(br 102
(k 8 30 0x13e1f427e45836a622e6a893d0be2761f5352e418543cb926c27c3ead213e29e9489214e6885388e03ea5240c5c94124657c4886d0f61ac4593e0ee454a30fe17c81021c9b24657c3587d27c1723b9465056f06b13b13e5384751c1163b9b21029382e44f8764b86284384f89736a948ee614ae8d90be3442509712322c27c8119c284ae97326257c4092718a48ccb86912e61cad94707d28c27c530454771f5210a317c68aa62520f2408a71222524d8d924e658e32c4288bf)
(br 101
(k 7 35 0x44820471a76544b19272062545a94a4fc1d94f16d6c45d8670815bc5f90e2ce3486d08126c1b45d9b213b38c26c54c891b2408fa0872948a9422a64c5a10bf1271362fca69832beb484dafa6745093a102998a998a13d18a4fa525883644face6745f8a710e38c5d8b51423149129225c21d09)
(br 108
(k 6 20 0x9f59c719629888311a2ec3585f8bb16727d2706e2de38c948ce2ce1ad570e313e4c85da7615c28c970e367462909)
(br 79
(k 7 25 0x31471ac24a4a986289b0da5441b8570f25c89525e2525a89793a21438ca312e1332d4b08971465bca98590ca1c4a488934c2625c89b1dc2625c87f29e174468750ca214b289526a6745a93d0ce284529270a25249109b2ec41909)
(k 8 31 0xa510616cbf2762143d9710a253416c5888521cce8670a5244358a10da204212504a483e97226a9897e1ac9793d27655c428a12c64c8b39212ae284b19272764680ee9394a3a9c63140a74a40d34eca713217c4e8bf0fe1ac2fc96a621323683d0bf2441cc7d2e42fd2712738cb11671a6174b29230e6144b191a4248b0b18295092e24b49e94d2a20b2c597e2845893b38c29cc50e343c9f8a8ade18a9492f0c5484a787328c17e459361c62fa43c519351334c49f95105f9352da27690962a79712ca5c9692928182643e83f1625f92a0b925249cb79631464cc3695d0e6205312ec034a4e112c493629c5d44c44d45927a2ed1525a534b90b938c33962524429092ca6886888120629cb5))))))))))))
(br 158
(br 113
(k 8 28 0x14a0bf57c55450a762c4619234b40bf52caf85151c339b12b213e2c46188317e2dc918cf1562c6a99b5352968b192225a30d5514b5dcca85099553cae84eae29884ec244b158c5fa5e15f2b21a4a894a4bcd886d132234918aa909214a785117e17e489721564eccc9530ea4bd57032d3b0ca53c9f14f14f554d88992a62846193b2e4ae861a4619c29e9192a31284b0a29656cb19912e256491aca28e40c9797f12f574ab9854d44242eaa3a9e10a614b92e2194b68750c348d21)
(br 99
(k 8 35 0x55c4249d8c6955324b59872fe55c2aca122a23cc0961575732a21572ba5554705756335d2f4d44c59712f62c6ac5fa5a13b2ae424bf8a751cb695f09d88935cab0e668cc196b4842641266b9992fe2ecc92c24c4d79a332e27ca3a1e12d4ed2914612f30c8a93524230a9d98b2c24c43392936256458c989152ae54454458c493061acc09350634c4508612ae6d4b093b292454d724230c94956186c3855abe0fe2ad030d743c5188497eb383345287316a634db9033265ecae95130e65cd797f2ce58caa95926a4c43c977172156af92921e6baa619243c28cb999f30e188448c62e6ab8211353443388b206678b189897e3353f04fcaf90f36a2e56719e14ca71462ec6189faa624d4b0d113151cc187f19a4d494996192918b7)
(br 129
(k 8 29 0x4fcaf9962d4695643c859112264a78ac84185654f29256caa9212624ece19332ae52c116b394b2768794e6784f98669c59c510a751c2446650f11229c4194b2423449b10f276da853a5a19533d612e40a721e5c95756c4b8a316a23ca38a107b53c528750ce28e4f8cb11224cc503b92257c5548321e294a797e2a248cb59792da4fca593b2665d42fca51a227c909351595fcb08acac62ce9685f8ea24c2fc670bf0b23145a89512630c574910ea2624d935242ad8224a72ac2c24555926a4b45294f1126596209f53c5f9712c65544195717932d5309888725a5549d9612e4d7)
(br 107
(k 6 24 0x10922c5096130232c5a98548444884a9212257d331571dc2e54f2c6564948648bb29232cc58772661964f94f18a2d455c948bb16a62ca496e58c6195516151c54c912b29d8559210f22dc648b913e565151324c48792f)
(br 77
(k 8 22 0x15623c14e43c4a8c52aa1d93f1962ad8510f06694e53d3f18620c458a79261634a4978951dc6709f8a333230c8492925e43c47ace96855d292c24bc4896321e5549889315662d5b13b19643ca58a5ae618ad889692e29eb395754c27c648c3332504559732ee19cc58a7a4255c97890ab6252b08949264b4510cf19a54d590952524c49997e2742a62ad3126a4845655725e1968485589d2fc4cd4f07333429ea996e19e08e29e679062c45549f0b1664a98bb0cf23c5584cc4721264841aca17e9a8b52e4d1)
(k 8 28 0xb10b5ab21a44c909252544ab84d4a752ca0865a1e27ec2853a761964d5530a7a6a8a85b8cb0a12ad230948b94d4c596d2b2424afa920b74fd3314f0c932d730d34bc59c29d094b49f2b62fc2e65c8192458a34ec5d95529c19c9105c94664cc59731a68485c95530c23c952a609f4242acc330e658424664b918a1269494e668a58b116e554bc8c512630c2b8b531629453c8f1092acbf4842aa4d449906172b088712a15cbb85f043a8e5f84b17b08e878418e6284584cc9624ec424b38ea1565d8334ac9565248493e2126585c8bb22a4d44287516a1cc878cb23c2649d0b71064243b90f2aea9824ca73240d2538b10fe4d44c89516a2eccf08f08f29c4e864a6a4cc3258b0b14c4555590ce1d462d3b12a27c3250919e2e261c4189516e29cbb25e24c508cb53cd1))))))
(br 113
(k 7 22 0x26c0ea4da5e1a22e46398711634d550b9274528678750ca364912a614a5555f16332c22cbf14b30c5550906713e4bcaf8b10b6a965c8bf0bf1d42e503122296bb88194e53c65a8e0a58eaaaa462aa34cbc8752be274678a718e2e485051a8e2fcaa89b10a14e638b719e0cf27cb916730ccaa5a0bf30c688b931a34e588910b92942f65f8b957c4d4cf0a531cca88549c2e43a83292227571)
(br 129
(br 103
(k 6 19 0x2c42e56113e5bc478c31dc5282d49d09f2c4528cd2d20831dc27cb12e45184f8a62ce6c85c932a78438529964ed0f03cac220829e47922364878cd18a24652cb919409153cb94bc13a539a22c2558c7)
(br 99
(k 4 13 0x13e3345547532e30cab2fe1645c8d706f1e49690f)
(k 8 33 0x40883022ab38770e66bcbf9552ee1e56314616299840a1e4d858b1628ead84e8d953c26d712466584e8b12fc454558a127c0b551cb110f62c4099713e4785892613627c9914729a5749a98725e5842c8790ae28ccb9770e61944288b0ee24c5089f2b62d4a78a73341945f9a60b117e43c5a93b19a2844cade34ca516131443c19a488ab29ccc8591a65cc5285891e2fc244992aa524689711065c8d7026d0f11c08e2c42c4b91963350f28261c21e26c7912a274ae997116136b393f30e4394b53c53c2986b0be0dccb93b0bc2d45cafe196b9865ab61961364892e10e1224a8632fc5342454717262c5f89614a14a5c9ae09d2c44085f94a1946704793a08753c5f8d72e44b8398ce1044a9321ae4fcb08408991ae5c86713b2c45dd2325e3b84e8b91b226419743d593165f4328773224fc8f14252c6692f27c51cab30c19a4387712e132488a51722fcbf971296314a693b2b635d53)))
(br 104
(k 8 33 0xa999656c9794b17ea39551022845382acd921c26c8b0bf52426cc715548c698a310a031d5514eb395949ca48e613326d0f06d0938ea43c8732a1364cd7526a3c84555f1642a62acb10ca214918d313a4c81d48709d2fc830670ea1cca789f24c2c4b78bf1165f4b085f92a54c508730ca53c408cb0b22148787933415627c5554f59c555492a6534b88850ab13e5c4a4a6a5c855829c3a89f18e348851421e44e90f11e53c9b19a2fc5c96a13a17ea589f2ea4bc53d352b224ca38c714e524b89761792fc6c8650fe28c3989f0da1f4409751963340a2aa93a2e432c7542426c07326c3ea1e5c8409352c6a98ad96210a328419562aa918a788533e1845884b0ea11cbf2f60ea0d24196a14e2c82d443ab62fc998b121e53c6705c95326c5a92f1a628c9f1532ec6396e2c21365c84d92a1364e8939760b126ccb04daea16265a661729184d95631c1724ea122d4cf)
(br 95
(k 6 21 0x15335c9931c878bb1623145a8a99221643c8770a318622c4d92d2464782a64a85a9869a883146144248792b248c52899274848b925234c5b933)
(br 99
(k 6 31 0x2541674bca38a504718c9919621c3348132e524d7039936538c324614c59c9d2ac5184d8f22ec5a8c50652e4a58518c8ab2584cf0b91ac132618ee1862e48f0b0ace32c47923296508b7)
(br 91
(k 6 35 0x94866869d352da584508c524e564529872fe4eca6a521fd633262c466d332921b229d7312a48ca986b1464f8cf1a61365d95b13a2522e4d70a32ac2646c95305c93e364588d314617253a6a2749195b1561dc8b)
(k 8 31 0x1632c43985b2be20c97848b0e29e498554b134c212264a798ab884e850a9e1365c8d330c4b826ccb51c4a4489bb14611e4e86197234cb515f1a625ca5aa612714c6691512e12a538c3106284cb949212264454b91972d44795605da8e13a54c6d32c15d09d4fc5188f296558cf2543b8658630ab03692a4d85f11e1acadace1dc518932c426d9f09b22c23cbb0cb54cd9061936295491a62ce1863496a09f95332c39893116144529566684e8951e432c26d6f10e4544995314a12a588d319a22c810b14a42c42c49509d53ca106185a93e25c518cd53c9904398654cc38970fa11e6797212a12a61a5e129196558a51a613624c5a88f12a2acc984f99634cb10cd56c518bb29d350ab0ab49ca989309f4bc9d94f0ce186528bb1a643cd7)))))))))))))
(br 129
(br 103
(br 113
(k 6 22 0xb92769786d2fe52c9989f2729e81512b29792d2e53d292aa8791462244e8b11312c6554af97f2729a84c52f0ea3285ca425945d51913b2aa5249788319622c95)
(br 137
(br 139
(k 7 23 0x202b08931065d4428b796a0cb2965bc912da154348d15f4584b7aaa3346489a95e314b398b041afa62c2d97312623ca58b08b1282598a5ade2d53315516613a588c94b427258a422769784489ca96554b796125a56c17352d7d4d41253f18b4f4c98cd1352b6584aaa7613b1ad7f04fa9662cbdac62b66497219627ca095b1a61fc4b8af12620c5989d896528a585acb90b6259930ea294498cd0c34ec648a5ac61ccc7)
(br 99
(k 5 17 0x172a58a7aee2a2b38d92de24c4a87520258c4eccd0e618613e5c8d61665189d9012c6528c9)
(br 179
(k 7 26 0x29e5f48c95d0b929e434aa9631a64b452a726accd95111e534c5861a7e1729d897ade2d61ec68a6225a4c54b101262658b5901276b089793b2aa5755f2422a212f664ada7252cc593f1965bcbf8a32c29982e4ad9512c269ca69192422442bcc50ca264b78a3316418730964fc2e46b296294588579964ecc9)
(k 8 34 0x3b8c316f4ec4ec0ea4eca8a5eb588927a4b9632b6464bf9212c230613a083544ae90d30656c909722fa5a96311e55420d610b927c1dcb11631865f58f09728c7b35608f25d3b12d5bc15f2e496b32434618a33265fcbead6a78b30b9086ad65f49718628c5997f2c23584e95f62c2b615b1d4b08494b4cd98b25ec38b34fc09325c6b31e5ada70868a792e9693124258ccb0b083248757cbe9210ee4e42e53b33630c628b32d6c3a964cc1b22725c89d1925549da9e224cd95f2c61bcb98d32d609c8b1122a798621c3799b0ea224528952be16a498c92c627c2cc9d0e62629d8d31dcd38a799628c65c9092d1a22545a94116221a809312c63256106355f1263b9a70972aa659315fc4ec4b8d62764e4979652622be99a7e13b21c69b160ee14f5f49f93525a5c93152c12f27c772be34c6584f96225eb18c51920ee0b8a335eb7853c8717d77))))
(br 101
(k 8 31 0x3c92243d3111e1b2598a325a15e4384501332449551d3131627caf9170c343c2b29895e5880c34fc87a6248aaa0ea2c9692722721224ea3209d04e9623b8ab0954641dd0f0a69895f12e45d7d1310b1254c292d0da4843887d2d21649c82895e62830c4e4be9192549a84e8ee484911062cc59d1721e5a88c92327a4848b9690d229e9c9a21862aa0ee48a6257c9a90f16745c90a9226618608b244ad9470be2e2399c55643e8874c453d510c3504695632ea594aa898a925a49a92d24228e8b8d91a2408b781dca79892ee4d56f2f20bc298290d25a42acd914f28e47a624e496921294448c918b18680858d3f15548d0d)
(br 89
(br 185
(k 8 23 0xbb84e93d4bc9a987244ad95716b584c783711e48c8685ac732b61dc1ec5f0d60e65586a45594b4bd631570dc4584e4b12c652cbba7e21e9184f45ad2f62d17055a5e869720f61ac5189522e48c8c883156638a781e5331b2454aa85ca469889525e07b5ac58c4e8952322c4c988b2a24fcab2b652c969234f44bca598e07b59c1b85d099254c58b114a22c4f92d33648caba1e1b34f51709f434c303398e52c8692d2b62c4b09171a2464af93f40448c969492ce13d2ad2f2ee27ea787b13d52c17c45a1e262639332025384f87b1150b94f42454926a55853a1e2044c4918a7292b089f898a664bc528ee1728b84fa1a0915c45aa320ea638978978c72965853d404cd)
(k 8 27 0x4cc564668bba765254f10d174358a326ab894125a4549092f21e65cbf8a7aaa14e1722b2488629635f4a48c3a9e4d49f94156c68861aaa2824184cc9193a5549f21a4bc55d154c409f53c3d9572e453d552be4bd3d15531c4bcad8b1015d4b56c8aa6221ac28d10a794e57855c869211dc8c90f13a618bc98e18e55d3d4e45c44e8951625dc6695514a58d1715625e1ecaf98529a55ca89212ca09d30cb28af4e4454d90c32c43e86c99a1414f4a51a22048788789d93352c45cb12a257c43c4cc914649089ca5a20c245650c5ab2574ab949102274a787b2f666cd397d4bcb90a598d2ca464c294d2ba5449f9412922ac90922b085e53125a584a09212326389793d29656cb098531e4b49d94f29245d6313f12f454bd8af13d4ec3a94b2a253cb092121e45cb292d55567061cc314a66c9d8812fa1dd2f25a14c9a8af23258501))
(br 83
(k 8 26 0xb90d221c3a89114a1190c54f44c4a52e45187511e4ccb10952741ed0d09a96a55466a822324fcc5aca11934d77192159594464b12de48434d3b1475044e9772661ecaf14b049a961ec58cc5334b093f1a22243e88107b2e41e4870c527a4c4b19392762955b13a05ca9625e3d89d0ea41881276344b50529064886489116a518479621461ecaf0b92965acd39152425dca092d26a52427ab893b2fe455311872724b5630832bcaa8c916b43428c9d2b6296158b5a8e4048b53c5589e92d2c227e8c86689153c464c911952c46428d2d4ec1724ed2f5541ec9794119214f4bd652aaa489d8c594b2925cac619a16255a022c64bc8094a1562e51505c99a8781d8418d61d452c630f613b2d4ab14606b2e4418c522c435010833642d4ad89d0e666d0f26616a5242c91921a4044ca820772e49e8b515628ea78a32025889d8d92ee294c703d8692e49d8811620ce8a8ab12a1d4d14c45642e53d48567)
(k 7 20 0x21c8a9352ca25cb90aca72be8b088b12e12e455315c4584a314a2964ed3d13d296aa830c3d8835c45897f5bc4c49c9651622729eab61862e4c70c727e59d630a8a765bcb988316f16d4713b28e20c51cc398b3965ccc79b330658c4f986bd8224a50f68682c53127257c8c8c711930d01))))))
(br 100
(br 137
(br 99
(k 4 10 0x2854f1722343a88910627c2849d94a21a26cbf)
(br 128
(k 8 21 0x2b63983993e5ac8c92b26613729a3994b2ae8b8a98629362fd6f1575c4196af88911626c5082bd3545cb688508919652953052aa64bcbf0bf5544bca327427c554c291709f5c4af2ae09b614b128235d3b03d94a26c5185193710eb797d151604668b8ada22e5f9692ca2ca22897aa61532fd410c51b4651852ca6885349312d09f57c4595e8689b89b857996af9531ae15e4d8a309d0ca504ad93331635ca98d14ec28cbf09d435610b38998ada5a4ba9e5a453d5109715ca98650650a113e65cb38710ba1e4468b10ca2a90e35c14a9aa2e55cc3)
(br 108
(k 5 8 0xee54c4d53b0cb45c28d190619534d5410c35544d46d)
(br 98
(k 7 28 0x17d4cca585f49713f35cc31331864e50d0d70ce4b4a7ace2aead86195729653c4cd675bc2e415b3065caa25bd7d4ec434af92604f2765b49f9672c653cb49576144ed2d296172aa84ad5159457cab91617c6fc9b07b60ce09ad21a2fc9ca6e13b25c3d96513e65c4dcd72dea98b48a50a8a765c52d2aa2442a6a8ada5349c86d13b4cc57d0d0b930d210368590ca2fc4dafa434968a7ace18b61486a6e9784cd71116614909552a62e517)
(k 8 22 0x5789b274274c3196184274a317e2ce4bcb102c2658b92b652c9c9575e48c93a5b4b3a2e2d66b814a65abe9b8a084e98645c850a5126448ba9172d6534ca8852ca5cc5294b2ae5dc448bf0af4dc224cb1ae3a84e84ea6a5053b04b5852ea4ac909671324ec618b21f46b82749717913e15325e4e8b90871ac550a1624b98c30bc8874b4a08912564fc398c625e4ac4892e25e9996235d3513719424c8505292f2da4e9655c413b26cb119622c750c494a5944b9671ae284ba912a8955)))))
(br 107
(br 177
(k 3 6 0x45c1729ba2a364628c3)
(br 134
(k 6 15 0x2d613713327d2123214a9689693262854c932fc32cb594e2423c84ca0217e54d3f0b933413227ca336440487)
(k 8 29 0x4f8c30fe234529613221322943088d5d45786294f25a26c5797d2c2144a694148430c7919a1d42e418ea383b0ae3d93f12e43ca70de13e05c9514ecc50ea56c34a42242cf88d2826b418a2e521132534469412bec185c8f213eb28a899a15e08d14e51c9f2e4ca9652821d42853517b15cd699f05718a2e5830a0a7637a2a172b384544f8a54ecbd86f2be63a6e12630cbb87929a1d4448a727e43c73015cd48652ce32caf455171751214dc8b95b19a29cb58a79861dc9da661464dcd905244494d122628cd28c3e88d0e65b4378519261d48b8d918e8c82e49d95f0e632c3a89b4548704dd7528cb391710e4cc61a02093116574628d912230c2b87f2be1dc6396d45c3795b2ae21c9594f117294bf03065345089f1326292659ca384fa2e32c5c93b4dc9a87919a17e4845ca6631c28cc310e36553)))
(br 157
(br 97
(k 5 15 0x15e16225651cb92964d8590871b44f8978ee13a998a39561cc4986c96f14263953)
(br 149
(k 8 25 0x892acaf25a4d4a089911a244ad87718a3587d2ae25c3148b0be156156a88af13a4b451c7d18a5380fc7709698a1f49a83d94218aaa95b29c59caa95628e4381f4b110ec58c58c5146554530a384a5548d18314e234ae94914f2c52f07b10e59c9693511a2156f04e88d6245f2e42928a93518a8082aca72b651c14e58947282404668530be5bc4e92f1469b94a13e2ac5298e18a6c851d3510a2ce21eae897202086c594f0a151d15058ace6c89a83aaea3e8a50b90faaa82bc7b21e0855bc9f3142e425cab09127ca085594a25e4e88a98e12e2d862a1e4d425e8aaaa1564394e31e1dc4390f56c9b)
(k 8 29 0xa329c3387d2963341dc6f018a4da324e8a12a6244aa84d95e22c22a544978ee52cdf9010de484e59b50be0ee2e4379350f26fc4485f194d598328e19c29e5c889162264578530d626c2e92f29c116a79bd0761ac970a11626685086d11639a6e3d8c586b15556d170a71724380fa398a118a33429c9b1a251c3143581704e1463b8d922e3449a8ca9b8aaaa6498978a315e2144586d26a3346c95114a1f44dd19266404ab0a38532aa25c4292f2de4545785787b172234314911262149b15122a6686f04da42448528cd40415ea390122a5049a8ca16f314aa9462324545095626a6ca6e0654dd530b94cc4d49d27c0ab2924d43b893146274c3a2a12662ccd4dc4d4d914a21cc7)))
(br 167
(br 97
(k 6 24 0x13a13686aee21a52d834cc978d922a404879230978ee2fd2b16722c59c8704597e49856cbf61c1f42c47715c4344bd2b1cc2e44caae2662c427a8e12e368454519724f82888a90e48459c672321dccb14709b294c7)
(br 102
(k 6 12 0x6bcb90a314d22c5349b2569b83e8c628248449a1a2beb3826e4ac7b29c4989f31c404bf12b1624544bca8a0243919)
(k 8 37 0x2d29c8b0af2320eca695d2a65bca380fa1445f94d22caa89d2ca2844493f2c69b95d2a6658830c54342e52d1b24cc2d831845a1a2e43287327e2141165c88910a628aa8c51425342899f3221f49d10618a3b8bf165454555411b29589090d1470fe11ca0a5629d5b0a310621a5545183b2d64cca08a529c9102f91929d4b057aee0fa9589614e49a462d64b84e93655cb3828820d2b1364ccaf34e256af98b0a752c5fa5e25609b8ee518a10ce25c4587308e578d90fe5340af92e264b91b29589d2a6464831261324d841a960cb18c4d9620f2ab89089929c9f1012461212ba64ca88b906616c91880916524d389751c2f8733161dc51c91a2a52c25e5cabe306be8b38a32c45bccb0ce92151caa88558421a918b956d2b14b1fc4051914722a4d8959191365f8932a63648712b16715f1551523252cc7)))
(k 8 31 0x21c4ad572c24fcbb90f1152e4bf9792ce4346297329219c6594712645c2daba97130230c8b86b322294498a130a2fc3e91524254cbb8b91992e26142c422c594dc455212822fc9f850a66a897916d2ca1f4a687b2f652c5195125e31c9589593329c908855240a5524ab2fa1f4c08b12665dca98bf12f4dc46917404524524b2a024cc90a1a13e2c44bca7256434bf8c32a631c4189310d365351352924ccbb90d2ce5d4808c317eb0845d371352e55b33415695aaa055986b18ae9622fd19058c5b5374ac9999a0de4d8832924348c8668a716280819a80a5619a588d12ac14eb188324c404bf112274aa8a3996314af)))))
(br 97
(br 128
(br 139
(k 8 26 0x26a4e93b2b62c4528365135bc58c732ce664a398d34e32c558cd2b262c5e4102ba94d27a59d5917e4e46c89914a284d5843d7d29a4f4329150992fc4685993e23258858ade17e9a8a108f2944b93a09517e4e86b2de332b393911e558ac8bf2bc59c2c45592e2bd3b159136464d597727666a6609d294ad8b317e2c255862afa504b29555b45245591319a4ec8a93530a594b48af27a2b244d672de1dcb1a5e16666c4794712f52cc71330b196ab09ae26626632d7528e504b493932e274b995517556c2fcab27661c6988b2c644d53)
(br 135
(k 7 23 0x27c52c8f0ca2624084fad626428d7713622a9dade116c58372562de2565f89b2ee136a390e16711e24c9690e5dc658e61322fc9714f09b4b55313b2cc52459cbf0972cca3a5e12d2624797d32e5cc9c96717e22c6596b1664ccd70930b51ac23c28e4d94aa78a390e28e519530a35ac26cd731c2445895919a3151913328e2929a8d71665344ad3b0814b561)
(br 151
(k 7 23 0x12b0b3034ac65598e65c2f8990c614c5f83f92e5dc265570b32563b830e558b193a95895aae5dccb8c721c31c36e63a565bc438b8aae4d85258715659c599554ec5653309b0970b63f82d98e1dc9984ba7632e17a9e13631c9309b54c1ec5789b09724ce183b9831ac54d2d09765c5ac7f31630e8684da662a2b78638972d24b57310d2ae5fa260be43547)
(k 8 28 0x18ea395b2ca544b6a562d6999392d258cc59550875dc4cd830c75f4264638bf2269a8958c62b23984cd7d4ec4e52d096a8e52c9989732e2fcbe91e0a644cb995b25a4d465aa62ce32c6ba1a2261132b6a992e52c69d6f0b615709d4cc971324d96b13332c2a68997e12e398c394b4340bf4349689932ec189f13655c26d3b0ee5a52b1333066b94716f0a5a265ec4596b434a39535cc60cc753c31c489592d2504bb88f162654c296d2ba52cb293d25a51c2d53946423212e55c9aa9e58cb689aa9261463a564f4ac88c89d25a998599b2146232588651ae1688d099a322045114f5d4565710b126a438204489352551305899ab281e48ca9e4d49696a5545ac35c62a8e8aac20ca464b193106b4ecab))))
(br 108
(br 134
(k 7 21 0x25c1674fd4d2b244cc525e13f12e5182453912e4ac4f89517735cc1966116b3897ac613e4e932051a9e4fc9113e6689798331c17e9f8c627e4bc87042a625585995525631463a4608132c5589913621cae93f2b2234919772c64bd4712f28e56c598d71471474c57106712e5f8770c553c214870c548c14662965464b9)
(br 137
(k 7 19 0xb95f43b8872ba174468c3a6a45c1a88515726a4bca0aca166528950ad97219c6393b2621545f4c50c7294245532aa0ce4ec8ba6a9c8aa933232164811851534d4b106f17e52c4b85cade1723189dac22652b04b97227e5291706b31ca988f0de2fcd7)
(br 140
(k 6 19 0x12b58c4ad4f5945f93b0aa4c41f49504892a53cba90f2e24c42c99a0a897d296189464f4668bf22e4e4a68852c2254228a69021a4c512b10f2464ad6127a4e4b1)
(br 149
(k 7 21 0x2c53116f18328e5349a9362c44f8ce53c18cbf05fac24b84bc878b393a4d9874ec136b7b2e156ab8b08339562649d9660ab55c998b0a8e196cb8ae29a2ae2fcb91dc0bf2e4a694b59c4c8b588112a559231834ec1dc5888e27d8b09d97227acc96f17e6b89798330258cb29710e25acc289729a43ca785553b2e42644d94a12e3b9230790ae1fc3595719a254b09662aecd86b8b951cc7)
(k 8 24 0x4fc9d95b45c54ccb14a31c2c5152ae4e4b194f2aa51c9a859c9105e12c4f96f2a653c8787b4bc31c7709795643cad94b26c32c5998a048ab2b995111654cbf94726a1668794f14f4ecad94b0b348cb911727627ca38a7aa62c887843ca59754cc9da2e634a096328e5548f09da2e5449f963272554d714721e13b25cb117e28e2b87701368796323d4f21c318b79322de529530529725bca38870c61dca98878912145f887ac24557114717e5185f4b92c254c4393512a28d5508798a1628a9554e414a4d8b30b355c9f08b1392663394713e5585297712a2c22b8873165f421c999675ac4b8a3aa618a918771331cccb0990a39361fc3196b27627ca510e09e5c8a30ee1ac5598e1462aa4ecb910f31c3689510e13d31c990b917528d7d054c9523c3698a5845f87335d31)))))
(br 88
(br 149
(k 7 19 0x2725445996125e18cb38a8ad23149e85987f13665c978530d60d61fc3d8812c2b383590e154528628c65c8a78974cc5b461d6153425c9d92f10e19cab0990ae09cb082e51521c3792f1151fc55d330c6534770ab8bf13617eb39722ac4a840ad2b7865862ad22e44d99709b53d47)
(k 8 22 0x2446b4cc8772ba4d45749a9722954f1155cc358ad8872fc51d6714713662cbe9532ba2fd4d0bf1cc05a4e54722a6589995b2c64d4b38a52cc1223687331426c56cb08cb2f229e5c89d8b2a382e54f25a45c358a691726d39091a7245c771471965849f95715c21c658e605954c9197e08b29e55c9793362cbd84d896aa64cc3992f22e318a7a961ac564cb0cb2b2b0819ccb1b50f04d0da174b093b09915c4ed7513a574b28351172949089da6a254a69669e84f4a692d314b287713324253cb688ba7a56c9894d2d25049694a21c172999174d454cb544c276a79993062ccad95710f0b426c8a90e136c597d2a618a5b4599212ca544b984130618cb90ee45c810b098b2a2594ab899afa878a68872fa48c879171324885ca721649ea3226a28e1324d865a324d4912762fcab))
(br 98
(br 92
(k 8 25 0x24433966359321664083384a1a45283b93e035a2653d5715c4781dc9f1741512ceab8aba7a3ba5611359c33022d3f19c97b0627e29e3b8c612f4aca584729e27c47a1e2760ce4da8e1161834fd130f61fcd704718343ca7895aae4344bcadaee21ea386306344c43ca39160ee2b8898a535c4108f0331164ccd70b229e9592325e1ae8791328c26c9595b1662566b91307e554ab92308a0ba9ea4209912b18d132aa464a49470fa54c8a889a620aa18ca325a1423682093325a408bd9530454352108143c44c599214bcb092e2b24b452cac93b4e4b696122a54caa89ea42266ad9471192666b8a595328e6988997b4bc56d2321e58d17)
(br 76
(k 7 25 0x11e96a7e25a4fd332c6262aa9572961369d8868964548b92f24611623c9791324435c8116f28420435d5343c35c731130d65bc5190d28e2049d0459ae27e3b93d2762044a91321e8c86b88693622c9f086a8e35c17e6ba9e1cc4094922625c9790f06b55c51d812c616a9d83b94226d2b04789b12622c4b94a51c8c9170d65f46712f26627c4789995b0ae48c4789f12e9c95527613e25e8692d316555131674ac8a9570911648791712a4f4b3)
(k 8 31 0x691020929889093d4e45185912b434464958a586711711752c1c8730e21944993a5984e95e07320441081334508be9462fc978090da48445d130521314ecc18cd17e45c57ade54c5644092f2924ac1c94722a4840a99505a2c8b7a7a12b164a51310a516435cac93117e8c85987286822c388771421fc49a1a2749d90f24645c4793d2ca9c84a8a513a19c4f91309d2bc43c8f08b1cc668288af2fc13a4f86d11648d1711322e4085790d13a45ca11a49102d25643569)))
(br 107
(k 5 21 0x4aca313e26c2e46b11a2ccb894d22e4fc9d86112a2945095318e44c8c90d)
(br 138
(br 79
(k 5 17 0xab03f9614ac4b8c72a69897709d58cac97912b1566588f1662fa25c6393330a54c3b89b4ec8b8a1)
(k 8 26 0x33a9e0d61492e43693a484b48af19a2d44d4a14ac26c7d09b18c4a82388789726c9104397218c3c9692423344a8a316413a524690f2124328730c65a48b99613231c2e5172c22ac3785d097244b30670639722749b16645c26c7d142408284408a30a245ca787d274659692b22b85088b18e19cc492f24256c518591022cc2496919a19a2549918453c5992616618e9589515e32c508ee0a30ce4e84d87b1164ccb90c209d4c47909e93a659171562cc408990af14631cab8ab2762646b0b324c9091e1572e42444a85554f4ac9d2461721651708f17443d772da334bf05909b13b15b53c555832748b8ab2e45789593d2843b8930a12544f4b30ba03597e5c8732b22acbb8978ee23c2b8611462cc8b94706524c6389b1422549909e8450ae4d49990f12e4e9172ee658be9313320bc4791728e1dc2593d17d54c508c72d539))
(br 163
(k 6 19 0x48817298b561644ed0f4f4508a7a722b2aa88d1025248b85ca321728692f04c53d2ca294469724344094f2329589e9592649d)
(br 135
(k 6 17 0x18e5a8852ca2663387d14a1165f83492a04c9724d4498ce254ab93b2cc2cc4a85c97e4b84ccb927625c9b13b10e25cbb96d11e266a79312841ac8119619652c9d9572a65bcaa9772da06b2ccb91024d45096345c9d)
(k 8 25 0x1534e44d4638b513e1ac31cb30c74ac2cd7d09743427d6f06b58c45c2a24fb2e26a27c4d46b25628d3313b1132322d495a66c189584796ab78164958c65f83390a14b29e4f889a5621cacaca27e55d632e44cc4d4458ce22e4f92b2c631c42895a7628c2f13d24c5bc27a9591717e5cab62541a45a8350f25442888512a5093a17222658d2b12a4e4bc959382aa859445cb525659c4ec2d4ca90e2ca6551705a9e85994a234654be91716421c505132fa26c1a8551b44cc558a513e58c44d1736a6542a8ce2caa885349516a2e4b288d55429645d3d1172e2b995508758c0cd7714a9a90d2742fc7710d25c9110d1590671171165d42a8855c45108a294245550961c44cc690ab21c4f49912e08b45c9f19627225c8b95556c59c1134cd6b2deab9234ac12a43ac619344ca798e4e8fe1361221225a8ab5c4478cb0ce59c5292b1422e481)))))))))
(br 107
(k 1 0 0x0)
(br 102
(br 65
(k 1 0 0x0)
(br 164
(k 1 0 0x0)
(br 88
(br 113
(k 1 0 0x0)
(br 92
(k 8 24 0x256a881ac53aa22a86d13104c4ab4dc9dac65fc57c9d86ca8e9595b2669a84685a564372664aca2a5fd211511314d4630b6a569180ec284672462a82d067234489592ca9e84d49b0fa234478b31a660c91a1e11a1b49912b44c5b4b1a2e0be93e27a9894b2b29d96511757c4dd5309f4bc2cc4b09f48c468d3146131454b3a8e16626c469231a65650f2262284f91711e52c4c93b2461149087d10216d484a79592ea4fcbf9652fa58d611230a716d4ec48c994ac58d2f07d2da9093d5448789da6262826c6d26a2be4bc9d95d07d544ad9474aca59170a748c2ac8f21c4f519)
(br 85
(k 7 23 0x32c62c5a8572ae9586c8c587d11e15d6646c9324cc51d311d44057903d564405190128ea284ac88d0d41c48a8aa27a564465472d4d105a94e23c659222ca2d49f0a10740c44acd9126284468912cc1ac3889b09588ba32ae84f56751c2cd372024c48a8ea1f46d06b2ca26c5a90216a2458515948416f4bc9d93f15e54d310d21b24ac3887d15e2844ac9929a4fca895322e03526c46881256a3a6e21d35)
(br 155
(br 43
(k 7 18 0x28e4791605327ca708c93e4accb1a213e3b89d86b0ee23ca301ac3ba5632c9f11a1c43f09f05a3443b92609f23c6f04f996a989da5e28e15e47a2e13b29c3a97728e1fc3795322e344478cb14687806c8b8cb2324f966256256b48991463643da261791a2a68cca322d48a82d5194f501)
(k 8 21 0x2622cc9f1331dc6283ca022d44051314622645c468a11462d49a93132c4ec499131a41e456451d5f22c5a8999471a258ccb13628c57c9308ba02578b19471a28c8a38a526244c45d3b1362343f8a7364464c523c1364f93203ca9a5448122a24c9893d16a6145fd2126a22ebc845932464911191b24f4368d30f24cca684f9324bd0f0930991154ec4ed2f1854646155f2460d629c8b11545c24d3327c24d5b05393e3d8368b499b12f365352662c24084f8961bc2c88c9668784089d8b24641bc991852d4204930811d58d1694844ecd11462662c6ad8afa2654c1b53b22a4bc4ed31404658e62322641e4674339b2464a388c98a28413c990732429193e0ed2b))
(k 8 26 0x5aa7621cb295f26a484468a118a54c9185913d0a393b246988ea1a413e98967166338a3a664848f1315e44c83447527659c1e84b2b65b4c599530a19c2c8b316f5d5190a72564ed7d17f25659c7304793e4982a6a391e204b1a2e4bc54c4792f13345c6c96744c4f411e8b94727c49857147204584a708f28c5bd190a72cc204d32564889184f89d91e32c919672d698917117464a98a30b334c9592f43c32c27c2ea4da623c86594e584599131752c28c848a8215e24c6925e4ad01)))))
(k 1 0 0x0))))
(br 88
(br 137
(br 128
(k 7 19 0x9aa6e073594d12a62549992b25a4c454c9897e0439365fa5e16a0ea4e95d2a69d89b94613a4f834d171424c42a86911221c4992f2a62d4519021665286052d13b5649985317e4bc54d3913709f4649992d11cb68a9a6208e2bd8708c8a9a722953735a4c44c99925c1ed671391395351731417e9b9532be4b4988810964ec3587b13e2d44e8a32de4784084ea6a54c4598718a59c9c97d2564c4cb)
(k 8 35 0x1961964cc4dc0658af22d854dcbda7a59c9994113a52c36869a4255cae9354e51715311612c5998b0e623c3195722eaf865ad629654d7d1332beb088b8c52fa1cca79512ae196b58b55bc09a84fccb62d5f1322d4bd94b4dc9f2725acb394f2ae5f4b088baa660c98ac63360f66998b26627451a5e0990a79965049a8b30a32648cabe9b94d0c54ccc7859b065acb08b54ac0c4a569b92f314b387717f23cd293522e5844e818ab7afe574b093530654d3d4ec45c1596142ca2e1169584fa5a13e4084fa664c41153b0509652664fafa2564e52106d0b32be4f88113945c998a14bcc52ba2729a97222e2e48711710ead8c285292b2e4d902cd3327a1ac509310aa9c88b14656c4093b32a5842c8b930a25e4a9a201164f8ae4ed370572ccc514614c3b88714a4d44e9611b223c93137022c594dc989352fa314a882997b4bcad92b4e42756f2c22e42cc6706f57cbf))
(br 152
(br 92
(k 6 20 0xd610e5389b14a4dc4788a9662762cd3512227c4d4e326607d0bea2a26d3b29c5186891e4dc4f4b326618cd915b1c6a989a8718fa3642e95622a564ba9324b422a4397e1a691808b27c81654c5)
(br 77
(k 8 31 0xa72ac9c8a3a561ccad94f3443c90f0339564ec9993d584272559b224c15619c4a8b52ba1e4654d912643cd129e5f52f0815dc808a52a624410229c958d24e4cc8751326286890f23c382ac9792664649c93d13751ccc92b2ba2ac438d92a64f89c94d0871d4808689666b46c8951221a45293a2764f4879472564bd3509ba8e09a8da07f1224d44397b19c9ea2a68cbf82b2024b44095951c95821a66464c795664427d4f068b564795d0e643c21d7732c2ac4042ad3913224d2f09353412a9792223c8788b2fc32ce3)
(k 8 30 0x15948ca72a62544f98a59c4e8ab10e28c6c848c9e8d92964d54d1474fc559150a394a998558874042ac4dca54e427d0f053d75534629151f453c51d3326eca87332c2d49902ad39254454590fa1149a86321e5f8558991a697858cab28e53c9188118a958ba92f38c2643994f2ee1bc3d89f29a48c244c51a659813e8c93325a53c3a9021224a93d2ea454a98b526a2acc08791324e4b48872ba4ac4e8a31b238d3b1a227258cad94f2a651c3b85593d14748c2c8bf0ee28e8c855a72658a99372645a4b08a314e1dc4888b0f653cdc8590f248ca69191329593b1c60ea48c51cab075164978bf0ab266454ad94f12e534be96114e958e33442c26592b1351e48c85912622c9184ea9e4ecae8731c625c9789927c11624c95314af)))
(br 108
(k 6 29 0x13906b08a27c9b97535e28c59a7a0d44d5611ad5b44ac4f85514648cc5a9e5444e97217426ca509d94a3e99d14f5e4295650bf23c27a5c9a22b2584ad89310e345172321d44a8cb)
(br 95
(k 4 12 0x5786b29654c8b834cb948c628932022cc378ab)
(br 90
(k 7 21 0x4ac12647a6e26e6983988b88c8751a24853725625c314692ce51c9c8405372ad3b26c34c9104b0321241d54f0724d44c86913e2449d0629394ec3c8890ee48c11c509a25384ac558861cc2b89312229c35857a9e438918912b24e48099627652881)
(br 154
(k 4 10 0xd3a8e53c48821d3b4ac4ed392f24043588f)
(br 178
(k 6 22 0x15f08b89c92216b614488a725a4649f3141b55f07d4acb929a21c21c3699629e8a8ac8d32048787508f57411ea39a225e808ab)
(br 157
(br 113
(k 3 4 0x2724ac4f8b9)
(br 72
(k 7 24 0x1633144a92f09f4843154d4dc0c296d2e4c529a2343aaa24644aa564cc9c94102d11709bb2a53cc58aa29c9189f0f221cb929a0d44784d11a1d44ac954f405658cb392b25e54c8a96d1324e4c54040890d25353729e4acc536a54c3c94a2745595d)
(k 8 31 0x62c2bd6f53c9798a1360d61cc2b84795e1843688113225c6985904593e26ca706993e254a6a1e12126c7716630a5198a136d4a6e1a62e567033a53cb6aa229eb095713d56d3706b43c57da90815a42e4a50d214ec5816c9b5bc2246f13708a9697d081534c50f218a4f4990318d30f6574b90f21d44aa46958604b697d3523489bab2454ae94127a2243ca0216d2ce5c9171261d4d293328e23cae8954e42944bd6721c4dc4acb32ac0da1d44098a184172136404a68d3204498690ea1b4c51549c85912a1e423c3695e21c55a321724e80922ceb4a8e0af1a50113a48c7525a4cc26c9e9012828a8b30ab29e54d391692640992559556451cbaa322d24e48c84b2eac289e9392e4172ba89543cd1)))
(k 8 35 0x8f0fe1cc8793903189d32c9f0c192b2ba5ac4097312e43c9c99507e52c8a85b53c4c94e56c27c6b03f0632e56309f4bc1aca796611614e9794d12b32cae8a793e20411cb313a3d8629a609b89f21e29447a9e264c51964d89c8d30fa23c4092d11a2942c95d2ee64c598732c643d170cb2543789e95921e45c978810fa1ac4d96721c4bd0112b26654c979c60a0a464bc5995925a53471a9e25421d010b926c379173445d42552310227471985132344598d31361bc8ba3218a498ab)))))))))
(k 7 27 0xd10892ac8529e1543a8c70de13b2965b43a8851322cc34a5e274ac88b0fa2ac4892b27c2726392b0fa28c27cb910e20c4794a276998959b22541424f9962565f8528af24c2e431d3b4842444a9654642e213eb198e1d49c86f126534272639322cc99852a562b24895315e15e6586595618e2ccd91a212b2949b97e1a64289d89e8934bccb9370a132c5f8d90b956c2bd4755531)))))))
(br 113
(br 77
(k 1 0 0x0)
(br 145
(br 82
(br 149
(k 7 23 0x4eabe36595186316a394f4c46556b30625416658a7654c51c3eaa21470b2a896f212584a999113b1f58516d1665acc284c986254c193b69417e98a1a4dc615391472ea64565151296a08b58d334a4e4a8a5e12d4c4a09612ca4bc9b8cfa962cd3d)
(br 93
(k 7 27 0x29cdc843b3e2765988910625467d330d94b44ec1904aae22acaead6262cd8ae8af2fc4f48f9722be51c810a3ab24b58511f30c2fd0905e4bf25a6157111f4ecc68ab18666c84aa226651d271d31025444a99b50410e9e843a76bf828e9eb4a424448a130630c2553b4e417e564875841dc5088b25a204cb9872ae49cbf99b28251cbd9392a254cc2ab60c347c55aca24e13a184a5a6230d0d)
(k 8 28 0x989570ab11f2fc65a7217eca8b8abe56c47d752ca10ea782fd7129cb092d282045abe614bd9512fe52d7729e4ed3d0871624f84c4a795321255d7107547ccd94131c2629e8ab34c0bf5c54b4341644f85b2dc1a6a58ab25a5044095130a1ed2f1394dc5952717213d0bf1d4ce97f17f27c97b3e2843162e453a62e988332e27ab984edcb2e2a78a7832276c28619715743e86193b25e254639092ae8f85b40a55930a575a524e4243e8a12769c89894b5841644189156c16429c7512240840a82272a88c28c34349b8b890d59547)))
(br 74
(k 7 25 0xa38bb1265646195e0af21d3d53ca59332724642726193a2ac234ab9c536a694ba88512272c4999513e2ac3ca7610e4ac358732ee4649989d2f61bc498ab0ee3380d96614f32d3712b29c30d2709c8914ec439421122bc30cb12dc1b29693933a5f420927266694a59a2256274654d10a14dd090670b130c3c83795e49c99)
(k 8 31 0x50851c5542f8931d49ba626583b85d2fc284b311a14e4e8d1025a65891266a392f156589571a61965389da423642441740d121d3111e4ec908d30be3a89d88b2b246962166ca9711b20ea55aaa1572ec6993a0ea499092bc6389893d2b21dca389793e4ec6397215f284558b12dc03d14e5f43189316e2e4af2c4469950fe5c4418b31142acc30b115942463aca23e13930cc18ab2746888d2764c4650d11752c4a399527631c5c8c316e93815ea392b13152c9e9370794e43487d137344b2848a9e3a87313e4ec228b718e21c5c9511a629e618244bf1562bc538b732234c638a124e5749d9a532a4dc98955424990cb1b24ec688ab16629c498b713b28422857ab22aa618992da2aa8492761453c6888f15e4dc99863a762244c52f0f21d45d92d0612842849f1261724c4b71551422bcc31731222bd650ab155245590913642e6a793a28e9389693129e4ec9398326e615090b948485)))
(br 149
(k 8 29 0x9a92127a59cc09512e21ecbf16909d524a59710ea5bc9992127a545531692969793119517228cc08731b22dd550bf4242fd6b10a58c508848848b915e1ccb725e16e5987509d25e5d8a38f624e4c433956212b59a225e1d46c9091022843296510a2344c9220993125f8a7a964e49896b0b94bca512f46424e6897512e4648493d2425453b0a990e0b13224f45090924259d870ce9d85592e058aa29d91a2d6cb9962c64243c96d2ae4cc989392a24f41d92128e154ba84c49e90a2aeb789529e545550b7afa9a89e94f28ec284a93d5ac2e4578552fc2fc265351022444a9870fa614650a890a8c8578953644e40592bcba9512c6a7aaa4f49984b0de09558d4b15626a938992324c4b29620e627249c598b25bc4ea7628e2fca51350de51c54d2717e60c4292127209d4e49088514a524a89474eca596f29eb48288b114a21c4e8b92962a6b796b2ecc3)
(br 177
(k 8 24 0x5789c854cab344848ea0b12bc3da8e2cc15e4dc7533ca789c96e2e44ec5c98e0cb2bc26a9899e1bc3287b18e2965b8b916451c2bc9d99e424a58a517254d270aa8de52c529860c71ac3789316e5ec2e4a30c3364578cb0ea139274458672d65583c8a310e67863a5e4182c45199d0fe2cd551322ac329270b921c2657530a24c52ca10a32746c8938b11b22ac9b86721228c950ab12a2bc7511a0952bc9885449e89321c2b2588c34c5552125943299618621ca5244284638b31462dc4686195e54c52d270a598649d952620de21d350b12e4528751314bc2249389e9864e4c386725e55830c7712754c6388526a2cc49c7b4ecbb)
(br 157
(k 8 24 0x4796212a29a52d3926a619191124dc2441861e4a48892124a88f2bc46aaa16250865126272554d389392a54c9b966162244a30a50ce558244579624dc4b0c3214274d103599e09c1d9530c624c6c8650f6122598a114749c4e4a314a3a85880c643b0e2acaf2a628c618570af1424b848897266bb9191514dc2949884329630c6787b51c24c679a2658294b331c19c21d2f08a2344e8a31a24d4638a52e42bc023b4615e27ab2c390e0dcb9852b361860952715954c9a8438a20de3b96f1660a894b5657510a4d4aa82530a144478a131c5bd770b119cbb)
(k 8 22 0x4bad62e421cbb151186aa8b7151132a38428ce15651c75042aaa53c4e848a5e6785c54f60c53d21097a629c834a52ae22e45b8ab0ce5f4c18cf29a5446513916719e4192a1222956526e30e4c49094926e2acbf98318f262baa4e31e0a513ab594d28e564c310e33c3385553d2142726197116e186a389108533cc8aca13930c9516b53c594baa4e1963a8a39764dd090af048a7a848952b266cbe898a5e2aab289ea9e262a68acaa21622ac4a94d2a25f4a5a4229ec28419214d4b48a5a4e262156aa9490b94bc4bcaf131534be96924e15e2e4a7a6a5d81968498b16f52d3d5fc55c488579569baa629e2b252861aee264678d11961d43398d05daea989190a32e454cbc8912ba53cb38a5352634b989919e9393725e5fd33))))))
(br 135
(br 97
(br 149
(br 99
(k 8 28 0x458bb1922d24085daa249c6156d0ba164c5842ace194aa84183594625d1f0a11e42748d12f2ccc084ea121664c82f94a18329a4c44f5631ac9394f06959c2ec5ba3e2645284d94f2122e83d02b86b5c44c86528c2ec530531764188fb662ce8c88f96627a2ed2f2e413aa88a8902264418b30d2594b09492a6604a7927454668288468512de47cbb16a0c44092d0a1544c085d8aa08b0de5bc4f8972ce21c4c942849190f22cc668a51364a85089d1365ac204b5066902948b32da6042d5311290ae5299b0a510e978a796314d4c4ca8a4a5e6045114924e4d4a69390a15b45293d1766051716f16653c1424a94b47c5186904326c4f932808978469466b83d81e42b97f16747c9894f2945c94b0ce458c911f33434e3358322e1b4a58570f64b88f85765c1d96f0a620c20c194992dc2cc9d25e16612a9e85d2d61cc648cd1ac1723593e13a2e46692929a54cb589513265c529361362944a8c92ecd9)
(br 148
(br 89
(k 7 25 0x1830c392f2dc59c704a6b2e454c296d30e5fd1719627aab9490b14d42144092f3064545a93511a5245099a13d1963347f48d630b753c53c9707f101334a685ba96675330a594929a53c6296e98814ac2a7a33440852a9600e628a14242dd3b16514a4d45a8c51624045f99b30e59d1f0989624bc2c46b36e20ca49331bc1365286b2661cc4b88126a2e44691516a284d7)
(k 8 31 0x6b19a16345c48cce9332da238b184726c508bb27c4b88b90e22c4f4a5afe28c30e4093d26a5888494b6cc0cbac6a593929a4f5172da21c51b4e14b4259b0d5a2e2ec4f8a333aa98b788b9162d43788b8b527c6ac6b1534cc5bcb692e0fed984251766d671670b111522d170ae25c9984d99a674518be27a59cc28c526a25d1f050a2e6589e84c93913a28c6b19625c4f51717f52c6693332e5bd831572fc27c8f89ab0617e5b94b33619c918cb32e55d4f027cb71aca78870be2c4658bf4c412e668d913a3145c91f2924cccf8671761154c4b10c52fc455835ac5a46bccb840a0225c4049927c27c6d06b28427c8a9b22cac18a31622ec5fa5e0c51361e43696708a4c84594a18a518971424545a8bb25e6b81ac4d91616ea880865198a2ecd72926dc4b89e95d2e235c62aae2d29781ad2f5bc1ac2b99a32d3b))
(br 92
(k 8 28 0x13b2969e9515fce996b2a60ecb391665c4bc8b89e91759cb09531464ec9f08bac64c43787b27628c5b82f1624556f29e13d59c978b706b2128b87b26c2ce1fc8b91628c5f11713106e3597613e4b89d9170fe4240be9d9092a665d3d1462b82e29e9350be4e4a58a514615ca989729e45c9d916c1809782e5b89765c4393e2988a93d29a4c4bf05d91660d2704884c90e1c4378730fa174369152de2845298a25c978d916a65c5d9ae11752c5193d4cc4f42e89b26a4bc132c19731872fe5b8d654c2189729e45461d3b07f55c25c371832ce58d1702dd831e42e8b893216e358974cc454a6a4e35cb308a9352fcb18571422cc9d8a50bf54c418c5a962ae9e8a309c90e6656707d10e4081f4a522a2fc5a8c514422c3493b25c28c5f9ae06b2c4518d71325f49e8da5bd1f)
(br 78
(br 190
(k 8 29 0x1494c4c19172666c43c9bd32a292b691912a5845d98918d202b485252f2962c4c196710147c3888332a28c598999325b4264588f232c4bc58a324086288316626c6587912a9c88f90a26252ca682d2c64ccde98332a54cab96122e624b513155418a34aca27234ea79534542cd510baa924e45509ca4e624a796307f4644596f2a24548f85727611725e48c6b2c64ec8a9512de15c4594f27c5d86f025e3592a5d87921c254cb0992fc22c4a946232584255391661b4409624885985c4c52d65f92f32a234368792de1c43491733225e645651762042aa1217e26c358b10da424c9)
(k 8 25 0x8b2e20fe5989da022e2c394f1314d44b9271092e653d651274ccb396b13d26a28ca58c936e21c9d8bb13529a9385aa3224e2b8971a729e5ac8c97321259d871672e225c5f22e23253d3360c2843654d2d24ec989551494f436551131464918512124a89ea2a1172cc9386d10e0d92fc588fa2e25083799214a348b69020ec45c9b0ae16653d3327606926cbb07f20c136598a60d90d23e9490875349501fca51769397127647c2b8872442cc2ec8b12a84aa610225c5289927630625cb34bc1fc4388329654c6489914a45c5d8a7a6628c6596b25e65c106a99192624bd6727c4ec17b24445ca15242896d254b389aa721366c8b19063242446ca12136528991460ce15cb698f26666cd396b2a645cb385ba121469d83589121c4b88d14a4f84ed1732c5f8338b109f364b48a10da27652cc1902324ca89953d6f))
(k 8 24 0x5b8cd14617c43843a2e23e4b8668ae0aa3f8b1b0210e3684f4954b40fc59a9e54428c488a122e32412d8335c69825d1f0b349c6b91627214a2dc518994f42fa1212255c8b8b12ec45c2cd1f4ec53c9f0d90b535c5085f1765cc8486d0a620c8b9571a62dc9dade18b292668a4a2e2ec3346cad21225a4a8a9612e438a593b29a588a30d91835356713b29aaa86c9ae2924ec999710a2508b18cd052922544668972aa0aa428a125445cd908713320c9f035c4fac61bc4b88659849cb492a6052d12f34c4586b94613622e6c9621b20992ea2dc4f933364a49661363495510e214524d70ae0cd1848309a2847954c52c9d92f13b4548f97d0d95bc438a316a404508a58b30d61e48aa92c48b284b4b14ec99824575524b6a324c4544544d942481)))))
(br 105
(k 5 16 0xb9142244589152764bcb19192662024096b26248c4791f)
(br 145
(k 7 35 0x8f47d4f10e1fc6794d2c651c4ed2924e66c9c933574d498515d3344194b13a29eb086b16232c13b47c478bb0bb2843656f2c2244264b95746287f0a61ac419ab15d52c4e94d1624cc2c4458b325265a7a65c5f9570c585d91f53c47d6336614c3fa7a2965993919a66c8492754c56452d535fc9784c55d5ac1266394b5ec1964786529e33c5d86b32e4bc9f)
(br 153
(br 139
(k 8 36 0x27a17d17e5c4ce97932a614b28b1392534d895d3023648a9391724f416a5cb32ac9472ce5bd73336154bd80d593a59da55cc3ca925948a9851725749c99b28e664a99350da534948a12f69389c8c5a7a2fc5cd7d06c9350da5b4409594ec5999724e5f45645fa025357519773cb38a4b564a43669eb32658bb1491012cc8c95d2ca2ec5f9535fc13e478b33344044782a9024ec8c8b935c0c5b2aaca7a66c9a8bb2fe594a69474b4166a484053b316664bcab24a4c196d2a64bc4f8cd2ce51d63)
(k 7 22 0x5ec4c89f19e63ca886725e4a42ea59ca78b297d2c232c4ec565774049d1155fc5f59913b19e8f8acb16126254d7142a496614f25c6b8b34f4694679154c41592c62c29394f524cd98323e4ecb316228c5f8d72e44ed2d0d70d72cc47c59a4e4a452d6725e27cc5aa62a649c3c89d12e17e8f8671962b84d89a85c8f24bc668951494f4ae84b54f54c4d5610a493a5f9292cc54cd70952ecb705cc9553d47))
(br 79
(k 7 23 0x47894ace4c4cb29e26219628c4ec9316658c45a9e1fc1956713b45c67828d4f11c53d974d42524ec5aa2e664488872aa55cb39312c653d8b021d3553cb915531c14cbb0b7a9e62d532d61291761166391924e4b4629632a6a79972ce1ac3f9362da4192f)
(br 95
(k 2 2 0xb7961)
(br 157
(br 139
(k 6 23 0xac8a998e5546789d2fa2e6b097b2d258ca59572ba5342aeb0a6a18e5fd150d5966a48628b32e45248127249c35cb08cb46458547)
(k 8 26 0xa785d54d2e2564a4ae616ea884730e4e5530950669755cc438b12aa16621c65a9e61cd4a3e9a9570a32b26b89393629e5c89aa5a4bca381e54f19e55cd492f16294894a3219a564a89192522ecab95d29e5d4b79475845ccd396f1552c671ca595917261c4595d2de8f9472ae5841744a9ae116584968d626c5bccb2324bd3d12f0598cb2746693d1322e49495712947cc38d74d43645991e9886b95762c53c35c2844a92611c97a7a2524784c49311e8a824d4f0ec4f45f09312f2cc6b9361664d49893a16f4c54715362c4544553d524454570c1896a9e4d498a7a2628a8c92ec1666c8d613224c5b8a116a29e1269e96611c11c9d0ae02f5645a8a114612aa982b17c2544eb16146d484e49d1322d40bcb91aea485083293a35825c5b9260f659b0a06253c144a112a5da3e23e12a2cd3d33c5d447d85464c7))
(k 4 8 0x25c9389aa2e24e3294f1174645191f))))))))
(br 103
(br 99
(k 5 14 0x39a6e2765987b21221cb188322e29c6688faba59c2cd65)
(br 145
(k 5 16 0x1992c24c46592f2fa254b3252334438931a628c8f927)
(br 153
(k 8 24 0xb3aea5b4c28b11464eca39271961d4ae897a2a4b4b284bc0f2988f64544553b2cc4984e9462944c4bb2de584585650b325e3353d2fe0cd172534ac8a510a4f4698bb28e25c8a8c52a2bb96b4dc24e26c2292f2cc5295127a334b78891264a88c8d1262224a893d2de4a4cb524292364ae93933234c2d53715b4ec9694d2cc34d6314a0b0a7659a7a17213e1592c49b0e62553729656ccd0ac96627a9d8c524e5b89705999a4989395b20c4ec5c976040a4e20cbf983126599792de5743e96729a4a49693d32d17049c7b2ccb28cd47c47d35)
(k 8 28 0x5845ccd32be594c28cb2ae5fc4c86505314b1dc4385999a194b292f4d44d59713156c4d4a592d25e55498a7a15932ccb92d25e34cab89728eb885989ea62b380ee9d8b72ccb7aba0be4188902b22de5648a8ee69a6e166b08294b316a4e4a497d32c4dc59a029d85d8d31acb388325227693a2e13e24e25e34c13e2c4bd94d17669a2e2969a86991213e458628d213a2249512e9b8beae22dc2ec9312f57445c238972521e4cb1469d81968ba76ad89aace4d8488489a64248a92d24e15c438cd14626c5c8691625949796b2b653845c32c4d8d356cb7a762769499709b5fcb5894af620c5388719a0c534ca68b314e28c659572a252ccc97b2da1769395b4dc2b6698bb2dab895d26259cb2a3223204dae61dca592f4ecbb0c620c2ed093062d426a4e87f1061e44296516a58c328a7132598873441722ccc294b4ec2cc5d959524438a51372c4349652ce574d39992523351f))))
(br 100
(br 107
(k 1 0 0x0)
(br 102
(k 1 1 0x12b)
(br 154
(k 6 20 0x18316126e5d85d93b4ac6885baa614ab18bc9225246747918e2665c82ed3b14a5189da7a276d785da3e1765f81ad2b21cb392f)
(br 164
(k 6 14 0xcb49c27a27aa89914ac18a5daea1e431d272969d893266116274358bf19619c3c8b71728b82ed271724bc3387934428d63)
(k 8 32 0x9e9532ecb092d0ee4bc3985182953b0c716252c772124bc3f87348c1dc5d96e00da3b98a284872e622d8718e4f8a78c765c2a69daae12f4ec848fa25c2765c851a124bca74ac27a5d91e08492b10e6395725e56c5ba465f88a8429092ec3e8752ea6889d8a793e2fc55d0912e48858a0218a8c8a7909116256638bf2024645394b10e51c344a326c4bca693b0a509793e1164245906b31d2b07b56c688958dac28276958e64e4b29772d66545f98325256d7b0d152ca3a6e13b11e3b83993627a8a82998a18c4dd4b08768c52c91b2660c2e46b2024645f8ba9628b82948ba764982a25c9172ed3302324ea66404478c723e4a49794710e52c5753b2465d91549cb38528c51421ac45cae97d23e464948912c44254f09f28cb38aea4e1b4424d132c0d1454628a512627a4f89da6610e489464bc80865a4e4649b89b2ce45d63)))))
(br 91
(br 105
(br 104
(k 6 20 0x990fa3341666694717e9a8832b22145bc9b98b0d21ccb294e08d29c652020812647515914e20c358bf22e1944692b2243345886322e1d56112b0652cc9f09f2d42b68a9232a651c3a91920243846a120e6508bb)
(k 8 29 0xa505c96211654d3d053a5265c8f88708e1944c96f10a9889d08d1621a43a9370b91f4438811dc2993320227a2950925e2d41a43b884a5e5089898b2526686693120d2b1312fc09f08d2c53b2ca5287d2aa0b125e9d9594542944312f4d4c1858a3e5dc4ac5dc9aa3e4549798b2da58d5317e0a52c4cf9772ca60cac89f25e2fd230731426b8528b10fa2fc8c8ea1726684fa02172564a49351ae3f84ec8114a35c2c4469724dc4e87f4cc4a42851f424b30959723348f8870cd48c9b891a125dcc18932b251c6b0a11621543487d0ca4643b8b50ea2621fc4e94a20c8085299a424498c58d648c438bf1123d8979762762cc948870cd1665544492f10e958499ae20c3586b91651c1624c919266294bf1760bb2850913b40517))
(br 93
(k 8 28 0x4ec0c72e622cc529a4a4a794710247c3a91712629caea1235c891a2202ad8688c54cca584044481898a27c5a89d2044eca391709b202a991f2b227aa5983126638358d714e24c4e94b2662b92a14a3149793d24e4c52307b039a765342398313c4246b29e29e919332b629c1ccd10c714a8f89589b28c1547d1512121b49687335ca10c51a212a31509097912918939462aac1841ab218ea5891ab613a3593114e2766b90e0d612f35c939352465cc5393329e47c4194a6c85cc5a9352f253c2ea4b49a9a20ec348fa2665193126c94895aa225a5091f12a24c9184d94a274b1)
(br 73
(k 5 25 0x4cccd0b226496959099902264790961f4508972cc5f93126a2741d88fa1215c6388b1121a439887)
(br 95
(k 5 16 0x25e1b22649489d49c265090d948c4484d9a21a42cccd10e129364d70ae13a4a8b9)
(br 153
(k 8 24 0xb103b962144b90b11e43f84c94a10a9489893a56409f1e4408970da4d4b909e4643287510a264629b218ab28ac86c8813152f09a9724681f4d915b232978539721fcd70d713a28495049d172e4c18752fe254b288d2024d4584d125247c6b86ba622929b86ba5618a31898a463582c44291f135274d90fa2343a8951312847b05c88d26c1a23a84092b2925284acb1234564b90a23c84ad631fc1e48fa6a0a23e83590631410c10ca52144dc1694e0c2518628751b22946507525c1e495334b3)
(br 102
(k 7 22 0x15306703c8fe528a48b12524d8408fa12e1025291a1871e48516309b364c513710223e9a9a21366b8a34ac1cc948d14241d84082c52b1534d4790fa60c8f88d14629c849720c52e48f8a311a21465031254b30860812e45509514627c4d94731c42499)
(k 8 28 0xf253cb18993649891f00f09f4ec308850ea594a992f13213e4bd0914213a172264b12ba04ca5e274b909b2c43d88d1ac60c4f92e54c1722749f14a3f8538f21022651f09a88310a3143284b8a720409d56cb125e5284ed2f5b44d47f12947c4bd5324e26a49d4b119296a79720751ac3c96514e84826d2f0e61acd7094a5e1ae9b9326c8628b12126142745109907d2144e89f2526145287b2e413e1bc7d13a1143d86110a18c7f12e5749a8588ea1168a86294e1e44688128c2c497a020f214e9794259a560c513a284b32542e25185189e9652969593113e1b23da46166c391912a0992cc6c90122c2784326e0a32e46b1234bc2549b0d251cc708f98e4385881442c55548c979170a75642cc9f12e0da4d94b25a194c29750b14d447c8d2e4848a112721c2c47516a254d1)))))))
(br 89
(br 102
(k 7 22 0x2049989b27a67413713eb1a5249c9ea2e0ec0f49c8e62569d894ab61634a41cd392629783d89f23c2523c8de24c0ce8ba4611f564ba97207f0e69592f26e0ec58d171265ec9d88f23e9a857d5b15b5843f84ed3761ccb08113b54c4f49a92b11548c8f93b4a42043d1152e41ed5b34c3451913903e93b27d2924646447825d4d137595171535d4c5)
(k 8 24 0x27613d4ecad9a6252a591f23204fa766991705a1a64bc9d06f17c4c58111758c4bc4b0f69584fa4e53c1d48f1171352b69d9a224e1a2364a89872b223cbea762725d869a5257d1512725429caf89109da564cd2f08145c45c8f1326284cc7b2625f81c43c88158449d391274644655907b14a2088b8be05293a3d9311cc27ca70de1f41ec8b9594dc11e9daba26ec5837a52344cb09594a4c52312722e1328a89592f22a53c4d88b2b65dc96a6229eaa9512b212927c97a6e26e2563d89f29e2569899d14e4d53b1172b24b45297626e4ccd311714e4c5230d311a264b18970ac94a1b47b18a27c3f8c29a24d40fd4f25a4c53d09ba760f49a8c50c55dc3fa3e0da8c97226e4c493))
(br 104
(k 8 26 0x1752c63d91930e4ac4a8a71171bd3b0fe11e4dc9f07d28c22eb0a4e22e9199621c21c9d25e54c4b88b0bea2a5c8bf15311e564a39831332fc8f88b2be53c25e21c4e8b926cc385192747c21c51a5a1463589391923cab85cb060c699a7632c49c2e53b48cbb06153b26a439372ee27ca991f135334a39330c8a3e2764d89a9964bcb388717e3d85a53513a4b497897897ab69591965429d8313513e54c3dabe18c26c4ed2f2322e43f86b0ee2fd1713d276ac96509b2324dcb508119a2843b8a70d62745f91f0ae3a88f95548cd3)
(br 102
(k 7 26 0x4dc102ac8499964a4979272be55caea2e53c98849a96276be899ab648c2ae5345753b2e64f9830b393eaf87b2b652c9985f24e53c35a5612b29c2563f9963188091721c4b832c7728c27648d2b093a564eccb5848f8c388ba6a5743f87330648c94999146478699720958ee4f97f28e52c4cd3b2b225c9395b29e47d53)
(k 8 27 0x2963b8ce9671462852b32c4987313221c6989596a4f8b098a4dcad8ab8d305289f3649489b2724ac24c810930bb4ac7309ea56698a588f574cb0b092ac189ea6632209132c8fa5652cc186f2529388c95b21c49c8c96a0812526998a093a564f9469d826e29d3b31659c2f87b12e60cb98a30ee2746ca56978b0853a529181dcd326625c4ad2754c4acbf06986f2ae918bb32e5dc4b94b2ce4649b92728e4bc3d8a99233642ed3311e2fcb92b209b1592564bc4893d137224d313d4cc4acc193354c9c89923221c5ca7625c2aa6997e0e613323c4599627c2b88749c4ec4ad273640e6554ce9792ec60ca695f3561ac5d94713e4a4a5996318658a3a5a4cc9a8aca7a2448c93913221c6c9261a62445c98a0b94f52308158d17))))))))
(br 137
(br 103
(br 134
(br 93
(k 7 21 0x9393a29a9b9692462da5a4288614b4275412424c4ae8a6ab22de37e528b92fa574aca7214a114369752241842247514a5d4478a32d460cb98b71466144d8c72c250430a9789f13a594a09212ba448b316a565550c70a51dc91aa22a209f2e4b52042e44bca52142d41129696f0e25948f8852e25844bd59294ae89ca4e45ca693526211268a021810924492a12d324d9)
(br 101
(k 5 15 0x6497107b26a9c8d92a21b2aa8299361743246920212e5288106d31461895)
(br 105
(k 4 11 0x136204b916e19c0ba578a32d64b89d14a1d44f961)
(br 77
(k 7 27 0x1a224e648b70ee4e86b2021745188118e15e4c8c0b4a1b24289513e07b2bccd099314b584c84c9a20f66c85b2cc4fcb690e12e618224df83488950501266324a51510ee2643985513a2143489f0fe5c8364638771512bc3f972274348950d9112808d110110a4c85b89f0ee264529920a320c8713c4045289918a18a4f8324b7364b58c31011b4598ca12f18eb989c8ea29e4189f202594b099114d574b495925a25aaa9512424c571)
(k 8 27 0x264772722e6aa8cd0992e44485991e28248c478c328c6284999212f56ca88890ea2c2344364b71cc504cd0aa1662f82c8d232420c9197f2a24e49384730e59c4a8772bc264c50fe27e438c708b8a0a7ead8b50ee334328c50c6544428c726e4b84c91e19216e16e5788a084a88c50af59c4782296a17c9b8c7045334a30cb8cd1392ccbb87756c348c710e23c570691324f81a501065364c30832e46b13a1325449b8104b34e42d49519a2c656c5aa9e272c6845d5b5c4334ac8599b227442986166628ad877272314479121663445c54f2e42ccb715b0e60ee598af17214cb0aaa166554398410fa1b4b88651391461b4598694043a84c95e14f2ccd909515426a9c85994668834880895224b71550b526a9c85312a2dc408691124e8618af164194c513908f2ccb95ec15e4983b9a223cb589913e648f618626443879126324a5)))))
(br 99
(br 93
(k 7 18 0x9d2aac184a96610e52852a1262c4d51f2622764bcb895129a278969631af4bd370cca6e5342b9511065c45c51f027aba45d7b27653c295354e42021c91f49c60c34861b32908b8835a2ea582cc47a2e5fc979313324f49a93b1094dca894f242a08ae88910227c428410da20cb2852a0212f574a78b32ca5c4d10c94848486893a5556d)
(k 8 25 0x14f2de9c823c990832725a896404404aa9862c623258cb52044e50904b34423c891310599b2668439a24242ccc51ac08330c9910a154398a32121012ccd90d22245b04196a1a42a89304c8d10d25a89d204629992da424398531124f85b8c31664241c44096138a224485af2ba2545b571276a599930618a32840ac627ca508309f8ca4f859a765c8448aa9266484e8ba9923345c93910a0ca4c4991011725284c93e175324668851723588f05c422893294408fe60c2584f9322543095516e4044048512e274264a331427c9693d2aa4e4c19410ea28c4789513a3684c88120260c4289d08f28cc30cd9320d959c328692724fcb919218a1a83492a274554c308128c2e56b20c22e1ac4a84298a4841d53127a13a64868a024ecb713e0d4478c35b43642649b8812da8089d085344328b92cc9b))
(br 155
(br 139
(br 172
(k 7 25 0x930813163449e9332723526c9661a48482cc7b1cc2a85944a92d27e274a09624d85990a1262ccc5099ad6b38b389b2e41a6a593d64c2725554b2425057d0812945bcc993f1b21ac5ad632bc1225a8be98a12e57857a120d2c984a966344298d92326583a96e16a4bca087b1722dc578b329661cc189323e5553b0409751d4198af1b21544283a91f2944e46b1014ec478b930a0eaaa85cafa25a162998d112a1acb50732dc424a5895274bb)
(k 8 26 0x16d0bda72b296152c5d8d315e2d6ba90901b5ab2c2a58d325a9989ca7e27e398b58b266425d21102266bf93b14b18a64985090a96b48b28649322ec5c8af36e4b535057a725fc8f88f2ee13f244b104f95e499650952dc2550126a13632cd109b2023f86153912a3d81fd3534c27cb51352e44cc9a97614127c9994b16d5a4809612042042054b23e4ccb35343142445886d16e2ec648b915e5ec29a6a2f24a93912d2724fcd13321614b4809024bcc2ac60ba19617c599622dc3e9690b12762dcbe8516144f4c50f24d42cc99212132484c90892744d4c293d2e417627d852c21d4a090120413e5c89513a204848c52ea26425cc926d55))
(br 144
(k 7 20 0x2943d8550cb0c51a69c9352c42c4af0b32dc498498b12d42fa4891e12213e2a9352ee5a4a5aaa16a272588a525c2d46518b2de4cc165552041ec4d99a14a848598489025c85a8953441642548912d1a4428b926a424528d12ec27c3487514a61cc9)
(k 8 24 0x588c9664364952021ac2b8b92aa6142cc62898a961ac578b907761c0f44111209c1626589316a20259a324882cc3499625c8084f92a2dc498ca11ec183b8e613e13e368450b75044083b8b76fc4b9832124f4b285319632434936296464d30554b3504a795127a534698324b7aee5ccb0a3247c989235ec4b4164c916a5dc6155557c3324a89685789327e5449d8b123e4b4b3364504cb1552d42025e45886d0fe194b31e42656903f9624042d2989324f848a7a0b1364530658a66486c93b12760c2447b2ec14c4b49897669c9f8139664f48f9729a864826c5d89f58cb7af64b4b39731015ad2f1412c612c3987b296112648990a088e4d89d96e2d459d0113f24c5c84048126a364b30b91091f459a9e1725d89fa7a2968f89f8a5a02ac829880966192658b92c64f45db16166282b18bb32a4d46c91f4c425452c9d0af0e65a8b729e2e45d8574e4d1)))
(br 92
(br 104
(k 6 17 0x2960fe3d93b16256c4d4939760bb4d46c8b50fe5cc2a92710e14c9d1120811ec9b0992ce42843899106648194832dc32497)
(br 139
(k 8 26 0x15518a489362461360d64882306a2743ea96224398bb2660ec58c8f09b1ec0cab393327a2749f9192c208c9788e35e34891b322bc2989727c3329e8b20b12ec5b88914a2644b9a60c513a1fc8c8c912223c6c91f52c296408c94cc9192f09b4e49f93d06656c5d86b20c2444bc971021865a93b1b2122264b107b58c448409760b14d44b8b51064e85d91e16a6684c96e324186554910bb6649f199135244419361861364f88323e3288f94a3b84c94b0992729e93b0991941948117618a588a58b12aa4ec9d0bb2942bc4eac209116a4c8b14640ca4889d14a1bc628c31624d8918b191952cb0899b3226c6bd2f27cb3)
(k 8 31 0x9a88c827c5b13357ccc8850c6294b0ace1fc3785724e0de5d9232cc4fcb09c552c2989e85d29656c389191672646287f09f1cc2448f10a1bc348891ac1275cc9f0ca1543794b1ec0da5881793e1543787f09e14c328570b51dc26a4f8c530c428a51124089399207b2965841355f56729e5855b14b15c9e9662ec8305d8831dd6f14b08516c13e9aa4e1bc5d9af1064d85d89face6989f89b21c1949713f1765c49693d0ca1745a8890ce20c529391921a45784384d8ee6643d88311249c5dc529762969e92327c16658b0e18627c5286b1924e44d92e2fa8fa4204c89f14a48c9e9872cc4654b1629f9650d23322b8af10e1554fca585a8a6887314ae8852ca489865ac3d8c90852ec8f8a595549d8b09c8d64ec3d897136324b7)))
(br 144
(k 6 27 0x1221cca78870ea2146686d2ea314bb95f10625a53cbb12e1624d89309728c244a521216a2da4495b26a4cc27c5d86d29e57c418cd102254349092e21626191e2bd61159162598478b5194554b723e102938d1)
(br 176
(br 71
(k 7 24 0x26d5513e589690da2144a89312e20c2289f93525a808bcae20f22d4a317126a4e84fc5a935244510951a4254a504e8a51352c49111726ab18528d2186809b216a364699512ea21c4194f2be1b442971202274bb0aa96226c5289d22445d0906d13527cc9)
(k 8 21 0xa0aaa16626a45cd904392a588c31352d4528a88438f249d5b11727a349220d2b485984b20c27c364b31622d5190a54242d4890cb9272bc5b8a32ce26c449921174d4b89590d22cc8c9092625ccbb0589272ce26c56c2999228caf0c95dc4c4b30c92e65d83c96a6885999d2ce4649e8c31b227ab19556441191a65dcb59690f24ccb345c2cd3f13f2eab385954d5c44cc5d4d9202615632a20951712ccd91a22d45d87d4d42944cc5d966202b39510bb59409e6ca6a9684cd4d0bb2fe8c96907b40459cb89332029684a91224e8495126a4f8504d32124d4c1aaa13e5542d51916e232ca96324e56c5d90926a9890222e4d4b284a89f1d4328d110e214498b70b728c254831365d4848890adad208258901101464a89352d46b))
(br 183
(k 8 29 0x5f4c30d22143996d1dc5292d2c6314368651390b14d43a96313214c8092a25aa793119213332c298730f64f88b91213e4185a92609f2c4649671068c85541dd350a64251729e1b44393609f32c62abe16a1ec2d45b34c20c9a94613b2fa24c378833528b8871925d4a889b2f6424699711464c4af9760b51969c9552b658c648731061925d85a926162c184f8ca14ab88d314657ca7a4610e08e1926889f0c95dc349192466592f09f28c27c830cb29432cb398a0f66989a88113259cc30afaee5d867595040976a58a50cb5cc9e88f0833142ca9c96a0bb52d3514b176b184aaaa2aa59c238b3a729784993d2aa58c69a7e08f2fe1dc9a976ad82553d2ce2c4c345c45c98955112144348d327e194488811963241f44a9551065c4228930d24c4408ee2941bc3b976176438a309130c478c526c9d)
(k 7 27 0xaf8772464bc989192e62244d4530f610e688690cb919112af86f1a248c730d120c204930932aa20cc904f9352bc970af34c2ccc509f166618619460ee12a58859c43a726889a93225c348892d45644b8c90a221c4997726a4d827ccb1364d48c88914f1ed2709382a9929a9760b3554b708c868aca204b310a1864f8bb0f212aca8c91335d452cada6a166254b709b5cc204b505512a2124097155517))))))))
(br 97
(br 134
(br 139
(k 8 27 0x2ec26a1dc4d992a59b93523320ee648a517e2cc4a8a695e1fc56cbb14158469a6620456c14a95aca5c92f0275352ee5344a86117e9996516135d3f15b54c315892ba1ae29a5dab2192b489a8c92b20c95353f2464bca98bb47c2b69a8af24624ca992f1354b45a8952ce264ae94127eaa89992b1662fc698b50ee24c4592d24e4bc3893f14b5a4ac98514b5544d84d8a6a56508999722ecae9534e42e46b8bf2da54c5984fca5a5ab28a9a722a64acaf14b2544e5591355845d8852ba6c85544e94d1362fc4a8aa96a1a461c8b0b547d4b2c2272505531332bcb28aaaba272c49591552a6978c196725656c6493329693858533664564554c95d42849a8b534c534811952ea5545a8a0902b485d95936501)
(br 76
(k 8 30 0x98893a725045185f8830f61ac6496b13a5045792b07699862862a9e9789cab22724cc418c70d6498629ae29e3b8a594d12648ca98950b38c1b0e5a499897314bc9b911a5dc4e95329aa895d2b235c9a93125e4e412e629bf13a21c2d86d296ad84b0ee9f9550b314b1665bda916d54412ca30fa246314910598ca274b98771c44ac4895e2344ad912ba102ac8ac9534c45446b9712142155509f9ae22c95065324d90ad98a2726c8950fe1064389993e18a4e5510b718e54c97ae212aaa93616b5e4ad9411874b43e95532a64cb285b52d5d44e4a789caa6b797116f2aaac896935544ae8a9a6253419c4b89f0d64ac579412d628c4d44fa5e998bb927256a5a0203291616e1b44eae660cc7ab665c34eb58a32ee21d4f2ba0831dc6ba6629e5f8aaaa61734cd8b18314d62d3f1711554e54b06b2aa579231394bd1f)
(br 67
(k 8 27 0x1390a22b64bcb294115b15b2ed390c54b426c6b2426485cab223e2285caa2172428648c51743149509b13a5a82682c94f3143084912a2dc4e90219249813a8fa724b4409351a41226285caa24e452d1f1fc0826284ea6ab488f92d2ca1344d8670fa2e44e49f10a23447c9d0c5204638772c25084e83069693a574a89852fa2b6ca82d0721445d4a115428496951314324711550d22e9650a125425464ad211452c6509d564314ae9022d50111f30a204a8847d85244c18b90cb2fcb086ba5626c4accb89756c284489594bc142256648b92ee6295914b26cb08d69f8c394b10648c3889112d246234af091554978450a613a5f87d0ee122408bb0c513a1f49197218a9888509b254d9)
(br 166
(k 8 20 0x5ca6614a648c724e66434cbe976484958a593f31449c8113f5543149cab20ce98848959404a082ed270648c214262a3e1223f8628d21515dd332ca11f284a8ad20bb12e24c50861282124c5204544488af2d2808aa96616825495a7e50523049cc54e449c9d2ea134ae8acaa223e9f8b5a964acb28a794b18e2bd0114f48c545411394c434c598b99425bc5794127e192a7a661f84fc9c992306959410c94cc4a88f8fe5644e4a5862a7e5c8b89024c42552713114c63)
(k 8 23 0x5f54f14f0c1a664fd5113e5842548faaa404630d949c9189fad227eac82563191f2b65744893329ec18d20694fc4fd3515949c919690fc4fd21135256a59311595042e222c519a70c2a78910d64fc6c91f28224c5d92325e56c9099229e664a11850c513a4cca58b3a9e2ee60d5120230a9386489569cae8234d93162444aaaa2a247cac895a9650496953202574a50b92d4630a52ec50a7218314f4b49795d2424c45553f16a5948f8c518cad8a111f52d95)))))
(br 99
(br 108
(k 8 27 0x2e20ae4c41a5352de1fc8f93221c2e88f06a23410e27e53c5132a6649d08326cb909706726a2148f89320d170aa9390fe5bc4791f2643d0328b94ad75027483126aa8aa166808809462de9d8215551642645185192b0fe45c8b0d624c1a85511a6b88485193a20c46992045264ba99a0459060b65183d2de1169588f0fe4c86b276154378590d221c468cd2544ac2e57104b9ae214b988f97212a49a761662542b0d72641fc8f04712e47c478961669183fa9e166a5853c7f08b23cb386f0c6808958a607f52c4b93b1264d8c90b792b10a19c4d88f246324990b223e6b8970c63b84982588f9ae3f88f2de1324d86316552c9a86f0b22349da72528429351261364083b94a45c4189d92a2dcbb)
(br 128
(k 8 29 0x174958458990511fc1845b045932498459021164e94a05b1fd8510e23c2043f88f23221c2b09d1324d4c483504a1342289613a4189f09d55427447c9786f24e5294608322cb714b116274c284d16e5542e99212a3581e44e942104418811542ea4e89516f1421fc4c4811925288326c4c49a8da0690ba9a84594a5a44a87f102564439192ec2655d09529a4f48c931272668166ab91725e53c9582093626a5094a1344186d2ba555650a531221c4b83703094a2884dade4ac4f84d0fe1acc084a93a334418ca2560ec2d9890795a4ac8a5a72256b58630790fe1842491913a1ac9b1592ecb5)
(k 8 26 0x9aaaa564b2976192429310bb4242ec4281dcc925e14431aa259c98959212142b289711e1e4a5132132598cd15514a14a978508a99165444ad6f14b4ecb5897a9e1466b84b52b4fc10a2744c94a2562aaae166919194f410e5d8baa6a1b43c9651320d44d06d1761c972123116564848d726255c9786d13a554bb1324641b48524c424418229652e4294591192cc6509e9764a826c4e9722943c8992d4069274318970a653c4c8592121e42f8cd4f43b8a509d23c5984c90635c4996724e2547f0ba8832e45a85713a40810a64a7a2745444f08348cc593133649c9d93f09e9262d49fa724d44d59907f35c53c5293512a5b4534a794220484976093265851391211554f4930991fc3193f26a4bc4383916b1ac9d8ee16620cc587f16b1ac1fcd713b5f4b499b60c4e43249a9764bc3251710e60c3f8a61350832e49d1ae13a3f8811951f)))
(br 92
(br 89
(k 8 24 0xb134252845b161acba9552e225c328b510a20c2441ad2b060c3d2b69592e4bc2647b23e1063f86f08b2942448f12b26c194664671361bc5946d32e25c8f97d25e1fc9085d16a9c98a09d8632944291727a5d4368c52faa9865139256314970b15545c49b04d89112e45d2b66432e52b166c8cc93f272135364629172eabea6622e54c9f89592e48c5a92d12b4bc9f1532fa0620de368fe4d45889f8b8a56998262b8891a7a9583fa9e35e4d8971352c59923e0ce1fc910515544b40da288994ac8b94b09b2a6aa85bb1614f48c8b88ba7a52c5956c9d16508531653cca97536413a13a3e8620de27c4527216c664970811740b64090a628958fe1025a840aba2c519042856cb10fe274a52329597d26a554cb89f16ab084b44b45d364d7)
(br 139
(br 79
(k 6 20 0x8b13a4acb78458da629612ba045ae24bc508d64cc2745730a1425d95d08b1fd3d05d27a84884a4227e6644095725e48cae88b294314971652d42ed2d0b51e459495961176554459992ba4fd35)
(k 8 33 0x9b1092ec01662a562946c86286ca6a5886ba7e17d3142292f0f25855507b1021f46b8ad92d05608f2fe9e9b5352644c699d30649c96ae62aebc822a7627a6b96715b52cc50d75740aa9e8239365849caaa06d1394ac49c3331454ca593f48c56d615942ec26d2b1ae1ac4f4452c225c850a588a9a84d8c55f408513a5649392d1a44087d314b08972ba2c519041a6a5f84d43e94a3144d4b112e5f4d90429b21369a8f245819d3927a1b29a9972b6324b793330a35c4b89b1710b229a4f44e88a246bc92d32e4cc9797d0da5bcc52ba32854d3d0418d732a2c490916c593f2de59cad89fa6a4cc978b7a7665c52a3e045a7a1165888f2942685d936142aa8390d72466c8589972fa5942c49b244324958590f612c428959b24b85d84294215c4085b9b2418589320fe328ee0993145085948f8ee314478871225d87913a26cb5))
(k 8 28 0x875c455c5f430a919312b2cb8d62565cd6f1774cc4181dad61fc25895aa6256a792d3144d89593349c55448c56d2b2d65dc20ca6b0662961060cb705e2fc518d7296289613643f895aa62a610eb2977246564bca4e17d2762852b0fe54cce96111e5e49e96753c8b14f24e60c919761855541acd5983314b104c4c58832ce3648b27a1b4a793f2de65c328b54ac438991024cc7714f1b2144b886c8d665c3f94d1765bc5a89926649d5d14b1332ce4fc9693e9a8338408a50b4204770fe564204d70d72d4ae9392fa4d442955040aae5d8534c50fc56da101f98ac6979062a7e53c968bf4f422c6d13b03f3149f0b118a93822c3684890265cc51394d48748406b60cc52d64c413a4faee12e9995d02993e9a8359672c43144849f93110a489021061a6459ae11e27c7f06b36427d270ee31825c59cab8d73152b1514d4ae8ac95d4cd2f0a527229a5883ba7621cbc99717e4f51f)))
(br 78
(br 139
(br 190
(k 7 28 0xbb056d4108a8c98a2343895333a5849a85ed5b324428b52de122b284c9025a45a44094229a3c8315395b456d5513318aca82cd332aa2045a89b2de14cb08bb1195955915b4243144a8489666c82b28c8652de54cba85fae6132958c90da629812e2256464bca9a5a427d611672c29a84d5416f449d550bf32c55539025282b689c96a8082c8214bf22d1f)
(k 8 23 0x16d4ac9c93f29a4f4c984aae627a2965d89ea564b4b493e2ceaa8d48b9a7abc85c4aca7a26c2491e1574ac5a88d2ca4fc9690914a264aa8670ca3245f0950814d4a10b8a7a2d2ad84ad753645548d0c926c56dd50a518a388849425e46e4369752024e5ad04da7a428315712de2544f5011944f4a6b2e12a33e6cb4a2d25a81b4911023656554c5e4388598911648097e049916364116599223245d8b1142a989f90225a998504c54045a9356648c8648b70b39970fc4793e2d422cb1166464b490917708b4d4599b203f1b25885895e23c598da212324a10aca664081f84a935192cb955126204bb17126a2ec848c911e2848c955235610a9ae22ecb488117e20c9a8c92024e51f))
(br 149
(k 8 31 0x9f0691361ec4295517e2457d2c26483d92a2d222cb09510ce5081a5011b4315651654240d2a982d27e9e8648721362284f8bf23425c7104aa023c8a994a0a511a2d4254a68b28090932259402d1a5692843c90213e15e808bf1462945d82ec8714a2b89eb060b433ade29e40421c910971fc938c6097534c1a6609a9924593f2a22d4aa85f53516a62c5289aa029c9330f2464b29622b654cab84bade664c587f32e1629793324e6c86482c98a56c8c85f96e59c9984f99940421ca894d2ae424a996f27a554951711e43884a94218a284811b22884f85188091660c419332ca2d57d06b5bc2f85b9021f4369321532765f5572ce31433862a7e4f48482b96136454cbe92e1b2318ada5e29a4cd2715b0c5244938b5264b3)
(k 8 25 0x15c912aa25c4190912614c9e853cbea724cc5886d12a1b2808aa93617e48848a321062456106b1532449f08f9335344ca4e13e5c49c9331623389c8b71624044d8672325849989f92249d992cc1ac8713d5bc55c97869232648bb1010d4ace56c229512aa352979714e4508808f225e5984b03519c4689794a2724c88090212a25e4c96720c555690a6a4e5d8c916b1962729d8a6a4e54c5d92f1025a49f13f1012661b2349751424fca89695f4a98a510229a488a790e12c2cc831763244c93d47d35)))
(br 71
(br 176
(k 7 19 0x18c244b313e484938a69623242e2ab97612a1929096527a4fc5090e2663245d8d96442cd0106c91621425caf1662ec4a9551221b2ae8468c91e425d7725a0ee2cc4993d1b25f85da4627a5a8a093b15e4fc968d72e23646488d10a255190d942517)
(br 140
(k 1 0 0x0)
(br 95
(k 6 17 0x3d8528990f22bc518834d41013148b19a0f25a8a517d0591224596210e2cc8304984c9b21bc468b10c6598962a208a6293622e22ccb14623e90aa619c6b82c44c93522cc9)
(k 8 25 0x14f0f64b4aa93f12152c4f46b2e60a2ab86c9964a8831921211dcbb14f2f69184b5572121e4988631321acb38a7a662ee9f90127c484ab9352024d84ec65a7e364d70588ce1644285a87f0f63645089b244528c5155204296809555d48492d1ae14a648848ab9365d84d8da2661225d90127c5ecaf1730bb4f46289f0ca9185a8bb1022e63289f20d171390b10c549c0acd908325c2194b1365989311f21c4ec9e9761392c4244c511f2ed210971661669389b2964c49ea0227a404405711764ed570c53241dc61451957254d704998a4fc4d4bb27c05f614aa91f2d25049392d18556c4f4c91325894b2ca1424288f8bb2d42449f04a8b11225c45986d2969e98a18913e134c51222d4ae8590fe254598ca1764089391f1266c83149726c26d0145d53))))
(k 8 30 0x2ae9da5a52c5aa022ae6288d282202ac8910a094a3343888512235c14a8bac221c21c9398a126b78a9a9e234d912b12b5049d8a113e5352314f4bc09145c5aaea614288a124e53ca6a660f212b4cd614fc56c6154d1b2be8ba9592b65955d14d282332245012b24fc9789f2ba4c8ad85525e1e4ac89f2de2c8968bb42445d1f13b0d63146b8870c625aa690906ca569f9672ee164a084f8b34bc6151f13f16259ca092d56499aa21660b554d2b0b2424ba9334c41015944049d94d654575512d42c53f11a364b8a32122133584628910b258a4225656cb789f2ba4c48091f29a30642551153485550b08b0a766c8989322c24c5010b521c5d8b89011262845d8b51a45a54d24227c5049f89f29a5545a8a145d35))))))
(br 100
(br 101
(br 134
(k 6 18 0x47c93a2e26e999532bc4897709a184498a32ca2a6266a582aa6a58c359652e64dcc39762a66c96b2462d20ae45ca50af5043591f08b24c4cd2106d4e4624b997626cc5)
(br 104
(k 6 14 0x12627a5088724e22c9c88d23e2c413314c8f9532749e86926e9a84e93d48c4dd850572242ca464af2121a4c292312623465)
(br 79
(k 7 19 0x13d26a22e0da14cc52ce4ecaa81ad330fa544aa9272ce2841383d4d44cc8f6cc3321229a8bb11aa8b3a15f5942ca3233a294aa9334840652bc8b97d14224445897314a99ae09d15e25d6f2c222c498a10cfa2e5d8b3afab88b892b24e24e2989709724e578b793f0f224e578b12a68b82723235d01)
(k 8 32 0x8b854ca695514247c9396745cb790126626c9d93f08b18c4889d2bcbb89091a15e4b88f8f622e4380fd2124cb286c89d2ca544a79534d44ccc191f0f626c4997e26e2f22948096d242534aa852a7a54c08d8509d47c99a2e1222422744697d2de54c43a6a24c8f03b89114b4dd351d4b289088f0e6629192c448c2949a9012ce554a694b45cb284e90e22e5f9972664852b12128c26e9583f0d623cbc9651b24048f893062a7a14b4f490aea5a45e4b107d294be824ade284aa895a0213a8f849a668b89a89d2424cc9ba4e5d8274624535410d954c448c52bca5a2e1ec0a53145f9169083b9360f63683594659465))))
(br 93
(br 108
(k 6 18 0x26c22e9b886a5a52c9c89ba7610e4357128221a48896a6a4648f91610e1a42c98b23e2142b86f24645cc715323c2249a846a1a2943d8912be5183984787d45cb10a98912824649e8771625792b11a23c9a84910a31c6d)
(br 185
(k 8 27 0x14a3149996510a5e48c87d0d660c2b8930731370b4429532dc1f92f23e26abb84d47726e6883454d26ecb868b0e01696ea686893eab84f91e13e938a98544552dc4f9270d64bc24d1f10a23cb298e16e2b691a1a16e26e09d4d4b727c8f8458ae23c54cb09752c68684d537594434c509f2142be1ac9f2de0ccc791f3064bd9713521a4243486e21a3381550d24c27c8686710a9189b90d61c4b44b4545334d48f92310abb84589310a2952109f49c2749c8a525e4ec2dd1f31c4ec9789321249c5b95730a2245c9a22883b84e96e2245884198e23c48c8b1462440fc4587d24c2dc9383f2664d8c50330f65285d55313a20c629332be28c4789118e294198de21a2a69a9413061a29593d0e631c84a5e2ea13d5d4d114a2e2aa8c52669d8244969710be868b1093344638671b475)
(br 196
(k 8 21 0x5283f02907d4ac592ca5540a46d08711e20c4989b1123a85086394a9a84483ea6a0da5081f94a31c9f0b4a7228266ca9ab62e43e92724614a969651174dcb088faaa0fa295354340a122c5797556c5d422cc52c22c452a7a4dc54d1f48415e136148ea6885787707e5448f9612aa0749a8b914a4884243e81d4ac2289ea2e2442b83787b1225c88f08f4646654118518e47cb4927256654a59412a64dc52a42344850458c716e8b85b9361124f831c754d421c428c50f6478ba93710a28c4f8c5484214d113506d3150d1ac059554cc8752b69586d0c2ab64dd0d15545c4e51f0b725e21a8089126e47c56d1727652c31d5115115166c9f4d447c45d55214294868a110a2e48b89123e628ba93934455)
(br 207
(k 8 24 0x29a9a89d8bca6a2c64483eaae116aa8a11a22668089e8ee2be39848a3e8b9650910ae4288f11731c2c422e3e93a0764285b916096488a311e3a8b282742c86a3449093e0942e84f8b71143a818a1a1c4518671420ea3b8c713523c1d4891443444789110a4847b12310d4e4a88bba3e53c9388b94b4cc23e63a7606f45c5fa6a13a424429a231e3456518b112af85f96218e13a6890d4bc1169e90d29e594ad9511465c84ec6f4ac2747b0b90b91dc2e49a8d61cc52d0d1364f87e54c2746649c8b90a14d4aa836a6e8b8a6aa65444bc54d172764e4c184faa248caaa560ee2aa4d501272256a892330a1f84d48b29e52c4484ea664e45c9512de1685f89347c1dc9994f2aa314a98732a23a8a59712ea47c9a92733a58ca795325e2669b89ab0e48d0d0a113624e9a897a1a5bc2091f13e2023698e0a0a461bd0d17e2e43d95f276ad85053529655c5053934455)
(br 79
(k 7 22 0x1642a213a2348b8aa21c2743f4d4164c5135614544488870ee52889059215b508a202368359412ae5a48496d2725341498b07e5d45c9a21514dd2106b26a63812262b6a5a4b19612a62949182aaaa8689a89aabe25691aca03998a25a7a1cb3144692118e4648f)
(k 8 22 0x8b82954125a8693b23e30e5bca595f0774053510d6148c852d5b26ab882953518a2a6b8a7217545d3313b256b089c9352022c2959334dc5543eaa203345c4e49a8d2544979330ec5349a87b2be294a59332a248cb90aaa5665cba8412e20eec283b94a0eeb088518a29a2f88697e464a88ae28249c8c92b2c2424969232760ba2562caa26384e9390b252ca098b1392848f9092ae5b4ba9a22c213a2453530a60c2349b1462bc5dc8b15548c4ad751355949089788d2965d4ab9a22965dcab92125657ccc9652eaa084d8a115e34822e9a8aa544909572ca48cb104893b11eba99513b31c12d35137594435b3256062165830d12c43455f0b122c45c6389b1222c4b286611e345231d4274274d110a28c4888f1ec2ea4e90d14d21a5a49c9412f24f4639652a22b68fa6a26a31d2f1352ca464c192f2a257ca6a6e2ca4bc4bd17276ab8b28afac29184893b6146144e89b215cb12326e4349587b3146b))))))
(br 81
(br 104
(k 5 13 0xb908913b10e328af47c4d50d1092dc1956d2ea4045089a8b91542e4b1)
(br 157
(k 7 23 0x1731331ac80a7e4f49192b12654c35c5bab631c4ac63a5e0b12464b4c39410f6464978432da53cb99532bea887731a59ca5a6e13335c9e8c726a10e5783149f4dc27d6d5bc8f84f8b711e59cc89612b61dc5089b10e31c256588c52ea21cb90c725c314730b14cd21)
(k 8 32 0x4dd230a509929a4fc4fc4dca688510e54d9757c0aa2cafa2de3692324e26e9998a3340da5c8852a61ccb704b88516f2244ca5654c43af62e2a582e435c891334dcc52d6675210c522c1556126a4f87501354ccb92dea888527c2a8890488d65bc2f98a21c588bf1362849d0b713a21d5b0a993e14a9797727e56d010b736414d4dc289012661ec9f2d656c9797126a2fc5089d24c57c27d2323c8f89785780e93e4fcc50c654c1b4872aa2e28f85b06b52c3a8ad92626c47c8b0af126484aa8770c556d2312d2a68085c92e0ee54cd909d18a2669588723e0aa3d94b13613a458154893643282a8f226456c8f93f26a4bc2d13e18a59499972302535010d93341548d2dc4bcb587329a274a088b18a2341322bc9f8790e62444e8ee3642d941256a99231365fa1a09d2e42d89b0de1b2359012de23e9789797e14235c3988725e2949316f27cc7)))
(br 73
(br 71
(k 2 2 0x6c90d)
(br 99
(k 6 23 0x27a2aa8f88f9425bc2dd652a214a9685b88910a5acd91514846b842a3216e9184357b15566cb796527a344428570da164c59192d620c6b8a112e47c2da5e16e4589f)
(br 134
(k 8 24 0xa092f2661ec890d110122c56cd91d41e53513e578358a09161ec2f93207d2bc9d022d5b09f1c453d2d17e5798a33466cbd93652c4d4117404af26a2744388f92d26a48c908fa458359a2112418458ee0ea22c9917b1124d47b1770f645c31a6627c0ea3e91f52c5946c88315e18c4489913e4d81ae3587310e52c8b17e17c418458970be194a78511b44c87b1366289a99a5b822c4688317e48cb094d13e484aa89d0be18c8f89b2bc91035cc5202458632964bc6687126620c3b89b04b2fca509d13e1dc4894209f2956b)
(k 8 32 0x1ae1a25780d64f96b22e4044898a2344fcb12aa5943d94b06b4cca98998a60d62f89904526c26d351420550a64f94a18a4bcb58af2aa1ec998a51ae4b854caf47c5940a52021f4aaa2e458cd2ca5449095e1c4a59330964d450860c8f88d35666cb29512664bca995e6b860ca698a47c9a90126617c258a11325b87b15c214329a29b854445cc51174ccb293f25e4d5372b647d6f05b8970f652c2c85723e34445a6e3b80771f44f94111a8b87b0e626a4cc3d95b2fa2c49e91f1ac848ad9425b8d10d12763148f97d26e0fa2c88b8aa12ea989da7e578578be27e45c8305c5350ea2bc5088310a3151726c18a4f94a4e8448c498a20c4696f2c216ca586b0ea1cc428b126a6c835c4e8428b70fa314a891f1352423288ba469b84eae226ea58908b156c45c6c9652a2b08c587e26a404a891f5f41949922c274329a25bc2b85b136294bf))))
(k 8 26 0x22e0aa314434890c5244194852e62940d93e21c5f9831732dc116938b990d29610e20c478258de2fc1790105ba1a9a9168b845aee0de4d43b82f5ac22d9f1733369d858a5e1ed5b12115b2423143e88623c379970b7434b787b25e4b804354c9796e868632766c828255c328630a14ec5292b24223d831722189f31c19113e8b98a4d457809f2bd0d45d011575441129b8b910e3152f11e0850a09a145c8b2dcb79650f621ca88b127426a544458871324fad61576ac8484b2721bc3d96f27e1dc5c8652b6484b3847ae22029a84789e0b9314b38c62753b03129d8332dca09166c84e90109a88d2dca69412764f45096f5d49088513e638d621a21ab289930a2242657527631c4f8852ce13a508b93443362dca093a0d23443d88f2de2e69797719a2442dcb90b74ed3513e6142444798a484344850751a25ad65062a1a584508750f21cc4789713a4483e89a93e344b29620ea6c8a50b72fd33)))))
(br 91
(br 93
(br 99
(k 7 21 0xd213d1a47315116a2729e84910a528d130221a2542894d1540aaa893533245c812622720824488d14624c4a93b47c4595919b12a27a45ccd94a2fa4f48b98a18aaa9311831174f4cc9315e44c441a9a0d6b28529022e66892723e8482943493506222c8488d4e57108f9a2438628950a1112528d10512d5010c51011a5190c503489307e434c510e2149b0ee20c8b88d26a344d90409421548f95911f27a8493521a2949d)
(br 78
(k 6 25 0x1552a24ac3789f30e4f41cd0110a21c5d51908756c2846914a02990d20501314434470be13ea988093613b22e809772a65942888d22c22e53c8f9025448693d0ea17c3b9652aa5e41c9395c43688c92a2c29a909)
(br 134
(k 7 24 0x112112508b504494a4bc4395934c284d10590689394bcc094d2425443447b224ac8450ae2665444294f08e54c5a8771364f88d1461246b887116254750d114635c5dd4d2e2124285170a16644989c9362eabc86893e10a4586d12a112628a21429184d9332564c4b88a332a45cd9)
(k 8 29 0x20407d204419411364c422cc5294be9b215c9a8931353442f86b04e4449a2a99312aa2949a94226a5182048b8892462342393554c5893e0b08891424091f0d66893527222e4d8a52a25a8589011424cca89192124d45292a212294469711622052105749989345c5452123e4bc8c9311164d48115e424d712b2424cc809352126981f4b50731210731f43088d0b21b44f9122bc249552a6508851162562b88f926232518508812544accc8d107547c5189542415f28434902234499652665649c9190b21b45788b35c22e2045324235c3b895202528399361a613d34d171ac4ac9c9592324842a25098523e45d093149883a8c50661acaa8a30b10a5205173641ec4c4d94d537))))
(br 105
(k 8 25 0x27a0b22e44e9212662669aa72166369610774346888113713316408b26acc8632fa5c8b508b85948c999354dcb103a9ab0d21b419d3311658ac203b93a9998f10e1fc9088b1335444b0cba7a162ada5e0962e4d11392ca8689ea769581195452b0da18c2753313207b2744b2765890d1164f8c29553061623595b2fa5740a53125d4b288d09a465511164244c92f4ac2a87b0b945c3290216a6890d2244dc13abe8909514dc3f94d05a8cec588ba969c8beae203aaaa4d42846714a9ca1a0755f53b1028f850862c8b93311a66cad92f1024ec3b95515e448b31425c9ae1172e44087516a1ec9a90611216a2d24e49a942272348a3434284b31621694acaa93515545caca6e2b24e43c86531e28c8b0b13342d45891f27a4d4ad9392ee68895a320631ccad99b2ee2bc4387d2644b4a895d27e56c999354ec464c296519a19421a4e96a2765193558501)
(br 89
(br 108
(br 82
(k 7 22 0x7f0432961f45a51f2c248c62821a2e2a630820d532021f47f0d7102bb83f86550415c750472c48b11f29e4e435d170fe1cc998770c61d47b1312965049787b0fe4ac3090a08122c991390b8967296458850ee28d2b31c4bc3b93d10a22c218164b956c8f87f0c74043d85ca6a2b6a58458ea4e84d4408ae10c6b8458b20964286ba3e1329c83b26652d3706f10110c9b)
(br 98
(k 7 23 0x731724c4338a23349e8c712e958399321324bc9ea6e2628689304ac7354c669312aa434aca021324d8398c207d2e4ac8931b42a24090a10abe82b92f10a2fc36880aee1ec2c8cd0fa4647508c95b29e4097d0ca1848b9532124c44184e8b2a082287d2464ecbe9192821649787f0f60e43689d0735c539)
(k 8 34 0x4344e89589593a31c3586d282344450c74242c84ac4c88a22c9d86b18e1fc7315320c256868bf0b2a561f4a99414dc3793b35c3084349a97f27a53cd699b24655cc49412a658441a5625c1ccd1072164264510fe31ca589315c1643441f415c8b35c4289b13a31c991940771ac35d2b15726c9686d13a194849322a23e91926a408146959021f419497123274b90398ea1b4498650b931c688831ae17c2104c8790fe25c68a5652c2c886906404b08c70812e43309d13612c808d710624c3a8f61354ac3d8d12da28c499852b24ec3683f97258813a5c87537a5556521a1729a83d89326c35da910d5b41146107d3444dc9a87d2c42e53b2b24c5390204a987f25e9aa5658c5f9711ae1444d8418fa0caba88520224ccd)))
(br 107
(k 3 5 0x2943d87313d28501)
(br 98
(k 8 29 0x13b13656cb687b09a434a98392562561641f89f0ae2622289b90d2a61242f87d0ea4084d98e13e4a8429060ea0d620c73136214bb86522c2144d08092b1f497039b3e2943d2640fa4c815159cb294b2b6b8a321341fc4c86d614868971ac4588506693e264811892942052109f4c456d590852ca1144e86d29a4c4bc9212b6aa91f0214830fcb292f2621b53d0511ec4cc9b2e425c1ccb90be1944a89b19a0ea54c1895b0d64044d8951163e87f2421b43da7209b0ea1cc4648112e20c9909a3349087b0fa3080f4809324983687b1025543089f08b28c1ac7f05291626c7d08b2640fc3f92a08b1f43f8950f64c42305724cb1)
(k 8 30 0x408458a34dc4b86b1365883ca6a20ccd13d1b4aa88512a0e65089d2b21942749593246426c9a8850ca294bf0cd0cd4049304e9624ec958652324047d06689b2ea1b48f84094a24c4a89d54c428830ca4644c8a156c13a958c727a624b697126220c8c9552b20e5610a50fa564408bda3e2a26689f4341624dcbf10228486a661370fe4b4309614049986b30a2729a8409264c4264a99852c23e89c87b47c2da565014342c4350755d4404c711f0fa508468ca6888f8d14240da958c71362844c8a5067274ba88512b5541e86693e20cb9))))
(br 81
(br 149
(k 8 36 0x35c4f80a63e9670de49c2c8972e49b8751624d4868a891235cb088d1b2246408a88f63583db1e2ca35d530b10d69083146b4f44349514d22c4f44f46b3445f8358d14044389b825c9e932628a89b21b2b384094d5944398f04dd85314509b70ee3645f92107b61c408a5935282264c69c326e6dc468a131e5cd0d12a344364d757c132628d921a27436458a7a978b294f08b61cb094b14f6ac4a8a11a22046bae20a14dc5f97140443480a4e3f86bcaa8a12722e4b896729abd8951a264cae93f1675853b0668a143422c689396648c88916a314be86d13a18a224950991dc344b10cd21ab084e97e21a1b44a9ae4f4434aa95314253c9384598a4bcb38d72e55b11918a4345288d07f144508470572641ccd90d120c3b89511912a4e86c9ae13a5fa6606293d2a612d9715c039bf05e4bcb392726e26c438a8a76404c7)
(k 8 27 0x58caa9650f249c9795d27c6b0ee2043f91f2c24d45084f8459060d64e98e4342424fa6613e2c4d109f95514a1ac9988720cd906caaaad83d97e0b913a2949f2da574508730c531c25e6388d47c4187f2661ec4cd3517e266688a58d10c722cd9153242ad8265a72e2534a5a1a9c83645c97b31e66c9a8772624bc368979022344fc4ca3e5050d1425dc8c93d2761421025c93d21a9088492127cb084a90d4ccd70c512a18a6392113a2c46893601e50d54c3e9161a23d88692a14a5f83590d26c344978d73645089a96211a4e48c99a1166289383447b5ec54d3b27c22c9d09b31d01))
(br 73
(br 99
(k 7 23 0x3141b2264909310ee4f5374e42a91f13942426d710d902c19c87018a33a724d91f1cc1d48b14b0cc52c198b214f1170994b5372ba0d29f93109955c5dc1f0c54649b31621cc3a020a11d46288111a4046689925c0e645a4609926c28881153544c196512e57426cd90b21ac2b86911a22e8f98b246418bd88094225c9198b27652c668d111a2749f)
(k 8 26 0x19a116688d92aa04b93e47c3a90212cb188b0991dc9a8969352822849893d344344d90d90666b84b89f1ae9c8668c520d5309f2aa918399331a209b10268a024c49e83d8689168f859073284334d72aa13e202408951ae1024c8a13144043149f26a1dc334d7266284570d718a2048093f11a4d44b89b2aa2c4d94dc27c4084faaa5c48484b0ce15c4388f9062aa9093552c16a3989b31652c909550c52c42b9712c220c4c8951ae5f84488093218a0ca4c9360aa22cbf0809322d44b0d959410625a4d49b2ea334c58af404459a2116165264978853451f09c8688a25a9652a247c3485911652cb88d918a3d84c85ec629166c81b4992c2ad895095334d705f9b2aa86693e2343144f89b2850d0ba8c52aa1ec2b80927a59433868c9f8810a619c429b21f46923e458868d62bc4d8434c50ea12c990c2424b18b10f22544e4a10da27c9d))
(br 153
(k 7 22 0x9b8cd11920427cb910613297886ab6272a595d0b94843c84089f99a58935256162b085dc4c9594049c8bba6e21a418bba3252c978b9344232688c2079434bf080a1a204b08409624484349598a1e43b8a126a4e855c4d539434959b213e5853b)
(br 173
(k 7 22 0x2389a8809065349ca1a1944a8435015845288caa24f4294b909a9725894b1352a23657d12f2eeb18a1083554404509632aa4483393a2a619c204751534041cc6d29611720245b225dc19a3a8952ae21cd7880aa6106458970d629ebb94b22e8698a2022e46c8992c2344bf)
(br 95
(k 4 8 0x8688929e465011b25446ad2f)
(br 178
(k 7 24 0x2aa5744dc8090d1324acae95725e1bc4b93509b98e6c8b5135344674cd1011174acb109f2e2554ae93516234495a96202b081d52b2746b15520c45c49d9d54c5ec9588311654ca5aa20633064d46b29625ebb9192ba54d3d)
(k 8 31 0xb90e63644090d0d927436468a5e2aacd84ecce8531429b92f2c24d43145c98e256464d91715cc86aa212e2b29b88b1a218e4dd1725655c4dc4b0de26e9d820ac28081028695966c9c86d11222c2844bc1cc408a12e653ca99712ba0d64b88566c254834044698e1329a9211174ac25655c9fa02484b0a760d63c890a122425889d9352566683587d344314b904bc972ee06c8689931c10cb0897aaa4acac9572762c5370de2026884653b22c1a280aa62e2419b20c71d45c8b119a3642aebda721bc809531063453d60c2e625e808b924e58c59c66d1729a55c46a6e3589f0f61b2a99770de20dbf09092f544a795327a20c58d012ae1534fd173764ad9709f0bb93e4d490971544958bbaaa45d4b))))))))))
(br 139
(br 155
(br 128
(k 6 18 0xb34e475344af94d13a23c2c8551596142045faaa4cc6ac459730d62049f89b0fa4a85994a1362fc34d4d119204c51391a6204a0ac607d52d35)
(br 108
(k 5 14 0x3593b2c24ab0a1649f92b2ca12a3a8b2a9646427aa5a6a1764e541)
(br 154
(k 4 12 0x5e4554b91766dcbf83c94b484cd9992d250496963)
(br 143
(k 7 20 0x15552c9996302955922c1cd550d32e4164af13a116cc96316a1dc18a36aca3346884b89315e164254b35342da5f8d32ed390658b49165ccb19654e44a8674fc2ed5317b276334a593315e32c2cc8f17658c4c9990da274b289097220491)
(k 8 29 0x4b4b689135661ca58410570ee1bc3d859126578971360735546d0fe0aa698a114b6544c82b93e12a599990a11661765f94a0da5549d0bb14a26c5997209c92627c571962fc5dc9b09323c1acb302cc57b0e2fca68ae26caf96f12a32cc993f0fcc514d2de272b695f1814b4b09414ac28466422cb913614a4085f0ea184478409192962643f9226282044f94b31452c6d08126cb189108b1366583a8f6698bb17eb2832c508c50f261ca59991a69e87713a204b505949f9b33025dd5335a0b2c28b54e413916a594bcb0a9e875296a69412be5a4b18813341ac2bc352b9b329c8529a616a4b85d8d32045c8b28b53344b4c5062a9a1b4b388112a272b2afe2c29f82ed6519a25496ac69989988c85989c9a632c5d8811d42993f0b30e69eaca0fac28551852542cd950b22e4d1)))))
(br 92
(k 7 27 0x13934cab9590aa5fcb195d0b34cca983fb162ec4fd610c55bc8f88f0bb0f647c2b8b30fe3b95b14b36407e2342e87d2cc2984ccd32843191f07911a2749f8632662047712b25c4794a165316584d321c4fc534b79a662ca999a27a314d388f136242a99612b6aa827aaa92d07a4bc8c92311e56c628d9154af08f81bc555548b1b24cc2ed932fc19c5d9a213d07f07f2449b25625c478af314398a59165749a9611763449f)
(br 102
(k 5 12 0x9799d2b62de3324f9632b64788123e12f11e61d3929614aa6881232809411012de628d3)
(br 169
(k 7 28 0x13d0692ec3a87f1024bc4e49d2561648f88f8f2264b48614bb2824ac5948136430a5dab6090969554450f22445299730a24c6c92f0be0be4e4952565f84e963272364d109d18a4ac47ccb0c5205010bf92d2ec938790fe4bca689d2de594ce94127e17e3a93b13b27a6584c91e0fa255010d91764ecd108f2d4b38a123e282b182542aa7a4bc939632de5a4274af93d2c68086d1025942bd1f16a265550b327c73)
(k 8 28 0x26c752d2b28550d11e463c6913b4643685912623c47c952742ec6890227a48827268af2634c48812d25b4ac96509d2d50130a26aaa8a52ba136628272999795cc479892ba57c448812d24844e52d07a11e8c850a46102c284648f2d4628498bb27657cb399b15e4a84e8955544e4224c291e8f89ea5665849ab613d23c9a8752566c81a47512a0bb2bcd905534426a5d89713659c4f87909152c9098529a4fc808a12042eca594d2b2b18ac9a61b24042093529ab480fa59c3a89715e26c695649a92b14223c8093d2d41025a95b2f24f4890c29026d44a93512e5749584088f364509692b652804e9e9125a5551bd33258cb4847aba1969f9a52464ecc286ca5a2baad94d465610aeaaa464c28a51331f4b29351a21e49588c966364bf)))))
(br 145
(k 8 29 0xd92cc9c959172314535550a6966d38629321424389e97727d533064ec1222744087532c5a8b919a2fc6994115f59458da71b266c8f9831375ecc383aaae1664c8d109f52c27d3b0d327665c4989521c60c4fa4e9f8528448e61225c99716a55c4785c98a13b5bd392b21764085a85caaa54d510a8972a698715349d211572aa594a68c503b90e2ecb90c527c544630359724c8b285d8f66c8a09390a31a632c5987517d6245cc990b9485511552de61452939365370d110e2cc5f8628b29851374e4448991723349686595e2fd512424fcae8ae56d830544d92724643a996264cb8d30d63346889b96a1a65c84394d2765d95b19c32c5546296115c3b8bf0a3364ae85d972344988294671725992d4f52b)
(br 151
(k 8 26 0x4d9350da55c4a8ab9024b49f2a647d372ba2de3b86697249c2e4698ae60c6c86c8c1a565f826e3d92a5d86c8a31724e8c28398792fc3684a98a0ae3383790212754c3797617e4c83d99911a1e4488bb1b25c85f93a172698264988a5172959392b2404aa92d2ce49cb18632762749993e17e49d5d0b912b18c34c7519a1724885ca6617e254990cd27c8083a9769a9660b34dc2ccbb18a5749313507518a24c808910ee2fc9398b2cc668b79332024f43a8630ee49c4995327d3f05d9190c64fc4d93a204518b91b234c8709685aaca6549d06b2cc5d84e56d0d2334988b54ac256b28d32764c45189325a15457081614ae84e953262574668d32569a86993d12b57c4c92d2e4d1)
(br 157
(k 8 26 0x57a020b554c4e97628cd10ce2944b96719a16a6988f34a2cc24cc501ca722ec5995f4d42cd5505daae60c4c8cd18a464a09214dc13a9c8b31b24dc8c92219627434d5723260c9f9670d608caae69ac225c6293d4ac2724d4629a623cb391f1b25c84accb23e52c5a95f2b64e4b79331b2272b395d11f21c4dccd12b19a9086295555c28c9a97225c0dec191f12657854c950cb4ac598b92ae5d82e52134c4b44e53540416a808d924214c999870772ec29e9aa72076ab89ba3210e25c3485d8e64a9a23d89b82d4628cb34e4fc98a565856f2b24e4ae88f2a624c405770cb0d622d671512ec1ac8c9662a29a8629394cc09518a9b98916a4d46748f5443b88712e634bb8cd2ce1a49ca420d624c998a131a2d49889ba326889995726e554968b32ce5c8624958bb1a64cc4e95d6cc8c9594f49f)
(k 8 31 0xd14b41dcaaa424d42398709088129e498509a22968f8c51723648712113e2045c88f12a26c4892e2deb3865827d01122a68d91769b8b3880a9a9882949893d2424d4bc95b23ea68b91b2598668cb15710e2ccc515e2ed2b04498a0ae21ccb2b222c4d8a695e2ec688ea0fe405271011661164489580b25dd372aa574b399625a4786b0e655d5116a1372244798a24e348dd9652624f4b395d13a5851903352b28cb904ad3d3144accd24e5756b07b18a23c9a95d2425645c96b4cc2545a9353442e4628aba7a344575332b2a581669589110e0feb395d24223ca999618cabafe2ca2949a89516a26e6296f4042048c8658ae2e4ab9160c632ca5877091274ab8cd08b1a44fd1911e49899959232484a883da6e4d45c97626a2423d89a83493a574c496932c2cd2b0e622c5d821c81224d327c344d957c34426e358b329654c5c86913d18a4d93e22c1a23992a16647834c9f21c99)))))))))
(br 143
(br 97
(br 149
(br 99
(br 128
(k 6 14 0x14b08b1663087f17620c3589890e25e29250a2a0f251865127139534a38bea922a6a88238b753c2a84ea3229a4b84093152c9507913259493939292464a883c99a25c2ac5d302294b5)
(br 108
(k 7 24 0xb21174f4ba9ae52ca89a916e2745442894d2765982b9752e49380b24aaae5744e93b24e4340955114d52c1dada12a3584e8b325e1944c8775a445c4c8e218516630a6b94a9c8529234a416e2129eb0a58ca591713a5d4388bb172418276b7b2a27ab894b2a651cb694d1329889c8b9ac653c58d0d24e9a827495464156b78b717210a2884ab362cd550b717225515)
(k 8 28 0x358811320da194b90832ac5a86484e9421cc3f8810b509d284512e61064c93b034942558359461428a84e92e16e2ec274a129e4ec9087613a192418a6b788a86910a1323f85d102b6850883086ac65542a93516a4e89ea2a25d170bb0a221c7719a10693848c9d2ea2843fa120fe2425c8b566c25c258991171fc298ab3365283f8132b193b27441a2e4d4b393d336484668b522a59810a5d9562342848127e13a5b8a48aa25c144b310966c5a8cd14a1dc3c91907a1fc9509708110a2943b88b0fe21cbb1462cc289ae04199222c43834a425d4aa84aa12464bb3022d42b87908526420c4299a1420cc5194a083264508baa9e4ec84a460a12acb38771462d4c087919a3589727e2cd85)))
(br 134
(br 147
(k 7 22 0x2d22d6aa9cb2a66e460cd91814ccd393f2960452fc2648714a28c22da50bf6c42759b0a60fa5097d5345355d0876146645119a14d5a4ae93f2aa3353903489d10251c648a1172294b696530254c59d69296a697331451ca99762ea2845c8bb48466ca58458fa4844c820c872425083fb0a3345f4bf28e04e334d92ac53d01)
(br 182
(k 7 22 0x1832e62e6a88a513a5a4b79532460955d4b3a8e6548c8a6aca29a69c5f8ab3062d2ca8a52325945b89728ea58d48552d66e4c48d71423243644aa72aa862963362254a79392665ac6492308a464be995306594cd1852729486294b2aa294948851025d4b295328e35d2f10114aae89793911945c4a88b94a5ac9493328e5d45d4d72ec1844e4c529a54521)
(k 8 30 0xee5bca88974e4a395b2ca334554a8aba30eb49532462ec2aa334b4aa24045f97d3061a48c96f5d45744ea5e1290a35442a90e3246c9391665a44ba960d948c2555d30a56cc79b71ae59caa9392d24bca694715e5b81f52f14a6146299532e48c22e2545a98b18a2948089952cc283b14603e4e5835345cd650871012d4b288d14b26459ca312f294c2a520874bc1dd392aa48ca688b53c29a62965246274af14d1bc365751292ca3144a8912ea364c799a29ab5834a949652aaa58d954c48d5105549d0a6aaa8b9852fa9c8a8b4210e949651514046c96b19a5d4a9a6a0d90fec19aeb18a785b98720c6583708315cb582e48715e13cbf16635c334d91671ac3147712e51d3f09ca9e5cc8ba6618a54521)))
(br 89
(br 107
(k 5 16 0x8488b16e4cd5330e464949b24549097d16a234508254d91722fca5)
(br 148
(k 6 21 0xd91174bca51562343599b0528f22ac5786b2143b81e4a51fcc28b28d92fc52d010809325a8164bf31418a6c99a484294b11231172d4a11310b953c8493b14b54c970b113d1bd35)
(k 8 23 0x2dc5894d2924848b84c88b8b727452cb109e162628418b11fc2622b92211713aa5a0212f45caf10908624622c731dc16e9897e29a4cc59d63306378a58b7162312604bf95b2e6574aaa2e264b386f1174f490972a98a996753c9d858845814c7f1f46690930a3068087715e1cc274bf54cca880a76938939090b4a024242749917211658884aa21160deb39512aa4ecd954cab0a699a4c41287d30e4845f91914b554a793b25c1323989d898aa62665b83599a55d010939390fe314578cd16a989572a62884e8b52a22bc6697e10a25c2fc7f09d63cb192325e4ec57922292264770b72e42da4e8af38248cc094915622c9994b081334d38bf45c1ac2b87b0de1dc578731220a23f897276204ba85f95654c3c98514248466a12be82545f9315f43b9851b22ac4b8b124e1f53f)))
(br 74
(br 107
(k 5 20 0x8b2a25d4158450f22041cc4c88117cbe87710e1bc628458c525c3625597e2623587f16e1225a915)
(br 85
(k 8 24 0x2bc2a8a52da2ed170a1162a3807420942202464b49624fc8705891945c2f04190e5b48b9192ae294571010f42ec578cd14622c0e49d0e62949105213a8486689d0a528e8095524e2441395336449c5f43d88e2146687107a20ca988d2d208e6c96f0ae5448b90914a5f80ecaf0cd20c938809232fc9906b09c9621549189d1271cc459225a40484387a17ca982f1390ba54c4590618c148a51273642750928e378408938a897e204a38af14a18c8b9221bc589962de27497)
(k 8 22 0x6686296a28c5d8a68512e60e64b86f2960d222c524811766543c93a5082d2508be3883499648c2d432c9d244274bf06932a1020a22446917345cca8a4ada32a2aafa1146b0911fc0a324ea98c645c3585f17e2ec9d84e88326653cae8a327e4e49e93128e404489872aa579b22021171ccd917617c17d164d385f4e44e48b02c8c66c87b16f2ec4e46cb162768b8658a60fa0ec6b048a728093a588578489762c5190d9052906398398be4c81fc364612948a94f17e5f49186c9322bc5a89d1941dcc59571062eca3887073132578b703f19a264a115d0662dca394b10248c9ca2e2fd09)))
(br 69
(br 148
(k 8 23 0x5c8ca32c578a117620c6c9211621621dca392315d2caa5858ac62c68b83f99a2742650107d28c11c8b9962caa494a2ca2ce4e8d60a5a9a528aa29614a9d9314f413a5c8429062bc508bb2624ec908b10aa6557d0b11a959c5b9813221f49885b94651c5c8cb27a9a848c65316654c28af1561ac6c8b110a10e215092625f8a588513a8c8328a535c2925f86d07710e518bb0a32e4265830a12bc2dc970a32742fc4e9062e2528a391732c45c4190235c4fd3d13b484c5)
(br 169
(k 7 22 0x5242ac418bf2d69397122e51c2750912157458caea7a292328ae890a7649c848832ca51d730a498549cb997112e45d150b49aea882e8615094f46297118d58c2396555c0bf524c5172292aa96522abe8b1a462d649c8aa620ab55c1222bc9894f1065f8991463345d8a10ee32c9da4e1766b8588d929a525551635453508b96367c5c54d2a23345f8cfa4e2129093152c1066692106117c2acb12122e45d8a30cb1fc2845c8bb35c81)
(k 8 32 0xd23e880afa66c358451322144b87709d96203b962cd8855f4a493d29e45cb90d916219a9a8712ce25c3f90924ec288b97d20c127274ab9092a25b4a78b71ae63c3f8ab5f49e9172d26149f9a731629e8a97e2e6a385c89eac64e4ad9571515f45f90929e204a693148c8c813a264bf5f42385d0f228c2887d24669cc582c8a32ba5243c8d909d2a26487d2d28a89aa0220c6b83253529225c2b86d0be20cab1356144088a99a1dc578ca52c192134651510d61f42687122e17e5589e9062449d08d3344084ca021dc4f4d715e0da508a59763065882757d4d5650bf0b897e48c9d04d4d43b86d0ba1e45882648a88324e5f9210be63c3b8764ec408af0b128452c5fa2e22e5d8588bf6140e6325712ca49c8a86d2ba6144085d0f24848507f35d550a7a8e07d27a2f87730a8b83b15e07f544b70e6284308b19ae1625d89188e22eb490113a5283b8b10fa35c2e8cd0a528c2398520216e5f98a1422c4cb)))
(k 8 28 0x252214aa8b52922e45d8668b48b49231dcb99422442765092e252388b6b021761857d0ca2526c84393a12e3f83584b12225c5d8611b22c43f9561622924d47713a3682c45bac60d61dc7f0973644e9722769ea2e0b9294594284bb2042385313a84812f1fc50a523649e84d0ae184c086b22a296808ab16326a4e81649d27a25c5790e8b8cd20c2c42f8bb53c9883fa4e0772e4264528b52665d46988119a4ed1704b2dc158bb0972bc3682724252945c2e445c8112c3342b1221025d9422745198a1622aa4fcc52324046c89d32c2942d22ac9f8550964d4c185710e5085292e1fc3c86b14626481232364d714b1724cc588b514a334bf))))))
(br 145
(br 134
(k 6 24 0xbf0910ee65c2c84b2ca66c659792aab194f2d69f861c8ca7e648418f6122978d314b2ecc0897aee28ea88a8ada2ea33533)
(br 139
(k 8 28 0xb99bb356b19571562b2ad8cb12952ca38cd163062c914fc5cab21729c9334640558d318e9c9892f270d8b2a64fcb29932ea32d472de6ecbb8bb2969e89484ea7236465052c8b1392545cab25f814a45894afa12a294629322d5590f264c564b70cb5dc408ac972196dd95b33616e5d89eaea52c2fa1229cab22046595b33652cb2ada2857116327a2c6a589e97651d550a6a7a1dcbc95517e5c4658c511952cc914d17658cbe97305bae69c94b15928e4e4668b12964f4b6a320ca6386148b18e648a6ab62faaaa7629609d62c5dd292fc6595b1734ec324cd1765d509)
(k 8 28 0x564a78b595b1dca582d44e87b19a1b48314a232648a5ade27e9d89db0a08a9324195630a294bb08325433c5c9020ab2644096f10e4643c87b11a1c4a783f90a55420c9d0ee4ec5c8a314a14a5d8c93644fca593b66c1922a65a93b2642995d146498b58cca7a1dc9f845a2a4ec5b5391561262994263827eac8ae4c4a78cd2b622ca597e17212a22caa84ca624e4cd93f17628c5286dcbb28428cb91632ccc716218e4e840a521921425da7612a298bf2b61acb7)))
(br 153
(br 140
(k 6 15 0x5445454f29686857a2e1729f8b19962fa9d8659ae0fe12a8b8d9272558578d716e234bb0af062afa49ca593d16a5990d12e2dc5d93a2c4314588771b2204654b5404314c9)
(br 190
(k 8 26 0x1010f26645789d54c3286b16e4fc658ab09d159534468a12ba0ee2eaa98d313a5ccbc8d94048a96545c4053107949ca7822ea484a9b232c97a022c4d48a79663353508b93a314a48b10aa1e4c29512ba5bc2dc4ed170ee2ccac93116f664951a69c8b889d156258364ab19624c5094f0ee314d709f96613a3c9351462c4b914d1534d4ec9a91a95e411755cab1422c4519511969c88b97216ea786ba6256469ac60ad99b45cb986b1dc5c8a3156274a597617252cc902a97153ca88678d75dc218a8ada334524c905549c2fd390bb0ca49c56d4f2bc5b4b19a617e5b456d4f0a31dca58c95350d01ed731762fc6993f15e5ac938ee176508b10b94ec4349d8812b2c28cf0b12ad21)
(k 8 24 0x2e4408534ab27a52c5e49c89d0c5ac64a8d327e276648d72ca05ea58bb5bd7326254456d491172fca799908b97724e5358f1ae2a29f845d4d2724bcbbb2222ea48a5ace868ad89d0a79652c61accd1ae4fd0d18f2ee60c9d81953b45ca78b98f22eacc9852542fcb9262524acb3629a45cacaa60b8aa258c97a1a1ec3c91711e59c9e93b09726249cac93b2ac4344e93b1724c49e97329e49c5ba9614f29a2fc9e94b5cc558cb27612ca490164435d3f15e5983323b9171995bd7327a2fc5cd0d12a33259814d6d57327a33cb95442ed751392ac29acbaa62bd21)))
(br 167
(k 7 29 0x1210a51295f45788110a2d26497316a454ba9550bb966a9890a921292cd3531616e5d8872de0b916e15cc49692723249e8935cc5984726a6b90128e12e404405531762dca89471ae4a8a38404952da1ec9e92f10e51c972744e48a85f0a4a2a4d4b92321723286b92a1723d94b33608e528b509d2dc73c6c8b72cc3b8cf06baa25bc4388f13a52c4a8b69b25d98e9d8599062fcb190d)
(br 157
(br 154
(k 7 26 0xab19e2c4508bb29ac28c71691dcb394733a22a648b78c2a9a544b4a721855f469951166808808bb2d40a1534a89751a6c295d0d3644458b310251d870bb1b29883ba9215314d5513919231c4c93a14633a909720ee485290ab18e2ce3296928e544a4b522a2484a39174f44f4cb)
(br 140
(k 5 13 0xbb04890e5c96d27a61442822e9f9271324a951117404648b92ac2cc9c98e091202c58b92d432529)
(br 148
(k 5 15 0x4e4c51262ec2ecb51dc5583b9a651c8095327e60ca5865)
(k 8 27 0x9c96f126284a38c918a29a80862aa62445d84047716c425af0c72a65446ba7e2c4404165392cc4042d8bb1ae324c598714c4046f01da0235ca89562d2ac85891522eaa862cb4aa66985f48f4841dc315170b89662aa80aa612254d6f07762ca385c8ab35c5dd5113f4c42122e55316251c55a4222e1dc908d61a65dc5886d27249c2988b2ec484425391162e41dcbb31624e1586507734c5594723c194a89532b251c4786b2962ac938732aa2d45d8a11392dc6798e0a531c3692102da2e6289ca2a0a6aa951325730b327249ca38c727e3244586b2ea59c1cdad0b3244d384896a166408bb27429222c9089332454c951662a65a8b9ac662c5746289335c3269095d2c652d470b7a2e6588b8e614952cbb4f40cf31c770c715e51c5a95545c2049116d2aa5c4be8bb13931cb920205da42b985335c30a329561164e8cb14b17214a9c8b1202598aa98b4f5a9))))
(k 8 33 0x27a45c5592932e4041dcbb14705c5632d23245d9812129494d36a65458d472425e4aa95b2da5d43682ad094f5170849224a89e862d634644396715951c648bf12a4253f52c54c909012aa59c5d89c8d7176614498734244248f34e5f4b789d14b242ac93f08b58ccd95b5cc1961634643b8b95644c8a117617658d172e64845b8c93022a29c865adaa59852ee868669970da2048c9635ac2e29e90d2cc21a484814bc2a6a38b32ce5f4a48cf2429389ea6221a9a8c7))))))
(br 103
(br 145
(k 7 27 0x19a15c6483308ab293b0ee274114a50cd2bc335090af06b1a4d30cd66c2647910932c27a52d5919a5988710928c0d2425653442bc8c8a52542729d9a72fa2cc52ca35c41a4aaa1a14b4f42cd3f2aa32cbe89513f434ad866a664ec48a9e4c434466868a121a25c852909106244b30b1956c28d326e4352f1372b62ac1724dd174ec5188a9a22765d9510b95544389dafa1660a662d632fa28c4c8873342acc903ba2e948aea9e4c4b1)
(br 153
(k 7 22 0x17324e224cd98b1a224ebe868a762768c857a1a15b2e49d93f24262c4b8a353c4989394a52c13a488af2ae544978770a524e1664889d2e49d8274af2dc4bc909752968b9762ee2757f0b914a2ae5590d1771392925449a90d4bc3a8bb27a4844a8af2cc498a312e2ca65ae21662c44b89314623c1dd2113a4fc3a8c59060b34649b89d30a56c5595e4d4869a60bb95e2c4d11022449f8d3106295311210933449d9920b916227248966324cd)
(br 134
(k 1 0 0x0)
(br 173
(k 7 18 0x2cc2acd14ec698870b32e42cd3f13b4bc66afa0bb5f49c9352ee5552105c9766a40ca9d966465290c29a64fc8c99518a2544e9732c634858d3b45c21c93b4e0c2996688d318528e554bb8d14842cc6513b15c4ed2f13b45c8c9732f63069fa6e1a2b2999)
(k 8 31 0x58a6e24c8c84ecb31724c4ac95713758c138532d266cbe93f1022763b845955224cb91934c27458ad6057a6e598ab316424cb13713d232598a3106224c189908a294579a731624c6692a09c9a64dd212aa464a795727e1cc4096b2021dc26e4f53b1621944a8b70ea49c195352d655ca7865a42598c91062b84985c90915e334cb9a61a6558d21722d4cf8a50d3101176294be8ee68c5596312a60c3589e9669d8a599a27e52cab8952ba5b5190830f6658589594a51702ec5992129651d3714e6d44098b09528c5a89713223c2acb919212a4985c90e9d9a7344cc85590931c22417622e8c8d127a598551190ec2ec890916ecd18598d615e51849b169d8a5a9e27a66935106978668b18c591623c34c930892accf92f1632ec59a2e5c4a791910e31c938d15942ac2faa593f13b0eec59771714f4aa86b28e20c4ec9b92f58d171174d45d89da625aca78c70b93449389534e66573)))))
(br 100
(br 107
(k 6 37 0xcd0aaa421e4be93519a4044a4c50fe24c9baa62345f97725e56c03d9121441165f8cd3624ecb892121aa983326a5bc8a92f10e1b44b8cb27e42422c912ac5087f18a29c5ca564049b97711a24ca31654cc41877)
(br 101
(k 7 24 0x2fc91a525f49b88f028cab54c3794f0ab5f4bb86908b48c2ac91ade2463d8971634dc469a213b48c4b93729429495a9626e59454c329a28485950924c4ec4992220c54c2954b09d4ac918bf15614a589151064d51704b956998a9851a8e244bb8a518a2bd0d)
(br 93
(k 8 23 0xb908a8852e4c70fa244c28af0a695e684d108b294256aa98545c2e4638da11531c5589114a256459171269e85ca924dc4bd3503192f4acb11530af20d211095dc2dd33024457956425532c628cca8870bf2e6a393711e1dc9497749c2aa5f44896229c9b855868a4e64c62887484b994b05d0c6848484af24c27453933162528aa8d14bc2c5290529266381a2a58ab18c8c94f2b654cb98a711e31c979722de31c9b94b48c52c978d89a249c808b1242424489469d8a9927246246cf8a790e2665185fb2212926a97ac614a908939352ee24c5288722d0d)
(k 8 28 0x4d44ed4927e5449e8570da34428c6329609c93f28eb59550f6525270cd58c1f49d0572bc5b95159429822d3b17e29c3e8d14840be51927172554b78bf12e588348c766c5342bd3533255c4b94717e524b994b27a3225349e94b29266866a5227659551041ad64e85295133290aa619a13f28e3352717e52d8330a5545b8af12713aa98aa97286820cc71a29780cd6846358ca58c713a20c5fa2e121294348d125e14a3a83f98e2aa6c86b08329c42a120cd29429429c5f8832acc71122742c8668da2c44ac4489d1260dcb7084956438638ab4543e8424ab2bc2bc21d39344bb84bcaf1dc31c9b8529569d8578ab18514a638d112642862c66956488c485358522a66a2e21214e6892f08931c3446b08a2964249d26e10a9f83516214631c68a2a1548b8aea7618e5297218e13d53d5326e2448baaa09fa5251d6531255cbb93725e5550d09fa1a62a4624e14b53c8b8cd48d33))))
(br 88
(br 105
(br 102
(k 8 22 0x4e4752ea4048a9a21142c8b30920e65b89593927a9d845c571dc1dcc295122e4f44caa615d4049e8da2ba123664c514a2d5290b305954c3a9172f24f4bb89326e9a88b92b0b32ac4d53916a48880825d0109662c378ab19624c50a52244c49022524dc2728a9569082d44689726222cab1020bc2c8410f24a44f53512254c4a52b0a71248c89da2ea384ad1728e48c518af14e4bc2763395616518a9593512b104469592ee1dcb31352ea68818a958ce1649788aa8e45d63045d151469594716e2646887a2721dc6f0674dc22e9587726e51c3595b1564889ea96464b9)
(k 8 28 0x9d1150f24e4555591262d44dd4726a688a51220be458a71692cc4c862a3229a26a664770bb2a655c9fa7a5944d49114a52c4e5551121124ac4e47726a5e4aaa4208a97d2465b49ea562453b09d8ee2a94b2ca2944558b13b2eccc96f32eae84e41b49e956256c596f4eca701b45d8be4bcad83b9664853b26a65c810a8a2a35840a3222e5f82dc539393169d895aa660c4ed7729a2fc3396516327e55ca586b2f2595173443441229d89915e5b4b193529d472e42d216e22d2b2c630a9193f26e5f53b0da45c8c8bb17e2643b9352ca2d4808af4a44ec0fa9589d1164e4808bb2dc2e85b8aa1a24e47b0d153428e9d9021722ec9b96f202116339560aa4885594d48c2725994a06d2ccc509d26a9489c9262d531))
(br 101
(k 8 25 0x1cc5589d95911e48c48ca9854ca38ea558670671014eca3a566884fc958e64d48c9392f68b84ec809a29989ca4212b2469d916578931372c622e4a92b29423c91a9e27208f28c4ad2326e1ecd397713551c8b89daa61a2a786897e256a88b39174ccaf12b22ca589314a4e82a69d937294811871352662fa5a4339194ac8089da9655977043aa615e95935332a389594a93823295afa61c3c9990fa5dc2b86f24645c245372cc21c9b8bf1470fe274cb9591764dcd296548cc589316a2ac4852722e9488c85383189ba4615c2ad3316628c8f14224c51d153441d535135244a78688af54c54c8b88722c344810a32321e45294714e2346c9171169584ad2322e24c9e91916a9489489c96628c2c9932a624499959484cd)
(br 93
(k 8 30 0xd904ea460ea2a6459510a617cab2e624eb186d1a75bc9d8a14ac49c439724dc4cd2114624c5b8cdab20952a6319372b65cc3f88911a52cab92f0ce21c3b8a106313b2e4a996f0ce2fcac97327454c5302fa4e2fca79590ee3985593b4cc1569991e0de4985796e2ae2e4a59372664ecc291516a919a226a948344b90d64cc228b50ea4ec5b95113a254498530ee12a4890214d2e4b3097a564ec4ed2316e274a5068822555272574aca2a62d3b2da1722949a99926e9988b1222aa5f9291262cd17)
(br 73
(k 5 18 0x2621a22049889513a4a4a98bf29e2dc5a8c50b29185f94a28c9a921)
(br 144
(k 5 19 0x67334598a328e52caa8a9a4e1e4448950b515e688a998a16ea785f8b54a52b12921c8b959)
(br 149
(k 8 33 0x16522a0cd22a3394710e2249d8551312e49e9a20ea40868aa64a407319ccd4d41a25189d0a62bc338a726618c3b0b93640ce688318d6cd85c922558b70ee19a2ba8a8558ea4cc4c87b0de13f0ea668fa13b2e49492324e655310cd54c4e83e9b25980774547d0af5a5530b919d5507d29421cb505d4b324e1142a9312326691526a2d4a7a020cc8fa4bc528912cc438af2020ecc502f97d1424644c87118a25c5b881334364b30ee1acaa8b515ec282044482f07a2e43189720228cab2ae53c5bade0cd5346c8912ba2e44ed3527a5b4458a99352ccaa8a51354a45a85c96e1b24e8b198a8b81222bd272ac5392f12e21c2285916e1dc8b94f14a5f858c8b868a4e2664c55328e1271224bca393f2bc632e61a25f4aba462ccab0ab25c3b87f0911eca885585f95e68c9d86b0ee25c8b9162465389196a2046294f16e29495)
(k 8 39 0xa888a853915344bb95736a52c9d96d02ad651426d45c94d2969ca7a544d29750b34642ad8508a1162a8b7102919290d12d44e4a53343d848d3931409c99a2744088715691a7e51852a02166a7848c9154c4049fa6249c5f5350752a653c2e46888f0ea53ca889d2969c8bea6a2a6939b21573445a99b2fe12c2c8ae8ce274a887b262364948b92ea2dca78a52a6314af13925448cbf08b93b2acab8b730a53c628ae966aa811516a6697762c5c9792aa54cd10cd2445f89516e4a4628a529e4c547)))))))
(br 105
(br 104
(k 7 27 0x1ac992aa2144c40eca70ab1324c4670855641dc2f16611251844a762042c89da6a2c6cf84cc675dc224970890f4b91632762fc988592aa204ac8e624c272339154dc2aca10ab06b2649a8491424845f8790ca67c4b9771394ec8a8508e62144ad53102554448ea11228424c752bc28e204931121f45096a19a2345987714e225010848d65d90d)
(k 8 29 0x2420e60d71d44694b0d22ec8122a22e5c8348d658c429421064b85c929112538408c60fa2e4a309da2e5a8454b927aac8bf03b88523248ca392f12e2ac418b54ac518933342e44ec29ccd12e9593511526a908ab053a6a2768a9170a7214d70ea2ec1ac9322c284af08ba764e89489091248c399652c61061062929584acd7484484a72e4919161843a853a5e2765d89d1323345f94a0a317e19cb94c458ccf9772f65543287313a1ae409212b24242753b1564dc1e467057529294309312aa9c83c9390c24249a8832644d4849371ae3581f4528d72848c8ea0d74ac9b95330a8a8bf097097234cd2cc1572bab68671064fcc08b6ab65dcca86b16d4ccba94b272334b90ca4d45a89d24624c3a8bb4341ae1f48d2ca29c8c9750ea554988b51124d45789917e28501))
(br 93
(k 7 17 0x8110e22c2291906289594a52cc70d6448a716a1a25789d1ae4cc1126b8d121a4a44988b2622746396515e808688d723414a628ab1230ee52c3998e24c4193315e26a6b8918830e635c6b16a3485184a841a5655851884a422944c53310640895a9625645cc51174a48684189526264c469632bc4246b0d148c4e84187311a48cc728421c4ac4ecc7314d9)
(br 89
(k 8 25 0xd93345f9650f23149c87b0ab0cd18a9c8d72e44c854d234c448d7713953c405273761ae2b24fcb92923644d48689314a2549089727ea78bf13a4a435d530d74c454d272d24655b12f156aa82fc7742431c6c85f5232e49e9532524dd3b1332b65081d4a987b142999a222e424234a997d58c9d862aaa2fc508d124ea585c8184a33144a4d712a14a558338c52744f44a52f3642e4539a249c4bc6287512a2946c99a252594c2b4e1a25f828d4f1ae4fd0d09d10a18a5286297218ecd8d8a9617c0b2628611021047d09d1d422cd714b25c1fc3094f2fa4ecb494922a1d46299a10255862a42262274bf0b92343149509934435c6890d2da4ec8a985285531490a53346b93d26619aa58c50d72545fa2e169153364cd21a49c0e6a9a762fc3e92927e3448c8994052b)
(br 153
(k 5 17 0x14b54c6697114219a469311a2564979392022749d895aca55977)
(br 73
(k 5 22 0x6686692a54ca793116a22c424a717e15c418732aa4a43b89d14231c3d8c50b299a86859)
(br 104
(k 6 28 0x1b22ca11558c448c72e64d4ba8b51021fc4b99b14e4fcb28ea12c4685197222c0ea9ca122121b2919150fe33851a4e1460da91a9624649cbf02e48b4ac9f83aa125646caa655877)
(k 8 29 0x3342850912a29449c9d16312f334a8899404318669161633343992f36420c5088b13a8b8398894ec20caf1632764c49c91523252c8488b1f42644a8cd0fa2845a91535c434a71270d95541fd650cd21422d1514a5bc1ac670d952c2253d10e116539720ab1d4364076434a787d10e4ca56224144468693365644097218e5a93115e294830cd172ad84ac4acd926e2ac979464c45a86c94a5dc579390fa4543f8b618e3c93b0518892724543f9722123143f94a2bc5a89d1ec3646694e10d4ac314c70f62bc4387913a4a8254cd1ac12b28cb90f64e49e99b2ee1a44689508331c10251875132254cd0af1ac8b05c98a0fa8494212a1064ecc745c364538c721a4c4978af16a2544e8a119d2309902e42e57d4ac309010ea5248b12b15749c2b9324bc4e89594a558772fc18e508638fe2548a8b519a29d21)))))))))))
(br 97
(br 149
(br 132
(k 8 25 0x4f8bb09193a0ca3254b09d1492644f4c90b24e49697213e2ca9c8ba2bc6682648b2b65f98a161314a494a5742fab293d24656c969692765243c96119a2fd852ea0438da2343c9c129651cb9062972a495d5545245d8792ea334978630be32c4e5290ee3985092a116254ab0950249761e4cd8cd2ca5098e129274a39020d62fa173144b9314e082111a69ca98ab0e613a5f87918e4a4254a5142204669660459725cc5f98a26c558a125e2cc3c8810ab254649ae2ce19a294b312d254504811676b44f58d15d7045059d06b15411d7128e12a2cc228551762dcca89f35c282b290a0a55d45913d32a594ae9696944f4b89410b91644a98a02aa965293d4a42ba9e9872ca0a54ed2d18a2fc91891614d9)
(br 147
(k 8 27 0x13b15569c9687f2725346294131a3646bd330c760cb29470e39620b32c5af192554628c758451cb916537e60c2c53359c26abe86290159c5c96328ecb8ad85c94714a454b1664574639832ae56c6587d29a314a38d933412a2c48a95518ab099b19a3b86288307f2acad84a9b21065d86ca66454a386c99a15620d4954c534a395519a4e50d119062ac25f4d083593359466840b623424c93552421cc91675a4a69551722922e4194c39192ae5749a95532e2942e9692c659d6517d31466ab626a202b29b13225a4ae9892aa5347914118a4ccb115b36456d2d0d926a2ca6284ea6654cb490143433aa499f13a4649686ca6a2eca69572aa638239532c2a3a962926b88685ba8e5f4588790794ccad94904c96651c6c826cb722c528229624e8045b109d5f4ab0cfaa65849aa2a0b254c8096109d22a9a9470eeab8459152e4bf)
(br 95
(k 5 12 0x9912a34c0ec7712e0ee528af20215e35c199662e45889d)
(br 157
(k 8 23 0xab135404a48c717215ca992f1762aa61d3d1692323584bb060d62e5230b15cc132ae9b22a622c559672ae2bc4e9732cc2de6c8beab65556301dd016149a8c72aa9c8ae8d91534044e99615d27a6c8d30ba1e4a38870c26b85355b27a524c51732c258c2e6b386cab658c558b0a82b785998760c28e6c8919766383256f2b6a9a5a022a72c68b18b107316622d5328e56d73050aba31c3ba4627a6b82a65891a0eeba8ab2b6525550d73221cc284c71532041dcaf2c634c5d18b65431e9795b2ba5d57d1011af2c45d99d4d515)
(br 177
(br 102
(k 7 22 0x2945a8ae8705972feb2a526644a97d2ea282b786c9292ea998b8a726141ac9cb3a29a629150b897d4a55716518a5d499a1a21a9a82050111627cc88b314b4a4bf87752434c328c91223646352312a2845f49b07607cc184dade1cc55aa60a692a359231320694049494916e27c5a8991fcc7)
(br 151
(k 6 19 0x64a6a808a59b218e8c880ad2644c295511956c54d5d15d59c5a4d496d2ce56d2915318a4a55715d2a66b8a09a605f0ee4d4b899913e6ac5da7254c6c8d71a6204949752ba56d15)
(br 107
(k 3 4 0x1670f260c59cd9)
(br 88
(k 7 19 0x1951335344c969254b28b914a102628d595d2da0fcd689915e5a43688b4a4294b496f3061b494b3229aab85986b252c28a58a5a52504b78b5156275392aa2728a8266a0ac24042556f1614a4aaa6a14b3145a8bb2ea2bc399410b9252ae894a661b4404952aa454554949754d477)
(k 8 27 0x3f83fa522e452a72574a99a730632aa085a5391744e56f2aab38b48d94b4404792925942ca60cb39752de6c82dd2910222c4c9230b3a5211c458991b2d58a112260cc50c51945595526a2545a8a488118a2546841e44e8c50d63f8a15cc948a686b594285831615a45a4b54042842d57309531401c6f5292c22d49d1292d286850956ad83584a93610ab29292ec438b386b0951dc274d90d92dc2543398a26a4f8b78be0812748709d13e5f42ccb51569495508409d60446a525248c975167252649390c52443145c9b21b25243b97517c4288114a1062ec950d91745f49a89a96a18e52a02312aa8948f22aa9645432aa094d1415248a84d98a272869834cc1ab3145a88d2e661ccf98f2de174ae8128ee2ac5d85d83b96a8084e8c52ce27c911015a43c81e56518a67cd9060c81364cb84ea025b4ba99d18e4b4b794aa595722a4cd8d)))))
(k 7 26 0x2aea694110661ca59b228452cb11926248c852a922ba9485cd5329661c9e86715e6286c94b3325bd3905b932404558955f44049ca1a2a64a4b29232b64e4999912fa5749793d4541fd610334d928e5bc4294a3244f8b70d620c868a131c4bc699720a5364a09332722843ca5a25e4f46997625eaa89d))))))
(br 128
(br 105
(k 2 3 0x4eca5933)
(br 95
(k 5 13 0xb108f2521592cc2ccb52743b8358aa2e68685587b1665783599615e66a662ea6b88b)
(br 87
(k 4 9 0x658652322544789708f1dc86963)
(br 186
(k 7 26 0xb0a824646053506a54956cac85f086a923244c9812ba5bca394d156564d704aafa8c86b89d0cebb84d8b3232bf82e8d759c0d91545592a2324eac629a166ac96214235c8f0550812c4cb0b0ae62b2be86529a0b65cca386535c8a8bc9634d4c884aa323c8ad8adaa62ac8699a9985dd334f4b4955)
(k 8 30 0xb38ad88b055aaa5c4cd9472ae534ae94958c5894b0ca61c9a8adace4f43b8b989aafa658b98b986558cc294b30e32c3bb4e2aadaa760a4959282b194b29a4649ea7661d61055a5e58cb0b1626a868c70ad92f36a5fcb1a7659c8695d16317349cae939554b08b9a8251ccb93d29a5955309a93a9499904ba8252c339532522842746282f0ca6597f1291dc478ada1a0cb88f56c9b09b1e4c194b21a5fd7d19a4f41564a96d4644356719927c16216a4d8591613323c89cafa3149d0ba136b1822a3211927a6543c9350b24e92a07f2accd1632e63b9660a558c5592f0ab25ea091935e4f4cd85b35d33)))))
(br 170
(k 5 26 0x2724fcc38bfaf651cbaab23246b9692ba2ec2fd2f2de56c4d89d99655c2550913d52c909352da49cb1949)
(br 134
(k 7 23 0x27e18a1566c8365232fd471663344fd6304ca5aa08509365249a8c912759c9c92f1ae0911b2938b91424a46492f0d926a5d4cd28215b58c9309c96a2945c8990da1cc498ab10a6b86b84dac63386b8c51b251d990ad96612f314d729a32c5f9474fc5fc2cd632462fc9d0a0ac6464a38cb1922fd2d05355b26c5f8ab1fc2b69389d52d3308113228e4fd5b33c25e52cc28af13e5fd331751423b9760ab4ccd3)
(br 99
(k 5 19 0x2e52d4f48a8c911e66cd18b51426ba7658ca48532522ec4d94b)
(br 158
(k 8 31 0xa38a3933272196252a39330b227c5bb1626c2fcb95644cc335595bc19d2f13955c48c08b2722ccbf32e1dcb793348c4e5bf09132c23c9f32650422cb72524bc96ab21965089b54c1564e4c298d15eac92d282b3833a962b22b2a3ab60c522cd31922ec1dca989f25222c25a699763642d4cb0d92ac5dd872326b8a59210cf5cc4aa12097324a388c8c928e27c454ab14224c5899615c2c8559ae0d754c8b01dc8f2424d4ac9964246992d13e35d610c584f92a294588a132c4c85927435c969232e41924b8e609d132488a99b235c2c91922a3148486792d2c255c9a9152465c86b94b60c35d5b17f69c498a11625989a9832ed3b)
(k 7 23 0xcc9d244274832962342ac990c54e45e52319a2c2588bf09c9592c64fd3316222c9197251c648bb0c5172073564a085c87e234ae85dd7111a574589365344585656348c4cd4b2442c86297e1331624d9922c25d8cca8ead84e84a96217e5a83b9722ec49d3913ebf856d2f17e1ec458b1176534a394b4a42b60c54cc2eab2b893909f49ca388d19a2c2588a3a52324cb06c95621c5f9ae1722fcd3)))))))
(br 103
(br 134
(k 5 14 0xb19371a6504578c928e56c418598a399a919751762b265967)
(br 155
(k 8 26 0x1622523145c88126c9188b1b2254cd2aa1568085586987b159204b916a18c4a9221cc498c716e0699634cd6d0d622c0d65585ca66272458951631d5590911494e4a697526a1949e9611a22554b1634042c699b3618aaa96613e296332524a092125e9c9612cc8094a1a61a626ca39722ac4595e0af14b2ccd3282364a388f42458d5b19209d1622d4399a62125793312a5d8908af0f26585652305da4224d5b2ce5cc9a9492f65342bc52a5a30eaa864a9624252c4f97214a1625992358c1b25d8cb4542c65c8cb51c4848a99a1155dcb78324bb24c9e94735e62cb38c516625c1f9b31565cc9b16f4040ee6692d28e2ec2989b14d26a136969621565c8a51352b23a9410b94243163154b0b2554599221635bc8aa5e27a51d2134d3b)
(k 8 22 0x2f88f2fa3249c89e8b3047a6620cbb26c2cc4a8bb294948c71390fa316938c9176558565272bc14a6587d18a204598ee04ed3d13e5957124249c5d96651cb914727223c5c8af2924bcbb89314acb8b0896a3261c8a96f15d3249385995e196ad9290b312d2e4ad989162594a6941564cd94759c4ec3c93f2825245793513a4a4cd9232422c42e53934c26a4b53b55413a2bccb2524bca384e976848ac822c4d8b30a52753d2721f45d8b933a2424658b1615544b5092fa31d3b13b34d7f03a8588912b62725c93f4f49397f0b9272be9092cccc96f18e5244089919251ccd1730b30a52525893d2de60c579963346392f4042cd63)))
(br 100
(br 101
(k 8 25 0x528b78d65553d2b615ec19192020e65d9670b98ab4f53312649d3b09592d26a4649ea9611e57868b061cc9496721c5bc15c31a4e23c57c95a6611eb98b984895661d3d0b38ab49c8713f15e2758313d24c2a639a6e3140e69d89a93a2bca50af2d65a4bc9612be59cb695d18a1ac9989bab624e5cd010aebb89d8ab0fa294ce95525654d231334a4315192c411e1ccb984f9569e85509e95ea485792e26e9a94b1372ec4987d032a6e25cc52525552104389d087294315210f2a986b0bb24c4f57312148c55a122762662ac849832b620c479290f20f295a7a24c3988735c0bb49c55a5615c359292ee24cc192308f4cc8c93d2fc0912ec9195b49c4a4ab3265cc3c9351b23144acaf2de4cca09831261ad0d)
(br 153
(k 6 24 0xa1080a5e0ea5f4630aea5624455962162b186725a5d86d11e48c358792424f4669370ba99a2644688910a1e49689d15e5e49f9af3165dc628a50ee20c9193b27c498d7)
(k 8 31 0x16209e9363644892319a18c3e9474ec2928a93d25a2743e88911518caa88527c458a54ac4ed2112b49c9788312352c51c27657a2a244a48d90fa4a426d0114a2e49089599a435531272aa294359232fc8480ba49d5315327a4d8ab10921c21ccba46224454b14ac25e1365c9712025049a86b1712751515652c6296f18e48c6c895a8e23c1aca9896a6e534ab94b26a9e8a9a920ee1722c6455371565898b11e314a483b8b728e314359574f55b15b0e64f4874ec057276ad94b4dd210c726e5e494813a2a2d2a497d29614c8093d2fc2c69da320a597526a4e8731425bc54c62a7a4bc52d631b245421d290da2aa63a562528c90111e484830bf20256d0d2ec01dc4f13e4d85b0772446398710a48c4dca504f4248c97f18a2ac43a765d8bf19a20c9311510e5243653d25251cd7)))
(br 88
(br 102
(br 101
(k 7 20 0xd211a1d5391b2478348da11e9093513b4ac0dc1b53926a08c4594708f2bc5648d13926c4ed2b4dc25614c34a6e2c84552b1b23984d899a56ad8a395d26a4852909d9414ac8113949c24e4e47525251c62a3216d2b2ba92b2d21248a9392ca31452855b320ae2c88114b2be465294042b2188812ce364bc93914a4dc4dc591991b48a92b18a4849a84646b49c91)
(br 105
(k 7 21 0x790a5a9a4f41cc992824cc595392320d62ca5995327a1023884c8fa0942cc350b51545754730a284ab1394549a8a994127a9da565dc4cd590a5a725dc4989f15e58c4d854d6d2b2948b4aea25215e4a47530a4ad010b314a398cc8d12ac1cc4d92b2525a93b13d2564049ca2a0990f20fc9b1214a54726a9b8a38338594ac25c5986f10e2dc5589b2ca51c6893b4e4535192ba4d4b9)
(k 8 37 0x861290808d6688811b24e4c293558c9182193d4540d6338e20ea19d871152e419c359429593f19915326e52c468912f260c379230ce68cc4ac62ca4cc6b0a993e4dca0a02296bb84cc795644ac4a56356c0795b4734f40f6294792b60941a84506e2b84ac5f61c4a52713323c54c4aca54ec4ac6c89c92919c9e9561414cc5952b2d25d515091272564b91994d41fc58c672ea628ac95b4fc2564dc9f9392764cc75464b3027ca10b526a5d45093625d2b27a08727cb395b11a4d440b0e4fc550454b914a0e60e87509e8c5244528752769192713b404314488d60e64ec7713614a4a49e95912b4eca987f2dc165190de5989f22c21c9b8ae9360eaa9827c4ba569995e1012ac528550e64646288f26a498958812424642bc959a259c809790c64d547)))
(br 147
(k 8 36 0x50826d4116a66cb595b2ba484a693926a998570f64549f9471b232259caf0ab22c438a511e4ec4cc282bc95b1660405411d5332568cac21b25293910e6582cc4887915e9988b0fe6ac6316e1752b24e46c8ac93913e57a6622cbb0b30bf26d83010e958a0a024549f95651c9d95934445ac611e1225998a15b2945d8d115e22c4d8a12e6464584ab2f2564a393f2764545f88f2e42cc32c9c96362c344b0af2196b984a9b217262a46246232999394a42ce99862d471b228eb28b31654e499852d33272a68b39723148aa560a6a5a48599252564b996925e4fd5b1014ecbc92354c2ec0c6a38a39764eccb8b304da8eb99652ce4d4a09394ac5d4d49652e665cbc95958432cc512b52c22a95ac648d55)
(br 95
(k 4 13 0x8a83449095b5548a8aa2acb289b2960d422919)
(br 157
(k 8 23 0x54c439471560d114a808b51125bcbf9472722ed332463645782eca390116a59ca995d29a455331234f43628c94129a164ad9810fa9684e94a1569093517f0e62acd92d24e4cb1232325c8306969962e49c9352d2aa85745551554c25497935404918aaa7a17332d830b3936345470cb28e2e4a50af1966284549693909b2eca39a23584b98b364274a982e56156c34c9b05caaa254919354543165c9636ac4550115659a560b92ec61c969351021ac8c99332c26d7b2de15b455730d91551553125d99d2828a96f58c4f54b0cb484a38348cb15627c1c9350f22642c8d91664986c8ad9470954f52d2824845b94a13e2b20e6449961764088b1592ce5285a9320ea2f8a3a322e42aa8a8ee176599a615e2aaac8959b22645c9632324882c9151a2554b189915934c5994d2323645ca4607d34c4c9192562bd010d30b92942e49b2022644791931537)
(k 5 20 0x13d05ac5934c5796f4e45d88f2f61a6a592928e0c51ec5b8aa1a68a83f93e2ac8c95b1373642ecd1)))))
(br 105
(k 7 19 0xee101224d708d0b92647d0be1724189705ca566884f8d710e4986688a9725f83a8d72522e4b303f93328248ca9a2a2ac35d632022525794b1062cca108b2944bc9d89315e1dc9e9192b222c4f94b0d65d8418a517651ca49790fa5d4aa9731212526b8bf2762cd090d74344ec9d)
(br 93
(k 7 19 0x45468a6e2bc142a989535c31c83035d411a2ba89793d2849d840a321ae9689d04a9aeaf8b1a6e99827640a0231c4e90d1394dd5912b142a584186b2c64dc3b8b1aca0c6948689021cc254930c535d090a9a6e35c40929106554a588b2b24252109510920c5789d0813149095919752c8689321c20c10e529ae6c8958d912b314ac91918e43523)
(br 73
(k 5 14 0x1e46281d4393442c8a118e22c4ccd913a598870b3424448af)
(br 89
(k 8 28 0x1ec7f13e2c6344404d7030a925b4528c52f21649c93d2326688c9b21b226cb90a51fc3652d0cd9724ea6624e4582526692f25a19c9e93b2469989711620c3f811d013641412344ca663984c97e0e6938a10cd34435cb913b4644e95556c4cc314b1a32a5856d5713e54cc094126e52c6693f2b255445a1a42413e4a45048527220c4b9b22749681ba962a61352e4a489d594ba87349c4a49b1652642e4d111a28449c1ac4e8a1132b1a2a0a526e4a44eca4aae4e48a99a102ba899142275010de25a3353d04ed492964b4813025b49c93d1324a81ac9493b24e628cd11a24e528a11a28482f8731364b48a8c71a22024689d0c52645089565c204688c51562e4508973324b44ea661b22124c97e14a09f3644c8f214a9688a95649c5f9091362344a8a135d2b)
(k 7 20 0x959b258c365531122848081a25f8872e45a93d2024188a90126c364a50cd17226caf0d942422c8689910d2245a8a112a6b856d2b2a6404b986b9b222c639ab0869d84544d8830af4049b9a2294508d710252c908bf25a4fcac92f2769989d)))))))))))))))
(br 138
(k 1 0 0x0)
(br 90
(k 1 0 0x0)
(br 107
(k 1 0 0x0)
(br 148
(k 1 0 0x0)
(br 135
(k 1 0 0x0)
(br 102
(k 1 0 0x0)
(br 113
(br 108
(br 131
(br 132
(br 91
(k 8 27 0x2651d17616721cac8af0bb44c3689f6742a8c90af2341cc9d15a2144d94b127031c9b57c279330fa24cc515e29c4089293a344494428972a627c2293315e31cad0c726452c56996060d790fc44b922bc2d93725a3063189d2944b51708724ace8648550c9275211a42b442857899176628c90aa2085d8afa7a2bc4f4d31a749c9b85685332c428511132648b89ea6627a0c6c1a963c8a309693d226af889a2e53c5788ba420f6a68af9460f23144789f26587091abe24e5ed4322e314518a1ac622e2c6bd8bda962bd3d0a1a7a494639275dc898bda6e26e12d5302ec6b2944f94d26e484518410a21643687d06a3244e85d98aa0841932126264408a728213244cc532c7f06491d4dc5d8c2a6626e664a51511b48996d31a5d434d5d14b4b571)
(br 97
(k 6 20 0x13a4b94127a24ca88810aa194a188509d25425c50c4892d28219c47976574a687913a2049f0951261e44e9712a2154b1865102214a18912aab78ba99224e2864787715e1926289f10a5283785d93e4d89e9322fe26ca7)
(br 104
(k 3 5 0xa193326e24a63927)
(br 100
(k 7 18 0x1dc538750f219c6587d0e22144f4951330a531c1b44a93e1d4b6853a8e24c1fd17031d431644aaa20f24684d8e221428d252b444d230c51961449093325a19c418c711e1c45387f14f0c64d91711d2464b45293b08d12aa084aa4212a315170951ec484a70f2494428510712449f2ec23e9d85397631d27)
(br 82
(k 8 32 0xf621d5f29e0831362c692a7a61cbb0c552c495571471dc52d4109f282998518de1f427c9da6e23ab784689b2b427a5d8fe05451f5ecc197f2ea1dc13d6f2be4948993b30e4ccc79762749b8990de55d230a398a52c3195d2de50cab93312326d5309193b314468751325785d92312a265270aea82214939431464cc9293d34c2ba5da2e0fe34c5191727627c4d9272ce1f52d0af1a6478698af2ae5444a913246504a18790c22448b95d25a49827c2c96f2ec819332ae1f42ecd32a22649388f29c4b4aa92523a2bc4e93719623e4cc698c50a722e2444d96113a4dc57a769e88f0af44c44c9909124c4ec8991d11e45ca08ea23e24ca314309ea6e47d5f2ce1468e92d15f18c47d512e21d44d92327cc7)
(k 7 25 0x1cc13e63a7613331d231222bc2555113b54c4995a27423ca32ca49c24a659a619431ca7102226469172ea51c428bb02a2af9412665d9650bb48c2ed2512521451c919412664dcb88cb22c4c93e34c4ec9198e1bc1c493057c9f0fe8f8572264dc9091d12649c4d87d0de5189d22e54cc5))))))
(br 147
(br 98
(k 6 17 0x53cc9176474528a08bb2b21448e89d0ce4dd250bb2342ed3312a23a9193b21612e2bc9d8bb0af254898a530c474a88c313a19c99)
(br 146
(k 7 20 0x28214a9793326e53c2b55312f47423c14a439769d8688de10e488528528f65349d98e1a25e59d16f264474244bb43461d1f0fa2761624cd5b24244cc3061ab2484a58b725e25e5693a0791465689713a53c4187d0ce0de6198726e34d0b09d0aa14a5d8b123e1764889094e26c4bc244bb1628683495b226618a6a3a25a4eca092f2a652c8988514a1fc2dc971f4c9)
(k 8 26 0x648202caa5a618ad2f24ccc697d2c2504698c71322349095d16e4745745793b0994744395b0af2665d84bc58d5d272a198512a5388e8fa09796e574e29854b49c89913a1d4b09412766885b89694629cb09511a65886890112e54425a5698e8589d879132254c312d14e2748e87916223e6199252852cb723a53ca988528629e57d5b2664e43d8a712226c15d214b732442c4d98e2465d81948714f56cc30b72b642c618b126452ca09391862ecaf08eaa24b4bf8af17657c99a1a25a306618479764a82bcb112e28c4795334e4b4af8c91d5650654af07b244c323a32490889071274a9858aca1fc4d84a94e2b4518d318e1d44689916e276a595f0b142d4d)))
(br 129
(k 7 28 0x25e4cc5046f04d992928531161f414a589a224a4c81f4a7a5e4849293332c494999212721c4218990fa5946894d0ce22c4e8c91968b823cb124c2862651d19614c3e93e19622e51c4789b29a5acad8632a255c908d12ecd305d01645454310e4e52f5544589d2824dc688cb1a6528a316214a4787f0a5194b28950fa4949992122e53816c6994a24ca88671162ae5193712a4842953311345c4284bd1d2764c86493a534c5)
(br 144
(k 8 29 0x11d16227cc30f2204a195718e274328850c52542c50b0fe12a4d94b22e34c5c4579412961ec5886196e45c105251a626c9787f0d25d88d14e28c5acad0b195e174a99232ae654979430af2ae54cada9a15e4d80f4c547415e5ba9618699896a2e1866384f4c523a194da95d2eab890b53c47413e619761864d85dada29c8588d1965fc9787f15a24c6994b18e3181624587d2162754f1a63a86285d0ca1764a83493a1543190b0fe2345887d2ae1d45694b14664830c5889e9924dc87064a7ab887f08b141494ad043aaa9c852c9c90e8e89e8baada8b8649411d44f53317157513)
(br 153
(k 8 21 0x489234ecb2856c6544da7a5d53b0a21712fa48d3d6148696554426c9900968f88d544868992a651ca792aa68918ea17615e2829d93e1ec4eca52ca26ca98c90fa2645194731413b1e45798733a2c426d4f5ed25096a764952f04b8b113629ca39772de59c9bad6a1850c5dab229c3c95d25a4bd17052af665ca889b13d264a69412963149292f1465b8d30b71652e24c93b0b72e29785b93d1ec4ed250af18e30d970b751c4bc929a60f63a8698c545d13)
(br 150
(k 8 29 0xa78bb01f89b22e4dc4e9250fa244b113e618a71263445684ec9b3244943a98e13e5284945285111e26c4f8c32bc4e89e98e5b808f254c32ed430d10752bd2f0579514ed4b0588bb12e61aae1362bca309b1412ec5389f1a261cababe12e32c344a316e18e4da161232dc7f1a609715e25e519a231c5d8891220d42297114e246296af8664688c6978318afa965b8a5ac61a629c4b89b13e2ec872ce17617643a9e28e5c4a895e1a65194a176648319861222894d09b18e52d3b057916294698c71d51d)
(k 8 34 0x10ea79432965eca395b1870c1936b197b16255ca1a7627691861ae245c6986582942829796d5555d30ac188f2b622cab84c98a25c518bb1922c42ed4f04d8ead397127630c34d172968985d1632ba16d44d833722aaa985113a1945748522e5c57d0aaa462bc31d1f1135b458d5712e28c55c479a652d3d11717631ca59810af5c5650aaa9e5b4b299d0d625e3e8972ae52ca18d34dc2eca58c557c18ab19472ae52cbd8d32be56ca9a9a16e314a18a5a7657c8b9571a6868634d191231cd28a7a7a1b42bc550873243e89109f2145684394e1ac3152f16215e688688a528c09f2764bcbb26e5bc49a9e2bc7503a9a230e4dc35943294629a616e2bc699432a20ca569531361f4868c91224f4428c552d1d)))))))
(br 139
(br 132
(br 150
(k 6 22 0x17613d4ac9896e5aca395b2c64eca799713359c9394a0fe4a84a8e214a59c5d9a6484194bf09524e1969599212a3a8ac8d326253cb494d2da6d537)
(k 8 27 0x952e2644325212bea18793066348984291f48c2557515d51c29458d134c450ca097e2824c56d09992a9b8a6afa2862ce989471763444a933594958c50a18214bb14a5fc2ed1315634d5f15b5cd3329e2663287f10e18a05f3153313e51c568bb1732b2d28628ca534a798915f18a4296d25c0e62dd3317621d7b17e14a15f61ca6959352275330da4c42958d28e1942947f31c4cd0304f9b715f4ac3c95934a2cd332e62fc3f94f14151d65031da513e5294132a5d4b299b28e4ecad9032da34d5d04f97634ca78cb12215a6383993a14a6197310e24c40d8d0ad51c314ab0ca2fc550a7992344658af97621c53ca711f2fca38958fe4a82aeb992e204ae87f17612a568a0a0631c468d348454c27d5f2f612ec496d1a6194c692129ebe89d861a566345357b28e56c5f87f29e1cc4a9034dd3d))
(br 137
(k 8 25 0x9c956344618c91621569396315f0d3574478d12c649c448b12ec49cad05d94a27250563126324568990892743e88f13356c34ccb10115d4c4648872ce5a4b187d2a653c9b8f2176294c51334acb708b1a63149d92b26e5f4b288d13918a1fcb18bb36a234a097d2be654b2a62b683f8c518e26469863a4e2c43e8c940c294ba88d2f22ac6298910e5b42dcd329e24c4896f1161fc818aa26231c7515f13127a2dc228b2a8223c9daba47c468550b7314bf0972064a89c8c9126204208892c6214c09472b21a45687d16249d210698bb12230c4996f12e5ac658c72465d54702b49705b976218958bb19c6188f17e9397509118d294ba86713a5ecd318e32cada8228e34d5d11614f2ed2f12f29e3143e8a097e818629214f44853b4942662dcb095d1965acb78d325c9195b2a62fc4695f28e28e4e8b296228e9293b0b731d0d)
(br 97
(k 8 21 0x16e2f6638ab0aa27a528528d12ec2ec969621764a827d7b0bea7a6645d98730a22c2554d0ce1e54309548447d311975d4bf93b4cc5345b8a546c2ea4c49b92e0ba9985513a1ac27a998bb2464dd2114f59425ca50a696623c4849e9765b48687d1332644e89188b1fc32cb70bb2949f0ab1769284dc8746cc514d12a1e49283ca424f4ae86325a5f8478d987715b2dcb11592ec6283384796e0fc4c90e3368d9870a72b23f8588d625a29a4b50d2024a84b8950b71ccc29650830f2604a0a5630a9c85510d256628ab2025f84a95958c13a92963272908ac8bb31d27)
(br 144
(k 5 12 0x159282928a713a2826489d923584468a0a9a4e4b6895)
(br 74
(k 5 17 0x4344b4c928617eb285f8fe4e42fd851433146890111a26452a4e27c9e975)
(br 147
(k 8 25 0x7510312225cbf0ba2045981e4494912fc3684b96e19c2f91b13a5884e880891194408bb0ba1d497985256698b288f12e24a5b8811763483789d8d313940c8d8812fc194b70da1fc9913b12525c1d4bb31a2244e9a20672dc4c94d0e234459869a4a3e8329252021a624a5d9222046887d1cc134538ab25a15c978ad1761a82445f9474941ed5931c15625cbf18e29c5b83a95a194338cf93a4acc916725e13a5f8d312e2829d8ac9762288d0b70f227459499192428122274b1156929391925b4b388d15420c21ca398557c998379622642748f0ab5742c607329caf9762c450cb72b6306a78d10bb1d46486491e928a1b6a4cc80a5e25c4b5a511a25a2be98ada12b4b56714f0b14b53929429a648a5077564478bf09734c2cc5297617e6389ca5e4acc5)
(k 8 30 0x4dc969a632c4b86b1062645691f11e4e409931c17e9c9a65bc6596317655d6519216611634c50cd2abe13d34d750d358d390d35042029e8836549b94a2062a8af85facaa690d0c904bcb3106bcac660cad96f49415429c6983487926e1542998e3242accb162528710871d432cbf15723d2d09c89c90e6987917b31c1e4bb13e25a9b88f23e4bcb74c4131176ae94a468598638588d28af99f1922aebb8975d4638ba91e34ae98d2aca32adc93b4f42bacf98f23e58c34d655ac2ea5b943504819370d296e9694a14a3aa622e69790d175534c2a6602fd431968192d16e988b29850aa434a692517e1e42c50334c429331f427240cb182a88d294b784e96e989892daa782143a8c725e2b4d2869a5a9885896e6151b0b0898aae1fcad96528eba98d332604b694f09ca628184c503272ac8872c646cc5)))))))
(br 143
(br 99
(br 132
(br 146
(k 7 20 0x9f29a15a15750c474b70ca4399d0890aa1743595526e474a52260f249d3307b2ae6285b93718690ab215a648990328f61544f8912b21cc3f97e216ba82fd5d4c42dc858a52ea13aca9460af90e27c578a3196c38c507f2641fd7d1864dca985315f2dd3d)
(k 8 31 0x2653d0992dc27d5916628c2a9230ca1e4408d113a324ae8ad12215d0f44f48d18a46c6593713d5d43a86913259c9386b33a2dc27c4393b2ea264a896947451c5309e93e3f8aea6218a8983faa62665052313d28ca5051a664ec988c9242b882353d30a1e4408ac9122741a8550ca5c4488ad1925756d09f13d18750c50c7f2b22866585da2628ca50468910ae568830ee2fc518aa246be86585b96640846d673362ecb785ba26564908bf12e4486d1130ea22c4189713e2765185ba422cc5f98a0ea13b4f4ad0bdabeb38a31126884188d23a244ae8ad0da1d4995545542b4aaa8228cbe96d2ea274648b717e484b88650a531444d3142c2be4f8cb29e25c59881112344578990ad2dcbaa9a16e4f4598511321c44192110e534c3))
(br 141
(k 6 22 0x26a06125e4845190b555412626c45689d09949c4d4a0a9a16e868555315ac294c90b74cc21ca791615a42cd10851321064e94b30c2b493a862ea1949c92715e44cbf)
(k 8 28 0x2be26a19cc290e13a618a5a6613c53c5d0b71e453c61ada14aa88988aa14aa183492f0ca4d4a786d0a54cca695510a2051d0c32622cc4189f15e2725b89ca964c83a861a6a21c711352869d90b05b94a15e9d89923427c9d95113222c2984f8e213a4390b28c0990c223d332960c43f8af29e22c9194a13c5989d10a29e2648721610e5b88111a628528429252245985295a28c8592f11a6484397e06596e1fcbda722ba9196b2a64ec294d124a2769a8bf1762724b85294614a2dc9d0ea3244082dd3926a6188d2168985786912e32c8587b0ea184458bb09d3245f84e96624a56842d1328c408898e611646a420a5544294998cb15a54ca392310e4ec518bf25ea194d10a234132504c28892669c88d1d44752521648821c2dc56976929410d2234688990e607b14152cb7294a884c98330c26a4c8c32964dca088d0aa214648ae94a15aa88c542c122e4a761251fc2dca52bd27)))
(br 95
(br 132
(k 7 24 0x4ec4dd1329ea58c30ce21c3989708a1465b9bd0a3634254aa8b70f46358515f0ba234558732ec30caf125192234a09512da59c958b723a61498a4e2aa27499092a964744c8ca0958e29e83892a27aa38a39121f4b49712aa15952ca393b27a634b487d24a55459a3a0e61f4a31472ae3d816d4b1564f4b70972964c89593149cc514d1273241924a95a27432a360909064ac44957314a684f9766c43c92510247448aea15e52c2b55517649d5d)
(br 141
(k 6 13 0x9d95521c8587b18a2dc59cc90510c1a4eb385985b4ec2757108326451c7713b63c49d2b30c2c45549909124e57d4d08a1945b8aa98615e62a6226242c8b0c90c32c45b8a32f65ac9793b15a13d13)
(k 8 31 0x2ec1ec6f40f20c64e92e1dd250aa314a88950d62ba9c90e0b66187f3160fe558618e61565d85a54d4ad270cca4a24ac684ea6a4e44947327a575311135544f80eaaa88993b4d42acc54e449d471552b4468bb24a5789c9131322263e94625651c18a4e92e27c6586292711a578ad14613a4c851c9d1622d264a4a0a33153d0f228eae892976a58438ab92b157614c328e57ca18752ba4d42bcad22c15a2c45d84a9922bc9c89595616261a4e4f4458a1aaa1272c42895d1922655113e234910c31274d44d49908f0ce9284b9922b44685792227c494a31252ec5a4b68f21125bc8b2aa8e8a58ab2ee4aca392325e5749a95f23a2445449f14b22c5d83196212e5baea0c32ea9c92b1122726288d10b19c23cc925e1ec53c275272dc2c452caf1d44ac315391164ec4e87525e55852c9719623c9f055a26518439270de1ec348a313e1ccbb08b0ae2bc3989f2b521)))
(br 91
(br 132
(k 8 38 0x59153156112319132941ec7711e27c27c1e4c196926e2949594b0725549895d0b21b41e5430e227a4689f2e219cad11224e1e51d3442ac294630e24946884a17620849ca094a23cb387716642ca59570da19c24a5692e46c87097076184478439122343386d2bc20c15695912504c18b328c288504bb13ea687d0a52de25c55852a6658c5bc810e21f42954b06a1543f91b11e1b4cb13327a474c309f1064745687d11a5b4388671464c831a4205690a44c5186b0c61b44788332232c970fa154c906492e19c9391b1464ac9d0519252249b86327a6a43696906311e2ec710631645bd75047a7a5bd3108916328cac8bea7a296578632de2565d8b18921a428c4293210e8daaa12e1921d8af24e1fc33959176898b7898a7a27427c111661323e8291232242756d50427a169251562cc4f49d13e908a08ba932214215130bb18c2153d15610e34921104c5)
(br 147
(k 8 29 0x1764ac429b30af10e46c0ee21c7f0fcd994a0af3449a9512264782b24cca1947272ae91d0d2694a531a534369250cace81fc8e94a4687d15d30c0ce9289a95a4c88591b25652c41ace10a07f2eca528c50cac84c9461f42ed132a214b294218550f64e45d95929a618a60be27244c2953558c368528ca664295510772145049921650c339562569084387d0aa1948d8a311a6486494b1021dc5994315a21433864a26294ac8ab1324e8a998d2865649297f0bb58c9984b98646c58ca5083282b389a93a2968683b93219c46c21cc31464944793307d44cc911b2cc226564c1b3a57c5646929a52d471354ac1765195924a8e98a0f62ecb1)
(k 8 34 0x28e1862645054b2bc51d5709948cae87b0c32ec0aa314af262a68579560760332bca689d26e3153157c0fa53ca511e2744c9414bc2bc55d13286518b78970194a558c5d8af3451d08f10250ccc87b282574319710e219c294792a215e4485293214a6586d0d11946489d0528ee2ccc50fa14a428b49514d415e3183d8ee898474ab0c69785d8af48c144898c91661664ca9e0c64acac8b8a96618578991865889a89e986a6a661860ad2bc598bb2b21dc8707b2564e8629130da2cc5699228c978aa844d552b22cc4f98a2b5710c326a5882bc4e89f30c631530772bcab4840e62f6898aa8c6a09672c650c9c94b10a2ce4ad4f16626a2c4a594f34457d3303194b1a45559d30c2c6325310d628ca78b15343441e4c330a19ca19472c644c44d511764846489d2724cd7111325e34e9a89cb0657cca94d4351b)))
(br 79
(br 132
(k 8 33 0x3f9924a9892fa20c3e91d2ba5544497524a0945289d9a257c238752f61544581c43d90e15f2542e8a525c9084488e0e2a38672ec21ca89412ce55c2a89d14a22c8f01c4c92549b9311021f444ada24a4c83445292e568244711765643a8d11661444088913a0ee5287d28e264a3038956095324ae9212ea5d8a1a661f4618a532c2ba554c92b25d4398751a2294294cb08722d0b052ccb1fc5d9252bc0ea5d85d94a4685982989715e57c4785528cb78438a32342248b034a7a15150c9893d2ee5a49d90e5d80a93a2b2504469552625c43a8210d26d4a5029a7a1a4b8a6613723a1dc3795157c9193b2565049e933132274ab0c885d2b2af92312b52ca08692d20deba82e8875b4b88579562ea468991121d4950c30fa59c3997728e4dc42c872765c44f541484c5)
(k 8 29 0x29e4dccb28209d99657ade50c4289d1660f64acd1045a6a1dcb893d2ba1f44b8b313a5289109d1326183888b3242ec4d4af55c2ec554cb07f3441fc990fa51c9d94152c1fc2ed3514a48ca18a58c322c630d11769884e8388a590a1f45292b26a32cc30ce59c3783a8770ce55c1984f0c60cb30c871162944e95e2de9785354128c30c9931429a4b88f1961ec0f24b97613c3a83eabe18a458ad09718657825c951165589a9432c4095a7a5e49295d2ce5c428ad652cc313d5dc3c8912862b45887511a294afaae14a1f42988d28c47448a5e1765ac918ce02898a264488750fa214928b157d310468910c55049287b26a4ba76998082224af0321d4224550552043d88f3142a2154998861e43897d2143250b061a6a52c859512b257462855a9a1d42a93a2162745787522c3148d14128c4d4ad1352c521))
(br 97
(k 7 21 0x5581c5511565d92a2641551d0a220c1fd250fa11e11e8e95d2661549b82d1765289b96f26665820c1c4bb25489847ade09554c599090da22c870a21f48e98a0a520c5da360c526a1544a84514a224439064e88491d2561e4928d10fa1832824a94d16211c8e9250fe4d4ae8ab0c55bc998534558832544ac890f211c9732c09c3e88923c4ac62935274314511642944e9310e2144aa85293232c91)
(k 8 27 0xb38cca6e68c13560cbb88b2da24eaf9512c44ec9c98a1165051b0a50bb46c8d11d1a24c87f0b126a46c3154b4bc8703d0de264b31675ac9582365285b35e61c3886715a25c9290e2646895d0872cc1454b2ae244b592b15c50462a460de32c68a660de4dc93aa624e2ec568912ba0e4388d10fe23432c4c89d0ce345232da535090a890e9084d44d48f0725549096d25620c344952a212a6581d533234b11464244484d4cb2943f8848cb1091c44dd330830645bc848ce06f58c2b0870f40ee458954e412a5187729419cbb07511a4745286725c1bc3890928253c33a4e1764743488932253c9288b1914e45291e628910938de4bc9095d0ea4249c93a0fe0753449b8a513a9a88d264ab))))))
(br 147
(br 99
(br 100
(k 6 20 0x10b092a16ce898b2a6cc3487f29650c5d892a76216216598b1976544898533069784d52f53c24a4396e25e51c9d91d21a50c4286129e8d8af93b4cc2943d94e2ca21c96856a129189084e90e4ecc308710946d4d)
(br 97
(k 5 12 0x8d95e2943d88d90b15e26aa587b264265250871ac21d5911b5349d921)
(br 91
(k 7 24 0xad13709a91e80932859430b22ec62843906132869390a51ec264630874b410e4c8631a28d8918992968e843899202574a795e2c21ec236808d121cc29352b228c9babe2be9984bc30a6a14a5d92d0ad57441896aca2149989d26c31496951266584b69411064c4898afaba848564bb12f42c3d96f23a2bc3195f136928b38af0854c4bf96f25a50ca79252b24854d)
(k 8 27 0x15a28e614ab9612ca4255f30659c62a160fc5393917f2ec5752315e4744c50113146c07b4bd2350c2ec4bd434ec1ed4f0854dc1bc60d0b44c4c4146ce8bb57c2b91318b404a19390b3184a79a11233148e8859a215a2ec4955f23a5ec9ba062bc53ca0a362064dd3b21c2fc574ca97d2be46ca589131a4e4d88a54c42954314748c5951d27615a9b94d05fa620d4a18d323a9284d4928c8a165298a10b1e42e83a97e474a19232362950121a2140e64948729e2149789d2464e43a88592527640c9788524424a9793613a2150114314323ca504b17e236809091bcb308094a26c4bd2329c29446c8ea6a4949d89b2bc99))))
(br 95
(br 98
(k 6 19 0x409862cc4b883274a887b2060871324ad1b1fc9185045944c4ac8995628e848558b74746983e88ea125189584e986578a09250de234bb)
(br 145
(k 6 20 0x21a01dc872122b459166204318ca2442ac3a93214b5ed1318323a504ca90934c2b46490923a2286492a13225444d5d2a64b4c35942ba4c93b32a234af0a72ec43455)
(br 142
(k 5 10 0x1350fa2445692d08da6ad28194b7206494bb95359429cc30c91222a88d)
(br 146
(k 7 24 0x1090fa21c9d87503ea264ec3a87b4ac48856c29a164ecbd92b11e4bc3996209d2dc488a33242444e95650c5384887b16e26a574a694126e3384f1461fc618ab192598a18c90b3244408b140c0ce2f23d843a062ac3f8892646482296e10e898a70b323c25c410ea0fe2a864a5a11e2dc3f94b25617c358ab14e418bfa8613c518732b44bc52d472bc15e898c90af174bb)
(k 8 28 0x5589b92b20252c5d939286114bb9095945387b25e156869470b130c21658a3615a5b84a9312062b4c693929a0f23a9092641e4af10d0bdae657d310ab5044089526e4bc90a262343323c8630b30ee1c49d10257c194d312a5443f832912174468619621d4274ab1461564bc4a8b129e14746c809865749d95e2565388d9411666a45396727657ca7a7215e9682dd131cc5d8438b31764ec3a87b34a4dcbc9512362349694f12a2c49587314e2acad098a024bcb691b3365fc5d92b15681a6a0af1352f25586b2763788083888f254c314615e468caa1a14d1bc6196e2823a8a6a121623e8aa13a30c3e8a312218625ea7847a264dcd292a0faae84d51b296534ab95312a51c9790b2ba2ac5d86112e122519a557c15a4396534a818b2881a6a53898937424c9)))))
(br 91
(br 133
(k 6 15 0xb1106136568a503f8ee0ec5989d12e23c99089a8e6286189718a56490a562262b4a795628e404a312d24a52ca895d0e616656a5e1015bc5288f34c26cc9)
(br 137
(k 8 23 0x6517621ca08893161a226a578b38760d6808b3ab20d43c8aea62528688af2c4344851352721b44d8350ca4ac428510ce20c611672d2484a88511672154f1414243447d13523c26c439862a21a24bd5d15d2bca78ae98623c1e8688da4c88086515d2942569a98626cac86710a2b49d0592021449989b06523cc906d0691443393114a6146c4c3132628a584e84e84c8fe628d116225607f0bc3b0ee5286289eaf82243e94a2744c95e0a247825cd10b256817cbb07d4accf8e6062978a38ce0513141443e9610f22c52b0ce296618d115aa78318871564bc5d86714664a4a14f2a251d3529628eac9312ba40460d390cd93a9985795629e4685786d0c64c84e92534c4949a85511a25c698ab15e26cd10c52f62c49992b2ed0d)
(k 8 26 0x2ac3247b29e1ac4d84d83790e13c4eab20de5883f96129e2ac5f1312bc4745da5e2862b48ea961569b8404a38bb15e265654341f46190926e264a09393141323445f306674b995b0ee4dc57c13268946314af05f61c51c8f028cd12656715f48c535090d11e40f2b394e0bb28651c918850fe439861a22a29a8de2be29a25a8e93928e43a9e27230c8e9b334e66cc794d2c65049a97725651caf8af9a22ec5688f2b6b788695114a296989431472bea7896a9a264b10c523a4352f46c90925)))
(br 133
(k 1 0 0x0)
(br 75
(k 5 24 0x2ec0951a227471132244808128ce5795663c2bd47286256314a515a214bb82acaf34c5187b1663249d87f)
(br 83
(k 8 27 0x1232544eca50de11e61ace1dcc7953059d990ce5348694746cb31236144c83f90a2bc558d10b134c518474a096d29e4e48094a97861a6a29a2b4559530f23449a92d1469b82acb30b130d5904c52f20230ca52a612a5594d21a3249a88f1465d92b24a0b48b252895092a5e20c3b89114a254b389b0c6648558fe1f4ac84a9661664288f04791b1364d4ad88313a4ac9b94a1e43386329a234589a626423a4396528e1a44a89b09d2945d9a281850cc92da5648e8812ce23c3e92b11a6144a8b11862bd21)
(k 7 25 0x489621f48e8671652621314d48f274c32be13a4492311329a4745894b11e186689a713a5749198d0de4c89a9364bc28e899232940c352c9930626c3a89aa5e5649096621a4d49591334c30c26d474944689c860d132c64849794d28e4ec9b8e24745289b2466286286290e4dc266434c524a1d48095651830c4788d11242497a2611323c3394d23a1a4288450f2504848891dc688558764ec5986324626c3789114a5d898899256494ad)))))))
(br 151
(br 87
(br 144
(k 2 2 0x8d92b)
(br 152
(k 7 24 0x31a29cc392309ca3663c5b8afa9eba94713a2be9e97915f434d89991235742948d88d98e5e4b7b4a2362365e4a3adab185291b27aab8ccb2a29e5ac9c89d31a29e8694730e5e4aea9623a2d6aa91a1a25ad350cc92b4d54113931a62925)
(k 8 33 0x13957c46c31d6f11d1374e5130fa528ba9766544f49503e9a660c9b98a50409cace89aa25dc688cda8e2da505692c22faa789cb4a2fc17689abe11346d6f1661a2a993d14e4dc4f9574d42949ea762a20a531c504ab1a629cdd9a52d65dc4f95f1664dc9d9972b6344a996f4e44e5232b216f1cd1d0b6a72ab88d9766349eaaa13953c4753717665453c9f12a54c9a88da1a5c4ac93d15621a9da5a2261672b64f513075112aa8b70751f4bb8b3ab253cbe95f4e444d791232aa29cac87d2765f55113e2cc5550d32a4b55d12d18f11b544b18ab16eaa93310d4e45ad3518a584a09592a65754b089853a9e9993b2ae92851d3528253c34c26ab19561f4868b31a21dcbb9712be29cb7a72272ab85ba962365d886ab248c9e93b13e4952b)))
(br 150
(k 5 23 0x50cbb15664c648a31a62c4a588da664dc48cd10ea4e4ca89ba762fc9a95921a4f492895)
(br 99
(br 144
(k 2 2 0x50c9b)
(br 129
(k 8 26 0x12614a989391a614a378631025f4a893d2665d42b42e83ca4a28c9913b23450c4e4631a614a1fc929752024c94e14a554325754d429c324234ad4ec2a8d126ab685389ba764f82953104d8632942991b2b4294cb1013444e93513e43850c9894a4d4af97614b4d4999252bea7862c1bcba9394ec3a95f294998d1564294294a311a2ecac8692da4ccc51251925f832c929325ac5d82655126250c60ca7143664a511a1322b4469312442a23792561c2649313b3245d4d1022abe4ec59a66166c6898a722a221c9aa361552b492a9612224a5697e1324949998a13b55569474196224488770fe378931321c414a53c6f0fe4cc4c88f2b4238b69352fc2b49b1a234d13)
(k 8 30 0x2262dc4395f2c25e4ac94a27280889814ea7a3634c9ba3a564b090a272689411134f42728d9792c651ca089ca2698844d392e257ccdaae2aa2a9431394340fe24d551a643434d132863a826d753121d45395f1a639838eaf8919323244797f2d253d1d27646cce97d286435331131234cd6f089a7a5a4438752da55ca08d2aaa43498893286ca8a793b2f21cca99592862ecb793d2ae4cca88aa8aa8528754e49927a2fd13155504c502fc5055544ca89b14e4999612a629c1bd4f27a266b794326e57cab9314d444c272899352b444c8d1132ec4990d2863255d0498a39662b45f8911762dca8a361cc998c928250caea962964349aa1632a48d2513d15929621d1d24a504a79432da55caa9352c64ec9f)))
(k 8 31 0x1d49a941137264ac8612ba23a5bc588994e42655711349418c648ab236a589293e20624a8e8fa2aa2b440c751134d4a7864abe4e4a1a620ea29e8da462362c44c92a09f166c6975156274c513321a274aa8512822643f95d04da6621c4e43b93218d130afa66a7899aae28295834d131663145692b13a264a78a360c5543245f89d266a884c87d2e29c9a90429392651d13523a5289c8852c24acabb4a28e5556f1353441cc4e55529e5c4ab84e55518cc6a622264cc21d8f2ed1b0688631261c53915a3244c9252ba1b421c9d0ce26c4cd57246558528990f24344e88d90e34c51979266132a08ab2b250cae92552cb70a52aa04f87d2955528e50ca9a625a4338bf13628c46c8511d58ca788daa25645589aa662365d95d2ae40c4cd251252449d89529c2dc9a90313a254ba9412ba49499a42081aaa2746287321a2149a9990915d4b19474c44f92114a55d0b))))
(br 155
(br 99
(k 8 28 0x55408d90ebdace4e446cbf4742944288da729884393e2d6b784293929aab865aa22d6a7857a9616eb185ba6a1554748da422aaa9857a5a2962bc5294d0d661821d4b2be2fc398851864d44f9212de4b44ba76242242aaab223a4853d0af9962744c8850ea50c3593118652c9694d1469984c46184cafe5448d88ea9e504cea7248446c46c9923a52c19cc314b51c908c1992aa890a7616f29e324618a312e5a5552c646c90a1215e5f82649d8ad46c6496f2a22944c4c34d44f4a8a668989da4a2d20c91369288494a2dc458d10bf52c61a5a2649195126a2964251b15f21489a160872865b42fc9f0bf314379834ec6596509da4a4250b27254457c9d8bf2ca4e51b09894a9a85fa2613e538af94b51c27d2115f4cd03)
(br 91
(k 8 25 0x13934c1862bd711a6344aba262464c88511d59444d3114623a23a4ca66123474b18a32aa11d48ccd8992c65b4a09572bc25abe2264844f5331669589089b12b2be58c9e8a590e0964ca264c48e93342428229c688852aeaa9091634ac618a313652d8326a16f68c52d792ae6fc5387f1135045549ca6261c99857a1215e918a5a9e0d3094429315c426a6197e63c4ac4ac4ad35504d88d11625e49990129e26a266989925bc9cabe15e0e657d552724c4a589330e5c4a196f29e0e65f8a394b63c264afa4624690a3a8d82beaaa262729e89d2ca4c425c8ea4229c2953311d1944cc6990a272404908550ce1946489d28c9a8bf2ac5542146294b4250b0af13357c4f93930e4ac21d4f12e564559094b410a28ca58aa97e2bc4c54146ca792d1624d4958d127a56499a9a29a264424d32b22c49191d2c64cd25)
(k 8 27 0x458b6851a3a5783d028cc5306559234e4af943091162698254610e634c1554b23a848ac9092742550b29a1990c2296278c92428488707a30caf92b23a55c39a4a2769a8698a34b414d1844887f2643a96f28253cea8890a36f42a24c8770b228c488d32bc2bc8d14e07a5684f0e631a6485688d2165b4551652745552d0990ad1546996210e276474c314629c9889d8e657ca090b4d51b109084b4a324c696518a53c4e92b52c4255f13515a5783aaae1469c861a3a4b8062ac2ab9a54ecb48912ce5645a52b2e246ca096d424a888589592518a36e4f8ab2628495955425655a264e42f2af94f10e4e4a5a7a262b2892a42226555531414d503)))
(br 129
(k 6 13 0x9d84ec994c42942953144c475390935fc44ca7a3629e2cca59433245ccb494b27c18a98a1613b4f49c94157c4ed3309f18a4ed21)
(br 133
(k 7 28 0x244aea4a5c4ab8d11321840bf57d5d2c63249685faea584a084395948c3089b0bf4c45b8b7ace10e9084384f1a45557115724262a124048689093144c5c44c8b330c5949aaa225a2dc4d8369865c462913132a589a9932d65048090946c50c85)
(k 8 29 0xf614a05b95f4245788b27a9290d30a5d5592cac3821c4f4bb1161c4aba5a174468d33266046918a5442985390905e53c62d6718a55d710c915a5f89915d18430cb2843a629c86190a272272989962624e46290d07555492a9618a1666489d2ea9088e9350c1a869d86f1434e4504bf15e2828084390130c14e519212ec2aa34886ada584a0a968d8495592fe4e4a09692f2584a79852ba246809510ba2344c88f21a594a693518a50c50ca34cc2bc4e8c32de5ac458910ad3245182728db064c4ae9252942bc4393608f5054b0a7b921a2c39254ec3129e91b5c44c4bf0d308da724784ed1b53c5f8b3ade674b89572464c49e95d24a4c8629692a23244696b136484618b72362a2b884ca822ae989652da848c38b890129e5b8754cd13)))))))))
(br 105
(br 132
(br 131
(br 103
(k 7 20 0x1552424749994711d20c44c0da5089b132a395726649caf0c51cc1f4214a12e61642a9550f61ac2e4ab24451c8112122c26cc704c8ab98a5c86b2aa23a55a4a0ce2147913923c13c59ca11361ec1d96310222ca30af0d22e4b715b1212e4a7)
(k 8 34 0x4dc18e18c6285522e1fca51169195f0ce2143d89710234441825c912e40fe45d2315e4cc9e97648432c215230fa3445c92129c51891917117172529211064984752323c03797b21c3d89312e65843902344ab94a10e328658c64f43389b1161dc3694311a1fc2088503095e1b4a108b22e49c2469c9122643693327a628a1862a3a284579721722ec488579421ec8ba4219615e50c4b92754c3394608521ca702ec770c65088b14a21c408991a24795604398a528912be2e44946f2d24cc3d92122e3454703f8a58af0b60fc2798724e4cc4790a176899210f210a3694713320c3e94205948c18d3d282574b383fa5a1966383f9760de8b94714720c89821ca30f65fcb796311e2ec37a4e13d4b5332943444848949452c4dcab26659c909472e4b7))
(br 139
(br 98
(k 6 19 0x1fc4cc5551331c14a9e93e24c368998aa9322e4ab1395241729eada2cc265831372242942949f59c44c5f05085090a4f8b318eac83f88daaa17c338bb16659c498d61332ae9e99e0970b64c87f10627cbf0cb19e1c521)
(br 95
(k 8 27 0x4c8b594701c531574c78b348c95825d2b1552629c9034f42aeae9972725053b14119f4c51b04e53d28eae843abed08ac9554dc4dd691032269394a1551312ba0f6ab9374f4a519e22c3509c86384996513716459959244b48afaae2dc5caaa5c45554313751c49c57d316844c45d8baa729e94a15727246c938614c48319ec180b74c4834f42ec612420e42688b1140ae8f62ed552942e89f2da0e248c93aea484538992342864dc3f8470b61c42e9571065284524e306538cf17b4acb688d1555d44b8b71324848915d10255c9388331a4c4ba8aba7a17490af213e2caae8fa1472ae5042455527a2e4419271761651a52b0712244f4b72946787d4b45954d)
(br 144
(k 4 11 0x27c7b26e44c638509722aa5584f96e32c53865)
(br 137
(k 7 17 0x2c62aa0dcbb33a5941bc998aa93e5a42d94a27a5544ccbb13648cae895aae2665e49e96f0da26c3a9562564896b1fc4cccf1372624cc19e42aca2ae9e89ea562ec4585b91a13d1fca50b721cb915729a25c5d83f9726884f52b0851574f43a9721e4658428da2664589393616e26c4513e4c8a39692ae156a68ca172264508cb27227cc7)
(k 8 26 0x21c9995f1562dc9f01fcb321c3c90a1764685b94e0851ac5588b13625c3e89114eb785b86a0d221c4f126114368cb18e508650be1490f25742fe5a4872665d93e0f2b784f47906929c4484f644c18ac88759c1c45325a3444984ac7f17627cb493325a5b81fcbb25c2dcab02ed3d0b721c7f1ac5949e85b2ce10e5d99604fab24ccb72de60cba93125a51c488a70d66394a13d06b112528fe24cb90890b71722cd3d1961949908d099156438890ea13cac82ec5253d2d22dc2dd67106439331661666394a05b5541e88b2c6114368550a52dc388772da1f4ae852ace24c4d8b31e44cc2ec912d21b427a5d89b1fc3289898e2cd750b494a1c49f1bc12e10e2e42d8892565d8d12ce5289e93227a6385d94218e498ba2560538ba2aa819332e53d13d5d4cf)))))
(br 147
(k 8 36 0x2a222649498a8e4ac31d632721e43a88f166091aba246c29612be5f95913956ca59950b9594988852ea2869689b13b2ec4188b25612b23a43a0618ca990b05997e4745da4a1d42fc309432de4ac418bb10b23c2b9530ea1bc970b30972fc5d93318e15c2646329c17e63a2610e55cb492b24a28c998c72bca509297e0bf31c418bb142528af314494488750f64e447a9a15e0ee4ac9ca2642c518b32ac62c57d4b2ee60c478a10f614a8d94d05fa561cc5096342c3392310b2ac484bb08d97e8e96e0b929652448a4a28cab90b1034ec475690f22fa909511420f28d88dada172a694112129a56c9296757424ab192b0f2505310b9116484b69591225444d8a114b2bc2e54d23623c538ba085972b19410c623c3c8bf15e398494b94b449462a6e2ba6146292b4e4cf)
(br 155
(br 103
(k 7 21 0x2845bd4b16e1543989097218a9c8a687a2aa5fa365644f9670751464e4558710f631c9089596e1462049f0c52fd130c54c416e50a5a12e5442f97722626c3994b2de4841fd630a14e4a398723a9e842cb30852e48e9212624b4638bf24427ac2a6618a2269e92d19452d25)
(k 8 32 0x85146091a561fc819532d656c9d8932bc4f94a272ac813e6394a65895a965e4214671592965e49d89b17c265310a71324885b9662de52c579720af46c75242aa84cc8598329a2e4b72965aca994727624cb795b24240d3d10315e968aa88d855294b6959266484c51234742bc628b923a60c9094b26651c959234941464f871028d5115555ca5a565287b08b4c49091b2720590f627c3894a9182649f09f28c6709c8b227c9187f2066fc6288124c256a89392dc1464c8615b427d7d055d3b4ac8987f16e4853d11b18a8e8165552da2762a91d1265c80875bc9c873276276819132e20a748c8190b27644c98abe0858921cc9d94b28e439122725194a0b43eaaa2aa2cc85a7a5f4b691d0a2488aaa9a342081a765287328655453abe24ca693908247457a5a5f8aa8aa93944cab))
(k 8 31 0x27c48455d3123a1d4ac8890d622cb288e85993d15521c5052140c96a5627a6387909c92b262484af099314aa8508f68982e51b26c2065089907655c298b327c46c264c52ce4b4b89462969999e16727ca5095932103284b390a57c9992129c46d230c550c33c8d8852dc4c50b05b91b2d25ecb2939266474969590f222c499491466790b24627c4854320619e598a7256378918c521644c3c8af29618e5b93305b98e8d88523c5d855411d014a50aa4841196d2624b4b2a861ac4598e2e4bb96b17652cad92b096534858af27a2ba4c49e94d19e898b72fc29429513216234294a107a40c3c84f8aa688122184bf0a52bc2949714e2165c98e18e13e2fc9195d61cce8532a618e9894326427cac9a22165b95b2962d652d330454ac2e4850d22ed25)))))
(br 144
(br 98
(k 7 23 0x1562c415433d4709290e958b311e2ac9c8bb0da3088b844882468928e61625345f96d1f42ac810af24c2ec9f2b20452bc284284af1544988b11a26c3e84f9024e8958ab9070bb5ad6d28e9e88989793e4e450ca11769a8b591714642ca389f14730a678bf18e5655504e92533c20c7b11a4d4558bb2aa4bc2c4a306d41c638932b25c81288b24e0f43988725e31d1d)
(br 92
(k 8 24 0x23a25c08b244558870ca20ccf0fe2cc508f62ce5783d8fa19e228244af0cf25c530af0fe468114cf0cf4d49d0ab0a61643988312e2744952b08a1f4508810972c45d88d01b49d88927a28e89af29281bccf5048d87d246614af23a3882ac578a11024bc2291b2562b2ba93533c1ecb123a4984e8489164ec1484e8de14c2293507120c8e98e23a48cac94e25e2ac2bd2728c1431c52511a0912c4398ea474539351465f88392309724e1bccf14e2743f96d1334744752f17e564b7)
(k 8 30 0x750388a311e3a87b0af31ca185790e1cc408891849e93713520e538598de67897857a6a4f8489161f46581072acaf1d42297625e15e9a97e2764985e46d25e4e48e85d93a29c19d370a12044f8792865b8b693d1265cc5f86b2ce2cd1706795e2ec8b87b17e08f44c8390b2dc2dc7d08f0fac583e9560b722e9393725a1443c92b0fa62c3a88314631c5f8d650c28cb312626d250cf2262bc44d071071f444d5907d574ab85da2eaa8939071464ec6392f19e16e5f89b0b729c4985b95632867819e5794e20e99a6a2ba3e857a5607d23a4dcaf1968983e97e266ac8bc92226e30e8392f5542ac156898ea4ed170538459464889b13a1cc5f8b705d2cc3e84892b28e4dc3995e4bc244bb0cf5542cd7b11332d250cb15544c598a723a0da244cf26a28c5b90b27c50c49d2523a4dc49caf24641c59c6793722e89844cbf136544859832b641c26e8999e4bd551e4b1)))
(br 150
(br 78
(br 154
(k 5 16 0x15d4ec868ab16e27c5d9072024ac979632d650499903)
(br 147
(k 7 21 0x928b922e24a13c4394117255c2990715e52c9585983728ccf0588e26885194e2fc2fc8f14127210a8b8811812e4b70b91224bc358d12fe2fcc71a52ea5049599507d40c2452511618e8b8b48af25c31c7b1562be8586394e0971792ae4955f1762c8158b62e4478af18e5b8518830b124485a0e52901)
(br 157
(k 6 22 0xba92304e4bf09e34467c5f90d2cca51721b45584e4b4962284598ab0da4b89b13925e6784f90e8b867a6e25e578a709995e428438d106f2fc2fc9f14e6382944fa5e4785291926e5181b46388f494689410bf4bd0b)
(k 8 30 0x19e21c5f8c704f85f8d65bc438851362ec57d6345c538cf15623233cb11251b425c4f94d0fe13c5388518e4ad3328652c51d0321646d310bb41c4f41769594b0fe67c2596338a46c9c88921641c9294a33cb709f2661d41591b0da29c9e8b71254aca58af8d142c27d0320e9b8428d114a16e48d252bc2fc8591e24a2e44d93309b41ca30494bc45cc58910b28912de40d3d13e504ae95b266494a194d2962c44da6231c3d8c19761366789b94d2b65449eac61768388f12b28c19e58a5e0bb41caf202ca81cc49883116224a510a1fc538a393e18e4394d014ab597e194b188723652c8594d14e9892223c5188195e1d440d2f1811228384295622e31c839362624ac8d8bf22e27c5793914623cc096d33d75))))
(br 54
(k 8 24 0x26e4748390b11e6795708e96220665a5e20e4589d89f2eca083284b9968b85896e1c41945191728223c29caf0b12ec38a4e0ea2dc518af20e22e65a4a0cf2828d88b0de5949289f20648c2bd070c61c4478ab0b145c49cbb0a32dc890474b132c57857a4e9883e8892764bc5089306a29cb28448ca1fc479a20912bc8505794e27c5b98e0fe1d48b9312be22e4287b0870fa284588890aa5b823ab28ab344a3137554146839372aa978979432aa51c859231272dc8ba4a0ca9e893853a2e9d8344a331c286aa8a3a4e0ba41d2f06e2dc52d2b1062aa8e89b91d18c29d3d33cb9)
(br 154
(k 1 0 0x0)
(br 72
(br 92
(k 7 19 0x2c4204850852cc1ec770b157c3784d8fe2844bc0d5072ac17455042abe3584292e0fa1dc588a72bc25e4294b20e638aa8752fc05d164cf07b18c5d89b18e21c5085517e22c4090610646ca30b125e4aca192306a1944287f08529c5790354c18c71)
(br 88
(k 6 20 0x4b83d9472fcab92b23648c9789b14e14e52933014c9f4bcd987711929c67cb78a726658caf91b4c44352712e2326783d8ce13127d0304eccf1ec9889f2ad1708717e3291d021d1b33ca309b996578494cf16b47507)
(k 8 36 0x4390a4cc559230611ec4f51719641c4bc4393e15e2ccc711613e5d84bc3293e27629c399932de184a192725e40cbd95b0b64386b0fe22c3789713d13b2864cd2f2ec14e4f8af59c40c5391214e41822c872ac0d66391e18e1fc9895b1162ac99a6e14e4c44789895e65832caf1662ec9b9652ea4aca19310e21ec4b9332828d88c9374745044e52712751c9584fa6e13d21ab896733e2ccac8810cb4644ed5718d13414c6919713d31c7f25e1534ed030870f693a2e24a4c48f0c726e5391d2fc17e53831d3b2ae928611a749c4592b2c62ad0b08b12f24e20c5d96325640d2523a28e99a96065a3a4394111d57c22d232164ccb391727a8394a087504538a3a16494838ab13b27ca30c704b83993e31ca50f619cb1a2e2143185289d97e16ca68670be58c438831565386395e1dc4591d20e26cda87d10233c93)))
(k 8 24 0xb70978b21d4578890d11422dc1d4af102639330fe0af4bc9f15f2762bca310652828c5096e838930af2aa678528af26c55c5b8c72c61fcac92f0b718e408ab0ea20c22e9c94241d3d0a12ec14a9790719e2ec398af0fa21c18e4094e8e89785399e15917475256049294319070fa1644b87f256344d890e2bc508ab05b2ec18ea38cf49c14e5282490e988b593347441c559462624cc3392f2a22668e8832dc0fe438cf29625c998af1272aca888316e13498b025c857ca52d21fc294c713619e20c5c94222449c8b9232361fc559394bc4785b97626e494af0ab1252e4a30bb41c2e44bd270de58c1648729a1ec8388b14617414a4bc592cc0c2938892bc408672022ec4d9a214a2dc9312f4746b)))))
(br 156
(br 78
(br 147
(k 8 25 0x2625291357427663889a5e1cc5887d0d2abac69322d231c4912f17f25e37a660b297e5d44194a2c48703a9625583794629a838438c71ec2cc451972260fa3198133c1a5294ba97e2cc998cf11626c2953b1761ec8f02594d5d4be86517e2a84c40fa5a45922650c5f88f08f2cca518e284b6901574b7046cb72b226d5d1660c7574af2561d45d8ba8c731a33c3e94d644595692024285283a99e14a8d8528cf0a557c5fa2e0ea89a1a063a06134838cf2b6ae89da464dcbe94155c176a688314d4ccc50b3a66256b48b38a8a821dc2dd2b116898b497e2ce638a8a1a266a482bd1340457d570c740d35)
(k 8 28 0x4c49e88988da6255ca89b52b69789e98a17eb78af10d5a4a582aeaea6256d5f16950c2661f5132dca5062a7a46d7d06291b5f4cf1035344c44ccb9a264f45f92f2ba2364c4a551c2c4578a52361f44ed6712f56c808b329250c4ec58a1a3a8898b385995f18e51cd38a7326988b72868b8a310e56c50cbf18346cc0898ada2bca5833d3317e54cbe96929656cbf8c55644c55759444c314a51415945f95115e40d2b19d1654c43a898a064bc52a6e15f574cb8bb3221d44397f17e5b45794913150cad95728e4049593718a44d230c716e2bcc18a528e19b5d52f24683819d51d733621fc51d5b2f654451d692765f4a583aada28e80a262fc4bd0321a524a192b2be55d35))
(br 60
(br 88
(k 7 21 0xbb13214a8d90d10d5d429d1d27a22eaa8a316b24e578164a51162a81d4af3442fd3713111749d331332aa2444995715e27a9b9b31464b830e9395f2564cc9894a25e8e8998aa1a29b93d126264295552dc4c445c97a264f88e897a4e2aa8984533c5b48d860d134bc538bf2aa524a197b2be55c6f52b4d42ec2953341c4f4488ac92f2d22629384ca6aae81e9311241225f90715e33c5505b5d429d1d15734503)
(k 8 33 0x9133c8387b13613b2bc9922e44c9888b1261f45b821c5796e2266389196623a50ca38752968d857aaa18e818898af27c850998b36f48d899a3a9a8579961225d85bd552ea524519530fe56ca595f13250c434af0818b21fca3a62236599572c620695898a462a2ac846d175945b812ea183aa1ab492305f8a745c9115d2bc5189911b21a28cda9132ca2dc4d98e0992fc919871364acb311757cbaa4e28e4f863a6a22e31c13232d311665f92b4f40c2aa9134dc2ed070c705398eb58bb16e54cbd90712f0f641c3ea0627d1d08ba4e458a493d2864ac48c9ea622764c51b26a22e564b18bb1321d49d8cb2de89889a0e0ea4f44193121a1849a89713227c3e95e9994a0b720698897a760992bd1306a6044c49f2b21f42a8988ca31a44c838b70ca8e83f9122ecd1))
(br 154
(k 1 0 0x0)
(br 66
(br 98
(k 5 19 0x45d3311721a4ecaf9570de51caa91d33c598558b349c45d071261368d84f97622c39887)
(k 8 27 0x2664fa2646c4790713649c40c559331161143a8c724e44ccf1752dc524cc90d25e4dc9e851a622ba4389996e5784887f17627c5b893a5ec284bd0d26e41d1d05bcaea625789894e2ac45d3316e29a9383eb526144dcc6a3a4c84d93b1165a4a59592b61d4a895f2864dc9591b13d4cc1664c8870e22851d2262ac14e8b89710e5d89793310627c348a30e24dc4cd1313d474a896e176838ba891a2650c959373025a4ac9491b5545271130fe27caf9550a74ec891a513145c2dd67113554a895914652c49d07434a5028c9149ca69a92d6174c09632b233c28d551334744c53d13d2ec46c4c91d14633c6b16b52c51c938cf18e4048d898a9a2668e95544c4c44ca06226348aa8a12256515d08ba1a8994d1361132dd312064f445cb32aa17f2cd3b1130892dc9b85f11e49c2a955052a76598932fa2ae9889390e1f52f09f2ecd1))
(br 82
(k 8 31 0x27a5f846cc1959574bf9472de48c872c603446d430c62624f85d0aa95f076694ba93d2fc6145c9584bc998c72462ad1744c2625fa6e23c518a395e0af31d1d08195d22e23c4486512e51c9e86932cb18b318e1742fd1d29c4c48b065a5e22ea195b1554ac2a25fa2652c4ed5f0fe1ec44c9891d2ca544a396b46c2fd5713148c2cc6311322e998ab0bf18e47459a6e22c9902aa5fa26664ada5e25c4f94b2ce2ac499632b25d4b79532be17ea392311345c48d651164ac538b3286a084cd412de25ca189316254caf92314e23c8ba0e062cad92f106524590994c4af97e2bd5d2ea4cc3190705fa8657cb19a520e4ccc71164ac9b85f8ab29d270b318e5bc558a311e2fc538af236276aa95b2a241d0d)
(k 7 20 0x938ca20260491831899302b292f0cf067aba319231464bc5f8bb44c49d0d27a15646d5511322c44cc71d44981d4869371329993d11e48c6395527c0990de3289f26622cb14c461c6d4a10755ad1d08d92723a56c6389319e27c91899256142899011d44bd032ae51d3b))))))
(br 78
(br 168
(k 8 24 0x13d4ec31413e978992de4ec5f94a69cbd9572024ac4bd3d0e68985ca1648c24428e52a5e8d89589f0a6a82629014dc1f4458a711346c8094d25648d6d14d04654744d335941474cd672f622c558bf16e4ec4bc9f1334aca490118e42cab93713b40d35085091042d47244a52eaae87315d2ec504c50adad22dcbf99f18e29ca49574d49b85a5414ac4bc4ac8393533c479530c618e3d8b72862ec9da6613318e52a4626a2bcde88d13648c5d8c717e244b6a02938b28a512b122998c52ea256ac89f2d65050d)
(br 129
(k 7 19 0x14712f2e4992ae04f2e43c92f12624a598a395e67821d471722c42d9572945584394e27a25e4889729a2cca389e94e25e9d8ab5c42f6a38b90fe4285583896222e5988b14a4f84394715e4786944590b2b652cca97507e46cb2ae21224793524e5f8c6889a5e8382945586d1c45790710e25c539351071ec479760ab49d01)
(br 141
(k 6 22 0xaf162244cf176a392f2ce31d1310a524ca860d492be2e45d90b294498b288710a6b45d94b2cea190d0a54c45b85b8cba5e8b829652a6250cb2ae20753022dcca93149d01)
(k 8 27 0x44c4192e1fc9789285c8af1462ad1333c2ecb311e1465385186791744cc71132dc504678538c714733c5fa2e19e4388f09b28c2fc9903786d45cb70b1a5e23c4c8cf6ac26c5da0e1222bc67848a26558b395325eada4e19e4bc19e89889b1656cbda8e24c5b93d26254ca19574d463428c9396d2be5d45288f16656c5ba8e4bc6c4bb1332ac2ed430fe1765f93d1574c4b889352c1226784885994a8b8bb18e29c5793e0a711e1c4a083a93215e5585296e162368a198e22e9885245795f20e1ec3688f2ec4cb1a9393d24a27cb8a460de2e62ec6389732255ca09694cc438b199e2bc5f95f11e2be898a312751c9a94b4ec18b44c6392351ca48a12ce434988ab14e2dc67a160ab08742c83a4e0ab0ea939171228989313e0a715e9398e4ed01))))
(k 8 27 0x2fc20e999672ca5bc5f94316655c4990b10e524b692310708529c2ecbf12e31ca390b49c10e5ccb3a325e4b689313e51c8590352c48c49c8c9712be2bec2a8e55c4990b46c11e17e265032b62cc9199f32a2acbb949296978c6a0e42cb188b5542ce9794726695829d2343415544c3596d2b2654c4a5e9e94a23a03d4cd132566781771858d27a24ca52ce5644f49932a5944d8cf2861b4428b30fa53453a6e127294a084caaa5ac14a8da5e2ac26e52b2a27c0deaa94729633a939850ca14eae9592da17ea08ab17681863aea18e998166818af26e5291d25632cb997524652d3d29a4343e8cf4ec2d64cccf1120979552ba31c9e84a25c9b8b3927134a188ea0e1652bcaa9132e642d03264448358870e44cca192b1374ec41d1d0c649ccf05992720e9785595e24c3591a1022f88981c8fa2649e8de42849c8193241cb10ab19e4589397e504b9))))))
(br 99
(br 132
(br 98
(br 184
(k 7 23 0x8e8c21762fc4ec9d1662a28e8650ea2aa194a515e8f8ab93113a564cc8750ca898c18da1b613a899721134c4b19611c45249889d9752425645f89b4950b0bf16f22654cc690b2d25252540c1b4ac9692c219e8186b22651ca8a662a251c51d232621c56d044aaa5d43387113e2ec999692b22e5070a790e28d390c893ab2851c991a426517)
(br 142
(k 8 25 0x27843abe09e679390e62fc579120aa1ecaf93d06a1741e8b315e28c6127619ec18598598f64c83db320f62682982489f30e5f8871422ce30813a0e6641653d0d252841d830f681814a5087f33228c551323a815f224bb1145f8b315e24c4f821cbb1322bc5d2d61030e6176519121ac2ec612944843d8770e61544d1550a12ec4984d1662884c98315e2c9990342645296b3321b60625289f0945091a05528c5f8af0876bc3905b90e584ac94f29224c4f98313733c1768d91f24e2a81289f23449c750af41c1462ea7216e4c850a7a17e81ada07a27c398a311a2cc4d8ca0a207b4dcafa762dc3a8cf24636cb9)
(br 146
(k 7 19 0x2de27c14612e4f84f47c2992309f40c27c4c89b33c24d0708d51c2659911324236c9d13b28e93972132598bf15e1721723a8b316e0c24389b2ec2eca384f8bb14650d632465544396924e10eac84c93b10e8984cb322fca5)
(br 170
(k 8 27 0x19622e5b87b0d651c9b96d11626c469492ce19c678830b724c4e4971135644dc4b88727c4dca309b36c17452811721c8993d0de33c3f86596e236518b29c88d2da4c42e8c21462ae308ea11b2dc8309727c99034a3e27c2ed2322e33c5509f4842725d9670ba23c3a8b3a3650c9d89328e5a4ab88311319c08ccf16927c4f55911f36c2bc6786daae26c8189704636844c872644c4a31392fa16e27caf5b41844189f484a10b7a7a524518532062de2653111345c1464fa422de9184f85194a0c45096d07a4c4bb2e427c224224a51363988b22e51c5d91b08925c2dc2e4a113646c3a8989462bc6d1176742844b89f0ea1ac518534e42725b8a50358aab78bb1211d41b4971fc4c82262bc8747cc790726e2cca186b13945c9888bac616e8d85d97e23e4c49b94608a9084c84b96130a5bd8d33c33c6d18541)
(k 7 19 0xb1abe176c386926230eb98a8a8224c58ccf0bb4eca9a3e07b2654703faae524b08c3abe504c6898aa6272b79472768b84ec678b315e2e4c3a3e2264b84b91345c55c9dac628c096508d607f1ad074cc58c398b942c28e9895f0e62bc6d8932a258c6793b29e41d0311f22e22e34ab58cb4e458cb909f40c9d89ca8e42d3716304692e40c399722ed21)))))
(br 146
(br 129
(k 7 25 0x2fd0b15e2653716623c9894318d5a457c8598d2de5a4658f62ec5649b2d654cae965266484c89751b61722fc9089915f2425688f0a5474ac84ec7b2ec48496a8693893a260bb0f22645694f15e44c9ea7626c4f9552de24d07)
(br 63
(k 7 23 0x22c5645f53d2de859552624b44f53717b53c2bc538bf12654c1b4b732c4f5330b18874f45f97626c27a2fd0b0e632c358bb29e09e8968f93e4cc5789b5ac49d7716b24e26e4f50b30c1712b51f2664b45ad371365dc275954844cc0f6af8911329eaea0c8abaa19312ea4cc4d92d48c42c4cd2744c2aa4c88109e1944789b0c21e44b8246a193d09a24c3b88f13642d5d1024b4998bf12e4e8a736c4dccf02ba4f8b74f5632664848989e9b624d07)
(br 41
(k 7 20 0xc597b10e0b75ed2326228c4c8bd97e1861cc5c93136c4c499a261169693d0b4a8636c9e97524258c579772de54c89b0e2664f5070db33c9b8488712462649993d28e36d6b0a513d1eccb06b14325c25d5f0970ac91829d5f2461b44f12d5bc4b4b8aea36c5dce396b09e5f8a1aa614355d4911f18451d3122625a57cbe87549c1125689922636c9393d1cc4f4cf16f4dd0b)
(br 30
(k 8 23 0xe2134308391022242e47509f2b21325c9330872dc62c99a4229e4ec619b623e1063d8991221952713124e898b88599322043c86a1662ec750bb16e4dd072745781c4b915e2e8a190b344226859271b45c4a527a15442c13e8589111e5f8712c62c22fcb9137484a98cb0872dc21d232661726d89e8bf2a657cba8751b65d88f8b48e2554969572ea484659771b658ca99332ca4dcafa9e21667852a0e29e23c5f83a94a898af61c4f42255924209d264294790ba1324886b1721cc5653719219290a162b261850cbf48c5c44c96e27a5d82644ea864dc9ea9e2162169e92133c5c533032d8742c4ed5544c264afa0e49cad)
(k 8 34 0xaa8bf2d24b442d6f1bb5d427d2109f65428820c52a3e3a817e8fa76bd86714723c2924754321cbb8990bf0bf0c4418a757c0b347d0b55c50c9097b2aea78af94623a51caf9763026d8859962be998af2a62669b86da0e1325b8568c92ea2e44389948c47c9d99e28e2ae9da2621625caf97515e2e45188597e09e27ca7af62ea5d8db13215d51d131234cc398a516e26614a1165f8c31662ec30c631a22e4294c9196265430896b450cdb0bb2dc57c6122616eba98d0914c41cc244ad19230c5c8db2ea55d0b15d15a36a3e27626c5cd3341c246ac89720e624858a317e32cbd98d0da9b85d84495747cb192d1a23244c8db1724dc274b705d93a9983894613a2dc9b8af0e6554d29a14840f65d84f0944b4310c2634ba91303295a6642784393a12e5c88f86285907085a2612e6d88315a36822b8927)))))
(br 82
(br 158
(br 129
(k 7 26 0xb58e260cbd8cb0fe1368b95357cca82bea3b8662ca996f22e9d8a38b60b909b5fd5f4dc07f57d175d449a5a55c22eafa6628e24d1d15e2be4cc9b91a12d50d310aa8bd9a151ca08a72c6969752b25745998b2922643f95742c4dcbf13744c47551)
(k 8 29 0xafa3e2be8b85d96e2624d8a18ba17b47d1d0ca93b41d2d1392fc57caba162168988b89993118b50c54d0757c2d98912654445cc315f4dc266af95547415a1d443a3e26cd39412ee60c498992a6b18a8a260e626213e8f9764749b9131325b8ae8b72b224c998ab93345d2d15f2fc58cae97b42c7f1632a20ba2ec2cc6d49f13a2e4468f623c1e49913b24d1f09d87950c479992725bc99a5a0a0976a193b1a224c4785b1665bca9a2e0e24b4cb02ec970b632c575b513b69c2bcaf8cb544aba3e14c3795321c51813caf84b2922644b9a93b671ccf8af0e60f43493947c3f9572ce27651ca089d2ca55c3fa9e474bf17b2c622e99a6217b18b57d172dc45d3713b26289819651ca1aaa28cbc8532e666d5d2b2584b28750fe2b2ab8c935e67cb197709d97e4c43995930a55cb099914eaf97f0710bf1ec598a316e9682fd8b59ca993742d87))
(br 142
(k 7 22 0x1530b72be2845694f2925d523048d675ecb190e5544dd690b726450d1b09b4ec16549d392f253c2a831b0e584ac89f11a5d4aa9692fc49c48c2a97b2a653d432d24ecb8aa20fe5bca795127649c4d97118415a8f8a718651cb2a6626e11ab894629e9682a26d4bd89b142584a489bb1a5bc2a92d38a55559159594308acaea3c8991714ed0709da8e49d03)
(br 150
(k 7 21 0x10b12710359d4716eaf8afb2a246b88488b4a064c4919c92a626c939753065053b10b2de2169390362c24e858a3a061fc5701650b2fd5913155c578a1a6613e2dc9992315e23cb2957282276a18b38a349d0705fa6e5945988f26249d17098a4e17ea19330b74dd4f)
(br 153
(k 1 0 0x0)
(br 172
(k 8 31 0x4e4572e26443589d316ae8b88b893b24e0a66bd5f4e450dcd091aa2a39832ae5a4272a8947504e28a09236545c5b51a22843a8cab1a0ea2ec26b220f2635550a08d62ec4587b02a734da95738a4ea3e40c2ce47caa8a712227c8bb4a0e2c28ae8ea63c4e49d3262aaba9030a8a3e1bcb89a72a6635632ae5bca7a0e27640c839275e4b08919270d2a3e14761cb38cb48cb8a862baba893a160f68196f0bf246aba9224e42ca3093afe58c8398d09a274ab9a722e5c4a78a39230bb49d392c25e51315715d2a655d2311349c5796129e54454465b4e2f2ba8a3091b6e26cba90b13a2dc87141525651070a352537)
(k 8 24 0x16f2d2ce9271391fcaf89d8a3a1607a51c379231391fc298552165fc51c9c9412e693a8627249c6b48103fa865e4712e661d6513911750d310d2a86b88a491a2e22468faa223e4c54f04ed3957c9888d2ae504545713365fc64aea5f824e635172fd031392e659c49d2310b55c5f8a090b2ae9d89396151c51d1b12753cb4a2623e23e50d2711f5c4505132ce5cca30bf08911f18cb289917132c2ca9c87a2ba26a862725b9032262724d833a5053b47cb796311355c6487936a59481a162a62f26d45a50b2fcb8842cbf0f42fc9ca0633e8b9134dc216898ea0fe0fe9c93b2c650cc191b05dc89b6624c4f91f29e5f99f15e4ed370baa26b8846c8996b29e58c7f59c51d035440c28f8b72a60c21d5372ae53cc48af0bf57ca3a6237e63c4d859cba98716e4c51b57cb89390858a68f946aa85bc27cab87662c5d979276898a111e1ac4dd1712650caf94905347d07))))))
(br 58
(br 186
(k 8 21 0x4c84c88d122af85da2e51c4387b14615e9380d241ca127c6d9361424983f8990ce1ec5198733c49c4c9665c4858a386b16621cb39032422422be53a0e46c36d2708f44c234a30a733c4b449a166489e8388aa5544989b21651c2c693a622063588709b0de51846a925c440c48d2744c27c48a3e192368b793d12224c990890bb13149c5785d2449690707e24e2a8930f442c8f90724e2cc1f8af14e40c36c939321a52645d14612249d2d1245b45c54719cb9)
(br 178
(k 8 25 0x48829cdb31a3489b1a251c14e67ab244c578a30de2242848707115e5c88114324c8b8bd84da0e45c8fae20bb15eb88a70c644c6893e1390d251d2716626c8e899a7a4c849c8f13e33c8f88f9728582e49f08f127274db12633c598938a30f24c84f8cf42c1c513155224578649a2818538b797255d8713d22625c509270bb25a1b4b49550f647c4989719219c4d8cb11e6d8792b208b13250cdb23623cd39172b227ca715f08749caf07324e8584e8712cc7f)
(k 8 27 0x8b12140c08f27d3d0d65c48d103564224110ad2ae4e4989232364843d88b14e34846926236b3848a260e6518a793d2cc53c530b915a44c6d15e0a7234db13d1b6968cf1232e245c5385722646ce49a927a0af95a4f88940c2b45c91613d40d410a786d2b44891b0c233c598b91461e4a10b924c53cdb26c27c3d0b91161a44b83d0921844895316614e2b4898450c214cab91b2842beb19a215a468930a723c26c838db1371ec41d671266485687b2ae46c33903122678fe1421726d81d2da2b45983d8a711a5b46d8911e426ca326459c63c4dd034f4b795919e50446893292264b1804e9daba116b1a3e19e4c51b24631690848cad26e8985c87a36d0b)))
(br 184
(k 5 12 0xb78a8aba0c347cc296d2929c8b38bf4b46784ca2e1b68385cd4d44c18d1d)
(br 186
(k 8 29 0xa38b709c9c92d0e24cc4d88991b1fc2e52311306514d0b06527a688838408ca5248593140c26c324bb12229c598bf45c28d2708120e1c88e85326455417613c4988b19625ca10652e47f0a62fc598a30722bc4ca3e28e47c53d311a242c8b9336741212348d9132ae25c819a51924ec618bf1542ec5f8b315ebd8531965b49c8490b48c91365b8c21ec389270c92444c90b1a40712444092d166324b923a1ec1a85c92641c3387919623cb68bb15e2dc508d10f427a5088d1723243241ec389720f48b8bf194284351322bc5d)
(br 194
(k 7 27 0x9b28441c41d2123e46cb4951089292918a4a2e3b660d3b11f3444dca193b55c585410bb24442c9093b31a224a099e022ae8b099208a9695a2c2268898c2216324bf09119420e648e21424084489093727a1647b1021028583d155114898b31462dc245070e2284b909149c58c99)
(br 78
(k 7 21 0xc61ec5184f0ee20c20d270511fc2e4a70f21644784c91714e42c670c32cc9c85f8ae9721e43187f11e0a2538b325a4882cd0b24e29c4b0264772444187f0f61665c8be13d18c1e89f09e25c4188f27213e5f90e21629c8396322612c2d8b31b63243587b18649c6903f99240c9b)
(br 92
(k 8 26 0x1460c624c8984a1dc2688193d2164c88589f0de21c40c631063243389b30e1fc5747112419c810ad09f22646c449232344f457057484458930ee0fe4d84f90211233840cad20c13e5697e0731742be4f9222989e94252426cdb0811b651aaa22e0ca3f891a0e474c6937176ca8568911421c44c849072474969790ba6542286a1431422645b88d2a25748e93332a41c4386b23e9e8818532464cc46a2649c206839270d62849891f30e6d8c18a7a26ce88595559c0de2e8671922244190715e29c458711422345b8aa9b621c4c91d1fc21c351b409f0de2242e9221ac1c87f2164b43388312747464aca0de568af1422dc3d)
(br 76
(k 1 0 0x0)
(br 34
(k 6 29 0x2dc4b42be9b94320e44c3386d2625b8bb14f08e17446a7a2ba6188b2b481aaa05b9422055511a2ec9b05d36c23e42c8b8c32b42688927249c1e8312266883692615a518711920d20f44087f1842847917e124598af)
(br 170
(br 158
(k 7 23 0x6d827ccb2ae64ca396b13733c458c32b4408611070ba5d93b0c30db1fc679472764d8aba2657411d58c9695d2ae4f8cf26224d0311f16e58ca39571634dc36d1d0ad4848989b09095a818932340823c96119ea885690323e5185b98b2be4c4498db42c234bf)
(k 8 27 0x31a31a4b52111612ea889b19209b2ae3489a568931412765444d88ba628995d0a203b544a185905a20c459b51260f4134c91e40e64484ec731921e44d95a2a23788b2346d8174ad1925182686907a5f85692203caa2224ad122618a3850a6e13e8386d14633c489311b624d03044d316342894125a564518890a1174bb0418bb26224c4893b22e23c6789b6348184697e30c610c309a2ec810a33440a0a2636cac99131222c8d284518912a21766183d8bb2b24844889a11a5f8909371362862464dc8927c1ccc313733c112daa5a186488d118d3249895ae482862dc2b8831365748190b23e4b521292568449462fc6d91309132444c5f8c30f628c610a334579))
(k 5 14 0xa324442cbf0f2544388390d2146598971360f496881)))))))))))))
(br 144
(br 78
(br 98
(k 7 21 0x2ec2ec2a9232824d43889f2dc0f64182244f04540ca5814c9f25c2c87714b24c438a30672dc3910a17636c2291a0e24585da4e5c8928551440bb24e534c393510e5c8de4e41b8610b928c5f8b34ec46c2149c96e27c468932bc15481)
(br 50
(k 7 25 0x9109b29c4483db2a21426cb716609d9b6a19270961468f86d8ce21c33c8313516eca88faea45c27c750a31b683821c46a4a2c88987b62c0629a95a29e4dcca94b24e604ae80125a564a897932219c2348321411c20e379432669a93723e1156708b13e45c299671c459827d2510e2b44483a99248864a465c879)
(br 172
(k 7 21 0x47c578c328e4ccbc98916e544b09272fa5a429c22436c83899a3e4f84696e2b40f65b88a2ccb931226c49d4703fa3e4385385d9b6418439131062449d9030ea5782b57d07f33a2288130c32e60497a3e5bca389b22e1e4b493b2ea1724bca388542c8988315eb8a4a17230ca78a12ce5e45796d12541d2d17148c49d39)
(br 146
(k 7 19 0x4895a29c2344f95e2cc3c8bb09132445cb714d27623e8991710b33c47c8313b5c427c4495a0fe2869390b58c2864f8b213e0aa44992192114b704713e488b991724e24ea1845a9611462d6125a188c097122e44cba8b9a4e65c9b92d11f504b0a9e2ccb91531413525ccbb9992c2a68cf0b951c9b829a0e2868b93b036c392e4859895c41fc40b02618568899862bd91)
(k 8 29 0x9f20e3a95128e4e4978a893b24645ca39390fe30d3d3120555443a95e19e0eab794f2c2322be97316e30c5fa4e1272de0ce5c96b29626c1bd330db62c2e5673068991b2ae4bc2ec9986f41c59829a3e50c1128f88d14f33ca389313e458439830940de15a6da821069989f2bc41ca194e22647ca5a760a697223d9110e2bc6787f2c64e4089534b595d0c6cd8672865049e94b5b45cc41c6929a33c3f9412c6a789f30c0f641ca193b10e26c538ea2dc469390a2184144c90352046188960421c5c93d2c253c579332d646ca589b2060811fc47c6910e23e678bf14628e53d031472dc186a391e1861ca2608753d4303799250c4d8ad41c72481a7623e978aa2822828993b06f53c58cc318351d374d420e20e9988714f4dc4dca7a769a88521648c8b8910754f52d)))))
(br 48
(k 8 28 0x16e0af2dc4d9351548b8bb27622c2685b4a09252dc8b93b23416e1548b84124a51cc50ba388910474a12bc9e9552ba17c4b89b24a4ec8b8bb21432823a5098a2da22e49ca381697611ac093923a42c53c71314b709a14226c5d11d2144886521c22e5b8bb08a33c6918d27a3c82bc33c510f20ec858c50ce509432aa25c8b9251163a84753721648c8f89711e134214870ca4f49286911a5984d8f60ea498bf09e95e53899850a264745d5272a2164448450aa11a22eaa96e112214598ca27653844c8949428cbf3240b25b8b320433a9a82cca116e29c2249b15e474851021fcc3)
(br 146
(k 8 29 0x21629c26c28ca78ea19244c8397524c9d84294e1923397222649d890b31bc1064d8e21924382e438a164cc9b91f22e53c1ec8585726e4cc2e90722c50ca310623c6589b0312ec538388a310e47c479134ecc493e16662822cc52bc42c27c859973122ec53927146429020b93246291a122554b08b310a2347906485c976428aca1627c4791331225c224c517e2bcdb0b901fd0b20e5c9220fe938791596742244d11e2bcc326a0c92146d8c522e21c658bb30226c4092715e5b82e49e90a244968938ba10e578ac91a0bad0857af22864f8c90bb08924e2e4d9a3e24e8984895e29c9d92d20e6189e9360fe1e433c5ca4e324968ea0ea24e4ed631164f4489a10ce1228989793b25a41c9e89b1e50b0b191251c2bd2f2e24ecc396925a15e4d88d0852f25a4db19215e5b91310b4f58913b4d4ad)
(br 60
(k 7 29 0x1131d4a885523a7341165c54f1cc6793b08b14c9395a6c41bc5791215e99889aea1145b49b04bc3f9713244f8cf0324d94e14f2b4690c895a4f45b8ca36aac853b2a27644c8113d0a75545792708a5746d4a8ab2654ba90a2760ea438bb13527c8589331a2dc4cc692d616e26a898b7a3a60c9d8931cc5389b2845545b850aea8b8ac85b8aa05d554ad14e26c2b535050cad4d47f33a27a3498623a1943253b24e2b491)
(br 154
(k 1 0 0x0)
(br 58
(k 7 18 0x11629c850399721fcdb12e14e36c628690e65084293e10ec497508b2bc41c38ada14e33c6297515e172b6936102284ae94112628c5c8cf1362fd130428a725a47ca0a862bc2e56d4ec22c1425d4db18a378a722e5b52702aa4888f12ea1a9e4ec5f8a73125b45b57516d44cc90a70a712d22c8d972858938a193645c468c913e44c458aaa162bcad)
(br 202
(k 7 25 0x1764f54331a224a10fe5443889313642c474b705324e41833d333148192f05b92d2ed1705322e3144593e0d60d62793b23622c859510e218a5d9550f614224c4518924e4ec830a122425c5189f102574651bc2165c8508fe5385992d236544538538c326c33c210a227cc490b15e49c9105c91227a488a324e1725d44598d312154939426486181c8bb0e255426c832e45390b12227c938af1a485)
(br 170
(k 8 28 0xfe15a5b9865ac41cbb16628c30ca1046d3730c5194d2e497848a0647c2389ea2e10245c8d0c31224bc9b0b756411a33d8313641c50c7b22c17245841a2e628a883f98653853c50d2f2e4c092d57430c9ea1634a42cae94f13d30c378912364e5130488de29c5b8a12bc852da50411208723aa1897206534ae922216145131724bcad10224c4f8899462fc5782441a4b930c9b08b29a4682355d13442c244c332460c408a12dc5e45b846cc32b4c68cb0220948993d45c2bc2046f31455)
(k 8 22 0x284b710e2264f46f11a1869d88e96628c4589da1616e9389b05998644c4692724424e3794b23626c4595e0baa3aa78a1a66057ab28eb4a0fc8f8a192733c22cbe9332765c48f93d57449ca196129e4f54d2165c82e47f20e4dca392f27627c2e51d11d27ab084fa06a88b598711a0a6a887f16e0ce5d89b15742c48d1b12722c9d84694d2a2b996913d24e545372b4112112b18a6ae6664b498d2eac2897ac253c50d1f0676948d93727a8b82bc8b0de24622cb91660a24bcb72ea26c8b98a0b327629a5b8af22e22c9b88e94f2b4b4845089284c4b0a28685833c5d26e27c518af16e2b48ba7a5652d09d8c32ba4f4a692711b33d8509b24c23c9f0ad07f2e50b29c85)))))))))
(br 129
(br 150
(br 72
(k 8 22 0xbf2944d89b82b89f42c6d89314620c23865a2e23249c8599e24e27c9b0a3324a70ac9372e4528aa8b31422144389323614a93a2e29c4dc8ba6225e53d4b09f0d61ec51a6614f2948395323624c539272bc4bca7a3a10a17e3a92f2aa6d8a60bf22e46ca517608f4ed590cf5ac6587b0a50cb4dd0b0632b28e81c4bf24c28cb3992057a9e14150d3b1961ec1d50726e56450d5514f474d289d94e276b89172944985193a0892944788314e1ec858ad10214a498cb4952f05095e1768e8bf0bf29e2bd3105f94a8b8c927c4dc1fd1d06510a9391936c6f)
(br 54
(k 7 26 0x13a4395e1ec8e8a722e42c5d93111d36c2aa978a8a7a59c4ecdb15e12414e6d93a3442b48711221427ca32e445c710569b63448b8f224e5a43893128642cc191714e5084f81729d9313064d58f2ea1b64285705a18c8b89d29c4496723a52c518bb24e2bc6893614f2e48b83a94e344168a13242bc93)
(br 60
(k 8 28 0xa189d8de1ac659830318419361543895f4bc478871ec4953116749c5b48c95f24e8b8528cb564a585294613a15a2249e87724a1d4238671962141c8a711e2746f09d324294a32ec0fe0fe4491d10225ca50ce20c4789d1465f850c988c3a6e15c4794e274b594710e858988bf11e4981d41bc870ba2145188ba765296613e24c4392714e1ac2952530652c4d95e19222e17e938a32665d87f0ca20c3a8930bf2748e86594e23c404af0359123245988728e1342949d27a19c349011061d44993515e29e29d1d0cb20447818d012852f06494a8588a15a24a9387317e29e09c4785f2bc49d1d20e6d84385790a4d4cf12517652c8d8db19e0dea191911d29c8591711b24a5449b9430e621cbd892a1628c678db11e93857a6629832485112494d1)
(k 8 25 0xbb13e544248812b229c18c4d93b2161eca593d2b24cc4ec1d47b1242b89f2621925d826d2f29ca50ad33c1ac5398308da4e6795e24c29e578a719258c9d9390922ecac9b6092136539120519025294b1b6224578870928e82486899214e6d83a9261263446315e1261425399e0a3344870bb1928b8294a7544b90871b61125c8931941635949f27613e53818c75324324850874d4494938d61928b832ace23c5980c94215a4084293619222845cbf07b28c5c89707b21c2e48526626c4bc8587f27259853c6f23c2e50714e52858cb924c4c46d8a709f294af0a502494a4f41c8510b25c90722e14a9789315e1c44e4652b2204d106d8852e418ca70de2246893b1434c42e50b2a24644085794628450d3511e45c4bcb333c9d))))
(br 156
(k 8 21 0x529650a11655742828994a50cd29222bab693d05f94a1335751329a14a8d88609944d5508994a5549e93118455498aea10a50c6712722e4bc8093d26e10a898430ca11b2153126c2ec26c9109b28649c9d95a3693509b04d48f21c2b49b44ca488993b2945989aa8612744ca1889a5eac844ca52149b845d2719e55c979470d261ca593713698830e98a2e41c979371a25453d27410a5454f0a54cc21d871a24d51d0b314a62852c9d91d14ea888eabe0ea2144055f1263448ea3614a6588d9131064dd2713613a202614a11221acaa9b624e27d3106f19e6295e0994743a88e9472025749b2364dc4748511d4ec53c4d8cf266898544a51c44dc4daca2da9886493b0ad44d1711713d5949b95f27653c475852aaa184cc98a5e564488af08533c8e94715d286b4883abe4ec6d856452aba2fc245732be3456526e9382c6808afadaa789daaa1ac599434d479)
(br 168
(br 98
(k 4 11 0x2ae264d792730626ca396d2ca5c44cd4d)
(br 86
(k 7 27 0x8715d0fe59c5393d0bf0af11e50c518bb1bc538310af32d2f12754c1551d13b34a524a38a328644c8e9692e652c599372ca99829c8d93724e9d8310aa8594a274910af36c49c6d0469b61223d83f10e42c8511b2964ec9e92f14e08e8de4893d25e5542990a678a499227c9a845)
(k 8 31 0x11301435753b53c8994a5a42e97d4bc5cd2726e4648e84ec9923624c2698530e32cb59592265b4be84ca3a2aaa783791a1ec2949f0aa12850ca523ab284f48e91928644ca596506327ca526e2cd331b6132678578b308133c1fc4684714626c5985c95e20c4f86f2642890a24e5545551b0aa14ab2893a3253c17e32cac967286464a7927166529654dc6d8cf0a54cd4106f14e1ac899671332ccc902269e9632865a44c9371435548d94b4bc50d472944ed952a626c21d2723214a29c850cb4cc2947b05faaa8582ec53aaa8e8db19e30842a9a08a3245c8b32864649e9592da24450c89971292264a79732be4649b85da7a1128089793d26a23c29cb927ca514726a654c396b2965049989313e136465132c25b49baca10a1369aa9a4e8172aa8652664893d0872bcc096d0aa1e4478452ea4d46d)))
(k 8 23 0xc22ea378809472bc2345f10111c539170ad15e4c84d51327c52c2c69390eb281634c4ad49c65089a8228449d43165524124aca7a22649d190938cf124c0a620ea344228aa0ea46d17097821124852e432418d2f175344499172264d88d9271061bc4991717e2ec53893abe2bc4d90b2442262cc4291a46c57d2726242c29c9b2862453b1810db276164124c929e24eb189d9a25ac5949993b0495d5310af8925d9192e44651311e2cc2245395e22e4bd710830d13249b12f22e44c7913118457c578610858f228c9912f49c5d8c912741c8989b10746449c4da2e48a4a1924bc1c49117e44c4481ac7b09e41c136a78e22762f8bf2ec1ac224590de2ccb2871132518a38a723c49d0b1172ca58c2e6b1a4e98838889002164409811221e48390b14623c53853a760de898af27ca5))))
(br 147
(br 150
(br 66
(k 7 24 0x2362466d8918a19b64dc6f0c35646cc5d14a41c358478f251c51c349161725393b0c346421cd115f2fe23253c8694a4ed1707f11936cc91372b241ccf1472a64dcb99434944c49b9011924eca3a1610b2026889115e33c349430a5122838792a222c6483f90b19e6186da9e48d4b14723242c9d8a728c46c21d0d15f36c9d84e9a215114a236b4a9e50d0110733c345191073242b2a7a2e163296bca4a24a2b2a594742d2f)
(br 54
(k 7 18 0x14e2e4b38af2162fe29636d1b0db41cad0ad4944949105328c495190750b9494438bb0de50d2f05512e26cba8b917629c928a32242e49a8871461726184532442c929a20b928c858c32841d41d47b48c30c23d350cf494689472a619e978a308757c434c906f2849196e15349517)
(br 60
(k 8 26 0x1fc598bb0245310b21ec808ea6487318621c578a7a6a0fe2bc5191206a5b83a9020ca68841ca58839a21bc458a317e32430cdb0db4948b8af59441c8da6a0d2494809220bf1943a8db61459d2f33a56833c3a8a31922dc4495a4d468a3a0c9594ba81a9a24942b49117422e2623a8d10874948093a1cc208690e26148e85d1144944dc8095a0eaba9431022a8378ce98645c4888728413a92a3208d94e45d2f26a594ba97b2620bb4c5591174642248e9012622044894f16621c5789d2fc1ec8b10d42c9b842c7b0752b5250a194e8384947b10d2ce57ca38b35743b8691422bca8a7624aa589288ba1a1dc508af2862868d9672964dc85892a0e22e8c9510874047113b216518ac93b30ca5)
(k 8 28 0x1070fe6d92f1662ec3584096e3441b69a9860ad4dc871354e4172ba8b315a1c44494b0d21ac8693716e2be324678a3594978d11864651b0c31b6494af075172918186ac90e8b8568891461c4ba9192fc1764e53125e4ec8692526e4642042ec7b45c3f8224a332428c9c87523c53d010519666883da0e29c618868590894046196e08946caf2941bc42ca38379921c41bcaf17215c48cbb10b2b441a5e26c4947b0a729e4085129a15a4948706f25e6782b5591922848b03f9164bd4b0b694306f2ecc18a8ace6cc9b8690fe4643d9252944d88b172c28328a5a16074288b906e51c478a323233c53aca14215a22c5d91b15e528d6272504a789b0ad1422cc5c88321c67a2e08da2e54ca795d0e650c45d2329624a858928ee474a515e22c4bc9294622e538b92fc1252165690e61823a3286f14eb292f1762848c87b36c91))))
(br 156
(br 66
(k 7 23 0x1b63244e91b07f26445889a8e136538209311e49d83f91b27636c4393130c44ca508728c1fc529a20f214a89a2e10e28c4ccdb474295730809592265293110633cc595f03aa1a44d751315f446cc50a52be579510bb41c41cb4a7629e648db23a978ac8989591fcc08a514d1bc349170871b6af91d2e6b28d98349b63441b646d4d5944da6e0bb236ae8db20e5cc226ae9314bc9b94318a1a523)
(br 60
(k 8 26 0xb391f12f434678871224c4d18db0d2604ac886a2e34413a47c45c53a36529812b226ab18a1b6a40468ad2236a7853d5f2662664c8c911b66ca9886a262d28b8d15d428c2fcac852922404ba86d8bf4c4b393557468869226b283188d96e10d294838bf10644c5188f0a51765ba5e25e6485292234a4d42ed5d21c2cc9a99e14a2dc8994f1162fc868910f44bc898bb09e23c648cf1465643a88b14ed984d88726a1c88d9332762368b85299233c458e21366889a8912b229c5d89b1a251d655cc2e62d252aba4c43498629e594999074744c40db16e89a9e54d350b75cca18a7032a26998aeb0a46cd191725ebe84d9131312261fc4597b22e14c1e91b276528899431141ecdb09894e45c478b316e3283798634434a4623659537)
(k 8 26 0x15a1bc8094317e48cba83530229c0d29a9924ec21c7526645c388439a20ea44ccf14126a28c809321a2ac8439354345345d9431662fcc50b727626421cdb26e2766295e17e1a523c4b89b5745188b2261ec9a8870a32ec4d4a098a22eb282c8439762ccab9330fe1943d89b12e5b93729407a08a3486f4d45285303b20c5cd3106548c1a55911345c9b8b686528245cba93b534679860de2244785197e29c45cbb07121c2747b12f0bf46c378bb12f4cc4bd3b14e53c4ec45a2e528a894d1742e63a8db09a174678872464dcbe941167594690a31763683184c4a54bc3489b1b65f4a6834aca1fc650a34742ba5298607f18344c8b92f163434a503894a3494d19e36d850619760c323e529312865f49b8aeabe45d1b0a543430d4d0a322c284db08f0f62ec8d90d3245309908f9735742bd2325e4ec1e9370625b43494a53c474c31361b41a8cf2b491)))
(br 52
(k 1 0 0x0)
(br 98
(k 2 3 0x33c5d935)
(br 78
(br 168
(k 8 25 0x244d193b23214ebc94a0544195908a2342cc42c99096164ac87b16e1830e22dc632b24ccb18c196732a5046552f16eaf8488fe1664c8648b620e9d94a1224184392f08451c9d95eae860d9d0fe4bc83937276c6860c9d9764288cafa053194ca93308a0b4c09592b42b20bf47ca5a8eae93311921a57c4c96729247d9b31aba88f850c91594b394126e584b6a9a14329501101099192898bfa0e12c4184495a1925c8b31630a52c651cce8a68f81447f19e584a4aca33a4bcbb14b43535)
(br 128
(k 5 12 0xb7192226618af13648c8b9492b22448c828c991021543d88726a56475)
(br 140
(k 6 15 0x15e618529760fe4085d90e14a286928f62de50c992ce13651829cbb22614a8d91708a26cc6a5e00a22e2c8912344948b88f0e244c6198d306534868852dc45ccf0cf24623eb784389e2dc6191724a64828c4394a264bf)
(k 8 24 0x7924a5fc3d88714a2ccb48898c62920e48d9352fc1c4bb10b146b98a48bb48c0e42fc633242ec2e4c933e2046d88313248c470a50bb4d4b71591225685354704ca8eaf82cd0b1bc989351062ec265170f63366186ccbb36c2b2afac61b6428858db22e0f65d8815f45245294320e4cc6d93148c48c9a8a32dc21657d4926a4c49194116e214c90af1992e46196926a67898898ac610699885a8e45ca1a4a52c5309aa965640f64891243414e2689916e2bc319b61b6418989252dec68418ad44c36d230c9294565170ad1ac48c6497e3f8928b92c62fc8b94306da0e5d8ac95a14a8d9130b1a1a9885da9e04394aa4b2a0c917641ca55042fc41c41cc9176cda6a29e50ca5a8e0f251cba8db2264c45689948d2f))))
(k 7 24 0x13252c8c84799228c4744c84c9b628c1328d8ad23a5bcac97511e439010a24dc2ccc9214292aea162669d8c284286d14629d6515e6785947f14e2fc214531921a844cc31542640a6ae95a3242718515a50c64a5e5b486818c5d54b48c5f8a30d62ec236978f629611b6143f9432de1ac39aba21487133159296ae94f43429eae9492866c453842b064dc99aca246ca83d84ca366184354725e4dd0b11d25e634ac995282574858c34eca5))))))
(br 150
(k 8 25 0x9785f95f2ea5951920229a3887f14726c5b8574a8a762fc9187f16e4cc6d9011bc8e8ad16717ea18a591933c51c5328223a458648c314a50c8094d143474d10a71862fc6788715e1fc5b8ad28614ca0901116ab8554af1762dc9c8ca8bb07529cb294d2ce0af1bca08c92666da021b6a188b13b30c4bc9d8c312e2ed4703894a5fa9e0bf10eb38c326a07a6d88ea965d452d5515e4bcb90b74c425ea79813062945189b2ce1b64e429e9ca5e5389c97e52c2bc60c8715552c2dca530c61c9796b18653d3b0a707930c4e84f25e9a84287926a26a4e9a20c336ca7a669b8aa90d11e4bd17)
(br 156
(br 139
(k 5 17 0x9798960c9193b2f665c62aaa594a185fa1a2faa79334c4a68c3)
(br 66
(k 7 20 0x17b1a453d4314619e6d84daea2264352f05298323a3246893321a9789ba265946194d2f61b64bccf0d152ca18fe1130a530c4eaa22869d95f47c26c4e84394a2b46bca10528deae8529a223eb283daaa2624dd83065264b70b7113264c5)
(k 8 24 0x53c4d848848a623f8bd9920912948695544c1a54d151594a1898a6e14a628578c536c26caa95115a5948999e0a526450d5d1925b814a2fc5ba26a397319e524afa6a0b727457424d3521a2fca59232bea3862a62554314aaa9e50c29e3f8b718a9b87a1224eca18b726a314274091544b99495749a94a50caa84398a2dc50932324264c88af1143148b0a52ba988af93b4cc294d147c27652cd9a6a524488b69b61fcc293126e2962949aaca33ca795530c6f428621c7f2951d05125e29650c6918a6043a8619360eaa7861aca6b44886526e1368e9551b452c15d4d5132bea38c315f33cb988ea922fc44c7f0a516e30a5450d0a2a7852a6214a80829c5f9132022a2a7a5e22c4bcd134661c294b7186aa96516717ea1827652a6a29eaf9430c32dc29469050d512649a8ae98616ec6852acab684c8c31944ec750a54c468a3e14a2aaa193317e28eaf8d10e2544a789d4dc79)))
(k 8 28 0x25e5744bc6112e194be9730975b42ec5319252c4587126613b554276264a7a5e13cb989721622c429332951f2864048c82fab8aba14cc31832668692305c88094a9796b19222c619952864cd1d0535344cccf11f06533d6513513113b262528b70a52764c5351710ea9997f2f628e9194313b14a61aba2a22a252b2a25c0a5574a59474bc5c869286428a095157c2e29888c92351d57089aba404a1b022bea68529355a426aae89132a6784d5135942dc9995123242c2fd5f28651c69c2948921a5353b0a5292b4851d131162ec3a8a51924c4348d11869aa3e0a528eb694345c1335c4918db9974c4bf99b16551c4c501133262a1aba5054f0a526a6293a2c629e58c4c8fe69436844cc94d48c97125e14f244b192f14e4643888b2146153318a15544c6d9a50da4bcc28c55b44bd3b1551e537)))))))
(br 129
(br 93
(br 131
(br 109
(k 7 19 0x50cad09e184468911622745089f12712212712a234912844e9254243447714f09118ca713b09149d7f15f12d2aca7ade0a113a2442f8ad50c9a843a4a4645891e10a9782498a26a12d2c64847524e33642a8625a688a188a4ecba9131434bc214a1121314a08458aa276504a792f494b9)
(k 8 37 0x172295092de544ba9132e6204bb94d314a39552d64d48c89da4a5048b85c85f4c54253311755c2bc910c55a422648aba2321fd2d0611461fc870a513a9783596223a2bc6d09f23c234a709c90e10e50c51a5a2848b869212554468518fe1562352f1726884d95f12223c8491d2ae49ca193b1e426c314af12221c3d90a12e2e49788b9562c5210b90438714b4a19212321563f89794e2c891025ca78690ea45d5f1622457909e484aa88e26c21c44d2f1dc2862352f2a2424554539572661e42388d5d4589210d425c0d5555fc53c559421a226c5291708a484bf84b87f424299331ac17cc5055a5e11ac186b1365dcd790922e25eaf8438fe2846284733661cb5ade0c52422c54f14e0f63f8c61462a244c315214243684e94e2c43c89092210a9789b27cc9))
(br 139
(k 8 28 0x2ca13e9e84b921554cb23249c5c88498a1562958f131242b7864a4a0e24e807b44c9f4cca49630f21b4ab8b9156464aa92524eaf8465311994cc3693b24e234909251562745caba1272be4b9191364283888524226c6491b2d24944a8912ba1e47f04b9924648d9252422e45589d21c57465a5e1424845c92f24e4952d09f262196969622625686284f93621c5591e2da4643f88f24a2144e93b17249c418ab2425385650911e12a564690f24bc4d83fa2624a5888534424a389432922544957527a55433ea193d4e4286ae95525a9884bd2513eaf89793944c5b49391a0a54ecaf9412262c42d95311a50c274870fe3251909288d236554849225c84384c49393a664910fe324aa8a5236604ba96955c55493943212325211430a5424cb071314bf)
(br 163
(k 4 5 0x1313244784b4cb13e4cd2f)
(br 171
(k 6 19 0xf20538ab0c25445997e93895274274a50f60bf29e1fc4589749cc902b48711b4bcbf1b628caa87b2442c48f12527c36d3310a10e688c5)
(k 8 34 0x14e0ab2fc2fc7124429c155412342fc571360fe2344d8ee4d429d9f1434943385f93a282518658da34429d3303b9b64284e98a0c94bc5789b212564588911091224ec439410af4b44ec4389150c1ad191254c44cd3507b2629c9b60438de10e579b64243f8b12b425e438379b65188484487e6283c909294156a18592ca28c4946b125234ba8558c62bc424b926a2cc1a4c50f214c2e80b2a194933644caf9192624943f8c52ac3187906a1245984529e46c50c712fe1742982454127253d2f048a5e5394a19228c670af16912222c3090e5884884895a12a8483a8f24d46287f36cbf04bd250d2234bf2123144289714e26c8f49c0f208749cbf2124cc4889709994e56cb5977276a785595e30658a4a5b41ac5fa265444942e5432142bc8492a23a4b442a56156aa89b19615e6285f93e4f521)))))
(br 139
(k 1 0 0x0)
(br 87
(br 103
(br 131
(k 8 25 0x12d0d648445a6a2e45689a84b2744d55515160c4852530e2666289907118a60c8504ec998fa12c8e8ad2429a8cb18a25a9289911c5449282593aa08b59130cb2845189310a2d635827a762644b49d1bc5384cc4c95a2e44e92225a1b54b44ea7657519139147484998a72da50496a1210906322d472765b4a092f66c2768e9011674e4b196f29e1bf59d5b3063148986349c49c688a5896a5eb6895132116a893b1091422e468872212998928a1244545191912ba0948c8991622721f93a1422744b501504ab)
(br 147
(k 7 24 0x6d26661ccd9793162cc1bcdb0aea824e49a855af61cc4e4db16610a988969671ac9997712d51c1bc6dab63384191629eaf93b18d2d24749294725a9784292b2ca0630ea3788744c6d8b114e2f24c89691613a9a8808e62cc25d3146c24a56da748461c1bcd10d1254a493328206f4ad4d085174cb9811325742923c8ea2c42663ca6a1a25585593944c1a24ea4a5189285992a8c810a99a264648e88b24a424c5)
(k 8 33 0x2aa4ba7212e8e96531e272968aaa82574a490127a494988a8a660973153b04c46731577071196af8b297946c594196a88db11d5dc7f2624948709595527a494d393118a67c970cb485350c514f2d61b5210715d4c29912be274ae853cd484b1665849d2da5a53513b61c0891461a43e98a114658950ee18c5994d4ac438ad0f222c688992baaa848499a6aa0884a7a27aa48a593315146cb48b32be5253911d29e0aa36a5a0a34b4aa88540431531122a389e8b389d2ea29e9c8fe29e9a94713b52c989871333141fd2513548496a5e15a53828d2d0ea57519)))
(br 95
(k 8 28 0xac91d25a594aa897276af8474448e2a883faf619c2951909153c9a89c97b09d8e252a4e1063c893b62232cf84b55126a29e939910e65941d480a72b4854436c992ca19c4a9222e80a65292247823c979225888984aa6e4bc92a4211a26e234238550fa22c929092449a87f2426581c4ab3144e49084a83594a594909250a526491099274295092b46344ad2111a0b31c44948d0994d53712d464629092d623c9305914a14115665cc096b2ba20c1b8891262c88f0fa19caa875244909250f214a244770792cc49c9b98a22c2acb914e2b4a3)
(br 89
(k 4 9 0x938950ae5448492112223412c498390f211c87)
(br 73
(k 5 22 0x19d4f10921413d2512f544bd9690fe22c688ad14a0f43089d0f22644652d14e5046d891)
(k 8 35 0x850de504aea5e13e0a10b4889142214c541d4f0d620e998b5916574a09569085892e10abb84852f564538588b6a5e488b88f2272af8314a68b10da1e49f2bea39311214ec31415518521256494a088b2acac95f27621498879234654af95a12b27c4688f27a4949d01bcab1421f49293518a6582485588d32a494539229787f2624ec4e94a2420fa979252e418a2e48e9568484dc9c88f14a424ab3440da0e220e468a52aaa794124a57c509190fe2322349c9210d611c4787f24a2849103307d28e3187f23257c9f0912b46888992f10753cab32c5c9312762748488521c0488611c45594a254cb0fe4945c8852324ec9890913e234990cb26a57c2b55124a0912ac27c488b92c52d10a2343389d36c12534428c9d14e1a23394d2c42748f2564cc3f8852122e4a8921089a664249292f12b4745c9212ba08b315631b60da969012825584388f51c11e5591a2b45349293224527)))))
(br 131
(k 8 27 0x2c53b2da5449a95515144c4d9594bc6591d0cb2444590e2de9084852526622c5c93b12534553068a4e6d90918a14a49429492829455274a88aa8568de848b7a26648569361564889789b90944ccb09692731652ca19564bccd8790e626c42492a3a20c2988b0fa264ac9131fc0fe8489d28e0a51fcd11622443e896a5e5444d8991b64d4509722724dc3d94d26a52ca18731364ec279471091bcc557c2a25c4aa94d3149a899a724644292f0855a49095d25a21c408ad03595a0525c8ab2424bcc90992c42c4911551322c49b92f36c1cc589571222647927c28697927125344a716526a5049289513212a5588b1391f4265971332144647923a0ca494d12aa2324d4969961563247f07f24e848428b9a12624a39213145399e13915a21449887212678529253446d85b10909098a3451d2ac4d9412ba29c8f)
(br 155
(k 8 37 0x1092be4d4628772aa5644e88d14a2862aa57cb095b2b218aab89d27a2be9689689d2ae9584f992534555434253b07d22c4b4a689949c50c2941acad0c25346485293a4c4328950a531465a125581f81c5a111a5b48c9350fa274154c51329d9261cf424939592ca5349a92d5444648492726a4949889f5044b44985453b24e315091cc10957ca084b93ea8a262aa12b5550b2a2534af9a12da5949a96f282bb8968990e653849493a5aa9831493b3e9c82765287d18aa8892a5a978939092a69097e4cc4d8871b634436885)
(br 75
(k 5 18 0x1620de216589226789914234449c8507132c598c50fa08733c5f8cb4241f49f0be2e45289b)
(br 132
(k 6 34 0x2b657cb294918a284b38794ac504c9172544999392625344948f0ae4746887b10e63c2ba4e84e92b6045092515a15a6885f91e67953067aeaa386295f256898db49c4d85fa8632c9e955)
(br 92
(k 5 17 0x13527cc08570f621c588ab1b65549089392247436827d2f324a38c5)
(br 77
(k 3 3 0x1431954c4c9)
(br 103
(k 8 33 0x9995f2c48ca26654c582424e4b39626244a9252ea555132de5ecafaee61c44c4bc555440aa898c92a25544a94115ab68a8ab21391131c5474ec4d45710a50c21d2d044c9e93b464a095551ca19221625388e8fe2329890b0611224940dcc909890a6888b0ad5444786d0fa2622449c93a20c2a8a8a260fa44ca693b292264999510721849c85510107b44d3511349449521090a4a4896293824a4891d0e2284908d119222c47a4e2145685f0fe32cab05592544cc516704a922574649750a61e44087549c1220e5274b449d2118a15cbf09d071262489252ea5a4909550fe31557)
(k 8 37 0x4d52f2a24e4b289529a36c0de64844c50c89aba42caf9192022b49580549c0f971126232b395527a528938f212f18a9c8911f409c9564e8ad1929388e1391564acaa91b02e52969096245570469223383e8a518a4f812a558810ea154c285311a4891613e55d250494a1aa6286a895b29a14aaf83f0f25742564e9251f52711624c4fa5a12618a4f8471cc1dc9695715c1924889f12659d2112547412a649390fe22c569571025397e25e368979a210ea3885)))))))))))
(br 132
(br 87
(br 131
(br 98
(k 7 25 0x4e42464ed672a6624d293d2f24dc2a69caf663cb48a0a422de52d4714724634aaa5c413c3b9652429283a972272b6844a660cf52cbb96b2d21cc9d852cb4a4a1cc5087123e4f4998a555cb2891ada2669c850a82157224b49512825b49c93a4f86355509223e9e8b92764ccb497649c52ca396915303f8ab31225cb487152da507256d37042a72918a5b3215633cb494b12a544a78bb172938254358922842946133230c4b87a4ed1d)
(k 8 26 0x504a69964cca8899156274b704616e30c545332941244eb322d260c5595315a0b6529333441a25944b9692a24f4a08bb13a5b9210e4614a69330c394a9e8670fa24cb29372442940e58323e2842949d09d08c11f2557b26e284c696914a28cd108b0954eca793711252c30d2513c4c89ba8293826693849242244aa93d089544c30ba24c2dc9f1272944c8471464284c94e1331765b868a9622cad96b246274538a512249c558fe27615aa588b13a4946bd5114e504c499e30a494ba8d12ca13d2755128e5543faae10a274489252461429998916749ca08a70cf1f4358bb11e4d84e86891d3464944b8ad13a264c7a4e5dcb588b12a32c3b92313e54c498a51d42462b48f96e44cad8b49865aca99372824f40f551095264ab8919221655449d0950d44d85699eb68264ad28e28cb68a596e26c4f833d271d41d4a11765c88d))
(br 150
(k 2 2 0x5f875)
(br 143
(br 98
(k 8 27 0x15713126e1212eca395711e28cb71752949d8ab98624c10a4ed871561cc4586933d3d13b224b885082364a8830fa1d43b88b184618fe0ab14230aae4f421c850872e430c4f05caae2e8bf02d1422e4c684489224d2112105ab48d288924247816c892625a46902c8762763389b88b10a678a59061562889bafa0b74ac3a8951964384b8ab1f44988f1b40fe449872e264c498b92962145585fa622541f46d28c59aaa0618a3554439332242842e8315f4174b905d0e21e8aa8a510e1748b12510eba85c971272cc84dc852fa5a49989d2461a43912b5042756d27610a5d828d5f2dc4accb0388b713a28d7d1121f4498da17d4f4da84924a13a27a929722cd6527c21c4287f27a6245c84a9462fd1d)
(br 91
(k 8 26 0x4a85c4d1164999532a26644182aa6892a2944c9272a257d2b15550406f1129592a14a4199606890aab9415343443452b2824f84f94d0e44845e4cb5b44cc07f3446310e95861912264508852da8e8c288313e484289411120e4b68db29a264344951f43443444f94aae85285b266344a397116921cae92129a2721c96d2ec12a12c339a2142659411b41848d0909426782565293311a55c448f20c667899126256634d10da568b686d94b24660ca986330c3e8678ce4ac5689927427c658d14942748993710636c499310b64845187f04e2aa5589f33a234b9)
(br 103
(k 5 15 0x3c8ae9470a14ec5751b116724ce84e95628eab89293224a5692b49c9e955)
(k 8 26 0x5592312a5f9330ad13221433ea588d93d292ae848b625a432d3312b55ca513d5f44e56554411a1fd5122415a5955128e5d465a9a0bf52c2946316624c558bb0a394a61a3a0ad23414a4c9860e417e17e56aa2318bb196aa83f84693a92832c4e495a762b41c4518990d6a389d2ca54c4592323a5285fa4a13b2965287f2cc21cbb0ce15a4f8855ec30cdb0db2842ecd10568912564cc4f94712e46c5dabe19c498452e42ee55c8d90e4dc4e88f10a2641b8630ee196388bb28e25c528ea13a2842b24795102e9422ca4e90a6188d24a1565c8429461769584ad850da17454d251392742395a0a3494a893b2824e46d92b142214991131562722d2a397711d4ec5698628ebd892a6634451c56aae4ac2fca3176528508b925651c4c8ea93836c6184ea4e4a9752ba10e6589923a5544983c8bf2be4743a845095264498bb28e574ad11a2e56d))))
(br 146
(k 6 22 0xac94b1465d4b296912e484ae8bb2a6534314a78c349c2b64ac4d95312627c919552d624ec6a2622c5d99f1465ed470a7831a8e32cad88b13e5ad132ae1e4518b32f654c6d9974cca4862a760b29e8a7)
(br 147
(k 7 25 0x2722ca5d4c2845a72186918ad95689856ada4ec2b5490a52cc8e859d1d13a54cac8ab246484b694b4dc262a391d2e4614db15f2625a4918ada724ec5394111352c36d6d2425248e9762be5a45194b2765248e97e0752cd2b0af9a252c3a8ab2d2484ac995141272ba868a9e28c3e88f0892b45989ba3a48c52c95a921865f88d1322565292a13746cac88f12b524c5)
(br 174
(k 4 9 0xafa36654b39412ca52498957)
(br 178
(k 4 11 0x29606d3149887f2f661c3993944cab93d)
(br 186
(k 5 10 0x16f15f1460c551d1346c989491474f44f5330854744c557)
(br 155
(k 8 35 0x51c958519870909412b430c790ce5645188d9421565c9532f227cb70cf4f45bd8d0ea0cf2b49b07f55c1d53108514a9188d88d8ba1a45294708719e57cad96b1565c4ac82251b5bc5c46105e0b21e9692921465a44b12158416ca54ac46c6708d96e5c8b5aae226988ab89f27256452a46123226448922722728d98d1961f4753145e49198d27a1d4d104fa4646c8d55430c48c1f48d2949093118a2e4be97e0585213145b96b11a8d95f14a23657cc69710fe29c489832b6b393930e11b554cf979312634c18aa8a7a46908a712257c3a9495bc314bf1215649ea3a09b16e345550e2234c293d0b906147434a438a319e57c8989f0e254c4858d2dc27d230712fc554750b74f4c55b418a9593a0b306111255cb729632c5f98d0ea5b433d5111a2751b53415a899671664c44692b28e3144851d2a648d33)
(k 6 16 0xdba565f4a097b0a88ada8e36d5529a61412eaaa268d8a393d14652d5f1472364ad3b14761c538315472beb3898aae2ce99995))))))))))
(br 131
(br 79
(br 83
(k 3 7 0x7cac93311e36c90923)
(br 189
(k 7 22 0x912661742449522e1ccb6b0e12291863c914b48989ea421221989da8e186cd82860f93324a66cd3b3e51ca6969276a5899a3e18a18a3d923136246b68ce01f2455f057c89156234c50a53241c89510a284488af9963f8cc84690e294488ab28c4b42455f04f56357c7f08b48c2449518728c8983aa4224645d331232be0c4144a32d24ec51d3319932c1c49152c4f)
(k 8 30 0x12162cb89512ca524bb89cb3e4cc52d7d2d22bea08af9595fcc789b18609e951255330fe1cc4d8a52be1d4b8ad616547d4f2b62668988ea8e0c50a299a762caae8a1aaa16e52409e62a666143da4a0b2b625254b0c55f4338a5b0e5c4b49550ab2be92b262d28b826d5f22e2dc6198727696830e6346594f4f4a581b29a524a38c68a610e68abe36c2353b1615a413c5ba4a44c8b840a5a2264b4a39174842944ea8228e2dc6287313612e92a6609d14c91025462ad22493d13609448986b182be4e4b894928e4949db3e4b4a08851254cd4b0f6274c689118634523)))
(br 143
(k 8 24 0x13c0dc5a44b2ee3444e85f24a6d8970db4eca38bda2e276398649462b45c96314a2c6314c315f18c0ee324a5a765ec6da4e13d274a188d0e22e4b889e8b7a9648c489561463f89708512228ca514351c48d171962e645d210a52b44f493ac624e36c4f56330c8707718618a12d6b2ee29a315170ab23445ca50c61fc91a6622e11a36c2f853cab1962849513abd8b1b1a51ca08a1ad209d21c62a420ee518b198629a50cbb97b4cc2144e84e98a3989192749428cbd8c3294b7)
(k 8 26 0x24426c568a512223444aaa2f6a183195634e2386494222c254538a136c2dd251514cc2349d94334421c13d211755045093927624ab493331436c67c6d96b18656c899250a148c18af609e9d8a1ad20b65694114e25cc682868bb1e5d4138ab24a22ca88c50ee9986293612525a1b69191716c48c8b8c528699836c7509b2245589d15913a4a8810c914e4285b95a90ade0f226c6495110e2049123c1361b652d4311a488c516eaf83d87708f36c29d252264cc909460b936c3255f27211e688af8db31492847a6624a9d84ed8f30c52a4e10e1424a84d9920873241f941164ae89992e12e488629722b4478bb84aa5a6884a90227a538319331dc50d6b0d122c0aa509410ba17c928950a127a25cc51020f623c5588110e488439a229a3986289689129cb900728cdb0b732c7f)))
(br 139
(br 95
(k 7 23 0x11a2722622f62f2b493150c89aba2569683f09daba4b45305764c4ed6b127234634cf88146c49ca193a25a4e53d17b32ca511b0e221ca684513a27cb297207f27a529273245ed6d0b29412ea2343fa9a24e9c92d27a4a84498a29a5543991b2fa574968b908a27d21)
(br 91
(k 7 25 0x4b4186594a18fe6bcc699731e5e4b78aaa3e51c30c4b54f13a1244689f2c251d2b0c518716d6329abd8ba8b18fe27cc395f07f4c4c68a767c0e654c50cc31369e84aac6998aca4e46c30c1fc5b57412a1852d29a5248fad219630c6489992a48caa848c7f1632244d89d092324c528e574b484aa4e89853ccd95d26250c4b97f24e29c21cb1b3e46c44d231fcb4b0618a08d554a7a7a5c4ac9692c648cae94d0f22b49989d0854b521)
(k 8 25 0x9b324b592b0e69e96511e61caeabe21cb191313332c47c9987932e6256924230c30c30d6313d3246596d2ba60d431130d621cb184d92a5b44e959156042a7ab79334844f5651126284855546cbd83789997729e21c8988f326af8cb2ba0feb489d0793625944b94910e5b4b495d2aa48d4311f2625f42a96d2aa4aca093b09550c4e8a52bab1864a421632ba3895b2de286919860ada663253d2b2634b683d2922ccb18872ca2245543d8892149089d3143443c88f0fe22642862aaa262b18911215748d27c3244a8899a22344c43d95b292ba8a52563152709513312b2662664babe4ed3d1864852d)))
(br 153
(k 8 30 0x4c4478c35348e94103f85045098653c6896550c57d3d0853144691314b5fc518cb0f64b9a71b60de289230ce0274631a456824885345990360b418cc30f222430ddb0a20d29e8a307b192558939421860d24e8ad196a08558a11861cc4498a2825282549eabe314518a79b65c45289d1869596e1771dcaca760b931425cd134e5ec7547c4ec57cb884f23a4ac5187731e1223a82451f172294ab24a5dc59862a764b88f2a61512be8f9b624a91b0e19236d1b14e226a392d)
(br 143
(br 95
(k 7 23 0xab1dc244872d650c2783707125c49463236af8c392b12265c8d848af619c938648a52cc5c84395a236aa8c397728c49cab4ec5744ec5292223ca483f08a19c2944a92728c2894d0a51225984f93a2e421c2395a0f631a8e15615664a420c91565193d11e19c438370d2484c502f61bc3b8f69d94a09149cab16644ca597716c49ca58fe0e212a9388d2422e43f9850ba5d4aa84483f8d26287b36c254a58cb0871fd23)
(br 72
(k 6 17 0x14328e03728e1ec898a3262484c921c1c4c3172274468ab0891662e4d993b0c91964389d16f5dc5ed4711a3169097518c294750bb90e1bc5089d0f6234db)
(k 8 25 0x1a709090e628aaae220c2426292e1924699512153454ccb04aad26884e8f21a26d84e9122f6484ad09518a9184a91d57c10e568ab24a12e6285690a1e410ea79392f664855a461dc6d8fe242314649391b61dc6885111e27a4e92330c36c73062a8230c154db0a68d22d83fa3a574b28850695a42aa4f44b9211a52b08518a3987928444c43865892274b88658f2224a501548713a284c51020a6468d11412944a9460ab0c925c9524a28c3984d0ea25611c349132465741e86f1161ec30c79011224504b70ee5285b8711461444587323425c810750fe6883d8970812944697216e14c4a86729e50c558731965ec3d94210e25c5b93a146146aca8e0c950c9c828c7f0d15a52b1422944ac670870ee3d8aca8e4284eca10db2745c8750b72aa628ab4849f)))
(k 7 18 0x8736c48d6f2fe1dc9c8bfa8215661d5d2be07b215310c528c28e474952fc0b65a45194b12e505430874c4628c32943a854d4749421c1bd254ac10aa695b28e4749198d14a4ac2d8ad14623cac842a42494a71431b66352d))))))
(br 139
(k 7 24 0x21a9384aca199f21a0e2648a125e18d272aa4882953121a58c9994d0c94e4a18671a2284478951fc4bc6d0811624d88d07912a5b82c46d0f21fc2448f14e6189790d2865748508518b555210912e411e2552714a2e43d8c30952dc4bc850da4cc2fd652424e84e85b8bf484c5)
(br 143
(k 8 25 0x1856bc3b9132964bcaf85c51314f20ca58ababe6d86da4e0bbb0a4d4a39863184cc438a5ae263cae986b7842a62186528a58aa866cdb534a387930c106bbb6229ab585b9272349782890e1b621cb79691664d53b0871d4186b78832c418621c9092b1662343b2764b86d9352aaae89086285a654488870ad1e43ab0a14f4e46293b1225541d4aaaba614b589728eaf89d94a28222c18cb732caf0c524e4ec2dcdb1163241bd1319c29e4b92729657d4302949d85311a254b294d262485412444e8ad1721e432412232462abe19c3f88f0872bcc7916484db03da8e5889dad614114a4387b2aa4d4519212d64bc6f2fc4ac254af0b9274d1)
(br 144
(k 2 2 0x628b7)
(br 153
(k 4 10 0x2dcdb26a314528832bc214528c91bcdb8b3)
(k 8 21 0x4392b032c9c92d2bc21d8714655ca509d2dc36cc95042ee378a61314e46d87529c244579661b64d42991d1922fc9501bcaf36c8513925a244b11393145a45b87f1021ec468c934430c868810f61bc5c88d2ba0de2b4a7030ca755c4a83d92223c4d4368630f6588aeb1a67c21ca327426214e3a93a3c8489421461411dc5192b07e12a318855444594a29e62836ca73241b43255726a1b6518a098a23cb717534427429c912265041e4951362565285390a31458836ca730c36d2f07f14730ca08c52b629c5992b2bc30c2fd4d67c2cc51d8525e4ad4f13510a2c44d45193a68a7214255c3447f0ba4743c84e86d91d13a5b85088f30c9510d4d430ca5a8e2ae918ae90d4ec1fca5b1a0ad29c5089113a25ca58ea1a2978ba8ab96e36cc908717226ca392f16663c479460db1864a9311722443a9620f22c4ab8c9294294274db24619c9d85286f1ec568648f20f65393514128cbf4b527))))))))))
(k 1 0 0x0))))))))))))⟩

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

theorem result : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1.H3 := by
  intro c p hlo hhi hc hr hb hs h3 h16
  have h1 : 111 ≤ p := hlo
  have h2 : p ≤ 111 := hhi
  have hp : p = 110 + 1 := by omega
  subst hp
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl
  · exact one_case (by decide) closedAll.1 (fact_or (fact_or (redAt hr) (redAt (p := 136) (hq (137, 0) (by decide)))) (redAt (p := 117) (hq (118, 0) (by decide)))) (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (blueAt hb) (blueAt (p := 118) (hq (119, 1) (by decide)))) (blueAt (p := 116) (hq (117, 1) (by decide)))) (blueAt (p := 112) (hq (113, 1) (by decide)))) (blueAt (p := 130) (hq (131, 1) (by decide)))) (blueAt (p := 106) (hq (107, 1) (by decide)))) (blueAt (p := 109) (hq (110, 1) (by decide)))) hs h3 h16
  · exact one_case (by decide) closedAll.2 (fact_or (redAt hr) (redAt (p := 136) (hq (137, 0) (by decide)))) (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (blueAt hb) (blueAt (p := 118) (hq (119, 1) (by decide)))) (blueAt (p := 116) (hq (117, 1) (by decide)))) (blueAt (p := 112) (hq (113, 1) (by decide)))) (blueAt (p := 130) (hq (131, 1) (by decide)))) (blueAt (p := 106) (hq (107, 1) (by decide)))) (blueAt (p := 117) (hq (118, 1) (by decide)))) hs h3 h16

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1_H3

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1.H3 :=
  OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1_H3.result
