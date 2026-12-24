import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Branching certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R2.H4.R1.H4.R1.H3.R1.H4.R1.H1.R1.H4.R1.H3`: the innermost unequal reflection pair
is p = 111, the pairs inside p are folded, and the colouring extends one of 1 listed group(s) of fixed cells.

The lane-parallel unit propagation checker on `Nat` bitmasks (`step`, `advance`, `splitLanes`,
`reject3`) and its soundness proof are adapted from the merged `Green14.W_3_15` certificates by
Michael Siebert, from 218 cells and 15 blue terms to 238 cells and 16 blue terms.
The reflection step (`foldM`) reverses every lane.
-/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1_H3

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
    ClosedState 111 238 ((Nat.shiftLeft 1 110), (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.shiftLeft 1 127) (Nat.shiftLeft 1 118)) (Nat.shiftLeft 1 116)) (Nat.shiftLeft 1 112)) (Nat.shiftLeft 1 130)) (Nat.shiftLeft 1 106)) (Nat.shiftLeft 1 136)) (Nat.shiftLeft 1 100)) (Nat.shiftLeft 1 115)) (Nat.shiftLeft 1 117)) (Nat.shiftLeft 1 113))) :=
(br 111
(br 133
(br 88
(br 148
(br 114
(k 1 0 0x0)
(br 139
(br 147
(k 5 16 0xab98614cc78a913e2ecaf9973161cca99331b259c54ccb)
(br 102
(k 6 19 0xd309a93d2849296d33ab485155f29413326ca143c5a4b70a116ec783989a9866c8568d3202ac88089b2ac26c3590127a1bcaba821694fc3c89f32c0fa202409962ac9312b1634d4928a51268f88785c5875154b)
(k 8 28 0x2b48f90f026483a3e6995b28623e439332be504ab85c90208b2e4d915f19c6284599e0d32850f0c5405451690bb204ab14526c2b41a62e2999724fcafa0e56cb093d18a43c5f87516a968d2819b1dd8b0da5acab88f28641cbb19b57cb8a8a6546290112d504558751594545aada0ee4988086291506996ea295f15722d2b27e50c1dc8f0774f4bb86995f41c5f8b4a3e27a11e83a5a14d58c4cd410c622c4c86d18a57c8aada0e622c58c8089d41c5f92615a32260cd499d2b6574b0a564cc8092519152c9ea6a2d204d2b46289715f4048f9436442b4809362fc56c96a9620e6c8abaf643d5903ba5624ca193517e47c3193f27a43cb530c15626c5d8d324a408c516a658af92b14316b1635649a89b41cb918a2ac4984e99634c5b93e17632c32d5d1b224ca9)))
(br 144
(br 79
(k 7 20 0x12b20e28c478a715f14a6589fa4e27e918628cb4f422ccf0cb142cc86752319c196938f22ec2be668cb5442be958a08cb0ea2564486f2462dc5693d14a4d4404a7334204ab0895e4ac9a60a51365ac56a9e31e1cd3b1564d4518cb2a21e419a9d96a2ec404cf50c3349316127a41d2d)
(br 90
(k 6 23 0x10120e202619812ae3143386296e2a4334ab0618c528621ca987b16e2ad2b25c539021a63343e9262fc335590c323c968af9232962acac9011a62fcbb033b0e938ae9365e43353d)
(k 8 29 0x30c5b51f1360618ce40b0229e47cb911f6143d8a71462ac5f8409966552b2ee24c41d3505c8359863344d8cb0a728630c5198a102a09954ac99a764b44d55902da4b8b69426a4388a70aa1f4548a503aa96ae98a4cc4ec65abe07961d7d2041e4548da18a32d2d13f25a478ab061a769a9954042a43f8ab1424d48a95749c9e84ac53d07204b68bf0772e46587510747c9e9272ec41ca192b16e5fc2d8752ba2e4ca8ab96b13b0a51863344ac5396e19a8394d2fe2fca1ad2186a0ada48cbb9592961a64ac29ca528248d5d08fa769e89da4e628c797d2d62d64ed4324641c1d5612ba2fd15095a76c68102628509862dc5c862b0a1a43a91f17e41d2b2fa5dcacae213b31493052a7647cad10112341d350228da1a6838a1a4623ca092b0c324e8a8bf2ec5643691f4b48b)))
(br 149
(br 69
(br 108
(k 6 16 0x15320e2d29a98311f57441d432a226a4c88392316e2ac8f99a534b693f0c897141cb39312d64544b8b726a60c2aa8a24aa0853d6b276af84087d15a17c5c90f12e26cae9353062dca5)
(br 143
(k 8 25 0x3998a4c4448670fa2a44e9071c929c518ae95663c644b71072ec5f8538bf1462a53f09f98a5c8aeb0a3225c4808568669722ec1b4b898603f41cbf1145c45505c9024d458cc30bab38538539726283e8bf18a5b8c48c51712e454b0617e30d3d0628cd1b45483698698a8a13519130c4d4b9092225451423222a96b54431453c3154536e6195b2a6544a693d43c1864d44b8bf0924045489d21c0786700634c5585d16e1bcc79320ab2fc35662a0e29c75107030d9127a83b0a4c45495d26a43ca5)
(br 95
(k 1 0 0x0)
(br 93
(k 5 16 0xaf9422a24ecab88941c4f8c290e172d887d2864c45b83793663cc18a9)
(k 8 24 0x2a634c4f4b898a2a4879231570b92aca785744b99a2ae50cb90fa538a30de29e55cb1a4615748c378d62b653c9e95d2da2043022e25ec2ad6741c1b4612a26254512e0daa78404775b49e87d55cc319b5041b461a1e0d318a3354f2a24f5310c314627c918c511a174378ab2642fa8a840b5a4f49288aa46286838a5098b02ae98557ca104c8c51021cc5c9412860cc41c199830ba224a993110e2645c8a31bc1a49731e12e6694229c5b9360a70da5089b1022ac5b06698a17d0a12ac53ca7335430ee264544558e619aa084c8c6102518bea7e06327c518de06f5f40de04a9a83d06f19c8094267c9e87d37e8386909b264d38b7183132a783798a6181a4c343c14eab93f0ba1725b85f27a43c808c5102698668989912a24957d2ba1f45485f5671a43a93d57c1424043e89716e54c518772866290f2be30c41d3d0c52a4545352953b)))))
(k 8 28 0x2869d808699ace14c2099613ea99230cb2462ad5709b1cc55c9d0529966c84c97210232c998918cb51432c7d0a5274284b51721cd070ab25c4d491841c4ba762344c8918e61fc658ab3341dc7913a0cd0fa4d499ace5284b96a17c4d8a114e5185a81dca12be2248a9970ce0ee5ac5158b2beb39252462944cc3a88929ccd156274d30d328a2ac209b73162645c8af8919963169d8a91454d44d81536e1362e499334870ab1968f82663bace14c9a97d28648c2f91f30e6dc838999072c65148f9965d829e9a8d92d621c2d8690ee29c26a3988134c29d233344e8bb09f28c8f8da0a30ad14e69923266668a117613e26c26ccd0f2274d923e5b826c4083310e29ca90b6264398369a608127c4d8892d42ce6992e19a5b8a31632e426c7923e628978ae94a5f8c3))
(br 97
(k 1 0 0x0)
(br 64
(k 8 24 0x4cc58496a6a1568a82aa861723343aac62d426c3998a13b27c6c8970ea2ac5397f19e4589f8ce13e91827d6728653c27d872be25ca509f96327c91a4e2e2a986597634c4988389dac223c5a8cf09a94513513ca519a5489f90756441c4f8ab49c294b0a821ec18a9d9572bea78b713f29c18aa7aba2ec50c14ca187327c539351262dc5d91634d0116143c1369984fa0e29c3350f1961052513f13528c6c95728619c498b724629c92ab629e41c4986729648c3d8a72e243d1f08085494f32c699432c22b48f93522a2e53f21e2ed31)
(br 102
(k 7 26 0x1431572ac9393b1436345687b112404ae9331010a66987715128c4f49309d9354fd531523642accb27c1cc5596731657c69875146276838d9054a7e6595b202b181566c98127629d4313f4cc518932b64f427ccb17d1d43b8379162d22d827d63574928970a11264cd4b14b40422d4104fa0e2b4a791527a25c9a94b54c9b026ca724a1ac9f14f34c6597f43c2ad1f)
(k 8 26 0x33858ccb18c438ad0d613e5189315625c26d350da2dc5d8d304d8cb2a46987d29c4fc6c97e1363148b15726aad829c9b1cc1364f9872d64d49995f12e3645f8931a613e9187341c1b29d8cb09f4fd4314f0a31bc28d7d15615931a2ad0750c538b70a74c4918998a720e9a97204f4cb57c698c51364cc1f4c399916a23c4986f18a8382b54518aa18a927c314b933e11e2fc5c8a125c27cd90af85a53f4049199634c5049aa761d4458ad3022ed31029cbf93e1d45a88b1a64ec9a8bf2b69faba43ca50d90b90d926cd7897126a78d319643c4595b17e10427d07262928265351462ac9897109e29d1f))))))))
(br 128
(br 85
(k 8 28 0xa984ec4d4bf2a49b0e6286818a10988b50234ac9091704a5e4ac8ad08e41c5088d26c2064d93a1350f629c3f8891424d8fa1d4519961a28f89391f08f4ec4694d0da2743a88928a27c515031164885488b9632e64d9432fa22c8f82be9089f28a4f4aa9352442d8cb16aac8a32066784ad2717e40c4991f26433cbb1a6145264ac8b088fa8a8b9212ea28412e3492713a2fc1c93511e2444592a55423cb530c2449389526234433c20e658cf1a29a8712a4228489351862489d1271863e89314209530d690cb3725a49daaa2623a89396a1a851432d271a21f424d2129a54893ab234c458a723e284cd)
(br 57
(br 172
(k 8 30 0x2749f06593a57c238870cb23c5d8408de27c6bccd13525c44cd32d28b850c938cd45c69a1e0954d43c8c529e2244f8b99431a48b11762c5cc2dd5511e5a45853b48433290866a8a818898c514e97812a699ab3324845b8b529e5d49f8cb0f29a92f14a2e64e9270a543c628cd3165a51f13b1a623e81afa11f5bc9f84d92140d31047ac22de4e97d344164aa9570ea5845688f15526c22d1313e254348ab93b45c5299114f5ccbe9331335045cd2715d2fa47c999a222eba98512106f3448193127634d3517526640c3349717349cb18d330a4489a93123e4c8668d351445d3d13543d53)
(k 8 27 0x2643449590f26649c9e86899e45c8193b19648440c6884c8d232d3517634d5319926244c698b75142449d02f22498116a1d42088f2da244c5b326e43c84aa2e4c989242618ab92725a40d6106559954cc092128a448a099a066a42a693512a528112a29812e25b44e8a5664348310f24ecc48d129a4f4af9212c2d489a93324e314ba8952764bc9589d28a5057d11324e408938698c30ea2dc8b95729a12465a5604bace9591f14a45d030a518a6688191e55427e5d4aa8d31863154d4844acb50528a684da62b88cd54c790cf18a1f414531469334315270d60f24d88f27c4ac968cb20655c878b713f45cbe92758426c6549511e6886191712a4e8e29614f569))
(br 71
(k 8 21 0x26c4f8a08938a5141534c52a42425490227eab85149b4d45089505294613e45a0618a3d84a89f24c28624c5090312e1e48f9593151716129c4b4bb09d0899455053f0f224e96893b3615298896a3e56c154ad9552ea675211595f43f855d2114e51c8bae243c1435151725a4c4909134d443c989712825f4b094f23e8199613241ca7826cac98a2949698f2ea41d2114f5f419689abe27e2449d95951456496a7a09dab2909172fab0896a820c64b48fa4e2ea29625c9091726c1a8bb2ae14a8191f1969a99e1452644a90309947c9397d0774849e84d557196196998b515b5bca784cd750795552119944cc5881afa21e988b1a762624d51f564254515351029688189aa3e1e4658a112644c9693a22e484ac85dade41c5a8a093ab49861074ecab8990694cc4994320647cb788b2fa254d1)
(br 188
(k 1 0 0x0)
(br 78
(k 8 28 0x4992d27a19624c4395210e4f8a31311e45a47d1692dc5a8d49a21132fc9912205d8bf12e1d52b16e45c9991f27a4d45a8d144cd30a0a8a5d4c092d09a5545a89127a664499030f232c9a98612a19624c5093b4c45d8b516e47c61830d695c4698a0a2634448afa196294618d1206b0848848a6a254a694310e25c5b89b11624c9791f0592fc0d4c313223e8184db025a426a3b8bf2061f4cc98d30a4fc32d272ea5b42358b0595545a9690d354ca694325e26c8fa2e0d220644caa99924e9a8591434bd3d0a52aa26c5f9751135bc6194323e40c97893aa662cbe8f233254c2de8f8952829a95f2665a4c59272fa988ce96723e26a47d272ea62c4a92f2065f4b494134559)
(br 169
(k 8 24 0x18a4c465857c6590e59c5b9470f20b2ab814c5b877314658751a65d5714ac5a49521e25a689030cb45c13f4b54d12d44d1f26603b98a6d4248590f21a469ad21d44a8dab125b44883c94a5f4999754840794c4a3aaa4ccab93b30a40c6897528a19aa0ab2141314668908cd1425f4a6989554c29750d351468a0e095a76a08e2931187504cb14555c32d1f0c515296862afa1525d8a09a2938564cb20625c458931765044a9453121963e8ba8b22844ed3134e5345646916a2dc41cd126634d35)
(br 180
(k 7 30 0x282342152a089314201ea5a4ed4d26233c97b8214e93889a3e2622264aca907a2357114d125450a2a821a83344484915228c619435157d095b8a5344688936a55c8faba2564a8b99612625f4a08cd40c47da530a34a908b8aaa0cd22c591211e44ac619710fa334b787934a6148f95524e8b8a09271d42a589173564688b5)
(k 8 28 0x56c26a8389daaaa08a72da53ca1834cb594329e58d3311621cc296d19e28c93a26266a690f13511207d6a4669521d4276b9a42152aa83493b50c2a4ac9262e6cc8698c30d43325498a3456113b1734d4515412aa112cc9892de43c564d312124c2c94d226ab8908c540c504b994f20650d2f0c52762dc5d86b16a624819570c54842ca561968f8a10c51352dac4a5a2ea23ea692d08a57c3155d4c42aa4ecae8c55849592f040d415143a8b088e2c22a8b5145125a910366432d3514226a8f833ade16468afa28a4d4a18a123e5549886d3124b4136a2b3204da8a1f4a90b20a8a30870d42a8951861d45aae20ea12214e1a9a90aa40d353165b4668a194a1b9564c52564b479))))))))
(br 108
(br 152
(br 129
(k 8 25 0x6444ac23d4753cc308f21c21c6f12b1acbd87b12617410e8f9612864940f9690974acab0872b49184394711e184548a3854ace5dc9291f2ac28e55ad265811d2b28c13aa393e06d51c51cbb93b25e2fc459251d4ac94d12a24cd109b12e24651c5c51f1a21228a90ea9817e4393a196bb8a327e4549989b25e2644b89f256344618ee15a1dc2ac5699627c8799e04da86a39510ba1545184393e4fcbb92523e0da488931166684948f13532ca51711352b426d2b0cb43cb49410c325c6892313e3981b4568910872fd352a662c4d44509d664a296702fd1521c2294711eac84ed354ac5c5331a2294b9)
(br 104
(k 8 27 0x15527425654cb393b2e2124a590f51c14149c9f89329a2ed532e24bc958961bc4f89926c21c690a38eaba810e6587f26cd39752e25ec2e9232ac282928155f41262ac9993f0f2114518871475f49b2d61751515310e3981468a88714248cac91f24e4944595666854c4c98b5649797522a254a696f2e21264d86f2461741cd7d1dc1bcb70ad13a5f4979712ba6d4d283b0924fc9591544c23eac8ab17d23c3489d04a114d685d24e21ca681ed67494b904997d1464949b0e643c9191f22613a3b84c96e0994548f17d0ac12a27415584265270a32e535)
(br 149
(k 8 26 0x9126648c1d4c314603917b4d4c308b58ca99331911bc58d1f05f48c2986b0f60ce658a32742fd130912ec30c5598b0ba2645da4e29425c938cb0de48c518e617630c7709b14726a26ccb25e22c4c9230d625c9f1451352a6514308990e647c3885d12e17c9186b2accd0a694530cc593324e5bcae91517629430ccd2dc5345f9712de2443e96914518c2e85148b48c9f92d1351dc25a4fd7155422d470454ccaf81694a13e8a8ab24e5c8658bf09228c5d87716e29425e5594f26ca9)
(k 8 27 0x13630c454ab04d9230fa2957513f1b4568918a61044c90e1864b832c5d8c32547711f62c21c4d48f54c17e14647c669562a535132294af98b2b24cc14b4d4ab25a53d5318648d471232a62a54d06693e16812e4d91f17e22cab1862ec4915313509f31654c8f8a358c998c31764b45695693811c8989f4d44542ea9aa3e5589aa4e26a4b8265351dc23d555145b83a8ad28e27ca690f0a947c25cc311f246a996d13f5045452509f09511f1523688f13e294a7a6a48c5195f29a4cc6194549c5b93a26a1431b43787716e294a684535a4d9720488c313a25c954d41864a8da5cca584aaba152978772be28c47d0f14f27c9994309548c9682a53f44c5b8cd17254d7111f12e23eb896909555491865a1e12256855a5e24e5d8a519a2e4104369360da898669322dc73))))
(br 160
(br 85
(k 7 29 0x688b099a04d8a92742f97f2f233419d8b49c152564b99790d621cbe98b49ca590322eb1856aea10e5554512b56d252a24fc4ad2d2da10321c19d2b27e25c8b9154ec494bf11609f26ccf1352545d832c5fa5624a8183d12b26c8a8bb2f26188f)
(br 102
(k 5 8 0x8a85852b204ba94715a1a2196114aa9020e6a18a94944d53f)
(br 137
(k 8 21 0x4e85b8e632a19e29e658bf17623c4ca6a2b2b692a0bb12e26c6192a5283988ba6a4589a9a21a2c685f4a89792b25144daa69284d49d4fc22e16535041d4526a8b94f2465cca889b1a25d90208f1769a95213b28441c9f92725e6188d12d26caf83f96e1962dc8388d1322444b89b05ba5a574b686b33625d671cc518b09252462943b9531462dc9d1522c24d4d117e95824e61cbd8bb29e24c4b88b11e4a893a7e264ae95116e9a847952604a2aaa2a6254ac94532255515)
(k 8 23 0x9520655cac93524625ca888b10e12b0cb4d5270d652c9189716e24a6193a0cb16e45c45893976958a919e555452f215f49c8f04d89589530c6893a62cbc8590f624c5d97e04e8a512e124928bf4ac5c44a91e9686d246176938939525f44ad532aa34448a0e1a24d4ba9450c34ec9f89920ea7845d0709b3451513b26a27692a8622e22e5d97f16e14613a14a4f89712a3b88b0b08ea4d822ca126a2a4c089754c5156d09b4ec4ec2ed172dc28c51c9b16e5b45486a0ea2546b4ac26ccf11723c24a61a8614250cb894d27633c4a88f27ea7881a2a27628e57d592da68846822d2b30cc08a319e56423c9f24e24a5bc9b1a224ea988b90e316489431455c4a79150cb0ea4553f1255542eca941c81))))
(br 131
(k 7 22 0x332a28a59471170932944d8c315a9684faaa2e68a854a4e48d5908bab22fd5303e89d2da5e4508bf30a5d49388f172969252c2b485154d16424a8b943152368a585d8568a54acd286d2aa2a43a9230a92fcba92536a33d2d22a0aaae2a29611221d447b4e24aa9916172be827c9687d2a247ca58672865345f9475640472e4a6943564bb0bb45c9f9232264ac4997134451430c8f15119e3989f28e19e9d8a92fe2744d86127e454a79272a65f495)
(br 138
(k 5 17 0xab13b40cb788f2fa6c4ba9a92e2156c89992da22eb08952aa28ea293f)
(br 190
(k 6 24 0xb393b0f64bcaa868a6652ca397514326640ca38970ee43d5311357402aaea688cb26c3b93e27648935087a4a4ecc319a21e47ca515223e4a93f28a49ca6971)
(br 172
(br 159
(k 5 15 0x2b45b455a3e2be5c95110250c278aa92240c5e4a92c2534a389f)
(br 146
(k 8 28 0xb088b25e2aea189391319a14326cad0ce2ecbd8a194f0ce5ed830ad28c29e44d530ce47c3b8ab19a174bd86b22c499170b923cd1052a2e4f83e9750da25c8789f14a1c8a38d113c1564b4a891359d330ad2ea1d4878671261026691314312732c479512ea1963593e45d3501b48b276a98c18ce54430d7557427c22ccd17621cb79130fa0ba5295213e5843b826c8793e50c8991f17e9a855952488a78519552461b44b8451365c8cb1472aa43ccd07730c48d13122c5823d6724e2868b96f57c57d4506d10f17ea188f0ce29461855aea57cc196115751462da91434ecb386192e17e53ca2a5e2762de879432a6344750914cc2e49d94f1ed03)
(k 7 23 0x28a32c2545e5451525b4bf875336899752460cb1455c57311f2ec245872865a4a58b0a463365854f08faa653ca19692965d493afe0470d632c8f92a2a49d0ad17e5585694b2e429eba89926656c3a94313a5844d9a29a88b935534c6806d13a24c47a264a93325e22ca18cd1a22e53555413291a0626a40c5bcc319662c93a1e186a389f)))
(k 7 23 0x266186c593b13244c97a56334a79752ba40c264172d4979082a282951f54c53c9d17520447cd113623e8988f90f2a61a2b494b25a5e5670c3172334899422ea4f859d2b4cc1728f91e0c35bd5514726653cba95b2f223d6111329e21cb785c92b5d52512b2ea26499866ac29da6a2262269dabe0d12653f)))))))
(br 144
(br 92
(br 184
(br 114
(k 3 4 0x9694653428513)
(br 98
(k 7 22 0x1dc2054d244ca83d10e2dc3784b08a14f40cab94757cb4847d4f2262629589b55425c4885b1363989590348c50cba86f14616ca68af94d2969d91320e5cc9f08b1b12261854d25e47c3ca5a04f89b22e1fad6136a38791a648c5b8c314622e3d8872841852861ec5b89f12d2b13654cac96f22e0541893f0fa0f44785919a28c5d)
(k 8 29 0x7709e94729eccae612c27e44cad5f424575081922918aba662064c49f17d4ec1a5691594b444ccb94219e44c250ba92b2861f461d170816dcb78a147cc595f26626c11aba9512fc6681dca696f11e52c9a89b2864cc5519e1165094710e2ad570458aa2b42287112228c3c98b2ea4f82e89f4b5550ab13623c3e8a31224c4ba96f13e5445092d17e5d83c853c2b57b1028f99b19e6143e89b20e4f4af9611732aa69c9e8bf0fa3b94322c5ed170d226229eac96127623c4d9752664f5030791a62e8819a72664f4a7856abe16c3495503795a8b8811ccb48a79574ac25c458cd27c13eac857d8f26a2fc6988b53d510a393b4aca112b13e968508508ab13610c518da244d385d0915449689f2ed25)))
(br 154
(k 6 20 0x4890e534838cf1690ad5d4c18cf29a15aaa907286174a7840ade17e8ba3e22e50845ca127c284488cf27e2b25695144c56450a660d344c528bb4b42de585731535a427d7d4ec2b656467a622fc928a597553d03)
(br 129
(k 2 3 0x5f498947)
(br 52
(k 6 18 0x1251ca1364f87d09f4c44945588f1ca5d8ad8e530ab6868a860e52ec478ab1a2a685d9862769e85293b4ac2951f0618bb0ad34ca50ad34427c250ad1b424a47d594b472aea13e8a85297e33426ca1)
(k 8 26 0x12b07d332aa92522e054128451ca13e025a6262862a260f54d32a1fc2e8174e5344978679561ca928959a62fc61a5a12246825616eb093114cad82dd613942f99d25e62827d595d414d3d15611e29c314e50fa1dc97a4a2353b022ca73146c49f20e1f49383d11e1fc4d81549f0f621ccd15610e618b711a09622c838ee45ca1077095942aa9071ca1345fafa1360aa0f22844b8631020ee164c30be4bc3f83d0c326c284d34ad4d1ca45c678bf2940ee4c49f24657c8b8bf20e555151070ee4b41e8488da394285430a54ac5f8ab2aa4542697609f14e53ca388f31a9d8e52da5e4969430c31a6528bf13341c1659d09a554ad07d0d32b64bcc517e41c3f89794a2ac5d8d10a303f8a9a4aaa8ab22ccf9510ad134b78aa8bb45c8385db1614f2765eca891662d470551a6314cc97d20416ca55651f)))))
(br 85
(k 8 21 0x1229892712e1fc48c08a3e9965484d8a933c24c93aaa1222fc24e6595213e838cf4d420665a2a2842b241c8f92b142938bf22424e5f8ea17317d2565496932c448752066644f92d2a25a84383a89f49ca0865a7628c3992b34469898883ad24ac47ccf27a196819860224950cf34c8b9150ea3484d93e07c46ab225c5188b2b441c30d1f0e650c508d31262fc41c912a204e449760ce4ac938a32a655c918931222be5a85aa7e41c8f8a388f89f2d241d2527a24a9583896a2b2488d20ceaa854a6602a3a951334494e5)
(br 71
(br 114
(k 4 9 0x5d9612ae898a512e244928a1)
(br 93
(k 6 17 0x4d92d23e25445857d6f17e6649a933092224c591528210e1f4acaa65f51312208b2ae4b55930c22420eac8bf1863444dade58551)
(k 8 31 0x1222e22aa2c8cb24a4d44d97917e25438941092122a9865a4eac92d1a22848189a8755845bcb0a766244985c47927c17ead87f2ae24c658d129a27c8908b2941360ea6193d0b21c45091f12632c5f8659072862fc8f94b2826248187b12626d6f5c49687d24e344529691a4196ac97924e54c5f8d10a141c28d1f51c122b895507923e24c3489b13b11f30c8185f99624c1dc9b5c4585271a2ac83a98a2e21f4aa8c50ea5381650314224cbe92d115095244cb23e54c3d83a88b2fc2d26593e22a688a751d3108b08b20654c4d89310e988674a313651cc189328248ca19574fc8384888b26a4cc8387712627e33a2612219c28d4749c19c5188999621840c9f1e444c9893d20e20eb08952ee29d2d1612064b48997e1366895205b1861e48114e2fc41c8b13e2544d5031420fe4984f93612a45c8a8751424b42047f2a62245653517e24c818a713e3482445fd3b116aca82344ad)))
(br 97
(k 6 16 0x671712b48192d564528c5a8e2b23a99d18a1f4508a3aaa26a564bb0658f234c8a9352aa5ec918751132ec3995d4c43152b)
(br 169
(br 95
(k 1 0 0x0)
(br 57
(k 7 17 0x9385b844a5608944c959761a649889ae241c2246894640c77047ccd34c47ccf28641c0f4a317c41c3c93e09f1768997119a0911dcd32860ee958d20d128c3489f1760de678a6a462262ec7709f17634495a8624e8390314c312448c690711323e1fc37926ac8afa622aab4889a5649ccb0458d25d49a87d2aa4cc32d0724e16e1dc93896aaa628cd26c2b29686913e49c5d8b71265cce5)
(k 8 25 0x5b8c493b27cba8b89312c25f51322a2babf895aaa152a38958ea394568989761961dc4d95715a6782a4cd4944c52712b2e224ca38ad47c2fa2b53f28e295070cd1422fe2869d8a929e4494711749c335b91ca555410898c51ca5b452ad2505990b8a566982a5551ca4c4a3a6a11648815ac3889262122b893b32c919810ea4b4b99572061964986589b16a8b897067513314aa9031672261e4a895549441ccb1551dc41ccd31a18a4cd311bb49c5a93e0d244cb70cf1968f85d52d2e6634a79272aa22cbb09da3e0911dd3134c4fc335711a619683a8e39559)))
(k 7 24 0x874c46694322e41c19c45a4e1526793e19a3a91306d09a488352da2b42a4b71ca0fa5d8938d6a26cc88992d14e31472947276698a692722a55c8185d4910a9294cb1472ce698ac94341c19e1a97619e5b83e9593345641e91234851c08e2a8c50621d4911b133c32c9f0a52b45b80a53134c32ca38c541c33ce5564508f20bfa0e4f83528e2943a94f31657c628890a9554c68e55a412d14a54985534be8bb1a655c509892766ecb69992261a52b))))))
(br 152
(br 129
(br 92
(k 8 27 0x21c1166995a0da5588f13650c2c6a295127a5f4b09474ac4ac9f08b33c514912769a8489452041b4959c111e26cdc953276584be98d2da2b42511f28a26c87877154c58de96f1432b6b493f13266408a6995324627414e4592f0f62844f89b18614e6989d1b41226986988a50d77099102cc8698912d22044592e13229d470b4a569fa8a08b2443cb4ab880ca5a2940a72565f85527627c3329599a9a89d9352945584d50f33c1545146d10e54434d790a72763c88114a094a192d2b44caea0772444e88f0c633c12d8b161122438a51020cd29c5593e2ea4b826a5f9435c49d897102294a59672a25bc9695a928918a3a562e2aca661532fa4f4c89c92c256c9f94f3325653531609f565ad0ad33c15acc95b10f5ccac89aad226ad6aea4cd15091040a3e4949f92d21e29e0fa2590f2469584599eb88b889f1445a49914a62829c8722a33c5589928e2b4d1)
(br 83
(k 6 29 0x2440b889e544c4a2a6683f95a654a68872f232c6289510225c518bf122a2959062ab2b08689161322c8488559a25446982b19a3157d11e13e2445f92b32a5349a8ad0fa5e4668f2136548a5)
(br 163
(k 7 23 0x16145429aba88a89f1e4a288723c32c591355e448ca916a22a6884b95b264668d304899630c5189730e5449f88b1a665c668ad28a4b45497f2ac9782e85499628c4584c99a1e46993516a314528c312e9584082391e34466aa62b22ee5586591e34419c5314a8f88784f96714621ca28a529a2a69693532c32cb50c323c53c970ab50c2d51f1a62b45bc992563449d)
(k 8 32 0x4546590210e479970c325c47ccf17e19669850423c4a923584ceab2264a2858c8f89325e48c672a49110f22ac384cc21d152ee33cd084512a534d68d1133164c68b5033da558d8b26a4b430d752a226559087aee4b49f91f25e2c2c3b3221e19629e5f92f27628c771a233c1225f8b89960ee299733123443a8b221ec681dd1f2ce1cc3d97329e50c478cb1a226d630995fd6f28a1962449d97f1365f44794a0c35f46792e0f65493a04ba8a4c89d2ce5684c82e29185f90e3b88f09559c1e4ad2445496954c22a1545a8cf1a623c65843b165fc9f8ad12e4cc912d2558628970c32045f8658991220ba549561864e84e94a48c5145297d266a68698970b55a4668cb0e69a8658cd16a3449a8bf30e2c8659691612fc794ac3345686b0ee43c6989514a1224e92f12b2d453ccf1324cca287311e3149f))))
(br 104
(br 154
(k 6 20 0x54b911e32c3a8950a91724d87d36a29e4c8a9926042b084c942246bc9c93525643344aca915b5a44acb92460ee8f8564cd2d25b89d8b92d247c8709b5e44ec5594311f34c2b5bc4ac9fa262c227527)
(k 8 34 0x7b09944c8797b2ba4fc28e53ca1ab25b44999922a61c5f8a9b1252c1e5731696049f92b25e22a4e827cacabe19ca194b16e4fd130790e454c5906911e30ae20ea16944d532864b42a8b492a1f45a8a72c2508490672b21324544ea8e5585651353413e89af202fa56558b71264ec2487714e23ca905aaa68f89998b15209954d2d30247cba84c95644c564b524a2848aa4e05ad2d1a652ca18932765c49f94711e57d692aa0951322dd95173454a68ad0ea604aab32a98b48995bc49c89af216923c40ac21262aa4d9522d20d20d23f8991022b44e93624c91956a08ac88a95644c928b523e0ee2dc5648123e49d530ab0e42483aa825e45499a07912d1b5250791740a99933a1a4ba80aa8fa1e0ba12892a761144b5631591254b44ea6626656969296b893f05b1332dd2b11f1f4a6915132134b9))
(br 149
(br 92
(k 7 20 0xa734c558a332244c938b71863341e9ad17627c22866c4510f4ec968628b1a1e116a28aa2ec314cd26610227ca107d13e1fc4d8351862644e89713b114558ad176348489232fd710550cd534968810ba5a4d68b211f2ea34eb182646695347d5132e28ae49671750eeb48baa8e2c608a2654515627c691a749c2fa3351f094a191617d544e496734e54cb79634ed350968a113e2b42c91617c8f9332d22fc3b94a14251c5f92f24e53d15)
(k 8 25 0x558b71cc5f85094f27e49c9792323e5044d4458452ac628bf09a9165bc3f8b5254990a18c55154d055986294629021e40d31cc9f0d222c1cc9b156146a1845a3e17c5d8bf54c13b2046919a2fcc38ab13551d61057cbb1752d43c9530fe3499617e10e1166193d25e48caf8b89021865d91309a92a5082549399625c5b93350419657d691242858113529430d2d1223482e2349350e626ccb89716e2848f8a35a47709912a57c8994114228c99b520c35c48a92d382294b089913e69cc59534ec3c861a9a09947c2844a8cb10248cd693544ca68a51226993a0b8ad26244e8a7204a29a912a47c5b8bf16a18a16c9181f9362fc519470b529c5144932c29449ccb09a16c16c7716e2d4bb065a661a74d4a69712be5149d92f58c5d92323e276438972aca9))
(br 150
(k 5 18 0x9f04d93e32c34d551162d4628a98ea899471562e45394318656c5f91f)
(br 92
(k 5 20 0x9a89a9472a64cc9197314a5086916e2744b8a311e33c4d47717649ca6959)
(br 85
(k 6 22 0xb4859c136938912a48a887147554568d32a265893a7e4bc2442a65f9528fa6a152c595f2662864c85492613e508ba88b1322ecc3)
(k 8 28 0x65859c23d2732ca925e45456832ca916417ea9a3e17132c93a8a16e58427d2725e47d6909f11523c791150aaac25145299722a51d5f15a56ca79430661bc4b8b516e26c618bf23e34c9d059d5944c7316f26414e4f8cb24c32ca115115324419617eb49732745391f18618440849c2747529a13a8fab24ec3089391f29665c52afa10ea2aea3482c2ba9962d45b94d19a33ca2b9a2de4ec8f89368432c368f227647c6984ead2334539451240d24a89323e5c46797d28abc8514770d24c84cbaa0cb5d4918aca7644c6789925e5144d0696042c64892329614a4993f21e26c93865a2654c2485299a264a904e92a1863349928447c2d2ba81b49d5645388f2a21244c89b19e4a81a9021e454c8993e18627ca122c33c1b4910ea1642fc2fc8799634c2a59d30255456891274564b48cd29a33d531691863983493213a268a110535)))))))
(br 176
(k 6 16 0x2464cca7b3224a0ea668ba9134d49e8e55a4478caab219a44c9d9525b541019274494899432e45b52d1351f42f29a8a6a265d4a79032da57c79)
(br 190
(k 5 12 0x2de5ca6a16954c44c6949409a9a9790d21b4448aa1725593305ca0e22454959334af96d)
(br 160
(k 7 22 0x15292845c125253344e93f25a13351d2704dab24cc5d84b256454b58b759c3b8bf13323d8b09b16949ccc89d2049a94f20e44c2e653c498bf2b241cad9431252ad693225449e857cc497359c1a4928ad0aa50a262b2494b496d1ca4548110727aaa8575432a4454ac975152394408ab2aa6759901dc69284448ad28666883892936478939135e553)
(k 8 31 0x15b1133164b5532865d47289517e29d592da2564c84d49d454aa821c9d2669e8a993624a19a9ab6a226335a71132daa684c93572447c2755905a62c9e84e9324ac9781e5534541e49b2aac48c48920bb44c89352226bc84accd0cd4f49692510e5588f17526641c34c4f89b15623e5d8cd62cda96f31251c9589d86749d8b1a4ab794721e8f9132f24b5350928ba22ce52da27aaa89e8cd1562fc9992b40c675152e44fc44c9593312a9e85aa9a15a7288f2aacc84ad1319a11f1464ed3507a554da947206394b91124bc9993d2be10f13e2ec4da4a4bc728950ea2648396b2be51c9f92b2ba554508cb1264ec8a87d62d4f)))))))))
(br 103
(br 148
(br 114
(k 2 2 0x4d927)
(br 128
(br 64
(br 102
(k 5 10 0x26c1dd5718a2a422c5b8be96a18634c5192e23428ca908d2ac87a3e16d4853b)
(k 8 28 0x17617658ca9862ab224ea58b726c5b426d4527e2acac88b06a2dca30652241e48d09b18a4c8568ab28654c518e60ba2a89d9270a61cc2a95911a3e82989794b21e5196a09f2d4629062a60b092132d674b4a79870ce242458b390a146ac88f8f218a2643e9362764d496a0e29c4fc458b3a5aa18428a799626c87a620ca54ca1a9621e1566594b22eb18659630f23b826c792623149694507952c595431a42142d93b07947c2f8774bca50730bb54c51847d2f45c2ce52a42848908568418ad55c792da4bc0a89b0da1f4534551356d432d851991ac55ca188b2121f451aca2ae438a789918e27ca58658b62da839432625a8114a79432b49d8cb5140f25286213e1dc4d8cb13c45d4111725e15a8f8ca1962c696a1a28a26826ca79071965284da425144588f0d621c868551a407719626ca51e4368310fa4c4a296309a1a4a088f0d621c8689f314c30ad17623e5a90d26241c448b714e214d3))
(k 8 23 0x2ae0beb694a63861a1a08b1dcc529e8f816ead8ab14643431cad264c586326c264a70c326a2b507131186a18caa4232c9d85290d14e286639311564d4628569864f86390719629ca793121a1f4979210ba28cb50a505522ccd0991b4176568cd2340c63492121218e15c4b9432762ac8393d28c9a8b50a091e13c31c31d5b26cb087d03192e19c8b85f2c61a4a18ca08b25d1f1122c63b865aae41ca50cb2341bc5299a2fa25e224a50a5594484c516a27a4384b8fa0ee234cd26a298424a32dca908b986334d3))
(br 108
(k 7 33 0x3344195a20e518590da6148a93524a18e234b921a53c1e48122e22c294c30ce19a2a49797121a53c3881361544d57131659cb096d08e6687b0ee30c8111e20e388838f20a63593114a17450d4b1634bcb913212330c479460a6558145312822828395a4f831cad47c11a5696e0812628f961054a92a7830ca326622c91a0e1528683ba5e10e3488322e5d826cc72ca4549a89f22e4cc6192f106878568ab14a2ec8785695245ccb)
(br 132
(k 6 14 0x2a49e8b6902544b089b0a932c9082949ea4227a5c89b282584a297618e2ec9da6214e15a8fa4a31424265854a624f84493b2c24bca593d10a4b4ab88313e32d0f)
(br 84
(k 8 23 0x9b28613648c5d843a3e2dc8b04d56321c3593b2a6a585d83f0b629c659464cc56421ca28a52828391f09b1aca593d0b225d2d0479764e84d5310b625c9992324e4353f0b193f26c8f8ab4bc2c64d8cb1e414a5043b8b718ad592d1ab4ec3c93f4841125d87d19c2ac9904943c90208c9b2421ac26ca30872341ac7704093653848c8747c658992b422c26cad3342944d92513b18e32c28d494c45c892aa63348ba1e0f609f1454c54326c2bea196326a8385d8ee56c538a1a3e16433829e4d90227cad0bb24a4689d99626241d330811728784d88b33415a9993212d26c4593f27a27c4691f0ad4c4a30bb19a31c9094f2824c4518cb48d71)
(k 8 25 0x9788727e584a593d0e204347f26c772964f40e683a7607741ca5897246908ab0d610222c9194e24258c38a8627610756441d630b61748118149c3594525e52c9ea5a4f84bc7727e3349e94b2a2ad830d512e28f8276b892714330c998a4ac648cb093d27d310a4a3e4842d53d09f24626c668972969a8ab94a4c429446a4a2a21c89a89d12e4c48f93f19427cab0792628a83092129c4849f8cd20c6982351f2425849292719a8b95a0c247c9094310e53c2b4b50ad1642b5150ad4941e53116e2744b86394e1ec484ab1a625e8688b0ba2a24c90a10e0875441993308261cb18d30ba2421a46994a5149da0e4c441c69a7a13ea585c5210da4c41d87b0d217486a3e4bc4344092f11e1749888b20c2942e96328a4d49d89f11e13c9892f2ac1a49d11714352c4b4a893527649d2127a08e16c8393161c379365d85395b24614c58c9d92d26c998d310645d0f))))))
(br 154
(br 108
(br 58
(k 8 28 0x2266386b1062acad11e494ab90f29e15a1e4cb0a540c4884182acc72543d86d29e1dc478cb47c4091705588f2b4879170b227c3b87b2ae5843693b1022342788310e47ca78914044584a88f94a27cd486b0f221ca58a31962624d84ea9e25a4c4359550da4cd610a51569285199a2ea48cb888711a1b4418aaac23344c91744cc30cd2ae604a889d0a332c8f94f10e44c3ba1a0f253c265272261ec3387312222cd1089861136568c308f4cc31ca51022ac3451f0da434bb0791612044184f0b218e6887b11615a5290f0ad2ec5591f10d1763b88999a45cb7)
(br 64
(k 8 25 0x8321a4d94523e4046585c8d144c4a8549462644e8a888b2c21e4518a912e1044d8473026a44794a23e11f2eca517255840c551562448a99a0a52ed4104f97219a559152c2172898a92824044c89d5c417286889a4a32c8f941202226468a312a14f47c9192f2264942c8a89412c652492ade22c4f9810822e43c94a20249c36933292454a892327e22c9284aac61ac439552065c486ac221a28c4f93a23e28ccd30c11c3b83d89711628c25a3e22647c5d91e5543385d9a227c30c6b19a6384d85291f20c5c8cd2dc18e808592a6344358771961365c8cd24e2dd0f)
(br 70
(k 7 21 0x5688a8ac9832ec65a262b2b48590bb10e2a46718349c3454115130c47ca50549764ecaa8c324e5048a8aca2e48820c5d8d144c8f9691534ec61a8612230886848aaa4fc2e4832ae2828b856a2ab085c8a922e2549788b27c29e2949396947c564d152449c47c4aa8a45c978ab1365542a50d0ab52c2b48f08f13661a0211f564b39272c252c978cb43c30ccd)
(k 8 29 0x14611330c3f88729e19c65861a8a5283f9764a8590d61c486852956554288b7087a62286a28350da1acb392521a554434ab1490e65d8cb26c30ccd0ab27c2dc458a320632c3687112a14a559611764180ca5d92f24a1066190f294818a28ee28a8986d19a2a4aa8710d627c4d9221964e88189f21e262b097223e6888982ec31c734c49b2060f25188999612292898aaa0da32cab0b22063582624a90116e0f263917294cca3e0c25c89d2b406192a488972a627c4589b1562745494a344389712aa14458ca305d13644cc70a521c358791762e48f))))
(br 128
(br 84
(k 7 21 0x29425a5d8ae0a523ccb0d61ec32cab0a79961ac3394324e2b44108758c4a86591a1b4538478a508128cc38cb156254469572a683819c55996488489132642446594540c294790a711e4583525da5a4848b90f0f22b4489310822544c843d2d31c9f88b26c26c4ed0711a1dc5389729e4c407d294a347c59d0f2e62549e896a5e2768185289b2648b94308b24549)
(k 8 26 0x13e2ec9111a196568b725aa98c308f0ad0a523d590fa344da9a72fa4bc32d270c34b4538b720647c52449c4a9032424b4ab96a2dc5647d09126c6988b54c196a9b1214a2544f97618644da92045f42063c82ca925a9410811c44d92d11a254c09992f2868ac931206292938972266543e97931c559450c722643ca98a716e2260fa4d8b60fc698a303f2d430c9f08998618e8f91e22e22e8f95608998e514c31340a3294c094f2b222c368a716a8fa0628a44c4d8a711643c9391f2a6488618479311031dcb514e26cab9450fa1b50d09122628c569a24c82044794f099434839862ae69889aa649c244ab08f18e4c4a188308347c818970831a64b42085524e25cb508b9864f4819562924688f90724e4b57924204c98e40cc30e654c4d9210a2234872b468826cd111615a6996e21a2d4a702551f204a585b2a24bcbb0b514e434a2897156658710299a52ae49c5d92d1964f46896a21c468a716449))
(br 101
(k 6 23 0x2263c89b16a124be8a72c2408538ea5e428d6915225c24e6891e10e8685d0fa030e2cab289843a1a20c3990f2fa5849089509226cd12925d854956514618a5)
(k 8 26 0xad0a523c53c4953b1552628184dac6262a18a1a1e1448691320e13d2a2aa90f47c286818a2a762428f8ab0c61b45495a2a222cbb151276b083b91524ea4829c0ee1890626c9d9130c747c58cd3242988410c218e4848195a072d48acaae2625d94a5c83c83e89b2b2614b996721a17353c4b8ab12129c91a2a6a4b889d897a62d089797629eab89793b43c838484a890d11345c6129253c4855921e6d51f2e44e9025943a88f88f9323124d84ca4e0bb47d6911f2a441c172a9a3e26cd3943524226a7ade43445cb490f58410f54c5b11e50c358a713670cb790d0814c55917324650cb192755c418408409361e443c538ba2d413c591521224c85d96e14e1cc8b131132418ee13b4c4898ea11a11a564ad1ca909a21a24c54104ec41c689612aa54d132047290f2c6434c4851544a4941286172269790b72762e4990a52a4818c328a1d52d))))
(br 82
(br 114
(k 1 0 0x0)
(br 172
(br 128
(k 8 25 0x2dccd2fa4488518a23c4fc592f290945157206a0981121244484cb12152410223c62a425448196512154ca29634ec292448911875cc2a9570cb5d44a98113f48422448a7627e8f96349c22447a7a24231c9e9490812d45cc8909b2b431cc31e428c9d81f20649c3c91f3024c89386593f59cd914943c59c909950ad4fc9d8cb13618e4f83ba064f4a789088b13e488cc97d54c4846384122626cb798a18a86a6213f0812aca989b14e908c70fa3144ed652ea664a28b394927e29c4d95b13e53d2f08f1969e82051350509)
(br 108
(k 7 20 0x12f12519b0a3494c731a8394f2b617665840aa207912aa497b2ba614a99612a2878b1a461532ecae94947c43d0312520c40c9111f24a3345b8b930263487a2e11721e8fa121412a24c42542a51f28653d530c7574bb0bb24465a261914c4d29650c7514a195713123c4c49f0c74945c985122424ad11f1274c53f)
(k 8 24 0x55ca90391022a42a55d0890b51962ec849025757f4841a6849072ae5144a9511728f838a7a19b31c750bb043976849062123c81962ec478c7146bf9073525142893d12a4495a13615241cbb10643433875196208a891727a1022a56158c102548a743c09b27c44cbb0ee5244f51f2b653c6984f48329c2041c95a1522042ea1e5c8cb4c42baa898128a20c4a90d1524c80622744390d2425387f12e45cab8b19a629e4849e91630c558412e4c085c91219c3a8cb40c1174f458d1f14e176908ad21e8489524444c5fc44d6327e0a2a488129e4850914e41c4857515a1524c9252064c541)))
(br 178
(br 129
(k 5 14 0xa331c5a91729e2449e8792664944bcc30d93345c923)
(br 174
(k 5 9 0x15113f3028491327a13d0f21c59124a8b96909fa26a090d)
(k 8 28 0x47847a9208145ca4a1243c9992325e12541c53aa23140cb2ed4120e51441a8611744c7112d12f5451f1414f44f44946694d18a5149e91f45c91143292568a89632829f90d019d4543453c8f963524459813122b46c8cb11e05248129a32d694345694b4fc515611490c723c5595b08526c3b8a71134344bd7312758c4588699a41d41089a824bc8388b29e25e8f87930c49d530a2a5ea18a090723e2ac4596f2a629c45c732866253b0c194b47cab99119a59c89b0a28a30c41961196878238c312f45c898cb0ee54d3d0a49414bc86aa217613610297a1a1752ed6710652c2d286946102cf84caf24f431c971a32ce348b48f2226148549161524f854a1214d27a54999624226639272965444f95f20e20c62b0a15144cb507932c5b4bc96329623cbf91f2ce16e5193d28657c50ca711f2ac2accb08120c4f8a996a9f83095a13e59c8390f3642648493d30c59d3b4b501)))
(br 160
(k 8 27 0x62897892a0e12a1dc478c51865fc1650744c2555d2b629cc7028a2623c838c527a8b8548e21b24186c8c715228620c6589d29e5d93116a314810bfa2e488b18d928a56cba9572922ac5a92f16e29c8ba7e0a324a32c558398ab224438cd2125144c55d0ee18e3088ba7e6c93d1221c44095a10924e1644395a4c90d0cb0b68a593f2a2a29432a69697d0814344357304d8d94b4a18b51862ecb9a6227e6593b2c28984b51357c8b94f12d55c45d4927a1525b415218e4d8d909b2ec61a2622c41a5a4f4ab8ba9075249d8a70a932c4c46595612a26d1749d010bb4cc50c9893d21a18e4fd2d48c32c80a0621a0cd20459c89a125b57f2f223d21)
(k 8 27 0x30a5a2ac4784098a04093648d2104f26226234d132ec44d630872ea8f9721022ec67054a423c854a1e2620ae8f8ad92f5244d898a7a55c9f88fa2e0ee26c9f14e1a64788794932d0912113142443445c519025e4a193d1165d89521e40c8306112a3144e9452a64fc8190d2a258c410811d41315251f1362928388329e2e68193f3642426591f28623ca29031522065590714e3145a8b1a7e48826cc727a2a42088f12a53c8993f2062442dcd920e434991530472e630a2e9972922b6398cb079224c5863bae55c5141dcc74bc225430c72d29f83b8892144fd4f14541d1f04da5eb788f95320e4fcb68911968988193f4ec43d6116327e868a48aba1a8b8a4a7a27628c4394b25e55c3b8a490930c8f85920e53c23d130bb54c2ec8913f434538238f22126682251319a154618951366388988327a5bc4d96121a5b8658912864c43b8d494334261451a76254978a7a0630cc548501)))))
(br 160
(br 144
(k 5 14 0x15208d17654a4a4247291513d2264a84f48991a494968911d45a90d18a212668c3)
(br 64
(k 8 31 0x47889344358ab16e29c4954325e31c224488b522e2143493a24a8393f28a09f564388c715a6d4248b711a26c2ec890d6584b295511e0594949128a8983aa06113244d904da12226658b72862d4a90d930c4c49509d93f15a49c6c951116274d14541229299a3942ec19c28d0932c32d2d16e16e4d8c7186196b9863a5e334bf95b0cb056a5a6388d1223646684b5312a4aa82d4cb45c4a93b0470d668a2624e524a988998e45c2c89398683896a8680844ca912f45c398771065644a8c319629c5a98a0d144c5188f0d629c989431565243450712216e6285596a1434051719a09f1452b51329e8484046390910ca91ca40c9911322a224929032ae53c468ab12a524628a709b2a444d450a92925653119a4cd0d)
(k 7 22 0x13b089494919430d144c2551528a1128484f8a99a28083448f101424978ab1b2548538c73348690306f30c998668b50b531c358ab1b2117404438e526648d071a211312c6193620234416c398ab31c4594929e3945496e24e424a70c308b314564b52464cc6891e1862dc55a2a28642480ade18e0ce4c4a995f2e650c8b94f2b28088b156524aa8b518640c669574349910d24a5a4538a90d12462a4a297d2d64fc72a4e404cb)))
(br 166
(k 8 27 0x48a7a55415284a3e40c6589d10944c49d950d1614839432a2226919330a19724050d0489725449d995112404ae909484425750aa95727a5c8aa2123a8638bb2544849e92321a32c81875146254c311f2762425c903152668e5089a122a24351f51440426d0d1521d44a8cd36415320cb72a248ca289d10e1164c42289710245c4391f28a5c89893e1b2668838b930c4c4610c31643384da1e1565484f832a622a443c98a8a18ea893d4242a44594313e23c879172925649e8a71564c484826cc736441cc340427e45ca7a025248688920e3349e8c33147286c88ba122a4729222d499)
(k 8 37 0x4eca9898a4e4cc91868a3e2ca31d2d12205d4c4c58d32e4618989532d42b45c91e1494f51704701062eaaa30ca997911e5c89f28622ca89754c4408cd05a2244696518e28c3a90140c25447d012ac6548098a16a214618ab22e1d49d15118a8489893d2a418e8994f29234480957206b7827a62889424b99430e25448189518e2b4968b951472827d2d1a2186a488d28a5543a8e51528689d9034548385b9132a248c5193323e344819170ce22c20ccd13a21c4a9430ab30c83841a5a1864f90f12223c4b4ad2122a4d9))))))
(br 97
(br 108
(br 82
(br 99
(br 137
(k 7 17 0x96a76144165410a0a56848a0a622ca35d350411745053f1412128b89584ac33a5a4d42ea825ec9f89aaba26abe89fa6222e2c83b853136849422ca4d49392f0a0b226acaba564c450d9514114125da71516141d4591751bca5a02276202b392f08f52c4d8592ba4fc63051a561f523)
(br 102
(k 6 17 0x26d471170472623a92924a4d41e46714212e259234ac2c84049b43c1595f0afa528384d85322e4fcbc94325e52c8794729a4248094126a4c49f)
(br 81
(k 7 24 0x3b88384aa564c97d095584254532ca564cc98524a4a44ac9b08a5742864ac9b07525447d350475048104297623e8092514449c4bd2b1e42564050723e4d44b12f23e2569194b212504be865164214459591365c894822d2d1f49f09b24656d4709393e4048f)
(k 8 24 0x135069c5f18b58d1f13e49c1249a9ae34e4d826d355f49509689535ca183ba3e6155907d0aa1645593b11a2044d4615142b24aa120ee9284d9252764ad650a59ae9482993113649c4f84da6a1bc399235044ac5345052b27e27c28a5a114c293b2fa25647d350691f42c8a0a1210a298b92ca10947d5924a2e8938918bb0861ae4b83b8a64ec1f49f15645d2b027a5618c8b89d0821944f87d1561fd0112b25425d4306b85ca86235492561943487508a13e4a8988c221e6ec4725a2629a84955113a1fc811591274d46b92d20664501027a56a09361354acbe92909e054d39231561051f4bc51c494949ae514a195d27e48ca095f0d74c45352b5844048794323c29a5d48f840ab2544a291730a9695d2fa594918a8a5249507))))
(br 129
(k 6 19 0x62aae24c3f87d26228a32c4d89d25c3346717345c27cb904051f1469a9232ca5049986731a5fc59d2b13657c26d250ea3b85cd1f29e504c289b2764cc9294b23c4c48089b23e4acd7)
(br 139
(br 64
(k 8 30 0x9e4ec18a899ab2c651cb995f2da5bc6b943292958a0a4e4fc9989591327656c8f93f08f58c20c211322dc4b8bd8ce22d3508319113c9a93f5940554d50120e25c9f991282a687d03f9135852d0469065649d0629132025748487f14b4944d5431aeb091f1e4514cba5e196202479562b22568997210930aa496d33260c4288b20e44c1dc209355044b591163494176278792022ad652841435644aca11e52930214311c32c8492e252a093530a5cc2d94b28e56456d0112a2dc878309561fccd)
(k 7 25 0x8091e0ab20ea083092725a3289a9015844893f21226a2568093f25a1f4beb7211e6e5130915649508f19c928838953344d49d09552c5c8790cd4a41e46693e19a564b789130a2e4808ab10417c0fe244950fa284a591310aa284898523c928b913a4a43c86714c44c12aa094b4044ac93a1241c5152d15952423d25101334285290821e444cb91dc07725caf9351ae43d2b1261fca191f2e6274558b91732552f))
(br 149
(k 8 38 0x41c55d2f12e184808911292849984898a1041984f1dc1d81b0c61d4b093b23e60c6b93519617c4d897a822be2489917515c48c651060989063143393e61493841a8a0a14a5071454040d450ade18c22caf87525e25e948ee2522f8458c52624d8c28811940ee94a3e6683b80e82f24e0e61fc308430ea18c238ee47c4a5070a117c27c9b12743ccd06610413e62c8128c694518ca13e2e8978812e56709690225aa09250b24c49aa2607f0be669560751ae49ca39311565744599712216497a8216349c98a6a6143e89a80eeb3a5a3149d85914222d41019956988a29328082ad314fc35c2025052d06235cca88d514264ab1351645083991612450491262a88405351e451c5d54d20e49caf86bb0650487a9230626412855a86654968c51611d43995f24e8492a1360fa8985f13e2469493529262c3c96f25e2ac9d)
(k 6 21 0x4c42548f0c6534ad8d725a4bc3289da2612a0954b48f40455d1f14722c4c81dc9da3e53455d4f2c226c9182d24e4a545032a4e55c4b95627428c319720cb4a4a191323e9f8404ab1041f4b38509634b4a189712251d07)))))
(br 148
(br 134
(k 7 22 0x2d612c5c8af8ab1725c44c9310a33145084da5e4f859d2b36623c591262a22844bcc55f441d2318317126d4b04c96518a959351265f49395909f53c3494b3342042ad2729e22c8387712e4182e5311465f8ac8cd0ab264a78c525e33825ec38cd3222fcc19333021452b2dc61ca894b2b21465c88306521c4590724625e9697604e97e21cb68651569884e92b07713cb690223452c7104ea62979150c22ecd7)
(br 95
(k 6 20 0x1412462e46294320e2c65a4b288d12e1e45cace0763790f0e257c504519230756456b06f4d428d9f0a33352b11e458ab)
(k 8 28 0x2825b93514250caf9230b728c838455072824c44284c98a48c658831362561329899a1a419a9595922a4689190e10e204519722562e5350972ac28c9a9232b29289393f2849f06688d0e223ca894927caca1e2b26b89a95714f60d4b043d3129257ca08974ac2e44acb71dc2dc9b1514944ac7107912b094a10429361d86b95616e3392d0d750cbe8932b29784f8a318a5d82aca347c6142dc4b8774bc1425b93524a604b908116ea585ba8224c2dd5914b584584bb05c85d8721d4a08991ae43a0e09f204cd45c2045d9250de25c9a8771a11494bc4255f1764d52b0d21723c9230bb52c2ed310ce20e48c9a89b2961b4ac8ea1455ac91ab6187146958572b25b85d92f47c27c8708d13e2dccd0a30ee4bcac88f20e21ca59321654bc8f91543c52c8a8790b9284a2877126176469070ea2644d9ae10a4bcbe94b0d71574acac92d0ce4fc9393126c519232acc7)))
(br 154
(br 76
(k 8 25 0xa899a5243482552b4c413e48d2b20c5146512252c255012b21ae19c8089732e17ca192d24647d2f0d712240c939232fcab2261dc26c3288197e1cc25a8097b1362029592a27ca30cd18e07745c4191f2de1e4368ca0a4208a1043d6526c752dc40c4193a0952fc8f055a622624ad452fe1044c54930a2fe27d7910223d1505f895514408a110635c4acb72e64ec879552b22754f09109f22c328970fe4b43486d1021c40868089f23e45c4b89102c27d3f06b17e49c8b8690ee4686713a5dc398d711e20c262368b890628c669550e61551ac818ea31c4f822c612624a8bb86512a47830b0a06d4ac478e213a2089893614626c9590248cab03f2aa02c408409ae2d29589f0831cc1a5ab09d234b704a9310ce959420ce58ca491729e4fc919594550d)
(br 52
(k 6 17 0x2049f071095234a089388d4041c56910619a13a4a9022023288f172559130c21014343b89528222c3c94f13e20c8993620218ea09790b245c8f8bf0c21dc4f88319a5b8958bf15631c478954c427cbb)
(br 64
(k 8 22 0xf24d92f0b927ca7903146172292a1a561dc1365199616f6048f12b2ec4bc8d0ab25643d011031732551f0a89728982e52b2dc122438b911a1748f92f06d44c3b8b70532544b8bb25612a4ac489462b228d0122a1950d0514809271224a87f1965589712f27cc089796e23c13aac9670e223c872962563b9130ca2ed17038a5649cc184aab253c4394d27645c5c51323e0ee209250b22dccd03a843a96082518a0a26514aeb024bc28ccd22a1e408750545254065011492e4a1)
(br 74
(k 8 24 0x1545583988f13e26c831461e424e404ab23e44c5c50d18e2ec418ea36e2ad310a08ea12650ca325a0b2808988f22623085528a1dc5d85d5d406393a25ca35c45086687221a2e863202154a29170821b42448310e108a5951524176809692a21b438895a922c6c39612265d419a9591624c4d8650f2d084eb1226222810cab1161464e83b20223ca485528a174bf0910cd28c99913141404404c707a35cd094921e20c1d49f0bf23c116558711b42744909d1142a94517617559)
(k 8 35 0x4ea1a16ca39412fcc286f12e1fc6d25621a27c1f92d24a25c4384109e4d85f06d20c4595613e518488ae1063983884891a2e84e89211a5b8388c213e478bb05046d1ae0d4266978ea20c478872ac8985911628c5b9420d6045ca68972455929e8686a164508ac93e094b49612565444397204c4ab244998570e620c508410aa2dc5d8a3116124478ea44c5c9172565251510d1010ae23c5d8b722c209313120b4308390ba3284344e9512348088a17227c27c9d1e45441bcab30a5844b8490f221c228bf02ac8d2264949d0f2244712620870ae1149d28c208610ab11a6685f8720e613e5c8ba2a25d8c613128a47cd094912f4ac3c942072388b90b9114284cd0a123cc702e8aa27ca48cd0c24c4208831161fc4885711e5644b84794621c318bf08a1e44545097219477)))))
(br 92
(k 5 13 0x13647ca78bf21e48c2451708b4ac8388690e1e4b0957)
(br 76
(br 138
(k 5 23 0xbf24e21cab8410ee53c8388694643c5b8838ab31cc08a11415149d886a26282999232ca45c3c92b)
(br 166
(k 8 24 0x14921e4d85ba3e45c28c9898512d2e6a28c52aa40448d2f17518e314b98d710643caa96e18ac08988f25a420491893a8e4a898a9295847c968eeb78409031161e4639491564e82621452b2aa47d0d29260c14695a0245c4893f2de05d2ad2d2065f89185585c4c52dc5fa56a082dcc722e848244bf23c09551c66a56314b59232b224c4782ad0d21245ca089d12612cbc97e5bd4315910d4ac87955302644818aaa025a4a096f0f227413a5b93e23c9f94953c5645089117e49cc09490a34044794119a45d07)
(k 8 22 0x80883a8253c48c9f10d244c284893619435c27e9690f2624d886b0a28aa496f0e621a8f89fa9e0514c42090a194b70328952d61fc4294616e639231069585944d88d29250c238d70be41ca28a392a639420ee1e43e93f1424b48491f45c1941c4a327447826d2b0e24fc4ad470cd20c4793113148c5191f21a558938a30314b44c4489560eaa087112b4244c4558a30e29f82dc8b19422c8f131256368518672ca18c3c90913623c4e86d156b797e18e4344791f0ab2fd03)))
(br 152
(k 1 0 0x0)
(br 102
(k 6 22 0x16511a0832044ac954043792f2b248c92827ca11062449f8672664d89597e5594f1250594810955150124a2023aa564fca3040a028985f96e45462a8241c8f90d)
(br 95
(k 5 16 0xb729245d0d08a6143296512321220ca4a8a49c979330621e438903)
(br 138
(k 4 10 0x2ed130ea6545594f0d25d4ac89f)
(k 8 31 0x4089992b24650a8a49c4254901dd1702a8832352b2062ac254615143295d0da524b28750c72925840a11d5131565244faaa256128898aa2ca438612962aa808c882551432893851a565348b8392550902a8255912344594f2064fc9d95b24649cbc9c110aa28ba1761715152b0ca839755045143069591333a0b4a10ca5252d031d1319620c3b8870ba48ca592f33a5250907545c2a86512a40ca794d20e404ba8821362ce22c5254b604a789f10e25681850a5e5852508b9915144a84a99d2aa5852b286574a48413144246294f28a19451455089a5a4042a86510a20889aaa0d6ba8b091721c4bc959752c253ca593e10910a514a1266194a30bb2564a84aa0e40d6d0a312a1d47d040d412049288088d20621c86946156508559760aa6285d2440c894949448a8209128ccb23e10e418c50fa23c4049529e44c27cb70f24e8bb0e2ac81645d48d12a1e43891327469))))))))))
(br 128
(br 76
(br 134
(k 8 22 0x9d1592d42fc9109119c9597104e86730628ca094b26651ca4a6aa8847c91534574489514c4274b98b996a898564911429389a8a28afa62544aa96d6652d091091545650b711e3145289507a5c4509162b29484084b8ee0b4a285d0d21f43989513631c3f8629162924b49f07212a5088d12224822ca31b419c8f89aa061475e42d5352861b52d0bf082284b8aca0a36248b02fd2d5e4c51171635945097511628cb894329e535490bf2ac4b45249698b2944d4a094225aa890326c1565f8a529a4e8978bf35a948af8a0a9e5948b91f25e25a899751224cc939454ac61)
(br 99
(br 90
(k 7 17 0x26c43d7325641c5655715744caf8b7a9613547d5d13d45c1351dd1f1ae284b29070c24ad7112b25e47c479071aea48958672da52c89847aa2a08a495709325e52838b020eeac90714b47d2909b0ee9384bca38964ac23e529490f24ac7712949c4384930214a9e84d0ae4c44aa5a15a41c9d)
(k 8 23 0x11c4b53121e52cbc9432b226a8f83ba5e524508a094b5944b4ab07516e2e83a89e2742b4870c889f36a9a89d2be40c9687d2aa2842e8451e42544d8450ca14255a9a25e52c4b95f29a504a498528a2ac43a5212a1f42383ba8a194ac9461464981cc3f90211f44c6119924c0e84d461114184252064f45144253d302c2827ab22822c8238611041749a96f524077665351994acaf84513d35c938aca1226a988a492d2b24d49ea9a2b2a58f228c4d4af9412e645c878ab1422f25247314640c5cca6a3e0f296823c9791711c7f07324c1e59917b03d645592540f426cab9312ce1cc8f92d12e2869e89321e116958f2164bd90714623d2908f274a5))
(br 129
(k 6 15 0x8f0a55144684b0ad11e5ac9589a93a5f8810b3a562de8f95617e1cc55a5a22e4ac4d51f6acac8a79175fc5045048b1454c49982ba5617e4b89f11f2d414a22c5aa3e968791dc12e8f94713621c3c9461655153d)
(br 139
(k 7 21 0xa4a8a47d352b25698127a1e42e90905d08b244174208c26043c94a05285d5147718a1e44e91f6642bea491f09234c2b89d2fc3149e94213a3a8194478a5ace4249595a50c408970932742565b93e15a5085fb0247c1022c6a491f26a3c85917e43c4e94a9489a852ca48f258ca090f4a46989d2d42d42051f0ba2849e956109156a297b077116398328ba0ee4789f0bf1b4d597f24e4f43c8b52544bc3485b942294514810fe16e4e89492647d8b)
(k 8 23 0x8483d1fc2686d2ca25c4884a8b388121295916a28529421d42849794b25a25a1dcad17e948948aba565a82fc8b282254c505693e09f2dc692aa3144b4bf14a28c5a93a0a34d44589d16a116528459025584ec6995a1e4cc8a12262444a4b516c0519420ee3f92a275450bf4a45a852aca554a5a3e252314a48192a21e42e979129294a388f024a524f8ab12211327d6f212a68a7855c7720e948a4a5e11a8fab212e4b4504b720e44ca68a312a1422f8bf23e2958b089b8228c93)))))
(br 64
(br 148
(br 144
(k 7 20 0x5b883142c38870d624c5d8ab14618a1a42958714624c8b06723e3a8cb19a2b46985653b08685aa4869ad230a0c9b525e19ca18ac8612942b4cd0d70a547ca196952c3e9272d452c6ad5930a584ae96f2ce45ccc9071ae28c9391f1969a8a69612ae8484d96125e4349991f29241d2d)
(k 8 23 0x849962ec9f0cd1dc32c9d0cd23459cb50cb16c20c56a3e2ceac83ba960ee9785a47513a508a592614652c65a5a0ab9674d42754b1a657ca092d27c208930c20f297a922625643a89a89d52c1d4a1212286b68cd057c772b54512b4bc3354114b61428c5515709e1644e8518fa35c478cd0cd284a512f1312b46b87d2be33457ca4a5641cb531c27c284b536252465879136294c501a559356a48b519a59cb08b296d28a6ccd09334ac26c9314541c1dc314939332d22ec4194218ab38b529616a20d430775844795907724c19a509413065250755c2c6939333225a4ce94128a2841e54b1494bc838650d66b85585691a1065284bd4b1e43345b98a2b24e89596a2b25b4529572c6a48b4949296424a299121d1f0a1a92284b397f16a0ca6b8d320e5849591f33243d3505293a42427545056ab25a94132215a669968b8328a586b5245f5352ca25e49d69143334574cb09b4b50d))
(br 132
(k 7 24 0x44c2a89523e49cc496126270413e1cc755d4a4845122194ac9a5141274c28a494d11e2ca8f89114d1dc5347911652c47d5908f92a2844783093649c5052b45c4e84f996057534a32945148b8932e64ec2c85529259446ae212632c8f9b534a6142846594a6684691f2ca49d5d1852ea34e8f8410a526c1d4ad09a24c658a12565c5210bea8231d55)
(br 164
(br 144
(k 4 14 0x1fc458931561163092d2aa5445686d18a2d469849)
(k 8 27 0x4bd4d2565843150d22e21e4ac8bafa4ec3144e88b92710731c4786b1967142e8d2a08254a52b2244ab0314958cb05a28c9892f25a2ad751a6a090d34a1e4390beaeab88262be8d325a0b432a82568a110729e43c8f95f2766949892b21a21c5596a25eaa88b8a11245048d30a25643452aca2b2a28b78a115514249cbe86314619653d4d11e24e9d8a1967584790ad2fa284584a30c61c847c792c213a9592f24e31ccc92a21e18d4511712a86893a822b629e6b86352c284274a30a12d4488be95a0f2a587d21c18d2d1562fa4344f96110d274ac8cb11f40c878c725630a1366245f4ad24447d990615145644509d4bc1fc550fa285170a15344904887f1563092d18e22c2085293a1246581a8c193b2560e68b9591264a8a1a9622e49d2f1454b4ad12f12a2781ae318ab22e23c4f92a5d8be92d12a5b85d09d1221842b47921c5d4294914341e4a11a535))
(k 8 26 0x1a4a298520e2851721e40cae897a3e2ecb088f90d4b4aa9511464c40e652879262554c714114a2c8529754845144916a28211f40c1e5212c232c5d94128a5295d06988b2625687f1565442541e4452748f8c709d40c2948bb320f24982549d09d1e4874d44d43caca08f1a4552aa0ad14a9a9132c2484aa98b2fa24c638ea09d2950d1413342dc3495d22e4cc418a78820cb2750714614a8181518e16c4d44d11e1223b92119a2c83c849c693324c5412425342498a0b218e20c2c8c1a1a9a886a820b28b8ad1565aab212a2c626c4b88b2266448794a0a51a48d141274ab9510b8a9a968a08a5164694baa4228a484184950ea5442c8722822484e9462d52b))))
(br 80
(br 148
(k 7 21 0xd256821c908d213e698970da434551764bc558cd1462d431cbe9310c74acb1858cb545c1650d0ada4252c418958fa9a83585b8aa4d4d31351a44b88393a262558639460694d46d0c70da848ea10d1762a9160d22b45189d0f231c3690d069144b69092cac285b8d319a1e45d88b05928cc50970afa425242423b83ca7a4241589b24cc709f0e64189097623c468ab0672c68684b4a4909176909160f2628498c519623456879334a5)
(k 8 29 0x31c27a6a1dc0ab5f49e98b1a4aa8b518a1acb78870ab4341c8479a611a168176d492a484491464bc4d4a6a5a545490392c6144a09b509261c699710a523459061ca5052684b88d3282a695d2a24c49696501a54d2ca4b4a894a34cda8b71768683107a124c28c51461b4aa8b51651e56904589594a52462927262b48a31220c46992d0aa18345cbe93125a4ac9392f4d42895127aa284f5352e2cc803b98e2897b28632c4894a27c9e95d282a684bc8f93b16e1dc1dd45535171454ac1cc6b0c708b2345d9560790be32c4989b122528ad0c70ac418ab0da5747508f12f31cd699914649c5588b30a1b4c492d594505551213150908d10722c9d))
(k 8 27 0x2fc518731560e49084ea120ce13e8984f9462be5f88699a25457d5105922c1dc2d0a2a929d88b8a493a84849a422065594a1134d40e4bb1244bc818bf256113514908630522ec4a9490fe17e4e9090cb2aca509d2064c495a8215666a9a0ab1a48489f21a1f46695d18a1b5651592d440c1a495117314b28be917424a08868c544c2fc898fe4783488f2ca32c3b90313a27d890a48398832b20c43f92a16c9089f21a32c4994a18c0c8590da26c248b51741a43b9992ba1b44d88d0e61f44a8c51460694848784b09a504b291f1965748b9030da4344e86f0d6174438bf13628c8f0922d47504fa6a23cbe8ad12a1dc459652ba4ac909790a552479))))
(br 129
(k 8 32 0x1250a50d69a84d2ce5545f96d1364ec8a94931a24a62845499031654b892124a5b44897d19514f35cb88a52920d721e24256a3e5fc35d4f2e626c53c8f13eb785292e132a386b98e5f44853b4d4d38ab4c4274a896318e51c09d21c3bb0e31ccba5e4545593b4ac54452821d9525e5c49fb2214a2e84c8d2132ba8dc9021328a8a3956a2829e2b29793f2b62c6959231594542fd332ea2ad9918a4ec9686d36a484d39454c53d05dd472fa58cd38acae223c629674c44acd723e8682ad3158447c9593b22a469720f23a83c92613d294315491165445194f2c243446a9a14a2d4a486b26aa0965)
(br 132
(br 76
(k 8 28 0x1592b40b78ea21ca29854a4b712928caa97325a63c4a49d0c5174568ab0b72544b450a8e129284ba8b948c12a629290fe2143a94a9589e8a081a49b14295897a26276a889eaae06d505711d42284da521344a54513b2525c48796d28e5cc919570fe4fcc28c21941472dca121e554c29712b228c5c86509e8ea52aca15a254d712d274c7143146498215652fc31c156294cd8b397e2052b12661c568958bf43c9694b4a4c585152935a314a394b2ea4f4cc92d2e448cb2ade55448c3a8d721eac8a892a2451f0910a518aa0895a3e4c4439712962fc4a95952426c9e89f2522744190f12230a4f441891082a184f97235c5fa9a06394a3146688710a254aa86b156508a6a26274b88ad171564564bf02ac7512a20430942274568bf24e23c4ac6388529655c5f89d50c514c5050a563146ba522b649d55504284948bf25e63c5287f2e2644628610e25c8504a50852ac4f8b924517)
(br 172
(k 4 9 0x24e4f49791f0ab4844d92517e2424f4ad)
(br 184
(k 5 24 0xa2943081214b296b24652d292e43a9132aa4c49094925a24c658498855041dc6912a174668c5)
(br 146
(k 7 25 0x15708113b09d684a132214aa19452a243d2b11e35c8f8932462fc6594b12f2a21570a150d2b4a4628a8aba30a9e95508151ca5aca1741649e94528e2746902de9d9434ac4393d126334918bf296948792344ad490a124498921)
(br 92
(k 7 20 0x2858528a28ca594d129234969492aa3141465d8c718a1464f427aa4a3e23d651491741769e88127ea68bf13a528544bb0814846b8ad0b26249589d18a1b5130194bb04a2fca527a0e4268ad0da6542286b27e6644e95518a17531)
(br 60
(k 5 26 0x9f14a948c708232c458ea5243b9852ea1ac45cc52aa18e4a8949463343287f0a52744784095a1745f88d)
(br 80
(k 8 25 0x1461569e92b28a6844848b12b1244e831656c4a9234ac1b51325e6846b830a8aa089586d286ab98e12a8f860d3d28a574be84d13a3489e941342545292341a43a9553124acbeb4a6141554fc9d893a2e24212a4e89d8ea714659a119a958cea5e4b541252242c2824242a528f8585856948112111747c485290979769584d98e176898a38ad2c64ac44cbb13615641929102a088999a52814545c89b329583a91327c8f8a32963344fc2ac9494545c3591f08124ca688b57425c4291f226514488cd146554458da012c584812be1a52b2463aa82256a88919b74a45754d07547cd094531c29449b0ab28478c7156334a295d14527a09426a821ac44d5513a1b44ed294c411e1dc4a54512f5948994a1b44a4b7146274c506395b4f49589d08228caa895ade584438b28d622eb394b08527c28e47d4d48447c950a54c41754516531549)
(k 6 19 0x4984a8731410fe40895a925344184a8ba22eb988991e5289b1274f44acbf04a94a5589883ba56458458a52342544088b2a248c4984d13a56829aa192b29521051d215351f))))))))
(br 92
(br 148
(br 64
(k 8 28 0x5193e4341989911649c8b8c390e5644d84715648ca585b1c720c4eca4a1e21a4ac979870da13e639ae12f4ac2647d09935c479430855649194b55c1dc59d5714935cd313f30e674a698129634cab9432d648cac93548429634c9195a5a44950f1252344aca10961326b8518ca142418569568f88fa5a0ee0791dc1e51f58c519210b60ad31d5111734c34c6ba1a22e2b485042a2e8785692b0ca0e23491618e50cc296114627c979214b47f20e08727c529211ae10427c5b08f1e45b84f8da26c4bc990b508ba563c86d25c1e50f0be90e48485314154558ad13e16c21d2d10a11e0a66391f25621a4d8afa5e5188688fa5ea583b84f90e8b830a35cb512b4ec9a88d5444ec411596946291548423c298d713653c9293125610c308d20ab11a2788734c4842848522cbb)
(br 152
(k 7 24 0x13a1322743f86d1ac308b6a3e28c5f85a8f227a4594507917e434351710c55248504f98a1c85aa4a21a31c4d96115a4f4c093517e5284d4a528625c438bf10a1b44c8ca25e8a85f834a1a6983589d9493226b44ca564353f0c709ea6a1b45fa565b46987921a3880624f8d22924ec990b621491830a1a0d647cc71142d4564a51495145250d0ca4f49291529a6b451)
(br 40
(k 6 14 0x3c91628c0ca8f93a0d65a81dcb511a3f8bb0de2562ec5094a2c24946d04692314a958ad20e296b08439761845198e2e229517061142348c5)
(br 52
(k 7 22 0x4ac184359ae26c1bcbf0450f49f84589616a1424e8b20e20de8f8fe0d64183095a2562b4630468d63b84f4612ec1366395724a4b4b28a117e9781f4a114a0c42849d08a3c89692b1352844b87929e41c5d87f27c26a8f88faae10e5d8aca0e116428215ab4ac9f89e92b10a358a187f45422cd34845c4509b1132714c085915a1e4284428ad4844f8da1074b427ca114b47c35c611062fd0d08f27a22c4392316e564c5)
(k 8 31 0x4f92117e23c418568fe1144d87115625c54443415c2d8d335d212943283b89b1211fc9a9170e62424684b52120c3288f10e34c5589f2ec2143587908d1a63f83fa5a07d1fc3907f15c630a123e34c558970c6164568711341048b93523e454328bf14a4b42293a0fe09088249c4d87d22e434a289d1ac2dc3b9062fc485490ad1fc4f8ab1ae4690703115c4852d0872ec8b05189f4841643c8e26285181893e0ee3f8d30c61044e8850c522c1fcc717e4c84c8484a525e28c5b86f10e41c4d8430852ec568ee4f43c8d32c24fc17e2148392154447c7927a5843e9710421c48b07f1321ac4384d21a5151706390a1344386f17645c168210724e8459420d61dc2eca52421e4451844348a89780ee69a5643c26d5915623c284830b748c0fc791ae3588717e4686f0990e44edb1079584228439761169084d06b15c47c7f0b7184968ad07a3146d)))))
(br 178
(k 1 0 0x0)
(br 144
(k 8 31 0x45c47c3b85bc4d13653ca18488b65d88f8fe0d4639590b56649283087223418e8f8810ee2a89dac21765084f84a13b5c41fc394f5350c29761223590a6d42aa42b1a04d215490b54b44f49d8a109a4b4a497d36a0d42298d16a5646911f13e49cacaf20c20bb4b42a87927e34ca394d1164ac1fc810bf1a45688fa6a2a29d8c629a072bca2e306534534d72565242d05d9021763095608fab23f90d2564ec3084a09f15a4ac128bb1a45f92d0429e94a1561ae9da2a22e3421689f0e613e318409760e4c5)
(k 8 22 0x14d52411e2fc691064e8ad05a1c4ca88993e16c628ab27a25a0caa284521a18eaa89693e23e5659535a13a4bc4d95127a6d4a29952948a88f91321a564c526431c4b4868c713e16c569325f48a9021713144e83c902244a112b2e21ad3b06114d5444e88b32a094af85d27a5d88a8da2a22a2264c70d21328a87108134c1dc91115434da8455495e4184a50690d65084ca7a13217e1f447a3e4549d87910e4344893a1742744553b0f228c958a108b2ec9e8a512744c9f4d41a4454a496328e47d3b2564353f))))
(br 164
(k 7 23 0xc2176949772f2614a521a314a08a085b96b4a4bc8a324a4f48a9a655414a504629552ed270720b5a52698f218e5045d052a52504929152aacc8408d616b4a53f13b24e244156a69292ec9f84d2aabe8534612821b4358910aa22a9f8639471224984590a24ebe863a4a116aa91a14aa885b5294b46ad31)
(br 180
(k 8 30 0x12b2941d42ec3098e1352ec4b88b0f2479250a50e6498b71021474d5150d62264acb51a45bc1e48395f2566394d2a253d710a388131c5905a8a0a5a2ec1848b16134c5b8791a461c592a26b822a408a52de61c3c93f25a348920d31431d4418850829591725a18e9e86d2ee1814adb30770b696a6752b14626c2088536a234c29770da57d9b08b1f42d4204bb2ee1848b8c72dc1bcbe8d62be53d150b52fa45571020976b585291f24c4f53505d8930f26b97b2be56c9f98d10a4ac4688aad68384ed2b3344f5274a453c2dd2912b44cbb95125a49ca39314340cd081294ca87727a2c9710da16d4ac5289f21a3a8529169493131e51c4785d31420555)
(k 8 30 0x14a6389f93d2820e4a898d02d55718a455711574ac99840a7e2be4792f1362daa0891a7a52c2958d53c19a2a28aafa1f429e958cd15a528db98e2a2a186293624ca59354ec4accb053d2b504b095d29624c9988b20e5dc5d92f27e5450d0bb27a3145456d13d53d1f08f9769392d1350ee0f220cb693b29e47cc292b12e27aa58c2abe135910aa0a22044708b5f4368528d206d1049595a1765587319606913c2ec812d41a63b90e2828a8408bb92b6cc1dd6d24e6545a86d10e6284cc772dc714a595f2fa24c9f35d29))))))))
(br 85
(br 148
(br 108
(k 8 26 0xc709890e5246695a2a42a48311e2e4294bb17e0d73349908b2beb88508991523684c8389962ec5c94927c2fc5d0c71311ae32d352ae05d4c4b3a862942fc9fa5e11531d4119a2c28b8d217e35c6593f1465245d8a50d62e4478830ca28a8b89287528428ab8b0a8f8548638e248c6691a03995b1724390909f0eaa191f494564cb24e2960aa4d99a174518b097618e9793f2e24085f845a621352649289725e33454ca695711a31ca9099102308711966b9150812844286b89b18e4bc4c88f27c58c548852e42e4bb4342045a45b98e28c2e4a52a620c99957054a7e4bcab9530e64ec849511ae25e35c5286b0be15c5193f23e6388b22e27c4944185710a4c4b93341ac2943595129a594cd14663d5f0b91ae38819c8b90235c4b89d0ca20c4d99615d3344595a19620c5c8de13f2ae5b8732be27c6599f0cb31c1ba4623e35cbb0989332dc2dcd724631cbf08699a45c5f866a8a4c4c189b4d52b)
(br 128
(br 84
(k 8 25 0x27c4789d9351ac1a53f11228c9092d13a6586392114620cbb14518e438439421023349989d0ba4b49d8872122846396e19626ab0843a0e2d29583296e3e84fcb182511219c9689d05d4f4cb26c19a26c6b8bb126284c0949514a593d2be9888f8a284193626a6b8d21369690909b18c5197e0ca13a2dc63a6a4c893849936428bb9212c621c5f9990ae61c4f52d1310ce15d270614240e8b193f4ec25c659ae12e5b88507b10e4e88b08917e4184193312e3f84092d10a5d84599a1964994a08132c32c5b8fa4ac4c49b081334b5)
(br 102
(k 6 21 0x57c5944113f41c5945194a4cc9d85a93e34c418569164242d43ea4215a5090202158f2042057d2b2424b4aca4ec6b8a70fa6049088d0ba6945f8da14286995)
(br 90
(k 5 16 0x6593b2044ec6b9870ea54c56a421ae4b44285d31c9593d14626c4ecb71264c4204d3)
(br 80
(k 6 16 0x4f48694b1764844d4a99952ba614b292d13d102a2843a4e14a90852a1263835c4987d06a234439024ec9e852a620fc56a5e10931c6b13534c424a3)
(k 8 31 0x7527445899035d272124ac2f90711f29c658ad2943a86b12d2d25349e94125e52ca192b2621aca331c9d832ca51ae09690222c9a94a35c358c21348682509217446a4219628c3f8bb2564242489d1323286b8da1324d59505290918c41933242194468871ae1b4bf0449433261cc9e92f12f524204a329a0944c8b714d0d45f53530224e10252822a1210265a5a1124985d31d4505648732c1f422c8911e20c568b726658ca50da15a4985d13215a5f8750659021f49e95927e22d3509d60517022902102528bf27638828c8693d32c328a710623c3586312642421240a4228a9884389223441c8b0ba2643e9950849024d84d96e2c65d93b03894a4244397e1b4850184c7204b48291164345d86927a26431cb709760428c310c70c72944595a14a5f86d2124ed651090b2a1235ccb1764cc2e89b27c274d3)))))
(br 132
(k 8 25 0x5fd212c61432a648c1d4cb294458a30a11162b4cd15f2ec358b73162e462cd317e958329ae1ae498668bf15a11722c8308b34c50cbb2142149e95929628c5f8cb106504478d751432c36e264a50752041d46d31ca588b9060cb20ca912b34c5c8429762a2294bf12b185284d70bb10a1325f8cb0bf2e4614ad2421d57147c19695850852a3e4ec33481126639271ae18e3a8b92969882d29793d19a2e52b2965649093127c1a14bcab8b710648ca98a31a632c284a899a60d2b15b5648f8b492b4f42fd31296928e5)
(br 92
(k 8 28 0x1215442689b1631b429c8b0de2a41e9421844285497e23e44830b12524175310469524842d91721a5d84f93225c27c8108108b214448991765682643593e0bc2843d0ae1848395323e9d8b18ad4b422c9d93114e171564358cd27a63495a422b28689905e698b192b0810a655c8b92728620cbb2947285288f0890891a45d8bf22c097224458d28689093e2a67281b472a4227cb88514b41764588f25a1b42b89f09a2fc308e2112394a915f21a98825ce514e204b09311763345485b08134c3f04ac8f8b690840a1a27c728bf19aa888f8548d24b4728d60b61a4458a92341a41ac44a3e4c81cc9694e2424082516e264528a9284d7)
(br 68
(k 7 40 0x204c70528cb0f4d700a65085d0e21ecd711e2143f8630e6014a526649c918830d6194ac88725a4fc4d8cb13e27e8aa422341ae5488b2a24544288d08427c6588d2740426b96a0e621c4e89b24a2d45396e1ae48c3689f0d6454ad0d724e3a86b9a614a518959ca24a5f899)
(k 8 30 0xad4d429c9394a1d426a1ccc725627cd712b2764d4499491ae8a82953d23e2052d0409966989a8da18e5b83492743419a538a326a1b44288f10634c8b0d307535c1a5152ec27428448cc71963382cea49912f622c9f97119a5948b97e1c4309850cd1ac408a288f85f90698a5658426c528c732cab8668832856306b4ec2052d0b19073348692528652498835a564b44e87107f10726634936214418990cd2d44793e10e49829220ca090a204499652944792d2ae4ec509071165d8939ca08d24c5842e8d223c3284ac6b2dc2945052d2fc4f49583497e8f8a488f97e1369da6210e10292942142434958bf0d69089f12d32c13e3589b0ce284cd08f85b1ac6592d14a5a8658830a54cc504b52b224ce535ca9))))))
(br 154
(br 108
(br 82
(k 8 25 0x10235c9513615d2ae9591724a49c289962842444c52b2665845452514750447d3f13149c495173341331cd2b1744948f945276a18b0865a56a48658b38d731c8f90e19a47d8305699a23e4a89b5641965cc9d95947c26cd726620d011171521466396e24e1366ba9607f10e40c498530532544689707310e5693f25a6389d12247c998a316e48c54a5e11f14132c47d3125e52c32cd7254418568d721c5b8ca0319ae4a9430e652c519332461ae508518ab91f11719c9388725468c8b1424197608728c8f15911635cb9)
(br 58
(br 93
(k 4 13 0x468870f645c479331062448688b1026b8d1)
(k 8 26 0x6b82753111723e55c24c4ad531c4319ae5743f831d311cc1a48d1315057509210e408a5a4e0870954c44988b1a45646b11e2346d0cb12a13a438ae1ae2fc6107f0a09364e9230e623c8f88b2666884a8bf0c222c4686920c35c389232de40c2b2808958bf27e49d313022868f898a762041cc4f0ba48cc71a21ac99055196254999421325dc4693b18e2b431ca11a25b8868274bf35c9592309949c478a1a6640c398810c627c24e4e95d09d1cc9193f0c222c48d312542745713328454d3b24413e4888328c54c1b52b09148c1c4570a22b4688a1a2e2469382550d0aedb8a8aaa3121c42085112e2625692b159554b4a3e1244181cd311715dc869b718410d2fd592d2184209271064ec6906392a408544a0aaa282b091a256998638d103393f20645c45aee24e8f88d04a5f88a89b1a256891a8226208286a860d72fc26cc721a51c4593b2a64549995722e49d2b264cd))
(br 128
(k 7 24 0x45c8f93f25e1fcbf0bf1164683290e04e97e26c999aeac89f0a989b35cc71a205497e6b91f2b617e4187f13e93812a6392d49c418e6136a1893a5628c45c254298870a293951116554ac93124450813a368952861cc4f84125a6b9311a231c351272b426d3b022a4e174998a90549225f9732762b4349513065d4968a12564c44d99612722e554a193b2b22b42192b234bb)
(br 76
(k 8 26 0x2563f8989062743687b0cd5444988d0c767424d5518550ca483d8c7037131184cd14627c3592a2625043596e20417ca108d08b03392a639ae1ac418b727649c968a304a2747302e97e17e6ba1a2ae5044348fa6245c9694b1944782343fae21b49393f25a2a2409410de24c334b71424d89889588328e4eca085fa6222c5699a194d1026d714c41846b8da1048b93b19a1c48f9572462b22344788b23e194d104a3486b923292544910911162b21694c4a9ac628aa09751426684c49b0e627cac93b29249cc727e48d15)
(k 8 30 0x918712fc17e5caa2458aca062dc658a893e31c4a8a90832842566b8ab95147c4aa92142308a588734428a95ac20832921a25c8b70c28688f28e35c1a2ac9612a4288c712a1c44f88694221a328ad09d4ad270b0952254a18b9127344a589d1a451c28d2750423e35d51099aa2aa8aaac227ea199a2aa564a48a4aea4cca5a760b8a5e1b44aa560daac88316e21c9f89326c2b25c4b0a1a8a826cd112710e22c9d8344872743391510d3344aab2196508929230ce4bcadaa213e22a4384390651c1786750c59c6590d0ce2546502b24389f49c3288d2664b45492322e51cc197528a50c4a99624a114cd2e2b08668a30ca50c549a90f426c6698e2dc50c9797619aa084cca094b2b2928a908322e4e97312223426c3525e122a185d12a1948f8bb22a6b866835c4124654c468832664b55129212d505270aaa4e518a387313635ca18bb27645cb48a929260c4e89124ec0a5640931)))))
(br 128
(br 36
(k 6 22 0x13105492a2644f4a12a26645252f2f2194d71434ac35c910c72b435cb50994b435d1f24223e13a3494156435c75096a924bc4c9a212f4c5030332229024f43a8b52424385d1a2284cb)
(k 8 30 0x6b93309d0a535c658b194227d271275142ec639162964bd3121a058c81184c74ac32d8123e18e968bf16308d1272ec4092f1630e44f90d0a113c20daf33214a2351f0439026384096a6b833a5623c08d47cd732a5145185b2fc8186b99606b14a5f9032762042b8a11261025d89516a488658a510e9f88f86ba4e32c9093d1772fc2fd3f116555310bf1034344f8b514224c6593624e1f45d8d724227c9d8a10a532d2d2a42044aab22962b4d304d846922348549964b44984513a2d4d104ad3113e434a909685b2fc4b8a3102262818c25642fd8106945c2fc9323e27a35d510d71265646d03d1524585294211a1ae418a32dc14a2046b8c228c730639523e83095a23e27a459221ae5a849a7624e688d326432c9895d0e625c4f90315a31c5b84981ea3e256818a113e66431c6d0d74342a26393613a3e89115a344990994ec5a8d313121c75))
(br 162
(k 5 19 0x19a8196f27e26ca18872962fc5d90d0ba49c548d71422944f869)
(br 58
(k 6 23 0x1154c4839331310bfaa20be22c8386b2de8f88d1514ec2486933445c91264254cb10d21cbe856ac22d2908659232824ccab921276938395212764c41886d1a658c3f8870aa2b4518cb2a2244a113a0ae52999)
(br 78
(k 5 17 0x1366389f10610e6597525ea493d1462fc5d8732b2234498a9)
(br 104
(k 8 28 0x4585c8958911755a4b78a9a965f46993122aa48d24fc4ad510910b512f146488510ba094188488c25a42053f0d249c5f81765fab221d792e4204951514f51f06507a4c808b2e46913b47c4c89b524a90244539635451f2f24cc4345bc6b2644199a151334308551765084ed514b41524699610627a5a42690d13629cac99a2d48a83d1324c452458d654ac264ad17627a594a488112a2d4912a24b5410b70a309b54c991592d4638cb149234548bb20e4982453d20e2b4ac9510b91765f51f48423e2ecc898325e32cb09412d215341c8f93149c812f24f42643599a0fe5489897248449)
(k 8 27 0x8aa8e4fca98972b25549e92540c348d708122c5494b24e22a52c9fa762845d8a51152fc08b1a6409550fa234b789f6848189dac223e4f4b086b92640c6592d10627c9f9521c407f61d691161442a9552e2504c48d32a62a4a109394acc80c2548459724fd2725a40c499435e42a4408bc8d72e44d08119a4f45f8c719619c4a89f12627a50a6227a0414f4a90e21544a89d931041ad2204a124ed48bc9a666ce289f15a5c4aa92d6d441c4f4b94547289e84d17e2ec22c699b528629c9f89b352584b93322840cb51d2719a4548389315a554728bb1a6469220b92355948449c9794b24aa496502b49293335240cb3961136554812b227e039265030cd484528a14c447c8d11f4f435d070d7524969721165f90d12a394498c719650551)))))))
(br 82
(br 114
(k 3 5 0xa690d27a504d7)
(br 178
(br 92
(k 4 11 0x50c9593f13640c5390723e4f4868bf)
(br 129
(k 6 25 0x10d097a1a5b4ab97929621aa18a8a3e21a6691710d20c405595144ad3d15a22cc295d2922d49992324a1b29d8d3)
(k 8 26 0x35c4e8890c619c5d8ad494418a48ba28c18821c419ae5486691623ca293f043819d471746687108a5844b88131c31897912256698d915220c1422a4449494accb14617619647c96a563644d85d19a20c751172444784491f1964b49f8b087d2a4bc86592223c149172fd0920e434624b388f9270e650c4395310928cc715a17d2a4b71434f419ca89ae24e5a84f4c724c35c8f9162124888699a19a4084fd1718e4ac519431494246688f5044f45ba760a928e544d715118551c5ccb1873434a198e18e9f8ad0a925c4088fa124ed2d0438d727a41cb398e49c21c731062b44886399a50841854d2b26c5189395223cd9015c6349c488670e620c3a9511b224e848a112628ea1847a762864384f50945c28c28ca2a128f896893434434434c716a544a193d56445ca38831262b4bf32d01)))
(br 172
(br 128
(k 7 23 0x2eca090228c9f88ba122b44993d17e17e1ae348730c6214658932442542ed2112e21c8b1412d42fc9911f12e544908ad2a60f41128f98908e25c568a32f258438a12212a182151f204a093d14727ac086b93d10e6589391f2d4c7043a2e47c9f93b364515030751b2514204450ba1b2c29910e240c9e8b521a6688692127632c668b527a36531)
(k 8 30 0x2b4b087d2a210a28e2da6b9752a26544a89b17e584c292518e18517e8f96111e26c2ecd3424494a8996448670d72452115158c18342430a849121ae5c93f15a335212c6534a2849b2233e4584585698ea8af2090952bcb1a15231c9d063a4a4b49f88322e3344d8ea2a24c81a4b94c45e49296315a1d4a8945132a0810456a62204929491062dcc28a305698e668989720ad495430534241025452508e584a08950bb4246b91222e47835c811724d8a89851369f9b21965244a884a3e48ca08d74f40a922c9f8d30aa4c4488cd29232c33a42172504698cd1969289d0ea5144ca1a09b36503))
(br 134
(k 7 29 0x4bc51912184c716a25c98979404338950d1a3e4b44595d2c235c4995232a3a8810819524888f9411025d9571a60932a4cb051d2d30256cb091f404a89572ba614a2b1228245d7d0cb23e2042a88316e2ec69891284624cd246494938a6a9229a20649d872c2574c68752da154bc9992a21165c94925a23e698a124a33521)
(br 160
(br 128
(k 7 20 0x11749c958a3126284838a727a5d8959311ae52c424a116749c318cd12628c59cd931c4249988f2624b4a8898a8e28c8382388f0a75248b88b90e2852732c31c6b9430cb4ac669511265a8a893b2661b22ed17142514968a310697895844a922444288114621c4993b1b220c54866a2e23c8b09510256c4acc714e2925496e0d92929589899645c23ca94fc2a431c524a91a431ccb10a5f8b4832d6350c5084c94e27a9696d2922925f88927623d03)
(br 131
(k 2 2 0x22527)
(br 90
(k 1 1 0xd7)
(br 162
(k 5 16 0x669522624a88b4aca38251311cc8b88109b3222a52509523c4690917529c4acbf)
(br 76
(k 6 22 0x4f45f89713a4b442893146095936638a72ae5245092a0b6408b70954fc54849906244458959ae40c4784252b45c4f45f8a91062dcab9032f259c478a11aeda8d3)
(k 8 37 0x14e2d214e16e2ecb496129a5f49695b2462b4a12de55ca993f1a68492712b59c31d3122eca97929218c388a910614214e338a92622743a99610647831c4b41235d4a392a2853113a2144499652446a5652c1435d4c5a5651863a5e2625d8870a11963352716e22c479b20449692f2a9a4210a498832c62f2a194b2c256c5d5310d95244852f0c721c5d49889310a1c4da93d2b4484b71a6334d70a18a32624f43f88b17623491952242478638cd28444a4a0ad4ec5d49292f11223c8b9b222d030d712a19684892a5e52c3f86b96e09b116928830ea668d317623c988a7089484284ad2040a942421d312ce4844989d32c424bb1162424acd70a94942126588515a4c481056a628188491e29253895884a4269922089254a487f13a1122ec8b8b70ce28e1a9272a42549319a5e4b39031ae494bf))))))
(br 132
(k 7 22 0x17e18331cab86526234c538bf12228e74c698cd4845c831c892e640828e4498e4c84a90617e69ca947c45c5c8bf26c47c4a8752a626c408a71a64784f45d8a3116584a294b25a614ae95327e664478831224485497ea185f880a42bd89f8b9176575230c7143484b98bf2c220c669570ea4f44a9272464c4cb)
(br 128
(k 7 24 0x1770a38e2a7e549492a622d3b484bc8d912a21ca588f9812965e4af8a727e5249098e18347d631671ae51cb713327e5e4bf12d4bc31c958cb40c1b218440a3e4c8908bf0bf10e548658a495f31c398874ac28cb712135ca994512b36417e54895a925d820d2b28e29cb797b2664bca58bf65c14e309210e64d9794c44ec9994918e41cb192f27e40c4ca7a13b16917ec3a428b8908b19312a46c9452f2544cd)
(k 8 37 0x22ca700aa2d85d224224852e45b8c712e2549983935c5f90312626c478cb149256544da94214235d8d0a91769387f08fa4e418184b915298a425e44e84a81fd2b2ba49ca994b37221c819674c4d90a70979b2988831ae5449397929615125e6ca5a2926989d0c72dc5a88717e3381129098e28cba8b51962fc3191720622cbc84a89b16e21c658a34c4751491722569393f2a28385f875142668276a485d93b2a42ed270cd4c41a4639691365d49f8bf16a4485cc2a93112e2d4509ae34cdc9721d52114940cb1a7a0a128629d2b2ba40c3288113a1673649797919aa893f22e2fc839695142a49e8d3262514364cd2062d45f97924404a9472be274d94c4339491a629d2b0ca2d4838bf1224f499))))))))
(br 92
(k 6 29 0x1852a2a289b266a691a134308712c24ec5093d15241c9584fa421a44f49098528a5448392b1123641026c8a128a33469a1a2b48525a2d48a9250da40c194869031361165f8ad4c4688e5)
(br 160
(br 76
(br 131
(k 2 2 0x49c4b4c7)
(br 138
(k 5 20 0x3346c8c727e564a98972ae1365b86893d4cc4c5490b743426c8f0d12843351713d48c245450d149c698b5)
(br 114
(k 1 0 0x0)
(br 134
(k 5 14 0x9b1ae8091719a0aaa466892f11a184518952064b45092b1d435cb5)
(br 162
(k 6 21 0x4c4692fc9d81524cc3597e08522ccd4ac4889b13e31c424812f25641ac96a466c85f92322e33448aaa24c4785fa0609b18e2044696714695854922564478d72aa40c9d85f95a24c4ad5b404424d3)
(k 8 27 0x2aac597e18e6b84a8d6246a18958ba114da86925a23c5659508f2443289b4c48b9650334c711625c488650be2a44e88514e23c51a7624eab82aa9592a2fcac88516e28c49c830d6194479b213d25e6388336a2b4a112603992a9584a97e28c1d5174b42fc35c2dca131c204d912b0e26693f11eb285d46912b334498a112255c9388f05f2aa6cc42a8691a12050a564bcb734c28e2dd31126204ac8910d717e2a450893276564a589599a2444c49f1a62b4ad86caaa27645c418d314255c428932b252c7512b1b234ca592f1425952d42447ade12731c12b48c7501f24e28c229b20e64995316350c5099a23c26d171232441b52d0ca688b514918e27ca58989090d731cbf1551cc2fc5b89326c31c989422b49f8a72b650c8185d4690a12624d9671462ca48a5616e20c5188f1265a849a760d72d4d313b34501))))))
(br 90
(k 6 16 0xc58d2939a2a492b1ca484404a90cd2dc8686698e2ec6985cca92a21d49889d14e4549292b15a6b8658d708e50c8189321a34c89)
(br 64
(br 131
(k 5 15 0x6884aa029384aa8a48c51854cd11163948a91721a24ca18d724248c870a310e548d3)
(br 134
(k 4 8 0xb28bb404a912a27450889)
(br 144
(k 5 26 0x6682aa938a326620c1c86d1965086109a214819690d24ec669a125a6d52b2ea11e35c5095245472959)
(k 8 27 0x4041d449ccb22413a4d9270e619c95893a02136163564a3a4e45c819961942e88f1466c86c9011a44948d04ea024a8658508d29891524613624e4cca98671164b48a93f2564e92312a28c26c6ba6220c728a72dc698b98d910e5d81954922a4944948a9652ea0c4a8b32514225591465686c865092996092989a2202a28e50d14544d9220929225649192b27e202428d308a6587116e24e4a84a93612a24880aaa04289b365010fe20c498d10aa5091515a4c4cd0b2a5e5d414635d2f0c65d4a19531961963a83a92a2ea988baaaa20c5d4d31229585da96196ac8938d69754ac45cad12655c5d52f0c1aaa9f99a25620c9395712623c6c8cb48c72a1218e2568486692706532c1ac872664fca588b25a808a3246082508671091961a8339220ce35c831551334aca495b2464c4969252dc20cbb1ca23ca9))))
(k 8 32 0xd701753d04e5bccf9452a652cbaa1234c9f9572c6565471755f40a327a638cc9a29586c9ae56cb702e85b9b28489128a6681acd9142244539792b255c47a4624635c9312b2468180d23652b2ca2fc11e5490a848d11265654912324e55c8b89b1a6274a489132c1b23443a9430b74ed2b2f25644a88f2925544489d15a0b196eb39592aa51c478b2a922144f8a10a317d58c3995332c4584f94e9382dd651b2848d30b70ba5d88492610a254aa93b2b224c659510ea5144f9ae80824e548750aa34c6893b334b2880aaa202cc89314e27a6b880a9250c51449cd92ea2a559246998be89b1ae83803aa5663942848bb1362b44197512659c8188f17e32c654d12f20ca548aaa922444248517541caca4239448515054a8e2dc8195912634c19a5a46703916e21c8313e2743a8c71124ec4d8bb15a544d10a148c51c48b6a25ca28d749422d0d))))
(br 72
(k 7 28 0x908329960a92ecd70a4a9a3450d2342ecd31363944a8cd24a4549881d48fa62059cd92a50d25e5448b93d27e11f2a4be9514246589313a2121d4d11313354d098a9235d2b13d2624050313124e524a290915210a868da4842a9251274544a97e2b45a889)
(br 90
(k 2 2 0x5b8c7)
(br 166
(k 8 26 0x13645c8f8952a66c88ba120d945c93153544ac9690d92a6938849022569e83a8d710a508a309b27a1022dc4b9ae1ac838e61ae4245f8fa21a424650224bf2026b85496e2048385fa5628c3e93a13131c809a234c12a95831ca895f2862fd3104a1a44f845344698a11024fcac96922e1028490733409531c4090313a1f45086514e47d311a63445553d1534b44f88f20e435231ca0815244cc8195d1a64fc95a02266a892309b24624cc08812b221427ca917640469a4212150c638bf09e8952a450a3e1244f49d0a11542a48510136447cd313e27a604b089f2a26b923424554b097113e56434826d094f4c28d720212a24c3a97e12abc8d4909594484490aa204429752a22646c99a39443434c9f89b26632d012a24ac838cd5148d)
(k 7 26 0x2144988d080a8a274bf3025443a93b0bf4b449c9b09522e49cad2062a49982a6869b227c3993b26640ca18a723e9885f8fa2a2918449462628a80ea21a4a9712665f909364b295727621aad8d723e2045488528a29c8b98133445cb88a92622026ba7a41c424d30cd1230aab3262d1f2a627c2289b13a50c86a62688e5)))))))))
(br 148
(br 128
(k 8 32 0x2d47510d2ce62c669af0551ae418bf2942b48d054daf5249885925660c9794f1655044aca313e424c8826d4155c27d3b14e47c9689895317e869321ae4acbb11725a28c4fa6613e1ae8b9491173349090d34c4f4399630959a64d49f26222e90890a9e12135ca71171ac3e8a51091264386b93a2c6ad89712b2a661cc709b28c1dc41a3e2a64cc538d31265044492b176869422424f411a8f8d721a60c4489d0f259c988991814d45d849a5e4cc3e89a9452fc9094913d4b4650f628ac289d94617e438b507713d35ca521223e638852a44ecc594f0a799a6285713252426ca314920c508574a698a9092d0a508b0419520ccce84714a2d44286f4fc879ab33414cc547c256b18a309b52458d3b25a47d2f096906b38334a513284862862a5616cbb0cd4cc2d43288526a242508ad34c21c2390929c54c5053322e4c4a283c9531a534d491214d424c998d33065744595319a4d50f35c81)
(br 108
(br 149
(k 8 24 0x2461f4a996922c5c91704b93618a1844b86700f1524348f87313613e214988fa4590617c8b8a093115a264bf334334418f60830e62745c88129214d6312e0dc2585f0f662c9d8d628426c0fa2a43091f20c3987714f14a164358770464593b136434cd09b0b26385f93a28430eb398313f31ca498a03287922aa796729258c528772049885f27626c258bf123164b928c18e58c5c825936518bf36668cd7a5e0e64bca998343c10d28d870ce2b45488b21e48cbb07335c50533)
(k 8 26 0x8684c48693ea59532d24b4a095b04344d93352c509061524993b326102a98731635a44d5272824b4d70b8a1a978418295313353f0d70d752ca889747c152a593f17e5043992d23e1844695a1ae2fcc99832b21e45089b2661cca892f09f3350f0b08931322b45096d24e6b8cd25e24a5f9672e24cc24d0d45c17229450a6a4fc5689f48c11f2e4830c22343a8a12825845f94625e29e6b89b2122b458456a2e5444f9762a615a8f82624d9912f652cb2ab660c918bb43cc7))
(br 132
(k 8 24 0x4294518a62cc697f13e26d172820ad5fd2111f4c46392503b98e878274c52820e6b29712a253c54931102494d709e92f2de28a5c4568cd14a4bd1734c27ca327e1160fa284a331c43ca91af1ae276b38cd54c4ec97a621460639428786d2e259c9f9571163998a14654d210cd25e2ca6b86f13a2944d8c72422a41cdaf1173149f8b2946a08242a998e214548d314a4b83c83ca5e3345c99d10e1ac2148b27e1f4284c51462a45d921262418a097e19a55c50a460da0855145291635c5d8751420409a62fd4518e8b845917314294a909d94a90a3e958e5)
(br 73
(k 7 27 0x13511f13124a26a5256335c485850194cd20d651a14ec25a6b8b62425d8335350d71e4968a113a28c978bb22e87834a46262141204d75144346048121c4c4b509e9ae2828b93f2926142d9230be21c568a72644295215a4b8d30e626c7287d18e276628bf)
(br 92
(k 8 23 0x1bc4db5e3993d0c21ac2d92f10f13d4ac8696731c136215633344c51f06125c5fcaba960514ac4acc748c52c4b8959369084ad2308b43ca710f4cc484204c50c21fc4b8b199a1523b86b92119a4c561149093b56ab90f0ba21c9f9871caa9862a46242428908d74b410a9590d5444c53320c07e11a5252b22a10e4288f92343c2184c95a35c8b1514348b8a9a421ec2984ca5a174529332fc132594c585512e959610ba5244081dc9d1025842989b0851acc70c74b447d0d0cd27c5c4c5242394a30a30c714645c1dd1f3144f89d2425443087f15229c6b88d28429214f2050d08145c9093b4ac1e94b04848129445ca10da1164e8908ee264d71172425688692148c26490a5a1423350f0a10a54853d028a3e4345246933a2849da62394d3)
(k 7 20 0x5d9464c44b94a3342fc8b086116568a12a4294990cd2465387312b0be6989b12b3140d21025d95211c22d0f17e16c3d81b51f34c15761d211169595b0d662c6289b1326b82fca925a99835c509520d74c4204cd2422b45d852a4645c29c992a28f8b18349165049593f132544728ad52442845a5a16a4d8979a631483))))))
(br 154
(br 108
(br 77
(k 8 24 0x27625e898a9a9e1a4285451134b41cd7922a29e98895a4e226265591130d624c6516524e4e8969595244c45093b29e2750104698e5d89593115a5c8808970979429594713a25e238b917620ca79332944bd0f0831024cc3499d25a2844994928a4bcac90127c4ac104b2949126638a113e33456c650731a45c8810a160c1d48749428a328959725f8669ae24e4ac2aeaca025242564ca620638eaba93a0731d46d0b91712564f9022625d8348999020823988335c25628c4998e4ccc086d1062ec408d71944c4205512aa24c1047524a0d4b08553350d)
(br 93
(k 6 19 0x8b84694a508832c253c9890d2b2194284a90731a4a58529161066882045293b44ca3044ca51dcaa8692621d4368c721a24c8713e22e2a620c870da284ad)
(br 81
(k 6 21 0x689061512e48f88b22649c0946894924e184990b20a52e4794ac204a90b91944ad3b0991d43348d0b931c4e8468c72922a4a394219a344870991a2808bf)
(k 8 28 0x4342a624d0109d2028b8a0a661329885b08b20c409ae0ee204cd1012b49d8404991842fc7906695a2052b0cd25c93840972028a2e4048f93144ca505ca562044c4931b435c102418d715a6693e11721e28a8f92d0aba8a80845c935f4b7846ac24ac2fc89aa66b897a9a4ec938469721024385ca4a1722046694a5485c8a510213a2625c9ae0a92e5230be4cc4189f0d63d820ccd15a4ac99886a2627cb79273442468f8373061949799f2ce4ec47c989230ba4bc868472aa4ad1324e17cc70a7a2616c4f89713a43c29e2649d8930d68990118e5dc4e9311ae1721dc919992d2554418d7292564295831028f841aae27c53c9184ca3e2948a9252760b953d1312e17f2ce2e52b4c4498abab245ccd0d743c8b04eae69786b8f63989794b21a31ca1))))
(br 128
(br 172
(k 6 22 0x1a21a28f9452620a090243c3a88b9332626987b13e4e83e9163023496127a6b8a49991532642993d1a24a86895a23e5384c9362a25286ba4211f344b08f213a282459811a25f83447709d26cc7)
(k 8 36 0x2649882d09a15c969b521a6384c8ea1ac4194f12619514a54cae8553024c5792aa89889892664be96f2c25144b89d14e1323444a86926620ca7893226484539022342648f8d12b424d3b04d8d244c43c4087d14e27c2989b2c24593d2426b84c49b3021f45193b1a25a845c9d14a4ac2a93113e25c4092114e1f44a88689524c3d8b51461a4b7879164093514989492de4ac990a629c998950f620cbc89715a1325a8571462940d26897d2c23c97e22612608324d4512f2042264993a2269688994a0fc24d2127a09d264bf09321c9d89e8bf43c1945f88716cd707f28c234d10f60fa639520b99328984c8a34c44c4932ae21e28d2724259c248a90992926b94f23e1ac3d88314e508958409172a622c869ae0b24393b12f3442853d1461021ae8b88312a2341262747721c24d3b0d743c5388b15a34428c3f2a4bb0b509e88717e44c969ae4e87515a484688792765e4d3))
(br 160
(k 6 22 0x6982a22ed0d15a5f4a9a2629c5654f2de2c653d5715349c54d4908d292b088995221a1d45495119a959a219a5f88b94a35c4e945)
(br 107
(k 5 21 0x14221a0d317e5252b13e4c96f1521745289da42284999724b44d89312a2348b875)
(k 8 24 0x16902d8a522c22c9894e1344846908d3348789893e1312269d93627631c868832642649d0d3262509651514b426d492e454812b2648694907731ca793d4c42e88f8fe29c508832e4548a52ca4b4a30791d406228c4b85d0fa1a4528a72464c8a90f620c4d846a425f826c538b091a45c9687d14923e5197256452427c4d9722fd6f1691245a8519422a42e2a89321490d2409650921e45394d16a5e48b87312a2a44c8ca2ae908750509361fc8f8878751dc1fd4908d2fd5305095723ea892b2aa1acb088d0d22a50d09b05c4519134ac8a87b26d3b2ae4b45489921a0ea508adaa62263b8518b947c3f92331cd10a90e29af5cca888730255c969a245c5549192d2642b66890f4ec3345392127625c878831428f8a98b223e69851ccd2fca489d28a4982a64d898a2629c1856111f154524492a22a6ac8ac88d0b256834ade688d31521528689d28a294bb)))))
(br 82
(br 166
(br 108
(k 6 23 0x544bca3e5242a414663a56104a994b2e6988a111f2049996111f49c49c9f276051a569893628a31ccd12b2769f826c4195d28c99973081334458a924652c43a8214509f4c52b21e21caca9e1768483b88b45c20cd7)
(k 8 33 0x628a32a218e4d8a11a60145384acc71645f8a4a1a11f434a98b926222c2ecc724e30e51c999312464b40e4b931427d5919a2fc1126986929e16c8f9310f261c53887106214c692d12a434459753423149e8750ca5bc4d9ae08b43415cc731a246308bf2a472a4208347c2854511331c31c77292264a38b921e26c254bf11f29c72a121452eca7869a1a62c3b96319a5244352b1674f4bc9312b63143149b17e264728d75042a648447d0d27a6b84090a4fcb3831d2f2664f498886a3e4fc4b89b44c44ca30d743c22654c771ae1ecb086393614687933106968408891363989090d53c2265484d9321e48f94907523e44cb494622644a5604da92424c712e4cca112129c0c75244f94f4c48b93314e434285131ae5144b8bb0a327426d79314077224a30a2912419793165842f8d718a4cc5389b0a91e4cd10d1892a4349172fd01))
(br 178
(br 114
(k 1 0 0x0)
(br 108
(k 7 21 0x5331c102628b088798a574ce856c8159c4ec4131c999360c54b4a99512464245c93315a9f82043e932654998ee11327656cc76142120ee9785331d490c520c5257912f12d0e689887246508628899012fe5e4b7889ac211cc29250ba5d89d17231c2f94945c31cac949246274a904da4a51c879572ba5449694525e4cc5c9ae13b4ac5187715231c22d1727c1026298b2f24cc9389d1ae4bc5c9852922844049d93e21d4f)
(k 8 23 0x14213d31c6b81e463a1a12d31d0927a4d8cd17e0ea2fca310d2ed010851ae334204a117e34c5193324665486ac20a9a7a515170ea3345f8a324622d5d14529252c9193314e53c5d8bf19a27c6baa208118528e968832b252422d1f27a1168b8bb4042ba4349b2848719549431c524bb0ea5845192d28e53c4088505089b14651cca889a2e564c729e10a6693d0cd49d0110d20c538409a62fc45c509aea08524a10ea53c6684ca024940ea21466a561eca788b5744251f26628c698a711329e2040a331d0f08b44c0586f0be9589f29629c204d32246ba760891844293a14912c4f97206397653ca387b19a45c1bc8b21e5249e897404919330991764186690921ab089d17e2e4a9)))
(br 105
(k 5 16 0x204959512a61948f93f0a98d24ac5f91f27a4c43c86510e16d2121a2547289d)
(br 160
(k 8 28 0x27444d0103b8a107f61c08b59c89142808ad262898ae90d24214c439492b64d84d92e18aa584c8b663889a4613a31c7b0a14cc1842642250931ca310d24227c1cca153c1dc831ca2024ac8699a1765244293b2a41762a50d09d45c569250a94c44695d2564ecd70a49760b2628cd062a261644a9332464c8264c72b251c5d98310e604a788529226ca30bb20c285211ca4944050d1520a2a028b9311321a44d9ae4086685d89794b26c334ae95b0ba28c7532a27e9892515a1991d4518b218a4c48728e6389f90653c14c3348327c4ec9395929659c5d94f10622d4902148108113cb796115a21c4f9763346385f2928b86395202a441a26a294b2e6564b087b19a8b844d1720499899a025bca388d13e55ca793109b52444d2f2ba6b9b20bb4044c8cd2125385487522e484bf)
(k 8 22 0x2a20c51465c8bb03ba266384493618e84a420c7424bc8d717e53c538572464cc548d20bb484730895145249d02ec9dac226c8127e2b41576048147ca789f3644842c26c93f136968a8a5e51c998cd1ae274538bf2b653c728ea07345c51c2053b4845d53f13f4cc87a0211f4248b8a91724c82750118e9e89f8872fa52cd89a1322584929812464b48b95117286827cd90bb21ca48d70b94845f90111318a4f4a78bf1ae20c4a9012646550d12329d31)))))
(br 76
(br 166
(br 92
(k 6 16 0xc5895a5a4195521420420442a5a3362297f0fa4ec645491a2988a111f4241949ea7e1120772752b1a21fcc71273944c50d)
(br 191
(k 7 24 0x25a4c4c1898b3252c8f95919b21e9390922625649d8b1095bcc70d653c5f8a726648c418d714b2121a24d8832925746c89e9ae504a793324633447c4aa622d47289d9312464f46698a2fd531511014fc999492623650d1010a1424d3)
(k 8 26 0x1a20d1404b49551014b5131ae18aa4868ab201944cbf3162a650895a622d452c869b209b3649892321e1b29586294611432a8a3941ae868bf27a5489f91309b404878a923e6386c8a918e4e868868a6262c1d4c71ae514878e513a4f5270d75bc2666b9a609531c4f8d709d214538979a60ee53cb78ea3950913329e179404405410c74c51314f47c5386c97e21ac38959011fc1534c49b14e47ca79595144048692b35c31c6892a3945a88095209698a43487a02504a48b51942da8695911331c3e861302146a2969276394810bf5bc40489889a1a4e86890d18e938639791ae314345314f427a809a61261aea09512622844a8d909331c518a70c726c4bcd31ca84bb20d11cc8480b89e91f1d44f898a1e48cc70c751431c930a0a128b85a9520c74c56f0d134ccd)))
(br 92
(k 5 15 0xb28e50d1524ba91723e554638ad13e35c288b498a2768a945)
(br 160
(br 132
(k 7 26 0x13f13f5142f89315a284a482b4450b22844ac8b037a261a43f97312e3a889a46022a483b926638398cd34c08534d2b27e35827c7727434c979590b220ca589325a51cca9552925d46290126255c44d2735c19a16c2c98e28c28cd30a31262b85198a4a8628629452ca35c69a56a784f94e262554498c52fc0e69594f12b34c1533352b246408958d61a64a9492b252c4e8bf063a5680ade12a2fcb78c7106548e5)
(k 8 30 0x1169892d29253c1594c42563aa1a4cc9b25a194d129612b26d3d0c72542c8468d62565f8498bf51c0ce1cc2185b16a1944a9361aca793e05f9a289a4e2ca53819a869364ac91ade2561cc3a9460852264fc1e849434458a9aae5241ccd922e22e9e92d0ca49c11d7516a254830418ad4549e88517e4ac2849516a29c871ca19a51c4f9230d620c4387329e2fc8b915314344a913a2266b831ccaa621ac4488329e04722cbf18a2266b8548c724e5b45d12d45c4088d5143145151315a1fc5a862a1a2fc6643993a21aa888b94524c45c979b21b235ca893e1ae2264986ba2e4ac568a72762d4a9077042a5a27e3392b28e45c44d2726c0f85b0de21c4b96731c314a997511a364a781f17eb7898863a2627c54854a4e4b4538bf13a5182ca4d92744cc589314e2fcb194f2a64ccb797527668a0225a0a15152b2ea234b287516a4f4979332465bc66915292394d3))
(k 7 26 0x30a5246c96f28a14949c9e93327680818e42901555311012b431c345311d421c9d13153c4b4a709b10d44cbf0939365a84f4c72aa5241296f2a64ec9194f14e20c5192725a27c4a87542440436489a622fc4351f21248c499333022128b92d27a628809a622e51423e9892331c5450d3341cc9890f3165bc1268ba5e58cc09511314b4c193b2662a69e84089d424538d335c728a298117e2926895226243515))))
(br 152
(k 6 16 0x3444ec524d12eab489d0a24244ecbb18e334334a910135c4eca48c521a35c4992522a44c9f9275f440468a9a27e3a959)
(br 70
(br 160
(k 8 28 0x4d8a9942364ac8ad1ca2924a8490b224a5484090629c5f89d28a35c1465d410450aaa21d2b081514498a708a164919711752b44584092a1ae5486c8c72745f831caa9610ea2ca4f5172a62ca9388727e5084093a5c431ccd0bb2a45f82844988345c2752f35d130a90cd1ae4f94510e2549394d53c13ab297552472a124cc4fc1ae9d8459b25ccab86ba4e4bc2886c9364242c84e90e2b421c6b942041a2e6c8cd27e2b4698e6a28938bf27e684999795542aaaca9210268a022aa8a824c688aa1b4ad8490ca2148a86899a394285250cd20c1ca68a9e34c548a717e90868921145104499990aa564a48499132750d)
(k 7 21 0x1a68093324622c9588995231c29cd11421815652715524e5d4b2a7a2029d84e8ea1a23282a50d254152898a710653c808730aa2a25c84a9a62aa4044997e1943aa4211f484405591525d4b28d928a6683453d13d284548851365f4538d717e3644f4b92de10231cbaa9223e8089eac22aa4f49d080a3ea28a2a46848e5))
(br 134
(k 4 12 0x17608268862a02334aa862aca56454a2629ca48d7)
(br 83
(k 3 6 0x494628e50ad26c6b921)
(br 144
(k 4 9 0x2b444ca90c48a944ca124a3948a84ec891ae628d3)
(br 166
(k 7 27 0x31c18a584a98892764bd1331225eb9a026046c8628d3106ba89599a56c284a92660b9a5e36495a2e56cd71095544bd230c72b654c9f8a927620c698d718a554999231b2ab8899a91ae51462a4e1011b2a2a9e2d4728aa9a22565d549)
(k 8 25 0xd74ac638508142899751264bd091064ccd725a56c63a2e0491ae11d01334728449a228a4b4a4834ca12aa4fc369271165d5090c756c11ccd10153c22435d01564225231ca43812f0aa25e20a56514a112656c6894b1092b4c729e2026b97504733472936113564c50c714222c418809a617428abe92a2d2628848808d344c6897526649d3b0ad33410e80a9e10a314d716a39469161454285250932464cc0378826b88345c61cc70c74fc91a2613617c4988322e4b84d93e1ae25c69020d2545cc194f27ea583587713e53c8994616109745d1329e438899171014ac6b99a092ac6524b794f604d136409b19a8089d5a40aa508cd13e1b4d9106043ad24b5452544057506b2b4918b522a394364d110155444d330d92662d45695711653cd709b1aea48b4a4ab88448cd0853640d74944ba2e4249988516a53c7293f25a48c9d9261ae5084998e28ca9)))))))))))))))
(br 103
(br 139
(br 88
(br 137
(br 128
(k 8 24 0xb2ad28f95b2de26ca08a1a324f41dd2f06d4844bd8724e232a58a2b1e604b981cc529352bcc38ae89da6a2b29094b04e2323148114b15a8f84096e6988f89b2969c88f87914a5985d8af0fe5cca589b58c2dd3f4dc2ec4d91e28a47c698af30c23e9093d2822ed5313b08134c23d4b14a26a9f8af23e4bc1ed5340c15227c8118a2da5787b0d315c3f89d92e136c784d91e0e68f89d94a0f2145464a595514a36e548670b226a464568751e44c83c98a26e505ab4ecb309b12e23c578d204da429d9811323149396b2e65949b94527a5055313530c4849f89aade30c3f92f12e54d0316c1123148f15a2342049b0e61bc1dc4489f1365483b8ae2a6b987b1762bccb)
(br 140
(k 8 27 0x159594348551414945c54b1963342ca40c3d89d34c918cb15e3342052527c25cb28cd56c5954d14b2c2c28246b7869a4ab88ad26e364164af1715ac9104787919a40c3f92d0f6b789718634c579413145a823c9f1520944694313a63ccc95d0ce40c918d918613e65a8a0d312e3596e09f40c5b92d28a26c34c6195a2bca697213a28234c3e8a2a4a244b494d2e248497a7626e484ae9276ac514b096524ec799915905963cce88393359c4ccb71615c426c8f08130d2d13b1221f523165364274c79592bc296929651b25c9760cca8208c3d8c312234c57aca4845349525e1969b8a2ac24b45bc4c98320630c9693319a5a84a9451a2484c892725e60cb48d92665858512328a9e89b92d2ca2e8b7a4a16723cc50a0ada9f8a2a862ce50cc192f2ee364b096b1a95955d1a129a484b09722d6574a59412da334254b75c539)
(br 78
(k 8 26 0x3d8598a091e1eccb13b2dcd90fe58c7289f1232ec408365391bc47cac8b715aaa859a9a0de41c3f8af0e62b49b9631025547289f176b484e4d95cc4b85d8c32e62b4d30d92762cd030cf83da6a1d42cd411352e5390b3364728ad1322043f90312e6886c87b56c08f1dc839b20f66893d2aa1fc4e4c31ca1724f8971a61725da961b209734caa86c966176a09074ec2eca095e02b23ccb0d956d250af0d21d4a08cb0fa2dc549361960de1f47b1a60d932caf2b625c8186888f2ec254c307526d2d)
(br 144
(k 8 21 0x30e14d2ec5bd5326e26ebf81195a6252d12250c2b44893917256d3f0ad8a916a31496ab21964f8ac97625a9987b4ec9e85c85ca6e26caf1332c22bcd306193912a2a4254b308f2ed5927a344a9a3e11e7284f9592b6818655871874944fd1f0b934cad9990b9136578e50b915347d5513b15e998395610b22e45696d15234d2d5c42449d90313e2ec61ca927e2066985d93b1a69b8659034e42e4548812e23449c82b91e8f85d89b0e650c3a8a515227c688952bc26ce54d42ce9b93f0bb4b541)
(k 8 25 0x2465d8a927e27e4883ca6e1412465d82b122b18378791ec2445c4b18d10de4fc969665c83991a2645b9b21a21f4af0b92c2818971031666183993e394aa8d309d8c312e514918b72c62bcd926e15e12a11e1d5370236a4b69b26644dc7b24a26e4889b9122dc4f9762768189bad634c40c25c2c86992318648a6a0ee4c85d91e0c61a8c51251232bc9f0488ee4f46c88f25a31425a3b93e5982bcbb09c2444b8de17615e3d9a21665b86994a5ca722721cc1cc1761dd371864fc3d8912541cc8f1351e42457f3645689c93e554cb06f05685d96649c1e94306a3141c43f93e344b90b65b4a0a7225a2bc6295512a5b8cb11e2949b02e4bb27e6c8244a087312a4cc4692d16e6cac62c65289f1122b44d8971861e47295529a34c81)))))
(br 157
(br 128
(k 8 26 0x2494b26e2c21070f634caf1371dc7289f12eac98f19628a479270e40729b88f2c6314b598f2fe0fa4dade18641d8b0bb1a6a98ae81dc9e96127e48a6a50c8f95312a2ec458d326e26cb301c98634d4710726a818a29711591b45499a12134c488af0d656c2f87720e15e8188191e32c9b8de23251412ac59551195151f27a5c430d2f1191bc26d6b0b99369a86993516a224549871562443c9474dc1226988f1762b8464c349c56c8ca060ae4fccb17426c8391f08b0b2598cd069093a32a2890aa622a3c96f2c26188f8690b269825c3b8b30f2484b391f0fa5545a9a6165371370da9a84d88f0fa4484d8cb2a42b69a8cd25e819021364bc9a9210f24e44a8a924e2bc4c8b32dc5b423d612ca2b6b7893a8a0ae9a9390e61768f90315e41c2b53705352125ec387324e41c9a9614f4a5)
(br 140
(br 155
(k 5 16 0x615450b21d45695b2c2136968a91a22ea90866a8252c2b423ca19361a6a68b72822d4bb0bb2bc2bccb)
(br 197
(k 8 20 0x50caf0cb51cca8d30ab5fc818cd1b12fe2cab5a8a28eac8ac95a43c564bb05791f48c5995b2b22b4878bb28e26c62ae21232bc6588b11e26c9d057a4649d410a38ab48c5983d16516a315391232b44d83a8ba12e3b84a9475142750f1592ec2c9861662a45642ad470912b4a29862664f8ba89d0b65d890b0e25c51c2ccbb49c30cb88ad48c4fd030a293a8782ed3323e43ca39a64084d8bb2dc49441d7f2e2166c184fa7a4ccad883a8e13e4d8244c547c1a69195a27a878a290f3565d834cb32dcb9)
(k 8 24 0x2b651ca08b395e11e2ed431af0f660c9999b47c48d390af048902618b71a2b292718727e6684885b12e1dc2e9390c32ec37936286878b2862ab663cd996b15748c23d4716e4fd7114328e594d32de09b1bc2e9a30e61361165da8a272b98ab36a0b65144c8ab34c314b90c540c10262872102565251391a65b85c55b48c16eb79453644a856c5b25a3349e8b949c48c5693d0ba43cb998613940d430c347cb30abaea5dc5d90f2725fc9f98f2d653496899862a1e534a5a8a1332445d89f13a1c8878ba4f4585471431bc6451f0ab0e65784cc8f5bccb)))
(br 144
(k 7 20 0x2e45da6e34c6199b0698da2cc9b15e2828a93313751c27cc509ba8e56c8199b2c22b28aa862b60f29b9434d47285d89e89f2cc494a096150d7115326e4cccd8a915952c688a5a7a4d51f055a8647c919352c22da5ca7209113e9e93712351c99856a3e2464b4c5896a6e246579762b2618b7a726584e567246504b49432c24b54d)
(br 105
(k 3 7 0x24a5549a94347ca3903)
(br 108
(k 8 25 0xcb0cb2b4818b712e2bc3d88b18624a246a097611ecd8b98a0a7a585431256a41a2a1a8e17651c56a0e06d5bc5c96d2ca54d630969234f4b294712d5bc558cd1721d4979855c4494a9a3e20e5049e9652e24b45992f08a11a568bf96d4544f5435143169e8c3ade54d4d05993a87830c8f8812c241cbb15a2dc5154709d43c495035a458ca18b7ae243cc294523e9a8579611233442745da0e156a9841cbb23c6682750718b22cb098611eb789288b13e23c48899266104569661232e5034e42ec3588f0af15a2cc4794732c558578aca7a488a1a0e45537)
(k 7 30 0x15722a20e35e41c479a25d9830d14cc4b8ad1331ec2e45f2e637ab08839864b42d85d8c58c347c7714b26c48d4108b25a1ad030ab2466595316e9c95b08f97217620e818c327ec5868a2a172a98619362e6b08e516e32c23ca292350426ca926a92823ccb5bc15e65a7a2c69b80bb23e929725cc9996125a2ac269412da5542d8ad4e43c8cb26e50cb3))))))
(br 147
(k 8 28 0x1ab2b65985f2ce2bca39b258c1564f4d94cc26cbb07e22c21e918b627a3495324a484aa9010bb1236dca290f2e62bc399152ce10f564d91a22322d4a6a7216528e8c90f22a344399212cec58918af4a4485550a28729287d031a864d8555b7174161564b298927e23c918bb28e68519059aca534999864a4b39551a2484810aa8bb48c104815045cca38619025ac3e82e966b484a4790e22543e8751021cc999732942b4514548a527a5992104708f19d432726ac43c23b3228a30cab16536e51c62a7e143564b98a51e46ad290ab2bd010a1a4214c4a94528e14b40457a824a4a693324656c6caa61554cd3532c59cb9925232394b19392aa2e52d)
(br 162
(br 97
(k 8 24 0x7705d925464810fe25c578310da3142049115925452d0311f122254358af2c2a38969032a6a089e91f2cc4cc9b0ad15e102488950721b4cb1390911dc254bb10202ca085da32232a38918a60cb17611d2307a839b255446432d3325a2529c89717648d0f09c92250cad91909151c4e4451031b456852c575190e64885f0ee232ad8970f65a452a3e15a9495508b0ee5d89b08b0399025da5a43cb911f1962448794b2c250447c771072e53513921e554b48a5a3256c9e84d5434a426aa187f0b619cba891206408a5aa64bd01)
(br 102
(k 6 20 0x1b241c5991947d392e251caa94115a2963b87b13e1b299848d07232818919032bc8788186982f9568f8af11256d0110715e50c9b)
(br 92
(k 8 24 0x528d925a23e4950316e16629a52c2ad7111f2cd392b64dc1dcc50b32949291517160c9680d69c991594a58d115a49487a069189c85950748cdc92d32a624a6ac2176408b8ad23065ac45a6a1b212207322c8a85f21e4dca58b74e48c8b1a4a1765791a1031664fc968da3644c8971742754d2ca20e5285998a2c64fc458c50be4085585da729aab206b2ec598b724a454b489729643d2909ea0616e2cca5881139244aa9470949662b4bb47c9a89ca6e2062ed070992969684895e6984f4b32964d49b88393712e574689711224e4aaa6650c9b)
(k 8 25 0x8b0fa918358ce60c3d953057156254468670e615627c9d32c464910b592232c3882d0761246889d25254c3987b17c4cc4e8ee1290892ad2358c115410465392ad031472825949486d13e698e511f11f40c9793526e2dd0114314359c2323ea664d8a0aaa0ae2529198a15e1dc4e42fa460be218b705f23c3f8970cb22c32c530cf84f48c9c8e512e43c7312958c41c52d1f12d4dcad87f16e25c87a6620e69856c7340c32c9b90312948c69a8219622c4a54b4042866590726ca5))))
(br 102
(k 8 27 0x1564a48b1522bc2d92f0d34f43d9332e227c41c770b90ee5982a53d40c2528f9214dc4a4ba97146440d410a522a6c82f8156479165bcc326e2ccd581b2558c348c818a620eba883ad6246ad861a7e2ea40caa90f2d64fcb792926ebb88f92546430c8195e1b24643324a4b311e9e8b623240d4b13f0d948cad13f1355d5331121332cc770b30af4cc7b08b10115a558970f62465989f2d6316404a9a062e641d6f15e1162cc39a6e69ab20d92cc808619162020918ce559b25bcadae6246a086195e1163b856a6615e448998f626a504448af22a81ac616652c5288124a15e8384d1862a6b183d95650c9b)
(br 97
(br 153
(k 6 23 0x9b0ba95d18a294a69075c49693522a50446547107282cc890a72242a984094b2e626c59aaa25ab79631b225a1766ca7a16687ab22c64644b90f15e32d29)
(k 8 27 0x12111f46431665a52a58b92fe5cc979352ce41c9e8af1b2065a425593d232494cc89d1253645c92f07518b22c5995520232d1f0488d92ac3a90117661d5308b22a9484049c84132c8fa9627a3f8808a589e4d822d1f25c47c0fc8b34c87a8623e54d2d0d92522e4a991f1dc2e6658d95bc2528f8459961fc558752b652c23cbb1072042982ec6919614c4087f2b61d4772820ea4a81cd3d23e56ca089ca0e2ec9109491e204ad08b12529655c912521fc578bb464aa84f4cb43c41c578ab25a23c3fa429189a96725e47c47c22d232b69e92d12d2c222a9e95b29664cb914727e8c847cbf8af0ea9c9411b24d4969192de59c3392f2b6928a588112e54c9692f43d031291232969c8ad94b08e8f89c9762ac2cc5302f94b4e4d321e07f4a4ad125504aa8819354041b240452d2947c87a8626d63))
(k 8 27 0x4953d1394543d95b29654c2c87726620456a3e27a2e652c4f55b14b4e4552ca0941dd1f13914cb30b30d4908a582f8a395e4cc8a9563650704f8ad2c2594d920e4545796931643cb3857a86484bb1230ab4948f9a211f2b692a6e27a2b44090f2da52c8a9251a21dcb887f31656c2bc90a66aa89c9230bb0ee6c8b711e0e62cd0312e52847c1c48b3165d8b321e59cad93d2da1ec9b9154a40d29b9361661661643da724a4bd95b0d61163383f0d251c4b8af31431457a320970919669c89ca3e3b862c732c68189e95613225c358d21662d681a8614b1dc9b97328e17c9683b8d2838839371292ecaf18b0e651d190b321e5549b86b06b15a9694326cd3)))))))
(br 148
(br 145
(k 8 22 0x2b69e8b08c31192645c4b91711a45845c8a926e2ac598bb1a65949392522a408204791b2144938af0ba4f4d6b42ac8bc88c8816145296124a49c9ea9624a186364849021ccb197f1965b44e8af14a41c2e53d26ec08358548d90fa47cb18ad3a2624cd8c30712da55c628770fa32c838af1ac92ae256c9390951443cb88d32f2112849612c65fc9290d20e32c9b9152da308658c3212a085c8d923e2325999a21215e51c568774dcc792d33e23c668c327a49d21)
(br 105
(k 8 27 0x26e224628b50ab1a49e852d1f11f15a40826aaca9247d372e428a569262422429b9610ba528b49210c22749ea5a1728385c88119a5049b9320de484288ab25a2dca395e2022b452d7111f4349e921282584b589b16708f94a90835966968a59372e24349089f166584a096b136c58b088920226c72aae2ca83890844a8257a1212e22c5c85327a12625c578ee172559412c24948697b13627cc30991728c826c52466d712a625c833022965d93d17151c9c85b51f48426ccd2e47289f09a24ca080f4869530d225ccd11227cb696728e5644585d0aa2ec9093d1ca4d4628990cd2d50110d0b32e4af50c29266859a422ec4dd4b0832149694525e2e24c9410cd43533)
(k 8 27 0x64c2ed430be2b4b09410ad484484c513a2d4b682b4b094928a315011474f5271271f42a4af069286358348a99432a4790a60893947305d0f220c398b51028c80f2a18b5404a086b15e1ccd497f2e243c3bab62124f4358af0e6464a29662962c23c9b207929409d4bc9f88b5149a89705caae0f28f9651614fc498cb13a25ecc8b09b2455590a29011c49aa7a0812e45ab02116a08838ad26a47cc28c527a454a0a4214a57a86242849862ce0b32e5712fe50c578968794dc16a4dc9a8e522a2955915b41c2ccbb21ab094128a9988c83c8358bea7e2964589d0b311627c6c8853363c8af12ea190f30c9b90926446420ea191f1b26199a19a11f50c4054b1416042b4cd21e1dcc3152584a993711241c20c559332921768f86f15254c9690f26e52c3dab242563)))
(br 82
(br 128
(br 144
(k 6 17 0x1a57d2d226c44865a7e4bc9b85850915e3948f88f0af292c295718a10259c5791f18a2cc3c8b0aa62b454ca588f23e315095649ba761124ed0308926e29aa58a94e454cbb8c34f45dc2455924e1e535)
(br 129
(k 5 14 0x15e50c4a8c71074ec898a5ab620e4584784a956a08cb14527229661a7a2963c89caa627a4eccd)
(k 8 25 0xbaa298315e5ccb095321a4e4a691f02e9561221a42a92a1644f88111e334b784798e1dc4d84aa0e25e8f90d02652725ea1aa66190926e033976204950be0b425e4d89e1741d85995626e3284a8c341c6286c91e1364bc6c99a13530ca992f2128f82e8b30a624cbe9611125049c95310247c399969d831cc312e214578931064d43b850d35061a6a5990241c54d1f21a4dc790a29395b45b4b9a762769b840897a7656c9108960c329990a69322a483af2276b08409b20d94dd3d0d949c4ec2ccd913d272a284c87713e2bc9f92727a194ad9912f2c2834ac26644e45110d204ac8911cab289b82ed2f594a998f1265cc18a9ba761366694313b4fc4349f8c5276ad93d05912a93842a96a08b38a1a82132868a0a765bcb093d296b88b990d102102a093d29a6589d8931962a45793713631c5b84dd4b11f56c5853b12a26cb30a90b25d89d96126e52c2b46527a2866385913947c6582e91e5ccd94d513)))
(br 108
(k 8 25 0x23e28e3cab243c4b49f0ca226b294305647929a9692715327e52c56a26664bc88f28613e32c61a6a55d61135094204898c31049281dd654e447d8111f22627c3e88f0b250c9b8890ca514928a24bc2e93d17126e17127e27ea489d30ca593709185f5e4d488912351c20a8a49d3d0b8a8a89843d3705f2ce0f2598348e62b249d0f11e59442a7a12a3289b9351048394b24ab08ac8564954f4b28b8a260e628a57a6e0892ac411134d44dd2f1132753913b24e5849b8c89611668992311e849221072b21863b8d08ca1e49a89195a4888912615a2086126e4248999a09e9371044189c8411754dc590bb58c104ad09d2142ccc71374ed1329223c2669b9071874f49389e8890825143a9374ec514838612f29689a9024a865a1226a11e1943b9472261052521214711648a7a11e4499a2264d41cc8990328e4f56719a27241c8f13e1964192f09541)
(br 76
(k 6 24 0x66856a828496d2f28989da7a19ac09490772447288b0831ca55844c9b34c9989da060ba5986449129a34c3e92713648c968f2254314599521024cc91a6e50c3949c93343444d35)
(br 74
(k 4 11 0x47c6553d13925cac92f32e41c4d8aca8e28e9383f)
(br 132
(k 8 25 0x13725e0ad47c48d470c344cb0862a0e908979611ca43ca39911e45853911318a4ec9c8c75c415ebc91f25e644728ea2f22b462a5a0c294947c6389b0fa2794512223c598c32045c4a293712e51c728b0a9255c838c327448c89a1a13724e48a7a16125e41d6728e5244ec2258547c4e4b30891d42448faf223c5850d14960430a908ba25e9b8634a3a429ea9a2b215a59c478c5484b88ab1662c24852318623e698b909444c448b92b22ac4d947071174458b311f2c23c95b0892e622c558b31365492710f2c29e8e5048a8a4f54d11f25e23c5ca922269681d51f08933a8990208944d0d302b28225213340a944c4f20e4844ed3718e2ac69889902242a49231131261942f89b11634cab9392de51ca48c320e32d0d09b15630c699232924dca3b3a23c2b64499a2cd41)
(k 8 28 0x4f42ac6705dab217647d3b06907917626c44ca592f4ec90981332206698e29c85d8898c24f52d147214b9051c15a5d8d32ee13e818c52e434d2f11e9085921e3949eab2644869120ce5b44f8bb1590bb28e5f4b88852e44f1ca1d4810aca764885d86591313d41055a765784ec9e8af13955d2149c4e45593b11226c4f99a2ae5949d88f1164b4c8981112b1820e6393d0969125c85c9562264885caa61724b59708561444d6116d2ae184c30af17293896b322ba17262ab21d5212f24dc86a9a26e4f49689c9851764f4409252e42a52f12252c28e20a8243c669632e25949aa920b09075c49e869a0655cb19811c545))))))
(br 154
(br 70
(br 128
(k 7 17 0x1961b2032a6e579528989b9a21e42ec3996615e4c82bc9934c2bd03113166122569492042bcab0a282490256986186478598cb176614ac8d10aa22c558d3186868838cb1161b44189516e29222c368831dca18af1264349b)
(k 8 34 0x274a290d15e5e4488555c4b90916453905911f09d4ecb907909a489a2272dc84eac2242938ad12a0b92e64ecda8412d289848a8a2b46187d0e42447522a05cd611a62dc352b61541ca2632c8f8b0a7631ccc82a83515e4bc9d13949c2444e9895141a2b295a226728951131d440cc309b4543450d5641714eca59572e4c48d12aa49ccca7a091121454b198128e594c490f2e4cd0c72b23449d85521a23ca287336a5943e89b01a85d594129720b919a4853927a38848a2a15a3a83c93a2882e48f9a240c4591524e32c698af12a3354909d12724461044c9127a65889a4234c4d8c3206525411032b2274810688b321a5244a9074e4548cd15e4549e9371a6184a09320d62662825785c8e627c5586110215e48889a965d89ea922269788b1132543c83c85795a65823cad24c2e49ea061562741c4af0ab264c311315a51c6890f49c23c24571334d9))
(br 58
(k 8 23 0x123266039a024f88f12a2741fc9117656c1966886526e34cc094b15c274a59272b623c7b08f48513031c1acb527c274479551763d8613325a440a26226584839372962b8fa22652cac95516647c4dd210d115944d0111e31c3448110149d3b1030675132026895d27e4b4ab9034e4a58d32424dd2f0911320cb10256cb4a26139435592ae23cb78ab18e4dcd11a64b481857a42a085649103bab22449915e1f4868592f2618ac84e55926e579611021412cc9b83da76488bb8aa22c49cab16140c6384c96e1565d8899410a088f44c4ab2a5680ee4a95e4f8a195b2022ec818ab4bc44c5594728222c2a93b09d2bc8f85d0d61e49789f1764948087730c344b98bb16e31c5693724ea59b211e2724e8bb0ca4346389c95634c344811864b49b08113944ccd)
(br 76
(k 8 30 0x30c838973022a49691f13b2d45b830d012bc9b92305756b04bd6b4dc9d8412bcb797d24e56c6394b40431c57a7228a8183447320c2d48f03295a1ec4d97330c5fcb88e507b102504578932d49144c28680a1a08f30c5cd030c350c8f90d26e4b457a9223e166579592744583449389b40427a9d94521a47c4589d25a5990726e48cab0254932bc2e6228a08ca254a596623e4f48689f2464e49b8d12ac30c344af5642cc578a09225684988b1065b82451327a30d2736420220c9797713e2a4639270b726cd108986526e564d112a599490ab40c618fa10d0b50da899914e49e9721b212a898c332241c4d99a0aca0247cb193b124405992d20c42e92f1ca1e43089127a60427c2acaf1064bca08c320e5a87d13a334d3)
(k 8 27 0x4ec2c8d91252e436ab20e42691528a2b43087d02d495206ac8a58fa24c4b88b07934430d150b225e344d95242d58108186191e80856a8a15aa18618da48c5d8619564948f9370b21a25c893a5e6045257124418634c5a9612e5690b323e1f49789b2744041646c97d30249ca292521a61a8210715d2b472ab21642449d28215a368530415c417545101664478970ad0ee2cc6392d196364aa8532e2184a292a16a5d8344d96043658916e1a2b487d1362e51305c856a761c420b425844a8590b7986ac99909215a4f83922a49c979413129082ac2acb936456965282668908d90329226642454109b17c5a96924a2866c92d16e898a291f4bcc083597206d365590ad1012ecac9332463645c89e1e449ce519a274a9))))
(br 160
(br 64
(br 144
(k 4 11 0x4b48489b90944c4954712549c7287512a1cc61915)
(br 132
(k 7 22 0x9184e92f05490a10a4c95513e0823a86b06931c2ccc311eb293744c56c9794b0750a92265f48520e555650a95bc2c88f4ec2149187526e464a49472b4514d30cb132ba84c91324e234598a908d404cd07508515a808d328e30c6c9750d4202a589693b2464dc4f89744c2a52f0cd2ce4485993220c618751452b4224d928e3285151319a2a8e5)
(k 8 23 0x10130c1268c889a0255c6992d2d415a68996202b488ca9208f32c96a4e22c34c4e8a49964d86582d8cb30c0a1a3280996255272ac40481861ac634c6593325a4946893704123227680a261a21ad8113b2324049b8cb5140cb0be3593f4044589d2a64549996324a1968992d49cb302d50144c9192529632c9692711e22c6994513e3145591209144c25461ac620e4f8a189e20293861a8e6c816a808d92ea4949694b0f62344a8c513a34c8c95515a8996e0ab3445b855ace22c8190d1152d4698c318a3481a481856a261666c84d9128095510123c868c513722a30cb89572966a49396a4cc91859a4a264cd02c8912ea50c658aca6655447859aca8989689b10634c558d62ce25a89a4e1222d4568d216a618d92ec32ca28c520e127196809592b62dc498d9276495131762329b80ce35947464aa8bb48c2463590322c44d3313a24e72865a1a4b4a9)))
(br 76
(k 8 22 0x30c31499a2622651c97ab60c7464728af28e5494908b50c2cd2d13954caa91508198e9e861ade15a6989e857a262d43d89f276454aa9474dc296b29451525242d4578c318a5bca292728e8c88b2742cd0d08c9672866194528e58c50d391433349b8e522a4b4aa90d15e12a839560af1224f49c84a8f650ca989d98e4dc4ed7b2968988f0b30d64d84d9471ca454aa94343444d073443364ed2f1064f48386f0b50d312641c8a8569365793f4dc4dc8f29656c45897a0631c34cab0c72321949e98f11e41c4d8d318a618a2a8e0c728a54cc313622d2740420e48c6b1650852cc6c8ad165404b995326e26eaa8b28ea1645ed0d27a0f626c54aea1520a913e4d8c35945b93d3151328e22652c9e9a618e2728688f15216e6299a39509)
(k 8 28 0x6183597625c5b8af08950c8184895618445822a55873232594aaa025983988a5c42ac9518e05d8d64ec939492b4818972961ec6593f0ad4244889f1162ac619b2394212488b20c34244991e16621227a9b90728e328ab14340c15c89089922404b39552a66584fd130b26c85999a2265b8668850f6554a193324a40c4a8b323c2b4c72a4194849250cb49c4d8c30a9334398c710923c224751ca455210b315a25c3790308a2545d8cb0ad464b88591ca23c4f8af2423882ed130951231364fcad1cc599551121642cc9b95213632cab09140c479a21a24250d06189e1254f4ad9652aa434b995918625d131b22aa5b85d95251c9d)))
(br 166
(br 102
(k 6 21 0x1552bc6396511e5c4558b31552025148789b2a49189110a202408c516a09f484408c50c25c827c8d28a998808ea0ab264c31013641211022a555234329712ea61509)
(br 90
(k 5 19 0xb312f1dc558205710c32ac4e8af2ae5a4d0879272172b789518e51d1915249c9690d)
(br 76
(k 8 24 0x9182b85793a9c9a222cc888f11949c2549192f13a49cab057ae69984d98e0af4e4b70a93140c4d313d10a122328452e44642e8930e65bca98ab0b927442986272968689b213334440cc527258caa89525aa4861862972364449071521a24d93326e49cc09020c35c489a1a18a0b798b24493939362684639374ed1928a4b4868851ca1e44a8c2040a261e427519272524869071132a5711ca3649ea1214508f4e44e4c527a2e64dd0d31e126c089da3e26e4b88ca0623ead82d98e2121529ca9602e25e599068988b1452acab8c31b234d01)
(k 8 25 0x1524053d08101ca7a5c93b0d29082511258c3089d02cd3b25e8988fa0241c4d8b0a6e55c61a8a149244404a930a50c9992120632caa89b16e27a4844b89f1565141a97268812f47d09514a38af27e664ab94329232c99a1a13d2448987f13a9c8116328af27a224b908b202424cc90315e5481dcb96145bd3f0a94bcac89793a65490a3227a2a4408af13a4bcd90b913f13aa293d15e15410a524869721f5551216044842749e921344a48908d12923656115e24261a121722bc4848490f15e9d87d18658c58545272b883989b184194424a5a8a8088a13a2a4554488d91a2594b91e45e42a4cc98913a5c51928e4f42c8893025a4b194921e1e4ac8d92aa48575049c5d49d09d1ccb309b2ec3e8d90b21a4639a22dc578891d4484e51130f225c328809132a46c8c30d11ec950aba425242453913e1d47286112a404d3))))
(k 8 36 0x44c8492713a1522d4898b30b543c4e92218a244d6933684568a2ac618aaa92f0604b5164a28a94e423c7904a22672885054881214d912a43416f1d45b8ab21e2b4ae8952f251cb68c721a17466a3210d1d46696a0ab15a1dc6399930cb9a3e41c275852a60ea468a90814244293d0d926611e9e90f15aa28e52aa0951862cc9f89d3646290d0821645b89b0a23945a8a94e41194f4b52f2554a48852e571185055a3e50c839b21b2618b9a925546992721a26d150315374ec2046389f13627659863a7a2bc6188544c12a568b547c44c47d3927e54c9793d10aa289788b1222bd150af276938215134241d42ccc318e204d911316a8684d8d916a4fc9d9532b649c2d88b2dc4ec4bcad2125584e4b512f4f48aa068085c51333254c8692329249c619094b422627463859a6623d3908f2262751912355413caba8a2262cd0309549c8688090a10aa488197212a96899953394d1)))))))
(br 145
(br 88
(br 114
(k 5 20 0x8984dca2a264d45688d10223c4e5211074ec0e55312113cb29411665d86891655c948ab)
(br 129
(br 131
(k 8 31 0x2444645921e2b43a8b51195942b25c94f0ea6b46d11f1864085c86b53918a1aca8ab2704c794f3469285595209f0b928a2bcb693b0b9314b294b4e44091624a2b28c95624a518ac8ea2de358b55c44e45ca42156096998b7a7a2765c8ad28a43cb18812ca6685c818651d3911a43cb90fa5f48f895152204a795313a5348b2942e45296f28a53d2d04f05fcbc8751322944a98314ead97b14634c559bb2961ad9d4e44ec9f24a7045cdaf27a2b28f81da1e27256a6a2322aca792d06b2bc3e96326a658a796f242514ac9635041864e8ad19a27c9d86b14e153564810c35e4a08bc8b208d29cb93641165c90f16a1d4d1)
(br 83
(k 8 26 0x119334458ad851ccd1525144489893e2623e89953c315632721ac8f8ad1a24786688b12428c8108f19a4389c88b2944644d452902334d3098a3e4fcab947242122568d10fa4644493b2ac32e2c64592d2ca224908ad2320552454f28ead91f048a6249458d0f0da464569a629e2cc2981e18c58c318d352c2b63988723252d7b087ac6066359192f6b9819cb36cc0b188747d594e4b09312662b4cb96f21e32ead8ad96334c9785988b53c5c435a42c586988723e6cc0ee489470c6a787613e0e6489560b3092a9e2a9152c6488ad27243c13ea7a8e1acbd8ab4ecb9003c91091156c58558fa11c2b9334c4cb01ac912e4af)
(br 163
(k 7 27 0x5142ea2388f88b2ba1254532ca088f93323c30d6509d5cc32c23c4a91f30d4f03e95e4384799a2322ac9ea2a1125a89894a17329e12cb09451b22348a857a324bc5693d1a65ec9d14c21c2394515a47c47c98a32224668d11b24082f69c93f18653d1f2ea614dd92d27a584b88d92425e4cd93129656c3f89f0a6294b906191e53c3598a33a4c53b)
(k 8 31 0x98865ac628d4f27e15e8c8cd25e2e49d847a3e1ac2726591634c2624ec4c4cc8a930a5d49f9510659228c8d31dc4c4a50a6345710488c30a61450c522d711dc6891e09124a52ca692f26a4843996d1a2504a2848a62b886581f1164e8529525982a28cab65ac3983709952cba8fe2de2de3b8ea34d4f0cb2b65948a9531a24ed630c314d4c4929b31195f4464cb0b0a623a8adac61964f93b4e413a23d4f21c5fcab1592962e215b2966153915236477112294911a22961229c9254c422c8709132c30cab0ea262a9a3e013ea7a32478d3156b88530e21ac4496323e66aae14a16f30aab86d2a62044e98634c238a7946262102619961865c92d1565682e4b308e27c5193b27a32d0f0cb15a4e4cb93f19a2e43583e98647c9793b21e34c67))))
(br 131
(br 108
(k 3 6 0x2ec8c89551492927)
(br 143
(k 5 17 0x5782bd392962545493b2525d8a314a3348c9532da244698c3)
(k 8 29 0x2f63ba422b651896902252b5896a26274a289c97262c4b54b08912a494a28350fa4b4668812ac2bc2252d1390d29384d2c644c569450fa0ee11c2f9720ee50c812ec2bd651135cc63c5ca320bb4845690f2c651caa8ab090a523141d9630ee9c9192e21166189d28a1f4cb05598314e2b53912a28c659554ec26a948cd146294149132325cc484811474b43b88f13a54816449c9f1521d4488af28a274cb0e650c698a19561f4349651725cc47aa61a64a454cc32c21394d41a8b52a629c92956252b889d2c626e89855a3223cb9894a5a594a293b50451453cb688d15227ca299650c4597b14e1ac1d84924210e2b8459452ac1ad6513907355c5392715a4dd3b1554948c8810b0a7222cb699928a9686903e956156a285715a29c4688c90eb881bc3c93a5b424869112514409192f65c4908578e62b44689931629c458ee23c22c50c2729a92d296a29130af60c90976464929532e4d1)))
(br 148
(k 5 23 0x1669a8ad0d62ec4396f31657c5593f19630c5792711223ca394f2864dc8a921)
(br 135
(k 7 23 0x11f4ecad8951a25b84d5132ec276364b70d92942f8890ae1fc6689112a11c73059a6a4ec670cd28c16c9f18650c146898a90d111654d393160eead9430d2364618d313e4386c953276938aca8e1723649696514323e4f53524a34ca713b09f49c5395d3165143493911251ccb)
(br 152
(k 7 31 0x26a5353725e2a6b982d69a83653515a5d94d1029b8a9296464911a21594dc979735b4a08afa7a0d657d972b619c364365350b91a29ea4e0d92ecb70d930c2dd2d1211375bd3b1452964e4aa853352534b893d2ba5cc5b89c9523451f047d354dc9793d32e4b45b9a68995715629ca388b)
(br 84
(k 5 18 0x2ec4e95327e9b86c90226e488a31373344dc8f24a187484870cd19c1025d89d2dd1328e22c2bcab)
(br 169
(k 7 32 0x5d95527228c1ccb305607f4dc3987622a4096f28a1a2af868a5e1794dd6b09a9b22d89ba7e1964f89ba4223c61868865a2a9388a8489b2b2857972166ad8688ad0ee5545c89f1665954b0d147d130c524e9686889513a2e4698b32dc2dc8b15619aab947)
(k 8 25 0x9d23215a4ed2124e2bc254d904a9b25d8464b322c5582543b859a425cc8f86313a898d32725349f8ab121464ad88b2ca9b85c8b30b8a762729a93a4844485996e45428c9904e90e2241893725434818c3ba3e4844493f2861ac5b9272bc4548b11e15e5595534461c9a9a732e49cb094513a5cca09650898898e61ac338772ccd90b32429f85995626a458691132bc9101f4bb0994ec485354dc4e96325a2de9c94b2e24fc3388732e4f84e82cc2425793e899752c64fc4884e4d1274378908fe9b8c311613a439710448d128c4a86c98627e254af068a6e3b8166899a25d88b13ec385649ca4249ca099713a5148f0ac8ad2821a2a2a2624e4e9651135c4254c311624e5946885f2e259a322accb08a8c319a2bc658874fc9a822c5da2a32ca5a8a2944fd9909c9714649aabaab8b18464b94e4aa87514662c6588715e2945685c9a25382ad451712e547)))))))))
(br 148
(k 8 27 0x24a08485315a8f96618a8c94313e5848688695341c465311e40c329a4fc8489343444ab226405a93224a848c514aaca3e6385d9a621eb085689336425a8393e21e988a710732c3090e086a0e0a510a40ada1966186cb8a2da98ab215a9f84094e166328d323251821a4dc795644351f15e49ca29810bb20e23e878a71964385294618498a6a1320832728f93b31cc88792a650c878408a53642aca910d4fc1f53510d2e4538869a623e5988486395630c9f94b166b088c89f4c4cd0518871531168f8ab31c9686514e34c668af0a21524c4698a72960e263a6a4649fa7a24e7280bb63cac96d30223c4395214a54d571a628c96829ccb2a22ac9f1096242ae2098619608b30c579723c851d2d2d43585799a2a60fe4f8b915a23c3591208127cc541c9da4209095e3149393918e2344e8ad16a58cb2a0e2049293b1863648c9452624fca58cd166a0915)
(br 154
(br 108
(br 155
(k 6 28 0xaa8ad08a614b78550be5ec498cd0e62a42e92a2e42b4a511a1522541dc234cb2945c97605d9223a8a313a2b4469a217263a2619a47c991654ecad8ab1160ea8689f)
(k 8 29 0x26250c50cb5887176418b723e1669d8a3156454a2861899152554688ad0d613a23e529725bca285da1a334434af0c324c5b8a30c316e558aba7652d59068a2a9c8618a532c32d2717119aad88695153ca0815e9c9552c69393b19633425456cb31264bc46832c870de20c3992f2b49d0b08572ccb797123e234499510ee408334812a4234b904ca4e1464e98614615a548359662e4b70652aa43c2a4cb0994550d059a5e24c4694129e14624c8f8a092a2a4529762aa61849d412de50d4b1414fc2a2568b314a2750f0b29669d98e8988f92f29624c9293114653cad941156434a70584c29662ac8f86555c27d0d2c611c2cca588313e2542cccb1dc2cd0f0cb23e5693d0ce15547c2acc31724ec8789f31c4f44c93123e5842acad09e972468ad98e11a9d97f21a13122c9f11f43c4c4cb29c2946194b4e503))
(br 104
(k 8 19 0x2b2394ad8cb2828394b27a4bc93858c6b16332c5645b27621a31c5bae21451aca58ac9962dd791411225d8a889d2e4594bc92d395130b88ea2e5610204b3226b993320e50cbc91f2ca49d0f10f27a20c4797f2864dca79611260c7176a88590c747c5c89d2c257c41a262ac1722ad5141c13a56c4a96128a23c868a7156ac9964682e56b10f4ec558cb176584a197f24e8a8938579464bca58b916649416c17cbb13b2cc4192d048976578979275046249da9617235a2624e4789d8a192f265150b915e558838a72ae52cbf82bc39584aa95b28624ea291523e65a722761328988b126226578499220994e49b8ba32c5590d2a449c898b311e2a45c8a8a764c49693d19645521)
(k 8 30 0x4dd7944c5c86b36a67441da128655c8185044691e1725992f0d650d710b920eaa857a4e39408d0aca3e38a0e1ac9795522611f40cb310766440cd314e13e2cc911135e4a18b0913134909725041ca720b913b28a838c34e4aa8ad2823944189118411a8993325a50c44d1f10e5846692f43c27a544af8d32e4b1957156184728bb15743c8f893196244579414c440d0d05d58911e30c52c4c48b27634c558bb30a6a4b895b16e4dc31c8fa264355125a41c99972594498cb2824089885989630c978bb1221345793a0ee2e62a24f97916b2bc44d0f10347ca19534c44f48fab64dc1ad0d13122c53cd311f41c22ccd0652ac9913907d47ca190d26e8a875)))
(br 160
(br 76
(k 8 27 0xac94b14a4f419a29c838b51468c9791222bc358a540cbd8b310715e5ec6686b25a454d913b4fc4350914b05698e5ccbc8af0d62dc5492d0c73653f332574b595b08f1468392f13d49c86a2615e29689aa614a30c5793f19a2dc598d922c514839992aa50cd30a3206214aa95314e2946c9452b64549f97525e3344350927a2ccab02d82da32818ae896664358599165ec5585c4ab4bc5b93315b51cbf9432a6434849274c42bc8489122660cbd9751664bc988d327e9b8116938b718a20c4797127e1a443893464e5)
(br 138
(k 4 11 0x24cb33446190d2b248465a262bc40ccd)
(br 64
(k 7 25 0x2ca8485a8ad95a2ca31c6c9a22ba4fd191a61a25985d93e16a4885d8d12769b84dd0932c5750724e8996f26651c44cc32623940d26892f11231c8690740c1b224465841a7e15aa8a2625481933262394a504494341ca891912a554728752069085493b24222692931334394c5)
(k 8 37 0x9514713b574a508910d28a5294b25e5d429e519272ae4bcc58a72f62ac5b96d2c232d651134e4434c51075c4b7852a4208f2ecb698b14e5d4a58c551c2a555047a422143895a152358b296624e41c91424435190a50a55953f0af14a286388ad0a52445387310923c4e8b518a4bc9f8830a92ac4fc6b10e14a698d218a18a8994b11e10a5d8b714e2ac65862a7e5b4569550d64644e8b31d42ccc30c705993d0c25d8411225aca5859a7e20cad83b99641ca50cb5544589f0d6464559b23942a45e4364b32943588f40c1b24e4908c544ca29251254644595508f1ac29543156434cd0870bb1964886b24a29c458aea0e12a638ab11e5549090d2066885b8c728e4bc5592717632ca188f0d95749b87121a39531))))
(br 82
(br 178
(k 7 21 0x8988793f09f17611e2249692727e30cc744c538549961762bcab90d2cc1752ed1f27e214969612e44e496a0e1724eca791329656c969328482ec5998e4bc9f9372720a99766382ccbb205131525e4d912d14e5e48688696650c9b850d07365810364b94948f87140c9e8818a28ab2da584ad88f286ab88194e2129393720e488e5)
(br 172
(k 8 26 0x899711762ae51ca890314b4b5071132b43a840c928ad2e660cab91f34a224a293f26e4b4b091314e0e262972245391812262b4b993f107584ce87513a43ca292527a2644b55132247d8912122620448a5e13f47c8391328e1a4a78890f211233a4fd5d1169c88f8912042cc6393e122274224cb2a42454d12560454d6113f4b42ec5484493e3343c8991864bcb8a1a25a55c97981276314a3a4284829e27429c54a7a49429c871568188198e2a2909432c22b49b869a265c98d0ea14e44cb084119647cc5122988878b30771992cc4f1372444dccb113424418558b313a2e45b93728e8f848a7e17110e4e44a8a947ca7943262ab98315d29c2050713f2ba3486391a2864f831ca73062624eca5aae41c5448109789f12a59922186658988b32ad030a996653cc193128e29cab90724a28e63ac26c8e5)
(k 8 29 0xa98898cb14741c5794317266441875484bc91f21e0691535c4ba93b1725749394515347c3130228e43c5c8c2104cb88930a4b4a193720e584d90c71b24e481aa20a72cc4486920e5844084850716643c8f95250c8993724413930c2ad2f40c4092d10654c4793715344c8393212144d3f1ca11322497a1a17906209f44d5328e9897517354417240b0a21a44840b06262c08a9983584544b7a962c25453f13f262488a990d41c364cd0c6a9e51cbfa4239509)))
(br 166
(br 52
(k 7 20 0x1d5211863648f883913244969311a60af4c46888318e3345a8cb242818ac93110448461cd12ec40c688c221a2356310d05492a908d958431ca29652da49c9b88d1b2224668b92429c88c9612424085ca1e1022e2a289912232c43531242848e5)
(br 76
(k 8 27 0x9d11321a51cb90915fc969792aa53cc8884b0227c545372862268793d05ca26334d494b27a988950309661144fd4f2a4698548b92ac0b530c5984d15e6245492f4fc4f8a39222e2869314642cc208a913e4e49b94327649c438890c230c5789127e6c84090d10d56448a0e0c70ee465310335570ce4f4c314e214910a321c5c4b509141c96898a1a04ea32618b520454ca90b32bd030752c62aa5b94701740c83898a4e2725149690d26251cac9191134bcaf05786b41c9b87711e29c5c8939664f9a229641ce5)
(k 7 23 0x21a46421aa28331194fc3c8872e42450712f5541cc488651721e4438c72742269f90d322604938852a232caa8c31b21546119a4f43650309e90a434a89192ea224214b948415544c8f9072ba5c48c8d92062aa721d42ec908811216049c87523e5e4a892a11347c658d920e644c293b29624413a2e4868ca6549fa32276b08424bb5642e53d1132769395513b4844253909d20e484750439764a903344484e5)))
(k 8 29 0x6189f16620e51cd396f37e81a326649683b81d5474650d3120ea4686193110427456aca554a285993133256caa92d0f222c3a8713144bc850771470bea0656d7116a2b4b7a3218acc94328a43c9390726e44c910b5226a982746290727a2c96528a0c42448d1569c83886388c96629cc525a8482cc5c8ad4549690d10a36831cc3336262869033122064f9130824a82d4af39408747c47d4f2b650c8393724e44c186a398e27e56849a1a23e97a324244c55325a3948112d09146441c8692d15e2b45393927c468e52a42260ee618ad4c49e9852ca514288a290a0e2c093b09f2ca215830c320440ca70b326e4fc9e88314e2b4a28a9212488999560e22ac3ba2a6c831c42a262dc5392d0e50e556caf2aa232838950af22c8188f04f90a8689395621e40c40d554c4262599132e4d1)))))))
(br 151
(br 129
(br 137
(k 8 24 0x2d88728a056a824088d31caf8d30b50ad1524c90f1a628d6712e18e27a4c9a213127a5ccb91a6204568971124044f8a32c41623448116a08d5649d0af1668684349e9a2c38599521152ccbb859896234a98a33641514c49c8d915127a25ab25c84f9531722e8418ae05d2e44e8b52ca5042c44b152438be9852824f4868b1a624045cd9728a5bd350971524c425cd124c2d4bb84e9621cc868588812aa3343290f11a5dc6c9631122745489f15e34c57cb3099344b90b31674345dc774056b1ec528598d11621ac166688ee272a286898731c31c618d902e8a51a2ac9452aa9c972262a6896858b0e564b58572ee24d0113134d3b)
(br 143
(k 8 30 0x51420c1f425c5a5392faac85d0d2224588369a61a61f5470b12042c4a8aca26aa48b4a422a2aa92d1ec5697218618e25c7b4042bc5c9520b918e29c438c31ecd584712e6c82bcc28ee21c3288966c668a529a13125a2d454ab218528a808ad2ca2444e92525a34ca511a16629cb10c348431c830a3106a98618d61060775c5312ca494969212c651c6c8ad2e54b0a78c74046c8b115a594041ae2a59630e6ac8af2e58b09892208e579a228a20412614a8095a4f461a6a15ac5854ada052a022d4b688513a25c498a316256aca083404af13d2025cccd0b3ae25744a8c72a65aca883aad220c9a955292ac8988cd534244195456149088089c9724482644047d126224518751ac5a8b32ae31c408a711a29a488ad344ab)
(k 8 26 0x11a808d12725241a2588454ab4d46685b0b11ec3354f0ad4ecaa85389d1a2a08245150fa348488ea535310b943428c41841a42578908d11723649aa4a10d29d2d13110615a2242998b1a217c6c972878418b91dc6181622aca88932024896521a2342accd186272554469651b25c8808b931c2bc489a28a84685c9629084c45ccb90ee65c6398535218ea7a2a2b49c88a986434a48a92aa2e6808af2ee495350b11729682ce618531524357b19a62ca186515a24c468d10ac8d92764357b09666c4f88134665caa98b286494689725150f2cc2762b458a4228e4e4869723648794a29a2c42593b1264e45c450d0124a908a698659450cb19a72a248429cab965202244528cd2a2be9392a69a94125a51d4b)))
(br 85
(k 6 23 0x5c899162454579a658c2c5350b925c54d5521a2b2688a90af13313cbb12151c1acc307319a638618c720c4ec638a71664b50147c2128f894a421b4868af12a5946c8b122a4d4548c713e344a09014dc4d927)
(br 160
(br 83
(k 1 0 0x0)
(br 144
(k 1 0 0x0)
(br 164
(k 1 0 0x0)
(br 165
(k 1 0 0x0)
(br 148
(k 1 0 0x0)
(br 137
(br 134
(k 7 26 0x52a5a16a2d227d2d0f626c46830a121a4618710b5334598c5404bc86289694a3344249b12e4fcae95204494a8095e15b21cb28af152688a289513a334be9694d40ee0da4d85497b1ec26cc712d2d4316b296630d0126426428ab59c52fa4d466a022ed7109b5544045486b3162ecb58b50992129689d11a11a554628d32f2448a29a29c89c8514994051509914a2ec4055931a2b6204a94c451533)
(k 8 26 0x1b2272688b30b34ec2cc9f17615e4189f9a612e848254b71a2106598bb1120d41ec468cd186238618d20993445b8971525cc6983597630c59cc8a6a40856859a02528568bb26a588b399b5742cc5748115c12e3656716e2ec9d13f26a2bd3109f314365551351629c85b8c195284a8a1b20b5af259cd90d16aca18d3a6227cd48b5ae69a98b10a1b2cd89a952634aa939049a621a26caba2a29d8d32129b8489550931665ac990b24e4418d327e2d64084997612add8bc84aa2ad599b0b113e2cc9d0d956c348851014b49d8b9a1213ec588909f464730aea121322ca2a50927a314a1a761762b49c8b326e5ccd10814c420d632aa27e80859d0113242856d3b101594a788527a528404994d4404b582d847166688ada7e2866ad352769684c858d672b426d010a54e426c8d099126204d115d27e298548ad1ac15a4e4a78972b65cc9b09930c4dd554d4144b389e936464a78d11754d4bb364c7))
(k 1 0 0x0)))))))
(br 137
(br 154
(br 108
(br 93
(k 7 17 0xb94dc198b70152b44b4a90a91242bca51b517b4dc571736ec4046d0d112a588468571361244b4b11524350f02baea5a4aa9270ce0da968af2cc59d330951372ccb895928a61c3392716e21c6884397250c35857aceaf854d2d2be2cd5b)
(k 8 21 0xeead81ed5f4049c9690cb8ee618b3b0e6ac4349896707956cac9363729e85c48092e5689ca5a0b61224d90d55424c04f26cc70a530c5895f09b25a3d848972178579a2b985e5654dc26e4c44dd7d27e5c4a89692725dc9383b927286564b989316ec386710e166af8c72b6bd95558c26cac84d9725f44dd530b2434b3898848ab2a18b3a728782e8808910ad4c5370ad2aa4b8a88a89369e89ba9e2024c4ac9632d24dcd10b909126d390972aa6185f56729e2544b49b26258c808f61365c463ab62f62b41cd3d2aa28aa7880a1a30d5f086863a724f57129e54c26d010c74dc68ae6126115694328972ce4c4a88baae221c4045b8c70ca2b49b9531b49b43d6b))
(k 8 21 0x4dccb93918e614a79bb13156cd589ca1a26c4f83b85c8770f6989bb2b643440ae61a62cc41a5a23e4a89303a84e88311a5da7231c9b8418f225a3584dd5920424c990b12e41f45795f11f2d22d9372cc4e4868b925a16659c9e9435a49b8bb26c5c42d2ac8b918e16ca8a72194489a92fa57d5b13709b26e514a98490b72657309f2e45889bad6988a8a1e6886885ccd14e447cb126e172aa89b21e4b4a910f15a5442b44a854d6b3442d4b318e4c88d05b8b30ae4c93f18e4c4409522b20a94e44896f5cd5b02c8992d456cb311a25451849936136568ea2e61324d94a0a55cc409591a2154a88329225d81cd452c4294578c30f25ac418991a2176359373522b428d451661322a49b0bb09916c4f9890d61d49b89e1a24e43c9a92b63d8554b45dc24c31c6b25c1dc688b10a65653714a2a656851b0e2e62349b97621a2643d90621a2d69b9450bb1ecad9663262ecc347d01))
(br 88
(k 7 20 0x968409521360ee6c92d15a4046981325b84d8ee6c85b898a6e2944dd0f2e46ec9888d2044b44b47340417c2d9761b2404968ae0f608d2754c1dc69a9a22a8c966152b9830d3f2542a46905c93e5789ba3e04a93a09ca69a530aac84b12e0964d84047b2a69b8ca82ec89202a2902166b285d08109f13a5c92716e25c9f8ad49454c2747b1d40e24e96a09b8aa4fd590ba534b28a288a10e5a8af28c5448c9372721025c901454d1)
(br 82
(k 8 24 0x312de4f5012762e423e188af2762ccb68d327a988276598894248508518ea88b98811314ed5d08091f31c4f898a762bccc8d31a41dc910b3a769f8424d7a7609e0b9aa627ae22a65495d2762a6b689290f2046749136415b16c4b93731cb593b2668f82b95e1014ec9f0808b658c5d8a9172868ce8a2a762e53f1a6ac8b99670aa67c4b8c30824ec50d3f15a2746c8b907709f2eaac8c515a50c3153f2042f8831012cc614e2a722023096b1a64352d04daa24241c426ea9aa204f4e49290959cc713727c5453f026c71424a92da2ba2726cab24f428a4d82da5a2ea5d98b2d631225a9c841b76544be8968ca0b6d5827b161669f96b1995b42a43b2b208d530791124f8c28b3a7e9d8264549664ed3d40457c87937106404b592234c264b68893424ccc884054528653c418850924cca696d2ec4b484ab61121195d1a62e49295943565)
(br 64
(k 7 22 0x12d614c8848a3243c31c969094045c55d2aa1a25453109947c2347b05c5012645c931068a5a4ed510991ec8faa60d122a2ce8c9630624fc3449d13b2e44656528a0ad3452d1520c7454d913b4249911916a4c46c859a2a254929220d12445b91513e24c518b51061a2ad8a90b96646396d26e358d30d124e2dc8c8a924a4b47b56416e5349f93119a274618b52d229a848b910627c96932868515091a6644aa91f172434bb)
(k 8 26 0x31c2a69e8752124b49f94516e2725150d05b93613663a2a13610a599372e6174518954c41666395a6c89f13b2ca4b4c510d2d44e83526c8aab3220298a1a4b45689f2125445a93b1ac4b456d1f2765c83b8989724244f93d25a5447b03b83baa6599372e622a4d8ad13f3148092209d15e2e5712024dcae9651264b51909505d05a9889116a548b69010ae20c1f4969662444dc7b13e1ac25caf145434254a915a28a4c4b93446985b4a2a723344f93d0994243484995216e1cc5985ed534dc2dcc740425c9b92215e5c82653920228a2764c9a21674ed0910abe826c2e64c9261ec6197d4045d8b94344ec2d50d2aa27663a622022761d4d105c9a28c9310992766392d5642649c82749726e1d45a8cd9666882bcbb54c5553147d4d)))))
(br 135
(k 8 27 0xbb0c71354b4428d900c4d912621c9b28a11c2f8b9096224518912942949a8850f2364c2889434ad94b0d94cd431521529d89d8ee0a53644093b2860d92125449152454c2eca512658cad94b0ee8085ba32276544365254a459d3109d893296618b6a52638999291764c50d09b0669b299a6a55c1315253b34cb3069a621aca58912ca264b1830a525092724046caa6515510c71a6a196721a4d53702b66c8dca7a19cbba665cca593926e5994528626e9d9192024c42ce59986202ab86b0d258859803e9625c858902234b3272464348852caac89ea8a1662653b4cc4ec5d94621c869311314dc849a214b0f64b4b32524048493128a50c34d3b0b328c4986b26e5ac6390d10926ca7)
(k 8 26 0x4642e415a4c8b9424b589318e21250cc310948434d0d056a424489505348d424a90bb2866c82354d4cc565350d93224849893b4544649993115a554a39151732b29a9a23160b91a69084cc8c8ad1465c4ab8b64c4619432cc4e9372ca17668a2a56ca58a925258820c2dc3396625c438a728e58c86a122e29982cd3b29658c4b99b1324e4989291063b89505b1466385ca861766c9351625282bca894b0bb50d211214dc4c9350ae1b2638a70b39372e60ec4c9430ae29c5ba76598d121a80a3e2969389b))))))
(br 131
(br 105
(k 6 20 0x668668be96d0ad4b4b915952486a4223ea988f8b6214498568ee0a399b2fa334b92a66349c94112690a660a71dcaf21e0932d49686911a2bc4d9354048c8868af424a2899)
(k 8 37 0x8f9270afa421e4bb94930e5149c94726a2e24e4a3ab218e9d84589a58c57d530ee5c84f8d60ccc314616c8c84d4a32a484815a5d8a717224c2e9394ec358a928e20c439b20c30bab38830a5484a3854a921869a9534f42944553528251c991431212e46f05f4a0a424b46c8a9136a196223e33a63a1e33a62d370909273366348c901292a18932ba54c30cc70c328c44899212558a492109f14a6c93516243ccd01674b4bb1525f457972314a0927484498a32c61623c85794524a20c879124644c8d92a6335330b904b4b92ee51cafa866189314e2bc8c89d16a2ac2e86b0ab264264cd2c2224a08b39521e484a1a0a54cc3e86b23e18c3995d27a24cad94916729247c9e86b0c624c909524646c8832c614686887186424cb))
(br 135
(k 8 29 0x988f2465772be5984083c8d214552c525312944f4892321cccb1332c427c2ccb154c3649ea3e1ac2626591913756c2cd1f03ca6a498afac6224628548b327aa486b1491765189909b4cc4dc8c93129247c298a72c61e4b94ec4c40a556ca89713ae724dd9ad102464a4a7605ca6e55d5326a65c8cab2172b384ecb947c4ed312cc3588934c2a48704949ba661f4b914e464548891322c4498d90aa55c5192723e51c3386b2d605289b962ad9661ac3e86723e1a4498891323648c97f1529d94b3344f44dd592ce494a292729684859c9e9973165fcab8999965998626230c47cb32964dc668c526a4648a98e172404c884da6629c359191523645d8871962650d)
(k 8 32 0x13723e053cc34ec2865b521276659310a92bcb1a3e12729e4ed1f0fa514988a5b0a5849eaa612e3b852862a7652c3e97711a2bc9895728a464af9414fc668a713615d485374049289b8a7a3e8682d4c331c2325693221a6c85649d9865c8a98296484a9146224bb96547c242a59612722b5530ee504cb11a26c618d917231c8689942450c1022964c88b1464251f1761544293f0fa3143b9372c24f5010ba0658bb4042e8a747ca524a2a66c88099a26c464b92822c2869660890832e45d886a1214a5982cc468a5186408b92b4405470b34f51f0808b947c9f93221a9a886a4a0b347d191366986589929e2b44194b28a4ec1a48c93622490a6600ee9098632c558bb4045489a95a2249e82649aa02a288086998a58c9e88ca965949c9354fc32c548bb1a65aa3e494999622664f915))))))
(br 97
(br 145
(br 108
(br 129
(br 88
(k 8 26 0x488a2a3211647d7f28223e514a091949445c2fd252c614d7308b17224a9ca6217f244a58a10964c4b1a7a28a2e2294295172e44c8751dc57c8b8ab10e4bc988ce4ec2e419c9d24a5044cd171af4ec2cd3d11757c57d4556c28c2ad3d2621568f898a3223e54cbf93d166b18988921dccb077172a78c28614950ea9c8a508b1dc5c836aca2ae244931466642fc4e4b92ea4657141c28c2e4591411d4b29151264ec254ab51c23e5994f0ee4ec23248ae22824650714240853ca395d25e58ca8a621dcd588d1465948a93d1024949c8989352c657d9730e29a6ac4684732e61c519710ce8c85c4770ce5c98b28213922c5f9610ea2544094d2825bca3a0e958a58870ce51c53c35a0e16c0d6838f64ec47c811172cc1168b907102658b094d4ad0f)
(k 8 26 0xc728e2ac254cb0ca5f451c530cb5944083593d50447c7718a0ee4349583c93921e2629587f19a6384ca2e24ab096608a932ac94d0ce1d4aa92b26253c9290d0b31dc4397e073276514a314d2744ed750991945354f1334343488124a58d0717209d07909331c9927a334b317221c4688f9461a4274cb0488ee2ac2e4872fc504b093d11a8b8ac8505452b24ca7213a4c455898ac24345189f0770252cd2b03b966358508ce18e498ad9572d60eea593b2a62ad7709d32c43821c3988d116494ab126434518670ee5f8a58ab45c754d40ee12a598b91569584fb0a172308b7902594205252f22964884ad2f4e44c48faee13e4e5590a68c72cc15d391314949d8a612b2cd3d063a3e87856c17c66a56638ce0b331c9c93f2aea084f5392b64eca090f13e8b88b8811572745599625632c3288151c59463863ab227c4e8651592e44ac8115933507294334ce9392c631cbc9310ee4345f91f1662e519))
(br 139
(br 160
(br 64
(k 7 26 0x18e95838e31ecba5612ca98ddae6598958ee256ce895b3eb182386b12a2f89587712a5084ad4b20c284bb15b5dca38a3885106314bb89f2966588ca1222aa1927058ac2ac8464cb21c162274a117612c3289941c4244ad2528e564cd1611452c231659a5624cbe8509453224b4588c72b2244c69192ec5f4c515d54d13)
(br 38
(k 5 13 0x1452265749a93d22a24a27a9a87f2cc998418ae97ea389a8751152648c89d27c284bb1791dc264c5)
(br 51
(k 7 20 0xc744c831130ab2269586512b3344288324e2645740ad2b4f49996608b2749999627a2c825659962214bc8870ca3226695924aa2859a320e62c4369472665bc579590ca18e41a0e0b14ac7713928a5749e88724e4fca38832869481d45311a21c4c91920e1dc9f)
(k 8 25 0x2de51ca189d29a594a5a561886d0b141c2fc83ab65645151315b23250d79065d2b2acbe90722656c4e8c522a4a8b792954c564a394d29656c5d95322649c94a7a494256a28aca4a4f53519513e1dcc893d25252cacac21061ac4687f05596624c418ea1564384688e2e21564a95b50c3b84e98a12616259a52156a38bb0991225849f03095656c8393d1665083220e2acce94517e14562c5d9af17e5ecb994d27650cae89eaca6752b26a4941b49e9435e429458ac211a0d6a2a3256c730aca7a12a4f49a9452b21fcb312b674235610bb5e41b52513d41c8c83493a1424385999a56cc714b28633e9585899f54c4acbf17117e50d2905fb3ee988398e4f45ccb89352565751319156c59))))
(br 148
(br 88
(k 7 33 0xa58838bb10e2bc3f8ab126274ae93d0a61c4322838ce4654505f50c4f5a51075942346b0a50fa228339962649a8674bb27255c8fab2196116528ea2565f89a8da2960cea295b28647c8c9331325dcac8932cc4ad0f06717e32cad94332252c9e865a1e4ac4aca108b08aa293f4940ee958bf0f251c9993527e2651504089e8ce508af10e4644989921e66927)
(k 8 32 0x15d272534b88996056316369cc6823563154b09094ac9693f10955c6b2ee564212b0a86a597f05090e658a51471632ca61492a964b49993f2ee21ca197f1e410a194ad9532ae1d4628a50f2272b797d2b2a583ba4a50cbf97747c264408a194a60435a0e2fe2e25948f94d35a314a395d0816749c9354ac285092ee12b5949f9772724d492a861914ac6512b26a8695933421d2701e4812e257cab9474acbf93f2ee534a18af0b349d1904e942132438cd26a1b463887ab228a528b31191e53d09a87b0d21f4c887910e2bc12c990ee4947119a3141c49321a164bf))
(br 132
(k 5 13 0xb092d44c515592945f8cd0a1264584c892d14286850b421c4c0919)
(br 140
(k 5 22 0x2e40aa488bb28e4fc23561166276559271725888519a2763a848b2a11ab2a9a44c5153d18a27a92981)
(br 172
(k 8 28 0xa69a8299562dc4f48994b0be1245852504a0735e45d25a1f49c981081254a509d0ce134438598d61f4290244792945104e8ab2445e47712a4c83a8558b31224c8810ee3882ac489321069a97e3222e2528558e2668c892d16e2bc5d925272102b098a26a27c3385f27641c1c9652262ec3d88708a1442e86925a1dc5b8c51664942fcab14a5c84d45f8772442945f8792cc2449921e2dc62848972302a38bb104434669912c24942fcb94544f4a982c2bf94b27a598cb24e2342743384d24a2ac19d6122c4947d2440b30fa25571244a59272b6a182554351c1d43986741c166574a1a4a408408ee20e2761028387f254bb0338af32c9395d16e5bcd499307216cbd848a766bc2747b2964b49298d33256c3b8bb44c1764582452516e52c899661c42f91f08d1dc2ccab08b11a528bf07a5c89284589a92a1d43e93a52c5d88143cb1)
(k 8 30 0x2c45147731a4fc4f9732f250c63ae20c716620c3b93f15e2443289d5c41ec4544c5bc590da0b24389d91325428ac8b122865f8c528e4cc2ac4c95f2862e51514327e2fcb195733e57c8a9334d404e90f1221956f2862fc4cb0ab89972be69cb298d2ee4eca393352c58c899350a5334c89454940b92c455ae25e44e8ab8a2ac61d4ce92d26a5cca18a2956cf8c719a51ca5a3e11328a9a963135494c8afa16351447c24458b222e58518552c58c5f9076ac0554ad8565c5758d2a64cca396518a5e54d113048aca1221321fd871761dcae925514b10ca3148a85899a5353d0aeaca4d527))))))
(br 131
(k 8 33 0x11618e2b8b90de958670ee5640ee142334848c221446a560e4408c50ea1f4334832b25283893a1b4294bb12619a578518d60cba7a1a4b18af2725845da5624c518770fa1ac2045c89594a468752aa3144e8712b22649f0a50a54ad7514d0b927c9116516314d31ca30a3564418638f21165785285793e66aa621c05127c1ec7521e13248ab24cc958832ea075534a11292e45da1a27a28a55cac90931c578a68ea21c3292d096ab28689d2324a8544b097932a494ac85912a2045e5092949695f23221d131290c089d4ac489325643a8950d22525c86d2fc2762765bca3a56146244ae9555c4a7942142578638a52744ed3d09593913a5282f9462bcbba865e46289d87527c5c495a9a1023581025298e4c851a5213a5f84aab221d410af16307310230a2ca8a594228258172e43887d0452fcaa86d0a11291f52513b57c2ec5ca262645547509d2548b05712a0a23795f2262643a8811dcb1)
(br 135
(br 67
(k 4 8 0xca1ad0d1720be20cc70812c45d89f)
(br 99
(k 7 22 0x2cc2b84a89588b2cca988309e932284b747c2cc670b31bc27a598f61064e88f82dc9920d130831a41a44308b51c9789d92907b52c93052916104419292ec28422c8994a5c83d92b0832dc4a493316298264b70be4bc388b92342dc9f)
(k 8 28 0x1151512e49496f4ac4980e93e334ac8528a61622551f07f2262c437aa62fc52c4c8459535cc2394f25229ec591f07f14b1022965c9162342981fcb10a64e44c96f274848cd045a964f49f07f4bc0fa19cb092d22c398ae0ec35e53cb311a2844ca2695895ad62265bd3b07f2a64bccb9352de4cc368330ae1cc298850762e44686110624c3d97e2ec2c44c88117662c9293306acb0a5247cab9754ad4b2aa0fa9d91305ca769c89eaa24242655d0852842644fab22524989a8ea15158c8a9392264bc348cd21256430893142468d65b82dcb78a5aa662c9986b06e4ec4ed732cc5d8950ae17c8f8cb5dc1311d49495d0e64ecb317e2eca1a4e51c4a42263da4e26a9585091a1023f85092216e6684e9722f6a383485b9321c44089aa261724685b8ae61c488a122c2cc950a5a564f82cc40a4e4a4cb1272ed0d)))
(br 79
(k 1 0 0x0)
(br 143
(k 8 27 0x2ae048a9a2048b14d1195c45096f156a5894b0e5d4978a29572c42c53915d2942c54725a4f4aaa563164a89ca2a22aac8aba260aea56252ab95927e2350927a2ec8aaa61632b22049da2a9a85348993d28a4c841a6a2949592912946426539055454c70ab11332a264998732c6514658ab2cc5d9472524257711513931c4654d1194a45890e29a58c51d5917e34e3b89596e634bf83aaaa1435341dd592262265654f0992fc1c46522ab882fd4d42453d770544a1234bb01dc8720c2fc6683b98a959770c52ed29099252308328b597e0a14d4770da0ea4a84aae626a5992b244244429150ee2cc5792f19a3144a8714650d)
(br 67
(k 5 21 0x4084f493a6a2fc8c87d274ae89c9465143286711a3144c8b717220c5d85f8b918a584544a143450557)
(br 157
(k 5 13 0x18e2c45b93515e4fc4982e4ad96e4542dd451325449e8c72cc45424cc7254b7891)
(k 8 28 0x4ac20c0f4295711414242c5192622bd2b0b118e518529260772c4911415dc5955502c4b355c978c70da4553908a9195c49c9775f4514638d215718e4f44ac832be5bc979775c48d0bb162ac8a22569a829620c20d2b2ca5085b94a55c9c8692624bc3f88b2b20fe1647d31c668c52be2bc488a996218e24c53ca88a9aae4249f95925e4e9190b14e42748515e3346283f88b10a20caf8932942e24e8ca0b155c912cc75029e639762fc329391662bc4889d25622aab8b8ab257c7509d1a4468409625149504e8a118e184488ea4fccaa1a26257c9f99734e2045894112d26a4f4338af28a2445c8b12ed2713915527253cb989ca7e9a92712b4c44e5570a14244ac2cc9f98e0c74aca193165c9e85cd3f54c4ad4f13949d4109c87d31cab9a92f25bc1f571077544988bf2baac84089a93a4882455515e49c98a1a2c499)))))))))
(br 92
(br 88
(br 129
(k 8 30 0x25615733234cb196f30e315712ca4fc9785644530a5d49d93327e4bc489652647709914a5f84cabe2ac968ac8bf17152c5097f21e54cbd93b2c28b8b991f4f44e46704ad1f2b447c5925a14cb086712223c8712b2b64ecb095908ea386155925647d151852e228c5093d0ba5f40ad8eeb899711e2fc8b62cbd8628771ec4f52b1636b422ca51474ec99a0e1565ac9595b24a4c4529532964ec4ad1527a57d35022d07494969b50f6664be99122a4bc41d3d14a4ac629611354c4b696509aa725c4b294b22a4f53b28e5155112b23e4084ac7703baae5f88f12219ca3a9e24a20e629310c547c58d1508a23e5c4c2a8e12555d2b11f27a2e28b89922a2ac4e8452cc454a2a728c8be91522e21c56498a6a46521)
(br 89
(k 7 28 0x1391dc13b154528711321ed2b16e53c299511022723b8ce1341e84b16f06b4a4a889c96e23ca7a1e4cc22c1dc2691329e2ca3e27a53ca1925226ac822ca123e9888f90f16c15b22c3b8671644692f0a64b42588f07a3c82342768baae4fca88ee49c1a90f0ce4880d68b9131dc7f05347722e31496a264a521015433a2e1741a9224549289591744c9092915627519)
(br 45
(k 3 3 0xda1169d92d)
(br 135
(k 6 24 0x5ad07284a596329e4c42848708722a348670692dcba898a5a22a898b0a2e24a5fa5623e3f88faa611ca395913923c8b)
(br 152
(k 4 8 0x1151f2aa49c4853525a4948b)
(br 139
(k 8 34 0x23c839592aa2dc4c9212262fc4393f0f20f21fcd308fb165b4c296522a56c438332860923588f0fe5cc23c3d06b274b08a584b55b514bb96d13a67c2b87f27e5cc9d8ce49c8981fd1328a9e88f8338bb295592aa14a4ec958a5942a38aa959276908ac83388a3149693223e154bf22c23cab0a38b1a6a2fc4c9732264ec8f96518a45955134022a724542a93f0f28f88f91a4942983b1dcad955156134479730772b64acaa927276ab88fa262b244d6108f4b441d2113a50cad11f11f2b42424592b24a838c52aa15aa192727644c8109582b49ab3e4ec8a8791a64fca5a3e2649e8670a644cad8ee2042e8352441228f89d13b2b420492aca26447cc52424a519)
(k 7 21 0xd611521ca68b72565546284d0ad4b421c69484555650a149c53c256949630569392955b1214b42295332e242a39162728989089a56449d751295942424b48b13223cc541c484bf13916e9288a850d07252545450fa2d65f86b28e204ae87f18a5d4a595529e2dd1f1652526149288118a48519)))))))
(br 129
(k 7 22 0x13918a21c8c8439221a42e8ab5644f52b11a2fc41d351390fe0b23142952b13d4c41dc6b05921c274c722e2b2a384590728e1f49794b146174428770771fc912642e22653914a468599560bf1fcad47c4649a90208107f26a48ab21a4959914544bca111558431521)
(br 98
(k 8 25 0x22c4e5130772cc45ca698908a9e9611395641dd2f1134fc5190d16304193d2268f90722e5654d28e5549d89f25a22a4b4839174e4388a108b29445c8391f43c9908f1661dd090458710a545c2eae22cc2889110a4948a90d1643684bc8985b2aa1645da9a43c4f9071514343491524a4b409a8cab2284b087920427216c8b11e20c4fa4212b47c879172c24f44282650d28423ca51171e43683588b8f22949d91913e41c8111f21a9882646b2cc1028394f48529)
(br 144
(k 6 17 0x2a29a8a7839294295172761422353d040a6a45c9e939232424bc8c2454bb043883a5a454bb042a0eb885b52d28ec093911a4f4104a12561e45f8b30d64ed29)
(br 140
(k 7 22 0x1290ee1322ac3789d08528c5f8469160812649489d514ba8a28aa07f204b527e09920cb347c10d234bb41c11a2645a8ad13a4fd1f1342cc1acbb16c2648b8c71661945d0bb44c1c4408ad0ee27c4f5311712622055911f4346904093f2a22cc7149447d15)
(br 138
(k 5 17 0x5644ac67d6324e0ee9d9752b253d3508a13228850b32584ae92521a4f449481)
(br 76
(k 6 23 0x4a53b2ae8793f22e24403596e2a2ba8b34aca587f274ac8b8aa651c17e2b4a692f27463a125744082d52917e868458ee15731c358b344c17e9486b342644aa90909a2151710d10a48a3e2124a507131272998a1)
(k 8 23 0x34845a5641d29117434c8894ab21b4489752a220c978a316612d4a4bf2120ab93b4a43693527238824e434438d623ca79074a4a125e27c4891a27689807e95aa231c8b88517e60414a1f95528e2e22947110e10e44cc7274408274a528c204ab09490a5082fca889c9425d42293a9a8558a31742746390721a0f4d0883156348408c70a25689c89a84d2a24e92215110a45c5f88f0c71fc56881294438ab0ba20c348a11223084e89e95922c0f23f96614a4e51310e2fc2cc6b4c51f1312521a53311305d4ac31ca50d610251826252a264f8ab13921c284a6a1209d294a6a1a07127a2944f4a14e4295610c22051716121a23e4390f04590e2041785f18e9588f95f2ae49cbc97f2c24c49e9591dc2054f077262434ac94f27c518a511f0d21845292b14231d074a4bb))))))))
(br 88
(br 148
(br 139
(br 89
(k 6 21 0x1ab2b60f68f8a29965840cd57cb798b2ca1f43a84591a508cb13295845a1e132938aba5a0cb4ac5690f282294bb8a2a7a4e83992d23e49c5297e4844f42b51f26656ca1ab225a15a8f92b1fc59519)
(br 135
(k 3 4 0x17f13d19695927)
(br 147
(k 4 11 0x1650b29e8ad0fe4d48a9632ae458bb)
(br 59
(k 8 24 0x1fcad89909223e4791518a204164604578921b42bcbb08b2be4fc61514234c589918a57c9993f17e2d49696d5fc47cc5aee18a494b29572825c41659d25a4cc4087915a83883ac21764ad1912507f47c838c56b433e4c8ea15b15a057ab6595914acb1a8a6b43a94b2c24953515b2f6204a58bb16a2bc4c9150f60b23e8c515b5b4b083c862a725fc8a95725a2042687516a4791956462cbd8af0f660423456a8a4d44acbb4f41912852b2c20f6ac85a9264fca588105db221e4d699f27e52d9d14b28a929190fe338ac8af15a65921)
(k 8 31 0x14b15aa28411455945953d0ad13215a3c99a1912966e43f9b147ca50a511a1ac8a8932f25dcaf95706627a4384d2c656c5b87f60458cbb24211e2ec690cd1423e88396d14b23c49919242338c5856856a7a2ec8ca3eac89598a11e134958ea1562d89586b04d23c8c963176234af1391452b46294b0c52a613559242968528839421d4b091911927419c310508b2275710e24d44644e5452b4284af13d2da47883a42658c880c24589d4ac256c8afe5c49f8675143a8bb1b13221f4c68c5176ac856856ab2334c694b5dc41c8f13f3569296111f07532d190cd19147c969350fe5645d8c511eb1921204256348af07551c909b930a514658a28b224c24d1508f314bf)))))
(k 8 39 0x28c1f4a1644b093d1761fc348bf0bb057d912ae4e53b29a50454565052ad6b18cd11f6c447c7507614519155c4c94119a508af2b61d5432ee5b4bc92d14526a3e815a1f52b56cc59772824b4bc9432fc47893185176a78558659461a559055cb1942958cd11e1f4bb9ad12653cac9390eaa99168383ea6208f93b06b334ac94f41c8b11e5dcc516a17615f41c1f53b284628bf29653c3f943494256514b185b11e24c5793d25a564a993123e4594b51cae8568bf2dc0c54e46595315a529332822ac5a93549c32d1504aca7a1e54ca08a525a284ad96e15c9087724e598be99b2765aca19ad2e20eab285bb0a51c5aa320ae2cd3f))
(br 140
(br 162
(k 8 24 0x13a564266a0811a2ca3ea688fa8e4f5170bb256898958c2a8e4cc9e95d12b28e468bb96605922d3940c0e623e8b889a56256a09220f41f539314164ad04ecb9913286468bb5649f82d08d2cce2933494244315472722e85650324e1848999915951c9c92b45429a45c772720a6a566285d10722e4fc3b8ab29621c5b93147c99afe29aa3820e81ac650ca8ab228e93895932382568b31634f41542c91a22e5d92a0590ee45cad86722632caea564f4998309991021c49f93d51c4a841d4d2be5d8ad11451cae91329e49c838af13257c455990731023b840a2e08a5d88b93a4e565)
(br 176
(k 8 25 0xc50fe1cc205b70c25b49c88d33a0c50fa2fcbb89d15945c9893b0e62b2838cd24503040a0e50c9c95611522e315712fa5452108a15a4549c9ad28649c51d172a21144692a0ee45c1788b2ba4fc9c9152da3349895129e5349394316e5983e8a392a0b4ba9332721cc518b318a4542287a05f5332864e57111a4795d2624fc494ab16a114a692712c40c2e2d2aee2545988d32250ca89b52ea494564408610ee0ee3fa2e4e42cd1515d33475056840a8e8b866a06266929151212fc9888b9663380fe4cc8f1076751729e5448a9312ba5d86293b10351d2b12109fae24ad152f254462d6513b45d13)
(k 7 23 0x8393f2f22cc28ec58b315925440cbf09609532cad147334cc8c5ac64c450d2b2ac41c9317628e13a0cb17e3a9162e25b4ac92abe8a39575745f50716e2b23424aa2e1225a8559663151f0a3b1641c5aa4249c4551308b88b92219d8b2ae12c3f8cb3323349894f0b22cc898930b18ad2765590717d4e498a0621c9382c6c592516a664838cd24e4c4ab0b253d4717647877)))
(br 144
(k 8 20 0xf62b24d4a69162550715a4ec2de9ea262dea889e845ab25446693524e5344f43ca261a441c93a66a980d2458d32eaad93305f4774e50725a2d4a88a52ec2b22b2b8aa64ed4703dab2368898af95154c5d8aca8e11e51c6912750c40ca792732c36a62056a262762c93315940c8f2cc1d44393b16630a5bd130bb50c4c4c51856348181d5530964b4bb95d30a2349393b51c81051c95116124599852aa2ec468a316aac93b2a24f4ab033a265645992f16e49ca78812aa50ca39171568a92b)
(k 8 26 0x264ac96140c6ac14d7f55c21c9caa62565d88198a0da9993d1610cb0be4e45a85328656cae8c521ca9b0e28a1325688fa725849d93d1dc08b2c25bcba94113a5449aaae4f455832d392549d94f08743d032ee50c8f065a064083489592a5b81a45b88b4d4545390f289845881a1e2ac670ad84e5a532ce29b50f28198f14f47cbc82b57154caf8459320a64ad4509d2b23682b5772aca085f2f650c5fa8e226938a28378b09591994e45710244c5342b51f54d5727a19c4e49596e0498814d45096e878b095649cb3))))
(br 138
(k 6 25 0x2443bab22544f8b328613a8988f90614351cc7103184274ad26416a8f89d19650c9293d226664569652de31c752aa584275390f22eca992b21e4a48b935)
(br 154
(k 3 5 0x1e49c91722615141cbb)
(br 132
(br 76
(k 8 27 0x4340ca868870da55c9d14215a3ba3e14d0bf23244c4293a335711428b85184188f25a4ec5787915a4e91341c10a4593b146554968af2264bc4186d14b2cd2b0499162544091712b4643b85b5292b42b51311f4c47f11713914a598a310a58cbf9472aa226b98568ea0b251d2b1651b43b8ac89d2045651912a23e668a125e9f845c9d50414a4588989d2dc22d312b22844ac5044885b2722944e85f8ee104a996f45c398ac8f22829488caa24bc504b711949c9896617e2269588f22e2850711714128e8692a0d62c68691725a4c44c52b1242569485f9668798a08311e4b43b8a13149f1130ad2a22755929a4642b49596520e4ecb899a29a988a3142504c7)
(br 63
(k 5 19 0x23423e1dd17161534989412a22ac3c92f28e18a4f89d25619c9388f90a52921)
(br 64
(k 7 20 0x106b289fa4a1142a9452aa17459456c9d10e2b45b89f44cba844ca113e5197125e10714b504a3846aea4fc59851a521e44392f2854d020ca10221844e9764a4a50544a10612949689d2ec4692a10d25229456850a564649893b14d2b68997655c658b34841d44eab219447ccd)
(k 8 24 0x419411070a8a8228e504ad89d25e86831d4124e45c4e92b2be4851310d47cbb09d2cca124a11629a638db8ea32c9d8af10a10d44c0caa292141c910bb564141484639423983b87329a0a61dc6594b284b29311774bcab90f17e4981dd0d23c5bd3f12f18a21a4a89598e8f8959652b252c978a306522cab08fa1a5e4c885c51f2864ac4faca56c9096115b23e4ac4f8a16145fa2e0af0e26293129a47c4193a05f9222751f0912ca8b9310ce2dc9392128231c55966528604cb8839264ed2128a5949892521e2966588b93a1451acb30692b416695a3e2561cc5797f262294519071dc52c8718e948629412aa214a68950ba11624c4a94d294cd03148ba52528b71462cc4886518e27c1c8450a2564b885d0d62145689513a23479))))
(br 93
(k 5 25 0x2e2a79772724ccbd96f2b68386b2a267457a5255cb996d27644c9892b2ea55462895)
(br 135
(k 1 0 0x0)
(br 72
(k 6 25 0x4588f85fa0628c8398a19c3c92f0792044385991f20e3285f91e51c2749593e0752ccaf0bf334568a88a8a3e5a8628fe2ba9e84e89f102194ab4644a8be96f2a61948691f44c504a5)
(k 8 28 0x6390d1ab274439591315fc184cd0b71d54d08b18e21ca30e21dc31cad47c9389f11f45c2b581050c7f2b28f8a6965274be8639172e2668438952fc565450d3605470b9a2ea0849c9d41c31c8f863a62564c295d28a9e9322940ecac84ad652142a84c88f8d25a83e8ca27c5648fa7a4c41969091719a4acac96541c266b28b5434614ae8ad5141168387b1661dcad93b2ae2b4a52724952909944c0d2334b8840a1a4f43e8409414a49c8a32644f9592de54cb08a78669328384f94a1452564c91f2de435130514b725251d4d07a49ca989f2b2294a0a620aba56a284c92b2fe58cbca1a1a43c96f2a65850303aa524ac818cd26244c3c8491c4aa98a0a327e53c8693240c9d89f24a5544a8ad1411fc3e89499a1329c927226584ac8ac96530a1b41a9390fa114aa92528a2144a8ad19a388791022948d))))))))))
(br 88
(br 148
(br 89
(k 8 23 0x5143b89b17e59cc38a12c6364a997f27e4949691f27a2b24ccbf91f04656892880aae2b45588123e282658658ea46493825d8b2964f559171365430934544cc40a1e0be19c878a136656c2b8c53ae4cc6584099a26c4691f17e958ab8aba664fc50d251cd13958d2b2ca2024ac9914508c9e89ea4e2c68a92d4d42c626c529650ee264a127a1e43f88b12b07f0e65fc2990f2c24e852d6356c58cbf13225cd90974642d8b1a3e102364cd11949c9f89325a564b7)
(br 59
(k 7 22 0x2ec2ed1f2965fcad8bf08132c29665925294464928bb1364f4528672025b841d3324a47cb18d327a9a80922d44c95752c34ccd27a4ccb712e2c64cc83a6a1324d4999b2316af84084babe4f56d1961424d4af14529634c5723216e5140ed351962be5f8e628a29440897136314568cb5052b0b18af4cd27)
(br 64
(k 8 30 0xcb20e4fc4cd61062ccb52c5ba325fc232658a5ace5c54512d34c26c839420ab93699ac620256d5312d60441cd915b15320e69a3e2965d8aca4a16547caf8afa0e28a498c516a46455db315732cc69610d330e52cab87d2c21545d8971364640d4c516a59c55d25172ac84991f6042b45d90719c0a5515695b4464d915913332c838972323a84d9354542d42857b51c51d4105aad2184a28a516958caf94126a494468d9334364a3a4ea189291943c58c0ea8f91518a294b712e24a3149b052a3e4cc62a8a0cd51d070aba8a6dca398338e52c9999d356594668b52be9a85594b32d2b)
(k 8 27 0x2ce51c878bb14240408a30ad58752ce4949f99657c4c86d0d31265f8ac99a12651d6352c51d070658d35144b8bf07d3141e4628af2be664b090728219c6583c9361f4a50cb4542fc8f8da0b23a841ca52ec5644559924a6148f94d14d5a54708f8e62accd09c8ad176498c38ab29a594a58c558c8f9010ead6a8611934c9f94127a4e4b096d2fe56d5d1432b228683a420698a6a0e19cab97b296b492550c3a8d915e32c3368396357c4d94714b2fe809611654f48792d4d41ac1722fd4b22a2958b2dc1326dc8f9152beb185731641ca38c510f30a0d628e8f9632f626c270593645a53911f1a65b84d51f2865f813a4a315450c524a4d5650bf2bc2be52c3c96d2845b87f2d243c57869c5f47ca50bf29665a5615f52c879630da264578bb16e26d27))))
(br 128
(br 169
(k 8 23 0x4cc5056919615c4789784e96e9c85baca2ac515470770f24ec47a4e16529a5853925e1fcad94712623c819332da5d49e8392e2528a68a52aa40c505712041e51f1152724cc9e99928e49d2109da422aa2724ed2122c49d471a62ac8194526658c454a294332255c838bf28e58d1f11327258d2f13b26632c81845956a084c8d32c21169094512751c4cd4121e52cb2aea17614a348b316a2669c8aa8f2266658991161662fd2727425499a7aac84c8c39632ae60497975564ae94530a534535392ca47d79)
(br 183
(k 8 26 0x12b13341c8f95516e11e5997313509991a57cb320e2bc9d0d315c11e9d8ba9c99527a13b534adad2266cc84e54b28a47c2bd4d2e634d130af08d2746d047d394eca5913624254274790dab889c88f16a1e4368b313a4c834c958693121d98d2e652c36aca13244c9091f40c4ac5a50351c4ec2c64693d2ee6553519a5b45a5452ac514b694120415615e1dccb4cc44d3b2c62762051f08f6ac43d7f15b20eb4857caa9812d24e45590f12a479474f44ec6597517347c730ab0cb23ca096126655cbaa9622627a9986d2fe23c4689b16611f204cb09a2764cc791324e8c59bb2da644c39632f243caa9ab18a5eca08af2c24f4af9472ae44ca589b34c274c588728e52c57c8f2764bcb39691562668391f14d2764bd2140d59)
(br 172
(br 176
(k 7 21 0x454de9634d4879871a65fc2bd13113614a589a93a4f42864d89993d41c5f85599627ac38d30d344ca5893889a6ac28d205da66249136644d432c9d0ee3c82744cd5b4d48996529a61c6994708d50c4d5992964084688791e5348a93d31659c628812fe8182444694d2cac2a321993729e93b2fe51ca69c930e554ba89daae52c559455c42bc47846a8662cab9032b6266a6893a8e2e657d9514746434d3b03f52d21)
(k 8 26 0x82244ae94105d1a4493322d43a89d10204d196408b8a768c84d83b91e2fc8394127a24e2ed1320626aa58839024bc50c8393b58c27232caf2be2fc5689b2862cc8794b10299881aea266698b48455873061b4ae97135e34d3b1564cc818ad2964bc408bf26a5d51f1130772bc58d0716922cab84099626a8181b5416f440d4b143296ba856d6915e8f88395f22652c5f89b34c5e50f1a42962c846a725fc99927040aaa9d88395e17e59856d0723e8182c9334f40d2228bf2064c89e9364e81a64a8999271a60a80a95622c399222ba46893aca5346686688a11a5349d465451190d311a22ca392a90879))
(br 76
(k 5 16 0x1089169c24a8a2dc9a81dc9aa8a1d8b50f23324d49d13323c2fd7308d44c9398d)
(br 64
(k 6 25 0x122b29911262dcd087511e274c48ab0c8a9a9d869c9d5a45a862d0319655c9da82332b88628f24bd190a2b32704c29892ba2852714145449c49169484aa935)
(k 8 38 0x23c15f01f09d49c4784ec8f1dd6115544c8f9432969a8a1a8e6ac0e61bd504af892a295523e24c4adc50a2a6a838585414548d0b38a0a0e574c29993022829591323e50caaa6a1d4a582d356d088389369c15caf8ba2a832e23d35126a28763022d48a99d5cc3c8ccb722bac596d31a6b5391355c49e81335749318a5ccb8a823343e89131a68424d7502aabaa39852da12a5a85d0f21143a93d2428c8179464ae9332269c83b3824ac9789c96e0b2398690b71dcb8a8a1e4d58a2b2a0b2ba8752aa2c243caa9732c69a92127aa683025845538a6f4d3847a82a28c516a694d696d14b614038210ae0b24e97331a6ac3c84794535a634b689529656ca19b92ea9399527a484b894a2324ac4f48c9412744798d24e484485392aa2d4cc8795a40e612b69c5294b4e48ca8ab284f49d26a23290b121474e4124349a713a4a9611352bc5cc150b9a6a1c8cb046a725a45f88b2e662c9793b40c49cb1966634ab))))))
(br 108
(br 140
(k 7 26 0x1762a9470999074ec898af1162c651cd688b2442285f2541412be044268935143e92f36225d8f35a2bc358790e62e82ec5528ecc82289119c2041d89d59413a175654946850f05993b1472cab09a11751f42a8b1a4a32ad4902334750952f25742e849947534928b22560ea4e94721e2ec3b97123e164b70ab0ba2445b92521e5c4b9)
(br 156
(k 8 24 0x8b0cb0d61d452d1f2fc5d81d0912c62993b13d09d1d45d94113257c8a9332c659c87ade26a368b093d116208a293d2664ecab0458ab24e4a8cb14a1f45f96529a47cc69a73162dd2b1331875149586d0ea8389692f26650c32d2b54c13a9593d1563385153520e14a41c969592e6684369151768f9532e411a5c88b10e2644a817225c8b2948a8af1322552b0b62fc4889311e26a44ccb1131d47711309aac257ca198909154c3a91611e2743394323e4d4b78cb5641154513543c4d541135165250770754ac3993d316122a98478ba26644c11c9d0b6528b0a1e2ba256b893550c2c25152b2661dc6716f2ac2c6a98ab26a5154d1132864ecc2ab20734d515095875274a18b1aa65149f92d21e165251352562dc52a3e1162744ac9288f2264fd3526650c9e82b9330fe52972598565250ea19c2e5732da2acb089d09d2969e94713d4cc4953530e14b5151f16143d03)
(k 8 23 0x559452453508226611632c11e6593a87953059a1e978b9a26196b494523e9e83fa4e2c2c689a8ea52ca38b8a5a41c1ac2bea18492544093315f41ca590f2ec4b46451f58c14b43ca291612f40d631024b49d82fcb328e298ae8ea44c838479762969aa4a27a2269a88992d115204bb2ca49440cafac626a658731dc4544cd3b09544c0ce2de5d4b28ea968912662fc2046b0b250cae94719a9589e92d49c2452f0b4ac6594ac9560e612e2ad2b28e4bccb8bf122575450550a528ab082aa4e4f48194b2de226598b8a864fcac8b0ac60554ac63d6312b5fccd97b25e28ace85919655cad88f20650cac8e633aa3889af29a8898b30164b3204528770e649c578bb2be2ac9e8bf4ac479431614d441c9a96151c4d50349541)))
(br 140
(br 176
(k 8 24 0x10240c3b8b316315d49c5c5391264886288a4b415ea3a562265b84584894720459a1e1cc11a9293a055494ad15b2265749c9432ec4945c55d5e42baa389d0e617c4689316e4b44ac9397659c5c5391665a4878a3af24a84e48d2ee49cb6a421471965c59504892a87965147147594499b316e2ccc50ee2ca9c862a5612a5d8b893a0ab254408b90f255cd29212ca5c4ad05d92a114488a0aba2e43c89d16e5948d4cc564315271764b49c89d8ee34c51d2b18b44c12aca92735a1dca395d2424e4958d6b66998a383c902318879212725a50303b913204b72d443c998b708151c6999912a1cc5649d2ba0243e8ab22658c4cd6d14716e1484ec8155c4cc958ee2569682dd5b2865d8af0bf1a475)
(k 8 27 0x4880b32441a5631072ec268cb204ab0754ac0e53d27243c2cc40a4a29a594d99a125a4ac4c93d272628908b90969029d8ad2da43c204750812429992b1635042c8c551c51ccd10318a89b160f2314b712613b2b62bccd97f28632cd096d25a594cc8ac88a4e45b85d4cc4cd2b31212a12a2e88d2565b4b48452caa3843d336141fca390f534102958c792232c1553925a0b393b30a488bf13ab194b25a32d5915a176d08d0aca51d1f0a3ab243ce084a96e184cc9394f404747c33902266a38a0a566c4c513d49545))
(br 144
(br 147
(k 4 6 0x2a644c534295614f48a85793d4cc2ad41)
(br 102
(k 6 14 0xa544c8f93315650d3916e272a9834a8e15a4089c947664aa84ec56899a0eb794311603a8b23889118d5e49caa626d59)
(br 160
(k 5 12 0x24a33a5e45552554c5a8ab5642b2929794e454d992da4f44fd13)
(br 158
(k 5 15 0x14a9c8a59766842ed532aa51c1762b57125a2cc629a70c524a9c896aaa2f6a396d22a5c84b8e628e2e4ab)
(k 8 23 0xa592d0cc9432e63323ba3e26c1755b11f40c4e49f9472aa4b56f12d4cc56d7b11f2d55909d91f286664999390e2ac99613b30a3ba9a22a2664e44ccb947c5a8752fc51d611550aca3e4cd6f4d40772ecb90b095e34d3915f5a41dc2f14b17632cc19432768f8478a626a2ecad0bb24c5b8aa88f88f17b2b5592044ccd38cb16a2663c8579992d259cb6a72a685c85dadeca88fb122c24e48f99932a2729285caaa11f4e56f1611d45bcad14327252c6988b27e4ecc69b529a62cca96d2d24957b08f32d7105ca726284896127650c9c87554d1315b16f5ccc68bb1734d49686993b16a5ec9f9a92725bcc6ab223e6599708fa8662cbf11540c5549da665847309316f133534a392527e50c4d8ab56419650c8f96f24a4fc8989b564d5a721565d82e632d55564569772da2845c979312494a6aa62b6cd88f8a9a2ac38bb96d1962d4aaa5a272af88a93f26a534a39615a507)))))
(k 8 21 0x25611a1eca107a23c3f89106229455959029652b3e8f9852c249c295132a626c338cf96e23e2dc4d89aa0e9d85283f0d643c3f8913144d4af95528e564b093d2a619d1512b14743c838bf13655cac9551222b45b84e458a58c29634accc857c8b2dc9f8d31595543688f8699762b5351594944ad3b0d312e628528b718a3385cd1f0ad2dd1511322a4ec911dc0ee4ec970fe2665d85998a0f4a190f23e51c488ba27e164b095328a22c4896322a3368f85595a266a3897852a3e4cca396152c4cd3b01b53d28eac93b2c287a06059a26528b72ae054b69272aa0a529a25c9393b2b23398a116a382958b47d2d))))))
(br 108
(br 148
(br 67
(k 5 17 0x504508792b20e22c24644b88f10a41c8111a10250a862bc234cd1260812e45f98a2643b8b7)
(br 149
(br 154
(k 5 13 0x1423342ec508af035b0a2048685299a2a83b1ae2ce2852558cb085843c8e25f93d)
(br 56
(k 4 7 0x4b212594b192f16964423561)
(k 8 28 0x8488a9091150ce3a8691ac58cb912e2942e29e91f34214a5841550952c998f22c66149e886a1225c8a884963584558c22125949c94d0ce4cc57846ac6c081425985f20e1423b88d0ca5286b24a4546287f0fa1d4348993345a422c63a125246b93321a6148a92551c09d31492a825f8334a113a494d48971724f42845916324aa584eb0a1142754914b51c348bf232a2833822a5088635c5c84fa123585514b24a524ab9432661fc2282d0ca1a44c9150ea5b4848f2163284a29161424689719d24a0b35c44ba5e5149994129414245b0209f1251415b4b312e1942f93321a50c6ac8b28a47c838b6996e2825ca56cc3586283d08a1fcc68b70ca2143149736a09a5c432a8a2823a90d22a495a10fa03b1dc9905094a55852a12234cd1090790ea5249294125e6ccbd8732ae47c4f883156294b8ac625ea28cb274614b28d08d6b085b4af94129245486925212668ab51c81)))
(k 8 24 0x28e2ae3c9a1292434be9351024643896107928a26a938b70d74243354752c2966ba3e26a3353906b19a5856313d1712c2a18810d747c868b754c4341e45597b2b651c3a8d724a5f4a5a862942891f19a58d590a51dc28a24ca110235c389590712e4a0a0e02e49d24a4543e8af282a18839322148b126334628b721a2ccbf0b917e334509410b946443493a96998c58b089914258d0d27a878a189f20e5d85991f14a52c13e8c89d14a284810d74f52f)))
(br 82
(br 160
(br 102
(k 7 19 0x18a2ac9294926a1963983391e27cad89aa0650c494c704792b184328750920749293913e0ce4d4be84ac670f6b794524442966022c47156959252cc4f89390132c5bc7718a51c9989fa6a23c44c31ca29250fe19452c772ba9584598a4fc8189fa5e13e9a880a6651c4048f65c2568093b2264cc9a92550c81)
(br 137
(k 7 30 0x4888127625c2029592a1023385d4812a66acc39390c625c4a90925a838c8965266ae84a9660651dc2d8752bc204478fe084b3e0ee338992ba328752762041d1912e232cc193b0b625cb495f2b224cb095727e5f45852519f174a98adaba2ba9c8495455e48b12540c585350408d7254598bb0991fcc703da0e1286652521419c8184298e9e8839792064d44988508f1646393a165494639332026b49e89e8b24e48189513d4d441)
(k 8 30 0x40c0e613b22c4295616435cc720ecf89ea0631422c8f174b08ba8ab2b252c2089db2a20ea48b30a61ae9a90927e1dc45899a5a4bc4b4cb0604a167c408578408aa5cc5bd090592ecaf87f1971534241556311d671632ac4d48090952c2ccc7081524272b7975292b68b79494bc5a4b1a862a641c8b24e1669d84587f35c17ca282fac231cb6a8e95867d435e45649a94927e4b46550756c4d50312d15e13b4cc35d2d26a1fd750ee25a478cf8ab4249788492d74c4252705540d3d07f25625ca18af1964e49f88b2124bc9e98a4a80fe9e88f20622c4f4c713d164ac8ba14c514772ba41c4e96110233827a514910b252c638ba58525)))
(br 172
(k 8 25 0x26a5144f54933a27ad494b0916145e50925a4e457c44c44d670ea4894924a2e69d8579561331e50f12552c8492d5840ee4885d2644e4b98b9a6a818a49033825f49d90f296044149131794243e8cd25a2885ccc3a7a27a8f9390820ba2889d212c080ee9288f12a534a290326623e4949993b4f44f5612441dc4108144c6392d1254e5910a3a5a3346391320654ca188d27a57cbe892a728386589e8410d224e4ec8111eb08c70ba54ca287d1614e45cc3ea2627a3b97d1395a42cd0313552c1e42cd3d0be2bc8989d18a1f52f07747c32c9c88b0ba1d4288c51021025999a1275cc3b8991060ee9ea121330eebea0e8089686ba26494b9)
(br 64
(k 7 28 0x13514c4d4792da808411016641e56914d33496839a3e091494cb9432b64cc4ab2224a1dd8114525e066966849451423143e83b5946b92734e6044d5990b324e50c6b8cb2545252d12f28655c9992728a6d4e094733a3146597f0fa35cc0aa626ab395d29a104b69251256452b17341c594b99992ae54c9f94320e244b69912ba49496a2628e524a29531014ccd3927196276899650a1ae6a592d27e2268399113b49561)
(br 102
(k 6 14 0x10121247c4ed391011472029e93931c8988099623e9a92507315e4fcafa8a116254ab14502097d2ccab244404a28ca15e47c9a8c6a025a432880a4e27a33848a4a4248f)
(br 178
(k 8 28 0x18f172b087b0ea0745789910a20c48ae22844785b2fa4942e447a6a25a6389d10140d1329227c44c44c938af2d25e4a59634d45259114915622cb488a6149f93320e534524af94322640c5cd0f2965e45d533045a9220c3f8692966b857a4e2e2a3880a6a4fd3d25a4944ac256c3a7a2fa8988b2964949f9071491422e42497d26a2bd852c64b5391996045d0732961dc284b90b94cc6e4849335341cc5113d2444f5030b920c6584f9350ea5e4b38d727483880a262e2969251e402b9721e43a942278c708a4d4b182844f424559815740a14d49e8329324b4c70b3244405030d22743b82897257441)
(br 190
(k 6 19 0x5cc52c55d5b2f2524a183ba5e275010776049f96909991327e4aac20a144d2504ea0227cb48f29a81dc558c2a765a4ad87919640c89a6a276a5a3e14483909)
(k 8 23 0x5246d4604a29bd26450c6909dade4fc3c9274f45ca6a29a8f8b7a2641c52d2d2ba10f61443c1954b4046393f25a5744052f31a5b4535811014f489a7213d6644f53928a5759109587925a5cca10d209ca6a9592d2644d53d20661489ad22d24f439015e58d354acc192a41cba8790ba9451ae4ec65a6a44cb4a0252d610950ee5a4c189d1722929d96d16d0cb17227c39a764e46292d4f489852d492664b48195f2f24f545095a724bca596950c18eb98772de0d72de9593d3162143aad22e44e95313d4b48986547c4b50704b99b2ee234659430ee5cd352be5b4790ad85d14351452d130898bacc8a2a5e0ba5597313a9a89d9631e48391f2d280ae22722721324cd492062e53d12d4ac49d81127664ae89cac632ea294320e2882ae4a92f1734ec93a6a2c241cc195b23e4ac9389d18ec098b2a6664b689aa8a2e2899912f25a59512f2729289e94b24e4bd09)))))))
(br 154
(br 76
(k 8 21 0x1632920a4ad255848966a29b53329597914903b2850d27e171245130a119a5b83352b504274a0a7a122ac8b88b8b825cc2087927e2faa095916e4f4bf02ac3389119a4b4aca725fc9f846ae615e8995b13a1665647713eb88a29422049e8e215e1dc2acbf1132cca18349454ac1dd6f13e21a1ccb712b19c564810bf09144c8303b2842b65f91e0ee2fc3f9ae1e42665f90310227c5b88f1664e859959302286d29571044ac4ac6931c2845994316f23c52d134f501)
(br 52
(k 7 22 0xcb0752fc404af08b1946384692a17e1a82c2404ab2545784b11a664a28c749c15631cb7a02208b09572ca56c8f9255a4418b908092a21c5c8792261946690215e3b82e4ab4f42e4b70b09021642747509d2fc5ba8219a308bb)
(br 58
(k 8 22 0x52cad8d649c10d2725bca110222c6b19635d2b27610128295a261e4438488938b3206808792fc504808ca10d091102809135cc5f88d254434504af1dc21a9cad210219c2588b0f65bc5b9332ae40c3c94133231d590c086f5730ada02a1ab22849d0aa2024399b0aba02c397d2d24b4a3855ccdb2a1843b9692f62345d92b276ba827c950954ac438bb0c2a093f1414944fc2dc3d9ae49c50d7b1166049596f2765a49695d1768984e92b0e9a4e1c8c7286234b487709143444c4b043a828085f9260cec085f95940c0e4490911845ba72b085650d2561e42c8af0822dccd)
(br 95
(k 6 27 0x10319656c8992b202584109891b4879450f61720e2ac9132024587f11e1e42c94112e24c3b8af19a2dc30895)
(br 74
(k 7 30 0x1565748127e2821411dc4f8930b621c8193b16625a58cc70be23c6594b22624e16f4ad4911e32c9c91f2021412ed672264fc8d2843f8aa0554ac71039a56308399811043c859941334202156c08d7204b091327217430871176228a092210d2cc9d8cb1ae1b43c98523e44c2e8bb56432866a7a077154a193b1963023691314523c9f8590e2334af)
(k 8 27 0xa098123e25c1222ad491961c49d8974ac47c792c20959664ea262264bca105fc48ae6166b0848a261c45093a23c308bb404284771410b260447877176564282404a2942244aca5e1423c8aa2e62e51509d2262ec8f90e0109420b29594716e5c5492b2668b28ca2560e61b4338912c2604938af1161068993b0f60d4658459ae05a2264e439835ac655c55206298156b7a56668872842021a8e218e0a132c41956184284939434ac8f8a0a261649f8790e29e8818ca0c74f46591f2e64fc2c91315e40c388810ab3343c91e044d5f23c2d8832565cc8688b296508a290d2c21ac9f94b2043349f0f2244818cb12e114328ee0ca2e29595f2862dc1220aa50ae22e8873a2524dc8a590223e3c83927a27ab09720cd5cc8984581793e9e87916e156808770b75045d8af5648d))))))
(br 92
(k 4 9 0x4ad452c228a8c90717e1e49e8434912664f559)
(br 76
(k 8 24 0x29622c3d8215332ce2dcad9273025f9691334f43153b2862c6514b49714ac1dc2fc32a6613a9e9530b749c2ccc70952ac4054709ca8a31cc78ba956958594b7215410e209787737a21c328bba8a274398955050108a1f4428cd3025a4c29020821d4a48bf29a1a43887d4b412b19a4b5412042ac9512b4ec4791321a256a28408ee2865f9270bf5f4d28c50a2a825d46390d17e314b723e61509101292104508b712a1a4c093919a8a81c54511f27442880899a7a2024f50325a2023a9565ec2ad3b04544c404730b32541142fcb30ea57849d0131c2cc5141d25a3141c445ae240c488af27c2cc5787522a31c628820d617e4e96e2b629622cb31265ec5b89f1dc25e5f90112f4e43892d4344248692d13e254bd8710d640ab21222b69988a94240c8993b0ae1949589d18e20507)
(br 87
(k 5 15 0x13d28410e5087708f5f5410a12dc2c8399265843290d1222743c871)
(br 95
(k 4 10 0x254308910f224c2dc9d0b21dc3890d)
(br 102
(k 7 29 0x3b92b025484a562349388f13f4942593928e102be9455045653d095464ab058c4b945684a491524a56c9f88b2cc2cc650b35f49c94711e44c8f96520e6149eaa60954ac9398f2b24549f93b116494a298527247c8c93d20e1c44287d28e43c4388f13e638b992611a5b90d)
(k 8 33 0x2442560d393a4a96622c4997d28e13a12a214a3a4e4f820ab245496859a4a095949404929192cd2f03993a5b8428ba2665fca392d24a4accb09d24a464a195310922a495610ba6b8a38ad9062966585911624c4f0ca1453168c86d2124bcb892d0a618e9597344c1064e84a99619487161202478978ee23483a82408969760ee41c9588384099125e958a596ea0880939694a48a598a13952d851472929691505549408231492915122a08ea04a92d2129582ea0e52441c932fa2dcbc8c512210916e958931221043ba5e454302b7947495415d4204629730812544292512510465c75272053684c71095840ee408932665842398127242507040ac2478baaf22451311321c18e23c553324fc1689d24e2aca29094f4109202212b68911d4a294918aa08585092025b93922a21cc28c7a1a41c9294727ab29421c412b2549693924a194ab23e4f48391312e1d4478830fa1dc3087117634879)))))))))
(br 128
(br 76
(br 172
(br 98
(k 6 22 0xa981d48f28225447c812d41e4a52325142b8a1a1223e698a993a2864f84d96e22cbf858c7749c2cc61c8f2322dc5289d1a69d849c9d5cc13697a1a17e4cd07)
(br 74
(k 5 10 0x1363f88f01e94a4582055334c2b49e98e0c70643596a0ea5585f45596ac090d)
(br 90
(k 6 17 0x5f83994b24e16c9d89d91e59823d531dc4d49b08f27c2064d98e0d61ec2d90246426aad826c1950c69a520ee1d4a194b276074498d307a1242cc56903274409192441dd0d04d2062bcab)
(br 18
(k 6 14 0x27457a7a1f48c89b0ee23e574a488d2ca5685287a0a52b45cc7713640c9e9554e441c568923224e4871394541e45d)
(br 10
(k 7 21 0x4e8a51361fc5583303d8d6a283d2aa5d448883843c6b2b4a99030ad104bea2a14a25e8a8479562263f89b09d52c2b48710f10c4f08734c2b44e86d11a104439554241244e49d21a5f8698af13d296464258bf2ea6643693a24c1c8a509a4241b49113d5548685907a3a85d)
(k 8 28 0x15533e104ba95306649c3397310221a5284588194a9e85b09d20c14a5f8fe1f42943697521a4d40507d5142fd1509a04752cbd8c72a644c4d53928a27cad2320ba4d84a4a521a1cc7709d5242dc4e4a5102614aa84d1565141985d10e1ad3b11f3326445784ecad27c47c5b1991d42bd551074544f56514a0d25f852a1a1744ec4584ea3e52c3f85d1369c8438bf15e26c2e85b604464578f210234c1cc7f0f65548a90d1dc4f40c8791021c43f84e8fa23c4d9190921dd0315708634c4b86710e1e42e93b15e1e88a14a0f622c22ca52aa26c2a64ea769c84e8e60734e4790ad20426ca596531c1143ea2a0f22e8a584e966c083a92243493))))))
(br 148
(k 7 20 0x55c5983d1264d4579650aba1216c578931a94d43b03b50c2747d27a0bf0ec4d4629532968f94906b2bc4ad4725e26aa18931432ca9ea8a18a4d4a108493d23e9595f21e52ca50a52864645586b0425a89c88fa5e24cc0895a9652450d6d10e2349e9771a6c6811d570da2044f9a71422bc55d2f4cc4bc6993d10e2665f8a1a3e424d709c97e09b2fd492a6614b28871a52da5ecb29b34bd27)
(br 154
(k 8 25 0x4e5030ee24c2751f0831662484e95e0f44d89c93d4ec3e89d84928444cc89392c63c8b50771db22cbc85093655458c7913a2bcbb88f166166434bf1ab12c1844aa86382698358e0a8a4cc4789d44c2c6ad9262aa2f2a2a3e13624e959131265ed810b1850a3e3092f2f641d0305f5c124e34d674ec4ed3d0ec0ad28422c4e4c72945d57f14b524698c22bc4348d0a566440817e4ac3fac627c912fe18e3488fade2bcab8a52743e82750d17d2bc4099922622663895aae93889a7a29229444dbd17e1f47706129644c9ea76b98294c70a55bc3f85096a2064e87d33218e498d309b0ca59d4511347c19c458a116a3b8bd8b52fc44c24c9d434d7)
(br 147
(k 6 21 0x524458cc8950d618eaa9330fe266a48650ce45462895a8a3069da821564ec8485d13e4889d92b6245a8524c71e44549d17d2bc5250d)
(br 160
(k 7 24 0x5cc3b97f1164544689512f17e2dd490d651456ca48953066ac5a94b11e9d8958fe18e8c83f9a62deab89d1450772945594311a5785152b51c35686884b821cc4789c98e41c6997f24c314575452ea525531391194ecd71452765250315725651c89a7a04dae62fc5592b58c2854b27a40c23ca5a762fa5d51317551444c9e95e15e4a84a89d34d33)
(k 8 25 0x143040a1231c3f96d15e5152b11e41c4e41e4772fe8f85252b2e2cc8b9a06644209812f212f4e5631492fc6b89c92b2e2898979794341fcad84ec7717e31d1f0af27a5d43ca661574bd710308a527a9cb022264bc478ab1364f43389c98e2fc5b93315e27c248ca27a69859c610ae21c358bf15e30aa293d2265d4ae8c521a5c4a3a5627214b2845ba5614297b1212f44c2bd335e407c8485d27a1ac4394717e1e46989b0ea2bc5595d13e4885b82fc63166528ab18e27c579750c724c3a9712120eaaa8095390ca605452745248493b2054d03729c93aa28752e2524bd85d15e5943992f12a2ac478c727a8c915))))))
(br 64
(br 148
(br 101
(k 7 18 0x20cafa862841e95a31430895959334c88b315f23256c49c831ae14a848f20c54ac8c88d0c22749721e19a5141d455d5929450d351bd0841d45294214a6b84eb1a28a3284e8aa0cd6acc51352d54b10909d52c5a95608b2948493516a9081dc4e91921e54ca694b564558628d21f42945528a33533)
(k 8 21 0x135124628a53321854916a0fac884d8568c51062845ba922d4790a10ca47895862942668b0a422ca266359661662325a8732ba5fc465652422425090924c284628a509b484328b535c296a48931ae256cc81e4cd1ae4d4a0953296ce83caee0ad52c4b89b34c33234caf9872a6a4ab249c59d211495fc848ee13a2849995d242425071672c634cb29452fe2f62d4b28c513e56c4797f2ce41c484bb14a1263c8dd85520e704a150c27c4e8b516e438b3a5e0f234c770124a15142854d05f59f33549266424285470a1292a58c8a6a95aae15a1432b4699161e44e8c50b50aa508a29ae13a24c334a15b41e5770ad2b65bcd58bb2ae274a586996aa982aa120060ee9590914216ca50a6945284cc90910925c20c8d12614a4e88496e28aa49594bc2d5211214d51f))
(br 154
(k 8 30 0x195049c911a4528a18f21cc9d1496642b88f0524298f2b094b2cc1e44d0a547c1a4b70b60792947f0b324c16c390bd8925d8478ee09d09332c4d8f21a4559910ba23c4a91a0d22b252c4e8f26542953b28a00622c69879087584959430955f4911436641dd2f08b276898b9a0606a4991f2b45081d83c93a0399764a89d2941a52f142554ccb622762c23494b4841d45992b25e21c3f8150b61a4498bb16e484478950ee194508b21454bcb293b10e52c2e8c20bfa76b085d24e50c5f449d6109140c1e4770771fc19c3c8b61225da921595847d07931c0fe3c8bb154124611491642b232c2c86123e52c838f25f4931422562843b94a5a84e852c3b892069694ad11a488a58c25745657516f164d89b533231c9592f22648450b1210624c5b88f1662d452c7714b32c24513362594c492b14247d0d)
(br 160
(br 153
(k 7 21 0xbeab2524aa85905a16e309b122a1492962d446459244d88b7119664315452daba8898612922923b88998a454d899934c254898ad352184cc8ea2324694d018aea528348ba284292ba955093564a290d0ee978464ca8b52b22949503492a2743389333218a8c92213450ac60924accd)
(k 8 30 0x424294126b9a1211e4253b50caa8254a293b2aa52cae953425130a695b2ba31ca5a26d4828493acacc85088aa76c484257332c21a848ee332575610950cb27620ca513a09d50cc50ee1431a4659ae2765995512f124274b52de2c24ed152c656d4914319624c9d88717622c5920e1964eca597114b5743b8c731644ccc95b0ad42431c9328a8c8d315d0d619a5094521a2ccb28651491dc26830996276c49990ea12e21c4f88b2c21dc50d650aa1a4ad86111a19650ca5276244da8ba92a12aa294713b2ec21c5d8a10d6a487f13a84825549464524508772d4464b191328a28a6593b3152b0c72c22c24bd1328e24c6589dafe25e166bfae65bc31d5b14358c838d355c44d03))
(k 7 30 0x9785252b22609d47d0d06132c13697a4e292ab83091f4848184585cca9a1222c4e865534ac8c2a8a4ac838414eca50950aa5088495a159276a68ea2421a4c516a1590a5a76196b28848ee28481a92528c516a23c79159276c8842432d2114d2de5a4ab907082314b696528a58d3b1572765a52b2943588709a24c81ac219aae8a28cb206cc8b094918f484490cd6244ed55057cc5564568651421d45a8cd226124ae95528a34c9d9634cc8c915))))
(br 80
(br 82
(k 8 22 0x13558c868a290d4ac4794b15a44c2b84798e4f49089790d13652c4b86727a12f19cc70514b48e6a49415d45245d95e0939164a87521a2bc8f09510d4d46397544c31c3d09311e31ccd06713931cca97115e5e5211a44842924589531c20e25c9e98e4989e8a4a6ae88af18a3c85949a9214e4b8b3213d2542546916611a459560f620c4b8b511a244458af26a27214c174774344e457039a5ebc94b08b23c15ea6a420a6a1a9c9352ea5c51319a2c63c8b213621e0aa2448f1a449d0d10d0e61654113b061594c096927a5252b03b1665582a9210f412e1ccaf8ee5344356f0f62accd10d12f6142114d1e416c9583c9162ac5d98e21a31c1852b23e4e49e8cf92a4849d8468952ac29a30b0a11662ae6848668a18f21169587512b3145d81dc734bc2ecb50ab26c17c5049b31c50c90a0e0ee19a86866ada5dc9384bc7758c9a8ab242038908770bb4f4d716312f2bd330a18f219c4189b2cd29)
(br 46
(k 7 32 0x1dc9786715663c4d91327a484bb05d9454e4439734341e8438c21a626a5daf203b9764aad21ae498bea1210ea385904f4771cc4a9212265b81d4ab2445985599a0b44b81c8760bb504b4884a925c4d394d2ca1646b8732ea2444b88b23c3c8c50ae2d44acc7)
(k 8 34 0x8707d4bd6307d14b03ba9649c750a59ae9ea6a31458c931272dc1263a9635b418a3aa5e94858c58d291ae9c99950413a34a262c61a49102115d1a53b01f4b523e5349c8ea16eb28a213a31545036a6aa482a89798a2483486296e34eb28ad2428489c81d4870435291541c87d15aa58a2a5e5cc55a6a28248859aca1241650901dc731542493d13a2ccb705b89e1a81675bca188b1369a95727a41d392ca898a099128a2828492f55409e9760c4cc8ad15e1f42c8914d40952f1262dca09c9212554248aaa488990911e90823ea2a6a8a91a2562b48393d1ae1b49094d2924248193b226614ba9732aa25e8a9455a40490552421d44590f1a430989166398ab2f20e6b989312e1564893d4d41d9530ae0af4d48f18e27441c5921220e09d470d75a424c5116e2d49504991a6689e9210f652c6588b09f20e26c8189589722641c4d54d31c2b83493a2daa996921226a3685b92a2447507d52479)))
(k 8 26 0xda06d4e4ab1660711b41ac124bf0e65985985210e24c8b1762264f89a8398d2568358ad17ea392105fa6a3c91a0bf2ac5995359417e4e90d2568489c8ab25447c4990d0152ccb502acb55943908f17419c69879242668c506115615e349030af27c2ac8b0690a41c43f8751563283a85787b12e40c3385d13e21a458d21fc9e9211542823b8cd1561680ce458ab1a4570458458ca34aa60cb0821750d21e334b693d2ca2b4908b36640e420c930c221a32c818cd2564ed491412ec2bc570951c4ac8b20d20ced58978723983b86917e174818950e627c1488191620632d0f1411648f08f08f0e64f4288a5aca33467d4152423d210952ac89aea25e4ac8693b21e256292a2afa25e2fd5910d49c17e869612924ac4990f276c2865a4218a478498e62924ac9eaca25e1745352119d090238831964f4a48ab13c598a597e4e83a97521215927a2fc3f8570ea1ec3899926a5993a3c94a14550519))))
(br 92
(br 76
(k 8 29 0x12918108f9222142286907a6c424a3209451c948824b4c50722744b47117e4f44b53922609a23216a429a10da5c4d694d21a2fc1345f86b21a2d45686d47c9e88f93910a4fc878bf12c911714a41288d09c8e222955564134a108112212e508ba1425b8275650814a4a508f95b25a4e83909a554bc9910ee5249e8a11029a84888b0da1a45b9452325344084090a094228488ca23210247ca38855c48995527a4b4349033142d4a1184204c889d09d0ba3889142414247caa94960515)
(br 78
(k 8 28 0x86a669a91f27a554b288522a0e44d40d2959090fa23c2b88b1454f46992708b0c51a4872a650859a660c21c8790694bc5fa5210a52852d3540c4f95912d157136434968358d244c16895a3e40c1a48f9134d45684a435a8a2725ed592769e8a593d0dab084b425a525f842a12b884d1350544d4978570f2424a10c72064ecb09130e4710a12b226cad8bb2666c43389f2c2194a384d206488528c7114284898712b24241fc5908a25e21c309494341c85096e142598b08c610d284978bf0f26c4d086125a564b08da27c4884689a40c5108d24a59519)
(br 98
(k 8 26 0x2842144389711e47cb88929424092f0812952933212411621c9691f11e4084085f52b27243c96907266b18a50a54f4295272064eca1023e9da725292b25c7905088b23e4fc9689727a4e4938d74a4ac96e08b2851309f0e428e22c9e83f11e1f4318b32b21fc3b89ca061164f94a2ec368852aa90841c9691323e1a5391764344841e56522c478393722048190f1841fc2ed212c65248789f1a62e83c8a51440d34a4792264bc9089594322627d714242d4be8971590ce35c938f28c891)
(k 8 26 0x4844845c4408b728e23d2926a2b21c45b9154e420c63865534484205293021cc2e92d10a4648482b10e1acd70810ee1344a48511e165910a52d414a909661214d4910ab0874ac9747c4d89eac209c8d7292084250aa9a8850610b6a9a55d2121a08b4e42b68990f28e5249992b4b44f05089e534ac88534c47d63294268968720e228509047a42104c690210748515090a6a2048712b1a64d408d34c8786726c8f83921c11e4088b2ac47d21043a924f84ac90877234b28b19025848f96d1ae49c838512a65082848d13e9e8458279ae52821d1f2ca8489ea5a0414853303394a564d09572924b46c5330c2136439214bd290ab11614b28e3592d08e4345a8978964d8a191e0ee4f842a8a5349d93d24244d1905154d2120e48a91a4884848494a0e20da468855944083909a1a6ac891174bb))))
(br 132
(br 76
(k 7 22 0x12694869942464a49132765d4aa852c912b2093295290ea46412238b222b2198b71596845254d3023345085089a122aaa3e21452c296a49472aa4e85d2ea51466a821424a84189397f2de4aca99664f424c8f3021432cd2914112223c77071174a389511327c4ac17c9d2dc21aa089128e134428b71845949489b04ba8227caa8d712634cc08ee5098a12b15a334534a10ba8f9270ca50481)
(br 63
(k 6 18 0x2561d489886a724f4a50751cc4e48f0c5584315270a54843154108151c4f847cb32744d823ca513627c6995623e274ad)
(br 64
(k 7 26 0x1614aca394128a41c908d34a412f4a4be84d2ca51c8384f284908508ea0eaba93b06a554554ad10e5d8450ca1072eca513b25a2944691f25407525a274529452aa5cc4b84756c5992113e2dca115a8984e88f94ab88b284f91aac8cd)
(k 8 28 0x2744990d2e264490832a3e21423c6149ca1a5849392b2825bc5655b28e2823a83aa9a4f439867242106558790bf0b311e2c91321a4e94a13e2e80ea44c3b98a21c3c8855943692112a534598838e62b45b8434a551cb086b15631c2829789684351313e2545d1411415940486918e2784a9562b610947294505212ec2425d89a2b651c9d0952b6584368771a61ac958ad16e2ac638839431560aa5243993923e594b489110a1749091a52c47852a265d82ea8a2cc2caa0949274504504b087928a528422564844ab129e81dc792424345586109a2b41852f10e1ac638b314723e2b42c90f1ae41c26cd30ee49830a6292f4ac838875f4368334a5141575650a5514428978931661b414ad9a864686293a0751ac4e88718e2cc9f8d71265ba521a11cc9e831d3d504a396527e3142ca43ca694a478a6b120c25589d4eca1))))
(br 72
(k 7 24 0x4b2acc084e9471662fcbe9854cc938770b2194274b2933434275450ab2151912a4944640c55928a54d3d0931749a84697615624ca513314a4ac459651452ccbe88993a0932ccbf24a1412653927a1a45d8af0f25bcb095331424d15)
(k 8 27 0x4082ac4348147c1d442a52166a48652743b85112a2b4c88ac98a49cbe86285a2b2a69452724f43080517116609d2dcc513e2bc594b50b317e4bcab12a2da869b12b20d22acae8952f24f57512b31c2ca868815140ea2d46110e564ae8952b43143150d4e440c18549125410598932047d12918a27c8f99a27a47c4096f2b627a584c488f93d4d53b09218e3c9331332b647c8aaf214a14a9da9227a1d5270c0830ea1967604c595d27a56d0729247ca9aee32c358b728e9484099a2520b535c2952931249c4297522a9e85699a252cd9555b411e27c209550aa33499a6a0aa9c95308f1392ec249332951307908b10247c3b8754a41e4aa94724c5b93b226174c52842265d8b4a2a2b4528e2aa61c4b186549c9421c4668651562946b9632c251d4121a514b29590acae22dca2832a924e8a09021fc16e4ca521e48d))))))))
(br 105
(br 132
(k 8 24 0x112a69290429021e49e92a2024a4a4861242614aa93d08547cb88791ca56855aca095514a696526450447d131662fca509494a868294890d72ec908870d624c4a8e5039a7a1e4908951dc594729215844f48faaa1765354912923e2bcbf8872aa24ca48950955350d11f18b5353b04f565504b59630f64ecaa94d24229a8fa022021046b93b132504404952cc29a434a993d47ca4872a825857307f23e4849692f3065e4b08a527a898aa8a491f5d49783a8954f490855af2282be880b0a2c2a284494a23e1ad2907514a4a5474dca11290892824c88f8a099a8087d29a2945052308920c264b31232fc204a093d44c2950d5641cc558a1137254d1054c5091328e408a53221ec908fe4ec4496115e344b9)
(br 92
(k 8 38 0x4b84e9192b4af92d0b79632a64dd394942354721e4844855508d08f9165ac3d8b362caa95f03b8d699835a8e0ba96846aca0ee4ec6756447c350772bc43d4d2c43288c9022ac030a2c83d296ac9191a29c92b11223eb890f09a2723488fa8e2fc6b8831140a85d2fa08b1664cc6b84d13a22a9aa287f25a18440932394276568d117e1b44194729623e998ab08993b2c52b1472049e90d4d4102394692945348511f0aa08c3583d14a0d44294721a394408992840772c49ea7251c2c4d110635ca69195841655149f94726e9c89d21e57c9290d2ba5b4be9531064f44084851f56426a9c9425845f8d710a8a8224d12b24344596114a14a9091922aa4846981035a3e5895f2660359628fb1620c394bf10e2e24b4274551dc204598ab334294d70d7112a48ac89d58422ab089708147c610668e52048515e09d1dc588588d62ac9b90d28415eac8d748529)
(br 104
(k 7 23 0x1664689b8509121843a8c59260ee2d96b0fe17c418bf0d60fe44d2b09da2643858ac23984c8770be2845693326e1ecb09471262563a8832bc224514a12b2464a488512a21c49976242a588f82c4770734aca0895132668bb106a9846a1a27647c276a2a261325984ca322844188c8fa2d24d4419195644cd2d1415845055311321c869020358950da2d43088147c8a84851f4d4438a095e668a12762ecab)
(br 128
(k 8 29 0x1e413a13a9d8ee5884ec9d2548692110602bc6b09947cad0ba1f43a87b13e28a1d4419420aaba827a9b962aa84586a28a428e61591cc4f96a12e4a89d94109c92a578a0a6a5f43c88911f2644ed3f0af27c4ad5708928a4693a0a102a9122ae50a8a468b50a69429a9650f28681fcb111a5c44a84ea1a484cb9330734d56108f95a2046544c514ab2a61161664b85591a27c0e6588851f424c8f96a095a9255c8f921204950b11023c865093434cd03b8d609d4ac3995e394ac88b0be2ae408ab93f434668ab24220ca990e0cd13e9585889f2cc4e93330a4847293516a21c4c89594220d2917b19a4acbf0990f622c4988d0ca26e9e8b4849ab227ca993d1324e8ac84493aa485051327a3584c8ab46413544c810a643c39939095284448d22724384597e025a764c8f248427c458bf0ca4343494d5942749093513e2fc45a520a2a9a4a481334d7)
(k 7 26 0x2826b8770961543e95524a17c399232a65845089b95e0af2721026ba765e4949a30d72ccac9550d6465210a09ae95847c3488f95a4dc9094106e1ec8c890a7615a4983b95e1f4b112a35c328ab3344a48321a19a0731dc508598a515e15e3ba3e0eea08578d615e4e97f2aa15e9b859a765896110635d4509d19a1292bc5293b2c4870b12fc0a28ee3988115e284b88492c4428a526a5f42668ca821942851f21a898204909292ca6b93522a33549)))))
(br 137
(br 93
(br 98
(k 4 10 0x256365410a54b4aa8b2a4a18e9e94d09b46419521)
(br 140
(k 6 22 0x1acad8499b226c9e8b52c2224504c72f235c04ec65514b69b227a428b52b62549986b95e11d4105a1f456d4d2b24b4a921226626c9d0504812764687b25e5d44f95b2ae21c5a8d11622b44d89513a31d01)
(br 78
(k 4 13 0x9e83593b11a57c5789b2ae808ad2961d4918b1)
(br 108
(k 8 32 0x28a2bc3f93b316404a993d26e1b4439ae548308e6104b692d21223eac84690a1749286b8af2243e81f4ae8ee0511f48105108940422c8110e0ec4288096127a11c7735c8f8204808fab88408920ca9a835d012f247c2a4408a2214918690f64186b95a528a99613024e42057126a1b475056a6e2044483b0e64985498b25a47c3e8af1126884ccad08d2044996205155f4d48d014c7310935c418a0866a294b25a11a9b8848ea266b084110a0a556cc0a4a1ac4247d20415f1021d4208e6a093d2c411a224a50b21ac8096124a578399351b41452349e8af25a1f4848ad81f2d24dca991f2ca408891260d44287b1ccd1152508bc855c832848f87d31c3450d)
(k 7 21 0x28496824ac494211a07a1b4811acbc84926e4f49c82a86740426e9ca3e13725a9c8fa2f24057506748428a4489310e20c428952bcd10468d131c205410ee22c57952202528a084687708624cba83f16a23e106a09022722a8a28a52bc1a43b1421cd0125a2b43a9ae18e344204234af1264dc9194b2b25487526647cba8aca5a8685843ba024f45689e98e23e284a50a934509)))))
(br 89
(br 88
(k 6 19 0xd906d47c469330fe12e358e61ec1dc9f0fa2a44c895010c7322caa93a0ee4d84e8a526a47caa85909719a36452a724844c9721b22749312b3144e44d879242404a1)
(br 82
(k 6 21 0xa104125e1166395903e98e57c41a026c822a3e26c3647b26610211611663a0226c9d11a07f35c4e91f1021e44687b2a44f86c9724244049512d4842043289513e26c4d4792664844051f33426cbf0d912b504c5)
(k 8 30 0xac9a2214b0aca54c6b89f13a2565087b1161844989515246416331c928550fe2144e9b21a25087b0ee2fcaa89f05949d0b22843287709d1cc3d85d13e2b4810411913649925a4f44f55321a6b8955041393455913e1943f86112a2fc4587b2c24ac7d04ea66468365413344cd4d09703c87d23e4c85f1ae4288b13e24c1a9550fe02348c89932e54c97a8a1f44127a47cd712e5483448f8ad264a993b2c21fc458ea1326385512a0731aca10408398d6a08930be5ac3e92b23e55c9d13b1b23d84c89d2fc4345699a80863873266564a0a421ae234508772f22b49e94b10118507d13ab29b22549914d47c47d3b1012965f8d10852aa1e4689192424e43697927a47ccd42410428242893344234cd2964d49689d17e4d82748d13235c6c97214112b042a1a4e43792726d012643d92119a2e4c5)))
(br 73
(br 88
(k 6 19 0x2349a89d9a21549283eaa61354048109f284c384598a0e64b81ac8ca8a54caa89b0aa568a291f48ca580ec358e62c8808ad2fc40425c6b1162a48c95558408a569b20b22b49d)
(br 154
(k 7 21 0x6888d25e4343c89f079284b083f90226c3d89510d2d41b21ec4a9390cc1dd4b13e4ec5693a2823653704f93a9e8404d14842644684f09ea025085092f11a194d92426388f8569b2668202204772766b841896254568a110e4843d8cd1a25480d4869b24949b88315a2d44a86ba7a4cc8f87d0f2584aa880936484bf)
(k 8 28 0x7309917527e26e45a0226c9e8ca2023a83b1025542a9090548812346886ba8a56ccd065184344bf16a27a10a1b5450aa22c408bf13915b36491a1a27c3d9551522d5590d7284204a698a0ca2b44d86117e2849d04191a2024d98e2b29692504ca6e55cad8bf266274638c51b28c868ac215a09f4dcd71a220c4b55b13652c26e6bac214b11656cd72045f8baaa615a2645913725e4a9250812d4234a113b15b404c707701ac773645693d35c5793b1362549d15f0d935c35c6ca960d69d8b51362845ed3717e9984055b19a2043d89d2464b45a89f24a52d0d06ba022a44193713731c568bf246495551190d909f4644c92d204194bf21a4249e98aa08a6880aa631521)))
(k 7 24 0x9f1a219a54c10e4c8318ea0ea1d88b4344a8a54045152d0cd0f24844588925a4082054106b4649293314a224849392424dc5798a099314409212841ac285454f413715722cc50c55c4b106a494ac9352c22ce264d11024345088d106214848a52e4214205191721dc5788d26a32826e49d0110c132204a1224909590432e4689190c50e652d3d1192124853b0fa2023588511a638528b123214a8493a10d26680939085314bf))))
(br 93
(br 88
(k 6 19 0x56c1ad192a626e1f44992d102448448924844dd3926c6c89b94a14aa5839876015e9b8ee6c87f23224c908e691852a3e03ba56a2a521a24389d)
(br 149
(k 8 20 0x1a2276106688731492029a83446923252c871521ec4f863a123641cc6b87d4bc8115e08210d18e6c94246435ca90d94cc438424c72545048c9022124e8419092c64cc6c91f34435c998874d426c285094048d0d706315206722a6b8af2922b4d94bc4248316a2126285790e35e4d8b198e1ae8c901266948a286ca1291854cd91365844f5012ba2b4408628d90c62c62845d4bc4048707331c4049509f20231486881136274b194b2529986c88348ca5)
(k 8 29 0x2949a83ba8225e868ad2c221c08912aba93b06724c45840ab215e86852ac61cc21e564578ab4ccaf93a12a2941987b1365a84e95d0f6594ba953097aea5a419902509ae0b192a1ec5089995654c2187313a13c459ae11a3596529a2b56709b21d010548a0a5e1264a8b524a4b45089d21a12a9a84aa721ccd70d752c3ba6e081504294d93144bc7509d9012044194d27a47c57823e298234ec4188724e26c4f87329446a4213327a52c4992110e434578c55044a8832b61d51909b31c0b62c69b90f1064e48c93664c4dd530d61945590d29626ea691f15e688594968831b22852f2425fc9b89f4a44ec4388f95e918a08d914a48429a6bc8093647c62a7659d09)))
(br 89
(br 149
(br 132
(k 6 28 0xa0aca4a48689b0ea164cd1724b49c93d0b9584548a104a528c28d60d64e82824091f2521b4cd13a2848d28a554628a088f98e4c8132274d92a6a091f1722843c9852aa6b847ca506b264bf0c510a4a8d1)
(br 107
(k 7 29 0x2949a90d13e49cb98ee2528f8a10ba3349693b022d412944a4a10a14bc3587d0e62b4252339324b4868a0a7a14a428296a486f21e4cc328550961e46b24e4b49293b2da2841ac7521a4f45293a0794a5610992fc5143aa326c88f85f9b2335390294978670e640a5249c8695526a2149989aa3e4ec6692d27a4e44c9722528a895)
(k 8 31 0x5c8949b218a4d8b1a6a0fe4053d10158426d4b13d0a5584a9a4e2524682952f1b2a086389b2542e4264d9202548171264c526c8f8d92528c88c8315190735141f42894b26e1e4a510223422c990be266508364554a44d97225427535282404549621612e46c915202504d107913a344bf04f96214109a1aca28e62ac3c88b04612c2f87524e1f44b8ad045899ac694962085294613642c4c512947c4689502a8ee5b49b1414ec2e41d45c9b212e8f8ab14a254a4a721b21d4314793025244289546415f594a49a5316614939026049d91f09f2826c858aea4642c53921a2728a8205631b2628a492a08b20545404102528b126a55432840a4a0dc2f858a4e2764a95223e26a6c94521a0c45589c9722a44d885344cd)))
(k 8 30 0xb104586c8d627aad84ea3e5885d10a554418ac89f204558589325c8a911a2524644098e0f28494112a14a2e5210b12fc6889091511f2c43a9090ad1626c85298a2145c8588b91a24f8953342c62e49b93f15a284a0893214558b996715328a59c3298a4f4968a10fa4e53b23e2942044b8ab085294a089c8d66c84292a296344558fe0feba8a90b91624e8404a91a25f8468d1162162365150b22829a86ca7215a548408ca2ae59c58a52276908688b14642a452a1a21e5c86c88d24e25c55c9b0d952c204931672149d93e668132083214bf2ea5587314127466a020cd5045290252c9681ad014d42953904610a32810a521fc08a28a4e8ad0e6a090125a47c3f8a29b2335190851522d84092a0d64d466896a961944a87f27c2524e8790ea1f4404a512a126668ad23e4e41522b494a824c85523414a54a422828a81ac812e419a408792524849c93d15a594969360853644a89d0f24a4a135d33))
(k 8 21 0x1722b4508234cd212132a389a95b594d10d154c528bf47cb086c91f14a494ac8a120c90849a8239415e3351f22a584ad94124a485551191473449a96117f5050d0d119a254212688ea4d4565412c2142569214dc4043e91924619a298750e62b44189b0bf1164485298e19a35c3e89b2324c8364d710621c669020358cd62ca994714a4f423a825546b841a3e84827a6391f424a597122a48c998398d7364a108c9b23345f9152c25c82bd010cd3648a8b90aa424d106c8b923e4543447f0d12826692758c9e8468812824f4a391514c234b18688fe998688ea18e4e8348a108d295011391b24f480a761b291a6a0814242bd4114123e669011ca212638a586b8a09529788f99a4044d88f97e0fa418e507d25e63ac60b9335334a52b))))))))
(br 97
(k 1 0 0x0)
(br 132
(k 1 0 0x0)
(br 114
(br 109
(br 128
(br 107
(br 151
(br 153
(k 8 29 0xc529c63862847a7a524638992ac314d2a5a196b88cd0a92c45984b4a917a878665611c416346cc515e91854abe0b6aaa8d91a152a88be9412ea584a98c516633438a32232ac854a5225aa18548cb10f23c63a6a18e19a2a4a7166274628b10c72bc4fa3e18a4e451d351354648d92948411e8d88fa6a166878cd2424ec5552930431423c52a7250d450a9272584a495926a4a4919471020554d51952c3143149114d18a608890ea204638cd14a4a50d15123228e9a8b136e2a4434a789d156484ac91926a2b29c9453141224c87d28a31c528752324a51b0c51622a88d94e204a3)
(br 145
(k 5 16 0x11951c5fd6317d56c5f5352864b48f95527e2daa48cc8de55c58d591154dc46d31)
(br 160
(k 8 30 0x143119564b193b1434dc9894f14b35267ca789d32a4dc98969276b884ca0e2c24ed851314fcb695529a091455352720de5889da5a524509570b30cb1631cc26446818ccb464989662c425c4198a166464710b31ec479221320632a4c5142454408b11765185496d5c4464408cd16c58cc70388b311a52c912f6094249312ee4ecb896364c2921bccb0d252c5d87b11e5c4c9ad22329ca365141464651b29231ca1a521762721cc47965176524c50d22bc968711262cc248cd14a4a50d083939454b494916628c528b129e2655b12d0c52866391514f544949570a70f62945e8bb46c20ccd09332c17a28d6d2864a4b30a34dc28d3116928628c59937262ad89c8995151f)
(br 165
(k 6 16 0x1734649c9431194b4989452f62e686896a0e4d41668c896aa658ca293b0c54341d55909343c5b5430bd4546a48f90f2aa31c869454a431c8d91921e454a28c221e1128aa6ab594d)
(br 167
(br 83
(k 6 13 0x4e420d1b31e10652811ab196546c6311b4ec46ca308f146589591190b1315210974d419a549452424ec5285296350c9ca5211a28d0d)
(k 8 26 0x9917a514b29712622e28c85494a0de94a3657c83846cc515e2949486f25a8695111f56c4a52126a16215c6386f2423345d84f23e2f55311f23258c948a914618c8685b0ee55ca892623e5ccb291925257cbe896b262a46696311f545430cd2a24ec5488c91e5d4d599313a514ab9371564e42651b06f2421f49c95126a4a56314308f464b193915683890ab623658d0d09090d24c518bb27246d530a428c2643795633c2b84189e23c578932be5442ed4326a132ad846d73232294ad88f334548379633565ec8691b05e13c6788f146a986e2423149c91b097264545350a54641bccd1194a410662a1a2a4450bd29a2a46146f2e24848c9970574a44188d91923e18a9094509923438854a6a38a4f53954c4848fab6242a88e60c517a32c8688d2ac3b8cf19a23cd984c96219354cbb0a34dcab8a98c717628d7315e146a18a62a24e41bd1b252484ab89aa8a43461))
(k 6 23 0x46c31a8c97a4fcb49572aa17a6289ca3e2aebb9512be232a18a8a2a2ae4553b11941c5c50f11923e2328da52272a289e88a94eac8a18a9a324dc87a6a26aad89b9472aa5149c87d14a4a50d))))))
(br 145
(k 8 28 0x6390708c85b5190f29c95731c5645e94741c6786b1352a45993218e1664c8ea2ba5884c9021324e84d462932558a189c9329b82c4c10992ad3b1650c72f4aaa3617a528264bd018e34aba29459932274558554d49d937236308ae91f2329489488c862a365b45890f2a22325285f55d41c4893227246559242454aa83f9494d446c46c9915e57cad9212a25649fb2a2b6abac611b5e49d93f2864dca492925a4f54d11b14655c678a3a92554b394d2b62329b93b067a36a185198e18e5789f1534fc2e6a193b47c4e5590bba36378558bb08f2da54c558b694667867ab21624f85e98e18e8f88da76839295044e42f4a998e2345888fa82272cc88113a2ac505371222fe2c51b11b1f49d860a5215f40c638cba424655911b2324f4a088114a2accd4cc2f69b91b18a5046388114a4d4a987b2864f531)
(br 148
(br 134
(k 5 18 0x266d494d0b33348f8abaa6604b4921306608cf18e52cac84d99943c4087b)
(k 8 30 0x99822887887aa64c94328e1628f9310ae27c4654514529a9989994d5742646913515355cb2a76608a711650412ea1a4215d58c988a728254ca1824d4b32626c558a32e658c4fd5353ca385950f4ec53d210578c118e25cb98ab53c9e95d2b258cbf94714b2a51907b16658d6115f29e4eca39312ce5544d95729a5cca19214cccb03053357c3d95d2d65949f94b13262447caaa765045489093f19a58ca387b2b226cb093d2ce594a9941266a1a7203f84390f1f4ab8a1a76534a9097294bd0f211e388832662545189d1432ec2865db2a2cc63811e25c44b1247c9d8a32a44a875266608528a18c70c74b4bd32a5e45d8b298257454ca316631a538a7a6650519053099166a1933176294b108f047892548a332a2545985396232a608aa09958c60b520c16245d8cb16631c3399a0a932c60a6214a12d46499162a28464518a72aeb191f1ed1b))
(br 172
(k 6 24 0x10312115e9b8cb35252c32c8b3121822f45d8ab292275072a214648463a2a266588a108aa86ab899a769a88529a0a55ac4ed2129a56c99a1e14a4dca0890a0e9c89990226e4cca0a62242a390d)
(br 154
(k 8 28 0x21e27253cb294129a2c45e5455744884f87312228c58a0e2ba224a915f3040892655d336a98a98c7524282a988d0c15143487514a2a8998c11ac306639772de0a6a98cf8de13a3b8c1276162304658af16655d0f6251f1362722943293313a4ec3a8a9a1e9089990f23c9e887890a66b082984d94e1bc6390f18211a1d4348b12825e55d1168a8ae9332ac484305154dc58c54c7319f31c5d8a513328c47851b3611ed783a90662423d471394fc29e50d332a454d0f12e16654ca1a9611e18c4186394a14a518a98e668c305451432ed07065a665f4b389313e25c4598128e4b4b28af15333c598bb14713323c578b32f4ab0a194b27e304b191e13f2f5a915328c28c750a329c578bb0a1aa65294540c30450d5d29e9ba3211532d31)
(k 8 32 0x4e42ba4c8608cd2e25245d8cb10d1548d0ea29435ada169314838c1624b2a3e55c32d0f15223e41d7b1072049e860a622ac9b82a44485393214e264b108352c458692e21d44093126e8f85d88b33c19ea093d0ee5c4a6af618a2c4970a73342eca51732ac5a4558a732c2a46589e099996548b11bc19662a1e0c52c45487527a284999828d81329ca1a40ca99572c243c2b93d262284b48892922a48388126ea8899865a3e2049b88fa0eaf88f94912225c4e88b112264498cd11b4e425c272b9a3e55cc511b1bc47ccb28a4f49889c98227c5795f50c43c9b09991b2c52101028db2a102519a9196244578839624e466a828a850d1f2724b48a829d4303888725a2493912e29ca9071152528b10852ac2a5330491024c8678973151b11b43c578a198225a504305154dcbd))))))
(br 102
(br 148
(br 88
(k 7 21 0x11f16e25e12f45c5589994e2ae8da9e22eac8398532b22bc3f9631af29c9996e5148f11f0832dd730b74ac9b88d9661dc1129983f8770652bd1726e504968a71664d8a0857a2e9180d24196e1cc86845d4f152564a292323c4d89326e1dc8b04596e0f22d95f0e611c328b326648cc485b93a2048b86d1121dc4995a26646c2dd1f26e2cd0f)
(k 8 30 0x2b46953cac82b489514b092d0c6232599650a51663f8a193e23218cab0af2a64bc3f94e236304568674a5464598f21764e94114320445c958608af53c9d88724615a8d94d0ba15a4f93108f33c32c409560af2ae6591f2942b46589f2823051908c93d29ab192d23e62cc096629ca914303f8d28f83e86b1524648f8af0fe17c3286f32c1bc9706f0791ac8b0971d4254c10c127c15214c99a9e62c869311434f4398ad2ce1d491887a3e564a28a7a324784a8a908f95a4f4a29590b658c2b51b13e2ac658d225c458a50811442c85487d1e447d2310a4ac3a90d2324181335e4a691f0bea793b2c65489713e2143a92b1062e88f8c12cc5396e2ca0b29872464ccad2c65145589d204a084296e8b85ba1a1522dc7926e29c4f8752324e4448af1663049b))
(br 62
(k 6 24 0x2a410245ca91565140584121a454b729229e8d89b0ca1dc46d6108f91b2a4b091e0692a47b0b324428840ab24641a885)
(br 88
(k 8 26 0xa908f12f1bc578bb14211eb288912f20d1f2c2047a5e4dc6f15633d1b27615a276378ee29e2823048d8de869590b745453d0f056a3ead81bd3326c25eb99312b2304569664ac12d06547d4d2722248a91e2ccb995f27621a3d87726e26c9584795a5645594e1574ec8d9371262844487f15e1dc5389b04ec812b23c95a4583ba8e2664bc818ab2e62728688f88f96e6087b03c893304818a71122a49b09b2725ccb39151564bc3891f2b44c52304d96e9582d93923e4ac3290d1126548a94d28227453d5950c4e44e5652e621e5488946d170a111b0a74553b2b251c46d4f24643d07)
(br 68
(k 5 19 0x1821826251726e54cac88b2869c9072e243c8c860a360e2568690a92048a90d)
(br 58
(k 4 9 0x2321e44e42347910a41c2c92d27a2054d)
(br 82
(k 7 21 0x1522ac3b86596e1332ca6591e1968d8ad0a924416e5490215a2a47945cc492d054a2e55c4193708b47c1e5451229d84091b12286823c2bca945d0f0a91361665ba4606595e2b45b82c9025351756423c489610c21dc4d8ad0469428d94e0504b34bc914644e4548c70fe4acac90f2324bd07)
(k 8 32 0x578cb08ba9e4787116d0e21e43b95f2a254cac95b4e4a18a7a6e2764188f8710ee2bc8b1226145989b1174ac2628ba8e15f4e54520e057a2e55ca195323665823d1b2564dd2f13326c23cc511622e46c812a20ab5a44f96e174488b30b49022ccb0a2a11f12f23c4a8832dc23caf1364dc4ccc50cb24445c7f166548c4a1aa0827622a4cccb50458d5d2a4b68b98a688fae64ac4e91512626c6387712a2ec814c42c862922282a487110a292508ad11f3048389d96f43ca285ba7a2769690d18411e5482e6a0937206548912345083293d46c4d90715a305230650a923c458b726e2ac2842a54928a2445b91546c4e45598911e45c5b915594535710091643c847ab241ca71151528c80af4e43891b166304cb2a248c9890f22a468911162dc309710ba4643c90715a1bc51)))))))
(br 87
(br 152
(k 8 24 0xc129222c38855c81a2e574a09332f226aa185599e23ea28678b215a5bc4882cab2a6860a1a5a43891a08f95253c5688b0c145d5728a29c998348ad2b258c9a95f13a4bc4b94550ca690d0a29484a44f982284c708bade5148792912924238850a1a0d25692323e4dc4bcb314e142564c70a12ec5194a19e294ac89d0bb242434c493328463a7206d1171bc518ab15d2722a5332ce22ead94b09b43c818751332064791513b26e8f899a4612926c9090d1561d48f96d4ac23d2f30423ca128222c2dc48d392522ac9799e29cb1)
(br 157
(br 78
(k 6 18 0x43c28cb991a57ca092f08d2244bc3b9470d658448a6629445c4cc558e6548c4a5226a4ac949366583489950c1526594d2b421a4a41cd1723e4549099626cab943246254378a32dc4f8b1)
(k 8 24 0x8a8b5a5e21ea696129e29a9093322e2525351f16e23e5d897956252484ab9332c245c4da7229a17c8196728647c90a8a13916e9590322e4dc2ed2f26624435a1a09f56421a4ca5215cbb92f22a4848f84c9520d23882722650d2b22a491a9a4689490d286554a894522e5dc9088d0ee3e84d90304ca728f91522e0d65585192926e3b89f4d42862444998925248cb5a3e28cab86916e13245c9b15623e2c88f8ea0774a47106a58843c9b87753c55561115264bd1392e25849a921252999820ca17a9090d29c2949a84c86b4a458d7711a28c5385716125e4484a48922e58499a4216e4ccab0ab2448a85286091a50d0d11521e43475046a1aa082b2958a0a728696b2ae4842ad352844d48a834a1e2529793929a55ca191f2a4cb))
(br 145
(k 1 0 0x0)
(br 162
(br 139
(k 7 22 0x1431bd14c52d330219392945685305626cc192110e658658c613231eb18a212216e6589715a2245089b27429a9991a14a234cf0ad24c272a795b28632e99843a3e282c293d0a126c3f84ca32254274912c20cf2344d9652b5030ad08d40c358932822dcbb06388950cc193319b0c61cccb2829485b8479765881a54321a63c469751434e4439612324849e88fa5e5644352b09932c47c7311f53423c7714356c53456d8f4ccc1)
(k 8 32 0xa08378b58a5a6657c498a312e112818630a28c88d30655c57c9d0992849b8b315b11f2643489725660cc10cb48432d2f0992ad350cb92f2e68f94b5c42850d14326627cbc89989ca56cd94b3025948192d2d6244a095d53425c9792b2ba40ca0ab214a4341f4c116e504bb08f9825888c88c93222c8199e256484458aea6640d4715d266594439712be53429a9591a51c588c10b5a5ea595b43c23257d9b14e4e44f91f09913ea188ca661331ec8f91223e978bb28223e58853c8948529))
(br 139
(k 8 31 0x4b91f1362b4aca8603eaf82a89e85525e2a45ed354a4b296f02958450c9711f2b44e84ba1aa5863a4218e4bc4a4cb31e594c18771bc4a49597729a5955d0529961dc4796314b26d5705e45f52cc789d10e1fcab94133e11a5394d30a75c5d92b2421dc4d8cf1961bc5309b14e19e51c9311a2746594d24255c978772deb98499561322866388f159224488751422963189c93a0634d494963272ae8a5a1a5342f5211561326788691a11e5d8af9621985587717632c9594d0fe256b19211cc2e66595718225c559632422c44796e27a87831839ae64f55b09791e51ccf87331a59456865ade5349e897a725743f91f0cb2722b45889127503)
(k 8 24 0x17d0ae4842ca63a3e17a32c5391f4cc5888d1435bc32cab0c14dc2740735f51f2861bc50d0d14e52cc717633c122909962a431c8fa3210d31c690b2a8631cab9390e62b247d4b19e23265863a561bc2950d62c3044c91a14e2749996219611e869192ac485374bc09931c6596f47c52d1926e2c54114b12f4642828f84ca5a55c2d625c868faa5853496957264330c722c1c44b98125629c5491913d52c890992c42d68f97633c55c9b50c2a4958e629625e8cac629a296b29570ae8788ca6e1194bca085b9625184c8bd21e2424e454a5e2b48ca6694823d1914147c679370cb27503))))))
(br 152
(br 82
(k 8 29 0x4680811f4bb20c9c894a1a22c2053d08b1ac1584f12326c4ac731291845396e12e558538a192b2e657c4a51f14e8b95a23e5490f0a11fc0fa5b93a2061525d9462822dc5594b0e62a44992d26e1843e8a323c2a445c909632a626cac9690971f4a089d0e6282ba96e242bc83894208443c5d08129c2dd390ee116568a332c32c508a72cc2a415a399592725b8b34cc22c27903152154388b30cb184589220c20630e2b7943204518408e623e5d8910fe5441a41155934247ca7947242434a889f2a66245392f4e412245d794d4c7)
(k 8 25 0x2ae22ea683496e2acc113e2549990d0fe2746788b1521162764ac4ba2e524568a911e4d445d0319748c304ab13a29a18a45a6e27248d332c429e2a41bcb155c4794b1574cc24c9da8622c4e8a34a4252999352cc53862a8214212e348c52ea40c3b8932041522b5571432824cc5390d11e29a6293512930450a2e4b4285211292ac819152ea1d49c9961822ac4d93310227c2c96915233c40c40c49a2e47ca483b9430a312e2064791f296a789f30423ea79521462ad1b0cf22c32660a665889a9590b227445ca12d211a5488b32c234611170f23147d09d93530614c1c88711a57d4f26632c2e91522e1644f8ab29c4ccb30b10c522e0fa659521449a88d04f9528f86294e5648689d1420469965593d0d22c8628cb1ec4d4659661022e87150491149102304388952d21645684e840a1e9491b272638bb))
(br 157
(br 79
(k 6 29 0x1322343b8891065844b8852a627455a0e4e4304ae90f13a4e5231462b448cb70c543450d290b71f49092f23e0a9504bb0a929c18a4d91f09b1f49509aa2a48ca989d24247c5192f1564889b8a521c30533)
(br 77
(k 8 26 0x9b855a0e25a879290948fa434a29210b743c5184c9620faaa9170909454e4ab94221aa18a795d20e43c548a31421ac9712122e41c918a7a1e2b837a666089094e0b14dc162bc881ab286858ad21829a8348ae2be1a47317922a8389d0972ac45ca90348ab2c45bd4513a9c83789d1222ac2fb1205d2c4810ab28a2b6609074fc4dc518992f4c514f1231564dc4dd1520e43cbd2b44340e6b5957126878a312e2d64584ca9a21c5384352126a2745591a4e44f4a290d45c5bc9aa2a21a4554312d22a838bba66658a29332461391965ad6f0e252c8188b10a2742494d2ae454528ab29213caf9334349b92920ea081325b88b434948aba724d43990712225641d0f0b12a4455231374844ac4ca9e21a8b8839560e6244528ee0911a4ad14125a2868a94f24210c8b8731715849c8b72f4498498c515a21e9591710d484434a30a94544550732ccf)
(k 8 23 0x1020948fa418871c443495a721423c842ac21ccb717b41c284bd1232a448c49a1e25e4485d85f08923643c9093533cb594611248812ea295721e28cb70ea4d4348951262243189113a0cc5393222e0d25b8711564dcb590712e12e4c8a712228cad08511725e29cad102244948a31323b853a660ad12e468679521525e9330ee544438559334d4485290a795a8782ac5ea3683846cad29c4e88788718c29ca88a947c868a09172d210c5151f0734cc20e359521065147d14158ca183eaae0828688788718c43c45a4210e5388d94528218c1b93315629c869425b9961760cf2dd4f2c224c4482ec7341c2b5371522445189d0b74ac1d93314e17cb1)))
(br 88
(k 5 18 0x8f11614f20c3992b23e5b8930ce27c3d85f26e26c275071462cc998a7)
(br 99
(k 7 26 0x2725844d581464ab8a121a14e90865a1e21c244931651268b847a8e46c33cab0a70f64dc9a83d99647c6313e0c61424d8555046d45687341c4e4a31354bca884e5432661324995725a3f8308c094222c1cd2f2662721ec9593310e8f90f1395ccab8a325a204b71731352b49c9792be5045394314b1295ccb186615a9b8a312f2ac8bade2364a418ca728245cbb)
(k 8 32 0x1eca120e5d87f12e51c9997125228c408910465170be4dcb59072725d91b0661848194726a15c184930891cc6588f9432444d8b2894902244ac90f15627c8b0774cc5188f2b42dc3990323e1dc8389f2a616e9a88f13625c6594713a4cc5189a9221fd7509125e2ed610839761765b89f0b74bc2f85d8e623c4b90f12922c5bd511361166788ba6a1fc518909224cd4d05d0895847d0b71021765589d1461769489120e464465610baa081849115a59817d1b0b733c4892f2a255c5085ba3e43c2dd0d03064b9332dccb45c0612dc732b423ea993d2ae56c559472964dc8b94326611c4e85f12a1dc508891261ec8b20616e4d8659461fc99))))))))
(br 140
(br 96
(br 94
(br 107
(k 8 23 0xc712f4a48d8928f62d446cb309e24a4290713520e1529992723412e5a8c715e4dc9393915a4cd530635742d54312f51c32c839251668e87307f0572a44489907e54c2f92f0991664b8598d60971f48f05992e15d6d0b312e4882a89123a23c398ea31c14c4d92606b08d5b4532b50b05712e2a231c948859523f84d92647c9f88591e1362686f15ea08568b315e31d2306d1452b43b91f2422245786f2ec26c23d1d1221343a847a160d6568a992647c2c29b95e1522b4bb09b48c2d51b40c2a42826392924243c938fa244298928822b440c9795d246ac82cc7d42d15)
(br 131
(k 6 22 0xfe38a518b713f2ac978498a91a12c24e4489461dc658b198326c1f55b09ab1651d0353c2ac2249b1ac4f5410a31451f51f051a4a63a3a0de5681f4c48cb13631ca0a3a1e48f96a2bebc83faba1364c943)
(k 8 33 0x26c40caf27e54c858ad27229611d584b590b4cc4396f27e484475392b223a1034945a4b0a964e42a9650935154f09b32c90856c9b4cc5849145c8f0b508f2bcaf92128e2b6998ee0b22e64d93321628ca993f2722b465a560a79610a61c4a095b16a17d1d40c9497d18e54ca290b15a4ac56c15681a9e42c658859464849b1931dcbc88e09b42c9f8479965e46b1251255142393f266598a2a460a91365bd1d133296224409232521dcbc89a574be9212a21d43595f2c65649c93f4dc2bd1f015c9316514c8187b45c45c38a3e51c9992325654c358b326ea181020fa9495915a2654b2fa5746589128211ea193d45c9f9394bc8a82bd432b653c3b93915a21c5d8959562dc599252a622e659151154bc8f93749c4d49784a42bd3723c4d95b31628c494b30b3514b7a3a244494cb2565e48f95343c21d1b)))
(br 142
(br 46
(k 8 24 0xe60e6598d70b34cc8698723e2bc818858958a5887a1654d2926a21e9b92710232ca0a9e40c4f843d8312b2e6126c19414a410b2a43d8a6658b28fa15e8185796e99832cad963544a998f2de4d4a493710f664a2887302dc84c4ce975292a5969266544a298326a49c489b9256504b55844ac5993f0a7a1a2dc9195e5585a84b9ae2cc8685ba9e2ac9591f1229785581b54109f2ac5bd23126c18c1a3e26a28aa79472461029b82a51f21aa089f27a438504a312a2a4c396b27a27c5107d0552ac4d8a08c61442693d1124881cca310a2d4638b913e1ca0e1962bc4cc670a30944a4a909f144279491291dc3e88720e20e13d1f16120e25d0309126655886a56d38a790709328a31c578955041c87534e1ed3901f52b52c8593f27a4c49980ee57a1aad84353332c4bc5904d9966283397f216b385796e1968f865a064e517)
(br 58
(k 8 35 0x5c858533272c187f26259cad887106664c096f2a65948787b2524dc4282e45ed6134e4bcb79535cc2b9372721ec3b96616621e27c5d87b21444a9221e3e84f91a13e4889523e2666585992e24a0b6b09072de08740c7d16b272a98818cb42c24459b4e4ac3d93715343c42d2928c60c4385b12513c1f56313e4bc91848a6e56c5992b0fe5585596e20e12e565031264ac24cac9962dc24cc19a73025ac939370ee1ec65897146598818cb093244ab2d416e4bd6d0f6244439230e62ac9391f10332c4a52509e4e49595e1962bcb192733e5ec4b90f0fe314b387d266196489830f62c69585796a25641855a7225423cb713347d17)
(k 8 25 0x43c2a2519962828682f87210e2d8628621522685191224a558928ee24441c7d12b15627c3790b24c5784493945c29e45c5518e5d41486b2628f8558a32d20e430898a1a495030299561568ba661762ac858af23e27e2ac494cb21c27e47a0624a95831a6624a8b9316343128b95924a978b59170ab292979371894e435931302156d0aca30632a2a2c19413321aed390d12754c4f54b21627e918a7a8e24eb0855a660a095625d252668b85da628188ba5625694821a43c5590a1dd4f0fa2344b87b1ae2545198116a4fc4fd070368a316a9289ea0e4cc3da0627c930b99262666b9074bc43d3714113e60c8ba3e1221ac40c3998a4c42ad0d1512546b83310d12e518518c711e8f85f0b543c23c4a4d72a445d2f32c81)))
(br 148
(br 58
(k 7 23 0x1dcaf1661152cc9889f11215cb909650c45c8f12b262cf88a88b9253021eca9ac641866a6e1663989b87b2364389292f26a4f4c49652baa488a92522e5944f90a2ca2a687a9e17229e21c5a9262244a89717628d0b049a2e0f68792521665843c4c96a28c125490fa2bc669310e615c5d88f17225e42d1513e6b84ca4e29e45d1f)
(k 8 26 0x85830e6baca998a1a2e1ae868a18aa0bb35d450d721c28c5b10b2d45947d16528a0baa089f3062829e90d16a5c8a18ae9ae4c432d0d27a53c1ec7d4bc28a85a362b235d1504f9152b41546522e2d43ea4a2365148ba3e19693813c499535645d8b71561542e8612820872e49288f91e31c87a9e2b23789f12e2546590a10f4bc2ba3e84bd4f2e52b0d7194174cb10f16354c9a995286604a79c52bc4349a9251964386b93617211545086aca495830462a2a0823c9315e4d450499aca514418cb0fe8b88793e16a28c8691f0e65741194113e0c25148f9432bc5489510a3d8208b79435143e86d13e2360fea08a7a560dec18d2a1a52c6b86528a5c8498b68585790d11732c35a4e12b2ba28d5912621c3b90d11e21e599792821744a9371968a88b8a894f27a4949b98127e48c8d9495041fd151ae49cac849c7f54c2e68692f4ccb48c1824a568789391527c43d1f14151426c368f60b95cd0b33499))
(br 154
(br 58
(k 7 24 0x3287311f2063354f16e1370e62cc4392127250caf8ab2b6b584e54f40caf02ac891f4551030cd42d3306520642cc49072d42d65bc5a93221c2895f1262ac5d8b746c206a7a6203e94f13e0ec2b97d272584bb9930e6519631568193316a1ae40d0b133144625151034c55d05da6e2bc8591b2ee2ad250659562862ac908cd2bd17)
(k 8 22 0x9f0ad1dc31c478892bc40c930635e453ccb0720c722468461494525452662064cc8a95629e514b795b25632d170cd1430b7514af21e8f85791513323e604319590e21dcd719645c510ab0fa2cc489330de28c46d1f22e2dcc502f83e90e57cd729e3141c897a2e2ad651432c643c8a90307713e43c8a84ccab1fc32d1f07a1563086287d2dc50c8a95e1b42ac8d8970fe59ca191f0e45b53d07b047aba4689f0ba4499a0c2286a28ca06599a53c8b9371665592207332c5786d05e21c4f84950321e9b89107328c5a8838cd0c2a285a8ee2ba8f88790b20623d1b030a1e599ae21e33423d031660e66b9152160d6548b5236498ae99f20e32c45d4710e46c4890b22a6393222e2bc53d030b7206236c995326e51541117334b38b395643d31))
(br 152
(k 5 13 0x9211a8689595660cc096719a2062a432cab16a21c579a919a4f497a2e2dc4bd1f)
(br 160
(br 76
(k 8 23 0x4545e48aa4e1728b8938b32bc4988b8c52665245f55d3340c266a0647c3144992527a6b82e459cb32564cc9bab235c47d3f11e206668d60fe4dc45c6112745465553236206668ac9263158104386d3350d0c0a0e246b2ada09ca068b9632de5ac314b7939434a99372364fca8a9e26615347c3e9632da5e49389b2564dc3593f1665d4928d748c32d612365aca8a8a0930fe2ccc097216ea783f96a2a45189713e4fc8188f1962a2494ae89b04a2d4818244b317c4f88f0fe0fa548c527a6b85bcb5172a285c8932062d8b294545d0b)
(k 8 23 0xac8ac94f27e2cca49810d724a52459a5e49abe48c2d82ec4994920e434929ae2d5830a321a3b84999a2b21022d45d8a327e6b843aee4e466a0610e27aa7a3e2ca41c868b2a5eb682e51f24a335450234a957c4789512e2444d8b508d21c519961762a45b89f23e32a43a4e20e10748d272b64ac5988199a24cb694f21a514ab04098a24a4797927216e23cbc92125e16c4a8b512e2ed4314332c214c721a2fa6694523e8b88b899a8a28cbf94325e2cc43891a6e35ca9897a1a5acaf))
(k 8 22 0x838a18599374bc6b93324a42835d2f1662d49988f0f24fcc09491361b4931151ec4bccb12f16632c4d9330f635ca79372bc1666b94f2a625e9989f1364550f0558cb18a156a488915e4dd2f33424a9e891a665449f95328e24ca196129e45493a0611224d451252a622e21ccb18e24ea79370a941c48d4914535c2a5032341728187f2da16b2e4328c51124284dccb0f21693f0b923c2e4910929724fc4b95d0e62a4519260b940ccd0b306521465a2a1152e45a8cb2ba638c5a7a16a2e5451652068b89593322e224488b526e25c518c728a23c498cb16d0b)))))))
(br 92
(br 142
(br 152
(k 4 13 0x12f29640c969892b25d4b08af32a2d4a090f)
(br 131
(k 8 21 0x10648d9f04962443c9b92f2a649c81ac20ea5b8819460a72948505e91638851d8d161314ba9390c25454110b1bc2e28191f0de524498ab14119c4896a0e218428a4a0c718a6349ea824b4b28d20914fc9794728a08b4b47d26e0a29c84bc7f0e22a44994517629ebd86692230896b2a29e5e9231451392f541048a9e504858de25a584978a311248c539451564dc47d41292314498912d413e5da4a0ea594448c51a5730cd10325a2942a5510fa308651ae27a545410872d45185183f1c453c388a313661c5a941126488184d751c5840fc872ca628ba33e4945e9030a8a069e85e92217a878cca8217a40c5186732aa28628a31742f42f56131c28c4996a0ea0c71f4bb18a1bc5a8a88ba9684288b16a1c4a08a0b128f8458b8a3e2965d9611515cc22449b0623e308c1aca0c213c9b8ea176428b709f31c4d88194e1ae558915d481)
(k 8 31 0xa70a78d71514fc2787d0de1368b89f25e43c419021469b92b042902b98691612bc26c5396e2a22bcb30bd08135c510041215510ce4bc44945204bd13e62887a920871362c28b9371062cc850ce2d42150f1032ac24c710a22a4a2869185250a76448f845c45d7123e664baa964fc9195326e51ca495104cca71362ac638d733a5e82f551524ad866a8a0bd4cc4394908335d030bd2e25f4a58c70bd4a4a39494fc2e25ea4613e978b89232bc2965e8b0a068b829cbd4dd2510304da0624a87902216a39bb0bd2062ec9197161ca991f28c35d6d17332648c9f8b32a651cac9492ea5446bb22478aca1a0b8a4a35c6291740c5b8213220a463945053a2eb0881a8e206c490d1174bd390c29752065f440d270bd514918a2ab620651a4a15142d290d74ac9b8a296605254b26e2ac9389f16a1c45b8a3166514dcb426345ea4ab091f18a0ba868a5504624ce97510a1028795116a1c491)))
(br 148
(br 141
(k 6 22 0x17a14e85843c538598e24bcb297a166c78bb2921443085e98e4ac42c5eac2a792708518e8a80c249ac653c8799a1028f847d534b4204539432924ac5991f51445531)
(br 151
(k 7 26 0x5e850d153425c44dd2527aac9022d45190d16617a3886112b2b245c5b8852665949e95e2cace8a893336254cc88a5ae26f4d093d3262c28ba9e0aca16b29172ba4349e9252ec12b43d5d3222dc9288510b2ec584a79915648b90d5cc22ab999a19a24aa889f27e28c8a866952a085e94f4b45054905e93243527038ae28f83e8a729e4f43356122e4345045d16e47d31)
(k 8 35 0xbd0568b73625f4a2a9ea18a745c998cd1465642044f4a5852c8b2464ccb187f0f235cc98a32de266549025e89990f362428cd1432caac8408a227a9f8204b2b023092d29285850d594540bd1330d710c8131aa785e8ee4dcbd93f0a2524309950bd2b50b12531c494bb30a08550d5916524a8a853d655f450ccd05da4a335452ba4b45791f54459c5442dd6553cb98b2ab251c5951719a4fc2caaca2a2bcae92d584594a491f25a2bc8793e15e45d2713f25a2bc8f97129e584919370e214e93aa629210b515672e24cca996f0654264cd604a885d3622d45197d494a28b309935c494bd58c614a2ad65844946b9520c76053d14a2a2b295d0bd49c8fa820712966248a98e29e5da1a0ad2bd31)))
(br 94
(br 133
(k 8 31 0x9993728254c8d96b5c45985ec6051b28c50d9f1026442cca39495a4545a5296674a98a4a664ad4f13363428c5c53d2dc53d6111b2ee2b4c795f0f26049e9232924dd6513d0b6488a08a0a7ac48504afa4a282b2afa29eb6892a2a24a968a59372a64549192d41c29ca18c7039abe518b7123282a5907514504be80e6a7b029e93317169424d6d22e286968b1a2a51491a422825149592d246b7822ea794925664d2525a54ca59152da58ca2a1e2869f824cc729e2442d82b44496b29e6b8a51cc5b87f0a71ae5496f22a28d2f)
(k 8 26 0x408408a94bc4c8a30a9102ac96512f13220a8222a3c8548625b49c86388a8fe52424a8a8b3144b696509a15e818a30ea4e5812d20575591666751550c62d2518f5fc564ad8b35ac2b89294115a22c4c9ae18eb09392daa883489ca825454507f13624cc68b308b31cb48a31c4998aea9e2a22360992cc454579ae978a35043c94f25a5148193314122c9104789113654c504a70e25849c88b3024dc8f99d059a5e6b9494549e93329e5b4969454844849789096316ea78a089794114a5a4b094548543141286b3890b4a1364cc5b9230bc53c818a721c514918931dc504978874ac9c8b082694f504710890e24e42252127a568979222ca8fa2e25e4fc519390e215ca088b23640c909331232069292d5c418e1fc488928e22a29586b90262490a5e122a388b8d25148f89b12f2dc28d0723653d0f))
(br 160
(br 76
(k 7 22 0x9387656511547d2f1435d4434a79175cc53ca527e18ab5945052a2e53c4552f24e9c8a7a3628a928b58458852861c493a3e838a18c51ac47cb29230fe124d70615242ca4f4612a21654e51731a5645991524c494b29492d624c8d9430c741d810c723e24ca79812922bca28d714546c4bd0d24452cc98a316e4ac50d5120e4f463495a1a2ca918aca6633435d250cd24a8a94527e858494d714a5949992721a47c4883091e1468d93920e45d03)
(k 8 27 0x29d0731223c8f88f86bae222cbd933242604a51665140d757c5a88b2a252a1a1592151513611559456d072ac2caa897327e5848a93130226655853c815c4a291b18a51846c9321c4cd830c712f294b708f92f2e24f43593316a2dc31c6289b10e59c9e9530a258c559025b4a28cd262ba8a2b121ae8d9b148c24253cd08c222c869454e431a1bd6510e2acb69312de574c093f24e4849c9450ee1a45d9b131224c66a2e22e92818447cbb24a59c98a4629c4896b14f23e494bb98f46c35d43126146af9391362ac8b8cd40c57949))
(br 144
(k 1 1 0x1a1)
(br 52
(k 5 18 0xa525e1028389894329649ca296333218ec08872d68b838a164ac6291559428925)
(br 152
(k 3 5 0x1171ae40c96923)
(br 139
(k 4 10 0x17118114a1e424c9110eac90319a2c25d8af)
(br 184
(k 7 24 0x5454f16a4cc9690308386ba5a18a92816c5454b2452f0915f452892a464cab20ad24a574a19815441e8c50b6294819232ea18aa489795e584548790ea28841d2f2ec4bc818ae0a5a5e489032ba51cc083d2462bc4499a06135c5d)
(k 8 26 0x5cc4088392f06550b54452c52d2f26628c9110b2b442cb70c72952d0c552412697afe2a2d089794919a228a192f54c990628cd265031512bc40c48892902918918a50814b4939a10e253c1b43894f0b6a0e60ca7826442a5e60d9d2ea21c519ae0851c4bb06393256835d070d61f49388f21a454388ad1765148f8a1a0624c810712dc4bcc554414915e9791f096ab21c4c72064c9810992142046108394a5682952d2664bdc509925e5b881aea1075752364453d1b272b289589692303352d6449191504a2141c8ad0da5f4915644bd4f15968442d250e24e58914517418e528c52866248a8b32c62d499925083aca35c29448a664fc2954f10e52441c9f9331592e6979495ac2e8838c21c431c5291e286568ac96e25a8d92542c42c4cafa25e87851a062bd61))))))))))
(br 144
(k 1 0 0x0)
(br 76
(br 107
(br 133
(br 101
(k 8 21 0xc086687f31c2045397a0a525cb508d9521365a8931122143d8bd1940ca478931cc0caa993730210246c5397a4d46395a18a0f25684716a0f45e8622a22349a88514a1fc4499531246c5e8a22a28685e8b518e3882b55116a0fe638730d2335290978a2a364894325224c3296618e2cc538a895a5b43499519a2443288f18a308a889121e10a244598c729418e87a6a29e288529124944d4cd039102ac8750289224349690f28a494c50b298e244629631856107113d0d61d4499222a64b8c516a26e05aac90218f2449489ba1e4cc3f8821224783f98e1844ccb09352525385a8122b22526393518a46c8799a2c643ca88812a6ba8ac947435710a52522f451d4514546c9298111e31c5385990a16a629330c733411e638fe1cc63cb28baaa24949a85ab02334a91332c6a489992540d41)
(k 8 25 0xbd19e17a29c5484b8d62866798b15153cac88513e12229cc50bd2d431d2312920d2f03898e26c930cf40c584a084929e50ccd09494e40c9a85ea821dc4187310a1d4ac8cf0c097a54828a9210a3081695a1c452c6907d24c6692d4942da25c8694f10a5dc49a5e50cb308b18a12f29c594cf21e2144596d0a71443b98d0972b452cc70a70e429c4890f31425c890e25e84bd4113540cb504b97a2144192916a29c63a5a29e17a4896615a66a3607f2365e86b1121cc5486108f33c3a85498a5444f95915933507))
(br 148
(k 7 21 0x10f14f12f5c4cb294204a314b60431cc1a360d21025297a49467941099a8243ccd0811f45846692f2b45945bd2f35a144a99411522b4678cd5444f8c08b2851544b093527a524968af24a3343489f5641965656119a938204cb51491943)
(br 145
(k 5 15 0x12207123c63a0e1365a8830c527c46c48a9218e4291f0c528c24a5fc4897a2d4af15615e668b3)
(k 8 27 0x4349692510623c5e8a915a15a878af19a31c498cf03a8bd2364e56521a21a1c8e221e1d466afa31e128838a20cf5648692514ec6855817a1a43cc5099a1a594a1a822ba2f4890178a9ad620c49a0e5cc9291b2824cd3d099ac62822d4838ad594668c213d43c319511512946354124a53ca1a6e159434a093927e4949e8732a25982bd2f13732c5191b20e2d42665698e2ca41cbd14e1071c45e9121a12d47510726650d3d0678bd5845106150432c8387d2b220ca189f08a1443b8bd2c61848f8a731443c41d4917a32c498a714643843892a6e14f4dcd488d1531d4498af2d629c678cd13e28c438b195a0de838a5106488929330da2342f56323627c5189995a2d4710a096a22a062c220e549910da2942c66296a1225683a88a16a438bd0a22829e88194121e2f5a10879226386291224832c97922598bc92d2ad35))))
(br 102
(br 160
(k 8 29 0x55a2a16b4a49b943236aeac65dcb6959434b397928a17518486894a868b8978b6a2e8f831d155449c834894a2e5489e9792a2294938e210d4bc23ca198e488b19796e445ca29372364e58104348ab1eb99832862149b97910e16ca993324e514c098a2c64548d9454d42c68a9432b291824d15246614be93d2ba5dc9591f2da53c9393325ea482f8a296e1ac419372ce1f458cc50a70b43148689126e21c6906394e3b94f0b72a44fa1617928628a1ac8f2bd03)
(br 85
(k 6 22 0xa985483928e4acb393313631c9108a49c3e88aaa20c29484944bc912a28a88a84222aa39390695dd630cb15e5ccce96704251c9494a2f22bc8d09127c4a42a29499626c628b72364e50d0469968b84d5611044a523)
(k 8 27 0x510fa50c4988909129c50d2f092584a487520626c5242dc6387112e33c5b1360d6498389330721fc3a8892b253ca289b28629c639960e68191f4d4644b8a2e0a715a4cc8b9792061f49e8754d48f89107132c3488d2a24782893e0b08e614e32c912b48b95111a1f48f9520b095a2441c8894d442865aa240c8f94a1252862c211a8a9392564b4710878e2b691f2b29a81c50f2948b9d128a08f2de31d6329e49ca288d22e1a42091f0b44d57d09227caf08189128a2dd3529247ca8a4619625aa18c48b0a164ac8d9670d24bc4554327a4b4610c75149391723e94850c5ba1640ca48cf1262243a8692fa1ecc486125e2bc0c29484a95e0a425e9494a07e8586b2e625ca394520641d612364e4389174340a923d6111b0fa234b892222c678970e62a24d84893e11ea389796e48c8b927091434c5)))
(br 147
(k 8 26 0x9b2f428aa78692665bc5599614e5bcaf86f0fe58c559221cc3ea2e4b45995313e16612262c9294f1121fc5e8c50a74a42c64ba86658ac8d2286a087d4bc0ea48a2a2b22f48703f92f2f52300f259a5e27c559224a44d9252722b45b86152419648aa217a48c4d95312331441a0e2b22ca979291522b49c8b7302544928bc92f5049b865a2a48caf23e1251963d86911a27c9c88ba8247c3890d26e54ca8907236818659431362d49994514a56ca792b08328629620c1a847045314b786b0a66592d2061162d8918e614f40cab45c4a5370b51232f4a49612a232c96a0e12f32c9b91b20e4e44386929240c4d8c5434cf)
(k 8 32 0x246638ad1032045a8b303932c50d610911968790d0b305b996409411262f425c9107d48c32c8391b16e4cc919b716f4b4ae93d0e450465a061442445b8b0996c8a16102448968b799629c3f8c71434fcaf8930a2236b390f23e5fd290999430d6658490ab2442ca50ccb2ee5f44496f0d26849f9351842894145c31c8f8bd16e32d3904298e1435145156132ca988f90e2cc9b859c206a2a828ba7218e32c398e228632d0d0cf2a45850f13d2e29284dcc725a28ca98a91664e499a5e4541a4a087d19e24c518b32665143d89f2a6454ac8a0a1a948504a289145cbc939112454bd14148caf01430c24088f20621d0b0e657c5585121a504ba93d18e4cc8f93721e5297f1435844dd070244a52066595951cbe9255142952325ea88c5))))
(br 142
(br 131
(k 7 17 0x6f05123ca31412d2628114439025a9370659563080ca6295621c7f03199687829cc50ab2d43e88d24423e409530825b8a596120626e9f90f2de6c4a98448a3214ce84287d2445852d2725e823cbb26e10f26c6b844ac224c3f95316e2823e97a11e2445a8d747c2dccb0a21cc710ab21e244cd08f0a52ac858690914dc2d52d1412f45842489116a49c879511c4cf)
(br 156
(k 6 19 0xcb24e4945394b2b648c5b92f08b961117294cb06926c5389f25e0451444d99e3345b98f2c648d332de47c59937)
(br 152
(k 6 33 0x53c0a78e263c9b95b2c6c69652f25645292d18ab0ae21bce29b127e4d4818692825d4468a71562fe4b5171334accb1175bca98bb)
(br 72
(k 6 20 0x6284cca98d61cc288b0b1e58c1172149e9026288d0ab16443d3723e2c22acb325e658a30631c40de6594116a22cb391f1361f4b78af26e43cbd10e2162d48b8691361f4469752562accf)
(k 8 28 0xa88e251c544814a4249490948812b687887aa251c205172b22e25289b97a28e9a94958465ca4893166d2894a7a1475842dc21e4097a2c238a6621ec09270cf10f5a4bc92b4fc1744695e4d42053d1710cf43c288cb3622d4598af4dca4a4a08b97a928969355842dcb512556c8f8b31264ad8b01c55110294840871494de85109219a1962045314a5c4c594910e2ec52c998a70ca24c5d9272564b4af584610871332b627d0f1ae47c628bb2562dca3129040a6621c9b9492e22ec9a9275857d0a89254a49992715e266b091f5045448b899a4aba923067a664fd532de16a2e2998510fe55855847a665044cca793f19e11e8b840b1a4942042c2495794cc62956116c58b0ad226654c9388327e45c4b8e2658bb0812d432c528872465191f2de81851d6104799618a598bd2daa5824c4ba964fd1714e53c8f96f1254dc959230b754c4cd751612ad2f)))))
(br 94
(k 8 24 0x23cac89b0969410e29a89315629491091634928a7102136245230559ae9789a88d89142cb68c527a564528b71569989b92f15649c5950b16e204ac96a08132c5ba2e24e1568b95e23649c99a5224e5644d41bc9395323ea09222dc569390d72e29285b95e29d150605250e2584296dea52594469391332b44cd5935c5656d09145d691460912e22e6458b51374cc46d5335c1026bb422368394722e8780e2505952ca58422c5a9226049496d07d49454c9bab22a6918858cb2b2818ab35c9c84594a28c5b82451549d51)
(br 82
(k 7 31 0x2523261225788945c388b321665859a361fc5184a42c2948e226ca395927a5d4a195328242c5851732c3d8b30389ae9689306347c40cab0fe21c4f96a22e4287d02d50335cbb033ca09292724ac998af45c8d87d2a658c4392316647c51a62214858bb2dc32c99a4e13519624c4b4ab2d49b88f16e8384590f27a16eba855a2e67442d2d27241ccd)
(k 8 35 0x6b821e6ba5211b4a48aa625f4b095105690223c8d95328e40c8b84108a90f28e9894b292684b59612a26a4bb9632b22d446b3a5d49c8855941264088311e859961965584a5312ccb682891715e488578fa26a4384699a02bd3132c5188314e2cc4391b21627cb09514a4b70d70d25d840a4e31435c4d4214539530e25844792249485a2a1f44d8872464cc8188a95e4f432c3f9313142c265a2e1ae5a86c51519a47c8b96526658442a520cd10e4e59f1532348d90b1172ca42c8f96f634b08851174ccb70cb0cb35c9c9b131a4d45ba0e1025d84689a8730e25d87d16a1745b8b318a42c9489b28d41))))))))
(br 144
(br 96
(br 139
(k 7 22 0x62849a6a20c8d90b24e2e415b26cb1ae65a45d873047ac62ecb724e0e685865b0e0a132d7d4742e54109ea4e998469452362e4a0aaa29a9185e945276204a0883172a184e4ab1432b6b097928a46cb114314531c3985594511e2b29393113b2629c94f0cb5844e56926c49cb908f42c8da4a046a626394547c26ca18af28a49c919332c656529)
(br 90
(k 8 20 0x4dc8693f2a648c9585ba5e32c4bcaf282162a18bd0b72045251f09b08685826cc741c5588e865943204568408ea11235c4096223a5084d94314215ca98ab26e5e83490d2cc4ac86926216434448ab11d26c910b312950c4495e1262849a8bd09a5550709d937474a09351122ac57d0709a282bc89a95e554591451534dc4ec8156446c34a624b89490d102102859071565c8246838831664cca6a3a3125e858a1a2049d826d490654bcb094d26a514a08bd27a94894a3e56527)
(br 146
(k 7 31 0x9d8c52e44387d10a2dc598a115625c4d93915e53ca29511712f258947256292a689da4e1d42e455ab22b22150f13715949c5996927247c478d729e584a69450f25e89ca6624e83893a6a21e8d8a088d8d22340f26b87d51435c5914522449d352e62e50b)
(br 154
(k 5 18 0x26e58423a12e3e8a3ad6544dc95754c9184b936839432162822b53d0c74c40fa83a362bc8a933)
(br 167
(br 94
(k 5 17 0x1591075b44ad0b2be2a657c238bb2763788ea8250c9e88daaa5349983e8e6286938af10f47c35d39)
(k 8 25 0x2ae9590f04d8d29e8aba6e2369888110b32c23d1f14316e54424a5e2844dc9584ad2f2be5152928215ea188ea36102628a092b30643cafa1610d474511f410a54c398bb2e68e92f23e50431444a9a5b42dc4d9620faa18a6a7a2868da7621e2168d9292be4dc8f92f286216a68ab1623a80fa4485d8928e89b0892bc43d5304f1a41bc732aa57ca39410b15e4a192f10d42c4291a11a26ca0887a5606943c7d12b2be4ed1b2aa50cbc8b490f2ae5544ed43143654a69730ea46d2913b4f45348e9960de2345da3ec986594d2869386295108d0f22250b0ea11c54d9308910b504348b08ea2369b8fa172af94303b922588a0a4e4f4aaa0e065b0649cca8ad13635c5ca0e2c4498af11d5c4ab92b14142caf9312864ec94887a9aac89785ca522848e858a365643a93d4e414c8589cae65e4b08afa522d23e9511935544352717352447d432562a29893727a56533))
(k 8 31 0xd723e6a5370d74346589d936284a48af0234af1f45b8a112256c8f92b0851424acb91a44ed77163286aa8579572f21dc6a4d72565885ca364f460d07094a764bc65a4e276a689388116285858c81276b48349274e45344696923642c6b95127a2e56d0525271294ec4bcb113b13649d6d16d24e858489272341b4b695715e3ea1a4f5331272524ec4b8a111a2c421a46a72a2855c859152862469ba822bc9d9295641a4434930c1a0e49c7d1664e40dec98b34cc0868fa4e47f5fc5253f1124bccb1390ab4acb6aae10d2a23eab62669e829246939504a109f1330b495a7612b4ccaf0d74544f44f50715e4ed2304d8cb0a13149ca8246cd28a0a4e9ba3a1664ac750525231074744dd431374ec5990b1074ac9991f10746d4109b91f20e21ca888a9070e65349b07d2cc42d1b504499ae0a6448390f25e864d1d2be9890f))))))
(br 92
(br 94
(br 131
(k 7 19 0x629464bc3088ea7226cc09272862e685a9e1164997d246126314a195f1622be4d93715623a2ad930931bc9383092728e55ca495b33e2945197f0611fca1a4618a2c48f8a12be50d3914d4bc35c97a2aa084582f94623c9b95f0fe47c4d86314f27a28d4332608547451a2a19f564338932865053924e5384589b28a10a519391ae49d25)
(k 8 30 0x11f09b1268b94728a29ca4829e285410934bc9d8431625b414ea096e8b8a691547c2d9451aea1853a4e25e2b63149ea822c4318979ae28263891292b1897a1e5c44f497a5227655c9c9290732b5370d727aa988b858a868d823d1524e26c9e91b12253cb311f4cc50c45d4148c43c6292727216e8b93347417d4557714e54ca091d23653d2b0ad17d494b0971115564a995527a4b4a6862a9e5b45cd1d07d46c47c4d90f2da5dc8e91b22c4dd2314f5149994614e2862dc5047f1421cc4948f26652423cad03fb021c44799b28e2c45087716d4f059a9e45d0f0a731c5553f17947447450d4f4ac35c1ccc75144f48792564c50c4f54f2da58ca2856b2628463abe244136a188f3264ac53d0f28a28a969462c68a85ba4e12545493a5e0fab789592748d0b))
(br 107
(k 8 23 0x58a5e0e211f24a869432821f4968a110e6292328c28c8512f09f0c623d432465c4a695323a2848111f1fc8788f88f21e21a9796d0de1fc919712528d8a18d22725288795a11e2c457c9e94a4944f8529252b4495430874ac11e8d9251d4494a113d4750b10d49c50423e409462745a83f0d227222caf8918fa2d44bc49a9a49c8f94a151294a989123e274a48a11261a43090b21c2d449c7d27c4746f05098a5249696d2be27c4787514a558ad0ab0de58885858d2f13e589832361fc558c549507)
(br 99
(k 8 26 0x4ed2513b514968838ba554810ea1c4b09492722829e84ec754344a499a5625e2144785d2e24345798b2728f8ad10746c87822a24d255048fa2e5b44bc1434f48fa824b4ad93b0ea565171465dcd296d2a22b68385715a54c87a9e08b90a2d48fa8227ca48af2da43cac93b2724354d26229a434a085ba2e4bc9b85daa22363b886a1621e958b515122e5385cc4ea8224c3895716a22c4d91b031a8285a0e07345c83883ab242c5395a528838a489f504a393116a26c9991715e4ec4cc8392d25653c8b93125e5b820d0729c55c5d8b522e2444993b14e8d883a7211b41c978874dd1d)
(br 135
(k 4 7 0x13b08512d41d1d25e48c8b8b5)
(br 98
(k 8 32 0xa48a9ae6041c75272b09421464294e08355c8b08b10296841c8f2864fc2e8711464bc2d92b26252423a458910b64b4c0a1a49c1fcb72c420e968fa25a16e4bc5187d474aca6620e564b5049d5942d2505d91e4942688545c45c4c4a347c1465a9172869185b81dcc9aae8e87d13a2844f9370ab891a5a4295f286174b196d16a5144f86d1222743e86741c4747108552425a1c45b9165891f14f3269781f48528c18445c8526e10a8f8b314641c28473292928ab83ba16ba8518bb23a228204979374948eab223a9c847d0749d4107327249c5d93712b21450d1710e14626e4ad4f4749f82c4b747c28c9f4ec292474a09271dc494ce9592729d89d0621344ec5651d21515)
(k 8 25 0x12727615e4ed4314148c50d291072b42b51712f20e4549191e2b65cc559532464b4a688b0de27c9e9490d62cc8a93b15e4c49b93914e45d1d0a31730ee2b49695f15f04720d072464fc23d170c65885193e0725388727a2cc2ae5254f2be21c349172464fcb089f25a2cca2a5210e2c44e89314e9583489f15a5283ba4e10e24e3b89f14e18d1d42c4a42bea28284504b131eb89472922e6d99451251a456819a0e2e23a8470a311e2b44290629424d2953c5052d1734bd0b23e4ed1b))))))
(br 80
(br 131
(br 107
(k 7 23 0x26a05a1848f0caa4a50c518812d25647b0691bc388910fa2146385587d2942948b0bb216568929961161764792514358c9597315646c4993d14142c495492f42a6858ad1462749a96a2ea5cc428bd2c25a43a93d0e624c388938f25442c8a7a722726285d8bd2c4518a496a8e81a85291e2143887915a91811e9a8ab1761cc588b523a1562d4cb0ea2954f2c620c498558fa28c474850f648c89)
(k 8 23 0x5d88749c504cf13931c294ad18a1d453c5296219e9182b5270de1f49110b24e0ad2942983912e4dc3e86389246c1a8711469a97a24e30249d350a518a488939632f4388855ac2b29189351c4d49cae25a4312a0a92292224b503e9962a2428295410fa1a4b71161e431c3c94e25c5aca79410d25d82ac8524e5841a8a52442943e8ea09254c4e4a312249c4e5231265e85d9620a75644088b162144448493142f45886f1264ac91862486a925a4588c512ea08ada724d85283c97a1a4288b117614a3e8e20711e48688929231cba96a8e8658a711d31c5d87115a2dc2982249c94e2b45b8691841ec3e8711d44746f0a52d46785a98a10a4e54113a17658a5e16320d25))
(br 133
(k 7 22 0x14504299645d1d2aa0924488f0d2162b491b26a5e4312448854f40d29e824996282868b152449d2f0b750c49cad0791c42749a9611629281f4a092d2c2494bd35a0e45287513d14f225350b21e406a5eae211b5851d17921419e9596d25a62c4d9552de53ca98b3112474b08792922b452ab217646c418590fe5a44f89b11b33c11e5d8a6314538892662d4b11351c4d7)
(k 8 23 0x3913a11a1e44e892116348b126625e14e0de588a52dc45a722d42dc4d94326249c5898a27227297ad216223c458b523a5d85791227251c3e92f2e216e5297d2be50c58a3609d9961ec42a825443c8752625c44488f4942dc26cb10aa634a88c524a32c409271c426c928af2e650c4d4cb2fa10a25d41159514282aca4e1626284d97a24a4c53d14312532c4988514a448b985e5412c2a186053b4d449c872de4f452a72065a6252a3618a24c15eb98b74f456d6328a5649798347427a6591b2824bca1a6614150c5f49a8ad2bc20d312668fa2e09599e589532924cc5a8a709326e8e94723e16a8d87d09d95e658bb03ea3a9788e92210e2888128c26a4f54348c4c44d4528f20bc8b118a2cd4f46c4595747491892a5e2d44bc6b9370a52a24dccb21a11a4588ba4aac853c8e9962d48692b25e494b89122f22dc2f44924a308468bd11b2c491a9222e494234af2150f)))
(br 107
(k 8 30 0x10b43421a96818a9793913686a9251c9f9372864cc9a923262478a310b24a1ec488a62928a818a92a1a9d8859262665784cd0d47c42c4e4a34744ccb305152523cbd085a5e46d0f0314a34348596a07b33c3985e95616a5d96114d2242ec5aae6176a7833d571c433c5da5a2c655c5e8ab4944f8958ac97942c930b52722b2a09253144d4628912a68f85d93528d0701c50b10b24c2ecb34941e4378812da5e8a5122216454551464ccad11512e244598b515e24c939351562249490b08923ca7)
(k 8 26 0x9119e504389312668e91717622e5688ea5249445c474a71561fc9c8ad11b22c4e93313609b48ca19532562cc9790f22a1768b96b2666781dccf18a2d88ba4aab828248867a368e8b314e2748a9432722b4928bb266a484b4a098a4e45287313133c929460bb41c519432621845388d98a4944d96a05b1311dc148591124a4a8a1a50c3886122a1a426d171762d53b09f90610f26c4a52d0b20fc43cad0ca2769285f2fe614b089d85b4ac8399e29c598c52dc10726c9499e474998b507e2945391718a16d270b527649c8b90f22a5245253147c22e9893324a23c3b92310d4dc8e92b06f22a0a49192d28c2dd0f16a29caf0af0f628a5693b1462cc9308910723c308b527650c4e4928a195a42c2ac6293541c4793622a578b30af47c4951712b46cbd)))))
(br 96
(br 134
(br 148
(br 88
(br 102
(k 7 21 0x4987f22e4bca997b09323c23d1f2561325254309b49c5241484111ea88998ca85d2643785b224136a1a6e03a2f650d252cc50cab95324e1dc478b36245241dc991128a823c6b93729654c4b92b1e43f819092194a884d81aaf65447724e20c5b8af2829883c8531322250b)
(k 8 24 0x11714329e1dc3f857a4e1cc9591f1a42255103f92b55ca495329a4cca589f25e11526d7b14f43c1a44b94d2fe4bc9294f2a69b82bc9b54426c7303f93693a62057a863295323c1dc3883c926264b304f8d24cc5788f0af0da54c7f2560da2084d8e625424cb306949ca891f0b40f61e4499364dc26c2bd4f0af1a57b13e47ca988f1062cc49c7f474133544598e22044f89714605257c4b9391123f8248da0248e2a888906749cb50b795e654b588926c4cc939370024bcb594d30e13cc492b2a64e48f8f213916a4d8d230a0daa8a4a24e4c9ae0af26c4186d02f264a98a30e61fc408b30b62548f96e0ab89912a499ae49d0b))
(br 52
(k 8 27 0x172a187318e51c35c5302097229e578b50d64c85ca62095a9e8590e1943d88108f10233e4c8b52dc54c9992b2ac1664acb716a1fc9ca3a0a64f8a18c72162ac8906311f2565b8d71129d841943196594d493949c29227d272e62cc8f88711e20c95865a963b89d90b13e4cc1415f5b52aa64cce90b0fa104b28971124ed4313335c595271812663d84cd5716a1f4b2a3a15e1ec4289332c1b48115f24e4e4ab0a7a86286aba562ae29e959272662bd31098963256aba1e10615ea18430e619c8b8992dc2f6879370e665cb187f2661321ed4313727c2bd2b06b2dc4744291512e5743f95f42c27cd74949b)
(br 64
(k 7 22 0xcd1fc1fcb915706f0b957c8b8fe1f429e50cb90be4796f09243c6593b26c10a9b93e1ec4b84f9762541369d96e24a16e4ca3e10b2e43b92735c4cc6589b25e55ca188f10e11e5d90f22a25c1f48a9ae5182789711f49c8589915612e5189396e50cb5)
(k 8 28 0x9b11249a661c45d82249b1f44e4970f207d2cd0b0f645c214b709b49c1365788716e1245d87b2541392e485a9e25ca3093a6e4f80b9534b794b27232ca793b36a25c36895545a92c228c5b8544af0f612a4d88312e27c9b91f36a28cc28e20c224949504282a88a689992b504879370ce1412bc7d12b6249b1376a45359511247c9784985786687d2c2a093622429e578831963f94d12ea1821c3f822a86b2897106c5897a4e29e49d53049c9b50c8f93e2861fca30cd0fe27c4187912a47c7b09b42c1144287d12e5983292b12f53c5996e4c81dc1147f32a2e44487910e20c328670652cc990ae4bc2bc8f09925c2649512b1ec2882a93e14f2cd0b1271c41fc2e84d0f21942891532a4ec2b8630aa1c4a3176604d704cd512540d65796e4dc979174c4754b5))))
(br 160
(br 76
(k 8 26 0x14307f15f11726c6109b1ac18466a862cd971652dc494478cd2c44ac928972964e4b68871064bc514418531450a29999a54c5998a2065183786291e494af9ae12650d510309722ae46c2cd5d19623c53d030dca8a16053334839612168a84d8928cd17c494a88de0de6b97f26e1f44ac92a160be26c8583ea863345b89ca6e5c85b8d612545c9c87d20657850d174cc53c8b8fe1960fe524818470be42c358b718e24ca19722cc5888d10b0b9314d70b711a578578da1f42bc6514541d2f14312526ca890b0fe8a8314b906d3344d9372662bc2bc8d2a2454488650fa478c611f2dc47c7f12628c4bcb313e23c9282065aa16234998b313e25e8f8658928ee5187f1261223155135c28a9594f2964e49993620e8a89d91526e46c9288f2da2346b8fa07f2ac4cc9b12f12a1ac9f12e35c26cb106b2dc1148f3356b)
(br 90
(k 5 17 0x4a6b4d89992ba5a4c6857c5c949286349790b22ac598a312e629512aa2542bc349252ba5884d)
(br 92
(k 7 30 0x11ead9370ce57c175071220fe42c5314d50c40c5f204378c509b4eca48628b193b08124aa788326cbf96f21497855c812dc2441e8e2256244511ae31c5d91f04993635c3b94d2861066289da2a4e49796529247c13b2046f41c9f1330d21445b88f2de27cb309b0d2244b695e07f1743794618a50842c9325e45caf943156156478a10ee1fc7d)
(k 8 30 0x2a84d14216f16627c338850e6628af35a15ebc8bc9ae2768a943062a3a1fc55c850ca50c4d92f266a48bc8c51b4454628e23488a8c524411a8e8a22da5148a9510522dac8961286144a48651144749d91531a2486b89b15e1bcda9513025948a92a18a2c88e84753323623432ada136369811615140e434aae28ca182ca9242c5584a84d2442344913b5e4928afa2e11b0d29c89b624b115105789b1a4858550af35c4cc7117618c8d14623a4a8512c212a2c84d8d70b2136bc96211a248379222e89291b23a1644948e91b29e2ac4996223a634a12669881ec8e8972ba5b4229453521c88f0320a44389f0920de488ab0c22844290b3342840deb28650aa42c66862a665e46b9251a42298d0bb2541a4592a2b4823a30892a1640ca18b712228c148bb3625742696926655cc68595249589da2a45ca88fa0ab31481))))
(br 133
(k 1 0 0x0)
(br 156
(k 8 26 0xc0a762ba17651457a9a6051f2622668d86919a45492866a8610349499936125266b88452a2a389da4e15e2bea688319631450ca594d1964d9271425f5171172e466c624b69612a25154f1252ac10662a2e11a288839032a652cad8d71664dc3d8ba29a6b45794f0635f44782c4d715e28c4f8ab1571624780d069114314b913b58428ada1363c8499a1112d98628f62dcc29174cc0c69994d22e1fd2747447447d7312e4c4be9b331224cb18aba062a28391b2560c68b94512b132514aa96908a52c9b9315b43155d1175e44747f14f54c45d471250b353c3f8bb2f25b9272be45487)
(k 7 23 0xd724c40c5ec9b14b2dc9985b93b1ae6049b94b2e21bd1b1575b4136b793322e46cb50c099912e254469173146109bae24eca78611261f4a39b52ea9285c93b54419c2d5252ae58a3a50c49443c8d9032968e92714f2de978391024cca89175340baa892f26e57c939431641243c87729e32853cb922e4ec5cd4d4acb083c89289da2e54c5796229eb08b522a49c2c87d1725a579)))))
(br 138
(br 135
(k 7 32 0x2c4b392330a5ac978919ae2dc56435d4b42c8b9554a4c486bafa2040cd48d255c4468bd1312a25ac4c9594fcb282ccb397232caa94b3122b25793113f35cc38c711a2f52b26a5dca995b1314dcb68989374ec56d1d12b4f48f907)
(br 160
(br 131
(k 7 18 0x6391b15654c4089f27a47c9f83e86f2fe2363f89aa7e27c1f452c8710227d1f11f2e51d24a23a4e56319926458d37062a3e4749295515f26c28cd72b224abe8c49534fd3b09d972264478ab26a1a45897117a4dd2f04a8de4748f8564c50e22ac97a7626c9b9220b91564893d2962dc5d8bd11f50d27)
(br 158
(k 8 26 0x408b791f2e4653222364bc939170fe63c4ecaf11e152658b315935c32d7f5f435c214b966454454ae21964dc6b9992e26a4668b326247dc50ac9272e21c4650f45c44d06f39645c215a9474102cc84c8c55e55f08708f35c9386107f24e1549b9362444c8b32f42bc4d88f2c255c264b31274bc2691f06135c6688f8ab2362cccc86bac25c465a3a17a51827cb9236264c71612361e88fa62c48398309022649385517a60426e9392216c518c717424e3491d0bd092488850c5194668b9246495490911172a4bc82aab24c41e8cd4d40495245989f3022ec4799947495)
(br 77
(k 7 31 0x55c2623f8b116e2bd291561729c97d18e2f4659ab0e652c9f9032762aeb7a2e28c50cbf92919f2bd230cba466b891a9215659851850c6294611a4fa76276638988be2d6ad9610a35fc58c8f27e4e455c5bc2792515e9d8b92fe4e466a469b8264a4a6e584911170a1a629b8992d64e53514b2c22f69b9234742b25c83fa52124b290317a32cb793f26a2448e8a342c1431bd3710e49527)
(k 8 26 0x32c2b627d1d2a29b94b27e13e819853021ae8592312950c4dd3b15745c3f9390a90a94751f0b92644c4c70d75642cc4687327e46c8b91f1ae4dc2e53b49413b5cd3122e6148592323e48857a4e2c630a5253b25e19a9c8593521466286b93b30a2ccb12b2276564cc97910e525310a313e2ac4297223e8b833423caf12a21c6b88130a5f451ae60d29d8cb4a44a42052f5842a45c93215e23c6696e0b156449573146244a4a1621648c3493b2522649ba4e4d4650b90954ec4ecaf05c98a9885c91b35c57c4909d972638a304f972244711311ae3f9171514a456498ac218a2e4b08bd11a2bcac92922e8e8cb88da6245c388992b29a8b093149c77))))
(br 148
(k 8 28 0x1721312be25c5b8871fc6394b08f2bc3b85b17a28665a2e61c55d6b2462baa4855d2b2c657cbc97328648d3b04ca7626cb18634dc0b126d375ec23c2c49b1965184c4b92d6598a1865a565849d9792924dccd0690f65e4af9592c217aaa94931e15c8d90b35c0c66054319a2be50d5713154450c7f12f2dc0fe349362ae172348659361d448cd710acd84bcc797225e9d9320af50c50cca9ae112a88b70b35ecaa89593b236a48449260a326cad0895f4b1035ca1ab2ab87f1494ac978cb2f628c9ba162b26a4398870fa42c1dcac8fe4bc5b97b18e5ea4a2568e927)
(k 8 35 0x4c92516246caa8d721649ca98cb17d09d93248c85b02316c28acaa6644ca85caca5d4b69551255848d9371652aa2be2bc9b9071125596f2a646cb10cd1614c4a991b20eb888d9aeab813658a2e2485495763446c50d1710e54ca59375ec55cac9352f65f4939250a94dc55c992a64680a932d575cca591f47422e9d97a2e62048d93b2a6554a19376c4272928b5972474a304f450d2b20e13e4686b15a4c5594e48e90b26a5b46b88131c35258959574594ae9552be0843a9b914b5647d07926a4889896d1353346b8b924e42c3e8815e4256589253625eca397913b48c4890b1024745eaa209919a6241f4ab26e54d3b1222e49390b2b247549))))
(br 146
(br 148
(br 157
(k 1 0 0x0)
(br 133
(br 107
(k 7 25 0x328bd06516a1b42f4410e23481b8fa17a598d789a1323785a9631ec26c5706912e4084d98e1022d85492617a5d826c0e8499962ec1b8d261c4b95a17a17a5a8570da204568bb09924c47a8a14917a4d8974742645a8ea0ad24c5a8970b650458ca192f12623a2d5a901b514209612f424c5a8e21bcb10ad0992cc5105692631cb902b46955c5a8ae902264a889728a4dc9f)
(k 8 33 0x2ce0ca2d4448ad3060b924c448b515a25d732b2a795f25e48c3592b2665a4669352ba204bc8ca94950c9b81fc474b70f64dc4195f25e0f624cb30de4284d96a0d2448214a90da5d95d0ac91e5684999a31c16a24c691372cc9f146ab827c5992628c4794109f1021b4b98a32565ca8a0cd2cc6388f25e28ca18b532c1661954f2864ccb49512ba6ecd499730a31cb09371961045a92b0d62241a49b28a25c669351463e84f94f16a2ec2d88909f474cf9632ba204638b726e25c518cb1d40ea0da5c966544ae96328a2dc24cb50fa2046393725628c2d4cb1441362cc498b9a560e6408ab99a2d23597229228c4f86b1364393726a292118a6a8a32c990cd2c42dc2c48f18e62c5d8549960d60d28d96628cbd))
(k 8 27 0x309ae27c5c8cd26e4ac3a83fa3e1524c4cb15926e578658ae2f4a785987b0b31ae4786f2d622452c9f1232bc518971490d72bd3314946c9b8df86f4ac1044cd4f18b25cbd0499ae8f824932588cd951046336a585e8b12a2048572fa6554506692b2c45787517a21c3e8b92dc33452d5116e2a29594514b57d2f01dccb17a998870af58c35854a3e2666b8a598e27c26c8307d25c23ca89661263a835ca91fc26c8f96e16e25d1b1468e855ccd23e20c52c25c4d83896952c669a927e58458a8228697858d4b2ba6749f88365c39838a6a25eb5a9e15a3d8a795723ea28548af19a5344b93f4c453c66a3623e136a0a4611e3b85887d25e958a193123e31d9b0a5a9e0744292f2f40835ec49a9e8e8b994325e29a958732362f43a93532d17)))
(br 160
(br 129
(k 8 25 0x309720d249d3d0cb2ac53cbd26a09b584b120e196978558b94fc1363324f54f2aa5e4cba2e26a42c36a9635c51842cb948c8393927e4789d9591565cc8babe24e8f857c8123ea185891a1312b242c9eaae35ea79672be18cb48bb20e2f649cafac62bcaa93f28647c9ca6e13123e45c8eaae1ae5850b27216ca192716a5244d13714917a2d4438ab132172334a905b25d4f2aa5e49c95f23e4d48387724e8d85088e92f27e47c5089f1631acda9721642a87111d35c10a409524e49a8ac94f234bb8b115e5341f4bd12e49d51)
(br 143
(k 5 16 0x20c598a323a33256d232d62e252d511074ec31d4327e4d450d3923652493937)
(br 133
(k 8 27 0xa92d25654f11b0a10d7214b91464c8314509371a42e48515745ca6a3a0d23292b11d2e24bc5189f29a49ca495f4f448cb48a313250c3996325e57ca59272f441ca18d72045244c96208f2642f8732d21bcb18971464d43f85c902134468b12be2f46b85ca4e4d89e84d9022646b8a30e61f4368bd11a4ac268b124c10a5c8a339225c2d8429ae2ec268ab9424d435cbd0bd49c58ac20479ae60caf9432e68d99332c564508264ca9724d446b3249c5e8b15442b23143087d264468a4a3a32caf93714346c524bd1466385c85e9812462964d9730723142cd270b64c85093e2ec1425c9271a42f52f0b332d451450812e43292b12e544b084f9322dc1b43f83709a4d89b99617254859a4e16e2a51b1612c4cd)
(k 8 25 0x2461855e428c9f11e2c5971975fcb48c78a5a3aac8b9a5e1694fccb2720a355c9788d2a22c4a595223a49858a9253c5e864d3f272234da98129e276a29632a22c2a598328eaf89b84ac875f4b0a6a26a8d8b1a4e0a933408523c9788355c114479421369d93f0c54e450d1b2e453c9d93d5845655f0a151426ca29390fe9584d9572564ec5d9391dc50c6396128a6581a4b94c44ec65a4e2f2145184499325788d89916a5f457a6a0931362f6b1afa46c65850ad213624c9d90226a3986291a4e44fd274744f456d7928646c9397a11e4ac5155b18a48c9d9432c517))))
(k 8 24 0x4fd354743151b18e236b189dabe334a288e97217a13b584569594d412665ace2c4bf93d45c1728e8aba2e2bd730a32364d51f1662e29b89aa560c51624c93526e17a8e91b13523c6691f28a4fc57a4620e515272662761528d8af9723061725586d0ab21cb08af2b647d1d2662ae9b92740c60c3d8bd10355ca592b15e49c99866a6e47d511171455646b9352a227c9ba861521261a51724e26e8e94915615222ebc86924e8d88e94221e4dc9392328657854a7618a3069a92f2be29e8b9432664ec6ed795a45348eaa20c54748b95f2a25345894324e35c750cca1e50c9d93526e54491ab229a45ca591d2364bc9da3e2869c81c88b9710ea564c52a25c82acb129a47c534871374eca187524e26a5793f13b53c46ccba3a2b232c58857a6e49ca1a5e0ca65c23d1b2868b8564daa9e4bc9f8af13e47c1b55107735c8d97229646cad8bda765cc9f8bd94d45c9b9272aab0a069890b)))
(br 160
(br 156
(k 5 16 0x9fa0e2a4ad96d2765849395318923e23cb58b3a4637851aa220e8183fa364dc99929)
(br 131
(k 8 23 0x1bb10e18ab091f27e164c29a90a316a4fc18a9b91b13e4fca92b2858858a58c22d4b70c525648c8f9356d442d7532202d524c68bd2b2b683f8b549c46c9f98124e52c2a49a96155c489590c52045a82c98e5d5890c55143144fccba7624c8191f11f52424cb514949cb69723222d4acaa231a2b26288d0d25443905495723e2545088d14662ad20b71a428c9d9520c235c498bb16aa795106f1fc2a4c50872a6558548850c21fc558a111e51cb92b206f2f48d94b18a35e308378e60a92f4812b22e41bcd75bc1fc5aafe12654c5c90324e18a9d8a312a0de5485d0be1fc1ae9d93e292bf95914c21c9d8b517a31d1f4f417a23c289ae47c629590a91462ec5b8c62acb1)
(br 129
(k 7 23 0x22e0bab09532d26d42a5890ee22e5c93517114f176548391462d44cc9f0b956416126c2e9522ec3b89f2b21b44889516a2485905497a578c79969e93f1852a24d45b54d24e32c3ba3e2a614f2e4a989f23e4d44b8af2e21cd3d24e5b4c88d208747c9f9272fa4ecb0a9202e5af45c9d96b196a785b2a65844f8b794d30652c919532765b4999974c4ab03795228c3d89122e24c9a8ab04a9525ecb68b54c44f4b90ee1f51b)
(k 8 24 0x25214d4cc20ca5a9ebd94513146c26654a6a1624cd2b11a2522f453d3d09b55c9a96e27a9385093b196514c527e09ba52b38392ae0bd4a4b309b2c4a884398a08132c5908f2661fc4f9ae1962d8b08b324cb699112b28455cb68d228a4ac659632a21fca791729626d7313f0691029b9172a25c823c9992645c5189391732c4a57109b2f424c9f06928453c2e5275240fe308a117a52c9985198a27c184a68b91425844f97135ca94f42f42f4a131e244519af0f62dc14c931022d462847a2e11e1bc638971520bc5a92326611ec194d4dd1b42c0c51a4498b93962c4dca164c445c4f54f55d5905ba9a4cd1f))))
(br 148
(k 8 25 0x15355c53c43996152998b78f62c427c930b52f455d4517345c2d51b42c12e5a91715e61c6b95327251c978fe2a64cc5986b12e27cc09892922bca392f2761fc9c91b16ab0817a4792f2ae25c5aa6e28c418a785ea664d84b93d0fa6589993d16a6b89e87d2cc136478af45d0f2a229e1714ec276a896a4dc1d4b30f65349796326646c46d1743c4cc8b9511fca9a6210b4f48b87b2dc24c16e999872de2c2292ab8cb07d2cd4f42c45d730a4a162ccb50b72bc2bd4b0b74bc2dd1b4ac2e68b93b2a22f6a98a32722a23f93747c29e8588599647d27)
(br 133
(k 1 0 0x0)
(br 172
(k 6 26 0x2ae17299827aab90f5cc999632968b93f16f4ac11755c589632ea35c45ccb4c4d38b329a4cd692a621e6397d2461174c44e4b792326654d732b616cb18b51ae2cd2f097a62a8897a925149b92730e5ac60d07)
(br 155
(k 5 14 0xd2998b53421d44493d2362921f4408989492762d54f0f62acc51312364688da6a61cb5927)
(br 131
(k 3 5 0x6398313b55ca28bd)
(br 176
(k 7 27 0x3990356c5cd2b2361d41bc24d1716940c3096553cdc95314b1025a8549620d4b1a8795337235cb49735ec2a5352da4e53124e13b07d6545996328e4d4b39532565cd3154417b2dab9881a96594ab91b27632c9ca622ac4c517256999912fa1445e9871035ac44949)
(k 8 38 0x62939032c4d8730fe4e51762d7333665c5b93553d3116a136a49b513152c136c58cb36a3e8b31ae1362dc9da1e22e5cda7081a9e6a4a4991302614cb9712da35c9a8cb29a4bd5b24e1769582dc8f27a65c5dcb316a35c95858c8187536a2d4bd9ab32e2c448a9e6343b854a9a314c1a2e29e9c858ada0cb45d3524e51d1b11761c1e5230206ab94d2e4bd87f11a2dc9393521ecc92b4cc2aea7ad621e35ca793931c14b2a42e4b71628b863a1e1725a85ba922349a92747c11720c4996d2ea59c9a94743c398b32c632a9789729629ecc8ab11723e11f53c9a94b23d0327e11f52d3919748c31d490122878772964e53117a4ecb68b553c9398128e224a4a362ae959872d6b784c44fd7340c2ad970fa18a8d96d16e49cd198530e5ac4492b54c2e68b93324ebe9451530b797331e4d4c899b28e52c658ccb064bd312e22f493a9e1032664e53147c5cd6b2fa31ca69452562d551)))))))))))
(br 92
(br 148
(br 134
(br 107
(k 6 16 0x9985052512b2723895309952cb294925aa889594942c53ca68a722a4945998b25a4ad2f09797342d590a32bec093b12f49c4ad31)
(br 99
(k 7 24 0x28611f16e51c710ee28cb190f24a35e9793326e29d71342334a699104ac38a8619c26d6b05355cbd9372662d2ca94d1434bc993020a629e4d89da565b853946a088b92516e1dc4491f14643c9992f13e478a8a16126ac85383c9362dc1892f0a28e84d8a507723c8e84d8d218531)
(k 8 37 0x51838a860c38812e6a789f494294589634bc96a1611d1c5391434ec9382c45d13627c8786d0fa1392c60744e97b34a6348f9952f2564a495d2c4d0991139624349532ca0694e54121e5a4990a18fe2085052521426c550539328589d8ce07f23c20a3a0622ac5124e14f21442d2d23a4ec9c8ab93b4ac2c4a88312bc10495835a768f89c89b49cb71330990af0f24789f2dcaf96908268450d411432249b83fac61dc2dd0b08f474938854bc132a8937296574978a890a54cbe96522a4b460496a8212b16647c9304c128858da1369d8c4a3a2862c6a8a661628788e8ce49c613341022dc578b314e09326cac8f25049b95f2a6594c487508f4bc4e95d3349594d24e1c531)))
(br 138
(br 147
(k 4 8 0x2ca2dc388852362f46b92f)
(br 146
(k 8 22 0x918a4a1614e264334af2fa1d423cd70d728c1e4b72c442c9590f2ba4fca59023024282bcb19626245497a0abac650d514bc28c568e21952dc27c57b022143b89b18e2a53b08f30a46c958d71462dc5e87d152214579662a26c46392f33a614be979272574408459ae30823d730ca11e28c639852fa2f5671aea088592f256d0842c35d6352c35d5115e1c4c08b32be28c8d8b710ab08af8a0a8663ca392b27e52cae88f2725446683495258485a6e18e2b46b83a9362a423c4d8d21363b8498fe2dd31)
(k 7 19 0x28c6b95926253898aba0a68587f083116388a1a2e47425e95a3628626c5e4cd2dc1f45b8a1a6e2f434a822b22b4b389b0ad2b2224a08b117aa19492162dc8f13b2f226c599812825240e29b95f50c479171515648d90a14e2f4ac94909d9021dca48b12a2b58c0a2e2a2d488b1431c44bd4109b674bc88f16646c990b114631c388a91ae474146564a71554ec4f88f1522143891d544af97928222d39)))
(br 156
(k 6 18 0x5e82c5690b717d2b2a18571fcb88831522ed4f0b115558ccd16331e47c47c8dabe2b54523a9285da7a4cc93961)
(br 93
(k 7 30 0x50ca792b312574b286d2be1dc9691b0dc6394514f005e2b45995155c4e87514901222cb114568cc191ea786d16a48caf8c714610a08b99f55d4f25e498cd28a57d4305891e1f4458751662a49195f1026b85187127c25e4294e928a48929432a62ccb984f55cc797f2465bc9fa5624a2b253c814dcb292d42c52927)
(br 88
(k 7 23 0x5b9312362ae2bc538a590b1564fc9797a48ca485795f43c42d3710b474418b30ad2dc0da8b866a464c43b91d2a28f88791746c9da4a17a42c9d9314ac42c4f9ae1ae45c8e8e20b32644785325e4dc4e88323e4c45b95d2de51927)
(br 168
(k 8 32 0x4ac6b8cd0859ae216958a726e50ca088115216147443c16cb187326e4ac4d8a314310c9f902152a0885a3a2b40fd490de2aca399353cbd2ba17aac8cd02d2a1854a665046397a334c7a9e64caf8a30c727c9594727e2cc9b8af2ba2ad7328a07d11e52d4f2c631ca699316629ea18c3ab20a742c598a335c6684993e51c9f8af6045cc53d331a5554565371335a4d6822daf50c11e5e8ae216388b9b2657c23abf93e29e474a2993504a393f12b4bc57aae2821ae50d4548c2053123e92927)
(br 107
(k 6 26 0xa083084f8ee23d6314353cac85b42c2a8a08c617a9184790f46c11e6389f0ce574548fe0aba16b18e2216598b89411a41c51d1564ec2a4af4948f99126223a51927)
(br 56
(k 6 19 0x14a47c3ca2e69415e16ea5a822968e92326617a8d88bae2928a313e2cc9b84dc26c214b326e6354f2de4fc4752b18e5e8b8aaa4bcb292d42c26cad27649c1d531)
(br 40
(k 6 22 0x49843a1611f29ccd15643c5989f2ba4c84995a28a5b8a09812bc42d490451a45647523a928859464ec16e8ba6212654927)
(br 24
(k 7 24 0x5b91729a23a26423a5650b19a1f43388314f23c48cb716a4094927647c5784da621024f8408d2928a790b2be24a5993723e46d2f10f13315e26c4f86513a4dc4491b14ebd90b17b0ab23c5b93b23e5e8a52be2d4a910b10b28a47c4f8b74948d95d28c55c55cc726652c9193f28a16c3493113e2bca493b23ea1927)
(k 8 28 0x6249796911723c3e9552ba2aca28a318e4dc9181dc9b3126691f0b32f209350c5e8b328e67c95937040aae08529ca5a162d442d450bd2cd4f0cd28a05553ca2a2e1ac4160433449b1a19a1cc5a8a28a18bd53cbc87d16a8b8b313ab482163f95508252cbd2a453c48d452bca48ab8830ee28a40a3e29e51891a7ea0842c999472ba4fc8d94915e17aa08cd53d6110b12f0c097a4acb086698e859022bc59a1e2161162d4558a30ae26c878452048f8691d419a2dc978a32c2ab9452ba2ae998858ae25e348a924621687ab219a47c9f11714326e66a624ec28a5b90f25a584b493714606692616e85a9e4b43b86727616e8f89894616e95885a6e4085c4a925a26ed290a0b18bd53c95a2e97820d0b49d1d)))))))))))
(br 133
(k 1 0 0x0)
(br 152
(br 86
(k 5 18 0xc211728648c2d91f236454a892f3345b8d74942c52712221c638a9)
(br 91
(k 7 18 0x66816ccd4ec4f94d11547c5c4a308b43c2c47f15227423caf09d8b62bd2f09b48c2c4a111731c1464950f2362ac478a711f45c31ca110f2cc45d2b05b16623c2857343431c28499a2e5d43f8ab0e2454598d219a45c3e94125629c8691f1740fa4788b90f2845195e1662bc4cd1f2a51d08ea2e1aca5)
(br 147
(k 1 0 0x0)
(br 82
(k 3 5 0x35ca928caf89b)
(br 135
(k 6 22 0x458cd49454424a479512665482ae9289194247c8d8a312222c9e89ea664792d31453d3b2de27e5aa3a4541629293d2564ed592da2b68b95f)
(br 81
(k 7 29 0x2e61252c4b88ab314aa93732e04dd253151d1254bc2387d14e65c3152d12286823d3358418a8e9251760e4630c54f44bc8117b194af89da864ac2ba18cb14544545509798a5848191d1022a631486976a088a91f2be1f44752f13a2044386297624c37a36041a062ccb691f26618f0e218c1c8a740c498870e6b993d0de4aca0881474aa9812be50cae9151fc4e45051503151d40d252a45444949791b4752312307547418936071454c7)
(k 8 25 0x8a6698915e2862e8bb09190d26e5848aa4a4cc458f22444e8978bb2da544999536548f94d040c8116350c2c52321a2745788b8c51452c4a5b0218a8f94949431c978c529247d152daa0862840a2ab286b80e258c43a4a2a44e93323e8b98a594638d21174945d85da2a3a85892326e52c9989f2869685cd4323e544b294d15748d390588589772ac47d2f206629710532a450c7546c45d3d02451b0fe1a4174532664f492952144368d722a1dc868b118e1d453c979370e2584488a596f2f24fca9b2a594918818ab46c4cc9793f26e1c46310e24aa0886a722064d855cac9612725943793f17631d4f45c40d1f1332a696897a2a22e4bca592323e4cca09714f4c50c50ea1b44dada2b24bc4bd952a621c9e853d47435511250558ee8d9515351d)))))))
(br 134
(br 142
(k 7 21 0x3f8be91f276282c298a2dc8b8a7a6620ea5852cc546c3143cad21ac5c45f55122453ca585899a1bc9b0b698a5048fa6e0a88a65bc1d48b08a24aac8458d2184c505589e3189315e15720ea89760428ba114c50daa085095116e51cab86f0714ec978516244ec9b14f45c284a8849a66668a55cc4cd27)
(k 8 27 0x9698a57d2f12660c3f96310e2cc4e94328493ab24cc3085d12f1c45c4af94d02102285e4ac3086b14e3192d14a0c2bc9812aa2ec2682e92635a8aa760ac98a4c93a2a231c6b84d176154308a218e20cb58a550c6b45293629e334ac92d09a4547f5043969797124a4cca695151c14a97aa60a78d25094310e47c538ab0c22865b853cbc8a725a639332ce1dc284cd23e18a9585293a134aaa822ecc085745c20647c8392b0e29d85aca3264a38ac8fe58cd893328223c5651714f15750c55d2b23e4dca88a39174cc8399a0fe125ad0c546c5284ed432ec33527045ca0b12668bb0025b44e95d2b229493a8a13b264478a728e18a459412be1fc8b89b14a49c4e89315ea68224c50892644787f35cb1))
(br 166
(k 6 24 0x918614a328a5e4b3ae614ed293f14552c4dc6f0c554c8b862a3626c35883a8e04fa0e388b733a644b695b11608d94652cb48d71663897a1dc4d8a72ca1d44288919d5458912349c2dd492d62e29e933)
(br 138
(k 8 25 0x63b5a23e50d7d2b25943f92f04ca5e0c711b41d412569d8369461e45044ed0727a2b4448791c4bd13b2a6b496d047cadb12a0a3a14e17a4c9790c42464c92510435d6108e8e23a8494308772be584aa91d0e2a087515a4bcb292b45c24a5e96129654c8193f30e22ca196b2d22dc539070af1412d64ac97871156224418b72ca51a765b4544b68b70da8e84ec929466b8a18c545c2dcad07127445ca487f13b23e4bc62a564dc8d853a0e474cd0928a31c445d692ecb1)
(br 142
(br 131
(k 8 21 0x18a53862810a47861314a70ceb98cf81303f98a1fa820a728d1b0c50bd5047109f0bd08329c7f2dc22c538b696e368b68b119f0c52c4a70a10a56913611e0a3282184c52a2a785e96e55cd393b27e4bc4fa8e062ada544428d719ab982907e1242d89faae1fc4d8de27e52c2f45c4a12765f41e4b1694b091b282928a88a8a4a54c518931362daa798e51424c24a4fc45ab24b4368832a226c499421441c45d05086f2f49e84f13d55c174890695e4a90bb152528548c70a722c9285396e1b4a28c25b45c4b681c4a928abc86294228c2a46289a0e2a886d0a2a0b1211b1fc21491a0654d27)
(k 7 26 0x1410a2a06224a8852c29d3f17681881a8234abe93b2464cca295b5cc5441f89f30a22438b3e929611415b447c6253d2dc2f48b93f28a48c328891364ecb695b2a65846b0af16d45cb19331ae584ad8b74bca388b8cd18e24c448a513d2a4429332c228ca0a3624a5843aa922a228c03b22e3aa4a334c528e5884cd2549c59937))
(k 8 26 0x6d1a40fca386288b8ba2748185b8a2334ba9ad1465a5895043147134a0aa2ae9d8652ba6b4a38c199a2b45b98909e29c95891a822bc3351f14f23e504d2a2e2ecb1011e62a0e47ca39170fe274579623a8a08bc8ad14e35c5993323e2823484da2e2dd5f27a13b2c499858a4611e518c70c4a0ea098a22e2dc510b71414ec7111f22e2b97a276314c289322e8d8bc8c5049624a90588bd11b33455d6317628e638a0af22c6a2823cb115c2f53d45c4fa8631635a4ad0754440caf8af27e22e8d87527a56ca395113e47d27))))))))
(br 131
(k 1 0 0x0)
(br 148
(br 84
(br 147
(k 5 20 0x16126e6242cd4d2762bc429232aa6444c8ad2724bca88b128647c8b931)
(br 138
(k 8 21 0x1572a26592d2d21262699a1a44287108135c35cb304991b16e929690e24dc9d89514e2249684c9365885697626e08b564d72f42c46b8588d72561b8588cd1a44ecbb17a0d2a095e19a1329581a54150c4a8348fa16e268ac92622c4092d1951c45e8851fc32a9d96116e144589460a74dc5b8712361061fd1728243c9ca3a21e0de1eccb0692eca09532864ac43d170cb1fc4ac3196e58453853a3a2866686b8932c45046ba3613635c3889f10e2ec26c8f15a4ec538cd1022dc490cb28d31)
(br 142
(k 8 28 0x8f1661449b85b85b91e2545288fa2e29c4d892a6e4ac44887882144cd15624a10f52cb70b1a669888796346c2dc8b8cf53c2dd490685331ed3708355c4c47f276266c189995647c4cc930712625984ba5654ccb08b12e33ca989f25629c5989313621cb50cb28c33c5b8872764bc3d8b30cb294ab91f2a6a88678c19465ac9b9250cf46c998652a6334d7049a9643c45d1b1411f4bc8a71ae47c3194914b5c458d512761ae5c4bc9412c299899a6e2f6a98b89465e8b191b0fe4cc538b512a1c45e89b0f624a5995327628ca88d726e4acb1025c37a5620c878528d60812d53732c2dc8f0b712e35c5a96614443cab88f2661964ccb896e20c184b30b335c32c514942dc5196210e27a6b8d290a17a5247d2662c51b12b1961966b89f0d72cc930950d266867a5a8580fa418d742c539530372cca892f26228c9b91f2ec50539)
(k 8 29 0x2f6b1b1e196cd865ae250cc48998ae27ca8808c9942c2bc8b10b08f55c59a826684cd0b16227ca08584cb0ad3344faae1c4d70b715e2868b89f1f419a5886696e32c4f92f1951168587d5240d2c096a2165cc8ba46058aae2050b14e27c4487b0fa1ccb997614b011e58a1e55d8158c43cad1166b97310f45c499332f4204588791060f4458ab16a48c578588ad14e2d52f0aa1f43d91708f065a162c48105892633c9a8b315e87923292668334b12dc2dcbb13311235ca897a15742c9f56432ca30b12c624c53c5792f43c2bc7f16a29c998349661629b8a30c49965c4c18cd1466b92313e2ed310cd1661f45d8b715617a334810f610f23cb10cf24c5a87126245c51a3603988358c598cd2464dd0b17628c8b8b715e1ae989590cd1ec4f90e282428879232e620450c8789a8d266866a3610c518b517a8f93b))))
(br 134
(k 8 27 0x15e2769b9170c611e9890f0ae9369989d90654c1854d23a15e3990b0a795e9389d861294978bb0af16c498494419363b851a3e25a09c678692be42c939370a64944d96a29c2dcb30ab95f1365cccf29a4dccb98921e51c5794b2a64ac5293927624c8e9310cf5443192723e6b89988f0fe4ac9783d87f29215723caca4a4b48f99950c23c4492b23ea8854458d432653909c92f53ca887b21ec48b1b022720b6a189d4ec4e51d0af0d26444e93723e26c4bc772a29384bd2723a26c5990f0996946714f09ca9ea992513a65c6bc47c8ba96b993308211e47c5385f326565430a72cc4cc879362869581d4530de1b43d8650be49c8e93b2565789389b454b705389d2dc5983c9264dc3b95f24e9889689309926c448671664749398142ccd)
(br 143
(k 6 27 0xb726a18c878952621120b4a2e4786528a475731022ec4f8931432b453d35106246598773345a8a523628ca88d72a64ec9392b)
(br 138
(k 7 28 0x24c8599a26c9a95d2ca14112b28e4bc4486311e1fccd494989351dc24d17047926538988e209359c991494dc2164d424d433349b8a1a621c45b0ad0490d24da761262629d9164b426c479312bc35c8d87f11615a264a18b3494bd23a15e35c8e89291d0f22ccbd236518a184788b0e64c46915e474538b325a5b804b95a92a86254449592ba6b823c6f2b28588b08f2dc9a84595e2828e866a2e0e2519762924dd27)
(k 8 37 0x11723642c1c41fc2b10f1ccc493926a2b21330b656a164e4a285728e4fca498928248ccd14e2964b93701650b55d7309322c4dcaf08594b2466b857ab25e86693315e24d3110f1362ae26cb35ec30e578ad2964c55109709f42d1d0a79632be1643d99a42c4192323a8b817a25ca295e4790b04d926568cf26220c9b9230ae1c45994950c25c35c9b2d41fc4988910623c318550cd4d4a188b0972d49891d0e245c55c5994328e4c4af88922e22c8e99e2ad1b04d97a5183350f14345cb701ae349261cc9189d42c5b8891160e2578831434c49b97323a27c5197692846c19c2a91b3343f9172825448ea4a132b98a2b1250cb2842d2552446cb51172ec2ec710a72bc528a310f2dc98a564b49d927)))))
(br 134
(k 8 23 0x594c517926e4e43f862a1e27c598b51e45789325610307335c668a13142448d126294558af24e978978b214624a5444e5332ba4548f21e57c26caf25a678a785b51d2a29c8932be50c96965312388939432ec49440d39125454958b9a3a0a48d92f11524433c7321e0f25a8af0831645286b9769d84e5431562ec5395f25643d1712f2721c826c8b91e348ab8ab94d43c9c953026d791e4348af2a24e53324e46c4cc6694d24e594a592d292a1853a5e2b64bca18a71425348f0cd2725352b13b22e5d8b32dc2b29285d0c23345289123a122a692b0e258541)
(br 138
(k 7 19 0x2a4334a1850503584968308ee22c8f0795749588b95a1594bcb08d749445d3b159152244a30a30cd2b49b1531365b8979251ae1bc5389b16145c9d92b19e28caf13714146c9a92552415a8b96f26e29c8d8d71469c82dd1714146d1d)
(k 8 30 0x1370b7161050a1e9285916e478cf0d25249f866a6e5b51d13a1569a88ea761365694104d925156b089333240c978679222bc668ad45c22eb09374e445cbb1035149381391524da6e928b515a33c9690f09b2dc62d1748c15a474498754945192f16e57ca79172768f823d172c652c9190327235c599375bc95848d4550c54497aa61521e42ce8e8b1a9e63c33d2321e24a598bb2da50c8f25e4ec26a5ec919412de2349793335c5391f0b22e6b698917657c5994328c5b843c5ba9e50c3d8771068b818cb998b0be4bcb19330e64dca78b32e22ed1d1564ec4995f2862dc8bad219e2066695a12533c5d8931564ecaf94324e2b45b9171a41dca514d4ac29e929334e51b))))))))))
(br 103
(br 148
(br 128
(br 101
(br 104
(k 8 30 0x2341f4598dea261c48c90d0ba22c1a5a9146226a992f13b5042265787a21eac91b08995e43c348e615e2288f139234991130209529d83e90e0fa938391c91441254509a16eb486111313249c5d11a484acb2a1132648909b1544084396a0939060b4438af1452cc49963112909410b628cb891922e2a625c3b89314626c46a262564ec278610ee49c4297e52c2cc2dcbf46c28ca905728a87849c8520446c8f1451450e4225690aa18459837116214548cca4243c7317125e1065b93532658cac91323252c9388f169204b529410e4c8850fe2249a88d10644c5185d2a62ec4789317e564408b519426416ca284b44ca98930ba2fc5b8871665648c9211022d47b04f0a52bc2bca906a2d43091b0a20ae428b70ee0b45d85d07324c2a43b1463324ac8d09210640851895a761ec5791326c49c870a912f28c4c8932ccad)
(br 84
(k 8 23 0xd709b16512455d410a313232aae90f35c074458fe2dcafa360fe22c878519ae1ec9a87d28e4fd310d75ac43d2b10f4341466b90f16e50c3fa5e25e4acaf0a7a364fcbc90f46452c2bc24aae43c4995345c938b385992b27a534132a394d0bac0a1e0fa2968789204a2a98d0715a4498ca9020fa1fcb295517a6054f06f1ae664a305721e52917262898ca82b8fa23635c318b308b2f49f9630bd44c44d0f16e4c42652714313c15d170994aca50b32864fc9389322e4ac8c99550425c408930fe44c4482a07129446c990ae2cc9785bac60dc294552564348795d30245c50c9a95d25a6245bb2a1587b2922b4b5)
(br 76
(k 8 25 0x59a8a8c92d2ba1cc45c9710e58c286529770b524c399892f616cafa362869d88d0970a52d43287b2c616a6b91b11a2f459c5b0a64ec2cc7349c11b11c5b8830d21cd4525645c9d89211b49c7f17b1f450c9b07f214294a308d25659c3e8191791ae5349685aa4ea19632762dcaf08c96a584348ad0fe2dc28caf14a4ac8ba1e14a2bc45d431664ec54ca34e40fe5a8438b511e0cc711992bc1951902d166272578f615a34859a562322d4bd0bd2344d85290a17a26c3c94515e2ac5a93928d1305aa4e50c4d87f11a5750d)
(k 8 29 0x2b48799308b4ecb18d0a261e49b02505b9162d82dd1721a4bc3b9313265ccb19132ecaf8428de1163e8c586e1168794a0852948992607d2e64d88f29220d5d0fe16e29414a5b8b643c3c95d25c44c5684094a4383e84090f294d708102d902529562be29442a822cc0958de1643e8d753c1c8b3156528652822f4a490f0664bcae94614345c909630ca1243d90f276574459132bc0c60a525c452823882d0d7174328a30661ec1c47d0f2083112528630a6084514a30a31442e82d2b214a3e9310b21843c8ae24c5982e9560ae248ad2922bcb5))))
(br 141
(br 137
(k 7 21 0x5d8428429324ec51aa6624598772ca0fa2647b0b30c6d785d8a9a9e348598639322785a8ad17e126598a30816644c9a213b3448d0968f650ca38a51666bcb118b14b2ccce9471a295850c4c9364ecd488d2a618c358730da2c45d9210f60fab585294643c50cb30a52d4bd)
(k 8 24 0x9884c8a912721447896a86598bb0ca1665e87b05cd4349c1fcb316e1b45d83f97e43cbf9692422e6ab858857c3fae663c3da4e60458d4f28e5ad4918e07b2cc3994928258d4514b29e3b93609b4c459a5628a079264b315a1cc5f87d10e1b4a48bd1022dc5492609588788924c8d25a4e42b87b26c2ecad162286a48af8ee11e5989395f16e31ca49191664acab1570f61749c8ad11624c8b9526680fa428428ae5291916a2245886d1324b4a3053c2dc7d04508c53cbd1324843585f0b621e4c4bf22c5684f4a363c2ec9326c5247b2c654c2f628d732ac334770b121d3b0a916a22c5283495662c9d9730bd2642ed430548ab28a4c9662c61164c8b30f63b84d8b628cd7))
(br 137
(br 90
(k 3 4 0x14a2f4498bb)
(br 62
(k 6 22 0x7b2bc5e8a30a32a441a721324f87909922418e2cc992145585117617a468950d223c2ac5193b06623c5d94a204878cd)
(k 8 28 0x59543136278531462ac9896b2b44b457b321432625695229a66868b0e15e9d8b12f2162066a8616d1715243c908ab25a28c5893b06b3445995a3d84cb0221e57d730528ab2bcb993b17e072598790af25c5d8852425a427ca313b0a32865f5652d26149e93725a5ccd11652b25cca594d2aa5a5a50a69a2c48578ab10a9385295207b2645284f0d2bc8a199a9c82341a4b327628c4295a1e44485da2e2a43445504d95a37835939254cc8688a2204264569624c41accd5742bc5693b286a781a4264af50c988cd1565cc8b8bf1942c45d859ab2132518931025746885695215aca88514d29466ac215214353c529394b48f0a1917264388a90d624c3d92b2d659c448410aa1a4408bb1af2861761362f8a945cb58ac8f628645c3309228cad04e49b2645faf216b4e4aa95f24e52c30921176c98ac9392f6ae8569214ec5990f0b111e2244086924e5ec8c8d76a4bd)))
(k 8 35 0x26226c9699917a504ae93f32e62cb997f0fa21c9c8a319a9182c545126204a98a31454ec9f95d262162868bf0b75cc5588708d1566688ba820b150c9e9652ba45c5f87715a2f43e87934a335390ad2244e45d9520a31128690a146cb840a6a26254cb58cd2de574a394927a4e43e8d128228c9f93548d2b05e8448d120c2aca910e958772be3352f090a869b82f52325a1f4ae9410fe5cca287b21a2d49793729e938958a29a259859859a628789091e1435142bd4f25a2f43b8bf10223c558b324e8c82ad172461766888728222c3e93726249c9d90f52c16a5591928623c8b927264464d7))))
(br 108
(br 134
(br 101
(k 8 32 0xd725645c98826c694cc2d48727644c0b41a54d6b424e44cac84a8d224cb515425a168ca2664283888b9025c4a896105a21cacaca0d72045a989272288204a917e4e4288b315e4c44289d1f409b07b35ca19135842c9190824087913b2142893915ebe81025593a29a9893910a2cc3087111422c8b8a905b8e29889510e46838899a264ecc49853425ac9f8d72fa4b42bd4d29215ea89272c22e8468af06926c4385110228c228518ba2ccd10266a888713659c9baae214a494d2b245cbda621522898925e49cc89392e24851d13b0fa0b2a26534ab87310e4948b9332bc1f47b0ee20c4988f11628c4e90b10a23449c8587b0fe0f4228a326cd10a210e3520d2ac9392fa8989316e598a897124a574ac9ae2662a228a3a0e25a8ae9252ac2ba35d590f66f4ca8d108a28c978950e20b4b889390e2d48111d18499)
(k 8 24 0x9d35c10b23a6ba6616223a42cb31023452b2f6234639320b14acbd95e23aa98850d71ec4394324e15910a15e2c45aaa25544789d494b288d2a64b420c2656b2bea1855a4e5ec5450b12b4dd131334c42640a90e29c9432645889d10257cbd86512a2fd132661544692716a13285a7618135c4dcbe9332a6484ca92d12b4e51313955c2a9310b3071194ab94912631c5f93116a5ec8c92147442c3da9a09935cab0af0af23a35d2b234a309590b35c468812624ec4291d1331665589991e97855c1cd1d42c9c885155274a98871333445f82c52b4c44984949d2ac50c9c96712e2349d8ab49c2cca916a2bcb7))
(br 133
(br 147
(k 2 2 0x898ad)
(br 142
(k 7 22 0x8c8549961521c45a84d91616e2c4b315921c6385893e1ae44ca88612ad250438710c71f52528c3c860499a4a4dc850b5282d088d0d7a4a5e82c5255f44dca08d753429aa094a16eb88598b132e64cb198b2764ccbf8711ae8d921)
(br 157
(k 7 32 0xd70fa2346389515a52c548bd30e46c162ab91b17a524b292d2aa2a4af892b0a27c61cc72e6254658ad50c20cb52ba286399532662ae50c4a87d2f64fca9a9e18149459028ac09029292b44c24aab91b16a5c44a89f3442969288993335cae92d2ca5548d8c71252dca197112ab084f95321c50c6ba6e2265292f)
(br 91
(k 2 2 0xaa941)
(br 141
(k 5 14 0xa6955181524a18b30d2294a98a0a8a29eb89ae28c42921)
(br 166
(k 6 24 0x24a388a92a24cc3c94112a2344084d9a92f44188b08b2d4aa961083154a4937034a4a2055909293a2a42a9492821e44a88d1162d59509290254c4687132c528a3)
(k 8 31 0x2321020a293a32caa8612a22a4b312e1642646b4942744688350c958598a92e625c4086f156478b096b0d648ca18d115a132286569622349b14546413c4098e1f432cb50a19361f4548972e25843c8b511a15a8c97a0fa23c4d8ab13252a262a2ab92f29210206e1452d4226a2951604cb1352cc4cc69494b88658e2294132294cb0991844f9435842565593625428a9295a2341a4a289f0692b4899330f2294978b52f415a95a420a91b51fc558a192e1564184b8ba1325a8b08da12e168999029281bcad154529626b8ac8cb12e2f4b99232a6162598610e2154de971282166c0865a2615a528aca5e9b8999591024582f46395d1664ac0f6588af97a26450cc70a94ac43a4a4dc9689594a0a550d211250a54d49693716a62caf89925d132ae4bca317324652c5e88d2565f42a9532aa5949b87d13329485)))))))
(br 137
(br 146
(k 8 30 0x8c82d18e32c558ad0c20c08e25e8531ae24c4188f0549465a85190e6a44cd9510a274568cb09d14426cab0712cc5783e8c23d84086b97a0c856818481605450578f66885a8aa2be16757cd10409522b44789d50c59caea321a2958688c216615e4d8e22f4aa8d219d57cc09772aa45d310b784acb32c6b3aa28e83d8af15638a398548bf10220c9707323c4ecbd0a321c1ec184b308e1524c89991e4d8b383696662c9188350c25c2049d0b310e4cb5e45cb1)
(k 8 25 0x8d8bd0af0f62428d96a16aa88548b08b0aca659454cc988484b510214c1ed1b0a553c184731062424d88d0b32a62948f1812f42d4a350c66c3790a12b4cd390988af32cb08bd03d9969c8810ad2144848f1068b84841a4a51521449a95a0cb1a4599272a25649a8ba18946c7710618e4ac8d13a23228aa198527a4d47108d28c43852a72584428813442cc344a19462acaa88f0a1a7249d3314a4ac5a9172c42d4b389ca664c48c9174742362d446d2d0d12cc8ea324ec9588ca6632c8b9551334e47d099aa246c589320d11a55d))
(k 8 32 0x11d26c4744296352d253025c46886bac25995314a1252cd572d609296634424a4da624cca994743cbd8344b3294afa36126294aa859a6297828897a3a34440ab225645c8c95e14aa7892a6e4e44783889e92545c16658ca88ab2a68e8b71ae57c544bf12a2745689b29e12e95a624d4b08989a24dc22e2d468aae1cca9887a6626cc488bac2494b5898a36504a788f464409961314948e90e2661f452a8a0974c49f88126a4944ca8608f2622caa1996938a191d48432d3b02b26b96b16a31c4087d11624c5ba1e2fc579894948c93727250c4293b24e918a3))))
(br 104
(br 137
(br 101
(k 8 26 0x1fc9e9450598e625c5a8bf17629a4d89e2bc3b8890ae8d28d83490e4ec434acad65849c8b5aa62b20af2650d236584665451942944ccaf10e4e49a93d12a224a59452369585d89b10e7141a4b309d2fc1a4b50ad51426d2b12b2bd25042a4a15e194358929664c8174598d24e50d06524c2a455034a323888109d21c448950952ec21cb51ec01747b0ee16c9c9450aeac8e65984997625c95881136166518929190b22649d07b2fc4a88d94a4682086914d2942989505d8ad23457c6951459d0f2c20d29b852a7a4b52109993710a42c531331a45a81c94a0f49c84c91a2ec7d02328798f24e50c50c7f2bcd097b0692cc2648707b5f4124bb6549a9bd0651449889312a4842bca313a2fd15)
(k 8 25 0xa292d03ea5a49c548553264849d85195e15e5884f11a25a4846909921424ca503e8f69ca860ad4b4390650d2a681652110a2ccbc87d2ca5844ed0d12128c98b1e21a2b52b02bc4e8951762cca317e2c43482d2349470d6b397b26a2c4a89392c2484c29bd2b41a45550cd4a2a11528ca592715a2ecbd95f2161a4ca945262465731891765ac4e4999954ec545a909924c4ed4515a21a24c5d9452a242c638d61362fc4e8c716a1fc9a8b14c45c45653950c1ec4c9669285989da866a450cbc94a14a2d839b1611a3b89e88d21462d2504da2a9885288a9361944b4a311ab984988d17e2cc7d1534ad1b))
(br 141
(k 7 30 0xa18454691622a49a933256534c79234c42c4bf05dc694c4cb06b42c9e8bba32262469452422649685cc4299326654cb799626ca393915224cb89851192fca094d2c25e44795525a50cb193b29e5282051528a3e898849543246c587d27a484db86d2662648592d45c0da8a92d2764f527)
(br 87
(k 8 29 0x9b9150fe49c4dc9910d10d55d3b11916c4352103fa62bf849d155ac0e2a189d5145044cac228a4ed0f32c27651ca494129e5f4a89962b4aa93d26a52c8b8264b30c620ca893518e2749da2a1ac1168c8491125d88ba8a15332c5d9154852b0b324c132132454b08e618ccb10f20c498b31122749b05287d07d2dcbe8ab96115a6142895d25a1f4832424ac9b94b2b25ac9a90f32ca294f1269980d2988632d6254a493d29e514a58aca8665a9a2ae1fc4bca50da21aa78512d231c909171122542e8ad12652c1f4a19214dc9e9451769c88a8a1a665048b836a762764ccac8c4a1e2cc4391929e4bc8b88312e514cb1121411dc9d16a928868652322565988794a4944f9450f62244192128c2428b8470ee4ec4ed372fe5349c8a314a24a87a460b228cb1)
(br 162
(k 5 16 0x8c8b9933163266989271760b72954329a4e49092f32ca48ab8fa4b44393b)
(br 140
(k 6 26 0x12f04da564bcae87326e49c2aeb29852fa4b49a9532ba5043d87f25e2d44ea662863889392b53c4c5151155ac2cc9911521ccb24642c92949)
(br 139
(k 5 25 0x9895a14349cb79472824fcab87f18e4e4a794a2c44c9932a658c434bb0ee52c91858a4a4b49e921)
(k 8 35 0x42d0d0fe4e422a928b70b4a76276868a332c2a5330b719510a32c96a860a1b2a9d8a329223c318772c6a78518cb6a44ed3312a1fc2dc4a98e28632c7d29a8592126c498868bb4bc2661dc96a1a454979211965982ae5b8bf0ee24cb893926212609e4296b2c25bcae92d2165a49f95124222c4e95912e28c5a88727233a28297a7654c4bc4bcacb3a42c9caae17e5a4a889da6eb899627624d4f10b1fd0d15a52ca50a694a9e81a51524e91857d2531228ccd97b26a5949d92d0ca1f44ed5727a4bc9096b0694544c5232a621c85a1e21a13a659331667243f89510d12f4c49a93d10d50c435573162825994d18b4cc1e8a08fe10d42d4f29414c990a324c2c53915a48c2042d88b10a2648684992a2865cd3113a2fc518b32c208b1a4b12721fd1516324253c9a87f1662244e8a32c2564a688d132a48292419412aaca9a92ba4fc2d93918e24c918a34952b)))))))
(br 88
(br 134
(k 8 25 0x92813b57caf28d130a354c44d332f649c28d0b1732724cc42ca32a62543893117eab89d90b1463382e9660990d24d84d8d724e334989562fc598f608592b312ab8672d61cc938a32264c8858a30a344d3b3022582cd0b1469786b90229435c8f1272d621626c57a66a482ad2b5942ac9c88128e22cc08cd4b417b26c5984d44c9392f0af3345f92b50c1dc28d252ec14150cbe97327e1cc9697661c3f92f24a23c518b52be2648794924e1a44b53308f14a2e6494599364b41f84d92d3350b1492fcb7)
(br 138
(k 8 27 0x4ec19a5982b46952458d890e219aa88b70aca469d838a8608f286669495cd2506914326c3b8ab2e62fc2c88f22c0d7494ad19a525370b3866a769295316e21c9791b2864c855d4f14f50c9794111eb2895a3a49c0bb53cab9412b2348ab0bb16c9b96125e05b46d2521e9882654f26250c35ca18f643d130471322acaf09c93649426caf8b70525790b23650c5988f28c55ca1a2e089a4a5685523615a495810f20d2388568ee2fc4948f08f2a428d2318142c23c4512550428c990412cc6046102486a458aca5e29e1bd1d22e2269384c95e5e8a191b14625441955276474409592922cc5d90f2ae42ca395d2462dca09171164bd2d)
(br 150
(k 5 18 0x2b2604a285596a42c5791714a17a8e9492ae2642792f1165045b939)
(br 86
(k 7 28 0x17a13cd70d220c478cd51428d392a22dc5147f2d24fc2f4958a346d2511309288e3349f9512962ac8d96b06a48cd79394ec9b0a32cc12e929a952424a9d842d252f53310b4dc2ed170598998991122344787f0f22eca99ae1324389da6e2f48ba16302a182653b1665243c9732a6a28a355c5152713b29416d312ca03f966929372b203b936234b98b713e4dca8a4a858bf15920c5184ba26264b28a522e4ed0f)
(k 8 33 0x1ed3926213b2866043f8ab19a4d88710b1641dc46c9b17a6b89da462ce5d854854932544c494314651cb326218f0b2544c586313e14c4394328c4e8cd1565542f51b0bb35c28c83262132d784c92326a4ac3b8692cd1313b1461dc89ae60890f61bc348b513e1fc4d82752b1561eca344c9895728222c5d95e17a5f85591b08e4c45fa2e92889aca24a1ae85a5e12b42c8d9431432a64cc9185915e3346914a49c4a9312ca2cc8b96e021cb30a926c5a8972645d88594621e9a8599552dc4744d8a320c2765ea8613644899a6209b46ccd17e9292715ea48898578bd2824bc5a8b328c59cb70ee45d2105793b4942fa85a3a28689a6e0a48b3246514505430d74cc45a4a49cdd953106859391464c4484236549362664749b94324642cc594645c4c85196635d130773344dd6514a2dc8f)))))
(br 144
(k 1 0 0x0)
(br 84
(br 134
(br 101
(br 152
(k 8 30 0x2ae4cc531560f629a09a409361642f9612ba3095314612e358b313323c6245992b2a65844e95d10a4bc205651f41843e8b307b5645182d0228e80c47d0811668789d10f266204610690dc3903da3a4a812a25c5d0be23c69232624b084908f214268790220d245c7d0bf0b40c55d1462046f12b151256999372be50c938999ae13a5f9192342a64cd472d2574ac8a322c4cc27869125274585633021514cc4eb1a59421e429371a55ccc086b2a6a685596631ad08822662048e84ba2e388a184a9ae288ab94d27663c4cd2b5042be999412864bc3891914645c5990f11649895892a660beb08631262cc4cd4324e2fc288812dc44c2b9250a22ae8e96a1731572ad333361249d8ababa12b5cd9112e2a255d0f0395e44fd411ae1ae5a8bd9574bc5058924e0774cd5f1574dc0e628ca1a6643c3e8b52fc276558bf10a0fa198693124d84cc4686e24c5989989249c519371164bc878b5464a5)
(br 160
(k 7 25 0x12a010881272559461a47d11a4643b87b0fe23c4581b9362565f94711d2dc14c93052ac65984ad632bc23a29829561292554b39372d6c988e94d2d23488ebb6322584bea72204aea66256119102aba661ccc092f5dc2bc4ad1d0954ec5a9192ec28d43)
(k 8 26 0x27e12b226a8a4a50c9d8a89167645a95d10b5e422c691256f42d4c895729426e294b51c444c295512fc2a25aa4e45c3b2899271ae645330571aeca8ac8a1a4e8c8604570f6276999170a5264349365244ccaf17f0715cc5a9892764e4a4a3a07d2bc598ab09209990f1c51d226694b592525a2e879071544495810726f44289d16a15e25c4987710b58c4cd1d22610f254390e60e24788504922c2663b87910a1ac4b88225642d1729408b2944f49c2ec4c8b70c2494ae87d3023284c88f11724c4ed5d24a2d44589d1176044287f24e1cc474650f628959099a2651ca185a8f612f2acd70ae09b1ecbf0ab2741bc9f9762dc4fc969333021fc39aa61ae1ec2b977126604ac94355c8107d45561)))
(k 8 26 0x5d84ed130854cd250854e45291713350410a92a1618428c710b3226478524b3216348a08814b442c9da5e092a3a4cc9890f11d44c851361ec308429021a46b8774ac2cc9799a21628c8996a0930ab9665048c97b0f628cb393747442a66594969592a624a2724992f4aca19272762041a51319a4c844c992861eca08264472cc1848d1331a4ac98113b4c45d95e1664ac2fc156504afa625988d132564a185fa761442cd270e65244088591e21c8790a24c4ec8599a24e968529762bcb7))
(br 138
(br 135
(k 5 15 0x8cad65e4a49912622fccb15a0d706a5cca484f5443125254b4c5250cb584204cd16e47432d17)
(k 8 25 0x11e3488d2a62cc9c8ad1312dcc8887132204b08cd0814b44dca197a14335c3d95107d03b9664687b0ae658a18e23169d8af9262fc5b8990958864dc4f8931412cc4ad7325e5781aede8fa5e82f45f9364084ed2b54c0dc8714f12b24c249374741ae1ba462e21dc498af1665448b88b01ba4aa081ba6266aae24a54496a262b2125143204bd0814c465829b4289854cafa622651d11d4e4475410711324a83ea5e2ac2a289a5a11a6b8569260fa5b9461960ee28c2492315e6b8990bb21c5b9270e62fc1bc92a261968b97b19a28819aa889ba3a19a4c8ad1844955914316e408898d22a665453c95a3a16e4750b24a48c408e20a98e26547d5744ad1714f2160fa938811253354103897a1a45e51d1660d2b892707d464474b712523440a360fa5048d85b9412b251c9f9514741a527147624b08ad11b49451d3710224a899174c47f))
(br 140
(br 160
(k 5 16 0xb72a632c6b9652c2196499772ba4c42bd43131216614668b32a225eaea661969385ba463328d8a3)
(br 133
(k 8 26 0xa791d27e52ca48872361f56124614aa18b502accb2ae59c3e88b17650c5994a48d510c7a3a928928f62a251850c2f56132c9e94b2e24943ea261965b8a89610fc2941965ba3a268378d22b44744750f07723aab856aa648c5182f87f15a1a4b4a264fc4f4a194a1965b8518b54b453ca5a36c0835c35d8f2d6332bb9af3424d45b9961a4196a894b44c54ca18f6ca86586b86b8bb15a65902176528a3116296598558bb58432c7b0ab9964d84ca3a5245bab22c22b4cd)
(br 145
(k 3 4 0x14317324e52d13)
(k 8 28 0x2bc4acd725a2f4b58b095a28c0e2478a3a62204be95d25a4d4b592527a1ac132a58b514617727e51c9bac29984f59b3265fc5e8811461ec25b162ee2f4a387b23abc89993645c1266b92b16e1043489d1465cd251773421a56b43ccb14b53c37e2bd5727ea181bd312ec14a584bca3a22e5796b29e50cac8ad11e2049b95114621c598d754c14b4c4cb46c26c2b4b333431699a4e087936388a332a564288ab04d11b2f4879022cc46c9319a2bc2f45692d54435cc5a564743165e8d711e5e4a79670bd5c48b8b30bd63ca193513a1445782edbb13a24c9f0c097aae857ad22863488da7a5644684d8bf16a134568870ee2ac2299513a1544f8692052516522e9885e8a18a3943584bba6660443c7f10f4f45c54f09928c2ba5289254c2a65291d27a2b4584610f61a4b516106917d5910f16a9888e97712b654a78ac9662341aaa221e15a1ed5111a54c9e8695ac0f61548111a2bc8e9511171a52532d13))))
(br 142
(br 133
(k 7 22 0xb31692822e65a49b92d11e2f429541584c28b713725cc48598a312e1cc8793f29e5c53d32c196389652762f4c58d746c5049b84c9ae5e5490cb11e2d49d8a32665a49e8852a223432d4117a21c4cc6919a1445f4d7494585130cb13d2cc6b9330b729653d612ca33aa892d2924dc899255345c559)
(k 8 29 0x26646c46c5b8b9851c8da629986329e2e6c49963125fa2e266af899aa229a46cb311b28c4c54927203e9966149e89b0cb4cc196598f61965b85995e22432cbf0bf1045e84991b1c50f28231251865a9e4ac46cab49429e9892b2ce2fcaf93327235ca4951166a9832a6e2624cc9ba7629e28e9999726e264ac849a4a5949d892b1e2a2af8a89462a2dd8ac8d24f4bc89db0e12651cd095914a4ad852a645c494a8ae21512f4584cb26e54c8f099ac25457b030ac2968958410a24b432d312665c45854f46c674389612b22cc9b94b2d29ca2629e2b2929172f24f4bd889a9a24a428b725a5249b8a8a724bc9f8a78b09816249688b2fa5245ba365c454d412ae5d927))
(br 137
(k 8 20 0xb893130243c3f85a95a2cc2bc930579264f8a311e0ad1336bcaf2c22645190a13109b2c2409711ec9988d272658a5846996a889d85fa6257c99951166bb811a27846d5f13223c696bc51ae61692625cc5f94f32c43c8b8ae302a183d8ee0f642840a661c46688795e0692bca193ecc85d9892665449d8af0d295852d5905714f57c6b93b27223ca184da9662c5792360428c8d0692d45dd330572ec43c3e93e24cbd1592a2276c096b17a48c4cd8f37a3350b)
(k 7 24 0xcb02fcd7524c588d93665c9fa621232962dc9fa62b9898a862ec9b92f0b74cc6252b0cb05735d610cd53ca08989230b34cc9a95932e4dc95943176282a79612bc43c8d97a4ec50c14150c7f32a564a58bb1431248786307d176918ab35cb982b5594cc51822c9911e5a89a85d88b0c64ecd721c504b30b33345b86590a8582b8998cd29e1965994b42c44885a921ecb988f14650c0823ba461aea08878e224c26d3110a25648caf16e4e551))))))
(br 160
(k 6 21 0xc69852fa4f4bd9652d654c474cb28645c52caf1175dc4753312f49c5dd5d0af4546686b8b316a8d8a98c2ae64cc9596724e334498af2fe2e692a8a1252cd23)
(br 64
(k 7 25 0xa544c3b8831261ec9785e9ae49c4e89f04784b94a22c439530f608c9385332c998388be2b497852a3648c4f85e94624cb514525e46c459250e627c4d9562865144998e11326cac82125e1dc3c8650be1ec439271ae22c5590d13e2082944e8930f66385713e4bc938fa0b9a8a434a994a14c49d3304228cb392b24624cb7)
(br 56
(k 8 24 0x8691d24e634ae99646c5e839913166c096b0cd9968788e8f6454b392511329e59c8d92516e8589b0af1664585e8a523a5183991b2ae0cc1f8510af16c4b8831f42265e8cb2362b4930a512514532caf18f28e8e816cb523c2f4411131f42269298e0bd44c6592b2ae5184750b2dc44d5d10b4bc32d2705bb0249d1515d435510d20b522622ccb24a2f44f89322a25c32c295132bc4d85e8a528c35d2f12f2968e84d98e22e42cb70a1996295950d706144cad14b48d71)
(k 8 29 0x2bc18e4b5132b42accd0cd21e4588ea5e28c2bc44d2b11332c96887b5e2666bd1d1af2dc474958727142168eaae11d2951705baae6bc9a94926e1b4929430f62748b13323a16689a9e12b4bc42d4f4344343d91349c15a5ad131ae22c5b87332652cb097711347452d3312b5742ba95a9e12e208a2a86196938568b733442d2f0a52ba86aa21a46111312d0af0c0a3a5a9332c2166a194b24e2acae90d544978790e622c6113a296b889b2b246c208690fa28c6504e89b6043e825a898af18416d2726a5a42ad5909b104a499a29e598691468a8bd))))))))))
(br 133
(br 108
(br 142
(br 131
(k 7 23 0x478b39460b75047d13e1c48982a49391e488a2b1611e3d8288ee0fa868d708f22428ca10479465e84885e8a128cc706b9624343587d232544639210a291653c2423998e5b87b1211c44885893e4dc1624194223c3181cd4128c1cd130bd21a549361322a4cb)
(br 141
(k 7 26 0x15b6149a90f22e06f5056f2be32eb49772c632e658cbb162462f45896311e534a596916e2924dae62be9393b26607724e1cc658a32762ae4da822f62aea292d34a49c2e9752de32cce9255cc56d6d0a316648d5f2ca0d7505690d74cca5a6e16f495a91791421e42e9632a61cc26cb12665c440c998dea7850912163504afb2206f5f42acb743438921)
(br 144
(k 3 4 0x29e50458913)
(br 146
(k 8 25 0x514ab4ac4ad3518e52c9116921e292a582aa8a4d8478bd1f4246a288535c326a5a2615714644cb153c105750a2ab2a6823d4518e4ac269134cc5249a9232be6648797d6c45ccdd9a930e614b18a12ea44c6395726643c8b94d2be5a5791494342cec08a49694aca69ad29625632c2de91a269a88f047a6a57c95a9e13631c9594521a48d335445149598f21a4d4710639452451914529620c6b9034ec2c4378cb13265c166aba4663caf97d0a128c9d94d0c231c5a8bd0e29b858812c992cc3383793515621c518b523c11eb78f61b44dc850a91326585a8fa16232c2a8264d72d4a78a3232a28b79371622d4439450fa2a41c9421575144797a0c22c4be8851452f45a8a91425b83985b96667c9d96331d41)
(k 7 20 0x1565c45b814f2dc81aea2154111916ea881228c95928a65ae207d1228c8e210a4dca088d2842564887128a53cb785baa248c8194b2644dcaca9aab826d5716e166bc84d0c61e4479195242947306baa2604a692726e16a8c861292868528411426384797a2b25f4a994110e58913)))))
(br 134
(k 8 28 0x1ae1324d8b515113324a4d91725e4b43489b91b0826cc9789916e93896b2a17428a9da9258846cd763c0490d11a4519622a54d08245d7d2261543e86b83c85890e2d447a5e4844192b0de2044b8589564fca182cd4544c9d89d84ca862ac9f9372da518c711a2e65b90702ccd13022a52717144c3793b12e0d7264ab0812d4a4889942484cb12522c0e64b49f98113a28cb193712e4853b20e09f4ec28d2b11a25c28d2111e41cb113b2a4264cb0928f69384c9660ab264588a3286cc8494b107d5151326c2c5175640b728a5aca195756422d072664bcaf9691ae2ac8b91b2e22b2a4932b2919)
(br 140
(k 8 29 0xa310316e22c5487b50c438911661d42a21ccb09022dc1c8910ba654388558ea2b4584b3113234cb0b08cb18e6b43d8d10e24093608116144ccb242d0809750d451611f4af92d18e4fc5a94a254488711a22b4a4b121662d4918b71a42d43889115a4cc55c8b22e5e82b4912c2344a894941c6051b02952129ea29330ab40cb08a90529a2226409570d22dd5d12146ca4afa4bc20ebe9210d220c449751962ac688ad16a2a496969296584a8a4a0b588d28d1307231c558a29215843e89b2ae2425b89aa3628a3485b97a1c497ada17a29e6586920e574a8ae224641cb795f22e4fca793526e0fa518cd996266b392b5042aca284ea4a5ac4587d03091e8d89b1121e41025a95227c5052f0a214a598692a216a5044bd510a56256505594a1e44488b58414a6586f2449182ac928910c2659650fa22d7d1451c432d7108d89b23c529231664bc4f97a10211652a0e2665684e8ad234d7)
(br 146
(br 107
(br 94
(k 6 15 0x1350912644284888228a258971a123c2cc999162463e823d4b2be25c918ba0fa1322d43da82408a2a4211e4846922616625d03)
(br 69
(k 5 18 0xa28a91021f42a8412c22444d84094227c5585a8ba122388488d24ec42907)
(br 88
(k 7 25 0x1351ec20c912741664e8ea5543188108a134195071421564784796a11e2cc2f92b29227c3188716a5484d8b61512a45506f0ee2041948f09d20c8388719c1364883d9561149b8611422d4418da11e564838ba0d23885989a8f616c388a108726c3092b13e4844795a2b22b2599632265044c88f0c620c548fe24e26c9592d29e4ec979932822049b8832864b8b583291e2048d92b1492b503)
(k 8 31 0x26e2749124620417ca10de0ee208a0852c9984d11ca0955236408a1122181264b32465581ecb50ac32c630811540771043999502a46cab2fa1142a9521662a47d0971222647f0530a11325a9060fa1525a89d0f6438418a92662cc9b0b527c3890702ccab0b34dc990fe21c2289f10625cbe89d214156658551522144e8911361d48f0a49661f48387710623c4b87f3621ecbe89f0e20fe5a8ba0ba236a08b52fa34844cb5236154349330d61748387107723c4d88713e2cd2109186f10e524958a92064886112e2843f91b0912744f8b50d223cad))))
(br 137
(k 7 21 0x2ad4b246195264b098e5746589d2d22aa2de24e9a9622b44ad5110e132a5899b320ab4cd8b28616228d450b13441365598e0b11792c2398a28be2c21088706226a53c5109aade689431424c966ac84d8ac8f62b2599792d2166519612766644891709e31c428cb296be89a8972d418e245352f407f2c44e8a926c6586892b2cc2a44499115a3444e8812fa488d22a22048b93b1962d47d)
(br 157
(k 7 23 0x5593240c2c42c4565332864e8589461c44288904e8de4885883a93a2445191627c50c991551561b8a18909466385095207627c228a91461c44295a09928c9b89f1121c436855156102399210d2244568d64d8b50a0b0252426c911431464cd4526e40c3897a0f62dcad89f04331c9786915240c838b5196688ac85194313a4dc818c7504418a10aa1c42e89f16a2a47d09b93632c87)
(k 8 29 0x6886b31a534c09322acb304c966d28391062823091b28a554c58599550d232ca2afa1328b89a92e08f0e24cad6065264810398a25e8478de2844f9070810ea1a44484785320e1147b0e22928d840996214505730612925e814c9d2dc23c548631bc2cd2d0b71552c45688513e344830850b323c658b717a2b2c299b0b34b41cd6f1cf5143f9631064c9360b3936a086f2565748b92f29240c2e9331421362a4be937564418b51f40e20ac3d8530aa27c4d87f28a2843e8b51591944297d2421d4b320e1325143e95511e26eb98832fa26cb189d32c3486f16e2964dcb1a362064089a88318c4dc4d85d26a204839632f487))))
(k 8 28 0x8f17a27c639531161425584ba8628c5053b25a1cc5984d85b88d12a2464e8ad1a29392d2ae50c8b8b512e27c479532364ec4592f15628cb113329e32c4789f25a25c4194327606a46c5088911e5a83794610a5985986f35c41cbd0a09612b2c08852de28ca789722c41cd122e528ac93f16216aa286891750d13113266504b794d10a4bc658c71562dc598a097ab88a286ba822149794912e2cc9f93b21c344a78ab16a21c3788f0a792eb586890648d35)))))
(br 104
(br 137
(k 7 23 0x1430a1a6e599965cc2d863a0e4945a89b8ea2ba4e8b5863a4a3b856a9a5844293b05694a2243292713615a639253029081a4a54344b49097608c8ad54492886a42274cb2765cc8d0c7132294a1051a4227428d0d2c450c838839435444286924a48515)
(k 8 30 0x868b5092a821b50921fd251124c828d590fe254a193732a31c5d981292a88a915a4d8438ad48450426c54a4a5549096d62449c548aa48c484928a90eabe8ac94d08690a1dc9990713e184aa88913a2d53b12128c818434979615643f8611122d4a6a5a112548969664dca512512118b564448a926c2a84c8d214abe96d2a69e82a2a09792dcc48c70d21e4b48b35942822a5252a22ed710b48c71764d8b30aa8a8a492f0a79374944089d2da4ac2a50d12d5449b07e1022428691524e23c918b32842ed0707b1dc1dc9094a21a455032c41151522543aa8228249c5486122a50d2d13a1e446a76224b494926e2ec598b51f42c44c94d2b620c4496126656422c2d5252669389d8a148441ca50bb136b284849b55c49d2d0a12a535056412c8d8a52461f4819321329a9665e43c88949c5a92128641c3d8469162422cc9b05649a90713e2949593293a5a2042cc8d9521365189298e48919))
(br 140
(br 144
(k 1 0 0x0)
(br 76
(br 142
(k 8 25 0x35847ac213c1acab0da14a398870359221225cc878871ae545570daac85a8fe1456d49f9872829a8ab9361452458912d1962ae5e96e1224d49b8770d65fcc49750fe4fc4f8830f22d46b91324622c3f19a31c26e9182e8259226285b1711b35ccbd0fe33411eac93326e35cb507217a1c4b7095a923789593328a4dccb1371cb62c879614d45cc3595b1165248791732e4ac6b848996cf8a593521e246a097112b32c66b1207e638a28c72964d5134941569191306b1524d88319a1cc44c4d996246cfa0e2464dca782b27e55c5b8659520a249486892a063583d0f241ca3161113156a295116e1c43c93f06b54c44d6f21a27c97)
(br 107
(k 8 29 0x8d95321a32e4acac95f2e64f4295410f22822952f21a3b89283b94a968a4a865445ac929510a5505032265985487123c2a42098a16a4b88110328254c8696514a4189aa0e14a3142745988303722c294b512e3b8a091e14a898a7902558548ac9661b44087f0f24d81cc1cd590f626c969130f2174379221fc4f8972a223c528812b440c2b52d33428a4082107323c528558c2226a884e8f650c2948308f40c388790a52ae1c41c54303892d40c8f25e4cc25c5597b0ee43c9790611eb88790a191e1b96a12e44c871030ab294418b993a06e3988d0565741e82445d2a4308549591e4b31032264bca18232661cc0dcb321eb58308479223f86287326c1521cc5983ba6a0e4819222744484d9021843895a6584b8b508f08f2d48b0fa11625c9592f26e5286590e1524d828ada1ec2a4ad13e0870f61f43c88d31a48961073594388652a222cb30812a646d230cb12e23c9288144cbd)
(br 164
(k 1 0 0x0)
(br 160
(k 5 14 0x67c4dccb15628a32c9b151196a7843a564f44cc8da06529251524bc62943)
(br 129
(k 4 9 0x16a21aab91b294544b3246494b8961)
(br 52
(k 5 13 0x56959159494308971162d65944954521e454cb2ae6544b4cd2364bc91)
(br 137
(k 8 23 0x2ca3142cc638b527e54c9689b9232a653c9f9465b457d3d099a6a63cb695f25a52c56b7e296d48a1a8a25c29428cb35441ac2b8652e228a5988115a23c5116126a9297a5cc1663bab220c5445152514a558ae8ac8750912acd495d26657d3f17a2a69e9650be27e2d42f55d5441cc28ca512e3144d8408ae6a41e8ab20e9684f4b2a86274b789bad62ac5456106f17ca9048a6a1d42f89fa5a8a89f84f2c2575451614ac256a296f18b4d52532c1794b4a5981286b292313a5c4628c724a33461)
(k 8 26 0x5648691b0629698b246104ca98928626c20439951065902c589b0be48c4b4c71432b422cb30c714455ccd0cb6540ee28856ac2ac85282cd8132c4d90e09b18e45c8685b1844b95910228c629431352dc3988226a188b587e1335444497a49545041c30996204b385f0ce50c4781d14622c6391b14309732c459072f46692f14555c3f8a92944d922086ab23152d5c4072659511514dc9e91b2e617a9997124a4bcaca9e06589d23631cb38cd5144d8a912e09599631c9f895246a293d2dc838868b62042f4a32949787d24a5c471))))))))
(k 8 30 0x24a5e82d45c45c5514cc8782aa7e27ea089994116a53c4baa6434cb2468e848c898a52f4868610de274399152a22ac6593341c23c89861196434584c521e17a488b888b20e518b326c26a294cb17a5748d04da964fcb99510d22ac811331574756513527e294a58690bd5449e90750c4d44d48b9435843492521a96883925246a48348bd13d32c4b96e0b332cb08838b30ab90724a1563488d146488a89665046289b32c4ad0d474a189d12d2c21e48a869204524b75649791b037996494ad02997a0a52822344cc772ac3f88f2862c26285a97a0c62ad2532c32ca997611d23c39a461964cd13065a6648ca187f10e33823c4b9372f48b0b7a4a46cce8479220f2b0a920cb0512f5610bd1752d08d0ab244b30919022665e95a6b82cc174359614745e8479026586b8971c44f8479761ec8b88b0fa1021a4598a5a3a9289294621c2ccad40c474cd)))
(br 80
(k 8 29 0x1122e224e4ec5e85f4bd26aa2861116449360de488b724622e5288b8f224a568aa95f14aa784f5171221a44d48b0d4494d70ab9171251d06b927494b50694cc1bc5f525504494092528791224358923a2c85049b17d1072823787526a26a6585518a1623f88d10e2dc2ecb308928c63a4a26a3c86b91616222c2246f1411643489296e1969384d91a4bd3b044883495171614744884b90d09e45c9788f24e52933092996224b556432c8d92f2764349e97131206f5645b93d2e2a788d14345c2954124a4285b88e8de1a42acaf8a312e21c8da4a0de5689121e23a919330d72d448cbd2d6a483c94f2262744094315a32c6b88da764bc47541256434998a0a4a49c71)
(k 8 26 0x50414148cb794f2d6a6a925e4b891d04da924588e89b13313323a838ee8d93522e112504999712d64d4a28b1ad29285992309d0910ad26c3b8bb1bc459612a629e4b9451334bc49c87097a4e86a924745a917564236839252dc5184949b0ee2b42c92f2a647426c692364cc2b4d74ec24a4ed4908341c38a8629e46caa94321a276a09330c25a48b94a0bb294558971362cca996126617625c8f1462dc5053b15a45c52435d5949446c529792925b483ad220e20ea4a3a968ac8532861764cc4b83d14a4343c9534b43088f12520e49c3896a53c4b51744c23c292928b349c0ea929ae09b11d0711348c12d411234d43c92b11b5a444ca3107474bd)))))
(br 139
(br 101
(br 128
(br 137
(k 8 27 0x2fa2964f5652aa3145e99f31a14a5a85ea8e24452c62d3d2aa3d8558d215646893a3224ea18aaa7e54cb482b24b8a12acd88bb15250c4ad530da26c6299f2aa2f53908c959142b292b16b256be94330a4fcb49552e254d451670ea232514d49675844697114550c5853f0d214a9c8938ca272a99732565a4711451452454d135179514628a92f628a4094327e66c5e9532e6554b4a762d25f45496543431eb494d4c42ec5a94d2c208d5545a9565142356916d28a3148c95916a2ad530a52bd21)
(br 82
(br 87
(k 5 17 0x418730365ac9e93124252cb98631562e64852714f64c1cd0310f156548bc9434640890e2a28e660d35)
(br 147
(k 6 24 0x28a262ac93d34a28652cb79872fa64c9d8a91563642d9552622622c29eae62628d8a285b4e46ed415945e4bd1654349a8ac82d9b25e48c9391414d422c8ca8a818b997b2d659c8696127652c95b1e15554d21)
(k 8 26 0x2d22561cc3b88f17e2ac418b494543c5a5534c45a4bcb2e2e25149c9795b459555132286be8ab9453264fc514835046942ae1ba9a2244c93914165caa93f53c4e54b0a28ad0ee1525fa62224a58448d94e49f9971328181532dd734c48794b14350450c9b112262b48992fa9e8bd10d14d50d590cda864c5210be8b5a96234565391594ac264d9514aa84ad45272a08479262a4c98ab4d420c20d7b0a0961236a997321a21a958152b9a9a97855a8a1322dc435b416e54c731c42343b1212042345b87334a4858304b9022ac411531522b8419452424d8b684327a244aa840aae1b2a29790734e44e4a910f24c5a8879212f45e5410bd16a2dc2087643543143126515354ec5e4ad99b27e4f43495928254c5590325663d19)))
(k 8 28 0x1cd3d242938b9a824895915b0992ee49cd9a364fc958a0a064649c92f12f485431272561a49785b32640c7d0730a949c8d12f14123d350a3a36c18478bb1421a48314143440c564628a1504469b326a4bcd19932564e4909560a1af62fcc596b30e66caa92b27652c8d93925e938e8b064854508326a49c531450c546cbc9350a628a86939156a685b8bb2b640c63055a5e29a868ad1795142dd1b11b28a4d5431411f43a8d92729885b8a1a62514234a1ab2464c98a08ab49c5652b0a1a82c185109920612cb08d11d42e6ac8a618c28aa18de1434348c8890e6419210a79472ac5e5432564ecc1855a6264c28a6a578a2846d4503b2f43486521a0daa085fa424d88f0912acc99262b217462d1926218c9592f0636ec9e92112653553)))
(br 138
(k 3 7 0x13a2b4992625648e88d)
(br 108
(br 86
(k 5 18 0x2ca1a49d91325a6ecd29393125c45095915626a9091b0e22742954d)
(br 95
(k 6 27 0x488494c49a10fa1c4a09221794f4468711a4245310724ac319390a225c89845474a910624c868951a22dc5a921)
(k 8 26 0x3923a26650d452362444294a534ac84641796e988930e22365088c8b5112564a09671424f52d12a2642952b0b72742dd3b24a2561528c8ab820d3d23224d1d11213a489270935844085ba8a2c2be9672765284c51d49459c2a5252645e44752516a20424a4894b2565845a877102a689d11a2dd5908d08d294959422824c40bcb7276275392ac0754c48e92516126446481142559430e2898276a094f3164749389da9a43c469612b211a8993125a4bca524a9081cc9296e3e8958850e6194a288f13244cbc89513a20455943232534b8a1a282514165352ba5c423490a264ec28aa193327654d310894b45056714226a328349651124b4b092f4f45054d0fa5641354e446956464d88910ba624ce92b25e1f4484732621c45154d16a8e84e91d1529283989eaa644ca19321062a620cc09315644ac99a3a262b88a9ac250c4ad19434af)))
(br 104
(k 8 27 0xb8a7214d2aa9884ea725155929424879112284c484e932236634bc92b26253d4114149c9e826caf4942724d85d0de1545b87d1425d89e9792b41a4b509b0992bcc497d0a1a1aac89c8c22249e94f2265c4938b521e5480d2a6a4223cbe8752e2504578b50f22a49112f0f65c43c88927249c4f5254b42f21654114a4082a499898ad252879132b28a09211834c4c9927266204a296525a9a8898a196b11e66cbb92724aa28a1a822a4cc8510ba1d42b57d08f1a402f514a7869282a186b25e1442e8951064c4af0488af5655321a16f28aba90f3624e44b89b2e25644cc2d4832dc2d4a91431745050d1452642457d17d44c1dc418912bc09e244732725c4ab92f073564ad29519)
(br 62
(k 1 0 0x0)
(br 166
(k 1 0 0x0)
(br 160
(k 7 21 0x584b289993a23a54c9931e13abe89895631e54cc512716c4c4938939322c2a59815e458589098a0652d6f0ab9525bca99813124bd0d0a5302a288e8ab95225c5d9970da4aca19454e490a324b4106b98bca062749c8932864348d9314942744cca912252c9896f0a9434a29670a94ac3a95e30646d3b)
(br 134
(k 5 20 0x515432721450dab08af49c11a2bc45a626543c89d1024b46296b27e26cbe8b52ba23aa2a665c450d81)
(br 140
(br 144
(k 1 0 0x0)
(br 142
(k 7 19 0x5592f2fa08f266b08492945e5a307115c2ac650912f42ac6907126c5788d0488d62f44686908a43c730913142946285e9250ea2d423cc512e0b6be8af25e24c9106bd6115e62d8f07417a44c6b2720b42d48b0ca1644b8571362bc712642665595b12244cba85bac222c8792b25e9884b8ab08a5e4be85725624c5e8b715e1cd8917d15631423cbd15e2ec51)
(k 8 20 0x879362c213324eb08988691265aaca1125590f2944cd2f09894a4681792f24416f62c8f2f45e44e95e2064e4a593f112654399752da4f4489592662729392d13a315530911020b616a54c9c88d23cd084894a2c264cad0a910255a2616e2f4ac8a91122745857915a2b2274ab49c2a449c9126c22423c9d1642f42ac56a2617c41893136144458b713ac48398ab2bc69cb6957256574b986f29e15c5152d1842745287106b2bc40ae22262749c9450ae4bc349893422dc229711561229a98a4c82ac9788d16e2bc4f4ad1521142b49d181684274c51595c4991391857d)))
(k 6 22 0x6925a5a5130f654c458832662dc98879052a3a6242ed134f42f45f09724426c9e95a15a5a89e8929125584d8c217a6289e88d05e4c49292f2bc6249d))))))))))
(br 129
(br 104
(k 4 10 0xa09194042bd3917e4c4968488af4948d915)
(br 142
(k 6 19 0x18a1262c4990f65f4938cd17d2a44c43788d19a5f93b494528364bf1122543e97b0d649c628970f68d8bb15e09126a928c52622623d9561564289294215252d2f)
(k 8 26 0x49cab12f2ec8f18a48c9a8bd2e61cc9d967132132569192b605f8e6364a99271624cd4344c4bc7d09a95908f244264d927e89866a4e534335412761132ad312b62625d86ca3612642a4a28605491e809452d28d8891323645045e9692ba55ca59772e24d43b87b4644288d2764582c5250a0a4e55c459431264f42c4364a58550f6478894d48c8710b1125264b52445085a8fa214404c517641822c498bb25e1ec9e94b276334a08890fa665251325148da5a17a2c4628a10bd2645da722860558910f6479530e2624b093b2c44b89f12659c50cbb0b12fc5687d4c4428bd1324e5150265452a65688b1424b45595924a454a092f162214af0ad0ad2722bc5f88d9761692b48d9562364c4a909313b20d2f0aba728ca0225eac83b91917ea0846c9788d53c9d94d2ce56c428ad16244cd913a4b4a5)))
(br 93
(br 137
(k 6 19 0x1622044053b3022f42c97913b2d24485f42c42c5934ec5658f09b5ecaa8408bd4d42952724a5685695e11ec0a4224a96840a321423262153b3024b4578670ea1f4d121a4742bca9)
(br 104
(k 7 18 0x26a3c8ad112464578a926c4d45d2a624a454a990108d1528691b0b222450c8f0f65885888110a15e8c8890f623ca986e1362c448c8f2322b4a98aa26a25846d4126223446d2125a4548c86518e54c690454ad10a2a53b2321dc478af2fe4b42bc4292d29e2a48cab6398469351f4594bf)
(k 8 32 0x3c87712655450d3d26d2129a272276b48bd2465842564856933218c919271562f42c5390c716449877295010b705896e14d01139454399351230935a49a94122a16239a628d8bf0f614226c850285232ae9c8930e6478534b14b40b520c5e87340442a5e12b050a728d8478b110aa68aba462fd0133426c9c8aba82868504b710a23c9c8fa26a15a334908733264f4a99154ec5e92325a13658426d0d24e2d42dd214c420c770ce1424292f045820c6f16a40a024b49789304848327231c5596e22c499421dca50f625a4785b85d26a1dc3d96110a4e43c8fa2fd5902362ac6394a56a026044d88521a1f45e92d0cd23c8905e8b146cac92d25e2d45b9272a41062b28684d9452021065550d2c45496e1dc978892bc0a1ab29da421dc4994b26a48c2c48d89d9234c4a587726a9c8a91122fc3e8cd2569284ecb74742a4958578832dd19)))
(br 85
(br 137
(k 7 29 0xb136414226cb986ca4e5fc8ca025c49286713a23c628b519a2c43651d1224c88114a1629884d4b1142334335011261424d95a1454053b1612f224a16cd94b41b249d3915226c629452aa4b44096514a4c50d0d918a1ecbe955266434b892d26223c549252142bc548c511e4c54d14d13924a1d44e8a51269a8c524e464294968a111e6c98115e47521)
(k 8 25 0x2ae54c9d87b05b8cd1222c49a94b0ee2d4a9276276b48a6ab24bc57a020a91624d9232b259ca11232244048312326499849a324741232a44e98b2ce284638af1324bc8c883244529b21192bc548cd3022449d931142474b194d12308e9424187d19a2a44d96e2fc8d8988ad2465888d89384189b58c4996e2c420d5315a1062bc910b733426c668ee1b24ec48a461b25f86695325e2bc7b4044e42c51b4544749d86ca724cc4882998e1f44e8c509c9b25f52715a334579152aa4b4850af1362145688119a674868c524e20c0ea579422c4aaa4a9584e49b2662fc9396724a142ac8d915e46521))
(br 151
(k 1 0 0x0)
(br 137
(k 8 30 0x23223c101265651025341c4a696f27227ea997a272b98592aa5685e8302a289726a2d4bd265250af20c2ce50cad4ec26ca11350a524a4ad190d2234508813644e4b11192f21e444895122364a688d14a4044086517e2d4a99a22724948502656517e27c932e64ec4294d099344468c514254c528b12745145cc6ca4a465311890b517a3145496f5646c9392a65349a8854b411e2841a422491232204918412f49989f26c1ec8310a162628d907354c276568911a22c4bf16a17a494af09b17a52a4214a10202d942184349452f46687512a274a68a50f25c44d4d111a4b49d9214e441824247a02244a68d10d64ecb497311a4b44051924a554ad26c3453111911e628b51b26384b42fc93464638832b2284c98b124253498a3a11d12517d5ac9b4e50d)
(k 8 25 0x13b17326650cad899a9a22aaba6225a55c999434843443b91a2146249309283d8d22e6868c75c4428492fa4f4959421431334d4b110a24d771691315c49112122a24a4c4692662728695b1223154109c9254ec938b12644e463d0d246b28891231411321ed2d2764e4528a11262145695215a0a1314a68589392d29d89c96914d264b7052942a285499a246568428e6a185b1310a148c9387356c48c770b14ac3145b8c619a4985098e2e649c6289115211a504852fd01061d3b13223cdc97d3325954333a11e5f84ed4322a2653907b1fc50cb11392ca9197f2b64ac9a92d24a5149997a031962b19332562f44489927a24d1d)))))))
(br 142
(br 108
(br 129
(br 141
(k 7 22 0x13d19648c24c6595211e348528fe2ac4284394f2cc448a7a7223422cbf0b11cc2d589046a6a4c8524b357c116989251f421c55a4e12506e15624e599321622687907228431a922345292224a5ec6585286f49cb6935059952ad86b94f24e9583f94210a2a8928ea2565882cd7b0ea2842a56d24a9882d4a516224c3b8c613249d0708524e28cbf0b324a4c45f8fa20e2ac8d18f28e2fc9aabea086b849a820fe59927256224bd)
(br 94
(k 6 15 0x1252a24d441d5312324eb786105b2c441c23d2550428a9290724c1bc938f614641c4995144cbd8a5a5e0e69d92b)
(br 80
(k 5 14 0x4c81bd272d50d16248c2c8a515614a9a85591a1626b826a55996488a9)
(k 8 28 0x2442be166549224346b826a9294d272a886d1c444d710911fc990f21663a811c54ab25c469056c99494a588b21c1225494a0a949489885232294868c2093a4a4657d272a08548558a90ea51c5287132c2652b21a14d2f0a325e3e85289922444c8d07d2d40a94349e8b8a3263c9a99616a978a8a4a50446a620d732e434a7897a7a6585aa9a22cb393909954460d1313e4ecadaa606b24a4ac9c90d0a644c598869162d44e47d07d06b2445a941166208712a432c75126514bf06b8b61ec9d892a262ac5f92b11612523c4183b12f0bc4593b29a4ac5187b0ee2fc3688d24444ca52c41325580692445d16a0e4228614944c9412da684b8823c911ae589522564bc558895d40b12a52516a3182b22c5510721143a8694945458913555cb8847a822a8265255142969a93b25e48ca39711c45049392325ea685aa32234a98a55bc2642d48f0a324e2a49587717e22cb10c231e28c529472442d49310d32d07))))
(br 137
(br 131
(k 6 17 0x28c2dea893611e5e842af611e549190af49495858a3629e4e48ca6e0a3284c70b120c1cccb17e2a25a84d93930221521)
(br 90
(k 5 13 0x2a423c21d510a9434a2a4a296c883891b132508cb8c2135494acad22565282a5252c490919)
(br 156
(k 8 27 0x38973264196508390a22fc298730822762ad6f34e62c53d37099072c7858b0a4844ecbe8b111a86ada09696f544a113c1526585591a594ad8c231e29eb8a362a23d81f44d9310e64f4b982895e26ec78289624ec59ca30b12fc59c5998eb6886863b1e4f45f863166d78868f60a2c28aca429985bcbeaa223c5f8a93161cc868a78e221a8d8a30f6514d0981242c484c91b2a62e29b8c70c229e908b328a5e8518ad8710f6156b694515128ab39812645f5330a32fc07e1bca127652c478bd24263899a369a86853517d2c44fc918b7b5ea889ab8a0e45e89aa362a2639454944cc9287124663cc29352fa4dca28610f654c4dca59535c519)
(k 7 24 0x869264ac43453cb311ea39a1162136918735442b2869691969893b0a593f2d24ecab26228ca7a6a151316558714f426ca886592e285451b15f423c588891311a4488932fa514bf08f0fe638a285198e57c52c712765e8518289528c91b4944c46114a3021cd21))))
(br 131
(k 7 23 0x12250418ebc8a546ca8851b3a2366b839ace14a90852a9e43450426c1d4c72f649d1b13e434a788714a2449b88311650856d392bc5a83988685b8e626c2a44d926c084ca1e2a6979470a0a769b8398370e2a585b89a15214c908a146c2a54f15315e528529062442d48d9460d75042b8c61522a24897e658214a31e42a42f54116e2fc5a87323c11e282264928711421429c946246908518f60e63b83b9ae2d45fa3620cb1)
(br 160
(k 1 0 0x0)
(br 82
(k 3 4 0x14d16e9992f)
(br 140
(k 5 16 0xb74ccb30272999714355724a2244894524e53c979966245e923)
(k 8 28 0x32ca984943eaa23462149f8a33225c41f47513e15228889071264494b50f299850ab25244cd2105cd2b494a4836a7258865aa6868870c724432d4b0a996e918868b70931af43c5b94f3065084d834a1a2345b9522fc4349a9ae1425582cc2649b0ba8689997e15b4e4a293129e1369aa4a1565a84cad25884da7a2f44f44c5252445bd2b04da9e5bc448b514f21c9e92b26a2f52146c15243457c2cd8111e60c9b8d752451a362aca384da6616a4949aab61334355327e32e9585ed3153c1335ccb494930e57ca293121e8685491e604b7aa21474355911b2669084c8b115e22450a7226a91aae1492628d92b098933434b726a5644c5372422bca59870b5133434cb27a54491895a4a2452f06593317e2c49ba1a5c45e8911254fcb492110d54409b5450d122065a1a54a624844dcb117abc82dd7324a52c939352ae5149091b17e5a94f0b717e604a593524e2f45a8f22369e8a8a5648d3b)))))))
(br 140
(br 76
(br 72
(k 8 22 0xa296a26c518af10649c528a98830fa48cab0f215c2968991e18a9f8658cd4cc25a21c9e8a90721c4128388835bc4996a2bd0305591e314498a50d624aa28818ce24a51835aea10332d472a64dcb308311611e9989314648c3e8584cb2cc4d8cd26e2bd5712504f5145290726e25c49d472921e449822d070f22945189348cbd0a2ac252c4f8af29215e838329261243d84997a15c44ca32de55ca9a1e0fa32c9b8ab86d0fa28c5e8a52caa2a56226638a992b3163152f)
(br 56
(k 7 23 0x9a8b324a1a43e89b12724a5e93d10d41c2d492ade16a9584948f48c1443387d12641d450184cb10616c8f0f21fc4d94a25c66844c5e8b514aa2852a1a302a395e153544a087906b9135443e9411132ccb48252a440c8694a15e32c5712e3353910d4bc1968696e161246bc94120e2d4a78b725e4aca3897a1a4cca309721e15c9592321a9b84dd1336a6244b9331532ae8790d091a7211e8396126a4944b91340d71)
(br 48
(k 8 25 0x89821c8394a14532d4729221ac7889a0619651d275841669992d302ab8544cb3025d4c490f27eb882bd130a532c4585288b19649c0a2999524dc369452ccc48898d62c244c4696f26e31d814e444c23ccb1365ec4595b08b15656cbd91340cc48cf8d6524a290f0ab9529f9371614ac669815f42943153325655c24cb54d45845a87712643c9b865a264acb788325c2fa8185a847a668993f0b0956958c714543c43d374945cc5a8639034952314b2f64cc41d3925626c9b8295031ae558cd18e246628bc84cc6918a9c95125686949504266a89572565846296e21a4dc5592b08f41d2f)
(k 7 26 0x272a989c95631ca289981ba466292b18f1032cc19644c6b95618a8690f0da1fc3e89299a2f45786592b54ca2892945196c78c714440c5287f17a43c668af16a2068388f18e4384cc869231444392b05149c4e4cd67d510548bd08a55c44d2536a6349588919a63c8787f10e314545070f228ac22065849713d2569b85196e20e97979))))
(br 94
(k 6 20 0xcb1270b08a299845a462dece87b10324c49cb0a4a21c494bb12e4789b1234dc4cc4125e2dc87832d3312e1ac52d2516a8992b)
(br 46
(k 7 22 0x20e2de114389532725f43287b10e81841c5652540ca489b58423c932622261a4b31074dc5792b08f0a5151494a99072ac45896889a6652ca484518a24a30899a6263c9392b5844953732c4cc92a1e1372ad2f0a319625e109792b21f4a498120e868435332f24f43594b2722d49297115641cb7)
(k 8 23 0x309563797531e1cc9581952548c258139664dc87865a1a12a988489262ae2cc3793726a5e4959132f65a440c9126243c4949c88f4cc2cc9323441c87a5e0d232cb713706f23c3e92f2622a65b8931a1434710ab11e0a28689326e224a32c21160af1561392acb34cc4cd870aba1a585371375ec3590732c60c7d13128241d4f0899962c2999232564887f21e2ca5e44487d10e1345d9230f24ac23c8387d1c4499460fa43d2f06591e2c2558792664bc878505614340852d1265a8308412dca502acb308f2ec62a062d4b29312c24ac34a2cd392262d43285285aa2641c7124a6592f16e24a9b85aa1e1561f5490a89122dc3487d4b445))))
(br 76
(k 1 0 0x0)
(br 62
(k 1 0 0x0)
(br 135
(k 5 15 0xa329224a5b95911b266868c725e9887920e2144489319616632c929332962a4b5)
(br 160
(k 7 28 0x558b195318e21439a361569d8b31494c4126294a397917e26e9d8b72ae32c9888519a3151b2565a45495143408da725895126a49c9e91548446ca92ec32d59023c55cab1392c4a892d41cb6824a925342c51b17e2cc95a424f5230b492b31290871362534b0922107534b529616299862a4a15b2da5486f14a4345595329a524bd94b2ee1ec9d93327e51cb394f2b24ad03)
(br 164
(k 7 22 0x5d046d2531e2dc599590de0ee4d9622369ba62236b098909d90353c6695717a52c97a7249c9e85188b41c17624c5596a2cc5b98927231c4489b27a4dd2311b2140b72724dcb126a3145eb3a49c4888527a41d15121206624428894ac454cb)
(k 8 24 0x11b0bca36006b89070a2378c51394d45b92f24e4ac96846d7921a224b510a04d8b31e4be92326a8d92f08988da0647854ada09b24a8d94651c4952f0c52269c851abe24a0b52768da2628c979374d53109da365b82d51322428c558831162dcc092f24622648cbb24e4ad072c4054a4652cb49624791327a0e49393b2562265197110a4bc8382850716e494b5196a88a79392a249cab8b725e22c9182fc40d1325a22686a6254c40d4b27e5e4a292726e2cc26d071164ac5b962ac82c4aba362428989daf62729a854aa2226484d70b12bc46c509122366685e99624aac8909222724294b24e1265b892a0616697a66107224ab92f0b72d48693924e4ac4e4869bf25668c969352b2544ca95725e16a83ad25f45d5236240b71162ccb13625e4429034c42dd39226244838289964bd15))))))))
(br 151
(br 128
(br 102
(k 5 21 0x2048c82dc8d94f272a094d25635c1b93b18a2bc879522ec4295911241c568b1)
(br 104
(k 7 21 0x40a4e1028c9210ca40c548af0a29029594d0f60751432dc9d9962244087b0ee53c478b513e868938af2c4514658a329a4349597615e4985da464dc1322a4a50f64d4a58bb22a464879232cc1665798e2761665b92726e4ac5895b0f62ed1b)
(br 90
(k 8 31 0x14a0a940ca48a08d92cc3d9530a693854ae24dc6288916228c294b70991dd1b10607746d3b1755645652110d196264a08bd50c56852a6a09940c4994109327c3b8c714610349cab41c1b2529592764dca594918a5449a9072422f52b0ab2a64849f96f13d46caca320771665289f2a65ac5e89310d28cc994b16287859883a0612c588bd2362b4b18b70b32ecac94318e24c51852a564dd230ab09343432d031462cc5e92318e5785182ccab2a648c4b93b1021325e8bb0d914254ca30a33151b1414345c5212b22329a8ca90d43c27ca9a0e15348c8312150c1563188317a52c278418ee2869f8a0a762428396b11b28a8785596616b4ed0d32cd7)
(br 160
(k 8 32 0xb189346c818b310748c5b859a322369d8af13b4dc6381ae8d9528682953b4ac4e42dd1b25a5449a89120e49d4502a52b4ec4794b12220c8388da061429394323248c5146c8852b631c9b851a365989f98a0294ab2a43994926e57ca891928a236469350961ecb306e25c41893059a3649c8c93515e1cc4996b32c4793f13e50c9d90735c990a51521ae8d9272461528c97614a0a52a51b28a36457927092314a49354c44ac4ac65a0614a1ccb58870f62f40a91dca52cc49854a620772ccab87f262918bda6e31c294b709896e95a3610332d0709ca36434438a92ec2ec55c659662dc6295b2864ac388af18e4dd191840fa28c28d392a428c810bd5a4285591274641853107d2bc46c599322765884c4af40d15)
(k 8 27 0x50d152c24e4bf9492b614b2451920e24e5786590716e43852a1a5c43b8931191431cc3390735c878558b713e9d93708c8bd2ae524b30d72149d9711268d88a9032c46389186ba364eca3086a8a46d2b0bb0a5264498a327a2b45b89aa2a09e8a52725a4bda360fa8a99624c5197a24ea193706ba369d88da8a22a35cad97b2b250c9d9372bc2650d18e2c45642bc994ac31c65d155c42366b9431652ec95a324854f09ca569886b8cb3164d4ac93710631ca194520e4ad4d)))))
(br 140
(k 8 29 0x930d914a27e14a869322dc2dd4111e11e2651510f2f443d3310d49cb320e27228621a418689461cc468930b0a964dc4dd4311a544869210c24c426448a366ba1e16a265411412364389caa605d4c4929591328a8a58a08d126252c5b92116aa18a549c2d489135166494529b20b535d071350a95044894b2a22f683852aa621a8d8518b711e2cd592423453312513241c5293153c23c8392b2365b4449370a6126879211465e99611b49d231413344b49a835c9315e32cad937099292a784c91a5648a94b24e0ee83a8220e9186b8839524cc95aa22460ea8690226e4ac8d941166294910a54c42b2245072246c9212ac1a22d491a821d4938ad24a2f46688912341cbb)
(br 102
(k 4 9 0x12525643c9189290d2ba294b49232b24ad03)
(br 144
(k 7 19 0x1252bca10ac8b325a68861294408659ae1e41594ecb494917a4b46b97623cb110f2242f4658b12443453513b162294489560cb2944392726a2f4d913148c3445152b17a5c49a96927228aa08d929e294294cb41c32c8696d26a55c968bd10d5243d9930a52cc35cb10b12445353b2862d492a6604791a2dd0d17a4d51b)
(br 156
(k 7 22 0x11532d0d0ac94a9594927a6884695616154c5189f18e53d071761a229a365592362ac5da0635c2b2938a6a564dc3451b1321cc558d70b3364b118a54434483ae25942bc8a87311e5145593714546ca59332a23146ba820af3448a9711ae524a593d2ca5352d0cb4d45e923)
(k 8 28 0x2050d266154348d109921cb89413644185592621a1cc55946146918b10d91622344396621a5d848cb14c4065a0eac9452653d02faa6885196204389692e26c9ae8d8928d124e2ac65a2a0d732c8a8c711e2aca79072ca262a488d0e621e4c9412da5148da6a15e1322568692310d4c49e91511a688730b129e6c91b26a8188182bd0d2826c9231274548791b2621326b88d14f4d45d8ab1f415e8390d21e5b43e965086996204d910d20e204752360b12bd150af4d52d0b11321274d4a793b2b2524a288d29a6893308322a83859898a2a818919072d4454ab0a146c911032f40aba625490f2d22065196b27615215d5650f12e5c4cc9610e2534309965544c898a8a2ca96927344998891762aca5))))))
(br 128
(br 141
(br 107
(k 7 28 0x54c0cc5a8712722f48a95529217a478735945f8b288d2ec464a309c98112228c9922a58862a6214a2ac42813254caaa4e51c50877244b30be0ee9d8428a62da4384297e1424789c8d916c13c3b8b31622fc838731fc58ca1aae17e66847a621361fc4c87310a54c6f0969565a8b68ce1022da4c931276464a30491272645193b20e818588b50bd1c455d4308f49c9c9372325da820119572a640ca18731464c8ab19ac392d24251c8793126e2ed4d)
(br 76
(k 8 29 0x2f4529572be5e423d812da17aa188d31205e49cb722c3e82ba315372be51d2729655c5698963c2ae5e8ee2d46386c8db8b54dcb333618aa98628b514a31ca985e8b2a86599221362f628234446966a488f31e66cc497f07741c6395358c2824b5491422daa18a196e16647843aa61dc2caa0a0e1365593916a5885ed6516a344aeab61622f65bae216e1366dd4125a4e54d02cca3979594a995d49d0314324c26c628ab0e62441a8870b22244a8471421f4a3)
(k 8 26 0x17e1c541083a822d45b85a97e2248c94a2b4294a48ad18a2343c91e26e3e8839392866888197a5742943e8bd0a30bb2342a4b10b118e5284297a458a195d0f22244f141262b1883a7217e2e89e87d14a58c6242a543504710548bb312a08b8ade1e49c91e15f2ae67d73352364b58bda0e51c2ae98ac62ae57c6c8a556cb70b114a688ae8bc9895d4a48a19a21e45e9212d60a54c4a18d129241d2d22a224b1b2a14308f11aae9162cc6396362c11a458839624e450cd111e58d812322ba286a09630473444797f23256d6d1432b49b02f4492440c52926243691e4d88d0ce1625591611e3e816d892ea5a8871663641fc4d96e0b140c50871294ce8ad8b720e9c85a8a4a0e16a4e4bd2862e8839a22b468c2f4b30de2ea559a109b22c50481141292c48a0989634ad84daba4282cca90e61a4249391124dca188511a2845585e9365da4e0911372c54112d41c2a51914d1e42e84890a2245ad390fa2b4cd)))
(br 131
(br 102
(k 2 3 0x4b4a68b1)
(br 137
(k 8 21 0x43c28cbb10a142639191b21e49689518a156294ac97b1b266c568bd03488ca7a26abc9435944f98e15d4e4cd84da4e9b85594614218e628d915c1cc364af234294628bd54c2de294c704f86910e4ac9d95f0ca4d4a688126cbd12669d2d1064c84e54d0a34d4b10ae94d31c448d91522444093b32a5c4aa96b04c91a132a98571529a8831764b4908c21462a45bd2d1892ec2a4bd06626a448d92422ca28c5da325a85789f11a50c9d8ad17e2c4359370af2ecd1)
(k 8 29 0x55c22c90823d531532ac5882f2424dc428ad1531e42389b245270be2a2206214ab0d243c8c921272c583189c8ab13e4ec5da061161184c9365289d95757415322c3e8ad2441dc9b16e43c5d8d92423984c88b16b23ca593929a43cae9572425b42ac4dade116a98908e63657d02d53b2425d8ad16e2644890e0a522cd11530244992945095616a568b99622ec2ecd12ba21ca690624c294a090328609f5055721e574b39492725185294126e282224a312b1161dc2846d206664a18a3264388ad1260c52acb50a0956b78938b12ec2b4d12bc23c9cac61561561523b92d4d42d8631062ec4d4650ab5345e8aeab21564984e4a9956a082bc9911e3984788526cb1841a066b8c7)))
(br 85
(k 7 30 0x6c8c7256b286c8a15741fcb393761c26a6cafe166a988993e15e5181f8a32921dcc508535c28d3b0af50499053146174338bb17e3144289b14a4688f262334464ad0d92dc4ec638ad2be2fc478d728e4dc5b8cd4553909915e5889c916204488988ad40c908b5)
(k 8 34 0x4c8d91625743e93d10a1fc73242a18284ad0d915d08f2b4298b7ad61043e85e94a9c98e15a4695509f3145f8b106b0be124368670ee21c3c8a907325a4c8bd1620e631c4383488712ab594d0fa2863384c97a4844f88d0fe2c53909923cb3143205130a1272378899ae3349893b13516223c485392ec08c98e1f45e95d17e2bc5487f25648539076194408bb11a898cd2624ec4f9261325a9570ac8d109917a314378bf0be4ad531370731b21e4498a12762ec448d12564692d0bd5d47d0bd5b42f4aea9a204344b144c16626c9931c1b24dc9f94d1022c4992762bcb688318e4ac4a92227654c9589593b15c408bd17652854c638e62c4b692b58c15cb511e1434dc9d88f35c4655710f4c4166688b117a11c5088f2625694626245851a82115334878af24224243ca689915e2d4a51214c49d96e04c9aea988b1664ad03))))
(br 140
(br 108
(k 6 18 0x2824c49c86913e2fc3892711a2f409b072518bd2944894b24e174294ad2ce1466b8712e283820d6512652cb889b0ea204468ab15d1c5130ad2825743889f1362bc998b71a21a2a1a6a1462f525)
(br 104
(k 7 23 0x6b12631c8188111e504458b517e286504409464dca4840c264b59352bd451522d4479370af31c938548af22ca4a0e0af4d52b13915a4d89c8c71028a83a94920623c349452ec2bc938bf25626c4096e26a5049ba4a173294a4a3615e40d571350b74e531)
(br 152
(k 5 16 0x2945593311b116519472ce4ad031264dca895d2b250c578b7)
(br 144
(k 1 0 0x0)
(br 76
(k 8 30 0xfe03f84a9396a234564a906124c2bca341c504b32560a2a066b8b526a4dd251362066285298e272564ad0528c7146a08ad0932d51b0b320e1ae24c4195120e5299526e4ac928ad0838be9a89b18e3882f2a095e5b8638b52562dc8108114140c389912561cc4984d95a2bc26cb71412cc24d252720e444859aa25e88d88107e20c3489350c2449a99a08da865f4bc96f2964fcb59670a08b715e5997a544aca4e2e62d8c71064949c9570ee24c818a31024d495a2a1153357104895313e2b50718e2d4a88a295e20c499670210af0dc5295727e20c8d88f12631cad8ad16e282209712ac13a5787717a24cb888726e56d590ab3345992b5b42724ac488838d268424d7159454d730b31dc4689f0a94946c4ad89b1590915ad4514b31c1224d91e0a3114931394ac24c388ca1228397a17924c24d071842ca5c446922107244bd24a4e4aea6a10724a48b1220513)
(k 6 15 0x8d9575044d9332b22bc156938bb20655c6685d1415c507107244206ac9021265185aa2611a568839351132f525))))))
(br 129
(k 6 23 0x46c3997f16aa29b21b24e97b2da31456535056962988988d95bc048ade5893d266284be9452724fc8388917a2652523c09126a58a62558b7a5a1ae958a295e29493953)
(br 138
(k 7 23 0x9aa36488a48548b126aa092d13e4d9512ca55c958a4a4a132b8816220c349214ec599a2578a1a2615a28c33a89962554a493d26e1132c45f86b2f25249eae2214928b711e46c4a9212829c8689022d64685b97a5646b8cd)
(br 178
(k 1 0 0x0)
(br 141
(k 6 20 0x8789c9410ad93717a528bca8250c9e949515211252822444997b0ee2ec5597326e2953b0ad2de1e454979102654b899b1262344287d26657452a6220e2c49694134466927)
(br 85
(k 6 20 0x2662dc6c92b2d6225391222b4ab88b2762d5212925344c823c5d91312283899a924ec6c8ac951494448b511626424a89a5a334b10a32a424a6c8a92ea1f4a695310a29531)
(k 8 25 0xd90599364ac2cd4b19aac88b2c4498bb055cb1564a493920e2dc988838b1262a69a213e5c44c98911655cad8bb20e5f4cc87d1ae334a4a6a1a2a088382cc8d29a898cd31c44ca91132a243c5b97a0a944c8f0d94dc2d42ec1c58111a688931414b42bd490b535c9885d91324e4c4258bd29230e6ba860a525a688d614648850c50ada194628bd2569d82fd13214344a085b2925ac358a29425643f8c5122ab850c96a261c44294917a2049b01629c89525a41c3a8690d668a265046f0a31422bc8b096a265c44095717a2d4a09b20ac8e651a1e11315e214d127235ca48bd0c22d4939412ae598524ac88911a5acbb17a1bc5291327a2445b8d11664c48f10710f2941a12a2a68639b249c9b89d20e1c4d10fe225131025c45e95a4cd21)))))))))))))
(br 133
(br 91
(br 102
(br 140
(br 101
(k 8 28 0x25a0b207f5cc878a895a398a092a25d291292341cc3b17915c62d6d0a719450d1b0a50852644d98e0a25583593a11a21e20cab92b2a631c368ab12e274994d409928294a86574bc90f25a308a186b2fe135264ce97526641c9292d20c3d8970ad4bc5a56f06b43c8d89d2a42369a9af25e194a892b0a19524e84e98e164ce8e20ab1fc4183869490629c2390f26a1b4639a22744a88712e59807f3453f09950496947564208b313625c4e8950a52a4c08528d21c50d0c7314504a7a8a1062a24a45453d25625d3f09941c8b94f0ab2cc5052521e8e8a782353513554c1d50d12a689450c24a4790a98aea7e294b49812ee0d650d352a24b4a296d07f474126b6a1a4c88aab20470d64c8f22cd61)
(br 84
(k 6 18 0x14311a4190f26a1643e95b1160ab234b303492d12f2343c8592861f52913a5842354121eac849022c8d10e5985922e2651d07913a1ec4586512a234b187d1061bc2487f29c838a5)
(br 154
(k 5 15 0x1771362ae53c4fca79561c48792f2365e4a18c724c268c509b09a5289d)
(br 131
(k 2 3 0x2648e8d1)
(br 184
(k 7 20 0x286b988310e25c3f88b24c992b61342089d0a791d2644e8c50968c25c8412b613606124c8694e4b44948e92d0cc289232baab96d03aaa2ac90a1263484b4c09994a4ae9510da5a4189590a21046296d12a2b4b304105d020d294944d9266044c9a2132c297d0995d4b691d22a2546291a14b474a1863ab22347914312d2cc71)
(br 82
(k 5 12 0x15756c9925e2b2a1856a9e13328a5f4a189d252aba5621a5988e8e229e1848b91d1a426c79)
(br 150
(k 4 11 0x252b0aae564c08ac9a2172388690d14948d943)
(k 8 37 0x1174740ea9491b25e45cc096d02cd2922e48c8793d474ae8185295843287301ac6155cab0a746c9794330445cc510f4942485904d8ba1e45386222e2086f1160ca4f8a18a2428498d225c22a3a8fa22e388609a232a5685992a2824e84345d05d24a5585cc8d89e51c5595325e31c3053f21e1fc14e2e8a210f15645d591ac9314f104514d68c21820bea7b2a1c450c54c6390d25649a822de05f0fe5ac93159574a996309b67c56aae10c22ea78e6136ca8aba36b384bc14555c9b30251c8795932a5ac9788694ea787f2a631c93246c483585cc3a86b24c39982106208712d648c928590de43c6289f474083504931a426c8b14356c99042a522e66087d18a46c4e824c62aaeae81ca8a5a4b691523a0b34748d82cd732361d44e8a724c8a84fd453025444c963574b68c209b14e498608d62d8491250832645909915718e58cbc8613025d4b687d0e645c931a4304710c11e48d))))))))
(br 150
(k 6 22 0x35ab2928b32765549a8a52862a4b693f1551722cc5cc1e4a70fe31cb49472ee2ccd112954413e94a661573454312960454452ada2b283894a4e8693d15928245cbb93f24e4ecb7a5643ca291d)
(br 88
(k 8 28 0x11522ca295915a2862d89b29e544ad92b008e4d8e622c4b8590e21ec5b13c9f92f21e22a29c5485994d13a1e49a95d2c651416620d4f1a22045cc91a565bcbc9671734344354302b27c87a4a24a9d84095a45c4586e4792364342f90f13b1cc458ad29c09e4d9321022b4598991b42cc9f9170611fc4f89b21e22d814a4152418b90e26848b89b0da29c26c992664d54124c0fe2a48696309b28a5bc9d8a713e4fc8788d2f2ab92667c248b99320b34954d12b25c1951b0b28e8418264398a1936234931761a4434650829489488e1c42c8c516660907)
(br 104
(br 178
(k 6 24 0x2825ac2f9612e64bd514aca984aca09892d64ec305430a5a7650d3f14f13c06920c931fc166abb0e10a378bf9af32d0d24e58c434b99271765744a8ad2c697a5243c9193520e234a693d)
(k 8 26 0x674204932469486b19649cb69470994f466455cc12d22a54109aa7a48d8104c90251c7d1415c40a424cb921e1fc4385911632c2e419620c609029487309329c93829d294ec2b8a198e09f1153d0a708a4f45926420535094a76aa8358aba8621e264cb24e4ec2c8a72b43c894952116256276102498bb0c24f5430b2418d22a20fe1962644da9e14e978c7a1e14e4fa5246a4a024c8314f14f24c8d0652b4a587313e48c2350f18e9289b0ea24a5c87d24e9496d2cc4ac24c9b0a7a765c8710a91f4ad87904d9261ecad86f25e1fc5d88b214658a707910a4bc3f83a93f0fe20c930751a44cc8a83aa5249ccb09f3723e88a83aa82b8816a4a15724c26d3b07f27e6589fa2e27ea58b994325632d3314b4bc8d89d951454938ba26627cd092f24a454bc892ab222932152296609272cd0d00644caae25249ccb214388a9302252a896907f16c4d94a28656507))
(br 131
(k 1 0 0x0)
(br 178
(k 8 30 0x4bc26d1b1434ccb19272462ecac8b30ea4f4126ab92f29a5a45384cca9886906a78b33045490f2465543491515a2ba4cc24c2a5611612e57d2aa2b4b589721e6442b4b1a5e53491a561324ac8687d2de554a792f5cc2e499824c6bd7312a274aba1a6042484129a1824294b39a2a2aaa9e2b44344c973584c8826493266548612f24f54306107f204cb0931c1352554bc9362a4538691961acae91b12f5cc59923266644b192728a5349ea829486091a2822043084d29425249a6a25621471)
(br 148
(k 8 21 0x4984589f08255c4290606116727e31ca28832055713e22c37811c86a9e9d9362ae2c6a79731161f43788325e1fcab030a8602792630a3a538a8834a4a598538539260ea4349e9562cc5108aac25540ae5048d12a2b452aa24fc5857d1414341ac972f20ba20c5388d086879584359325e4930a0a4a50cc099d1722b4475612b2b884f47f5a455c6582fa560d63f90227e14e99a760d61a43299710d5cca594d29e29c919431662b42c97927a2484c8499021650f2a426c4f88321e4bc09e2555729e4342187321429c4187e23a598598ea12b2762043788712e558d20a74ec398832ec0e62d8bb454256868a5836a4a599c32a643cc992328a24ab186b086972254978992561aca2ae616628a2cd6702697234a7a29e4acb993d13e9d82cc8794526a4ec41a9e3e848d2b25e4d48794121a8a809b2050d09913c1ea9e4bce089f2c656492899a9a4d49e94550c58c53c929364f57924cc1)
(k 6 18 0x32e1732764d92f2642044d0d61fc24d6b0922a4234b311d11a34829c24d431361b90629e2142644087d0ea1b44692326a4cc9325e1a42113b4ac434a794d2c29f8bb))))))))
(br 92
(br 140
(br 142
(br 131
(k 5 13 0x24c9e982204c597118a10e6c89e97a28a52d232ca14e9690d)
(br 83
(k 6 24 0x8505e8182b9ace45c93106a595353c3787f08f1ac4f899b6e28c174358610de54860a1e56c52d0d0b990f214458a313e2a4b31652ae20cb49a5314314ad99721a59c99a7e13f2662f5a52e69592d)
(k 8 30 0x4cc45c1e44c8c517a5845848b2e25fd4b13e51cc595325a0f21849e92d282999632464fcc9aae2ae958b793331c3f8a304ccb33043e88b1b20d2982a79872e20feb088b24c2ae60aea2946385997a09b24d7f0b9aae1bd6b14f28c9192d04f2c217c968a30fe1bc3888b3926dca096f4ac13d266b9aae8b90a22e4fc598438813043289f14a2565e8428712c24595214122eab84fcc14aca58b5a5aad8498b31cc21e4992e0b30fca889921e45ca292b2661264a4b98755840da26c6293213d2148f13e28cc10610c425665c6290a2086c8e20612cc6284188f0fe608498991d47d0b59b24a4690a30825e8d89711e41bc8782c647ace63cad85311668c6292b09320cb08a5a660f25e97136e28d4f204102a093d182584879591061b23497117118227d332a525)))
(br 172
(br 144
(k 5 17 0x2152531a0c45699d2c2434999450d24b48132a5c4a489d)
(br 98
(k 5 18 0x75156608832149900222c3689f13a25c519452d21e42892d)
(br 164
(k 6 32 0x1441562cc0d69294f26620c2896d0de4f50f0fe28ca285d18e194c113e22c368692642489d15a1663c8454c160c5497125a27a1529292f20e50cb285495a624ba8baa8251c3c9813443044d)
(k 8 27 0x22eb287d08f0dc2d8ab8a753c55c6f0234fc0d64c8fe25c8785998e43496841c81099504a310609a43c8b06b0810fa0e60b69f92f2de0be518c71665144184548527a8788f2642047f0a70a71cd1709793f24a4c92e6086515a2743041d4a71e441d711412a441d2d24c20e2ce50c7324c86830440926478a709214e3c84f9062cc4586d15a274548a514420ec08d2165214b384a459593544a590f50cd893f1b12a264cb39b518e23c2ca959712ce6349793f27a94aae1431cd690f210a26c3993f60426cc192550429eabade0f2348478832a409921441aca1fcb48733025cc08e428a30fe1cd2512f2a43c9663164cd6d1572962a4b787927e6050d052cb327e1fc9925625ed89690e61e454a5a075086897acaa89264c86909a2a49fa0e28641c9990f27e4bcd892d0a20e49e8a194b30a4fc55d0d25e4ac5693d4a44b40d12d0f455c9687d0a2c096912d1a48b825294d1))))
(br 150
(k 4 12 0x4cc22d4321e4fc959b15acab89f94e45c92921)
(br 164
(k 7 25 0x93282a7824d4f0fa4545192b604a896118e948d917a5f4ba96d1415c49780a2484bd06089b1a2274cf8ea6f4a289917a948c08bd0d26244e92128ece83098aa78609212825dd7d4942cea08992464bd0712943414b2564ccde9452364543ca9e4f4c89710c1505291412f4305632da34483923594265850bd256434599522d64cd43)
(br 98
(k 6 25 0x5849094b22a17c9193f25e4ac3585122e5943641252049fa9e194358512c248cbd2ca4ac97933504214a71432cc4f8539462e24bcb594b22a144b1965302bb8a19061023647d13d1252047913a1462f41888f0a220499)
(br 134
(k 7 32 0x2a49313217124c959830be1e4de90aa18b2b5254c5c58f38a5ac5c52f34214eca9b13126044cd3f0a91431514ccd098920452afa085545154a48391b03f8a3304248a93326048d93f0d26c495a825d4a28a0ada484504c7)
(br 162
(k 8 25 0x2f4a18c2953282948a1a464fc5052b04f88f3649f9472a61b2498b394331c4e8ab12528c10239906252598a7050d291ccb295703e916279750bd2b429d7d0d92942f47f5458105e90220c5289315a5d43896525c99829ca08c74a4a392326643d1b0d90972f507024d292045ad257241b255c6c4dbb5ea093d13a20e639c116b2b4ce94314e1268ba4225220e1672044e9b2a08a510748ca193d26643d4b08129650c5e89593246c9990f27e4856107321e4fc2523e824c7d132b386513656c8382e89927aa19021b4c1)
(br 94
(k 8 26 0x1e43f96d25e25c8b899a421cc9f91e09750c6c8730ea9284844b873132a182f10e58c2f98f27e24c1164941c8290ba0c4b085f121115431264fc3890a0828b890ada4d83690726611e4594e05320438829d2926c838d8a424bd1513307f24cab0428be9585386d2662423c8990625980e2498ab23ca908b0e6264908909261c4598fa2665042f87f22e584a99652da4bc8a809e9995323ca927e4ac51087a865b4b09412ca1662f98b1264cc5490714359c3f93f2562aca3)
(k 8 30 0x9b4a49095327e1443a814e30aae5a44392121e5bc41859c59cd124c9f88b21e1bc3448310e54c85085282398498f251c5689f95610a5189d12e23826c5b4ac8380a7266949825bc9087124c2ce279170de484299361cc2047927e2b45489f9322744b88b23c03a92660a521442148b28e28c1887912e2a44e9660c222c8787f2ea1e4b49811522b4908d2095acaa19172fa134978ab92f2045954b0d243c4ad7528e46c9995327e4847d040aa251cca973242528928a51b731a4ac23c7d1332cc50cc79415c428659d572824ac69161294be817c832828b90f4a4a98266b2aae664329af10e54d1b0a0ae2978959415d4505071674849f9b214a3656d050c305572052916625c8d8690b34bca994727a48515)))))))))
(br 144
(br 131
(k 7 24 0x69c2154d27a63c1b93646298f14629c364a10a75cd4127a8e9150c560426d2714d5640e66cb060b408f22c1fa8224e9983654148cb4821cd90ea4cc93ae6136508a18a106224c4594629cb109f9232368e98e30614622d4d344142a08dca3a4cc538d12e663c8693d2942924795617d12e1562049289f11e1c541142498c70470a64584b93629e29c9794648c505272665e88d94725624c4f92f27e60c1cca7106116a1855a663452d)
(br 149
(k 8 27 0x10f16917a23a0a525d4d0b4869452aaa784bcbeb66928d98d611524e53db334449d3312525ea089482f54d0974bc2853f15659d45141038a822c4d296112943d8112955cc78a6a76282628a12924554f0bd0832cc528a12464289293b5f44e84bd2531c2de3995314a938a096729e2851d19324e9989d8a6a9e688c203e97d1850f10617c3791d27e2e668887a5a4bc5089d2b228c5ccc129c0529b234a409575354f2de106928528d629a2f892a5e4cc22c55c853445042b4b121c4b4a714d5f44bc8798e30453c53a3acc85584cca095620cb590a22c688b5b024941fca094d49c504c519350c2f4a49512d6474b095734aa789488345450d6f13f48c29453d2543c1a2c99154bd7f)
(br 134
(k 7 22 0x3e869102238a153caa84ecc150c96860ae618aad86091529a1689d0a12c4166238ea1022144109b08e23c24a2785a5b45351d1434cc4955736436464d3324a29ca08c109b214508ab66413ca78450d922c4989295612653afe23a6382b26c96223c4984d90a29c555273441513445454f21493897156284a5)
(br 147
(k 6 23 0x22c5997a54c41822cb156408111e29c4e88b494b19c52ea20d412924cca996153c4ecd114a4749485e8b1a7a5649d86cafa54c99a9a48c524c1)
(br 158
(k 8 25 0x1174744ed5729a22e29a2cc9f89f14625c5085d2f4569612fa14e6092569425d2906105396724caa99b0d21bc51933142495a505e8975cd1712545445cc553c2e6a08753565aca9894a9a4ec9fa862fe4fc12917286c988e847a9e284ab8b326628ca51294b42365392902b8c52a65ac3f94913aa08495b7236b8862845a8624c599492762754d0572b4684a502959935229cbd1364eca489d5d54f2c2286be845906c084790f24a6383488525a724db97d34a1fc5983914f1262b4b1a52688a78928b8a8645c948a56044e85e98e24aad821ebe97aab91d2c230545)
(k 7 23 0x8f15518a18a4ba8606d1cc027a821a54f5bcb092f28a2b24b8a1a7611e8b9b24cc12e5093b314b11450972764cc59962b8812eb797d2c51503711e60824ca19364ec850968932c4a709b31c6dc62862823c5998aa19b52c224c5a5511470d23659514e1f54f155684a48a1afa28a8b92f0bba864291508f0cca8603998acc8d929a6a48d9021fc59816c9b1c41c47d151514508a353c4f8a7a5ea08a6a660970845592f4ecbd))))))
(br 108
(br 82
(k 5 16 0x508a8a9e1fcab8ab23645c9496b1411ac1cc8f0a92cc535692b211e3e933)
(br 134
(br 164
(k 5 14 0x9b5cc4b94b2da22c7914224e52c2744f1d4b11522143e8c1)
(br 52
(k 7 20 0x9e4bc1a29f8aba96644d08d0a6629e93a5229e8e850cac92f2d6949bd3025d4252a58d10e651c4b9835a4aa91b5c4204ac8ab2d2304aa94d0e416250c97b5ead856499a52274c387324e4ec625554ac49445a0e24ecc88eada0ba1c4b29694b4166589710fa2ad45)
(k 8 22 0x1cd4b10e24aa693f25e49d5905d5145cd1d1595c456454493b0696852d2523a4bcb89175f4565551515944ac5c5335a426c3f84193e1bc9786dc8123c52d3f04d8a3204d112b1a2598b789713a554a596208b50c39a2e13b55dc525a68410aa796736e64c958b3152998256a7a668e8a6a4e9482ae5890622c0f2a58ac9a21f42388b2cc4d8ab195256474a2a9e23ab89652d213e2ae27cb30de2ac2cd2f2760fa3449793b2569f8a5ad629e22c9b25a29e939a108f4752912b08b50d176bc49c5351d25a494bc969156cc854495a9a164b29691421b4bc8c50aa3044287d2364bcaa94525a162b8ada2b22a28e86f2a620cc99430933445199914b60cbe92708b4cc5456512d0f25a44292f5c507)))
(br 148
(k 8 29 0xa79850b78a620c52cd11561949181851d13a87823d5950c8b845d5927cb18ac90f4ac1ac418de1414acb99612fe45d2f05689b22cd68acb1e2f46bd8507e4bc3f85f12631e59cd789e116bd84988362c59d6303f91655c49963346a182ca560fe5181264ccc128a3c94111d0ca1544d8a4ac24bca086d09b1d44e9332c44ac6090a07522d5102e8c25e80fe4292650c9792b21e1cc519a25985154b34a50d5503b08e0b49793309e1446f12b1462de25ca08a323a04414c8f0830c43484b9825989d1f450456849962274b092f0fa25c2f92b3068ba9e32a0d12148f15628c2048ea560ba3e8689662b44e82091d1c45046112b584a482054f2f4a91431414acaa8472964cc4fa7692927)
(br 146
(br 139
(k 6 16 0x835042b22c422c6d0e62b54f23c58d610833442f96b014c832fe1fc8789f0be1ad7328e194cb8792765e51d)
(k 8 25 0x14b53c8d81cd4f0fe46cb12565449689da8a2e6438aa88f2ea558bf88528c1952309d0da5989d952a097717d2de4ecce8930fe5dc9694328a28a4ba9230a0ad94f6154b2de5145bd672c43488383996250d3b1450f42965892e14504a5990e12f282a594d276bd8534b7afe9599912f29e558a197b256428be952ac84784987f04fa9a479a73061b44b8b3a765885183a868946514b10e21843787d10a418168d221c558ba1430ea5454f0b15649d8688b14bca590f1411364784d8b114150c9f16731d630534792d63143e86f0689063992f60caa859b4e13eb193309b2ac358a6859a821bc358833322ac8f0b141c26d3b49c2a48783fad627c5049991e21c2a42148f2cc2cc7d020a82a4826c8f2842cc5cc9991e588a2858c4591ea086525628d070a29956847909f4ed1d12f08123ca19271664ec838ba8c20a914c959072461365181089711e26c519272cc128a192f1044fa821e4bd))
(k 6 22 0x378a341cad8c11262ac358831070dc20eb38a125a49c919531569f8b3504878959492a2a7893a3620e3c896ab2126478a7aae0be8b933)))))
(br 150
(k 7 31 0x53551015a655514941100224293325e52ca992708790a59aa2ac8ba4ecbc9650a30e49913f1165886109910a5283f941134494690b2a768a8429522ae152a19710c25a45697f2d646cb094d292565290869325048d8ad2c24f4a4ada688c50ea5148e8bd)
(br 104
(br 88
(k 5 11 0x4ac5b4ec27c27c6906943c3686f11e2948b0b48d2434730a313423c7f)
(br 82
(k 5 15 0x61d652e641ca388f1574ecb791b13b4cc4a54b22e49c97969)
(br 164
(k 6 25 0x1290a692912952c52d812761fc991291ac26431041146a88a58722de2881f8a718453d1508da76a18b9a4e00ea9e4c95924e1ac59855072a08418652a41264c95a1e5252da55426965)
(k 8 31 0x8ba86929932c65349592310e099a9e0e65392f15152c3087d0dc12813226c9eaae5344197b2a64ad4f25e2d841a7e0fab48418fe2b44f82e88f15a5487908f31c932b6087936086136419330fe56d4f10eab9160a6a4a4c96f13e1f4a196124631c8da0e08558c378ad21e52c9f87d21a60c9e9792d212654a2a10d4544596129a46cbd9072d227c9993d0a191658c1882d9824ccb78ad0c29284f89331c3046389f4bc878791529d8a782f90f4ec97849485085504a71151fc499230ac9321cd2b11541c4ec8a89a2a4a312500887d1591a4229992141283927a1fc3a64195264c215810a214e24c4d8ea55430895a2a135570f259813e9d99b2964fc4d99150ca397917d0a9564a0a56276ad8c4aaa604b094d26612b11520c5a54b1665cc6c54d1464bc54a522b4a3820557286534c096915251c95975504b090753cb192327ab28435515b441c4a48a94159527))))
(br 88
(k 1 0 0x0)
(br 148
(br 99
(k 6 13 0x45c1364f94113a264564b31464ed2516b1a44ec379330a68688d92b47452cb784730e4ec9793f21e17c3792311d28d63)
(br 94
(k 8 23 0x2c20470a724c9985953cb792f0f21ac3e89f166928398fe102188a092e52451443c2a252cab845a1e1e4b30b32a260d6710f11639842a6645c5541e8712e2514368530f21fc39ac608625d4353c25d3b4944ec6b27e30826d251252cc129231262aca49461670fa50d252a42ac3584b8be2828e88e8a289328655c99a4a5987112f5cc918aa8b343c29e2f8b30d648c558931164da5614322cb986b12e54cb183114e2ac53c4292648c5994923c58527)
(k 8 31 0x27a12b28246ca590f474b185b33a59cbca9222e479232864cc4f810a34855c852644b966166a196914358c2152318d1cc9984d8b6166288598972a44fa4a08ea5642aca13623a59a8a49c11d2cca59675244f8a70d60b64d9432d24ad0d0539661f4214ab0b626817848c9b55c1990228a0b6a18a909b05b50c6d0ea54c20c7d26643d3b143097594a312b11e43c1634749faae454a897b2d25143893325620d4f1251544b8a302609c9787f05310a8689d8831f4548958160372042986b11e2568792f0ec59c9f0610a62562e85121a4cc3f8552cc1569584f2e648cc996f2d243ca58a5a7a4cc398a313e214b38ea1320a74742daae43c549432662ae504a591514e16731e5c4978252de5641faae1cc3f92b22a10a2a96912e278512661c45489f05514d250690a62650d0b35145153b07493)))
(k 8 24 0x2760ca41cb78bd88a0b48fe16c9308b9265348153c3148da9228c0dcb304c8ea296a7ad60ab926a7afa4ed2512f594b68aca8a14f2652b1071349f85d0b285190246d3b13b4bc4ed5715225ea589dafa1323482ea2e284ca84c87d5144ad911ad5b4a48a7a4a13f2142885314252434a2a0950d2661321fc9996549c56c55c5987314926c9386654929645d4f4f414f2cd575bc55d0d14f4ec53ca994518a48c5189f41c54cc995b11e5fc999231665d4b59574fc20e4ed3f4ac14b1369e8c521a544a9a9e51c1b41b93d12e434b332627a998b7a4629293845d8d2d211e5083721a48ca2ab61262cc999271711565387d18a5bc4d1454ec24cc693b41c65d2b5cd1d))))))))
(br 142
(br 88
(k 7 25 0x21e628a48b31320972cc1d9211464ccb38b514e16695a1a56cbf8409334fc4cd1713e21a8390f01c48d24c8b9610f656c3789f0d241c8f08f14112b2cc4d8a32c641d4f0fe2929f8538b320e9089dab61262ccd90d943c87069314c125a2c2508a5)
(br 108
(br 71
(k 8 32 0x15b14f4a4234838ab2b22846393525a22c2ea925045484d97a1661f40fa17a3c96645c4b83b13e58cad87b156704d48830bd1d4408690971649998217326c710999365a8a909b28430427d6341c1424d8610ea1744095126a564a392922e22cab86f26643cc74940a897a409262343f87b24e22c868c52b629ea994912e1cc41c611062a4598ca1512f410aa78790fa16727ea78b326cc11251365a827d4b18a4fc39a0e2eab88428d21662e85bd5723454a3224a24e4d83e90a25c5499620e252398ab25a43c4191716613699a421062a2658b3062284a5)
(br 63
(k 7 21 0x19624e9498124622c5588316622e508234c125a48c3488b156268598f21811f4c704b9665e883883aa62ac9192b10655c8ba7e18225d1907d24e5fd9305052932ca90b329453c25d3f13f4a4a6854a3645c5f10d27c3050f)
(br 141
(k 5 17 0x1412a61665e8a12e24344a4494b317ccb9331291bc9096b152294294cb53c5cd0f)
(k 8 32 0x55c3798245c45852cc113c628810d654c314b18d682f9452b22842ccab26a9292102cd254a54929a49c17313cc1242868509331332ac4185e2ae5343288b1e44cd2b0b328c4a56312712b58c998dea793609324ea0951242304c58a12f6059a4aa78be2043986b1065345193b32658c919172a643859a1e0b353ca504f09392126aa79666045292332658ca992b1461ac41ab6151256a79410a54649399330254c86996196638ab941166194a98872fa10a918604cb46421c3f22e56c8794b4fc2ce9594b24624c1f88b10e27ebf97310f12b1cc4d9272ae5bc5190d296a789fab62cd6b04b8c71163993312628c4189d8a60e6b995705e1242b97f2a64a43050d27c10e628b18e6060a76b19a710e4345146394607e5e87b1f427c378a90d2294b509e16331c58d4517c31d7f1a353c1ec4fa465cc48c6391621a1cc8313f32c70ca797304f49c4f96f18e1cc8c852b0e52c5448b2fe24e9192b54d07))))
(br 96
(br 77
(br 140
(k 7 30 0x12621e23c059b12a58d1ae64993353c1bd3f08796635a522e64384996551c9186388f69c4355b12927edc813d5cd4f24d1714f10a1662f9334ac29653c4f93f2650712e17327e4d48118e1acad849a0e27c4b85ad4f1cc8799326648c53d2b04107d15cb32f453cad8a71664cc2b88d0ba19c08125611423c9924c5e8c50d629c2b86755cb48c716a4cc2910e1ec41873082132b087d14f0bc2486f12e41cab)
(k 8 36 0x5cc3529e811a30a4a12627a5993229c0e6148fa49c9d859a1a13d5cd1716a9488b90628c2cd3353c4a49f0bd1025148693b56c23ca11291bc1262cc869334a4509732469583682ed3d09e89e21c8b86712e204398c210c2b8c504f13417858d4117c4196b1411bc3150d29a10612a9e0da2c6a7a562569989196a31c4f89e8b4a4a5648b92b106ad8d20538c55cc4a56322a4cd4f13e48c4a56f12452c09ea59631464cd4f0be25c419870de29e8b89298e21a95847ad24ec4f8f2352256a096b1691c4c894b246284ba95b4fc0a451429e49a662569f84b93f52424895a76948b097a56cac8a127aa884a54117f5cc9196909f29eb08b522e29e5055905aaaeb785391746d211490c08a5a92544938b0a7646c9912e20c919591560e486a825943ca0e00d2929664799314658c9989f27e4ec358a74a50f))
(br 67
(k 8 29 0x29c9f851ca59532b628290afe464b32761291172828d8c52325653d21a282ba8b99a35ac505532a24d44352110d12e49d4d12758422e49c3895118a296599195cc2964987358c5093b15225d2515715249c8a96b4ac4649292b2ae124408ab1fc5949d97d34652c8ca7ea7833e5991b276a0b260b349411e51c5a9630e61268ba4ab98c723649ca985994524e8693f129104509212761ac4fd2b5bc53c62cb19654fc938732764ac27655a825cc9297b41c1f427e4997323cc988caa621a5cd2b18a5d86756f2424ac9fa460530d629c41885246558951323785e84c8bd284494b30bd4a42051912631ca30a384a49e96124c3a91b22aa798b16a16c9095b12129c8f10228c6293b1421ac3d92309231d0f)
(br 135
(k 5 21 0x1664654f09216c8a8a90d628c4284994e56c2092114f46c3487b1424ec2b8c7)
(k 8 31 0x2844188d126558fe2548a92731e2049d83b08e25c4a48aa9e0934a45489510226618155c93464a714f2c227835ad617353cc58c727e2a44b94732654c9992324a56c4291e0359524185e12953c478a128256cb58a62fe2524c93f11a27e34849956073624349270a94948a85595729642a9e312508750ab27e359662ae04f4942497b18e4d4938972a648c24d1716a20c5056d0bd5ac8a891aae4793f0824ec3589fa56b7823c83142454204a71bc24c4b92311e53c25694ae65a52105593b0d64cc918734949089346c152b388f09e1848a892a1a31c4558f18a156909652762762a4b1a7e1e42f4558951521cc418a710a4fc62a32838598ab0d23d82563154117cac9610591bc3c9292b627e53853aca2faab8a7a4a1263f8a90992cc29d190b32c253c2387b12631c5391b1024548397a5182f88313f2acc98a92a648c8b86f02f92e2343a91717a5cc9187315613d2b0792842f4a30a329cbb))))
(br 93
(k 5 13 0x12b2926590706f31c4f85a98a17a47854a1a534928479074641c487)
(k 8 31 0x1251561414ac9d93f0c225c0fcb99335ac8d840a4a24a47830a1e6585993f1164ec9587f1462053d25a24c5e4872e214e14145c9f99628c32d2b2e224c24c4343148126c124cb10f0812f4a510d1a432c5290d10623c628e617a3f8658e218a1c4a492d126294a306590e4b84092b11e48c4589314e1cc929672a42ae518fa0ae256408cb126639320314852526843d86955c811262f43e88311e3c8428a321e1cc9289311e31c4b8a92cc11e214cb0f620c2a4b32461cc1f8a292e1e43f8429160ce6396f15725626891a4a0992a4638d21062a4930fa30a3248420463917156234659590c54341e4bd0e23123494208f21e65838966434458a30fe4b443a9a12d264ac9712461e43d8c713e23c5946593622c284ab29a4eca48918a32f44181f4992965d49288f2561744689518e0dc2f94d27622c8a885096154ac89f0e62324d9261962f4690875442325e8e22322326594d27628ca513d2a507)))))
(br 147
(br 145
(k 3 6 0x5246c93f25e4a521)
(br 82
(k 6 22 0x1075642c2aa94113a514ce979296a6868a522ac4c8344cb20e9d88b0b3a5232ca393b25641ca28a15942a4b10a14d43452d27a2ec5e91b)
(br 84
(k 4 7 0xd10d14344c9662ec418b5)
(br 148
(k 6 15 0x658b330650453852c4da9e14f434a9ae6564a093b304b1860a6616632ca79332c61069794129268897a2a46c5e945)
(br 67
(k 8 25 0x658bd0bc890a924548d8d2584248a48bd4f4c114f54c26c1a4c117622cb294d1622f50706591e2cc41d533443455112b0248ad10a4f4beab2594a12922345e8b21a2292b994b4344352d02c49b0f62ac628b51061f45685994241c658812c692832d733062f44ba2e2749f862aa6196468534b1434d90970a088d8a48ae8334952f3645e96608f1a25744ea4a5954f5cc5a8ac8b61b24186caa258c3787f16f54c3653f15341c4952b1414f4345150a5a4a41ca992b13a4b53507f22c99)
(k 8 24 0x28a0bd22e5092b2c24ec3a94d4841423a96254423c991492822b2166479321662f87b2561bc9d8750a0a9e4cc8116f4d416f2044ea562f4adac61331661f5612de11e5e93e1661b4b10a7a6a4cca297d11a41c598b148403c9026091b2aa1d5251624189584f1454cccb364162b1a7e09f25623c9f8429666c8b52661f4d1052d2529e4ac5593f18264c46907236484aa933364a6858afa8681e46594d18a2f4a09b2968508929a29e85595918246d15))))))
(br 82
(br 88
(k 4 13 0x52c9089521e5144e91b2664bc9a9070a928d3b)
(br 140
(k 7 26 0x2c81f42649b15a25447a860f2418a72042e8254584d950c610599963656b20e1434a51b0bd18e268a089597a254838a71062045104f1662745186589d1cc710cb4f42826ca4628699828c5a97a56413cc714e45c419334b45bc8388b9969084fc4186f10e6582f88f0fe1bc4f87d1cca092120e46c4589b1464b8ab9230be27c8786c89e97a2749b0d92cc268a7106a5831c91a822044e86c9965642652926620c3c86c92e52c9687127a348bb)
(k 8 36 0x13f25e5cca28b51429d9210ae4183309e29c4e9965fcad87313e31c3450707353c558689461fc5da1a23c918919b22cc1462c290841aae14663a7629a116a29b22a2c58a2aea21a2789da1e1fc4fc90a0e1a2142a09321b21992308b2cc99a561571522542785f17632c9594f22e8694d2aa58cae91b13241cbc96921e4bca286898b20e664569790ea5352d16648c29e9d95522e6c83653b5d499a860d9116a28cb11e45c538712665a4bd0b39a253c5ea7a0cb5a535)))
(br 135
(k 4 7 0x17914e344344c11154a46c933)
(br 159
(k 6 24 0x21aa68d960c4b4992ea31c5e92908570c4ccab09e45c32d611294544b83050d132d194b02792d1b260d2b296c98a694158c4f95b0d922a83935)
(br 183
(k 8 27 0x29e29e25cd925a07ca59151162c463853d0d04191703e2f94b16a1f4a2a4a56c639821b2238ab086a9e08ea189e12920d633260d94ac20c50894a8625245d0d07329a46cd93043652d03c88d2ae46c5a9b2658de2420f2242c091b21a6c8c717a1634948da6a4b41e5151761671bcb18cb0d631d2904f906178461561062c49f09718a58ca28bd17cc78cb18e22c430948c51bc5e8952b622c6394613e0bb20c8d88516a574ab92d08613c0f8a794664c264cb4342c23795126a27cab8fa28232d152921ac2395b11514960408322c608b510a28c96a5213e6c88aaa25e5951292044856d50c0de9491b58c45d4b18e6880c2608be3643994b17a13c0f82392b344b18c73262ac93)
(br 131
(k 3 6 0x52c53c8d92d3649a92b)
(br 47
(k 7 22 0x9929e9486f59c8b94d0a729e5b44b91729650561094a1a9584694224a8d894921514c1094a9e5e84acb09a353c3794535e4b48d86057326628cc994b2aa4b50d3644accb059d7326a4cc2b8953460ed4f099a9e609492361429e86b08e0e6378b39572c6d785099628c959a21b22ecc7)
(k 8 25 0x1020aba5660a1a2745583b236544458948b4a2a2543095d23602cb983b22e688574bb23622c4c9612a228c830a132c9984a49293e21ac09170f246cc988a8a18a1a1a4f8611292144b8ab2b6132a898223613e495292ec1324f98a1425e8a199b1160bcc70d132d9f04345ea5256c2ed2127c518c70ab9469591b63c242a793328655c3088528a5049a827d214946391b25a256c79932966c8628c10305732aa345671254a49a9c32964f8cb256a48284a29591329e89092950c1a25082862047d27a4554f14251c908b512e2ac639450d660868943264304ad89713a514b1494016a592112e11c3588601f53317a484a092b53c4ba4a6bcd90a74b41322144595716a68846cc794b2b651c5a92b5cca295722e608a709918f29665c95ae621c2389495645cd18a724cc993318e32d0d15b58c4f)))))))))))
(br 94
(br 107
(br 140
(br 108
(k 8 29 0x13e21c4491b11a50c818710ce5487f0e624a2049b06925c3c843d252cc29e9998123a8385452521424a55882298624a2a4a9081c4b68a62ad5d04892511a1e45749290a29889312204c10b094b14ca49a10d2104a891d2522fa428811ec2c614f14cab28624cd690308147460848966615252ca57420e48a8a26ab688d5045285b4850e24b441d1d29e57481841252204126949820964d8a894a21e8d8429523e8b88598a2a6a6090725e0ca4b85d0f22945588108f2a4b51250ad20e489211712d46255d0ab53c1ec9704b8be2aca793757c1447f0c710425c0912124a348ae90a24224a28aa22d694813c2f86d0e21ec5a96b2529297713621c2b95f0f224c3f8a508531c8109291e50d410d095a878409210e22424282ac8f13c43827a0e1ec43cb308531c2cc7f46c8b)
(br 96
(br 101
(k 7 22 0xfe5383f8a640c8982a8c623429c8721e14e498410a721e2f894ade51c10a4b83993213c569660be1025392928a998a79760aa9782049a89326643c9794e25ca391e31e264911470972044889b0754d425d0f23a5a892847a1e21e1b85725e1fc1fd3707911a2049910f25ca9)
(k 8 23 0x24a24623a5496328a624154ad1024d8399225b415c7d0ea04d952298ad2242b4970b690a064a19811124a44087d0aba964dc95b1e4944a46388215f1cca1a8a12506323ca789724c54d0f474126a58410c6484959376a41fc43a3653825ca388950c9193307a5a8266b689116a1cc3d94327a479530fa13c225370a946caf84f8be25d0304294e2a43e82794b53c26c6712321c53d0307e15331c2185709e51c9b9231121ec4f91e13635827ada2441ac1ec892d419c5f0a71fc29c972640fa538a94bc4cc29ca0a6a2641b89b11b0e65bd6b0a08ea2643fada0caa384dd351ac2641795313713c2f8ae1574dc9f09613e9189ba261611cd1d0144538e625c9f23653c8787f13d624a0a8a2fa26c5693311a12e4c86b0971fc27d2323a4bd2914b24cb308129611e2991304b48c3c8750c62242f83194e1cc12c9707e10e48c2ba5e25e3d8a796628a5682f82f94eaf89289b24cbb))
(br 92
(k 8 25 0x24c204ad10e40c21d1b0c663c2494e51c2045683f2de1a42b88728e6392311b126528428ba13329454a0e24a41c4b93e14a2082b89314e1264b87f1512142490326441c31c53a4a2643108b11b23c6b09f24297825c9915a4888a89308f214bf853cb690a9792d08224224a42ade1cc21432845236094188490fa15ca905c45d11222cc486b102479222462464795a1222a4510ad57c2449f2ac24c2d8b98e618e568919520e68e91b2061aca788514a388928a712612e4c8528e215c24c7f13e25e1dc388a7144b3)
(br 144
(k 1 0 0x0)
(br 76
(k 8 26 0xee04b085204a928e8e81fc87a3a1e49332c83840a3621c46c8b09325c0d6658c72d431c9b0a965419625ca711626c504a89612954505a893204310a894ab68478529263e8658d207d09b2a48114a15c3384da820e6458a7a0625c224b50d6208a88511520fe2a450d512e25b4498970be4595a25222c5387f1120e4978972064f8288a712e27c878932cc2a44582e8478fe4d86594a1361c8970571934bc4bd1b21e5981447312e4981c98a48852cb515a152498410fa16a6386594a1e41c858d2527c15c279661255c49108940c204a28cb0fa724b689116a1222a4d695a196528498489669782d4571044748954471)
(k 8 25 0x16a4cc4685712e244ab09624a438658e616a1fc9b0ab27c2884513d06b05310247a4a5942f87f0ee0a66588921e428a50810a5282244ab1f423c438511330ae1ccab12e338a084793326c4896113e14c23d071021443c8a890e1f44292f0e63884793710e25caf89f10a818096478e225e408b792f26e53d252be1cc658850a25d8948ab11e294d095324c32c1969b95f21e27c4da3a50c8d8428aa4bc3e94e12e1fc5048e91309b1c48187328629c4b91e24caf85f13e1332050f0b0a3aa88878ab2448b0cb0972445d8244531164f494a6629cad))))))
(br 144
(br 108
(k 7 20 0xad4ac9985c8638429722ad7d2361c44784ccab204c7855a6a43c9687d1435042ad2b14f13e2b4479360391022c4a088f1565c9262fa1f4c149450c5049192d2fe3f84789b13c4292b25e17c4b4ad08b27c938429234cd07)
(br 92
(k 7 24 0xad11b29c5092b22a49cb785d1222ac3e825c8b10f24d250fe12523c6b12b15a13d2f0ab09728645a0e05390a498ad31c23d2309699928657c9790a1fc6392b4cc15a25c931254bcc78a124646c7305b15624c9f04708aa0e43c8e92916253c569263889288398e11e5591d44c0fe292a790f17760453a4a1268992314a474b3)
(k 8 23 0x53c11ea185592541c2ad475a4398a512648c5984799624a9e89285a8ba514639610e622c4993d5245245241c492976508a38c248c528839120d2638921435f4b893530e4f4ad02fa5da4a508930c7102488838fa2948e9230bb534448f20924944f90f25e5c43e9a123a504a68ad26a538524b129e54c3f90f4ac20e9293b26a53456a262145146396f0d246c2ec29c9354c4f4429151765e43d8c62be3982ed4f2829589e9660a2a8e3c8812824d45a42048f1a5250a115a27c5997344c4ad233042acaf91d2f2184d993528e294a785b16115628ea499b49c2c5234cc29ca09790bcb42a787124623c3093522624e5688ea666049791b11629529)))
(br 150
(k 5 17 0x4791b18550c448a295a43c428cb27a2949b92b08b18e44c44d252ba50c99a0e282979351131968a8a1)
(br 108
(br 149
(k 5 16 0x53c4a44a4b1a1e51c9194114524c19d6109317c5152f123214504b909931c10a1f95692907)
(br 137
(k 4 9 0x15a2644ba522525597932e92907)
(k 8 25 0xaf8524c12cc5593b2061cc9988f0e21ec2f95114f22c4ec9309b29e68426d7d2c222c2e53304140c2e4b308524c2cc498410645456906d0b4072b08fa2a21dc351634d45444c84c8aaac2a68a895626a4596911e31226a299030e22149189913c50d7d1431843e82e89f3361f43f98314f24ccb92315a23c81b4209e23d0724446c5c8ab10a534af88f28e28a999272764dd1d0d20972cc4c9972764d42cd4523626c3d85c89f0f6a188190231c27cab07f58c0fe5c8770f60fe6394524c26ca19631262ac9391e11e1369a8930be31c4f96130410a4fa462961369191b24e60c4586341c52459a5ea0a4a2a24dc5249aa664bca196d2a64ed0f03994311616259c5157d4cc5985f45d2b42bea2a460b15149daba0b918458a920795148e95d0fa5244088f24c574a48992de5a4c294f11e25cb596116728a4998202194327653d810fe4d8b31565549994934224c169512c223d354945752f2a629529)))
(br 148
(br 82
(k 4 8 0x27a44c4587f13e2cc3d92b)
(br 73
(k 7 26 0x23a18248c3f97321e0fe958bfa9e0c14756105c96f2b44ca8624a4fb0e0a4a1e0e260a4a5745d9150ee44c9e89f0da1d43d86a2562a829d1d13207f0c725663cb7b0e43c9d972304a4832a3a30ea782f91a1d43ca4a23a4f8010c11558108e86a658928cb1761824c8ab13e3e821ec39491332251d17232c5595229653c95aa627a4945d91e0c72e52f)
(br 138
(k 6 18 0x6914e29e43c9b3042b89f0c12364b8af9022ac3696909b31c43ca90548fa4481a55744c4582b54325e46c5897226e44d1d)
(br 149
(k 5 17 0xa78538970b12cc918ad18e2e42cc8b0cb17c53c570b11ec524a7ade9285dd4f50c2a52f12f2ec2b4ab)
(k 8 32 0x1024cc57c26d632fe5dcd599d2262ec458cb06755c8e8c2a362ae44c879522ae152ce97f4cc2a53b4940cb44c815cc5152f047a26b7839865a66574b79272765f4b192f58417646cb15540c6928ad16224a5588b266a784d88b0c144d430971762d25493d282584d0933174104a184ca460acdb8ab35215cd086d04fb023f8c722622c9982d1769a85489d9332ae1765a9450f631c4c9a912e1c422d8f494304a714350426d231615544f8ab1123e831c4c8ab11e63c1889f0c71c458a4a5c8226246a298513653cd498226a5f49723a929271762d66592f17222cb30b094f2de2c465902a9830448cb794333e53c658ab1662d49d8c760499860943514162a29430b421ec79a91f416291aa20e6182599232864cca89455ac4583eac21165c858d812364ed4123a9295352432c20525276604c79731564bc599432fa2b4899512464d537)))))
(k 8 26 0x1fca9191264509350ea2c4b7951276096a79450b091e29e0e23490257c3f94718e27c9d9792c6515250a72a61cc5889114257c3f8b224a2a52709f17353cd793b2c65fcbe96f2be31c9ba9224a5989a9252861024882a14549507054a3a24411e929325b49d89f29e50ca292619f4f5330ba26e46c598b998e19423a598c74f4474bb2865e52305985b136a498d03e91eab8a19220c6838930575f423c5f13727caf83e9575bc11e54b120fa408c74544dc63829b1e958928b30ca46c959450d25b52f))))))
(br 101
(br 96
(br 137
(k 8 23 0x598408a315622e4984b1662329f89396a4785cc4d51909b24c8f135284598991522785d8308731525585e06d4644ed7308241c464570f22a44cade2c64fd5f05311e2845493f0a32648b93317c4fc4a48f4542ac28c5f61c2668c82dae66388c851439a5249d250ba2be3e88ca8e2424a43a9332a24fd350511266051d13545408e8c93226a548fe24a13233a43a322043489b25645cb185b15f484b989a87a07a5a88f1222be3e8a18a7a328a8399a94fc22e9daea27a4a52725c204585352fa574ba96d28e5144a55129a5c537)
(k 8 22 0x929124542da55a7a2644f51b0994dc1fca917b27a2d5290a1a9e2be2f92f11743ca3a76090afa4aca4a4e4cca19372d25749aa8a2864985389b12e28c4987f41c8c823cab26e29c398810a121c41c9b8fa1412049d8a12ce04ea48b189624d4f07523224ea493b25c15325d4f28a2f8999411175acb294527628e5097529a24cb3a7e1422ac2854f61c284b38b3145102585195cc4640b65cd412765b5610a954c638a0b0e20e8d84cc51c7b5049da6ec785247f1674f41c8812ca2ec2044f1122ce9fabe2321422d4c495b24e4eca49224ac1568ca7e28a5049a96753c3eaa216b1762ac890721a45989f96a23c99849a2e9088c8a922a8789f82f96b23c0d8530c61ccaf9272762329988784f0823e8a78a90fa49c9d8238be43da12a60e4204691272cc1fc5983eace5cd2b26e12e1f46b4a51d))
(br 162
(k 7 23 0xe649412e89a32092ade4ccc78ab44c4f2ba40c5d839a4e092a265c42e94d0e24491d26c4956902d89744d2909323a308928fa1192d4639331465288c92724a684b88a511e594a691d08cade1849387d266495510a540c9112111950cb89292ae184ae97529a4cc3e92543c43c9fa7630255c819752c25349287f0c22ecae96927649d411355242252f)
(br 135
(k 5 14 0xa512231c999250c714a12e2a48b9b132248a32232a88928fa5f42528ea365748a96f)
(br 151
(k 2 2 0x24525)
(br 71
(k 7 30 0x990e68e92522e05b2524d4a194727e5b4b791b11a1b43c8b30fe31c9908e9525b4b796a58c23816a8e96f2365849125c143264d0a2623a1b5612e24943a97d282215370b52ac16a5ac3a8e222a3223a939491424845387d)
(br 147
(k 5 10 0x25d2110e2445292d2362649b83f887292244a39352062cd1d)
(k 8 24 0x18e29e16b4fd2947428c5a90e252474be9953525a443a4a256494a388750453c9b899282a4815c3493207f28c4d8518d61a48b8b509b2a43a8409121449289b9668e9214642a29b94713631c5591b0f223a44ada0a12a4909533425342aa50d4f26e4549f93524231d1307f0a91368caa2126a48408a95041268c8ba27ebe89e13612e3e8948be51c6398726e21d3b1191191511651d2da5dcb188ca9e1a4285492ca534be88ea4a1f415a9094d22450d2904b102a084747f2fa51c1f95223a9d82a51d0be4b4d081f4a9342898b08711769089eaf83e8b50c20d22cc4b8630f61249905f21c638a714215a17644a42528548a896b12e14c7316a484585252fa5342322cd5326e31c4487d474464475252ac54c164a915631c8a87d5a42a42f92552454c6396115627e54a820fe8d8a785f4ec910971714844845cd1929a41c44c94a4a2f91b1564dc2e25851322e9f94909b50426c6713f31d6f)))))))
(br 89
(k 7 22 0x14608f27e588872b42996923a2145387d23246c4a41e51d11d1a49092715728e11e928652464fc8d94326e174126a7a263e8c483ea525a4a4941126ae8474871840f6478e611d21c3487e1362528993e0fa539824bc528b5)
(br 82
(k 7 25 0x8705714e18c498672662364c87b08b5754510a2ec46c9113e11b22cae94d126264d90b92569d88c89926651890a822b68e817c2148f16a126246428fe27c4fc6ca96132ae93308b242898ae9462442e4a11766393b41c46cab05ca8a97883a9e49c464a9)
(br 157
(k 7 21 0x143053a424ac9698f2664d91d0ee41c4c8d91152a64ccaa9292c22ad3f236242978214b914e46c5a84d95a1ec41c4f946264558c792f30495a4a25e304a1092a424ad4710f1b24ac838a127e9a827d5720e0ac488991b228d130a709f07d17d212561dc1523e81f4c126c57d1d0b211c28c774a41369095a1213054d0c14fc4851b14341c18246d2115250894a4e4bcbb)
(br 93
(br 151
(k 2 2 0x90923)
(br 39
(k 7 28 0x4d8970c654c9e90713e26a5398248416722e608b51252c43a87323caf89713e0ac1f8350ee284931451562a45a8c71625348d9292421c4838ce1195bc9097718e918305234dc3d8608871162ac09b16d170810be15c1e8650861243884b0d2a78470452ac2a87307d25c9b9232ba1e45091e1dc548498a7a0e0fa117066074238550ea1e42c89f24c5484b27e48cae93723c309822323b8a155c638909292d513)
(br 142
(k 7 25 0x4a42d43ea0e29c3992b12944c18a549120e29f84da3624a1a891a421362388392325614e2f9421212464948f53412926aa78a5a8229e4483ea9224ad792124e13545d3d14f41c40c0cea792120e49cab07d14c5189f5bc45d8f07d48c8f08f25c53d3725628e4d48d88ba7a5245192724241c9593724610353d411370bc44c9708f17c9b2be04b22ea791320e1462f93d2565343989f4fc45ca10971842045cc4b04e1ecaf89f0a618c1c8a129cc1)
(k 8 28 0x7324a48c4f93720608909b23d25047a325d4ca98f04092310e165451264d52508f25c25292b0257c26c228be6083048f4fc4856103888aa882052910455c551291844944d942162b6812c9b10a21c8b09290e5a80948b654c8123c3d826c3691e498850c21cc3c83288f28c23cba92e57c5098227c22e4a49b95f0d21ec509824b5430ee13641c9295d2521cc6387712e49c4587b0ba2d4892ca3ea2646c20e4392550418249418228c4988b15a949650712d4289714641f4731354fca6a26182d4823c371a453969292504a9))))
(br 151
(k 3 4 0x24228c53937)
(br 137
(k 8 21 0x7d265190d62449f0ee1824786085728c2524d9234843042b9172420cc23ade1212521f44892326c8910713e45c4d88b9121843f8911161dc93094a4a1292c25c4a8883a42195250e618422c5726c2444795a11624694891a424f81ad2526e4cc4c85730e5183f82da8654c4589f11563c8391726610a1c54b04d90713227c8f5bc932e42645c86287d28cb291d2a220e5686129a4cd3f0468519028c96b0ba24a57456a5224c9093f22e08ea4a4d87d22e3f8569326c8ba83d03e88e9121fc349824d84fa424fc3088b2d40e60fa624348b54fc4d96f22e27c14c4f1b2608a31252b4aa8c50ee55848c8f2de4fc998b50c22b4a1)
(br 80
(k 5 14 0x16f12b24612626c4ca0e4dc1848b12128c928b9474b68ad12146c41d43)
(k 8 28 0x474bc96f22e2d45687346438863d230a34dc9f93329a45c958732524d496a821844382149b09b11923c8392b21e518b50732b4538288911191cc539432641726c87a08d2444f25212b4a471026d290e628c5bc8520e5c8b5039a52568d90fe408838a728613323ca392313258c4892b2868c841cb910eaf8428febb8488a707910229ca31ec27c1fc39822c8129cb90734ac4384789116a3644f88520e4d87124c10a5c86ca1e19ca187110e2448387b16a30a4a0568612c65b43e86922e13e51a8648cab90726651c279a532614e4297290843d8111e117484a09293028e88726e12523d1912123a2b49110716ac9a360a592611c6d1021d43c87f22e54c998610fa08f24ca709b13e35883b161a42f89f8e628c28c9994b4dc20e4990a0d61f45190e24628d2b304ae823c959820a33048394e22d1513f13f2be51d6726e14c628998d61dcb78a320e27cab))))))))))
(br 85
(br 107
(br 108
(br 101
(k 8 29 0x137504528970a89452ae959791062cca984f04f46cad895a8e4dc9394909d8de89ade1261f892abe2a61064789725614c23d1308f13c5996a12b25257c43ac646c5a93b24e4dc5989b852a5646c4f1215cc5348caa6a789a840ac212953d59326504a691b193484939134cc2de51d6327646c4188d89e49c284afa6628259847a264dc9916f2264ac9a91b26e26a8c9294b40ea308992ba44c4cd572aa232969272b2534afafe0c623ca999f2ca46c9592709e5fc23d290c248423d3313a868b08992c632e9486115a224584a1129154b996d0d22528c8e492725a55440a822824a5210b1a8a4848c97328e55d2b1332422d45093b28a534ad9552b22b6b792d24e25c4c94a266232928a52420de3489d1664983994521a9ba5e0b29294bc6123453c95895a9a16a9288ca8229e1f92709991ebf8a7a361124ccc706f09e4b8a795711e44c9397f67d1d)
(k 8 33 0x17216525219d1b0da49cb695d11b4d49688912e244aa94912a2848f2b244c9594d13211920c2648509948c2b20dc349324853309944c16f104979326388984e941232484c50b413523cc546c18123cc515446d2912210212923c9586509ea093322648cb94945440c6ac98a4848d89143418e3088b29a5444891a08b23c4b9552ba5649a86729a4ac4289926e5289b9332524842145085d09991e51c95993314af89718e28a23cad93b30a8988c8f648d254741022464284d10e1748c808561c279a913aac92d12e4742a523264c50d620c1dc5108523c574694944bd0d0852444684da522664589497225e9093e24a4bc4f8852364dc3492908b4644a4b911a56818c9915a47445827a9e59848458c58c3aa320c428a824dca98a4a6a44c3289b1124789d12a1a424a6454125e4c88e9295c44743aaa22b44bca52d40632448f2661b4b1))
(br 140
(br 92
(k 8 22 0x42818d2f2645288b01ba5e5153312f07e348478b1a9e14a99aae24653d810399332e2ac89e1762151b04888b564ad07312646c378ad22a5142d94e0a54bd2d09694a102a08912d44bc1323b93d28a544a9893256ab8414a41a413c2a5131261224182054114e428948b64b4264408d21328392155c56a4a11e4f8504a383181d49165c4488b25223d590fa4c84f89141c2685b09924c46c312fa2525684caa21162892152410a9e8a0847842ade0d2a3aae102288a3a9e92842b562de4cc5989713e279732ca4b51d)
(br 144
(k 1 0 0x0)
(br 72
(k 7 34 0x10616f13c9b91328e4cc9589b1264c8132bb8d64794f09a19c20420c4793219cbb971184448528359324284794e21c2d84c8a525c132504b285d2a4c9869072154368871121523087e1323991508312f29cbf83f0ce21ccd09957c2948d13a6582cd2f10a1b42892511a2742b8672461f48d8f615254c668890fa59c4588f41c4bc604cb0a52cc4689b31c1645291310222c478b32b431c9f)
(br 86
(k 4 12 0x9a88111a26c47894aa2116528b312e2d43489f)
(br 79
(k 5 14 0xc66390a13447945055ca921447902544449290b64b4598b5)
(br 76
(k 8 25 0x8f08f12311e5486686225c398ee2664281baca266b4842b0228a318b491d1248998a2cc9692914a544498ab95f06114a2ae4cc39aa218ca48494bc13d69165292bf8afb0225e9698e02510a4d56f0c78855bc58d5923a5149a91b13c2159306133449897a5a0de18c4082998e44c510612a22047303d91d184ac88112f12f31c850bc10a10c4d883226378b48e6af8295410c24e827834a5e44c3f0810c2368b791325e1a4970a989e1dc8f03b82948f2044f23a0aca38371262561f8498d22345fc852be16a204498851bc55c4699a1b74bc7308f5a423c972a4cb09796f29626c4098e70cd689791b32c57d970c744c544cd15723d07)
(k 7 18 0x26a4cca0a4a46c1021a42e91e2489196a4a55725a24c528b30295510a55f41b8731125c5750968c2b082490a2ae4cd250813522d44b8314d44bc8d08f2a65fc13d5747454cb79a35a4cb0832d2494b099a26624c9e82ec9991ea098113332c4d52f0892d42354925a25e24c4592d0c218ca506133507)))))))
(br 144
(k 8 34 0xde2ae478a112e8384f25a29c9d8428a6ade8d8b789220eb885395a27a9489ea922c44a46d1414ac2c4278e644cb90b91621f496893266929350ce10a3d8a08ad14244ca492b12341c256508932269284191625e5387509e236948508a7962254448a70ba48c3e85c902479760ad20e214948892ec9d1290b22929387b0478b2294569761623484f0569764496a0b52e49f0479250e622d412c21244f8a115a4889796614a12b24aac86113cb894915a658315070458921dc9492d35e67cb093327a29cbf8b524644c8f19657c29e3148992325611c3d97f14a839330a532c564a71662548513e8e8978a092f41c89840a4a46cc7)
(k 8 29 0xea04954f5242495222c4e9231252d4528572be16cb48928821969992728aa081245a99657c8a8b92044945845a996294208755442045295a11e16663d2f29e564b88670b925c4586d2a21912043094b26e22cb085ca8206f25e0fc6686d2e410ccb2562755724628255c9594526a48d4909323c2e4690932cd252644944b84095a2a49a83127c4cc4c8ad2243d8978a795d0b68682640ac4caae1028983da3648ccd2921cc2b4bb14923d2525a24a9989296a5882a68d9932261cccb2b224c928ce844aae594a592d2765cc3594d16a5048da665bc24cbb099a4a1264c9722fa5887b13e8e8c7))))
(br 88
(k 4 12 0x24c8f25659caa8950ee2e423d0325a24a898a1)
(br 101
(br 108
(br 151
(k 6 33 0x9294f0a62a4568895641488f11a9383716a304309712d2524d19831464cc4c89294118e1fcbf92d05e2b44492224a9095127624c379291454ac8c937)
(br 137
(k 7 24 0xb294f0d210a9094512221cba8a2a2e13353c9d95327e184a2a3a15223cb511d6044cd270c11335855d11a11e1dd350e61334fcc70a90ee4c8359551664b8439611363f8949452ba15d55d592fe2b24cc9110e27e8ba1a0de2643f11d2522c6af92d2aa49c25ca2a7629e998a398f23c23c959550fe53c911690994cd3514f48525)
(br 82
(k 6 23 0x2f226a23a9b95d2662b44d840d1d302a792d322564b3840a56484638991374ed571422328d89d92e0a0a6e4a4909511428ea4e0deb0955)
(k 8 27 0x9b89b91e24ca8847a664841352b22e8e9810c6554b098f15f26a1d43491929a484102af8b323a0dc4397d32e4d48b95b25628d410722b23989308f0478932a21b84d0e62a51d13604f0e6938971224085a89b1fc29a28439949474610939021f82849b26410e93891126a283087f26651caf8b55554f49496823259a3a9488e8479324ac8b8932668680c28c88c90e53495951474299591272d44a49b93226e3995512729eaf89587e0614745a89946cb089991725286afe1021221063a89912e4788d07e4b4959532be4a56f11926e49cb19512b2142a29672b65544754910d15726c5696a57426c2793226e1f84da56256a7845d0d206b0a7e04992e45c9995718e9fa7612e3266043587718a2d4818971520ee25c9b01d52540c4b91e11753c9908329e18c7f13721a724a79b711940c4b88bab29f89490d0e62842d4a79a126a3fa568e96131e5bc6f))))
(br 96
(br 140
(k 8 25 0x2263f81fca79134cc6288f13519a81887584468a7a2a6249084352923a206a78474488cd4f51714f5245fd470cd11e9983354f4ac23ca793708f4cd65242136314549930fe9a824ccd18a2048695f12246aae19a4cc57c991575741fd0736ea288e8cd09922621a8e8fe23a478629362aeaf92104c8fe2c28992112e5958f05d1022448d14141c314478deba8b088f0deb782cc991570ca24c598ad25619ccd11e26c4389a94e2d46041ad5928e8e84cd3529e5749594924257ca29515840ea2051d312574ac9795f440ca98c52c24cc8695b0e64851709a87563c59a5208728a25c5694711e2524091521a524b6afa654bc95d0e65842658f184226474a78fe26c4788722e4684c8a7937474475530835e43348d2da41c334735053f11d09126428887252087226a78ea10e3784d91a50429ccd0d62b24d56f49453d1b04191a18a20c9909a2b52f)
(br 144
(k 7 24 0x8988b87f0fa12b26a4f54f2764fcbe9930a75045a86926645c5d13b292224948450c6122868de2851d08524a47889ade13f44c9590721a2d29a92528221a3f88f1135bc134ac9224084b8b79570fe89894ae661c929415149784a44490229e45d1d256112838174890732045686751d21a488a10fc41d411074bc2faaca4a9385047f0e646ca690d087494428911362569493b25e14c8d)
(br 71
(k 6 18 0x9289335e4d9151665e42c86509289ea2e4dd1d14f4cccf849a2a2cca293f2de4bc4cd8f24e2269aa52136868a792722a26c91)
(br 137
(k 4 10 0x33533095aae5151d27a31e928fe31cb7935)
(k 8 24 0x9107f039942348850ba314b084911a29e22a9f8c55242843e8b51bc27e18c455af5242c9228e8959253344fc390acace21c3286319a26c9e935092584810a48fe5a49e86f5e4494475494344fc8692b10d29e45c49ca694f22e9fa3a23a3153d0a289753c4f4a7afe46d351275bc4748b9271615649eabe0a73345651d26a15ca396f24e1fd25083a7e26c928b328a194ae96f31c9912508699a4c90722a97849422ab393724a5449ea3a11d1f50d0cd2047f17f2ae284a32765488680a45a86911a2251d5f44ac9994f63c5f53d066926126afa4a17f2a25043793d16a4951d21a45cafb4223a53c8693f5341fc23a3f99a53c449021263342348921c58d35054aae15115cb499f2fe6686b27e63c8aab212529e66a8a24ab78ab8184871bc4949706f31c31d6f27a9d80dea7a4a8d82047f08d434b793f16a5149a91b27a938598a0a1a24ca298526e1ac9e9494bd29)))))
(br 67
(k 6 14 0x3590a1f46391727a0de4488f0a524431d2514611718e28c3987d5648d08388924a1f5592d21a463af21270e549)
(br 147
(k 6 26 0x5fc9f88916a2948b96f28a51c9a94111e53c4853d14e2529789116144c959752360811fd0725a132a4890a2a08150525)
(br 162
(k 7 22 0x8e8928cd44cb28890cd26c2a8692fa1f40b55451912e334a5040a3247851c3344e913565192de25c464a516f59458c8191e2b244852afa489710cd2429a819a3153f464268d9b0218aa7866ab21644087d2aa294b49290a52523143e96112e47a8215116a1744b89d564d09951614d4be9712ca157584b395511e4dc9294f102a085aa522324483d88f2ee57c378c70ce1cc2e8972943351b13c465490c74eca692f)
(br 144
(k 5 15 0x11329e26c4793d0fe0928e9610fa0a51cc6392f0fe4485295a11e468a78c245447549)
(br 80
(k 1 0 0x0)
(br 164
(k 5 18 0x4fc2064889e89b2ca28e929524349688d8b54a4bc8a727606f5047d47426c8918a2745692f)
(br 140
(br 76
(k 8 22 0x488c728211e4fc4291710d504a52be2661d56120e0fc16c3188f0c241c6394e25c544b08e61a41ac1ac3a90d20e4a4b0ab23f85049994a28e358751665d48b84d96ac982498a11e4fc2a6a8aae4d483858d510a94cc9101fa6659847ae20b3544730c728e2741dc4b8a318e5287308f63c1ccb32bec984fc599072bec58c707e2084b8491a45449b18a8991b25e23a15743444c1cc565614fc8e8acaae58d792449495d15d0d623aa88c245c0decf95728e4d4d9a820d6b791b029d9f106a09374bc4bc5046f314574378a88fe4d830951282a799a28219a4d86911354444c910d62cc2443091e4bd25)
(k 7 25 0x13d2944889f8de1fc5853513d06b037a9e226bf91e1fd5120e23454442a82061505931411a4245170610cc5848b8e603723c584a50820de2a9070ee1ccaf8c50d224a3a46c978ba8a088d16619ca78c50b22e917042668a79410fe2286688d14c22e53c478b319a4891b25c5041755125e4a4b505d11e13c1fc690891bc208309021acb792f18a9280dc8f12e11e898378fe3349b))
(k 8 22 0xe62664a84093a08c1a81fc8126c08897040a1a4d4b7a260feaa94f16607f2048f03fa264484091a21a2821fc8129e2cc4792b2264bc690b22c211e4092f26a44c378cd1f4099a823b8a313f19a3f93d166e099129e22425e998a30a7a3a3f8b3072b09352b20fe8988211e1340e8110b22be29e478730fa29a40a3a11e1a88992e2144cca69372ee56447a5e28c1461bd4116644c9e86710444c4908f46ca505303599a294a78b326a4c8b509310a28c118731bc204550950ca274468350461cc6107f19c44c8693f2364bc1b91e14a11e40912073265151911a45106696627e359511254bc4481b8de226478a316a4f571))))))))))
(br 102
(k 6 27 0x6082e5291321dd1d0838912f2494959472a60ee4991d1362b4629324d444c8e8929365049797710621d57236234a78750933051908d40c252608d22520fa5c902284548b3)
(br 148
(k 7 31 0x23a6c8a727e53c9088f17202e49314654cb395d02d249a26aba2e2349a92323c3989f1134dcbb0834ac9989903997653889a761734948982f09a214215372764ac24ca70fe3e81f55727e27c9b1252260f64d89f1ac59c899b260814e499824849687729e23c518d91725a85348549c22e5c8a70d65549389b46c1b224c899825143d91b2de2544e8992cc46ca501a424c8f13e60cc98a32765c9764dc968770d6674aa8991663652f)
(br 82
(k 6 24 0x810855448691d464518ad1224c84f01fd07465410d64ecc714226636489969276464518b54845994d15210d31d2f24e53c478b9)
(br 147
(k 5 11 0x6f08d23c9789f20e11e41c8690e608a2a6e0532ca6092d204898a9)
(br 151
(k 3 6 0x31448c8f20e2d4a28a3)
(br 141
(k 6 25 0x478832e4c114240889152524b386bc8b87318a5143195327625c519370a114e9092318e1dcbb4749a85ca0e2446c95b0d91fc4c8b3)
(br 86
(k 3 5 0x264494a11761326c949)
(br 96
(br 167
(k 7 20 0x2e6409031420548f0ce29c3794917314b4948393705948f1464088520c959130850c50fa4ec9093722614c83977204508a08931a55704f25c2048d0e61742045846d22618c3385d0e614e838691421fa3a0812824845496514e3145093b47535)
(k 8 29 0x27d4122a28227cbb29213f13eab94508519c4b8872fa1d43588314e59481a3213e6c85d8de132598538999364fc4cd7f2e61a41fc43aae28c27c9f8b51468383594240c55c928a13641bc8306293e4ccd09a332a61c4c94d2e641caf8a116a495130aba7e5983593b055db3504a98a917220cac8892fe4f53f1365cc898379b2282599331572822ec4b9331674ec6c97348441da117f13c931192664945a9872965a4214932ca534b99032765246c94108bafe50499a7e18eb784fa6e1362cd5f12e2ce3784720ea386c91309b5044186b1372cc9997f48d1d12520645c3e96708144c2ce8c9261bcae97723c4848c8cf965266544898b31b255c3653f15748444c349768e90329a13f364ab9074ed35))
(k 7 23 0xb93142d439867d412ed1d08f53c49890a9211915223a5bca38a323c898730ba5d87f1264b41f499122544a488e9361461ec504a286526c27c3790a6c86391a9280f64c9b29d8314d92fe20c5394f11e2a48391353444cb3))))))))))))
(br 98
(k 5 15 0x8923c276266869452c24848aa8260825ca12762a44ca0e40c9b0be43c978b9)
(br 144
(br 89
(k 5 15 0x5c9231ae474345131251ae434610fe25c4892b2661ae24cc1141364538a3)
(br 83
(k 4 14 0x53c9321e4bc928b911e13c3087f24e46c508b5)
(br 96
(k 7 24 0x26c8704986949491953125434b9837a821d4449ae276468950a4a4a47849ad625699847435d3b24e56d0d27c12524c4a87523a504d741c1363788724e23c1bc97244434b509504a90216a8694f35a1fc8d88f1574a425c8726cd905d92b1229298729e1ec4184d8d714c9496b26689892a2e10e26ca3)
(k 8 31 0x27849a4a6b88d12a5648e92714a26cbb0de0bb24c9696929a1cc4189b0a1494ac88925c28a5da921729f83793e25e2f25d80ca55cc19ae204448a111a26cb997643c8aa4a49c4ac8313e294ad07728c0e220e21c4a8733445197613e4d98717353cb5a2620e5043192913a3f850a2e24a4893306913e45824c2e430a0e4b48e8a1040a0e3a80ecd70d71dca189f49494841a265d9171164cc3f8a314a2448f0ac86f06e21c4a8932d211e1c4378d2224948d10ad5e4226bea7622cb591713e5d8a50aa4744889b1463d80de1ecd72ec9a94514a4744389321e4bc20e2ce928d12ec438631162948f0fe2445195b2528d823c5354914355c939532524fc3783ba1a5648e85b14225a928632ec224ac9291428993b0d726c4a49f1262445196a12f25c9295728223cd9))))
(br 83
(k 6 23 0xa19064ac4a87510e24c52426c44a522d84f8e62823d80dc9f57c28694afe129434958be06520c8f09f2cc3f89ba1e6082ccc12364dc5a8734bc5c8668b92b4968a1)
(br 131
(k 8 29 0x226349272ec53d0d27e514489331321bc0734956332652ca28691265ec9a9432464aca99330d923c8984794f21c9f982172978b38fe0d74941d51d0ca54c4e9371122e4388670f61b2478a5a9a0e6969350ee264aa94314222c6893e0a793650c9592f0fe2e415a5c9266b9351324b45087b0da22c970932261849391d0de1fc4884993626450a2a0c124644ca992b2864bc1f95529a2849a92d0f66b96a0da66857c4f92f4949593f23653c9a91512e514508a523a2d4a3)
(br 93
(br 142
(k 6 19 0x11b06f0d227e5495904d92627e9da521aeaf89da6e27c4943488923c0dcb313b44c26c23caf88920611a549ae27c4351314cc111b1dc23cb916a4b45088b)
(k 8 27 0x2362b49394313b26e13619a56848d670932cc3193735c29e3b88f22c08b1bcad4ed290348d726e51c8b8b523d410a7a824ec3d95140c55c11e40c36a9e17c9d87911235c318b32e44a4cd16a2a52f0ad49c16c9f49409d20c9b91e49c20d7b276104369451ae868a7852425c691a34a42f86d0ea2b4d70e65fc978119413344a49d93e09735cb34941414a4cd26e19a2ae4488d12a9d88f15246ca69492da5150d12945c9398207149430e48cb98952826b8a892e21a2526b89526aa284da062529f98224a3b8568f62828b9270d72e4458599a22d52b14a0a784acd708f1dc9a88b494ad13e10223c9d98263d2921a11e8b8b544c44c5644bd0322a4a4aa892a9212b26d3b28658c4993513b44cd10b91cc1dc495132364aca789714c4a5451132d4529460ee5044794209b9464d4b68950f66894124e151494ad0d150c528929433343451b22e2265a892a565152d))
(br 129
(k 7 31 0x11b2924ccafa765745452b14a5ac3b8a692e2250d018d1d32ea09810f25456116654c4748d88349c4e827d3323c8a9230364548950e65343888114a2251b4349192713e5a4b087b4dc4553528a564a18ad06c86c8752d6b094330a18c26c7b2fe104c132e1b223c832560de23c319432d66254f0329b24acb59432be4b84196a5240fc6c95d312174aca1a03d8de21c2da822d4bb83f0ce5fc4ba362843b84795a06d3649313a515250fe4b423cb9)
(br 108
(k 8 28 0x5aa9a54c2788314d2cd0d14f2443d8434524279369495155c8784d9372668d8948ca48cc10b3564aa886a562ae46c528650ee284a58a911ea088ea26252979352862b40de4b9290c6474958611665048d8830074990aa1341b92b2cc3880be3293225c3a8f60963c84b84e58c26c298c612e5683fa261bc99818c12c3789e1cc9b20c0ec1684d0aa51c3292221a0de3988328225c3a94727c2be46c4c8e652c4190f0ea50426c878ca4bc95a460da1a4a294d23a2448109b0912b45992634213c3291e608a94942b52d)
(k 8 28 0x25c126929364dc1029289493713310650cb998f2d648ca688910222a9b82b5251cc59d1b1a44ad512c25141b48e86109f1fc2394f2e618c3994924c9b30403984910650d494a4a9937132584a2865304a8966059b861261258f494a68a52824748d8631061ccb98ee0568c124d250e62d4b9a2626e9680de2522baa493e53c938870c61269584f26c26c890522ba1342394b0be44ca292726e4ac2796613b504a48b524ec485857351c2564994f1364b84884cc7f0be27c9b84128a194b30fc13e4986916c1fd1b30425d2f0931dc96a1a12647821e1c45992e9288f25a4dc2cd0d2365c8a1)))))))))))
(br 139
(br 91
(br 101
(br 108
(br 87
(k 8 25 0xab4746889d0285594355313d5040848e8d10f6958345410e29489492b234284a512947c2a631d1d2725144e88f0e657c939254c4282b994721a47435e93820d4153c8691f14f1c4a2a968c823d0d14f4a45154160c0fa4344ac8318e55d7311e80894a6a2e629a55cacaa647492a420f6594a6863a7649c5852f0ca2344d452a6211ea095309943449c92a5225231c9296128a4345a8ad0ca1b45045492924e468754641f43988d0479251cc9915a2848c93a15a13c939850460cc3180d2f62d6478490ca0c24695727211a2184798a1b43e8b51352844ea42a184e45494b26a8c814aaba622842329ca828e8ba96a23a5cd4d0332745042e6869352869c932262ac89495a28a43494aba276b088c9a227228261d4521a2829a8d6a626fd0111d48423cc794b28e20c809312be106b390d29a56ca192b49d33)
(br 82
(br 149
(k 5 11 0x2692d1cc5354524e14e20c2fa3a25e9e8509a513a5749e90f24e4b53b13b55c47d33)
(k 8 29 0x9d8c711e49c5853313a29a284be91d2be23c9395d21e4fca29652d25649c9350ab31617c8f89d2c20e6a994521e4ed331334bd3d13b06f4f4268730b217c3e93510623c6315323ea589e898aa6948a5a5a2ea11ea18a187b0de4192128205b08a17ccf95f2a6344a18c710243d651314a48f92d28a22c4e92126a9981cc8505f67c4092128a2664e8a09162349a94e28a4384bd430ab29c5cd530dea78999312d631631ca796b2b65d4a288618d1d4642ac214690c22844c83c91a4bcad0b99a2087a625049c96711e54d1d25e5e53d26a2a6a280ea4e2a6b098313d50c54cbe9292b496a3612f49ca985f0d11cc43887a9e266a684b91e2845143185e18b1425044b8d64e4a286f13d2acc795318b5bcbc96727e47c1054f1211f53b13d1391cc479532662343ea620f660cab91f11b14517c9fa822368788d11e24e2d44b94327e43c469a24183984f05a0ec3088b0f231c1cd3311a5685e54346501))
(k 7 29 0x11e29e5049909954c9898b2fe1ec1a49c89724a1d48f99128a4f45594b2e23145cc990ab13d54c4c4a923ea08a9a562f24e493054a6299827a8d90e27a3992f25a5149590d23e10e989332842ae9594510e4ccbc8a5a4a4f5590b51068c85a87d4851d03e8a09022ac4c8a14749090108624c8d09903492f33a47c55919474869612b22344e9211a25145693121c54a5214e141174ac89316a234992c23444e8ad2024354d0994d4c1943)))
(br 104
(br 102
(k 8 24 0x348cca3210a94893943141464992360a6132478934bc256acb022b2464175291ec4a4b493b624464610268750da194a195510aa09650994bc1ed294e44cc8d8ac87b1cd4d1010e26244994d282408868a725a594790190924a43c8fa1410e6999190ea59cad94f2ca2524651f11b2664e55f0f25d4368359324ac8d08d27a1d53504bc46473214a510e25ca288f13624c3086d10246c3e87929a9880e64ca325549a9652621ec4a4812b450429e4c8ad2b29487909a1263d89eb360f2978868a60ba3188694e185250a98a0a864c84ca6a1843c98b32a604505270f6404b69314542965152911a46cb695525a4c4529332ca204a692a1260a6468630e219c4c88d9331cc4a44309343414a479311244b84d13329ca9)
(br 87
(k 8 25 0x11524e11e988d256454d4504396a1087b066256298851212b439856a66948a9047a1a48416a988f60e42681f1450b48f86114b0ec5156b14331c4384b83a96b23c428871cc1d54f10d60c1ac9983992e29ec1835a1a21443a020e623c4a8873063183a88312a9594a047a9e5e4af95721e2d6a28330de0e23e88550c26d2b0a621e9988726454c5294d26a5145a84ca02106638a2a1e21a9889ca66494505214ec53c1251d5430d69495b2b2434228c1a664ac21c54a762a64ec9912914c2844288f13b264308e626252cb290124a2668686d0752644a4b510d4ac4a46549c1ac4cc992b653c335cc23e136a288f1a45087321a4ecbb)
(br 154
(k 5 17 0x9892e4e45688d13251427e4197628a46ca092f1ac498568a531c4047d0c712643863a6645454927)
(k 8 31 0x21e49c8d8d22044784526c3d89395a1643c93925e5b421e23c9b2344a54509356450c50d41256484869390f223d832d610ead88688752cc9894aa625299856a7606924e5ac8d94b2a60a42c87b4a4730bb24e5089390f11e4bca994518e1ac9915228625c10e8688f27a4b42288d14346450d451cc4189d8869195143d8630734cc6b025c6150cb993b53c28235847a625489d8a2919276a188110e5cc3aa4e12e08f4cc1ad451ccab82f2d6204318c70eaa98514514830c24ecbd95f03e4b8812ae0dc248630732866384da6626841807aea56454869252252a696a2d617b20c4c86e2664344912e21c11e21aa6a6650c388871d420c94a5a53c50c610c625e4ec80a1e0734ecab94b25a4ccc72144049d899a9a4b4a089da7a2768f894a9e29a98a42039a322a6908a987a5c49793b2144a88712918c4cc8d29ca5))))
(br 128
(br 73
(k 5 15 0x4a50f02a48d1362b48c99a9984ea6a4844385098e1423e8b50b5264264bd)
(br 84
(k 8 30 0x9495e26a4c44fc5848d8e6a09294cc4789d90f20443c43d4318c4c58108f15eab85285048511e14c8c8ad23e62c2a8a14cc2486517317e4698125660c26252a862769a89920c1311cd3354c14a9a84ea563e8528204a50fa2b48c93908f4a53308608b2740bf4cca1a76624d488f0be266398d64648d14318c4a4468926684e8a18925d88d89d25613a55c8d92f2c20c652a8654c55a9e116538264712d413d2948aa8264c4cd532d64fca784ea8656c9598926a5948da4e0ab4ccbd)
(br 80
(k 7 21 0x28613950cbc9411334ac9ea8a28693895aa60aa438214991214e44e93d1564cd3b13927a2b69990f2ae485730a52724ad311431321ec4693b2fa4cc9396f21a5142ac3189cae6c784e5732b650c9e8735042669a93a26a53d210c728a4389397913a5542993f12153d5356449c5597a1322f22669c94a54c2948709b0bc20cad09b6242d4bd0a55c51b0810419732bc176a2aea57c5a8638f24844e53314e5285d8922f569)
(br 76
(k 8 29 0x27a08f0528e623c6b13631c9f95f13f53c4287d0ea29d6517a3145a83193a2aea08a2a5e30e0c625c9daf62d52750c0e2319191454f429d2b2aea9814e9394a11e15e938e664c9f91f12757c4ec230af1f4ae82ad2726c87a660fa53c2662bc9b13a4bc4b86b0e69391b25654c330bd15e468504378970c61acaf14c514c693f18a5cc9d9571362bc8702293611e5292909b20414a93a8a14a978ab0458d62ac730ea0ab2948508b2341984d8fa31c83)
(k 8 22 0x7912f135133214790ad54c29c3e872ac8428710ba2c8b289b13a66c439695e48d93b0485590d252a1e14e0412944189711e53c439755644d9651432ca4ac86ad2a683c89208d14ab4899a9a31c9a96110a66430a822b227666b12046af24bc4195310e3c98a2b25a8184692f42aa5146287d19a5d4af88711a54c9884eca548559312332a0935236938af8b098e286c58491452b453d0f17a13624e668ad2861362b445ae643d3309d14c342a9a560e64383a8529764185296a94814a5954516a574a0a863145e8ac92f4cd19)))))
(br 80
(k 6 21 0x17314f13d5cd391715842ed5b1572051d28a4b4aa8c4a824d44e49393150c4e84f49b0bd2947912f5644f4c504ec694c51514109d11a3487b2be43c4784da4e4bc504af49423447430a622c83c85297d4e51f)
(br 144
(k 1 0 0x0)
(br 157
(k 1 0 0x0)
(br 140
(br 60
(k 5 17 0x24e1329993d2725288d30224e4389326a2e2a792b17a14aa28409361a407b274a511e20531)
(br 84
(k 8 26 0x72c2958b2fe4fca091f16511e5c4c694127e25c4a8ad25e43c46a8621eac84fc7156c2bd3507313d2bc20c478b092f11e11eb990f1732f25791f1ad330492ed1d0730a09314ccaf14b5ac3198363c2665293a26255c4bd611615ac559832b65bca9a9e29c4985049888d2ba4d5331335b41455913350c9494f1710e2b490f33431699841a625a85788e8e223a398cd1315b4ac8a712628654c8fb0215ea08ab9022d52b1330b550c294bc99f31a63c5392b2b25040fac22ed27)
(k 8 32 0x4b49ca4e634ba9713625e46289b21a57492ac2624d498101ac611612d48f18e2ac8697910a38a629af14e24d1d11a23a348bc8710c4143114a55142e630a5628a9a8b5927144474a999a0d65e89588e8c75cc5a88eb1a5144f410d6d47c23d2713928abc89c89ca96a78ab86124a54d5b14b1061ac8e8c524e2aec9893aa6c089c8b550c53c86899a4e28a820820a218ab213a2d41aca29832f247c4295718e2b49589d0e643ca18c228a20c29c632945ac39a6625649d2f0621048116107328226c5e91e514c181ad6131e998cd2562722050d1390408d6b089b14e0c466af213d1854318a10a514458a511a2824793a2481ac21c81474a283893a16a4989b19a29d69)))
(k 7 25 0x184a9aae57cd297147498838a3621aa1840ab2296c78a710d2742ae2499a262a68abb0629a50d250418c2274538cd0f68782f9262820fa9888e99a4acab8a595728e5f4969392ba63cd28612ce194c8b16262ac89d0afa3a274cb95929424d4305f5c49a8ad2aa998c591d2829389e86515a47ca192b126494b5))))))))
(br 93
(br 149
(k 8 39 0x578c64d98704649494727261ca091b24e2846f10a55c4e89519a0c6a5b5e29e5288b0160408bd276a78a64b87b50c13657b7e64c548cbade54c3452f15614531e474a594f26c5595359c4bd7f07e29610a6094e25e2c63786604b99a358c1162474548688de8f847cc10ac846a52174c124a1643a9190a92ac3995e0a92ac8d91912a26c690c11e42761ec6291a3783791f2045692d0468a9a3a49ca2851202608b1102508b504b95e4a44288ca620ca9685d0af1f4398284b11bc4a5352361364088d344638a520c2a4588549a246c4086715a28410d13c348792022045097f13a2d88326c5a8c717a11c930398ab0834a44e95e0ec5bc5356726c20ca909b65c2397f06b29523)
(k 8 27 0x16b234558ad13a294af24a11e588bd1021e4514a127e0b1345210bd5b49691520211c4a415e6094d16265d4524a454808a12da1e4a588cade17a5944f91520255ccfab22b29695f0ab95e4b5670af1bc9f9361292bc4c48f94722aad93f58c4a42c53911f494ac8608b1057a524d8c70b591e26c732ca4544056d50c9699a12916713a284af119514a9a8653496a4e15e1a434413a34a424d91f125334304bd1792940f24f4c14745650d1350349024d8a517a2bc508c140426250d25202294508592a64548684723a3348f96221a51426aa28bd14a1a22f44d92521a39a860b1514514d147c52c53c9b31c2849d0a52ad394ec246ab91f2d2204238bd23a29c359272a456c1cc4eccd95318a2c410c9719aa18331262b655a9e13b09b1bcc992725a54d4f3441cca905ea86cf810c9310a4b4528b299a54cab8a924e56c1fabe057d3153d6363c1bd2f1431ac91830453a3a0d2a18a520d1b))
(br 143
(k 1 0 0x0)
(br 85
(br 149
(br 95
(k 7 22 0x9255c184c10fe062184c09690691930b95cd1d17324aa098223a459260fe9a84991919a468a0a4e1829d842a7211a628ad1522544c49494127a48c4d8ad0c22546694a23211a5485c8c25e88c93a2724cc498998bd46c51493982808534b94b43042c931093474d9)
(br 83
(k 7 19 0x1152648088d284aa8a51024a48c85c8cd4b40c11ccaa92d03e31419b1a5ec3788d2021063f8a52141425c88b1322342948336430466a6610a10eaa8130ce2d48c81f05e3143e88b11a26c49d331425e8182668592aa2845ca9e36493)
(br 35
(k 6 23 0x126314b59592fe4e49b5949291917a55c9dac654c4748314a0852328e8cd1264052f15218e6c89d83e24a91933)
(br 94
(k 5 11 0xb91fc4752f1262044d8b095a24626c6f02f3045094f)
(br 53
(k 6 13 0x8082148116a274d92aa2324c44180aa025288c91a11d11a2bc5fc9713a6ca5217f3645289713a23419893202b38215391363648093211d35e1f43a8ad2fe5c88133420c4b88725e5845089d132234808950af1f4a9)
(br 183
(k 7 23 0x4d8508a62545489914ab1823a178d965caa8a518cb59532ae578970ce13639828480873116418a91b22e4528a798e18c4b8de106d788093106c8b909e9c9152d62d56328a9181b89295e54dbb0c713653c2788daa62a41987310a24c870a15fc4e92f)
(k 8 27 0x31409c628d91321f422813958cc11b2bf88118c2847b07526c83116274438970ce16c15e5c8e6294404cd16713c13609926cc1116274548d9102cb8a631c2e44988e8b90e62842e42341b95e254234871424bd632aa29402e608b924cd186087f1423186c8364af58c3686ca4a09cac88b132204398a619c8319a0c14a49c84914a1a45c8611323144f0c125d4f03486ca3a294998578f64184a54f08c21c4a89b14c53c5798e25c6f0a548c04692618c3986f12e64cc116a1823a83190a2944389d12a0535cca10612a423a4197253caf14b4bcbfb5e098a3a21c3391920c5792935e22c668b514f3645689712a27406e4187f24c1263644a8cd12e2743f85b2a657815eb195315a4048353c2791a1065289790248c3b)))))))
(br 141
(br 95
(k 8 31 0x3685b204288610ea2623e9261fc99a5219a9c90d092164549822944a52125a56c5e8ab97b2c254c4093313329e2a55f2da604ae94528e49c9194b2aa4b44f515049a521b43589b5a42155b0934e4308af8a79570d648c932661cc9393911d4b4b284d5041353b16126623cbd0852da5149c9311824952118128a4749ca1a0212621042e90a4e4b18752ca27a9488f0c248ca52e42ca548cd276276b492128a11e20c3d98256d0104c485474208610a2174b294b2f248c9d94524e29c9684792114e9284295b2c62524592720455d0d15a2f4d9)
(k 8 34 0x83092a3a17a57cb92b63344689b11eb394e0cc1cc6331e27a97853a1a2a43343fa0224c08f2a6182908c54745e8948e60b5a3a47b2659423a909369e88eac623420c948a51530c50d92e45e8cd0e629573474cb92725a5540934f48f19a284279551360bd250d958d4105cac68a854a1a14d4746295b2c64852f0a0a4ab088e86c90d24ab98a519a31c304bd22a14513a9292f32654d2907d2a45b4c493b485390cd2425a49d88d12629c4745c9572425a42c87d16a64c6287525e20c3f8366a0ae69e86505e14e9d8b4942252a989ea7211e469820c158cc70c12a4106428ad13a2849388d364334a54c42f46293b1272d220c4c98d2765149b19a808608609b24344c86c88314a5545e91521a5c85b12a2d44e82e51d23c3184191d1f4202b999a1824d84d8d231c6f53c1fc3189321a63c6b0a090156ccf93b2c699923))
(k 7 23 0xb9824d3911a3344093526262cba9734649d858d192bc54d5525a312126594a097e80820485133404669522324c89e9193644e5151422ae56c968bd142132042936ab8af16a31c9c93f28a1d45e93b30450929504548d949426c8084091624c2e47f0f62d4628c709b3045088715e26483)))
(br 128
(k 8 23 0x9303c89d8721bc478652e25a4c115a2754d056aca408b2846a9e514a193d1334ec252b2a56134cd02f9264a417e08c931a225c668f223c18cc52565884282c4cd4a4b486f2de23d4104ad65214479ad28a2c4a504aa82234162a79a12fa63cc49411392fc3d96f4ec478920498c711e1bc999829484ea825b43a817e9c96f2be4a4abae650c9584b982588ad13129450c999a2126595451a4454a093926648c948c72be23c959322769385344cacaad84c9410f61bc4693b18a5089d94326643cbd)
(br 144
(k 7 25 0x2724b4468b514d304bc9452ae31c5a5352de3145e4d114d56c504608c092d29a50422c4b9723145cd392c4504b9b129285c8a52669e824c9da822824790f1416fc235ad2142e49e97a26a2c41e49718a304504b90b92f44296f2fa5092912d09c9825ac4a8a50ea57cc49792d22ae458611392c45a89728256c2c52d13d285730b16046385c93328a604bd0b94a51d)
(br 148
(k 8 30 0xd119a2fc10d250f62b4468a086883d3348a87b03d2c43e86915a19a4e8b50d123a639260b1454950bf29e262494bd95f11d43c5a88326a17ca39832464cc14d3348aa62494689232724d453c7d29651caa87b1722d4bf24c17443c5a98326a49933272554a70bd857d255cccb92324c9992b2caa0824c1c4810baab97306d23c37a8611e2be0c74c45cac660ca191524c9188e97e12451d0f10f1345a9330de3481b90f2be21c919431064cc3681cd251063c8b52c4c108315f0b98d14954f21e60c3893524cb29332462943793223aa29270344878a790f0669021d44c4850c25f88e8d2c48ad16a20c4c9972ca27463955246b994324d3d023cc1362684409872be644c08bf2828e90f22a5e92d)
(br 156
(k 6 19 0x2fc58a76474918928b10a6a668e92313318a49cc48c735e264a1a7629e50ae631e4cca7a8a3425e8475694b44cc5f4bd4f450492a56266b288e88ea9e4c5150c122a4756f)
(k 8 28 0x812fc9e98f24e2d44a87d11a276689452de0c1264304b1a961828a86890657c4b886aca12e5f94524ea78ab94f56c9a88ea56132604a693325696850c3054f0e64cc919325089592d2de49cb18832462349a8bf27a47449031182588508d10f625c8e8de0b1474a191511525a5c95d266b485f89a8c1344998b511655c4989d18e57428a6681cd1d3042c4651164cc5a89d06131c604ab9a22f22c4c188312e2e653d3b25656ca1a1a294790ae8f2248398534b124a3c8c74b493868816d691823ca2a055c58a3a1543299a4988b0d21734754d024cc1474af95b5bc3055d09321e9292712d45417e348da11d2fc668c118a4b8498810c4474c715a1264e8ad8332761a4609421620da34a461a218445923294b901b86d09992617e878830c631c4cc1828792618c959993344ba3a23a8a9721ec4348d141344474a111d1a21843d88d294854c4474bd)))))))))
(br 101
(br 128
(br 137
(k 8 20 0x16b49d7b1220ab2fa47a66266a18b527655c5852b23e08cababb8ad2e625ccd98933e9c84d48f08f535211390bf27a9094d23ea9815c2322ba961369fa6a1142389a97e0ae2a92108754c8f83e8912326282fc9b232558508c54ac15d3331c5342ec9b1520fa5595d08f4cc23d5714d50c8d0b0a7a28e909390bf55c398b7a564eca194d0bf2960fc3788b0be484aa8774cc2648c8a90e6564d899715a4ecaa85f0de4ac2ad332869a84cc6f10e2a65fabe2a68f8f614a1c48c88d05714a594b98531822ac46936286568a98ac9325a89aa3e15555c2795328647d5f07d2aa1cc464a52a423d331191522acd488b15a2d4168412fd29)
(k 8 27 0x2d62c215255a064fc9c9210a7a369d8a18be2361984b90364c9487712f0219564795f11617c8f90f29a46d3309760c4843f04489e3045088d0fab984792214a1dc978bb18a12e548de1121f44888d24c2ca4d9271122348c88f2524cc8194e08c9229392910313625c4591f11a23c949525f8c70b285f889554aea4ea98a190f2de12e16a0e22d94a25e1c49133e11ea98448999225f84b93307e68c9d92b252c789990357c2945f0ce0863b84dade93893090a4e538c71ec4cc5307b155484c7848a060b612e4895614a286948c51422298b2de60c26d7308c8e6a989d90328246424455ac21829490f2aebc82ac9b1bc2845309b24ca68c75642e616b23c505531568191512f4ec3164ca364849ca4e14c3792b3061364992923e31487))
(br 96
(br 72
(k 4 9 0x13649c8a9254843a85591d0a61cc8fa3224e56899)
(br 142
(k 8 26 0x1191132364e45a92b26611e2f93b26c3997f0b20491121a49491b266478949192764d88c8b25588ca5e43c44c8c8ab57c4d48c94e0e611c464552765d49991311a8f89a9422ce2324d48f23ea08a0843a324ad270b091e464a91132e653c9385f0de4bcba96521e5a4af93d13940c4cd1b2b64ec9591f1735042f05491e43c979332b24e4a984dabe1449d92b23e49d4d1131420be504b393f29657c879292762523e92b26c465530823884f49995324e5087d33a46d21)
(k 8 32 0xaa9a92526654cb28ab9270da57c998438b2635592728c85598e5543487d2d22ba4e49aa82534654a194f0c72a6ac9690896248c86acc4af2465352b62269993d282908bda3613d17d5e465d592b6495212d252c10e2651313657d19050b1229c5596b126264b09692b26342a8712b652ca98fa5dcb291b2665054512527e24224a9aa264cd3b023d2118e898b52b646ca090326629c549190fc46426aac9553164d84127250c4955f24212715cb48a72e61044c8a92be1c47d089b02c48532ca50452d531211563984f44ca26d491b1594cc11a04f4644cb12899772ca232a991b2665054507e4fd2909b4ac6249c890a6a2a51f25e43c494a18de0ab21e4d95325223d15)))
(k 8 28 0xab9251334ac2ad131616041295523e2d4879912860711131131c4a51262ac62ac21cc2892f2da2343485aa825a418a4cd791261c4910a9af208f62cbc9bf1c40bcab3524940bc5e48f2042f2529396740dc48936122d28b092f2726291f4742ae8e80ae4796d2a62ec71126315612b229c5585112e5f49288a43c50c4786b0a51c41c49323e10e1a44288b0a91648f93906225c4689b18e8e8528a20b528249c7128a1b42488110a1dc4b89308f2a49109312221c2502506b4f4ad09b0971ac3904596a2948908729c1365498a4ca3214a53c9790f0e61f4612762840bc98e4696109b1ec388ad12e898790b98a2abe899352c25b48792d15954d8925e504ad84fd7d2e654ca08a721e4bd3b14a07b224a09394f45ac44d392b68e89c9134cc4f51b1412664bc9a90f23ab488988918a5051f484242a19532c252c8d9031324ad15)))
(br 99
(k 8 40 0x28427e0e64f88f2565bc5949310a2bd012c24d9250564c9450964b494a722348e8792b611e4888127609291e11c50a960d20854049993e154b99451254a427d190271263e83486a09327d77049a328e8471024d8a1a7616a259821365289ca3650411d13e2d9232324d8470962045a8a50de23a8d86122a2fc8fa4211d2846b05d10e2045286093e1024c93307f48c9584b15e4548c8912b409b2846254311e54c4691f2643e8af12213639818a89a02429152824749d91627a4044094d24a5ec969152be504948af23a4640a60fa5791d2324ecbd86717b46c44c4726c5386f2be608c517e5580e42a96d26a23452a2623c6293b08e17c8f89f0d629c5691b364236559230ab3047b11909491d1435052526648c488a0a4223a244b2a3228633823d29454484b2915122184ad26cb91011562d48f87b12627c5393b236142528809365d8579211764052f)
(br 76
(k 1 0 0x0)
(br 93
(br 96
(br 137
(k 8 27 0x934a4af2341f447057a522044b89f1541553d07d1c45084a4af3422c4bb92b24e4ec9c93d1424d83e94513e47c4b98957c0dca912512905b4657d2a6a19751a12beaa823c9b534ca8a78a3a865ecca9271a42cea295527a5d4a6a6a35228a495191a109f4955725655455d3d276284ba9391194d55918927250c2a95527a5ec9a873119514c694d58455ca19610a593f15e4d8b611e9c8972a61cc55a0214729a29eab98b15227c0daa5ac29493d2564fc9d9352ea47c0fad086129a5645893d23e4a454a721cc50a3a07e06e3d88c81ed4710224ca99394a44653f1620fa3a88ca4e27228a92a7a47caa8bda6a534ba91e4ec2c65bcd29772ea5349c87526a4783eaf647c1f8974744e49e93540426c6121c2865783f0f631e0810dd231891f45641f12e478a1abe1432bc531232be5083b89747c2b45151905267c4f8971024ecab95f0af1f4b093d2ac02a47857162284af83f0e647c4713547521)
(k 7 27 0x204a382bca095626d3d23c97828255a3a9a95553cbe9152be29e8d91f2464848087711951439846c9b4ec232369412521dca594524646d2707d13649c1dc7323e9585a4a2a9e48d5314b07d1545791b02aa069389b0b656c1bc97a56484a71450f648c3a91524206748d271254ec16d0313b46d43))
(k 8 29 0x2b44785b55c8092309b0205253522c529272202a18c52da27d5715f4749688088091d0f627c494642a4ab0851f51310149c224589251b440c2a4af4bc50c73040a3ab489388ea261b4ba94d28654cb68510aa2c4b50af286a28a104985895a27c4b83920208f2c4ab84b24624caf89f0349625e49e875126224a126c142568531c420a263142b4af0894644287d25e29c8ea4207328a53c2992b24a4b48a94325e2bcad1362848e9414ec1364ec558af404a510124e5bc358772be1f43c8809125fcb395b22a4d49692928a47458880a564951b))
(br 141
(k 7 24 0x1a514128e10a9dac663ca69694044048b26a4b4a2894a3a172908918398f69289c92928a4d5330b28dea18808ae0559724290128a9589c83ea5240493042a728182528e9364ec4885ca424ac4ec81a02388a091d1624848087b125244d90a512b2e4ad)
(k 8 36 0x16102ac850e227cb90fa1cc5389728a644c088916a10a578479220e2ad85c9162b46288d4949a92d22a294242458730933121fc938770de1f43c87328a11e488d911616c578c526a2d4468ad4942321721ccc88d227cafa4a234309652521f42c8c52ac2e51d0d910a2348e93516a594528e28989c8505253653b1291212e5330910c21c48f92d22a20481826c9d90a232478c526a2352548c2c23645852149491893aa61569c96511a5043651d534584479034042422ac3891d10211c6291f0fa2d423d0144c7b06f08f08f161474bca3211e9384656111a644a6a262323d837a86136949234949d8898565030e252cae9474648e92d0814a43d91f14150c2452327654c8a93921e428a1a6629a809520246948930f24d493a4a1cc6c9930ea5b42a91e17c48849b320e6c5849aa624a0ec4b94b09726cb944c365031251269d894a8228699881a2a1228091d2c444c1b22c45c9563143ea4a50d2b)))))))
(br 129
(br 93
(k 8 22 0x12555c8394d25e0fab085312e62c53851c9192725624e539132be24e44a3255829c24c4f8af1bd190c2a984e54f2de49c9192f2ae8d81e41f4a392313e8c8b113614c9e92f14e2848f28cc104989b4645191f2464946594d2764bc8d8611621a4810ca5e4458b509291e144658a706f23e2841021a4ab07b51c9185323c4f84794e608918ca13d2726097529a5849d8532261943088b25e2d5530d746c224b104f847a46609771165e417d4f12629c9d8b526c5286095e54945)
(br 151
(k 1 1 0x107)
(br 87
(k 6 18 0x1722642cc2565c9452fc17e9199f0aa51c930934f49d8e22963085f9622443787b0a38e22d44f93b1666083795611ea6887)
(br 107
(k 7 19 0xf6172498a91421c4ab8a38998993645089716a21423ca91251cc9f15324a53851cb92cc0d91329297241c4794548c0f62049910a2a408b1c454a8e478732be2849b0a992513e4ec4793214541c9b2c44942044da0e47c59a9a14b53c91a3606f2de47829d5313329ab091324a49861ca796f24d8b2564ec29e43a36246b995f09325c599820b5464cb)
(k 8 33 0x6b2e41cc232458389260fcac9132e44e48d028a72a9946146478b512e24a5389594a28a2e44993611e11928c5a9261245295324428c5c8ae14626d4d13958411654cb92a258c5a95f27625c23cd90ad96b2e49a8c50b9244b08276b597262cb0952518528b611e4d86510a5349f0919b25884987d2828d8cb2fc4cc5a836465ad64ac5384288a3142fd131361723e98b0bf58432d5f2769286945c8a72265f96141c16c65a7211ea68610d92c44e51b2ac5454710e11e4c8a109f8fa28249c9106d26c17847afe1222795f1595348d8a788c98b4fca09252be1cc9591b0762be41c958811f42044f0be4391f30408f305471023d8164ab2365bc3c8a51261566c9231622e4b3)))))
(br 131
(br 108
(k 8 27 0xb74e49094f18e64cc19532d60c7146b19a33065cc3b97b14e22ca988723c31d410b7314938504ce84f14e22c5192b2e654c3f96e318530b544c31c898bf1624dc4094121e47c95a7617eac892a321570714e4a30f25e49096b0910a35049096b09b2e43c8632fc26ca511b2425e57b16216e28cb50b705fabe2d43b92b0d6518a924c2fc2fca344c2dd2748c26c5a8a528a49c8c9732be2e44b95318e6b8464c714f2825186125625c51c8f15249caf1212724f92f)
(br 140
(k 8 24 0x16a2fd231162044898b28a2465bcb397915e26e5f891922524b4891a8a62d2516f35c2d46089c946a989bac225e10235c932642465589f2f222c5d8a331ca78358409ae59c6287d1362ac4785597e17e4f8b092d68435c4d87d3042fcaf0a28a2a7a608512ec28aa395318aa782652313525a4e4ab5c42044c84caa667c3598e89828d4113235c27a91a4a25ab094f2e45045c8690f626c9f89f12e2943c88b15263cb1871141264a797913928c54d710a92ecb096e08921ca7)
(br 144
(k 8 27 0xb72820b75cc308891762443c87118e176508b585b9671421f4b92043d8a0936176da85d8d60bb524c114124ca3a4616d2e4a329e08796e5aca295f25a5cc4485b93d2ac9b83e8632ed4f0b948c184458bb18a304645392a624d411222c462cbf46c1422ec62a3631c6088913e1829789b2f22c45794e14215f2ed4f44c54c2851b07d48c2e57912b1bc4f92f2be44cd70930a117624c44d3953c2854116d4ac4e4c503f90e4587b24e1265b92f32c1c4448ab19625c518690893049381e47148cb5)
(br 88
(k 4 12 0x5da3627c898af16a29c979530f617e558a3)
(br 137
(k 2 3 0x5b49a8c5)
(br 172
(k 5 15 0x27a14107d2ecce9651129189ea562826b9822725388b31e53ca6979)
(br 80
(k 7 27 0x50424c6382e5392dc4e4ab0b723c5a85bad643c4e47746c9789f0f622c4e4bb0b71455043c8751326d4c688918a5ecaf87b146614b296b116918919ae14f2823146b8511568d92354c10f13e2acc726c5d8891415843d86709a9762dc3d8cb24ea489c8e2294184870f225c32c9116a22c6b88daa64dd4b2f211b3042ecab10e1826b8a721e244458b52a42dc5593f24695881)
(k 8 29 0xc20c727a26cc117e584ab17628c184792ca3153909c95628c3d8bf0a32eca912322c2089191b14a54c5186f09c9465b87b1162fc710bb5ac2ac304304a91ae8d8415a42769c9610ab2a49792509352cb184918e5accb0a94ac0de4d9270ea22a3e90218b18e2ac4d88510247c579823149594e2d4272608a7146294d19832e654c21ccb15e35c978a913e1364e4c294d13e1f45783948c46d650f622c2884118a1c4991915e42ac24c2ac8794b2e649c9b86910e57cce89caa68d8638bb13d605230d71e423648d414ec2dc47aca18e8f9824acbc84152426c24c5588f1ae156a989f304494a395f6042ed2316122c304a9132144bc91215632c91))))))))
(br 135
(k 8 34 0xc1122284589451721290315211b2458c135e2e292a9e2d44a56b16b29c1f4bf152284b72664b49a92f2ce8d84d8b72b6484508bf31c25e5ba324ec4ed3714d47c2361624d8a31665342c5211422a4932be89823c5f8b914a564af8b314654d1316255ca492116e5789295335c46c4d91915e4bc6f1330a324235c930a7252978949451461a4b195b2261cd191512943145096e06b9263129d9672f657c3483da3e2dd291425489b92114f4ec9132c4a444c2dca346c6c8732320a7b3a465472765e4a499334611c2f97f2e6498969352cc05ba5292a364ed5f15b226465530b317153d5715f29c16caf23e2766b92f21c060a26a38a9494978b709b364509492424ec9f11313516e928162929332ea594d946c2e51f25e28d23)
(br 137
(br 101
(k 8 21 0xc728a28c53cab05485491e5ec8f8a79322a2a9a965e43787f0ac9822f22791f14f54c1521c53b1665649928eafa5218ec885d89728a2645193b23ec38b18a9961304af8a38ab26cbc860826d292ac439452be4fcacb12126bd8b08712944cd6d054c9d97b10e1f4934a44d88d16a4c8c55cc584a889e8a7aa216942012cab1ae608691023f8c4a7e4ec2788f1391bc3d88b055850a726654f25224c870c10d24ecb517e9081f449a9e2b2998bf0c22d4910a8956152af8990a954c6b5393225b46293510e2452d08f1ae0572cc518690621045d8a551c52c528479462ec811252d6558a38de4b4264510ab0de9983588f22c0644fca995657c694379ae314c79372a42cc488d7051926478e22fd19)
(br 96
(k 8 29 0x2a215752cb898f10247c9d93f0c623cb597b494c4846cbb2ae5ac318a126623c5983eaf6a7899ada54c5acbd91b11a4c8af9521fc11eb595b2da2cc3b9334d430aaf8af8812361cc47a661fca98a59326b851c51a4a46ca9892abe18c4c96d32a5ac3f9335cc26c5d9354dc2a2928bb48c23c20427cbb1673365dc9f96f2b60531f4ab27a156c584ad572ec6747b33e0bb23ca351c27ea3b0615228e578bb35c2ecb326a12951d6b49435c558b34cc04f2ec3f89f49455abe31e5ad6d0b354c2c2624aca8e0931f4c71325dcaf96b2aea7a3211e12628c4e4a58928c61cc428b64ec3598e3165584caa61ec4b8b11394ccaf82b96646cd9021d612724dcc387b1f4b592348423248cbd93327e4aca693b1374843f98e5ac6c95f2361ec518b312e136145494a8a8e624a99612ea5aca686127657c4b91b0e21ec6c8b352cb5)
(br 141
(k 6 18 0x1f4b893512e294c09610852962e4c724a2d42e49115218a588c588f2f62ad2905aa524941f8c712e54c9a88f1625b49c8c52ec364489661464c82a4ab07f484d7)
(br 144
(k 2 3 0x26e628bb)
(br 88
(k 5 13 0x35c264b317253c4589b1562fc5844a5730de4b49b8b32464d4bd96d2a62648f)
(k 8 26 0x4c8d90a310a52c9c8d92ea1392645188d1362142e4c52eaa389a9665cd252be4ec30811e10a63a3253ccc9452be27eb9a8e5ecb887b26a1324f43584fca31666c9350f60e6a297348c5156104997254c4c83f93531c9f83f8c256c3d8970c726c48cb30890b922c9f0d913e9994f4e41362fe5197312e47c9ca4a136308af29e27ca98710f657c2d4b321c3653b5441ae578a32e253cb087b13e5cc4b8bf12b2c25c86ca720d2af9372a61b22e4b356448c26c2e46ba461ed251321725793710e5484d8a3166a6857d2502d45192b4649c8970f6184af9731661025f93b11a9285c93ea385f87b2a4185534a42bc302544d92e21146b8870d715118527e6b891364d889f972152ba899ae21b29c90a232af94d05f91e9493b0408a92fc3e86b0b25182a4d718e5cd614945a8b30c2558314c7246508af855d2915ea39a126a4fc639450a32329c9230a2184bb))))))
(k 8 30 0x4a4cb1021829783e95e544588d717e2dc2929b96b17e22ca98b746c26e9c8a72a635cb91262cc1725b9892e251c4a53752c53c408b70d21c45ccc10a316e54c4996912f1ac578a88a916e5587117e65c2ce609961966b9891734852905ba5259829cc126e484969751845a49109b94b32c9914f2f68d85b9211874bc938c518e35cb914f29214e2cc968af1965b91623658a560b95443493f2764d46089ba92ca89589948c0b71ae8d8bb2ea2464eca89b92be52ca9aae6082651b2cc5f81669b98265854b122e4b49590cb4a49ca821414e44c9512c24a493af22de1792fcb90c131c589691024ad1f)))))))))
(k 1 0 0x0)))))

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

theorem result : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1.H3 := by
  intro c p hlo hhi hc hr hb hs h3 h16
  have h1 : 111 ≤ p := hlo
  have h2 : p ≤ 111 := hhi
  have hp : p = 110 + 1 := by omega
  subst hp
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  subst hF
  · exact one_case (by decide) closedAll (redAt hr) (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (blueAt hb) (blueAt (p := 118) (hq (119, 1) (by decide)))) (blueAt (p := 116) (hq (117, 1) (by decide)))) (blueAt (p := 112) (hq (113, 1) (by decide)))) (blueAt (p := 130) (hq (131, 1) (by decide)))) (blueAt (p := 106) (hq (107, 1) (by decide)))) (blueAt (p := 136) (hq (137, 1) (by decide)))) (blueAt (p := 100) (hq (101, 1) (by decide)))) (blueAt (p := 115) (hq (116, 1) (by decide)))) (blueAt (p := 117) (hq (118, 1) (by decide)))) (blueAt (p := 113) (hq (114, 1) (by decide)))) hs h3 h16

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1_H3

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1.H3 :=
  OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1_H3.result
