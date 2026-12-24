import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Branching certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R2.H4.R1.H4.R1.H3.R1.H3.R1.H4.R1.H2`: the innermost unequal reflection pair
is p = 110, the pairs inside p are folded, and the colouring extends one of 3 cube of fixed cells(s).

The lane-parallel unit propagation checker on `Nat` bitmasks (`step`, `advance`, `splitLanes`,
`reject3`) and its soundness proof are adapted from the merged `Green14.W_3_15` certificates by
Michael Siebert, from 218 cells and 15 blue terms to 238 cells and 16 blue terms.
The reflection step (`foldM`) reverses every lane.
-/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H2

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
    ClosedState 110 238 ((Nat.lor (Nat.shiftLeft 1 109) (Nat.shiftLeft 1 108)), (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.shiftLeft 1 128) (Nat.shiftLeft 1 117)) (Nat.shiftLeft 1 115)) (Nat.shiftLeft 1 111)) (Nat.shiftLeft 1 129)) (Nat.shiftLeft 1 105)) (Nat.shiftLeft 1 99)) (Nat.shiftLeft 1 93)) (Nat.shiftLeft 1 114)) (Nat.shiftLeft 1 118))) ∧
    ClosedState 110 238 ((Nat.lor (Nat.shiftLeft 1 109) (Nat.shiftLeft 1 102)), (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.shiftLeft 1 128) (Nat.shiftLeft 1 117)) (Nat.shiftLeft 1 115)) (Nat.shiftLeft 1 111)) (Nat.shiftLeft 1 129)) (Nat.shiftLeft 1 105)) (Nat.shiftLeft 1 99)) (Nat.shiftLeft 1 93)) (Nat.shiftLeft 1 114)) (Nat.shiftLeft 1 108))) ∧
    ClosedState 110 238 ((Nat.lor (Nat.lor (Nat.shiftLeft 1 109) (Nat.shiftLeft 1 96)) (Nat.shiftLeft 1 135)), (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.shiftLeft 1 128) (Nat.shiftLeft 1 117)) (Nat.shiftLeft 1 115)) (Nat.shiftLeft 1 111)) (Nat.shiftLeft 1 129)) (Nat.shiftLeft 1 105)) (Nat.shiftLeft 1 99)) (Nat.shiftLeft 1 93)) (Nat.shiftLeft 1 114)) (Nat.shiftLeft 1 108)) (Nat.shiftLeft 1 102))) :=
⟨(br 116
(br 135
(br 103
(br 130
(br 132
(k 6 17 0x9b25a9288d29649c2cd230b0a8e4fc54d252466242f56d1415451304b55b26d3d1412b66089692528249cb715b47447493ade04ba7a574b896b2269392325a6585bccb4cc44d1b)
(br 137
(k 8 28 0x952a426c3b89392616c1bcb327e51cb787f23620cbd12514115e21c9b8931725446f27411b24c2049b2f41149d0e21fc650929472924fc8e85b25a20ca892954cbe96f26e6a4358851961fc971250af166409510a2174c08752da4744b88392a1f4a107d26e2e49496e04e9362841f4b932e24e9ba821c49196f2364685085c85c93a4b4b684696e10259a821056109b09b2dc9104a9022f4c10928a11f4a504b94a2dc25cbd11a12e2f459a5a12e2b89515246cd1)
(k 8 32 0x378ee0dc4989f2ee5cc26c8b28e1342987d14132c48d0726e2825b85b93709b4cc2347d0f62f4a989493e09b2dd411072a44a48f89511f584a99332aa5788f96b2a623e5849b13d24c41c6129623ea38505074dc2349f07d1ac4cd390cb5541f4609065c82e54127a2829b8cb15e598c09970a9acec29a90af4f46157d11f3445b87f4952707315219c838b756c2822946093d1655253727227a9f89ba3e182948838fe1414a49b0a0a52bd92309bada998ae9296645757d0a0ac65cca59335bc0a48ca224a514247c33852a7e48c9993d0a5124378450ea1e49696e1c46089f0c126c1683b0ae50456c8d34426c47cb917a5cca48a92aa282839872ce2829b88924a25c68854966a982969baba26e688a09825a4968b3a7226e999250bd09b4cd1f05ca3e5784e9252cd2713746d1d)))
(br 138
(k 8 22 0x9eaba276b58aea320fa9394a1725482e48d2bc88854d5d27a1c44389356411a484a993f10e1fc93aba2bc608914742dc970a91bc11d2e4ac92d22c409270b11f43788f95e2522947308b0fa564b715225c9b1072322dc2949b44c3048889f16225c8987d2142e57908d25232c4b93d20e20c5b9320b751c9d93f20e15c3a857a621228e91129a47c589791824cc2949989b2e45945c898a3a4682a55d25cad096902294b309e897294a988524244525)
(br 142
(br 141
(k 2 2 0x9b8b3)
(br 78
(k 8 25 0x5e8504cb24a284569310a914c25d1307f0dead83b1550a683892a3e5bcb705b8de598608378d22f4588a111a1544f56f26c0a14948991f2ae4ec969593266943996f2125b8ea32a41d671064e4a98a08a0a261168388391329426c469a21a25989e92d25e4fc65a1222621c5c8b713132c75094996998999410a53451f5ec47c549070fe1bc84925162136899371664283b84946f21222c9b0b641c6583a91a1824289994a2b41fc294bd34425c5789296e2e48387f12c2f4234529722445690608d0ee458d12121f4379250aa1fc578ad60c3445483a93632c9488528415e4d8b72cd6d0554ac9a2484a505a444b49790de5349c87b13b20e8483da8213752c16939214424751534944dd3308524a8f84f5552bd27)
(k 8 27 0x8f84a5550b74cc8cab60de8388f885574214b306f2669b807312e9b96e2c4bd88c88754c9391f0da2846534421c9489310a2bc5c8fa22612e5b8b310a24c4cc9b1d458c9f8871220e64598912610e1a4418998920834dca9839a0e47c99841936458550220ce0f8bdade22419449c9f906488458fe5b85b87314249c658891364fc3391a12220c7908994249c658912422249995e1334a45653715a1f492ada142464c38790d26089b9272cc2dd0907d2124cc60939296214136608b11164e49891f2da4cc8d09b20e1e4848b728420e848b149c215252e4a509b9a25049988524a12e6586f0e226c294b9166284a90568ae94124a5b4469332c60b4608850924ba6e0764d839a3e1c41dc5b97217c2b4930c149c1131cd5326e5887f026d5512e47d5324e22c528932bc1bc2dd132a42e4224a51368384dc932ccbd)))
(k 8 29 0x54c26c888ca24234448441cbd0a93446513b22c2657d129504a68aaab20ad555110bda229383985e88895e1074a44385d1822f4aa93126e8993f2f257c264a911a56898a6622ca492a0c12525044e9632a22a4b695926244465aca3ea5a0ca2dc889492a2154548af29a49c46898a6648844cad93a22cb38930be5245991b23284824d0912e46c9b90a15b554c297213644c2f8772722a4508cb20e47c459272362649b88712217a4a8ea2ca54c4095929a48c9992f1274648f91b2944c42f55312a09754c0ee4e84e96e07225a58cb29ab167274cb83926c4a98b09d1dc3f92325cbd0972c614c4a86b2a44389344c0b727553136598589960b725c658b34a45645b8cb12622c3f94214a25c9f8710de284b18a90ee32d3704ea4e13a4d87d1162942744196e4bc4f85e92a2845497216e2821132dd5d32609c9364e85f14a9388509b2a4339472f42d8a10b14dc43834a5227d1f11346d25))))
(br 91
(br 130
(br 184
(br 132
(k 1 1 0x149)
(br 142
(k 8 23 0x14908fa7a0555bc33a6e634d11375749189ba4e252a79791ab4e44dd3304085515232c44846922458710da49d6904f867234548972522cc3689b15e094558de11e2045087312e2a4368af5042a45244d929344578760da294608891663444d8af2f401c952528770fe49c8a8b313e26c5788914c4889994913f5fc64d3d0a549c4d9a21022481066894a26c509821722bc6f0af1523886bca90a635eb78911821bc6d5642042a4b92821124687f25226c578a10f2102628911591c48a868a923e8388bca264dc1d8a92de23c508529722cc102299961f49d)
(k 7 25 0x12953cb594729a44c1f425c4689b13a3c85cb2e1524593d13d52c584af50441c94ac613627e5796a17213a898af116555771292442e44594a17244d4906f5644f48fa222b21071bd274e414f49d3d2524e4ac9872f244d2312926e5043c85ea3e5f49f94915623c889a212213749c49c3e8b51a258ca52344b8af2b256c49c9b11e4a53314f59431515)))
(br 189
(k 8 18 0x9a41cc38b096f0e24e838a3a0faad8832922de23a969392964fca38773325842bccb2ac27432d272e623491a121411a247d6144c58ca084f4ab5f4c191324e51c4fa4a15641c2ad5b226b284ea6628247cb595f29a116505392c65744f5270812de9d8a4a121162752514151c4752311f0a132c3b92529e9997209927c5585994a25c4893313a494ac83149b1072de47c9295b2940bcb907f32c2947d08b196c08204c55045553347432caf15d12e49cb192327253d1309d0fab284f89b2d529)
(br 174
(k 8 26 0xcc9371162bc4d8a92d24cca889915615223a3c8af13a244a50ab25c56c2e49f5f420483a7e20e0a52e49d25a25ca89095bc1bc659660a65bc1b53727e282598a52fa5e8a094b27e56c9c888a7644c4ed2d58408b474a54a423ea695b27e20c8388f14a2348e8871224a4328fe0fa2949b92920e27cb50bd11ab2847c8395b27e4f44ba6e14a4795f2a21568989fa1226c9389d92d222b085fd1d2125e4a39652c257ca891125abe8558a513e5a88e9072b64fc9d85135a264a0a520674a4b334424e5c93b2aa2769995f166264969652b24749488f14a8a80941e4ab2f223c1d8b90c21c49ca3a5444c9410658864ec899253666644d8672742043f8913365985992559413a8e9512c223a46a5a23a5050909b13d294848da081294368fa28226c5111d2662d4949914542e4688410fa4241a89b16a122288ae1364745c8a51b322c1b47f24a30232d151062d4848b327cc5)
(k 8 26 0x3e89b9293449714152c4f54f11a296b49111415844f43e89f29a58496a12226af8c0a7609b304af09f15e22c918a58c219c4691d2e45b46052526e48ca39332524ec26cb913c495510a794a58caf93b28e1149989f2ca5344689d222172a0868ad22d49695223e2c2b5a2a2529c83f9130339a24e4a50d15bc3e92d13226c27d1515913319c3e92d2a20a5474d104e1fc2951313226c8b11d1372a251c91933344a91152d42349191514410d65046929664c88a1136264a794d2d25d48a93927a172b092d2a28388ea82152102528992f4454b095e05797a4789e99626c4744894a4545089b96a4cc9708f16f32c4b91325a4fd0906893729494847a4a584a896d29a44c9c8a10de2e44c92d17a5d44f9411364544b966a4927))))
(br 138
(k 8 22 0x4cc47c548468fa4841628991f22c0d611a8f9161e49e9472660faad8ab1525297226622d7908b1621e4579792ba244348c222656d251131625a88903ca4227c194b91122a4478908a20fa3a8999221843885a91d0e24f43b85b0fe23c328a91225885a8b92348899627a5989e88f0a55243b99f10e58c928c115a49d1709f15623499133040a3a1b34c4b922c41c3fa521c42044692913329426d31244929171532cc4a4a99172b40c4990b92aa56c939171661fc568939328888f89f10722cc1129172294c49492c622ea6ac209b4a4b508ea624a48b8b32c63044755b24a2d4ab04c9024c42251d1225e44689494a304928b544cc5)
(br 142
(br 98
(br 85
(k 6 18 0xa522e3443891128216623c872463041dd1f06723e8984e91326e1d8469132469682788b0f20ac1e87322647c3892d282ae84783b9822e4598c208d294cb0730731e41d8831964943391f26c2245989d14a30509)
(k 8 25 0x4d8871060d65c8468ca11c13a8394b2662248b0c116c65839a6e11f24416cc113a0ee998468e613a849250cb1068b8458831f4a508b122568b88831332b646531112069105410910f426c610e2344226129251064091709d4b42e4c11e420ccc9b93224641e9a524e044c083c922104688a09821029c89894141c1e52d0c145d2906109b2243444894a4786591324a0d65bc8f95b0c24949f9721f4a48ad48c2e45756f0ce11a9695b13a172308a7a121f49293e14a27423c9b12227cb311f22614a5985290941c244830c214a398cb13e3f80b919cc126ca785b19644c22435a0e4dc2186090722c3284d95a0b6598116b78910ae8392527e47c204431392f4b89170c119c8994b141574988449664e8b788924a424ab94b0865c447d530b620e4394926e1364588326632c730b922641c5994915a91844c35a0e22c1a909166524488831963f82755b1665249680b23c6f))
(br 82
(br 104
(k 8 22 0x11a3b89710626e16c5090910639823c458c1212999993165f441a7a2cc4d9072921fc26c8395524649c9989986085e9b8b35bc116478831962846b0a92625248b88b0ee1ac3f8b329e9285955344c2c63f86b09e4cc369751851360d6ad91320e2044792e0aa19c7309720eb789f9072de45849c972264dca7982948458c11854fc92a3e0962342a48f0cb1ac244b31ab49419c358fe48c4d89ba260fe3b83b93d47c2a465854afe1a4cc93727a47d3107711e1ac4da6612e22c2cc8b96f12c07d6b09b3041288ba7a6243383f8ee4652914f16d4dc26835a262cc8f94b54cab)
(k 8 27 0x45c25c2f1664643b89b0b944c9e88ba9e2bc4848b12155415245a3e1729989988617522e1723e9330c49e88d2329885c93d29e47c299331041e4998971066083e91728411a4cc49c792261823e8412e414cab1210c1152408ae882644c0b2e1829883c9424644b8d620e574b688d2aa464a79310ee2cc8986b26628494aca14916625d6f24e23cac88909a594219191332f50909bab64cc8f9292fa2cc2e4830f26449e9534942345093924e494578a90ca4648484592e5889111711a1b48f8653022bc4585592223e418469192c42047d19704356d210aa8a61f445a5215e22d250732842849489ea62204488ab25c25d0932c2ac6090924a44c7f))
(br 96
(k 5 17 0x10e13a52c2293729220c89aaa2665c85e8b906426c2b09d4e44586112e2bc2e47d)
(br 94
(k 7 24 0xb19250ce5249b08625c086559330f25bd5b15d2b42683b0fe2662cab78fa11c54c7707d20c10c55a262a6494224ab47c15e2a689912594b788893a3449887d20e22898824a258732de4b84ba261dc998890ce47c4944691f2a4368fa49caaa6e15353d090831160ca468929072265248f9370b61a84e8f22225684588310c559722ca26c65c9993724eaa8af0fe2ac5509b11325c8b90926e1fcb3)
(k 8 25 0x30a44a4a4dc9988b22e4a43c86f274a984895509d1a42745093923c408831121fc2a86512e368558b910624443952142588a5836899996aa8aaa5a4e4909492ba196a08adaa61969e8550fe1968f86112e5948b90923447d6f0b90fe59825c3a97d15a114588550f24e8fa15b1751d49711e1dc4d86d06d53c26c218b10d65993d097122998328458ea49c2ea522ea2291f3442ca5bc478a12b4358450ba14c4486111626c5486d1551d42445505bca59533443595a1149e94f07912e18cae86b1361144eab6ba8810b92de23c3688927a1ac8d0b947c565412121fd07)))))
(br 146
(br 98
(k 6 18 0xcda620ab5f49494a204a6884a22252a09370792825c89f04f94a4585e95d4b44b45289e8fa4dc8314f2828b8a789ca26a981a4bd09d2e49b91149c49cb5)
(k 8 29 0x24e4fc968750ae5049882b648426c3987d5055332a1851329a6042751109b22698898a462a2528a98ee14a35615e3b88f2243025793648c2184592e55810ca393f0fe1e445a264184e8a989726d2715308a16ca787134a604a589924e1e4d104792e13a559665e8ac853c4b51354cb493104548cbd0b35342f5111422a64c9334241744fc9693327a4e4848a93125449d14249c3a94d28265834856c4e54144c3b94d11329a4fc419560ae8487509d49c9184d96626656ca7981294bd08a284659021472b6534a51962842b9112822d5370bd0ca15ca08478791b422c9b1891d42945d08f1f45983c93a21c509720730f22d4b294a14d32c9d1533442b87f1325049f15324e4c43a856d7d246464348470b61444f8772124c45988111e284cb172588a68588d1262ae8528fa6944c58109f0fa4b88728214a5785aa7a16215c888a113e54ca086d27529))
(br 88
(k 5 17 0x32a304b2a521fc4a4a10ee1d44e84e9962345988111e4dc48931)
(br 150
(k 8 23 0x4a449c9b8712ca56ca493115616a07d4a4be96127249c508a9132a0a266888f1292744094d13917d0e68994f222564504aaa622a69b9272f42f42d51342420eb784ba262de228b31072263496126e4e4549271022844f89925221c751192444ec53c5ea122de8891f0aea128984d9024dc44c4f8c1166535290a99374a45e8a6af642491894a9244c4254126245d2714d2da4c53931426225c54c8f15a1f43b8c12f48f8811425849495e12711e889090ba264b294924213a4c541111204ac84ba522cccb)
(k 7 26 0x7323e06f1cc9d13113c9f9530a21fc9b866473262948d104f45c5955d0892cc444ad15d2641329496a0e65284cca52628c848ca995d1329d8c21362e44695d22e584998ad1322744a56349c49d391110fe5582e5271330e632d11424172275312461f4b795322e2cca49391314841569892142434452a3e29247c3195527e45c9187f2220e65793912e2942689d9065a84ea4e13b2948894f4dcbd11f24e4c559)))))))
(br 87
(br 101
(br 106
(k 8 24 0x29a56d5f4849992d1134548492923a2be5454f0a3aa2424c38a3a2622c3194f2ee09c4a80d14c26619c532a42b6152298430ae5049991d4c45755129665ca79292128b84a8a916753c3789707b45d2509da7a4c4a78aba2664c9c9250ae2a44256714a25c2a492a2e2ba9491510457c2b892854a263394f14745c3b89727a3284f4992aa44c9294f30a5dcb48811222c4264b508d294548b912925416c9f09992f4f41cc65316152a787f25a44ca114f0fe27cb30470ee5545485725c45caa94d2ba47c969592525048492529e27a99a62938408204970a6154a90de1424c48d0a12cc2c87904ba621bc9487914249495097424348b893e11a558a69252824252108d2d42d4b10a94543b84b85986e2d45089f116254548811625288e94147d19)
(k 8 23 0x2544548caba5542b890a5a949890a9534455110a55dc4f94104c8952d42d47d21227c459311224543b96216a4c48d14d1522845891123c4646d0a6a2a2a447c58a4e5c847d291561dc458911125543688d08d1fc49d1511e22a8ca7a0ce0fe2244d933276938928ae44ca585b1110f4508972622a44f88d0ee4e84b8a511a4643789b1722851d099a5211d2ac949191729290217227ab0959125534c1889a7227a8885c91e59426cab093a828f892a924541fc2753d15628e8fa5a2c2282424aa91125a4e42b91549d3b17d47445459852982948b88ab1521f4468a50a523c929490b34a460aa217224ea68990da544a389714a224a79254cd05))
(br 94
(br 137
(k 7 18 0x1535048489885c95326c498598fe2625e45055349c49cb10ab2a45f4a994a9286a882a7e8f8d493911a5b4ae93b15a49cb9a4226247d570a3a4a8c8499272629689691b304594c49192363544657947405351d5311a2e4ab84da5a3555b)
(br 143
(k 6 20 0x2544cc49d2123654c3691a274ba95917244423d1d11626c07d2a6b396b29e4d8988ee49c49c9509523d251250f2152474ab11a448c10792944fc9d92723a5b4065a51725245285f2f23050513b09b1ccb5)
(k 8 26 0x1bcad9022b62e43926ca891909a2c44498314917221849c970991c4d51160338f21c4409660acb986122e1b4468a912e56c608a51124985a8fe1724fc570970712fe444908a3972aa9050ee18c730790af9666a93d14d1cc2cd0514a1664b95927611a5c84695247892893a7a0b28fe599aa24a3c8a54c424e9284d8988fe4449096623c82859aa22b68e88d0b50b31c454490a4a0ceada7a12149c9887311a6a82cd7d12645c4c8a520a3541c88d25c28ea788d2a41dc46859a0a4248b83d0b61e42348f2e456c53cb321223c6a8b920a1dc952743542a52523a08d4c452c8f17c1395713325c5a8928970ee354952a610c2d4c114a29e4744691227e828339312ba354c58b915b1cca58a522e1dd3d11d2ae59c6a94b5fcab08f16a2722624e4b30f452c8d1471cc23c931470acc188ca6607a2b8a38ce28e5497f0c255d1b)))
(br 96
(k 7 31 0xb084090922a22c9b414be9652aa1b4a89212625248c8b11092d44541364aa0a94850489a4e5c81024da0a2c494a7a1134547d09fa0a4b8948950922e48494f10e5044b88156ca5847c9e85322a22d0516a56c8b92f2624643e92122452c948b52844a44a96623e5286644d91a46459a3a11f2969485aa2a5688288991a4ccb29552924c48487d15a4f4909172324751b)
(br 88
(k 3 4 0x1172a25c91d)
(k 8 27 0x44d5f0a14645697f0ad17c1c5672121f4093614a88c2a7a534b32ce264bb91514f5c44a5210fa4cd2711347c4582f91a15c131354a783ba22af84ea4a15c4384d83d86f2bea795222a8288281bc5688d2e227494a9a4f48296927662c0be6a93127a524414954542544d96a8f89349c152254672be3545685710e2f6a7a7e1020f623cd511f4142188a8ae1153544e93929e2052709b1dc2d49295b4a513016d150a4a2a82a3e1b4aa94f1aa4944e84692a0fa1bc8107d22c4549307728447cab10e0534148a92f09b56c438f623e1444149b13a1844592523c4144e88d2a56d0849aa11e2445a88d15222c4ea3e26c88aa212526c0aa4749e88e4ec2f89112a1272d42888f1222044a936498285472a426c6aab614749d0906f0f238808e2e92627c4d89d1422441b0811dc1c44a8b510c355152ccb905c927126254b30fa2b44c8a50c61fc8c94911a11e8e93345c15a9388d0e24545090924296897)))))
(br 79
(br 92
(br 98
(k 8 26 0x2463161260cec19092a24f44582114c8f82447331aad849ae62b61343b14a4fc10e298b605753c4685b0625a41d9832b623a0e05f24e2999612222c5a8a50b61023889d11524c4388224e35819cb5102598244188369164243889d1bc2a49303217c528b30d621c8f11f0ce4c446860a7a32c4a95608f8fa23c9106f304928ee05b1dc830468ce1d4504a78469168f9290670f4222a68da182c795107524c534608d620a848228670e64c44c50956c25e5a89118220445ac620e49c33a2a21211a408828ea1844aaf20ea294408934943b85a89285496a8f88f10220c8715b2cc9b)
(k 8 24 0xde1ac5a89089d1cc304830731dc8483e91e32c2d420c15a39a3e3c94927a4c4414c12aa10541c238ad11f3544a9311bc3328fa2a11ab182d4470aeb065a48d19c24c398ee0d50932d44729e2443b96620e8483b9969382344886093a828870da11c6a86a931424528ad22a2d86a91d20a2d44e54f17357c278730d62b44dc398cb23e41883af623e4390922c1e44e88a8b610c65c674945341e4338e22843994114d2349e93105322c3483ca222c44848493124a564a50472b46089113aa882b65a411d4f4148d11f13d2d4a50b55ac47d3108b22a24c8f95a29e3089f89ea0a848829092544fc8e8ae8b34f4909310daa095105ed2707519c3b89547c49a4a4d88289187b23e6a9150ce22ab088a94a1160b522d1f0b519c9799708b1cc4fca7ab629eaf92708d16ab183e8312b65688893a545070d513a29e298a54940b6294828a649ccb03396a504418ad1160c4558a10c22444090526ca9))
(br 101
(k 7 25 0x42a3224e4b8408f2252ae86aaa21822994f0b122c20c8f20a2c24694a2744147f08d244388529090ce62862891077474ab0c515c5245282240c94d2ac459273145893616213a8e8954b449c2b82b2c64fca785b0fe19c488a10672ac468972a423c929271562651502f89b2121e44b8d120ca788d0de2847d)
(br 71
(k 5 21 0xa504594a2f6294a92c6224a79070ce1164898a1ac4d9050ee08922a8e9564245984d9261e45088d)
(br 104
(k 8 32 0x60c8c95527a59c2187529226462a4e2b44593f4a49b820c5aa52528c18ad2ce1dcb487b12e3989693a24eac84eab646c4b482a1229e46c4ea4a08d31452a6216a16a4b52747c1cc9b8990f64bcac92327e56ca493924246c928a52625489e83996a5589689b90707a2768fa0a5244a5650ad5549c9192621d42048d2364245589693a1369098224e11a629220a54948493720e5884188d11653c4887f09247c4d92d0de1e43882d07615c3987d1562a409b08b204c12ac449090e65749494b24e2743e84e88b0b62cca51220ae4dc488de1061564d9520731bd07314294a10a50a510715d370e62cc4e95a24e2749b89b0a9464b107746d1d)
(k 8 31 0x54c2da304b38431069391b0ae2ac3b91d13a4391f08526c2d48d08296a5748896d25426c8d9191aa1bc46942136458a78aa890a76424a488d27a5a91d112254a512706926c6a91114a5689389d13648852a6204595a609612224c48e88912a24440a2a24e1fc99050a4e928b69521423984d8a49822b60ea948ab2362741cd370e2136208832d42d43995a20e1024d91623249c4da4a15650419c9b0be254838c115a9884dd250be2545a93b20a2742d8832cc0a94c52524e1024548d29415a9489d2364dc5985b1aa204559321660c0a9e41c2686d2cc871161cc29eab9250da49c8396726c528830b68485592907f47c2388b15a2144c88d09a22449c830d624e4084a91d1664250707317c2d8710b320a2344c8ab06e20c9d1aa1dc9b8de06b2b6255070ee2cc4d92262821c1cc9394a2143884129e26c2887f11241c26c9f8de2443384d96a424c50f2137294a10a125c3b8fa0b53048e8b315a424b1)))))
(br 75
(br 101
(k 8 30 0x3042ac4cc770d623c9b852a261823488916d414266468e68e88ca1220a4cc9b94125245c459111122355111d1c43086f1050de3f882a5a11a4c89507f09d1cc469aa0d52944e88d25a4155f0fa2b251cb7a4e1173046a89945426644d0525e0fe4c8930fa13a52844c9b4a44f44711345425a94a32121424d506911944d3708b13a3548d2d44146a8b49161b48488ca3a50829433a26444a6839a3a13a4d88f1aa1f4459272a423a558810953548487d136444938a12443548294123a11cbd84b232534969152be2a4b3)
(br 106
(k 5 18 0x15103492d2cc93941266848a927a2a69b896a621cc8e95f11a1f4488a5)
(br 71
(k 8 41 0x9691d27e274bd125096a5e544b896352415d0732e1ac3f94d27a2262f85ea6613944c9d05bcb2951424bd11a5c4a097b1422a45694d27218499a8e17a9f87126c4a844c9b414988125424329710da504459070b14649c921102574ba8852aa4f42c5310fa24a5297a27a2f88d15a4444254d0e22a425eada3a4d8950bd4148b94b5f413a2943e907475292c226210514a68ab6134898851162343c89912a25a12d3225dc8990558c9994b56c8e89534e1744ca1245c389564dc48915)
(br 104
(br 131
(k 3 3 0x17a09256891)
(br 185
(k 5 14 0xfe2d4b39470ae4245e82cd2522615c9c8a3ace21c3e8832964e8650495132742cd1d2b698937)
(k 8 28 0x2a62740f65e8992221cca088d0a504693624a2949697a1bc2f49f852a7a3488c8e6232bf951424ab10e1f4b0855a0a2ce5dc99aa62a426c9286311a2a48c9770ca45c6b09b2b448ab628e3b92904e84e97a1525bc9684d0ca45c5685f2c4a988d08d0c61f4a987113a1d4a4982ad8a98a54643ba3a0ce1f43a828e5ea4aa99310b34744c85a8e20d68286515262c56c4e5514a42c4468952be2443b89912d2f45b51d2ac2ac5a92d46409b275472d2424a49572be1f424a4da7e4c48c88d129474a508c9564a4ad02f1670be545391494bca397f5bc1362ac448570ca284408992be29505242b085e91d20a246b79292a2464a39828982c48282cd0530615c4ca8216f26cbd2622b5130b54f45295523a93816a8987110a4d85715a204548988e60ae5e8948ca1362d622d132121cc9387915a1f44c887274830b795615cc495524a0ee1c44e8a5474549272661f537)))
(k 8 28 0x15a1365a8d24c44995f1625242e8810ea28448449d0920e5249793103793a8e8b10c245c2d5152cc2ac911215448c85a9052341364e8912542d4468fa21241c5a93312a2848b94a02487327e484aa9052a2104608851252248ea26558470c62a462c3b83989d09d51c3398b1a912f464889514252516728eaa8adaae2ba25a2124e9792a224a5ed132aabe92165c262ada9a15311a2155b0c6554918a993a9e8be8a3aa6828a9a4e15356c4e93f22669ccc91924e8e83789d2a62b88999727a4444251d5bc13ab79162a617d3326c0374948291d42445917132528215411324cc4595a0a3a264d8b509b1164e91713217c8309b0be93654c4449520a1349d0c209b2753d13217d07109052a123988b0ce1dc838c11f4bd04ea3a44c1fcad96f2922cc26d7711358c16684a7a1168c87d2f4305310a99365bd8b09d21c8396109b4a4488ad22ab984b48b88d15a2f445982294ae89926611a399250fa2a537)))))
(br 57
(k 7 24 0x29423a8c9962326a92d13245426d05085344328790b92b42944d88109b2341e4ad1124942b98a089234bd11d18a44c8296122a18ab784692611d32cd110254c8d8d51721361b4a10ae2b45e9520a926c1362745688512a479371025c91714f354688bd08615cab8de28e17a4d8fe49c5a8ab)
(br 71
(br 101
(k 8 23 0x2321a2549250ee1160a93147d25e17d1d0c51525c852a26132378459421e417c9895613d156225371422e44a82a4673544e8710c54543b95f0c64880ee3089911a5586f0f62c45093604723a6287d1fc51c4f4b90ee4143789d89e5985c8b3156284528a594f2624649d93f2b6ae8570b126cb7a121222940ae419161bc2e4790a514b1164187d0de284a916614a4e895052a3a2d85291a09d14d13a4546895f2ce1949294a4fc3c95931618c418b3116bb825ae6026a390919d17)
(br 89
(k 8 25 0x26cbd1062945886a8c24b456a8e0f24e8a3a6e0e2838629320f22122743698a41c419370c2264930c513254820c3c896a12a39a214f20e44cc52762268c89686e1c45ec9d20a2a451c8311d46c20d4b15957c9bade0ab2e48e89b2122245884da322644a89888527a474474930ab204369390ca2245486f09621251d3b00f9268985e91d26c26c44c87264c502f344152418bd2945bc3885c95212c1e49b1a21a22945c8b101c9d19c3143b8670c24bc558870f607c1b915172444a68b123a45c910ab12606e2a48a83d25e254588831562763390908e10a3097213a4c8630a390a8c8428a929442477052a9e8b884899244524d116c17a3c83384885217c2d9562544f48303722e17a3cae61a2245110a58d29d97f0bb8ee8983b8a6106415070c223a8a8528613547f)
(k 8 23 0x14a0ee8994d2b61a28f85288f93313c9f85f2de4596700bc4f2953705b0834dd4b14d0b919c2d840a9e1fc2943f8bd112898710de4b42b9521122948711310e2e44a8c21720b947c4dc4bc53d1d0caae981116988272de264c505f44c344891311fc4a85ca0a3c88e91311f2e4ac87f22e8a84748a85728e444a5937314308b92b42128c85710e23e468d50e23148a90a0bd17c4a88d15a47454962172488468a90320c4848610f62443685293a2ba08d07f2ad090ab345470fa264264a915322c1c42f9131261d45c8de20a2b6094b291f27a1d48294f21244c3b8ab1bc46ace5e8368f22842a42f88d14a58852a2a11d2e421223a689072343288525a1b40c89913c3e8bd08891a1e49d0511323f81dc7f2944885c9132a41e4084a91223783282f8de4598a0871a21ac308991e45086f0ca1d45287b32e15cb3862a8e1dc588bd2b49b)))
(k 8 32 0x6b1262244a9aa4c42d4a510220c1bc24d5112a5c8389422442c69392d2c25649193113b454568832225488285aa52b285c8991422b47b04298a244508a94744eca092923a244508834642e4829151422ca5a982172354264828861ac9e93b23a20460aa611d11a628ae9272625043ca225543a849d4128e1d4504b5222584a8a0a0c54a438921232454ad95926247437a7a0ae848629022642d47d0672543587f0b92741fc8907b16a1028e94a16a9689d9062840792e44c89e5684c84f2cc23e1ac3f87d0ae628a510620a5a89507d4543148a95a0692d4309491162844a8814b4848172bd8d2204b18851062845293a08b6b43592d2342745c9150ca254ac84e8b31932e50523a29445846a12338414b2909275793049b03fa3a2b46296d0e2264549a225a24e12aa093b2d48e95d142126378d129e9b85b))))))))
(br 131
(br 147
(br 75
(br 104
(k 7 32 0x4fcd58bd414b495f0bd464a494b2822144a89495a0b72f52d03593ecb83f886105475830a694ab088291a20a2b553041ade1dd3711d20a4992f07f2a44fcb114e23a2f4b309f9494b4534a516257c3f91325e29c5e8652d40ea828a10be23a5687d1021bc5b85692216a4284392a44c588bd25e29c5711d4242cc5293a1660ea2345394b2be5a85aaa65644289f94a4848492f13a2c551)
(k 8 33 0x9685086115d11a2529b96a828ad1292c4488a507d22a8e891a1214e14e14a2d47f2ce50cb188892a4c4a492114147458c5f0ce4d8a292d0861e4b18a71f45749e8814244255305896a12a3e8b78b5504a98a54fc2948e8a74dcbd0b107e1425b8e604aa124e44294b2924c4a995514a5e915242162948a1123474498b092d29d2f09fa0a24c4488111a2c4ac86f12247452884a824f85a819c9894e0d2a882f9622424e8372524d8a509a246318650f218410c5a8a51f41b47108e2121c5490e62de1fc4687508e194308730e25483e8ee2a2184ad07f21c2825acb528611c959530fa414bda7e0d64f81894210e2a22f4511364c45888128227c5086114e5984a48c94130e19c3494b11257c5396a4fd3712a244d51050239661dc568731621f4d522624499))
(br 51
(br 103
(k 7 22 0x1065449687d07117a524408871e4a084e8bd30420d090a51cc2f4950b34544c852905234414a909d11a0b43d931122454ae8470c22542d88712b24c399631825442cd092e429448cb90b62cc9f09194a2f45991512a27cb1)
(br 83
(k 8 25 0x2483ca76629411aa1724e90917b4b41e43315521457c7f0828de5042f85cabe8984d89327a4b41723786b1aa9db2611a24c4089928ca181aa8c93957d630b92aa44c3f89d25a50c979632a444820a3192f2344fa4609d414830418852e4b308d1aa13a4d84ea0a15c14a409062463e81bd052da444a18bda3e4c4b915f2c6295372f42342f91f17a1e4465093442f45c9622424f48a9290de24c9b8890e2184888790b93145ed051ab0a946482882a52a88918ae07b3552d0aa9aa4b48893d18a8489b94620c6882126aade5148f92f2f44a88895312a1c4908d1274b5)
(k 8 35 0x15231408922aa987514a1f49092923a8f8d53065bc1bd1928644caa92d0be264b190919b1fc9b1a212a918430d60a98deb785ca465985b26e11a0de4d89d2124543587f08d1f4234a50c10de8c92d03ca0a598504b9292134aa8a50d648c8c95220a4c8b10888c1254909192aa4b44c8710e62cc4fca88c114a554cb92917b61cb187326c1bd0910e306918c68c51ac10e949a207d3547f06b0fa48c388952741ac598954dcb527c1f4469231053447702f82392a1c4588d50b50be1844d85323a1c48a959079234b927c27ca31371dc4c8832de498bd)))
(br 106
(k 8 30 0x570e20a42f83da5a4244e8611092e42188908d314085484898a51125c426d410c25a8431523142a20fa0a2e24885a8a60fa318a129c14e6286f1722843c8ee16a5685c8791122945683b02e45314a2b47362c4a94310922a5393f17aa58918208612d4288a10dc26c12148c898fe0cc3096a24429c4698a18c3d94b1722b42d4790ca1dc4f01fd090ca1d448c7d0c2154898371422144c93f2962121cc4f13a5a9620e60e65a92611c2e4848b60b513a5289b0c22f4b3053ca0a265648e8430b6379052ce50cb195327602c5284713e2cca88ad17243937)
(br 81
(br 130
(k 8 22 0xb918a2342e43e89d12a5a85c94a4f89589e13e17c27c5a9068f816c3457127e514c2a9e47cbd86f0b520d6f018249a9ec59bb09e2848f92b106504770a98de48c9b09f10a254488c514a598528871fc2743e89b14a1949917a2965442729d93a6642f52325a122bd8a111f13a408409a21fca707704f922c185717b5bc53c9b04663c1bd2b04da569f83b8fe0b557c96a3e4a428a5648c95127e8f92326e61c3fa7630627c4387d3461fd632dc12d3449123a274a994514b5b417860876102238689121d43e8851372f42dca704394e5985e9522563443e9152543049588117a1e4b189d294cf)
(k 7 23 0x4448d27a4844ac18a5393a2a4598b110a2f4a289d94b27a58c5748d1828c8469022f2246b794a47d1d0a28106a2a328e99e4fc8f93d14f1dc4686293e29c4e95a25a848908aa91a4dc4f48898ab083048314e58c8495126ea984b41d4c5095295194a4574574a54545c89b89493727e628948f20ea4dcc127a234a98990872744b5092422228a83487527a5c8849532f44a4b114a5a8474c1212344a68a914e264598b11722d4a1))
(br 57
(k 8 24 0x46420cb11722a42e5050b614111f2549d9510fa4543d9721fc848de21ccf296264448d10ee284628b526e11a2944a9152d65544284d96a2848487f2325449689915a0832129691d34461446458a5a1a25144d96313a2e5052b22b40fe949594542549308e91a9b8468b91622847130412a848b91a21dc2f9372320c421821c8496a6084395a16a8f86094a26e5484eab26293e0fe11d52c5089d5fc91852d7f4ecd792918358cb3848ca5891a5ac185aa8a306e991d53c27c4f2a60a520c199132fe6bd8f16316a424a796710e26ca98a7a463056f0b511a3144e83fa26378a28c50d69b854c8d0c50de4e8a915a21850826c6f414b90d10fa0a5414c10b14b42349d262504308991052328a896a1267820a5a99920c9694f47cb7)
(k 8 28 0x3e8b711d10652c689492da57cac9612949685712a2645488527a2224682cc910f6224a288512629466c6510654427cc12820ca4d82dcd1136248234a71843447d0c52642b8a941458814e949453143e85b10a20c2b8a92122c446a2a0b32944f8a92822645892323a1c4a492d0b1254cf0608710f65349e97d1361f4428b714e828991622a4469420c51820c121ca494d1064da522644694b21229c5296a0b316e2a44c89314e524a692127a47c2b93f5145a88d2125e888881087344314c1162564a693d19e1a28e8539422445e88e94a122226af85b2822824a91127e1c467862a964ac1c4438953044185297a8282491d4849d))))))
(br 81
(br 177
(k 8 31 0x478968aaade4693b2a64a48aa3a26c4c98a2a4588b318227423cbd08d1fc9189199e51426e9c8afa762cca3899222455050689394749f05b4609411162049489d1665ec3fa3a55c21d73296584a295f2624f52d09b24456c3f8b32524fa7e05b93a4651d2845744689f19e1e46887d13248ca50bfa765a88a91d136194a895f26248cb90b717a23c5494110a2cccb9512be4f45c91916a5148aa422820bd8be5e8a54745389513225a828a2a2a1365a92e13625a5a91d11d14525d192a216a6289d09d10a4689699e454a98b911d28509)
(br 171
(k 7 23 0x4dc8d136628834748b8bd13225a23a4449d2a645c8a94e2c448ca516d20a204a99452f6554c48a51825445e9a22cc10e6296f2962a4b695f22e4ac3993713e3448f8bd2d412327cb789ea3e4fca7a0a50448d372a25c82f62e51d48d21054a3a5084ec8d28e4ac889212a22769184d90e22a528a91666784691d4c427e4d85ea623448a8b50b527c9705c8732745298123a26c308a587f136a28b690a2be4b95d0bd2048a95314254509)
(k 8 27 0x30413b2443e85488d21d1d4b4255150872d44754511d5c49e92115d4244146894222a1f48e97927a53c848b115a2f48b9212e41395ccad8b924254d1d4dc16a8294a0bd0be9691512d414970539052e22145c48b94a18a4647d0d162c4e54514948c9d92b096a6e6645bd894fc41462afa1229e8122b2a6eae8a2a8214aa9a3a2d44751511d10553c8b9152e425c8c96d22e504a293b246254828b544413a398cf2da5448c92d27e2348a8b548417a17a5855b2da554a79490e65744f89d0692d52d1220a15951d14a1614853d0ad9734b51713b13a9f85fc5aa32564af897222a991512d0b75152b0a12e4a8a12a58a588e89b232424a88a6a8a968a08c52469e8b922a4a531)))
(br 83
(br 67
(k 1 0 0x0)
(br 72
(k 5 21 0x2122124748d12a45862a8a0ec2dc8f07a2645486295a1445c8a10de1724184252d35422c3f9622cd4b)
(k 8 39 0xc596319e2f45b95f48c27a5a8a68af97a1e4ae9552a28496d1522b41fd1d16e1bc688b313e33c4785a9729086aa2e23a2e51117767c344a112f15d25c22d1d16348c474230be29ab08a694728254ccfa8a2cc5689e96e33d1904ba3a9b86aab217a98817a6a9550553450916627c5693719e4c44aa5a11a1f4528791722125093753c2345287d13e4bcac94d2a623c9b9450f24745c85aa32628424d52a662ca28b512d4441fcbfa462a6a893717261d3b025d212629e84192313a2e4ad9410de234548c5474a892d4e40b923a45a72116508710f2504689112a28283149c9162dc9085899e2648895920a2cc5c84ba3a8a83544b14158c50d230464446294f2724dc5c8a120a4ec9891506912e2cc508d10de33d2d25219e12e20cbd1a211a528ad166314b186f13e8e91f55c2d4379510492949888b2a615c949361363385a91520a29513)))
(br 159
(br 75
(k 7 24 0x4142f55b26c9b88713245c09ba223296e2a45885ba0a6896f28e9695327a25a4892f13e4a4a686ac88a5a30443955041a6e23ca9929296224409392aa414d114227c588b31372144141f49b50448827d372951d02cc889610ca50cbd16e1661212f4889365544c87123a1749d13e21c488a14b46885b90254452a1225245ca28b54542d2484bd8611324f45a9052f4268aa8e245c2cc8711252c8a8a512a2849b89f252244d5)
(k 8 23 0x27c1849c89f4b44b51505a49f65ca786f52c570b506c12113c4f8a92729691122a204419291a22942b45283f2f4508d625a514529532764551f062a3a274a99370be1594549f0b388d23a4b5152922844e9552c25453b226142a084d9aa53c6885cade2f42e5394143142f4b71724e4a286925e254988a526e2b4589212123448f012d4746f0b65b93a2cc44d612424c48488a94a2c44145289b2842dc8304a89f14a4e9132d425a5a85ba12455450a51662264691e09b22a234308891425a91314a2448288f27a2fe8e8b12626a89689b29a52c8b93d23a4bc6a9210de4c4848b52f47f))
(k 8 27 0x27d4f13b20c7f1264dc8b88aa5e484378354c3ae654c0f957106154af88e29e1b8b694928a2e4829372425dd6f1191495bc978a123c0711fc3750c2345f0ee08f4644291122a1c4a48a912a22a828b909d48c2e4a133c27a6790522a254568d51422d46288a8cf1122546283709e5bc2f86f15cc591729e4bc238771263982dc5493931e2344486f25e4a4304ad25a194b7a3a2cc8a89b0c12544b46896a0b53041fd1d44c13a8e91e25a4746889916623d0509f25a2824b48cac64f48292926e17cd508990557cb691927217ccf96314a04252d26cbfaae2945b9050be3547f041a1222c8f25e5e92e09f424278528b33045e8ce04b96f0fea289d05f12ca785299e16f13e60ca39061fc4755b0a639a9644c28a5a93616a1dcc509f3544ed530a296a9489d9721aa43817a67a3225c628b92b651c8f14758c2d4b30ce47d7b)))))
(br 130
(br 103
(br 94
(br 147
(br 83
(k 7 26 0x6b16623246c9a9452de4f459c92a6647419cb91bc2cc22ad6172cd81ec8144c09b2e412c9d0f246c4995e0f85784cd1127433119316a5823a8614b24a5ad4f0c659ccd81f10a1ac2bc6711b11c2cd450be1f419cb92860de8982386613c2e8ae0672743d89b1461ac9711d146918a087d102424a889b22652c2749720c28d37)
(k 8 31 0x26c650504af514848a513a545132ee1c49296d07d2e426c598d607b2e51d08993a146408b923a3c84e94320c20c4945c9662dc519632463384089b1132e48d12505caf24d8a50d613c2cc5b0952744aca389d20c5ed432265455308993a0de2263e96f26648c8491927a1342d8bc933494529021ac9708489ea82544688a529657c929232cc4687d46c494104a28812aa4941b80264d95e3e87910a24a4a8930b61c435883069344548b724689841ade106c591b02f2464e85790928e5bc2f97252c4653327a3981f4b70d12945494f0be28c599331729b857871112294a89252a62a44e8b70bc95e28ab09250492e4428710613045293f2a21464e839b361132bc5196e0c21148315f0dc1bd3326c28cd10734dc8d8418ce1ad1f))
(br 132
(k 7 27 0x2951312351c51cb196e4f48e96d2a24649285b8be12e358830ce09b4fc579660af44d532f624a56cb693f52c3b8a71252329989f97222c51c9587746c28e958a755c44c7305ba662cc9583ba3611b0f49995b10aa586111b44c9f852ade292ab85982f2325381e89b28e58c458a75754f)
(k 8 30 0x24a29eae84f4959192bd450651f442892a721fc398470b6292a58b310628a9f840ade58c2dd1314b2be4fc8f1132de494a888b2fe59c9992e13644d2331603e95e8989c92e465610af12e55c8cafa1452bc96a8e0b70e2584888931025444a8a31f5371490a3474578810f211d4cd6f11d55cb193f133494345232c228aa888322652853c47a660af4f51f0c223e1bd1114f1e44cd2530228a959470ce1392dd3f2c220c8997222612525a4e4bb88d2bc95837086a785b1471fc45837a3e19cc395727e4dc6883f87323c2bc5386912a1164697211a5443f8950d21cc6b05793953cb30a7232234a30792a24949b94a3264943f8774751b)))
(br 96
(br 81
(k 6 20 0x11a2548e828a56ca7936c98e625a2f85296e544be96f14211a29491a6e22a94846a361060e220c6f27453c9b9160ca0d120c1bc9b26a5eca89391164694b2520de8a8a9a12106a2867126116b791b46420c75)
(br 82
(k 7 19 0x849270b90cb4dc9586592e998958d62664a84ad2720c2351b15d31a8985788b27e4245c88305344ca1aa621226c9f02348149c99844c9727aa992b27e4a429a4b89216c4a47f11628444d1b0cb11a1d45091b22650d1d153194d10469a226c5648b14220d1f0b91361cc8495122606b0e6194499a253c5c85f49c8d84d8fe2bc69)
(k 8 25 0x1ecb92321ac4387710652c53c2149ca3a1ccb791925a20c8a9161362153f08b10a24c5b08b13c49c8ca122124b837a561963385ca2604391650846936308468a125413625c45875284428fe07544c4ea36099a4e196a791b25a4a89116f11f2545f2c656445865a3a11a4754312725c255131131428489327e08112b2e42994311d1845e513084972178378e2286c596314f22c8d2fa5149493624e32c8995923a424be8930a2236198790b652cb78a10ee4a46d2bc1092bc1cd1b1160d44a896a464689390a1722bc5d11f1d44e93e10a0a14dc2385311232c418950aa2048d13619ca286909b1ccd1)))
(br 92
(br 82
(k 5 13 0x27c0d2a78338b6584088730a24684694928a4a4288691e42e845a3a11e5489d)
(br 78
(k 8 27 0x248e08b09110f2c48aead2012c289389b4a44514f2ba0e85785a0ca1c97109b5040888511117464c378d223a5349493d24a634c0888b32214188820de26c5b88528610455073067444830b70de16c9f91624e23a37a7214e4451b0164750628888f14e1f4c89853425e42e9692e25648e9392a456c8d0190a705788a1546f49c458830fa08a42846c9291327e49c2582114c22c270fa5494b05d2543a95b284139234475090fa1ec18ae2284548912b61d471)
(k 8 27 0x19c6f1611e44f85352706f15257a5620c2547308122c06f504458912a44109112a3a8578ae8ce11c478a7106584a188b57c2bc2e85e0de5948487d05d474650a71423883a8ee0ba9a8b713621222a14144cb49471962265384da125b48a94349caf10a09b49d3309b58ca584ac8a95e50ca488f10a4cd3f1496649b923047ada15e538490ea8d814e8da9e48c8b11f24615e9591307d50c26d3316e23c504a70532a415228a362141412a49c92714c8f909284ad8a08d28e88a87921248c2bd132da124adac211d524226378774e48a9352d2604b088b0ca4891a0a6234a193f0a2272664ab909302574a59272844896307a2dc4f89b15d23e5ccb194923a5bc45939296454af0931223983384e13e2bc10a93a366648a9591a4a288da222e2504189452222847d2c256d3d)))
(br 91
(k 8 30 0x26e44c20c911362bc5dc204af1414742e9470cb234ad88ea6e0e29f85791d282928b305723a4dcb895b14e51ca2893a828993a2e2474a08810910f44d94b2321e43388b07312e9987f27e6884688992e4788c868a6e524a898b2fa444a0947136584584af28ab2824e538730ee26c0e95529e4e88f2c24ac8c846a26494a2a7245449c49c32ca29774ac53d332fe29c5153d0e214e8e89ea4a24a9188991a4e8b09a28488e88111e29c459ad0fa6252907d1290ee1fc9591f08922c0f93f11e12e5088305a0ec284493020eebc919344b49492c224e409392260f2538939130e66242883d26a4cc2cd1d42420453a2a24e52c9c8a71162bc9f9092dea8840909274a5)
(br 87
(br 82
(k 6 17 0x1024d4a698113a0dc8d153254329251530fa508328a128a4d4299390821a56112222c0632048d26a538938a747449c4e91d27e2441b8a109d29c97)
(br 78
(k 8 33 0xde0691c426c9292a24c2e8928f650c505130b319c8e99b09b0e21ed5f089a124944743b27a2449991f0fa2d89f07132c12a37925196474488ca1364680a915c94a9e59c8f88a0bc1c8a30aa4cc4d8969133220e43c8de2543887d12218caf8b78ba234a149c0e23789f10250c468a10a612a5445755c07d7706711aa385986e0e2226494958de0e22d87f2863b89c8448549422d88112a0bc3b89103e50c870c394b49cb788da721e45ed133362364248e9255cc18c4d871272af82e88d1365482987b0e22043c81d0fa244178412521dca593d21209ca108751c52d430ab84daa64f4a58de32c074928a107ca396f25250d3329c1fc27e378310aa1fc928d20ca5489394227c2243f8ba22629c91091196468660ce18c4a88909650c9692922255c1c44484093627c7d0ca0dc9f86252707d2a43188d2ae3782a4a717444c7708d47497)
(k 7 28 0x8d884849c899421422d94b2568d87719626c3891a5f457c2385b2ae0b69382ab0e11aa5aa60610920742683512a46c424450ce21c3891a1442345d1bc3c8970939330c247c8d116494d499530211a2a97d27a4ac298b30ba0c82aa520e20950645490912e509290f23e8a98a992a398508b313624c889290a92120f492929204650820fa535590d2232505450810be52c8485b12e50c4489b252514599222261dc4d91f3024fd1d)))
(k 7 31 0x11b4248985d0b6594a095328e13ca286903494a5192d23a23c11224c478831421b44394a454968ca0ca10a508ea0832a2528329424883293a0d214c5707f14a3b9670529469b84942b8772ce4dc9d10621c4506523628c4e8ce0a513611ca691d10e4644793529228d0910a52c8a8772ce4dc790910670d22849d29c27423a938572823291525a29ca908d83708652c9c84b2be1365184f1524dc9d14e21c6f12d06f27449ca106729c95))))))
(br 143
(br 91
(br 147
(k 8 27 0xbe08117c4ea8212221d370a372cd897d07309d5044d8449462bc8c94513f2f4450c54a45c83588125a2243f87516a2f4a289d2264a4bb8d10734dc1142f87528c1ad9b08d20c4dd991370518e65a8c5172309821461944096927e2bc4e9611065284485789129e20cc10994dc0cca52864a49f8afb364f827d370e211a4187d31213a50862a822bc294b90de14aaf8b628a33a5ca2a2f620c59c6096b4dc328bd0835a420c224a34fc0fa418fe172a784e8c516c3043f8672d2274a50a513657860a2a8e82748908924420c46837972274388d128627c4883ba6e53c28d3330413a4889f2864fc4d92b66c17a41a2625a8a8339151f42de9d95e0e61969b8da14520c7f0d116c57)
(k 8 28 0x11527e579810b795eb68a7af62444f8344628a91061ccabade48c27e26c3ea5a518bd27a29cc592926e27ea288914a4951d07d2e43053b2a20c528c1cc6894a70c4dd9b0b92444c89b91e14a2d8a1039a6e48c4d9512ba4e850ada246a784e83994a1842f8bd13629c5bc518b927e5445088a2444c88f2ac1f45c8ae2d42de558bd11e4945c87d2bc5155f03982f8af0b24fc3b85294623c539568e9112920e62384744789d0d632d6f0ee50ca48b62a4378a6b3226e918b9136454a895f234304b79452829da6622a0a73328a8bd474454a30bd14a2385c937234a88308a91369688e93e11e454454b90da4ec4e84fa8aae84486d136a085c86f0cb4dc3594135e2ac9688313e399160bd4b45144e98126e22c608b94fd13))
(br 87
(br 101
(k 8 24 0x2a64549988a845a66cb89988e464bd9432a25144e97704d5674cc508951725f42f826ab25442ce99a8a2fa17ca2a5a2649295644c9d823c5ca6625aab846a2a1823488aace27c8e8479331b42668a9aa1124e97b61c13321c9597b25a1bd872a60ccd797713a3d8ababe14d1aa99837a2a5ec2249d25253857c811425143189f294515470a68c24942547d1722668a89b0892644542735e0f653844aee22a2e4454d511c29a4e97727629c4d8470c61326a844a8a2be2f86a8a22e417c690b90b63d96a0792043294a17211a57c9d23a35429acd9352662649292d35e5dc5389b54ca109b16a09c2b84314a21c508730f614cc11514a527)
(k 8 29 0x5c81885389b2e4a18f651cab91b08d09b0fe524b893b2325a91d1228a84d95226422a1ead222a4a84d8a613311a22c8d9725585c90e02a4b926c6f274091454b944c0f64d97a27e17a379151162546d07909d4fca38530e62ae559121724543991b23c5344d88997a1b42e4b55cc0e61ec4f8271161bcc39732265c86d0ae2744485310e2d817cd512a27ca785d17a274a8889132284bd86d1dc16d5753f0ee1f48e8a9122454479514b416a2049686d23a564ab9292a62549da4e12a2d41dc6f102af84f88e16acd8732860f629859c772de4fc5b06f61c46c8707722c2357305a85c91a5049392a1a43da261124548e830942564a286f0ce55822c951465e83793d0ca30e57c49c61c572e48d0da0e25e83294f2825ec3bae60ca9489f91d17a55936608254c122a1422d8a911e2aca5))
(br 101
(k 5 22 0x5a91d0b504726c5486923a22cad8b91824549185b10e3386514220c5ec7f0de2ac3988f)
(br 79
(k 8 31 0x5655709e93514f234549728d87f0b53444d81bcc389513a6a89f89b08d187574bc8952ae8a972136438a106d1cc1ec36854879454508a720c1b5370c51521fca509486b1365298734426c8908d08da7a629850f661ca988523225461d2b0ee53c53d5f0a3244448254a33441cc531421461a23394a14646c3588e1a211c378871fc0da4197910253c6894530e4d98216a13a3547f50c3144f4a795f356664c39250ba27439877161454b90da5443f8a51422445488903b86b294549a22da4e06f30420ca92f23541bc4193d26e294b90a53448a85ca4a26e53a3a0e646c5494f1a21f43386f14361caf92b0c124417ca30c547428c7711e16a539234b426c4b4c514e2245a95607d276274a797225a21d1d28a2766884385f24620c9693629c8b)
(k 7 21 0x275332e621c478830471412c23397327a53cb90fe2649b8ab15924e5151b12744c1b4d111224e5e89391b10e274a287f0792f442846c6923a558214d12d42e51514252819c172afa9a93844a665cc9b8a11062ac5e9aa15f0f6284a888f4cc9689d1530b92d44c88129e4a4b597b2769383ba36224489371a22f4a30a31721ec52ab609b08b2e49a86a98a26e688ab085295332261fd23)))))
(br 147
(br 91
(br 142
(k 7 23 0x7d14b29d292f225c29d45232286ae87324a2e43798b2ce4ace9851a6614629d3715d2e248cbd94b2c65ac8492513629cd793325259c5149499667dab0a7454196a28a10cb2745c95e26e28a3fa7e12b5048c8ce8fa27e9e9090b353c1cd2926614f28ca716350c61c7f0790ca0b43086f2824b43ea8a18a2e42cd2b2743441849b9064cc8492e2bd6f)
(br 148
(k 6 21 0xc12949f3121c4d696d2ba29c6592d132274438a797213a2b8af22213e13e20ca314e50c338870f21fcc50cb4542bd13)
(k 8 23 0x4f0911061f4358730548e6528528f224a508688cb25c14ab785e1724d93e0ae5784b8af2f444c65a8e09f2466596d226344438a51062f42f8fe09d1722244c8a91222846889b1063149f29c27c0d6958cb2745393722621cb50cb4cc2941232042987f2944885789d26ca58408b628c24ac215ec48650e20be4184088319639848b360771cc4249b09f16c10c8311132ca792327227a5397217f5848a91112d544c499b26a898918529830e62649f2da5ac9d8830a6a32af84ca6a0ce378b925a29a8889710e29e89841a7e10e29c8c9469b91a0831361f49e96327e5e94d2864946596f14229c0b60fe4b9961f4a286f27e29c6092527415e4e8bd52c16a4b88321c5b4538d11961548991a14d274c516f0874fd3714f27e5bc5493314e5149b8bd0fa4449297229612ebf89d2cd41)))
(br 87
(br 101
(br 183
(k 8 21 0x26650c898b313206c0bd9b04e92927aa194513d4242345a8bd9aa2951917f5642644a4b514a5145487d44c2041b25c4244c93b00e61c3e88727c0bd5f0a90a54643995522613a8481b13e14c670bd8d50ae284a8a26386a18afb36066c38449674cc12c2b07614c4394e02a9121f4a198514a439130f62cc0d85f53c4d4a08450a6564aa88128a4244c87d0974b425d3d0572840384ea6602f9424b97f30e53c25d6757415c9f276958a88a10921f4af85f132454609af25229c7f)
(br 175
(k 7 22 0x1254cd5333223459892b4269cbf8aea326345c53d15362c4ac9eac22a689899a8a2725848c9992fa282a28a691a1f54707927c24aa999b28a51cc489f294514a393d14a2d4c1062d252ce5fcb097113e6a91328a3048caa20f6304b9)
(br 75
(k 7 21 0x9e89d13655c10c3da860fc5744e95511226c9e8772c226597094a32a38505475ec5146aa664d452c61d474ac554c4a2626628410e23a8e44cbe86a895464b48a50a711351ca1ae2232c091109516a60850d4758421cbea2a23a2c28ca52d781cc4394523a4543b9550be4a4278334cccb839b1650c5384c9660a6a865387311a1aa50d3308d2d4224870a50ee8e8962aa13aa39452521a48e8b32c24545b63c1849f)
(k 8 23 0x2b8a3a9a11ab48b917f514d595303b85a92a5988e59c28a5995353c1ec468a7912998d78b35dc01aa68612f22643d9bf07c2a68e87b3322744f98b2fa5840d94a0b628a4498b17254cd797714acd9290952ce4cc4d8a913201c9d8a545416c218a7a66198848a1a66504c104cd4f13d15ca392922a17cdf8b6eb8a68a1a2a64c5347b1972ccd596714a54c2fb860aa9663d8690a92249991518225425646aa65149488a9472642342b85f1665f4a292908d1fc1d07b2523545104ad534cc9494a07315c0d8c10c21f45288d2045ecb382728e65cc58b34ec3042347b2e41aa2524e88d1fc5285f0f64fa962f609d0a6514790fe2c23d91952c9e88c94b0f607b28a6254b2522744a93b13621c0b5fc64d130a553ca7))))
(br 94
(k 8 25 0x928810955146a8448811253542f87113f57c474c10975149b07b1411455e4929511322d46a87126c3b8930b61bd1309b06f4fc264972741bd6f0772941364b9870de52c318190410b50ba319110e24e84e94a102898451465388984486f29d1b03893a5841054714a2546241c51b2d42244d85f146514b685d12a265111830fe50c3b94b14a9e851182179276a595f05606cc39472041bc18c9925c2544e8d510252c930498a0a264b4a3935296424c4af2474be93b0814f4928712a228e59d1b0bd9252766bc8150c27a40951354276408b0a828894e28e23a4091924a24a9e8378fe13a1487106f30465009240a9e59c2f89314e379090b60a42285102f94e4ec338451c41bc9916a236a88af98225d6f2cc08e1dcb31364e49e8730e2136408a908129c309330fa234b9)
(k 8 26 0x711361e4599132c224c3084395d2842844504f88d16a11c54a2a22a53846a2622610c95a7e0aa24c3c8a90a71744f94d0872d4b305f05f14c5992a5c81b48d25c448424248a14b49c85aa36145255412fe3120c21cc4b93f0c62e42991a12e1fc3096f21c21c6d06712e3da2608d2d44254150c0a689afa2869984d9095341729591b47426a1428ea565f4a896f23611a898b32525155505a9334ac574b328a9e8a094726614c3293b2862d4a894508117450884ade4a42d4b32365f49e91d464c115d26a2041665c92a12ad099105d4449986d14d166a884d92e2a444a4a11a1b4990a114e1041543183d0d227ccc8730fa1c4b88a90931744684da7e16624d130531662185994e21cb912a1363685092e2044493a21244ca5)))
(k 8 28 0x1b5190b915f4f44f4c491d2ee1ec549851a22e24d895232354bd9469183793e18a928849120f22f462891294314a994510a8a8a784c853cb9214b39091bc548890bd46421cd10560dc1bc1f0a98d153c4985f0f22788e9221724f85e94a5985c94227a1a48c8b91a2172424968d548c4dc4dd235bc418bd1091233544dc8497213c6713d4545296a2120b54246f25a2749484f14a244970970de4e46286a96a2e4a7a260472de5c95114220cbf8d518a2f49994b50c2344b94b086664688991421e4528b307927ca799610221c4a423a9195f0de4449d07946422ab091a28c4198a16668859a4a18a54840a8a13a28aa184dafe4942cc4da9e1021d87d2f425c34844c6f21c25cbd1091f42d51511331450cbfa46246489aa0a553c0ed5f29648c41a364d47f)))
(k 6 20 0x15c51a46464a088d27e4449682248d08b2745e8a3246286a295d09d1a222cb188f1425289998219c59949060a66968a7a7e27d1d0688c12be20c5a899146529412222cc1f52d10e4b84fc7d17229ca28732468993b))))
(br 132
(br 103
(k 8 33 0x12b15b08111e4d4cb2565f45b8b322648cb18205272662bc9e9495bcab93f08ea46534aea8a46c12e9293a22a0f28e97211b2354f08da322dc6096126a2e4a1294a08a2a5a22609b56c89a5a5d44091b1722568e98514e25e4cc9a87f2262e48da4a2325989a91949c0d14652f062304a68812ae49c3491d294256a594913556cb387313544cae91d236a288c8de24a04e8e3936899332565249708f11a274b72461e4418a309e24aaea5a5449a9271612944d57f135224b3841a9622c578b317246d3f0898e627422639a322cc539451020e6ba88e9722948d98524aa785792b2fe5b4a89352765dc9995716e1dcbd92711259c25ca729e232a588ca822e48d8b34f4bd00fa4da4a1e4388732de23425d3524e1428da465b4ae892a2a4f485)
(br 139
(br 80
(k 5 16 0x14e5588524e5289912e2c4af92328225496857d2d274b08b9)
(br 91
(k 7 22 0xae8a0a5a2cc2aca310625c578d11822442ac2ba55a2613a5391a15e20ca48b314e1f4bd05a8cb106a593124e5289a8bd53426a558832263982bc459565c850c52d2b234968b31965951509e9354fc5392b0e64cc578a522a4789692b1725fca085296629e5388319659ca1a3a17a0ea15e5291e61cb189691d4ccbe8a324e8c814e5b4c48792e21d49095d52c359272665643e94125a8e89d20425cb1)
(br 87
(k 8 33 0x14e27e328b10c2114a192b12a468a78f60a72345888125c35496afa0954b47d12d49c2ac892f45988c8e22445bc4b8ab26411a8c8651965f44989912d5248992b2221cc5e87d12a224b50ab1022420a2478811321f4589aa224438b30b532d410d510204092a969210a6194255650ee50c8d0bd2cc6595112222561029cb514b1668c891354204951622ac448fe12e12d234d51562249d08f1661c53d08c9aa1aa558912fa8e88e8a89aa0c44e8911621fc484b52940b552c464a711a14cae8773548e89527a23c630b50cb2ad150ab0ab2f4c10b31aa4549891d11e8d81dc8d1264f48a8b12222544091d17a274b9)
(br 101
(k 6 23 0x12f2ac1c53f29e57c21d230fa244a096114a23c29a21c4789535452d2d29e5f4ae89127a8c8c11621542d44b9152ba5f49e961182458810d54744749693a18c5c8c5)
(k 8 30 0x25a2f4d527e49c469490ee20c22d4329a59c2cca32ba2c44851d08d2049e81a4b3106689150b53044887d0ab2942ac7311d27426a6889697a2644189d0ee50c5887312249c3e91914a8988d823aa19612ce4b48b52c4f49691d23244d270b509e91d24e3fa365989e9460ab0be464bd2225348e97d13211d26a23a8c97a5289125c52d151132c45348a91308211aa49610c248498853cb548c428b32ba47444d2d13a2544c8a594d23a4b4bd09096ac08b791920c084ab0a196a528899220832d4b135448c604d51561aa8e88322a4094e014cb687b2343e86d13a5045e96f2ce20d4b246458a323a0ce939132e42366296725605954b29a8c86b11259c5842ad6f2ce0fa6a9515dc9706e0fac588b29e46cbd2264fc26a08e28d191322946922653c4e8c52365985392221c5c84ba2a1cc8f)))))
(br 147
(br 91
(k 6 20 0xa18b511d4cca3a3227451d4b26257c9faa616aa08464469351ccc50a193a14f32d6f2269688ea4619629cc2ac20734955114118a2c42d52d26a474419194f42d440a2a07348c294672622749593d24a2bcb9)
(br 65
(k 5 10 0x59cb51bc51840a324b4588a52860bd2748c8b114652c7f)
(br 92
(k 6 22 0x5359c9291b25e44c29a474aa89f19c8996f2862752309e2cc2197f29e52c508898a727a1dc3e8cb25630459846a224c41e515087494488952ba274408b117a474af)
(br 80
(k 5 20 0x474af03693a1ac4d8b314625c2292112621c9a8a50be1bc4f8d12c21d4b5)
(br 141
(k 5 11 0x439666a87d1554542d53d14f256524898d51194943b97a11a454c511526a9191d)
(br 78
(k 7 26 0x9292d25c51820a9e242504494908a0a26174a787d0b532c3b9aa25424a5ea225786a91214e4093112d16a9189103d89b2d49888d2c426cd106896a2f4b394f2565645895d2625282d4a727657cb392b162554659254f42d4c50cb2464389e835a864ac6593e18a8e8c1)
(br 60
(k 6 27 0xfe32c998871260f54d047234308a52561dc8a9aa2045389113225c354bd16f232454b08812aa328a9aba2de29c89825c5189b14e44c4895e5989f0d5464aa91124a1aa8a9312f296849a3a48c628d1)
(k 8 35 0x51c26d252f48a93512216a5048916624c54ca70de4f48e87f0a791a4d4898971621d44288903a8da9291506f05a92522ab386f2424744094e32c3a88526214325c5a9152aa32c3891216a89a321123b8898b512e96853c6594e2142991d2ba4b43a88128e1dc2d4bd11aa5854593356494219352ba474a587722a2c52b0b617a32c378e606312d32c972542d44b4534b50ee5387510a454449460852d4658b12cc0b3196584329212d45387d2bc2cc4a8a712e224bd264489aa12d0a6a995f29650c8c94d1962cc32cb397d2328a93d23a6086584487311a25cb09432561946096a4f45e8a3166528d102f15f58cc50b314f2a225ab79151222266284b8b12fa2148987f22a8c8b7a420825984654d32c4651d09750cd548c53c37832d192ba4b4989432264549e85b1222243549523a14a608772bc409231a24384b495162294232539250d650c599792d41fcc51a24f49f))))))))
(k 8 24 0xa49254b4408b132c2d49d11246c8e94714a2f42748d87723432cc104b97a32c4d4a724a54444a260974d446d5f22a19ca88a723c32c2249e94118225cb52cc06f2fe4c43c89552c3087d3543985a98214e102599572661cc972362264795127a4ac29ccb18c0f62ac47a9644c4e8b32e4474a114d11351464c3988f11325c9f92526653c55d1527a17b3554314f17a1dc998c10e61e4478cb22d2d14322a56c59a3a2849b060a264cca787129a12aa588e996136be8a68a55844f51b11b2cc2f49294e08d1161cc5589f1c43e829cc092e5e9ad0f22cca7859a564c42accb0b31dc0fe5394a44c8d9aa28e5a4a68812620972044687d3024c4d50974942044a8b10fa2349684b52c0721fcbd1aa5286109745432d1d12212e2aca38ee14e5091b23d1902d48a9aa4ccae8a08a99829a847a7a102598598f21828ea322843552527e5145c89d19655d67))))
(br 136
(br 103
(k 8 29 0xb287509d09d49cb395b25622c5188112229c98a4623a2a84b86928a2bc3b8a710e244458a92544753308146439840848a3aa78a28952ce4ec908958ea1544391e23250d2901f54517a1a29694f2560b11f5751275542b52147432c93a261332f48b12d15249ca694524425c954dc26e464974f414e57a360a717a58cb693b12a59c4c8a92d257cab9414cc4fd1324e17a9b91b4d413a9393311e4d4958873164842f53729e4a5250908c2a4e9188723653c549351664284a49712b24656a2a049cbd26a2c454a8a5d442a3a4f49295727e46c9091547c49cb9)
(br 139
(k 7 23 0x8982a2898b327494937116464a58a34b49989689698a98893a4a09fa5a49513196314538a32964ccab0c54542451b0bd23c2425384f2622f43991b27e23c4d4ab055ab22d498a2a5c8565232962345b8ac9565b4479211234c48ca7a2be44c5e88f2525649e94b03d94d0fe29c5996a23c8c9292ca4d446855ada15649d250d22452d26226a9985aa3608f4b4599272b449c65931454af)
(br 143
(k 8 27 0x10a5c83688949c329292ba4d4ad96a1dc48913262474bd8488a698a27d190a34fc2d47309b89d2d4cc89111a13d26c48d2511a5b4549352ba9d8ad11612322c4e93f2ba8e89fa261534cc9fa6218a5c96e24e5a465d2355c22c4888e9724f4929351522465393f1462d4ab0c51561725a89513329c65a2a28227446881262244918ab23a3f82b53f27a57c4cd4d19644c1cc999271722b4b722a908172a088d1224ecb691927c5e93d1274c48aa3617a20c5592122a478a281ec8e8952262e4a895728a4fcbd24229e659314d49282752510246c948b915a4c48ea4e454af)
(br 147
(k 8 28 0x16a968cb26c54c3e84eaa20995bc3f82552b15929cb691309d2ccbd4b452c07c4a89d2f5332360ba5c85a91a29a1cc5e91b2da9a8a1a52579311253442524c49f8b32a29695a4dc488238928970de1ec2d9691252244b49d2321dcaf2624dc24a519a24382cc5111a628b783788926225d5f20c3152309b8892344b84b83c94e1ac9191b2f45992b19620c5e47f27e2e51d052cb925a1dc5996928a204af18a1bc8d95f1064c491a2a232126578cb0a998a9692309d4744745b1461cc5889715a20c6893e0b793648c26c9286f2f28e8398fe5e8b783f85f32c9184d97a24a29d7f1254cca596a26a535290a306f1024d8408fe24624a5a93a11a999293145151509b27c0e68994509b4748a8a710e5686293f2326548a95d2525144d48312e4885a89f89d32c2993122a1fc3b9292262b4af0a32e4b7)
(k 6 22 0x25c4b45143a92e44c29ccb1232e51d01d52d1961dc538ab2d24c5332f24ec4f93f2aaa58999462aa2e53d0b92442249192d27620c8998a4d425c4e92149425cb5)))))
(br 87
(br 140
(k 7 21 0x2d42cc11a5aa6ab69810fa1a4928911020d50fab68ad2ba529510b5484305452620d549c9696f096a5e25d5b1275445bca388946c25a9798226a528a392724a56d212f41626a9250da484ae8950c14d4be88f2365c44085a94a8a85386f1022c44551b1272f49289294214ea08a3a6a678c391718225a67945474514608ab23a24e9696e16213b4b4d51695f4a888ba4216aa29312ba0be22c588379aa64c9da2a4745b8cf127494cb)
(br 103
(k 5 16 0x5542854f474b095f0974a44a88124a2528a8bc9612de4d425d2949d2d12d47c4549092546ca38a5)
(br 92
(k 5 21 0x60a42495270a629cb51022c4b489391f12a51492a722744e51d23623a2ba5a91b2cc558b725e454988bd)
(br 150
(k 8 28 0xb508b91d2fa1f43b9312ae11eb291a5e8b12aa204a285ea5e2cc45d252361029389099604b91f26c658ad2d5290498ad3049293b2be2cc1fc8f89335a664368a924a9791b1224c44088f45423c2f49729c23a6094216a24e948afab624e5e85aa422345589111f4c43b893ad223e8e8599614bc2645a8ad16615d2d4b11024c5153542d407d305291164ac2b8a729e5ccaf9310ee46c8b9251425893f11e20445cbd1561426a8a915a26a4692a23a22e3d822e3d996508b30b329c3987709b11a1c49092e23e5b88ba622ac948d193149c9d)
(k 7 32 0x93a8a17ab6828aa3a4e2045886f2a254c398b723e24eb48a91421f45b40ec9d1521f45888111e2549c88f8b7284a9a7e09b2d4970d54bd25173304284ad18557454c8d0ad23e8e824259a4e234558c12e64bd8b2c21632cd290d555c13a354af92f2b2584c196f2ca5449481f12725264d5d12725c49cb68a12a225d3506ab0aca8c2aa61cc49d69129304354ad0d5234ab8b72d45595b23aaa829c284d549c6089fa424bcb491d46c98915)))))
(br 103
(k 8 26 0x24a4644789d0b62728e84ba52040a4a24ea296f11e5849a89110e304948948730ea23cad07d2528a87725c515191151414748d11953c8fa5a03f09b2dcb785b196304599274fc8a9472324a48f8b94841cc929350651fc9491923e53c4694a0589a25453f2520972f4732329b82dc494588a525d1d2c22cc4a88117249ca10b702528c94a224831a221437a4e14a548ae98258c4788a88f234a08b919c0fa47891162214938b313a2649495528a2e4a385c90e2943391524a29d1b)
(br 57
(k 6 19 0xc111f4b4bc9471193145148c92d29e92896b1e1352dd2111f4545c8cb11f4dc6a89349c4dd2f11d5bc4791b)
(br 45
(k 5 15 0x658b316256424a7e5a89511e2748c87d25214a5e893)
(br 91
(k 7 24 0x1bc08d1832ac90a7213caf9515f4b095303ea5a25a9c95129e2d5370a965c1ad5b28e0c517a1f44195f0c2be9350c51962f4ab1fc16a9689718a51c3fa8a24a2f462b0224a4dcb693b0bd4d4628b911f504528b52a251cb095f28aae835aaa16a315154fc949191190274b54954118a4544688caa618ab88b8ac22329b847c468ca9a88a8c513a4b49ba520a657c8ca9e2e527)
(k 8 38 0x24e5a85a915058cb52c2574218873322548d92d2626a8628f224414a5a92927426c8311b4dc5084e92e13a68a4e2322b8990a0a4e2523f95926e4082647f1422344d89713a1f4409522365591d29c1965a9254fc3b8354294918991263f87d12a20c3296a23446cd11562444e93f23a5889395a06aa4246c5585147f31e20cb28571aa54c378ab2462ee97a4a539372b64741ad3f23e5e85289b96a6081a53f06294a2845a86f0ae274505170ad2449b8528d518a3393f49c4d96609b92e4946a8bd45c25cab236314489151364582352318a1dc4e92523e5049b88b23a53cb90970bd4b4b189b2aa4648f)))))))))))
(br 135
(br 130
(k 1 0 0x0)
(br 91
(k 1 0 0x0)
(br 142
(k 1 0 0x0)
(br 158
(k 1 0 0x0)
(br 106
(k 1 0 0x0)
(br 141
(k 1 0 0x0)
(br 138
(k 1 0 0x0)
(br 112
(br 134
(br 131
(br 67
(k 6 18 0x429865c87b262194648610e31cc4889709b2f42e4554a484fada4a8bd2621ecbf042a8e67a5213633c4b8792be5543f88b2ae464938bf6046694b)
(br 148
(k 8 23 0xb1083122214458cb0b609349c22c628da6fcc595a18232c2f84b1221cc971251e49f14f1ec1e4810951810955742787129e49cb9116194428c51fc20c5887b13a1e44885312a1fc1c4b910a5084a83c8c2244aa88112e2143d91e0f62184e8c638c0ae1c41d873036588e305e24c6582842889b2747191e12e2f89f18a1722a8718860de3385b30c11e5699204d1370832b4909691972744785f25c298931924d95b0c32e426c6f18a49cbd153142564959812765bcbf87b24e4c45896309332c2c6568c630c2c4bd0ad2e4195490a98c32c6a38cca625241864f88b2ca10c6487f2deb6858a9a15a5e87b1314ac1fc3396b15a5742b5471364ecd58c14bc938219532c630d83254bf05c93615a49820c9d15a588c91420ad09558c45b024f85686113613c2d92b1265f82744ac952e43d9555742565c9691922c45696f64ccf)
(k 8 30 0x1871932a2605652ce57c328b098a334b49952ea5544ed4b1594dc4b96f2b653ca485682b46193e60d4d0f61dc60c8c8750ca55c9595524c4ad590bf524a78a8a6e57c98a4e058d650e65c4bc95717a22c4e9092aa5d4ad897296a695d4eca4aa651c9092508f1472fc6049f09f0c551caa96515314d28454d472fc2fc6b05697e678991cc28e1fc733246684599618a54c6689d25c00e0bc9593b2fc3787b30e26c23c6b19a55423c9d30c32c5f8c30f222c4a9ab03d916244ac8653365ecd597731664cb582325652c2b23994d4243c9375bc30c2fd090f222d4714b494939620494bf4245688b0ad0bc1091fcbf15c338791323346289b1cc4e86b19e318a38b93042e454c9b2f41cc5885692e2181724e8c92de399ab21222c298432aa334628c11222f465ab638d2f)))
(br 101
(br 139
(k 6 21 0xc1584cb92519a4644a9622e4568bf09d0b124c488650c6324628ad0cf2fc158cd0a652c60ae6126218418b60cf2746709d30c0936cc9395a4b84b93129210c9a9ab1223046795726e60caf)
(br 148
(k 8 23 0x8325e1dc0974ccaf10224c9d0af32409f275272c43242e49f51c2753702793a24cc998113b2fc3084fa4e25c9b8af30425e4e8c2898ac22bc99aca10a5884e93e2fc8c89130623cab0c5a624b4c497526624e9d84f933126a389383e0c149c5301c92e66c5894b5fc27d3713149444d2f13526e3262989116251c97a9a03965c2989126e5ac9794d09749d5b1311cc304494972bc24c9288b0de4cc9d92f1922c4a38ab08b27c1ecaf26e1543294218b0724b89b89e64c5787b33cad0ad09f3043f88b0329821dca687f10622c2a8732144a8690be60c5c8911426284a8c116212e578c50ca4dcc3)
(br 151
(k 8 36 0x1cc99133234af35e20497192284194bf13b1b4628aa9620e62c54d17215e19859c973041424b89997e12d470af1fc2ce2181a12e3044e83995a1341984605b51c9f0af0af6652709999e2984b89e0972bc4f89698222c2987f2442e45784b97e15e2b47725a484ac840a921fc2bc4b99e62c7b04e95ab58b287f4c425c5f8af1271ecc305715a214c694b2aa2bebb8cba8e314335352deab8969490912fcaf9561860471cd470ee47811c3b97e23c630c105898233c951863344e8608ab23c2ac9709d65c6284b85f91656856a762b22b2aa8c14b5130ac96f44d37)
(br 154
(k 8 23 0x2549894d2325cc28e4b8b0a4e534ad1722c259cb109523c65caf0ad13a214278910a6332c993e12a2b2a69860dac18a59475d42ac5f16b34e23c5794909f544b299b2be30cb984ba265d4c18f6019c97585774cc4ccaa84ba8e564a699e06549d371270951dc339852c25643f8368f229a5784f11e14d2543c8cf2c64b8679591d424e56a6212e15a42a6e09f1835649508524c9984ba125244787f52c2aca698a92858ca38632ce9388319e4dc5dd3b2960b151d7316360d570b298510ab18ad29616125d9312212e1a5791311fc19d730be2323d9831862845886195e4cccd01156b2da314ab9492a224c20c5725c25caf17e2442b47b1862e4589831494cd2d)
(k 8 22 0xbf0fe0735349717710c2145109713a578998be29a3684b98a15aaba4e0af266b097316212e4f86097e51caca5a0adaee969572b2544a69495d44781d52d2b261c64d57302214a499e25ac186089392e23c6297530c182ab94744c60c5b5571572fd210ad0ab17e4689317348449c2108d27433cb90662e63484b9422c46189f12712e2f89395728e60d5b12123ca4ad62b22ae4b4c189115e2b28995a9b85889530652c279b534a2c65dc5855723252d7529a4dd31)))))
(br 96
(br 151
(k 8 31 0x4dc8d0632b43c88125c12e5690a0ad4ccb69872b645cab8f60de424469492ae4ac8c87d22e11325cbf262264950a692e55c9696d2626946124e2242782fcad2ca2748b15b0c6478428fe15a292554852b64b49093129a4dcab09b1671b49f06b11e1fca59731332b4551331332fc2549f0f24b49ba4a25208555493a264649093125a654b916925a13b25cad9792be49533122534a597308b27c958b931410c5bd1315a62c9d9372ae27ca6aa613a0fe3285c92a618898ad13326e534275092424c43e9652322244797309d30c970b613a2acab92711633821aa656c09d4cd6f0b601c2791726e49cab88503615c2195b1bcbd0971655245f84da9a4c49593b099ace57cbbaaa56cb98469270cc478b909752cab93722e578e3)
(br 139
(k 5 24 0x6794912a26404187b296234976949492b3265bc9395a23ca7891132b18c526e2e45249d17a0d2578c3)
(k 8 27 0x12d29212ea688f26e25a29a52c899092c242aae1654b49095330e55c3f9132564dcc50830972b4a4a4e30c2d693893a8e4b4b794b0fa2b42b9310ad25cbf09993124217ea895a2ae4d96224e214ad93326e545551572bc2a2ab9712324b4988af24e5c849cbf033a9a5bca59272aaab84fa665d49b852d5526623cba8612bc988aa05792620c61a4e4c4c69752264aa7615719d5f24a0a593e6295330e1543295524a51c488cf0b498a4e9a70f61f4718494a58e24ec9387d1225344a84bafe38c49c831161b4298938c592e22c3393e14b494bf07b2a68995a30c19c6789f09f49cb909713a0cf534a99bf3366243b8912b5370bf09b86e5689b2c244cc489d0f638c6191e08995a4b93709e03e478d293a2963d84aa120ee3689bafe0de938e32c42ac52462cad25cbd0568c20864b9870ee5ccb185693127658c9688f17261d9314d49c718c32bd29)))
(br 98
(k 8 29 0x9f0144448ce4f9132b42f827c89264494c325a15a5e89119a1e48b84584ccb69572ac9b89b2e69791317e30c29a2b4949694bca11132f425ebb94b2ae2fcb9963226484a884c94230c4f89312f4a48ba4a0e32b5b31061424a8558655c48c92e156c2825c4292d0da17ca892126e4a48c94f30a0dcab09f1161dcab95a45d5b01c4ad25c5094909a44c4a8830a645c4d89309f224618bd2744dc071956a689b25cad1321a44689f0a64b48b8c321c2fc4bc25d13264c29171863f8b9)
(br 146
(br 86
(k 8 24 0x6dc2d694818aee5f86b1262244c4ac9290d60a4999851332840e6214a592f12e2543097e20c2b2c089725e289530a12c54d4d42bc6dd4d3242fc554af26451c302bb927312594a582993e3249b9311872bcd0953106a6b0614b2a6584aa98d3026145092125c650c29870da544ab9272bc4fab617e04a36e5f92e0c42545525e12e4ccaf0b10ce278948c215e988c91295749099e1372ae51ccf15153497921262694b9041ac61ec449b31262bc4a9a12ba4cca5869131614c395b2422ba484a5aa666854c970f644c99a5a28e15b5449726e52d17)
(k 8 23 0x3241364c4af12f23ccd0b11d48b9510af30c30d29050a625c8aa84c8f222c9498119e1ccbf0950af2fca88791162e4890630fe17e61937112264418ab1365344993313e33c97007a5c8a12543399e142368990b91ec19c8493e1e4328c311e1448b8086424bf2ae45cd497d2aa12c3388b1062244d92a4b8508bf2c485021c4988b0ba2049897e1d4a119a27c648b91123e898b0a08f2621c4968432c4579293062e49982fd3508525c588c92622bc3da9a17e8b97a22e2e43e86699e1424f88330a2255b))
(br 139
(k 4 8 0x970c912e2fc7317a2e4568cf)
(br 151
(br 113
(k 1 0 0x0)
(br 86
(k 7 21 0x1cc9b830e399472feb984326e2f22e655c7333c1cc8b5644e8aba7625299833a4e2d24cd770d0ae654cab92756c1cc3b9471352ee9985fa7649d1906493a334458af2fe2e4b2a620c995d2749a99e13626a6788f3343d95510a244ac8469722f425c8b0a9a6a4c4c79272fc1544588f0f65658744c19a4b8bf19e4c4938aca6e90819a564cf44c56caf08d2ac5bc358a123c4589113e0ca33cbf06792e3689ba8e1223885508992e9a8b924e1ed2d)
(k 8 27 0xca254448ee04a9869397e13642857a6e244458554bf10a4b8428af27c25c2fcaf19c3355b09f3242fc19c951122449589995e1cc648ac8c90ce2245f9365580e630c4d8cd1164b86b2c41165f8bd0ce9885f93e224648af0972ac25c2bc7f2962f5930b11562b8a68af54c3355b23c51c4c51315e56c9b8a3aa61ec2f4c32e40588ea1786d23c2b9930861ac3f88904d8ea5c8b98379725843b88b5a42285508f2bc2f5531472525bcb288b2a625c4da9a142ad83d92a08923cc909b2144f8ab26633c9d)))
(k 8 30 0xab84aa4e18c3782e4892a6aa8510fa112468a10ee264459291351ec1ec4591923c0ce4a8450de2842888d2d655c54c7b07606c2790e2524ac9d8b9142145910af56c388831332aa4a5370ab11658857a622d24e89a9471061dc2752707b2144c53b09556c555371624f8252b592a252578438ce55c0d84f30a26a9b89f13a1c44192e1721b4228b108725c9b07b32a554ac8ab9774ac9d8aa91a25ca3931232678a987112a56c15e949572764c4b09191ccc905595b21521))))))))
(br 146
(br 132
(br 148
(k 8 25 0x9f84095e10a5895129a1e42c883056471142429a50e6554a597d31a0d697e30c388bd21433a9a0e28882f4a388334a4287315e52caa98d0ba444652d417b51cbe9650ca5548f8932565a864450b021fc389c911e54d3f0bd64d0705e97e27caa85d030c8519e64c338830ee12a4d9992222f4b51ad58460881534308af11e2680ae6489982b08125c2798d2261ccbf17a12e2c96a28e418a391e0e6508fa12a1055d02c97a2c26089f16233c959332ba2ba4a8af2942543392b00fe2ad3f1b56d16d4d48503fa7e52d7d0a116acc83ea222a642c5d15d2945b4c10852f4c509718a41ccb)
(k 8 30 0x33455c4784cc47d492a252c9fac223ccb0ab33c4995e14a648528cb214418578ab8af2849b0c91d44f805e24ca10ce6149f859156668830af33cb50fa16a3246592a1361365a90b0fa2244f89551c285071530a123c4590712627c3e89516a13523c6795d0ea2549b2c41365a90b26a618558266979472952d18123c448953045645595311e2d57d0558af2d4438c310223c448c14440850994d44d92e2249589698221cab0fa256838c31072848598a11e4ccc494d1621a497842c24d3510e4ac44d2f2664d84b95e15eb384d911254bbaa656c619072f41995b4429272c624ca49ad18a5f42284d2ba6143e88f584448af16242c4a9350852f4bf))
(br 136
(br 98
(k 7 25 0xbb93ea69630e61b44b8cd26e04f12e41ca9b3255cb3899ac613209e4cc9bb02be89bb3a26ec18a5b1a0c325ccd14d48458cab13f4bc12ea684c93e1cd35099a9a4dca9a565a86189f62c0da5f451192b685ac5592f25cab92b2da62c1ccbf4b421c5584d54d12e0c49593f1324f8890ab32c26cb19822425f95a0e62ac4d52918658cbd052c7127c658c115626cb9)
(br 102
(k 7 19 0x12e4a95e2a42bcc927e2a6328850ae56c8388719e1531634dc9b0be62c4388319e56c3495615e12e15e49821d6333c99a6e62c8c92f19212e3d89907b1191b48f19613619e3988f2ac2ac33d3715e45d3109b41cad02546526c8113f16a41cc3)
(br 94
(k 8 24 0x851372b43d899aa64d8491532a4ce9072321e44489325c252548c10f220c4a91e60c2a6569932662d4baa3e20423cb92b609b12a1e4c29516744b8ad25216d54c5dd0b46454856b0e13354d5b09312a6085689360c08b1cd5323c2e454c56a6e21c8b87711e2b6548bb8e6298998859335dcad88f182b189f93315d2243b8976244fca9a5e30caf0870674a41ec4292e15a4485691e112604a89522a653496ab227e8b84ba623025d4a5a0e126ab81ccaf12a0ce55c9b0512a41cc5f07345c24d070a930cb92fc4fc58cb689754cab)
(br 85
(k 6 16 0x27c6d2e40da60cc126a11e4dcc913f12ea984f9722ba4395a17412b2d4cf1722a4950b527e25d89064a669783895e10e5f8cb)
(br 92
(k 8 27 0xab91614b41c41899a6e4f820c3989f8e24f90e10c9a85d09524c168194730f46084a86783393e0ba4a96a0bf1ec8b024cb52fc430871b41cc890459268386048b5b44b44585493e2d85f88b56427c8f0870e6378a9b160cf1cc1eac616a41c459061061164f99620e21c651825684984c4ad06d5348389527c4087906d1fcab88919e0b4608bf11e4d83984643492f2664c49695b36e116328e60531449792d1260da329523128b95a0e621c3695722e4fcc188125e24ca98790be23c6092a0b41121448b86908924cad25e4b44d8811961fc3c8751521e95e27e21c1cc3386b05a1d45484999e41c978498fa0f4bf0933042545f8be224c584b1361b41cc7f0f21bc41c8f2c620c8507d20e1521cc6d25e3049a85d107254c3)
(k 8 23 0x1cc574950ca2a44f89b2b210754cc089a264bf31658c64832829830d3f41cdf81c4812b24388509760c9595717d194bf10762c4fd6319220e2fd311f41f425d4d4dc2bc4d9821634a44390b23e1863f8330a618c2188b0ee4cc3992d15e3686192d13e4184489a84cc870ce3d9172fc9f84ab021b454cc120e20e3049b09b2529882ae39936b183981cc498c111e4bcbf4a497163264192478af62c21c18324cc1262264548972bd3705790b0f64a89ba664b45a9b709b5842d9831330b295731256d6326a42d3725e4b9731320654a4ac9262665f99e0c12562a44c88b58c4988f2a64181332fc731ec6dd071121b44b88308f30423e399592b63049893f2564bc8393733c4c93e568499370ee15e4588393e2244dc498af0f64649787325ccb))))))
(br 140
(br 148
(k 8 23 0x12f2ea10e4985e98620ec98af1826ac4fd870c36345d54115d18c30ca0a2e18641c731674ac5757b14720ca6851d4d18656cde9752fa5b4838a99490c69f851c8f27e30c2d4bf18a1c42e4618c914731460cbd2ca838c1996086568a98478e642cb99651b465c7b14d4d55d13f4ad6315d2ea65cb19b734e6c4a48b3947322684d599d2ca554a4995214609872969980b517ab18dda92ae99d3565ccc894b0aa12e608b6b1a32d472564bc1ed3319ed28558970bd2bc24c9a95a0bd58c3c87f142318499821264f85794b12e304b299b4cc2f47d1330bd2bcb507f26a4ccd097e19656c4f963182628a58569354fc458c1292504cf032ac65949799341c24c99b0620e1f4c292b19e24c8309f02fd3f2f4b296a2846588f15e61b0215d294678c31961ecaa9a132628e9989998250513)
(br 92
(k 8 21 0xa090b25e22e65913156ad8571991534bca48a5845a7ec088990757441d3915d32c295171774b54709f1bc2b44599e282332a394929a2c68592d22e60827c5f8bd25a57461a8e2d8ada4e15b2fcbe86f14a21c67a6618222e5292f1861bc1e49f19e2d4a68ce10b1b4a69272264aca087d1fc0da33c4d8892b4a98c10ce57816c8504297a5f8790e60672fd330fe2bc12a5a89990e6785eb0a10ec18cb16345c12627c6593916a33d472422f43c94a9a883941216214c5)
(br 101
(k 6 23 0x28e12e02b23c19c792f620cbe8730fe2fc6793951c25d2718228ea695b2ac4094b1334bc85847a2e2ca42c5596328e2b52d)
(k 8 23 0xc1026d1330451c9315e64cc185f90e1164f89a96225651c4b99a20c2c4c323cb38ae96a49c3049789331423c62a0e22619e2bc4baee30c5f8bb94d2c64acc1896a1627e30c588953064e4d789f25a2fd472b64789a98a2664089993930458c2c6a38e64fc9ca8216d52d0704d8b0a964d4b2991292674bc97b2b64b444cadabaa389699e61c998af4bc0ad4cc5e97933e62cbb92b30e58ca48e651ca58cca822ca9a867a72282838c159d5305e89f97e5d42b4c12b62d451ca50de1fc0ee9993e11e4390a0c12fc0d2448c12b45a88725a3084b4ad1cc2fc60a721630931b5472ea4b4ad9971626683b95e1060674d4b511226c6087f17e2bc4599e0b210a9987f03390a204c50ba1c444896897a6621cc194d2b42b4cf12d08c26c730c16142b49303993628e5692d25e10c4993315e6681a8c998b2b447b2e4b86089692e2bd272ac0e6478c309731517))))
(br 92
(k 8 22 0xa507a1e43787f1410bd24c1485ea1658c9689f25e478c106711e4187d09f32c2b610d4141c20c52a4e0bf26c54c9f1262ac5792d2d454c5e55725a564126c195325a15698a6e1ec95843a3e282528bc98215d5e5270c0b32a689b86517ead849c734bc1cc505531315cc22d6325a4ac97a1625e10e21a0e5684182fc8f27e64c7b1961fc608b126e60c60c8917d33c52a2e05295a23c504ab16a4399718232c588adaae89885819d7d1265f8cb11e6182949f196304c5)
(br 155
(k 7 26 0x25d771264d88f94a4acd19af34261498862a0e3041c4cf14160c2a64d8c194127e68ca992e30a398871631564f86087347c58ccd2ba2a4a589a83986958dc90ddac6ac92d11f182578648bb99ec38b6873296574b185595302b60c96aca5e4988c120ed995a12e27ccd8931971cc4792d19a63c5791f32c15e5ac9f8cb2b5170b519661825ccb17a2d4bb89f1562bca996b56c09733ccb9a33025dc9889b1cd2f)
(k 8 34 0x33c23c978af0cd2655312d5f4608c33061d44286096a174214bf2a223e13f4d5530a99a51822bd1f1265ccb198125a326b28a92babb8c195361c19e55aa20cf4fc9726252c1cd070ab4accb860c9749c54d2f2b42f2504b194b2ba564335a125a4aca490730e5441dcc154c398970ab1c449d6535614b5dd8325e65cbd15110e60cc3817a8f97f27e58c4ba8230c668b5306838fa12e30447d0727e62815a3b96d19a64d1311f25a5d4ae93927ea988319665cb996329649d5b13925a4ad0b052d6d19e65c319812ee978872725f4938cb2042820734b42ad3f256bb8bbac62da9a8a590220e97aa665c2eea9b0e32c93a9a13f2ca60d3518215a6794d1530a98974d53f177594a494d11360c9595625a4e50b05faae409970bf49c4fccb20ed3917))))))
(br 150
(br 136
(br 98
(k 7 23 0x13730642ca9ab62da568adac610ea685695353c26e558ce17e15d6903b0ad32d8508d17ebb865a320765e88309126c9704c92e24c659192562448b8530ce20c4d8fe17e5bca88cb1061fc9c94d256464c296d1225a44d9860974dc2da2d45597725c9c94d06713cb189b8ab0fe158ad922b58558bf13646448a5e14c1b4559964ac9f064c9f24c998bf09b4641355309314c164833041ccb9)
(br 101
(k 6 22 0x2b455465594970f229e4ec831221fc4a48b09d09d5549f1022ac2b48d18223c25cb397e0ad24d171372e48c8569292a25b4aaa6a30c46575)
(br 86
(k 8 26 0x2d421c9993f09991a2989116d4d4bf0c61332560f6a797e2a49d86724c5544d1322741ec5791e1161cc9a86f29a0ae4b93e1552ca3da622564cd630b526a6689f95712e4d8ab15116a3684b8498532aa578632624cd37053d552ae45cb92662ac5553126e5b43b8970c62884b89f20c4d4aa84b89f07e19c3d94d58c9f9332522762e4b68cea562769bac210629a5c854a6e4cc2ca622662d52f0b94644bc624832accf12b27e4c425d3715b58c25cab2321b4998832f425c0eaaa9062e420c6d16f24c4dd391211141d4bd2324ccc1)
(k 7 26 0x3261723895b26245c2bc871191844885f956232d281b4b91569c83aade2624cc9a9612b65485c88727c1022f4b525c24c9999e0da0e63d8cf1522689ca6e0f64183a8791224dc558831642bc4b8bf13e2444e8450c25b4c108d17eb284ec5c93107356c4185c93a17a9b96a09f4c4a92da1722a4389311064dc4eaaa3e81d4af1861f45e8a926a33ccd13f0ea3344a53509a136328971821f4b096523c2d499))))
(br 156
(k 6 19 0x5692726a26a2fc6788f2e42bd17117204618a3aa6226524a992f35a23cc11170ad44c498c31421cc9a96a2ca43856a168c95726e2744c929)
(br 101
(k 8 35 0x55a3224e89889a5e25e468b1afa2044bd370d1adaab94d2660cab084f03615a4dc3d90626e4c84fc5595a4e85690b2ee51c468cd0e23a92e19e5482ae528909564bc970ad1dcb08752e61bc2986326649cc11291221529093e156252908910de2044c8a90e255c9b96109d26e4a4ad0a933c3a92622e10b28e45c6698a8c855a6a1ec388cf1164dd4904c98a2444589f13a5cc3a8fe12e478c30b587724e8c96212f2821e42a85d0c21d49a84d13e164a525219c4586d0f630438813258436aca1844f92e1bca481cc971dc2c8c116220c479565344888c91329a5ccb38751223f88118633d090574ad4645595e15a20c3d92709e15c2f97728e1bc8f8c31622ac2449f11a424ab8a90973343f84b91e33c4e9372842644f81656d04b93e3268b98a534ab92f484668a10aa1d46187f16233c478a91f44dc6688b1421fca096115e2c247a622521d43297e2421525f88c8ad2ce4f89395e23cb9)
(br 80
(k 6 25 0x11625d190c54a42f820a1225e4795711944cc885aa920465d72b4949730aa2452f0be2043299129229a628ab28255c8497e2a449cc330a4c49b8b9)
(br 132
(k 6 23 0xab09f1572261c44195642cc11862265f84bc4195693887314408bd29a14a4784f8c317e3995d14915e66897a5233c3d8e3)
(br 140
(k 7 26 0x5dc8989f14730c0732e52f15e29aa987112620c54d6315b5f4c593114721c5b56129e4ec28ea988325c23c9a96d09a6683888708f51cab0b504bab6978d1a6a2945b4cf4a425c5549face8995a0971062b56734a23c59cbd27661c4ed7709742c30d4717209e25d4d30418697a2e05c881584c114a33444d2f49c5ac64c8593f28e5ccb193302e0acc109395a9784ba2614d5243052f19c4ccb910e30cc5)
(k 8 26 0xc110e98937016f2b4c14ec9baae4b9172525049a84ad0b252aa85693213754ca697718230d2f1c609f1564b9870831554bc5954d332bb8a6a5245c30d3710e2e4c513117726e97aba1564dc5792f10e2044e857972314bd15303a92f22e569552162bca0aae38c4bcb90aa15aa695d12f4d420c3994a30c4c91e18225e4dc9709745c13d2915e33c3d85f9721323995d5252102a6ad8c31c64d4a094726659c609134bca4ada6149882bcad534611771c64cc6191314a5246795249c29a5693110630c4bccf226644c297529266961)))))))
(br 96
(k 1 0 0x0)
(br 154
(br 136
(br 98
(k 6 13 0x1291ac972a611925d333062ee0732b44493e498558cb1fc0e24b9861564bc6185f2f42f51709509a2641ccab2fc52cb9)
(br 102
(k 6 16 0x3989b857aa658c25c8f0c620c6595a262c681a9860e25e847a322c615ac193b29a12ea995623254d331792a632c4d13311954d1f)
(k 8 26 0x9584f8cf04f90e3d8a925e5c8990cf336388490ad25cab8aea2e15a10e5c83d86d4a44bc3199e2ba8b95709f5f4570731dc5e4948ca12f13e569560b927c5f8772ae4d80b92665699e1dc6722e3246193a12b2e45a5191564a4d58a98c313a2acabb060c2112439173321dc4b9292ae49825d531862a44e8b95b464c2fc850ee4ecb6a3e1172e43b96d2aecd8998568ae30c378790ce5a41c4b50ee0e21ccb496d2bc4e8a909d25c7b1334bcbd1170b52e430c5ea525548f894aca22e3b8a5ada55c58cab4c406790e5a8850e20bb8f2424678f61949b0a22a44c8ab2fc5340792e48733c9f08722415c8f0b54c427c7714d5b48b89a06722e4a8618730da4d8bb99e1dc4889f12e15e4485a9562642e48f17c17e26c6645347b27c578aba625c85ca2e1572b4970eeb084b8bd18627c4790617211f2f45545c926a9869192594b093116333c47c9893e4bc26c4b9869b8cb)))
(br 176
(k 7 33 0x29a61cb188b0760c51264b9870f633ccb13630c2ad2f13e2bd192b22fc54812632cad51ca52ca23232c898cf29261ca68674cc4fc871470ee2fc5787330e58cb517211951c5dc870f661c4782507656454a3e4ac2bc2728c8ab226284cd18627c5f89c97219a2e4549654bc6294959c2e45d4cb2b22a447a5245c939372a255c4e899)
(br 94
(k 6 21 0x28e172a98a68558bf18710647d4d2ce58c47caf22e8c9850ab23e9889992e568cd9531724c4a3a520ad5357509b4245a54914d31425e47aae1364e937)
(k 8 27 0x5691915327205713e5591325e658aba4245c4fc97a6e38c4646584b937484849494a42424bc25d1925619cab1362948b8e31fcc51522c459c939720c925e5549ba424a48c8e312a284af09896a6188f11912f13930628227e62d6b32cba92f0ad54c99856a3e8c92b24e558891861331568c91724e5785255326423d5709791f2b4a687348415e25cbba424ac5092f14a5249d12f05051932d7d4c41852b4d28b123e504cb15e9b8e3334126232a68668a218c4196914a26c4489709f3143346493155c899332b4718c32924dc8490e15315323e8c8b3a7255cb196516744c47cb916551c2bd3322e4aca893100e6e38ce8ca5e29a949372b45090929232ccf07309484657754c3186647333c998a9a26594ad14d0873064acb69472eea985f12e1e4a885d2142e439b162a24a57d2d42e5310ca16754d2f14d2ac2e4a9aae524848e311e32cbf))))
(k 8 30 0x3892a5589d8988b49312549093f444ba95a2223d8558aa2624e86490a2940e24eaaa1363e86198a10e0f298a0e49ca38aaa8213a4482ac974bc09931497204315491112d21e44695525e17c5e9492c22c43e8831861c48f0970c51572acc39071862c5212662425792f2c2658a1131056921505772224fc95895ace2a69c89db0e49c5dd4712b42c23ca10730735bd2f03891e8385898615662a320a105291e4d8814bc2047d1532542549d1614fc13326c418932c6a495b51c33cab30a12e938a488f504225552fa42c41d1f222848e3))))))
(k 1 0 0x0)))))))))
(br 112
(br 147
(br 87
(br 101
(br 72
(k 7 33 0x710388c10ab8864cc9926e50ca897d0aaaa8ee918c993b13e5982aa9a1669a8591422464a83b8c11ac151274b31e40218ca919331dc5f03a92a36809a0e23a94d554368ee4d4358591423d8304770f68b825446aaa194ad02caaa1ac2546d21c2740e22191a30c1a4b30f22041a4950652c44394e0ad08d1c49916627c059811821b430c951424b85554d0ea6c4ce83d95a4bca185692e2aa608c90be94a1a2949c91f)
(br 130
(k 7 31 0x27c2aa42c9085f2324f9612a2a685cb5e1cc4087b09e55c4e4c68ea2642ad251251b42e4710751941b57d25a25a13eb08b92842e8a08305412ac4087b28a0e4279574f412e4c89f434272329092a247c2242e9515e4c09571320d627c9c889102b083d8da25c194770849129e81c432a1a2583a88593e4342e92a172b58a51424e89291929c19c09a2de86a7a2c29a9450a15ac5293a112ac89ea124844dd390f214e9291909d1d43899210d1d4cd)
(br 70
(k 7 32 0x43192a296312a25c3a85683d8e209d10c5250b0452c2ac87f19442c692960f61fcb107517c514a70ad3045653b1461571a455172182408c28760551211245ca464ec1e891ab61c4588b213b2325687f1625249507b0e625c3890b2aea6aaa4c41462c8f21928ba1a47c668a50a725a28c9887326e2e44e9574e4a089f)
(k 8 39 0x2325248f87f0e22645088912a28c998792c6594ae90b2625349699a2ac2b428a8ba7242c3c92f0c947cd4a4a08c95aa288ca4a1e44485592a19a9e84c93b47d5508118628c9187f23e6bc3695d25e1cc75030c568ca20464a8a2ad6f17215a4e89293e24a3250926e0b294884a6a09513504b8871d419ac2544c293a2ac9e91917e16421cb90be2c5551821b42558135e29c50849415f42d2314e5a4b797b2c656ca583b24a1cc25e3b9664cc298550e24dc9907516426abf94b2b6494af87b13a63ca18a721ca68b92763055507b2841a41ec5990e42c538c125e26aa6a5210e25c95146025d5512acc96628c4c93e5684f8651722547f12508c92a4f89a1552322fc752041942c87712a6bc538bf1e41b42cc4f94314e5683524a1320ca5386d28a42c198412521745994d24a1842c89f0e21e47b1422042f8c13250d))))
(br 96
(br 82
(k 2 2 0x45c49519)
(br 130
(k 7 28 0x21a25c14614c5587b1262fc44a9a1c48684cc7327e1e44494f3065ac3f85846724c1e433a8648c3d91a5c95105d21a02e5c95e4aaa9a1dc8c96127cb3027c951352509f112be84e49f17e2ad3d019c8d5848f89727a4952d0951942cc4f8732722045a8ab1b44ac2f029a59a8a4949512c5743684d132224329550254b912e4b44faba1241886d0ee1948d1d428c3696b17e4b4b08ab2fe488c9)
(k 8 26 0x16304996a0932d52b09a194588891252b4bf85e92a15aa091f12248c28694a7a093494c90ad19225cbf0ad0732f48d4642e50b01c48cac225cae97109a5544689111240a1223e559371c613e3242fc64a5e25e4685d0b30b319d2b08d5841663c92f2425244b88d2fa4b4b09631928585e92b49426658caa95d25a484a494325e4953b2e4254244bf0b24b492859a563284a8bd1729189189187315712c328b30b9276349430f64944854d2d20e2b083907b1ac4ec9f09524d552165685e84aa561724692515a8b8424950b352c5f8b92c22c52911909527c4989108a4b4c2865156324468da2c6494569c686825e4086f464909232162449b9451194f4c094d0862c48f85691a4a539)))
(br 86
(br 143
(k 4 13 0x858e32cc948a726e4f49a8731724cc9d8bd)
(br 155
(k 5 21 0x5442f4859235343287510d4c415d350acaaa9285650d55c5552d091aaa9094127a1349f8a52d65845a939)
(br 113
(k 3 4 0x12f25a2544950d)
(br 78
(k 5 17 0x1ed550cd4bc398931423249a94d26212a50d291668684d22e2d433539)
(br 133
(k 6 21 0xbf2c6234d79852464aca793329a1514945c8670ea3344a83888d12a52c49825c672c653ca58933725f95b30a2e55514d0d50d1932461c4a79925049f886a6224a2e4b50cd1729c92d)
(k 8 22 0x50c5ea8a574aa95f2c62cc518731410b593f45d4526227c99a4a1454656f29a3162e4b78a72861723295729a1664a93d19a2453b2b219a4b5231254d44652f1191722a45a8a52820d25393525e284489912fe2544f9394a42fc2cc50d230648bf4bc5dd250c9464b48ce08949535043b0e4a84cd2f1594d4b49215346f492ab6aa9311232aa17e9285713ea88998a313221c4993b33454409350d5112f4848c8ae8e232450c1d43349524a9784aa6a3382caa18ce24d691213565444993556d552623486e4bd17e5342f4671512764cc3289329c5449d99a276a58a8aae25a9a89a86529ab086a14f2d22189aa9a1129786d2625c8534a78931325a45514d2aa5a54513e5945087526a1b4669311664958522e12a24c4f8a114d32450d6125e0f6488b289f0e24d4974a50d))))))
(br 94
(k 6 17 0x464958712ae4c49188d156246a193713a4a49a891048a321643d93114e4f44bc9889d324179352c649495a1a24a2550b0b925e2cd21)
(br 82
(k 5 25 0x42c8b9612ca27c4992f16a1d49c91f12a4243d9669286d11a2745592925a28471919)
(br 95
(k 5 22 0x9185a4498872764b4b095114e4143d897554a6a1a1564891f2122d49892113938c4c4c9)
(br 92
(k 6 16 0xaaa764fc3d941252274919612722aa0ea918909232664490d10d495050950ba8c8b0a164bc2d4439254b44ac59)
(k 8 34 0x4351724628a979492824d49492126222e9c91f21620a84853a4a2a421a414a70d24ac29a53a7a14c2f9652764c4a080f60f66689129c988790551fc2085d0a61cd0d4bc9491f21626a8484482aa539122624ca1a92826a414890fe2042c88d0825193724a47c9490919c28d4f13d15526e2c24144d4343982aa4d50d29c5587920a5a4a094d23e42c40909334468ee13a9c850809a8699a51809a6694e53c8596f4bc9c8ab1221cc948e2648648892b62aaa494124247c8590925a4fc92931256328668c91b424427e66a4a4e4950534a74343350512a8c8868952c430c9f0c90ee4b4b589f93a1e4928970d62c47508c992264325092d41ad4349a8712824f4a693908682249f9469b875494b793d4148b9450e6648971262a42249d0961643689f1221944349695726e284929861464a91f10516a274254c342432519252598e3))))))))
(br 95
(br 51
(br 134
(br 86
(k 8 29 0x2f418c952d232c9a86b0ca4b857c5452325650c32aaa3d86d0a724425c29cb1a86b581743192e9484b9c614c1b84d47b44c2c63d8de037a464bc850c61dc39925262558329292260d65586f304464c68270c641cb086f0fa4944b96624a5544498325606ca38690852f44886f226858928448e638c948490a21f41eccb0d614c3686506e12e1a5130de3a8c90554b49214bca893b26a53471b0e1ac6288d28a0ec298631121d4494690de2ac2a89526432c32c6930e42c838c3a6a0ec2aa44c974948714324a216898bd04529c1ed3508992329c298b3264244ab0911bc32c9290e9684a8cb26a1d49686b0b629cb187312e4f89d86095621c369252624bc3a92d26a27cb9)
(br 94
(k 5 18 0x9192b18652448855172214a892d0d64cc3b8730ea21ca38ab)
(br 98
(k 7 23 0x5981cc55a660bc218e3216224a382f949149244cb84f92a1cc1b81b90210c1124a8de2acb33040c12ac991e427c6092f21461c929920f2438598fe1322ac46a2618227c2d86b2861ec9709713e5382047f0a60dc3587914e09f214c30e68384f961286214838a708530c4392d2262ad29)
(k 8 32 0x182029c7b214ab83709a4c4489290f2998732543192321638c8984b0a61ac18411225e3d92b4cc6ad0b2ae609071c64d42196615724a51c4292a182488490c91942992b0fa2644bd230c142c304e30d23f83f8e30c650c978591122442f9130d6204a38da14e6184292f14e4c42c95612a29c3d99621c1e44487d14e5c8244194c129a122d38552425586d2625948289f0b21824a92b1121565c853a0e09f30444c6532a182c29651614148c93112a0bc9095932c3790b09911261821861a0e64827cc10954ac838e612329c7b0c921c8d09913e0e42795706a38c2e8492c21ac969490ca1cc4387d196244468b91d40ca1d4a391a25497))))
(br 130
(k 8 33 0xa908d14e4fca891f16655447c9541c4b8891222729e89e9921c4172a69072ae60cb19232861ac658490c61a43b88106b2342e8408fe1942cc970e244cc108f8a70ca4693d12eb0832c8d20e0ca4a97d23e5449a8ea4b43688c8fa232172538890ea44c3e9471961cc6489112e5544f86d21416a9e932166628428bc919212634968590c23149f87f14748c9e89ca265444891a113314218b907e1fc918be21c648a914e2cc4c8952ac29abe8c118a226b08c312e06d20e1fc3992126a629411922a44a96619525)
(k 8 30 0x731330972664bc2198a18cc1262081495070fe09290a6294e12e5988713d25aa084f91214e27a4b49f24441cc9091125214bd152129166a29311522ac3292a107252629252122ac4692d15229c42a3e2524e49088d28229c4b4ab44c4ec5352d0b31562a43d94323e44cc1a4a29c3295a2120c30ca9d9432aa66489941494268ad0ea2143e88912a4e498897a8a4c89492d48c15290a1625a2644a94d0fe59c469450b34ac8f957286244558a725e4f4e30ab25a65850c6193e21c2b4bd11329c465450fe2a48f9292465c85c88992931535)))
(br 57
(br 96
(k 8 20 0x24a838b915616a27c9e899a8a256599230b32821fc4b8750422245587b244588505452542b4b94642ac4289111212296a1216f25e8c9450c548c9e88ca3e2e4719335342b424d2d45c20e2a84b1221144087b10a0de3f86487b3421dc3292d0da1f427869095244b305511a5584a8b212e62838cb311a4cc55a5620e06e4687b2e44bc1bc9120e1ec9f4341ec2549f13d24c3292d06e2ac28e4f90a16327c8d15709a254b509313e5c8598ab5ac5dc498c61229189ca2628a2e4750b332505)
(k 8 28 0x4aa1a524431728386483d8b112e869962cc4f8a39292564ec8c88d13e5049187b18a45c56d0726638cad14115a32d6f1071024844d5251724c42b4063534ad2d65842f8865244d410d4d32c4d55508512a9282698a1428289f43443517010d0704332c4fa1a94899a3e24a26a4a88d1664a46494118a56c9190544d5109f0c541c588f220a232568852525a84289a929262484a093b09a13cad9255348f8310f25e849551196978569051020f22f4551c63881225092508527d0d1122cc6c47109f2342cc810c92ac5a855a5651c718bd42410a2e4430aa38c464ad2522d4a2a720ea2f44f9252923148995710248c558a38930d65bc4689f08732c2a8ab246868b91521e43f89296a4ac9c91f2124152d))
(br 75
(k 8 29 0x5e86281884f982829131191d4538a90a9244978cb09f264908bd20407c6095a1432b4432620a1147514a898a9481ec6185b17a10e838991964084358c5147903d89f166408a71622a45084395a29a5e8910b526432a5a05a90725e32c3f8a75845e8952050912f4d4214244cb0d21963d95511a14253891a5e0c51624ca5a122598859822f430e329432522c69189794e14ec5891b265fc1689298224a1949188d2aa0b110d290654f49a94f25e1ec6fc6085a48443832a5a898182a3a4a5981251312329c1688910a2cc85ade2464d4858b325e1ec1a8654cc4b4b7892aa225a5382d2fe0d85446926a196329262a2494358a192d5dc428892fe41c608cb11a1ec4f09311713c5381b0c6232b18870ec564a892a5682f88d12a58c3c8629664f89789f0c12cc3d93528e0f6928b10ba32c5ea12868c39630f64f4495b9102544bf92326a17ca49450f23145a8489324fc90871272424e3)
(k 8 32 0x12341c20e42c2e9930a66489e8cb48c8988526a3146189189930e5544284ca26979311871d42445542d2c4285510a112664d2b09314e2626188522692a1a0b260825e488c924a182899310c6869561569c82650d18624c5895b27e4649887129a2049492525696821ac381b2ae5044ad0925230c4387127a0d48f8869224a8930da4e44347510d1f45893525a124908ab2cc5484ad450ea5f494935132484b50cb10a3045593926a142929720b925a9c8912125a49f88929a5544b49fa8a28e55886932132958489820ea928434953242e47d0ab20e6289c821996594a08b924a244a710d172618305452c2244619410922a43e8ab2cc164858b908d1d4b541416a2ae4ca564e4e3))))
(br 83
(br 81
(br 151
(k 8 28 0x2744884a9922b4988cd2422149293509109124a4b83b98a12a838288de0fa5693110a12530c890fe09513a338c511a3d89a9420ee2f4790912cc2144a9022c42b42b53512a214849250be4c42b87f32c1028387f05e2444692313a584424ac84aa524844c94924a628244c398a0f25e8ee12a2753526212a448535094641a49d9250e22343795a05961ca69a30c3224568c3ac246498ade64a1a2c23144b9592422541322350d0f6c387f102214334591494d44b4cb08115c3c8659660ce5e9310ad4945a8122274c50aa48446a1a2844348908221a5693116a6493f09d54494a8a15a0ce8697219a9c8e3)
(br 159
(k 7 21 0x2766492318a4e44892b26a414246484a3941276104429352624a5392744f5371192565c85c91212b04e8de618b094164c9092528a2ca5ca0a1fcb1840a324c4949090c92525ea0e19265883841d3928e4f49693126a48c8b9431962f44a93a668db8988892762f5172324b492969172568e3)
(br 161
(k 1 0 0x0)
(br 132
(k 5 17 0xec4e89292b2824d4ad923112af8b520a21a9483f90251c1fc8309d24471857)
(br 175
(k 8 30 0x4ac4ad550f2378b1192495071895a430c91961166ac8588ee20e4487b29a048a8a2b25853d24a2e5074144156b1592b621a3fa6a20aa38274a89922c4b19960fe4954114526a98820c204bd18a324c092541c515410762565c96b07e20a6593b26a90882907106c385ca2e16231441cb90c92cc9894124645c6589117c2744f4aa83f92a1223493b3122c45a931282515074a44946249d8212de514b59612ae564a687b26a11a918b14348b95a1653141556f58d137134508852d64949aa0a172b09314e413d2765046f07e254b58cb2722d466ac613c0182c8be06732c618b116a2f47924a8c8e3)
(k 7 30 0x544b192525a3345892903496631458887434838c31c621a2522429c8bd13328a0e4ad05eaaa21a5446689d2b4b09052663369c8b118666420e619229182cd0d107414c91451e4958569455049d8868b92824ad3110545c2521245c88528a5050727233482a32172434aaa5ab793524a38c6f18f081464648c333e38c43b0e11a2464e8628c34346690724a2c4cb))))))
(br 94
(k 8 33 0x18a9f8b512a55cce94d112214c29492624d4928514ad5542d69fac20de20d6f26e33e8688383e45c4d57f2a22043c89d0929194fcb79572624cca192f143276524988b31868689d16320ca884195148c0fa4199a2324344995f102254988cd16a27495897a76494a8a7a2461e49f8cd2864c49e8b513a4bc71092a5e96897a6a25e25e8695125a1c4408b50f22cc4e8a505e4d5290bfa7e5bc4089d1862cc9592345c434a892108393f4ac4189792155c9ea4a21ab78811512320cc24a522747b19c48c435252d24c45293f19a60c2593b10e2cc6189310645cb189d2a24acafa8e0794342a94d32a3144352514a2d48c94526a45cc912d24a4651318320e3249784b09794719d432662ac318b32264b45f1070b52cd1f05999251c4bd5f23e5bc3d94124620c4bc4aa5212e55897a6a4b509)
(br 51
(br 101
(k 8 32 0x1e4669394143e847d3b314a081ed874949a93112326a4144b87d14a908ad056956a88a8a2e2beb18a292327a24ab08a3a9a47c8393126a9f8918b327e45c41c4f07e68c9887f2c620a89b160f60fd2d05bcc504298a3289520a8c85595a4c49a9250f630c548c92c6bb8528838a50f64d42498a4f88f8c915c23e07147cb30ba214ab96b2468284310530cb382ccc5584489470c60bc279632864fc51d1329245c9693115a4e88f93527e4b52914d24a2145493920e66cb582f15a4ec9684f28658c8993f2522444b93124620e66a6e1560891668293a27a585291054b4918cd424122a38b18b30b312a4944684b10a24c99a764141dd350b31eca193e194178598be26a9891707f09d30d2305f0fc2444e89e28e57ccd12e2b50d)
(br 131
(br 177
(k 7 21 0x12513a584bf8e317219218aa895729a554959311322345c9252865dd0d16a2129f8264649b115a4945293916a24a8493f57c2b96128618ca682146195524a564ab895434568b50c64fd7f1c69d83fa4612326e9e8114c306f2cc5692b26250c318572de86837a9a38ccd)
(br 102
(k 7 19 0x9089193d12a5ac9593a25e12a918b32f2544d184a865244c192b18a868328be28a9f88492f2d64ac9d84518a2554d13909d2e24e44ca8a5349285f41420a3793b27a6ac358bd9065949889fa4a2944694d4dc332869312ca484ab90903e4149ba861668f8e3)
(k 8 32 0x4f8b9155244ab94343435616cc994327e21a3e8652a25ca562aaa484fa6221a4bd3d04fa1a4c8aaaf601da5e619513244143fae24642e49593d2d4134b2981122264a19510c65549e8c94e40fa5a93d21a25d251051a34349509d91f1662d4b8923286564a88c92aa1f50507d4f44a9292c25249892f2a44944689d27e187554c32e24ad090bda0a554a489526268c8c88d25224c919452864bc2e59327a03a4e90929421a4992323e568514931452e424c8125220a1d8c989668c4fd1909f28a86886a5e09910259a761725f42c9710be124928952b200c0983311a5144eca2a1a4643282fa6e08c1fc60c9310c4ad4d086966d1864d6b4a4244bbaf62d8086b5b063d859859a1a8481993728a2b4949a313a60c5044b25e42427ac98762344ac7b276d989f8bb886a184989f25e35850c97a1a1f4434812725ecbe8492422e4414348810c9434a293a0ca434850a690a928ae8f227e4ed2b30cc5)))
(k 8 32 0x14aaf93f22647c9794313e18a998e31122a427a25cab11a48c4a91f29a244a28a90668c524216c17a5e86862a2e27c9c9851254ac988e31124c884a5a1194e4a68559192c24ecbf94d22e5153f26e38c494448a52e429a23466abe3150d12529aab8b2a86066ab219aa19931434c448d2129a13224844a7604d0d2664a4434c509718a9288d17245c528b527e129192a19333320bc5ca3254471a5e0308991263d99a2443b8b511a19325c4e98a2a441a5a2328f89f2b424a868830f621a9a8a525a4fc4f91312e5049191724247cc2897a72242208628fa4ac9889511238c549660c52fa0aa4943287f26a214b192b03e3143d8434349927221a9b8e32522e48c98613f4943895f27a2a44a87d0fe0f6408c328a2be8688915d1865144090d1564244b88d13a334b490a242b782cd2527c25c9f96a48d05)))
(br 132
(k 7 27 0x4482c49912e16627ca894929a18c4188d18624c5889941d0d10718a3245d0b318620c7b12f294828b50ae07f12216caa8953148293310a20c598b52743245a902123314af8a50ba2c49f8b52825352904e9230b4ac24893f1616145844109d18ca68648c34144d5131fc315190c516444818a97a1a24d0707f49427c7d09f214588cd14a6583346287b33683a5627ea18e3)
(br 78
(k 8 35 0x4f84b986624a683f8ee154cb11255c3d88515a1bc5546149f41c719330cd50d0d1064fc958a5272056aaa4a43f93b0ae1449710d1a4be88d2660cc3187910e204548e31122ac598a503e98a4f8c32564d521065a6a58c9c856a4651c96929282294af8b3186245130b7a1a2a49c9353248f816c348fe154b58032ae15c2e8650ee51c38823066484258430c64e43788527e4ac1fc628853362a4618c941c32c4694710a5ec9fa46244899332868284b96a20a27cb90970f62b517)
(br 60
(k 7 22 0x2c229a62a320d60fe4c8599960e311a488c52aca185b1628693124220c32d0510727c2652b0cb2945c8b512b10d3249892111a4cc4991722630c588572522d45c9191c650c418f61323246284a99651c4f85594a2e45a9371c692885)
(k 8 26 0x1194b419619a50cad11345c5093929a968b325220403b28648ccb4b43898a2545292511241d2f20a2143a648ca694327a4bc318b3464828c308394d4e4a092516252cbb9312c632d3726a26e32d1310545c2b52d03d98a4148108c895165291c69f88304289509d89513e86ac6838a5139514948b192926a55c27d0d22e41427d5128e2448988311a6285295620a0fa869321120954343188d19a41491852ac2839921022e40aa42a1a2343e8712526189190d23297844cc54b42c2968852925344b87b02cd392aca289512d43461a322242cd0723e12d245130c528aa0866a6219a4b53512d12d16286a5212a928a2862992908154c31623348991f262284408ab082224929395442ac314c94140552cc3da1a4f99638c7f03d9652a21544a93513247c8999a324829291022e4429520fe15a41c7193758c979511921073342f92923e4d48b85525627c648622e410a3fa0a1c62e4648b64b4b5)))))))
(br 55
(br 63
(k 8 36 0x4e8f6a68434b92321f49e87113b12a0e63d98a0b9315290710c52c2524b92621e48499b1051342e47d0d618a4a93a2322e43e8728382c28298a9c86287d4bc41c949252f65bc4156121613a8488ca8a1e5410b91072748680ce86a0e4a84b0c51f49791218a5083049507a1b43484b0ba1ec9726a18a9685c89521c28d1704193e4685199a03e92b28255c3285d2548f93926a1d4b791728a58466966648910cd2a42e4850cd2c42cce30c130c4c8ab)
(br 85
(k 2 2 0x2cc67)
(br 89
(br 86
(k 7 31 0x48c8592f24a4b90d2721a407d31497256194bd982132398b112325e5e84b94645c2695b097254504830f627e438a113747c2724950746427c21c4fc3898a4e53d0ea5acab96129a4949995b0f6b184f92509e47c438ee1071464f99222e9a8a908712f4347199a27e89824c9713221c9595526e20c3d94d0bd3052d)
(k 8 39 0x1d50528a664a09490fa08f895304107274498750e21121d4c14dc575210be5bcc5414275292b65242929e8954243c96b1424c45151927c1f41713921c12a515393343355710b45c1d4314952622848c8e325255c849462323352f26a20a96860828c85a0e4ac9698a19a3284f89547c848e34941191cc8298a494388a10fa24c3c92f26a3d8275071464181261f44aa0e5541e96b09d126b09250ba2a50526220e8c92d2264d48b97220a314c90710e328c4e8ee04498307d28c1f4971622843c8859292763049505e12e49885a5e4f8431c65bc2ea0e21c3147b0c526420c4e99d126494508530ba1eccd0858c11421dc3a96f19a839928686489d25e254928710ba534999132121cc3d92b10647cbd))
(k 8 36 0x18239827c24c3d85d1026142c9390fa25413a4389320c2550d41428ca12e4ca86512b21a5c4909312321749c8c125248d451222a41465ec9f18247c978a949421c8527a324aa87700fa4f92127e1d43985f4dcbea0a10e29a268794344fd2509f514979190771822542fa525bc5087b0389612721944a85d0f66184a8be8fa10c6087528c2f87910a146928439425c92331409f1828692f2de5049198a8484fca33344fc4a8a11524944e9550fa2241d86725d070c545c3043b9322c42161061724a4aa94686898a320929e8628864fc3184fa4a0a3494a791f2de4c494a8212e2d842c9f12e4946702393e2653b25e24a5884a4a30e613ea082f25e4ec24c3b0c616cc908c88e9182164e90e66a0e4d49691726644cad10d0c5304e304f49289541c418c528c958b10e647cbd))))
(br 131
(br 67
(k 8 26 0x8589732e9f95117224c7195b2860672cc4188d10a2548f8a116a2e4c30cb52c30c5a8e619647c9d15542423e33992086b182d53f23e294568b616686864864996314cd88d282424435291522e47189d1fc25c4a88292216c398550f223419c3987b2944e88515226e2e4ad09720c106829452d4948418598b1a16a5a1a172a18948b329a2050927c0b199a3f9662d4648b931e0fc428bd1869183f8be14a2b44e92314228a494c50be2d427d1935e2f42c690a7e13a6698f04344f5444f94116a4e4435310be2943c8bd27ea78ad85f4f418a1e43d9430fa4649f29e5144988508630cad8528cb2743f8a90b31963984fa1a17c27e5049f09d13c6655b2ae27e3f9728290902749f434c68c905f5545283aa325143c89ea7e18a3f8b510d4249ca5238ca3)
(br 79
(br 130
(k 8 24 0x2744a8831924ac489832862043985916a1450cb4354b0ce584192a58fa16a5145042d87728a5ec8598d30a6592127219c9d0a112a5048c95531a1fca2875164434cbaee192529662aa2ba4e5370c14948c9210169394dd3d0a893abe8a0b1a0a8922598a592a50c4988913223460897434584275374fc2c2b19770d624c434c91322346085334656c27859b0650c8109fa6e4844849d2d40e615c5c5512429b826a1a3045907b284c51432143064ac908e3a8a5998b47c1cca907d13f2ca6287103c8fab08859212724e8b09822c23384e941242bc81f4c507d584590930fe18a584732324684e86289d2ba2687928a868c18c113a1fd7b1832fa274618c147cb9)
(k 8 23 0x5c82d4b91f4858c92aa2169588509a5152512b282468595252544bca693b4e424c1669293b514ad143274554555214a42c660d414dc2d43da620c561cb19772964dc588c12a22749896125e9e82d44a5613366344a57d11a20c5092f09d2526492b4f42954d1628484a4a325e1ec4883318614c28d5b0fa20c2b4cb3562d6324ce894982514b49092aa20ca59261fc4ec4ec4ecc93144e82753b55452d2f06193a288424951f460c83095252314c113213b52cad2cc4a46087d0b250cad8851e41292549784f2cca10c1906588284c51621f45692f106304338792e43929d884a561dc3c9611962441cca12342cc19ca885a192a586298218a324608b218a3048d0c11e40b6628792e428c58cc52142cc569420a132cb142d0d))
(k 8 26 0x554c514232c4a44a415c608b124a9b91963c2b49d2122e271892a8a31e4dd0d13c5ec6701d98638dbf059a9e1464e4608e32525ecad8518b32b6505232d6bf89d0b34fc555d70cb66c1784b1fc304a889d262484588a914a5345644352151456d4311930c5fc6716a2f42f5490589224a8588fe186274d594517a56c1e4988a932c609511d44342ccad494655091454e52f1a70a3186628b113a38c314435652825986731e2f456ac609117a3349f9511022d43287d0d638c570a52845481b16218c2586707e2f82cc3f99a0fe608b510a186305390b358c528c797a0c313c3d92914a658950cd2b41663f8a35bc2cd250be38c83)))
(br 57
(k 7 26 0x972264b48288d2be4cc628a9095865304d795725e44c5096a12d27d191c648cb188519328c4181824f96a434468890f619c718cb10a314c30a316a18a464588a90fa2949f10a38c508cb1fc414b597f2ac2565a9892fe5aca38c314a18a92a1224c414568a521a55c518cb21c0da599332d6494439352e4648bd)
(br 63
(k 7 37 0x10929a0c2ac26588127e1b4388670a632505152284588629561968588d1224ac9c8b53064f8991050628ce1ec3e8b587b2d4b307b12e12d4b0629666583149f20c306d586b0f622465925296234418a618c4992322618a2e4aa90b26211c449410f21acb59390ee234418972fa1066585aa324a48989924624c55b2610cb18b13044e4a30c555c1824f94a142868cd0c5242978e3)
(br 167
(k 6 20 0x1431132868c98b2de28ab09571194e49a9510c14143145693a4bc30c91828d2927a4c4a286b12aa1a1a1413145a8cd25e20c9494717a2b4ab89d2ccb192e2ac8494d)
(k 8 38 0x18d147514b396512f4b466840a4a2d627a2b44a9311125248c9431861ad71434a889d14322648c51a421868289f9054e4b192e20c5c95f15604e84e85854d2cd053464a4a3996244548b527c27d832562de544a497b2ce5fcb09452760912543a87d29229a6293125248427c62a4a13ea382f17a59982256584989290ca0cd0b0c5214568969250ca5149b8b915651cd595f05e4156b0a68cb2821ec2686b1122e43e88d0b64f8ad17a334bf99310a4951909293e9c8431252324986308144c918e30b330c30d432ae4342cd2f2c625e15abf8b328c418ce056a1a21a6593925c5184fa422329495f26e0b324a4fa0a24a848831c62ac498ee11f0ad5ecad96644c918a6a666bccf840abe38c5489315630c5c96329610c2d8cd17a63ca18a3093129484b88c92aa57cac9472c648c9a91313242c8284b93a4dc8494d1722ad3f2ae43487)))))))))
(br 153
(br 103
(br 87
(br 136
(k 8 33 0x584be93715292816a21c548734dc408ab17d435252ba274a7969092a429a856a8a48c2ba9f92b4644d4be91928ab8b0221a2750b14d28acd821ac092e4d49595d2962a439a7a09b2ce15cad1724945593710222d2d08693e29e9a8730ce3c85aa3e09313a0971ec2c8610da47c1ed7f1369f92b2b4458ab0e61dc4084ac4dc874fc8f86e2641ec793342244c90d16a2044587909f1dc4b44f50d6a427cb91560ca2d59b4bc172548652965bcb18c112e164458990530dc4d85f1371c4448b7996204ce8952da1cc4d49699a12e868771d423e388b526e29c6586112e2a46084f8711964a89299a828b68bf8a7ace10e9b95a2c6cd84394e0f695a520438e229c4e89b1291dc4bd451325688b056a1a4485699641443479056a4a548568cd1d4c91452443348c9292da4c539)
(k 8 28 0x928304484ad2c2aa84dcad4943c83249b1342b49b97225453c6696724a9582fea795a2045c86726e94a1a4e453cb514a256484b389727a48c4dc7514a4950504b8614153f12b0cc87b2a666c3a83daee8692b09a4b443859d0d0955dd4f28a2ce0e6a9945494ad0872e44bd390974151910d1192529794d26e144232a1a4a5644a52d12952c5493920a5089084489280cd1924ac084d27e4a421a46a462544c8a54bc4395a5fc499632564dc4888b1664e48294e1194b4909591924ac5488729a4dc9c95747c25e29c9289709f47c5092b26448a121054944bd191452b4b3864aae2324a89b93a2964951f0ad4a427c64a1211a1cc9b83992e11a3084b8ea0bc48d7f2c625eab9930ce868911054e4cb))
(br 149
(k 1 0 0x0)
(br 57
(br 151
(k 8 24 0x8994702b51159ca381dd191b4ab92149426a88b3a28ab890908496aa68ab99b4f446832d19212182425472229688c9472ce3044289923e25a4853529a5149e9412aeaa8444b09452b49d04a97226c3a89911a32c32cc909505126cbf83a92e12e3d88525a16725cb492115655d5525227a8983291351c32c4f17727cad0a393a59a1a22244c911134e42cc584898951225b42a94b216534ac94127247ca283d8ab0aa272aba22302a995a25aa384b9492265fc9c8c916a234448950e22ad190f22c2a8888a1222ccd)
(br 102
(k 5 13 0x1dc29a9b925262434bba224e48284289b91f086aae2b95a15ab789313226e0fc475fc2b475084aaec987b)
(k 8 28 0x8882e8c917f2b5252625144dc9d04da6e5552d03f27c5dc670b34645893b1114a4a0860a1624a9a89191a1254dc489412164d494921534495090cb1a515751cad1662aeae8ab9920ce1c856b0204d90a604ad13c25c99056aaeb78338cb1d432c558b912642cb68b30ea8882ee92a8e42c4c97327d0d042459a4a4649891351c2cc752224d46493d13725a2144993513e54c4690b27a19cad2d44a45689b0854d4a28992b2224d39230339532b42b56d494a693712513c4ec9a95516aab93d25a42c84941122b0848d0524a484989ad2aa4a44c91112242c9ea72022a4a2c44f8852ea44c46939282274aba8e4f49892129a24448d2d2162648494a64c3d89289d13232c4685544951119c6099f59c5589b0ee2262749895924652c9d95329a4f4b89192b4a0856aae20acd8c0a6e4b4254911114e51f)))
(br 75
(br 86
(br 134
(k 7 21 0x65a8e5dc1943d88d2ee42d1309aa26544a69312424949495528aa18a189e25253865a462863184c54755c24a8893d29e4844697f2522c4a994715748d371371372aa42c469932764951328e968ab8c10aa91144cad95d28a53caba5a494a994d12d51c90892a522aac082524ea26494a7afe14e55d2309b4ed2f0bf0c61ecb195715621c658118632ae29c4b089a5e55d6713b24c67)
(k 8 30 0xa296526a1ec9d9874fcbb8539254b49c89f0929454eccf9a70c61964387b2de156bb94329e4f45152d12d5c42529f92d13e889394645849496f0f64b42d94d28a978978b193f4451306355c2ac8992523254d210388751ec4a8852ea514978671622266583896a55c44d3b135242bf8bea7227ea68a12f219a4eca789f1624e4a6a6210a9195528254c4452911251c9d11124a13a59d2d14f464aba1612125a21d112b24f4214cb0b627c4685aa1652cae896a8a53c2149b1625349c82199a24abf88892654c9195528e50537))
(k 6 22 0xcb304ab9352c24c442825aa98b551d251254bc4650b0a54a4588990b10bf2d50913d4dc4bc4e4b54844e8558c1162868608cb27c53d110c1244254cd))
(k 7 23 0x28e27ccb13653c4ca1a0ce29c6588917226c9095d4949e92d09e96a8891909f52c2546103aa1a6482e52514710a3094f12547c9a89d27a264a50b92a413a2ad1121a51c4c8b11426682c4cd1114d53912521a27d0b0992440ce5c8a114e26c8f89290213a3a88ca220e22a492992192a78c083290a2844e8c929605f19ca904358c2796f32c2145f9112ac44465a1a1824888c9234e505)))))
(br 95
(br 143
(k 8 26 0x10514520a558465392e4969551454ec2ac82a2618a8486088928a2f421d6720416a9a8464b08912564f4559534d460a221561715b4dda8a1569e98a2323c94911918a9093104ad116b421c48860a565d4a4b021dd0516144c445091132129689c93b2625348488492d31482aaa3985dd11067514969551025383c9132c227c3150916a4e42ad051552e52501cc4391317219d7115241492aee0ad44ca72562d8b39112a22f4a58a10ea21c5392f1221723048893f2de194ad13212d4ad090ad3245492527257827d25222464648af2724b4cb)
(br 159
(br 87
(k 6 15 0x1351453244b899177256608b52520c92de9494d2565545849a9534949e9572b425e4d55d2aa5bc91972252172568c10ea90819d2d26a2542b5252a44bc88a1612d444cb)
(k 8 30 0x5316d4bc2b48284ed3507b4148529a1243295719c2ce4bd1942c4c84288295684856a4215619242a221132144089916a27c0189b28ac98a99112a44a426d352222acb484d4b525a5146496d12251ca085f17a4a4a90ab534859090bd1949e86106d15a62888a0a13e444810a92648709284daae3387b13c4bc51d2d27a17cbb9135bc1932b42990a4bc2f84a98220ab793d25a0a25e97109e1b8648918888f62248993b2de4bcb493d2b428617d352ac4a8c51220be48c429470f632832a1212232505085204a702b8ce234c993d0ea1eca192109793d3044c87b27c494b8a224d42d43a8ca1024849894f42c4956303152d20485aaa44c2d45394911127c19d254140ca2c4852f41232ca59ca099b18abf90e63ca692127627c5394725e2c429d7727a5448995a212ab92e04946455825d2d444cb))
(br 134
(k 8 25 0x8990a10a4687d0f22245e88130226c588a113215a3a81993e2cc2bc910955c40dc2b192095304d29930f6604598b795d5c42451119611319cad0ea0dc4f8c208519c9d8751922cc4f8b613e2bd4b0ab8ce1925984a84a95a15654c4f94d1364ec19d675c42385589f11a11d472961665149d86f2ae1366487d162234558ae60844cc92524b4a58888f259cc08a1494494af19324215ab38b7a8e2c2a2833adaaa856826c673045085592259c2b5a531e1ec51c9f14716c88921214116156488b393e1622e49b3045e86e226156182568b113e6942bc7b0da63d6714228e4486096652ca6afe122658e60352cca387d05e22c2485d0ea5c4538859324444687b0852c42c45e9471645088993d26a5142bd5529a48411cbd9430a266cbb9110c6928b0a8e4a4ad09506e5544c8452121ac9688b0ea1b43e8a126a214628ad27c27c27c8132c97)
(k 8 30 0x1530b88b315e48d3d1451351113e6a44457f0c6524464b90f22ae8985ea8e424658991822048585e9452a6574648c10b3444ad89f27a06309a54c8c8e644c858372b448c2d4ad2e4324af49425c2b4c128e948bd9351822ad4d16d2925bc5c8a74842768c92115e53c659a928a16615ead92929a48ca795a4244453d0c144c2e5254b40675a44b947246544ad1323044941ec9495a4f45e86514e5bc5c9471325a894a26534a29575544653916d0ab4f4a79572ba3242a69eaaa504a48aaa4a29c494888651925b45c47122c4457f28e12e9c8851194d44c892a120b344545081222858848a9a229084955b2424e4a3a5213d55c9aa26534c5))))
(br 163
(k 1 0 0x0)
(br 69
(br 177
(k 1 0 0x0)
(br 167
(k 6 21 0x5693e38c2747b17230455888aae44c5dcac953152336ab88695a27c25d390bd21a3344ea6a4a4718b91234b46291319659c17a5e6dc5157f)
(br 79
(k 6 19 0x1020a64e48c87d10e2a45dc8c95a338a11722324c44494e15a4d92d0c1111171305772721bc3c8a11cc578e347c8590d)
(br 179
(k 6 23 0x28cc92bd7f0811722d45486311a2ac184a519ca731e0ce4e83992e0bc609430be136378aa9291723249f8ea0af4644e8c125244c82a7202f13667c9283f0de8f9130ceab90b05c8814445093913a2aca08c513632c87)
(k 8 29 0x2946689088694e494ad28a2ae514ad9432da305110cd0a7246514368991825b50d05396f6045596d2522e460a2252c39b0e14a55d2d1111d414a25a760bd13c910a756427a869450c928a5fd112b25345352d07748492aee15a5483b8aaa1a2aa2592942c2525141ed0d2b44c8a11962045592e2b2144969770b566d0913d2329c8a08b88ac9451124941f2fe23448d2f19a8889aaaa4b42ad1907b4241ed0504bd23444910ad29408d6045c89eae2889551222aa829090cd15a444991254e4af03897f2ac3f00ccaf04667c9d93d2ae5388732d1f03d97144cbf89b2761522c4cb232db84882fe4389326230455a224fcad0ad2642b59b040a3e2acc92726dc518970bc1c44488118a244494a510a24a9c8bb8f6338538668c524a41460a722f45f0b909b0868ca1ccad1024a45585697238d2f09732c2f49102192e9f90527221c6f)))))
(br 137
(k 1 0 0x0)
(br 159
(k 7 26 0x2223342f44452d0612ba33448a8ab897f2822229894d12d55c23256cac8995849e8912ae47d350c94849488fa1217f12e32c9499b4bc9f0cd21c25e5849aa322e4648cb10e534ab8cd55455c66a0a2da4b498a6e05995a194d891f0f22844c88112e324abafe5549688720a4dc6689349427a274c89252b49b887126254248ab102224828911422e44f95514a5484b84baaa85888a5657963)
(br 100
(k 7 26 0x3028889d1023044c8cd09a92554c54c595491774845253b2ba53c5553d29a2329a88c95550c4ed25434304ab123292a291f048d81434ad8a28f233456d57145574909510ea2d49c83ca4a4649ea229784c8ad21c48c4bd1912f4942d51110e84892a0a10d3344bcad10e29482942145184ae92510e52c2b4512b219ca797f2c65549c8a926a1cccb10d0b52052913d19a196508bd2622b49c9414dcaf)
(br 177
(k 1 0 0x0)
(br 83
(k 7 36 0x28415b33e19c8fa5e544ac94129a48419f1326691f13b4643394d2a297ae25fc519312bc4984d0c621c529291c6568b12562cc828ab09590d262414598b11262043c9292bcb908f8ad12e19ca692926288a7217247cb509142428a21a1124359329a4849294b0af5fc9d9511522952f256569291562043c89d10a424bd1394dc6289f)
(br 57
(k 8 31 0xc509a88d09e15c3c97f27d110c109f06703049f46492aaa21abf82b4b79992928ca460ad19d1f1320ce88959152505672420aaa1a5697f26a2d49289a92d4444c8a125caf0b6a224f4a692125a294c50ad2220e42791f17a5045199a97823226cc12aa4d49e8e327c2d47729a284668bd42406f464529252a2484c9aaa4c4ac94d2824a4af9110ee424cb0a51b125a2a4ad2aa4388689795a23e4357723249484b36155296464a497725d0b06296f59c579412b22ce669232624a4a69252169c80ad1725b4919215550d16d4448fa5e21c9c886ace0bc2257f0cb1e45290955c13d4442757f336294aa93e334658850ee82828a629492aa4d48c882972172ab92d152338a68ae1725e84719a0c5444ad1674e52b0c114a4885685e5112da1b44e8772c24c4569392824b49e93e2f537)
(k 8 36 0x2965bc96ae2a692b2322a4ba8770a955d051114d4415550cb10e26ccd1421964889a88899a4b4ad0ad13b152aaa4a15a4645aa7217a4b49e8a1172484ab85696a19602cd112f4950be154a49652421d4508ab99612a12e6593eb88658bd134524b90954a50d10d1111361b99a27a8f89683c92e53ca4965302284ac9512825348492116a21a668b914a4a492a1612e2e219cad1232e4a58cd3368c84b4c11195742984f09732c5197913212d2f5a52b2286c0856ade12e4e859a96224a083aa42292ab859a8a5344344aa6a294304b502b4974344e951282584a695928a9e825d8729a55d25090aae5c82b4a296d242494bf8bd2ce8699a29a524b391948c434c98c0a462944a8a7a322d42b52928a2e4aca162a48faaa232514a08a5102244a692914542d394bcaf)))))))))))
(br 132
(br 131
(br 81
(br 177
(k 8 26 0x25c4788519a60ca795511a21c495230e22243989f0b32942325a46491e3344694929e48d4714219a3f89493a0b113b2f464887142234334c30ae479450cb27c918478fe13b2844e94911a3245e94d10e52d7f29e4650d094a1a908929452c28883f96a2bea083986192e63c2e8bd0de5042185735e55c4a53f10d5fc4a4a70c252c27ca295511a2f45385ea7e274a087d27a0a52826ac6593eaf94b2869d8c78b6a4a8884347f48c0fa94a9e4641d48890d4846698a12916a55ca88b114e214a08fa484a194d28a1744e891106434e3)
(k 8 27 0x43428452c4b9832b69d8a38c916a60c9b19628a3241925eac22d4a749457c831220aca5e9298a2c25245a8c51224647310d5c414a31486a4a2c55529e12e8889d0a1a1a9086087f276719410971c65746492b13a24a4288f29e9489294516a3143b87f12e1cc719412764848c90d2aa9e89489498a484b890d23243923039891a1a5dd3b31e07f48ca594d57ca183fa7a0c54ad111231dc27aaf895142294a294929a4788713b53c48cbfa4228aa08629c6ab85a92b14a2524f4b890d09d1474352f1215544352b31432cb114530c9f))
(br 159
(k 8 36 0x278b694728a4b84d0ba22cbfa52214a593b28246417315d4705a8ae10c42ac632c4f4c30a70aec982fc4f547126174509570f629c4596a32c8106096aa585299216647830c498952a65154729664c654944f48d16314e145232db9692ba144a596f0671f419c892b2534468b114a654b29490c31665cd2f11931448943126504972224848f9711925e82d47d0c123c489492da504b793d242aa825ca39511125553d24247ca58c910a284a69490ea4e8598930c227aa596f4ac2763243d94f2cc888430ea32c5a8c507525ca18871166683147d27647cb794911e244ae89d29a2c49e89294a30ce3)
(k 7 31 0xa2a4a2fc6298f04fa3e18a1822942e8a71624b85997e21c67859aaa21aa689d9c616a9e8629969284b99a23e4bd11097afe9094312f21a484a1ae223ea08498832f412e4345f8432a256c9e95f1c612e39a4a33ca194f282b1a9624a544a494317e106a2a462463382fc975bc162525231c623c4f8a527a29a8c89d13d47cb19223249492b)))
(br 81
(k 6 18 0xbd296334389351565c44ac668389924a4a1a1a32c29a868b52842945a9752a24844894b2522ac3b8750a2514590a726a2c26690d2162943aafe07f4343388910b25415c4e9455ec1dca115632c9495b1cc9689f)
(br 103
(k 8 29 0x2cc2c89f1221ec4689d20a59c42889182444ab8fe0892cc8991913e2c4570712d444cbf4fc3b8928cd25c2cc5b0948bf0eea388d19a244958c91562cc4e94209f52c888911924aca712305596a3044892e1fc4f89d14a19a598830cd17e4491f19c25e4b8e609710e29c508b315614c3b88925e5294f32c4f4ae96f1264b45592b19a25c204a72522344e89b123414494414a132c29d190cb3044895e0c116624caf1161642a8750fa5aca688311e2146589f13551cb192525244d0d)
(br 143
(k 8 25 0x5991124a284588b528a4b45e823c8b025523444194b3132464c91862aa4897129c3259304948f10a274c996b18264a969f8830ea08752ca98a993f10e18a71916186c392d2de1165393e09d93e22ca288509f494bb96b2ae5fc4088f29a1d53f14a20c8299616b4152b0ee2923045e9810ea1554444f4c1254669250bd14a102389924b4324324cb28429c3ba325780ca6489596a5799517e5d45bd451252f6524bb97528abf87513e244428c525a5c4a3a5e1111110bd254588a512b60464c4716a9e8990ae25e6694d2f652c3a92d14221c659252bc41897a8e24473)
(br 101
(k 5 15 0x4b84a8a2ade52c4b84bafe5788527e314668870ce20caa963)
(br 57
(k 7 24 0x959112de464968b78c92925349a95b0fa2c43aa1a27456ccd14a1924343a94207f3243583705e192338958ea66c8f0aba561c4899752f64d4ad951282534528b525a5257112b27c4344ba9611e4457f11113e48827d0d51c304c50bf13e2843389118a45885)
(br 95
(k 8 19 0x91a1a11e29c46a5625caf0994d43e92d14b51c264c509527c2cd110a5a1a27c319160812524b8af2d428e4b8b519242886a261661161869493e13e4c85a8b218a3f8285294ac4ed351112445848d04f46718aa38609222344a8ca1824944f92b2ac16a4b89113e71807951d250ae2246296f092464559131624297a0b1a4a18cad90b2cc8f05aa565784acc51122563049510a1f45386096a0b521462a4a2844f84c9c6828428c52522849294508289f494888a75749e88d0ab2f4a58af3253f)
(k 7 29 0x19ab7935099102648a125a10c1925bc5994e6185392214c3352313628a3a8b518214e2646188b2a21d4d59972de42c435710c3484d18430a65341455b0cd192264459612925a49084354c5a8b7a4616a1669598217a48860a5aab8958a99593362944e96f252132599232e24d4a28b529c4892d4fc26c494868c2112668a1122b38a5892aa64a43a92d28a5bc1c4c94441dc9f047a1a4f44c92514a2844e85096a33497))))))))
(br 144
(br 87
(br 139
(br 94
(k 6 17 0x59b6a604ab8bf3361828c853ade274949231460732622cd2527a0b358cc6b525d450c9724639e2464ba222b64fd2f18d69450caeb363364f56f054ac6ab8b69654a4ad)
(br 130
(k 5 11 0x52c9289a9722fc5744e8971d43684499a0c68ce28c8d14a50cbe86d4649696d)
(br 92
(k 6 23 0xde1ac1a9292c650c918bf14e126548cf2b424c8f09a0f64e4458cb25e23ca0a6a1fc23c6d1022c424c890438892b49d11125e46879)
(br 148
(k 4 8 0x19648c6094b19250ca0939)
(br 95
(k 5 20 0x18d0f6504ab99b2e24e42c89ca322ae4b48893d3365c49cada15a9a92326217c538cb0f2234a4881)
(br 101
(k 6 23 0x6684dcb32b45495b0a56a4cd9231234fc14ab6ae224a3694926246416656ade2c455d350f21c448d2d1022861c4448c92341a43897927215a338a52922249d)
(k 8 27 0x1110f60648ba1ecbca964bcc089723e4f43b852cc91524bcd28770f26045889312e9b89e94e0a9324b1a7e55c2b5390ad1b5250c920425c9d11112e48d2d0891c44680ea1945153d5f4149b93222b614cc394b126051ac6a0a8a6d5251374bc495a52b414ea296a2044694913525e524a58a48ad0812c69293951450c4fd254f4524a29315f4c90d2a4a5f4a192f102388a49250ad50c46a321854945ad374b403896648c692b4368990651149783a8ae27e9c83893a24abc88111a8899a0b2125224b32726189c85156d27a22c4695714e2624993f2e6324c895b22227a9189ca3256828c919193225d4ad949515631862256f04788b25e1dcd493f2ae1a4cd8971374e45a95a2c43c89911a17c3896f2e222452cc90b50ad4953d292204c1)))))))
(br 103
(k 8 24 0x8688687114a4e42cccd1dc3357f0b34645b4399231264b888a7e1822cd490be28648c4fd0b192524988892726584454f4f42b491a6a12e21aaba4a126224af90d16626c471432461a3232979232ccb19490be25a658ce029a22434570e624cb90ad17228a8c89d92613a668aba1a53865d0b0ad334a485327a29c8c8890e632c8689324a4384393f24a32d050868e24944344499a0770cb0a64384496617714c9312b09e4fa221269d92315512e978b1aa6504ad0971126086590d1828282b52f20a50c4bd7b14e58c2c4cb2d62864ad2d13a4f45a8a92824fca58cd2345149288d4e452a6e055d0b4949c93d13f4d49b89d0f2334444892622e4b313f464538334b34151f)
(br 143
(k 8 24 0xa5192052a9a929124e455c55cb32565c8a7059992444cd0894f49886593f4642ccbb8598a989c8a2b465993f25a92866ade1c49893d26a32d570c9274948535572e44fd1914e568858cd10e29c29d1127249414a2cccd2624645e8bf18229d731dc55c11110b55d255149a93b0e24145c4a5aa64a45c92b13e598a59821852b62ac5ea4a2e46096d1164f453ae615ab793160c2cc5a8c10a92f4828a525a0929661ac5599232ccd2725249896f4dc4148c844a22304334cb30c414e3)
(br 130
(k 2 2 0x548b9)
(br 67
(k 3 4 0x15232c8893d)
(br 177
(k 2 2 0x5b42f519)
(br 151
(k 8 23 0x2de0815bc5ea325e4d589b95356c4646b0cd4fc3f823d4d26e538a9aae05ea963045a95d3022f29d97b2868894d18b4fd2514d2ac4e8e30a74a448c9f8b517a64492a8a2960ad24a9f95754ca28e34d411eb793f4c42463a8ad0fe4c4a693f0c22a40d86b2b615a5393913e5c813a5696d1364accd11e17c6944ac618c134228d5749455c810339432de3049694d2464fd452f44b54909699a389191732e42f52915738d0b1771712ee568aa86dd552b68583aab21fc19cc91792fc2b55355c19ca58c324650d3715715b17e6494e2f2bf8adb362aa1d464b1a1252da2e4ac9310aeb994b3662b2a98c32462fca1a560ae4f8caa5219248cad97722230c4c8649821644dc2e52313728c6195b234a68325572fc4f82cc8f17e4b85f99629a26ebb9312a607355cb914d56c3594306a537555232b40f64ac66a8a524a59a91455349d89596656c96898b2a1664c445aca25ca75bd0d)
(k 4 10 0x4a43893b2da524448b925649430519))))))))
(br 159
(br 75
(br 86
(k 8 33 0x22e668cb2962142c53513749433cb50cb31424cbd13726c609731452fc8c8a2a7653430e55cbd88d25a0995627a91815526a5048f44c30492a6e48c4399e19e5a86b12619a538c517a222494bf18c09282650ccf1964dc889972b655d1354c2ac29d131262fca584617e24a4987b2322c42b95307e5349c88f1361c445d1322c1169e94525a9486691132222e2aa89a5a2ae9d88984654ca08b695b2de4a4989371829c8ab0931414b4539732c654caa99614e9186598a5349d09b246978ad8870e24dc0fca59265bc0bccb2cc26c544aba6e48ca693b06532c978ab2322cc628bd2b64a44308ba262cc9786597e1c458d2929a2f49ca1612623c5390b28c4f856cc79932a645d250a08ca6284386524c494cb1171112ccaa99a28a33426d4114e2c49d1434bc4dc66946196858929455340ca62a528389292d14e2c4e3)
(k 8 30 0x969664c8c120e0bf2d45b5372ee524a293127c44820a5fa0e4684f9c61c6548719462c4948ab08398a4d88f0a293e494478e321427ca51194d438c94a7a03898a294718b127c5a93a27a4d49688d32c2d4cf19a29c8b86289ea6e06714a214c51662a45899a20a2968ba4a18623d4d0c116a6784d8ea4d42d4ab0c511e494bf252216718609172744dc718a523242c559292764d46793e2de42c71a622a62ac4792926297a7219a22688935107314bd))
(br 81
(k 8 31 0x6f4d45e823c15cc9126928b518a11e4e9432b248c3345a9232da2f46285f1864f5354dc45d6f0c50a914e11e324cd2b49d9350f61e545125282a689c94f2b233423d9b5544dca0a5618a08741ccd1fc4d445cc50f252464a5222e4947513924a2c45494b11e4f85050746441caa8bd20441c66a16246968325072fa2d4c296d18211e29c3ea322869292d062a0e4ea0a13e28a538710fa56c9493915a42c9d9352ee464969574bc16a18d0fa30d052a22a4c588298a0fadc86f29e2c49f0ce5bc8b92909f515070c524a9b892a5e14a47824aaf9172e24bcac9292de2144785d2321e49c94541c628ea24a5e88b95a4d4aa92d2e4718ab)
(br 155
(k 1 0 0x0)
(br 69
(br 131
(k 7 25 0x50c2a64f861314a49630c62a69c89c919132be96f0b92a4539310632b414e8889f4f44e5290bf23c58827d532724f4c108113a23ccd15513d18c6697a0b954ccb02d93e2b4a29390b915a534978869282e4a28be28a4387524c136928a720a4f4e3)
(k 8 37 0xb92520a194e544a288d0892468894d276152858672e49e8c519227a948494a59430da5c8b292d1242e4713028b89691332c45cc113529a4f4928931522d4b10852642e5052fc042aaa569310de5fc8586918a2c44686d182295132528f88987526c45ca28fe09295329c499292164443787f13617c919052e43689918232424ccb11a4f44f4c54e432c29cb917a4b4a28c11324a44a4c92044142ee2c97e2c44288b99629444d1f1363044c86f0eab788b88fa2223e9c95315c2b44490507b3249d11308c892aae61cad2225f92d20a2a4648991825588988b9132de1725386052547c5595a15a3a89d1174e48589b1964148f1432ee26c3f8ab13a1d4ab86f11e15c85a5e0da414494b50ea4a4a29231052749e88d25a678b788ba2621ca284329a4ec4e85324641485856a2214e4988f8fa15a4492f0cf26c4c85699623e4bcc50ea204cd10b20a4f8e3))
(k 8 27 0x4e42fd251110852728f96d0bf264c51114b44ac5396a2cab185455748c668ab92544c2fd9707b10a3a8538d399a4791921619a27a415391624b43252545c0cd444a72164b52f1171664b4aa8b5162534a994a11933482866a4a24a4389933c27a9c82b16223c5289d25a5bc649820a7216c383332e38c498a51824bc8c93e17e32461c9f19e6581663e88522e174a993911e33454d2f4943186689f51427c8d062a8a4e8172304c6aa656ca4a96172308a90ca3345f88f1251729c892992274b186328a17242d2b0b329c464a4ade828a789b2aa24c528c92de17c92a7a1925bd2912538d07)))))
(br 81
(br 151
(k 6 17 0x12503c94e22c61d0d05f14ec582c83713a27c7f1b31cc11e9290d304356d197f36e2a4599b32864d84d860aaa10c9c94d19a4b8c98cd5450714f4b4948e314555c29d35)
(br 133
(k 7 27 0x14b24a04e56361c9f25618a3b803eb193e3882f29212b6dc8f18713c2b49cade0ee4acc796f0ce5a97b09c91e21a95aae1311bd2314920a4b8379960b90fa82a2e28252cbd15f272524bb877316296a284f0ce25c7193149421ca792b21abf825c6f1c6494cd41c53c4b8be14b13a5c971246234aa8a299a262868c319232c7192909b0be61c4697f16a3352b1fc4952d)
(br 131
(br 83
(k 8 24 0x154918a9162524989432822145c89ba2e18a94886a8a2d44ad0509d19213a568a591e4ac589173343248b9b725248c9585886e25d8f08f129324a292330c2d45f0ad0668aa26e628b51169e862a9a18a648a287f0fa154658b31724a4478b11865344dc9199252498a1a21aa185ca0a45c19a9b8b920a314ab8c308c11e648beb782e49bac652c58d251290dc828b1b0e10a4d85c96a27a3241bcc527448d750be9c85bd370cd48c4e5052b61e4504c904f5dc18d2b15f52c4ac5f12b4a57f)
(br 139
(k 6 17 0x5bc56820cb1ade479290ad56c5a8bd0438772b4629291069e8abb5e3325bc9bb1e25252cc91574941863249357c272a788608523c4e9291fc23c5f)
(k 8 33 0x15a50c50c26c4b99930a21cc48a5aae2e4a499b31a4c49c94360d4f15965cc994d125246a08a7afe13660d2b14321a30c3789919a286628cb16626c3b88726e48c21abe29e4347f25213921c15a4355b0ea2348c8b514a1e4e99550ae26e25ca092960c82866a72a783355b23c53cc913e2463384fb0e08648daf123262cb92b2ee1722628694513e53c4352926eaf88888f16553d4b0971724149599763c10e26c628cd25257d8f29e25c17a86b1814f55ccc9af37e5657144460d29262272a592528a53455d973565949195f0ce1fc55c9897131266ca896529e52d7f5ec1775fcc538c2565684793652cbb95f12611e9e8b31c61fc2b49d0cd5345c8a50bd28a2952912b5042e45294119a3244491928655c3b87f24632c71a0a20a1fc718be29e5a82b46f27219c7185f3156f)))
(k 6 17 0x13915727650d632465fc23c8908f1122e49494b0b91ecad11118a1f4448810f24a42d6b794f634a18479112864146292958c5fd2515b32c1252f4a08b118632c429050fe5249e88923c388c555c97))))
(br 149
(k 1 0 0x0)
(br 75
(br 165
(br 131
(k 7 21 0x58c314bf1511822c4b329a56c2cc9f0b324c2fc3e88f29a335430cd5f419a415395bc3149d0cd1365e84fa7a13a27c9b8c10e22c66695b27a3150d04393627c830c513e4e4e308b1065388289798a29ccb16317e334978bd24a8b8514bf2de4bc4355112f54c4bccb04325e9b8a79c60de18a598a289e27c554a7a1a23c5a93a18a21656c4189f4345281491e1624e897aa638c26c97a6e608c592514e58c4388312638ca78bf29a69cad9835fcad)
(k 8 28 0x4dcb293529a4a4c69552b4495772721cc3d99317e6788917a315112160b52fc2fd530cb19e494a290b2b42b52918629c33d391352749ba5e04dcb52de664c188f0c65687b2a65045388d11213724a8893b282534a98632aa224cd1622fc5294926267ac60c158c28ab58c52f242c459512b65cc318b5ade23c598b6aae28697867a7212d33d632525685691228a19660a3218d2b4bd04b4ad2324f43058d33cd798f49418a15a92865a5a5c45e879186a297e8b86092518a828304ad0ad42d0d0388b32524344487f4bc18a464869411962252f5bc33d0b1861e45289d28616a418e320a4dc9f))
(k 8 29 0xaa85f96f29e5cc9aa2e5f4558e326e0ce534a989d11e294a487520a26e92a0e2d65f4a99432629e89c99e27a45c8388ba6238c83091a0e2724bd1742c1231652f50725e1625f8c129a1655520a4ec658ab14e86817ab189b20c718c519619c3790b2764bc5f8fa25e33c9883f8cf20c89016a335371376256326a678932de60c539733262cca688d2465dc126286318a516232ccf17a2fc60853d454b4194c5098a5ab7860a7a8b89baaa2624d4a79251564dd2f2a638c1a358c7324626c1196f0f620cb98b30c624ca69930bf2ca9789796b0fa5fc4788312653a1a16333c48d4f42c45c868631c626c3790b1064584d814e918deb785e91e1c6c18b7ad628aac95306f5342b69197e0de858b78bf13a8b85fa4a8395a12d5bd13))
(k 8 29 0xa7049ab6334ab810a5697e608b197a3144e8a509329c294679068b9531774bc32456957272a188b8ad136858aba9e11f13945ccf0a754cb1a0a0929392b4b197e324a488911a2f46685698a4644e93114a5544189b20a3a88b8bf15322e26c53a3e4384bca727c718a1a1a24a50cb29ab2b625e50d5519e09d17a859872de315630a694f0de5fc3f95719e2c454a165bc3888311e27497a722a66689ca7a18221654cb90e269c6687d18a28acc98b2fa5bcaa90d24a8286285f09f14c4790519a2f4abae605f17e858a90e2264329572de1644e8bd29e21c6792619a4e48294e0bf11e2945e8cd06e5bc67aa61cc5c94f14e18c9ca3e17e658539732862fd1703994321a1c42a4b925e07b1cc8f09e5f91f29e2864d88f93e14e418b199618b47c97aa60732fc659262862aa4799a5685049f38d07))))))
(br 156
(br 130
(br 131
(br 78
(k 6 19 0x314b18c11231851d4b92aa1c458c9f062a56c5891a765186508f25c2e5111234f44dc23c8b89f27a4442189b3164ec4ac7f28c9505bd652568ba9615f28c9fa9e276458cf)
(k 8 24 0xcd1630a319a27e334c513f4f53719e2fc3f95745c9d95506cd3f6045856313719e58c4dc8f33428c4ab3a19ac68b1aba19a9d941494334254975144fc29c509ad106524548c118632c6787311e2fd172aa468368c513b5748b29a0c52a223d3d31a334ae97d2f227c45a2209f25c2ba9da7e24a8593730253ca296f11a53553029d812de56d3f2ba0a51fc648cf1065244f85d14e30c4588d23c5353b067aa639845a8a05d3042688529a29c514cb18a2d44fcc928c4fc4fca3335190a303f946409371661345289b94e54c32843abe33d230c51422d4a594d38c11628654caea7e29ab197d0ea2163d86546428e56d3f0c6564c098a2fa54d491534445f5832ca11a28c28d3f18a29c5fade5e429d2512b29a4fd570538ba9b8b187548cb9))
(br 103
(k 7 21 0x4685386097e2cc59c3349744c25d111725342e48d0a72753f11322e9a88b9960a145cce9432464f465a5a15745c92a1612d27a27a60a2e2d4599112a6a585a8cb4dc1828b8b925a4443f95f15622e5f8b32a644c55d371cc9588b89b9964fca8865a1625430555117524928770a14f445cb3117196a7865a3224413a658f64d44d83394e038aca4a8b91964b46689f444af)
(k 8 26 0x2143884b89e98212e4792a0814f43698a5045f53508998a96848d5353429caf123232958244c515e4ac8d1132761442f87b2560aeb795b10e29cb91c62c22650b09d11a27e3f8b50da2a44a8a319a12e2b8730c327e5784c9021462bcc90b31924785090a192514418c54640954dcaf10a2944f53f2ae31525051986b4862859a4a20c398c313a23c4288b14a55cc10959452d4548a114e12a214489325f82045a8b0a46464af0b2194468bf0468710732043d92316612a5a95e194928c31461644e98220c628a510a5ca2e15725a19c334aea322ae9285998a5a4274b907514a458ab90e24a5384b54b1822c85bcaf232918aba7a14e6483048f20c2bcbf45cad94d0fe58ccb16502bd192d22142ca2eb78558c38ab11e8c87b14630c2fd2d0ab54454d650a6a325c89d14b4dc9a8b7a569f88b91960c3148b95555c44c4bab62a2b184f5172ae574538aba4652c9a9192d256ca68ab2aa54d7944425c9f)))
(br 171
(k 8 27 0xcf04b9232b44b45a87f2961c53125e66815abe867a5a234a98ab33433cc119230c730cf22c8f8978a2a6245c9192b0e21365a9513022562b64dc67a5e45d3d0b328a8f95e0b508b9525a4678b311ab28469650aa2625a8912d227abe89d254514ab3344083892d5744294e15f3342b56d53452c97aaa11e2acbf16d25e2b69f95326e33cb90bf12f33c8b94330647ca29534d45bc9a8a9a5e2ac45d231724ac30a91a0e20e51895a6e1554fd1f31411f2d42d4cf22e27abe99a5a4d2955172bca220c29555b51128a2546291f2265848ba162843042b4b54942cca5)
(br 136
(br 102
(k 8 26 0x1074dcc299523229e58c1fd0711752c8595927622e9195b51455953107023d3d41d632b654c89aca09e95b2bc4d8c55bc83a5e0af2b44e9232c64c43888118a9688392b27653c898ab2a62149692f5742f28ba6a13711e51a9a08b98620cb988118a41d4b2468f89793707526a13a1b84916a096409230e61649695e18c2691311e22c4dcab2326789888f83791f25657cad94b2c69b8ab0ab4bc3d85599e156ca8c50c92745bd650a30b52bc814f42bc8b88718a33d1910a0715bcbe88f0eaae84e93718a2ad4d1b513a2569b97f2b64bc8f88b232838979312ca4b55311f4d53f)
(k 8 34 0x9716622e6248599e0c69724a4489351322043a8b313630c3f8cb4b445c25253a5a2522ac42b0e22e9a8b93143149d09a9653825d44a9851025bc64a2e2ad7913b59c4b52b06297e214ae93546442c9f15523c2ca4b4b533c45d314fc0bf29c56a7e2743b94f0b919e9a9172525e498818a4a464899704659ad12a574548ad2fc226629564c44789d22e9ea5e12d45c7313f13f19e554979a34b43b8851369b84089f93a1cc9ba0e1532b65944295f11e8c896a4642c9587326e5b498a9a02b4c545d852b657429d192f24c4aa89f15127e56c2554b1321fcaf84913e6b49795d1522753d10223ca68ab28c1fc1134f49488b4fcc511e4dc39a3e17b22e5ac29c4a9292daa593525e628cf23e4c54509796727696816ab7a7653d190b95e42d5630979232e49d17d5b432c368810b21c4e09712ea615371592c64dc4e9752da9e8554cf4c44dc5a93d2465e45753118650d170ab1724a859a3e514af))
(br 102
(k 8 35 0x4f4ad82cca5116324468b15d425c730a7534c188312d4ec499435bc2bd8511f554439472824949a81ec5aca79432564d4a0865ad24c4a6a9657891514494514ad10e24c648b51662bccf14159c2bca283aa2e51c9284b99e2d4628872ce22c7f0a724a42815e4786510a32d2f10e53ca286796728a44cc18852164949728ea986786791e2bc9684328a1dc438cb0e622cab4640af45cad2de544ad9652aa4f4a692d0fe48c898cb58c4ec8b9312aa324439832b65949e90b23e4946787f1661851429296529a5f4cd91f0a22a4ac94310e42c8ba7e48c95951102275071320b32bcaa94d0ee22ca38872a256ca18a729e4fc1864a8831522844b88d2622c45295d2b2504b288526a554a691e14a96883a4a62c4656105791723ca2a5e48c5588113a51937)
(br 78
(k 1 0 0x0)
(br 154
(k 6 20 0x5c8bc8ad33c6188515d35a5b4be8cb2fc9794d12f2b623d2d4fc45ca30e660cb28398978a32e48ba962b628d450bf29662847a3e8c929)
(br 183
(k 7 25 0x11f46425e2da4b94f23e0b92d5170c12951926228425c8b8ab19e314ad94f10647cc28a92b45b47705c87f4645794e27665867a8e27645c4794158c05c982578c54644f9472aa2aca313248d2d26e41c42c8f97d2da2642a96b28627c5193715a19c9592325ea2929)
(k 8 24 0x9f89f93718223c6192d15e0b12b5594949794d17e59c5394525648c15ab092b33a69ca98918ab0a08ab2fc6d0fe28e8ba7e1612b4ad8a71565789f9025244bca391717e47c4694f21623e52c51d532c25aa5a2da0429ad5b49d8c120e8bac25244a94316754d6504956145ca312325a2c2a38ab5742ca9d85ca26604c50b69952465f4b08872169f91f09fa5a628a32f65048394f554254b392b15e54ca48a52da204d6a8a0c523e42c6792f11e2bcb896d316a5a9a32a594b897d11e47c978929560a54948f95e28ca6a7a8c851c45c8f92b2aa44cb2a7e264919254b49b90712a5153112512527c5792f14e2fc5154b4a412e1fc609612868399d30a284a495526259c538af29a4ac968ae85192315e58428aaea2e4ec23c57832a7e4ed7d2b60da54d652825252511a2c213f45cbf4b42e262a9a25a55a3222ea783289fa325849892b4f428c60a6e33d63))))))))
(br 87
(br 149
(k 7 26 0x19e20a5bc9b9632464f4988ab9462448684d14e284548cd15a65c5289d45c5bd3f05390d2cc2961266793d2745bccd1512f42e4c112548c61a2e0b953c9b093306544858c30e65bca597e2aca9855cb32d69ba220cd23251460855162264368a90c114b27a50451899494ad11a21a828b293a0ea988bba6a182b48a145c334a523c5844456f13a4f4a49452a64d4a08a12464948698311e28ca890b0eea186695d1574dd4d0829824651f)
(br 130
(k 3 4 0x9ba1a2228b91f)
(br 86
(br 143
(k 4 12 0x2351746452c870ee4d4918a914e55c92937)
(br 139
(k 7 24 0x157017ead91eb186b2ae4d42f06b64c23d0b1115c44652f1962624456b0ae182268ab99e29456c9b8cb0e2284c696b0c22169f9972de2a44884d0cb2744449914a33cb306f1162743d85391a5c4668a11194c4304b50512e45c4cb14a519410948a3444378a725e32cb9842ca328a1b46788746419e888a90e6132b79662e2298a566c2f64644782f44446888aae2226090b2822949313f29e56c2695714a58d23)
(br 177
(k 5 25 0x13707728653d1129654c5381709a21a9283f0ce6794d24610e9f9410f642c458a511e38c51919)
(k 8 27 0x5c8a70a18a2a5e4b88d0665cc9293b17223c298a192628a2e4b993b59c23c949469f8888ee08628cb690e2f660ca98a34dc7189e93713b464bb9411cc4f4b089d0e62e49484d26a4ec988a524a918494a290b0b327e67a2211ebb84d14e2e46589797e27eb48858a9a7626e9a93d2e62d49fada222ac9411374c44dd430b948c52aae0b919629cb495926e15b32c918e333e50ca989b2762e43384b94e2869bade17230850d551425146797b0de6689baba97838d2f27654c679430dc4dd3509ba2248ca19312a29285552f14e24c919434a50d09b9235549490d25ea7817a56c71a1a28ca88cf4bc9e96d2865dc989412d621c5f8a527e0468861ece79572a6978cf10e60c2996f0cf24c51a220e64bd4d13729c25c2f08715316608c9493128a29c4992e8c81bd372e628ca892931a38ca095321ab3833c9721a21cc1888a6e56c518e353d4b))))
(k 8 30 0x5a89a8a589718256c398e32ba868489862a4234b504792e42d3f4bc6788693e27e434549292b65348c8cf18216f182598932a6694b18a9246534a188719cb904b91a4c86194e0cf29656cc28a71868683a9829b81341161cc655bca58532323052f13e2e42c8672f658ccb030413d452452f1529e8888cf4c5551350bf2f5170912841235542b648cab8ea9797a1572f49d29a4f4988c114e4dc4c8cb22e1964dc3b95712f0598ca284cb0da4dc32c970cb1542cd35244244590598712b63a97a0915545097e26e55cb909b3050d0b929226c5393d26252c9f917142464cf014d0d1c61728ca5e4f83050d16a32d635c422210b2f44fd192a229d2f15b2a46597b2c633c4caaa9281dc4b9174bcc695714e48c9b96329446428c4b9952ca6744c96b5bc9a93b10e5ec5dc9daae1369194f2c64fcc19511c64c4cd0cb216274948a92965344893714e55c5089922e4951f))))
(br 57
(br 149
(k 1 0 0x0)
(br 165
(k 8 30 0x18224d1713a42caa861ca38cf21a534bba5e276ab9670b3071196294ad0be4942fc8ca8e8b84355b32ec988b94716f5c50b1770c3464ab85fa2221aad985262252c9897a9a1c44e90b5541ec659260ae51c6794d2625dcb390b54c970444678869662a45a89d14a4b8a117230c2989b13223c85a5e4f85f8b318613ca686f2aa264478cb13e438e30a38c345c8319f47c33c444974142ccb58bf19e15cb387b12546443833c97444a689f216b182f483292264388c30be2cc6589328e4d45a90528c16d33c48871166524508c533e6bc5e90d58c588589464bc498c32a642caa887262534ab8e313e47d37051d172824b95720a30c3d94d132444aa89b1723146585a97e22e8588713e47c7f)
(k 8 36 0x3140652c4bf15628c668c54349b8e30e228557044444cad8ab2a22294526a51c65a5e25e4e8acac626c71aae25e918a12620752c64444d8631265550d4dc444658de26e44d7b1131c4a6897a165045295a26a4448325c94851a0a08f2b49290b28e10d2cc5f8a9186274678ac8bf01b17e11c6787605c2b91312642c2b292a8e21a3884d2b42447f16a29482aae02cc6796b316574899672921dc9eaae8692326e4a4408911522345ab1e5bc5286f10e414618a120c20c8b0bf15a20c678a532c5ca2e4648f89f)))
(br 149
(k 6 28 0x2a41c46294d24a58d1123242ca39451c623d3f13a2945e8a399a5dc4fd4f0b627c3b90d15a4dc5bc6292545c8f943)
(br 159
(br 63
(k 6 25 0xa398209111a264549250fa42c9e92920a2acbf44425c558a118a8c85a90e20a4f88894e09b4449d026460922628cf2622a4508b916a495170b9294444cd12f22255445d2521647892a3e28c4a4cb)
(br 130
(k 5 15 0x244bf14e2229b96d2825245598a2e445d4714749452489a3e13e508a3)
(br 143
(k 1 1 0x161)
(br 136
(k 8 28 0x1132b603194e48ca792e1c46085393a07b1451964b97e64425c9d22611325c8f1452f425cc10bd13a62b1a0e24a4a3022d8713a4d422c4f634b91565689f0cd16544c58cb517e14c9189313e2cc5c99e0b298a4f8cb2264d454825d65322464ad15612e5e84b86594d2165fa8a23266825ca727409e5bcb38a713a304919352b4b915b0b32b5630a703da265f8b32a630c25d0b32e14eb193b1565d45ea62113334be8cb0cb2261344d8ea204558552ea2ca9a8b516627c5c99e15a51ae20a922c23c970da0b92a55319a574a689f156314408bd49415aa28a5844c9d91e21c9188d32665cc88490be2a66296724a55c5a8ada8a32c9705e95724624c4d8672ba43972172204b286729c2b4ab2fc28a534ad96f0ea1bc3c8ab1162049a88f1364b93127425c9f146aa81328989b28a4d4928870ae23c60893156234ad1633145e8a313e12e598c32a62e537)
(k 7 26 0x11e494ad2c651c2cccb12512e4384890225e9489781d44097a29c388a125c9a92916a32c51d4d0bd1e415a4b922156468c52fc2b416d1333c11e08f2fc971464a52f50c2fc08f33c9728a15c5e8b909722cad0bf31466a161662d4338872c630c488a718a2949f0671472c64eca690b0f63146192e2da528a3a2e28c12e5f89f11e33c559220c2368a397a60a3248c54937)))))
(br 79
(k 6 24 0x5545694717214c2fccb11e1eca19772ce4145289d2c621c3f815c4c92e11120a4b99626c5c88f0662cc9791f216678a30c54354b0ee10653867)
(br 139
(br 83
(k 7 24 0x1710be5944584ba5e1ec5493111e888ab84ba5e1ec9898611e5e8b916a2944652527a2fc10e51847862ade24c588928c543420d4526a2d49492e11e28d2f08f2949195a15aa38569232622942591316621c9b85b3363365199615a246258a51962cc2f92f226678c796f1968291f)
(k 8 31 0xe228c2f9162943b88f2de12ccd851ac64c4899231862cc6688704352f146284c51522c4264608711964a4bf17a2c6478634b331621ca7823cb355c9480ea5191e1ec5f84dc8f1622b9412164649a96b58c1664796b4bc358a78bf24c42c49971096659230b10de898a52b458c42c15c65aae294ad31621c2f9130fecd8b185f91a314c30ab8932e248cad11e2948999e08f19e5694b26a30c8c89296f16a314cf9464a45294f51c146489254149708f05e92227644cad19e30c8296355c8c88b17247c4387f19c0a591e21a5892312644cad0b22a44c89d0e22ae2f44e817a5689114647a964d485941186b184514b2d4528518fe1466285689e186828162444cf2b4928a520a48c7b18f28419ea58b32f628c6194f32c2f45f25c33c6712522c3786590e47c83))
(k 8 32 0x18218265cab8cb14e14b15a868812825448c9615dc5855b11e4a42b52510d51c2cca38ad2f409b4448c9471d4632d253453d23088aaa2d656a2628a0ca5696a4b91f20a5f99b10658c232163494b794d2864a53725e42c9188c886a5e10e4652520a24620c499964a49ba8e4b810642c974649105481d4c4a6e21c65d710835549486f15623c5dd0b08332cc987b14f4bcad25c29e668bf0aa1d45590513a48856b1a14eb98330a626e498b324688832c5fa962e49487716621cb192320a434858fe44c8f99e28c15a2769789b17a2d4628b318608d24a8688f44c2d94d0e22949725242c2f88720a1bc8c87f26e47c67))))))))))))
(br 131
(br 141
(br 91
(br 45
(k 8 25 0x37a4e5152d27e25a48c4e8b8856a5a5644e82f9372aab193f504d194f31a988aaa4215a9c827e529312de508ad13a8e856830d2d3547114f16a30461ada23cb082889f94216aa69a228a2d46a98a26414348ca6a3a8485a84194a29a8e92d11e21d250b8a6230c2b52716a53453caaa3a4949c88f43407d106a298628c1225285342e9228e85294211a4c88e96a23a3f9a22a44e8309aa23a388a788e8b262861ac204b286554c325a8694711d49505)
(br 57
(k 8 23 0xad09392212320cc3354354850d52944b46110d3444c4990615b4928868d54248989c98a2464a43190924a8e821248c9f57c20c85a5214152d4d123252938a68b6a5a8e88eade2645689295544cb514923a32cb687f34660cbb9732ce2a4b596329651c50496862ada21c6589d29453d250b1a52898a394904f4b4929a515220d8f0c30deb78aca3e828534b515260c318992be494428ad18a0d113c53c3f2de2a456863294438cb11d44c63ccf8a90be194b792730d37)
(k 8 28 0x29e0be4f8a70c663c2844c8c1112194519270948fe8e9231053144fc8d294294284b30c647caf85607f41462ade2a423429c5acd124a4fd1d13c106214b52925c4278a113a29a8e90d42429aa596f2522a43189907f20c93a622522a44c92706e1aa52c288a90c128c8688d20c3184f1a455453d1d44c5045188629650432d2321c1a25a894a3a434828cb0d244d3918619652c6191d1a248c828829231aa52891b021aa5483f8d52142624b4848992463fa824e44e9220a50a54fcd124e57c98a6e13e314848bba3aa38ad)))
(br 83
(k 7 30 0xa1830c3e9aa244849390ad4b43287911e2aa8e9050c26483890a5142b49290548c13a619490c227c848ad2541c423c3899286819ca90de658569460ad3548d10534425a4683e95a588171354419869394311e4744f8d119623458854a0a508648284c31c4689660f2234a50ad22c25a534c921a4144f9391525143689d11a20c8e8851fc294428d113e1aa46841a2651c5683e87f4745b4cb2722a4b5)
(br 79
(k 8 26 0x62a96324a083f9aa28418a398688c528ca50a550c0e41ccc54743248f12319c3d8a589e03e96a18a254849462123789952c3c8a10ce50cb30b518a9c83365298a1f44c8830f20c9294d521c324474c513216650b0218a494af94927221c2d4c90c950c279370d1414324d521431468a161923147114532c284315231922645a895216568338859925885986894a4881f4a518a54820c255390d4308c5073152508ca8a93243c86f0b519c18a428911422743c9932cca88448a117f3143084712c19c0e4c51dc324828c514238842c8512a3545b4c523a0672a47127e1bdab0670c52d450a8618a27e554a6ac218aa897109e2444a87912364c42c6f1256042d48b0a920c6888692d23a0f4a15a4c3)
(k 8 29 0x1aa13c828c52844c85988b0b3474a508b14a4e89327e4dc2f8a28871fc1165290d24a2642f8c332c21c8694d2da1d4a189913a5443887b24e24c244b316c26e48cac9410fa4ec848b3304aa91d0fe4146f09298a254609271324c4849461663384c4a503151d21c2692d0a08fa528a09421411bc399730f61a44793914a48c3c85b20a4a9660de9b8528be09d4249119644c11e5990b14a4dcbf91f27e50cc30c312a3399225a25a24e929212726489124626e8285194a44cb68cb0ca5488296d29a5fc308d511f20a5486f21a28c91852a4e4743b87f12632c831270ce12c4188f22626445849447992518d12b42b46893f24e5146a93713211332d4121a48c5487720a4685a4c91462124688b226588b5))))
(br 147
(br 75
(br 63
(k 8 31 0x13b0c51364a4b527a4b4af8951321829c91308125a928a91390c1474a506296aa081ec43458c7d1269299b2fe17c9c8830da2344088492a4741085d1121364296a21c4346049507365cb30b31e4508a90c623a0693047d0c65245094a648192869824889e89524a12a4d83f08a1363a8610954244e89693124255ca087b24a24acb96a18c94892a7e24acd82b94a1421784387a2125343d93d27e2844e98a48c4c80fc9b2a4284b735412a07e6a8812d4a193b14244c2f8af94a16a9c9290c6212598830e22144c89129c0a218d2d21a0fc4754b10e2344889d12a29c388851321d4d1)
(br 55
(br 160
(k 7 21 0x79102264448a12fe194518a70c54944a4518b724a9e8928b24242b49112d34426c6293d2521648990b2464ec5b9860874946489e923354c10c108d194690c692d26c899512166049086493b11a31459893112568992125a8af8d14e449545)
(br 52
(k 6 23 0x3029c8a310a649132a252c9f93d28a2e22d52d27613a3888d12d2dc9189da3a4a44c84a92210a6883c92d0649369288d12542cc389faf229c1ecb527616e68842a3a1369182f85a94e1c45b8d11f44c86092244cad)
(br 183
(k 7 22 0x12d12353c9b9612da5249f830d2d42cd386293226ea6856a7a12a2a6b89aa29e26c5a5533245649896527e4dcc299527a3024b48495d2ca28448896a7e2ba425312f26149b879222af8c8aa60954b45a9a221a534c509ea6e8e89958c4f513)
(br 167
(k 7 19 0x9f88e82cd65125356274a5a3a6081e9aa2529e92303d29c898954dc4dd450991ec26e6a9222462968e8910919226a91328443426c7914e244bc94d2d254458d3d10d6043151d226648b3860a7a4e49f9ad13a3249888d19b52c5254d30a2ca929231a21925a91d1235152d)
(k 8 28 0x618c9354534b524a2c44f4c12722164eca989924a44c9e95a0891252d44689d29a6484b42e89911a3549885a9926756d112214494c509b1ec35418d251712d44c4c56bca695a2524b5990859313246894d27a4a4315390c966450a1a0873049485f1364b416a1e9863a8182949533548890b27652c8493130a28c448b115a4e46894d0ea26489922af8928c12922d2a897927a8e85a8ce9110ad21a96896a762844fd0b2a62c69b8b096d4e426c6196a44d5f1a20b33241c8b5252164c52542be9e9292763444c9090c930c3259d2e24e44eca109d94b4fc269792521ec909392d430d0d1372444f513336bf85c4910d52b5230538d124545)))))
(br 47
(k 8 24 0x1922d4338711060c12b45b90916a92862a4625432491a1a14a16a569450ea4c43391d4b426e514c51f412a569aa2443546295218215a254329c526e4c5252c44dc990649aa14a26c4295a1f48e85b29c474608670e2264a690d0a5494428750ad314424b10af94a5a8a2a2621a9d8953440ea4385696d0ea5ecc1a6e16e418992724240794d21a61c1b94512a0cc5a819a162445394623a304294d127618218c3a85fcad4ec4c8d10da9289513716e6294d0a51834753d0b525a20c5b94112a84823909354a28568d524419c4d9391222942b462b1e31e6aa860ad495130d542d3f)
(br 74
(k 4 7 0x33a928d50712722d4c51a225a56945)
(br 159
(k 8 33 0x370b895a2761ec4088d29215c319921c43a81f5253544ed7f0969929c8279120225093616a13cb70c944c2be2142897f22652c7d24a9e86a9095343543092209b8c915c5b45a9250ea1f9828e8990a516e3540f064a4a2845b81b11a0d29883491216a1983b0929365fc6308613a3d84d925354358911320f83482d4928810ba1b49e93b58c6a84f29a224338a312616c319bf0ae0fa8491312254ca18a13248e94e2964ec3895329a2149287516258c8989d12268858d3d1a22646a9252965046494d31457c1f89123a1d4628c11aa1782855323a25a9d8672fe44c9e94301f4a94f44c4d525a15292854d251a45887e0b1b3a9289d9aa26e8e90b2d42848e82308618c4e8c50c54e43d8d52dc60c9d94d0c1354b889d89e44c26d0b5042126a94110644c68953244c3068a3a50545)
(k 7 25 0x529294749689b96a5248987113a25a3a90d0628fa2822145283f2625e4d121a26e315230d65eca18b52a644c1f49290d0a12949683731a2dca68b10c11149b2b45ec7b091a1a534968c10c24243a9aa1a253850d1d30c0c126c8712630cc385b21624642ca996d26e5fc7514e2be899812e2534c909b23a4a4539310f65343a9410654b4388a90870f46890625a20c868618f63554511d1374946493d10b4346894303b4b539))))))
(br 97
(k 6 20 0x951924dc21d1d18a508671cc47ca910d20c4c8b114a13a47cb513724cbf89b27e09290d1bc419233249d9291a22c44c9391521e48e94510a53877)
(br 91
(k 7 19 0xa10a5089474d12262a44289d136264b502c946628928628c107e2143c93710629431a3aa58474c148c31429487306504af8992340fe529222463145aa1a14124618ca13545688693d25a4943044c8a92465bc53d3929a5148696a106468418a4b1e8e85bc918a53149492d0b54e52f11d2828f81fcd110a1a28689d0a223e3189924456c0cd1314b2d49190935473)
(br 81
(k 7 16 0x18a23a5293d15a6482948d4b43156f0439929b895030a4a29d0d16225a18aa091f10a2826483ca4a29c4c8438c53442b4950c118a468b11bc4953f03248d0c91fca69211bc2d8832864dc549292d413b0f2648de4f49489910a5152f)
(br 65
(k 5 23 0x13b24a18c4494e16c4989111a59c5087729e2943f87521a2144a99217c6091f)
(br 59
(k 4 14 0xb316c2d55f29c468471264dca586f23e2c4608c5)
(k 8 39 0x568d514e15d0869312764d97928644c9e91d34a29aca96524a0448de5a993126254a186d1021e43493d4fc4887129c54d1f18a1531bc9d92f2cc398a919c3543308e53ca5818c9557c529920e69182d4c913257ca7913142614549450ea2448e8a518a47c6091a0a73245f0ad16648c8f94f2be52c9b89914a2846288d16c14a314ab8731021ec4c9411222d4a115235400fd5f134968a52865a85512a31440936174388530ea1cc3188512612514a62821d2d0ce0c4908610a212ac68932621a4388650aa5743c8c111226c429aa29657c92843a5a4c453c550891a43984a8fa0823a84a92686837b0e0cc2384a8b625a4252316a5986a8711822146294214b434910c50ca654c394d21a5a45a87111227a91a3a14d29c3392d30e48c535092421f4888490ba11ca58910a61d43986310a284498c127403f1f5251021748e94312a5253f05994e4fc3289b10a1f45a8c52a4c90a910e468fe14a29cd1)))))))
(br 159
(br 75
(br 72
(k 5 16 0x12d1861a2828852aa514a093d132424648b112a2a46a913)
(br 133
(k 5 21 0x5695513e324b530e52c319692be264ae89529a4e46194120a4dca4913)
(br 132
(k 7 27 0x7d24250c3147514e20cbe98d33a5355525a2da68961292264b52be3244a9310af94a15f54c1f54b13e1b4a691d1535ccb589912629a9d8afa5a2aa0f96a162308630e20fa4b4b74942da16aafaa66243386313e07c3088f0e24b44695112a50c6294935419292a2616d4953d16d5044f529)
(k 8 28 0x25a12d2949b4ec32d311a21c44b4b718a30c8989893a282a99291414dca684e92d41444c96a7a1474e45293118a24c9e87d2b424c96b129295111a50c1829688910a18c9293d1252866489891a14a688b10cb2dc50d5309b44c494c312d0f44b45b898a6e4e85298a142828a68c1514a8a3a15a1923149b18612d194474c50c54a430d254dc18a9b8b8992b987f28a0c51361d44dcc19862dc5554d14744c58a3a3241fca6a4a2649496a0c530c9d1255041365845396f2aa624a89590fea99432fe284a288d28e28d0548415530c4c47554ca692d2d229aa086331226430d510c350cb68a0ab257c51492a0a2941853b2526a8474484cb1f4a986093632468863155414474a78a54e44754713257c4b4a38c14ec4153d12a50414a649210a523a5a83e95a2c44c4b70b73444eca0a9e2f2c389d9793044b56527a928a98753554b))))
(br 97
(k 6 24 0x509370de5fc3095327a3544c4750a951c8991f23a24442ca50b51e43885aa121944a8548b525a18c3890923e474379132a6184339063045885b)
(br 137
(k 3 4 0x15f13b2d4828c9)
(br 72
(k 5 20 0x414a6875344bc93d2625444d8854744b4d515232c4a867116324588ad)
(k 8 27 0x5484848b2822a46a85691d0f2514848b115212caf90b32c6086296e508538a915f0854243054b11624c908418851126a81b98a0a2264cb1523f825a8e2b43a8848ce18a13e848461aa2a43149290a4b45296f2ba15a658611822dc9b09f18a14e8e83d0c21bc5b8be0c1295392d4424a689cabe17c498c10c5474318753243243e9090e211a6288e942282948d11829d8324688952c25a92109b3145ba0a0c91fc42c468c92945384d9522b44f867162478142848418a74747f12a51c0fa3f99611a338a90ea1965688e98a4dc315050a72126489316c25a2dd1d0ca42c38895252514c096f24223c4d8851824f411e64a4a2a46589089b282534948750ce5bcae8a9192294c5028a5a23c428a92824a49e925192568294d12428281929291e58c658991a22dc294b54e40c94749b20a11d2d43888f28a24d251322a4688b709b2348494e1062b429c7d284a3)))))
(br 81
(br 177
(k 8 21 0x18a2622a4629290fe29ca894301bc974c43f86489292e21c828a10fa504628994ec5b936af86288d31e2445b8c91968e8a39435bc1422dd1d24a4c4494ad0ea314474a51325052f1310c91a23052d2a655c468a120a50cb785aa1a8580fe9d8a712a5052d13e24a9782b5254c4a28469a22dc62a2223a23a9d92920a43485afe25a02894e9793d4744bd7f20a2aa5749f132494a0a421921922949f08e98a20c4e92d11d2349097f13623a484c92d457c870b529c4b4a10408c92864b45289925c4b461125214314a10e62dc0b55545988518a9d85d16e575292224847f12150509)
(k 8 31 0x9d8434a28b529a6348d2a255464a962dc5487f14a96826c12e9d8a70de27d0914b16e988d10e25ccad8a957c10a5a98a0c952c62afe28e56a4a1365082d55f54c212514c391116e534548a54b5430b393e4b4ad8b72624f4928a11511bca1a3a0b70fe92a822764b52904fa4a22c3794d27a29c4395d2aa50c868d112204da7692892a3a4b84ba225044954512d28494a720cb18a528c942c27629a6890d4b44c8cb1929784bd1d2124a44bd2d2829083043e8c5292a59430c22923988d0c114a0be43a7a2dc324a125208f10e9da72272a0884a42086a12344a094d52c3890b1924944a8a596a2a455cc38670de2c45492512a4243f8b532d2d47c27629a4f4929832765fc4da3aa58c50de2849098f2be9b88e855d394949091f41428229466cbba3aa595313142c2d4c928e4bc43482889142254588cb27a444ae92f15226c6494124425a8e87520a54c6489b24242ca0ab20c14746491e29d6f))
(br 130
(k 6 20 0xf461a5a51494892ac611a8e98f0991aa2343d8528c532c6887127c2148e9452aa5fc4da4229c2d4908d52ae3444c89114e1e47f12923c1fd13157226b785292116a264869252dc4b4908de0914e4969664b91f)
(br 75
(br 71
(k 6 25 0x92a760ad0c9294b7943212244c894952c5b88312a22ca28b7a1629c244d112530d2d06aa969088498a13630c5290b28431430d094a40fa4b54f47431513)
(br 165
(br 72
(k 5 13 0xcb25426cad0c24e4989411a22be4f4a094a246bf89f1321822b4d5)
(br 132
(k 7 24 0x4a83244a94923a18cb30b33154319605e58c57132494166a89494ec2d55f064abe5b43187120c4684947f09b314a515f2c43046585298a21c3f8be16648c564c528229abc96f28a5b490afe1235bcbf9632823545a96e21a48d4713b0852d4254870e64b4348a10ba234af8990b32dc2545f03b96a4186291616a5284399616e5893e2be0c54ed9913b714b79512825b46f)
(k 8 28 0x13d3325e4c1a22594a098d26e5c4a48d112d4c54f1712925b56f075484bf83045a8632e21d49b12d2dea8846b3e29ea181925ccb2a9e2d4a9837ad661c2fa4218c9d8a531427aa796b32a1fca895d272bf86288d344a3827a5454f21ca998728e5ac5a96e0c51f49c8a516e22c9f4744c83f89b5342945351d28e3044e448cb52d65344ab2a4ec4ca8a1164849189929a51cbf89f2766a84c46aa5a2765a896a8a5355f1111aa4850b02dd2d19651cc38c13322543e94526ca689e9792a2332918d518a51ca2a763444c9572fe27d0d0a916e54c4a90b04193d2f265c5a8c526e51c2c9454ec29e6a8bc9962c4a98c54c45557f26c27aa7a3a16e42c6293e48525)))
(k 7 25 0x1925b4c5286a786316223453864abe848c32162461fd210ce07f2953915a4dca38928868d512507d2d4c50d232c618324c52943154129a24a38859a7a29a50a122224f5370c34b43148d0c318a8584f521246548529622b434430c9e89d276534439513143890d15a9c93e14a0fe84ade18230c598ad24408b21258c4a8a921c4689d1622d41f8a753d13)))
(k 7 22 0x12f16a1944ca620dcb795712a274688439090f2628c10c50b532c9c8c11421951d0ad2444b43051d21610e9c92f1061d4428991aa4945a94a196314a90b518a4983146091d26c548cb0be2447f09299642cb10a11dc26c8f)))))))
(br 143
(br 95
(br 141
(br 86
(k 8 28 0x4554121a53ca386b41e4c093215e305254548682450d53c495471674fc94a4e5ac454b51354c416108730eaf937162305250ce938a1222234488d52e23242bd5512743414121c86a4e2444788d13e2cd4b1272d50b091132554579512ea2dc9c96f2ae51c1bc5055535416d49c2ba9e5ccd38753062c4989351921416355f0fa1c49f82296e19c2a53b16d2be2c54714707d2513b0c1494aaa1a0fa2ae9290d5ac234418b72d513037a8253c5a95913e5ac479550b54c52d169152234a59512862829a833ad65e419cb5222534a792d21624aa390d14711c8b)
(br 132
(k 7 24 0xaf434659430d51fc478550ca1ec4587114920c4ac41a2a22a6284352b1225989596e4c42448693a1821064ca4a095a923986112b454274832424a451d2541427446962059a4e3144588d2544e992095414a092926252c9394d284224868cb12a49485890925192554869111471848a84f3149f)
(br 97
(k 8 27 0x15221a414478fe11e4e93704ea1a1123150524a20caa8a12dc3c8648a90f220c3b93713e2dd151620a913a398a112a1649b8752d42543f99616a14c4e8a92641cd3b0869321ec598cb10e16e2cc3f8a9314435110e22846489ba0a24e48893a2a09910e41a762d8588a90a91fc478b707f2751308f13c4341f43683711e6289f13a4dc5a81388e10e3f91522c3245543ba4a4b53107f14742c958a90e24449392522a4c42643f89d12a5a95e14224e29e1f49093121a859572825791326a4945b87316a2246284dc92a724b49d0614148a85549c8ee4c84ea220e62552b10d1226484e90618a16e8291527cd5)
(k 8 28 0x2ce51c0991d50d2f21aa4883b8e619c3d8b72521c52701d4af16e50c969470fa19c65a1a4396b04a8b52bd2504ad5f14222cb5a1a9a9370675040e6a38a90ee4dcabaaa2de1221d4aa93f25a5bc4a56753c869250ee4dd05055c2552753c5b9353225ac65a1a22d1109511e1c4458a924a4e4aaa2a1355048a87d3141526290d0f23045a8b120c09153c579aa4dc3397928220c5488b1394943995726a4ad31087125504988b13241421d50507d434388b108b4d49884ea4a162418a39323141ccb515730e5a4bd96f2225449493127e0ea9a93749c07a439922da494b99372f2284b08b5262324245552a420c5489145410e9293515e4dc8aa728989f))))
(br 87
(br 147
(k 7 20 0x455373225f4cd9872de1cc8489109294b262544a795a51cbd82b21a296b08a5a2257d931831936342b54142c18c8aa760a225a33892a6e9c896a5621a18c35421cad13454d7b1711e452d470ad0ce4942b1534a45dd090a390e1fc5587526e898489772562e2af90d44451c96a72ab8a59111424ac9d9391774dd1d)
(k 8 23 0x4dc8490d52c1aa2990e494548454c994f27e4b48693152cad2565dc9a8829312264246711521a2264253f32c44ca590d5ec2424b53f0c1425471374bc16a8a9212a65eca38454b69112a2284a928e2d49b8d520a57d130a9282354af92327e4aca69472a24d49691a2be4ad0d0b521aa5889a620d5234354959151224a8b11421aa4e83396a41492a12ab832d2d097a6e4254b0c3494a792b15221c8290d30e8589c852c8f4548e89d3264bcb595713b43432c8d16a23a3b92d07129e8586aa0a23a9584dd0b11a69ccb92b2ce55c9093d23a4d5311352be61c1389cb268993f08e90e48c89857d570b260cc986f4ac1dd0b1575ac254cb4244344249a89591aaa94113b4149092d0d54c408f2a4959492b28a8b52825ec98895a6a4e4a890b21a4b4ad15120a44c9f9372724d51d19d6f))
(br 147
(br 137
(k 7 30 0x418a914216c2744a81a4c3a4a1c4909292a21f47327e2c45088d0a0a4a9e8c12b4584991574444f5371471d40928e62a54121c9f8c34e41cc9b8ee24413a2825490e648a0ae20e62a4cd8752a62649a8914544945b8d51224442d8992a64e50d1570e6278ab1571254e47f)
(k 8 28 0x16eaf9410ea2a44ad1122a2549297b06492b212af892a5a0fa3250b15224a355410952125a860909156265151414ec7f15f51c56896a3a0b8982166284d516e2644b539336272858731fc3251d10651c5690e29a346434d51622a44a99312b50cc68849921d4c486aa222125a828455ada244b393d2928e8ab91154c20c5491d16aa396108e8c18fe4e8d527e32454a4a0b330455a2a10d3148a8a10a621c4a8c11aa4949908712512286843a2a1223e95a192445210b742c9da9616e9b80f2a9969634608950b6a2ab893d25a2924c49e9220794559b092aa65446912d4348486491119b4543149916ea188496951c50d390891374951d07d2825a828e5a494aa659c870c6a824b49f9293365a488af629a9c8a6ae21fc534911924345aa1625a25a8491d4ac2229d9091cc67))
(k 8 31 0x8aaee44c454672624bc1869fa4257cc584729e13930c6290d0ce4546ad130ea3248e8951fc4556709ea7e4c45690d4b40a193a354609251252645a8a122a25445a7e3f85b94b34a454b995f06e2d91342413944c8a9432a64bca695f34e1d46496713f4c43392b1fc2385b8ae27e8e8a7a5a4259309e24a424a587b2ea5acb0899196154a192f0d24e49b8c351c51ccf8e61224149a93d15a2549b91122a1154fd1d21a14d16a4ac608fe254658d52228484f2261cd6f0c321c11521c4787b25e53cb996b09e19c8995f20a4848591651c4449f8990e61ec6a98659c9590961c09144c44d0938e69cb598729659ca182326e9f8732debd816d4551316d42415a32577122bd8a3b1627ca893515950ca78a689d2dc2a4691134e4b5a7e4dc3b8a3a1a22a438488e64ac455110494b71529f84f2221ccc355c4253b))))
(br 91
(br 87
(br 90
(k 7 20 0x2120572847f27c1ac5f0a114c22a8e8a52242849b92711244c8e8b213e2849b96d2262882c8b623a318434592ac1f46a93622a6086091a26610b1652b0a15bc51d5d05e1ac8a80fa720b2529960cb0563e92903e0f49c8d50d549c2285d0512344f95a15a4e84d89f1124c83e88e90d28e06c109710d229482899224c3)
(k 8 28 0x4f54f32c4892127e23c8a9090a115644ca524e1649c8ad26227442c9e90d27216488931099a0a3e8ad11b44c9191513749c21aa79912da4552d0559212be524949232ae19c8aa262463e93129627c9591b29a4b42924f54f1225743383d22a2a4b0a0a4454107121a849aa20a27c888912722ac988a52124482a850a0a5bc889352da49c9691513a4251d04b48694109f554409aa12d1521b439ae2275052125082e2829424a49093d1524e48890b21249d2b050a5a4248893910e918528792aa48d1d0d54c49a91530c196474a50bca0a16433aae4bc4b53910546c88889a160aa868511551e4a687134432c56882a3a35525))
(br 81
(k 8 22 0x968688998e24b5051055251d21620c23a8a90b1364e5592da5044c925068a3a51c9c92f13a16449d2d2c218a82882a4a1a24f9572d44d48e94227e988509411564cc8287d3544e40fa5bd4b4746a89f22a4150d0a69472d626c2fa0a10a4750d26248849c9120a5548aa3624e50448a221a218219c9f85d16d4b4b52622cc29a6a91250426d3d13a0ab5549e90d0ba274ae94713e6281065a8be1e4428a510e2748892d4741cca389b33e5dcae8870c22141065aa4e9284b48d1c455c1bc7f19f52c6a8672e621c5581c4d12444f41f49925a474558871222948314326c2249290a8285247f2861f4a689b25a51c3141f4b53045589128509)
(br 141
(k 8 30 0x21629a3544385b1554b4832848882d4834349291508314a448b30891425488f0691424c85a8a527445425a5607f44c5291a1424545f4a510e23c4ea1215242467098a5a4cc889090ce1868691524413a9597128e52c5246583d0ee5b41c4429226192526e0fe4186122a0969226188528e2744694a2e213a3fa2607f494a911312b29a635090da21c990c515233a0a16a0368a54149a93920c7f1226cc4e9710de4b4688418b54342d44308e2923c83e8d220a509312222340f411a1c442a0a30c5286d1fca48a493a20aa69310999311cd250b53543446921a8486710b5cc2ae859052229b92f27c2749085a9424dc49d2d1a22268685094a444ad)
(br 147
(k 8 23 0x5a91d272264548a522a252b0933086986212264389423f8911152164e54114721626499a4a21a2d49a8a52ac12b284a6a82474929151252ac9c98a24a1426895a24a474489394dc16a272608e65c4548ab22a2451309b08998a282609712d4a18534b54743452d1132744e50d25614726d0915222a488ce15a4743149d21a88816a4e89111a4f4a691519c44d3f3325448594325652c44d5f09b4b416ca59421254e47f0c5424424999252fe25a5a92b43419c44d4151cd5)
(k 8 28 0x8a89696a21c314919aa4d43150d2be212658849861968e860a6e29a9788a81f1329289295a23a888aa93744c122a49090ce196314a4b2221c5c5371092944d82f8cb47435454a262be55d254144742d5134e40b527c4c88130c3154f0831a44252518232c424d110912c2748f16d1065283450917c212828992343449110527a968a90a52843446284194a5346a88ea0a5582d49f27a4b4ac8a119f14255ca993d2ee3e8a922a9083145a891a4a454ab88a9225046aa122a58b02245292b0fa84a0a29668a1623a9c8308c34c42844e44849c8bda16aa9063065591d44c7f)))))
(br 87
(br 104
(k 7 18 0xfe29a8592d25651c929390a12564e49291b25a1563b9472942ad2710526c5985295a2c44e865a1a24e2166090d22641416411c9f13a1ac4a828d2719c58a4a139494aa892a1a44c8a90526a2c51b0a326c3185192709f4249b9052260e435863136558ab90b07f2044a95f14a6585089b22a3a83e8952b4b50ab1224546085128e2b471)
(br 101
(k 8 26 0x256af90d2722448e95d12a0ab20a46d6723a48484925141454671535bc2d48e8b3a0a484388b7a1a4948595f142c383385aa2a494868b7a0a53c509092be42d2315f2129688285aa36a58899312a22544492327252ca51232364fcc390529e424858a12be5bd7709f10553c999472ee4fc8d90d272266898af8b24c42a467057454284528954244249155c43411ac388aa6a5eccd8a927246c50ace53ca5889aae1425295f132568998828c22124b49892128212a8288928411aaf956105265510ce29660842c6129448496a8e2169288595a4d40e4424569423985688d94227852a3a15a48c89a7224629456a2a4386a8484a08c32d448a2a6244f94716f4e42d57b16d5dc918459524749e833a7e2269988dabe182969250b0a764d4908549864b45251d4144144faa227218696925226858254ab44537)
(br 85
(k 5 25 0x1130ce22ca095d212534969150da2d4548712aa0a14349b91a2543a850a3a2c4989252224144e89f)
(br 88
(k 5 19 0xb523442496a46608a90f222c5187506726c4f89123a2269b87114a27447911)
(br 68
(k 1 1 0x105)
(br 77
(k 7 28 0xd522a23a868a6a5a4a49293907d0a792713c48d132161ac3695a4943b86f08d2423a83b9420a24587f12d22a15c9507d21a1d45909921a9c889a3a22a4f861c7d2ce454a085f2922645089523a8496a22a8884dc8696a4c4a79272722a43891123a2444a96623a4788593a11a82881)
(br 84
(k 3 5 0xa692d27a4ac24505)
(br 96
(k 8 25 0x13249c919212824dc3b8590fa21c6a8710954b44883a848a1a2d421cad2840ad5250b1275642b56d2c253caa94153425a86a7a16a27a8994a07510e96895a1a2445293d2ba8484e5134740564aa4a0ce42c9b8770d25643891b10e4244887512d21a4949e88127619caa9093548e88695a59899a2214a55425a9391b2760c44389526644c5854114a11a4ed232b42545513d1fc3b8919322442345692725a30d0d1664e492a2a2124549c95126a1e4888c32764948991d08d4348f)
(k 8 28 0x21a21a8284549681d49b93f21219c9d2924b50b14a0e617c8d2d49c84ca1a0a313a2943e9090ce23496a164949e9022722b52309d4141cc0f21b4ad2649ca6a10d20a264aa935284870871c42349f10523c29209c8693d284299221492d49e891262a883b8618fa2644e9270de19c4388d0e22447f35421a44caa8a50da1f42c89f1324f442d232822d44b54d0aa1fc849422aa4f49f93314b4dc4c8b50e64ac27d350872cc27d2528e829151464bc338ad11a4a911)))))))))
(br 141
(k 7 31 0x7114d10514a2d46a8a6a2a5dd5726a2b86485d1020ac218370e22642787916a239472221064550d1051b41cca113a4ecc311a08a90d10664986414872e613a2d4a31114c420a52857cd11320ee629212161ac4584c88e146418519921ec6a96a32c15c829662c44344694d2850914b14a21c6588d0c31dc589221a2378659312762c4294b694d28c568d52229b84c45721a4542f94711a2b4438a3054986a7a5a18a4ec67)
(br 153
(k 7 24 0x22a444558cb19222c15acc9151aa5843c8b521a50ca489bab24fc50865a0a4acaf94108729577115132444c30c30cb4145588d21a19c51aae0a5324a099b1a21bc3c8b316248c9689b16a2822549190d25a474a68771364446491a1564594b1862850908721219288884a1a1568e92b53c10909e0dc3e9311324d43c9463244896721c598b1152294508b513630d3b)
(k 8 31 0x15d24a53c3f92d14a2c58752c5a905474bb9672763543150916610910a1c49487925a4e4458d115a1f44c8a561c4890b1521925993f1625dc988192a58629aa8490d51ca3023a43a9653d391431528a90b24209db0ea5a1228e988b132c28c9692121226c1fc918ce53d6f0314b51522b49c89b25e1e450a8e4b4b78b11661fc689231cc0d114644443a2a4d51d3665649d90b2429b81c44446a92527e4acd9843aee6294d28e10e6592d2d610e918a10a32d4234438ce42c1c4b10c524639892966848828b521a21c5987b256264569391aa4454f26eab84e426e53c988790de1c43a94752c849961fc2d48522cb796710e1cc869111aa2ccc30a1a124744dc51d1d314558b126a42c77))))))
(br 95
(br 147
(br 133
(br 151
(k 7 20 0x498a681bc5b4345b4d194509a5244aa9621a8a86713550496856856a82454ce90d0ad4b4b495f49411c868d65785686e2365b83392d1ec64825464a1a264bc95b226454b093525a5045a9251fc29e1122b4af4343895b12a44c3d86726a31539)
(br 87
(k 7 26 0x24c16c87434a081f541272898c31251ac91856a6e0ad3544dc8a9110d664c619692c6a694504c4ad5049ba4a04695a319821415b49113126e9c892947434670d5060a1a2da6a89a21a3c88d0e245421c1c9710b22a4388d51422444a83ca1a1d48a8c095f27251d7d10d48c96859a6e0d6338450fa234ad14d4fc5152946c534c990929e30c1bdbf0d557c2386b28e1dc2b54112e24d2b)
(br 51
(k 8 30 0x171454bf93f2921bc9a815b245150ea2244e9310d23044a9454dc9927258ca38a0a5a4ac584489aa236455092d209726e568630ea534bf87710620454cb197f2925b94528e4b4ad87f0ad28251cce8710ca18cad92d0ee1fc3a8b32744e56912a4ad251922c21f49890948c24aa08c92465841a8470b24548497912a1472b47d44c5040ad4dcad98a17f58c358b328a37ea395d33e0f4bb95b4948719224491892a5a1fca91252c244cbf8aeace4ac5756329a8684c9252c41f4a696a28a5044c48996709c96a9b96e13a5c5470ea2c42dc7d12b44425d2d04b9121bc2c9672c61fc3e9aa25a3884ba1a48c354c90d5244c3)
(k 8 36 0x22a21a18a4b8fa4b4a29352720b6928470ee001c79264ad1120c12dc408b31420b74943c95a1b43a92d0535a72b42b4b71663e95125c498229224384946294b2a25245986d12618c9c93529a4b408a9292d0c25143a8931224392e1dd930991bc4dc968b124a29843a1210e0fa4b9091664a82444c92516614f0c64389312a5692e6a84384192e254598b130c1aa4b89e10e53c50848a1a15292afe16e2b4548631264680da8d9ad08a164969451aa2546187519220c264a90c64fc588b62363881f02b51b2c6629492e2234649472da2c4508950c61bca292d1aa434cc8650e22182b0ee244608b301085909a1e4a28b65744884b98614c5993f0ee5b88d89e2368492b2264e82dc9193524aa78868a12cc3e86a9921c42dcc12121228992b0954544c8b8906504548fe11b025cb70c60e4bf8b64184f0831fc4b52b30c494c10831ec2dc9ca262b4b5))))
(br 137
(br 145
(k 7 28 0x28aab9491454bcb28ad31654c51d9b356262254a2b1a5fc558752f64a50d2425049a89786198a9c80f686a5e9e89087116e8a8455571421ccb29472442b4c90a10489425795733a13d1f5472622ac2bd0d0a7324629aa046a2a4e49116a1866296126a3f8435451924c511)
(br 160
(br 72
(k 5 24 0x2843e98730664cd5132424bf859256694c28952f625ca49791825953d06f51488939)
(br 144
(k 4 10 0x16e2b48713a628bc8411124c8bc9425c45a929)
(k 8 27 0x10907f354524988930fe15a438b4a7a4e41d03e9aaca8a2ae214210e4c87d1531325149594f2c60e89aaba24a9e89c8fe4bc4955f11b424b898a13218a0ea2a02224a3e90612b15f2b464a4a5144a899043a6a508aba724bca895d15724a9e821d251824fc4c8568731aa54454897126b195709596e9e864a8a574264bb93727e55cc2a724bcc5062a8ab885b8b09592b51507d0d524a5695d28a254509351934ac2b44a8c1212b889aa72de86e28a2543e8a1272948c58a116a5782c95624a0b7056b2a33a4a2a6b692b1912da5e4c10fe3542d51b314c58614b49592b5151252ac55d71055a562389e8b227a9489eaba11aa28438525252b4a89bd34a5142a8928da234c591511b2d41a8470834245795d27a355350674bc2b44c9b333a2da298ab0de1646a92f2564249495d0d54f4a29714c42565fd252d25e4ae88d2a25151113525e514a11834e451)))
(br 152
(k 6 25 0x135038a3628e1cc5484c96a4185aafa5841ed6f15e354144ad1251d446cc332a106ae9710d54f4a28b29222c65e4929454bc35456992af88495d44490939)
(br 155
(k 4 8 0x628508c51f49c855d294f49a89a8c546c30d11)
(br 175
(br 151
(k 5 18 0x7d25262cad9533548a93f13a514888b52a221a9a8c50a7324bc925)
(br 141
(k 7 24 0x3f94506098151ca28ad162164b89612ca244a886f06e084b7ea488d1121a4bc8a92a21bc2b49528a9a8928b71f42456f2223983f9860911cc54a2a4fc21c56850ada314b887f15115a4e8b11aa28a4884c9611f42b5110d51c44d51516c51529)
(k 8 33 0x73304a28b112262ca8810e2b43496555ca894551c3a89114e2645597b25254d0d17115a4ad1502353c28e4a42650d25cb8a7a24a2b4ac92928ab08398ac887304a1056aae4944889e21a284d527e18657884850b460d4238d52e21bc5896115e5445240c1494b89652a2a3aae28e9e8ab1865ec2dd290ea3550d12954c19286a8a1aa304590fc25c3147b16c01f9829285925c57a6a2a22bca29092b2574ab8914443146a8ad21a16cdc96528a53c25c508278911122844688728a5b8992fe2bc219510b62b49483d8873554707b4fc25d530c54447d08698229e574378a72b42565b877192234a891512a515571324a42b511115244142399aa2ac2b04f44196e574a88c355c4c8950b254c4ac9a8f62ae3a9711574a49f8d52225147f)))
(k 5 13 0xce868929aa24a4d4c50a130c559092f215a3d88692224a4b8509093045e515))))))
(br 141
(br 148
(k 2 2 0x8a891)
(br 134
(k 8 27 0x268b72748a87507f13b2be534c116252c9504389a6285b8b625a2cc2845389a4aca38b73546b4af0954944245347f07e49433ad218229cad1391225f49d8751263244a8d518248c52c20460ca11664386725e4ec849252561448e88318324c21d2312b12220c648952741ec751fc5883f95f122468244a724a2c43d87509e23450923182568928af8810f624d090629231665b8670ea1f44998617c418a49924bc0fe3787507e30c3b92f254244619093541dc8d1252c47315f15a494bc94b27630c3a8670d51345889311a57b020c32c64e43a8a115e2696a03088d6b4296958fe4e46ed7d10e19c23491134b48a115a4c84c8871261cc1fc5789924417c5aa3a04710e37839a4a5684a99216e418a71110b72742544c95a2126a84c8af95e5a8c48511ec2c4c90494ad2dc5797d16a5385a9254745b0d50992744a8a719c2bc21cad24a2c44a8469224ac2bc3f4b479)
(k 8 24 0x2b42825686e26e60a2a4c4a78275813144552d256494588a916124a6b44e53728a2744895128e4aca787d13409a3ea3a2d44d426454a2a16e8e89325a4c4a48889aa1aa1f45487129ca38989222c465cb530c4742dc912c29f892888859a4a2d49795a5f45248d28e4e42d51d25a274a79312bc50c1252b4308c12fa4c9451021c44189323a24a50ca70c33242349514918648a2a4c4a795128e3c81fc1fc991062ccb72fa1ec498950791322543e93f1061ccb50b18fa8a82c9aa296a1887095a6a3393b147262a69711313245349114d29250d1d04ea8691a120994ac3e9611224eca1)))
(k 7 22 0x3542b4c128630ccc857a7e8a8c52125f44e94f28e0fe52460a3a15a9686a9812522649096128e2d4aea6223a508b0a6a27e2bd3d09915e52ca38750fe224a28a113a354628b529e52498a5e1321820e697a8e1828e99115720c50cb08795942e24ea224549a875111182628978c32124a8318579322d4588c129e10e1f4538f210ecb83e8e622a488a1a52568524304972cc488ab0fe6a8584d507d3041f4ad25e212399490d530cc94344c539))))
(br 159
(br 133
(k 7 23 0x1050b74246a93109d22646c97939142534c511312e45827c98a1253450d1b272524b50589229b85b8a68c505b8a113246cc51454c4488b15b4ad8c25244dd7f12325232d5d09892e968bf93a16a3544b09692e4a84e4628673545b8aca361f56904c9aa5348297f22a61cb48951fcc3098899244ad024d1b26a2468992922a22caf89892e9b96311e4bc4854713761c2d698a5a5dc19c3265ac4992e19cd51522245691509cb569b92f4acaf)
(br 137
(br 87
(k 7 16 0x4144148e8ad5b4495352a2164988608d515a16c485350b5544828abac6aa8588b69524249087163c09c488469aabd850925262cb824ca88ae9b82c28a9631164697b24a13c57535272378378618ad1962c49a92529c478ab57c27424a4c95a234234b50cb57c97)
(k 8 31 0x61424d526e4ac6292515a0d51fc1fcb507f3143a8c91212b455a2a16c2d448cad14e484b083e93241416c5f2622c441422cc50a74950908d2be6586325c16aaf8c50c52dc568d25d48e8af87f16a3152f1092c2a88368ad2424c49289292a15a2dcb50911c44551d0338fa4745098a274a88b146c4c44e8954e42821552c2a09210e256a2a2d4238a113a05c828928d24c4264c51625484b96f4d44940c613a41a7251c9598a12c6487509d08c2dc3509d0652245909922a3e84949716c4e46f04e9472a48b09c96a3d85dc5a9321bc2c9055d422c4c49d58425c931221353148f1620b52dc3a85b0fa508a712a2621f42c88f142524a895f27a6588493918a6a8928a747412a8a8a11622d426a2756d20a454a923a262554629374e451c8b46cc3))
(k 8 22 0x484c5454a094f13d4b44a94724a0c892e20cc50974944947f09d3245789525a28509095142488575091224d4908848d54b45099624a5753b12510516e484c08cb26e524a092530d391090c30fa2445792e8e80fa4b8a78991225ba12286c594727616e338b126e5249e8a115e6082549ca0a0a9255150e222a9a82548aa126a85891a21253c46a9224a8e8548848ce4dc238a696e2348e854b16628a69154ec1524a87d162488259490af5bcab89126e0d42dca794952ca293a2c20c28495528e4dc6a94515e52c54882a6a3149d9428d84b9370af4ecad15515552d310af8c548d2f)))
(br 132
(k 1 0 0x0)
(br 151
(k 8 26 0x13909922616b0e6af94b0c0a26a796731242d0d13714e4ec3a8952b45a85ba8e27294816eb79475b43894514e4a51d14b23aa8811e398af96e898772ce51cb094d132628a913708d474628952ae43444d4507d584a59954542da65c3554544c4e95121631e628a92c252ca494d50434eafa6a8d93d24a13b46d2d0c548422a2d40eaaf91a0e69b91d2924c4508af95a15a23c509311c4cb89d28e89886a5a2bea583aa4a21a2aa89a6a2de4341cd5709126e116569352ae8a8468b52aab384b4735ac4547110d53c55c9aa9626a4551d1674e41329aa8e4a44749a8aa9aaa8a3622a4b45a87f24a4c5211310aaa6e4ac3ba7257494895a4250452d2504caaa8a89b91544c494a394f4344352d42c04319c9928a4d44492d156284a39311620914548d2a4af)
(br 141
(br 137
(k 7 25 0x2d43041325f4c550457a2a2448892104595a2782fa0a11653839a62262308b10568e64551d0ad5444c46287d162454710338b114e2f96e2c6524af8c5116e582c5552a44e8568830ee29cb89472c213241422d1555427549043a2a2c4590734744148a8b60fa278548c223a9888623a4148a9554e431421c6109e29c9c8711522dca1)
(k 8 26 0x12d0a195a1d51d06957c60963131514a894908742c554993464d44a8608508458ad42c3083a88b4c4d50752562b4589212224c9350a7474af0ad2d65258708895ea084145695e2923094316e1ccb514f302262b78184af4d45aa7615e54882ac216e50c5a935182264549612828a8a5873272454c513920a514bc95f22a58c1c8a91054ec185310e650c5b8c54942aa1dcb52923144444c47d14e1dc389051224c86282d8fa5c4a48b316221c538a1122444b715522a96882a3a2d22ae989790fa584a487909a2d4968a112a4949d12d0fa5b49886290b45432462a2229a9a8888e229a2d46114d414d511518a1165488a8ce20a455391554d44e5491351c44145499d1629291d5fcc3))
(k 8 26 0x22a04e4c521c25448d3930ca18af8c3164455110c52529e88a9224c43494d1624d4a5aae2626a92525c12a61a5a22248d3b03e8c329a3549a92525aaba5608a93d2da5649d86913d1f4488cb0c524682889a560c548d1116252c9729a16e929351664c4ad92d55c73045a1616d4ac548ad2722aaae98722250455d29454bd8aaa62544454918b6a7a9094d29622a42d250aaa2651c2994d24a52cab8b7a469a8bd94b4b41554448988d4c49585aa42494485632aeb595e27248d1d))))))
(br 91
(br 147
(br 145
(k 8 31 0x3385598a46cae98910a2bcc195f132849212824a4ad9372c24c49794527a16a10e1428d8b10c6304978af0632d51d0af584c189925220cafa1a16a859571130e62bc3394326246c96a720c52344e9612628884bc8d9a250c969372162cc3e85093a1c42ad651125049892921223a61939222488164ce94311a4b43e91b514849292161428689ca7a6a8a48d123a18286a6a15e2448d9113064a4af8a91322d4419570ce354869132c28a8528a192d2265fc4e93314ea7896a7e0ce978898de2269c81952d4442448890b0ab44c4fca1a2a4b49c8a514e46cd509e94125a2447d2ae18c4e84550d26e4c42a94714a3c91b2724bc4557110e4d42988911a264af16125e4e4578868fa2629089ca5a50c8d96a28646c4bd1527e2bc9b939474ad)
(br 134
(k 6 23 0x6711a2b44b48d9a215f25a5bc5794d07e244318ad0e28d8a72b69585aa720d146c6190613625e96a5225a252d692e136c08a6a3a44c5597f)
(br 133
(k 8 19 0xc528252429e4e53704c96a929314ac454d102949721c41851292be9290618d14956325e1391744e97d25e454a6814257a6e95a6a18aa384d54f52c2269794d0fa61c4bcd125622a5353f2362945785f09785f31457a4a568314a6a561370ee4e9490e29c929135344b889aa8e15e8a94b5a424a2d45289290e2524947d0a130d37354139524535314dc9105c4d14ac4fc68a620fa0bc4b9410d129a9895a1aa2f8688fe15a5282b5391669491524a4bd2d)
(k 8 38 0x9b10e4b84f2525449e96714220c9995a5587f25614f24ab698b30a1cd391395745487d28a2b254caf9354dc4fd151152342f26893129e2344eac246c2b52f0a130c0fe2ac9790927e30c4d88111a1f49ba826a85043e87f28a4bd3d23615a9a8990ad234608891a2494af07351d1329a26e136284978670fa2344d4578812ae4bc3e856a4a51c3f9aa28ea29210970ce1fc97859304106af9861424c819cab0e625e4944c89b1565fc4babe514ab8c3314484ab92f31a9484942acc5504b49a9322584689491422422b4632524c53944c2566296729e5fcb09430fa8481f515534b505582ac830ab2b4ac9251aa4bc3398a5743ea26888454c68b32625042d4834ac4392928e2749794f28a44456a96055a266a84f51325e4ac4c9395045989e9392b46891121250c4194d29648822a5e4b48a71425aa9a2b4888870a118c92a3a22a3052d))))
(br 132
(k 1 0 0x0)
(br 151
(k 8 31 0x48c113344ab0b6274af2160cb2d4990af58c4fc42caf27a524a192550416a4cc478c544d2909493d4e442cb523a16ca194253415a1cc4e81905e5e4a287f0e248d131225345596f29250c4f9390b6af8898d123a4a44556313a545370a09374e42da9e28642d4b0b54c428a44d232da4aca68ab9562145353913a15aa5889ab215e8e93143424a4c4389710c64dc5591d13a304af2669085591529a9683451515a5ac998a724657ca494f26223a0b5284af8c6234a7a1a1aa274ca8632664ac6295f29e434538a215a53c8a93222aa08af86f28e2bc6a9370b52b4b88911a54341fd1523a19d1305a91d11a8994a14144c265154a496a3626e23a15e868632ae3446291b0d54c489a468883550b2562445295f28221a42c4883b5141a23154d47496899156444a3)
(br 81
(k 6 38 0x474408a913225c608914549e8a101944695f29258ca89412b2142d88811228d8b309f3149a93d11d4b4bf95707a1c4428992c250c2995b24a68a0a21c988579aa26c5592913f48447511)
(br 141
(k 8 25 0x15e1f4a39592e2484c094b2de27c9c8c524653ca69251452728585090e1424888a82850b5b48988aa9a61829d4d18244c9192529e8e8419454b43144688314e0e64888510e17116a339122645484f94a25aaf862a7e0d14745b05a8e62746a942122234338a913e2759d19d1a28981dc73079314ce89e0a1096822524a55c44e8d53565784294f0fa1424686057d29650c2158d1224548e9a24e434461a9a29e968a913a14b2bc548613554504f9862bc68a4a828535452e244c968a123a9882f87310a2bc8a8d122630c9a9451822646289d08d27d11)
(k 8 27 0x1a23549e94924a0b52bc5994311a8a8c515a20a8e89a93614216a6894918a304a889d2d213aa295309d4f44684fac223a4f46aa2215ea38428c522a56a6603f1572720f4aa8b30bea2a0a4d427d1d29e3542c8c51061063c95115a50c6094a09eac2594b896729215eab95f2ba14aa1953454415392b22c2998ad13353d3f1394c40ad2d630a9c98a55d330ce2729f9232622669084fc989634e4b5a3a58415f1f42386b1225ac8e92e63d1526a3540fa338912421c44e8414c328413325ca09964749c8a92be284ad0489394cc959152aa2945a8a90d6484b084e4a1136569aa1aa4148e8a15e40e2488ad4c43445091d3046044cc6888913a25c5a94128a9c9512be2c8285631129a9112bd1325a52c2822451529e11220a898aba8a9c9470c35545689aaa628a9288d0c344414a508409aa28a26c88a5a24a56856a2628a9f88d1a22aa51461a2a5789689292d26a2649f929246234af4c50b))))))
(br 130
(k 1 0 0x0)
(br 147
(br 98
(k 1 0 0x0)
(br 83
(br 137
(k 7 27 0x434ad28e5c42b51b09e2445bcd51522362f88da8214c0de318ce6481aa434a494f3242fabe25cb52ae09b19d2f0b88ce9182be5a8951222b45489313625c97911504af0649aa4444d8a90f22343d92329e17c388832ae4385aa52344354851232641925bc469230b62944395a1926a885132284ab94f2be5582d5352722645895d27a5c4648b3a2a2ac4ba6e1a24347f)
(k 8 41 0x1ec08da22204388930663023782b07211c4d92d0378fe3189730c55a1a6a95127e4f4c91112a4254af0f212248ca111526428485011253495a22204509926185928e2449e94126e4bc388af10a2643c8b312e2ac9d11120c53cb0a4a24a5288d09722229e4386709b4bc4947d04ea1a454a78de5688aa4211129a868970be4549f88d25e2ac434ad25a4f4b68af24a8e848c55a1a294d104dcad0e22844a99261ca19252fe4bc02395a454a2881142244873250d1322144188d1524a49f87d23a5184d8c9256144a185d1065349b9252720fea891d0af5044a84114215e68808e68a2a284989410721ec418a9252324a310a484b5056aca4d4928af12a4fc4288d986294b109899244413a1c46a91d2869285a9432765a4b08711225448e94710613c57ca31622144ca1a2bd1b08950420d49061a365086a95621a9693d12334509))
(br 104
(k 8 32 0x5fc8d87f1365744a88110b55c3b9132c22244b8968814e49796a51426a1d51b2261b4b485a92a12d07d2169b9572b65244a8a524cad07d1e497a2a2765b44ba1a2449e840a4612a434a11150c143487084856a6e6744b96a1e44889d29e16a8695b10e4f49c92f1428e82cc9d91d22a5189b0ea15a2cd0d13127657c8e8891bc3c9130ee1ac2cc4b89b2266089510e9282b2439822047107d30c42c499621424c8305391325588a9352564948591b11343511)
(br 85
(k 3 7 0x139354a116a4c4888a3)
(br 142
(k 4 11 0x52134928970e2869152f22744493d)
(br 72
(k 6 25 0xa095a21a55c889392ca9183392a1d4c11522645191b14a2749881d86193144c9d92f25217c3894b0f253446d2d12d43430d3313226c8a9112122464b8ad35444821a4a982598b1)
(br 96
(k 8 30 0x4f424623448c9b0be5349c8ce8689b94125a234a10672729a8355231c415742ca6a5a1b49e855ca79094b4c093d2725350d4ac4245a94a06f26e5a8970f261c3893327a44d1509690b1465350d11b4ac5091122a3e85c46f2921a4ab81b0a64e4d198725e584ca95d2760c6869292421c442c43405f1f53725e8a9212b65a8c18e22464a84d2341f48708d10d42d4f07d44453d3d06306308e4684d2729988698b0932d51310d2841334547d294ad03f0ce0d62164ec7d03993529e4b4a9a164fcad2d43b89690e44c2549914a3062649d88126d25)
(k 7 28 0x5283a96a4f42ae8585aa461e42d52d042ca130c3ea3652c4b4ad2665044e44ac954d452c40a4a0754dc9713105a94220443a2690844d312344ad0927a24615a8993d454d512914a24c4c88127226e509460930932b49592d1364e43f85691a25a4087110e254d54341152b42c93b236514a897129a184408c321226e858a0a8e1aa9c96a26a3549d0ad28c2b50d27a0ad1366aa5a2a42cc9b8e2254670b52c416511))))))))
(k 8 29 0x4ac9a9315549b82b51519b4cc9c8608ce2c457cd11150ea8689ca8e8988aa4a26e8e8b09312aa53ca493752c10d11ab78a723a28a6587d0c15651524a2266a8af8a74cc4cd4f0d14c4a384ea7291833819cb52623543050d28eaa93d08d0ad28e564a09491424e43893128a3551327a56d3709ca2627246c9895d29aaa8d127a5056f1550cb46c4787113a8e92502b537454bb99329e4f49293955c1152d4688c15549297727a51d3f10d2cc2d6344509611b94c4a496a14526e4c4b555c5e5470e253ca0a96b688d8568a126646d232a4434294b52b2624a48b12823448e8a10ee514a393515649454a5a123474568a92ae4dc9eaa248448c44c508ad5e498886aba2629096b1623445994108b4b49288689197f29653c98a7251c4c4515394dca089595515a8a898a7e262908a38a0921515250c14b44c49f2d50b14529e19643455939256475232624d41dd0b24a44c4e84a9a22cd11)))))))))),
(br 113
(k 1 0 0x0)
(br 118
(br 135
(br 106
(br 140
(br 80
(br 87
(k 8 30 0x5913525a54c8992926e5983f09aae61f57505967426a4743295b2524b4b36045558524e296a083da421e44856b11e00ac871ed732664dc5ccc30c62cc4dd0b2a644c4ccd71970be47a7e10e56d7f0871814fc9ba361132144387f3725acc292926a25a5a8991af1f45856d24e5054d14d2b6684ba91d2aa4ccc988dada5a426e51cb3164b59532fe6158f04396d23a4dc3f9662651f08b91a30c3c94d08f21ca908d9664a93b17f0731ec1cd531664b817c3f96663c9d859a365fc21d6b18612e4c89f58c2360d2478e62c69089f16d242898430438b24ccaa96d2a64dc7b07b30c10e308850fe598d087b5d423c908b310a1e4b591b5041ec4a87924e2c44f8430d65ac3194b16354c1e4c31660c61f8b1afe5048d90b664a5)
(br 97
(k 6 26 0x418178a392725224c8f85f282534858bb83d2664a434a565193b20e0951cc5a96620c42813ca926a3c8548b21ac2a45b21c2a53707b08713c2f89315c52811d2d23c1cc9f)
(br 60
(k 5 18 0x10c3986b10623c23c9307f60441c451352249f8a50b22d42e4a90c65048f93b)
(br 71
(k 3 3 0xd227e2241f)
(br 89
(k 7 27 0x1465cc9090b4fc41c4fa5a25a8d84fd1b21c4fd5b08720ea5846c872ce4753308d90e44c8e95b2ce1ed4114b266c782f68d94b14a4392d12a554a988d0d62c4498a58fe59c8e89f04e0dd1f14f25a9485a82241fa7e29458886a385046f054a7e4cc5052528e474ba90e4a44f8a3a0e10e28c8d90711a35d2d0c409e8d9074dc4b49993745c13f10c21d2d2368385b26e35c8b8934ec0c44fc4313f2244a51b0b524c97)
(k 8 28 0x1628d8194970de10e3485a8c225a4187d30a1dc3f81f05889692e49c690c25340c87d10c4fc510a0b024496911a5183326049710e8d93e1068385183b0ae12c35c930ee1c48985b11a1fc3588386930a1c48b86b0b6144468865c8a78770e62244f83d10645c3184f0b135c3f81892e3d820d2d16441c1fd2d27e4a82b69f94128e4949096929a1444a91711725c4692728c3d9520974b4c09412b64ccb48b187b2e43fb1e13f2d42c92d2942820f4a38510692a4468b10315d437817c871061bca3953252144468862553f14a4dc93a3e08346d3b))))))
(br 88
(k 7 27 0x5983385991b2be5dc9f92e2d24e5752aa266268574ec25c7f0d747c46c4ec9723e45ca50f623e3783484b9212142d88f2dc2a44cc972d420c1b43d96e3c85a86b9062c8499322a60f6498550b261c898ee1f42cc2cd1f27c2d44185110a51c8b91d29e58c9388e96651824c7911f264b907d03dae65043b91727625c8f1722be4f8431462d4af)
(br 144
(k 5 17 0x5a8e25988d0fe0931c48f08d92615c3d87f25ca909927c1c4c314611e5784d10a1943b87d)
(br 76
(k 5 21 0xa32ce44cb188f0925a4499390aa46caa8d72e457823caf0f62143b8511724687d2761e441897)
(br 66
(k 1 0 0x0)
(br 160
(k 7 22 0x4ab022521bc5b54d47c4d57133a4ec228a306f1444682d89318649428c28c4dd1b30e494b313730c9508358c254790a516e6b95b04a939604ad89a25c4fc4b8b322653c3995e1668a821c529810de1f84d2d44ecc08891461bc59846cb30b62bc3c8cea2a10e5195347cb92a428c5788d0f63b821c611261ec468479465c4144af5d41445193b1f402db1a5b93547c0d746ca92d6c087f0f625c468c32ea1dc71)
(k 8 29 0x29a9690724e4ac9d97f2d605c5a94b1721f42c89511a1371c412a1c43d8931ae2946109320c9ca7e01a2c8650691265a8510570e24485c95926e5bcc191d0b90931845aa5a234b493919c12a9693e1264b81c53f11219cc314f0389522d4b727225c4f8c31340b316a34813cb30fe499521941a49707113420d692729d88f8a30612d49d88d10d61025423c498e251ca910e0e26185992e1444f9394b42cc671462d8388a30724ac8a9070da1eca693b13e16c2887d11aba84b89346c0b6254a696e3c8388ee0952a4af)))))))
(br 144
(br 156
(k 1 1 0x8d)
(br 88
(k 6 26 0x99097057942564488850ce6953b0de57c8b8b71a4264b51065ac44c770995341c84923626a534a38b327e5e4a293d25623d250995f4a089293d1c447ca9)
(br 158
(k 5 23 0x49a3642c9194b2b62bc2096114a27c9d8752fa2144696624ab48591222645a8d7)
(br 76
(k 5 15 0x19d14f1349a83d83198224e51a4a2ae5a8390d64dc1dc9f0b54ac499421c4298a9)
(k 8 29 0x1849487f2bc9185992e214584931461466189d09f19f5cc9b8ee2a418623c4b91b0fe508af04219c3a89f614165790b31bc048c592bc6926e24ca10de28cb89452825346189f36a47c811852441648e9352465a8b712b20c04394644c772520b23288528423c711592cc3a9821570811664fd2515725c9197908756c5a92708728c94894a3e46ca126e30c898710c324430d2b0ee2dc2f09314c01448d2fe48c5a8a30c2548690c6534a1352b089492511a1d58912245c339270ee29a3046516e208ac83f83d9265986d0b329451892af21d41042c8872e644c5186f2742bd290d6142418850812d41948f0a62263b92b1222dcd708d8a90823049f979284104bf95711e15c4b8af09627c166348af194368259021d442859584388a091726a23c418412f26b854925246214a0a565f45649a96a14c3b89a00f4a14d4a39451a48993f256534a089f16e23c7d)))))
(br 138
(k 6 25 0x10e9294d08f89f96b16ab09725949689323a35c5b5810a96b4368b69223224ad352829c832ae20c68983b8fa0a9504cc9350b2244b68af0ca4ac25a608f220d291252c44b45987d41c152928af61444c71)
(br 88
(k 4 10 0x23e2aa9c8970c626444c7710a24c9d8a1)
(br 76
(k 6 34 0x8f18210e49cb59070ee1ac479132aa27c3f87326e214a10a1164255b103d24c3053d0b91b428c914a4408970b922410e244498532264f4479371121b52935c2848311a1e41f52514a2a45a871)
(br 56
(k 4 9 0x548a50fa14c428890ee1fc20cb3)
(br 64
(k 6 31 0x910a791d2e4b89410b923a5343196b29654caaaf223ab094510a4ec2a4af08a1723c92b13a9c89302692d4e4838a50ca478d712d1225a9852da30c4b883139069112274b34943e8a1)
(br 90
(k 1 1 0x141)
(br 148
(br 65
(k 6 18 0xae63c28c9d8b3304318aa84527c1a4770fe50825ca124c2a43f92207d2cd3d135152478119ae2941f44b4a92dc12547c4f4c38a127e1b448b02584a90522563c88faaa4b43b8850faa0865)
(br 160
(k 7 23 0x2457504146c518c12e44b9332464fc2a525276126598ab9ae23e35c5194f0ee4cc4f90e21411b2a4b308730442859ac247c3049f0951e4a106094223627c2cca113d28c3b9790aa304b90f22152d07d12a12a5486d089a9e3c91f0c624c9e8852bc284a50a11252c219c4389f27a5488f30c28c9da5613f29654cada3e11e3c95513f4ec254310fa14a3b88f95e214b7)
(br 50
(k 7 28 0x488c120e1463042ba534a124644c9d9070914dd2d09119c2447516eb082b619cb49374fcc89552561dc48d1b18241cb92761725bada08726e2542c997284af0c11b413f5c4b91f42cc8911e25ccc836a4a2145289298612d1223785924a704478c30fa4ec428a515e6653d)
(br 80
(k 7 28 0x8707a35c938570fe0744fa9e2c283859aea2d6aa91f043a7e23d2b2e441c1353f30c08716ca68930fe2549f27e35c2282f0fa3c8838a31dc448618794944284987927427c5987729e10d3710725c09d28c8992320e9a86b26e27c27c4e91213a5484d01193e30c8f0fe33e4dc9709f05e5984890a6084e82690e4dc104c323e5ac1f49f0871dc4295e20e29e24c3f9790865d4b307b2746193f0b349410e3d95e0f641c9707b1dc4948910a8e8a5)
(k 8 31 0x1520c12461a43d8871e40873051f554b927e2941bcd709530c644b304f49b94f584a681d06a1e46f2f2554244b712730c2544d3320c29a8598b206f2449f0ee0f2608a513a9681225c8891bc930953223e93b10a1725789704d5791260843092327a144a58d71465c8c31660ba35c5989e8890ee52c6112e10c24d3f0771645289d5843047d24a12e9d8850b92bd690c127e1344dd071ae30c55cb30838b330252c959725b45187d0ee2d89d14a25c1e4af04a9225b46193f14a1f4578b24ec1e48924a21571)))))
(k 7 27 0xaf045c9393b3048d4e4398650b25c8a33322144986113a2944b95d4b416c3c91235c4a8bca3a069cb947c2c8d71551e49d96d13a30c4ba724884490608908987713e0a41088f0724491a54c2892325611452a4a534329552762e4a1))))))))))
(br 131
(br 132
(br 80
(k 8 25 0x1591530b123a5842f062ac25552919749c4b56328cb58b1a2615c1ec6b1131462d85c92752c2a65192920c4a4632de2aa53cb796146c27caa8a98b91fc478972c665cad8a925a5bcb093f4ac9d84d495a9265c26a939610ca23ca592b5bca391923a4a4114b910a2a45a8528e64d8438b905548111a21ca796926a2c4a4a762e44f9594744b47b2de52c2e51917a07b54d2915328c234a99820861ad1b2cc13c629630510b1b5696ac20388de51c94a761ec47a3a59c4ed4918328e4fc9599744c4ac28e47a524742d9275bc1cd1915328cc3)
(k 8 23 0x4082a46b26a564c189913b4ac4d8b092a1665e89da9a4e53d0a99125bd4928e10a1525a43c8651362145891b0a262cad9b130a5553b47416123c954b4938b08b095223a4e44fca38b7a6a4789527aa98a397a49c4d42dd9727e2149e97327228c4c96f46c09746cad8c34ec5e8a28c86092d2745544ec89152644b88790ca94851cc114a4ec224b50a391d214b70b19822352d0f228e4eca909911b55c9d96216a2a44f986628439352ea2549d88d0e606f25423ca328e408534b312d27c4e8611461c45b0f21461dc5991d2c41024a8ca2d4b9))
(br 140
(br 80
(k 7 21 0x14a276598bd2c69683faa61661892713b12e23c4fa6e14a26e5345487f4b44fa8e28e3c84783caa62b94b0399668d859ade56c46ca4827a7654c3f9812d430c5184f8a323cb112d12d56c9d84fa8e54c8d83f91e1e42d49b07f2c42b97214f28cad9131362d45bd1b2c649c3992d23a2264f85990a0e29d88d91a17a2b8a49623066184f89f966344928c34dc43)
(k 8 25 0x2c8488e223cb309714a27c3c8a32c41ccb513b1f42929d8a319430c548589462dcbd1371222725893611d54c8db022c2948348c20b723c5887325216c4d02791e25c2d82f0fe28c5a8bd2640d29d8390ae26c4f87b05485b4b42196e276618bd0ca1e44492a1364dc5b8731065d45a89125a2547709d91e2f426c910b2124614652ba1cc9498125a2548504c85491e2943288d94911a0e28e94b10a4b82d92a5b8898ee0ce8d64b49c89128e152bca761869485ba924dca596709e4184b4b72364f8a48ce12a4e4a38770714b49b8862b652c8d9295bc2c654c970ce5e81bc428431f44a4bd28c54c7f06311b0fe9d8bd2c4d111308614927c1f46f1cc9d837966091254a90b32d42d47101852d56ca585b28c4ecb107726c28ca68891524ec438b313616ca38652f4b9))
(br 148
(br 104
(k 8 22 0xb9854c7707720c4487d09593e509822b254ca487363c2aa4949f1424e545060a5a5248f1555b46b4a9854c9f30431aae2a65b8548918a98ee2848d98215252b1225a3366090a2a63d82a63f89c89a11ca314a48c2849d2360fe478570a30fe4dc9586713a48c8d92e4b4bd12d02a45b30656ca393e0fe2287d05e204c113a1ec5ea2625a4e45ba3a22654cc1a7610613b2d6608a90f62785f0a919c4a8a504e97907a4748f54c19c5093e14a398b988f28c12a9d96e18228c214b706519d2b0418b619d1330c03eab65191b2261fc6f27616cb9)
(br 96
(k 8 26 0x2ae0fe244428831120cc478690695bcad947089204bd302292b082849b2943a83b9720fa4c81bc2cc7f4b4a986b13620c928772aa15220c9a93716148c4d8b32b25084dd2d2141dc2247924e1ac928852aa33844d4926e4ac9295307619c3b88995220c5189ab0656c9727c22416c8da4a5b8a796f26e4fcb49391574d4284bca8a13e9383b8fa20ab684f92d554112a489a9421b4554a90b92042856b16e294690898b3284bd0509572e45295517aad8a2a36c483485993e4d45284daaa4953d0a496f0a151d530bd2de0d637a46292284890791421bd570a10ce8984389f16c5852d06f25a9e98606b27ca984c94218c5991309aa5a204598630664b8b709f214b687931406f30c2687716e5b43e8690862787f0ce0b3284651271535149ea9227a8d8b90439861fc5c8b63153b)
(k 8 25 0x44c598338518899664fcad87d1bc8d8b88f23144785186f1dc812760695840c2969132764dc229531662750509f1e418495175514b482e89d5e42e227c4ca923e8c52841423f8508ee21c6293d2da4ec204451611a43c8a207f10e508770bd1e4584508b34b49d89ca7a264910489361dc5084710e5cc3486508f16c3c93f15c314cd840aae2c24ed2d04aa5a3d94927a8e8a990523a1e416c9f29a1a4a48410a25b83385984b8d22845189b17a9684daa6123284c309b154284598c34fc0c315c8d87f1ec398671321f45993a1863c88a8c512a4144894d161136534ce8952849585ea260de2d89d2362ccb90b90672cd3b0585552444496e54885)))
(k 8 22 0x64c8989a93754c54c7307352cad96309b96e1cc25abca8a54c92967414548a38ad9469193b15303b4ed1d06087923c3487b17a2765885090e2a421c5b0a927ca982da6e0bc4ad6f0862dc48c9a997276398a39466189192b12d4d44d5470ee49c3a854d354549d856c9f474b90a48bd2ca49c968712b22e49d98228e2e4aa85c98a2b2b289da92828b292224a1729392d29a28e6aca4a762764891b5e43041dd3512255496a2a0b92b28295516113b5cca49554b55b03ba6a1825b8aca5a49c8d92317a25c618852aab7848d254f45b45852d25454c30535246314a791b2b649ca693b2c4276488712ce11e3485113b2cc585232364f49f8b147449ca589693e0f2a38a91060b928d2b23623a918969860b94b53b061a5a28e5197a2a64b51534539))))
(br 141
(br 132
(br 140
(k 8 22 0x2a48f14d254ce89db1e2265785893224c5189f0a09128f838b021125c4a50a50b71c4610448992dc4f97d2ea574c39672da28c6bac229a53c52a420da224b093517a1c4b912115e604c789f23e294c98a917253c9d94226a17a5288f17264d2b0954cc5cc998aa828cd75344a96747c505811794ec47c5a89992a1e4b697327a5c45793513b5e44ec8f96223e22847a4229e5e96e2a62550b0b10e2162509262822542547b0aa2ce3288d1672c46b8751412d4b94fc5dc2944cc295852dc5a8674ec3296d30e12e49833ace23e508a68a135c21c7b08714635c5495e13d2245b8b12f44d41acb71ae1d4588b52e4b3)
(br 158
(br 96
(k 6 18 0x9f0a08af5945b9660e2518d7a6a144ca8990975542c4a908f1d42aa55c9db0a6288b91a17b1f4097195652265989913e654429021350ccb188715e194629852e428ca5)
(br 89
(k 7 24 0x24220cb38d747c5185491a2f43d8950c512a2e44f9262bc27c4983d92a28cd79a114a4d4468c515ea084f88b9122548502d96227c9488727e2f417a42b261f43a83d2aa234548448d21645785891e1124089525c504b508909547c4f89303d23c5c8a091a12e408a315e252428b28c5194224b55845042149a89313e18a328a50ea21cb19a709714a909172242f462afa5545045496a242215790b52765c9590c562585)
(k 8 26 0x1f40b75349711a29a5789922454858aaa0af224651262421125888d15e51825c3d865126478e20ca28cb098a64442c9a82044b91259cc49591265e4519391611d42546d10b16458471089194aaa9a644b514115e45c4c98f2ea14d242474948c50c2584892ba2048b8bd14d2bc3d94111e644468469526bb421522bc28cc529455c9f010ecd8a26b9672aa23c1d8a308945cac89c9520952047d14d18432835ca322658823c8929447c4a8e228228c9d91f31412e4fcc51060f49308f1325349f5dc1468f89f26a2c45e93b15e64cc888d2e42d46285a8bd152a08314892545c85c93e1122826294a1122e4af17564585)))
(k 8 21 0xb30f627c3b8599261e44b88115e2c24ec35c9988f96625c4f92913b53d41024cbb90eb295d162958aaaf245c06a958af27e2cca6a6a2ca4ed21129474a10b111a5044fca113f1295045e846a72a784988f0e23c84ec30529554bca262964fcb391717a55ccb91d1134ec9987b6545348904aa7647451b0a2e69a814147ca35348e9172ae4ec9a9132d44a49a89f4acb902268fa82474908b117a24c194b325645c279425282c53518315f11a50a8259c4ac7722e2942949f15363cab8c08b19335044ad530ea6544c93f16f5cc85917242608a08bc92126a9fa5209309f2849744c55ca0a762da276b9a722ca0b726616eb288753d3b21645c9a9660af90e23c4f9615048997302dcb5b061dc2b86736623c4fa82959532ce13e9c9331952cc2dc33a760a34a4d747c276429572c65cc51933474c5)))
(br 140
(br 89
(k 7 22 0x1844a8711410c25b85aa425c44b85b922152294890b727c20c468f614a57821d7127e54c9684729a26a2241095525a518b996a14a9b92913e0dc4b86b2846044486f0ea184b89210ca5d49aa762f413e1946b85b26e3092921412a494a90ea478ae89b8671721144fa6a23c47c5511f1423283294a17a9296216726e4797713e2f4218b5122284278b110a25c93)
(br 159
(k 8 21 0x17a01a48708a6ba3e129134bd28c28cb12760e62f4af96707321c5887b0c662c8995e2ce21cc98852264ec4b8ce0a6b2e564bb9532bc8f8ae16254c4184b9422d48f8d626620c2186b4dc28c5e95342c1320e6688671124e46929a2665e93d0d712a4f4bb95e2eea9812e54c33939266358af4edab06b2c42c4630bb8e61f420ca90832d4588b68ce5ac4a86316d4cd1f0d113308a6b94f28c4ec4288917a2184a8bd42cb705a94217a958af0e215c588831224dc930b708a2445087b16235c9587511a44c28c650b72545cd3715319c28c430af14c6046b0af1424982824384312a1d43386b2668f87929e44ca988d26e5c49d8912d4b9)
(br 166
(k 7 21 0x3585b84b90a1624c88f35c2c4610b115219421a3e11e44caf08915e5182724196e4a80ec770922f4a08358ca2942b84f451a3e4b4a90c25a85789524c11e5b88731e5044b8b515e2249f0519621ac4f86130e75c57d1f13b54c4d5250d74a41ae8fa5627625c872ce0612bd370771ae47d2d08f2a442c9697a07b0b525ca324ca107b11e1ac1b49510e26e498a09121d41b4284992d4b9)
(k 8 31 0x970135410b22a44c93b2ce4d44892e23c8f857112254bd10e2762444389511e11e2760d6069254a58a50b22a4830666881a2418ae4883485b10a2f4432e6bb92e3563786314128c28210cbc98f0c621c908712661ac971ec3450b0970694eca58bd0ee1844a91f26404d4ec528a990a1063689110e1a23d9730b6bb86326642c3087723e2647904caee1949c92526a4484b9132c4b7025a4c92e4ec308432822765885723ebb81c4830e64843b8b114610c9986326a5b96a24c21c9f0c0a6a0c691325c9a97931ebb90b242a092d0d615c4791f26e27c99993276508a788f2821122a65083193323c18c7b13d264a512628c898b12bc948b9))))
(br 144
(br 104
(k 7 24 0x1ec58c5094a359372bcb788318a1424f8a308629e858518de27648c5192b24a4e448caf2c428c12e3595e42d3f08994227c60a3e14645c8d025c8515960c5489f0e63586708510c1f85b0c26ac564a587b25653cabade18c51442a7e0e6528898ee0865190b113073224af1292161824fd3b5cc1122947347cb7)
(br 98
(k 8 25 0x25c5893723a245892764a4269b92f22f213e13d5e497246534398a303b6244fc670fa4484d16f4e5410511242245188111e1cc770890b147c8d0a34b42c45905191a18c4b5910ce11a4b9131021cc9193f26407e5894a1791325cca789f2564291f0a34e48b89ca4615c4096a02f9124b89f0ee2d49317923e2464c92d2764dc898a6a564a414660893102c284994a50811487252474ab87529e1422d49f26e45c4c89708302f28d2d05890b23a4a4438752da29eb092511e47c2994645c5a86b26e20c9308f94625ca509f44c135230a32cc12e598934eca9)
(k 8 30 0x113594919372e24741a9853224a4a0b1211f4fc5c53714d4ec9192912944ca10aa08916608cd493b12e44c5788fa52508554d41421544896d4d57906248347c4786f0b62bc4b93b142674ac9790ba304a90b71823a8224b194d29e594c10c12ca548fa057929102508a30572c443867126b08b30b3504584d716e1821c858afa182348530b11f42c92d13d0c15143e93b25a504ca93730a3288d2145f53918914228c6a4a92721522dd6d2b25a84688993523e1125892311e11e608b7584bc8a926425c4f49c93532a1845a9662942c8770e627447c3e94635c284990a52a4710b1142594bc9412b29584385198265c5880acb19665b81f8510c6ab8598a696e53c9ba5a1124b8518ee11e11e4b95e15e4b5170650a92dcd708f2645cc1945299714562453457224a792d1321669b857a7e14609a859524ac2243b89713e152599132561a42cd59504a109913e2bc9c84386712e2bcb324d25)))
(br 148
(k 8 24 0x8114223ca79250a32a62f4ca82857929e2dc8f86d095584b90a120c2ea126a09592e5550a325c2c2548814f428a5c8a127a5d489534b885c9220fa2cc5e828d552e49da461720f6ba8b71122443c93229e58447c6f0792dc5044ad8133a2824a95d296584ca9524d49e97d1329f8850951665284b89694629448841a4615c224690ca1dc3c84ba264ec24cb323a2145b98a22e28c0d65796713a4b84b9ae5e46287713f2e44f8b73440b647c5e99b21c26650850b1225c53d7d0a12f4a312d17aa086358726a52c8fa8a15c1e44f4972bc1665097354c4b499a264ec15c47caf16628c9faae29e266578c51722be59b2e24620ca993330e65c9a83333e4ec6f0c52b22bc9d92d2fa1464cc4ec833441a2c1a7a01144d530c513e3c847c792e4b70a294f27a15c53c9f21ca595933665c53c9727654cab91302324a4f4a591f0a621c4f8a32bc7707b45cc1)
(br 79
(k 6 15 0x14f057899a5a24a4b90e24a25a4187e2ee8984b4c509a1bc578b928cc10b73442c6968a11a253d23054ada564a6932474344608ea29a264b10d10f2474a5)
(br 73
(k 3 3 0x14623e9694d)
(br 156
(k 7 24 0x64c6888b9612be2f4608972824d52d31a4cc08a928d10af35cb396f1729185989ea468e817c3c9672aa634bc8572669288f13a48c4c8911622a48e96f6841ad3f10b10a1dc4192b18a62c9b9772fa25a3596f28ab284b8c11669d8b7a9a059ab2514c10b3abe4dc958735dc999931ae2549d94d0c12e51f)
(k 8 30 0x15e4cc9b8790f65e49193f061c9596f122c193314a5542186b0f24385192e23e534b30c60a34b48f8af65c564549a229a60c25d132aa4fc8faae1522b9373042be2a4249790f610c2b85491221457c79344628870a9244d78b31621669f94d2dc11e18c5998225a628953725545a8852ea5753d0511821e457c2bc23d793046b8609461dc169653025d4c6885086928a79662d46a4b15c45e454a3a18216e8e8a516a1525892326e4cc8f94d10e2ccaca762b260c3152d16a48c8e9714d427a534a926e2c4449256241422a42a92327a2d44aa5a5c85982252526e1f4aa93f2462bcd10614c15645c93f29a2a51f2164ccbd))))))))
(br 96
(br 146
(br 148
(br 97
(k 7 22 0x52c1ac1e45186b1fd572be27c219bf3062268f94f08e4cc23c2143e942a382f0579422d83f832a0a5981e98328e28ea588f10a204b587909b27c14699ab22ce3393d256438224bd09d294598a123e418ca97b08662ca58c1a9e51c8aa6e0ca0f2a491f15e20cb7)
(k 8 22 0xa794b2562ea898585230ee28e20d4f0a59465ed9707f4ac5ac4ba261475149f9712565b8a5a924dc5e42dd1355d410afa2651cb68918f24f448c17a9e52c284a326e578a5ab212e07651a6616e4dc598bdaae26ac984e8860fa9f837a2a52c16c1bc675142249f9372964b82a48920c2bcc989b9664555907b14a2bcc3814c8915c3b9bf1fc26c284b3226a381fd4528e9c85ec44b1e5fc4799d29a314b09451669988996927e52c99833a8a0ce5e8a3b261bcbf8a3b0e918ac9491425b42286f16725c19d2328c4dc2b8a3a92a7aa632e51c52d8d22a4e462d1f10e1522a6b98a30eea28a49734ac1a4a38ac8ee47d8111f106b684389b29e99850830966294688a328215c3c95e15251c5089748c4cc851372ae26c1c87908a112578a913a5044088518ad884b84b9522a6a38b744c2cc11e3c8b344c9c8a92965645185992e136378448b311334495949152a28c519c9f))
(br 155
(k 7 23 0x20c5baa616cab88730627c5785a4709592ae58d411625144b89f23c60c42d6b23e384b19862744c810c619369c88f90b0f623c54cb705e26ca384f11f10c4b96334423d7312d152628859412ae70c2197328a58cb305e50b23e9c8c513f2cc50a96186284a29570a61aca392d15e3444791716615ea0a422c6284b990b10b26c6194b4ac0af4546291f4e533)
(br 162
(k 8 28 0x3683797a2043b9572242be8f95504b9125e87715e20c34a7206d102a08772aa535610811e4208229550f22c8a693913e21c8b8ae15e248a504528454c958872c64cc8b82cd172b25358123c1e5731854b4564256ac84923e204b48b4a4644c2b8b39472aab19715048b9a2166344c5023c8903726c9585289698a4385b8875842f45715f4e468a826542ae479c1322554528d114216571141564289172a4226112428355048b90b29609422859199314acaf22ee186af9132e652c9c9792d6564999531232a6564b88fea484b868a2e44ca987719151c8587d29a4e83388f8770b2ac8d117f34e508811524b45352b0a15e4214c515723c2a5130a15252102dc890de14499879272644aaab2504468490d26e4518850595e45488118a524e1)
(br 169
(k 8 26 0x315630ab8ae0b63591e08960d6737e2ce8598712d12d15d471692262bd8f0478ce8f82a48915e11e4d8c51a23c863433a26226c190b19451cbb8651dc51cb70a953c534e15042c61bf1fc285472f24797a22635995141384a7870a9a1a299a9208323c628a129e28c4d4b7264454689792665944489929a93842d4f08f414288b70ce2cc70a72047897345490970ce918a10fa144c190b29a4149d1690ee52c999271361e4ba84d0b2314508d133a594ab97122a6644c89d5b455c414519832aaa38478ee284598b734e5c45052b27a25ca592729e20a998a0a6a13aca8a3844a8253d490a22c6454bc8491424c8a09c242d59)
(k 8 22 0xca408b6834966414b392d4e41a56302c9364cd591595544b4a11350814e4a4967246504aaad21412921ace08772aa4096d24256428d1f16e284d109096728219c8f9462ccb48b10ae13a4f8af1244e489af2292224990a69422240a94114a1b4268af1325483396b2ae6284d88938418610ea093514144d492d6604828991471ecc189faae226cc8519473841c24488325a2842c8995e43856d0a4a4655c2c97313229a9096b5a428291a7256416e4b95f29a48c4385b09760c4f87717728d2b057a72284b492d29a44c3796d4cc8f)))))
(br 176
(br 104
(br 130
(k 7 26 0x12b08f0d22828f8772ceac88fa6a15c23d370b20a123c8311f54c4dd2d2aa2b2a78810522aa5c81da2626a4fca78c50b223caa93b5a42828f91362447cb485125a4d43a8a51723142c9551241462e4c799d12e23caa96514aa092d4544c847a4615e26e55d2d16e26eb78a528e52c52d6718a1424ed1f2aa276d88578379362dc511132e45bc9591f28c1068995527e52c5189719c52c9d95326e56c28cb956529)
(k 8 30 0x9fa5ad297331e6545551f36a5d4b693d11216d5d48505294216cb389744c555351355e52917114a6543298d524505852ca16e4a4a386512b276a494f12d48c8f98a2fa1947509911228c548812929c84cc2856d2aa314a5a5247cac92b13356cc29772c69b88f84294225c3a99931a1644495930a4e4b28a9274282348991365548d0a4ada52ca391f03291eb289498a27648d3512d18ab18a489d44c314479634f42da478a961451c3b9692b627657a6e90833e32a826145dc48d65484c489ba8e36abc899ace2045253d141314aa8d28ea1129a9392e2a280c6265492424d4a58c5a524b8772f24e42c91f14151444d6d16d4dc9581ad130a31324856328a418a2aaa8a847caa94f08748c6f28e4dc9e83796e4ac1ed332262bcb9))
(br 98
(k 8 27 0x19cab8a98b314cb18a916228451c8308315c9184f0c629e4ac5092e0a12829488d12912923c9996730a4149aa3e2124ad652460872a4c29354b430633aae38414121d2b1121a56308f25a9084782f0ce65c3a93914b244ab9211321fc4496516220c709771dc142a383309642c5888d33e5dc7089214f1dc9714723e59c4b94f2465dd5328c10e3385992123cb5a6e18f224bc94d26a15c288a51c2504a48a9172a280b69693e1b43f89109b966828510ee21419c8d0c613c0b655cb325c588e11320d6529021291124b84095214c848874ec4845352d07725a9496513347c27c3712926e2648716525c428a996326621c4c89692e4783384292e4a53b121112a283182d88f8ce4183715cb7)
(br 92
(k 8 27 0x43a5a102a095927256c959550ae1029b8438ee1a4204750871fc47d57141146c28848b21c45b88f9224ec4e49d33215211e2d94f0da10c5549d27644c2a50913541433816d331dc4883a91526a4c89b8b30ea5249c8998af14ca593e23e9583f8cc8b61b411c6705b2a43d8d612d20a33a46468a085ba2a1143290521259c47d5708e21c2cc58c9f19c54c7704e966279230870d20ca338438ee0feab896ac60eea783511f414a31bc0ca14c2194726e08c1e8452120ee519025bcac8518a219c3828f92226442c9d1291b4454a90aaa5218894a922161dd351372bc0a23391a4d89b9332c6114ca94d1294d4b692b362634c0882aea66454896b0a30a849490a9514a1)
(br 64
(k 5 13 0x1951f5249d94519115e0ca2d8c8a2a5e4b4a421a4ba9051524a41d477)
(br 80
(k 8 27 0x9a51cc698526e6641dc5d2e25d4aa81a52119f1749b9992f26d4c29814d41356529a13aa4896897186554a68870e226c3094a0a51a41901789d1a48d09d11e1dc591290ac90e4a44845794a349711290c4a686d113164125530322429b9812aa32830c5297526a5e4858522343d9850ca5c4850a32924dc6186329a0a31952b2e21442e91332253cb69235140972744791313b4a52108fb129193308728a4ec3688526a55c3ba5611a9b89192911a276a2a9260427c21c7b186ba91206a242b793f276674329851214dc2244912153c4d5750b26c44a52d15f524a29555a44ec20c8f1294d4990ac91e4a4d8823d591148996326648cb4894a5a112a485b48f4d44dd6b50418c2ca438a52ae6187f11f2bc4189f166096518a38da1662354f2265d44844b88f12130c599470da27c8995328282890a5223eaaa1213e4dca9)
(k 6 25 0x1bc46828a5946526e4acb89334eca99231325354907a06547c9b2ea03d23c4c94d10a3a9350daa7219515015d35485691c205651523c26a924ac9c885504454b4a5206a54905))))))
(br 156
(br 104
(k 7 17 0x1864b43281f92347c4a4a795b1125189e8831dc30c8504493a5e89d8f209b8b65b8c315213251aa62da2f48126626e54caf09d15e204b897722e2f4a98993725f4948a0a6e20c96a2a0a3917515150874b40fca31352349d8518ee0d65b88a8774ccb9)
(k 8 24 0x2668a87925a1664d496a3e49c53d5304da3e5c4a993528c4ec8b9712da1e52b0892561ec5189b2e259c8b927276918999230ab91e9a9652b651ca693b24e1552be9195b29a37e9992728e4ecb902bcb92ca53509246a9969127302654c89472da5c57d1332da9b8a98a34b42e496a9ea489990b29a48ca2896aaa9e84797d27a2a4a79593221d49a941059a92a2a421412cc2cd1f26a5648312d12d2e48f896a9e4cc8b84248f1092cca796b26625c3cade1062b84790229e9b851a4e48c2cc9b92348423448d41514c509696e4f49a8b910947c8b92726648c2e440946292908329552741465c8ee15547cb288d26c16e9689d212428909861728a8bd1c42bc2cd4f13b4ac53d2d10a2f50504d94f3025049ea5a2bc42832ad618c9186292e4cc11248caf5b4418a0a762ae958bd0a28de1e41e5552d64d427c968792826295924e4ec95a3e30d29))
(br 171
(br 104
(k 8 19 0xa4955051a92a295909ea42958a4a261e451d1508d47cb885249d4d45bd0b08f8ca23caa8a926aa08ac88f1024ad05149226b4849c9694f2564ed132aa5149e9352b22823797211e0bd52447a825e447c9d2fe28eb9844a7e1429590b2ca5b49e93b54c54c85861a3e9b856c9717911e508358f65b49a8c985b2142046f27608f28ca993605ecd88289394651caa88f11f26c330bd8de0ca4f8a611253c899a725666c9d85b18c1bc5b8a308f15e11ca126e2a63392b30d29)
(br 112
(k 3 5 0x479124dca98a3)
(br 132
(k 7 16 0xa10aa96611e224971552852911a5244a48f9050b323425c11149284a592754c28c4f92913652c451550b354c8993a30a1bcbc93b0ae1124eac62a60974f4319170de44927252294428452c6274811272762822851308a2bc1446513b4ac6249b12d41428c3793d58c4b495a6a23e11cb317d1668b89a9bb13a0a6bc8b327a949721352345092920a554c3)
(br 170
(k 6 22 0x18a5ec8f8c314b4149f9372da57cbb849d7b4ecc086314b4d48b9a70b94ac56d2d0bd94126cb985b20a614bb896a2a1645892b29e8988ab2224eb1965)
(br 144
(k 7 20 0x113057a265645048596627a8f877292a2859af610a94894844a7a1dc9b09e8cea584a4a79492cc4f89b0ee47c6f0448ca2b645c8f2b21dca792706f4a44d8469652b2b693521651811aa2a7a6184b9591c42b6b185b2969b8b1a0a19528a674c89792d26142ca9208f28c619052cab793526e226b69422961129494d22a2949d)
(k 8 28 0x18a49c49c8914a214b294526a18a508898ee56c2885ca9e18a9e862a7623e314ac93f2764d43285ca9e82937067059a9619c2384b24e23c7f28e15c3585085713e8f937052432b12a294122a2955b0a791f28cbe844b024dd6d16d5ec52c53c3394662853cc55ac26a44a761429585045c4a0942a498d13610a9e91544c28c27c4d4a78a128cb941426cb9809a9e4ac4496d18a64c16c5249b0ee8f8f217212744c96a921663295314951c1bd1f13b0f23a851a6a2942a5050cd291490a14d44086514922651cb190b0a24ecbb94d5143a8a52ca61454d1520a25a3892b11a6182e49eaa653c4f53b2b60b926d130b628c828a793d3142264f8a51132bc4f4a326e30c3153522a22a4a4a594f2b62145293d18aa4a821a554c899050a78de62ada27a1129489d9725dc4a54f12d1c41b91718a2bcb314c0b34a545040a526286b0c515cc296526a1294f44699126a478a0a2a42c9589d20a58c63))))))
(br 112
(k 2 2 0x47937)
(br 132
(k 7 18 0x9691311f142a497245c2261325c8194b9554a9877284338b75bc23c9710625a26aa489710a47cb28fa26a27e429a52821d482979224224aa9055f450450a4212e554224a78de408508652da9488f841aa64cc8b9271754a44a4af04b91e2044a46f2144eca78af0e254c3aa6a2953d)
(br 130
(k 6 21 0x9d9332de5b4b29692e62de2da5c96724e51d1f05cb0a329b534e0c549d37055454256a0a5a2649a97d28a27442959)
(k 8 25 0x2765a43b8b7a2630c5787b08e27c5189da464b48f0de52c2a53f29e4ac9385c8194b91275bc9d8a12ca4845297d18aa492b08f614a796d0b929e4ecb392b25aa2844a7a1729ba822fa4e8505490b7ada2d29092729626c5789d29e4f8a790223e54862af21423d85054929449d1505cc9f16eb6a8a1151023c8a128a11e13aa28b30a0a921749b0c55d4451a51d447d3d13d1b4b906522a23e62a5a1752849e98610a4542080503a5b4ce94f0ca294bd4a408119428cbd15309b2a4b90a530d292ca0a0a26948cba4e664c89651625a5491414ac314a98a50ca2e53d0772828a9772c64ec26d810771c4c29715542840751e42285093e6c54907b0755b45a55513e5c8b69534ac142604c6a921428987530ca58a787d5145a442a7a09f28c5987912b2dcc54a4b89910e26153504cc4cca523e56c3aa52a48712ee5f41d4b9149454c293d2c64ecc48b121651559))))))))
(br 146
(br 112
(k 7 23 0x19c25d4524258425c1e444933194a50fe1243988132624c468a104494a2849394b1020b24285b9364cc4a89992e1a4af05e91e8c89b87b2649c84797725a284a90af1365885089316211e57895242618a98a2a6e69caf9872ee59c409330a5986a694712e2543ea7e16e6285254d1362a46284494a4649c8710fa254a3)
(br 104
(br 91
(k 7 21 0x51caa9330a52aa1ac12e5288d514588ca10e2951f05712e1d88f88f897194279121ae518c5035aa61b44495710a4cc3b9050f20d6949370de12e20cc517a1124cc8e8a313e4149485b14a1b42946547c52c9991726e23ecd9190f216c4b91a1ec234d71cc4cc2354710e16c505371354ac8280fac2484415691594a44a48aa3e45c8f)
(br 81
(k 7 25 0x246a2935524cd8512a62644fd212b246494885a2e1dc549422463783683398662819c9f850a464e4c310218c8c89910a35c939172341dc18a478d710e469172521244c91913a2a4a512d12d1425490628e142288991525649387706723c8b8a52325883b92d1524a44a8af11e8a894891a8a23e9c91914565cab841a2a10ebb84194a14a3b92710545c20d592f42925e98314a554cd88f22e564969390aa264909612321cc9486718a2a497)
(br 76
(k 6 18 0x2462244b84e97a4fc828512322049492d1422b20f64541ac9754c29885a324dc3184ba525784b84ba5a66c3385313620ca512912e8b84e8b12a44dc47a4213e294c5)
(k 8 21 0x5283b93629213a1dc449292f49707b27c1420a2bf89d32647cb595704935d8525a12e5b44f92110e4fc9b9414e41869ba32292828a294945c2e68b9134a44dc2f44a8691021cd530ee484529190974a4672bc2bc4a4a492e27c2bc891b14e435c9b08925250858b3627296ac213e628918b103395951c30d372f4438250a111a48c274b10f22149b0949862a891a560c328e21ca51ae1643c93926e4544ba5a2320f216c4baa65842aaee12d0c3414a51420fc438b104a0ed3f1851052bea98a9a524fc4146709748c9c8a091928a16caf9491e4292c2941252438284690572f45884a20a2f44653728a96851cbd272564438a5274af1471292bd1708292e45c4388b8a61bc4692b106548468890f22848b939152628548b10ce30c9f1054848f))))
(br 140
(k 8 30 0x1421c4284bd18616e5981ae968c31665e4bf8892b22c5531154acb6825d2d10eb989fb1a6049e975272162272a9a6a2c216758d4716621c3e84395224c2a92d17a998a3a3a45c8f08e96251c2c58d0924e423d2d22e21c49cc316e63c5e9811324285248f28e63423d3931e1949382f5474b42724c8bd0c645cb10a1604a5b1614222a2c4c686310e1acba857d535249591ea085b8790ee0c46b86f13e2143288d12a18450854c8f5342888722e2b8142478e61615cc990ce07b2852d0a620c14c3993e1c416d5cc5498f2bcc313f25a598419330d71cc3c8b31121944296e2a62d25890b2966648a8b72f418354cbd216a0a6e10650429a57861a965d4b083112651ca09491474fc1e4bd0af10c29a51b1a18642899a3a1865492b2262a628cb3284505154a40c5a8e6fccb98312635cb693723c51d3527263ca7959216b092d0af52d21)
(br 88
(k 6 19 0xa382bc8951458549152306ac97126a34a8b85846715e8585710b69c5051309d144234a08892dc5344ead22265e4508af13a142a39352d22a49c91723c9b899)
(k 8 35 0x4d9132843985923e21c498a323a144528830aa52c3789f0af19c8a89f88114d23c2a5134844a89f88f19423d5908124216c508310ca10c0e6a587a1429698f2ea2bcb304394223c9a905252254418650ae49ca998620a186478e216622e25a89a92314850a12f408d2a48f14604494290966454498a52a623e5e88116128e4a43296912e454b19332462948e9533425c45ea9227c4a93a17a242508c34dc2bc7908928a4dc9995313a1ec578950f22f539026e5095e9093209fa4244ca99712cc479330ae4e4268bd0f2254b713f2b24b48989686f2a652c4b937142123584969572d624cbd9132962c2a983f8f64dd3f0ae2520b319d612564780f86758c4a48994b18754ccc88d2c64b45504d93d296948812bca9039937224850564b1912a28ca15e4ac4d8f21c541)))))
(br 80
(k 1 0 0x0)
(br 156
(br 91
(br 78
(k 5 15 0x652aa0f61bc4cd151462cc4548d2442ccb12e4224a90512644b82c4b9424908e1)
(br 92
(k 7 22 0x2244d89904d8e61dc7913e2541e4670910e22183d86d28c0dea08bd2cc5781bcb316c26c2a47b1460de598358b32544144d95e2642d8a21464ccaa899a6e5b4599192928a82daa088f18a53c9e9614cc829092ae122968690912cc18973292166388a9a7e46828d15232424ab86712210c9f93b06f2ccb105ea664f48f86f2e6564a793b26a276455191154744548c91d2e24ec4548956c134a30a34a4d1)
(k 8 23 0x968bd0e61528a9291321ae32847d292766044d8b10e65249faaa51427e56c96af219414555094aa6b48a388e06b1ccaa87712a8c88e8c62529982546b4542145798628c26e51494899152ad93f22a28cd708d22a4d49486f12a2662d86714528c8c92d47cd10732521869f86515b23e51a4212936261c339330b11e419d453449f99b0da4144fd2122e534c513711d4cc618491522645184b98a7084fcb10954a4b30388c5256a9a121334243c92b0f60562b83994d1dc45c3d8d61a41288c952454244bd02556c2a53f077095555590449a24648b84d10a2648489516212a3283b0c61a2618ad9c257835854c570d6534a092e2cc618e1212968cd94d0848e64fc4cca9224708b116615e6192d47c8f)))
(br 81
(br 92
(k 8 27 0x145021c8122e9693313a2a65e8de2245549328e28e2d83786a49c5c4c50810dea08378ee09d5248f1ae1122052b04c8e28c84e87f3441bc6b85b2441149e8d1232424b993523a1cc1a5a70874cc4f95708742c93a3e2aa524af07710e1b428e8f90b25653c6b9231614b48b927282212b88b5a3a4148103a8859522aa409712e6438e22e21b44089313e1268f93212d0454248591d204628598ea1c407f2cc810be4f877093134412d42cc3b93527e454ac917246474b1)
(k 7 25 0x618b32a612323c6f0ee45c24c970d114422e8e9620b13451504491e828849322de534aa92d18645c3a8911322a4829152044fc3487710a194cc89913f2c5210992da424bd0d127e24c3b85492a1443d99526a214ba88122a194454c31662242050920a94854c8d16257842435c991023148e86554c8a9212462c4b502255b2462f4b4b0e53424d2922a1125790551416248d1f2562f4348d70b120c8292929e424448af1664e86291915e254e1))
(k 8 26 0x2a8751bc2d96127e48cb291510a2bc3c823c9724626c25d331374544496f2c208b86657a522e426c1352d22a379a21728288d0892464542989720a5a82bcd118c1362548a93d0b2424b29052c22344e95e2d4a911905327e35cb90ee4a45493313a23c910d120c2ae5c92b0d24549b877106274478a923226c9307f153464e10d123220c4099348418c27cb90f24dc1286727e1724e9212461724988316a214b1099a3229a5c93d1a22a4398bd0b948c9082d4908a926d050ea2b28a85e92a4fc4e8e212e1e4ba8932122e47092127e2c4c5)))
(br 92
(k 8 25 0xca1662448f8de9499b0920de1c83c8d21530de28c2f0d166da11091a2c083794926a5dc8594527647495859a5a2b624ae20de344472b206f4a4510d11b442c9906f1c42ccb107b0ada264f4a29554a44b5772c607e8e88e8e2a08a08a995b2569490b2261a28e8b113a12a28c5e8b115e8484a50513a2c5891329f81a5412344a45b09491f13a51d1308928cb18b18450e21a44c89d2163985196609b5045106f1dc2823c95e0ca958ba9611661463790b16c585591622351501e48f0a3224a28c506f2541847d0614b5410220c41bd591321412f57110505926c5187d0792541849d0622645106f15e588308358f228c3283c8e63b83787115e2521b45987d0e2a083893a2c44549916d4d)
(br 78
(k 5 17 0x6f26a2645283c8c28488d0b64dc328e10954745352d0a24a458891)
(br 162
(k 7 18 0x4d5491490652149f9551520bd2d0a547c2b6baa522de2d9a22b69b8b30a5384a689fa7a02bc8916211a968379ae6896d0b15245845257920a4b42d8b52a40ce44966174a6aae1a2b59c10a938412e2353f0e629423c3f1492cc27c5d14916c2d54d31521)
(br 98
(k 6 14 0x2686f09490a4b8690b612eb789691a688791660a514644827c894a42d81c48925c47cb14241cc4b93f4dca68e1)
(k 8 26 0x13226a4844849908f294428b7a0a27e3c8b50c32829b912161424950955544545a92219415c25c35aa64142a6282ad97722abc8948ca35c9f94723e1c490a2628e0e6a9ac607354c3d8972b64fc318f2252194a99861361868f8b1ab60bc8582e62b8d711e60c618e63da6e25a26e3c8328a20d63d94b095132b790b09da52ad89494a0de908a60de1410f6828974a4a311518642c949730c628c5b08f047a424b43d8970b61f473234d113d2262766186322e28cb10504899126042d8770f21ec3a89f12e4d49687d42422a44a520d754c4b8752ca27c990a955446454ae22c4264548b10ee2125e82a89913e2145b07d2bc8284ccb125c8f0a913210c504573022bc4b82d2e22d4950af194057ac23089f9620b6618b30868c90522a5042a54f1155b4464baa7a4ccaaa6ea684b42daa62b69b92108628c9984b5195bce1))))))))))))
(br 132
(br 130
(br 101
(br 92
(k 8 26 0x2ae2522cc4991535ca310e2bcbd9170ae5bc3d8ab92b2844a56912b1fc35c470a30a30fe5d43d93529a4c49c81f2ae14d4b2324542389327c464ae92d1414ac3d9532e653c9a9712722d88f8f214647cb9a1607528c4f8de15e9d88f94d13b29630457a2e4544ad4110b5c45051911962447d532529981bd5f29a50cb79672762cc5b85711611d63027c334cc30a2d95b27614c8c96b10c389af09f2744389b13222c3184fb3630e0caa594609f52c1f0812d4142a5a561424644714330e9c85088111247c4d9532724c49598224d27)
(k 8 26 0x2ee5188712e2cc812248588f95e23e99852a321122bc7910b31432854d2b14647857a2e1462bd270d70c515e4c9394a42f4224b71f44ac859270ca2bc4cca510a4643c93e2a61f44f88115eaa84c8c31062f4224af0ea1122f45b9ae5444ac5990211752539038906bc9552742be16c378931668f9352a261c9989f21615e25c4cd0b55c47d6716121c9d85a8bd2865dca68c318a61c2ca4e1022cc858a320c0a68b32c2a9a6240ac6094a3eb092b48442c47caf24e30c9993a2968c825c6ba5627c8c8af18a4784e92b45ca10909321172a60ca9498a274a509d16423e4188b2040831c5314e4598851272562ae49d3122e18c4791226245c4588f13a20c3f88516c45c6f09d2f4578aa96131a2bc555330ae4b4a6894a6258c4c45915723c55c7316142c4c517284c1))
(br 96
(br 98
(k 7 17 0x13e1164693f0448b91324cd1f28c4186903994653cb196726a4e489aa611a9381dc8f25c27c1323b84484947c1cc8311e4cca312b2dc9c9131729484b8b1ac2598968972e65482521068f946b093526622c8589093e44c4a48591327ea19170b949cb58592842dca19532c22e53b)
(k 8 23 0x8f22e49ca58c310e22c9d8419362745b88988f96628e23ca322e22e9c927081274b192b1394ec5b9120e20ea519271322bc4f85b1dc2663f8b224e226b88774a422e5988b96e37826c7f15e20cbd08f26649c8b96f1662344ec8913a16416cb71321324ccbd15e4a44f92e08f4c40fe4f87328e25d6f0225f41462e6a3a5652ca99672ae1dc5048592e12e2c93b1162568984a54b27c25a9495eb0854ca30f655c47a9a2aa4c49584794625241843ac645d432840891165195e15c3d8cf30a1dc14b4c51f24e4acc29630b895e23ea687b4cc47c95aca4e428c898472de50c858750a61ccb1aae4f87104fa824e55d04527450422a47c9f4c455d3514f4e4b182da562969391a13347c5903a91a47c5188f9021342c89d14419452d394ec1dc1dc9f0b642cb18de29e4c44f83aa164a457d1323e0ca1dc8f9434ad2d02c8ca4d43883291a12c4e85722e21c2347313333c3188f0652cc23ca3284b9))
(br 91
(k 7 19 0x3345c8f5bc37899a3216caa84e93223eb08c50af1414cc9c898ae253c4cd190ab95e898b18af584b904b13e2a44c9212829588588b1474cc8c91f2421bc9c92b4fc0bd2e43093a2a4a38d7256224a316a20c224988479324b850d4104b92b55d312a248529)
(k 8 37 0x1364ac26211f4aca094b18a53c5297126251c262958832968584193e554205392f6b0a861cc35c08d35ca3a86554e0ac2564a097b0b947ca89710da08a4e8bd1314d435c610b95343ea2a08597295ac61722ccc388302e5154ad391ae284a6aa61120ca5cafa5182426194110620428c8f88128251d3f17a9591e4ec2564c4378610ae23c3c8a1116234b945c89816a9589894922e5ca72544c294125a44c8f9210fa5b450a6602384995327e29637a8647cb916d61c4d8a994220c4b8a197a17a554579515f4619461321469898a9382d52b0310329722745a9025844793b4c4629416642e445caf0d72d4c89512aa49c62ade29236a4c96f0369325249dac2262938792828c82625048f94f27ea198924e294172b49152bc598a19861bca30f225c89a5217218a674aaa7227c2c87d0ae146478410c2544948a12de2bc9089d2a412b17a25a9094d252b087d28c85))))
(br 140
(br 141
(br 107
(k 8 27 0x16322622a998478bd5ec3881153528426ac290a1424bc25cbd2cca585ec6d20c25e5bc9e995306b999d26221c6786529e27cc78a916e2cc3aa42019c97214bd19b284ac89f1732aa5c49a8851624843888b0892bc991722a4b50af29a27c3a9152ce1429a867a5e0ec5b88f0a12c42185a9722a43b92728c2642f44c89793f484a096a234112264b509a5484caba0a945575041952aa8235411f40765a9152c44842ba519623285a97210a4ccac95516e4c4791750b10f233cc68992eaa6899aaa4ac988bd2851f0730734d43b86329a4c43c88b0732dc4785510a1942bc9f0b528c2f4570a12b25985e84a27e3082cc5b17a28cb108516e30a5e8b1144264288ea08f2c45e88b2a28a84d40f16a11e129720a321c4788527e10c31897a661728a8b30ec10e5189719ccb)
(br 79
(k 6 17 0xaf098b025c94d14e2cc4189311e28c5a88508d10623c528a11122a421ca6a8210e998750af18490a3e132146a693516625cb120e12e20c16423c892dc5988717241ccb099a3e2cccf)
(br 149
(k 7 22 0x5dc5185e8b52aa17a674439812ea294a10bd33c2d4b912610a33a82234554455352c4604cf9631735bd530b1484a784188ab1a33c5a8750b248458ccb0ce978cea4e28233c5087563c16a2962d53127e2f4ba85199e24e2d8528daa09391414851f0aa93512c8a8cf1622344991f29e16533)
(br 156
(k 8 25 0x1ecb310a23c3287917a2de0f65484292e0da4789513204a659061969984543111f1c4590850f60b4439350761125b8731961244c8a20510769895e0651120ec8326a2bc2c4cb28c2c44b87319e4cc518af15215e2d4589124989885488d144b9057aa62aa23c8386b4ec1d89715320cc591f09732c438bfb3e18c398aab462dc8581c4b52cc2ccd188aa5e24ca326a23e2cd410534a74ec9e91510a2cc4c4a31962d6b790b58c12e598830ee234bf92717f59cd1858946166a88d1a8216a5c95f63467)
(k 8 27 0xbd8b504d0a51624b8951312f4295b133e0e22cc8720e196c68528a6a0e3c8469131bc32c3287d2be1d43c8950da1c48b0224b525e57cc696b4ec658952261843c8448da124b70492644848f0908b50da1945cca522a1245994e26423ccb5ec2a641c2192f216184a11212dc284b31cc23c41c4794e0e25b95211e4d46592f2165189d93d22a4d45e82f4a72643c85995253cbab0212627658828d7b47c6587b13207328cb724e2b210e5489316e2344d4991414c45056d22a142588368ca5a85ed3b6055520c1329da6623e32c5495e2621c4b9)))))
(br 92
(k 8 23 0x12f234b98af12644c598b704c4388ea4ec588989962642dd2b23a9c86793e2a29788a8712b61d561166195330cb25e4c48e9275a423c534af19615e999610ca2653f12f097a6a6b84393e29a9384528414e938cb26a5cc508b32262264fa0e0d74bc998b323a08a4bc3dad649cb090712a51825e4c90726c4b48b86720e524439461968e8a71661666788391a2628f89313e12f2644bcd723a50832ca323ad0809a1944699d5c4b08a91c53906b9961c828c938450ae474978e21e41c48712625498aa213e16f2c243996a08988a12bcb5)
(k 8 25 0xb71ae2141c41fca312e5443a8932d48989f0cb29441c95052869292b089fae21321c49c86512a0e25989317a262b887d60428c584bd0fa2691322428cc31071ae25c1c4b72a42aa998f205b8d742d3128e4d48e93b226578518659061ae3f8af18422a9c91f31233c47d4d226a085a8b321608361d2f12a1325288513e1062d50715223e57883a3a05b4bc8e8ee30c2654728408512e5b87513227d3314e5ec3f8978d72f44fd690b741c0fa5b88517a2845390729a208388ce1352245094612b2949a933484126468791844cc5b814a469122f4a686f28cc301f4830ba30cac8930de57c44a7e4ac8e89997b5bc2f4839462a62d88f8ce1125b92119627cb10b09332dc618a122e41c8b1390b132c618b3146234a995e47927)))
(br 90
(br 141
(br 160
(br 79
(k 4 13 0xaf92a4ac3489714233c898a52621e45b8a9)
(br 92
(k 5 21 0x11f09652c9395329e50cb19121348586f1264e4081254d7142658b8a56256af88ea7629c6788d)
(br 101
(k 7 19 0x13511253453420c224d7284535632ea455611311ac12c35ca13142847908318a5881ae4492b14ad48c515e0f44ba7a0d728460c8708357c9e8589162cc5baaa24e9d8389610d7454a698926a55432ae21124984f58504a9ae9889709a9129f86ba2a5546717147425d39)
(k 8 27 0x19e0629524c4a306d15227e538952242248b14a8f8b312e12a5e858a721624984b92716655c5e8951ae3286b95e2aa9d833d2b02f4894f4398b71161045189527e1c45793911a21cd70f22948515504fc6928cd70a333c0284185e146af8b32ae2bc35c6f0424ec5e8a51265081466b9531662949d8b14c57112b0950ca5d42e87122a2848596f0a215c358144a1082214cf2e2554548bd35c9c9021062ca5dc9a97114a1e44090a146678a113319eb089aaaa29e9c8295774ac106508934c48aac614e2945487a2562345888316e1a43385097a05e8b72a64bcb785711a4484294e1a4d710621c4a87114a9e844ae210eaa8790971121045285f0ce1dc9e8950ae1ac8113f0952dcaf0a74ec0e6519572a49c8962761354f4cf2865549f92b22a5c51d))))
(br 170
(k 8 29 0x5a509894d4cc8508cc820d071253529e5449f82d2c42c48eb820e61a855c9f959312509996142a29aa7a099284cf0991641c4509521072842892a09332c5701746d544811351265988394a2168a8650b6aa25c883a9a1422ae53c8f95119e564b3a764ccaf93f13213ea685c9074549c9855842543153b23e33cb08a523a454548af29a5b8518cb92b30642c8a9321422884caae26a55dab14d5f4ce84f89fa1655c499390ea6758914f2da4accb095a0e2b81d50b45c9d84c8b2a7642c8d0931460ee6b93919947c95895aca29e8589f2c531032c991621729d84f90e2cc8599d4c4d897519d474a8885a2a2a571)
(k 8 27 0x2e29c959065972bc9850cb053935224679831324bd3b312234859ab31e2bd3105131413d4ed6325e594a794318a2e5610c52a44bcc3a3e23e4f83caae09f594988cb0721dca18af23e55c32a4227618a17a9894e63cb98af2ae2c66589ca3e58828c832fe2e49f97526a594a10508c54d4ab99727e2be908a522a4c45e898a7a47d2b13f13228c32c51a3e0cf28d6b04c4894f4538a92c2454b712116258c8a9912b259c9391712a5c4a893525e1c56513d2165848b8cf2d6629ad0b132e3c8628a6a7ea185cd1f1611969e9ad2e250c3caae196a78448589965e89c8c5089264389711661e4408952144c45e8b6ad6544b79ad2ca4fc549592865d48b898a6a1e4a10cf1354c45c943131454b093f4acd7)))
(br 92
(br 101
(k 8 24 0x9a88ba7266cbf9631394b43f8b30ce21c5783792722a41cd3983276a9971059a722b851a160e28e8a68990f2b488e94f2841025194d0224a327e4c48123a5c4b986f26a4b4139ae4ec4750b096455411651324bc8b87914242c45d2d2e258c9f90757c47c28c8726c52c449411421024a93f03e15c3c87f4ac0f4af91724e0ce2387524c474455172664c4b785b2c213b584c390b1368f86b8518eaaf82d851abe958a085b49c1ccb2a9623e474204751661bc4991554d55)
(k 8 25 0x8b95ea88754e44f84f91525645c8589325e2162884f99e4088591213e43842d3126c5c48d0622a650497875027c751944585c53922e4a8390da27e18c8908592f29e4ac4f85352c968772644e44523a15f4e495895a5e1148ea821748114b08a8ee4bc81292a88282448ca26c4c93509a10823a26219aaa504511320d4448a084227c930811272aa9886214113e4f4aa84fafa26cc8a3e1749a8aa82895e69d2711f42c2257115128295840a2e4742cc8b92f316c480861d42d86d2051f0a229c1884d2a222a614539772c64fd2b5842a44a98922e09c1a89b0be2652d0448ce1944c88a90227c4e51724c4128c25e4c89f2841fc1dc12f35c4bc6752c9682f8ea4c84523a518aa8a31423782d8a15042653f0379464742390e14321cb314e33c468e230218132e5183c96b27d4b1662848e896a7e44d07))
(br 169
(k 8 29 0x23a1ae051292448b314aa58a918a51c55d1d13e8f898a5e4e483828d490d224c5787926642c5491f2e656cbc96d041132564af89f2726048e9795845994d45435d130a4a624548394726a44c8e8af282aa84a8628390861ac3487909a15c4683f1862dc7115e2cca08850ca968a5aa205e92f35c8ea3e41ca1047d3115e5554b1610449752ca5444b95535c3b9712c64fc9c99752ccb2e653c52c52d2741c5553b12f2aa95844a7a12b4e50b2262668e86142f4578712768f9552be2ee9593932c6791322aa08518a4915272aa95f25ea188e94927a41c8512f08323a5089f28e19c9c8850a10e2518a94b481)
(k 7 22 0x8e84752b17a4c4af94132ca6815ccb25e4b44f86711a1dd1f15e15528c6786713e1d49da962928382854d0504a30ee654d728e0751f11a4ec2497505188d07a59ca387747c258592e24ed6512a474839120a59464749d87527e534a3a3e41c4f85925a55442a7a14927a4ec4989727e4acda907225390892828a8968cb28e2545788f89f28c4993320e4f4aa91526441d13))))
(br 150
(br 75
(k 8 24 0x979390ae5043e88d20e18a0e69888d05e15ca096e35c4d84694e0994a45115e2cc348851022f43285849aa56504256b0ac6226a98958cb17a2cca6a1649c55447961052aae9588520414647a0e1533152f0c522e9c89593e13927e4ec97af225eb0a52608528a91362bc329412523c84792a18241c6b87f13e2cc548a71362143b8bd15e1a4978790c1204908652524e8584bd11d2bc3888514e2645487708f3140ca9591322e10c178ab88f22e2c85729a4bcb492712f274c10b315e4ac8111d24245c93825902518a78c132245d2907f23a0a32f52b0593144756941c4bca692126249c859130d233c3b92b0ba3044c8a927ca1)
(br 80
(k 8 24 0xa1ac2314ba8a924e1dc619468e8b0a9e29ea68b19322661e82cd2f1272523148e99510e1dc8b9132163d85992933caa93117a6b8598b91ae4d89f95323a958590c519e4f89992b2164eca391713a20c2e4a30834fca984fa4e18a5252f0ab8a5555293040d72a64d4a387728d432be44ca793114a0f42c94d1321724f95e23a4fc2522f4d70b0a3e8e8b0a425246527645c276aba9e2aab1835c4f8ca9385048ba9e9883f90613a1025c893a6245c3d89f1862952b08f18224c618870de27c418a52624d9961435849493f29a4bcb785907a11d16d2712920caf93122e08349d3b0598fe26d1312b25e4ec4d88b16645c898e6256a582e52727d07)
(k 8 25 0x9897223c30aae50c3e89a95e26a2aea391713b4e49f90b0c5276b081dc42a6650c61a5620cc10af1641132bc399721043088f2542fa584a4a664752f09f15e23c650991c414a1fcc54841fc27caf20411f314c1286254548d70ca21c5383156112a4d49791e4848e91728c28d0714126a4ec50d4712a22a9c8a514e3148e9170999721dd2f0771942e56318624c2665b8e620c9090710a28c8b04c87715e26cb912630c418a310a9380b716c4d88f1611cc0ea6636a9393f15e4bc2a8652ca674b9242204528930d22149d)))
(br 107
(k 8 24 0x538b125e09713114e5b54d46ca988f1554a4af8ca0ba5487f0a748412e8d97a12428c5e8898a32e622c9587f23a4a47b18a594950598f631444c8f5d42c45954d0e62365c8b313657c712920b346d350a6a362cc3e95f2142e4b088514d2ccbb92f1554a4ad88f18a18a25494a624ac46cb092952c9a844abe2f543030a9992f5845ea3e4c4a788d93342c4c52711f554255752924d48e8939754ac10a8fabe48415eaa8aa966948b087b12e46c9398a658348b90492cc4085990a172459212920e2548b097a1fccf)
(br 65
(k 7 23 0x1625185298212e28c43843af651c5ed291cc5556714e10e1294aca185b0fe51cb79632a652c978cf2766287622c46c3047f15c2ea94ad20920ae8d862946938614a3196236cb9132c651c93a4252432c5184b94a22c8101fca314e29290853a8610a209474ac8f)
(br 81
(k 6 23 0x2be6284b9622144a8a946c408439722aa948c31312f52b1361552ca4752b12f47ccbac223e52ca9a4e2c2a48c18608b9186475612522369897532cb39571830c124e2f41f92f25295a8627e49c4bd4b2aea394d)
(k 8 29 0x44d7724e24c59a3630ebf85711b52c2cd970de58cb38938b908521c7f03291b10a484b19315344d94f2164acc195f2c22cc4986f32c9f09e22647821c9f1cc32c9996719e1bc2d9274741cc6589892126619e8f97346c4c56314f42c8993b27e13e93860a86ab84a5272ae9788d83688f1720dc5485d10e10c6193e2768e825ae611e2794b27e2bca704a49f09f224858bd19e5cc9f982a38194538731364f84f90e44c1955f11b49c305470c12e4474a496114e182a39350e62045295f2243b88dae645833d1b23a3041cc46c9f23a49d3310b5a43049492748427e8d99714a4a4aa90b2ce178a98cf2764c490aae2aa44d4d090a562cd2f0cf10e2aa21c6793e1fcb489b09f2048e92158c1ec7108e8aca3644c4b23c27c4ed1d52497))))))))
(br 130
(br 138
(br 104
(br 94
(k 6 18 0x14616324e5190646412e519222241469488f0b2244449371868386f0572ca5048f90b286264b70b72e444d331371323c89485291e2244d85126e55c998b916ea384b85729c578d7)
(br 72
(k 6 21 0x624c128223c9f8712e44d83c8a589b22cb7032b726241c87b1861749096928c709510b92645285445b20e548608d220c304b09312da48c9593f2669485492e25249919)
(br 96
(k 8 33 0x16122e58ca697723e5e425d53098979129226514cc9792c6134b2858d5725258435a8241c9694d2042985f2e44b8519325c41dca511e4f84ca560f22e49b0e20949612bc9f26e1cc4588f2c6594bc85792e26c3a89903729895e4dc8392326a4ac4c52927c3a88f13226cb916e2561614c45b85b15e1cc4588f136264a18752f25ca3e12e3b9172241e43a8cb5440aa9465c88927c4b93f1bc1232bca094d0ee23c8f9124ac4d97913125c27c990e290850c24657ca32bc3187325a32c32c6b1291dc4a47b29a26e5281dca52c642cbb98129a47c750f232841c65262cc828c948ca5b8710af23c4d8992a2485470b91991e4658b225a1431129392b4a4830790ba1d4a9)
(k 8 35 0x14d49cb914d504a89310ba1242e4770d63c85c8e60f2479450da1c49486f06915e264258510b626c7d0144b91e41d48f2425143786d2521f4b701fc9927ca309f5840fe1343897240811f2464a4c385b50c939890ea4f89498932cba871132154b927e1cc4789b0a22623c9120b4912624af25a5541c871073124498692525284f857996b88a194e26e47c3892d28a2649395325224c349521120af26438893146224cb25c23e204652324c44789908f19647cb724e25d2b029a96946292548a712d2643a8772e44ba0e09941c5901954d2dc94857a321c4a497514d2944d8970de23cd709393e29a6586d1194ac2c8512520d42e9750f21bc32c45a0e25216c7d30c2dc3f8a914626483))))
(br 112
(k 1 0 0x0)
(br 92
(br 96
(k 8 26 0x2964dc9f89ba8e47c89840a8a0a3266a588f2be5cc9b8b327e47c859235b430a4dd3155428e989792c66a48f95525a2054312708128c3fa56038a6a9886209f28e9aaea0615b94c465a8e262959555aca689894b216534a293f38248c4d51f25a27e959551350c56115723e70459058432a622644e88d4b41a9332aa091a6e1dca39572ce4fc339170aa58c8111a579591969c852d31062564bd8195312f6b08458b25ccb29276641369c92d2a451c4094b28a4dc4cd551ad5e4554a91135845546f332152a68b1a5a13e658bca6a4e541)
(k 8 25 0x26615ea18492ee514b18810578bd1524d46b945282949460911230deb094645cd09372ca09aac82ab3226a5b8772662a420e379773225e82d4a335c302a498726e5e5450a35042eea499911e234189372322f45b8a92b24d4af4e45044090753420e4aca0ac6514189572522f42c93332c4dc9583294116e32c8c8990e2564d69554e42f4912661e4bb92952c17a8ca4e0b527c5046b837946388af1350e22bc8f947584584ce8a21491c52b095a6a5a44f9325540f2658b224e2c265b3233a0de8387f2664fc1093725a2dc910cb10744c489432562cc49857a661882563889b525390518cb28e4ac711320f25549699d4e45797a13f2c652ca30de41c1c4b483024f89b22e42ca31224fca98774e4134991264cca09274b48f8bd1392bc28c8f14b1e416c8d20531))
(k 8 25 0x5949d25a47cb08a586527e51c23d3918527423d9d0121229b810a3e1ab32cabb722be274a597d564a9846a822da948418af07a4cc1bc939225e813e5796641c3122417a4b89f0652745904d17a5288f8af2a42624789f2a61649484d302544488a72aa4c87d0991391322dc8f23e12152ccb058c994e53313f15c132478cb13e15c8995e49c4fc65a5219519027c9c98241c5292b0de20c3b9121e4348a9a5a1644995506091250c6789315e28cbd0fa264a68d71222d481))))
(br 144
(br 96
(br 104
(k 7 20 0x14b152b18b71062469f89ba661dc23d4714715c20d270a10d21249f85b8a125c650910958fe28e8f8870b64cc9186f23c17843065134c4883132518a3ad213312e47c9d8b74aca0a5212950c28ca1af26444a496ac24c449d3715758c2b90b13724e9185191e11ea6895a4a4f8ac8aca8e2144dc93ac65e4b488f16d23e4ecb588f2f24dc4ba521424c85114516caf)
(br 162
(k 6 19 0x1c12f213e8f8a59cd4ac5783692b10651c508450891022e8ab8ea4fc142ab922102468a513a2e24e44d8ca2da8f92d4c454929)
(br 98
(k 6 23 0x549469592311642c58d172f653c9d94b096ac25b5291172624948fa662da1952708b2c21d43688f1224b454989177494339392ae5cc5dc7308b50c5994722e48c8fa6e252089584a30b22a49d8b316e4e53f)
(br 146
(k 6 18 0xc316313e55c9992b15e9b88f92b28c39895885ac2529690a12a426e4da720b2d689588318c9f827ea3ac25989f8c187f55c1cd3328622c5791f22e5a48f)
(k 8 25 0x51c518a38a112e26c2a8830ca08f224194910ea2cd3706527c5289dafa0ca13e20c4c9422ca620ca34861825c224a35842c89f284a58b726649d2b0a315e27cd493b11a4fca696520433a5948f5a44ad2916526e13b27eb097126e0a55856316320c939422c6122b88ae0b1942b0ad62c2a696912b2056d15215e59539023c2b841a8e1069bac208b5849f28423cb715e146338578ea2cc4dccb1524e435137028d712f25649d94758485823c51894a7e30d612864cd2b08f45ca10a32045953924e09f4dc349292bc4d0938b326647c9f851aae4d48916e112958c28c29421942c969584244691525f49c8a50ea27c9493a05b08d28c8f92727e4b450a62091256988c30ee1d4428b21463482c96e25a584a500fe5189707e4487716e0ca9c93525a2853106e4fcbe8488d22949d1630cb4e43298510a47c34b122a471)))))
(br 112
(k 5 12 0x12516e16e9c8911a2264578b52323142945199618934545)
(br 104
(k 8 31 0x5b8ca1249898921648c8b9630e25348c86907723ca30a332c11aaf9294cc938234cb24c2dc5b04596e9b8518de17f08332cb48a32dc9704696e16e5288328e4649b0959965082d894a865482569b96e4a49905b9462644b92713e15ca705b8cb27c2b94110a1449f93b14258c8b8b09472ae9b91911e2a451d292bc47c194b0a865349d91721649c11ea192927642caf14748c15e518b61c4429370e61464185193215c3789735c2942569f91723e30d3729a5a525)
(k 8 27 0x519424fc26e579ae19635d5708f264b583d0cb24e418670ea02c691a6eb092b0fe5092716a314108993025349f15924448ca892d15e1ae659330fa5acac9572f215e4fc61a3e4ec32d274a44a49da722565b8b08b0a965ac958550ce5449f85b8cb1424784d5394cc488a34640225612bccb2524cc8b9270d755c252b0ae25ac32d4d11e1644cc3998a2a4a10ce1d425d2b1492d49c8912041610d2524a324e22c4b848ccb2bc2c8a928442851a5627c9c89916e4e89b92b132132858a314e2924e8a927245c52d190b74cc2bca1a4e08f27c5491f14661a4a0519125dd610a35244b844a9a1643a96b28e189284a6aae2da95867048d612921645492b2847b09491f284c30d74fc32c8f0b549c584912722dd45))))
(br 150
(br 112
(k 6 21 0x21425cc11962d4494a30cb1645b854d0b22647d570fa2a4508d112b4cc4183f88f51c4cc95a6e16a3148b143246a29270618971822485b8814e4348a91224e8af)
(br 104
(br 107
(k 5 14 0x264468c50ca5a5534949b8aba8a11ea1822d132e447d2912549c31497)
(k 8 33 0x7f15f286735713925c94f2a66a4419572764fca893328a98850c2e46288549d232ea55c9f933322585690d22a42e53728215215e3725c93327c41898b32898b18a28b944c9d88f5e4ac860a2e2f211a5c91720e584ac9371325b89182e4b395348c629792ea2bc9994158ca188f27e5bc9b9175248f8a49571272f2838a196e5649fa5207f534b48b729247cac898aae2a6a88a11235149b854d4b50452d7511f4a448c830918b928c8ba0ea3817a48c6528c28ccb1455045299d08f2b26197909f2645484c44f8ca2344187907f5e45498228a48c9989f29a2a48994125c23ca498a19625c55cc154c13152cb949c47cce97920e4fc85941286584328670b928c418a6a265b84ba6e95851d5314914b146a9ac629c5856918622c5b8af24e256ab93308f15e15e25c518b4a4e30c95aa611f6a4790a89822c84b8af24e5482c8478f2204549275c4538b727c133545594dd25))
(br 62
(k 6 20 0x10b0ee658b72ae44c32c51a3e0ba949750a691649c9b95722e23c899290651d45c46f27e0b717a15c46a622042c9370fe22cac92b2449aa0e23e548a79ae54442925)
(br 96
(br 148
(k 4 10 0x50d2724654c4194b27e2448f933)
(k 8 38 0x20e9c85c9462aeb49595848f91726e29e1dc5095705994f204528af22647ca693f2d22844cac227e9ba4a614256a993730aa3858d0b0b945d7d1572462ae8b94f14247cc29135bc4e45c93720e26ebe96f13a124ac8a1122172c2a4e0655c43ca8a083841d23226938a32e44b83894a0e241841cb92cc2e53f09723cc285198ab8822c378631665c8a30a3028c9f2821ec6791713642c599724dcab89a19c2c8772d20f28f9a91948988f07b4fc418970b907f42c4692b1063892513a29481028d2323e50c44c791964e49b93e2943a8393521244b9792bc28c2697d2c2514bc89d1661644884930a2285982c93a564c29692fa2bc209451220d4bd0c526425c49c2e4494abab21745917a6a57127e1225189588a5042e5ad132614579429881353915224a50969123123584c29132626289c93a0e657945544494a694726e45c3a91f28653cb98691314ac495a912b2a44c55111756533))
(k 8 31 0x139314059d4b41ccbae22bca28bd48c6b92b12714f20e0f6d8a462bd4d16352432d17095a0eab895a3e0b61c51311e4a422d750a99461ec6598126e2769488f2ae6a4a48aba5644d61095a4e22e8591f2262f4948519ae5a445d4915e23cd4af2117296839752c247ca48af30226247ab212722611c498af26e47ca7a6251cba92329a5253f065a8e5c4b19131aea0822d1325211a8b92b2dc29ca39652162a4bc84f816ccc9022f5312b25e4ab94f2864ac1a8c50752d4548d704f8811948b87b244a30771963c841d312562623794f30e4dc6289149c49d2904094649d3f0a323c0ea918cb26a2745488d14e55c3d92911e5788b9492565b9414e407b11a9886b1223144c46348c478a112335c5b8b7a864dc27c9a8591ae8595723e04d4e4488c54ac42d3f2262724fc5088d1792262c95d26a9385e9495642852926442c899412ea47ca1a665c925)))))
(br 112
(k 3 5 0x4dc628af0a11124e919)
(br 96
(br 104
(k 7 25 0x1725a4a394b23ea284baa65453132a64445d851075542e5591574d413e91865a0e2d2cd93b2d61b12e254441a865ac4d507266aa8b8aa631e55d474a438850d232a666c4d93323e20e94a6e15555c2f46596527652d0715720e5c894ab251c38879286ae82aa94afe2aa8f96526a51c38883a6e45d750b923e5a44094753448c2e5072b245c4293b2ea575630c393e262a58912a2514b7833a6e5c4b1897106a0852d314ac544b48b19324ad25)
(k 8 30 0x1412242ae8f96526e54c428972e25545152327c28630d1f26e25cb89131dc252bc93756427d070aaaae9a883936226a685914120c26e4f8976443885c9370d493e948a2a0e2742c942041a0e94aa225225241c8f89b0ca204e0aaa5a44c8591121c441cb93224896313b1462bc428bd106194a7a7218a2965c89d4ac1375d4b4a3ec284f84ed392d247c9b31651c418c50812941c5510811434dd57092102518a1494286508911861944095922e55c4c9690ee2464d4508c31064d841ccb10222e3b9462944e448c812bc194508da6144a4448508ca2bcbd08109d2f448cb91c428441a2608314a4d8af1422a64f9474941c49495928a1dcb28af1462724e89954425c529571464d4c50a59364cc658832aa534b792b142122b593747d31))
(br 78
(k 6 30 0xfe27e4ac6b87513e518930a132c0745117166428491a9a2e22c895a8a196aa89923e98898a6a1074c5292e42e4cf171196614aa97519e1c47d14a25c4c44c4cb1326144b8831424488510230ca8925)
(br 66
(k 5 13 0x81119294232494af0b220c4c94250c53850c9f4a428c8c9222de5a939)
(br 92
(k 8 29 0x14b03da72918a122609f3325bc3a8a6a562c69c9ab22698898a8617a9f93b41c2ca83b0e19624c8f8bd0d70ea4ad6b15224417a65a728c85c5392665aca595b2aa4acd89692ca4ec8f957286684629852da5e468aba2e22e29caea19932c9c9432ea4fcac98751413e8391f4d4262464318a5a6650c9c89332d4110725620e9c94317a244498a927655c8f9414dc24c50943232244348cb15e08faa64096a2724697513957432d350a3196689323120f29897515256c458ba9230d46793f1222ea8388fb0e09f41c8f8de4e529)
(k 7 30 0x224c310e1f43f9431ae48caf04487d0fe18caf4c44c49195b20e5a43b8924ac4988332c3a87111a26e22e41c8c899a4a688792d21fca51220ce548a70d131417a6595718a27c5794d2ca3d832cd12642ba3291928232c4585e94e1422f4af2a2142549460bc99641c3483292310694883952564d111a24428cbd2a21743da8a0198cb2265049189288328d5308a1a42bd2911a6889112941c2bd450a93142847b0e2408838af2d420539)))))))))
(br 133
(br 138
(br 104
(k 7 25 0x1962f4839172f21948d9465a4548d726e30c3c8a71162dc5c8770fe4cc498af0a30f22e4b592f20e29c1b44e448a5a2f420ca714a194b68a90bd2e41e49346c29c4f89b5cc236659620b71e48b04d9723f8c301b83a8b62dc6b94d09b1b42c88d96919c790fe4845195e8c957)
(br 112
(k 1 0 0x0)
(br 140
(k 8 27 0x2651b0992dc2bcd51662b29085792132c378c3015e65a621a49087514a134c08579124c8792e615ca096a0b346c9108924c26c5989509b14e2cc3b84da0e5a88d0b532c24ca30b52247102a63896a20c730ae44c6b97a0b20bd32c32cb71cc2b8bb8ee504a584d2ce1f42a4a71aa2546b8b309f8a25784c926484970990b504b5312dca685917a4ca3635c4c4d50b524ca092111b6043f84cae630c564b31240af4c48d93220c499a332a62cbb95b29a544c193f282262489231864acb98b30b735d370ca09c8458b26a95e28c4c46b89309f2643187d1528d8c58d223628d830af136af8bd17315e538b99665884c83793610726e8d93e25a3f88d8ee2aa4e54b14e16e9f84a91628c1d49c8438f257899a5625a13e658b135c504b0851162a6829c9107a354958a30cb27c6b92603e93e4cabe23624c5188a2aa2dc518579aa674d89a1282584a90b715e32c32d4d2f4b9)
(k 8 40 0x14132c408af0af12213126c8994327e2cc538d72564ccc888910e604c28578811b44f89691d2724ac6592328c4c41d12d15e2043113124c4dc9c88a25a4dd351512624896a2c42044d4af16e272658935844c4554b520e604bc96135a24c52d85162ac826aa896aab84b4aaaa22dca905196aa08bd2e43548309925c92832d250b324652c4d87f1464ac489850f2448b916125a9a89c8892a42662cc4885b4e4258b20a94b483131152ac84c42d89125d5104b539234b69850b25444b8d213125c4c97a6084c52526e1a43b89315e51c4f8a71ae5a4aa8b92da3e818865a725d4ab88114327e2248e8d720e12d41ccb98525635d311265a8b70a091a3c8751224a921))))
(br 144
(br 106
(k 8 33 0x4cc564af2e258c51ac24fca11864ac5b8329622d420c4fc4ad2d116106b991b2262a4c08c32844fcb315e1ac4bc969350a553489897a8e29a918931472963d846d2f20c5345885095e48c41899a363292b35c20c958af47d191470ca264388cb18347cab92b24651467025c59a5a24ca78af2a47509294d2b65ac9f8b3464968929526042d5130992344b47523e50cab9452569e82c4264d716a509020a113f25d2d10a2bc3a93d30414d2bcd716228cad97d2a24fc4692511920c2c98f0ea4f44991f19630c9596528a55c5b89d1023047d09727a48899a3a06bb321ecc185994e0af265232845346d27a30c5b89d0d71232d44e96223428d2b09b15e28c4e92b19c1628c8ca0e220c9592e132928418419623e8599822323a85090216e4891d4c42645a8c316e28c5989d1524fcc096512655c4089112e30539)
(br 141
(k 8 20 0x6092558ca694f3522c43145a92515e1dc8f94f28458c8927e0a158d410d11d42645643ba5a504534d132a2a4d731a0b518219c3a9712c6c29932ee4f49f961262bf8928609814f4528650d71dc9f96106ba5a988508d72c4c692e2969c898a3a0fa0ec338750a113e2bc6b9325cc34843a8610e6088d0b093250c6088711a1a4850b11329e84ba7214e2bcd10d1087314a915f4b5230cb0b528c32cb712625a538670b71d414a5a93e5ac58c969a21ae284a905299659835cb327a265810b55fc2de4cc599ae2a44695f2bc5853f02954b0e62ccd72d624c519352ee4fcaf98d47c62c534d72f2296bb9311662a53909313327c338a7a725fc5b99349519)
(k 8 22 0xc525c32c62942142588771ae22647557089234194691654e4177326508304a114e45c6b9523852516248c49495860952182448851624f5610b0a46b685084488b8a12a4c10ce47c498770b3214c513d24608722ec49425643e895a5a11228434a4a6582c662a464953913924a47c3b8931224fc968c51425e531514142b492d15209f624c12964e5330624a1224224a50ea4d496846ab21965a525030559584409170aa1d45296d1c230c448a91a43445090a2469c8688af264514509624e82a4972dc139102214a31265ccbc8a92c448ccb0b71cc262449424b42b8e12b25a919)))
(br 150
(br 112
(k 6 21 0x2945793f1061f4348a129622c4d8579322f45a8a709928c155345390ca1a49d12526e2852f0a1125565450a32a44e4518af152274959822ee49519)
(br 104
(k 8 27 0xe6204a30f22a48326e5e45c820e41820d5326e98a3231460a36091464d70a34748988d82d972ac84c4a34fc35d4101464eac6564899064dc6b8b95a4ab851883a361ec18a4c9820b68c8d711b4745291305382896e30c2e4c12ca2d8934c42628d885152465830659329f82653f1021dc4f832d3f1cc6bad213a2e487098a368b91a11a24a608a31fc1245b9252360f64745b2bc13a2645196915246426e4394a0fe6b9172344c52315e534a8a662362b2998990573044a88d25620c4394325e41c9f8579462446589989925e4d8930d72f4194428a513628c4992b2044646098627e2046092f20e3f83c93a11946ca70c12a454c8d87926e41c61885314a1)
(br 140
(br 92
(k 7 18 0x17b26616e2628d92a5d422d4d0a72f43f883a6a12a354a316f5a4122838d51962f44992b2a6534b4ab61325a8999472728e9130b70f65343c95e14241c9984396a548458378fe2c25784894210e2dcba94d2721eca32569f84cca11311d48d86593e0ea27ca30a30fe4885197a2dcb3)
(k 8 24 0x2365185992e24c35cbd07d2343c8399161fc0fe388613541c44b8910d541c499132a628cb504894b55446cd713e2149594723a44c2f42d47358c54c5ea7e26e58c9a91723a44cad92f28e4fd070fe2364dd250a322c20c5a91b14a2544fd1d35454c598b1843a3a26ca89312c26a8d713e49569284122838a330c1cc4fcd507b2cc4f9370c34c44fc9b898a3648913032ca116eb08791222d51d4cc35c5e82496e2944a84887f16a27c4cc9b91729619c4f8b70ea4b87d12a1421d4d70a113c730732a42d45e87d152294979614fc4fc51a5617a1069ba0e0a125cd50931ec244a72264c84d84b93224a3e88d92a1942c66594b18644c5384dd1d4cc8d93f284284a30992d4af))
(br 84
(k 5 20 0x9f25ca191f11a1649f8792262bc598599726088b9232d45e4a708d5544aca11ae47423495)
(br 96
(k 7 20 0x18a4ac3f9174e44d8bd1394944e4831662845056913912b2e52314162425c590a32864c84d5712f24955917909b172aba2613925c5caa224a1964c85198a2943c86a8811361fcb90a30fc294af06a85c8ca4fc27d450d55e4518928f24ac4698518ab88a51615a4a109726e30a8d8af16626c4e84c94a1426aaba1361424b8af1664f43a8652f531)
(k 8 22 0x40865a468d9591662463f9692ae2bc46d1d1074fc958a30d50959969994b20e15eb18329076244cc57846aa61bc4f4b32c60f61bc650b341c2352346c41c22ca14fc5c4474d524654ca393d1456144cd691964ad430d530a544c08c510258ca38cb13641c95a9a2ca354aa9172d22042053d27e26c95a720cb09e578a712627c15e399660ee41c5793313226c6588394d0c4a18932566a96a14346c50caf16644cb70c516a32c2dc9511a4ac790dc9794ac41c750de47c8d9611ad2465c44aa3a23e9f818a9609e45c8394723a0744d8a74e409d21c3d9175c4958772a248c4d92251a621225c458c8396a9a89588127e51c58c8ea722dc9a92f504244bd))))))
(br 140
(br 107
(k 8 25 0x7529abd93330621cc78a5057af66043a92e12e0ee508b91a22bcbd06a9372661b4534af0e618459959172235730ea4c45e96a11a17a4b8ce08b2843b8399662e4338d11c454853c730c622c5dcb50b14bc1f9330de21c5384584631a3d8531064c8528ac95e03c988aca660ec16d8f1524f8338b311611a3996e14212e4c85b9664884c85096a10c2988312218c4384c97a2e42d85c93e1725b84b88713e2945796613e5886732c152418a596618520d370735cc9c89eaf61391cd770734bc2d48b0b618d1f)
(br 156
(k 7 23 0x5c8b51072c44b8991521ecd78a715310758c598891261322c4970e60f29f86713d53428c54a4a2a6d79352f44fc850a9a9e2cccf8b5266579370b31555349793532630e9193f62c2f6a79712824d4d194b17b54c519931076ac3459d27ebc8358b915e48d8f1ab12e604c7828b3a2e4de89329a2245357919d4fc28c5c9660b92cd335b41625994d47c1722642f4a716e2544fd1f12e4cc2f4b52deaa883ae22e2604d517b5343558f0b54dd31)
(k 8 26 0xa70bd28c2643d8b70892c4b78a527e10c6885096616e544134bd16217a329464182c48322c1630832f44c94eaa82c62c4832f4a31122dc4a92e12a1425890a063483554a7146498a8b3e63c0d52d42f4a30ca2cc2b9061dc20cb71a22c65885b9724dccb0d113132c43a660f62dc4b99d0d21bc3b8852ea2641cc4487727a2344287524610c3285904ca625b8b90972cc589960e625c3e84b9421ec2b92616e2cd1f11617a284598b11725185988515541c5b842ae2539221960d128c6596e2a45991f10e20e538ce0f208229c68a625782848b17a16a29c3d92605eb3a47c832ce24c448d52c629c285811352e42a4750b1234a317b16a234af5fc2ce29c689590ea2445c93720e14c4cae61328f85c996142548b311f28c24c4c8ce1964cc4b96e0974dc598a32bc9f)))
(k 8 24 0x1722842724b899312564ba8afb021593455114619647c5e9515142851d2aa35d250cb2d4338689220a88c6344ae9792b21e42d5173022baa0a3a0f2142928b92b224c2d46ba6e2444f9622ca4e55529a26e4c850abe26e554918b325c2cc9ba9626628427d23304304bd23e9884c96313948c2622f52323e588a09ae246aa8658279426889bab22462844a8a510a3145b96532a1d443a3a1993121dc329554945b8b32b22464e44296224aa089323e2f58d1222d4830508ab9822dc599394945885320e4f44749312e2f4a9)))))
(br 138
(br 145
(k 1 0 0x0)
(br 160
(k 1 0 0x0)
(br 87
(k 1 0 0x0)
(br 73
(k 1 0 0x0)
(br 143
(k 1 0 0x0)
(br 153
(k 1 0 0x0)
(br 144
(k 1 0 0x0)
(br 131
(br 140
(k 8 24 0x2544784597216c689694b4152969662965193525212ea98b19312528d8354b52aa345270488d2344c30831a246ca592726e244605291294c446cb50914d42269f94b51c5c97a0bd58c5c85f3165dcb69592622349b8b71362446752f18606928e2349887723c5c9462e69a92711b63c4589f2c428e4c89f14a28c4a851d3126a4a4350b12f4328b19472e44c457098aa63f854d8b11b5546b1292360e25a9635e460ca395524e5cc3f92911c1cd5b13513625c4f9291646185a91b2cccb)
(k 8 26 0x45c2969695309932c8989b11b0770b696832d3126e5248ba964689cb021026084b5611a44c5690b32c6ac97228630cb102d54b4c4a291d2b223c488c128c2969aa4e06a2d4a904bdaf0519431343ca965ac89972296b49872e655c32d3711d4fc4d5275444dcbd1391622648e94d24e2a55509f9272b21cc5191b23a9890628e3e897a4a3449489485282452d2d254cb70da55c16e528e61fcd113623a4bc94a6218c4c423cd123a4a4a30bd22445c9496611e594a705a4d14b45e85b92a44c4495217a224b10992d497))
(k 1 0 0x0)))))))))
(br 153
(k 4 9 0x54ca39254b49094526e25e4e91d)
(br 160
(k 3 5 0x8f23a484a28a3)
(br 87
(k 6 15 0x6589d33a5fc9196f2a65845149b93d2aa5d43c8a950d1d27e5349285d49a849aca8b945119494a991d0cb49c518954e4554c1)
(br 165
(br 148
(k 1 0 0x0)
(br 143
(k 1 0 0x0)
(br 144
(k 4 9 0xa2864d454e49293729a5fc4192b)
(br 150
(br 152
(k 7 20 0x24630a5c88d9714e49b8a3a8a294ab9790b92ee49cc489f5344e45ca762725a82e45aa4646c5714d564534a39aa3062e5490a39062e42d4cd9892de564a387f58c518284d529aaa9394640fe688b331251451d392923552541c61953)
(br 176
(k 6 21 0xa8a5eb198941cc198f2ca20eac95f2ae1554646a93f1725bc3f8c124a48c4946795f29e464b78d54e45552f2ae30d3b28a2725c5491631863545c8c128a48d4d1454ac6b953)
(k 8 29 0x53a765351b27e25c9e834497aa233c9595b27ad885c96652419524ea680c26a8a12d49c89909924ebb88d99e2f53b155564684a8a5e16e68a0e16a49cb9464a381229c9a13225446889f13a25c5bc8341c958812fa3047f0974944e54306885ca3651d071aa2d42cc31a322c6e19270a68b95311b1a29188c8d5125306524488811a25bc9792e4dc9389ca460d55cd1728635ca9af61254e5571492462e493a8a30c05bd1b0ce53c5987f1729c8b50ea8b8a141c2e51914d1824f892a8e30c41d2f03048d58d2311949c49c4e4b918a62c92a9214224a608c31522d49e8b920441cb295f286534979472462e48da8a35ca98d528c05aa321fc590913443e97b11945cab85c9460914645aaaa232a4925051a4a608a4a462329386c44fac628cac94924a55c9194224612258c5aa3662893a86515071ae30c8b)))
(k 8 40 0xae9352b2535811aa5ecb487f16a2044e8c51524dca1806049115ca91728d88b0b333c4ca322c49c89b00ce588a91aa5dc2d9972b26142cca11722ee54d5127a60c3e85855548c2e42a4b50c660c3e8b31aa4f5710d524657c4a8b92e65dcb88bb96618d6346cbd9694644e94e1fd3b02da60d3167492935272272b98c09324dc21c21a7e30627c5b8b327e5acb19372a665c4cb568c89ca7616a3f95b32c05bc5730650a362645186504313929cb10b314667853a7e1d41128d8911965bcaf84910e33c5489b146604670a12e4ada321fcbd2ca55c27c1464c49a93913e218c0848d5533e2a4b0951272368911723144f94e50c4ed3746c245730fe594ab95b34448d490a319e60a0e11914948c688a318250c6197d1062749a91b49d2f1ae2729588da8a51c4e517)))))
(br 155
(k 8 43 0x6b04da3210e6587724a4b41061066091932c3789196a2a45882f4a90c120c9b16525a4ec8c8cb10c6292e0b527c532ae25a2d4344b10b63144a56f123304c312d50d270c3246a28608e62c65344a51d2729f8cf06d0554a14a45c894a462dc468b1244b28a1a9245c928a89552922dc2da622321229f9494744b833c9113e5245c93133245caa96a2a24c491a8a12d50c4c5232be3049492f22e49539054ab6344c795f2926acb78cf11a25c9caae23ab987322c17519514a49c628a12fa23c2445735a575634ecb98cf312a894f27e55c5c96b2ca3066884b491564aa9451634945949f0cf05b4654d2721965549f96b2aed5858d2317a2dcb596518255cac9551a2b7832c65cb34b4688b145c5bd4308ca5a4c5351394ac0e66789896625c4c4d12461ac428989962a51d46d0728e24c8f921)
(br 171
(k 8 31 0x13a22e4741525245ed392e62dd175bcb095926a5349794328e4ac32ca12a60f60a71ec5489127658c6a91328428ca510226c1a29597a172678519960c54a4898ce0730d52a51b2cc1723792727626c429352344a4989862c628c599732b650c45834a5230c555270c54d445d493041f44a4c51861c4a48b91d460ca186093d0f22e493a2614c518c311a4f8508d151c4c44d4628c11662a48d2c24a53941c226b094524e46c979531ae9280ea25d1d1cf4a46f1822dcd394d2be4ac429611ae25692842a8e5dcac95326a4bd3f4b42265b8a30fa1626584498a50c6095f1455645297126a5349792527e4ad21127044d0713e9692714625c5ba624f4a295328e2369a92f2b2224909172d454d1f)
(br 137
(k 8 32 0xba8bd8910e65d4ae96f19e1065984ec832ba9892713b1d5550914d51b13e8c9651195245c49a8fe292a288c8975fc2cc4885b8e6236b888525e5343f9494fd0704f51b41cc095f2e645c4999f26a5156306aa324a48fad235ca392b23a12705089b4a4a2aaa13ea4849d554c446c49d43344252509721a21a28d91958d0725625e4ac2c6598e113233c5b88b0ce525552a62e53f0aa88518a47c4f9514d4a1830507286234be93f2ee93846c46a0e9d89db622aa6a9450c34c4b2898a46246b188d8a7262304cd92912626c4d49f3444ed2b2a645c464b1a5e4882d89891b1aa2943b9512924a48baf64bcd88d112627c4d88392e20e5b8284b95a4555451868e8d74b42362364c54d29256c4c5271625449e8bd41c41c85107244b297f15f4ac6b82329fa5a8e883a8648c8b94702e5074b44c8d723e51c8e8934bc46cb711d25c4c49392d292a988390209fa365949192b28e544a492741d3528a5a921)
(br 143
(k 1 1 0x13f)
(br 90
(k 8 36 0x9f057d314e47912765c4e4a31392cc5c58709f6052d08ea629f88312d27eb9898aa625d072aa56411609926a1d443ade0993546b0ce15c1aa2625ea76538cf1462cc0ce2cc1bcbb8b11c45e9830c22645ba7657451952276264518692e4254850528d529c378990b62a420cbd10e2cc678a32842ee264831724d46796f306142458a34b51b1311fc4f86a88551c2151d2924bc58d5b0538670de1d46a85327221c46a361aa4c82365387f2922b89b1325885093119448cb919e1064f85c9462b62de41a5a15261a4e8383061a1097196588991855dd552e25353b14d57453d2d46c554d51392ba604c38a329e2e4b6a6a56d0711b1ad48cb59352b64ed6f0d51fc4f9492b21aa978d723a51d610a9977356194b6a0e30cc688dac6172c197f1534e43b8cf29e26c4f8aaa3a20ead8a313f29e4d4ac89f2b64749dade236c388d96e35c4ed471071aa97850a46524498bd1cc8b92b46449c8d959112a2921)
(br 65
(br 144
(k 1 0 0x0)
(br 88
(k 6 29 0x2720d514621448b1a4bc9a89f11b27a5649793f58c2f42f58d0ee1d842aea17a2b85191e11e4583546d544b4a3250c958c141c41ca129224ca388c91b1664fd1d08e8971192f45084941caf96928a51ca48934c43f85b)
(br 131
(br 97
(k 5 17 0x13b0a716728625a5394f2765acb185391954cd10a9204244a149c4c46d0e660c95947)
(k 8 28 0x554494d1112204609792b2594509351225451b0e61fca289f28e4aca188b0a31612de2462f497a4e2de5393b0bd46cd11234f43e89513b46446c609523552d15323615312349d552725849e9821ec2541ec968a948cbcae249446c9aa32354978a9a7651c95a522360659428c89b0fe2365192f102274b29252f4b494311b29a4652d09698253497a8a2c646d2b28e0ca4f8a389688d49c8b12912d49ca3877276a8827460a5a2444a89f28a9ca621461194ec519832de3552d256232948731169f8518a784389e86712e538aa9468c8508a710e3684c49e93f4643386f26a4497f28a20454c3495924a6089f13b1829ca3633ca385389d28a4a49c89f2de50c488fe524b316325a31a5a46a9452d658cb293553c45806e8d953132354912f6514929654ec29d2f09da36608cf14f2d660cbb88d2be54cb19692ca514458c15bca389ca8652446d2b2dc1294fcd11425a44088924e48d1d))
(k 1 0 0x0))))
(br 142
(k 8 31 0x5c85c9421522b25c81bcb90ba9421743c8d54a49a8b714f5649c8b884d45b12a23cb9342294b29973065643492b2342de9c95129e9194546c2cc7f13930d2d1622c60a328e988d12725c99612950c6893530a61cac92b3729f8355635244c44bad22142cc214a30a325c4696f0b65851941c16141c989693125d45989da524646aa5a2e5550458524b9464554a32ca24665848c8c93b0ce619250e26893909a9792e450896a92272a2885234085464a113e58a0e1792e51b04da0e4b89311b2526291749c28d21)
(br 144
(k 2 3 0x27293919)
(br 150
(br 162
(k 6 18 0x123093a864f93d1b9554b08b8a6212e8b853965262b182e52323449d49094aaa12e4f8ea83817928d632624ecaca0e49d2b08da5692898a8e2629f8d7)
(br 147
(k 7 27 0xd109caf24f4348791355544d8bd0c16249793b4a422cc324a5244e49d0d12deb188d91a2926a8b293d25e4eca695913654451891a525c80f29ca462464e86294e1825e8c31aa5653109dac614661a3214295a0e45c49953)
(br 183
(k 6 24 0x22e11a131554a886915250ca784ea9251850972256ac891a8e14e3c91941ca693525254c9f8a692e14f2aa839891aa19c499652be50c57d710fe51c4d8c32b654c4f8d75ecb493b)
(k 8 28 0x4c45cb3e60c548af93b344c38970ce4f4e193529a27d1b27e5a4a487f08d93f306b08a897257c9894f06fd070735dc9107370c2e5b10ea24c61a7620e3f8d728e3548ba32276a188d88d88d58c9e95b12650cb089f186354a793b26a51ca49194ac41c0b916c60a365988b30645c46ca32b64bc464608d508ba363994d29e1fc9795b0a6a0e5194958c23cc312611aa18a193e51c6baf620e1823451b29e1464f8d52864bc6b9472d29285e93d54c50c9c93b25e56c619474a42c23440a9234c129a53ca8a362365087f1aa09ca7a53ca88a346cb913b4a42e54941c9fa46025c50a361a24a87514a0b946c2d2321bc5cd350b92746a96924454845c9188d91a3549110a14c929492d2464ad9475ec4da0e20e3f8c312654c79))))
(k 8 29 0x4597212e12e2c4911722765e859aba214554a10b34fc54c2453b4d412ebda9a0b91666593e8d86aad229a2e47f01153546cb18b113e194a79510e62e4ad94d25e5243a9460d1464608a30ee28a6241a5352a229ec08572d629eb989aab60ae9e88da861426188da7657c228d525e488938b90c1a4649ca127c20425c5c4a19424fa922369fa5219e4652500ea2849a89f46cb795b2ba4957513d2764d52313b0ea5bcae8b9a6a584429251aa56d8d0fe26a5192f464b4965292304a291a12e0f6938b925e33c9d813b2f5230bd2cc398c696e67c4fa365a4344549462366788d9721665a4458c325e28c9e96f24646a321463f85e87956c1510a35bd1b2ea70c48d9f4645c9690fe3042ce8c93d4c46794525e4fcadac6524ac9432ca9c92b41ca3817a4b96f2ee3545893b2c617a1ecbb92b2864ec6a9472fa9c8949422e4a488d48c8c8730fe5a517)))))))))))))))))))
(br 141
(k 1 0 0x0)
(br 106
(k 1 0 0x0)
(br 148
(k 1 0 0x0)
(br 138
(k 1 0 0x0)
(br 112
(br 132
(br 135
(br 98
(br 103
(k 8 25 0xab21a51d5709d4e43997313544c998891191064ac3493325a47c29a4a12b215a705892e2a629afe0ceb384d485a4a508a38524429850fa62c771424b8672ae44c25cb99851124ad5315714c25cb692b2ce17c899069780ee4b982294268890772c40fe3b9324e48f84e94214c20c4291309a0dc2989d12e3993612b32e55a2205b2c64188509e0dc118430ab14c319131624742b8998b0ac644c9d08525c2149b1773429284ea220b68f96e0660ce5e42d9210da494c1112214888a124c2660ecb721c24a558b72724bc8c9852565cc8984b82f93244c132928e6a989092621c2b8651425a815723e5583b10e398b754d07)
(br 133
(k 3 5 0x3049d25c92953)
(br 91
(k 7 27 0x4643b86b2a628e21a339832c253caa93b1575bc3687d2a629428cab5a45bc4294716c2688e9352c2c28418d22da146979632425548998232251caa92b03b9565845891d25e5cca48c32a64ac5b4a497330686aae96826c9d927434899192ea474524ab29e5542492b4cc2664b86f0da5cc3383330a14c3b8630fa44c4188932c4b44b5852f29c84e8a498288825cab0ab304969114942ac4e96327632d070a9a3a0a54b48e95630d1f)
(k 8 27 0xce28cd58a3ab655a0e524a092d1124cc4c88394a43899a5e304498b10ad8851264948c89520e1262f8888d6558b111220c1628683c8aa86326428c8506723427851a820c6118952ac19c6b10624c77097907434c30c330a4449c8dd20e2d851d5321a5089792d09aa4a08a9793928c4345b1a2156838a12941072ac850d619c398a50b624c418dd1122845a8ca14719c998dd226254b98d114a224a784710641c9d0851465b4a08608ae2d42664295625a32855a221f428c7326c970889391654bc4b55711d5545095d21a26c5cca514f24e838dd25d6f0559331610ab4ec9992f0ab0fa51a5a242c182bafa5e41735952d25eb78b5817a82378464a557412a868ce13a4989fa4a276aa8869072e66148c8214d45bd110ab1072751d1412843a88925c618b132c4851f))))
(br 110
(k 5 14 0x1ec4c96f2b6254b5192256858448bba6657851a4e2169784cd2521a5249d93924e1946894f51c6588f)
(br 104
(k 6 23 0x12f4d42ae4bc5192e2d2529130da64c2ad5b30a4fc3d8650e623283823caaa8e4e8bb84795626c0bca30ab2d43d9854745796204baca4d45193a5544a9751125649c99621c5a49fa161394751f)
(br 101
(k 7 24 0x1274cc0ee99b2e53c3f88314621a4997530a554548891860a314255454a66224c19993165f4ab89515630caf085a669283989d12a8f84e8ce0a494b2da53c8893923a554a6a664e88f92a5b89790b2c447d19049a1a9a896861a8247907)
(br 77
(k 8 26 0xe617a5e25a9d91d10aa3850a222d29a88890e1d425c8912565c8f2ce28c8588593a25411f24aa98471cc15cc491e2744b92f1465f43b8ab1625789692529a46455857b2e264be88730e998156a493a4d4b087530a4944796e15323c958830a388313aa996258c5589515321c51a0e04e982294b115e4d44a8a11461d425c8910a19c4c815e25d3324a6bd2f20e20cb712612eb089791e614ab8874340e22c48e93b28213c2c86528e3b85306e1566487b14a0a551c498530f623424d570772bc13c3f9621563e889304106588890f62bc3992e06514a9795525647c4985323a5342293a24a5488709d07708e5649d9490e255cd7a1a5bc8f8832321d45296e04d162274714e42da8692b2724d45948fa4a214548b741c2c42ad071071343288714a2744987b12e2a4a1125444cf)
(k 7 25 0xaf13258825c992721942996115e1622b8a916a224cf22249c0f65789724e4082b89a21a438b093a1568388f90d2226184c9260b2518528ab9772ce67ca796326651c93ac262c4b8b50c614c418b12322f4618a342c25c889075bc23241c57d6f2daa386b10e1ec368ab0b628c4a8558fe23e4e859192584528a91112bc8f))))))
(br 103
(br 87
(k 6 18 0x21c558928869422947713a4642849912325c26c890ea192274a709986b2e259caa8974945384ba226e86e92614e3384cd2521a1e4a5a3a0892044acaaa1a274b71252725dc2588723a192428672223981648111d274b3)
(br 153
(k 7 29 0x55860a3203a85526a5fc2988114a1644c94924a4592d0fe5b8c11268686505ba3a4489e96a14e3e9110c14ac2645a94212f2ac0a72dd2f2224849a92d1261e51d1321111654f11d5544846511d47c9593f09916e4ac753144e4dd055d0d26a464a51022344e84e9422ae2848983b0de5dc6e85323e274990a11babf9670f62a4438a70b62d4c90205111392742dd1d14a234238c912621c7f09629cb3)
(k 8 30 0x15c53a421421624c826428e869824d453aae4bc3051d12f4e4c52224b89084a085075304970dc60d7b12f12f4ec398370fa37488883855ca10761f5532c25cc1b89b0e63754b2f614c2c86723c25ca90c10a12c46d09914b3748396a1826489d81dd0d0c61ec4095308f4bc3985355c25c9b2222a42c8628ea1368586710e3245a8dd20e3f9130a70c116a4b87b11e4989289d999246628690760c6538a39264f43e8dd2ac958b30898753149094d16a2a613619cab14e2a45888111e9c92b0c5162508508a732448cc592b2de54c909132aa46456d6711251cb31ba0dd1163385a94e26c3292b0f60ce4ac810c5182cf91105923c126479662c40852ad5727647c4c8a91261663397707b21c5a8a73242ac21553485254fc20c0b21d49b11e464448670d210c26c8325cb7)))
(br 131
(br 98
(k 8 29 0x24e2cd352f6559650ce18c4bd432a624a4653f0aba3ab78c312f0974753d0ab2ae5a48c93b2ce27a9093f1942d8be8338a194e24e5997b16f30c439534749d09291107f4743b92125c730bea6a2de25d1d0b630c2de9c8e609755d535c44f51f12f09d0a750d1d24ea586651d01c4970fa55afe2763995f25e2b69f99729629c4749d28c49c4d8c32b248caf91924a28c9f93b58c4ec55c34885186338652de48c4e8a58a329e16c338b11868e8a5a3ea385bc8f94b2c654c2c8b5474a38a32dc12e5989b16e28c938ea12750c43897a8e24a9d8544b39430e253d1d4d458d1912556490856d2f2ae58caf94f4f448c8c8d88b149cb98a50b74eca18939231322948c8cb58cac9211d50d13f27a4d49c9210da1e42d9610d6194b79570e62944d8b506e8fe5592716630c58c2ad3f07e49c4285b28e1463b96f0e6338156518fe8e84b23e0fe5b8b08ea54d2b)
(br 143
(k 6 21 0xd25945896f2aa0bea76538598ab10a8e8812c21ac6584e96e1664393f49c2cc4f0a764c39864aa64bca381968e92752ca496f24255ca38a70c62ac9c93f22c918c3)
(br 88
(k 7 22 0x119434688ac94212355c4f4a18a526aa38b52422de8c925051d1d55cb492316a464908852b658d7f13d068afea392128663ca314723a9792e11e232494a31964580e432c7b52cb710d16e0c125e4945ba1a59a4e29624a5445451d1192469a92125e86851c51d2f52c5aade1424bc3d16f4e407cb792149ca70971a228c478359065585585394610647a560ea54d3f)
(k 8 26 0x2de8696651c478a19364b85091611e518671922a6595391954444453514a1369584790e256af88e95514a908dd16f12753ccb09716e978598a52be4d4909611212dc35897a1a25e2dd4716f2beab87914722c0c928c6925e5bc5091e2968882554725c4284bcb332cad81475845950d0ae5191d0ce4789724e3120a54f56107e5c49589b11e9797f1691924aca591914a51d6f0595472325183a92e5fc9396f58c4d52101991e2f97a0b492325d4724250d5312f28e1252843791912a49c51c92a1a518448ce4d4bf893abe11e51c6510d484a985f30c49cb5055c6712e4ac3f97b2be9e9732a648cab29c192538494a32ca888731161663f8c326a192a9897a3232c4483aaaa07f1665246198d14a5ec5aa4a2acb795305194e5e85190a1d44587351d3f))))
(br 143
(br 57
(k 7 24 0x870dd624608439125cc1356f24613a6193f05e04c8584085711d494c48c32aa1846884e92a37419492877225570ab896828d48595dc274b588911d32c478c12de3588e8772c4498598951ba3044d8991d43446591910e2544ccdd11c5249e8850ee21c4c94d25e2d48889d1a22ac6e8950c124c4bd250dd4e4672bc41947)
(br 87
(br 73
(k 6 18 0xc90811823752b29a166928624dd2c249464a722642724a88907a1d4a70b349c3749d06e8ce5583042f6ab87f23c9c8bb8a65bc5a9052cc4d89294e1bc9397d10a2751d)
(k 8 31 0x4440daa5626c4597b4bc8f03f88924eb79025d4be93f28242c5a84e9610d64fd111113453d1115fc8c88513d3741a29c9194b455c828599baaa84e96e2761a29c9112822844a97f13b5bc828dd32c1d43452d48c0b35bc6709d4fd4d04093d5852508713a374198d112a414ab12304e88932c9e815d234bc4953955c558430ee2d2a584e96e2ae24a4494b0ce48c9c92d08661ca4a9a06610c50ade0b48da3fa220b12dc5f0b70b62acc11611821b44a8ab49c25e5bc8924e2d49991129c1fc204cb0448fe29c8f095554196aba4a0864382a454c952043b89b17a29c670671b455c4ad6f2fa5557306593a9985089549c54d0516a13612a479190ee609668e83f89f8529552be62c1a899282444828c31825f4368599baab8872ee4782cc810f22345a8a51c448c8513f1ac0fe6eade2665587509b42c2049d08f464c9))
(k 8 28 0x1ba18621c898930a94cc3686f32c908bf96b2aa474c99131614ccb39531862244d921494156538854bc4cd2b08ea46375111333040a9274259832263f84f46291924a49d1d29a124688b7a929989e8ea11d112294439392cc6711320cc58584ab98b2262d54951c4745583f54c9084e5271569596e0255331163f8a511251c468b12563445e93a16e438831421944ccab92f2321949289999651c2748b0b220ca70a724c4d8c352c11216c9796e21c8888513212c41813d1124e88b49cb72222144c8d119cb9865aa648c1d427a5555320a4b4548990de49cbe8ab2c24943e96e12c3b897912998a111d26c474c31264089989992b374a989b29630c459920b329c4d8538870d61b4cb956204bb853a4e1271fc438ee3043389e0f220c6e91e11e0c90ce92832b0a55cc793d16624a1f9190de21c4d8851fc3a88c94a22451d2b08664c4449d07f0ea4f4a989d0ce65855a6649d3f)))
(br 73
(k 6 30 0x1464fc49c3794e444618af13a24e9c8579a24744d8b319c9994f0a722253ca386f1161ba3f8650e6274439892ea5acab91324246449d3920a25caa93523a3a85399224e65895aa61564188f)
(br 147
(br 83
(br 85
(k 6 15 0x7701c47f294b707f32c998d68cb4741fd2b0348bd2662844689527e4ac4193a5983f9ba0792266298517a4845a8908ce4f4970992c41fcc9)
(k 8 22 0x1461dc146414992bc968b53745e84e90a55c28c3f85849d4bc525390ea4744598a30a1ec4c8af0c94f4528791525844e91d2842947104e8a90b2494aaac2658658c90a312a324659ba0fa388ae09528c928bd22432c27a9c98a08d4e4a39412761a4dd0fa2257d0aa84ea72484cb17a1c49585919251c4a8ca4644bc4bd3d12f1baa1865a3225e6281d85726a2cc5798626a3d8918ca15f1434bc439210de1ec834944bc1949e85b12e6586f15b30a9288cb5a1e51d051a8e2f46291d27a2be3794358c4946ea561862cc4bd3d3250d06ea7a3144e44ed3d32c58830c589234bd4712f224265190dd4ac4348b23ab789e819c528791fcc51123860a550c59897a4630c1f82f87f5fd4709e28c379ad07f44c26a6147f5541fca386f57c1fd2b4341c444a9a2d4b7))
(br 91
(k 8 25 0x11d28610d18248c7f0a659c9986890d1bc5954f05e156494770772824aca505590aa885f0851351dca790d524c50a498a2de60a5a5345dc2943043ba1a16cc529a9e81346289d92d51ca892b185494294670fa2ad0d0a55842253310e0694ec95152598bd053cab3145a47f32c4085993d13d14f32c12c4496131451a3a11d585510752fe584448bd51c475391610714f49c8bd12a13c6712d1964e51309e8fe2552b0528c519c3787512a32c8e8b7aaaa4828c670eaaf832d3d2c49d08692332c958ab123254af)
(k 8 26 0x629ba2c21491434f4c519242cdd29e46412a339a25f4a30a330c58826a2c28e83aa72204c58670da484558a32829e84351d272254a09594cc26a4eafa1ba4345088b156b795e0672bc4745fc8e8ce5f43e8a1274b88972268588e8b258c42c83083314cb03144188596a4ec5583f92e5186b1522bcdd17a30c314cb272166649190ca4741472cc328c31fc4e4cb0c244c4587d10625c811621923153312a92827a4095b29a5c49f94f2965044292f13a23aa1ac2434b18bd10651c588c52241dc57828cdd25c4ac9d1920ee3145e8cb4cc8c94f0af2249e91d16220cc1)))
(br 151
(br 87
(k 8 26 0x55c8e96f0a713a16223ab989930e3045295f2821669592d55c2c28e899182b494316a256584a3065a3a4649282351d29c608a55ec29a53919142374c903a88126a32ca88c1474ae92523244846464864aae4ac36969112478731022ac374bd9352753f4f4a585382549d1a28e8b526a4942943f086ae65883b8a74e53312d0d114e50c0750dc9d0ab3453318249410a3a1b45a89288f13a1cc4c8d12c42753f0a519c970d11961869e88ca725b82d87b0b31fc4c92b13622c2194316128c5a9332423128689cb3e48c4749716414a9592529a4b50b)
(k 8 26 0x474598a52de5b91324a485572ce1d428ca1a1a6286510204b4c526668d1d0795fc289412dc418b127410d0ae9996e1463385b29a2040f25b8c511616e3393a25a8e8bd142a384cc43491a3a2d4b709996e9c88e95625c3288329c4f52b01f54712a5044496e4742c867256478494c52662cca38cb4fc49424a539572a23f8a510a5bc8694725620cc90a391e19425a464928a151d0d11d2042dd2b0b219c12e5fcbc883274a3865919286564a092b1424b50d09596ea888ea724943298a3249fa9626625c92ab61922ae4ccb32568582755711e4e473))
(k 8 37 0x9da4a4cc888998164870a111a69cc999d12a50c9d85710d2cca708127ea38434a75fc28643ad6102b08888ce504a30b329421ca92de10527a5fcb09332aa5194128e2a452a960ce1e84b0a31321662195e18a28cab4ac2bc2a49989528c3b9552de53ca58670e251c9d90d2822ac4299222228222249453a164ed63152324558b32de4189989298a4ec8694129e52c315431522bc55aae27e4cc96a9a0c94f48f0629464483b8ab22222c548c9166254478af3040a70ea5aca31562a4b793f1669593b11e4cca388b12e55c608c929a4e8958ac9533065acbe95529a24aafa7a56ca793b09951cbd899ade27aa589596a504609574e4554cb))))))))
(br 135
(br 134
(br 103
(br 131
(k 6 23 0x24a284528ab0761f43d8890ab214339351192b44a810a55aca464a496f0f658c731471a420c5310e56cc18b714518cb985b)
(br 146
(k 7 28 0x609491125645645558caa825ab198551c4481dc63304428a12c25656b0a65fc2c47b3261369792b12f44c4dd8109718a0b125c98a5e5749594510e14c9aae628e498b08512e6554648dd2261944a88919c16cad96360c6acb717322e5784b55525e44c1baacaa63144b5411995c455cb71894c46086918109bb02b18dd5e4262ba9921421a496aba2c6a4aca25a12f4b54923a2929a9314cc15f58d6505b24cc99492a644d21)
(k 8 22 0x4197b06618c9891d2925cc584959992e6524c50a092d29244cabac254ca3919242294ba8b084c88c9063b9972f230abf87d093224464ad1333241f54912d44d3b304484a99592921cc98a6e2624eca98870f64dc899330c12bc39ab628e4ecac8732544c43049b45c54c56a6a3745081dcb70bc89d4cc41982284bf8bda6e14cad8a489926a1d4b28a10850ee5b9372f2898134c113a4a85b91219c2dc4285b8a526c44cb0833a9248495896a325582dc8512e3182649b5cc4b4a13142de5ccc514125c7315716e2844a9132e64843d87312e348608532e62243d8673242d8998b732e5fcc29372b645c338a5182578224971321a4b9844c972841cd8712a1842649b0da1562260ec988ab1064ec4c92e3242849b27444c8c98216754c584a3a26338132b2a2611c298630474cc44c7b06e2d89995325655c3384309b8b611ccc92b262504ad897192b283711726caf2b52f)))
(br 67
(k 5 25 0x4944513613aa08ab0ae47428c892c61cc998a110a25c568a9a0e464c51261ec6488398623c5e8af)
(br 98
(br 91
(k 8 20 0x9944c851464e85924a0854bc1483f24aba92d04ea263c85a4a490618cb994a0f2368bca3213a2924652d1342d251c831466146188516c51c20d871a40fe25d2f0d2225330bfa9255cbb9272ca4ac9b94f0998ee60ca994f12ea085b0a4a762caa092d25e25c68d5713321420c3b0b29475058313b04d5157358454c3589d12e26c8c97307728d2115726e49c9093344c306a0a4a1121dd173040974cd1926e614294412262b4298770c612e419960f232d07)
(k 8 27 0x2923040a54bc9909224c4285ccb092f294264c112644c5058532c4bca1048a5e5683ca3a1462649a8ad1492acb10c101143c89d264558ee254329690cb2044d8854bc2651323a2b4288934cc07728c659531734bc8993226c499330ae47525019c9910a24cab0ca5a48b91d24220ca49132e60c6518d11360a456af225a53ca285710a6148e9210770774bc08ab08ca28445d2529e3754915a2c83c8ab146838528b123a19458c9b0a32ac504730b12b6b9828d2f5e4a98930c7a5e305334642b46086d0d6194a98830e61bc2b9070c10b12b4418c619c898810f2274890cb28e1543397730c97))
(br 58
(k 6 21 0x4c5691ba2941dc4788507f294368d112f26c2dcad0b71ec2dd0718607925aa38c312f26c488dd2c61b4972c46484cc9b2f426c890cb154338b48532bc49921)
(br 77
(k 6 23 0x17a28c568a48344770268910fa11caea922ac8f092a62614369191062b43e9072843055f51c465791120ba0e220c2f999226604ae87b25a4b8f22641463b96e5889512619c4944987f12a4dc4495e0af27485)
(k 8 34 0x12d25d2f0a158c3c8910fa32c14a4e82b49d25c6494903d82ad2f1615049d8914b45691d1464e84d1415e44b51932c5a45785333632448877146264559372840a35a49d1f4274658a21322f83e8ad4953309715ac284652d292634509752c632d6b0ad132285570a48922445696124a1f45246912d2643447923c2dc1ec588af14a156409250fa4753309a324618fe2f23689a92541c159232658af0861bc2887d1862ac4186d1322b483962308d2818492a8e17a4b88393a194ae85b95a484b11354bc579454c425a979612e21b43e8592ae664b287f24a244349750f2264bc82f5714cc8b90715e2dcc10b120e55c3c8c111e15a579121171126643c88e95e9284b93a5a4ab8569333043382accb11e16c908c91862947f24c1124b92a15e08f2c2519621e4ac8cb2de56c4949994510224cac87b2a63f897ad2324dd))))))
(br 136
(br 133
(br 103
(k 6 21 0x3d85692b12a4944dcb523216d331315ac26c4e8c90fe4e450ae6136ab8929ba26e464c505692e548628ce08659cc11631ac23212e4d8812b42786710e3743f8c916a3146309760c4dc8c89b20c4dc53)
(k 8 33 0x1eca2952244a988514653434893132569210659528e84d942494274c30752f42651907927ebc82a5671423f8dd25c4649c8792e608c1984f0ae2a4418930e60fc2f82b0a619c4c88d10221c648c31ac1a4ac9191323443c8c910e54c770a915a374a98a123230c3c8d12d4025d375953f1372746587707754c9587110a1829095a13f2b49b0f21860ca54d4528427456b2a0ea2caa9b0a1312842a4ad272ae83aaea2d45c49c95923e54cc292a1461cc8f94b0fe24ca98c113128a56a3a15a2dab29612d21fc2c98d2b26154d161139534b6af209b1963aa3210a56c4cc750d66884dd3f0ad56cc184b9861a2bc8a2982132a6aae06b2b44a8cb494af09a09b0e229a26ead95a29a4a8a68ee077515310b58f64e8aca7e2a64dcd12bc4185190e0ee8c851ace3084e4ad1023748c95313a2324d8398a217cb48519821a4c5))
(br 103
(br 110
(k 5 11 0x2725949293b2ae6242fe998990d29b95b095524648c5)
(br 98
(k 6 20 0xa4834a3a4ac90834a4a4b43045b8871022d45692125ac48c49365e49a94d12e12e2dc4516d08a5e49ba72136102268399260cc990ab14b475190b712225c5094906958c1b93f0a621c58c9b15c2b69691d1335152f)
(k 8 25 0x2c2579371025cc4b89289b8af2543e8998792dc6043c8633041f44756f2ac9784a96551424a99ac223a15d1f12f0fa41c8f96f0a62dd930954642ae5bae615e509360c65a8584af2765ccab90760c45c9283d85b284930b19362dc8313109fab6a293b0d2614b390724212695834af209356c5789b5843882055b4948e852c49839aae534268b586e09e9f961272b2907096936b7a6e1365b82de56c838e6649390c64acc18391325580d6339262ad1f09326e47c2293b0af4742bd5b1362ac318b70ae298989250e25b4dd83734e61c474531022c2c0827ebfa9a2628ea6e13926ec08ee0a65581ec9725a534ac9871262ac298c60c6134a29251325b84d9315bd3309fa664c52f02d94d142a28972f21f44888e87b24c97871464156268731324bc1a46320cad)))
(br 150
(k 7 23 0x2b615356cb68619832ae2a6a7a72644970d24ac9998a2bc9883d85f0e2c487905184296ead9350d24aca68ba9650fa31425cab16d3045185f26a99854936b49590970c12ac508c31361342293527e8c85849b92e9284b84c8b4a7e5c4dc8d12ba6a49aa662b69c9250b7464ac9960c50a92b4a996b272464565252ae19c970cb20c4d92615a6e88f)
(br 174
(k 6 14 0x15914525c549535dc344dea3a13f514959192a612e8e92a2ee59ca4aea12e5a87f1752dc4fca6a6a12e928dd)
(br 98
(k 8 22 0xa9a7e9c89d136264ad87d0a245c8719620cb78c129224c9982342b9175145688c855932929771ba1549a899aa62c623255a3a19c156908c12c25cc4182c946374228a4a9a4cc5252522e0ab3051d0c12b56509b0e6374998a4a3a20c9d09913a32ca10990e2132b183991d24a519864b815a8392522e4391d272524b793310632c498c11a42429d92b26a4cc9793904b89918c9d0ce12f0a34e55b2664ac929821828f88c8a228a2c6558da182a99371372c2144929351612744d1452325a49a9612722723391f344b7)
(k 8 30 0xe656817a2542992656c50afe524688a284c4970e21d8b510e4647b08c926344a305147b4dc751494d415c4b97528a9295e0ad2bcc1050a622b4ab04aa8a9782b87b17c0a6a663457f18656cb2953132214368c14dd1f06d26265c3c8a11865acaf8d134660c4382b55c8b8648751322a43c92b0920da3289d156464399490be344670688bb92e4e8672d655c928a3106134438ee05724c468c306d10e5243c88d0b2579190e22546884995b2844c45b0ee13554cab0ea4780b69895a5d45e8439361c421c671821dd07051531292998a311e3048395b1865b813a4a9490fa194c78ad2ce1a28e98127e6549a88ea322ca9284ea3e1353320e23ccb09893a1ec1448f96e32441c47ca154c4786598620c5185096a30432c4792606747c498a991e58c418a325e1ec6191712e4d8fe09d4acdd))))))
(br 140
(br 85
(k 8 30 0x4990716e13241c2fe8f92525e0771cd3b06741cad11f2dc2dcaf07720e5099e58c5185692e3440b71fd3332c4d44991f28e19e8384991e524b1896982292928bd09692e5d4b186d34423caf04f0fe1cc51856ace194a1133182428519132c61dc9293f2666581ac9749c0e2518830fa584a692510a264b52c41a44e4cf28e4cc978a6a7e2725196301557f0a6ad93327e19c3084d12a20c8504c8830be33c8e8ad0a61843c8a511aad8a30ee24c5354708a07d25d991455e4369333046941cd4d0ee8f89794149450851c970e612e4a8a31260f22c43791d14224c6515a20c0ca4b8ce3323b92123e6583691f21c304329251964745d58325e8384d5334acc5)
(br 71
(k 7 30 0x13f2de16ca588327658c3c99151cc191316e15454cd122e5894509696326245c1391d09e5041a97524a0c4b10f217c5e86d0f625ca299632412d0ae5884bac241cc68610ea5f54710e45c25cb726223e4485099628ca287b30c3386195e0b0a8e28cc397510a2bca996249493058c51a9220c3a92d17a5eca989322ea38672ea41c4b86d28a2dc298af3042846592a1622bc929132b42dcc38b195351c6899720e494b792f22645d5b)
(k 8 26 0x4b93324a2342691f17a29415a51cc50ad33c8b8a492d22e2f48fab64944a96e14242caf07518a308838a122447c5e85f14252442caf12d29292899ae612e33c630bd292b18509862de83861a2e4d845caf12a22e4d8791865245e8a124c41c2dcc53442d454c679132b619e4995a21c5e842c5351f2b45895e15e4e45305689b42c7b0a287b24d33085a724286293928c0a51128588eab62c4af14251c26c9718a4fc2b657a825245253517a11224cb39352824fc8549433c1474e4971362a65785789a568890972c4428bd5f428c568a15bc18a4c8ad95a1365093b17a978494a145c0ce4da0e12e15e8f89294665c3589fa1624c3f87b30c1464b90710730cd11cc13f25d0b23a1ecc39170a660c2949310649c6090705792e6183a97a0c542ca32921fc56cb70ae92e2dc62a6616e8f8474974d4cb)))
(br 144
(br 110
(k 1 0 0x0)
(br 133
(k 8 24 0x57a4a10a2646189d26c3049318b24a54c54c4b99e30c54c2044ea8a184515312da2a6678658ca1d445c6b07b26c2a61ed7323e5fcbd8a7ab6498bb886578a2a4e56819644a8a2c42985f0ea26c38946097214378990ee4ac9691f30e49c4992f14613a6587320c2b65791727e53c4e97d24e3f81792bd450a295ea092d4949f8a99314e456c9d11a24a5a8710af25c2f256afa17c418c317a43856832cad13628cb185f1024bade2a63e8514ad19e1963896930621433d5318212e4488709928c6184b96a2c42b465314224d1)
(br 143
(k 8 25 0x514931255dca798b0e229a15e928830d667ca7aa65bc494ab0fa5249d92701564c863315412dc33c47a2609295a23ccb96524e2dd412fa5bca49131024497309288325a5689d30c30c5b8af32c988969a20a295e304b68bca721c4aa95a2c44194913a32c9d8928ee28220c4494933c988d12269b9071451562949387726e153494be8b52621d4a28ab2722c4af19644c274830c308f2bc9884324e1dc4e92611e54c498fe13a44cb70a54b40fe5b98a13927e61cad07724ccb9311532bc8399e9a8275130cf0578ee4b423c874945b8ab91226a1f8d10fe2055307f5cc5cc8998f2d662c55a7228ac38a9ade2a62bc498734ec15e9a9ab33a20cc389d2965149c93b25a9b8c30c341c9b)
(br 71
(k 1 0 0x0)
(br 101
(k 6 19 0x264b7833a8a1063f97325e09d25c3f98614a3985b92f18696856a7e2c68388d07f44c56cc114924c264609462c412e8e95525a4fc4b5410972b4928b126a4bc8395612e2aa6096937a2c4468ad0da12e839ab30e4fd39)
(br 98
(k 8 26 0x22620d5b14d226122204368a520cb70a61cc1dc6722e2b6978a2ae60b2264ad055cb718c898b194d29241873162234529122c64d8c304496e23a504978992ac4e9460772dc6790e27255c8987e2b658cc19131344dc9591327245c5b055946272338339395342988724c2aecb97322e92842a0e4d4282ab97329a4aca78474a296920eb18a9a7e61c2ac3298223aa690a13726a3ea5e2561825a48529e2829f94d2a64bc3f09a16e1dc3f89a8fa2d8524358e3a9a33a7620e28216c9727e5358506718228a5192613f4e51703baa60b60fc9b9461cc6191309a0b52dc6090a5745249ca8a292b181f4a315a4988ea0eb78a093b09ca8227239881264c489aad22728e8aba2e24aa48c3a5e41ccf16919924a4bca095355ca68d14b565)
(k 7 21 0xee2a44946520e4bc5b92d08ba924ec9c87325a1644c90a2bc60c55d172564c4588abac6049ab6b68b126e4b53b1551554dd1d14154c55d2f08927e89935065c95a8ab689ba6a30455c9f9411522c6ad94b1821a43288125a5352512d2724953117d2aa8e84d95745c2dc96a5e15619c97a0eb283b95b0b2a6e63cc093b15b4b55323a2a6a6858d5b2724bca9a8a126958ad89320456d312bcad)))))))
(br 103
(k 8 24 0x14c4192d13a21c5a9491521e4898930c920e2246089d0252dc4989ba2e1e45492d26c5a48993328a644aa8930b132644d491125cc4a812ea98ca26e898ab2721063b84e8a62264d9332dc2c655a4a2a683819cb4a0e524498891064b4438971cc5098a0ca3045793325a24c5a8734c4152325251134c4282929652fa5bc9d9352ba58ca9af261c262a693a24a6092d18a262b490714d26255889a5e22624413a978d2214378488b7224b18224974942dc830970ae1948715324c4d8899252c618c4384d32420c489252ac1bc5a46d1526084486d535610a11922a45852d1644942dca392f2de574ad94d24a89889a6e21cbc83995e17b274ce9794cc4a82ad6110e41c4a925302318a3839b8698847d132b620c5a8951532664d48f913495ad11f179495454e4ad)
(br 133
(k 8 22 0x81304112549391bc3b88d1552744c4952a606f4949b14526ebc8b5131266328505252c2a68b097d2660dcc091f10a49c9694b2a6514a694109b4e5691390448921142c8a90eeb085a9254c4a11372722b6328b52a66884e8b18af26e30cb482b49d4c407a5090254c224c15ac2b40dd2526c2bc30c57ac24e4b49536044c432d6129a5a5550ad18c4c4b08ad1391d45e84d9822c4a30c315a2d4588b1b125e4c525c1965685796309a1fc2988725a24a518632aaad89298212e4a9691a2314690398931a230caf1e43042a660ac228c988b50ca5a4c9)
(br 98
(br 47
(k 5 16 0x24c8d0ae214338279025044a979112194348791423325a987)
(k 8 32 0x1dc12d1fc9d0f229215b504558812ca4b45a5611494e4850f20bc28e2d88e4b9332dc0773043193a8f88d09992e928930850c115625c2149d097194408a69250414dc4f0631dcb71394cc8b87f1264d8730619131471fc558c125c37892b2e1cc46851c97254ad98323e4cc194930971dccb0608650b226c970ab4942ac770fe32c39962133274898651062542d8b11a40ca66497a925a8a113909b2dc328ab0c10c4228d10d20d14e42c935142224771025685585582c2c1ab651c41a5a26cb98a38ab58c5254525ca0828e56cb58c158c972de1fc308d12241cd330a4a6ec38558d20b64e94608109b13725ca295b146282244a393a4ccb708145c8914d0971949a94111a2c44d8b56642dd3915624c12e5049995b22e1a43b96e3caf20852dc5688d12a26c8f84493a49428ca116a2ac8709b9462ac968c11442de47c3f9562dcad8aa94613a4483c95b6ac2ae9bac62c6b898713930507))
(br 131
(k 6 17 0xa90ad11f11e5495d2c628c9d0a930428864aea23e344790cb08f47c9296312a304568762d24dcba9672a64bc47cd12ba514938ad5bc47d5b2e223e1426188f93661c608cb15356c51a7213652467)
(br 143
(k 8 19 0x1310b726223cbd935224a48368a481bcb730c4984e91e19c4191265879064d132dc9984311e1cc648a91261fc509360bd9354c4c094515aab9a217c3324dc4089515a524c5a6213654c18575332292a689b96760423c549532b62f4791812eac3912928296584ad96f2cabd85113a98a720f29686484513a2142a87510616c224cb04295a09b0d6449754943f93331a2f69887516232caf0af26654c4989b2de4a840a4e0a624c7708f2ac156338b12dcc1)
(k 8 25 0x55ca48b52aa0b24d53124a292b19870509363f8aeab62722b42f88d1461a4b096334423c23cd11e424a6181496e344890b72d261cb089b0f2368156a49366086895226e152609961374e45e4608a90b12845e8954944dc0ad584988a1224af156a689289d9715852715551c12eb0a5e2625549789380dca10da2049292e2442c947182b094d0932242f89694609d25cab32c2a426a2c4a08ab4e4ad2de4b42f8989466885349d24a304aa87512f12f4e4274cb09328c97139164968ee0ee2c4a68c109d22432c931fc2aa4943a95a18cb18bd25a2626889b21c2624e955043ac2549252dc274608f202699724c3b93525e504ad32533))))))))))
(br 144
(br 87
(br 100
(br 110
(k 1 0 0x0)
(br 71
(k 6 27 0x2da4a68c0ad5bd173165f4494a726e4d49fa3e13d5bd7311624a51873246272a1853a9a15724ca69351161dc9b93625ea982a6a5a4a4643aa0a2ac52c45aca47429c304ad0f688845c89274b190d)
(br 136
(k 6 21 0xa72d64fc548a30fe22c46885216274a994514513a9781653728a8f80dcb599e4fc5a9172fe1fc4688526c10d2742b8852a642c4595a4cc8fb222ac2f8a690d10a234a88b34944fd49)
(br 86
(k 8 28 0x26e55ca69352822ae8b83f1461eca191d0761cc869262ae131594348ab92621c4496b272265372b64f455d413024d49d86729a14a97892a320814951f181474514ab96307750d1733c10d2329992693824c434a99129287329e4fc26897afe2ae8b9431455b4358752fa09ab78a2a728588291d0ad99e23a98a2e49c979910b79654dd0d13347ca693a0862662ae85a5e21c6189315521656c91a4e2b633d4508712424633c438932b25150d2168c95110d4f420a999194fc126a293745ca68328c347ca7)
(k 7 25 0x12523e448730ee1643a848d5723e2d4549350892149e94111a24a8591d08919c53d170cf26ea1892ad61d49b04950b26c22e125204c13024d84490a19c5a99e2ca4693523a2a4529274bc2254d09287726c8f9271568c8514ab93d22e5fc9993f2cca312f27442c14a24e1d9851365052514b0992869998111697a1a4f44cd3f09945c4942486f12621c4693f22e4dc5723e5aca686529c30539)))))
(br 86
(br 103
(br 155
(k 8 23 0x34650cb19332a648cbf95712503aa7248c968d263c0ca349452461ccac9021242b8348ee29505098a0a8e84096e24a132a1a1a0dd1a42c9252a24b4ac95723a204868b71824285e41eca18812ae1d4a926215c50c71414529452b6564b493d0b2264286a09054348712521a1814346f10554c55d1d2d210d1bca70a22042b853af60ee55c971ba0525b9122964344c89728654d2f08293a1cc2729e96a13a1983a89d0e25a4650374bc4fc571ba0d2869230b2ada4349f92528a5442113d47511)
(k 8 23 0x296195252b64642164153f25c1346f034a7e5391d14316e62c53a2e2da888889174bc4e450c328a70ae2cc919412ca8b8b72fe53429d2f1794744e5051394442a69d98146424cb690b2a656c8891916e8fa8a092a32144ac91f14e1a53f18253c408b70851bc8e94308293a9c8a1a2e13a97882a22388aa94314a2244bd7b10224c4389785b0e6ab84d94365c224c115b2dc6051115b1bcb199124a86819c4f51915b51499126102328750931344285714e5a8dd))
(br 133
(k 7 21 0x811bc28a9392b28247c429124b447c1124e9271bca904493a34819619d4547c730a187b24c4084994e304458a519419644ab20b61ac4492519629c5912713a48ca688f8de1c45393226650c918b325c2a4102aa8a5224538b78ea9781dccb4642b625c9192d1364640665284b8de4aca7262978c109d14e658ac8ca4450d08729614eabaa624e09a9287125e29cb5)
(k 8 32 0x2862865142751131615c598c12de14e9c83d8e21cc52ccb0b325c52850d7b24c40a2e23aa79252560a7434a194d26a494268a54cc0a345c45d2314a224599412c64cd3d1332dcbf93109993a4c44492314e4e55705316e82886aa212729d250b750c414c14dc5145bd1746407b50c9696323223c5993325622e4d499a4625a9b94d1869ea7e2aaa9859899899aaa5ecb59592b65ccd492d0cb2cca9aae1865386513f1825e51127a0890de6588f634053414988aa9411bc5395b27a9b8aca8a444968654944dc6586566c4452b02d2aa8b6304249a9414ac92505b6241646f2b64f54d04e93f27a494b31825346595b26229453a7228a29c47a328f8dd11f09a1946e9430348ca538710b25a81ec2889b1524e4ac9411554b44084d1a24fc8c96d23e999a50972942753529a23cc292533262ca89450c32e68b9371ba2d52f)))
(br 110
(k 1 0 0x0)
(br 142
(k 6 22 0xa489e85192f45c659123045485893516a234348a910a4f4c88672b65fc5393133c9c899a0a53445c51a160b593a4494949c8888b88b96242cd1)
(k 8 35 0x9d11f4bc9a9532860ca4640538fe4656f28652c5a852a8a4951713120452d371652aa5b4658b53444643a96e0d12ca4942c8b11028ba4e9e892ab256ca688ca8222e49c92a764d445d2f15654d390a75fc5450d04b5234345592527e4dd3305927a2d51113922eb185393929a444b189b196495050688cb2da25c4089b2621a21d41785f1828b8a724a2322ca7222486825c379c529e19459a1a344888cb24a9795342c4641c44089310a5144e8671569c911166678868b113a54c9b82daa220a998cf0cf0ca88893a3225a25e8691113733c4f4678ee4fc3989b1024c829c9910a8f83b90b16249c3a8a313224cc11571534e497859a4a4dc8891a2662228f92714621cab12f11929cab8ab162494a890d26e4782749b9270fe298b12a233c158130466acb184da4628c2d8b52dd2b)))))
(br 147
(br 83
(br 177
(k 6 16 0x55c8c829ab795627541286564bf9071ba4d427462a3a27e9d9170cb2ae2f50b12316f4748593324a23a46464a762b44ed431252f50d)
(br 78
(k 7 18 0x2fe3f88b94920a434a189ea0e276a8ade44c414a490d29a44d5f1430713148513d2f441d3f1232824d49d91714a4144297f049314a891d32c474b293922e2b683a5e2ee25e2146f1ba3150b0534b744c829491923744192b085966314a48c915a8385ba668f88f89aa0e2244184b95a23e64852a762469793325623e3150b13b13347c3d9231461a49f8851968281e829107414a48c943499)
(k 8 30 0x32c4b8ad194ce93b4f43f9990d26b48e9411864bc1ba6588542c12656aca0feab824d3f25e2ccab8c315d451624cc17a85862aca324988931625249993d09712461d4307f55c24a3248b2d24c4ac94530620cb28b318624c899990de4f44bd0b15d0d0658ad51416c930658ca92819d592ca1c41583f2d256c658ae18cab96b16e30c9991347c1965948f8c925630ca1a8a1d88593223e4fc60d7f0c532c10d2b1661165b9572b61668391d08b20e374ab83496644c2cd5b1fc9788685e9169189ea8624a5bc86a6655824a868cb10a24c5eb0e2164594d27250c9995b0765182cd0713f17a20c898ce48c9d95b23a434ab9432669b8214ad2921fc488264c52664f46484ba4a5247d1232665fca594326a57c9fa6e2fe9d8a1a5e45c8592b0ad4746e815c890ab2645a4910a32b455cbd12623a6589da922aaa1a1a2a551)))
(br 110
(k 1 0 0x0)
(br 91
(k 8 27 0x12e9d91d4344349109245c5480ca8e8568ea8689ca465349d941091a7a8b9990b35f49b83f8891bc4e44490a29e9a8554ad0de2cd052745554513925e464418c124a5149b8ad29441465a3e12f2cc868ce26e12312e568918ea4e91744c24a8683e93a5145e9460524868b63887d1492623792f2745a86510627a4492520447c5190d25e68882865859482907122b792b27453d37266aa8aa93908432c3711725e4144e899922328b2951146ac8bc8b486f5551d157344196aca1a09d32ca504ca1a2249c83ba2e9d8a0868a1a8c82b6aa92b2eea290d52426e82a3e2728998a11f1652949994323a14a4b882a4641c4dd13314548bd0d210e5986592211f19c488c525620e8e88b0658d24150d0714bc5493a13a17c3e88528cab)
(k 8 24 0x5693a244858a51862d44bcb296663cbe89e97a2de899251460a33142d97d28a4dc328892861a4418ad1664f4056a8a628b7a7a4b843a1a58c528a30874dc21d3f12f0fc4bc1f9512ac27e438ce65842ca317c12e628de83848c8b93a4bc929415242b6bfa7610b13a1bc3f87b2cc428b524a2b44c8a505942f98a2043388b1822745e94941c3f94613aaf8629561430bc931dc16b41c9193522650d4f03b9632b283ade17c16f1dd07594a69411074bc9f86187e16c45cbd1264ec8596228a8f933))))
(br 81
(br 153
(k 5 19 0x29410d26d2f20aaa8b51563448e8ac949444a68889054e49285aa565b85b8fe3245693f)
(br 133
(k 7 27 0x65a2e4c495939182474a692505a53cc58731024444b820c598691324c48ca8a17c4d8d10e21f44494329e22c1d4811571dc588a70dd062a725383929644430c991924ea0e1452724148e8692ca1dc98a0e45ca192b1a22748cade13a498bd1194b453cb794b12e29e9e96b24a32c5e85f1634c4a092f1264b50d)
(br 73
(k 5 17 0x8945c1c43a8850da2946090523c8e9191171cca18811564349589d)
(br 98
(k 8 24 0x8688291127221aa4a6e5b8871051222b4415390e62648e93d164524b295b2c6264a70b722410a5b8fe14921a9baa24fc1964b88d1224ac5149b8b193f5953911d16c375511234f4274558c11a21fc3bad21961fc8914f15914eb789cab610a9f87f2562722152355c2d4414dc86e8a72a22349292b0feac93d322304594444e4ac8b51564f4b706f25e21a4b85f16e1fc428868ea25e5593283841d2f464014e2c8be2ba6e58c5683f1224293d0ce05392e2d5370be2651127632c2d8772ae57c5b89e84e4a712e248851621d4bc9590cb16411a32cada6e2dc4587d0a4568871324646f0224a49391825aca1a7e32ca58994dc2d93b0921dc5b8761fd17)
(k 8 29 0x11726e50c08b94e2f53f2ae5553729a50ca79190ad125324658a5232554cd94f246304a18aaaae53422e5395b286534918a51821dd3905e20c8f0c127219c45943474b1a7a4ac8684792526a5545950d1250a49374748baae5349194b09aa6e42853ae623a48d0d08f24a5cc609392fe1fcaf9592965349194922ead96227a45c8b15f0b55bcaa91919c47488a8a1175bc222b297120a50c9a9594dc1a5452e69f827a53a6e30ccb0a723a4449a925192514bd08f1374d49194d22e4744590e83820e58a1a5b82148f1ba5588106911726a594aa88906a58c9589da862de8e8c129a53c868a508926a2649c95f16f45ca692b2461fca593f03a9928894928a294658dd41c1bca494514a4ac9c96e9e88520a4e84793724a4fcbf89aa0e3752f)))))
(br 153
(br 57
(k 7 28 0x1c424a20abf8bfa229b94d2b44fd3d09764c4450d1372243b8888b7aee9786a4292829112462149b1112ac26d3d1260ec43a6e03d95a5545a8b31629b88d1321fc4587714c448599af4bc5649ca3e35e85aae0b4b764e53728248c9d9353525dc4dcaba7a64c445a71371dca685325e42c20a4baa64344dd1d3144fc869254646e99e344cb8cb)
(br 63
(k 7 22 0x29c4acb712658c4d85b99e32c9283b90219e4b82dc811642fe4892b232494c389311133c1366792e122978489965589592f136cb88f87d1ba16e6292f1a2464750a489918a344659052ca44cc4a5a4ec8895113624cb192507533d0d09e8ab98a67a3a0773045a8a90fa65c8f8933242dc33d1127229c87)
(br 149
(k 1 0 0x0)
(br 103
(k 8 30 0x13727226eab94d1324f49d95f099049869272164408a525c488b51c49d89d96e17ca485949d44c55d3753c4dc9c94927657ca98b729a5389c91324655c9a90b2a64ecaf94d13c4e5250294ad2aa869494bc5b415d3727a2a45a94926a0ca9284dc978c51361649295a8688144412eaa93b46407629c4446525c2f89b8ee224a689baae15a2c69b85f16eb795f0a64bc4dc8892f09d92e539494348c8b622247424ca794109755cafa722448c888a5e4944655304baaa2c4ca94320a294928c5136164a4919434ab0609314dc4dd5726a4f49d88993f4448c94d2bebe88ca3e3246e8b3)
(k 8 28 0x91a0aa798a4d4a694327a4c45295524a08e8e22946285f4bc929494342644b50513d20a534609490ea888a504317c4346310d2cc2a51d08b3456f10d57c32c4d9620ea3151917744c54d1f11f5f42149d91923a58c8291317a2268f9125b85b85b98a61c448cb23e26c439631664dc7721624c2aaab96f25a13c659432fe464b891d21a08b2442dc3d8dd2b45992308b4e44351d2a29785f1321bcb193729c2246e89b3245fc8888716626c298990f63044094326e4bd3f)))))
(br 159
(br 75
(k 8 26 0x2ca56c4e84093913a6588f16a2726188893619624c548b51ac0fc7f0cb22415a9e9652b227a9c8dd23215aa29492fe0cb2b55110a27aaa89eaae538bd0a183795aa28bd42c2442248c95a4e44786958c5149ca4a8b85e89321626cbe94d2322143a9622aa50c919194bca98ab0858cb11158c61821a86628a909122442d570cb1fc30c5594e1112b49d0ab24a3746887f11234832c730fe374448a7286b98398ea2164f46097324a1654bc8599623c2b49d2cc42c6192523232c850a718627a374c524a5cc98955166464448c62c4444979732862154910b2f5071132924e4595250854d4d387b1554b44e5632d62de8b85392555c514a4a864dc4e455cad48c1a449849aaa4c44e525232525051194bc214274a742c494d49992725a4ac94905595a194ab9231262443392f28a62a22374cf)
(k 8 26 0xa28278932b43889d194448bd0e62042d4cf0ad3045883383e93d1432b44e51925e48ca72c655867888885122538c12342f42b5111022ac2187306524c3d92f1323044d88532421cd11ba09115a58c4794e374cb0bd23e162678dd19644c6f092a3e23e959390a62643996324615c589132321ba5bc4e95110e2d429c7111214e6286190a8b88ba5e14e858d11362723d8648989252cc6e99e22e2cc3d9732a65345592b0912565cc89aae15c618b121647c3a92613947ccb06299e2c44992b0fa224348c31962cc8f982166145594c48851968f85993a4bc26cb12b622c2449c91154c4457109b1ba09aa995b3242956311f42c28a3190b08653a0e3f937))
(br 165
(br 149
(k 1 0 0x0)
(br 100
(k 4 11 0x5390650c408732ee434a7867a2e37433c9b)
(br 75
(k 8 24 0x16f0929072de9e8734dc2c55b0fe088ae226eaa85ea3a32d3d24a8b85b87f2ae4946194d4ec4948e842a0e9788b8c320e65c219431171bc5b8ce186274544b720c2de37865a5e46430c428b79964951711719653815a97aca60c8b9192ae56c9e94329e838545711322745a88332e26c6884746f2b442a2262845c9798a4dc4788e93d2d2534478dd4444dc4f51725e2dc9d9821ba348929629c84b49b95113219cc513a2c44194d24a50c9312511125e83843906314a998f1ba24c45ca712f30d0b15111141c9b8935fc0230b60fd4f186495372864eccb8315390bd41ca68bba86b782a2a1a0e4b4a68bd27630c9294e20ebf8515171fc26c61a16059a9e1cc1f9352a64ecbf89d4dccb14f63d630a708f14e65cbfa8a544388318a729a5fcad9315bc3988309296f08f545111593144153930a5545891d27a5244484da2e14e49849a629b8a791142c514a7b2629e8c8b2aa611126c9da5e374cf)
(k 7 21 0x5548c898a0e5c48e939067a3e2325b95710744486a5e2ae438aaa7a5dc23e67c3f86717a5bc969368582dc9c906554a88b119e464cb90b21a5dcb891d60c23e444b753c20e19e53a16b18274cf24a42c9d8bd11d2c4be8dd45c2dc4bc9e99e5441329ea2e27a5e81bccf25a21d0b12f32d4314325e25ea991f0e6b98658374988ca33c8e94e43493))))
(br 103
(k 7 22 0x5220d111113153701624c9881052b4ac8b715650d3710a47a1a0dc264a50c606953c4da4610648c6292d2624e4bb93d29a5955504f49d1c4a4a2e1634dc989390ad4144995313750c9d856a2e2aa5a86296215a54a3a0348c6224ad132524a990d04da22628ab162534c988b06e21a2ac158891161194e08327a2863ba9e29ca992d0e685843882ac64d49d94322e26c9e8398834448586713d18cc994911692856923222978dd)
(k 8 27 0x26cb71112a644d3d14e1cd370398dd29e5bc6593529a4c53d0428de9188eae25fd0705696e9d8538fe23a5249d8b52da29c1132c4529891322aa5b949272b791124a25aa294315563c6584e56f29d3d1495fc919712c68b80635fc7f13a8b8cb0ee4b4a193d26e0a744c4d92320e1369b94310714e618830b30c620c4d96e20e3988b5bc0b65948387760c6189b2b2264b990d15965c05e2dade196c98ab1071fc64d3b0992aa2745591d2d25652311650c45c63106a798a16e21a8e8631864e42d87314e0e65149ca2e9783f8a799629c588ab21a54ca188326e4989e8ad0b31c445ccb2264bc539252a63750b))))))))
(br 150
(br 130
(br 103
(k 8 24 0x18aad8608b725c338a7166214478af0d224618a48c8b88526a20453a7268c8995a12e3e85ab2213f5c56d1390c55847f0ad08104b95a50a729883c844d391648e8af2ba1a48f961624a284d9132da1e45987f16e644988af26ab48216b691f16434a661332c25692b15e868568af1530c515e9baae272959891391fc2850d0c22e299a4a056a6e8e9232b62cc3e91f0af2c63049ca2216b30258ca79392164743c92b1669b8f62ac2b48f0ce17c4c51309991f22612e5a8492c65688f28e4ac338914fc44c5796e1fc2848b0479332b4328672569295226e4cca591f23a2cc9593f1422bd49)
(k 8 31 0xfe1564dcbb99931e2c2b29892825643451113744cb72562222aca30b2ac65c59114f5b49294903792e8b855a8e0972445bd4715a58d0d2a66287315e1372ee534b4971262514a094b22e58cae951142474919432bc3989bada24e688294af4346295328e8589b860a8a58c488ab28e2164c4a39112924943f8d145ca9a7e12729c29cb0a7e21ca494f016b49d6f4e4a09712a230440a3a44c9a92b222644c485b932434858a7a8e1469f94913f35216e4e54921a14451ca5182445173144ac9c96921a55c4d9432bc9d0b70b32bc32ca6a4e48c52d6110a2641665b953156958658e616eb784c959152609251614fd1f0c123a284928ad0a495915229cb70b72bc8e87327e9b9474cc2ae30492a3e22e9f9371225c49c89714658c8f))
(br 134
(br 140
(k 7 23 0x5c4a38488991460a30a38ba5996214b51cc52dc314670b118a3d8598c214a5544888b2662c53d02d94e28c5995a14a1864b8b10fe16e5983a9224d4308e2122478b88b10b315a9e95e28e6084cc5b33c52c9ea1697828e3aa5e584ad8ad53c1a32e65ed3d2ce0916c4b490b56c2456d0c55241469ea764d52f2623046794f28e8b893a5614b5c4b79a511e6d4ca8af2162b65a4c18c333654d3530a20ca288544445d63)
(br 86
(br 204
(k 6 19 0x52c24a23c5888b0e25544193244ca794b1555a5570af2262444794329c52d4711128c51c3792549c44c5b8ab99e30c518b324e97849c52c938a345ca0ade4d4438a528e33cc5)
(k 8 29 0x4c8a704bcab932408931552169384994e194564852bc0b267a5619ea38910cf26e2ac418910910af264a71434ac6294719c29c8b0858aca4a578aaa5e2cc6096b2221625194745c26257a960a504a60455ca187b3024cc5b2bc29c8b29614a5189128e43833d3725e51c41913182a78194a18a52bc8f0990ad8991964c4af274488a71691329384c98a116a388f2962c4b71432662b207b0d2b8961262b493b13351c5885644961c5452533c10632c928b62d29989998a22c5c5932dc4dd8111330455c33d376c448c33c998c14bcb3899a6ecf86782c8319694bc991a20f660a8a2d20c151ccf1366cc5a4af2aabd8899412162b24cd2f0dc246ab93b22242c89ac60494bc251631132669ba9e52c488a30af0b12645b8690994c44bd6526a15e85891a8e53d2705cccf35e24c5b26e44c4456f0c532c59818a962de5184792231e32c494cf124a78c11592d261cbd92716652d2f45c97))
(br 76
(k 8 29 0x419463f88f1566e94f1a229452d3d1362840a4a7a1ec2f8791424d442a5e1bc6e93114a17716230d3d2625b9250c326e85a4e1624f56313624e5588f09b52ca7097051a164f4cb1ba5783c8244a512e5b95122258c558539ba494688a12629986e98205e29c8890b162074ab84d0b71a24946085b22ea396308214c12e28697a4e3b8731361229983449128e4bc8b8c315626d3702c4771332c6539ba3045b85327a26c1fc211473444bd1709796e4942989b2765842d94a5184890e22e51d4f3140a520c5383312648d570628ee4449285d2e622c2aae218a208470be1ac2687d11e2842989b03caaa9999e22216324e629ba0be5b9332462ae444998b733c1ba928cf16e4c4489332c46185189b3042c4608e623d2b)
(k 8 25 0x932bc33c9d4ac5e8a518a5ac33c9727a19ea38609220fe19ea396e19e4589e94723c658b88b796e53cb193149c4aca30cf07951d170505712452f08588f30654ca796f14a4cc67ac22c25e8c155415332c29d2f51c4196b2c2058a7a1dd271a260cb988724a26ca98c32ae2cd0b02ca8e31449c2450b1b151ccb0a74f4929515c412e28c9192751c215510974f4b70cb9961ba9388326214eb08d12b64f4c7ac6216142245274ac25e8592b123494ba95e24e4949302152555c5b99e10a2566288b90b58c498cf17a88ab214609109751c3ba5e544b70c527a1baa389e94e8b8a3826cb9ae22149a94710e48a66266b192513d266b0851cb72aa24c4e96320c0a11969e8c528a5d4d69130ee214a5a5e6a49a94324a58d271472c2a7826e4bcaa92e18ab985b8ea2ccb094f55ccf0492bd49))))
(br 137
(k 8 39 0x4bcad2b65044292e1f49e9632fa294558b118a534474c11662642b8b88ee26eaa99e32c624b496e0cf2b62f462881156234618b319619e4e8592a64b85f0fe15c97a7e23ca486790b2c61dd1913d26e8b82744e4cf29a25eaa8b52169f85f23a19ecb86dd1d23254ca688ca8632ccd9392a2b3812e9993d2a288a6e23a464770a199eb1ade05598a374a98732ca2cccf19c0b73149e8274c527a8b92e18aaa8b0a663064bcb7a6e2e22c493216ab82445491716a1528e97b29232c3f95711e10b33d1925ca98b729c18a8884449715a12f444a70a650caba6619ca49192a632c6188f16c18a1369e8992c254c55aae2dc47533133464b190b22c2dc499060b0a666788f1161fc4191716e55d2513d49c2dd1f)
(br 136
(br 103
(br 87
(k 7 23 0x142264284a9156274b493126a24d2b2721d42ca28a2cd9726a584645812a44296302526413a1d4b49355c4c997b2c6b58998ac86e2144bd6956c214584811644bc9ba3a0b69c8494992725a80dc691362b8128b51cc03b275370521945a931084ad0690e622c4993313a5c49a83d9326e80665093a3c919)
(k 8 32 0x13f28a564a698310650c9b82c2b895127a45c6e9252322c6ac92e0f6458a18dd16f5c49293d4ed8913756c5b41ba1a49b9432b48c83d9822dc4953b07315c9713720d7702864e43b88516e23cad8590b655cac98314324cad0ae13558c834dc970ad64ca78672e615a494ad93728a2dca783498a8b87f59426e2b5712725ec9f8630e61fc2a44c93926e5397342c50c50c92ac216c9ba5e0ad03b53c3992f0be134a91064e43c9910fe3148ca3a27e4f4a7a460fa102574092a7e2457116a0763992e5495a53c1f48b1ba05653f2b571062114c51614d422c0f65692e4c84d8fe1372a51d04c8a958492931142d68488f246533056454aae474979350f224c2a45b14e999190912dc478830ce4e4b31571674fd2b))
(br 142
(k 5 18 0x3146a4c48a72e2164388751022f45b95e6146891911e24c85931)
(br 65
(k 5 17 0x1712d255c688ad11e53c4e85ba725188b24604b96ea586888f28d2f0f22a449919)
(k 8 28 0xb70b298a978a705ba7a534a19692b6464989232764fd39009993a3295a4d4b48592b25d52f1bab893124a4645a8852bc2b45b8d613916e1cc4f55b0a73746656109923c165512b43e9192623a815e4e43c88d1165a4ac8aca8a5d5710fa284928d123259c62a5e858c290b0ab314988fe2b2314314b72d218a9c85b95a1352c2b886528a1e49d0b70a4509192444e45b85baca0dd4dd3324a4c4ad9671520a718a9b98529a5acc795d2a62669fade22c4f53b2ae1828585491e1fc9191958c2d2b186896311a594459192b24bc9a8753154f0518ab264579892ba272b492605927e30c5588d10e5186e8d22b2cc84c9262b2a583f8f226a2748593f2bc3154f16518a9c95715246447a561451523445e99b2ba6c4bd9574f49295129e56c515630e620453ca884fc9c98aac8629321e4548dd15e4c439a6e06e8b695a9c8d1139314a289117a9e93a14653c47a565a517))))
(br 153
(k 6 23 0xcf0cf23a32c518b714e08e18416e8eae22bca89652ad2f10e58c1568ca8e12f465432561564aca3a4a42c32c8597128e4bd451522044e8a1a6e55ca6923)
(br 177
(k 6 21 0x42c4e8d12622aca48992862dc62a4e4dcb796511e51c67854416e53a8e296679912aa4651d24e56c5254515e42c4ca2e4fc9e925)
(br 170
(k 7 30 0xaf464439832b64aca69392864ec9e8b714ea982442cc2ccaf1fc498732861166786792e8c8ada7626a9588714b4f48f11928c25e8c98a514474b0a4e204ab95111f28e33cab95116e2d69c8c310249c438c50d12324fd4545cb284fd452865349ca1625e585250b314749c3384d16e60c49d3d3565ec4651f0e62324f4af146594a89572ac49c5bca48793625d4c4a2e4e8a194d28e9b923)
(k 8 19 0xa38549572822d4a295329a50ca3a161e4978a48a315129ca194d3225843c9693145248f04e48b8a72b4a48852461a4a687925e23c9a95e8f860917286194559910fe23ca492f33c06f28d4926e4c45791f19e2a4b7098a1651ca889111628ca48b528a48c6286292e6889c84b8a1a5e4fc598af16a678399264ac0af52ca393f23c22ccf47c2c46793518647c5992b2dc2d252a2e23e8584f53f28c28ea694325625c4fc658ea1964fd1712b28d450af11f4752704ecb72163046794922e494519355149798a093a76628b708351cc191d15347c3985895e12f49d3d12f28e21ca692b10a47447d35244294a32ad19))))))))
(br 130
(br 143
(k 8 19 0x145126539a32a25ec495131522d4998b30a715a51c4591d1064cccb18214e958c308308b2b42749aa622f64085b1612b25442ad1329a3048c91d51c119534b34ac55c55d6f4cc16cc30a70a88ce5997b2aa2a420d571821126893351460c315134dcb702cd6b2622ac459964cc204998c35346485387f15219c55a56166608959321864cd2509d1612b4558a92322144c98328a3245b95718d4957b1452a25a4538569254c49a8991a24644e8ab24caf1370a7514b489d0ea1526092b1222ac4591328e9f8bd8b50a72324943888d182598d10b3204474b7065276659a311630c19c60cab4d507)
(br 133
(k 8 23 0x146b282b89d1bc528a941c27215c6f166568b2a4a0de4941e88963c29c5f18213a658658ca14640832c1d925132538d1102294518c11fc32c9fa2e2ca29c8b2de037a62838910ce1ec4c8c50cb434528b527e21455cad0a129c31e2b48b9966092525c15a27e3289c8ae5394f24c24a272bd8a52ba11255577246262a68b528a182ab81ecad32c9fa6e29a55c65a9e1394dc92a5619622413728ca895a32c4fd2320432ca10cb58cae85748149425c3a88730c2043b0ad142328328409423f8918d60a295a166bd88d132b287f2d25745195724d610ad13f262328b514a1fc4c885137284a70a2aaa2669293125653d0d0cb0b30f648c1eccb13925c9f8610e2568850f25a41ec659320e214452aae09310e56885194ae8649124349d0a9344af)
(br 98
(k 8 22 0xde53a0e2d44183f92e14c2748388111213a4b8a511621caf8b51865085095a0a3165284a1a0ea78438a75a4294559822662728e9251865b85845928e44c4494d2822653f09a94e2646088124c25c1dcb70a329c4e5351392649b95915a4345052507f16e838ad90d27245830d5127224ca0abe2722ac4b9234fd3b05847924645d3911744cd68b09372722ad250ad43417d7710d30c2dc5847f21a4dc8b84d4742fe3391d22e4ccb785b95aa099628e57ca09331062b4a18b708e956234b497719645c6195f4ed19)
(k 8 25 0xcb0a74e4ab89915234437486931232494449872c62cc508cb126568b529e2d2196554a8a625749a85989a262ac891a8a4ac3c94115526a4ac495314e4558928ad28424d1912537450cd12bc1961412b4af146214ae93512229c9d2b25e49d8b309a93a8685f0fe2728c92b24a344b7093089aca4745b9410ce20c5188b2c6658539411966ec2d585256344b1aae123266474cb27213c648931424e89c9251022d4498a51422344b8991a232cafa7650cbb89295a53c9fa8e24a23a869450be134a08752322ac6e8cb16e60907))))
(br 134
(br 83
(br 91
(k 8 28 0x8e93511d1969d827a658b114a1e56126254444a464ac245070751ec7f06f26a8981fd5f16242855c7f2c2514ba96f52413a22c91aae51841c58b124c49a85714a4746186f0fc4d445891a3a19c5188522630c4f15f2f42aa9e96928eb281fc4895748ccf9c329664cc181fcb2ac25ac83afe157554a314730c898ad56c1511e47f15a44d2511d50c41c9194311655c4f49123a2e23783fa9228e8c91315a6283f89107f51c519252564c48c91d15a50d330899165a4ab931089274a483397a17c112aa850d69246a482c8a22aaab85e94b14970da509917c5a5311315ac52445a3217a17a178cb295470baa9228ed2931594474a39561494f4988de05a523584c796b26a2b2aa9252ca46416d43226a393b1e40654f54914a4c4bc9851325643c88911d1863b88517a41c5193b0794642329eaaa2ae56ab6155119524a2ade12314a458ae23a9e83e8aa23a568ab4cd2f)
(br 131
(k 7 25 0xfe0ac8ce58445a762765e98f13a0cea889d8fe2844ed630aa95d2b25a450a5e6492b03aab62d2b794b2c65451d13b4d53d07f2142c21fcb7a7aab85e8a317c4bc4f53559408c21c4306f2cc5182847f4ac28c9911d30c10cb595a628ba8792fe5c4458cb24625e569634c455cb18ad27a25c9588b0be2f42b465a5e4744bd311551625fc4c931256474648851fd0b03faa25bc5285291d4bd49)
(br 101
(k 8 22 0x4bc9191716256c9d8a5a321e4464a1a662d2ab8b0b325949a95f0775446e9490590fe1ba0ea5e8d22144a8459622c2b583a93d65c5084b87f1e417c3c8932644f41d09791626498963465470951320b22aa4c92e184588871563745084b8ca258559512ee18625cb316242c6e84e9462942c46e91623230c670b127a1a485ac6488c28aa85515e12a2453d46418d492a28e83d85848caaa28cb58911264b82d89e12e28857a6215eaf81ecaf24a21c4991319427a5788710a44c48931126528aa8ce2acad)
(k 8 29 0x8b4bc2449d17a122a484f54918415a12f4ec5987b2969e95d2c228498945126baa325645d44bcbd0995244bca10bd5bc61851a3a59449ad215a2f50b12f1225885184bca495f28caa8a54f4324aca7622c568b121656d870b2ad2564338978c2244851656641bd631331e427a2756f5440ec1343a8b0933232aa8564c92668582c53d30c08c971194c52f0dd23aa88650a1b1e294b290b2624ecad061a5e28c6e8a12144cc792bc14657a5625e524525190dd264529130f24acc505a42653d5245689a84e88b2feaa84ca92595610bd2ae988988ca3741c44c851892174429130ca224a11131e4146a4a32978932c65449d95f51c2fe618af26e50c99945157544af98f1564ac6e8b08af4ec51c9598a28a1064294a193224508952cc126418c94c4564650a3aaa276584c92b4584338a32565e8418d4a8e56c3d94518a2866e93352525))))
(br 87
(k 7 24 0x47499a864d4cc9790fe4bc554b12321342b4a52b21e41e4a112b494a48a49ba15a5243c92b2cc0f2599821230d228c608d14f4545330b156c1d47f0b22943c949262494ac99626232c9794919c182494a492325e375331426484bcadaaa32cac97d182294b48791550672b2224bf96329eb08b4aa24cc4994b1d4664a112532455ca2a6e1961e5310791462552b0ad3450b)
(br 73
(k 2 2 0x50d4f)
(br 94
(k 6 24 0xcb07122c988791824ac4290b19220c9d042ccb24ab097f192464ac94f29257d070c21ac32ca109d29432cab09d28c2cc9516220e688a186f21c2c43f0b10a128c5f)
(br 91
(k 8 26 0x1c4117286a491d0a2978b12624e85f0f25441495a49893309a4e95105247f27a3283b0be544912b2464558872cc3582cc329591fc378ab0f20d21943792e464609251f40ca4b84893a448978b22a21a44c8230f64743283492e4189289d06f5a45291928c1e4a89a22a232c3785923a4283b865a923383c89d2625a48c8ab13253c51a5612f12e588850ca5a410a459372629991907e19cad0690f24a81e42454732c8e88e897a8e22642aae0a25688e8520fe5948e8c328628c5686f1595f499a762b2694b49652fa4f4650b0a765d4a295d0be50c338ac8de214608aeb1e53d1914523a54434ac695d294295691475d492a9204aa765a4838fe494429194acc5)
(k 8 22 0xaaa486910a284958c90c9304514284b787f05555c978c114a0d255cb312f4642a28599683858a8e1829988393d524970cb12a4ac4482cccb0ee56d0714a264a19330b6464428c91e4050a0e58c659662645693328e2949708928c6493a13528c3496910a4eca29071224749e94329e4bc378c515a45851c7f29e4bca18a127a3144e83795a28a8c933256324ab13d08394650c898c316616cc510a0fe658ad19c4d42cc4acc51922b4c791d10b1664742753518363c64a9e839430c551ca493321c10b30418a6089d2169792e58c2754325632432d470ad21c2a24ba4a1494bc6709722d17))))))
(br 140
(br 85
(k 8 27 0xb704fc6729ccb10a62cb08ad24a51429d1d2861612265393b4bca785b8de03c96e2de6583f90a538c915a1bd5b14321c29217ca71664c42cd25256324568872869984f4592bc6086594927e50c5ba0e1425181690feb7a7a27aa287729c6088513b4cc41ca2afe13d16a494a7266c78a329e2dc5792e06729c13291907214998b310e3045185993b28e0961164298225c568a38ce5b80b24bca74e48e8ad14620ccb07f23a4ac368a3284c50970de41c438c910a244608a315e5e8598bda0e2dc2cd991924c4568c128e292304989070ce45857a564fd1f04887911620c6494e2144ecad0ad4744387f18228c93)
(k 7 20 0x5998319215f5ed3913b22c5048ea6615a5652b2d64f45ed4713d28e9f865a4616b32d1715b50c15e9c9435244f44fccb05986f17a32c52b3222cb713945c32d4911a21c4fc9711f2bca18ce27e27e5e84995e3d8a493f23e50c61a0e20e192ad9430a74cd2512b19251c569070c52dcc1))
(br 87
(k 7 24 0x2f29b93d0eab097504d514aa92314514529e4ccb195b362214608a2ad6b091732c5ad4d0c916628445c652c64cc5ac7b12e53491a7227a32d510c91524e45092b5bc50419561344182b095d2e245c95ad28584b9621961552a4a59452d218656cd78932ae48c8ba7a4ad0b2f24cc5554d10b10b4e4bc9a22165884ba862de5a52f1233242cd1f16e4e842c6191f494299232861d4978b11a2274790a293aa48ab)
(k 8 26 0x27a3f84497a2d2b292b0bc98a2caad85c53d2ca13a3c8ab29d2f05594e2f9990c7a7a5854f08914f2ca629432ea66454a6e2c226ea796919617ca58bd27a4ad0b0a198a6ac548c193d42c8715b07954491937216bf8b493715129c549622c22c49b8ad98a5bc5e96e27a2f44088527664828662bb221c318c116610a304538b30ee1a221460963594a8aae14e9d83c93713a344b114f32c314538b32fa4a9ad15a386928b70a6aae9ea722de6f429d511822c4c194b16e50cb197f2aa6b468937525070a151ca0893199151286628a8ab630451828e0fe9e9665b84e4c528c224a115a50c498979963441fc5b8cb15531432cd10f24b850cb721c9d05192e32c5692542c25cb145c9983f8ad21651ca0937102254628531860329025bc098551492f4648b111a284544870a71831fcab09d13d0718651c42cad2824dcb31264cd1f)))))))))
(k 1 0 0x0)))))))),
(br 118
(br 87
(br 138
(br 112
(k 1 0 0x0)
(br 137
(br 116
(k 5 17 0x24e27c79166584ac9210b62b64b8ab16a2a69f89fb362944fc8d1534b4564b1)
(br 104
(k 6 16 0x54ca28a98939532ad4125a664be9330ab92e9481e54748c4a4165412fc9a81d48915a47c294ab17eb08e316123e4d49687b10e25a329051321125f8ad1365c85485c93e4a49993f34e0fa5f83e8ba48cd5)
(br 144
(k 6 14 0x12515a534af95b21aa089295916643458486a92a38a4a46282bf8a3959246b98a296b10d24e704b98b332aa3a5208d15b2ad4127e28aca8289625fc9399b1415ac514a09492c24fd4d47c38d35)
(k 8 26 0xb188712755422cab2be2aab58b311e56c2e5610b911e584ad9472be5ad1f0b61495843e8bf12e28eaba7e087292b0a6638c61c999452ae868868b92dc434919793542922a4178692242c81524482f17ac284306258c7d1023541e4a4a1a11e918a513e0d64b8a3b2e11a21a3c95a12e598a38ab0f65fa4a14914a408591851f46a8bd15226c5fa5aa082ceaf93f24654c2d9932c6674d396b1322bea49815843e8bf0a4ac2a389724e5ccb695129a9a85c85ca8208526a3ca1a2822d85118d1940b95350d5f456cb6b4a2ae96851ca4a1a7049a94d2a24b4bc96717211c47ac221a598a68b3a825689987d086aa89995724eb58a89572da59cb597334a5f4aa8653261a4d68430f64cc4f9611472ac61a4a09b6ac4789113e2dc1142d9564d496aa626a2b505030a4a0dc5256b0e316c5b8939161dc9692325d29))))
(br 147
(k 8 24 0x1251475241a2a49590a32ae558ad179292244aa88d13e5c89695728e94aa631e2e49485e30a56c2b58321c49521032a8a2a65cb461552cea995b58c5e4bf14518c3445c9aa29669c909290432b65dc5dda70f652dab32e0f6c188b4dc28ead83c9534a49aa1a181292a69252b2292a0a662ce23ea99510b958cb594b1621fcbe88909b514e908711f266434ad0ad0ca2254b0d6354c310d2b62a656828d5b2da54c469632ce8886894526658c969475544a5411aa918e3)
(br 162
(br 134
(k 6 22 0xaf94d24a644d88a5b726645f9a92aa584b19335045c9372a22be2fc8f9772c255cc5833a962ac468c32e62aa57c870c638cada722a6a484f899aa67485c94d242918a597918960517)
(br 146
(k 8 19 0x11e11a2942b89497a524ad08d0c426cbf08d0fa1e48101e48f2b4590590ae4f8a984b08f4a4908a31662044cd612925e44b9112241024492908d2b4ac8bf10c242ac89c91670cd498f11752447caa88f44454ca394d59c146c796615a5282b4875042b444a521414a4bf19460c468518ad11260c791554cc55cbf26e3b84697935414c1655329665c3f96312318c5289f3062463e8a32ac1524cc4d9212225043f8f217aa984314a18b48ccb96725c1029196b2ce5583c8d5252518998c630cd1)
(k 8 35 0x5b4594bb9712fe584b59633265cc42c8f524998e32a62d61e4d298b2ee60cbe9812fe5cc6a95f2a255cb19592225343e95327e56cc296d20ab389c8b34d4a087193334421c23c9717e45c3ea460b6a722729096b5248295929a5042e4a0a6a38d7905693718655cb99614e49f8e32b250458aaa2424d4a386ecad16662c619a336651cc093717a5c4aa8688f2a0857c2c8a926e4ccad17a2666894d56c4e4ab13f5e4d3890aee14d4fc9997154c56d49062c875dcad97329654ca69471473552347c5345594928e5f48289f14a25c598bf296554e9123266222448aa9d24d529)))
(k 6 27 0xa4859a6a5c9053161f4a3a3e55c3554b2fa42c47d5324a5445251122e4842e49b85c93706b23cc2aa65cc908d5136b18519562fc7186183c92527d290548e31aa3c92534426ea0a1a12274897)))))
(br 147
(br 113
(k 1 0 0x0)
(br 92
(br 81
(k 7 19 0x9f18b2a60ec2683683b1fc2388893ea788b0ce0da2846a8aba6a68c6157708710c748ee292434525352242963c9a20868f221d451321a43d8689aa4cc509350ea8f88f8534143543e8754f44d823e949331a24d47911109a2249c93d4148695a0a611127d4f23e2241e87515a4144d8a11d22aa3a53d13d18452cd5139434b5)
(k 8 26 0x9b1832b62fc3c88d27a65c54d4705e0d63f8a626e45c1941ad530a1414cb879534ac9511c23441424d8cea6a9494103d94b63d7f1053a45a48fad699851c27d8332e56c6893d14c4087f142d283d84889917e22446846886298a15e414c4d41d8891ec888b521c47ca082a54535a504c18990ea949091334f414d3509f434d191122c4cc86ac630696869d1114926cb483daa22fea08b527a4d45246ad112669c8359394141550d48c0a911a2442f8a7ab6c996b27a4dc4d97f17721ccb8a69572d6c188b14cb195629e252aa8591794d4b89591321d4568872662524d54915b4f45a84b4b52aa2fc9aa120ea469631a209b5e49e90926a27a5a8a0ab2345050b511a4142d46d28a0f62aa1a29a4355104da8a5645a83d88d414b19d28980f69ca9e22ca298f2b248c9e8a7a5a25a9b96b28247c4f5132c626644cd109108a2045088b10e47cb1a2255cd5))
(br 116
(k 6 20 0x14d14a25c5a88d1420c28ae1f44514a12e408b38ca5c52914f544194a48894e41941911f09b5e49da5a0450ad5245286d11f5ad290ad2042593927622c119a30a65f48713358c5241ed1f48426d09090a8a52d3d)
(br 104
(k 8 29 0x26d6b0a622c4a5490451940770fe25d53114ab12930c15d4f2ca2529e85eab64e49a810a8989b4a5210a7a5231855a965549daae21c2ac8288728a15b55d4f2aa4f44d9462929193315358c55cb1a6e15944c2a5692ee64c4c9652c655423e2f54154c9e8c5a920aa956a9a0a28a318a0881152484c30534d430d371374cc54d3922e92821c919532848f89f13215313e48c6525a10caa94614528c928c658c48c971532b69b8519360ad1943a92313e298298432fc6e48f96314655a2218652c8997f13b15744c3f11327c3b8b5aa64cc9181e4870be484aa83e8fe0fe4c88127a5189484393229854ca10f21869091327a4cc918a32441e43687d0a628ca99330a12141e49693d2aa4cc5192248c4085597ea08519332469c89711314630c1acbf19c55c4b8872a4d5)
(br 86
(k 8 27 0x29a2f217a26ea688950451475155545252924e48b93b2464cc2ae909252a60a65493d2725f44e55541415ce102b9692825449b957085654ba99d2aaa68918c35e430a5d54d282664aa94526e704a8a921412925a54d48411d390812fc5354b0bc92e9e8ab96d41529012e2b88994248c9eada4ecab98b0926152934a58ca89411214dc284c5a9216448d792aa2a692a6a0c352c9d89ba0a22cc98a3306604494810aa56c9c96516a0a6aa8a98ea58c3185355329e2925555b2762249ba8a1292aa604c18912da2d55b48d1114d2b607b12eb495b16a27c5f91f2ae5549da720f6459831570f68989991a5dcb2846af229a908a993930c18489a4a0c6495630adaa661cb290528a918948892c6484a30a33850d)
(br 95
(k 7 21 0x53535136204298a4a8a2ac6a9372c63844f42854d28a3552109ea52849931bb26e9996b1532ae8285b4d3a468882c86b4e45344e5330c628a54d1322e5dd25089899a8ea693710907e45c44aae129604d52ca52c4e53b24a3849089084d8ceb184cd4d48d0d)
(br 80
(k 8 22 0x5dcb2a225aca693718354cb186191f4eca38aa8444c34dd41226146515052664d426d2d14d2ae848c287735452c90852466d1322e60c7b2ae5ad4d2822ac9d86183d9855245596b54c5551105d549084a593548c65cd50ad9132ce504ab8652b24dd4d0d2444a29122aa4d44d8d518651a5228a0caa98d526a18ca88525131dc4c8a90820bc53521090b1644453c6352c2ac9b0c34dc99a4a031e45c3e8429329994b1ec529571bb51d4d08930c9d8692428482242ea9997b614b396926a1171ec2b9364dc90a9a1a44893b11755c828a54a416d1045a8a5276a6975544525451494950d)
(k 8 24 0xce2348293d24658cbc8494654dc4b55515242494917048b024d45190905314628e829130c64ec67113484485852c648c2b659d3345c55d511394a42ae4e46702d29a58c4092128c298631e454cb1a4a86849446a1a4247d03184c8a65acb51021443e8b205328a92a2209496b54c570854943193727a1fc9097f2c617d58ca485321a1dd1322e5582254d2b21a4469ad2c64b49093728a2b69c913222494b58a906634e55c92a2e21a358ab02e5dc97))))))))
(br 156
(br 113
(k 1 0 0x0)
(br 112
(k 5 12 0xad13e618c793b21666d3324211e519491293a44ccbf12525c3a517)
(br 132
(k 7 25 0x28253459d3308616aa393b22228c2a55914511b2d51708ba66aa8850b5414525352a611e948948a32b245cab11b2aa5649f88f2a616c548b22ae4a4478ab2b6236b092e1664a4bf0c629a18145c479612aa51d3313e1acab9410598ce8f899a52236bb84cd174ec2d55b13354d0d044a3e6184cda129a414a295727e4eca98ab2b651ce910516a4d420a5c89e8caa989725211e558bf2765544a51f0c630d2d)
(br 162
(k 8 36 0x1594a5671472cc288948821644cda91536442356118b42c62d772da24abc899aaa28ea092129a2e4828a3a464d448d4915744474890a1a4eca784b89995a1664488d0b3434214d12ae242748b90e92ac5dcab9165f899a6e2164dd1b02ac4d8912ae4682b3225356715a1641bf23491b5a485612f229a48cb117234455d8914b5dcb5859a762ce4cd4914b53c52ca7a16058ace5953329e55c9293b1a24b899a6e1894cc46aaa8b8524a79a34845dd2316e23cc98a326e4cc86ab62e6146868b526e2ccbb8c32b64ec5651102893b19c8d14148c235211568f8488689370774947916a2c4b08bf10a4845988d26a6a89e8504811474cc5052304646c1d96932a355251410f64b8b98ba25248d051372525c8591291252a6a39a212e5e82e85c96645d1114715714f51c530fe55844891b569080b2568f2204c31213a4a9)
(k 8 28 0x8888547ca697d26a5546a8b90b34349993d0bba764f51b2921d25f8999491a261cb595f2ce4448d97727a42c9093745c5588f93328ca98908bf48c26605b4f5532463a4598812e49a8bd10a26a619411334348ba520b89221949a8811a255c3c9412e4d19790c648ca48e91869684156125252c4f84496611e4a44695a15a548d5494356ab8aaa2e4b82fd0d13326e2f2a393b17a5245312952cb582986a55c8892d22e4848d83550d28c4cc5b52917e0fe969492424941c8bd2ae08c4b88e1462e6aa9a22662fc9d9472aa3182b2949374cc8d9572224848b95a21aad8a6911242266a392d164858415672826cca994d29242c9d860525276bb894a8e444ad894a424b44a4b92ae29646c969572c24941b8ad2521256050b12e8b8d38a0a364eca99572d253496aaa2a69b84b8bb93b21643a7e598a38892b25c45f9572922f44f8a916a2acad90d22e46ce9086a4a15a948d130d4f)))))
(br 84
(br 116
(k 5 19 0x89042a82534a494f2764cc5e89b0892054505b54caa85515a15682836ac220a5c8a5)
(br 113
(k 1 0 0x0)
(br 97
(k 7 27 0x2660f627c8286910e24a514b28690fa5544383b20a145372c25683682963d80b10e0bc119114a42d82e8428fa358690da2824f84287211227d5706b5fc2144b15c1129486903e0b43092d08e21c3696e10e27c358690fa4242669b90a12c3b28416c8127a0f64687f1660a11ec309550411745286d0ea2221788111a4943387f0a64f4d5)
(br 89
(k 7 25 0x21c12ea596146c2f20a07c134d522611a8f88526e13722e8d87a19c1686a8b2112354751292b41ed49087424252448ab91b09a16c9710917c3f91f0d62148103fa222124142251121c9b88114f4a42d8550ce5c83d9322fe2e49b043a824ec9092904a0e42c92d2aa15a269091721b4428d520a1fc8f)
(br 137
(br 41
(k 7 23 0x8f15a2c24ec4c93314a1d48288b10a4689f0d620a848b39561566889b0d102c91e2e54108d4842349495a252848671362b815d292fc0f22b8b92422942d89913e235971291720f26892121227cb714127e66cc789f08e5e4af9bf2a260c3f92d1a253c9d93d26665c848b946c2e4d5)
(k 8 27 0x4942fcd10bf1d43445f03d97e17855a7a2524f85f8ce2044a4849052e44142091e04b8ae3d92323e27c2f9051722464784089a22cad0670670be2145083397e4484388e1344f84f8438f61d82d8fe08e458970892aa53c9d953142134b716216e8d80f8672922c2468b597208f235090b94f46885c97e2524b84787b13e25d53094aae8d84144697254c5091b0765b8ae03b1251b4b08ae2c43a89f17e55854c5715a5449095b0ad19c9193b20a4b4849330b758443947020a125c93d0a125c116cb97e11e19cb1534142428929210410fa064a120a4248927a1fc4c81549e9124782acb921c3383a92e294588d60983393614719c5f9bf31e56c112a38ad17e2142f8ae12e8d89f0b91642382d9a205e3d86887d2dc2e4478d619725c9b0d1169224504312aa4948d87f13e5586610a0ea5b43c92130a6895527a0ae2f83324a19c4682f04123cd5))
(k 8 31 0x515292122344ece12823541ed1b20a22225a9b94729656c5053d27621c384b92e60d62ce478b92e61325f89290e2665b9570bf295291292668485143d8b754caa8670ea1fcb98a513227c4589b2121449693d10e8f84948f1114b4439730894248d1333542ae9492d2224242385b1724dd1b07909692508e4ec4f89b1142645b26ea99a215614547d571534dc4dd6b24a8288287d2528b8a627a4b49293725c908688ad3164448d84d93d23e504174ad14151cb0864d11524444a391227a23d2151464cbf97e1020d68da9e24a6a847d1114f2da4b55528223c4d85528e5846a97218722e8894f28e5e492a0a14b14c5588f13624a8f9112fe61c3383c86625c1ed171aa4ec45d1b4a5230a2a5224ae488d1475044f847956444a58a2ac6484828479aa2e4a1))))))
(br 165
(br 113
(k 1 0 0x0)
(br 48
(k 8 31 0x18f514515852ee6346896515f52418d0b1675348b951494ad8c2a8e2365acab9534dc4953f1250a8a4aa786729a5844451728e918a4b123125046a91b2c2544689694f44dc5b94f30c9986192326e24a4f5114144f49909ba4a708565254d4204b9053d694942cd1b14547c9993713245d0d11b3a44dc6949ba1a2d22e53d14f26e4ed050a9a76c784355728e2a682a82292236599331aa144a085d24656c5c93d0b347c8294f1d2a2828d8f2464d4ad91f24a53cac8f216654d4d0652663a45f9171452e4e11a521a1129b8670fe2ae8288127a1e45998618b2921aa929424f411c971122923e93b0a616e48cab04523e598bf0d513e2e47921a43a5216626a414a323618547cb693507a508bf0c653c28caba2e2c259c5c9532d651d33135216a48c894944462cb99863a509)
(br 30
(k 8 31 0x12916107b5ccc30c35344a43315b5042b45315626e7089997216e6a8349092fc5344a45355c21294885a9e318cb8bf27a52470909172888cb8c358c4cd171d221627674a3632691830c86a52444848e94145041668fa7a5acab8a31862fc47d492ee1e4568d129e384a89050e11a2929591563547485053b1465444ccd51862145649f292494214e129e94885a3629eb186893b2e22e4b593d2c26248295b166534ab9494dc5d4bf8a348c4d0a794611f424a79372cc585332c611f2cd6d1292fc4a52317a246444d10b34d45446898617211ca6a0a29e14214261a52264b191f494708ea1491114ec4f56147cbb94f22e58c9991b14f01a468ab21e45e94d102619334a455a4a59c64cb495b22e4cca69632928688b9d209a09a535331334a49a91110b46c618e9424494494a6a52444e113d28251ca69612762fc338ada52919122a647c709091d246cb1)
(br 66
(k 8 30 0x9b15d4f14f1665ac6891227658c485472164c8a69251e453c45c349669482b91f54c45ca39374cc2cebf96b26e4345b95718527ca982ca6613633a922524ec4b953057284e904152910e4dc859613125ac3c8a0a3e22c651563542442c84b9663e844ac61223189284da462b892923242868b39470bf484e91491d29982c87d0fe47cd11171122a69488ba662822885297e1f46a90d2854509488708719c4b9492cc2b85852914945d330971f42cc811d209a2244d8a12c24a48f85720a2dd211561174cc7497e8484350514222c3c8571a26183d8d11564241988b1862cc2993d10208e448ea12547c8896308e4845b8971164dc749c221a134998433121941121e54520a1369b861ae654cab91b2662b88f9110e464c6188926654c5990d0875fcab87b0ea46c690653445a4e113710530c598999c24ec5155307b1d48da5208615c51d3b2667495a0893a4b1)
(br 75
(k 6 18 0x33ac645c4857332629e8284954f4a459ce916110d51509063212858b99174ecab862cdf90d10c9990b0b64ec55c3b26e53cb30b307d1122b46889b0ae3387b1568889493354c18c8589b9668d8ad96748c3a4e1)
(br 162
(k 8 28 0x8f88b1dc139170b222e918c31d2434598bf0fa2845348b9361971346726a16a16c5f8b328e4a40ed171164d491867186448929230311f49a99f2be534bfaa619327c3d9732c65ac528c30c66dc518a11164d56708914a0811dc9f17e112509230a659c5984f8ce2382dcc34dc4dc1d87d0ad94622ca113730c1d4d12162945f9230c64383b92346c1ec5ad7326e4844597f07b2dc6a91b0b7076b19170ee48c64d5b17228e748919362b85189f11f28e3a8bd16a4ec28d7703b4843553514748c21d1b12924634451a2e142528fe05c8a10be4487528c51c5b08710c4a56712245c21c57051ab6b18439170ae458299d22fc28c630fe4dc4d95610d26cb1)
(k 8 28 0x1d52517e46c59828452a821590945b9174a45ad21236d282a9d217e1e5110a114a1e45ea0a04a46c1d8a79a25b421cb326e54c1aa2cc51a420fe6891158c1fc3a8fa05f1e415ca130c14f094c311c748a494129a42cad91123e4dcb908b1362ccadab203194a2e43e8fe5f89d8c319c30ca991b10d4eca495b1d22e4ac88da6ea884c89b2c4494890d517e2e4748b3066194ac87d1324ec4949b1558d0c30a38b9564ad9425dc59894a7648c5fcbf2ce24a51d630d545c3550d1d2ba85cc9f1223a468843a3e194e989917228c9183c91f1322984eca11721fc9196329e20ad1b4a29e5985997e0a31e44387b13e53c5512507628ca992323e858b611b284694a51720348288117a1945d51f4244f44850d26e4ec51ca0a461664ecc31212762426051113656819d092429a88d9d25a829e6aa52484689532361728f86324a4dc5f96324628e9d87f1365585f89baa630ce1)))))))
(br 155
(k 7 28 0x56a2249421c4eccb92130610c9722e26c1f85313b19c42c7b11e51c8f84bab659853da55cc224c30973443c812e9d8632e6564a68d124a16ce196b116d2a522d2624ad84b859a9e9490b23e565530448ad214e11c65245c933)
(br 66
(br 192
(br 116
(k 6 15 0x44c28ea79450ad4ccc793b4a454d2d0a8a1a598949c225a84896ac60fe25c9991f2128d8309852124f4969560d24cd17)
(br 104
(k 5 13 0x2b65e428a92a3e4cc968b49aa4f4b089912d544494aba92222c48e3)
(br 134
(k 8 23 0x14f2a652453443a3e56c99a822fc6a9052a22829188da765d4b081ec872ae2aea988f15747c44d6715763c0ee6a95311e5b8aba762ce91889af238c21c2590523e48ca993b32e5982dd692a661858466c972ae898a50bf35448d2518633a522924ecb996727a414b095b2ea2dc8f95726abb899859c5ba6612e8db0a2925346713523eab82dd4d12955c43aea14208a559791c62cc318870c21a4588bd14a3e859d332fd090b10f615cb39771aa60cab8a6a3653c299050f2244929512468b85353338423e4d42dd6d29e2fc9196714f494c88a15054511b24a64cd39772765d4b09172ae38563)
(k 8 35 0x8f91b16a2345f94515a2643c9512460b3065d4128e2fc4523e61cab97d0a51e4bc95ab68c294511e2cc9da920572f53d14927a32a5215a14514a1f52952431025d294f484ae227a4246d14f11219c8b89716e47c2da899a13065a48fa9a5d434979056ada2dc348b30fadc9a52a62c29f90931642c8d9570d2a9a55cba96124630c468b529e9e8849574ec55cbc91b34aa288daa2504b1a6a1610a2a6aa6a525e4228bd0d22c2849114b4252a488722e4b44a4918a52ca514b886d0c6504c291728455cbf14d444b19560874a44f4599112c642ca69332b5050134a78f22cc21a5227a8890215a708524bda2618c5998f28e5dca783c80f513186514a113623c5984cc9f25c25ca08ce112558bf22e9481d51311a584a88a115abc8a09652c257cb48c314159cbb91748c53d110a7a82858c591b20a2fc348ad2662cca88c32f2585631322ae70a4a0912842284d2e21b4408692226a8e3))))
(br 201
(br 132
(k 7 25 0x3ea36584b884cc4ba9a694ad91727a0ca9d8479665e445c8d0a9a9a338bf4345b54907d1422fd3f0a4912b585a85994225c5f863276ab89ea223a4142ab8599d2114ba94d2e25e4b0a5a25a44c619112161ac9f899a365344cc8f23e408748ab947112899562da30a584bc91f2768693d17a166ab84b89b6c44096b13546cb884ba22142288a9956948e3)
(k 8 31 0x13f3a4226a786931a1e43298b27e55c8f92311e2ea46c47961654718b31865b44497f0d54ec568e912d54c86a5222e7087092949425ab09912f25c48b96521a58ca695741429255896a5238c56a222224942cc9d868a5a51c9e9491c6a791f099a528286893b4d429a9496d4344ece9068a5a434b594d14d4d48292535258ca48e944c4a4869c21aa85ad22464ec8d89e91f4b4928e311e0d60653a49991b2cc2cc9b0a230c7188f1aa08a55a520861648992d16638c8d88d0722446a90528446d3512906a8e34a43c9421441a84b8d22222c8a491e10e9e85088747c47d0517e6890d11112d3a4e10891c2b085b4495c116d2f529322584968e116e43482a9a1234448d92d2f25849993520a236b48e342d45))
(br 164
(k 1 0 0x0)
(br 153
(k 1 0 0x0)
(br 112
(k 4 8 0x1a54848896324a4348b929)
(br 116
(k 5 16 0x27e11f514a79632124fc18d3b12d41455d2917b56c26c6705725cb3834a2ed2947)
(br 210
(br 86
(k 6 19 0x898810b2534b292526a4456910d11f10e48491ad230c9da8208923c4084304abc84d0ea3441a51b1c60ae8b9750908e310222ca38a15a551)
(br 113
(k 1 0 0x0)
(br 132
(k 6 18 0x618285131895148da422aca98bd1852423e9711021614ec8d894aa656c44c3e92e2cc3396714d51c5f89eb0e86821a2e27a30ca78434d44856b0c344447d2d)
(k 8 26 0x5e4908909561d444c4388110d2fc288a788b2ac6a8c7a8a2356903d912234b308f0ab2251b22e055847a26a08752251f0b4945225351252d258c86aea1131f45f87728425c5f84b889484d11211534948991b0a21055109e9252463448941424222648cb193f2d654c8faf246c9a8bd0ea44a7629e46c9d89ea1a22c829632a64d4991614b44945585f9a246c968a11aa88821a1d9426184488f089a9e27a9d90d17b354438d66cc3f850ad60d515d7311314c56d8727e45c15d231ab2e64ed4714d0ab1f4689731aa1ec5986947c28412d1b5141715a51317b5d4b999517951525044c4551c4ed5716e276d8aa60fa25c194114a144c2989e8892fc5589191318c1f48b8a78c648ca391f1a451c5f0a116e9d8860d21f414c8922c07d2845296e1fca38330290f42893d03248c4586930d29))))
(k 6 12 0x55c9191704a4b71ad3b13b5cc4789492d2465ec8891756c3451b0a10d626c5697312d56c4790918c504c19232b623cb310911e858e3))))))))
(br 75
(br 113
(k 1 0 0x0)
(br 192
(k 8 23 0x5841ad2920a58c968ad29219c9288f2ccb58aa8b083ab2e414558b511e252d58d625a1785e95a06b5045888d49425acb8ae898e10b324a8889dae645c5dca29512da5cc4d8ad2aa69ca696122e5248891348c46c928a7a468589684fa5254c898b72d6354ab894a1aad860d2506358c888892b254cb98828b3a4a8991711156cd116113b252cb94910919727c588b0a165954d2a627a4344a56159c44cbaad6154434b528a48c828dfa4a197284a284311e59cd512921a57d1712520a688a28a6a26554a495320a5ad411c29985a82694a4b4e9)
(br 210
(k 8 27 0x1411714a4868ac97930655444c990894a46aa762ea5e85044daae6882cd3b4d44ec5ec22d212beab9772ce218e1090a761668d96b42425235aa622654c5ea0a58c0a0aa6ab91b26a4fc4c9211293451306b2cc70a4a34619c318d11c24858f09eb2e5ac828432a660cadaca2a610cb1a220c6264469112b62263444a51b102354469112c6a78509774ec584abaa6132928e10a14252d04ec5744c8d8d5252384c182ba9e54c59ae6086236b1a2e102224c190d22e2b6908433a42d2bb85717756cb391348c26a84921145166a08432463850b)
(br 133
(k 4 9 0x14f2ae4b4b32a636e918a9a66266b08e1)
(k 8 27 0x1294cc4cd0521a3544a58f0336ec47979113504ab94d1130c655c6a97331ec18c1884b2653d1b22227eb1889a761a21623a47090d0e946c889291333559308d8d658d8314f2c64449db7e25a6fd5b0e10b12828491134edd853d4d27cc7b2e046d3b15d972b69082302269490d4cca793b13527656ca49255944688f1d2c988d93f29e2344082711e19d572cc25244496ace494c594f1c26fcad93b54c4cc53454c898891560c63a8d631ee998b136355291572ccad9512c63a4a08e12224849d886136284d58508db9a2969331aa444a48e911326660c6a94f5cc64dc724a0891611794a51364c558231d235488925236d38252bca26276909251aa46c4a5ab31e16c9aaae2923a56307b54cb704246b26a3a4a48810864849296660c47aee15f23628a2cd6764ca896b2f60b52b260c9498d2928492d1aa5ec689515cc3a5572425dcaa94f2c649470a2e11360ca493b11e2ccd59170d14cd23)))))
(br 139
(k 6 22 0x142328a531a6950925a3545a95112d252a783da46514829251453444f492a222c2434948889aa514929661094343e9231662d46711158c708e9)
(br 91
(k 6 23 0x4a44a431a920ec3683113e114b2850a0a0da4d8b11322925b43ea122921948d16a0aa44821d130a123cb996329242c27d334942e4e109e91e888e90e92f423ca48871122f43e865089444d1)
(br 163
(k 8 26 0x5c91326a154569511aa48c82832813e9a89aa9eb09421343e8d2a7a1544488117a2da52889957414534ad14d5244fca687d15a2269188930a2f49eaea29a47c794a45a8a695727a2345a9912b258482a8a2ae4a4448b531659c5096329e4d4999232d6514b6a823445d52d0b6a8a23cb08999aa594bb9570c9a523551334614644dab09b266b997b1291aa28d6b05fa8a55cbb96529a584229121aa4c963129326534589772c6ac90b149345250bf0fa594948bd1052d4e9)
(br 171
(k 7 28 0xd516ca690d34e94977197424cd96b1d205742494a7e3451f13d13d44cbb96160c27ca4ab62263a54f1c214165cad9774ec16ca991b63c4fc54d3d44413d1296951f44c319611324fcc997320a524689111c2928a29611a25248499729e4ed351132a661889ac62cc4242b93f236858e3)
(k 8 36 0x28224a292505771129196b14514c48cd50d169c28d0b177564318b31454cc584c313238c0f5531352828d88894f4f4568518a790e5c853d1141438c4948d90e5ec998c32e65d4b09a74341128f9352c2b682cd411423451314915b2a6bb8a4a7e10ea796b26a23e8d9132228488f8a29a24247191319c48c4391b2d649442c71a9e2f46193f15c48c9996b1594949f91b222b188488490e344a48849664453b1533845dc969330ce2345a9d22e656c71b2e21a0b5a26a094927a264999454945256114141423eada2246c445091c223e74ace1662ce1aa29e61c61da74cc9f8c68fa508b0a0a5042e51f1122a25993d1562465f844a1238c61c918c5a9e5142a889222ad86a84f8f28d93b21c63d9717a31e568599363a529)))))))))))))
(br 75
(br 112
(k 8 22 0x14a13e4087124e5052509f4a422537099a4a3e8969450854e4215291121dc4098a28a49d5709b8ca292949d207d14a2d45b8430ae1a4bf10616e328891244a49d0a9a2622654cc52f622c9f9270e927e49c2b2ac20c4486ad2544c8f0b72522a4478ab94927254c9988f2c24b44090a1a43ba760e924a5648b93b15242d212664e49495a1022ac7490b15a2c6479462520ae13699a4a23c9d8e922e252ad84b5492da85855a4e5e8938d293b4a429aa4a4a2a2a0969125514495371255944a49393b48453c3f9632a64dc93aae45c4a4a683097a23ca34340894954513a2ac62858ca58c627c94a6e1569f851a720b726d530c54ec6144da5a2fd11)
(br 132
(br 116
(k 6 16 0xab27e4844cd171172f44e8891422665250d0448b7156a08a122e5644e9532aaa58485412aa564a995746c4f4a2a0a17a45c969494e4838969392924f527)
(br 134
(br 141
(k 8 20 0x2aa9ea7620e9a82a9452344e83584e86b2cc268ca11ab085e90e08d13a9da9e0652cc4189f1461144e8b12240965b89913e28c1122297a5089989aade66d390b317a274518ab05754c4f8b110222c4689e9125a841d3b2940ca0b74eca7a0e0d607a45d3d13b41c6929a4e4b308912c23cab0b22845349f14a428b784298510e2dc5094d34e11a2a8b53365a44f82349e8fea096628d2108f1dc11a10e4f90a28c244a10ae0fe4182443b1ac5289d8ee628e3)
(k 8 30 0x4d8136a6b2628c1edad2be16c264a113e998b718a55c26ab794d2cc276a695f2ce55cad91e27a5254509e94d2b65b4b497538628c4f8a12cc9396b484166a5a822421654f4b486526a5545086b2fe9395f0fe52c5594f2d662449d3314d28c2ae90966146a0ac62aa266a68a5aae5957306711e2cc830c9b364f49a88d0ee5dc19caba4e266af85dc8f10e2dcaf9812925d4aa9352d69d8908b316c4ec9113d2825546944c27abb96b2d263cab95f2961ec999550e79974ecaa8a52be53455aca2ee3b88b9892844cca31062664f939282b08ad98f2d64e5071c609d8a514263c9b29a1ec168991569395716e28c6297311e2cc7196128a5049eaa613617c1788f14620c4f86932a2944890713d13649d5734a0cbac25bcaba826540ccc52f25d53b07d5541558d0534cb8e30c21c4a78692843d0aa1949e955362704b893b2f29a85587b14a27c9d1a90a52ae1ec851425e8be93b4e529))
(br 113
(k 1 0 0x0)
(br 98
(k 8 28 0xb107d13d2229d9852564e49aa3616e9485988927c16c5190702da424a40a82335244c0e95508a614389610b23293521c0d614626645c3b21d1b0925082d92910e264508b74b4444a9043a22a48318b115217c4682d96647819c830a141ca488f06605e2686315c2ca20c598b71524389916242c4f88d09a5f85991b1125acb694927215720e1894914649d112c23069588f0ae2be53c2f99729227d132b618cab09a96630a19c5889f0b232832a5222e4492b11e2840ae9e8872264cc3386b29e5b8599562a62cc4ccb7033144858991134ac418fa20e4a4bf059aae0ca439275242cc3e91329202c2b8091292fc2c88917c85010c9f28c998831dc11e20a504838a94b4178dda6642c439462dc2dca10ae11e8984f91613e41847a760832dd1b0654f41dc9489f0661f44197e2aca5)
(br 80
(k 8 25 0x14f0ca2292d0b520c236e0a522942cc328b22a4a484d51b146294ba88524e4849694504425a4ac28d292965bcb6aaa49c9088517a2a51105a14f5545712956c5544387b0b341c9d09b0ae56c8f12b1635bc4186b0b7a922cd070a515c3d88d9114ec96927252318515571575bd0b12912953d33157252276525412e6252c09052ea49c5e8aba5a65c5256f26648513093a926349f89fa5a56cde8891462a646d1309617ca089f0a9a9e2a52911e0cab28b515929423d7520a282909455342fc4ac9d94146c4852905a90e59894936236a98a929203496e1d49488321c859532742ce229572e62a42754909d25252490a2614a1d4631ec2d40f617d452a6264948ca5189089f0ca226948b306528ca9922165216554348832dc8f041aca28ccd9890b1b0a9687513e2a45555341d61)
(br 158
(k 8 28 0x26bc86544c224b785ba664b426d6527247843163179214998c60ab25a3587f19144c0cc2f08619c268751410de2c41d4ab11a2162593922e09a2f45a8d2216438559364485946958446c999171bd1f4ba92d10a409052cc564898472ca224318b50b32b65bcba8b797755c3d96121657d2113b4cc9c92b20a2954512d0b34cc46d3524e295670b30b30d68d87722228a99aaa1660ccd48194b30b744cb99124e52914927c514888a29124ac4850b10b14a49ca093516aba81f52b09b4a5530abaa6388a9a9a1669c84794546c99859ac22aca307056f4eca493525649c968a90692dc3384da520fa518710b31fc528528ae1665887b16f16647895896a8a8584d95321623c93a9a2369c85a8855844f87720c2cc4396724e4d44448d1291f44a471092294585330f62dcbf)
(k 7 21 0x4ac8b88326c9f8a6a762762a84da8a41c2cd392c228c2351308f54c174408a32a6234358a98fa99855a4e17a44c5990e0b223c4685b13e20c518470fa2f8770b0890966a288316d614515912d22c2275652820d6484b522628a83847a221064cd5324e3489d86524e5049c9352561523e9332ce45cbf)))))))
(br 137
(br 113
(k 1 0 0x0)
(br 116
(k 6 21 0xbd9231525c44b5212c22744b51b2b24545688915325a9492712d16c504a104fa8a3b8aba1a24e5141acb791554c5b54114148449c7f1234fcb590d5242941dc2752726cbd0a9aee27c5b89390e4fd4d)
(br 148
(br 79
(k 7 22 0x1410a15249393d2ce4345687707f5cc408ab97e274628628a12be5bca688924a5acb987b25625a8d90e24e46c5986716e99841c938830b58108515415121d8d34619c8d98132e6949692116e49c22d571661dc4089d0b32146904583a8d2508afa6646c9e92b4d44cc2185b0be2245997315621491)
(br 85
(k 5 16 0x850fe504ad88b10e282b08171660bc2f8a52be2824d87708f18a344c692d26a26c6b)
(k 8 26 0x4842ae41d6f54ca50bf1ec5ac91a4e136cb8e89812e6244b49a50a51224f4428a934e4b58913a32eaf94d0f622cb70691424c85b89b0bc54c5e44ea0e04c5b86332e64c9291b0b65e8ab82dd2d11e31456935624c09730ee14a5e8228c64ec2a85f043245830ab93646c488631fc2920d63e96e4d454d4d05e0d69592307d4ec55ca9afe15460d5f08a0d6d68912de1fcb39270b6138a689b4cc59c2925f89123649ca98aecd841d5b02ba0e1ed4f1164cc2d856a9a266b39252be4ec8d90e1a760c9188f13b1572f40389935653c0d63496ea999b05e59ccb8a4a6656c3f9660132dc488270c60b714a4d8862ccaf82949b22c3b85b1974cc2dd1b03e84d8d654c4896e60c5353314211e5287f2142ae16ec694a12234ac22364cc8390216e55ca98f60a92dc152c694a0ecbf0ad93671c3f9c31165ec969af2924cc6dd5f0b61ec8705710e48ca688f0b61ec6ad7f2aeb386ac8749d41)))
(br 144
(k 8 23 0x27e2f22c6b4915152a089b55cb08928b4a9e5852d12d4d45a44314174c25aa7b7e0c51a296ade2ae534afa7a0435dc7717756c5044ca5616b46c9a8ad11e2aea29bf2de56c9fab22ae504be96b15b4acb79450d2a48bf82199736eab85ba362ee3f8a7977366c98469776fc2356f04790d16a3498518a16cba826d5715ca284d0ee565991ad524524a0a9a28218abf95221a2d4528b495a5246294d2c53b0a68f65aca0a4e2c25fc868a124e4ec1fc8f0ad2ad23)
(k 8 35 0x2045b8558c55244e87717a5cc2464f88e2843e8bba7613eab896a3625a14948ca796b2b22a49589b2c21a42f55317771c59d2d0ee2d61ac5b0bd14a8289f12d21cafa4a49c02b8fe16cc5b565582f41c0f64292d5340c63f95f2042be8694203ea4a18c489b713e20486b562d6a7981092aa62444f95f45417855a4eab82ad2d0f612d2ac6b17a2842ac8760c1a51ad2d3024d4828851831a22057905e1dc20e4f8571fc4ad6b21a45454cbd2460d693a8a14521a3592322c494bc86ac7f524434871052ae4485bab2102af840a9a2b2434bd10c08f4b56112d5346057f14f55c4596b10d4555b0c0a1a9984282dc7d1661ac3495f2c260c47a5a1745a8891422e2488bca1a25a4953502d27c4b4b696129a5549e97f21a1665e96315a57c8712d4cd1b03446285a1845a9611429688f21a20a44882afe20e919494ed41)))))
(br 147
(br 113
(k 1 0 0x0)
(br 82
(k 7 17 0x29224aa9a8227441d3b2464340ce9da422823d8908a99363b8419230cc136bd93b08e17a9183321a314688d54a449421d4120a20e9493e2b6ab8919560922f4484525292d2264652ca25296907177204524419630fa18aad862a5626c9193334402cab0344c51dcd528c0fea59532d658cb396f09b4cc1dd0505a0869b89d10a2f4e9)
(br 72
(k 7 23 0xab0689392224352315cb582f14255c12126c631062aa88ac60bec187b0bb9423444c93907d2243a94608326c509571fc20e688a122220c6b0338bd4342c8b51a24dd331aa12d10c518ab2ae4449f0a30688ee444449070e26a9532f207727ca593d1322b529129134b184fa1a1fc28d3314120c2b9371024ec4298a1424b4e9)
(br 85
(k 5 20 0xbd2b46280ae4384285e96521c969891a2218b113e28d070231343190d1aa5352302354cab877)
(br 77
(k 8 25 0x56a22484358888fa4cca093d1d2224a68a09530a10d21fc519391ec9988507f1e42848906734421c6b0458ae74a5210e224b51534944cd2b06b23416b2762b95a184b38791121ac3d95704ed1121c9a8791a24aca29212ae508318de4a4c79534dc54c9189490e5484acd199335665c9e9250fe1ac524e9194549635dc20c224650f23a4389620fa4548291126e15c448449524943f85910a40810e838548f69182923da462a4ac96b10e508d126e4ac13b20a838bd10223496a223456306722499841468a661fc83a4a0c60b83315b55c7493a0ce07b1930f65e96b2da2fc19cb54e45ad254cc19d7912941c918438bd28c50891a4259456d570a158d0d)
(k 8 26 0xea3140f26a8690760d23a88321a5088128cd58bf1122742b87f18125a434958672b63585f8119069183485f8d51065085f95a28c6ad2d1d23d824875152204bd11716b0d5494829ab2f658c2b89d26e20c4953321a5081f450a568888894948c58d2d16f2464ac5697ac784185543d96520e124359490328d528d2916a1642307648c4194215c4688387b27c184bd0aa4344b0a59a310c919161069d85f8ad08e1ac4e8838462f419d8f0fe15c418c610d284bc93927a1c4348991d22b42fc9d18a1f445831a4a2045a8570de2f485))))))
(br 157
(br 169
(k 5 12 0x5243f8590be19c5694b11e1362dc5993527244483041a5a4a4959732fe55d6f2b60864e533)
(br 88
(k 6 17 0x9188b9122a4388a526cb09392ae2dc9593509e90d1520d2ab93613616a5a469256224889392f2a4844966909831394cc6291b)
(br 187
(k 6 22 0x1140d12942648f2aa4348289ba225b935256354599064e41981716f55c4b55b15b45c1585a49b29264c9687d1563542f4529522649c8bf48c2cc87)
(k 8 28 0x4797918a909bf20e15a12d505612aa1aa0623189b052b26ab9a214a3e85098a08141c4e8d15e426d17050a428dac62429a8a084da429185b89943448cb182a448d6148459575173344a520e4d54905e96e4846288708a2d2484918792da4f4aa88f18c828ad60c354a792319341cad8a593615a2185ecd54dc26c9117b46c41dad2ae94846c43a52252504338bd0fa45ca6a5a2449a9054cc4b539040a6e515110d12824845bc8b93614118c5b8d110d29423cad0fa11e6aac61526282f0631fc26c873065582424a55728a4dca48a9504a599313a2044b48f1411fc9a894a66242a693922208f505230b721cd39bf16345c0d6a0a0e598339a71564d48b95520e44423c8b86b2cc3b87f30634419330269c9b524b48ab0925d40b84da0e1363c8b31324e454a462425b91b1234b44b53307931448c888b31f44cc83856a72224688c516646c8713915a344248c5132488869aa16c8d))))
(k 8 24 0x1250a4b5a41c690452ce274928a7aae52454c4fb1e2ce438419233024b4c29aa948bbb222529e845549312b08508968b08624945554f1297045dd590722c6c5896aca688b10f28b8ac8b242c0b248cb1a4a54c4a4ac9a224ab6850aaa56c604b696141c4a52b1595949993722a2da1a45652514d5a4284792f5410a10873444a549129544c69611626449e859216594c5028cbd1e50d18f12b2a64dd2d22e252919330f253486a0a1414acc894f25a4944dc94a921172b29294f2562150b12d2ca5b58309fa9219cc896d2fe1e4a691b3124ad2327a32686a4212110a9e9651562749f91b26659cac8a4aa6534ab93720a74896868a824541889f21653425a68a464f43452920a48420e504ab9654b45e83127a554999150d14a47d1d2548e3))))))
(br 39
(br 95
(br 112
(k 6 21 0x690e94849487d18a4944c8b921a28e93834b0616cc98770a61ec28e5549b1522e45a89d932898239570ee2dc51d2927216c4490d1624ad531774448b8ad)
(br 69
(k 7 20 0x48c1429485c91a10a205410b91ec6aa2600c0c6898fe0ee558a393b2ca35458cb103b8f6508ab18a5dd4526e14744c4d88987b09d2b4430df9722c442911276198348c600c69d2526e2ac07a4e0c6358839062468b90b09b0ca21a4e8a903d8c65088996e11a5c8349414a469d17156848e3)
(br 45
(k 5 15 0x2261726a84e906172509370992a42e48115a0ee5590b0b91ac3d8849660ee5b8e3)
(br 33
(k 8 25 0x117019c7d2942693724641c41ca992b2960ac9b9232849b0e31d426cb10d611a59826c7b1664b4588a99422263c85501e0ca258070a61d41ec8d0d65b8ad05ba12136429561564242304294a56c448ad1562849684da2e03c8383f84e5dc918231c6938214b7166314368230f21942592716a0ca508e31aa2ac5683d87d1421b43c85322e2dc7194a1d43f0a68b1112274a996e3b8968848b082d0ee868d518a3a4a5166224214ab0be41c830ab1622b471a222220fe2dca10d208c3b826c531ac4e8ad0fa38cb9)
(br 92
(k 6 18 0x3f0a6aaa898e90464ec4e88921a07b5ec968491a42ac772161f454c49c8d13a1f43b9830fe224859352563584e87f52c26ca1055a26b18e3)
(br 136
(k 6 22 0xfa1812726fcad8832929d9665ac959231ac8b9831271421d45591710618c7f01f53b20c3a8ab2ae2dc5711717c1fc2b2161ec3b8e3)
(br 82
(k 8 30 0xd51022156321a53c9389d18c85883a46084a985308e06c3a83322615c1ac5092302e17ca591322e5586708498a15cb081e4a49610fe45c9490711a8690b1a24286893a554424e920c1aa21491ac60dc8b8470e20840d97b2a644c198571a40fe4c8850ac64caa9210851490691644ca4241c8b893a528685059d22e968aa9a203f18c2b942276749360a391326e1f906106344629090460ccab9133365583f9d22843e8671dc18ca98a10ae2a48a88505744c8596e2aa21429241a1a1a444ca11932dc214e90ee3d8e3)
(k 8 24 0x508c62a44c83f88392924a4546a93a1d45485887e2044252d1f42642b0761422584c8b314c0b14248519c0ae3e8f60fa358285132dc568ab00389d87b11a339171a41b8484b10c64dc3d88315c55cab07d0b1a7615c158d25b81303587d14151c8bac61ec5057b27210694855a4e0f63f8d10b33a485058c2b9231068687d4ec3f8592b6252a69072aa4546892552c16f4853b0fa1ec408a920a0d61122dc572149c9072aa2269392b15b45c7485b87d4b50901ad632a65b88d0fe48c4c93724a49c0f5130be1ec58d1706311a119421122850b26c38c77))))))))
(br 91
(br 112
(k 7 18 0x1134b4b90a8a2618d2503628c4b4e903590a6294b096ab68b8a4a56113215210348d6115111470d686851845ac62c63190d0f654d6f08f09b1acc30852a658c4899312530c8892d0e95bc589390c32e45a85598a2b8868ab0868c644caa8ca3a43a86f0ee2d4488c50b528c43)
(br 132
(br 90
(k 5 17 0x3b88911a22c9c93a1127486b10a44c27a9095729e1aca091309a3a43b8bd30254c9ca1a2226290b)
(k 8 26 0xb3274628549724ac2c69593b14951c5188505c946858c51121668687728451c9585b54c062aae41cb3142a38a3aa64143192b23c2925c92b1d29c8518c991a8b842cb307b2164fca146c51d2908544c23c444b918a11e1365c8a5186274a28632844850d06311c948770b622c6b0a0a925848d89a831a4254d4f09a2944d55509d41483842a261729688ba722424b41ed4f21a41c8d9050eeb788da7a1729488611e44ca5850a1a54c628b927a2263144493d21a52d3520a32e9491b031907136508d619c1ac8b0ee1862d90b2722b8318b313623caa93f26a1ac8b9392a618a0d6a99974b42e52908f0cc1ad2b14f15c2e4c984790d0ee35a262a618c0ee86a260ee5194a5581f488a1657ca698311616c3b93b26a52c14685a360d62cc9d2aa1725584b50b1623145592b06c8386322e2a694861a1a0212844e9551222c4318862e630d9719715c6f))
(br 97
(br 53
(k 6 22 0x9b292508710aa22c2385111a1241e4692b227223c2c8c210a3e832a2a0f61f4458de13622a4e93d2565c88696a13a5888a8450b2484234d11292144a50d16a0d2aa94a16c22c468459724aca9)
(k 8 23 0x868a92920d227651c218a90de2de4394229251c850a11e423a5214f05b21c42a522cc75011c9d2844b4d109a2149e8670f21bc2c843a1a22c1849b54427650889817a924342c8530a14949d07b4ac9e8509a20ea378794842760d88d23c23c2d8670de28c4584912d3444d85089b274514651411350b09d93d11a514b193506c2961bc228792c65cca111a1354f2260368a92b0870ce1a44586f0c44b45d12d3444d4a294f20a8584ea1a5c82749b27a28c478d10f20f6549554e452c9493910a4ec459072921729e915242494a983089d94b284430432cc26c8f4444948688f2c458410a18d290b24943e9152724d892a0e4f4858d107619c0fa948ca0fa4583d8b61252524549c92d2a64d8de1471ed130a11e457))
(br 133
(k 5 21 0x22213d28a5c9612f24d45a96522aac8a1292256a796310a2f48b85ca0a34492921)
(br 92
(k 8 27 0x2820f23485b2964e4b789485b2cc4541094641456d1109686951c888a39aa198a488a29e10e444a322622c4493d27216c8a8f61bc4548991a2764b42cd5b4dc0f6224968ab1aa04c870a326c298672e609ab18790de16c9c86911a4ec47a561471a43d88d45c10e51a360b61dc468a354c4542a411d394b48282cd394d4868598a908e2744c87b4a40ca59a3604614c748b3132308104a9132508d60ee30252ca111a2829697706958c2cd3b26e12225a4ec4ea52a985993946c8983788d15652c9ba2a36a12d1b423845604689492364dd1110c1a46647711a1bc2d96f2962849c9372221ec57)
(br 81
(k 3 5 0x7718a1d43d8a9)
(br 33
(k 7 24 0x5995b27a15c3286b2a62244886f15622c10a4495922e1e4a492d1a312944d8126c1ad1104d49d90a295211aa4b4ac91723654c26c8d8c2c9821c4888b13a89b061251612849b0ab2943788b2aab182143498125a89a2a14a122295130b2554d10599114ec8692923654d6f05e87b116a09110ee344530b34e42ace91130ee1acc5)
(k 8 30 0x2849691b24a14c94847aa64145a90d11a21408529623d63504549932924e44b4692e62ca3a41d85b1561243a8770d690874966137504aa93d1663e81a49b5dc2cd0d05989d1d21244590d0ee2285b1562443a90e136468908469d2344958a660c18d351210f223cb10b145c8d859a523540b31d21244790d1acb7b562442d94b30646d534ec3d80d60d61f5410ae344850331dc9b0688511322ac8292104208c6b11e1dc348752840ae509522c643850826c948772846106c2a41ec4d9420ca598e91aa3141f48f0852ac43a5a1361a42f0a916a2840264d8612b621c298770c623d930360bcaa8c524a3a4a50318ae488295490fa28e1ec348910ee2345a93612226cbd0a0a929a8e90e94b4252a492d4ac1f4d145513))))))))
(br 97
(br 67
(br 113
(k 1 0 0x0)
(br 195
(k 8 24 0x2162564a4b5935161484a08a28b9252a690d47ca78a0ac60ea47d231451524344e889adea48a3a4e23e504949272c651d150c9abe5ac4250b2f653d3910d1212725bca092b21249d1f0c61c81f4ad02e52b1d44e94258ca381ed6144c1f49b0ce2cc3543f10c1d4518591fc1d4252509092745987f04d93a19ca90a935485050a9e20c47d3f2c62c29194727242c688674b423e4ad4529e58c6a868a16564a086127a42486aca0a6a4e44d2321657c9f9632125acaa8d12f414260c432e64fc41893a3e0ce858b311e4f511)
(br 43
(k 8 25 0x11f14b2748394f49c4354725a0ca4285697a13b2443288f936148aa84d8d24448f87b0f414b2748394f49ca392d10a2891310716c20c0dc9b212bb856a4a05e2c8248bd1f4688838f21632224d85b1aa2e44595220e22c3d9252226ecbf888a3e49c1f40b2a38ea49c1ed1f2220f2928b50898f26a883ac625a48c8690516a5049094b0c65348897f23e9d90620a2b44283d0c6494064710711a42c82c8ca2264ec3f26c1f43a83aa3e5c823ebb8560f2a78b5ac64949f8765081fa1613627451c6313b0ec9e97f23e2269f82de919424e4c997f22604c8f9064787f)
(br 77
(k 7 18 0x23e4ad771a707f5ed3b11658c14c810562461f8671114a4838114928350be1c4a10712d4848590f221851a160651a4899092521e4bd90d0ce47888a960d21849696521258c898d109d09d2845190b5bc0b24e82213a4283091e1461e4b58f6204a5a8e2d623e9d9770d219c8588f13b51c83850b0252cb9)
(br 89
(k 5 19 0x11a1072e47524a23c868bd16a4442a93d0a6194568850da19c4887f)
(br 63
(k 4 6 0x9d0b91944281f89d1f45e8b5)
(br 78
(k 7 20 0x25249c6883f14205328d2b12d11c142a38d148c2b4b587608651d6314752c2850b11f2c6478508ad0ce0fc47a2629626aa388f0d25145353b1474e4284b943451c23c8f942928299112564945492d21242c1f4a391f2e416cd111110c23d7f05495a4284797a22c20c7b16f08f2d68f94228a1a4888a49724e484946bb82e81a491a8e4549391618c1f8bd0de2565185b07d14c2841890621410c3b11323d07)
(k 8 29 0x2c25245a8bd04644c3c88507e16c2988b12917252429b3a0fa2e48586f22a4142a86d0f22145a9397041948d35e1422c93d0ce12b28c2e47b02301c2483b24e1462e48493927a2b43385e2522e4530a142c28d250a117216d071211640bc6a91524a19c298590922f49e88d15a42c7d116142418ea1450752569488307642c1c9421422143883915a468b934435420e47c3e86f0765552927a494688ea14c2c83d0ce1543683a96a4441848b17a2144683495a2186890212752c3196327669c4590910a2342991327219c2ca1a13928c8685915a2045e83f0ce0ea3c91110a5ec8391e051a525092110a3449c8bd27a16c408490a62d491))))))))
(br 89
(k 6 22 0x2352327e444a793b1251ac488a904e8611acc192d26a08c3194228e0991305e28e8591f0561fc2185b29608e3d85f)
(br 63
(k 6 22 0x136b78530f62344581700669c3e81b9a213a0830159625a8a55ac9b06520a2d44127a05cbf84eaae106688329721e4378588f60fa0ac3a9522b85b0830d22e42d88e24e518e3)
(br 61
(k 7 42 0x17754c0948de52c1893d54c6a93926a05d1f32ec998714b60cb796b27e5ccbd9232c217a8981587653c6892b0a60de3581387e094a9665c0b9550c64147094f2e61a44283f2ee04cd392b26c8996b3065bca3aae172468938ce0c24584d86728e3c84314608b55ca794b106238e305e22a2f85b)
(br 143
(k 6 19 0x4581363082b22a28e9c9051c24796f2fe2b8a924e2aea5826891152294359571362985f0379052b48482f28c54c958b50761ac8592332661caf93b07e2185b)
(br 81
(k 6 27 0x19d4722a4d41c91a194258911071d45682715360c949051a45e83116a0ea508b107e4449384a45e9492720e4409091162389110c2d82f)
(br 45
(k 2 2 0x65d07)
(br 86
(k 7 26 0x48c4294f06709b0f22b88d05ea8e1e40707922c20c3c9592424d41d9422468891e03606151c8893b2421a41f83115c9a8a907618c2986e0c22f85e925242c18e317b1162a48894f1062392b00b52c12917251471b2e2b9392ae1c620cb18b911a2740582721a07c5097708ea592529e01c9583f2a618c2998349c17843)
(br 35
(k 5 22 0x5093a418810cad58d605c348bd1620ec158b90ce55c6f09d11a285472960bc218e3)
(br 94
(k 6 19 0x4e8d10522c4294912121e48316a0ae11e4194210b2745308f0ec41c5f0852de4d88390d13b19d2729610c5482f)
(k 8 30 0xb5116ab90d3060ac68865c570ea0929423593a0ae3282845722c2841f135354b988109b0a12755327a0ca274b52560751ac070a12924a4b995f0fa8681aca90ec2758341c274b10429522d46708b0d63543684929a4b4a992b00e1d426c8111a1f4c19720ce858158a610c71820a42a0e55c06c1a43a8630da5941d8ae0572143a8d6123252839a228e8583aa4238c928c0a56508328851c60b88110923416124a55cb690a1944886d13a4ac184632843e88111a4d8b78a390a3384188d454888b11351a20a148d49256214929150fa3c818486a8e5c8929c20592c53923c03a9421b4348d11022c48f27a1429283b0a51ac28e1aa9196f22247b2e49c570c614a45835a2642c5a8a908f2e40b85f256152084b2e4a4869831aa2346f2de06c48c418ea13a9585d0a3ade349420ea2f894895a1241451c9ea5a4948a89d2942724348f2e4434b10c68382f1c614c37)))))))))))
(br 112
(k 8 23 0x5bc772ac568670b51292b49b0851bc2ac8f0ab1b44dcbd0a352c1d4a91571474b45491f4e415a94a4e0c54b4590c525a38826d2925a3e8a29112240865590b11615cb183eada47c9d89493618c898898fe11c4dc6722e908749630b526c3a8670f628c4787d0a34a428cbd14d2c44e844952a48568478531530fe8986f086559390430fe5849490b28c23c49ca318c2c54b06715a54a4a14618a144ab0d21365689297a24a8b8a09494a45bcb293b5850d09b11e1468892721a16cb9)
(br 89
(br 132
(k 8 25 0x96853cb917b4e44453b29225a89846ca91425bc2986711b28c4da3e1425589c9494d417a4d57714626c4480b2268688d8e918a42c3d90d48446c6311b4a42ac94a8e38c8709d9725d44d8ab28a2747190d29e58c14243a420f647d6f11f1774ec2689b4e444c6711b4d444d292a6d382982995616c3d83721618c4186b0872363f8671364b41fca388da160cc108630861ac268b119444c9d9534a4448e313a4285582391a4b451c524869591224f4269352a62c5774e43e855a9a10e11c830b62ee8889da362e48f04f4a098328e5bcba8bd2b64e577136584c986329247c7190ea599706f2422a43a8991721ec9485b11a09cbb8a106e44c3f93b29e2ac8d89155c46c4389d15228c4d8632a6136378b78ea2dec182dea090e9489907f1ac4b54711b0cc588671c626a4b4a48e32522248f14144507)
(k 8 29 0x13b1061d43390b14253c588948b113a1247191524a18c2d88f1062843a91b1523f89d91a11c6a8a30f617c5bd3715625223c4a46920e0ad2144c89b0f61365092903a91a3284289b2ac214509aa20c20c671071aa5a85e87b0d2a883484d91a74a261d22b5390ad44469d3721638c87089a0e25a0a9285110a10dc628bb92d2d44fd4712d41c5053509943447d050a3a3e8a854a2620e194a48512823a43d86726e2447189918a2248a86d23e26d2921c2444d044c8d41c5b14755c358859832b6146bb9530fe52c8a8adac60dc21c672762741fc8d32e0fe4d833aae08d26d370671ec6f02963496a46c4b4a121a51c434285471369491521c1085b09a0dc5f00fd7f21c4686b28e14c2685b2ae10e889561121d49485b2ae02e2387f20e19c21c3f23cb9))
(br 85
(br 67
(br 113
(k 1 0 0x0)
(br 65
(k 6 15 0x23689847ac611ec181c43b8611a22b9424444dc9b24e21249c528bd306b282b85e11e298a311b0ee49c9c85322215a2b8891a251c4789b1d21b48d)
(br 155
(k 1 1 0xb9)
(br 33
(k 5 14 0x11a1d50928c9d85307e4442c8888a12241aa5082f2225c8869362825e857)
(k 8 26 0x44523018448c4b252554488ad5142994a2369d88a1726287516b0454ac9f97b2962f48883b36603ca794927664cb189b10a5bd0912327653c959632229385191117a49c5c9470b60ac8d83f1fc14a9193f02649c47847ac62b83f88d0610a90891848f1165654709d8ae4549e9292561fc5eade11e9683ba360ae5042f0130aebf80f08b49c298c196133657c3a51b13f16c57d6b09faee9d89f92324a3447492908d61c4b49fb3645451d6b6042356f19949d1f44c2a43c88f11f224868b9050a8e53cbf93f2f646d2911349c0bd63183454a588f9294ac0652d14754444c7f2ca4e449d1135451c4f43a42494907e0bc8aa826dc968bba9a28215c7732689884aca2821421dc2942f1226dc4e875114a305dd6144d3b05711a21489a4e1135342b97a24688ab632642428c4b509252ad85189168c48c51ac64ac1791b0e9212214b18a1252528508e911e48c4916566c4ac7f17235517)))))
(br 47
(k 7 32 0x74899019852a8264ca788111a46c86aee14c9697229a23ea99062842565c9aa1069d88a84544c7704e1465e8430c669c588e307f11a2e5170bd29658c268a127614c8992726c3584191e172888b1838c9d8ee45c9389b14c8da6e12b23c1d95b0d608c2985b2a628c7191323e4dc91)
(br 59
(k 8 28 0x4ec9384848324ebb89d08a1ac5eca790d14c46c570c24b454cd52b60bccd8b51470991ac479832364442593b25a0d66a8a3b360bc8f8a10fe15c4597208f102a09931a211e354a98b91a22ee0bd4116a5281854116c418e90a111e236418891d28484348f1545bc8d44c60ca088daa6b282652136a54c468712825244e892a523a417a4623e5045088b1d2444478921bc102264b913a3a45088311e1723f82e5272be1bccd8aa0bca31772ca1fc9d9270764ac199590d528c84a2e2c45fc1d2849450564848895f276b588f22e2e4958c9a2656cab9370d64d8e3)
(br 3
(k 7 28 0x26d471132a608c9f86333e226cb94b086a429d8a3ab65fc48caba4e2ae88ac6222c395f056d5710649c8f8aebb844c8f2b64ac1191f2962745a82f1360985b1632ae26c6f08345c1bc52a6e08923c9b9172e471838d2714c47c3594d2b638c258b110c20c9ba3608349ca3)
(k 8 33 0x49c0a148c6b2442584e2c44596f2b611e4d86a94a16c3545c9270dc1989191a2a68f82f1c644c104369530ca244b29590f2226ab886a124446885493615926c8908525a4442d9650cc48d3913b4dc3794f0b5a3e4dc51d3b27252cb191125a45c2197238c938ae0a79632f64ec508d127a234a684b25a184830b6a384188994a28ea993923cbf8295136dc52d970760148a10f244c8315ca49410661ac494219492249e92b04daa64ec9588b0d61b8a698a05c228d52ae06b2446303f3445ac0349c2c4418d51bc1362945711305c1786b25600c2daee2ee16c3182f0761585948345c0c625a44c832ee2b82f0d64ac3782717a16c8f91748c20d1b03b24e5c88b94638c7f)))))
(br 77
(br 59
(br 113
(k 1 0 0x0)
(br 137
(k 7 20 0x4597b14d1410812b47911a198bd1772d4036ada0e19b302349412a62045e88d51c438a387925ad587b1421531215dc348a2a8257c9683db02234a11021ab51c96a0a19c4a45dd0d2a65044948507b23436286a0a2dea786755c2050705dd4d2947903ea4a08d49484b02302b793b0f2df81a55f17a5a83088d13a0bc408b50f2438860872eebd83f1250f6a38a388d0ca4ac3f89d27657c9297764c5ece907111a205070670bc83)
(br 92
(k 5 19 0x4b46f1ec0d88b05e2d49d0e92042687494a23c1a49911a11a3585708b4ec3c87f)
(br 71
(k 4 10 0x568f228c438a103292b48c232a61ecac909)
(br 155
(k 3 5 0x1ed735ac1792b)
(br 185
(k 6 25 0x2ca0f82741f52c5bd2351cad87f0de14620d1702968494928a4956b51cbf94f2f61a4ad81705622e9188b8f64a4378ae0e94248d08328ecb99b0b114b146529115dc29684aa62b65dc515050f62843c97b11a15d57)
(k 8 26 0x9d929212484cd92d0f60b113a218afa1224e7499b0fa13a0d88f85628420cbba9aa983b14d134cb854c5292120c488d10361f45a8a122e114348991023f84688b0fe20c2f2b60a58fa17a264a122a1fc49c42529434bb92554c26484a7224e4e456a560b115a10cb79470a22655320a2d46885a876084cd8670fe348a9b6607d49c1fca10ded18348a6a1252854d270fe748285092ee4ac7483e518938b11ac0a529a21238814a524b4cf97f1d2a986f0e90b54e4a7aee4ec9082f20c3e88732e45cab95b05622c5709396f0d61f90d0ce0ae3d86bd9351c51c1f0434ac928bfabe0865bd4f0b7afe4948b02bafe5dc929392c2434a387f52c5541eca10fe5849290d1623a43b1270de57c9d9c735e6ec1d9a325664ca78ada961fccd89da8e8382644d4839414a4a11272d4379391d25188890528e434514a11071c49693d2c2494a6aa6276276bb9532722768683b47d23)))))))
(br 67
(br 113
(k 1 0 0x0)
(br 133
(k 4 10 0x25a106b086910a2128f9252225dc91937)
(br 66
(k 6 27 0x2745a83d0a916a3a410c5915c2b4509391322d48d0e91e42753705691a2848f1021d22341a871062204889291162d4338110b20a4098530aa0943f8bd2121843e8a11321e465)
(br 136
(k 6 14 0x8d1521061bc9d1121125a87f11f24e518939452520deaa87f34492810c48c572569393b2e60f6478b526e4943f8832841ecb9)
(k 8 26 0x9d16528a6242254126e5a88f0b22a43e841d2726a494c98d123e5cc948532460d28288f27228cbd0571ec2d4510e90b23f847c690fa9684247b14141c48c9d1a20f65045486513a9493711e0f61842e84b1322241a8b518c504b912514d49ca3284272868b91123c81d9231bc19c19d810fa2d4d388f02c9423485082614c0fe348bd28c9b852c570572f4898a3112418c08de3023c830841a3e4dc5c8991021e43783d8fe224284b506f2746d42b88f0b5295651072f58909d0fa2843c8508c21062e84487a23e328328a21065a9370dea687e0a1252938a922a2ca9c85c8f20692742749390717242438942146968bb8a213a3f83d8f2b78184b95040c63086d13a2b43e8530ce4788101c4ad0fe5083d1021b4338ae1129b847c3ea4e0d45c8a52821c41721e91212c5e8810da1e448c610ce1fc651231bc4504e8e92d43e92d06328c3c8d10ca23c28c2b8ada0e23ca10e92e48d)))))
(br 71
(k 7 20 0x13220a2e44e9172224682695a1052949c8890fa5341692915242848ca51722643d8a215a1f85288d1941a4b103384b15a2c48d18c4e4bd07909107a2b4631521eca997b0260dc5c9420a14248692907e2c4a98bd23e0d233844a0a2e49187f28c2845856f2729b8e3)
(k 8 31 0x14c07c0a62f49391112728d0729a4b55301f55c3193714222d5b2965ccdf997035a6eb188886e20e0dcb90f61462f624e27429b26504ac851a1257cbf8519722c55315b61c409970665ccbb93747c09d49c672b2514c088b1b128c8a9b732e5fcc395f2e65dc830a69112b2514459a33765fca796320cab893a0e1acad8ae06e0fa4b5071414a4929611d2434234a11632f4a98a323e1ed230bd9632ae6ac5745c19d0b1c617a093962748892a644cb51420b23d8991022463787903314c1785882614f0fc5299b38e55cd592b2d652c859732128b8a3843424a1f97a44c948cb94ab58b1afe1524285489a2c68892d0c22b85e8a52528b8130762844c84b2165dc3785320c15c3d9112e42d4a309d96213a528830831621463788696a2748482b88a2467497a2aa1f5110a50572d48504b0de5083882f471152084408e90b22b8b90de1142f49d0849065887e1724ca0e38c7f))))
(br 71
(k 6 18 0x438a514908e2722b6438308ce2944b47d1520ce2682688e8489687541c8d10d0fc424a691724a5949c88920e16c88a0a1062a4bd088869194910ee03889643875152508b9)
(br 82
(k 6 14 0xee12931468949194256a09172164b4b50fa23454c469d20fe234690a08831dc5a87d09658c4686919c5e8419290d21245c96311a568e3)
(br 132
(k 8 27 0x760b698ac095527a2968ba362f4969930c54a452d5329213552d0d07755c52d470652aa434449932b25841d94927a444a392925a8385349490e47ca993a0ee20c4e94d20e11c3e841a36236b18de2b620ca68870a99421d911256938525172224b53904387654c0f92d2164a4670a12a4408268872a6075152524a291728222c2390d26a2e6a384d284338f62245a817c238f61dc7f06f0cc4ac1bc5a89105e4e51f34a53cb185b10e0da509320bbb4e16c8709a11ca39570de85972112748e3)
(br 55
(k 6 22 0x132a984c95b14222c23e56c9e99b4a4435392823a4909632444388f88334431a4e10e47d1b0b965c2580b8fe38c8581f)
(br 65
(k 5 19 0x1112461545ad6525a5dc6282d0ca13a9588128238cb18438508f61f4910fe2c45e8d1)
(br 92
(k 8 22 0x360d521a1443e8ee16a1a43e932244264a149c1196309603faa61f4b18692164c8a117c354270d522c2d89e89593f2928f9631d24349a84ad4127e0c21a428a4d54f1d49390d13a94888ac6508309290a116a47c749691a49ca0a22256c8da5a23e2568290d20e53c5b13f22e222a7a1638c6890e0ee10e26424e4392d0ea2646a95333638c4e8d2134b184b2d4670a583aa5251c2e8178c2414b991b2a65847721622251cac92d2c28f82ea8229e0b82f8fe1342b694a1a2e61384388e38c7b)
(k 8 22 0x4382aa4a43188a4348724a0ad21a10c9290e51c4ad571a4a11322c408c3f91a0ca3383b90213a234338710660f411a504348ad272438ca11c11a1dc5690e4d42a9152ae2047d34468ce911121a1d41c8a9092264948b131452c908630f64944ac9a9411124693921a51c949233541d4142a287513a1fc344d3a3e0fc0587b1021429483452b35447c958d5296b586321c588a222251c838712ee4e4748b113220553089063272348c52fa504168e91aa5a8e3))))))))))))))
(br 45
(br 112
(k 8 28 0x4ac4452926655c388bd2825849082e43e96e96894a1a1162b8629d216e8b92506f2b412228cc52924948688d1161f477056952338418ad12229e298790863a43187d13242858841a1a9d89d82149f15219c4c9a332645c9c8a320c8f08311a2448b8770a996e18c5898a2584193308f28cc997322e2f82a45f0ce584929630962f49d95721a45c890fe2664a5131331474943b88696e18b27d290864ac908630992c455cad22245cbf09f25a594909250de2142b9931221f43d9571062dcc3)
(br 132
(br 84
(k 8 31 0x532e46b0b908c269330f60ce5985096e17225841c751f413e5c85316427c558a161441c5f16b30a3483a8990b320a46a7a0b92cc4f8690cc1843682349f2843e91e08f02f47cb90d221c550a112b1d49e9050aa2c4a3089a7a2262985920e6181eca113a30c8290638c1724449ea8a38c41859a0a5f83e97a2c22dc4188f18642832e8f91a0c31668fa0a20c5f86d0c32842e49d17a08f284bea920756148508745c8909d8b311e2145f8ab55c23c5f8fa1ec1f4550da1426188291238815c5b8214b72cc5f89d1f43492d045284225610a14142ccc31c6b28238ab11e11f4ac2988b29e0ea559070fe1ac27d132e6438438fa05e1988986e2644ac6f08594633855a2e1062e42096127a1561182f08f1f427c3922e19c199730de2b837a662ae5f8e31570d259823c6711f15c9596262862885292514a984b16628c5e85522646c9093b1022e4e9)
(br 66
(br 113
(k 1 0 0x0)
(br 116
(k 4 11 0x12d29e54c898811662424f91b0b34ec58933)
(br 98
(k 6 20 0x21c21cbf22e1ac3b85f9394cca987516207720cb706617e21c8b13314c21c5b91e13246827cbf083244b30489322a8ab8911bc2fc7d08913244ca78872c24e4ab)
(k 8 27 0x16e166558898fe1423787510219c1f499091174258470b722c2fc5f0b289fa8218c3297309d1eca111a2448709103390e1d85f0aa42c2686f0664f82450d2923888f8ab14c27c2a85f2ae54c489730ce1dc959172ca2742386316e14c1f4b323c1423e9610aa17c4587511a23c5987b13e4184a48693325a524a2ac22043287f0a6618558269669c83b88f04796644c888772444187513e30c2386717e1564c85f22444c27cb30aa4cc3a8192161ec468478661644084d20a20c4c82b97e17c61a7a1224aca487729621c8b92d066184298430ea2744c97a08f0968d9492ea55c8892b116174238890bf0d64ac3b9564e44687118627cb1089088929264bf129614ca95f0ae1668b85f8b2166388810ea13e4685992221c1f4bd10d30c2443e96e41469))))
(br 48
(br 183
(k 8 22 0x468ab17e2043a5050a623c2f847aa64341563b9450be3a4958bd0fe54c4787b44c7182dc7d20e5985b88f11a2cc6906294223c830468ea618438b711e2ac5e88111a38c59850986228479620b91426287513a10e469971130eeab83496e2cc2e4c30c50ee0ec198b311e30c4527c2ac468c306e0a63149f1c620c10d0e4bf1862f43e93a1341c6558810f627c7708d2c41fcb30b313e2847191e0fa8b8ca29205d27c5b8b32ae6293d1021343d86d0629723a83b8871942ac5f8b117a38c8b8b317c99)
(k 8 26 0x21c4f4c530a1d45f95913f4d418d752660fa2689aa520d2828ba84d27c28cb10b918a4c8a691b27a13e8f92b09a26a949051d23688b846a924b45f8ab0c52e467d0527a1343888290218a2cc318590e238c7517a13e748408892b22f4718b311458a720a32849591f1022645892d16e5841b43b93b142114ba98b25a2dcb0aca16b1f48f93932a2c44c88113e5854909a1c4194b31351a4284348a491a444b0846a7a22e9c85596627c5852d03e91a3288d9322c4c51c60da0d2628b109a2047197e3a44a46647490e205050210ae23c3787b13e4342285052d08a07528d8507638c5987d2844488118525a828bf2e58105c94220c41d0d11238cc3161087172868c30fa44cac911135524968e927413a284630be2e44f84ad3b2aeb58ac86e2f48891f25a30a948949864fc8988b91e3a545))
(k 8 26 0x9f2842b86710621c2848b23e2c49d87d17a03b1324cc318690ce628629661063e8259162f43d8508630f620c750c52c4314870531d22cc9d09f0b9234438aa5b8508b31942cc998aba6a4a44f92b1725f85989a9426185c9330b92cc74a0a0ee1bc4395638c28c28c83b3e53cbb93b2c6142618bd0fe3a441cb31110f627cbf0bf2c428c8f8b32ac718560672e431423d4917218a8f94626a54db31495cc47c3f8912cc4ac598a0a3e4ed3304888f0ac4696e16e0ac47ca32a64a4b78910a31b50d0b32fc102969333a42ac438a32f40ca28c692c47188313a11a2cc20c5991b23e4349f0912c43789da66276a48bd0b920a1a49d08322c2cc418ca1665f85c90d13e4388b9d225a2cc888bd23e2fca488725618cab1c61e84e89689d4a4518b130d39))))
(br 139
(k 1 0 0x0)
(br 92
(br 138
(k 8 30 0x1332c265cc59772ae2dc95a3e2acc990b11154c42d2d28e153585412a25e44aca9a922a64ac525334a467ce910b2663a4b3b0a38c2461a296a924ac71871a22b182dd4908e2ac919731c64dcb31291534ac9b92d08e8390d0751391e46888f0fa54caa85853527e4dc3223cabe41cac96b2a64a43a555524be856a822724889587d1411e4d50ad41413e5bd391952a4ac8d52d641c559052824684d44b2aa2b4b590b26e4a49588f986ab88f9660754e44395127e5348296b1a23a49493a31e42cb59852aa246bb94120e4dd1107495725641ca090d20a34ac6a28a086a8919568f9332e655c959290794b427c868e3244504948f61564b4a90d12644a5050a913e6182ae3c91f28214c9f11e348559662744147192d1aa41c9587513a2645991a25274a2625207d4a44490b10ea489f296584b6967113554869451d24445253911358c8392b26e38cbf)
(br 84
(br 130
(k 6 17 0xa2a3e1552ce88a4655cac89e8ab91a968889465a49989586f15747c4786b2662cd2908d1572f68fa821234ec9698a23e222949852742528f92d44c748a291125a314a1)
(k 8 28 0x2f8238968ea17c8885327c23e3a92d2823a4ab84d20e11c3d88128c4448906b2222e843a762820de518e90f63e83792d30c27c838e31165082ac7185329e30c3d8890de15c21c7194255c9b93b20e19d2914506f3149da22228164791122221295a11259813e22cc31d49d07d09e907504b693912d4ec4494726e11c4ed1116619cc50ab13e3c89d0f65645691e11121c7187b08e19c28a8893e30c4791a06b4a4599531d227c0f23a8a113e54d55145234a08ab11e5b86746d0f22848396308f4ec0f2438ba27645894a7a0e21e443875116282948e30720f23d8949412844f43f8ba0a31b4d14b41bc810059735148915712d5045091330a554a286f1125b4a591a28213e8f8a08a62ac8d83c95516614cb192d216519072462847189ca56889aa16e1c65552b11148c8d93b26644c1bc448ab16e1ac71851a96275291544e49694522238cbf))
(br 156
(k 8 24 0x25a2cc2cd6f14630ca58ac85e186b687f13525652d0707f15c2dd7314f14f4b42b8ee51c31452d2955c54c5992b20e9d85188f42c51d232662460ca4fcab8b34b54909a8bb93b2ce55ca3937332b986b166ac8ab2464cd1f01fc85ab2a98a30c32568f828d735b4234b317e1664ac5195648c999aa1814ec568d517e27c618a3292868438c32ee41c9b92b20a53c55452d6f1714a4a699911f71c5bd0506441535266146316b7a1a1861d294ab229e1bcb311115a2cc828750ca34888a9212b2ad3b08115a55c6294921a3089d1332fd45)
(br 165
(k 7 22 0x30c4ec8f9811329483a5295645f8ab29e26629848a6a16e958b31d348c3f89da0e2164ad771c658c1fc2ccab16e8d851d452ea1dc438d530a6448394d2c258cb68c514526a4ec504d54344ec585291a241cb19594142cce9184554b694727e2aa9d8a6a4620aa085b5810ce22c5b8b30a330c8fa7a13b5551b1072522228daa229e3a53311b1053a50d0652fc4a49e94d0bf434d509f246b18998c2ade58c918e34ac3d)
(k 8 34 0x2822690d2d62243c89913a2b4b991308a1d49d82da8f93717e15a8987d27a515351ad204a08a2ae226ac289ea761aa55d0d4a40a31f52923e1e4d116126e5ac6893b11e2268f93329a8281569488b3225ec47a5a0874a44c84d3220c4bd88b14f274479425a46884f8f206a56941276435490a0a9e4ccb18892d65b44b5492e647c9d8992266284f8691427480fa13e30c3491f1455b4188e32842590e4ec388b717b22ca083d0d62c26a845a7a08a268cb96622427c508da0ab194bd94f17e2249d9610da40a5234447c584a1414478a094f20a4cc9e93b2da1e4a4a1a07b14255d2920e2cc44c4711e17e4396313d5245b95109a4c823e3b9331861f4811a208a478a3292224ad050a9e23c5b92b2e647c4356d27a0de4488696616ea49610ea264c510716e21c5087d3a581)))))
(br 97
(br 113
(k 1 0 0x0)
(br 63
(k 5 23 0x2746f224b30fa47c2f86b08e10a4194f2765dc2a48728e13a5887b2d622c3c86891a4342cc91)
(br 104
(k 8 24 0xa28550750ae1741ac3290a18c27c6f2843683291a1523e8948a62523381c8652ae19c9d0794e412c7107d4544881f4429770de2b88893a1d4a993d0c22d64584faae05e8389111a56852ca103ea1641c42c6b2a444d970a60bc4886520c4dc9989d15a26e2b9971135dc488530860bc339532ae3d8184a10de42c5697a08e09f47c8a9072aa1f45690e5182524382153b28254c859065086d0e20a94a48b0a1244184a30889212a4999492724696e27621c3d92917a4b44487d0d620c81)
(br 86
(k 8 27 0x6523e4fd2527614d6b2ae28c339531221643783b24248d1102a5112aeb593d10a2cca985f0a619c27c490871bc4881248728c19443a2a9488d085a2252c5988313e07c99820c875bc4891509da2265c1e8752660d49aaaa1254450506f54c1bca308a90e32821d2951c9d08925261c2c85e94b524b39511295343793743454c3393d1220a2a1658cbb94b24654c57444ab86f11a112518b150415c4a42fa6e3081522148a9355252927e4dcb28bd2760bc4ec6f22283847ca38b352c23eb593e55c8385f0760de9193310d2b233883a7623447c9d94916613e868bd0b232832a169c80a63790e22ca38570f655c838448ce454188999660ce418184a30ae3288d07924481)
(k 8 26 0x2da4444f8a78f61462f8bd0438f21a43e81e9461ac4888d16622c1847b194ab8438de5082f09111a292554829252a24d44ecb082ba4aa7832a8222230815ca6a9e11c8f92504127c51a5224a44442d4f58c4a49da1a0a790a94aa628213ea787911a21c35a662921a4419792aa49454a5a50892a2a5b80bc8696e4ec54a720a92dc5308319c19c328359229e848c8994b05f05bc3f2746a88d0ea438a297552410e5488d0ea9081f906b5823aae2cc1b48b05f05c316a59465086f10a14c8a93927a0de3391221a10e0bd21c8688b28a554ab953122949970548d625aa39551224dc9f043a829294219c13ea085517a5b4ac8910fa28c6f14711a2a5151970871acaa9572d64dc2853b22a8884f9234e507)))))
(br 89
(k 6 20 0x1622a41068a8850c2434589570b435905142234102a089117e12c4695621a2f88393e0fad98429d24843d847)
(br 72
(k 4 13 0x41cac85a4a4214e911620c469470ce1dc7187b)
(br 51
(k 5 13 0x2a45245885908921423854aaa43451c9f2fc3b91f0ad23c2a48d)
(br 67
(br 94
(k 1 1 0x57)
(br 116
(k 4 8 0x4f8a391b20a5acbd93b50427d29)
(k 8 28 0x10511a12947cab1c62984294205c5dc2b0169452c628454a82484b78e32562149184285846128413a1a4368c547ca9032ac26144690d23e4142987722a998cc95a28eb7894a7a48c9593e0a951c6293d0da1dc3084552927a4296f1635dc95ae647820c3285929223c6127a3d84fdb911f59c59d850f638c9992b0ee5bc9ea3611f07ec084498518512c5696f25611a3591ec381296ad6b2844793d15a2525a49fa8e2c64ad151495bc828e341c6140325598a2852d096a8257cac96f292344a690d24251d3b0969062743b8478c50ea5dc9691b24241c46d412849580c229e4f9876ac6b2de252185472ac71aa211f3142192b21a41c428591a21943b8688a398a2b49d82aaee5bc3f95615a3487d1c6264811070830a910a525072669497727e3444143ba564844eca090714c4ed2d14720ec984a4a693f2565090524a4b42b97728214151c9f2424f4a88ad1ec41cc9a2a38cbf)))
(k 7 33 0xeea0b326cd1504482f1d2a089d0d609c508c21147195611c34854ca0a0e0dc4784b0d25482fd152c438c8d055c8f84522483883a464b42e94f157484469562741d86900610c318228463441785888f1dc1dce908391e5e83b94211c358e31022b84844688f8b68ee28445599031564908591154a446a8222a17894b2617cb78d11d2559331c62a4ad0a11ec2a483))))))))))
(br 51
(br 66
(br 97
(br 113
(k 1 0 0x0)
(br 104
(k 5 17 0x8309494748c3c8312264cc2189f0571942695a26c4e86b0b72941a48d)
(k 8 35 0x2e8355451454346f07a1c44a50927644c8394710e598590be1ac3e87b25611e418849622ca27c419290b21c45b85324410e1ecc08bd4345111616e1292dc2885d2424443d9252264192b00e42c2f9230b710c9986b10d414b392720e2cc5948890921c44c9f11e4d81645713a2125948f2944248d08f1e44dc26c5e85e8b21341948911a5fd0d2562c43c8d52d41bca91652de16aa39270ca26a3c882b022a4c189088f42c9981b89d20a69c4786f2ce9c8379474ec1e4379832d24dc829392669483e88f2161641898316688821a828ca5243c8b30fa2a4c18858de0f23a94711a4383784356728e4797a2824a49b8cba7620c9c8a3aa61523792b3068395a11e2cc23c7d0c22d4849290f29688593b0fe4249395325644c589630964f4c194b0861ec1123f9662dc2c56f0ad51c1bca914a06aa9658c9392b1bc9f04795a2888b08f0de8286b06f13e5a842cad23557)))
(br 113
(k 1 0 0x0)
(br 95
(k 8 28 0x2944c98b10d5945b53b2561c44492509193b15a86b3a21ab38529a2292c083d9532822829d96124a0ed291270fa4ed2d02522192526c9f16e2c4568330d614c6503f88749cd50b70869361fd2708e24e3e92d306355790868d25989384da7627c5987b3062b43b88b55c26426c27c434343f8630ea2c4468a910e11a4e84e94a13e56c548760fa6a8a3a7614a5683e85d1aa28e868890ea234434b714727c3d8ae22c141184349632a2234b493d28a495494cc4952d0328b20f6549a28984e835a4e8882645990e628438b489d294949d20ca29a2964389994a20ca28ab89b4ec0f690ac2226a0a1a59c388b3a52252628435492ae9c889a0e24288894a5a147434a09d213a95a1211a22c2124593e07110e52d470461d49591315a27ca521614a2b87710d1ec8109f0430c62947490b26c959270fe1dc1949909f0ec27c8106322c5a8ad152444e1)
(br 55
(k 5 17 0x1624344e90725649c45a122342cc9f1221ec7492515a1d2708d1)
(br 89
(k 6 28 0x4388108993e58483889132629251361c43487d04f88709f55c8397f22e2245e96a20c244b14340f62dca893f2b64cca593925a4448387128a3a5052761141987d0d29488995a4dc2248491e2a41ec4193a102238d5)
(k 8 32 0x20c688e110e1ec938bd1524dc4e8a28e12b42d4a51d2129145434708c221a09a7096e1749d86308315c057434b708a2c90b0ad1a44c89d8ad2f42525b81c93e1e47105742421a194b713e18c3c91a13e05a27c89877434424bd2165a87082921212c2286920e56c859330c614c918431323e81ec4316a358d11d205a27c8b81097a494484690f642c3586326e3843e8e91a22642992324e1e48904543d8bd082868653261ac2b52315c18ce92522642c9130f213e3090b16e3443e90e07d1092d50d15a3441c24f8f23a43b86b132528a903d8bd1d23b8ad07b11a438452162a42b4512749b0a53542d4528c52041091d2484c49412fe1dc3589922e2a69d8a5434b50fa2a421c9d0662046a87b16218c238c511a3f81940e48d26c3487f13a18c258711a2314448d50ea2043e9090d113e5288b1222f42383316220c8f))))))
(br 94
(br 112
(k 4 14 0x54c112274612dc318c3102244519270f22d4478e9)
(br 97
(k 8 34 0x3d82752509290e1fc2f69291241c6f086112a486d00e4d844a7a0e2288438560de494a291e296c190b28e5bc41486a2a2723a8810a0a1a488869151663e83e88f28c414470a31e423c1bc9b09b1ec23d5907a0328ae4da4e11e348b310528c0de478a324e1c88688f28a48c598471469484309a07523c599125684884e90e22a0ae4395a2244d9a208926c828ad0ea21a8a8471a24b49587d18407a2b88a8d107a1c42393a22a47893a1213421cb308a8fe274b111542c2746888915a2cc610890fe3790614720e8a86124e1e4a504a49b26e4e49e94521c848811461442382b43e936154c193d0ea28c408de5489f9092d655c4247f127274239550ea1e44091108948c5192d256294b5)
(k 8 28 0x6f12720c889632b2106a48b12721644c8e915223c5a8892760ada462ae5052913a4dcaf888a2e5bc8f93328e152439654ec688829d24b42747724a4544349185489993a48d3914a0650e2868a928c2a47d065504b185894524610c4e8772b614451a220fa2c62b8b12b4688a29d2938b5854c8a8a34e491a1a2aa7487714a4b4b50568a90fa4353b23c859362a61bc999592c61ec5188325a184748a922a4946896e15304e9061fc44a1a18c9592d0870fe998510890831946f0895e449ce91451b41947d10d4a49b1021d428a4d8b50da204224692de17c3a92d1d207a4187d05659826c378564884187d2565289e9520ca4d41596308a1d45296f23c065224218772de20c93861122204518a50ae9e8b713a82a1214a2b479)))
(br 52
(br 136
(k 8 32 0x14617221cca9172464a46288b12d11a3e837a6e136a0a4e13e3446a9b31161465c8b15641729388d60c4dc1f4b958c14c5908911c1bc9187f23c2743308707511e26cb90ae2c44c8f211f11528cb91ec26c630a32dc18c5495316a124588590ea3546287d4ec2ce1f4b915a564c192508e314bf0628d513d2d4548549075144dd8511511c2642b2e43090b17e598e309589b1c6938d511e2cc8306f112234234478571c61544f90e0d460c2a88d0890ae438312b4588549290548ae4d90628a5553b08f14411a3e8d511e38cb905ba522385684714660c3f88341411cb508316a13e2a48720a4ecb3056a0a5bc6a88110e38cc188f13e11c21863164c30c30b91543a85c96a31426cb714547c5f9c20e316923c30d3b112568b316e3543687511a3844f828d273143c9220a92926288d0ea2d42cc8113a38d09)
(br 143
(k 8 27 0x13e4241324687520a27420d270fa49449ca516e11a2955716a3a417c49d390b53a49497233e2245c89612949cd128c20d3b14548c7184189f44c21c5a88324a106568990b52444eca09721726a93714755c7196609f294478991271aa27c85899246438911d23445b8e327644c790a315a20c3b8b31c622c4e87d2123d84f87b3841694cd0d25a414908e91a20a69489394a24e8a849d4109928c7497214b4ed2303d16a5982d493a1a0a25ca2604d2d43e89905f21c688ad13b2c4298e914a42c790598de0f29a84b1322942944e91a0c84e50d0f6174c29251664a42b9351122b43e88b21620a4e85291a3446112125248c5188a9d22b45290615749c59a6e22a2341665c8b11469c8a523c2e45a9c22465144f86d1622648987d1c2294a909d96a15c4e83da9255c4c92914a41454a1238c9b)
(br 164
(br 138
(k 7 25 0x24227269c90a8a41c92883a821c42e5591d23441e4478b313e3785d13519514557cc31022ccad1620ea54890859a724e8909251d23447d0790e9234a51332c255c599630fa4947492145c30c58d471c62dc831252ae1727494149c2ae618abb3a33a5c84b26a4b4748b330258459d411129485c9211c64c89682949b0872b4ad9610ea9489d11228e5a93512110e48cb08b527e49c22c8d2c6a09331a238d13)
(k 8 28 0x2346286295218a418b517e112408e3424568a097226686895a9648c314529a20c54ad3b1c22ae0bf55c529523145154b14b58444d411c2948a592d212294e90a91453445a90d0a33a5210158a94a4b49210a94b4a08449c22b218455d451c22a8528f62264a43d1212743850d49407a958e918a2fc56861a4248c969371c2494718b94e42c656c999bf31e20cbf9650de4e49922e1395952b10917238d5905293226c92aa61461184c8a327c1069c90e10e618e10ad94654c898891c6948949091c64ccc497f24221c95ada0f691895a762aea08ab93b22656c959411c68385c87f3a527))
(br 150
(k 7 24 0x3148f08f204618b71660a955c991361ec2046296111e68840886136344628bf15c26cb083d94a4d42e8c224a55c4948f45418a47a720ae23c751c6186294204c52764e4d50519a24889c93a1aa28c4d89d26a2ce555270791ec829410fa2944ec9398a0fa2fc61075454709722760ee1644889b14aa092b2aa4dc4e8e11c62dc314bf10622a389092425a8308e10a349c9c9d227226c49cb90a51848a84d24a1f4424a90a90472e4d124238c8d)
(k 8 31 0x4d9531272fc959350f623c9c8e3045c93907434308b6a7241449ce926c3a87d0921226284e89912244c9b95316a598a0a521065288115228254c938379623843a88914a5685a89d14a264b90b110d2dc9490515a20e438e90ea314548a509215c408f21272724cc9b20e2ae3e8259d206f434610fe204548c52344a4d50224632b25b42994149c91891a52252274b315a314708a09724e415d530d51532ae54a260b74a493a662424a4529d218a3545ca565f86049b0b32c43a8a51aa2343188b23c4a443539155185435071293844f4b0913424234548b1272124528b6a4e9087d08935411aa391e1362b49587908b1fc47aae61a7616e1e51513e17248449cb50b9294ac9091c238ca307b0fe28d25)))))
(br 136
(br 38
(k 8 22 0xea23c5a8a32aa4dc5691508a91e2d42286d2aa618aa9150ea114a90a911e92847c6525211cbc8448fa1dc2f9091222fd2712911e6289b9450c35249286127a2a44905691e1ec5b8bf122314591aa1362244c87d3443541146a8750a626c9f18a1f41bc1949f2b41bd0906f26426cb196e1369b81fc6f1365984ca760f22cc4888b1120842b94108b114b50a293b48c9b91a1122a43c85d0a223c3d823d3b23449caa84795a829862461121ec9b03f22cbf2e40f4309372de5149685c95223c4dd3917e708e3)
(br 24
(k 7 21 0x6511248494a12384918598e154c2c8064a3244928570939025685fa6e13e618224244928fa4e4468ca2b45493617e11a5189b0822dc15c6d1321f4d108717e2cc28cc53541ac27c9186f54c4084d90e22c5147b06d2dc1ac939861864e4a5a0a05659816640aa630c9493f0b2345151151f44a4d50b33141863587d23e17c2c8b311626ca915523e5686a85493e5ac9f8d127a30cb790515a1142187b06f0f40c9465c8e3)
(br 146
(k 7 25 0x9b09d30c4681f8c316e2cc378a329226424e2c87d1323288d59430c151020a330cd50c36044792904e87ea28470891aa858548771aa2045184918a2cc5b8bf28a23c469290f211824e619811aa42c3f15358c948b713223447af61864f85f8ad38435523)
(br 158
(k 6 19 0x3d29606420ca90832dc244828b51c66187e0ee2cd3b09da122c4569532465f8152aa98115a5042886352c688830da0f49c88f1724149b04d8fa38c478d5106344568b51842fc8d)
(br 59
(k 6 23 0xa304084c96a3542c89b49c8b87b2e43584b084a4e2988f09f23447d3b0fa18c48cbf26e2dc45483083146708e3)
(k 8 29 0x65d09246598ad25a3142f88b22e58cc28790ad2125192b0328328ad2242b4c50b9424118b10de15a4d85688918a3e847cb911c1e52328c26d630d69389192d08749c958c541c9b81e44d9725b88388a9172824acc192152c548aaa7210e3c8a987964c2925c88920e4b54510758c56c3e8b549d5902c89b2e44c85f26e314ac9092fc21c2c49b1aa9d849cad2162642386b0da1643f8911093145b8b31aa4182b963384136a48d51c2318358790aa18c5b8b10f628c2f8832422cc2e4892521362b45999930a20c588891942e4910b30fe2256d02c9122741e82b95a22c418fa1122e4858572a45546d09f354c31c613a15220c2a49d0a21945698618645856a3e0872749b0ea0f64f8e305520421c9901b4a321c256519531fc4e86b11613a4d84c96e4dc719721272e4bf3440ca1bcd10495245f93b1321d45a8810ad3842ccc521238c61))))))
(br 59
(br 95
(k 6 23 0x2ae9390d24a5942595b51cc59370b1076124a08d518c1183f1c60dc435130991aa38c5b8b122c2f87b0992764184c9c214722cad1491330a65c92d0c252cb2852a123849f)
(br 77
(k 7 31 0x10d1d2296184792b25295f22e4b49c96507f28c5b844c7b3849d9091943a43b07b2e41ec5d1162440462e96208f8e91842a93a5044893b16e1b43887920c2e42196a05894a328b50f61b41e8610f22883d87918c2c41948326409a48c3b1d2162329151a22b43c8e10431273a4c6893ab2424b907b24e8989c9274dc8d0610f21c42e8b10791fc2e48d0b92d42d43b03e122234231c22649f07911a478e3)
(k 8 30 0xc584ca4e09d2124a49ea2648c29a8f94616e2c84faf213e3896541444d0d10549428cc51134ec1fc468a33a40f64f9130a622c5f0c614a2924c88d17224e294a68712421b49490d0a31fc2f9251324f8631e4294b102722085f116154119170f29389111a20a3583708612c505132e45b9232424ec3196a0be27c908552121324689d2ca4ec588631a21ec7491206294125a5949192b22e328490ba1ec40a4e2744493b20c4340643c85f22e5942a87b11224441a4e2341b93b226568469130b72947d0e916e11a449c238c27c8f)))
(br 143
(br 31
(br 113
(k 1 0 0x0)
(br 91
(k 6 18 0x4248986f1664dc4489d26c9c98b09b2669d8439d23446285989b10e22cb91c20a50f24d89f1323843a87d1162cc6105c90e27ca9)
(br 112
(k 3 6 0x44c1aca589b27c45883)
(br 157
(k 4 13 0x3a45c9364a43c9530ea20451cb11160cc9b8d5)
(br 79
(k 8 27 0x1125684494648c748749130184a32b23449b88114a2f8ad0fe12c91821a263c97209494a4dc4c94b1a24cc792423a49c8b10ae2444482926c1c428c688f21d82247926e2c44e8992662b44710d0874b49c92320a4847485195a5a843894a0a62821c8996a598518190b91841186b2a61c4239491664cc414c521a848198b92464242b05996a0ac5687b0b526c4492b06b12b26c7919352c9182f88920a2948689d102518470f42b49e89b1d2458528829121148592124a4dc3889904615c9989b10248ca9)
(k 8 32 0x948a503b06f01d9aa4396b28e1aa19862ab69381141943b2e43e8f62825681d8b559410c0f02f0fa1183f89a10e52808a4344489964c9985d624288b51525049b0e91364184d86f2c4a321612528a354b086d0ea42c4e88910203c4882328c4a48315a31428cd10660dc49ce954c3a45194915a4e43685c9523444489132e0ed230831124ac470b92463584cc9b14a458a98a595b21cb3064c9384316a4d9a326661d4d2165ac95885ac2162cb9470b09660c25183d88a4384d8b52aa4a4218810ea294b594720a57c489a3306ab826ca362c584c507d22d090032439123c8b121211c218710d624e4d832a1622c52896068c93ab64acd520a08a5285128c3588b13620c858be0b526c2a65047f2943a88113a2641985a96211c49c831aa0f445a2608726d37))))))
(k 8 26 0x10909b105264b9112518270ae48c2f94703aa124789102711a528999c238c2e4528e308603c3d98f44c1364c8e318a1ac708910be44cb526e18a2645688911a16a414868e911a14144c68a2a5c82b1132a40c282a122264cc9e8a311a4882d56717270899a6e14648d39029936378a48454b928c4c9391d21469089ca1a172848414a34a428c568de3842522ae8289926c238e91a23141e4890b92345053344c2249c9aa9393e16a28ca38e918a2a49b8e31aa2442f91314a23c8310920a0fe5a8830be59824e4a55336666cb598721610c918e326c3a849c7b11a5c8b3b2e0de9b85c96622a5285f1223848982767c424869211664dc948751aa9d84ecb90921463849d85326c26c5705611a435130c20861ec8684691208c748d105e2c44c8529463281949b113434830b911a5490b041a266a820d3b2266284549b2cc454a29394dcb7))
(k 8 27 0xca28c9c89b13208a47868a2a1460de424aa98529a1843c9491395844887b01d1d49f16e23c2349b166282345152e42d49b87d1642441e89b8562646888f1b42dc4d82449f1362c28a9721145983d0c29482264c8b32e45a88f08a164929aa252424292848d12e49b8830b926c2fc590d10b2314571273540bf584d14549282c91e5292104f85f0d63a86194a4e45189b10611a45cb285ca6e2b8b313d0ec4c88f08a14a6288489b0dea6870a4a1722c637927226264928830b330cd51d2548e3)))))))
(br 81
(br 112
(k 7 16 0x24e4e42ae9086290d106938ee22ea58a496e2e4315290b78c2514b493925208b0f650493a925c961117204184e90b71725048b90b2aa274b0ae24852d06924a5483b8c524a00f2dc5692552c3f88f0be30c8593f44426c1dc3495a3a4bd)
(br 147
(br 113
(k 1 0 0x0)
(br 59
(br 92
(k 8 23 0x2221bc9a96b2ae2b40646a86a87a05e1aa3a8b5116309070751fca127213a6893d07f10516a4f8871162443c8a11491bc2454102854121c328890fe294431572b6112889aa0a5b024b43681b2e24f4ab85d116224a487f5043785e6282855b09f0f6218d110251c2394908c55c56c8ba8e52c54d6f03613d4a4a9b061fc27d2343451c4391728a4f4959592a23144f8a4a824e53307b09d28454c0d93311406c218d20dea09470ba1fc21c7911228e558505113549e8378a14347d037a927484ad491532d652ca394111535484902212369351714e42aa95a5a3a45bc6aa1a1322ac949053444ad3d10921a6c49686922a294828b52821fc9b0871153544e80ed412243489aa1a1ec4aca11d23e8a08e94cd1f)
(br 62
(k 7 25 0x2224380ca508d2948212121744c8bd10d2ae54c4c9121343f8438ea5045884d90210e558588f22aa256929aa0d50ca274a113255c4086f2a61a45583d344274408d120e2f44c86509a2c46a93d0ea488a087b2122744084d8de1a4588911a29983c89d294454508a527a74894911162256489530d2424bc8e9091224c5)
(br 85
(k 6 21 0x23e11f27ca493956c9196f28253c870a55aca982244f94107e438992a6124c50790cc1d46f26a13e84888a5618c5887f)
(br 106
(k 6 21 0x9d21c4484e94d2824d490891256264449252848682646f03794b4a4a09252724aca792d2a25948890e0a121c448d11323498a25a9195314a1fc9e8b5)
(k 8 30 0xc23a443979222484389361349292d204208470da2644a4a10873442047f13e1423a83a89215a1e4890993143143a9331d2594a986286527c4c8890f61b418aa29622f4910c292d3149e96d2b21ec998bd1362048ba1204921c509092d40ec8b891242124449b330627c1624889f3144e41d95a20e918508bd17947c8703b03d4e45684398a14c48925092998a484495a40a1a15a0ea418948832a6414908484c52a68690908fb167484190d1045152b1945a94a0e921c1a426a948318d24393314f3a43a577045424a987f2842984f906122388524569422444f8e922a448ac8891544249c8aaa221043f8991062c4a996a49407b1a41782528484850a0a1c43685d1161fc47c8322a1541a93907b3a441c9c8832121848a86d0aa0d447ce921c444cda4a1054cc91a1a129194748662aabb8568e920418cb116b0c620cb526c224a989f1d2688419052949d)))))
(br 67
(br 143
(k 8 24 0x30aa39590a6888b0a5ad5b15b454849252cac192d1064d4a086890529a2e42acad2121a28890d29231e34484a8ea5888947272504a498b6ec0fa354b291520a344888a29696155b25a5045e925292435a918b2d624aa59a721a5049b14d2d6434c59832ca4d4a09495bc2d6ad8ada8e5055509ca1a52ca28d5155454929492ce56d3314d2ea3a4dd97717a9e8a591130e2e4bb9a334e62cb78505115ac4153325a4249aa560a093911a3da662566a96724a444d181e92b11c2997709b52c3792928e618628b91221d426cb513e20c7488d0752b4a5)
(br 199
(k 7 22 0x354b7947266424828e925227226650a1a0a5a829291722a5bc5c8691d24a45b50d60c5ac2844acb90a626cd78811aa3f84dade256a6861b762ded185f47f29a26d2527251494a2224a434a5ace2929687490d48c10cc1a0e1331a49192d25658c2d4b91aa2ad3d)
(br 68
(k 6 20 0xab12507f086175830432ac99909284445a71110fe3493906948cb391704da220d49cade2caa3890a1a4f44a434862a22a48e9)
(k 8 24 0x3d85f0b918a8896f13951c748ab0d5296076998c5a82076349250328490961d8fe2b64cc84a560766196528e22ca10999424d4a5ad62929e8a5050a5a3a48894914a1b44e8811726883151114c0c2ad87f06a2044e8692725e80ec7f2121ec4247508b2749e8298d20de2acad18a3a47d07b0d24181d23d8c324a508532220eca084b15a0c25c88113307a3488326c2f41d47d09214427c368962044e87b02f1fc298349060a620c9990d314444ab1d221829ec0a9a4546a9451064aca093d0d20ea5692124a4e40ea99a921427486a9072ee424b288d1071a4c51290c32824e483ade8884352917218a4ad1120e4947493d60c01c53c432c6968549292aa4949a93d1865044a56f28e58ca493313e0c2348409d22e4d11392422048693317a344748ab07d444388aa92526641474896a521f44592117a524838ad0bd0c23544ad2d1944ccb51061245590d2842349b1e423))))
(br 97
(k 6 26 0x4e8a61fc2b4a690521a13a3e83f08d284284b908d14c0d8c185e48c1bd3316200ca385c8fe03f1fc8917a238a0a0e2663183fade22c1d89b)
(k 8 29 0x810fe1ec1190d2824145587923e03b2645586508a5046a87907f11ca124a142628e903d344274710a50524d120ec58532de2ac3a9721a48b0e90751d22044ea121bc3887b234294869410a12ac3289d1621ec4090603e85f09c5ca121943c9471063447498f23e14c0ec4188e4484595a07f106434272b64cc8f814c4497226a1166296727a2249991f0e23292b11a4940ca529a23a41d23490608114a3c86f11a23e4195a23e8681728fa9a6a88e4f83487494248c9995b27a2b4284992f40d260ca08d517a27c430ea63c10c6307e2c43d84d07622c07510c6f18a0fcc79392d61ec6a8be28acb88683625a7489482e1429996f11247ca39220a9ab6114748de20c508432de18c2f9360de0b921a4f468889292c496516210c528949061f82122c47f14a4b40708614c5f07f63c0d252a8e306ab8ab9472ac2c56f02e52b0a63f82e1425e8ad04324460c2313656d17)))))
(br 132
(br 84
(k 7 20 0x31421d2b20c4d91e3a43a9530c54a4448628750aa0c4b9087172828528752f423c3e89b2ca20c3f88d12b1361b4b28312a6828891165081a41f90e4f81149e94917a4b4299051023f8550ec7181f4234750ba4385507105e54c588991061f42a947314368a388f27c298a08de2945e9572ac20c3a462a5a0b91152b14a1a45e8ad8aa46c71a0e1422ac7485ca0a294b7)
(br 143
(k 7 19 0x144b7001a964389f30a03b52d670ac2d5a70b765cc38cfa5a6ccc59570b70fe1f43d85313d1bc4d86290d0aa38c6a51b16e1a4948a529643862b2e10e41808441a9627c7710b2364f4d3953252564a694516725a2f4a495328a2ad6520a65c5ad4717c27c5654b1d4314a2a72308628184c50c28c2b097113922446c7d07d204aa8969392e2664ab91b3625c8e360577)
(k 8 21 0x4a4828a11614844ccb715628abb8628b74ac4850b0bd51c4353514541c58c3f99f13e594a490d1564fc6190b28ea98e3044a2e2044e88f17222e2dd1107f4a445c712360810ee0c45244d2e471a5a056444ab1171171c688aae4345e89992d3a423674ab29c8b088b1494448d1062924f4b1862aa650452874a7e1393145b88111e95855d2b41c27262a16149284bd0a4a72998e30894a44e42f529434524c292d1c68885e89594238c99850a228d830a9a8b0a52508b0a0e4f45e89f1d22a627c45d291062350d0bd26a4f4749074fc30a95ac61d29c8b08b928238c5290d524284949610a143445c628a5282a489f4cc10e628a51612e4b895328e5049a82690253483852a522523e8bd1d238d2d0e311b6151160461)))
(br 94
(k 7 24 0x2ac508d121a274308388b7942178690960c21e91b21cab8e903f8ca1bc8895728e1f4508e926c598929060a2a725048684d1621fc6893d0ca55c88986478990870fe5482696e1424886183449f93d24a454ad90e26c611321fc5491b26a52c748b72721bc30c9116283917)
(br 97
(br 31
(k 7 21 0x12b2249e90d2924b44f93f23e61c4583b04e5251872469492147c514c296d27a554b592124a4ad111394b4b18d38448228179aa434610ea4956703d61cb188f03a0eca121c0fa2845692b10b52c8707961c2687f09c2842664ac5ba3e58c2e44e4896048707d1fc4703e8c21948f83d2221bd970a590e48c9990d2821fcb506f1a2074138891160ec8286316a4b51507d11618d570494a11a2154569550fe1423e8285295ac8713655ca9)
(br 91
(k 7 18 0x25a0c64d818c8706309490e4485e172258231291aa548448422443a82387650868a2a1369c8379160689aa508a5a5222c3543127e4f44885317208ea984493655458a221164f824a4cc8b0d242c470862d4508750c611a3784faaa14c488329364344d)
(k 8 26 0x13e308d10999872848f89f0a148c285a72564152924a0ea0ea6a93d102234a90a2ace4148694f30e9c82854b4841294aca141c8708712347c319972664a515021d292165dc2189d2f2554a11594e49e92524210e2a4859331221e44f97524a4549c9a29683a8fe13418c9482a42a45f116508354459423093d1212344792312943447d1508f8be9c83286918c5d434a5a43823d2913423422c790aa27c4b0a90be4e48a86341c2a6348d1a1652c5301361ea5206490942134839390a61885c8750c62244d94d1425a82384a4d12c24349c88f0ea18c188b55cc2989b1fd4702cec094223c8a88f87a2448390e14f4a47516213447d4b03e1fca98de10b0b947c958178fa2529e88fa4a2441842304e86f1a43c8652b442c3493613a59d550218fa8389289d2924b4348792525541d8ad1222e4a121c4fc4e50b29a18c5887f23c1bd53183135111072962841d89b27e4443d94f0de4ad57)))
(br 72
(k 7 23 0x4354126a46c1365083d1c609c83a5207485655ca39350be5084351f4e45582708741c47ade1428b8a7ac6136236a783154f4e453d6f12358c1bd0515607d3551712341c5c4a130a88972484172354c287d15a4d4909110b91dd1f16658c4d8e322e4ac4188d45413547c455392e49e8d11d251cab96313653c8b8aa9152222247490715553c9e8831dc53ca1032485592ca02d4e4628a12c696869)
(br 92
(br 162
(br 138
(k 6 21 0xb990b4fca38a496734e5aca390b2a61666aa7265c22d3504e23e99834a5229286894a0e1055dd2b1392562acad9292228b8434770fe2d49f8d508e27c5591155c2245045043f21c4d91113e5b8888e921a41d63)
(k 8 24 0x16a1d4a990b1351026a89d08126a1dc868de0c4435052921772cead90b0fe5aca988f92932ea594f25616e4e4b3a924fc4a5331292844a5350a141423ea5a1a58c2222b54b0f658c9a93325643485a2e20a28494a0e1592d09e8b50c52ad2d27241486810e9ca1a2729489caae354cf8b696e5644a53d2c221a8297747c21c829593a460421c96a52434859395241aa9494f20e3141ed0d2c22828288f22e508c205987e315110ad1a4184718c50fe1b43e9420fe4084d0a526c21c3d94715a4cc8b90702e5a4b089b0624f48902f8d25ac7490b22e55ca384d13652499a721aa2ac5091e0ea2b43d85f2ae0cc0a93d2720a429817d1f444378b727c0629490b2a64ac8386926645c968a1414a9))
(br 167
(br 80
(k 6 20 0x1e9330a090d23655c8386d4a48289b1844d54906145c554b9a462a24e84146113a5552b14944425688aea18a0da3146ab02968c08c51494b4aa87f1361343687d2a4504e9)
(k 8 27 0x2226285054b32e296a487f1361ec7706a2365993328e1849a83d862a725543e8a94b4748948e94344b4548b32aa435050790c514b2d46a90e42c4b5470714d45bd0d59c1dd570810691d45287921a2b40d2439491125348290d0f40d9471d20ea3d8a92168b831541216154569050f22244e8992a61ecb785a93e08e18a25a5a90d0f62829a8c0a0a42c6a90e3484e51125a3a43f8ee0de42d570fc2749687d21a3a42d54918a5bc1f4a911251c3106f0be13227d070891023c83b9360611fc85a2e0fe5489a14b444a49470c245cb388108a1f4868e91070eeab9532ac0de0d29683b166434859052e60e4258e921c3d83c93655c4e89f09f264b70d51394b4a48ab08708a0c4a596a4d44d5050b355421c238ee0d44a47d1573a465))
(k 8 20 0x554a694b3025a468899a921569c9071574ac1529c907256344b495116eb98a4a2e58c8d93d0790a52a4505151362d4aa84791f2162cc554792a626c5549e96a275390309a2a482589f1321d426ac696811d1f1120dea993d22e66c8381ed391dc1e48d94b2664acab93d16e10e3b93e0f24da520ee47c26d5711f3a4b19551a28283e93f094a2a45c56a9246c6a8a9a824f44552d0d529610e8f8b313a64d390d113a8289c86d26c2569e8a4a2a5a8a688aa92544a096727a4fc5a84758d111811414149491115223ca1)))
(k 6 20 0x57c8b8d208f134ab0ca1ec4387711f4142ac7510527c204548e31e45a8484858e325653c4d87504e549170e318aa48a0a0e21c41c650ee418525150614a4ad0ad2428689484ea6674826c588e3216a496516a2a42b))))))))
(br 69
(br 97
(br 91
(k 8 30 0x5a4852b210c3582b22a2524dc9ea925549b08e2e437847847cb920e5b49e88f226948d527c1643785848313e41c0c84510e0bc3884309a348492662245ca1a10a29486a0a10d2e48d0692d40ca2d43a88f0fa8f8a524435e2e4ac84752c47a1212921441cb94b4564288910d62e4468d509b42c5253b0b94b43aa7212d1944e4b91aa1f48a8b527e8883e82250d2d45288511a124b104346506926c8890b20e379132de07e8288896a11a4287d2741942e46f06f214354790792945888d18447c1bc8911a5481d4a92261744186d0fa2224685c936244414a5054b16152bc9aa22613ea58ca23e52d5509f23c5548f8654ccd1)
(br 131
(k 7 22 0xc2525470a2911344665292ce14558c3496d2ca44430a82035942a3a262440ae9491149d230a3b025256b096832115570b0942848a2a7224a9f93706106f15524623d811aa1f4dbb2e44c5485490e10e318aba5a10a1f9110c086f1225091108520c9e88903d26c478631471f4588a51ac1271ac8710c1129491117c52486a729d8aa88f27e8a8e3)
(br 67
(k 8 27 0x1aa1230be214899851847b0d6604aa88887a10a1581f96a1a226d2706a8ca5350d2840f43a8811222124b4888651aa0ac26d2728426c790793448697204287eb59150fe11c6a8428f60f4408711721d4a909393a1e4248d50d51944447b0e24344f87f1021b43aa4a0490ac1f8d10f206926c868d149c444868349aa308850a12a48a8591f49e82850527a5fc9d9350ba0d42291516a22a4f89d111194489272261c44084f8b521415c4306526c3a95a065284424610f22a43f91a292284938852764446a9252964fc849592ce378e3)
(br 43
(k 8 29 0x1231424e4222508c24b4535151151d41e44b0a126e5545c87925a45488a5206d29a2b20fc58c3691e3c8be1d45644a4a691e4248fb5e29a21847aee48c9693e22227c910948ad0fa4e4348750f20c25291e32842869136184508a517238c5105091e12321247b02494564cda7244423d1517352c54b9e3020b84793b25a444508a92968283c8fe07e5a81fcb524a3443287d0f21ac1788349c20d7f1a52764546f0a10851132848f10500c1954b0c64dc44c4787e2264141024f9360592707911e2a44d8fe11e1945101f9352ee1a54b10a284b509388544c6b16124ab18478a14ec2a49d8bba963783286f21621443005837a2a5cc9c91e9f8e355c044d2921a494a492d14ab9a9a4f4c597923c5892113a4148a93724e52c1783110a2a4888918de38c7b)
(k 7 25 0x11e2f90d08f20cb294716a2345084790a172344548852ae3584b0c61ec718226508d52aa494418756049e8b50c615a8a88d29608352c548e308605ca397706b0ac3188d28a9b8478fe08faae3f82b1c69382fa720fe42c358e34442852314726e3d88e27a142328e32ae3446909c8858472764796312952c93a6e10c3f823c371ac1785cc9d9274dcd134620c23c9b17369c719231bc4457f)))))
(br 113
(k 1 0 0x0)
(br 91
(br 137
(k 8 26 0xb11063482b84727a1dc892121ec26c431a22526a8bf1574b44c83c83191208a3e8510ea25abb8870f63544681c49f1a42525051f49410d630315251c22e51f20a4a4c48bf11a355570ab09b2147705713e8d83092926426cb51094fc3843e8e91365889160421403d2144f936328a521a10a6a8b913a3582144d132144aa89f10e1ec6a85d13a1d41aca51292e44ec8d0ab4244ccbf20a3a4a912509fa922a4348852e223c1e52521a22431823c868b947c5faae23e55a8210aa89051c227e748a4a528a8948928b11f44884a51f2e48684d90a23e4384513a28ab18548855a4344b4aa2089172a0a7e13e3154d061252434e10a6b022a50912521a26c5a88d0f62fc62a422b6585071774ec22a156428b5122ab9aa11e4fc92a662425249490914941c6a8914d547)
(k 8 31 0x1394ecc09360fc2490d22e4fc9b84d1627492518a2fc68886a1210a478708a62e412c319560c623c5c91f60c2e51513227c0d20fa42ac647c3b94a0b947ca911111230618a88a1214a748bf1a242c9289d8a5a1a294219831563543591b04123c6289d9a2428a5a0e1a2ac84a49b1841d48f90913b4a46a90524a4445f9520c52143e9252aa2a4248969d223c869c2084a7a3e8a59a2494448e91229f88f97316227c5588f1aa4dc9f91b0d642c548748914253914b4548306909b18c529832b62348d8d51321ec858ab1524382725850d1d21ac308bf1a24f45153716226ea4884a3627c4309d95947d5b1092a41aa34a524946145f89912259421a5c9368a8cf9c22b24f4505450b93448d909122494748309c296810c525291321f50d22e60c8a8a510e4b492937236354478d1396314850c514a2765ca7e1554b4628e92ca4ec8d925125385630a51ed33))
(br 95
(br 65
(k 4 9 0x16b0fe51ca59230d642cd397f)
(k 8 30 0x1361b82f0ea1f8c62d6b997713e494dd8938d61fc2584d8a64545c94734e48c48c7b001a66142949a71490b94ed2324245429a50a4e2969290e31634e4388e24e2525c9650b94e4a595921213b17291a824948aa0e13a24e504d3a4645cc185c9aa20e9c90b29a4dcdd8a4a664952d069d27424a291508eab8b18c509f15b0d54a441d2721c1b94224e06e51ca155c55cb5a4204655c2995207f504c592926a704d3856d4148d2d1074fc2d40c22746a87d41c9f87b07d55ca111c20e5ca2a14217c234650fa2c4194ad25a1d46a90a24e51c3a91515214ca894131e2d6a48474cc14506d071525ac909572de0dc589334ed1307b07b234968ad2ae12c2f87d133594a081848490e2e40184b13352c939571120844692513250855d6b16a6a8b10aba8e1fcab1dc49c0f627c5494129a5b4a89724ed4922e4f445c7f31a69c05c9b1735bc56d6727e60c859254441fc45c23ac652c9c9110ee4cce1))
(br 85
(br 112
(k 5 14 0x1dc3789f1570ee5146108618cc191108558c51c8324e58454939)
(br 173
(k 8 27 0x22a2423b92727663484823c571473148520e11e9682f10e0ee1886a84d08c4f85494289810a2b8b11420cc246c68ad11e4242688901d15c588ee22aaca264dc3552712358cb289f0fc4881dc49c82842a5248c9683144c2b48711a2b82ba120eed189f2ca05e888889224dc21d593062ee49ca092d03b8faab9392220ee849a326e8f8a613e218918c603ca466949091513207e5494b34658c8bb1a4f49b86aa4e16aac8430c60b911e89a1210e1dc4693725ac19572525280ae27c6115249d1312d41c509112722e4218be23e4b4bd9652224a4c193705e4e53f08897221c9d8432926ec5493722e05cac9652ae2c48489f0be15c6f)
(br 49
(k 4 9 0x29424644c8506e2b8a116349cc186f)
(br 132
(k 6 19 0x58c4290608f96f162898450e245c852721dc5291e10c1fce90de27c41c8703b83f44c9683711a45c55d272361fcb18530be1bca5939086444b9)
(br 136
(k 3 6 0x41cb3891a4e58c58833)
(br 147
(k 6 19 0x5728e898b90864ec44c7f09f48c53455c532ca2c46a9372761fca58831774940fc5f0530ac5fc87272066838ee2feb186f)
(k 8 30 0x8c15c27655c7716212c9688d11e3089f09a04d1329628e023605232c617c44d5929422a2c44493f13e23c0b83709a89b0627a162898c58ae17c1356326e0be9dade0ee51c15cb5aae0773a41844796b504cd83bb065ec1dd232ca8a82ba361bc08c5f1474eca593747c0611dc554748662c41b93f09a8994b008c2f1dd8305758c4f8898be27623444ca397716b455412ca2c415c8aaae07744c4b0775bc21c9f26e8f86f0f448c23d132a40ab93b27a4d4909512525bd7f0e202c6a8ee41c0993f28e23443a261bc1b889ac627c8505f11b48c2b88510c13b296bb9070ca2e441c892be4fcb3a4655c4f847c15d57504b793d2be4fc968d514112147ca38d11aa2e53b0872a41dd8311f23447c9f44c9b9170850dc5042f056a2623c4f99b306294179372965948b8be07521c4314c05a8f811a964888f8770770ae2928a94a58c9b85290a1528b8890772843089f0de4182a5232924b539)))))))
(br 136
(k 7 31 0x4388f13e107514a094d2be15b41c5896f4ecc38a5ace22aa48588ee2b64f51707f69c23c7d00da0e43856b1a9189c92d2424a4b39412be1f44395927a6ecd3917276d584d939356504a595f29a5fcb794531a58cdd9a72aad184f89ea2e61cb39595cc9f841a6e2fe5cd1f04fac6b5849d5b55c2de49c8f9364a45ca121ec8d89ba1649470983)
(br 77
(br 59
(k 8 22 0x1083488d09115c9d2821bca106620c4e4454e90d21b41587d2c42c4568592d42b44e82b25a214274b507c07a2ba520b22d655c55c8a8690430ac949234345711a41c7494a1e44e444c119420b2066838e907a5ccc094b29444c9395922e52d291060a524a1c42b4cc2948396a15a378ca1a25049493b0de1e4469074dc1d23493711355c3a42116f5ccbb8a094252c9c99b13314449c8d0e945c2e6bfa461bc4cc2325a14208c74a0e5c88383c9390cc8f04796b2260e4308830cc5895710a28499)
(br 43
(k 7 20 0x7096a1748b93b0fa09f20a348aba5a5285aaf21443181f90e0d209f1a45324a18c3687d0ba468748d1112274158919024cc6f0c21020ca8692913a2243e90a03911f21c5285f214749591725e41f8429061f43795a0d22c64291e0fa5481ac3482f04b3a42143d2164395712d1051124dc4383f02b1fc430d61454cd4b27c418418de2a44794216b1d286861152204229372ae2941bc9f11e2b4319250fa234b1)
(k 8 26 0x4e80f29c9720f27486121c5487d24a2945885c93e0b921c928a94b44ec96a520872d454aca20e27c194258b90690f41849f06907f27d4b15a0d24cc49ce92743a48d1a742c8709d2a4a10d58fe0f85884f91a1f48112d0fa2845488697213e8997326617c4d12d1424788981e50d11a3a4858810ad1948492721c8516322e51cb994b2160bc218850a627d5704842e9422286d0fa0da2749e96a1bc4684e8a54a45684b10a0864f8b58ca07e2a4568a60f21bc8114524e30a4951343485a3e20c2441954121a14cab8331452349c9151322824081bc50a0e55c4d06317c07e2693e2661ac851170815048f08f42c44cb10dc5349493925a524284b923e1bc9d95720e20d37)))
(br 80
(k 7 23 0x24624e0b94cc9190e6942b8d62b4428b5ab65cc10e21432b0255c52894a4e71c4248db6224e604d502e90e3545288605a8684a4848d56049990d0f65c8ad44c23615a43937216424435bc01315a898839aa439570062e49b95208ea582189388398a89893a6e5bc428372ae294230a48850d64845696f44c44ca923c214849060ae4488393329623c91)
(k 8 23 0x25224e0ae898d22b44796b29a57c9a90b12d4cc20e34a360ae4a54b0b194129a57c999151d24952d48c4cc20c4851324e22469296a38524695943149c8e90d6594910a517252ca2862811c792e4564b5019614b78611521a410c9106e2348da261652943d8470c24e48594b1122d4530b90b926a4a44887b51c9c94b0de4dc171134cc09a5c88927246c99a1248d1f09c88d0be3a4a587b20a11cb92424a4848d10c22a4928a50691e44cc3d95a4389c869d1f49c49d2d3840792940b89d24646c838b52b40782b9231d22a44e90e1bc17c830d21c22a48f25a1331d24a43788311e3298a226ab88908f0de21c44a1235485)))))))))
(br 97
(br 71
(k 4 10 0x23e0bd274194a52661845c90515c5989b)
(br 89
(k 5 14 0x1112245e88506f26c8682b16a0845889113e112ab883)
(br 113
(k 1 0 0x0)
(br 94
(k 6 19 0x14cac86d0561843a8851bc3445290d1c4274890be10e49c274891940e25e4aaa4e5a82253924aa383795221a2947d04e10623879)
(k 8 30 0x12c4889f4345292d0f293817f274870da1f8811aa2d44f82989a0da1d4a488115926a524269332c24349494d13a1d49f1274ec6a8a95ac21c8d1274b41644d8f621a529720aca9a938b10752a421c8d4f416237a4a049c3f5fc3d8370ca378632d6152468810ea2443c8690ae0a60fc3c8691364f84d14a6885a85a8d24f4969251624a46a8a913a2341ecb951c16b0950d1125fcb085f0d6294439291aa274549250f62343790a09d1112e43185721a1944290e3544888d1f415c04a29a1a3440d24d8fa09d26c5891258c138d520c04e1f827c9a98705749cb934e4ac999630560f63444321c1ac4d28e2949684b06920c5888e1120a611f16a4f8ae1d42384b0591ac4b5471114ec15c692e426c8516214a928938532a404327c5888149c2b8f224e46858c345051ac2585709c13a2b8f61f557)))))
(br 95
(br 80
(k 7 23 0xa292b1270b51856b0da274ab90b2a624e918b3055a12468424b313a548d502595624e31a2615644c9908d24e354898939363d81a89589b0d60dc838561b48b9270d254c434990ae44c185570ee1d21248d02b084a50435071641c927132234c087d14a3549490a0a51ec3188d1322a44e8ab0fa3a4888ea0ae10c548772965c8e3)
(k 8 26 0x4c81708652c548750f610b265110ae2c4848871c658c28e31a260a513a299062c644cab0b922238c558a90ae2c42b09d162838b307710e1ec3c9120a942455c8987b13215418d091334e4308b516652c4d04b1d22ac4c88482e3b87190e10e3a49d2342a65844d0751dc4494b38425a839332d620c20c570709174b453216434328888888ae2d44b44502e63c859171252c4311112641b47b09d21c9b054a12384a393b2ae4b4898330d61d40cc8d13a08620e3a49b0870ac3c8749c23545c8750f69c84e93216b0ccaba4e38c58c8384385615c2c8752263846309b0f60c65290b0fa21c4683e9622a43a4b32221d4718c215241805c9d1dc6904e8528ae17ca690b0d2354a780320c3a51708e1dca993308108126c5916b2ae708ab82e0571d252865102298849450b24386a88314a108708ea212164b31070ea2c6558abb1e4341f4770a90ac438b308e898528751ec85))
(br 85
(br 113
(k 1 0 0x0)
(br 131
(br 137
(k 7 22 0x1362141842f8a790a0264389114a64d1b1295247485485f1724ac9a98117a84828418485504b68910612f450484a925fc7482a49a942174514bd2924b5290ac4b44b5295bc09b4b4548170762444e8b30d620cb7b56344ac9570662343a49f41427ca4a2a136544b49232b217c35863106454ab84f9414a48489d49c46cbb89f13a6ac77)
(k 8 33 0xb910ca388f26aa090527e5bcb285c8854442e52d2364949585c85ca5a9c89dab206e4ec439521720385c8664542f8a5026c9ca469d894aa614a4e85f1664184941522240d92d1220fc308e22de8a8ae0644344515505c4f80300e4d84443b2e42e58325621c6884f98a07d21c4d8072d64ac528d11ac04227c439361580c8261361985f49c4ec53cb929649495927236ab8114a518c2521ac43a3651ca59a301147d14a4d51b21a17c5c82b2729d8a9b06152aa8a9a4e17aa48a4a222a6958d585711a27cb79270c696a120bd8514345092505e344248890be418632362e477))
(br 147
(k 7 30 0xa10264ec8b92b1c23142194b10648c4385fc508490f24a4570d64ac4ac3708a2c42598318a29a848b1a262449c858aae3540b88989d922246a59091414ac6311334447ce10918d50d6bf90e1f8488be2fe2d6898ee2d655c4488d1225ec3794b13617c9c93b2221dc8f8432e404c08a8864d89121a52c3f08347c20cc5193224444d12ee17cab8b95ad53)
(br 112
(k 4 9 0x1632a620c9482b12530654c89a8e2e4958a9)
(br 139
(k 6 22 0x16609c9668d9210ae5ec4396b2c608d5252d2aa4a4525111574ad090a129415c4689a2723b83a4a548c2a4d522a2364acb587711e0ccb9)
(k 8 33 0x8985dc42a36a789126a2f453d49087514c7843ade6dc21d2311347cb5843a56086d384384315ccb9531771525281293a513184214a509190e4f49685f2a54712d14724a898a0a462948f9532f610c9593614f025a7e8990e2442197b14f58cd389b18f23e2b96f256236cb9535fc4a447d09256a5911044c871068d8b31830fc6892934e4453b11f2924449696b2764ac318832a61dc4ec9b4e42264b49d84b06654cd384d256444cba3648ca39721631d2484bd8432962349c93f0c6b59652b24b48892b1668a82a489909032a8e3080b0be24458d150765ec572722e44d8898664ac5991b23c2228d84b0b948c4783b0de0dc4d84394a54c1986310622664c8a9592225ec9c93f29646d6b59c18c07d0edab2364548f96f08f13e3b86328e0ee5282f1362451327252cbd81d8862cd57))))))
(br 89
(br 132
(k 8 29 0x5e89b0aa3143e8751022d48285f0f652c0ea0ea17a30b0a26c748aa96a508e310227c4a44da7227e2c90e0a29424e43e8c21b8508b524405c408329423143e8910ea8b8228a11c65487485913e14c199472ae18c5fd050651ec888c52a607c285070ea2f42d4811121f4378a91c64288f10d10a2e43d9051422a44887d1d24e84e96220e2244e8a112247c830e90ca59cab9550d64449e8c51722242984d28e1d21d4a9065184418548fa13a478b103290e4f87492213a13a508b922244c478b11528386e41947c8d)
(k 8 31 0x509932de3141385d0924348d88f1125644e8630ea454504b51aa48454a262c44687d0f61bc2f89485a8a121a03f41cbf9360ea3d85a90216a9e87d05087646849059354236749528994b272252378509221365e9111c64385a85945c1bc1a40dd072664d4869470f64683493a0fc1ed1f13623c4a441d2d0f65543290d23eab81a43787d29e224a92521d42343293a2444787145c46c8a89d2d40ea5a8561aa2d43689a8ea1644889f06e55c41d4722e50820e82a82898948b503d88921cab915226178810a12a413e509391d4478c25c8548b10ea27c83))
(br 49
(k 1 0 0x0)
(br 113
(k 1 0 0x0)
(br 71
(k 3 6 0x4c8a114a05c3b84b)
(br 77
(br 131
(k 7 14 0x5924a0e2aa8438218ca274a106513a3e8948651425282947d4f4194a789d3a43a42844e97a2942a53d2c29d89912513a58827d29129294588429d225284884a9624e9c9154342a4529092262148102ca462845244545944cb9)
(br 139
(k 6 22 0x1944347497f2d45084b1522942745ac4320c434870a61bccd841aee155594a59612769185ea5226448cb910d0de164444b09252d65cca58b90c2508e11ec534b0a160de2f47487924a2942190b10a40957)
(br 43
(k 8 24 0x6894a1ec0c89f0a52144882b17208613325a48c528861589113e0f62664f90a14a418748fa24e5c89d0c2508308e90a62e4488488b91ec510831d2435390295291c241a2a1421422c90e11f0fa5285f0da1749982b2ae21c3d8b92a417a22a3a52734e2c6bf9772ce4e4494a90c24192326605c1587b2ae588588198e949c709612ce4f45095522210d49c888430a6848418ee212528a9aae142968998532e427c2990e5a85e9021522f4858e10165ccb39090f62e49686105609a919330d21f4508b110658c6f)
(br 65
(k 5 16 0x4fa2a2142d62143f1dc650ba0ec4c8612c62a4d397f0a52742586f)
(k 8 28 0x14ca50861b43e8851524943c93b0760f2408bd04306c14c9914114427ca113a12c1e42ee8994214a5c8a9222274264bd1ec23e86962142b289691121a1f45e8868a50962143087d2845481788997264c504e90432849d8bd2225942596a0791642225a85e12c2e5290fa2a4528a20d207e219130a21ec9d0530ca8585c9024384cc928d11728f8a90fa4444e8bd0a212c33049cb10b5594d98850c2328991020865c821a9617a918529420650949192d0762e49f0963b81ec330532ce5045c98721cb18de0098bd21c218a5194275772162c42224396a0f60f61643282112221972216298438961771dc81123079172298de03f0bc332a6bf844ca38c228e9c96525654c5082190a086e183b35604faa6298bd1722c43b81eca10962c4434791120a51e49697f06c4354f0a621a5aa2607ed1a4e13e2e5730032a61422194f25665cc596558c14ca92961bd57)))))
(k 8 26 0xb506b1525083587e0f6258a521cab850819453c329572848a8f623492886142748159a20d26283543c889172174308b115211c6b0762d41b87e22625a4e024e238f648d1f2c646c25972314330ae01fad65243896334e1549699349c5489d1aa1842591b20c26451c870564e4a59652565ccab92322a2c408e098969061a2a4887056528890b5162218688662742a8b941c14f2e4a492b48c8391f2a6564849251a23142b96b2e655c19a220ae46c6a88d0e94245088721418a3592d0ae5dc9c92b24652ca783b06e1542184b06b46c4282b20e2ae348529d208620ca11dc07722646c158652522a4378d65c92521a3448383710e2142148490d20c5dd1f0919721dc891d22985c820d27314999110961eca39c204316a2c45287120e0ba448d643446965133314224e929610d1723542c8650ae2d43a80749ca106f21491))))))))))))))))
(br 113
(k 1 0 0x0)
(br 106
(k 1 0 0x0)
(br 154
(k 1 0 0x0)
(br 116
(br 138
(br 137
(br 103
(k 1 0 0x0)
(br 45
(k 5 19 0x8d13e59c2f90708b57c0fe5bc8b14c3e845926b58ab19619c4b92327e4bc59947)
(br 59
(k 6 19 0x12a0ca5289d15a41cb390d1962ac4989722c2dc9090d12e1f49487b28abc84590d24e2b4449452e62cc5793b54c47d492464bca389f)
(br 181
(k 8 24 0x15e15e438cb2325653b05f4b4b789693e1168f82c53b57c4ecaf87f484a684b53b192414ac8a6aa2bb82dd4925c4a41fd1f20e05eaa8a9a8a5cd572ce1853168f9532325bc2f8972c29c98301594927265cb39571565a91f56c12922c909ab4ec4a5572c259c6490729225ca28ab2b658d310b8a9a1f4c28b916a5bc3f92116e584af97711a54cb191f09f2c69897b49c49c8f9213b641c54c4097121a534a4a521fc988a951c14d20a3f96a59c238a6a4e16ea391d0ae0fe318cb15e2ad93)
(k 7 22 0xb725225a8695111f6149394527e0d21fd4909395e648968ca12a8c8a4822a5a83886a423857915a51c10d1a4b72ce47ca389309321c938ad14a1d44690506941c5c8e161c1361748c96d4a4a28cb1c22523e8164cb2744683f8761c126d070872926289495a09b27c348e120a51c569720bd92e4d85328a2b45895f4342ac3e84d8fe4644386513e2948288b1662e45689724e5788383fa52c683487f11f0d2a4875242134b7654b5)))))
(br 131
(k 8 26 0x4144c419e45a7662cb88a5ac25bc8c84ea5a484ad90d15654c4c4a4a7eb594725e013a4d8d22cd3b0ea2fd8717225c2749685b486a765a8ab12e13e5285a9262e6679535acac816a484c297f5156b346654c092d12d5248c96149c43496a5e1369c8a48934c424c969672b255cb799b12e2aca98b611226c771450ea244a98a994aa3a5208b23ab588291d2e29da3e13648413a294499362da9096a1d44ed312e25244eca48b114a8e85a95a16e2d50511d2ac4689da1ab286796516e524558136869492a21d53b0a49634a49d9512c25c5272be5948c96a5649e94b23e5dc5c45fa5e23579171276648e1)
(br 79
(k 6 16 0x16a5c90d2762765f8ab94a25c8c85f96e49c8e8cb04e8359051365c96a4b455d1d21a23a4f49d91a23a4ecb10810fe1d45c88912a5e44e96e8f8b391f4c470877)
(br 139
(k 7 30 0x4a4cb93d2724fd492de196bd8b92668e95f15e2b617e5f46484d274969a332252417e5955b0a66bcc888334665cc58772ac548a312a1a417e5293316224456d6127a544648691591f42a4aab1215c4a85f17b4a4378c532c25cb18ad12a598af0af14aaf88e972988588b325a1dcb700774f4cb316324948b1274568571222bc5492e1bc2f99130225432d491722624087f25a65c438b749c7090d)
(br 90
(k 8 28 0x8f8a511925ca98a315a3144e85b828abf91f0fe2145689356d3b0be32c5142525153b654a993351c224490af2345290512e32e2d62951f2749b11f12a2b48297310a32c4e89332e61ca390614a43847c9787b0fe528b691a4cc498870ae08d5b4af18a25c3a9050754a44351913b2dc2bd792fc2fc2bc4bcb10b115c378892ae5449b0ea3145688720a2664eace27e4a419d3b11a2745f96609b1fc8f87520a28c4595313a25c9192f10e09a4496d252524568c51062ccab0670ea414b90648a3a521124e91932c5191f04d93a5b85789b54c27487172938e1)
(br 89
(k 1 0 0x0)
(br 65
(k 6 26 0x1dc2e467a3e25ca991d2aa52ca288ea924656b09612e2f84da5228a4ec9692f27a524a9a4e16e4a47f11f61c26d0d15a458ab12656c438bf)
(br 153
(br 75
(k 5 11 0x8c83e93d15a29a659055144f51d059ca532c9d0a54347092d)
(k 8 28 0x5790511219e4a89891a46459d0d127274cb25a19649c931021ac24e32c8b21a20a12a468e12323249693d14529414a3ba1a578938e123a4c49f9592de514b112712627e4d93a8f88290d2ac2bc2e49b15220a234a9ace1ac5590e1364355b019d5b14a4149b0ee2b64a8870861343f85b0558e213a4a9050fe25a1a4339051ac294b90b08d6268c28b613b5145156108d54c969051dc5350d0e14651f2dc01899e4d8532b61ac55a3e5682987f29210c5695518a5ecb092904d25a5b89321a0fe3b88fa6217c434b916f16c6457f1961524c45c88d21a51449ace172324588ad2fe24c219670b6308b6886912578564a515a185191c25f847d7127e2745596f25225aa985c8be28a274cf0cf59c15e6dc9b1261fc70ab625217c3b90e11a4a50d1521ab21a8f88120a6ec938893462b48b28c2345691913a2ca8694d25a4ec938a30fe2dd47))
(k 6 26 0x1924144699e26c3f84716b49c9f92325e13a434b10ce658811462ac8b28e21c5b83144489d2f21729384ea5a32cb393110d2a26790514d5840faac91d3064ecaba7e48c4755322c22cab28e5151f15a4f4ad8bf)))))))))
(br 98
(br 130
(br 189
(k 8 26 0x2de5cc338499364f9512a64cc266938b8a7a244569612fe5cc3b91b2a667896ab612744c872ca2ac32c43865a4e61c54966136a3844d4f2dc4c49697e13f1724743f0b632c4999912758427c770fe24e5b9330a946c5d4658b94a45289116551c13e49c998c29e854c8993e20d6f1295445fa3e16a0cf13c3284b08620c459092aa4cc9ca4e23e33cb912732c27c8494a1fc23e3395608e27d4b16713d49c409872cc25a8497e1664245c86f19e2fc9988b1dc33c46cbf23ea38d209b0b62b43b8c22ccaa94b14149c1fccb11f2a42a42dd3944d3b11f04d96a3f9470c210eb58899a22723185b09b16a5589e8a213ea5851cb75bc344a99510b65484f8a58fe26cb319e2fd07)
(br 184
(k 7 27 0xcf0204b9234548a30a3126998438f223e4188f956196bc8989412721fca791323a28c55ad60ab24c7722c0568f96e0ee26cad8a09264e49e9232e628ca585a49ea825b49f95114421ca7a6e17c4a4c09390fe4884d8771261348b0b92340b25c86d2a213a518cf1a424d79153296b282fa662cc22c4d93309b33ccb1bc5f88f8b6a524f49c8b72d45b44c51d2965f49e9a213132d09)
(br 91
(k 4 11 0x16d3941c59898a9614447d9b17e44c4d84f)
(br 179
(k 7 22 0xa086591f24646c5053127c5bd132e60ae49d4f26e0b950453c6f2a4126a085493e4248714129e4dc438ee15133c9491d29e4e56b0a52722a53309f34422cad01c952b2814149c9f47cb28831965a86043b8b52b60ed1f10610e4d8a52964e4659331265585a83d152344b305b06147cbf)
(k 8 37 0x20e2c28f90910625a2a42a48da3e4f4bb9291130d29c93e0d69b93306908347c8499e0b65989b91f06b4614b48fac246c9497e1294ec4d02a42d9290a349d4141c9b8832aa1ac5994729a4b41815044e98d2be5ccb491323a55c9b89112726ea68c0b2a8f8a5043a82688c093b54447d652aa5e44b46b0a90de2d55b13b05f504b99870d6594bc9552b62cc2dade4f93313713e0a349c872f25fcb995b2aa58c898a51721365496533c27c6888314a4cc2e46f15629a50483ade2689b9072fc53c93a720a329e5e42589b356938a51662ac299650d616c27c6128e19c679331162fc7721213b27e3092d21254467a7aa989393f52c65893)))))
(br 142
(br 103
(k 7 30 0x3882b54126619c3f8851bc2384e8b62125482ea6e464968910b91445189f0ea2c44dca51961724689ea3644c09f4251b0a92e54909d2122825c9060bda92a085c88a9485c91b0b94cc248f214a1745885291a4a89c83b94a604968518ae1225686106b15a28c870872a42fd090bf1f41851308d26c15c7909110e1dc6f0792dcd1)
(br 95
(k 8 24 0x8d83455b22e46ca28562741e82e28386342b45c5b8fe1dd4b01b8569985990908d2ac4249d0ab0fe18c9b1854cc06e8b94b2de54c6e9452822748115a27e4f93721419c1fd4b0e10d2282b69194e4295571334b48d84092614a1e8dd14c14c4cc9b1a24dc41a3e10624c1dc851f40fe8491708b90aad87d11b052a583d03ba72688a08d38fe948a5a660364484e88547c1ac4287f12646d6f15a10a2a8860aa0f44511f10a5a4a9020cb115a8b8ab1c227c21448a1207a2289b91210a3e8489a2015ae6a588110e528848a50fa4e8a491f26626e204a52a45b0b72de16e7093907d41c98841a6e4fc8b88b88ba5a5143389d1295044b49ba3e4fc91853d174e44dd072625a5a50ab4245f41f4848830be0c6c585313e26cbb9292daa4955139204605412a65c48fa7a2824a49f92d1144243e89113616c4e91f1394b4d10d12a68c89689b2a44f)
(br 153
(k 5 18 0x2c29c9271725bc3592909c93616c968588c29d96e1169b85ba7e45ca5967152214498cb)
(br 139
(k 5 17 0x244254b315b2748d8ad14a2e45589693f2724d8a918124c6045490a0ee9e8570b3424c18cb)
(br 91
(k 8 18 0xe106b0813845c8b621c5289b14126e2769481e91a5544e52d1a41844a94b25220c0c8fe0b34b415c9b1462949e94b1452e44f0838274b4a5896ade4e83e81849ca5a594690b6272b892327a52cab0b293727ad594b14b65c771632a6464a694b27a6d44f557037a9ea484e91a9389b84593d0ab13f2741db3e33e3389e8aa9c84aaa61562e47d3122d2a489c896a9e988224ab2526885885513a26d2704e88d1841849f09f49c1f4b107d3445283e9364084683b1061e43e95b27e2ac254611fc2ac2b89d1722944689b2de6244657328d1f)
(br 101
(k 6 17 0x4584e88b4dc22d3d06f56c308c293759c26d2d12d1dc1dc7f1655ec2a43846119c292aba120d647d270948ce5aca7a7e4f87d)
(k 8 25 0x13f2b6424ab07d1025c8910b925422cad0ab24d0726e282598558ea2129e98709b03e91626c1aca92c62444a8b31268385595a0568f28387530e4dc5989e09526c9e92d49d4f0792944b54909b2342a48f93b2b668826d0711f17c24d3b2d64249693f07d11c308a92922cca31064394b05714a2de8f8529162aa3492d069504428a908d2522748708f91a4885489d1844d81dc832e43845294f136504439290d610c338d11661fc8113723e5043389120e24c54d4f14f2e53d09b20e384438b90cead85183383ba6e41c939724b4c08850752a416cad0b33446f0b3a7a48c9393927e54c3b92d07e4ec58849232525091092d62126892946c1340fe5049b11316c6107a2741fce106b10c272438ad28c4dc4384184d9a23851f13c26c448de07121c8b0b7a3e1dcb907715b4b50902051f504459090de1d43585b2a41a54b10709b3849e94f16222c8492914923eb894b0de2ca8c8a9214ab0773749f)))))))
(br 132
(k 7 23 0x13f12f4f49683391a5f84d8a945c3781451f54925a234bf0bf5547f09b59c9395310e0c091a558a912a244529671655149f016c832949d13d0de6591312d12d515070ab5b44f4468871d444c4e96e162b885f9452262265b927384524b9)
(br 148
(br 110
(k 5 14 0x53d495bc968852ce51c51cb126e16a938938ee0b65f9330aa96259517)
(br 150
(k 7 24 0x4083e962114658930f222c279391c212a44c5b88e226be81a43e9365b4b7947122274558e15ec49c9cb661273022ac3b88b12a4f90e09127d070938e127c850850d228c5899e35a5f87144527a04c2c45fafa32cad9371c29d83844aaa60ee518932f641c10e9388e1c2428ab0b72fc998ea0ab3853f0e15942de7089b2b6254a692f2ca4f46593710e4e517)
(k 8 27 0x9d8ab94f2049f89388513a5a85c9751d45882053b20c5d54b0b52442e5171562fc24693a6224ecc8939a20b745c9d94a0da9c8b38ab94d16e6149ea4e1f456816e36ada53444d2747c10233c2d49f2aa5e5271664ec534b72e656cb285b27aa98ada9624e4e4cb05885693e938cf2aa56d491712925f93f0ad03387508e3444f8792923496521c4a85b19633c5f84a9c22c48503c8a793e8f92f2d658cbe86b09f24ca595b0fe282679651a213d2d4d29552da2ac378670fe1f43ca9219e3b88397e1a233c5fa8e16d1dcb70b532c27d4d0cf4fc4f12717216a4f8a506f3449f84f956254204e104f2fc5b819275450b52725943a8ad13a2ca488511412c4528a4a2e2fc3d)))
(k 6 19 0x1c20771662fca5a8a4189315356c2ad7b1454dc2ad3d09396b12aa692f2943848515b28e89854c4190213e708752b64c454d1314512427aa991a28a52838553136b28a9ac29d8cb05b9028b8514a546c534dd)))))
(br 110
(k 8 29 0x26c14753c51d37464b89491194bc4b53927e44c8d93124e5885fa9a1924e88704b54728a3f94b2ca22c3851707f54451967155292578aa8e222e26c9d057a2643865a4e2a2275311132924b8a78e156c544a292d2cc514bf0bf2e2255370939452c48b96d2968c8aa9131424eca795717e5943f8972665ec8b93926e5c48909309c96132a5f48c9365a89510252ca49552a28686592d15e2845a8751265448c91721a5254d4a40b126c1a8455ecb685510e5d43a88d2264dc598bf3121174cc9314f4644a5451528e832c53c9b13a13644a5249cbc95311a2a4899472be46d05)
(br 130
(br 103
(br 132
(k 6 17 0xad8b097d13f4b53119617eb28852f21965c96f14749c0ca62caf95b58cb993128a2b69f97f16e9e859d2752c13696aa624e4c53309724e8e91b)
(br 104
(k 7 20 0x26e96893aae5ccb295b27a47c3884388112e1dca58852d25043291a57c1dc488572dc0c4a911d2fc658508429292b45b8bf11f4745493617e15b23e5693628c5b96f4345451b0246b09314f43f92920432889a1a2a48d88694228a8e94a26249c4dd0d28246cbd)
(br 72
(k 5 19 0x11229a4dc4b5450ea4591d0832942744f15a4f45ad4b2de25c429730d656c5f913)
(br 153
(k 7 17 0x2dc5b2fc3f92714625c1dcaf0a30428be1c4af1bc2145ed273325445153121a5549487f27225cd19365fc2fc498a317261c9b89756c26c26c2242e53d6645056f25223a86ace51cad852a6e1365f996054c9b2e4a2951236434bb93f12621c5ba3e2fc4348e8892de4a4cb0bf4dc61)
(k 8 26 0x988a90b91534a5272a25bc2bd6527246c868a682548b1064e85795a2fc988cb037a4e4281bd2723406f54cb0a3e51ca896f29a5545f88fab2bd93d13d52c54d5b0952524dd6321a15349ccb98927e23e4d97b21a1fc5496f16e2fcb18a599656d1d15146c8989f88e84d8a92b51f2720da65842baa04547c9d09f93147c8d08d1a4534584ad55c4c4a291356c47c4d90e1969b83697e2ce2ce284a941c4e48d9374346104ea26514aa93d27227a8395b1965bc9b90d2f42bd651bb24e2b6b09393066846584d2f2594a39972a211f2da30a52252c28a99165bc8d88995b2de32c5b95728e8693d17e41d2d5042745c945252434a5)))))
(br 143
(br 78
(k 7 20 0x1fc16e2281954f2e4a909526c4187704a8b92dc2787b13e1ac1725b8bd142218a510693849d072d40ba54a6615244c5295624e518a099624e2a44d8cb24c1ac22c9b08614c348911464cc5a95a13622c851511524b4a28b714a474bf)
(br 63
(k 7 29 0xd29935b4af22628c5499d1564b49894d189474268428ea1942a4a50409364a88d97a252cc88993b23444d6f06111a5b857abe0d127aa295116a9384fd6d312504af91d12229493ac212949c9d93317a1528d92d6140c26049527a1d42046f1a22fc4a4a52ea5445584f5412144a5990b6a262951b055a825488d97a4cc5aaf611315e25aab8c22442bc5b5572145e84294a13b266b6a3a16a2f44684f94a83857a8e2dd0d)
(k 8 27 0xc9a9e5a9364c49d95123610ca685b152054a26ab8cb22c27ca38e215e378a30af0baa8251c9e92d4a444d4533254451a4e24e2785ca6e2824ed070939721c56f0b893628c4590e1dc53c2949b2fc0cea08509162d44fc2341955349c9493d27615349c9f93b21415cb50a951c2048686f0c92146706121caf0b511d0ca5344393749c2a9220c222c428ee1566884a49509b2345e96e13e2a44f0b511a2dd6f0b516f184bf22413ea78772f220c4a8cb2d6344518bf16e3a8dd8514930ca1129393668c2d84091628c2bccb2a22ac8d9370bf21cad86b09b2dc2fd6f0b71d533)))
(br 84
(k 3 6 0x14a9b93b1462bc24c9b)
(k 8 35 0x294cb0de584449730d62b4298998ee41ca38290761344a85a9062b6b5899a6e2cc9d94f1222e449cbd90e44c9d15e2a212659c9f9530ee428912f6274b78a502149b2622948e89f31283826c4a96f27e54c408a12f627d071123090e10e4589c8c610a44c4ec64c51a8e498cb14a57838a962b62d4a897928a136b68751264dc9709f1572bc2bc3c8ad10621ccc85ab0a3246046f07f2843248124c126508ad25c2b55305aaae3a8a9a7612a6592d0972ce53c488b926e32c598b38b914a4f93a938a88af25a2b4c394726e53c4c5274cd290528bd1662d44a89110e4b8b912727c898af2342bc4e820e4da76564aa94f1a12bcb78ad12e16a9ea5213a25d2313d46c9b84cd3b15e4684ea62474bf11310d5448e9a216732c2e4a296f2a699a1202d4a52124fca9a7a5ccad94f25a2a68390d1224e91b226af82fc49d0725a4245989b13d4e44e5130a15c44b49712d27a5e93a2bcb7))))
(br 134
(br 103
(br 132
(k 7 24 0x21ca3852a0e44c14a09e4d88117228c4bd3941c51d1310730225c7712f2cab38a3a364cc25e4b86f26661cbb84713e2843391308b59c318711722bccb57c25c26d6f08341c23539236214214892c4124c4a3a12d5bcb70b2a0e59c4b97e12f41c2353915e25c2f4cb07a1851904288715e468518fa15e27ca68c22e40cb2149b2e20d48e94d2aa114214a10fa28c504b90811c4554b72756d)
(br 104
(k 6 14 0xa08508a895a6549b97516e89842aca5f415a2a83ea322348f9134742b52916f28a2328e9130d213a4748d30205a508be9714e44094a2d2514611192c25c45b92d28221465)
(br 181
(k 6 23 0x8c84d8d1a5a57cc78a32322fc90973042b3a57d1f2fe32ccb84b48b2b6ab8b70cb5bca39370bab3a294b908b1728da7625c1f513)
(k 8 27 0x4654110a2b42542142149515a2fc9ba6627413359d5b11669ccb9872e62fc8394513320e8f95726d1d11914526d6f0ca10a25cd98b7af652827d5323655cb19230c6282a39732b619cb788320eaf841d450d620cab9732362345f9471fc4643482d91a3244084e94a4384daa216d474b913916d1774cd8127a2329495505cb02bf84395e302cb883aae5cc20e4b4a89571843789c9462bcaa84da66ad8838604a495541c9e97b2664d97317e0ce5cb2616555ca89192e6658b2a6e17e4dcb9ade2b6529474ec1f451427830a8e4d9292a210ac287126e234515392aa898a88951624641722f4568551464d847c9b2e62666595e51c9ba7613e3284a8b115a2ce21caf0ac09d10aa29470ca4d89e0ee4b84a8b90fa224a888530a554648b113a8984cd3b5bd7909b04aa3a594bfa822fc5147d14513c4e48f9721941729d96f2ca1957915e44cb7))))
(br 88
(k 8 28 0x8f86051f25e52c528ad09f32c1dd3b14958c418b311f41d5f26e1364b8224af0578c24db2e16712eaf88f90a89864cb54a420e3397e0bf2524e451caf0a5214b52661dc2bc610af52c9b82d49b1122cc419372ca1dc8388b1c444c2bc9b15a41c599372662949754426d17030265caa8a5126ad93b29eaf89ea722fc1d93613641883a46112a584b92d0ee53cbfb122142ac5f9232966585a93e2cc8991b4242fca588514a20c518710bd96a4d917113424278a8ade4dc838fa15e8e85f844a764742f420cbf16a1069d8cb0cb27c22a1212e2ac8b0971842d456d0928254494806e4dab699865afe2242554f1160a54e51f2bc2fe214bf0bf52c7d4641060ae1f47126e3488912a47c1f48d29613620c7707d12a2d844ca791f0fa4d95e13647c5f93a2ccb7)
(br 78
(k 8 23 0x5f847d1d22e2da5145c9974cc968a326ca8852a8e326b186588fade21464d331162ccad9371469d84a49d8a528e5944294d21c998ab09a2cc9ba9e52c1394a49b326244a58bd11a3182aa515672a651cbb94b5b45297f29e1fd090b913325ccb9632fe4ec4894b1462cc84813642929272bd94b2fe53c2d897192474bf26e5153d10907b1549b92d12a2d4528e210952c5a89528a2f4528871364b48f80c88f92a4b48ba724a417e4dd9725cb704cc65b2e1dcbf94715b41c32d7708a24d091063244894f1722cc9d91f57c2824e44993725c2955129e1168f95f11a8985c8b287f2944a9451294742825aa7a27a4085294d0c225d5f0b94249f)
(br 165
(k 5 13 0x9723245ca39371726595115e53c1064994f27614aa88b94a45b907)
(br 91
(k 5 17 0x2bc26cb51225142e85a8d21365e82294a2e51f27a5f427a72554b2897)
(br 79
(k 6 18 0x15e1fc4696527a21c1024a8af1bcaa86511628a5285c8bf1422b43487128a214545292d413724d1f0f658ca29130a5474b28ad12a0f41364988d1846b037a522b41b48d2242948e96726e5b4569a216a4b909)
(k 8 24 0x8a284b515a12a408770b55440a091a5a8c915a464b393760405fa764d896a2617e8c94517a5a89523a9c8a28d60bf4e4b791d0f46056517229421c4689515a2ac5e8a517283813921cb515a4d88b2262e4518a513d1f00f63f95e23a658b915a11a5e826c7f0ee55a3e18c2785b1161ac4182847f14a204848b915a5f8b32142b49704a82b8671925a936544518710ab8bf026cb52269ca8e578a32d629e4744f47c47c6f0ca8a351c2fc2fd47082464468c2474b586f09e4f47f11d5bc13ca79634dc4584d8bf45c848a294f1422b42b61c445d1d2c62949b2141fc2b2fe2828f8a3b6e1363796f26e1ac518cb4cc1fc4d82951d27651cbb8c92822d4578a321226c27a32438438a51162d4504a89ab26c848a091a8384a4bf1dc14232c5a9472128c9511062cc8992e49851c4e45b4908c951c19c3b8951724686f1164f49984e4774ec21553139534214a547c4b95e45c4186b16641d5f)))))))
(br 142
(br 94
(k 7 29 0x678a525a1dca586127222c3a88528a1462dd090cb9064b8b12661368f8952624e84684b9365585294516247ccb05499e5148c96b1568981369e92e2f8b78fa0b70cf2a45694f14a28c7d13a2c455a6e23e26c559c22e24f450907106204b78cf12a4eca791316647c4d84d8fe4982a44b88d1124d84d90a2b45284d92a2cc6795e19e4cd1b)
(br 86
(k 8 22 0x14610a45c9992622c4a8b30c244cbd89f09524e1264095e08d24cab04f8954a44694a07d2fcb1236266234b9064caf24c458b910e25c9b09725247c12e4d90e2fc3a93a17229a4852726e55c488a322e1172bc9509f1dc4689b06b2ac6044696f2aead85508b9262ac3b89f2fc1544a9624cc5942c95715e4b9c20812744cc7512626c8b91b1665544a84995e484274972a413a688bf22617c949411260aa348951331a22843c89526c12e998ba13e28c8d0bf46c162a292224e5284689b2e456c2351f2bccf)
(br 78
(br 112
(k 6 24 0x4a969195134c898f2e6594be95513b4cc254770aa28cab8ab12632c4284a4ab25c32cb109f20c2e48d11f4b425c9b)
(br 66
(k 6 22 0x52ada5545088124e136599730a54dc17e9093330a5c42988b0b61d43091a9e85f88112a5151f09b53c17e9b87d2a449cb109b4a412e99ad62d68982ac9719f33c5988497e838b68cf23e2a45293e24e4cd17)
(k 8 28 0x2762122fc1c48b8ea32cb8832c75212688611729e883a721423e88b25a1392365a44992d0b21a45c8ea9b8aaad62ae4849ba820cb0ea4253d2ca344ad93925aa783a893a6e2289b83a96f5549c92d4cc554439391364b5312260cb24e2e4ccaea3451f08486f64c9993b10e4dc8984cc65aea344388ea234810a313e21c5c85b10708fa7237883ade0a31168fa4e25c8b91316626c679092dc9501d4871ac4b8cf0678ea1fc5c93922e27ca097e20c5984a9362d64fd070d148433d13212204a90bf12a06e25493936244b104853d2b61acb8b624e4c39592de26c4ec4b99731a11abaa661a414c9309b996b5821d3349c27a4dc9745c3e893a1204f2fd4f22624e2a4b6a0e24e588aa8ba92732cc693929e16c5f89f0fe94853c9b09ea125f9292b61f48b91312e2acb708b0bf2a4689273221f441a3e5285493f11f1724f44ed3719627a4196b266938408692fc1845b16123e9688f95644d45)))
(k 7 21 0x20c2dcbf08b11724c5093919326c8f88ca9e17e99a5217e67824e1fca59455d4a484dafa12e908754a4c095527268832c5f96226c8d099a3209e4d91719625cab0ab4243444d89724e32c419531091065893712a33ca912904d93f4f4c699e2f69984f8cf2a419c8f91326e56c9496e45cb90b90af53c33c16cbf15e1ad331331fc418971023456d06791a1251b))))
(br 92
(k 1 0 0x0)
(br 74
(k 6 23 0x8112e41c5b8d10ea4dc898c909f15e15e47c9c8612a62149b1c1514498391465b52910e12e2bcad0bd33c324b6a824c45eca4a120b127694a7e1364dd171292de5245150923627435937196998a9)
(br 150
(br 94
(k 7 26 0x196284598b50d219e45c33ca994934a65c8c91704a5ec599272da848350cf1144293628a498a9a3e10a47c988972265545a9512a6908106a299e5b8484988b722651421290a0e4d95311347caa92729e2cc3893a226196a28ea15e2cd1b26e09d2c4e1)
(k 8 31 0x15a1374842d4a0ade2dc3093947c1a4a2821c691472bc1b5390578d2a891726c27c5795a194514810b54643a8498af22620c9b89f0d61b44095528a1d43289d19654d2714713e49ce108b9c21fc2d5272324b84d8bf242384b74a429e4ec7096a5543291a0a78c29489d2365149f95322e4dc5b93123e99899a120388948711149b0125145b8312d42447b0ea04d83120e28cb54a4b287509e3e85b1273241f48309f4649b91b1292742b45b8da1dc5985692e05a9c225ca28b71069488493a4648d8ab2624dcbf1ad1562c8c291a204b112123244caa9370ea5bc9399e12928a45c168d246c558612765f48c8a09024cc4e8912ca4c4849a211f504a9))
(k 7 24 0x11921211f1a24d83f92716e344a520e2d54514253c2de22e59c58cbf96749c989330afa12a2890a764d99654c26c4ba0e136388ad96e47ca793a09b1428491716a47c93026d212ce2843888329e4e91f232558998a9a3e25c52867a1257816e348cb424b30cf46c27467a6e1450b54649b12f2324ecaf24649c8d91f1964dcb1))))))))))
(br 130
(k 1 0 0x0)
(br 104
(k 1 0 0x0)
(br 158
(k 1 0 0x0)
(br 145
(k 1 0 0x0)
(br 141
(k 1 0 0x0)
(br 138
(k 1 0 0x0)
(br 112
(br 110
(br 132
(k 7 22 0x15226c6592711a51c3a89f18a0670671fc9b29e1644b86b0e21f4494890ae1dcab88f1964984d88612e112b197a24a14512f524c51554a4972ce12ea789f92f52c4bc9d15527e9c83b8d71114cc85a5607d3143149b11e35c4ea5a12a2ae4495212e2564e85f19642c448bd49ca314712655d5306b93628e4a424e4f98a55c6b84faee0fe859462e64285cc9b2961dd5311e2f45309712924caf)
(br 162
(k 5 16 0x4b4bcaa26242794b1961a464899a921469888511e56ca98af)
(k 8 28 0x167554b783d92e948b397f0fa564bb9492de18c6b87725a95896a2e26e52d2f12914c524628c209f26e5352925e428d6a625d42964c49fa6e2e24b85c98a61c6b92f292998a594d56c0b931434b024a412ea8b3655c6055509315a28cb88c92aeb28629556dc2e494b4a2ea979311654b4a4a4a18a13e5fc4792635d5305198a1ac4486f11e16a1364c4a48891847f12d2b44e8ab9721466584b93e2664bd6f296858bc849d255248998d058a4a968aa92d5a48b892a5624a4ad31018a3b9462c492ae664c3295317a56ce69bb32e6149588919623c89a5e1694ccaf0a698910a24a6593e146314a496b27632c408c914d6056513363424c630d228e9784da262ca5e849a5a24a44ca89629484a9250a33142996915e214a68b955c04a4b8244a308917c1f93313214c6586b0d254c32c9310226cc50fa15e44c948ca14729a62a96132b484baaa12642ac2868a917130217924c36a5255d39)))
(br 134
(br 98
(br 75
(br 101
(k 7 17 0x1295b41845686f24a0ec2ba821e4505191330ad24c9117341c4b424d3315a49cb18232ac4a44f0ad14aab80ecb68ee2ac278930fe12a4188d08d2b4a3033d330811145688627ca39072ae2348b9731475ac6514d2da4949992d27655ca4852ae62644985688654513)
(br 59
(k 7 21 0x25e4189b116588a50a51143780f44924cb689510227416c9f1652ac56c62d290f25b41e49926e4cc5289528c28c5e4791330dc52929102928b58ada7654d0713314a6cc8b8992c6468a096b16d55c55d1d13b41c0f4951a56cc5ac83ade2da0e52f0ab2747545f0b120c498c609d0be248518930ec9996d13e294408998ca54d73)
(k 8 24 0x4986705b4b48e80fd3b1264cc3383895a1269489935c2949d04a4ad24c9f0a68ca2b49494f44c29a8987f0f25f89b03b112558358ab9065b84dd4d16e27c2b1532521290be8ea7626c4852726e254b1a0e14741c99883252126528ad16e26d250831268b92f08b0678d758ca98c288b24e4949494944cb10b74742a641a3225a20819d130b22442b89f0d65f8319022260ae459360d64e8449192b435c6f1090c65b44e89b102212096b296e52492a661ae2665f86713a26c5691a0760c25249b94f0460b4bf8c29122b49488b44c218c28670ae2a8208e208b44c2a82354cab0b141c35c2081b95627c4c85f12216227cbf11a5b49321418c2f8c5a5215a9684f1062122c91902f1e43f89912a1143083f0de26ca3)))
(br 147
(k 8 25 0x2920eecf84658329619151d333265fc09ac228e4292501f94732256c9b92504628d33306b285192f6d495851ca355c51d2d0ab25624a524531250a65f9022ca474a392f29e5240ccbf14a14c9296b1491224f92b09e4b46b03908b194cb0518673264f9b52d610cabac623a2fc1f8cb1462ac9306b17e22c9796316e838b48812c622ca393311a4644192d0ca0ca6592525e6bc958912ae5684eca594528c3f9b32a222c4092f04096ec18cb15a274b1a2e1021fc294979064b45c85123a2665886592627426e5b8ca2663788d15a58c2dcbf35c17e9792d29e544ab8cb0892525dcb894f15a484a88b753513)
(br 66
(br 91
(k 7 20 0xa391610c51d1330613b44c6b11364c2a88c86917e1443287112a27c4e9471fc1944d9020cab985844e8860ca979370da25e898bf1415353314d2ae27841a96232194338ab0aa1dc3f89108b20c2641b14913c1445fa96266958c613e13b20cb593235c8e97306e0cc4e8b099329a1fd3316c22c288ab30252c9b89f0ce11c419571bc4ad17)
(k 8 33 0x2183bac64ccbf899b265589512224c12923a4953329e544adace51c458832de24c1dcb10935ac9f0a39562785f89330226c472420569b85fa0e28e0a63b8792fe5ac2596308629a8987f19618c32c8326e2345b03193b256484ab3265bc488950b65cc4588109124d570c98264cc9d0de1130474a4978232764f8a08b22de458c993646420c770bf41cab89111a5684f8932f64849692f2c64ccb384b0e232c9b8770f21bc2186b0c620c2648b05315cab85892a2745dc1b8532924bc9489da6651c55d5313b15c118a3a2624c1a53709341cab12513b24c4a46b09320c3b8bf12944c468592b40934dcab0ee2b4459332de5cc9b33c24c14c5b2de194ad894a6615c17c832ce524ab86f2c64dc58c9d0861fc3c86352c26c49a2e0a0ad2568792122644d9ae09d9264cccf13651c8b892a522269784993a13616d7308d32ca781566789d29e26c3f9264bcb1a0e464b9))
(k 8 25 0x49426c89a5e2824ecc79631464dd3316d54ca7892aa2292a688e93b0cf56d5703794f28c31a0e1464b45b0b11368b8b188b060c4f0a4c69a30aa1dccf83f2c625ea39461aeb08b199e29a28c9b07709f1846baa611928d7306ba822b44f97f1461b4a79752124649585b26e998659571574bd130a341d6f0990ee1fca78bd93628c930ad022d771ae9983f29e226a396b2c65442985b12b55c8392522e3084f9265f83f8d894618c28c4f9251622b48b09f0519ae5049b99641c259530a31fcb189495a10c3188319c6149b0692fc5cc28c6714a1bc4d88145c08393eb987a15c9b8a508d13e5688e96153c2b49b10220e5f8658a345ca687f24c2529d8912da54cb29451255048c84fa665342fc2b02b1fc4950709e4dc8b92f51c2b45ccd755d4b01175cd4952ca38d21468388324a266a68a4aae6d4c484cd3b15655c419021ac1f92d0ee44cb7))))
(br 103
(br 66
(br 201
(k 8 24 0x9b1962545b8ab1122b45c8b7af21122ce54caba8225465840a5a2e4b494916d2569095f24c4bd2514d1264ec5ba5214d4ec8eae62522ee4853b2e62528395f1294749294914c35ca48562aebd820c3fa7632c3d8470ee62c2585316e0dc2f8af2e64955b12d09b5245f97712d35cc18b7abe474659252c229a90a261451494ec9345c4ecab83ba5641c20cd70d756c5f8af22eb181b52f1ae15a5a561155474928b38cb24a2b52917925c14cb384b93635c448b742533)
(br 210
(k 8 23 0x2fc5c8ad08b76c55894af617e6b85053724222c5289da5a25c8b9612e614122e2da560b692852a5226e4ac4f92a0d21840494913a4692658c2b4b08a0a4a53483896aae1729582b5630b22244a8b90ce2c42f8d754c10d210ad27c8e85296e1362ac4ec7f36625c4edab1ae4989b84da52bd81f9531364584d85c95a2dd1720c12a4d8ad3865544f87b25617c26c8b4bc4a4469411251414a4848b9ad25bce19a751c56d2d065a529b85284f9ab5bc5b8ab4bd13065925256b186b9264848994916e2345284da12292968848b22e64b43d9413b6484b292b28a55ce188b4bc63)
(k 8 22 0x29a9492f1630b2a562569496115e1835453b2b44eca50bcac6ad84dd5144c4ed731134bd811291795440d29488912f2fdb70b22f63c9091325242c48b0952e41725058129435c5690756c4b4a8ac6a98898652e6a382949693b44cb2945126212b993a3b22f22eea692b0ad4741b4b712e2aadfb0242452484a4a072a38df828ad25d43c9bb2aa4b42d9474bc5548493a9982c6528b725ec09471068b8a9897a661b45349320e17c5949b89d35cc59632261ae5885f99617e4f84da12136b084d845b06132a99731264cc9584997e0e26b82b8b2106504aa9721262122fca689aa28b6a265289992b2424bc4189b1654ec555130231442e52d0ca2825aca994d14d554b296320e225290b9164ad5bc0f44e8b113e35c52827d0916225c348ab2fc4248309d2e414d5116f17220c991812b48d)))
(br 75
(k 8 23 0x4b40960f41ec8315ab188ea764bc3e8ee2924b49d9ae2c6d985288c89b0b22244a8990f25889f16ec9826e4d96314135d491122546bd3b0d769cbf8b74cc4b5730d705556955cad1a40ae9794703da665688d33662cb595b2ae27c9b8ab36664c8b9731331565cd3b32c1ec4c496830a6656c9d85a43929a5cc96a5217e26d0929435c5511213e4695116349432c950b16042557519306593a545610aa224ab16e08626cb0989092494a680534a164ad04e89495a3288316e2fc9d8d28989683b95a424af0b495a11a2b4a512551493)
(k 8 21 0x1620ca4181fc4f8b992a2822989b0f69995708b18c4b42fc0869799626c9b8690f64b5335bc29a529320894cc9d0b109f27483016c9f2de1fc29a6641cab96322ec989b8832665585148cb021064a89d14a2664d89488923a9284d8c6568c209b20d5513b0408ce1920988b2f616c5bcab94729455c4d92945c96894a4a2762bca9a6e2a65bd33184aa92609f03b9365fc6594a14c9ba660fe589630f614a3184a87a26e558b715e13e4cc5591728e26cad0ac25e6143d852996474e29b507a5440e5755bcca8a6a4a5045b96114755513)))
(br 148
(br 88
(k 8 25 0x17a464c092125a24cc29512c22ac10a16d8b11e568a315e2dc4dc5e9363165f8ba8b2a5e988a08851360771964a8af10a32898a3203eaa9850fa282a892153410630c9b92a24c5e84f41c18f55428aea24ca88a5a8263415ac590a1ae3c89ba669285b813c8f13e2dc5d45b813d6323cc32264cc1846144f52c13cad083504428c5a423284faa20c21fc952742542fc850ca2bc2892d13a10a348791b40f2389273520a454d2d2aa116b092106d24e24d4b05b27435c830832149885695b1968c94a12a214ca93b29649c4f9850fa294928510d75549689d86b2960ca6b94f2e64ac4d93a2dca380f4852fd0908912a494388b195a44c5fd512422dc30d070d716cb08569614b430c41913149584a88b7274114a316524a26c83a122fc05195a2fd2d242494459090f2c590712a23c4d94a136a689995e24c08e5688321497)
(br 73
(k 8 27 0xa318414c9d08b29a44ca50da12a9394f05ca965786b94b1065ac658861965e82945b14126244d252aa20c2546f0950d4a795a0f212a494418324cb274a7a9629415a4e83c9969386d1544944f02bd4d2264ec8b95a484b585113a32c9694714a2ca2d87921455819c35c61254a787d13a214528ab26c27c7706f15e09e20c3c97245c3b8309ae2ac3e8851fc296428af1564ec898a69725bc185a522e1dc2949b2424b41468c99664c494d723c03d35d4b22e13c9d92d2422ac45ccb14d49c4d8772fc2fc3f89d14624e2149f14a116b78309ae26c1bc35c5184f13619c3b8ab30a1546110c92a0e03f8792143188b0ee2bc6b94a0cb2144191714723c8986597e1dc6b95a10a51ca8a4ab081c5610a541c2743890a14a208af071534618bd17e4949713b20e1969995325653ca38429365d4928148c92aa51c9514b1ae27d2707a1ae5784f91212a27cbf09f13d09)
(br 95
(k 4 12 0x13eb2a6644c4d8b91922043e8ab0b720e9d8af)
(br 78
(br 66
(k 7 21 0x44ccb1060999961a56126e0a558513032a269782d98608914d4d0a541c9f0fa12e848619130c61065286b2121a48f29211e5e81c45292e12e8987b2662b49b0ab11227c7f089186534d287d0ce1fc4d9092541bcb90c30971865944789e16c3f86f13e4ccb7)
(k 8 24 0xa595a104a48890de12e6b826c6b8419092d65e92e07c2f46f0ad0c6278530b0a6620c5586332c25c419861868384da9232412e4193e3282d8670ee5184b8218ca3f825c6b8ca44c194ad13e28c8f0658f609726cbd24e4246106189e17a9383b2260d40f49709a1ae478378ee2ac2d8a32dc20c999752fe53cb9841a0e1548b80d49b30c08325c4c48b2f48980ecbd4cc5d54916f4ec25c7708920e1343b90949c359ae5ac4781eb2a1921ecad05354b2b49f0fe17a26c3b8972dc9504a8b65c89d83912f2e62920eea09470c614cb98b1a96b099600e518ab0fe2dc44c8f089863102144a08570e49b12d06325c6589f18412eaaa9a32423c266b09472a653cad9730c62f49742419684a0e2e4a5))
(k 7 23 0x17a0bd52cb74cc4191719cb19130b730c554a303395e5c82d84dc6b97a1dc518c30aa5b8b95bc0ce57b360ce2f50711723c2bc3b02985b1463396f27c2bc89b0a2ac27c1bcb487729e6348b84f90a578c91ae51c418b497322628c8b92e06730a42b3a0ce8396f1654ecad12503d156389470ab4ec418350523248994158414c8487f2921945185513635c7d)))))
(br 153
(br 88
(k 8 28 0xc0a824956513a5f42eaa491915a96913026d2d2ea5852f24e0e4cc97d2ca5e4569473064248caaa2aaaf96329e1614bd5326e136424a096115a32d4d262544312939472de52cba89717521297897a82634569612321b449d5118d226529311462b62c265a5a9d85252f13a51c3124652f4b4254a68b712f594498a3296494938cb2aa8488cac22b498b2a29a17f2b64650913a24c658610da67ca3941254c68a6a4a0d4248590d22b4b08792a24c51d)
(k 8 28 0x2c22e51d12ab3927146154af8d09775342b53b0ee1f43f8a68ad2fc28d470534ad17e4f9611221f44293714d5044c8ab32c0942149390929244d4d06a15e2a98d0ad4943085d55131a184b935c5c4bc92e2f21e4659492325e81a9a11415149294a16121226c6494a5fc1e80bc338529ae32a5e4ac8e94b0a624c3f84b8e22c24f8a294612f2c23ba4e16125c4d84d2ac2c29789923a28d7516114a544b989b0de474ba86905535c7d12706925cb705e9ae24c35c3192e53cbf9312a25d42992b13e2e66592a1362e64f85e9ae05b28a5d43e9ae2644b89f2765b90a0b4ac24b425d411a4ad1510ad5044d9724e82f45252f15614c2d8a3274b09273022824bc9f14f0be9d8a68ee1fc12e4e849d2f23a5855515a6b8254d72ce5249b93125612a938350d2578498499315d4b909715a28c9393115627c5c86ba9224cc08792c2a284f85695e9289387b2fc89))
(k 8 26 0x4d04ca2e664a991314753484884a3a4a8791634649092b1474b417954495504545610ba92d2fc650bf4bc254578931471849b015c970ee44c9b112292a886f12635c3c84a9472145797a2764644ac909610e232c89917262a091d25e4b43295a28c1321b44aaa25ccb094d2ea22e989272ca4bc9687d02f5a52ee24cb296b3268b92f30252c42a924742f4ad49425e49c96aea44ca595128220e6b90912a4c421484a3a4ac908ad274594a092504da5e49c42a124dc504cb0f24eca50908cb2765cd510bd634ca9652ea194b082b53b49c49c9097129241cb0965624cc93123a4bc968a52324255b)))))
(br 142
(br 98
(br 92
(k 8 25 0x27820c9b0d645844946106a58518de2da4b4448854cc1a45308506747c9514716c20d2705b10a48489827aa64e8126bdb0658c308a3a96484b994919954c4956704f24e15d6f25e2ce5189b1832ced789493325a5b81ac8d2320744ec891360fcc48a3a96a08272b9a8e53c4ccb725a13cb09215b449c2044f10654c909394dc4e4b393744c9f0518a8a422743896126e65d4b0a34e41b8792c65bc4295741c1122149c93709e11c3f8aa8be4993313944c4cc46a321e4378ab8cfa0e4dc665472ac274b711325e514c590b27652c51d5313a5cc459110de58c13c832664d99e146234938511211bca98830ea2043c89c87e2d4d7)
(br 85
(br 39
(k 7 18 0x2ae9b9065ac339270bf64c10a1e46713a0dca792e0ac0d6a79270ee1841587134614cb19961263f82993e19e9781056328e464a499344c0ce4b92f28e28e8988317e318448630b111a51c7113a1a4a30a490a4dc9c96f28e082b28b1a2228c28c7709749cb7)
(k 8 26 0x42411a26c419130d2274b4879112b884612ea385dc9492ea989484e57108cbda0e26e0e894ace1390f22744494654c428cf10644c3fa422da2a683916112584a891924a0acc091f0ee22c968532f61aca3a4e0fe08cbf0ce12632c54d39145584a889489749c4e53312747c44cbf12d212428388c24948c94709d92e23e4287129a4b4569252722c4595041844295335e6642a86b08527493851a8e26c484972dc25c08c949370ee19c3c9ad5b4a29022a634aa096328a2d68999327249d490972fe1c4b095336a0b43096d226282515990d226e53c518b72269c82ca8e326408ad09315b28c3481f0961fc32c4328e4bc4589b0a612128cb716320ca98c9a264489ca4a10a154298970c624c5451319e51d490a293724a4b8c19214e4458812ee14c3b9472f6838a9913136086c99632fd57))
(br 78
(k 7 23 0xa38411391dc4ed070ad16c4cc0d2378910824bcb08cb25a22ca39469381c90a25c2b48311f44c9f1360de6b84f890926214c299e09f1025691208512a12a84a6626e4cc96831a52724d294d2a664cabac6282838a98a6266149270bda669c81a45509242452547266518318998de4484484144cb714913625c838410b54844091330a2248d)
(br 160
(k 6 17 0x2924946592d12558c34894a7241c5155708314c27c93090a525685bac20930ad28d292ae10c1dcb70b614c6b8cf2c216e358de12658cbf0569494a4c692d2c6494a395744c5148d)
(br 64
(k 7 30 0x52c4288b0bf4bc448ad27c4a4970ad49c8b838a0e02d85a2444593e2342e89c8d615c0e4711071f48b81cafe0d222e4895a306339260d2ab8298970c255c950860b622c630894dc1a45acbf25e13c3195715a184218ee1e43784f8631fc214888930d24dc2d9ae07e2b44b90612e12255c14c9516c12a20c910aa318298d235c9391307d1ac09a4f88322c1ac8989e5b82d99613e22c44c998a9906214b70831e451c970b712e44c430961fc9b)
(k 8 28 0x13c96a921ae6584895a4644b8caac20ee53cb509760c8485187228a8384ba4a15a1d43b87f17e54c4d8b50fa1743c86311421428c126535214a4625112244bca3a12252c08255291c4a89391856a4255250b75b42c8aab2229e10a94911272272cc95717ea498d1491172442c879352634b28a4b22544aa9712da624888a690a122aba5a13e28c9294d464104948a9a222fc8c9255f41a453d49234534928a311a1643c89492a4246b5071a94e44a48c8ea55cb88412225a89b83a8b2634429933125ccd681248c88929e12654cbeb5e948125294b4c69392e2424b49992aea4ac212916e16889075464aa8790b755c24c51851a6e26824d831742248d514126224a69132ae14d4a4c48525b49ca421a42c8b511a0c48c95a2b933))))))
(br 94
(br 107
(k 7 22 0x11a4b4b491120e554935248c9252621522987d094842902144aa9261d43783a91e5bc2d8972b4204948409290a9a521256fc812ee579262a497a66252898830449172a61e44190b4a44a85730c254929072a62bc4d84a92e1865684d90b46425d131294ccb103e8954a4b509b2dc42c2695128a2d25142c5552a25c4a69572264249512f4cc9d)
(k 8 31 0x25e949364b9251192b45487d0e203a95e30c3da5212ea986189b23c10a4da160de4e82bc9b0f61bc1d92a11e44c998831312748c99604e92a1f4409330f21d48c92eb782bd3313a3b91204a86f2748c8794a42185b1161dc3a84e99656d0716a0ea29e4b8b52aa14c3897320e1bc3b89b15e51810a1c41e86d09a6495e554468790de20c3e85698625c988478ea11e51864a0e15ab7826c1d44295e28c9091706a569490ad1c4d29094a411e4496d0ae0d48f8832321c44a4ad32c15e94879212524548aa15a3b89488f10228ca396f19641c3b92a2d44e926063326448c58cb25e28c970ce1262c88fa0e274465330e2252578b52ac2b44dc549491961251f5290f21c4c692d2624788c8710fa42830cad1222a42d9330b2242494a4a6e1c4a98ea1362526592a152578a58972d41bc9d2c42a606720c428712264492a1648484911e1146152506f1f447d1907d2ac254b522e4b4b7))
(br 86
(br 144
(k 7 21 0x32c28a19644aaa196a58b962c358968ea2bc9d85309f24c274b50d74e4a688998b13b14ca992f2c66786789496a6d4d28b928a0282d49c90725e4c4b49411522522e46490ab68da1265944b92f2764e4b789b2da64ca9aae26e2146794129a6949883a8921643696215710a2a49398b22254cb294553d0b)
(br 88
(k 7 21 0x12912a22c1889710a1ae30c8f156282b08928b210a3486fd2913b1b455963216d68aa814ad2235510694b41172551933a59c3492d30a0b2b0815c6d12a56c4b8cf2265cc999530b612a858c5aa21c4b2a4a10a9488d4e40ea3689212e1a49d)
(br 139
(k 7 21 0x19216c52d8f1614e453d7325a27464ccf2620ce9d89dade1674a4b793b2b632d3715555c9308d17e214a09571225bc3193b09e22c4e91e24ea384189511e18c6792e19e4d833c85ac2106abac62a25ac4a52714f2169c89393a4bc3b86bade11e5495713725c25d472765181d485ac24943d89d2764bcab86328e2724a48f2aa26c5a88308f13cc3)
(br 189
(br 103
(k 6 17 0x9f13935c57814d554ccc092931658c5b449a260de1dc4f06b2d42262d92e2ae24c631850b92d44911f20c1dc4b84909e2749b06d13619cab)
(br 133
(k 7 24 0xbf80ce4fa9651c4789128224aab94f15e6197715756c60d271391ae4b4b389f24e14cc1b2626e26e6b98b2ee4649298329e51d532c61935fd3306f10c28e338af09335c4a527067274cb08f18c29e54cb19770ae2d95720c19c8b09f09d24c97)
(k 8 31 0x15c8f95536a15e11e49aca50415e2b88f24a5045484954d6048f81b4af09e594549272e6b089b9360931724f98b32c20cb513716a54c928ea24ea7a522a69785494d16a9689389497224a23c98a6e61c5a9732a61543aa720c924d5108908924e338a88ea4b4489020af49ca89ad282ad81709486f2669b89293349cd285caee0aaa9865ab606f4dda12a21b8479560935ccb295334e24e65849d83494b193325ea382a24a5550855848892d2da03951d7327c5a89b2741392a24b4b58a92e62eea995e499270de20c658ab55c1545788f0de0ea2bc5b08618c4188b0af13a9395709e26c558ee1260de274c92de4bca09530ea22424cb90b62d4469ae13e11e419390635b4489112ae8382da24c3793a4cd291ae2bc4d86311a6945585911e55c97)))
(br 152
(k 1 0 0x0)
(br 169
(br 103
(k 7 21 0x7b12e1ac249521dc4885908624a368950428ce4a4b504aa52494c906723444c570971264182d8972fc2ae3d93624a25c44d392ac4dcc39472ee494b19131374b46b892aae278225292aa16c554591576b42e4a912e254af)
(k 8 28 0x141030d1f11cb9a524b48893b25e3669b96f27cab8431072fc224bb94f08916d3308f11630c4894708616c279570f603c5f8ae10a1f44888d08622c498ee08b6cc4f95606e23e618d6126494219360f6266499ae0d64a40ce6482991a2d408ec19514942d9262524584298608911d57085085324929362663b95e15b24a464d396b25e649691062ac35cbf11e5342d8ada8e4dcc290709e55d3909f1262acab9252321264485925c444929292de41ca388f94710a619331ae25c2b0b4a6610225cb78a919523e59499ad29489d89e126b584e8f614b5b4d2a6e232a2854a5a2321864ea5e11e888a2aae15e6b4c291111e4b49d91320e0acaba723a86b84949b95e498750812525f833ad651c4e8494af1224b43594706e0ac4591e05724c8c88516c19cc99631161261b833ace4f864c2526b8f65acaf05614ca38861264b89c92520d0b))
(br 103
(k 6 18 0x2262a497232d28af03a25499858c954a426619cb913a2985486215119c591332ac4bd8b0af55c35a558d70572bc158da2c644c83)
(br 133
(k 6 14 0x24c24c9686127c8f844a2212527c9b8831724281849f2828c8998319025f82747b13e24c97032c451ae24cbeac223e1285525a1864291112a2fca9)
(k 8 29 0x15e102151324ab98f1224b45c90a1c44485ac9f040ac256cb697324a578d74a410a4095217728a9995531e66ca69572b65ad3724c24c6318f0ac12645a260c6b1852c9330c186378548592ae244409262e45a89220c24cab0cb03490a2549f0aa1dc4d88316a2ac9d0af06726e2e4172c98553464cc6f1961249318612640824d2735c22c578ee1ae4d857ac610a3584d93a0ac559070c644c4188609f24e9983392653c3193718610c0de9b8890ae578b6a0e13ad781bc1bd3324cd71191ec2a48d10615eab8ea1274949c8630549ae0ee3792d1560325aa522522bc468b51d426d070565184085146d2bc4a444d6d4dc2bc770811254a4d71a55bc27c8f93a23ec595706741c19c2d52910622c2691330a5c84189d2ae234898ea2ac6113308311205724c548b0983274558ce5ac03ca327c3185fa0e26c4882b51c2a42263165484292a949a51264449d0934948c8310b255c97)))))))))
(br 88
(k 7 21 0x16a1e43e84ea5213a32c524971162662d8af038949424770948e20c84a49d12e2a25489117d12225eab941302a48521962bd3712f6441ae5494d25e41c5d49b2729892a58426d190952fc0e224c4a93315e4e442a521e48c84107255cb8a4a2922c83e92524e4845485511e2145f95613a46889)
(br 78
(br 92
(k 7 20 0x671ae1266790a10a5b85845327c2345108d252898a394625223c42820aaa1f43f8478a335c16c299072dc1f4cf1d406b0b65c56114626c37aaa644b694d2224e4ba86d4cc0a6549214c429242883a421b48891f0fa10a1b5750cb19e525551460c29882f11226c8309f09329a10a65a526449989988255c88865a3e11e1eca0a9213ea2829aaa1460b69996e1311342d91212620ccf08f96e4d92a05352c8f90718626c27d6124e35cb5)
(k 8 20 0x2aa0815549509da926794709525c32c290951c425416ccf2dc2dc7513b4cc4e4524d72d411299b2219e1dc9c83509a24c4189b1122661926b82d9265d41847725435ca307d1174a4b52429883a8449ae49c2689b10ab08458989ae24c4b8350ea5d4b68710d72d50b1130ee0a4289610ea51c6489b1492149688d23c26ea497706a52c4b83709a44c678851295549993e04d90a22c51912244838b716a5b4ab013e899121c45a953524b99330ee0ea2d44fa622dd1f))
(k 8 25 0x2548b8bf0821c4b082ac672fe5c42387b2ee8f83b09255c9393712520451c8b88d019d575342fc51a160bc931862ac146a389c8fe4bc3d97727c214999294dc4845790b0af47c5fa4e5c8514c9a520b41d88b11907f2548108223e558a359412617ca99130e251c618672e42e4338372de3069399d13717c2e55510a4f88d0a315c488ea09342c4d83da3228c979061263b84089326e8385f92e10b25cab891076184418c323e28c558b90d60d64a8fa1025b8468b6a0e1f4308951261723d91716e2bc24d57049a0e44c2b91716e1f4ab89e1132e44904f4dc3b89105725ccf09b10b15c4095520e5848c8a30ee2e4d7))))))
(br 146
(br 136
(br 84
(k 6 19 0x23c8917b26c9988532a4c45942e5511925548f92f1536dc5453f11e4a45f4891650c49895a2c642c3c8c90b2484b8949322a283029b9512662da614d497d25e45cb92624fca995a2624790931a9688f8931245587f)
(br 98
(k 6 15 0xab1464cc1c8a29712f2c088c90a0854646d14d4dc235092da1ae5c84fd1912e568b294d085514a4951146424cc9a54a415c3383e9724648b88d17341c26d3708d25c58cad52c2c6558b926e5452d)
(k 8 30 0x6f254af2160a596e998970c656c4990b306448578ea5cc6184994619214552cc08d70b295128a11e648cf2bcc587711f5dc419631ae28cbea6ec18ab06719433c5f8d71462a2958c0af629690a162ca47c6188f07524c33d8317e35ca889e0cf58cb99531461a442d2925c1952f2622529f8428831862ac4db6e29612b4a452d1960424d7b08d5443a864aa64fcdb8890c694d184429516b4214c08cb0ca1f4b18ab1365e88c8d725d330bd22e4c49f937172614a89b71374844cc974b4ad0fe0ad06d60cce8991564985f8d60be3f9170ee15a4189b16e15a6b8948ad0ad204ce8369724a84a8bf16e184908ab1342fc2b4d715e13ec088b16e2ac4c8ca17e2b4604d71f44dc948ab25c2ae5690722e1dcb984b2c618c3f8bf10613c458b71ae16e3e849a6e09a4c89092e15a5599e0ab4249895126e0c2205191512e52d0652f4b5)))
(br 132
(k 8 22 0x2152d0650a51f433d530cf5142c2858ea14aa38528fe5e48109b1c45143aada1364b4d7025d4d29454c898a947c3a8d74a40c26797d2da5585585fa8a35cbc87523442c518831964785a96212e23cc885111a4b4a391f2921348c8af05a9062c49992b14654c5789b42c5b97a07d4a4a28a91022525e9261362bc5585581d8671522bc654a49387716e448a289308511f1f45e93911e17e6499d152948a686d2942dc890bd32c5145496d6349509533242c2a92736a55c4b85928e5c4aa88d242524c5)
(br 140
(k 8 31 0x41c6195b0ea164bb89b2b4469172422bc4c82b4610978a099630917604908a0a726786585612924c4f05795a4cc971452ee35c4d8af1324282bc5eccb14645c948da242254578cb2b4b38a28af25c0ea5692633d0b0d715e1947f0615240ad52cc69636045244a90a1d49089734a3e8634ad2425882345894b1b4b283ea92ce859c6b8a9aca85917057ada678b291a2dace8ab0cf4bc24c772922c4b516719625c308af282484a4965162a6864c25d532ce8593f10b4bc5c8a689095ac68a6aca12e2cea28b72aa56c9f94719e24cb1a664e455a5a1624cc909132240895143a9651968583e8af15a15a11e4d9121266ba5208954c65a4210b24d2d085aa64a49996222e5b97a1629385188314144c2d89328a52c998b2a1610b5f4282468b751cb91215345f4a2aa625660d731832562165c8ab4b432c5a8ad16e1724fc4da5a504b98a345c534214ad4a4c5)
(k 8 25 0x56851424ccf2b44b82b51f2aca4a82674968750cf5943f87d05692b2e2594b9b1a5b42e52d3145e9a70568d716d314aba8219e9689b2c649ca588917a30d3708d05594560c3a95a5cc504652ca5643e8bd10269d5f0b92d428c93a5e25e45c629bd35a2fcd38cf27211ac689b93929645cad14a58847c5e96512ecc8cf5344b433c2b4c6a3e18d2a4a509711f64cc511f36a6348999d29215a62af211e25c6b98618a95883856aaea5a825cc20d65272a98c1896a8a50424da52724ac55858d795b48995f2a65357d07b12d1266b85795a5ac2e51710617e3392719617e679832c627c296326abaa660cb182b09e2248f0b505f23c4f9462e658c20c6518c33a4997a11e19626c6517e5ccb18930fa4b85c8991061fc4d88f0fa25c2e4d730d0b))))
(br 150
(br 84
(k 7 35 0x4dc24c26ea2a664a45ba222c6ab833d65165624468bf29e4ecc29710ca1e4519512425649482d0b220c7512954c8b894810a498452b42c8a31868888d2a61f49d933554a08679334bc33d3912947ca38c495942c3f8b12c2524848a5)
(br 147
(k 6 35 0x1624ec9c8814a41b35252934e62cbe96111358cb589d2725c43088d2ee5945198322e0da2054f0b8b069d8aaaae226a08425a351cc525614d30662a3e1726186b97a17e27c4b8ab25e2c4ad2a2256858115295149b931)
(br 140
(br 98
(k 7 16 0x2dc56c97aa658460c95956514266382ad96e9d84984545c19d0b04f15b44c8b97e11713c2146d4a416e3095328a60c8b89151c2e4948932661723088515a114d70a310654c14a32c979064089335e4cc62d130c590220c6b5290592445184515a1c820c812924a4559331462b5450ab2928492e1a51965543392b0a65248993f08e28c1469d92ea68a9a5e47d21)
(k 8 22 0x9742c1c44ba521531725aab65f4b08ab16e16a4e54712917a5884ba8a12b25e858af14624cd711e32c4bc24c184cf1291d448b825d4589210da5689ca3e0ad4bcb2945089a52588a322253c54cbd22e25e859311614ac2ca25d2122e58c51a7612e4bca9a8e09b16e328a3126584ba88d1721e85c85aa169c894a3eb7842c9b1ae2fc3a88f14917a2e5290b5204588cb0910932bc3e89b0e21345c84993e2fc358d72b435c8ba421628990a0812b48f8134ad15e58449a162e442c5688fa9a32c49a5210a07525e4ba1647c5b97a15a5894a10a25e858ad1962f46b85e90925d33))
(br 94
(k 3 5 0x10a94926568b1)
(br 132
(k 8 26 0xcb08b27225c4287512224c41820d61194b986a49716e20c2904506435c5b15b42c25c55a8ac29470e203b8e24441791f17e2dc5b547088ada3095616c85ae225e54c2ad1123e4ac0e255aae2dace89faaa908428a093b4840e8612c21148992f1554cc8f86d16d51d910612ae10b4bc95a8aa481965592e42c9486725e242cb8bb93e14c4d92b2c24441dcb530e14925d6704ba2624d3906599eb98ab90a1b41c4899492225b844d2f35c624a314f51c9d)
(br 176
(k 1 0 0x0)
(br 82
(k 5 12 0x31645c859965c428d2f2b22145a4a493b0e212e858b12b247d5716a4c45b4b9)
(br 78
(k 7 18 0x12e216988ab8a085c99e26e9492b13c5891f05c89913d0b2762522e5111550b72e45890a2162149b88f16233cad93b12e9785c89925653ca988512e18aa08b5a3e25e2b50b0c54445944c872b685c91f4c426c988b106512e2e41e84b90a2da389132165691f13234a42172d2861)
(br 88
(k 5 17 0x25c490b24ac9b8990ca6297d14d54c5a9572ca56409b5ad291734bd550974c44c48f)
(k 8 22 0x3141552b4930cf6443c82b4cf565c11392342e55114d1f4135312164086112e15527226e4982e5371ae19eaa93f29a9499d1a95a44b8b48c3114ad0ad53c3f89c91a0411460da28cb94e411d890b92148b84293925e2b44e49f0ea2c8555295940e4970a31145d46132216f6443a89128ab498a16a42d316141392e44f14607ab98972ee58ca2955312594c8840ad26a43029c89713256433d312ca2b23e96a1324e4615c41725c4c515a99845cc50fa42c5f9131865544dc618ea28c4f86296e23c2b445c6594d2aa62a5216ec68d991723423d1f047a525642c99111a2044caca1290b529a5c99e42c2b4d70d4972468790fe5245b8a6932149534298cb1261fc5f90b25e2343b9570978b24a56505735c64d1715a6285c9532bc85028d2907762c6594d2ae0725a8ab1857343c84ca2e15610ab488159419545099234124ad2e26288f2b24b85a8974c521))))))))))
(br 91
(k 6 22 0x1114a414a41a32a99272c625c1348508355c9ba9a12115c63036a425194714d4bca48a6921112254a0890a6e25c9588524e47c9d09d2da9988892b5f45c4b68d20a31414ac8f92114a4ea1212f44517)
(br 136
(k 7 18 0x9d1395344489091f2e45b5492aa2e68c84e922156ab85a9ae2922d2b691930655c3094619e2d45d10b121274970ab13e5f91706b90227c419910448dac29372da1129095a2a6216518b517e4ccab9374bc2fc555210974ec9b9331222ca4ccaaa5e17e8b8ad1892242e4d70ad12225d1912114d2fc8496d60c8d)
(k 8 25 0x24d0b09f2762561dd7717351c59d2718525d4d049906568b98c611a42d3316728c5accb0c6a728b851d3b2ca644ad92913932c6653312ebe842c53146a482da0e0ad4a499ac60cf5b42ac7731a0ac54d0713758c5047f05552c9384da165cc224970cf0972ac838a50ee2e81960c94a49c9f95526e5244b84d96a6b84998d1932ac4b9632fc25c5596320e16a5f8c60552e425cab28c28c939732c654cb295529225c839794a433c33c5513e083154850d74ec27d27085204b982948325c9d09c94a2d51704ec51a32ad8a6912065464b199654485865a2e112c28aaa5208967448af22324a57325619d224aaaae126126148835b42824491f0914ed372b52105694615a4b8bf26e5352f1210959564694b1464a44a89d94113628ca386112a42c9d14135c13a908832c24e48c92e0c620c948cb14641d2f03292e6743689508d1849482b29509))))))))
(k 1 0 0x0)))))))))))))⟩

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

theorem result : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1.H2 := by
  intro c p hlo hhi hc hr hb hs h3 h16
  have h1 : 110 ≤ p := hlo
  have h2 : p ≤ 110 := hhi
  have hp : p = 109 + 1 := by omega
  subst hp
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl
  · exact one_case (by decide) closedAll.1 (fact_or (redAt hr) (redAt (p := 108) (hq (109, 0) (by decide)))) (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (blueAt hb) (blueAt (p := 117) (hq (118, 1) (by decide)))) (blueAt (p := 115) (hq (116, 1) (by decide)))) (blueAt (p := 111) (hq (112, 1) (by decide)))) (blueAt (p := 129) (hq (130, 1) (by decide)))) (blueAt (p := 105) (hq (106, 1) (by decide)))) (blueAt (p := 99) (hq (100, 1) (by decide)))) (blueAt (p := 93) (hq (94, 1) (by decide)))) (blueAt (p := 114) (hq (115, 1) (by decide)))) (blueAt (p := 118) (hq (119, 1) (by decide)))) hs h3 h16
  · exact one_case (by decide) closedAll.2.1 (fact_or (redAt hr) (redAt (p := 102) (hq (103, 0) (by decide)))) (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (blueAt hb) (blueAt (p := 117) (hq (118, 1) (by decide)))) (blueAt (p := 115) (hq (116, 1) (by decide)))) (blueAt (p := 111) (hq (112, 1) (by decide)))) (blueAt (p := 129) (hq (130, 1) (by decide)))) (blueAt (p := 105) (hq (106, 1) (by decide)))) (blueAt (p := 99) (hq (100, 1) (by decide)))) (blueAt (p := 93) (hq (94, 1) (by decide)))) (blueAt (p := 114) (hq (115, 1) (by decide)))) (blueAt (p := 108) (hq (109, 1) (by decide)))) hs h3 h16
  · exact one_case (by decide) closedAll.2.2 (fact_or (fact_or (redAt hr) (redAt (p := 96) (hq (97, 0) (by decide)))) (redAt (p := 135) (hq (136, 0) (by decide)))) (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (blueAt hb) (blueAt (p := 117) (hq (118, 1) (by decide)))) (blueAt (p := 115) (hq (116, 1) (by decide)))) (blueAt (p := 111) (hq (112, 1) (by decide)))) (blueAt (p := 129) (hq (130, 1) (by decide)))) (blueAt (p := 105) (hq (106, 1) (by decide)))) (blueAt (p := 99) (hq (100, 1) (by decide)))) (blueAt (p := 93) (hq (94, 1) (by decide)))) (blueAt (p := 114) (hq (115, 1) (by decide)))) (blueAt (p := 108) (hq (109, 1) (by decide)))) (blueAt (p := 102) (hq (103, 1) (by decide)))) hs h3 h16

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1.H2 :=
  OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H2.result
