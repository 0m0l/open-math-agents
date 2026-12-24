import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Branching certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R2.H4.R1.H4.R1.H3.R1.H3.R1.H3.R1.H2`: the innermost unequal reflection pair
is p = 110, the pairs inside p are folded, and the colouring extends one of 5 cube of fixed cells(s).

The lane-parallel unit propagation checker on `Nat` bitmasks (`step`, `advance`, `splitLanes`,
`reject3`) and its soundness proof are adapted from the merged `Green14.W_3_15` certificates by
Michael Siebert, from 218 cells and 15 blue terms to 238 cells and 16 blue terms.
The reflection step (`foldM`) reverses every lane.
-/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2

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
    ClosedState 110 238 ((Nat.lor (Nat.shiftLeft 1 109) (Nat.shiftLeft 1 111)), (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.shiftLeft 1 128) (Nat.shiftLeft 1 117)) (Nat.shiftLeft 1 115)) (Nat.shiftLeft 1 116)) (Nat.shiftLeft 1 104)) (Nat.shiftLeft 1 101)) (Nat.shiftLeft 1 98))) ∧
    ClosedState 110 238 ((Nat.lor (Nat.lor (Nat.shiftLeft 1 109) (Nat.shiftLeft 1 129)) (Nat.shiftLeft 1 131)), (Nat.lor (Nat.lor (Nat.lor (Nat.shiftLeft 1 128) (Nat.shiftLeft 1 117)) (Nat.shiftLeft 1 115)) (Nat.shiftLeft 1 111))) ∧
    ClosedState 110 238 ((Nat.lor (Nat.lor (Nat.shiftLeft 1 109) (Nat.shiftLeft 1 129)) (Nat.shiftLeft 1 116)), (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.shiftLeft 1 128) (Nat.shiftLeft 1 117)) (Nat.shiftLeft 1 115)) (Nat.shiftLeft 1 111)) (Nat.shiftLeft 1 131))) ∧
    ClosedState 110 238 ((Nat.lor (Nat.lor (Nat.shiftLeft 1 109) (Nat.shiftLeft 1 129)) (Nat.shiftLeft 1 95)), (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.shiftLeft 1 128) (Nat.shiftLeft 1 117)) (Nat.shiftLeft 1 115)) (Nat.shiftLeft 1 111)) (Nat.shiftLeft 1 131)) (Nat.shiftLeft 1 116))) ∧
    ClosedState 110 238 ((Nat.lor (Nat.lor (Nat.shiftLeft 1 109) (Nat.shiftLeft 1 129)) (Nat.shiftLeft 1 114)), (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.shiftLeft 1 128) (Nat.shiftLeft 1 117)) (Nat.shiftLeft 1 115)) (Nat.shiftLeft 1 111)) (Nat.shiftLeft 1 131)) (Nat.shiftLeft 1 116)) (Nat.shiftLeft 1 95))) :=
⟨(br 131
(br 86
(br 112
(br 103
(k 8 28 0x544818348430de66ca798d2aa4d426a8196216c418b308f23443823c41a06a98244419666ca46166a285a93b282364a28a54a454d0f1295944a4930d924226cb289f1264a4648a711a43ca0a1a12924c4dd5728e698478d942c1125c53124250ca08591513249a8818b520a9c84e9522a68582ca525149b84e9551125456547434c4dd51282041992a8a4256485864a462540aa9099a2428689a93a5144a46c9624286c89d95919c9b90d15616a9485992616a24c5528248423c5a86d1524e55716213b61c9489b28a2ac908932145644d53723a5c4989391372d48690b2526989b8418cd31e21d531665cc8581b24294e2cc47a46085564311291874dc9309319c2154b54525)
(br 100
(k 8 26 0x27c5bc9d2824ec29d270d329443cb5152225292964fc2c6b28a127e34cb88692de54c29d0d09d504a5a7a2822769eaa2246828948aa86d2751d0498a740c5095524e52c9aa722521124ecb896d14a4e49fa7a95840c36981112948cd15290895ae61214dc8681f4932c620461d8b24620c4395114214644a525cd25043a3a23c8792326e434ac9210e62424d8932a62fc2ad2555c16a498a915b27423a4856528c43525125136a98670b51464f85dc935cc5f88694e8584a48694e1bc698810a923c338bf0931b4a98ab1125e892843d6d2de112ae8b6a16949692464149384a459322908adaaa2749a90a0871369287311a54c4a49f15167456d790215414dcb78d22b6aa89d20649cb88a084ea529e88592b0ca86828d2521a91821c852fcd9)
(br 78
(k 2 3 0x2848790d)
(br 102
(k 7 20 0x751b28588f2769c89ead210a9084f4b14d41629c9692fa4d4aaa8e43c27a9ba4e0d2364208712f22849395324a42d0d0a10b326e20c4c89b11e54c959b24ec818ab4c442d0523a1425485dc8596521e23c4d9b254c9d89ba4a2769a9211250b2428a3a0a2ad5905393f1164acd916223c509050de2644acd322459481)
(br 90
(k 5 17 0x2521314a4c58392ee2528e9264144690b34c4389f1322a49d8ab)
(br 94
(k 8 29 0x564a095d51d232ca52c9594f2761d49a90f126474938204a9041912a096f146858b10671ca4c49fa6e0a74352110d54c434d3098a3a23a9b90d24249d6916628e23a48c8792b24e24486921224ab1532ce1d4d595933a10b5b56526a082ae8cea6240c08249a7628a8e85b51d5a44c50f131216a78929620ca5a4488520b197e19c498b34945499d2d21d44894f2f2448a18c09262c4194a90aa244a11654845a450d212c686842d3149d2913f24a01953f2465dca595b494b3a8253c4489487aa298512b6941955514154c12c224a712525c51a621234c56f1235c4469691295645dd0f12549c28c214a72168689f8671314344ba6e25248c494972ccd9)
(k 8 34 0x494494ab3220a4d596f004a58b022a4859421d529085554988858975b44a450b3a0e6126948761472250d0a13165444495b21ab9893842a8612c2256315248ca712a17724aa39212724accf94b2864fc9e8990bea8e439452c6126938a955c14721c5388591668c3892948c5542d0de2c4428a287356cb396d06312e19c1b44a95d28a45831a1661c54a4a21a4c846ae624c598a293112a1c432a8628aa58b1a4e2824a4a19731669f89495343c29d2b3640dc438399b242c0c49316634c8f2fc4093716f1dc8193b)))))))
(br 108
(br 102
(br 100
(k 8 32 0x1292160f81364b8a2219490510d248c4b9392de5644c8892165744189288a5d4731191b45484b84ba7e388508ca0aa8aa1d44491558d0d09f11218c348751525644c8831848b810d0b24651c2850d0c25249d83aa520e64f8528752b24a53728c22e9b8a898e43443571136188246638712265b4a4aa21948a91725249c67052aa23c8918869254a48c86522a45c4d90e2a2538638a52aa54d1d0971044a49d91e2a21b49392323a2e28c85530a1141b485045494b1)
(k 8 24 0x8e810d46469112a889515252448d312aa04483085294664989852ba1b414a988f25e44494b27a262ac8a9122554970751552324186203ca522a44b97723223cac8951229895b0d2154c3a1e24643d6508ea1e21e4b969191594aa88227643c1a452a462a648894ae25dc4a56509142c8b93212321a5149fa6210f22a5249f9254c48c8a54a4c4898aa645c859650d23081b42c9132e220c4495106252ca494a508918751c408f1d44ed5524e2449ea3211523d0f22e2145292527206f43d85216116294488a70fa2152308eaaa214928755444a44289129623cbc97d07a1e4b69512aab284888a0daac8b8a8a2e221ecc91d2622aa8c8a313910c15d3f29627e10ab899922a2163b95321e28c2198e2e2a88cca8a252478aa8670f24fcbe96d2564549891d21e23d8525cb1))
(br 137
(br 99
(k 8 25 0x8aa320ea2c9592c43285b30225c418468b132425a4948e9924d9490de0b11f48a9322b2448a48b11922088ea7219221646a822e21f44c8c21322c4a0a6208f6442764b5712ba49c36a3221e3a8890b11045c4990892fc2350b08d0d42c43c88323a6144b89b097114c908ea8245c4c82c6a09752343191e604a2a92162389231591922c47d0478752c423d4127221443c950c933c23c772921c45d89b1645bc9d896a1633c4189b4c47316f23250c9c92d35a5745483522e5245946524a20c154c92ea2ca3e807d2165248b89b5c4311548d02c962a28988ea50829d410514b48a92721e1715049ba3a48c1648e9170961443a86d12a1e4458a192e59c879620cf1652513b23a4d8a49711f422c474a719e42d310a8a4616c1993128a216478971364dca113124a5248b97323a4dc2786707616cbb2940f250c970aa0c45d96709743cbd)
(br 155
(k 7 21 0x644644991921665287d1361762c9a914152493848a324b48a8648a09768e87508a992514c59230fa754c28419762fc6115112a5547111727a694a29550bb11a9d87513654ca10bb2322321d4bf15517eb78b695533c918aa8a50b226c458732064645654522a28247a7a25a45c952c42fca991d4c45041893b07923c9c848a2e14a9f8490ca6042448b25a48cbd)
(k 8 27 0x1ac4994111e034a3aa98a992618c1554748d0c24c5452be45c0e68b923282214be84a922246a992514511448c6d2165884787d2d24f4969272fa48c991533b4bf0bf1da5f4389512b21e45894e29423ccf13609e99e4ec7317687824aa296223a81892ab61d418ca929214151499073254544ed19e12e5389b2742743983521e1acb393109d2644b8a70932cc0a921c1898d2fc4891e1326785d94a26c831171761d44b89d0fa2a49289114a52448cb31533b44d94213a2a25244ac8e9360f28589717e48d531495f424a4d92322e508a08da1c4614368451265885050b22e48c96ae213a548a73244c45d85889395d504988b312e1f45389b19ea28c91832ba1c4509c135a49cad8452be1b48b89515213c8a9231d476a3208521c4c479153244588c921e262918bb0c21c4bd)))
(br 142
(br 88
(k 7 17 0x1f45f8690c925c818bc8bd5949184553143c1648d1da3328c85ea8a2aa4649484917a428368ea16d1f452a4a0a22f22d2928f24e49689b11532443c850cf5547682ca8a2358506d17a2948a83e97e1d4be9451035fc248b98e618e919531151c44649b05f0c571)
(br 72
(k 6 26 0x1370ca29c9397e544958972da3b42f48f26218c2fc692764a4a78b314633c5281ccbf2ec17e4695110a2945ea4608f08f2ed450a321c4dca714533c5987908d194769294644e89b)
(k 8 26 0x10321c9681ad2514e4ec9d0da0dab6992209452323b44f8494c92fa5bcba96528a10e76aa25c41a44791a03e8caa4a5d45128a5c55115228a3496d14e638959191d4324324b7a061cc27e28975544769852f24b4349450c748c5048d1065c4a5125145524b88a918e1f4bb0cf2822ecb3149092a322caa18b325a1952930a5544e9151c4192b692d14128a5bc8725650c598a2aaa1449c864a92464bd02ea6494a2348a8735042c65cc9594b12e22c9f94a494c29655245051925a48ca28b31761f46105f8a193a2949490e4eca78948fa48c1a47314627c67891848c8311e818bf31c14e639a313a43d2d10f26c59820d0f24a5d867955465311431251a431c91a6214ac2864b221cc0da34936192a488d2322625d9652aa514388ed1662fd37)))
(br 147
(k 8 28 0x7925227227227ca110a454109411150b42289d91a2e2ac8418822b69289d8d26489126c18e9d95309b4341d52930a4544a9450c929c4e8932644a5310a12ec2649497e176918948bf1065984ed192461265f8bb1665e8ed05943897e9495524a2548c87519e26c518554bf2464942456527e43ca097a27c4645d8ae0692fc730bd2342469690d122a285ea760e60e2949920930ae649420ae768a0898a5256c4f8951da33c9d21c1e42349124a2144a8bd1261bc6484993a2ec638bf2c410a21c23443946252498110d256c9e9921cc3e826d37284324831661625050f0a1292c29791412f24e5530a12444dca0a4a25aa2850a623b416246953176176508c948ca5)
(br 133
(k 6 17 0x25c4a44a4a29061cc9113131c4f89899e2623e8639551e425577048a62a78282928b1292a290d146554b88752ca21c5f94226c468c9)
(k 8 32 0x29414a6392e21e0a949408292a925748792b1992c42c54332443c7d0c955432458a3225625c7114914a465510324529590b657cc2a2a9495125652caaae210f1e531092ace5c4a988f2f53b04b88f2f4911530c921e9490e19e4189c8a52822445e91a09b0b123c4682952540c26c8728628c43d470c9464324a90ae152499712622453b2841422f53b51449459ca52622f4439432525148c9712929683169d98e4f44950310e24c25a638c928c33c5197a25a948771068b8ed0a501d5192a64ac928f225d3b1da2848b9660ac9652fa604ae95717a2a29d85b0ca638a1a822440f2504a998e58cbba622ba5c4a128e28a6788709727c1e4b30bd20c19c929925291913a91817948d3d2da4a4928b326205f504b888d29243c7692b0331264dc95a5250c52c831452cca12942948722a23c8c9762521a4a497117a5642a8952fc1d50d))))))
(br 100
(br 102
(br 144
(k 8 21 0x40c948aa81f5294ac8e9350cf4948c867a92a893915551c48ca8a7a2a220a9b93d26a8a881891891aaa51c33d492564655127a4d5430294abada2b2a194b26aa893d28e4647508e8aa2063393d0624d49194e14333c4d9031622925383b92e132558a334c09f55cc70ca10c948d342c42c22e589432964aca393d0aba6eaf9532925944789910e2ac82aa24a4a1014aaa2aa8597110e28c224ce8b12aa51c225532261d5651555cc5592523229c49d154fc53c91869a5249d0d)
(br 172
(k 6 17 0x50c939630b12e21a44a48928e2a22da7626a859553022769e840a1a35abc93f0454cf205490589712922b6292b393b495290a2614bc89390f2461a42c8312169e9811125543890a1624a42491d2de4dcd695d15243519)
(br 148
(k 8 22 0x33c42c2149f5442d840b162165088588314654c69a9e216ad85bca1081544545490a10842055b59428456d0b13e5243395160450d190a4aa25584788226e55c8c9174542e251c224919376049f26a28c9f89b40c19e409491525c48c93d24a0d650a7613e61850a4e23243cbc9372d24951d09d88504540c548ab204bc93d2323a84dc7704630c558a33321b4528ad92e0524288f2722842729da6a26e4957914f10f0facc9392e29e82b633842a86b28be179214d89511514944d199464b117112e224ae86d07d5245488721a23ca7)
(k 8 24 0xb19514e52533ca18a4a6e2245547521e1029582569d9172c659d510ca204a790f151494611252145252713b13b4ac42b0219e9180694546793b17d2148195510e19e38aa21054926e8e85553b1445249a86122a2243a9234f418ea8a16055224a101110227c9e92723a45c1386913610454ca111d2249b8ab2c417734c2186722a9c85b2ca40c918b8a4e868224c713b48c5c4b10c7474544a4a6e272b78850b890a5081a57118e214ae8a92de2853d12343519))))
(br 97
(br 133
(k 8 23 0x13939139544a79271626448e8a114914923c829c92ce504564b192156c56d791636cc27e50d5b4d44ad470aca422829ca461621e8919595c44854f23ab78a0a4a4f44d49294f25628456475246292ae9270a31c41e97512b34c4b5214340d4a5aad93a55cbe92161c43482828a5626419c4e44706661d1708f44c4e5231231469085b1232e657c3883f09a5644285b1d41d48291526a48c908abab23b831a4e2c64d91d31c17c5b4c592626c19c9684988f1363594f50c5b4b113d45c5250d0aca0a58d7f0854ac57d250851629182049320c29249923076125270ea2740e611ca12b234c8a896ada292408479621491bd5716d4e4a88afa462e24e50d0552b2a18a19672ae5254124a142958b194945c57d4f56c41450d2d47529)
(br 88
(k 8 24 0x25213a2153d08549424c428fa2da3691314f1c41aca186728e1f44e91734c2747505f20454c63aaa2523c84791a0ea0ce6386d0e2234204d317e1e53904994290847863af20a4908590e210c508428e640c368ee08104723c9d0e217c3b9360a891e919472a64543184721e1bc468a105708548c878c711a2f9271360e24089a9851348e8508852529285b44287523a4793a0b2285210a140ca312112923a96840a7640c5f89308534c2344794226d19)
(br 140
(k 6 20 0x2ca4088324e43421421438ae25e4a18872ba4340fa3096a1172d47704316a34cae88754450c2f88f21a518339522829e89294249a5244c918c7)
(br 138
(k 7 21 0x14308711d23c282478d2a761449d1874ac938815246058b20605f2ca43d41256bc83489a9290da504934e44a4b191324eb882769a8c249d3d09d15114446a4a0d615c4089910663831d1d5541515b5290da154529a90d25749397926a4f4750829262ca948c72564f49293520649c50c47a3a908c084984ea6aa092125640d0d)
(k 8 28 0x5256f1592a65055b27210e05521c8e96d10c2b8670c261c204a317e0764f8b691e1421a8830da2926045112518524a50c4193554450b22142145790b6aae206bc8a122e20c6055b0a8ab69286d0a3a4ac588e87d3169082c9510a15254324c484c88c0a9224ea08a15c429453d2104193a494a14f42ca498810b1942928328ca93aa09210a4b025653514a2084e4a78ae0f41546b20610f5e47309a8aa508508ca0d6248218fa38a52246aa83062d52d15b5245298726a0c749d6514f16c1e92521e48c959034a424d174343029a88724a1b4918c08ca4e45447514121469)))))
(br 137
(br 99
(k 8 28 0x2043192104482491a1e46929423cb109a2f44dc478318fa5548c84b27a4545a8538da15c770cf2822c4408790661d48c90a0790da494a52aa8189d0a70fa40c9710b06d33c2b8bf13a2c48184b2c61d82d49094e2184b8de0fa5095b0b5276464a79030c64dc6790f0ce2144e8811623581accf2aa284589392824542842891e0cc1d89913b4649f03a9710e24687d0678ee5249f8550f245c388570ea5283f0570fa524469420ee4c84b8772240c42712d0ee8c8468671128a8811912921bc5091914119c8793f1121ac850588cf504c293527219ea484d0da26ab38570ea46459c890b12843883b88615425c79075214408d20e21851024b53b2349f0bd99e1dd0308f0fa1620d97e3983588e9231f45e88922a11d1f50522e504509061554f4ab84853d1f41e8aaae2274ad8d29172a255c9d93d50c8190f0a491920c478752064ecab86b59c29c289532822944688f0d650c971a722e8581d50b2849b)
(br 155
(k 7 23 0x2420931cc3a89e87333c8f0ae14123c9d0a099e2742892152433c7d0a899e3881f58b2044b49a92b27e49cab9910821c49191d22a4e4c59412425382148f1a626c4847d13a588ab9491195454315126a61424c3987108f33d4908526a26c67a421e43289cb6627a3e94a3168183a90532227c4285514a4848c8832865084d90313d22e48d211022c44f89714227555)
(k 8 25 0xa11620cf34a55c9b524505390da21c5f813a4ad815241e8a5096a9267850ad219e588cea3a5644749e852a72194829555b438ade2164ac5f93d16248c5484e2a28189c854a5ab8840c3493620c8e92311e34c8105fa1614a6789726a908a193e20a8c8548275514f426c810e24ec5890b29c2723492136656cbb9032e25ac5c5592324f457cb393f4d5150858a70bf13a589191a633c40ade27c8b93b24a5058b04d9023024742954124c50d390812a421e4e87d1041f5712460c226c970812242a29a91d20648c449552e22a48597e09f1362a4931c424c4da4210b484275511d420438887a825549392308f4e448d7108f2a41cd2114929411e438a550c56c548332e2484428b3a1e4d99e0379362950b10e25c4f88928433c4983a97e1f44e49b2c553)))
(br 142
(br 77
(k 8 26 0x13a14a2de3484fc4ea2aa0a922a22883e8e22923b8498224b44ec51c96882a9231c94a861f4b187729653854d4942c2ac31ca70fa3068585582262cc88a4a529085052927642d25058cae97d525411475a4c58a0ace16755ca98510fa2828ba4a2ce8785b543484a794b40c093a8255a2a14440d2125a1dc85aaa1520e2428871561523e8c718742cb388f10b0e621ca3853956545551371522ac3c92510e31c3103e95124cbc92514442cc39032742704380f902948310a2575191570558c2a08968ac95d2d253ca8a92595210e61f4928a18c8a820c2a894f54c5056308512561d0b1512ca4b44e9632a6aa82152162c104a4a7618108f2ac8593b52451061069484770591c42749b9ad2ce2a49c8690fa4ec2088f24a5e5b305bd872f24d4b295108262c398a8aa64ec79031146aa97518558c09c29d514b4234908690fa69834952ce8e490e2a28c99e14a1a4555350594844949aa06464b1)
(br 82
(k 8 23 0x1a54331c388d30da538c64a42245048505f4851a45e88d50c4b93b28c25d6709219405728c27494164ce8e62423e83b93e0fa418870428731a66789598e29c4383e92e55896848d0b0a1a92678d20c2088b106910a929290852ac214d312e2423688306129c5444923c2ac23ccf13e2c423c33ca88d2194559150ab4a4a304790a4a4368652424e4399a61564b8698fa49863894a864844384395651c21c650ab24c5e4730ab20c33c538971261247114149425231d491f431c9c9292c503)
(k 8 21 0x3282069091229c2a4812ceb68712aa11e4642a96224241862d29162c28a8a6a044aae94a920922ac1185189722424c5708e1643988a8d60b640ca729e2a22d42d454902555190b522ab384a51923c871652aa29c368890855b44a48a94108755503366102c388f151184c28b126e4e8272a19672a64ad47054d15115274870c20e21c8735245897d18e4dc415191a414e49cab0a21cc4e843b1661cbe8c72324dcb288aa522c430af212123c818a493a12659d2936624654d8706131c52422956242c58a88714e4c2843a320388fa645515545893733c03e92e28d511030ee4e94717a29c4993b18e0e6479794a4aa8691792ca2ac5046933c58a4a2422925bc679790e2274589251a50b)))
(br 147
(br 82
(k 7 22 0x14644833c630ce27c3b82c9263092b1671cc4183989b10621c124931122ac7105956c1264dd414f4868750948f2164c898b2824d4919572ea20a4a56d1261cc2492527a4fd2108310e26c3b87527e24c8592d1f431ca1094a8659c9087d14219c126ad8e627c5f89b2c41e4a7)
(k 8 23 0x13906054154d152f25f4908a726a1f4869230571630ae2644199e10a498bf0ea29c156a0af210a3e820457434504414a413e949414b45044f9521155045393a2921462143aa321149c92d0fa030a52a096a0d2928a191a434aa81562e2c9a869d8272561d45c525041554bc8710811f486aca25654d351352825952109f2424649c84faaa494bc89d41416459c3d316274868b88831a49c9212aa25a4358742c9b0c0867a0aa19292aa114468aaa16136bc8858a318e1a50d1292929a842c9306733c7d1052241142b9052724e894a46ad8a490d24a1f49b8c72862fc5591905e27c2745724622421a4d81dc4393526c9d26e13a638572864ec918bf15646444ab6508484439414a43491512d434126908e60e2638aaa6e12910a4d85728419c8903390e55c558c726e4b4cf0a08d261c3e85713e0da4d4ab2753d13d28242c6784095928cb1))
(k 8 21 0x14122e2da3093529243c928494cf59c50c970ea11e4b49304393d5245cd350cf27aa098b256494495671460ca3ca2a12654c7d043a92a38478a08a491e2643c9511291f443851926678a709ea524e4a4a861d571019e9e9251a44291e27c3685192e51c818a727211ea18479261263e894a6a5884f98b34a21cab94b1194e43493d1714d4aa89a88143c26e8c8714b44b49d11516950d2b09d25a4e51709f15554d2502732631c3c89714622a55c9ea8619e54853ab229433c4111959c62d0f25a26e4f51725611e554549432565244f51722a4ea8210224a8a91904d0a31c1274774a4528a091a1f4645390958ee43ca595525a0fa81b0a24a498aaa6a589360d213514a4d96248c294310949190fa588aa224a1))))))
(br 118
(k 7 34 0x24a524ae95526a5bca108229c4b8bb0ce154bb96d2c65645f89d1564dca291d05e822ca11474ec518c193e24cac94f0b49424e93f30c18440a3a1865d84092223d2926e548588339525984943c93d0ca2344787730caa94917e2324f4b29492aa93a722462cc730bf252a884e91926c2f44088f0e62cc4e91216226c991372d4898a5)
(br 78
(k 1 0 0x0)
(br 90
(k 7 29 0x1e4488264cf4c44c4a722a1c454ca12aa1429e881a6a0d6858e503a99aa88668892ee2845d8a72462048e8ee214969651262342929493d2ee19c698c722a2fc5d8cf18645c9a8932622ac2296d093464429030ea44c8e92d11a90941)
(br 93
(k 8 29 0x4a48c942434106285192448a8988c225420c651191d430c630638931226186924e1a6898952c44281d4a11292c4710949a64650f0928950ea2144892130c8a86196240849a3a0910aa2544c8570ca4843890d22a28a899054642096f0a11a48e8678a121a9b91a2241d44d43390f08e0c317c508930ea45a522344a4c707528c31c0ce4192721e948810b24ec9886b23a3488ca261069b88911e548a710d0c69521644293b1169485488130c8989121cbd17e08c8da4593511a3944292d1425587d0b121a2acac9290c62345f8a714619c4394a0a14c473)
(br 114
(k 4 11 0xb149c4d4b32a25bc4790d28a25c54931)
(br 83
(k 8 32 0x1e5031290ea48c9c98526e4d4929310ab26a0f43b8a311281a760ee2acd313b206b28949350a44655506d2aa224850389595a4bc88934a2528a939262464aa814a3a49485a422a44394920a0f22d8bd1210cd414830559692c43b93608312a5549c8c728a5bcad83927a42c3189112e668ca4342466680da6696227caa8774641f4918952aa4d50310e24c2d8832422a448810ea48a9335051031121a4d309143425266aca4b42f50b282194990852944688c8892fc2a481)
(br 94
(br 82
(k 3 6 0x5f92915651c638c3)
(br 97
(k 8 33 0x8c8bf0de2643b8b303124cbc9812c5450da244248793565bcc184ca1616f2164ec82885916989ab3062cc23c9310e1c441a72023d472c49fa8a1e49392d29e644c09052e2ad85145f2262644897d24a20c3887959430863aa619450c518494a30aa5fc2486d0ee5bcb68d309d9471423c8508924b48b0ce24c1e48512d2824c48a86350cb115f0ce5b44292d42c8283c8a10ca5f8478589424148a8851ac31c829351024c85b48b18408791e40ca99392ae204698f25885b0ca4145f8430da1841dc930ec1b48593126a4943a8e214f4644c44d24424c4896614f2848710694850945272a484ca1a08f45423c4588d23a5b45f8871065248689142c215290852048ca4212506b21ea797b2460ae3a8814a45191908e31ca9)
(k 8 29 0x1462a5210224b6a529888d2aa4ec8b905272146859491372a4ad8a39024349112d1d408121c4686526e31d271312c4cf0a9028e5fc45514a7a5233c2c5652ba20a2481511a2045b43510a434910ca1224a9a5127654156a3aaa1d48b92546428a24489092a520c4a289133c309350ea08d0f24e4a326a33c858952c415cd31292cc34c8102488551c4ec9524e4e49a9652ac328c74740479624899e54c3486510622c4b8bf14219e548c744c1261272ac9ba7651d1925645ca990b26a2b28e9992d2171244348a326294898b0a5e4a492518e43515)))
(br 88
(br 140
(k 6 18 0x2e248cd680d294a2a5f4aa88a9034dc5082909a21489a762e255494a2e0eaa28a29374745b48a84749cae25646d28a9289295919956c989a138233c9e92311e5449c97311445d21)
(br 170
(k 5 19 0x2425e4448aa094429172849d8448ab28e48d651214e4ca9150ea26a1e47723a56487945)
(k 8 29 0x34c8b834d2148c8593b123514ca8a2a1e454c295102885c4d35149fa522521489f94511e18c8b91325c63479094ae2a389499542c1f53b0c099119e49c599456b4c2a6e928b29810992ae6044889721651c47943484378a7a1e1e448d3b129544b9892a062529c91328a9a828a3a10324617c495454a45a50f27234c6c4792a255819e51c85a4a50c1ad5b2ca94828855d3d1dcce9a90beb482c8511a650c559792423484dd254e41e9730e2615591170d34f54b02464c956132b993b0ea9a9692160b42299d226474529150cda525e43a92127a5c48e83893244c528cf40c2649ba8a07940c858b4af29282069b871147544b4a6a44c8587a206204891254e4aca62092a466645295f2ca0ab40c42a6e5c42f84d4a44a52129642c9c8cc9452964c4975b422a5a440d1d4c44491727648c8795b24a5b45a56510a565a504a444d034d44b96d276988890ea43c4d494a8a55c4a46910a2daac890aca4e57d)))
(k 6 22 0x818678891515642294922e5dc828412a64c84488320430c710cf24440d3518155c2a52121659449411922490a0a264b28554a44d53d129194559422144a4a5))))))))))))
(br 95
(br 112
(br 108
(k 7 26 0x5495314550c21c18c22d471225387506d15c284971272a4a0886aa624a6489ea729188692621a5983a9394144944f4a297f2ee22ca384290e4e43186f0d22341d8a38be11a3884aa625552312649c4d8e60fa1224e49510a5890f15327e21cb189725612a318931665bc8490d23c4fc958b192313650c851261e44589702b942a38879624e4214910a15142c45497a28e43d310932cd29)
(br 133
(k 8 29 0x14525613610ea188b0a656c4b8b194a9490513224a6484ac929429c84494347414a9494e2a650d2124e11a256699434f41425e86312e2344c93d053294710a29612f5230a107549449cc924c2844796227a1a6a491d2ca2f4b51295b4085194a90ea63c2b8991623245a96527a1c555024d45162ce8a52525245093916a17a8e8494c428450d4912634c919552623e8ce84792524ea492a2de0548ca29c4897a4acac939132112a482f942594a8a8ab9851ca114a24e6494924217aaa829cbd2aa4a4a888518c18d2b12b10c14a21d2b34d0d)
(k 8 29 0x3884992a4949e88f24e5885b12316328e1b4b48851164fc73156264548892ca256a08911921568789310f5dc4f5090a749c3290528424610c49942a28a392b10a22c90a1a145063435231424fc50d3519224487843a5614c6995311e5e82f51d24e58d4904892314e4d4a18871560cc3681aa82508930851412954714911451c690489265a8224a519c294a28ea0da43c2c8912425b5390a49633020c48496d2143c92314e244c90b510a50c5995224a24c98a3a28e10a958591224c48e96223a2822c68ea4a10a6492721a1424349112559434ca98a92ce878319231a62ac5a8854ac28eb1923316484b495929a4d4a196d24e4c4b12f529)))
(br 118
(k 8 24 0x9591322e5891d2460ea8c88c9452464756525a2264389aae6262224bd0d55044c4a50a98bd4c42d84d27a9c88ca4a22e4d49387930a5b4b2885272328514a12624d46189b2722ec9e95124a1f48e9530e2a48424bd2a447537098a122126185b2a61f4459272722ec8e89b4a42c44ad2322e212a38b321e09643ca109b1d44c484a524e443c8988321c1aa58a3a10e5e84c976226474a909893a2628e9234dcd902a92b1291f4a29b25b42566ca621a44c4790ce20ca38af9765649c88b8b34248e8ab1862947306aa3221e8989527254c618a513a194b5)
(br 108
(br 142
(k 8 26 0x2f41d40a25049c92230cbd33a4553103e92926e9895202cc714c4328970be504438a72f49309d26c244852a20fa648649760fab88918b889b9711cc4545d25a0e63a8351f49c8bd2c44e417a4a49d21624c9c84e55323d3109b5040ca54afa2142c442941296c885e91229c26c19c870eaa285898e1369b8730b12ec1f43f9312ba2f450529296598618a71626481f4a39391c5650b15452512926e2cc31c8912223cb49311921cc6a95103a8931f4ba89b12e23c26ec891312e1cc939233541f52528a18e5486197a58a321620e64789b14e1942a4c72a62748d)
(br 132
(k 8 26 0x5452928a1044498127e4b42453d23209e992538c24942883881b47d494aa8952da5e44f547232246a688f2c43244944c88511624456d0f2464b4a28314a42a8870b22344a89494523249c9693f53418694afa5081944c94e26c9f87128a255710890ca164a68c912259c4793f0a22645897a52450c05f1b4b10e222432a461224a9271476543791310e21a57443aee5f44985385f29a4a4488b12f45f5250bd12a618929424f44da6206aa624b49596510a1f4b8828641932868a110d4a48c88797a25292a462564d89327e5984e8b117a05098d48d2b2e255441891a8e26c4e9134c42844b0b0a569685091a49c9f9672325b4a493d5042562ed610ba5f44996d12e1c4418c70fa4345989197f5342c28697a14294869044a926a850a32252b8889850a5a4acb113d32517)
(br 137
(br 130
(k 8 23 0x952cc2644a9221225e8bb152684265910a95e41f4512da2baa08bd8c22c29f88f292246246598bd2ae8b91516121e2eca0a5a11e274388bb14e2cc1cc5109d545250a914911e2926a89b254289515c44dc3e9391863544387314126ca8a3230208d15d371aa5145157d1175ac28a9babe17f514aeaea08f0f621caa8c71aa56d1950448c9d08d1890f6525391aa2f63a8b215f48d710593245eca29171361f4b59712be504a493d55c2448ca7e0c95244d887132084d498d27e164a08752721252d046a721f4ab8750a95549baa624631c9ba1e0e62822a87d141354a28a993a4b5270931761d43d961494a1)
(br 133
(k 7 17 0x1f4aca5a13a5f44e45e89125631cb10b12c65da62176328644910ba2144e88d312654a89392842845e912112b284d89132413a23d550990952f531292262ba8a2aca21463a8215f282225311aa8a85e9392c654c638bb0a1324514c18fa21d25)
(k 8 28 0x1492149e8d513a5c45e8c90aba7a5ad2b09ba82328ae8ea27a2829b9491061d4be95934e5ecb18bd25432496895981292a096d1225648cab62e25444193d4fc1425d83d0be194258c310e1a4be95f10623c9f87513a2f5250bc93d584508912322f29b8b2b1631c254aba8a9c89c8bd0ca3244c9590fa3544e8a0a92a184e83985c48c95f2a63992a588a715222e9b846aca1c444842992153324751431a4324c312d1923e826eaa962ac8ac8be95310e1d49d49425a468ca0c3274bd09d2642f6ac8a12ba1863294121e4ac5d93d2a21f4b88734c40a72c47d2ae22e2645394254c4f5250994c44c53902ca2e4aca99590d20fc9e9312aa18d4117a6382747d1322ec4c4b11222f4a08ad9861762f5190f2256969aa9189b)))
(br 97
(br 88
(k 7 24 0x25692a524e84d27a454489191191644649292b25457c98892256495551192522b84a44988f4948c99212a4657d0955bc5655317f43c49413c5e8e24ac4689112a14c1c43b0be464248b30f69184291924a4a491a820712752713112e2548a89322e5c44684e84ba4a2548aa7a24a4788b8469228c8165195044a5271cc13a9183a85525a8b879075134b285f10a43c5052512549c0fa92a52324a1)
(br 89
(k 7 21 0x57c5bc15c95122918630950ae2e89195212aa09170750972f48796d292cb83e82ba52c189588312a54c9917b49c58c3a94510c06f2552313d15c9491523245c9696d24a60cb38432925050505b24c28a9292d1425548ca7e2a6b582de2856315ca99bf24e2c6bd9231234e45658325664d43)
(br 84
(k 7 31 0x714c4208610926242b88725a4fca185921e524ac9052e24ac8b93d29a2448c892892a3228e43cc692b1364653128a504505050652452909293132250c9f9272324ac429551223a94228a17a9490529a2448ca721311945087d17448c4949d2aa4e4a08910ca214c913213a468554a496119495)
(k 8 28 0x21e123514b0839285052564a41d5192da0ea5b52521a1223e84506d0a11224e8948fa464868a2075244610959492a64f4c097716349c4996925a5544b47523243c919425b4d512520c22c24a5e8d52747902548c9aa4e4b294d28224c2890d24a4a4a109d1222c92e0e22455909711e348254bd2aa4543e84a84a84891625ca107620cd50955646556d0955340de5ea820f22f8458d22ce4a4ac95127e5044b8950fa9285ea922165e49498508a1cc869712321f48a9256353103aa520ea4650521a4949b03a95125a4ac1c53909189aa08958be2468686d2844a86912e5644191a05516458c6d3242625092728a564b687d10625499))))
(br 139
(k 1 0 0x0)
(br 89
(k 6 22 0x435231261bc9f84882f5051624c49194512a9396f06516cbdaa61361ec4b0931361ec7d1235dc4ac5d91e16210c5d8e6354254570bbaa6b584dc3f2be48cb297750c2654b)
(br 93
(k 4 11 0x3549385488521c3a858a821224a88d0e6494828a1)
(br 147
(k 8 36 0x865084a4872822ae46a8652c4e50b0a113a918a18b62463d83308718c9586488720c0a6508552541f4b08d21e425243a6225221c4e932142136a582b0264fc2d96307620c284c913248820c8709d324316438fa4c45dc4e8832444fd9328210e4a4105431360cd630c90914a4829372920cc9f96b282af84e89152c9292b29c1290861ec2f85b0fe26cc097d30a5749294d644de92d0954e4b288910b434274488da1f40b64889e50894a1e1a44189689d0b2494539922ee0fc3d88327e2244a98e12a3c88513109b2849924c1221121d486a628584d0d24dca19792b6144309152521c4829190c929c0824e90f192564d195b0e2928538d55c428a538be5e84c45045092542c9b93650c918a72be31cb104da5256498945282136a984da7224426ca09490a12824c4a4aa64948693a10e3c8671064ac73)
(k 7 21 0x29a12d15f4a48c8952466a9425642f4a9091a5217c464d517a0fa9288592a588b889d136355770a2a524b49189d26448c3d8b129c464588d5112254a592325a34843ca99234a45e92d24a43817c4a57f1066d42a93f22a489592d25544c8bd09109188b354a116221c9f9692b24a48aa16322968a592d5b44a52509129d950b1252be86a8950d257c9e92d126454928731232c4948990d528541)))))))))
(br 106
(br 100
(k 8 25 0x9d13d04f4a44a52128444c670aa1e45241a95524296833ada27a414368b12aa4481765255d0d2154c492d49c8b8b12aab182ba829532d24d458a7a5cca590f2aa48c9692156448c89a8240c45c2ed054642c48ca2a049a2a449532964ac4b8a70fa5cc3489d06b40c5892326a4b4909554744a495935246274589212ae4b54708925643cb995521652c4b8a714a2c4a092325a4849aaa2049a1658496849a4e1263988714944c3a849a421ec8c9421e44b91d22a6182ac9314e2842a86725a2eca08972068689484994a144489132b65444e8b10e21f509)
(br 142
(k 6 24 0x26244d692c4c08792fe1345285b22a4a44284da0648440c7d0950faab95317a1944643489b13a294a88952ba40c8904292d122848bd21640c90aaa112a4927)
(br 132
(k 7 35 0x2465390f11e144938910a7274a584d30245cb99652424d45989b11a254144a51764b450450c8517a55c9a94527e14e10a448c3262a3842b0a274990fa1e43884a44a49387d0124c89d12aa19261264a4b1058aae5c4909312ca24d550a511a144908790e227458894926a891309325aad85453525a594a69411124842ec9093151d490a5a5a16cb09512421f44b89b0b229c3c93f1064c49390f1262f519)
(k 8 26 0x2f531091058a624da1612214290a462aa5a43a8bb2ae4f4508731364484d9215441225892d51c5644a94a2261d47913d09344d4914722a2624c94950426d0d23225a19c89a0a0fa1768ca2e08928e98965132214ac844a7a4348c8939764aca490325a948b284c9194b42c52915d224b98aaaae40c5e8288990d240c91292a289483c9552529089712a5444d88909b51cac8a528a274870851364184c529089a5655ca894924e244a990528e5fc9a9452c65049494219c4a9861294c44a4a12aa5a458d130f246426252aa227a8a88720a30d0f))))
(br 94
(br 133
(k 8 28 0x23c7533a22c4297111a134438832fe51c2949123a49c23c8991d10649c89020c38a6249c9c861a4a272286a4a3a4b4a94a423c48852a3a20cc904b5272842e93111e4984a4929310ca44ca92d42262249894710e214a528a2a4a705911eb689592519222c9c9472da0828e85114224c489132745246184d28a2445091326430c0f247887116224548650be58c939452848a8a713aaa8950255310ce504a695b28a1342c9860ea50847a4212a4b9530f61fc2a8a70be31c4496212d18625cc389513a5144594258d0d)
(br 138
(k 5 16 0x14e43417d3109144cb08990aa5143882b6949228c8589862824a8265312929a88694a49429517)
(br 137
(k 1 0 0x0)
(br 148
(br 97
(k 6 25 0x5049d0690da1843c9612621c4939421145988720a2144c84996a1624890d08b01a9424e92d286504b08912da26442a1220c116928ca132a48a50670ea2944c88525615c1d85f07a1644948310e2443d9192a424d21)
(k 8 27 0x15d635b4a913a1344c95b3465c4b08351192d4c296526a2142a48188b1425389311d32415c103126b68be4146991214cad84d2920f6418711661160f6498d326a508990b123c1e4c913a488988a4aa648c2a47f06e12c225272b6264c28a4926292539452940dc49c2a48e9535d44b8b52ca514698430de2144584b1321a48914232814e294c094293a4214a1a347440cc90c24aca291224c3495b16646458a4a1921228c941434246b08b28b28869c148c871ec1eca2b166245352712b17c274989451422ca694a293f24e16ca75045052116d34c598504b0acaa18878a0a4634ca19452445949312512e2ac2988f07b0a55044484521cbf8b08d211241852a865c49096731649c4896d56c8e84889593f0f2928852c509))
(k 7 27 0x2c62d611684887853254428890c34643f8a72c45a8ab0ca5249b82844b4344d456cc348408b29cb190f1065244aa122a8214a71421fc8787516a20ca98419562f83c9552324883a8619228b85588f0ea2743f858896112929210f22d4329490e28e826891a56474418b510a14c3887521c424488872a42244c90d1061d44789893a4985084482310e1c418c9948c9b94a1214343a8891252844993732451505)))))
(br 132
(k 8 24 0x1290c310d60c56d351622c2b190f09352c29c588bb4ac5557f2844b4ab8710c72c51715144cb68b284e5432ca2869697f2845946309ab263988321a26aa590f14b49c11451d4325a958428adaca5756304ba6a8982452921a1292849d30d3d05d94258c5890f15744c3892725a58421456ca52ea9496d5044ac8694322e184b69615cc194434b289d10e5d8c325211421a5d89d294504b110d0fe52cab90f2e21c4a08b12a29a84e832a1a3496d48c0e2285292b249c59547226176b9894a7a68457460caf9472ee9a93d544295210a152c48d8f0ab1a42ae94ac228e868ada5a14718c5093d235251351268e8214b0941242b293f0b20e69686d21a4f519)
(br 137
(k 8 28 0xfaa485285297614922e24d371f448c8928630d3d0c727aaa86753727a3985453721447814252a7a1f44898513524c2a95513d214b691d2c4284548b097629caa8538fa142cc893a9219531c8907d11e32858afa9285097324aa98548bb12d07b284284932922eca505da92176239231f40fa50c4d891484c0850a921b48912b2922943195f20a48c8e96d5bd0b04983993523c4688710a1f4a124a22e54ca6941256ab84b8631061cc111050eaa896d0a492625c5509aa7a135284b798667c9b92310a1545308724a44850ae65648e84149392b2e6504a10590da449761af33a50c8eaa22ec328a893524e50ca08c24e4495731225283487d29c2c22144392527a1f4a14b41f44d9624e89aa0611209d4748293533a5c54945419c415510a11549f90325a2142844894113740cb123a45519)
(br 97
(k 7 25 0x16224c2c2588fa042855285492465648196d042962284285494949c8630da20c1d8872740fa0c4851423881147d25c284a489709d294590a10e621c418710389424896d0ce1e46509d0970471f44894224a5887b2a424c1c4b147414928e509032750d0428a94a51910d10d19515)
(k 8 31 0x7d10b13f14a948b15945d89c8a0a162a8528ce126438829354541f49e8bb55c434a19231e4252ad95314124c4195914a1f42a8b28a742c8a96d24a2528693a1615c4909410c4a16af9371562165d85da9a10b24c42937282488730bb21c24d3d15b4a424ca592128221c959371561cc34aba282a1a920428b1a526d493aa64ac298a0a061122a28a98e14a1f47f0b21acb494b52411e10a4d84b24ea498526a1643e8e21128c8a8aaa1565d89710329c214939532063483e8da0c64548d152149224a38a711e554429151261649d02943d1170c63f8a90a6a4a162ae1acaa89d12224a3e8592c51d09d046a92448ab2a62c42951509140d730388a194920a534588872844f5411054a48ea4e0a110b4a48ea4e1526253d16250cac97320648c928fa464a89210b151d2d)))))))))
(br 89
(br 112
(br 103
(k 7 24 0x9d21a1ec468cd16a16c8327226cb2892a7641426d350d924a4249a90d2ae9e9290b2a768e82d8a70f20ca5a93126e2648693e0d948c9115d23a4e4989512ae43549058a464f4504831225dc3d94913e4349506c8848b69d8891322a4869c32d64981d44f8832fe474c68b1494bc8a91221e44e9512dea5848d571262a521)
(k 8 31 0x2ba4620ca98bd334169334be9750f25e523102284b09492ca23cd92122ca0964ed3928a2acaa88317a5e47287704b1d5250a99b2584b69490ee5e4b28bd5342c458d3d29e52c9594d0863949f9272925e531048912255410378bd102264d943429c958bd2729a85387321216cbb94f2b25349f9a62822f52108683c99a27a2b9390ee4ad2311a0b19772725d48494148cd954c48d5729e1425885ea96594a489b27eb78294a113223c4488d156514a093512a4c49093d414494a8a3a13b242a492323a2a43c8990e654cb510d24c2ac09cd3169474a289316a1226c8588fe4e45487d4a421a9492712a2d44995520a4d4729392a22ca8e93d0fe4e89f))
(br 108
(br 102
(br 130
(k 7 20 0x24a10a3d86726e10c3f8cf07924a2248a88f10a19c8791d20458425d25097214bd1362a2538a581f5192c25543f94223c9282e9124f89b9272462243387122e4548e9aa24a19c4fc7b0865e4a90b086f10a8c87b17a2283c8651d4544c286509a1f4389551aa54cbc971029a4a2a210621a322043f90f081154b89425645112924a20448c879120f4a29712da44c93892a2e14248915125474a5)
(br 135
(k 7 24 0x4a4a112e23c4d95906a9294f44dd19272534cb88f24a5884653b33c494489021aa1229493948c25ca913b22419c9507f252434225232f44c4a49390a14a42849511e528bd92921a6b4a799b3125dcb296d29261ca98548a52da524a69692962853d1622463c91322a4e49b9195bc48c1cccf25226e54d3b07110c849394740d69b9252464e420d6f142424ed)
(br 140
(k 7 25 0x34229ca2a3a5344d87b15257cbb9891865848a93d09123a9484ba2e2524753b2a21224ec9e92a04b354ed0ed23a4f8548c313e45c9d8c21aa2524ec9b86d21a1ec3982aa464942893e194489172725088e91324a6b4a28751425c4475551da2e2918450972f4429170228b2488454914e4284411371aa1d4710912a4b1)
(k 8 22 0x3540aa918d50861e49f90929243492852a2e508408ce5644c475091a725e82c52324429426cd52861622944dc534ac4089ba7225c3387528a2a2b8a5203127c3286f2965242a90927e454ed1370a9a6e98a3a0a12129186aa6233ca6891a72162939492b22465e89da2a2124c51d09d8ae4748f21aaa81fd230a54944743f8bd2246154d03d5544c49527e12523a40a96252544b095522649cbc9152ca4742194b514255491292a252d3d11e1370bd4acaa94527a5445089f48d0d0a5129284548952b21c42193f2262468e88122a5c4d50a68d513e2c8a88de214a58a1252524ac84327e4248a91d3b483))))
(br 103
(k 8 23 0x8e8bc83792a2c5532c20895052526262c8ca1e2c29e84c54b5bca794311d23c10a9d88c86514a9894d2725aca794124a50d2928a0f24748c8a90ca5041e5492ba16c4748517a20c4749d93d294a2a6e12a2de87a5a1322264e8a88aea825c4214990952442947d252184388929021029688e8a51322049d04e912214968912f4830988672a21b44293d224b89290fa4b4aa8710891024b4991522d82a252c83294bc8b8a3a2649393b09550496881162214b29291e41e51948c274548b994a59cb594b3161ecbb9572762c51709d27a2942f52d22a5540469ea4e282548a48b61495049b8ca4a40fa2a65948144c8b92326e4a4a5a4a0831f44d8e22a204d8711fc513661f5252464b4b8a3a25a49c7903e9521e51941414d2529192517a5249ea1250d0d)
(br 97
(br 183
(k 8 25 0x50410628a4b9570d64e8791222aa848878ce12a8684a8792e2a1a46252a782952313d5549c87d1dc9f8878a289e95558c3b89ea1a1e4a1a4628a1585e939282295b515f45c89a560d6b6895a9223c163274a194f1221423b86748c8b8792da4fca09494148a857cb1a4644c8290d2d64fca79430a2a4694a5a2c64a49315f07b06f284549292e22f42f4910e22645c4488bd2c4528b190d0e23b8378d629a3ca4617a4a5410b8af6a189311e4549fa6209d48d1d)
(br 193
(k 7 20 0x8ca5225c378b6a1e4944a89ca26564a695509493f2a28c91528212a5097f095a524e4aaa921340712152914a9e843d6144c2a24a93a2c24a5254ec45cbd9630e64ac8791e24a21e4f892a525e44f56d0ce23c2b97d2e6524284832be555530510952845c47109d44c27d4922a45c43d2d23250c54d550950a11542094923223c52a7224e58cbf9132aa45ca99228283e8929532865252913a8e8938879424650d)
(br 203
(k 7 29 0x4644148312aa189e861cb88ae464178b18952e24f84c55728669d2b14357d9148c1c4b29593265f4aa9151235e5c70a294269c1799b12a64cbe9772e657cae89322a544b593f0e2bf89187d2860ea4a9052be554c993f09549c8aaa6286d1882ada10c49d49033ac64151704ba46354c986f086898828a8a4625d1d09192e8683589183d4f44a91322a52448d0512b5048e91912e23d0f)
(k 8 24 0x27449d1d28a27c275392ee04c44d3113f4b444d572e620461c2849ea4e514a89730b094525ca99270de4c44a89f13a13d5f06726d3b06f23c27449d1d0ac25a49c929874ec8e91928a13e50877106b1813f464bfa7661c7129a55c5944fa4e5144ec4ec8c8bd1c4a2957106a4841a824e44ed2525a9482b8949714ec4e9452c649c8988f05b09c3d85310613c3ba9e12e868afa2e02d93ec991750c0fa1aa4f44eac65b5ab0a94644adbf2b24c4a491d15f17148c8292d24a464c39174a4b394f27e5ac1bc4f85714205b1bc9303c8a16acd54ec3566a88122e48c50993086898d58d51dc0ee91a1a276a282545b50c6b))))
(br 77
(k 1 0 0x0)
(br 55
(k 1 0 0x0)
(br 106
(k 5 22 0x4641ec4c4a5132214294510c2474538a90f22744fa461c4832a612c9d92707d4144b8a1)
(br 94
(k 8 27 0x20a26e9894b10a28c3b89101a88294a3f86b2761949b8751264e84914e26247820c4096523a5dd4111e1842c90f22a9284ea5221e8682549d1c449c49a322322945389610205e4792e11925249c9d937262488930952742486514e4953f08610d48c9d9650922822949d10f19494841a4a848338a523a4ac98864d190f6594a9937256232204894fc8684b91d5d409524e8c87728a4890d08eb192513b19420c4893a10c20d0915c0b28c9622a60e22624a92b0ea4184a89a1244ec24a6e2744a50d10f11c2886503c8fe295230812c4550309794952d)
(k 8 26 0x12312207f081194a5414478528fa4a4308711414c414aa28850e21744994f11e4dc3a93124e3b494905494262418a212510291a124348c89f16232a12d0ca69c4a8935849d9732de224bc86127a4c4a504094a14a2052911724c4a45103e8fe9d8a0a922542541eca097927a52a9a252252a29da264204b14241d45144252910669c2795107b1dca5162068296848ee3b49d89507c1f40aea484289524e595252942953111924a144aa8930ea594a4a12264108aa08910a3b8930ea2649d8331da2542c47d4dc212212a28948e6528ed0ba4882047d081096a8a1ec05c810fa398a709310a29c40a52528a59da20a1544a5092449f07d2124a44303f97d2ee84a1a5082185292d4151d))))))))
(br 132
(br 114
(k 1 0 0x0)
(br 158
(k 6 26 0x6684f942564418a52725580fd532261acc590d2c2534988cf2b24950f28a0a12c5290a15246191912928a20c9c9522744889928224c968bb)
(k 8 35 0x18628443ced24a28c3987d050a724ec8987110a4749a99a2e65d8948cd1aa538a78891265bc379652d65645d94d2764848e92727e45c899432e65b4a09621424a896a92176aa876aa221a4b48d0418cd4a4a895624a43c8689713224ca48509daa584eca29622ed190252508fe16c3a8833342849d17623c4687112a3541062769296d3344e84523a17a6a88d1620f4558952242da5e93225221e2c4cd21424a588fa17a284770bb19aaa89d8cd4642ad2d48c11225220ca1334b98990a52f44a51723a4644a89290f12a564a691d1f4a48a49764b4d30bb0a1334a9025227ca54c4b287310a5248b93b2242466691a5544d87d0cd0cd34cb105048928a49c9a9510e61f44fa464e4aa8d32d61c4a48934342f5191292ac5492d33c21e2da4c5410b24ec6187d1a614438a521944697329633ca485e885464a88a715255491)))
(br 140
(k 8 40 0x33424e5143d94d2aa4e4468bd334354c321e508584d097d2e248ca695911e28c3893158c254910bd9aa8794120a204354751521aa5a85b0a91aa8e86192619a4946197a2c6aa9394ec2c666a265cc3549b8ab2aa4e43889527e504428aa93912a43cbd4544a44a4a134c07130c41a522865888d1022548b8bd4b4164129354cd1294dc929424b44ed1729213e419392261624686696a204829411261626190f23aa886195517a29c8a93923a14244c3890d245650d31425d830c8996a25c5182c92245c9182144fa265d8a11621221cc4d95134c354a71524c81aa589424dca2927302524ac9792de45c698811762645e8a9282414b292d23aa583355526e10f4a51528a494b290510634c2483f21a2ac2c48105916ca486512a24c5a8a925a678558cf3942462843e9aa52c9896f19a4e424cb112221e5cc498509624e4b292d4dc2c48f0912ec4ed2915613b4fc968c32f42de898bd264ed)
(br 114
(k 2 2 0x24521)
(br 118
(k 2 2 0x5e8a1)
(br 74
(k 4 10 0x8a8c30e61f49e89b14a54450893)
(k 8 37 0x15723a2f41640ae354a126a515372265544ec710891372f49493d454284ab0a109727c851295b44a44e4c79732f249c9f91328a29c5e9652565095926a4749d8ab2961c4aa93d4944699a17a9689305e8e244cc302c66189b354389422044c4b129229c2d8852aa4749284994a4e4a903c8d3026a3ca52224cd14645c3a86d28415485152589551862628a9052922d42d88311a4745289d25a24c7d0262136448b12a4a292d04215425a5220c4f9552262f4538732ca5448a85e9a66aa820de10a948a92924143a88311a2f4cf03ca5230c8288311a594a886516a24ca48770a91f44e8a124486891824c1e4bd302544604cd1a65092d2924ad292ee5b4ac891a624946795522a0cd252509592da4c49294122a22a5e85e99e24c4b4c3122588448cd10a1945a9652528ea4207d152899291862d4990b527649c3a85713a29c4f88f1324744084b2ca5442a87722a414468bd24a1ccbb))))))))
(br 99
(br 169
(k 1 0 0x0)
(br 57
(k 1 0 0x0)
(br 97
(k 1 0 0x0)
(br 83
(br 112
(k 1 0 0x0)
(br 102
(br 100
(k 8 26 0x8d0692061dc848550ea3e90d14a2643542a9432244ecbd0d9194252b0949534465050991128a836462d3b4945852712346433d9b1496045246cb5a2463d86c91913d48c9a9aa2725943c93b2a2828b89254544f467a1a388a495122a8e82f47142c4a49a9232a20e2a490523a454858b290d26a52484a7a27642d8b0bd2763652510921a328a19051042242c862108a890d27e52c8290b24649433d192124d49ea4207707d18cbc8a90a628c9c83f09a1a4364714649a9812ca48485929033c713648f11229648d5712526a5e50312327c4ecab2c4354468a326a2648293f06a91a6c86a8650ba4f8a194a25227c3086912e2a85182d2c426427d512ac1c4311190ae4f425c350ba1a416ca51294146d13f42ca1)
(br 108
(k 7 22 0x1230d522c8193e50925010ca111a4f95b29611a3552322628c31a321c4254bd0ca1092324e42253112928523136418389312725145289556449ca885189c90644ca28390d24dc5ea3256492893afe27294a0a07120c9704ca46544988821125c482a3a0f24dc27c6a8a910a26492a4618c5187123a14a469032c42beb193f21219c3c85f37e294468270ae4744f99f0a650c26e2d8570d69d91324e26d2b)
(k 8 33 0x276131465710d24ac5293e1d4b2850c9b95708b48c2589b24e214830f24944acb50ea40c9d8a50b62322842765254310626cab921354464992564945293e13eb285aa3a2464b8285192ad2905093b17a524ad9529a848d1955413e485294e42464ed190a94a4b193515622ccf0a12324e50513b1354f4711430949425149e96d12a4349295510a4752342c4ec949432421069ca2a094a62509030d61ec3b88527e2524c52113149c4c54b19e4540b24588f0c61a43d86b12b25c3b9572069e85588b1c44ec40d311d42852513909f1acb5103262338919310ea554679032263c89493f10a4843a8bd2961e43389742c4ac8d1234742069d91323a63caf84949f10a918558ce0b2b996f19e2f45448d12e2a41284527213e474448818f65a8b8ab62722f5152428c9622522529597311919c518750c6256418a8a264fc4656f2fe142b1850ab62528e94909591d545550a126a524690ee4f509)))
(br 108
(br 82
(k 8 24 0x226a08a291348c4e55f13240ca107d564414c90a1224b6848d054945054922a0bb13750ca14a4514a08591624f49f97111a5243e894a5a8489491323c14c8189d0ee1e43488f1321ec4d8930c64fc898890ca5648a97f0ce9883da561423242849f1455ec47850a524fcbf9150ca19292864a06246b182849f2264549292a192b684b4a119219c4a96d13a454a8a721425c49ca6224a4c5491234ad3b0a49452b25ac9595d296455410f222ca69292761f4a195120a4b4b89311622351d)
(k 8 26 0x2462464c42f5294248e94124a10d2f48e9510c2214aa94d25227d1911d2a41f48e8f213e354b883f2849c88c89585549387b15240caea329193f2b214296891a4a434a4892a5253420492a3a3e94122a6484ea960d50e2234b09253244c8a129a4a44b95f4dc15b5549d82ba4a4dc8ea26232a584e93e226938a32528286a8494c909d1f456ca92044f8408d24f44147108913b4648d0d52542e26488d1842763e9320fa4952909ba4a15225d191372546b21a4c49b0c90f24a46a9032560d49e92509f2845e84522a25c42939282254b1))
(br 106
(k 7 22 0x9483d962464319051322ac4b85f0d22264a49d8434ac2762744b833524a8886a7a204aa91909310c96849c8994a509920c9294988ce2423a84a44e8b191319c3f99225c9893610528444c9920c44c27c419492854510b2322462ac6489fa3244c858bd25a25cb14744a41a425a6494a868868fa584a489da32132468651024745248c9122744a4bd053254aa84b8c92c509064a764248991d12a4849188d176184408b1216284a9)
(br 88
(k 6 20 0x10907d1c4184a1146454369920fa285610a527c2948904494a3c83e95614a4a4b51094642ad5528a1510d24b4849210da4d4c915625c269132165548aa3a4c442895)
(br 84
(k 7 25 0x48d61242091a6a9e8d26495927227a8c89e864a6a4fc4f52d0a1534ac8afa9252c9b93909b4655b0cf204a086793d2d426c4ba160818fa64a521364249189713216a8c90b040c7d325292824844e8e20899271f4499293250528a24a26d1d10a2244a931)
(br 90
(k 7 20 0x1351a41845306612742c9d896ac24a44f5430d223aa888e88d4649306920438850d1d20c4a485a1a5cc29486a4613b4948c92122a4344849b102818a113b13b12ea095b11d5443c9210cf42c324750c92041f48313d12a555350529929182c2a499282835a7289931)
(br 74
(k 2 3 0x432ad09)
(br 66
(k 1 0 0x0)
(br 152
(k 3 7 0x25a2ac4b9151324a4a5)
(br 142
(k 6 29 0x8f0d692807e1f49d8bb0524fc890aa296a8a9223c359952ea1149a86d30a30889a0a29240885aaa60426d1502f94a9083e8bb4644a5090a508f454c29750d64149a9091a4c9)
(br 140
(k 6 18 0x4342469e8ca3e95913d17c1985708d1a43d89da822865e82463e94b26e4fc909510f62f4a09929289188a27e26d051795148a929)
(br 70
(k 7 21 0x25c5d87d1251272424953d13d4b42aa122764489eaaa2764d83aa1640c2044d99e12e12e52a2a2f45588593b24e25aa58831135444f52b0bd2ec4b537069454559215242ae2f50927a5448a90b434a289e8a10ea5148a850a1a4c905)
(br 130
(k 5 15 0x4ed2524e1ec348831021acaa84b49d929524919271f49099228ca0945)
(k 8 25 0x6521a1d41424ad292165b4285490f225ca5081252272139425290552642c90330a19c3d94a20cb6a4652c4a5370e2212928cf22a5542121761a421292a6a5089b1f43d84509d2641f46d07d2241424e8930e22246507d33c4953928215724e9184f5232b69d891ac605b4ec9a95b26e52c3389eac64983c91212d4f492a4212927a07c4497925a509255442a892ae607d4f44492713d4944f5212e656c47a261254eccf13b40ca512945428427aa184fa464b49b94a24e9586524a132284bb12733c2845f136126448ad8a10c628cac83127448c6922a52c81a1a0448fa898a30a14944990d1364a50b049d214f4274ab97633c3685f2064ec8a939282aa88989489d49c198529422ec44c69125544276529130d28a8812421368687b0a10fe5cc4b9431462250b052a4e27cc288f2aa54412e85a260fa9a90d265490bb12710d27442c5092623c1a4cf1272ba448afa2a40c5253b294409552f4c9)))))))))))))))
(k 1 0 0x0)))))
(br 83
(br 94
(br 112
(br 108
(k 6 23 0x11a504d996b33e534ab94324e1eca593f0a3a469588712324a4344690929ab18b10b11c4b289892b4ec58d5b14129a2a4c913b524524ba90924a294a693f28a1342c8b1a6221ac49472822c529)
(br 133
(k 7 22 0x4296919c19c79066b18b4b0a24a648b18868ce94820c8b30aa4833483246c193f0cd03728a4fc4e8ca08ca908713a08ca10832463899316308947494a862620650dd235cc256438728a2a1a1291d18549ca3127173514519a321a50c2be93a524fc9308ea965245885925421521)
(br 144
(k 2 3 0x1434ad29)
(br 170
(k 6 19 0x91a624485919256451c5194b106928a4af228a868b09414ac3d85196221ac689894921a5656f04ea82ad8a3aca4fcb1927)
(br 148
(k 7 18 0x1eca08b1a8a24c20d031411c4bd94312528a8e9351255942ba959415245048ead224a9f88e8a12764fc9a99d156515270872065942a94114a2245a91d3245249b94309d324b799f262286818cfa8222c4ad8912551c4ba1a212474b1)
(k 8 32 0x5d44c4a0ac657c40a4660ccf95929aa395d2964fc4ad350661149d8573121ec8e8a3a92084af64ac218b19065244dca098925625ca4a1a52cb993f0a128c514a0ae21b51d53b06524c48c8112aa39b33262c25c484886aaec18848791924aca496115760cd999321a52c4193f6842aec19932465653549414951d1d1934946492b1064fcab0932b250d2709aa8e25450962152282869851262aebc9692964fc51d3b12a2822b94329a52451d350f628e5892756c21a9188d2ba52ca693b1621568e9492b649c9fb1a2ee246a094b2761128e8a914742451d4910d56c9f9272744c48e94b2be55cd998b16242451d2b27e56d6f09f957494869b330664ca18b120649d65))))))
(br 102
(br 80
(k 7 18 0x21a4949894927611ec28929522545a905147354a29370b0a122062d426923059194959521928693b12b50c90882a1612120cd54a420c64aaa26a2622c92521635445962252414096a39aa1e4938adb1244c1657711a1129d8391624244aa32106424ed)
(k 8 30 0x1231aa03288312e5e4a488f20a3d9390d29494b2aa4d43a8d50894242e227e9494351c938cf23a234ad869464484679371c476848c6aa62859520410f24487515524a4d44b8a327e9b822461286949152166488ca8a157212a394b272554a298911e5240fc84a424d41c45500f21435844a324c45188b26e25d0d05846a8e2419291050874349d93f29230898a5611223cc9023c9da322147106a5149487921ab889894a24e4e48a92b23a5141a91a14a4b9b227e494ab063051c8d1b225c8a8ed1454a48f1aa8c84696a124276475192ac23d2b008ab093725204a8e91e8c84915648484931494b10d908d1c4951210948ed1ec52935112414428b18d2624308972ca4190b11a112648464971465884b89225499))
(br 82
(k 8 36 0x4d4143106154368972de50ab65e4478792620509021069886148c20521050a462997951c3185712603c906869234d466d130a13b50919e4544350b16a10d0812424185953908358c9587b2de51cbf893284285894241a4cf16a42d291291044c4938e22529b96d06713716a48ca149449c4b925242434498672c64e4679150e24dc858b513527633c5aa964a54913141448c4b8ab0fe12e5092126e1044487107f5245f4434b50572844b9250da27483038a1a2849320624a898948e523c50c2eca14ecc907f12e4a89280cabca464144a88220424a82a92246a18828c2276184c917f0c2949b219220c1294949a90328a22d415e41c48f25a2ac495092622124b9712422551d)
(br 67
(br 132
(k 8 25 0x1311252622695b0d6155232760bb2259f30a1126789191927e5242a86b262355210a92824088526a4b40925d89a9064c8ed08c902504d91ca24a07510286886a4a5e46ca462c29485710d504435351ca6485592a16f20c1545bc7f12a4d52330a5249283484a49d1eca90a9286519131262821944a92530a0acd79131261e4548ae312106a399f4b42461d4694ec1a46494507c51c3f9da123274518769022b6b298513524ca1a960a3594a28954641a42b8950fe5581fca18831345193525a146cf8ab234458e52842f2448c91b220c90840a4a4a51d)
(k 8 23 0x12921a08d48ca58a094264864aaa1766a92b1ca0ae2b65848c99214245481216143131285292aa548a48ca1424c9251da418c090527618ca087f24a1429194b2623b46a895274176548e551450c4145915f4ec9490d17921a20d232626c83c8a90fe214458b52865bc32448d6325a19e54a3226a2b8a28c20f24c8514651325bc5b064a4a4e90b1aa1529886491948411a6c92a123116b09428981b247a321945a8a59250f20041094933a1fc52c8132448c6128a4a42c2928949923648309491510a1fc6c88ca8aa09712761d4458b60be48cb08751161949a9151029885a9aa08148d2112a8e823c3584e86b0ea23d4321a25250992234a288b10a254ab))
(k 8 26 0x918a38b29b24098b056cd923d250ea5e44945499b12551c51d450a95bc51d2d31244c1434ad615049f8a3a9249c2ec95284524d50286b09b20d4208ab28a2a48124ab885089514950ca08d5184504112479021d4cf0a3a464646aa42089942a4a6a1213365ec484d52ba5c5232261aa4948997924e2ac833124d467a620b497d2c6112a093125aa39352e212d2ca5f4a7ac24c492977192464c09b291832883484204ab0a3a422542c93217d0f2b79490752ca969252844c5270a14e50d019ca1a4610c96a8e504b893f2561472764b8a92f2989630f24d4898a319e58814232aca2245d840865494a289290a2ca3a8b08850ea30971165484c48b11aa2ea15650492a8a4d4c48449aa67d3110d2c64fc588410ce4ec5da5a475290ca88913a58d1324e4a425a8995910a19c3a94b25ced)))))
(br 100
(br 93
(br 132
(k 7 21 0x17125217c9c8a512351d0d27a1a4a68226c5a4a4a53b0aaa76b9896a6a244a884a49107527413c3d9062344c9730d22521a53b12917c4ec3e90211a4784f956394a10910ca2949283ea766c8489293544ec3488f2b2296a395124a5749c92108d2849689d9565bc3d93d1ca8c82862aca527a134478812aa2a4a125a2743496d23221c6c8869aa395410a8a763651d)
(k 8 24 0x14250c318ab08704b0864ac1d94903b18c7714316c098a493720c246439053641989b8a4906414918332943648291910d204a0a5a122234448251322043e8a90961ec3f8432844d45089dac692a4e286455931235cc0871370c634a864d54924a23c1dc8c937252274aa88f20c4dc4694136458ca094a4841ab52551276488331630d60fa8c88326ab989289daa29185aa5a8e82929d9124f49282ad3b0a528492a4e0fe2f811a322044b50d08ca86285730d664c478a60494b552436959122438752e64dc4693b14211a3488f1b217c729462926984ed190b1a32a49150d949c5252b06a912a086aae22169088c9494b42c23e90527223ca089d2845244ac891425c49094a1271425647d4d42342a5552f22d44e8a549513))
(br 90
(br 112
(k 5 17 0x10b14727a3e9264ac3b892ac60fa698b2a861023889d2e648c1a424c3ea4a27d3b12516c51903)
(br 134
(k 6 16 0x48442c9129e4dcbb94b26a1c4518a58af82d9634a45503f4d451885b12575271295344dd0314325a918349352464854708729240941)
(k 8 21 0x8e90319a58c6992b2263e97d29a50494827e1189d1aa58d1d32609d4757d0fa0b64dc519772969389d9375444149d99a26e89893894a3a40a862564ec8987d24249c3f95b206aa8a892b42c24e42c3a9aa2ac8a92325a51c4e9050774a4a08918625271f53b4f419e57d492164a42a2178cd29a4ac9190b2822c4949030d539052ada0e24d46790b11a274194a51628e83899a54423a524592242ba0b666a52274a886929e24c6992d26a674aa84124e3e8559034841ac3e902141275134941849089486a9374ec1f51d11d2c4908911271944ec524d524266a8628691832849a3abc81f52925a1c4208309225fc588949462346792129e67491a062468981a54722a4a4928a311d24c899022a22466a854a3aaa81f4910e222440d5d07d4847283588a0fa9385247d1ca484339260c249c812ad19)))
(br 88
(k 7 21 0x508528ea1429483a8a50d60c48f0ee19a3f92708f4241d8e50a10d6424d50528fe40c9f052a12498668a11aa448548771461fc5288d24a1649b046a324084d84b99a394ab1251aa44c3a87b10227a948a50670671fc25913156478464ab1024a49b92526c44835942136698931f413e3e89711a23c18889152484898751023c8ab9192123641f50323a29491)
(br 85
(k 8 26 0x12649c4f9351f424c9b0a620c2323ea462042447510e0911f4478871fc11e4fd3b26a4848e86d12e528e11194244ec9e9ca0fa3c80d28c81f2443c957106294cd11d34c07924ca505b48c4192719a928ab8e11124548c8830fe52c9592319a12693a1a09e92e4eca510e554a495123214a9088123a9683844ec7d1a4aa90d1a64e84c8a39224fc969392a22044e9411122528e83a8cf11533519125102b488692138503041848d250831543282b1fcb993e15c48c9106614c528932062526986686227aa08751ca1434ecd502b27427481027384a1)
(k 8 30 0x2760652125246925a48481a4a27aaa9a11255e423cd92165f425a3647d4a4b7890a0a1b42163e8ea1c21d4aa93a5040ca2752510913a0ca9489a8fa5043694d5844a54912319aaa894a4242c27a9aa2613a4a5050354b420c94a4e2c2212948e11d4274a493b12e44ca19030a627a518d92822343a94713d4b449a6e5087083847d28e929290da19449509282234811091024dc1f5051770b8a6a4a47d23c4f46507d1d4859411c40fa9392d3940d28983884333449875354394414d519e51cb78d92424a481881246424339221091f4c584e9210e24b53d206504be96f081a4a9486c99a24c6a93614951c9f89d25240c6ca3a14b35450c3350528e484408912825649d84f8fa20a898a32e647481a7e1425841f52949421c5053f26e4689389b23a4dc9c87d2429689d8ea07126c27c3899a50c909410d92441d4334d55546713f0d54ecada1207d19c848810ea4dccf11d39519)))))
(br 114
(k 4 9 0x1352ecb189b28a3849d8b114927638531)
(br 134
(k 7 34 0x408244d928221c9b935242524969aa24c819190d21e44b89d19a1aa1512422d24f95724e1e44e8bb2d4819252564b449a521743a977272204468992ca424a09351292564949b92d2626c9421022854512d19a85807d2ed231426a95626c678e1)
(br 93
(k 8 25 0x44c8282453b14d1f4a391508d0912a44ca0a5444b48f0994c4d908f4e4859350834a42a236448a325049593926212a9693527a4a509087494768574958212e23b43d8990be899091254a4a1091a329089483e90623436446922154969512123b490a3a17104a8ca9b9311311f41f52907b19b44c929272c65344190901204620c9287e1254147693b07c4c942252494b786711a224264468fa5244910503d8b2246369710660665c4369130c4a108a18c4485a0655043b050a4a49c9d844a3a5b48a9292c624a0743281f0c249c4485092a18c46a464084a931354d9242528a48a5109131232918332648a92909a4f4438832ac48c3e8811224148591d2ae1134656534c1225593a04321c9085314648c2a9511a62749b8ab272294b5)
(br 78
(k 2 3 0x33c50869)
(br 162
(k 6 22 0x4c41649298526a584a59552725091d11a07d14250d3b1a649caa939059474498812ca8c84e4a12941f4509711026c8948d51b225c9b0a90d528449903052234228811564490925a25476941)
(br 108
(k 6 19 0x958cf14a564818359c251c48c6312625c9f87693b0cd4dc8f0af9372724ac9185090a2942699a615291522460b2509aa5044dc9508d4b446481)
(br 76
(k 7 31 0x9f24e4a4a11a618c3d8752da4544e51907619c6a89705591912e9e93b22a34cbe8792da34848c4aca124208cab09a13c3d88d1a625c3a90a11e3544ba620e21f47711511a2c83c85590a1ec13cd512421451912668154a110a2f866919244156669362c640c218a321634ce112a3b44992d)
(br 64
(k 6 24 0x252928a9216284384a50f25049c86792a454589590a953c939131121c2488ed05896a44d1911e24220c9595910e474939192ac4d909)
(br 132
(k 5 21 0xaaa4618c928cf0ea5cc4495634c4891d0ee12b4c49e91d1221d438a525048c89325a2546a8ed)
(br 90
(br 118
(k 4 10 0x10e508a324e2c5190f22944a939)
(br 112
(k 6 17 0x929231524c4588b4855949474438a4ac629248d291520912547933c2c4a3a562629093f135122254a692b1622344852934c4ec4a491a065cc2c28ea922c891a4e0b112627c94a6e5090b)
(k 8 30 0x4745492113b4149e882aca4d424627e2b96220cae9050ca2be0a12324f845312494830fe26c4b8308622241ed312161128e850a0a24425cb12a42c45510548416c6703e942a88284b134d291192342c42c458c0422193e07b10d3f21649c2a858a56508d30ce2ae3a85b3341dc9b041a62968b89232ba4fc9594912325c44a7604f9521d49087d26c931550349624a44485b4c48a95d29254420854a428e88d12d232154699631211a4248891714ec8a92b09095249d291195448e90e25225625c3f96219c8e94a10b1514a4284a90aa909630ce4749d8b10b12248a9226a84d8850671a65444392244c8a88d14a4d424e5089b23a90a820fa464668cf2064b49c92524e19a38842919282474679270a64e49693e55895)))
(k 8 36 0x624ac4284794258c048498a46219732ac53d031f448c7b08f1ac52c9b0989151e5590d514c8987727c40c751221226987107947424a4f8714e42855505291e08b284d52aa40c8a9250ea2443e8b20929a6454428754a44948f23a354890a12345482244a459284388225292145592e2762242687510a1360ea5c53b06d4c44ed7324e5588d2aa354698a192e1aa1fc819251565084a5032aa4889da720b28e84dd032721e47713d13740ca92428c99a254a08185164a12426696f2b21dc1c5031521423e8951a64a44749113e708355193b44992d)))))))))))))
(br 134
(k 6 29 0x1569397512242d290a31d4b79472c652ca29252f428c8d0fa2a63f95512a55c4b89f1294f44c8cf10a5446c8cd)
(br 80
(br 144
(k 1 0 0x0)
(br 108
(k 7 36 0x13e27645caf94b23216c368651261d44298128622c494af94d29645d4526e28a988a2a4e28c424910418f69489b9620e64f84b5452c258c1cc8330e52c9b88612211a9d8932ae4944ec9691744ca193723cbb08f26c6489f89f12648c828bb2624b4a90c914a414a2895292554378570b622c8188324e44c499231461955309f4f4438398c91464b89493a13e6a8c3)
(br 112
(k 8 26 0x17d0f27e4dc51c874a44dc21e9889528c3585109a92b4c49196214543ca393f2564d498a925e88913209b9265e94a41428d391490ae2c4b08952ac28eb0a12216216a4a4e1470412c4bd12a234428972160ea3f869a1212e448a50961a6418949561127293949413c4ac771294949b1232924dc49935129424938d32a23949c89b50c9e81254ac11e9c89928c5928643c4289195658927106524cd125246244418871161243289724e204a489313a4a4858fa17a1265588913a4f43f95217a5941233953d2ee5241993f2121c42f89e92951c15d0f1025582f8bd42c42c9b0751ca6984a4a94942f43b8850ea42c9194a544c912912524c9f)
(k 8 35 0x11324e5d43c88b27e5f4b7822c9f99a4acb104b4d54ec2c95d2ae2769f8a3ab61069194314d49c8285ea4a2c2be93528227c3c84f927334a49532565bcc304da329b89d09f89d8f21dc3698624ca08850fe22c4195335250c2f4a325625c4f9314a435461887a7648c4588f252398524a087711e1cc428652a258c4f9612aa618cd5142046188c9523e82e661a76574ab91729650c9a92b11649c9b89d28a186465312ec4640f28c97a4880f4bb1132323343a88923c4988ca962ca4e9272a625aa289713524e4b4a8897276514c587d12a5850f2aa26c4f82f4952c454898a521624287342410f1065e92b09257c8b9272a61b43c88510e22c4b89f13652c3988f12733509294176849190960a54249190622c218a311a1cc3e89b13e354ab))))
(br 71
(k 7 29 0x1361769893d1b21f42ec8d0571bc2f5490b149426287838a060f4365190d2214a28ab25248c5e99a3248587093a07d3b4a50bb26220c5e9261563644e8951462ec650bd2822648c86324608c898730ee16c818932425548290b13a3645d8c92243b4ad95f05e15ca390b13a1943e89517a4b8358bb19a4f84291d0b14944999e39425cd51a60b1464c3)
(k 8 33 0x192085156244b78993845491322e49c8a87093a3e84ec95949385311ca1626c9030b11560364b110aa99c2324590c644ca18a313e1c2529031526692d07617a3842ecd916a334a48274b134c7292a066a6e2ac7312632467a420d92ec5886f0f25644c89713e42ca989899a524728a919e156649211a62d481058a626185e89b13e0b41d8490954243e8870e633461a321c233c5e8d322426d4504284996a22c4e8a31b20673248594905a07cba909156144c897d1161e4a0869126274a938458858ad24c44b85a9a6414968cd1864652906691d2622e66193b2468c897122274a18d90fa2945592935410b04dca913f4a4b890b0fe1525299219e5583199a23458c7328a9293128640c4a4d33844a92d26c458971462625d8e51aa16a8c84b97a1924fc3393926222c4b89f232424518e51b234c6a8cd17a2ec5491230c65)))))))))
(br 134
(br 112
(br 95
(br 108
(br 100
(k 6 22 0xa6892811632848a12a28a1a4a2b4a72a65a45d53d1569196d13d44c15748d454442256516952448d0b088a463a891a521b42b535)
(br 94
(k 7 27 0x25e52c288652864d4a492d24a614b484a8ee29ab382ae9291126a634bf8690f64a4968ea4b89191a0952bd2709521c4ac8f0468ea4984491611248ca712721449c979672ac1772a6225232ac458971232444385311e24c3aa8e12b255311130a724a24a22457ac25642894f07344c93a4622651caf8a724e22c44a6226ab489293114e9789796624a9484a9225685dd350b21e4b684d29217c3d89787b4c50f)
(k 8 27 0xab0792c621c9689b26a54c4586d2d225c4b22643c1cc4ac539222242587d2da2568592d24e1d4929130912464b891ad24bc2263d92f43c07b25d2f21621ea6a9225e51c878934a4a10a3865222244a494e0432148922625c4590f0ea1b46712b14214e9187525a25c48d692524944995e25612a489661562469a93d116594565530a6246a18508da14e9684693252c48d3329e43c9584cd2d44c5142a86d2f21cca38850de1d44a925156978511530d22249288f28622c508910972641cd6f159144a5891a56594bf8aba2659ca790f54425cb304ba2649832843a4a85855a5256857ca395714e4bcad1272544bd0f07d1ec4bcb30951361f52b0ad2ad31)))
(br 89
(k 4 10 0x17a4884995a2dc258672c648c9592f)
(br 135
(k 6 23 0x499272ca61c3592d2da1a44ba5264c4d57713225264810a5092d4a4505470d21344c9351fc284948ea2342949892d44c51d690292dc4cd2f1352545dcad)
(br 133
(k 8 27 0x3a925284b992d0a618c899492ea594338594c95a44782352329a1649588f2f4498509a61921924694d30e5784687d2442249192a0a1324a38da1424d82a6648612922547b25a61c48c9111e0864d8918fe2463c83f92d07f51c6322618716cd3075192298a3926528294b49431325349ea8e5649794122222c699490bd19c909132522bc970918a70a13322f52d1d428e96a5634c888af4c417a9095115f4949393327a5045954716924ca6869a5628ea485112312e489591321fc3e92d136aa89284b2e629c9186f0fa23c469131a618c224850a6112458939260895dd6509314a4c8564a88872c24c44588529c929274b40ec4c94214e4b4c3853a4694822d23226648358a7244ad)
(br 180
(k 7 23 0x12a28e9894114a15ca69492424d4888c4a52554a58af851d2d50c9494b4bc52c2d863326252b1a562aa312b18f60d25dcaa93d5441fc3aa2626a498979a6538c39770e65ccab96329e252939130184a729429c970c95253d0da14a3d894aa2b2953)
(br 194
(k 7 17 0x10a0f2324b087f2be16c671224acb28af92f12f2865394f14749c6252325a949111634d44991304aca50c2244ab91312651448d1128e25296848c9691129abb947554a70da9e8958992a2324919572a652ca794522244d6d)
(k 8 31 0xa496512625c5692f1234949a9912da28651c48c85252504a491102352748c528972ce55c1987b2f450c2b425abb97b19d47242444a484d0af4c4a682bd23324d98a6a5226d2f2d652c0c6a392d13d2bcb387f292246ab94b2864c5631b916326221b261451474b44a8234c7a8e1ecbd22255d230fe52c4f4a38ad14a31b061162943fa2604d2824b43c88548c294af33e4c44b94213d324a59492ae294b79470b626c9112129a25ea3aca17a4244c8791234b43f8af0ad244c98a3a86484ba94d26a524b39650f652c889295442c69192715e958a692f2ee54434875226554d30aaa4e4994e24e079294a38910672ac4d82f87b1ac10c9709703316cad048a9a898568c6538194a3a9a2b42ee5794a2544292612e48c5d463cad4a488a6215a4a4d3042a4614949ccb92d24a17ca894f2ce578a9922aa85355728e59ca79274ac192918b994a4b429d310a7164b284292d19c29c8d05094e4a9551fd33)))))))
(br 100
(br 166
(k 8 23 0x34c89147033c8d2bc5e8ca4ac49d610aa8aa8882d2961b24cc9094121252cb09471164f4591425382848913a9485393e1292bc9b12b28c1362bc5e9292743c84e9222646c94713e165350af07f4d46d09312b0bd2ee5043f91233cb083fa7a15e3b8154af1642748d0b0912ae94e28c4f89b2e65282bccf29e26c6045794f4cc959272e65944982a9b2445450b29425dc1b53526655451c9313e26c338cf0a1444268351f44a48494b2ae43cbb94516551c678d913e44c8f)
(br 86
(br 103
(k 7 25 0x92a8219a9e8750e257975099a4226d0b2f20cab48928ce5cc29d0326a58c34c438934a420699ac251c29ca094726e18c4c8831561cc4783bac69183a894b2659c9d06056148c9e9652d24bd4515d2462ca9098f2164d41a63b89326a2869b9712c66344393d55ca3ab21a612692a1e13a28249a26046ab2579032664a4858595612742750f13d44cd9)
(k 8 26 0x12142c495411414a49e86728a17a28c225031264ac25e2495e5c44f56113d1cc42c4995754c42d2515b51429c978d34d41885390b5042ca8592f282bb885a8e14e14e1c4af26a2849b947206668979412b626d33294224819571564d428e529350d25d4a288312942c42d2724c6d10b274206a294f26e614ba9732d255ca38bd0c248420c4494a10e668909451d429c8f1423725844e94617a558508754a4505251332529aa461a65d42949190b28a4d4a095708908729448c7529caf0a2252368538a1aae4dc2789b27a5a49a89f0d6184498510e61b442cd31dc2254712914114653c9a95315e234879130a2458d32f456c55caf5cd5912508917929c518a3a5e4cc4e9711594d4b7a4614414692a16044a8a229654f42bc6d1534a44789313627cd9))
(br 83
(br 163
(k 7 19 0x3a9390b0c627c9b8a29270fa5bcae9592ae4a52309124c998a30a508c81855891a4e40c998b492358c49499a964f449d2912908d48c518910ea438668b24484e8a533c48c23cbd0b624c5186e1224d8998448a52743f89114626d2b)
(k 8 26 0x911894f4a0943049494da99f1232c22b245943126679031274dc5049ea6624aa48a0a121122943293d0d22b23a88d10b26e4bd9f09e886ae879122425211492043582242a8a1212a294924a6c83b93d4d448c48c7b0ce1543a83294a33c9d13726c0ee224c8859514a49212ca0ec678cd13624c9aa2210214aa192724a48c5854113d1d52913d14a1ec57ca34ac2ba13622c651426689d2224a4248528e207eaa8529321b29a8678d62056912924a554a29592820ce55c3183128a4dc4e8cf2946684e92f364504365234f422c9392613d48c9282a94a9a89e9331b29583e92325e33c66a2255824c55c97916ad8670892c291897b0a1163589183d8d624ec493a10251855d234ac50c17c9592f3221649b8cd2ce28c9288124e5649aa8a5949494b2926c89a8a2ac24449b8a5a56564ab949242504525550ea0790fd0b10b28420ca55a4bd))
(k 7 26 0x4e814c9d0a09292243895e328370ee1569289b06a1143a89191a15b1d49297a0bd4a48f2aa18528649c4591327466875146114aa8672b29e8918fe0ee55cb39470a25d4699592aa0dc2386742c0d32ee55c4385528e2acbd2849313e242494468358ee43c89832a5251ccf0551561b44f90609d2242e8452aa4d4478cf1f42246684906222c3f8d326a4245e89b10924c245471061844f8a313a33ca5))))
(br 102
(br 108
(k 8 22 0x15d232bc4dc54d3512e49c4ad2f2cc4bc4a89b2c65646789310e538850b312f2f4ab12b444246aab120b34ad6512b08a4c8979275dc15e978d225e4acc4a8e1312850b03ba6a4ac53d5325e23c4d89a86730a144ae95928a888850ca5249e8599120b35455b146284a390b1164889889b8aa97d1420cc32aa629c3186f13226285a46135544b095d2aa5143095909b644ca8894941d46905394729e4f5235a4494644452d25f589151151495650a11695652f1591062ac2889aa7a494988a32ca132978b31269382cea995629c859654acad025cad2c2ba86930e1ecad8792125250f)
(br 135
(k 4 8 0xad25e40c559490f2424cf)
(br 103
(k 7 25 0x25a8e44c48c5042b9122829e842a8e26e3a9771414bc6245926a282195310ee594cc979034965224c8a4a5684a8a52cc266a092628ea485689914929cab09295a4d82d2a08a52aa568aaae26243d8579512ca1a5531164242c8818ce15a282449432062ac5946721222d2f0a526ca4a4208714f25c2c8612f24bc4089b2b4b882465695e4c8b197127a194a192f0ea349690f285911)
(br 63
(k 4 13 0x2286910a40c9191129cb188f14226ca990b)
(br 65
(k 7 30 0x14742c635232240c90906a5642252f0ee2b49a93d146244554971322462565e96e14a51d0309184b25649cbc90926a1349e96551c4c87d12e44cc087712621897a920792247b29c294ab2222cc1472244888b12e2ac5694a5084b91e15a4a851cb72b24243c9252222842686115624c9b)
(k 8 29 0x9b14221456c53844965266958810972ca0ad42c9b8792247512514e284b393725649c6b0a72662552f04b1323d8b98ce12b28234c3294e56cb8892ac619c3c90929424a3b83b12a5a55311e2564d95e27a55d3507b10e818569332dc2dc3297311e28c4d8790d61d450933244a4898a220852dcb99490652444789b0f24cc368731464c4288a112ea38294a718455413256a165149e8650f623c4a89b0ce2943a9852d20d289892a6251c50898a4e4d4a49090f24449303494e2944b95606725616407949c9292b51c892de2560f2625472264449aaa228424c958754243b94e112ad895a6625eac9491225e827a9594e204b98bd2fe5c4a991126a14ea48498f22b4b3))))))
(br 103
(br 70
(k 6 26 0x2bca50579230625e4a88695fc2a84d8712643b90325a14eb88a896136448d630b32542b2a08430ce1d4b29330aa4bc859790624b5250c22148995a14a4188993a2ac87947)
(br 86
(k 8 24 0xb7a8225e44d6925226cb994f0654dc25c5b25a1129193510316420643c970de4cc9b8a712a26c99129204b709726e2428194728634c879630b24d48592555c34c9485993240c1e8510b2184448370b625c770d31cc15c25d430b6164078988ce6141d8a0a42282928505332d21d44a9452ae48c651334d4242449232526452f1230875049901483d2249a9252865a55509905b29c9488729e4dd2d2bc15e4b4aaa82242819312f21d4928331374a487947226498579891612464c4a294f2d21853520642c195290a22ae42c4787d1064a49ba5a2529791321e51c429b21292bc2c86f10e20c2bc5b0af48c20c9196e4d44c837ae604495e265410ea5f49693527aab85792615e4dcd909f08511218c4192d15c3b89325c2643314315748c538d329e8594708544c2cc5121e18559)
(k 6 18 0x195551770a514e13e2941e4754dc20d5715148c9d1631375543e87b2ee09d1066c9370de3b827cd929ca093234c3647f2cc2c94716e43c08326cb70ea0f43397f0a6134389630ca2acaa89f11e25485)))
(br 76
(k 1 0 0x0)
(br 77
(k 1 1 0xa1)
(br 63
(k 6 19 0x44942958ada9e5049785f22612b2843996621e53cad89d2144b887afe142b1829ca1234284952aa23c4990b)
(br 94
(br 83
(br 86
(k 7 22 0x12d1452342b931126184d92425acb292f116226a0812d2324ea3858c852ea1949992d24a4d4989234a41242249711a4b50b1290dc48c4288b25224c871290ea2a8408652e255c9a9452821634a47129448c4b94114b2824589b95e0cc8992f26aac84bcd92521d4a3)
(k 8 25 0x10226e594459031650e26c8b091a624bbac625252d111295fca0820d23292504b2846a064b49ba8e04b8f2674b29450ee555612521a44a85f42c51c408a12921a494a6612e0ee3a9290d22cd97048d3721259cadaa252440ca0a8a246a194b10b55c48d3315949c424a095f28649c4cca1833ac6858b18f228e4eac2484888a089296528210691903266b190b4a45551315121c5dc4948336442caf2242462120862f912a383732e364998b31462522a91315e9782348325e42ca893513a294998b09110f64c4a093506c9064e95114a4cc5789612ecb83c8ea284ac8955c420c28a448515852de5047b14a03755d0b262b18a89452162949b95e2ca28d2f12f0ce2f8919291422543a94125e598599314cc26628c4192357c8590e2162cc99a4e08521c2f812c832241594b1314cc4786b0d918c5192751d2b))
(br 89
(k 8 21 0x26e95891098a522544688913520c4b93a2aa4985a4892b416524a4489314f4ac96a5214a9194d2224d41e9452e2554490c6a5297824955352a48b1ab2256848aa80ce4a8ea978a324e5dc2a24e847a56185350675342552312f2925340e2aaa6a49cd28950674ac288bb8716442ad7d24412554c5bd2f126aa92e4a422448c971564b4a888f12625e48848a52568aa97115a61cc48a324e2e24b92b20c4dc9491324e28c998389265bcac8971554bc308890711125694d594d9)
(k 8 31 0xa310b25c0af24c518712ce61c4092f0931d4418290d29488584b9462449788d36425212625cc287656421569141294af1b244825cd951c554b09712a21444953514a5a4ac94128ebb9132b4126518be0a33643186f22622c3888114225a4692f282146b4838ab251c2f88f2121e40a4890a32444dc89a6a07542c8314a9189190927428d4d010cd90691ac9395a2242b94d0974c4364468a310223844a1e1164184494a4ac5044495710e59c22d770935344b8de2bc25c5091e0aa4e8448be5585f5250ad42c4890f12649c898564989690520cc458810ca568a895615115e4cc488852b46928223c28a4617c5294d2225243c84b93a4249504ba5217c2984d092164928a512222ca486521223c1469491322220c8590924c358891ec2742756514a2b4da850aa265403b294896141a8450aa2144253528a494898958be252269712aa254b7)))
(k 7 32 0x5793d11621c4082842695b2dc9d10320c2856321e5440a25085f0a12749890325e67cd88672b22cccd92d0e658c4ac5295e14243850ace25d29089050a5e4ad3d1f4aa89582bcc696e4c44ba5244c4a4710b21125385b92f1d429d59087a52244899451a4565352b42745b8592fe16648a2213a2248d13712b28a13488a7a478579490b74cc950ad18401d90a948510f20943e91126a194a127a1d4bf8c692e5c4aa8951ac4990b)))))))))
(br 114
(k 6 31 0x4a452c4887b2b24cc3f9530a21f4a6896851252565112d44b89b2621743a937256599450f2204448ab16e29424e8c99e29c6a8c9)
(br 95
(br 108
(br 137
(br 136
(k 8 21 0x15727257ca28c982aeb4a5e5dc990b349c3c9355542cd3303f89b2ee1e49c9664dc9113528a154428d5614169554438932de4f4998951362449b8af25c5913911a4ac6a8bd0f642cb789b1164182544ead249c3d8d52662445e94e12e49c9c92b22e4cc9e9920b8b4a54cd59691941aa9cafa988578110fa2661264c9452cc5543f9390c41089c9754c429c399332622dc7b09d1342dc4c4bd30a1eca28b21663083c9aa0d24683e8a728a64a5a0b495e4c97134a644be85507d4b43088719223445c590a21cc489732ec4f49585789594f64c595572a6aa8a2ad22aeae84592b67c5bd7b09149c4ac3a89924e45cab92f4b42f58d048a7a49caeafe0731fcb308727a5ccb789125e53c3a8b32ee214639761764ad3108ba7a6a829c29d6f0c621c4c90b1532e22644388b2f42bc5f22e65c29cbb18ea28d532523)
(br 154
(k 8 27 0x5f5511326542be43c3d8c245459899564618af03a84d584d08a48695f457d711b90d4368dc8a209a524a1a2a1495f5811513722c88a8ca2be5cc9b94f37a4bc9991713a2643cb4a0f648c5399222a2cd392442b24889b0d2544428951aa2dc4c9a110415f49cc38b30c9a46a8897a9240c9c933244189955542542ccad4b42a25e89925a2ec6a8c912a84828a56aa2b48598352469632a64dd232925541dc41097174bf93d0975a4d88619321324b48b9252cd510929669981d5a1584ca84c95f286244598974243685b89714e45c46a7212e648c09aa50849d6328a28a2b4a885dd6354c95abe2a66a86aa1e2de49cac98d2162eca8a9216f57c8aa862a26c4bc89d16e354538a894928a565630932ded289b1516e45d8a14dd31)
(k 8 35 0x7528a26215548cbf9a529e684b59490ca57c9ba8a1555257d123262a997a28aca8a2a5a26250d61159494b484dc4dd6f21e989aa0bea6e98a7204caaa4897f24e16e878612d2654328792c225e9b8ac8d550ca4a2a292554555430914e44395f12354c9296912f262585156345158317506a9325a4b8a462249c9092922dc42945131194aa8ad13a60457d614f44242144c8568994543287d15535491112524b491a17a9982645156319149496971564aaaa2132c4817a355592c2604912a25a56505386f27a4e4454991364892d13a144929492d22b4c90b8a6225aca8ad13a1b43d88d28a4944298924621c4950912e60ca89421222721664e49113a5cc4b92b2f45d92d0ad3242ccaf0a2aa2b48d5091a7a50a2e25e22a648d52d207d12e649420a13553105689713149cc391729e4ad5f2f453caf8aa9329189c89913935448cbd2ca968489315450b)))
(br 129
(k 7 20 0x6d14f48c948bd05a50f1d4244992e242c4382852530c9c85c4ad2f53109d262ac81424896d2922541a8974c49c955192a2861a322e2325110ad2e25943e929222554428d51922345449892315a244638b726e1e4a12b22f85e89795a5144390b2c2464aa95f2ca5346a88d2da324919594544445692929c44489)
(br 133
(br 97
(k 7 19 0x17a5245b88515e1344c49511a14f51c9592e1422f84baaa18455511197125262a392924e5644ad110c216e48a4616f296554950a220c5b94924a9c8254af16d2845b9292225244446724a20d2d0691aa20c4689912a262369361232651509716d2725087f10626cc9)
(k 8 23 0x244b984a4a126c5255f2560aaa665cc4eada57c24d7f5342142b4932aa5a4959122aa1851512d25c49d231230a14c4569111161265d92a0330d62f8979234942455912551448cd18198b64a8a693626212d4c57311a5fc9304329e4c54915f15348d1109692626c97b1645c24e4c44322e9595e2fe0cc26221955246086ac94f25257891b6e2664a44d09a89b4c4a2a4a0af95e9889b24c4c49494d544c38c709b59c4cd170911442b4610a6a1817a988bb30e4b495a4e17722251c5cd2d4c4a285dd310c4468c92aa2629598722e5786118c2b425248c8a94510a5544586511a569224b417a9892d2744d859c8710a184459512b21a5690f6095244971271363e89897645c83))
(br 139
(k 8 23 0x9a82f83e9124694912e2cc2292f13944425c99ace1ec9289988d16359ca39770d55fc4194b1490b352c9c9691922254314316320c3d97948c9692549c2a250cb392b2d2a28b72e652cb197f10a144928611a450c11aa6935252143284d524a524888b293310660d6725a938570f6438b094328e6b44b9690f6624c592f2d6444a89672e64dca5ab225625e50850a965249997714750c2081ecbf942525630af12e5e858d231844a45797725a50c429590a220c928da28a8889994b22250c5e96749c11e2749109593227458d0f122508254912f4184544bd5842c6509aa296889666182c89584c96610d510ae132a38a4ae224c3283e9762bcb68ab0831224e8919120d24649512929a5b41f44688912248d512842745099224617a598a118419248c5d96d252508951aac08244bd12b5142552d0854a49e89d091324234a11475256142428648c254a495e4ac912d24dd15)
(br 132
(k 7 27 0x4655111217a17aa58b72a22244d87d4c42752912323425c4c4830832444488d2644a55d0bd5944d5552c211a508959920954c44c54f2c2a68a8ab21429e92d0a11235cca6a8e246978979315b44bd4909d25224a50ace29a296988b709a1ecb69772922256b)
(k 8 29 0x12e4984c93649458d2927a15c9997f2ce5454b29e25e3d8830e6252438a59aa099354a395113a66c3d92f12a91848d7729251c9296726e5ac97bae16e4cc3db7a2463589892302652358cb58a10794c4d191927212a4e9290f65b49109154c20c4a96d29254c9c8bb62c24c1fb2e0559228a94b59c1d458d3526c2965dc912a628537098a6648cacb7a10e2ec4db0e246a385da5e4b52717f1292b22c6919151662c6bb8b7129246de8acb3224ac386aa624b52712351c48d7358409d4d4919292fe12e6a8834c4929374ac26a5092930e49c8c87f09715c33891a8e28e49d2f085164348a8850a5e5b84c9222e653c9a9315240be5091a0852dc4690612d1d4a689d0aa26cac8990c61a49513110a5643f85712e26296867106308544b32ce134468850b324451c512f4c3))))))
(br 106
(br 138
(k 6 26 0x1223221761e42ca8248d130fe15e9389712729c635590af1348c81543c8911328592326e55c44d0348440c510b18672946112f18760489156648851412d4504bd0fa544b0931)
(br 100
(k 7 22 0x3f92d29c295290a230cb682aa925c4888445232444448908926d0b1065349b852417d2925a4ad270c342ca088326e8b84985d94a878a093d0af9414cd4d22e144b489a93d2ae57ca99590a25958909142c57d210a0a7a918b988944424cc344c28412230c909232962954f25a8590f1064dc8b88925c44d09)
(k 8 33 0x42c12e44d0b08595f0ea5a442d2d26e98903444469514e44e5471694d4a0898a92282ac8858f2139554bf9432e251ca592b2a2504b4a9a1510be8595512e524819372824c86d053a164b4a89372825281d5312b233814e29e8992f24e30cac8a54850b2c69180d32849194e4b50b2b25249b96328e948498a720c2acbb21e28e25a94a1221e5984993326e50c958b30f22bc8890924629d190a49762824c8592f2292948a889a15e5993d2661d42f93722626c4b8c30d21e450a2e02f4970b724529085294498954244254909914a2ec50973292988262509228893727a262538889274cc4c49b0afa7a4e4ab86317a5948b850ad24cc398931362ccb190f29a2944ca2640c89)))
(br 132
(k 7 33 0x1760488a10fc0d88d05a9786310e13a289550975142952730230c4d5170a5115134f429a9e8975849288ba462f4c9166484988850f2224a88112428225432ce4b44994b594bd03297a509952ea13a9a85eb222ae30a1e44c82254119452848ca128e324ac8852e2928a0a6224aba8929262ca30ca387b4d4bd25a878508fa16548cbb14e94895)
(br 100
(br 137
(br 133
(k 8 23 0x50a5e2949c850a8613d1365ccd593525e5bd7753c958a79391365553325ca2850ca70b7aaa5dcb095314553c53d3d14a49457d4312f4e4970af49d690c9893a8aaf893afe5ccbd83e94f4bc5156f2562225dc5696154c64d430692949296326a9181f55531c514aaa2e1394855901151124eb496330233ab09350f22f42852d2e225a2a933242a484849732e132538ad17a2d6639332aaa089094515e2943789b2442bc50c9ea4228248899a924e515)
(br 139
(k 7 25 0xaa8184a28925f5410af44425c22c4cd4126a4454d2840de26c459752e258488a9a49c5e8a56842958d24a5644cd490a565c2f8498bb2b265c4454530e15cc697924a1a48909d28a1d49592524e5acb1b2626a4e4889554b411299b0a282c18a69352b2b4923)
(br 138
(k 7 27 0x21e14d15f0b253a5e2b43184cb2a5c45345729254c31d8312f50c55c5795f4cc24c53aaa4954110f21c6f49797615e4dd2309d0934d42f8a73120a52745383a22cd196f2aa122579232f415e275d7136524539590f22956903d0ee908a18ea0af26aa69832e250c438bd05e8a715a2952f13a60ca994324a43d412425253909d10e1ec6195912e1644d92315a2f4510ca89130657c568de94e184a28c710e26ca1887a6654c90a8252489)
(k 8 36 0x9785d82b8274a114ebb95333e0fcc48a6a4625a5da2214eb49431d4485411a50a7087112a089d4f42894a2664b497b0a1032425c54d21e2eca08ad2c650c528aa0c8a6e48ca08a0b6e888919762f6d394318e49cab98711643cb192d25654c978a6ae20d1a22585332de4ac5d9432a661cb188b25a43da11112f425cb59432c64ac879872ae49d9313d614528ad2f25a5450a294d28297a722e62724b85788a49c9098915a4cc07e5dd732ec28a55c938ad4f5611215a42096d0aa5055524a1554cc111274a0a6622c638bb3064949b92728654caaaee05692e4e94d64c44585088a66538a68a55bc505652465a5351415641ec4dcaf94a504294584b29631271445d82950f1769ea6abb85291212d4d5750528c2b4921169444aa94513549549))))
(br 97
(k 7 17 0x12e10b2529293a05f5b49905f53412e9291a4f45051511524413a4b82a942a489b02bd151ac4e82f9262824a5252b43d8308a083a95e1dcb192724c4e87b093244a502163085117c7d24a5042a90313a2447f12113a24483)
(br 147
(k 7 22 0x14a8588a88307b2f453826a16292a593724626e3b89195e0ee3e891aca48842d476f4968b694506e4f4998510a514d4d54914e48c1ed7526e22e51d252ca508858aea2a48d550a129e4cc22e50a1e20c9b899a5645491b122662bcad1550a557cc093929661cb5891ad254c11657a9e2ee4da4222e8c829e85a462a65794913659c9593726a53511)
(br 135
(k 4 11 0x51d37048a92494290ea24c2f98724607e5d8a1)
(br 62
(k 6 20 0x25a27453c908292908b4a224cc2da90945135266539495dc4a46314aa78b9a5a859672ae14953d371234ac4cd172bc1891854930a4acac92358c2bd4d12909945d19)
(k 8 25 0x8a8b0a2e08942c99925312534dc853d0b29a5fca494363cb99592f445d8110b122cc88583748c216b19334ac2f5651470914555715a09342c928b99494cca1025d252f4670b1a1650c959472664dc3a9654b452c9594327ab8824a25e4ea2aa089ba4650c998ad25a5244b4a140c4dc216b497709324a59c8ba2aa082f9421223a8929232a65853309aa822f45685930624ca195f2c255c9696928e4aca7034a4a4dd592fe135244ac97f25a595490a0a4651d191372f61ec2f98b17654cab92f22e59d1117b26654d3d1190c61128889b044a4617c4b8909232f44e8b4a5214e5a4a293506348ca50a1134484911692ca4d4929455050b1695242aa91a6e2d248d2b09aa225259329aa784d54512313525e8184d2fea088ba92122ac88594f51c5153d23253448d2958caf))))))
(br 138
(k 2 3 0x244818c3)
(br 68
(k 7 26 0x11342c4cc8982bc4e94b20648a9a6145149912b48c598508b50ea255690af29c5158914d246b982449d28a2bc3a8e68891915a58c4854702bc48a161ccc6885a0629d112ea484a89232822b4b194724a9883495128e5284cc339470e64bd210c220c489032c62bd6521e5642842851726e4948792b2064c529)
(k 8 34 0x4e4284a895f20634c458850ce2265a9292ce52c4185dc970a14c49492224e35969097142618a29412fe4c43089896a4ad230950832464c4c30ea272488352741169394e2725e4b4883252264555271691d42457524a4c4428a748417c25c912bc569631b51a50b18d25249c9b9252a2528b306145145926a898d313909d2269885f206b889ca424b42452f09130c338858c34ac274af09ca16264a494b49c1229c96612d15e9894e888a79314a4694da94a2b4aa888a4658d330b30af0970b28996716d30ca5a7248cb48832aa565170910ea44d6509124a30c5394951c87825d1715e1868184d2d253412650835082134598ad2ca4452925648d19)))))))
(br 86
(br 108
(br 100
(k 8 25 0xa489a99a1f44e44e42724bac266866a2e19e2a8938da224149454a194727a45ca592d5c44488321eac8195710c62649685525651c44d170af49c4493713e398928fa388a482a95e27c668ab0da194a114546433481a521151c46795528a53c478410421b46694b23227ca390f11254c8184494f19e1b466ac21429490e1591432266687d13e4649484190e5157111e18421c8914427a89843843a4e4548792519a3892b14f24e50889a8a14e8c889a6e918a792705649742d132d215925caaa5e4a4a593723219e8785a4a4957564a38cd156594ca89f2564cc349292328a88a90b40c9b)
(br 133
(k 7 26 0x1060714d4bf97713558c4d52b2ba28a9692f44ca3a464e4a492912d18425cacabe25a938669421632ba5449494f48c48c97a5617aaf9594c449d1505452322a52430a261ac9887d22e51c565432be4a4c70399230734c438838aaa57c16ea895f21c66a260e25792933c17a28861262478989360a348d4b)
(br 80
(k 6 26 0x1031d4918ab88986d2461d4498772a621cb48b72641e46525a16e5d8898ae26257816e4ca6221c948be22642897ab645c2ecc091a2cd3507525c48889)
(br 87
(k 6 26 0x22a254910ea0849392d17612e26a02f47544c8a91a2442a8452ee19e9785e8f21a55924a0752326227c3589b1663891928e4a444ccd)
(br 70
(k 7 21 0x2b21c44d45e8458458a1aa24392b12e38a4626a1c4aba6e1596445504b56122aac9492be24c4793712e3082b9150f21949c9492be4880e291ae297a262ac8194b23205245144c674488690f225c5589f1c431c610cf4dd350bb4bc4794722e8784b83a8e22444794b21e3e81c433d0f0aa52c55a6a2449b)
(br 140
(k 5 21 0x28e1474c4cd24e50c9192d2724f4a497d2a2244bb8852ca25443d4f0cd45caa945)
(br 150
(k 6 17 0x24e0bd0714d5511515f42f56114518419ea99331662eccd9275c41cd891352a2b281cc5e92e8b89b44c1d47d13e4bc43d29)
(br 135
(k 8 28 0x66818c2cc3b88f256988c885211297865272668710cd2dcaa9650fa3a84a46443c97d29e654bb95312a25cac8872b6604329393345b9651d49b0b3252678911760b71312cc4d48318153c9c92225c459a111e5e85255927253c3288f10e20c122554bd2ca1144d86918e334ca98319e5a4b093327a13a9ca6a8981535f4aa96913689a6a4a4c486393e51c3eaa212f04f5134bc9592920620c49840d3515956d475a426cb3246988bb0872f413a9792309f4ac145a5166136d88bb17a49c9c9756e44bda1031c9b2269a8bb2b2334c19575f45d59105517a26ca8929244c4848aa6594545552642f517)
(k 8 28 0x2460e64ac5993916f4bcaa84b85e89928a5c4aaaa22143e9632ca12e3886393a2ca4585eac217a22c6114e26a2f4b315722e132989769181a4bd22e1e41688f13a1ac9989314e194bb85725e48a2626c264ab02893113e4bca19472c6514999570420c43090313105392e26c9992f0f23891512a6a4bc86113e4c8dc9672e22ccad92b2ac24681945694aa891ab2262a4889ac224535272668594aa8898f2624bb92f13e91a4e26a0993351752c1374c4dc99110a5c4c099524a594b08910d2668cf05389110e33d0348c5d8bd24e2cc5855925653d29)))))))))
(br 152
(k 4 14 0x2068a9712e6694ca9272fa254978b525a56519)
(br 72
(k 5 18 0x9315e5d49793d2ca4a48a90306a2244289508924e4dcba98527a2cc429232324a5211024d44e8b5)
(br 100
(br 137
(br 144
(k 8 25 0x16aa185783aae25ccb28bd2aa919532564942a82f6859556344d88950448ca18875dc11285ab22be504930a731c24c50d2349c5f452a7227233c9395518e64d4909e96537e67a6e16950c5c53d1695044994927240d150c492b42c455592925c49c937115286a088755c29e50c690f24e469941366524aa8534cc0858823a8499571843683097129c1d5531120f45aa7a564225431275244b56910e4dc7d053c4baca2d4b991510257891aae15e958a124a0692bca1a66142b497d27221655c49a8215e59537206524cd)
(br 156
(k 8 23 0x266979811732e222ea093d26e4b4c1899ac267815e9b93d28653cca9af33260c1c8a517a5c4cf5bca9925069aee334a28a51610822643888d33d3512f2e2654be9032ae60ca09252a64d56901595045a9452bccf2b655c148578812f41c49927a9785c47154c6048928613a4d52b097a82879252928a89a94514a5a4a11a13025dc5dd2f1262aa508a7ab612e638979812664ad571616145dc524cf3424f57115b49c25c54d7128233cb09271532052d0b892b25eab8d34550b)
(br 58
(k 1 0 0x0)
(br 160
(br 133
(k 7 23 0x4ccaa88b1265249295909b55c2f8c319a20495a2e54c13296a46294564b997d1162648b8cd1125ecb89551335245acb3a8a55c498528cf56d2f09a9454bd811870de584b394322e4acbd9632ae13a99abe1454bc4984d8bd55ca983784ba869289789324a2b8b393319c50d2315717a63a2a14556cc69632a6524c093309b55c5e94224656d4f)
(k 8 24 0x6351525a4cc3c8c30e61ac3688d0972741ad7709993a1a61264d8c315e4bc388c70ae15e31a6694e8a812630a2a4ccb28af0e234ca50a54b5350265150e25252f0c655c929b12864ac9684c84d93a9994f5c412ecb96724a4ac2f8a514e53c870b493d0622743f0c25dc8912d04395e8aa462ae12e24d3314a8b81acaf04a31c4544125648c6992d22e5e86185a91215c5386324a21ca29611364ac9691720461c25c0e4b18e215e9ea5e21c478208af24c0a550c438e28189bb0627aad84b912206a994f09715e31d4512f0d24e821caf18e9185dc3c8e24dc4ea660aa92532ab1943454669832a6224ad88729e59c4bd45266408a28bd27a8b8ad8da86d4f4b29350f20e4928554b42ce4d4ca981020a5ea2a5a33459d6312d50cc1849897a868a88aaa60a51dc348cd07740d3311509b4b58712f1635253710331c34c5a8a545c56d2306b1a65e8c267826c699374cca1))
(k 7 20 0xb516325a24abeb421c4ba84cd81634565551710e44e885aca13745db108b8ad99e60c6135e334c687136a0c53511726a9e8a29813522d46695914e33d990b889d102154328cd18479030a6a102b88d4a4a285690cf27a5949390f2a645c498a99162a6d08af09e8794b487a660c45c4cd0aa2242bc459424dca510b1024cd15)))))
(br 133
(br 102
(k 8 29 0x8133c8a93d26a5144b8a51250978b0a4a8185b28a4f44980ea9619ed58d31842644093d0c49c88aa6a2c69991715e25c19e578931062092b50418e4494222ac28b88a78a3a0655cae9330c6a094b12b58455cae94b266b28a5a2e28471095a520c253a4622abb853a4e14355450c59585294594be941106c58a196a14a4d8a1a4a2b648ca59a12e250cbeaee29e6797322a19d210cf12912155c8a890a4628eb2815ea199e484c195b18ea094e204b98a18930312bcc08a1aca4a49b14359d59)
(k 8 28 0x29649c9184da821125085394153c698a0a562563c8b08e2528812e20a1246ada4215730e1a4b0a4201894e91b524ac56d6f20605a51d5d13d33cb19331364d4be85282f8826054512b2b64b5391176444aca18a0844a42a786793619eb190331a5e4b292d2460ea52a4a282224958e21162669293528645caa92d142a48c094145429c9582da2a53c91a4e57829ca492b14253c3a8792956715b04d4a753d23256504a48aba8612515f5f490a9e68cbf8330be5248195b33c56d4b25a1424196722a9484ac4994a1c44097118356414a63a5250426d49163302294a28510c231c2d9031262824da2a22a24d2714325626c9d0c759cc3))
(br 144
(k 4 13 0x34c4cc9795e4b4a594e25c9b95312626c308c3)
(br 129
(k 7 39 0x4bc919190679714a4ad93524629ca79190b78454408cf0d2c683b0de31cbb95d2aa56c92a9259c1881129628e979730da53c1482d52922450c9792511254ca58e2b186988743c8c809d6348c58c498824cd413349c8454308539193326689b0a72b69a89d504a19490a2a280810821f42890f2a6aba5257d6302951524c91a6e4cc9a93925e275910a7a82494ab89329254cb993928657c27d292ce43d61044a52508c3)
(k 8 27 0x8a8a09732fa6142e64cd4106799a28c3a9360c2b0849ae2ad94b45c1630ce49a6e25c1dccf0b65848ba5214122e0930ce1bc9c94956c3e88b29625c9b0ea514cd322066b886b4bc1552e23b8a528e282579391414a48c88917a19a50ac615c9e84492922aac84091a292b0a863022d45c5154ac2c2ad8af14250c2252908915e4992b49c22e50c149810da2252715b5043589e92e15e9593a12d33ca589d26e4a483026c2f92626a4ea2e61817ca524e2043592b2ee19a44a9e0bd4dcb292d3025845093324e50ca7895a52918a7)))))
(k 7 31 0x13229c679772fa5549592f5048b94929e58458cbbae260430c8b97a5942e25ea4e2040999231a649ca516a5a51311317c3683a8b52d24b94725e2824a4224bd16e31c42cbb0ea214a59272aa464969753265a4c289496aa789b26e5085091340c5991519e29c3ea4215545cb894f14e2048a927242ac935)))))
(br 135
(br 90
(k 4 12 0x2f4604d54a4a11865cc5d92b25a26c8a8cf)
(br 155
(k 7 27 0x24cbd364968d54bc3e9952ca4cc9e94f24e4e403c919354a10a124cca9250ce1d44bc8122a33ccd4a4a68d326a2ec26da10cf2742ed510949132f44f95112a4d40ce464359311422dc999b227ccd07526c3d8d322e48866a82234a28a5)
(br 108
(br 106
(k 7 24 0x4a84ba621f44f9611172843344fac65449689904ac9726a4a4bf84f2724f4aca964b4a79530aa20cc3850ac6618418a88cd2aa1f50912f2a66193319c30c4bc9498b26a5fc4093929e6689f0e64b44ca4e19a424a788f1061cc3ba2617a4649693329a584a89291e42848989c99a5b821293932254bb)
(br 94
(k 8 24 0x471329797710624e4aa62624a997f29e23c3b88107325e19c49c930ee12a4888f0cd4a4558b75c45249a93127252c999290964b4a792e2620e6254429632aa26289a5e53cc488a26a19a3db421092542a95329a23c9a8710ab25e488418b71ed8107715b226a9aa22a2244938cd45c33424eb69812e24b49a94909e61c9c8cba2697832b122b62294f2a22f81c49109949c9684e8e617c274650de6043344488f2ac5450912eb285bd092c654cac91329e4d4389870834c44888c92b49cc3)
(k 8 33 0x53c42824cc305d25c189570ee1cc5b8aa8619091c4559322561e44d9024e86108313a4880ce45c308ea9a88109b1e49504a9132b65e4bb98924a554978f2604a49912e20c4b49090c212e388552320ea2888a8ca252b289a8ba2528b89a90a1f4cd11213507e20c3793d30654c488271321441b84a5174ac2784730e292494b72c66187f13d06b2dc9f0cd2c62e849a26256ad832e948952ee24c4c86f30cad8f609f4a52709755c3b9421632b2524489862b253c990992543c8892120952653107956d4d09915914d26a53d0949cab95108e1dcbb)))
(k 8 30 0x970c31765cc1cc950fa4f5090958c29190b7a2e9586f08d5fcbb2ae5cca7a1225c6a8a792b44c9e87d2845b83991933c4d8594a9ab66682845294f11e28c2a85285e94216e92897131114358551762144f84e55b2a61449396129e6a86a9329485285d8a512e5eaa20a556c930e225424a4b8a527430293a2625ea4891ae60cd6045353110a5845dd41066ab6515170bd4a42a99e848848cd1f4173424899493353d08ba124d93322402347724e20c69ab610294a1212b12a5250929e44cab86e21247897ae619c5b8972f42853317716e19c4b9734d42f4c327a48915))))
(br 79
(k 4 13 0x9987529a54467a221e4849231762644e915)
(br 144
(k 5 12 0x28511212554bd11133ca48790b54e44453d0bb2226a915)
(br 139
(br 108
(k 8 23 0x751260f2489561025089cab266848a4e14289850a120aeb88939061ec6188985e89a986959450fa1aab1a5a26e44c48895963334a6855a86338cf042a6e5d8668419aa4f4a68b728a15c88825d13156424a193d15e2849131226a5143b8730418be1fca5ac6274e38a5b5e16ecb89aafe50c9e91330c52d2709495130c1fc66ac61dc9e927226102b08792222ad71030c8358d590974cc1328999e0f62545e8d52ec2f45daee91849c8319a25cb887d0955d4272669aa19a4e4af11122416352d2b286254b994d25a4f4a486f2c2244bb86aa4e4dca116e1064b5090952124443e8cd5146789b8a12ed19)
(k 8 32 0x16d444910ce50c898952aa2522962a217c918a10ca899734442845519a1423a8558a12262ec968551fcb297a065ca092d26eb197f2e25551128aadab22f252466889a72102ac88d0aa1f4890931131122ed110ea5784a47926c2846680a4244bb56c959892ba30d112720bd48d7f0488c315e5ea86595270284bb0825b4429552b217ca285d95e52cb2a225cc3e89b34c2bccf14a2720892846245189d08212c469430ee049232398d31542461bc732041bc6712752c4a4af11e5d8c30a193507b4ac1791924e4bc544830834a447976488918f20ea4b8285632ac0e61dc2f897186ada5a176284328792322344b932099284931434e42641949792d56ccf2f448d732aa84812f2aa4e4891cc4a94925a26d092862d42f84494a5cc9b8af2264cc6191119a6a8948949229e915))
(k 8 22 0x9584996a594c48b712e19c538c31aa999710d530a5f4988c31a65c43f9872de56d392d25549686a869a664acaaa5e48c26e4b4bd0ee25a998a70ce17a579650fa1320a15dc214a715e5e83988e1bc48d6930a122a88672aa8484249892f2ae5e8a534c9e9760b296f48c4697a444cf22a07355caf92f1590bd44537137081048aaa5e92e0b712e619321225784194e1064486193a2ae12e244ab97a958668c31bc25e959372c24f4989350ae1ecb885e90239a46075544979272921449b9092842844488f12626c978af2e2524d513725669c4c9593065a4b889b1aa5843388326a1ec61a7224e424cf0a999b26e4f42b84e89933cc48419aa9189b8ce1aa284339971364dd2d25e19a24c264cf1aa4b45789b2224bd352ee4e56311119e1dc329770ae4bc33d3517a354498af2ecd9)))))))))
(br 99
(br 102
(k 1 0 0x0)
(br 137
(br 103
(k 1 0 0x0)
(br 95
(br 112
(k 1 0 0x0)
(br 108
(br 62
(k 8 32 0xda124428752642645f12e2243084c8f2194508ac8a224c2e88d13727e58c5555921e6a8468d558418d890450c26482621c41a93f1065844ba46b882a5232a21324aab227e2f8a10ca4ad2d02c53d48ca8aca27a58509099262a484d82b4b112631a324941d44e8a1262234870d51521fc418bb15a1c4b289296112aac85d8732c5171310ca584308a116d2c423d2b19225c2e89891227eb2864a2e19292a1605691649c9292b11e5889709929c4da2a09d08d5545104e8c62344988f10a14e2f95d1314541f96226c54843a4a12e8b898a928e829cbb1061326489b0a12741d41d4a108a4dc469520e22846d22a47505)
(br 84
(k 6 16 0x870a2a461369f8655043a819d411a448d2d05f2da1a5110751364944a89911e4bd310570be48c710870de5082748293524a45c9190e18c5d8830ce3f84c94e1312545e8651312b45084706a1744688f1324b8b1)
(br 77
(k 5 15 0x12f3544689f93227e829422148788323a232648439112621d48919520a92842a2a0990fc95)
(br 57
(k 8 35 0x750ba5892e12e828589aa5bc379590d21e4950aa2ec284254591b43284b8be1441a80849425d9852ba4d4a28975e46a88714125e55d932224e4958750ba1e43495948ca491a0872848c8710d2564a09111161449b8630f29884b91e1aa4486710647448c4789732411a1d43f8872d25b4a49424281f88b24e2342e87111e1dc3c8850964742886d2f48a80825045ed4556c5c4438ae2ae5d93d48c9582852312e5b43495917aa78ada4e262479371312aa2f65ea5e18c2e225ca1176114589272a620ca495911e2f4b686960c0d415d3102f23cb2a3a08905ead9970872ed172b42ec8a85e8954c493)
(k 7 31 0x3b89548c428970f25bc9887f0ea15c1fcd52843391d21c284930c620c20ca713d044238b111e1924643392b23a11c479310ea10e498550be18c418b11441a8438b11b41421648722429c589764542621e43688f2f4288bb11614142cb294f11e43c8b9510f2154144188d24c847ab60aa262478ea10b264ad9420b223c224a10d2648465431425848d0a11c4ad)))))
(br 106
(k 8 27 0x13d2422844bc1f53d2429895513d45c8291d13d2129185392d46412b48444a7a67cae9055941422743791911e24c2a95d2623e8832564e53f0c9232288b992d1b40b15343f95914d4c49c8b511a1d44a9054f48c90317a1764d4b88bd20a57436aca5d4419492123986490e1624fc319052e22345389d4442749b0b99625043287114a55cb696113a23c5e82c4bd26a474aba62525150f213f55455444a22256589231492ca5d91d12d3248b8162212448bb192d3a4e67c8a92328661cc796f0fc2852f0c90a4a4e988aa14a424889212a64ad730954150b)
(br 94
(k 7 30 0x43c2624642c82623c95a1243f8530ba1c41dc9510a0b24991711aa881445dc7923243c8baa222c8f139059465111312221fc9c83a92a2b64c519119234388850978864584a85953449a5a21e849625247305942c4e8991521120a91d53f0962749194320a47456850a2e0b28496310b56cab94f21e464870399122849299221221624c2849710e524c90a14c4424990972a44247f10b2744a8732940c92848a9212945491116222c8c95529c32483)
(br 133
(k 7 16 0x48449c4253f284ac826c9d4e43b98f25e2caa082853d2945a45285285545c25c3f0bb5f48a8632e2415490a52925684488294a454918754941c45942e8bb12626ca115349425c6312548c4fd211171d448c529894e42722c4a529222c9095a968284a513617c4bc7d22a48c909535cc26d11)
(k 8 28 0x5548511a12611248c850b2294a19761260a54842c84523aa88fa5943a83992e01c4a55c5511514849aa4a048cbb285510ae5bc3a8a517c4184bca529c2241cd1918c1d446453976348990a52a40da54ca14144148b88b905112ad85f152265490690bb2949d09090514d069414a10ea2ec8b8909352c47d2820990ce1f81f4a70c65349c97b25c1121f8292ec54d0517345c24c8f0611264e94a0970de45c7d126274458832a60da468528ca14e2f8752aa2e69a85290a14a4483ea3214e225214fc176464a110a9185341f97629412e529265242c452a6a414731094453d12d059521282a8850a6a474ca845a2e5888c9120ae42853a062744184ea9256827a5d8fa0da4484b9424843891915a438528a4847a72484554428e656979087464464930a54951504994e2064951525a4448c8a90932849b))))))
(k 1 0 0x0)))
(k 8 31 0x15545d092560bd45c64825509364949112240589b2354909412b28b92920a53d5b2964dc7b151087962a69112128e83658325c2fe94a0615b49d3f0364649121b22eca10d92c41aa6c8ab1092c53f2061b223a4397a1272d2438b12b51729e06aa3a6c9032de56c4c93d25e24c5085526e4ba861271b260c4690312a559091524d82f50f24e4249594320a98850c959272aa6c899143141284368992da214928ad2b25d8770b12f42152927a444a79372629182f52716226cb511d29d19103454bf2762946190b)))
(br 137
(br 95
(br 106
(br 140
(br 118
(k 6 24 0x9f9152464bca09310e64cc8b85aa4e10a53a561b44987f03a9426c86707d2c4458a6a1e20c554b309b47412a6c88511a2d4ac9212665045891727a524af)
(br 142
(k 5 19 0x9884d8af14e1cc42917364b113958422e589662241f4c917615e4a92316a564a6949)
(br 108
(k 8 30 0xb31e4bc94526226d2b2aa0b23f9770c24a87726e24c4784ac49c730e224e9887b0da5dc950fe144308ea272458870870ce1a41e8610e21f4af94e15e1fc339652be13f4bc8a94311e2728b8ea0cea092307322e45962256258598690ce2c49b89b0fe4f44388b1264283f91711e614b893d1230fc8294111614448ca096f1163d895a621664291514e21c21c89071524bb02b87b1124c43396614e5e9060f648c4494110a5c443917292648418bb2823244fc1c43f88b29c3a888ad25dc4fc87164a48538514148b84a8da2e24ac611124548d1712b6878164b12dc12f0aa3aada414a285149693945c458a2a4626c439050a2206c08b22aa4486c4595241d42bc951f410e4145f1492243d8410fa074c90978ea4ad3117143ca1)
(k 8 27 0x29cc29412724ac9f89525e4c48192d17a52428657c5a95b4c414e4dc38955484b293f12a2ca5892b48c57c8f053a62498790a7284cf82697a578c789c9151549b05d95e4c44d88d16a2849f92b29230a3249594e5942857117a888988bb21c164504b12ca5244983a9762f264864b2e1a6bb92f2b24544ca663122ca578a113d4c44d8872064b4a4a9a1920c90fe539422d43384a9761392651513120c5ba0a05da665881e4b156ca49430bb6d42ed5510621c6481974f4b1272c4899ad63125994309ca7ada95e1363f814a7e4151703e962225090af1152724991716e43cc3))))
(br 152
(br 108
(br 94
(k 7 23 0x2c41dc9509620c3f81b4731224e810c9d0f612c848550da43c2f9770e61fcb3058aee1382b88e2aa4484e93714422c6505892a4244e96315548c9a99709d03d2bd0b1554ac9b90f22a5042245110f195270b115e11c9b9320e24384489529c266614510d2194b7)
(br 76
(k 7 24 0x55c1fc388c98fa5385115743c4380bead87b2449a85117643c9593916b54d2710f14e2549a8a9a46104bd88765c5745793f4dc052b4838aee55c3eaf2176448b7a2a17626a4e4af1162248787d19454d2d12b176a083a9424cc4bc6acb492d2562bea49532d60ca9c93349ccb923091a4eac841a6a142b788942c20ced)
(k 8 34 0x88826ca98932fa1ec47a7e1cca487712f5bc9993d554b18d3a3a4d4cb8aaaee11106e1449993d49c328aea5e4753919923a4ad2304eae24183d89329c25541027463142b887d12f1448e92343c2e25787f10f1f4479970ca20c670af14229c8b0a716b2725090e0b88fa4cc1d50b27269cc28692b24749a86d2743292d28248c318832dc49c439232921948794114e4d48e92f0a25d85543a94265c8a93d2e63721412843eae24bd7b0979421d4b793323a3989a87543c5045d1762aa538399622229c923244222438950ca5048903a8fa154848691331cc4788b26a65c2c4224a124407456d2b2664541b88b32e5782252b18c2aa4386322a538449da13ab78488cf942bb83a85887549c5388f10e5d81122c5552863a9970da614a490926a5dc4581ec9e8c31625b88b10e1dc578650ce4883a8e22ee478489762888357c106bc848ade4543e8588af2ed37)))
(br 118
(k 3 5 0x91942504aa8b1)
(br 138
(k 5 11 0x1b907d264488893021322893913747416a4497a34c22541)
(br 133
(k 8 23 0xaf26a122bba2215e1125d4cc93326a88a4e2429689c85926a2bcbd17625a528438892d22d44d92d14e584999352be4e84c8e265c0992ecaf2722723b893a564742bc93a7e23c4e4930af65c1a51114a2dc5e89117322227e5e91214ab796223a27eaa9432a64e4ca858a4e2941f54d10e2dc82ab217a2d41ec44888b360f49690529a5c4b194226452a9210514aa484c95e20ac0857962122888611052f42f4650b14b5090af89695f0af2b29397311d5dd69063424b116e2944445113921c555490b116b424890b1534274589092f44fd051691271620cc2b8a716e67c52a72508425272f207a9e8a51121441892b0c265c438a117a20ca487f26495)
(k 7 27 0x1231dc4992715f32e2aa4ac2f6caa1e574284950a15c4534d31391a491834d735a417ccb9230a25785794d16a22a5e256968918aeaae6252718948411257d2f2c24b4a99715053d053ae643d3526e4745fd3317f2f4b129204da56488a992b16b2449797d24649d39155126ac8448fa1123893719b256a48830bd4741644e97615b1144e8bd2d49a8448aa93d4e44887d2a627a4cd5f09c8ea349352c449d6944448c19d2f05144450d0521e21d09)))))
(br 138
(k 4 11 0x47992264a0a9225e589353425c4b0921)
(br 80
(br 135
(k 5 15 0x2dc4ea0a48c0eab6966192439450d25a4768b126e1f4a68a5)
(br 118
(k 3 5 0x56c96a561a690935)
(br 108
(k 7 16 0x166166225171164bc45cc91711925544c95332a2cc95a7e13f4cca48a4a2e5e4b087f2a62cd050ea28220aa496d26e13d45d3f0578ea5a49588b554655530af1ec2449fa6a9c85789aa7e2743c88b14945c2a87d26657d0b09126a5045388b36a2725884e5556045853d192154cc8790fa9186492312a0921ed392aa5252d)
(k 8 25 0x959390b1145445550aa922498b30ada72b689909983d94d27e9c83d9322ccc48b12d21f5210aa5145556d25e414750919271d40fe1326992d4e4b108b13257c3e87f0ea214a732e27e9790508b24c4a93511714e4cc91139216b08909661174849a9055553d05127a4e848c5eaaa5a49b9ad05517a9589d2c21648912b2225854112b13327a44853a9a2224997112b2cc28a274829332e2e896925a2ccc69412725b4a6a7e2165284892b0f5492c618614e2c57304dc8b0b61347b1221f853a0a2422882bd2107610ca68b10c23a849a6615442ca50931cc22e8585509e414b69490625049990a1334fc459120a50c248449a1629c3989990b2bc588b21051814e42b8a72464488d0aa584024b8a224b4a08c30ea24c58935274c9))))
(br 158
(k 8 29 0xa715e154189990fe214444910a22244e845a9a3e9a92d256427e224a29352664ac969212e2414df9926a549286192a084584895e23c9a8850339224c853936124a084493a6c82b61f4d930a534b4861224b709d2c22e2889661b20be1164841f8512e21262f8fa6a4c909aa22bc89d2862cc17c991815a436448ab2126a694125a588908b8a7e6b430d23091112cc8588d26a43257929a1c4428b713a50cae858ad22cc4c9591d403e922414ab91713656c4388d1264cc388af26aae8b30ca6a490999444a48992d45e42245047b364246224d912223c3189f8beac83e8ea0d92c4b31111222dc328511a42cc83088aaa2ccb192732a5b49688f28a958b893203328aacad20b32ec9683eac61454929a4a88881a50515b21c554630c21431a52d11a162b48578a220a5b86cae21d44c92a2d4a68c92429c83263e9925285c4398ab9622dc2cc992b6ac8750a21669c89110e1b25d94d16a2950f)
(br 144
(k 1 0 0x0)
(br 118
(k 2 3 0x2226c935)
(br 136
(k 8 33 0x1662720eaa294156c3387126e5645647927e3064497d0af5bc858be90e22cd916e0b61ec8592218725a6c89b12d27e8587115e5a48491711258860cb330c0226c84316221c8b9371f42451d095893a16514892e21129c844a5e1128b98d23a4d49ba920469125d8bd0f62cc9a9371b22bc5a8a228a2456505f43a8893644587d0e21a43087912722e48c910872dcc29372d24749507d324b2ada05887513f09aa4e4fd5b11619cb883f21253cc19792de1f4318bca6e29c5ac87364a484691230c49d050d91e5552548b9651922d45f0342aaa8a2aab79352824dccd97f16625abc9171234ac34896a124a8c923a59561023c9122533)
(k 8 28 0xe29f83ea4625a5989a9230c4d90bb0bb0e63887d3126a4489451a14e442579085212a089193f42c245170731661f96213326e9a90b22e2dc3a9391e426a6c836535504245051394bc21d530d95bc8b884a164b4364710fa234234792d25643a8991640b324e4bd41364414bd3425a45b96f22e42c5891215926a55cca9051052444d87d21621c59891a4e4243c9b22464492b145504b49172662dd610a0976a691d0c88b213f4bc9a91d26e49ca9a82282a686cac2112528489925a41647111d1b24dc8f04bd5b2f2a094523a4e4b30911123247d08b9664148e825132104a690b27eb883e8914cd490bb0be9411664149996929a1c4528a0976584895242bcb12e24746490f0ea28861)))))))))
(br 118
(k 8 35 0x2852b13103689695115e2a6b08ea508ad0ad564a4883116292428870b32248b91d1cc4c46914e176848a08aaa8a4d89891d212564a88951f44b4554a48e642438895234d909528a8883294a2a458819cb124629c438a911a4b441857976454328508ea4744490f15a11d28a565552c24b44bc514754c43689512721c5e88d1312c42cd1712f4245848ea1e2be4485455329e5149f90f23a21d2313f12a073254a297a2a51136420c3e94a4e8545454f41350da254a10a1071162aa92b21e48c9d07515c3d8544732f41a44d49d16226d610a12623288e94521c14217a988e6a09b229454a4a0f2176589492d41f4448a515222c4388d2648c921)
(br 112
(k 8 30 0xd824450d6f2c49184ba7e2de508d314a2b82c5571fc57d8b05714a2383b9260431b24b8652725d48794f27e32e2a225c7731e09ca792658c0aa5549e93921e2940f92e5d42180f2c66cc3294329e2b82bb0e0e63f824a56891a72a897f0488b7a72398853641222bac643c6485a9254743645a9052ea5f49285b23a324b186521e1b89f8d920a5a4a69115941646c93d5841cd4955c65c528cb92e2388e92d2c6c1aa616357cb78d5a7e8580972b45a50f2722440d8e650c8593f36414ca929e1fc4c89b14a474c38b521c0c942c4388923a65c8792f5dc2b9873061fc6716e49c53933)
(br 108
(br 78
(br 89
(br 77
(k 6 12 0x12f07d4444144c4751426184bc28aaa25660d2d24a4d4a096208925c99a3a08eaae5b43284b3064b9355bc2c460d334dc4dc93)
(br 97
(k 6 20 0x1c4208b12f64a87d24620c258670de2442a63f8931069385dc710b126a93a4a13549cd5a561572464d495095414258910ce1f4570998fa5b8a28cbaa64151d03a9391221bc5b94115ca115f222244b08a134e48d17)
(k 8 32 0x23a0de1fd2f13d144929172c22568885892a2ca5088883aa3a9882b80665bac63fa46222448508154750621b42c8ab8fe1e49182d09a1dc4787112f1f42e89593118c4d5250634f42144b87f08a23c5105945c16541125474b10879428288e91220a12a4ad554444184ac43cb706a23c590964741952504b1c4224989060ae1749291710a0d4288591d4bd11d14507d1d4c295b2725049283192a2144781f94525e56c8b9372821dc988794d424a2b945474b1292568e61451141e5412621743883a89a932a983b82b8731d52f0934444c51d17a0732464bc8b8ae23c4191122445c950750ba2648b845c732b41d47f1261dc3c96248824c25c752c20ae504a8aa65244891727a4a8990550ea56838857594338488ad1f45950503b086448198ad47458449a4a284af)))
(br 75
(br 152
(k 7 20 0x2ae1951ccad27e224438388ad494494bd0b11574ad5f058a562f4439412544ac4cd710744fc55d454e44d4515394dc0ea1624aa224dcc294913716e5644c97a25eb8897a8224c9293502897aa885b9374749e9330b717a20ca091d2564cd0b14eaa8b785bd351622f52f256504999252c24dd0f)
(k 8 26 0x5485112528a28a28a828a2264848650d25b4d18a0a7a5bc1a485224495610af1f49a875085143264504690ea1f4b095a152474495351c40b25243895ab885050510626cb88690fa2b454c7525415a18c61a7a1442596523a26c1cc4b4c31365042684b12d1643c88d0a22f49e89905a475551262140d41d48f19224c55d431352b42b5170962824da4a28a8496228a0ae0f2319050ca30c084870e22344c8b72ee5a4819711094d4be939126145550961326484a8832248ea221922e25843b8a92ca3a8554105396045393d4d42e89aa4a18128a2087719295858a120baa4882a1e0ea568208b1075414a490921e3249b06d1f4a1))
(br 68
(k 7 21 0x145145410a4a825e88291d24e488a884896e3e84892560418c5d1255842f49504148723aa08af0872454304510a5681cc511a4414594914f442c1bc4288f27e4144d8a70b2648a90ba15c9194210619226c418632c2a4869234234425611c40592f445835554468692d2474478c90fa2dd1101f88306a4ac878710164732663296e5e84bd0f27220c2b90b35ada9a50836141685e8ba26cca9590aa4945549b8b7475310288ad0e23194122220c99)
(br 164
(k 3 5 0x49c6512f2b45087d)
(br 145
(br 40
(k 7 24 0x509570ca438439571451f47f03ea8a5f49a90f4c4388aaa4e2aa29e49d532f622ccb92b2ae4fdab0872bc28266cbbaaac183ea2e15e9b857821c7315e508988e24acc283327e4d49e96326e12c1783b2b6b786716f306318a281fca12dcc286915e0ea3e91717a9289892520c0c62b8690574c49788b26e45cad8b72822b65895a0fa09922cad2861165087117d20d0b)
(br 80
(k 6 19 0x8b88495515e4f44a90526e4bc08722cc923445cb10754c422c7d16e2b62bcc314142c430369312c48293d0ca5041b48d2564241a87d1223f84394e0571cd6f)
(k 8 36 0xbd0a99552565c5310f24144c88d1063887d21e22c4393f1314448b8b714e53c9b83e8990d24c53d09686e2c21c555132208388bd22e1a5250411534c49392b2e262c8b93727aa08aaa862aa27e4acc28abaa64a96524a45c1cd371162dcb112505888a4bd5522e21c5b8a726ed181fd310ee4745555711a45c9b88b16e29c418691bd21c165a308750d7d0830fe22c8b8b71521e4648a728626408e9391709a4744586716e6183984611a2c8988d20b2a082090e1315847d1314dc505091b42c229c8492b5549c85e9512fa4d4348b726e2a53123a3244c52501dd575549b8b72c42c49293d68ca1a8a13512a9889ba7ab789887d0ae1cc910338fa254444591921d48513105912a0d43aaaa075554648e60a95547d0b1214349a32de162489170831c4ad)))
(k 8 38 0x23a3245889c942264284588ea42454c9b96124a3e82882ae3697d0ee544538b7654549332160ea4d84998621c48909362aa8290f21a42e843c6d17a9282aa8203aae23694225e2283693244455454d5b0515e49e8afac25d4a196f0875448482884710606c8ea7e16e1b45d16f43c2445e8a11365041aa6e14253a6a06a26e3a89908e1749593924a2f488a8a15515a288ab8e229cb09371374cc1a56f27a08e4c81d4578931444c89b27a2185e85e8e226c4886a2aa9c85ea8a10e2e84394215e888ca1622164dc265531449288eb0a6b44ad451523ea620ea2e21869a941266988572de282ab858a6e21c5392a0d2272508910a11f48ea0a14159458d390a222c4941d10e4242387d45cd1885))))))
(br 71
(br 155
(k 7 24 0x4a82c53527a4cc8e88aa324884a8d21943688911a0912665e9510598e64fcc594345c458bb0bd22e3a88b91a5688b8c625a498588fa095122588930fa1543493d1122ec45a2215a2f4998bb1166485e91722222c4a93241443ca91352840b64493d12a2c49a83a8da3064b81b0a62de98854c8e8772be464bd2cc25c7314222245d3317622caf0c913254c2a51126a4c49b)
(br 51
(k 7 23 0x2e24145ec2b45893d0a941457266b7812abb9154d5611335044cd8f0361162c5110a915a8584b8ad4c43f8bb054aee2ec98ac620a3b899ab61bc0178e65687d13215a1a86d1124fc2c4b30b34442c4c310e12a3f856a822865d90509290e54aeeaf89c91d24aa292b)
(br 139
(k 8 22 0x5684693917a4a8350ea44412e9c8c94644d47b2ea4144f4850ad5242344b84a8f650899b460ca448142c4ab634e9a885316958ac9810ca1c4888851224f4449090fa2a4829492cc2c43e9591064142c4c91592b5250a123a1cc549a731e1ec2bd6309e9124987f0a8992ad88e9764e4119192b1ab662c8e93334e2b69aa56192c289e919256488509250fe22c5d93930a57c959090a1152264ac90956c9aafe15e282adaae44412ab196526a4b49e97123a1f4d193912e5882447b0ad0cc264174b11f43a9250bb12e2bc7308c9628e8474b124c24cc32cd45)
(br 171
(k 6 21 0x2550531e2ec599312aa5952d15a45427e56a3a2de4b53316f57c57c8ea4a2c29585789b0fa5b4c0971176324b08992de4f4488b1222284569152564c553)
(k 8 30 0x4254f11d0bb454178a7a161fd5316612e1b88aade23a8c816c4747328642c974b450496a660aaa6aa993327298854c8c8530ea0bc3488b1252a4619051362de5982d9622664d4a131e5cd7728201c0d95b0af24d3f09704756f25a9f9191662d81548487925a2daee2c2a082da1e15e4fd7b37e15e4982d8fe2eed590317609f952bb883176b1866d6f16654496a6611d4fc99a6227e284454ad42c5712d070d1d20a3261e52d5dc49825af640c45a7e58cad882a322729e90f10ac5846498962214998650fa4f4648931120dc2c45e8ae2cc4c89b1762a5110b48574748888ea724544fd35116a284fc2845d90e2645889b16601c0d9632c243d8337e1bcaf95b0fe2385e8319621a46488d08b1ec4c892b4e1f496858a3250c448a98b4a9e8e89a93342c224a10ad1331e4848a12224b8888bfa6a4e48e9434c42ee25ca141453d450872bc770578b61fd2b)))))
(br 57
(br 162
(br 80
(k 7 23 0x22e2dc5a408e9589110e4e48295529ead95310555cb792f2e23d896a4e1629b82e93520a4b84e493ab64485895a2a622eb493532405f41561232424465411631629e8154592de25c9b9925940e8dc93716e49c2bd3912e2ccafa6a4952313515a2245b8871221f531)
(k 8 39 0x15504bd5517622cad95f22e4f55723214c2bd150be0aecb84b0ee19c2724aa6e58845d412ca55d2b0591942882f4951a41d4379122221574e40920093d2da1a4a99764acb11575042886115e194448671ec444871314d41848320a4741640864a962498424952621f43a835126454328892ea4dc4b88b10e19c5d9220fa0ce598890b24284b891324342588472342cc2c865109224458852dc2c417a3a9190ca144b283aa6a21ca08771224b85eac64542a82c95e2ec2b6989160752f4589260d28e84990a06f09710c3088b2f4428670aa3465b85eab2584b2917224474350b11223e85884b8fa6485891a5682f253c5c52d2c40e8372562b4438599124d48292a262348918c220c2882bd3124c2b4c916e21448a4e01d4954bc9b9192c44658324a2328e94126a2dc3288520a2249b))
(br 155
(k 8 20 0xa0922324284552da22e3e89b09aaaa5248bab211ac2869155474888bc91730a30a3e8aa942246b284590a4cc4996215a8a8588ad22a1623a8b726698810c568958fac19231761222ec544752928b96f0464750e24f4988550ee5887d15c8e8214b14bcb3053123464b69592924cca091d07a40c3489b1266148a89741415c9684cc790e220a1d49125e59831648aee1a86d07920c15a15a4a91d0de2aa588f24b53109511246497a2a03c92e5685e0f2498850b32ae14c348750b21b40b91716e2a84b83ba624581f9111512aa0a65686929222a8c8ae12e0b87711645c9395e15a468568af48cbd)
(k 8 28 0xc0ac6bb8b70ce2bd5f1770ae598bb15f15125d6f098aee4395525a565352722ee889ab17724a15cbf96f15b48c9c9975ec4d5030b7aa2454b69492b62dc2cd2d27a4ac3ea1e0b32aa9a825cb32b45092b1125bc3eb061624e42ed0f5c453c2ccad4742ccad88e8af9924b45257122a2ed974bc2344b8891222f48a91d0ce26d0502f5232c44bc92a3a282ba95f10a234508c9179414524828fa166c1897aca2be9e91155c2c6588ad1812849296912217a9881ecaf21c5e59913152456c5e53157c4e5710a141457c82b060752bd110ad2928a8588b32be5c45b86494226c5685ea0aa08509610fa07556d59126444989414b527)))
(br 50
(k 8 27 0x4b91a1b491915112254c092218c599692da2dc6043389a9224c848992282266509361424147d11712a4b450d350c94148a8b35845b47517a132324578bd4444443e8d20b32b51d0bb2de15cba91516e5dca08569221f48e9334c41045e8ad0458d208e438590fe2a461859a2226d310871863082c84fd3106250c4285d06a1649ca6a4449108317653c9c91711a2457927a2622f42a41524a95e1555513158c308bb22e214958912245c44c8fa27ab2849c29eaaa7a889152f25a4b094126a4b5050594740a91f444965155414239630ce6a45d8852b65a48a9434f4a099219224e4ac4a935244bc8b30ad264b492d2aa2f44d49b87d4c426a988c94bc8ea9227a12a9897d292584324bd42415e5049687f10e9193f2122464fc8504308d2bc9688b2de57cc09434d4234890855b44b8b31320b24a85d0fa11222e828ad2e225e9fa9220a234750ad12221d31285450bd26228525)
(k 8 27 0x11a2b44a87917a0da589112725549695323a0ad1424984320a4b9690ee044aaa4888ca0a254509690de598a907729c2cd2304490a3182b45888d0de1dc3e922324538bb0c68a8670b10d23a80f21f43a966c19032660ec218a116214c468850de29c2a8692dc2343e83a8bd07d234952fa46448c7712214c48cbb1120c6254b303895a17a4487d0954141f51524c13514517162584ab97f2a65bcaaa861665095e24616e548888fa25410cbb0a95a453848a2a0bd164568430de2ec3a9660ad4fc489924188a89a95e0e25895332e27218c3a8972fe54c8a95a122a09330754742bc6908943c174831972dc2bca908929d31)))))
(br 94
(br 133
(k 8 29 0x3242122428b8752449591d106097294c909130c4988d1252bc4248703fa2e5491e4bc4c4a708718626244a22142cb853c910ca2d457aa6111425870a5106454308a71121d49516e192938246505391645bcaf94f25e4cca19270c61fcc3131244428509a60da45824454a6214c8b88f20c11e41a4a24a116509922223a864a3a12620c18cc31524955527430e84847865514aa97112a106275112422a4489321421fc8b84893a29c548e222e24c5b9271211d43c8c310e29c388911524c43095a131116474928af0ee4e9171272a42f8ad11208923c57d3125e2345a94128a65cc38a924e48893a1229cb1)
(br 176
(k 8 28 0x448272569621a69981d53322a474918a50d29ba4220c2c8650a13244e48aa92192a087f0b69422449d152266454a70649424e4238b3292a28a28a0a924a890a4a09116a2cc930c92bca69230d2222514aa84cd7729a2ee9baa22664dd852b226ea0847a4650caf8624b89632b250d770ae34848853551514b8943272ad8c39372bc45c969114fc4dd152c445c9989329a4548e98622e438b713349c5c4a914e415191150aba3a544bd927272998ab92b2bea08ac869312544be95b23229c9395f29a908bda7e5142c5350912a44446520a9888a89896329e4fc9ba46504ac865306414a4911192a9909)
(br 153
(br 146
(k 2 2 0x82935)
(br 50
(k 5 16 0x8893a648888a12429c8a90ea47456813a828792ea2d43992d27e57ca0a22474878ad4c4484a5)
(k 8 34 0x232b284786a4c57f0699221648a87512a3b88d1172625789891955423d5f2e21650c9a7ea2a3243c9c83bab650c5a9151bf4c4aba8212aa6846942184be92725e4d44648e8ac9315bc958959421e44c4b526a889621212c4c314a21c105284bb8852aa117244a69551425891d21e9b8509862943a92710e28a1dcab96f2e2614ac90527249cbb91529a43c9a91d1214c428511131112478a508f2bc7324c137245190c255c9399330a5dc4a92b21e1d4348a529a5648a91d14523a888920a11221a5190f24b4a08828ad2bc9094f093474a692f14544450ca50c24d4c908c8648e62cc58c4149788d16a399424987f08923c4452111943c95a922dc2545042fab89224dc122a494d16a6949aa72292a289ca5e2343a95923a28a58a2258c284c90c96141651ccc9112aa8b88c943c9d0950fe2224e88c9622dc509212642744795209d2324c4af14221ca7)))
(br 50
(k 1 0 0x0)
(br 84
(k 1 0 0x0)
(br 83
(k 5 16 0xb113a8a91111649c9084914a11c92899142424ad887)
(br 63
(k 7 25 0x21e535512824d497962025c4e95913288aa25885f112494952a629a5090922e08499720661cb12e254c8293525e2aa88aa222a4c89d272a282847304e4735441cc710c21e4590aa17ca28912121a44489924246457c48c82ade4648794126a264d5848c87aeead90928a479114c44652716e29443949)
(br 88
(k 8 35 0x449225348b88aa322324a91d13544416c6910a1222ae564a987b25c15a4b9124d4166568532e255ca689ba7209c95ab7a46474a091728a44408c599710a65548ba322a65aaa21c4464544952bc938851192344582c8a8a320b2569260aaa22c18770e249c471cc22a4891d2aaa185451904bc9754d3156c1661228a84b21e57c2395507653c939232b6475190521a44c97959412e5143b84a8aa24c4689b9164d4448b513954c732844bc464465311cc6194315e2642d05dc9ba3254c8a93554451565116222ad90f2ae1772ae50c959192b6b792d13754cd594d116514889414c40730552544c8891411a45152d1572cc0792e09c618af08e22c298630bc0386f0e221443c7748c24ca28712ae48d1708b2848f09c857d1125e9baa245c8e95924e30c4909c92e12a12a56443c9c9552848887715112c7309aaa26183a9225153122e49c4c9652740954c47322e28a47a122a6272a891712b42525)
(k 6 22 0x8909192f0ee55ca995e5549397109c9125248c8790e256847922282484c2879122414490a526448c9791d26a5c5790c215e54c9a8a51d45149d15b25e929922cc98895)))))))))
(br 78
(br 82
(k 6 26 0x14926a5b4859172f26a4be8752664941351453d1170970ee18c968871774146190b28627a5c5171534947d22a112b297d23aa48a499d08722561544114350692064bc3ba7219423d4108227a488b1)
(br 68
(k 7 20 0x142664418ad13218c4390f23a454ac87d136144429512822822c92508ba0a5acac93721e22ea0885a3a0e61bd2f16f19f62c4f57915a20ca1892a0aaf84388b105284970348fa5e4998c62224bc438ad14e18c99aaa10e18c8d06310a2a23e9320854bc8894123a4154d092a8a8a8828a12224bca984b10622c9291d40d49)
(br 138
(k 4 12 0xa29032e21843a8770da5683a96226c48979)
(br 93
(k 6 14 0x4f53920a4b4a29592c220a051414a107e4bc1a99f10e1542a525282272554589610b21944c86710621cac8da91949)
(k 8 27 0x17307921620c4595a19c438928ad09695a55492a661628e90503a98626d0b07311426c999524b8a8b0a1624d54d0730d28880d41cc7508a414ac91d25d6902aaaa494428b14240551cc95942554928510ae174338990c612ca996911a1e4548c313620d49042c4392e508752b24749284ba12534488b11f42b4438a129c2b4829592125143e8451624d41a48489a8ee2b41a4a90ae1342843b1110c22289aa8610a338630ba1423689b9450a11d44184d2a29c884911554284b125c24a4b8695041112b61cc128fa1743692e28ac2853d110865b44985d5dc415691115342b48506214d28a4b9812aa5a4a12b210a4149aa120ea1a83a96226aa08b29e83e82aa9c9414f4a29615345691d206328cb8618b893708312e548fa5e41a5391710c40b46d05085a5689c9226149aa7a1634f5251615644f43289150415c2b429863286218af0da0bc858910fa5889296142523)))))
(br 71
(k 8 30 0x56822a1c54923a4286d0a51f43d92d29a1dc4cd1921249856a822a24641261cc3885b144b7a6648c455412c219c8906d10430c414a522e308225152641c42249f9652464b4849252142c2578ea264a796f0ce54d0b11510524c9b07510b4cc9687d25c0ea6189b1e425a8586926e45899a2213d294911171261264490f10e61cab93728410a10a3b8750de1a44d8932843c85d0731ec4691502922448885916242444498791f422c25c8518c25a90a320a227a448671211372ae5953d1374d4c1893222b98c311146445c4492e22812e1dc8b90a2b6ab8a12944984b0de1e418c0ec932460bc3c82b272398859161f4485192b4142184a291d22a1c44494a22c2487922222a8c893164b1031a4a29a0a47d2a456c14c7716145c0a5491262a44c86710e554a68a6923414388ab889494415191892aec385492d12322e50ca48672bcaa85330e4cc525194dc1112bd055a41c444899454bb)
(br 57
(k 8 25 0x284a54f49396511624626e9e86925e2a63883f2ec1c49133e26ea488b9061544985093d414154a4a3221c2245093614224c1285508a464970a117629458a662ee08e5d85713624c1449710ead807525cb111620c579052929b95a15b0ea224a14945c416297a6e494a485d8af56c9988ba0646555141089164908611222c48ca2a22210a0fa5288d15722ea49551064dc4389308d5cc524552ec284910528b24b85d93914a22cac8450c63a89195b27e45c4698512e115190a49769289f95a26c27a3691915a5643e892aa20fac28c2a1247488888856a322c9352c45e4a091945545)
(k 8 27 0xaf2844f4b489a95525c930a15241ec750554af4f45083f0c61e4a708c8f6214509520a94f453d332b413329c7d10a8288307d11a29a09148d0522e50caf12619c388a18aa4ccbb0414bb22e5089191707e4bc4bd4d4f420aa89235bc4f5650c614e568a08a12c43a8a90509432922ed17484a51792862868c88295a1d4c29352428a8829331495349184587b03f0aa4bc5250510b4444294227a36888a465344fd330bb2224acc286329a48c469792254535e14928543053a7a414cc971145584368bb2124d55523a03689b5144989110e1548493f1162a4a12aa4453902a830d615145489bae65094350426aa28489522ec3c8ea0a650c2a9872069089e8752aa2ec468e2055216509372ae4843888754c2945153321621c389531425684849a8714dc48a2a3288594126629c8a90907558525)))))))))
(br 89
(br 112
(br 103
(k 8 21 0x96aa62722ce449412621e41b259c731512625049d57c3f8ee25e1392327e0ee3649c91126a5382b5710a74fca488933a61c9695523a1fd611212764fc8f0539b24a84a88923a5fcc392f11c25420cd92a61cc254a515a2b88888325e5b81b256ab648cb391d0f22a45a87f2aa0f44848125e09c2389553c09b255490c4a229e8a516227a96965039a5a2a41e95a12a24c8912f4ec15116cad0651643a8892921e41bc2c9062669f8bc8a727250499a6261c20d2d3644e4365551512b48e89f30a5bcb28932762dd7f079585370ae8ee4fc2b8b72664bd25)
(k 8 28 0x58c1249725a23c92997163584d91425c40f21523d89290924e444813645e88d11209124a6c9265941022f43baaa244750aa93515348c9387b2ca6c92f20c12a9ba666684a883112124a89092ca2849d025e3a9125e871272284968a90fa274b109704785e2f44892d0862543696249c4142a93d2725d4b192d4dc07c650ce09b11e2249f95b334a50592340ae9b89725a2f6329052b64989ca662645488113a5684e9372ca1f49296929222497856aa68e89e89c94f3644489123a49c998fe09794e6691d1335545687f2a65a84e93727a5b89f111089334588979872e25244189116a254329421fca795b0b795f25a9993d0a15e44b4a4ad24742647d0811e4448b0a2227a9b89e92a4e829c328a14dc4a9710fe2d8274751025e84e91e494d3))
(br 118
(k 8 31 0x830932443095312f1cc1522de5891e54c828329421b248d453345552d0b12b4334848509b24449692f45c109414999212325088c91a1b2418b12a65d81bcd90fa254a993d136244ac931112264848a916227c6689715a4749088f55c33484a1e2922222844d89894ab095924a4f4568baa421125384a94523a29c489193342448f132698204d914a484548409621cc34d452222645d86995a3382848b9020ca488992d4122338b10ca6182a65e8a09b2264469191ccb7048a22292508990bd112849251b22dc878a915a4e8878338b715e4cc9793b0de6c92d13a1c4408d30ea0e64c8b39312c443d5713345c43d1d0d356434c3a8b14442248c91a075364508af2b24b44d9112a42dc18d1130c14e8c841a2e55cbf93521e474b50a1484d5)
(br 108
(br 130
(br 140
(k 8 28 0x3c88f24a4ed6123a28a4fc5792e122848850bd23a3784092627233c650ce123244578a7095284228a091d10a284b79750ce114652ec11d2449d95108e1442d94514e2a2474832f44b84b091214225650ce2ec2f4578671bc9ea6e1652047d07d14218c388450ba4e44b93f28224c4a8912a42444b8951d42f49b9611425b88e9362c64744983c8a9032a6e26c8492522411561504144888b22eeb782c8f6111244711371f44fcafae21372a48889212e24473145284cd0669390aa424a8a8a24e5098d23a1e43897109991e5e9861262c65c4445390ea9f85b1020ea578418e61363f87d0c32540fa2197608227688885102254618b72c23389e8851542ed090a11e4d5)
(br 142
(k 3 3 0x12265c52551)
(br 146
(k 6 16 0x378e6112584bd0511f44d85e9861d45049e89b186528409610fa3285eb0224e5489c9420b226a878a9106674b19792666684096e2122845855b09ca66c0afa0adaa62c2b29022a4bb)
(br 80
(k 7 16 0x5846182c90243cb693d08142424ea983da8a24ea089316124e282ad9371121543e90264cbb137524544a4a6611714549cbb27a29c4b93727e53c4da5a21243c4884f1060ca2b84102b92ea793a272244878a52dc5049385512a29c9b94522e48c4d89392326e43c4a92d27e3353915e1f4d5)
(k 8 26 0x9998b0fe6795334a0a992e23c912122944d49388922e4cc969452726785e8ca34a1b49b059117244c308aac2a0820af22a6504b0839a5ab692a0654e4d515365c13312eaa8a72464a92d53c4cc4b15908f30c6a8ea0a50fe17c9d935266a48850e60e6489512225d8244cf0ea2ec7d0312938b0a2a425550ca5444792d12d29414a8a9110fa544a792d2469b867a2e0b6618d52542887120c4e4998ee2ee1060e626e4194aa09452ca0a520c7b0831f42746f03e9762451113b09d49ca09530ee6184a94525c0fa4e8e22a60ca9b86f13a176888970e24c88b90f0ee29c9b93f0aa514b189b2924e4b88510fa444d50448832ee26ccf1865c437833c8943c4c9392dd3d)))))
(br 135
(br 106
(k 7 19 0x1191121651bc4d45ed195049e89949c478770812842740b21d473284c19092b22f4b716720c2854f13d2c24255304094252850896abe2f45d9090e230c3c81e5272552313d1232dc478930ea4cc3b8811424647d1194dc1190fe5b9429d89b9190fa4eca98a50f253d1d)
(br 78
(k 7 23 0x26a082ac84a8aa5249d92f025c950a2aa94926c08125cc35b425d3d07119c4c91d0bd00f9864a9254c419c9114a12e3e85847d2dc49495927095aa642499a824c454d2f2244c44887d0a992a919331535c449c9b0b756c2253b09316e9e899ade16e9799e2762548e8388ea568929311250e23c93d1491f4568971dc11226c218952a64ac9ea5e19c4786b26620c4ba6e0ea4bca1)
(k 8 30 0xbd59c9e8470ce5c4ad92d0f619a1355dc3f85ea5a60c2c46725c2f47715356cc383c92626a4c825444aee59d410f64783394a16723c8316f48ccb84248f55c4d43e96e032a4655c5b84154c4d96d151584a48528bd2243e9330ee4648104485ea32478a913155c5287d14f4945d4ad32e1025ba3a1022f43c95b4bc16e4245496125a24c4d87154c9a9c70fa5242dda72ee5c4989192764cc2b47932e61c4a92f33c1122b44990623cbb0ce95a4949891912a1bc54c670be1f4668c315226c2f52f12693825406ca5162214b195125a398a90c62ae4f4cb9360e64c8528990ea3b8a084a9625bc4b86b0ee2248e92f152378a48cf2040ad1cc770ca6148c85892a4b4bd0a510233c9e8950de1f4930950cd2f48f1194cc0dc548932ec232678cd11e2243e93110241a6e0772042ce2c47712f2325d537102398911274241e4af99a1024b8398f630c4dca083c92e30d611612dca1)))
(br 80
(br 140
(k 6 19 0x5f459504b887d2c64bcb78b884e4b70fa0f6578ea4f4a489787e2e2a09830890894ac58c3e96e8b89989b4ec164a73541412151712617c5392f0a21d4bb1651aa9b830d1725a5448490628a56891)
(k 8 30 0x4b93707f0ca2bea287702c90912a1e4570fe8b8328662c44dc852944dc6f0b126e2e8538f60210f6a08919372aa4949d9450fa03c3f86f12a1d45789795b2e225ea284f08e4c87b212398154a513b2548485d0d61c43d87514e20c3e8af2aa1bc5709309a2c49ba5a04f4771cc1d84905a0fc279830dea985f28a4ec5386511725420c930f60ca10c990572bc1945792213b1cd094d4bb04894a214aa89930c294b703c92f1364f41c92e1f43d88510624ca08911251449d0cd14a27a4d44283d1cc578a08f230c3e8950585632461ec3c8934d44e9061864ec20c514b42249684493a5549b8951269c8419321362566183fa5a3a9aa16145c3a92f2e25f49182c47706e1ac4988314e1bc2f8510a54ec1dc595092665bcb884aa5a3982e8fa276aa8a09325d8a48833541dc5149d9aa24614a5454145cbe8e08aa12329461ae21aa4485113653c4ed2f13252539092883504849613342c25d8cd4dc81))
(br 140
(br 60
(k 7 21 0x2151d0a75949297a1f44d825d5522224ab28a71221b42292322a214b116522a97823a9b99a498b78f61952f48490211724a4ecbd2ee6acca8352d2184568b895533cb792a17a127245431112ca8b89b12619c4dccd0ba1448ea8219e2f4429252dc06693b27eb68b25248e9152ca5e84b112554338b110623a4d8b70fa6a84888892a2aa6a8bd92b0970ac4987f23c3552325e474c3)
(k 8 24 0x35423c328890ee2dcd29712461b4164811aa5e92d1761bc5388e8fa08f2f4338a90ea23a0ea2f41f0a26a89baa217a2a99a0b7334254bd2ca2183346f25a3981cc93a2e8483a8cd2b44540892bd1106512c3f88490a1123b8578864b4bd1521c44d8b70fa22245c5782c96213f4dd1d08f57c515550bd0671d56f09dac2b89093342565e89210a18b2e2619390752444ad090775945048923a23ab797a2a43887d07d2dc4d90215e0ee5e95a2821442f5772de28a8e8a0a120a2478610e225a4448e939072144919410c2114009150e22dc2f4432c44887d0ce3992e19a5952f))
(br 62
(k 6 19 0x23a9684a89725a33c5d8510889064089114a19e8e88e8f2131475250ee918892922b42ec6193b25e23c9696d14a1e433d3112a354408892924c8b1)
(br 164
(k 6 16 0x12f5045944bd551364257d10a2622542e9394d450525089564244612e25a4254c308928a5443f9714743893d)
(br 158
(k 6 21 0x2c47325a19a18cb295525a2ec378930f630c4790612e4e833ca9a464b45892f0f630cc993b16e23c991aa14122e4e456871122154aa8bb0a51ec4e9510de2822ec6a93219e888af48c9793b22425d25)
(br 106
(k 3 3 0x1122544dccd)
(br 71
(k 5 17 0x23a1692c42c83c8e64752d212184428a90572445389b0810ea668990991c415c89)
(br 75
(k 8 30 0x3989882b53154d370734b43b8351234942b46101d2c42bc990fe1121049d123444418c32f4445091520ca4080b212473212222578792f456841ab215a49457a6a15a588aa84915e1e4848c30ad4bc8b839a4a0fe1e4619370d6918a904122412554c9b91122a4fcbd1842b2209023a86725424a0f25688126e6ccce9872e25e8960b20e6568c30ba144498770da0811cc92909186444750ca2d62569793b4c45489917c2a65694524a19c888b10ba2a51d09892312a5ec2c93a388850224398750ba24c3ba6e26e4087f2f4429090ce2a44c8650e24889893926c27e5686f3261ac2187f25a13248c5849b81f2b4224308fe244731024244289b2dc2c4224988630da194578711cc2e91710a2f4194951412041d5791452a2928306588814dc4c49a8932f49283f8c617f48c5952526624c44abeb0840a12444cd)
(k 7 19 0x2c216e1d44d4992123344488a0a096e229270d62ec2957914e66cb7a6226e388294950b719a568661120a099e2ec548590ea27561294570cd1ec2ae98a3a0711cc282a295326252a4a13a6185e8505174940b96516e1c4538a91225c48e91121226481)))))))))))
(br 106
(br 138
(k 7 26 0x4c43e96d2464e4498791052b24fc3094d27a2c4a488d24225ea088f0fe30c668698534b14dcaf93f13f2d45ed0f1372353b1812429185708d2624142f8b10c23343f8811062d43b88929c214b709920a43c9302150f26e514989210f24149919a26c95a4e8c961058a325049084d06a584a48cd2f422557)
(br 153
(k 8 27 0x2849c93713d4442aa3f84f9424b45da62524554a9149272468698b126410a9d8b8a225d4a48669122f4484b511e234968790508fa4986722e11727a6991d12a2345b88526c2c43f90203c962699321264444453d2bc10a334259423985b49ca2e2c449caf26e2249891d2225d84746b25a2149788127645c5b8bb142548c34644c42642042a531222224bb0b52843ca320de2629ba7214e6991d4144e4a48b51394dc8282f0ce4744f8bb11a554ac8988a12a44c93a1862f44c92d14a274829350b14ed0f)
(br 60
(k 1 0 0x0)
(br 164
(k 6 23 0x152090a324c8952be4b49e9712c217c9a8a914a2b6829112ec4449d9052842ec888c30491cc8310525e4442893e14e14e9c93518641496955242204498fe11298857d3d20a4b49889f16a4e91d)
(k 8 30 0x2141f496834c7520a204af0c2134498bd0a0a324493714a5d93225a4e9570734441d44189f25e1f4a99412ae4ec3789322e414958a509fa324acab91720a888731362dc6195d26a2244c90f2844449eac213213b1124644c89b22e484d30991bc939370952ec43c5d939302575870a695923257d3158c1ed3f0b6a760891cca130e4dc9f91755c1fc930698952b21f53b11e4d4c08932ae124ae85d9324289189927409d164d31122549095d050a32225394453d044a7245ca50d32f445d092c417c4e88c9762944fc5a96716e2849b8c34c44491d21e26c848b12a44f490844856c3e8a726e16c579214643092d09a27a389764d4509323346182693625e30c8295926a2249f0234bb14e8c92613d2c48ca222725289eac20c34f46689b14a4248895227565)))))
(br 94
(br 132
(k 8 23 0x4647345cbb94249c2f86995e0a154ca294a1121bc8f11726423456ca111e928a089122218452927254254468465512ca53d4513a55c93839aa62a29285098611266962122274930bb29c21e534909112764c44c44c549414668af16210a4c8a4a8224c5389291a23c8b882a320e623c929a64499e1175248c945142204988508ee08933ca70891e4ab89719413b2a29185bc8130e58ccda3229cbb14353c5b82ed4f4944b8224a993b33d6705da321844a8971052844e95328659d4126224a4653f07714e17c30a5a55d61)
(br 82
(k 2 2 0xa9937)
(br 78
(k 7 24 0x17d554a294126a564679371321dc272a48224510ea989610e24b44995923a33c28445c890a14d44081353126682898a461129b9450ea4885086a266b6833c2b8f22dc359791762845a9391121bc4b92a13123a4153319425cc314e139284b14445144a8411322456f2ca12a8a925)
(br 136
(k 8 28 0x24e2040cc664ac88a4e448809d370ee20c5b8f612a2b83dac24755111a1455448e85723c2544d08d634254611614c42bc7503b86f5141cd37284244285451fc514cd08f24c4b8c31391a64fc3c8971862145642042da9b9611cc478711422c26187923a8c8350954e55119a4d434d312c43286983ca0a0f25786f25a28a4b8b526a12e4a82bd1916a34c5b87712e524498b11022324892f2642c46989325a3a8968bb2844e449875142669711451624b49a84692a55c5ba3a2d64752b0951262564b9350bb2d4244d315f2d64ec8e94d2ae2bca485a92a53c9a9716141cd2d0d312e47496ab2b082728c90525a4a8b530c32a660b0a5a2bcbb54c2bca7)
(br 87
(k 4 7 0x26e8a83c99e26e4685d90a0b24888f)
(br 50
(k 5 17 0x2826795b10a1e4b08570fe1d44989723a204668a294e8c953)
(br 102
(k 6 20 0xd53b12311211a1e487a2a5048f0e211e4281547963c23d2508924d1909a54c55455519119514bc9411261263892526a9880aaa88e60d4a2942131284812c44a949)
(br 83
(k 1 0 0x0)
(br 97
(k 6 23 0x4542549711d2342488a8ae10c96ac20f2245210c384792a2b498a324e4464510da2324883b0d61242b86120a20c26a8a262a987129214525c3788324e2d48290f2925bc8a9572a615c9892605d2c4a1)
(br 169
(k 5 15 0xa884892509b9452824b92d2aa2ed310e243cb113724e554a08bb1324a85892611a67949)
(br 152
(k 7 21 0x1372ec9d8cf0774bc4bd770ad16d4643f96127e4b4a2845487a762fa9192d28222a9b92f1235144546125c474978610f25843d9a611e929350e2155164919411120730e22c8c24643f81ecd333c951451194bc48c8f0e2254998bb26a4c8b0a4e58815c51449561544732860b14dd2f2e226e9a941266414a110505920493)
(k 8 32 0x125585590524acbc88923a0e6508a093725a24ea283b9a60ba2b2488428a21ec4e46f08f47425c25c488bb23c3f8ea4bc245170ad122468448790ec1649b88f0522ec1d84b17c1121d47322a11ccf16d0971220ea3d83f4dc478ae1a61a84b8910ee4086989749426e3988f25445471046a8a5089189125e9396211a2043b84924d190c398f22a59459496a6e6141086d11a0fc2e87b0fe2045b447a8a0771cc8b9bb30a61cb681d0420ac3683f0be1fc3d8812ec4282c9260470b23992a11e1484889510427ea2a4e11e1a8a29a68c84d0e202c4379272ed4525e1d45a8830ad25c2ec7f4643c899926508aa16128a2549c9572ee494a092725a1849a9764bd4907308116216215a33c8a88a9620e223c954dc2c577048a2a4b8e622a5b844a4e07332a5883b06d33c828bb25a0a22a85892a2dc2c4678be0a22444924e0f640858942a289346499))))))))))))
(br 88
(k 8 29 0x48c50811e4ba2a584529351222423388519e56c998491194fc2325849293523c7911934c464a10a154d3b047a322849309fa32c789aa2204ba2223ca08ad24a63c42a322849aa8a12b1314e4a122222255450a3224a28a8c91a09727a8c8a12621dc2a8a524a1fcad8892426989b8890f26783b95316e26eab96327e8a8e6232494244932a40d34ec9f91110a284ad8a98e69084495212128446a820e6929450f2b289e91924a84826a4bd3d42423d3128a28a6998743c2844fc2443b9a62853109759443d251522144950928a44481)
(k 8 29 0x1054dc2845e5110c28369525241c8449428c9572e2328605375bc4642b94d292c68cea424d5330612225055b14a19e266889022322322845a90f1a61c43c8894cccc98b1225dcc69792de55c52935242d081347920a56c7305dd1908129a4849d94257c97a6648cb891d26a2323996f54422e8890519e4943a84995a1e439aca15223216a3a8ca2844dd6132a232a689ca621c4b8965139484399692925bc4485383a89329a2544495d12b50433d214dc5b8508e25bc5291a1529aa7a19e2a49e814e3a87f4441c94918620c3789327a254468ad10a2bd1911225c8791e15ea9815eb096f24245c9d9230ea34c43c82a6221e9e9352226791912a84915)))))))
(br 86
(br 162
(k 1 0 0x0)
(br 78
(k 8 50 0x2d227c5888b10e26c4288f15224c538d90d948c8580a92be554a9aee1cc228750ae20c9c9873244f88f13f29c40ac225c4c96f26e23a348712b66744a864ada192b490b0c941455585064ac24dd3d07723a214b49622d24e42d4714bc2fa0772ea134ad8572821c448885162b09674cd3510226e8296d1615a46cb2248c1a44dc750da4f4c997125e26ca08a0b2223c26cd91529682c56914e4e44988f2820e46c8a0a6a21cb88a94c45043189d936214818a92dccf064b0a192698d9152449c24948a8af2b2524618bb)
(br 93
(k 3 3 0x14a46429521)
(br 169
(k 7 29 0x42c4799a4d89326e2042a92311256c2b8870a88730ae4c44daee4e415d0f0554dc24c9ba7e40c0aa4b8650a619d6706c8ee594b3ac60ee5549893d2ea40c9f89727c61c5948121ccf3843c84dc734b40e64d88122c12e2b21266488d09b926279831062444dca908161c9c88716d59ccf2ae7084ba460970ee09c9b8832ca40cab9c20e6438512642f941142224b524e12d384988b11422a44590b2425b8bd22a524578c3)
(br 138
(k 2 2 0x36448561)
(br 57
(k 7 25 0x4fccf1b224cad85513e34c1a66688796f2f61a4ae93f12a67825ccd1926c89da4610533c4a9129b8674cf2464cc5a8ce16a4e49292319a19c418ad92640809ccf12d3649d93f0ce2249295b116b386993f11648cad8890ae2d5570cf21c939c213e8594917a2bc5b919)
(k 8 32 0x3344590b2d253ca188712234c9191d2622949684d80aa2060fa7e264418d325cac8672be13248c7713b2445499e28425d5707724c0ae6799227e438c39312de16233da711a53cd90c914e8590f23c9386793b2dc12e6c8a50ca4749792710e42c308539922a49986d1222dcbd13d12a2344f88311e1a625a1129dad24e4cf2660852dd59034c572c4910cf19a4084b93219e1a4818814c4132678ca10640ca91512724cc9388d13e4142b91d0ce5649692614e27e9997a19e1b41946990a19e4099206529c29c931364c4ac83aaa20ee588334648ae26c8525a1125e84b876272479b29b8679691324d42a93925e48c0b70cf1d5614ec33cb2a0a4bc8e9020b2a764e44c88d24a48ccf30a474979352aa248b0a7a26c1323492f27219c972165a9c2524564a496f30c0932924cc3395530c579672b2244448bd5844c8d912e1865889b0fa2dd19)))))))
(br 169
(br 100
(k 3 3 0x12f26c2a525)
(br 155
(k 4 12 0x9893933c4bd0f10665c548b523a27c2b8bd)
(br 144
(k 2 2 0x4b8cf)
(br 136
(k 6 20 0xe60792f44fd092846a83d95220a2d5490bb8ee4784aa7a142254b10c32f29189690526c2bc973b414276aa216a4487d0bd364858cd)
(k 8 32 0x23a24a8795125627c829452462ec4e8bd0b130c3b4105424ed4c44c4bd1272642ec938958ae14c4d93f19a11c5892f276414919b21da2bc9721621c9e9421422f4618872ae27c831091c23644395522426225a5e95b0fa2644687912e2249e8b13b46182f0fe42c408cd2b248cb70a121e6a80a12ed3110659c5792527a0572844e93f2764c4d911248ced1361764f86199a1763389692e21c4b4b71aa4a8508859c2504448d52d43642549f9771cc4289314a27c4186510e204cf0988a52be19c3b96107e2f44097627c284af0be25ca289d1225346183b4194a509b49c988af13e244aa92b10e5089724a84876a7a05d9b2768e21764491512a2d48584099e355490bd162384418951092ec438b709b274334c321633c328d516a4c4a90cf2162742849694f27a4fcbd9872062749726222cad8ab926194238a910219c2b88713e2dd39)))))
(br 83
(br 106
(k 6 19 0x4ed310b509b2c450a324444e88104496a4388e94a1a64ec8e92322a49caa8cd2444657107b16e3e85b92a14a9688c8ca16e244d90d91221ec919151a61f43191a1a64c8af)
(br 90
(k 7 27 0x33c4a93a26cac8591920951855549999e161194aca7a9b939095334be89e8810490d24743c9232ae4b49d86b1364e8850b23247109b42ce12824ac4c440a422de3b4a1123494448548a11064ac9c9211925e8699621a68c8bb)
(k 8 31 0x438e106526a668a510a14ca787d19e21229448cd922a4d442847824642c9c95123a929026487f12e27217a20491899a169288529a2943f8cd19e328349367083845491e989050988d21dcaaa32b085e9192644254512224a1f4b7a7a2bc20c1b21b2a294a50976091897272549424c5371372aa23c8491122a1066c94120a4f48c9451094ac338409922444f93919e2ec890bd0751b24788928a2a44891d27227c679372545543a89507527e9b85eac61da3c870a4a0ea9686707927c475191572123652b12519a9c88c89c9c250891a8a204649620a1384d305489e92a19c3f8912fa22c4f9c2264528d30aaa6e4ac9c9061a6588a111a4248c8bb1b25b891832498935384829450ea154bd0d91c42c86716e2541953913e14c4252b1092944885097626c4dccf1a603e9929987f20a62cab9272064b497864a6e4e4488284c91d42a8a52622546987112e9e841a4a2bc9d)))
(br 100
(k 5 20 0x4f45549a8834dca91164844791d0a9494389232b642c2b9273165f4448bd)
(br 71
(k 7 28 0x4b4bb86caae4fc988791064144392312e34c4c4157444c30d3464418ab97617cb38a4a2e508284bb2c4244870912325783994549425cd92f422e5d89d2642c45e95210f34c890771124f4548af29448d213b44f89b0af35426630cb11a61b23b4971214aca78588e14f42949f0b122426c7d2224643b495050986238aa95e15eb38284770af25d870972a430c578ce15e8b858a8a668c38a14dc4dccf)
(br 108
(k 7 31 0x8c96e5148289d0a502952d2ec93ac25b42eca2a4a21c2dc9b20a464aa85da6213b4c48b9772de494511731024985d95217645c3996225620d3f0da48c4b89d27a4e4a113133c584969190f220c9590f20a22c4c8a91aa4e44e92a1422453705090f2dc4e8cf2245e8c3)
(br 65
(k 7 27 0x88816a24c87354698bd0fe2622f47313a24e5d94212a354910bd51401f3544089313a4949094227c890d52943e82dd3126c3288c99a19a12e2dca694243c328710fa4645489f27a554b4a121364c9da2328a9372b626e6790b)
(br 132
(k 6 27 0x2240b09764083da8a21c9f97a24e6188b96e17a8789f15e508990e22a4aa8b10fa769190b126c9293d2163542dccf)
(br 84
(k 6 32 0x16a1192841223da564744f8712be19a9193d14d43c368b513613e449433542849d14a25c9287d3b41aa4d9112c49c9310ed2f43293728a42c5d8cf)
(br 76
(k 6 23 0x8c88925a1a69893719e1249b0fe24e2d4ab8650a210c438cf27c8589d0b52043548b09b1c24987094a4444b8c316e2ec5e945)
(k 8 26 0xaca221626a8e10730d52d44b96112230c859155241862554916e2c4810b12ec5849191724e25c9a8b71862740d32ed3116e554468972c4878e12161c5690b151416a1aa4454115722245c4389734c328730d54842d5493b4445451645444da6e26e5a49589f1862bca29212926682d46986a99a43d312420d516a5093b0e12748b92723a25434caf2464156126e5448a9552162ec890a5088a6e4a99e1120ea2045286920a4d49694128a3845d90b1aa484a126e5e89b8cf1861a63349192d11a25c2b8a119e30ca289d2c4878bb4f42044bc8894120a4d4a12462942b84dc6686f26c7313e0a5254cf2169c856434d6921e194a4a624e4678b52429282f86196209311729a3d845a465084fb02154ac8a493b16e1dccd12b14424c4a8870aa1f44d87f11634d3109b19c2850f0cd1b48a88d35421c4ad4910224c5791222e8e8970492f426c910a12ed19)))))))))))))
(br 140
(br 95
(br 118
(k 8 30 0x25c15e5889927e4cc4992d17a2aa50a620ea948ad07321c418bb0d52229582849587b10e1e4d5126214248bd15a48c3b22e2acac90f0559421ec3393914e2642480d2264c2a621e446971242578a39421fc284852962c64fd2b0989424490f0a111229ca092d21e5a850a226a8364af2f45d84395a0b22bcac8578ce43c568bd2c42d48349c1b29f9772d21629188747423a23a919564cca78b52a44dc948731a60a3942534d50d92ac2852915a5952325e24c8b95921e52c571812621aa9184acd55f46056111643c5483da92142599650879aa888bd22a2c4c30bb0bb4ad09)
(br 129
(br 155
(k 7 19 0x1310589928a94f14e24c325052221f46a8a916a29e22a918a292629c98864911594c1864a2e29e5a8a2ab29985e9b2282418245231265943a87d19257cc18a716a45cad15943c9e8454910ea264ac9a716e544a594d0fa26d29)
(br 106
(k 6 21 0x14f13306d15e4b923474b284d9b20e2ad9621b2264870a78c92664a44787d0f26c8bd15e1ac3f8b50ce474c313f4f424625ca793d0da50cd922e2d444899554418438c343c30d15)
(k 8 26 0x9991d058aa22fe494548a110e4b4852b64444741a9594cc309394fc494750ad30c0af45d2923a9183e8fe26655461861a4658ca594357c4fc56a2a22a468ad91543c48c8e85882f9864e4b1891abe20ca5a8a28aa18579561863398b08f454988b1a1e2a2c3800530d3322aa296311d50ca593109222e5597d20ab3899ade23a4448716e22e2822c65888295a0968a88e99220c2bc934fc26244a1e23a4389183e19207d3315f19215e588a1282a19114a4bd08e85895f246a29872b2504b797a534828771362d54f05e9314a4a727a0515232841cc9530c4d84891a2aa4e464a6626258cbd2de246324b198753c418619522524c4b714e2b422a98a1e28a15a2c4b284ba1e948b729e5dc9c847a6229e398a72468e89f91726223c50873246043a7e0d6b48b113129ca5a3a1fc52d4d14b43c4d87322a2844aace57cab032ebfa3a4949995b14e07c3088d27a5a49c94f4fcb095f50cd9)))
(br 83
(k 1 0 0x0)
(br 139
(br 108
(br 132
(k 7 22 0x4a8959271424892d25e4f4ab10525c2446d21e5c45d8a18974745048e91e29a1225597123a164be8b712e12a5791a20a30848c4b92a12a479710be1b4b299921e58871085246514c90a6962474648fa1230de598a69561b4a485988f1063d93f096164448a084d2f4618870952344b8c196e1765784ba3a324d5)
(br 142
(k 7 23 0x1710c915269c558ad08e0ba369390b1354244891515045fd6d17951c4a54b4fc2d69fb165942ac17cb115e1cc619492e2354d796d53460c3999d1862ad670f628e2ec9ba5628a11e2924895128220c3c9050ad494208428e2126448c307d25c770ad26e258448ad2ac2c5270b1354549660a39514ad292922ac2bca288d58c9f97d0b34dc498871aa60569)
(br 147
(k 7 19 0x354a12fe2243e84cca143c88941256256599391060f256821ca115a648569762824cc1bcb324624c5e9430e208d2ac59895224358ad0bd4a4af14315648c2886b25230cb10a18710c64b45987f1061ac1b4852aca90ab09f9121d4bd0b22c4b289f95a0ec2865592a2c64289fa5261c254790fa1ec91)
(k 8 25 0x12a244288469121f412a9b8ae0be48c1d82a8971ccb10c95244cc478b32a4444468952ac2ac3a85916223c4b87b2da5244f4c9166074a114149424a3aa520fa2564a93f192074255491661665e9aa0d52542a85110e22c3e861246047a566a94324a50869091142254b10bd142be80c55b4fc48d7f0914142721ac4287f21e184d52342448302b9664985052b0588a11cd5b2da524b2891a0a1422485e8ae50c12a20a508e64fd7f08f44452450a5208f4ac9f8fa49428415e508ea25c2f4b30fe444d50244a11645989622241a8a141256918970fa20c3f85096224c478913243545995b256244928832dc20c8792b1665b44889190a25cba9526186494117a0ea17a2a835144ad))))
(br 158
(k 7 24 0x2462466a9411a64e4b395e53459897143254bf8a28d522424ea29262922b891986252568a90888e6488398712a2ac864850cc927e64d272222a4a888d12a2b4968325272ba444ac8ad282534b11665585884cc619232f660ca5943106a2992478498bb4dc2c509)
(br 106
(k 8 28 0x5926632459823c4a86d2bca49273022cc2a2254af2f21b4948b110615eb2871264bb27e1628e88e92e04aac6588d31062cc1a4994b456c4c8c229a4384c92d12e1b499929356674939650c2484c088d10a3a82c9651e425a588791fc1661f549224264b5012a57a3a588711324ccbf88d09643c9387f1064844397a1272bca111d095147474648b32424dcbf9622c69685089615e8488311a4d82c49490f2725fc3095129659cb288d12e2f5451065c4a484d912888c3)
(br 132
(k 5 17 0x9185093912a244a086151448d652425c5473021412ca2bd2b1061f42c89327ea89052925f454561)
(k 8 30 0x2c65d92525215e31e58a8a2824397700c4af5145492f1625d496a6612249c9989915217c8d0af2b40eca49255445444a53f2668e82c51d2664b85688884525a5c49089129a589492fa1fc5498624e4448e8504209b50f6564b092f0d21228e9511261ccc28a29921c423835224474b4a4a28a59a5230c4a856d290ae2ac828552461a49593724a5082288926410a94843c5096323a4cc358e608892a1d43c8e62c9861c41e5250618a15142d0c350c1553702a46b1d49288d12a554b3835286578488389869382549292d49c2251d05e2aa568a10e2559621262a20931344b44895925488a8a1665684896d10a0aa5999d474215292ca25238856a4a2c648c568514dc474892c44a4c91112465584990e2a42c4a123cbd094a4e2c44691d25a30c2f9362660a0a4e4dc928832d22bc8e9260ae284b10b11c488a52254b5)))))
(br 132
(k 6 23 0xb31265549888d2824acbf94f16e6a8a105593129a52c619494bc22d672fa26c508572fe53caa925364548c92c223ca293d)
(k 8 31 0x28493a222a23242c21229ba226c9252c449c871114f4244bb28e2b48a8264b329e284b492b1332a45fc9294726e5883a8a59624cc348fa15a5b4508a929622cb185d5332a2534a598529e22c549b29884293122a24a589362ea2b44b94730a494a79452566481cc85296122568399360e63e86928216e588a391e15c6992556d2902f458d314bc3588f14b444a689892d2a4d91760911cc3584124a4b4268710bd4ccb103a97a5084a8d217a438991271b221c8891212244559094a4ea284d9921f4ab0ad95928a9488f0619424985e92e2343684992a324558891764bc589aa12e07f1864b42a8430d24aca10912c45b8852ce20c2848711a2544b899097354aa8499660e6b782652945425498a225e8508fa5845d89b2d40854dcb11712ce4dc4d8a91861371d4a595130a55533364b0861459d4d364448d3a624b52909b96692859a8a2541f4d50bd1225a8d199312a5545a8bb5240d6999633251d))))))
(br 106
(br 102
(k 8 29 0x98a46214b197113e49c5a8510d2544b094911e184618b323a5042d4710b32244190f0a91e42bc5484f9661868785496a246cc96727e5c427d2109f49ca495b22e5080be9f88912e27c9894223c53a562462143594f0f626c4b9670ee4dc3c86f13b1128e83594245c24c8f2661a6284b324e1a68788794612345c9387714e284698a312625caf09714e1dca592b24e4f9621861dc9989d9665b8998b1166254478a314e2a42886310e2dcad9172761c443c3c8ce1232c450a5614e544429494743285491212e9c8388ea1234fc83051234d9)
(k 8 30 0x45c994ec26d3114e1028888509b2c426c9f2b22aa938690a11234c54713b24e38898a5616646849cb513e524890998932842251721c27c7d1b21364c4368891164e426c4ad3b2c42848716627c468a72b25b89c8b725424c8321e09b2d44a82147d13e4a49c8751062044492d126584ac966524398874742da4d94713e1a49f84da4e1ec8792b14629c3888311d2549195227647810e20c7b2d222cbb875302508932b258c9d92f12b27649d230754c448caf1112829c8418e224e4c42a88b1262349d92f0fe4d8671234740b49f043885284919592724745789f1262349396a1461dc9583a90e4443f88d11624c9c82f90627c3d91d13619c3190215e478a5a1e2c62a45a966454c3))
(br 148
(k 7 38 0xa3a9e2bc4596713e23c499592b65d455827d0549c368559121525386196e25c30cb30bd1524f493873266654458a312e24cb489f15e2242a86516e56c49d050c22cc8787533430c9b0a924615a618b308a15432922534969110bd3643364b4558912844294f17530c409052b26982f4cd264534bb05097a30c9589f136565850af1272451509198527a4fc4445dae2829952764bc95a6211230d1d)
(br 85
(k 7 26 0x5dc2f48aa825648788f14e25c8b8b71390a11cc9893f14e1652448789349c594832aa1d449cbb4242549895e24e4c4b513212234c598a70e258845cb78430f24a87f14e2626992b0e6194388a10b31066c8991525943aa460571421424187522a25c9197a12a6c8b721c244ad08aa4e29c4393f12e224919771522dc4ad311f42d49b0b127c46834c5987d14e23c8789b2c48492d29249c6c8891522dd1d)
(br 155
(k 8 24 0x1229894b2f49d85792e22ca389f0b345c2bc5a97622e5682bd2310627c5096d25e6c848caf1f42b69d91726c2c50f25617613e5789915a938589331a62645991721e26d5903c8ad20a2345095e26c2f4d32664ac8f05da625b88b93b2622243a8b70d32b51d049c9311a5a84686f2cc3a92b11625c4785093e136a383389f0ae57847a72474494c28711260f4ba85e93b15c4c87d24e11e878b51224ac2bc9f17326cb10a69424c4928af22a1429089208d2d44287b2664fc45cb320a13257a921125b84b90f23a2c4458791421dc9394711d2bc9580fca127c2dc8d12526c58475364cd0a10af2cc3343c88323c5685992e19a5a90f25629a23c9f16e19a4ed1d12b26ca9)
(br 147
(k 1 0 0x0)
(br 151
(k 1 0 0x0)
(br 91
(k 1 0 0x0)
(br 176
(k 8 31 0xb113e33423cd311626c568b795e0bd27e5cca4986288930ce08f2c4a725a5648e8618b526288861a9629e4b48e895a7e254a905082a4a112a15a21cad86723cc314e9186d19a26c49a7619a598b78285230f63348708b1dc8e8671362cc73057a462cc3a88313e474ac88713652ca78731552564e41224a9152c42b92d2b252cbd15a2d4970c32ec19d0b11465096d48c5aa8e6bc51c5e93b4c45d84aa2a56c1526187112a56c3091d12223c8705ea463989b0ee2cd332ce0bd11e578578e6604ac9ad08a2ec5488d0d3475170298b31264cc82875334b389510645c5689b0a134c5a84aa6216a3991129653cac91d2241a68e8999863348a92d12e8785e8b51662ecb3850a1e3342d4af0ad45c4491d19443c5dcb290f4ec5d92329e4c4969b215215212a509414ac468509a627cba9550c33344489b0d32bc4e4b320a43d09)
(k 7 22 0x15e22aaa88912a24498962444549092ca414968830630e648c41a561625089984e4b148cb28a922a414264b31461d43292b0cd20c2cd091422ec8797a27e2c49dab20a245c334a910e8e85092b26659ca389b14e166578bb13e474d30bb20a5546c92122a2c4ad))))))))))
(br 95
(br 129
(k 1 0 0x0)
(br 112
(br 148
(br 133
(k 8 21 0x12c4e4b512e2ca8789b15e21e5491d16514e648911622f44f49586732e3248784e497112329272943257528a06513956c972ce10e4bca708713429c890a748c29c49a4e5684b91d06543c959114c42be5149c94361450d5b25e4cc91a4a12729a508a70d92a6648a90652d443ca52ba61458d3112e25e9591d524152294429951852244895a6942c252829d85192244b3ab62c2ae9420a92b44288a14a59c95a8a12d4f4648bd2d23a8b28b28e23e8214c90a74ac8791d17c988294a70fa27a389112ce6645e96a2ca56ca985eb0e4ac5a96733a50d7f11d14f24e8792b5244e4989431854bc50d5b1a748ca4a4a2488f)
(br 132
(k 7 20 0x539390a618c3e9832865fca794718543c4996d16312e59c9e8979a62449093515e2a453943192ad89e96353414e95a7e2565989e89317a5fc5991d1222c52709298924e5394148c24642836a4a1144b864a6a5145e867166244d9)
(k 8 30 0x29ac3a9251c1c4ad0b1b0e51c588a4a621c456895ad2306cba1e050a8e4b8891524cc3d96f10f2dc4ccbd16621e9886f14752cd395f0b14bc9aab626653c8e9692da4ac5a8b325eb3844a7e29227e9594e112262698a48fe5fc3a9652da24c4b8ad0b14b4338b702e52814aa497f282b1838b064b48e9691492cc5253127e29d2707150c15363c98a6612e21c5ed3315660c52815b21d0f2245294b28ab18a4936a385250f5fc22417aa3a661fcb396e167296adaca14ac38d9a5e0fe9594314e2bcaf93f166928958a6a3a50d2113308b4c44789112668cc1828ead9a73161a31cd6729e6149a98343c4d8af15218c9725618d2154d14e2b61c4b28a75a4a294327e2ccd913148c4ad3d)))
(br 85
(k 8 25 0x1335544ac5488b25a57ca286725e49d3114d5942a525141266ad85892525684898a421129e8968b14fc15a56d330fe4c4368539422a50510f23a8882a2448b48d217a929312664e42b52d1332bc3587f1528e89914215a8295b19225a9e850a2215a33a460bd2c4b30850ad12543c932942544c9352662c4aa8a913d4acb68bd2924b49782a4671125052508d4e4524b0a1e0ae17d111052225984a88887a50c5396128a54c9184b4c4142918bd11243c889922b4d9)
(br 71
(k 7 24 0x12e42d770730c6524b79250ce4b458c9b26aa391107312e28e3182706e1dc2b96f43c698b78d352c2c6a3a8603742d5f01ba4653c3996f2ae4253d0bba1651caba7e23a5989188ea8e42c8890f1a619d2b0531a60a66c8a50d3224959570e64381dd4f27e50ca384290e2bc399260770ea09a6c8a50fe524448a39a60fe4a86992e10a498338d323a25caf42caba8a1622cd87)
(br 57
(k 7 27 0x11d11d19d166928a114a25ea494d1b356c51c4955b1922bc5294d2d22cd410ad48c544498b6ad210e3c9494c41228e8b313621c5294d4ac5dc6754c11a50a12142af93f01d5552bca884d2c24749f94916a28464a2211290849a7a13915756ca693d122504a12de4b4339092ce5244b89b2222d4aa8b314a2b498898a3a4849fa0a24a47527)
(k 8 29 0x1261264aa7a4b45e885444bc92726a4ac878aaa3a4944c43095b27e4bcb293d25643d47131123126a3a8223a4f56911d0a7444878fe2ee26253a9225a4acad892a3a50d091391265048483a84d284969650a74fc4e56d0a152448cc90a120a2144b92b27e3d96929a27a988a492515a1b4cc8a929424e2453d0ea2b41d4930696849508d13912e1fcc39672548e9494444c44b88d0aa1249693f2da1dc4994930221ca086d212444a69a12d2292b28a510a254bd1430a114a49811a464fc95845ace15225c630a132424c6489110a4ac16ca929c21e4c49356c43c2145ea56444d32242242449312e2644d96d0ea6049e8770bd2b42b52d0a74442b5651850b0a3a4a54c4993329249c9c8a90ea4c456819d4729e1649392f192614489a32e24149c96112f5b4c392d09759c84856d235a49f848a9226c2bd2b42c424b312326612a4493d444d9)))))
(br 108
(k 8 39 0x2a64ac919412864cc5e82bc4b8b30ae234ac915444548712822c40af48c4587f14e55c498831664fd312b226ca7a7252ca19331154ac9526a136b19450af13a5645995f28622c3c93328258c892521414c54708b0a94452f1314f42a4bb2a22564f50f1152b44c42b4af4942bd611272a65f4b787d26e3549e92d1524a49294f13a514b095125ea48a89111621c51703e8e651410ea893a2569486526e282348d52da15a5884e9360b11f4be88b25e4544992526e4a4a08ab4c4504a91491364489192b4451d0bb21e4a49894213a4d456d2b12b4c45d92f1175145149328626294858a7a47509)
(k 8 34 0x124a295222245c878958c327e45c978a4a8a4144994249c428a94242847d2aa4f430d2511a2541526195126a2144193915a21e164b0a121094c4950e22342a88494a4542cd250fa4e8509412a24c4af14f48424e56a6e212484509320508958e61452850f2862d220c3b8d213a93a121d44a479073214424992aa2b4bd0e22125785e9862624a93312b48c4ad5326e4549e9250fa24a585211944d849c5795513a888871864f4548ad2d40834245050f2ee454918712f4a993711a5549e92512a4c48887d1362bc4c9560ad4dc8792d22a5a4b19232a6554529452a2194398ab2628e8aa821d3f29a43c918974aca28951125643396315e51c4193914a4548e93d3542bc3388e9792720a24a8bb19d564348a39321865e9450af425311234842bd3d08a9594c56110923a0ae5791228a8b82ad5511254c6a933246484b08c30b226c5794211d1f4a285493a2f44d4a143c2bd251372b4b1))))
(br 146
(br 129
(k 1 0 0x0)
(br 89
(br 138
(k 5 19 0x12328a7692915a50c9591719e4bc559b24c4619272762745a879)
(br 135
(k 5 17 0x123252524548ad29e26c9c9512662dc5089d28a4b4698c3)
(k 8 38 0x454dc448572924fca088d2ee4f408919a2a432a6e20cb08ab15f2d44987f414338a593329c58d412922a64b52333ca2867aae2c49589197a17a5b9c21654dc968b52c255c5093d1625052129e165414a09770ea27c9597d0e62d45b92128a4cd271090ea4ac5585e962504364958b119c5693126e514908b513e9d89d12b4a44ac949534bc72803c97a4ec3f9674cd612824bc8494910933c15e999491ca1644188f16a4ac3a9522dc2bc7285e96a26d291552a64aca090929223c950955442a47d13919a2dcc287d0ce25c5e96725e2ac9484a92f2a4ad0cd05a8ee678e670864d3349c4cc9c90524e5a4ac9492965049592316e29c2f5292044e8a501dd572f270884a76254a28bd2522049f89d1ca214b10973651d09199a48441a2e11e11d55cd38b72822b45a92b4ec9b93326223a9492d10a26e5e867ace2ae5092128657ca793f20a2ac4e9171ca48cd30b11b25d8c3)))
(br 86
(br 78
(k 1 0 0x0)
(br 138
(k 4 8 0xab21e34ca8939102a28af)
(br 97
(k 1 1 0x129)
(br 135
(k 8 31 0x192558478c22c4d90b21dc5182ac4192d58c519734c44d5331a65148e8a98c928a858690a32a4325392a228e093324d93022c454a521565dc5192e09322c9f0ab1361dc398871062540a52aca587d364498871022c6649452726697309309b55cd307312a0e6948810ca604b986d28a52c2043110624c9c93e1512c4971524b4cf0438a88e658c24d291520c4cf1a628455d3125a5a833d5725a49c508bd2dc23c938ab881324989730e61565e8d31b222c8938426e5149e93324e3349a9390f24b4bc8b50d62a4a4b0a9594f0b12ecb4923)
(br 142
(k 8 33 0x1560a7224a195315e4ec5a935312918a393b33c0712acc912e998678678cab3825d7b2ce50c51d53276a0833d5112a5043685e92e398324a720410cab8af2ca19e499a11756142a8d34dc4cd710a99574ccb9941156514a394b0cf11e9d891aa22042aec2a1659d391371526e4c498f13748c858b717a4ed310a899e97834d390fa4ec499312c42ba276a594510e679392a2604a08a2a8e1d485867912152c9867b5619e4988131e2f4c1a527094f24e5a49f8a51765248b8d9)
(br 93
(k 2 2 0x828d3)
(br 139
(k 1 1 0x57)
(br 112
(br 85
(k 3 6 0x29c4fc4999e4b45b889)
(br 91
(k 3 3 0x26e13715ccf)
(br 154
(k 3 6 0x27c4dc6499e4cc698a1)
(br 133
(k 8 26 0x14aa295e10a59d2911e1264b820c97102184b1927146214a708d15e614988290a21cc4b8a11264482055f08155c9892728e59c4312712e59ca3b462566985192709721d4b1712c223ca196529651c539215dcbd1231b24c4ad98930e204a59292ce51d532b24e44f89b0af246194a1899a522e29794b24223cb399e0328ea2044d86b12628c698ee27c0ce50c7731e364a08a510615c5a8a929627c9799e5fc0ea5288e4a42ae6795f3165dc9594b0de56c51ace05eaae528b514624ca70931365dcad959102a3812caf15729ca392f2242952732433c145292c45dc67826d570a54bc958e615722481157594295470a518457c6b0af28e4ac91ac234c204a316210234c5794324c114a714149ccd)
(k 6 20 0x19256c24c3244b49318327c2ba6e07324c310ce5cc91840819d332465644a8e6504c186515224635893137266a195e678ab89323c12a594ac95e26e50d872e256c52d8b1374b44394e13d29d3b04aa66938d3)))))
(k 1 0 0x0)))))))))
(br 83
(br 78
(k 1 0 0x0)
(br 93
(k 1 0 0x0)
(br 130
(k 6 24 0x9d80749e96a224ab0ee4b41a4af1490890ea2bcc92040ee408b20894dd7d0ab26c6c83486695e3286696e0cf2bc649522b63648f0cd15e5085792a708919a642c948bd)
(br 138
(k 2 2 0x33523)
(br 144
(k 1 1 0x109)
(br 112
(br 132
(k 8 28 0x9dac265c218ab3064d494a8e1569399313f4ac9783588512e4ed431ca2868e97a03296151cc88791614ec9693f26a574ac89515654442ca12be1569797a2fa4b4a50971dc20c959b24a5230aa95e6783d86c83291a1f4514a905f23c42d2948c1ec4d9832864981e4650932acac9432762344f89b0fa1fca503284928ab090b0ee4f4c295d2ce4d4978a519a4a45588333c2ac713242bc28410d2912e474728852f4a3097992334d303a8a31264b4bd16e33cb1)
(k 8 29 0x2c617ca0952126478a48918655846716111652411ae60ce2c8418ee24695830a5a54419d291491c4bd032aaa578e51364e44f814a45844a464cc9597a6342c8919272bc5189b01995e6787f15f2d4c90891ca1069894314612e9193d2562464693915f4a4528b513e214a10648934a47d08f0a515e3942f897262949a617a4a8224a391e34c969620893243395725659c428831a66685840a9584890ab4cd2313362448c7b2f4b28498a2a6657854ae214548c95091912a889196a089584498e212a9c897a9216a5849b9392929885484797a5897d0194bd48c4087b0a94ccb28b12dc4bd290fa2924e4525290ea26c224b111a2dc19c9512f2bc2bd45057929194a914923ccf0cf28a11e9b9a68e93f))
(k 1 0 0x0)))))))
(br 94
(k 7 31 0x11713119a4a86ca1e03990e07b5849a8b111e4dc3694728ce12764fca184cce1216274419375cc4fd2b2d22169181127092b43c728752ac21e21e558c92ee4fc979232765c4b19272561dce129443c848708ee5fc72955276294a189d26e3249592e4e4384849390e61fc9389d2165b8bb22e508252698a30d6709432566149189d27e5a49c9592762ec678af1522248b9151b23894f1864148e921)
(br 114
(k 1 0 0x0)
(br 97
(k 1 1 0x123)
(br 78
(k 1 1 0xd3)
(br 105
(k 6 26 0x1374c4a110f294b50da2766790912e0a13348595e0e64247d13725442c879062dc2dc5255b2164490527e708708b7514385210b519e6488f2462ec55917)
(br 91
(k 5 18 0x14a2c49483b0ae28c3f95b3843984d9b245c469271522d49190b)
(br 139
(k 4 10 0x2ac15e5d90f23a2244b9b220c9389b)
(br 145
(k 6 24 0x38442c335570fa4f4449551621b29593f0ce51caf0c92ac418b526e0573243387712e2a494a0a2ec4f91529e474878cf)
(br 80
(k 7 28 0xa5334a093b0ae10e2995e1565180a533497947152c2a5628c890a51d442d291061fc21c932662165881922b9564b4b98370ee2a50f0ab4c443c9b0b12d414a5893325a9b82ac9f9333243b8579120629e8b50d920c4d87f2621d43246c9268289f1da1b25d96910b21e1d49d9092564b921)
(k 8 27 0xb11925149e92914623a5492115727e225090ce0ee2bcd908d42c2a4870669622249707726e414548324a91f4a509327e5a81628e99a2a49694110e19c5292120a364a288925227c41a621262d4848a52fa19a9b8b12547681f4e123a2543b86491d2161dc9488313e669412562c4438a52041524145592f2824a451d1d1121374fca29570cf0dc978b521657867a624b40dc33a4219e3b9c215e8483b467a3a4b43484d0c21fc6c9470ea2944192e1c295887146329364549381621522d46708e16ac992d07333c438364a2949335313842d52b12a4d81246786d0de2344a8988ca4d87315610c9f0e128c0710b220494936134c18b5146214b127a1944992b25cb491511256ca788343c43cbb))))))))))))))
(br 89
(br 112
(br 132
(k 6 17 0x9387d2422a4b792d1532c4a28b710225e3952913a0559b2939211754a4bd09da7a678558bd254156678b12528e923)
(br 108
(k 6 22 0x9193725e245550a997a634b0a561f428a9787731a584ad99e60c99965444244a11310954bc589652ce4ad3909527c0fa488832c641491933162294b48a12569e9411112622952d2924a456927)
(br 80
(k 6 24 0x2562243d95b2f21d43c8bd106164c28992d203b2f44b93d25a94894a722542724e8b51441e41d99a2a5111262b458927)
(br 158
(k 6 22 0x9792b35a58cbb96513e2ac34c82a925544c85552f27248ccf2a613e49891912888ad1114b41f5210894a458927)
(br 147
(k 3 4 0x1652f51d0b0a3a4a4ad)
(k 8 32 0xb127626e5949687d2ce58427c13e9b8a70ce578b71311dc2a4b11455942bc1bc3b85b0ce2dc891065681f4a911a9689882a56f4dc3c94b29e4b4a88ab4e426e539492f264cb994f2a654410c770ce49a3a678a897a16533ca49614fc162a8a560a733448cb299e26e2622aca91ca274a696526a59ca284dd9d17a6449a85ea8ab09711554842a49b8b209566d5116a12a2a4b713112a2a4a29651561953909b86533c5aada0e54c4d31410bd0bd54ca78aba6e12a5b84e9a6989651023c87d4744c45945595aac8484a90d34c52d1321caa4856a5e9989993719a4ec4e96112aad89f89b8751064bcc58911735548e99e60c16a6789954415267a8a54c0b299ac24ac16a1f430a661649795526a514d312f2245d4ca9352b25e96544433c1565aa625243f98712e6145b85697a052b288911d514729350a2a3a4c4b387d26a958569522625885a8bd4845284f92f2ca5144893957c4c53f2b648d29))))))
(k 8 28 0x2f409148c698a52f44da6226234ca588333446822a5ea625a92d0bd28425e8893211d4c4b71234a414e489761b2a188aa421425683f8d319a82850a921aa548968bb42434c988d519a9e84a9311762dca194927a998292b0a123643e9371292b4908a927a2725889b0a52d45b8548b51a65444a8a12124a4cd1293544251d09107d3555545c1425b98604b97a225492c22a4999370a5212252669b222e9c88ba462724249513d24653cb12aa4542f5110d91aa8e86c95a2124f42dd1130d0f))
(br 86
(br 170
(br 139
(k 1 0 0x0)
(br 80
(k 1 0 0x0)
(br 97
(k 1 0 0x0)
(br 138
(k 2 2 0x5591d)
(br 93
(k 1 0 0x0)
(br 164
(k 1 0 0x0)
(br 112
(br 103
(k 8 23 0x206aba460e699854c8542c4e947091a069885dd532bc23c931b224623d2d1411562c4a39774d4b38558732a69793b05584e8ab4e4cb889152574bba5e4d4bea1e2164b4469772b250443c538854bc9c89b296a281129094526a4f4488390b2275051212ca515571325a4988b128e4b46c86c9574bc4d53b4dc53c9694733615c829392625fcbb89f2ca2c415e538a2aae4e4299772ce61d0b10f4dd6105904995e1364e8cd25a4841d8892a42b8428d323c12a448e62624856d095544126214c920c4dc449560af2244784853711e3989d26a25498971154214448552764b4579531a616c4d883156484154410625442c96e2d42dc558650b22345a89315e488558c913a164711752c51d)
(k 8 25 0x4494e2162a691a42648c492e4c49a92d13113148c9097912a4d409729cbd11e2244a893474a9089264485392b20892ca324ad9591324e45792129d6913126a4e49693724e9f82de5588d0952bd232a615c4792b25a564d9075112828558a943c11285a7a15e48c55cb690256ca392727640c9090f0972ac48c4ad3121e6c89192112649c55a7a0ca365610879b24189093f2464bd370d91264749b11e13724c55890a623649586ca4e2649e88ea5e0cc8594e6684149da4640c14ec2a3a5b4475990625c44d5410a70fa5493a04499a878851224f44c93912f25c909231512668e95313a5888e84fd03272214968af27a42d2312e43cb503289d0ae2ad232dc2628590316e2749b88592e43cd3))
(k 1 0 0x0))))))))
(br 88
(k 8 39 0x4b935246264468911164fc3888914e2749c83988910f1f44888f12d4a44699e5b417a9893534a504469852da4e51d0bd1b2858969370fa2249a9311a65284b48e84d0e24cc52ac2069a1e14d6114a29c449232f2949a5142234a085ea165644a4d92142d213a8793f2a627c9a89b15622d3104c51d33cd336250c498992b24e45284eb0a13134c4296e25e858a785223495096b0a4d52b11d2629386c8819474d44593f2a210a53838935474b69392166682a8d312222c5e8ab10a3349a94111a9089095725e12933c2492d1564d4b188b0de15c4789494e5dc5b8a148c31291a6e4ac93a7a25a01cc4da1e504a7a5ab093d33c4b52111a284959272d24fd651da45c8a88128a242284bb0a130c728c9)
(br 158
(k 8 38 0x20614e169584cd33c64a4655c334a110b2d45d5210cf5bc33c9d13324c40cb494b25627ca098125e5bca79ad1161d4908932ce284a3a522ae51d3b12910b33cab9412c25bc979672ee51c4e93b59454c94a6a0c929c4b88d0e254c8188328e4ec5aa0a1470ca54d232546c82a6a395f26a5043792148c4e92913e594449771424bcb392b12655cab02d50b4a49596726a4ec9989d28e414d309c9922a6325631a64bc959294dc27427e5394f2d497967145152949570e24dc958d94b4192594a084494e859372ae6149a92116a2545593b25a4c46ca4e70848c2ac9d8b190628a3b9731534b41992915e6794b26615cb289f38425291ab65fcbb9572ce2469b87327e53c4d92f25649c6c90b2dc618e51764548b90f)
(br 138
(k 2 2 0xa090f)
(br 142
(br 82
(k 1 1 0x91)
(br 164
(k 1 0 0x0)
(br 139
(k 1 0 0x0)
(br 108
(k 1 0 0x0)
(br 159
(k 1 0 0x0)
(br 93
(k 1 0 0x0)
(br 97
(k 1 0 0x0)
(br 112
(br 152
(k 7 23 0x398b7947266574458ab334204d325a42c33ca896a15e2f69baea0892dc40c44952124858b51024e82bc4e4b509351c9510616a2a8490b5684368a90908af30a679050aa3288289a16a5585d49d1523083986796a575510af2248588111e3485497a2a64dd350678a92d529)
(br 148
(k 6 20 0x2a4584b510a286379414dc50cab1c14bc438979370b70e22a443acaa784cd4f42c50ca7206678679121543a8615612f495945)
(k 8 31 0x48d6113a5a44184ea6e1920c910c26e3392e26a45905123544274af25a256858a1acab084ba4209d10cb99030aa2bcb292d24242cb50c94e4a70bd2dc6986483789ba664b4b9ac2104d484938229ca384dd4520a2d44dd3531e54c479522de4189c8e22820ea13482ac24bc590a942c0ea9c92a16a3085491228a254ba9812822c2648a9156ae8b69a128a53ca097f11243c97871096a665ec388b0a725049d9471052249aa6e28ade896b262559904d14e5cc9689d31e20c8190512ac483aa4204688f12652c8790328e5fcbd98f2f253ca926a64c41841829c494d4c78672da648711432a629c5a93510e5fc46a72b098925e484aeaca14f4e5710c92c2a882289b84d537124538712f2184c925a254b892f242c8826e574c394b206b79672ea42c2c84ea9e2cabc86525a4d429ca908951c1cc82b1eb09213525c44a8616145b40de57a6e59c27482951224879655a4cf)))
(k 1 0 0x0)))))))))
(br 97
(k 3 4 0x1614a4a290f)
(br 93
(k 2 2 0xa9921)
(br 164
(k 1 1 0x127)
(br 139
(k 2 2 0x51529)
(br 135
(k 8 29 0x4dc5589d96e24c4d96707320c6494510e504ae87133c5e97911242c0a55a4548c29630d2adac220c9690b16a12619c3b8b096a20cc384face25c12240d3b1525b8b28b75a44d8b090e07359443af26781da8a2b61ccbd4a411269a9e1922144789f2ee56c4584d0aa20cbc94f25a26e529b2091192678693265dca09334d4225271273344a84e5851929584bccf09d2c655c9c9511521d4ae96a24c509931465cc4a5451034cc24c5297a15666894a4e13a95828cbd42c4a53508f24e2f4d90a299e96a6270923)
(br 145
(k 8 33 0x4b455c29c4b92d0d61cccf11a8288b16d2f449caf94310e5bc3994f16a948414cf5cc32416ccf1610c917a56d2928219e132328c9112a285ea62102668a28bd2550b07125290856c82ac22626792119a2485e8c923c4149d15b25a1ac5a92919e49cbb9311cc33c5313926a312b084799a9b95e102324a11474ec17d254af25a6c83646484b99a23c538b542c9b92d2765183249c99e19e669560264cd1164ec3e88a1a4d91524e49484394e0cc64821ab666c5192d15e2d4af855cb099e61c9b8d919257d890651312ac5792125a1cd770a097a324438cf0ea28ea98a315e57d6d1294fc28a6491a24254cb792d1165dc4687717a3249b8af53c55c9b9891574c43654f0de2b6bb93a1b25dcc58af16d53d2f40c2742f42ac3b99e2841a4850d6b1867b3e0d2c397f36662c21d772de28e4a53b10348440d5f26e2bc9392b29e4bc2b96e708d3)
(k 8 44 0x998ab8af2d226454869282604b9ada2e2968d311e12b25e62cb195b0de6d44da7e51ca59572de34c4c9592e2574a88a899e4c49c9a50c9654324ab91e39482895027c590862a4518751263244d94b256285292d4bb8cd1310b54a4b9867a5a16aab86497a4bc4fd2b4844fc988988a54acab89714f56c4a94b2eea28648a912a1b49d42c42ca294726e4bc959124d43353b053a8a938908508af0a73244e52d296948b396a19e19e6494b2ae414288892745584ad6d54c42d7913151c4a89599a17a93867a6e4ec9ab0a2b609a27d3f1361162bca70c90d4a3894aa60ea2885291e274a89310c95141069599a2562f4948529922743289b10c4a4d30c0a524489f8939924b46695728e694a290a5dc4b86489733c4a4e50c9415610ab96d15253c5dc8130e29ccf15619e649290d34dc2a49497a2250338419e2f433d0325e1cca393f24e5848592b484b7))))))))))))
(br 83
(br 138
(k 5 20 0xaf962989432e64a4829212922ec708d92464ec998c921640c9b93d)
(br 149
(br 145
(k 6 22 0x989452524dc42d610fa26e9e82d5111426485e90a4d42f49a93712a5886490b4844a4b70559422dc948bd424e10e109798928270aaa1f4589292ea5949a8a528a53c5b91d1426c85a9aa34ca58bb)
(br 173
(k 3 4 0x889270bb4b42ecd3)
(br 166
(k 6 21 0x10b2624bc42d2927651c42cd30e52ca2d4699454744744cc95216aa885a5a14a3e88e962142649c215e4dcd90e1484216a49310fa3244c9391b2445271521c23245599926e2a4a19274f46a8bb)
(k 8 37 0x8580cd0b324558b50da2949684194923a1fc428b52962c4aa9350af8952de51cab94b1624d4978433842a4890be9894f2764dc4682f95626642ccd051a624cc469431564dd2711d4844c4af272264284c90da5e8129285611624848e88d2f4969692163945787299214c318294418ed25a5d49a895262484a597a395490e219aaaa12050a1649c9b8b7262484e14f42c25e93326e324d912e0709354c49d85f1922ac4694123a5e8911362c49e8cd0b508d364b28b1a164a4a093d26e26c5584499260c5885316e20d3f0da49c4ba2204496a588a119a6a89b85aa524847294505f1126489529e1628e8ab16e0a1192224e11aa2ad090da25cd301ecc910a2549a8a31062dce12424dc444d31292d4938e51b25148e86d14a2bc4b8d51f4284bb))))
(br 152
(br 106
(k 3 3 0x2463344452f)
(br 114
(k 1 0 0x0)
(br 91
(k 7 34 0x15211d19cbd2744589b1621fc66833c952d4194590bd2042d88889d51444467a720792544d9560894744b14517a948a30cd17a4e4a8844a3a4189b9232822a50511d34c51c529372929689f3842a49911128426e708bd484488bb1b249c85909)
(br 62
(k 6 34 0x11d09d93e5dc3d9572b64cc9e99315625c2f95128e2c419eb49491528e96a16a859213842c4cd29e2aa4489917649c3849b0e1294488a128a424578d9)
(br 132
(k 4 14 0x4b4559451b219c4f9551224844b8af27634c4bcbb)
(k 8 32 0x4e45550b1320774e4bd94930a50c9a93a5449489c8bd40c12a3a9352524e45a95215e4a53d25a284444d3384384ab10b0ea58825e42cac88310e4a44bca52964e4bd1324f42c4cf48c2992d29ea384443d9350ce50cc29492e64b4559471261fc458a92762244a9c24f81c4cf4844f49190b17a484549291428282c6859232f4444a116151c51ca52662169496728653c588ab2424149e93713e93820c458af25228c4e8812421474a4b51694d49c9490b1112b990530a0872665e9352922765a92a0bd25494aa216a254d302f555224a93848596729e2951d05a8b1156484529c24d80ce2bca2a8e4e4a793548c4d92924e27c508833644888188182f51d554be9a530a504a484914a4484492a4bc26e709730ee24c5293325c6c94513211e40ca927217a8884a96a2444f89b8b134c4dc44a0a2725082551d272414908992ac4450b10521693929334484bb))))))
(br 142
(k 8 31 0xa48cd26e1844088f1472f4559332a217a42485826ea397a16e6790b52417aa09512129182bc4999e42c91933149334525092ba484a913715e478a290213a2f529024ca292f1065ea8e10a948b72064cc918cf2ac891091030c628c4189716e11266a924d8668156b9aaa5e933252388329a609d19e4a4728852247d0d319e5a9c202f49d0b74dc5588f3425c4c2969136444444b514142c544811a6564a4aaa4a9092424a464b2e112588578a397a564a88d309b2d43e93914a2c48492721639490929192b680b73845ea764849a95725a4dc9487b29626e678a6a16a48b520634c998b114a48d6129e3546c8bb)
(br 93
(k 2 2 0x524a1)
(br 62
(k 8 32 0x44494a462944492f16e33c9689b13720616a4d49693f1522dc9b96329a192948971233344495944448c8f0cd51c4bd094f41592762852f29a5fcb18b72d28888910a2544b95514a51c8292d5242aa524489092ae52cb289f4449994d1364ec9a92912e2948184593d0922144088f21227c8948409140ccf2c41654a49688519a5486496a2550b384a788484fc969c258c498492424cc5188513a9e88130a1dc4489b3325244f458a1653c9b8b7222939450b7a5e4148194729e23ca289521648c5b9a61372522144e9054f44094512a524d91272bc728d5)
(br 130
(k 6 36 0x15d09e83baba5e44283b2b69190912a1647294710624c274ab13e5096d1524ccaa89b2827091109533c27a554e12229a8b729e34c96949067a6e4cc8190924642c9394f1a6585212522465e8d5)
(br 102
(k 7 28 0x5149c95919226628a40ca89592d25049ba7a27aad93b10658d2f0a626c8488f28649c8589d8215112122c42995927242d230ce1d4a4ac221242c418b11925255503a9451223645e8b52da50c6493948c859121124dd2113e53c6a929)
(k 8 35 0x1ca44420d230a28a54a4919971ca2223a9472e62c225281a6a093285413246c8949a617a48cb704e8a548c7289725e9c89496222248cb512933c0a39232ba6489711244472885292b08d316e5087116233c9aa1216eaa84f8b529a4e46993526e50ca08b1212284950a912a4d9c2088937584a1292968324294c2a8e2bc6c8a326650c3c88d12a4489f2722447294532e4d4968b5014a51496ab61d42754330a4d442ac2709330a60ed4248913e2447282195e25a5a8d9284aa8b10952dc6796d1364dc88a4e14949d4f025257824a222524e94726a26a8487132433cb70d32c405baaa888931a64d44799e4a89788d2ace104bce11428894114a53c9490b2d43242850b49c2852d1273953d0979c250ccb97326e51c998712f25b49390924642c588bd0c94f47294f2c2908d5)))))))))
(br 80
(br 149
(br 144
(k 3 5 0xa490911248d11)
(br 133
(k 6 15 0x1452922540d66688908755caf07b2d428ca3a62102514969312525283b8de1fc28c8f1612c421c9f0b526c21ca9)
(br 158
(k 4 12 0x5496d2ba654c287526a25498a2226e5b8cd)
(br 145
(k 3 4 0xb2a220e284931)
(k 8 31 0x27417a4fc28d31444a29373b43f85b8c325a26c38531156698af2720ab43cc91ca22218634c3f8812dc5195113a4a443c7b27227c5796a17a4b830d112ec66814534ced12a43cbd16e2529f8a91762bcb38c91ca5550913151c176ada2e0a0a224ec9a9da2d444983096a22ad86a936292b289f098a1227c4d94d1aa55898a8e2a6878aaada2bc5b8cd0d545c9b94527258464a4e05b8bd444b694516a424cb9474a56908921e2349693915251412a87a6226a6489f27e23c4d89895e394668d530a554618bb12e56c8ba6621245c9b93b1362ac6688927e4e4b489718624e64894a626c85d852c5046997a364b29492865cc5252d14943c4c4a29495e40fe5d8b745c3649527e1f4ed4240573b4988530d22343d877424524b71b24dc3e88f22e27c4d8cd22443d6d1ca35420cc90712bc365352722d4a50c2951262708d9212254619472aa24ead93f2da2ec2151112e3946a884a2e324b1)))))
(br 152
(k 8 35 0x10f0f242c4b87511249c0ea1464cc858f2708a51122acaa8992f43b4af12330c4444492f15e5546a89f14a20c9392321630cb727a058a8e17a2941a4b516217a9a99b11628e4385892e346938329568780fe5a88b28a21c36a1e4f9c24f449d0b13726c6a87d15e5c461a5215e5d8948699121649110b1629c82d50b10b4446a8999562bc818c32aa27c489293344b4ca96111226c4b95f15e2dca295527627c588949a68485b89f1562bca912d1a64d45a8d52764cc4d93720621691a86066b1a4a4298892ce53c4a55b13e50ca38af1365845ba4e4dc3a85e96a4cca493915242c9e90321e355051092524f4b993f136334918a92764cc4e93718640c879b205742c3b90313728e5c4b193f2a650c57923216949050e14b49993d1525544d89f272244848d91aa2ec6191e246908e5)
(br 144
(k 3 3 0x10558452517)
(br 145
(k 7 35 0xc928e4d48192902522044587f29e2a5032ae51c0e2849b242c938428ee6483a92d2524d4bd0af26e1c4a5384384971111529eac21c25a8709622525b8a09ca0ab95e2a64e86f1167087f12a56c5e88f0ee4cc8196d216192848b52222a42c8579ca20c4b92916e8291721e5546a89f09385490e51d4f30c698bb)
(br 159
(k 6 30 0x1091469393b162109384bd0c90bcab9330e144434c5310b1ac238970e12e6a38d510b27a6682acc90a62c48493e0d927a93a0a2164789b206222968c31ca20c5255505e9c2354588c94dc5b917)
(br 148
(k 8 35 0xa51272f415cab10f224548699270be5789b9620a543c4189d2122f45852d15217c9c97f2da1f49396e14a6c9c22ce8587092e13e5d8c30d93546686981025b86994d2244788b0b528c9a85b94a29a4f83115609d224c90bd42ca88a93841462ace110a2f8214e11925044f8b54ec2ac7d43c294d915e07d05b90a449c24ec5aa2214a5d83d8c91b22a49390b26c43c649032164b85ba7a30c668d55245146a8cd45c13713749c9e92f22259c819921eca78770ea34c6145e96e3645484e9272bc43cb112e7085ea162ec8b89b1863346d20a24e4f4c295f2964b45e88f13628e9d8d31aa4bca49572662ec8b8b118625c5a90320a4dd43)
(k 8 40 0x53d0915b14129499a4e51c9a91702ea5d91728e96941424b294519a11756d350bb27c43d4b15334c43d330bd30c9d8a91273845a852a163946a8c90a54e54905e8e11863249ca1e4b84cc9ca1e49d6d02f4bb28234c668e54243650f10f42c6a8ab4bc4b43253926a45c6d021e365272722ed49424858b122424e6693614912e6c8b125e45ca0aaa2928185248b88316e5b42988927226caa8c34246c8c92168285bc2d50b126394558d51862ed4914949c9696122e335110ab15e26c4f8891c2478335172221c25a87096226a64903272415370aa92d49c9b8c950c514a190b1524dc5a86495e34c9a93316e40ca989725a23d3d)))))))
(br 77
(br 91
(k 6 24 0x354334950889c23946c89d14b3544452f0e69885a8e114a2744aa7a085474ad8e50761249587313a4f4888d55541f52d0cd112948a492f45482867a4219a4f50909116a61866a2e49c85903)
(br 139
(k 3 5 0xaf12a2d4888d3)
(br 87
(k 7 28 0x17c372a4950da4244c92111a12c40885026e9899e8e9090811124254927a112908ab11e2625884a9266683b9221624f82c87513134cb525a16a9488e9927082c5374ac3b440c8e931216334891294bc8a95b2ce4ac4e8b119c72812b4dc9a9614e4950f25044788113a222aa89f162424488c92524b4a491520a474d928e49c3e8d5)
(k 8 29 0x13d0d324ce120649c619211122a49494511e2045581c4548791022551135467888815666a3a2a43852125a1a42d4909a619a958819120e24e8671025146a91124e9885a9114544852907d30c30c1dc9e903256274e10ce4b46a92a2628596210f2c44aa1239409d554a095b29e5844792b18619c8a881222474949271aa589b210e2d4559731b21c45187714a17ca390920a6482164a4b520a708cf09f822905274c92721648789912634c5289f12219c8591230c5184e8ed11e2048291d28a4b48190b2422ac67a6249c384cd0678fa224a922a3644a8e51aa42549))))
(k 8 32 0x2c42ac6989314647482857a4627c891762463e814a55912878589aa0bd4c4c31310b5084855a5a2122ac4493710e5f5054c4bd0da0fa58a4e27c3d8256989730d250c6c97a5449c87d2da5851511a2624b88aa3a17a4dd0f10f2561271443d90f2443287325a6182a6849371862c5271852bc9d8992942122c52b14a5b85a91d25a99830d111122948e8991b24244ba5e048a224cc3f85730e1dc3aade19c224b994f276584348872d22892d28651c5190521e2645291d0fa27d230991864dc939234f42ec559092a41522ac9996e6a86c90917a8b847491a621943988f1aa698364bd33495))))))))))))),
(br 137
(br 138
(k 1 0 0x0)
(br 150
(k 1 0 0x0)
(br 94
(k 1 0 0x0)
(br 102
(k 1 0 0x0)
(br 105
(k 1 0 0x0)
(br 95
(k 1 0 0x0)
(br 135
(k 1 0 0x0)
(br 113
(br 106
(k 8 30 0x26e1763f84f0c92120fa2b42b42047d4942b54908e1dc1848d26e29426e9a8c909a5245688d1525c96a1423893e16a21c3f88d1424e804f4a4a12ca4243a8cfa425b4b50a12423f86d0b52443b88d1564f42d4b913a4d927125364504d105f24a608508b92ba2b43e86f0ee364cb07f59c4245098a1910fa494a3aaa4fca292711a27427d211550f21cd3522224a284a927a3444f4c11764241fc514568949632da5554d26a424b504e8a157cd913551c365711252343046306f21c558438912ec90a825b8649ae1824846b8549764782dc2dcd72ce23c3c89b14232c51451d29504628c926e5485db0e11e14a6b97b10e5d4a396f06d504c10b6952264348c914a3157906bad6428468c90f23045d0bb3443781cd4d1452849098109b5b45d8a50ba5bc5c96a0508c12d4438955a4bd9630a1514448a51a22645c9272de19c6288f1ae324559211f519)
(br 98
(br 140
(k 7 25 0xa13045481f4c115622c264a9194c687f0c114a2784d0da0279824b8cf0fe27cad93b49413d511210e4284c707d1e46483e8c709e1945b8ab1165444f8c90fe2ec8d121099194ae8b7176a684fd252c65ad1d0bb2baa28548972d611a428f62423782a44992e31c6783e89b16e2a44c93e1e45fd75075304c389895f24e4fc9bac61a41f4428c118e5c89a95f19e5949493b23651454d2124e2a5251922ecb50b51562ecd1)
(br 71
(k 1 0 0x0)
(br 93
(k 2 2 0x29432509)
(br 107
(k 2 2 0xaa969)
(br 99
(k 6 18 0x1f423627cba84bc9330427d09554b51722944dc9b2e21290ea5a89d15a234d38cf2b660cb89592a2535630ce29e4dc979512122748e8a54e425d3d)
(k 8 24 0x48424a19e8495222c4ca6a55cb2864a9a34aa295d2fa2343784f0fe2842f62626fd374d43f84c46f494d38498ae9572ca535371022ac2347d1571849f0608fa424cf155322344648c10c1424691091352c425cc115a5155f04fabe1fc3787d0ea15a17c3e92e9485dcc28935546790925e274a3a721354dcb92d44e45153f24a0a606d5149089a9925a89bafa28aae93e13e4685a8d21450fa5a99e26a3f89f8d11422649493b28a8480fa5a8ad554c10c92e56909085b0ca1e4b79524fc978d113222c4e95d0de2343f94519c4842da9093e49c468b91424bc37a7a2de55413e648499823e8d109f18424c690ce12e4587f0f21824d827cbc92925e1fc40aaa4f4b78670f21a4679560e69c95128a16a508b914a2751d01e58513f1f461c9b0fe33c27d092d44dcab0b496aaf85a93a4f4ac96e0b50de5c49489930aaa89d14222cac99b094aaaaf86914a19c9e84b9291922d4afa6e16e3f96f25e24cd9))))))
(br 158
(k 3 5 0x5488c8d723a55cc1)
(br 166
(k 6 32 0x2a41355a4aa8812ae1622353f25e64456a4a524b391d262224424d11096044949d1692f255541232073474909095d4b53246b8911554e41f55d11d2dca885697623a4ecab97b2de53c979272a2214be9692bea2937)
(br 104
(k 5 20 0x5aa4a1f4b79112b255ca393b26253c979092d24e449c5b94511a35cac95b50435c8e976364a8937)
(br 142
(k 6 17 0x8d1b24643787f16e4a44d45c86f0f61fc5399e27c18267ade1b22896a182a88b48b48569b22e45089f4fc4c5210cf58c1ae568a14e458ca50e214f555510c11224a85d43d96a8c85a9766489d)
(br 80
(k 4 11 0x12f09d33c5b88b3045d89f14e1fc378a9)
(br 174
(k 5 20 0x2b4cb16e2526386f0fe29c6794111227ca293109a99e31cb92d4504bb12235cb388f)
(br 162
(k 4 14 0x4d4a39692da2c43a9391221acb39552be4dcb5)
(br 155
(k 4 7 0x64af20de9092f15f27c5b931)
(br 140
(k 5 16 0x3ea6a324989211121643f89f1762e4b5122594a897d)
(br 74
(k 6 18 0x84832c9da4a3049489919e5245d8912d410e608d924e5445b8bb1225685492f2a2524ab027d8b494a48b727455cd70ab2e4b388f)
(br 206
(k 7 25 0x25c548ab1762e45887718e2dc6b89f25e23c3f9390da17214125c4885f13231c9b03ea4a4683a95a24a594ba93b212554528b123622c488bb28e4bcb09490ca2e55f1092424e49f1351354c4a903249726cd90650fa3f8aa89d2dcb5)
(k 8 34 0xa910a928fa5bc9795b29e51c4d9490ab2be55cc09692de2a4c692f28e524c49750922142eaaa4ecc92722ec4c8b709703a93109f1832d4318c755497a4a30e1f4cf09a8fa9386cabe6484b9561524c48712f2dc29cb1176544ad0a088126231c4589314e55c3f8a9494558850ea224bf95529e4ec948b724251d791220d9324548a0a721c4b88811622dc3f8912a252859492899252584449312d4468ab0e22c46d15f0ad09f9366c939176928b10fe33c5b93a08350431c53a4e214c497b2be21c3f88b13110e5d85a91a2dc488a90a52aca89720972a4d72ce23c0eaaa85e49706584e9362dc9717622c2d48312656d3f17219c3b85690e31c4fcd716d10e2accf14119e9481dcb518e2b52f03f09e33c5da9e929670ad23cc1))))))))))))))
(k 1 0 0x0)))))))))
(br 95
(br 108
(k 1 0 0x0)
(br 97
(k 1 0 0x0)
(br 142
(k 1 0 0x0)
(br 147
(k 1 0 0x0)
(br 116
(br 132
(br 138
(k 8 25 0x1433544793f2fa4f44fd711829a888ac231c445450c71241246aa9a14a315392a259c29488a6214aaa855899162204ac8a74642be9a94d15b15d354bc91127a9694b29259c409312aa5153b13113b52d5716f2a2204294c12722c4ac97f2c22b29e9672ae8682b6638969069d96f28a5cca59572fe4fcb682696e29cb39512aa45c0fe468c72a255ca295225a608a51724e8a2896a764e4d497f2fa4fc26c608a52c69e8a1ae6534b885f4d55844d429c5f52c312afaa22c2549311431362a2c5ace16326c9896109a17c2c4730d53146088f1522fe2865cc8330e4e4a507d26429c4997228652d3534d2f)
(k 8 32 0x354bb142294488551822049c94d0b1026a5a6a8a512d5543147111a5b4b89391062e4234528b94d42fa62a32176a48a8a9a59d230b92a24d4aba820d529a919690da23448c6288312e524a09874b4b51552825343155b52c514bd12d04ecc55155b2fe20c5c967292504a693544417a4ec41941172524b594d2ceb2a6257435422261cb79bf1369695d1562745b8d52ce6295112d5b441949172a18ad9514fc04b31d3509d3044b8a92925045c8b529a8b82c2a2969296b28711062e49f9492ba3549d88d2824b4a194d4bc16252d234342866a92f26a5b45086aa9a304548891412d43552d26220488a4212d2620beb6951272464b3a8671c274d72c621c3988f0a74ec46455afe5242f49ca8a14e9788109d1491025d4c79672a258cbf96252c9c95529a4d42fe5a94e8688baae2625c8608bd1a6528274bd29611c3988912627c5c9350a74342d4bb2925fd2112d4fd3d))
(br 107
(br 94
(k 6 30 0x8fabe1243188d14259c4789092e54ca584da2e0fe5b85aa865644493b12d444988930b1464b18670f21c42f8b915216a9a93f)
(k 8 33 0x5a87f28a9497f11a2526a9772be9d9573065bcad85a85b52d4a4528afa8a55c5e494aa22b6569690ab9414344495919245ca88ad1022943a95b30468a4621aa98a285aa5aa186549e86b2ba25cbf95728a948a11a2304408c910a544569491262e452894a1a54cbba4222e48ca8a7216e9f8224d521a2de5044f886b222055f1235243555b2a62869495127e4f412d21a5896a324354a50de45c409512425756d15a1363044f8249aa12c9e8a12a204d2d49e96e2b44693a2e44995947c9885a93f14515433821cb5282574a88b914a564989829a82529696a8889a95224226c5c4a518216a9a8812220cc234a911e14a498c712e32425223449897182434a486311e2a52d071464988b92c418e8b95a1451114a45c94b3562948f8639621cc4d83a91a09d4a446935654c195d2d44489327c5248f8510e222457cb12ae5a49d855172294649450fa464b895110252c47d2112d4d44995935515))
(br 139
(k 6 20 0x3152d05c8a9122988c92d257ca58c525a8a83245294926a2c4af87d2528a92d26cad836aaa9232829892d4f42226293d53422a588c129a4d49b92e22a4b4b195510a56cc71312f45a8d5)
(br 150
(k 6 26 0x5148883e84fc9797b4a440931192284588bd041a524449d03fa522c47110d29c29c9fa8254433a762b6454a9060af2ac89f92e34c9b1a24dca491f)
(br 104
(k 4 10 0x1294345492f12f54c4692117a528d5)
(br 92
(k 8 31 0x3893a31cb08791f44ecd5322ae969136234b68a91292d44c44695312f68d6306516a3a8469928a81e46949916a8aa8a2e6b59370990d325226cb513a5449888d14554c4a44c8ea252b58c91294f52116b2c42ee26aa5a2a5ac8f9372765644d8b119253827521272234548c12be52ca896316256498a4609d5744c48d094aba5dcbc96a5b4ac96b1624dc91a2216a16a9a8bb2d24bc9c8b12d629c4a56316d52cbb8afa224dc90b0e0d52d434d295042749d88fa8231cb59110d34844ed3d0214a41c83e92328a32434d412d2245590d311c2c421ca72dc244699aa26c34c9a96a25e4689a9413050d0b1111274bd)
(br 160
(k 4 11 0x2ba3049c94527e544a69692629d8a9)
(br 82
(k 8 26 0x10f044a2a5e41d8a727a949372961768c8bd1292329a85388c96aba8ca825a2a9c89c95148c5743c84c8aa4346291f14e5d4ca86715d2046444344354d0da23e2896a5749a8ad0ad20420499129162629a606d4a44c83d0ca314ae8812be52cbe887a2a5549b8bd2742744fcb51f42649788a90d34d515144345149aa3247d6b07d0f22744494d2da4dc2d4910bb2a64a53d05329c5750d17b1765684e97a26ab58ab48414d2f28aa8a23c559372a22745e8c52a45744e8628d32444290d071324508bc9624e429d8717d2a45eab22924648d04e96a0fa948948b72465942aa1a544ac98223e1a615934d1532252ca689727223490935574418c12924dc588bd15248d31)
(k 7 29 0x252464b09230b5314a288f1aa27a274b0949152234b49516244f43f1151bc1c457c87af2274a88c51f4409314ec2d4a72b225c699362b41aa9484644a50f31464939091304a4a62ae8a1ad62524551f17a09aaba6549189726c5694b1455acc39372a288839a4203b14e5a89d24665c3f85513219cb29514342d44fd29102544468c91824c487)))))))))
(k 1 0 0x0))))))
(br 116
(br 132
(br 138
(br 140
(k 7 20 0x1ae5a8d327216e9a847976364244a51353043549a93e182544c713531461caf86293529a638969aa52c539af4ec4d53d062b22604aa94d2e2584a894527a52c4f8a52863055913b18263c6f16526aa98c7a621aa5bc61cc72a22c44096128a54d7f)
(k 8 28 0x628d70c131ca288f1a52e431d6910e5645d9790ab26425a1c4a287d2d4448c711e564628bb0912acd512d204c08ad829d47272b68868a327e52d8922e25a469572ea5a431d492ce5149e962152a88a4ae226aa98638639aa1c44b4639624e4b69350d52b6b896727a364a8a9a2e2988a189f17629c479672ba5644b53f0f25fcad88312e18e6b951292514ab8b912d18e9a8d92a6888478629825285284d45f2dc4bc9a8b129c0be5a8de12e2953d0a54e44b4c509aa864bcc705a8c518e3052f0dc1629797212e398584b393d4bcb48c75fc2225a93526c29651c9eaa2204638b725a4448f05c94a3143791125a9889a87f262439a618718957c4095928e52c5952f4b4d788f27e4c49e8b92fe59ca4a7603153f27a34c2a4c74b4af95b29655c2353b1025f4ae94928a54d111b2294b89392a230555))
(br 98
(br 140
(k 7 18 0x11e2f4ad84aa6a2b2da97d15b354468b51b254454d3d3460b511a3fafe0d3254254b724649d6f13506917a4a9591513545898e1a625a2c446ac62d455858af22b24889b2aa0fe5286f2e24d4a71351594f44a95d25a49c9f)
(k 8 32 0x28601d45596a2354305f6d432959296968558fab289b0e623c254a32b62a4ab8b91a6364a880de2acbfaca5acb895d2b251cafa9e156a595b2ae544a18a50349914b4b894b14a4c46b4912a234c4da6a0a52ac8f13d262b089689d2b625aa7a7e2965ca2e26a93898aa615b2d53b05f52d18e2d5171552a26ed352b627c9d9534e45cc9388ba5a2f46c9474bc22e9a9aa25a13e4c4a98b134a4fcb485396a34c5c8652aaa195b11e4ec6c95151429e2ca5886aab6969712a22ca988588ba14e3683993e1e44e8b707d29431c8d12d2d4b3896aaa49c5153b1454e453c11a969311c44b4b533a16553d6d0a8ab6bc8234711b5350518bb1a66b4c2a5a1143697115263468cb52b259cab9791b22b69d9272a28882c25d93b29e5a4bfaca26428aa39462944d9672b62c46a8b926a444548d92f523))
(br 134
(k 8 33 0xb505153b2c6224afa32524438ab2de274b6a4650c6b89b27a5554715f026cb123c438d70be5544a8a116a346a096f122a39434b416d4b55f2465fcc788f2dc4f4c10a71bc4b4d30c127c28e91aa212e6a8b914713e17a23c3794e354bf8d34840834ec9ca7a3544a98e27a13650ca711e14e638d34bc2f463a6a1321566a8a196229eb285597a2469089d12e2465b89aaa214f51caa9212a25358f0a8a9e21c6089716e6bc9098f27c52855a7a1a630e9a9432e453cc59632eebf82849f31e53c5b891aa25042998b2862b6969af27a5753b12d09f2953912d1434f4b993b4bcbb)
(br 170
(k 6 22 0x4e89a96a2a46387313613a6c86391a1524086a94a4fc8b84da4e44449c5d89d28a6d46c9614f45bca987328a364b296e4c45045394235c2d4d106893aa88c1)
(br 154
(k 7 35 0xa388f016c5fd2118e5e8912925349e9c72d22f87b25a6cc27aa3a9e21c4f97618e8b88b92134c5485a97215f484d514f4c44f51114155c51d5315f1aa9d85da5e4fc172a0a4e1472d4478a9276a59510bd1aa2a45292710e2e497931156918c1)
(br 174
(k 5 18 0x146478d714e232a28c70bb2545b8354bb3445c85ca9634c514d924e27a888a10bb1aa52951)
(br 106
(k 7 25 0x21c39a8e35c5a89b2c227c23c548a512a26c96896a8e12d1522747f2f4698d10a2a5e162a08b51322a44e8bd2d22da3484b8b54b45297617a27696b2a918176a296f2ae2ad235fca982a43896114a5143e8b551c979572fe54c4184393635d210bb2e44b46ca960952ec9d86f2a65b4a892f17228e58a864fc2944855149c21c5291a1624b517)
(k 8 34 0xa705395b2f43785a8ab4449f831ca7152584ada2e2be5bcc59610de27c46a4617629c8f0c71cc2c4810bd1361cc4f90a969531720b0a5a3a97f27e2e531034490a8e50c2ed112929685aa764e448d310bb4fc5ca8a0bb2ac890b115b1fc9e80ec1f4a751c45c58d472764c45085aa9a204595454f42ed910c71364ec832f4b88a794b152534a193b18254cc28a156458d410b51bc1aea3afe27d190b10146348ab51c9197626ca08d72f43789f12645c9f88d2224a85b856cb099713257cb518e23453a5a112b58a38c6246a287915f3445482de9e84d2f543058a7a9c84d90a4ec4f53f09f96a8889f9760d247826d4f4c45c85a92a27c9d09d1724ec48465364204478ab29e2329894a14309d48d2d4bc1410d226c9f97f2d22da8c86514a5e9490e6204699591729e88512a93951))))))))
(br 107
(br 138
(k 8 29 0x1292fa17c9a9433248694507f31c3c86f11e25c4f88b0609168c88f88ba5a162b084e94a28eb885f52d4ec9a85b9162c64b84e8b127c888ad8a195b272b699b2c622c4b94d06a444528a32922deb99672fe55c4ed55195232a384186f45c4fc7b4a424494889162a284d4a694557cbb98f2ce55cbf9211434a48c96f22e6396a04884f9629694529622c9a8611354845a4b088b2324849715a1364484f98e5a847d2d45c478933541169a92d2a24c44b4b109f31c4088f2b2444aa8c113a13a2d4988c145ca9090a9628cb9)
(br 136
(k 6 23 0x2d42b6949a32da214a8a5a25a5685a97a589551264c42d52710d29a344a285f0de23cb69171165545189315a2845c92a5a4ae8792421129a8a9)
(br 148
(k 8 30 0xa321a56c4fc9b2ba25aa6896aaa45ca39732fe48c22c8692347c49cd128a18c2c5190b1284a8810647cb985f4b4aa887116086378890b65a8589422046896e0c10c112d2dc27d232c4509532ca484aa96a224a88a4a8a25a63837a2e3444a8ea08312d56cb51125542f9492325fc50a7a13a5c85a96d2a225c6494d1464f4a491928a31c4485f172568b792615d47ca50c723c16a9196f232574a888f0c94b45c93f4d432425a48c448c912226ccd9212c6574a6858a1a2944b89f2ae5fc3455519527e56cb195729a25d435b4639190b718e62c4b9af3065fcab92349c9d849c0fcb112e31d2d136554bf85b1122954513f18e9e96a3f827e58826c9189712258a5a2322184f98e4d43c89f87121a449552d4568b1a2e13e4384faba25aa888b24228a49c8f95514221c9084ba8631c5749f12a294a893a0fe6888f1262e4d5)
(br 152
(k 2 3 0x11f464bd)
(br 143
(k 8 33 0x2da13a14a9a94912a604b893f514b50a326a2642ae468bd13a2642dc8b0835dc4d8910d6146308a086e136c089f12d1d4b51392949e85e95327a1d4b293510a5244a8910c253ca8a8a5650d1420751828692110a284a695912a398649020b528cd10b513a2dcad13d0c92d63443889913a5652d0ee5a4275652ea154339572a216a428ad09b2544349f28649c9f881139294a988697a284b10b52e44b4418872862349383c89b4643885093a4d42d8431122e42f93f3541468692609696a0f26a93f1fc514892a22c44d553182284408b913a48ca9)
(k 7 27 0x8b8972825bca78b919249c4d8b71a22842829197b24209ab68135235fc8b8a10bf94f2de5056d4642f4a783b25a9388c8a124c1fd4904d93a22c5688f2dc2f85b9729e845cbd4e4484a788682f2504a488d12a3f96a63c3456f14248caca5a16a4e9431194e4a896245c5c85f126a3853c23420c9d12d2d44d89699228e9c846a321a23385a982588609268688b24245c9385f28c0c75b4a788d16a969272a49f935))))))
(br 92
(br 134
(k 8 21 0x20d2311f4e46a9350bb0b134c6393d5142ba4ea522b225491187135504949211aa3081e4514855049a8a28c226a9c8511224a45155d192bc843cbb1628a887ad60c7544bb9632462844e9322225a8638559764f8c111a06aaa25b460a1e2ba5b860a6e1425394b2825149c8b5286324af88788f4bc4bc8d1152a248d354ec26a5a4a08a11922344d44689b14a5a8a2a8e57d23135304234388c92c4a195d1264e42ec4d4d32822d4ae852a7257c2950f1022c42d4d517a2d24e4c947d4f)
(br 138
(k 8 23 0x2d214a29cb48a228a6a87922204b1e49e8c723e909392521695749fa62698478b188f2d2354c58a926a1dd2f2be4fd7309b1163286995d09e28c9789311f29c2b48f27a3544e89b20c136978c70e64fcc90a723e5a8b488f21c2d49f09f19229d3b04fc23d2f34c3886398a2b4584d5574ca99134a13e4ec3e888aee51ca98d55ac355691292225a8b49594f44bd2115b2922d497969242585870d32c49c8bc8d547c2d4c943c34c628a72c6274364908d34444bd171aa18e649392be61c31c439492d48d)
(k 8 30 0xa747cb49372a23149f92f0bb04787d0c649cbb13e26c22ca909f36447c47a460b54a4753549c8be98a2c44a4c70908a52d456851102264b19511625acb494b28253a8a1aa16a3153525e5053b14527243c508c15644689d11f1b25e81d45289d14e09f354b58a12866945197d13a29d290a734c43cc52464bc58a4e4fc55834cd5514515390c72f4478b5ab29e89a89194e27c48d3d4c426e948732ee4fcb18d511e8b94f12309ba8a5acc694330219c3b96d2a24ec9f8b19454a4ac9311a61a64793509f2ac6498a18a548a295a21cae8b593549c51494a4288828cc50d920c508ad13e2c4699410c54d4b7)))
(br 147
(br 148
(br 106
(k 6 21 0x13b0974dc9f92f23e19c4fd492ec224c70c72843f85d93e14a2682b4872821d8448c71c4504568a114a4a85289312a2985a84e93f25cd108b1a2504b10971b21c4448770971fc528439a62741d89526c31cc5)
(k 8 32 0x14108e28c978d316e31c538465112e24844e82f98913a464918552442388895a276878d310614e4987f022c9f2ecb70a70ea978968972ba154698833121ec5693d2ce55cc70e613a6089b94a16f55c8915554c23e9f8c1504122274d314a31c992d43046246091f2f62c6c19352fe1eca989916e224b50fe4d829c4d8c7142b19612ea504244c113a544ac96b2c44fc554b5282295451b216d54c3d92f14e15d1bc919372e2254ab84ea8a54cbe85d0c7264a68710fa554615112d4136879372c42c44703487d15a1d4b527a43c5b09f1452d43d8792a6328b09372a69a85b94a28a5e4969230e64d43d87730e5ac8793727e6998a0a192e534da96b15a4d435a96897574b39572d4628c7161286978a512f282aa84daa66483143249796a28d2d3122c4d1))
(k 8 29 0x3645895516e4e4bc89094a29a2344f92f1a65045885a9aa5649f8c114d5853d25a1365549692127a22c4089704ba82484a484aac215aa28c914a5d86a9a220c518a70bb4ec47d532b25e45b9232723048714525a4dc9193b10e25c4c9892e2484514d9182242564bb1924885a91f192304979534d43545b92d28221c1414dcb094323e1fc978a91410768c8711126a976524418a70b14e4a989b19226e9a8c15441365394523e2a49b9531a6244688c10e61f4978ad10e5445d89f1924e85892d2d63244a89d1b21426a98e0a8a5a8c9533063646392f28227448ca0a7a98827ca68d912e28491069a5a539411a2324ae83c8c91422f4bb12a2d511))
(br 152
(k 8 27 0xa384e8b28c12b443d1122e8a94d0ad52c9b92311153c51c8f9a623225a5449c88c9a65a53d195274ae9b5322232a296d21e2326452908d4545749511929a3c8469294dcc50a99372524bca729a304c90c529a222a793f2a230438923106694438970c532455a6a1a625e6291f0fa2b4a694511e4d4325691b227c4b50f16e2345892317728648c9d94725a8c855cd3444454a911921e5e82aca294e3643893f21e1b24e88f10e304a4a9e4d813a8aaba554a385ea7a514a68a913e21c6c8bb29222e9696b26e31d210ab1475acaa8a92721c44e9632ae50c9d93f25e252878364a38971622ec94963464a193b27e2d62eca392f1a687847cd32ae25c9d89d29c252a395d55418a5393b21e654a2a968a89789ea328b88788ca3e45c9f92f2f414e2ad150b145c328731462f4878c10fa534c913d48c23c55a9e0b2a3223cc52424fd37294264528ab17a2c4888534a2a32969a21112f541)
(br 82
(k 8 26 0x9194f0ca5c45c44f43ca322dc8110e27c418970972ba9085388b2529a82452954408b484bb8531122048f90f2ec4a48723226c34c8f29e20cd502aca709d0ca4d8872ee1a63d93725e1cc25cd521e27d2127e1361aaa68bd27e43c6cb221aa1f4448b727e4e5812d420c699620a73644290f1522d4418771462dc5e92110e68816aa697628c5e85da4254c34d1f28623e978b18c0aca9e83c96b1492d58907b2465944f95327a5549793a2d616e68ab22a29aa1a10e15d2dd5f09a9764a49e9514642ec910bb11f27a4fcd35e410262aaa1a60f262a1e274544a31212a45ac8c8289a66a890a961a612c879391b24bc4b89f27e28c9e8d52d4254464d32c51508716e162354b513f2844a8831362524fc8a95524652c9b88113a254568670ee232b595d304434d108a9765388798a16e47824cb52d629c4e8d12ba4685d8a794e648435450694d4bd1290a727c50a5e9d917)
(k 7 25 0xa74b40dea795f21e5450d1421923b84e8ca54c9a91909d2824bc86a520de4f81d89d13e39837902033a1e6288d1425048c9b214e22a3f90e1494544b49f23225a568a9a7a48cac93505f3146495f1022f443c3788310e4d44a85f37e0dccb84f92651c2dca30ce10e4592f4342dc4faba28e3b8868d953cc10654ada1e5a95f08c98a3794928229c41a8a28221ca905e93a2526c91e25a464468ad282244918670ee274648bd08d23cd5)))))))
(br 114
(br 136
(br 107
(br 145
(k 7 29 0xb502ba56c449366a8fe112a491915a1aa1f85f0deaf8c79635fc495510e61526094d26228aa993905ea8a4c84f90e1aaa085e94513615227d5723c2845a96d0d249cbc8892624ec549872726284799e08f314a308f12733cbb)
(k 8 29 0x354a2a4e24e5a891504bd95126a0d516a2c5412a42c4a895326a4c85495a1aa26cbc8a929a20c8908e9024a85144491d2d458a925b4514c50ad28a988504989492d5431c61828684fcc11cc20c8f27245417a494a28592da564514ad196254d513228c988c5048a76868a78ae2865156f0509aa6684c90d33c2a4732722ec718b794f23c2d45852512a2b4988c50b5514ac87d04b91e4c8568e64e53f01f96a434ac95124e16aa285099a15a5e96f17623c9c9431b723a5bca193f0e64e47194512617a478a353c514cf09728a4c8928e314323d4d2c52d0b685aa62a18c513256c449592ae54c4fc9896d554869492a225a8e93908f45573032d450de2f4ad2821fcc59610a29965a8204972a42a4492de20c57c8b0ae0fe3150d0bd3342d45493e2c222ccf08124c494a31631614fc468a32ec515430a32d2434a19820fe7184193f2a63142a52523d19))
(br 102
(br 100
(k 5 14 0x24e2ba9889b96923a52c48a1a2a68c88d17a2a4718ab93a538cf)
(br 140
(k 7 23 0x8f1450ab28a56c4195f1529a821d454944c8b988331e57c4514f2b427d610e228ab1a7e5dc868e30e354c53c2b5794c40915e55919b43456892ada53ca994914f4d42b4a7a6224a17aaca8a29e3aa6e21a0b61e4ab0cb13e5689b0c61c410e5693f11a27c990c51d4156a997a15a6784fc992dc1424f8ab2ec244c10679422b89b95238d270c512551523)
(br 145
(k 5 20 0x4f8ab91e1329b8bb8ab2ec4d98a4c4438710b22dc27c7f13a296548831aa92812a920da3c891)
(br 174
(k 5 17 0x2d20992ac5e57b16e1d4b29312da20d2d11a6344ed452ae524608e3)
(br 150
(k 8 26 0xb114e16919e0b4c50e2184264a7067a9e478871591e42b8588ca354248568e621429c868fe10e4d94238c658589220fe204329592f6244b697a2dc314538692da2dc3c8831322c4569520629962f45da9e18a29e8694e11e24453a6e07f3144910d22c2649516118a434aca8a2de52cbda6208d2845396d17a0bca698322a164d89891aa2c4348870cb5e49fa4a10e54850829cb13149791d0fe56453d611455b44883ca6224a548e309903d4dc2b8a932c53d0d5a4ab)
(k 8 35 0x853149d9752fe66c4e98d0e2614939831aa4fc28a4a244bd9432be2b26089b04c94ea79352621e4549490510691dcad0812b25d4a99492625f46a94f122bc85690e1826582a97a09f11e54ccd981132564b697b5e44398713a244bf96f13f4544ed4f0b613129e9a85b49f26232eac94f0a729e478569aa2a2c693f4942624d92224a21ca94dc4d56b0b4a7e8e8ac99e24a45429e3685383ca9eb49d152c4e84c96e2a4b798f0b72445cd6b33e4fd2f04ca4a15723c53865314173544a4a4a594b78de2763188719e4fc9891d1224d4a98b714f5ad450a78f228a538bb2be3069fa4e5587f))))))
(br 142
(k 8 24 0x20419440a4e2829296d26252c2dd3b0894bca489121a1566488f1f42a49d1621564d88c85d88c96a26c811454942c6a28a92842043047d12429ea28d209b0fa2553f0e233c2d94d2c64783e8912625b49291a2328689d14d2ac14e1c4b48fa6498a16f4fc938952924c44fc8313e2442f4ab0a33248690e12d2a4558b11922dc7308c9412925344c54b54c4c432453ca14bca084398b2fa8c94d179314ab14b33c4d8142439632ba8c941296a2829e978b715226d4b27414b4bd493542dd0d05b8ab354458a711a13f5a57d1462a42847f33e63ccc961232434a28cf494464c588cafa5b4b397f14f584a490d09b314465910913243647d0c513f4652d11933cc38aca5e939961562ba29c5ba5e4b4588bb24e7182ad2508f2de2ecc2a8a24523)
(br 147
(br 145
(k 5 13 0xbd1022f26282c49f4dc26cd512d61c978628d519233cab0ad2645e47f1452ec39941)
(br 72
(k 8 25 0x2350d2824dc4a8570e6204508b707f2ac6c88b1aa19225c538991872b42757905387e9b85489915f5249789ab12137634c912d68c0b5190408fe5582daee5a89794533c4345595519e61c4e9a31165646c8a91aa2349788c92d29cb70c929254c2351926a13a5092d504cb0ab27c13c5684193229c318ab1b215c4f86f26c254b10ab1961d4438cf1922c44f8b70a6264a098215a5044e96d19e534648812320fa5597a1591595e42645912a968c3952284a98891b20be21a2282f2f258c399552be132568a299e11a5ea3214e32cc90aa9924e8508c1037a9e46834996324398378f611a4d8bd12d15a11aa88bd2c24344e93b1164ca6e6285392f29e304e3)
(br 77
(k 8 19 0x2765349894515231422ccb13e18a5389c89294516a13e6c98a21c0da6297a0b53144c93b15621ca70a296a6a83688d38c57ccb4dc0d52d44c53713eb185b9c6a08284adabe5dc4189928627cd393b1621bc628e33063f8548bd06521a5a85a8f216a468830cb17a558c684c96a5b85e83148b2654509919b2845a89e1971aa4e4970f25045a9621422d45693e9682f54f181043a8a2f9c31491fca08e357c1e5a714f6b453c631834fc19c5ab1e17917c2b94114e38d9b0a0a6e5144dcc11c6378508ad20c282609561822d4548d927d19)
(k 7 26 0x5f13f05d54c464a7ad61dcbd8df8be6bc9682d4a793f284568169192b24e4468993644fd37112af8868a13242b5772de658850b50f62b4968a11322344e90d16e2143f94e17a4dc6a8de14f26e658b70de4589307f14e1ac4185711a2045695619254825ccb1266083555f2de304e30538be2647197613729c548c127c57caa832ca117658cb594f1822150d0e62f44596113a15c4f941152324cf))))
(br 181
(k 1 0 0x0)
(br 152
(br 93
(k 1 0 0x0)
(br 174
(k 4 10 0x4f8870ea4544a8d913a29ca1889)
(k 8 32 0x2d4324518810c229a65a9e2b42d41b895142234548ad1434fcaa8468c615c3d8de1921ec548fa24c0de659562863f8568572765dc32cb50f6ca84ecb527c0633150d1062542b87328a32cd911e16a6782d4cb22a1643c8a911a58cac8d91929781dd4f0a618a50c6c8ab2f24d4a72c464d6d06596a19667862a5e23c6c96e1964d4b685a98a608678ca98a918a78c938c26a9b9192462325a96f12523c1bc969391371a42a4a70733644fc559425b4276a78ee1562d57f0b68deb78338fe0fe2aa4fa4613c1a45494f0911d46c94323c5e5193145343a96e2aa718c187b08d4fcbf97709e17ccb12508698aa78539521e48c8e310632cbb8d915648c5b8c609b996494bb85713e608e321c9b13f18318d4dca99772ce659572961929696d24650c9d8bba5e196a789f08133c50d4d11e192364e35043025a8cb25e16a9d84d8e62769284da461965b85a8fa18a2dc478b13644b4cf0cf50454c8722a2ac8b)))
(k 7 23 0x15a246162968a92721a49a8a691a514b198a18a4e8629b20ab494c10bd0ac93e2249a8aca462a45a4b51b2264c510e11a53a6e1564dc4f9494542d4265231fc2dc4f86b1622f4559aa0c09aa27d25286564b694d2a22049c91526a2ac9689d2c22243faba0d194f25a6a8a12b4588c10fe2789fa8225a57ce3)))))))
(br 142
(br 112
(br 107
(k 6 26 0x8f04fb1e4ec8c9672925fccf9a72fa57423cc797f14727d391616b49198b0a3514cb96b2e44ed530b952c1025cade11e4b85c8c111624cb7a4e1bc5bcbd)
(br 98
(k 7 21 0x2fe9c9232ae6fca59af0de63c49c5ba3e4bc2896f0fa2d228a9a93912725c3988914658cab89b15b04d27cb1a8e1f44bd4b27ab084bca39725e4b192327ab68a69532f267c4d8952ae51cab16902e4b7146c2a72b3817c3b0fa19cc791f27a5bc93a321614bca598728e55cbc99f36a254b39392b69d84d8770ab28d4f)
(k 8 30 0x13a2fe5589d94621ca799209794e5049d9472ce53c135912844653d2ea214a688fab62324ed530b09023e89e9565e83e9195b42ac9f1530a12ad390c90852ac4da920ce3344b94527a26c428a30e24a86696d0e25a4ae94d2c654ca584ba8e136919350fe5fc9d92f0a75244195114d2a24a9310bd2744f9392dc0c92eeb08872c626c55957276214488a30fe544a494e27c988952241fc518e603893620c4499a25c4f8a30762a4539412da4e45a8952c44f4988a9272224bf93b071204418b52fa254c10a712616130451851a5e2a2a3897a964f8211621461ccab09f2dc4c4499272725a45a9572928f96f0a70dc4588f85f18ca285752f2f413c5e87f16255c418ab0e629c4e91e07927c479360a3304558a11622d44e96b24e1466494b27622ca2a9e16a28c9194f21cb9)))
(br 140
(br 143
(br 94
(k 6 16 0x24c628a594e2445d8d719626c5cc5154b16e0bc4887f03e116479420f26c853992296a98a0a46141204b509f879204479391bc204c1)
(k 8 23 0x17232c6b8cd1b230429ca114f05c96a1e4469af14224429d4b0b53649184596e388c503aa7e52c2e45129e24c398459ae2962d4b716d7109b1390b530e388c10c26ecc78ea145a707114e31424dbb19a304c782d8c648d8305a8ea11e5395d13616e3187119a3046f04f8ea2dc2e4d70b531427cbb1f432c0d918c6598d13e24cb9136b88319ae584a994516a3054110d146648435715e414f6557316f14ec197708370c2e4608fa19a54829c658a320cb51732ec196418bb5e4b585a93f2f25ec2dd5311e2a6668930a516e608a0b461063e8549762b6b98a0ad6cd84094509f2e4668bb35c2ec11e538ca96e2d4b90b50fa6085b8de0b529ccb16c2e48b14f16a4b4498508fa334648bb11c28c172b996a26ca588d14b32c1847311e1725b85317314b66cb092d1262a466ca596a5385b8a71965dc93aa619637ae228256ca49a726a4f49c845a9623416e5c8e61bc478c919a2ecbca4638c87))
(br 147
(k 8 31 0x2f220ca789b2c2574279b32924e4c1afe29cad84b85775c919a72ee27c60dbb13932428adb93932e69cbb99b246439af16b1bc53c9eb1e1a363c3e98b2ce5e4ad99517a6bca48cb2ba176a78e32c2b18a2aa633e3065c8b595670ccd97724629ea994550414e54ca28bb17a09b2845399635d9b0d90a7204971452a6c584b8e614ec1829c9738c196c588116b2846099f28266c5a9492b216a718538b554c112b5a8a558a7b5e9f82d4cb14535c9295b1b26782f4d718a2dc438bb06716a2f45d8c52c2214718559720de388a7a1a2c653d870be539230a533d6f)
(br 184
(k 7 28 0x16b1b353c1848515138cbd89f99b58c29c71b4e1c6cb8538279c64e58f0b956c31a5aace1734fc0e25c90a5e45330e27e26d7f05ccb94fc5596330e4f9a30a74d4365412ee6643362a4ce8bd1265a9412d6a581c4418ac8a0a96cd96b4fd6f019ace891214c5a7e4c4bfaa633c24454ccd282292b79a716e1564097b0a92d4cc866afa10e6c89f13661cbb96731e38c678d71bc244a994b22c86961)
(br 145
(k 6 16 0x24a2d47528e5c93d26a142604288a51462eca883d93ea289288f18c68ca390e28a6782f4b9306a085c9252a22f4488872f250467956282304d397f2ea324ce84f26a5e45aade1253146f)
(br 163
(k 7 20 0x17a3e896ae6a799b08b1fcb793f0c150411e2d860c5b2844d97227ea584593e0fa2e429e5c94223c3065c8c22544d94b2de439a70a913d304cf07d324151262b993916e4f4b92ba5fccf93f1612821d89b19e1acbc95630671853c6116e14c6684b97a304628c0a624d4968c908b1ae314608bd234cb0872de4d4a295d2c626aa085594b4f42ad4f0ab30621c970b91fc5e856d35584b5)
(k 8 28 0x2a29c94930224465d31053893146324488830f25c8b50de1ec328970b914e25ccb1364386c8b517254c2ea8a2fac4842ab215d54c429252d65f46686f0b932c2e4c50a72ec21c9725a26d830b997252c3155314a324730b984190a4c4a58c92e46313116a2d6539c607d18a32c5d8a71523a8630e32d492a6a14210ac18b50b554ca59312ce5ad410b919b2a62dcc59631365f59527a0dec184d983304654bb0bb18a9a82d4b927a69c9a9792d651452c5b9b318a144a71c60f8b994b35c28c335bc51429d3924a2e4c889c925504ac89110a2a66097a00de3f88d1724394553ccb27a25c449250870e63e85c96a0a121c648672625381bccb3044f8c68988bb1f4cf8631461fca28a70de478929c614e3343f9453861945e98a3162d4718c188732c6294526cab))))))
(br 145
(k 8 28 0x1495049e97b2e658cb38a0aa6544c591f2fe364bc89d05ec524a59625dc9ca4a4ecae9530c15045e51f35c3e98b2a22dc6ca6222c4d850a8a13e6a86ca5e0b54c45dade14616cbc9392ac488b88b899528e2945dd3b4c44c4b11715641e53907121c5e85b92f2ac4e497b0e16a49422d7f156bc82ed310d92dc428c51f4285911221362dcc10219522dd4117712526c9383f18a18c2386763c25a5ec871251d4c18a58b8a825486c96a0b53056d0a922c664a2a722e25d89c8793145ea3e16a176a08bd1565656f1892820c65b97b0a35b43e9a704da624bc929562445e91e1832849696f156125304b99453225e421cd90835b4c1a822c610692a624ed512e42e45a88fa8233cc9)
(br 150
(k 8 29 0x156244c90e321cb791b53c498a313e15225450864996534152204a593f324712721d44288d0c94d4a7071a92b68504ab14629d5d0a92945242ac910e656c3d88d10e6788b0a12d45b89b0cd2c4504bd0e319446c5a9ae162478648a497328e57447855852d4f4ed315444c56d08e19242893842ada5845e88f146a08a38492961e4a096d10a4585052707f22d390458e24d81c5272d44e46592f13e2622f4a114e52cb58910752d4429522625046696e5c8ae8b708b5a4c697b17608b284a31612d42d54b0de25c46828438a6256c378d213e6b86490a19225c7319a26ca689d94f10a2e63895b1922d44b94b2c42d48d88f276488588a7192c396b3141bc5454135452545)
(br 160
(br 108
(k 7 23 0x30ae25b94730607d284a911f5b45c45aa4e2a249c2d49f14e27e5b96d4ec284b988b12661cad94f2da28c418ca5c9670de1721492849285cada46ca390e0b6c183f14f4f4b399609b2d427cb714e59c478f216e12521cb525c27abc97a16e67854cb54c433c6091a5344c4c9)
(k 8 30 0xcb0b50fe2ac161284c917214c8f9965152721a23c2d44e88f4c427a60a4a1bc1424c4ab1464fc8f9254d42848b04e8bd2e433d3524e5b4a29ae04d3248d02845aa62154388bd12e604ca94d2da16c36b125743f82accb3243248d0ae9429a89d122514610b912a8a84785093e2445592714622c378cf11a1826589728e51551019e419ae3044ba6258c4589124e544649620870610792d4b917a4d42d4a89ae1ac589821564b89d24e5349b08a89f0fa25c5a8b146c9f91f176204529450418e25c85c95623ea884ec5c8972da5a5612f44292527a4344789b29c07f2a48f97328e5b4b19532b626c8a8d8aa2324a58a8aae5c826c459724a89709b4344696926a151494c128a9c85e9312a2514b78a308f8ae6089f17629c4586f29a33c4689716a2c4b7))
(br 190
(k 6 16 0xc917213b26cb519a2942ac9a93d24a26c7d11e1922e4439c635c34a558c919e5846c98a1922e452d5119a2943092727a4944d85a9b21d4b894e1ae192539622763648b)
(br 165
(k 8 36 0x21ccb32a2e453cc513b61c14e4898d2ae434b38c55aca68bd19e2ae4c48d93527a4fc192b485c88718a1248a8c91572744d8374c43255157416d6b0324e3172a78da29255d870a7244a695605b4c116e0dc328a76953110a2846a8a913f11e1949e9612a24bc539722f45894d13a92851cb917a33c4e91617230653cbb97f22a594a38b129a2946492f30e33cab16e545390c506332c5889f17a33cd928a13627e438468d92ea5948d94521a4f4b0825d31314a48951162744fc8723e2845e8cf13e26c584a71f40f298ae2262588a481ba62b78cd8d929466cd709d9365c81f4494c51022dc589a32e253ca394d15d27ecd98911b4d5311c414a514d92362041f8cf1ae2845e8f60559924d5311621567183d93e35c5c8a20e226c658929b21ec559520b9304930659b24d43a8b7354b5)
(k 7 23 0x538a493b1f4b39890e614e4ec9117918aa795b0ab5b453c65aa247ca689895129e5ad2f0a99961c4b68731533045e8a9aba5bca696b4fc625590a4a766c8979aa18a718cd0c54341c45d89519a0a32acce9593145e9721524d539))))))))
(br 134
(k 8 35 0x25aa087d1762c4b894b14e58ca19311154e44694d0504bb2aa4dccc95927254442a860a109f18d28d410862ac588389761469c9925ec45497a6221457c5598a23623629cc927a2149694f4dca58afaa25c86491a0498a312e1bcb0a822c4a689698a6486a94957c18cab296234a895514a48a7615b2e4a48bb262544870aca722ed2519e162354b703fa622dc9b02dd4122a57c378cf1122053b12e2c4b088d272544aa8c93041253046796928e2d5311725689292d1226589781e4978b7286224a3962276649694c4cd096a9e4e51f137262a284bc6a8992ca534aa81d52f2f26543e97d2d4678b71822345885399aa4937136172628ad28a54498a4e1aa53c6494b0fe554678c11252b4978b707f1361a4a289919e584658c51025a46496a51c8f9b20ae982a09272726b919)
(br 140
(br 112
(k 8 35 0xb981729fa3e15c54d311564398b2f65fc3989a9ae60cc79872de624b38bca4e26c27e9a8a353c4d455abe26a5b4669895642629fac617b4d53d1534e42b4628a29ae2545c8a32b266c4d96f312a380a219cac96b0de57d454d4518d72c6bb8810478cd07b2dd890ab11ea98d713128c57d770a2aee66d350ab142a08aa95d63c514970872be1bc3b88f2de1cc2b9412ce56d1f48c57c48c8f27e47c6491a26a2d42e4d91ae2b42acc527c2e49397b2d23245196f16a2dc538d718a27247953102b289f96f2ca4f49c9530a75a45b97b16a2054b13f1ae4c45a86518a304668c917249d43)
(br 145
(k 8 24 0x131060ab21b2a08bd0feae8912aa142364568508f2a28a0b0e06ca822ec5697261c27860ada1ec4890617a17a26c6c972554488a90ad284b784f182938971311312943a88912a284278ab16e25c3f96a234265350b93345746f02ed5d2e4669551374d43353131e2544898a0c19412e43d93263c18aa293926e4f43d88d15a5e9354945949a9310fe28c54895116244a095916a678939310ab594548b298216a1d87110658cb69892fa544ac85a922494a0af20992e454cbd01f2ec5951f2620faa08a991e1532e44f96a14227c5a8a333c50423d532fa26c2986f5c42f4a091a0912824c8e61772e44c9522fe2ba39a6a0c123c1724fafe2b4d198724e58c2d49719a172629670972f45046f09f49433d4b0cf2ed1b35c27c628a91225b45196f23e284c688d19a33c4b9792aa4d4c9)
(br 102
(k 7 25 0x2a45597a33c4589b1ae5089f0c209f284a395f2ec3985592238c2843989b0de22c3c84c90a1b43e85d09910a53c36ac214e3f8890992a4348988ea14e4898a132284718d720c122538c511a5b851451491072454990ba2244f8711ae2a4368bbae25b49895a1791ae1c43e9421e4bd8872da20c2e87517611e5e8a919613e1d4ab0c516e488a51c62b4c103694e244559929a951)
(br 175
(k 7 23 0x1322da3e95131e2829394b2864b4a38ab27246c315451352d49b8938d758c2ecc910224e4d4b08c90da4b4c4896ad651c4cab217249c38d410b928c458d916351467835d350c22e4cb1452b4a50d726a49d2515353c35cbd)
(k 8 31 0xc1a7e23e49ca4aa62da3699d2b650c50498a7a24ebe893a8a23e8d8a08b54dc514a08c15644c5471594b45656b09f9ae928194b50d26442d5712824f4988750a52ac262659520b532c9696128e5ac4989f2864fca78e2524ad83aada1962848d2b21f428e5549e91f27e53ccb0fa24c66c5f14656cb697a1ae478514a52dc46c16c43a8a5bcad8ab2ec35c558cb38c0652f45a8992843e8a91c623c5598a0bd2944c8c54dc12e52c2d49f46c2da574c389316e60cb5a368f95b0a54fc2d4ad29e0ea27ca09492b64782f97a27e718a0a6e2acc10ad1c61964fd450d71c63789f2ee47ca187196e07560c5e8992ee51cc52b64d832d1b30692a6a26a0fa2e55d0a512d38cb528e58c2e49f2d6254a78c519e2f44c99208713514a21d3f13e989450cb2ac2ac9b15a26a5b89aa861354fcbb14547c4c54f11e36426cc50ab2f4a7)))))
(br 112
(k 1 0 0x0)
(br 138
(k 8 34 0x18a254ae94314b1c53129267c418b711a22caf88519e1729286685ca8261cb5a5e51c6a8bd04b4b917a234548c51129d9321f44c42746a8a33222143e97251cb689927a5289b0192af95b2a65c444af2494a596d17a33c97a76584438a52925549e88d2ae296495312c64dca3a7253446c0ca64a622dcb093918a9a89294132c07e23c4f867925152658c92ac629820ab1761cc308c116e4f44f92d4c44788b2b222426cc50fa21c4c92e14e26466898a4a568d7)
(br 146
(br 151
(k 7 24 0x14126e54419a5045b89313a9896217254855a6a5244d45c9421724c94d11f35431e334b72c62249b85c952284679491321c43f97b2464d47d17a16e54427d370ea6249199513a2c4478a715a5b45e9b227a9389191a55496897)
(br 145
(k 8 25 0x5893656c9e94b28a2ec2d22eccc9a155caa94b3343e88702e5455c44e9ae0b14c45c97b1564f4a288d56426e5653114535cae95f0fa4f4aa88d17658d7f09e9892e4990be19a1392c44f98a23caa93d26a3f89aa3e04d8ad12e5088d0de5545d8ab2364dd5f34a4d4cd87b2f41352c49d8ab4c44da92544564509b21791522d45d8d94c46b96929257c438bd132a685693d13a264a689717a6a85b42f4b935c47cd926a4c5410ab8ac8a92fe2d4c12c662c419ae2daa28b72a256cb38ab2be364cf)
(br 108
(k 5 17 0x5649b3121fc5b86aa924e53b0608518b72da0f24f9729da825345689d98a32c3153119e16a5e951)
(br 150
(k 6 19 0x26c508c51312b25884ec2fa4e2a45a8a116e4dc478c52ec2f26288d3422b4548b723e26c9ea7232c67828c538fe5e8ac8b117a4c85c8fa29a66951)
(k 8 31 0xc12821c60ce336a58b724e9a88109d2a4bb8b494f5344ed490b52644d48f23e18aaf862afa04798a9b95f24e2dc65ab25445649ba72276a087f0c13544d4bd26c0fe4c44e9672fa1e45da760c11b5412722f48f95111e5c8468b111e2dc4dca08629374ec8f99f0b623cc10fe33c6a8e616d2c4a08bb13d2e42e53129232c678ad17a204a8a8a060a764d9451aa0bd2e498a825089a82c4c51962b44e85b2925dc172b8a7618a679561ec3f9452e66684d93128247c3f88f14629c5646a9720b912e989962645d8a109a85589738c9b17212e4c8939aa1721785c87e5fc5051f11e6084daa2282a48cf19a2f47d02d45ad3d0e29a881312182b68e328a57c2f4b929a274a8939504d7026c104b538c538cf1762845ba76060a76628872e22842a48919e504ac94d4c44c5510d72f49394519a27555)))))
(k 8 30 0x1924d44c8ae85d8b52ae32c6a95160cca899156a085dabe5a4aa94b0c953452cad0b951416a50cad8a490a535270bb19449c7d15a29a6593528a5acaaa5a26203f0de9ba4e4494714116a9d8325272544ecc11271273253901aa508975e42e4a715a5b52d16d1ac4d58b2ce1bc24e96a3e2823e843a9a29a4a8a0a8a224b088f09f12d2866491f24e1963788fa6a29e47c7f11e988a7a722da15a528d51765fca48951824e55546c5442452717297817d272c612ea79530e651c97987276324b59732d25542d51b31411f2e54135c1b26352728a5ac5393513230449cd72725a4aa93718a52d3d))))))))
(br 138
(k 1 0 0x0)
(br 112
(br 134
(br 108
(br 136
(k 8 24 0x18a1652352f0ca23ca731a18a67d6309d4a416c5152f2e43c81e563254244b8a3234c242a89820a293e97919246aa85ca621726786789493e55465865122264830c323257ca787f19e4849897f3342aa538c52f432c2324f92f15548458c6524653853aae1fcae8c119e6482549f18a25c4e847aaa3244c8ea1655541ec2749f10a33d2929a5744dd3134a336ca8a895535a534b49652d6a281dc9f54c27d771832de6d49e95b2fe33c4a96b53c25cc51772d654ccf94d2be14eb7a961534a44fa762ca1bcbb88d2a653cae94b19e51519037936234988632a625d231451a66646089d172324595210a752c55579145314575294bcad)
(br 145
(k 7 27 0x12f07b3342b43f15530c2f4554c351c2f4830910dc9d94e2c43b94f097936608a297208b29ccb0ad28e438508cb17aaf85c8a71222f8338fe2fe4bc4590913a2f4608ad27657ca79293140c65699e01bc912343d88304e15ca98811620c66784311651c1f81197226c1fc3717a30ca710e53c1fc9758c26c25ccb9461e45c9290fe2c4b78ea13753c48493a5e3149893b19e304c9)
(br 148
(br 98
(k 7 26 0x16942467d6351cc384295d0e61e44087512617c51a7659c13a4f8590ea2b53710916129cc905393e59c3da4e126878b18a72f43252110924221467d6312ea1860c87a763781371bc3b87b29c9f1461e55104e9262441c48b57c51ca99432a2b78979471fc5a427d632be9e81965693e608b9)
(k 8 27 0x2c449c4195a4f8931551fc2f84287b23c378811420ad14e6590f21c2149704526c2145196f2be43c4988f36621c23842b325941c89b17210e3d9860e2174878ae89f2e56d0cb1615559504295a1422b4b933c2c44b9550b130c650b110e1d44b95524e30cd30a70872b4910cf08527c9883b1361b4bf84289b05a4785f09a52423c7d2da30c658911462e44087930429c4d84f09b1bcbf96913721c26d4704193629c970be2aa2b49893d27651d2f14609158d0905694e9397a15a28cca86194e21e658872be15a4786589b3042f45f08f2e43f8618339822e49f0b114e1ec978589a66785e8f205d146a694213e2843d89b0d32c46086517a29c5940a5692b42b45ca5e18629c608ad1a6ae86189f46425e43cad2b22b2519095557525416f1423785e8be51c4f85d09f2aa4e94e21c60850abe43c6785949d09f30451887142568568ea1fcc9))
(br 67
(k 1 0 0x0)
(br 163
(k 5 21 0x1722b24a961175524588c134a1314bc650c35bc4dc8543c629852aa29c849572a25149e963)
(k 8 36 0x306564a75fcb198d0ea324c39cf2ae6fcad99f35e20c879432ce524aa8ad1623345c8bd182053899162908ad52c938770fe19ccd8aa95912a304588b921e5756b2ce4eca68484a752429d4314229a554a18d311666c509495bc19290a122de4256916f0a72dea6ac29789792753c2ca97abe12e28646845ade1dc3f89f0ea14eb497d2b225ea684d1420cb594a296f1e44189399258cc19514c412f29c50a4e2b4a89832ce524ab95b26e6144d94b2ea594a79632be1223f8b11454c44bc5092a2c6a68834f4262b19812be524aa89b2ea52ca294f4640b11fc52d6f0d6534c18932ae53ca895b43cc294511955443c9110614e5689792a58c8f05c94312a97864ade564b48a499625ea69831424f4b19512b655c4189333c3525252f19a23cc795f0fe33c3a8cb18225e5c89510624487861a9a2924c4b112f53c29d370c921e57c359092ee55cb196928a5849894f2f45bd431424f4499832b654553))))))
(br 102
(br 103
(k 7 22 0x169132538438ad25e1e49d0792542546d0a72ac4f4a393b1cc50c9d92325e194670ad2469a87f14522c4bc3c9352ca4eca504e94e98834ca724258834d452424243f88b1322c5190a715a11d2c42d84d10e17c4a8a723ca113143c2ac8795b29e58c3d9430ea2c443cb715a4444a89924212a8c8319121622744486f2e21e4b18a122c48d593142ac8e88f12a608ab92129256c4088906e43cb48791425bc6086d0fe254c9)
(br 136
(k 5 13 0x2dc2b29e837a6eb79490ad4bc17c8f13a53c3143f99f2d253c4e94918257d6309d21c3c8c9)
(br 98
(k 7 18 0x9da8e4f451d2f1354dc4e98f15611626c1bc950b72a2284619222241868483c96e4e88108b0e252c4d96225e17c408952865a45195625e60a3a26a51c3fabe28a5b42a93726a3050f15127a46456cab9652ba52ca292f475210938feb18a889194e2044e88b0e22245094725e5694f)
(k 8 25 0x14314f13b29c57d350ce5654724e5142b231eb489935e294a4a4611eaf96516253c23c2744788b1222ac49cc329c594b129e29ea48288fe8e85a55f4d423c518588fe2acaf93518653c60a322de2c4cb4f464814e5b9492ca5bc339592a254c6584b29ea38a4a4ebf813237a7a4d42dc7f17c2c415a554c4a462c4a3a7a17c3b8a3a6a3253712329e67cc79430568a716151d3d4746495923217c8706f0fe13258844aca2b49d8a3a320fea285f02c4a72a2a3afe162a788c96928a9a853a4e27a438c94c452451c34ab0a8a2928494327623a93891ab229249c4d55955423a2f8f228a2d2939372762944c9592aa5757914513d5a565296538ae9923044f4ad11d2c52f06514a4ec349351122648ca1e27a08f2fe664849572d252497a465395528643cb282452716250ca28c12fe43ca58852624bd1d19256521))))
(br 105
(k 8 24 0x2c4978609552742b52116f464498bd4f423a282cb8ad4bcc588730656c2d697a4e25e3056f12f42450cc79412a64d55108f0915bd6316f2be49847826d5f58c499351629b84985294e2f829c9d325292fe2420de9e92f14a17c5c9832de11247a9e12208948424e5b85babe59cd896318554ccd88327445861a5e9485c98215a3582448724c23c9b2ae53d0f0568c329c2dd49232a2826ca727a3f8484ad0ad2dc4988512a2848493513125e29cbca2260cad9512324f42aa978872c6948a196243ccf)
(br 81
(br 98
(br 107
(k 6 23 0x912e61ec2b94d116214af94b27c49d4f13a44427c27c974ecab96f14505b4ecada1e09949c8d0d6a9e918468fe2126485b8b92fe5bcb495f23224ea28c11e44f521)
(br 91
(k 7 21 0x9a88482ba4eac8c113a24ecd92122248cc29430ee116cf83b06197311650ca5a8e9784892f5bc51c9b094a8e5388489f1fc0c428a9793d28e27461ade4d4be9192762123f81e93e0ed1d06089b614a59450514848e9190c366cb789da4e13a4645c8c11322241b1271fd0f)
(k 8 25 0x425690a183d4a44c94f304244212fa1866488494a52c888a3a5e1fc4247b19b26e4449a8b12ea2b40a94d116428c193d25e9083053b26a5349ea3214a60545121234060a3a9793b2ea25e50c7513e52cab95151c3d82f82c87524e544cc8911962b9572861ec27ab60914bc670712b415c4a49f48428a52d470ec28e2f8a7a3a11c3b9261451e462cb9a5248451d2f1294650f05f12648c9782f13e1263b8de156076588fe4b838846a12514a88b90c92244a8770f64e8bd89794567cc581fd7f4ec4ecad9371bc51cc312f5c423a8498724662cbc98326e56d2705555c569212a25382523786726e5fd5133669cd597519252c9788b30e2a25149e9372962649d0c351d6f)))
(br 148
(k 8 21 0xca89092716e1ec9789b30e5286085555426c790951bc126568b712a3a9610c914a848b786095a424a39752a2588499092862e4b6a6a2d24843a97a08f2b42b4b10f21d44f8cb2142947f08f0a39962dd351092942c4d12aa26c618688c32b4554bd1092c26744d98226a2144a8429a21e43f8b71bc2dcab09b2121d46b96126a6480bc3a8910f65fc569861fc648cb17a5093a0b793b0ce244aaaba2b4c31161e45e9b7147286b48b117206f554a694123a5fca48b928626c4392f4845fd510a8ade659350c91fca7)
(k 8 31 0x988b130c4bc142488b70d28e85f0c2264a7126164b887f11619c3c8831565542d214b4744ea5e2544885d29a504b8853a4632cafa1244498848ab25548c97a43c4f8a8919112568618b12fe17c2b85ea3a50cac9110fe5044c92f48414b474ae8992ae53969112254398871562dc4989b15a4644895f29e43c14e47aa227c850b112f2f44389f12a32cb904683c9722dc888ad544909692ba154aa94512a244d710928e528a384f21e52c5b87f28649cca9752324c48e96525e6883f99206b89f2745045525e2b4b49194f4c1)))
(br 98
(k 7 20 0x5593d2f24643396313225ea38ad95a43c2dcd70ad32c4ec4a93604d2128e93e246464465212c4484a515715750cb91234dc4bc66d2323a465110c1a1e12ea896115356c8e8b4a8624eb78cf13d48c49cd70b0ac634e2249b0be35c58835d694242ac27d63465471272a230ab292f27a424ae9434ed29)
(br 103
(k 8 25 0x2baa09812a255c9311e11e0854a4a5262444d2919246474b90935a422c2cb2a1062e4c095127c2e4228c92ae4a855cad072ba8b493212643c2497b2422ac4684f94a4e81b89f232484adaaa0ad2144f04790627cbf96721e1648c839ab6328478ab09e5882145b0de6544c8790953245588b1621944691214a4bc5695f12f2aca99b33164f4bb91123256ca89312ae2aa2952332c4748796e085047aae4a95a2dc4586514a21e8c8529322c42144a93e14a53c2dc9d484d7)
(k 8 30 0x12f02049508a58c9b032931186474408b926c3785c92a20c9d0c20bc2e4934a4194770aa1ac64830c51cb796e4e8970c21ac4994f0be2145c9ae2522dc5c8450d65a48c8c90f2c2851c498972742c9191922445b8b912a17ca500ca948892de524648b935c618832745289329653ca193710aad89904894a2dc2445c93a4f85c89d2ac35c8d0ab0890d62e4ad8c312a06d25424c850ca136be8b908a4f8254ada7611e9195317251cd716513e16824c971062e425c9510c27ca54a4ad10f09d0652821b4b692a1e5292122caa884b89b55c43ca890a10ac289487911a5b4919490ab1949789b16e908a3847ade2485690f28e464848879ae528978b7b021e4469210d7294912c4102878852be22c28e5693e1f4278991922e449d0929621e5896f0de17ccb)))))))
(br 142
(br 102
(br 113
(k 1 0 0x0)
(br 103
(k 8 22 0xd42488ca223245885d2ae13cb79310ce08c4288c8488349a6214214a708563c2383988723e4d49d8de10a3291e2424e88ca220952a5310baa32558274ab09521cc92b427a328be0c92545a9555244642ba5594e484988870f22de479091c423c464ab28ab084d45488d0be1d42b94e1944a879212524b08b71162c43987f182448464ab0ab276848750f613ab18b115a2441c4892d253c4649507912a1d43d9091822244289117c3998a0852c46286d0ab25434d8b0429561fc4685354c29c3709e16c1b44891645ca28ad95a15a3d8871522d4a1)
(br 88
(k 6 15 0xa7224569190a706aa48a90baa32595850791cc6584256516e464d108f22e5088f8a115a1b49090a2322245689d29222e508cb0ad1cc524851542325596a0ab22c4d89111256cc5)
(br 57
(k 4 8 0x4785587f0a92b51f1823245a8c5)
(br 98
(k 7 23 0x4d4a71a22544591124206f484939352764bd090ca4e97d0ea27a469691022b416426d631128c84a98216e56c908812d4274a11460712744248515a2849083faae204468cb12a47c47c9ea3211625432881242b48a321e5594f)
(br 104
(k 3 5 0x16a5b8439562b42748f)
(k 8 25 0x52cad2a48489b2f225e388478a15246585b8fe023d494bc9508f10e17d310fe324254ab1312841a4ad16a1129d8b09494d417a092478b7224316b495111a4a8478fe12abe847a6a13a54848883284524ab14732c49c6183727626c459350b221c1f84f2a64bcad12f2d53d14708f5bd1913d38e52c485893222145a8c49474bcb98c4ab62ac4a9111a7524cc8b79212ee214ad96155454cbb94d2868c897b3e1e54500c65b8fe30c262618ce55c9d07e17c4c4ab1094642b8b0aeebf94e10e4248121e04896e56cc893a1dcb49090b7524b08c117a34c1065b9961522247f0b723c254549561128c8b509d1862ea4a87917a2c26586712708b23d190652a46489e96a28a544b09272ac4d429654d514f49795a29255c7112f13a24eab97d2c22a416c892e656c91a1210e2ae4e81e45b30c648bd1562d53129c1864785e99622c4d89390a196558288fe1dc6485449d2b41fcb52851f)))))))
(br 90
(br 148
(br 143
(k 7 22 0x2ea594b9887aaa644b485f57b2e65959f11917234449ade0d12dc7f15523262a8a28e388a3ac22a65bd3d0a719234cb29732b63445c89d15ac189e9822da33e63d5b3665ec549450e626c67d6122e4f4c392f3329c82ac3fb3e3048488b30e0dcb794d09330c5bd5336610e4d93d09d60d670b728a938939475ac98949)
(br 135
(k 7 22 0x28e4ec5fd5d1722ba51c274c688527c7d2924e45e89d8a324c2ac3b13912e6345504b89b146a387f66c33ca906793e24c5189b2a64ec618f209b54cd71a60934e4c10d10755744d83ea8e4bc6294d272514b70b716226cd98c318a28c6b8932b662d6f16b292908c692f1612b65549d17a38c588d798260c5845ca7234d2704d95b51caa82dd47584c092128a54c548a392609b54c4590a4c487)
(br 103
(k 8 28 0x9f12c458e314e525633365cc1d89d14907d2dc5695b08527c8713d2924e4ad95d232554a29732fe5bccdaa60b66484f9622f21ac2d9aea39b330e1ec58c0ca4189511609e4f86b1a6258b186e2a42c6284371222744f88329c27cb286535c2dc8728aa183f88724c1ae1f4b78c151c51ca91cc16f15ab196e67c2f9092d2574438548851822b4588499061ad470e6b385ec48a8e5585956f14276ce39312c25a4a38b12124f49c94d2ce54d2f03eaa64849895d2c656caab160634a393e278fa0caa18a90a1ada2e53906e2ba33ec694e14e634b3b6e13a2b4931390ec63442a8a10a2745c8d70761a4c48388a2154498fe0851fcc39092ad3b)
(br 67
(k 2 2 0x5698f)
(br 73
(k 6 20 0x3d83b83d9725185b1421464b98d14738c56c73055182b58cbb5e0f6a986495328ea18628fe26c9f2ce2f48b96f)
(k 8 28 0x20c4585089393b314988850c5254244d11c629c51ca31525b8ad8a91ec24e5b9560f64d85397228e6983d99209cac25749d82912a0be2c84a83ea424e4b0a126293115a26c5089e8952424c4b129218241858c7d2e42845c9c618a5843c883172464a48851822b44d9920aa1a716d430592b40fe2aa8e5cc5c88529c1f4c31524f835d4724e17c7193b2862ac4d84f99228e22c4f9171364e4519432766287b15a1a6274d118230c770488fa08495d0b2388a31621464298a2b4988a11065241166296e38c9f0a38fa6885594913654c41b3607d314c315228e5391717a4b849c60967276644228592860c15bd2127a254c51690a74f4bd26224e5c9491470ae93e9d9922ea14e9e8c54248b856955514304e318b27645ca488312725cd105396e6983589b0f61dc2f8b930c4f42c2a694949ca39312c412e8b92718671c9d9b14e429c2f8bd2623444f8c30e62ac5c8972a52f))))))
(br 113
(k 6 24 0xb70954241fc832424d44289111a25e4e84e9824c45c88b12658c0f64bc60b3e5bc5b9b313a59ca993113930eb185b89e52c3f98b23e6782f8e60aea78678551829d850cc526c424a792e11613c2a8ad18a5ac9f)
(br 103
(k 8 28 0x8493918a4ecc59692321096f16e2a44ab025f42f94909da7a15a4645086e1849c853a922740dcc5212a293108b152284ad91f12a25e5697206e2b4308b113a2a4469491721fcab1110b95848505849d3144286b106284ae9690923248c8ad26252426a27972234438731c44e42d91926217ca488335c4f827a8495618aa28952622ca314a2a3227650ca2931274465490652a45141a49d35d550ab1094eca193d09d4c42ad191174e4274b70b75245c98207528a538550f620c1642986b0ee5144883a8ca43c3f88369c20ca103aa8a284b709153c588b993a0ee20cb18871422585ba7613a5bcd71430e2144aa87d142254558a70aa4f8930930ec2acc107d1261c424cab956398f205f08b13a3b83709e16c358730ab254710ea1162484e9225145485314221c4987b09312a5c853c9d1569882e4309992a651ca591f0b21a5312464bca28a916e4e48c95a58cd1)
(br 143
(k 7 23 0x7926c568370aa9021ec514c53022b44d83d93a13a2d8408bd18a24e1b8e224e26cab16921c584989272e424e4c5a92fa6494e1cc2aa4e9863020f66288b2ea34c21c7110a1fc3c8ab0e630c7703c9924244593e13d4242ad7514b4bc56ad63441a2a288114e076628c316b2745bc9b07f43c2b61da4e2125a47d0ad0ad514a905390e27a4243713649c698d12f4b709396e24cc1)
(br 79
(k 6 21 0x5249c8932743242964ec444555542ac39865092584d7a7a29c97a120c7aaa84a422c254ca2a3219228cc689d24c9c98a26c508a39722c43c8a9)
(k 8 32 0x1474249d10216cc50430ec2f94915228c418bd03d98a04f24e978358be4083f93a55c9d8a3ac621251cae939276c785b9a618a5557d0bd276a994e16e568274b717a4d862992304524c31470a709aa12514c52d6978c315a3049709a8a3af24f4ae84bad24e46498a4c48c9490c5254488830c52b4274bd0c5304ab13d0fe3984a84bcc52322848b89d1524b97d31e13cb789796e5882b94728a2441d8750ca28c8b8830d20dc618811624e45494917a2854f04f52722e12ca994b2764e4a48a90c52545094f1fc418bd18234ca18c30a751c5898f0e62b55b1352764bc98856a7252454a1e18a08d314bc88325c548a112256c51cba94614c2e89d15a1ec3a8d33442c425c9e8fe1cc1f85f21e0ad9469a93b07f25c51d392864f42dd6f07b26cc509730cd7022c97ac258c8c92114b272ad98a53c698c11863448797214643cad8d116b4f43f8791362545c96f24c55487))))))
(br 105
(br 86
(br 75
(k 3 4 0x1290e65145154f)
(k 8 38 0xc5452ae49c3e9312ea60430d39092164388690ea4f4489552322845e877192234b48b108d0ea54811c4a477274554752325a49783b99e1f412c8314213a4e48f09d11e1843a91f1865496e11e4a4b89570da49d5d0b926c28a678b930626d2115520411a478678ea3448c9551422444093d0de1dc588c31cc2c60dc979272dca187d2ba4845488111a144688bd22c33c6b12119c2fa5446f1694bca98650a910a3a9190a8848a8ab795d27261c0f94b06e51ca99772c60de4e8575290d4b709d13c5c85c91a09d58ccf13d1869084289d23c0fa4e88d3242dc8b0b92c4a70a599e4643386f2523245e88116226cc10268b902684e4a49e98612a0391e1b43594b0c126c4186194b0ec4a42a94b0dc3889102d8488de6194e13a1bd7706f19c90867a2e076a1847c9d0aa4f4509691a25acaa9190950de5486190a1943888b1222054f09d2523b83990f29e64826d792425e8b7a4e2c493))
(k 8 34 0x8f90f24cae96d24214c3e9310ce1bc609651362144a95516e0c311e514458770fe25ca10b08a704625ca10ee1d42584a4b18c309e4bca119e19e4388b12e1bc3f931282a484708723c1d8712da2c4b71062f49089a89a96e10e23c584c329252c28e618a70f62dc1188b2ee52c6787f47c750478ea97821c7553c23d432820872dc3e87329e10a618710f421c49a4e07a9882da478950ea194cf14e22c4282324e418949652221f432a4218658821d0f0a61fc9794f23e1cc418965c830ca70e621ca786509233c3f84b0a14d43e8b11062f4b29214f42dd55024c8f2a21343284f2e49886f12212c418950bd21443c549571061bc8727a1dc5885492e4d85742985d2e44d9550ee1bc9791f14e1365499208f13627847906144648a91221545e8570de1dcaa8971624f43e9824e858a3208f23e584a183711612c419271729487d2a22348485d0be1fc5487712f2c4438c90ce2dcd1))
(br 96
(br 98
(br 107
(k 6 18 0x3943c38c5cad219c43ccf286172ab838d696353b12913cb791705749f4a44687906e55cb794f51c17c5182f4f44ecb496f22e34a8794352c54c94a42102918568970292045b89f28645c8c88d0c653d39)
(k 8 27 0xe30f24a44e8b1055a761bc9081da7248ca591723e5bc25d2f01d92ea189b08c1464f8e615a234670558e228c1d8ee2544a44e82549728c9087213e2b4949430ee1e44d8b113c4844e56d2e44a44a45c84715d50c2b8ad2722729085cb2e1ac9f23e5bc918b60519194a48f88d27c27d532445bc4583192e27c4d99708e21ea395313b0de50c5b0b78de2f8a396f4bc1bd1f1211023c89789738c4844ed0f2ac4e4205292464bc3c8e3232278518ab0c616c4f89513a0b6279192e425c3b8318b610c3796f23ed796e11f16c49849ad22c44d8ab2422a65a4488b11c6a78a389b5bc4a4b792f232584719469e82ad0f19656c40aae0e627424c8516d27c18d9109e17cad84f97216d1dc6586b0ea4585596213b2acb095128e2b43485b21e50c448319724e48d02793e8c85885693a2243912a0b64882da2d8e315617c772dc0be458b71e4cf))
(br 91
(k 5 20 0x22c4f823c4a896204188a0a622d91f1222c422c9b09525c2744b912674b49191c62ac41879)
(br 94
(k 5 11 0x5a48c96215a15543cd715523ca18a34a42c49b09b2145591f)
(br 70
(k 6 22 0x19e0da478771962449e8559522ae09e35c2e49f232cb8498c60e63b96b1161bc0e61524299e4648f0aa99e4646ba1e2044895a2aa7189b14119e4a8ce94610a464b109d2324b879)
(k 8 26 0x1520ce9e87d15512a1065184a93e0b6389ae3221c4511311965889490a47c1412549f2e40a25c89f0752a44895533c06d35c9532433c428512725049389f2ac28c478b126c254e3053d7d3221c43b8892de4e9992ca5a48c8c9024c97155124658de18649d1f0751b424ca3136245291410e6588658b11926443696918626c8c9571225bc6b90a2aa2143985892e20c488891964bc3b0574972148f9561654a45749510a4084b9c60822424a42ac850fa48c1b8390392445a5715541a46d0851642ad391312a42ac274851142743b27a021a1e224b495324c9505546418c750920ce13ce333c20c33c9318619e6b8a31c626c559720822449893d1022c4c88378ea0e66188901bc7333c2d91f5bc718aab6a2aa5184a48568c464b905228255c4a4a31c62c4488c31164a84e92e26c5b4ab23cad)))))
(br 84
(br 88
(k 5 18 0x16e23d3913e26c3e93a5e4178911464842496914e224ce885)
(br 94
(k 8 26 0x3a88b584b18aa84595a9482b53d484518948ce3563c84592614e274948656f41d50908b29e88845b32a287d0750752b40ca27a2494e1e48496919667c4391f2c22ac194830654441249d08f53c2b57f51425c5685905223464879212504508ab2223eaea0ca47d350554445454f423d7929c5589d26a424550aa89d5d56d04792f29e43c3a91155461c659631ae59c4390f26a53d690aaa528f90a28a04d15a694b896b28655c9d967056a3e4a447c65142baa8a0f24a5ab5e45145a57927650ca7a4e52c5050f1415b41944930e14eb182146527450d212225c84d5691291d422d531026343c8ab2c227531)
(br 100
(k 7 20 0x33c9510a948aaaf22a28f86104992a47c3589b18620c1263f8ab24e30cad88321c1fd750cb29c4f84a49512610a5092f19e27cb08b61315444f90f1f42b46d0a72aa3282551f19e1242547f10632cd10854849d0952340955243c9112624845596111f19e3e93a1422b4aa9310e6328612d242535)
(br 78
(br 101
(k 7 28 0x21e618a124e1ecb39212b6186a9883212949352964f49191709394e20cb3887a8e234a5a5e24e218568939532dd1f1275dc30c4f97227a6b848c6b8430aa458a708e5dc0786d0f62545099e06533c7305686b0f633c9f172a789394725e47c4088d1a25543e8670d618c539631061724f94f0e63f83187316e27cab)
(k 8 26 0x5383e9ae2b4308650a60b63186d2b649c1426788615a4586b91208f0b7214878468a719c1e8ad0ca033a8e3292627216d6d07914e3a9211852429899e5c802488a1ec1787f33c5b0ce5c96b3021f4948752aa2149e93e08733c5512e26c29c43c2a253aaec195b25e53c9e86d09f21e5c8310490da4c49e95519427abd843aae16b55c6f13953c2725ca1e9a8ad8b908e21c51c6708527c47d4927a04329ca385b0e624c6bade0b6a789489f1ae5544da1e14e4ba8a1414f45c87911a45c9890f26a9098614943c4b96d2ea4bc4587f11e51c2b44799e688830cf0c61ac398830ce47cab8d10cf14223c9314e4244b85b14f2521ec4d89716e45c3592f14e51c1122a2438b61e4298a110a01f16c429470a612844a1224c4da3e61853c1d42e82114224c4da3e14c9798620c33879212444678da4a8ab))
(k 8 22 0x4f42e4ba99e6654506789110622c4b8ca2e44f421555224508aa9369489ea72143276948952a620c5093d11aa88bc88b0c319e949212de284aa9530aa6953104f92f116539022a25d44a9a91424c4262306ba98726a33c4922421cb91061124589b47c25e27630c6729c9e83126a47c5188b12e1b56d0b910622c4d8cb13e25c731290cf2e49e89510f17220c871420a7154651020aa18897116498b786710a5144a87323c0b622cb918656c9e9550a12dcd708f0b92dc418a30d61d44b83798622cd1)))))
(br 98
(br 132
(k 6 20 0x1290b082dd554a57f25e4d54724628e5b4ab24e28a5855712f59c2ad191654f451d4306145896717abf9214a55b04ea8e4ecad99931659cab97d63c09f0de1f43f82f25cab53c154619260b127ce3)
(k 8 26 0xad8950a1a5e90893a8a21ecc9831454ec9e833aa894e458878b72423249e94314e9c8538b11fc4e4284a70ce50c909190a23242d97208543c2152109e50c9e96f35c1fc50d5118415a2c4c38b92de878e6242a7829e9cb324a4aa92328601aa892f27a5bca295616d4bc9d8ad28a51c459c60ad986464568674a4718611622da558b927c1ae4e4688632ae2243e92f43ca394327a19c2e47f05687125e23444aba4f4a293927c344e30a893e514388631a226d110ca8d1584228bd12a26d2905c93e2dc27d4327a9083c87f11a4bc3b8ab0ec16e324bb8c356ca59172464f43b9672861ec398791c64bcab89b0fe3789e818a5e5144d8c3306b781f53509f4ecb286f2864bca393911a2f45596f27a13e535550c6a783387711a18ccb12f12f5bca194727a2a250d2909a8fe9d8c329c9d))
(k 8 28 0x12927a09105eaaa4288b196948b106717a478ab1a22aa648428da10a5c8310b14d4ad0fe26a524b78ab0aa0619429a8ad0da9c8a08478cb284a18d74a4c085ca420b11212e5750f430d4511225e5bca70a12524bc388b731e2c4a09214f44a5651a2037a52569612de4bca78830621fc5593516eaa89489e94253caa97a1722aa4f94f1291fc6b8d13249d0bd2520bd23c4f8d70be1fc2c46b81b14e42881129514b909d2525b835cb91c42c830c9d1f40eaa895d242988890a7464648552aa3447913d0b70bd4bc2754f192344a113e224b295523284829c2f48491e4e8ad0e632c4089f0fe34455856aaa3248d0a705b192524418791365145c8a12de18d1722152923c3b83258329c689091560625b84f8b74bc9a94f2744b85f0a713a14e848b912e53cbd05c9ae3f84f8b71a2424892542e45b8a70ea554e3)))))))
(br 102
(br 154
(k 8 32 0x634ad1862f48f02b4a9a3e67cc5aaa4c43f94f25e14e114cf1224e867867aae49c3c94b27e574ba9792d228cc90978cf16a9097515c5088fa8a0a72b653c9d5fc4f5590b594e1fc2b49782b59954c5495928a4652112150c9d92324e2a613aaa93d28a565652aca48c5919192514cd94f0fe5fca4a220ad1312fe2dcc892f2be8f97915549cac94f2b615a9e891484a2895142525510992325889781564c9ab2b6224a8aaa90855a3262833c539572964ec8b94327e2a44486b2b43a94910627a5b43c97729246461a2219ebe95b5c411f33cab1421864d86191e2d2a484792a314888cb14612147c3c93b2dd0f0628b119e8c93127650c9789d2ca48cab9272ba4f4a888f95132561055aaa18a3aa120569610890ce6191e1775e4a193b29e33cb08a9b0667c9e95614e628538cf16e5884795342423d4b464ba9512ca2749791751c1e4a89551422aa4453d29256c6493128e9b8e3)
(br 158
(k 8 31 0xd914e2fac48aa8ea30c5896948c186919372ae57c678c1162624a2b0a0a71fcb51552c649cab86730253cc52d6594a594315116516a154ad0a734c3898716f30453c9b8d911a4ea2e9093f1651c62551f089524509592760a2aea61ca78cf0b114533c8f08f6ac23cc1058ae255a46276939432962aa8f8d327e11a0ca4fc47a8a34c6085296230c9da2e38d192c22b25244c89883d91e6c8491651cc8c93b0a7312918569020e66296115615c4fc4fc9d94ea98918fe23254c6799b156634a687b0b54845e9220a72448d0488ca23c6c9860a22a44a8a11636a446949275110ca8b522e2244a8bd11a534ac9612921d58d15528a5449194d5c4b491f24e9781fc47949196b185f18233ca591f2ae4fc515172ea34c4e96126e4bd4712f13b58d09)
(k 8 29 0x989572961fcaf88d2b254cad89127626ea683446787f29e628b1a32276ba888ada324ae887067a2298a460d94c4a8a8643c26288af2111364ada7e246aa86ca4e04eabea28c90ae63cbf9973065e42b40de2248ca8a28aaf8d9314a79492a6b78730b7a4656439a6223c878ab056a4667a421450cf0f25d4a98c33653113732c4d87f21e4fcac89098a49c9d95b2a2584448d12aab289096238c27e54d192b65acaf96512232493a3e1b21a92dc2b46c94e5a4a788f4849b854c9ba42628514d92466a4c691f27e43c54ada242ac83a88d54413a56aba21e4a8a111f34429c30c8918232c3e8951424dd4904e9992a6624b290f1a6909512b22aa448aaa921c42dcd12d21e450af221e5884d87f1b22d4408a310a544c92c238d2f14925e465090a28aca3e314b78538a6a3e56462a4633c58c6908f2c411e91ac254c71a3227e6994b29250c6089d2ae5d4a896521e2468495d25e4dd47)))
(br 98
(br 154
(br 81
(k 8 29 0x117544978b52ae2524645e8ad1114f430c910ce274a889ea5e9f85c8572324585c89d18655cbf90f29e5445892f2c29c8878f21454a49eaba14e91927005124ca893ead84e992938372ae19c1d8730a2a9e2b84a55d0c35445f35e13760c94a1e129544971291e42968795f2dc50d2f15f33245c589af21e4bca595729e232a28fe24612956d17232554a187325eb98588b923230c9395724650c9493d2b653a422721862dccb9b334e60c5393f2b22ba9d8afa7a2f5292ee276a2893aae13d4fd112da5cc2ba5dc61afe9194b12950ca792f2328485b49d8849865eca193917b5d44d88cb3e13e4fca28791425cc5393a9495122e28ab096514543c5c94f2ee4dc97a8e2ca2ca28e4fb064dc4653f2221bcd7833926242b69770fe48c08cb725e28e5e8b2aae2b4ab094ab64f4b095507a53427e5aa321e4338aaa72274569372424bce3)
(k 8 22 0x17909ca524e91f2da534919270ad09a1372647181c8512869481494e13e5c8c92744a4b119b12650c5588516213a4c84e9c65a464a9a0aa91629a87a521042199d10f2e4b88c91f41fc1ac8b09f1343a8cf21e13eb485f057164398c91726ba421291ae4ea7a14e5349b98d29e15a8b92723e5b4aa93d4fc4fd4712f21e24460cb597527655d2724645c9e8613324fc508490d2324a6aba2d256ca299d23e51cb69572725749193d24e45d6115d0fa4e44c8ae94d134649790da30c1dc3f93a51cb093f1e40ec25c930f21454a55d12929c5347d27a12a29cab08b1562baa2a420f2534e303c8ba5c8c903b0431165395a8c8d893f38a1ae4fcbf89fafa948992e26749c83255b5e4a28e309ca4e50c9094b2763244c9232e62dc6193a2aa8889199e4bc1431c44e9bb2d65fd6d2aa5154707346509))
(br 162
(br 108
(k 8 21 0x13f14a4bc2b5372421229c8a113f30c2b4b500ca8c95a9f9232420654852f12924e2051f04d4242049d11f11f2528c93751c5c890a72538528a38be25817c5fc97a7626c528992421ec9394e12c5a8931fc4a414e4693d0594a5212c64fc29c97a2227e47cbb9712c253ca595d11acc88892223e4bcc30892b447d4702844d16a24c169215344093927a2b51915d27a4e53b08d111484b912f27a5649d9472fa5345293f4dc56494a4e4f817c9716a26e5688b09a1ec5b4cb0bd244485570fe2e475)
(br 81
(k 8 24 0x51c2f50f1292442dc719432721cd5f2de8c9170afaea55ca191717a2445699921e52c71a420fe5385693e044a42baa7a0d745cbb8c32e6244569432461bc4f9672c251c9d93a2464f54f0e34bc45c9e8ad29a43c29d232d25849da6e0a75c45b8d70fe59c4855f29e09a4f90f2c24f4a393b5442b627cb696727a35ca189d4a53f10f23259443d2931a0aab885a8ea25e2e46712f4fc1ec9e8914e41548b0732b45549b97115a538a68b935d110a3afe16e4e89528617a9d88d2ae52c4bc9495f48c275111792ac658bf94e12357c5b13953c6248893d2865c4aaa7e15f4a4e312346509)
(k 8 25 0x29c574ad0a18a194e205212ce5e54d31a5f44e48d050d4d4a5991212e43693d2d25844a93f0752c615a9f8952ba0ae2b49d9232b65d54d07f12e264678ba0e63689f91a14e5b85389e93e13e4c8b70da14e56894ae635c8b06d1221ae4685d1e41b4539728c89e9634dc16ebc85d22e1045693f21e284688952c24e84893d15a35ca393b27e585570c0b0a4846896127a0f422c5591a13e29cad0851a29f92f0d12ca9b84a8da1a24e49d0ada324dd6912155c274b944423e19e15a9182ca3e35c87a522c648d3d26e13a28645a5e1ae27cb9484b496127eb689e8851562844c88d23e464908910911a2254a385d12e29c4a4d72740aeb28538ba252be83f8be1d4558e32dd09)))
(br 108
(k 7 30 0x27e4ec888911965749f09529c618a54a4a68bd1026344fd2f13f5c44bcad1c652c44537097a2230cbc9693022d44455f296584508a54e449d4f0afa4e5444684fa6e38c329572961374454f48449c4bc91212b785689792129d2315314e2a69094b2468f8948a716a484c696f2c28b828c338bd16a4ed2910232ca78ad26e4e48b92351c49c4fc14e3793e32cd196f58c8494b15351ca7894a3e634b89211114e519)
(br 96
(k 7 24 0x18312215b49c8fa422acb088d29653c4652312354c3498135e12124694ada2a6c885bc938ab302564b712e9b890a2e09546448a7655c9785b8b504da6e4f92f0815bc6789c9631834a5a31392acc88235392ae6456d09139e3584eb1a16d28ccb06593e33c4d9192b454cd74444a48f8ab51c1ae122c4871a8e194c293b24e16d4fc9719e2aa5955d4a42b694a4224ec889399624e97894a3e46509)
(k 8 25 0x488b48da4f9374a44682d8ce13ea88a71292729f92335e14e4a56f10912e3f89fafa31e57c909c62de4fd170d6a122f56109f53c2a248a5e1212729b8c209f0de9484fa7645c9194f25e1fc5084246f05127cb70bd51c9d23212f25c4596f13a1fc5b44a54727c9f8bd2ae5589c84595503e94e13e56ac61244bd112769497d1322ea29e9089f4dc29c47d2142427c6788b129424b78e65840e268c9f0712b44c95615a2428c8ab1275548f91725e584ae84fa126359103989c922948812ae13e5596f2ba4dcbe92a21208fa5245c7115a48c4d84103a12e288810c29083897d29a5d4ae92a2421ac9909f28c1fc678762c69f890a6e212c693a23221294a8e076d092724a95d0ca60d2913f45c4094b28e53c53d2335e55c9d91935c2b49c9092ae52ca789523e4bc4e53f156634245470b1a524097d26e584b893b5b4b5)))))
(br 94
(br 158
(br 132
(k 7 25 0x29c5489716e5ecb48a331a69cb795b10262cb08b50ea35c9d9450a28952ca3044d0ce2243045a9ae11e5b8304d71bc1d92f05b92a2f86c89111e2843e8931064b8254448a116e2d54713f28c51c7529d2913f1ae889190afa529a84d95b14e53ca591f4844fccb)
(k 8 30 0x9b23c2b4538970674fc8f8b11129486c856a5248c9d86d5142045a4711d42c64d9222ac25c3645882c48f4a4558712b4c118d16a4fd710b18a90a30ea29c8f12910c58c812b4618ab0a90a72c61524d95a1d46194d1561c5550538ca2ac419272c6c384396a0d92b4d3051a9e29c5592e09b23c448751622d4c10672b62f8588ad10e48a422b646447cba96329c6096e12e47c6099616216aa29422aa51432ca789312e3291916a6b820c890a935c9d25e08f3644d8cb15624c6992f0514a92f24643894e22469981126152128ab2b4514a30925742b4610da1529a84d92a0ca4847507112f20cb50aa95a32cc115553c2a46c8a111a2d449922089554a786727e10e3784a9221525093a12f29c0459b232a8a5695d0ea1b45543d85728c9a8c11222d48c8cb1562857104795a26a4e8a730c32c4b89335d11))
(k 7 29 0x10a5c86995a2ac11e549292ee56c2a4c324c6589514258411e90a322aaae8c91292d41429f8a99770be30c979990f232521232538428a994ea38464870bfa325392128c2d46995530252c648aa91f232908aa9124fd650c32522a44996d1962545a92212929c878d325e4b8ae821d532ae1bca792f26e52c6494d2ba1ac53a4225cc295512a2d4489612ca56c574a128e4e829d212c427e948b91162444785729e214b289d2326b909))
(br 113
(k 4 8 0x11f2fe13c4e5212aa1fc9d909)
(br 132
(k 5 11 0x4449c92112949c91861aaa464558539191321243a9792fa1b4c91a611933d45)
(br 159
(k 6 26 0x2325684c47d13a5f44649895a5340c56d10a648569222765acd597343c21e8ca8a192a39394a4aa82d661aa65ccad8ab0fe8f80928c94e698ad91945c27c53a7a13d21c5687126e51c2f87f14e508b11ae25c97927)
(k 8 26 0x33c34c5cb021564384e93e264aa894a9a10ecd88516d28c274d70872dc29c8f8cf22c1553245ca5234c7d09f19e5345497926e28c6b8a54c447c9b1870ad14e69a7a19e29a2dc5393a4c471043d5d2e64c43e97266c5b89b2aa2444289929a3247912e0ad1368f93d14625c8794f13e2ac0f6498a6a525941d85c8a11750ea2e4551562645b8872b443ca1aba0b72b5170b92c243c5b84395a28451d291a63e829c7915634c458b715c13e458ad1324a4d715330e9e99e1234a48794f2765849c8678d356c90890a3e51cc94642caa2969296554a994326e574518971361f52f1191362acb10498f202695a23e4d8a327a4dc2b49f1624e91911f1e43ba42129274d709f4bc2f84e92e126a38a79a6618ae93924234ca287f29a4c49e9171ae5dcab94b29e2ca2b41cc9d09d4a44a53b177534558b29714f48799e21e9b82e58b28a54c9b8a312e2844d8c34bd11)))))))))
(br 134
(k 1 0 0x0)
(br 94
(k 1 0 0x0)
(br 102
(k 1 0 0x0)
(br 97
(k 1 0 0x0)
(br 113
(br 106
(br 108
(k 7 27 0x1d42224f99218c3885a8fe14a14aa084da6e4f4ab87157c27c930b511c1fc5935e14a62a762dd250282568c525e4da4a5c49e94549ca391b23e16a0b72d4b88630ce1fc4f8610e2544a39452824449492e3150909ba4a658849761924888491a0ad16a939420ad4dc3897310632ca58b748426c8f)
(br 96
(k 8 26 0xa911f4642744b89b3243e8b916f2342e46726e0ce4586f14224c2e41f8970a911a1f49289717c25d5509b5fc1bc84891324ab0b955c2944d8a1122278368bb0b28be558910ba25c379572fe1cc7702351f0de25c908509069694b26e1f449d3d141464bf85da4a25aaa96e093a5a2ac3e96e2ecaf83aa6e54c9a97f29651c369550754949d89299246c8c9574fc49d2f025c4695b29653c3a8914248f9472924f450a5a484a091923c46412e4794723e28e5baf61f49f88b24e4a423222ca95a4a789913612e12e9694f1242e541119484274910de09147c8c837a424a49d84aa4e22c9f9421524fc3688c942244c9169142498484c955cd703249b494508489272dcb5)
(br 71
(k 6 23 0xe61525d85d8d70ea2948d2ba53c4248b109214495210a5224378971321566887d03450907a5586f13235c4f87d2424885293a2b45092f1193142849b)
(br 93
(k 8 29 0x1412e42390e1ec4483689522c4083688f89f2a48d06e14c4649296e0da3b95d08d4844284493a06127c428a93242e44592214f4849902ac8b5043d95a0911725587908e224469190f62742793f25e1fc4c9a211f4944c93b1164fc9787f20c17c2c846a421dc5053b0d225a4896123259c4e852a4e20ca686b1a22b4b508506b1fccd84a94a2be2199f18d63cbc97f2c24fc4f92e3145144caaa08512296827c46a5a13e2341e9512c255972122a684b48d5244b4d11322743c84a4d113e5b8438c90be418af9412d42744a88314a524908358ee27ca092e0912d4890973150905692e464908652aa5bc41846a3e1fc244a517220444849519116548428a9264d7)
(br 90
(k 8 24 0x5083d95a4d9551454944194709b29426d0911909da322325c95d284a785ca4a25a1425c902232b088d04d2b42842892d15a4d85c922122a689d09112d5050909b28a9784257909a1f49286b1422b44b89d2aa5348ca424f84d8464b915a948b089b26a4b4a78d11122b44e9094ec4ec4d9091a2485251195342e44b8ee49c294ab2de2429789924c1925c4a3a5a28e9a8a7ac2242ae88494a24abb87d142464aa89d29a8f82848492e34426cad08e4644191f11a5bcad8de2422526891915a51c5099615526e9488d0c20d126e16a3626c4e8939124bc3451f102584569352421062052507d112184408a106c24a848d10fc1365684d28a1f4b08d124a4a4848a21a28c85088127cb7)
(k 7 29 0x284b90b9494aa8951562944492718a1562844b95524ea282acb69724883a8ab26e16c1b89307e19c3f84f90e1ac2e89d112534aa8a512a1e4419270a525c8b02689d0753152525e2324f89126c464232284d707e1424f94d1844b9551565b835cc90f61e44188d14247c4888713e2dc5c95a15625cb38a79421fc6494d15a28a5b95532c544629452821c435c4d93a18a6583f9720a64685c96e28244a121ae2ac99))))))
(br 98
(br 140
(k 8 32 0xa684fa8a1e43d82153b23e51c2e460a7e28a518234a301ea525a96129a50c639451794d4b8aba055a7e428156aa97d4fcc1145594b789f95d28a554b896114294855a6a4f44fd5b12513f3048f93d2de56c9aa962b6a38a289f89711e5345b28c29a3e8855e41f4655a42c42d48506f3044b9168e951023a92b064ecc156451c4dc9f4c426a51cb94842c28e93b3242b62ba4953f29a5642d5451af31d1d2624dca893d2429385a89f04945c93e1843c8ab13f304988a128666cb78cb2d4a8a3a23d6b0b52ec2425c89714527c9909f19230e5a9272a425c679453442a45a4ae89fb1e16c4fa4a534d186f0f61942154505b2e4508c913527a2a45fc974842a49083e9821bc5b8a15e4494d135c0d717cc10c747c16c369312362ac8f0d722c4ec9915d13d35c6497511a3444791d1943d89f0fe514a5)
(br 100
(br 84
(k 7 25 0x11b2da4e41f5110c24845186b8ab84a97d13a3f939424518a9a42242ba92f04ea766ca4a08dabe555091b41846ba9a0fa54c979392762b4a696a212242928ad2224bc5d89f29ab989d94d26a9b8484b084d8950e65f42989326a2145193935c3487b29e5646783d494a892f2360b436ad224a5b4a5)
(k 8 28 0x51cb927ca889284b8ab2a24c4a586531a9d85f0da12e5aa1213a37837a4e13a9c84fa4211a28c9b04ea4a6b892a5e0ab27ca89312425c4319692aa1d436a3e16227435c6d33c27c588cf09f2d45d04f93a25c4d8d70da8885a89f1a2294ad09d95a4445d9590ba6c85a816a9292e51d092b24ec254b914a19c2e49d0e2444a88d71f407b2d49092e4e4a892f23e46c9896b17633c2d49f1a2a684f86504b8fab689d1420fa19c1465a8389b213e4287216a5584bada16a3f92f0a31943c82d93a9d8518ee0b1146254688cb2d4cf0a3946278b48f61a26b8a785a92122226c3384d27c3093915616a9f83393a544588530ad28c6b8cf1423454d0691720e4278d10f6534bb14b18d1d))
(br 107
(k 1 0 0x0)
(br 93
(k 1 1 0x4d)
(br 92
(k 6 18 0xbf8be8a10a21ec2ac650ba424a90b658c8e847c4dd3f2d61349493e1648e87f1325a83f91a23a4282d53731c4fc3d88d2be2943193d1364e81dd1d304284b7)
(br 180
(k 8 34 0x4f41f4232de594459828e97111d544b58392720b1a7e1269c997474569711024bcb796530a56cb51a253c26d79109444ab83e9094842da8e8d250c9b84249ba4a47d5f11d51c4249b9422da26cb28b7102484ac92f0183304b54953f23e56cb78772c24bc2d4cf2f21fc4795124212e94a3a2128894311d4f4254a126e1211425a93e11d4949d8970be26434959222544a193d31c31c9d9472d64a4a79432b25c49e8a32224dc688a1534474508790d2234a19592a24449e9b211e549395544e4909110ee31c468990ad2d45083ea52564b7a4e296474889371551a251c8dada4a493a8a11d19e6a4bc890ac21a4948990b54ed5513e16a508612222c43894d2be5444945a855a3a5449d9371791a4474ad1425354b1112a42d53913756452d4512149d35)
(br 158
(k 5 23 0x13f14a4e445a4e5bd370ad2dc3f8cf11e4bca289f2225548f9211214744756b11d4c44948e89b24284947)
(br 155
(k 7 22 0x1712fa4d49893f4946c9590ca24e8d88d2a212ea284f13a2dc644ac9312361944fa7229ea38305254a49784bcbc9832de98898897364bf8b196220425cc12a223424e5a89748428a4f89095a11a608d90b219ca8ae21162dc2345b8c749c4fa222be15a98a7208b49c3b93b0c22742589925e5144f94a51c9b060955276568a513e264a39391a246ca1)
(br 147
(k 1 0 0x0)
(br 165
(k 8 26 0x4ea761fca797929a50c90890a624e44949095251432957028d3b49424a9da3a1554d5214242764fc338d10d25e4c10724e4369572b418253d1d28a276929394bc2dc34a23ca329e5151d29442427e34a9298d10a4c4bd89d62ca789f1368ea3e13e24a27cb89392de5153129a51c6789c8b693e53cb193146cad89501cccf4d4989392e225c1f54f13128e4d49ca7e2de33d2f14d0be2049f09d13e2841d49b2f64d46905347d25e4e4a1a7e5bcab12a8e807d17c4f92e2551d0ee5d4a295f2f24d46793903e8728489298e23a3f84c51d0fe8d8b689b19431ca925e6153b02d8cf29a254b0a3a27c26d391312744954f2428f89d93555cb5)
(k 7 20 0x15b2da2c619e849470de0fa4b83e8fe060a123ea7e5bc9093147497890a9a1632363e9451425bc9293112e4fcb706f12e53ca393f2762844fd3113f494af9360814bca790911d4c49f94327656c4a8a127c53ca19312b65fcc69752de2629f95f19e51c33c6395f29a2364b84da7e5d53b093134ab95a25e4fc9489893f494a6a3e23a4249f96f1432ac6795f1320b69d84fc972be264ad84696e2126789530416d571091a4a6a6a26a4ed39)))))))))))
(br 142
(br 90
(br 140
(k 8 26 0x4689f89114ea698924a0fc4985097226c638168ab3244fd3b09b25a3a83f9161543c863ad231e58c3b98217751c515270ab50ca5855a761cc519250915e428412a1c922184baa9a1822e4c933c5349297907e2ac2e88d1621cc304a31160f6498c9112122538690c926c50cc70b714e524498a325222c929755c43047507d1369d86090a25a658de1290c926c3e86894e29a5b82dc5182c94a688b1136558bb0a750d3f25c19e19e6486f1ec3a8a31612149f)
(br 150
(k 8 29 0x32418e4d9722943088116215a4685392a1363284b8609364d4a287710a5344a8fa1825084a4c113a1e4649211622544899e1624f8a48aa2d609d2b465992988674852762ac3e96d26252c2e4a319625c4a94d2723f8b68752625e450839252aa84d8a12dc08d25217d630fe1ac4194b2f61cc911622742b44685507e1446911624c558971431f4a793b04fcb395b2444192f12e1ccb715b1f5270ab14e5281184884895a11c588a512a52cb70ad234ba893a761ad6d0b708b33ca590914a25cba93929e534cb093856ada254cf07f4fc2552f23e50c539461222344b89489e11ca798307d274308a51962ac9d98215a234658a32e4d1)
(k 8 29 0x4d44fd252de50cc152cbc88116215a679490a32243f844a622544c4651420fe52842452945234d109793114a56cd115a26cb705b9430faa58c126226cbc8ad24425c608a30ee1fc488cf0972552701f41f49892e1dc39ada12ec48a512650d4b1765f4949b20d12b4508a527e2ec4e8c114650c4d97211a25e25cb185583e943344b729e22cbd850a6a16e52860c973254b1722ed7309715a3d852c989921fc51846ae62443d84a99e4a45d8b727c3163e85691a5384a8b48a38a7364b089112a469090b692e1bcad936182b284d93119660ca295b2ca90868a3e0c929a33cb499b5b4a491b25e47ca29892b620468a4a10a3042854331c324689215e426c4ba5203e95a6492512a4f83e8a2a521129f86ca9a0d94bcb091f236bc89b08d9a2848848c14844fd252dc48456c4a8ad142484c14d555)))
(br 82
(k 8 31 0x4b91911a2b4a78d713e2c4106438bb12e2c46b88b13e5aca7a5a23c3c88c816c5b95629623c3a9a21466b8370722ec2044f2d629e4587913949423483252196575195b42485b839a324f43b8790872344a5092442ac2a2559712ee26c5898d0ee4bd6d09e35c94b322f603123ca32d653c2ac9106e1cc2790924e2ec6b86b8f2c1824aae9634fc1564697f2a626c93a9e5ac4243a8a7a964a4439a222c973042dc5d8890f22441cd191fc2449c848a32a284888f12d1a22785d9721fc2445d883554658ad1161943d8b128a27ca108529c21460c5747d0ea6092514e4e44898e17229c3e89727a244234559a22243c93a0ab2aa4c46596d23226c309352d60fc52d2547cbf89727653c3184b8fa2620fe9d98e12e9f92f08712e0fc3e8ad27c2445097614231ca732450c4c53b2921fc4eca721249cd9)
(br 140
(k 1 0 0x0)
(br 78
(k 7 30 0x53c29c9f88b1822c44f9312961bc498ad11e1f46782ca23a4e29c989469686492e182558910a72541ae608aa51414664a4a06511e25d2d1ae1cc3e8cf1622e418cc90ea494d10831ae1bcb289529a23c558ad1a21424b8e218214b28cc926c3447f0488a11362c52d1ae22460825aa795d3249e9611f4a286124a24aa690931c262929b20a13043c8ad1b225cb7)
(k 8 27 0xae82481bd515544940b6b6aba2ba9a89b09e8fa1d58304f1254b0459563683e8574232525456d0e649c278d7136518458aea6a5949489b2a20ea56ca4aaa9689502da4a4b4459713064a43693d1721c89088f1aeb59820954b49c8969261264585192e68813c6488b304a104a9824883249693d53c51860a4a428b70ab0be5a43a88526a2e43384f2424bc478608850ea468972ec1f42d29286308a5341462a8de5d4329366c84fc4f93925e1a4908892e6534a892711a1b4d926a1d44a88f116244688851561565c8b729c13b1f49794d10a5bc4ec4519e64864829cc9554555250ea2769a92753c1bc6594225a5c8609222dcc7)))))
(br 146
(br 90
(br 132
(k 7 22 0x98a6a5544c860caf8c14d4a7a362beb197109a87516224c9729a3445caa61a25b89aab62be31d1f176524a2939064abe9d84188f8a718e6489dab62dc4f8bb09f1448d068abe9685357923e5149883d0da134c688911f4b49c95214d4b45393506495f1f45c9212c2224ab94d5e4989492722645ba4e26247d29)
(br 108
(k 6 20 0x1f42dd311270a71469d84dabe1123a89d95f0fac184da5e1cc3b9920d60de2dc7d272554a788119628c9488b1262643a92f3046884ea3e2624f8bb)
(k 8 26 0xad08628c6389da9e1364fd6509b60c53c4709b1dc2b4ab08d57c2ac2c8fe162234988951464f9924a45d85c5271164a44c8a3156254398cb2be2ed1f19e1520811f53b23e18e4d8b891a0c29a83251f4845842ca0e56914f4b428a8212d31d5f14f2a6908bca6e938b18c911a5f452c558995cc5293f2ca4a4b88949814dc5186399613a5d89b94f4b53108b049ccf5044a8a311652cb593727e19e9a95a6089da325c8af8a51822649491f0b61fcd797312a2ac658bb19e20c6b0498a50ea1bc3f8a7112264c713e33c54881026b065949793519e98aaa0a70e6305273440379272b44691914a4d8289120de3982f2fe0a51ac9886f17cc908334426c15a2953f3246895529a2c8bc8591fc04a9270ae4d88d2ae1d4c11521ec178510be484409310fe648cb1f42952913e2ec9704f896a62464c588d1465c89893232c9c86b2aaa284182c87d304b7)))
(br 82
(br 100
(k 7 20 0x4689889d91f2aaafa5a26c1755315a0893449f89b16227c4b8a7274235571261f41c456cafa5a23e29e9383f2c4c717924e9784c4b14d45d45d86893a4c54115704f2be4bc2f8ad11a638830a632c5d90907528c558a088d13649c5690e60849ca99352ba2f8b12821fc9fa3204f02790e1cd4f0ea09e9f84b8ae4bc3b85f26c5d84394e27c3f9b210607d26ca093913a3f8848c131c5885b1960e2518a092a364a9)
(k 8 25 0x5196e554d111a1f4b187513a2ec9a89b1524644e42765692f23e5587521209757c468af90e47c2d94125e32d2d17b58c12e969762ae3b8aa97b46423e938939565b826a55a7615a5187517626a234a0aaa1dc9791f16ec68aa8bca4e6c9821a23f81565da822748496b28a56ca993b2361dca593725e4fcbf9632325c8988d929c2e49f1650479651766653b2b6968b2a82174a787f28a11a1fcb90a327c234b70b91828f860a7255cd70518fa29c14135c2786c95a2c43087b35e55d5f0c69373054f1324a49717612e8c86b8fe4bc4f91f31c25c57c63a3229c5b89da6e4e48f92f1564249889f1372b4659450fe27479))
(k 8 31 0x1a25587d10a4840ab21d270ce27e6b854c8747c949822a635c6f0b94d4978a713e0b91a29681f1122641b84f2be1ec5188713e29cc59392ae1b4cf15f23c4b4cb13911a6844497925233c9a9572429884b96e25a304b10c14dcaa811e9d8c08a309a5b49092e23e6b8b93042348315227c538cb16e4c49b0ab13635c9d0234d71022e4c13022749c83714e2649886f31c2aa439b21460e624e2349715f31c8f9690318971466094f24c3d893a4221c2742d84698e37863a6210e3c9ae3644f810e3c9c31f43389711f5e45186b11f65caa847c470de6b847cd94c428c1f49896d364ad91f1269f8bca5e18e4c49f26c2f64849c89fa4e28c978ab26c4694e1b208e35c5f09b1b23e83ea3e2f29788f90e1b24f89a9271465ccaf8c713e67952146484b905ca3e13a6b8690e24bc53955344c9)))
(br 108
(k 1 0 0x0)
(br 150
(br 90
(br 92
(k 8 31 0x14f0a92443b8832922949a89d11a2842b47531c9894714f27e9d85691f2d64a48496726256ca2853a76152a39432e6152a595f0ad4d43b856846a82204248911424c42794927ccf08d2ac16c8b0470ee20c4693b1413243a82b4c74849888b1562849b14f25e5c49487727e57c3989f2422982445d1fc31cc183dac662c4e92708e2345388b0ee4ec29c831565d83247f24e2a4a314718e3249da320a10fa538ab0a131c29c6389b2449b8ad0912425948119242829d1925e08e215270ee2ecaf8551461063f9a228e47ccb0cf11a04288e9388d2b4b99472322046595f14a11a458ab27e28cc1)
(br 162
(k 4 10 0x1fca52364294f2824bca68428bb49c51d31)
(k 8 33 0x344b6a1251caa89111a12e8c8772621ec54828c831fc29a6885080b49721250c468ab0ee5bc8f8b114612220cb683f294d10a14bc9aa4e29a98955084963345470b68ab29a55498922c596e0a120cad89d27628cbb0a11d424e294d1085244c9011a2d909102554988ab13f25e419470be2525296e53cd10d11ec4bd3b0fa2a45194e14d212688ab28253c94868abe4bc9a8751826586882c657c4185f2924dcad8611626896e1ec398c949c4653b1275bc978cf12719e164a705d8b72456d07f53c9a88d12951c5489daaa4a850494a4e212a692f2762ecc71292be05889d49c91106325492965541bd1f11f51c3256f25e2944fc939432f2534ad88528e1dc9495d272424979414ec3f94f11929c9884287d1d46593612a12a8c93e03e83494e1ed6d2622ed272aa2844091b13e3443048d19e0f220c3e84f11a1cc3d96e1829a8269521d4ad0910a142521)))
(k 8 29 0x1061720ab1629382f8ca13c978b711e35c9897610a4688daaa162529a226c4f8cf19604994a554d110a2e42289f136648154c90d218c5b89b1220aa4b93a24e2e4a692911e2443246331c28ca109b0a1294aa93d1562345b9291a21922acb110a444488fa131324324d716e9084c493956274658b113e25c9088f13645825d4f0fa10e688950a726c5b9211bc5a4344a329e444979350a3093946b69ae58c8d85b1352364dc9794f0b64453b0938cb1764383719e5c8aa91f0e42ac4386891a4884bcbb23624c5593519610e6793f18c6346b92723658c2785094632c4186b92e4bc8b13b1ae25c9b1410a4a4e35d690851ae274458a110624caa92212a21ccf11116c65822d2728233ca313546c6f068a7647849cd726a136528cf252554a491f172638388b90de9098227623e5c81c8b90821e4948a127a3e86baaa0539923aa62244a9))
(k 7 24 0x988c10ee1fc429613164d89091225527324678bb29646c8494507b2621794849895a49c5384da6e13eaf93b1562968489d94621428e6493718e66c4289911f5fd6114322c50428c9f4fc33ccb02109f2424c88d15a2149d830927124188a72ec504c12e433c4f942262262849a125eaa8b693f4a45749085b14a1643591f162554a088d2621754c4c92f253519)))))))
(k 1 0 0x0)))))))))))),
(br 107
(br 138
(br 139
(br 100
(k 7 22 0x5f852c8d2bc318a3a36286388225432045f55f15f12d4958b13118e50d3511b2862743b9250fe3484693616d4c4a18b115a52444a7e26ab785693116a50d2908d0fe48d1f07515e24c4c49d12a2c4528a32e42744586f15e16a2bc7f09a14c2bc8d0632fc3085f8be136294711391945b46b0b51d42c4b90a331c1d45895a0432fc4589b58c5b5350b5224d5)
(br 152
(k 4 8 0x1332fc4a91b14a4a4a1935)
(br 95
(k 8 20 0x2282293ab283f96217246846a364d45244d97d2f65449aa461624d44891129a4cca185c96a54852ad213a11aa1abe292968304b14f42e2be93333269c96a3e23e554b68a9143129524af9352aa2bc5491f2ee5a88f17217d6105a93a5dc3194b2525544784ea8621c54846a9220420cc10a94d45c98e18e58c589772aa11a8f93d15e274ad0488a58928fe5896a18c4792d0c2484a88771722b411e2e4a58772ee588732bc2b46f04d8632bc418b920443848c9b0fe3a858943424d5)
(k 8 26 0x4a52d0b093a06b2d523123304b12a24449a97d14a04ea465891126a9e96905b96a3054b0b51bc5251b05293a548274b52b43049eaaa0a52dc8f1631e44e4a488111e544b494b2be4b454a4a07b09b03f95f26d232c44686f2964d43088711617c448cb1612bc2c4712e227a9096a15e5688f3544d46a8518a911a11a5b89d11e354358cb48c588932e42a22d4c09590a6a489695511b48d3d33e25a2545c98116a20c4f5252b24449a95557cbf98e2aa29c5b8c115f22c9f85397218e6a88713647d43))))
(br 143
(br 130
(k 7 19 0x5c89f22c46cb516b274a69ad2ca5dc27aac94d08b5442d5490b51fd3f11b2c2bc8458ae96a0512d56151427e4590235a2746f15926a534b29772b6204a709d2860f25b8c915a5a4a496d4b427450c4f88d13628c564612d4409192a26a8a28a729a354bc85aa7a204a8a4617227531)
(k 8 29 0x10d2ba5a9772b2544565330af9432fa594bc84d94335217c4389f4e4b515a1f437951116304b0864a6a1aa4cc8691a46d2d05196a548b989d26a5385a92d2664d45196528a55c9e94315a5443991b13e58454ad209d2d4b713d28a1e4a88af0b54e43252d1452b42bd431524cc51c909510fa2bcd50d520420c64a368c8a893f272274ac8652e426d250a4a8a1bc9689c8e21f49e9510b14945c95705797126a5844487513ea68b710a2e4a891b13a29a608a95642d44ccb4945076a6925232574a8ada06f4949a9922ee9f97e1724f42c4bf1822b44a9572320548fe5a56d2a227cc38cb1724686f0a929c9a892892a8a2e4658bf0a66482e48c9462b4378bf3542dc5b4c99834fc6093d2d22b6bd89fa6a2b69686a8f24642b44d85f1462dd5f2d42d45352d27a2c43893f17b61c61c9e91a4642d4a92a2b981c4d528a1843e98934632c409191722a4608b72a2a3a460b951d31))
(br 159
(br 90
(k 8 30 0x4141614f52d2f2424bf98503f8b14b5493545b94527604883f9626aada59c5b86d161274be89548c356308b197f2466acb10b107c51a5211a12d2c4bf1961944a8c915a1ac4489b27251cd58a327656caf9456442462c533252b8850d050e651c9d896a9230e918448c66084154327a48d1103e84d15c5c4d511a1ac4b4a69591294154314310425c890ca57c398e225a2345691117e1ac4495211622294882a8a3044a5592724249d86b0e65c53509d554135414aa93e51c5289493a0ea9e8630f627a518cb15e5c89a959272524548711232fc888b113a324aaa3629a16d2fc4e55f2365895515b4b4a193d1292be4f439a222e525)
(k 8 36 0x24614d276929392a255cb995b25a244b79872c257c4cd432b218494935222524bf2f213a5c8af8b90ea2244192d354494a193116e2bccb06a996b5826ca19312a4951232b40832dd2528c30a92865122554528952e65ac448ad26a5244454332412512557cbf29252c3d8a313e2545695e15e5b85897226665857a6255435aba16227491a7a0af3248b0579922125ca0a28612d1164ea0a20a9a91b25225a5884151b1294cc970bf5e42869695520a4f55d2923244249991b0a64489491b14a3e89a92948cc1))
(br 146
(k 1 0 0x0)
(br 171
(k 8 28 0xaf96a2dc409732a2524354588b09631265d4ae8a50ee16a4d88b5fca88434b5324434a714d2a4c58a8ae6192c78af8835bc2d494965152aa8fe13a16a3f92910952d4316f2665844e929296608a4864ade8d89a83fa5246d0508dada5246589b2a2564a39431112125445b8c14d49c9211622e53d13b28622cc189314d276ad96f0ad96a554408c152c5551b13b5acae8a90b50bfa463548d9094d44996f2d65749ca9226a9e84d53b13550caf9392a24244d523414514a48a5a864f52127c3253106085894a29286a6608d4cd091334ec425790a6a662349193a2aa57c9c9514f45952115d2468d8a19522665249c9732b6584525212522464f8a4aaa296a19651214f44ed1120a11a1824f90d1aa9a89a9491491acaa8a946cb51334c4bf)
(br 87
(k 7 19 0x10d4b42d417c4706650cb70e61ec294970713542949309316a1ecc713332c4b57303d98e538b90a72665c421aaa9451965cca192d46464d49099a769085395b2925543fa520a74ec4b96d4d429c5f2a24c4c917f2de25ac38b72526bc4b55f26a8285b93b2ce24c9e95b52c6ed1b)
(k 8 29 0x5fc1c4584464aaa12bf89d1925653325a544b18afad6266b38274b518e9d8af93b272c784cc8c8feae88c90929c25a5847f56cc38162869332fe554c70bf91a5144e95a1e4828a51722dc8f09696a242ae9632129e88481aa5aa324f49d8a713a61caa9235fc5689e97227664a3604d96a919292aa25c659752a22c42d4c915a61c5c8bf98e46c2d52d524296524c38c92325844d9452aabf9092be31c296bfa66b782a4c790d2aa26c3c9812c6274529452524f45691e161354b51963245ed7f5cc52c295334c431c2eeb785aa3218e324298611025bcb089357c354588fa2fe658324974cc324a520a3f85a95a16a5b8b930ea189e8812762dc5c8a6a1a6081623f96e1543c9752c661cb992d2a23248d8ad094933192bf847a765cc9692331c465430b52e650d6f1723044f)))))))
(br 143
(br 96
(br 88
(k 7 24 0x16e14a16a2294132e5acb295129e232505332464b41f4850491841f45b8bf106184428ca868cb95d2824dcd889308a294a185ba4e6a4ab8552a29484b52914a53ca69592a22153d10d2b48b84997a16e4a85a8452924cc568670ee254528ea16a2543a8933744f531)
(br 78
(k 8 31 0x2345fada4850d08d57c4d96a0e2a79752ca2d63289310a2046889c94a2843a8428a5544a18c0a7a4fc9395905b92717e4fd6d142574ab94d2b220c4a896992154c49433625444988114a94817e969734fc4b54f32a61cbc83a84227aa88ac8a8a7e50c2e5271814dc4182697727e16a5fb2e2b22da8209a4f50d08b24c2e45a9271512be49c8b10665ca189327a32d6b08326e5649187121a4f42a8de29427e614aba4e545294142dc949511063242a87514a16e20aa0ad64848b89b2da574689334c4414ad08d2a26e8a9)
(k 8 27 0x26a938912a26044f9292ca53cac89482d48d1368688b15a46c2e8b597a4fd6d08d0bd2d4490732143249a96d13e174939592464a82522fcb54d44fc909512ee6043c9331a29b84d0e22a4488cb12a27c7526210d5a4a798d196254ac84d1a217e2347314f282b0886aea2a212293a6e146338569374c45b5290951a2a1a0a2ca2f4829ba2ea4343792929a4f4c09391525648b88b0fa3245e8dd266484810a7a1a4a426e5184a93e234868a8a9e828830a7a0a5f8398ea12a324124ad1063e84190521411a574ad885414579170fa20c5f97212a252829360af91653c8d29a4c43687910a4e42a93322e564419291922543e87520426a4f8a09420b6519ba2a44d5210b914d4cc6888314245ca487527a484939592624a4a50951364843a9050e6294c39372f493)))
(br 90
(br 88
(k 8 27 0x13657d2516e1460b713e948a31aa2fc4288d1595a52d0aa5cc4945b94d48c5355f192368284a30189364942d8fe57c1fc9f1063d84dc5b9234fca5123091a5a57c1f93632c9b97a37449d1b09b22408a968519ba29a4f84894a48c5ba322b6374948892365382dc3585b266292af84d8f64dc38953236968dd0dd4649c88d11253452a1a0c91b4af83da9a43452864912464224a2ad25783d83da524345288d2f62be9393712927c57c25a2b9365eca385b1469189f92d13627c9b89912a244469412dc27c9186b1b157c4fd27123115391253749d)
(br 78
(k 8 23 0x9295f1232422469293d50410d4e42e96b0ea4cd5f1256949e886912a682fc7f16e48c9985534a528a9b2e4fc434295254a42be6a8afa4aa1892852a1a9b84dc68a4a22428d4d2464a450c5ca7265ca78e21434e4a08389124f48d09ea82614a38a532e2b4b09592522252702a9411724953f11a27ea784130264cbb95f14113ea697b09148c284468da0f652849d290f2234bd9431595047141456c2863d9362dc4f92315b65456c7f07b2469e826d215ec26ca30918fe2bc5f85316e16c45abe246d184d91a13e2dca3a4e0f64945089120a4a45b9b315349ca793f2722beac80306d27c9188d5344f4b68a713e2829388d32e4fc6b4b450cdd)
(br 83
(k 8 27 0x17516954c8915cab9332925749c84514a26a948a6a420ae9289ba5a0cc46c6912927c5154105189f5bc5bd530c60de578b6b0e5eca389b11a11646c5292930e51c41a4e1d454c8db2653c3f8f62322dc0fa448a5414968688f62f49294f0b42241ec4148915d5b04145728627d3716e0ccbd8a55dc15c96a460a08c24d8b717b1c4d9838b4a03db5a3195311a1344f9912e29a96b0751e426c1d889604324388da4841c490a9a2a64b491141092688bb8ad4dc5a44a54d2724848d92d46446c9a99b11a2dc4f94a8684688b0a54f45497214a2f4dd)
(br 110
(k 4 8 0x9f11b494868611721d45e8bf)
(br 63
(k 8 24 0x28c32c3e8a117e2bc51ada2462f84a8992dc4491908349c17b282829191cc3a8c924a0e648c7b07517a3289e929485450da2ca528648bf46c2fc918928ca14aaf9972864657706512520a56c4aa524f85f8892345dc24aa083daee2f4504b71a22452d08916e5789297e12a3682b91615e344519215d45049f12111a344a509f46d0d0a30fa21417c8916d4fc575251190a32248315b50c3684493f3441ec871192a41ed210e22449389183d9812520f65093f0ecb98bf1062243893625a4fc929271126584c88607b0869687928a484564711220da3e93e1195d42f97d10e27c518792940652854d28e2145185f1324fc4681f2ee2fc484a506d11caf10546cd5)
(k 7 25 0x73051c55354389469486f2422bc4d4bf129246464b70a0ae64584c8bf1ac1aa9487b1211228c8c912a5688d1212f4514938f2122584145411296042f47d1aa2fcba8d10afada465210bf07b2bca517548d0d0a109a93f17e5a57528a3989912a2b46890d08326c5ed650552342fd430469466a850a321a29e8a519916e5044a8a51166c43c85b95a9485f8af1aa488488e28289387111a4e4869190be4dc9097708d2a51b))))))
(br 84
(k 8 26 0x11a09b0a69ba4e84d94a13a4f83195e162a085b09b14a3f84c52d2ca4e4a88a522e2048d9414fd252fc374cb02c5450ea2152d4642bc4d9aa2be354d109297e504b90b924c46ca08dd2a64dc9f8b924a9a895029e6e92d515192ea2dc4096510a26c6889513a1ba928b929c2346e95a0571ba928852822346a8952325083744697a232a09810f25349f86e94a254588d513a344891371aa17ea287d136254688a12824b45a42c49b11a4dcb28a51aa5e96117228c539351122b523)
(br 110
(k 4 11 0x1729290529a3549e94525a4d43f919)
(br 87
(k 8 26 0x4f857c8ca9a54c539171454d5210d5234308b91621aa1125f927172488224bf4f42e46aa822541e45248697e5043d90a26a434b58950c94e4528cb11a2e45b8b156c2944294514e5043794d49424a2fca3973484192afa1a70ccb96b09283328e3f94a21a9e8b72749f88c89d0f29882f90d29229c5c8cb1622dc9e93112a46492a52098a4a57c568a5274ba94509d324458650f22545383d8bd1bc5dc8514617eb4826c9d192504458950a217cb483e282238b71962e50506a94d4e43689114e2745b8b912a08d2745b9751728288915a5083685893f10a254379414943d8a724214e8c8ad9424345689282b45cc9b0c64642f88d1bc3b9aa0f65389fa0a0de2897708d5a44284e97a2c4238bf2366485696e09f97a0cc9d1222b49388296e20a4a91911924a8d8cb4c52d)
(k 7 27 0x192308a106e4c412548cb98712924f49896926e464b12944c88b0b129c3e93512a41424e4d46a8890ca2046d1365686a8274ad3243e8b709d2344888909d294d105f0952dc7909d20a43485026c8c94a1ec4486d324509450d51842848511629c4f93512a1e5391310a5355210c909288a4e93d10d2449393526227c2f8792422548290619226282841a6a21a908b7121284b9))))))
(br 88
(br 110
(k 7 28 0x143236604549452d45c86b2ea3043b93b11e24c98853a2e2344d86085f9525049893914aa889d93a524514b5997262524c297b0ee4343f94329e928354528612ba5d4a089313e1065f8cb4648b89b3022e43389d11e544469314f425a868b916a9988da7e22ead82869693b2669e85b12627c5c8bf2d2324ab9872c65249b8710bd25c3391b26223cb688d12a54511)
(br 134
(br 155
(k 6 22 0x25c17247860a5a25a5f91a29e6484725227c304b728a2be27cb696a12370c305290676b468849a6651c31c8f25a8c8464338b709318c0582130615c31c8313e294bf05e5bc3895b14e3448d84fa9e51d77)
(br 91
(k 4 10 0x579232d49683298216a4f9671732fc47925)
(br 148
(k 3 3 0x99a8e17351d51)
(k 8 31 0x15110a468d514f294328a7ac25e4a289696a29e6488312325c53d530a798916a8c8c92c652c6a8832fabf98b16d2a2b986097934a2546a86532a6244e8c916a4ed671471824ec848d52e21ed5d17d2662bcb38c132a574b594b28a5c4b2953276a480fe5a94b51c328832c2224b28bf23227cc797f15e54cae9672ee515590a50c153cc59732fa9c85cd470a7aa2c99c3302344b596727267c4788313e2fd4109da5ab784d8cb296234b08bf28229ca895d2123045796f2664e45c9194f4029dbb53c359a312e9197f29620d4717e54c579390af30451d6713e17f4653d041982b7a360b51335154713e2bcbe98b2e658cae96f2a259c9e941272a684689e96a32457a2211a08d504999852220fc3595d5444d8c929a928a793b16127a525750afaea5ac999614b4ae896aa2246c7854523444214c10975fc1f8af27218e3249687b4944f96f2cead829e6093316a5fc13a4651c1f89f27a4e557))))
(br 106
(k 8 39 0x9b09b0fe026d292ca55d7f2ce564b095b48c3884d8bf4b4b7891a9e16c2383f2fab695d13d4e42457309b5a44a49f2d428e5a92e52c1172d44787148d5f06d24e19cc715f2bc2828baf627e8d82844ba4a0a41e8510b61345c8470c21c43188ba4e2244948304ba465f961292245511272369b84d89296a5a54310a13725ca913d18e14a51c4196a1b44f5330c7544339852fa32c578ad13715ea68998a315e32c8ba5a0b54b4578e211b29a48cb549428e50d5f2de46cbf84ba6e49c9989f29e2bca912d12d6652946449c246af98f2fe59c5e8605232fe4cc48a9a0fa9394f172a389d07f50c498af11924655c9f8da18e27e4ba4a27c5344f8af29655c9f94f286495511231334949696512655cbf2de25a2a65253356c17ea8a3625a28e20d2345c26c8c9512ce232a68af0ca29a9389d2864947b08f22e146a791257509)
(br 86
(k 5 12 0x28a12e29e2ca70d3731c9493f13a252609494b44a8a5)
(br 74
(k 5 20 0x949174fc92a5a55cb50974dca784945b9612d5232361295249ba8e4c44449498e27c50cc10ee224478a5)
(br 94
(k 8 19 0x46d3d0651275342d44b95121296a3227a9993f14526e46493a22127424a89372224e4989120974b4848af276276449331524289689ea6e224abab61431242156713d5449883f9422a51704b86394e34498a7a10a2d44f2124fc4d8a795223d2307f15231c31c4f17e13f24e46453a7a4b88c884a5a50c408b90a75bcaf8851122125093751c4c48f1d424e0f68b8852b69e9232744dc1fd2321215e246a6aa267c48c8108f13d2f65fcb397e8d83d91749c49c638bf24646cbb92e0afa225348b96917246c919372a29e9411452a4cfa7e1592fcb49272a65145149b1a24fd3107f0bf17748c498a711e20545109234ae9191420fc2d49193f25c31da724e99a4a09e2bcc1)
(br 152
(k 3 6 0x2363255114e26e9997d)
(br 136
(k 6 23 0x3693324628a31c9489f2fa92813f1ccb74b4538af17e28aa793b14550c4694118e464a6a7a15350c9714d12e93957094a4a24e9f933332244b49494dc2444949b14232c5383693e31c578bf15c8d889)
(k 8 32 0x4f49b99528259453836ab68b835a921ecb49532f62145488d28657ca789712309ea6e5143d8a729222e2864e8a329a564a2a520feae85187e5a8810a32142fc3fa3213aa88a7aa6039a465f92e0b548c9f09d23c4fca88a88a8a329b9412fa266a995229a4fca09174b45ca4a1854a43d92214b2324ed29152544648b92be514af11907f48c4e97b11a2a4a995f29e50c4b93751c17e9286b05e0fc9b84f2ba2444e94315e5344cd1912d25c4f49f14f5144654731c4489491726e25c2c9492b660831c39ab248c4649ea9a62c48ca58830f6564a3889514be941424ab89e9492e2584ae8c92324a453937246282494a993e224528929232340fe5fcbe94927e5a4a092329e5a9092be24cc189ba7aa689494713aa288ca665452712904fd3d3445c9291172fc2fd4f0ae31c4a49f2ee23c14caf25a928a928e4251b)))))))))
(br 148
(br 78
(k 7 25 0xfe24a4da2e5a95d13d5144796f13e484485571234dc50c4d93f2b24ec4489728a5791b13d24682825c9f89f32cb69171921bcd19912363445188312a4dd270a1a0a538414712e40ba828a12a65444092129a294b709b286484538b913e2fc8d95a03d92326e9ea7e5344dd434b424225a5b4bf8cb1722944fa7a5a91b12d2b4c113b0b756c9983f8aa16eb398529a1972d56d28e1ec418c911e25c6396313311e4d8af43441531)
(br 146
(k 2 3 0x2464dcb5)
(br 83
(k 6 20 0x1929688d8ac84b47b49cab96728e1d54d10e24ec996a41445c8694125a27a509512a64449b90556c0f625cb53442de5a96e2e445c8291e11e2d523123137464a89052b624c4d89b96e46c458a50b5244448cb27c5ad31)
(br 99
(k 6 23 0x2fc8c8c10b512255c1351821f4a09672d4bf18c4f88c8bf1fcc08868c15444d5390e22c6354a59593024e4a88932d65044c89ca2e4444fa8615e4a8a1a8a4492d24e4145c931)
(k 8 31 0x52c90a6a46456c4789f1422fc931214b498812e10e609312fca69271464fd3513e604a89392ba1829688f4dc27e5a85aa325048d9810a095a3449191b3042d5390f213ebe95d25a8282d49995b2a29b96f14a26e9a8a30aa1c44d88f15e8684cd3724e50cae882a7e4e46a92d11e46c950b5032a9b86d2a65a893192554a18492d654489272514988b94d4a689e946574a0825cbf12a8688693e17e46c9196513e2547d0b521a48ca508917e46cd555c13d0f6294b094d16d354b2aea16a938912964486ab1a1ac649192821e4c09590d54e4ae95125a4c424cc145c0892fc4ca6a2e41325a95a2442dd450f22546a89b0f622c304a330227ea890d11b1822dc4a8971bc4f8594c14b4478ea049caaa6a4e43c91b27e504a6886943354435051430aea285f8829428c96a27c892ba5444fc8b87b0de2fc4f9271aa32c9895e4b47f)))))
(br 159
(k 7 25 0x28a48c4693b28e244508b72a64b4b7889172304529612b24dc1725a8a695f49c4251b109266284b895127246c9388945c49d55096a0a45d37159294495230968bf24e5549b9232f44c9a29e80fd2322e24a9695224a415311922b46e941)
(br 153
(br 78
(k 8 26 0x27a26e3544c86a8a3a5a49c971722eeb7a420da4689e85f9aa9194f14f17e34e91891a6e24e31c688b92a41aa918b7212478a30a6a9e2fcaf1234ed25127127494c906494328e32ca88a93545f88f22e5bc5b88d2b22e4988b797a24228ca6a6e53ca506a9412a684a8a0a0a425a94729e48ca99311924dc4a94522449cad0bd0b748c26e5052128a54c3a94d0ae212468a0a8e494bd891a9e5a84b95e24696a1a17a0de1232fc8d4343a8379922ae5684b8c90fc4b47115217aa184d94a564a3890a4e25a8b931304324dd)
(br 110
(k 3 4 0x28645c928a9)
(br 145
(k 6 24 0x31218e3fa9e4949e8b71322849b8950be1bc47818e4d49b88718d4f10d0fe518b711e1bc2f9392342b4811725141928682997a26c96aca17a5944095204b42196ac486b2622841b881172a78c715c2349707f294cd941)
(k 8 28 0x12504c444a9e18ca0b5e5fc5799b12561c5198e17f0d66394f26a61c8cac229ea285e94f23c222a694324e48449531232505371721192224492525a3250d05796f1466388124a112868b917c29a3f93126e49426caf25c4649391714220447897294242649190bd29c464a11194dc4889897f08d2a49c86aa32244c713d5bc6884b8af2725f85790a0854f46a91229a3549092524e3450911924e2f89292a0d52bc9294a2b65188897226a204938bf12a294535373042da15e968d553ca485f1325dc538a314a484a586b13556c2d99b1194dc504bf2ae2be4b84ba222e49282fd215350d0890a1304459771322a25793106d1fc2f89b15a0da4c49b8a323c4b4950d22045c8a545c93))))
(br 83
(br 91
(k 5 19 0x13d5bca98492324449a92d09eade8696a2a4568b911e17c4f84e94a152a8931)
(br 79
(k 5 16 0x29a4b48495b12224cab88926222c6e8a513632c4e88d)
(br 163
(k 8 26 0x1460c91092344d497082638fe2544c4ad10a0ad2349112d32c3252109711248c8305ea9e2449092d0f6508d114a13b43445c43523046a465e85eaca50cb98fe10d1fc219172864d5412a622e9b8368918fe9688692e21a658234358348f620c1ec971fc1798e14b2863fb3e5a831ca59c325a504a78870f63f845c7f5cc5698706b4dc65ade0c931c21a918a32a24d46887656c2994325a5045f02629688291b25cb290d0851c49a841a425045356f2f4c70c232c2f42f435853112468832fe5bc20c9709e1fc7912a0c65089113a2946891e21a4149397210522e2144a9452b62845288c96ab988b93d09d4254b1431025149714b43452d1b2bc4845a81b4bd0fe214448d146431cad0af46c4a85e93a212918b91025485451926e4b48b89d192434dd)
(k 8 29 0x1112340a153d230a091b48c8916f2224358f0c717c53d672860fe5052706f25a9b82790e5a88b0b52865fca29670c624c9d95e16f2fe2bcc728646c8c927264ab84485a91924255c9b846a5a41431ca12f56911918f414918834c456c9188311655c9091714240859521135424a99310909112a24e4c74648293724a11286a9a2440d23d9310da2f44c88724224c4d881116274ad02bd6128a9383d98e56ca994b2464dc970988a12825144085129a2249a8a7a12484bd1160f64e89112e4782347b24e20c5084ea465c821a46cb52f4a50ad29e51843453d2525a514889052a64648d9691172424448291b0f64b53712d48c2f96a25c4088f34425a2949c96307f4945191b26e5a9452da2b44b89d11a544dd))))
(k 8 34 0x2bc48c484578990d622c6386f282af8b79122344f94f2d4484ab94112110cbf17224a5b8338c74dc246908891b4575590355232a6564b52822bc9b8bf11a4b89d92305ea425649ca2ea68355230fa55ca193b2de45c498a515e28cbc8d116e27c9296d1725644954126e53c46a4e16a56c9388d272214a29251462e4aaa120bd48c48cb546c568638a79412d4ab91b4341ec5042be918992de31c57ab627cb515a2fc2b4b728617a4b92726e9685bd4f26e55c8b91b2da50c26d210ea11a20c9691b2469385f90217a4284dab217a528ad3042f43f9412b227c5b8a314a10257a621512fc2d42a246a9e268afa8e09abd8a793655c4e45fca7951604ab9672be5bcb095d282939432d608349d09084a4e264a08d515a26ca28cb2b6aa82d5231025449294a24e5bcd79732ce2b45e83932e2fc3f94f28e8d822c8d16f2dc638d515a284a308d97a4788495e17e5053141445cdd))))))))
(br 132
(br 139
(br 138
(k 7 21 0x4d4b90bf3545588f0b927a6589eade1235cd390cb1aa25a5f95e15748cad98e51c4f4c9a361932bca4a661969789e96e27a6986988d97e32cbe8af8b94bd6709a8b948c8d93d1a617e9f89d2ba5f4a39510d34bd7f0b3a9a2b29e89fa22aa8ab8b99a631696a6226a32e29c5a9852924e4b6a961323553309aaba4e4634a494757cb91970794d4d31351a65857309a97252d3d14d0bf4cc811614c42a25f85f31c09697853a664e8534c155543)
(br 106
(k 6 20 0x2a21566c98e2345c8771161352fcb79332865749f95b11e3645498a28c2fcaf0a351c43850c65a9a2349692e2b64b42c53311a21c9a9361335049d0a694127555)
(br 98
(k 8 34 0x2624bcd92224f4998892ac4c54310a2c4bb92d16a4fcb38a92b626a5f85f982194488a301561c4448930f6a78cb2b62a451a6a0fa96a6226a4b4912de55caf93926606256353cd798725a9a8b1aae20ccf8cb27257c8c96f26651c4c4bd48c53d2714366c979771355644f4a796217e50cc131c29c5f93d0ad92f2664e4a4a5a564c72c657460ac22463041e4b5116244548652b628c9b08d14f48c5a9431822949d09894e2964d49f99f2c65fa3609b4c4ad85aa465c856d2d04c4692b6b293f36634d3d2ba25ab18c58a52de5c4b08d11a62748893327e14a609431114b48d24e0d2464468f616a1a65392d12d2749b0d316a274b91115dd55)
(k 8 27 0x2aa9e92f2be504a386cab648c498d31364fc4b8b717f1b22dc5795f0a756c9fa8630425cbf0ca1cc3045f863ab61d4499612aa5349a8559362b688a5a13f50c4fc57ab6344b0a660c728e50c698951423043287319626cc58994d4b08a514d2c5190d917e51ca18b920c8d9670c719915b5bcc59692965345047d25e49ca72fa2bc3989197226c968ada6627453cb117e46c4fd6119659c1062fc9709d1fc8c94f0fa2bc5196f10246c1cca18cb31c5c85f0851964786585797e31cbf9194cc32c63a4e2863a86596e16e6c8b78d94d41d4a689d15e09d0fa31c9c9616045792d0c7134b510a46c5c8a0a62538ad9330f6304ac851172204988932362849794a9e97a27a4644e8b129a50cb09232ca4cd51))))
(br 147
(br 101
(k 6 22 0x4149d24a1ec5294f25e20a5e89f246464609350ca54c4c43e83e8a74144f91902fa0a464d910521c4d49131c3649794f1cc1b2638a527e48cb904e8c72fa829611822e4b79352bc27aa69622b257d2d11920a364d5)
(k 8 32 0x13300de5e8d118ea994709d61d051a62e41f5231622a69697d23653899abe62c2c246c978b12ce53afe4fc18e29e9189d29c5c9491824fd6f0c720c18e828852c24c414ea088524a18eb491b10553cbd1a2554968224b534caf8829724fc26cc14f40ea50c549872825549292f24653c698b929c68aa20d329c770c709d17a2d54d14f1dc1fd7712e18e918b9262304af93f36418b53d2316a524be99b2d64eca995d2b25dc5892f11230414e98a5a57c9f9253142362e4b793b29250c4e8a3a46538bd162534998ac94d2862753d0fe4fc2d95f0a725ca514327a25a3f93114a5f4a992527e1cc5c8772be2bcb70c5062a9e2e50513a1064f4a516f29ea08418ee14e4d95f0c748c29d2d15e4f85bc9993d1a6284b19d714a0cc3486393e21c5252f131504a385d8ae246c394e1943992d2be9a85c8a689d4ccd5))
(br 91
(k 7 32 0x5149296d1624e45f52328257c274b085a89d5153309d544504bd1253145256f1454d53f25a4848c90d34612d11a314ac93d2d252c888b51964e49d93126a34caba2a5045e8e19bb464515252a622a3b90d15e4854312513f314a884f26a55c9886f0ee23c6590d242464178af5cc26a5e9b262c5d8a7)
(br 99
(br 171
(k 6 27 0x2f4d198a534908d52ee434a3a5e4cc68d3b0e620c48d672222e68a8b1abe14ec59052fe65cb58872aa56c20d43)
(br 67
(k 2 2 0x9190d)
(br 65
(k 7 26 0x24a17e0bbabe9797359d1522248417e1fc47a5e32cdfa466bc398538cb2a25dc3c8c52224856f23219625eb39af4f44bd9f2aa5ac4bd5317746c4f825a28a9da2a4f4a39732d22e4a8860a824852f0f20fa8c96b2aaa199717727659cb791132e484aa91914ebf8a19b213134c4b84b30e5ccd78892824e4969230e6ad84493b1722845f)
(br 83
(k 8 22 0xa629ec580c623d8b53cc52c2274314cb34629e868c592218ab996f48c4ccb51515049e8928d34544544a97911e2a43d8a12a22749088aa1a4ccaf08aa869d85dca694126aa189d98a18a9994f2429680fa26634a9e25c699674648d82988cb46524b19732624bc2929698a9183f90d4841312325a54f48c969532824f44b99f4144344153133e5bcbf93527a2d4a19722ce8a896886a9e504aa90527a454cf93556c0d356c17291a9e3182b0630cc1fd9f0c55fc218b517624c3596f34650d3b04092622a318990d34145187b13a484868bd2bd47)
(k 8 29 0xbf11248c82a66524c59972e65548c83885f8a399114768d234cc2343692a12a3547717217ea48d31232d44445f8d325a4d45a94912a2e56528611e5249a9964154f0a6a5e5541c51924a34c508b90a1a9a464bd20aa88a389119625e62c65aa210cb38a3112464889552866282d46291b2fcc1086925232a786b1261bc6989f1462d45d8c12863d8494bf1964b45a9470e64649702eca3a9e24caa911314a69412ce50ccb9213064cc969190c5415310afa76504ae93926a34d5b0a091b4bc53439919242434a08bb5a49990526256d3d0b917c23656c8f2466c850c5a84089d89991b2ba5344bace15ebf96f57c258bbae611a2a850caf29a4f52d0c132c32c499220a6a4aaf90d2c25a4a88aca7a4d4bb12d1cc62ca8a462e4bf4bc4bd312924148c9550be56d15)))))
(br 79
(k 7 22 0x1152c614516a8a84549734c8d9212465052f0bba2a439830a732cc5861ca4a2a1cc5889b28a31498ab61154c48d8d52962fe919431a66fc9089314eab91908d2ae0e669a1a0ce2fe4b94f19626cc195b57c25e969052825848898b2aa2ec8d95b2be53c909232323156f0cbade236aba7a5f8d9)
(br 163
(k 4 9 0x5385f16a53c6991b11e52c46d67)
(br 179
(k 8 24 0xb5454928a92be19c5d8c11aa5445e89d2661dc478a105a93d454628692d22c4a595f2722948d833a762f43152329a504286998c53544cc2b6b69432d450cbb2762a44485aa36276535691330b14454518a9282e4bb1494cc5755129a15f25d430d311a9e825d252860ca5d8a129a5f46a88327450caf93324c514a493d5bc12eaf97a1624345c8a917a538998931762a45c96f2364f46996a0ce46c4e9331262f4918d531448d5711b176494b99430ae29c770595155cc4696113a5445e9694c4545414bc4bc9d98317a5348293d18a29cab941087444b7a9e5f919)
(br 95
(br 159
(k 7 21 0x9888886a8712a22ac508a92ec514b90d5234bea4a2c25e899a5e5bc19699a4646c2f499a7a25eab8888a531257cbe95123628a2fa468d54949a8b98974c461cb913155c2864e97d2926085c8b192e24a5fc2995f5dcbb13529a9e85fd252864b45c9314bd150b52fa26250c9995b2a4c50b9a8a2bebe94923669cc395714b50c2eca2a5a2ca988c528211125d5b0cb91b25d3d27653cb1)
(k 8 32 0x2be8a95e4e4a897d2d22fa96962584a48991123441512ed1535414a8a98214a9886aa42504918eebb8d31522f45a8af8868c116a1aa24aa5890abe998c3b7e17a509b30d354416a3193a0be285610372a24b54508aaee2582ec5ab0eb1a862c64d85454320c15150d1532ec582a2504a69aaa18a1aca20c4d98b2be2954913348c9891b09d14a6595725c55c5a8529766282ee50c2d9991565f45c97b0bb51465c7f07f52d2518212e4885a8a51252ec492ae8a88aac22ca9894929e0bb45593142b98869152f64ecb197d2824c4a694f07746d3d17327ab782369898a14a4953d1234cc4f4cb0c52ac4cc9698b1962ec9aa1a10d52d4316121a908434b12862ac4e8a1aa22042a49dae24d4ab869a6229ab093d454a7))
(k 6 21 0x274588a72822345e8274589531521fcbc96f29a4fc5952550c29d154b45c8998cb35425cbb09b1766988a9415444cc8f0b553c5451b)))))))))
(br 92
(br 138
(br 152
(k 8 30 0x2fc17e57a5e56c478544c931c2ed1f0c722e9a8ab9521695cc97a8e18ea189f1562dc9e80c9494bf4bd4b0af18e3e81529994511e574568bb2c222c4c94b554a38ab16250c488a31b24d4b591f09d29651c9a94316e26c8f84715657a7e254628cf845cbf1561ec458470ee73c9c8af126a185705f94a2546713d2d28f857a3609b47cbb96754c2bcc709321c14e8f91e33e58ca1a8e23e51cb717b09531d3b12556c45d3f09297ea5823c4394eb59a616b15e514ad8ad14e34c5f99547c32ca38c514e34d7709d14e314a396b54c55c692964ec3d8c728627d0511709291729211c5ba5227c0625291113e6545dd5b09d264a49695640ae8b91116e56ca5a7a4ec9989d91a5f85487b2ce60c4f84da525685b92a1a662817e4e95e31cc90c951c4596b0adad618e9489497e13aac8638d6252ab85494a4bc23455a8e1366493d32c234b584997e51c3d9ad13e5cd0514747d0f)
(br 172
(br 134
(k 5 12 0x368a21761e8950289a658851a8e3242fca714331c264458bf2742be5790f2d44bd55)
(br 158
(k 7 23 0x664698588a387b2a65e4b59a628c4e87117d194d08b589f304a508bafa3e8ccbaa2fac2834d1f0b145c4bcc72c662817e32ca523e50c5589b2c457aba14aa4897a6a097ad21e96109a6a887821c990da5f8ab9aa18e4f88894e3045296a23e3144ccc12224ec9c887a4651c8d93516e31d05)
(k 8 26 0x604a511e698990ee05497e9793b2662ba9a8cb0652ac9485d8c51dc918fa0a7294c90c907747c9516d0c947d5b0628fac2810634d6d3768f9361320ca3e96b3545ac3ea1e0bf07d47c9c94b18e26c8b97910e1c42c4816c4d0836a1e60448c878650f450d51156325250812fa82865ca5a662a46998d24a4a49a9232e6a482fd1118231c4d96a04f96a29c6291712a1dc368a391f644be92f31e1aa9cada5e43296358418ea195727e2dca388b93f34c2bc69a3e26c34c494bf43c64443d112d4294c102d51f2661c49d911252ae9390654943a8da272254a18bf0daad82552548c2a2b983696b47caeb5a1a617e6495f24623c6593f302304ad8b521ec280eabea865156115d414194a92742223049d26659c4098d29243d55)))
(br 139
(k 1 0 0x0)
(br 163
(k 6 22 0x9a88fa7a43447d212464ec9c95151447d7711f56c59d632525cc5a4b084896a52c919212e63046588f96e28abb8adac64a4a896d654c393313d1966395515d266a4943)
(k 8 24 0x1a6a18a9156204588c524617d4bcb291115f4fc8d887a5252c82ace13614e5f96e17e29c4d0c0aceaa85bac21052fd4905494e5684e93516e3b85f84953f59c2fd4909d18c6585f96e2b49a8a721c192a18ad2c2444828cb26a524c71894346044d56125e324414b70d31b48684593a5f427539135484242bb94a15a1dcd51692862dcb092f2fa4e4b11232d25f55109cafa92a3e1332923385a4bf29c24a9793a68c59d8b32e25eaa95b14921c8785555d1211a650cb38632bea4935136568494bb266554478c50bf29c8894b182524829231464d46989b1dc48443d7f2b68682fc8696b2228796e9d84d8ae9431825f88b16e2345450d10d2762a45ba1e09ca3ea294329c4ec9f94358c435872d631c99aae27e2a68f8d524248c28c60a7615347d5711131c658a89954bc47ca72d64d53d)))))
(br 110
(k 8 29 0x2624cc47c414bf2d24d4408d50a92f42145e92605494e54c3d99726a53d332be59c4189f136ad8998b604e54111649ca747c6d03097111a1b49d23614cc549414662a1e06d4e51705f94e888888c524404690a92a721ac9a84e98a9e84f49297e1c4938a503494e6296a23e31429cb513a2fc7504986316a55c4d8812fc6a90f2221aa518a897a56d0d086a3e45c8d93d24ea38438bf2c243c9a9552a25249c8752b226c9787d11a22c4f8b522e46cc10d50af494b1)
(br 130
(br 96
(k 8 27 0xa78b52ce594ad86710e4c44987715a5ac9a9472ba50c2d52313529e13d1294d527286594275592d45484688a2ae9897708d1361e41b8652622a48716e2ee3b82621e48d13d2743293e1dc42a820b527ca085a8b7164228a943c49cad47c1368f9352765bc9485f4cc2462dc549354cca195d02b95915a20c9347c8d97e13d49c3a6a08439524f42fc932521a4508791022144a96d15d2d424eae8ba27ab485ba6a43c27cad47c2665f91f48c5746293311626c3a885364610ba88d15a574af8a916e4d462a6e17c9185497e638998872c62668788f89b2745b9234344c421d1f14127c918628be5d816a24e4d8ad24c5493147c5b8c710e4fc5f88d19622caf)
(br 82
(k 6 20 0x949250a734c4dcbb07947c24ca304793a2f4a90d90419b24f87710e24ca28bb14e0842487913a3e89906ca3e428548bb236264b495d25214e4297e27229c548e21273644389ca1e2dc5f9421422fc4690f28a27cb5)
(br 145
(k 7 20 0xb555c9e93311e17caf94713e0b7a3ea293a23e4c49a93d2be2fc468d513e2885f8a2a3e554a798724a58c9893d2669b813e9e96a9382d4bf4a434c2eca94fc13e23c5f93a8781c4b521e2444e98a1692a45198711a144bc96e27a21e2fc9d15234c4593509f49c2fcbd13729c9fa720be28a4f51f05088d13632c5a93e9384fabe23ea388f863a7a8784ea7e24a5b89e87b14e998a78c72f4d9)
(k 8 22 0x25209f17619c41ab63d846a6e49c6590d26a50c24e4f49f10f564b586515a53c30e6c8c390e51c4cca294e24e5d88b15b19c2b44954f1362343290d116bb8d31ed1f0b88d31b24cd2512229c328ad2c251c4194531c3b93b10f08fa9e17cbf9292d61369984794143ca1a8a13a9f83da4a28a4f86385da1e9ca6201851f2749b31614cb983508e0be5d8870bb14427e4da862863b84309129c51cc71965781228f92511a2f8a92722bc6390d21e274b70878c69529897e26e20cc396b24a614cb97329e4ecb395728e2fd1b))))
(br 134
(k 8 26 0x9a9821dd1f222a79250be19c2fd292d228c5d9330ea5642526991e51c2b4a71625145b80ea4295b4e44f85385fa6e58ca296a1594e55113a4846083389343c43d2914f26a50c4395b26e9d8a312113a4785da8e25228c28c792dc274b12941eca291b25e4ec699290b5564438bb17e1dc5b8a72bc53c9992f25226a29e4ea765145b91b31c59cad8a889096e0d3274909771aa27c4c97e23431d4726a57c494b12669b84e9362a26584dc6998e51c3585f10a133544bf15126ca493553c1a6a087911a6649e94926a4cd1f13729e51c4696516e43ca8ad217e31c27cb128e2d429d6912143c4849d0752dc4a92211a34c5891f4bc13a699351922f4528568a24f414e4d96a0589a64290216e8889ea4214ea3a8a12916e4e88328e276878c719647c4093530523)
(br 146
(br 82
(k 8 28 0xae8aca6e4d4559b25940f68fa722465e88d12748419f53cd310648c3e8bd1362344789d24e485170d35544f94e57c34c9e92313aa593f1462a427c27c4d8791526c854a2e484468bd06728c2ac509962c428c7724e8784dc6992315943c4f890a7a6c86993a14e46848cd91a65883b8b1284b709093a64853c3893d1652343d92329627c4ccc929c9f838a1e32cb512715623e4389d2864c447cc90ca2a429893abe5546983b93d0ca2a4c293f102554918534bc0f238a1e2c4bb129242121594ac8c926a1d4baa624cc4843eaa2242a2890a7a5a43553909d21428890942126468438a710626c8789d22e234274410711443a887926484a296a20434c469622f44841c9510ea624288812a4bf)
(br 145
(k 7 19 0x1291920ea4444c96a2ac1788f89b96a4bc9f0a721c33843a7e2c431c8f09d2dc2d4a787b25e21c5d91f282564988b1192878878c71524689c92923e5049f9812d216e6c8b145c23e4f9aa06d4d45488f1360da4e8b709d234409312a22c4bf09b0b723c06e5dd4f29c274cb14f4dc9784327605491a20ca731c27420c4789b2c64eca90e65f8518c717c4fc4796214e0be5f93f15628c478d9214bd)
(k 8 28 0xa65e9652765049482f4ab14e20cad89b1a61a6369b20479562dc4f94b26a9887b1060f61b45789f2ca3549a9415cc4a8bb14e10e6995205596e5e8ca1a60f2548fa0bb0fa3c89f95250821e98887ab65e8c52342543c8ee27e49c69a7a04d83d98e28c1e4af23e49c6287143c43cb70af1842bc431165e8d30ee21c538b113e0da4c83ca524e82353109d2bc4a8d518e4fc3e88732418e3249dab60f2478d31562843b88721429c31d314841764f93710610626c9e96718a29c6588798e3d856d4f1b258c53a2e4bc50457a4e4ecb50a10a620c2a23694e2043e8750c25e45896527a2145a9291aa09f132274579512622a447a7e5d8988a224cbf)))
(br 136
(k 7 35 0x26e2aa4c4588932be144458ab1464798528a4d53d0b74fc3289b19650c549772f4b287710e26216e878c91a621c3dab6254948bb13e15609b4f44dc9f11e194d917634c6489196a13e548418b507729cb38512ee50c50cd331c45d3511716a3d98a28a48c5486c98e21c9f8b12522745d87713e5684c53d2bc4d49f97e21e48d27)
(k 8 28 0x6a89d89d29287863a622a68f852a4e2628b8545451529789ca8228e4c46592713e5245d8b525e515230af32417c5151f19623c2d44f52329c2825f9aa17e2b44794b1462a46c9264bc3655530a25ea1848d271ec5783651f4c45049885a94aa38648bf23e2846994116a8b9334d44dcc1047cb52ba2468ba7a27a6384d09f92719626cb52c62fc9d816aaca6e16a8f84fa4e918b72625ac9983d8b545c57862959555350af15a6488b92152c22e5f91f15a8d94102e93632c6084d18e4dd0f05893115e554a0a8a294a19371b23049509887b14a4cc5a8c1314438991424fc8788796e16e4a8ad0692fc5781592d456a3e9a91b1322fc9890f28a4f85b89f2c4a08da17e2aa2b54526622c16a69ab21f46589f11f50c47c9b13d3145442ec8f89b15e5f9451164cca38c54d44fd2f09f16a939173542643046998127250c9b8712943c95116e2446493a9494f)))))))
(br 147
(br 101
(br 108
(k 7 30 0x9b852843a0a444aa9192fe4c4c392318a13caf96e1dc10d4f0f643c13347cb793528a5b85f0f654c238a110621ca793f26c20a5a95325c29d2f10a20a4fc3991f21e3f84d93f2a42744d94113221c3f87912e4f85aa2e2524884e96220a608439aa1173145892526629cc7)
(br 90
(k 8 30 0x2dc214d52c4be96f2c254c2384f54d4842d9230d616e8288314d3149b9350be082a464e94e24451c464a73744149296914e17c358c5106638c127e125274588c544424654d4f1aa17c9a86b28e11c2d88316e1fc9f89e9ba4382dd4d2c2554a492526e29c9189e9ba4fc88a5a2421974849c92d43c979530d54942754526a24a3988722231c4894926e4fc8c92e0579aa878c71824cca98472ce20c485432922ba1fd050b12dc9f8aaa6a0b12dcae87b182628918af29c305374a40fe6e88d07e2942b87518a1f44888718b0dd54ca704592567c890871cca385793615322c0b14d26e15d3748b11c2be224a38570be29c3995e198b7a520a52dc5b09b1164185b9212324a44142f94a4dd0f094a5a21ca08d519211cc39474fc43cc109d1ad1f)
(k 8 31 0x4e8f8bf80ae87a9a8f969354df99711f5bc23e6e94351c485330be10f4948c94a1ba23e879124d4495310a18a0a6627c4388b2722344aa9a4f4b48a5033a3e6ea0a4fc4f41aa99a0a4b8368b110a59ca193127e25c472bc3a86e8a529c4cc329550ea2549a92d4445b8d114d10662862826c1fcaf28e5884f98a6e8204af1e43748d0af29c43ca122e48c9a85382bc468a71054d0aa0da3e857a622bea28579124dc918d10af2950505793e29c9b87d5bc3546ea4214f10f494b79552865249896126a29caf2324842d92326e3153304cd25294275a91a24d4a996127e48c5392d2dc14e6e92221e24511054c6aa0a4dc3fa664b82bcd531ca9025c9b29c5289f9622dc9e97a0a095e50c438c913652482889354aa91925a3444193726a48c5b8a70b13149fa520c5204ae86b26e1d44892d14a0874149993a374374b118e45c688bd0fa484c1)))
(br 143
(br 110
(k 6 20 0x5149c8a52921622bc5e8ad04661ca328628a4d428cc520a4f4a08690c92444289d14a5385b13d4dc2b44590e0892bcc10b11822a4c38ad15e5049f08c97a304b50568ee2be579aa13e22c6b)
(br 87
(br 77
(k 7 23 0x26a0b54a44a97f1421f4998991612b454a0a5142d496992484224bd14d126388378bd1fc34ca9a4a2521a6a28a11921dc4884718246446895112624af8812625881dc7124a2c42f82d4b134c2d55f12a6a82f48129c1aa3d8a0a4a224318a0939252648850b54845493115a24a5e838a1e17a4a93a2be2f4b7)
(k 8 27 0x3b83d86a8ad1dc304a10c108a53c699392942b5490a521c4c9210e249446cc92ec17c570ad10a11c50cc10e24941d85724c0c912a0e646933304d18792fe1f45289924a8282ec472b4244d32724848912520a3549d04e86494312669a0a2944a885272484274331424f44693524a15c3252929c15a37952091354b10468448ee8289914a0ec389492422a4928b12dc1921c44f88d09330450a0a6d4ae94721e20a569391694845b92514e0a741449a52182969430891942247f16225a4e89f9aa5a81cc2650f16e22c8918b1c42dcad07b10254cbb1451fc205431aa24a4b4829352ce514a716161cbd))
(br 91
(k 8 27 0x8298a654ba9392664f44e8b50bc9332be4d84dd5d2d63444a553266628a10771d41149d30454c3449b29c414bb0b151446428d0528a20a5388788313e51c9b15218a5da6225a4146c932182415410b534c27a415312b40b519426c9d5044188d2a60c1414a6a524385a90529a18a9ba6a14e5e82d5354842622749b20a928a084ea4a24a629051050a9ada524589672fe5f52913aae8a98489069b8689a6286bc882a620b0a0a495c313ab5a7e1373148784e969142182ba9511523644182b98a0cd051052344fcbd0bd4842a64da4a20a568d32241462f88321e4f4098a713621e9889527226e1cd3513a106628ad28e4a426662a3226e2745a95f28e4d450d290d360c56989116264998d11514c44a96b414a5)
(br 79
(br 98
(k 7 21 0x4fc5284886122d0515214e4e817d0529e4d46f11b27e5a883054a0a5649b16215d295450a93549c8a993f29a20a2944dcc129aaea5226e4c84e91229e4b4585053265eccd90f4c4534355295ac3644dca72722c44292d17614a548b549461c15d4fc5f132254262c185f236929a614a54d0f0911c4ab89d0ee0cc2d45b19514a264c391b20c43d6b04aaa62951915d4dc73)
(k 8 31 0x36427e6a9371221c54d09b27e4dd870935d44dd2d11646c5d8a72d44a85d8d22044fc8d0a1136b48890354a9a4a5645d8912364a49b96a22c2851910204e4485da0a19c16a6994e14e4a94a1764c85d93a28c2444943088b26c5395214a494828ee1362544e92520c12d12d21e50432a4a5fc4a5191261fc9b0d622c4889d2362ecb508e2543b8a71125889f86d1262344c8692361944e95a0aea52585052d646c2e88d0ea4e45b5190ee236a78a312204a8de828a324c2d48b0914b43288110525a5689ba4216a588bb0872242449d304294588549822b531))
(k 8 23 0x96854853cc52f62c491146214414d927a2329c86986910a1e4419292824dc6495a1923d9024d490864a4a15a4386488d27a29e9290508e1bd1b0a51922b4890a326e5e86c86f44892917aa68a531426cad282152438d114210e1ec5288d2822f4c92424e8574c38b11064d43485d2d611cc50d34e4a78851052a41ec7d1124849286c97a21c570a0a5224a908a0a0a464a285f05293a465770a55a42528292d24a5dd9b06611248826d0514a464b492d0fa6980be234d1169504509af21c5e8c51a614a4e9210d22c4294914dcb5)))))
(br 155
(br 159
(k 1 1 0x13d)
(br 110
(k 4 10 0x9f1acc528221c5a85399214c6a8c1)
(br 75
(k 5 19 0xd62726887d1121cc589350d14b431c830b1494548b513a21c31c9f17a29ca18b7)
(k 8 26 0x21ca78b710f4f5051054a44c8609a229a4986093e2664484f94a2c4b48af85ba0a324ac86f2221aca784895d1824f94314d4a4c526a1228d9210a10c54143788d1a632463a4a1832764654d14a306828d123657c908b135418214a245192224d4908bd09f1b2264c724a9d84fb2e2de94815a2249297721c21cd931c528c51a63586895d2822f4929215a4cd894a8646c830a6a662c48895326a4944f8d12824a420a999252824a42f95331e5b8bd4c41dc20c27c998b126a6296e50415cb50d12945e8d50d69182952910e464465432a6022cb548c528488b51231bcc527c20ac391a27a588a6a8208d244d12bab784fb3e29ad7830ea898a504588b55dc9084654d4942a21226293e0da88ad214a3d84f8a516a44862a66162266438648c51a62c4ae9552724d45d941544a982a28292234ca08b52d22c4d91351ec56448d052944ccb491b4954f03d8c527ca7a5a0c953c4b452929415311532f4a7))))
(br 161
(k 8 32 0x2dc4941255353328e544508d30f25792927e4c45287715a1628882c453519354529452624445e9922229685795215e6085e96e1252bc9e9191828285a93e1524193609b2dca989315a5046a89136426c8717605d84e9b2828ad2628886caa6344614b51621a65844893115a54d1925e14a274c2ade51c4c53d12545c282464bd4842a64e899a4a2c4c90a3a324452d0b514a3252929c27a66c6992d0ad244a718216a438d531c2dcb789eb5e59ccb9871294149289d0ee3543593328e24c5d8b798e4bca78c908293d5345292d1195449994709e9a64d869a4a09f53452a5245c2747f0a51ec9794e13e2d98a14e4cc29d47162274a08a3a2e4f4464b50b14b42d464a222222f8870a927c21c4f8d616c2c48c9aa304dd)
(k 8 37 0x274879792de4d48292d22e34c2aa57a7a5444ccd7a6217c9f8d114a162608578ee48c628409b221c16946c8ba7a27a928b79521621ba8da8a4bc3154f1811ba55cb192f2ead784653d13a1226ea721baa488c866c8d98913ab38a7a0a5555135e4bca09174c41414c56729a9986e91b292535870534929455a4cd8d31bcaa89f106375110b513a24a07b3150528a2ec58a9e2b4978bd3642242bcd351c34d350a394d4645d85716a274a49792de4f4889254b40b14654f22e21453d2516a66cc388d93e0834949d0fe4bc5e8dd26a52834d3101ed195bd4d4a402698a828950f24cca38bb3322a4688a153c5b87b10e25a59cb78a958452869a8a20a64827d3d46c2d24f96a20a5e99b2ee2c4a093909113e36410527d4f11a214648bb1462a44189b3149c88d96a29e5e8874644f5351054a49794948c4649e95102346c4951709b4444bc5f1332446c92918e20c9192e53921)))))
(br 152
(br 110
(br 136
(k 4 11 0x9289513713a5ecb689717e32c5dd430f245d2d)
(br 139
(k 5 23 0x54a5a494ad8464b0a5a22cb396d14a234b495b4dcae8a395e25c2bc9d2864d49e9552364fcab933)
(k 8 31 0x15c4c8812b22ac568b10bd1b52d14a24a9c93528221c019c4b4943095314a07c4693947c4dd0f1225f87f28e08f94e49439b6e73c4d87f08f24a07c4a981136588a508ea781f4a717eb593f23621ca912512547c8b09294e648a092d32e2344d9651535749d93f27226e53c979535446491b2864e8a08bf25c6942a5592a65ecd18531921943b93b28626d330a09511255cc4a8ad32e1dc4892d05faeea9843b5e4d4cd8ab47ca593b27e2d65154721e2ee25d332bc3144586726e21c4b947304ab8a79191691a52ae5351f1475144386726e504314931534ec17e53a6623e45952153544998771463249d12e4fc1891322742fd330b628c4994f0fe25d512764fc438652a464a4a2323245fa72126544b59392964ec9f8cb28e22c57855c9f0d6254a593b27e19ca3853314a18971366085f8af2d224d0f4141968c8b125a4d53d)))
(br 87
(br 130
(k 8 28 0x13a99ace234569af10e68cb098b2e658c9d99702eca927a524bf15a2349a8998fe34ca08c112a9f8a0a8e266a788a96e24a5e8932322a22b44c94509d4b451c950872946985696e13a2a44f97617d1c4a997a0ce648549221928a851cad11a53c7709fa8222cc10c910e5ec339261a3594a0859ca91822f44a8ad2da65c8c88913669ccd8ab06ea98b74cd1f04cc659151a6878ab0de4e89297e17c3b929192304c70928d30bf17a2ec3199b1a62b551071294aa93a0f64d96911f454cb96d26a46417a13a19a3e34c454bf24a4086988d23c5052927225ca59112864eca7)
(br 138
(br 86
(k 7 33 0x408c90869789111252c34c6114b1f4458990a75fcd8864b46296ca8c1292254ad9330a72ec5494711e2669f85ccc91763044f94b27eb58b709d22e17d1f06f2665745fa3215545ca5a2219247d2d0468c92fd0f0a722e2dc9b)
(k 8 27 0x59c8782ba5e09d2c47f28e052ab262c9e87743c96a2e296a184e92a11f2c51909712145ca99a613a2fa294b12dc196298b10c21bc4586d27a2648911724c17e2447710e25ca385891e5d8244bf0ca17e65a5213a25e21e5f94b2e61ecb48652e22ba69889232588510d22042fd2931c1524e85f4bf2da5ac9689927a34cae9491264ed0f0be21e3b8bb4444bca391f2d21443c85711624c3d88d112464232639622365294e22e9a88f8484892a65a4be93b2964b55128e5ac9988b12f17e52c34d4726625a1dc2393317e5a440a3e1c4a704e96731a5fc889452a6204b489334c96a860469434bc9d25a43c9f91f0be2e2448ab0e265846a6a11229d19143194c90c910f0c945c4515622e37837a221843e87110f2c427e878911261f43f96116257436933276514a99292fc0c25f92e19d3248f94e0cb1528ba8e254b491916e16e4c93526c12e4a85897e4d45592f16b24c3788910f45cc1))
(k 8 30 0x8b9211531411214b4a694f22e928c909b304698908ab2fc3b8871212b434c4aac28f84c93329a50464943162a391b0a38448b393a8f94f2f42ce5f96217abd8c91a6192569435145045ac9c94929e564cd94d4b4438950de4645288f28e2ec464d322e1524cd6727650ca702b4a751c9298e2429788799614b1730b14bd0f34a17ab49390b74b4aa94f11b45d2507d4646089095a5f5510b285f96d495332aa29c659174443328884452d0a509b1949d1762c4b386128a3043051f27e5e8a29224bc65a7a17a0a9a4222caea325d4a094f2a230469a3e32c4a8c727e44448a6a19250d29)))
(br 82
(br 135
(k 8 27 0x14629a27e54939145544979330bf18a2c464a521264ba4a4844882349d2d25449c93312e2c465a7a12f16e928bd28e25cbb06592f494a68adaee1ec588bb10e13a4f85b9a61569088fb4a5a4a788d36403b96e6c8a309d27c4b8eb9962fc5d8aa846a9a548a6b12324b48b994b126978a689995258ca89552d232468a8a2a29ca4a244909472769b8488d92b40b7514911762344f88712e45c908949b25649da3217e2f4c105fd171361522ec4b1469f89f11732e5746c97b19259c6092917697897b162529d84791617655860a96136a389484e9962a49e88d4cc5cd6b23e8a86093726628c5d89711f2dc5487d13212e3d89b93e1562752511f252b584fad22469c8c496b45505)
(br 139
(k 8 34 0x2fc654c50692a25a523062aca1944495b25247c4393f0b62a46884b9962dc1b8bf4dc3d84e96218a4dcad9510b12fc8d0538d35fc25c8d0919b2b48771b418aa88972b65a49caaa9295726624434c344d94843653d11f123314a30ab1a65682fd2916260853ca712e6480d61fca197e549351561a4b389328e4cc8f8772d23245388d95a17e948b12b632c4884bd570b651ca191f27e2445593318a2c4c11b21ec51a2a0a93144dc4dc51cb72ca4cca898a21cd91625dd19)
(br 143
(br 100
(k 6 19 0x448bf1e4a788a922234568bd0914140c529e6994e4e853a5251c5f4488bf2522747f08b1dc3293f10e20a608a3)
(k 8 32 0x119364948a68aea6e55c9f0ee1c42d89d0ca232468929351021c49b95662812a524c29712365394f2326c96b27e4ccab9471265a49c88d0b595734a1c4a74d4790a72c41e49197a2ee90892a2a1472ee49494862a6e48ca713a16c3284b2ec464a304894e275051521524382ba8c8d13144e93f1a60e60831ccd30d11529197308321c4dc9faee26d2511917a9e86993545445462ca94145456b2dc0a996eae84f2ee51d192d61a28284d9a648c4393323653cc10a280e63389f4dc0dcd329e414a90b75741cc4f1451fd2515b20a8a84f91546451497a720d33143c92f1625949c95d22a4888a9252ca16e698c54fc2da62a7a2a68d84c83fa4a9a86988729e5684bc9294926a4fca68ad06e27c9b8b70e6698772d621d290929372ae4ccae94527ab294d15a90829a68a0a4848d8ad08a4d44a49b8fa608494452f4bf))
(k 8 38 0x1821dc16318a5f469a0a2b4b393d2ba5955323613f5dd3b192564495351a25344f52913330425c25d252965349e9352ee314299374bc25e5d93d1323b88dad6236a78314979332f620cb999734e6648d89b1565f4a787f10e5fc3b84dd512ec94a4a244569051824d49ea4616234c54ca59371a23153f15a5acb72fc1f454827c911521e5054644bc1672b24e5152469788d29a6293327a25c5888b1152446888a95a22a9a8a2a322668288f29c0104bb4dcbf2365149aaca574bb9192465ac6893d29a325210bfa4a63c8c93f3644cc3643496e0dc2f8c127e24c5d87f0f653c8d92f2f41332a68297e22a9792129e5ad5712151c274a3))))
(br 77
(br 135
(k 8 26 0x7f18b2aca78549a21bca08d3116264ae933032d331a2549490bea28770c528a4f88292a152514ad05e8cb51cae83da2e11c3b85e92e344cb94910e2344f8ad0be47828a21d5b32e1ac4992f0f653c3f85fa2e34c4a95222c2c4972663243b89f4942aca091f2dc13a2dc4a85f2325e84688f20a17cc515a11e3f88722a3246094613a2a22ac4b97a2542acad364126314a7a0a2b4998479461064e88292a3246589709f0c54b4a92421963042f96d13e2dc6989912a314978a323e414aea2a159454d958428c688930f645c3f8ab10e59c5f8c905b98a1168298223c9783689510e2ac609a622a6586c92527d29)
(br 139
(k 7 21 0x1fc244c518255c9aa2a5a48c941069a2a9489692a484314c91432b43b827869881156628588ab0ea1f46883e99217c4a9410f63f8cb12e5385f8b12664442c25f88d4b49e97a15a24a5490e29e47c444c526a4548c8870e63049f9460ab47c8c83497e2b43a96e17e2748f)
(k 8 32 0x4948aa7e0bd2a61fcaba7e344a695d2822649eaaa4b49484f13e27e6988d1332dc34ca72425f94f1b228c4a8ad23251c9184e8828419462649a8c9314909150c907b274a093517a4fc3295a146588a68e60c929ca889d4a4494d909c8d91221c4d31624843989d27e2f4ab0a09566583b91530422a6490e1a213a4cd052724d4ae92528a1825e8968c14fc4a43703197a4a4d911927c494b12420d9465150732b4b70c90bd1b24848a887196325251a23a832c588d11a6538ab0ce2f4a916723c55c18c9494e0fa6584e9674545b88aa92182454831321524a4969191321d49a8e232490899899ace5e8608a293a5749694914e2c46487f26a5f494a821532a453a4a0828ce4e90e5fa3e13316e2c46c8ad24251c5e93a48c97)))
(br 130
(br 79
(k 5 14 0x4dc5491f0c729cc50f22ae9f8639462b6888609574f4315391561564a945)
(k 8 27 0x5f040a3e2754f06f63c4485b0ad11a2a4ab11f5fca593b0638ad1122ed470b0a8e628a92fe9188327e2460c513aa9a663442f93b18e5f93911f106608970518c5344b09471822ec4e8c72dc47d292862a24d4be8c099f28628d6d13323c3e8234b734422d4529618ab186892a3242dc315512864ec9d054cad5444a84991a58ca911f14e2dd290d11892fcb0a5a0bf1763053326a9f8a7a729b828c2dca91162244dcbb2ae325332d24a51109d25a2dc2fcc12fe17c47d670bf53c53d470c120c47c8f1a60c52fca92c652c9d89707f464a2943272b5823247a9e3d88f8439465a49c9450a231ca78ad12e56c6487f1561825f84a9a62ca3148f0891265489b8bf15621c548c10c634c4b8b72ec47c7b0bf18e21c9c9450f63044489513a22c4a4b720d0f0c917e59cab89d29658c9d8970c54fc2fcc13461822ecb718e50d15))
(br 144
(k 2 3 0x11a8a8c9)
(br 104
(k 5 23 0x69a5a1acbf87910623c9f864a8a2528786997e4bc9c88d05f11a6c8a93144e8c111221c3d897)
(br 98
(k 8 24 0x16c52c28c6591527a51d0f23621e8b9334a49684bd4b23e23e9694722e595591634d45f53710f5a4a785642da3e31c4a53b28e1294f4b0a2e29ea288791758c2ca5893b22e1bc5d8a79172524ca6e272b888f8a287d1529b9171829aa3225e454878570f628c1a44dc87a8a154d2971135454518574644989513a1b42292d1e44bc30647c8baba304b593b16b53c3084195228c458638bf29c9e9624cc9aa9a054a5a2dc4a4992fc3c845cbf4d47514f26a4f44a51725e43c4e92d48c23c46c17d2d2fc5b8cb04329c1ec6390629e9a887a52047a1e378a728c20cd913f13e29cb5a2a22e69a2218e119454659825449b85191124651c6587f17e6146d445d1131c4c829ac28b10a648c45012b28b2a364fc8a9494b40ad31d190ce2644591513e20c608b721e4fc9791f3642dc6c9152746991a17707f53cb39632ae4ec9a89ba8e48c4b51729c3d8399322344e92f22225e8a90f27e32cc9)
(k 7 20 0x12e53412e5d89d27e1145b883444a88889a650c4984cc652fc5951f2920d3152889022cac284a9821624689a8bb12e59c4488d296133304978a92fc2fc8f05ba3e3251905895a2350f0770a94646c8c10c72345f8c932d15)))))))))
(br 87
(br 162
(br 143
(br 187
(k 8 26 0x17c9b24a0b5264828471626584c92109b414b092d116454589562726044547914a4fc9795f1164cccd92529250cc910528e6a86355b53c2d46a8659561968282d49b0c62944e94f2864645892d2f49509d1aa242528ee1563241dd0f2ec51c5d8a929221e5b95a1961123f90e0ee2acdd14e09697a0794945892f2823545393f26c528ad32422a294c917a5585389524a57ca18871aa5a8a915b2dc26d0512d16a4bcdd5cc1dc504434b11025445d94e25e4c83da5a16a5b93f05ba7e829a60fa1511f48296d3561125490e34c2749b0be90e3281f05290eb482a5532b454d491154bc6e84489693a0c25e8b51ba1ba528a691514a8280d85754ca70a090e09a568962be16d57cbd943122524539691fc8286d282224a98a0a3234c968dd1dcbf)
(br 179
(k 8 26 0xa927e51cad8c913a5846a95929a1052a5510d513a92826cd52c44945489314e46cb489517697856a7a2da4953905893624a5394727a4e4b097a28e57cb50ab2e64e45895f27a5b85f827479324568538b72c45d899a0a8684942d5692248297d2ca3557b10f28e264bc88716e414a509b2a2324488a52f643d290b11814542c48916e10c4c85f2c22942748daa22b4454a686a9924088a89d16a9e86a93956c56d470d5173295290bb28e454478b51ec4f45385b94a4889ea0a24a56d3f34c56caf9392da51c488ad1aa6e821d4129a2246c4b1192214374912a6564828a9a2a0d521d3d1395844cd510d54a519)
(k 8 25 0x5845284888122a648529155c49281ed0514a3255110527462449553484584cd9214b425e48935374294504b512510217c8297a14aae85da2a20a5348c92113e2d4ad05734cb705b869a5e54c4585725a22a828471aa27c378dd21e57c3d93f05ed39410dc26c169414969191a64a4a70dd294545250dd4cc3251515643cafb4e0be9f8d519c4143788a88a374948a513e1ec6a93f21e2ac8706485ba0a4a4ad25a4946a8dd29a3b8324455253363545e89d27a4b4869192524cc9f90f69caf8ab2c4464575852d24fc9685d87b50457ca6ab603eab65fc5f32453c1264d88911cb989d1622b41984d0a621cb507737411c5ecab1652dc2b8d190e54c1b99616a1f43555f089504829151194a45285ba7a25aa983ca7e33e6ad6d03c9aa4548296d2a4a8a1e1410f63c8b509d1ba53cc929c54c8a8249622a4484d51125448284d0a72745687711e29a4844e8911922c48294127e1ec528772ec454b734d47)))
(br 91
(k 5 22 0x4fc998b132ca0953276196bb9a328e62cb98c743c6985317610f32c470be1dcb3943)
(br 99
(k 7 23 0x29aa19351624ccaf94b2824b43b8ab115115494a5892a66192aa941143544968aaa52099554432fca3818c549411622f49292d22228ca75a429ca392a05a9354bca71ec5344bcaaa2a658b991b46446d4f29256c1894cca993b2824849696515a5493d2a213aad8498b115a8c98b2e62662a49e90553cc188ca8e1192fc5689d27a5243da5224a3ba1e21e53c5f)
(br 135
(k 8 25 0x22a2ec45494a661369795f15a52ca78909292a22a45da8e094876ad8fe05a90d242a394117a4cc6a92512d2ed5b10d22a5f85f94a8c82c4bd2542a54914737429e4a5471762f98b0d51192fc771335fc29e5f97f69c5049095130653c8890527e4b4948a514f2245494924a0a928e4ea666582253d24a544bf826d670b6a2a4b4c48772753311924a949831760e6499493164b8ad93b2fe52c2549ca2a4849788c91515a998b584a8feb685f88c96a4bc828dd15a2f50d04b5511022b6c493928292892a5e48425d4b27651c9d1115545344654753c1524e88921c2a44547f524034a32998b12fc978a916951c930a92824344b9760b132c56ca593f25eb38d50be58c90893176af8a793927e4bc4554734d77)
(k 8 28 0xbca2a1334548d92e52c4cd3b2de24cbf25a29c3f8d32724d4908a8853a5a86809d2fc9715329c2426995a25429c5a5432d42ec8f0b158450c4d87f2c26a8a19968a8484548b51968a8d355464d352824b4454534af94125a3745ea4aa8892a920b14551b4bc0a5325150a1a2aaf8a19aa52c9a8cb20a4448d9830a197e14a6592d2aa59ca894120a445331a63b81621a65d8ad2aa979b71964451517a46c2c50d2964b48287f2423753d05a9490b1494a8a5e414969412224d490a520b2a2ab3ab612228646d5146425e8691951c1a649496a5ea7834c4a54319654ca090d232b388893d26a999a331622aad94f12a24c3b9470bf29c87)))))
(br 157
(k 8 33 0x19223663890825a5a54318e2d2588a9454509411154cc8d961292544a78b4a7a97890ab622a8c89797a24aa590535e538871870de544999ba28634ca78ee10d11e698a132e5dc5294f0be62c8291934621ca395f2ec1bcc10890ad8ae69cbe8510da224cb91120a3243244727a5249095313a1629486726c5298b1ba5fc97a1e4fc12110f4550d282444298764e4828bfa7a14e8d8bb32e086afe979211ba4e482b1621e9686ed7f17665d2526a25e4d8670c124a434b09af11515c3b8c72ee52ca7941222415670d326a948a790e2ee31ca7ab6111274b493516a2448d90f2fe1fc58a7e1410712d416a294d527a5342586a9622f55b15b62c2f8771ba8784a50f14c378998fe18e338499764944d96f13d29cb395f4641694546a99717a2c45a8c10165dc6ea5e5040c725297a5a5ac9c8b1282434528d55444bd3d0a6a2ab395b10e41459d1922218e5dd5f29ea197e1822c4b7)
(br 148
(k 1 0 0x0)
(br 138
(k 1 0 0x0)
(br 144
(k 1 0 0x0)
(br 93
(k 7 26 0x14d2ee27e29487152144152698f610e275470b128423c4706a8ee21c5593f25410d13a3b94a4481dcd517c1dc4a98225a4346989d1324fc4fc472b42a43549d15c544a3a3624a46c96a5e11e5ea9e41417ea7a2217eb1824a648911428f8bf15a27469834d392943245eaa258c295591524148894e19c4b8b7)
(br 167
(br 143
(br 130
(k 6 20 0x294a6896b0e574408ab11e65c658448fe11225a46ca75dc1b4d512d51c54c6a89308921ca913314aa88448ee1874b4649712c20ee8791b266224a893a14e294bd09b169224225333041fc4495130e324608ad12a5253f)
(br 134
(k 7 18 0x5244d88796a21c5394313d464ad9250c14d4304c08771423544d9350371e417c95079214478af8d51565ec5e95910a50ca39352944fa720c15055105a88508e50cba9252e62546a87b26a9c95134c2d44e52512a34c56ca72a24f49d09b30e1b4589970ee2fc4e8d511e34d2d)
(k 8 36 0x1774fd6d2748795f2b2524d09652babe853aa65a445cab3325445888bb1646d2525e2b40b54643c8c6abe2a4a18a717a1f52d2da4cc9c89112529445d3f15aa688b94165c4e45394125a244b08ad16124ccb93f2a69a86a86a88f1525a4588ab14a928bd61c238648bd16a2546593f0bf17d45c9d16254c1ec5a94e46c558ae1aa2c2a695314a46ca8a8e05aa2e46c648a709515c7f07f32c2d49310a2445f11729a5bc29d532c251c5691226a2f44e4893042a213a528a745ca49a708957c9f90f11732ca392d16f3053d15f15234c5190f26654ca08a096f2c24cc979122b4a3897939534488c159c0bf57c5094326a28d2509d5348d9332d22b4448c112225477)))
(k 8 31 0x16220435422ebe8d52d623ccc98b22234c354a0aa2928c92c24cc9c9530bd14e5fab655456d0d13d50c24a4b50f2ce26cae8d3282464a18a7272a685aa6a12d1aa5acb78791222acb09410ee254569550d52aa3693521a23d192665444ea8e04490d24a9e93329c5f09ca2e2a51b08691b2a251c96ad2978a4897836a2e2153d12222e8c8a9058a2e4655117a22ea3897a6a5285e94d27a09b4344b52f2c42f8ad26a32c439821510c14b50f4142a22a246cb1192224ad9872ce4148894d2a69293308e4d53f))
(br 143
(k 8 28 0xad091294bf1422f4a383886d2c41b4d50a0a8e5cc7f0ee24a10a3552d3244b4538a11621dcb986f1773245593a11e4b453946272608929671194e4968ab28e57cb515d30e67cafa6613a4cc2fd511421429688512a0fe6a893189224b98bd0468ee6086085e94e9a8658a394e5aa1a05f93a0dc3c85129a294a489326646cae8d50ee2f5252324f43f9471514d4508a319224460a0a1560c94b55f0de16a4e8931121255744594715a1fc50a8617e284a72b64cd17)
(k 8 25 0xb5048a329c9331521334448ba5a2226492f09d0b5444b492f0a890530269cc38a727412e4e935445330b5504274a114323245d2d09714e648509521fd25096a3232499a8e1510a74b4a396d2b229497871122a195b27223c878d53165cc438772ce32c8ca1a25e24a9986d1aa5243f8659434b45389517a1365a8a18cb13623ca08774644bd1b09fa864cc245392368b84650f2b65fc4654313a4fc9991b51c5444d93317e5496223245cb393f29246c9a92f10526cc1)))))))))
(br 99
(k 1 0 0x0)
(br 82
(br 139
(k 4 9 0x29c4b8ba91b2fc5e89d19252462933)
(br 162
(br 135
(br 105
(k 7 29 0x344b704e50d0e65249192f252589151373144485b8b51fc5d83c8521324997e09d2dc2f0835fc2dc6891e23e4a83993725e4a49e95f2e612cada4a11f1261bace0370b5535370fe2f8a683e8ce23c6b2d617e4949097721a4148a8b7246344a98951921ec8713724aa782c4bf06759c4a88129e27c9b06713625547)
(k 8 26 0xce588ab15a2f4a387f10e2dc648495992fc1b55d0bf2ecba8589752142c56309ba4a1168fa4224a32d6b13f16221d4f0bd1760f226c338a90623e95713351c2986289f22c4dd210bd2422b4a39052d65baa21160a25f8cb25c2141f4a93440a99529092f266564588d10ee4f462868aa29292921a156518c91ba4149d0bf1462ec2ecab21a3244f8dd0dd1e4b186293a25c910408bb0a9144bf1562a217e5d87b11e8c88b054a424e95f19618a688648ad1a2374418cb11e4888f9461263b8a78871923449b2642fc25256cbf07f454135330fa14c3449b0bf464b712629a9b89f8911161ec519730d61fc9f0a4a2a54812cbf2a617e6a87b192438688be2ec275470971765c4658890a221c22c9159c2ed4f0b70439162fd190be2a51f1670be4cc5d89f29e55c26d1f57cb5))
(br 143
(br 91
(k 7 27 0x34c4f9770d302c4b534c56877196364732f216aba89d0d312c2d49912554432d3310d29c434d115d16a8285a8d917c2d05885a2fca993633e24ad9a422ee348ae88c9292641cc9f26613e9285e9a21a64e8a915913e5a8a896f2664fcafaa62a64dcb490512c20ca88399a658afe1534345a88a8b51464cd351361524e97517a544688c559434c2f862c8b2446892a24646487)
(br 83
(k 8 22 0x2ee26aa9a423742150524653c18d690620bb4f46e9220a7a6a3745a9761a8464a7aa22a29b88350c4646e90211665894962129464ba8853442eaa698a2424d89b8dd2742323491520a4d4a687924227a9b8331231ec24a97ad221c4f843aa62c41365e9066c85446299119225e948b4a4a2c4352321628a82795112553c4a83f0ab19ca69572ce10c2f97754c5dc5dc9b48426cb290531655c9ba7a1290d4928c92426ac2f96726e5dc8c9156cc4bc8a90d24a69c3183326e2ecc589f137136bb891162bf9a61192ec9190d20a1ec648a793a344418b113637477)
(k 8 24 0x32c628ad0ad122374648bd16a32d5d08726c48d4f1324cc6881f0962ac5740aa1fc4d8ae9a616b2a4fca79511922ee48c9b90e1a6196a995b34416a0ce4891565465551236274be9352522a49faca0b14dc689335a44dc698c53265446495b13654c3fb5616a21c69a4a5f822d691ba2444e92126a4348291e5fc27e82827d2327e9b9252524848a89b13a2326c97f29e9e8af8419a667c5a85fa6e14d1065f85fa7a8c93927e55c2ec43a1a0ce34c9b0d341434d291b217d6710551c2c43149f16a23c998d11365184289f1b224c368730bb1e4648a793a2444789b13222c6886e8ab28c77)))
(br 151
(k 7 26 0x2d499abebb8d114e324aa93927a2f46e94f29224a0dc5396f0ce9195702c4b5454998671925950d15146c54499a6a242375370bb24a524689351224dcc51434a429ca595507f5cc909232ae24a9b853aee3440a28a9372ae4850d07f53cd32fc6c947)
(k 8 30 0x5d97f48cc595b2a65644894b2862e69488aa0a2466893926a246ab94f1394643b816a5b95b0b127c6c86c9523143489515a2f4649650f63549aa462442c46c9811a253cb295d27a2145685f9223246a85f96a16e5e8589ba1768283c85a8792fd3326a8ca6e2b24d4918b71b217e6996713d594688b116a55c3d953252454a70b289b94e2c448d2516a5f8d13266143f9571511769f862a523648a97746c16a274689334dc3b83125dca69a6919332fc6593911e26c3f84fa6a232af86e89f49427a5a8d205953d48c8295f29a52c3b9392fc9999f1162749287f11e26ca196753c5455713d46c3d9531464550d13d26a232478a71a626c9f9152524154702ed0d12651c548d92e2324928dd4dc3742fc69aca1fc4f8d214e9a99330a17ebb8bba860dd2b65449288b15a5d8a91a251ca19aa26c26e5f9961eca994d22a4a521))))
(br 144
(k 7 33 0x1ba0d24d45e87715b2ecd79a10662345185d98216a4f8649aa1aa235691523742a48f15b26a6ca6e12956c9b0b18dd32e52cc394929a1fc4da769285f92950c1b29b89b2aa46ca595727248cadaee0dd13e43d3b0d923c3f97f0bf1dc3654329aaf93315b4544b820d3711e5dc8a8d526650c4b95351c3d834d3b26e3049488f15255caa9351b251c4ba5e5cc6591f)
(br 159
(k 5 22 0x2525f9232de2f48d8879aa22aa68dd0bf2a65fc3487b41446d352b25cc9e95725e51ca18ad92e4dc6591f)
(br 156
(k 7 31 0xbd2761fcab8d317e3649a94716a1ba144868d921c2c49709da325388694228e2765f89f12e4349ba3629e4092f18216a29cb3a2a2665b8a19370ee26c4789f0fe2ac5b8bd192544548c12aa2ec459571b2314a693525e4348aac621e6890524621e94959)
(k 8 31 0x2322fc50ca693319ca48870fe55c4b8852da1dca395d544539552364f44953511f112144ab87f21e21caa94d28e2449a87917a4bc9991b2d41ec48a0a1692d50d03e9624e8548c52042f4a11251251a2354a493510e32423505252214498bb06ca322c4698c91aa488a30b72d42dd0d12355c4355d0d613a3b8ae98216aa789490509ab2a304b51291513050d1052a42ec9e92913a1b5252ba5fa6e10d26a1f4499a14dc6097b0b497e414b524a28c3f8d925251d1b1364cc8a89e91b11e2a44d94b2ee50c57d0d2ae524a88bfa523044a53712553c6ca5e086a524f53729a364a387f11e26c8a8672ba08a90e5dc4e8c52fc3553713d22aae8bd1ba1514dd0d09f4142dc95192252274274bf5fc0a25b8bf112ab84f4b49152dd470c10c12fc9b89f19d5b1371dc3756b06ca6e5dc2fcc11aa2a4aa8dd0fe51d4f032eb7ab65dcc39692dca395729e3543ba461294dd2f43d3b))))))
(br 91
(k 7 23 0x1112464144688f1022444e8bd0ce0a9946628ad13a17a54c710cb8bd18a1f45f88f56c8c8ae4342241c41e5491cc09ebf8de21c4f4830790ac4fc37099a7a5192d0bd2fe8c9470a365c8696a07911c670c513a4aa1e0948ce13c1b949304588c50bc2525aace22c53943)
(br 151
(k 7 24 0x47c60965434b189d12e05aa6a8f8ad13a2c43ba5a0f24d8c511e2345044e9332a44dd5112d55417e9b87f0ee32cab96f27251cb6a1e4f49f91b04d91529cb488f1820a7454ab939122584a494125253d670ee4fc8d93721e9d8a1a423645d917)
(br 93
(k 1 0 0x0)
(br 83
(k 8 38 0x1f42c4bd04c8812365249998a1243f88b15a23447c5188d0fe4d49991b2f447ccb2d20da8fa5888f91a26a6285111f2049d826cc54148da4a284a911917c4655d0a34e406b2a46d0f21d44a8ab28e2843f88b21c4b4c90d2146040992264469461469695b17e14c4386288650c9c8628ea18a9a8a6a7a8c8cb1161fc508ab15a4cc9100dd2523226ca396311223c8d952314aa8790ce22c17c348612f45090a1464cc9713527a11b2ca4899131441967112888628bd1194e5170468992fc64882846922628692740434b56508a2c42e8552d22caae9452761e4a685e8b118a504a697513a4e44389b08898a8d9172da4d53d0cb17a2c4458ea28a244a69411963149aa3e12d4649c9251164ec4389b282c386289b28c2f45193551c153444bd1224b89e8ad153584a788897e504a29392f65b45495523e9996a0b1a322229a845936204a89652f4488991921324284d97e27446a1a6e9292464546c8d3)
(br 67
(k 7 33 0x8d054b020fa18d0523223ccba821443896f06e13aab8751225f88521a2846588b0cb1fc2825f926152518c909506e5744f87d0a91e48b8b525a60a3e16a88834c3f9692423445093335e5dd252f64d4a896f15a3048691934662cab94f27a2444994328e4dc51a761822523749e94f27e494d39172fc518d515a324b98ab2ce4dc8f89143c6c897)
(br 167
(k 8 28 0x12230462a2e14645c7727a4cc5dc9d0ab59cb798704e4ab47c8d911136ab88b9924ec91845c9b4fc0571ba2c4869411aa47a8e1363b96724a514ab8c115647d0f0370a32a44888913a11e5f87b0ee14cad8969823242388b22e9b823c8f9525bcb395728e1fc8893d0ee6583e85f87b0628b12fc9315a8b90521a50c2996723617eab9230bf4cc4dd4528e47c55845c9f92323647cc52661bcb393717c55ccb11628c3596a03e88d102444b998a23c5585327a24cbf2de3049f8cb02317ca185fa3e1fc4d84d44d9823543f9451963b93e28e698d9)
(br 59
(k 6 29 0x4b415a2845192d47c629193048d93d1362643f92909951c47cd524622c648588a325c18a9b8c143c47d4511f45c688d3196454a18d9)
(br 79
(k 7 30 0x2ae13747c4690d1225f89515a35455cb5146444699211574f44188f91e08c905374308912a4ae93d2720ce9691111634c4e8a3182628478be1ec6c92922a46c9195f05a98a1ac3788b0fa4e42b654aa262c51830462a764d91f296232b985f0a923d0f0a89624b82ba7e24a2c44d92d0fe52c8c93f2224f4cb)
(br 81
(k 6 32 0x8f864d1f0de48c3d8752422248a89d1263e8479aa23247c8a9211422ac5f11f20c458d90d2244b59411325dcab8b51920ab0faa38731fc6885eab611c60917)
(k 8 30 0x2448f07f122659412ce8c89d29208d32c4dcb122e11e558414944fcb512d09b27e5aa8611f0c25846a87f2a43589b22c45d33032e4b5174fc9b23e5046a91b35e9e84ccb524a2c43798712258ca888b0c5274c594b2365fcb3854a3e0dc9b92622e47d5715a13656c3886d0f22143e8910d616ca689d26e4b8c908cace9d83144ba8632c8d963252454ad96726e1bc5f18224a02f93b0e643c28a66224489265a91f08f27a58817d1720a274c511716222ea591b2a65bc9d90f28a41846cb154423e274b51222045888d2b423688aae16245cab1171562c45a91b2ae4cc868570c62a44e89992e608468731414dc9d94b2724d4bb92d21e2644895d12e0a912e82a662ce8d826aae4348893d19c266a184ccb125cb7957099a2e55c33a7a0dc8f9361829492305745424a33a7e09d2d47f2fc2c4d902d55b43cd3)))))))))))))))))),
(br 104
(k 1 0 0x0)
(br 134
(k 1 0 0x0)
(br 77
(k 1 0 0x0)
(br 97
(k 1 0 0x0)
(br 153
(k 1 0 0x0)
(br 145
(k 1 0 0x0)
(br 94
(k 1 0 0x0)
(br 113
(br 108
(br 132
(k 8 23 0x3143eaae29c9f0b18fa5b9271969f8c109f24e2749d94928653c608992d449cbb0c55c46489489293e544b392716a2ec909412926a85a8e618220a5544f8fa23c4fd4f196444a487347441449cd52444fcab95f33e52ca492913f44c46862a7a284314469920fab882d69faee1cd1d15953c57d2704a8a1415410b5122475671272ee5da3e03ea3e25292a7e29c5d8c907d4749d9351561cd1509513a304a293b26a2926a96314e23eb88939924c48710524a32cc7)
(br 138
(k 8 24 0x8d13d474559610c12541f5410b72241f5250828fa254991375246a847d2f06704a4831bc3196e2ac244a0916282ca8c71911c431c9913f4945044c83ea4a5489ea6a4751307d5e42dc3199508e584909412224e45594d292494bc96726a1644bd4329cad092856899306a09352b24141f57d12a5b43f91d1761dc498ab44c4f8aa0658b71524d4ba9392524948e95a41423e5492a8989f1135e416ca72ce56c8594b2864384884aa8250c6292110e445450ab92f14e8995b27e1fc6490527a264bd9252ce5044fd5f29218ea194b26a21d3b)
(br 137
(br 147
(k 7 28 0x8d9421a4559570c219c609593545d88d2d20be95a2851f0de2742c9512b64a48896f2c64a84721c282484b794f1421b42c91121cc905b4dcb28a78a7abe628978c52d423e9c95f2e258c239320833157914e24a21cb091b0ea2645d97d2425bc979712729889e89896130224cd191b25e444b495a5fcb79212521d4ae9712a24dc7d0508b53545da8a07528491)
(k 8 25 0x12511115549422c8d12e5687515759419c8714e2545a84380dcb54dc3b89713229d35088a6eb8897afe0ea21d3905aaae5b4279870fe234ae8770594bc9b93d2a25c5411370eaa2856826a8f95a3044ba4a6489e873132274a095f0ee2844389b9752d256ca29632364eca792f4d42847f16a0732b49288f0fe514978ab2dc21c1ccb726e9c9aa1394bc24aaa9512e24bc9b8c947c588a731c1525688b2ba11c3f88d2ec3145b88d2e2264a893d26e57d3f1290c54e44dc4c89298a50447cd55546486a9768285544395a29c2dcb51622ac4b89d20a8e84681cc9494224c5d84188f23e1c44989d0aa4fcad15f22c4c856a726a9790b691a8e8828ad5441953112a2a491))
(br 142
(k 7 28 0x4c42b49297909f3152f2523e8bbace52425e3ea7646cd193d025cad18a46a9eaa89298e27425e5343287513b4947d31a1a4c297528a2d41f5832ca56c3b897ade262b38a7a7a52425c4791b22d4b0c50de8286289d2d25244587109d4947310e15a314828ae86090e5b892a9216e9f8438d22ba53c7308d32c2a2a79162869c86592204f98a3e89d2ea414459395ac284b547c5553508f95a23527)
(k 8 42 0x53ca10e21f44a8910c6a4a17718d605252a26b4608911421e49493f17659c07d55d252cecd897126a095b2ca24aae8504512224e450897182544948790b26743e89129253cb3a6e26eb89430871394953d2b415713a1acd4a4a31ab099d12662c4b8928fa26aa893f0f215f494be9532d24e4ce98b3624a438991162444909512de594ae95b66cb38a6a8609147c5da7a0d2b895a284a293229c2b605127455634a98bb0f29889bafe00858d6bc9210e6568cba623046349d0f25849ca82574a69912fa67417650d216bc42d4f1795a43a95b055dbf2862dcad9832b4afa6e1344aa4a4a4871424f56308892128615a2824dc9d8cdaf2cb9ad0a760ca68ab1972542684e8a92ba5a43ea3e2ecafa4a4394511b0fa1cca132426e9095f2364448d49c8292f296554628b5)))))
(br 110
(br 136
(k 3 6 0x4e456848a3a55446935)
(k 8 30 0x13906723c4c8338c22044894b2a2272a6811a928a555cc914159c2a2a2a5e2ae59c9b9254f455d351135fc24a89ac61969684953711e8588594e54813219ca94e4b288313e1d46293509f17155d2509ca26bf892943122b18b1a1632471067d3929a548c528a938469aa272aa83c84588fa7a5e42688925a548530de2c42349111f574858a72b4226b48612625145887519223caa95d25a244a884c892a264dd391aa4b8388ad47423e0a947c6d2a229d3909958c4092d06d42c5449cafe1322b5710af42447c5682b25e1dc5390b24e164968750a619c250264674e45b06d354648939224e827c6593726247ca59272a46495d0ea4746a8579228c84b5250db93215c4184e8ee55c40a3e58c4f88f8aa0aa4888f872132548b18c213747ccb2c22aa27298a2624e848286b19968c81d4772ae4bc4e9411374d49388c8c212e489aa2724d44b9274740e422c550cb42c4f96209f4c458881314b5))
(br 106
(br 96
(br 107
(k 8 26 0x212294889190de4a4a6877032916368931221cc4442987115f4949a864d6949c494a502e2043989504a9261f89287319c1b5192bc47c10621843976234a5122444849270e622ca6aae14f26a5449c97b2924f4af2ae50c8591e14b1061aca52724b44a94f2c2554a48990e62ec459272224248c92e27a314a49190a6634b48aba264e44946d1194b485849a3e2445b08d04694a6292d2164e48489112a4e80c25c87118a4f4aa94906d2541dc4793a19c3787316cb488d122444898a6a7e20c16c9c85306e2044192d18c939192dc24421c55d29272154a687511a8f90b06f4b4478af12e22645896a222648c9421261164649909115d22c578732843389e91e13526493aae15e11e3e89925c4f4bb0af1b42852d09aa7a4e8c50812dd21)
(k 8 29 0x5a93925a22c4c89d4944b8898ce2849e8b906291358c5c92d0b92d41f4318ab25aaa88d1429b8898ea26e6482e5572ec2125b92226e2dc39ace0c555c9ea9e142888554b916e3152109baaa4849a9392ce578528912224e4a484711e3149485ca2a2ec64aa212219d0b095172276928c50ea2ec9e94f50c4f49291112211c9693925224a8a8b509116a5c822d3716aa792111526a5784f54f0e611c47aa21225456709ba42a185ca1614a244b74bc0fa3253b28244caa89f89715e5a841a428c84a93509ba4a16aab89d1420fa9085da2a1769a84894a46838a8611a555090b91541768998a2129c8a7a1614a244508a493d1429c8aa9721425a96e14a42c3689d3248ca3e2ce092aae528ab3242be5d95d5042ad6d2c228406e9ea722722523e91113d27484922122494b90ae9631022ec9c8b90b242c848972452d12d15f0fa1cd251b42ec8498a172272a696a46527))
(br 93
(k 8 31 0x4f423eaf9532fe5a49493d27246cad94f2f223c25eafaae898a7aa24b430e8fa861432263bac62264d4571134fc2545dc9f972a2850d2511e554a492d15a4f44c86726a9d84395e16a23ea7897a86b385792e31412c4392111f1fcb188fa9e12147d1b0ae19c4a4c526a44cad93b42451443a3211a28623e23e485252922d49f8530de2d89721246c88945504b39a714321260c9e86f4b4495190568b91561dc4692d28a25c37909504671412bc2d2a1afe2869784d49c94f16a424a892d2c254d1f12a2ac4b97f2ce1328c92f57c4648498a0ad4b4629192262bc8b49c0912b5210712748486f09d234b381dc37a265443394312e4852725a242242929491254ec9fa9e25a4842b5274444fc4d44695a3151515f22a5aca894f25a554a5031a860a65285695e20a418568560fc69cb58ce24a0f24c92117202e4883722aab8568af14a534848b94b51f099464d7)
(br 87
(br 140
(k 3 4 0x1ae2944c915)
(br 107
(k 7 17 0x14122a4e4a294f13f1321c4d397f172af911494212af92d27a9395111348449493a1612210908d2448587524d6b07d1722842a88118c2e5bb06b1dc398670911b464d152428f8b388486b5fc3988f2761f88a867306244242bf837a4e4d45293914c12abf92e28417c8b05650537)
(k 8 30 0xb3a6e0da25a46c9487f11159c8f9225dc90843a12aa92508e0ee3189b8e21969f84892e25a4f5270939223382aa8da9e1425049b88fa369393b1414244b91324a2c24446711e2924f412a9393b28a19c849631fc8aace2824ca7211529a2968d87f0824a4a493f11e4e48f90913d1c4912c2a8824c910911721b48d03e92225c9d94f2c2504b50914e424493a4242442d6309113a42490a2605f2355102c86b11e22c3e8572442453f0914147f11b23e49ca6913212389151554940da3884891a42c675c40f242c3711b21c9f84b53d2c21e436a4e242898b508e23c2843590b11e4b89d92759c4dc93a4a04d03690292951252254a4a4e5cccd99730e2babb81f1270d4282488962e49e8afa262348a921151414a5843aaa4bc0ce93a6e8f95a15a1392645c915156a088faa20f288861151242388aaad213a4a84caf222aa488f0b52841647f27a51535)))
(k 8 29 0x1432b43ea4e26e8597917f5842e5670b9554555570b920c2848913a2342844c8ee4641210ee4649fac65fc4686b2762a89127c484938fe2aa23855d3f15c20c5696e2ee4b813c3fa762749f8891324a44b8a10a1244a79272941729b92713a2242450b11920c42cad29a26e82890a9e4557111310b49cb39152861942f9212c24ec49cad4e4284104ad0b757c46894aaa4149091907511c49cb91394ec3596729e15c4b8e617f2e4086294408692c253d370e64bc4648b22642c3fac611c4855516e2241f49d0752642e4ad12e49d2509713e1dcb38914244b45683b8b70b74e41f52711a8989397246429a9c88d20aac80ec5c922b8844852aaa8486348d0c2244b88a51321aca18b92324f850d2753d1f))))
(br 100
(br 98
(k 6 24 0x494d70928815a44b890840ad24dd131112745089ba0a54435c8f85f0d659c9f88325e50c98ad61063495a15a8a86b8c21fcbc8afa121b4a92ba5148e8a5)
(br 96
(br 140
(k 5 20 0x548fa164398cb12a1d44186d2945d8ab2d6284c693f2422443788b)
(br 80
(k 4 9 0x9a87533213c3295728244cad)
(br 176
(k 6 16 0x929372d652c23a44d3b35c4752f15d4fc495392a242ca18275372f22d2ba86d286605352b41d4a1a9204aa0909)
(k 8 33 0x418950a18a92964d435890a16222bc83e98e23424c4d0459ae8f8394944a86f106127102524169ad29a4d43886922692822cd6a4e44c750555043788d06a1944a835d25274a890e15735d1508f88f9aeab84398e48425c4d08b4fc1d4494d71f4b58b484ea824dca894944c1f46d5b449c1a4d760418c494a1831af26b92f28211a26888a760ea549512ba22c5051503ea4a41aaa5681ccd706b25c459622d21a510eb4a4a1b45755522a63450d214745d82a49d42448844d552120068e23e91515242ca188d08d1acaa850d2722a2743b9554b44541f45b0ee5949a84ba164e447c3711a6b810e6b92d1f4938632264544e88d25e0e2188772721ccc709b94b28216c6ba765548f84b8ea23ec8838a924e44e89a2964e449d3b14b2742d90b424234298732aa0ea3e84d05b5f495058ad28e81e4530751f4ad4942b46d12252823a2269295a5e47d2a2554548652120e2274a522a244ab))))
(k 8 33 0x2262344f90518e21ca94943f93b17235c93951272484ae89d23a29c52cb481f4c70b914e3a95525e474a4a5a5d44a95711f0932620a947d1311a52c9793b484389750c74b42386b12125aa190b2f206eae83980fc7d0f21a49f8492620dca90792041c55d0c62344a89335c2421896b2e48ea4a25a0b14b498a6a254899211b4274494a9414494538871421cc9794a0a783c9ae5a43a91d0a914e9390e42d2514a2845588912625d3911315211a6b91d454ad024a44c9c8670ea4549d21c9b95a4bc1ac8d0a11cc2b48320a1dc3f8a7126378658c20a729e0fa48435821d692424fc288711024bc5b1960c41e43f0be07e39a4a22a2482d2b42424b49a9750fa46c8592f27e5049b979222929274c45089c9694148c87f28a45865922196848bb)))
(br 98
(br 107
(br 96
(br 146
(k 8 26 0xe20ad23c1c8971443c83e9521261e86789e1528c823d830fa1cc24cc723413c0fa498010ea0f4458295b4be8278460b4468568d24248c8da0de0e4499550e622c950ee11a13c4999920c25c9fa2a1212b4bb0be9262a46393a26447c2b92727e63c25d7707557c4fc631554e44ec6d0534a48a89b91522647c4e96b0fc4c94a13a1dc2c4832dc2aa3993b093296478a908d25c418610931544f4a693211a5d9092b21263487712a2fa2344993a08111a56aba09355423c8d2b2254750aca2a2d2899772ca27418c8d29e5286382888d57c358ae8b611e5686d17724c909392c422a53c4a8774ec90831a862348f88b1065f44c8af93a49ccf0811392544849d2dc5943994f13756454d7d1e557)
(k 8 23 0x55c4c89d27e2944689ba3e23ca59091612122ba5249fa5223eaa9210b0aba4e4c195f2162dd3714f4ec26e949272be1a4528952b24fcba94926a42d794f41574a53d13a564be8ad2a6574909372762128592750c57c274a4a7a604b29772ce58ca98b6a9653cad88fa864ed6b09da428886389c93b52c9fa3a15d264555391295e4309092224d5131350c0a3e564a193724e45820d1f2924dd4f23a26eae911242a681f42b52123e4fcbe8610deae8952722ec54a2a13222d19))
(k 8 27 0x24a27a0e2a78389210ea2d211e9090229458a4a06522c4b86914222537121184a923247421649c8993f2324dc2191f33a1f48e8a511a928f22aea2854aa2242ae8408de27213a24aab8b48fa2d2288792a26344f54507f5f44842629097f276544ad87107e1a43e93513d27c4789da26ab95a54814a2486f2ba1a49d4148c9320908812a5252a28a88581b48995242c55c992aa1bcb49054948e89311a8484d4a915f50ca482d24593d495372765d44d55127214326e49ca915a9089ba622348e84fa2a26e8ca222122ae4455f13a414a591921649c9b84ec9094526a10c2994926254494892a7250c84aae60ca590b03f49c8c8329574dc990264a9272908792624a4228a18a64743786d2ce57c858afa4e444ad084a4a8a80fa5494311e1bc3b90911a2749915a338485390ce1e48a83f89f49484a3e638b7))
(br 82
(k 8 24 0x938c7232284ae9150a59062764b8b4a4e1dc9c889a3e1064e46d1254741f44c89713a2044686307d1cc2595f31cc108c91d07331c8f9824c4a287f13a2ae5491e0ba1b46104e98e4f83e89727e5aca79390899273044bd554949895a15a2ee2aeaf93247c278370c24743b92f0ae27a3f91913e5d82d8832865e4b595f2ae23ab18592265b84f47115511d15f2aa4bad25ec3b86d23e27e47c3089912a2844ba7250c17d58c8323e26aaa8aba962c98208d5a4939761766384793e8485489f81e906224a787d0ea1dc9915a82892855d130b1aae1191f52504a24aa788d20c159824bc0ca6098e2265b84189622a2c94308a92e9c85b8da11409718e14ad222aaa8638ca1d446879112204558a120a2dc9c95a1529884ea8a077264398c227d37)
(br 132
(k 7 19 0x5d20c47c899712424949d11a6084fc5b9821dca18ab24e8e8284aa86d1cc8f11f19c5544c9272be5484c8b727c236939452ec0d2265571762d44b8b7242285050c112e2241949917c23c9e841855c8ea7e49c3ba4a09e898590834549088ea3e24ea198223a4e90509912123c9f1f430457c9920a46c2f8419626386092713e2ed11)
(br 93
(k 1 0 0x0)
(br 137
(br 62
(k 8 30 0x1f8510c64ec9485724e164639061e49888926a414097a6a444b5982498a924a1e449c890d257cad14f24e47c9797733c3788a8950ce544828890e2564909110c24684b8592d61d4988a90ce2248289d0deb88569621fc0569624587510219c5484711a5ac92982274379651121fcab28a22260422a41911544a29212ba26e4e8274833045886f1262ae5593226a0a947c16841a625e49091126aaa86f1624784bcc747455423c8346426e08d20d1b0c2464c708e15c4dc971374444bd3f11f18e1c4af89d494236638972d49f04096a1648f95d05d2645888d0d208c2994505623a3984b09e1bc3f88915a2741cc9f11e2acb7)
(k 7 29 0x2e8a90305370aa4c44493d24e498458ce5685691a16a4a84b94212e27a9b8ad2624643296224e29833818c499164e4b5895142234339823884b8b5274554470ae5144bc9298e29e24e92a2227e8e84b84b96a65c8e94522a5e49289798e5ac204671622742b93e08325c339051122844f88b1843f833c9712f31c8f0b588b2b46f0b513e27432945063224a891104496a5884e8de0c4348610e21e4b88a10fe24e2243fa722ae16a97ad623cb7))
(k 6 21 0x4a8972d44553f11649c25c55449cb113c4a93b2365b447c5b9773465bd4b2ce12e31d4f1554bc2551530457445aa225e4fc678ab16e2549d0b71fca28182638b74bc8aa4211b2d50512744425c71))))))
(br 92
(br 130
(k 8 31 0x65a1222c908a2ae25842a44a93d2fe9289d1092ec4653f0a9176578234c72444dca7a8613e5a8658e24b431c8f9430ce24409d47d2526a50d1b11f5249e92913531a8a82d29f9522d5131434b450c4b5372d65249e9411214d45796718d31c9d88d25244caa8914c44fc23690a9e858968b523644ca18bb8ce4545588732cad0cb02d5154dc6395a4b42a85693a19630848aba23657889a9e055cad11a2944e92927e60ca09525fd372364f4af890ab244ca79692ba26e4c8614945d9092d6b1865856a868e814f485352da5a44098e4a48e91911a2845294522a4b4264af1226b84948d1451748a9211254b4bf84fa8624ab589faea29c20c711152b427c9d2dc039a9e59c9f8372a42d95a2448e8931061dc2a4a70a913e284a291d1224e8612125842a47f11635ccf)
(br 138
(br 143
(k 8 26 0x14115f15f4dc558932b4be951132242264bb2962aa9f91928615a9a8484c115e64cba8cb28615a928994f438a595412b250cbe89924415a5544886116aa098727c13d6345b8612425f43f95144c4cb2a2b216a36af216a2aa569192862dd5d25a2aab688993a17b4b424a5484694316e2445696530419c3f0569523186098e2bc96a8203a93a609190fe4d43189f1762bc92aba6b846897aba4d4ba93d27e2dd1d050c35d57504638cb2ca5b45a9773048d9250d74fd09)
(br 155
(k 8 23 0xaaa195a2444189f84d563152ce8b4b1a2d4e097d16e42c468ada5a0cea19191f41c4584ad16e50c46aba09e95a25ec69571f4c4856a22b6857855a8618d250af16a2942dc995143045451b116484928990990408c12a4168994ec9f8551f42a4cb09951455d1107d08c1f44f8ad254304a509695112210e54a7627c5585527e22c2194b2c232cb1a8627a57ca28b224a5b85ba16aa82aa6385495505ab462944695710e50cc72b53b13b0ceb183719622c6b14128a444658b725246c31a1697706e1384327eb384381d42889f34e438d69132744695a1824a84685707e1ac3989d19c1b84e88a184242548550c2464469021820a90da43a862341583709e224bf94a09d11a24455c953046388913e41850c21cc73041b9a712215a4588d0ae2244f92624a5785494511a1cc9089126a57421c9d2dcd7)
(k 8 30 0x2aa27e9da4a5f457d4109fabe46cbf97b12254caa9494a4a289918e544b490b0b69292b25f4ae86d2d25143f951122164b089535d4309daae1fc468aba8254cac8af1225448591b28a2654b04fcc1282a1a6a05f54155c9d8af13e5a44d5612a26b8991225553d23a2ba5042ec9d484554a599616e9685693527e4b48dade13b50c96ace1528c829d252d424a9d9352be31c84a2218e13e274b522224458cbb05495555cc109562c5fc554b193d25a57477176a185294e14e0fa11aaa98e2862c854a965685a9511551645e49ea6a49427cb191b57d130b1a5a554bbace15550c50cc70e22c6969692ce4f51d0a90fe2b44749d2dd2f)))
(br 142
(k 7 19 0xa18b50c7274c11ae14a388638874b425e5a9431aeb38438ce46c35d3f11f49c2d46592f24e46c338912545385a4a592d0c7234a184f3044e8a7a4211a5a816aa195126a9094e23e938912b432c58439a4e2864887117619ca894514e8c8508fe24a2da5a4a194a5b8609251ae274a291921233d11)
(br 146
(br 87
(k 7 20 0x1272d452d3113713749caa8d3952908548934b42d44848923422c46a7a4a42344086d11221c388aaa420da4caba5691106735c3084841d51f1414dc1b83a8ce2be13cd72b43692904f31c30877156264c10fe5148484983190e2a46b8b10ee1fc4693a10e26495)
(br 90
(k 7 28 0x935049b96314e0a19269399e0aa8d822c9342c11c8d2be4a44d53b15544c234bb2b48c845893a3e44c9497124233c9d8692a44a8a511f1570469b822cb486149c8c9555049909912c24cc711f0ad0d62745d8c646c4a4a90aa4644685d09331c5288f91911a4c9060a931c15a458ea15a3484594e08e2e8bb11f046398208810e42a52905524c3091927c554a08fe12a2b88f86092d12a42c8faaa464938a70fa2ec770832e20dc3b83a8fe4fccb)
(br 86
(br 96
(k 7 19 0x90a6a50c8704524c858a78909ae44c9d05504709e31c9d0ce23e468d749c19cab08d13a5d88982110617c2383aa8610ebc96b27e204aa8bb252548938aa9261b84991f2540e2228938ea2ae32895121234979131210e29a824abe0ca5545b0d74a4858ab82da222e2908c62a618c3a95f0e64449492f22624257d2711a42c810908c636823893a8619c8995632c8b)
(k 8 31 0x264968a086525a4fc588195212262243a871162638d72742ae46cae87114e4395f0fa204a588e0c6858a512a06d42c9f0c75542ca90ad218e2424f8aa2dc46893853ca993d14f584b893528214f0c61f8e2b48150622ea328b489269465916116968550da18e226ab82aa4208636835a764a41546727c1ae4f86333c21cb702913f4b48893a025204be9112820c41c85127e4a5310871164a83a840a424689d88d224a908d89e89d27e24e6798147c969711694ec4f52f09fa7a24e9092f13a8986ba5224298897a225495d1cc24e8f8952524d4aa8a72764bc2a93f22655893))
(k 8 24 0xbb08708a2544c8550c613a2643192d2322acbb0361065546b8b61192ec6108313c2ca43919106254468ab2dc13c9306b13a1b43b98e06335c16c831560c6639550871b43b8ea2aa6581a83a8fa3998218e3f84ea8a1ae2ed310c727c32c1ac55cd70a617c329192fa5545b88d2121090621942aa7a23424906609311122625049f0891fc21c5d04f8da1fc4487d1c417635c4489f0ba4393a1822545597127e19646d570e22ae638730da1744489f0fe514988ea548b1))))
(br 91
(k 1 1 0xa7)
(br 82
(k 5 20 0x9a81dd5513a15cc10da1848487f15629c4385a9761262b4c71555141f53d15227c6b871)
(br 162
(k 4 14 0x22660c9d8c72beb18a12da1f4948a724e24e5d92d)
(br 132
(k 2 2 0x244c1)
(br 84
(k 6 24 0x27690810e22c1fa9e19c9f96724e29c85a8646c4d43397531264c9f90b58cb585a9550aa26ec688f8ea274679754bc444948a70a7484a0a7a9688d8b5141444ba95125298898a26568468b510227ccb0b5254308ab)
(k 8 25 0x2bc4f88d2aa22c286939552ea23e9788d8a65ac9d83e94f484c10c729c42c9508f8ca4884dc8b32c2bc55127236484bb08d10608d276aa93227c658a711b12147cad84bcc744c1d4cb13758444caa93b2c222418a922265390b08e50cad05551f28252c93132254ba88d2161fc5389f17420c608c2039304be89511629c2c92713a5088f86315a5d8aa8ad0fe504b592f21624e5e41d49147c4dc56a4226e4f8a1976968274498ae8ad264baa6a26a938234ad27c49c9b88942c2424ca861374857109218433c910a713e15c3b9272ed31056a3e484899311221fc4fa525a83053723e2ec31d55464242458609272162ec7514e244710951551162a90b2625c46baa21551f49a85b26231c4a8bb09122d11))))))))))
(br 138
(br 86
(k 8 26 0x9b89e846aba4e424c5ec90a6e4fd2535c8d845849aae4ec4849706e5ec478cf0de31d431561432225549e85f11e20c658fa4b42094908b0fa1ae469534941b82d8de2446050b12533c8d90e2da494378b68e28f8b511f0b092555d412c656c47c2a54115669c2c93b27223d5319e2a25053f1254a44dc92825c57a8233c1f93b21c318aba5216422c4889707e23c9f9aeaf81f55d2362ac9c9494d42be4696a8984d4b6955152494af89344c37a5e0aba7a5e46597f0ea46c31d252863e90b122528638d727e25cad94916a44d1d)
(br 142
(k 4 11 0x23e08727a4aa1235c6395126a654ae913)
(br 146
(k 8 28 0x1750558ca595572364e4be9732964b4398cf0c64dc44c13a9d8610d65f49691f13b18c1b87909e8fa4392935c0ea2fe9d92d2524dcd750c5642a53d31a6043989dac623c3c97723644c8f8920935ec4191a08d35cbb2942952f09d2869f80fa438b65b855d5f29a2648893f25a4a4c693b11a14a63a122265a86b97b0d72750b05dc5b294898c74645549d89926e09735c4dc5b8fa2728f8b60360fa2d8750941f49da7e1ae2481ae5baaea685297613735d2d0732341522dc5b2124e8ab99612e44cb50674bc950b52bc2ae8988d1762bd21)
(k 8 27 0x990aca3e06ba2658d41276aba7a4b4b686f015f29a5549535d574f49d92925a84852a320fa35c5293b2442ae2446792d58c848e214ab888f95711f2740e246d0961c1651326e584978614e45588484a94a5d82a49d22c22caf13d26a6348f87708e2bc7508c94a1bcb69612726386ba4228613f58d192d42945a822c95424578529ae1c4338752e22ec9089d2341ae0d727e848792aa44c4189912e5b93b1764a86b8de22c22caf1561d444c4fd092d42948d0a531d4909e91f31a624bf9772ca1ccba8af27e58c8992f1965c484891236528b51765255d))))
(br 142
(k 8 31 0x1ae31c0fa4b8a12264f44389f9ae31c35ca529215a96a6a16ab391f02b4c725a5dc5586f1428f88b2121348991b2c66346786394a1249093f0da468554494aa9630de2049d98e4b4419132520c7295435b44593d4bc116a181c9132864f49791f4d447d2d2542d491097895242aa8a79432425b4149612ce4bc48a7a116a48c6a3ea8850818c4196a4a91327a21c494d711a484b70b527a4844888d2ce52463896a5e5848985a86b0a28f93a18e15a5aa4e0cf25a25ab29225d4908a891b5a447d3508b4bcb082dca19ae1452516549c7112504a4974fc6383e96114950c92a4e5a88709a12712e2bcb510e4a8ae9ae1c519)
(br 146
(br 171
(br 78
(k 7 24 0x35d5f10e50ccf91b11e22c398690ce1d457d391944fcb1a6e444b09210551411a4114510ca18c458b52b44e57309da821432b56322256458ca50ea16ab8841ae6584c6893aba24e318b71f44ec9a9112364bcb09490c62344d48d86311a5246552c24e8993708d294710528a919509)
(k 8 33 0x16d0870fa50c58814a43aca1f43487309a33c588932ba8f95a10ebe852a7a23ea6a4e23ca595527e2348892f026a194ad5ecaf8790ee1c441a7622cb19650b28522aa9084d0a952c38ada2223984988e126938b6a722549f8aa8328751f424c550d210e184204a92525289b9628f82b433a3e469ae24e15a4d4295650e20a2b698d2925845897d11f49c52c950ad234d725ea789e8d756449d091631ae212be93208a22c4c88f2e652cac9632aa48410d092ac2543e96a1621634f458c8d2b4b9818afe65c979710234a557cbeb1a1849c89daaa13d57c554a90e24e47514125e4e49d96a27ead8b694d0fa9483e8a95e51308f8670e64dc388872ba4e43685120c4794306135c469210c62acb7))
(br 144
(k 7 30 0xd708f08f35d410b2a4e2ac9e91b0871069d87911a47c588752d25cc29a6ba962d435c8f5b40f26b9375844dc410349ae29e8fa5a2da23c5353511f2344f14311a535550a7ada898a0a5e569590499ae102578a7a165348f8670812a44696b11e1aeaa92f09a15a5884393a11a418b715615a49d131715644c8fa65484919)
(br 90
(k 5 17 0x2aa08d2bc234c72b42bc972720e43289914a24e31856a162f2555090834645b81dd132124a943)
(br 78
(k 7 21 0x14c0e83e94a1911acb588f0a54b4a594327e2dcd707d00c1ae4e4c74ec5054907d052a3e35c5baf6898bc92d63405aa08632f2b0825a504d70962eca50de0f4458e21764686b92a05b11e2a93f0a61d42288b0c705544c388fa0b6a58a215f20d09)
(br 132
(k 4 7 0x30649c1946d27e6345b8c7)
(br 70
(k 6 14 0x35c32cad23258d690711b432d5b04a5540820928fad21c41255b2ea154105490d24447503194a1450b0ad0d61b49d8529764444ed1316909428a7a176184658ad0ea14495)
(br 58
(k 7 19 0x124438bb27223ca793f25e24d2d10b0931ae938a528611f11cb1849a16bc88faaa2f29d84595256893a222c20da52a2621622242cad0f222c4c8350222d88586552415a9688b13244c2a8651522683e89695a1ae14c4189331c8983d1c4124548568a916c1aeb487d49c2d2a7a164a8ae96d16516d19)
(br 99
(k 5 17 0x4389394a08f10e528a1a3e6b92f093a364653b08f15a9c8b10e61dc47c9310614a8986f0772644bc67)
(k 8 28 0xd63e98d2c61cc5e45887131a4a49e88f13d08a5495a46446c8593f09e2bc55829e9e843aca9380e4930e66b893a7611cad11323c2b4b104794a5485d93224e338b72320d753c5d92a3683089916e1ae478308378a243893a7644d390a50ad0874dc3086b14f67c5a4b10e628645803a3e15a4a82287e1bcd70a509c2381f8ae15a278ab0ee2264fcbb1320d74dc8d8bb0a553c8992e2261ae8f8ce03a5b8b611f2265692d29e0942b47d09a14aa18b7232aa84a88f2f207d1b44783e8b12e22eca799d0a652d6927e6349c82987d2824b49f93b06d464d71bd1324fc3e92d09e8f94a0992f618ca494a2dc8caaa12e16213cb686d15a22c30ad2154c6895196cf82a8390948301b51f26e4b4d712746c47d7125e23e465550870af46cbb07d12623e4a91307135c5784715610e5486b91e049226b497725c35c630d744416c57a1626a08c9694113b2a447d1309ec695a12721c21c8b19c37)))))))))
(k 8 27 0x1134dc238c72b433ca11622dca185784587d28615557423c459690c624e88921156a7890a165d56d0692444dc4896a5695909bada2aa888914ec35c244711521f45b92a96816e9396b26a554a18a158c8fa3255c1260c69692716e42c4087d1065a9571132328f8d727a23c4a94a2924b461035c20c6516a53465a3e484558a1a2215a9d8a916e1ae4e45d8a50fa4a9594b489a8201d51f2a219caf1ae29e8885aa161b4908bb0b5244ac85693b156524a50652552d2261228c861234254328832645248986d11a1f4aaa120d710e4f45d87347c5b88f2fe5d4b59772c60912b51b2ae4bcac93b0a1a5a909111434241cd132c22949d))))))))))
(k 1 0 0x0))))))))),
(br 110
(br 158
(k 7 30 0x4e4829170d21bc30834a4a4c428cd712527c4b85c93a2542f4a526a0a34c48112522428d4113118a4889ca925345789886f2aa4dc5292d24e42c8d91515e5049ca5e24a35cad0f611515a2944d9272e48d90522e42c408911525049928a2d4678cd)
(br 100
(k 8 30 0x15709922a5544b8ab2c253cb68770ab31493a5e5445848a94f2a29c89ba162728b83da3a24e8283ba6218a14f434504652da294ba93f28a14e98a862a4ab89694922c29d591415441945a55f4e4454891152723b8a18af5840ee8fa665341dcc113341417221ca094e3144194727e8e8b091d42ca311f272304b093123a1422e45e88d15222c711064148b8d614325e8a92d0d633c4b8ab1324e4b094f1820a953c9c94125e52d1d46c12f47d1523a42c4592711245c23a8fa7223aa783fa3625c679592c22ac850a19162ace3)
(br 102
(k 6 22 0x1250a649c8f8534612bc1dd1d06b2a4534430ae152b08359ae11e2acb112526ea79821fc45859cc124c418cf14e46d41)
(br 96
(br 85
(k 7 24 0x5648a9892f21ac3096d1725545849285453725e8694d047a6e5496b50444892a7252c1ad470a091e19cbc96b09b4944f9612aa5744c86b2be4d4a692f4fc5a898a6611e32e929472be4e4a593b2d68b86292546c23a98a0a054a6251ca88b111226cb196b4749c89922a4cc3593552443527)
(br 152
(k 7 23 0x13708d2b2136549732d2a094f2da29e8d9a712560c2c4b50a90fca887526647c5049283aa3e9a846a9a1369384e48d92528ed797f2b670cb394d32e29a14d35c3499723e9992f2360de9287d0872d5731732bc5859b07d1364ba3a23e4cc2a54f26e25c8a93532e50c5c8af1332b4b08a1a4e8281bc2d49726c8a8330b621d17)
(k 8 25 0xbe94f33e6251d2f2594ae9552be25c9a8be9354946049911f46c35d4316d26c4752712f4dc26c9aa2a24e5c899a2e0532e4578b98d21629c8929320ee4b8999522c247d3529e23e2c44dd4f28c1dc1dca7a4a4981f5252be5ec3194309a0b14dc8b8da0aaa693b2aa24aa493912e0ae4eca316a2449394b2664d835c9908d47c3b8b12765acb68afa66624a692f09b2be9c96116512554458a9e27253c92a3a86a8223e26449ca1a1a24c2828696d1dcc68ad1272245054f0ea23a47d5126a13747d152c245c8da0a14322a1a5252da61c4e55f352554a495329651c9f93b25e49c8b84b93756c5454f29a41559)))
(br 166
(k 2 2 0x4cca9)
(k 8 41 0x2c40a7a4a22ccf26a50cae89313e2365395b2b219e9f86b8c5454a393327618a50c4889345c7189d9365895511d52c35d3910e4dc04d9629291e2443391514e4dc9c95649d3114a26a568bd0474c511e9287d1425acb295322e21c458d7122454499412364e51f10a26435c48898a8247c498bd13a2943b84548111b08ea4a51cac97d30e2444498a22c9b898a2a588a517a17aaf87d216518474a326c22c4c43e88b282518e32ac23a5e8392b242c8b9152921a4488812821465290a0d71469c8ab21624499093a4a5697226e45c8f95e0549ae18c558872c647ca2a3a52c9d9470a9504b689b2be49cad9171125649b96b11b50c858bd1325a8518588314a30cf4ecbb969282929274c44286295624a474b52ca294448af1222650d1310a78588e34945e98a61cb58a71120e32e4a79872d68f898a92156998990b62948594614e4889890d25a49c8596a26a4e89312e46c428ad15e5049ca5e0a74c505))))))
(br 113
(br 140
(k 8 25 0x28cb9052a861562e55d4c4234bb1312e2284389772c621caeb12262b684697526eac8b590a09896a414508ab2be5f4ac972b08a888d2c24d49912d49426c928b51f42f21c44399651cb096326e5784389b95e6084cca944429c57ca51321cc278ab0fa26c488af2224cc37850c3e9592beae86d1434944cd111221428d9821fc3048898a28651d3d49c30e5cc4cd4b16a6587d14e56c4cd6724e58c58d250b5982888828ab296648bb13e5bc2d40fa479292de24c2e44f0f654cac86f2ea4ccc11424c4a889114e2b2528559922ed3f099ac2a3a3a0e2234494bb12517622ca590624428cae94512249d111264141292be60946214a598f28a1b4938611164b8a11431fc3044f0c11bc58c9b95e28616d28c8e9270fe244458fa8f85544747911e4f4c124a2e5330a113220c3f92528a1ec488a326c15e9293e22a504458bb2942ec2e54329cd7)
(br 143
(k 8 32 0xcb06aa7a364519572aa5d4a98b1182314dc96103687f2ae28c6cabe2ae9b99b16232c62a6a69c49ca79792c23145689d2aa4dc46ae20fa3a8658d722ca11274cc2a5252ca09d2bd2f0b729ea682bc979955049693929a4cc4f4d924a35c62a621351c41c48d1465e42e49d2fabb9290a696e196354d289d2bc0d87709a9423044585b23620c988ad49c18cc51762941fcb90b90fc2e49f14d1d455c5c92d4a41fd690b695e29450cd513e2e537046a6216e4d9972be24ca18c118a1dd4b2d426ab594d1763149e9752c2304584512724944392947429a5495f26a5b44c4c50a347421d271826484dd3525e2c4468c52922b45c94b07715e27c5089115a5a45294b2d49909985a8ad2bcb586723a2ae5c9962744885a9921dc4989f0ad196a188f176364136a784fa5a4a4648bb3545345d96b14f2e4a914b0cb2669893f29a364488d52be50c4c96e46d05)
(br 136
(k 7 30 0x13105593129a4949a85b0daa7a6e28c15298a661e44185786d25c4ccbd9b22645b84ba8615ea299646c608508ab4ec26cb10ad24a4bcc687f28a4cc4e95d11a26e5596114e4b498a4e09f29e26255922648a782852d28a23ca495e5d849ca195a224b0931053d2d5b4ab89313628c48949262264b12821825793313e1fc549ae0d7454ab94526246c9396f25e4cc49cab29e23cb58c93143249d8bb2d20fa6091b2a249d1d)
(k 8 32 0x1529b8bb16232c608ad16e314a894d0de0c523a5044394b27ca78a914b5342446f2a22dc2dcad20a9897f11e16550c5495118a9c8ab26614314e11ea783ea62262ac8b723a8d8a1a821924754d2665ad2d0b5262474a296118a524a7a6a15f2e5291334f45353f0aa85aa6e3245ba625049a947131534af9390b94b49995127a2649485a95650d2f04fc3b8872be264cb52c479712aa504548ad0e24b46a82dc658851b224c478872f64ccab95f1322b454979286a5955282608731629284b40faa596a1fc388a30b94144b8b12768e8c12bc09f9569293b2ce2654b252284b08ad09699666c9d92928e22c4ca72354af9552824dca193635c15a224d714e2bc504265052e44147f0ab25a928304d72b22242bd2d2344b49b0ab2dc4fccb092a7650c3495727254cb589925e5644ecb9236628a0aee2766491d45446cb79432be314bf93727e35c4d8af1564f527))))
(br 107
(br 140
(br 136
(br 96
(k 8 31 0x14f2ca4d4b68651375a48598d32611ebd9a7332204b5830c929594dca89052ca26ea78a79222a2a096b216b19771592be5a4489772ca4fd2314129e988b296b1024fc9a89ba925049898d1655d4329774cc5255509f9965b55d054d694d4ac8911795942450b092ac62b523137524bb96d2aa5ac4d55d62c2b292941266554bba860fa264858b193f29e9bade2de50c4fca19c32a6524a78794dcb51371534c53909b8b2a8248933133494ae8b288305726cb549c27c26ecd97a20cba8cd16942cb29531255443029faba15a5752729228c15a5aa6603295a5aa6213627c1f53530d2906f0829424f85691e264548569461f427ca794933c15a659412525e89b8488a3504aeada0fa124369270c25d89b9868d84ccc1aa60bc2da3a0af4cc54d2914f266a89812364c42d499a8216a8e9551334e44cd6d0992ec26c418cf31a27c5a89928d0d)
(br 84
(k 8 24 0x790408c317cad26a1fc248571314b43147314120c578a091e15a6584c91a26230c9284098a28891861996b684c826232a5a618af09118a5684c52d34a5a81ccad0145092310e2043e92e2521fc478b518a18a968bb16d5bd1b0a7a624fc658c53341864684d4732b45a91212d26a2fe5553f24a2d29492e12e505a113716a91822d3510a1c49191225a48d33173236669390b4a6a4956d2f42d4a79672be48c1c5272722ca9993f0ad27c42d2d04d50466893ada13e5052533c11225c918a490e5ec519412ca60d531332c2988b5ade2825a85aa1633d1d)
(br 80
(br 98
(k 7 20 0x9f97653c3291b0449764585e9361cc3f85e84599e3349f89b32c4183d94e27e33c9f135214194264730c623c9883d99e1323a8bb1452a64088513e4b8468ad28c26a9899524a48cb88892be33c4baea27227e968cf2b210b515250a749c91931554132262968ca1fc44949102244aa84910629cba9250ae5a84942d9794fc938cf1465243990b2462d51d)
(k 8 18 0x1370cb05a95a6781d9768d8930610992ec8291e1a14145709126624c4f8491320f6478a211e5785ec4395f0fe3091a0969766685da462bc4587f14625c24aa20b52a22bc3495a32cac94123a408988b529c56446c519370d227c4c8714b4918c69760c28e8ea0cb0da134418a72042b91d11a19457c418a726a5b48e97623c4291213632c57897122634408392d215c318870ea1fc448a31cc216a189990208742c8f13946c938bba7e216918a795f4dc33c9f9272de4dc5dd2313729d9b09993f04d32d452363769b8792c2a089689124622c8d16d1965cc938712ce5bd1d0448f62443a873126684478571692ec4dc6f1452eea892354cbd))
(br 65
(k 5 16 0x29c0b44fca70e61c44f8a30bb14e869410ba1f4469321b42eccd0b548c43489)
(br 72
(k 8 24 0x144ad4c44b49f90d038aa642c4694326a24cad0c349c2b5310ad2926784c90e18a5192e0cb18a50c5183b10226c3a92e08d264bd1163d86291248c0e49892911e48c4d95f0ae1fc2b4cf1124343a8f20be27e618a314e4c467a0a14e4f94108107f46cb39330c54dc9f92309733c43819986186458bd11211a2f44489218a4f83d8ae12d09e9b9311162342190d06525c4dd7f2922b49b0870cb4343894e5a8234bd11629c918c32825643a89f15eb684d89f11a314cd)
(k 8 31 0x2506d03e897094ad126479490e20da6595f3460deb78a2aee07d0da4a49c9412ca21cae96f15a538792464090d06f11e3985156922c5bc5f13f33461866a6627e428369361762483693e0ad3349186e05129c4292321a3347f00e49710e24c2f89f19a12925c2f8da204ad2661c4a088b33c10b26eb4a8627ca08af86d48c2f48d0a7124658372ee49c3f8cd0e24ccaf04913e5189f8890ee0ca2091b04497a9b8328be28a28aa196504a2249695a0ca224691591455a4c511a2a6504bba1a11a1952309f892a484b4c297711a48d811c4b5))))))
(br 141
(br 130
(k 8 26 0x4b852c8b2da4e4cf2f40fa6796511264c9e98523e4a49b96a16a264a30991842f4a71273361f4c88832de4a48f93711e4085ead227c428284b52d25d85e8cf48c2845d92333433c284bd244584a09864544a44f8c328214e48d3708f2943f847ace22a8f93904fa72bb842a4e27a49c9b9a153cb904d0ea09f5643b8ad2ce64cb48892a65dc245352d4b59551532b25f45e8ad2ce47d2904c946658bb8b525c16a4b83708a14cb995527a604a388f33c57427cb548c1bcbb13730c28c47a9e2d29c85a8ac93e5742484f90632c4286d17630c9ca4e0972d44697d13d4346686d15967c8a8ad2722ec4794f184c1)
(br 133
(k 8 19 0x14a13d33c23cbb31a2d423ca72f4ac89f12514e6284791a13e668850bb2b413953c9714a14abf92315a17c3796f26a5044f86589ca9e50cb799e4c833c9908f12226e4c97a5045051507d1425f44791a196528658e218a428cd0bd2b4a9054ade25c619414a4112455372d659c618a38fe5dcb78b4a9e1965a9720da24a9a93d13d4a4564a52fa5945bc9ba8224ac08a08ac96ab689492e2d2a784c8b915a2a4529412522d4cb05291e2a423c992f44e4ac99e09150d7709f30cc1)
(br 167
(k 1 0 0x0)
(br 148
(k 7 23 0x14533c8f95a1b49685aa921f4478bb09924eb08b1ad6302ae82ea82141264ae97a1412a44f94e1329284f8cf2d22d2ae8a31c42ecb490617f2d5310ad3344c415aa59a91325aca18cd47cc39932c66144794709f4544c47f08f23e4183face15a938a5a465c8b79270de1f4b38ad159574668bd152282658bb0da2b25184b986494c1)
(k 8 27 0x32a69cb88a116a2ed590a530c379af16108d0c368427cb5304284a51595c426ecd9432a665d3109f08f2a45296b6bc20d1509f48c5fca1aee1522e8438751a413e419470fc3144f4c1176288304a11522ecb58c316a342b7891aee28c388a714a4c85e4a50b630cae9873065ac66c752e24dd1f1150a929427cc10a728447922186314918fe18a2644f82e8ad0fa608bb2e21966192e9a85290213d27c5d8c30fe5c85f4b291a5e49e850a4626a8a8970c13342ec4c8c113e1fca51022e5411411822ec6185c91e4958f11524623e4383b0bb51c2ba9b88b1862d49709a0e232ca912331e92854d1f29c25daf047a8651d9f06f26e304489155bc5c97a2aa16d2865a9a328aa58555355fcb095d2924945dd593361412ba4b94b0de525530cb16c1bd6b31e0479162645e9550b663c9e95d29250cac9455fd472e649ccf)))))
(br 146
(br 92
(k 7 19 0x2142844749195f5c452d814fc5dc428512fa4c891842a3a4189193729649ca794350447413eae8ad52c20d8d13732c5d83c9865dc4989fada16acc82d90a16aa08a33043048e89ca16252b48c52a25dc5085d24eb084f4811465dd150a122a32cbd)
(k 8 25 0x2821c41c4bd14615a1325e89f99628c8119a9493311a13e2c6619510bd234579ad28242d37161282334628bd11a6849994b4d45056d0918565232642b56930a9b8551352b24b9890b5504a11c52c26789b90b2d2a7927056902524a795d11a1232f4a116a216628a0b2225228569123252a88439372665acc796728638a8588314e50493ab2282b0a8a2fa27ea597b1614cc9392310a8e8564be87511a59c9994f27e132b591d1462164fccb514388a92e24d5770714b6933564a599515960cbe94333e2b24d54f08d6142869aa7e63d371590b54d49189bacecd899b5a5ac0b6859390e650c4c92350433699a3a1590fa0a48e87709f1c4b51762a4564a30ae8ca4fd3315a9497724e608568a08c14a515))
(br 101
(br 176
(k 8 25 0xa28ac89ca8a2b4618619229a89aaca26a2e8570990ad245290910972844c8ea12719e1eca7a5a554369752ee594a296a1228a81425aa6a314c29752aa4542e9820992b4a290228a4d4168ad04ba8a509892e2ae822ca19510ea4085711e56496a620190da2b45a9454d498ada22a24e9493150418a9a971282454948752626684587915e28c2d85122a1b45097212917253ca29771424c90b0912a4669552da16a6086d20c29c93a1a1810dc195292ee18c47d6b2e61025788f28e49c1bccf12e42d1d13116930a5049b959264224b914133c6189b96a47419a2b53147c4c5290cf18629c5ea4e1932d42d4af1460824c8669721371b45c9421324798245505)
(br 181
(k 8 27 0xa38a1abe49c54d1d10e1270a94744292e62cd79333362525a853a96252a195f4fc4d54f0938654a44393329e5dcd799b14261cb995f33c4d4c791a14e50c9991e16a2d8a884ca6a5045651d24ea284a5431bc50c9498728e49d6f0992c61bc7919b25249ca79771164543c8a3122264c396f2be4d51f08b14711e1fc9f8a3474474891291943c9152e44a48fa1a14126aa285153953c2a657a6662c4b56f0a743450d290872e48a853986858af89ea3e51c305271422d29c8a1a8a23e5c8850994d425daf08128a4345450b5dc2829484ca3e4d54b11f45505)
(k 8 19 0x1853045486314a2665ca3a264af85caca27e47ccf86f2f467d050a0a66414b194b23e4fc96a6e13742c579652bea28a98a928247c504c14d4624aa9a32a627e9a893a3e5bc4a5472662e44d54130e26a5bd6313153c554c496f2a65145c8cf30a51cc994f3025055f045a822525a8992c629e2d94b12957c4c44c4c15a4a2850898982378af85a95e2a68fa6e2d25388fa2a82820545172bb8b49330fe33c30aaf96f4a42f45a9bd15a29d4516364ca788289a951515770a52e42e51542d43)))
(br 156
(br 81
(k 7 23 0xbb94f10a8289e94a5b4999650c291220d1d14f25c0c44c91a10a2944692620a4584695e1825085c9c2182678304c32ca568989452ee2ec67a864b42e44394119e234af89915a4dca90e119e304c50c510622c568a720a1a4578a519e2ecd194123e50cb6850a8a38535)
(k 8 24 0x2a448c264baa6a524208691234dc419422baa88628ad5946d5411331c422c9aada4c4594859510b627c419411124d46188d0ae5290d08b2e425ce116915e64cc29152464fc604b29b52e2504a893d54c4194926e4c4868508b295a5c8265691424c4bb0af38467a0a08115328a8583f88a47c439371450a29185e8e2434a893217aa08629c23d91d0c323e4d4918a12a62a4a789914108d17a21d1d2fa23a5c89908d48c265351c2998618e120a5049a8b09425f5c70ad5244cd4310606748cc59812c653c4cd854dcc1036830a3a608c5106136125232a229e9b87b27a2242053f22a25c4750d09330a4b4d887b22a4fc4b8b62ec85))
(br 145
(k 1 0 0x0)
(br 161
(br 96
(k 8 23 0x15d1292d242cc299358c9894f2a247c938812665dca0820d2924e4c4a795d11a51c4c48f95d2be9b847a6a5dd650aca6a54c489312d65dc9394f0e2504408ca292708cc8e12e44a430adb8971464d49fa6e5f46689495a17a47841a9e0920da478912644a43886f28218441851a6e328a097282851c9394923e1bc6789f2a63352927e5dc384b920aaa827e51d29282b186f2a25747094f12949c8f9311312f6a993305e9e84f45647d5047090b0c247d15)
(k 8 24 0xa91940be4093111a0be50867a0a5dcad0aeac64c4a79052ee102678e211a2a4832920bb2b45494e2ee859150568bd2045494a252a089499a29e5144f9152b24c4a08830e242c6791e1053345e85691653c538832822d49108315c08a56853a7e1a42048293e2523a84191e27eac89faee20a4c8cc94a20aa08bba162f45097229e4f49390b0ad4d48504c88f14515a23ca117a524678830b515cbb9154d440951172628468b918a4c4a49852ee2144c853a0a504e1))
(k 8 29 0x2ba1692fa1d4388c31292d5352e664440aa65acaf825d3529e5dc98a8e2528a8489532e44d44ca92132455412a216aa5894aaa16ab2826433aba2f53313343453c1c45088717a16a5794f1369998f1295043784fb2220ca4841a6a25d1d17f0bd2ba5a8931331e44cc94955262378bb0b51b42d48331619c5057b1424fd2717d15d53ca495f2961ecb193f147554ac953282644b688311e7089b856a522841bd513261d42a65a8da2523843a8b56b41c49890228247861afa1224c85a9060b6ae8575372a64a4cd0cd0b52b4b397d2da49c5097228e86898927475050a125258ca886f12e266a494126a0fa9b8bb93730c4dce794128e61caf97712e5ad4f14f20d0b))))))))
(br 112
(k 7 28 0x13e9c97206f292515050be2742794126215a4787f0b92bd2314e153304a9060a4658855ca797266c3394527a53533161266948478fa23a30d27161172b584cd1d2842e4c514d2661944e9372be55c3f93f28a2a44c9592d44c53511d4b45e943)
(br 136
(br 134
(k 8 28 0x991714c44dc1b49924a312a284cad21f4bb8872d65744584b4c529c53d3b05b3542c55f057a6e658479461824f89399e17628c5394519e26d410b12722645196925226c6a8cb1fc26ea797f1366182bc518c33045daaa4b95712513224a4d88d8ad9624b5371816944b4bb8c12e6cb8a791226e9891d0b1abe9481bcaaa6e0de4f87705a56c32c9b0ad264c696b17954ccb898a9e5743f89ba8a23614d3b1712b6969610b133d2714928a4c4b594d23a494949772c265c3f9535a42629d8711125548e8aaa4ec484c97914d262135371826248e9491766296a16a5ecad94f127544a694519a524a081865aa4e4ed3114623c1aa3d8cd4b4186a894e292b6815e9393230c5a99616a2b51b0551462d4bb19e127354c496d2a25cc678a314e3347f41417f49ca796b19e2be9696a23d33)
(br 146
(br 145
(k 8 29 0x548fa2542bccd07f30c9f88307105513e30cb11326842785e95e5b498898a6e214254518d55142c4830651524b8194bd1642a47d0e62ba2f44f8971462bc9888711a214368992842f49f8871324a49889493e2525786b3343344691e4d857cb113215c578852da5443988f1dc5142c442c652da2158533c4a4bb0a493726cc50cb93630c62819aac93625c578850ce28c5d8c319e588b51324081bc22a9b95e25c4187913e16427ca109765c9b19e4fc629821321aa5d8b128a18485885af20b13554905a95242d290a30d52d49b09496a59c9d96d33c0d2dd92d32e6a4c4949314ad)
(br 90
(k 7 18 0x629410750772c43d8a094209aaa86d3543559934e07d3558b159262474490653042b458a920a0ad23ca8a1621d4bc93216950d291454cc26461ca9102132284bd12d1526a8a78d217a9483482f9523e826d291322c4c6836a9a1344a8c530426c2a45723430c9d90b28a2841a4c517657c2a4d515e53c539a12b537)
(k 8 32 0x50c49c0675a46189f26450a8a132b185b06d1a4248a306929a2fa6e64cab828aaf84b93e6a44194f0c792e478c7aae0f2a6a6e16293ab65dc998428588b098f316605794dc418a30a12ec6184b98a9f827ea29a90ae124b68cd1022c436a6e3543c91a2d2c4893810a27cb125cb094f14655d372ee4cd590ad0d232c6688729a51461a624542f529079554a484dc6192e19a5045f2a4514cf0af04b8c563c132578de53d370c527c28a4b9374fc2da39979137564c395d1766255f0b118a41827ca11323883c8a797a26c570a11a42c4b48cb10e29e2b49986d0e222cbd0a12bc418c33542344b86f0923541a53f0d51fc14c8313654862820d6123ccf4b4544252568628ad5a42843cb0a2c46184b932142664bc94d1861ac589a92524d850ab29b8519021dcc1)))
(br 155
(br 80
(k 7 18 0x304a493f18d07933444a624e4244ad131182b48a314f1b44c54514f19a5888d8a7a62628b48a711b53cbd15526a2364495b127414988b111b314d696a24e2d446d45264304628892fa32a5690530e26466a4629213e6292717a99851449c972da4ecb4ac246c988691795ccca8bc9362d2568aca66131196999872a429c98a721464c45893f53d2d)
(br 130
(k 6 16 0x2aa23cc108f13e234ad0c13549682b4c34a42d47d0c322c9c8cd17a186292658a30ea3346093211e5d82b46517a4c41d94e27224541)
(br 90
(k 7 19 0x2b85f11b32c4488d91a1625d89891b304534812be354224588ca182368608891f44c5590549362044686915526a514bc9691942c52d23617c3044104d91a4498a15f224194449692ae57c950da12a4c4b4aaa4ecb192d4a45e4408791762241e91b15e4a4469320612041869f93218a8d83289a1963c86294e24e4ed290812ec2348915e0f222494982246a489189715e2362f8a313e2045d9aa568bd)
(k 8 23 0x1944cc6193f2b430cc513156427c812342343d9366541b54f2525e4b081691bc912622bc4293b0b628d4f0a79522bc5e9a715a5394513b10a30c4a4ad2c411ea78cb10e4d8bb1164b814d5b5232349f98532a4a4bc8832aa5645454f26a1f4c103c92a087254ab8bb2665498d2d215e669592be2f541022d270bc92227e5189f09149cc515e2ec4092e0630fcc30a330425d232820be9985da520742989b12a4c84c94f2765544597b2d228c538c310e2ec6a86aa5218698885a3618230c9f8af32a2ecbc95f28291825c9520c2bccd52409fa9a1bc5898624ea78bd1492645144c95a4b8a78a720c4585789f4cc89))))
(k 8 30 0xb52ba2340a746c6511a6bc5798f2ce16aab95b27e4d43b89b15360d4128a2242ba634b525a4fd5513f30c4b4730b996a50c9f89b2c25c49a8a091e60d4f14d0a7ae25a98319e5143aa4e2a6515330d18cf6bc4fa7624e31a534bc95d2b21b4a28a698a474b514d50c4d90229a314a08b99522d453c5a8a72b433d3b1360a9282564b38830f2678c32fe2bcad93f0e654c6508d23a4085aa8a3044492e18611b2d49f09f514a08a30c523c668bb0b52bc9d816aab9792ba8d88d98a67a4614d0b396a919532669393b3125cc9f8cd286948a79610b5514478bb27e29c618730cd4a44a53b0cf48d05))))
(br 96
(br 130
(k 8 21 0x172b6a6e4ec9f8a083b9722ec498972aa245270ea24e4488faa22828e81728ea82b484ed3723a57448a2a23e9a88d939146554af94326a2344d95b27e534a8ab224e5692302451f584ba9691464e4ab8af9372d64fc9aa7611f2d4a39552725c85ea2a46c26e9ea1624e47cb395127e61451a3a27aa18918cd5652913913d47c9f96108f2e4468890ea4ec8e95108fa3ab494326a5654f1610cd24e5452921a2045854f0c32c24988f161252a0844847926a68618ce12948d591722a29c8ab86f50d31)
(br 145
(k 8 27 0x14927a08f5040aaa093d32a14c9d9aa27a08d2f43887922a50458a723356d1a92728e84dc4916a1e47d13d5252506d12528d8b18a2725c8a08b95cc24a55c2d9350e2314289334e493862ae63b827c8f93f354b98cf65c22aa0a3613611526d9f2f21f45c8cf2be544a493f2e6ac89b8670a946c9ea620989523149cae6a98998b513246c6a87d22422a9c8973161f4618b52a62622a51b2b415e0ca3369ba7a26a3b871027c9b62cab9674ec2d5bb16765c478368bd11e5249ab9225425c2d49b2b49f84388f176255af09b33452cb90974c42824d8ad54427a4195227eca89aa3e928892e649d29)
(br 80
(k 7 28 0x23a29216142c8f88593715217a4789f11a27a9a8772ee49c8fa369293331223a4f5310615754111b10a1329d8bd5e4474369312669c89b98a23a3a88908e95326e57541544262355415cc5055505da6e25c5693b16aaf947)
(k 8 31 0x9d9310a196957ca6a5223c5353f2b226a8d8af29e29e4949491542c30d271491844c84a50b08e95e2da9889f26c268948ca2369b93f23e4d4a186788e90b19e59ca78bd1860724b8a327ea083ea6a0f24a49fa6e252475310948fa4388589f1d427c3890226242c8691a9288691d11a51cb093f23e4c41257b26e1642f88ea7623ab685d2544d428292a161d44693208d46c869532da584b295a135474890b191d5042c9772c21dc5194f23e4ec9897209b42c07d42c4b967494b091b4a4b693128e4fc9d88d112ac83189721a6289a9492624dc1534dc7b1aa1d4be98712e58c355a71726249a93d3164ccc993f28e94898afe4ecb585749712527d1b286938ae94b19329a224b094b2ce1625f52529e5a50d23e21a9985f10d33c3a826e948bd29262cbb96d2ba53c56a16a188d26a4fc62abe2c2224c48af89b3542194b17247cbb94f3025b4b28bd2f65a44ed4318a19e9a9312b2295552d428d39))))
(br 92
(k 8 25 0x9ea3a02856d4f42ae41a523145e89ea8292a4653c27a94a6e2be5689c94a23e659611672ae54ca393b29e5ec3693746c4952711226e8284a5250ca2bc6591f1122b4b093d18622c538c545423e515293025b4a7959162544bb95b1424ec92a8616211b0a1504ad9472664fca318a52c28d2308f49418a5a99624632c2d8c560d1d0a923a9493724e14f4753b15a2c282894a8628e5dd154c448c5089309ea4a2b4a192d22a634b093e2bcb794f14a1454e50542c4e4988cb1461aa5a86d12210b23628d051224497b2da2c4928c52a24550d)
(br 130
(k 1 0 0x0)
(br 150
(k 6 27 0xa79732b64549190d14a514a3a6224a679332de4dcaf93f2862ec5789c898ad2524859352b44e4b08f628248c569332862f49291e35446d1f10a58899)
(k 8 34 0x12923e05a95214e9aa3642ca293b28e614b08a698a30c4d92727e53c9995b23e8e95104ba529b962264428ad2aa4f4a185698511b1e4a788da3e58446ca7ab2246236a0a3a2768688d8ad5242eca4a8a15a29c868950e246c5189d97633c5493127a264359430a90bd05e8e21644c93d276434369552824748f945354989361ad1c4ad14e1f4b50cf6542c425c2c47126c678a719a4f483033ca926225c2c87f12a5a9a90526544c88309726c810710992be4cc9d95733c3c91f11b30c5d91d21a2b4668ee23a4d5614a40ee15a4c569292214a791d28258aa29284fcb510b4748f9962462521312be5449f94126655c6148311a56d2523e4dd232c4aaa720bb09b9972e626ca18892c24c4b125c578bd1969490d1164f48fa2a10d5348f8a90b14c491))))))))
(br 134
(br 101
(br 136
(br 96
(k 7 24 0x12257c4398727250485849c574dc24e57a6646c2bd2f1334742d815e30a62544288912be19c628c910e15ecb955132a58978cf23a4184dca9a863144198f2724cc438a199e42c8d92f2a257c4c8a11bc5bd730570992bccd1270998c22d43295e15e678672ac12e5788d1332848e89923c61458d512da1342bd270ae0de278438be06b2bc992e626cc316f0c34bc579512be33ca3)
(k 8 25 0x5149b9412964cc3c821d451271451395545555f56c4dd810a15dcb494b0a28c6a18535370dc18ccd2bc5153305a8af302554ae96b49c7f1ec52c9997f08e4145a861d275342f9730b61446c98616a9491b1291bc1ed1d0578f63648f25e25e30c558772d2414414af29a2644dd2915521c145554af2b44dcb58c39a315ead96932e4a55f092abe2ac791631292bc9b0af0a237826a3a23c970948692925a83a8692bc5589514227421c4a4c0a5eb9850b5a0af4dcb39850b55dc2bd61236286979330b54a44dc5092f49cc909108c9226290220a1225599a16a16a978a312e21c790af0af2844b9330f24d82d457a524b4438971294bc4e8ab18a414ad08116e4782ad2f12f4dc9992723250c4d88f365310b523a4b4b59412e659cad94d2722b42c9512524c49982f8af087156254c90632d650850a3a12ea18b0aaa5b52708746c2647304b97314646c87364284998de314cf))
(br 108
(k 8 38 0x182252584b52ca53449cd51195144e95913202d49b564a39552a6939192ea5a4ab94d29252c5351f0cf46c2dd4314b2be5353313354425cc114b30e25ca711b1bc2dd390835bc4585091e828439462529884642d52721cc914b4bc62846447a3a48893a6e2b24a4b496f0de4cc9888727212e32498a5e22ca593710a254a889114e09b9025aa4a3044dc939360654a4a30c12628d83b91a0c94bd1d07f4643044e87f2be5549b865c7b2924dd270c14a4368a347cc312926252cb29771425146a90b2b44bc2451d136558508b50da262348988ce1d44587715650c30d0b2b223a9787f16e354b9)
(br 100
(k 8 26 0xaf16d11d149262618c095eb9879172294cba5e18c2621dd2f1fcaa8b7a8241429c25a3ba5e858c288ea82328a49314dc1951b1730eeaf885885ac64dd290c599515e9893325a514bb91b50c3151f24e28a048abe94955216415272b64e442cc10c32541c4a314724e8e8ad94e12d20a93a860b54149994b28247497a6225a474458870af49c988a72844a4678912625048291d2ac28c4893131561056467a3a20cc3afe08749d5b3362c2c592d2be2be858938aeabea186784ba3ab58948de286b78b7a961728d84e4af4dc294609431061d4af8991392bc3f91547c2625848e96a0e25284a98216a3f85a90610e408608ca24e584990750af4cca10cf2ac28cb941519)
(br 162
(k 6 24 0x9723e294678672962449994326e26696850a361594b49b8ad23e624c09615a4544b930a1275851d0b926ea0931464ab92501d95e2e44e96115a17298a722ee9794d)
(br 150
(k 4 7 0x42ca505ca5246c9ca3215e988cf)
(br 96
(k 8 31 0x28626e578b52a6b192f11a5344a50b0cd46cbb9252664e42669496f16a09b4a49996d1465444887d2f20fc478ab14221cae95e2868a8c327231e928a191a14a28455a5e2524dd4d236988b192f106494508ab09e2bc5c86d2a2282ab93957c26c4c42ad290fa5549b8afa72252a684ba16578949224bc92a4e12509c8b9614508514cc4b957184298c316a15e3e89389e46c3792f47410e99827a50a3aa094d24a12721c418691221bcb509b30c4649908ca3a468948995244653916b28c97a3e26226624e5aa5246c8594d0614742953d1431bc39825ca51e45054915724e298998fa2ee5b4c39952ba5e49391525258c8d96b4e44155f1295545052f0b54944c99e15633cc5)
(k 8 24 0x4f4b50a52bd051614745594226e618285272b403b474b58990de5091f2be58c3f8a328230d391430ad4cc8d95d19a988bc8f223a2948d943262334912ca2d694855a2a2b26285a91914316e49c4bd372822868c816a7a21c236478b55bc56a6226c4648510512f5fc429290852aca0a7223a0fe98ab610c614a88a12b621d5f17f12f2dd7708f4542d24e43e899236454a19371864bc5694a8f8142829254c44c52f25256caf95e5c8a08a196b2aa524bc93d2d4478a31561bc628732ca0f6948aca3a6794d)))))))
(br 98
(br 143
(k 5 10 0x754e49793729a23a2da53cc328649c8c992454a892d)
(br 155
(k 8 25 0x9c992454a68618970f225e5c9531922044693928e9888527a544568648d62366c861a4e186058946648810f254c509b113e495311b24e430cad24e1224550b27a5381dc913041629292d09e2e43d96513b49c9b0ab23c2651905696266829cb789f0630e2588488f624ad384f8e62e22885395a08b2454d04d8de2de2fa762ca97a6257c4c85684d8f61b44489749c4c4ab0c90a327c31844ad227458851a5e2144c87b19b16a2c49d89b25c1dc6b09292f4c426c5f10a53833ab6618cb899055a6223c27d2729e4d982192234bb0bb11924a6088b09929c979491194c4c0853922262588c333511)
(k 8 33 0x23225c5e453c9722a2dc42c3c9334644649f13a4d84649b1fc12d4ec3a87b26c30d0b1725a8a7aa613b24e3fb1e276a3858afe286a684c4b93248e8ab0910a191b12730d31014664a5a9896530e5f4a188527a544929491323648e9594ec6550b12756d4f15629e668b88ab2964f8bf8f62765c8a5a9a1568a94e2320c313e5e420ca987753c5d88c99a8891d167644cda622968a898ad214d53d1b09392d1324ec5d8c3444609572d25aca6ab65cc4b55f01f51c26d0b5bc6780f64889b4648a8b112e2241ec991821e44684b5332ac50d391b22325c8b7a1655c4754729a47828ca18bb3244c8b118223c5c92d24e3344b4ab2be1cd2f)))
(br 86
(br 130
(k 8 33 0xb288f2be53c5589313a244a2977276998b510655c5188b049834a9e19c519373049c87b2be56cab8a503c89894a5d4c088f2522d49d8a1aca609450c1584488971844587d13a4d8a70a79828d85397629eb58a793314aa685c96e3542723b89313a194358a730c46c94a9219a4cc5a957276354a69291864c8988b54b450c2344c51913e22cad8a313a9b8988a79430ce57c8c9824b44989713a4d87d2d609b11a5bd3730c534990992ec50cb70bb1272249891912e5389889f29e186538e22724a4d544426e8d8cd165252a18bb16e354ab94d47c334cf)
(k 8 30 0xc1186889312761824b85da7233c449471720c123252cafa8633449c9919e30c96a521366a853a9a11950c4ec9894b29e5344ec518650f6244539512925149c94716e4690b26c4c9b2094931335112163645c8d529a4784788c88f3344d95f15f3049296b0994ec5a8d928e294a111125229c4d8c32c44c45388f4bc29e8c89b17251c9d95f16e534948b52ac1b20de23ca78889562225953b26ca388111254cc11462bc53c5188f2442bd2f07d2944e89397626453c9c93128e294a106046f26c47853116264508d52c45389389793122a56ca1a7623cb915b088a62294ae9392fa6094722a8c85a94914e5945892d132354445291b24548ca162221bc5a94b12226c58a8a1422aca988323653c4a4939625744c88922a28652853cc14ec4a4a7a4a2526a94725e2328599a0de4644689b17642c979151aa2e45289d162232539869b81725aa525451f))
(br 96
(k 8 36 0x114b524e4d843a9e08ca62354a99552da49ca88892ba5dca5a8628cb59392b64548d857d292da9290b19a4f852c4d8ee57841aca0ee97850d2947c464949510c649d1d11f24a4e4979552362aa9384fa164c446c8e91f2942bd1928420c6705048726e2641850b1b25087d0f247893827d2913b4c4c99362862389d9b218ca791d07e13e5190b0a7aae4396b11d46c26c2865a93e474ba89929e5ad1909f28655c27a720be27c668490b6244b48472d64c45184d906338a789902869999a42c4c8a526c6c8c25ac8d84a9464784d88f89b1dc6a97513124c1f88f2bd0510523226493830a9e494bb11f12526cc31191b220cb706693b29e49c9b1574549c99316a5ccb387d2fe0fc8c8a32d620a8d92f16e474ab)
(k 8 27 0x11f5a4a79052b6064a8228294959294a49331392928d8a294147d4311f49c509511562368c8518c31aa4288f95e0a5355770a52b64781c45091f0ce23c298ab186414d526c4149485d94a324a889b29c2d6b495717647ca393b0c94a44790515614611f5047f20a284558bb2a22723248c8c329c2765d90e1864d88f2945889126450c8d85a9aa2ac979813645c52516e24a2dc8c8a0a3611e5888925a0be828a31052325d84f96a26e528c312929e2528295723a4e49799298829c5745044c8ee2bcb583b8979325393950c8c9920fe6185392f27230d3110a5449e89b24a2dc4a48f06a93925e9b95647d15)))))
(br 101
(br 140
(br 142
(br 136
(k 8 25 0xac97a1ac288a28a717a324618a78c662a7e0239425e8da18a3d9af13f28a38693afe0de1843597f2ac31421ca13045acaf0ac8a89535ccda9a70c32b2c58470862a64b97f18a9f97715e17c318a7ab61ed7915b12eb08a99452c2a589398b2964cc5654f33c2fec18bf8812ca5b4a08a09330be5dcbd8a7102c18aea96a996133233c578634c40a724465ca999b26a52cc58b996e3064d8c58d625c2545e8c5144bf9569f828b1e27e858cf34e6642dc284bd156364bfa8a61c4b5611162bc8f)
(br 146
(k 8 28 0x14513d304b695d2b260c9a9410309422e65a4bea8a4a42145088d12a2d44b89b3044a4a9066956628629860479824394f0ca20c628b728a10c23c6b16a1123388b88317a2f9729f8a09455ec5a4252c19412da5ad3f16a51427e284c113f28ab496353c4fcc552c204a096b2a2bc84fc669735144a97d1822a42e620d3f2e4618c5b3e17abc85c98a152b1ab610e63c9f9452529982525c460c5f57465d511520b9285490a953c53d414fcac8a2ab61ecb08fe11ec3818b2e2a7a7e5594533e29ec794930a2a2bc86c88b94210e5c9af33e2e2c7843a92564a08a0982b996304384d62cc099926629ca09492c6a595b2c2bb8b59770f64a4b187f1335cd0b0b734e65c61d5b31e5642d4c12ee0feb0a4e1122c28b84ba8a1425c9792c6142939292bc252284d7877296438c511a53c5486915623ccf)
(br 156
(k 8 23 0x304730cf117294a791e1fc5053f14547c23ca71332a62a6938a2a2e28a8f8479825786086b4bfa2e35a8f95b11733c9f9422c2548512f429454d4b0b61bc418a292e28c6c850b9658c4a97d0af324584999822c24cd310a74fc811333145f4b598310a58ca987f28214a1128b9535cc28d3f11762c2bd2712e29c184649492964c444853aa65fc3993308b94aa78a31412a426c6f28a6c8c58a0a9e67c57837ac61429398213f1845cd173166786098a558a28a515e2a421d532e21924b8a2a2e2f4bc839a0a618648af11e11e418999422ac9f85f4a7a7e52cb291f2d2584bb93119222ccc93328a22453c771312bd1713304dafa6c85b2a6664518af3045445b4a88c252cc29992b654ca2853116a083246530cb9)
(br 176
(k 8 27 0x1534b4c89352b25f4a096928a25c20d97179266ad96b0a9956bf99b2c60be61c5654f2824d4cd93151c10235a5589a5ad730a12625c829c37942478505af63c28e564a1192a5893a522d223c67a1616ac589a89a91e5a45ad452b25f4c09a732e67ce199b30e63c56c5a53551ca0867ae62b6a58bca5208f1562d44a5315cca2a660ab23c2ad4f2b2266a28c324ebf8488c90a953cc78c115630c5c98a8b852c5059b4c4a882859716a9999f292514968aea6a49c52c96a9e12d56cae93324ebb847860a824b4c094b61d1f)
(br 96
(k 6 23 0x10e5045197730e6bc54d492e611ebe94719d2acb18bfa4e23e5a88fb8225cad89fb161272ad4f12924e4d4b29852ba4cca394b09a1c44a97f2b68b8c58478872ac2d51f0ce14c618a32e423c948ee1722acc5)
(k 8 26 0x2ee15e22c3f8d91125085c83499a1410af514a10ea1425c94a29ec88310822822ba4b4cc875316528a213f294bbb3a312449291241849713f050aea1ac3527a5c45c90260462c49d4f27a5e55105594a548bf85e86f0ca9e91f2ba6644cd5328e5249a92d3224a4544d90812a44b9815a4514a993523e25d5b0ada82524911af11f13f4a4491ec244a58811795dc1b852b46192c48b997950462cce972192192a088147c47c4d54556c334c5174324528a5972234bb84730e5cc4a57911e2f24b85cb1217214a578bd15245cc494231661d5b1c425c28409250891146be8a79b21144599929453d8b12a1224fccd0b997f3643888b12a334b71862f42acc50a511e3981acc94a41929fa3e0894fca906306d29e5086515210c448a31923143f87715e22c619722520d64a4a51ec3164b8b956c85))))))
(br 136
(br 102
(k 8 24 0x4889991e1fca90d626c4186d06d2ac1ed7909287b4fc2ac592640e22ad3f2f44c44a95e27e0f69895a0834a4bc8a28ea328a88478378f211e3683f8e60d42185111611e2b8ab2f41eca91451841acaf3260a2988988722a2b491b13f2b4a102bc732844fd790b74c45051b5dc2bc634be9271511050f299a6e5bc23d1b0af0e423d69284948949251524a8254af1d4285350ab1dc184ad075244c108f06d09123c54a7e1523d8c315a2a646cb708d304c5)
(br 97
(k 7 19 0x938568a29923045491708b8d6b086313114e9b8539329f84493128a0ca4b84098215a398a353c49c470ad1521cc8b8b22a61944b8a728a11cbd0a90548992044d8548ca4b8890814c4364b713f2d42d4ad3145e49886f11256429cbd12e304aaa5225a1465e8ae1122d445cad17d3044dc651374a42c95e29e29e9893724e2dd1b)
(br 147
(k 8 23 0x10e224284810b290e9b92923608d3645b9561dc2843d99e11a628ad9922a625cb584bab633c628ab2642b44c93f1922847305a85f26cc104b9af2dead856d4526cbf8c918246d770c90be204628a11320cc4b87b29c262a783999e4a45b8890b53248b0948fe54812e5696a1cc2b45086545c17cbd2d612e4d88b0ee54c99857d6153c2a433cb50b52dc3308b5b425d3709716e558554bd50457c2c91a31e11a9f94129c11b25cb526622c5396d13f66c4189895625a2889699e2247f2442ba4c44b9922044a8a90b52ac6783d9370ca204324911532a52d13226e0c2b69820e628a409372b42b4514c9152244678ab182aa84b8c14a4af)
(k 8 21 0x15a2b625d172ca1021a54f0ae29ea98a78ab17453c8b05b9222546c88914232455856aa65388d8d90d22ac448489823242b90e10e1172446f1564689fa822863055d08ba5a2824695323c22e3245489b982b7ada1532448d8fe31e2ac3254f0c921c448c10ab2b44fc5116145c45d7f2ea41430448ada5742b5294cc5dc8b8b094529e2ad6527e5649a96d28267825a31a6226e609552d65742a48f1560ae9564b54f45c24a609551561fd6d16d42c23c98a660812b52916503086b1124095a23c948755142ac6088f1524b43d92926426ea29612ba53c4e49894311a8b89baa642c4dcab2662ba94992578bd))))
(br 130
(br 141
(k 7 18 0xbb90e2b42953d1820a34f4b90bd1cc49c529292f250c4793d5742b45eb5e1bc25ca702951f1b29388f0fe33cb1b0a27a514539350e2b48284a51b23048d09ca9e2b444893a3e5149b86130c1425149c8ad1412646494a304479691b4565150ab14223c52850a8a2a4cd)
(br 181
(k 7 23 0x15e5f4ae8cd2ca8b9532c65243354314f5c433471050a8ab08b91650af42d3d2a21725154114328a565291732b250cbf9af4cc2acb98398af5fcd7866972564a093d2c6584c5ada266514c314f47c1825045a85492e614af2b62be5fc7f0b60af53c3287330a66c2395b15f21ccf061abe2bec2a3e102a1847c8128615e57cb961d27)
(k 8 20 0x27a40847ae222e609510da12e514af0b917a15a579852844cc5153713d2e46487f4c42bc9894f1323643f88f2345a4aa8cf28a504ad86730a5455d09958c29e9988312e5045155f14f54c2bd370c358cc5a4e25254c66c5bd532bc1fd1f06533447c99098a825745e953132478cd8a52fa574c49690deb189ba1645c2d294abe24ebb88f9272664c4a589b53c098b2a5ed792b25090b2ca57c9486526ea2854ca294a4a4d914517a648bb8ac9820baa08a516e284a28579534c4668c907f2f447d152e5430ad0ad26e4c4a98b525223caf0c126c53860a8215e4c8c30c10c12d55d0af8cf186a28c114560455969252454479352f45b4619b23262bc6097d22a2824555d11e284b9033ca11825b4a591526a5e931186ac85c8790ea26416ca998245453d691292b45b85088f2ac4c423c9929c514c333561)))
(br 133
(k 8 22 0xa2826ca529e2aaa0a7a58c5053905aa9e5848d8c51829a8419451741752913324a2b22e4b50b72a45bd3518a29cb686856b27250cc094a968968a509ca8a26653d6113762c26963286174af3245149489994524a2dc478ba4d4a08d918a4b55d0478615392842891716a2a496860a4a5bcaf0af244284472361ac6291a17253c2049488d1824cc508a7294b895a13728414e4b8c9112144388a912219e324b51455b4a5182234bd025cbd31428c539922c29a89f97208c3f8af0e2544a09290b51ac2bc9c94a28e8d82f85e92e324b68891642824dd3f45412ea388e1371acc130c1fc4d44fd292dc438bd14e2342869f87b28450ca514f46c26cc10468572fa4f49696926a1bc529430ca29ca12bccd)
(br 139
(br 176
(k 7 24 0x24e10247cc587528652c6c9594a43655d0af5dcb6855992192264b908124ea082b8538f633c3788f0b9504b497a0b525a648bd2ca47c4a9412fa5a44d8a316e1926c8c11592a447c572da17a25a4c4c92e49a835a521022f4ad0970ae9924d45d2bcc3)
(k 8 27 0x13f324ac8d24d425a15e9c9564fd7753c1d4528528ae668bbb36272a083496530a56c449332be2bcbb88f8e2a184942bc124a55dc4c9421424b4ad94324a1b4b932208a2b49108f8d2a88a793923ea0a8a14311e26c9c84c95e4946c9415147b09a9255ac5e94116f2648f9390f229e548d902bcab53cc10cd1144882946089163c810af324389432342fe50c43a8a2a4648cf0ae1c4b894118249529040afe27ea19711823369497b28e4cc5e55b0ca1cc668870cf4e45c8ad95e2d6af8570bd0ab594649af1064e54f15b3165c4bd9332fe1c46084714250c8d0a793f2a233cbd49427ea7ade2aaa0a4e06c8f218a4b9022d4b88891925d49a9591824a4c30c91432949495926a5bd31))
(br 154
(k 8 31 0x14515517754c325452ba8d82de9894146d5917958ca395b0fe57c58d370a523c54cbb9472be578a19321423289b9562be282488e62825dc9b13111e9f8304a510a2f4a395f5b42d45493d13257c4c4479532fa4f4afa86ba98718753c19c50caf4e4286a2a6613f2fe51ca533619c968a90a2644b88711824a4b191f1452eea1ad649415c989451360da4385d24a0aebe95d0c92624cc928a92fa3d9412522b45eac20650c51cc5e53728e5c49128249454cc114f15c4fd550c50fe8d8969552bc5151f0a94c4c301cc8d98a489252823042693d11213f5ac8f93708f5844c54311f46c1cc7f25a11e6286295a508568b708f3048304c9223a81bcc10a61fc3985095e2b45b8c30ea1d84785e9164549891b106294618b715c2dc41a522662445b9632be11e1ac9891b2be1d4730fe24a948c315e5486089128a54ca391513f584a09310c511a9b91b2accd)
(k 8 26 0x2b41e49985f1121ecaa9222d4294812861324184955908f19a9f9722bc8f8518c88b494a4886115e1bc559d916b224de8acb425d44fd255142e4529b21866482f45c92d245850a9ad63246191f54423ca185126e2a49716b1c41321eccd11b19a6192515a624b291f3042865e56326e2bcb28712be1644b9852aa30c9e91f5042aaa58af33c6242d54302f88b46d532ca6549b9ad2c26743a8c909b28229c6c8a9a36ae8cd028ac21fc578c914a25c9e98613729650cb99752aab0a6627ea3a6214e2f4ae89e98675c999472c662cd796f1361dcb08b705f27eaf8af14127a46ca393f0d64c4a19333040beaf99e08550c4fd9715d614bf8c126215e2f561136362438989862869692e2a62c25e9af2365045395618f2c65bd6117a4f49695f4dd27)))))))
(br 146
(br 150
(k 6 19 0x57c9b137334989a10972644798d1694fc978cf15914f2a4544cd2625785790b0939422f4a88cd565890a79524bc579450ca1e4c30a5ab24c5150cf3462ac478a087b15e508a32d24c57917227e9c949)
(br 90
(br 108
(k 7 25 0x9b5043d85126a282679171023049991b08ba8262c609331125648892723626c5590e2169494309fa3a534448c147cb088e9294c414d19e88a4eaa862c8729246c8b87557c2752f08593f49d3708e90e1dc8b90b26e5c847d3726410e4fc2754d444d38a0abe2e457cd50ea2828d89f87b262948a095529a4c52f2da4f405e5049745c4449892f4744a421d3547c2a452d3102b8faa08992be2048d94d2dcc3)
(k 8 17 0x4751b1312e4469550c12861869aa522746a8a08d51862dc9790218217244abe2824a53715d2c653c9995542c4743e8a09720fa4b93714e26c208cf29e1362e45b8cf2be53c612a4141474408c52be554458d513a5c9422522254514d26250caf89d34e56cc59451aa4dcc48a923e5252713707d0c25788d159304558a7a8214250446a620ad2bc3c8811120fe4d8a4a624e9291522f222421c9916e09e628948fe2522b98613727e93969186604d50274a14fc5595915e4c42ad2f24e3049994547511))
(br 85
(k 8 33 0x60a9e1529f8d50b91022644a8a92a245cd913f4a4a689fa2a32e2e4948d927a5452f15757c4fd4509b0ca4b89e99e0d553c9c9632bc10a08a6094113a30ac69492226bca78305691f4678673322bd1d2be13f0f2b499a222bd8cbab255c2e5330d91822e44fcc5584334578b951425cd511d4a4334990b92ae13288a2a2ae19a564c10b4a9e8898d2525144d4d915733d1711708a5e433c94a6655c58cb909b4544cd6727e3644b952a5866426c5446299ab48379525e4998a34445c8d52524e46ca6e19e13945d4f2be8d812e6c8b904f304aa92f2624f54111145c8d8cf26662d27)
(k 8 26 0x4fc445272ae5a4a894531a28a1526a95e15e5b860ae611a9891f27a0609862bc22449cc106f3345e53f06d25c2b53108f66c2b4b18cd4bc334a7097314a10af2aa0fc6186317a264a693f0f249ca90cd24e41a220da8a91f4dc275491110c14fd1d11d24e30d1b0af2822b4ab8c323a9c833d1d1525543994b29e2243a93118231497828aa69861f4bb95b0be1fc478cf0c34fca18a6a961b4ae8c127a2b4988b722e4749736426257c5798658d29033460a8210236a7e4c4af8609322b2858751172f4b9))))
(br 155
(k 6 24 0x17b21c324890de26c5c88d4c422cad13119c9e8a9060a624795f1322862a2ab8b94a45b5490ad90e518b095714a46ca188d1322b49e89b19a504b691529c26a98a8a27a304a686f292224d94149c92f)
(br 142
(k 8 27 0x4c43645099d122584364711025a860a4e0714a48a8af30e23c4e8c12a42a52f0508d917aa09452924a43387f0b62dc97841a4e5c94d0b52624a45b92a13f2845c8ca182a88a59614e4628b08b51aa2f45296b32e61c8a92f2529686a8a961429c8909d2345142253109895e30c4298929a21c2bc2f16a65c3696d0ca4d4938a5a922f45a45e89d22460ac207d2744287f0e23045e8a510e5a44494525a355850a52e4122122274c317a454a7314254c38b918a518439066485e5992a65f4a892d16b0c665c3fac2514584969451574f4c29492d62dc32a521b22d8a994125a0b94c5615b4584a4b0e35454d4d129129152989330ca2e4c90d949d05)
(k 8 28 0x49cc126656c8a94d0de2545694911b514336bd8b6a9629c5785c94b2dc3794f26654c3f860a6a1822d89aa9a22a468b0a4e988a285295eaf854860a824c84f44aa821943884a527304ad935112524d913126657c9e97d2d650c4c94929e504a28d5252a886082da4e4cc49cd91522c24c48d89b1aa275850b9182ad8989122be3643294f35e27535131514569492840bd49ca5857a9ea086f15529c4494915a45587414041ab69892726653c5e8990da354c395f27e50cb597296816166d3118265ca596922a50cae9511614a4be8bd2da828a79294b44146515125253d17105614a099226297939)))))
(br 98
(br 140
(br 136
(k 8 34 0xa709714e4096510a27e9b95f13e4743b8632665a42487b236304458892464d49119e1452365392319e6689b8ae1325d8a302849b875106668be26e1325fc8598311a9a91b28a5ac9cac61b4448cf0669760a9474cf53c9185392e45c8f0b50bc94e2eec78c90c14dc11e96a9e11eb192214e2dca7953182584678a91065e4cd08b8a254c4f84899e174ad19546c45c2454f16a1ac3b92713e46c9b8bb1a531013c8f13e1823299a2625395613127c4dc264cf23c7303e8c9142224399231568e8cf2f45c41ec4084092e27c264409531521ec8593313e2f91b29c2b87316a6181949195f24e0bd9526617d1d430c5a9324942b8cd4dc4dcbd0a316f4dd4f13145c5e428430c2296e3053f29e57c4f9021452ce57d3f0ee216b79790a353c4faaa0f62a4538b50ce28c7f06718253cab096ae24d4a492509f2641ed592ca28a4dc8d08d53c5e82ad4f4742f50b23c9b)
(br 112
(k 5 13 0x12e4fca78890ae28d4518248c8e8a190213515f48d450e62ac5c8c109710a45ca7a3a3065e4a34e448cc9)
(br 142
(k 7 21 0x16729c5e99916a48c08f364a71720d92dc5cb1ea284193e17d49441851a8aa788b8a310a2dd6107b11e28d6b0a32468f82e4a34c44885088311f2728b89727e53c4698211f2e45105b982186538bd54c2c25499e28eb78b489728e4cc5386c9365bc4f8cf2f228c3286716e558c9)
(k 8 30 0x23629e08da6e574a79321a45b88d033ca294723ca49322a48f93329e5dd4311f5ac244a73353511b2e41f48109948c4d45c99213258464a2e22e42c91860932b2885a7210246c26e98a6a1444d49109914eac84caa214e3588d95a61808f0c6508ab14e664679612ee2c6ad853a9e4cd351521065c85d3344082350b0ba1a47d28a28a8b9510ac9322acd699527228ca29510ee918a89861823a860afa9281026194e11242d4f236324b89592464d4bd01ea7a31611a8580ab1249911a2b45391f5a53522e2b2a28608da1563f8a18ba54450c913340ea5ba6216eb28c31024e42348587b15a19c538b70de4d44b97a4d84c85b15a1dc6099b10648c559472be33c3054f13e286468c90e646ca991f11b4dd27))))
(br 172
(k 8 31 0x3352307f2c43c9395141e4b92c225a988afb1e1bc4793633c978ab12d1721b24d89753c2b64d8b92d42e4c114f46c11e988cd14e1310ae4ec419360f607755ccd0a95fc9f18f1bc4c56109f2d45d84d94e53c4b89d91242c61825c9b2be51861a5e888535572da29c518d91865fc9794f2ba2f44b935544222bfa4e29e8d8919722463645ea721232e42e4d94f5370a72468ea4a1722ad150cba22152668651226a48594f13a2e4a9935236614b093d22aa18c9)
(br 146
(br 136
(k 8 31 0x2160cf63c33d2d53cbc89d2862622ae6697927e2e25849a93f2fa60caf94d0ab4ec19cbb09f16c4c52d216b48608a11b4264334a94cc6654513128d37097a763045b860a861f4678b212d156b4aaa15627c890669422ec3e89d2aa2244dcab49c23c5594f0da5549888129c5e54909f3644dc364a30bd4b497099050ad22649793f169514dc8890a29b9892f26a4a497d1b20549365553711218cb387f16e4fc978cf17623c8313f25d230811322ec568a30d21243989d1625245486b30c1a4558a90fa2c22b83b8cf182a784ea8617c2ec8114e5a85152314f2ad1d)
(k 8 23 0x28a2d45594d24e50c9b87d14f0c32f29b9490c33648b87d13a2e416a8f95b14e8e88f91b62423ec4a8a988a68b52b6684535370fa45c6c8b9292625612fa03b18347cb39bb27633c9e96118625c2e54f474338a726e50d390d957c48c5a93214d23555052cab0a922e91a725e866d1f1632a42a49c93d29a2f53713a29a2f4ab13929c33855abe45ca194f13555448d511235244749a94329ebe8455315844d4995c42462e531152262618450fa29a6697d13b2f447d4f2862349b9512164bd2d))
(k 8 31 0x9aa6209f0f65b8c10772ac358831722a45a44e91265c25a9c93f12e2acad93603c949384b70a25bc3b8890fa23e998a9146918a691f2d42d4418a136413e9caf20b11562e4619c21c23f8bb09393325aad94d16a304588731565b8a69362724b4a38bb22a2ac9d89759c678a95844b48f0b511a1422d4c49392c25b92d18645d3102acc13846c88f12e4c54f12f23e4b46c95126233c4b8b492d27e25c913245346091519e53c4b94514528c304ab0c12245c85ca460d2cb8a927e36448d31176136478854f41469c97d2a254ca4931142292668a48be1f44889697253c548c90b74fc3851511e25c6c8ab29d1d1314dc4c8ad28642c8d911))))
(br 136
(k 1 0 0x0)
(br 138
(k 7 40 0x3344fc15f335631822ec428a311e2beb393f2a65ac578710cd325434a45698b15f4f462d5b28e30c969391472362b49c95d4c415aa199d27a574529650da186184bf88b2d21b49691b4c4858bd19229cc59394dc70a3226238492aee236b691709ba4a2446a91b2da91898a3e4bcb91624749d957)
(br 155
(k 8 36 0x54c18248cd790b4a46bc5aa822fe9fa4a216b28086919328d8928f208548ca50a52b448ca0a7224a4a48597a09293e136a0a464fcb09530a54e4a104a5652b260941236988215232624a4c91651824c4a3850529494a995d50d1908ca8258458953141192989432368f97255ca680d69e8a711923cad8af27e5d4bc96129228c4ccbd1392c24fd4515d19a49d4113a10a3e972544aa87b1614c426246cb947c23c8f88755c47c38a9a4a42ae2e455947266534c10519729c89c93a1f44588f932272a789894e132468b51452f44cd0b1765242251b25256827cac84199a5145149915d62c2449f88b26215c4296f49c3344087d176578519925b44e8af97a15a529721828d86f15f47ca6a862722f48d8c11121ec988cd0da55c4e88d15a50a0a15a2d49714d4ec47d3510b2362c49a93b0f625ca69254b46a92f)
(br 140
(br 80
(br 68
(k 1 0 0x0)
(br 86
(k 2 2 0x51543)
(br 154
(k 2 2 0x47539)
(br 91
(k 6 30 0x56cb18c115652c92848b165bc99a3a1f4a988ea0a51c5a56114128e54d430d22644e50b0755641cc5189b2f43048f87d2b2918e11230a530482a6227a48d1b2e44fc8ea5a234678bb)
(k 8 36 0x1322f46494120a24a8e860a6213e52851a4613f1825184f13e43972146a986f09b2bc14524a5e94b08649c3c89510a2049685eac2234358be146368c90c920c3b93114a28660870aa61bc324af4e42e4ab05f2ec4b51b2d6051a3a414192a7a863347097222e5289eade27a989230a3192a291b0a68f85d85044fcd92865c90b11a1bca30bb4941026495e1b25a85c97a3345591b29c4b8cf12520a20413e3a8a90d22051d13f2ec968a0a722345e87f28a0ea23e5844896f2b2514a1a7e54c858af11a22c3794617d2e26644896b4f45654b13f634b088e9595442f54313e54c23a60a8e22c7097911ab485e9252a65bc55a462468d81d51d27226c3788b1521446691b4c428c505250de2445791b29c13d26c4597224c2d9450fe164488cd15e29ca50be925102384a18912e4a29311161bc5396113d46c5488d3644b8cf23c2f47b)))))
(br 143
(br 154
(k 1 1 0xc3)
(br 145
(k 5 13 0x11d0cca3a609452be182708a293228c18627cb92b45e86f16523a6488d)
(br 86
(k 6 18 0x13f22e6091b0da5c85d85c843a36618af12750c19a521bc1868d94327c5b88d8693349c8d910522e30c9c9321454a4608e127245c618912940f28297a2c23d88d)
(br 61
(k 3 7 0x183304999532b6b08c9)
(br 176
(k 8 29 0x4fc2daa08a0a525444c9551335744cccd27e27e8297219313e4fcb91322bc8f19302f5ad4f13f2f4c113f50c4e4a70a79532862649f9821069492d17a324af9462528d860b0a5140a34a4479722ecb88911524142821f4458af14e194b78b51465c9333425c4b2951176296a79794749685107d46c4a4d90609726685c99298852d4926653ca99851534c46c8bb2a25546696d17a324af9052e21c25b53f28a2628d9432242a653ca4a3a49caa97d25a30c6685b97a57c2e50516527e36498979504574992865148daee20a2664e4a58a7282634458a90c12eca88651925e51d17a1366697d2be1392e4a497d17ab292d28a50d5b)
(k 8 30 0xca98317a5183f31ea793d33649cb794b2fa2fa9f860a6623cba829cadae652c474c326660cb711d11e56c6486b0dab58a594f17a272649415943e89396a26457543145112af88294531e21c6492d2be4cc2ba8da4e5449894b16ea98644989af0b3982ae89899a64ca49432be8d8af99b13260c5e88b15e26cd788914e59c6185b49cc3823ad63249f91d4a4304e1028c64ae69f94511d2dca598b0e222470999038ad2335431654c44748296f252244a098228a5a95b45cb9))))))
(br 100
(k 6 24 0x2da26253836906474a32e446c911522344e40b98d08652c378570e64a45583510a50c8905ca864a8948ee1643e86b24605e8cd224969722949a87b11a1f49193233c4b8c1)
(br 103
(k 1 0 0x0)
(br 86
(k 8 35 0xc30b91292ca52cb394722e674a98892bab1860a9e2f4458a53840f6608bd14f2e53d09f9c25385ca662cab68bb0ae98222ca38830c12e457c9b49c304b392e24e384a594f26620ca388713e25ca89495dc10549cb92ba23cc096d2922bca796f139584a8ab614f4e50b0811533844f88d0f625cd09331321845a85ea161726c9510b958461a8a2163845a8974b408a27a7084f8665b4ae95b0b945c64cc30af59c3d98226645ca886f116514b683b9869c813661a724a57104f99335a544b687b312608a51864a5471432ec45c2e4c315225c5a8910f65389c91a988af90b18651c5e885a9e8d842c29d291821bc3d91750c4c91b3341c25ca461c24a4184cd0d954c468828f620a5e8948cd42c56d2323625c5d96e2862f461a4a25223c919772da2d44f87315620d35)
(br 161
(k 8 26 0x31a94860ade5f44285b26649ca28d916a4e4a98184c12c64c454cbb95f1164fca78450228d28b89e94628292860a16418448a7982204b8959262244790a30a79829e86528a1d46d15f13d23c4f8af2ec26c949410fe0da538670b61822bc8506d23cae93d0d21c48d92533415f2ba4f9822ec9290b2d41f4e12e44a52d0384a31122d53f1293049391b08f136529252f420c24e9e96a4cc9288b14a45c3687909496e22ca78af10a54c2d88f3845387d2162ec2e4cd25a4a84f4a293925a4d92e234106182858bb99a57424458c4e483305051c2106528712e442c6d1294b43d88d0892f44b9322a63344b93110622535)
(br 173
(k 7 21 0x35a7e57c8594729e5841069f88b13262c26d4b30e2e29991e24e7081b2d78892ce92a2e083304a505048f4947d16511e5c4a39592a6384a0aaa2721f49697519a2941e44fd39475310828bd2823f89f1821dc1f89291e2ecb78af48c5541852508f30452ad62aa05d26cc11764b4b52e446897)
(br 74
(k 5 15 0x8f1c22ec858618fe11e5786713e11e3849192d2164c8d096e5c8a70b93349491b)
(br 75
(k 4 10 0x2445e87f14e20ca29362944c96b)
(br 102
(k 5 24 0x23c13f28a57ca0a4a5c90526a2f4988c32a61825497753c3385c96e2448d89f11a1ec918a5)
(k 8 36 0x2fe4e4a7883296244a49350bd4fc4c92d5849392328a54cb589c8b593e1fca3953053a72999252be0619772c69288f262564c79172a65389f16a21c60a7e42c23c4e49982cea089123c3596b14620cb78b38ae54cb29561945a85d3044c84794e49c96822e504c689b23c4c8c3216be94525a5bca99594fc28d7709289b0fe514449512c25c45da3a61c6194b13257cac92d24e54cb297762c18282aaa08f17662cbb8c32be9287916a594828fa2727088e86c8912c29f97715124a5197a0a39534749e9820e4328b51525dc6185a936564a08a74c54f082a7e264ac9292d627c5796f2be49ca388e98214e1b49fa2e42cb70d948cb90a992929d1b04ccc127e20ca2927584a996b1ec0ab236a784e54f28cb914e1f44887b0a726411e29c9885f2e4518a21c414e4fd672de5b89f05b9723c8bb15e30c9a85916a234a5)))))))))))
(br 142
(k 8 31 0x4a4a08ab13a2a5610b71313048f88f0ab53c23c558b526c23e4da465c84a4c11dc48826c21a622a43b94929e1bc23c28cb70de234488b5162254c11632ac3045155c0a647cc129e48c57ab607f1b465019cb488f0e220cd29726446e4b4a5e6088d12a21c3289113a5e4890af25c2c4448b712a59c328972462d4a289d1ec1463894f26655c5594513a194918954f420455cb928a49cad94e1825bc9d9c714e5b4a48ab2a616f2c49d28a56d4d0c12c22ac09a4148f224b595b0ca5144e8c32f22920795bc3388125e0ec968e25b99a3422acc986f11a1dcc28a71122442ad4f2ee56c2487f0b621c4f8609522c4bc89d1461ec4b94d19a428578b90b726cbd0bd2921e4a09612da28c5c97916a08f1ed5b13d25c4293928429c9195735265ca796f23e224a685093b2a26a42f93328a3041e52316b53c3d99710a47d2f0fa194c9)
(k 8 28 0x1312e44fc2bd234e4ac87d11a54ca896b0e623e6685f12e22426223c418b72b42b4a712a28c5596d2b2a6898a862942b46693912e294519590fa614a192312a4c85b96a2842e4d907d1174c4c908fa9a574be8952de54ca188d24e2de186b08ab17249c4f95a6082e46696e3049ca82136584669431925aca788911e29d4916128a2ac5389d0c11569c85596e5ac3051f0ad50cac9491572a45284d9b22d43e8a14f454c66945172324a1a6627245cb693d14250d2d))))))))))))⟩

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

theorem result : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1.H2 := by
  intro c p hlo hhi hc hr hb hs h3 h16
  have h1 : 110 ≤ p := hlo
  have h2 : p ≤ 110 := hhi
  have hp : p = 109 + 1 := by omega
  subst hp
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl | rfl
  · exact one_case (by decide) closedAll.1 (fact_or (redAt hr) (redAt (p := 111) (hq (112, 0) (by decide)))) (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (blueAt hb) (blueAt (p := 117) (hq (118, 1) (by decide)))) (blueAt (p := 115) (hq (116, 1) (by decide)))) (blueAt (p := 116) (hq (117, 1) (by decide)))) (blueAt (p := 104) (hq (105, 1) (by decide)))) (blueAt (p := 101) (hq (102, 1) (by decide)))) (blueAt (p := 98) (hq (99, 1) (by decide)))) hs h3 h16
  · exact one_case (by decide) closedAll.2.1 (fact_or (fact_or (redAt hr) (redAt (p := 129) (hq (130, 0) (by decide)))) (redAt (p := 131) (hq (132, 0) (by decide)))) (fact_or (fact_or (fact_or (blueAt hb) (blueAt (p := 117) (hq (118, 1) (by decide)))) (blueAt (p := 115) (hq (116, 1) (by decide)))) (blueAt (p := 111) (hq (112, 1) (by decide)))) hs h3 h16
  · exact one_case (by decide) closedAll.2.2.1 (fact_or (fact_or (redAt hr) (redAt (p := 129) (hq (130, 0) (by decide)))) (redAt (p := 116) (hq (117, 0) (by decide)))) (fact_or (fact_or (fact_or (fact_or (blueAt hb) (blueAt (p := 117) (hq (118, 1) (by decide)))) (blueAt (p := 115) (hq (116, 1) (by decide)))) (blueAt (p := 111) (hq (112, 1) (by decide)))) (blueAt (p := 131) (hq (132, 1) (by decide)))) hs h3 h16
  · exact one_case (by decide) closedAll.2.2.2.1 (fact_or (fact_or (redAt hr) (redAt (p := 129) (hq (130, 0) (by decide)))) (redAt (p := 95) (hq (96, 0) (by decide)))) (fact_or (fact_or (fact_or (fact_or (fact_or (blueAt hb) (blueAt (p := 117) (hq (118, 1) (by decide)))) (blueAt (p := 115) (hq (116, 1) (by decide)))) (blueAt (p := 111) (hq (112, 1) (by decide)))) (blueAt (p := 131) (hq (132, 1) (by decide)))) (blueAt (p := 116) (hq (117, 1) (by decide)))) hs h3 h16
  · exact one_case (by decide) closedAll.2.2.2.2 (fact_or (fact_or (redAt hr) (redAt (p := 129) (hq (130, 0) (by decide)))) (redAt (p := 114) (hq (115, 0) (by decide)))) (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (blueAt hb) (blueAt (p := 117) (hq (118, 1) (by decide)))) (blueAt (p := 115) (hq (116, 1) (by decide)))) (blueAt (p := 111) (hq (112, 1) (by decide)))) (blueAt (p := 131) (hq (132, 1) (by decide)))) (blueAt (p := 116) (hq (117, 1) (by decide)))) (blueAt (p := 95) (hq (96, 1) (by decide)))) hs h3 h16

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1.H2 :=
  OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2.result
