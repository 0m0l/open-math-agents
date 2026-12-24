import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Branching certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R2.H4.R1.H4.R1.H3.R1.H4.R1.H1.R1.H4.R1.H1`: the innermost unequal reflection pair
is p = 111, the pairs inside p are folded, and the colouring extends one of 3 listed group(s) of fixed cells.

The lane-parallel unit propagation checker on `Nat` bitmasks (`step`, `advance`, `splitLanes`,
`reject3`) and its soundness proof are adapted from the merged `Green14.W_3_15` certificates by
Michael Siebert, from 218 cells and 15 blue terms to 238 cells and 16 blue terms.
The reflection step (`foldM`) reverses every lane.
-/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1_H1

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
    ClosedState 111 238 ((Nat.lor (Nat.shiftLeft 1 110) (Nat.shiftLeft 1 115)), (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.shiftLeft 1 127) (Nat.shiftLeft 1 118)) (Nat.shiftLeft 1 116)) (Nat.shiftLeft 1 112)) (Nat.shiftLeft 1 130)) (Nat.shiftLeft 1 106)) (Nat.shiftLeft 1 136)) (Nat.shiftLeft 1 100)) (Nat.shiftLeft 1 133))) ∧
    ClosedState 111 238 ((Nat.lor (Nat.shiftLeft 1 110) (Nat.shiftLeft 1 117)), (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.shiftLeft 1 127) (Nat.shiftLeft 1 118)) (Nat.shiftLeft 1 116)) (Nat.shiftLeft 1 112)) (Nat.shiftLeft 1 130)) (Nat.shiftLeft 1 106)) (Nat.shiftLeft 1 136)) (Nat.shiftLeft 1 100)) (Nat.shiftLeft 1 115))) ∧
    ClosedState 111 238 ((Nat.lor (Nat.lor (Nat.shiftLeft 1 110) (Nat.shiftLeft 1 113)) (Nat.shiftLeft 1 97)), (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.shiftLeft 1 127) (Nat.shiftLeft 1 118)) (Nat.shiftLeft 1 116)) (Nat.shiftLeft 1 112)) (Nat.shiftLeft 1 130)) (Nat.shiftLeft 1 106)) (Nat.shiftLeft 1 136)) (Nat.shiftLeft 1 100)) (Nat.shiftLeft 1 115)) (Nat.shiftLeft 1 117))) :=
⟨(br 137
(br 102
(br 148
(br 88
(br 114
(k 4 6 0x8d8bca4a2a22384e8992bca191f)
(br 141
(k 7 18 0x908994acbc96f23e23c1b9551451326f54705d49456c2dc3a85b9b62be839a25bc51c6f09955436c8f12b49471aae12119c4ad552d41326d8d11c647c9a8751862d89586d95f067484548d151c9799619d4846d8d126a32c2bd2b08f1dc3784789724a174550a91a24ad071674bd33054caf25e47c8316a30c4992528c22c9a8a293a25c9989b1464acad)
(br 149
(k 5 14 0x125107344cc95e5ec408ad1524849988c99615e0579162b4b727a5545091755c9993519ea594d)
(br 146
(k 3 4 0x5693316f26652caf)
(br 165
(k 4 9 0x2ae568ab890890a4e65a8e47c678a395e24251935)
(br 147
(k 7 21 0xb71b64f83e8689472a653d4315228eb0877153264cb0cb2a6a681fcdb2fe484679331c622c5590628e504bf8cb2f697832c9f2a63586d9422a68f85a855ccb48499953332164b694d1324bd5505a841a8625d211162bca68b725e478aaa2e0cb664a999125e5848a89b0fe4cca084e88b22a1563f9332045195a32234535)
(k 8 24 0x16a3444c90709b30647ca396e17b28cc590729e4ec1564f9a22a47195b28e13a1d4969b61b628628e9d88d15662c5090714719c71a424b91712115e2a45a83fa0e45ca996328e38c8f01697f27caa87522e1724b932ab8688b19b69788386d8484b709936c9f26e24236d470834bd570978d12bc518ea8a8b18d10db25c6191725ea6808d55caf99b2b6454a6956aa93b1a224c6d883ac610697a660558674849689b26a83851ac611e6d8479331a2978344592f628c9922e2c6a685f4ab27d6f05d25a4d48a83f9550f22748398d28e0d42494f25e63c8b89922a4d45494d11a9987332c1172052d2ae2dcad)))))))
(br 104
(br 114
(k 5 18 0x1369285929e1f4938c723e46c5f8551025449a89515226a4689f)
(br 73
(k 7 19 0x2653924a26c12e06e8f84ba5e5b8a11b616e6186f0671422d49b46c1d4484a39332be08c3e93516a8d8a92bc4549f09b04f10a8d9150de2fc0ba578d627c1dd250770d42145308da863388da3e25e998a131c27c3a82b96e30c234bf29619c235390d62645a9960532348a8469025184c89f1362d45f8ab2ce30c6588115e52c8f8a30674e52d)
(br 78
(k 7 26 0x9c8338a3234bf24647c548db0a21d44cd472ce1ac4b89b090a8e26a29612c96969164358972ca36c4da724944586111216149c8109f48c12c9a87d1b6584919526589a86f1b64bc54c4ca8e6183984b9863d89a9254ac14631cab152508518812140750e46188d9b64c8951064945089b10a5788384f93228cb9)
(k 8 32 0x19c3f8a913e4a82dcaf2ce266a39320fa9582bc991961aca88a9a4e2c84fa4a2565a8a104093e51893a3e50c0b715e4c8a9136534a894316a2847f4e40ea584508a32564e47f48428c3a8c228e8d8938992349a83f84e52d22a51c309510966343d8a392a0fa958abad22ae3f83a93e146849212965b89c91b2da694cc90922a544c592126a634bf96322e2864a8a30fa1468f94b49c28c5518e1390a319c2896e4cc5c89f23416e8d8a324a1eca893518e4ac3e89f10245824e6da7227c4b88d18e1472bc50d3925e454968579321724f8812dc2652525607d15e4b44c96e28d1b12f30c9b0a30ce5082dcdb12e254690a32360fe9396f0ea25427c6b18e4cccb05ba565a89d88d9964cc5c87b2a489))))
(br 80
(k 7 24 0x2a46d9150a21744b9262ac23caf0af30c5a89b04991e30c4592520441c9f08d8814846d90a126102618cf13e26c8a87f24e4bc928ce10218e10657857a122a4a0a422d45c94610627c3e8611864c892a2e2724d4a68c724a2652b055957296a996728a4541c85d15e2246193928e48c288174ab1a4534932365c49a92b09f36cad)
(br 92
(k 8 25 0x24e13e9082c9412661b4a78b512e494338499212664191713e2b4c708b95a41c9299e14131c8b9271dc2bc9911b4ac09e6389f24249d3504089096e498692a427c8d899266728938cf08126a49d1723647c5488d917484484b72ac18e2a4a68b510a2648912623c2ad1b12f4cc30823c8128224cad1211272049b084a42144188a924a0c2349172824e8a8849a424bc188450da494549412bcdb12108924a2b4810ca23e5587b0b22d4188451522744c840a6a518e3)
(br 168
(k 7 28 0x4f8a696e0f69a8672a43c9712561369c8e52344289c8ea2b405b92633c21083274b387526a395610de1ac8f9a90521644a88911607193e8488f1464d45f91f30e26c678ab16e568852041354b48a84aa4238ca9090ac22b50913339495841c6591a1a8408b225e8f8850849122e87553c15299a320a90c714336cad352164812560d49c94d0ba5a84f8e5494147424c70f22dc3387522a4b4cc97d2425849a92b23236cc3050c8142541)
(br 84
(k 7 26 0x13212d1842b4c705b902418568fe23661c9b8ce08b24d355841a40ad2ca8498e5145194b26a40ae226a8c841af216424c35020cdb26a1ec5189b1561f433ac21645a89215a8f8658ab2367281248123431c6d93d11a594891334ac9c8aa82869c8821246f07247c1647d25a0824e979089144584810558fa338658bf2364589c88a10630849a121611a4350a313932c3e8b73122047f09c8ce5a8aaa5690823cad1ca4bd171671caa68e3)
(k 8 32 0x22a38ca18ab13eb08a297124a50cc096925aa095713a6d95525652c9c8e514631c5a921071b5245c0a19272b4418db0812dca994b265411461b42c98116a4e4189a9704148c7016e938670994e5412666d832cad0cb2051708112a2a66195b11645c938e308e33c6d88f15e24ca698e102518504ad22e36c9c96a6946b4aa97d1b60c45a8812e22a82aa408952b49294d1848904c8950ea2048926cbc83686d95726430b2213a9088d0f20ce38c6789d28620c274b717e28c468ad18e485611ca84935)))))))
(br 88
(br 178
(k 5 21 0x8aa824bc8f9a258c454a592b2865e4ae94d172a39451524cc8b85ca6a4f4aa89115a3948791b)
(br 140
(k 7 26 0xb09473124949d8c316e5fc5697121e33d3524628ea892b25e49c59c514519531261f5252764cc6597128624a9a8cf25e5844c8ad5044b493a9a0cf50d5b1272668b8e312518507d27cb89b12de5ec6598b55c2c8631411dc5496121e4ad15051448a6a116958990af30c4845d51c7194322a8d8b092d14128e25c3296f2b64cd271c64544aca0a4a1564ccb88b922a5684944c94d06e25c2d8a2afe242b79330ba4bd470de38c5ed1546cdb)
(br 76
(k 6 23 0x28e93ad250cbc9991724cd4125a0d14b48f94d26652c93985172b18912aa45c5695d0d14ac2c90f236394468a9)
(br 60
(k 3 6 0x13e6597d22a2bcd1)
(br 86
(k 2 3 0x8927d69)
(br 84
(k 6 21 0x959564d47192d10723652cad92b1ca2ae4f5471224ec9691629e4ed511510e237836d6115699822c9d90f5ad1509086f332625350c226ca992322a2492f11526a664c491f092688b509d9a2a6917)
(br 176
(k 6 17 0x8d92520e2dcab92f29a0ca4d4d12da266a08cb1163044849695b29a28e92890a6633c691251221a49795b26653460a1e16e8a8e5)
(k 8 28 0x2ac9f07124e48c3e91f25e31692840a2a2d29b8a0a8a5b8c4afa24e6585b87d28647d350cb4ccd12aa3948785a8a31968d844868a6a554878e524abc89111e22e4ac8a8a31434ccab8490623124098206916e2ae286659251362dca895519e9384bb3a18250c679254cc3050f15e28d6913321e167204bc87355c26ec484093e4cd4305d27626a22cc146c43c4f92729655c46d8922e0e6a09692569289989aa6ed8819c4550f33248ca09550fa16c4989f204378b515f2dc6648b2d2244998af1573626d8cf0cb45c8f1c6448a18a095114511ea38914943a85bafa24a2482286125643caa8a30de28299899afa33c9d8ba16e688a1a4628e8d8a590f2362dd3522e5ca4210f4f49b8af13e22ca59572565b4199224b6a4221e4f8db2569a85c5890929193b25e15e4cd1709121e5b49595b2662e8999891725a57d09daa28a8b193353507))))))))
(br 140
(k 6 25 0x5049989f1222dcb88bf14645c2824849d8c74cc4698931a5c4a697221e2564c99e02c6498c309d43d352724dc8d86d25613e558a09163a8e52ae9992316e454a698222a31cb89432f21e44e9211824cd092a2266548e3)
(br 154
(k 8 24 0x4e49f1ca45c468951b630cd4a660751b62dc619411ca51463a728f8b48c25c42753d12720454850d170bc8892043893a6642a50f0ba624186ca94717e36ca09250b957c8b8ab099a3654a3e0ab3048f9890c150d6903b982136409222e222d390b727a09e5c8c307d2ac3d9171171d445d8923521046a663c82044a88d11231c61a660fe8f8db0ab27c4d858c8128c1fca90ab13e4f490996152b886585c8ab15e22451a662a4d29230c14f4b48b0ae22049d12119628d4111741c182908d224e5b9a210261caa89125645ca18792c62bc9690f29a4bc3790733c41c2ac41ccf23e11a5184098618e33caf10766448a4253497854939344a08ad182508e3)
(k 8 33 0xe313e33c728c722e848b712f344928638d124a4cc7291725638c285550a11a24c9912c2469451221391ca4949991a5145b97d25aa88c113a45440921027c518a10d14b454d272668a82dd391ac4794315f0d12dca1ace5545c95d13905b93e84a3e2b421299a2e1b61a2ab8ad22e2bcad8930d152d2506895d27c8b96326652d3d10907f49c5c95d26e47c47d39266a384ea56212678e326463951242060a4e5e4cc84cac650c49c8f94609949c9d07d28624859d633529685b98e1a4d10a34845a8a114724e5c849cb9122678e30b928e3442a8711216e450896a5e242d4a660b72661a42489d116245210b93048b8db28a5d4c48992c24bc65aaa24a56828c9d17e2d44189093311e7044d8b7342254ad9652a227c209562e4b395d2a65844ccdb18e2842dd2f1172b431c93860a425f4b39532f62a6498aa9b625ea39a911652d1f0c725e8a8e3147266544b399e0c72b5714244952b20541)))))
(br 99
(br 96
(br 94
(br 81
(k 5 14 0x8aaa6808812424e410235a6a2724d4751095044d5271095341d4790b74ec424a9)
(br 160
(k 6 20 0x4e450c9291712a5644f89ea664494515a30e49d0923a13e1cc459213565acbf93b15a52c47c6255525e4485ba722a215a8c8690fa0ba4499613e54d7b23a212b885084488128e47551232425674541fc5ad274d432c61)
(k 8 28 0x8a89112e23cc489525e1cc308b52f2424bd890897a7252c8a890890aa261a022a299880ada1e44cca911524293854458d5951c6185792a156408a916e1cc9c8a3a3623d190ac8890ea3e8a12e21ac4a88f0f2458a3919534584545151152dc4088aa564948d90f1ca1851d0ac8fe2965641fdb30c2a388f1221164a89f1592a442461a9a1568e92747c2dc4890f13e18c4e4548912f643cbf90913e8a88f0c2254565194ec4249397b12752c9d92b23a13e5484b11629a12c939252765151911e1851704189c8a11fc45951069244ab27a23c578559272b44089515d15e4746193b256272a595b08b1b4c095129a4bc0fe61a362e656440a4a45c1dc80a662f230d3d21e3948909712a43c9288f29a4bc4f8b727646c2ac6b4644cca90f2185350808fa1643483928a5442596107d4e445d1909722c3c86124a2665684f8ad0e64943c8a95645a893a122543168c93b05d5449387d16a1528ea2a204cb)))
(br 142
(k 8 28 0xa594f12f07d0ab4e5354cc45d891862364083faf61868a89a91534421e9ca862a24d4c19712f656c9689325622c5a9172d64bcb094d0a24cc0d23f935565010aca2a8f8a1a820a193518c9322e344a097127621c8f972011235831276b88c32423a85d0d146ca387f0b89a255a2a2d436822d0105fc8790125e449a2214225212aa5845aa2ac488a8922029a880a562024b4590c392145487ab2202b494d1725b84ccab25e55c4f9431164eca694118621c5b92d2028c85591711228c8c8b310f24ca9)
(br 64
(br 104
(k 5 17 0x394939792360d4ab9433325845985197245c3e8590d224a8a909)
(br 184
(k 6 19 0x16e22a24c4e8cb25658ca5847d211ca4bc478610fa9a97515a16e8487f2241596108f912ac8619412e4368a9)
(k 8 27 0x4ec1574543ea3246cb084d2acbd8c30d205fa8246c478534cc2698318b2d68a8c316a908aa89f2dc2dc564ab0da135890ab0938a59565ecbca2aa0b2a3123a82b53521c49c4bc8945c57422d7f2f64bc51d671964848b88cac625eada1211911b4853321255c438b75b42ac59d0915a394575272de5ecad849d331aca59890e55648791b10e16c9da8622e16ec485584fa5a2fcad93b26e24c97917424a5845cbf4cc958998e511e1b4979814d4aca7a1263c8a09720b74843f82e4a09852da2babca42274a289dab21fc28eae8e549446c793021853529645415d2965587f26a51c45a8246d2725e8f88f8b6a665489289a88705b8ab47c998635e43f849312909831352748a82c6bf94b25624a56a82ac8a18cb2b25848dafa10e2ad1911931247c658b52b246d2f11b23e4553b0f22a551)))
(br 160
(k 5 17 0xb494b09d23eb592731222c3692f2c260423e4ea7224a4e4b8aa25ec958b49962669695b)
(br 184
(k 7 25 0xa195b296534c895d6653936a40423e558b305a4044e4494892765089c8c230c4f1011f42de90afa2545692d2c20aa5c8b486188dae69c8fe07212cb08b315e254808ca13d2022e4aa88f1264487d1425a4b70c48e52256d0519122e4578910724f43faf223e4dca389f29e184ad93b1962d24b89caf223e9694b053d2130227cb09729e9171011f4b688b18b14622c912744052b)
(k 8 21 0x2723893a9d8cb18925a498551556548b83890e1a22444391711615a6589c9864ad6913b13e534248b910eb0813d2129a4e44588e13e9384849ca663f8348b484889d24e9c95512e9987d0ca4ac1334e5b9544c48ad0925582bca69224eca886509e27230c212564f4c489d9721a2caa8e07f24c4787d09e1943588b196254568b310e624938711392745116e0ab27645c9e8908fe1c8498aa22c4b845d991225e4a68d209d2e4490b90842e42a8a21a74e56d07f1e40fa55a4e0fe302388ca0ab684939890388730fa55a723444cd6d092156328c30d15e4108b915a4489c8b92dd1f06895d4cca98b70ca1f4b089d10e1512ac998ad146554ae872a9a2dc89166156224a691634e0e44f92f2c25e5990e52424ac939991e44847289d2c24ccb68216544e4610a69128b80e4891244e45583930d01))))))
(br 101
(br 104
(k 8 26 0x2cc072234ab3125c4a6a722664493d12a9a85d102164349092ea2d44b416a97a0251c9591b0924cc4049c85f2da4aca39560e29085d49b1a49282fd212345984ea4e0bf276534ae92d4cc9e9590713953507113329e559125284853316a14a8085d0fe5643488150436880a3a27226a17e4ec9790f3069993d13e21424d1729a52887ae21bc3f9890d218c28880a3a5485594d2824d4b70a91261d515059c4393a454bc9561bc348a192a11a4289b0a912a27cbf04f8ab2742a4691f43945d084843a7252c8a8732ac4d8e51122147509d24e46c9086914b51c6b09993a2143490107e734db84ea5e598b396a22a2343a8bf16640440a3a034a2a8e88d8ae2149688121249c9c8308ea10a808b32dd29)
(br 128
(br 84
(k 7 26 0x4a52f22e52c15dbf2de64c8c9512ce5c4715451094ccae92b28e1292f44293948413e8b92938c2f4559172a249cb08ad28a0ab4cc7f4d41bc949261351c65ea1e0ae1544996b3161e44bca52ba51c9a884a8a5a4a592b10a5d4a8a9a1354cc45d4f1554a4214b54742525596b25e60c198930c61844a51705204f4d44296b2ea574a896d14a55c8121e4e83f863286424ab822481114a892721e5352d021855171424bd08a4cc968930ce27515)
(br 142
(k 5 21 0x2524b45696a22c5f92f29a5aca09171361d4348a313e27a4ac3097922e534a09432525e84894a4cc9a919)
(br 72
(k 7 21 0xad0a51c41c4ab14124cd09470378e29a87d0bf11c45c5596a1b45049a8c61543f8528e55344f8388ea12f5043f8ae85652c45445a8e4844e53513953449d1725622a4d484a661541bc478978ab13e0de4785f1ac4b87f18b2b4a68e3464bd09794a5044b9572ce1b4ae89f2421d43f8630fa4ac9a845a2a6d81f4174472565e8db1024d43494d1262b49b04088749c8a93926a1d49d)
(br 52
(k 7 25 0x34a29a9c8c21b442830aba624485351091c4294e509f45427c391264482c8448d62a817aa18a512644877116674bca321122dc3b9360d4238528bd02a4cc3691e2cc12711651c9596b2324e96e52c9987922e2cc3690f2ea0d6184bd26a3945684eaba14a2745b9592d658cb89532ce4a4e485eabaa082dc9d0a61bc328550da0d44286108a17459941514810bd13a2b4bf)
(k 8 28 0xe24bcc592113543c4bd6f12f49c53c878931164e51909d27c0548f0b526c4e4db2942a8630fe0610e29c8ab11e21c729150fe09ca125b92e18c3949b09b1b40c25290962c2ac4d8ba1ca2dd4d0a52b44cc3e93e5e85cd0915a1545189313e1e44292d0a225e3a89d4a4891660a55642e8544a51ca52ca2aca24e24e4bd731461bc108313624f4ac92d25652ca8a820bf6745185525a15cb68db0623943087923226c599894a409714a388b53260e29985d4243087928e52c5f4528b54842957521e2527295128a25a8cac213a13a5584e8aa1cc439892ea28c4d88f12445c96aba1295853506d0d61541aca322e2de3092b26a51ca5851a6643c38826ca3394184a51750da2acb52f450c4e825cb51c44f8a306b13e28ca50a523c3084e8fa0c22e85a8b244824e5582790e2f5431662943089b2b450c4e8ac8e525a5294121481)))))
(br 113
(k 7 19 0xa892f1394a417e9c88ea525bcc094f22e494b506d4dc9e894a824d48c88d11b2725bca78b54cc4a48b9252324d43798117e5045193311a27d4514708f27c4b8a311a59ca09830d61648b89110e4752112f1472a43c8890fa2429c85493623a5a88e96e122528468b224a5685aa821d4bd)
(k 8 29 0x22472a2a49c4f8b3266a89432aa514969250d26048b87129a0e51525692b08915a21c5f8a311623c4a89f0e25e8548a24744288a91a16a348754a410945495aa2624be94129a4d48e8691668c81651521844b8db4248110a49472a524d48787527445c8a88a93e2f48e92d29a43d6101524487523694aa21a4408f207f2825f43a88aa665750925645ca693513a488102948b72a4928a891d0ea5051526a4983948b8a923249c4d8b72ba54d092944a42a436d512fa2dc27d4124a50c1ca44a520d24e9590ad1ca21c4f8e22b28b8125684892ca514a0a521d4ce835312584c586d2ea43c489028481bca924c4548d12951c8e94d26a2957104f94121e4e422529424a38e52e24ac8e9354f40e21514a45a90f16e4983897a61cba89983f97a4a515067126b595d22e424a90d605b9091a49d85122e204a91ca4ac4298b21e244ba88b16a5f49d24a17426a475332942751909150521))))
(br 91
(br 113
(k 8 23 0xab8bd0bd1214a4978578c6534339352843688d0db2b45281ad572741066daf662c2844dab62a42ae2752129a5c54b1214942f4549721832849789c92920c8c9350509862525a8a311a338a51391524d44195a0ad2d4308a55442b447d391c44e51d08e96a5e92512f2e51b05a8a912f46d2920428e28ea791e47c1f8a9a4e58c9b84854746c4dcad09e1bc47c47d390761ac9b8fe15ac7851d5528228cbf9872f64f411a8d87f4dc485530e631e9394f2bc19c9b09e9474a49b91f1474944d86327d09)
(br 128
(br 166
(k 6 27 0x53c5ed2f2d628c458ab2f4b887112f54caa8548d25a49b85ea3243d0910a2123a91f137574a292d2564d46891d)
(br 160
(k 7 26 0xa184082b8af22a2744a9852ac2aca514328c1fd612f25a52714f2728c88face56c61cab9b651460c5593902bc6b0fe11e9c8ab12e51d092f4b189b28a214938b54bc0e62f4528752ae5acbd9452b6624bc8854bc50ae20c1a4e2ae8a8db1ad5749ca1256d2d0bd84bace22c5788915a54c55a1213a9c8b510a56d291594744a4d10ab4d460d2b)
(k 8 33 0x94a3a2f450cdb15522c93a422d6b383098626eae830d1d24ea89190db0219472ea65d213365ec4995b53caea72242a289c89b04b9892c264cd59971022aaa3825d5550cd284eb225f52914a5a4ba95128a6d95d0b69ab0fa2545a8890a1aaeaaa5222ccd97528a574b3a425ac15154d6549c55c90a6e848ab859a8e30d2b0b595d2124e49b8c328a63d5729e8a84252927230c8a8db47c13a6d8af2b6474b58b514a4acaea5a0fa4e49592d05e8faae8c34d44d44594f23e5845484594a4acc186b43c0c28e8752725c4a28850ab4241844290243c4ad3522a6884249395615c54d7115e22a49c4b88528c26c83095085294d11154ac5acb312630c214aca3a0ab2f48e9272a4272112b28b3b3a5d4ca96117b564c28ab2e21c44a49e97b2324085492a8496b15a0c25283f9432a21849d13930caa87d23e5149691d10a56cdb1274d52f)))
(br 140
(k 4 7 0xa92521522e49d24243c8e8a5)
(br 138
(k 8 23 0x5a89485108317a17a594750ce2b459d550bd5f4939421422f4951556140ceacae22fe142a3aba13915aa996109b2f4338c22aa2b44f9612a50909d1292a48f8b50ce2b4db0b54ac28c49a3a0af4e44e98323e1fc4989b1562a45e98902ea3a5a9272ba22c92a4207f4245788910927c8788f08a1523791f0848ea52c398930ce43c958db1f428c84a9e22cb585496a388509210a7b3a51c24c3aace1390ce28e2a8ea1b444869092508498fe27d2924a11d24c909092724ecc590f23e26cb504d8d2428949526889c84b4891265845a9a25a4ac9090674bc9284d93a11227cb08670fe2744bcaa91d312614968891d46d8a890910a2ac4593b3122d46da7214292a521364e4bc95932e6249497b2b622c6d94b1465e8338a12b541)
(br 142
(k 6 19 0x1f44a8d1116272156448ba46cb0a425ec3446d0d15c424c929022b411e5a9521392365849b94b11655d212342d45497a06148429e429865842488b29a2f4569251d48f935)
(br 143
(k 8 26 0x29492851d2146c2369489dae224aa394d4e44a45aac6286ac92f0a19b6614a698b5042748d8a95ec5989488da424985a9250ca564a0a5a22c0932841186d902948c9a8214132694a425743a8a6872236284a508d9b65e8a98ab1255749094d10628c45a4e08d17aa9897326156ae8a511b2a658c3684138a6c42e8b209f2ba2942c9b65544a9712c624ca9af628227c810a52523882c94d2aa30c5188112a5c4b492d0e25d4a382cac6b389488d3323385657548417a505390e23a8529274941568d95a44a1212d46c535271529a84487512a2cc2589331613ed09750da23633894b3268830a5452128656cb697b24e555b72a653cae8b51164b4b18ad1291b4c58d152c1a29a84ea421a228ca517a2cd0f)
(br 135
(k 2 2 0x9a8a1)
(br 82
(k 3 4 0x14113e156848a9)
(br 148
(br 68
(k 7 22 0x14f30c68a425344f83aa4e4b44a90a2742848d0d12043e828c8d1b624c389522425e88b1211525a88d95a1a29282ae9c94d1d41b4a08210626c46916a1c4c28b915227c235710ab2aa22c9d8db0e2a883e854a9a614bd96315e2d4d888b2e227c9297a1434e4284a92c623caa9670fa24c5188b13a26c388c20754e4939c536222c2487109720ca68693445c4b192f28e4084e4db19c2acad08f48509)
(k 8 27 0x2721844f0e61c49587f11e204a58af1710ee28c4d88f0751b4595412960c40ea478c24d41d49087f2b652c9a8908b20fa8d9270770fa6d8568a18ea30c3e93524a2128da8e508978ad2044846714f4ac2e44787d1865793a0af06936cb91021fc5687d1165343690a29e4bc8314f2542b41a5212d44246d95b24e52c8d8af25624c3f8730a62d4518832a41b68489c8a3186378950a61f4458b54b446c09e8da7222c968b52422042369c95e5fca59a21a24bc2e50905728452d4f25a2d45d0a124256c938831464f8bd))
(k 3 3 0x11213e5c909))))))))))
(br 86
(br 128
(k 8 31 0x4649989b15349d0914f274b589396b1168f8851092d4a594526a3941ca9aa1e1092045a9352cc4d4729092a2534790a9a4eab848a5616a10225cbe8b3424b092b4a4018c4d90259c9986f424308b512e52cada82214a28e50f226a5294d2d2a182ac9397d424b38b52e222ca596526a9492b28413625d190e54a493a5a10922e4d9521271535acb39192565e87912734e4649985e94124430d2d28a0ea4e84d9ca9a849d5b3365149b95929a1b48f9332ce1e4a590f30a15b49d351ca38d470a52cc1bca916d29a594a592b14f4d472a529c8b59331862bc7292b1528a80a12f5394249493517549c43ca6a6653c49d1710f1664d49704d902a288b90a12250430d292742f4425272665044b8851865c49a9670ce55840840a525a81ac6189b1565ea2a13629426d3522a9689a95b1c6548619154ad2f0bda725a4c49a732a27c5595328a4b49595d0ea5c4ac8c336c5651d)
(br 132
(k 8 28 0xa3a8623e2ba61a7228c5753b22e5149683fa822a26053308925c15d504c291293919166097aa2518a8aa651cb694122e5743f8509552ba5b4ab044956938564890b2234b684497a23e418a8aaa23c5b0a12cccf1430e24cc9d0cf11e2721d4a094219c9685e902554599592862749b1521462acaa8691662844bc9b2d60fe4682a25095d29e4dc3392d30a4ccd2a5e1c48c97133c1fd891192743a96d24e46c548e545413c8a85584091f50ca10a12342dea38c2156c4840b0a11ac78790615ec50ca89462a228cb92fa25c5bd171432cc1c451c8db6e4ccbe9850c21bc5797b14693828454d6d2f64b4cf2fa49cc79551662343a83693a50c1c94115945c3c87115e614b889526c1a44681c946548e54a426647d3914149c1bc67a520e261847d3927c47d2509b2045348d14d2a4e3)
(k 8 33 0xe30f263c468a513650cd6861b7268438d890c3172b289d8b94d41c62994b2564ec4d8b311a21ca91332042a48f8c25c436c1614a4b930c4f8ab2744a4a994f2ba2f4aa94d22c8b85c84a49593317a5c88f1564ecab9614e4598a149424a24e26caa8b32a64ec508ab544a188d1524d44ea724887189147449c46ce32d42524ea8a08b952948a52c24cd2d0949366784d89125a2d48b8a539439559033cb924a18d390e34cc7294516a4b4308a916622c408a143c2664ea2a1294948e8830de4cca793b0b230c4485c93a19e4898b15645449cdb1162cd1913506d9c624e4ea722d4409170ce564a191d0b92d24e492a524b541)))
(br 81
(br 141
(k 8 19 0x13a394b29570a914d34472868933424a51572840714d4b91d43451d1092042ac548418e53445c93723a11f172254a88972969a8ea55d21109464242274b19423444851d1092548c8499522fc5c8e54a408925e55a3e18cbe85793a284439650ea11f2950911f0ab2943a8af484535190549268e92213b4249c88495e2e452893a4a4744584bd3b29a1d53338c0af59caba12344409272328a8a892715131e9c87512e204285151392e4244a92864d4bd)
(br 146
(k 7 21 0x26a464a5266514a892d13653497855a4e2125349094b23e87813a2e43c8891d4ac881484849421c65c5570b924e4e5411192764847197a0cf11224c912428a859ca1102504be94b10a4d48c8b94a44e51d09ca6a4744ed293944e45282952f136878a10cf1354e4848b9244ab8b8a9a136395290a52fea0867a3a454d1)
(br 156
(br 92
(k 5 13 0x133286624a50a547c4d84cd0f4d41268493b2b29489d9715ec4a527232126548bd)
(br 104
(k 7 24 0x7aaca5e2441225849e94d2d252c9baea6e4ac89d5949996d17550ca52421860b3244438770fa25c4589b294498e52b2242312938e5106448998f211535091212214368592ae5089089b1265649a83187a4b4368969864dc55a3a45426c1366793329a9393b08a56c318a122aa0830c9a91a23a4da521014bc4189f2665642586f08a18ca593b23a4a4ae829926454a9)
(k 8 26 0x17a49cc7849cbd31e12c5f94d10e9785e8ea2cc558851090910d6238358ab1c42ac8b1ca52ca5025d2f2f49b2b212f424790c61224684650913650c7292d1192ad3b0bd08e52cac89b0ab2249686f2823948c9712762353509a839232214ac88915929467a025c5210590590628492112e1b44291530c1650fa5349b24e19d6b0bd56447c9da862ac07530d212f256cb29a10da242245012a21e4728368391c61f4419369a81221c8891c6395352b221c4595e07d18c930a2a6a3948d09091a454228972cca10b693522a394a128256cbd95114a4651d09d061a6a4bc3788b27613cab95b31a624bd91d157514368c790926a24299a862145b51513549ca8942142a0a5208740421ce313b27c4843097a24c318449561bc9491d22a234a9)))
(br 69
(k 1 0 0x0)
(br 161
(k 8 23 0x474152468a523a2d8448ea0ac0b65288d2745e85495d23a5044ba0221e4045ea960e24ecad9861666782a4871721024e8c311e55c4886d1012f4468848e526a9484097e25ea091d0bd2bc4a40ea4056d284528830ca504578bd121464cf26c5bcad8de11e30c5c8e52ce2748e8bf11a499330b910927ca292f29a13a87887a4e2425ac9796729a5753308920c5991912233c5e8e509785eaba848e526a5144a52125a214244af0af22433c618f219e5988c92913e244978b3275010449423948d0852665349d94125247c8c92d17a23e5ca3a14a484809350f227c4d4b90c618694817448a428e9413446b0409014841c4948202a9a829394d0a55744693b25e84849cd11274252d1091212745e8a15c4b3848a6a19e1ac9a9294648e80ea9491d2a627c9693b484a289311a2748c90a1121125287d13e59c9d8bd1a2234a9109112618849272fcab)
(k 8 24 0x16b2c618c25c8a95356cb78a8a661564559b115252c688a8ea212a2859d633462845c89d10a5b4c396f1225157f25a2a62ac8a93d266504bfa4e202202559414d41a2424ab5744248d04549b9192c26745988529a4b452aa64d50116b135404535532fe9396726c26c545152b207120284a323444e88a9522e44552927a1a22c6948b917aa296f1154b4429355c425293aaa0912c25345292d2de4f4719292b2b8a762022766188d12d4245142d97a2028c8b79522e44ed331c64550f11914f4551d))))))
(br 85
(k 5 20 0x11f24a274ae92729e1f4ac88d94a5044591712a244a692f0d22d48c901)
(br 71
(br 146
(k 8 30 0x912f46187923e33c3087110217a1d451d510ce1368d88516a22cab94122a2448794d22e5c49a8e52842f49f08b09b2845794a13e295190908e513e20c8ca124d49d0a124c5f91d14704f11b242514ae89751cb792f22e33cb5b5e2f41d49b2322664f84e94129a45c97881212cc84f8a1a725bcc596b2f6694a5919266485571714742952d0bd27224c379ca11913c848bd43c2f4912e44642f52123a424e30a123219e5c8bf2661c6578830e32948794d22e9384749b2424a49a9450529292e51911a07aa586792914a20c8122a22cb3)
(br 151
(br 113
(k 5 21 0x1672d655cac95329a1d4438cf1b64d4949332324f48e97129e45c80941)
(br 147
(k 5 16 0xb90b52f49b25217a5785e8e62742586f09b2342024d94a5342724da6a62c99883)
(br 160
(k 6 19 0x4ed091291022949b2c65544190113b45cc58578276448771228493d1061c4bd0de14a498bf10a14a4e85297222a4088aa5a6d935)
(k 8 31 0x8786da6653c8b95d0f25e851c2ea0219c3a8911260c64549e9171012a48f89d1155cc499b62b2136142244b38552e24550123e4ccbd2e643c419435ac45c2944e49b2f45b1590db284691152e25b48c9595f50908a8cf4243a89d27a9d887820284a2a2d4bd2ba2449d8a886b46441885126408878a91424f4aa91723436d4506d91909b11936d7511a8493322e21e2a8852ba126a28b519ea685e8a512e1bc5784498617a535332aa43c454911151d44649b09b2d44649d46c424b30a68cf2320e50923e5f42957110217a418912aa43cac97220243d2d15304988346cb892d1362a261a7207119f19e21c9b8af13650a72584152498af20c33855cb915e6186bc619b62a65ea0213a5f8b3276848b51012ae5349697311a5f4c9a2e2368ca5212d2a29490147447c8c84da0233d35))))
(k 8 26 0x27455c9089b8b3a6a9995109d2bca589713343cb91512f65f85c93614a284b513320413a234c497b2665c8652a28f89a8b95ac0c34e4b916a5955d09b15e8c85c8e52f49388e8811364840b3b1e498bd17e55d334a4a922a22a2521a48915521c18f4a48d17e498419021129d89c96a43c2a4a524e17a4d89493916a5f4508948ea4ea1211a1d44a89316a136528711f46c44a48aa122748b1092322bc4d88b29a184438b916a4ec4186f23a2944e92228e1c49a8a507126a2953b16a1fc12c9b14d2342c89d8ea2ae9984cd1f28abd84894d16a24cc789b2ee51573090952234a887f2ae186b8ace2da5451d0a911a4d4a8a961864cd1909149ce3)))
(k 8 29 0x494a697b15250c0b92952156429aa897b2a64ec4f89d14a4acab95919e484485434e4272928ea2723489593b2049689089b092a72a88cf15138d1d0e345c5349392b2f650c4095925a4752f2da45412b12f30cb916a2a47185c9211522049b1162ae51c8f99922a92830ca15f51b049a4a728b313e49d291252f2534495290e54749c9150fa27c4a83e9528c861c4ac4e852a8e5ca424bcab95b252454bd91d232a081642364ac752e48f88b12e27c508950e52cc5a88d89b14246a52139121564c188b51c9d94d2f645ca509591b4a4ac94314a9789489b5b4256a099522e27c4192949c3c86915268901))))))))
(br 114
(br 101
(br 128
(k 8 27 0x992b2574b48a88c146454845d3d5944cc8d1191569c89095315a574549654eca28a2a560994649d12124e4ad150bd5c44cd4d0a54b42665583048f0572325e4609592beb09391125f41b8558a6146a997a0812f4750b79272961143e91e5644495315650c9c87929422cb308128656848a8a1162b49d0b313a68a6a10205f50c9992d126674459712321cc3e932584204ab05853315555cb297a26a558b3926548558d21d42ac8d10a1561d4428792d251496a9a266156a792712626d3904d9564e8b3825d1714626d431165684989917a1325a96616a1a43f9a20fe0fe5a8ab14626c3c89311e3443a8ad2fd29)
(br 72
(k 6 20 0x11d17a1fc4a8b51362b4b88512d21d44689d14a0814d45e9520c15e43087513a45469145264232a88ab22e1e4a289913a4ed650bd5544954d)
(br 104
(k 7 33 0x1c894899129564ab9665f4b58599261663d93b08a2142893d0949352cd250de5844388913617e5291525a1612a5511434dc51434a421322e8469212548b894925092194ac96125a5944e9512d44a4750970d22743c87d13621c46899204204c1)
(k 8 27 0xa509727425ca310a0099165e8992be54c3089984697e6542f451a9e26c1845510a25423a522668b89d12609950c4695a1614648b89947453c1a48f2f22543face08d4a45904b97a28c7d2a40992748122e5582ae4c88723a3084591a2f43487d26a59815a4c8fe2543496a0a90e22945a86b2ea49426654a7221cbd0a92ac3e9124842328e88e8fa11e1fc2e9390279123e93d4d43884b8a617c8785586e1023c8b311921454d5112a0fe4cc8a9521845644651d22a28c990559025f81fd211322a57113926e5688e9272d4c113318226cca96b2ba45c2e8751124b44388d14a5c492a9a2c23043694516a50c3a88d1295443d8a313621c1f8a7a4217a5f8cf21e2953b))))
(br 103
(k 8 28 0xd1265290ca2748a84a4994643a8a51065789711e2fc5a8b11172444cc852764d41a2a184053948caf8892c253cb590f065162968bf0972d4569330d11ecad891a322322649122a5188791925a49c9988317e344588852044549d89c95aa889d8b51625584e4992665848a8b516245ca123a0a3464598b10a292e1325e859a960f41c84f0c25a4cc93b2561ec2c51504d9466882ccd124d2917e2d44a4851294e48e8a14942c4a18af08f2f428c9316a51c5985e8b11062bcaf8a29a22949b93627291893a2e1a22ad2910a16abd91d2324ad21)
(br 95
(k 8 24 0x14323626c8d16a1f44f85115109d4e4a50d24543a9a21365e899a320a54ec4f86113656ca58b522e5c8409562322364ec5a94b11e10a55a52584bc88b26a1ec468bd2421f5250ab2762743088325a5342a91527217c3d88b26a1a45295a0a5344b304e9212be9286f08f22cae96b12955c4954d0ad5445a95b15215226d1b276344b1051972214a68a915a474910ad1293445989b1261d43089116245c5aa022c25444653520250c1488eae2174465792aa5345a4b111926a3e829a722cc308b5093344c1)
(br 86
(k 6 21 0x9d9170914cc45cb91162c42c5290ab26c8f83c966202508598c217228c6f04ac7f0e21ec45859112578b12643048108b46c5497a20c498b5)
(br 104
(k 7 38 0xb9143025d432cd392da57c9904d807b26cbd93254c4fa861c44893d22a5b4af1161dc4392109f2352321e1bc3f94f2660f6af95128c12b4a458a4a15e15e4d88b2643d92616652828ca39665488a9822528b93b08d13a2c49d8651829a858a6e2d44091b)
(br 96
(br 166
(k 5 18 0x2f26344896921e55ca893917246ca285497a26a5187124e2d49291d)
(k 8 30 0x5142568e94509928e54428a55a4aac83ea4e46ca18a2a468c8998a5ab269cbc92533255c23d7713e2b2ad98f2ba5148d8b3847a325548f94324e514aead648c95a7218451cb5051ab2236558610ea5455308ea72b882a655a328b8c792715926e46cb696127254d192e228c918a892650d2109c88d9272724493d1260e4af81447d1fc11e3a95e2b24e4a9a9e2668084cd195841522983f8ee13c5703f9214941f561284584a2a2e5589c8bd14b2b64aca193d2f22f438855a325840d8791220a5250ab1f42bc5e86e358614d452c5f135236624ae91729e4dca99572c2112ac8a925650c389232b652c3091512a264b10298852321ac479390754042047d2ac4b94313528c4d51b2a622e4c8612464189a8a2a321321323988f0c25e8b909ca328e95f1534842144c9561562e55112108f4645ca4e23a5489396a2c4b31250552724f96d2a215c588b51321f53b))
(k 7 28 0x4041369b9291725348e9352769c84ca4a05c8e22cc4595e405710a325c2562cd3912e5147b10114422c690ea4843c95109b0990f24d43f92b2764cc3895f4a4404a32c44945891212929655ca293b22e589272be464368410fa1ec9c9561565a81248c91e4085ca3611e1e42989b14a4ec918610fa1bc8b89f0e2264a18b512e1465c9420ab0531465c8994948d94d2444a4588a12a2142809430e2184a9)))))))
(br 96
(br 138
(br 94
(br 85
(k 8 25 0x48480a7a2ae8c8a2ace2324cc771012666554b12f5441fca30754e45f46896f2029d8449211464cc978593324647113b272464aca562e22665c54727247c8d92f1334ac8495207d1614951916a1a4cc90949c2aeb88a3a965e49085b95e112b78578ad5644f83f94610654884abe15e58851a0212f2252703e95e5bc398a913e4dc569012be28c5652f2728caa604a25e12124e4bc5a95e2cc50a8e28e478ada9e47ccc8fa5e454d59047a8e47c509a927c494b095357c564ad0939636255503aa325453905b8fab88aa9596c430a23e5b9122844f9332be28c289a2a082dc890a92aa4cd210775648d880844a42a8844a5628d1d)
(k 8 23 0x84a8e11e1869d9390a2b224e44f93b51cada32224272504a28a3aa64bcb392723c7f1475c48e86196b14727627c56a329b8478e21664eca58479164dc9c8890fe30c8787123a5c5231274ac272464c3276474b392b46c54840559058899a0227c87a8e4ec2a56f112096a98a9a5e478938ba28e5ac5489f08b23d3711946c56449d6f2829191d32c14615a162879861fc8da321a44652708b186849672aa2324884ba562b24c88c91215ab885123a344388a920416b20c3f95b55c3d92712e22ca294b21e2728d9471374742548f256224b7))
(br 142
(k 7 20 0x892de4ac2245589091627caa9670f226480aae32c97845a722b2b08908810fe54815eb889c8ea43cb72fa5b48092d2de1c4a8921053ca5a6e5b96f0b55442ce9b939484509121e44849c952142959a211e204b305b868aa261c9d95759c4098b26630c3e8bf11e5551b)
(br 88
(k 8 26 0x141484ac90f1322462ce32a5fc5192329659c808a95cca785994f5c48793d484464a9a4e2329b95555c23c5987f24e47cb397115e5fc5492327c282b8899ab230d070c3a1e52c55c57a8e2a4a7887ad64cc93a562824cd990cb29e52c5b8870ea664c494527a2424b49395f14128d532a24dd6117f28204715e5596118b4ac8f8b32962dc878991590fe224b79512c26e4ae93d1322bd5f51c515710ea242939234948d84a859a32574265712c246c5193324e5052f)
(k 8 25 0x55428d6324e0972ae5fc919372b258cae96125e56cb389f51d1908f42458c930ab2b228c7f0a3a9661817e4f4d999730a57cab2965743faae554ad8632f65149796115a9981acb728e2ba24e2dd6308951c9c85bace68893aaa31213a68ae24641f42441c956284598950b61ec49c8b18b2ce9b88f2325785591f25c9988cab2704d296d0b3a8e9582acb71334650126454c2a643c8096e4c85523e484a594726e5bca89332369d808951d272ce232999562d4b889512128c3457f212554568e209d2cca9))))
(br 132
(k 8 24 0xab8558aaa861564f8b304ba828c8cb15a9984995e26645852d334844cd6d246266a38be96e28629608f4050f28257c4487f2648d8af54c099afaab8dfa8653c13e9ea2e2542ad371725845b92325e2b49c953505270932a654839290aaa404569452de48c9d95328e58c548a99172cc25c3fa9a1329790f24a4e48da3e09790f13a57c9ba0251ca087f12e2bc8d93924a4c9215c46889d91929649c54d2f15d47c47d5b12749441c618a31961849c97b2862a4ae92525e272a6a7a13d232485011cc2dc4e45b91928c8785bafa2ba9395b24a918a39674cc2025592326e0a94f5330b530c488b32322b45786145c30c8106847f4e490a3613d2ac919175144cca3939504bd)
(br 76
(k 6 21 0x498165012742b87f17246d0f1192c4408bd1012a48f88fa4a4cc8e854896a3657c4e9a22faae88793949c8b941)
(br 135
(k 8 24 0x14730d3b15e1f44eccb24a54c5c49ea9619693849d3d48c30c9da3e588cc92690825c5497a274968549162a68f89daa22faa29270bd46450d674042aa58a56202a685ea5e4cc52c404534a7a9617aa89622368f88089e1669388088b2a430c58ad22e425627cb787d17a4b8a946407a22454962152ac96909e1528c8972366582f50115e2dc658a617a5bc5982999646c186a29812045c94b24e5a4a8a6618634a5884f16632c9594b3029280e5191625a4611211011622845c89514b204a692b30c4952711f14c204a9266101266478b12f4ac9810c29ea6a0b754c2dca983f8cb23627c5b97a58446c9315e2e417a8089113a2768f927116194b34d454d3d121514404a90b94ad3908f8b32f222c938633121fc80a6a2dc5195928a0b74d45990217447c691522bc659a21861392424f53524cbe8bd1215bd1d)
(br 144
(br 88
(br 172
(k 7 17 0x4cc24c459172a42cc498c31474cc9716363452d7114713352ca7a561860d4af14b54c27c579461252fe4ec9f25652cb092322e39841caf8be8722a5332f62662ccbd1961529594b16eaa8519331262745a857a2e26a4589a92e2baa39832562baab88c84595d2862f4a98af0a69aada14352d230a315e5ba022024cd1f)
(br 154
(k 8 21 0xa3aba27ab58bd22c554c329e45c8085045b480ad6514ae91605597a808af0aa1948d8a327a5444f8932a4286a592745c122399a728a5ec8089f24e2cc5b94f2828f846c5791261b120ab2de27caf9435a4a3865282286be854ac222e3c93b17a405330971262ac20e558af117514630635841e84cccb49c554a18c32965fc9e91f28e575691171124cd6b06191232d1b09325427c4894727458480859166254409692d646c8f86913a5047d1610e620c4394312e2545995312d5b459ca315e46c4983487916646c518af08a1f48b2a41868d93b29649cb75e427c186a3832d4749c2442b2e25a5790891cc4e8b72821c42aa4a15e2865a5331864ec8d85e8c303d32c1c8658caa38a3a820ab5fd2513345d19)
(k 8 27 0x1892325442bd432ac9b89385aac655c49c9f12727449c6908cac62d6ae9074cc24e4cc5b9124659307d2ba52c9e8116aea4e5e42d93d1862dc9b8930ce44a8e04495f27c5795653c1225591e4b850d4747c18ca9aaaa0822c5f4bca4a24c6197b50451963514404488752ee20c599071861a41594b5bc11951c80afa4ad3b1552c68b8204295842242250117e62523052d4723d1b15208928cc196f0fe11691855cc32dc52d47080a9651c4195f28625d3d073152578449474944f51714147c12e24c4e8912d62a45b8548fa514928bf51d1b5c428c4f8b314730c79)))
(br 94
(k 8 26 0x3e95e2dc25ca9966244958cb24e52c5a8a11351221a5390af2240e43a8891945bc5788b2a50105b2aa544458cb24a23e2023f9332862bd39276272a083f8af2a428e9385d2a24ec5486d4641d57118947423e998772a246427953152ac841d892aa4ccbc82588b564b094124a26a9ca9615e24a4e5272dc15247d43276504b59252c24ac9c83f91f1f457875122202938551612dc4e51925c0ea808a928cab956106a28489020891529a8448ea4ec5a8951468d879)
(br 142
(k 7 18 0x13508915e214598791d44f8452c22a4ac82040ea18cb950c9c8349520c6b49260931a48d8ac9022e49ca6a2964e4c34cc2a44f8c3166152458af26a2882ac80a661d422e558a92fc518c32fe2241d5072360d29c89995e3f89baae1124dc4cc4b81a4ab5f4a796f2c2808b30f22e41ccaf2ae46c9c8808ab1542e4811742bcb7)
(br 172
(k 5 21 0xfe4d46188f12e53c518aaac25bc504b907f18ccd94b23e48c4393b31a5fcb892b)
(br 196
(k 6 22 0x890f220cca89513e156579a22041568096d2f61eca295153c1d4a327a32c204c311b102b8811246d3915e41cb888127a2cc2254b1d4a28cb22c28e8f95127a50c658b31522fc4fa7650441d172c29a957)
(k 8 33 0x2e51f2aa244659072c64ac2040812ac5194113a1443c8bf10e4584093e16e2fc4f8a358c5089397250c4a8a947c598bca022e65783a8ba11f4e41d51b1422543c8a32322a4578fa15e08b13a25cab3164051f0f223e499a20b912a204cc8af46c8c93930c13a93a2e32c13a23e40a8e9d81164ea7aa5a6a072ab8508690ab13a4f8af07d2cc3453912a112458be8b911641d4103f93e2cc328950f22e59505c93a22c8d8a314b2bda715f46450c5a4b5aaa2828c99324e52d171610f246451a0212e0f4a590124e4e42113913a52c5793d12a22cca9170f22884f828c9311625c3f9471222742e49f05d5270ee4ea3255845cb92d4126a09661126588c8599726182e57923e34845d191e457c8b8652a4c692b20416652d3932a1e4b493d172174448a7a3e544ab8a94ed33017b2ce2445f93b5e413a45ad28f8a146c9c8b329645d3513e1445495715e40571))))))
(k 7 29 0x2a24ac5f8b7464cc981102584519552f25a4b893d272274498a39524b497811f24c5c8af1d4a29a232c518a90da66456869030c9996d1525ed390a32dcd89451222b430c6107f574da8b147c3c98115e32cbd0a297a2a4a193b2a64e4a6a3215147c8cad20394e4a993b2be5c4aa858a8eb0824d1905892647d471334ac548a32e24a82848ca6615a54843a562dc5c8692746253d4d42a4a888f2aa534af88112a5a51d))))))
(br 132
(br 90
(br 94
(br 135
(k 4 12 0x679471525445b83fa5e4ec8f8a991246ca6933)
(k 8 27 0xa98cb0a3051a4e2a224e978fe0fe28c8b20e0fe60cac99722a51c8f96e2ae282659075f452c5049797d29625451a4e56c8faea146218a5a7aa989716109e9022e87d28e41c28c83a961022093b09a08448a42051966358c32844f4a38b0a5241c3d89713254a0216e4f82ac688b70f228c7f2bc2ac9c92146c32c16e32ca18a12ce41d0115f1964895b54ca693d23e272618972424488a947272998a9832d3928e4f4a689713e494a584b0f63452720e2026193333c20e4b855a4e2bc4487316622c4dd4b0cf48433c9e93b2ce53caf9432b225ccb06799652c4493b26e4ccb798d2445494529a47d1703e8a58ab16e458a1404a18b32b633c50c448b31a25948a94d19d33c979392b69386792e28e9989ca362ea54d1f0910cb404ba91b2fa5344495b26650c32d2123e2025b947166b383f90745c2dc9f58c196488ab1420508732dca38651648f8ab1362048922e484db))
(br 82
(k 7 31 0xa68144ac8b73445c8a1132644b09a107d62433cb34e4408bf0bf27c9183f93950441c658cf45c494e302045999664ccca8225c5089315e41cac8a32864ec5f89b2a24e44584d9273444f89c9522dcb392d40422e1fd0130c50c1c46792f2c636c8f937172a089329a4b4458a3236494619392a22dc4d88095222e6894719c19e2cc5b88b54c4c94711e46c4d893172534658c315238d0f10709b246658b724a091544cf0a34f44ec9eb1246d21)
(br 135
(k 1 1 0xe3)
(br 76
(k 7 22 0x11b0c30c31227195a1b4505390e31226d88909392265824e65a8222ea189391259ca991f146286618504e317e5b8b22725093d22a10217e48966040a4e1024b83f98622c32cad20e1965fa2e28c5ba0207f2fe8b8bf1c64a8618970fe4044888b0a99672de46cb0895102619b6a3819c19cb30de284b594d28e38c51a4e4948381fd272b41b5390ee59ccf07f14638c9f071ac2404a9)
(br 148
(k 8 26 0x9f1fc5188b08394652cb71662be5683f97e16e71852cad24a44856a364081fd2f20e494cf0891a21b6929570ad30c50d070ad1a28d8d22c22ae41ca18bf27c554ad29a28e44aa2147126348ad26c4843449f2022b4a90af92715f344d0880a0e254978b30bea42999022426c4939510a2624599532fa41c15228c498ad10e154812ce2743e9070a2b096555457c10a90a66224838511665944a8d119c9294d057d2124e19ca29572a238c9290215aa992f20e26c4a8ba26610c4a8e319e5642e86f24641c498a913622d170811a48d8db32c2ac5795316628c4e86d8ce1c45689f17e4042e8d119e9c88b8e315e36c4e8a115228c5989f09f3444d939081144b9)
(k 7 26 0x5ba422722724ccaf8ab14658448a9a2aa65848a8a4ec9192516348430cb912149ce313e4f48a8af92124e242a38838ee24a4f87133c33cb320208099e6dcd48692fe55c4a8a117258c5f893055a661fc5ca8636c2b4c3504458a913e41ca68af1368b8d1))))))
(br 84
(br 101
(k 8 27 0x1129c8b712f4049989ea2e5e84794a1445989e93a2e26884e89994aac81b8910da4543f95314643c932421014f4a29331265644498125a4844289f15a17ab887f3124088094d0525ccc490f15a274a29591029183881a9022c2b9821127624598950c22149c85ec8b97128a4e845264274551332b44e54b29a14445c594db2f41cc45aa622e0b71849394b1562664ca025445703724236c5b95324c2f42f52128c58438a2a1266884b88113a2542a9550ce17a568d10a224c428a32242b434a369483f8bf12e59c2951b16e2b4e3)
(br 86
(k 5 16 0x38c9c91928a4b48a9432ce22428c71aba54c2c8a113a24c184b3)
(br 73
(k 5 16 0x1392dc6d90112227c8395d2ca26cac8971161a4598af)
(br 78
(k 6 18 0x11b16e21c918918831654e52905923438c3894a132ac85b91b2142dc9d94b15e8386d9361064e4b308d16e808529a22028b84593e5f90f)
(br 68
(k 6 27 0x8096e24e1fc8395910e52c5188b0b74048aa7217a4b89108f8b72529c90123c9988f97220e8b82ba1e27c2946d9361592f4a992908ba5249ca98b911a4b487891236a68a12bc404948ce4842e47111f21471881)
(br 92
(k 5 16 0x28c4f45b92914a2842fca313e25c2b90f0b712e27c878a33451f1362cc47907)
(k 8 32 0x8f8a697e4bc4b90f26645c57826c972666d87104b8a528c2cc4a8db24e5b89b2ea1c4579a21460a69468f97a1c4404852aa19c838910ab2e2478a393211e408970808a32f49eaba5bc2f55713e09ba8e9c9551024649684c8bd2c2214a688d4a446ca6a7a55c4bc4088b28c2f97e10751ca9a9643c2acae8d12bc4053305904049991e5e9b628e508b2aba11e488419461bc4086713e2e22448f89513e554559321c4428d145415e6d91b21e28c689360db2dc23c8095e43d6704091f4a4688a54841012864dd392525e8a12962dc9694d13e43c29a5789f2b652c878a12aa2049694525e2dd5d23e17a90a4620e2fc4ccdb13322c68a2e3f84a53924259c8b96f1b6272285151154cc87ab22a25e42726451b2444e4a32422049e96116e0b719c5285b09e57c3f87d146564a686312723e5ccad94f27a57cdb22e48c5790627ce3)))))))
(br 94
(k 8 29 0x6d0b896e2c92520e5eca28b32c24cc5189c8fa33c5288d1152640aea095a2863c88f02ce62c9b91b55cb731a52cbd96f11a4cc47912144308ad27a33c598a35444cc9f0978a09b62724bc26d6551c59527141366be851a468a86d97e1564386da66294598492864884ca1e19e90811a4f4a69321ecae9b62dc23d6109b4dc36d7113e16e458830493444e4b31670cf574479462ba83849c8f2b4124ab06148413236c30ac22b449d6f1414dcbe88d24248a020ad0592324c94f2965042342f1060f426ca5a0e245012a629a5592113e1e46894545c08d2449b2424f4a88730f20f48d8b71061d46d8ab0b243c9988f15a28cb9)
(k 8 32 0x2b604eade57442846a8e16123cb8a724644cc650e64c8b895649c2752508f2e21d45094122451d1b36c2349295f29a71880a0e07651893861a2e568809330ac8a5264939b61cca88a12cc38c5995154c505150a9875282132509b652c4195115a2727185d117234558a309d1425445f8a322a24cb309d49d2909492a36c5f85f9c69089c92514138cb90e32022642b56d0e24545989124e4589b13e1660b3252a98d61fc468a093a2840ea598531121c42e8911062b4469361722b49f09d29426697a2e25e3d8ab20e2529099e2a60e254ca517e2e4459592f626e1b62cc9b87f31257c448910e62e47511642841d2948c4e56d12f0fe5181565c89512243c8a8ea8d8b2a4e2528b85c9366884e4e3085043224bd86712e18cdb0751ec4589301b52955c8d9b93120e4b895912a24cd11572e4345151152344a4ad07527c45480a4e43cb7))))
(br 84
(k 8 29 0xbd20227c569390f6454b091d2462cc17a4a4398fe4b468816e5f9591322f4a590f454b108b2ac5684ba0e50c2f44890111213b5650f11549c132878bd19443c690672ac968ac9026586592d15a23c5f894a4e28c4c88aa023086894a17e2dc1465444ca2a658d11b68e89c8d147c2c45844acb11c4ae9452ea2144089115a1964c86daca2525f92d05ea2a9c93d14a47d1b166534b50ac846c6917a9495f15a25240865a4e5944c91f11d404a195114a2ccb52325349aa661622b808e2c28e8a123e2cca896513e23c878871464045696a26515102234a6935232498e30b32745c917)
(br 135
(br 113
(k 1 0 0x0)
(br 78
(k 7 23 0x5c89c8598599865292123626c8f9151166884bc83aa233c4d88f15a2644a8930ee22c599620995649a84f0da27ca987710a23c498ad1162cc3aa021a22c53b0d21864084d5212dc4ac9aa322021a24849192728e5e4b132c2e48d)
(k 8 25 0x13b23c519075644f5232c49a86784592b2bc4b96f0922dcbd08f5a434847a7247415107348ccf26616a9c97125e4ec8a88d23a5185192e146428c33442d42d52146c46c93024c614849c8cf0ee2144091f16e30cb904d52130c3689f0f62b46788512128d190af25a47445915232204991152361dc518478cf0da2843585923a1dcb91261726887310247c910af01224c972294af2a228c5085a92d3449091d26a4eccf23e23c568b71625985145748aab246d212ca5348e8931324e4204cf32c25e6892114a0a8902484c312132cb089f0e62726896a0c307f32c5796a2b45bd2f2322ccbd05eaa6272b387511a264ae93313947c9392d2325181365e8b713e484b51461cc679613120992d4659611024bc2d4b30b52dc46ab22a6484d12564b5231455c4a685e8d14d501)))
(k 8 34 0xa8845a0e5b4978b723616232c1fc22ccb0839625e8af19e9493333a2152b07f17a4f861a3a06d8b72c45f879236494ae9532ca2f54713e9385ba722cc14546c4b9330458a14ac348ce1671fcca95b19e53cb48b2aa2142908b130a274a9ac204959c339211f44ac59038a5612b1c4b48d626cb0b6228eb684d867142428b34a451d4133a15e2a2b38670fa514b09410af0fa09610c8e96f59c12c9b04b54c2bd210af2de2fc8b16f24251a5267459b122424ad272f21572c6475670fa284599792c20645b8ab8722f43189b2662529393e11227cb48f203ea3a398790bd46c248890b24ac3296d266275393442f48d89c8f21c44e88f102214b48a12444ac658bd2645684e48397a2964483f9322bc2f4d113a17a408838a32c44bd5f09b1862045191d17e32c2e82752b264b726628212f55cbd49d01))))))))
(br 135
(br 113
(k 1 0 0x0)
(br 101
(br 141
(br 88
(k 8 31 0x55d1717ac496f2d25494b1694ec518b72a24fc5452f1175e45753515a0a71265498d15151445d2b2b62d4c112f18245d5f2ea0c115caf95125e2b46196f14e2a2bca9208b1a12d5512446248b97512220c3e8c30b257ccd1be1691829e85a44ed5705724653a7a1f5352562c6838b498627a3c95f0a30e212a6197a2de2a45daa225e48d4915d5d4312a38a91475845745ea46112978c4b3230416eb0af245cb54841951c4aeae227a4c45a9824ac8b9490ea534ada5a182112a39572c21d4af951121524bb96529a56c9192b49451c9594535228cbc8a70895c45a9691492f4a89a211719a174518bd0c11a21fc9fa465f49799729a5ec9289d28e9e9322be24c345431025a4518c11165f4cb9b32f654445cbd25a1fc9192f24a51c9aa6613328a4b4bc9772fe26a9f963644ab92b25e624a697128656c50d47147484ba89999a37d19)
(br 104
(k 6 23 0x394a505a8d21e49689113a4e4618892f25a418c1a43c9210e64e4c30fe5e44d866a8e234458912622dc72a6a1ca5285b8d65388e95223a4c909)
(br 132
(k 7 25 0x31c28c99849a5e262544ae93f0e29e86316e1fca90bd0ba1ac9787f186644690bb1d41465d9a12b62f49111725e24d890a52046089f84cca94ecae85497659c4a8b6a2e58c61893122538c4933102305230c1262244af9192ea50c3889b0ba1fc3587511263c458952463345a8a505695226c919264c8b7898a7a908484aaa7645d71)
(k 8 27 0x51a3a2ecb795b266594a915a3349d85d06d08b9268e8b528662c6b8ad2765944744756333e62c6b93b31a545312322ecc108b14e26a57ca395128628c1bc40a6618cc11315dc14e9da322429289986e0919525393118eb189a8e51cc29c5496a2424d82a51924451c989325e82322324e40f4892621a44987f4d4c11354ac15517136214a730c4849d11908c97a26a48d310aa5384a926244428cd2ba45c6f8609ca31c2049d1363a88c85e97656c24254a8e274928c30ea5b88c91d02a51717a524729192a22929a982126638499221cc4d8459869886091d2244754716ea682868ba3a634a29470c21d4449511225d43895b2ca1525e8811ca3349294d1be30c4e91a1190ae9175843e95f17a60ca3939146214ad9651be4ccbb2a43587529a29ca5))))
(br 99
(br 128
(k 8 25 0x2a44f8ad0a208ba6a3c95b2c62ca939332a2152a688b8ba22e35848a124e4969470792128c88cae216a2c25489a9664ad21294102224a51d420463127133294a30549214d45698329a5b89981c5091194cc535350a926c9c89ca963449584b89b2662a4b50ea109144b708ca869394a9789a82e85b8ba92e2ec4d8448ba2d4aca42a195b1174ac99872a9a2865681c45b89b0a509b16a5b90220c424a915aa184b8814cc95a5e06313623d0922a22c50d1928c3125194b4e450c4bca3152112908b5304bd)
(k 8 27 0x2325455925e1f49e8b50c212b4b4929313442ec930d12ca485170d12441f48b81f4b30394e44f8951121c437869344358931334642a52b0ba2424084e96e2b53505d9524646322a2322322ed3327a52c5a89f84b4bb4ec9394b25e454468352c65d49ca424943585d1022b51d01553322a8e85f24e2749d9821314d4394a511a3a8448278909765485d12a07d2ec9994658c408752f44c46093353409b45cbb24e224465512722c2ac844a5a2dc9282ed59484b188b8b32744cc2a531242498938a934428649c2cca91361d4568bd2941d49316e534909314bc14d4b4bb27258c928d125e2f57105449d2949386330245c24561312344b890230509))
(br 162
(br 94
(k 8 31 0x7126a29c1369785da7619499965179534518679214d4b12720e6245090b148c1094bd312644841525da7656c2e87f22a4d44ca321524654704596728e164b294d1325748b933166424b522a4e49a91923c17429d212665945b9092e22b41461644a9623889926a464811ca12e4645453515264cad91708f4cc929810a8a429394d1790b145c9aa621214649f93d51c30c99a2a16224e5ad2129a5c4ac96d26a9185985191e2544b89894e264b494d2b22428a9652daa584f8994e42a5091761ae2ccb89493125d4ab90729e4aca692f24652cb387d149424a18998fe2125955b09e5fc28ce51212be9e829c3b9521fd3911927a938a39332e259c6194f27a4d49292f286a88ca2a22c41b9073424eca391529a4e45d8c26085a87319e2dc409592462c416e53a4a16a4889c8a724a4544894619e8b84da124d4d1)
(br 88
(br 128
(k 7 21 0x4bc30d2109f4ac458812d64cc2cc6f94d1354acc187e0c65a8939a20f2678609320bb13e15a998c34d4aa93d13337c5ad2125e1525a85da6249c50cba8c111e22cb78d112727c61aca2ba2752b1c513537c9892b2051716725607e9a88b29a454ae8df58c3049a8df51c24e8b95956c176609b51352742a5732ba29c478c315a0a94d4df08f266a688b8518ee2b83b8df1cc4854713f2d424223c5d16a4585cc8b2dc2966f92d2f24fc811613453b)
(k 8 35 0x548219611be175174f42c9251435244ac538b32de52c519491224c92d08ba624fcb49274542dd590b2a7aaf8959434ec2a4479212d2174ac9822baad8a4848d1749d330c4ae257c9993b51c4cc9d8acabe5253515913d4ec9a93354412d1cc35c8f0c62de598932b617c4d8c314e4fc56ca188b0d620c5398311e4fa2e5fca78b2a62494205272e6286574a78df24e494618a729233d5f0912642ed572c60b991aac943066ab26ccbf94352429d3516e9d8998cf4ac4ad512421be4d49089919a30589095aca37d151350b34ac99afa15d4d5474642a45d45ba924ec0e68a9432766685aa7a0f2469510e24944ed6924212319e50cad9652664f4b55642652d26a688b293316a1644c89f2462a4ad8c1059152564c196f26a3293f061a324d5512e251d4d))
(k 8 26 0x14660a662b4668e54642a4668952ba3955f1365c43f82a4c12be41d2f181624404b713352c5f52511a1ca304d1119454455471434e49684c4c11521ca90846840946809390a92dc204cd0e51be334c49690b24e45495a15d394548cd4642421c4e49712b22b5012ed3513519e4252307918225e4cc569092464949691513b11a8c8711be2144aab21a4478bb19a4845d0388c14cc398548a328e564489852ba2dc5685d0e6808e50cd4d4404bb19e5454d)))
(br 176
(br 64
(k 8 35 0x3042946f9014b446525097a4aa59810a548c2a55d19a1324645b89ea2e30c274a914e48c4a8266274a915a5542e89f12a3044fccd16e1aca587f136464990963443450113348cb88cf5642945ba4a5750918726625e8c92d39414a928a193b46551060a662c49d8cd2aa52c91880a7a575470a50a909b45d5924e2ea9786693f51ca8852a3219e8495d1ca9882ba72a0225c9288ba5a2dc938cf1864ec588791be1caac86fa92254688969824f4c08a493b544668a191719e58c939514c45e46fa461be34a6a16619a548bc9472462f29a84d4c145c9285d19a5880712d4c388b13ab88c110a54b52124cc8494b1296ac81095912a664928910d25289a8a2152a8872a32152a487299e24684a4211937c9e9211a24682648b9822d49194b2921a41829ea421826888ca8649d1d)
(br 78
(br 151
(k 7 25 0x2126092513630c938ad28e2dc8095116227e8a85949c9150c65fc519325c4a1a3233c2645289345cae8304a94845744e4ac8a72c65c44d9230621fc318cf1666896a14a464e50549623948ba6a26a2a49508b9194d4528e51d414a5988492114a548912ba1d48c88499a4d44a8d22464848d)
(k 8 24 0x17100cf4cd914d493962455192a212a26650d5127e59c5a8cd27a455650a54e445c6905895d0d2544bc89115d59d3522a4e4ad8d14044f50904254945ca3901272a589696526434407d2c45189132260c5a94b2ea5d9391828096522a33c625091322552309939442466923296246609470c15d4405151094b4928589a2212464baa86232454950cf2021a5350689329c88c9caac82c4b8a023444c86899a4682ce405432ba4b49e88d13d334939252c4a889114328e30c334458d248c928d114e28cac8791ca4e43448d05f07d1dc5b89713e29eaf8a724a5d83cac614aa884120e9a8918b52a249cb49192864949c99e42521))
(k 8 31 0x194930c12325881d2a2494404a6a7a2024588492a2029c8988255313044b5190c152cb49251014246f89745c2c46b0b11fc2941fd2525a4c42c5710d20d6848c134420258aba09528e15246501524344b313d16a1a4848c312e8b85d27216e5295129c09e609270fe1013043faca2144b8a316e4e4a895d1be3a825cc11be0832929192d0d2494979711a2464a39952be1cc9396912d4ecae8574cd4cc50c9985737cb106fa0252898aa214a9c89e96e9a81dcb12322466f91a0a329c9a9194741462e2809592c49891d0d14bc344344b158c59d512724644695d4541364c91916e4549294b26a2328e9ca15f3124644592d24a28645d5917d48c246ac92527ad688094a2b25745297d2929d9512c44551d1171a22e814e549012ba13b305471436dcac96228e269510cd1ac3447f0cd24c9c8e523a9a8b191a42521)))
(br 142
(k 1 0 0x0)
(br 183
(br 71
(br 145
(k 7 20 0x2e2564b69650b13046685e858a425d53d0a3ab25b43aa5a4943053909eb128a93311a2722949913d2da8b8b28cd3122028ba4e22e49d4d0808da4bcb583d13a594404a929a4b4668c0a664943045ea72272ae89b4d46f8999212ba24d09)
(br 157
(k 8 25 0xe62f4a716e292465350d157448868ae206129d4711a29aa889e85d12a28c9a91929416653a421835d49696524e4bc4f5351353448c861a8e524b199313522e51cae93d1664c53317f5344cca3ae637cb1089037ad63342e97d2e64bc468df24e4ccb29621d44c51711926496890a724f42c55d0b12dc19a589a28a849c9e89f2ca4bc8c8594b55446f9625349c90950c2f4242ac9652861336dcbd9632f4b50b12cc4f91729a2349a8464392921623783aa721469789aa9a12126a4bca692d2c427c4f2a42c55906f264c111737d01)
(k 8 29 0x632e630466859c6314aa38619ae202398a91262cc4c4e529e1254551729a5dc1869797329e186a393d0669868b93914f186334b9a4216659d634d418697a122f62cc17117aa38732c43349b058afa5186b0ea28e468668ba1625b858932292a685e9ca24e59840b4e059962d18a3136af8c61624845e9862424649d0b328e498498c30891212a4a48c318c3055f0e52cc404df2724653506311916e9792734226a2c44c98b14d0ae6194f24e808588c35441625e9356cc4d49313c24cc18c32be2c4a394a1324056b0ba9492be60c5b89917a2cc4e8d10d6a393ea18978589a227a28c8497a17a3a99529a1be4649394d0aea92b58c345c52427a54a2e5346189f1bc53c619662724c4930b490127230c9689318145cc12ba53445cdf4d533)))
(k 8 26 0xcf3448b8952422b4a191916e3345d81669dab248c8b8992a460850ca52762dc90a7a2328a86096719e1a4919270ea2449c94332a575330b52724644ed211be3050108b1be3344891a27a464484a1a5a1e45687513b5f4b99672ba58cad9251174bc4c8aca9249c5253312108b2d4d10929431a2335495942ecac8491665248c96e09093d5c54324c242c48b748cb108c932728a48b115f2762be9292f20e909932c6152394568df27aa191909695d29659c9ea2e9986089f11659cac8b71524649089094a9c92313b0a513e224bb182176276524ae8fa37cb10df18c2cc6f90215d2c4ad0df30c50c9692f2dc3048b90725e1443055915a30c4493914a2043aa46808458d133d35))
(k 8 27 0x2769091513b464928908a922a2348c88c9823352f12a14a2dc8a9ca286485235646449f9220848e21849995d2d4548950fe18c6084ca4a454d10aca8e454398cf2b64cc978cd1be5e44c88a95d3125484ed21266b488aa961154accc9892f252c549492ba24297aa21014bd550678aca7690a461524853d24e09f484a78731be49cb48992464f52513b1492ec6faca1592d48a899125594d12c44fc1be58866a928c8e52024f4750a914a2023045da3252c9188d0a54944887524e254d092122a8b89e85886920ec48ad1025949192b0b14cc27a5892b266594688893043a868a920ea2a55112b117524b3852a424bc8c95d08d395010d133d35)))))))
(br 97
(br 141
(br 143
(k 8 31 0x1190ad0ad0a5284c71be274518c127e335090a35f4968b126209d962449a73221ccb6859126184468a114a2148c8c72fa4244e8b896a335211a24ac2c42c4328873266049887d07d29c1e45e4dc92e4a85394614e2381124aa42b785e92b184465650894e42569c9426085e8b118c0c65e8da126568644c12721e44493a0f21a49c9a22424e48c99a1a212a9088b2344e4a505b521224515192ca494ae8a515a19a988731422f43190237c0a3484a11a22045e8a51762b48c98e9a825a3042944494d23d3508d21c4093331cba94b1462c4c48b520e164848959a22f4368a72e42f499)
(br 153
(k 7 18 0x2042cab385da865e95326a19a0af2f4a74644c46d11922c63810945d4d2fa4654326a4986b94d19a9c88c86ba629586397227e45cba92f4744d5070524349829a91d10a424468c728622e669a228659c9e88b34e62ca49073064ac8b9952122649d)
(br 158
(k 8 36 0xc11351e411e14e608512465c43086d2f45089b1715e46b85891609e2545b89b0c2574390b10b114e608d20f2468850bd28c2f4b519a31205191260a6a254468851422d45e90231c95a4205e5352d29092b2a235cb117a2c8aa8a111e2c4a889b16950c468852624b4639a218e16918e1ae44a6a41c95a424e83c8b117a34e9894a0b6a2e0ec9785125a24c5dace4ec2c907256a48958bd18e5c85c822c4a971102909494d44297f16e35c34425d17336144469690e25d44286722422c9326250c4d8c716a1651d13f22e1366893213605097a33496ae25d88b16e2644992b13a9c89c88b8cd2c56504693b2eca8a1218245c9885098e4ac9a94920e2e54d)
(k 8 34 0x5442eca4889060a8e9aa4253484826a6baa223ca58142a392308e23c29d8b3049888d2861472ed090e2b38a184848f176184918d73049896214e5184796a5e85885d97a4d89917205246bb2a4ba4254c29c6bade6045c86b96a234568a510a26c6f8cd1424c44c909204464212a39850fa35c3894316a464bd19a26c4caca0284d1982b388d09a9626692307f11c338a50e22dc4c866a7210c3d85f0a62462f483136a3931212214519a216a0478811d41f887172b39191572c5352ca264368d7274262588d15fc4d4a49531a20bb2f46689d2921362d213aa487d1769a94e2422425892a2929da8e26a5c4b389b16a2749d8871469c8589321765c8a2a12534b2a0e16e21c26a908bd0f221cb129a4ecb28d72724c43f9091324648b09514e4c45889b0a24e44c9091725fc4d48124c4bc2c4c125a37c9ca5645c19aa185c451a3a908a1afe4c4c7))))
(br 145
(br 92
(k 5 21 0xb6154409492864ac8b9821c424d3313a2946787f1362345890913937c5d8bd)
(br 78
(k 7 22 0x5246fa6a0cd41c2c4bb16a4fc1f8b70a22cc204a51713448b8df24aac85d9491d414b404b108ba424541f93d16e4eccaab2344c10d11424cc6790115e2ecae8a52242ccac8d12644d43a9710bb4841c4a54e41024c8a112a3450904d9a265452840a124544a8b114945d65)
(k 8 26 0x2d50720253c6b9170ac8aca6a908539a22868090914a37c810812da2645b9161a28f86093b26a4e4528af1be59880a9a1325251d06b05b9a2a989c8b7a9a37d350d142422a0ea58ae24752110e2f637c2d48b4ec4f45ec5ed012a63594923ea189a8df45c3d826a5895d296808a124a4e4534991332348e9310991be28c6695312d524459212729e846a120599165b88d28629ca5a8e12a2c47f0b322e0d61ecc126637c811010792549c857966424528a128e264930b74556123c45c688b729a1b453915272254848b526c484bb040a0247c2c5214ac2720e24594913b4cc398a72ba51c22caf23c959090f622e4d91511a2ecbd0b71a223e8484ca8e1be4684ca921a29e89a99e17a9091509914b3441ac59a8614b23e988c1242958455491941325ba762424c49b2c40e6588bd15a29c2c4c12ed45)))
(br 149
(br 154
(k 7 20 0x2c40a5a864ea02534838af09d4e4ad10118ebe8969a2202564a294d2ca4e4a58d12dc928979720e29e8cd11f2fa53429641d450d21e4448610ea808d11595444ccb91591729c84e84b9629784e99a1a22e53d151272266a58830f24bc5c8952b2116a488112f464c73045448fa6209d4049999912f2e4df)
(k 8 34 0x609322744081bebe9a93125549e94510620e305592744c8492ba1e4448284df0b3274730df1743046f8720459be1c4679892a64b51907d304ac9022b25a88a94d16a4f5492c411f19e53c308a754d012ba528cd05daa65149e95d19a5243d88548454d3926219a4e4a99a20bb464bd0891a26385a8ae8652ca37c928609021534546f8a7464449551215244553d19a588a4a624e413a334b13442348c8cd33c202a98d11be5282d4428cd2b239a9a0cf514454812025e8498499662744186891a63a5e0c729a1eccf0fe1b45989925a2dc4ecdf1824f45e9724cc1824ccb68b5296a28a52a628ac08bb1365745688d19a2023985298e182968ab9314543452510a292534df1192e517))
(br 153
(br 154
(k 7 23 0x272b598217357d7b2a252c46559292182ca8cf29a45c304bb1162944689788c88b2c4a78a9854cb16549d8611420ea3c9172545189791a23e9c84a91214b1129791f31d010df0c113a6397211e514a99012320f6978bb162184ae8731725e8479512a65744ea7a12a6680e4751453723c88d0bd28c4f53b1624b457ccd17224aa488399e25e8b89d8d26884bcc113a4f45883da0252c4584ea4a41c28ca59be33481)
(k 8 20 0x14b0bd10722d470a9a5e59837d4b45c3445892d14e4045846f8a323e4fc668c74653b0bd1434042f4990a33442846b07f29c8391f1ec15a8b90728e1b4808c72ec5c8af9432f622c6395d0de5aca895325a4949f94703d94b4252f0c74e54d12f1722865ac5c9513446388a8a70fe5bc59d452f422cb110952c4bca791f11aa98a1a7e17a2e49f96b53454c6f93118e3449f91f27241caf95d4ec51447ca998e5d8848c1162334d58d128a52c2354925a0bb59ca713d35c8a9311160bb4653b1be8bab22a24fc5988d16a31c5ed1922e2ed1d))
(br 157
(br 131
(k 4 12 0xc117a5a45c93f2725849e868a5a4548e909)
(br 107
(k 7 24 0x11e4d94327e54c204b719e47c4d40c6479622649682192e474308b0a621494f48b9022148c88ca2a47cc10b722c20260a722de4e4ad040a6a5248a92d2d65849787b0f226c369651162c28e8a5232234a68992725189c82b495274bb02c49d25a1ec5e94d13222cb29821948f93923a4c48a8cf0b14044689b14a284b3)
(br 143
(k 8 23 0x9d1822b4b294550c31c609830bd4850929615a5889912134450ccd2024549891d15902eabe54c608dca9e909010bb5345a4ad0c15fc5a55d11654498a6a0cf54ca285ea42274484b11322ca6893119a4548eaea2422b2588bd1664c4b50b685ca6a5d46895519a594a6a8629c5889915a47498901232b585e85ea42294da88d13a26422cbb2122d4534cd05d69cd1a720b3212a98c72326f8182588a515a2245a8a123aa69092625ac908d105128a5c884aa61823e88113a62d3f)
(br 93
(k 5 15 0x4d48309b4849527226aa685697a1b439884972a19150954749888b)
(br 103
(k 6 24 0xd10f62145993665cb28732f645c98919202a18b91326bc2f88b2120b31629793111662cbf92d26a31cdf0c720c5a8a7)
(k 8 26 0x27aac8a593127ab0982234668599be2429c8589834bc1013064e57325a4fd592642c25549695328a5d49798237d1709792127ab993f26a34437d175f42cc45d352724fc96a9a16629e4e5210ca2029888d1732324089929a2f65352d0d12e44854527ea383454f1354657f080a5e3449f86fa6a51d6504d4b98535bcc115a54c4a88319a28e9c9121be4d85349c91e1cc569472125149788d17226cbd0df31c57c9c8158d62a66f95109528c468a9a9a2943d89b0ac9625a8809320df2954913514a8b84e5351b43046f84f48f09d1ac5290925425cb7aa22e44046d0b61cc4c8ae059ade6097a202564d106928a264409492a64249c91929a668344b10c119aa989d12a2e489135101292565210c125a9e88d136162568a112f3445349921212e5e95d27212e4491714a2145c87320c1829a98ea184b89ea9e8e88c9312924b49c85654f4844e54513629e26cbd23a2e2474c70c734515))))))
(br 93
(k 7 19 0x2b51919a4b426d2109d304989394d4848588bd45c2b4790da2248e8b908fa6a1421728ea4223e8c84da8e27a4848325a1bea496517a17a8488ea9a45c485310a5404c7045c954d48c93924a1945691d35c13a51c952024b507)
(br 77
(k 7 19 0x5c8518d133c988a989d28a584b11355246f8b50ab96227a6793f5642c490aa20fe4c83452f5948486fa320c74f46fa2e18ea682242e8a50a55949c8aea5a45c4b4ad31c5895729a41c46845d350ca6f868932808428689594851d13d2424942b53126a474689191724e4bd)
(k 8 24 0x17f52c9c8bd8a492d1022de90a024e48c8b94d416a18ea591e2844d56f09d24ca3857a322e42d8d729422ea58a586fa02598d72624648d2a61662954d1211663449893d32a60c4c93f29a1668b8609ae2e4929621312c4a6aa218225e9a90616a8386f8638a31eca68d714a2c4a999e12f1a231c9cae25b451c23c3d92131ca68df12e335351215643446394d272495650cf1823346881850151d6306b0d11622f66787654c4b06528c10618ea99394044c840ace2d841cb114a09c9c86d14d31d5112f52c5453f1aeb582722da9096f212334534c1135344a58d62ba4e45a92d2a2424409251ec4c9753060394d4b15ad1f04788d146284c728a2e4a99172f42e418e9f9824b4b389326a45ca49472322bc31d7b2624851d))))))))
(br 93
(br 141
(br 94
(k 8 27 0x11f4c4539460f62d65b92311f5744e53d0fa2c5212a411f27a4e4a928d870b59472d4449872ba4658905394648cb291d29a50cc387916a2488394d07b464912ea17454525067d352765ac58891484a887120e1463c88b16b1ec918b515d2a4ad9a12ca53459d1d284286589074cc8b8144a192512a8c85d11252c1d8a128e5d48b92323a4e4ad04ed1f0f625c2a58b0fe5384390622c4e5330b1125106909675dc4cd8f13d5f412cb728e14ead89995e48c2bd430a4a8659d170a9246292a188baa64e461cb72da26aa8841ad62ce99854d35464d70630af4649c9832962dc249214ac21c9d96d28657cc396b41cc11712a64f4a685b87b2545d48393d4ec50ca99312a2a586e4952b4398871432fa8b85092126c4ec41d5b1434f4a3060a464848c8b72a2242c49ae2a617354cb71826140ba9da421fcad93f2da4642769e94b50c9996747d09)
(k 8 29 0x464919672a64f4969391334d41c52105729c9286d20e22c2e8ad23a069474850ea1ec2dc549420f68b9ae26a959470999251ae0ca1169596224a8383194e37d3516b26a8b890a3a0d74d45187b16e52c9e8871194ac8b92120e37c538472a41162553d0a19625490728e4cd230309524ad393042a4b904888927a2951723e544498b727651c6092142408d4946f93316aa187711914a153295092968f841a2e22e988b88911426446685295260ca5884ace4d5651434742dc3d91d11f2e48b9094844cc8c9214acc7))
(br 145
(k 8 29 0x254a32f40f22a53102a5312c4652b24549c8a58b697a56438a121621624cca38df2a49590722a5649eaca17a2dc691314d5450bd0a326a9094217a4482c5750498bd2dcd722e33c42a022b42022dcb11124e49d12113a292588ad2623a82449d20235c928b71522865e94715a2849894a2622665897b22e1e4289a72ce4fca992135a654228588ba13ab08534a4a8a248988ae17aac89e8b113a494229150ba6e4c49652b25857d09d4d453c8b8b5a6a80875112424c10df0b541c569490a5424548b11465c8609350da1e4a68b926645c5692508d4e48499a23e2cc5694f16a2a51d)
(br 149
(k 8 30 0x5484e859a2e5745695722a5445aca7a7637cb11125c43983989226a2b8524c1266214c18ad1be5d5310c11745094b27a0a293a37cb10c10b45154d08a171304c493d2b229c508891441c85d0f627c1dc9309a93a24c3d85d0d24a8790ae8084948b92d16a544a68490ba4c4b133c13a4f99a2945442a45094a214ac8b719a24c9293b31c294b905c8df16e2551911713e454c0971122215531160b94d4c12964f4508bd18e3a82e4ad16e41c808df2340a665c998a90fe35c8fa6a5c4ba8cd0c71be304679832b65c82e88d3065d4a6a8a0c716e9aa324c49ea7208b3045e87318e21521)
(br 157
(k 8 30 0x31ca48a8ab2059aea8492d13652c4e95911f1526f8830b32b4a51491723a8a122a0599be5291f2ba9e8ae9494c446496a6a2125b8424a509b21260c9e9152dd210df4042428f98213e5390710118241cd71352a228460d092ea4f490a8a08f9824f8951061943990728a31cb29592124c45099a16622e6081bc5481fa2e4189f11657420d3323e2d45193a2022e88c93623255ca195a13a6787311937c26a4ea0e13e6688c8df2e4989621271390e262521266464a30f65ac30452c4d51f4e4ba94f27a136a195d121146a88ca0a1061152124a489b2dc48527424998b51161ec2f98e09e1cc9c912090ad66392245c31d151430a3484b11390e656c44891142454a395d2aa53d5709f94655c485094042849f9332129883792722e254988b726a454a595a41cbd0a31822a453890a62284484b71ae41d1d)
(k 7 23 0x3a9830d713a8b823aa613a9287b1352f42984f9494e4498b93046788f9092024c4ae949534398c711a0d6528528488a197a5143b9530ea24c6792a3045c850c9d2c42cd4b19a29c6b95a1724f4a58a927e194398d717a5344a9311175851d0b30573044a95118e5245389a97a2844d460a7253447cb92124c4a30b137c1724053522a2c507)))))
(br 89
(br 145
(br 104
(k 7 19 0x29423ce51520a3564929651354e49d0a515d27561099514394b905b9ca348264cf2f48a85494e0bd404538cf2d409d2655911e2e48a8550ba49c9a8613040d621cc11421cc989091362144689914a26a728ea24e11e2dca70d62344d94316a33d1d04c94e2d44e90208b394399310794945b8a19255bc408b924e584b1)
(k 8 29 0x9115514a2b44e92528637d090df4d49e91520217a72826d0114e5a8b0a3a14333c5ca421ca478404e52c41ca678df4c42f44e9312426b85e96e2a411729a52c6b95247c9794313d22aa79251be4cc5252727e588a28d61ec14e9094b20247c6fa6a135202478b51be4948faf61622055b1312b295828a8b8812b259d312c23949f8b0a924c85891716a2f4ab90123e50c53d2b2b62655305b88f16a4944cac28e8194bd08f2648e8b524e9c84857123e4ccb6858a2a5142c57d26a184429271be494b2854a724e84ed350b5474b90b72021028f9330ea49c29cbd0d72748b921424c1))
(br 149
(k 8 24 0x12f17215217a4952f11956454d4f16a2e49398237c404928b70bd304d10df172a693304c9ca344a68b911613a39485266678728b513a2146891f26637c730d11621269892716a35c4d88d1312f42b4cf29a15e398b90d14946fa2e0ad9be1be4e85699e4ec8f9332946098e10131c8f92d1ca564548b122e574b493113351431ca292f1ca575190a5344468a88d12f428a609ae20267845d010a2a324bca593d24e608d120431c7313916e344b910137d35)
(br 157
(k 7 29 0xa74648093129622caf9150d615229cb4951072684a385518b5140f91527a404b108f4742c5351315345651f1724e4c111a294294234a32b647c9891d182534c70ad33c08e6796a2726f89788aa4e5344693519e5e80d6938852962f48108e2842c4a92d25742a52d27a4544691d14a4d48093929a33cd7)
(k 8 26 0x2646785489f12628480909029da924e2948f2e44a85b12f2645684e99e37c18e9793524e4742da9a1194d4c589aa0247c8a9831ca3449f94707b31c3189d304b79535ec4d4a30e52c41ecbd16508e8b8578cf1ca37c5a884a9a514172275171625dc9384b3040f6978ad2ca294b79530965e88ca3a22e45857c8f8cf2948e8a90c624c6095331d5b09d15e51456cc72a62c45288d0afab6689830c123a51ca994d39e37c518b15dc458be94d0a531c8ea4e18e8b8731ac69c1ac5890127254c51ab64bc679ae2722de5e8928d1234234a52fa584808a91011825f527080a6a2a4499022641ca5ea122faca89cb062023954d16754c4953d22a47c30417a3ca121ac8a8df45c135495672a24bd470c72a2584b794d22e8e8305351a2588729434c54b))))
(br 142
(k 7 29 0xd10871a22344d9072a24cc02a9825488d4f4394b489b27ecd825a96614b587d2be27299899aa2564bd29e10e6b946172394908d12be1369194f11e5b89095b2724cc5ea7653868a8e18235c5ea2a50c2dd1f029ca9123484a32ca544a3840a2a50c8f89f1ca45c9313331c67919)
(br 139
(k 5 16 0x1432bc274c725654cad8990bd1492a4b10b11326b866a9a19ab28344bd29a84a7a214568df)
(br 141
(br 166
(k 7 24 0x9e97a1312768f9252122a64d4c79254f44ed332b626c8394316a14e9184e4af94e26c8c9435242a48c93316a6b8a528c119334a893529d4704491928cae88f1191826b9072b654ca482c68f97a5249796f0d61fc49923286849472dc4652b05494e4944689916a4ac58893182464b90c13946f80a8a328f91224c978c117a5195b28e4acc7)
(br 77
(k 7 27 0x4587d2c4484a713256ca88a382dce5242295492e61ca2e24eccd4f42dc2bd3d13248d311212f4a885243c96b2be54cb128e544b494556cd115a0bd51ccc95110e4ec9792b2c24c46692d2f22843c8a92d448417a57962394838b527613d2a2688852dcad972152b28a882bca92c5191be172638588a724c15e6889a98e56c8c93a2420b0a42588811164944953525e9e91914a6b8b29354e45945493b2e22e4668c712634509)
(br 99
(k 5 18 0x13a24c439092a2052a762ba409250ea12c568609722f5351264644d5651354c42250947cad92f)
(k 8 34 0x153424ae8630a74842e88d32e1e43889110926456884afa2723a854a3214e5c8d147c359232ce56ca18cd15e35c4489313a038a7a334469692d65944cae216ea888f9a22469f95b1ca2e43452515e57c8c85791916a3443887f28656c9297a5882a46093d1723449c8710fe494ad97a334a1a6613b39411212321c48cbd2a42d6448ea22c5787f12118ca70e54946898223e2c4ad0a72e424a2a4c11a248cc39652ba8383451f2623945e96e02b94e8f8753343045788717aa1841cd1286a484a8a90b22749888d14a2b49285899a524d702a49f8b125a2742a5450c233431982584ab94929cae8af172495190bd0c12c45095514a50c5c93d2a21a257a661212f42f4af4e53502425aaa25e4b11122e4969192724243e8af19a2642b65ea7a2e2688930bd4cc35c59d3d15a2bcae8b71262f45c97319a57c9c9190fa1a22f5331069a86b93a2952f))))
(k 8 30 0x3042da9693134484893266404344cf26490827a689650ca13c488df276a189f23e41cad8a729a1dc458c10d12424049991f27e50ca9083a7a22aa491f0814044e94d2dc484b9034549595272c4534688c125447c585211d41724d84595e4848f9ca08333c568770af41c4d8b90cf3945494d29413d305210c64fcb595b19e2c2808752da5949992524e4e44a89915e2348494d35c0a1ade5894f3442a5072ca4cc56857a0211e08f29c929072c4c10af4e416268a3e0ea5c826ccf2762b45489d172524a5060a026b8a78a72de5ac569251be5948f93319e4048114515e1525aca7ac2525314d411f52d450909394d42bc808991225bc8a8cf16a4248f8a952c53cb754c5b4730a726a4d826cd11523044190920223ca789f23e2dd4309b2e441c2a4b91432048aab608a916a28cf0ee5b4a189f0e659c5cb2e15e56c4588129e2e49a87716e9382e4af16e3d8a29152124049888f4ecbd)))))))))
(br 131
(br 111
(br 101
(k 8 31 0x1211f44a567099ab22422aeb393326e4b49e8b4aa22ce9f8998c32b459cbb2b658d2929a252a08ac92a2ce54863d2b2668b84d454a4613e909632a2bc85da965889b94a040a42242339625c4a293d2ca5748a899aa62b43a94d2b62b64cd172c652d8b0a98a959cc592d2825453b12b52417624ca94241334d52129a5049117126a28e9097b1472664f9672ba4fc674a3a76212ad858a965246b02ac9f12221c61883484a08bb0e62d45c53d2ca56ca894922a4ac5693b28a274a687555448c8488d4e430c60d2b161484a689aaf262c4d54702cab24fc9d9632a24f44889d95211a4ecaa8a9524a683ea561d533272186274275332c64ecafa522c24ad2d0b12764ad1512142501)
(br 84
(k 6 27 0x2bc5882ac45a4228c8f9392125c4a686118921c5685d92259c48c9d202246589630bb57428d4927e54c4c97e26c9d893)
(br 97
(br 156
(k 2 3 0x2c250945)
(br 132
(k 5 12 0xcf10624c5d94124225a9184c8a119a948909725249f925)
(br 164
(k 4 11 0x814a4a092b1014848a9792aa494458bb)
(br 92
(k 3 3 0x1364842052b)
(br 74
(k 5 12 0x45c9093b14a54c08b484b112d5045a8a527e349510f222e4c923)
(br 180
(k 5 15 0x1711474a4b2941176958850ab2b44a49d0ab81da2e485294d4ac89912623c8b)
(k 8 31 0x116808b515a1d44989d3124094524a5349f97927609916250d01090a66334b284093aac83ca76276c4a2e2b291826cbb14608d135142249622ac3c85090224cac8bf11e1f4519161944284048128e48cb50b113609223c8b17e28c4288a22a368908b196aa182490609b22e256909632c4cd0b11011674d48a95125a53c8b306564a393d2661e44188f17e4e83c901106234b884510a2bc5d89302cea2aca5ec5d86b2da504b89630ea9592d2a24544994722c368b529e56833845a8e1b4ac93512654ca188314622e56a7e12d404390ad85ed4559c22d3d3061e4b69152a220c4ba562d44ad212de4cca7822c9597d0f28b93d58c242958832a24cc8085b54c4853f092ace4849e8bf14653541041a2e5454311757c1a46d1640672057d0da57ca189710a1063c8bf15e28c5d92d18c564918568931024594725a4fc990c896258ca99412465b4362b28f25444c93d4ed29)))))))
(k 7 42 0x12b09093310e5dcaf93d30654c9a9561b4ad91715e4b44ea52534489892f21643c895112264a49632765845295912628ca0822e5889f1124ac4c8a14a5232724248087703e89a9172c60cc439725045388f27c4a87515a292488998b620c09f484b12acad9011334e43d88095128222455a761234a4478a715e334ad894946574419392925cc8b0f226c49890a12242409531326793f))))
(br 132
(br 94
(br 84
(k 8 27 0x4183f88115e28414758456a52204ae93d2922451b26e4ec99a2a48cb68c108d891146264db1022b44f8972764cc608ab47c47d2101fca146c9b91f246304a59330bc91f2420570da50a522524857107b2b48a90626ca315e32c4f94e27253436d1f24228c9996150c5249493d27e50c2da22c7f1462aea691f24210253832a465d48a95d29265448c8f96d29a1fcaeae208a94640afa25e4f54b36c4a53b1492da50c6ba6629617129a584a717e50ca323c25c6592124652c4091217e9b8458a32ac57a022fa1294848d94513e1e4448ca26c488a112915c1b62b96e246658b89822b44a48708d14f23e9194609f48c9491f10129e6da7627651d151372522951706d9424cc8b84d072454528af13e26c448872e252c8f9230761449b89b982ac84e5292c22442de6da8e30450d172acbb)
(br 93
(k 8 29 0x9b2861b613d50ca114315cb898913345c91a521424dc41031a522b43b05526e252a386107247c919252ea524b887923428856494971282448574844fc50c9e8ca4cca58db11a1e56d090a3e22ca489f16a2bc3f8db2ac27e58c4f8284db0c2234b68ad50cb8a52282a59491434849293712148c6596e0ae58c2ac94a6626c6583385d19e234c32460ecb68651a457c50c2b4be9474fccb9a116562436d7f15f63c4cd8516557457d170b70bc5fcab2761391251f28450d232da2bcb8a3612151ca094d0ab36c5ad171432945952311b26c6592204fc48b22519a12d64f4a694f26e30c8b836d2915a5cc9b86dab2a196f296508b588bab2b08a1ae215f30d470c8a365856314b504658b0a66072b689496d48c1d86551416e2e2a1a8e28cac89f18653c6588da761862b93f2820fe8f890a6645cc1)
(k 7 22 0x7f46c4886b81fcd70ce4489136c36c8d936236418752662344041b694a861e42795d0aa47cc33121563185785ba025388d93315630cc10ab296524a79572b64dcb183aa765648b92f2825cc2993311a30d1509ca8647c8a84f17e2b44f8830db28c3a86109b30c5390111aaf84fcb52961843384312e252619230c628c9991532c26ccf)))
(br 148
(br 109
(br 93
(k 8 36 0x27a2843e939082404a285307a2dca912e1242a846d2121424c5a8ce1392a49d0a90cea18a30a916a1d42a5216141649084b0ee5a45194329a404b28420fe484548c213910a454a294324a124b48771a47919a2420fe4843b8a733e50972272a085089d24251c24c8522a29c6693b5441c42d8752a2188a0824a422159917d13e2425387d15624c809452be25c5195119a504b29435c428a3492a0932460e25a8b9af650c6b53913e1f4509251a42a4790965a43b8490c250415ca32a2154668389722280d4388950b4c487d1611d42853910a03896a454338d2152429850a9254318550b63343e87711424861282404a28792a25341fcb914414e274752ca504288b512a1c8908484712e25a875272494a88490fe534484b91524485b94512a154188672da1fc5c9510a116e1c45908a2d45d)
(br 46
(k 5 13 0x7f27c5845a82249f2e4cd17e16a9c86892a16a6b8a10b725c6584f87513253901)
(k 8 33 0x1425b8a31cc28c970ce2ac6888522a24c53828cd114216e3493e07113a534b712629ca88454e408a9f93610107f2741c87b0834545185191229c9c8972dc4294d08a5481c4c30c31ae0bc2796f2248d8ab0c253c5388320223c1cc7f55c1648d856c9ca7e449612464844fc5a8ab1125484094624ca88d107d20c2dd0114e1464f99622a0730d720c9d15547c538452725348086314356ca91610fe918549360fe558809a227c4997e1520fe4c9721d40d712a13e5ab0262442902554c8850c7f0a194646c478952dc9695106a62442ae229ca69391890ea6885c93628616a9fac21324b83aa420ad93e4492329e4ec2487d12e254aa98929a51c4193910a23cb08751a24848d8a755c0fe5a9422a44845a8991424e43f9571a4664408a90d746cab9391a22849d09916a2749c8d132c2d42dc9907528c25ca730c2748a8a72accd)))
(br 104
(k 7 31 0x5185593a06710a1a4518c617e29c5194323e2dc8d172618274bf23e91866a2a02c96e56c4b96f2d2484ab8a70ea468670c64cc428a112a51c458b915e4486192f1c42fc559522c63f8cf0af24c2bc4aa021524f81a51b1525a855957236224af85d2a228c4e87516a4e4cb)
(br 139
(k 7 23 0x8948c31e9992126e468234a11742a4ab1365d86f0a926446c5597211535c5a902156ab82846691a1bca9a7e2364b811a9197e5a42e8a10da4f45a8cd2a62ac5c89f0de5785f88d24c284668ea2464fc9984a95e09d2bc5a91f17e684604cd172a19861765f4ac87f2a60fe408a957c5848089b142678998b52e656ca997112a2b446d231ae6245d854912152af85d0ea334cb)
(k 8 30 0x27c1163888d93f2665f82f83f2761bc978bf03f27ccb0c254c4b82464e87d0da25c42a425b8d6a725488d8bb2b467832c44a42668498274b714e16e5f85599a24d1b0ab1144854720219a2ac9f2761452a52312a33c8108130c16e6589b1761521162a4999b12ec1525d9ae13330c6693f1ae0e265844a364088085a9085d93e5a830854a025054d2ca035d212ec3b89726654c518909960d24995230c678cd29a594448f205135c4854713e1b43b89515a12c378584bb48c9d881202176484b70e225c4d8cf18654c242448851162ac9199a4686584f8ad2245d0254bb23435c389020712eca90cd1745689f27633ca1024d1b0a2a465da422d427ca3186144b9015a9990123620ccb23e1966b952504508b91864c82844fa4232c808ad1323a810a4fca915612c439230921c44e9412022b4458b71125d85d1861525089f16a15512327c5491a6685c89f152a98b699e264af))))
(br 82
(k 8 25 0x17e36c54c4e41fd3f36d1f2821466186192e22e65832d1728699848c30d2127254c9e8e249450d5129622c3f88d1525783444989b2921fcb513a45c4187515a48491a3613627c5b94e1966789d850565122234aa95929a5f45ba464fc584488c49529688b13911f4b4619562829e88f8a3254504a8a6608ba662dd6152429a2c2545470bf48c508a327a1514e51f2fa6d8cb22e2a299a362be50c57d1b2a29b8a88b714648c9989b49448c9e97526e1722de558870be2bc5f9a733248c4a9372f64fc4fa861d430d3313333c2a4cb080a864f5170ab5849291b484bb)
(k 8 37 0x50c5b813f54cd719621c9e92f2c255cb195b25a6d8b90894546786d95630c9b92327645c47d43136a084fc659324f850c5189f2a65249f9235053309f2345d91b1a21d418412536c458955c45089cb325244c8971a22b4284c323445d2f08d91a5182ec9b33c5150125a5045a82342651b36c4f82799a404334750a12e2a88a39a20feaea3ea681335054345c18648c9905053f2651f08118c2649713f2028b8b2a4a6d86797d4845d88d23626c688752741564ec5d91b0ee22c6898632cc10918469862e28d8618cd1d5172724b49794722a28c92951242344af0db0bf0a89720a8a3e404db2ce56cbd953514b0836c8b3442ec80a2e3342e54911e4dc8d136139234ab05da3e9e8918d2a684fa2a19a35c811231466588b93b29a4b8af101123264478b91420c0a2e28c8f932ac94328e454689514cc15547c4e547234ab8b52f6574349372b6524658d12a645c29c5da6613b5848ba7a1a249a36484a9))))
(br 138
(br 153
(k 7 28 0xaa92b2a64bd2115a2641962ec6b8d22bc5f8a30bb2342ecbd2d6524ba85ec5e95d2ec578cd5f4d88ad058976334bdac20cd58450a361614a46f122156408bd932126264d1051c6587311e9093d564308a31265243791b276344c12a45650110130cb2941)
(br 96
(k 7 25 0xa945cb99470ca306559490891d447d534ac16a9097a2569c8589462644845395110e1743a9652722b24c91717a6582a4cb344478a99022763444796f146204c313d19605d09968c5687528c359b116761c28c28d390d661c8b0f221c4a8cb1372f49e92b2d68e9171765e4618b146c2245b87f13e34541)
(br 102
(k 8 26 0x3287524253c9e92d15a584b299922e1465793f1322364ec95a9256426ca109599658420c2d45188328e07f4fd2513f4ac2d56f2c42057913f45cdb0a70d715a51c2d4518a736cb12f21628b85bb022551b0830370922d41f4a32c42c41d1471741528d9252721ac538950ac1c85191b11c26455a561472c45511b2044fc750752fc56c5189fa5616e6588b11e2fc7f0752de2ac6334416f4fc9b9472766d92b15516a8d8950b52a44694f54416e8d88d0c24fcb188d93657826d5f15e5084c87d0d612e46cb10d12bc26ca30db45c4aca111a6189596113f58c468af1424e455a4294851c518c311646c9d9511365f49094f0e25ac0c49091f08a5aca796e1294ac9dab258895272244bb02d492a424aca39652d25886da2e5245d91b2724ed4b)
(br 90
(br 128
(k 5 12 0x5c44b8579560ba4e4b09760de5185597a16e618ab91e2742ac8113f50452551)
(br 104
(k 7 20 0x1962a42d244824ca99562a62c4cb142948949025252b059d3f07253c9b9472b62bca9a522dc3c91727c21ca31220730e2948a48a395b2964dd1b5843c838912252bc93f0a20e65482e8af484cea3a1569c84a53f08924aa89471261962c54b15e4e5410db0a32dcbd)
(k 8 27 0xb14dc4794528e274928792be4ac51d5325e2f45788e94622ecc8a5af230c494a10b717e2c2518aa94513e24a33caa94632c2aaafa564dc4ac4d88b30ca784092b51c0de6197a23cb108f0e64c84ac9b8c329e39a2e176152658c319e2dca786124c4aca38af27ea984ac519622145695322e27c679422a630d214a46548e812a5d9a336c9b88128e2145692515e34658c9d85d25a5ccaf8af12a5551b0caa365f8cf1954848e88f142196a98102959212c4c329e948915441875841366b89313e23c1753b1522649b96216e2a449aaa23a27d172a604caaa58a5653c36c57cd74944ad212f2948ad2962454904ad2929e51ca915e1b651850a760e24c85ea36224489510ba59461a7228a32c8e8bd2a609d9865894723a27c56cbd13b5cc36ccb22e1fc4995315a9489915e4e541)))
(k 8 29 0x9318622e6d895a4a28c0a4ab692962584428951162b4b19a314216e6188d4fc162959952da254b1ae62e66597914e53c058a562bd4727e524a28732f2574539612d6ac96315945c3a8a348418626e57c579529094f47428a22c548a32c45f85193e0faa797914e18650a760a94a5390b71210a92c44f8cf29e2bd2919652cb193b2f40db4754b2442b616336cb70fe45c4d885196948bd1224749ca8205fa769b93f14e4b4a795d2a25e4a49392b226ea08234db2ac2345489308d36d4509d25a6584dd175841544197a808aa8a907d30c4945b8ad17e22c619b629c1748b9425e51b)))))
(br 102
(br 178
(k 7 23 0x5a8af86b9452dc5bca724a0acdb03a26c18c3ba2e256ab88ba6603b8928b91a58850c5196216c5a87b2ae4cc5385107211c3688b11a4c89a89d037a2ec08af23e2241595131a2e2458a707229a468472842c41f4b75842353912230438895)
(br 144
(br 148
(br 88
(k 8 22 0x14328e28e918239b635c5bd170db2662dc1b62de41aaa63d1b0a34fc3f89193351c1248d92e13311cab155236b8853c830eabf82d51b09d32c084db35c32c9f0aaa365784195508e1cc658d70fa2d44f936b081488b8925d88b199266604bc9592d22da658a39b629ebf8ac9470fa2292f1552a24cd5314335251c6d96917668cbc93f5f415e1a49f106124468c18ea19420c5589f29c4d4b90bf93eb6899976b089988d94657c6584b96a2bc5d9ae27e14e45d1b08150c418b926c28e9184ba8646d450db12353c35d1b28e1ae46c2f8772f220cbe9511965d8b192313645d431353442ec5195ec48ba27e4cd2b036d4309f48cb70db0ee53c688ce2a40fe23c419b61524589b1865183f8832664b8458a932c2dc5188d19621c4b8bb0aa2d44fc9b1332a42d4d715545d1b0674ac35)
(k 8 20 0x5582fd3314e6586b0a92244d87508329e25ca189c8ea6d89997645c23e5496a12e11646c3389991a5d89b12328ca108b11b06a4694322e36ca89861331244d91f0fe45c358751162e45a8c320430caa9334ac0b2458a722e2245a8951021a45f90a13a10a234338a130c22c6910e11a9585fa4627c18446c5132c2564e9521865b82fc6187b14e5849d0d6184548b728c17e658b715e50cc48fe0ea2a44e9b60d494629c2498636c5a8af25a449a213528648ca111e28c40845a566781232664693e1d4bb2361565b84489f14625cdb11726c48c5db1208d2ec9192b1364b4b68db0ea2dc3f88922c658b50cf2045d))
(br 154
(k 8 22 0x1466d846cb923445cc113628436c50cb918228cbb08d17645c4a93d08d92a57caa93f156274dc9692f228c459826188fab216e5c4a594722e2bca90d132c172558b091a4949c85d14606191a2e4ab34422e5c8950fa4942895914228c9f13932c4e4a91ae99845cb9312918106548d746c4d94b0f62666589f2465c4488a11724084587f13652c9189997228ccf143065a8e8d89294664c5c9730a3b128f8c497628e47cc30cb28eb481d53d28e2a44e96915627cc11b10d754d4b13f56424413e5f5571576a435c0d2f251c488a72ac4482244ead2204750694945ca660e24945d8c315751cb48b92c254c4f9591ae1ae2e4aca66a8817627c894f4a995714e244aa8b7952918c48d714e244a395313e494a196133cb1)
(k 7 18 0x36c8f9230d719ea595706b4cc9e8af1a222c2bc4b88b2669589113e27a4ccbb0bb0d10ea5249b9612de58cc319617150cdb09595ea9892a9618617623caa9611825f4a19569989593333c4ccd1a46a3851c6191629c5a96124a66426cb946c2ec2eccf0a94cc4cc9f04f9794f47524a24517)))
(br 96
(k 5 18 0x11b0998911724e4b886946cd11522dcac89f27a1a29292f0d148c8b8b1)
(br 150
(k 8 34 0x11b09d54446ca88af1125485923e23e20c9186b19c3f813348cb114e5fc3d85b90255ccc9690db1843f95f1361ae47c449332e2344a912330ca315e2ac4b8bd82a4810a31562bc61962418418aa28ab8841a3e2663596706d93a568b50cb22412328ca915a5382645188119651c618d12c43445b1122d44e96e2de1524d48f17e2bc459ae1022d49b05b26a47c7546c0b51f4619b64cc4d88515a224bb1610c308da8e6896235cc394f14d4cc5d88d8ea2be9d97113ea884c87f07a164568bb0ea5c44f935255292ba52c0c346d472469589a8e22562dca58a32364ec91a4a07f47cb895d08a55c539612564f4678bb2925449a8754e460c9c94d27a564af92f2d658ca5933292584b892b2769f809b2ec4b87710257c558cb0a91574d51b27e5a448c7f056a6a2ed332c468a522362ac5d9721c517147136584678bb26620491)
(br 158
(k 6 22 0x16a28a45c3b9550d71066d9321b63a92b2c44492517617661cb90b130e162aba9a1430a25b9570da26c469172aac685090a31a2049aac24e5290a125438951)
(br 84
(k 7 24 0xb2a886718908d264b899908d544348a129a28c58c6d8ab15e16e1cca883d1966b8891473444d84cae226628a6894d55428c51cd119c2bd172c4284689514ac28e4c84c8ab1465554d1b65c4348a12c248cb511726656a525d4ae8348999129c8911721061625183d0b11f4348a12560b723cd1196244a7)
(br 139
(k 6 17 0x2d46d8a29ae2b4b10bf15e9197d08d55436c6b932254688aa9a12fa2ac5d8892be2e43b8db635291225d4ae871)
(br 74
(k 4 13 0x32c9a8af1462dca297510a2568f89908919c48871)
(k 8 30 0x23e46830d4715347c4fc478b928e9989c9460aaae8b70b1272a2850cb15c5351351a44d5231326885b8a88a29512dc5a8a69325b43c87b19531a5c43cb32186ab84736c9993911a1460a32dc3385527e5891f28e15e9c8851562e428ca703e9322484c8b615155c5b91f1d42c446a661625a830c8d10619c5786596236c4d4ab0fa4e9a20ab9250c651c9597928a09d1f4b72c65884736c99b020294d44c9630d12dc2dc3ea7260418cd716a16e5d87958404496e468b926635cb88bb5bc458610b72a292868a8a19c5a8ad0f26043e9351b4494af8338d13321b655d6f2729a86d1322d45c94211a32c4e4a33322bc3e8b52fc0673449d18d056ade51c5587936cb114255c18d330589a2a886b96a16e23c8d05a9a2368a897e1625da869485889a972664918691422722acb088b1761a45093a264368e223e2fc5c8092688ce2b40dc8b16a244344a3172588688a324a4acb7135172388449324089b)))))))))
(br 141
(br 96
(br 76
(k 1 1 0x11d)
(br 142
(k 7 28 0x2f829cbd2922dcc304492a2e8510de61c174ab4843f8538d249450c55a962d45a4a4a2e2e42425d952186658619a216e5f822c4d4bd4f4a304d5572929094b05d5443f86928648c3e86116a4948713d59424a17a9f976ad81bc5795f2249c9490fe2e4318a90fa51c5a9251a21174846895656cb288f24c186479652b61ac81)
(br 158
(k 7 29 0xde2fa29c4985e96e2d465a8e286bc999155099aaa17acd9a333e5fd6908b28c4fd951332a4a58b5aa62a6a3844a869a853a8a1764dd6d2c6179152588bd17e13a65a4615224caaaa20d70d72c453855a8e4485599660c10654a2e112b18419892f48114726650c919a92f254c409452c660c6b9511e42a52b12329661ca9a72908a39722fa45ca3971524b293b)
(br 64
(k 6 24 0x890ea0a71472ac29cc30a95b46586bb326e499a425845c89115a4ad3515f1e451c5c5512b6a281d5791225f4c09453526646b92b4944cd490891472c4a291f332604928612b65e824d3348c4d458a2e26a9d965)
(k 8 33 0x579562c5212c63446196d1965e85e854c274d117aaa95b28a17a3c8518bb50c22cbf2561124aa3e52cb08538bb0d124c6b89508b09e1e4224bd2726e4bc84a9a2618bf12132d4714752447cb94d41352f51f4ec51d2322e05d9532b655c5399d74c4e99f0b1146bc97d069614d888b8bd2b62c5912ba272dc9453020b5ad26556f15e28d611211e416235c51a425f93b024c8ba423a9a2664344b90d1524958954d53304cc5899f1d45f8bb316665352f250c2888732a5149697d3062e216e1562ec6b9551861dd3526650c3f8ea1124384ab326a4dc80ea4495319635c4e8c316e9a83b30a2fc239b910ebc9830b157c224d10a290868a762e42c54954421c0a347c61cb695d302ad98f16eb386f16a54c61ca728e5e98359405d96218d3528e35d2107217a9985ea2e2e2a486f16e24c5693b1a228ca9)))))
(br 144
(br 88
(k 8 23 0xb8855c555694cca39791614b4a2a6a05d4cd4311213a51d8916e0f26188b94749451cb90c357c5142254747ca48548b924a5255108ba6626c22e5f8a29ae58d231671aeb695f2a21b61c48fb7a07726d7912b13a36c4586330c26a4a94515625c4d9b123e624b695f1862a4bd11f27e256aa95f69c30c27ac48e24489f8bf1ae6244389b0c217cbc95f32c36ca30732dd291350cb4949102fd954a463c5f94705d45c5595f26e4b4a2ac20e2919331472f451832ca18a34a4438bf05d1cc175232be1b6295171562c25e8a39234cc7f17d6744a51f147494b506191216a548492461743c9b11964945c9a3332524998a32f245d75)
(br 92
(k 7 17 0x1dc494538a51422a45a8948ab346284aea8623e468528fe24a5f84a54314a49450a2e2f2919b612936c368a72be1b654a3a15d5c45599530658cb58a92864a45a897266a889491726a28c4b84f27e2bc5091f0be1b4319250ba1d567)
(br 72
(k 5 12 0x1355742ad3304497a28e528a308d4cc8f95229c1a48513348c92917)
(br 84
(k 8 24 0x5f84236c469551164d45789f94e042b58a1043a526b8a31230b08f66d94719622e5585396e28c491172942c227ab5892ba84a4495441294d449a2e2dc2d4a1ade57c4e9472ea134308892d60b51a49496b474579511c45855d14747c16a24d7914e28c5b88e84ea52224388a336c5789a94a9c82848d0bf294a88930c65d53301990e57cb59731162aa9483f8a3106b186319626a99894b3a25210e5aac20891c45b95e10e2bc6ba460fa4d45b4aa93d14a99a7211748c9b2f42fc45cdb0fa29c4a4b72ee22eaf96b2ba4cca889491a12957cb888d51c51caf0db47c4e4a39ae28485)
(k 7 23 0x16f30c25c618248c31ecb58a50ba0ba4d85289b0ba388619462d626cb713348cbd0c32ac5a8618e62144e9510be23a51ca88b8abe1fc4e4a50e20fed18ab16b2f41f449a4a07f4d42f8b52c62155d12948c4fc9e87b45cdb04a4a29391269fa6a2940d227e5e97714e24d3513636c9197f14a65cb885ea3e308b50f226a48c7b10a26a1fd1d22c1742c294a6a2aca594512954447d8912648c584b72d657cae8a510a4a89a8468b7254af)))))
(br 72
(k 2 2 0x29cdb)
(br 109
(k 8 35 0xbf4749a82d4692766949f96d2be51ca68a32f24b424c610b18e64ec3b848d670ee1d49d8ad1469685a92e0fabc8832c450c3cb1a2762a4890892dc3684a90a0b896d29ab48b124cb908725ac085a93a0e2285391434d41525094e9481cca923e51c499171424d4539160972d4498a7112284c29573021b42793914a2f49a89d23a6189485196230c458a7112a482851d5d41790fe58856a2e29c3d85d0b50c3284b710a948bf11a58545011f095164b89493121acb515a58885172ca95f4a45093d14e4742d57914a234a2aa25ac0ea9aaba2722521725a89d54418458a6a2dcba89aaba16ea28bd11a4b525)
(br 80
(k 6 26 0x1869a92a5e448d170f62b4368b9272948a30d61745385491a2864d4bd0b122c2c47914a21417a4d5292a29285ca3a5d4a595d)
(k 8 34 0x4597e8b84b27e2348f9471462b4318b72a24e80442b465a6a9987b13628c1843910a1c49e830a2e21c554a19952de1ec9a8a293327651ca1957146654569ae9186b9230722d58713324c35cb72a44d4750919332a4c48ad12a57c8f839096174a38b70da524bd016a5152312654a2e6742d4ad0ea2344286d2a2b885a8498b6a6a664a489d0a96245b8ad2c42e8752e21b442af213545c2f445c1389d2c44688515a54851926162a88951e41853906117a5389a8b728e48c579831461e45e9860692a4b94a44cca502a4b92d51d0b1494ae82a40b21243896a2b4579332c430d3d0c34d42e95f10a4e5290a912ab884a8ea2aa35d4914e5acae84ea2e2942a4bd11711692854a3a4b4ba94b4ac1ae2d49e9872f21ecb88872a44585a9432be2ac3d88b45c5385a89530c5a52515a174349391721d44286d23a2745285a91724a5e8548c257489))))))
(br 101
(k 7 22 0x9f95917a588c32ae584558b186bade27c9b94f1862ad471461768e84e8ab404204244959622ac9c88313e55c52d0154c102a08bd4cc4cc45a2e26e4745ea460ab09d52d5902a4b11229985914e66cbf9025c4c48a597617a2ed231531e49b9451712aa2ac68933152a881e53351c2aa4cccd89f17a5c4618ab2c4a3ad21569c85596147535)
(br 97
(k 8 24 0x2bc17a4783a8a713a664588bb2ac5757d2a61564085eb562e53304796f25e2e5336ec45c550711168f856423c6327e4f41d5572fa5742a85dac21166b9531029987928e2e48eb1608b17aaa96129e5149b94727e2049e87923a6245c9532f221d6b0af0aa2e5710bd2a62e4558a48b92045084b89d15e2549c9531723a85d86345c204a30ab0e6688958ab475430ab1462562ac564bb0b522c3c96126a5891d1435e4688a18710812ac9791d11d3444e8ea1025c9495441163a8511a2524959830d22045c96e12627450cb112b1764b85d94654d5f)
(k 8 25 0x5883c97a27c4bd2b28e47c296acaa2156418b904b97a348a5abe1465488f96e1164ac930b758c9f80d6998d24dcb59431461245a48931221c5b8950f22821375641f96b2c222c9a8970af28e15ea08958ee2fc5649a93e28c1fc970a950c35956998b708b5c44395f18314f5c52303893a174b895f1568b9620911692fa9a87714e2663e89990652451ca910e55857135584af8b714658c8b853a465e8a885e95250d4508b8a34ccb92ec1c4518225512865e4b589f09314e5c88311655d411432f429ca92de2fc1d4b726a35cb193f2041162ac548952c21d45c9172a25d8bd27e28c24c9188b12a2f42b9352c2a594311e2051d))))))))
(br 128
(br 139
(br 113
(k 6 24 0x127292505752de514b99813264f4b495d2ae2ec9f8126c38852aa1f43d9572a4b785497a65865a6613e2844e8ce1364597b2c62fca695b)
(br 111
(br 101
(br 90
(k 6 18 0x15909f8e550d292762529985248130e2a4490732244cd9d0a5933204528772762a55b1412cc52c908a5133395670b1312aa8394874ac0ee58a7a133504911292fa3c915)
(k 8 29 0x2942cc2cd3d09d2ac24d212a4275590458f26789f0499521dc4589e24248855912242274bb0ab1224382ac810770be2ac4b88f13e4688718e4549e8d613a14b2743b88f2ca4ac8c9662acc3059caca925e463a6a1021061ac4390927e49cb4a8611a9988904e89b13e20c498bb12ebe93515234849af20f21182f96610228a52454ad13517422c9592726613ab08590d2214a993b3025e4b49092325b44f9152ba5549e88d29a244528ea10e49c99852467902564528aca6a0ce54c87186a5843a5627c224bb27a1754104695226a528ad1865f816630d5f4a4c595d24e5cc6dca91125a4378b094a24ea982a5355ac2a695b42256ba82bea18574a49e9755648a84e92b27e8c84a58b1229084d5452d25bca98c3ab25853b1352521525149a93d2744fd751122a6234528772ce2ecae921276ac94d4ccb1))
(br 103
(k 7 33 0x9a82ea26c2e902618972d2464ae858a421b4428b092a295430ca5bc3b93f25e49c2ed1f13b116a98a9ae627c1768f8e615a639370b122457806b19cba93d18e1b49789530d430b147c529732d656c4d89326e224ab06b20c2cc91)
(br 97
(k 8 27 0x54d3d2644ac9a93311a2048a942116a096128a4841d52908b0fe5583a866132208870810d235840ab214257819c508e62664188b27a2643f88f2b652c4d8ab8358995ec459a72ce159204948f209c1c44b11e1568f88e17d11a4548126a2548c9694ac2ccaf10e4e8358a52ec1029a94908a1443a91f14a4548486910e26425e132418870fe2ec458270aa1dd4111e47c47c390f22825284e9422341e53511c0a5afa1dc4688f2044583b0aa28627445ab2102d089a9425a48488e948948365683984daf64986384a94a2ec909350aa5645d0772fc284948ad2fe2bca184e9560f24993d0fa2944b8948c714a478871291dc8f894a4214a296be95d0fa4552b09926c5f8a092a5a4b515b0b30b3274bc85a8f2a19532d22fc19c7715e2ec458478a28ae594a69412660e49aa7617e4d85293328a2bd2b11f12a22c9592913a4c8949592764acc78ab464b1)
(k 6 22 0x52cab27a2523a9832ea464448598439021ec359ab306a08794ac4f85592205494a958912ec2ec5591a0ba4c8398ab0fe5885995e24c2cc949692aa2644789b2424f4b50731261ec2f97311e2ac368e5106ac93b))))
(br 101
(br 70
(k 7 35 0x4cc4c49d99934a594a7923256474a496f2964d44cc411b64bc9e8b128a264a90e527415272a7e0731321b84928a428728bd1b42d83945b6041ca9a9231b652ca48b123a4bc910979ca9382945f9ca90854a8612650c97127454b08ac98910a3945e8cf12e2b44fc890249ca59d291271ca4745e87929a2b49491627cbb)
(br 114
(k 8 25 0x13d2a62c2574caa664c48a9272a4a29212b20bd2b6ac9454645cc631274ac464ad94b5045a44e88922a5e44c863242514ac9414ec0bc9021a42a8ad2a4ac835a321d494a666244cd4d2fe53c6d8632569a857c7d26c2442649b2d64cc2a871326274b394d26a1cc23c204b52942d49710a16a0fa4ccc9ac2574989892a6464a69350e62444283713a5485a9330da1e44894d2ce2145e8a524e31c4b95a0a52b44b8cf3665643287328223c9a90616a6085297612726423c998db2be20c9f9522b44e85e9762484e8971894bd3b0bd1d543)
(br 132
(br 58
(k 5 18 0x2822b45998e4a4a795310e18ca684f541112304488ad29a594dfa864ec9188b2ce264a5919)
(br 94
(k 7 16 0x24207250c3088b12e286568db29a26cc7081136564949611561645396a24e68850c472644645d98259c25e5853316726627d43276266a98448db1cc36c8b0db06092e225210da538b6a4603da5e27c5588f0e627a4e24e164bf17d2eca9)
(k 8 28 0x39933264224970c718c9f9021bc498bf2461265485514e27c4d80471ad271654fc2c8e60e65489717d31c2a4a18852765ed4d0c75c425d670b515245893a46484a512733a1c431d4d3442fa639760730c626c99514116408bf14a568528630e215a50cc735a4ec499231362ec5f42386d17e48c6b88b2646d93a29607927a29c13ca92d45f8a58a948450ca299368452da90b559c4f44915a26645854a7e286639022424f55329a03c95216a9092e5a42a4c70a918e274a580e1529f85d0c622c9313312e5a4b79570e231c438d1312378499360a6ac24cc8b48c18e2aa999312a43c87d28a5942284929a344358549121544285114e30c5985d36c126549769482b52927e2cc9e94125e6fc1932525145689b2ae3894b1324ed4319e29c3b89316618c2a96a22c91856976ac82945d8db504b592327659454863a9a8c8938472e22a4c1)))
(br 166
(k 1 0 0x0)
(br 140
(k 6 23 0x2144889f2ba184558c12d6274a2850d352a42eaa98911525fc3b8ab3124bca79452c44d499a7611e9189a8ab5c493a425942fd4123a4a44c875)
(br 138
(k 7 21 0x6f12f2da5ec5f9270d62fa26c5d0bd36cc70f22d6588488c10bd2a449cb11271e48f0ad176224b48b116ab8831d1d1762c2b28ca0bb2c55911d12349d410bd1821e47501391e12723cc127e474ac9321522ecb692751456449cb59825581b616962564258c70c16549d)
(k 8 28 0x7908f2a4938549121523041bc892b636c9f82fa5496b02eafa49d4348456a3a5c4b287909986717ca50a522c564224a91265245695b4d452c9e8ea1829598e11e0754d4ac98e4fcb89655bc2a42ac26622d2129e4ac6098e2b57d0a24fcb29712b21e55d054815b125645da6a5c4b1013e2ec3586119ebe8b327e29c4d88b14a48cbd4843c8ac9621d55305491228624eba93315aa48baa7e2143c845aca5c4ac8549261529a87520427e53cc68bb27a29cba96d2aa6e4d49530a9962ac9692fa2d43c89a94a26c44a421d4485492742d42ad495042c4549652d226aa189aab2a282743e8bf37e1bca915a14b24e5bc1a953079215211b62869995b256408a195310a5b4510b515a458498ba27e8e89f9a20aa93a908d128a2d5693020c22a4bd0ea94899)))))))
(br 96
(br 97
(k 7 21 0x18e5bc31cb0ab223a3c9531435a42c52305512a4dca9844872174508472464ecbd0ab27a1dc598a713a22c9d893162a485581ed434d4ab93b0ba4bd1915905da864bc4b91f1163f9572325bcb8aea1128a94d12323223255ca588b0ea50d332762850909d8baa289182e9150f29993b1164c82ec2248f15335c458acac22a6978a5a7648c3c9090bd4642ec77484a294d1c463d2b)
(k 8 30 0x23a4c4a491924e5141620ee3993d23a24c5788e98e49d2125645422d532e224eb289091908f4d4bd1155144853f13511647cad92b262554b896527a5fcba98909d49c116b095250c57a462424649ea1259872a9a04a8ca26a4186915e1f43f8a914348c3789a922286448ad12e0de458a9a662c2b79622844997d0f622a29cab08a962574575434dc5154d2122be0d75645ecc4a424d5371612ac2ba90a7a0ce4389a95f52c598425374fc54cb10a945472891a4e1ca958acaae5e86653513555ca49590c625c4989122a49c9593a5d85488ca662c45e91d2f657c4cd270fe15648cbda5639499))
(br 147
(k 4 6 0x50c7295a2fc17a2952b25e6388b)
(br 86
(k 8 25 0x2bc2ec9b10a24445863ac65cc9f87f0679ca1b66390613691817a5d9ca23c9b91d25e514a90c727414323c8f9ca27c5892326e99823e5e88b2c229c5484d92a21ca288318e274bb42420c99a2a21223a638c6143394930bd11f31c959661025a82cca90ab464ab95f1622049a89d18e36c7297e24655c948a19764c450c8d0da2745a92f28a5bc9d8db25611d2823f8af29a4a4a493114e2cc9b92b2ce15ea18a19764ecae9194cc204a10a122c50c9b1624d4c3)
(k 8 35 0x5b50929a634ba9451ae2445fa9629cab919057850d095ecc32ae5bca28d714e998833062122849308d5ac8f1621b65ac23d1909d31cb30424af1425144c91e2446b8cf1622f4710a598e35c4196b16616c399732ae4d84c48f2ac1332968496b136185432d429663814a2965a8992f62748f30c58a865bcab8af11ab1863aa62f631c1fcb19b68a85a8bd2ea464688cf26e54ca1ab612e9d899863a8629c578871ae2ac8a8a52622664c8849a254c4cd3b1292d45895218e18e9994314235c5593b08f2d46790a25233c16a2524d8831428497a9f861a560c750c8f92b27656c3b96f0c65144189d15654c5a88519e24ce5)))))))
(br 143
(br 111
(k 8 30 0x13512f4a490a562d45d859a9618e3c894916564498a311a2c49d85884e93528e554529392a24844ad5329e5ac23d6f07350c570d0a42518a69212a6c582cc414bc02b4ac47b16b384ec8f52c4d44d4909423684bc9596259575129286418484b11394d49589c9429989d8b5a6a4ac559192124e55d1390812564d5290ba59cba89516a29a5295915952cc598e6184389516a204978931462c4ac9652764489a92213b0ba4b4979431021664e89596a1b454d5d0fe619471264cc538a31ca2a49f93229a166559831322ecbf)
(br 151
(br 114
(k 6 27 0x146a992305331caf9b65cc2349496650c5049989515a53c4e8b70fe1197b2b618ea585b90616c2585f14e21c4b8418974ac49823cb32964cc639a22465a823c6396f2ccc10db62c29d3b)
(k 8 27 0x1a228c6b8cf17e29ca28b112e4d4b78ad06093531c274a50bd2d413a63897454a688aa8a18e3c890a7223a5698602ad212a21a43c919106618ad1152f4c71620bd5644e8d112a52c8a9752a256cc128a474a6a6614694854d2118e22abd95b25236c5194b2cc4682a69098e4a4b788a9b65b860932060a42618db0e23443188d2864ad3b056a56234588a71324ec2349729a4d4b79430b34cca906d838a665d4428c131cad86da3a2b45889916a4e4a69414b423c11e2ce4b5332942a4bd1192b43a85b03991e3f83449094d156998a91ec2f4b725214a2ac568b72f6a188731c4e56311a2142a4b30db4ec4cd4b0b726430c9714b252264b58a8aa64ecbd8b71a22a4b50bd0b34cc5498284836c3d89313a2dca90b32326094326a4ad23))
(br 156
(k 8 24 0x9b8b7829a51a6e684bd8a1a825946da468492d24e4cc23c9b9ca1763954515d30c2652b0c1484a382ec4cd995bcbf8479ca11e6d8ad0e513a5292b4d40e5504849b6050a8211c3c89d28c428d10fe2a4a6a6626a938ae9270a34844294d2ac2dcb30ad186b18619821ca2dc988cf2c62ac6195f2b248493a5652c52d4728a638146a79ca3443c9410e52244c93f25a56ca597b1ae28452c1325489f1261dc598a336caf94511e2b44b8d11ca8489d96a13255872a4233c2b66d8d116652c968e531c17a908550fe2c64492d11a344c312149d29)
(br 138
(k 1 0 0x0)
(br 132
(k 8 32 0x6d8a28e60db504948a912661c9196310e252ac8790ca2fc599762ba618d112e394294c712256c31c48c2a45087110a9496324e5b95112e234294097124bb2f42ecb32462d53b091966688a083d8bd4a4c30a098e4ecad50c14635d4352c30c728ea1461ca30cdb0b33442a4d710a408968969232eca59632a24849393128aba8252a693b4fc5f97519e25cb194b15a394619320db50c9d9230db296518e516a25c5589924e4784b85d99730a57cc497b1665c4b28ab1a252ca99212da5d4bd24e274639453044dc6097d28a2645a9532765ec9394b51c5049f9431b648d33)
(k 8 37 0xa19caa78618bd2624b44689f0e61fc5891e57c4587294e2145f8d136ca89631294ac344b32b21caa082f4a08bf2a2464b196b394908d110223c9b89d2b222422472872942214a08a91a222cc72dc29a62535282ad8a6a961865a92728e4741764a4514a313a5ac408d13953b0c324e5582ba30cb195931e5ec4f8754849588f07931c309651a24fc5a94d306a197f1351caa28a9a8e4c42c52d29649c8e98214d17a5bd3515260cb3861a4225ca58728ad1ae3445f9b62ac5a88c97621428c729125a49d856a4e5648ea66095a322949f8e52622a4c7146514ac8db0bd484618b15d414b36ce5264302505532622869498934a66417e23ce51b69689f9022869b89d16a5d4ac899a9630d23))))))
(br 166
(k 8 30 0x54a9604649797e2cc6084b4db50c50cc329eb784b2bc2f4cb15328c2de50cb19b654c8d1535248f0db4fc5ec608a119e27c568b732e564248bd13f0fe3988f17b10a6057504d9462dca39813064bc5083d15a1d45297510a27c5495e50cb79891269b8ba85485ea864c450851a72122a08510ba1c43d88516e15c5f9894dc2dc6902a5371065194a36c598cb15a5d836ca30bd96e2ccaa94f2621b6c494363454d6d0db21428c5495b34436c2d8c317e1e84ca5a0a11246188f2b42f4478ad32d2909b92916d54c9f92d26254a663950926a9191d)
(br 145
(br 142
(k 7 27 0xa1848434982b097911a464454a91362dc6d8a48a489a88a9275245ad5919324c42a422a43492b0bd15916b2f5211862422e92b2865d98216a4d88ab0236c8ca6e0a4a2aaba7e0c1485330b382b946609412b22344d93f2564c828cb727e4086095a127304bc89911a26c5b9431b64d48c8bb32c2f25644da5e264174cb19426226eac93d2c22945a8cb10233c4da424acbc9191b6ba8182b088145460d272564fc328db176968e3)
(br 114
(k 7 17 0x9088c84ac7354cb30c12fc4dc8b1532dc16a51875122254609a2146166ab8a0a6e26c95a2a08f2662d4689669784d45f9664e89792617a50cbb05195350c5f9152b624c9589d25e328ab92f2042c4548bb15a4e4998b52829484dc5052f2528c88113a484db)
(br 132
(br 148
(k 8 28 0x16e549b61461464ec3a895142a1823cdb2dc5d889102174bd031aab9b6754a90da4cc93854b122cd53046976ca859a426142a45d88d11eaa84aa5a08d05a5b88f0ea22c5986d2964844093a21428c4fc5193327652c4786b32e624939374e49095512626c5d97e1466789089b96e6182f4234a92dcd10af17e5684e4116b68a315a2fcb394b584c493116549c2fc90aaa05a2652d1210ae52c969651465d9523443a9960a32f41acb314e2dc49c5b9ae2c26785b97e1a249d5509924c1325e8cb26c52cc30aaa965643997b27630c458b7166214215a130a4cce289b15e9086595a2ecb502fcb724e9d93728e504998ad15e5b57d)
(br 78
(k 6 19 0x1b63f84c8bf0b79326d8631761a45096e166938292be9328c89b027c2c93218c508bb2bc8d0bf204368951a24843a8a9)
(br 93
(k 7 30 0x1cc598ba89ba864fc8a9272764ccb697d0a91ecaa92d5844989b13b2245a8a10f224428660aca26e50c5993f0925f45f8cf28c2f49b9273064ec3da7226e468678e22cac484490a0489465e93f15e53c9994b10a2fcbe96f0e215c6d869504568cb)
(br 155
(k 6 23 0x15d5ec7b55cc593b2b6694cb8548af10a27c9b1a25bc9985ba4e6249f8564bd24e5bc9f98925e4cd1922a2ba9c8518abaea5744398b27656c4a851a8617a5689125ea088d0b755450493)
(br 70
(k 4 13 0x266478552fa26cb79591862cc1b5312425e885)
(br 71
(k 8 29 0x17e33cb30b332c2bcd10b717434875051a8609d9465a99619e598b08af26c448a70cb2dcbd1572866d832d211662b4618b5ace4b4989472965ec9d9552725046b8db1a299828ebe832c518b75f4a18af2ba9093122a26c569392ca5e89f0ae1b6448871262cc42955276624a90bd05e95e1312bc352aa1314bcbf2761dca99b632c17eb2a4e05ea7252c4287310e55c599b65c4b588311626cd38711122dc538ad24e1d54112720452cb50b38fe2fc658c116e618185674cc50c2fd2753d6f)
(k 8 33 0x52ca189b0cb05b57519e4fcbd2ba454a31a230c4fcb70a906b8694a59462b4b3aea58cb6a5e4ec1e94714b4fcbd3120bd28c598392ce10c538c3126a08a0aaa10eae8a0a2a46496ac214224e1fcb54cc2c23f8db5bc27c8505286732c4f86597e2cc3587512633c6892205497a20c4f8d11412dca313617e6d8931863990228652cc11611361dc3888508129c598490ca1525f8ad2723048b0a9093a822a4810d24cc3a8c115c28c22ab088515a2cc4590256c658652fa26c8c96f14352c6d5331b6ac8af)))))))
(br 148
(k 1 0 0x0)
(br 113
(k 1 0 0x0)
(br 64
(k 4 9 0x5b85b97a2a4588ad1264ac458c3)
(br 82
(k 1 0 0x0)
(br 70
(k 3 4 0x16126eab939)
(br 87
(k 7 27 0x2dc478958a302c54b28c4d4b32e227c11e9a86f08a27c4389317e2dc288b322c95a4222a9f81acbd10e52cad8b713e938a907317a4acbb0bb11611e4acbd27220c618ca608851492b426e6093201ecbd272608b34842889913e24c568b791510a4f4a5939306ac95b15236c484bb4cc4d52d0b15042d49d)
(br 78
(k 7 31 0x4657d0418bf8870fe2b94705a5d4a4a426e4c18a58a79766e4cc9751355e48a85d8a2b885752118c176a782d2921fc4aa864fc53ca196b12a2cc4887f2ce22a9fb5a6082ed211360b48c87916632cc31a2286454b50a32645692f2c40cb4644c92f5645687f4cc26a9d8991d44ec99a7204d4ae9765243f93f33e5494716a4cc518c32c48aa5a1614ed270996542ed41)
(br 160
(k 4 10 0xbd05b97a5d88f0b332c4dd8925e4643a8db)
(br 138
(k 7 26 0x55c6089b8b109b96e15216b5ec9397a4ccbb1272cc585190bd30c5f9820c34dd6f13616e264b50c15e449c4aca5982978beada3988509bae236c5ecd726649c6515a32c4f432ca497a27a9d92d13b4dc618b29362b42f52f0cb232998b71b64788c88f1524dd391ad2ca5f45496124ec484cc1862cd3323caa93b3049e9390a326c4e4bb0bb4ac4ac651b64fd59)
(k 8 23 0x254871492ea9b94b063166316a589f12a2dc288450fe4782289aa6e9f84a87d49c99829c8f35a22c4a93f24e4cd8308b2d413b28c4d54b116152464ae89aab265851a7227c22d7b23cb98bb0bb35c4652b021ccb28d430479462ed710bb4fc1f44649a94e23cba9711421a42a4d711250c464c325e4e53703f8891cca18d726a2544188f2dc0890891a57d12a2848f1762fa9b8b729e3445a93949c1ec2c4a30d649c4585bafe2ec9f9712ccbd03e81a5490b7564733aa1b45a97a15c659891594ec5d08f08b18650c4fc9396617aa58358b62c250d3b4d4094a9a921ec9582329a9469b8ca9265c475)))))))))))))
(br 97
(k 1 0 0x0)
(br 132
(br 109
(k 1 0 0x0)
(br 172
(k 1 0 0x0)
(br 184
(k 1 0 0x0)
(br 73
(k 1 0 0x0)
(br 155
(k 2 2 0x9c8df)
(br 147
(br 107
(k 6 20 0xe6a08971565e89d13e658bf2722ec5b87511a0992aa2ac5b89f3425f49989996d3425a52132c9ca521bc57859982132a395d)
(br 167
(k 5 18 0x54ca598928260c9698712a56d292fa5941d52f04cd2f2da4f4b789f2f257d7d2caa48e514b4fcae947)
(br 163
(k 4 15 0x282a49573565ac9d915152554a59211a24a4608e5)
(br 101
(br 148
(k 6 19 0x6acdf9313224b4a095f3162ec68c9096928267cc888b3164c45daa65b8b2a962a6aa840afa2a6ad850c814cc2a4428ad26256c4c8d116e5f8e5)
(k 8 26 0x2821434bc5d85d4b09570c657cc71be4fc5d814640ac25a4ab9552be2649d09d9664389997ea0a9227aad8a0ad617eae8e500c2548d12a29d8e518e9788b176664ab9553224c4ba94154c294154cf1be1e4ad8691ca174448c12be292548d152c276282a5aa64f4548e56249080c15849ea765ac8c96327ec599d13d56cbc839897112544728a4973204b18a9a2a6745056b2324849ea5e4e454d3117d20c4bc525412724849e99d262464a50a999e154989212722ec7289713e304b312f07323cb989717e22c5989f2be4643053d17639420541262998b08b0a5e13d4bd332725acb2b1e18b4f43f89f1822b4b69392ea63c9f9311412acb28960970aa5dcb58a915a6846089f2dec597933a4c4c70a893b4bc9889987f176545411ca484a9a865e87284bd4111ea493d27e3444f854cb51ca9d8bf176484b7))
(k 5 13 0x2d6266204478c72cc9f8c1149594688e52ba1be50c608b725e1dc47aa62864a55b)))))
(k 1 0 0x0)))))))
(br 147
(br 138
(k 7 27 0x9b97a12b2664bcb7aae8e89d1565044785894905d1552764fc46a96a98a5a8e17f51ca48a91ca478a989617e51ca492f2ea998651494740bd47533232524438b731c53c4c4c74ac2c42c53b2921a463a8a1ca4e9961472424f4ad93729e57d7d2921d45782cc9f89d2645885e8722a4d393317625e518a095a664b48c72be1a4a4a961491a49b8952b61e456899474378a385e8b14ccc111a2045bac20c7504df)
(br 140
(k 7 38 0x17a07294950c1c86d2d65b4ab89117a4e4ba872a825749914f22cc887297e129394790a627ccb1762bc5186595f2a64a4c70ad2d66145b95d17e264639be116608a2a7e4742f4559654ac1466590e1331bea096511e1d4468991822f4948cf2542866f9621be9d85fd5d166908ae94125e718d7)
(br 76
(k 1 0 0x0)
(br 149
(k 6 26 0x33a4740d15245094f4745f4579732d22cc9f8cf10aa195d31c96931059a3ac582d499aea568224a8a86a085a9621969d860a6e38c4e94509996b5f472aa64d46f939)
(br 160
(k 2 3 0x4d4a4943)
(br 178
(k 3 6 0x32c948a4a5e5e4b4957)
(br 144
(k 8 29 0x4e4c498229e6f97f16e2962ac3b97f1022dc9a89b17e53c6397a1352ae2dca1976a985988b1822dc9d96b0ba1165e83f897276514459ca0fa2a86d1291e44284e53514a4886088110a1e49a88a28e4cc4089b2862ec9d88513a1e45baba0488bd31c7d2d62dc9d8a507d2eca909ca6a2f42954b286296609a21163448d13326a5a45a58928627c9d9621622949c88927a4c4549892522984a43f9952ea26cbd16e574294e51a2308a39352e62aea193337c4bc5242040a4975844388513a5a43c93d13627a448d11625152912f5ac9c8a52d4cb04ea6a624162348390a25d49c92f12e50c5187b13e478b516e514d70c126a2766f9392629b834415255a665cca786a4c72246248119e1129d996312cc96f14b2ec6b899a6e5e431c554a950c2ec638f214750cbea9229e4cc458a14a432cb70c716e2ac4a8a10f227c5489b17e33c6b9731464dc9d84497a5a8af47428c9c85ea5e22ce3)
(k 5 14 0x544a396b302a193532c9b99130631215653d4927e1e43492952cb497509989b0de1f52f14228ce3))))))))
(br 160
(k 6 35 0x4c8ab18e1c4b787d15e36c5e89791e5fca79670a54ac4ad4512b2dca9a324f42949512b4d450c97a6e2566786fa522fc6893b2aa52c9892d16a2c45d8a1)
(br 184
(k 6 26 0x1212a629c5553b16a4c49a8df1a25252f2d222c4d8bb06da5e5cc4d53128eab88cab61b65595d1624b4a286594f4a42ec6d94518e51c949792ba344a787717e26d3f04c9963045a8d12cc4bd4b)
(br 93
(k 5 14 0x12b1150770fa8c8bf2c2a78959be26e5ad6514522ac397913513aae89496a2569f94b)
(br 165
(k 4 12 0xbd4bc678d117e5a46389b26257c6093b)
(br 138
(k 5 19 0x58956958db13a57ca887f136574b088f564408c717e1664dc5cc6385395623c244b30ab28d2f2f4bc8d1)
(k 8 28 0xbd30454ccb13229e948df4ac518518599430d66586591e252568659394bc32d2b30a634b489908f18e4dc5789513a27c558c12922655d2a226a1cd590ab514ba8514cb30a6549c9612ea5b4ae8a32ce544ad96b1221d44f8af25e6f8548a52a242a6625657453cab2ea28d890659291664bc31d391be958a359425e2722a4ad2c22ccb78a316e9a899a7e5444c84bd6d0f25a45bab22b2408a8a6e5d4c48409355944bd29135514db031c41a9e9792b13614a29c4bc42a5222c584428a51842dc7132c4a831c5188b36ca11450cb2253b0f22446f8514999962f4448912d42446f9661960e65b9a20db28cb112b0bd4a4cf1190fe20c6585ea6637c9f87510a5bc9e9452766081ac62c9c9430c2344608b11665dd9333e37ca3a66604b78971369a84eccb2fa51cab9292ea2529c8df2fc37c51a6e9086592b1434bd31032d3546426a10a5492b32c6fa66102244db26e3445a85ba762c52d)))))))))))))
(br 132
(br 141
(br 113
(br 99
(k 8 27 0x2925f854a6226c3f94a234c897d2da514928c312628e288b717113b1c40a29cabe514a4823d3b5842e52536c204508b91d421c5c4a32b426c3a86da76644a89a724a2e82fc548871ec6587f15e26c1fcb51422b4294a31e42bea385fa9255c9998f1a124e234a3a3e5e44ec57cb996917230cae89316a2dd43136928af0fe56c4c5510bf5145144e4bf262554a48931365b45b8af0fe56ca8aceba85b86d9522e45a89b0de1fc5793f0f232c498ad18c0ea5e5312e22e41c426c91594568b88a95ec595611962ea4485d09c95a15a5488d2d2a885d84496e5aa9a13b11a3d8a314723c5089b27e1fc5796d0632dd2118f34211aa385faaa2425b8aaafa27e98843a9a11a2a4aaa8a17e5a85b88316a2fc9d88712725c4e47b11624c5c8cb0bb28c5c49fa621463a8af36c57c6da4a9484a40dabc8725149b97e184b286716a1d44e88914225c5949091e26c498c30908ba24c871964fd17)
(br 58
(k 5 15 0x8d0be19c438519726d8a703f93f2de554db2945789503926c6585095a5d97b)
(br 93
(k 8 30 0x38836d4d28c459272720774ec21ca312a22ca509151cb78548cb266254a292128e5b46d8692865353f11f0ce2548513b25c21c468951222944b8fe0912a4b6895146538459362bc49c6f04f07122c548952b42345296e15a514c68971361bcb49210ba2341ec9118c164359432b62b43d8254db47c9d15f29a48c948671464fc4d8ad196104254b707b4ecb503d8a495a50cbf29a514999291124844e88545c23e14aa188715e389492aa14a308b716a15a9898613a14528c114a927e274db17e2bc4b89b0bf234a484686f0db1ec91151294244ad2e41ec4684e4ca88d28aa895d31a5242a46136c2a5211431c45789b08f8f64e8549960f62345b8c34c4510534b710622c4a8852ca6d89113118619c549450511fc918952423d8a52762b44c49d9432aa4685b9232fa4e8a1ab645ca1)
(br 92
(k 5 12 0x7b244418a51322bc52c549272b41ad252fc15d2a4bf47c50897)
(br 81
(k 5 19 0x810952949f8a74ec3f85d0de24c2c85495a1525b854883534448db142274438af)
(k 8 30 0x4783e8af2443286932a114be88106d15ea38a71960af21cad0ba15a3784c8b22c62a85696e5f89b12615a61836c1f4911321323b8932a4318610ba1546acb7136214448592d230d550489212a44594731a1ac4985913a468bc8af14e26c4288b24a5244e8b718610e2c94a28e204a289093a4a85692e2a22b62bc4c4a884c94b3224fc911fc2f69396e1164c4190b71322b4a9054922398548aa5f8244990aa18c5489710a1f4448822a20f24e45288512e23c4d9634c41525f8499b620452922584cb09115a30c9516912222e65a425a85b89524226c4386728409911e988b724e0822048d0a21ac2c91f1314844eca38e215e2655b2fc4982b49922c36c8501dcbf4c4a51362246189d0bf4942ae57c8b8854c4b692723e4cca38145594a915a5f9472a29c8590baa6221453af2072c885d0d61e432d2124a2244e89b244a489714225483))))))
(br 148
(br 104
(k 8 30 0x2e48f15645cb8983296254278559522d49f8a9a3e0ea31c7f07522c5e8850a919a6d8499531dc1bc1fcab20c1873349b0fe22caa8bd16a2a56713919a618558c70b220d5b1391521d4cb0658951a45ea2a0fe2a4bf01d46191a2844a8b51962a45f99a5389e83daaa50c2ad1f1b614e428a11522d431c8f2742b657c4499a2dc3351f0931142345d17232c4948122a29c2fca90fe0b25a94635e59c16e1365e9122844ea8617c458a710a14312a3a9862be6d830c44836ae2254978bd1d4458ab10649c5485e96e4c48f17e28caf)
(br 84
(br 94
(k 7 21 0x2dd5307b1465d8ab0d714e1b4a289fa9a1064c8ab1965ec5c9b62721b64fca12c616ea98a88ce23c209b12e2264988a89ae2b51f0a9a629184f410856a3e5383d16a50c63867156408a289997626456a2e05693b47c3c93d284be84110207aa6912010a7e9ea4217635ca995115a51515)
(br 52
(k 8 23 0x1391064986d97e62cbf85f939274b395b0df26c2c64e49332c24d310aa9968a84844097e47ca712f14327a2aa8f91512a334db2721b44b93305b902264b510e1325584511a53432c9b35c204668b694527253466a7e31c468870f647c5095a15513a29c5b48d48c9e95b2a62849c8b712135c50cc70d726c1fc6385ba728f85b8621ae4e4ab0db0db20c931432da9984a8a726657c9394323e1845087710626c498b71ae3984843891f16e24c559b626c6b8ad2d4136a197d17e5546387932cbb)
(br 144
(k 7 25 0x2746591f16a389d917215135d6d142684c097931213aa29671894f420c9338a234810659ae5b44785548124ca3ac209e96e2fc5787b10e3345c97113624d6107a538590b72ec15e17c4393f10248c5385d94636c4d97e32c85)
(k 8 27 0x1c423e6d89b17e56c9984695a5349889331c8a8408fe29c32c43a7e14331cbb0bf18e4fc5789b14e56c2055329a164b38ad176a39390235531b66387b22a2bc5a85197629c4d96715a5081465b8b519a235610de0de2d4ad95323e4bc568e221c4d84e9561b62293929a2ecd700d45a8891962348135c5787b18e102499c528a5944386d8712ac4fc388d712a1dc47931081454ad91f1421b64487b19c20c9b13f2141085929a4e435cbb1442046b93f2962bc5a8cd10a25e6586b8cb2b4a682355529a224a99913426042ca7a18e48c6b9768b82fcdb1ae0b70b71f49d89708332cdb2ce0e6308790be2aa2c93a1164385594626c13f2749e97e6444b9932ce4c433a2e0b720ca70ab24c2aa514cb2b41c44d8a72bc4e44996a08135c5689ea2e51c9c85933499))))
(br 92
(k 7 28 0x20c176908813626742ed6115e6d94529a1262ec450891b636857a7229c47c510bb102b382865d8eac285d85da3e514ab8774fc5685d85a9861dd170812342ed25051a864d89eab62e25f8368234bb484438909261365b95b0bb2422049e91f3341124d84d8ea1dc8f93317426c90b0a09347d2f0810f655c419461460630e20e43d8ea2ed431392dc939b60da36c4e97e6385a9171465845689b0db1466193216e0a7184518992bc2a8ab14247cbd)
(br 80
(br 107
(k 7 29 0x6d0fa2545796a0f44e8a709e1844796e30c5689b0ba20c4687515611f36c4f4b393f0ce50cbe841a4252c2f83e9121ec2882a8ea0f64e9152dc50cb989d2964543da4e3425589095e0fe8b89b11612a468ad2665d82dcdb18626c978b50da22c4c86711e5182ecdb2426682dc3f8a736c258871160fe5e88f11230c8a8ad22e20c4687515626c81)
(k 8 32 0x638df27e04d98e18e9f96e1eca588513237d430df2042be31c9b2b415a37cc71326685d9162fa204499312c651c6f8ee09398ea1aaa1265f4aa86f09b48d170bb0bd49c4399712630c639b60232ec469472fe2bcc794b2ce3342787113a24c8b8990f6136568b51be2f81ec9f96f18616ec295515e214bb1be334a70c314336c3f89b10224ca592f19a19c50d171474843b86192a37c5a88b0c71365e8579062ac8f05d0a308309c96e518970e62769f9252ecbd13a2044988711630c389550f61b62045f0db10630c2f88b10249ca389e13930c3d91e2144c8df0224bd1326daf60bb164cd0c717617a5b86d0e2274428df13219a9c8c30f6558a983a9b620ca70bd19c28e514af8a9ada644bdb126a44085d8ea0ba5bc3a86d13a5ec6f8a37146684090a0bb2dc3f88d1121d4b493d58caa8b54843349f9672b51f))
(k 8 31 0xdb13d23e4fc928bf0b50b70b299a2bc8f89350c979450cd51cdb5c4990b51145552114731c2644184c9ae3494d0ba17112a5545393237c638ea1120993357129a17434921184515a10b511216a9085d24e605910a993222c4194514651c4989b2b613a578754e40ea0d2674710929092508a1849c96529a49cc085d2ec4540872d4db27e4e8a7136b0830c9d05946390220c716c418e484b38752b64089229c578bb19a2149c94d24a175510538a188323e6d9323c84d892899121334832ce2425d8668ea112478a8a7229c6b89517e22cb091a24e2dc3f93f28698826c928af1845a93d2c223e98917146484bd0610af50c9389716e1c44e8df11228c102a198e18e2aa40aa218e9285b51714631c8b0c72862fc4993147cad)))))
(br 64
(k 8 26 0x448910ab08a9866387312228e6d86d8c350c4c8a192e0c747d33049cab244b51151826b85a97e14317e4cc418c151ca92f42446393a0b72f45c8d124237c4c95319a4d88f8b28912f4a319617a35c4d8c32ba3449895524262465a4609b5f45089718631c9e86b10627426cd71128b817e0a94ed1f27a18ca88a50feb186b92336c24622c4487b2a5470a32dc1fcab0a92d425e999961464d836ca91321242e8c112e57c3aa2e0a92464657128e5697a06a2c25191a274aa8911be53893)
(br 94
(br 93
(br 184
(k 7 27 0x94638a88c14853b1362725a9610fe56c5d4a5854ac24949b86f0c10c12a244a421829f86092a26d470c12b44ec639211369882789094b03da3e55a8e1cc918c11361bc6d9222a259ccb057ca91310fa2786db0e1b62988fb5e1d42451511f5fc5687712a59c9b88ca7e48d3b16a2a25388f9822a26589b07e56c56c7f28c51c9293713625443883061a4a9096928a4c4af)
(br 190
(k 8 27 0x468429084852528a454ad95131213b5bcb19610de1fcad95124e9e94202420c585212a423454a620f6a684546948c25c1fc891525349195b30447c3f95b26e35c3d89095f58c6192315ea5850936242304390c11526589d8c11232a48702a4508f6108390d248c7907710636ca48af27e5bcad92312335ca986399626c910c10c157c938489362351715b2965684b88302f05d20d7f07e13c25d7311f634a486f2ce1525388f8d62cea689b19656c6099b3724fca3)
(k 8 27 0x52c9e8305892324ccb09434ec6394927e2664f433b726846d8870a748c3053113320c224439520c12546d850a7a5a42a4c7051224a58c22462bc9b0c11526586b9430db2a45089b27e8b8308a58a2312508391e459c2549da8632c1bc8305148c4d832d230e4910950a3ace919270c4ace8b8a3b06122ba860a7a18250820c7f2461bca996e1ae6d8b19392864949883f9b6af891a7e12a99860a3e2725744a94518e20c9f9335444dc14b2dca11433364e43394715aa8a3e45ca4961095296608a8a7e4cc4da7624659c4cd1732d4d02a4635532320d6b38084a12dc528c147c9f9494ec9b95b19626c1f9b90fe51921)))
(br 138
(k 8 29 0xa9122674b38398b554451d1f14720c2a4a4ac20db4ed730b707f4e43a94612f5fcb996127215a9daa62a251d5b09c92258451a3217e35c60a4a11626423c9b19656c4a8ad07630c518a70d72dc688751829183386d87f18e22c618d112a32c830ea2b44d85a8a9244d99a10c15ac5d4d74c452428a918ab2be58c618b5112a394b24e574979811475449f95305f92235c658894942644bcab47c2664892e2a2518418a32ce196a998e14e2dc3a8929969d84188fa72246658911ae49cc10d70a9144a10538594e46086d9224ec3a95b3425ac4fcd74c5650d70d7525170bf0488fe1a43da8e106284992762c2545710db35c35c508b529c35c7512f304304488b518e54c929960af4945c51948c0fe548db0911325a8c315e4cc1fcc74c458c578b523e1e4688a11322a447ca717e19ca31572a656ca59270c14f46588945d7d)
(k 8 28 0xb715347cb38992c65487b0b2152a1a8e23e3587311925c338a98a30a70a88c2518a12420d2a395b24e548874bc35c9b04da8e5785c8ea0d70db262579630e646459c5095f2a24dc8f95b0e62fd7d14a28e3d88b0d22d4a7286998538990a31d4c3041a8e47cad0998fe50c91050a8e11e284c32622445198e1311426b8b545c1372a6a38872a425e54921116524688954f44b86b18e1b62a4639492420a224841ab6174890b714e6b8488ea4cc574ad1462bc8b9562622dcaf95112e0a95449087f4bcb88a30ea344cb013f28c8347c999522d43a86712e16ea19671222b49b84888f1524f49b8750ce2b4518bf2ac1649893d26e1d4688bf0ce264519861524d8569969d82ac5b841a424fc438538de8f89eab60feb38539860ab51d7d0a394e568911ae48c6582a4a728e48d330a3912a1844a4e45cc1)))
(br 138
(k 1 0 0x0)
(br 144
(k 1 0 0x0)
(br 166
(br 82
(k 8 27 0x5f93d12a464938a9092abaa183126895117e21c508f62bed78aeb061cd2f0c712f36c9113254c9f8978bf2b4aa8df049543524978ad2a254d3306da3e4185f94e14e50c6da2e26c152999960a8a32639252aa5849896f26e45c244a19a21d49e8992924cc4189b19637c5fa762ba0c71c536d1f11629c4d8cb26eb88df0929b60255c5192964dd4717128e4a84fc5aae2495b104aa3e29c6faa64ccaa85fab64f431c99a621555c5811472e254cad95d5844ec4ecc72844f4999272be8b8b39712721d46585c51724a4e55b1124ec2a58110e2e45193d524bb0464a397e37cb793f2ec2ecdb1a24cd23)
(br 143
(k 7 24 0x31d3b0de1fca386f9561742449f8cd3445a8548bb29c608d70d12e254c4a8831765bc5f8d714e619852ba1864cca18892a628c9385a9ae334aa8c70cd4ec1715953b0f269c4484519a5d82657125450d3f054ae231ccd88f2da286a38d71421ec255675445c5851716042645d0cd17e68898aba6d84c8669a22b4c29712ba37c608ea2a64fc688b518257469)
(k 8 34 0x11a999472b42295127a06d8a394926236c338b998e5f8730f25d92f2345b8a319a12f28c63a7a16d2ec4792f19a2aca1a6615a4d8cb2a40612ec478d7234265311224a85d8cd1ac6347102a431c594a914e1e4912ec4789b186468b88e20bb585173020449e8612e413f2ecbf0e61ac3d89716e4cc6385495632c668c30e23484c9312a22e86d93d0592e47516a19a27e6853d13230c088252a2114144348df1646384a8ea6144d95d28435cc113309122c334a33440872a21e45c4ad35cbb2be4dc348ab11e1725444a858c919472ec478ab2ba548b70e25f899946152978df14331c4d8c31962d4608d11fc054a7a2648d15150c5a9252aa1c4db1364dc6385d332614ad8548bb4cc5c45911645cae83a9a2524348cb122304890bb1821acb98830c650c5485492a22e2fcc72a628c4d92f14729c4cccb2ba1512e25c8a116a2a451c8f1966d84cc6f88f16e29c5191a51d2306185198e9989b34493)))
(k 8 28 0x4cc28e4f4389312fc4ed712a62544397624c8f98913f09d5244cd532aa60404fc8f976489469d8b91534ccab9552cea8851ab61fc50d470a1976176448a623e6189394726c51c54c9115132c9313b4f4c712f136508b893217e2bc47d2f2aa4ec1ecb727a112264c30b09526245447124a4e88faa620c14b286b8a3e5549e9492de4fc999532e659c5798317e664bb13b106659b613d2ce1ed3b2c21964886d94256c8b098a662c24c44f499b425d9711128b822e5f93956c9f88ca6630c928a11b69185a8919172eca7))))))))
(br 145
(br 113
(k 8 36 0x1ed4349ca39592e2484a28cb0962869f97e59c4182644597e4c49d87b55436c438b753c1fd1f02044e8951fc4897e0a9264a588522cc594f27612cb514319647815a2753f24265cba98911e20cad97b0f621c7f24c22c5b0b723416a9f93624e528750cb27c508c588b29c1165496607f1329f98606736c264b297e26c4289f0ea234b595e16e49c578e603d94150ca293b2d65f97211616e57a4a0d22442a4cb16a2741e4c328a1524285f93e2346d8224db0892d4b707133e5146d97212936ca1050ca91425ba425d933)
(br 148
(br 76
(k 8 28 0x35c2da15aa18d724eb091f4fc5c4593522249c8cf1722865789fb220cb2ae26c59a7ea082bc6110232cbd06117a14654945534196408a32d41524e85496a3883345793e9282bccf19a5ec5e87f28427e519be17a37cc305492732c6187309d1fcb186693e083286619be0ce6ba2e2962f4335971be4cc93a620af2b251c3697d274a68310b50ba2889ca4a5841465042e9332e26b9020e64d85f8cb27c2bcb90b52f42546113928632ca90938ce8a86b94202dd4324a9f8fe5bc65c8b0d68f84e9061025387504a96e22c4d8a08519412725bc508a38b710623cb78755c5431fc5c44a95e4cc27244a4e2b6b0840a2a16e5384095266853a626d8e5)
(br 104
(k 6 20 0x4489f28c8d2c651c38827ca32dc9992719e29c2f4b50cd24a1ec3094b22a4cc3988529a4e45789d36c30c690db0db29e29cb71d450c5196613e6581464194e548e5)
(br 92
(k 6 26 0x1461b60a32744499d1262ed2111a4e48f8a1334a68b50ee2a4204bf0bb30c6f8619661be67847ca315e5e8146ab9022f54105195227cad05d9be8b8e5)
(br 68
(k 7 22 0x284189b620c2286d0ba282174cd24a23c6c4810692b415a20c4f8a732d170db4cc2b4284db2f42ec6195e102554998af10a21c3c895176334a90cb37c2ec8d12515a32c678df06e214a693915e30c5d9551421863a9461be1ae5a8850ba19a4687517a908e5)
(br 80
(k 7 28 0x17649cbd0bd14e6d85e8cb9390756244957b36c9383f8bb50c3385197d11a2f42e9672de1ac53a424dc25420cbd2ae1d44688122a19c9b9214ec36c8f88f9765ec469151ec2ec9b2dc484930b70ea4cc5e88d30c36c9f0950ae21c5392113a2a44085d9b62dcb31161862f4ad02c8a913e5d90a15a4782aa6d8bb35c618b32bc26c9399e1462b4cd14315228659a2e186484df)
(k 8 25 0x28d61234578870a327627c4397a1b620c710db22c4989b0e523c2dcb309d11a42835c610e255c5193b1163944d8bd11e568a194d33450c388db32247c538cd2aa3953902ec551261042745d91528a1f86da722b44846129a0ae988bd1a4519960831c45c49523e1dc1c4bf3b25e4538613024c4668a683b87f2dc468731160d45a931266b08989361965983490a0d71a48f15e3941b61143c8cd1ca234694e4438a2196234a38e515e6f832d2726e50c418b50f213e998cd0a72b45e88d10e23c4d86da2a4c42fc6686713e1c4a194647c28656883136498659be39481))))))
(br 94
(br 92
(k 4 7 0x10e36c51848a3e224618e5)
(br 71
(k 6 16 0x6d88913e8f8b7166051a325789995252c5b8b513e5388c91f30c6587299e26ca185989c946938998891ca25e304304a30512a42a4cb0b35c472a320e536d4b11a15e5b86592f1422a44d8a349c3048f93730d15)
(br 57
(k 8 35 0x1765982344f97b0a61743388b284b193129621c4a8a72321b4b58791a228a548b31228f8810bb24a534449390fe9985ba5e11f35c9917e2da5ec45429d4f1451ca8f8615042cd8f0b32725283055316e4bc5397b59c394bf0e50bf47d2528c2ec35d1549c5145d850aa64d89c91924a344728b51126782844cc8c91f3044685196e5d88a95e1225f8cf1321769285791655c978524bb26c4cd6f4dc176538a31a25bc508b530c2825d98105d946608d1262204908c32ae49c5794b2c226d43)
(k 8 21 0x1fc9929a4e4242539461244487519e39428c8c95e0c25d83298626647cab89925e1869c96f0bb0d24bc4cc8114221c449522444dcaf11918655c97a8e2dc27651a2a06192f194439812de2dc8a8991228c8921766b9820a728c6b91f17e1469796f16e22cad08c94627cb684f2722bc4d8e516a0978caa299e1165d9661522322a4bb22a2dccb1371ae53cb69211962ec9c95b29a4c45256508133d27047cbb304688a111223e248af0bb51c9783f8af264568b72c232d43))))
(br 82
(k 8 25 0x6789b2322dca189515228c6d87285fa2e11e6d8cf1a28f8678e551c658272519253455b0cf1cae48548df1ca149274a19a2102c68548b513f37c7111f4dc2656119613a4dcbb16f24a23254af217628e6f8e548423472942ac85189ca4e2b48c88113a4b46184e9964953312d142176388d10ea394c497213a2dc2ed471be28c232ac9ad242598e508936c2fa5d8e547c1be28ccf28e47c728ea15d0912049d12ab085d8751ca176448ad2e4121275552f63949687f4cc16e37c752854114b0d64943887f1121ec4589515245c274df1ca15228cd10a32d42fc8f9b60b3464508d12aa2545a8a31b661847c9d2dc2d45fa8626c2bc6f94e0c333c2cd1916e6586785855b2324e95911945cd899113f504464a19b6286988a11ca254bb054d1f2ae4bca31263444d8c314e51c6788f16e37c8b8e52e565)
(br 76
(br 114
(k 1 0 0x0)
(br 166
(k 7 28 0x9f8669b68f8950ae194458df24e18254828d1f16a49c458bf2cc28c99a6e1b6a486d9190a74fc5b94311227c5a86724e47c458df26ea38614549612625744a88f10622c8c94f5944489118245ca19271be2bc3a8a72922cc730af26c6582e4af15a49c448710ee1fc658a316a37ccf)
(k 8 26 0x2922665394f2ba5985789d24e6d852cb30cd32cb38ad0b32dcba8a9a724bc459890fe1c4618669b68a82dc9b8cb4544a96d26230cb50db1473055b11509f3349b09d17232c5a8b724c28c4bd190ee2043f8cd33c3126091919e335171553321b6a588f26e54c4a9172668f828cb337ca1827c304b347c46827ccf37c3f84f94e5844a87b2b609f95260a661be0e28f94345c0a32a4c116e50d4913609f09fa32549554ccad9393122cc5b94332c23ca11190cd17e4bc328a70ce5486b12647c5087304e9822d4508274c11cc4686093e59833936166a585995e30c1664095a1662bc8f16d45d1508a91f28637c498cf14e26c578b54fc568a11864484e48b12a27c4d83b8ce224a187f1bea382fc4fd5347c4793316608119c4f8d72a423e5a8d62c227c5b95e16a5085794e23e2fc8336d59)))
(k 8 29 0x519821424693301cc4f8b0a3224e438632ea608c32b651c4cd2f13650c6fa822bc37ccf1761e4b305991a4bca48c116a33457933146274b90aaa6637d211ca1372fc6f88f16e24c669521ca6882a4998cd1423445f89b11e46844a2a6d84646b8630fe60c4398925e5fcb895b13650c5b93a266498df1b6658334548bb684c4856af26349c965266144235590e623c5e56d0bb1a44e8214bb19a3a8cb16f3042d49b96e166464978db1368a8909be5383945d96e1b4488ad2f62d46092f2661ca4785f9be14b2342ec5f93f18633c5a8c124aa289fa86464479331391d46f97b2ba2e4729462751f))))))
(br 139
(br 111
(k 6 18 0x2b21565492150c265411722442e97d11a1bc15b32cb287d1424b48f99f2eca502e4c30ea2fc488cd50ca4ae22c22854d0cb1425987299e5ac554504ad2c65c4504489761ca5c8a90bb47c4842454d23433c990cf3353b)
(br 101
(br 140
(k 6 17 0x1ccbd35c484bb312244a086b99a1d44cda92fe1595fca50a533c728a18cf5c454c4992f0ea33460899534334db)
(br 147
(k 7 20 0x72835c9d17e2f4b792f1ca13aab94f50433d3b2fe56c394aa94118e2cd4d0cf2ec262b5a8628614d2ed3313d2744c84e8bb28656c9789b2d42757f0cf2f4568e5294394a08d72de5345e8b336c4c4b286d973166a0a2a1324cc36cc7a86102598cd17a1d4224ad22a4c4678638ba31e689531ca2ed29)
(k 8 25 0x9f19a688b329629c419410ad19a684c898124218c4f8791a218e4e88529629c891ae22c26c4b8a51a25a8719222f4728718718388e32945f96128a27498a862425e8aa8ad2da574a494525a4845a9150ea1546789329618c4e8bd244bb0e307192ea18e52644ccc106b8e629a5d8568e525c6388b1574ec59420c4c8ad4cd7b01cc33ab220c60889262998e515a24481035d3d4cc9bada13d5b4c88c12b64ec9695f2622ca52a922c25354509e8610b62949d95729666cad97f2624c8e54bc22c5da420bb56d713124542544cc6b93a29a4586b9b6166538e517d27c19a4098e13e2745688b0fa4bc890332ed290a70891161dc2589b13e53cad94d26219c5596b35c5d88312f50c4885da2a2fc6d8e52f42c24f9291312ec9089712124c4294d15a254558990bf22c27d3338ca9)))
(br 96
(k 7 24 0x20450c830bf2cc5694b1ae2424588c97a0ba5d82aad69997114116517254ca28a1176a185e98e64c2657f07f6243785d9665ecb588b2e28f866859cbd50cbea9a13347ca58d7116388154bb286176264619661c4458c729655c4644c93a1212ed891335ec9ea761ae4bd151551ae2ed270909762ac3f89d12635cb895515a204a9)
(k 8 33 0x2862949997e59ca588931e1d4d08d72ec9488f142a69592823342fc244db1ca35d2f1331ca55466953286ab82cd3333c0912ec59a76438998b322c4f836cb917e344ad88b1221425d8668c71765491924c0bb2454d2824a41fc8917255c978cd0cd1ca224678b523cab072ac64c4398670ea2b45089f13117e1ac8f8ad16a6b8a52a64ec4b85a99e22c990638cf2b44b8732ca36c2865f8cf264728cd20426e4556118e2242a45288d28221c55942644988b91021ae2243a93b1062a4728c715619d2f0831cc1064caae0914cc5a8c71ca22c8f2f44c49493f25a55c2fca90b617eac85496a19c4596f10a25c939330f233ce30d717e2f44e8d119e22c4b8c70cf2ecab88f26c31c5340cd18e40a824fca696112619a4c93150c508bd11f2949d8949362345bc9495e454458504498a150c468b92625d850d5910a7195a36cc3))))
(br 143
(br 113
(br 146
(k 6 12 0x234bb0bb49c23d5f0c317e31c4e8fe294484b70bb4c451c99133262568939432ca2dcc09594e427e6d8aea422b457d5919e2862e4a697e4c42ecacade17260c3d96e26571)
(br 103
(k 3 4 0x13924e2acad)
(br 156
(k 7 26 0x17e07f2624ca4e52c4485281f8ab2fc4e8b515a24c4c94605d28ca105294b27e19c6d97e2cc5a8b71422244983e93217ca796f0dab585087921428cb591e13e21c1225f94a2844789310a2644e8e605296e5d98624e36c5191625c30c5994324e23d3309e9270f2a19670ea6ec438bf1221b65acbd9462b24585195f27aa6851a6616ea399b0a94ecc7)
(k 8 28 0x8d2b210ebe86f12609095215a9493d31c4a96f0fe4fc3a8ab2962ea4b49e87f0f2564318519520ba9086da525d831ca32842765185196527a1cc3fa824e83d8871562cc5c8812c62fd2709dae24b8a5b360ab28c5296aa185f8a511624c4b94b51c31c28c8724e52cb194712620c45aa613e29a1122860b5534db2840d0890e428497089274529761211522d43e86f0e624c3fa861184856d58c27c8113d2e4c18288a3127142574c18b92be5c4db1ec2c66390628e1fcbf05f9525696e18d0f22842849887912e5a87b2425d825cb72762043a87931c3988b30c30e2a6a697b0fe638c39b622c558aaa96478aa98d0a358d33028caa9991425c4a39b660c338810ea13c489632662b44ba864c44790a24e4c499))))
(br 109
(br 146
(k 7 20 0x68a9a31c22c5d81fc9c95b284c71ca5e84c9531c42729d8bf25a19ca589313e1c44295b2869f89d0a7a862a29f85087552c6b86b94b54c33216e5e9425d8e509d1ca224ac87d16a27e4c88128a2f4beae218e0fea886b96e394b8b2213f28d3108b2726885a94b0b72ec204c71ca9da522763953319918e2744e4ab1469385585da8e49c3d8bf14731c2ecb911e0bb2dcbd09d10a28c810a3344978992664e4a5)
(br 151
(k 7 26 0x2943d86917256c5f8ab11a6382f45494d156574b898e3445f95b4e45982e25298e4e88510229c5a85f8c3264264d708f3344e45e8912322cc7503fa725b52904e9ae62c5c94528653c618372a61cc2f8bf0de23c3596f0fe29cb705197a2048314330ea38e5)
(br 156
(k 8 34 0x20ca10b52ba144892d61945c8792b6142438a591e1ca999311a25e8711262444e85c817249d7b33e6d4598932d4a694b18616eb39715041c4a30891141889d8b92845055d17a0fea29190c22a47289387f2449893228203f96a4c8b90c2948e51525c4488712a23444e88f1764282240d24487f284b897a334328b51165344395b0f22446187b13e1c44e8932664c4c701645c89d0d6bd93f18623c16e6397a071275714a44c8e519a4c4488d12663a84885d8a198e08b0fe29ca596e6195b26634448ade17c30c932942765b85ba96244ae88f12931d4705453b1166d4538a52dc4e8710f623ca587f2b64cc428911321714ec4989d514688cd1ca6648d)
(br 153
(k 1 1 0xe5)
(br 163
(k 6 29 0xfe50861112334549810e22ea19c812a2344675211755641c5710bb2145ec8d0a9a4e5285a8a926431d4d50cd597d33e4fca28c3296252458b3)
(br 71
(k 4 7 0xc712905327c468bd132a18e5)
(br 94
(k 6 32 0x37906252284124948224ab0ab0ee2486f0f628c458309061f42848d0b54c427e41952282d489486aa6821089174cd854ae22ea908548d25d83f9023445c96e18e488549320bb2dc7522a146538e5)
(k 8 31 0xc699a2a44fc35c4e8938339412be214a695d35c892dc504b91663441fcbf0a35c4618618a919a1a42d8bf2a22aca68852de2cd4b126a189494b24e3982744c96e24c988951863a8a09163944882845496e2e4bb0b717f24e2cc5195528624d4d0ce21c28662c498652fa5d8870ab5ec9f89d2e24189913e244408bf29419a948bb2ea5747289117220c688a556c4680519125b8670f25284f172514548a70b74a48a9761124589f129334408a19322aa9f8e50a5244688bf4ec14b2045c88d1322446894d1ca2fcae8a550c7b04ed7f2e2a082ec8914614613e5097130e1025ca822dac485b93a0a91a449ca51fc5554d50c224771261123a88a91a1814a45d95d2e25d4c39652d657ca68a51ec4ec93ab63942a49117e638638a09291710fe5dc598bf19a4841a52927e5b94513252c2424fd4b2f66b94d17b23468a865bd59))))))))
(br 163
(k 6 20 0x224b2a864b4559672b66392516a2729f8df182252304c38608c30cd2eaa689e890a4aa19292ce2969c84a9be9d9760ad50c948a1aca5f4a296727e37c81063b16498a1892afa5989f93215aa0953)
(br 73
(k 6 21 0x2d4a694a54c4685d92f252182a986313e2b54308d5ec548df0638b330cc786716e3046f97d29a2a48c97b2d62953f0a522c2ccab2ba1864c8e5)
(br 97
(k 8 24 0x3042b456ca0a72554be98e534928a0a420c631c9c8ad30e56c2ec1551ad6f11e639391532f541031c892d6ae8b7362514508b52429786398925e56cb596527229456ac61552324e541304304b30bb37c0c1504c74cd4315b27262ccd9532fe1744094b18f5344291924a37c6097d14a5ac59a7e27e54c6f8b72644e48b18d28648420d63092a425293f0bb37c4fd4d1820ad31ca1a8217614e5b88ca8257c5face090a865d85295a4fca68df29622c50cbd182b886faaa1be2dc5696613f34220cc72be464559c528a50c57d6b1829c83066393f1be528832aa1545c4631822f55d0df0b34fc994ec07514a9d8c129612cba9450fe9c89ca662f4d1)
(br 161
(k 7 25 0x1550c11210953049f0b72a42f4490a519415209e609875ec4b95f1be4dd5905f18c073564bd2d65989d1720a09392dc6b0f22a40d6908970f22a4a517221c6f84494615f1ac278651bea98b315923415328ca5244c70aca425f82dd214a53b121334a58e52ec4c93f)
(k 8 33 0xbd4bc7293f15257c2a472a9a1520a32f49c8cd11227254454c9c8631064543a9450ba494ad1590e22946693d12a19ca11732a66449897b0e25c41183938a3349285e9521ecb711916e5649e8b50b72f45fd27504c70488a92323342e89531c6510a1426f8a095335e29c4886f13e37cb905298e4e9760b724e254488ad2bea992f272194478c7152176b5982153284389413162545c86f4a405b906a69410892ce54cbd25224e928399824ccbb4fc0468a70f620c939932662cc4b8790921944897a5d98919a24e51871172635251be908146484b714a18c5a89110a16e568952ec54d5117f50438919172176548bf13a33c9c92f19a37c24416ea6941284bf8b1ad64e4668bf0b72a44cd2125e37c6098e4a4ab1ca24e68a76232504991592822a481)))))))
(br 97
(k 1 0 0x0)
(br 172
(k 1 0 0x0)
(br 184
(k 1 0 0x0)
(br 147
(br 113
(br 99
(k 7 27 0x28c60c5fcdb56c36d9d2c6146948810db50c2047b14d2fca08948fe2729e844836c830a125c408af14a4dc4e8ad1fcb707913a2244b89b1422443a8cf27aa38284529492ea58450cbb26e2ccb987d1022b4b72a64c49289111656c3c8bf10e1e84a4b7136908a993323c1469c92532223c909414ec4e4449732a62a42ed2111a294479330f2244ad8cf27621c5f89da9a1d469)
(k 8 36 0x5349c9432824ec0892eca787b10aa688711625ca59332b62725193b13a08912e624b093117e5d84a9421763889d2ca234a987914d2149d887132a19571361f44e43e906132599b62725788f0a92b42865d93d10a23c5687f16e5049995716a284a506d9765c8a18ea14a2d4bf8ad13217e9da4a2862a4929020b50f658cc58db1765f88d2f654c4094b29a23c36d431314f4508b91362141766d96e5a42fc950b525c99892a421d54705a9311b62ac2a8a30fe0ee5d88d09da4ac894d15228e5f5512fc9095324419c9c8751065ecc788127626c558a12c607f2fc3c88136663c4e98d27221c4e4a32b4cf))
(br 109
(br 148
(k 8 29 0x519ae4494f27ea087118e56c35c63857296c0875155544675212c23449882acc72748a8284bd1725d82f466a72358518ee1769982f4bb1a22e48a9661121a4284bb2140920dd97629a9f942484b087125a638b910a2bc688e50d12426684496a1125052f16d2ca4b45c9520a0912419020bd2249913a2cd431434c44844e553056644af92f14352c2f44c99f5342652d2fa14750c9c94d5544bc90a7a1ac1a53122a6b83164c55335c772dc0814fc5b9511a24843993a2f49888329a1ec638bb2fc143554b52a61243e85b8b30b2ac218e2fc7106a2cc4290228c5a93a1743c86b14f07f12e4f82d49d4fc978549064c855a9a33a5e82255315f2aa54a721462a4d117b45452d31050c4d95725e20cd09911461a43c8d72742295118e6686892a2cc5e8ea394cb)
(k 7 23 0x1961612742a24ea722f44554759427d250a51ca55c92947286a985e8b92342a4729810b24645c88917a4c4668a12646b831d432961dc56ca32ec42850c6593a5446b8a1122106448c72a60cd2745086315e31c5c8bf28e60c9d95f4cc26454ccb45435c728892f452472a9e13a9c81563f8a50ca274578bf172a1976a085043f8a527e2cc4f4ab0ea2449994b27656c3b9392ec398a99ae26c5f92f1962654d))
(br 101
(br 148
(k 7 22 0x4f897844906152c58750ba2fca58b31a25b95f0bb4ec1764e496aa6175a11a121c2eca096126228c5f9a12425e8a58ad2aa1d4204b72766ccd085d12a2f4990bb4542f4cf2b62aa99809f2a48116a90899a961d45693129e56c2a4bb0babe8e5)
(k 8 26 0xb595331235c569392be12c25c5199e2a65d828c9c93f2ec9e98e1530684b30bb62d4918b54c9f9891323453b29e4f472aca1be2a65d94f1322b44f8e533c4647113d554395210e52929b931294274728ad63c394174394a89392fe58c9e955166224a50cf2ac47a761ca4c89f8e225e4f54b0bb2dc296528e515231c3f8b7344c0867a62304c7a9a24a165294cf1ca4082a2528b72ec9e92131e4cd430b30ae97654c5588f1ae2cca7aa21fc9782f8225212744bccf05d2fc9ca663349e831c239761fcbd0cf2de524b1a7e2c2544999532fea58a993318e3349e8ea0ab4842ad3d2be5743194d0ad4ec438408ea52c6b97f2724fcc1013a409550eaa497527a2548c95d27e598bd26417ab594b2ba8a84e83597a334408b1a2a4e45996e39541))
(k 8 36 0x13a242478ad0d25acaf9531ca4dc2d44e837c2b6a49652de5aca392d13d58caa8cd2964cd4d272b08b09752724b4b794b266335533623949f86f8e52a62149f8a214a3882ccdf6442f4b70d0ae656caa98b32a5f45098926e4f55124226e609764553b1630a14e4bf93f1ca51ca588a85e8df2625d8e55cd410979252746795b2042766789c93a304a991512f53499052c9913ea488f2b64dc2ecbd2426b8998e52424c49ea5217a13a2ec9c8cd51c8a95f1121769494b1ca4854f0a50504a315a224508b90534ad4ec5e8891421fcc729e28e6f94a1525b8c11ae0911726bc3f8df29e6397b3322844e9372d635c9e9892346694b31e5d92f14b2643425da522dea98d11ca4fd43))))
(k 1 0 0x0)))))))))
(br 138
(br 88
(br 148
(br 111
(k 6 18 0x53c908a087908f2049b845a562d46694714748413a6593e132518bf1332ec28caf48c24a256668af1764dd2314e26c4f927284b3931)
(br 114
(k 6 17 0x49429d1b24228cb093b0994bc344b30b348ca089d9532569b8b3a2e166a78918ab966544a793715e5f89299e16636c9191b2ec48d27)
(br 102
(br 141
(k 7 25 0xcb3455524e1a2a38d8ab645d5723218c45d2b0991a2495451761164782d95f2b41a216cb713a49449d1701d2b426c4510e1e45d89228a59c3a94917628a958ee28a32cb392528c6c436d1911723c378af2ce57c59055a561bc479020b74ac5d8a31025a86d8b710628c4d9ae2c29982ec4ca2e4684185b1552d4344a328a28e99829c8f2b62d45b92f61c58d530a30d732cb395128a3442ca7e1b69585a89945ca9)
(k 8 27 0x52cdb15268c468d727e5b45851906d92316e5b4d102494136c40865a4635c4dca3a42c48979612de312d88a115e4fd5b05a4d126e659b12e627ccc8b6ab6284478b52646b4d889d2a452451cab88f32c9789f232caa4e08323258d5729c12f36d572b4123584569964ec4b8af25ea784bcad8d736c4788115a22ca795624e13e658772ec53d2b0d72b64acb994f1262925db0e04caae5ec9f91925662c568813125b859142234c31610d10dc9312ae6593758cd598712e2bd2712323449db11862ec5688133a57c95a6626212e959271271ae65893b2625ebf8a912727c5da2e2461fc8c8af2d257c32c1fd372324ad3f0af4bc4ac972de2e245cbb26654525))
(br 76
(k 5 11 0x1231424bc2bc618c49965b52b12349c4789f0c32dc678a3)
(br 139
(k 6 21 0x18624e2468d9332a61272da918cf29e27cbb0e631249996152ce837837a4e6244995a176ac8958b50fe49d7b1594bc4085389311e26c3f9b625c27d2505f976af8af)
(br 153
(k 7 26 0x2e69396d14259cad93714e1966b85e92b0ad97731e19e59a4e464c992d2366c4ce8cc97a23246c6f0a91669f96716d4accb12b57c4acc31272365a9765ec2920c4958bd464ac88b32e20468a4a1525b4af9252a630c8f0cb4bc2d4af)
(br 84
(k 6 19 0x9589f15314932c8c85ba6e27c9584b88f4bc35ca765425665b62176176a491926e29c2a88d17a22caa9460b746d8712620ca78b305b9272de52c9f89326ed18812562ec518b0a9e2cc41a462465799d)
(br 78
(k 7 28 0x2363fa46284af8630922549b81852330cb52a624c1268da561b6246585411861b69299620c1ae9f86f0fe20ca30c324e28c7512727c5854f1b129e4952f09399628e8d9a21b646cad23223259828c4a9ae33c6188317e344af14723c2cc8d)
(k 8 26 0x1472564fc1532da8d87924228ccb26c55c46d25186504bd95116a62c18865848d494fc678ab29e5e9370cb25432c9f2425d82ba5e0b54ac15c2ed210e62fc68a46234345250ea2b44f8810bb28c5996e0ab1262362366b8350e21cc929531365b89f26e25e518bb2d42a8ad11b464db0cb20c256688ad0b530c418bf17a1e55f0b7092a8e48cd88ce1866b85918451c6888b36e59c4a93129e4dc9795316e57c4f91e09504ab1636ccb25e12a969310ca88129eb0a7e196558a7aa65a8a10cb23c2964bc5854f2d4a993b0bb146ab97a1d42d49f236236c388316611b196b085926e4bc988a136254c398a3344568598aa938b186d96a30c4789f24253c5992e12b2a65851b14e20c678bf1862f428cb691b36c6552f0a31a261c5f94f49c2c87915623caf)))))))))
(br 140
(br 111
(k 5 22 0x11e5c44e96d2c628eac82b435a7e4094516e2fc274c323e9192f2ce26c5d9652b62ac2dc919454ac4c527)
(br 102
(k 7 20 0x92a6e1ccaf96b065a82564398db17659c6b8630db4952113712523d2f04594948d2b0db1963b86b93b11626c4c8939065ac4892b32a5486d9564c404ca929dad614692848a5666451d5116b4bc5ad310db30d1b0b99ae29c4c8ad2b64ac6d85183a92723c958bb32c988ab27c4851f)
(br 172
(k 6 18 0xe61761763985d9671ae5191f08b23c5253b07f4bc24a4cc65132254458bb17a659820a325634e54cbb2c26089b2e232c32cb70cb2349793a2a65786599e918478d72562ccb88cf23e25c57986266558db)
(br 109
(k 4 6 0x13728c51c59aca47c5b941)
(br 96
(k 8 28 0x28a161065a8aaea46264af96333228e515212764c4a8afa28ad085840d8c33525e9a125e57c9d92d2625453735a1944e855c65ae614651c9792729e18b5f5632ca9189185d52315e4cd2125e2eca3a6e4c44ecbb96529e62c5f8930ee51d6705ea4692830c59a46b0a8209097a99b2a13b10629c48d632ba6544b8af2be5b49896148589048d332a26b4ca9892622755d56c51c5d45ac5e99f1614dcbd97f595230cb2c2b196f13356c505ad31228a9d892b2a2ca6195f5242c29196f352664a895d0b31762fcaf94f38e5acad865afe2aeb789324a544c2a824bc2c6a495f306544989675942ed3b163625530bd1960cb26254c5fa66a09373362ecab0c5a4249448caf9990c2c897f2622aeb38abaea30c97a5633230626e5e8a3893246b38b724ea484dd450764ec4988f2de2fca8afa2ce4dd5f0cb1569585e8cb54c30d2f0574bd544a28b7a7e9889597d16b4ed8946c2f625e51a365151f)
(k 6 13 0x49448cbd28e0bd15e2fd652468d8658aa2ce0932b51b11b4ed710ad2ac0bd28c56a46a086b96e0d70fa4ac5f8714948d8a90b32b45b8c32742b51f))))))
(br 144
(k 8 30 0x50423c1cc35c8914620c59892a9254caaa82316a385053b304124bf29e9393f13b45c61832c6d8c2a9254cdc9473429b94f27a5544696d48c49c4ed691e439423c72ad28f8609694aca282baab9311b69391f2a46259913706da8e65ac237c2c6a08b32463949599929e5b4d09b92c25552f0c106691230cb194b2aeb48a90db45c54c22d4b32c4dc9e8312ae93d3048b8b51551c4a90cb6644e8df29e91855d7d2da624a88b72be36c4691f51437c8b94213d15e32cb696722e918b72be4c4468a5b2a53c66ac2b88b48065a92a3881246ab8db2fa5ad272be1c49791f5053312b054d4f5b4be94531252453c6319e2f44bcb5af6919310a347c29e91a6613e6f828c6d88f32661c4f8d74ec30d4b2ae5bc9989b1964ad250b894f48cc196d19e26ca39891be654af925262b0847d2f1be51c4d8a92ae4aca4961196558608aa9492ecc491f26257c32d2f0cb4941125d9be1966d8e545d59)
(br 104
(k 7 22 0x6692b1252826645493316a918989462cc28c28ea48b1841892a093f17f6545952549c3986d8ce2d448cbd0a95c49599612548c494b515257895a2e3128f84c85ec835045a86695e4cc5e92b2e297820c958a49532622f4cb49c598c315e5c551051a5e27c929692a220c579612aebe85bcb09667282dc2a4b52fa2f4c09250ea19a448a293228ccc9691ca16a395315c51b)
(br 152
(k 8 21 0x2ac16a29eafa2e12e5151f27e28d2f2fa15936d252c22e26f8564518ad24aab9611be22e559760afa4a9d9531beb484c8df51c4949591749c36c23e6da961328b8e550411736d2728aa48a394907f4ac3789311736c36c8b99a2a69f8bb2765c4ac8b726e37ccb05ba922f43f89b24e2babe823549136b888109f8db0b5124baa7629c418af05393f292b58b53340a32ed3b5745244ecbd304a906d824a92548c30d22bc6f89915a2f495026ccb3525495f4ac1525a89524c33e9d9690fe26c938af1822765e8df1742ec9385492733423cd715f1fc2ecbd15f26c2ca0ea669323983f8c30ab15a1749f93d14e30c9324e608978b98de54c5e89b27e30c2e9968b84aca919637c1cd170a92d4ca860976171624d70b55a4939510f2174a48ad66416e9d9ca8d82d4584a92d636d472ba59c9f865a566644685556b2368b8a4b4a2c2ac93b23e37d33)
(k 6 35 0x5986b38a2bcba96517a53d23153155612aa5bc5586ba8ea496b26e37c9fa4e22427c1aec4a2e2f43f8a4a666592513f4bcad8c4a761c4ac8132a487126e2252304928cb7199292af85b9371966195113347c544e5))))))
(br 104
(br 142
(br 84
(k 6 16 0xc704929c4187917e8d92723e48cba8a32a22249c8af02928d971096054228871f48b91f0723f889126144c1)
(k 8 28 0x1a429cb083e8d22843c8ba2ce1081a97a292b893f0a31b605d1fccb04228527121049852b0b622369d853a662cc2dc8da462522ccb5a56164284488692461e49393f2662499d0a8a5e4488d83e85912e4cccc89132c6252b2461e471057c7f0892dc508a31266e51b29e504599292669c806924c9b1565ed1b24e204cea2e12f26c2f47f1561261fc5393b144a7821c4499693846d2945c1fd3311b20426cb323c15b2dcab9512561a43c85f93f2f61f43197325657c988c311ea48a49228d8b30b714e24c4493f25e26e9c8224b746c95a4611217ea49964cc05ba62538b6a7216e4782dcab2fc2043c8c3072a88a4a4e2a265a365049084c9494ac7f0cb1514e4998692422de938e21272ac3793b2f61c4c792128232c5996b45cc113924627e61a3e22e24e6589e9330b524c3788146c24d3914223c204a30519366188d82551b2244d93114959c508a4af226e9c8b50d212a6594f2dc49cb313947cc7))
(br 94
(k 7 23 0x2ca6097125295831812aa22544d8bf1b60c65b86d87319c5c47510649d1b17d30c2528d8c34cc12a448a715e1644187513e9185052715e1ec9792927226cb30579864c82d51b25e4ac348792725ac3a88d9b624e948398de12e8b8b30ab5f423c9f09f48c49c9b15129c19cb71326582dd3919e49ca3)
(br 168
(k 6 26 0xb72625dc6687b13a65493871050a3642856ca10e223c9095e27c538b50b517e20c618af27223cdb29e4dc9d8b30a718e36c358c313e1562c885166224cb14616e72a521e45491f)
(br 148
(k 8 26 0x18e03f8730ba25e999964ecab12657c3d8a116a204cd1664ac19d2504c9366181965a9261ac938750693342d46f1021024e8478f60ea5f84b8732be224959322842d44c8a111e2043f94e07f2ac448a72d2214c346c4bc1243f86c48b0fe1cc5393213246c8915559c5a8caa5666893898a56484bf88f2ce554c70a2a564c4aa88324c92826c3588f2c62651b2842364accb2ce224b28bf2a4a79371665b88d8a716651846cb70b726651c9911b1c44ac83186214598a316a2a4af036d270ba668970e628c274c7126204578b31254ac9f14b09596e668710fe51c6d8a916a9c85183a8a314e59c9ca364aca789f09932c2bca910a11b2d4690a34942a82481d48b0e619c5188311e53c958cb28a29c990992a419d2509f2d45096e0d2598518e2918132659664949c91b08312627cab93f2a65fc4fd2b17e53c10a4fd2b2cc46d270ab9664e52310248453ca32dc49c9d0a331c448af09957ce5)
(k 7 32 0x8919e91860852c6693d2ce4bc9f94f26e284a2893304196244459822dca31367046785b94e9183a89d1c426c9393b2a64dcb09ca2ac2dc970c14cc394af2644cc22cc115e618bf9710de24c579395a426449d2345c0c313e5b9328f899abe14b32c4091f1fc26429cb713e2bc8b89116a164db)))))
(br 96
(br 142
(k 8 30 0x9591b624319991260b74ac7f12214f2a4e514648c0b31969392d35a5554118656cb58ab34a5bc19654a3645c95a924fc9989d85b96148c8f917266bd849c95b1263855c9993728251c9f847ab252c52d1f1ca988b09664ec2a4ad94f1ae1565f97f31e2625d9471664f4aca9249d5f2da2460a3a92918812ea4c4dc9992e224ec4a6e1fc28cb50b750449cb31275bcac8a7a5e2768b8ab12716e9589398e30caf8aa93d2da4accc8aca4699a420ae1525d96116b46c918484bd0d29985d1591e45a86b0c20a92ec659261d4a08e21524bca798712b1d4619210e2504ac8a4a4e47d51141141123524c58832b64ecb889927e57c7298122e26e958c755c4992f2b214ea896f12130c8f8a0a6646c890918af2a414e518e517635c5f8910a91fd1b13e48446c728bf2be2dc8f0bd15e5449789f24255814946ca30b53b1232cc638a492330c31d1f13750430d4f1214cd39)
(br 94
(br 160
(k 8 25 0xb795313299a4e0a708e2eca31490bb2764e435a322324ec8f2fe59851ab61c42ecd748c2ed5f1392468f828a8c94649c9b8d715e2ec4795f2dc4648904912a25c4c9252c260c4ed2f0538aa479860a30fa19cb788b48c22cc329623caf89ba4e24e4ccad9ae3f899925119584978ae26624e8f8c32ac0ab57cbb0752cd1704487f23cbd93f1234bcad89ca7652c3e94522e2accb08c99663832ca38a5932524378b710254c8fa4ec48b99672b654c9293926e47d51)
(br 140
(k 8 23 0x29c514a996630caf94f10635c59c5b9475649893f23e11e4dc6b8b32a647c8d9390b75452f11b22435c8da4e2724dc489452ae4bc684acaa648463a7615e31c9294726e1fc55d1b26649d2b04ec5d4bcab8b18e526e544811372dc939452c252492897a720ead084bd1b2564ec44a8e5583f91f05729c8d8750a3166c18510a32ac9391613146ca992715928ccb09993f1965146b98b26247d5937257c938dca3615ca397630e12b2b2b293b2ae979b12de484c09452ba32c938b2af2585890918558a72cc8112b4fc48c8b17632c4854514562414ea2a7611b085510918aea4237925156544390cb28a2cc990bb1ca2044ec8f1ae4c448d470ae2ac63ab224222c20c8f30a19c6b89717660c558a330d7d)
(k 8 28 0x2ba4dc6b93f25623ca28c70d22ad1b10225e05494e8dad6244a78b54e43f89ea2e152bc82dcab2244ec990558bb26e9d87f5244e4a9a8e0a71761fcbc8892e2584aeb1222ea495132c0ea9594b49c45c4092b0de524d09474cc4ac31c9da3e55cb088f13345cbd9495644bc28c5b8518d63988f15e32d2313b12706ba8abd8af48ca885da6e624a388112726e55893a5e23c224bc8399522b29983fa464dca49960bb0bb0d2bd98b16a6645792f196205232a2b885d93326e2ad3913b16e6249b897a568fa421231a424898a4e2fa5d96627251cab96112f46c9188daf632ca4845d5f484c3)))
(k 8 40 0x1190b095348cb3133296a385994b25e5f4b79711124f4671190d64ac2325993a524afa7e2764cd3113b2ac2ae959ca09d4fca58971561ccbd891a7265895a2e02322e89d92a1acb31172b53314951c9f9711ae22c5194b28ab996b2a659cbf94f26e24c44825cb332cad88b8fe564388b713b02555728c28db708b5fc49a4251cb88df1321263d893b1652cad85b86b27a2544f8550f652c488390b2554ac89e94927e18c4bc51a320e44647b2964c8a3a42081464a4a7616e27629c48a326b8a485524252c57945072b888c90e23237c932cc07b55c6195329622ca38ad24a37c8122449c49cb332c28c4f8fe173264569712ce35c9b95b0e25644487f2f624c65a2e91859a7226652c9393947c2dc658b33944ccc70c7545410c30cb2622dc959321528f865a724843a8395412661c4b684ca4e2a5231a45d91b)))
(br 141
(k 8 30 0x5d89996b4c4929492ba0a312316145c998e22241465e9422665149f8cd1162d44aca124c48cb707d0d2a48938b09424682fc7287d19ab093216e624bd9692da4cd95061464a908b8b51b61e4b395b27eb08751125245daf206b97b2a45e87522e624b695f1062bc4d8aa9ca28c46ac22ac958bb11253872b0231a4ac1062f4db10a19a6388f08d1262f4999552fa0e28b9962322645e97e1b66b8bc83496a32c5e96e5485d9420549264c8bd142126c485d32e2dc9b09917645c5f87549d311be149395254a417a0831b65f89598e0fa4d88f232394a90b528425c669ae37c2f5254a42c24745692b10626c4985a99a49c358e524a37d290ea988334729331be4b4638950ba949252ba4f424912252c09020812a4265711ca48854c66b2a32c578bb2e620c4988d18e4e44896b2f24946f85d0ea4755106da6237cc3)
(br 139
(k 7 29 0x539965d4579632ae334568e552cad84990220c4a427eb09292ea55cb2aaa56c408af19a9984987f24431c5ea7a13d32d3b090a524ecbb23e0fe4cc9da621962aa9089127614b32c5395b15a1849395f1028e8bf2cc508658a11894c52b05aa429188e827e9491d485612ea2b44c9312caa4952504928df)
(br 142
(k 7 29 0x27eb18792f261ca596f15e2c25082dd371b620cb78a31665e42a4ab49c9c85498e24e2ac6d91e2b21ae5488912231c2d4cb2a236c9c93b4bc11229e658e527e61d27256948b0883166564499792e227c9f92b090a4e5b855d3748cba851ccb5ac3c86b9021b6b78ab1222469c8c722c1b64acd596b0ea2bc598cf4845d9752ca6449e99930211e91a661026184cd3750453d310e52645691f)
(br 140
(k 8 23 0x6fa6612f24e4c93310235c3a9b61be6192b0be9be282668e50494cd2b25945996114e4c8910ea6d88d1ae1326592b242918c7176061282728152919962b64c415a4bd612d251461123494db1414ec6192b33432cbb0db224394710e52044ccc70c337c23493aa29482ae4c93727253c5787514e484a311e514b088912f23e4a41cd4124a0489ca4c92528a4843a8a72c29189724e6d83993124e5d8504db32c22cab18e18e99855cbb24650492a7630cbd)
(br 143
(k 4 11 0x4e45b9762a4bd186214a392b04491e6d8df)
(br 72
(k 3 7 0xfe31c3385529e2bca9)
(br 152
(k 5 23 0x585470a38bc9b660c518831665cd2730e4cd292ea574498bc94e14f55d3b2d64e4a90ea5c461941)
(k 8 29 0xc2246a7853c525870b34acb714f49d5706691a5189ba725e41ae919422f649c639573224fcb39492be4ad3303094e5c450a5e0a31b661c5689b1565455726639481028c4e4bb2823945788911e9195f2a225e939492f46581126589991a5043793b49c3a85e89b96e524a789b94f0e22d4a39961523c8bc8bd30e254a08d732e49ca494f2244e59d0ea918538db20414f20ca94bc2d52b4a417b18e57d392ba30cb08db266544bd24e05d9525eaae1e46594913aba89b85ac9b9292f49e9612f25244e8b324693b120cf4a44a5271962248505e96e4cc558c311e2e84a4939762521ae5a807e266a3a524ec9595d2b25d89732c1cc6599a31c49d751235ac4985d8b74e4a91294bc1f4751272046181669395230c8f09196e30d4109d16a448d20c34a4df05a97a92a4210208e20c4085948c3e8b315e4bc53c9594939499)))))))))))
(br 96
(k 8 40 0xab08e956156a08bd0ee60c5884d4ab4c44f8c713124c9691b4ac4d5210df1562fd3b12b276b98a09351762c4c1a7a2424649594127a1ec638bd1322042fa86176b781be959562d22ecbf17a17c53a66262479371ae344264684bc98d14e264ab2e22f4a187908ea66548548c22d446c2ad332241caa194f2fe4fca591b26e1f4b394d0ab26a988d12e22d48e925112b285384c8972865589356c2f49a89923a2a53d0549022425e875132aa8d71762622f4ad13e2c4cb45c2364843c8752ca4b48c890959282465352de53c358cb2ec6b96126e4f4998b714e23c5c8811324752305da5624c9194b27e4b49393323a2dc478c71a22044c9592368f9491162cc4e8a318651ca8939)
(br 156
(k 5 21 0x9b8cb17659ca19612ca31c7292b2a28c9312424f4ac8bd2522846891b)
(br 168
(k 8 43 0xa0a764bc5292d0a09229394f2562b415a9d93725258c968ab1761be4a94d18b234ae87f25e1629095311e21463825e6f85d2ca574ac94d4ac568930ea5c8a32822944498614a6d8a71521be49d331ae1225e89795e32c2dc5e8af2764a430c8512213a2dca72ea32c518a911e1672ec5791f2ea99830a9d96d10e5c4224c325a5d8af5e44cc5d2ba28e978574bf0a736c9589525e2c457a9a37c3a8ad1ae8d8e50b11c666a3255423d1d27a4d4928d1)
(br 142
(k 7 32 0x12150c5993729225caf97b2c62b49694d1566394b25630cab8bb14332c1722ea9682152f2d2484a68a712a19cb517a718ab1ae18e6187108d32c25c4395a1769985ca7a8d93513125653c9d95b2e258c4f498a5e47c488a12a45ec9a85fa4e9289f92b26e5249d94d2864951904f4e55845085ab022449297525a50c568d717e2cc619492624c88c95e142a0a2e28c5b8d1)
(br 139
(br 107
(k 1 0 0x0)
(br 104
(k 6 21 0x19e31c9985295247c4187526a234428a082764d94a5485a94b5643a8810a716a9485a99e5f8948a74bc60c9aa4a2844f8ab96223653c67a5615291824d292e44c8af)
(br 140
(br 113
(k 4 8 0x5d8409965ec5655314a56c99963)
(br 93
(k 7 22 0x15213309f50ca2a521d4b5895112484a0827c4a8e62b41649d14350434291ae2246b18a1a5613a6185689d2e4559621334a4389415f44cc9b95f25a224a09212921d4a19262524cca08c312cdf0ad36c50d350cb2945e8cd)
(k 8 38 0x18622c4093a26e28a57492a861969589715e22ca696215a668c70cb2a432c891331712fe4086f1435849b85b2d612c4988933c9082c467a664882b42649d0ea2245e826249a861cc4388f11225c5ea526588b2de5144ccab09d5041969994e1332a52b14326624c5f8a713a20caf1452622445f8ab33450c4dac631c25231c5ea4a4bcb084d906156a79571be29c5f972728244b318b2f62b6a19a53321b43f9450e64c4a493729e604b192b2de1be678952ce19666a5216657865a4e48430c659374cc9a895a9a2945e8a71b617a4da463160e62f5431225044bcab11659c638b9246a9808b48c969595c44b93325e484cf2ce30c9586799a534638a92c69d84acc302bab89861d44688512e224df2b4678a918e3349b96b29a24430d2f25a122999312424d4a08a517a2866da3e04ec2b2c49088732c669671ca0cb19a59cdf4cc19e65a9a53ca99631294ac468af0b32e46393514a29c5e8bf2b647c9f)))
(br 76
(k 8 33 0x394a715622c9396d2c4b086d0e217a5a86d95e2fc4289d16617e6f82cc568792665e45f91f27e23ca19be1be499a12fa5641c8af2c26184ac669622f4a14a43952d055962678cb10204e9be958e506f36ccc8492d25645f95d0e51c649ca09251411c6a18728ce234388a133446d2d08d9ca3a97217a27a16aa199656c9b92b095604338e30671f48f84e9562525885e95e1ca2c895a8a29e47cb18b14b4598bf2a45a430cdf16633c428a11625749292d2822f4832aa1c64f82e4df52448931)
(br 111
(br 97
(k 7 28 0xd603bb1657cb10a658c22c5f12e958c0afa5841029a95911648cdbae22465d8a2b422bca48408da20c52cad83ca3e63812d2b1064d84597e172998a18275234acac88319e60ca4858a7a47cd097d25e2fc1c8b52cc22c5d8b30f2498418bb4845644598919e18c2c9792d25349e84595f4d4598390ba1dc4694112623c5a89532c5293b)
(k 8 33 0x5c42b2399352ec4ccab16631c2ecb90cb20422d1f11f0c71024fc4d8612e4830ea16272899827e4f58b09f50c5497f04613e9b9622867299625c2eccf0bf20c2ed210b12bc4782f8a911e25c4f93315e15e5f9661524482a49313e5a85f97218d2c4b88af1ca20cbe89317e22c5495628648d630b147c162ab9334ac2c49587b0da2bcb18b31264d82b4c19532b659ca58731364cc32d2b2c45f96323e33ccd0ab0694ac678931124842e87531d291672fe50c4496323e5244b8589ca20c5c8358971722cd2b5342aa998bb112524910548b315e1ec4d92116a1bc3a8934a491889176508a585c4cb19a2fc52a46246aa8ab0894ec9985d895564418589ca266b1857ccb4ac5549118e52541))
(br 102
(k 7 30 0x36ca1962928a925a0bf3946da36162ba84d44d962144438ab0e52a43284512a1f4348a15342c48d0db26652c4689b2369784a450c9395a5888d2b22acc88a117438c7513e11f36c6712913631c5789f0c61d4b8a561c65d8c313126665815a46d292a45c8f624a32c9a8a115aa088d8e21812821e4ac96929a234a28cb0a25b49388914294931214a4921)
(br 114
(k 8 32 0x929b6534a0817226cdb08657439a864cc418a191b2843e92723c5a85c95a29c4f84a4b92fc2fc8b2a613d2fcab2b64ec95850a621b622cad92b28247c4189f1422152309512627c5285fa86224508752b217e4685691b19c3586318e29c908909362f426d412ec2ac6d8932d22b446d2f256594a694124426c7b0136918ab2eca99271162bc97a522043d8932764cc4899e32c53450c2b48d2a64fc4992725a52c9189889336c2fc5a89313647c959231722ae5e9021265845e88b2462e44f85f9562bc95a6612f2f45f8ab23c2b415a22c8f8a72ae58c5c89f2462ac812d5710856042ac5f9620bd2464d93f23e27c578db25e3fa52294a9)
(k 8 33 0x634ad0ad2d4a29a131e2ec32c2441764397e4c4b394d1261224d8b12de15265a5a234508bd2520b69766595f2d62e45087b11e24c97a8a085514a70bb30c4b8b88928bb1721643e99d28a624c894d0ba29c408cb1265f8a12c24a4568c316d2c4b51251672ec9d46c2b54126625a5a4b5961254ac89f27a0961762f49ba364cc2ed590de1743c85490e2044b8a19331262344d93e17e4dc4bac617a538cf1862aa5c87511b494598ab12a0de588639420bb46c9d09d13662432c9f23c2f421450ccb2ec9791f11e27c9296a24a9397b4841bd2b))))))))
(br 140
(br 141
(k 8 29 0x13531c2f44d4c728c495230ba0c728c5f94a20449853a8e17a174498a512e1c4928fa1472425e91e0de2e464525214494b10c709d1f4b712d13a3a8584bb0ea4c45b88916228e908998b116e20d630951724888f17e2c63e9b616e49490a560bf244638b70b128c4d88f1262544b8a725e06131ca69525fc9599612326a36cb5890a3e5d89514e204498971362143e8a513a23c519160a931c438b717222c2e87514a1525e8b114e57821c4988b0b226c9f87f14e19c5789090a4e87d2622945888109d12a2c48319623c5e8bf30c6f89919a394568d7)
(br 145
(k 8 50 0x15928a4c8a31122546595d2740812e61f4a19592fe55c4c96314e22c6192b29a1cc4a8599222dd3f2624bc8f8b8aba2c625661a8a2ae47d65061a52ad865a8e1632cc3e91f1865cd330cf4dc1168f9332fc479be588264df14627caf1ae2565c49495d2c25bc9b86d17e28c3c93f2ec29a6f972282428514c319e4cc4e89b17628ccd06fa7e27e5989b25e1cc3f8af0cb28c9889da6635ca92ce54ca48db05bcba86d36a684498c319a5e4ac99e225711065b42762ea5189b1b62dd6f28e2fc4293e1e44fc8b0159be5486fa562bc998d72c626e5d94513a908a39632d626c5d95b2ca54ca48db1ae938a09ca4d4528bd)
(k 8 39 0x292266659412ba5c4ac96737c978d70df30c5781228f9992c25bc979be908a526a2f4a98db087054ca69465d899ac6276a089791e938438ce282b884e9160bb49c9b95b09d494b713e2526f8ab0df30c6586595a6384c4a939430c5893325e4b46b8e52e254c5d8db26a66830cdf24e3946b95317a32c6d93202cd2907d5344a9a1172588a918e49c49c7f12220c448a71362ecba95f2ca524a09be282ae95914d4bc37d2d0df484ab9251b62bc658d717a33c09f26e484c18af1322e45da4e6fa663952b)))
(k 1 0 0x0))))))))))))),
(br 109
(br 129
(br 96
(br 107
(br 142
(k 7 18 0x12545c27aaa90e0d44a9430931d51f0c64ec27cb10a8a4a26cb095710ec7892a9a098aa292845c894d4ac8350a92541ed0912520447cb114d1d445c9e91f0f68c847d252125189d94708747c4f4bf12a4cd432ec22631c9315e26ca190a14d06f27d3328651c51d611462bc51ca69162463d89988ca868f8a69628085342d962284b5)
(br 161
(k 5 22 0x4644388ca5a23c549570a35c44e89b16a4cc55c992764c53511f494a696d28220493913)
(br 154
(k 8 34 0x1ad13a28c4f8512a65945f82ec3189f2e55115221c9da4a071274468c2176ad892a8222c4954d13625456d6107d23e808988871165645196a2622fd2703e93a29a575012643354705d91a17e4c94d24e51d330990992749885929a52480a1a11f4944e847d250e431c613425cc4d94729a8b92d08b9761463a86124a0e29991f46450443c992a222c6685516a5d4939170ea4482e4af132534ac8b512a9c80bb48d4f32e1ac499951234cccca025bca88a8a6e4f4b496b087a9e3129d8752ca3349ea3221e9395b28e2d44051f12d50447c8ca7245cb1)
(k 7 26 0x1512321a4bb162919a52ea091a829294925a4242c5194f4505392b629a5054709891924ab2893a828b98509d2d427446ab22824289692a5542548c89996a214aa9311232a4a893221a464aa92524c464999492aa4b4232919623a84c8b1151504ad96f10d51caa93d22624c87aae2ca266a0912123504494a92328f8a8895123054a6257ca888b5349689b594c29552665ad01))))
(br 99
(k 7 32 0x7d272184891554bcad8a0b2a51cc184490a6244a855a12112998b5474bc9592324dc224710a257d1f04492547d171410ea918979172649d823a578bf0ce20c2d8b512a23a4f89909f4644cca90754dd1f29a58c4da6a23a2b4a18631121d4bf96129a26c4744fa4e11a9b88ea2e58c4c48ea8e11e4ca160930a620c56a3e5e857861a3a2165084495a2ac51c8f9521c420c9a97a2aa0c29b936089265190990c24f4b695d2864642990944d01)
(br 95
(k 8 38 0x9a82ec452e408b10e5d41b92d31a6249ca3e44c8693d2ca564af9090de4f8d221413a9a96a5c44a91915e2b45489b09a93a4249c85d21a1a4510ad13e43cb0a1625e3182750f21243489919534494349312da2a44d98b29650cd494f2be4b4c697f2c6624be89aae25944d55915a214b39392a65348490d22649cab09f4044d53b12513613140535049c338ca989330465748691925a10e4f94342c534a189e202d7885a8226a42d1f09aa023b82751f55c991652864e4272b2ace4042ec9ca6a0ae5a91f11f55c47c96a5e24ea09132c440440415c9f55c05690e2e91227c4592500fa44aae9a8ea21280a3e12a4d4671510a92ec4a902044aa659cbb9332fe5353f25ea184a8c607d19c549622022d4548b396d2ec5884f46427e2c55726c2822ce1c90e8584089f29a11e3a8448fa2144a8af16a26c47c8b2762c50f0554a92243e96f2a656c9d94d27a3445a93313616a8589549d1d)
(br 87
(k 8 26 0x8089a94d23cd789b4dc9d89b880a768c85dada60d0f27e2f49690928651c24c4d88d0ee49458a26226a090d06656f404298bd2e660ca3a4624a24a50d2f4744755b12521c26a26a254929af08f504aa8a12be2f49c92f4dcbb45c2549284691706b24a43a6a10edd845c8d5040d64397a2a22f4b692f59c4c49908d2c415c4d4a190e5489a8875dc4bc4bc8b90f234a196d2be2829c949147264359591312a40faaea022025892d4dc494a39432ee178d392f0a3a864bc4bd672ac3285590a3064a88489a8eaaf8b3a9623a8786f15b5dc4d53713512a9184e53545c5a88b9372465dcb390915254428a4a388808b124a50d791350b3a3a45c8732a5dc9b9594651f)
(k 8 29 0x5353717260caf93b10e2845492313545c3b91e13527227c56a3248c48d5709f434aa92f08f29a928870be1acbb09d89a89542c8f16a554869252461dc4385d24e518464b120445c5192556c2324343b93112a478b916a49c5495524a56c5188310e4c8588a6a2e3449789f21a21caa92526c405131670bb15c9d9352ca19c9390b1a228c619174750f28e4cca08688a48ad17b2a5252b222c4dd3901547708d0f624c8ea4a5ad771520a0a4a4682d88e856c518711dc7512a22a6a11ab88a92da51c2a5092f2ab826a2352511d544d39592725dc4529651c4190e28e4581351d5252242895928e938bba322ae07555d0942c56442cb8949306194459250e221c4aa6a204b69130be2ac42d27272464b50338de1949697715a51c4a8a9116464b127c4249c96b11e56c1d8532ee59c5d89a90e44c9babe0b883ba629a832a1a4249c83720216a438b127c96891a325549b8931524c91747c5e943)))))
(br 146
(br 143
(br 142
(k 8 35 0x5c4c890f15e27c8487d0d21dc98813f5a4a921c3392f0ee1d44f84387e1762fcad0bf50c2a4af0ca4485694e08d14eb88a222c6b823ca913e1d48787714e498639422d62346b86b26222c508e202a5410fa448595449c97b21250c3984f0ce1d4498a50c25dc5084698e22c539562823f8225432f656c528a12140ad2248705491e5d97714e22c21caf1ae1c4508f614e2d256b2a2d6c1822c639510ea184ad08916429c690fe1e431d3914235d270bfa861129396a05f8a72a452943142479a21524f42acbb0da19ca195b0f201bcbb224a9234ca8610ea1dc4987f14e4e445a6a1435c4978b50ce22c5781f9ae49cca9461452b4579652d665c2253f2962d46b87730a5cc6893945c11e438711272b4988a315660ccd)
(br 147
(k 5 19 0xa8855c9d26e4e4bf27a2243d8a711a5dc4399519a2ac544c729217e2ad550bf14e31cb5)
(br 154
(k 8 26 0x9f10e18e2bc106cd92f282242b893713a1c448d3904494f2ed1708914445ca50c70bcb909b8ea5f8638c603b976aba1e3024385d9172aa1725f95213ac191e03f2e49b93d15e6b85796a08b91a5d8ab2921e45a8d733426e29c5785c98eaa96911628c468a90832d455d4105f8e228c548c715e29c5a85fae24dcc29ae28643c6b90e0d217eaa8878770ca654518b527c46ae61ae43ccd031cb917edd8a30892d434a720bf1c4548cd1ac9909d06ba9e5f49095d3164dcb98cd2aa4bc8b8ab2e43c96915229c55c4f8a914e4784f8ab31c2e4930a317e2aca08cd10e18c5487122e5d817e389325a85c95752531)
(k 7 25 0x5c455d4109914a1321725687f1762841fca32f20c64eae2282688cd544d289fb2e5742a427c990ad234688a319a5fc152569769785a88d2142249c8e20cd09910a6385487f2fc498af1574e4aaa82099234a734a65cab0bb69c0cd3665686b31cae87f33e554bf9132125145197750c43d83023cbb5ec579210d2524a59552fe35c4093f16a694cb89945c4241ed5110e2fc75045ca596934227c9e8d71a948ca29395057b16522ec49a532e1d57d))))
(br 93
(k 8 31 0xa890f0418d713e29c8d011a9e9ae27c752e62acb916a4eca1a6a0b94d40d82d0c62a49d8ab4bc1d4c70a320427a6b8c750443c978a113e21c691352fc8b845c53ccd8972424349c91a2d53510267c4d4c713f44c3194d0c7464a18abafe2fc4f90f2a2ad825ea89522d57913727648ca19791124bca505586310e29d512324fc4fc97a6e4ec2f89795e14a5f89ba4214a5051714d43c2e41fa7a5689f93714a5dca989f0f6464a192f4cc1d425e5f89791944c27a5fa7e0f21421855135cad0a11fc08f1872fc9197329a06c37a7e54c2983f544a195b2762a25587f13b2bc3d92f14a54850c60d0f15e335511564ed7709793f2fd3307527c0ea4784393b312464558a513e5f99f31c5cc6b88d4d4246479192e650c5f87f0f62aca702390f2ae9fa2e28d1d)
(k 8 33 0x2461351324f45495315e1fc3d86310a28cb910e2044d4c735c558b50b549c31c93a3a34448c3f89d30c14e6b92750417249cc79ae4fc4b8d11869d84d421c8512e4e4558d10ea2d45c89d0ad5443388e98e10a5288308150cb994b29c898711354ec4789a9ae26a4fca884b2c64e45688353c9b840a825f849c5542953f2b4438a929c4d85d11a624a089915e53c9d9130e21ec5188f26e1329a91213f4d48e92609f1324d46693a1ec5193711a31c8e94115a9782c647a6a87917)))
(br 86
(br 151
(k 8 30 0x15242d1f2ba4b4939432a251c6885c98652444c9705da3e528a4a7a11a9c82bd1713630c9310b43c504294bb2fc4f8b505e8d119a48c8b9471862ac638af0e20f63aa622544689b29e50c8997d2e24e4529321212ec4f93929a42d3310b24e50cae9120c4a163345c91715e25c549324e88f85fa1648c4689b21e45cb10af2860a916a8f88fa2e4e4c721e2fc4d8b113e49c61a3a11f15229a504c72642947511a15e2343a88508e42c6397a33428a6385323e99830a7a25a4f81dcaf30c2fcb117913142c4d91343c295210c32868e84e4bd34501)
(br 166
(br 133
(k 8 29 0x21e4c425c5748f2b65046395729657c9693f2e28b9010a515d43c4183a8d626c5394b2ee58cb697115221e428a5a7a3345d4c58911529f8b513e13f4f4b789718e8e89b93f5146885f85f8bb43c4d8cd18e54c4fa628c8968bf4cc18e4794123a4b49fa460aa835aca5f89b08110e5394722e0ea2f50f19a5145a8d111a988b127e16a5453d49c22c5488712e5c4c396b1464f4c88cd176344a78b511a4754311948414a968bf2ae51c4f9412424cc9192727a31a9884e96a2ca548409a255549)
(k 8 33 0x14f1324e449cb12664ec87852a42262a088516a554a1803594e1c4bf2e65553f2464ecad94314251c4da7a23c3c8cd1ae2bc464c71434c4688938c74cc30d0f4744dd2d12624e24e5492123a1acb487721e57c9988329226d1713317e8988e8919ae13729e8ca2e27aa394108122e1c43a8339990f21d48d2aa2d53108d152908a291927a9c83c97e11a99863cd713f4749e97f2b64ecbb8d128244ca390f54445c998bf282af845c8ea32968afa9223a29c68a865d89e9192f6624a49391325043b8972e656c9892d24225a9b8a128e31ca788d2be26c0ea9b90f23a5245288d2322c43593f48ca1a020994c448d0122e4849d))
(br 128
(k 5 28 0x4e41452821851d2d25249c94f50c3188b32a60caf9470ea26450cc70ee574264bd47c8793b13e30c588bf)
(br 171
(k 7 28 0x5e9894e46549393d29c6155321e53c6197513924e24cb50be91327e0f2469792ea61ca593d474b48b915253d651275544e49f8c326625cb789f21e5a45c971152555472be2644e4aa93d13253caf8b12ca4fd410ba95111e66ca592313e63cb190f12651cb58c32828ea8a2869d88fa162c64c5172ba5249b89d)
(br 161
(k 8 36 0x464a710e5044788d18e2d51f08905582aa3e69c318812fc9e8a50964587b0bd2a429c5f047cbd29c870c210e4f4b51462322349e8a93440514876751f1462442f99736e59ca993d29cbb1360b894ed391e34e28c9399a31e42c5a80f10e58c969532ee59cc70874c429d474744fd4f03a91d34e294a4a16514988ab24e465210bf57c4b49912e1195c5371191769d88f94744c2ee5388f97648411d4722625caf89929e4dc4e95e07b4744788b0c729c4b94f2264c49b89d2420a929c9995d11e59ca993729ed39472be264d7)
(k 8 28 0x1510a48b147cb689f0752bc2c498aa252c8795324e2fc8996327eb295b047ca79791329895f2a22c4bd51c545a11654f44648b9472cab898513d232968b5047d4533258d2116a56c9989b2a2a0955063a4e5445093112e24c578710c623c282538c728a5d91321e2d429c9b10f2c452cc3023ead962514a987910e458c316a14c479132622ecbf1331162c45a9ae23e344bd89f1865145a8bf5c418e8f88f29630c5a94526249d1713312229c389632c254c5294b28a23c5185892e2bc8785d90e114308539133442ec538892d46b82e98e33261899a2e8ca3a26645c90947132234a48adae2514ae8bd2825553b))))))
(br 151
(br 79
(k 7 26 0x4044e8e22a44993d0752ec5a89a96233418e8f8bb23411e2ed1f1ec2e45da4618ea387f0b928c2fc8511326c0c708c418b51328f841a8e8581c4b0aa2424a697f2765dc9894716a8e86389b28e17680a4225c2829893926a2c463a4e30c5790f)
(br 142
(k 6 26 0x13d47c329612f654847a860a19524797615698863a2618e47c7b05498e4988f91a18e50c9b0af2841f4b10ab4d4a389897a3345a84790a30c2968fa2e2fe87927)
(br 144
(k 7 24 0x914dd8b2fa704509af2665e429e9aaaa4ec9695d292202a189a93747c5581628fabe6244b8c311f4d51711f1868588b91f4c461c234c75348f0638b90ee2ac408d147c57cbf25a61cb889b1065349d97724e58c4b94750447cbd)
(br 154
(k 7 26 0x2de2ec09928a528a92fc5e8b91761ec6695d16a8f8808bb0ee2a4404bf43c43c9b04c89ba3e8095532e2028795e11f31d331012aa24ca093317a30c5d8ab2c62c44e96132e26d2d1375dc1dcaa93126e5c4a59632de5844489b2668b88fa8e13717e8592e16343cae96b2be26c638cd1722aca7a7a13d29e48c4197a23c66862d0f30ca30af18ea1927)
(br 82
(k 8 28 0xa297e2845145c44e55d31d090fa0752fd2d0f620cab8b11723351f05f8b947c9689d16220c3f11f2ac9d83582fd015143894318617aae8a882751f1262844aa0254c5c95517a1ac274832869689b26431c9ba9a0d147d471760aa8ee5f8bd19a0ab26c3585eb0a194264bf10a29a554a909b2244885fa86234c712d57c3d8b11768982125f957216808a1a5a2b850501272594a29552765354909943c08f2fd012722c4559971262843e8b528e2bc5e8d117643c9713704798e8fa2e11e51927)
(k 8 32 0x8493b0f20bb02fc3f22e4ecc712e4087927e4f4688b92a54519a274508899620bb2c52d0b12442fc751132023448f91718e244af0b111f17eafa722ca0ea808d117630cac90b0e225aba92318e4258508bab24a88b8b143caa810931c9b9472ae45c5e95249c4d822a1ea28671225749c92d14233431c3292630c5c8a2912274156ac89b0b92fc448d11864c4879011d42a49510f15251c4a92324e42c8b91f2c44044b4950ca29aaa88911a2a4a08808a95142a44689b0ea48cae94114f5353112d28a47d0911f1dc4b8a6a1e2264e8afa2e5793209724e44c5893327e5f9392d417a31ca39322a4508b91264e45a8cd04190b2024c95728a51c9c8550e22a45a94947c6185ea4618e42d170ab1522845a90243c9e9270c3234850d121e03393728aa895f14750ca690f2bc588a917649c4197a42ca3))))))
(br 156
(br 76
(k 8 25 0xa50a50a51729a912284ac86b0c72f421cbf091172538744711d456c9316214f31ca18930d62445888516a286a390916c2a2969455e468a3e26a10d186b5a9e0e26b83897a744c78872ca344bc9432825352703f91947c18e8c92d594b095528e25c6192708fa329aa2e0c71868c899aa2554a98bf28656c388bd2b2504a392d4dc29e4fd272865448fa62286464528d12aa4249194f22e4c53b11944c23e2fc3b8c7276514a9a6a0a52d69a89f0f628ca1a3223e9995911a30c849370c72320a54d4af97a918a8a6217a508919a244d0113121a50c6891913328642486a0244c9b)
(k 7 34 0x14e25a1232966d42c56729c98a3a5c4a08830c61c43ba3e5545295b1264644490126a11f2f4bb01d51f29c688710c61dc968a52125c8ab16a57c14e5e8892822ac4a91914a2d54f0a394308d17260ca72be0be9a83f90e2d4aa88e8c64645088947c5288f0ee53caf0bd4dc9d84b4bb26e4c44d9193564049e97511a5444590914e6b85a93e13553cc3))
(k 7 25 0x1350528b14844d466a8225ca589aa021322f87913523ca89570792328e88e9521769884596a424d70b53442428f9872124349894b0de23c438a511a4048e95e2ac51c8588715657c4d49085ca16c3832aee2162eca29512124b54f10955c3182f32e216688712f417a2d4404bb4d4a89451354b4bc8d132e58435c68a3214e3794d2764c44ba6e26c07935e4b4a747527))))))
(br 128
(br 151
(br 107
(br 132
(k 7 25 0x18422653545304614752324744b8ab1652ec2ae4c8ca6bccc85d88996e9e89112331c2bc948855040992dd4d2824cca88831462ad1b14d28ace846a2a26644cbf06b28e25c558bb29e1945f915232664489414b42fc60a3e1322542dd152742dd49)
(k 8 32 0x2bcaa932534b89292864eca39491764b48e92122a0c2176a789947c1766089921e4e8519221324f86094225c2648523614a28ca08892d64f4949591364d4a191928a57c504bb23a454564b7a1e56cb70a0a46246a791b2ac43c8f94f14c0c22ad1b28656c498bb12a5144a51f13643c8e8a533426a9187310658ca98a11362ec3792122a638b295704e86131e33463b0aa082dcd58c719a304b5b0a54c94a5a50ccb8aba7a1323e848a322842651f44c2dc428bb2765244854f12931c8e8a108518e8f8a0a7a29e8d84c9465482755f27e48cbf94f28624c3051f04ca3e9a8968ab24651cacace54c90858a920a55448ca3616e9da660534644e8899532a43d8630a92c44cd1f0c22c6a784c8b1232474c116b43c44c4cc7321e0ee3789f29e1ecb726a26cbf))
(br 99
(br 76
(k 8 33 0xa55040a68f85f9652c22242250b19914547cc797f34a2454f115465130bf15e1f45086f12a4c4b3af60a62a25f8a11124a53f26a23e0f8fe0ee284c992616544c968bd58c51449a6e232618a68934ac2b461a8614210a549352c62b4a189320c4549c92d2f64dc94889a122b444896a3257ca193554c24c24c94a1612c54aae0c2a5a54cb193f2ae194b793944c2996126651c8a95f15262c2951f23256453d3507f20c6193115a26a4552b26e50d2315112912d2f65351353caf90b0392fc3d8651122162fc3ba6a2164892b15a0928a8ea14a1fc9188512a1d49a91915e55c56856a2a29e958429124d82b51329e56c418bf0d24a4a184a95e31a5e87523215a515150a5214958a286325620c3891947c2dcc10da2322628fa6a15a23e529560af2f45910b28a2562f51328461)
(br 149
(k 4 9 0x464af9353049e838986454ce941)
(br 96
(k 6 15 0x9691d11f4a44f95311f24c4249ea26226aa81d54f0f2a686510a4d46d444cb717e27c23c6f1565253315a0ad1d4c3)
(k 8 27 0x14508908f5342bc8f8852a434849abea08ab1094e49e89997a254aa8548fa0a54cd2110946437840855cc3a262bca492123e509990f6504668bf4a42b45d965126254428af0bb4245595317a96848ca7852a864788327a5143d848c8f5045e89f30c2e22b4498850d22bc55a828a88c8c31365a4ac856aae1f45496515e24618d0911f2ac3492917a4dd1d04f86191e53caa8af14f424a522a15e8988310b2525f8ab1332f42947d0de3a88f825952184b09390a25344cd0b12a50c2493d4d442c07f48c548af2ae5283aa6e4791517a25c2125050b26c4cd5f09b474559290c30ee3584f85ec6f27e59cb889f23a214999452842259b0735aca688593323ca08cd047a462849986b294568919361292842286f10a2f49705ea1211ccd95e14a2825ea6e2aa212c485088912a2996728625cab44c4fc968aba664d490919141454a994f2be4dc4dcc356cb7))))
(br 95
(br 137
(k 8 22 0xa684b45b94a2549b9152b24785ec990a54a4af9692c226d5717a07526ea8a3e5f425a55d412d22d25891f2b22acbe92951426ebda7a51c4b4a0aaa1a28e88f89522a5649495528a216a393d23a46447ca90772ec152ab95e282264a391f4dc2dcbd09996f2162bc3f8bb23c5e8968b22242f4a91620fe2a45ea362b46891d25d710a50852dccb9372ae2243a94716211e378ab8ee2f4505551a228256854a3e11e5d8a2a9eb28a29412d62a43f8bda122743a9992aa475310c4aaa55c356aaa9e4c45d8ad54c5052b)
(br 97
(k 7 23 0x13a2ce244a084788596e4cc8e9151065051b4b42c8968d62241f80d28d92e27a5fd0b13a58823c12285a5a1cc1ec7123a2243c8b72947712d11e1dc9f2620914b4ad11b0ee1acaf11b2de9d89b95b266ab84c9672764c49aa5622a2c48d830a161543a84c95a11cbd)
(k 8 27 0x27d0b0c613246d19039282a888fa6a2161189d9522ec25c7b08eace60a664c44d8b394923e47856d2d0612f442cd13562ec9d9062aa63c9691f51c2145e8b12f25ac9a87b1365fc57a1e10925ab388f89f2122128d91d11f236cb8ab11f23cac93b2ee9989b10f20c13a1ac858a917a2bc4d88318c2b8972365fd8764c3782b44caee5fc8d8a61674cc8f93515b43c4798b04614c4daae2325446894f1365bc1324b8af28253c3384c8b23193508e57cbba5605ea36b395511b4b4bd96b0766bc46da32ae59437997063136a793b11e4c4c58532b643cb7068a1e4ed370b717625c475670de4c49594f54c23625a8c884aa2514a69554cc9a95b3162362990f09f1bc4d93725620c73)))
(br 65
(k 5 22 0x23e4649194d15a4d44c8ab08a1bc9f2c625c3387d14a0fa424bd09730ca084d50f2c45d943)
(br 91
(br 137
(k 7 19 0x2820d22f253ca099a968aa91225a1bc85010a528b1504988ad27266aca0de57844a1215655c0d82d171554a107b26629e3791d2544c8aa92d04a96711a53d57514a68590996645891d304534609152822b43191d162264a909e825d2d284ab88518226225c9b2c28495507f1763784a9325ac264a69370d62945d8ab12e1bc9e95e27e2647110b5041acad0ad2a4bd)
(k 8 27 0x2864b99b14661c3b9670b61cd0b2be2ac5446193510b50cbf8545434249c9211216742ed1d22a28626c298bd0d62b44c8c327a4e52d48c50d5327651c48c304a391d2ae464cb83b976619291412f40ed4f08f132454548a60d6c58478e625c0ee9188528a2f50b0c311e6693b04ca364c4cb9471766cc9d92307651818cc30a62ed6b11550c292859572aa5a4cb9b33565ecb59392c64749094522a4d83b83b932a9a6e13650c4d5231864643591d2824549da6626e53c5e897242ad8284c312e2bca38bb2b628ca98bd05eab64d8cd32648d0f))
(br 102
(k 5 15 0x8fa522342ed4129a2943452b1624dc998610a650c4d8c3)
(br 135
(k 7 26 0x132478a510a244b79351a32165184986b1423e8d115225ca9868a562f43045728e18222a68ab625623cbb0c31fc1ad090d10d13048a89915a5551309aa562129494d2ca294568ab9864f82929a9191a2214508ad22a57c9d95b23ca387f17a54d6b05e9352c62b64c86b13524c478c4aee1d49195e25c528a915a4d858cb78aba162a43e84714256c51a6e25c5d9932a62f49187f08f44c9594713e15cb1)
(br 75
(k 4 13 0x9c91b1324645487913a2245087111e2c4294bb)
(br 88
(k 6 17 0x13229e19c2388909330c4a8570de0fa4d8a103398626c6b04d8ce44d4108f1861acbb2bc15e8f87b12a1326094f2261bc5089b1fc998ad)
(br 96
(k 8 29 0x8e9090de2ac9d83b932152898a3a5224625a23cca8ad27246c9d9312ee59ca29573462ae9191d47c1d9632b64ac11e11e3e86884724d3715627c3fa2623a7143d8bd25618c918ce14750caf9194243789491926a1fcbc827c7548ca184a97a0fe4c88f0de0ca9b8d612b212359452522844694f28646cc3137246264ad9352ee4ac3f91926c5548f826e2acadaa24b44c86b47d352525144644dcc32528e85e8b89324a5132120bd5e4aa94b2b6524959352322349b1dcaf)
(k 8 25 0x499a2284518a905249b845242454c3146504ad2524d42b44a87d2524243497a0e211a61a362a442856a8617a8989a85d9861865088d9a22a48f1230d64d95e11f25a5542c87d0650e235830a860ee619352bc4d5190770772f4d108997a2268f86d0e61e4a18a11463444295f2324dc3589b09c4e90b15223c559320991464848c97723644c6705e899254a28550ea1e49a9191dc4489f12317a618a106b2743d8851362a47f05191f344378810fe1f44489d0e615aa189b91e15a918ab14321450c9b2a64cc57)))))))))))
(br 141
(br 107
(br 138
(k 5 14 0x2ae4b51d17e26e254999470ee25c5585b9662343e8a315e47d3b)
(br 102
(k 6 21 0x28c5944ec949122ac2f86f0652044a92d0a72c4b7037a76468a10a33044a49708512a67cc797f14e1dc8c96616f13b4fcb709f8b12a628cb748ca887d55c4ec7114125223c9b9472a22351d07d43c2351f)
(br 186
(k 6 20 0x2a42465349093925a5243b87b2144845394a5544747508b2545085796214a474989462de48c8c88b17e43ca4939424b7042a125991f)
(br 96
(k 7 21 0xaf4745089d0d22862dd2909d5e42a52311d0ea4688c9555742ba2e25b8ea114869493325445496d53c4f4949372ae5ec3696d13a23454951614264b11290fe47c968870e24c4418771461d4868424990ea2c438a9a1325f89d19416e9495d11a4745511d1f416e1168eaaa464a8865246998c29292cc55c3884583aa1219499845b061142896e0ea4389e8b12341dc990af54495)
(k 8 31 0x16e4c962184a98a30ee1c4439330a90e61fc3d8a32545598514e12a5085b9024643684c933129424988ea1f406b1a48f8a127a21c558a314e5491654415eb291a1524b8549220ae9551629483ca9a5b88114e244b68652ee48ca888d27412a5b9662465948512906911e226554a691629a229570d65b8358a62a6274b305ba5248c610b74cc4ed770f610a5388d0fa2c4a505b89d9125293d0aa1a44695d0b7a76bd89d13d6142952928616e25c519620b74ed5523e0852643e8912a216e22ca516229c8f95e14616e54966a084594108906f4ec4ccbf1062bc2bc7f1565485791a1f448ca70af1dc968579420a72dc7b12e142518214b29a509a1b42a82b0ba0fc388971421f45285315e548a32cc594538a32c51d)))))
(br 145
(k 7 26 0xee29226eb290914a5048a87318629c8f13762caf86053714a474548c11324244a90a11e13a6195f15a294a12524b413f2a4a72f40cd22ca715227451873182b996e14ea397f0fe08f0d2216948a51a34ec13a5093b11628cc32dcb98bd05397a344619291dc62d470a31fc2992d286a78295372823048e85f1862c4b695f15262c9f84dcb1282234528a723c8c87f0a650c948d12bc418ab)
(br 138
(k 7 26 0x2fc1841a44887d2d611a8f8a92f46888911d1d45ec9d0b723e58a6e17ec189323213747caa8750f25acb38951522c43784786f10e60cb68830e625c990fa17e224a19a21ac9693d12669869a660b31a24f4c38ab0be20c4ba762765f94151c16e4748c962264a08432662445189330c958378bf29c3f953)
(br 135
(k 8 20 0x2fc5996e5f4af8a90aa0b72f4950c31372dca50bf05723d4f08d0d630cc18b118c2a421afe17e41846a3e2be26ea88a696e254710a51628c86085544ed4715355c21d3d157574bf2be24c2fc579820bf554bd08b2c4a914612e8c8cd1860b2a122ca4597e18544c4c98229e3185796228c378cd1861864ecc191e5ba525d42f45999330629e17e2cd312ce64cc1973534be898ac655c58c5fa5257c4f55328e2a62cd3f05091e2ae5996e29e28c9b92947d0b)
(br 143
(k 8 28 0x9d86f126a09752ca1fc959191025744a88d10e42c5086989d96663c909a51021c451d8532a2944395111a14e3d97514242c4188588326e2449593914a51c15c59a765197a12910a5e8952a41d4429561524ecad042cbd11a2945194e58855455a8e1dcb695132a4c48692d23259cbb88d1475949b982252276254d123c34c51d410ad4fc9b8a0a7612d254b10bd1525046509d86f34c752ae44c15d254969a9152699810655940ea4c94e092554c09192762a48516910a599310855b52912d26e4a43a93b226528968b31475050d0a917a204588772ce2b43d8549a65449b90d1cc9997e0854a4cd)
(br 95
(k 8 22 0x2424ac8c93915e504ab8a9a522c49895d10925213b2a4aa8af15a988b328e4e4504b1226b28c28a92e64c4ae95727a3044488f13a2bc588aa1522dc998a710a276a98a4a1651caf9612a25e42f56723227ab89552542fe53d4134a614b69392422929491925644ca50a09a6ba8b28b72125e49896714a129214538c1156224588a515e10a5b9792822e29d9315b45cd890d117a898b6a5614a28e9daa21552f469a168e8a38c311d34c474d11472640d151d3b6ac2a4430d627e5385e9574cc2247118916f4ed410955444344c94729414e5e8409222825892d1822b40ca5e9321322c5790b11e4264b287929434d1d08e9a62665e9522aa25c3c8770912944a93123a2c4b31652250b27214a1d44ecc329e276b88a7226604b193346537)
(k 7 20 0x184cd4fc378a108ea66608b10d3524284c313227e5e9130a30cd42c7725a1331125ad1d10b5042ccbd226c78a08aa89e5ac3d8971a614eb988f266a780ecc317a254af28e57c5cc598178b2ac61324a9435bcd5853c7751d3b)))))))
(br 96
(br 135
(br 171
(k 8 27 0x29a9893948c5f95b16624cb58c3332344c287126e47c5494909908d28cb986b0864ec0bb2e6a7aa24e4a482bd511d44d8b106619d232c625659893057a5661a6a08730a95aa623e534aca8a26aa385d94f18626c598b7142214a29612b64dd0b1594f42162c43e9532564c94f2d62d6162a784ea125eca38572a4238275351d49e89a9861952c4a28aa21238857899344132a292b2aa1329a9311a22842a93d26c30c18657a6e28430d491521342a5090b33445549910b2a61f44c96514f4d49b15326228a309392ca554b4ad6336428d29482bcb31a22a48589a93654c498c31065e8aa9392fa59ca393f0ca564a88d130a4344a93d2a62a6a28712ee23513)
(k 8 28 0x13913524cd704c9ae3a8b6a9226a9d89d90e28a3491f4a4469772ea146b388693514d4a45348b12a4f52307512656c5993f11a4ec7d15a2462cc4686b2ee20cb39862764d44a54f4ac256a99792c62cc618a935e5443488d23e4eccca6e23e29e5ac9932a61c598a6a121f46197551c2b48489b16e2529b87d2ea29a958aa98620cbd1290952845787d2d61555353727e4aca891f11a29abaa2628a29e9a94923e29a5e89a91a29eac8950d74ecbc89a9472262ec2b8ad13a24c8f94912a565750bd26a2b4c490d27e59d6b0d29881ae9da6a674b49512b25d42698531e604499491491321b4751454a44a57912a1454e56514d2141aea6a7a2da8f90946453c565231232bcc297528a30c5995b0af1af4ed3709a2764988521a4f43484194f4ac5157914d424a384aa26555611390751b14ac8f98732e51d352524dcd11232522845e8a6a6a20c4a4bf28e47d0b))
(br 143
(br 157
(k 6 20 0x1454e4a48bf0aa55427caa9a64a43891921a5c453c338b6ad6344cf99332e604988a7a8e1f4c386ba662b25f89d2a29a8a89894749b995)
(br 156
(k 7 18 0x9a84d5231590d14d55d27c514b6a9e0469a24fad60ea308598d12f4bc81166985527ca188f4a44a4264d11a6336479431621fc458de2be17a5652342448d3709494223c5cc7726a21444857a5626ab58cda9e27c5698e132554a29852a22a29a9ae1bb0d12cd3518e9980b6a29a50ea31c43a6a8c81fc69932524588ad2a2564bf)
(br 186
(k 6 18 0xde564544c496b0d22c4ae8aba5a3129f9992329a8479162b22ac4289a8ee8e8474af232bf855d451714b498a1217a50c8e96b31cb483455715a28ca49792be57427cb12d253c5e87d1164c50b)
(k 8 24 0x234a295112d5dca787515a15e5d88515131c2f42ba9a93223c848d31762ac5fcc708d5e44b4ad17f344a7aca2520d66895f5544d4948872a22f48e88f15a5181d56512a4d4594bc9292ba308d315631c46a8e14227ebfa160b5ae26b43293f2166348c96d17a4ad29189344aead22b22ba53c518611ae224b68a88fa2ec59ca909f2c427d932925149684f8994cc13e3b8992ca2ec598a90991845897e15263a6a11a0d15c45fab2554428a116211a548a33626543087d18e26a579312d28e828559166274234af1ae2fc5495d262524afa1209f2fc344a310a27434851a121542c4b317624c1665f86623a5088e869877264c70fa25a5789aa8626a6b85084ca8a5486999a948a4859a1242c5494f14f2ec588d115a0e2519332f557))))
(br 157
(k 5 22 0xa5a9e1d44288b186344549792665a4ac96b27250c53d190a8a6a9b8bd252424aa945)
(br 107
(k 7 25 0x286224aba12096a9a475231628984aa522fcad96b055c992ce54446a8e50c9fa8a4f4424a2a66614474a6aaa32e3789992d2de5e4af93f2d65749eac213f534b091629a564549712c2a784b52908b474b294f4dca485d44ca46615191194d426a4c88b0aa6a43c94b266664449792d25249b885126554a296b23a868574990d257c4288d26a594a694921a53d39)
(br 99
(k 8 26 0xa6a6e50c1d44a89ba521a4ad949286998c297a23aba89f89fa52615791590954a55d18622650d091331324fd610a2a3a1eca89752c250c61a5623a86823d330899092553f48c0ad42c750ca1742f86b2e62f48489f847a164b5432c220c3b90d17eb288e8aca7eaa84cd290994dc868c30a2a5284955256af8948bd0894dc6194553c2164b53f0ee57ca792b4d45653911305d514aa8aba862e64c57509f2fca492d1751861c44295d29e1a44c92311d44d2b11d6144750d09f1132624ca1623ab28a7a6aa389685b9322bd19)
(k 8 26 0x1672265fc4a9592ae554b99312524d4b28af11308f5342c49483aa3a5f896a6a1dc264a110b27ea18ae89948c5245cca15bc4984a51308f2ea859452ca28c4985b90e4d557135252264af10b3443e84792d2665543b98622647491a1a9b8899651fc514a8889a7e5649895714224c5790d15148ca588d10b4cca193557c44c42c8527c3449495d212958b090d22624c5088d28626e50caf246a3857d3313309a5549921a2ec3797a15e1194fc9e96726221a5e96b1375842469ba5255442d451234b4535472125b87f10b27c4192b286a78ac923256514b289f2324d539))))))
(br 91
(br 135
(k 8 30 0x5349aa465549887f12a2b44c95310a5154f04c8bb0fe14c8998b2e64249f93d48cd702853127e5249ea464d46b0d722c44d190d726c12326d4d2f45354713b4dc534b3061a762245087f28eb595b02653516255c84a9a5f829435d651320b31a4bd55c29aa78f61ae4589193a0d7534b19830422841bc7b0ae4dc358b328e1ae848a6abaa982fccba12d685083a95e2542a8a52925882948527c2463490917a2944a97629a6682945889955c4ecbf19a5cc224a130d2914d0464d7112a79af3169a8cd07f4fca29210c32fc5995b21244c4d5470992544293d07b4dcaaac22762bc898a798651c30cbf0af2f45b5790bd5d4a885e83c94235ca3845292235090b32b45749aa46332669314e40ee5d89b9452e651c9a96317e6192114d2f4988948b342430d750695848ca161494d515)
(br 133
(br 59
(k 6 26 0x25248cb28bb899a46a6935262246d18abae663c1e445a3a132b08abaea2f44cc5f2a613a5f8abaf62a2ae95b0aca9aa2919157266968674dc3f89f)
(k 8 33 0x34c04726c4287f066a18a08ab8bd4b4b488d0c7474ac8b127a4649093144cb58b314e53c0e234ca095d0ca17cc58ad44c44c6b07e48ccb87313d28411e5f9362522d8bb06b50c113594c759c5949496617aa78484bf232a489eaae13666a9a9f82aa9995b3029498930a5d4ac9230ca30c568992ba27ea794121a2529e96114351498973157252a49351315448c84cc2ec56a869f89906130cb0a5a029a86478c71321432ec6f1423346194f16c2342b48b0e61ec5189714a08b50c9b14225429c45a660bcb78b32f45f82953f2e60a72525aca096927a2ca5fa7e30d1d13f2641329992944c5c4cd0a9132575452b213f14d492620bcb0e2153f2ba5d4b8941226334ac85cca54cc5953126acf85951d5bc4a54f11d4340852a4ac8b8a922c44ca7e09e5282a89d2ba508c313f2ea2986f26a9195b0bf28a4b55106987b4b51953537))
(br 145
(br 107
(k 7 17 0x284b2935276252968af2a25044c85497542457d1512d1592745955d0af4744eca918314e9a82a54123a8a82bc6f25a5884b50d3344742bd152265daae12a504bc9094e413a2c48491d55c4eca928e4fc9b8a79422143f8cd4cc23a8488d0ae1ac114a50992745485502ba9e9a837a823345d81463a94253852899176424668a726e57c50a66146234a08cd15e27e4e95f0cd294274992154d)
(k 8 27 0xc194703b9571368995e30c9996f2be23c0a7454a4a6a2baa888aaf212a9893d1590865ec3b94732a5849e9314749485c51d4cc29c2bc8717a18c4c89b2de4eca3933252a08bf8a53122bcae85e4bd11e2ec6689d14a2c4578a12c24f4aea7e2824cc992924a45251926aa684753f1424a49da4206b2b2484519315745d8a72662949e8cd2329c89d89095e5444547728e242508a0a9a14a9993930d3702f9092829f8c32665bcaf8fe11e4f8a093d12a464132a89492c25e498965252574a693f27a58cc5a6e29a84852afe26ea392113f50d4f))
(k 7 24 0xc2a72434b896526215e90a8e1bc4e55325a17a3369b92d4ccbb899ace28e54c8495122a27cbb9752ce4b4a1a8209cb0a2953713e594a1a9e26e2f42bd435845548e97528a544469152ee132b294d02bd5d225411336149e939262252bd8a2a1a31eb39530af97314a2145d8971a65ec4da524f899a9eab829a99a6e51c8497529e5849c87f2fc34e30a5654d12a4b4a2a6622c63d433122ae449652ea4653f))))
(br 107
(k 6 21 0x7d272204bb22a8f8950ee43c5094d0cd29c458af0ea13516624489830a4625cbf8a34e41dd0f14226c3a88d13a2a49915317e9985fac20fa5845790947428c85)
(br 86
(br 161
(k 8 28 0x54451cac99126e8e95f1714ccbd9492424c49c9530475150bd234234a52ea1322957f0bd28c5953916214e66a3e54c57cc348c1163345e94926631d1f13296857a7a26e24657a9a1320308d645aca2ed3b08fae260c5985f17163c898ab2f6484689492ba5ac6189ba7659ca98b129a57d4512323248429d2d1062fe2aca893125a5cc5fd871068e96927a0a547c969532ce4f56b165132698d102151d2165399a23a9984c847d7923220c9e8631123445da3aa284c8af27a0a73351d21c2145791a2cc234b14fc151464a495d31c3a94d0ae2849c87913211d28a21c4c91508ca3a4fc4c95d44cc75fc258ab08ca3a5d8669a217651840a7a5a4468b12762cc6191e08c98e9190b53c53c97)
(k 8 25 0x14524613b464699571262849888d19a21e4ac9c89da424ccc31a248c898a712108c94a4852326263842c9594731c5f8d3166124548d12154d13316519aae8c747c344574b29a9142604b081ca62918a532a1a6ba8a6ada2424d90b1525e843c9da9a4646395712a51444a7a16546446945276265710d31362f4c297514a53c9f93729a42d4111315d18629d1924228cab94f12151c5793907747d2d08b2f25445793b0e615224625a9baf25a4c72260bd31d3313f0625ccc09ad24224c5e84556448c8c9471844ed411a28e915))
(br 176
(k 6 33 0x9915e524428951361dd2b2ca0fe5f8cd17687835a4629c6395527a4b4909953125c45e94128e4cc9b91522642c8e94d)
(br 166
(k 6 28 0x15e30ca89192ea2ec30c6f43d3911651c8985fa6e4b46687d1a2504538a398e4c45482f50f42444d330295131a24d4539194e5231774848e90b)
(br 155
(k 6 25 0x4c55d28ab786b28224ca38a321a4848a91d2764d45384688b23202cc548a665d732f414e599a251868a2610e35829d232b652c77126224464bb0a19a22ec8f13115e638cd1a92fd1f18643c44c9726617a8592b)
(br 143
(k 8 36 0x2bc264918952ae1c4bb8690de15c2e93b1a6234458834e41f40772ccbc8651395043895e1ec18e3f94e20c8587d2645045710205295e0c684a72474859a25e85382f44c966154328950f620d3918e42c910d30a09a65988d0b663c3885e90e22c6b0811323a853933246448358830ee29c999192762cc93071029ca54d44587f2464ecbb88d2648e88513934c439560c72fe4c91d1a62045588d23c0fa458d32a412c4487d1222a41f9952e25d81d4a19552665acb6834a5a434989452645945d32e61cb39752ae18e3888f15d21a554ba96b2ae23ca285529c54853966214bb8bb0f62568e93b216508264951a21d44484a8ae4a43d8852da464498a1176878264d127c18c8593a0e2668538194cd1262645091512105e2cc8597a1745294627c4790f0f62ecb103096634c1665e883266e08a8b5614a6acd11354644f83396244cbf)
(k 7 26 0x13509a97a688cd0b3932618b12be29e3d8525672b653cb58cd2f21ed1911e15e13651a522564648513b48498826caf48d0f18e50ca094713f14a434aa93125a50c8c8b329e89a7227e594a295526234c4694f26a4645194e4cc8e90b)))))))))))
(br 132
(br 151
(br 133
(k 8 27 0x2ec26431cbf8a30c72e2b3a8218c3a85da525dd1f129534b182dca6976a184ca8e25c8b8548bb142274a38b50ea19c5287b16125a5b82ecb71dc27c8506393e4c80f64793e6984c92209931c2ec6f24c1765bb0e57c11e5b92e0c72ec5ba2e8981dcb712e53c6894927a50c2395b0d646c428991225e84786393e28c9b14f13234c5c8bd14650c6089b20c2442dc9d2321325c91f1132a41865a84b9524184c98226c4784c4990d12f4a7ac613247c9f11f1324484286b2ce47c8d9490bd5fca504296e2f52908f90251cbb2fc4f44a4bf24617aab8b728a1a22fc608b728a48cb89595250f)
(br 93
(br 82
(k 6 27 0xb194d0ab51ca091d2de2ca9497712e0d66389f0e229ac789325a2e299857ace45c8c95b1721f49d9491060fe8f8bf)
(k 8 31 0x12a899312323d8392fa194b897515249456c4a42a49c94d2ea514b096e8992d1af2c222498a2e2a2919190a91956512545444ca69152c246559122102234a889127a24d410811292848310f2825189e88b8a11121c4a92868e8bf2764ac15f2a4255291462ac8f0a945ccb92b2ee51c50cd70ce2bc5f8928631524e91947c4544eca933247c879722ce48ca792b22657ca68bf15245cd10c992321e4ac2686f11d17ca322e0f6898910a325c0e25193e24c638bf2d44f549025d4f27a1562842992a12ab081198f1145144a91a2a51307743c4e4af126244ad8650ce3443e88323e5e8408c2a3a16eaf88d11f4642ce8fa7a068aca468bf2521554d08ea464a44f9672b62fc2a51f49447423a5b8f6968339654ec28e948949ae328594652761dc5b9170655842a92b504a482dc951562a4408a322e20c4990f2f4c1))
(br 138
(k 7 26 0x13a2322caa189b1521fc990a923c44cb72fc47c5d0994b4518244bf25626caf0d245c13a4a49591928657c5490245c4885d23e6b82bcc322e3a847c9593d2ae4eca90ea5645b98e0992fc3591723e31c3a92a1522746b926096698b194723e5c84f49d0b951c9d88312a25c488c72561d42a47f186468928c334428c4ad3d08f11a8fa3a0f60774ac4acbf0931acbd8bd92217e8f932474af9630ea2d45593d28626c519791472dcbd)
(br 143
(br 94
(k 5 13 0x28d470d61821ac9317263c0f23f8ee20c4c84c97e182ab89586b0ee8b891)
(k 8 25 0x1430638910ae34c892a4106474c717e17ea384f4932a4339170ee464a19820d624c850bf0c163d4105f98e1dc8b87925651c41875156214a516746c0a39a66093e48ca191734423a499462861226389511d24c8d8a11a2093474c111d28c24c6089597e092a19170ee18c51a5218eac95e0be284af89ea52124be88c8ea2baa195117e46c928ab35c2242a45f8a398e4ac3a94a4f4b903591351c6891b12220c5282264c91b2949e91d1822ac3989295224aa1863a665f86394209194a44c4898e3b84193324c14a4744898e20c9e88e95227250889a521dccb8ab1a24783b9471822a4468752be28449aee26634d1714328c18e608d306e1e4528a31a21dc9f0672822a42c8551821948b88f25620c488850ea4f4578712e47f0608e22fc5c94515231c4c89f2d44f4545291461529286ba86286969170a52e43a8958c13441c4b50a52349d))
(br 94
(k 5 17 0xc593129a4b426c83122474a390f09598e9e8638ee316429612f259ca48a3)
(br 164
(k 1 1 0x133)
(br 149
(k 5 13 0xbf0d324c6b84998e304c28ab93b27463d3127a276af8a293d2d231d434a450c7f)
(br 161
(k 4 12 0x27a344488b2a5228c4f4b91862d44a4af2ba4ec9d)
(k 8 28 0x2265b8c70a92fc2dc5a8c726caf889a8a12ebf8d30bf1fc56c5e5132248d8c28cea4aa786994f17b56c3f93945c13ea794b27e5049c94715756c8b90a9496111a2522262f6624a88c71862fcb4a529295f1a62263f84cafe0b52caad9792fa5fc3f9474c4204d10b723457d61165262a7a9a2369d9671655644a48d97530a04dab65fd0f11b65c2dd5915629a54aca59c5954f1294940bc96ecb89d15718e21e3b8a10ab9369c87f1a257d7b4a42453f44c43d3b26654435c55d132b653ca89752ce4ed4105751328e2fd2927669a7a2b60bcaca2f228468a4a62ccea5218e49a264eca50bd95131234d2922e8e822e2751326251c51827465c6b93144d5711313ca287b2dc55d8909b22649a522f6224a39612cea085ec5fa26584b394a2ae59ca094f54446849a3a2629d8185252a2564a094d23a48c8b97f2c259cd363c35c3f9172ce5845294f23a48ca39254b447519)))))))))
(br 139
(br 138
(k 5 15 0x15529255c378b911a594b98d716e23c9da365044ad0d)
(br 141
(k 6 14 0xaa8aaa821295554f27e2825ec529852be2dd572ea0d31ae94aca4ec4cd4915f09ca8e5385b9ae53c9da1a29e4fd0b05aa662666b90b2ce214a39852ea2954d)
(k 8 32 0x1331aeb092908b29cb70b72cc0814a44c97316622c4b8c72c22e4b721a52d4f0af214b593b113252448a0a9229e59d5712615e2352b09909929c478b91663446b9361651323a8104d72143488110d2d4a489514a43c9d08d0610a757cbd0e28f88685651f0aa5dc2e87110a14e47cd588511a528294992cc47cb907724c618618f6534a490d26234424cbd4e4d304e8a55345395256c44c5943a88512a4693b25a5544089489d0ca234991472f457d3909520c252c49662524d8bfa5621e2345baae12b57c8915f5242be25a6b8b30be99a1a0948bd2bc89abe1562a45a98534a65cc747c0be224c72c2534d330423e9c94d46414f1a6504b78b327e19cb72bea68910bd43c418a70b74b44988529625aab887ab6102a491923e8589991f13323e30c6889b12e1d4538a52762445493f2b253519252232958d30c142d1d)))
(br 107
(br 142
(k 7 28 0x509250ee5188925a254b396129a1469c8af2fe27cb793f2ae4cc5f8468948bb14610e5094725a2bca996750c43d610d615250d570a916d47cd29393124984287e2564fc630af13e13eb2a4627a4a53304290e2d519095252286518ea2524cc96a9a2562564f49326cc10bb2321769e8ab18e434a193323c1769e9553325acb394726650c5791921a214a09572dc2d455cb729c4ac28c2d90d11659c50ca92465cccf88f29d1b04d2362dd15)
(br 73
(k 5 16 0x2a654a562bc329330ea53457d1322a29c5583496629a5d9510a115247d25)
(br 148
(k 8 29 0x13e12354c4c88993e2bc1c851312555572dc5484e97e50c5451f09b31c2bc2a8fe11f3042a8952a60e2578b508931c3188a1522dca88b61252742247b25611447847d430ee544a68ab1662d44d8b7264a11254540f65b8a31664ac4c94e2862dc24a5094d1ecb88a1a5623cbb05194225c479710c21344f84f93255c2dc549121123b89b07f2bc8a8ba24a09511ea198216c4b85511629c8a9570bb274578ab095165274b70a6b123b88f9320e2304b50a9a7a04eaae5ba4a4fc5392b23e4f85389f2be6385090f26c7505798229cb68a90b71ec47ca98a72562eca30b71362ec3c8891dc2754d07123c9c8ae0892e24c86528a4542e88fa7aa084c8a1a3e4e52d15712a1d44d92511b24a54c494b49820f69e88991ea189e87f24a1d4495655748a8770c14b454c2755d2be2a65a88da7e0ea3f891a66504aa84ea1e0a115e9e91207a48ca71134b42d5152dc69)
(k 6 23 0x2dc95810a1dcb696ea6945152465330d208d29ca114756429d512922240712e54147c1414ccb711e5584691f2bc2826092531c16e2329291a1d48f9762542c246a2a1764543a86914147cb5))))
(br 135
(br 133
(k 7 30 0xa38970ea14f2cd291762e45d4bd0ee4c45289914610a2f43a86b1861dc5c8bb2dc3455502dd3f2ce53d652ea18cad9612b2574988a52fc474ada3248c4c5490aba7a624ae95b296544aa94f09f514508ab96a57c2d47511a48c4c8a528e5245e84f946132bf8948ee5d4b58b91764c51f)
(k 8 26 0x5e8a3a3e18221c518bd2465ac3d94707516a55cdc8b31262b2182ab9450eab89510a316d304bb125654544631252fc544bd1774ed1f4740ee5d8b917e44c5e92b0bb48cb59612ae5eca695f2944ec970929312de5944b82f2925545a8692849e89514a2248e96e24a4c847d23274464a9a3626c28a474c13125fcb591b29a2944c93915714d08990e13a41aae0e63f99705722618cb594d10aa397f2a4594cd89d2bc545632fc518439661d4274408990fe2843a93623a1ec608750d24ec4949f19c21c15e8f91331228ca913219c9587524c2aeaa95d28a2945194d1364e55f08f13228c428a10852cc498c79823b85f8c49324b84955727a17ea398617e4e45094d1862cc4d97a047cc151ca92a21469c9762760e62aa898b326216647aca262c495323a042ae69e9860ee1ac428ea1665080e49d1fc2841e44a93d2ba899760390a50ea3d91d2d65b4bb32e55c318a31865784c55715e4d8bd2dd29))
(br 143
(br 141
(k 7 24 0x42cbd15265cbb96711a20c50442cbd0e21ec3b997112a389111e2744a4a52761a60f614a216a0a8e2d46714159442c0e2a394a22c42c812ae2ac8c90614e2529e88b2a451d391472721e4869152ae214bd08b1315049111e59c51c4ea765f8336948af1ec2aa4acbe9852f69495d2ea4348a9192624fc9c8916249d96711e5dc469a228242c3a89894e5c825844d550ee5b469a8e654c289524a594cb8b313a2044798709920cbb96717a42cc1)
(br 133
(k 6 26 0x27a5e89d13223c4184a4474a595f28634cb3a7a574968b913a28c5997313253ca48bf94910a6348e97329e28c4997150451cbd3055702493d5d4bb1225545f8a5)
(br 146
(k 8 23 0x9f1469d8d131e2cc2e49d0d331c3b82b94e1fc28c5a8af07518218e418a31662d4c3aca17e388a70c714a264294b315e14a5f89d16a4f84989f2a42a231c9f182408919434fd290d3020cbf2944f8591021dc4384f98216934caf1421d44989d09f2a42a4b54a429d231a42fd7709d98e46811e2e87715e948750d20fa6096732e5dc4a5510c6234bb06394211a614af0826246886096618c2669e84698255421d7317929c6885396628ca908f08f146bd93330629c3a87f16611ec493e18e2bca508f0d12a46508f1dc3045496a2864286093b0e251c13e6098f276bd8a50ca2a4304d10f628cd30bca86152699952fd1d)
(br 82
(k 7 25 0xc70c623c698830ca55ca78b50c70f62d45e8834a44f8d10bd47434d3b17e07e29c2285710e3444185a97e51c4889f23a4483f97627429c3b90a17a2ec470aa15d4e45d89f4642cc8d05f8c72529c92b2ae1d43484714e2745d88d13eaf8a9)
(br 96
(k 8 31 0x1fc2ae509332e25d4c798e48c27c890ae19c518b916659cd310e2f40be4f97757c57c449292bc32669a760af234bb15704748927c5e8bb262a29750fa1c4428b311d2bc5aa820ab11e59cac8a324655c5d88e91a9c8af0755e4694ab97a2cc1fc870519a69d89ca82166234551552ae4ec4757518e204716240fe31c4ec890aa2d4c295534a2ccbc93d4e427cd30d31a43a88111d2f4389295fc474b28d129e5c4ca9850ca2d43a9552525056b13b2fc24ca908d27451c3491d0de23cab8b31461462245090e18e2847f0890871fc698ea15e15e4494510a4681fd2907f504990bf5dc07f474752465049d8491a220c5997726655cbd13aa18bb95911d31c4089c97e27224d3b32a57d19)
(k 7 29 0x42810a439492f450892224488439524645a94e0bc17a53a82252214b308a14e6989d0e21744c8b927617623a29c3448d1222144740aa214c28690ee254a721c488d11a62ad2302494e3d88eaae5e89311207729e3f88910663853a824ec2f44687f2e41a64c93e0fe2e4710448e25a81fa329c84e4bb18e2e44f91e141224bf))))))
(k 8 31 0x1290b70a74a4b99390b727e9189b284a48a4a8227e498a385ba264f451c305131224e4bf4b444ca3abe1391826389331e52442a56051d0b4fc60844a5627ea0857d2b216498bf2926387710a2748aaae1694a51b0a39512b29591b1264545b88f1662753b1471822dc8991b2824f4858ab854d251730ee2a69f9124c4a687b11e6390b4a41474a4c729229c9c87b25642cbb11aa782949c9311422544e8470c62a4388b31824ac8d94151c12530cad94f27a4c4a393b0ea9f8b32ca18c4d9531a60ee2845493148c3d9550c73041d51309b27d29095a5226c9309f4541122945a98512a4f4a68a92624ec4da525b8bb2bc2469f8971062444991515e2649584aca296513648ca72261d4858bb22a9493b0f627e42cc12f44ac2949589104284291b28e5b9512ce494bf2e64ac61a7a1c49c8d114256c2165f8a3a562ccaa9829f92d2762163a9192461825d895925232534539390f64990d22a8e8a3))))))
(br 133
(br 141
(br 95
(br 94
(k 8 25 0x15215a4b8471372d49483446b49ca789b89f90630ca70974bc2b49521e25e3f89b8d32dc08525d3d0f22b4349312cc4d4a503d8b34dc9f90f23a4a49a81b16a49cb107f11551c5695312a5c45388327e2629796321e1525892929e4c8a0814ca38b34dc674a718625d6512a61c2e571162644238b51064849482a4b54744f47f2c653d431471411a22649110e1e4a18969165a4a793108329c34ca921e14e948939312d51f0b50938fe29a9b92222c4a84c8912c4524488ea1622c85a94e13229c790912e451ca194f262418b723a58d0d)
(k 8 27 0x10a0c6b164f52d4dc528b3a1e2e29996314953c62d4313529ac095328210f4f49a8672be9484654914e5057f1492a650c4bcb145416b2be2cd8b266969292da20cb197f28654ca7aaa1554b49494f49c2140bc9a6c5ae25b470d493262f2a19414b42157f10654c9396321e53d4712948457ca385944890a2d41d4a394a4b44b44c96219f4b5351829b8832c68689392f1294d4a18994c4166214b494121a57cae95116d4cd710b8a5a5694f2a658caa8832424c494ae62624a53f16908528620d710ee2aa3d98d1430b9162524264b30f69696b51c50c870a0a5a4092f27e4f42c52104ca825680eea8a8e50c555692fa60c9093f25e29259ca892111e2c4be93757ca507527aa783f8d3193434c1a4e0b31494d49110a5945292f4641511664c9732beaaa6226e53cb594743c49c699353064fca1a528f859d7124e51c9696113f50cc797321e224b487714d2943f90d1624c51d))
(br 151
(k 6 19 0xd318619c4891728e5fc30c43c2317a1ec30c6303b25c398d323e51c16e61a2a48d370c314c4988f8fe1ac41927)
(br 161
(k 6 27 0x2f4344bf89babe3a89a93223ea096d14720c17cad0de53c8a91925211f2e43e8cd15ab888f0ad4fca69610d12424893123a19a6194e3044b963)
(br 91
(k 7 28 0x23c32a6e2ca26250929246878a48ce22eb39712824fcc296111229256823c6094116a1843497331e8e90a08529266c9f8d3242a797722a4d45e94116a4ccb58a6a3a59cb9a7a54c23a534b998b0ce544ae94916a4d44c8bd29e4f487a6eab81ad1d49c30d6314f51c0ea474c389509e1bc1dccd1822f4b9a6e86834d1d26a484988b50ce3344586f11230cb09470cd2622945993f2824a490a9e1fc4794e034a921dd0f46434d2d)
(br 140
(k 6 27 0x534b298f3025bca89672e63048f8b50d61fc3b8cd14e20c47d3f2be4c49192919758ca993325a03aa6e8788730e584b794d16a48c969332a625d35)
(br 135
(k 6 25 0x4dd5729a574af89d2924a44c9730ae1325697713745c2cca929e25c3b85994a29e5e8568c12c430d210b32d44dc4c4c32e42cccd)
(k 8 28 0xa3937162584a498f1865342cc19c29242842a3e53a6e544282689732c2968598ba2aa51a1a48c10a8fa420a30d351cb9a3e5242e94d2c2485350670fe8a8a39351865bca69231574b4831371c49484a92926a2f4389532de988b985e8832e62a458a3e34c488f60d318616526a2844aaaa48ca6922204468a922a194a7162242a78a791f4c4948a323c2aa8f97126e9f847ca982c51f1311625855f29e23e949475542453f1471eca749c175554bd0854b48a848a6a5849493f0b123c4b53729a9e82aa5ea3e5bc3f8c327e23e4dc4c85316a1943b8d349c30c8f0ce43811e19d312be53ac62a227a23d3f2ae4b4c796f2525cd1d11f2822f4518950f22a4b195324649c33e5396524ea493327e2d46194d22a474675310a7099334528a117a28c2e296a3e4545a8c300fa3e3b853b0e25411e5385e9b88b8b114a2654f166568c1)))))))
(br 151
(br 95
(k 8 26 0xd623c4554528e252aa9430ad0ad1065295b0a51a42b5191222e2948464750d61dc9f0c12ec61d410b750c2644889f1062ecb924e51d2d05c95914a968b2a662ec3493f28e5549394121e5156712953c10a5652d16a2a44b5190ee5d4b08b929a244569154f44646185d93e20ca394519943c13e9490f4f44a543524464244294264954645c5151374a46455508e2324f830c5b2c21a53d1455042dcb924e51d2d2c413e26c2e49912e31c548b514a2ec60a324f4cd94721e555350a54844a4698754c414351c2b29b9353265dca191e3452d12d14a5d8a2a621bc3b823c63976214698b528a948a393e0d351c8314759c5052147c15a9894f23e5242385713115a524670ee4dc1fcb709928630c9994f17944c2b81ed131fc5b94925c9e85b8ea16249d2921e484bd)
(br 99
(k 8 28 0x948428bd2b4aca6e31649c9f95d56c3f89314a284a69352920b945c9496728215c3f88b8d666c699334b448c45c9b4c450d632420cd2644b4a48772b494a3215a34c5649493127a2d4750fe8f8c585089750c3e91716a252499332c65d83b91551c4648f98209347c9186f26630c9f0bb05d8eec29431294f432827c4c8ea4d84da62176b08aa8a5102634bf9612e22145c85728a1845d8b52822a44683597a4f44495a16a23c4b4ad1124884c8ad2628f8449820eea384c92d17a1843e9290bd2d42649304295a33a2a22a4b445ca546513)
(br 91
(k 8 25 0x4b40e65693d1621fcc31464cc34d192c619c6689693326c30d0f1820a326c9997a1a6554554c327e58c998d611e17a5685b0d6a1896843d494dc8c8a4a9e286998b522e2f4bb0989492aa59c939870fe25c2d85f08e1dd4f27c48d47012cc32b64fc5a89f1762f4518772c659db329e4cc9a99324e1aca397122e48d5703aa522641d49e85d95a968a916a12e5e88d14f1fc2d42981a47534c950bd1328a85a91211e1d4b905915a13caa88926249c3587f1322e4770989763383a93615a2e4449452824c41bcbb33423cc11291322f48516512e1fcaba8e19a12e5da3225a264428b5136284a79332324c44b86b27d13)
(k 7 30 0x87887a624f452d1910a5148a94131e9b91e619472ae4b42ec770a492ead96332648c9987f12929e295131a647c0d14b51f05c93528a8f8b51122a46988f1863049914a15a5888f8b14f4909150b10a34b51914522634c619632669494d12e4f858d0f19a53c5191326c4c44a461a6e44cbd15b22693943))))
(br 96
(br 176
(k 7 28 0xc343d3727e2eca995d0ab91e2ed172824f49994715a20c4d94921a4988993e48c938b71310ba57cbe94f29a54cb895d14d4349f85651d13a574b890d1722243491a4f4a494217627c9e88315a57c938c74b415a9689523a5f89381ac3f96e2844988315a1864fa3a2665f8a389f2642652d2924285f84f8bf4b4638ad21e4c4650ad2be2c45d83f96653cbd)
(br 171
(br 161
(k 5 13 0x11318e28a9491e11e5695f17a28e278b313228c4194f)
(br 99
(k 7 30 0x2f4285710b496a4d879474c49791295646147d22e23aa695d09b5145c84795211e4689b89e2524f48f95911a594bc8b9096a09491414342a45aa6a264af88f91327c4752d1475cc434650b522e2e445c87292234618612b423c8b89b58c2246f)
(k 8 29 0x4d424c0ea5cc6886f326174b68939322929a8d327c5da3e2dcb1a5226c5cc5ba6e14f10f0d121d1f2a6252938b71864f87d11f0c329e8788531a614ba88fa8a5fc3e91e26e4c96328e3482cd290938834a4b893e11e6194d2c415d23cbc94b28a1f4519534a4a688796229e4d97f2ce49cb18ad28e2152313523408a8f93d2fa24cc688d06f2eca39352c62b44d9375044dd3312310623c2d4930c21063794514634c2b25aca59472d25151f2cc4294d18615a9b827d3d2dc23e4fa4e15b43c9b0d11f42528f9595044f44da664351d17a0d1474a297115a58ca393329a2ec4781fa6e26c498bd2ba24e4cd0d44c47c689672e25cc4191d2c62b44d8b9a6e9685b94f2922b44988323e1bd17)))
(k 8 23 0x68a522521522351d132509411374640d32853745c2850d0b15242645b09b2f42f49fa2626e96826e2645a9495b48ba1e6646994117a54c8693325a51c899260a151c4b53f0ad2f4b29490478a29422f496a3a51c4ca6e26eaf889a4e63843c932465c48b92d4d426c8b90613f4b447496a6e10aa390f27a4c42a8b52924d4bf056a5a2664b458a3a2923f8b310d26a25a2a4a594516218e47a3a1a45989947c10e8e9422320c75951d58c474589310d25349488513241822496a3a2845695f26c474c31460754a44752d09ea7e5094928a5b8474ad0ea4a4b48990fe30c518b31065e84dd331a221c5688fa821332746911a28c23ca107530c5e97653d43)))
(br 91
(br 166
(br 94
(k 8 39 0x15a2a44d8a54fcc889b8b252ca89270e628d1d2c22845995b2e627eb396313d51c4fd1309ba3a91853a8a11d4dca3a862e4a493508b11d2e29f95d28217c3f9632ae28c4b94714296827a5fa7e9084d87f23a9880b52fd1d2624d4519471669bade0309724a4338a51529f98e13626e899572de1dcb393129625cad9731668b8909292b6574a287f2ae5c4b19170ad4fd4f131172164509632462a48b8b343c05a9023ba6e21ca193f0fe08d53ca72ec1e452429cb92e23a9450ce5042351d16a8685f81ad312b499)
(br 150
(k 6 22 0x4711d1740bb2b2bc94a584b883c9191725689d29211916c4e89b0fe5885da6a0a54dd2928203a95aaa9322ba59ca1ac69f844c4ea7e4f8aa8d326e29ca11671714dca89732b64a4a492755c1d447a62262a3877)
(k 8 29 0x8b8aa8ab9292b28e84596a5444a569132575370b7aaea285644caae868a7b220795e56105f9590f243c8551c55c1575c4792b22fc5a83d082704a79614dc4ca7e11d13eab90d5041dc5689d1763882d462d654a53d09490f2ea4083c87f295491620d31665841acbf0b25ccb7a3a27c3f94921e548b8845a9231c69959162504a89452ae5c8cc93f30e58c525292e653d4313d48456d311372620ea8689b0ab8ea4c469aaa1325693d1314844a4638fe15a31c3f94749c2cc94a7e21a30c6393e1611371e4ad93d262699510a891e1369f83595259ca18b88c2638b7a4e2ec4fa3a0bb28a2b4b08a3246484989868785d90f15a5549f89f24e1ac4388513226c1dcc72d427e2994f1a658c4a55b2ce2cc91899a865c49090d524a11571764dc87a6a0ba83aa969b93d214668c72c65749193f2622ec9a92116254519)))
(br 163
(k 5 20 0xbf2f44c52d29210e5993d09944cab8a1246a199509697e4fd712421dc4f89aa4e53c8b90f)
(br 152
(k 5 17 0x4dc4c82a51d2d2514ae9331322ce4fc8694526a54d3716628c918972825e82ea9215ac194f)
(br 171
(k 8 31 0x1556ccb49592ba54c69a6e5d427a94a7e1663386193e2d44f44a55526cb396109992d4dd5112d10f554a98b32ea584b395b13ea4894a8a13f2ed4313750411e30d2927a60cc996728666ca09334d450d6315a48c26c30c26650d5528a5d49a89b224ac96104da7e28cb995319a2952908f13c4a54116a25a5e8a992943c664ac9692526ac5aade2a53713e26649c4396b11e59a3a12d4dc5d95324659ca19271335bc5e89f4548b83797f0c267c63cd31624f4a896313a48c4b826c96a3a2e4a99232ba5144c96117123aac951056a5aa083aa7a13d3f13f2665041b8b52ec2a44c97a2d62e51515153c938b897312e53c9992927d1312d0d313d17a2d4c492d2aa50c23cad0de26c588a11129f961474a789b8ee0aaa529b94f26aa49152c649c5fc9f29c29245d5522a504bf89992722e8e8670a7a6e31c4a881151284a189f2ec27d2d0bb2f50d)
(k 8 24 0x1872b49495926a2ca8e94b35e0bd474d3b3e17e30c518be33444cb28b29212b41c4604c38bd0e22b4588aaaf29b9512265645c5194753f15915154c1d50d2e257466b1a23a27a4dc8c95a52c11cb50de25a4789728230c3d85b31c27a8e88ea263f84a4618b30fe4f43aa7e54c5656713a29cb08992ba27a9692121a50821c478a14dcbb12d33e2fd73096a6e64ccf95d2fe4544cd5517a434909350fea484756b2b24d429d331324a4ae9192922ed63056a2a1654dd1d1461769189f9666dcb19215bc2b54f)))))
(br 135
(k 5 13 0x2ec4982ed191424849195b23c5f8b9052986a489909327a5e957)
(br 75
(k 7 29 0x12744c17e1fab65cc909430a711e25a49c5394722a0628e97114d504bf22e1cc51a6e4f44b4afab213750ca91431462a49894528256c9e9210bf51c93a922d44485e8ee099534a39271464f45a87b284ad0909172f4a493313254486935252a78930a11164f8a6aae13c3787f)
(br 81
(k 7 23 0x29e4b42f44290d19a4a48e8b2a3210a6889683a8cd5d5351472642e41d4bb2440fa5e92a2a24740796a23a5c54547c22cd31865385eac217621429c9d1621bc5c87f19a24e52c9b86f10a335750bb14210e688a51722645e9470b54dca4ad627a4a4868bb26e54c8aaae34cb09660872ec474752522c4428b923c49877)
(br 138
(k 5 20 0x5040bf97a2e4bf2965156516a48c47a6e1528e88d0bd4f4448b12ae464c1959)
(br 171
(k 6 26 0x13f17f18e234aa93d14a2c45995d17a8f91313f4cc504a69a727a9b896863a6e3c84797232a2e49908f63c5c55f11f5bc3b89f29245ca7927)
(br 73
(k 4 7 0x11e26e8c8991222a4ad8b5)
(br 161
(k 8 28 0xb8899a6e8c8893062d43388eafe23a9e896abe264a08bd17f0a75c427e458d12f42f45f8b92be564589762342f4a50b8b5e10ca292d6145c4990538652a29e861176334c28b926e5a88e8bf50414a51519574a4a3e0ce21c9e8832ee2d5130b88b92b25251f51c13a5f99113f1164484589d21c224cd0be174918d12669088e8bd11d4b4c309b9132f53105eafe51d6f13706147cb308e81ba6e484bf11a21c8f1362844dca29612a24f42f5231655644389b9422e4af82252151c48c5fa2626e4f5412ba52429c99959282524909474c444c8f8a0a7a2ec4383a91e2048ea5a0855344fd1d46413d2a68e88508e408bb14e1843d87517257c4d9492d44641849ea3a10a4694117a51cc31311650c28c932638b89650bf504618b313623c1768f97a534b39331424c54f)
(k 8 28 0xa393f59c4b48e86aca713f594b9a2e54c31c7b05ea7ebf9591195245a9410854f429c5ea62336a888cade48d3708f20c4b4770a727ca78ad959106524a795513626e27d3149c22e538a527e9088c81765648f31d2d28e4c45e95f29e898b30aaa422d628a29d1932651c9087b4b4245312665042829691917a898b505d17a51ca09550bd4c45489d16a27ca79320a95942e9912b227c8994116a1374b51947425a475372f2485732fc23a3a9451131ac4f863a424f4474a929213ead87b16653ca1))))))))))))
(br 135
(br 138
(br 143
(k 1 0 0x0)
(br 86
(k 6 22 0x2bc30cb71525f8b90c22ec599231ae57c4d88d06ba3a8b845d2f2c42bd2b0c322e5e94909898b10a57c4d9132ce2346b8bb27aaca3234445925)
(k 8 35 0x274b704f4b71d4850fe1e42bcb11222345988f2ea2ec09aaae5788112221c5195323a5e4a39294dc2490d2622d4598832566184bcb116c11e2dc44962b086b92f0fa1a45f89b09b274674950bf214b08b30f22444797511a3b85795216e23cb91350c32fc5c96725644c5a89f34426e6183184b98665c2fd2b13e26d2f0c34d44a4d108558454caf16359c564419611621cd5b13151cc18589612cc2bc7f0bf15155c4bd4716663cc097517258434a261a2519232d64c9730d712930c91a9207f1460ee25d130bf4dc9e8850ea2dc2ba5e0fe1d44c8bf26c5d8b32f426e256618bb4bd1711611e28c1764e96e13a6185da325146885f8a29a26045d8fe15e5942bcbb2a428a4c93616e146a592b1064dc4788b12e1f45d9190af2a4a29ae9282bcc3047a5e5d88b0fe21c4b83a93e5cc2c55b2b211e8e828d252a45a8850772f42f5131362cc93)))
(br 143
(br 141
(k 8 24 0xb3021c3d9472945a8419329a8851022c489821c66d13356548b30ce1dc2ccd70ea1471123daa214a4183f962948ad0b30fe8c97e24c2fc494af2320b144c498b30aa1523458907b5b42bd5f0ee16a23849a32948598c4a26389822ae53caf858a762ca5a89114a51ca304c83791e28c578934d42396d15263caf9720b513266cb29474d4cd0cd0608d12bc1a4b31621468ca6abb85189a9665746694f2fa3448d113089a8e5f977166234868a30714ecbd)
(br 146
(br 154
(k 7 27 0x5c88f048ca49825c88b28e1f4938a304c9824492127c948919272a41463d9273465949b93f23a2a4469ae146528c189f2fc0ee518bf21c23c4489d14c27c6099a2ca1060e251a4649cb507f18c26e6892910621c0ceb987f26e5f8cd1cc0772748f0661fc55ca31722d428ca908614c418bf28e4dc6b8af14a18cbb0c29770e6474dd8cd06613a438b51522944c86088662c4185324e35d5724251c9b8bf5ec08930421cbb23ca38831ae498b3)
(k 8 31 0x2e60c12a5711af15730e1c4aa86f34e575b30519521fda30ee63c544d70a351c42a521510773052965c28cbb94734e318568b393f30a574a795b0810ba5ac529295c43d8b954442a261ae51d9314b17244ca3b060ea1654a4c10d7174348a50c6214568cd16a2e4c1a460c11a22e23aa522949e8bf2ae2b45cb2a07f23c4585d827cc1087344a38d210e44860a4615ca90304872a43c94f0ca1fc3a87b1421dc459470ae214689022a21dc27c6914423c9d0a92b42ecb509318c5c8cd09b9522d44f93d32a1dca397e0932ae478b9176334a385c90a5284987f35d7b034427cbf2a428c5488f126624578fe2d5292ee2e4669320870770af13e8988316628ccb893304318850bb2b4c1a3a274ca8cd1722648d0b508727d27))
(k 8 29 0xbdaaa49cb59852ce29ea497111a43409f1d4549712ec518af1124dc4397b09943428c5796a1a2af846aee51c13a3a9912ca26454b0609927d6b09d2cc4a4598a92c41c4bd8d12fd3515f26a234a3a7a27a4c51317a11256c6c5132964c45e959162654b59692da11293a3a2564984d4a305ac7f2524d44997a1d49510a4644f8a116a1ac4184c99a0672bc9b9572761ac668b51625985c8cd2241724c9232524744288b35c1e4bb11d0d12ec498b119a4786b8b50d112926417d1d17a2d49d8b128c4786b0478b64188e9472cc35c2764f9a25d88e9a344c4a57904d4948992be688b51621fc6bb469198213b49c9a95109944c8e949176344398b32fd390344a8a3a5e49389530a5245ad5928a51c3448d2622c45e95f1325553929e5742ed23242274ad)))
(br 93
(br 96
(br 94
(k 4 11 0x45c5b8ad15228c2f92f2d634461883)
(br 73
(k 7 22 0x8c85345cb322624a11aa892921a5b44a51927a0e2474612b233e4c53508122e3e8951352c4b993b35c45c4c56509e5b49a8952e64ecab8ae2960fc9d8a3256438949172e65ac45d5b2764bc2ca6baa6254589134dc4a4579770e22529e91d2ce4bc8b87f30ca382b8472624f48c8a32f2226478b12be1444a93b2d61bc9f)
(k 8 31 0x9f1a213e13b24a51c4aa6a3443e91a4a44a4a314f5b48c84ea921442e87f15a3b83188728e26a4f9592b625e10e495572b6584a91a41d407b53c6893a5d4a2965152434a3a4618c898b31462b43f11929a2b4af8a92764082260ee599a22a2b486f0fa28d570c64a48c87f1528e8544775e415294a2e08929a4744a9ae2a41848f2265b89d9171462688b89d8d22b45b89f0864dc298a35ac27c5b9862a22a44941b43189d1d4a283f88a20c5992b07535d291712342348ea9a11a688468fa16e8b84f8b7434b685647557c1f48b8831744a4952844d423c41a760d28b91321a28c4a96223a24a9a8978c61429d84790e56423c495130c62cd2908734423451050a9e2e8474b727a15c4385f28e6185488d2b42261dc2f971232928618b33443787f16e4f83a92a24618c4a9132ae5884a4c3262b58ad92b16e1ec4488f0ea2c4948c345caf)))
(br 91
(br 139
(k 3 3 0x24614c4c4d7)
(br 94
(k 5 21 0x4a84e5512524842586129a1e4398870ca295131522343f93f15e28c4b8ad)
(br 107
(k 7 21 0x2c8790750f22c4449421575ccc29194a42b69293d1340792852953c4a4252928f218c588d207f14d3f1510928f61248c85d1521a49f86b10e9485a9122b44789508f2c5490544891dd3504941bc3b53d2316c226478ad125274ad8430c62544495e0519534749491927e5a96b11a23d3b)
(k 8 24 0x16b4a45098626291830d2903d2844a45310e51466a4a23448c274919862a4ac86f4f48f14624aa989494a1254a51d28e14723a2a431a4a60d5b14d2d44a40ea4946f32e114a12ba24a549470204532525088728e13e3ba3a33413a2994a0a9a523b96a0b528452ab22c5130a8a3a2c4ac93d2b6464a494f16a5681144a4b515208a274a12244748d2c256428894a9a57c4a4b10c394754c5895d2b2594ad12503c8ee25d1d4dc2ae919830a64786318652455d351ac46422424a9ea524651316264c9193503a9552324a51329664cc7a9a28c289492d630c3195f4bc16a9b89498646455d2f2729d89b9290c65ac9f9611624e495))))
(br 163
(k 6 23 0x5188d126574a48b1242046a4a569522f49d87d16a30ca79172be434254a68ab91325e1a48d13a4b9232521fc9a89f)
(br 139
(k 6 17 0x59825254868a625142792f0ea55d250498b32349285892525e4ad1927e29a5e89d2b49bab61269a87b18629e91939)
(br 86
(k 6 16 0x13712f49456c3448d1524dc978494a9534345192da25e1e4579394ec2ca6b93916a24a8c84315e4ec931868e84e52523a1e4b68952925649094f2765295f0b32f4464b1)
(k 8 30 0x8c8d1005d4a4a92b64994f13e48ca482cc3c86d09a5487f1a48f129344318cd0ea2944b8948af1dc5a8948812844d454863235250a34e4b6897abe1ae56c43050a2648c599792b24649a88d0a12e4b593904f942a793b12a16a12eab9812e614a2ae2d4978812ca234931523121ae8e88d2ee508b94944a492a9216a5753b10e008a2e94a9293923a1d44a8ee2565a88d11e2a49f06ba4a18c2587d2b617c4bc8329e2cc9b8950de2345c8a110ca30a308f284d11251254749d88716c44c9b92f2b24a49c85108d2844a96b29e2cc9d95e0fa5889a97730661cab9672d654c9191d0d62d45287f13e4ac4b986a884949485454b2420ea91849a5222466c4f55729225c3e96f1a4289651229a91e1130fa3494f29a5544a8d12a42d5591292044a53b06b8ee5296d2be2c43193a077544bd0498d25744691d1a22cc23a92a2628421d3712930c285391624ed3f))))))
(br 88
(br 148
(k 8 26 0x26e1944d8d722e22449a5e2842a84b8fe2263384dabe27c1ae4c99a2a24bc9d94f22e27d2714d4d41548991e31e62d190bf2cc28d4912b26e6185251927617e5e8af14623261845a3a8d8478a113e2cc4d8c32be49c30c669469e8264d718652411e618a31372bcb9851a6a515892462cc54c50a9a22c35d1b0509574dc9d91b2aa5154f0a116a9e89e826ca32bd390af1328996e27a13a55c690b311620cc32565ac518ab92626aa2861a5e09324628d4912a264459362ae93897a322322fc45a3a2324f495a9a1263f8918932564f9130930ce44c44c31a6e26e5483296e08955d3d14d1fc5248b17325661889a8e1ae23d1709ea9a8c89e8b52324ac8ba365781a4892765e49a9274e415726c7d2f4c1)
(k 8 30 0x51cb726e20c46827a329d8bd14224c5185f89111e55c8e96615e6b846d4d12255cad8d71524e4990b526c2d48c8a92e261cca88f0fa485130c332a9589d9492724852309daa256c5489b2aa2b48993f2324ad5d13701868c9970fe51c548f65793b11d13cabaa21a4aa8a128a2f4a49214bc23a9b9271372cc6b92b2466c448c9591d126c388e92714626c4992322c9795d2424653513702da3257c5495517a4d4c989ca429d96524e55ca695315126a9191311956d4f03498611930c30ca4ac62e4aaaea1265989d0c15e4465830b557c4645b092232308ac97955c1668c8b52922a49a88c98235d4d0a958424cad0a69865086097a276908aa82265ba3abca721ae2f4950a2a321869a88a11923a6185b9ae0c3464c108328c6f0c334658ccd95f30654c909472aa44c939570fea786b94f48c2ca8c94912f4e42495715a5655d4f411b2cc9395b434908891721ec5e8ad15e30517))
(br 68
(br 134
(k 1 0 0x0)
(br 70
(k 1 1 0x125)
(br 148
(br 146
(k 8 31 0xb496e4e86b302474a2919025af6668932a256c334d123c2bcb51571f430c5f2f20fe5084793e1862184993628c2e94715711e51ca487f24654c3888b12e464498af2a227c958ee13e4184f87310622c4385b0d218caa91915e2143889313689836818953116214578a313a27cb70bd936a48cd0a10d64c8508fe1c46882bd814d42bd2b04f9492aa3aaa223a22851899464265451af2044d47d304548318a50f63444c8c10852d4a2852aa2474c08428fa14a8c88caf227a548238a90c323cbc95e20cbf)
(br 141
(k 7 26 0x2dc528a49572ca4f46099a1fcb585b33a2bc8b8d106b2fc618524d723c1ae9e95153c4645faf216e428a113512b35c5f87f2beaa89328e0d235cc79810853343e8b6982182af8d123224d130214a52fc689520d14f43e89315551cbc91714630d1d)
(k 8 27 0x4dc304c48609328995b0d122e9586091e1cc4186893e16e4e86b9462a61cc4187d33a5e44f88f1a25451d12e1131369b92b13e4f4cd0b728a3445193522e25c50a4e26e0d69a98613d54caea8e102548b88b726e4ac9f9532ba4d4398c32fc1528999127e45cce94a1821824281e4b7284304d104927c4b8428d728c284c315726a958a28d112e45cae8a51232a653c4d9ae2b651860a564f45f8c314f57c9a95e14216e42879335391392f256c5096b22626c5a8a924c0d630c4dcaf2b62744985b9461864c8d113e25c30cbf1064ac3e8529520e29caae9d89b83a85aa6a608a32da20418660a8a2a4ae8a55248c81842987328e2bca98a30ee2aa5a86197e16a6b96e1f45484d9a226445d2b11d1fc3044dcc32d6a882d51d11d54ca894946433a30c13cb74ec9c93d19aae89ea4e17e4ad451572ba5944f88f0aaaae594a29321829e89e9a22ba9589344d2f)))
(k 1 0 0x0))))
(br 95
(k 8 25 0x2f615211e358ab9865792b0c613ea486188e1326093d0992a6938a38c15b449c6709795e3f834936182574b58b18b328e44c56d533069287109f26444d2f1865ba520479729280d261a4a2ae4c9592da294a69a70a7a4aa9a5213d12955c6b937494b689929a5b961055d314a51b1220f24f4609592da29e4c947122585652562a697a6a0978e22a41ac6515356c1f4c12da949b513d20430d6b0b71825945713749c4bca50c626a959752c2534a3a7625e2dd2102944dd5512a53cacaae52cd782a69295955d493062aea387f09b0c69e8525651944952b4a4908548872bc4f53b2145690d)
(br 173
(k 8 28 0x1170abaf645c8c94925654c66a4a22e2e89c90a51c3a8478690fa22e2e8752324f4af1160ae5a85452516a4f9822565189700e5992da08135c59aae0d24b89f09923c4598512a5b95116a19a9d85b94229a388349524ac55c4f8b70c64bc4185aa26132518349424ecc10b3182688495650ca2143a8b514625c9304da9a5793a07710a2f65988f132545252761f44589716a644388a12564644f8a915e10a334d128a4749c94a2a63042393d2fe1dc5197a9488d)
(br 107
(k 8 34 0x1021664d8928fe1f49a85787a4e4c1142182348078950ba548570e21945ac7b16523c4f48b12e574028475594c49691525242893b08a66d3109193512a1dc389752d2585cf2a634894b525b44a5590e65bcb701ecb70ae144a9a5251894926182468255292ba11e4c99a2144b8468949261f45a8a3132598ad02dca9a6a28c56a4a5ccaa95916a5744297204c5251dc10e154772d45bc4da5e3341ec5b0fa9488d09b1a44b89312a2529d8949522b4429020ea4d52121a4e8928a91428e8102518650f22cc4187d1264e88f0e244c4b8af1524ac8e9191424e4a5)
(br 89
(k 7 24 0x4ec9091a276a38a913b344aa895142214578b529215709f28e9298213a8d838a6a21c0729286506955c26c61a9a1c4b70691823e84fa3a15f274af07f2ba4a84094215e54827cc12d415e4e91b264204a30389326885b93749c4d53909c94730447917174264a788f1a249c2dc672564e41ac9f23244c4394a0e21869c91b2f529)
(br 163
(k 5 16 0xb70bd13a15e4f45b982234c093944c518c30b7294b2849a6a47486967)
(br 178
(k 7 38 0x11a5641a403592f10a5b84b3043994d1264e8971025148e82846926c8f0861142e81a45089b12e4e8ea49c08f2dcc1334528a305b93a1a4528a11dc274a788b14a214408a91865a82a4c14644a8d113e13a23c9394527222ca89191528981324987514a464508d14dca783596e2d43b95e02b91e2bc9d14a2548c85f0d62a44f8d114613c439271363f86090609b44cbd4a486967)
(k 8 33 0xc30c11770a4a52564a683b0a65445095730c3996316f1250694a466c93129304c34dc53ca31a22e653d671522b48f08d27c3048121a4e8518be20c0b9304289892da57c938791421a49d152234688c30c346c56a5609d14d2dca792328a4349c8ad172aba2616a2ae5b9322922322544f89703596e0428d6618e20e2498951524ea521734a47f1131743b8b911a578a78479a22dc899270ee3344a9191062845494a02dd2f06915e4983e95310e4c88313e60a522e42bc8d09d1d44a4d10aa99a528948fe4d82a4af08b92f13755d7b0ca5b49b27628c8d9510fe2944b8c347426c3e88527211c9e85923628c3b8a118620cbd))))))))))))
(br 139
(br 96
(k 7 22 0x4d48986b95b156284225132725d8831451024785b8be1bc4ac40a322741ae4656f26e1aecb95b0b36bc65c7b2822f48992b2ae998a691d282276464b12ae46c49afe09d94935c9d49c2dc8718e34c23c1fcd726c2dc4d94d01c97f4cc9a9372561ecb58b523655c9315744c438c711e2842585b8b129a46c9d17aaf85545a88b11eaf82c5454d44d51d11d5ac226578b310655965142112928d31022751f)
(br 141
(k 8 22 0x2ae256284b293711a618b712b1dc334b116a09729cbd06696e3788308f5cc5585b84c8b75cc2452b106598599a532e4ec9b97b2da18c3d8712c62343b89d25620d4f029a3fa9e344ab98329d271672561324683f9722d46885d166214558630e22dcaf0504b7023c5cade0fc5893a4ad6d4cc1fd4f25a63c48caf15616253cb535c4ac274b31025ecb68ab24e0fe538a0aee282469651062c4378b70811722c4d70a09a24784688f14e14e5b8bd34616e5992b30d1512b0b74cc2669589315e2c4918fe20c3795729e1ecd3)
(k 8 28 0x13519a1fc2c4bd18e34447c7504587f47d591355f42bc710731624488cb1a27693858d3330c4d92509b5e49904d54717f5b49b92b2264ec2f45387f4cc238550891c455c9b4e469a8210a8e88f94b59425c5d45794e4942c4d709931c4d8d3232524b2a9a07f49d5b1272745d84ed7330a51caf8af22615ead84ccb10752eca1059a8ea78a48bb4644d8618bb1a6448c290a1712b2504ada92538a784e533614398d315e5cc4d9132f42545d89da6621429cbd1321765085d912b084eca497316649d5b494272538752e25648c89b17a5844e9334b40528b92625a44d8a1275331a6a693517a51458869a3a2d2a78af1124b44c49293325a5daca11e0998f22255b2ecaf8b31a651d572dc23e538771862ccbf8a116a20408f98e9a8b317a1125784a9629c94d0ee26c538c32ca4c88d232274ad8bb24c494bf96f1a64d49591f2ea5acaf9591622f515)))
(br 145
(br 143
(k 8 28 0x1995046b91a5d45a9a92ba0bb2566a4c68d70e251c5aaaea89821d4a48a509aaae2bcc697f27659cba97b25a624a2866a8e524a58294668fe3444783fa6a09d23cbb0990772e4d7046932608bb8c169c6347154431d5d18934d250928c10c6214348991a6a090211e146698d72c43044892b18e2e4bd0a319a304a086310a31cb689547424a145544538d71226145a88514a4496f132194a797f1a252541151474ae9652da57cba8bd5e44ac5951d46429c438b51761c559)
(br 107
(k 8 26 0x468a325a46caf07e16c3492711b0993065145287d17626c5195e236668711575844f95f051d9f2dd4d18e13e4b41412354526a5742a91d2bc1f982a882dc3789f24e5348c89b2c42d89d0af46cb50af15116e9694e2ae2dc7705797615e5343ba9e23c2dc9927626d250cd16a4ac9290a0b9162294488cd2921d4b988953c3187f2fe04c94126a1325fca79720eaa493aab84ea8e2ac3f84e89a96153d2d1490e22545599a13a5a96e1624d8c70b724a5d85c8a52149b855c991622248e8c71564ed2713b0855855f05b90a474a09af26a57c4494e0855b49a8771568d834a3299827caf92d2dc448750f228c4887f0b72c25785baea63c5d85ca4a31d15)
(k 7 27 0x9b8938cd53c224a114f63c968d12ce5844cd1d18e55c57828663932455251511bca705b8bd26e5354744c6086693a26a53c2bd4727c5449b03f8c751c3789f13644c830a723c0a7a364749994e9392205448f1422f44a96e4844951515150c2545f17944c53ca095d24250d5908929e2944a92511e538b90b746424a3b9469b9611061fc4f97629eb192b)))
(br 142
(br 143
(k 8 24 0x688810fa22c4e4b515e18e2ec284a714649c38852966156668b549428c590bf1a41a2b988146431c698810e224a5989112a0bf4e4959712825cc4096d2d48c8932143425e4b38914e4bd02f54729c4f85d256204b10890899762cc248a308928422caf1ae5948d07f21421c9509a9a21f4458a29250871a222c9f0da31c6b8852344a84684222868a320af1ae2e8792322769989f2ca3444ed2524c5a8344ad9122d4599330fa2145087f296554b292712710e634b5ad21e4698d228a4948c9020b30b64dd3b2c426a5d4478d14e45189c93e4945a8810d22a25f9892aa2889c97a608a19730ee3444f8578922d4204bb25635d59)
(k 7 28 0x2d4618a111a9d8cd2dcad8892b24dc4da4e2f44192b069935142234bfa3616e16e449392a246c2fcbd49cac9190b72c4a70b135c2c4af0e212b1ae589462722f4c113723c56cac9430bd2c49291927223c6097315e3f89398e2a2898609192ca4ec578a316246c93044a56594bc8a112e564a191911e2dc5e8a713e31cbb))
(br 137
(k 1 0 0x0)
(br 157
(br 93
(k 5 22 0x1390305411a24692529218c4cd1926e2fd1f14f58440860aae564b28bd0c15344b83188d50c638b7)
(br 143
(k 8 27 0x1165f8b30f228c668714e4544c730e34c5aca08b11026086397a13e2fc872ca139224939190a32ca9a9592ea0c634cb120c34c910359734e46387717e2cc28c911a657863cbc9371a24c89f10e1c4639651d414626a4ca7213eb5883102564b28751622fc9b91e18211a304b29494d40308ce479121d4a510213e52c639452642652749450c5454128a2c4a392124e95849489018e6994a9288d1464dd410a0a7250cc110e204850bd13e8a89c89ca6a28c27246982272239491391542d69aa3230693858ab2282428812ca1d4d716518250ca097512523c295792b22c44cc992742cc1544c97e28c4e84288f11c3884ccbf29e698274bf15c50c4791a17ea384c90e28434d7d16a2ca6683a9a224c4d446982272115544d717ea08234932f51b)
(k 8 31 0xde2c42f459ca19591865fcad8870ee27c3893229a0b514551c9093906b4d4a697e35cad9622f45085f8ee5b85f9062868d84d42d962284a191229a428d149c2c54f1712c64d44f95929a50cada3215934665cb1830c5887913e93afe224b89350ae344ae9332e6504bf4542a2a791e14f0b12865f8d32fe464389732c621493a3650423cd718256caca6e12235c35c4695327255c6996251cc195e16635c2dcaf29e50ca3028e9997929a4e84f0be1bc4088d2425f4d493749c55c8f31e504419433124e45794f49416253ca0aa25349b85713a1c4429250c151d2b0b124c49cc7)))
(br 143
(br 141
(k 7 23 0xbd35a2d4cd9730bd08d29c670ee20c29c87292c5927166132b69650bd34c28c5e962146668c098233659c6083d89950cc09371620f6399190994cc598d32fc5c45888719a0e2c492518219a4c93911a47823d7127251c11e6887b29c4692b1621325e88308f33429d190af21c60aee106132598632324e4a48418f62d65182388d0e265c578ab0c64e5470b34ac264538714ccd7)
(k 8 21 0x1fccd08d07f1514e4bd1562c43b8830b3334a30a30873349f0668e21ec3f8af16268c264b311a6b86b8a72ec29c5456b31c53c688af0f227cb59511622ccbf02e4cd2ee2fc53cc71669c8bb23c0a457c3f34c1fc5143f4cc2a828d5514f2ae3422955b2d66d53916b2b6b898113952420c4984f93215e2ecb30a71565184c9ae09962cbba8e3022357b1a6a884689908f0aa4f87b16a11e3884798e5246ba669284684e48cb2669c9b8a2966234ba88f26421c7b1a6316234638bb2aa4b4c095928a4544e96550c334b11ac13e469a516a1569283449f1a41882d07d0fc0fe4e9321560ce4c94917611c8c8449a62d8558e22e69b86984ea4a5f85587716a11a3490e0fe21d4307f1561724698e0932ac34435932578515651624ccb59512f4c1))
(k 8 27 0x11528e534468711460bf1ae5a4a89a32de9b81ac3b8b51a635d371d4b996e22a479532668d96124a4e428e17e0ea3b94d25658d3326e4e45395f1466b9432b6ab8968fe2664f86184f9970bf5440f2cf96f29aa4a664acb595f1394b429c7b26e2568d857d5130e6545acd72b627cb78b5266534b10e21ae13295a2a30e1dc5a89c96e5349289f28c2342acb1305270a38d12a655c4e452c6ba921a6968c31572ccb706b9622346189f2ca494a30e2535270b10a49626049894d2a29388d304b993723223ca1a9e16246c5acad987544b38870a74dc999630e2061a56345272b24ccb1a2a304bd035d4113a2f46995f1a22fd1b0c32a62dd152b252c8c8a3a8656c4f895a72494af099aae4986b8af0bf29eab9760ab92d29c479652864dc9916e304c7))))))))))))
(br 133
(br 97
(br 131
(br 94
(br 95
(k 8 26 0x10a16519c6c8a746c5c4a49461225c8a493e2923c80e50d2644345354949c1a46c9275f45245c52d1722923a8c54d428c63458a920c64c92718a3654109f14129229a9fa1a1e4beaf214a5552f135135524a397129a8084b53527e3885550d2e22aa9a9471622365c9631321c49d92f5a42d55d01157118a294a6a5a504c895d26a1c43c85926e4bd4505aa925e45c93f1469e84c83a93e13e528790a61325889a95629c27caa946096248b69a210209252a9210642a5208e29c4f8850b25149f86b2b431e4889684912d5049996127a5142c92f51c9a89a8f25e4244b90aa87226a488d317229c4593214151cad2528a82583a8d927c314ab1492c4454be90213e3c8a090d0752e46294a1729a84fa521b25e427c6717224429ae22f23645396914a4a45cb22146245011430791acad07108b2b45183a93e0d23592709f0fc27d6b0912942c49711d21)
(br 79
(k 8 31 0x59c25c4884b9b210c554932b62e44c9672d2584a0851b662b45f5151295c4c788a9295ac55a5e15c28c3590e1264fc969b324e5acb38b94f44f4948962aa9a88b92f51c1462646c96b4b45cd2729e20c8b9334341a2c59bb14945460897a2e2849e9732ec0a32449e8831822b54905b264bc969176364b5896ae2574a3a0214f11c5145289688e5087706924431c0b0472ec4a55f02d98e1f5491490fa24c3b8ba08d19cd906c8751c4b902855f19c5c88b07c2ec28c471165581e4671b22ac2a88b1261a4508b925c4283c8a127a1ac9a9010851d4830830d628cad48424c9489910a304a7)
(br 151
(k 8 23 0x6985d95645cb5929126264588558a32d44a4438811761744c98f28e5081dc93294a7820ca117611c6c84b4bb18e2ac5a91711a4d4418991f428c750aa176628365210830bc56d2926e08e2ac3b2860a545c948a615d53c518be162245a30c61b2b38cca924f44845952905f364a487d4b45ac4987e2929a8ce4b84c843a425684b94912231e1466c9491a23385098e5042447116a2b44c8c12ca4f49aa022d612e9a8339491b21c460a025fc3597b27e2d65684b98e18a528a349c1264c8ab0e22b4b9)
(k 8 26 0x58a1a5f45598f2d649cb884d4bb4a421c770ba0ba9084b13b053a82908b526649c4a53517228a5285b0ae2ce9e88b13d352584939352ea244be93b1b222c6996716a3b89493216a2762848d85d2fa1ac939711a65893327a1421dc5aa520d6908a51169f893921252b7825c628d92762354f10e264850e22785d89131c2c45385d1b226460a020ba568b18698ee18c6088b28c1329f8bb2520ae9e87710a142b389e8712ce2145c896a8aaf886ade27a4d45c86b1064a4bf96f0ee21c4ca2a22a2ce9686b28c56845833941524b88a0af25bc9a8a693f4a428c8512629e6c8b90e22b5211210772ecc714326a29296a0222a03392ea796d1b22e4418b12de2b5211261acbf9654cc5f))))
(br 134
(br 88
(k 8 23 0x5394111256446833ae22dc478a302308712eb897f06711c4786c8378eaaa8a396a234528c50b8aaa5b817ea3ae234c5bb4a458488d906734c19c69afe11e408aa96e1225c8554a328e3185b93211646896a4e3044d09112e314528991461321b24888d23c2045a8a51343657d12d29c2ea5fc669b2224a086c8b8a5a458ea25a5249f93b10e1f822d2d146ac95558c1324184b89d23c3a8b72841164c849106134cc979172524d89630de674b08d909d0ba0724c92711a284538ce0ea5184c8b227e5546285f8ba4889a9823685385f11a11c5b89711e10e23c8324c544484a0a9e4d49688716e11e1564dc874fc6083f08718cbb)
(br 154
(k 7 26 0x2aa59c3729698332a5b4ad94d29e66c5196f28a5d41be96a36c485592214ac08349150814b4a792752417e9694550451d690b39464982e52d2ec183554d0a5a27c4995b0d14ec5c8df28653c4088d2ea5bcb48c528a5448aab22ce29c66a2e14620c43a3229e304d481d499232244cd0a3314264b509a22aa49990b55a428c931175641dc2fc991265bc608df29e5148b97223571)
(br 102
(k 6 27 0x58401ca7e2fca28832643884e9a20d640a5a13e5095129e50c0c74b49949c62ab22aa449690a54645457112d3642653317646cbe921)
(k 8 27 0x712445ca5a09ea2851c43a5a3283aae25a44b55116a30e8a95b264a78a6a864cc27d211332ec4494916712d28e2ca3444596713e5f8c730a24ca29551834549911a5a453496a4213f594b69612be2ec408c530a28e8a95529e50d59292a082fd5910e1c4609452922ec8d94d4dc4b45b8bb0ea37d170b2932454608c516a524a78bb2364dc90a32048aaa1042a8b930aac8aaad21bc5348116a53c5355118a2aa8a9452fa52490a4e34a46ca095927e1592fc448aca3224c458c70ee37c2caac8a70ea4f8aca922e41a451b129684cd415f44cd4d1554dc0ee6fc9f0a6939170a2912149655591722ac5cd7d149534d281a4911a2224bc96123653d5523290834413240afe214bf24e276aa9bf0911dc3b29091727c4988b20c5642485c9be5d8da88925a5094a14528c9092717229d75))))
(br 104
(br 148
(k 8 26 0x1215343e96d25a234ae989092264458334468bf29253850c85292b288b25e2585390224c4fc56c4b4a887aa6842b8a2423484fa3225a4fd9d29213eae8aab1218e334bf84186399519c9f4bc45c072aaa42c6829c1cc8f2a25755514c31c9904f93a20c2597f09a5f94a2aa1165288f2ac2fc27caa94a22c439571c40eaaa97617634a4589f0bb19d3513515526a668ae91ab88ac8428d22ac2a87d1714d42843e99a6084eca694927c458bf2ae292938c11325c49a91b26e1345394314214a3b946006a924b4a51325c4a793b2ba276468acaae25a6696509212660a0212f26515)
(br 154
(k 7 25 0x13314949c62d4d077564aa8a727e132a88cd1821324e9690a4a0244828d2d2665d4ae9692a21dca793f4ec2657108c8b6292124a68c1132574b893f1a46692f1d428c9307545c5c9470912328d8264a325e2e434a2a04993a28d19075454809552ec312464a54841f4909011511e45383c9721ac978a328651c8d)
(br 138
(k 5 17 0x87524ae8a71561a4a398511210e2aa5f9322748b927172654be921)
(br 42
(k 6 25 0x2ae0492ce4ed751565444bcad34a3352d0e62144b54330a232be8a10570ea2743886118e224558a719a2fca8aaa25a808aeb1222ca511a1e443971)
(br 70
(k 5 14 0x5044ecca8a7146284a891b08f0a527c3a97333a5a52134a55d4d1322bab2927)
(k 8 31 0x93aca17f20258cb495126653c9b93f0b2284a196b28e555651172141175343aaca8c8a8aba1c49911946c405751655249089981a54908f0ee274518613648c847ada286c79730692fc364b9112908a6aa21752da9094729e5349f93323629c2245c8ad45c5f88b2a2a095712f2029d85452f24e5356526e1b25244487310a24c4599b1462ac4c8a711723c4fcbf0bf6345553b0a693eb1897a6e50c4bc519632ba29ca188b504504aca4224228c2b69093e4bd470cd25e568a4aa217e31e4848f46c10a4f84ed4d3649b86113b54427c7d09f0fabc84795a0392764f8ee13e4859b08f50c4bc498cd31c485a10ad29d1911b0a6ace544ab8a32664dd192c22b41487111249c62c990721d959d4127680a5a528202292aa88b34a2846948306131c56897a8e13eb698f19f2beb984297e90880aa255c4653b12f594a510ebe812d5948526571))))))
(br 99
(br 102
(k 6 18 0x2852d15d5444a5452c250c488ad12d464c289489493e464358bb1225357124e232b3893a021592844fd292865a493a420ea9e8ab81649f1121f4a1a524848d13b25a13e5392f16e5bd35)
(br 144
(k 7 17 0xa11551f4a483790a2ac449010a21744894103aa92252968a48a4ac6a095d0ab22ea28979632322e45d93f5341729fab64d42c627cb5896abe5bcada9a51453a022aa202a4a4e28a2eaaaae62522acb994131e4645c95926aa194a2aa5cd7109f2322e4938850f24549e9712b449c8d)
(k 8 31 0x1e5554bc544ab95d28a1d4b18b511634d4912f1769f8ab14e1422d44291225eb88ac9820b54fc2d44bd453044fd5d10a4dc9d9272865553d4a45c84ed55264ba8910ba0a514ebf8aa8690751af13c498a4912194ac84988f6644dcad90234ca52e216e4c8ab4bc0ea2044593b09a2ec3b961112529220a527cb91554f44f4ac8b90ca608408c15042945552f1562ec3e971172ba9434b414e4f41c9c13322ecb286d4b44485298b172614aa899504a8897ae2574a195a1491ac2ac8159c24e9e8a092929a978c10c15c4ae8bba862822e83c9328085682245454909f614308d30338d6ae94a2444b8bb156978990853045c8bf9012d4a293d0ad5c51901a6968ab49ca298b1769796f27e50c8b9292ae4eccd93d1593042e5710ab13245cb54d44649e93309ea76978a128206b4f4528bb26a674b993728694856a4e4685084d53d232144319171aca198d2aa4a44c85a89e2e515)))
(br 139
(br 59
(k 8 26 0x9f8409712baac8aa93f4a4b094905d90627855ace1025257513f23c5654112e5bc58c14a9d9493864fcb894d2520ba55883172968aaa6e2b4438204a492e5845593715aa289b96e9785c897ab22d44a4cd28e9a84191a0cd4fd4f04d54d2ee9794910e55c1f4628a726e21c2f89911a13ca4afe53c5fc364cd1a64bc41a7e29a4d4cd97f15955c2f88d16e53c43ace0834fd454648d83c8558b5264c19732da55ca786b3225d49b94912f21c5385a8d32dc4b54726a8a85086b37c14aa28524a294a97853a7e21c2aa5291e14a558458bb2dc53d470a15c410a529792aa1c44486b06621c5585296ea08a387909e20c3982949711e5d95515634c438b7066454b88ba0f2174ad13f096a52979713343645d97227e23cad8cd2365dcc38972ce5bc998b8a5e53d350971451264f89126617cae9150a54bc558a70d963c5693511e468c695537d21)
(br 64
(k 8 26 0x2c65d9870ae16c2388b2ce2b43c8971710b13822329aa5a2144c8b196a0b123c3e94a14d2ed2916314ac182c5632528a83595a2922ed2108929c6108f09e5b86ac8f13a2845589710e29c908be0972c417c871325d54712f1bb2e2af93e11e0975cdab30620c6acb712121c7049ba7e5d44fb36087184cd2b225e4fcab858d292366c937336232999670853342848a8c510a2b448a4213e4cc9ba8e2ba9d85c4589269a91a06159c469be11914d58ca08df135454a39622144f8a4a42264454a10b52326bc4499d2f236450b524dc4652f1455944a48cab230a5244399d23231627cad8994d45156711548460ae2121284cd5a416e5295916a08d11235aea25a2528a96214d5e5190a690e3e85d98a1594b48a93326e2522f94e09e0d6ac8c55b4704a696d30a51ca78592665245095723629c5651559458c4bd5922a53ca0aba37c4bc5b8872d246c4693b59c0d6948c2887564b48533357f)
(br 83
(k 5 13 0x484142948991721e41588d56416ca507d1350f2224284cd0e41585290a26a4c88d19c334b712608527483)
(br 79
(k 8 24 0xa14b42fe238b90a520c48a5e2cab48238ba25eba88d0a11648c824d291f414a174239b7266978ab23c09e52a8225e8a8aa94921c23c5ed2f33651d3512d0525594b52f0da5c4a08b8a6a21d6701e58b2945b9690b6214179490a39551221c4ad9490822144b94a5a43b1415cc5cc5f15628a30e23ca527e2acb905094a4a46f88f10e5c4aa8ab20c2b6969711122ec5594f4d421cad48423c3c9470ba22ca294111a11223445a422b48a9350d94a4b48870a12dc6b12f0b916e2ad592642b65294716e4d48c96a0892ec3588c8ba2523e8509562d425cb7182132224ad05b214cd)
(k 7 23 0x1354b4b484523c6c859282454b8819c50ae22b423d2d2fe2345d0da5897d05891e56c5c8ab15a53c369712d21069494126a235210a151c4985684ba8e4fcdf0ab15a4fc4989912137c571210972b2478651121c45c8c503e51c16c472dc1be3590e10e1ac21cb129e2d2478970961be3c8468764a45f06995f15629494a7e25ccd)))))
(br 144
(br 64
(k 8 29 0x2329985a5434a43568aa92286ae85094a29e294ad98f1be3b8a4aea1415251b0b39693ae224bc9595253f14125224c5d97119a314294b118427ed595b2325642389f96250d4514928e518c195d2525052f0b14f49a85d44fd45332625670d229cb69d73425cc8d9332ba4a44d4574a528a29cb699916d5e5431671dc5c4b3a82146ac8508a51be27caf94128a4fd5b09f214224a095951c28659d4d252214d48a3ab275c4a56328aa4894a7a2320ee478931424cc389472f25646f8852821769498a968a4a4e14d4cca19472341ab1dc6702994a5188d0d613a5f8891060ea4782a9755c42dc5d1291c427c9490a1468a81c48c8732be19cbb11e2245f88710a2742254131430e18a9989717e51ca28d325aa6a0249cd9)
(br 79
(k 8 24 0x14a1722ce2eca5187464505632b225eb096d067554505794b424cad15f29a5094527a2b65152904484493a5e48c8bb2e24f52d0a54a53f0529734a54f12945425a528a328e5149e971199534e68464756cc85135167504a291a08d1724cca3a9a4b41d55503911e13ca29470448634bc472e62aa358978ea14d4bd291062c69985090a1b925a31ac210611c8c9732c2515b30695745349fada529153644a49e93f0af929554a69b29384bd892ea21cd983c83595b1765089d1675d4b6a9a4f44a57908f2e4ce84fd4d4644482eca55045686643914228cce8ad3661d4a086d10e4f48c90a30a55852a8a45549)
(k 8 26 0x4b4b19012525895d048aaa252698830d3404315631015154d10a0fa112488509a624c429470ee2b6404b714737cdf94a0a296216c42a9a24cad1290949b263c519770775f4ac85d6945595f10a49c9f89112658d6d0b115a58d150a69629e8aa8695042c4364bf1be28e5087716e23c428da08e4a41bc7321c4042fcb09a628ea08a086a142668509062244b4ad0d36645156d13d2828a89692216224c5085d112364c510ab88588a51461745b8cf91e4a4808df24e5bca7a6a2662026c8830472dc8d)))
(br 163
(k 1 0 0x0)
(br 138
(k 2 2 0x1dc28d9d)
(br 153
(k 6 21 0x334a4a7e53cac89f97623d292c26ec5698d0aea525344a47925ab889aace17e808abaaa0e224d3d0565194fcb88ad17625c5596731a4f48095528a534a7a5e2523357315525e5945f9292d22e4b58cd49c4f541)
(br 170
(k 5 18 0x1271b34fcaf9572c25ac5a9690b224e808df2f25c45c54f2c6514a095d)
(br 174
(k 6 14 0x9d83644ca5a4f4ac89a88f0cd1f456d792b24f45e54912633a564a11791423049da9e94858ca12e2534a08bb26a2452f4fc4eca3)
(k 8 26 0x1195fca0a7e4f414e23c204a12b69e8bc97e504a891913d14e3654517949c51a522fe3e84f4479594fd4f047a7a4643e95b2c25fca69752ae3345694126a49d8508c8bcafe25c5583497e346af9514a4c78beaae2f2a08bfa9e142938bc8fa14a568a35244b49482953f1f4568a111e584a78a36745fc9384712e57ca7ace292674b095930e2d43b94129a17ea896b28a55cc794f35e17e8c8a31268098d050a7e59c3e84714625cab8872ec4d4594594b526a6244c8b5a8a55cce8c2ab228d29282b88a688cac617f4b49aab2232568245195c44d5af2be12d49d4902d4a113a234558b91229f97f29a59c5693b4f449cb3a82544a78bb31a09d12d1a43c9592d693a022c6195454bc07d21d015cc0c894aa684b58516a25ea68979b2386c384395614a5f8bb13d2b65645da8a94896b662b6464990ab1295c5352829f8472e65958b))))))))))))
(br 95
(br 111
(k 4 10 0x22c5c8b51224542c921434a4929)
(br 141
(br 94
(k 8 30 0xa71220ba0ea1c4a39092521e410d0114a1743f8ee07e45811a1e0ce0e226e3293d29e2e48487922d4314e14a2048504ba1e27aa390d07e57c56c6713c2444b8ae0914dc38848a8e1e4628a70fe26e4291d2c657c8694321e2994614e1d85290614a2526286911610c1f9661b2214b506292e438528914fc2e4339092524d419c989152b64bc389353641b84728621c6287708522c528a7202558b10544394dc3f84d53f2c4258b51721c42ce9b8b226a27ea390642494848a5e08e9b22e4b1a6a98893865404434575010fa4548110121a528428b295f25ca705c8a32762ccc78814c4a6898aa251c4d4d111d5c4ae94f16240494a1e4c809aa49652444dd551461d451cb914a4fc8e83f9321328085ca4229cad)
(br 104
(k 7 21 0x4883647715528eb39325f44dd490891c45c496a8227a93828d3523c2045190a0ab1b21e451a6a5c89dac64042828095d2fa22429e4ed2f1065fc4487d166214ae93f6ac8693514750cb194a1121374d486838a7e554d914a26e4549a9912422ad2d2124f42da3a10a09e1dc9929c1a4264d943c29529)
(br 151
(k 2 3 0x2949a931)
(br 134
(k 8 26 0x10e2324c86d26e2dc5199702d9835245885923a36e518d59321471dcb5aca29226ea39612ba60d8f0d92822789893724258459d7126a368a4a0228241b1627623c51c1da6e4849881da02bd85b89914626e4291658c29c458a515628cbf84f57c62c9d93f53c1552dd3b13b23c0b29b9b22ac22ca313f21452855499156294a096114e8e845906484b1b4628e0ee5ed370da48423d3512e28c2795f2c629848901156464a7897292654408a50c220ca39ab1371dc6692111d644b317f2d21a3554bfa7e604365371355244ed012be26e59931085146a38a6a9e938488b30b351c28ca398b3024089f8da4c45c49a8a5242584a39414744194f2c6a189a8ae9352aab88b2abe2ca808492c2214594832c65052d)
(k 7 29 0x14d27a2529a89a96263c4d55d20210f2142050132253cb891526224e9a8a6a5210a5aa920fc252478ee10a294ad1351c48e8348852645d44ec809292948e95b282554989354842143b98d2fe21caf88918a2d4348b728611d24259a1e5c4a79152c62e49394729222a588752520b32c4af94f0e21dcb29291722d4c391516e8c8a32026c8654a4a6e4a4ad94314e5742399134e2252d)))))
(br 151
(br 129
(k 7 21 0xc549c54499b32264a59371a360cbc86b1712de57cc195129ac5a0258c2d4245212ca4dd6717a5fc5c4ad10a0d226a16a5e9492d212c12cb90c5ace5189f43c3b8ac90127a5ac5ad3513e4fc2e55549d3109a8ac8a526aaa8525a34f44288095a4852727e27cae9712c662c9ba821612b29393513e96909)
(br 104
(k 7 18 0x8e4893e2e4908d30772943291528214a9393b0878ce1225286d0f2224810a54a49b86c84897a2768a97128646444813e8c8ce244a51155542949d9151b2505210772140ee8a8894dc14a80a5243ca306c9564385e92709f1372025e90f1569a8aea76294a68851374a41228a9010ea1ac418ab13e59d7110113b49d2d10108f4d49da3213a194871670a543c93a7e14628e9b88750c99)
(br 155
(k 5 17 0x51a6a5544d4630568c68793d25a424438b514a4049483b8e20ec1468792d52442485)
(k 8 33 0x10115b4b428d3521e3649481dd192625694114d2425245a83f22a224b89311b25041b29384c56721e17c328590fa20cb19322241d54f31663cb8898a4245416e6ca322625c86c902102404b88d321e1a49689693a2ac4496152449c9699a23243ca794a9a89f90124e43cae94522a55498a7603b119262ad8870408cd13a2e52759d3513156453d5d3162948784d527524a68ad276b288ca524f8b389d16710e4ed4d1a62326c92712d264b295528ebf85b92d1729e849c61d3d14a4f90a09901f90f2645c8ab4c4b896331e5a49084c8f29a8b3a7e5fc5689aaba27e8483164ba622c49f8174a324443a922029e849c90a920c45a93f0a327c4c94f31e4284c8b92125146287d2ba5fc3c88527e9683c87f2aa2649090f15a5c442a2a2425289090f4a4bd048a5a3640ce1724ba622d4588ab11521c264852ee22a534b88ab16a1ad0925a4a45297a2dd43))))
(br 161
(k 8 29 0x455351a24245c88f2b25245153f10a34e86a62504a68ab2e222a9d9770d257c2621644289121e1e4b087112d2dc8b166146ac8ad2f24242762f5152e253549086a3a9f85b93f2e409d19c4c861276424b888522cd11355a43445b91521e4485b96a1410751fc4b51d2aa52ca29090a552459ca5ae221aac83a90a0ae878ad28c454b911d23cb488727e2cc634dc21e688b327e2b51913f4a42f416e9d8bd43c5c83c94621486a421152f42e90927e57c9996523223c4852d08f4d4ac89f90a344a09294f429a5e98f2fa564b28690d94d49985e90a3445294121a4a54f)
(k 8 32 0x14923a5ec2996b31a24ea3852a9e1fc4754511d604a093531656cb896321e4f44d4a490d46429286a665748489e90d10a5548e82150d294ada4215d5fcb196f26a4cc939372aa948a48949214d5310b693211d2d44ea7e5c4668c51722c4ad8a3a6a524ae96330626a8c85249f4a45c48ea421722c42c4b30d62649ba1e504d913713b524b89092ce1dc9990d28e4757302949f2f29f8b326a314a59412665dcb995b2f651c939314b45143498314e1949e88694a56ca79630f2334878c5172524a0886a622d484821c4f95523a598a51329495d2324b56513710f4ed0114914916252c47903266614c49454844f51d16e5c452541127264c588ea7e56459c9f94f1034851911d4241329fa5a2764b4a505ca42b98aa93123aad852aba14a2e49e90928221e1644597116e8c91d11d5644656b28e2064b4849412e2684a39592662d55d4dc12d4dd03404ad)))))
(br 89
(br 91
(br 135
(k 8 30 0x9381a449a326545c8b0aba5545093d14f22e93866a021745688d0d9294464850d92648493f094a9e2b484b06ab88b860a92bf8aba3a04baae3653528a55493909202474c988bae65fcae9494ec53c9ea2a0da9889a8a59371290c552ca49712ae8b9ab2a2b989baf6284569612aa5bc61c4288b2ea554b293b2d25bca2a9e27652c9e9514c4a383662caf64653f1491494a5270949b24c435887296194bc9612a2134c293d14e2b4b295524e2158302ca7e574178992aa45c2153114a52cb893b5fc2964fccc9572de9b97b4744fca493b306848465734054d13726a29cb79572f645ca39b33262848493120229a5752946c2845cd35252554a29272de4fc9891d14a0810d61c498885464d916d4048a94b484081484d909745453c9907e4fc52d312fe0b24686c89a1328e93d14e2b45949091514a42853d352125748a91d1b2ab8608d92844dc55521144296528b152543)
(k 8 28 0x2c246c5fc4d4304705354743d1732fe42459252252ae858896141085490b14644753d07704d3711d19c274589270e224c5089907e5684651d28a314588a52824d4869d72526bc6c94938662c8d95719b56c46c564668d91692b2b28a70d92c4365191822ca9e8a54742888e89949c2caa69574a446c3ba1a9b88cb0e9f810e568b90d22744b8b1142364539572ba1bc9aa9a5c4a4856a3669c9d8ada4e4544ca8e10d19aa393b26a4f48a95728652c2c92927e4654f08eaae292a68d921a4f8a397327e28ea184723624ea5a422c21fca582f32e4a45285912e1dc5689a94f2425149b87f1624a4c791d46417f14e4a42c95b2129b92729e3f8970cd27c90886a9655c11a2949f26e4a48ea32a684f97329e584d798f5544742629ba9e8d85bd4d2ae53c475712aa1624b90d24246c8f18b27660c9889f23655c4dd5b4fd17))
(br 96
(k 8 32 0x6688eaae09311cbd9270d227c4296508133419c6b0671262e8428a65fc5949487124e27c5087f21d0f026a4994b23cb287f1428788790a5fc4c52715a10a6895d1375245e9412e24f48492d58486823d354041a74c50f21a4054709329e3784988546cb588ea8627a2620724ca4e27a809490652c49488090913d4a45892d28a4fd5704c90a8c88ea362ca51c8d83150c5242149f1422f4a39432e2a78a7a1a11924e4744987d2528796b14257ca786f14526aac98d2fe2b2b8824d0f0de524509030e64348511d51c2368796226a2748691d17a80a6e14f464c887308f4744f88ea620734dcb390e162d3849aae26e8d90d45c214a391d1260d2a299a5384993d0d65a823843932174558a128e17c0b2498de0ba3f824c5d14e358808d2126468650508d6524479012b4c7)
(k 8 28 0x5642b4428d912607f31c31c8caca4046ca9a1548a8c516a274811430fc0fe568b921a464259450852b212c668b95344e8c51064048d0cd29c3481e54b28620c478cd05e4349d9572949a84b97a4a44a54f09e1bc4d44691d2964a45386b0ad1b222c3892921c4b8cd2b22845e8524b393715a8d88f09e8a7a624645686f46c94a9a58427a8daae17aaa894897474c78a5296564a29152150f0292a79815349d8972e245cc697f282554948bd1424b48e91520212e86a3651cb10ad05851746cb13061dc3594b2b231c9905d2423349f13711d4f429a5647f0964541c8a50671ac5e8b12b446c9909743445d572025cd27)))
(br 83
(br 141
(k 8 22 0xb3828e869461e44391d26e2b41d8408b14fc4784c9412526888e99a9393512648428420c28d4f00725cbd0bd3445285ea6a2928c85ea6e17a5949b8cd16c2ce5e92613d2f411afe8781bd0f252404cf83ca9e56c8c9472be2dc3b8cd55c4c459d3724e4a49a8a795b10225c529353061fca48ee1429090f0b2a6e5e85e9a255d1711d22e4d4669210ee2dd2d0a488f15a474138992aa1bc428b714a5941d89e94268d0f08e95d29a8789d1225948a8a515621c628a4a422848125a43543)
(br 134
(k 7 22 0xca214c12d64b48188f0bd1a45c9192b216e202a79022246446d2861463b86093e0ee40c5e8d111227caf9172c243845c534be93549cc10bb50c21d591461463b858a9e16ea3ace28e908475271625a4b89792824649b8592b224c3a8a50ee668c7)
(br 81
(k 6 28 0x49c8e8a0887a3a2348c98528a4d4aa8c55344398b40ca1850c4c93743c2987d346584358c52aa2145c8792be514a08278532c21acafa620f22651d25a5ec8a9292f426e81ab617a13c235034843b8b7)
(br 96
(k 8 24 0xd117a9394d1654a44290919a574a0859c9a849d67204d384fa125ac94a7a0a65e87d4745352d09aace26e81a3217a4dd45085119264a383ca021022143e8d22f4a0a9e14b27a5650f29e2ce21ea7a6a332668b39a22fe6995f28a5753115f1353444d54727ead840d0f19a1549985ea8a5742652d09947431296a025241a53d232b0810e5ea3aa182853712726a059214368552062f49aa3a4053d13f5148c89f8ca2964484785e8f25684d5375cc49d3104493f26ead967246a3849c99246464ae8552925049a83ca7a24634ac227a404a384295a2254331c40c53d3510f4dca19620a143cb716726e2fe98898a1250421d290592c44484a5312b2b284fd3126e31c2a90917ab0853498aea0875344492906a565652c24d493a3a1095349893512955d490abab62dca39592ea12c3696117a0c29b96917227c9390f19aa28b28b1135334a595753d17)
(br 86
(k 8 23 0x9e92d13a24c5c8892925044c8cd14a08550d1909d27c439270c70792b2246638aca2e5244853f15b26231d195d42654309e8f22dca494327eb28498995540f28b93f1044fc87165131264cd14724e4fd45167242524a553418e40c4c4a5a2e2ca9fa9a4844f54129222e5288190e50c4991e22e40c688a52922865e89d43c1e4ab8cd2922f452a9e13e2dc469410ee49c5ea0217714126223d17073564204b70b749c294b915553c1e55f292a690f0669472b25243098e454918b750c19abf9d70da55c9390321c0ee31caf92329e5654d0822ec40c7928234431d431264548d06b0f2264bd0c72124042394f0d62dcaa8cd12640c8794522a4b53d4dc40c5b8752aa334b1)
(k 7 25 0x21e5251924e63cbf88ba7e5544394726e0628a68b9190ca59c3788f26a4b44984f13121e204b483b09649c358b91262849f10e10f4853d23a2c44b4cd14f3161acaa93525a14c9ba7e0cd2aa4fc2c8c51422e4a5a2e4f4a48812423ba9a24e485010a112122e242b994b0fe21c96a9a316b397627ea186d))))))
(br 155
(br 94
(k 3 6 0x18e15a91a5e53c5191b)
(br 134
(k 6 23 0x588a6834c449421325a86d14a4788b0de2c43fa3a334a796e16e53c670588992dd0114b51c5d89d17f29e5189105b9272c497)
(br 81
(k 5 19 0x1b468827a81a6a9788515a5ac529092524550f10322ca189912e46c8e95b)
(br 69
(k 5 16 0x50a7a5698e25ca7a9a10458850a3618246d0f0ad344264639290be66860a0618ea1887)
(br 71
(br 141
(k 4 9 0x4b840a3a2b46893f33e4f4a1927)
(br 99
(br 75
(k 3 4 0x790a51764052f)
(br 46
(k 7 21 0x284214810da4eca1850a960fe68a3a14ab490325e29a8b89112d524514294d1464234b91712922049796a2968a86886d16a1c44888510e204a18695044bd3509aa5e1b4469272e22dc5c9452aa474a18569424544385b92f2d499)
(k 8 26 0x5a86082e2b3aae34c8b8d11028e8992848a9412ea08121ca18a1089286469171a2304918992b4504818c10ad21c968949321f52f1034d410e508d225e29a8c90928250c9494a129284182266aba3a124289412864d445ca50b54bc6b0ad344284710d2265590b4929292114808512825b83693222e4bca094a4d468aaa102112529010e23f80aa298592e61d48714d25e5553d2821c48a9750ca5843487d11a3445287f10a498528ad0b25c845cac8535592a25248b9032623a8652b4348ac8285594749904c95a9788e8fe1823449313d1a6aa85b912142214aaa524d45c8f20774748a86131e11c3996b0de48c128890892ca5048e94a4d45c8990ea1e49108d2061d4a494325a284bb)))
(k 7 23 0x3444bc6890250c9f9491a62948486d2665049692322a4a48e840c31a5e48c8a92925a4753509125c3b843cb512e564614bb0b1504a785d8770a1424a796514f16e3c887b4612e9695b3669785291d0ce2455511d5844243ca0616e2e45a8da16a11a40c8a8b114219c9f92d204ad13a10f204c1052a5e4d4d145c132818a528a5542dd3523a50ca09092664549489725a48cc787755c2628193d25a5049491d14a1dc9f8b112e5ad27)))
(k 8 31 0x7522e2e4a595b0be224264cd06b584628d90fe15aa39012dc488bb14a0a107f2522ed170a15bc3685f18a0bc9e9612dc9305699a1ac2a88522a2943e88718a2445a9020d6c7863a9253c3351b12e2369a85283f9452322944553b18a072509010f218e968cca92234505350c5194b70992446c80bca51724b9570c710e1f80bcb72ec2dc5f4bc0d650850a5e4d4ba8cd0852246f0ab95a8185b94909f96e52494b0a1b41fc810b74d43390112263ca7a4e0a14bcd1))))))
(br 140
(k 7 32 0x294d129a8792923a2649d98f2ee10612f2945a93d2962ec6289d1625b9770c616e2424592e13e338a59a2434608a5a0621a4c845d03276568305174fc11687a86a78a489795a63809e528b927a214c704d2644b8d913a2ac5890d4b44bc5b8ee094a1e4bc339011762644195d26648c6989115650d4f1a2304568b112e22e8192d10e4746385b8d6ab8162a7a1e56c3b90d2528d8a194624c8f)
(k 8 30 0x2e66f89fa1a18e474bf88e8c09426ac968b71462aca08b12764bd3d0c75cc4b8909711625549faba0d29a863a921164f50f12d04f50f59c638b70c74bd214042dc264df4344755710f36428645498893a021425289914913a49c258532964fca18989b2135352dc338a3056a9a81827d2f15a28c4d4c113d2849d860a06146a189914ab3827d2f1dc22d1b046a7a2528084fa6a6f88789796ebb85b824e50a42b38509be4bc6c96212725e2e452a6a48c8a853156574518ad2362c4a193f55c16e9e891176404528530da1dca095711a28c4048185d16216e9e94126a1dc5a9024cc9392f1562649714116e86a9e13d1324754326a29431d0113a3645591b14640c4989f0ee434d123c46cbd053cdf11a5052117a334588c12fe34497a8e05a8bb2ba97846ac651490840d2f4d44189d2e62b445a624fc27c3c97330453490a1e16e1e52909092f21a454c195d28a4fcb1a62a4897a362942dcb129655d17)))))))
(br 94
(br 131
(br 128
(br 148
(k 8 26 0x4b49f94335a5e4da97d2d2504314c48bf1c4524b49411745742a5355340ae94916224a6ac4828c4912cc288d14224da50bf2644fcc10932141a53d0c7083484214ab5541166287d0ba4f449850a924a83e9553525a82265f93d2aa50ca68d233a508a316a24c168995942ec53cae89fb3a5252134a614575132ca0faaa842a9a1166884f8bb29e21c5513f2d4468519a62262c82e88b1a620c438a711a0baa6962312535910b122660860a7a0853121484927a5542c8611a25345a97e0bf2d45189729a304428931a64cada12e10a1a4c098a4f431435a8629e264a70a71fc3a8a691a16d2045507f30462ca90c52544f8b2af226650842aaa17e5a92f2dc4bcbd9911322fc688a7a6a46c538951352c66383faa603f9761a4a11a221463471146908c393f2d4242b193514f46ca90b722c554968d133a2d4978bf2ae5944c94144ca5)
(br 144
(k 8 24 0x554c09bd2fa17e53c1753305ba9e5388105d2444cc5ad4d27c47cb4aea26abe9522d21c822d352aa5d4188470ea2555d045a6a4fcbf84712a4bc99b7207b25e116a795b30e6ccbf9632365a4a912a4fda9042ad29e8aa8c22666884bd4d27a49ca7a9213f2aaa48aaa6652840ada2ba0d268a5a6642fc26c4f8bf15a2543ea662ec688a30ad34c938d496d1332ed2d0bf25ac4850c7d574d90266aaac2b894b28649cce9a93025b49687115a6242496914a52579)
(br 166
(k 5 15 0x96a7e5ac539712ba36453d492d252ca996d12d4cc9e935)
(br 108
(k 6 24 0x25a8f97e49c9789b2861dc498bb14a132294a188d152214519472925b824eb2a82aa82e8fa2aa294a188b2d4a78a092e0bf49c9f2761a62ec5b9814dc294baa362babe893aa628257533)
(br 137
(k 6 21 0x3585908e314a194b3126a45852d3225ec2657129e6041422fcaea7e59c628590aa1f4a39332e253c5a9752d6bc84caa6344be93d)
(k 8 27 0x13518b27eb39552de2a4a793b2fa17e1162e65f8a727e418ba9462da5b8c709a8ba524d31830d33452d1892aa34cdc8a0b324c8aa853aea654b598714230496850499665650b514f5245b8870bf3442dcd32d656caf835acac0820d2d5e41a64b49f9874d4b59753324aa4e27ec88968594990da9395326e5f453c554bf4d453ca0952282298a1176a584b51f17654d572c616e34c5097916722d3304cc938d327653d492a66e4d499f5051b1350554695ac538d128227cb68a30b269cc896518a66428ccca6a9694b2f2b881465f89da3658d4109f2c20c4239654b4c09372665e55d14909996a57cb094114e5ad2712762caa92d2869e8b28a08d23449f9332da1f48f9bd32a625690344a34b45a94f0aa1274d5752de26aa58a91273044b57127a2f2999692c64fd2f))))))
(br 134
(br 93
(k 7 20 0x52427c5954f1524fd610e21b22c54d1493053308aa66a084b90616e438a793f182a18b1a3e292535750b8a3e312a0a762669b853d2116a518b8853d152966648b93314a155492aa61c9fa6a05d266b88b10e26248b92127e5052d)
(br 163
(k 8 25 0x4f9264d427c4594620c5d54304993e14b2dc7f4cc2549a982242af8baade29e8d8a5a6e10614c358472ea29c4395f2969f89694347cb1818d332de18ac68b522a28ca9842a922cea085c5412d65bcb997d322b18c4a7e312248265332864fcaaa762ca9b851a96312bc8b196d27e594bcaea32ab485e4c493f2d24c975296a28419411352d46896b2868f8a295331e2829f89f2c618c519ad13f4ecba94b2f2345611c52925d4c493f115504a2a4226648451563534bf)
(br 170
(k 7 22 0x5f86146c96e28c3188329e3443e85b96a16eb593e1fc1fcab12731c454558a09522645189517e364910ab09907f134a49892ee5f8c716e27c4994a14a2fa508ab1842942a8b52929a826535135254584549792fa454c494d16a2856b0b524cb103c93520ca70a50d2624ba8b52d20b71a4d914d6543e8498a5244508b89620d95a47107917429d411654d475)
(k 8 33 0x25aa097d2d257cad95729a54cc58ab24226a28a4ec0ba4d4a2a662765b8ab1a29693e12d5258f08b5dc13d1b29a56c4cd5716b54c24463a421772fca295b16e28c7f17d57d710c707d27c930bf2ea9b85f8b4a6a5d4628b512d62cbb93b1b255c90a862921168d8872a655ca586312626690ade45c2d6999731a24b4528b549c1465b89753c2fc9084715652d3f05191b5c4268612862940f628c5a88129a29a4c8855c4938a4afa1229089694a276a2852a7e5f89320c22c2fd3329e31c689a612d2b652c52d3b2ae4857129e49ca28a527e8f84ccb70b74d4a71330d347c27ca48a4a829689694158427e96b1217ea29150a3534be8ba8a4941162454a78a327c27d4d4841d4a71330bf5ac5a91f1494eca685fa4216a3a8a108126c3b84c94e10e534b089f0ee484a50a713b1ec4394645ca789320d63))))
(br 138
(br 95
(k 8 26 0x4f8fa4a4a293d12231c5145aaba484515490912b4244390b88612b42b49916a5b89494912216a5b87911c2b450d4562c604488b22865c8a4933099674518d32529a8a08b4a6a0ce9085507d2e40b2b39a20b2ad8c2aee4dcd393b32244c52459d65135644a993b226484504d150c9e8c08995745041f48b3165dc9d9136a41f57b12d141524525210b94d41f448962302b486b0f22385853327644c9b93d51462ccf94928a2eaae8b383254cb98a9ab613e594429851622ac5685919cc8845a7a44cdc9376542e41898b29c624a09132d54704cc7d12e27c9ea8e242488a716254c184d104b4d951c4b1471e4d89873a25e40f25b8c729249c1f52151451c9992f25a664c38ba2bab48245332f24c84895d0e42dd29554244c5)
(br 151
(k 7 24 0x5f40870c650c688ce2e86c8d15d426c7115a22e549762c63649e91327c50c5d49751c364338fe02cac6664549760cec386127a498b89292c224d2d18f1529a89e89f11a3c80b25d8fa26c1f4431221843c9351523125a99928c5c899049841962204142aea8e0ec970992a425cab15a2ca5c8b3a6a6984f86115d22e568a918a50c518b926a14c28a4cd1710e17c4f8a32e25049a9432425d8b796a5b84c8a2a526a44b49115a2a45e5751a62e4c7)
(br 63
(k 8 22 0x7d2ec5491b12a22c3385d9360d25b89914e1751564f94612e254d30592b425cc397126a2ed450990ce1c4548a311626c538ab1261a48308993e214418a115246c4c8ad136488898d314629ca994325246c9b92728a4d45b85b21c132af97d26a4a45491331c25c5592708b31cb297d26a28c5b890a8a20c94ade1172ca5688b1425f49a87514e1464f8a396e5c84989493d06930e2ed132ea1ac5498e2263c8b9a8e0d25b84d97321c14ca71462e48d8830b91552dcd30bb2057f)
(k 8 31 0x9316307d44c4583392a2a44b4999b24f8b50319764b896828e3e93e25ca18631425d91b06722c3a8611022d4a30ab0bb17c3f09f2e41f458c9f26c17c530d616327c2e85d9462e44d9af12613ebf8811163b80a6a384b25c499a62144c84c85a92a22e5d88b10e13e4d8931811a646d9f0a106412a4f85a17617c6c8851161424f8aa12e284b90b950c4ccc52dc2eaa993308b44c5857109f2a49a88128634c4c98e03c9762c45a92e624458990e22143b86901f17c5c89b0d624cbf82a95621c8314518e1e45c9af08e67cbf94328e20c3b93313621c518ab17f2dc2ac27c8b0d345c40a9e2e24c8d1176568be82c8569a62f92910624c1d48726a31d6f018cbb226154b584312645c4289b27c2986116a22c5246726e49c27c5252d26a638338c720431c45d471061e44289316a22c4389e29e3b855ade46c4c9220a628caf94307924c949890b721427cc713220ca7))))
(br 144
(br 79
(k 8 22 0xb70b8aa61725b9332260865f91f22c1ac3908b3642148303f2c425222cc72e652ca393530610c998ce116a78554239165583391f0d620cb19462265d85199d09645c9983f0bb1ec2e8250d91764d85a5753125242e89327e1fd6b0751291c4c70710e41c56d038a52252aa8d917551c624ab33a5c5790d90691ec2eac214526a2547b2ea26cb1051a520f29981d4631a428cd906b2942357319c1e4518d92147d15508d1d41e8550bb0bb364951721723c8a1122252558c4af22b4428a534424c52cc71162aca7)
(br 46
(k 8 24 0x18a0c5364524790d22e45888e0472eca1286176998548d92521a46b0ad1761a4a48b90e25aca1a3e12e2b45d8762921d4568851722a41b93628e2ec219430c6504428349164fc3f89b19c0ea2a51717c12e5088b15a176588b90fe26c4290607b10e5d8b11722a4388fa1ab1454a4aaa822dc5694606734c3e94924450c21d290d31a426cb715a12e9984b9722a4ab0204a10ea3143587f2d2364b710e1764183e9722a41d49110a2984cca0a9229a0a1534bb4a44282952926ac48a0ae209b142114bb2a42448b1492b45c4b931c2944a555292364d1)
(br 167
(k 8 21 0x28aa389131e654aa85387228e2586994a2149489b26a1c429ca309b1630c65187b22614c5691727e1c4219760f654c898631161c44293f13650d6b0a195a1d44f44d98a34c99897aba15a50800a56a9a2eca512a2c694894a6a0be25c44cad1522844cca71a614c4a8349295a4a3aaa5b81d453a8e2444293f1361fc948338a30864d49f9761c47d0631725a4a48d127e1e4b885197658c50d2910a5ac38a3e04b1760c6568a725c4584b8ce0963f84b8ae1c44289b0852ac83)
(br 35
(k 8 19 0x1b213f1f48b9760713654707122c364535291344d8810bb2f23c86c830a82574c096d29a26c9e881142568568bf12e50c3e9352f65c8a697d5242ec4b8ad06995a2fc2b497176162b4825c752dda71535244dad612e1c49783c92626c2ecab10a22c3f9060ab21c418ad26a214d105c8f620c5d89a9562b41c89b10215a4989a92a294555491492145192219c5544a44a4c51a236441a9a2aa4d821ca511626cbf08b2dc20d45029a7e344535292865d8489460f2364ad12929a9e88f92f2d2ae85c8752529a8b58ad5c591)
(k 7 24 0x26cbb364408a10d91a25b4a2a9a0d14a47112920c5d4caad214a5c979075145364ad09705b8aa8d6698a52b406cbf1172d6a3856886011ad65f8c625a5181c5551f4575290b714c0b92b4970bf28c830ee16e34c8700d8d31d4ab07d13f0c4bb14725a49c9f95f2962ac5d94915217623ea394653828d551066749e8a71625c4ba96128e2a45acb94d40ea4bc1b25228e9a852906214d15eca0891)))))
(br 148
(br 93
(k 7 24 0x16322616e25d4f03ca9a998a6ae60836451f193674575831333049d93728626658d4915d16361c2e943182518514c15c427c999634fc554d113f4d45383053f4f429a898953225146284bc99a2eaa9b13064ec5191f28250c4bd49097a8a6097116b3449f9350c9a2e5893d13d29d2d)
(k 8 36 0x53ca491f0ceb7a14e22e26634ca4a5e64cb78d927629c4595d1375ec7515d47c2fcd1294a78c1a364d4b482953354c5ec5a9912265e45394f1a251852aae07944d2711313b60d6d1172baa285f8a52655512f23e9f81748b82ea923048314629c559620a32946440d651895162b191729e418a10bf2dc4987707110629e8b95328624d130ce17e6385194e2585545d126204264d314629c2147516e2c84d44092f0d31362d4a79131a228c5d20c498770972ac17e4193325e3f8a718e3045bae215b4fd810c71454bc9a94926611626497146344418b102e953554ad868a5a2e22153f0459465b8aea2627e9a8aaa4e5f818eada5e344a995f2921ec458871062c428a63ae650845a9e0a528cdd94f2e66b43f8b126a6449f87711a5fcab92700924d1f0a92665345f88b35a67c5092f34244cc68851825fca99560a520ca727c4fc6c4608a71062fc5594d27ca18c526a2c64b4575455553d))
(br 164
(k 6 14 0x1351271262c4aa89526a4f89aa8611b604bb92f146254a18c097ec884f93547c63434d6b2f2bd9450a71a60472fc4f9a22ac5553318e2dca0ae2041a3e59c99ad65e45b94128a49d3d)
(k 8 30 0x2fc5553f12e1444991714e31c5586c96e2e4b182e5652c6364c7b720d90d28b93f1a2154b98a72ec24cb102dcb184a5d44f8c10d2204cc8d959415a5c8b11821a4408ea47c2dd8d13f51c27ebc9475144fc5388b9b2528a398a22645d6114722647cbb1752da4fcb28ba50c2645f8853449ea8228a13ea094732252cca98f23ed08b098511616d44cb394330a47c8dac66445389fad60c5504caafe1763c8d9af617345c6384ca2622d650a55542c4a0b0206b45d4762446c9391f4d45944f87512a4f49a9552f6644c094d2f2ae827c4ba3e0ea314a28412ce1644fd412c253442839266344bf14226c364931021723488f8f22ac5d5350851b28d82546c9792fc4b8851722f2a28910b927c4d868a2624c990791a24d4a711f16b2641fcad0d62546283c9026849a8bb14e63812a4c8bb0ea1a45ca2651c539352dd71)))))))
(br 91
(br 137
(br 151
(k 8 25 0xa2aba1e4428773649b8c72a25349e8c21452848a85327e2ea454b889709face548792b40bd570a1594428b28a115a55c614592549e8c54241fc3097225a25a15a295411855510909f9b228c528c527aa08504ad3224cccb98563cab86551c2fa535092e2164aa95127aa78554a12d46242849e9512f63049889b0c54dcbb1a65c5290a91a62e4c89af3364b40d93315725c1b8792525549f096869a620d34550912aae8791234fc4f89b146142499292642620ab53c9896111a25c3f942164329760a656829a820ad4c4849672f213c509720c10bc9b0ad2123045f056a62504d90532aa628ab93f0975546b04695a25c4a898a12284a78872f24a4d30930931ac9f15525a23a2e29a284176918d928256ca8a7e28c5a9551524f44b93129e4a5010a914627c5589f9a6424bf)
(br 171
(k 7 23 0x4f8d928222e5c96b16a21a5495d11d06b34c8697329625c9910d51c4b53d03aa7e51d0918a1334fc549761a631c23863a1213c5d88e96a4f45189b95251cb98974042e25451d2823145c880a1250c96a4608e8a0aca9b89f4fc26d4313f514505812125ac4b55305e59c25a9fa1a2828b89695651ca5b1e4544cd4f10d2024b49e896a2e9388b94f2c65442652d17354c6394332e4f49b90923a5c529)
(br 147
(k 6 22 0x17f09f17e5449e890a662cc508568c253c9f85921a5c85fd554a44a48b95213e5a85a9552644a4c510d0ee6e4308b518a6145f9ab1214f5475346c901)
(br 139
(k 7 30 0x950cc89f212624bc8471762d4bd9752ce58d7f1365042ac4baa625aa595b2424a4a28a0a9e05c9090ea5e48e8a92522cc2b58d29ebf9812ba51c868469763f856aea3045a89713652c2ed454dc176b096d29e5045989f28e4348e9214fc53cc5534d798f)
(k 8 27 0x5345742d6575652fcc997105f932474a38c52aaa694b28a2e2c383b82e9166385f8be1512fd411294cc5442fc1d54d4cca292d14d4042645935e63d0d0612ec22cb513353c14a574a58752f25b4a89292622548aafe51c6293d28a246a78b526684a6e26e23a4b46c875176404bc8dea124358528a6a4cb97326212d2129bac22d44dace1569082f23b9320be4d96118a51c5d8751372b4a895d09915d405413522825c88e96a53c50c428a912d26e58453485152314b6a0253ca88b5062ae2a28a6ac651d091432ba0e68e8b54f46245d9472c229a8092d0a12a50d05caca98899a4213250c3497512a1643c8ab09b2e4528569522d46297e1795c44b50111a5445853135e23ac38b2a1a2d426c4717652c5597d29e484919b29f807a4da02164b993d0f21945d94515212aa78a18ea4a4c106998e22c4c94f2525ac9f)))))
(br 95
(br 141
(k 8 26 0x155115424a78d904aaaa989212a610c1169f84a9322663286988553c4cd2118a1b25584295225ab98a50811524b8555b7096a9a0227e5a84d94613d42499884ace33ed98bdb262d42195b16b4b49a953242a382ca598a92aa29451cc8a662ad3f04361c4cd3513d424a097314648423a3a16628c4584c8d655428d670b212c5a8b388b10c698b92a686828e5990916a4fc5ca6e2a64f4519472c259484a3a21aaa89ea9ea183c94e13f2142c8ab10e2544b88114e14e3c88ea8616a1e45594f2a629c99a8e2869489995a3a8cf88e8b586734c9921a29c4748b1494f44353509b2d4474aa851a6a4349f97315a3a869a8e9396306288528c28c9508b2125ac9f95d0d23149b1b20812cc9708b18a5749f9532d64046c8ad26a2944308b2d42cc4d4a32024ca1e2021464cc3bace21c4d9211334fc4c869a6243d2f)
(br 166
(k 8 34 0x8085c8ea5249d9512ca3145289f0a796b22cd913249c21cd30939330a66351d5e44fd452ba21a49d4113324e5ecae94962c10a6c9010fe34c529662029a8a7834c854f5292e656c27e5991d29654cae89959c34c970a52aa50c9a8c21692824a4408714fca495d2e258cb794526a5ccad94f2ce51c3d96a14762cad935156504a48b92422045292928c4852f0991162425993509734ca8849cad59c2650d2ba0792646995d24229c9f276404b99432c6475310a4a7e50d091431464a45289f16625c50cd92760a6294949450e225c5198a262bc8909535ac4c4b513149c4c49a93227e84851a5e0b554c6c89f1662651d43c4fca48a50f225cb995b28628c2b5274b42aa9890f06b28253c4585198a424a18b314b4c5291094f44c5672e214e1dc1e55301b296999c932a5048496147421e94894acaae85a88e8b32aa5cc992864d43a9332964c43c9712922e4a8a1a133475470774bd37)
(k 8 36 0x9a8474c396d1725e4a996f1751d45296b2a252c5844cca4a8e968a5aaa4bd3712d164a288eae21164b4330a996b5945597d2e2174ad2125742196327a53d432420a7a425a4a894904c88b26654c428a71522ac6d58725a8e94526a98896ae24bd4312d2e29b96128e9f810e5a9372962ca9ea3a5c44b85d26a484a494f25e9489893e0534850101e4a726a57451ca92923644b8b30c22625a8b5915264455371351742492f50c4bd092524050f10925221c9f92134c28c5053124226c2d55b2f62ac1d93f07b34d27)))
(br 89
(br 135
(k 8 32 0x10e09e05310e28d3d24e1dc3993727e1641e9025388d0ba2b45289f13610a2b45192a252388a109e9164245288d2e4424909270d25741fd1b25c1e43885d24c29c14e4389f0ba2b43893f4f449aae08b29c4f50912a174ad9270e28081dca72642865387f23a212a689b242a58252b68690674253d1325149889ea6a14e519432ea0d28e982069484242458f2304bc91527e4a4439653264dcc1a2e0f22e4a196922a594b89512362045291d25255cbc88b94f4dcd9)
(k 8 31 0x22e5349f822c5fd1759cad9152122544c95a12c4fcc113313cb88a0a020fec79430848ce5049a97f16749c9496f0849165684f4c11642b4d912e15a1014f44a9174fcbf91566c4f4790970bec788494652c1b24f4538955fc9a8c10ce08b4f49994528627aa581e9a62664aa7e2fe50d0d17f07a518b2ac28e89486ca9649c4f46b14e25a6e29a2ce4dc6097331e11ca5a2e50c5184f20225c11d4dd6521211c5197b09e69cc890d2024856f27a2b693a8e29a3644c83d0961648485292a4a4868a698a29c518c128652d4f00d2524aaa7a1945949b2c22b45c85d2829b8d925253c86a7e1823c973156644c182f12e52c5192728e5bd5712106b126264a705554b14e1ac4ba2e8690121228c9f))
(br 83
(br 79
(k 6 22 0x52c52459c4844593327e26c48c6b1cd3d09b234238992962ce4850d2c651c969175342643daae12143c9315740455c95)
(br 135
(k 8 31 0x26a474a288b24e55caa9912d623aba9492364545ac4f55b24e45d3111726a544a298f0ca0ec9391b1166089eb060c1a3639a424fc13d4a4a49172a29b88b18227a5cc4a96b2849394728a4d48a92123629aaaaa609346d6309fa368092303c84a581292909152122ecc531262ca299d2f22b45a87f1521215249a8bdaba45c9fa620462c8a50c50794c48d11b2644f45491516a234a108da7a9b82093114d4dd6b023254534c10a355c4a54b53c4749a84fd312ca4046089f9212129191d1793124fc8a8909725a4848c123aa9b0216b6bc548aea8e425b507910951c4853123a54d4d1320d25248492a246a5828d3163c5d44fd1d4dd43)
(k 8 32 0x1f85848712a4c43c8b959c2f84d9462c22b57f48c12aa7ae62ce99819893a7a22a4f5750955cc3b90d13d11d54c4a826c9527a4d4d48b92529189ea02042a46b393d14a5145c8c51424c4968795853f0772c223a9e9461755354f087014221d012129188092a2e43c84b1672ea2e47529e9f99f3265cd9b0ce26c178a346c53c9e91b1532869f8952526bd551231231524c44253d4fc9692729e4545c91b13256a6e64446d83050c8e8ad1fcae91521a4d5371262e249c6748695128259cad9314744f5233069f96352c27a2ec4044251d48c569892aa1824f53318916aa18b914327a5495b4fc2e424c6b05603c0f95505e64c3daf62a612321c4d8ad59c7329649c60ca355c0ca4fc59d3350c938ab32260c498c1aaec784dc9691d32252c0993322a56d7f091a4ea7957126a3849933129182a595745c0c21d54d12628c94855a7a17cc79012862ed21)))
(br 77
(br 155
(k 8 21 0x13d08e81fa7aa695748c2551b13d554ad84aa8627a0982d53d54c3042786752c0e65a860a7a5d44593118a12aa18d943c15a2549e9331015848b92d26252d3f2aa64cb9b3627a48c1f0a9a7a1781429ea022b41cd0f53c3046387320223a9e89717c16a4247521a504425011321acb391d1b2518998b521e59c305092ea45c30495029a7e5d5432ec14c4b4d1a0225cb384989894313ca592d2ec5c8508918c2568990e62868794f01d4772d45c85da824b4a78d1a0264c1dd231012642994610922ab38a318214c808be45d2f)
(br 139
(k 3 4 0x4c926242a9933)
(br 134
(k 3 5 0x4f82e4c726653d3f)
(br 185
(k 6 25 0x6950ca7a425e460856aa62d44f5490412e48e8a7ad652c50c9513d2862e4b891d4244989924e87961043942315572ce17c6386b)
(k 8 31 0xa30b518a25d012961ac6c96b143554ae8246db93f4bcbb0a493f13d3305a8c29a85a88aa12b3887821d0f2846c8b91014cc398971d4498a78aaa7aa9842843d0113d5b013d6727e9781f0dc2629183b1724f42ed292b625c8a92d2662984b85da1e56884a3a0b38ad2e2848b50f62345c875316286bf8772c61cc49a5e638508931724f44291512f4cc5195518255c8e8be27e13f4c450a1e31c5691d0be52cb39322ae1554f49889343cc796f11d59c2f9330fc25ea78849762024993e13f31cb391d2360dc9189f10a90822a98979352214b892d14b524ad94514a4048d9550e22e44c9332524fd2f23a4854118706c8c52f213d21292123365310ba4a44a4a310e2920e294a7a424534b91328789e8d627ab3890ac221e6089193e4cc8b08b0d948c5184f132133554bf92d18231c45a02202a9891a7e474262a696b25e4d480a1e1ad27)))))
(k 8 25 0x29e09ea361fc3468092a9f97f17251c5da466241798f07f04f55d3321e2aec9843d7554c27e2a46c97323a63d1b5842542654f2ce14c4597f34c2b4ba8be26623a84a962a614c2790d0d634c9197b28222cb385f2c253c525a328c1463f8c5126164848ad05e2d44394f21e504ab8b90a617ca5ade29621e8e8a5a524046397125a2963593110f574a493521a12d2848488b10a252264b88bb2d48682328a4d53f06b27e4f5671330fe4f4b90ad11645c439312e65bc2b50f21a2d57503593d4fd2308707f2845f10f132518c50a316a45c9a90d2622944c8b953d4d0a321214aa085c89a087184d909331c46c5296a212146c98494a4142a48f230a8b85a9170530f21fcb094f424bb0a34b52f))))))
(br 96
(br 105
(k 6 20 0x9325e20c4c8b124e4cc3087d11621ca69612d605d44c3a897a3e52447d0d04e13e258810c224d1726e1ac2643f8a61665191b)
(br 81
(k 7 32 0x47c21c2384d0820742f843cb31e43e87527a2844589505da3e4749393d1422d43a80b07e2542b0f62a44994e11f0f6539271fc23e538a924e56847ca708c51d6104756c22c3f89310f21c5307b48c1951b032840a1e284468710ba2b4b30471f421d1b0ce17cb087f0ea254832262ac2ad2f04d5570fa46d1f1ac21c9b)
(br 99
(k 8 26 0xab9269f9532e62ac5695f29a0ada7a2553f06748c40d4d2e60f69385f1270cca714b13f255431272862e8134a713c1fc8710d45c21c4d53d04d926b38ab96a0fe4fc4992a0fe278630ea51d3709aa7a2b4a383589a0dc195124a710eb58a58651f45ad6708714e24c359371560dd0313d48d1f04d4a720648c2998b11f59d570a74344f533262534475430931842a5370e214e5087d11a26429c8b0951421f44f84b0c624c7f10e3c8a18425434048b9031431ac3a9330b5936499471014dd2f04396a27a3a8a08612b414c651021c42c8328fa13e428848ad2544a47909f2644f45aa3a23e27c2149395730a1f49b2a513)
(br 143
(k 8 28 0xb10fe424a493d2cc4f48b15a286a384d1a22844f94e27a918429262864a89f84f2ec2e815c3da862a4bc8ad1a222c2588d1e427a5381f1ac2ea3443d90e2b45088b0660fc919670ae24c9ea6e28e9391322e0d624c5a9091322143d84280aa42a7a58cc1b36126b38d10f61d49a83c9292124a8254bb124514990fa252514b104985f01f154b325a4088181e176a78ad29c58c8988e0992cc4191a07327d231452a421c48cd10930a29e8a917644cab55c44d2f)
(k 8 25 0x2cc1664d5290875944aa2e04a9668b8ad27a2d4b10bc89921217c898438965980f8e616c4d49b11620c2cc9358419cab1351ec9180954c48994b2cc0ac5f1134a444d570f68bad612920c750d62c21091574a50f1420fc3d894ad658496a7a28e86886a6625251d4f15748c4f4349012ac52c5d8ab1628b82f93f1ac22e5ac8715648c9995b29e4fc338bf90115a43d2717f0ea2d45594f27e21d4b0f62553129c13d2024fd672cc2ad2710f2c51b11b11b4f54301e4870d22996b2861f443c67116194399610fe2ec21d5f0d649c2b94f07e0fe3d9234dc44d2f)))))
(br 141
(br 139
(k 5 22 0x15a3649a94f0ceb38fe504948772cc29c878a926a9093f1620fe869630b334c3887b0a713cc192f)
(br 151
(k 7 30 0x29e699312c6404878ad0628f660c908d10fa2646c84b8d610cc987f1dcbf84b90e30e9f8a3ab609128c8086721e16c26a518a69b8bd9372fe53cb186626c28cc1a4e10e58c3f18f4cc212518d316263c9683b2ba10e568ae93225a5285187e1a690843a6a1464d8428a513226cb89012424d53f09e95a99847cd351c34d932c6b3849ca30910ce28c832acbf09e18c91893)
(br 95
(br 61
(k 8 27 0x53c13c25a8f83ea424f49721a67d7b2de5fd470698775ec4a8b515626c5198315c17b4dc5768c948a3a1e5ac458b988b0fc21a644909832fa58cb5af653d5f10f0ee43814d1f08690e9ba860a31a62d4671361fcbd853cb8a3e1a69b89514f1e49492e14750c5714726eed84dd4f3065fcb99290764744196368cb5819d4322d8f026841a12ae91d29e2c69484d51f21c23e9a96131e53d310698c21f5210833441a2909912625850d2be10d47ca790f2421e46892912ea1b0e286286a3826a4b468a8eb1973306146a1a3e286af8c9a6e0459469bb460765294e2f610e434db88b14e3b94f2d62b4af94749c51c9a8a520263c1986b0fa314cb95f2622e669aa614967d33)
(br 43
(br 135
(k 7 24 0xa327ac183ba9e51c1520951fc5387528d670b62d4528ad276a185193614e098adaf627a2624c9292029f8ad8762d6131242b3a7e2ce9a92910c2985187754c132c19012524f41b9212de214a495312e4eca390e16750cb294f2f64fc9e85b4dcc9820d4f2b64ec9b97b13b63d73)
(br 169
(k 2 3 0x14e4294f)
(br 143
(k 7 22 0x20d010831ac3387f12956cb595f13d53c5388732614c20c9a8a55cc17120d6726e29d3f15651c244a38a750c2da434405312521a4a79324f4294d10fa1fcb30d30a728c6893112a21c3e8ea3325242e93d1b253c9085394a568438ae95a0ee2cc9fa8e5c509)
(k 8 29 0x2445a9091a2254aa96b0f2524548a495a4f44d86994668c0fecf8a32aa26cb5ade4fd370c9ade5cc568ab2b612cd78951dc3a8a7059902998831351a25ccd09a32be4249e8d09351362a481156524428a705d27e5953313520210a9b9470ad34d6b09aa622182a25aa7e868d1946b380d128c28d0d59c5aa6e554438430ad0438610fe5ccb3a6e2b4911365c48e96634226c8515620c9ea861a62e2404a391d2cc34c4b0fe28ea19910aea6e505650a32a44dcb50d12828684b90a10a1fc3b06b4cc2185b13735264ca89362ac41b1e21a51cb8afa28e28c28d1d14e20c388ad14d4242d453a0221a969351415749092929410a18a519554dcb597d15620c5ad6728e50d4f))))
(br 37
(k 8 24 0x869291dc8327612d4d451d0d29e22c5a93125c59d270ce106438c788b50c34cc38370fe29c0794f0ce56c4598f4fc34cc78b528619c2302608321c332be0ce2ce43843a8643c5a85c91621886a2a2e69b869aa61b21d459ca704a4811b21e46727aad88f94a1b229c9906e12a4b84089914a1b42e8371a61c447d8f20c13543c9495508b61c5391514a435431a63f8a198f68c23ab3a4e16351c93af603f47c6996328604c238b50ba358a1898916a9863c63c8b47ca99672d64755f10f0a52024d4d98d32f6c783f08145459d6b1a74f421269d4316a434a79873365ac9e97b51c3ca6e5181d43f90f34664cb995315221c58916294358ad9434fc1d8830459324b84187f1dc0ee64433932698a611652452829cc7a3e0dca18810a721c832be27e9b851c2e91651828c4b9064dc2c8472be0ed6b167212218ae8beace22a989210ea28cd30871469389892731e4545294354cad)
(br 199
(k 4 9 0xa527e4cc2d83f1a24a498837)
(br 154
(k 6 20 0x11511f0a5434912a24a4989531364396314e262879331310e21ac6287f14e00c198972b62621f8b929249c5290616b594588d90e256ca1a3a4f43a827)
(br 31
(k 6 26 0x990d626c2991d2424a42d50f2c61d4588790812a43b8a714320c264d32fa2ac51842ab64cc2154f08310e9382e8e227a1ad53)
(br 81
(k 3 5 0x8493b2824a456d27)
(br 153
(k 4 8 0x10d29aa39b327a2a4a78a5)
(br 65
(k 6 18 0x14d204b58712421d42453f21c4282654351c23e5a93f09e09c0e8c529e1fc3a88b13625c4281e2ba878b38870cc21ca5)
(k 8 35 0x14f0d917450c950ee58c3e9562d42546912e1662c95d2124a4688598f20ba588b905d2a450455b2621229e2e8d1242d0842b0621eb988f8428bab582ad470d22e4548b52ba3885048721e2d46894f54c2aca70ab26c5aca18a1aa64c854c4293f14ea3846212264d31270cc2142a45aa864a44b8990fa424b982d50f21ad08d12d634cb194f04b90e51d1f1371a61984284649c2444b8692ba1dc3589b08b2ac5a87d1970d64c8d10f227a4748aa5218a26c878d10fa5744a8b522a4057d05589913647c852424b48e86b32250c9490f3643888a89a2c4b320410a9f82456b16b15a4344ca8e28e3e8a48ee48428e4caba1474257d29e34428e554949272bea492129e5746884e26c21c5d2ccc184c8a709943c68aa613216a488e221eb182648534c391432a61dc8689b0f20992443e8712421a4948792cc138750a49092a647c9390f0ce2b43892d0ea4a41fc990f24843e90e428c514e25ca5))))))))))
(k 7 31 0x14c3384f5291462e4a48630870204a7146439b14f42546342430e518ee4d46c8b113d0c6ae884a9e10a47c3e93123a554c38b12425749f88b26a3f84984590e1dc3f8ce3450f13549c528438ae21256809e424294b90ce4592926a2d51f12a534508b12ac2ad611951741e4938b12642144c8d608125c2e89313218c9f9361c4029a8645a3e3d8d3))))
(br 76
(br 171
(k 6 21 0x49a5e4ec9992326e4fc8094d12f050a268098e18e2f880a6a1228a92911f47447c808a757c5354f12f49c2b50f10123e4f90d)
(br 95
(br 176
(k 7 21 0x28eb39130b2a86143455352d6534898595430d6504ad26622aae8aaaf640d3704b2a644d2708a86b16b6ac2493b4bc2b92d2e212ca995d14e4749f11d32253cae94a28e84850c7f1134bc4d9350fa27cc712f2129f849c35a5e8090d)
(br 181
(k 7 24 0x4bd1f13e594a994f266514a08b2a3a4fc4c4ad0a35344bd0f09b92f47c4257711d53447d470a30ce2b46988b0f623e4b84b25a515311371a325d13052aaa2b4370ad21c43d4f1fc2825289a27e474a69352a69485c89aa5e588aa94311f474c706ca620fe9783d9461f45991d25244c8fa4e26e3650d0aa89aa3e0b520c51a624b4bc909266979712a65748991d25222c86a021272b4a7)
(br 163
(k 7 23 0xbc88f9a22c49a9910be26eaa8aa8b926a5a45a93b22aa182fa8a212a795321e4cc4dd1d0aea5e8984754322627d7f29a26a146969812da5cc9d8d31162ccbf9532125749991d21e8089a92d23e9f851a4e14629e13e689552b650d2f2965e48482ca68a5e2b50f1354043457f24e4fc8992d14147499893a9a22aa989f90f29d3112d23e5c50d)
(br 186
(k 7 21 0x2e20629a8ad14a58caa89a8345712625a4a08ad1a15e48488492d2956550c1dc528a753c4b49a91d15a6c8b10b1a6a808295135344bc8096a30a4049f1351311314d47f0d65b450d1f1714b429ea8a0221e5895529a2e848a1a26a53c8993723e454868a72aa47527)
(br 46
(k 6 21 0x28207f47c68a62364bb9711092629b95312f31cbf93f24e53494856a2623e1351fd2f43c4c46c90f27c4d421898a4e5345692d3025c449da91b226a879132fe424949c53425b501137434454b1)
(k 8 27 0x1fc244529292125148987f25a28a0d896a2a252aa85295a978949377144d45aa9a1226c88791f12c63c9394e00c19147c9ba8644c8092768444cb18b190110129450494aaa16a2950f172978898962ce8e82051d2aa4bcd903fa3a1ac5c97f27e31c939552261888f93729c47c12f4c41b27e0c4899023645350124e2028e95a113294a18d925249c8f93500d6511f2aa4c49f93729a4cc5397f21e49c4bd2912f4554f08a94d14f16a2e53515a43d2f14e14ea184b0630d64a431054202a893e202588188528aea6242496852a52978ad15516aa684c45a9692129792710e454575290b550c4d5710cc4043f0b5474bf88f89626a6c8a716726e07f15c5693107e978610360fea689a8be14329497a7610626d0f1435fc4bc9a90e0812b428d1f6844d4d900295a21ca70ad26a18aca1022aa2452f13b29447d0f2fea78989012d243c8a93e202588720c64dd0d))))))
(k 8 30 0x49849a3e4d4bf91d22a4a42b98e4c43d8ee22ca18b38458d35fc2789f0b924c8f821251c9795a27c534d31fc498b54fc31d971375cc1f4650771a622ca18404ad126439295743da260fe938d916220ca786b16625226aa785f2fe16659c1949f2fe4fcaa88498e23e31c4085f10e9789522a568978ee8b84a94e14e518454b143c29cd1050cad2624d49496314e1f4c712924625e8995d4046a44f1010a52b49aaaa1271fd1d07f1422f84dcc712a4d51701749a8fe638a10f64f86b1462c44194f21e4d90d)))
(br 147
(k 8 26 0x2aabe96527a664bda621848089884f9034053521e282a388096a202d18a52fc69913068a622945ca4221c25aa88dca42554d485485fa7a2856113d43cc494f14f5246c8bf8a397e4bc9b831ca9a9a5fcaa93f31226c69ad629a6c8a3a6608b14ea69333366a46c98f2aa4849f949514878954c48a90112d25e22c2f94f0b221c4f8a127e2a5131a25684c56b28e4745285fa7a44cb3090a8a5549689504fa62584b592107e22c509471661ed1321e4548ea2e11d2b428256a26ab8a489b2269491f)
(br 86
(br 151
(k 8 30 0x528c72924fc9191508109f28221c1a8550ca2149e89547ca192d0a89ad47d7111f1468985295623e808750ab48c9f89b17628a0da2e889a8e1e450847c555f451c8115d22a3a847c972fc514650bf902528a0a021422268fa7a11a2444546120227c9531c2844dc89989206528a291a20c5185f93e51c4b93d10a53d4d08324d090a292d142594be94d0f22c44993d20236420449a7e89a66282908102989792c2a2840a82282528b108998e96869a9231a5ac69a6e1651755514d25a5244d9372ec25c5c88d11f1ac6c8b129a56c0be4ba265fc4d88724c0d325c5888147c3c8bb10621c34c9f061624a794d4848aa2e0a48fe5fa1e14645cd1)
(br 166
(k 8 27 0x4842d653a7e4249d95d1a250499853a622aab986995d56c4189b1652cc4f46387251417e644b9a8e8982fc31d434fca513f55c54c4cca0a2617706d0910969c5ac731a228e538472929b8be947242404688d92924c45d01ecb90ea8989f2f226c18412d3131c558b7ab610925cb305dace34c5594118e56c4da3a36444d4b16216613e89a4209ba123f9022622eca713717548458a9212d44c84a7e8b88b8b326e28a8993d53c50ca785907a4043982e45cd55122909652025f9452765749b90922e26c4248b9662424f85993717452a1e21e44c5c8a92964049e8a327e4846989b14e49857d371454fc6992127a18e22cb90c75e4548931462c45d9331b23443588314e53d23)
(k 8 28 0x408b914911f1492ca25ca394526eb58962428783922a05584729c8b0c22544890210347d09096acaae8c894a0b59474853d27643c5298926244c84a9e08e27aa795323aa08b595d13d43ca29132760e45294f282be97e26c07f474d78b2a3e53890afa5c4a09132ec2ac878e61654b44f57120227e8985fa62116be89b2422ec5d16527e47533043956918b38b8a26554b297d17e22658cb909b93644ca503c9532fd4708a9222855d098a124849f843a465484c565246a484083c8fe52c3985497e1569f8919720e44dca529c47413d425a72049d89ea822fa5c89ea8e25a918a4aba2268085c94959429ca947cc712123e4542588527e29447d0934422c4dc545412e24f422d1f29e29e8497d13747422c470ae9168797e344b3)))
(br 135
(k 7 26 0x7b0c605998951d092024c4525210495f442490a5ea18474bf2944759d14d25e5482d53125eb5854a6a14f07f424bf1525345892110e2e84251f55c4bc598a945417c3e88b1223444848f94f2024745f8a52d21fc319092cc2190a1523883a8a526a22ca6822c8a8f65383f1662c4399572e491818c7f16a14a808c54a4498474a484f4a729e3c81f936292628a69422c44249110914d29c9a8b217423e84ad221254a864a43b8710865d89f)
(br 171
(k 4 8 0x4f4bb0831dc42844c9f53c388898a73442c4d3)
(br 181
(k 8 32 0x15540c5391d2021c4bf0bf27c575850a190a9e8d113726ca988b0972cc4bd4708108b18a5449790929e484bb96311d29c23ea1a8e26e8095304b9b24f97e34c124b15d420447c8e9511371d4a797b0c540c1d48b05729c53c711372424bd472a607547c9f2fd8904ba26a6825ca49312ba4d4c19b120653ca18794bca288b2a22ea8e8b303163194f47c5391d2fd892f652c4c5b712121a44c8a88b246ce84b1a6534cface25e25e6c88b2125348e8a758449852497a6e51c22d4d08e5ec398a38be20c4b9032a62620c68f94b28a4344bc9708e4248a92311644ca68a723ab388194758415c9b0572cc7f0b32ec30aa18a122620c218372de19c8485d0e225c87)
(br 145
(k 4 11 0x852ac8992923a14cbb93710e20c50cbb)
(br 73
(k 1 1 0x113)
(br 67
(k 4 7 0xa713d2cc688ab1871dc52897)
(br 95
(br 148
(k 4 12 0x12e4189f23a26e2e901116202b88a7342226a9935)
(br 144
(k 6 18 0x11f12d2e4408688f25a4a48a914125e58c9e9b133a26c4f9611244583c94e23e428a3afe033a8e4f57511612c3c961102b890123a28e4d54d)
(k 8 28 0x248d151d1f22620d2d11f5049e896a6231ece94f28a0f23448984ba6a23ece8848c640d2f091098a5a2e9456844bd7f08fa5e40c969451715d55509aa5a344a59452064f45a99d2124f83652d4044d41744f96505d3652f0921fc5384b0ea09f3443a824b0225e89a820ba418a0aaa1474dd2d147282d0a2a23e172a389aa5a1e4ce9131023889a93717551d1d08f88f9492829aa5e4348991d09629db1048915296a391334225e8488fa0240ca289f23a42844c2129895150d4727a5249d8a725a4348e90158407d4d42e43c8912964f4a0a3e212364a595d2a2689032e2296a489eaee10627d1311f4052f09643453afa0f225a5c82eaae951276b2967282514cd98d2fe40d090a94743883ca6a2068089bac25284244251d28a4f4b1a8653c8094926a5f54d)))
(k 5 19 0xee4a47d18b344ab16a56c3282ea261ad2f077214459371661a2258258d10f64080594a10a174d3)))))))))))))))
(br 91
(br 108
(br 139
(br 131
(k 7 17 0x172a08890299765884784f942528a08a50772ec22cb12b4176b38893344b4448b50b146423d150e22145285f08e4083b8810de4bc549a622a15a5288125e23c6b12d0a12265d98a19a29a5da1a0d32e25694722a4c8a4866a6e44ca997329e56d29)
(k 8 28 0x334a38674b390d10243d4b28e2964394f2820592b4989352526682d49331421ca9534b58b14dc4f95709f15a2ae9a89f94a2de4dd8d31e2cebf8aba9e5648a88c94d0e21dc428a90fe21c4593713a8688f15715710252a1e1a6908515715244dd4717121e8d88c843d1910a4dcb288b1a64b4a08595348d972081464c511d4c459c992cc21e9ba5e58c1520ee4bc8793f0de11c3984f534a7a6e60ca983b13e5d823ab8a5a4dc16256ab249c988978bb23a5b437a822ae948235312323f8a2a9e484869472d622d1304c51326e978870be26e52c9689ba5e232898ee2263388b13146c44cb11a6264294b313151c1325993e23211e9aaae1768685989331561))
(br 134
(k 8 42 0x47537137296334b997d28644cc19710a22ac38a6626e4cd3511d59c4d426e5345990a44cad95929650ca89c50751942fd3528a26ed7a3a2869692322a4c8a191b53c34c564b7a3aab89b85fa9a2846295728653c66a022aaae8ac93529a27e164589190da4c43899512e2ac438892d65cc398932464d4328a32a646c0ad6d14d564a29512b61b92fd1335e136ab87b474508c52d434c6291a1432fc535330de234558a118a08b4cca188d162654a98ab2b68d95d24248c8989aa2a19aa78930ab2e43d95751c265611352764f8a68a68a116a46d1d11d132ad84c96653c468598a795b17248c9fa9aa3834cbf2a42cd6104854d53cc69a308d0bf2648aafe59cb98b527c276ab96111a5944ca0244d2709b11619a5ccc796b0e653c9f93b2ca564554a327c3288f1521c43b94711228422c4786d2e422c8d12631469a0e29a11e26c9d95120e4c48a9132d4535330fe27cbb)
(br 144
(k 8 28 0x6684b4752c4ae85c929294554c511a1a68a894a8a52c298bb10e8396115512911e459471421766295b04f95d41c428a32ce5fa9a1164a4588a946c294294aaa9a2ac4291528a21c9d92918a0b141c428c51465fa9226693827d2f4d453c5f97943c2fc0de4d9531a64fc5593b11e4cc8d8a90baa7a6213553ca397f2b25549489f2cc05da0e43c3588f314989552ce2b54d10709996d41c5592321e56cb3a9a21c9d94a2a441cd30c52fc5557910f57443cb34044c51d08b17e2345593b2524d44487310211e8782350f4c48e92314613114d41c5691621c9d8ab1464750110f14a59840a5e2ed431452aa1bc3895d10a252528568ee5d4439611562cc8ea2608b14d11227c752aa60c94844c4f962214bf10e3150709f204338838c52865543397515a5d88389993e4d4a914d075554698a946c27d2723a2cd41)
(br 137
(k 5 18 0x2fc2cc2ba328a5264a7899aae2022884c95648c939471761022952f14541c475194fc94875)
(br 89
(k 8 29 0x5e4b5a620ba96516b59cbd8a114a28266a7e28634ca2a6a8e8b2ab24ecc3a6e23aa889ba9611d5ac50cbf4b4504a1a2a13f136614b88732f6b5a5226eb091914311b11d5353722a4649a87329699852cb2a3a5649990122a15a9894749c27e23a8d93b2324a48a94b1014d53728eab8529295744fd4f1350992fc9f0ab852a525ccc89652b2a79552a251ca594322a29a214568552b25f93113249c4fc98a36404bc91d43c32a9a8a322a232a189d90e52cac852a0260c55899a4e24ea08aca524c549)
(k 8 26 0x9b97e53c2326993e16a49899a5a48c98834c26eb995b2025491e29a1a64f8a310e504b097e2326684f9723153505891d2fc2624f8de22816a988e62fc9b1331a653c8796711a294508ad2a62e51b08e83597e2c42f88d14a1143f9234fca98b9146a18294a295217e50cb18d30de94a0e06b20206909ea18d313e194998a190a28ca92fc5589304fa6a1d48785f23c34c810e62245289b14d334838a12643080a659ca18650ea4ec3693125221d3f2ba28c6994f25a454bf0f226c11922a46cc18b14d4a912648d0f19a12927cb29590a651caaa0e3148b0409524d48d8ad2c24b4ab85d856a0e4bc62a3220e29858a8606b1162846994726640a6e10721e4f94a2464bc548ad1424c462a0218549))))))
(br 99
(br 131
(br 128
(k 7 21 0x27e49c699510174814cc56a9226a2947522628a4c824d59574314999135342d49991327a59c4cd5d2a25085a885292a08a294d2a25249e8949a649ca08534999024645252912a528979274d4a1a5a2b218a30e50ca50aa94a508d34cc9e8b0a6a14249894aba9089992119a294499512264b4b195b2fe1169b95316f49cbc899ad62fea09af16a63d73)
(br 93
(k 7 17 0x12e25e9991319a4843c96d11a9484cc978cd2f69482ab2660c89a2e14d4a53d13b2a25254121a2a28a85cca92863146693f4d422a508cd29a2b4479ab14d1dca193d13e18aa0a5a1370b6978434530532044b8fe50c4683b1360dc238b527627ca5)
(k 8 27 0x2d4628851d45c98d0b23045497f2c628412e448790824844a89f19d13e2d4554852842d48108b16a2c96d09f5649e85a89f6c45bc9f93d2822f83798213e4d85a9520951d4cd4a40d317327ca110a4f4a193f4a4629651524ec2fe94b024348c971129514b68cd09b4d45ca9a06f28432a5094d27e5047517225825a5088511607c4d9730ae8989726a4349d84703083c8a61c47521a2ac10a5d4a693513e4349f8ea8b83a9160d25a93b2822a55509f12a3142588f16c44c772944bc4f89b0ca13e2c94510a15c3b84d0278ea34c45a2a142498528c213e13e899124641d50d0660698524ed5515622c2f89b21a1648c8652da5144092a3349908c845c8b014aa89683e0e4558711492244b5412765293d0414545a823ca50755644d896a8234c990a5284ad12f0fe5749e91512643453521115242a0845c931364bc8aa6a1429484287f1bc8d)))
(br 137
(br 150
(br 111
(k 5 13 0x2f215a2ed89262254499552e2132a6856ab227c358b9)
(br 151
(k 7 20 0xa504495a8b8b90398398fe0a6698cd2b4448508ce29a499292645643aa120952b4590de26e57426d4d0b223c569592e214a50ca12ce5d93d06912623c2386b10aa083b8bb11224ca086f16514c2846b1674cc4b89b8961644a89b24e4f4b592940422e379291a625cb38b908f2649f)
(k 8 28 0x5090d26226449835b2e23cb39511164f41854dc4d90d2ba4242f92928254cc38ab1a6abb1e2ec23c7f2862ce2ce23d1d040a9a529090de29aae88eab22ac54d2914d2ba2e4ac8852e6ab880a1a58c07f4dc9911205d0d31fd37294428a6a6661cb988aaa62acad1292a6564bb2420a112a698c28ca17cba95d2b2142a989b8d63144492909e1bc9395b3065b45d9632ae8b82b5275040dea693ebf8ac9091652b48e8932662122462b44386b2b62baaa84794a2ac378ea2ec49aae06515aaba2e29a5e57504d2022ed190791326688e8753040ca4c90918221252a821762b41c44ca0224d611611335c443454ca55045b5191821fc459272242664257f2ba1536249094a2ba8ca861571d44f8932e42948098a4f53f08e84ca820de529a71762a6564a094b45d571192fe94856484aae4a53712e27e4581369b8c133658c8088524625c6989f23c4999f2e615ca993d0a65044586f5ac14a9b9291fdaf)))
(br 171
(br 66
(k 7 24 0x5aa6e54cd799f28a51c918a08a09320d5a66c2aaa23a5a82954116ae6865141246868acb76136cb899891b0a2aca38d35342a4ad0ad45c2b561054ab248d1903586119ca396351424c9f4fc5052705aace554698ab11a45d2f12f37c5648096123227c6f88f2d65ecc192f24e9e833a2a1324bd29)
(br 111
(k 3 3 0x24627a978a1)
(br 147
(k 4 10 0x2ea1e47715651ca99171174a4a693d)
(k 8 33 0x75132c395d15a0772baaa8d32ac8ca6608e9325ccae93d21a4657f0f23345c85f1661ac23c5a9020a2548c79761323788e92a2fe2042fe9f98f0951329991e16a8c8aaa12266338bb0991445c96b24c2e48491a0de11e4644695d0ce2b57f31e2eca54dc153474bd95b2c69f90d11a5cc4b909156d789fb3e23a8a8505152121712aa3b94d4049e88d1a69789982245682f28631459a665584fc6f404d794b2e625ca991551c4bc9f14b27e8b8848c122e73cdf97f2da4f4cb97312e34c4f9af23a67c2f86f28654d2911d10109ba3ac495d145424698b9075555a91295646246f29a2664bc9f133112cb88bae658416a8e95a26e8a88e9972d6664d794b22e25cad9712a650cb9a8e29a654bc97b172664b59152124bc9495d4f429a29acba665848aa1a50897897850a126bd670de514a594328e54c8691d0be2022825e44fa3a0eec188ca8a61c5c83aa125845e4528a15746285ec6f434a1a7e4a523))))
(k 8 25 0x5344f827caa9270b51a64ca9a2544694535e302c785a93d09e51d4318f14d34c3791d5ac8a8b68d3294a1137504284df25e132189534534a912a989232964cc2151508529ab889faa611aae846a7a1328c84393329426629a9f94b22e49c8513e2ecc7a1a152534534b5172132aca122e2126b697522e27c569192d62a46999f1121195346909f58424c989191a6584ac8ca0caa289bb1e544d791547427c4bc932f6224b88b327a1dca195d4a4264938ad2aa6f84793f09b0ee8692713e2524c480a5e34c514ae91226214d7315a4f42f29f8d322e584c39514742aa9793725254c86927454534df28565)))
(br 79
(k 4 8 0x5b06096a4984304622445847)
(br 89
(k 8 21 0x16525249c2b95b27614d4cc4dca511d5049a9152320ce94894aba26e475090a549c468fe1434042b95b55c4c82fe4ca3a2023082f095164b99430b94f49091e0fe14a23cae91911aa69412ae4ec4c95a0794c4a493533e48459466a6e55c8a92935e26c55d1916f3051704d94725245d1d24e1362ac9492740456b1e26e23c9383d0961649d92d12645c4698a29a50c50c4c8b594b28242486967534595172a22d6504d32762ad1d09b28a4652913312d1fc988ab2822649d8de23aad812a84a5221c4254d02322c21d6115626e6989aaba56c5654107715a4ca021324644f48c93b474b589d8ca2ce33890ac25746093115756c5685712c2544dc8b212304c515751d3f)
(br 163
(k 2 3 0x17353523)
(br 139
(k 5 18 0x2620cd9732ea4797f534cf93f25e3353709fa9a25867047a665d89baa660cb18d3)
(br 155
(br 59
(k 8 30 0x278a890914a4fc5ed232c222ca5a9203aa7a554ba97b3128e93524e45427a9997b326465010610ea5d81783f42452d2909e56c424bd8cd2963369183c9765d56f09f91925252d335fd5709488493f5054968c5fc23c4cd3d12a334359292c24c493a7e5ec9794b2b616748c8ab46b285353d246334ad895149584ba83da5e22c4c8de12906f334b090d12a9f9772969693b17f14d2ce4f4bb26ab988c9852ba2529e93532e5ec9194d02b43f1accd0a1314ad895262554a5961176a981d41329fa3a478892524d421c4ca8227a4584c9726984086988e89908f4a53330e504564cd2a6132378caaea25297aae4ecb9b1e09b28221cb08c21364c84096f26221c532765cc3d8d32965d42ae9f87b1a65d50917c52cac88525e504ba96111222c6689312a25e4c899a5a5747f)
(br 71
(k 8 25 0x5a87905bd3327e3044ca963a8d307519452d19127404404a695b12c4752314305a93626444afe23a2151928224e9190e13222c9693b28252c84b3e11d25ab59430d623abc86f2925744584ca02424a0aea132b08aa83990e4b4a584752324c4593b07934c9982968ea8634c998d621216c358870bc55c4b59c2242988112e564a683ca322645900b50f54d4cd1d2ba4a49a8974f414a2145a92d2625550126a5149d9152ba12c69a5e08510126494a3223a9e884a5e1323285106b4ec4f475254b980ea8e9092842968ea5a5744ed2f14b45466d232920d65284b51d1324389d92a50429a4590a568534932762124a89715a27a508791571428e88e8a12529988e95d4b4bb)
(k 7 18 0x8e88e8be21c4a95d2929f9411232949a82053f11a498628c12469481990a14d474509291765a8194ab8ea0941985d1573341186110e23a49898a1a4c8a686722c474a084d46687e1a45294d2de2648692355c282474869314fc6524e27e4f52d1161ed010b508d4244f)))
(k 7 29 0x27a4da464cc1985695625a3596304c9091764849b2461ac308230ca2f83aa9611e5a826c338991ccb18998be428a5a921af4f46f1231fd431572aa498d34fc22a2524d9210a4a5248c969856ec4856112929a484c38c1152334989592ba4549e97116a8c8a4a6a2e446880932a18808a0a9249823c5046150c50d3109b1ac48d3d08f234ad1a62c6aba5e25e3b93b24e12125258c33ab61dd73))))))))
(br 105
(br 131
(k 8 19 0x12a2c409a5694a9684c88d12a3b88b8d215a42844840a42254a10ac9412b45b53f59459c90a6a25a9e84842b52d45c175350a11261a4379892c2214bca928a8484b122a16c4284288b294c097329e5943ba3211a4792921a1322fe2969793f2925042a8949494842c53505893522ccd05d52d45d3708b13414e505171172c5812a20952c45094d434750bfa5a16c3c84b45087926e434518ea2249510a114a5554284a90930b12aa90844a9223c6097915a12654829a9e1342043a8ad1dc12a909425045248513f2642848d09359501)
(br 151
(k 6 19 0x13d08ca92a79672ae4d416d2d26624c5093e29e568568a61ac9b90922e25a1424f93117223c5f89f8850c24f48c9150894244a95a1524645282f0b24545884b09e1a4948671351312d13152547)
(br 139
(br 137
(k 7 21 0x23a0b31475944b4ad4fcd589703e0bc3384648693a4a43887b1424f85096205f27c9bae6a6825a5993a2e42745895a2aa3a9af28a2d2448bfae611d4b42fa32266a5837a8e282939092522124644a97b36e614b395d27e43458a9eab88e84347553c4f97512a2784c89f81343b95a0d61dc851666042cc9f5fc4a54f0ad26e4590d0992e54d1fc05f2aa474770c1a5a598a516251d5705e19c3d9372d64844584f2521fd8f)
(k 8 23 0x5bc2c54f0a52fe8684fab24a42cd1d11d14c15a9b8d623a4a49093b25a58ca397f13e9f827ca74643344f83cace58ca394f159424948594794c4514a58589668c82cca4afe43899853a6e21c2e8cd0e25bc7510d2e42348e83c9662c42e95a13e2b2539651bc5542cd19484564b385fd1d15a0bca09272cc949312420454dd551655249a90d09658c548930ea3580a73357911d1d41329688d1425045495a9b8aa9622aaa492936e66c4f935276484b19474fd4d14f05291927e514848a79194d49496616c1dd550f624c5088927c4391d0a61ac27d6328e2b557))
(br 147
(k 8 26 0x43452535059d4913221c9d97940453d5b09f4b440537101434c68b2afe11e8eaae11253c428c12824a49ead610d55d531354fc4b45894127a2544297e15326a60a8e4c455d1324207a27e5094127655c4dd531654f43a86726a484a494f12351cb383aa262929888695511a48455d471420d258898a264a48e8a0a762649f0c293e96a9a27e1ac4789514e4f44c54922a27a909132b415227e8e94d0964d4bf18f27e9b8538ea27e8689494953c2646713559c184ad14d51d1b)
(br 144
(k 4 11 0x11927a4cd4d2aa474c78b5a5a44cad941)
(br 155
(k 8 29 0x2ae404478085096a68b288f264a0a3a5845f855c9944c988b38a12d68d8aba529f973276266a488988097e0984991529217899a8e5485ad1d1841262144a91b2625045f9494fc288a1276454ad05fc1528ea9a538a50258ee2021f9322aea0858ac253c4ccad4fc12d4911d3048d82c25391d2d62aa998a7a8a9f95d1460994712e5bc2b41e9192523f84691d2929a93b04c95a15a1e8d38b212c1fd4f2fc55c1cd1323cb30bf11a44c9695d2aa2548a8a523a26494a120b90815245881dc8c9494fc6cd132de4a4b32a257423ca511d4eca29475341784fd4d4d45fc7f14d24c4a85922c2fc46c1a44297e4549491d2ae598ce2ce554750aaa9a1592ce5fc668b1404124891824548c8a503b95914233460a7e23d1d29cc796f0588b34042151d22c14e19c9a8a309623c4b8b913aa68751622942c55525a1442997e4ed0d)
(k 6 19 0x4041a42644fa9a2e49ea5a5243a8591014342a86b2362764b5550994c42b680a5251c226a68a52324c422c7521a2551d0969322a4ad)))))))
(br 102
(br 150
(br 95
(k 6 24 0x27a485332862b4a38950ab47429855aa629cb383f0b601a49f4cc40a0e9a85c9532fe5e4ae8a710244cac85307e4045fc5b434564575354dc4352710d28c664ac89a1795347711d26a266949661664fd411192424fd2f)
(br 151
(k 6 22 0x3161ccb38b8a268b88390220ebf96109b56c45c535132c2298398628b144d3f1674dca38930b915a2264f94711c51824caaa2e9089fa02226a093d24612a59543)
(k 8 31 0x26e59a2e504c19270a728c10d22e2ed4b41c3788b2024c49e94728227a9393e58c45c41c5e54d14d4a57f2b25049aa660de49c9b246129059a6e4645589724e08aa5a9a56ca2a2e48d131270992320a72628b8b914a474a896126a4f8c52aa13e949631764054d54c4342fe28d0727c9491328251daf086852c4bace8c9af2da113435412765151717612eb1886ab61669a9231462fe498ada8e5849e955202ab88389aa66504a590126258c499532264dc8b8b363c2c49b88c9792662e4b1a9a5ac628bc96629a528c3859a6eac8bc91940422e899022f2948409372262c56d1754f44653500deaba328bab62aa1768395622655d67089a321769491d0692cca592a2b2869311570dea09270b129a4c4ae9351260cc239570ce52c5d8b314d4dc56941584585234fc8d89489b8852522e4869234fc4349928e505430839434a429444a3251c45cb914333e9a858ac22625991b23a50521)))
(br 157
(k 8 27 0x21a11754c3991b2825fcb79671534353730658c535212660a5162a695109a204bf9551354c48e92911755c869412022fc939332cc2ba5990f2ae45c868b51322ce999634fc2022024e96643c8b88912a264519822ae1cc998b611943c4c8852822d42da860b90ad2cd3102d54d2c287a324a4ab9212024cca093d21a59c931311191628b8b528255486858ac216680890a7a4a44488b13229a9393e26e53d2f099a6a15927c9ba322b4b19432364bc45d4d27a0a192a1bd354a4434bf28e40507)
(br 144
(k 2 2 0x4c446517)
(br 69
(k 7 21 0xb081312cd374fc4354113221aa786713348c5682fd3f27c2cc9302cc8528658d3f0ea2244ca522528384c92a20e23a989631262b48994512927c9382152915a53cbc8b92826154d10721c4745345c2b47f0b3575651374644dd35)
(br 171
(k 8 25 0x4f89994f24e5fca38ab0d68991b1022269f8ad1454644cd6f1464048794307911d3044090d1722244c8752de4a456a6e166584569450474645a88913e1668688ba264a844d1d48c4644da5e09f33253cb325e5045aa7a2a64049e827a663143a8bb16a27ca59932c6264a397326a0bca6e5989f2ba5acb18b513d56d0f24611d54ccd8473662042d89715652c5a99326626c5d96128e5cd0d0a0a6654c5c9612a252ca28b313f464919012524f513059a3a282999932c654cb989715652c8d92313f4d4c7ace21e13e59ade22e44d2f24c28c1568e89991b504cd94529a60cad92926a9f8670a349c4cc4cd1353cb185fc731264f88b95a13f21a8ba8e26e5cc9397929e164628ada2e87843d354f42aa948594bc1d44389f25e4648788d25229d010428c515a4d4aa8a52b627d3f28e5cca58998de49cb794f17922e294bf95526e11aa795d0a5404388ad43c27cb92cc77)
(k 8 31 0x52c4c50f02053328a52d1733249cc295d1731fcb78b92364f42aa989332825fc89a7e166b0aca0b327cbf12953c45d19053a1e9a807743d3112a8b845d0f2cc4c403fa524fc8145caa8598b253cb89855344a53d1291a4204c10da22e4a89fb525644496117221e5543b9294d45faca0b545d194dc58c12627d3144c5192317e4cd2f10f01e4a72cc569612b22256516a2549793340447487a8611b4a50702ca554992969b95928a2d44f90a2c4b091924e4d48388e8932ea5ac528b12325a4ac95d296514939352fe1fc5d89f45d0d))))))
(br 98
(br 128
(k 8 33 0x4b4a184a936154398650a62d54905924cb11be2ec308a309aa9260839049c8d9652da5549890f524a29132f24592127628c5d89708b26a968459be3c85a8e206a4e841d592344ed6910d21409b5a4ac92d17e34a8214146c9383496224e9a8b5ab22d28992112643c214a72cc29e2d45193f2c4a108114d22c499330d2564609132861352549d8a6a9e838879664dc2cd571211572cd271334bc4fd4109337c5aa520b11a4948711292ec898bf25e2529089713b37c25c29d290d623c2e8610d2508a329414a458b290a4ecab90f042a42a781e4838654d4a68d22429789688520e43c9786129a6082c50f26641c5f95729e2544089d1763049194e2d51910d24e43cba853a422428d89094241c41c868932c25d829c5287b11ea69270ba594bf09d4bc2ec529331214a49792a11a4285993729e41c9388b5043a84a87937c1e4a31352d4770a512a4a509)
(br 135
(k 8 24 0x5e49f9370ea2e493a7a14b514c0a322845f9432460b14840852cc534aa9272961c4b89832fe34a7a5145cd574a4534a153c28c58894a42ae96b052d194a49d92124e46c9796d2aa8b8408952ca4fc5351725e9888ba2a2324a4b5052d1717214eb98479624f4a994f4dc9183f0e618229ea69270c129a9494726222e8d84e87e12622d5d12e28cb304aa76a184a8772fc55c8c89a22e0d2a18bf0ee48c5c87316c2e449a429a8166a6a3246c5f96311922c5188c92a0c4a182ec8b88f2364dd192862d89709a48c5092f29406929659a524dd09)
(br 88
(k 6 24 0x9550c8b88126e2aa9992322625a5285f9662244682191e55c9789693628e5081d52d1424b850c8b5844983a9be1cc5189392d27a44cc1)
(br 89
(k 4 11 0x292294268a312e1642fd2d10a55c84893)
(k 8 23 0x2ae27e869430a522650cbf1be4bc24ca192a14a5189a94717e44c3989310a2342f8485552461cd2714255c51c9187353c1845f8a71074848494612a47810c49aaa29c29d4d2621948c90d0ee0e22985f0a153caba2e1262148112928e5a84a9174bc51cdf135304750309291561042e8872e623ca2a0e12d0be9a86114614f2aa9a94927a28ca193b14225d2f2544d53104aa5a25a498aeb024ec40849ace55ca493145c8484fca19752a6296bf8a64f49883310e1cc5194929c48c27e5a9261cc5185f0409312aa1cca3a6a539094dc2ae0aa4092d2621268c82994a1024da2e17c204612128984648b90229ca49552c250c9893d11744c5187e06944c9084dc814bc2c8898da4d49d93d24629c399431463782051737c29c26e49a2e2668389d8be146379431172a629cbf8a31129685384a91a60846959102368249be22e5345593b07e17c479710da164a1434bb)))))
(br 95
(br 150
(k 8 27 0xe251c9d202504588ad23a17454c990b144c528588908ad2748105b2aa5149894108644c3f8a52cea6811e458839132baaa98b4fcb39312964ec9f1212ce09d27d41136294a393723a2e48503a96741ca992e2f29384f89b0f65ec849434bc13528645a0e2649387e1342829084042993d22699a5e1ec9b8ee26a6f84293129251c3d89a943254c10b914a4249891d26e3044c94609913550c750a528c938771712ce5244b93324ea98c110a4044fd610a537c28e6fab209937d1306fa8e41ca198d3065c49d9135040b61a44b88114e564529272768393e868808808258d610a4d98225c9b85508e9623291508b5541748f1561823f84292a28c214a50991dc13f60c4fd41404b293a0d2135226474a2895304ae8711024c87714a26c518970ae59c5346b28e0fc9f11914327e4c8a29620fc5295a2ca2aa2b51325250ca3915424b3)
(br 157
(k 8 24 0x8693f53421d430771ec4050729ea988c8215492a48e93528c4bd2104546b23abf8c10ce13c9894712e53c54d074cc308588998464a8274811464bc548ad2ac5245188910a84829e54caa94714629a6a2c4a095121229a9f890a6612a948b1a2a0a69388086941c1d47710f46c13f47498947534908a6a6641cae94f2324548d834a862250d10a4584847727c1324cc9e9092624649486927427d4105cd1d714ae90929e548950a513a5684296d13a6089f8ae1414749e9090c24a44d14d23a4a48785709a23abf89526a56c6082951b4dd010a0a364d44251d6bc27aa09372325889a843d1914a434bf955202574a0933535830ad4544848c91d2824245692950cb3)
(br 164
(k 8 31 0x1be0675044597127a4c4328b126a4248c93a2245a8c125e0a6a422128d8652745a8534672c42ac890c121c295532624bc8aa8e1822052905358c25220442a022946092a2e45044a45a94105e998558b304c2a83490e58c14a348a6166589520b3094966a68d2258428a696516a8092925e464b18a0a42252aa8b9034a52214a916423659a8614a0654a48a94310a294b325e16650c8143c29a50c559712022742ea1a3a8908b121a252528b50ce1624cc2e8c11d412a295012cc26c40449cb31be2d529172428534b0a9e5acae8872da4543d88f172224b188514a1d45aa1e0754349091922a4a4848a950c430548b32044a88b162568409291621161d442821a625c48c83da5e0d25a85a8b31dc848a722a9993e12a2d4989632ba46c8790914e224b08df0be22c50449d0d1664244589513e1642f90a304a3)
(k 8 31 0x5289ea6641c978df1333044b87b13d50c5a89d0a544c274598ce23ab185491d5c41324fc9e86d0822d43b8970f62ac1acb34744eaa607f2644b8be14a07e54a1e08094520e50ca097134a869324244590f28c0d659963146166a98b507a44c3088926c23a8689b13a4a849d0d2864f49490725e43c1ac1fcb34fcb589512e37c4e8b514e438528459323a8554771165c8ad01668687949c949672f22b454a9a28cb892f2c652c5a90928a4748a91921e16c3d90720215c4d89491229c9f))))
(br 134
(k 7 22 0x4fcab91928a2d444951474b883fa8e11d14650ca693b0ce9b94928e9a89193e1014dd7909957423c5953f20210a4a94914228c9694e29aa7827644a3aa08b88cca6a24e5a89312a16c8d919282474b1059844a264f85331e2ac11ca591e2fe37856d4723a9f81bc9f5bc22449d4753c56c56d1d22653c9689d2624d8a997f4dc8da2e1264744cd371374d4a18a72ec4b45896f29e5fc9b8650aa2d44385fc6917613e49a2e2844291b24e838df)
(br 139
(k 8 24 0x332b988b0ca5042395327e07a998592369b89f0ad926664999352ba0ca9b89d2e260ca09660caa38a68ea11eb18a68b0a6613c3793f10e54cac9762c221c9f82cd0f0795cca393331e2c2bf83face2ed37079166ab85996728e0ea4792a09f5cc8788913623cb09622ae56c599095242a4a12365382151953c2f2998a0935132498a104f942948b3aa6838938b492d0792cd592ba5142cca292a26cb193f11d54c56453a6626ac18aca9e46d3107311926e4995721e53d2f0a294f27e654ba8b5232a5817c9fa9663d1d24e4bc5853108517f51d3714111653d631731421985351d2ac13e2ac931422522a8652ec11c4f97328e12a8e8b52c513)
(br 154
(k 7 20 0x34a0e4fc9189525e13f25e4f9231729691b12325a9384f93f2cc1a498a8e1374b51d15b58c6f820229a2cca298b112949535248e91b10e4bc3598713250c5a8d28784780fe4aa4641c9883396652c9da7e5044fc9f2c62469794717608f16a55ca713e8788ca6637c93)
(k 8 29 0x15951493524b10d2194989652122145582584289e91b2ae8793128a58c8392f26637d492860b288552497889072174519132a50112f28424c9b91a28a4bc4f4b31beb8a52292a38478a7142174bb0a7166424588bb50410a8793214e26e59ace2fe9682cc4bd2920e37d490ceae8b50ea21e0b3232574838422862cc4b4a437c87a9a1074a43d046a02328a7a7610f514590b31be4cc4053b2865b4a69622464c42ca284691125d5011012546f9095244f45893151c10f19c9991324e599022d43a8918538e64ec9992f2ce46457449a0e1572b668ce19af2765fcb594b4a4b38932ba4cc8c96644c59d0927c51c9490750420e549132324ec4a86109f424bb09f20e44c4f52315925425e89ae22ac535370b34a4a38bb28696a7e2fe4dc27a5482124390a4a45954b11a07e464a29522ae2a4951629b8ab0b313614c8b09b4b4a093b1232a6938894fc28a998892528989f0ea2d51d))))))))))
(br 85
(br 111
(k 8 34 0x23e688952ca1cc4d88526447ca511f2ec564490bf4848a9230a54a42c4688990a929417e3a8b111250498a862424293322a176948732463483491a23eab846a761124091713e2b414c5f88712a1320e65392726224e968872ae2ec9e9231a42645f2a614a4d85391a55429c9f1312825688a87e26a2689496521a1bc2e8992624f4ab88d03894a1f4a688151caa89f2462548509523e9d85d9012a4c70136a1a025c4a385f14e1b42e87d0872ec6885d8aa19cc722a554b181a234a6a4a8349521024f85f9061021f8a30811342a4224c722a5c4aa89f0872b4ac87f27a28c4a90a14ea68254bf2442fc9d52408b2548388089b294a398e23c4e883146244568b11524989a829c2048327e9a89113a224692f248c3455927a26c428a92524bc24c9914a28c5896a0a7234418a512e4c48b89f1325c82948113224c31c7524618e5d89d21a22ca389113e18e538ad1522545188311e2e4a1)
(br 131
(br 128
(br 104
(k 8 28 0x198c70bf11c3a8632ca116418872a644c3b8d31132e634c438fe12a4984b4931f434c5915214a4e9431212861026994125e27c4788747c23e5294614a2325f99a22629c6696d07228c2e9822ba4ec8d0ac99a0fca393b18224c4795d2b42941fc7b09534c418a911227c498a70c747c1a8ad28221c2663491e274518c152420423c4394329624c638c114e9a85923624e9493313523247d2f12a334898a92d46244a4ba9330ba47c4a5214d4a88b2a8212a4996116d3045689da9a554bb)
(k 8 27 0xa90a925a29cc513a9a94d1262142042049d0a7214498a90d22f6588429121752105d10a28ca691f52453458af20a3484628a92940e69a84794646ca693f26644ca9a9e18ab2829c4a4c5254a69510da17e549761162fc164890fa2ec898970e653d410691762742745b23e28c9f11f23428c348429524c8a294214e56854854a7e5a85081c96d0ea4c8530c221ca28b994e3145a87d0b9ada44c4391651c4998209d1422a51f2f25cca994b12651c4393d25a4cca0889162594254a710a5243f89915a6989682c94e574162102284c5484a993b2aa30452a5214eb28b53342042e8a11525745683789a8be29247d5913e2145692a26ab285bd3552c1fd272f250425a4a5332f23052f04089515a22c608ba5a89989523e17c539321422954d097a8a554a995d2664844bd29069a9a504949434b459c4f95328a63d7312a898408a126a9e85544a4c515a969530595248f97e08114a94933334c7))
(br 163
(br 134
(k 8 38 0x3444cc2cea894128a554bf96d2f252c59d7310a5d4215492b2969691331168d8a696948420c9f2fc4cca1014c8b4cca72f613e8b87718f28627c6f0bf2765a55f053286518418a313e4383f926242a982da20cb99594b49098b04627cbf0862e6299cf1496bc4686f2f654ca68a131e1dc8b91b27628c49b6e2661b8bf9532364cd570d153c18c62866a9e4b88d92d292534668932ea52c908872b256d3f08b14128653c628d127610660ae606350c971264fd1f)
(k 8 29 0x23e628d30693345a85697213ab789aa9e24247c33a7e4ec165331212145656115d4bc2e4990952e253c4fd352768d85fca71264cca18a3172264c108926a0a53447f07f28ca2844ae626467cb11216dc344672b217429c951735ec345652de4fc4293b2a65f8688bb2a41629086710a25a5f8b517628c6093e0a0a5aba94529e3346288513e5846092f2ca2d4aca7a12f17e27d35266214b09591521352fc99242142588d34542942947f052a424fcbf13e264428c51734d427d4f2da2d4b29571215149d850a7aa68205211222b4588b51460593149d93d14650d591322542649093b2d26689f2a62a4a492e0be27c8a8d12da4fc9e8cd2c24ecab965182264a691a28227d13))
(br 170
(br 82
(k 7 29 0x4fd3328654c2ba4a4b785e1ec47c9314e1223f890a7e2ba4c8bf8948c24ec939532fc2fc3fa26075264448de6384a90e23c4e8a301dc755744e8553340e69487f19a4fc2907546c0fa4c85385e4b8638970d262814c3b98e25c508a711e458668b2921282624a698e5685f95221a60c508931465449692928644c8b895116418688cd0cd21cb506707107f11c4cc8997e6381b90e2525a8a70a8a522a42912925c45cad0bf28cbb)
(k 8 29 0xce8388d21241423a8a70fe21c284b98b52ba54c538870fe498970c72241d48527a1a29a91b13a2a40ea688a92fc5183788f96a66a523124884a89d0725144886707105217e1bcb394b27e54c8990d282ae866aae28c7505f95325e20c9493e1d48985d146228a110a252142aca2a12a44c930892d42525f92d0c61dc8b9151465051b0cd25c990ce855068ae62fcde8cd1d447d5d4a45349107e19a4b8a923690831c4f89b10e23cb98851061a2312575871d41c8bf0bf1a24e89709f0ea448a90bf46ca8a524357d0c71265686889522617c568970721bc47856922274868a910e69853c5051f266224bca1a5142a896a420aa5494904d0e45688691f08a116a08a917447cbb10d2d447c96a2e14e698274bf2548a83794224cb10968066448e228c668951d41c84a8692840fa3a8670e22e89d4a4174b1152454c5))
(br 184
(br 93
(k 7 22 0x99a32084518489a22e4448a107722624c9991514647c50921234564b125215214f19a4bd3534429d1727a28a2c4468cd1722850d0a91a24f51330461cbe88a8a310d47c97a6a4f4284c10834fc2926889119a2845ca5a11e4fc4392614f4a51312956444c4788329e8b88b840a5a4544551327a9982a8a88c14a48d2c225aa68a0866a5a9089483398a4b827c8997e334b11742045a8770c2254688b911a464ad)
(k 8 32 0x7d2a64844599a2549e93f0a72043786725e0c72644283a92a99850a2621c31c5091f11a1dc2e4cd17447818c9912a214bf0c72242e48312e17e5481a4752d419a264548d22844b96228c0de0ea27668a6a2045484f94e1541d4952422241524353313e08cbc941242454b10b123e1f97e10d1d41fc5d1124f4a99212266389a96a25a14616d35242254cd1412143348d1424883a8b110a284d30b10ea27647c28d2d27a534baab2254428a691a22a688b51725689484a90a5d4a08a91752d4154b92c216a2854d0855640d28c92922a2d4909620813349a8a322a504548831722c48d1a6be825cb911e21c4a8a31521225a8b11064a4930a112925a28c8909929c4ec8d09a184434b116a15a28d1f0aca3e334a594512945c97842a5a28ca1894a2641859428d354b45a8d11d42d49696526a9e91b126608c5))
(br 93
(k 8 24 0x5d28233a1f495096a825cca593b2da53c9e855342284592322968f846a9a2ea86847d412de534af9612ce4f4c197d29e44c499170534bc5185397e6288c94f2e647cb393b14e4f4a590d14d174b508304719a29c7f0628d22e62d97e0fe5494f0c747ca50c58ba3164b89f98e2b46083497e27c20c29b461210694b4869150fe1d4469061dc3185b60c4bd93029a5a0ee4198b28c0a63bae612927e5652d29e11eb9a2617311e9489f27a29c868a328425c3b8a70a31fca50a0aae53c9da3ecd84d4c11522fe5f86312e27c23d1717317e8f8a122a2545a96211714931c68a522d48f846999142908c512945424c58a5a1515744b9491222e4148ad0a9274a505494a86b1a14a564174c721a4b543)
(k 8 36 0x9692129a11e2fc4b92f18e21c9d8cd2ba2844a94a25a5044b42642384a912699332a628c28cbf2261322c95a0a51a654d6753444c6691a09926647cb985f276638a722e344348a910e5242982f9a654c518952845748f94d2f217e668a913a28d290fa26644c6f0c0a4214e94a7a1022b4509062b2868698cd10a5c894896885564be8ae9422522a9750fa434c10948cd29649c9d9b310a1749f3424f427d4d10d31c3088914a5aafe02686390a568950a53343e86f16a4345c8750750fa294995fc910689723049318a1264844b57f2522445485512a314b103a98e8a935))))))
(br 99
(br 96
(k 8 26 0x49828aa685324e57c9a88cace8e96614214d1f0f60ce14c8b0a150c55c8905326ab084493211f2241a8a11322f88d0808810fe2ae3394311a5853f26c4f42251327c44c265014bc2045a83f91a48cac94913623e2a8852b457427a40a8e62824cae90918a284aca3e1bc5687f0392344f9012924c444d2913d59440d350f6534978ea29c18c4c533097a66b387d17f43456d3b0992cc4bd031035cc898a2a3e14e2064ec3e9322249489b25ea184f8a291656822547314bf)
(br 86
(br 166
(k 7 30 0x40484825e48d1313e56caa8bfab2968d0a322cc42897abe286a99471fc3093d089a7e295812e640c9d88c9092065d8aa90955c4f4a72422261d4cb85f14e8b84ca4e25a4249d92f2262fcca891aca284a29552429882847f14e4bc8d12110129549)
(k 8 25 0x10108f9124fd211424ec999150cd4c42e88703f11f2fd130cd17e44c8a93b10a2843511f27e1850914712147c50a7a08fa3a51c50a7a454529492424ec4fd535641fc47509115504b303a88944d570992924f49b08184d2ae9684a86127e8f8a39571224cc38a7a1548a93b133284a48be08fa7a44c810724c49993b0b5174c7967242524ae92d11f294a991546456440444c1fca5292405591dc1a9210c24f42864c5092aa40447c1dccd0ba5c49f9550b250c1f9011224c8bc87316a27c4b89108e5544da062b29e88511f52490a8201f5642c9312465c44a8b527a4545da3217e077202254a507711c14a96ace5551f2421328c97127a44a5e03e2264d8898fe8b845d2d2424c46988949c50c4f51f0be214309570ea26c5d8a712a27c8d))
(k 7 20 0x6888f819ca51a21a52d25220644d55147334345152123b8b290158428247d4726a4ed3107746450444d47141554998969010e43d9190592248a97e0851d45083b23225c46a86091ace5649a93129649c99903286808e623e0e25f9222324042153114217e8195726c44c14240c9b1d49f)))
(br 95
(br 151
(br 148
(k 5 15 0x872324f49894f282b194927e106c193318349c0fa3ba262924f943)
(br 147
(k 6 19 0x2b24c8d126a292a38b108544c52933002cd159cbd93f0d112d4d48315527a1829a8c514f132554b496f27e9892d40c1828193614162c99afe14c4d448ab62b28989a89928a304b11491ed0122a20236521)
(k 8 29 0x344990fe214a4858c58d991728f98328c23c911824245681469694b12268921212809930914cc3440f6484c99a31365858711e53c28d014d4589330671bc0f81c86e4244293e13359d3f1354f44385052d2622449d909077484439651628d89a86c93268cbb8872662c43453b45429471443931344d08d918a29e23e0ee9686c9464f44b54959c8d87b18221d3516709ea6a294989a258d6513f26664c319af0ee1ed591331321bc3d87f18258a320909a25189a92115a2644494529e2149e965282b393b0ad10a8a88490ea184b4d122a1b2a088544c15a28a809872aa58ca59430a5a5ac18b388e282b88528ae8f93d29a2425846294d2864f4b10cca9e9aa0628e1464eca38492868f9132ba11e9f84ca320dc265150a526a9084051b2b247ca29432664f48c88fa824844d45917626648ace1090aa4fc2c89f1dd031032c4a9)))
(br 143
(k 8 25 0x2cc2eca38853048089f12a141304555352c420d951720831ec218c113e40c898ea04a902a19460d14d4969215dc1a29aace13546c8f037aaa93817224451a8e90901262464448c110a2424a9032ca27c849272b42b4908a3564286518ae24e2c6a38a703aa6a29c8488b276a194515a5649908313249cc794710a2b4808ee09e4fc4386709921a1669a8a729e4ec4353f14965c848ad46c47886ace2ca939190a729e5cc908d123256caf9512c66ad0110d5642b4bb294242808a727e5dc58cc117627d291091a215a538a51324351d)
(k 8 22 0x28e14f2a68da924345393311b4742149f13d56446c9d85b4d42925049a94f28e8d9592ca4cc2d9a210d5fc8e92d236a68a684ca8e4a43b8912aa585310d111b524a688ea7a434c989f28c162a48a52b44f52114d44c44c5050127a14753443494a5a2148991d304c78a6aca10a4b49493550c1668c94a14126a5646728663c13e6094e23caa8608ea254529321021324e8bb27a3b8a68a88a3a022ce90a762129892927a0eead919068ace29c8495b2425049393d2624a54917d53c276529291166cc4d9412424c49e853afaa985945316c525431472ba9a89db1e8da7e1412669f8a08d15f4b88adb4263ca4851d274d44fcb109fa8eb095d18f53c49d292b25dc4d42b5275344d5192266c818253a3209aa326085d0e22642b885122555432822944b567060a86564a9a3a2fe4744fc51a6a244cd860902294c695549c4647708148503)))
(br 139
(br 75
(k 6 22 0x9f0fe066a264848a861212224ad16240c5ca5e46c2b44c86f17247cb31360ad57cb08a70fa2545488126a294278891361fc37a3a15aa485ca1a28e6283191e0ee5d84c84a8cd2b4458d328e474868c508f2ccd9)
(br 176
(k 6 20 0x5984e92d0ee89853cb9a6a2749087b2c428a4f84f90a4bc10971464424a4893132568912aa1826891512a1663051b0a726a5c844c9f15a5d8599b2236628a5)
(k 8 27 0x4485f12953c51d0d1a21a29a8cd0d12cc4349b07110a40c4d93b1668c899976056a3251cb3145165285131132d44a4304b311e4285f4c11723449b02ea265f5550c15241a5351134354d034d4f55c3350310a3781d4cd1422c43993b2921fca7844cc15f4274304b168447d350b915a23e6088924227458a062524c59317608f40c4c9b208f13547c631026885688112a1f4378d134c145142204c144c44842afa4d45894927640c831194cd2f0a523629e4c89f8668408d116652c5e48c95d5cc475291355a45d833a06102428b947c21c338b11024faae0ac2ccba95b28a49c9994b2ceaf87f1190ad47c8492728ea78439351ecc9843a366082364c8d11766692911b4744685992647c3488127e988102ab87f055c8724c4f2666092717223452825a8186917246cb15344c9311224784d5314842b4688c5254a7)))
(br 137
(k 5 13 0x1820e69f97d0de594424808b926228c86ab21dc9484e96649c4b921)
(br 143
(br 75
(k 5 15 0x11b1721ec6985d0e21664c8d914612915a6695b4bc34c8f15240c5d91d)
(br 63
(k 6 24 0x8b33452887252274588a91764d45987110a14e5142c55909f4d42183f0f617c339231266085891e59c6c8609a615c3b85d146172154429291623046988724697927)
(br 79
(k 8 25 0x2d40ea4bc8c8539a228c08f62d031064485393aab9821323b85c9b24840ce25e6087d1d46c91d3341350fc5aaae25e3483e99a284b98771b249c90a520ba59820c1550308f1a45488193a24429c890ba17c5989955c4587d14218c6c9551725886892a20613d206245351625048483b4bc398a70a75cc319a32ec27a53c979822cc2e97312a4843b8d91462248505a90328eab9450ba214598b90c63644a86899a5542d499116484ad028c5f19a2cc53aae1dcd3)
(k 8 26 0x8b3345d86113a244478b92aa68855d191665148088515a1125d90926249c40c1d5092d22244581d1192c51d0934a41264395926a2749e9a311e13c4082b1422d40e8448030ce4044581d102349a22e4c10cd2944686088528e5d4c19630f62b51b11b14a23c62842a522ec44a4211b334d308108e89d4642c4891a22ecc110a2e43b81a8ea2349095914a8681d4c101ccb923a2b4d12066688514a1dc409322363149195928e2348e87313a3344287b17626495))))
(k 6 22 0x4f45890125a2243b8af93f29e0e4bf95518a234528b958427cab90e2542026091e16a23cd110d1ec554ad0b0a9e2cea6a062ce2fe8e91b14a21440cad2a6b9881881967434991470875349a88da5298921))))))))
(br 111
(k 7 26 0x26a23e2a4c182694654c999230e625a3185f8ce22656850c8b1464ba4226c5d844ca392d08758c1897e4cc9186f2a623e4c8731364544492a26ab98909732a64985f96a1165095707315224c48895246408b908b4ec4f917)
(br 95
(br 131
(br 108
(k 7 24 0xd44593e0dcc884501aa421fc1f94712254ca48a90421246f0c22d629894af613327c5d0d317d1021242286531e51d3343420c20d4d2a617426d3f28e50c8996a0488c24a95129a5d42595524263c435591334fc245870a68eabc8550ca4a4a083187512a1bc9f22a13e5a8ce2f62424f95a12a0ba4cd450725345a92f22654c4b5152824a499)
(k 8 26 0x16b2ce24e06314e868459a60ed6b3065349489a0962780ad1348921a9096118223e2e94d2024549482e50d4d54101ec8329d7b1211a650c609550ba294ac94d2524d4379834fc1353b08b13649c990671352649f04f9062022ec6321a294a90a908b1271521f9065a84d50d1724a53308908e8995312a05d05aa4ea69592324d4b8a1a4bc9489a9761d4635470bda922245386740451c5d86330420c4786327c89827c4914d4cc44a4210222c1bd0d13a1b4628528d313a3e89992a0ea14cbd97125221c9a93f29c22cc14b44cc2c29aa324bc4d529286202a086a1360c61fc8b0ca254379131a654c5a84cc150ba5493210614e20c4918227c478b508317434c990831822ec908a928e13c20c9950c2543e8a191658c6347c69))
(br 96
(k 8 23 0x1710ac8b8a1a968b0a3a2a420d1b12d13746d470674cc4cd2f1774a45b08744c19cb309f0874349e95f28e44c118b311c19d4f08743c4ec4f96f2be53cc391308e2cc5394721e1f815234c874dc2594f13e20c8993314e2cd7314749c292809290a4a4e5353510d4ec4053d13b2ba54ca785931a5c486a8a50c20254a5e14f4fd6309f2ec5245252943c2368692f0d418c5510d2d42d51d09f44c22c751a418a2588717128a11b58ca79514d50d0874bc34c4184b2544347b10d11c254598a72ce34c6709aa361068687e26a4f856a4e8f83a93304f94e9a93b2be53c29d3716723ab682b2b3a329686528227659c4194d0ca1844388093229c29c6b2f25043e8b549c23a9a9374340b6439592d28f89b92721e29cc513d29a1f4a09274bd03)
(br 141
(k 7 21 0x4ec6c96a26c2994f26e4b4a084b91630e286a3843a6e3d8d326610e598282598970fe4bc3d8c196a4785329e51c69a4e2925380d921ca68b30de8689723c2e84f14e0fc3688b19c5544cc5489d21e1151bcb32761f45ca6a0da10e5496a09722c7513b11f1a422c3f8a9434538b32549911911d1b28693327a4fd5304584592e3d98714e434999612a60f6878b327e59d21022c5b1b24bc968d310e2cd210626448e8459124cc4c85d102454ad)
(k 8 20 0x4b42453f1451991b29a9321328785aa7a27a25d3308f2aaa09290d91528a81f4438974648191f0de5052106734c14f16abb8d31b261c5d86721e3189f1ec8988a89e94125a818d32269b88188192e2384184793d40c969152525543d847a7622abf94d2b644c698d949c25a8fa8e0f627ea2865147554a08970a4a7a938365452aa9b887a2a20648430a5e27e50ca709691653c4c90328a4bc2e5592024749f88194e28a3289f47c1841e49710e2244f94a11f10e51c408a525e4dd430439165993324e29c4f92a5690d))))
(br 105
(br 92
(k 5 19 0x12e5691741caa8750a61ec9f86d26a174ab89907b4342cd1b24e12e3792f)
(k 8 29 0xbe0869370ea51d570ca3497f12a539824f489856a361325093b1b215a4644d49f24c26e29c6c95a2044a8a926a4349704a816d1709a93e13e4c9171170ea4a8c0a8a1344d44d48312622491a52538a2a260d224c6b0a712d05c939410fa1d49186b27a46d670a71268689a81f94e2b44689509a59aae608868fe294aa88b47c0a72c657c339472325fcad8632a62b43f2264dcb5875304a69610fe21c9d8a11b251827c2324fa3e8b9150a61ac9b9214bc2c653ca70c11c924c458b30c68f9550c15344893b14244c2e92f314264305170a62b44987f2aa584a687d0d621c508c526e46c7b06288b9161aca990d1222543492e12622e232909711754346710d3342b296ac221ca703f10e418869520ce3f814ca11521a44985f0fe2243e8831ec2424595a4fc4c949101080a524d4ac9470c6504a913545c3a84d15a4345198236507))
(br 76
(k 5 17 0x28227d1f11740c968311262b24a84aa3a0da25453043a1e4b49b0a7134c12aa45456897)
(br 93
(br 161
(k 5 19 0x12cd931e1ec3189992e1a49a86c9520fd0719a57410d41c319b25a86f15a54c59903)
(k 8 27 0x17530424c9521a1ec4695345c9e8b91425cc308831364dc21a45c238830c64f4968548ca1d4c11461eca78ab92a174a69210338fa26c6088f27c1f4a1096a2e4ba0e02e64f91709f434548fa1144b8ba0fe309550928388313612e12c531172be26c9f92f0fe464ae8650be3182989f02d91e20c4b91d26a46496a2e19c11ca30fe1847b13310d45cbe941152050897175172324784188a28c1fc6106326c9a82a5074dd611330499531f4484a3136554b98450b648c4b93e20c8e93526e43481a9a0931cc3f91f2a628c9a9032464344f89b0be574873640c125a4550745caa91d2b411e9b88314f10647c7d43c076478430661cca992312617c4188728e1fc4b8a30f614c9991319a3784d820c9b83b08e8b86f10727c519550a626cae95326a4748f9b229a2a4a093513e8690f2065a83045149f0a64343491f45c3e8a3142364b3))
(k 8 32 0x21e24c8f22e8d90309394e46427c4a41f41f51f24c96847a4e11e328a329c43c9514f40c9993b55c05140ca298124e878a78d25acae94126651c8691d27644c96a9a13e3f814e3488f1364643287d55c4594d11a2b44a90f21c3185391d2521743987f13e11c459612661f8b088f0a64744d82a8ab92a498652762b46289b85d2a649c5693b3065fc3294f43c2d255c6691d29a6043495b4d44696b31a49c9997f25a5c4ae8ad28e5050311d13e8fa2e24e43c8b91d13410d3149a94e5048e8ad46cc1047a3e4b88d90319a08194e1f4a098a304a311d53494847a7623643c6910f2c25249da6e18c2e93315aa188d851a1e5c825cad28427cd9))))))))))
(br 97
(br 139
(br 131
(br 102
(br 148
(k 8 25 0xee14734c51d5f26a26a3e84caaa08d19cc5097294a716a27419cab16227e14aa791616319c8f23214e5b8524278ee16e428279162f29f91908b3141f4d91d418a2f87716e304ad9022729782347531c12e5094923218c3a8c395629c998871622c6ac9470812dc0ee2794a28a29e08d4d1ec4e85b9821915152516d11e57c5b8b11563049aa720ce1ac4388f0fc28456d352326897613557d2b08f05b15646435af22e66c98705c48f56d5f09d18c4b8af95b11c265552a60a72dc4285b8ee55c4691211a3e8a494f2ae57d3508d1b2958a69452849f)
(k 8 23 0x5b91911e284388890bc8ada4246c4e547266a689caea55c5353b2ca468b5256554a486ca1a08f2726c89c82724b8ee15925cb2a9e2ac4586b11e968aa8d22724492b31427c6294e09793e6c97923451c409a611e3143c94913a58c42856cd91acbe9453062643889093325e5d8264a72b49c8894645c4564c528e8694a0b72249792129a5643e88691e11e62834a3216e368479b223419525cc510e5082b51940c0e4a72c451c3146c8bb0c525c63d193665288c9561b24c8629a69284342422ec8f07527c4ea3252462496aaa187534ba989564614a495d4bd5b14951c2c49090d5a451d3909fa8e8d8525474ac534a48ab27234cd78ad98213eb98ada5e2329f84ba8e2aeb792b4cc256539192642245c44f9332ce60c1d47110e25e2da325bc3156513b51c90844a562064e8b123535))
(br 144
(br 148
(k 8 23 0x1892aa53caf81a54f25e5549f96934cbd8b72a610a5cc0969685bb3a25a99aaa06958d4f0872ac7508b2742f4628892a62dcb114929e408aa8b70d94e5711891392aa32aa798a524d5830abe5a4559762aa53ca98b1a92b68b99631452baa38a51764cc8d0a3aaa112a996d29e2acc58d117a16e4693e14f5e4aa90613e9a8a38aaa5a58c9997126a524b68df27e4e51b16f2c60a7615472d218a574b7973302c48468b114a2156d292176625791a728eaa8aa881674176b19894bc554b487d302b888308337d5b)
(br 138
(k 6 15 0x29e5043144495e27c478d113a0b256846ae22665b8978ce8bd504b116914f51d351792d2aa8a285ea5e50834c811412dd49)
(br 108
(k 8 24 0x25e278339a617c284af10e14a3a8535752dc106b688116e4785145091a1b44e95d0ba272228b20b9534284284b711262c22c6b11e20ca527c15b57c4193326e5b48d25a0ce2e44093710634457a8223c2dcb12ec2daa28498972a62e43b93334c5d97a0514e44497b0d251caf84e8b2204564418812843a8bd0fa428578b994115e528a795b2de4cd4d04b9c10d61f4248931122dca52c22e44389d4b43685291619119c3e8a7272504c988b0771726742f88d1d4bd0a394e4289993f25a1d4a691e11a4e44bc9f8af2ec3a89d164c50a50ee2e4d29390975ec418691a692825c5089d314234850aa1d44185e9a64dc969251c429a5298318a5e519)
(br 153
(k 7 22 0x534498892aa2aa25a274aa95929535047a5a3b88c97627e22cc51b12044b4aab3a18f23cb105d94a464ad0a54e42348c90a11e2756f0d31122dc4f845962214a1055aaa27cbb96726e54ca391940c2846284fab24e4bd0a68bb694584ad97729a9a869a7209724d6315a214cb8b7232978555970a534c8c8bd5244b427c79232524df)
(k 8 25 0xac98911a5d43154524a37ca993f05db1a61d4d08120c564a10a09762259b2e612f5343153f2d254ca08d0a4a2157112d27c29444941554a48564bb0ad504a48509621765395530e5ccb71195f410a2e4c52f42448185d97d2ee684b695e5145d49f2826242ecc9ab22ea4b4a68892be5388192631229d9d1a212e4e823d032c453d732d220cb38bd1695553518b05295e2f48194e2063885b8be11a2f46990259c14e5cd8b17a40caaa6a15e4b456cbc92d2f4a4845aaa14e5b9032c45549693929a16e5886997a2244293724a2742f8af0e2508b190305086991b29c2d8630972144f11614e588818f611a55a9e27419c819760ee9f85891214a272b995330256c9b8aca8a162bc89faaa494969411121911e4a09552f42069ca6a578504a526a5b84e8ac89e4085595321cc50c527227c9a8bb37d47)))))
(br 88
(br 94
(k 7 22 0x3a824caf314558970d32842448315b11c56457a5215e4a486ade22c04e0f64995e2721c8810d62842491a12e0ce508629262d45d8508ba2455f0d312d20c579320ce25a4e49488134c3c8431222349a84c8fa60c9795b0ae2ed4f0991222d43a955102174968c512611a50a7e35a53cb908d3045684b8930c51ec12e3d8391020f2af93f0d62848d067264558c11062b4a7)
(br 151
(k 6 26 0x11e2c628a11e969490c64cc4e92e5b8468d61128c9672ec3e8ab08f15a4549112d20c2448709734c2b45b8be408409193145252b0ada5a5948188735217c5ca6a4e4aa8af)
(br 129
(k 6 19 0x9a92d2be47963292504a284b9334e46c97f2de26a4e54f02992e2843d8d908e4dc9c9761222acaf0ad29c3688705398a2bd47)
(k 8 25 0x11a2dc5a8a707e34c56429d4f4544d4bb0a74cc25c4fc9109a34c9598a1470d32b45f29e08317cb508d1066c8629222ec0c52e656c8a88d21a224670baa387b17620c9a9531194ec9b93325c0d259c550c6169244d916a4a458c948bb20c4dc931672342f82349722a4cc3593f2dc2483a98222a5685a9423148f1290932444ccbb167674b69be1a637c5152926620c9d8d918a959022bc1d432a9b8b48611ac55848ace4785f12d37ca383311a34c3148704d1222dc471671122dc9315f4ac454478df2b4314554969be23c9993f2844b4478a127615a95811c8f126234672ce03f19c9d8912a66bccd85710e17c499be0cc4f06916e4b4a38d953c112338a39be23c1a4751394cc1723393311a56cb79264b88a8478308d69c8870fa0d63149111a4ac5095e0912824545791e1b4508d320c8b))))
(br 151
(br 98
(k 8 28 0x912722aa58ca094a21c56d3b2a617c2f597126578448b2214d782447711a13c2e91510e2f4198852844dcb90119332f43288d10a1d43e85f1121c44782525288a2f65e8c181e5292f5390a517a488311dc15eac87529a6845c9250bd6cc5903388a8c9410b8ab64cd3510e4b8478da08488d24a51442ac624d3727660cad93522a0cc9993f09e5b84d4af1425a868c53d632f64b85d8ce60cdd9350bb56c5a86b10e23d5f04556323c294094a9e9694d58ca0935266454448b52064ecbb159174970be21c4290222a3642bc6c95b0a14549a97a57c3688118f21c5c8b52769582dc2f15e17c4793a0931291acc196727e5842bd2d22a53cbd17218c36935266274d315b0874549692905d554ab)
(k 8 33 0x464a5057d632e26bd2d0ee61cb48af2822ac9b88d29220d2915f252525091194eca990309f89db0e2aca4a329981269496e9c846aea12d2dc99a8a4ac4ccb18afa5a2b44b55b276aa8584bb2aa1c45589d29a1765245c55956ca79032564e53509496e5549a98f206b78675292f45540614e4ae9772822ac4b96928a674a4aaa2dc4e5534a48489686758440854d394dc5697b29e2922644197b2c62752b0931f434a96ace4d4204638af0fa8c9a62524d46990328a92824d3718f17a5844786311a2049293713e65c5da8a15558cb2a821029d8c7ab653cbd8252b1aca244ac88d256af85085b95a18c308831a21dc5c87d2664dc488bd4b4282578bd4d5151452c25d44cd4d165175234a48af2de4cca2a721192b25294d14d2444653b16351499a5a29a3884a4b726412d27cb75042dc4a4a109f2d45ca2a14a2445a98d35e2e44e9530e216e4f9152064fc4ca4a0672bcd30b39a69589492d2f4d9))
(br 172
(k 8 29 0x2952d2be27627c5e89e274b196f2ae09e53cb296d2ae4dd290c54ac4b44b5632765bc958c14e49989492d13761c4fa7e14223458caaa524ac5f08d16e534630bd94f4a5530bd0b757d1509308129c258af1162343b89126457cd10af176454ad05348d17a628e220c1dc5094908d4e4a99672aa5fc4e93327e53cd312937c5244e85397a234b90a7115122628d11065946755527227e454b7a6637d3513928a264a79152ce5244e48aa6a1022643a95f4b4aa88323c2de27cd92122b4a088509ba1a2eaa489f1be585470911762b45594159458d5529a18367cbd96d2fe27c51d3f1be57c6756f2ae584b3a7225a344568ab17620c478df4ec252aa93b4543144e4a39a62b4a28810d34544a49f4ac454554c51a230535206438c28c52ea0f2a294d2ca57486852a9253c292528994ec0f25d94f26617cbfa6e15b315350c517519)
(k 5 18 0x1454d53b13a204b2857a36264819530be5fc51d5f13527c4b5090ad18a9586ca321764d4df))))))
(br 149
(k 8 29 0x2b24bc3041ed5f2fe6041260b329d57464988a12aa2323d85bc9f14e2ae4687f3069a892afe19ab6a1e11943d2f0aa98258866b2a25e494970c11dc4d42cccd46d2911b56c93849466a522f45294126a2c4ac98a0ee46c9a9254542bc8da8e14b4e46097f4cc49446cd92c253429cb106c94e9c83598a2ec46c8711b10e5785d8af26a46c2c5332726088da1e0ce51c9f11b4541ed594341e4438bb22a2fe9298e0c2454609251091d48d88913a50452d3328e5346692716256818e9494910a2449a8205292745c95b52c4b894a5e2644a4a50771e44589a9231814a4b109698a3f84b4b115a2f8a4858a6a2657509d13e2ecb18974cc2845892d15e5d4529660ba8d658935454df)
(br 155
(br 129
(k 6 16 0x1191212329c85dabe4d429d2516225c4cc99135172214b08bd162564a99472da5fc4695f36443d2f06152f2423342bd5b16543c538792c22724bc8d23c5893328e2f4c5)
(br 134
(k 8 21 0xb288752d252b21044b8b12b631c15e51cc509d29c54c5341d5391a6a58411662c4d913b28e29c67246296ad85343b89faca57c4955328e162bc8a6ab66c919474aa96e0d60ee54c5397f24a48c29c8718e53cb72ec12d17653a8e6089c8479621dca097f2ca4fd33044a8e3142e89332e1041195b06291ea78b31a24cd1b02dc994743a8a12aa2942954713552446c62a8216e9c8d32322beac8509654cc4749d90f2922cc508813042dc539760b746c5996231ccd0235712c515)
(br 96
(k 6 26 0x594a7059a523c8b12c2a59bb05984729d9f0b15d4b388c8853342bcbb292252508bd27646c29c8da124bc4a55f1a6174614aa8bd2ba59ca288d2ea1fc8c8ee31cad933)
(br 99
(k 3 5 0x1d53925e45423cb7)
(br 135
(k 8 34 0x194a70a50461e4469ad2ce3144989a8b72ce534ca8c5091234a716a2e45d94749429e5b9712125b4669672845892129216e0d92045897910e47a3611e1029292e252296538b52aa514b39352922e4588da564204a68bb2da59c629470da4246695529256490aa62369d84091b18c2369a95e2cab088ca721624849491616329c5794909c93552c5c97f32e534d906c9350532845a94915ea59212fe948a3aa62449d8484b719a8d8b284e573364bf9d3276236c99632a65e49486cac2b68948948ca4249298a0d9494a388d34415307927448a4a22ca2aca53c2e8b512e0a729e9499a2c4a48b2a722bce99971324ec90959464b3135011a96408af11d1a29d91b4bc6742052f45429c9a8bb22a314bd0af23617c3587511227458987276454ad)
(k 7 26 0x15505394b1e457c8711224ca095a4fc5655b053ab68c89d0ba4a42d44a44087937e624b09af31e4fd4b2ea15ea38d328215d4e56715f176524a711628e4e8948da5b84792e10e10a3ba5e2b613952c3696e244538bd3142644e4b72cc21d1b04ed452aa5b9412522f46995f16629d15))))))
(br 89
(br 132
(k 4 9 0x2b479464aa94d2524c46291b)
(br 148
(k 7 31 0x8e8465831356452515716911a13ac488509d19a8ca4a2bc20a962d42d44690e0d9334d117a2842d47112516a4c81fc4d56f4945a85f15e22c38987376554a39a72ae49c6b1535642e68c927119524c58b5116554c108d2b25353105aa969ca1e0204d943c5085ba8e344a498b2aa21c939535349cb2e05cd53334a293930a65c6896d14a26493a1ebf834a3629224c5291d2c453d1526656c3b921)
(br 67
(k 6 20 0x28224a13221e19cb75cc595031792ca5c4ac9021fca48c51255042d51917a6c89c96223a4d45a8672b2554a48bd18a4ec3150d0ee40c5897f51c55c5888d13e5fcc112546c56915)
(k 8 36 0x153052a4a4ec9892112225c579393148d81255354726a538d1232468a591e18ab38c115a26458a1e56ca08bd09394e8e898ab208d4957f04b91e56c5e94113e474ac8b115a305030a29265f423a1629c92d18a1fca494512e4fd1940c5bd4d2aa5fc8da661735945842d249c5ca9626ac1a1e214c693928a4ecbc95313551ce089ab6626ad284791d62423d5b10f5fc26ab78af0ce5e4a69452b64eca38b759c43c479352ca8c824e9f90a5149d8af0a74d46b0bc90238818d0f2652514b50496866a6221eac866a362f44e4b13648a8c982e2172a387723a644ac97f1ac63897116a696e0d92dccd1251253148f09285b8b11a223cd95cc66845a669c853c5b91d2c4879691722b64c83fb3e2bd1b087a8e20c8e89f14e6084e8c537c2c25893b17a214638af21e27c928b74550d))))
(br 132
(k 5 13 0x2662ca464ab95b27e5cd4b18a3048d84090d21c8a929)
(br 138
(k 3 4 0x5e8b8a9e24a87887)
(br 148
(k 6 28 0x19a34416e66a3211a1f44c88908d1e4aa84fad228462a4a14c3057f0d917648cac84e94e14e8c8972044955314d20c9c91b15e2c54f11631c5e8872424bc35877)
(br 153
(k 5 15 0x10a1fc9f93913e1043595915a1e4ab97304793111a514528c50fe1ad03464a6921)
(br 88
(k 5 20 0x14f043d4f3143d89915e12d53cd946cb99191493045146297a2329c86c97655c4346b2064bc6f8ad)
(br 65
(k 5 21 0x121011e56d3552c918d318a1dc2997f16553d250f64848d8c115a538878ba29eac92f)
(br 151
(k 2 2 0x31431525)
(k 8 31 0x99206a58c115a4e44344f849d2528a5649c93143c40cbb11a5049684950d2be25cac94d132ad862af22b68c8c115a668d08eba1e2b6b89692c25549c94938a63c919592f22b48da4224204ca6a8789096e5e459d5324629e468bb1a692843c9930434481ab219a8c85044ca4a4d4a396d2ce5844695956c2ce2dc359034c48c95a15b1573269a85ca421eca48590fa2b6428a12f211c5e96d2be234d91a624a5b9272aa2b46094725aa58485352da5945ba36040a4a6c91916e4382424786c890a6a4fcbca1e408bd0ca1dc9c88719a1ecac9413144e41dcb704c8ad98926a5ba8e26a9c85b8aa58cba8a10a624a3651d1a6668a591e24e24a5b9631a6bf8b1ab22d2504ada9a29a8c8284b715e5fca78a52ec28a6c95958419a3b96321e244a091b29e5fc235613145e82650f09917a3147f15e27c4787723211e9c8b19764383b9251ec56c3f94f0a257c5c9490aa204699191391a4c1434a7))))))))))))
(br 131
(k 1 0 0x0)
(br 145
(br 111
(k 6 15 0x1760794d495a2a4fc908931422b2465331194a4454b110d31422a5888aa561328692912954c3b97712123c49d3508ca429f8b718e458a5)
(br 135
(br 101
(br 91
(k 7 22 0xa12124548092109ea6a9883c8ca4f845a864349782629e88b2124e9431123a84f05921a6285d23a22a568b5129094a7a9a8c5102404a7880a4250c8e87109e2d45699a0ad494ac93121a4c84548b27a13c4096211d4fd7f)
(br 83
(k 8 24 0x27a3a83345353d22a51c8695127c3097f2b228c57c5113540c434b11fc59c8093d101262434b3a069381fd351323342aada0588fe95a8626a1822b43d8811549294510a28c4c9653441274d4a893e0fe988a12fe28c4c8b1256948428510360d28aa420b12645089310a154bd03a86c93228a244958850f2688da27428c589152e240c9ea6a2be408afa522061b46f0d95345d494a4229a3441f52b14b53c4c96b13530a5749f92b0fa284a7ac25d4a29150d10494d5311474943450d1154845693e13151c9e92722a50cbc929076252454a193d4acbd23425240c510ae24c2054b14d1a4588af19a28c5247521a11a11a588412da424bd08123cc5)
(k 7 26 0x3f9460672ce4c4868990fe5192b27c1b8a693521a26444ade0bc26423d2915c8e849c7f2f41fc47aee09d40cb511d24e5684bc7513b4844c88d21a4a4b104f8b125293a2a09eace11e808ce4982b8de36455caf0bd2525d45a8d922a13e928a6a1a12915c992862ce8e8b3962a38818af1264949f92b21a1b4c5)))
(br 149
(k 7 23 0xc115e4f45697f17a22c3d9a70de50c1ac4bc9f10a69cb390e08d55cd397f3125eca19ab0f62b48aa4a11a5183706b5bc628bb0a615c2f4272214bd09a5189a9a24f42f52914a0991b4948a54945349490216226422885252434c798217a535211591b24f859d3512550c5450d0ce654488a11b22948a8c51544f4524aca622142a8990a54048a85724a27cad29c27c40487027d291ab4048196f1ad5709f2ec1ac7f0d150c628bd1c427d77)
(br 83
(br 79
(k 6 23 0x672ae5bcb28a54d4468cd28e928b724e45426a534a8a4a9485b8c14c416e9aa0218281898a4226a9c8bd0b72642f44e95a2423350d)
(br 179
(k 8 27 0x27a1262f46ca365ac8095108e2922bd3505b1062748d98255c1fc6710d23c28c46a4e10a27a6086711a2a860a06020531594209432a6604be9591065745c8932f45893f040c792b2304ca97a2251d0aca7ac28525314242b242a4210a2a95a10a5283c8214bd46c5c5392064245288f102628a79351b22b45293d4941fc8188514a564a693109e194568328852f49905798257cc691b30a5e4b796515a2645185ea4e2844e4d910a29446c5ea8e24a404a38c140cd1)
(k 8 23 0x2c410e58850c9ca7a2869f91a2ea4c89f9821328697a17a2954924a2024f4b095727249449a6a286688509491321fccd08694914a23c5699150c688cd2524d52708090d50c9f92511e33440842a7a584c50bd29a24a8697125217a9c88698231e4fd3514349ca395352c2842d8baa9e5b80a4988d91224d4cb94d50c5357b2922869e85bac227a4c4ad13155c1a2a19315cc345395642f451d4d11a49462a0614917aa78364b7604c4842b16124ce96b262262568a18da2a68684091e1024496127211a68850d4f2c23449389328c2f6a18d925268c9c85ba7e24c578a197ab9856b1e40d21)))
(k 7 24 0x2ec8686b14d2c49796e252bb8939431769a8cba0623650c8a88d18a1fc268bb11527abd85b92f2365093f2ee40d2104ca866883f95e1a20ae818c525e4fc58aae1275bc2790115e4389389a90150c62858a1a0ae818851031fd670459032ce2859706b55c438a7b7e2bc6723c59cbd12608e19d47))))
(br 99
(k 8 28 0x9b85b9391474f4609251e421247a5e0af1e53f13d26a474528af27e4bd1903ba6e17c4f90e28e41847861182264a9a860b74dc50925454a58494a71766689793748454490a1a26e9486349c94e4a441a4e1a616a594a790d22a65c998bb0a51bcb726a4643f88b0579824987b119244558bd87f1061424d4791a64c8244bd2ae1ec8c89950caf89e93e0f21428e9412522dc9a95f14a27c9ca4e1331e40462321e4534dcd582ea6613c5343b1a349c41a5e4e42bc8713765c4bc16e5449a8512be205371372644345d2724a4431161fc27921106b78979370f255c57830a92a1897a962de59cb087f15a53c9c9294f450c9b97647846440c7523a4a44991e6681fd370cd27a4845d91e2bc5591513d50c9a89f17c242a18c10c15644b53908c9329a856a7a2726691529d01)
(br 132
(k 6 25 0x6291d0852f47711624caf2be23cb986d10211e28d0d10134417695a7e20c4f8808b732cb282ecbd0fe2944493f11e2643688118a22c8695750c2dc9d0b717a8a8a48cb29c99929)
(br 65
(k 6 24 0x24e21a2048e9822346287b0e2214334990ee5cc9589395a24e9e9291434844051527225653c5892946451d3f24a28e6588b)
(br 91
(k 8 30 0x5384c49d14a1dd2717146c9694d4840ee364be8411620ee2994932c29a5188f2be4cc9f8cd24232c264518ca15e58847a869b85786d2ec2241329b9352da4cc368892864c4609412a258465a3a26e23d010cb27c0fe3bae22925d94e10149c5248b2762bca585f27e29a4f87753d0d12714a5684d5274f44849ea72132364544b89764cd2504c99650c4753f18a2b49c8434a70ee2949d89911e9b8af10d53c9e9352528c95708e87b0cb13d212829786593b2be5048c9211214bc9e95724a58c405371762b44851d0da4a515)
(br 69
(k 1 0 0x0)
(br 129
(k 8 28 0x1dc539352ae0ab2fe5398226e9083146b58c5d89ea3a0ab29c5e87726a57d3914f14d234359b723a3143b15105329c2f95f2aea389bb1625a9f8a3a1a27e53c56ae60a69471324b47f09c8fe1c83f8ca13c2b97728a29a2a8bb88e26e43a4e69c388578851462245a8a113a1445886d3144d57113d0814d4a68b123a4349baa223a4353f2be146264508872ee16c3d97a6583b84d4770cb3150124257c68a561015444384d42649a8fe9893917a3045587314a9389891e6bc2f48e8b52922957908f29e9f98b2be4349f08d13255c4094f2a25945c89e95a30433575162404474ab18a27252a320c52923b97913227d25)
(k 8 30 0x4d52f0468992a22f5672566592d18251ca095740459c438a194e484cb88111e43425e4345a92b4046c99624c4ad470a99964357912b2ec9998b47403f9324756132c9d9412f655c29d432e2574a992b5fc474a1ae62ca484a293514351cc29731a255c95a920cb5fc9585ea3a2e46089910d20459d5732e23cb9a6224e9e88694319628e90a6e2a25246296128e9f9290bd15e9c853859d7f4349f880a6e17c479310a71dc5693d2522026898b2428d81628089f28a0bd435312824d4b987929c49d211964cc94893a7a5c4569631212369b8bb2564fd4f09784fa1abf98b09f4ac9a9772e621a9b89aa7a26e50cae88155c49d4f27e4a51903f93e2c4ac97921a174428ad1a651c6288697a25e8c98b2924f42bd3704c88097a5397b2522ec9a92b50c43481027a023449aa368a925)))))))))
(br 135
(br 101
(br 108
(k 7 22 0x51c93a1a18cc2893a3224c5ccb51272cc2fc970a617e2c42fc6b2dc2be4ec9391e40d3d25e2342c5210532065084884d4a88da21a5b932162a684c91a4a41452123253825cbf27a484af1252242645b88905b9429e89ea424ec2dd0d0674649f13b0ea2642b92106319c244cd0e24644484ca6e15e3084592e28e50927065234d1)
(k 8 31 0xc389ca8626a564909622242c411a5d4a71d42e23aa0610a9087126a25c5b85f87e23240c6306352c344bd13f5353d13d2be9389c96314328e589272962258f09aa32d885b84d54b544bc98724c49d9505f9620ea9897116e55c8c97f10d2ce9389cab25a4aa8895ac1191d58332a5c52505784fc7f334588810ba11a5189f97e50c4188b51c8c86310315c3885396e13e4485b92625c990578599a221ab195927aa388b2425c49f9191129b835a121450d11ac51d2526e9f86697e28c5a8bd155484484b124e9483445e9212d2a393d0a717951d392be424949571294c42653713718c3898f1472dd1b057966162458bf0b14844485fb062323a84597a25c4f8d14ec4849f9352069780b34d4994dc2c4b08d14841329889310a2b4b897a2e2aa89f0d14f515))
(br 95
(br 108
(k 8 28 0x478ba053264939661548a9550532d42647526e2dc428cd07f25c458b12e22762dd3d0b29325384781b45b8b115e3f853967344ce97126e18c5ad951694d418d271832ccb19320fe4b8be9592f25a4b8892aa25b4535272c6a98caa768684c84c93146ca687127a244ab8af61c4d422d511625b49da0610e50c9b93d10a24458a5e27a9083e85646b30e534b698b1c45b93d2e216e20649d2527a122978b3b164783890a4f824e4f8b323c868af0fe54c3d8d116229c42a3207f2443190313e3344084c96e16e539212240fe4c87b11b25ea184707b0fe3893d0992442cc9713e49cbd)
(k 7 23 0x2869b89b89ba36868ad11e2dc8c96215e6889891924a434c793d1621b44489110228c2a8b709713ca712713d3455709f95350c9090a24a4f8948b714a5989b9311532b22cc9d8b5162225432e255c264b713e8a827e5399516a5146549ca6aa3853a7a27e429250aa55c4f5271124643888f59c46414e40847a5e5653d0e24d503))
(br 89
(k 8 31 0x24a0e24b8ab84fc515372c4b09352a226a8c90d08a4993124a214b713e0c113214a2451955c4fc6708e11a3f89ea6a2622655f242182588234b11022945096e5385393724a1c4214b7232c5857ca728e42451d2507eb389f8948cd29c18249899252294b11371fc578d123c2425395111e2dc8698f26257c9493b46c564488cd2c24e4338b12fa0fcc79210ba4d4af8af14a0c121490a8e1c447810e4294e5b88ca76a184948f1062bc4f88712e0fc339472f21745a9670da4e43e89105a8794648532a14e508528b512224e428a6102388bd0298e25649904c93d28e929a211e13d50cb713259ccea36151132344b284712e1fc429552c60fd2540cd907f20656815abc8d950d15)
(br 161
(k 8 29 0x1225691b2fe2c49388d0da2044289910d16525e15c93858aa216e5d94d08d4fc2e244b064842bd790a89a28c9b21425189091608c9221d4318510de5bc93881344608ad1621a25087f4f42dc8690a478568d914a5e95300795d4b88bb142515532aa57c9f9594f426aa391b4845284f51b3649397a2dc9286ca1a21a4488693d544224912c24644f4a3814c2b8670e6568a29465e860abe1225785e8b62944fd3508d14446cd907f0af51c5294515911a9a9272648c9a25384dc5d49a8bb12e69cd195f25e4fd3d2a24343e97a15e6c93b142584214890d923c2348b0e2464214478c605397aa38d92761c43188b12e1b247a421023646b17c27a514588bd0ad564b08d1112908acb1226428c4c8b74d515)
(k 8 28 0x51c4296129a3344d4a3a6e13ca988b0c61c4bf89aa7614e9882f451cd128a21a938a3a6a21a4f85529c59d851310b53656d0d121a23868c9b9032ca5cc4f868a62538830c61c45f05391a298a3937585391672a25d846c9ba8e584c1090a4e948609294640bb1651062064688913e3048489330a15452945236a3ace23caa92124e5395a1b2978a3828c1b23f8a54d4a729a18c3888d0d15156716749c49d030d9464262539692f220481919334b892925e22d2504494e6549d94d2524644948d947204ab92f2c22b4b7027246cbd8d923466873112428652aa514a71a22ce9a88b13e11954c8d94711a608a9aa234e54ca395125222d2517d2b24849c9293465544589f49c3453b17b4bcaf8b74f424e092afa9e98f2624e4ac8a8a8e8189f26e1034649307f2bc264d90d157c36535098a729094e2dc26429cd915e1d43194d06727c52d5f1624645b8892e68688b2764a4978d60af4bd15)))))
(br 129
(br 147
(k 8 32 0xa893292afe4d4b29532aa564b6892ab659c959192ae1731bf10eb3a4a4f4ac96126a1bc4955b2aa0d92650d0bf4ac5ad8f15b0a35cd530f65395f30e09913d2fc959b223c5995f0a728ccb09f1464d52f08f1325a89caea1465692d1160b58ab4f4d79570d61945389a9225f87d1662728689e96a1ec5085f85fa3255c569322945186f1674bc32d2b2c422c5a88d31e4bc1e4d90bfa5e4f49a95b1162d4ab9222845583f96f14a4d45588711656ca31952cc3d85f92f2b495a0226635e9e9672022ae4fc9694124a4d4c790d09f4cc8096f5ac59d531326083349f1821bc4c8a301f15a4e4598a32de3f98719b4345fc4735e2ad4701c4659b221c4793d2fc2844cc991e4ba85f96217ec388b25a2be8094725e4b8a69af10e4944f8ab25e57cc7)
(k 8 28 0x4d4498b528a2c452a021fc5581963f88511e438a50c60a74f5190991b206b60c0ce9e880a563f83aa62978598b14e492843a325bc2a2b594e0a519d5b2a6b38be84c8b127aa896f12556c5184b14a4054b09914a2b8405590912c22d4529892debe8ee25e32e53a6a5f897a762ce544b589124a2146590925a24c970b3a56a381552f31c2b44bcc72ec17e058a5e5face564989612b6a8853a3252cb996f2424aca693905fa5eaf8b318225ea3a6627e4644b82453f08e1ec4796f29c4fcaf276584388a35b4232488b51014bc5294b27611c465670a756c4bd2b0992cc4948514214e5887b1192b4518c11262eca3aae0a526a9595f1261ac86857a764949f9092725b48c9731b255cad8b326629c8d))
(br 128
(br 147
(k 8 35 0xa73445e89715528c5a8812366582cb1e1f43d88d91e2364cc9d9452962ceab89aac22955b1675bc1fcb3af611e598a10cb0b114a598a12361fcb71571a2568659354f432cacafe0cb2765855346454c8da6e2364ec9b8b31429583651b26a3782d6aa935296514ce97532c2f55913326a5645597528a1dc50ace56c365372d24ac544890e226a564469453025cca58cd14a0a5265652d22f56143429c32cd10992f45152b0a717ab789a88d053aae21c7528a56c9f16a6089b84c89f26a4acc10fe16c5e98e1332a62a29a97525a4ec8d86ca7a5f88128e52c17e2f4c69912ea2b4bc8831a2a894b0f26aca393b2ca4f4b085e95511eac92d2d24a459d852363055b14b27a8c8c731e1f45097b4bc1126598926a1d45e8a51a631c2ea65ab214e6ca4213d2848c88b1324a44b85b2e655c5992d25e3065fcb7835a5e25e909571832cd6717a21aa385b92932c378b7a7612929c6586f54c5643656f4ad43)
(k 8 36 0x264488892ca2d45286888e57c5443b09e5b4bf11a22c15f304c731e60c4b89f028d35126c386f2be2c44b937157052c9f364aca6a334528911376c44dda32123225785515a2c4bf0bd15e27c2fcad1263f8b3982063145344bf252658658832349083f98e15115e4d5674652f0529211d45a91512622c46a360d90d64c9692525b48c8d32be18e9b8bb16a20c5451b1621352bcc12823e84f92f2844c4608d314253a5613d2425f91e05291a4648a9652aa97a76102534b70488a327a234af26a0d6af97b09e17c4b8a12a655c3688f10222c53852897142264c750c4ac304c714e5982ea958b72761945a941262234a99592c652ca29352869ba1a2565445a88b16629c6096d21a50c264c711a27c8c8a3a8a4d533))
(br 138
(k 5 16 0xaf18e27cab97b0ee5e45b8a71964cc18e9791b16ea389baaa23cb88b3)
(br 151
(k 4 10 0x7713b31d2b1332844b89f1965e4478bf)
(br 93
(k 1 1 0x7f)
(br 140
(k 6 21 0x204d91272a2264cb0b728c49c7709927c16a938ab4fc608a50d916a594ac90a869252ae5c4579351264f4948c7)
(br 171
(k 3 7 0x13d2352b28e2fc5194b)
(br 152
(k 5 19 0xb705b96b2724943e8d119a4dc9d9472669f8d33645a8632b25f8c7)
(br 148
(k 2 2 0x4ac4ad43)
(br 158
(k 4 11 0x17a3045a8a12f627cb596527654c29cc7)
(br 91
(k 8 32 0x24e2843987b1471fca599524223c439710a6534c08651a62340961dc5a8730f628c458592fcad8b30ca234908a103594b28e4ccc395b2e617ea194d15b46c449326643d86686529c46c07a19c992665142c97e52caf93b24228c2a86f11e4283392e0da1c44487527c50c214a72841acc088f23421c3f8a197e23ccc92119a5983b9a6939b2142b086698219a5283649d8da2725f4a282b236174ba8c12c218ca693b0f61bd2712e28c5088f06511a284b314a204449622bc2243b926868c7)
(br 73
(k 1 1 0xc1)
(br 87
(k 6 23 0x2fc06893717a564529323f8b5054c9595951c7f32c9d8658aa214bf0d95e429ca308e1b2698c14341fc849670f211d6512b56c3888d)
(br 173
(k 6 20 0x9b932669811022246984ca4a28ea58bd0cd3048d8dc9651a65f4d88c128c32e3296111258a4e8687917e4b4a7)
(br 95
(k 8 27 0x31a5941273347f2c628c8494326e1271691964d4908311162cd3f1fcb183f89392529c1fca31373445992119a8d8494990f62142088f12e5c42c8750e44f9b228e2f44b8cd1542363f9274cc244890912725289996a065156264d90da0cb1fcbd04c9370f61647f11b23c8b0910e446c971122945a9620cb0659326c8d116693963212204558a51124cc928a318c4dc27e6ca4e9d85188514a424364bd34d0d12514657c16b2e65fcaf97d23663cac9b22949da1a29c9930e07f2c4518a713e3445e9631126582645a84c9621328d889434c78a527628d430588a992b0b350cd928a56432d3321214a9c85895624a3da1a59c9a87906c8ab4fc3c8b319a2d45293b46c2aa8e1b26992d54456871)
(k 6 25 0x2652b2860993353306b2f44486688517a6c8d32361bc26e468a38bd1fc4797518234ca304accd07f1ac9914219c8d86f28e1d46398117a304698a54fc2f46ca421965446088f3024cc528891b25894e93a1a5cc9693b))))))))))))))))))))
(br 139
(br 91
(br 131
(br 107
(br 148
(br 105
(k 6 19 0x2420dd732122643783d8e222c24c770950ec284908a61491a453c3f8ee668535491ac554a7ab22a629aa4a660ee8c81b2b6a8e4e4b9a260d663cb59a31b244c5354929e97925)
(k 8 22 0x4fc1a4630e62645488f1122541983d9830c62a44a84f24a454a113f142365330484d91822925489d212af88b13e162c18af9091162655913f6bc479262be4649f9252b64cd2f0630298890f622d531bc3989329e13c3f92f0663b8b596d13352427ec3ab646ca79af4b42644a89d2d670c4486911a63ca787b25e22c1995e16d54cb289d2aa484ad941066534968afac667c9793344c22c1dc2d5412da578629424b41cc9d0930e622c8990e0664a8978f62668a8a9a3629266956097a66558cd2361ec3f94713e53c9f98316c304554b6a4257432667d132ca5bcb1a120fe3140f9bf14a2d44e9190335246ca6608d5645b08d1629a8908ab23c8d8485354fc29a3054933456c2549f28244c58a5a155284968af116334ac8a98ee23c5596f18a51c4a96353d73))
(br 88
(k 8 29 0x1720a29b2b099130a5e42a5550d359c2491329e979530af4fc454c4a925cc5544554151c27c5484d8951744094119d5cd331874ec4cc549730924ec114b94d41428a95a3044c89087b11a23c5089b29e1b29993b2a68d82056526a274ba87516a2944d97125e3144c8af0d28c8a289f2824cc5795518a2d4b28a92764d54d1471b228a4aa720c224c3189f17244d2d1732764cca48692364b44ccb909329a2e44daa615e4b43795f1a62353908d3644d4275330d50d)
(br 82
(k 8 24 0x8e2823783ba7e5949d83f9414948d889a5a24ac180de2992f2be25a0f9833641bd3b1422bc4a98a12544c57d630d646c9da8e0d627e4bd5352c1ac9b14b08e5d825a358a607ccf84b27e2545d87f06f18c4f829916998254450d227c3d88d25e52c4cd1924a2745b1531992da999252ac02c2d8579564ec4a88d13eb98232b29412b2a994b2e62e618d131532ac44cbb1732329989513e9c86c95f29e1b2908710d92424492510e0fc508af25e266408a911a69831452c532b2b295b13e8684bcb7a664ec3d89f11a2bd35)
(k 8 32 0x96852cad95f32e184d596d4b4a6aca60cb7816a8e54cca8552ea2145a95511a11a10a5545b50d424a294916d4b43a8ac9a608d5b57f25e9984bcd90fe4384098a1262deaf8d330253caa94925a8a82961cd411a64b49c8790d35145055309944c5cb121b2bd9a532e282b28a098a9284cd4d3345c51b0b69b2514a492d1654cc5a9251122ecc1a32254524979652764b4b98454a9133204950a4a665a84e9321a6274c117213c5949d92511a6684549d21c1161824648d0fe498978a621c668b924a18c9698a9a80caa92c495f2da514d90c52248a9972262143c84991e2ac524bb13629256842a664089509d4b4668af17228521))))
(br 93
(br 137
(k 8 28 0x18413c4987f27e23c3a88d31c4a5af15612e53d832da14a3d81c4baa5aaf8848328a14b4950ab0c54dd8f12929a668c494d6042849293927e334af92906b424c089d0f64f84b55f312a084788d26e21c254933045484fd65182564c09411dc30547129129304af05086610e4d9470460d6c19ab06b0f20bcca8871024b8595092b651c948951522bc4f8372340d8930a506a1422548111a3045486915e1c424c9b14c52c3b15612625c9487b11a27c470af8fe52c908430764fc4383f15e27c1f09712a24c178c10ca1a43564e5370e259cad83b2964fc1f87516a358871562424f8a788e5044b0acab64bc25d332b40fe4bc9f92d07e27ccd81f13751ca115e61c558ad26615e4d8ee5e8a284099a5883a92d0e24e4295370a11dc2c44508f4a41dc610a11b45a894a3208e9284792e0ee568a594131414f4b4972f4d9)
(br 153
(k 8 25 0x27c4e484a6e60c5bccd13766c4dd212760fe5292d09f1214dcc1afe1420a62857f1b24b8ac99b13e5e890a8214e17ab7a6a2b25fc4dc5accd26a5bcad89baaa2d63fb0e58c5e8b28b660c9094713766ca0a7e09727c3face0fe4fccf956292304588cd05bc6b28e8496526a2de3c97a11e6c93b13a4b54b02b647ab2334bf87b12e61c3599f28e5ad3763c17a3f85b1652841a40464b8fe59cb193f30e2946b2762740d23f8c624c2948d0a510925a464bf9631120d2628a61422d96727e278cd05092e25852c9a8b124c4b91e12e31e6387119a2f4c389d0bd16c60936182136c38e632e1cce198711e066a593e0b60a64b8810e6524b389f2b66ec1f05e94925a9a8ee32e4649a98713a4fc6094531618a478cd2ad2f)
(k 8 23 0x2046289e08e3c94722a1023689d0961364a93b10e364548770c707c274438330b611c1f8b12be17813cc51ec2d21dc4527c22a4a8c12bc25a2b2949210f65092526a21ca08b115a282479150810ee1c49c86d0ea4941dca112e27c2348915a2f4d903bab61d42f5295540da5e88913a1e45886512a27c9b08d0c99429494126a1428a98e15b28e239252724bc2d83188d17a28451cadb020bc8c830962a593b057c5e87756c8488e1185092ec184e89a88d2545894d28221c4da1a12a0a63f88f2820fc23c23caf58c4d45e88168c23c3b8aa25e1783bb060f2238870a691a4d98a4983b8d90f623c3a8b110e2c6c990917a1263149b13a2941d8cd0d65a8a7)))
(br 86
(k 8 29 0x6b282a588b2424bc29c9508e5241322049093f1ac12d454d31fc1d94f14525a4cc209412dab289b1651265383888e0934249094713e2bca08711d4554538952ca104578870f22c8699654e4bd04ca2a3184d8a98d663854849a2a5349291915ead85e82c9a65c852c852941a6555151cc454892261a66683345c94f0be1e52d0fe2425087308145422d5b27625c4a89f2c42c44c8a129a4ec929190772e48493a2822c48f022d650fe2752d2ba11e909130e21743286d0ee2a45e82f54524c2322c9a61a62f4850bc94d1a6908bd16221c8d022c750ca4cca29620cc1ec772a61b4cd16a11e9285e8459628a8529320751a6484a4a5a28a4684494a1943692f1520aa26e9086994a5e8294b146459cc58b3a2623d41089a42428b5069a664dca0a2a14933497a4a3588a92d284d9)
(br 58
(br 156
(br 108
(k 6 25 0x9b88f2be1bc23941294ba92d0a521c3989f19a09e4986d10a25c5a90d08f26654c3290d16a21c468972c41c4990b929a508a0a4a1425d4d30a50a549489)
(k 8 25 0x24c9293514a484c19670863343182985750924ab284997a3342c52d0b94d454cb1ab26285e8c553c2c42c52d2122242c44d17a24cd30530c64949a9a32829d8534aa84bd2d2f4ac8b12826294f0b14844c92544c10d24ac483f85e92612aa395907718ca0aca226588b2a6a27e5398a14a51c3fade22666b3e28e5a87307f2e663c478b11095249d89f2823169a92f135464465654cc2bc31c930e22845a9690ee264a98b119a27ca484b97a4d82c644da926656457cc5554a7851d133665bcd1a6e12d625410c52b2528c896516a61497ae20d78d26291b2661fc4b8c12545cd210ca2ba18aaa88d0e2254508f62aa155564979262aa899a60ab3141e4a513e25cbc87f0b25943089b14242453d2d1a62d46097a1591532e659442a26484c498a2344c8b5282226848d353456496899142142608b529c2fe9684b48944ccd0951820c2969622669a8698c549529))
(br 170
(k 8 24 0xa484c858852af2999a92b2968931591dc1ec4b4d30e6185351495a44cd091215042d4c71210d34b4a68773122144d89311e15f2de5a45352134cb595b2a65ccae9422d453c9f12d2264bca9941304624c18c494e5bc0d4b116a134a989690a5a42c5213342bc9795f2de56cc197313e53ca69492a6505650b299a524498af28219a58a3618213ec48d32ca84a5214e2c4a095f3125a4ac89326a868142498855646092d0fe1a4534a52f44a52505d10a1a62486124a2b22b254d291c4a088f0722242c4990954242f4b54542e63d94b2660dec1894a9a25290890aa62661c8a7053ab22840c49532a5e92505352f2ca46d290ba4ecc09710424942fe96af225e908318ee4d4a51351144ec0f962252a089b94726646cba96727e4eca584516554d09125184c5)
(k 8 29 0xcd0b921a534d929e494ad83b866aba2c46c94d26a495290c750422c399820b13346517f135304a706b1728a8b38999422543f8a721a53c9a97a19a5ccaf8bd2ce494a5a2614d13e949791722c4a597527e524b39411320a531494a4a594315090934542c4498954342c49488624a9d84a509236608408b91b22544c9294b41161ecc51820842289f0851dcb489905c98a589530c54348a8c621a4b48999a2ce27cb998f1494fca096f4cc4b4928c0aa66ccac8ab29a64cc19672e64357b0628af12e1fc4f91513a4cc4c926524948629829a85787f1b22c4408a522a5349a8bd1372541fc3b8c2877112298810991ac5e913266494a10a124a24a9491326a9f81ac3b89326a2788e23606b1dc5296b2fe968b126657d67089a4a53c6f34d47)))
(br 79
(k 8 27 0x3349a88d2722f42751913604c9594ccdf8812fe9685ea4253cd794b2be2244794e19a4b4b10998d6848b28cd44c9289785a83191306626c278de6bc29d7317354c266378e6668479262bc2a44c8538b21c43797a19f2665388f15e18c9f89b25e2d81a8a499a5882392e948478bd1331ad670b113359429cbc982274a094d23256492a1a26616a9492124a5343888f0de07c4b86315e2143984991a0d63f899112204528b12840725e87f0ca19a53847133284928a52e42e45789934625c5a88b1368a84a45090d25a1c42d9212f2224235092962128a822a6a2665c92622c44c6f0a11fc424631132942249931c22c4e42948a9729983305954ca387f05911e51cb193f0825384e92619a2f89797a06616a5e8538e618c978d611e3884bc8f0ee2144087104f2f43f86b59c504890a5284d9)
(k 8 31 0x588998aa4d4398229162664683b15e4944281555656529a5e9330552c42f43911211ab88588d217aa085884b97a2546d08d1424282987624a12d2c5652662148b09996514d3506b18cc515317a5a8ab050458a660f22243da262bc3493516a628d3049a661c43785e98a1e43d8b50af31c950c61cc5f062a9e0930b610c9a8b51a6b2a5e18c3988b1654fc3788e12a1269993208b3147714123c4846985556528a53c479621cc4c94e17a21a5891926a2e48992f304234998c5226214cd0a116a5145797b2da4d4a78512821a41a43c88d28e46c9f88515542431c5d16a5e49694d26a31ea283d91328ea783cada112a08633142f4990af2c41a48f0bd1dc53844c998851126286529e2ac5cc710ee29c9688f1324589a8a11264b44c8bd1551e4398c72f229c458508ee0e2429a609511a54d65162668d4a4a94853850a7e18c8987312e34c284af11e141484b90692d422cb106691a8c92d24a224d9))))))
(br 134
(br 108
(br 176
(k 7 29 0x2ec879392b6538b30d32c41895642a8b518a66ca99ad33ea68a6b224b4c695b22a4cc8c97530618a9c88d95319416232aca104449ae1328982cd5714e4b49993533646c9c8872f45cc2e2469ae45435c992265249c92d52c44d25)
(br 141
(k 5 15 0x31423c6b96d2ae1ec1a4a72462ce595533344694f0652c41dca79661aea68bd)
(br 146
(k 7 20 0x29c23ab495d30223ac288f1dc34d4d346272b99230992cc19a8e9735e45cc2859744c14c35c539831a655c599231dcae94529a9883351d1e41311a68e9232e63b8c5172208499735240ee1a49393508a1d436a3a2a4288539022744f97917234c3c94922452d4f)
(br 68
(k 6 25 0xda284329574e4438bb14e49cb69812e210a55c9396d5e499834c35a729a915137464ad94f1394b4ae83da921e4b2881)
(br 171
(k 7 22 0x17cb32c4358532a61943b8850b1234258a79320b343cbd0a72b6334590a59592fe5142c9a911a3ca8e0bd2cc6988d11e4ec508b528a8e8750b14e40d6b88d325a19cc595b31e13ebf8410ca2bc559730ea4e56707727e4ec399230a65fc2c87509e1bc5788f21c10e918af12e24c589761391943b8ac93253d13)
(k 8 20 0x8e8d31851851329b90e44c5a88f0b30b50b551c772e260c2988f13e6b8b90a98ee1944f8a7166668c50b30d71c4af8b92924ed3509b8ea2089a9620b12cc6251353c11335c9911d2f462af223a2c5191371a644d330b692352c9c99b3120f24f95316608f52cc29454742968e89d26a13514cd714b27cd30938ee514a99232645c54f14511e26a1d4d32c41dc24c8f1731e4438f6052c79116598ee2ec3a8b50b3314bd0b311d13e234791a65ec2787b2d648ca785c96226e4385e54b54c2c49f94926249d6514b644a708d07f1dc9a92327614e93849a8e56c5894f11e296b9891ab2b381e4774cd4d))))))
(br 138
(k 7 19 0x249762922245a8af35c2747529e31c46cd31472f4aa81fd4728455c34c5392a4f86b91b2a455cb90ab93529c4384126e194b8853cbd51c448d313623c6b8f214e26c449532822e4438752640d71a68d9551262bcbf9535245c8a928a5044c95913e2ecb115714f2f50f)
(br 153
(br 111
(k 5 16 0x62844ca913227c40aca2e4509572325245355528e4e49a895)
(br 137
(k 7 21 0x15709f4e424c595451365549c99b2e22ca6b8b500d2943044e4bd2ec35cd30a51a4272b898a1ae27c5e88d06f1dc9953424c23d6536626c5c8cd18e2ae698ab98a2f45d9395042ae6093922415217abc92651424d692722aa3f8af9422c2b28b99570392f56d1a68e89c8d317235c548c12c414aa08952ca5ac6284c8ea35d2d)
(br 102
(k 7 19 0x59855c8f1391945a89911658849912274628590ea2ec34c9a8b3a72538aa9714b456c42aca15b4d424d1d11d5943d8d71624d8a489f89b0ca614cb92d35c2748e9122765256706f51c57d3909b63d1b1412ca2728e8b2ad623aa59532fe2ed37)
(k 8 23 0x14b0dd8c12f4a71a64f85391e2dea685d1611fc4757328e1652b6276b984f1a6a68a68be0935349a9411fcdf94925a6b84795f46c1764755b63c29d7f0a597a55cbf87134a5349d9734e42de0f28e8c552ccd92d29259423d1b2a65fca0a6e2f22ce6b99f2fe4e4c7957282c1855ca693e5045e86b26e049a9a6b8bd23a29c319532d64dc2e94109f1ad6f09319c3053916f1ae268adabe314b30b0a760fe4654930a0da2995f1022725fcaf8c5020982274d70ae9662754d0b32e452c60a32b988909326c235570932762e4304d756c182224478b92be6bace16746444827cc124c584ababe538a494d2ca9b8504c51ae8d83495717246d2d09c9662e44c95b13a2ec4d9425883494d14d4ec8d9390c155cc795f1424dc6f11b26a2e45854d0b926c4491d26e4653f))))
(br 105
(k 1 0 0x0)
(br 163
(br 98
(k 7 24 0x2942ca5288712e3395310a12a52cbd14b2341e825c608a719cb12cc2c85e88d0a6194c185e9660ca588b9ac24984dc771d40b10b11a4670b154c4294d1722f4a088d2cc258ab212166ac87b0eaa7814c7548c52c2b25347726a24d372ec5cc91ace2964d4890558c614a918852762bc62431a9a4d42042993521229d4b0932c424c9a8da2724d43d893254d705fd395ccae96527e55c2f4a0a620ca93849d7353c48d091732ae4484e4a549513)
(k 8 35 0x4d428a609392ae4b41955ccb34d4b689715e589410329ae8e8b50b12944e4a48711022644a86b9125ccb493b2ae668529450b333453b6614153c272599552ae524b887b36a6843599b28252c988b514a5a4668af4d5831651dc1948e95312e10429aa784291d12eb093b14924c204772cc2c45302994e448608cd5cc334ab0a74dd5b0b118214c339311493342cc932742e69c8df0e21dcabab20a493e53ace0a28a92cc6512e1ac5285999a22c5a8af12a24c630a2a7255d1311d28433426a669625c82a660c932ae53ca72263a8ca92714d0ca54cd70b12e435d2d0514b11322aca730424c8d15e4ec388304b1254508a68ee44cab97348c246a59672b226e49cab9352a41e4b30932d4bd08914a4ec9187130a564a6812ab2a264b4a48b527656c6689d91253c28244a6e19aab8ee29e5e80ee5e95744ca112d11d1dcab94e4d435cb10890891dc508c614e2466b91d1134949d935584bb09b8a6254c7))
(k 8 34 0x8944cd712a29a5899911355c8c8a0b0628255c248590ea4c48c959334495490b14b4494468972ae5288ea6a0f2508a701e4a50b62bc4293135c9b83308718c15eb3a82296b994f2fe1ae66891aea22c2e51312726e29ca79192764c42cab219c3685d92a136584b104c481234ac86096222c4a92627e60cb89272ae2ae5354523229a55c8c91b23492909262878a783b9ae2349b8b92e61ae8d9590c149d3514b0a53342249392544c44d7308d1b48785392a1ae1ae609623269aab66282c426a3b8971361944a92728a6693114554c52c8d0c10b13342593112a4ec469832ae34aca214849661625643351327c29a4744693126e27c5c9270d221457a264ec918992e62ccc714f0b0aae6149d93524ead90f18210f3153709727cb98629361268d8b32f444cc498326aaa939))))))
(br 132
(br 137
(br 148
(k 8 31 0xbdb3a5b43a95328498955534d497115529e448d49a609662997133296b985cc8929aa38aa9ae11212d5554f2ae24c0261645d8a98d6bd9b32bc59826c59aa64dcb193317651cb689931ed281d5851795945a94529a5b59714f1dc254a098216a305ad16534c2144b4c18b510a1764d85d8fea788b1261b4176508ee176358b3132c485d8368ee254468592665b48f0b5132154234c535c25c5e844a9e4fa7216d53427d552740951d446a9e2945a88528251431e25a9c94153cbd12d1ac4b5710bd1522d44e97115e3b97d2d21792ed4d2623122bc4b88d27221c548a5282534d58752d22644292d2d65ec3f97132e274498895943044b93e34c224d726655d2f)
(k 7 30 0x4dcb2817a17ab98594e42844992d11e52ca393f2da4c4469761668c8b88ba2145b541594c518f58454898a9a28a4e49f15a2044fc4f88f17957cb585ab021392f45d97f5942ceafa5e272b98afaae2242f4c523299862aaa2ca4c85d8a12e64b4578c535c11a4c96d16a2bc4a8a52ae2849d1a60509732ae2648c926999a506a2d44e87512a12aae97518a554c1))
(k 8 29 0x605630c154c698b3a6229a574ac983112514a5a464ec4756b05286097a5389313a4fc5689f2cc5654f09c95925a254bf96d11a2e22e2ac9952d26a4b69794746145a8a55ac4e9414dc6b8c513953c4494532260d2913746cab82088d92a2ec479295940a13165e4a687f2b21cd37163224d198316335cc88c188963c4dd9d4a49d9571a659c569614bc13b31e25296a6e60c3189f06b31c478579ae26e69a5e282598a72ae565150a2aca504a695925ea486082bd374a49d9732ae252a689f167504b294955434a6145a8c54dca285eb36336475612a628a609150a15545652d2824ecb280955cd1d4dcb294159c2829ba9215a9f8b8afe644c189f23655c97a661a616623a60ace31c5d8d726e53c4388e88111a5749ba5e53519))
(br 135
(br 140
(br 108
(k 8 25 0x9b8b2966045294428b515a224469392f2668ad9722a690829d2926a4ec9c9652f223c9f09f1d45482ccb293b5cc4695b26e4083693511a2d51d11d0a69669a8750b62d49c9652f25882c4499724587b0a5a6e5b43287b16260c631990a54a45a9752621669a9392ca398314bc94d0b2604b694f2764845895754cbb062aa65e45893529a4ec1dc932622a52f0b192618b0c63b96d14ea981955314952c318232da5487329e252b9854c568a66684ea421025882752915332e2b56527624c5896616653c2d53f60c1e429458aca4c49fac20b1534598815e42cd3915322cd7)
(k 8 26 0x9b14d09729a654275251826049793113529a2c53b59429c8515e1312ccb89392a64d49789555cc52b22648e8296ad89718222cc515b0a52c4468b50753044c889334594870d69264945488b5fc3d866ad62ec5942a692a922d44598324e6b866854887322314529312cc850b998226a6292a08b24caf05999a2b64d8c61663aea988d2ca10ac188b15e2ec18cb112aa781665cd6535a624bc8b514a18c628d9a9a64c588cd17616624d5352cbf96d292255371732ae4dcad9832ca53ca9ab232e56c5946293111e9b93f153524c19574bd29056c9b98312e2c4408a95cc538a528a2eca78b315b12652ca9a9224e5cd651492ae978a490a9493b17222c73))
(br 146
(br 144
(k 5 14 0x27c5ca8e0c66b8b9ab61b2a989b1355c457873176524bc915)
(br 145
(k 6 24 0x6140f2b18ee54cc69452ba61cbd9753065c45684a4851650c22ec1e48d2ea1dd4b1915354f1355bcb093918b4c426d7f14b21cbc8a7a2a136b9947)
(br 102
(k 8 25 0x358ee23c29ac488726a598b90632d42145993610a4486c9350f64bc9b86b25c5689393532e5cc2084516a2e45689b1124f8295491b2164368b515a3045c8891361eca7042a521c45c8890a64680e66c8ee2345c94f112164b888111e14e4289b26426c5385e4a715a2344d8972aaa989f1668e82644288926e9486926a1143d817902274264234c529ca483b8a73641844c8a73766b8970d718c26cb9aa61814a58306534a364c18a710a2e4b330a2b49309314a2d44289712960c389852ae264cb84e88d12621c368610b32145a8c11325384c4a719414e469721265685391229e318538f6a38c589b3024c4c48c529e4a4cb9350a5524bb)
(k 7 26 0x25e25229a6c8949c52f6b1852aea2cad78ad94e6b95711b26260835c9360c0b1b022bc9c9612926b89b0c662d4b2fe5c4ba8a523acb8c0ae60cb9aeb19734d4a785845694f35c1e49d2ae294a296629a938a99721352cc508592720a64386b51c65c49a2a32e14e60c9c9271aea58532ea1ae26c810a74d4a78525351264e4c4885127154a28b92c22342e96622cc5))))
(br 138
(k 6 22 0x4c48ea5e4996128e5649a855c4bda930a584af96d1725649a98124c56cc78c651d630c28c52624d4a288f4bc6b9bb28e564b0b1660ccb92314e524a78b3)
(br 152
(k 8 28 0x12e1575cc594565572924ecaa9452cccd12921c2ccac92a22c3d8a6ad629ec1862a722b611a59a362b456d611352c25345693929e0bd254c50f623d750931690612cca29492d649ccd0d267c2e4c517a5d44e99b0f653c9b09491a6b8498a726e35c7312923a5646315b0c54dc9c94d3765249d87f306306cb93515a9782754d046a9a62a420d717a4e4ab97f2cac992918a5d8b29592ba4d41655348da9e9493948c1354bc931324e4a787317a17635d1d13e29c918b79661952d255c4ba3a2b44689f29e1ac4789d0b2284a492f2c24283ca522b65a80ee4993529a524ab98b13e97aca07756c468b916335cc18bb0f61323188da9e48c5999a1ae4a4a49a928e4dc429392ae2f4b086929e18c5988b314d9)
(k 8 34 0x3341395cca9aca296cb8acb4a2d43c8c2aea4842cd4707510abc8669126c86b9628e8a998227418554ca3a3a5d8b4a7626ca78baaba56ca483c9791625b41aca9a9a0a6ae6b29492d6668a59ae1ae5a8a58d717a54c950a52a61653345094f1aea68c114b254bf9492cc615214a419956c4d8acaba4996505e4bd1821ad1d1ae23caeaf613924da34bc4e45642d5a9242474b6aa66049d95b554155296b29593726ec6b86b4a56314b0a70d93344593929e5254d2d618cba92f27658cc5059a72a28302a59494a5351532e626a90ac215b474ae9550b314e364a687b2caa392f0c65251b)))))
(k 8 28 0x1372c660c898c284dd532b260c9b1291ac4392308b44c3c9613144a45291a2a44a8991292c42829b93f4cc0ea58aaa0a518e898952b62a44089913a525730950c526c548994644dcb90971322344a9662b44f94714114a5149d9492c21025d87b16a49426652913314aa89b8b313e5bc499254e44948d133464438c5854d4b4dc999590a48d28c85651963c5257f18f2b2ad927153514b688c90e28221d8116d292968a9a42948448bb252a384cd294543149535c1666b854926554589232e64cd35)))))
(br 131
(br 105
(br 99
(k 8 27 0x22a1422521d425ca120cc597312f5ac3e94b0f654c4684293612914a484a121a99811d290cc11c5c88d15e8a88b24c1fcad11f1321c49a94b0a626c8687d252204528a915c1f45084b94a4a8998a51724542c87d21a1065084995e10612a57a962588a88b019ca123e4b42e87d4bc2593f0ae504a98970f62142549c9552bc47d150b210a54926358548751152545c8de0d608e958af0921943685f0a508e2e4750fa1a43088d0761424d85310212626cc98a112a1f4910531364ac8b07525c2bc851290ea4cc958b911a204458498ce378aa87115c23e489526288f8af13615c468930da25c428a9182204568388fe07f174250932442829487d292434548ad104ab1651392ad13)
(br 87
(br 47
(k 7 17 0x498970f219d152420ba3f93912205e2aa4998a12656825e568a588d4e4aa92b12a4983d8a666d1f08f8f64ad35066c7b47c2e8962ba2442a890a3e44c4b95602d24c5884b0fe1264883d95a0e49a8d60f621a25a9c9265ac569412fa18a9092907b2fa8f84895225cd9)
(k 8 22 0x8a8d90850419295945652f0744d92623e3495312f2ce6283c8f625259c990670f63645c88d22626c378530cc2544d9561260ee6290e021c671ac3da7226c4196210e24c4189a8a61ec4d92218a51c8982444e448935315a910a3d9290d92640ba629622ac4a82552906b51c870c52522c44aaaa10eb3894936248968a98949264b41d15912424ca0a1a44c588874ac1ac419152261e426d210921dcad03f9222c423e6285d2b22c45ca5a25a4a88f8a509b92254c9f94158d0d11f11f1dcab0c50d61648508f8a625509095454254628b18b147c8aaaa1621563d92e0a621a43a562724d83382f24c54c3b8a52d21844684a8b2214254d10c54252906b2b41724848d9552ae21c9312e2944a8b120c75))
(br 75
(br 66
(k 5 22 0x1591324987b282534aa86d0a620437a5e51c4d8ab10e44c4e4c51b24344a929)
(k 8 26 0xd616222c932e646c2c56b0ea12f24ca105726c21c4b0932365acab0930948ba5081844d87d0a6b18652e646c8989b8ea628978834549a88108312c5848991b2a65349b9212441269c89a8a1252524409414bc8990d4cc458f60ce1229983da3e378b28b10812944a49b22a47c498fe1222669c84b44393729a595632a65ac898a92529792b12b454b790d0be1fcd90ba8a523e2c447c3ab121dc418f6242b094d15f24c5581acb11bc4ad67152a38418b10a51fc14a419720a6378438961dc1f5131224c83f91f050ac64dc4087514a3149a959062ac6908a3a365ac1d5130360a63f851cc512d3644191f2444d8f6a781f91f07b23e97849a122d6b283f8979262722a44c88b5546c9654cc59c8fade055514a088d1364ac9b87b45403f58c0185747cb799112b28e8a96557c1748fa9e22a0d91ed211262586ca2614a4a82c4908a54cc175152acad))
(k 7 19 0x9492b0934543488d2842483f9161ec4286709b1423045488b2c4488425290672c475075106244a50554388fe628b122a2a44a4c10ce1022a694a5e244ab0a3a720fe588c10f2244849151321ac4584f5ec0b14ad1515220d0d0750832c4d9))))
(br 99
(br 98
(k 8 22 0x1392aaac93b1e45485ca5e284234299411c41fcc19760e24889b09e1ac1ec1fc378854bd331652660935cd0d0d6a583884e4af30e5b4c493f564a69612ea22a8489128252d5313909caca26cb094d2b62964ec4d94f142534adac60d65d9ab4b44ec852de2129997d0b94d42ea0608b0bf896969331c45c9650558a14a4c498f2fa504b686111a2945d96512e2e44da7224484a261420e22494d2b65044585f2a61531c4468910c215e3c9411023a88f9721268a8d2a6614a1883a8ba25a64c408791564a48a945215210a710214a3d8530ab22c4d84d9721362bd6307b24412c9c9652824bc2a8812960f2489550d6498488559332769c8de2122e49493926614ca092f4ac67)
(k 8 24 0x484548a12da15209b11c19cac83f896294a10a11642843a8af1562d46089910a3e890a6a949262924d5751532420d4508948fa594ba94e26a818ca81f2e66ac5c825a069682b89352c52d0d1350c25e4948514a493f1fc1fd3910a312a78ad484504a72ca2da594ba838a6a468ba84996b40c359760714d446af611a4ac4b53952c484bc85e4568af172284558832ca819932564a47f276978ac84996d515630c4a8a1269496b1565cc5155b2ae53c9f96d29252ca088516a2f28695526a54a3e26a53cb58a4abe4a4aa95315f14c6041acbb31ac985db461552557313565c555210a0aea4244592d276bf89793528a4dd7b15a8a83589f0bb1f49f89c8ea514b2890af24b4484a91212728f85929642447d0d0754bc4b44590d45450a6615a0f29484589b1721d43e9264b513))
(br 93
(br 129
(k 7 34 0x2055f47c1fc4f96d2c25ac89a8e55ca795b07f4fc9993b0ae6bce199b19311a9b8468aa61c2d8578a103591f1eca73144984f956147035a3e9c84b47f514ab93f57c284c530e4ec1fd3711c2842ca4bc6c95728e56c9d93325cc38693145888d12d0b6538a615607f1d49f1b2388999062ca4e569121272424538b52aaa08389361622b4a912d3040c14e51f17b5649b93b1522d2ad96f26659535)
(br 137
(k 7 21 0xd62da6c8972ca10e36435a5a126ad84695a20c594771212a44849f13609f5b53309f3045b40e25e55f16a5943d93e554d586130e0fe9b8af95614c41861ca125c12a1b43287d1b21a42c8810e23d83312615cd589b156628558ee126548628710d6174528a92bd29)
(k 8 31 0x5524c874d426a979362841ec10d20c469592ce63c9092f2b6595834d45683b1364dcaf08d0f65384b04fd352b661d8313f2344b87b38668c571352ac24c12f20d1528e47cc989b2521248703329c9b8ab1425485789b13525d4f03391a26c3a89ca6a3044b8a127c56c338a115a13e4d84692e4bd5f019caf08d1c43d92f0ea0fc2389b24c3595f0ae1dc508a714c04a87d1c41785b27c9b8810c22c44692626c5094d06a1244b8c1858abe568425830fa4dc41982182298509521623d8ab0d606160c3385d0b22a4d182f096438a72f63f817f1ac978664f93730e1dc5589790614c27d632de1369f8be9093261d45287730e4dc9f8ab0a620c7f15a17d5644d47b15a484a70ad12654852ca730450a6616f29c5283ba3e12f25ca590d23e25e498912ea1745310e2a4af8958e253c4cd3f14b2bc2182bc0892610e3b94f2be204548a10761ac53ac626cc5)))
(br 85
(br 86
(k 5 13 0x16209307f2c5030e2454484872a64fc1d8a757c8989b)
(br 138
(k 5 12 0x2a63145887f08304698a4989b10a578a992e0be5392f041ae654c7526613520c9f)
(k 8 26 0x5e49f2824eca590d0c116a22c4b89f03b11c3b88d21a1629da725245484f83a89b0d22855516a1c4608a94cc13e99862962ad89cade2064cc6284d8b14e446aca0870de174428711363053925e2a45309510321d0908711a1fc47c9f12a2a4bc91b10259447cb120c0674b56513ec98484c51822a44390954c13eaa8c10e25e4508830de2bc2988714147c242aa9262669782b2505552be4fca48ea234a796d102284548c154d2912107131252ccb97527e2853921212cb69331062a44f95b1828985c87f1032b6524af2ca634508851525fca989522623447c9f136488294548c120c428710588a920c8709357c57cd121210e948588832e42a4a10ee0ce4b84193e0e227c3da26093234848771222144b9132542a55309f4cc2065888d2b6182499592be52c418af90e2145a8a12a653890840cb12e42c8692522428982591b1424389494554c21ca9a1a424998a931547)))
(br 98
(k 8 33 0x2064887d14e6542c9411522345c84589121a5148a86132a5cc2d84b172234a58e212914e2e45885f0d65047529647c9d92f30e424a28a910a4dc3785903a8b24b84253940c218358a3a424ac3e94d244244aaa6a0164611169c85f28ee08a7256969150b7a56868f614a244a395b0fe10e258ee0963388989126c1fc4289d92b14c29c56c52d472ce2c49b9723385c8a6a422ba94909282272b283c87d4b49a8ea0ea4d86cd4723e0a68689b22a58c4344d879116b29221671522c4650e22446b03aa52aa83c8711221ac484b912c93)
(k 8 26 0x51c126a2a3e282514298912aa242bd9370ba22aa98a50b22825356d0b3a2a9595223e9c89caca1060955156d2aa524565390ea152504ac9621068aa1a1b28992d1130ee60c908498e256410a5a4832a44a8b51455949684fa2a106aa84b0ce1d52903e8a51fc2698f0b65343088712e2d4468910ce2542544a4c48b92ea38835ac2534931293044bc3f93212924d3908711ab283f88b21a1063d9a323e106c19551320aa4a96214a2e6498c991a2526087f132538a38c18f60d4528770834a420d550ba264a94d42aa6d44396b15551c9796f27652cb09372b63044ca6a59c5696331a2a44dd791375950309322a0fabe8751535ecb3854a1a40c9b))))))
(br 96
(br 83
(k 7 19 0x1545497b0a4966af93127e55d4703b87f4ac13e3f9660f646ca9a6e2622cc4995343410251c9b90e5da1e0fe8f89891f2ce52d031394b416622cbf91b1322a49487b18e564b993151c81a4e24e2c5331650d159d090b12564d8a38949364cc0f28691b2625643a9294d442494a6e0fe8f8ac98e1368188d95721e48d2704c47f51c40c6126649c4c93758495)
(k 8 23 0x47c2aa4da5213126d652ec818868ab2c42f89a9032ce2a6588712f226c899092cc3a8848868b120c5ac20c5691a898424835942be49a5205344c7510910920d230bb21a4d858c9b0f221c9b92328e8785345950927255c8d9364355312d13628e898568be8189b90d20626ab096721246c8996609a91a44c3095512a594bb1362cc3a91b1dcaf1131692f24c45da1a4253314715a40c4352b49c0f61069793f0f21c42b894aae5549aa3e07e58858a9e26c439a627217b25e8493928e21ca58792ca114428950ea5844a55f2fe2128f9262be2f93520649cc7))
(br 141
(k 7 20 0xb52549486b07e1e43790a4dc59d2b1672cc9f8b10e21a621a4c84a9b224c548750a72c44188e93622a3881a50d2826292f0c54a45595e09c95e504b08ab2c484857a5e67c999291ec31429c6296615e4d8438e229a958b11651ec4bd2943c4bc2ccd922a568a38699b2504555292662568a92f1471414ac3d9332c684857967524264710d92b58304d4932bd21)
(br 86
(br 147
(k 4 8 0x1030a7484699492564548e92d)
(br 138
(k 5 15 0x390fe24d590a920509156106ad8772aa23eb58ab92d26ca78698814c42bd65)
(k 8 31 0x1472348fa125244fc2142a48d4bc930c71d44f846a424b418e2f2848d62ec3a8848529594bc9985f242899532465ac45817caf24c1d84711f2ac0d66649f92d0be27d4d156b085492f20c2ec771092cc7f084abe2ed570a94ac4dd0f0c70934dc9f92d2662ac95843a0653854852d372764b49793316b25e8985d9661d42acc725627d4d56c15e27d1f0ea28e879131c45349b93310e40cab92b2ca43c9093615644cb110f15626eaf9133644244c56517d52c909591332622825b48e9210aa1d42ca4747f5e4539592628f8a29232c22e44896211a6cabe16d47c988e21a326eb68b113e284388b343c4249b0132afaf2564c8896ada24c5e51d1b2584a78fe5283656d61425a4c55f55426d49030a3e95825c579095b46c89f25a294aa9a10ea2c5134e444c3c94514b5e410607565c6886b132504269261741856347c6396129e4c489889a6e26c40a5e534d3)))
(k 8 31 0x2524d9264e43b88a92e5b46754f2ca23453853a8e2a4819550979a663c9b8872fe5d4bc9652aa2d48a96b0af2beb98b98e21a6328d12ae1dc4bd351528f84bd094cc24c9989b0d654d0d034c532c6554af91d0ca55c6890d47d1315f26a44c3b9270e21ac31d0d15222a69846aae4f84a509136598539471661cc4195b0e21664992715227c86a1e10d0ca55c29c8d17257857ac256c999271222a45a92d22a34cb1079095a5257828e5aca7122468932cc81858a2618e9387115225269857ab6a6805992a86933252294538b125e25c46a729a92722620c8a8a91a640cd9))))))
(br 135
(br 104
(k 8 29 0x165432b48988321c0fe28c51c8d1221a487226122389760f64d8304bb18c23460881a864d4349952ccad82945da866c8d88a38598b526a5d9230ea9c89cad626c569270c129c6c93e12711f27d394a447cab84dc952bc93a762261761768995e11c9b9270ce1ed2f1470d92b51505f0fa2844a8810d21243b89c8fe20c2996b25226c1bc84a5e3642b5150ea19cb188b0392bc18c9a8491363d8a725c21c53818c599452bc4da860f6978c112a0954bc9197b0e61c51511f1664f93b26412f2644395e2d4938a514e27cbf051d8327c2b90d09a4f4948610ea5cc599632ae50c47d232424dc8985445509248cc38c12520ee9f89194e25e8493706350cbb0774ec5f897a2a65897891a8e4ed1b)
(br 132
(k 7 34 0x2dc13d2ae5394b0fa534509451324a4d197f21c9c8bf8284ac969176539a527251d370428b335e21d3d0c6a184a96d1dcb754c14354d3d59c50c5985115a59c24ca2a8e518b38b326c2dc972d6040aa65b89357c2ed3b02dd7516a1eccaaa657c5193b54428d5b094a9650cba9672deb888313e16d51caba3e05dab2569631329182ec24caf5cc1dcb713216e4d91b43427c8689e96e2a44ec9732c14250cbb4bc21cbf)
(br 181
(br 83
(k 8 25 0xbb1432422a656451c08c9caf6a19731469b89897e28e5096e13f0874844c53551caf08aa864d4b485b97e28c5d8af1821bc430b497f29658c5196eaf8484a68932b6554a28672a246c6093f51d6709327c2dc24c950de26c5f8731430ec5189f32c36523057a7226a60856996196589271462fd1f11b15a1369b8651532fc5455b23eca806528c588810d25a442a8e1464c8c1152439551b224cad8cb0ad27ccb8bf0de49ca9a060459b228c9f96e63c819631260d918f4e4a88a32dc4c96713e56c50aa62544dd572be2c451ccb0792ec26d230a317e2851f18246d0d)
(k 8 24 0x4589b023e4a8be25254c5aa2649844c9b2c42d4832bc15eb989b25c5cc22d532dc47c5888209307f27d1f2b407212c4d8939960544091b08b2b4b110a2dc519312fc4d42fc4851315b15948446a621e4b71210c24384fc354ec81826c5a8ad2dc2309b48c2bc931132a637824caf2462f849ace2b64f85bc5f9361fc3086f2422341164d92e1323c8910b727c65c7116217c49a1a28e5a49a88d0c21fc3788b21a27cad89313649c830b716415a5fa3e0992fc7d364164988908aa9132b654c518472dc91936132508830ad32c4f87d04d996b998523e8a821cb709f28cbb))
(br 143
(k 7 22 0x5382bd430378d395e58d3f48d790a924c17d5f0ee4dc40cb324e1392862d4cb93f51c939a3434bb849a761664ec97086a725f81472c49e87517668449a7248d790bf29c9f0b314630a53838996166318a924e2fd670cb4d412314c55cad2ce4dc3b94e22cc79770bb57c9493b30432d95)
(br 90
(k 8 33 0x731432fc0a72dca8863136244d08a10c24bc4a9594f49c89954c29d2310613611c2c93126e17c4087d152184438970de2949188344c26244cb71d44a4c113717e4e4a309917e57861c5e44dc899429496e2a65489bb2a09b2dcd90fa20c930a997e1ec609620992fc1c53713e24c518c113129c3e9394d44d444c9914e5ecc499d1874c4b8a2a17e29c8a9391353642bd1b59c31e53853af226c3a96726e25cca8bf32c4c42fcaf40c2765f91310617e5398324627c498af157236a395b09b0bf2dd3914b1c42c4a318216265a1a17e26c4f96605d4950de50c3d9422944f8a71360d24a449aaa2044f497a6212ab8843a6a10228449b2a1422550d2dc2ea5b8622c410ca317925cbb)
(br 188
(br 138
(k 5 24 0xd948c5989b15e5543e87712e24c4f92925e2fcadaa665cbb92727624e48537262226b38cb)
(br 86
(k 7 22 0x1b24c46528a2624dc9185d8bf30a49d6713932c0fe30255c369c536a16eb288e3c89f8b22645489f8a3b4a6c4af8552b66f4b19272ea485592a213d1b24e4518512ae56ca89650721644caea9889ea06a189b83ca866244c95b51422c9893e2b25a44c9272a6aa8918aca8615151d312b624c4f8cb1622fd4d29c3652f)
(k 8 39 0x13926e58cb896720663cc189b81214f44caea214258b32b61944d8a12dc5494d50cb392754c2cc90abe1652057f09f96e6553113e09fa7a54aae25c57854cb754456d0d0ce5380a7564b496e4c4af86f20659c26493152b293d24627ca6851d3909658cc18792b24c45655f2ce14e4986f30a48c938899310c220cc19032ce25cc294750c9e90a13750d210ea6c871004b51ca28432e2254b750c1e4591593644d86708b58ca88a11761dc50d310b74344189313e2bc8194e44c7b06517e5882729094d01fc871e4b695129a0f25b8590de20451d652d2564938a926e9e96313d55c50c93a0626c54cbf2b624c56d0d29c4f94606c89b1624c9452469c9551f427c4c89095250c13cb72ee13e5f89112e2eccb15327a055d7b17e5baa65544d99724e624bba6e948a19372529d86c836a6255444d4326e40d2f)))
(k 8 27 0x7327a13d22aa18a169cb71262b2c789baca4d44f4d3a361f465d0d3522b6010aa196e9e9b25c4b4aa65b4c492931e4d44cb221265785654328eab82b2a9a6ecd82a69e8a12ca4a4499632dc93abe21a0b750c472ca1cccd8bb27e56c8da6221a2ec3287332e1dd8307b1762c4b890d1474fccb1572a6818ad93f26a54c9f2ce1470cb43421d3d5644c89895a46c8a8645212ca264b895914d4c4528b136455da948c46c073164a1aa65b8413524c4cd856b06286ab89b13220c578cb14640cbf)))))))
(br 128
(br 143
(br 151
(k 8 26 0x3044d4d105e54733256459cd95445453112b5ecb888327628e564b295550cbb8a8aae61444c770b12a436427c9916a2c42649511a1a23e8a94d4af096a6a9b81f4569092bc9705189187727ca19a25581469a849264948a92122a21ccd926e2b45454b0b55a45885a8ea4ec4284cabe5f8a893b10a24ca59432c60ee5da6625a52c9d93316a132438a92d21a29592913b424a199609917e1843daa22146098526e55ca584ca6a2ce2a50915150c50d2b1335a42647d2522d4c7)
(k 8 27 0xa39131464cc9a93f2522a427c63840c5511a4ac8a93316a658af1414d4848d9084a8e2fca926e2ea124d355c30455c1fd75564bc8d948c62460c15260a9659c898651022944a8bf55c2105389a9526585fa2a17e3f8d315e2d44a8a52641ac5f84888111a254529a21dc308bb0fe3644c86895e388958b594e2264dc9995f24e608950fe34c34cbf21427c2fc6b0a724c588ab8c721c3047515e254528d92b45582a4870608ad2ea52cdd91321c4d451ca327e1fcd12060a721c9695711a4d46c8b11524a4b18994ac2b4571231bc2b45f2bc40c518539a2558919a610e2bcb308992b51d9712b49c51cc714b0ac90e2845995525253996a186586389f1a22bc53a8e15a5293712663c9704f8bf1622656b0ee25d3b))
(br 147
(br 95
(k 8 28 0x5497912e364699410fe27c2d53512a1bc9096e51c68869a6616e4c89d90618c8189b88daa661ca088b1a21fc95903242518ad92d13b12d4d5d128e52c2a25bb761514d4b48852f24eda506b4fc28d210a35fc4cd030b72665853d06f46c0e6a990321c3da5e2aa1ec56c9f10e34ca08a7256238264b712a2c2539351621fc5e4a3306484ba9590c652c46d4713e868b392f2b40d32dc264630b71ec6b17922c9091b2d634427ca701a9165888d87f1a622c51c978b52c44d8ad14e4382646b4ec29c2665496e2d43f92f5a41623446916a3a846d5512f4fd2932c1163645492927651d1b13521a518632062b4999561322c4358452ca132b596115a244558b51a222cb3)
(k 8 25 0x27c21c4ad590b32c494842a422429f8730b58d11a48b1020f65a99627ea18a50de46c0d24d4c12f24846889b2ac59cd908b166518658992b49b8a38658658fe30434c5f0de4395b07f27e9084f4cb2824d4b793f13c27a1562f85953f2b44d8a1182538b51660c3b029e8de13f564992c22429994150c14326c9993228629d591a62cc9a92108b1a43047f25434c6093f1423649494116a2649f09513d564528b52862a49496755c1bc9a90d2521169091b13e5196e16621c90a7616f26c569212ce1325493d26a0ee2a4558d92861fd5b146978154b70b719c519511160d4568d316221cb085b93227c8d92e27a2b24392f0de2d42c8a093d4a45fc7709b2541dc2049b1a63043d86f13e4c85b9331529086089f87f26d3709199653829c99242254ad09f4acc7))
(br 151
(br 99
(k 7 21 0x992a4988a12b21965a81f4819612649b0b2206af8b3a6a18544c359332dc26c418a12ce1954312d4dc56c54a7a152264bf09922656c9b93d2b227c264b70309329195a2260c24c8d2142164359431769585654338217550d532ca55c4ad4727e6545d54d12b16532d3d12328e3b8b096e2569b95b07b2fd09026d094ac5f9372d64cc5bad20b54ad29)
(br 95
(k 7 19 0xb726c9d9a90cb96e51cac8b154c5fc6b0d909886b27a5aaa62b41d4cb2c2a885ab124dc44c9f9a22624f8c3851d9530e2958b4ac555210a89322d44aca917f2950315116e344588439b228c9985293e5e440d59156b3859c6b0f61bc5b837af28482445aa565643d87716e4cd35)
(br 132
(k 7 31 0x1063fa562a4ab88d16e5789b0e615e3d8548ee2562c84c89b1f4106569760d6499af23662cbc84109e1361dc5d9461065588dab625616e4d8bb0e628c5587725c4ad371652840b6a1aa616148ccb12328e4eca587d26654ca698b2062849f)
(br 93
(k 5 20 0x812d43d8ad12a21c519532d619c9096912e40c419372563449487d)
(br 65
(k 5 14 0x1592d45289111a26c2d43910a5e4b489715a2a43447d)
(k 8 27 0xa18584ad96e4d85bace0ee0a12dc9b122cb9853524c82d5134a444c4d8590ea2c4488a52461ec9e9594ac5684c8fa09950c3385f26a1363b8752aa6884a45ba264ac7f07d1324b8608610da244428b10ee284398971a416a89a6622613644c9e96a65826d231471cb584dd9a913657cb592930a25c3f8b083e9a22d43b87b11a2524d95e89889a66bc8578cb5a411a2841ac992622529e8ad2dc4889714a3329a96b24221c3e90316228c4d92b2a42b43889b1522349a81872d499a264d86f09b48c398a90fe4849a9672dc3e94b1434ac1a29592e08996e4dad61a22b4429551432564d96b10e25ca336444c2dc9a9612d2254b50fa236948a92662845695606f1268983f92b16e16744d5f16224c9e9870a3364549292d230e345151674b49d868a9625628d5b2425acaa95e1b29984c93532c48cab09940c9f0af2f24c4568a12ce1ac9592129654d37))))))
(br 81
(k 4 10 0x24258c5384da464549a8a1ade3445692b)
(br 129
(k 6 13 0x5485493f0ea2543d95a0d626490a861332be22cb593e48c5390932c4d49304fc5a8931624f8a51765492355c9d8d9)
(br 155
(br 149
(k 3 6 0x4992327e1bc9a93b)
(k 8 31 0x226ab9652f64d4b184d84c9411828994311615c9496f0fe56c3653310911317656c989332aaab929254b3853454a26b98a19132b444d3d0955ac4ccbf4fcb096912327a8a8998734b45842be89ad69096e0c12664c9292d22265494314725a4ccb48472b49a84a8a096b2de2eca38ad44cb4aea1230b755ca196b2622b53f07f6249a9472d2ac95f1234f42ec6f0b51aca592113d2423d8bf31c0f622cbf2c21dc59d7711a5ec4d96328616e4ccd31554f443523162266266aa89310e2bc3e8d34841165f93d15a1dc971a28d84c8af82fd5f434698912ca8d96108b5ec1fd5913f2b42c9531132665ad43153304434a992e4a42dd0915e3445a9352cc2363b8d126a2c4a59214ec2ae246af86f0a6504598a9a7a10927aab92a27ec48b0a864b42b29f95f27a9a86c959484aa92931e2465049e9352864a4aa9592a62ccc79612fe4549992d5ac204bf2dc2dc535231264d4a1a8e286638af2962c4a7))
(k 8 32 0x34c459132ce5442646c8358a999931e6244c9695cc8498b2ce2e61fd6b0961d4a38951b244c598ad9a68d9772dc46c86a560569525b8998a72564c9962a6196699222a62be56cb49cb0ce2b68996b46cb199b26c2142dd1315a4f8958c64d416a4f5132861a6998951130a694344cc28a90fa4095f2d620c4f93213344cad3124843595b14e29a6252b12b286849690c14a42844a96b1064cca19692124a45695b0b714a2b4412564d4548a090925a56c9a88327e2b4958771fc44cb5a9a2d69085b8c12122784cccb1132d4a18872d21ec56860a123585486b09e3049a94ea38a68af16a2944d93514e5f98e06c87546c229290bf294a19652f22bc309090fa3445389f25a2d44a9234fcb093513f3043d8b12ac2cc458730ea244318aa9a6132998950992c44f95b26a2b53b)))))))
(br 129
(br 143
(br 151
(k 7 24 0x9515a2a4408a110a63cb18579392ec2a4c1424234578c215e3e814c2f8a3152568af0d25644086f0fa4b85695616b2463f9672c652cab947286234cb05290e2acbf02f9261ecc79632ae25c5d8c134459c438612ae1f42b4998bf10e305510d24c4b48a91c412351c638970c2578a109320c5f8cb0af27cb188d2644cd351352865a8439352561465a82f142304998ad2c417e518ad14a234a19470f62acd9)
(br 95
(k 5 12 0x1561acb38750e221451858a861564d4379b2204528a7)
(br 145
(k 7 22 0x29c28e5394130a5149a8a132e2d4998539969c8af9560caab85453931c5cc410a7344958578a728a0fe5043c9451a24384698255c29cab08731cad0ad16734a564b297907f28cc28d14e4498c12ae2a2b1a1214e2ecd901bd5712222c3887b32ca9)
(k 8 23 0x1760ca9c8930b30fa5dc9398222c27d090a613e568992ce1966394306589c93e329972121964c4aa8972f22122bc9f2b41963296a19b29d8707f31c2824249f0bc29c4106313231c5313d01f2b4930a2846a125cc5a8cb4e57f02c4a72b4849566541529e8ad038aae2b463a821f44590932a264c1021c7b32d2b05387b21c29cc11422cc5a86312e264264c70de0a721ca3196a1a8e0cb99622c870a7264498791b242426a2343896609ab325fd512da27caf16d1bc2b4c10ad31c1c3194b30f693827c6532c24ed3a7a9c8659790e22bc4995213d1161f45a90913224c4f4498be27a6c85995e4f82f86531c51d1317314d5f0b116624c2b4a726a2a4254a315e5583f8ab2e6644328a3a1257ca595922610e63897132156588a39b232d435ac0ad14e17caf12652c599550b29464b4959412625acca9452aaa88c151cab82ccc149c658a18cb0d22646c91a25cd1))))
(k 7 29 0x10916750c056a561ed2f42426cb512f4ccab86f041a8e4f8af12b5fc2a4c12766384f90a2864c824653a568693f12f44c4acb10ad2ac5995b09f89f0bfa7aa38950ae56c27d5310220cb38a529cb789f9562d659855a8615648c3f89b1bc27d2b12e4ecaf92f49c2644bc0d665aa24f4408ad0ad56cb110a1fc528ab0e25f85892728c26449c8709617e4f8ab13f2b4528bb0f651c919b21760a0a566098e256998d91662b493))
(br 134
(br 143
(k 8 25 0xaf0ca3041266089f141194b58a924e1bc53824c4f9652aa4dca33444d4609276142ae4993711a1dc6c8a724e5ac548b52642bc84a860931846c8752142c62a2a195e2724f8a1a265ac938f6a38a88c131c182a1a560a312b0a321c28c7127e578c750c544a92d65e5230b1123304d301665193e2c43d8bb2e65dc4a85318e12657a724b828ca18a1a4e9c97e1a20971ec4f9464cc1c5790bf1d44e48524628e498a92561dc5d8c12824244dcd318e9d8b588489f4ac48cc70991ac4acbb13325c8993909307329c13e9a8fe10e938692124cc6997728644c919a22464acb127627651cc488512e5a4ca8a314e5f99613e44c2c87114e214599430d225c4a8409b22c42082297e31cab)
(br 81
(k 6 28 0x5f850d2731e0bf15129d2727217e8d9710a717e3f84111b22c299b22a6b08b0ab617e4d84c93e5048496e1845885fa5634c21c9199617e5bd131562bc498bb)
(br 88
(k 6 17 0x15227e2ca8d9610ce4cc32d2b2762b24e42a5470fe08b32c6310213237a4e2366c97e0f621d230bf2cc5d89595e2ac60893)
(k 8 30 0xcb0bb0ac8a948c9584132c3c92115628652c908c72dcb38a1a721d4304932765cd4714744c51c2ecc72269b8b384a822665b32226ab92656c9398e17924c9f9411a649c37a6e1d4196bc97628e255690bb4ac909430b742426e498ab24e5bc9aa72998116999391a2564c1a4e28e4c895a7e4dcb18531062acbf1670b70f65f95114349cc895b12e16e908612268d88d8c116e44caf03f85989395626d1b2fc698bb12e1c42d64d812d3700f5132cc358812fc1ad4326a0d444c8b14b1cc3f9321320ee9b84ba4e204a396a0a65584c91a132548908d489caf29394e12e2b23c93e165644ca95b2ce2343883b9331a654cad94b2ca48527534b707913346c9304dcb50cb9572f651caf96b0b22be32a6e46c9a9713224c426d432a2539332dca591313e3443e88348c2dca18d32363d88d95e4acd9))))
(br 91
(k 5 11 0x167454a581e5592862cca5a6627e4cd3d2ca544948bf)
(br 95
(k 5 22 0x3f8978cb0e65b44197326658c598659a618c8d93716a55d2b2d610e9f89b13f2ac9d89f)
(br 75
(k 7 22 0x28e15234c57832d1f15e34d2b09326496857ac226d2f0cb2143445d87f28c2bd3729a16705a946c88691425044c99d2da4f8af27a614b99434e4558358cb54c18e24ca98af4bc9696b09f4e45594d4a41524ac68831d5f4e51f2da584a68851362cca18ab28e4dca9a6646c46ca7)
(k 8 34 0x2b20ad21c1432bcb895f2b22452327669cbd87316a17548cbb1571d4ad98d07f4a49e84d982978304c734d2b15329c55833a2ecb18a54bc498a74ac9f0ad26e24c85091a6e9985da722cc5cc10697821d2b50c2ce4ac439a922a918992bcad07724c2f2454ad12a1ec4298f27e58c438bb0ea4f8a19a20bb50cb30b355c4fcab13908707f4e53f16a55c4e4c710a1bc3d843a562a4498b329c171344af16627c9c8ab34c4a41ac1ad2f57c51c1fd2325e4ed4305398e1564295212f254428b32864e4d316a60a3e53434c9584dc24d2f4ac25691a2a62cbc895a8613c50c5693d0d32464f8b52768f847d2f18c47ca731c47ca91231234bca18d624634d4b32c59c94a3607f50c3b94d2f22341234e56728605710e1dc5395e958d30774dc51cb3163166ab84fad609f344cb1568f88aa36286a989b0cb2a4a3)))))))))))),
(br 111
(br 131
(br 144
(br 172
(k 6 24 0x3c8ea09511e244a387127e578971752aa26822caf1cc2ac672860ea254a39432ec2ed2d09715619c3f1531225689b0ca9224b45699615a5c4932c41d49f18d2e46749aaa20ea2a25c9a529a654578950f20e485)
(k 8 25 0xcb28e27cc69712aa24c55419c939622b48b07d6944d4450ad5b42bc938691d4254ab01695a162aa8712fa3029a8ab5d40aa5889b25c5d4c703492a49c9a8452ec53d2505889519e6b54f14f1d4b68ad1564889a97118d5d4aa8450aa4944986f1565b59504885553c6789f0fa2ac348a8ada4a4d090209aa5aa79721432465d86795a4a4558a1b5a5f42849490212aca97109561422848a4a2e50913d3425449497108a494a789324e24a5c41e8b924e144ad0ad1a42847d10929ac0849ca16544a87b072428578970d21844d9810ea14f2162ec5787b1223a83a87e1dc9c84d28451c37896a469489c8d625426a3e8948ea1dc678951e442c5d9515dc4e5a108f1261bc5786b1362ec3b9620f22044a8cf1761dc9cada28e33cb91392acb5))
(br 158
(br 88
(k 7 28 0x5293b24e1b44a89184588e2756d08f26c438992d22da378931231649a857c9526a56ccc95a176928229872fe56d571570a9a3e4595615657d8315f07524a37ac62721c8174508a52ec3696b0bb19c559351261bc7b092ab22949a8f223e65447cad2162844d8995544e49718717948c1dc412c615a938bba8a60c48c9503391e1dcaa8b22644d8b92441963a8919761144c8b90b2254a2a3224a564b495f1231648c92923e53d47)
(k 8 31 0x4c95651c0d692899a462542284caa22ca3c87526a5683892729412a9193f2924e4ac92721214cb19c330e694c88c70711223c96912e2464e8488d28f8a8a5a14a25c929451564d52904894a1e4359b209148c6108f464274a392528a15a26c4189192a348412e211447ca526a12a309761322c6488670d920c184bb1231e42949f11f32c27d2d136144aa9191741e491ac22a228e8f89f08e48c2142c94525a2e9750aa494529352c25c89389697f276264b09352de529392a65ac4995528e12a4d4bc9472aa4a44c87918e2bd2313b0ba2bccb0a794a2bd7106b26a24e8595a24e5c82b5292ac254b390e2c64e4a3a9a0a54249713b2e2524ab963132504aa94329a4fc4ba662aa51c9a849ad22e25682ecb8a9e9189708b2ac5c92747ca1))
(br 88
(br 193
(k 6 20 0x9f9290ab4e4c09772b2254b694d30e57ca183584b8e68f95123251c53d931762721434e57b0319565d89d9225fcc989c8e64652714727e26d63)
(br 200
(k 7 27 0x58cb0aaa4941dcbd9671164fcad97d2be58ca9a720554e5272e20af1266544d8970af555351572acad94d30e24696893b1a12ab889cac642c2ae9c92d494554568ce0aab6ab215acc85a9251356552913b11625c4d89495a2c24a527053494a52320812765581f09611e918238ee57c154ca94224e5285786d4a41dd2512724a5689b2ec01110247877494a88b1892ab28c9271710cb4649b0b51645c4a514d2464a8ad11950c9112d142294b9)
(k 8 21 0x1272ac22d5f07546457d632ec22c6f16342c4ed8d12e176465231512b225c919571330f6d0a8e2b212ad8922176176acac22ca2544992328a2ce52ae21574ec25863116122a29272d22ac51cbb29e4b49aa4a1234b4b196727e584b884ba4a544a29470af24450aaa2762e49693f3122a6bc99916142c9389517115554ccc97b15f51c8588b24e4fc4aab228eb68a7a8608251c5cad217615516438947172929612d25954515915958c2e5711265fd190999765549f96d2e22454d09d14323e664bb125584a39af4d4464a39715457513b1735b447d2326a2c69283c9612ce4fd9d0712c2cc89394257c57c929232b6ab8d49221424d44992350c2da59c714b458459da928622ca98a12ae5b49f95125aaa89697d4a539)))
(br 172
(k 7 23 0x4d2ec5688507a114a882ac9d09d214950124872b4751095543c93931a1f44b8418b6aa25797108494d0ea4a841a4a1e44292213b21a5155124a49cc684d93a24a3a8ab151504a50ad5e41d44e90d25a1ac288312aa26c428411252045d9b21355444e8912e42725149a97d25a0fca889b3022e4af9412945d)
(br 146
(k 1 0 0x0)
(br 46
(k 6 19 0x2849394121a4a86b2461840ea5292215e4c9511361225a9191021225c8142529b219c6383b0c622c3589109527c4d95110a204284b51725d879)
(k 8 29 0x28223e1d481141123424b885da1a51ca189a90e1b21dc9f126508aa95626a0a11549d2d447c8494d2da554a290d5442041c95a2925044351f2442464e87546412a2e4c69452aa25a559512524397111e25c4f8af0a7a6a5a939075096a4e9c82728219cb88ad2c6424a18a093b35e26cb89550f64cc6f13542c5f52904f2ec4f9421533368f89d51c4d56b03b8cb0b626c4b8872121d49515610e42c3d8bb0c25942ecab28458d294342585d94a12a1d4258a50c64c84a85794a264408512821ac4f90b13a4a4d903092a5ac188750a212a4e8439322bc2084b464254aa96132223e52850ae25442896d2323c8568db80a8394d447d47102508b909b0852b457a5215ab5855a3209c258a894a14257cd91272642b4528f23888c941119594ae9512be554a2893a7210e3c84b24567)))))))
(br 133
(br 149
(br 95
(k 7 20 0x167356424909451674fc4a8572be13253cbf95b2c2514af94149c58c9395f25aa483492d51c58ca50139164b82651f2c21c45892d10e22c7714930e5aca095f0ae19ca394512e48898af608b51c3b9631061fc9381fc991065b9b211f1641344a4692b4528528ee48448cab16a10e2acb10ab1166c88609121c244a528a2c4cb)
(br 85
(k 6 20 0x4186158c2c57b1720fe3583716710c1bd2134e2c6cb93f12119c2853d09763c2b8428bd845b229a96516a244a489927a63d2708748c5284097d1694d425ca503f18458c3703f49c6148b12148c95)
(br 88
(k 7 19 0x13a06f22c3e8350ea0da33942494275750973644c8b51220de22c4892a1722f85089713221c3a84b1222d44a9231dc1212545c92e58c29ab192916ac389aa4615a158b193f4ec93a3e0b514a4b44a92e0eeb18ad2dc4c4cb)
(k 8 25 0x5b8da15a4a93f16a2941dc9f09d94a244659311425544c8b916a4b82744faceb1832d6760c5d46b0b392a1fc4b8b713a2d4284b920c4581f07714d55c4594327621c47d6d28a25a9f85089daae0b2a897b25c338378a22e2a38c8a4e14a2e5c315516e59cd592929a4d44c97b24e98852ac20a149d411272453d09395a0a12944b4ad17b32c48a7a15a458b511c15a10e4e98d59ca88b3a9a22c5d4b514a4a57d03b852ad612e1dc9fb1e22c5ec2188b61caaa7a204568b3b0665cb194f1312ce435270d62ca438bd93d116a384aafa25a5aabe0865ec458732ae1f453cad14219cc88b50ee9185b89712a0c64a4b50732b4a085093d48c2044aa5a27e0ea8483ca5a4f84f841942458614a127abd83688332c55c2e49724e6ac504874ed21))))
(br 86
(br 143
(k 8 26 0x2764b54704753c2c5271562e261c529350a208c9487509128660c7f02723c1f8b28de34e55891aee1cc8b0458915941fca51291541d4451711b421d551272d56d0274fc21c938b29514fc570bf16211e1e527126c789faae04e296478b507a1222d8be94b1fc4ec732e629649cab1064fc58ace2b25549e8932d64d4a3a420ca20c528852dc48c1c458d3152c49ca10794f448c7306b10e2d84c4a88b952c6793b2ce4f45b88e2969098e27a2c4968438ae1229089ea1249c95)
(k 8 29 0x4c428541252938a52d66149f96f28654449d651412fc21c931962ce9d84c5274b453c989772124ed710d0a7a14aa1abe27a16350d672e2ab8989415641c49502848b49cb10d38b24ec1295d51c1a4b29571622d4509225540a1262a191668cc784b0ce5dc5fd4716e49c6c53d0a1a5a3f8ab8d22625a89a98e214488968bf122b285cd315ec1fccb0c709149d3f48c1d42284253d554989471724ec2ea9e9411226158d24e908678392ea644a09270aca5a988968e2262b885c9274ec65831a7a24c24e214632c64ec4f43b19655cc78a52446b49a87548424c458632fc09355c8b2c525))
(br 163
(k 8 29 0x16e1325a83384aa9a484ab9351c15c57710d574928bf94525a25c4a893a424d4b11270a147d69067091135174b112a9e85c5770915349689534e1c419ca11064e86e49118e5345aa8612227e58abe15f574a505893d16a489434ec0944c52724a4248693533248c279a72be55cb09432ba5046746b058a4616230ae25a45c4a588f0b122c4194d24e9684590e23e2c5671711229084c97125409e244b128220c2b89514a1a4658930da21cbf1d458c5088334e294284990992145553b09912caf86925a5c89e8b91022444e96913529259c3a93b0f20ad4313225452896a1a4f88f814a5fa624f4435712445b87128251413249a461d42444989e296ab9251b22042d479042972364871712542943a96713d504a109389712a2e49127a5885fd2527a4f8a69572924ecb4941544494b49412a29a89292711f2e4428a126a1d44a90916e1424f94148459)
(br 170
(k 8 22 0xaa24c8694126a4942b24c4912ca254a095724a5a8909361729682655748c2c48718e10e27a4c96e1626c84f4a0945262418bca4221ca190d1212d42dc4c8ce2c4a109909363d3b07f10e55c55d452c64ec9892d26a10eb38672ac15927a2844ca4648abe1572d42ad2d159494a495f12d2842850d14b2644853d1233649f02b94256ca088b1b212e55817c972c450d8b10e23e9189521a23e55ca09321326395f0910ce31c499592469e824cab922928929361560f29093d27c75)
(br 177
(k 8 24 0x11f2529f8a50feb397b11611cd398f2de23e21c9497b31e69c458671d4a792511f10e5ecd398f2822c492aae57cbb84884893a2d4244950b51d43b88b04890e5098f0871e422c4b1310b52845d09a8cf31e364428ab20c9908fa625883b87f17e5dc1fc991162ac1387d16252a4e092a52a593e2da4fc5298e1224c44f51f2ce4b4948c726a9d8132a58950725644f94127a2824f4a11722943f9064944389d1625b84f8b924a31c5a87914a254588bf23e5dd43)
(k 8 28 0x558588c3858a62594a484ea4a4f4a093b1264392925ab88b51250358b91494b450a960ae3c85592a16a90823a764f98d1624f48faae2420a2ae252c911dd3f0b5102584a49692ba56caf9572824f4a198525a594a293521a2fe94ace0ba94125a24c9e985484919251564a5712ee3382a25a93124a1e44aab23645889d0c21d42446f2ca15747d6b28210e499690b14f44852d2be4349492e16a57c9a90d24a24c428d9102264c70a18f22ce9e9232944f4b892321a564a6850a625b927))))))
(br 143
(br 154
(k 5 16 0x970aa958cf1325cc9185b1161065592a32c49c9488f2ec294711552a2ac8bf)
(br 132
(br 172
(k 6 17 0x2e25e49e8510b89222149d19e534b284d2a20914949e89e92a53417549079114349a1614ba9811490ba1e44894d204604412aa31a5e521)
(k 8 28 0x10a1434b448893a9a4e4950952723c9650852e42153113b4a45c52324a0be1dc3f85096e16e4e8970d910a5948728e16e5d834a4a12a498b59712a22a2c29391235544a967276126a39272b424a918928ab204a38551422cac39720853645d8baa58155292922ac2553b21a57492895a620791c450a5a12aa394a03c8ee31c61c970d259d3b0fe14a175310996cc1e4cf15618e3589d89321c264b7155176a69390a12d22e4928ab10e9484e5430e22ca498512aa25492a8e9e828e958f21a44789109a1ac658d91161b42949d1720d415cab10e1065944897531e60ca48a8a8e32892882534c08928a3ae22882ae5d4a55c4a88b5a8e59c9e96d2ba524a69634c42a8a6aaa2a248c952fc284569432a20baaa89512612a5559110a1572b4cb05d5c4c287309d94b06211ca115650c658751665c4a8a9a4a521))
(k 8 23 0x752544284e8b3942256a5b021c45f4912ca29abc8a6aa225aa38286a3a5a29e99ae229a0e2a5a72149274a88939224e5590a148c58c43a52097184a504896a2dc6c92714a16aa392d2464a4bf08715109913a24c579222042744390a175652621065f8550912542ca578f248418f58c7524e4eca19652fa1762555916e2e43e92908a2e2a38932c429a4a8831760fa429a92464a460458ab2c284084b92a564258cb1335945c92924631c5b893106265951311662c44081dcaf28e1fc1dc9308120c4292228e31c8f09316c15ccb0b12ac2fc971472ae5a4408c19474ac24d7525a684bc95d2864ccaca421622acbb09d96304aa889d0721223489318d5242c445040aa290841a5a2769187925424ca484ad6b2fc29a98a8e4cca197701f49c5593b11e254990909221225f84325a274b92d5190a3a9629494843902928ad)))
(br 132
(k 8 22 0x28e2b2528cb2ea10450c6c92a19c6383299d21caa85989292b2824084ed5924428e929554c4204b70ce31cad0a1a965545986b1843b89d9391435d52704893a364599751968684888f2622e83b82b8ab8ee3587915619c5b8c717912a938db90e4c4b294205e17c478b78ee5fccf9852be1443394317549cb292921a6341d93229625650c9515a4953f05790e132568a52de4fc338bf92551c5b9270d94b4658529811dc5e4b285d554bf091165214968ad2762742fc5d142294b914724e5f49f855aaa27e4ad952e24a521)
(k 8 23 0x994c4274a09221843889504b06121ca11472d428ebaa4e12a2a6a79472044c43392d15e17c499412aa2be22cbf1dc156a2a7e24a2f293b221222545f8af1b21741f85d8af21c5bab212628452c99156528ac8750592744084993e0f24a8cb10a24e4c8b70ee1229885b96616251d3f13b0ee9599512914b28654417d3b2b20ee5d8acafe66494aae276b2898b2a19c264b709dafea3857a4e5a8ac93d08a122588e5a561dc949955145942644ea8a4ec9f92728e5ca3209d9724387916a4843b8751662945095531c56939)))))
(br 108
(br 131
(br 144
(br 98
(k 8 21 0x15e3068e8790ce1d423a5b8ee0ce25c630f60a12bd3307522c1d4950b747c19c8d91e2724e84582e89532c8593e0af1652711b2044d819c9f0814748f89b13f55c9c89c91d32a19c8b08a14425c750952d657899a4628a0f68e89f2665b8504b746c2bc1dc9723a46c4a91e29a9396a08927ca984a8ea1dc3c8870f649c4d88f2f416e4b857a462c60d49f11e139515411416041128e90208912a4bada13e25c388aa8f2284a79435640af5143c9092364744d93d48c338960ee10a4f88e86125c4a85ba9a0665e88109722c3d88707709647ae62462545cd1f12e53c4d93f49cbb)
(br 90
(k 7 22 0x5d0de2043b92e1064752713f24c25c8b09b46c26cbb0851764949c98322e0e43a85d2ae154398970ee4f80f25da4e474a383c93f184185172e225a554928511123689fa361dc53c9386f23e46c73093b1e4fc4b08f24c11e5d93627445d010ca97625c9f2dc21493847a165e88993324e5acad84b2ae1d425c9b202a9813cb70278b2499510ba25c4789f12a4044586717a1d4af)
(br 83
(k 6 23 0x19c0bb2dc4524ea285f09d1ecba95509b2f46588f09328e5ec5b87b0ba204508870e62ec4746f0a1164d288f12e4284d8c727cb6842aa21964a83c8cb136588af)
(k 8 31 0x25c4e44580e25092e5d9372461e49509528a2f8a284a1761a88588e32c2ec6706912a32c450de1450de25d270d232c3391d2ba554ba95e12e9289292606f1d49b11d24e1a4928412da36849caf1f41d45789520220c5503892716f46c12a3897632c4789395e5890e0c1a724b49b96314525c9191b15e5893a11e1548589393a63849caf2241e4418279010be27425caf0b20fa1368e89d24e4a4aa9391122aa8a142368810b1106928115452ecb70caa8618e5b8caa4a4f850c4f8ad82dc9f514ae91d0e450c7510e23a278418de47c299420a13065ba4e2f650ca99951964949380e4a39530ee53443897284938cb5144584a59926c2851f0a622434b5e18e49d0b0b70de3d83d92a55ca890a11213e20c3786b23e494ba88f2148584d9621764a89b86f46c26d270bb2bcbd))))
(br 137
(k 8 23 0x4e51d09f98f4ec4e54715b4944cd590a7a72809531251dc13a999254f42d5092822765dd370c74a491846d25252af85088f21c9b09b92a578928439834e4bb93d2f62ecac89ba2e15ea989fa1248c23cb395510e9489c96b2a663cbf85da7e8e88dabe5b815e50a662669f91b27a23c4e4871331c42bcbd0872dc2955108f12c5044a49c8752848d95f071544bb0388a12bca094f48c1392bca79451166bcaf86f2845d95117a8e88d8b72522ec5e8a2494184929026285854101bcaf574a095133e2a6a79454e414aa797f4a4848d58a095e9289e8bb4fc60d1b49c16d0b)
(br 88
(br 83
(k 5 14 0x13f0790de25c9b196264af8a512a23c3988e96e12e2f8af)
(br 91
(k 7 18 0x8d84195e1b44090b1361ec26c8592e12e2d4430654cc0450e4835540392bc27a3a50c4089b26642d470af1dc1ec58c578431068d89c8d642c25d3316407a56c65a3a1789d08f0118f21832d4528c20d620455284b68710a50e258c3d8550d61cc3b84f19425c104651b49181c48310223c9b14310d11e554939364397615e0665d9370b224ca98990af20c4b)
(br 87
(k 6 22 0x9197618f2ee2844a8912ec9b86b10e17a9192903190e0721f9774ec1c4b386b1bc46ca549c20d6b0a2a76a984aa8e12e1d84a91623a4c8cb)
(k 8 27 0x4b95326e07512a5a48f92e22ca992922e2644b55713948c9b87d50c25a4baa22860ba5d88e09e398a9925136998a2810e26d4f13c9f89925c26cbb49c1332551f2b62643e86b1962864582f93609e3384b14a3180ea3892e1592464f49b49c2586b0e611c498cb106378af9391362a82e29f92e85855c9fa8a4cc9385d90b26649c2a93722e48c5086b0fa1cc2c638a3e2649504e56c7702a87d122a78399271bc318990791c413ca1093a46a18a3a3e28617cbb26e8d8af83d84897609d2704eca19770ba4cc15a4e5c4be9552d65cc378e63181c431a764cca396b0de4b82587512519c9b0a887927e63d2714a1bc4b96b12647c771692be8b84d84d88e12a389251871543788322c25c20d3315949d5301f09b1bc9382a975126294730a5096c18339060decd94346c27e2aa4ba5a49c8f8928a2a5a24c8b95924e3992942c8f))))
(br 158
(br 147
(k 7 19 0x4b942142a784c95e18ca88af94f0832bc94ace18a9997917b50c4044191d23c2bc6b2820ce21c538a117a6c426c9918e214bc94d24a0deb194318a9d82bd5b4fc8f81c44884b2bc5b94f28626c53856c7723c23cc71612a2534a1a7e122918478bd21cbb)
(k 8 24 0x9989c933244ab94d18a1594e4c4862ac6b8896af654c1c463a8a0e2b0862ada18e9b93f0aba664b49b95f133644a789ca464fc53d532da18a3085e92256d1709113a2bc5b95b23e624a785114a4b4584794944b48114d246a88a7a8216e4b44388f12350c2dc972da55cb18af40431c6295704aa5a5b4ab9765148ba761632da54cd495b14a9c9b128226c9d94d24a58440a520c515116e31491ae22445d19626c5e86b474174266b49765541757509f2644cc5da8218447c830b72042149b17f1ab276949572c6b085b85b976a88b091f57422e99ade0b18be90a5096f2aac897529a264309450a520463a3a28e2dc8ea6e2d229aaa9410de2bc9b89b24450c94a5a1612745289949509))
(br 172
(k 8 33 0x16e5287110a939772d65b4aa94f0939429b95728e54c1d523276144a88528d12444e9250a52768f84888f2f42f5431254cc2950b0bb2a262833a509332dcc491d2765ecc29912da54c5e89128631468a2e24eb0849c96942344478712c25b4aa89d16e23aa194507748c2884f9692a620c3388f1221d4c696d23a2751711d5443457102897649c3388f13a4ec3a925315092020bd4e49395b11f2d29d893a861428b93309f57c529650c55544e5451515040e22a257a4e96842a6e2a28089385e93e544528931061ec459172be50d2303aa4e114b58c52745384b93611e8592a0fa32caf8930cb3144890901d8e29d88f0d119c32d570f62043148b07127c4294309f0e249c3149516e50cbb0910af23c2787d2ea1e44585b0f624c4295f2865e90b13924e284969360ce3444a89f1164e85d8af29c87)
(k 8 24 0x13f2361954351f11b424c5246274438a711b26c23c8f89f4b450d010a19424244d88b2a246c3285b0de2747111b03b4e4425232924049695e24e11e9c94707146c47d6f1264048b825cbb14aa184792720250ca08a1a7e1bd5f24615f49c528cb4b44e4a292d22e47c9f07712d2bc9391b13f57c49d2354418451509236aa8488bb26c3143889510224ca391f196142254318d110224c610711763b85791e1ec4295f05b2be48c498d105520c2851d09ca4e4e8971765b84a88326449c8d9632ae4ecad8891222544c95f50c4d84a86f1221ec4c8851265e8918832be2044293b28613c4b8672f64f90e13310d4e48e8ada4e578a78f657cb594311e24e4d8c754d6712712e1422743a90e2441224794a4349f89f0d613a4586718e4950b))))))
(br 101
(br 139
(k 8 28 0x51c51ca52fe2ac9587142c9c88717e2c4398a72660a523e4dc958e629caf84793224c4391312153c264bf27e10a1946713e10a13f44c655212a6106969452565648096a21c4046527a27c528998a51e4214529a213e20c990a525623a4c8b52de8492e2424b44f8a549408f2d4b784f30216d1b2c4b7040810c5d1025b87b1321d43b8409564249582e93e0ee44ca510927253c9525c3584fc972423c83390e62824c4796e2949f8771011e4859470f621c2d89518a2ac4f8aa2be4fc63096a16488254a50c25a43b93d2461ac20d212b61543192d23621c588ab91b2fc8b)
(br 128
(k 1 0 0x0)
(br 83
(k 2 2 0x8e939)
(br 153
(k 6 31 0x8985c5092c665cbb9412b22be529210ea4ec488a130e2545588b0972b24dca092529a4e48e98a46c9a8551621572bcb598f0962451347c3b86708f96e9188e93f0ea2443388b50c46c9b0b753c1dd47)
(br 143
(k 8 23 0x8596a3f91b0e61c4428c51424343142e8b51a21f48595924244c13ea1820a424345f9131134e4970b54b48d96e24413e4f4b72725288d8bf0aa344968951224384f46892e5584389722c20c5b90d2c444c4ec1643e9351235bc5c54b44d3911b13744d5f0974fc3150913f58c12e86a560c627262a3a08323a0faa22a24d52d16d1690c24745925a0a24192b1325b83f9221255a49d96309e1c49a93927c18a9f92b10e55c9294727258c5893507f2453d13f16e2581fd4b29a2446296f2ae2ae9590d28e58c9aaa608929a58ca38972dc4f8b1484af)
(k 8 29 0x48c8583390b0246849322ad4b12a42c7f2ae2124b95d0e65f884916242a793927a13916e5f86f0f62c4528ab0892bc5089b14b1e415e4a89b4842bc8e90e14aae85b09522c52d0909e0fe4284aade23a478a889926a2546289b2164249d96f15657c9744c2ce13c4387346c751511624884acb39530862944d8930af52c0ce1ea7e22c26c2b12225d132f616e8696310a50caba8e16e13b0ce2bca59392121c43191d156244bf4fd2d07f1422ac5290d2722bc9f))))))
(br 91
(br 139
(br 141
(k 7 21 0x9f9621065a88903527493843ace3142755f04c42593226236a4e0e65885912606a0b29393a16a3080ee4183705624c2189d25612c9931428a4e8368b12d49288094e0fe62a720b224cb32fc2d458812c265011cc9d24a3144194723c2748509317e4ac538c50c21dc2fc7f2461e490833a8e1628e82aa023444f09ba3a4344792305e21c1e44f2be27216c3d96325620caf90a508a798e05520c5397614223ca5)
(br 93
(k 8 24 0x8996a2143c95f2d24f46881754325a0bca688916a27e12e27a4227e2284788508f4fc49c532041ec41047abe358868c62424cc9592d2469c89c84cc5d4fc4e54f03e425130c51634e44fcb547ca105a85a92e16c0d5692725087107320c25d1f246588969390c616c5888112e0f22c5432941064b49705323c358730813443b8899126cc294b188f2423492b12756c91a4a27e4843c8b52d21542d93d04120c3b86b24614a194288712144786725a3447f15f1061fc4794e1624243f90e0f20ee908710a61a43f8849210d258cc508f11c174d11214943588913d2949f)
(k 8 30 0x17e6644847f0a71422650107b275270bf4e44e5750972b641816a418f696810e2da4e274898b128e28444c970974e46714d4242743c84e8be5049084b0ce44caba6647c4f8938aba6648c9b94d29e0be9c84f8aa09c9090ac970b14cccd9872464dc9d01e4972661591f0aa24e849872461b849c55d0925c3b12713a2d49c84b9624749994d4b40f65fa2627249c4b03da9e3145387707b57c5f8731334244254107312c9189e18a26240424a5349e93aa0883098abe3c84e8aa938672ea13a2952d0bf61c919371fd2b0b192e0b18565349290128a4ccc394125d2b09621c2d85298e25aadb1615d1fd3f03023f97e5d484833aae5142fd390f64b44296f08e6bc918af8be27c9ba562842185f901226484b785f23a11c5889f1422789311e16cc593f18e35819c528fe4fcb997128616924e19ca792e44c47aae12ed58a788664c47c7326e12e4f84b8b612127cc71454050b)))
(br 143
(br 132
(k 7 21 0x55425c5290a5d44fc5748310e1ac9907f10c4844ba6622668895a5a16c294c715e17926e42d5724e174b511317e344b792116621c47a361325084489710623c689291425d84c8a11432fd0d07329631c2d8972163141c87b14a2ec25d211311c4204d149406b4ac812d62ec629673426441c93d0f6102a883c94221c68a3a0a09064c49912e1ec5d85503b96a2fc9f1661c4508871a2a685f8b510a2945091323621c9d)
(k 8 29 0x2262bc589332aa4b43497514258cb893d2824c4b59210958b143443895a5223cbb92328e306b585b262226b688997616a3283fa6a22662844c9d1a452d414e41068984b97658c598d10972c52516f24e176898f612154caf98b2aa4e4b585791e31c4e93f142ab8b887f0d22144349d05f93a95a360a892e4a48309664c4794b2aa50c2194710e16c928c72368582fc3e9712624ac42c6913f43499889a72418af2646748988718e1fc434af0aa284ba8792c609954491927266674b18af28e9c92d47452caf8af2c62649593f094a262643194b0fe4ad1b0635641ed1d2de4b4a194a0b5125434628a529ea591d0f22644b8bf27a4cc9f))
(br 147
(br 142
(k 6 17 0x15f16550c808b3a6a54cce97f2b22ce9c94d11b51c9288d90127218ca987b2b61cc5888f12e5f86b07f4f490929)
(br 177
(k 6 26 0x24a17e0592fc4d2960dc605310f20fe8d89b2ce55c688a525231d0b26e2ae808b3a7e50ca995f1764e49e8af)
(k 8 33 0x17e147514992ee2124488519f48c6888f26a4e45d8af1368d8a11230b54049594159c2de438c621a948a512d2461835154728654c948970a6588a28d621aac93d16727e53c4b851c57a36504809325fc282a393d2c2d386b0f628e4d959015b062648d8a397e2bc3584ca562369ba721472649b97b55c26d532961774acbf95923660ca0b2a0f626d230af1361fcbb0999672a24f4988a10f65eca0828a369588711e26c46c315252c22c2ac97615712c9914527a26cad98921a4d45a8af4055f1470c52ec6385895e1fc5f961085264c68b514a4dd2944c2728984b0d63065d9011394d42ecb116a26c53d291414ac44d952869085b54717d2e64b49197728258490937296d39132fe26c21d953060fc958d11422944287325255c24a958fe31c2c88091e1bc9fa1621a20cac88f2be4cca18a488597e29d2b0bf4e4a58438fe27242895a42162578589760b546cbfa12236638398d64f54d)))
(br 93
(k 4 7 0x2360a151c3287f24a89901)
(br 155
(k 8 29 0x7d2bca796f29a8d832aca1325a93514a1472c24b4a192516ae085fad212c5389d14a848379361ac5153f15f0fe4295d11d29aa59591014cc58853cbb8af27e1fc4755f1392d25954146c3584e57152c52c94aae141185011834d4aea260a08d652caba720fe928b3abe16c5388713660ca194d25abf8a294b23a51c4c88718e55caf92e0ee2ae958284874050b0bf25a4a49c863a964849593e27252c9996328e53c9694d24a2fc4b84b256a98ab93f2d6424a396318e1cc2d89b26a4b48e95b13e494a68285134053d)
(k 8 32 0x2ca24aa0a72185130994d4bc98f25a2f24855523a272b5843139136a989c92b2b25e4aa96f2ba21496abe2265788e92b2720fc908af10a26d2325214b4354d12523648c948b113c52c9e8b622699895a1658c4348493e16920247453d291214fcaf9490854342d9312864945287b13a4b4919092ba5bc5a50b13e252bf8a1aa64f4c711b53413f1061bcc744caf96f2c61eca18c516a55c9989f15e236918b14e495a8e1092864e48e88e8c626c99a7e4b873))))))
(br 141
(br 66
(k 6 20 0x474bd92924a57ca192309e216a394d0e2174166a38832464fc5ea1a31429c44cbb1a247c6289d14a93859a42424274b389110617c5290b1668b8b512125616495)
(br 93
(k 5 19 0x5794d0c6544a188fa421fc484bd10e10e4d8d11272c48092322e11e5385791f2545a8a5)
(br 76
(k 8 25 0x1844ac628578fe20c22611c5b1291fc57c710af55c4583b96227442cb314715e86a960c24397e07e8088984d438a262cc2448717a4054b106638628b116a338a710b18e17e3f87118a8b80fe5a8489664fc1fd232aa5ac4389f94e5f86715e52c2caa198314229c6896b14a534aa94b4dca885aa2615e8f8b103394e31853a6a2a250c18d3531c2cc9b4e42542be898b12d21221384a91352c9b819d375f42592314723a8084a94e578a2a2e2041d44883d8ce23c588a71060b6258338861024747f10914151caf1471c41a5231232544e4919475140ce5ec948810961ec4726216a6287f44c51c89a6a1472bc5987b10d48c6293510244d5f0928b551caf93726251491a1623a2725a85aa8a8097e101276579352164248b94a09ba260e24395e1945988093614a5e87b10629cc749c0f214a808671622448b88110623d270be5d44251f18a42c73)
(br 155
(k 1 0 0x0)
(br 99
(k 6 25 0x90a8e5fcb893aa586d11626c228651020942e86113524e604a508f224484939232be9c85794215e3391708221c44c439211365e8a7)
(k 8 35 0x16151c178b352cb392929a475270e622609549c4397b2921e45996718aa38365ac4b4a5a6a12c498a70861ec45807aea61c2546f23c05714e47877226274228b30e23185530e1bc43893246588296938a224c4a9832ea849430b645c8589b05e89692a4c4aa86f25620c4893f59c49c8091d2bc388771fc18a8f9350b61bc91a4210125647c86861254aa94726a47412caf1064fc10145c2195526a47c45c83040a2e47947254ab84986e52c9f82b95e5a85796227211e3f8c522c2bc2a8712124ac8088122e20c0ea5792a3b8578932741fc5790e013a8e57c128650b61cc3a83749cab83f90e15e2b92322e50c408931624885784e9010ee15e5a89117a0dc95a4e0ec2185b0e61bc2bc8b31e48c4091707b24c4711f2ce8583c94e5f85e849c9d8de63c579570b517a20485885962184a18b304a5c494a8e15e2b88b07e5f8732ee15e4383d94e16c9189313645c67))))))
(br 83
(k 6 16 0x6383d96313b2b64c8bf49c1ed2d043a4e5584fcd12ec4a93345c0f248cac8fe2ec5792d26695842a425449a909)
(br 146
(br 145
(k 5 18 0x17e52c5793d10e51c8587322e1324588998e2ec5893326a26c3d92d)
(br 149
(k 5 15 0xf23325f84bac622cba93f2aa26e8488b93e52c5d9331272bc96921)
(br 155
(k 5 18 0x2444c50b1a20e4a293f17a4f84ca3a484a98af24e504968b12720b14fd17)
(br 153
(k 5 17 0x1092bc9a92105650c4295716244cad94528e2b62ecc70ce2b23d89b)
(br 71
(k 8 26 0x56ca598e484a78bd14744c9f88b16a2c44845f92e12634851d1f2bc29a4b48493d252a3a8a17e558968b118a4fc498ab2122bc9a87343450c5f9352b2514a788fa423f8858ab0af424590d394d17a56cc18b52d62144b93f2524f49d94315ea38ce1530bf4fc9d8970be24c4d493a8e31d1313f5ec5995f12750c96a7218e5ac52d093164ecbd95b18a51498a3a01d4b149c9a8c544c848259564ec408852862d4bb0c7055a3ea583ba1a2fc3393e139514628790ce4fc0e25897612c484be92d22c25c693661262947f052a72162408830965595b12117b10224c5295b50c9f1272765cc8988b47456c49d2d1622aca29832425d4459950971dcb49ab0fe1cd0b45c176939211472cc9b)
(k 8 26 0xc727e2ecbd8c523a434a79450a549c9c85584b9765a49386b1262942a8790bb31c2ec8b0909169f83fab627e9d893a168b8858c75542124f9472b65149c92752c16a4b86389d49d131362262721ac3c95531e51c4f96b4fca58810a5a1218ea190d1a250462d1747c25d3b15742c44d3513617b2fc358731631fc44cb995d2b6514b499f2be1cc528ab2ae60c3fa1626c45d3d11f07ea584b86742452c45c7f47442c4d87f21d2709715642c4d87308ba4ea29624c849d3b0ad93949d132d62263f89318e5792d))))))
(k 7 21 0x2765f84895e2769387b47c9992b18a55c6389314a4f49b82ac3fa4e17ca588b0532768f84e8c71064745a9554fc958338bf8a62ee3f9231261f4aa8872fc4d56b09387126a4ccaa9535fc9594b2d622da506728e47c4713f23e49c8f055a4e4ac9faae24e22c388ab2d69b89386108b55c5e98a26a3da260bd92e3894714a4ec5ec3393b3149982eabe27e9386b09648c22c9e9232662549f11331c24e25cb51fc2952b093a4655a2e2464fc9b)))))))
(br 99
(br 132
(br 131
(br 109
(k 7 26 0x12e2847113a0f65d838a7e224338b89720e22e45f08f26c11e9ca8a272c68bd8aa5fc17d6324a0b947d270bb20c49d1d1270e223c3686713629c41aa22d226c9296d0ceaa8554a71bc12147c4ca4e5a83a8bb0f26049c89713a264aa94514e11e528b50e60e2a893e29a14a4485a93207927c9c8811060d42286123a5085a88323a3685aa4a2aa2943c84523c2848f92d0bb23c4d85b0f64e8368732e4b7)
(br 137
(k 6 23 0x49ca54e49b86927a63c23c27976154c093b09b2d44dc9f15d544b88d7857aa2a285ec48a76aa8a285796a2948b96e16e9285049b1942945b89f13b4fc9309d16ab68ad8712e22b557)
(br 184
(k 4 11 0x16a1125b8568c6908651a21a2388a894a18436899)
(br 144
(k 6 18 0x13d1454a42ec8906909f2d42295a29c284930921842d4910612e43883193f0a126cd597323e1dc498b51d447d510b72bcab89e88f8cf26e5cc3792315e5aa4e28a09e5b92727467525)
(k 8 22 0x5282952712c9b89915b594aa84db0e5a415a488b92b64746505d24e369450528ba1b43a9271222045c9690ca3092505d07556ca08812ca4a49288e9272e4c38af2d2b08499411022944c96e28a4e84dca109f1361ec1c48909b29c4094a142294451232bc2943895a0c626d810a50a14f4b7127344244b088913e4dc3891f14a2d2a189e96e46c551610a55641ec9b16e2864b4b193324646daf0d15b5670a51325d4389450c23289393d2762645655b4945a8f20af23e49ca09374f4b28b52aaa88aa84d89e95a1ec388d11d45c92516a2084d850a4e5549d896a861845b826d3728609f26d1d2ce33c5789ea4e16e1c5751e48689d89da7a8f89e9731064344f51f2ce5442bd271595d4a98d619156c278bb1065f4d087b16e2b44091f172505292362d583)))))
(br 91
(br 90
(k 7 23 0x9f2ec8589727214442c568820ec2785693926215a1a9274b4258498f61342d94915e1dc4849b04d2262e88993328645c4192112e2663668f97606f2425d92d23a4dd2707948c2ec2ec7913c50d5f08316cab890a165085693211f4e45d89722e5244795f46c1449092d11f1062644084d286272ab94213c3d83f93a12c4fc6708947447c9f12725c4fc9b09f42cdb)
(br 82
(k 7 22 0x12e26648c9f36c2844b9764dc25c9b17102e43f1762ae9c92347c9494557c1688fa7e252a390d5ac11226cbb2aeb0847d1747447c9b9270f64f44092949460c1d91744c5fc8ba1623e0ee5d93f2ae45c57a362721c42d89b0d22043f8792640fe9e8811120fe112b58bb2a21ec7915e46cad)
(k 8 27 0x9c88927a0db1140fe228ce26c1e4584989410e24e91b0ee1fca49761b54517214225c831254748592709d47c2749f05d08a5681b5253440da568b92042164948992d23e1fc4517615e4948ea4227c408ad05413e56aea09e90645c5d89f2624e45841a87a5c494a8a204a894109234555057d835d48e845096534ae8419762ae535612d22cc1e413c690d12ec8986704b1b4ad0a1144286509372ba434a89412524cc8986129a3448e8b35141765755515a3445ca3649c30624c41850a360c45d2521ec4385923a1246892e0832845d851252434a88d11c49283c8891fc514224a1274306369750c249c918171120f4a68508ba10627db70621648e8bb16646c3f9022a842c4b95126236c5148355cb196713660c068928834e436c9f23a50499)))
(br 86
(k 8 31 0x5095908fa7256c26654c528910de204c78fe534c89412c25cc4954914256d3d28e2729fabe4ec2769e87f2ae574284998134508a53062744c88b4f4a988e27a409471590ccb98458b60f29d83f90e8f8c09572929b86f50c0aa9e94d09a2d5510af93d11f26260ca9a7250cb997655cbd93b26e29aad86f49c32623eaa9711cc9893b25a23e0e63582b2c249c98aba29ac096f12d08707324e3f9472e256d592c21665c435a764c52516a8581d527276176a890b2c250c5aace15950c939311272945a92512512c5ca4631648c939670a5544af15546c5cc11c7324e1742ea8f83ca7a2d8205752aa9884093d0ea418399552b69b85a8962164dd2513f1bc2ec67a360a150c969532a29189395e9082949d8b54e44dd3d09b09b49d4d06919429a9392327a5ccb58aa2ea4ed571572363f88d93947c47c5d93b49429a9392342d13)
(br 139
(k 5 17 0x1732361365a9491661ac438bb4e444d571394ecaf92d23e15485959)
(br 158
(k 5 15 0x14a3448f87b2c64842264c95b10626c5095525a515391252cc4e53714e23e5d8b9)
(br 155
(k 5 13 0x15e136898b50e614a93893a3e42ca192d0d6494ac921)
(br 141
(k 7 30 0x47c4e453957302204a383f9160c25c8b505aa8e4b86f50c1444b09154416a9c90616a295130b51432e441010a862783887f1e457ca487912e48c5993114d4fc36d672ae56c4793b2869384fd4319c50c5514758c8e85097624a19e3289d2720e42a8751762bc870770204c285157c43a3e1162d8912ae20c8e9230de25c5389384ba86a39b64ec3389319e3d847c4fd4736c28e6d9252449396342c19e899361434fc2d51f11f2aa55d512162bd21)
(k 8 24 0x14a5f4868ab89b4c4aa85295548d130db4ccaf9490a50479b6899232aa2aa4344f8ba1e4509631668f8e084eafea194523a12742c274af88113e2645289315e36c2ec7f0b68f84784b94a2ec908ee0992949096313e2ec7109d8db47c8307734450cc296f2c224c48893a1625cb912729c57c4b93327e2ec538830b64d842d5715d51c4f9452764cc8e89b09b4e447cb917607f23d3f48c50c858ce9284e42448923a20d1f27625c5d8b30908db0d2478f229c4949b12553420c250de33c2085d0d63445c8f609b2745084d9721ec87))))))))
(br 141
(br 109
(br 90
(k 8 28 0xde11244c1788113a5b8418a12642dc7d11f0fc9b893afe24e4585b818c851163b95e0af2263182f07e274ab85f14c142579872762e92d0b70dea18488f624c26447c8911f44c7f06307d2dc5d8752764d53f0bb26a50c9b8ce12547c2987d242174ab8af25a19c3c9292761d4498911540ee4c88126224e3f93f09750c9087d25a19c244af0974dc47c7b04512252a320a51228c9721552dc2f86f13a25c4588fa6a5fc9f89305296e8c82a9221d414237a3a19d0708b0af26a3792d2861ec41d872e217cad03f24e2e22b4a1957316184c399b2fe8f89716e51d0b)
(br 140
(k 4 12 0x1c40f65288f24447c830ce2bc4b50124a2dc9a921)
(br 78
(k 8 24 0xb486126a478a595e2fe3d8a71352b42bd6326221aa288996e226ca95709c95e9b82db5626a5c8428de04ba861025ba5a14c4b5452c2494868831494e490853d5f10624d1f11360c4d5511355fd070ad02d1224959d0d209c9887d2c64b423e5696314e1bc458a512e5441f8568d28383784c95ea28379769389a82889127651c4187d30e8994b24657c939434fc4e41d51f1fc0ea3791f0ce2942797f12e58c3fa1615e23c8390b0a54b4294551261c448c858ea1fd01)
(k 8 28 0x2be4297647c1797b0be1f447c7710e1392843891d2464943c9370d21bcaf08e24cb68428f61220912947123c1c52102bc42a72484a10f617c12c7d27e19c4184482e9762bc348972824c43d87d23c928651391b4388810a547c10225c4294221c2688323e19c57a5a5b85b8838b724e494a491f0de21c9890d2ec338930f62bd350a526a16c3b89315e2143394e10227e23c529272c65091f2fe19d0b14f1355a4a188b2266544394b13514a9c8a7122224204284692822bcae96126293849c515fc49c8f8a61222950101ea5a52ca399f10a63cb188927e5fd0b2b415a28493850a8a24c4490d29a494284714e44290b26a4c84285148515e2045388f13211e488ad29423c4c86f42c1ecb887110e20c3e84e10a5b8428da10a90856a6aa884190b09329c2147102690e5687b2261425284196e264b909121a4e48086d25a4847f))))
(br 137
(br 90
(k 8 23 0x2454d14d544b58612f22e4409451394d42dd210bb63c5950113531e8e880aae132282938bba6a484a894517aa3856a7607e56c25c8f14d1fc5c9360610322dc3913529e118b69835444e51d1212ec60c85122194264bd1371292dd5704e9424d8a29874ec7902dc832969f90715749c4b8a6a9e24e1325b95e24e6789088ea629a851caf27e52c5dd2918341c2bc6914d1bc49d4f18f33ca104bace07624ca58a1172a395117616c60c9a9212aa5444994b29e28e5b93366cc787f19e2b51f0630af14b47c4b96e1bc3f90710763d6b18f0cf27e53d772f42caa5849a7e25c9b04d91e18c9f94f23e9d86609315e2e4489322b40c65794f27e484498cf28418c7d07d1d42dc5514716e2b45da4e24e808c193624aab84c97a3929d88215e11e08324415d2448323c4c95e16e23c4c9260851f46f129405470fe1326789f9764c519)
(br 144
(k 6 19 0x2a21728c93a089275570ba47c9c9892da404aa91d14523226cbd053d452ea578a2b124e4488bb17216e478cf23e4745e93b28416e5083089d27257841a3e9a822caf1723a8338a8b0a30aaa8892da26a3a9b124a404ad)
(br 78
(k 8 22 0x14b2ca8c90d24a2b49a815a9aa8e5c4389010ad5444d83f9722944fcb708f13ca790757424a2945ba8e404790b725c1068c90a2ee0ce9d89aa8e10ec29012ec20c408a524a4dc3a8ad0692dd1f0bb16928228a9d95b2969a829aa21fc5a4b708517f4d4b48b71161fc98a3e06a2dc8709b33c48a7231e56cc18810fe5ecb393f2964dc2b4cf14a1429a8b2aee16551cc19672323028092566c23c534af29eab825d8329a63c5b93727e59c4594b0fe55c988bb47d27)
(k 8 35 0x51c23c26e4295b2da5e4a087519e4944c8a52bc8087f2aa26c2fe53c9faa24c5710a55dc911452ec56851d51474214a111d147284b71474a42ca584851475449496d262b5863d4f24e574449012ee51c675290ba28a8686528217a529190ea3085d4a10ea554948d13022ea5c92532210456ad214a244568418912f42dd1d2623c86dc28a302b3a8e8c922474aa85c9365745d8a129e2b53b02bd4521494897081264498b70b72842ec7f2da3693513119b19b2bd2730e56caa94b12753c494528fe0ee498839272dc126b2ad2122344988489424d842ad6302264508b70ca294610429369d84892712e24ccf26a13627e61ca515a23c2b4cf0fe6041f487052a7e5b8c1a6e24451d271813444ed4f1672a2474bd1e53902e8b914a5c49497b0fe53cb3937142a29312aa4042dcbb15a5a5570d198310624eae9553164cca78568b75ac9a866c7916c26253c8524aa59874e45acaa925504c78244714ed1f))))
(br 144
(br 131
(k 7 20 0x12926e13c4b94d143141514a6a9e4fc604b18ba0c62dcbb0854e4208a79571811d43b99d34a2bca896d16aaa92519b4d460c185430f62ec4b881126244b695129e2d45ca3a1415145d9230de65c479890f255c26e678ea2b45a9251454644fd0b15e5e809e23d4f2ecae8cf1451bc2eda5027a9e1bc9718167c9b9351892b648cc096d26a4dd1d0a890a57a5a326216b18929761e49c9353064a51f)
(k 8 31 0x4d8678578b51dcae87b0b55a4c083e9720af4ed3751c5e4929762a23f85c96e1474645e8b912e26c3d8bb58c3a8a12722b4aa94f03890a2464d8918bd30656c7f2fa2dc1741591e252a693323211725d2525a1bca59671174dc246ba94d2a24cc569392529fa8627e33c5e93b0fe8e8a197523a56c475371554b4c69292a22bc2c6a19292e24e457a8ab685b81e49d23d350a199e22e9f9792ee2f2a797d0de5ac9195115e4d5310bb14d2d4ba8b313b2445e94147c16609c2588b2824d44989d0870e423a3e4641f84f2da0ac2f8712ee1fc33842a2e48c379451452869f84ed1f286534a29350de4fc43a622ea1748f0ad2dd0b0b505baaa2d54f0ee0f2678a3a9628a388bb27228e4e4ad1171fc6048c95e28a4e48b8710ea4b53702e96a25a4e8f616a1849b87b2f501))
(br 139
(k 1 0 0x0)
(br 131
(k 1 0 0x0)
(br 165
(k 8 25 0x8f244858b30fe26c5c8710751742842e8488cf2921c4989293422ec8e9722748526a1765b823e4085d0fe4a4a19492622dc9aa5a5684dca117a26a4e8c208f1422f45c85f51c5695548c2645d84e95a1d48904890a434449350ba1a4ab93707e1dc2d94512e2164c89316e2f4418af1b44d44d8bd4e42f54f05514527423c988af142154ad40414a488968a3a8a4d4a18d126216a9fa322623a89895a1252ca5a54729259c9494309d2ec9889193b07e2bcbf96a4d52715f04895ea3ac617549cbe955098a4e5688ca8e4d4b5aa24749c94f0ad12926250c9685f29e24c2b4cf2d451561093a5a4e85a92215eaa8a3a7226247537043aea2b45502d86e328b28e23461fca54044c48c8b52fa51c9283491949c5ac92a5220c294bb29e4e51f11923e1664785da8a5544984c90628aab84f15e53c8e9392dc79)
(k 7 16 0x2443a9292c6154579391422f449cad0c0a1a56c98848d0b0f648886a864a49b8a3a321725d90a2a28e83a8b71421544e8a8a8e8084984e8de101284369392dc5985d23a4a43f88c97a28e5c848a16a28a389ba0225a8f85da1aaa83f8af1424c45451f17943535)))))))
(br 144
(br 131
(br 87
(k 6 17 0x1845346792722c65cb70720ad23c338712c6b685b88b2ae1d43586716c49c4f2a20aa498a70830d64e84590a464224bd08c92722c91)
(br 94
(k 8 24 0x2844d84e45d2b21ac2d89e122318a78de11e3b8488d212223c791392de42c710b52ec0f43084d96a4488303a94253c1c58f19e47c9f90b2c69383c94e09e1e45d8711ec50c3885d89f26c1a86b0999222ec3d86b0b622c948790c25a845a4e47c4186f2140f20d4388891064f86114e51422858c4f86b0d24fc2d93707e5f42f9365aada0455144289f2e414311e3caea2e45389104b42c1385d09126c2295a16a4f44996327e47c80a3213e49c4890b1195645d8b90de5ad25)
(br 80
(k 8 22 0x274389b60d218c488852ec60c3a8772b636c678f22ae4d4a09160949b6568930a625ca282e9162a85696a09e08363c9f97323c3785046f1761dc3a9b625c8fa4e08f18cb19570966244b84197615910a5d8e233c504b55ac19ca704509e12ec1883282274252c394d1554fcb883907321420cc4ac60ee939b625a16aa091d26a16aa68b984613c6b13f28a8b85d93f0d61bc418b628236d1f2dc2c6379290a74fc0de4293e16c5bd732c25dc33c4fab22e467cb716f33e4f52315513e898cea0216e8f8488e249c604938cf2b451491a6a85849c41a9e12e1f8910ce29e3481549f6244084f8ea42c09ea185bab2286a290b23a2b69393f23c50c9190b27e1d49b860d43122429334b450c12d2733c60c2788f072306ad98f23a3023a8cf4d49b)
(k 8 29 0x408c189aa5a40445d571061444d5292e215aa68d265415a3492d2242141924a0d2214a99271122085684b4ad0f2429352026544b89b1542dc1d4d297929a5c5692ae54c9e8892a2aa8b49354742ec4185d90a30896a8a24a2b49b86f12e27cb888e90a4888f8fa13e4988083a91728a1442388084b2049f0831a48e8b49762d223cad27229ab784d4792168f88f8c22242144980923a4b49716b26aa98274352c21d44290b65447c85a4e04d27c3488522e1b64051923a488ae8bb2661a44792312e5bc9b2d426c8588b10621422c5b10b1bc4999e176106568c68aa2442883e8bb4942e8450ad1d4245451263886d8949363b82044e90124a969450821f42b4890c210a4885924e1dc42d5729c47c274bb2e2514214b509d27c8584e89f2445b89683929c27d350a71dc1d42b45d88e4d836cb893e33c418a19362dc9a9261232ea428b5474b9))))
(br 91
(br 90
(k 7 22 0x25c890894651f24613e25d1708913a8585b08324c22444c4490613e5688f10a4084cd1726c8e8289174043b89489d26e18cb889f07658c8e95b24612c2d983127404af08f0de58ccd893a665bc918db13e5e49b8c49272c651c4d95526e1bd0111708236c99a861b625c9b95d47c44c8fad613f5353525a52c47c27cdb42c2da8ba3a1275346d9392bca1)
(k 8 26 0x4a41a453426c5c49c9b60a25d94b0aa4dca0a8a5089f8a2aae296578f22724045d96b26e4ccc0a6a13951529050a9a408ab8a128260c6d85547c15e279832ae5c4949412b51325a2ae10a25d1f1754f4989b714d404d0a162c65d49991f12351c9394f50c18c4f8930f6204ad8870ba1e43e8214bb20c0ac9b1814e42244145c0d28b91329a6348593d19d4d41a4ad04215a4081a4ad4a4a882a90b51420c578b6a26404408a22869c8428832022b44f5170fa1eca888a13929ab682ba864cca8889a6a2268f90b2821ec895542b432a4f8735cc598470de4dc4193d0f616c4b89b25a1572b50b1261dd2509709b20c51d1725a42c21c4f86f1064a4aa95a5c81849b92728ac09352464e45c92d47449463c8f89310e0b44daea2e45793512d1142e90108520d19))
(br 61
(k 5 16 0xcf05b2f43f89b14361c16d1f11f4dc2ea5ea461364b92d08524c8ca2e5449a901)
(br 181
(k 6 26 0x8590a54c9a8de1b6a596117a216ab847048a16504ab95d2a226d55157166624a28a1ade29ca09350a3a1647885a9656ca989b15e4fd2513520ca78bb16d4e44953b0ad4cc42d0126e26e9191d)
(br 86
(k 8 23 0x2ae8b8bb28661c9b8418bd26c2d54b14324a52c9b9334ec22caf09da8611c5da3e24e55c9b9b611e37811e53d175d52305da3e1121069294126e5e94b15e1bc7f02048545c50899a6e1bcb784299e6042ae6d96330e52d1f11f1fc24e9ca46139534af61444c3c88527a47d5525a1134e51d07122645cc294d2c21fc49d5715e2f50108f95b09b0a61422a94b64c3884da761fc57a26474928a72ae4dca1a6a13516a4c4ad96d23a61ca09435355105d2e614347c92a960fe33c5b14b23c47c398db35619c479175bc214a5a7e27e1ccae8de2962ae2da4e48d0b)
(k 8 24 0x14351c27cbd10e1723a844a1617a2889689211eac84309617a2d449c27c8f51c8584fab212e218a724426c2449f22c51c8c95e1362bc4398d2c62245510b1370b929d1715e3384793d0752d4c68b312e26c488f21220f43c8b9216154710631725f42889117542c2d92d13619ca18aba66464438af2744644791f11652c47ca3a164e442d130a725c9b89d15e49849d1314e2d48c9372826d82748f14e2e42992d286216b794f26e2bc6f0930599552d43389b14e1764e89f2144490232a33d35))))))
(br 131
(br 109
(k 8 29 0x2b48314f12250cad87b07e969512de1425388b12e0de8c8b7a8a2644d82b4a116a2dc8c89913925c56c9b0b52e4348c0a8a1062442b48b1721068e94326e1224b8a74b53f11f14e25ca799b246204a08912942e4528ad07e16c3a9570a8a9e2dc970b199935e67c5295731e504859234b4b094316e4f43489b28a4e4219420971bd6f2761dc42ca723e2789f86f02b54d1bc9aab614e299451611a49195706f4ec50429c910fa20c25c418a728412d610a1574a88b189a0dea285357c5240de9c94255c9d95115b14c2dd451251f57f096ac64e49193b0bc4c89ca3e4e860c9d87e66c5392329e20cbb)
(br 137
(k 6 23 0x8093f06786f4e44d94d2324949993d05b202a2891922ad9af16e25c66cbd91e5e4272419b72b655c1f9bb35663cbb84c96a26cbc89d22c4049c8d60de6055105094d12e479232525d826d8315ebf85bd0128a55d0b)
(k 8 29 0xccb4628a2f49b9510472943587d4b4c2850aca0ea9a860d352f61c54f03d28a5255d0a52ca514911354044d53335e14a40448a321a34b4be97558c4ed430278a724650cb194234459ca795a2445ea3a13a9282ba488811429d9532861c48e9510a64651f0a895a8585f4b3b466bcba8a2a1659453cbaa464d42853b1394cc928405451ac2b65088f2042b6508a62028c896af20af56c1e5455444ccad90b276b08918678d6a1880863d4527642ca134a644c28c7a665944054f0d628ad78a7a86122bc848a3206129442aa24d45852517456c8c9430bd2b68093715b4b41ac532f22e456aba13b4651f0695053d015f4b448ab213c6791f2c2d29432d21a44b57513b1324a480aba1368c8bd11d34479048a722e84e43494a3083c95b53ca081e55b1b4ca8575594d48689ea4a208b5)))
(br 91
(br 90
(k 7 24 0x4c5752ed130bb12e52ca187d27e23ea39b60bb28440af621a968899472bc4a457ab61ec44d230c1a263c84e94d28250c4b85da728b845cbb26c45c44c9c9422588988326436c3c9234745656306d8de5cc3c9373062644d8aca2e2269191d25a50cad0a1226264578ac976808899512b2226808a4a9a36d0b)
(k 8 27 0x11728e22613f1b64dc3e8f25095b1372bc4dc5795f2ae494a094366ca8821d7326e3b8898da11e4dd232929c9630854742bd4b0db47c2ed191722461b43c8a129a4749b9432ce36ca591f4b429648c8f0fe2941e5291b64fc8ba161762a28994b0d21fc3d87d10e20c8ea1a22645c5791d2168089c91f08344ca59412164c822e899764b42d95b26e1328588587f21c42c6f09e95a278af0594a129a63c989571361f4a387f44cdb044a168f88593125a1f4af94f52c44c4e51748c42c8fac62b64e485a021174f445cbb50c40421cbb24a42c2254b434404988692965845c88114a4944c8af4649d))
(br 146
(k 8 27 0x6d8b289c89915a33c5304e59314d1f2a689886ae628ea294917a4ec14e298bd2768b82b5174b452d1d11f08f9372f25044285b2c610a439615fc1fc710e61dcb48971322993b17a33ca2a1629647c5d92d1132b4b195f2760532ba52c52c7f47ca2a160aca163f8af2cc58d4f11f33d5717f122344a093b17a4b4ab91d2c68c856d470ad16a264a288907f3442d4750911326749d09d21d0b2322a64181c4832ec21d0d0858fe8f88ba722bc0632bc4da8e5a45684d8ad21622c3c90a21c9c84393a0f2b082e93213a389350b50fa5a4a29410ee3784c8569225289f9028985ea3a47824497262504568b509ea2e2d90d2b64b4379371b652d430988b530212d2a6ac92258c9d8cf2828b856b3e2642b28b9396442451d21a36c7b)
(k 8 28 0x6349494715166ca09652c62f49d94909baba8594353451d5f0ac9435348b949336ba97305aa26b48ac8db4b45353d2461e4275010ab81fd570a126e1dc530d2514db0fa29a478479362ea14ab98b7a465655b04795e14223c2987f2b53544ca188b8bd2a22bc5d88b30a404264adaae5fc215430d62ca50cad8fe2626d9671669e8988f65240f298a5a4ed3913309192d50cad4740a689a1a05b14c3f83f2164b448842d4d3269b85aabe23c5d93312e5cca993b21a1ec8e94347c131226ac84090e16a5f494a3e58c2e93d286a68aea8e226b08791b6294918c7a3aa5919)))))))
(br 132
(br 93
(br 131
(br 91
(k 8 24 0x1f12e51423e21c9727415e4491f13e9185794a57c9e83989f5a447c938b60a547c8312115e20c7704b9021dc358ad0e60b24e88f1362942e89f2265a825c3092a4949e8db08e5140fcb552448c0be514309b60ccac8812264cc8918a4842384e8e20c5254af09516c4193d14420c238a48b523c4385a88526c2d44f11f1dc4b89093e25aa284e95e0f647c9085d1361a4c507715e16ac194a2529984f95f04a1dc9284faaa484a71e418c4785aa3647c23d132f658c1171ec974cc4d86b0e61dc13c36d1f16c25c4cc8f61c18c9993e20c23e3da4628e242c195e2864845a91314a16a8b92315e51494a822c623c8e97b15e08c8d93324693824eb19430c65a49187b36c36c8f2f616a50d670462528993d2b2af81285b13e06eaf94e5084284fca113323caf8af19d48c8f91b30623e27d69254332998ba12a4cd1308515a60c3d87309a16c4b8478ee44c4f8890aa47c4905b12e12ab490e494d1)
(br 98
(k 8 24 0x2820332461b9210ee13a5789b1564781423189d0f25a4558e22663a92e09424890b062140e21e4af13960c5ccb2a7e57c8f89b276504308720710e4399811165a45793d276274c184f2f64f84789f2d40f2388ca0248e257ada2422849e83a93e112c38318f22ac6711f12e0db0dc23cb51211842c8630908c23b88504a508ab11f17c338a51ec1dc8f8850e61ec918db2765c819c4aa4247c428b90d2594af825276438be84b0ae2ac4e88f90a1442285f0f21cc3486b13f19c3d85c90e26c5b)
(br 90
(k 4 10 0x1362464f97d2d62541749714a2046d91f)
(br 147
(k 7 24 0x2bc8b07657c8f86310a1569f89b1631dc21c9709d494910d129a9984790211f14250c2b8ab13611c9108b4cc1d93f09148cad0a15f4204b902395a4fc3d9290ae57ca50710438272bca18c61ec2593f0ce15c9184a9130ce26c771022d8a084b2fa60caf92308b2bc3f0a094d66cbe91d12e4fc9e88148450c4b9b627e26ca7)
(k 8 25 0x27cb912a0ba4ecd113b19c1b92112213a2684295a0972841745b0be2e49d973097097204a287927416c670961212e447c19c9f2844089f8b63446324608527c2b8b90ce12a2f8d1116558489231ac39823e4f4428e24f90e0e221ca48a12aa2142e5b728a36cb397b0ae19c7b14e08e4fcad50c5140926d86b1d4898872422ac228811692a22ac9504f9a24284eada4948f05c93e3b81c54321a2b48986b08e48c13d1a48b2762465691e11e4385097214213c2858727c2847706309e2d93628a2742893d10e12a2e95e11f13e46c9195f27652494aa213e08f92e4a8a122e4a53d0d65ec448b950c2442d90a13e6d816c9b15e8989988915e18c2998904a1ec4886b1423b8ad09b29ca5)))))
(br 79
(k 8 33 0x12903e50440ad22c64cd3d306494b70a0a8658d8712b2bc45c99a7215c4947715656c0e213d5654313d22e584b39592924c442a9a3328e99f143292c39af16922eb18b1ada25aa29292f612b5a54b14360c9296eaf84290e27a22ea096d256244c186514323eb4a8e0b728264c4783c8de0f2b1a3e1dcc186512215c2381f09e67c4cd872b62ac4b27611f2dcb69453125d452891142584628a5a724acad99f1365bcbd93b44c2146707709c8ee5ba4623e49447d6d15e56c9997b18a5449596111f4e44f5872be26c9d84b91744c25c270ae16e3b8ab12548c33a7e0ee2945092108e538b9)
(br 146
(k 6 24 0x13322646c9118a9386712e2dc408cc8cc93a1c848a5a24e5a84f0ca0e218c4b84f1a21dc7b1722c211b47c9495e52847d274ec2be5ba5610a5583f94e16e9189b)
(br 91
(br 143
(br 141
(k 6 23 0x16a1022844e92126216a428710c20f64fd3310e12ab489f92e2825787f15a2265543492110a2049f8460c2b88d1534294b4aba2725045296d27e5752914b0615044e9754ac66c6d8771af4ad47)
(k 8 30 0xb884122e57c1444280347f09a1acce88f2054d08f1cc1a8873125d43b84090617407f22e4f4af8871124a9232041fc8311e5683f92308e0fc3795f10e10a478f22424a48e93d0842925a8630fe134164111215acc49750de224198a688244c254871064f42e92e0b508525c893142041448f0c4578569511125284a84e93d2d2628830ee282528812463084ea620f209d4cc3f9122b40f24b94a2662392304e92aa68869230e6214418b61dc579311c41ec4b52b0975b45a86907f5041454d10e08a2148f0852b42d5311332749e83f8950f22583f8b69c84a44ad65085224288690ee48c950976bc1ec5d12b2bca69a215f6cc0b8178b496a1844283b11e11e358af1491dc9c8a690616a5b56b2464ac950b50c4a1))
(k 8 24 0x5954d14d2d5130ad21c528b2b1e29a428632de474a188e929282344898a69420fe98a3607f214409292821dc8996f07f5348d9210952421ac1984ba2648c4196f0ee478872628b81444394b2d2254579170fe4fd4d13f554b59392465148e95915927ea1abe22e214c19470b622e3f9214f445c45d1b28e4852b1430ad11e11e3493d27210a44a2e52c45c5145a96b29613c8f46c4cc28a8e2465049888729646c770be1bc46c9595e13d2861e4af91e18c2d9312562bc8d8db29660ca11231872bea192b4fd491135cc12b45d3907f4f4869732c6204a596928a4ccb592117b50d2d))
(k 7 19 0xac9232664ac1fd550c6a494e5cc3894b2424ec4c49f82be6d94e15a5787b16a9384fd6723c90a3604848f45c4d92315a52c37a3615a579424f428e3628d9390ca3145297316a1ec86a4e5951313d0c65a45a933142204908712d650d2d0c98428a528e8d84790e5ac4cc9098a252534972bc5a83f0f650d1f)))))
(br 87
(br 147
(br 131
(k 7 23 0x2760f24eca68852820e2488ba48c5a84e52d29a4a86292310a5a41c8b52761324aa3a0ee4fc6b15927e55859c9527e252628960871164893d09c94948d7b2d268459d7d27e2d46f13f18a5dcaba4210d2f259c478b792a4a55b0ad4ec631871234758f1751414f448d5916a528a686f31e2b69c92314d2ba6bc9c91f2b4474a508b1e44c96714d23a9daa63021532ac91a7263d1316e2762b6a493f2824dd1b)
(br 141
(k 7 22 0x2523226043a8ad0e2314a596119d292534ad98118a2dc6d855c7158525062a92b485a92a05fa1a2554954494a8e0a62b5410bf48c505371250ea5b4529292465753114d2922cec28c50af98d535650c6a3e948a39492f6868112a696a1d4628a56c4345251254ec635234e42c286a5614229686886aea256b392509116a5f8cea762f6494511a217e918a494b4dd1d)
(k 8 24 0x10d042a1a2fc9088b16a4f44c84e95a9289514d59c36d790b7256508ab96717e494989370ce4ac86a7213229a5686888312a86856942144750b50ad49422d8f17f52c6d8952442ce4e4b731456c56d390bf2b43399b16e4782b2c19930a25bd7f36633c90849490a963462cc62aae4e5471471472b49931a15a36d9b05ba4ab9855cdb4cc55d772a616e51c2665babe43467a568f84ac4c921252534a0a265586d95914a9d8a389b89f9b62ac4a8c52769ca460a99222acb988b2660ab2448f0ad66c50856ada36c1ca3e2669c97b07e19c909612b64ad1d)))
(br 98
(br 95
(k 1 1 0x11d)
(br 80
(k 7 19 0x11b0de15555c2949709709c14d5d15621c27c418de3a29190d0ee8f821d1f4745bd4711b19c55c4849ea560c69c89f2ba1215546591f11354c4f843aae9b88d87e2368e835a6624246c4fa460ce9496e0cf51c91ac230613c13d4709746c4f5b118361415b4858327a2543995d28a9b894a464ec46d9914750444c4748dade4ed390870944584286f28248c3b88b10e25c9f15723e5ac9988b32a2ac9d92356507)
(k 8 22 0x28e14a35e27a0e0a512625471082605391061d43381dc850a52548e90709e5b83584292a1049c96a0632e221d7d242594418a527447421cafa361d4999232924ac418cb5842ae2589320e22c108870ba1d43389593ab684289308a32c5a8830ea60420a4a10a24c275071066786584e43b8730c25b92505946c25a6e4340a5164cb2520c4b282e90a10a2892504196e388aa9251164eca88cb2822944393e2423a85ba1a08732d1d47c33c0f52358446c6584292e1843b8ce16e1c44e8310ce21413e38a261e48e84f8951560724b894a465b4a0a420b2474610752ba2829991d2de4fca98770c228a0e4486581d8c210a388658610e2898248851449293d1a446c6589596e988bd96d15720e1c48e88b2763c883b3211233865a625048f)))
(br 91
(br 78
(k 7 19 0xad44c12aab850a7a46c5a84a85a8f90d0ce29455c51d1b25a4c4afa8a26e91844a4a23e2845687124a1423384f5340e21851f2564c8928852728389b851c12b4cc511320843586d242448930e62b44b47c988b514a48c9f)
(k 8 24 0x5c5231a257cb49835542d5131132945685151b1494ad4713354c5440fca88a1224a496d56444ca2af213e2ae428ad57426691a5209c99613eb58c1a8e2b4aea265654d17f2a65649994918f51c95a962f24ac285554f4968484688a146c51d4b0d64a49ea3a02e92a11b4acc4933214308790b66880feb894a12625c25c9692a27a9984d07216c55d51112688688c2388294d14c42b54109c8c24c81eada1a20b4344850c25041d8510f25946d2420d225a25a94899a7a0c2b78a3a3643420d4d12e12d4ac8690a13e2192a2b4a11a52da0852544795914d2248d83b28e16c9092d0f23b8ad06a10aa9890951262504830890e45544482f21a5044c9391429596a2da34495a3a8f82428f93127a58416cd155c4fd1b121624d297b25613d250d111b2669c93717b28446d6d1415ac0f21b53910a2823995a12d4fd1d11b2a621c4f05a89346c5685125a564bf93d2a64cd47013d330da6587327d07))
(br 80
(k 1 0 0x0)
(br 104
(k 7 19 0x5a42440244395a3f9332361dc4b90728a04a996266838db2962b453aa24b4a50774940e665832c95544ad91b296514928a72569b88391b2ae9185443a88f0ee1144486312e27483a3e5144702550710744d5129636c9e8752aa07f47c429290ea5542886725a659254fc294ae91d21abd822ada0911fccf)
(br 103
(k 6 20 0x46c959772ce20c3b87329612c9c9571372b219c418772ae4cc30828a3c9071162ac208870d64289121a474a68cb05a1744c8e2a8925)
(br 78
(k 6 18 0x439321c457ca58ab1b64ac4a8a547c7f09e25c3092107123c11d470ce2a242846ca512a5149192115a26507)
(br 182
(k 6 20 0x890724743192d27a05aaa2ab8aa93746cc983fade23c46c3990e1223a854c7f2d623c630db1dd1f03d04484b2d48695327a32c5642b0cea887514e9f8dca0e2aaae84f12e184a3945)
(k 8 24 0x7711f1675c5372c26040c89497927a1bd31048a3e4383c850498a3e568515741dc2942952547c710990a24c47309b9323088f9252562aeae86126e898489370e221cc090a07746ca7038a7a4ec9189f85287f12e1b42b58d11d21caa8b547cc18a705f92b3165cd1f22659498959276ab855c99114a9a7209c8658ab25cae8e24845a95547d6b13715547cba897079574294a70b555c25d4510a23e9d895a3a8d848d5528a4f423863276475610cea3e584869310c28fe4c4b090d23a19c4b8872264c8a589a2ae2283f8924f430855cb521453945535510a527214a48c309451fc1a84524a26e5a88304519c1fc8f08e26e31af62ba2b4ba95351c21450447c9e9225284509523ca684a9125949b96111d0d64ec5593760c27652af243507)))))))))
(br 75
(br 95
(k 7 20 0x1348f9960ba4092904d23e938859120f64789488f4c432c92a4218c4e8c5058c832724752724232c048932525b84e88113b1222aa9595124a514b8a3624c46c629060b20b63b86d1121ec408fe0f620498a860fe1ec3b86d112204cb03ba528e86d93e0111046588b26250c5287b0da1a44e8894e44e4631412fe4c4b72642160da3f94113a1344f9320f64892125a18cb9)
(br 92
(k 5 14 0x11f0cf0c52151b2ce5b42791d11d41c44c9591d49c96896936242858a392d2aa1fc9592550c2849f)
(br 109
(k 6 25 0x49c49c474a12aa4ed6f24a20ca380de1d4a125a544b893b19616e40869065aa6498938ce83a7e0be494a293224e3b93106f2444955708327ca59332561fc59d0b)
(k 8 24 0x9c8284cb45c3b89f0b741c4757500942c088142a98ba16e9483913a1d4958a6a161a5210cf08415733ca6a4241c91018a1d4a12a21a5212fe2443f9431362e8b746c2dc4ad211432828d92d19e9382e8859064ac2f8b713a1a45989b0ee9283f850848a0e49c96a4227c484b70955649286910432c0cb16e2c9412da4b48e88b2c20fe8d8950c6208770338de2dd074842543486324449483875092408a111e44821631e9b93b46c96a4217caf88589396e4b51f12750c47c4f09127c9ca962641d49c83f8499965443694b242629252ae18c55467a1626c27292a4e25413f20c938958c65082c9250c420d211394dc554810cb19cb711f0c51d44e4cb11e59cbf88b10226c4a88306730a22c95a4e1dcb79572768d89289ca3e4ecab82c9961dc4a89b1264889281d96e4f854ca1252484285690ee3069395f24a27c4089141d13))))
(br 141
(br 131
(k 5 13 0xde24e4e51f22e13a24c418e623c4587519e2424d86708f11620c2d8b744c25491)
(k 8 24 0x264950f218c49c510620f2b3849c7f0862944e9b61b639820a8e1270765685d2264081fcaaa3e9582552928e1e5210949028e83f9211968b844c991494dc568cb136338af8ab89b87f0991025ba3e1a91d16512c24d4914b4ec458348ce07c545390b751c0891fc6290b2b64849db562044595732a8b834afe2965c89593923a244ce98f2162ae47d6522e19c9d9490e611e5987b1dc4740ee47d0d26e2cc1290b2525949924a1344e9170989025248e84d2c2a6840a7614d1fc5347b24645c988448ad1a48e88f24449498aae2924ec348775052705b9370f4239572425045a51f11f1e41dc910951545282047f14a0c85b8e642c3393b22e6597e2d22149b95f14729a9391d28a45c4791328448411e908b30a124ca098a1bcaf89591d1222b4bf0a14e416d1308ea964848988f2ca19c44d771fc51c9ca2e27e23ea685fa7623c8691d10a2841fd1349ccf))
(br 147
(k 8 27 0x3f97e988952a2484b392926e4fc4e5130bf55c16e16e4c94b2fe214288a51221d45587b1fd1f08596e96842cb714b2647314d58436d430a197e959231311495348992145c2565b963095aa251d1f43451c4286703f97e3b92123c2fc458db2f6484b092b1362ac2fd1747411c6296521a49485a7609c9b63991711e48436d4d07352c4a9132842dc48cc792d106458ab27657c8f85b2fe58c274db41c4948f8792721ec8b850a261024c94b21a23e8e8929162b647489a0e24a9589293951ccf)
(br 133
(k 6 19 0x3985b82fcab95a23cb19652ce1065ba9616e96a3e23e13e5685626e3384f1420e68b82b4448c511e1e45c8a14fc8511f1321dc9b99612132ca591f17e1e4cf)
(br 103
(k 5 13 0x2728f8510f65645098a11f1326299619ca684282653f32d13055916838ad)
(br 66
(k 7 22 0x22e32c7f24a0ca8389110716e18a57c988811222ac3145b8cb45c41c8f12c41d23107024117254478a114a1e43396e244ac86a36d332961693141c8810c613c989512fe06a4747f0121d44885093e8f83189914a20c4787509596e449310d251c57d1718a1e45089154c5c83f826440a661ac5093b0b62ad1f0a619c2787b1222728b83999613e4794720e22c7707f04f41c9b)
(br 77
(k 2 2 0x4e413d07)
(br 98
(k 7 19 0x831cc20c8393e23c2782725094927c8b0992fc1fc13350ca9a3e1449926e44c3393b28aa5836d390ce44c4988f20e22c1b6838b70ea5085ba96142b481cd33144a289f8b72fd570bf0ce1d4b09070751e5250f611f0e62852b11e4e49886722e20c3a8ab32c1acb9)
(k 8 27 0xd616e1412dc4786b4e448a3e1d4259171561ec09f92147cb72be23cad84b1561ec3d17224498a9a2be4948b08b96e16e4e51f50c2629c8db1164945988f95a15a5c8531224f829647cb70324a89306e1a41062fc3d2643a88b08e1dc5589132c14d54cac92d06a13cbb847286998b908945c2be998b92864852312613947c8f1222fc2b1fc083196266448a11332951f12612c5f96e0f22fc3d91e23e1965f8aa0b747c9f1170ee5c88b1cc1965ac7f0954cc5593b1421431164842e5335accd95305b84f9162524c85b166a18a12621dca885347f4cd4b07f2acaf93b47c1cc7b0731968b81cc7f4ad370bf09f45c3d8cb11e13c6705b9332522ac3a88f32cb989f1424ec9295f2ae45c1292dd4b2be66cc998d22e8f812c5f8ab1449889f0d21e4108659224eca989883245c50a7216e1585b01e96e45c3c8b91224ec5084f19d1316f19683947)))))))))))
(br 131
(br 145
(k 8 26 0x9b14231424e154a112234444845d2d14251c9c93a4940ee5097a12a484a296e10e2043a94f10a1e49493b09e45c5b9ab1425691e0ad4845f14a1434848c9291454744e9352aa4942dc43a9e4e4b10cf96f2ce4782558f7049487507712c5e9950b749c3385b9360da1e4871a22943f1725fc2723881c4b10ea36809d2759c2548507127457519167232908555670ad4d44712107321cc516729e4ccb72bc2445b9392ba544938850be51415b2548f13967c1f9570be5fcae9512de2e493aea11e31e488c522e2145c8b396e2947757c21c4844283893a50c8c99523c2f8479222b4bf8b914a49cdb06d8c255c5e93523a4ec258b90ee49c5797f121464a708f17549c4e9452424a419d170b14ec49d4f04091eca8b92fe36cb5)
(br 175
(br 72
(k 6 15 0x12a27e8c9830a2a326848eace162a892508f26c1b61781f14215c9fa4e11e8989288e23e51c898710f23b836d1927e11c31ad60e2528a7)
(br 137
(k 5 11 0x509012ae5bc5951d08f4d454480a760bc51cbd09d21c4ec4f)
(br 39
(k 6 15 0x55c4794f2ba4e49f96704baca314928950960da9aad20da2851d03d92e3b81a8a10be4fca496e1422f41b92567c3425446d9474b4cf8b2a6a4a43323ca724949f8bd514474508b12865745e93f60c2dca7)
(k 8 35 0x42a721dc268c51022e48f8692a208f286968a7a824a45c8c513a70cd88372ee25a9d896aba4949a84bada12e8e88f8c516ec3823d671b693842a7e3682aa96a764fc8f96355c45c1f04a9621a40e24e46d2845e95d17226c5289a859c9525c2385f12760c5c8a52740d22494e0791672c51f22e22c2e83698a2f487025c9aa3eb48c2a4e55c5289b0b74fc5384a1f84e84e4855a45c8a516229e508bd2aecf850826a9394763c9492527259c1d88b0da164a19625dc4e94f1b6134254508751b69f823c772044747907755c254bd15a142208b390a0ee474a505f1a417c9fa7612eb185047712e14c2385f2c64ec4589d8f62ce47a3e2e4b516708514d2d4a486d0b526ac789b0852748f03e17ca08cfaae22e5e82945f29c22e4790e12d2764e8b515555c8e8968da1dc23d9312d2f44b4850b149429e47a4e11e45d395d545))))
(br 195
(k 7 21 0x898c517229493849c8f05f4fc279191724185b85e2c411c5b92726619c408a50c62c44a91710a4fc5393a1dcbf85086327e514be96b0b14646284093a1434fc8c81f10a528b924e24e4b49c8c1a525b862afe27e8992e11d4fca78bd2ee44d6f17747c4ec588588b72fe2e43b91f08503c8992e16e139770b145cb5)
(br 75
(br 205
(k 7 24 0x25a25a5156914a6acca9492ca2143b8484c54ccab92924a28a9d853496b1e13a89a6a2c644c5054f2e2294d594510a65c9da720c5094504628ce4048b92d24abf89a8a52d65c45889096e5bd1f0b10762dc8b96f11753cc197f22636cb51222e455c2c44a94506136c4b521112a791f306a181623188b2bcc78db29e47d27)
(br 143
(k 6 16 0xc517250cb68b12ce2dcbfa8e0fc6146306336e6ccd59213266bd4f27e2c61dc9997f32a4ecb393563c9396f)
(br 92
(k 3 6 0x17c0beaba424b4439c3)
(br 215
(k 8 19 0x2dc2dc4f4b42c42dc612bc1ec77226252ab8318b124a9d8508c51d41422ddc10ea494a791316a077704c5174214968772046543b84892a528478388c23144b4950ee4645a9b629a504a296d23258c45d4311725a279133064fc1b647a7617818517306294b584b4b736c3b8af24a44dab14f1130c52bca7a8e11e8b8a50772d44853f07c0851844745554f28a9fa422d4929330db4ec4fc7723216a5286d88f16a4ccab8a52329687e21a0baa889b18a36c808b52de45d7f13b27e36d27)
(k 7 23 0x8b88153cdd9ad32248475cb710a6fc5b4999972a2464a18af23c9a822ee19575a54703b2d2b583091729e50d3f1bb2ce22ee19631dc64413a588a11222d44283b8a1136314ab9172c62556775d7f18f09f9172c4a193512d5fc52a760c6438c7a4258c5bb0610a19c605210ee2f86ac2849f9435a49a8c7a322d2ca85b85e312b184d75cbf8871572d263cbf91910e349490ee17cdb14f1c74fd130ebb069396f)))))
(k 8 26 0x4f0c78bd11656c4f2da44ccf88c95b49c8f2fe2943185447111609cd599524e11f23c3389094518c0fa6a10a528a385f5394d42e9550d44642545089d0760722aa6a21448ad2578528631162f89395b10a284a38cd8c65b818c952da19c4589d14223c93a9e1622ce5b87b2261512bc470ce15c49c8f0a513daf0b70af1a22d49d957254899191570ca1ec5aa6a1d42848517a5fc5c88106323e2542f9412944384f116226488ee09e12921d2726a1dc3391936c8b85b91724e9f89a93f29c21c9b)))))
(br 139
(k 7 18 0x3481c48114716a13a4d9621e43152104d8d23157d23c1c43f0429212047f25c2584a94a12a5689682f5434852308f07f4b49285512a1c46288517a1dc5890e0fe12b4b4929450c225c5a8d225a4e84847f07e4a8a29a229420c908ee21a26290a7e2460b548c8f2c40feb38d1106224928c514a2d4b787710a4fc2748f1344349f8610f21b429d1d10160cab92902a91e4fcc09570da5884194f484485310890aa9692b284b7)
(br 61
(k 7 22 0x2548f8b136e67cab88b57c49c8f21a44ca782dd2720255cdb2d64ec1dc86a4648447c8988f92e18417c8528a4844e83f0ce4048309e11e2be404a10e229a4e8a508229c1388b09e1e45e92127637849d1f2c61045293b23a51449d8f0ce5bca796712e75cbf82c5272762f41388b1bc5c84f246a3891)
(br 147
(k 8 34 0x31820d0d6148e87929257c949352824c421c898270fecd9230954ec4b56f145144af1364fc25a86a3e50c3385395f2461b656a720ce0ce29c852744345399530657c9491f2864b43f93b25c4e5b109c86744cb793b2462ce9691f0de204a191e10acf85152555c44cb108b256434989912ea29cb3857aa24b45891f27e15e3389b08f25c4087f0af1bc244a50d114e6d842a868c8a882bc5891e969132ba5144ba022d422621a4c48514e5445686953429a869620feab829a8f96524623c988672825aa3206da26448a526250c50a522326885088f20436c2850d15a1742bd830b144c2f095272388228b5272474b78f22322c4528ad14253cb7a5a23eb189683191d0774a4b5404214870e3a5221c44d392465bca192d18318c8e9631b41b625c6f28e5bc2143c95e0b50f23786d2722c4b792d12a18d5f10d1cc5394b11e4fc52d5715748c44d01274b7)
(k 7 27 0x19b0a50a21bc4395f12e5c4688af0972c436c2f93a14ac793f2dd1314d2922742788b2965449485b9354ad631720b71453101dd9b2be4d49496e508588315132a22d4a3a9a4c4ae91e0850762a96314a8689a88f5bc23228a7607610a8c95524a11c3f9222c629a21c51d5f1355b46d96e4a48694f34e61d2d0db2c6a1823c4b1724d4ad)))))))))⟩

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

theorem result : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1.H1 := by
  intro c p hlo hhi hc hr hb hs h3 h16
  have h1 : 111 ≤ p := hlo
  have h2 : p ≤ 111 := hhi
  have hp : p = 110 + 1 := by omega
  subst hp
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl
  · exact one_case (by decide) closedAll.1 (fact_or (redAt hr) (redAt (p := 115) (hq (116, 0) (by decide)))) (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (blueAt hb) (blueAt (p := 118) (hq (119, 1) (by decide)))) (blueAt (p := 116) (hq (117, 1) (by decide)))) (blueAt (p := 112) (hq (113, 1) (by decide)))) (blueAt (p := 130) (hq (131, 1) (by decide)))) (blueAt (p := 106) (hq (107, 1) (by decide)))) (blueAt (p := 136) (hq (137, 1) (by decide)))) (blueAt (p := 100) (hq (101, 1) (by decide)))) (blueAt (p := 133) (hq (134, 1) (by decide)))) hs h3 h16
  · exact one_case (by decide) closedAll.2.1 (fact_or (redAt hr) (redAt (p := 117) (hq (118, 0) (by decide)))) (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (blueAt hb) (blueAt (p := 118) (hq (119, 1) (by decide)))) (blueAt (p := 116) (hq (117, 1) (by decide)))) (blueAt (p := 112) (hq (113, 1) (by decide)))) (blueAt (p := 130) (hq (131, 1) (by decide)))) (blueAt (p := 106) (hq (107, 1) (by decide)))) (blueAt (p := 136) (hq (137, 1) (by decide)))) (blueAt (p := 100) (hq (101, 1) (by decide)))) (blueAt (p := 115) (hq (116, 1) (by decide)))) hs h3 h16
  · exact one_case (by decide) closedAll.2.2 (fact_or (fact_or (redAt hr) (redAt (p := 113) (hq (114, 0) (by decide)))) (redAt (p := 97) (hq (98, 0) (by decide)))) (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (blueAt hb) (blueAt (p := 118) (hq (119, 1) (by decide)))) (blueAt (p := 116) (hq (117, 1) (by decide)))) (blueAt (p := 112) (hq (113, 1) (by decide)))) (blueAt (p := 130) (hq (131, 1) (by decide)))) (blueAt (p := 106) (hq (107, 1) (by decide)))) (blueAt (p := 136) (hq (137, 1) (by decide)))) (blueAt (p := 100) (hq (101, 1) (by decide)))) (blueAt (p := 115) (hq (116, 1) (by decide)))) (blueAt (p := 117) (hq (118, 1) (by decide)))) hs h3 h16

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1.H1 :=
  OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1_H1.result
